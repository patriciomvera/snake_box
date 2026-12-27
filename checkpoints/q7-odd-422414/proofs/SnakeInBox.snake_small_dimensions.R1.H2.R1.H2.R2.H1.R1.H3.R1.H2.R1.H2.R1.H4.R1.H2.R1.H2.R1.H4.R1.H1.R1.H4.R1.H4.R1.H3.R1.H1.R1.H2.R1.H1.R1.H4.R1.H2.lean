import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906218155) (lf 44535523123217) (lf 1007727)) (node (lf 113810124955787) (lf 133602810945683) (lf 121510733373595) (lf 102265050841116)) (node (lf 50029859659787) (lf 67623924949019) (lf 136905372803303) (lf 131953610063926)) (node (lf 319523) (lf 1745097) (lf 1990771) (lf 319523))) (node (node (lf 10134610055) (lf 495422350444249102) (lf 132505178546321) (lf 3162407)) (node (lf 1204243) (lf 1499191) (lf 14832853149) (lf 10603749406)) (node (lf 6862900449933387776138) (lf 846779546229620890) (lf 4501501009324950700106) (lf 119859653066816)) (node (lf 1368103) (lf 1712329) (lf 16712114419) (lf 1368103))) (node (node (lf 10403029131) (lf 62125695688745) (lf 7852433491) (lf 86871082516496)) (node (lf 954862087250813074) (lf 35737953558581) (lf 14832771233) (lf 1335363)) (node (lf 88521357615247) (lf 7084401006900703232156) (lf 132507057873101) (lf 119860592590926)) (node (lf 3825541159) (lf 120410416439435) (lf 7986798679) (lf 3825541159))) (node (node (lf 43432789811215) (lf 132504104607913) (lf 1745049) (lf 95667712540696)) (node (lf 100615985488007) (lf 136901614297257) (lf 4353927054535982596134) (lf 113261375242286)) (node (lf 35736342732817) (lf 576496490458251296) (lf 7449927727) (lf 131956025983066)) (node (lf 129204361732267) (lf 8707854109071898132620) (lf 8255266875) (lf 129204361732267)))) (node (node (node (lf 1204363) (lf 12684992653) (lf 114912858316945) (lf 909407)) (node (lf 113811198697607) (lf 6863008549520194945170) (lf 120960977617050) (lf 119857237147676)) (node (lf 102814874558611) (lf 549472143847866394) (lf 136904835915945) (lf 12482797626)) (node (lf 1368227) (lf 56630687948871) (lf 4501537042520552914994) (lf 1368227))) (node (node (lf 13355901063) (lf 97318524510351) (lf 50033618231379) (lf 3309875)) (node (lf 12013707411) (lf 65424767508503) (lf 14832738461) (lf 10604027934)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 130307900334283) (lf 131954281152576)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 16443662517) (lf 88859811084653856798556166))) (node (node (lf 13624270987) (lf 62126769446957) (lf 14295916693) (lf 102264245534736)) (node (lf 30238650343447) (lf 66524816023607) (lf 63229100089443) (lf 1335382)) (node (lf 10671579287) (lf 1581215) (lf 16175177933) (lf 131955220676686)) (node (lf 15637749927) (lf 1053955576194228362) (lf 576527280676700264) (lf 15637749927))) (node (node (lf 43433863536651) (lf 8855301943827497320616) (lf 2039961) (lf 113259898847256)) (node (lf 819742003801809030) (lf 136902151184553) (lf 128108608643239) (lf 128654538260526)) (node (lf 10805829785) (lf 12953559201) (lf 4722875450107926216784) (lf 128658296356966)) (node (lf 129205167055019) (lf 4058707078566841499662) (lf 16443482301) (lf 129205167055019)))) (node (node (node (lf 1105927) (lf 26941189349391) (lf 16174948559) (lf 8657969217)) (node (lf 7600842263877932630150) (lf 8929061901273685835922) (lf 14832853205) (lf 133051376877596)) (node (lf 120409073885339) (lf 12685107371) (lf 132506789159081) (lf 126456320278586)) (node (lf 10773348927599370633250) (lf 127007486173319) (lf 134706483585203) (lf 10773348927599370633250))) (node (node (lf 92919001325703) (lf 11745452199) (lf 133605361361107) (lf 3318163)) (node (lf 14161207443) (lf 531454995955236886) (lf 6376087639) (lf 133051511095326)) (node (lf 8117414157133615890572) (lf 12685107381) (lf 129758144512202) (lf 704579)) (node (lf 127005875364007) (lf 50033081278475) (lf 1117027414004367540) (lf 127005875364007))) (node (node (lf 95118293082253) (lf 97318524493969) (lf 16443482325) (lf 119856431841296)) (node (lf 47830836371475) (lf 66524816023605) (lf 133606435250403) (lf 16107462768)) (node (lf 18144022470681) (lf 1499311) (lf 7584211051) (lf 827478)) (node (lf 15637749897) (lf 15906480331) (lf 16712114409) (lf 15637749897))) (node (node (lf 43433863667727) (lf 8855301943827363070096) (lf 67626072694811) (lf 128653061865496)) (node (lf 6789122479188201341064) (lf 9150418326558640242840) (lf 127558852821158) (lf 102266795671606)) (node (lf 106113677893785) (lf 106115557105825) (lf 132507057856721) (lf 131957099724906)) (node (lf 8633859947400709554314) (lf 114912858300559) (lf 16376365244) (lf 8633859947400709554314)))) (node (node (node (lf 2617434119) (lf 61026049777679) (lf 14027432081) (lf 3350935)) (node (lf 7674638247921714299016) (lf 12685090997) (lf 14832853205) (lf 95668115193886)) (node (lf 120407194820747) (lf 103916399583387) (lf 1925227) (lf 136351925076026)) (node (lf 1417385) (lf 14027399367) (lf 1099011914909499570) (lf 1417385))) (node (node (lf 900812294652559497) (lf 1450033) (lf 119860996235410) (lf 3342709)) (node (lf 7748434236364146507923) (lf 12282388631) (lf 6376054815) (lf 12482723875)) (node (lf 423355959239458838) (lf 12953559213) (lf 1062978719843958954) (lf 16107044931)) (node (lf 8486285992611741450374) (lf 129207314784459) (lf 8121147447) (lf 8486285992611741450374))) (node (node (lf 918828891648401546) (lf 106114751766673) (lf 531476438915366934) (lf 133050571571216)) (node (lf 100615582834835) (lf 136901614297269) (lf 827491) (lf 100067235512366)) (node (lf 35736342749209) (lf 1581121) (lf 7449960551) (lf 16241279062)) (node (lf 32438747488267) (lf 14027432077) (lf 8255332459) (lf 32438747488267))) (node (node (lf 113809185431687) (lf 63225878470707) (lf 4501428942933745811482) (lf 86871887822876)) (node (lf 50031738724379) (lf 67624059232307) (lf 127008761233574) (lf 12214517814)) (node (lf 10805780625) (lf 680003) (lf 132506990739632) (lf 136355548954736)) (node (lf 4094009387) (lf 114363102478478) (lf 1056887) (lf 4094009387))))) (node (node (node (node (lf 1138823) (lf 12685025453) (lf 62127843434513) (lf 1007711)) (node (lf 113811198697611) (lf 133603213631667) (lf 120410684874907) (lf 105563585773596)) (node (lf 50031738740763) (lf 67623924883483) (lf 132506789404873) (lf 133053121708086)) (node (lf 352291) (lf 1745101) (lf 67627817787443) (lf 352291))) (node (node (lf 11208351879) (lf 495421800352890894) (lf 16174948497) (lf 3309863)) (node (lf 3422740499) (lf 31339772796951) (lf 1810645) (lf 113260301500446)) (node (lf 8043618172539877081226) (lf 1548349) (lf 4501501009324950700074) (lf 12885729344)) (node (lf 30239724216359) (lf 15638077641) (lf 136905641320661) (lf 30239724216359))) (node (node (lf 13624254603) (lf 35737416622097) (lf 1745107) (lf 10939924496)) (node (lf 954862087519248530) (lf 66524279136309) (lf 1712289) (lf 13825064995)) (node (lf 10805829787) (lf 1581243) (lf 132507057873069) (lf 13825253454)) (node (lf 11879653543) (lf 129206509461643) (lf 7986798647) (lf 11879653543))) (node (node (lf 43433863553039) (lf 132503030800529) (lf 16711852185) (lf 100065759117336)) (node (lf 711652314142883974) (lf 136901614297241) (lf 4353927054535982366758) (lf 11677646894)) (node (lf 35736342700049) (lf 576496490189815840) (lf 7449731119) (lf 133055537627226)) (node (lf 102815948431499) (lf 1695823) (lf 8255135803) (lf 102815948431499)))) (node (node (node (lf 1335435) (lf 15906349229) (lf 14027448521) (lf 576527830432464990)) (node (lf 113811198828687) (lf 8929061901273753084066) (lf 120960977551514) (lf 126454307012636)) (node (lf 120407060603027) (lf 549472143847800858) (lf 128108608430249) (lf 113262180548666)) (node (lf 1400995) (lf 127007486189767) (lf 4501537041969656250418) (lf 1400995))) (node (node (lf 13356032135) (lf 11879702695) (lf 63228026216531) (lf 3350935)) (node (lf 14161191059) (lf 531455546046693414) (lf 1810589) (lf 126454441230366)) (node (lf 8117414157133615939732) (lf 33539064504349) (lf 130307900334251) (lf 133053792796736)) (node (lf 127005338443943) (lf 1663051) (lf 16712114389) (lf 127005338443943))) (node (node (lf 11476885643) (lf 62126769446953) (lf 1810645) (lf 105562780467216)) (node (lf 47830836387863) (lf 31339772715033) (lf 106993846205060452603936802) (lf 14631067738)) (node (lf 10671546511) (lf 1532087) (lf 16175177901) (lf 133054732320846)) (node (lf 12416589993) (lf 1053962173263995018) (lf 4722911483303528562744) (lf 12416589993))) (node (node (lf 25840603750407) (lf 8855234388183685070992) (lf 16711753881) (lf 10201251864)) (node (lf 819742003734659206) (lf 136902151184537) (lf 128108608413863) (lf 131953073193006)) (node (lf 10805829777) (lf 12953526449) (lf 4722875450107926216752) (lf 131956831289446)) (node (lf 129204361715851) (lf 4058707078566841466894) (lf 15906611389) (lf 129204361715851)))) (node (node (node (lf 1543626759) (lf 61026184060967) (lf 14027448465) (lf 3162371)) (node (lf 1187857) (lf 12416622771) (lf 14832853197) (lf 136349911810076)) (node (lf 102815008776339) (lf 12685107355) (lf 1080992019110232232) (lf 128655343566906)) (node (lf 1384611) (lf 113263121064070) (lf 134156727894226) (lf 1384611))) (node (node (lf 110512261177481) (lf 11745452175) (lf 120410819158163) (lf 3162467)) (node (lf 12013756563) (lf 12416639155) (lf 6376087631) (lf 136350046027806)) (node (lf 1302559) (lf 12685107373) (lf 129758144512170) (lf 14630469699)) (node (lf 127005338427527) (lf 120410416455883) (lf 8121147507) (lf 127005338427527))) (node (node (lf 112710479126669) (lf 132503030849705) (lf 16443416725) (lf 126453501706256)) (node (lf 30238650327047) (lf 66524816023593) (lf 128658297348258) (lf 16241279011)) (node (lf 18144022470673) (lf 1499295) (lf 7584211047) (lf 15435874390)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 136905641238713) (lf 8560118009301034123400))) (node (node (lf 113809185431691) (lf 1466419) (lf 67626072629275) (lf 131951596797976)) (node (lf 1269787) (lf 9150449853405299277976) (lf 1044962122311188646) (lf 105565330604086)) (node (lf 10805813401) (lf 869298094524989600) (lf 132507057856689) (lf 133056611369066)) (node (lf 8633913990596238000266) (lf 113813078204559) (lf 15839494332) (lf 8633913990596238000266)))) (node (node (node (lf 4764917767) (lf 216198623455920142) (lf 132505178579089) (lf 3178789)) (node (lf 7674638256168252850316) (lf 16443187381) (lf 121510733455517) (lf 100066161770526)) (node (lf 120409073901723) (lf 12550824107) (lf 67627280851019) (lf 12885450816)) (node (lf 1482921) (lf 1646791) (lf 133605831098546) (lf 1482921))) (node (node (lf 2885804043) (lf 35737416622125) (lf 133055135768722) (lf 3187075)) (node (lf 86321931657363) (lf 12282290327) (lf 6375989279) (lf 12483584058)) (node (lf 423355959239458830) (lf 12953559197) (lf 129207784521898) (lf 16241279043)) (node (lf 8486322021408760414342) (lf 120410282221707) (lf 7986896999) (lf 8486322021408760414342))) (node (node (lf 918828892453707914) (lf 132504104607917) (lf 531476438915268630) (lf 136349106503696)) (node (lf 87421443301511) (lf 106115288719513) (lf 958565) (lf 102266258800686)) (node (lf 35736342749201) (lf 292766964886405152) (lf 7449960527) (lf 16643981398)) (node (lf 58827831894059) (lf 15906611405) (lf 8255332443) (lf 58827831894059))) (node (node (lf 113810124972175) (lf 92487031301390908245950482) (lf 4501428942383386017818) (lf 10940022812)) (node (lf 32437673615379) (lf 67624059232299) (lf 1908841) (lf 119858981978166)) (node (lf 12953329817) (lf 811075) (lf 132506990543024) (lf 136355683172466)) (node (lf 11879686315) (lf 114363102445710) (lf 1056879) (lf 11879686315))))) (node (node (node (node (lf 1204359) (lf 11879686285) (lf 14027448525) (lf 974959)) (node (lf 96217938911367) (lf 133602945163411) (lf 120960977617098) (lf 113260167282716)) (node (lf 102815008792731) (lf 270248416591036442) (lf 132506789404841) (lf 136351656640566)) (node (lf 417827) (lf 14228750536) (lf 4501537042520553046098) (lf 417827))) (node (node (lf 13355835527) (lf 97318524510375) (lf 8855378520966094717072) (lf 3162411)) (node (lf 5570224147) (lf 31339772698647) (lf 14832803997) (lf 10603905054)) (node (lf 103914654638235) (lf 35738222026805) (lf 4501501009324950503466) (lf 126456722931776)) (node (lf 56628540153895) (lf 1908937) (lf 136905641320629) (lf 56628540153895))) (node (node (lf 10403045515) (lf 62126769446959) (lf 14832804051) (lf 95667175669776)) (node (lf 954862087519273109) (lf 35737953558569) (lf 14765654176) (lf 13825761358)) (node (lf 10805829775) (lf 1581239) (lf 15906726093) (lf 126457662455886)) (node (lf 12416524455) (lf 129207314768011) (lf 7986667575) (lf 12416524455))) (node (node (lf 25840603750411) (lf 132504104607889) (lf 2040009) (lf 102264782405656)) (node (lf 819742003801809042) (lf 136902151184565) (lf 4353927053985891008550) (lf 119858445107246)) (node (lf 10805829789) (lf 12953559225) (lf 1974385) (lf 136354072559706)) (node (lf 129205167038635) (lf 61028197523471) (lf 16443613405) (lf 129205167038635)))) (node (node (node (lf 1335443) (lf 15906218125) (lf 132505178595529) (lf 8658034801)) (node (lf 6420178585566483398790) (lf 8929043885775664726162) (lf 120410617757850) (lf 128653330300956)) (node (lf 102814874558603) (lf 549471593488007194) (lf 136905372803273) (lf 12482953274)) (node (lf 1466531) (lf 113812943986823) (lf 134706483716307) (lf 1466531))) (node (node (lf 7305658333200028598407) (lf 97318524477583) (lf 50033618214931) (lf 3178821)) (node (lf 10403111059) (lf 531455546046693398) (lf 14832803997) (lf 128653464518686)) (node (lf 8117414157133615939724) (lf 33539064438813) (lf 130307900137643) (lf 136352327729216)) (node (lf 127005875314855) (lf 50033081294923) (lf 16712114357) (lf 127005875314855))) (node (node (lf 13624369291) (lf 62126769446929) (lf 2007253) (lf 113259361976336)) (node (lf 47832447000599) (lf 66524279136297) (lf 106994141352965631956762658) (lf 15436374118)) (node (lf 720663361889681550) (lf 1532079) (lf 15906480301) (lf 136353267253326)) (node (lf 15637815465) (lf 14027432139) (lf 576527280676700216) (lf 15637815465))) (node (node (lf 43432789794823) (lf 8855301943827497320592) (lf 136353670561944) (lf 119856968712216)) (node (lf 1253401) (lf 136901614182553) (lf 127008828350631) (lf 133052584837166)) (node (lf 12953329823) (lf 12953526433) (lf 4722875450107926020144) (lf 133056342933606)) (node (lf 129205167022219) (lf 4058707078016750108686) (lf 16376496348) (lf 129205167022219)))) (node (node (node (lf 2617368583) (lf 61026184060943) (lf 132505178595473) (lf 3293443)) (node (lf 97317584773263) (lf 12685058227) (lf 1810651) (lf 10603487262)) (node (lf 120407194820755) (lf 103916399648939) (lf 1117020816129196200) (lf 131953878499386)) (node (lf 1417379) (lf 1035941177416278150) (lf 134156727894194) (lf 1417379))) (node (node (lf 900812294115631238) (lf 11745419407) (lf 133604958691475) (lf 3309923)) (node (lf 14161240211) (lf 12416639143) (lf 6376087583) (lf 11678277678)) (node (lf 17044242358287) (lf 12685107357) (lf 1062978719843958954) (lf 15435874371)) (node (lf 127005875298439) (lf 129206509478091) (lf 8121147495) (lf 127005875298439))) (node (node (lf 112711552966797) (lf 132504104607919) (lf 65426780905495) (lf 128652524994576)) (node (lf 47832447049751) (lf 66524816023577) (lf 133056343859362) (lf 16241680498)) (node (lf 35736342749213) (lf 1433759) (lf 7584211023) (lf 15704342614)) (node (lf 1400875) (lf 14832771277) (lf 16712016057) (lf 1400875))) (node (node (lf 87420906365063) (lf 32439284441139) (lf 4501428942933745877066) (lf 133051108442136)) (node (lf 32437673631771) (lf 1531963) (lf 1044962122311188646) (lf 12214362166)) (node (lf 10805813393) (lf 581699) (lf 132507057660081) (lf 136355146301546)) (node (lf 1417261) (lf 114363102478534) (lf 134156258083004) (lf 1417261)))) (node (node (node (lf 9597689991) (lf 495422350444281894) (lf 16174948553) (lf 3309861)) (node (lf 7674638256168252850312) (lf 16443220149) (lf 14832853197) (lf 102265185058846)) (node (lf 120409073868947) (lf 12550824091) (lf 61030076801067) (lf 113262583201856)) (node (lf 1482925) (lf 15638012103) (lf 2007157) (lf 1482925))) (node (node (lf 5033287691) (lf 62125695688749) (lf 133055538421906) (lf 83572547584016)) (node (lf 99516339658901) (lf 828762948696850582) (lf 1810641) (lf 12885426211)) (node (lf 423355959239426062) (lf 12685058205) (lf 1941613) (lf 16643981379)) (node (lf 8486322024707295297670) (lf 129206375243915) (lf 7986896983) (lf 8486322024707295297670))) (node (node (lf 1171471) (lf 132503030833297) (lf 4353854987594686316566) (lf 85772107743256)) (node (lf 100615582834823) (lf 136902151184567) (lf 1892455) (lf 105564793733166)) (node (lf 18143888220177) (lf 576496490458316848) (lf 7449960495) (lf 126458467762266)) (node (lf 90068884478223274941366282) (lf 14832738445) (lf 8255332411) (lf 90068884478223274941366282))) (node (node (lf 113811198713999) (lf 133602945179827) (lf 121510733439179) (lf 95667980976156)) (node (lf 50029859659795) (lf 67624059232283) (lf 66528037642343) (lf 126456051843126)) (node (lf 12953329809) (lf 11953940565911115726914) (lf 132506722107568) (lf 12953329809)) (node (lf 12684992683) (lf 113813011087502) (lf 1056863) (lf 12684992683))))) (node (node (node (node (lf 1335431) (lf 15906250925) (lf 132505178595533) (lf 974943)) (node (lf 113810124955783) (lf 133603213598867) (lf 990912328639266970) (lf 10469687324)) (node (lf 120407194837147) (lf 549472143847866410) (lf 136904835915977) (lf 105565599039546)) (node (lf 811043) (lf 1630279) (lf 4501537042520553046066) (lf 811043))) (node (node (lf 11208417415) (lf 11879702699) (lf 1728595) (lf 3309867)) (node (lf 10403094675) (lf 65424767508519) (lf 1810637) (lf 119857371365406)) (node (lf 103914386186389) (lf 35738222026797) (lf 4501501008774590709802) (lf 128655746220096)) (node (lf 56628540203047) (lf 1646729) (lf 16443662549) (lf 56628540203047))) (node (node (lf 11476787339) (lf 62125695688721) (lf 16443416787) (lf 100065222246416)) (node (lf 1237015) (lf 35737953558553) (lf 1859683) (lf 704547)) (node (lf 87421577519247) (lf 1581231) (lf 15906726061) (lf 128656685744206)) (node (lf 11342766217) (lf 981897982156300426) (lf 2039929) (lf 11342766217))) (node (node (lf 43432789794827) (lf 7084346957107568115856) (lf 1646745) (lf 105563317338136)) (node (lf 819738705199775878) (lf 136901614280857) (lf 128108608643271) (lf 126455514972206)) (node (lf 88521357598865) (lf 12953559217) (lf 62129856913457) (lf 16241279077)) (node (lf 129204227498123) (lf 4058707078566841499718) (lf 16443613373) (lf 129204227498123)))) (node (node (node (lf 89070240874630) (lf 1433647) (lf 114912858284177) (lf 8658034753)) (node (lf 7600770206283894702214) (lf 8929061900174174208146) (lf 1810525) (lf 131951865233436)) (node (lf 120407060603019) (lf 12685107379) (lf 136905372803241) (lf 119859250413626)) (node (lf 1859747) (lf 127007083520135) (lf 134706483716275) (lf 1859747))) (node (node (lf 92918464454791) (lf 11879702671) (lf 102158438020455122562727954) (lf 3342675)) (node (lf 12013723795) (lf 531455546046595094) (lf 14832738461) (lf 131951999451166)) (node (lf 8117414155484147122316) (lf 12953559227) (lf 129207851638955) (lf 13825065027)) (node (lf 127004935774343) (lf 58829979639883) (lf 16443416757) (lf 127004935774343))) (node (node (lf 13624500363) (lf 132503030849709) (lf 1745045) (lf 9664380944)) (node (lf 30238650327059) (lf 66524279136281) (lf 106994141370980030466244642) (lf 15704809578)) (node (lf 1318945) (lf 1532063) (lf 1080994218401956012) (lf 14630469718)) (node (lf 15637881001) (lf 14832738507) (lf 576527280676601912) (lf 15637881001))) (node (node (lf 43433863536647) (lf 8855301943827497287824) (lf 1794139) (lf 126454038577176)) (node (lf 12416393365) (lf 7084382990303170461848) (lf 127558852821190) (lf 136351119769646)) (node (lf 88521223381137) (lf 12953460897) (lf 4722875450107657584688) (lf 136354877866086)) (node (lf 6862972516324592599178) (lf 114912858300615) (lf 16376496316) (lf 6862972516324592599178)))) (node (node (node (lf 4764852231) (lf 61026049810471) (lf 16174948557) (lf 3326211)) (node (lf 7674566190327676371080) (lf 16443154611) (lf 14832853149) (lf 10940039198)) (node (lf 102815008776331) (lf 103916399648923) (lf 1117024664621220008) (lf 133053390143546)) (node (lf 1482915) (lf 126457260597382) (lf 134156727763122) (lf 1482915))) (node (node (lf 900812294652502150) (lf 792729753094504590) (lf 133605361344659) (lf 3342691)) (node (lf 14161436819) (lf 12282388647) (lf 6376054863) (lf 12215148598)) (node (lf 144132232251097102) (lf 12953559221) (lf 129758144315562) (lf 15704342595)) (node (lf 6715398561535624495238) (lf 113813212455051) (lf 8121147479) (lf 6715398561535624495238))) (node (node (lf 774704907479523466) (lf 132503030849681) (lf 531476438915366982) (lf 131951059927056)) (node (lf 87421443301523) (lf 101717107974297) (lf 133056612294818) (lf 16644333688)) (node (lf 18144022437905) (lf 864793395251757214) (lf 7584210991) (lf 16107044950)) (node (lf 32438747504683) (lf 15906513101) (lf 136905574121656) (lf 32438747504683))) (node (node (lf 96216999387271) (lf 32439284424723) (lf 4501428942933745877018) (lf 136349643374616)) (node (lf 50029859676187) (lf 33539064487979) (lf 127558852591782) (lf 113261912113206)) (node (lf 12953329821) (lf 614467) (lf 132506990739664) (lf 133057014022256)) (node (lf 3288703019) (lf 936862535504150670) (lf 1056891) (lf 3288703019)))) (node (node (node (lf 13355786375) (lf 495422350444281870) (lf 14027399313) (lf 3326245)) (node (lf 7674638256168252833928) (lf 9002857885867424759956) (lf 121510733389981) (lf 105563719991326)) (node (lf 120409073868939) (lf 102816351084699) (lf 67627146371115) (lf 12885606464)) (node (lf 98967590600866) (lf 13490512009) (lf 13724918087123332661300) (lf 98967590600866))) (node (node (lf 9597722763) (lf 35737416622121) (lf 1744981) (lf 85771570872336)) (node (lf 117108525703317) (lf 1515577) (lf 1810593) (lf 12886237248)) (node (lf 423355409148067854) (lf 12684992669) (lf 16175177963) (lf 13825130574)) (node (lf 3288670247) (lf 129207314800843) (lf 7986896951) (lf 3288670247))) (node (node (lf 25840603766799) (lf 106114751733905) (lf 2040021) (lf 86871619387416)) (node (lf 100615985488019) (lf 101717107875993) (lf 4353927054535982596166) (lf 11677491246)) (node (lf 35736342732825) (lf 576496490458316832) (lf 7449927759) (lf 128657491050586)) (node (lf 90068884532266470469812234) (lf 15906480269) (lf 8255266907) (lf 90068884532266470469812234))) (node (node (lf 96217938911371) (lf 133603213615283) (lf 121510733439131) (lf 100066027552796)) (node (lf 32437673615371) (lf 32439015923739) (lf 66527500754985) (lf 128655075131446)) (node (lf 7084274890716363292816) (lf 1679561) (lf 1085497268139327664) (lf 7084274890716363292816)) (node (lf 11611234445) (lf 1712209) (lf 1007735) (lf 11611234445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df6123824d0db9 0x1df432282450c95 0x154c2aa87448efb 0x1e061d083848eff) (w 0x1e0e1fe839907f1 0x1b9a3c2c5b509bd 0x1baa3c3c76b0aae 0x1e1e3c385530ac2)) (q (w 0xd8a3c4c05f043d 0x69c272478b8486 0x1e3e08181388f1b 0xfe23c8c0470119) (w 0x1e5603e87938812 0x13ba3cbc24d06c5 0xb541b1479989a2 0x1e76126856e8f37))) (q (q (w 0x182a3cfc5e30c15 0xb2415547a18aa6 0x1e961df84848f47 0x1e023d3c1c90a2d) (w 0x1ea61fd8781879a 0x1026204840f0709 0x8723d5c38708ad 0x163429847ad834e)) (q (w 0x1ec612283628f5f 0x17223d9c3290d1d 0x10dc1e547b589f6 0x178438747b7801e) (w 0x16dc3a947b98bbe 0x15643b547bb8b6a 0x17043ad47bd8aa2 0x4ea3ddc7bb0ede)))) (q (q (q (w 0x16dc37147bf8206 0x171438247c18dde 0x16e437c47c38b6e 0xff23e2c7c30eb6) (w 0x16e437e47a98f52 0x170c3b747c78b6a 0x87a3e3c7c70e0a 0x1a6434e87c983b6)) (q (w 0x634143800e8f97 0x1f3620983fa850f 0x173a3e7c2450439 0x101c1c247d189fa) (w 0x4f21cac399072a 0xa4c14447d38192 0x7f410085ee8fab 0x1f6624a87208faf))) (q (q (w 0x1e023edc53f0aed 0x122c24484c50886 0x1f7e2d085968fbb 0x1c1a3f0c53f0a61) (w 0x1a623f1c33b066a 0x3a3f2c349068e 0x22c37b47e78d92 0xb7c07847e98db2)) (q (w 0x1fb625886a68fd7 0x3a365c6cb001d 0x1aec00747ef8d7e 0x124c20583848d77) (w 0x129c20284c48fe3 0x1fce2338461070a 0x129c3fac4a30709 0x1fe61d9848a8fef))))) (q (q (q (q (w 0x12dc3a747fb893a 0x1fcc39f47fd8966 0x1f723ffc4b10966 0x10141c24801892a) (w 0x1cfa402c71d1007 0x1c7a403c6a30972 0x1a92404c69f0972 0x201e40384bb096e)) (q (w 0x202e08a8119001d 0x125426287810909 0x16c41eb85ec901b 0x16e437b480f870a) (w 0x171435248118e9a 0x1adc00748138d36 0x1be4164875a8d6f 0x12741c248158e3e))) (q (q (w 0x20662488384902f 0x67a40dc7f30ded 0x16dc38c46c98d92 0x16dc359481d8e1a) (w 0x11a43e2481f8d4a 0x1a6c2dc86b29043 0x1abc2aa86a29047 0x64430c861e904b)) (q (w 0x187e1e0848a8c33 0x209e38e80810fdd 0x20a639685b30e55 0x20ae37985b90e59) (w 0x20b638f85bd0e55 0x14ca417c5a10b29 0x10743fb483189a2 0x1a7c30786b29067)))) (q (q (q (w 0x20de307875a906b 0x20e630686110e59 0x20ee3ab85010ea5 0x13da41ec5490af5) (w 0x1404375483f8a0a 0x183c36e48418dce 0x1a6425c86e29087 0xfd4024808c908b)) (q (w 0xf3c1c2484787f6 0x1d7a424c4c507ea 0x1ee63dc87130bc6 0x1a92425c4051091) (w 0x12d43a747ed8fda 0x12123f6c7ed0972 0x1544356484d8782 0x157c351484f8d5e))) (q (q (w 0x156c35648518d56 0xca438b48538d46 0x158c38e48558d22 0x12e43ad48578dba) (w 0x1ad400748598d66 0x1cfc2af875290b7 0x1b16362800e90bb 0x217e35884c90d59)) (q (w 0x6e21cac3950af9 0x7242be41b98312 0xe8c28a48618386 0x1dc2431c57b0af2) (w 0x1d62432c5590aa6 0x1a2a433c5c10b76 0x21a638886ab01ea 0x21ae1d083a50af9)))))) (q (q (q (q (q (w 0x21b63b8855d0dd5 0x21b42ab85510dd1 0x13429b84d690db 0x7f4105853690df) (w 0x21ce1c883fa90e3 0x1e2a43ac1db0615 0x9e418448778bfa 0x1bec0d3875c90f3)) (q (w 0x180c13c858690f7 0x21fe13c82b090fb 0x186c309c63b0c25 0x172a440c1910002) (w 0x113c061488389f6 0x1dd416487268187 0x221e1cc8396910b 0x37e07080df001d))) (q (q (w 0x15b2070c02907f5 0x9e4183488987fe 0x223616782ae9117 0xfe2447c2c7055d) (w 0xd7a443c3fd110e 0x8e41b04891902a 0x225613982ac9127 0xaba44bc32306bd)) (q (w 0x8e41b148998342 0xb1c16486769137 0x227e2648526913b 0x228638c81db0ddd) (w 0x228e36c82c90db9 0xaba452c11b0911 0xb3c2e648a7834e 0x22ae20683849153)))) (q (q (q (w 0x1352456c1a70445 0xefc1fe44d5831e 0x11c024853a915f 0x22ce16483629163) (w 0x161a45ac53f0a65 0x16742f648b78b3a 0x22ee194835e9173 0x9142b648bd8bfa)) (q (w 0x230613c82aa917f 0x17b2461c3230be1 0xb2434f48c58a7e 0x232629e856c918f) (w 0x205a465c247043d 0x233624288178932 0x16c2467c6091159 0x69c11048d1889a))) (q (q (w 0x235606482ac91a7 0x9e415648d7859e 0x22e246dc2cf11b3 0x122245cc5850a7a) (w 0xa742f648dd823a 0x10c424248df8be6 0x238e223843a91c3 0x153a472c40d07f5)) (q (w 0x35c00748e78aea 0x140c2bb48e981b6 0x1824301852691d7 0x23be191836091db) (w 0x1fc2478c4510be5 0x22c42d47f18922 0xefc24648f3810e 0x23de27d85ce91eb))))) (q (q (q (q (w 0x17c23cbc5fd0f2d 0x22c36e48f9865e 0x90c32b48fb9012 0x83c12288fd8dd6) (w 0x23f63be88fc91ff 0x122c05a81190fdd 0xd4c0de4901890a 0x102c1c583f90116)) (q (w 0x24042488493070a 0xefc40486bf0056 0x12c439084b70e3a 0x206448049038e3e) (w 0xfd4043840b080a 0x20241df890307fa 0x12c439084b70e3a 0x102c1fa48198e3e))) (q (q (w 0x24042488493070a 0x1c8425b871d1012 0x872481c71f0962 0x21c1fe490583b6) (w 0x12dc38e88091206 0x1df42b649038e3e 0x24261cd8384920f 0x122c485c4910926)) (q (w 0x1afc481802b1016 0x202438f84b10e42 0x24163be89049207 0x17ca486c2cf0e59) (w 0xc2c29283230a7a 0x10444828728921f 0xfec38386dd0826 0x1824015834f06aa)))) (q (q (q (w 0x206439388090342 0x241638f84b70e3a 0x135c1c2838b09dd 0x3c1d987b70866) (w 0xe2c1fd47b78782 0x12441c2840b1223 0x6f40e487b70912 0xecc1a98355036e)) (q (w 0x202435f89051016 0x12dc38e89031032 0x1ede38f84b10e42 0x76c27784c711d9) (w 0x6f40db87070392 0x23ec1f98353069e 0x1afc3db808b010e 0x1c7c25b871d1012))) (q (q (w 0x240c1d588190e4e 0x1ede2218384837b 0x201638e840b1009 0x121240cc04507f1) (w 0x124c24248ed8922 0x241627e85ca9207 0x244e1ea83a10fe9 0x209a48ac08b07f1)) (q (w 0x9c2413c71d010e 0xd042f94271833a 0xe40cc819b0a9e 0xfec016840b0822) (w 0x180c4874039837a 0x73428a490f8c12 0x149228ac5770af6 0x50c40449178a7a))))))) (q (q (q (q (q (q (w 0x11341c24919898a 0x24661f789189237 0x247622683a70709 0xeac3048603122d) (w 0x202c404491f8e4e 0xf2c48e802d1243 0xb602681bd0d7e 0x1c8448ec4b10e3d)) (q (w 0x120401685ec9247 0x1c7c25b871d0766 0x120448c402d9246 0x246602683c90796) (w 0xb448c83cf121d 0x3cc1d58727123e 0x12dc38f402d8e0e 0x248a48cc71d121f))) (q (q (w 0x202248fc919077e 0x80c1a0492586aa 0x76c49286dc924f 0x1c1c48f8727005a) (w 0x247e0b284c4805b 0x1a7a492c11b1011 0x249439084b5069e 0x181c446402d805a)) (q (w 0x10442bd4925819a 0x24ae23283849253 0x201401c8433001d 0x12241e086bf07de) (w 0x5ac0b483bf097e 0xecc0a6834f02ca 0xb4404890f0e3a 0xfec22189088073)))) (q (q (q (w 0x53425f84890072 0x1c7401683b31012 0x2492016c923121e 0x13dc3798725034e) (w 0x1194333872d06a6 0x202447d83a508ce 0x6f424883850e3e 0x248c1d9802d07e6)) (q (w 0x13140a288088073 0xb601683f10072 0x122201cc19905e5 0xb448c41bd879e) (w 0x20142198826805b 0xbce38e83f507fa 0x1c7c40484b7090a 0x20141fa48fb805a))) (q (q (w 0x23ee47d8922924b 0x1c7439084911249 0x23ec38f84b70962 0xa541a048fb805a) (w 0xfe401289209247 0x1c8447d802d0d7e 0x242c47d49199232 0x1c8448c848b0e42)) (q (w 0x9b247dc91d005a 0x1212136c26f0332 0x1c7c25887210886 0xb647d802d100a) (w 0xb2137c063043d 0xb647d8913121e 0x15aa45cc8b90a41 0x131c29048fb89fa))))) (q (q (q (q (w 0xb40a488088a43 0xe6c0a583fa8293 0xe144028809005a 0x12dc38e83b30922) (w 0x12c439081490912 0x110c40241498e3e 0x39c014882707f6 0x37c47481490162)) (q (w 0x1c8425b871d0782 0x202435f871f0962 0xa417940df805a 0x37c3908901090a) (w 0x202438f84b70962 0x209c1fc4149805a 0x1244402802d0162 0x202425887210292))) (q (q (w 0x37c38f84b70e3a 0x51c01483f68297 0x52c24641479016 0x5242488805028e) (w 0x1c74404802d0d7e 0x1c7c2588721096e 0x102c401402d81be 0x51e30487c881bf)) (q (w 0x17320a4c41107e9 0xbce2cb814b8b3a 0xdf400086130c59 0x9d413b888086fb) (w 0x64e0c9800e8c27 0x11b2316c41d0709 0x1cfa35fc37f0706 0x1ff63fe87410962)))) (q (q (q (w 0x17b2404c3a10989 0x12dc3aa480b889a 0x12dc32648818e8e 0x12dc37148e98c9e) (w 0x12dc3a449018dc2 0x69c158490b8eae 0x1c34258870e921f 0x1d4c258875c9233)) (q (w 0x1b8c25886e4923b 0x19ac258866c9243 0x1d5c2588760924b 0xce0198384925b) (w 0x122a497c39b0725 0x164a498c49d0772 0x24ce218848908a2 0xd7a49ac32906c1))) (q (q (w 0xefc1fa49378bee 0x24ee24a85f09273 0x1b6449ec05f0c8d 0x6f60de848c927f) (w 0x250605983170241 0x250e25c80cb0271 0x13124a2c4ed09a9 0x182a4a3c17d0832)) (q (w 0xe6427b49498b66 0x13442c9494b8746 0x253e07a8942929b 0xf224a8c20b0bd9) (w 0x254e2448485009a 0x255614b85910b61 0x182a4abc60f06bd 0x16742e449598c22)))))) (q (q (q (q (q (w 0x2576130857892b7 0x257e00f839f006d 0x4f24b0c5010af9 0x40c23c4963927e) (w 0x10b4214837c92cb 0x119c230838486fb 0x8e427d857c8853 0xb541b1842d8b9e)) (q (w 0x25a622f892a92cf 0x14d2316c4170c59 0xe843c0838507ae 0x25b6030813a92d7) (w 0x19724b7c0f50271 0xda4b8c63d02a6 0x7604f809b003a 0x25ce1fd8023108d))) (q (q (w 0x182a40cc04d1031 0x151429849758ac6 0x165a4bcc3b512ef 0x18409e4895912a) (w 0x183429f86ea92f7 0x25fe06a845a92fb 0x13c24c0c0d50271 0x19f24c1c1ad0a0a)) (q (w 0x3cc4a14985866a 0x26261068130930f 0x1e124c5c14f0271 0x5ec3f9478589fa) (w 0x263e3cf86da931b 0x137a4c8c1ed050d 0x11342c944df898e 0x182a4cac5291327)))) (q (q (q (w 0x941fa49978b82 0x266e208899987f2 0x1fdc2f8830f131d 0x1b8c2e085970f0e) (w 0x2484373853f0b4e 0x23b64ca88ed0dca 0x23b647684d11325 0x23b44be845f0ddd)) (q (w 0xfd44cc839691db 0x11c4c881ee92fb 0x2646065845a931f 0x15141c249958cc2) (w 0x11da476c8ed133b 0xe2422b499f8206 0x25a24d1c6e11343 0x6b427849a58a82))) (q (q (w 0x9f42ca49a78a12 0x15143db49a98b4a 0x26b622184389357 0x26be278802b0725) (w 0xe4427c49b189de 0x13bc3d384f89367 0x26d63be83608f4f 0xfea476c9ab11d9)) (q (w 0x5ec33049ab8046 0x26de36c88a3059e 0xc324dcc5a10bd9 0x32409c49bb8206) (w 0x26fe3fb89b8937b 0x37c4e0c3b512f9 0xee448149c3870a 0x144e0e485129207))))) (q (q (q (q (w 0x27162d2827d0b2d 0x23b41c284a71371 0x27260af835e938f 0x23b43fb895b0bd9) (w 0x1bbc27e85b50c1a 0x271e37386eb138e 0x13f42da860d0b91 0x263c2d285969397)) (q (w 0x15ec28781fb033e 0x14dc1fc89990aee 0x7ba4c7c3b5080e 0x14cc18d83bd03f6) (w 0xe2426f859b0a62 0x15ec27d86e30b82 0x1b842af84170aee 0x1b9c47686b5131e))) (q (q (w 0x14521dec9c7070a 0x23b41de84df882e 0xfa21dec9c7070a 0x261436d498f80c2) (w 0xab24c2c10301ee 0x178c4b249c781aa 0x273622683bc92cb 0x23b44e7c44b0bd9)) (q (w 0x17b21dec9cd077a 0x57c45e49cd8932 0x14c402783c6917b 0x169c4e749d18a66) (w 0x275606a86d893a7 0x1e924ebc44b0989 0x1fdc2f649d98922 0xc540fe81ee93b7)))) (q (q (q (w 0x277e2e889b093bb 0x264c1c283cf0be5 0x166c298804f13ba 0x23b41de883109a2) (w 0x14042bb43bd8d6a 0x278616a89568d6b 0x1bba4f1c2c706c5 0x134a4dfc9bf0c1a)) (q (w 0x63414744d3831e 0x6de0c481b6851f 0xa3226bc18f09ad 0x62c0f7428d831a) (w 0x7ce0c581f283df 0x6ea0f8c18b03e1 0x63414841bb8312 0xa2e0c6828a8523))) (q (q (w 0x1f52144c18d0511 0xd6447e47d5831a 0x23ce04088f291fb 0x7724eec18d13b9) (w 0x60c0ef41dd8306 0x167e26d859e83bf 0x10ba13dc18504f5 0x6040d4442f86f2)) (q (w 0x13360c384cc8353 0x133a265c1870995 0x12d43c74187830e 0x1e3e0c7886e899f) (w 0x25b2437c5bf10f9 0xde41be487d8976 0x15a62a9856886fb 0x212a4b6c5c512fd)))))))) (q (q (q (q (q (q (q (w 0x1714305484b86fe 0x185630a800092ff 0x642000c6170001 0x18740c846178c36) (w 0x186e31d86328323 0x189230ec63b0c41 0x18c430a46218c76 0x631580008c2b)) (q (w 0x3a0c4c189001d 0x63c0074197832e 0x62e0c5800e831f 0x3a0c6c18d001d) (w 0x1b040074195832a 0x18ae34b800e8c4b 0x3a318c6cd001d 0x1b4400746338daa))) (q (q (w 0x19ee33d800e8c77 0x3a34bc6d7001d 0x190c00746c18d9e 0x1e003819e801f) (w 0x67a005c00b033d 0xdec266400d801a 0x132e1bd84ca833f 0x67a0c3c37b030d)) (q (w 0x1364265419f89b2 0x61e26c81868997 0x239a266c44712a9 0x16e43d1464387ae) (w 0x1b3e25c89808d9b 0x1f3a368c4b512c9 0x12c3c746d58aae 0x1e3e2dc88d68daf)))) (q (q (q (w 0x25b23d1c151129d 0x1edc1de47cf8972 0xef4213845691cf 0x1b841c486e70b82) (w 0x1b9c49086e31386 0x276a4a7c8e70706 0x253c1dc85310b1a 0x239e47383bd11da)) (q (w 0x10e24a7c1b50511 0x1f043da4955816e 0x16744ef86ef1362 0xed41c189550b2a) (w 0x14c41de87b70772 0x1ed647388ed09a2 0x15ec377836f1085 0x26fc2ca86eb13be))) (q (q (w 0xf3c26287b512aa 0xe0c1dc83cd076a 0x134429883bd0f6e 0x182a1dec8e711da) (w 0x134c2c947b58ab2 0x1134473c3bd1087 0xda42f848ed870a 0xe1422188ec92db)) (q (w 0x2c003818c91db 0x277e08189429303 0x22ea4f2c3cf07f1 0x177c30549e785aa) (w 0x25564aa859493d3 0x23b41c183bd09a6 0x24844cb48e791ce 0xf6c2bd49978dc6))))) (q (q (q (q (w 0x25564aa859293d7 0x265a4f6c5490a29 0x1b942ef86e70ab2 0x17324cbc3bd0dd2) (w 0x152426f49ef936e 0x27c6377860d0dd6 0x18a24f9c48f08e9 0x27c213dc27b0c2a)) (q (w 0x23b447389970b42 0x1b744f086608c53 0x494090816d02d2 0x1bbc2f98323062e) (w 0x16840a7859b0166 0xeec1e883cd098a 0x134c0de8593090a 0xeec24548e78926))) (q (q (w 0xf3418e848a932f 0x35422c49e18926 0x131423681690d32 0xe0c14186d913c2) (w 0x170421388ed0926 0x278637386290dc6 0x1b9c20b89cb0dd5 0x13141a589ee9397)) (q (w 0x27842ca859d1396 0x1b8c2e0849309a6 0x18a41de88ed11ce 0x1fe24e5c6ef0dce) (w 0x272c42289010236 0x272e31488ed0926 0x1b9c37185c10f69 0x1ba44e586db0bc2)))) (q (q (q (w 0x5a423647b5877a 0x21144808405098a 0x23b424983830f6a 0x10144d147b58c52) (w 0x23cc1fb49a38b82 0x32c37086990766 0x115c22c83870712 0x268e4d189cb8b82)) (q (w 0x10144f0c3b312f9 0x11a433089a31202 0x109c21b86e30f6a 0x18a41de86e711ce) (w 0x5ec23647b591da 0x1bac20b84c511cf 0x1bbc307860d0dba 0x23b431484930706))) (q (q (w 0x26fc37549a38f6a 0x164a4dfc3d7082e 0x10dc4e549ef8b42 0x1b8c33089ef084e) (w 0x17f44d189bf08d2 0xef426986e70f6a 0x1b3a314c8ed0c52 0x111c2cd47b581ee)) (q (w 0x156c4f448ed8b2a 0x272e436860a9347 0x1a624f8c55b0c15 0x1241e549f58276) (w 0x182a4fbc3fb07ea 0x156c4b489f98f82 0xf8c4a986e50bbe 0xef41c2844b0dd2)))))) (q (q (q (q (q (w 0x1b7416a835e93f7 0x1044262814f06d2 0x17c4191820b0a9e 0x25a433086ef139e) (w 0xef41c2844b08c2 0xe1422689fb0dc2 0x27f6065896e93f7 0x17c44ffc20b0a9d)) (q (w 0x27ea4e7c9cf1403 0x12224fdc3850886 0x10c44904a038286 0x1b6c45188bc940b) (w 0xd3c1a986dd0cfa 0x1bbc2448349020e 0x22f649088450cc2 0x27ec502846112d2))) (q (q (w 0x1ba24fdc3850896 0x1df43cd4a0593e2 0x263e201898e940f 0x1064504c1750989) (w 0x11c0f84a0b8952 0x283e44d857a941b 0x15ea508c5b90c15 0x1c42d4a1386de)) (q (w 0x148250ac00b001a 0x105c4e54a178a7a 0xd0250cc6e90bbe 0x26dc2d482030696) (w 0x283c4ed85f30af6 0x5ec36e89cb0a92 0x2864262814f02e6 0xe0c37787c108da)))) (q (q (q (w 0x129c1de86e90bbe 0x261409c49b793f6 0x26d24c2c14f0196 0x1b744c2869902d6) (w 0x11a40a7866106d2 0xf5c19186eb098a 0x16844dc85f10a92 0x27ec25386e3136e)) (q (w 0x26d607b8942930b 0x5ec0bb86610cfa 0x5644a149b7829e 0xd60e380349433) (w 0x4f20e3c32f0be5 0x54c0308a1b81aa 0xd2c34c867d0db2 0x275250ec11b0222))) (q (q (w 0x182a4eac7e5068a 0x287436d8a1f8bc2 0x261437283bd0dd2 0x1b8437187c10c8a) (w 0x105c202848b10da 0x124c1de8419079a 0x28764fd89850dca 0x124c262838311cd)) (q (w 0x1414101826691cf 0x15242bb857b0be6 0xd8c1a588a29443 0x23f44e585e10db6) (w 0x1f0423681791442 0xe0c31483bd0dd2 0x124c262814f0dde 0x1b9450e88e70dba))))) (q (q (q (q (w 0x1a621dec9fb130a 0x57c0ac867d020e 0x239e1a286d89147 0x116407984270911) (w 0x288e4c381bc943b 0x250a512c3cd0909 0x50c34c4a27829e 0x3cc2348661144e)) (q (w 0xf441eb848b098a 0x124c1de86e31372 0xef64fd89850dca 0x23ca4c2c4051201) (w 0xfe42428a27886e 0x261442289010766 0x27ec1de89210926 0x1984139878e877b))) (q (q (w 0x110c23086d90b2e 0x183c36e83450fca 0xe142d3845f0dde 0x10442624985877a) (w 0x1bac2a48a1293f7 0x284e307860d0dba 0x184436e85a112d9 0x1fdc2628a130dde)) (q (w 0x28a61de8985137e 0x28ae28085490aed 0x284c3778a290dd6 0x26144df8629098a) (w 0x1a621dec7f7077a 0x5b43718629936e 0x16cc2ed860a930b 0x26fe2aa860a936f)))) (q (q (q (w 0xfea509c0f908ed 0x28a60248003072e 0x28be4be8a2d8796 0x1a64518c0cb08b1) (w 0x28d622385f09467 0x28ca51bc3350be1 0x18a2519c66102da 0x2524377462982da)) (q (w 0x28e601181889293 0x27562d989d508b1 0x1b84209877d06b9 0x17c419189b70aaa) (w 0x13144ea86dd05aa 0x198422686eb0fea 0xe14371842b08c2 0x28ee37783bd0dda))) (q (q (w 0xb5451ec8970be1 0x53c51fc6290dba 0x1b9c16a87d09483 0x19845208a3a8fa3) (w 0xe14230844d0dc6 0x161251dc6ef0fea 0x54c09d4a418b3a 0xebc07c847a9487)) (q (w 0xcbc374867d0db6 0x10ac4ea4a458676 0x27561de86ed0dc6 0x108c32281631479) (w 0x275436e82d5098a 0xe14230844d0cc2 0x275651d86ef0fea 0x4ea51dc53f13a1))))))) (q (q (q (q (q (q (w 0x1a6433e806101ee 0x10ac4d04a3d8c8a 0x1b8c51f86609343 0x27540a78461089a) (w 0x275637787f5070a 0x272e37485d91395 0x23bc49d4a3f8f4a 0x29262ec860a948f)) (q (w 0x28760658a1d1285 0x120c40c899910b5 0x29364a186989497 0x27c2519c17b1465) (w 0x182a527c6e90bb2 0xcbc36d8a518bba 0x1bac2aa85b31276 0xc8c451835e94a7))) (q (q (w 0x1b72451c2d51276 0x122437088a314a6 0x29560ab894294a7 0x28fe2d98a3f14a5) (w 0x2932529c8c512a5 0x1b72526c14f02da 0x10442628a4d1146 0x19840798a3f14a6)) (q (w 0x118422686e30912 0xe144ea86e50886 0xef437686ef0fea 0x110c23088bc9147) (w 0x228e3fa83851146 0x1baa45ec5b313e1 0x268c37449d5937e 0x28fe065813c9347)))) (q (q (q (w 0x16ac500ca010bd9 0x294e0798488949b 0x295e1d580f30915 0xe1252cc5ab0bd9) (w 0x1b3a451c8a308be 0x176c4df4a5b81e6 0xa742f949bf8b66 0x17cc14e85b094bb)) (q (w 0x29861eb8a5f8bda 0xe12531c3cf0a61 0x162a257c4ad095e 0x80c2f94a65898e) (w 0x202e225880a94cf 0x140c2774a6994be 0x11de213847694d7 0x29b61ce83990aed))) (q (q (w 0x29be2bd83a30af1 0x13da538c4d10a61 0x16a42ca4a73835a 0x13da53bc27d14eb) (w 0x4c000450b8a16 0x18bc1f583e7007a 0x115c22d80a5085e 0x15041dc8530807b)) (q (w 0x10be0fe81ee814b 0x14ea317c3c50915 0x29e61e2848b0096 0x29ee27c839d09e1) (w 0x7c253ec3130be5 0x2a061008a7f809e 0x2a0e29f87af1189 0x134453883cf13a1))))) (q (q (q (q (w 0xe841d287da950b 0x2a261a186dc950f 0x2a2e2d4827f0b29 0x2a3624580b50875) (w 0x124c547c3b91206 0x18b42624a918706 0x119c51886609527 0x2a5e1cd8798952b)) (q (w 0x10e24cac4671329 0x173a54cc3c70012 0xe0c52f4a9b85aa 0x202426288a307ae) (w 0x1ba454389d4953b 0x176c37785b313e2 0x2a743fb84950dca 0x15244e549f18dda))) (q (q (w 0x1bb42d98a5f0a8a 0x297a4e5c3830dde 0x26fc3754a9d8a92 0x272e4e588a2937f) (w 0x122a483c555120d 0x2405a8a9f8792 0x2872550c9530876 0x100c4834a1d8b66)) (q (w 0x287434c816b0c8a 0xe0452f853d029e 0x27c44e584670cc2 0x1b6c1a186ed0dde) (w 0x1bac2aa860b0bba 0xf8c52f8aa10a7e 0xdfc37786ed0b66 0x241e37189cb0702)))) (q (q (q (w 0x16cc50eca871409 0x176c4ea86ef0bb6 0x1bb42d989070dca 0x1352483c9cb0dde) (w 0x1f6c4e889cb8a06 0x22f43774aa38a7e 0x241c24a86e50bb6 0x2a8c4df48bd8dda)) (q (w 0x130437288bd0dd2 0x241c3fb84a7092a 0x1bbc37683e313e2 0x2a1c3e089a2917b) (w 0xef440484950dca 0x268e4ea8907917a 0x1e6454487d10dd5 0x119c1cd83a50cc2))) (q (q (w 0x178c2ef86db0dd2 0x125437286ef1346 0x241c45e83bd1012 0xe244ca47d18f82) (w 0xef43e08a1c920f 0x2a5434c4995917a 0x1b6c4a98427069e 0x26542ef85e10dca)) (q (w 0x2a1c37187c10dd2 0x22f41de837f07c6 0x1bac2aa89f8932b 0x281c36e49a3932a) (w 0x26fe0a7816b02da 0x17fc4df89070d31 0x1f444ca86eb1346 0x119c33086e30dde)))))) (q (q (q (q (q (w 0x2a52483c8bd077a 0x1b8c1bf8953084e 0x177c37249f1877a 0x1b9c3cc86e913e2) (w 0x19844df8699120e 0x17fc233839b074a 0xf8c4ca86eb1346 0x1f4445e83bd0dde)) (q (w 0x22f425f87d0917b 0x127c24d83848fa3 0x127e01581b68937 0x22e245ec5490bd9) (w 0x122424584270756 0x13c424f84ee9173 0x241e1dc8384893f 0x13ba4cac5410a61))) (q (q (w 0xe6c4d849a38a0e 0x118c1c249bf89de 0x294c36749f188d6 0x15da50ec427140f) (w 0x3d41854a538a82 0x2a3654684849513 0x2a562a388710be5 0x175a552c10b0911)) (q (w 0x25da553c5ad05b2 0xccc2f94aa98772 0xcc42f84aab8a8e 0x151453e4aad8b5a) (w 0x2a445274aaf9262 0x1b944b486e30b7a 0x17ca527c6ed0fa2 0x2ace2a38ab1867e)))) (q (q (q (w 0x228a55ac1fb04cd 0x210255bc3810706 0x21f2420c55f0aaa 0x18b43ed4ab98206) (w 0x176c420860a9577 0x26862dd89a09083 0x1f4437185bd1081 0x294a420ca4f0dda)) (q (w 0x176c4ea8a538c5a 0x1b8c2de8969156e 0x210452786ed0fa2 0x176c37185bd140a) (w 0x166a420c6ed149e 0x205c4dc49d5886e 0x293e28084d2940b 0x2af61ed83d10909))) (q (q (w 0x17ba55fc3d50709 0x15244dc4ac18a96 0x2b0e2188817070a 0x1f4442084650779) (w 0x21062218a8c8fa3 0x14043734ac58f4a 0x2b1e374855910da 0x25f2564c42b08ad)) (q (w 0x1e92565c3f50736 0x244c2f64acd8886 0x17447989f4959f 0x27d61d98a8c91e7) (w 0x7ba568c3b50709 0x1cc1fe4ad38402 0x114422387a495ab 0x2936526838495af))))) (q (q (q (q (w 0xe1256cc38313e9 0x122a52cc81714b2 0x151452f4adb8936 0x11c1fc4add870a) (w 0x2b861e1853b15bf 0xfd2566c44b1599 0xed44ca4ae38716 0x292e05a8a4a932b)) (q (w 0x2b961df87a50916 0x2b9e19c83371429 0x69627f81a509c1 0x1fd227fcae70be1) (w 0x2cc2444ae9879e 0xfe2576c59715d7 0x168c2c94aef8786 0x1e4e1da879295e3))) (q (q (w 0x22aa579c3b507e9 0xdfc4e048ab880e 0x2bd640583849383 0x133a57bc53f150e) (w 0xa541444af981aa 0x2576282895c95f7 0x165a57ec59d0b2d 0x285442d85a90502)) (q (w 0x13dc2a588610046 0x29ba57fc5030aee 0xc5c2444b018a7e 0x169c21885f10b32) (w 0x2b1e563860a862f 0x26ca581c39107f9 0x10dc5524b05836a 0x6d41c884f6954b)))) (q (q (q (w 0x140c4d584f6960f 0x216c1c28391081a 0x12241e083b30862 0x70c27b49ab8916) (w 0x13bc1d287a69613 0x2a761c18a9c9617 0x1a624d1c38b1345 0x3cc479813b022a)) (q (w 0x70c0db48f380ba 0x2c3e1eb8384961b 0x17c42f683d713fd 0x142417085d69623) (w 0x2c562c687a69627 0xecc3fd8a4b0909 0xe440da883e962f 0x216c1448a15107f))) (q (q (w 0x165c18980b3052a 0x292a42dc84d0912 0x10dc1c289ab081a 0x152c2a4885b0862) (w 0x2bfa42dc5ed0be2 0xfec27783c10b1a 0xe141c5850307ea 0xfea4d5c5a7162e)) (q (w 0x10ac22c4a4b871a 0x1eae21587aa95ff 0x28fc34c4b1987f6 0x16f40658afe9637) (w 0x2c7e24989f4963b 0x25a4590c4931519 0x2c740a286989647 0x16f43308b19164b))))))))) (q (q (q (q (q (q (q (q (w 0x37c3fb84c50dc6 0x11a43e886e1156e 0x1fdc56e4b1988ca 0x198459284c495bb) (w 0xe6c1fd86e308ce 0x1f443708ab701be 0xfd421583ab13e6 0x37c56e839b0dc6)) (q (w 0x176c3e886e1156e 0x25224f9c6ed1632 0x27da58cc5db1632 0x21b458c4b258736) (w 0x27ce37686e513e6 0x16f428089c3158d 0x25a42a486e30aee 0x1b8455b80df08ca))) (q (q (w 0x1fdc54e4ac78fa2 0x1bb42ed8ac71146 0xe6c54389f69633 0x27cc58c8b2786fe) (w 0x1f443708ab701be 0x239c36e49f38dca 0x119437782d5059e 0x173c1de84670cc2)) (q (w 0x27dc3cc86e709fa 0x1f443708ab701be 0xe6c1d286eb06fe 0xef423287c10dde) (w 0x1b4436d47c193e6 0xef459387c091cf 0x1b8455b80df13e6 0x16c449d47c18fa2)))) (q (q (q (w 0x297c2a7819d0416 0x25224f9c49512d2 0x21b44f983b31646 0x2b9437486ed0bb2) (w 0x2adc06f87c1092a 0x2c6a4a4c7d10dc2 0x10a433086e3029e 0x228c1cd83fb00ba)) (q (w 0x1f0424a84c5162e 0x1f443708ab701be 0x156427986e693e7 0x5b4133860b0386) (w 0x21ac1fd809513e6 0x16cc2a583a50736 0x2c5c3778a5f1146 0x135c2ec8949158e))) (q (q (w 0x2b9437484c50dda 0x2adc06f87c1092a 0x27e2451c7d10dc2 0x252645183bd08ca) (w 0x4f42448a270d31 0xd2c36c80cd11e6 0x198437184c5029e 0xe6c1fd805d08ce)) (q (w 0x1f0424a88a3077a 0x1f443708ab701be 0x1b9c4d5885a91e7 0x2b94374886d0ab2) (w 0x1b6c2f0894890b7 0x216c57286e911e6 0x37c3e084951146 0x1b6e3e886e1156e))))) (q (q (q (q (w 0x13fe28785d109fd 0x285457385ad0be1 0x15dc2be854b04c2 0x11342eb44ff89fe) (w 0x5dc0be8a3c8f83 0x13123e8c14f02da 0x117c316485b86de 0x23ce23287f69147)) (q (w 0x1b943e88949898a 0x1b7430686ef0dc2 0x17b24d5c6db0c22 0x268437349f38ba2) (w 0x1bb458e87e48dcf 0x11a41de86e30cc2 0x1bbc36e89ab0742 0x1b94375860d0c22))) (q (q (w 0x140437346618db6 0x152437186ed0aee 0x1b942328969077a 0x1f4426246e78dc2) (w 0x183c36e83a50fee 0x17c23e8c6db0dde 0x18a426249ab8b52 0x27e636d860f0dba)) (q (w 0x123c1a188e70fc9 0x1ba41d786e313f2 0x183c36e87d10fb6 0x17ba374c6db0dde) (w 0x1b9c37447d18b52 0x1b9e33086e10dca 0x1b742f88af71489 0x1bbc371860f0856)))) (q (q (q (w 0x1b6c2fb8969089a 0x18b425184170dc2 0x1b9c20e83bd0dda 0x15da330c6e50cc2) (w 0x15da373c38507b6 0x1bac374c54913e6 0x131431486dd0c22 0x25a43fb84050dc6)) (q (w 0x198437286db08ca 0x13144c286e48c53 0x198430686eb0822 0x18a4377860f0dba) (w 0x104459387f70db6 0x18a4377860d0dd6 0x254a314c6610db6 0x152429f83850886))) (q (q (w 0x19144c786ea8cc3 0x5b40be84ff0d32 0x1baa27fc6db0bf6 0x13fc36e86110aee) (w 0xeac1e885ed0ba2 0x25a422f83bd151a 0x1b8424a84c508ca 0x29a227fc6db0c52)) (q (w 0x191624a83bd0cc2 0x254c37184271465 0x1bac322837f150e 0x1bbc307860d0dba) (w 0x12542fc84c509fe 0x2a3227fc6290db6 0x19864b4845f079a 0x1bbc322860d0dd5)))))) (q (q (q (q (q (w 0x13fc1d083bd0cc2 0x13fe31486db092a 0x117c24a83bd13e9 0x13fc314846512d2) (w 0x19162028968877b 0x142828397108d 0xdc419781210afa 0x24ec426848915ce)) (q (w 0x5b41c2844d0886 0x2c5c262817d02ee 0x21aa1b8c4950822 0x1044262837106de) (w 0x183436e86eb092a 0x13fc1de86ef0c1e 0x17ba1b8c6290db6 0x13442ca4397840e))) (q (q (w 0x13fe1e98058877b 0x18a601380b10311 0x1bda330c5df0dfd 0x87a36dc6ff0ab6) (w 0x155c3f446e183aa 0xb5438246e58aaa 0x239e268853a8ddf 0x87a4c2c3fb0ded)) (q (w 0x9141b049f380e2 0x3f4080861493eb 0x20f620d883c81fb 0x8ee11d823f0321) (w 0x1ada11fc5bb14a1 0x17ca4fcc00d0016 0x1b944c24a278946 0x1f6c38049858aaa)))) (q (q (q (w 0x156c37f83a10aaa 0x8ac27b4a33874a 0x156436c86fd147b 0x1f6c37f886b0aba) (w 0x29161d0839b074a 0x8b6011822d1619 0x1bcc065815b0279 0x1f412a869b0c8e)) (q (w 0x1bf42b086d90fd2 0x15dc116852909e6 0x1bdc1fa86090afa 0x2c74381422d80ba) (w 0x1bf434d879904ab 0x8b438085530dca 0xfd430483bf0df6 0x2914380422d8dee))) (q (q (w 0x1ea411686ff0aa2 0x1bdc23386630df2 0xe941cd83a11466 0x110c576422d8702) (w 0xe0c4fb844b089a 0xfec11a84f88dcb 0x156c37b855d0db2 0x135c37f85590dfa)) (q (w 0xf44117857a8fd3 0x1adc3f486e5070a 0xfd41fd80490112 0x1c042ae86d9045a) (w 0x1bfc2ad86f70aa2 0x1fa600389f88dcb 0x14cc4fcc2270db1 0x140437e84d50ac2))))) (q (q (q (q (w 0x1b944d285770af6 0x28ce29f86e4934b 0x14dc37b856313f1 0x2bdc54e83cf07ea) (w 0x1b944d28a330af6 0x27e62af86f6934b 0x28ce22684430b25 0x164c11785290af5)) (q (w 0xed41c2844d0886 0x269411683f507f6 0x1b642af86f70dca 0x1b62522c6fd0ac2) (w 0x20c437b82250ac6 0xe142a089950af6 0x291426884f91466 0x896372822d134a))) (q (q (w 0x1bda4d2c3350be5 0x1efa522c55515e6 0xd3437986f102b6 0x2b3437d8609068e) (w 0x1b6403e864700ba 0x1a6c2aa86f70aae 0x29141c283fb130a 0x89438085550dee)) (q (w 0x1a6a112c22d0dca 0x105c38046e586aa 0x1a6a4c2c2250aaa 0x18241aa894d04aa) (w 0x158c36c855f0dfa 0x95621486f90cc6 0x3cc1aa8a550d35 0x122437c86630c8e)))) (q (q (q (w 0x89448984290846 0x158c36c85550e02 0x8b44c283850886 0x110c2268254948b) (w 0x291437d822d070a 0x10441124255930a 0x1b624c2c2550dee 0x2614380855706aa)) (q (w 0x29162688a32930b 0x1c0404485570db1 0x11405a84070d6e 0x1e9424587a9070a) (w 0x244c1168acd077e 0x294612a86f7044a 0x95437b80df0449 0xd3426786f0956f))) (q (q (w 0x155c0ab80cb0db2 0x1c0432386f90cc6 0x2adc208841308c2 0x261434d8a510df6) (w 0x95611282550dee 0x26162a884110e01 0x1bfc2ad86f7044a 0x20c1fe422584aa)) (q (w 0xe14221884c84ab 0xfe4489822d080e 0x13444b54a518106 0x7ac56687a50876) (w 0x154c2a886fd0dfe 0xfe44898a510e02 0x1c0a4b5c0830012 0x18142688a519592))))))) (q (q (q (q (q (q (w 0x89437c83870c12 0x1bf437f81eb0a76 0x1bec38085530aa2 0x2bec2f8496b92d6) (w 0xfe4208896a956f 0x28cc528496b8106 0x2b9614a85f0958f 0x135c2cb834d156d)) (q (w 0x18243028ac6956f 0x2455b8225070e 0xe14221844d0896 0xf0c37d86f9045a) (w 0xede4b583c1076e 0x2b344b5cac90df5 0x13442a08703070a 0x18243028ae10a6e))) (q (q (w 0x1bfc1e18387045a 0x1c0411286fd0df2 0x1b642ae85610aae 0x1bfc1e18adf076e) (w 0x2ade1db86d90aba 0x18243028a4514a1 0x1bec37e8225070e 0x2adc2038385159a)) (q (w 0x155c37f87010df2 0xedc36c855d0ac2 0x1eac11243b7845a 0x1eae37c86090c0a) (w 0x150429b82270af5 0x158438086d9080e 0x29461da86fd0aa6 0x101c2a084e70aed)))) (q (q (q (w 0x8cc1fc4ab7932a 0x25aa573c537158f 0xed41c1896b951a 0xe1c26887030df2) (w 0x2b1c29d4aed87b6 0x18243028ae715da 0x1c042ab86d9076a 0x2ade1128a51156e)) (q (w 0xf5c538896b0e05 0x294437c8ab71226 0x18243028383076a 0x1bea4b5c225070e) (w 0x25ac1c28acd0f56 0x198a3d5c703045a 0x181421486f91322 0x264611283870c12))) (q (q (w 0x1bf42a98af70e01 0x25ac1c287ab148a 0x16044a247ab845a 0x25ae1df8ac4928b) (w 0x1a6a528cb210709 0x122408a8ab79322 0x8b41c2844b0886 0x156437e83910d6e)) (q (w 0x1eac37f83b7044a 0x294421b8484958f 0x2b1c1c183b30926 0x1bf41c886b7045a) (w 0x8943d586ff0ab2 0x2d424246b7876e 0x3dc5214a518916 0x1e5433f805d0c8e))))) (q (q (q (q (w 0x245434d84a907f2 0x112c4898385079e 0x157436c822d0c12 0x1adc37d87ab0dfe) (w 0xd8419185f28f2b 0x15242bd82391487 0x2a4c0a7817b0de6 0x8b42fd838308da)) (q (w 0x1eac37f85510e02 0x245455b47958f2a 0x1b6435b83b70796 0xede3d586ff0aba) (w 0xeda35bc33d0be1 0x261437f43b78f2a 0x15244b447958f56 0x156437e86b5122b))) (q (q (w 0x15443808795076e 0x25a21dbc7ab0dfe 0x14043cac45f14a6 0x157c37e855b0dfe) (w 0xedc37b85550e02 0x139c11385788f57 0x29a24c2c5310a6e 0x156c37f82271062)) (q (w 0x1b643d5855f0dfa 0x1eae1db86f70ac6 0x1eac2bd83cd1321 0x158c36c83550d36) (w 0xedc37b85550e02 0x1c042b186d9130a 0x1bfc2af86fd0aaa 0x8941db86f70ab6)))) (q (q (q (w 0x894116898515d2 0x157c37e855b0dfe 0x155438085630db2 0x1c0429f83b70dee) (w 0x1bdc2ad85550dfe 0x22c1fd4225876e 0x8b6404846c8117 0x10a21dbc4130989)) (q (w 0x29c09847ab9416 0xea400e40a7825a 0x17ca00ec09f03a2 0x6ea4c2c203040e) (w 0xe941c241bb8392 0x291455bc9bf1323 0x80c2bd4ac789a2 0x2bb62de8afe95cf))) (q (q (w 0x4a4095820900b1 0x2c361d7847895ff 0x2c5e07b84b50275 0xfe258cc38b0709) (w 0x76c2914b1b811a 0x2ca640b84889643 0x22e2595c4c70a4d 0x22e630186070c12)) (q (w 0xfd202bc20500ad 0xa5c1464b2d881a 0x2cc644c84f6965f 0x149a44cc89909f1) (w 0x93c4314b3383b6 0x29042f64b358332 0x2cde16388769483 0x17f459cc2c706bd)))))) (q (q (q (q (q (w 0x2bc0c64b3b8652 0x122c2228abe815f 0xa5c1444abf891a 0x2ce259ec59b0b26) (w 0x17f44f14b3f8652 0x223e303888e9683 0x13bc27c81c9036d 0x1d8420a86509687)) (q (w 0x2cea5a2c2450486 0x58449a4b3b82be 0x2d1e1d58526926b 0xd825a4c08710e5) (w 0x2b4c2984b4b8bfa 0xe9427b4ad38a76 0x2d3e1a4802c969b 0x2afa5a8c81506c5))) (q (q (w 0x2d4e1fe83f90732 0x8725aac3bf0a75 0x91c3244b57848e 0x1886310861696b3) (w 0x13825adc24513c5 0x2afa5aec1a70992 0x18c1104b5f8742 0x2d8e0ed830696c3)) (q (w 0x2d96011802509f1 0x122a5b3c245043d 0x122a5b4c1070942 0x39a5b5c43b088a) (w 0x51a5b6c0030012 0xeac292414780ba 0x23961c688e496df 0x2dc61c284311651)))) (q (q (q (w 0xe0424c8a351651 0x2dce28084f0946b 0xb43288b371249 0x53c0b6816b02d2) (w 0x2dd625887ed166f 0x13125a0c1631681 0x10a406f8b778952 0x1fcc3364b7988c2)) (q (w 0x2dd425887fd1682 0x13144f2842896f7 0x223a4f2c41300f6 0x19444f28925019a) (w 0x12c43fe87ed16f6 0x7444af488f96ea 0x27942be809d07f6 0x2d14328892d00f6))) (q (q (w 0x223c11c8243048a 0x2dd425887fd0fda 0x2236066888c83a3 0x1fb40e883490e41) (w 0xd243f641d18962 0x24940b18b5a911f 0x17f449a868916f2 0xd3c48c82470ffa)) (q (w 0x24b4328888f005a 0x12c43f684110826 0x2ba4262488f8ffa 0x223c3fb84c49233) (w 0x24b61c58b4c911f 0x69c48e81a1111e 0x1fb459b87fd03a2 0x90c1b041d18962))))) (q (q (q (q (w 0x7441a986fa911f 0x25220e8c4b10fda 0xe2c3fb491d8c8a 0x2cde32284c493cb) (w 0x74449083550fd9 0x24862fe879a83a3 0x15da5a2c4c90b0d 0x11f44aa4b758a1a)) (q (w 0xc6c187853b0be2 0x2dee2d085930b2a 0x2dec3ea89910bad 0x16842ca8593016e) (w 0x14e418a82889323 0x17b42f783cf052a 0x28cc4c845398a8a 0x16542c980b70a72))) (q (q (w 0xf4429d45398b42 0x100c3ce49918a66 0x19023cec5550c22 0x19325bdc06300e2) (w 0x2df65bd86a300be 0x4f25bfc4030add 0x171422c4b8180e2 0x3d43424b8381aa)) (q (w 0x1a3a5c2c70b0d46 0x2e1e38a86af01ea 0x1c725c4c5430a65 0x1c434f4b8b848a) (w 0x1c3194b8d8e3a 0x1c35d4b8f8016 0x18aa5c8c00d0016 0x2e4e00680070016)))) (q (q (q (w 0x1c005800d0fdd 0x1fc04287ee972b 0x2e5e53d839280ff 0x1c7a5ccc4d109f1) (w 0x13c25cdc7250712 0x111421c4b9d89a2 0x23c647885b0973f 0x14ca5d0c54b1669)) (q (w 0x2e960f08ba38a8e 0x15f25d3c54310c5 0x14fc2bc4ba98c5a 0x13141ec81309757) (w 0x6f41e441318952 0x16842f74bad891a 0x2ec61c486f6975f 0x36c01880c301e1))) (q (q (w 0xec41d6837c8187 0x17c41ed854e81b7 0x107c1c2437d8bde 0x93c5c943ad8832) (w 0x7845c443b184a6 0x175c1d285128833 0xf14087848a8a27 0x15be2ab856e9767)) (q (w 0x2ed603980790c55 0x2ede14d82930b29 0x2ee62b0824511f5 0x13c4277839910c1) (w 0x176c3534bbb8a22 0x23b41c24bbd8d62 0x14fc52e88c4977f 0x2f063fb85f294bb)))))))) (q (q (q (q (q (q (q (w 0x18b25e1c5010af1 0x152c5734bc58b4e 0x16ac41a893495cf 0x90c3fb862d0bda) (w 0x19e432083330d3a 0x2f0419c869f067e 0x2ca25e3c54b083a 0x23c1e380050242)) (q (w 0x21c427482370092 0xcfc19981fd1712 0x105c5e082030af2 0x18b42d58b35088e) (w 0x1a6420e87f70bda 0x26da047c54b178e 0x254c35388718966 0x1acc41a808f10a6))) (q (q (w 0x169c22385ab0d62 0x1fdc31684170bda 0x10745e086a30672 0x482047c4110a96) (w 0x108c0474bc7809a 0x284e2f18a12811f 0x2f262d683310bdd 0x1ba25e5c5e50aed)) (q (w 0x2f364798969082e 0x2d1a5e7c53f0bdd 0x2df410f4bd183b6 0x2f5617485d697a7) (w 0xe125ebc3af0d4d 0x4442444bd98842 0x73c1d2851697b7 0x13c4ee45d58baa)))) (q (q (q (w 0x2a5a5eec83114e2 0x15145384a97874a 0x29141c283b517bf 0x14242784be18716) (w 0x18342ab860a97c7 0x6ac5cb4be58d5e 0x2f842688b9303de 0xe741c94be7809e)) (q (w 0x2f9c0cc81e1093e 0x13440028281050a 0x80c5c9428197c2 0x2f9e28285f30af6) (w 0x145c0cc835103dd 0x25542d4828917ce 0x2a141e38383079a 0x18ac1c789b10a5a))) (q (q (w 0x13445f0804f0502 0x2fa6218899297cf 0x2f9c1dc8beb870a 0x1344140862b071e) (w 0x24cc1c24281809e 0x17ca5f3c4d10772 0xc7c1c78be7150a 0x2f841408315050e)) (q (w 0x10e2140c04f0a5a 0xee418ac393000a 0x10dc315431f870a 0xc7c1bf838f13a2) (w 0x13c140859b11da 0xa065f084d10a5a 0x2a6421b83c50c55 0x2645bd83ec863f))))) (q (q (q (q (w 0x2a661d588b10086 0x2a641e38aeb0c55 0x2e4c0e181ab0d32 0x14fc2a385e5104a) (w 0xc7c2c9859b052e 0xe3c1cf8a7b100e 0x1a8c1c383810732 0xa044c8853317c2)) (q (w 0x26445f5831f89a2 0xe4a1c7c4d10502 0xc7c1c783c70006 0x2f8426882811322) (w 0x29c4522899c8503 0x20c2140c39b0502 0x269c5c985470fae 0x168429c859504fa))) (q (q (w 0x21ac1c2431f89a2 0xa0618f8280871f 0x79c5a18a771725 0x13e40e4800303d6) (w 0x79e140879909a2 0x9fc31581b303dd 0x16a42c98595016e 0x7241008b93073f)) (q (w 0xa043cc84d109f2 0x6741cf499d83ce 0x79c14084d109f2 0x253e4a7862a873f) (w 0x253c00282851685 0x2f9434c494f89f2 0x168440f87ed0d66 0x10dc35385e30b2a)))) (q (q (q (w 0x79c0f0894f0b36 0xe7c5c981e50d3a 0x1e6426884f90392 0x23c2bd4a998502) (w 0x2645ab8640811f 0xe8c1d4862b16ca 0x1abc28b8a990aae 0x253c2ca85a1011e)) (q (w 0x7fc0f081e50d32 0x26741cf8b9303f6 0x7240d081d503ce 0xa043cc84d109f2) (w 0xc7c29f8b0a811f 0x134404785330502 0x79e2838384811f 0x182a0ffc3bf07f1))) (q (q (w 0x1f41fc4281900e 0xe8c28b431f8826 0x164405b828e873f 0xe0c21243a9852e) (w 0x37c1fc46998702 0x26761ef8058929f 0x2df254cc37f0851 0x2e4a575c4110846)) (q (w 0x1ac25abc2e905ca 0x2f863558b7b811e 0x15b25f2c5b50b66 0x5444de456d849a) (w 0xd2c1a9869c937b 0x1ade2d486b697cf 0x2fae130825b0fd1 0x25c37b83d307f1)))))) (q (q (q (q (q (w 0x1b6402e8071127e 0x2fbe2a285f297db 0x1bdc12f895f07f5 0x174038893f17da) (w 0x1a6c1a386d906de 0x54409d495f8692 0x1bc41a4869b01ea 0x11a44af86630686)) (q (w 0x257c5bb867e92bf 0x1be24afc96906de 0x55c4b14b778972 0x251c33186470196) (w 0x2ddc1a3846912d2 0x1be448983490d36 0xd2434d8b7712be 0x96412f87e892bf))) (q (q (w 0x2fb624b87dc92c7 0x3cc07a86fb0cfe 0x1bc41b7813b0f7e 0xd2434d893f0686) (w 0x14da5f8c963068e 0x10a45f9c3cd07ae 0x12a42144bf5898a 0x7540ed86ff17ea)) (q (w 0x54c331867f043e 0xdbc11c8bf102ae 0x1b642ab83430de2 0x1a6c49f8beb0e02) (w 0x258c32383470692 0xf8c40d86be92c7 0x259424a86fa9037 0xe141cd83f50756)))) (q (q (q (w 0x257c1a186f11036 0x123c1a4869b16ee 0x182a40dc36f0896 0x32c09f495f8f8a) (w 0x125437d86f90206 0x129c214496596ee 0x1c44b2866317d7 0xd1c36c881b0dee)) (q (w 0xd2434d83430de2 0x18b41d6826a9037 0x2fc607a830892cb 0xd1c40d84a312c9) (w 0x2ddc4b1819d0336 0x1bda40dc3490d36 0x266458d4bf580e2 0x182a58dc349068e))) (q (q (w 0x206c42d4bf78aba 0x2fe62d7838490b7 0xe842f983d70be2 0x206c5bb896306ce) (w 0x206e1a4869b10b6 0x246a3e4c55d0f91 0x244c5e085f107ae 0x12dc37c485b8742)) (q (w 0x2fee0b584c492c7 0x13fa321c2070c85 0xd1440d44ff8086 0x2ed603d8bb49037) (w 0x26024e6c5a71399 0x10345ba4981801a 0x2e0e25c8b8296eb 0x1efa576c4b115d9))))) (q (q (q (q (w 0x12cc4d047bf896a 0x6962dc81a49343 0x26d2564c5bd1591 0xe8459349b582a2) (w 0x286e25c8a1a964f 0x2c825bfc55516fd 0x18345dc4b218bc2 0x212e1c1884a9773)) (q (w 0x22a25d3c199174d 0x66c06148a98b8a 0x27861bf89e08187 0x28c24c7c4bb131d) (w 0x12c423d4a318972 0xc5e24c831697fb 0x28fa58ec4b51639 0x156c4384a3f8972))) (q (q (w 0x2ffe25b845690e3 0x283a591c45f1645 0x16e444c4c018c1e 0x259e30789669133) (w 0x396072800501d1 0x2c82074c4b11591 0x18445ad44b18aba 0x30e00280c29593)) (q (w 0x28c24c7c555131d 0xdfc5514a318b6e 0x2abe24e8aae9547 0x2922590c6110f61) (w 0x8042a74a498b7a 0xc002812096b7 0x301612b8ba89807 0x1e12603c3bf063d)))) (q (q (q (w 0xa427b47858aa6 0x1e6426889ae9813 0x302e1df8b52935f 0xae01584eb0375) (w 0x2ff20ddc637030d 0x145a275c3f90756 0x190228bc4f114f6 0x205c4cb4c0d82fa)) (q (w 0x13c0f74c0f96e2 0x7ba608c5330a62 0x20c4538804f03f6 0x114e22980c09827) (w 0x2ff260ac29d0bad 0x3434b4c178856 0x13e260cc0070016 0xf0c4434b97972e))) (q (q (w 0xebc2924c1b8006 0xf7e1ef805a983b 0x71a60fc07d0131 0x23c45604c218a7e) (w 0x340c74c238a96 0x622612c0070016 0xecc4b44c27801a 0x30ae2618aca9853)) (q (w 0x122a581c0891605 0x2dfc3204c2d8222 0x23c647885ee985f 0x165a618c46901c5) (w 0x91c5bf447788ee 0x30d612386409867 0x1a8a494c2611251 0xe2401e4c378712))))))) (q (q (q (q (q (q (w 0x30e61df897c807b 0x30ee358808f0d59 0x175c5ea82e51849 0xb641708c2497ab) (w 0x30fe25c866a987b 0x19aa492c4951249 0x4f2620c669096e 0x25442f8445588aa)) (q (w 0x122c079830c92a3 0x2c00386c09887 0x1c0c54c45801a 0x1c3624c47801a) (w 0x1bda362c00d0016 0x15e2624c745034e 0x15f2625c5d70bce 0x9842878c4d90b6))) (q (q (w 0x31462a48bc0989f 0x1fd2629c5ab070a 0x314c2f785f10a92 0x175a3facc4d0a1a) (w 0x1da2629c5ef0ae6 0x1a2262ac5610aba 0x4ec3df8c5781ea 0x314e62987f498b3)) (q (w 0x127a62dc4c90961 0x2d143184c5d8a02 0xa842df827918ba 0x96c2ec8c251036) (w 0x22d462283430d76 0x2c0038b8f0316 0x16842d68c25001a 0x313c1a38c530b3a)))) (q (q (q (w 0x2d8a3fac7f504b6 0x28525a2c2790bba 0x31145a28a15868e 0xcbc5c88323116a) (w 0x26044178b8f0316 0x340058007184a 0x2d163fa83370672 0xce45a283450fd1)) (q (w 0x175a5a2c7f5066e 0x15742924b638b42 0xc2a627c5e103b6 0x177443c4c538bc2) (w 0x315e0818c5690f3 0x2d14130850f1895 0x2d161b287f58fea 0x2d143fa85d30be1))) (q (q (w 0x1b141d786d0968b 0x741a48b1b16ae 0xdb417282e905d6 0x12bc36583cb00b6) (w 0x2e445a2848f102e 0x15cc28685710686 0x1c29f8c450a92 0xba42a5800b001a)) (q (w 0x2852175c7f505ca 0x1fd417482e50a96 0x316c1a18b9086db 0xdb4107849f0c62) (w 0x3114417863305d6 0x2c4c0800d000e 0x14f429f854b184a 0x1fd417482dd05ca))))) (q (q (q (q (w 0x170c0d388c085d7 0x20bc5c783431722 0x1fa415f818d0c62 0xb941748c2505ba) (w 0xba417280070fea 0xb94174800b0fea 0xba4172800d0fea 0xb741078c5d0fea)) (q (w 0x1fd417282e9184a 0x1fd417482e5142a 0x15e42e98ac085bb 0xb7419c825b0fea) (w 0x176438942dd85d6 0x32433542eb8bba 0x16fc156436d81aa 0x76c37f45d384f2))) (q (q (w 0x316c3ae47f58de2 0x3e40818678942b 0x2d1607b86809637 0x199434e80cb0e19) (w 0x198c06586f896af 0x2c0074c4b86da 0x34003863098bf 0x345c74c618016)) (q (w 0x1a7402f88d2971f 0x2c5a469c6490e22 0x17c3e44c6380be 0x1c140d3876e98cb) (w 0x31a620a857c98cf 0xfb2635c4bb07d9 0x31b62b0838900e2 0x26f2637c0d5055d)))) (q (q (q (w 0x5645904c7181ea 0x7945d14c7385aa 0xb1c0ac835e9747 0x158c038822098eb) (w 0x31e602f813c98ef 0x1d6263dc8ab0fb5 0x1ca263ec5bf0b8a 0x1d1a63fc8ff0efa)) (q (w 0x9a2640c5630aba 0x183c3bc4c838396 0x5643554c858c22 0x11342364c878cde) (w 0xe242af83ea9913 0xe60ce80389917 0x1d5a646c5e308f1 0x152c647c7550aa2))) (q (q (w 0x17c09d4c919566 0x1743df4c938206 0xee01d81de992b 0x88264bc3c50a75) (w 0x26ca01dc21d0076 0xb0c30c49b38366 0x29ec1c242c3859a 0x326e528818e9933)) (q (w 0x31f464ec4d10ea5 0x10dc46e4c9f8b86 0x328e03c88729943 0x187630b861d0351) (w 0x29420f0c1e11061 0x70c24f4ca5877e 0x32a61df8998994f 0x295e1858a570a4d)))))) (q (q (q (q (q (w 0x32ae03983c107f1 0x175a656c3bf1335 0x20544ab4caf8a02 0x6ac5f14cb18eb6) (w 0x1be463a866a97c7 0x32d620b84289967 0x15ea65bc0f50d0d 0x2243f34cb98846)) (q (w 0x32f61da85369977 0x11a43354cbf8a82 0xefc3f64cc1858e 0xf0465d4cc3900e) (w 0xe141cd8acb0f52 0x1eac3434cbb93c2 0x56c0aa866b0c9e 0x23b421c4cc582b2))) (q (q (w 0x5dc3ee4cc78b36 0x3d43438cc9892e 0x10144f04ccb81e6 0x333e5f88686999b) (w 0x1d3a58fc383163d 0x1d5a665c1031996 0x75411b4cd18aaa 0x3356267874e99a7)) (q (w 0x335e19e833f0d91 0x9345b1850f0ead 0xd7c1b082bf102a 0x14145d54cd98e3e) (w 0x17cc53784ae99b7 0x151c0f04cdd8a96 0x15442a987550ea6 0x220a0f0ccdd0eae)))) (q (q (q (w 0x20e466c48838b3a 0x9443ab8b630c9e 0x335c12981cd0396 0x12ac2f842518646) (w 0x93c12986c90b52 0x17c42d08b5099b3 0x12ac38f86110472 0x9461288cd90eae)) (q (w 0xef627e83bd0ea5 0x17843aa85450851 0x6ac2688a7a99b3 0x2ebc4af4cdf8ea6) (w 0x22ca4afc71f0c22 0x183c3054ce18c1e 0x33562508cd499c7 0x339609c82fd0c15))) (q (q (w 0x1d52673cb3b1379 0x154c3ab8bab0ab2 0x33a60d581c90ea6 0x4ec185805d19a5) (w 0x1d4a669c6090c02 0x14442ac857d1296 0x152429f83850eaa 0x33b65f7838499d7)) (q (w 0x15442a9875519be 0x1b246748ceb0eae 0x17c42f985a70b52 0x11843168cd099bf) (w 0x5cc3f984c50e7e 0x122c3a74cd18956 0x10a2677c0f30206 0x5cc2628cf187ae))))) (q (q (q (q (w 0x255c3ad4cf38bda 0xc8c38f8cf30b42 0x33d62a284d299e7 0x2d8c4dc850913e2) (w 0x33cc15f8815105e 0xa02679c4ab19ae 0x183c0b987f319b2 0x17cc2d0875b0f8a)) (q (w 0x1d5a140c71f0be2 0x11dc2f28a6f12be 0x1d3c3f685e30206 0xa0424784a1095e) (w 0x1c341288cd119e6 0x26ac36442518d4a 0x18441b1428199ae 0xa04129875708ef))) (q (q (w 0xb1c11c84ab130a 0xc8c63a42818df2 0x257c0f08cde92bf 0x78633586f90bf6) (w 0x257e1918cb30d49 0x1d6c3ab89151371 0x257e4af860f0c22 0x33466258ce51965)) (q (w 0xe6c49682350f51 0x37c5528cbb08da 0x183c66888070fda 0x16842d3875b0f8a) (w 0xa040f0895f0be2 0x3354386866b0d4a 0x1c7c38682511896 0x32743aa41e18d4a)))) (q (q (q (w 0x2242128c5510aa6 0x1c7c38686870652 0x11a43ad860f03c2 0x216c26242818e3e) (w 0x19ac07a8ce692bf 0xa0438f86a50d0e 0xa0637c870d03c2 0x327630784690eb5)) (q (w 0x323a220c4410b3d 0x1b222cfc24f1566 0x1d5c3aa825314ba 0x167e2cf85550ab6) (w 0x1d642ee8c7d0c15 0x167c65dcc9d191f 0x5cc3f9873f100e 0x1fca2cfc71f0df2))) (q (q (w 0x337e4038cd182e6 0xefc26584dd10b9 0x147430a87550c6a 0x109c09e858b01a6) (w 0x1d3c11b848900ba 0x40c07f8cef03aa 0x334c18380f301f6 0x177463e86c70e62)) (q (w 0x335c674875904f2 0x1d3a069c6f90be2 0x3cc08184270912 0x16742ee83090b12) (w 0x1d6413c8c7d01a6 0x69c70d0df2 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(14,70427603630808318149271692),(21,128106460790951),(22,12885680192),(25,954875282531164297),(26,900811744359817350),(28,1116998273120706712),(29,737845512785097024938428432422),(30,1315899153751596976281647478092891878289063970),(43,797222905616375946),(63,7084337941660231131200),(69,936862535235526815),(71,1094503917570736158),(82,1085496717980950733),(83,8117414157133615882380),(87,98416425255046),(97,55616823422433217888854151),(105,22107665599802069502596042387580939687056111829023),(109,2028466291749516073564784185065478),(111,14228791503),(112,936862532081139847),(114,100066162573463),(116,63228026216518),(126,122407096840658888262115334),(152,923341288442667156),(163,5276250742471822540847),(164,132505044336838),(165,1103452285571088440),(195,194621209395299),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(207,194621209362531),(210,4464607518428148195369),(212,10847144907794660253702),(219,819750800968704134),(220,1035923583082487942),(221,224308023345251),(222,120410617782426),(227,129757137608891),(232,14630510679),(238,10994736874783114616842),(239,10994736881380184383498),(240,40379195055179428066957572265531326496),(243,1121524415823773900),(247,837765199746654346),(248,1053937981860438154),(249,1053944578930204810),(255,1058466322915647630),(274,12214722614),(278,1117013668095328408),(285,122105197422654854925770786),(287,4722884457306845331515),(296,1094499511604994134),(298,932356186829086859),(310,1080969475564880016),(311,4058639506978097152017),(312,8855301946026721869968),(317,2312358119223893354409706884513798),(320,4929100958884207527704781770113056),(323,1094477525801844870),(324,837769598330101906),(325,1089973376620331187),(326,1089971177462849682),(327,1089973376486105234),(328,1089973376620322962),(353,123617129618052973334986786),(366,16712081601),(373,128655343706227),(377,73449991975810790912344120),(394,8043735295270669844679),(395,1094498968963555515),(399,113813010899089),(438,83566574952471),(440,11677712430),(446,1099010266178748588),(455,132505379897520),(458,72846340956976084891861126),(459,134153036505261),(463,1117024664621293736),(468,134704335896755),(470,14228791441),(472,8892141388779454971934),(475,120960171901073),(478,604188190085578584778334871638),(495,1067447680156934282),(516,116562259992721),(524,1085496717980590253),(532,1671321),(534,72845455053843351625728049),(535,851282595832750218),(544,1675405039931908148),(553,1103480874954039442),(554,35969011513273277734969358),(571,508942495779258400),(589,121510733349021),(591,8560329705972183711912),(599,14832697501),(600,486447590205251631),(613,194620672491619),(614,136355885244595),(615,409860003831472150),(617,15705358563),(618,16242229475),(619,16242262243),(623,9150670557827942686920),(629,515045623493308057539496787994),(639,111611974123661),(645,1040442028130115750),(649,9187577558973266985127),(650,9150670557827942711496),(651,9150666051479267508390),(656,8375371309099063795786),(668,1121529913650462902),(692,4722875449008146145360),(694,38689795687284129957158929),(695,4722875446807511826479),(719,329429888844025825395896664534247245791291),(745,517946396499173398),(746,16108036281),(777,16616688732438838669006218255830958086),(778,14942159955973048975366),(779,14315123789751604543522),(780,15089887040847405711394),(781,3187043),(782,2069053383298060412922936460328966),(783,990912328437547147),(784,11031603344631304355874),(786,80273610948675),(788,116009685147786),(789,711649014735487006),(790,16174973137),(791,1058466873409224843),(792,1035908187906162790),(793,1089951383434608754),(797,1080944184179867760),(801,130307833077937),(802,16711819471),(816,1053942376617959478),(829,702641815480746012),(843,1116972981198831736),(844,1080981022584717456),(858,1121528814205984976),(859,133605428207773),(861,837749804301860922),(863,16644677784),(864,1053922586415644778),(866,927840490828922958),(868,98967590600790),(869,981864992377716826),(870,544971292731129894),(871,391843406298734618),(872,414381198463688735),(874,508942495175229478),(875,1090000867430719627),(877,1053955574717079606),(880,770176012641493006),(882,100067302621214),(883,8892375600151817486536),(884,1121528813132054733),(887,9150404751430072582169),(958,864786795631353905),(959,126457662546031),(960,14228791499),(961,113813011112078),(962,544997684231815238),(963,131956831797359),(964,4058499894839557218321),(965,4722659247634904252433),(966,35667370426252419142180911),(967,544965794837291033),(968,6420237140058287759494),(969,1058459725644046478),(970,136905372819688),(971,4169392038360845123601),(972,1094503917638443206),(973,4722911454161906434073),(974,508963937799643153),(975,4722897968105123438651),(976,4722915986902954598494),(977,391845605254864921),(978,1058466873409683663),(979,9150666051479267770566),(980,116562125701262),(981,10537345169),(982,4058747597217511890986),(983,9039999100585275711690),(984,4722875425365424463904),(985,8855139778499468304443),(986,3357699264821437128733),(987,14161641672),(988,128657491705979),(989,16644882551),(990,131956831281259),(991,409860003831472142),(992,136904768659640),(993,136351656632407),(994,16644489335),(995,136354878374007),(996,481917598943272974),(997,460566288716981280709896552462),(998,113812742217870),(999,47833453879327),(1000,133606502006965),(1001,3468235601431167705102),(1002,837771247731761298),(1003,16375980203),(1004,121508920508480),(1005,132506923630800),(1006,120960977207450),(1007,136905506832562),(1008,132506923581642),(1009,103914385440826),(1010,12952387614),(1011,80273610948694),(1012,819754099772031030),(1013,55314591967526261657600136),(1014,14631026783),(1015,864771402066083904),(1016,121510733422799),(1017,13892845721),(1018,8633913996085943459883),(1019,1810632),(1020,990912328437964954),(1021,120410416455834),(1022,14631419999),(1023,87971198656603),(1024,14698152090),(1025,116562259992776),(1026,954878032853188672),(1027,13825720415),(1028,14765596832),(1029,1933525),(1030,120410752041120),(1031,74962330031147164536209588),(1032,1117005969500332110),(1033,100066162303006),(1034,1116998272918667321),(1035,14832853192),(1036,114363102093451),(1037,12953460790),(1038,136351925067834),(1039,136350046019614),(1040,12215066743),(1041,1116992773750186014),(1042,1080977170870689822),(1043,7084265876919165763648),(1044,1117025761380720704),(1045,1116998272918937664),(1046,133053792837696),(1047,136905506963634),(1048,1094504467595583658),(1049,16175046865),(1050,1116998271308406814),(1051,136348099592257),(1052,136352327802993),(1053,1121524407836917846),(1054,132504909906065),(1055,8892371088853662244999),(1056,1089992070801285322),(1057,1099011915446534354),(1058,95668115595310),(1059,62871780463815627174445190),(1060,7822356349788219818144),(1061,113813212414112),(1062,990912328639307915),(1063,1080992564033478686),(1064,1035941174596984862),(1065,1053955573106466846),(1066,8929061886975671803965),(1067,927847088032440384),(1068,136350046027871),(1069,1712316),(1071,8929278060856559296542),(1072,132505111175335),(1073,9150670557827942449320),(1074,131957099716711),(1075,16241320039),(1076,8486340030308973068315),(1077,16174882992),(1078,131957100232815),(1079,4280162592940209168439),(1080,4722911481653657034831),(1081,1040445877024571527),(1082,4501487472134567878682),(1083,3505174138770073845777),(1084,517946946456313882),(1085,8486484158686758821927),(1086,355801964828901393),(1087,4353949547791886106646),(1088,128656685744223),(1089,9039954005207722934328),(1090,9150639008432972570679),(1091,1035941727305842822),(1092,7711315545692685828144),(1093,4501523500931586908202),(1094,4464643538426188316697),(1095,4722659249833927507985),(1096,614076294640081469416294285344),(1097,797207507151323168),(1098,73753441059932999191552022),(1099,851250702679736352),(1100,69823804902845401987997718),(1101,797207507151290400),(1102,1116976274834137143),(1103,36876480744837932821069866),(1104,9150422825756194070571),(1105,16712081617),(1106,990912328639144095),(1107,4353895502947090292758),(1108,4722911482202070376473),(1109,132505379938511),(1110,4058747597217444741134),(1111,1058466322848465038),(1112,129207784038539),(1113,4722911454162376327200),(1114,132506923581610),(1115,9039454100151123853362),(1116,66499000446326461107552351),(1117,4722659249284775673885),(1118,134156593627341),(1119,38689795687284129957158959),(1120,4353949547791953354790),(1121,16376365117),(1122,134156593750236),(1123,7084261359569871495198),(1124,8744333213820420489264),(1125,4169459582458711384078),(1126,120410617757896),(1127,3800457151388492054542),(1128,136355885498548),(1129,4665414770292381391469059561095215),(1130,4353683833214512390169),(1131,4464643520833666670617),(1132,4353949547791953354774),(1133,36574359992890324420861974),(1134,990912328639144083),(1135,15839494325),(1136,1094495670428672202),(1137,134706416476306),(1138,1085481323139809415),(1139,1094503917571096746),(1140,113259362115600),(1141,1085497268072218825),(1142,133605831123122),(1143,851250702679670816),(1144,1117025764334076084),(1145,2040029),(1146,1058466323049865370),(1147,1049409090042642488),(1148,134155184119995),(1149,38690090848701209583083568),(1150,1080959577744744497),(1151,1080943079768596527),(1152,113261375381550),(1153,129207314825421),(1154,38690090871222506590363704),(1155,1058466323184050376),(1156,14228750535),(1157,131955220676703),(1158,9150449786876590481433),(1159,4353895502396998934550),(1160,1040445877025054862),(1161,1810641),(1162,16712081645),(1163,8744306190573187448874),(1164,114362834026656),(1165,16443343048),(1166,16711803040),(1167,120960239001757),(1168,4464539943539661078553),(1169,7084401006900636123292),(1170,121506236194840),(1171,7084401006900703273116),(1172,1085497266461483177),(1173,16711844044),(1174,127007486189734),(1175,13826056326),(1176,129207314784410),(1177,1094498968963555482),(1178,4722659249284238778385),(1179,553978492321464352),(1180,1058466322915647686),(1181,16376357052),(1182,6715263390866586460175),(1183,6715398548333900587023),(1184,6973675491067398676618),(1185,391830761847865369),(1186,124807925784691),(1187,120960037953681),(1188,16711811232),(1189,127007620407462),(1190,1099011915513651410),(1191,116562125734030),(1192,16376365229),(1193,8634067138824709456076),(1194,1099011914909565140),(1195,544971293066723360),(1196,4501537040870950027329),(1197,1103452285571088488),(1198,1085497268072095913),(1199,14765490336),(1200,1121528813870252208),(1201,100061934116918),(1202,7822360836893427728552),(1203,72845455022316501409726489),(1204,2040012),(1205,1090000317205668047),(1206,134155184119969),(1207,3468253615829677219862),(1208,5756068777307792465944),(1209,62871780463815627778539664),(1210,4722915986901679333423),(1211,129207784546506),(1212,129207784562893),(1213,3468343687822224572433),(1214,1035942277397692616),(1215,4722915982503632887863),(1216,98968060395688),(1217,1085494518957400233),(1218,14765400237),(1219,698105773145972761),(1220,71636972226331059244212372),(1221,725131219133743126),(1222,13893116057),(1223,508950193568473105),(1224,129207784546474),(1225,133605831123154),(1226,1085496717980852429),(1227,990912328303329419),(1228,114363102478471),(1229,132505044336775),(1230,1067447679351627914),(1231,36875705900513246224801823),(1232,517970588104056911),(1233,1121523315976560841),(1234,129757137559709),(1235,1121523315976364201),(1236,1121529913046130869),(1237,133605428265141),(1238,14631461010),(1239,8966176093294126809288),(1240,1044962122311254216),(1241,1040455772629491847),(1242,409875396927135769),(1243,4722911481653858386011),(1244,136905507045596),(1245,4501415413990170116127),(1246,3468235600881277681689),(1247,127558852821198),(1248,1058472370229600461),(1249,1058472370498035912),(1250,1121529911972389045),(1251,4353823445353052389407),(1252,4722659249834531463193),(1253,1090003616613032137),(1254,133606502260949),(1255,9003092100538456252620),(1256,8707921672962785788108),(1257,16309387477),(1258,1094498968963268755),(1259,14295892128),(1260,1058466323251216591),(1261,16376496328),(1262,851278747542053002),(1263,3357699267020460384281),(1264,1035948324778795213),(1265,4722659247085215547417),(1266,127008425763015),(1267,38690090632500384821911577),(1268,4722897968105995878491),(1269,1085489020191482032),(1270,9150670554527931408584),(1271,136905506963666),(1272,16711778457),(1273,4058639506978097152031),(1274,4722875425365692899360),(1275,8634058125577939419334),(1276,927841586246377526),(1277,132505916792992),(1278,28412966760142583349092377),(1279,1080994218401956029),(1280,1099010266179010764),(1281,990912328638931103),(1282,1121529913717514440),(1283,66499000698512643587309599),(1284,120960238985361),(1285,13758603409),(1286,1053937981860438159),(1287,72846488431803294284185632),(1288,4722915988552020639799),(1289,3468402267056396263453),(1290,569518308771681508286483882031),(1291,8744779075131332714570),(1292,391848903789723673),(1293,391843406298734606),(1294,66499000144567690397483039),(1295,4722897968105995878459),(1296,596756922519140291203741106320),(1297,66196437179697659841339417),(1298,990912328639324365),(1299,15839436988),(1300,8486439136441965019275),(1301,1121528813870252237),(1302,579425459663903088503338655944),(1303,70730646931628794983317704),(1304,544983389170819097),(1305,16309305557),(1306,120410818969754),(1307,134155184070813),(1308,91819019985034),(1309,8892389113699881304268),(1310,1044962120431968431),(1311,391830761847857166),(1312,71334740474159586953936978),(1313,8707854065082036518944),(1314,133606435250389),(1315,9002997466661761974304),(1316,4722884457307113766999),(1317,936862535436583047),(1318,9187559541275551695048),(1319,1121528814071783651),(1320,120960977551507),(1321,1085496718383546573),(1322,391830211756498961),(1323,4462672367416870753710247254646826),(1324,1121526064285843656),(1325,698105774689484831),(1326,132506923532469),(1327,1117025764334338260),(1328,9150675052630269108429),(1329,1062978719844114637),(1330,8375371313497579864114),(1331,129757137477805),(1332,136355684122844),(1333,1085494518957547718),(1334,132506990485703),(1335,132506990485680),(1336,1094504467595583690),(1337,1044962120432017577),(1338,133605830860978),(1339,133605830877365),(1340,1058470172011749515),(1341,127008761258150),(1342,129757137559707),(1343,1053953924913266859),(1344,1067481768171782315),(1345,8966203116540420317386),(1346,73450951463264434129682638),(1347,16175161545),(1348,4501275802401184669725),(1349,133605830910133),(1350,1089992070801293514),(1351,8929282598548832682189),(1352,133056679338189),(1353,132505916833952),(1354,129207381868717),(1355,133606435250377),(1356,1646745),(1357,4722911483302722936857),(1358,1117025764669882573),(1359,70730278001249820706291850),(1360,73148646153823889913397452),(1361,73148904475794366233428169),(1362,1094495670428213395),(1363,136904768413877),(1364,129207784661197),(1365,129207381745837),(1366,136903963140277),(1367,129207314784443),(1368,129757137445021),(1369,129207381631133),(1370,7084346957107501006992),(1371,1040455772965290188),(1372,3357663238223441420305),(1373,132506923630804),(1374,130306826453197),(1375,986403230916870298),(1376,134156593365165),(1377,9187573055922657452232),(1378,8929282598548832641226),(1379,1094503917571129548),(1380,4169256924873861890073),(1381,126457797533898),(1382,129207314849999),(1383,16376496337),(1384,1058462474557808840),(1385,8670987639222433071242),(1386,932356186828841099),(1387,1103511116020621519),(1388,1089992070801252557),(1389,986399382491603098),(1390,1117025764267163848),(1391,936862535503929483),(1392,1058470171206344843),(1393,1040445877025063113),(1394,134155184021683),(1395,132505111339181),(1396,14832722120),(1397,1085482419764977679),(1398,63228026216470),(1399,1058460275534053515),(1400,1121529913046376658),(1401,1058460275534569670),(1402,15839363272),(1403,16175161548),(1404,3357699267022003896351),(1405,851282596369686674),(1406,133604757094517),(1407,544755278406032920444406988938),(1408,132506923376816),(1409,1040445326933483655),(1410,1040455772629557383),(1411,1044962121035997319),(1412,1044962120431968425),(1413,1117024664487215302),(1414,36876185524866912287842330),(1415,130306356682952),(1416,1099010266179010769),(1417,1121530463137489065),(1418,614092315158198623128081989830),(1419,409845160357371918),(1420,1040448076048335047),(1421,711654509138894875),(1422,517963990765395993),(1423,133055605498061),(1424,508942495779250208),(1425,136905439797450),(1426,8634058125577939419337),(1427,132505782575305),(1428,120410617741466),(1429,8375371309098996416554),(1430,1085481323207401670),(1431,1103514961828012178),(1432,70126220825188147109748758),(1433,36876296263881447094837295),(1434,9150670557827942441133),(1435,136903963304096),(1436,4722659249834464378905),(1437,3505174140419878133785),(1438,8966135548799832473746),(1439,38688024570140332564652057),(1440,3505174138220385083409),(1441,8523413684433464967302),(1442,6862891406993494630427),(1443,7489927593560938135594),(1444,1040445877024710791),(1445,427877702755024928),(1446,127007083511974),(1447,10671087680),(1448,614076294640081469416294187040),(1449,986402131404865678),(1450,1058470171944542378),(1451,837756402310529047),(1452,6862837375892594237487),(1453,1080994218401956011),(1454,292188609947429304022713425967),(1455,120410550648986),(1456,4058639506978097119249),(1457,136905507012792),(1458,127008760782983),(1459,4169459592354651783182),(1460,120410080534685),(1461,8929210536005851103378),(1462,100065759912075),(1463,7489927593561005318186),(1464,1094495119666118810),(1465,1121528813870399654),(1466,1121528814205788361),(1467,100061933912095),(1468,113810192179353),(1469,1058472916629209118),(1470,927828394320977935),(1471,4722875446807444717585),(1472,3468343696068628963350),(1473,47834259185695),(1474,7600896314770914394139),(1475,8855274911783164182555),(1476,1085496717980573866),(1477,7600923311624432263215),(1478,7600923336362504347663),(1479,1089970077414260850),(1480,837768498281513018),(1481,810742502202261534),(1482,864790096045736000),(1483,1040455772562309254),(1484,1094503917571063974),(1485,1035933472713662528),(1486,1094503917638443174),(1487,121510666330258),(1488,1117025214175502509),(1489,129207784399021),(1490,129207784300717),(1491,9150670557278186635437),(1492,132506722140336),(1493,132506923630768),(1494,8634062630277010899082),(1495,136905507045564),(1496,7600878270131204579382),(1497,1058466873409249419),(1498,932325396946477086),(1499,133605830893749),(1500,4464621031976145002543),(1501,1085494518957547689),(1502,1089990967195295774),(1503,1094498967956816050),(1504,15839330492),(1505,1121528814205984944),(1506,134706483830993),(1507,7490215850328657715346),(1508,136905036882101),(1509,1103514415427985616),(1510,2040049),(1511,134156593750204),(1512,61357486846451205206925359),(1513,62265509529859517418168362),(1514,9187577554575019221164),(1515,8043492043707663343646),(1516,1085484072456257681),(1517,990912328639144093),(1518,73450951463264431981879470),(1519,1094503917571121354),(1520,1058432781501906974),(1521,1121523315976298665),(1522,1058432781971808286),(1523,12281397278),(1524,133605831172309),(1525,1810585),(1526,120407261946010),(1527,129207381893308),(1528,4501275802401721540637),(1529,129206643695786),(1530,7600878243190485016591),(1531,4722915986902551871535),(1532,134703866249397),(1533,120960239001745),(1534,4501415429385480650778),(1535,531472590289100870),(1536,72846488431799445993488416),(1537,837756402579759239),(1538,1085495067773624465),(1539,1058466322848276625),(1540,1044962118284271751),(1541,1058466322848104590),(1542,869283249371987984),(1543,1094495119397306507),(1544,8707921672960638042284),(1545,73450951463264431780536494),(1546,1121523863249158325),(1547,4501523517975896342554),(1548,1116991675178483832),(1549,1058472370161959051),(1550,36876296268389995665547306),(1551,62871780364736984255660168),(1552,1085496717578084539),(1553,9150675064173530349741),(1554,124806650757288),(1555,6641602578041531351174),(1556,136903896195275),(1557,126457730384033),(1558,990912328102273181),(1559,391232578466561740325857394718),(1560,1121483178768482438),(1561,4722875446807444709393),(1562,5829819707764255350814),(1563,7600770183740147687454),(1564,8671005662968268054728),(1565,1040418382992457758),(1566,1121521114201645228),(1567,83569259307032),(1568,113259898986520),(1569,66499000662503088290414634),(1570,1053941280395296874),(1571,810742502403670154),(1572,8486430115490425069607),(1573,100065758928919),(1574,132506721943728),(1575,486447588594638895),(1576,132504910102716),(1577,481918149437243418),(1578,128658296397871),(1579,981870484633411611),(1580,65892212976519090115174414),(1581,4243237584543737667631),(1582,75264524642109965081100456),(1583,54408008319304680359378960),(1584,1035926881885814886),(1585,3357519108191891464209),(1586,3947868970543292342289),(1587,9150620988537844391975),(1588,1085495067438088337),(1589,4058639521273291726862),(1590,31133308234819161901359135),(1591,4353823445353052291103),(1592,3468253628474060939289),(1593,4464621008332886630425),(1594,4722659249834464370713),(1595,355810761995763743),(1596,3468199572634148716561),(1597,1085496718383546575),(1598,16241319991),(1599,8855301942176215605295),(1600,128656685785135),(1601,8855301948225745174700),(1602,136355549028417),(1603,8486213926217247629345),(1604,136355885154456),(1605,3800452665383265624078),(1606,3468402267055859392538),(1607,73144734948615576544043063),(1608,8744747577974641778774),(1609,28413114334103419429838865),(1610,644064778452729887),(1611,1058470171944239243),(1612,1040455772965273766),(1613,8375812721792238305414),(1614,84121297272897),(1615,1058470714988478519),(1616,1094495670428459155),(1617,1040445877024596103),(1618,1058466873409659027),(1619,70126220951324129169359015),(1620,1058466322915647623),(1621,986402681496150155),(1622,1085496717511090311),(1623,1121530463808970936),(1624,74960485185533728843595808),(1625,55011733179172070818807839),(1626,16174948505),(1627,702608824829468699),(1628,132506990280849),(1629,599209224485431394481545371703),(1630,1062978718568915114),(1631,1085496716705767594),(1632,1121443590577791031),(1633,129206240657503),(1634,47283362340895),(1635,1094498968896159890),(1636,120409476538522),(1637,869242011042177051),(1638,126458535731405),(1639,47152608357867080206663711),(1640,13892821145),(1642,66798944198689412396343318),(1643,103915124400214),(1644,1067437232581427259),(1645,1085496718316142761),(1646,1085470876101877917),(1647,86871955939423),(1648,544971292731113504),(1649,4501550554418611208257),(1652,6494042136800492642390),(1653,596758735612577672987119837270),(1654,1058466872939839676),(1656,15906513049),(1658,130307564789965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20541b185670b95 0x14762fd871f0eb6 0x236400c81bf0c39 0xc9419382790d9a) (w 0x1d5c29f87550ab2 0x1d6c40a851d06c6 0x1d6463e86c70ea2 0x17cc38f85fb0df2)) (q (w 0x6619185f10b3a 0x15443aa8bef13e1 0x1b246748ceb0eae 0x324400c85ad0b56) (w 0x34c19185f10be6 0x1be200cc20f0e1a 0x1c3438f8c9d191e 0x15244f841bf99be))) (q (q (w 0x167c00c8cba8a3b 0x1c7c37c870d19be 0x1a9200cc2810d4a 0x1d6413c85dd17e2) (w 0x159e38f83290df2 0x1a1c2c4c32917e1 0x1774352871f0032 0x1be4140875904f2)) (q (w 0x224c38f40198e1a 0x224438f459f8bf6 0x164a42ec5fb0c3b 0x147405b875704a2) (w 0x26e42f8833d0512 0x1824069885d0b42 0x1c34300859f199e 0x34e00c82730d4a)))) (q (q (q (w 0x27c42c9850919e9 0xa2417680b716c6 0x26e42f8833d19ae 0x34c0df861d0b42) (w 0x82c49140d38032 0x18742d089b90be2 0x6406986870ace 0x34e38f8c9d0e1a)) (q (w 0x4bc2fa816f1339 0x2a40ce82970256 0xa4414580090166 0x946106899c837f) (w 0x2a4095812f02de 0xea459e80090166 0x6fc2f885f30b1e 0x34c19183290d0e))) (q (q (w 0x6638f870d0032 0x9cc13c82810eb1 0xab2069c6f90e1a 0x312c1638cb30bf2) (w 0x6fe33586f90d4a 0x2362140cc710d0d 0x942148c75918fa 0x2a4095812f02ea)) (q (w 0xea459e80090166 0x7842f885f30b1e 0x6fc19486870646 0x1c3406980190e3e) (w 0x34e0d982368153 0x312c16380a90521 0x1be438680190cd6 0x205200cc6a50e3e))))) (q (q (q (q (w 0x8e41ad80a988d2 0x12543f641b38e3e 0x1c7c054835e837f 0x128c2868ba88153) (w 0x18443ad87570fee 0x1c7c0d980a90c1e 0x6ce25586868153 0x2a638f80a90652)) (q (w 0x19ac6258cd50501 0x1c3400c81bf0152 0x1a9466286a50df2 0x117c54940198e3e) (w 0x661aa80188153 0x23120f0c1650459 0x11342f842518b3a 0x131423083ac8503))) (q (q (w 0xea62f087548523 0x8fa28ec5a10be1 0x26f437c45678ab2 0x17743ac459f8cd6) (w 0x217619c86c88c3b 0xd5c00cc3470031 0x4644588b529123 0xe12449c3bf15a6)) (q (w 0x248e2bd886b07b6 0x15fa4cec9d71526 0x11a41ed83dd003a 0x5ac21184c512d2) (w 0x91412187570c9e 0x312c157401d8472 0x2fc662582ac937b 0x84e10986051181)))) (q (q (q (w 0x312a460ca0b12d1 0x1e4c4b44c8f88d2 0x1c402f873f0c9e 0x332c1844c9180ba) (w 0x6ec0d243098d4a 0x613b86130002 0x13140d2c4a912d1 0x32765d587568377)) (q (w 0x22ac5e08bdd11d9 0x1344609857b14de 0x1d5c3aa873f0a7e 0x1b8c2ab855d0ac6) (w 0x327c29c4bdd8032 0x16ac4554c138df2 0x14fc35a8acf193f 0x155c2b187570e7e))) (q (q (w 0x11042c54cb38ea6 0x186c31c84cb0b0e 0x14e2220c6170c32 0x220c278461989a2) (w 0x31ea31cc4d10b2a 0x17cc25684af0a06 0x1d5c3aa873f0a7e 0x220e2ab855d0ac6)) (q (w 0x31ee2ae8cb30ea9 0x4d4659c3490d49 0x1a1c07a8cb2826b 0x32dc3524cbb8676) (w 0x32ec1b9834902e2 0xabc15f82cf0cd6 0x8741118239026a 0x4d60d385610616)))))) (q (q (q (q (q (w 0x8e427d84fd1939 0x4c00d822109c6 0x8e45d540138ac2 0x13f400b87570442) (w 0x61c27084e509f6 0x4c15782c30c6e 0x4d40ec81d70002 0x1b1c3a887310eaa)) (q (w 0x220a000c1a70ac2 0xcdc42e40138676 0x6e2848bd4802f 0x4d603580650c29) (w 0x17c20b8c0b70511 0x14fc2bd42c38b4e 0x13962b08ce289c7 0x1d5c327842309c5))) (q (q (w 0x18de11c82450486 0x2176307875506ba 0x131404e83a70fed 0x17409a86a502d6) (w 0x233c441c6c70e62 0x8ec3ab864f0846 0xd7411c82450486 0x9d413b885d03b6)) (q (w 0x139430786c70ea2 0x2a4a11dc1a70556 0x90c3ab864f02ea 0x139610e82ab848a) (w 0xbdc3ac85f10b4e 0xc8c0d3856104f2 0x8ec19486870956 0x217621184c48477)))) (q (q (q (w 0x8ec36648cf82d6 0x2fec1ab423b834e 0x108c2be85030fee 0x91412187570c9e) (w 0x1d4c307835d0472 0x1f1438f88150476 0x1be400c86e30eb6 0x2a5c1c24bab8e1a)) (q (w 0x8ec3a98545152f 0x1b8c3ad87c5102a 0x17c42d385f30032 0x1c7c19486870956) (w 0x9e43ac8bab0646 0x12c25fdc70d0df2 0x68c30b861b033e 0x169c5fd875509ca))) (q (q (w 0x2f742f985f10a7a 0x1d4413c82f70eb2 0x205411d87530d8e 0x64371875b0f8a) (w 0xc9419383230df2 0x2eac19486870956 0x32620cfc71f0e1a 0x1d6217bc4d10b4e)) (q (w 0x186c26582f70b0e 0x1b340d081a30c2e 0x1d543a986c70ea2 0x17cc2f885450b3a) (w 0x8ee255823b0eaa 0x27ea17bc4231411 0x132e3f687fd02ca 0x17cc29e8b6f1885))))) (q (q (q (q (w 0x132e25587570996 0x1a92272c4ab0be5 0x5940b986179896 0x113c4c4854e8c37) (w 0x20241eb842908da 0x1394156861b098a 0x76c28c84cb0aca 0x1be43e284ab0aba)) (q (w 0x67c11d855d0c16 0xc9c19483250d0e 0x20543078bab0646 0x1b8c37c870d0e3e) (w 0x67e3e2875b0032 0x1b8c2b08bdd0ea5 0x274c316423b8032 0x184a265c53f09c6))) (q (q (w 0x104c39f806f00d2 0x90432781911106 0x132c3ab823d048e 0x1cc4111821d0472) (w 0x9dc13a86c70ea2 0x1d4a034c2790eb2 0x1d640d081a70c72 0x5c3e886c8843b)) (q (w 0x14fc265825b04c2 0x613c8000847b 0x1d4c47383491985 0x75430580010eb2) (w 0x9cc3aa821d00d2 0xeda000c6f904f2 0x332c185406982fa 0x76c10ec3490d4a)))) (q (q (q (w 0x248a000c0010483 0x9043aa42758896 0x43068757047a 0x637c82790eb2) (w 0x1a94403898d1895 0x52c49d42418692 0xc8c30583490fda 0x169c54942778002)) (q (w 0x5ec54c87f70be2 0x32cc4de86f88997 0x186e19184cb0f8a 0x1b2428182610af9) (w 0x169c2d4862d070a 0x17cc2f8854b0a92 0x140c1cd84f68c73 0x69c3a986390fee))) (q (q (w 0x18343ab861b0342 0x1d6c000832304ee 0x1be413c87590f8a 0x1a94403813e8003) (w 0xbfc309806f0692 0x1cc410e81d903ae 0xa8c16686c70ea2 0xb3c335898d0e7e)) (q (w 0x201c306860a80df 0x132c1a481d78eae 0x19ac4c6806f0646 0x1d6411d8001059e) (w 0x1b8c37c870d04f2 0x67c3e2875b0032 0x1be1a483088003 0x1be415682410c15))))))) (q (q (q (q (q (q (w 0x32cc5f886f883b3 0x76430687570996 0x75a0ecc06f0646 0x19ac1a4898d0996) (w 0x1bc19181d9059e 0x1d6c37c870d0476 0x1be000819f0f8a 0x2634665859f0d0d)) (q (w 0x158c3a9873f0026 0x19aa009c6090ac2 0x201c4c681d78f1e 0x332c43c41d98d4a) (w 0x87637c87590d4a 0x22d42f784c7116d 0x7540ed87550a7e 0x1d5c10e8323061a))) (q (q (w 0x332c0ec860b0c1a 0x1d6c37c86a50026 0x29a2009c7590f8a 0x76624a84c519e2) (w 0x4a10ec4110af9 0x25d2009c6e30692 0x4a11dc73f100e 0x1c340cf800100de)) (q (w 0x6cc28e40018032 0x193a009c3230652 0x58c4a4806f8846 0x18443ab835b029e) (w 0x67e234866b06ba 0x29c2fa85ad0181 0x117c09883d907ae 0x5940dd896908d2)))) (q (q (q (w 0xc8c19486870956 0x1b8c00e819e8367 0x1c7c4488cc10366 0x400c86f90e1a) (w 0x67e2a68968803b 0xba400b86c9175e 0x10dc14441b385ca 0x20bc4aa82418b26)) (q (w 0xcdc00b850909a6 0x129c4ed851d0a8a 0x2d8c4b4846508be 0x7400085a10366) (w 0x17c0ab8136802f 0x5f42098948826f 0x312c11d81370c9e 0x1a9466584690cd6))) (q (q (w 0x332c43c86f8826f 0x216c4a441b38d4a 0xc8c2348c4b1316 0x332c09b85fd0366) (w 0x1d6463e83490d4a 0x1c34000801d002e 0x600c86e30df2 0x17dc3528cc506c5)) (q (w 0x17843aa871f0c6e 0x64371870d0002 0x17dc1ae4017902a 0x762f087550c6e) (w 0x13444498aa9158d 0x1b8c37c81a70ea6 0x1d642f087550032 0x42f1874f0bba))))) (q (q (q (q (w 0xbe436641378e1a 0x205400b8137003a 0x438f86f90eb6 0x5e00c86e30e1a) (w 0x26e400cc54512d1 0x17843aa8017003b 0x1d3c24a85dd0eb2 0x5e38680010bc6)) (q (w 0x17342e7859d0779 0x17dc13981378eb2 0x1d6411e87570bfe 0x42f087550bba) (w 0x6ce38680170eb6 0xa220ebc17b03ad 0x1674059893b066e 0x17fc2fb85cd026e))) (q (q (w 0x8f43ab85e30e9e 0x1d542ee8759002e 0x1f7438680010bc2 0x1be40d981d7026f) (w 0x42f1874f092a 0x6ce38680170eb6 0x276c3c087af1019 0x336440484c513a6)) (q (w 0x1d642f0875502f6 0x178c3a784950bba 0x1a940b6813683af 0x1be43ad82cf0366) (w 0x19ac2f1874f092a 0x1c34000801703ae 0x1d3c3ac8495003a 0x17842f185dd0eaa)))) (q (q (q (w 0xd44000c70d0002 0x22c40258b52802f 0xefc56981378a76 0x7ec10385368367) (w 0x8ee20d8bd883af 0x296211ec9f50ead 0x16cc3ac4277814a 0xab606c87e68547)) (q (w 0x23aa166c4d114ed 0x10842be42e58842 0x16b41be42f98a06 0xc2627e856e85ff) (w 0x1efa1adc4971411 0x5d40dd43bd80e2 0x1c4327873f0826 0x132e081813b1926))) (q (q (w 0x10c432782ab18c9 0x125c3ee848902ea 0x314c07980f50d0e 0x151421242ab83b6) (w 0x131440487ab0a7e 0x12ac0b985f30fe6 0xca416a86870cd6 0x183c1b083630646)) (q (w 0x1b8c38f875b0c6e 0x9ea2cfc70d002e 0x19403583250146 0x1efc2678c53061a) (w 0x16cc1a986a50206 0xa8436387310c16 0x15742f1860f0002 0xe12032c70d03b6)))))) (q (q (q (q (q (w 0x1943aa40a38a22 0x1b8c38f875b0b3e 0xa144ea4065802e 0x19ac0b9895e84f7) (w 0xc8c19482d50d0e 0xc96307836106c6 0x5d433589e70d0d 0x20f421184c50852)) (q (w 0x91412187570c9e 0x1d3c24a83250472 0x183c00b86e300ca 0x19638f870d0eb6) (w 0xd443df8c910dc5 0x438683530d4a 0x314c19486868b3f 0xd4c35281030996))) (q (q (w 0x1c7c00b86e303b6 0x167c3aa870d0002 0x31ea265c0650e9e 0x125400e459f8ac2) (w 0x186e5488968803b 0x4c155401d803a 0x14f45b78a8c8027 0x125449d85f30b56)) (q (w 0x1d4c4d38cd68557 0x295c07a84c90d0e 0x135c15583230616 0x17840ed80130eb2) (w 0x1b8c2cf801d0eaa 0x12541a986a506a2 0x19438f870d0996 0x11342fa401d8002)))) (q (q (q (w 0xca434384ab03c2 0x5a43ff40658646 0x15ec11c8b4a83c3 0x78403287fd0822) (w 0x1c7c00e87ed0e9e 0x9145a542ab8e1a 0x78403282ab0eae 0x1c7c386874f0fda)) (q (w 0x19600b86e3003a 0x15dc4c281cd0d91 0xd4c40384110af6 0x17b414e800103c3) (w 0xc8c11e84950be6 0x1b8c03284950be6 0x742fe871f002e 0x8f61a9800080cb))) (q (q (w 0xc9214ec01d0fda 0x10a433582d5085a 0x1c341a988070822 0x181c2fe871f0002) (w 0xa7424a875b003a 0x1c32032c0650a92 0xa7424a875b064a 0x1c7c0328757048a)) (q (w 0x78200bc0170dc6 0x25a2032c91511be 0x12544dc81e1963e 0xc9666689688557) (w 0x2932155c0190555 0x4c58f84d71346 0x19419282ab0eaa 0x1a9440383510dc6))))) (q (q (q (q (w 0x5c14e849506a6 0x1c7c000870d003a 0x5e20f87f68027 0x1f7200ec1790521) (w 0x1a92032c165020e 0x1c7c0098cc5047a 0x129431681ba8027 0x1ef44328768847b)) (q (w 0xa76164835e8523 0x1dea155c2c90cfd 0x1b3220fc5b70b7a 0x90c459442d84e6) (w 0x167e02f8a1a8997 0x292231bc50518d1 0x10ac5c146398aba 0x1b361c4878c8d8f))) (q (q (w 0x1d46429808f10a1 0x2f0a3c6c5c5138d 0x286a3d7c20b0406 0x2e3409e47bd80e2) (w 0x1d823ffc69f06e2 0x17450d483d8aa2 0x156c2a8874890cb 0x22462b087449107)) (q (w 0x142427b48938ac6 0x1ae03580fc916f 0x24562e285c10df9 0x224630589751121) (w 0x105428782630af9 0x25d65fa869a9247 0x1bbe44e86ef0cc5 0x227644e890d0ccd)))) (q (q (q (w 0x243662580cd0cbd 0x311a4c4c1e51711 0x167c325498b8016 0x16844aa459f8de6) (w 0x27562a28cbc938f 0x279e2ed85df0ee5 0x1c9a4fdcad10a61 0x155c2ae87290a7e)) (q (w 0x295e16487b09413 0x2b1e3a385d90e95 0x2d2e3a085df0e8d 0x1d22137c24304dd) (w 0x191a5b7c5630aae 0x90c5c4c65b0592 0x1c025d5c36106be 0x18c3254bd98d9e))) (q (q (w 0x2c5c3414bdd8e3a 0x1a3c07b876097e3 0x2fee07a86ce97eb 0x1efa621cc3b0d55) (w 0x1efc3904c4780be 0x31ee383869f171a 0x32463a780d50df5 0x279c3af85d90ec5)) (q (w 0x1c0068c5e93cf 0x326614b898098bf 0x327600180050245 0x32ce3c384d110d9) (w 0x319265bc0530251 0x22843ba4cbb8486 0xa9e1538c769143 0x295a65ec5050af9)))))))) (q (q (q (q (q (q (q (w 0x98c31b4a578c1e 0x330630889f48c6f 0x27a2665c5d90d61 0xa8c3ad4ccf8aba) (w 0x6d40c742a3883e 0x16fc5f0441f89a6 0x177c3b04be18b86 0x17143664cd38ee2)) (q (w 0xaae15586928d9b 0x335637b82c90e99 0x335e3f482c91831 0x24543a985c30df1) (w 0x1c006867a922b 0x16f43b6467b8016 0x1aaa433c8670ea6 0x18ea66cc6b30b6a))) (q (q (w 0x337e0058007001a 0x27ee1c2854513f5 0x1c82415c82b0c15 0x17743834ce395da) (w 0x339e0fd898a99cb 0x16ec37e4ce9839a 0x17846224ceb8b7e 0x17843b94cef9722)) (q (w 0x1d52678c2eb0e2e 0x308a679c7590bb2 0x230c1854cf58672 0x1ab464986549187) (w 0x17843a34c938e26 0x241438c4cf78e16 0x3092482c7110e2a 0x1bea67cc339066e)))) (q (q (q (w 0x33e267dc7650b72 0xcdc6774cfd8a12 0x17843ba4cff8672 0x178434e4d018e32) (w 0xcdc1be4d038d5a 0x177c3b24d05833a 0x30d43574d078eea 0x34264c08cc6986b)) (q (w 0x1bfa685c0f510f9 0x1dc2686c6f10bc2 0x9aa687c71503b6 0x1a72135c19b033a) (w 0x1c52688c70b00e2 0x17743584b5996b2 0x34565f0869a9a27 0x345e3408b170e1d))) (q (q (w 0x346634e85e30d4d 0x346e37885b90e31 0x1d7a68ec5b70e99 0x54c58b4c939926) (w 0x176c2f187169a3f 0x1c3c2ee87629a43 0x178c3324d219a42 0x16e43bc4d238cda)) (q (w 0x176c33a4d258e02 0x178c3784d278cda 0x30946844d298df6 0x1c3654d09801a) (w 0x19da695c00d0016 0x2572696c5b70196 0xe243b54d2f8a7e 0x34ce0388a3e9a63))))) (q (q (q (q (w 0x2c32665cccb0d59 0x8045384b0d8bbe 0x16dc3644d3591ce 0x347668e873e9a6f) (w 0x34e63a785c10eb9 0x34ee3b285b70e9d 0x34f634985b70d0d 0x34fe3ab85b70ef1)) (q (w 0x2b4a6a0c05f147d 0x133c3a04d43877e 0x26044174d458e16 0x254419b8cf91a8f) (w 0x35126a4c5a10a3a 0x178438a4d459702 0x67467a4d4b8ee2 0x353629f8c1099eb))) (q (q (w 0x353e38885e10ed1 0x354638885b50e31 0x17c32881030c91 0x1db26a9c13d0272) (w 0x1dea6aac5b30b6a 0xf4424545bb8b76 0x35542dd876e9aaf 0x35562d987788b77)) (q (w 0x1c326acc1ed0a75 0x1c61343a98752 0xe5c1be4c278016 0x1c2c2f18740872f) (w 0x144e2d085129ab7 0x1a226aec029125d 0x1c326afc96f099e 0x62c29d461d8c3a)))) (q (q (q (w 0x1dac2e087569ac3 0x1a2c2e086869ac7 0x196c031874c9acb 0x83610683de9acf) (w 0x24321efc20f18fd 0x12dc645490d8542 0x322e1978cfe98ff 0x31b267ac2dd19e9)) (q (w 0x17146374c6d896e 0x33fe2db85cc98df 0x23ea22ac60708a9 0x304c3e248fb8c1a) (w 0x1b362af86cc9827 0x308a4e7c4a3139d 0x16e44464c23833a 0x2fde2f08bf6911b))) (q (q (w 0x223a137c56304dd 0x56c63c488f82b6 0x6160c2861298f3 0x173a25dc4bb1701) (w 0x156444f46138b6a 0xf625b803c913f 0x2c3247dc55311f5 0x169c4e744b38966)) (q (w 0x132e30784ca939f 0x227a586c33f19b9 0x12d4667489f8bb2 0xf62e0803c896b) (w 0x10ec2228383153d 0x8044c54a9f975a 0x17c454e8bf89703 0x16dc32d4ccf902e)))))) (q (q (q (q (q (w 0x34dc60c4cdd8c9e 0x30de61b86aa9a6f 0x35a632c85dd0c91 0x19d46b5c5dd0cc9) (w 0x19c42f086649adb 0x19242f186509adf 0x35ce4eb846c9ae3 0x19b26bac6bf084a)) (q (w 0x35de353865102ae 0x197a6bcc1570c7d 0x544347497192e2 0x1e045464d7b8d5e) (w 0x5446bc4d7d898a 0x11845494d7992e2 0x1fdc40784c49aff 0x360624a8a68901f))) (q (q (w 0x31fa592cb251ae5 0x1afc5924d838806 0x3616058859a964b 0x2c0068189172d) (w 0x3e43ae4d87800e 0x12542624d898d16 0x1dac2af87489b17 0x15643b6477f8efe)) (q (w 0x18451f4d8d8ee6 0x1a2c4fe86aa9b1f 0x27f63a987110cde 0x364638985590e21) (w 0x364e3ae85590ebd 0x19ca6cac05f0ca9 0x8a41fc4d979af6 0x91c3c442298a6e)))) (q (q (q (w 0x19d40a886909b33 0x36762ad87449b37 0x315a3e5c7cb0d59 0x1d726cfc0f31652) (w 0x19026d0c7110bc6 0x35e44b8867902ba 0x1c542a9871092e3 0x344e689869c9af3)) (q (w 0x368e5c885dd171d 0x1c526d2c5dd0e21 0x36a63bb8da78bba 0x1dec6d5c5dd0e31) (w 0x2c6c62b86a69b5b 0x1de42a9876e9b5f 0x36ce16a8b209b63 0x1d026dac5df0e41))) (q (q (w 0x2bba6dbc74b0bb6 0x178c3654aef80e6 0xd4c35746cb8d76 0x325e0f58c969b73) (w 0x36ee39385d90e55 0x36f638385e30e41 0x1d826dfc4a10911 0xc2a6e0c7150bc6)) (q (w 0x15643934dc39142 0x13c56f4dc58e4a 0x371e4f6838495bf 0x308a6e4c5590ce1) (w 0x372e6a688b503fa 0xfd41bf83d10a29 0x101c6e34dcd93ee 0x7f46a64dcf8706))))) (q (q (q (q (w 0x157c3854dd1916a 0xa5c5724dd38e22 0x37565cd871c95cb 0x19d26cecd9d0ed1) (w 0x1da26ebc6710bb2 0xfd26ecc76d0bb2 0x157c3a34ddb9156 0x17d26cecd9d0ab2)) (q (w 0x15643564ddd867a 0x1144434ddf8d56 0x2d42cd4de1809a 0x10546554de38166) (w 0x37961a987ec9957 0x37a6f3c353100d 0x14740f04de98862 0x49459b41e1892e))) (q (q (w 0x786601849703c2 0x2cde4a883410be1 0x7826f5c5a1092a 0x7861a58de706a6) (w 0x7841a583531939 0x1ab425c875483c3 0x37be614848a9bdb 0x37c61a98325100d)) (q (w 0x37ce1df8abf1271 0x37cc0df87fb1499 0xe4427b85070a02 0x201c0f08df1036a) (w 0x197a0f0cde506a6 0x12e40a781731242 0x131451980de9be3 0x2b4c1c884d49be7)))) (q (q (q (w 0x37d600183bf115e 0x22e254dca9b0cbd 0x292c1c248b99806 0x37c46014df781be) (w 0x37ce24889331be6 0x13146c089ff10b5 0x1ac442f88b91be2 0x1aac6fb84911be6)) (q (w 0x216440384d3199a 0x12e435782451bda 0x10144e780de8923 0x13e443984d71173) (w 0x78424881b50722 0xd44422802d100e 0x12461a983450026 0xeac43989170a29))) (q (q (w 0x12444cd841111ca 0x78440386030c12 0xd444228ded03b6 0x4c25c8be706a6) (w 0x90c3e541e1868a 0x78402e80790c82 0x211401688070c12 0x4c25c835306a2)) (q (w 0x2b3406f41e1868a 0x7841df89990923 0x197a0f0c353100e 0x53c49089ff8852) (w 0x782490c02d0972 0x56433441e18696 0x37c6088812e9b03 0x276a0f0c1e11bc9))))))) (q (q (q (q (q (q (w 0x221a6f9c37f0a8a 0x18ac12283c1028e 0x211425c8be70d5e 0xd2c1a8802d0026) (w 0x9ec0f08ded068a 0x51e6f3835309a6 0x63c52887f11595 0xefc0f0834b1a86)) (q (w 0x122a6fcc14706a2 0x37e46f08dfb892a 0x379c0a381e1077e 0xb541ae41479bca) (w 0x1f9c25c862a86bb 0x1d4c25c86aa9bcb 0x1d5c25c86ae9bf3 0x24840ec8a9a9bfb))) (q (q (w 0x181c2fe885909fa 0x9143f68807163e 0x25a425c8845005a 0xd141a583510026) (w 0x1fb40a38807163e 0x28020a3cdfd1bf2 0x6fc42688e391c6 0x243f68807163e)) (q (w 0x24865b5848c837f 0x24ea54dc35115a5 0x29a40ce820b11a2 0x25ac2a74b6b892a) (w 0x2c7c24a8a6916d6 0x25ae08c861e8a9f 0x37fe1c183d11519 0x2b2a0a3c353028d)))) (q (q (q (w 0x10440f08de50782 0x12c2700c7ed028e 0x4c25c8be710be 0xd441a2834b108a) (w 0x9ec534853d1bda 0x12544b48af709a6 0x51c20889e11bf2 0x99a0a3ce010fda)) (q (w 0xd4c0a341e983d2 0x12c608c8996828f 0x122a0a3c1471bcd 0x122a4cbc3bb023e) (w 0x9ea4f0c3c11032 0x23c6f681db1656 0xeac0a386030c12 0x153c047c7ed14a2))) (q (q (w 0x12e45f389e11bca 0xd141a88013108a 0x1fb4403834b03c2 0x27845288de49657) (w 0x78459589690766 0x1fb424a88070fda 0x76c48b8a689657 0xeac661808f1bda)) (q (w 0x379425c8a5117ce 0xd444f08013108a 0x7843018609068a 0x23e40387ed0696) (w 0x2541a889e10119 0x25a41e8857d07f2 0x131404786b50a02 0x51c40387ed03c2))))) (q (q (q (q (w 0xd4c3f684951656 0x15ae122856a811f 0x245e4a983c50909 0x2cae0478411100d) (w 0x1c3638684b90d39 0x23a4ffc16313fd 0xfbc5284be7897a 0x29340df87a71bca)) (q (w 0x51c59581e109ae 0x23c40384050816 0x291a0a3cbe70fda 0x19044ff814715ae) (w 0x1df401680130972 0xd2c06f8351068a 0x2cac2fe87ed1bfa 0x23c40384050826))) (q (q (w 0x10c44ec89ce828f 0x10140a387ed01be 0xd4c0478b2b100e 0x51e5128952811f) (w 0x1a6a0dfc0c90ba5 0x2b120f0c08f16ee 0x300a3d3c8071986 0x1c667833d0662)) (q (w 0x8c27985030a0a 0x21ba279c8730722 0x24ec358885f0b3a 0x438681250972) (w 0x217e0f0808f1806 0x24ec03c844d1bed 0xd0c5ed831302fe 0x10a42798df910be)))) (q (q (q (w 0x153c2628b6b09ae 0x201c58f89690f4e 0x236c32f44f38912 0x1c3425c890d0d62) (w 0x13cc6f288dd0002 0x10a40f0808f0c0e 0x2c7c4b489e110b2 0x8bc42344f3900e)) (q (w 0xe6c43583fb012a 0x110c21d846d000a 0x25a42a784c509e6 0x13ce4038b1f0852) (w 0x1e9e32784b90c81 0x1c3425c88790d61 0x3cc0f0808f0002 0x13cc208854e8973))) (q (q (w 0xc4c25c454f900e 0x330c2f8848b0646 0x37c2a78a4d0b56 0x13cc208840b080a) (w 0xb225cc7ed100e 0x53c2bd8c0106de 0x5ec61f865e89e7 0x78416782c9005a)) (q (w 0x5f4650835683c3 0x8d401189731bca 0x11b41cd892d0f52 0x12e440389e1011e) (w 0x14862908a328a9f 0xeac1d984290a9e 0x12e43018609090a 0x26646f24609900e)))))) (q (q (q (q (q (w 0x1c3640389e114a2 0x13cc218853d0c11 0x13140f084b90a9e 0x21dc42244f390b2) (w 0x254117802d0f4e 0xe6c43587a906de 0x13cc2698a33070a 0x12e438683b30852)) (q (w 0x7840a78ded100e 0x185a279c859098a 0x52c500454f921a 0x17f4279870d0766) (w 0x13140f088070c0e 0x104445c414b90b2 0x12e4403814b03c3 0x201c614870c8297))) (q (q (w 0x52c40386450296 0x1e946f4870c8297 0x12e40a588071986 0x5f45be414b8fda) (w 0x1fb424a814a8973 0x13ce16a8c008297 0x1f22303c1431aad 0x58431e460980c6)) (q (w 0x23c4b186f68c2f 0xe0c21889528e1b 0x1fb659d870a8f4f 0x201e0af81630c7d) (w 0x19ca30bc6170cb9 0x2422c65702c6 0x52c04781d1069e 0x21661a7814a83a3)))) (q (q (q (w 0x11b42218a0303a1 0x205c0a584c502d2 0x2d240c7485f83a2 0x64c28b486f89a6) (w 0x53c3cb45178312 0x18be08c862e8f2f 0xd8a43bc15f06c5 0x23a246dc8fd100e)) (q (w 0xb4377816b0f2e 0x23c0a5816902da 0x1a1c25b86848f2f 0x1bdc5a0866892c7) (w 0x27fe48084b70486 0x244bc8971275 0xb41a7835513fe 0x5a40b5816d11d2))) (q (q (w 0x16a474c14b011e 0x27fe04b809d040a 0x125c25b87ed12c5 0xb400089250e1a) (w 0xd241a784671012 0x74442f814b011e 0x5140ff4a0391d2 0xe6c0a287a8944b)) (q (w 0x52c501885f0702 0xe0424a8a92948f 0x2b1652381d110be 0x1ea4045807b11b5) (w 0xe040a585fd0736 0x125c5628a0310be 0x23c377892503a2 0x236c52384c491b7))))) (q (q (q (q (w 0x52c5a7885f08ce 0x31041918b3890bf 0x17f425f851d0e1a 0x5a40b6802d029e) (w 0x20ba46dc85f0296 0x46c4378deb052a 0x25ac6148def14a2 0x12fc28e81d1144a)) (q (w 0x5b40b2885f11b6 0x14044df48db8296 0x425b87ec924b 0x7a23f6c70d011e) (w 0x14cc2bb81cd03f6 0x30a454641e98af6 0x217c25f845f11d2 0x131246dc1d111b6))) (q (q (w 0x217c46d8465102e 0x45c31d485f83a2 0xf2c1fe41138226 0x236e24a81d0822f) (w 0x217c3168443028d 0x242a474c8db03a2 0x21d23cbc8e90f2e 0x17cc38589010646)) (q (w 0x41eb84b706aa 0x110c079811b070a 0x51c3cb88090fba 0x52c04786031102) (w 0x23e46d81d110be 0x10a225bc34f0e29 0x113406f4603880a 0x23c20284111402)))) (q (q (q (w 0xb2047c85f11b6 0x5940b689630fda 0x26e23cbcc410296 0x25a4591887587ae) (w 0x51c3cb87dd0906 0x74424a808f10be 0x10442058a4c828f 0x1254047885f080a)) (q (w 0x21640a3479783a2 0x11a404741478f2e 0x1fb44b1408f828e 0x196032814a828f) (w 0x23123cbc391115d 0x23c24a885f178a 0x258c12288768fdb 0x1944858901058e))) (q (q (w 0xd54016870d1882 0x52c2fe87ed0692 0x1922fec7fd092a 0x16344bb4065892a) (w 0x109440687811be6 0x5a400e88090d32 0x217c0a587ed0bfa 0x17f604787fd092a)) (q (w 0xd3c01681471881 0x1ff4032814b0692 0x5a430d81d8805b 0x52c3fe85fd005a) (w 0x12440e8402d811e 0xb642f808f005a 0x1a02032c8070c2d 0x1bfa047c66502be))))))))) (q (q (q (q (q (q (q (q (w 0xb450841478b72 0x746016860a8297 0x1dc22fec89d0de5 0x357a305c8830aaa) (w 0x55431f4617805a 0xb44cf461b82b6 0x1fb6016882a8e1b 0x1ff635381550d11)) (q (w 0x1a0c33381510d3d 0x20ae0ac865c900f 0x133a0a3c1470ee9 0x156c39348598192) (w 0x76c4f9485f8e3a 0x98c12e8d2a90ef 0x236e1ea89ea9103 0x23a638e855f0e49))) (q (q (w 0x236e1e781d711b5 0x240639685b50e49 0x182e441860b0e8d 0x220e3a285c30ded) (w 0x20aa485c1770375 0x170c0e8482b82aa 0x1a8c0ad864c92c7 0x183c3a6496b8e3a)) (q (w 0x183c39049778e3a 0x3214394499f8eca 0xef41b848399072 0xb409c49eb805a) (w 0x27ce12b82f88273 0x1c323cfc02d0f3d 0x18343a4470d8bc6 0x18343b84a038e9a)))) (q (q (q (w 0x18343b04a118eea 0x18343574a258eca 0x18343b54a478d66 0x2a1c1c24ac58ede) (w 0x1834201865a9647 0x2ce606481389657 0x134a3d9c7b30e51 0x57c33c401b8036)) (q (w 0x201e403882b0cbe 0x20ae5be83df043d 0x4ea3d0c02d0f41 0xb423a413b805a) (w 0x22de0d588b688eb 0x224259dc0f30275 0x8e45e94891805a 0x2d260ad887c9683))) (q (q (w 0x2d3e3b581a70e01 0x25ea5b5c0710275 0xb43e9497b805a 0x27a601689e88fa7) (w 0x2c8e25184a71645 0x2d8632583df16c1 0x19025bbc0c90975 0x1d225e2c67902c2)) (q (w 0x177c3364be79642 0x198437d4c3f8ce2 0x2f5e5eb86ac8cc3 0x351a620c53f1781) (w 0x35444824c85984a 0x2f1630d8bc4920b 0x330e2dc85bf0ef5 0x330c38185b30e09))))) (q (q (q (q (w 0x1d342ad87749987 0x4f6016813c9a8f 0x4fa22bc02d08ad 0xb423c413f805a) (w 0x116e016845a88f3 0x116222ec02d08b9 0xb423d4459805a 0xfa601683e888f7)) (q (w 0xf9a1f5c02d07d5 0xb41f643e7805a 0x25be016896e87db 0x26da4bfc02d12fd) (w 0xb411f49b7805a 0xdc60168370847f 0x2922509c02d1425 0xb450f4a49805a))) (q (q (w 0x31660168c58943f 0x31c2646c02d1919 0xb45fb4c71805a 0x159e016856697ef) (w 0x1ffa31cc02d0c71 0xb463c47ff805a 0x2566016895898f3 0x354a649c02d1925)) (q (w 0xb44fe4d53805a 0xb60168d4493fb 0x15ec4be83d11459 0x1ba44b44d458822) (w 0x357e1a486b09aaf 0x54c6f2c0f50275 0x37a62fc84589bcf 0x153e625854f0d35)))) (q (q (q (w 0x30a62088c291595 0x11626f5c34f02fd 0x234c3784ded8a9e 0x37be213845691a7) (w 0x17e46fbc0cd08b5 0x37f621384589bf3 0x15ea700c54f0279 0xf9a701c54303ae)) (q (w 0xe2422e43e78756 0x381e62c8d169c0b 0x116a704c0cd1bd1 0xeac1f44e0b8bf2) (w 0x37e2707c4851c1b 0x15c44e84df98712 0x133c5a24e11882e 0xd140004b458272))) (q (q (w 0x38561a383709c27 0x1aaa70bc05f0279 0xa9c5904e19915a 0xd541b84e1b848a) (w 0x387e1a683709c3b 0x1a42710c32313e9 0x17e41b14e238f56 0x389e0ab813c9c4b)) (q (w 0x2b243764e2980c2 0x19d41a483550e56 0x38b620b8a2a9c57 0x38c64338e2f92d2) (w 0xdc2719c0f30271 0x26d43b14e3586a2 0x11a434888170cea 0x191426281bb08ca)))))) (q (q (q (q (q (w 0x38e602e813c9c6f 0x38ee63e83450e05 0x31f4381834b10a9 0x27d64fa8e349c7b) (w 0x17e471d872b1c7a 0x38c43bb8c7d0e06 0x1ac43ac8e37029e 0x31f41a887029c63)) (q (w 0x38ec63c86ec9c77 0x1cac33a86590196 0x38c40bb817302ea 0x38c635887591c6e) (w 0x1d2c69984690ce9 0x1d64718c6b11c62 0x55471186749c6f 0x388e3588e3702b2))) (q (q (w 0x388c32c815b1c61 0x1c0c71a86b10eb2 0xd143954e2398fa 0x388e63e87031c46) (w 0x388c63e83530e05 0x38c63c586ec9c47 0xa8a71bc07307f5 0x37943484e239c46)) (q (w 0x38f61a587029c77 0x4ba71fc0711c69 0x240714e418156 0x152c5c74e438006) (w 0x1ad410389609c8b 0x391e2ab81d0840f 0x4fa724c56303a1 0x1c409f4e4b8206)))) (q (q (q (w 0x393e25584c49c9b 0x3946727833b10b5 0x366c6af4e53829e 0x54c6af4d9b9ca6) (w 0x1a4413a82650cb2 0x53c54c84c5095e 0x32d66cd8cb51b36 0x1d2c6afc55503a1)) (q (w 0x15440e84e539c46 0x12ac4af4e558ee6 0x11a4530842892bf 0x32d400e84c50d32) (w 0x2fac6cd814f0fe6 0x2fac00e4a619b36 0x4a405e880e996b 0x19640b0869107b2))) (q (q (w 0x11842148809196a 0x1cac5f5814f08d2 0x2fac0a784c514c2 0x183c5b781d0817b) (w 0x10a43bd8417080a 0x2fac71184c508d2 0x1bb408281071a42 0x58434880bd06aa)) (q (w 0x19640ad86b1029e 0x2f6530872b196a 0x1ddc082c6111c8d 0x1ac471184ab119e) (w 0x1a440b1865902b2 0x1cac05e867502be 0x5643588e1d14c2 0x298439580bd0cea))))) (q (q (q (q (w 0x57c2558690901f 0x298439580bd0cea 0x34840838dbe9b37 0x113440785f1066a) (w 0x366c26283ad0886 0x57c35886590d22 0x2f433a815902c6 0x2f60a78a610e56)) (q (w 0x118433a89430eb1 0x36fc07981070d62 0x3482407c443017a 0x203e226880f146e) (w 0x247a530c34f0d61 0xd3c6908b690f02 0x36fc3b14d9b901e 0x11640798471084e))) (q (q (w 0x196433a80cb14aa 0x1d64262817502e6 0x1e046cd86b11c46 0xd0c3954a55901e) (w 0x1c0c3de874a9caf 0xe6c3ac834b07ea 0x1bb45f783850742 0x1d2a3dec0bd069a)) (q (w 0x1ef44f34e5996d6 0x30b46cd86b1066a 0x34823dec80f14aa 0x203c52a87bd151a) (w 0xde1d380368f7b 0xd72407c07118d5 0x17c43bd86750646 0x1844122845f08c2)))) (q (q (q (w 0x1ac21aec44d0896 0x2ca445280f31286 0x388c0e88cf113ce 0x1dec33a80bd0c1e) (w 0xe0422f84610eb2 0x23143b9855d0886 0x112c226835d0eee 0x366e6c681d086bb)) (q (w 0x27445c78cdb09a9 0x2f0420a83310666 0x14fc2718b010836 0x90c12286590eee) (w 0x396e69089e70472 0x268c0e287c10709 0x24e23e0c50909e2 0x366272ec3a10736))) (q (q (w 0x46c2454d998aae 0x39866c187289cbf 0xfaa731c1570ccd 0x39843254e658806) (w 0x11d621584749cc3 0x192c5ee840307d1 0x39a60668aec9ccf 0x2f02735c411040d)) (q (w 0x2962736c53f1602 0x1a7a20dc4210836 0x25ec3254421963a 0x294c2828dc69cdf) (w 0x39c61bf8383082e 0x1aca739c0a31575 0x2dac1b84e75979a 0x39e626b89be9cef))))))) (q (q (q (q (q (q (w 0xf1a23ac3ab08e9 0xf9c2424e7b879e 0x264021820c87cf 0x95c60f409987f2) (w 0x39f65738266983f 0x39fe38c860f0e0d 0x3a06395860f0ef5 0x3a0e3bb86110e55)) (q (w 0x262a4f2c9e513ed 0x1bca173c2ed05ce 0x1ad44e04e8595f2 0x3a1e5ba88ab070a) (w 0x15f42a4850d145d 0x1436271857b12c2 0x4e2517c2790f19 0x119441c4e898a9e))) (q (q (w 0x1ea40a2817e9d17 0xe84262839b0702 0x1c9a746c467092a 0x37c2747c7750c1e) (w 0x3043e48e7f066a 0x99c046819b000a 0x37c602e823906e2 0x3a4660c860f1729)) (q (w 0x65c0858e410911 0x94c0448e91067a 0x3a3448f8e8f1be2 0x21ac232849508ce) (w 0xe6c49c83810f52 0x15dc2a584ff0782 0x2c9c74583a1074a 0xe041cd8e8b1bb6)))) (q (q (q (w 0x4940a0817e9bb7 0x1044262842907f6 0x2ca440b844d0be2 0x376c1d983850886) (w 0x4940a1817e9be3 0x11342f884c50852 0x110c5948df107de 0xecc6ed8817070a)) (q (w 0x50c4b488388287 0x2b942ca41438766 0x397c258886f0682 0x37cc092854d02fe) (w 0x131450285a10a3a 0x294406f8a8d070a 0x11a424a845f0916 0x21be0a18ddb1072))) (q (q (w 0x29442218ac30875 0x50c6ed8817119a 0x65c74848cd90de 0x2944561c1950326) (w 0x104424a899b13c2 0x50e0a1886f119a 0x21be33b860f0ccd 0x17c419a8013147e)) (q (w 0xe14214844d02fe 0x20c0408a21106a 0x1fdc262814f00ba 0x3822466c4111bb6) (w 0x5143594df18856 0x1742308677147e 0x15ea704c60f029e 0x15241f0817300ae))))) (q (q (q (q (w 0x15e3fb838508da 0x38263078e090eb5 0x390651f81450d3d 0x1184704871f0cce) (w 0x1744be88cd00ae 0x1fdc262814f07f2 0xe1202bc4111bb6 0x117c4be88cd9c5a)) (q (w 0x15e6ed80570822 0x199c1fc805d1c81 0x53c23486110e3e 0x20e422f88031292) (w 0x1aba704c0571bb6 0xfe402e8a3f028a 0x38243ab8673029e 0x117c23488031292))) (q (q (w 0x15e6ed80571072 0x3a0c21584c91481 0x25a41e889b90993 0x1c8438f85f90bee) (w 0x376c02b8ae90286 0x143c73e85f49483 0x152428685770ba2 0x29044b48143080e)) (q (w 0x376c02b8ae90e4a 0x1044516450d841e 0x1434520c8391b9e 0x15c0a18ddb0a32) (w 0xe1422f88388a1b 0x15c6ed83b515ee 0x3a0c1aa84209c13 0x25a433383d11372)))) (q (q (q (w 0x50c390871f08d2 0xdc46ed805715d2 0x108670487270a1a 0x2e540bf85d11bb9) (w 0x93c12983550aee 0x25a42628d450a92 0x2ba40a1841108d2 0x14341b88ddb00ae)) (q (w 0x29042108e090e4e 0x15c0a18ddb1c12 0x38246e78a2c8843 0x50c6ed88390822) (w 0x2ba4374450d80ae 0x15c28689691bb6 0x1dac2648770945b 0x26e451687570ec2))) (q (q (w 0x2ba4704896907a2 0x50c6ed85f90bee 0x1434210861100ae 0x14346ed845f1006) (w 0x1a4c30786828843 0x3e4081883502ca 0x143619a8dea8993 0x13245fe4a2d8be2)) (q (w 0x28b40098e7f0856 0x313c1b844c98bee 0x3a3c73f828906a2 0x165c57289d30a7a) (w 0x275c2648e810886 0xf2c00488390822 0x38240a1899f0706 0x117c02b83ab08c2)))))) (q (q (q (q (q (w 0x17c4187844d0896 0x275c2648e810b2e 0x118441c899f0822 0x1134225844308be) (w 0x132602b83ab0286 0x3a42516ca211071 0x1414516824f11be 0x2ba41e8857b0aee)) (q (w 0x20e423684110852 0x132421080571bb6 0x1c543088706945b 0x1a3c30886829483) (w 0x10ac07c8bfc9a8b 0x18443b04dcf8bee 0x184434f4ddd8e42 0x40c48f8deb8d5e))) (q (q (w 0x10ac6e78bfd1a8a 0x13246ed880297fb 0x4c5fe8a408993 0x26e42f98e830a1a) (w 0x25a471683d11bba 0x11a42648ae9098a 0x15c1d58421145a 0x15e2fb8ddb0286)) (q (w 0x50e33986110ccd 0x3cc07b87fb1bb9 0x1c7c30887568843 0x50c21089430993) (w 0x38b4210cd451bd6 0x5d40b5814f12d2 0x143602b84c502f2 0x1ea2401c8eb15e9)))) (q (q (q (w 0xbe41cd8a2d812a 0x307c1b842f9870a 0x121410683ab189e 0x21ba106c53d1956) (w 0x4c73f8d9f1286 0x113422185f10662 0x152c74882f90702 0x20d431b86bf1006)) (q (w 0x5ac0a7850d1072 0x15c262817902ea 0x8340cd803685f3 0x5ac73f83411806) (w 0x152c02b817902ea 0x11342f88e8f1016 0x30ac51483cb1652 0xe0c57b82f9098a))) (q (q (w 0xde41c84430702 0x1e401782630131 0x23741988ac31d22 0x17c42a583cb006e) (w 0x110c4058a2915ee 0x5d41c08383089a 0x131441c8c2b00ae 0x28b4435402f85f2)) (q (w 0x20e4017846d0736 0xbe02b84c502f2 0x117c6ab84210709 0x5d40bc802f08ca) (w 0x15c262814f02d6 0xde2098056805f 0x1c7a02bc2bd06ad 0x2c9c3fb4099906e))))) (q (q (q (q (w 0xdc0178495041b 0xbe4745838485f3 0xdc01784a3094e 0xde4b48e8e805f) (w 0xbe6017896912ed 0x1dba210cbcd1d01 0x1436392860f12d2 0x12f441bc80b1525)) (q (w 0x160473c486f8986 0x2457f48dd805e 0x2b9414480b30682 0x165c2f88351069a) (w 0x152c21188dd1d02 0x110c227844d0ae2 0x228c25e84c31526 0x237620b886f0a7e))) (q (q (w 0x12f42618a331525 0x21bc29f88dd09a6 0x10844d08098945b 0x267c46e850d145a) (w 0x228c549844312a6 0xbc437853f05f2 0x21be2618417097a 0x17ec3078d6707d1)) (q (w 0x23745ee83e891bb 0xdc4a9899f075e 0x17ec22f82f915ee 0x105c25e83ff005e) (w 0x110c43783710846 0x17dc290486f8c5a 0x254c4cf83af0bf6 0x14f401b82f9005e)))) (q (q (q (w 0xe0c57b844b13a6 0x1bca290c44308be 0x1c1246ec667019a 0x23743078677019a) (w 0xd2c6278e7e945b 0xdc1d78a690a7a 0xe1c27c81b106e2 0x2bb451684d701d2)) (q (w 0xbe44d0850d08c2 0x267c29084210132 0x112c2218af712a6 0x3a61c1845f005e) (w 0x21e20d8c6ef0bf9 0x125455042f98652 0x14844d0899e8a43 0xbc4bb850d0132))) (q (q (w 0x17f62538a9c8a43 0x1bbe382860f0de5 0x2bdc29084d7156d 0x1084074802f0bfa) (w 0x1ba2290c9690843 0x10844378521094e 0x49609283408843 0x2f3407484dd1b8d)) (q (w 0x1c92290c3a510de 0x3a42374c76f0c1e 0x1484374850515ce 0x17cc46f8bcd10de) (w 0x1432290c86f0aee 0x25dc2fc8df91662 0xe141cd83a5005e 0x28b40d886ef01d2)))))))) (q (q (q (q (q (q (q (w 0x14365e684290132 0x359c03888cf1069 0x19da374c02f12ee 0x1bbe5e684290a1a) (w 0x2624d0ca3f1069 0x2f342148677147e 0x28b41a98834945b 0x13140a786e90dde)) (q (w 0x2f34290854910de 0xd4c28646e986e2 0x10a4374860f0cce 0x53c4d085210a92) (w 0x199c04c886f098a 0x152421486e90c1e 0x2e3204ccbcd0a42 0x183c04c8bdd119e))) (q (q (w 0x26601783710dd2 0x17c419e835502fd 0x21ac1298e910b52 0xe141d28099180a) (w 0x14842a585490852 0x13142108bcd01d2 0x285c55b409990de 0x21bc2fd85f71006)) (q (w 0x12544cf83af01d2 0x1fdc54384a7006e 0xbc5e689770132 0x134c5e58954806f) (w 0x125454383a5006e 0x3a421080990fee 0x285c4e3403790de 0x17ec2fb80999372)))) (q (q (q (w 0x20e422f8385094e 0x3a623780371d16 0x37a2210c3510e01 0x3a4741850d8856) (w 0x3a601b84c9075e 0x1084308835111b9 0x50c26480e9019a 0x3a601b883908d2)) (q (w 0x5ae0b583ad0989 0xbc2fd8e670e51 0x5ac0748371075e 0x50c26480cb1bd6) (w 0x3a2c1c284a708d2 0x3a601b883908be 0x1844290c3530e01 0x32c0668deb01d2))) (q (q (w 0x20e426484690286 0x56469940e9806e 0x10ac07484588dd3 0x3a601b84c90bf2) (w 0x17dc07480991d05 0x117c1c284a70bf6 0x11bc01b8e8b1072 0x1f245204099875e)) (q (w 0xf7c031834f006e 0xe14253816b0cae 0xdc41c845f1d16 0x2af2074c6111c3a) (w 0x32c6fe46ef9bfa 0x3a46f584690286 0xdc41c85f90992 0x3a46f581591446))))) (q (q (q (q (w 0xe1423481430992 0x3774745883908be 0x1bca074c0370132 0x22941a98a4110f2) (w 0x6f407983231d06 0xe142538dff0be6 0xdc745883908be 0x200c4a18dea9007)) (q (w 0x50c26481bd01e6 0x35f40a780e908d2 0x117c7458385094e 0xdc41c80991bba) (w 0x2ffc2778dd49007 0x109c21d8005125e 0x37fc2f685d11006 0x132401785f909ae))) (q (q (w 0x20e422f8385094e 0x2646ee85191d16 0x2522074c03701d2 0x129c4dc83d70c0e) (w 0x3a2c41c845f070a 0x32c3774607806e 0x26e43038deb1007 0x17e404c8ddd01d2)) (q (w 0x129c23481430992 0x3a2c41c845f070a 0x18443a44099806e 0x1482017c02f0e3a) (w 0x2c746f58aed019a 0x26e47418a911bba 0x132430887710a8a 0xe1425384690286)))) (q (q (q (w 0x264745883908be 0x2bb2074c037005e 0x1324234835311ba 0x26e454887211d06) (w 0x117c1c284a70a8a 0x2643938e8b1072 0x181e0748037005e 0x1c843038b1d1bd5)) (q (w 0x15144dc8e831522 0xbc04c80e90e4e 0x13240a18385094e 0x20e4745846908be) (w 0x29b45e0402f806e 0x266706848a806f 0x2ac2074c53f04ed 0xbc0e841438a96))) (q (q (w 0x132602f813a84ef 0x742303c8170be1 0x2d1438748358b82 0xf344e846178c2e) (w 0x17740e848398a62 0x24be0ac89e290df 0xe664d8839909dd 0x1a124bbccd50e39)) (q (w 0x10542bd499f82aa 0x26c63e281d09343 0x3314009834f0d49 0xd0c70949e386b2) (w 0x32da4f1c9e30e3e 0x392439f4a178952 0x2a642578d7e9447 0x29067098012945b)))))) (q (q (q (q (q (w 0x1fae01880dd0fd5 0x2558c05d0275 0x163c2784ab7869a 0x2b0e0e581c30bae) (w 0x1b24561885b1979 0x118c17785d69587 0x81c62e88ab0b1e 0xc8413f8ac30332)) (q (w 0x170c41d8757122a 0xd341a187c50df2 0xa6460a42ef8002 0x18dc447864e9587) (w 0xc8c3d78ac30d92 0x170c41d87570bf2 0x2b7c0f8483b8d4a 0x168c221859695eb))) (q (q (w 0x2c7618d8adf0812 0x31f43e28201175d 0x2cc600083110df2 0x90c70b82a91c49) (w 0x2cc40f88b1d0c9e 0x1be463e87c513c6 0xd0c38f834f0d4a 0xaa6000834d06e2)) (q (w 0x1f1448a883b05dd 0x1c7c1a786f918fa 0x41a683710686 0x16843e242ef8552) (w 0x255241dc6f918fa 0x28cc4d1883b0c0e 0x1f1437c8c7d122a 0x2ebc0cf837c8c0f)))) (q (q (q (w 0x31f419086070b1e 0xaa43e286f90002 0xbbc71082ef0aca 0xd341b885f913c6) (w 0x67e00083430e3e 0xaa637c8c1318f9 0x2d605a847f1359 0xc7428e85a10b2e)) (q (w 0x1f14154819f0626 0x67e00086f918fa 0x8e4121806f12c1 0x1bc1538e2480df) (w 0x67c39f8e1b0eae 0xd34352871f06e2 0x278c000834f0686 0x1be37c87c5122a))) (q (q (w 0x67e0cd819d04d1 0x1d3a153c06f03a1 0x278c5a842a993d2 0xc4e122892e85df) (w 0x2c82303c3430001 0x33cc0e8483b902a 0x2c760b487f293d3 0xc4c33584691075)) (q (w 0xbc38f834f0d4a 0x1be44f180010686 0x46c400466b8dc6 0xfec1d98b189077) (w 0x380258cc40907f2 0x19aa598c6a513c6 0xbfa335c001069a 0x140c5d442ff833a))))) (q (q (q (q (w 0x28b25a2c7f70946 0xf3457b4a2d82e6 0x8ec1338b0096a3 0x2d4426b4bcb9782) (w 0x15ec40a889a96a3 0xbc38f8b510d6a 0x13544f185370686 0x1d5c26b853f0002)) (q (w 0x2f2c507489b8cd6 0x278c36485ad102a 0x17cc228871f005e 0x19ac3ab853f0bde) (w 0x70c01b84f696a3 0xc445a8850519b6 0x19ac3ab853f0686 0x17ca01bc00103ca))) (q (q (w 0x1f6c5e5c53f1226 0x2f7626b84d50a0a 0x4364833116a1 0x2adc01b889a96a3) (w 0x255a01bc4d509ae 0x132c327489b8592 0x1b8c0378a2297fb 0x19ac3ab8411156e)) (q (w 0x193c20d8cb09447 0x17cc38f832304de 0x1b8c4f180011842 0x75433587570a7e) (w 0x14c41df873f092a 0x33cc3a788b50a7e 0x19ac3ab8a230bb6 0x106e01b8ab70eb2)))) (q (q (q (w 0x7940e6834316a1 0x1d5c45a84e30fb6 0x401b8ab70cd6 0x158c4f4841b1447) (w 0x2adc371806f0e7e 0x1d642ec82a693d3 0xa9c5118754854f 0xbbc38f42a78836)) (q (w 0xbbc3e08c5c85df 0x1d4c3aa89950c0e 0x8e415385610aba 0x1b8c33587570afa) (w 0x27a420d8037156e 0xa9e4f18a0e806f 0x33cc177c55d03a1 0xa9c371853f0eaa))) (q (q (w 0x2adc037871f102a 0x1d5c01b85010836 0x1d52153c6070cd6 0x288c2b0875916ba) (w 0xdc27d82a70ea6 0x1b8c03786f90836 0xd0c0174037956e 0xde0008037054f)) (q (w 0x278c507823b17f9 0x8e411d857c8837 0x278c26583630c9e 0x1f061c285110c9f) (w 0xafc40a850f16c5 0x181c01b866b0eae 0x1d6c40a841a93d3 0x152c5608baf0b4e))))))) (q (q (q (q (w 0x19ac3ab86f90666 0x181c38f802f006e 0x288e000834d0dc6 0xc762c8831d0911) (w 0x29fe1908a7f0915 0x205420d85490f81 0x16842d386c90eb6 0x19ac3ab86f90b52)) (q (w 0x181c38f802f006e 0x288c000834d0dc6 0x2d8c1738b308837 0x288c000834f006e) (w 0x1d6c40a864e85cf 0x2d4c39f807105ce 0x7c4004804f0872 0x140c05a8321141a))) (q (q (w 0x165c2698445070a 0x1c7c01786f90b2a 0x1b8c1a786a50c0e 0x17c41ed8a23069a) (w 0x106c2f7853f006e 0xb9e33587570002 0xbc37c83810c9d 0x19ac3ab86070e3e)) (q (w 0x1b244f4834d0dc6 0xdc00082e704fe 0x205c15444459446 0xaa428884448553) (w 0x17c4303802f00de 0x17bc29f87550aba 0x1b8c33587570836 0xb9c13f86c9069a)))) (q (q (q (w 0x1be51180370002 0x2d8c0e5885b04e9 0x1b24037875b0a1e 0x106c2f882e704fe) (w 0x401b866b0eae 0x110c5d440379446 0x143c5b185970396 0x27a41af406f8b42)) (q (w 0xdc19183310d92 0x181c017871f1446 0x742000c00113c6 0x15843d640378ac2) (w 0x19fa173c1d50553 0xfd220dc6471a16 0x176c3904445879e 0x274c06f46078e56))) (q (q (w 0x19ae1ac82768c9f 0xfec364c39b15d1 0xd2401746e387f2 0x1bae1a386ea8df3) (w 0x131239fc02f00e2 0x1b261fc83fb0d92 0x1cfe02e873f0e92 0x5f432b805f0dd5)) (w 0xffc37c86af0e7e 0x35ec51f46eb805e 0xffc72786eb0266 0xdd7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491030),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,12886425686),(11,14832771217),(12,16712048875),(13,75264635336085756714516649),(14,14765203601),(21,128106460790951),(22,65894058065251029718654998),(23,1572993),(25,954875282531164297),(26,900811744359817350),(27,576527830432407599),(28,1116998273120706712),(29,737845512785097024938428432422),(30,18943730260034305006467365772215205922),(43,475425196925401661345327464598),(50,702645114417717281),(52,120960172171409),(53,1002758937318736161087940681743),(55,1121529914052722857),(63,7084337941660231131200),(69,936862535235526815),(71,6862891440529069260833),(76,66499000446323710516387854),(81,1085495617529675945),(82,1085496717980950733),(83,8117414157133615882380),(84,136905372696736),(87,98416425255046),(90,14832787611),(94,16241279009),(97,55616823422433217888854151),(105,8523188491806907154567),(109,2028466291749516073564784185065478),(111,14228791503),(112,936862532081139847),(114,100066162573463),(116,9187564045425337655496),(126,122407096840658888262115334),(130,549504033309073455),(137,8855279415932480438384),(139,70730204160229230425260170),(146,58035413048530560877863067),(152,923341288442667156),(154,122406174417886809864421391),(155,8670987648569691422859),(156,17594266632214),(157,17594266632206),(158,17594266599438),(159,17044175241230),(161,132505916514461),(163,1117021362663121002),(164,132505044336838),(165,576527830633791543),(181,120960507437201),(184,950361788171845811),(194,2028404386284037923462673126735878),(195,194621209395299),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(207,1080969475833340078),(210,16711917725),(212,10847144907794660253702),(216,1116998272919207993),(217,8670987648569691291822),(219,819750800968704134),(220,1035923583082487942),(221,136903157612701),(222,120410617782426),(223,4243016880121228550169),(227,129757137608891),(232,70376932425838),(235,129206173704365),(236,1117025763192995993),(238,10994736874783114616842),(239,10994736881380184383498),(240,133606367961295),(243,1121524415823773900),(244,596758434229898198144056254608),(247,837765199746654346),(248,1053937981860438154),(249,1053944578930204810),(255,1058466322915647630),(259,1121528813870252205),(262,132505983992015),(265,34760712756848120325087279),(270,132506722099376),(274,12214722614),(276,71335294263840300300902575),(278,1117013668095328408),(285,132505379938449),(286,1121528813198770333),(287,576523981604839483),(288,604188189753721874775044161715),(296,132506923532405),(298,932356186829086859),(309,1080963428250927248),(310,1080969475564880016),(311,355820107844632593),(312,8855301946026721869968),(314,132505983910064),(315,105561304514670),(317,1094498968963309715),(320,14765695164),(323,1094477525801844870),(324,837769598330101906),(325,1089973376620331187),(326,1089971177462849682),(327,1089973376486105234),(328,131957100691567),(334,4722911454162711928864),(337,16644980855),(339,1532033),(340,463901001410535466),(341,9150404801458388541468),(342,6752197464743073595478),(353,133605428469948),(358,1094503917570941109),(366,16712081601),(370,1085497268072161425),(371,770172164820566063),(373,128655343706227),(375,576527830432440367),(377,73449991975810790912344120),(379,132505916383377),(380,4243043903368260198426),(383,1121528264315601077),(388,38690090848697359412887599),(393,38689795484593007452479513),(394,8043735295270669844679),(395,1094498968963555515),(398,9039999091788108751027),(399,113813010899089),(402,136904634491087),(429,120410483171473),(430,1089988215462961199),(438,83566574952471),(440,1425454),(446,1099010266178748588),(455,132505379897520),(458,72846340956976084891861126),(459,1099010266178748593),(460,1044962122311278798),(463,1117024664621293736),(468,128655343706198),(470,14228791441),(472,8892141388779454971934),(475,120960171901073),(478,3357663238224448061471),(495,1080969473349263407),(499,66499000698525289649135686),(500,495439944778072078),(501,495439944778039310),(502,495439394686681102),(516,116562259992721),(524,1085496717980590253),(525,450657327719861500639225053215),(527,8634098644228005576842),(528,131953140301878),(532,1671321),(534,806210858115325990),(535,851282595832750218),(544,1360508812254935739502189928356846109486022690),(546,995409880751382726),(553,1103480874954039442),(554,4390716941745265041422),(555,64877025181766),(556,64877025181718),(557,64877025083414),(558,531472590289027094),(570,7489927596308710514775),(571,508942495779258400),(572,549489738181591066),(573,549489187821797402),(584,129207314817231),(589,121510733349021),(591,8560329705972183711912),(599,14832697501),(600,990912328303370379),(601,481935743771074586),(602,4722897966455654309919),(603,131952066560058),(604,7600927841617707393039),(605,355810211233259542),(612,211686776753045521),(613,4464404830053214715921),(614,136355885244595),(615,409860003831472150),(617,15705358563),(618,16242229475),(619,16242262243),(623,9150670557827942686920),(625,132506923434160),(626,15839232157),(629,515045623493308057539496787994),(633,72846488431799445993291801),(639,111611974123661),(645,1040442028130115750),(646,581027579957010454),(649,9187573055373639614631),(650,9150670557827942711496),(651,74962256293718157952106630),(654,136905506914492),(656,131952066560054),(668,1121529913650462902),(679,100066162573335),(691,576523981403512891),(692,4722875449008146145360),(693,38689795687284131567771695),(694,38689795687284129957158929),(695,4722875446807511826479),(708,4501298320399858393117),(719,475423986523432632772171399199),(733,136355684073591),(745,517946396499173398),(746,16108036281),(766,136355684163789),(769,14027448473),(771,1089990969476997184),(772,3947959048583220944913),(773,131957100494959),(777,576527279737069624),(778,14942159955973048975366),(779,8043618171432110120982),(780,1121529913650503862),(781,702640711069343775),(782,133053390217302),(783,990912328437547147),(784,11031603344631304355874),(786,80273610948675),(788,116009685147786),(789,711649014735487006),(790,16174973137),(791,1058466873409265803),(792,1035908187906162790),(793,1089951383434608754),(795,1085494517682217105),(796,576523981403381807),(797,1080944184179867760),(801,130307833077937),(802,16711819471),(807,133606502179023),(816,1053962171786944566),(821,67078129041473),(829,810742502202245148),(843,1116972981198831736),(844,1080981022584717456),(858,1121528814205984976),(859,133605428207773),(861,837749804301860922),(863,16644677784),(864,1053922586415644778),(866,927840490828922958),(867,517963990765592607),(868,114363102134414),(869,8043618165941666365563),(870,3800470679781707800623),(871,391843406298734618),(872,414381198463688735),(874,508942495175229478),(875,1090000867430719627),(877,1053955574717079606),(880,770176012641493006),(881,121509995208846),(882,100067302621214),(883,8892375600151817486536),(884,3210089288933306523673),(885,594259580649531539128089567257),(887,8744743091964583010326),(892,1302657),(902,414381199000559647),(936,1094487969752801310),(958,864786795631353905),(959,131956832059503),(960,14228791499),(961,113813011112078),(962,544997684231815238),(963,131956831797359),(964,4058499894839557218321),(965,4722659247634904252433),(966,391843957598208031),(967,544965794837291033),(968,6420237140058287759494),(969,1058459725644046478),(970,136905372819688),(971,8671010166567827783815),(972,1094503917638443206),(973,4722911454161906434073),(974,508963937799643153),(975,576525630872182843),(976,576527830432489575),(977,391845605254864921),(978,1058466873409683663),(979,8966171583096624423118),(980,116562125701262),(981,10537345169),(983,1121528813870096557),(984,4722875425365424463904),(985,8855301932278463569979),(986,3357699264821437128733),(987,14161641672),(988,128657491705979),(989,16644882551),(990,1089992066639814770),(991,409860003831472142),(993,136351656632407),(994,16644489335),(995,136354878374007),(996,481917598943272974),(997,579412159856348615777823473678),(998,113812742217870),(999,47833453879327),(1000,133606502006965),(1001,247715573772001294),(1002,837771247731761298),(1003,16375980203),(1004,121508920508480),(1005,132506923630800),(1006,120960977207450),(1007,136905506832562),(1008,132506923581642),(1009,103914385440826),(1010,12952387614),(1011,80273610948694),(1012,819754099772031030),(1013,6752269527285920596103),(1014,74960485185556822413393984),(1015,864771402066083904),(1016,121510733422799),(1017,13892845721),(1018,8633913996085943459883),(1019,1810632),(1020,990912328437964954),(1021,120410416455834),(1022,8043492070646436339745),(1023,62266764043590907841478678),(1024,14698152090),(1025,71636935409373864020664345),(1026,954878032853188672),(1027,864778000343957537),(1028,14765596832),(1029,1933525),(1030,120410752041120),(1031,4058639521273291857951),(1032,1117005969500332110),(1033,100066162303006),(1035,14832853192),(1036,114363102093451),(1037,12953460790),(1038,136351925067834),(1039,136350046019614),(1040,12215066743),(1041,1116992773750186014),(1042,1080977170870689822),(1043,7084265876919165763648),(1044,1117025761380720704),(1045,594273485620954057571888914474),(1046,133053792837696),(1047,136905506963634),(1048,1094504467595583658),(1049,16175046865),(1050,576527829895536727),(1051,132506990641312),(1052,8707921672962785812686),(1053,120409073909919),(1054,1080983764786307162),(1055,8892371088853662244999),(1056,1089992070801285322),(1057,1099011915446534354),(1058,8855121781696299016225),(1059,62871780463815627174445190),(1060,7822356349788219818144),(1061,113813212414112),(1062,990912328639307915),(1063,1080992564033478686),(1064,1035941174596984862),(1065,1053955573106466846),(1066,8929061886975671803965),(1067,927847088032440384),(1068,3357573164031870754841),(1069,1712316),(1070,132505916407953),(1071,1053955575388168256),(1072,132505111175335),(1073,9150670557827942449320),(1074,644062579161038879),(1075,16242229367),(1076,8486340030308973068315),(1077,16174882992),(1078,131957100232815),(1079,576525631207882811),(1080,4722911481653657034831),(1081,1040445877024571527),(1082,1121529912643690701),(1083,33249407998450885525364767),(1084,517946946456313882),(1085,8486484158686758821927),(1086,355801964828901393),(1087,4353949547791886106646),(1088,8892312527214696603738),(1089,1035941176207663182),(1090,9150639008432972570679),(1091,1035941727305842822),(1092,7711315545692685828144),(1093,4501523500931586908202),(1094,544983387358937113),(1095,4722659249833927499793),(1096,8486430085806564491311),(1097,126457662529583),(1098,73753441059932999191552022),(1099,9002997466661762039840),(1100,69823804902845401987997718),(1101,544971293066715168),(1102,1116998270905163831),(1103,517972787932512298),(1104,9150639005139001606187),(1105,16712081617),(1106,990912328639144095),(1107,4353895502947090292758),(1108,4722911482202070376473),(1109,132505379938511),(1110,4058747597217444741134),(1111,1058466322848465038),(1112,129207784038539),(1113,4722911454162376327200),(1114,132506923581610),(1115,1121523314097250473),(1116,1094506666551550159),(1117,4722659249284775673885),(1118,134156593627341),(1119,38689795687284129957158959),(1120,16711393425),(1121,9003001966962451759130),(1122,134156593750236),(1123,7084261359569871495198),(1124,8744333213820420489264),(1125,4169459582458711384078),(1126,1121528813870285000),(1127,132505916399761),(1128,136355885498548),(1129,4665414777546452971141873311023151),(1130,4353683833214512390169),(1131,4464643520833666670617),(1132,4353949547791953354774),(1133,1085496717645291693),(1134,7084369463005371957271),(1135,15839494325),(1136,1094495670428672202),(1137,73148867577803718899892370),(1138,1085481323139809415),(1139,1094503917571096746),(1140,1035941176878686272),(1141,1085497268072218825),(1142,133605831123122),(1143,851250702679670816),(1144,1117025764334076084),(1145,2040029),(1146,1058466323049865370),(1147,1049409090042642488),(1148,134155184119995),(1149,544997684567400496),(1150,1080959577744744497),(1151,1080943079768596527),(1152,1117019164310954048),(1153,129207314825421),(1154,614090803521065507914061922360),(1155,1058466323184050376),(1156,14228750535),(1157,136903157883037),(1158,711652309847171095),(1159,4353895502396998934550),(1160,1040445877025054862),(1161,1810641),(1162,15436529783),(1163,8117553796213143863435),(1164,114362834026656),(1165,16443343048),(1166,16711803040),(1167,120960239001757),(1168,1089991519904153746),(1169,1121528812259319953),(1170,1121528813870399694),(1171,7084401006900703273116),(1172,1085497266461483177),(1173,16711844044),(1174,127007486189734),(1175,4722659247085215539225),(1176,129207314784410),(1177,1094498968963555482),(1178,4722659249284238778385),(1179,553978492321464352),(1180,1058466322915647686),(1181,16376357052),(1182,6715263390866586460175),(1183,6715398548333900587023),(1184,6973675491067398676618),(1185,391830761847865369),(1186,124807925784691),(1187,120960037953681),(1188,16711811232),(1189,127007620407462),(1190,1099011915513651410),(1191,116562125734030),(1192,16376365229),(1193,8634067138824709456076),(1194,1099011914909565140),(1195,544971293066723360),(1196,549504033309442113),(1197,1103452285571088488),(1198,1085497268072095913),(1199,12617777309),(1200,1121528813870252208),(1201,576527829895536695),(1202,7822360836893427728552),(1203,72845455022316501409726489),(1204,2040012),(1205,7600923336367873310753),(1206,134155184119969),(1207,265729972281516054),(1208,711654513233231905),(1209,62871780463815627778539664),(1210,7600878300365559554063),(1211,9150512907648506642489),(1212,129207784562893),(1213,355801964828868625),(1214,1035942277397692616),(1215,576527829895405623),(1216,98968060395688),(1217,1085494518957400233),(1218,14765400237),(1219,698105773145972761),(1220,1085496717980688557),(1221,98967590625448),(1222,13893116057),(1223,508950193568473105),(1224,129207784546474),(1225,133605831123154),(1226,1085496717980852429),(1227,990912328303599755),(1228,114363102478471),(1229,132505044336775),(1230,132505111232672),(1231,7600761162795520892959),(1232,1085497266461343889),(1233,1121523315976560841),(1234,129757137559709),(1235,1121523315976364201),(1236,1121529913046130869),(1237,133605428265141),(1238,14631461010),(1239,8966176093294126809288),(1240,1116992771736944750),(1241,1040455772629491847),(1242,409875396927135769),(1243,576527280475324507),(1244,136905507045596),(1245,4501415413990170116127),(1246,55011733134119581199417375),(1247,127558852821198),(1248,1058472370229600461),(1249,1058472370498035912),(1250,1121529911972389045),(1251,1121529913046417620),(1252,4722659249834531463193),(1253,1090003616613032137),(1254,133606502260949),(1255,1094506666551582924),(1256,8707921672962785788108),(1257,16309387477),(1258,129206509478058),(1259,14295892128),(1260,1058466323251216591),(1261,16376496328),(1262,851278747542053002),(1263,3357699267020460384281),(1264,990912328505090187),(1265,704545),(1266,70730683838633238909804748),(1267,133056612221051),(1269,6419876808651683659807),(1270,9150670554527931408584),(1271,136905506963666),(1272,16711778457),(1273,1085494517279613073),(1274,6752084853856768852000),(1275,8634058125577939419334),(1276,927841586246377526),(1277,1058470171474780360),(1278,69520097528291110731694112),(1279,515044717463179285298995609736),(1280,1099010266179010764),(1281,1117024662808698958),(1282,1121529913717514440),(1283,66499000698512643587309599),(1284,1067458672252682287),(1285,13758603409),(1287,72846488431803294284185632),(1288,1117024664687747178),(1289,414381199000559645),(1290,569518308771681508286483882031),(1291,7563885732483294199953),(1292,391848903789723673),(1293,391843406298734606),(1294,66499000144567690397483039),(1295,576525630872313915),(1296,596756922519140291203741106320),(1298,1117024663614005338),(1299,15839436988),(1300,8486439136441965019275),(1301,1121528813870252237),(1302,16174522521),(1303,4243142982560129671199),(1304,544983389170819097),(1305,16309305557),(1306,120410818969754),(1307,134155184070813),(1308,91819019985034),(1309,8892389113699881304268),(1310,1044962120431968431),(1311,391830761847857166),(1312,1523798),(1313,8707854065082036518944),(1314,133606435250389),(1315,1117024659587473438),(1316,576523981604872279),(1317,936862535436583047),(1318,9187559541275551695048),(1319,1121528814071783651),(1320,120960977551507),(1321,1085496718383546573),(1322,8929215035204411809906),(1323,4464621008333423632416),(1324,1121526064285843656),(1325,698105774689484831),(1326,132506923532469),(1327,1117025764334338260),(1328,133053457252382),(1329,1062978719844114637),(1330,8375371313497579864114),(1331,129757137477805),(1332,136355684122844),(1333,1085494518957547718),(1334,132506990485703),(1335,132506990485680),(1336,1094504467595583690),(1337,1044962120432017577),(1338,133605830860978),(1339,133605830877365),(1340,1058470172011749515),(1341,127008761258150),(1342,129757137559707),(1343,4746628607067401888468273053663386),(1344,1067481768171782315),(1345,8966203116540420317386),(1346,73450951463264434129682638),(1347,16175161545),(1348,4501275802401184669725),(1349,133605830910133),(1350,1089992070801293514),(1351,8929282598548832682189),(1352,133056679338189),(1353,132505916833952),(1354,129207381868717),(1355,1094503917571178700),(1356,1646745),(1357,8670987639222433144970),(1358,1117025764669882573),(1359,73148646149313139567640714),(1360,73148646153823889913397452),(1361,73148904475794366233428169),(1362,1094495670428213395),(1363,136904768413877),(1364,129207784661197),(1365,129207381745837),(1366,136903963140277),(1367,129207314784443),(1368,78617229123610),(1369,129207381631133),(1370,7084346957107501006992),(1372,3357663238223441420305),(1373,132506923630804),(1374,130306826453197),(1375,986403230916870298),(1377,136904768463029),(1378,1117024664419311718),(1379,1089999766509543502),(1380,4169256924873861890073),(1381,126457797533898),(1382,129207314849999),(1383,16376496337),(1384,1058462474557808840),(1385,8670987639222433071242),(1386,932356186828841099),(1387,1103511116020621519),(1388,1089992070801252557),(1389,986399382491603098),(1390,1117025764267163848),(1391,114363102224523),(1392,1058470171206344843),(1393,1040445877025063113),(1394,14765433011),(1395,132505111339181),(1396,14832722120),(1397,1085482419764977679),(1398,63228026216470),(1399,1058460275534078091),(1400,1121529913046376658),(1401,1058460275534569670),(1402,8634013089029695045803),(1403,16175161548),(1404,3357699267022003896351),(1405,851282596369686674),(1406,133604757094517),(1407,544755278406032920444406988938),(1408,132506923376816),(1409,1040445326933483655),(1410,1040455772629557383),(1411,1044962121035997319),(1412,1044962120431968425),(1413,1117024664487215302),(1414,132502963724445),(1415,130306356682952),(1416,1099010266179010769),(1417,1121530463137489065),(1418,614092315158198623128081989830),(1419,409845160357371918),(1420,8523382166934332252302),(1421,711654509138894875),(1422,13892837529),(1423,133055605498061),(1424,508942495779250208),(1425,16175161565),(1426,74962034874232586770841752),(1427,132505782575305),(1428,120410617741466),(1429,9150233649832362909775),(1430,1085481323207401670),(1431,1103514961828012178),(1433,36876296263881447094837295),(1434,9150670557827942441133),(1435,9003002005453882687644),(1436,247715573772009497),(1437,85214298890254),(1438,8966135548799832473746),(1439,38688024570140332564652057),(1440,62266210569203409022738474),(1441,8523413684433464967302),(1442,132506655105200),(1443,7489927593560938135594),(1444,355820106770759697),(1445,1053962173397557326),(1446,127007083511974),(1447,8855473083357954695207),(1449,986402131404865678),(1450,1058470171944542378),(1451,837756402310529047),(1452,8855274904080005603375),(1453,1080994218401956011),(1455,120410550648986),(1456,594269252609481766774331793446),(1457,136905507012792),(1458,127008760782983),(1459,4169459592354651783182),(1460,120410080534685),(1461,355810211233259546),(1462,100065759912075),(1463,131955220668463),(1464,1094495119666118810),(1465,1121528813870399654),(1466,1121528814205788361),(1467,2914833287466285522969),(1468,113810192179353),(1469,1058472916629209118),(1470,927828394320977935),(1471,4722875446807444717585),(1472,130304208887976),(1473,47834259185695),(1474,7600896314770914394139),(1475,8855274911783164182555),(1476,9150404794861318774800),(1477,7600923311624432263215),(1478,7600923336362504347663),(1479,1089970077414260850),(1480,837768498281513018),(1481,810742502202261534),(1482,864790096045736000),(1483,1040455772562309254),(1484,1094503917571063974),(1485,1035933472713662528),(1486,1094503917638443174),(1487,121510666330258),(1488,1117025214175502509),(1489,129207784399021),(1490,129207784300717),(1491,9150670557278186635437),(1492,132506722140336),(1493,614073270923579871696223854624),(1494,8634062630277010899082),(1495,136905507045564),(1496,7600878270131204579382),(1497,1058466873409249419),(1498,932325396946477086),(1499,133605830893749),(1500,4464621031976145002543),(1501,1085494518957547689),(1502,1089990967195295774),(1503,1094498967956816050),(1504,15839330492),(1505,1121528814205984944),(1506,711654512695713825),(1507,7490215850328657715346),(1508,136905036882101),(1509,132506923442364),(1510,2040049),(1511,134156593750204),(1512,61357486846451205206925359),(1513,62265509529859517418168362),(1514,9187577554575019221164),(1515,8634058098081557733406),(1516,72542264296171569928200218),(1517,990912328639144093),(1518,1090003616210059433),(1519,1094503917571121354),(1520,1058432781837066270),(1521,1121523315976298665),(1522,1058432781971808286),(1523,72543149586752627638919200),(1524,133605831172309),(1525,1810585),(1526,120407261946010),(1527,129207381893308),(1528,58034195135515950376542222),(1529,129206643695786),(1530,8855419025868774957083),(1531,576525630670594095),(1532,134703866249397),(1533,3209999211442194341917),(1536,72846488431799445993488416),(1537,837756402579759239),(1538,1085495067773624465),(1539,1058466322848276625),(1540,1044962118284271751),(1541,1058466322848104590),(1542,869283249371987984),(1543,1094495119397306507),(1544,8707921672960638042284),(1547,4501523517975896342554),(1548,1116991675178483832),(1549,1058472370161959051),(1550,36876296268389995665547306),(1553,1117025764669620397),(1554,124806650757288),(1555,98967590600871),(1556,1121528813803233487),(1557,126457730384033),(1558,990912328102273181),(1559,391232578466561740325857394718),(1560,1121483178768482438),(1561,4722875446807444709393),(1562,8855148803289835233310),(1563,8486430102296889712670),(1564,8671005662968268054728),(1565,1040418382992457758),(1566,1121521114201645228),(1567,1053962169773678616),(1568,132506923368636),(1569,711631420401696798),(1570,1053941280395296874),(1571,3357573159633824243729),(1572,8486430115490425069607),(1573,100065758928919),(1574,132506721943728),(1576,132504910102716),(1577,481918149437243418),(1578,128658296397871),(1579,981870484633411611),(1580,8043483010116975058958),(1581,4243237584543737667631),(1582,75264524642109965081100456),(1583,810742502202146832),(1584,1035926881885814886),(1585,3357519108191891464209),(1586,3947868970543292342289),(1587,9150620988537844391975),(1588,1085495067438088337),(1589,4058639521273291726862),(1590,3800421135787424604191),(1591,391843957598109727),(1592,265742616665235481),(1593,4464621008332886630425),(1594,4722659249834464370713),(1595,355810761995763743),(1596,292759816382890001),(1597,539804123892523433959388209184),(1599,463918595744325646),(1600,128656685785135),(1601,8855301948225745174700),(1602,1121529909959033000),(1603,8486213926217247629345),(1604,136355885154456),(1605,1053948428361728123),(1606,414381198463688730),(1607,136901411725335),(1608,981884780364947479),(1609,579421831705627409275840487456),(1610,644064778452729887),(1611,1058470171944280203),(1612,134702188298408),(1613,8375812721792238305414),(1614,981886983952621703),(1615,1121531013564604623),(1616,1094495670428459155),(1617,1040445877024596103),(1618,1058466873409659027),(1619,70126220951324129169359015),(1620,1058466322915647623),(1621,1085487920612253835),(1622,1085496717511090311),(1623,1121530463808970936),(1625,1094506666081501295),(1626,1253521),(1628,132506990280849),(1629,3947895998188370518033),(1630,1085494517749383337),(1631,1085496716705767594),(1632,508942496047685664),(1633,136355683680375),(1635,1094498968896159890),(1636,120409476538522),(1637,1089999763288317982),(1638,126458535731405),(1639,74962330125726604397609141),(1640,13892821145),(1641,1080992568060108912),(1643,74960116241692341310070841),(1644,1117019162029252638),(1645,1085496718316142761),(1646,136349106495504),(1647,1080962878159519856),(1648,544971292731113504),(1649,8043645170493577232406),(1650,864793391291850816),(1651,98967926169768),(1652,128105185681579),(1653,126456051982451),(1654,1058466872939839676),(1655,8633913994994351669371),(1656,133056611958907),(1657,133056611442774),(1658,133057081778349),(1659,1053955574985613390),(1660,124807523311784),(1661,1117012566570098778),(1662,9187528014429362331837),(1663,576527280542244920),(1664,1117021362931589240),(1665,1053944577990287390),(1666,1099010266178789557),(1667,1117021365079072888),(1668,1094494568299462824),(1670,1053944579600900150),(1671,8855491099955487432747),(1672,7600896314764337471503),(1673,1089973375009251358),(1674,1058445978594369566),(1675,65893320060386139829428238),(1676,981886983952359454),(1677,1116994974384054330),(1678,136353267245134),(1679,409844610467241998),(1680,133055538217083),(1681,981886983549706264),(1682,1117024661198004336),(1683,1089990966792642584),(1684,981886985562972214),(1685,981883686357368922),(1686,9150269673130078494743),(1687,1085496718316282025),(1688,8855473044873370263623),(1689,3210089279036695240729),(1690,1094503917571096749),(1691,1116991675178483831),(1692,126458467901530),(1693,136354072551514),(1694,136349911801884),(1695,136355548946544),(1696,3209945155602215018513),(1697,71032730817082911062605962),(1699,1117021364273741935),(1700,1121529912643559592),(1701,1080992565912625264),(1702,8892389113697733558444),(1703,1053968769125146726),(1704,1117019163908300858),(1705,65893320006336896987029526),(1706,1117024656970113136),(1708,1058470170803527819),(1709,981897980947685454),(1710,13826056343),(1711,576527830432489551),(1712,8670987639219748421766),(1713,131956831346800),(1714,126454307151900),(1716,1089973374069727248),(1717,837753101829955608),(1718,1089973374606598168),(1719,1053944577587634200),(1720,981886983012835344),(1721,1117007070220255384),(1722,74962256181113874556321936),(1723,8043492068451037167649),(1724,1080990366889271354),(1725,8855148809891132743705),(1726,1089992070801293472),(1727,132505916407961),(1728,7600743148397011410975),(1729,4169428079254035374094),(1730,1094498966211584147),(1731,8523413688831377244328),(1732,8486484144393913065499),(1733,14698545312),(1734,1089999768120082543),(1735,3210089270790290874385),(1736,1053968769125048378),(1737,1053968771272532058),(1738,8633724803119682150415),(1739,8855148809893817745441),(1740,508932599234945041),(1741,73148646198809852367519858),(1742,128658297176175),(1744,1035947773545898086),(1745,8929061900173704495227),(1746,1035930177131929702),(1747,1080966173405634672),(1748,1090003063702249584),(1749,1116994970424639603),(1750,1117025760978100344),(1751,981871590654828571),(1752,1117024664419237999),(1753,4464621008332886638617),(1754,981890280138301504),(1755,1089990970416521294),(1756,131953677172766),(1757,1089999765570019392),(1758,981890284366291008),(1759,120410617389210),(1760,1080983769819603056),(1761,5030616993865470451630607920750618),(1762,1053968769527701568),(1763,9150670554528199868616),(1764,1053925883138334744),(1765,74962330125735402235445422),(1766,614091105900292572028834799814),(1768,8892389113697934983342),(1769,1035941176476033082),(1770,1035941176878358592),(1771,1089999762885664792),(1772,1089999768120156262),(1775,1053968767246000158),(1776,1035941724151701638),(1777,133605830647955),(1778,265729972281516046),(1779,265729422391386126),(1782,6715326495142204596306),(1783,116006396289094),(1784,4759777935007829909529),(1785,16376488141),(1786,599234011486632664189098901639),(1787,531472589483597849),(1789,14698496154),(1790,116006396289046),(1791,1090001416717295821),(1792,6715326495136432775182),(1793,1085496716772851885),(1794,4353895519991332724758),(1795,8043618171432110120974),(1797,70924339036182),(1799,66499000698525289649135630),(1800,72846451650959023888015566),(1802,1581102),(1803,211686776753012753),(1804,569500174699681124342946840590),(1806,1302574),(1807,1531950),(1808,6973445782741283364896),(1809,16241320050),(1811,139625333820366862),(1812,355801414670401553),(1813,73145878835910327813988384),(1815,16712081639),(1816,599215572010157218385327554577),(1817,85214298890262),(1818,1499182),(1819,936862535235281035),(1820,78617229123606),(1821,73145767984278857710821390),(1822,133053457252406),(1823,100610615795727),(1825,86871620378763),(1826,8929309629489828135026),(1827,576527830432489519),(1828,576527830432210991),(1829,409860003764289550),(1830,355810211166109718),(1831,13959954589),(1832,12953321629),(1833,8929151943575593697393),(1834,73148645739439391572377713),(1835,133053457252416),(1836,73147612658679631596216346),(1837,73148055421106633126060079),(1838,129207314800841),(1840,594269252609450245975993483278),(1841,7084234306634415071249),(1842,4169459600052776476686),(1844,517963990765592601),(1845,1121528813870244013),(1846,132506923270320),(1847,58033752359614985818857494),(1848,1117025214511292585),(1849,1085496717041303721),(1850,132501755330590),(1851,783669768019501082),(1853,995415378242396298),(1858,475423984568077760959764234271),(1859,9187564045975697391823),(1860,6715326495136432775194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bac3398beb0989 0x1f243b846eb87fe 0x1bac1a486ae8e7f 0x2ce2375c02f0eae) (w 0xd141a18701170e 0xc8c185475b8d5e 0x1eb609d86ae8617 0x53c0bd875b0ce5)) (q (w 0xbc375816d02ee 0x12145e384888dd7 0x1f060aa88ba8eb7 0x426084810d0c75) (w 0x43616b82df19bd 0x1b8a40ac7fd0e41 0xb2438349e980fa 0x213c0e84a0d8e32))) (q (q (w 0x119c48c4a23805e 0x119c40b49198826 0x9da560c01d156f 0x2f450d4b318b6e) (w 0x1c525a8c7030d62 0x1dea5aec7610206 0x2f1e381872b14ae 0x2ff60cc854b10c5)) (q (w 0x2d4a5ffc5bf03a1 0x7fc6784c138782 0x14b40f94c159a42 0x7ce11b8adf0402) (w 0x9da100c34504ed 0x39241b84c1f9c46 0x3922610ce2306aa 0xf9422d4c4f9c46)))) (q (q (q (w 0x35471181d116a2 0xd443ac86b10e06 0xf966108c4f0dda 0x247a5a8c5411d0d) (w 0x22ec11c869104ea 0xd3c38b80bd06c6 0xb241a4872b005e 0xd2439583530e06)) (q (w 0x247c52b8776923f 0x1c0c1aa8371017a 0x247e1a4872b06a6 0xdc405e8bc70eed) (w 0x171c1a4835306aa 0x313e24a8d209843 0x247c211878b0cb1 0xdc405e82c91842))) (q (q (w 0xbc1a9870306aa 0x1dea48fc3490e56 0x1a42610c91f1146 0x5a40b28675167e) (w 0xd4c38180bd1292 0x1cac017834f0e2e 0x308448f877b0692 0x15144f88e2a967f)) (q (w 0x247c3bd83530e06 0x308605e8b3f0eee 0x247e48f88f30ef5 0x308448f8e210be5) (w 0x2f459f8777005e 0xd24395835506e2 0x17cc0fe8532923f 0x247c67889589843))))) (q (q (q (q (w 0xd3c59f87770aae 0x1cac711835506e2 0x12ac42a491f8692 0x2f457c875892b3) (w 0xd8259fc91f0d62 0xd6401780bd12b2 0x32c6719848a98fb 0x35465883bf1ca9)) (q (w 0x2f471183510e06 0xd64017891f0d62 0x32dc7238370996f 0x31f41ac802f1c46) (w 0xd640178e5298fb 0xd6460f4c7d98fa 0x31f663e8758996f 0x1bb41a88b3f0e05))) (q (q (w 0x1d8c3cf87170aae 0xbc38b8e2318fa 0x302c3b14c7d86b2 0x247c35880f30206) (w 0x1f43ac86cf198b 0x15542a8874b0ee6 0x19641a88703196e 0x31f4122824d0dda)) (q (w 0x1c5c48f86b1017a 0xfec01581f298fb 0x1f463489a107f2 0xae20a835104ae) (w 0xd640f9c02f05dd 0x1dcc3c98af6996f 0x1ddc0158371196e 0x2f464a8e2318fa)))) (q (q (q (w 0x325638b891f0d62 0x24e426a84e70fb5 0x32ac01584151a86 0x32ac65b87729957) (w 0xac1b88c950ec6 0x325663e87771c46 0x1dea65bccb706e1 0xb1c164867513e2)) (q (w 0x342e06a875899ab 0x33543bd840712c1 0x173c3bd4d458592 0x1d626abc4fb0a02) (w 0x68427c838708b6 0x2d4c1d98cd5055e 0x2cfc09c876301e6 0x1ac468580bd1c46))) (q (q (w 0x388c3358d8d123e 0x355c278476389ae 0x135c7118d9b1c46 0x366a59fc359005e) (w 0xd640178e231a8a 0x8d41a88703167e 0xd443818763045e 0x1c5c7118773196e)) (q (w 0x14ea11acc7d0eee 0x1d620f5c3c303d6 0x247c35880bd0d9e 0x17c37683510e06) (w 0x4ec662891f0d62 0x247c35880bd198a 0x1c5c64a8659046a 0x2cfe26a8dca8ec7)))))) (q (q (q (q (q (w 0x12bc2068b7511d6 0x1a44191853f0be6 0xdc4121893506c2 0xd640178717017a) (w 0x138c1f8853696eb 0x2dd411782330a7e 0x325432c82350ec6 0xf9211acc7d0eee)) (q (w 0xf963a58359005e 0x29b458085031479 0x3a441c43f18a7e 0x2c0429f8bc309aa) (w 0x35422e40e989c6 0x8d611a83e48ec7 0xcec1f2c17712bd 0x1c405e8e3b147b))) (q (q (w 0xd1c1b8891f0d62 0x2634638867496eb 0xd14381891f0d62 0x2dd43a58a3d0d22) (w 0x8d638b82350e56 0x22ac40b8ad71189 0x8cc3c84b75881a 0x32ac5ba8c151332)) (q (w 0x348448f83bf0a6e 0x1e4611a8cf10a7e 0xd8260ac601043d 0x17dc0388c1505f6) (w 0x237c250869085f7 0x93c32c8b8f126a 0x2f417d86ed04ae 0x17dc38b891f0d62)))) (q (q (q (w 0x1e443a5853f1a42 0x1f6c27181cd0472 0x333a358c23519e2 0xd9c6e58b8f1396) (w 0x1cac1a382dd19ea 0x138c3ed81cd0d62 0x1ac611a8cf11a42 0x27404f803f00b5)) (q (w 0x27605e8b6a80b7 0x27e05e83bf1cb1 0x24d61a3809d0dd9 0x342c32c805f027d) (w 0x24d43a581ff0826 0x122c5288121008a 0x28f434880f5013e 0x348448f8d13092a))) (q (q (w 0x33c438b83470dda 0x27e1a28703046a 0x17403882370dd9 0x2e3c22381fd1c1e) (w 0x2f044628a5d14be 0x2c0466d84e9102e 0x1d2c29f80e90af2 0x29746d1493587fe)) (q (w 0xfc4129824f102e 0x2f411c82fb0dda 0x348448f8d130e2e 0x27c395823519e2) (w 0x262a1f8c7910e96 0x22d46e5841914ba 0x2c0466d8935102e 0x344c30083f101d2))))) (q (q (q (q (w 0x8d46788d21123e 0x1c0a1f8c6b10f22 0x2f041a88323053a 0x3a4580877b1b96) (w 0x27c39585f7017a 0xfc426a87910a7e 0x3532074c23519e2 0x22d407481fb044e)) (q (w 0x8d467883f109aa 0x335405e836281d3 0x33c46908aa90bee 0xbec37683510e06) (w 0x8d4689809f0e56 0x89e38b80bd123e 0x122c52887bd0241 0x31d465a867487e3))) (q (q (w 0x344c2fb8a5510aa 0x1d2c113824d0cb2 0x27c39580e90eee 0x348424a8235123e) (w 0x247c1f84227846a 0x89c24a82351a42 0x247c1508357192e 0x8d46788d21013e)) (q (w 0xfc612282fa844f 0x89c38183510dda 0x344c05e87170e96 0x27c395891f046a) (w 0x4da113c0e90eee 0x3546584137877e 0x1ac63c188170eb2 0x2b4c1a882330e06)))) (q (q (q (w 0x89c1df853b026e 0x348448f8d13017a 0x1ac2113c23519e2 0x20c64d4233817a) (w 0x1c0c1198089189e 0x89c48f8d1306a2 0x8d46908cf1077e 0xffc46486d68467)) (q (w 0x1746fa81ff031e 0x122c52880f30276 0x8cc3768245189e 0x18042fb80bd077e) (w 0x33c4690891f1a26 0x1ddc04f872b046a 0x772119c22701d2 0x61430a83050c4e))) (q (q (w 0x4e4033806d019e 0x1d9c39d86d30276 0x19e1258249017a 0x42c29580d30c65) (w 0x21544ac85f31766 0x178407980670646 0x89c26a8cf11a42 0xfc437683510e06)) (q (w 0x3a43bb82330e96 0x247c689809f0e56 0x8e438b8235017a 0x17cc294848a80db) (w 0x33c4690832312b2 0x89c04f872b046a 0x237c0d58da2819f 0x122c2978529046e))))))) (q (q (q (q (q (q (w 0x3d434884a11566 0x178403680cf00ce 0x89c26a8cf11a42 0xfc437683510e06) (w 0x3a43bb82330e96 0x247c689809f0e56 0x8e438b8235017a 0x2f450d875880cf)) (q (w 0x1741a8870300db 0x1d2c1f886ed00ce 0x1cac07487770466 0x2f448f8d13013e) (w 0xd82033c717046a 0x25643de40cf817a 0x1cac2fb80cf10aa 0x19e0338235013e))) (q (q (w 0xc8204fc343013d 0xe241f340cf965e 0x138c0e687da81a7 0x61645f837081d3) (w 0x33c414084a119d9 0x36fa0d5cd210942 0x35b20eecd210886 0xe0c214861d1432)) (q (w 0x7740838d1301e6 0x17740d587e31a42 0x2a3c1c241ab80ce 0x34842508cf10356) (w 0x7765b5870a8357 0x297a113c37f13e1 0x12840d5838108ca 0x5cc40442339a42)))) (q (q (q (w 0x6ac69084a1046b 0xa061df87828493 0x35a4383824d0f35 0x20240ba814f02ee) (w 0x17dc6d682491ada 0x1c5469084a10356 0x19c2ee8cf10a7e 0xdfc4b442338466)) (q (w 0x34aa0d5c1ab0466 0x385a119cb8f0bb6 0x92632886a71922 0x2fba182c92f1c79) (w 0xd741b083850646 0xf9e4f385f71cb6 0x71c47c85451235 0x71c1f38606838f))) (q (q (w 0x2f44f38d210fee 0x1dec05e8db2838f 0x1ddc2338d2708ca 0x1bb21f3c9e7150e) (w 0x34841f3852f869a 0x12ac0b984c487cf 0x71e1f381c68c3b 0x181a1f3c3431a41)) (q (w 0x14bc6908343038e 0x12ec1b841c79a42 0x1ac61a68d208a5f 0xab238bc34f1a41) (w 0x17dc47742ad81ba 0xcc419982328eb3 0xb1c46a42339a42 0x1e6e65a86508f23))))) (q (q (q (q (w 0x176c0ac815b1a4e 0x2ef41f38607038e 0x174648813c8f7b 0x71c2ed8d210696) (w 0x2b723dec7bd177a 0x1ef23f1c46108ce 0x1ec23decd21069e 0x160c45447b18bee)) (q (w 0xb2450745838bee 0x205242acbc90eca 0xe2c5e048a98956 0x36dc27884f70a56) (w 0x87c15480710eba 0x71c2ed89e70c02 0x1c5c5de86b106e2 0x257c40a452b83aa))) (q (q (w 0x16ac48448bf829e 0x13c43ae45d78bae 0x23c429e85291772 0xfe41fd85d70eca) (w 0x1c46db841313aa 0x14ac65a8d270fa6 0x320c13481cd0386 0x2ef43de837113ce)) (q (w 0x1c5c45f82390c0e 0x67c0e385db0ec2 0x67e35883e704da 0x33a134c4091221) (w 0x9a473d80090dae 0x11441e784d5070a 0x26140eb85ef0a66 0x9b40cf81e50a8e)))) (q (q (q (w 0x1ef435889e71a42 0x71c2ed86fb07ce 0x220411d8854819f 0x236c1c2419f8bee) (w 0x18b40748aa304ce 0x75e1f386b113ce 0x7a41fd84e709a9 0x67c0eb88ab0fb6)) (q (w 0x14fc2f98bcf08a2 0x279c69088bf019e 0xf9c30387170f7a 0x33e0e385db0df6) (w 0xc8c19a87fd06c1 0x34842fb8239019e 0x176c1f386070e2e 0x15144f840cf838e))) (q (q (w 0x32d4124419f9792 0x176c35883710e2e 0x1f346db41d7838e 0x1f4c63c80710ca2) (w 0x1ef40eb8d270192 0x181c37d8717177a 0x176c358837107ce 0x7432841d7838e)) (q (w 0x5640ad88a91a4e 0xf9c3038717177a 0x75c0f2c1c70bb6 0x20e41f7853083af) (w 0x2f041198cdb09aa 0x279c29f84e31602 0x1d82067c1d7019e 0x71c2ed80cf0f62)))))) (q (q (q (q (q (w 0x1ac41b883e70c0e 0xb1c2348d26819f 0x79406782c90eca 0x176c37d83e70c0e) (w 0x33e690834b038e 0x7420e3c91304e9 0x1e1c0e841d7819e 0x7a661786ae83cb)) (q (w 0x744119c5bd1c45 0x9b6671871e8493 0x9d635782450d3d 0xde017803706e1) (w 0x1d221f3c4c307f5 0x12ec3a443ef9716 0x176e03886aa8a57 0x181e3558e170ca5))) (q (q (w 0x1c94355888f0ca5 0x320413b46b1805e 0x16d62da87a08e2f 0x81a3d0c3510de5) (w 0x37c0dd47b19146 0x15ac1b847bd8dee 0x32ba2b5c4fb06a2 0x19ba2d2c2d90b4a)) (q (w 0x1eec4ef87fd88d2 0x21562e086ab0b82 0x32bc4b0844d0c59 0x37c52589c29103) (w 0x228e0018de0911f 0xfea42ac8551a71 0xe5a454c3fd079a 0x350434348c98b42)))) (q (q (q (w 0x235633c863f0cba 0x236e66f860d1831 0x23e632b84c906e1 0x4f45ab8de511a9) (w 0x362c10684c49213 0x3604351420d8822 0x247e1a58cf09223 0xa3249ac34d19e1)) (q (w 0x28c5d4428d95ca 0x24d41ae83708147 0x33c472b85fd071e 0x89c3e98dd692b3) (w 0x15f464f823b16fa 0xe1405e87030a1e 0x17cc2a485f10b56 0x25641a78ccb092a))) (q (q (w 0x279c49a8371123e 0x2ab42f98e4519e2 0x33c44ac89e7092a 0xe042068aa09397) (w 0x27541ae838493ab 0x143c2be857907ae 0x2ab44e58333171e 0x256416e8dbb092a)) (q (w 0x24d41b88cf113ce 0xd2c3e9870286bb 0x36ea4acc0bd19e2 0x17c32c8265060a) (w 0xdc467885f712b2 0xc1649a835d0472 0x17dc2a4849d1485 0xd7411c80bd13ce))))) (q (q (q (q (w 0x19d44f882dd1b76 0x17dc4594305860a 0x1c0c1ae8239017a 0x33c472b83050ef6) (w 0x33c45308cf10696 0xd7608f8632860b 0xfea459c0d50001 0x2b1c32c838d0812)) (q (w 0x1b402e807100be 0x38f46788e1f0702 0x1b66788a6119e2 0x2294079809d1995) (w 0x2b6421d8ac7153e 0x140018cf10706 0x2764f3806d102e 0x205c00288e31651))) (q (q (w 0x2741a78ccb14b6 0x33c4679893506e2 0x279c03680bd060a 0xd72036c91f0e06) (w 0x354487409d823a 0x2eb44d18cf31bb2 0x17fc13980b71652 0x18cc4f3809d09ae)) (q (w 0x33c41a78ccb00da 0xc8409a86e086bb 0x18040fa83330322 0xc820fac2c1058a) (w 0x1b4c0fa81f10eb2 0x27405e87670e76 0x91410789e719e2 0x247c38183050eee)))) (q (q (q (w 0x2c8403686330142 0xd741828777017a 0x247c381834f1996 0x265c526406d99e2) (w 0x78c190409d902e 0x11ac33a40a18666 0x17dc1a78ccb0626 0xc14036809d0eee)) (q (w 0x247c38189e719e2 0x1ddc1ac891f178e 0x33c472b80bd060a 0x2722036ccf11c3e) (w 0x36ec19185f7058e 0x33c419a868d065e 0x1b42ec891f0dfe 0x255c0a781d8813b))) (q (q (w 0xc8c4f387750592 0x1bfc678832f1b76 0x176404e8671123e 0xe246f741e380da) (w 0x19c423481e283eb 0x27603685d9013a 0x15f20f1c5f70539 0x32d432a429d8a1e)) (q (w 0xd765dc8370860b 0x33ca319c44d1af9 0x3cc48f86ff0d9e 0x1764088868d02aa) (w 0x279c08d8ccb00da 0x1e447246d399e2 0x1cee24a89e68dc3 0x1d66190834d1501)))))))) (q (q (q (q (q (q (q (w 0x122c3ac80b70519 0x1b4c39d85f30912 0x247c04e8cf113ce 0x2741a18726813b) (w 0x1b6678806d0bb2 0x27638385e10e4d 0xa3606585ff08b1 0x16742d085cd1a01)) (q (w 0x17dc14684270b2e 0xd4c681806d0bfe 0x35bc00985d98696 0x1b4e1a282bf0696) (w 0x352450088030025 0x134c40b8a050a12 0x2d8c41785a1074a 0x340c3dc806d0bfe))) (q (q (w 0x1b4c1a58d6f06a6 0xea416a85d88027 0xd1404e8d011ade 0x4e1a580130bb3) (w 0x20ba2ecc34b0bb1 0x4c2ec8b63149e 0x1bba009c06d0da6 0xe1427482bd018e)) (q (w 0x11ac26983a9140a 0xb8c5b1882f08c6 0xd2c3dc806d0bfe 0x10c42cb42e38026) (w 0x17fc6fe44638b4e 0x176671b884688d7 0x17dc235895b0b2d 0xd2c1718d010bfe)))) (q (q (q (w 0x31c52084fb00da 0x134c1a584e9057a 0x186c47e83608da7 0x1cee1918cb50bee) (w 0x12142c685f1117a 0x1b460783bb021e 0x2743dc88171a06 0x63c60482bc8777)) (q (w 0x1cea20fc4d3083e 0x2af41e685f30aee 0x107c21b8a51154a 0xd4c68183510776) (w 0xe1440b86d30026 0x27403687b908c6 0x19521ddc34b068a 0xeea20fc6490bc2))) (q (q (w 0x255a1ddc01308ce 0x17cc191833f0c36 0x119c24a83850a9a 0xb7c16b8cef196a) (w 0xeec15f82db013a 0xb8c680806d08c6 0x1ee41a98d030026 0x17fc22b42d78696)) (q (w 0xe242cd842705b7 0x1b416b83a91a9e 0x13ec27742df8696 0x17dc16d85c9070e) (w 0x167468082df0bfe 0xea42cd84270b2a 0xd2c171806d05ae 0x1fec40c812085bf))))) (q (q (q (q (w 0x33dc06f861d0852 0x118c009835305be 0xb5c1a587b904f6 0x2e0c000401380da) (w 0x1ee4686880d084e 0xb7e231806c85af 0x30c0c942e38f72 0xafc164809d1916)) (q (w 0x12c4083859d0b9a 0xf5c68185f313b6 0xe1416b8a510d7e 0x17dc68082e30f02) (w 0x20240098d0d0bfe 0x30e3dc84950fba 0x1254061887512d1 0x53c061c7b900da))) (q (q (w 0xb5e0a787b91b16 0x12842f987590915 0x362a171c3350222 0x54c32543a9829e) (w 0xeee5e286830d3e 0x125441d8807003a 0x12c6171814f065e 0x24ec2f985a7161d)) (q (w 0x1b425884951012 0xea616b83a9029e 0x5640ad83050ce1 0x1c9c16b834f0d5a) (w 0x5843cd8c3e860b 0x12c6390868902be 0x12c419a834f117d 0xea416b83050bbe)))) (q (q (q (w 0x294a16bc2d70686 0xb7401743058706 0x12c61c189ce8753 0x285a2a6c49d1539) (w 0x158c40745c982ea 0x186e2aa8e648b9b 0x245a369c3db1bfd 0x5e43f9473b909a)) (q (w 0x1d660ac87d282f3 0x22b23b3ca2912f9 0x16f422d479b8ac2 0x203e2e1890e9007) (w 0x9a2189c6110625 0x11a43f142698702 0x20ae5b7882a8fc7 0x173a2ecc0030bb1))) (q (q (w 0x183418445cf8c1a 0x184630889f48613 0x1fb241dc97111a9 0x157c01e47ed805e) (w 0x183e30781d0807b 0xd82423c8171c1d 0x16d21b0c359005e 0x56c4bd45b58c1a)) (q (w 0x21d62088e10909b 0x12d245fc56316c1 0x119c40344b5805e 0x1b3c00048d5902e) (w 0x109c57e8cfe91c7 0x243e70b865491cb 0x1da248bcdb50e4d 0x362c3dc491f8bbe)))))) (q (q (q (q (q (w 0x132c1b840c38186 0x30c0b3841f06aa 0x4c6868d0105ae 0x225a061c469069e) (w 0xb5c03685f70b42 0x30c6b782c70f72 0x59e009834f1a1a 0x17fc2fb88e508b1)) (q (w 0x35bc16380cd00da 0x59c68080131a1a 0x1c22061c0c3069e 0x2720b3c7370bc2) (w 0x30e1a780c30692 0x1ee244bc1a71119 0x1ee2472c343092a 0x30c68182d7140e))) (q (q (w 0x4c1a18d0d11ca 0x343468180d51bfa 0x30c00985ff0686 0x11ae06a846a91cb) (w 0x4c68680c31a06 0x17fc2fb82c905e6 0x3434472809d00da 0x11ac2cb42f38026)) (q (w 0x340c1798d010b42 0x30c009806d1a1a 0xccc1988c2485e7 0x102463c865a88d7) (w 0x1acc5c18704926b 0x256621380c30026 0x256e2f883db175d 0x1424283846b070a)))) (q (q (q (w 0xc0db49978b42 0xe6c0f8806f09ee 0xe141a687d716b6 0x2ebc05a83db0642) (w 0x265c2d080130be2 0xbcc41784d30886 0xbb46f6406f80da 0x265c5b1806f08d6)) (q (w 0x256441784d30886 0x4c03685ff084e 0x281a037c2f30186 0x1c1406186b305ae) (w 0x1f7c68388170026 0x254a05ac06d00de 0x1bc3ef8d07092a 0xf8c05a837f00da))) (q (q (w 0x24d471c83fa836f 0x1d341c5834d06e2 0x166c26980b5036e 0x239439682f305ae) (w 0x1acc009870501aa 0x1f7c2cb85a70186 0x29f2037c06d00de 0x169c1c281bd157a)) (q (w 0x2d603682f30b2e 0x3540dbc34d0a5d 0x7c6463869a837b 0xf8c05a837f12a5) (w 0xb5c0de40b5892a 0x300458a41bd85e6 0x122c1e883cd0bda 0xdc4038813b01e6))))) (q (q (q (q (w 0xe1c1c486fd069a 0x6f4379838508ae 0x239416b80130bfe 0x109c03785c705e6) (w 0x125403680b50862 0x2804430850a85db 0x2d0c53f858d08d6 0xfa400180a107fe)) (q (w 0x3cc24583ab0792 0xd341b880710276 0xf8c16b80130c02 0xe2437e806d06fe) (w 0xbcc2ff8457070e 0xbb424a80b5084e 0xfa2050c1bd0026 0x100c5be882b0a3e))) (q (q (w 0x32d41a6864106e2 0xbb61f186010d5e 0xf261a68a210851 0x30dc176862d196a) (w 0x17fc22c890d08ae 0x1ab4218842707c6 0x30c00980a10d36 0x1b405a82f311ca)) (q (w 0x3cc04c40a1892a 0x100c030860110fa 0x1c0431683c88133 0xb6c1c486fd0132) (w 0xb242e381b11712 0x109c17982d7196a 0x125403680b50862 0x2840f885c70362)))) (q (q (q (w 0x4c06188e500de 0x35465a8e6e8133 0x6c40f880990de6 0x30c16b80130142) (w 0x26603785c711ca 0x1162050c24d08ed 0x1bdc06a85ff143a 0x2d604c82d70026)) (q (w 0xecc07984291d11 0x2ac216dc4850912 0x1fec1fb82ed81e6 0xe1c62584290766) (w 0xb6c213845708b2 0x4c05a80df0bfe 0x125416f80c305ae 0x5fc5da8a4a816b))) (q (q (w 0x26641d98429070a 0x362c06f89e10c56 0xb8c24a80df1942 0x26416f80b50d46) (w 0xbcc47280c300da 0x1ab42ef86a68133 0x2c3420a8af4816b 0xd8c590823919a6)) (q (w 0x195416b83710bee 0x2d406a837118f2 0x4c33082c90186 0x1bc4728099122e) (w 0x1b3c0798321069a 0x2d2c3da868d066a 0x4c33082f305ae 0x177c0618099016a))))))) (q (q (q (q (q (q (w 0x30c0de80b485b7 0x6f600980990cc2 0xe1c3e642db85b6 0x17fc63c865108b6) (w 0xb6c0de8b4b01aa 0x239448b80130cc2 0x1740618099016a 0x198450d82f31c3e)) (q (w 0x30c04c80b50026 0x177c344409985ae 0xd0c48b40c38d1a 0x2c3c1fc41bd8f72) (w 0x26400042d78f06 0x379438c42db8026 0xb8e59586ea85bf 0x183434980f50e31))) (q (q (w 0x195a179c133170e 0x254a1e4c65b0c1a 0x2a4c20b844315ee 0xa0c3dc43cd9b16) (w 0xcdc4d540138026 0x1d846c1875c87ef 0x1a3a235c74f0ca2 0x1c62285c6930c1a)) (q (w 0x360a28fc7150c1a 0x17044fe452f80c6 0x1aac2e086a48bbf 0x1ac62e086b08dd7) (w 0x1d3e2e088550e21 0x1fee3a286e90cdd 0x2602415cd170d39 0x33a42bb48c795ca)))) (q (q (q (w 0x26442a088390af6 0x199416a871891cb 0x1d04081870a921b 0x91443b49358d46) (w 0x25660f886b290ef 0x1de24cbca0d0de1 0x26ae38087290592 0x1c42472c8e51475)) (q (w 0x26e22e1c6f10b86 0x1902105c51d0416 0x11da126c6af049a 0x1c1a4e4c69f12b2) (w 0x1c8438e864b1572 0x15ec0e685769397 0x272612289c88aef 0x2b2433449cf8d5e))) (q (q (w 0x1abc038874893ab 0x1d342af876e93bf 0x69c48f887a93cf 0x33c16d82830cc2) (w 0x1fc4470491f8f72 0x238649c83bf01be 0x27d62988b810a75 0x27f608c81150fdd)) (q (w 0x281639485530e49 0x1aaa503cd310e91 0x1c0a506c6fd01aa 0xd02507c6f10bba) (w 0x17cc46f81fd0356 0xee42a2849d0a6e 0x25a40fec06d019e 0xf144208484942f))))) (q (q (q (q (w 0x10be2178536878b 0x21061dc85450be6 0xd1c4b4849d078a 0xf1603680cf142e) (w 0x7f402583471081 0x151429b849d1262 0x7f603680cf0772 0x210638385dd0e55)) (q (w 0x1b9e22589130dcd 0xf1416d84d30481 0xa76129829c8483 0x14e64fa89a90a71) (w 0xd1424581251b15 0x293412083d107ae 0x2d8c1d2850f0a12 0x2b944c0851d1372))) (q (q (w 0x23cc3dc820b05b6 0xd02092c3c50b42 0xba417087d5154a 0xb6c5728981024a) (w 0xf1428e820b0f72 0xf144dc801911e6 0x1edc2cb412591e6 0x2efa120c5a915ca)) (q (w 0xba61208981184a 0x115c5c18bb11419 0xf1622b8c3708b2 0x49438c85e30ec9) (w 0x1c00686ca8a1f 0xb54359400b8016 0x5ec0ec47b78cbe 0xcbc19a88068fab)))) (q (q (q (w 0x285e0888bec941b 0x246a48cc919063d 0x9da48dc4ab1012 0x155c71a4a1d8ac2) (w 0x290e23488069453 0x1a72527c10506e1 0x284e2158a130686 0x1fdc20589e90f0d)) (q (w 0xd346c849e98efe 0x1aac07b847894a7 0x1d8458b86ae88f3 0xe6c3fb4a558d1e) (w 0x29f65918d9c94c3 0x18043ae84790d15 0x1584117837088f3 0xeac106814508f2))) (q (q (w 0x27dc0a483fb09c6 0x12ac2478a7d0822 0x5165308495094e 0x123c23c855314a9) (w 0x1e1c04584950956 0xfec02e83f50756 0x1dfc53087f70816 0x1fcc4b8422f828a)) (q (w 0x102c045822f029e 0x1dfc3c387f713d2 0x5162558a61028a 0x8be38a85510e25) (w 0x79e25384a303cd 0x742205cc790ca1 0x2c6c3404479922e 0x27a662b870f01ee)))))) (q (q (q (q (q (w 0x295632a81530d19 0xce12f803300b5 0x75a02dc54b11d5 0x250c69142338466) (w 0x1a14194871c94c3 0x24264b8890894fb 0x4e253fc2611979 0x274c7394a8182a2)) (q (w 0x4940e84a8f8a7e 0x36845dc8dc0953b 0x191a54fcdbd0a1e 0x1942551c6f302b6) (w 0x3112559c72102b6 0x94c66d4ab98ab6 0x2b660178478958f 0x2b7635781550d1d))) (q (q (w 0x38522b6c4030ad9 0x18fc0a787d300be 0x19fc0b6867902fa 0xd143414af5868a) (w 0x2bf616782d50cfe 0x196a488c9110e39 0x57c0b08677196a 0x2bf657e865c961b)) (q (w 0x2d42587c5471841 0x17c6f24b158706 0x2cbe2688de29657 0xaa2161c4ad0585) (w 0x153457b44ad83b6 0x2b3472e838496a3 0x2d6e3ed872896af 0x2d8627180e904cd)))) (q (q (q (w 0xeac39483ff1c06 0x83c1f6861b07d6 0x11e41c480930ac6 0x24e2b1802f08de) (w 0x209c21b811511e9 0x20d439243eb8e3a 0xfb223cc71f005e 0x11bc3ec4b6b9736)) (q (w 0x9427c8b6a9703 0x1fc3f788570046 0x122c24483ab086e 0xfac1f1805d1702) (w 0x12242c688c480ff 0x13443928e61092a 0x209c001805d00fe 0x2dae38f8075000a))) (q (q (w 0xf8c42b84dd08f1 0x2e065cc872490af 0x8c012808510ae 0x1fa42bc3eb13fa) (w 0x11e203fc4d11162 0xf8c42b807f11d2 0x1246fd407f87d6 0x22c624a848890af)) (q (w 0x2dac42b87ef086e 0x202457b8d7490af 0x2dae1f183b90852 0x1ca42018c7f1701) (w 0x12545b584851506 0x9403a81250c96 0x27f408d81410046 0xfac38f807f10ae))))) (q (q (q (q (w 0x24c325407f80ba 0x1c841b8871f0b82 0x1fc0428075104e 0x2e64392800500ba) (w 0x88203ac023004a 0x3f431381df03ee 0x4fc35e871b0202 0x1bcc06a81a70f36)) (q (w 0x1746de85e30696 0x1d434f80110a32 0x1c942b0871f0e42 0x74401180251732) (w 0x170401783710ac2 0x945cc87250e3e 0x36c22e40858046 0x35463f83ed0802))) (q (q (w 0x23a46ea83510de6 0x1dc044864b0e3a 0x17438f85c1010a 0x1c9400886bd0e46) (w 0x1a7c01180251732 0x2352008c72100ea 0x7d44814077892e 0x116c06586670852)) (q (w 0x1a7c470871d1baa 0x2e64392871f0b82 0x8c01280750022 0x11408587ee8023) (w 0x2a72012c0111b7e 0x125c5d940758696 0x4401284370fde 0x2166f28706804b)))) (q (q (q (w 0x1a0c34f80771bc9 0x1bcc46a8a1a80ef 0x122c03b87070696 0x1fc34f805d0092) (w 0x1f642444049804a 0x4402487ef086e 0x240c214404988de 0x1a7c02e8085100e)) (q (w 0x1fbc21b811d0d06 0x440128049008a 0x2d6a012c71f00fe 0x28ea024c4fb09fa) (w 0xf7a03bc53f14c6 0x1c8203fc4130822 0x21040e84085936e 0xbc0424089805e))) (q (q (w 0x195c0ad86ae810b 0x2a8c34d40938e52 0x192c5168e6281b7 0x56c516863c81fb) (w 0x1c3207ec0fd02b2 0x291454b41018856 0xdc43be8c648237 0x192c1a583510e0e)) (q (w 0xe440da8b990e4e 0x1c9458385010e52 0xd142db872d0b82 0x1c1c5e883708283) (w 0x131c1a5835107fa 0x1e41c881b509f2 0x1a7c0a081df868a 0xe445cc872706a6))))))))) (q (q (q (q (q (q (q (q (w 0x20b42e08725036a 0x1fbc38f86050bfe 0x2740e84141868a 0x1c9c04e82ee83eb) (w 0xfae24d87a483ef 0xecc39384b50e41 0x292c4cc8385076a 0xd4c34f80790812)) (q (w 0x10061a88371068a 0xd141a5802f03ed 0x300a22dc35106e2 0xe04605843107d6) (w 0x104c0ba89d687d7 0x15844398724896b 0x1c84313c79f0826 0xbc200845b07d6))) (q (q (w 0xd2c383835300f2 0x10061a88371068a 0x1c8403c802f0c4d 0x227c392445b868a) (w 0xeac2ae81df03b6 0x116c60589210e4e 0x1c1c1a980791806 0x2104395835106e2)) (q (w 0x12d41a2834b0802 0x1c9c0ed889e83bf 0xe1439283ab076a 0x102452588731332) (w 0xdc4200872b03be 0x1e41a583510e0e 0x1e60a083450fde 0x10ac0efc10308f5)))) (q (q (q (w 0x10061df87210756 0x15841a2834b0111 0x7d2044c35106e2 0xd141a581f5805e) (w 0x129405f8afe88b7 0x55c1dd8667111e 0x1c8464e87bf029e 0xd2c38383b5077e)) (q (w 0xd4c34f864b00be 0xdc42b0845b0022 0x2241a284dd06a2 0x1cb42348666817f) (w 0x1c843df830902ae 0x266c03f83eb0e52 0x1a7c02f8707111e 0x26641ff801109ba))) (q (q (w 0x1584044845b017e 0x192c1a883710696 0x1ca2008c34506a6 0x266410085570822) (w 0x1344420835106e2 0x1c941c881b509f2 0x1fbc0a080790022 0x210420083450696)) (q (w 0x1c1c38f84d10e56 0x13e41a9869f0696 0x443928391036a 0xd143f7814100f2) (w 0xd2c1a8837103ee 0x461a28141005e 0x1e633885590cdd 0x1aac3a98a190cdd))))) (q (q (q (q (w 0x1ab450c867080ff 0x2acc35340898eaa 0x195c02f86ae817f 0x4e00980ce8283) (w 0x7de33b81590d65 0x2662184c5a112b5 0x21540e843cf879e 0x1c42200cc551482)) (q (w 0xf3a200c401106a 0x286433943cf87aa 0x8021eac6af16ba 0x14045834201824a) (w 0xecc202899888b7 0x23bc097447b92d2 0xaf413e80c111fa 0x3274008802f06a2))) (q (q (w 0xf3c22f847b0696 0xd14425817f029e 0xc22d85d506a6 0xf4c6518469000a) (w 0x6d44b486451332 0x21cc0108b070722 0x2d7426440c18c8a 0x23f42b786af0cae)) (q (w 0x24a1e7c4fb06e2 0xdc447e83cf0ade 0xd14017841306a2 0x140088b0709f6) (w 0x11ec1a583530006 0x293a1e7c3ff08b6 0x2bcc4b443d386a2 0x2c1406084d7079e)))) (q (q (q (w 0xbc20040c18722 0x31545208125068a 0x270c262814f06e2 0x3041a8846515d2) (w 0xf3e2d180df1332 0x30423289c31085 0x117c0028439079e 0x1fc1a88036879f)) (q (w 0x4409283450206 0x3044338003000a 0x1fe0928a1c806f 0xf3c06088670401) (w 0x1aac01b875c8403 0xde23483cf0182 0xdc401b85610401 0x1fc388403786a2))) (q (q (w 0x3044338345006e 0xd4c1e7835106e2 0xdc0608324806f 0x8407040378696) (w 0x3063a78a4080ff 0x8061da83b30025 0x107c37089871651 0xa34065842718f2)) (q (w 0xd4c68181591482 0x2746b7835106e2 0xc961a280130696 0x1034620853f085d) (w 0xc1a583511332 0xf3c1008af6879f 0x15ec24a8984879f 0x1b42a589cd1156)))))) (q (q (q (q (q (w 0x273445585768803 0x2fa4233838488b7 0x15240e68b0709a6 0x120c4c9447b88b6) (w 0x14442698b71070a 0x15244cc857d197a 0x15c40e9448388b6 0xc422d847b0906)) (q (w 0xadc159840119de 0xb6c192827d0506 0xc61e7801300da 0x17fc6b782d50b9d) (w 0x340427e8345013a 0xb6c1418d4b006e 0x2c1a192c03100da 0xb541928d4f11ee))) (q (q (w 0x2742ff802f1ade 0xa0c01b8d01068a 0x1fca192c06d05b6 0x80421443cf829e) (w 0x1b445c83251332 0x151c32743258062 0x4a41a04401864a 0x2b342278059193a)) (q (w 0x130c120835310b6 0xd1420980df080a 0x10041d089130006 0x12440674059864a) (w 0x348a02cc32500b2 0x32a46de8159079e 0x9061a2832500b2 0x9046d984291a45)))) (q (q (q (w 0xd441a983711a32 0x36f428780311b82 0x26641008ca9068a 0xc61a5832500b2) (w 0xefc0c58c4f14a1 0xd2c018806d019e 0xefc24a8a5080b3 0x90602c828505b6)) (q (w 0x29ec6e081a10da9 0x134410083851602 0x36f414282db1a6a 0x2c82192c34b068a) (w 0x370415f8039079e 0xc940dc8bfd057a 0x6640fd87d70b4e 0x36f41a8837103de))) (q (q (w 0xc41a282850482 0x1640ea834b024a 0x1b0201cc0310316 0x63c35d85e116aa) (w 0x179429b40598d96 0x10dc1df87a50b2e 0xe402c828505b6 0x2b2a0dcc0310696)) (q (w 0xb6c26885a701be 0x104c5654241850a 0xd4c1a882d7011a 0xa1416d85370062) (w 0xc41a5803900b2 0x13441208597086a 0xe402c828505b6 0x201a120c34b0062))))) (q (q (q (q (w 0x298215fc14f0fe6 0x27a452082bf08ce 0xd4c68c87f70956 0x348a192c34b068a) (w 0x53c214895705aa 0xc8c2d383851012 0x14a419285f30bda 0xa1416d82410402)) (q (w 0x143c018803900b2 0xd2c0dc83451b7a 0x46c47d8da08403 0xd441b882450a1e) (w 0x264445a853d1b82 0x6e46de82010a66 0x1641a2828505b6 0x6e6018834b0072))) (q (q (w 0xd4c49c84090119 0x205c1c582d706a2 0x14ec52884d50932 0x1b406783bf0a6e) (w 0xc401c80590372 0x6146d440398696 0xffc5ba83510a7a 0x122c4f080598dae)) (q (w 0x210409b8e5d102e 0x18041a2802f00da 0x61601c83c10696 0x2cda0dcc8e71835) (w 0x6e416d827d099a 0x122c087804b008a 0xd2c0928345090a 0x6140dcc4950782)))) (q (q (q (w 0x244c1fc41858072 0x9144448ae08403 0xdc429e853f1b82 0x180401781eb0a62) (w 0xf0c1a583451b7a 0x7ae01c81850026 0x14dc29e853f153d 0x11e1e18c1b008e)) (q (w 0xe41a2835106e2 0x4c06781eb09a2 0x2e7201cc34b030a 0xb3400581ad0ad6) (w 0xd146de8601005e 0x37042a3853d019e 0x6161a580130a7e 0x6146d0835106b9))) (q (q (w 0x143c29e853f1b82 0x4c1a583451b7a 0x36402386ca830b 0xd146de8c731a46) (w 0x34641a883710072 0x143c009803106a6 0x2b7c29b40478696 0x56427941eb8786)) (q (w 0x3640238d231b82 0x37c68c81eb0d96 0xe401889d306a6 0xd2c1a28dbd0a1e) (w 0x11e0098185019e 0xf0c36580af1b09 0x61402384d114e2 0xd2c01880cf0026))))))) (q (q (q (q (q (q (w 0x2b447a40138072 0x63c54d40478162 0x11c1df834b0062 0x4a018c0390026) (w 0x2062056c0310372 0x2b4420892100b2 0xefc0238031026e 0xd2c3008345005e)) (q (w 0xe2009c0130072 0x4e00982db0572 0x201c018ccb50775 0x11e1a282be8073) (w 0x1f3a02cc56304ed 0x32d45e240ad870e 0x6e62a98962830b 0x13120cdc19b04e1))) (q (q (w 0x225434842418c06 0x2bf432e80cd0a1a 0x2a4c2218461089a 0x1a1c1a2867f0bf2) (w 0x9c601782dd0d26 0x19f434582390959 0x6841a384f7038e 0x1a341d2839b055e)) (q (w 0x1afc1388af70fee 0xb743498af5059e 0xbc1a2867f0bf2 0x3b607686810d12) (w 0x25442698cfd17a9 0x129c4e38df30be2 0x9f64b4845f0b42 0x5ec54c87f704e1)))) (q (q (q (w 0xd0c0764271805e 0x142c138865d019a 0xbc1a2867f04fa 0x39a432e40ed8d12) (w 0x19fc07682710d22 0x1a1c344802f068a 0x5ec57a865c81db 0x9c410683cc84e3)) (q (w 0x3b601780ed092a 0x1a44546850d0d11 0x25241eb87811372 0x11a432e80cd08be) (w 0x129c34383450cfe 0xbc076850b12d2 0xa842e2800081db 0x309c6128b7284e3))) (q (q (w 0xafe65384f08573 0x380c2bd822903dd 0x101c65f83b50a82 0xb3e1a6806683df) (w 0xc9603688f5019d 0x13221aec0c91c2d 0x251c4b443cf82a6 0x1b417787728803)) (q (w 0x205c6bf44059c46 0x152c2f944359532 0xd2c033444f8666 0x116e04f8c1e80cf) (w 0x1f6a033c0670e05 0x1cac16a877b0a02 0x1db42ae8773013e 0x38c223dc6ed0ac2))))) (q (q (q (q (w 0x19d432c8163005e 0x742241c09f0e56 0x11ec248c7030026 0x388c2088483058e) (w 0x27c3958675005e 0x388c163849088f7 0x155c3c5872b005e 0x1bb4017847b0eee)) (q (w 0x1cac33a865902c6 0xbc3c5447b813e 0x120e376809f0e56 0xb5438180750ef5) (w 0x1d2c2b18483058e 0x1bb40178e2308f6 0x1cac33a865902c6 0xbc1b14075813e))) (q (q (w 0x11ee04f872b017a 0x108c23d823909c5 0x2c843bb407580ea 0x1cac05e86ed00ea) (w 0xb1c0334075813e 0x27c395867500ea 0x27c01786ed080a 0x139c55a853480cf)) (q (w 0x21243738541039a 0x275c21481c715d2 0x12fc0bc84111532 0x1dcc2b0876d013e) (w 0x1ddc2b1874b0aba 0x1d603386ed0aae 0xf84282820504cd 0x150418283b50af6)))) (q (q (q (w 0x10440bc80750852 0x1dcc3bb876d0e96 0x15742ab85610ac6 0x1d6033809f0dda) (w 0x116c04fc7e300d9 0x2d82033c06700ea 0x1d629f84e314ce 0x2f65b08ae71845)) (q (w 0x902033c2cf00cd 0xe2c596420582f6 0x7360e68b08859f 0xc161ac802f18e9) (w 0x27b211ac4ab0469 0xd4436e43e186fe 0x55c70b4405868a 0x11ee07c868288b7))) (q (q (w 0x11b2241c5570809 0x124629f8a871016 0x19a24cc25718d1 0x24540e844a59732) (w 0x12d61848066895b 0x19b225fc87900cd 0x18437b44c395da 0x1843a644cd8c8e)) (q (w 0x385c32844f38cb6 0x225c355450d8d4e 0x14ce32f869b0d66 0x14d633980cd0e01) (w 0x122229dc49513c9 0x2b9414480b3016e 0x15ae3dc82db092a 0x53c3468bed0ebd)))))) (q (q (q (q (q (w 0x4f407980f50206 0x834508456f827e 0x1954209817d1292 0x15de038805f0e8e) (w 0xd1437f8df10001 0x12541e645cf805e 0x31c435643cd841a 0x1bfc0bb816d0d1a)) (q (w 0x392a2eac02f068a 0x1ab22f2c02f0aee 0x3342f286038692 0x17541e680010ebe) (w 0x175601783450dfe 0x179654c87f71afd 0x1c4c2ea867102f6 0xbc1a18771005e))) (q (q (w 0x15dc064856e8bab 0xd0c38983450dfe 0xbc3388603005e 0x17542b28a1108d2) (w 0x11a42f2851e8acb 0x15940ed802f0686 0x20ac0a886808adf 0x175634e84950956)) (q (w 0x10042f2ce290c91 0x2474688870b0baa 0x1a742b786650192 0x1fd42b281db0692) (w 0x180e01783450686 0x175426284230bc9 0x147c1068d110e16 0x15bc33280c90c06)))) (q (q (q (w 0xd0c1a487f50d3a 0x15940ed802f068a 0x1c0430687048adf 0x1a722eac02f068a) (w 0x5b4332864906ba 0xa9c3fa817b02fa 0x15940ed802f068a 0x1bc22b2c56f029e)) (q (w 0x15be0178345054e 0x181a2f2c5f90561 0x10a41cd897109ee 0x17940d081a70fee) (w 0x12ac253802f0692 0x181e214854e8c07 0x15cc301802f068a 0x260425382970bde))) (q (q (w 0x9cc1a4881b118e 0xbc12d826504c2 0x1741fd8b7c8c07 0x5f43c483c88c4f) (w 0xc32327c02f0bf6 0x19d64af865985e6 0xa2c464851f148e 0xd241b78397052e)) (q (w 0xd142fb86030686 0xe5e1398565005e 0xd0c28f85f70ce9 0x180e0178349148e) (w 0x91c339878f0ef1 0x5ec0be864f0792 0xd2452385d50c06 0x28c64c4603805e))))) (q (q (q (q (w 0x18b42bd854b0a92 0x180e13985a70c06 0x14f45a285231421 0x17bc2f884c709a6) (w 0xa2405b86030b26 0xd142fd85f70516 0xbc1a183970aca 0xbc1a18e068a47)) (q (w 0x1a6c40786aa8c07 0x153c1ce86270c06 0x13042be87f7168a 0x12ac0a7817b02fa) (w 0x2b941be83731276 0x148c0ce8293052e 0xd241cb8273068a 0xc244b44293805e))) (q (q (w 0xb7417f828b0613 0xbc1a183450526 0xdf61bf8c508527 0xca1cbc1e10d91) (w 0xeb404d84c507ba 0xbc02e839716fa 0x131425380328137 0x3162019c02f075a)) (q (w 0x142c28f83dd82a6 0x2eb413e8a470792 0x26c019808d072e 0xcec19c84b11302) (w 0x1400480b3016e 0xd241b48afb0516 0x83c01783450686 0xe4a04dc293052a)))) (q (q (q (w 0x4f200fc1d3003e 0x17c0a981d39896 0x26a13ec02f068a 0x26e149802f06ce) (w 0x321b3c0f70271 0x18fa006c02f04c2 0xc1c34e439382fa 0xd2419182730bee)) (q (w 0xbc149832f0aca 0x18b4230890884e7 0x144423643978846 0x169c262857f02f6) (w 0x134c2c985e90bce 0x9cc16e8397197a 0xcec1a4800d1302 0xcbc1458afb016e))) (q (q (w 0xbc19c809b068a 0x12e2139c293052a 0x17a42f384c51252 0x134c2c98aeb005e) (w 0x26041398aeb197a 0xa2c05b8349001a 0x26c197833915f6 0xa4c14a802f068a)) (q (w 0x26e2fb888a801b 0x2672139c5fb1159 0x17c6f3428b8822 0xe5e20883f88527) (w 0x19a25ccc7f0001 0xdbc1ca44c18b36 0x27dc29d838d073a 0x1fdc2518495041a)))))))) (q (q (q (q (q (q (w 0x1a8a1c6c4a7005e 0x1a8a1cacb7d0fa6 0x99432683490f12 0x17ec1c681c70472) (w 0x71e4198565005e 0xbc106836f0439 0x5b41ca866886df 0x13140a7817b02fa)) (q (w 0xe3601783450dee 0x53c0bd835d0cd1 0x1a8c01783450dee 0x24d4461870a872b) (w 0xf341a184291912 0xbc16e85f7072a 0x108c326841d082e 0xbc1b78349071a))) (q (q (w 0x17d21b7c1c70aca 0x15c449a870b0616 0xf345498343089a 0x1be401785f7098a) (w 0x19a41ae864c8617 0xc2c0a7817b02fa 0xd1437b86f90d46 0xdbc0e3802f0aca)) (q (w 0xe94644896c8617 0xdbc185820d131a 0x71e01782dd038e 0x1492185ca6f1781) (w 0x30721b7c5fb0bee 0x2e4a1c6c5fb0bee 0x317c3c483958692 0xc2c11c826504b6)))) (q (q (q (w 0x105e01785fb0fa2 0x311462f86091721 0x2ac1b5829e8a47 0x24ec25185970872) (w 0xa9c29185a907ee 0xbc006823904ca 0x15940e384170a96 0x134c5db829e86d7)) (q (w 0x165c21c8b450156 0x16a41fb893b0946 0xe3a14fc02f001a 0xdac14f8c2511da) (w 0x159420b854b0a92 0x2e5c630429f801a 0xd245c9807104e6 0xd143f48007184e))) (q (q (w 0x71c1f1802f0aca 0xdae2a5829f09ae 0x15242f885af071d 0x12cc2e7867087ef) (w 0x1d7a20bc1c71636 0x105e29e8417142a 0x1bc43888d1104e5 0x2d1421484170686)) (q (w 0xfdc24784950956 0xf8c2b2802f068a 0xdac37c8549038e 0x2f4a139c29f00ce) (w 0x71c1f185650bf6 0x9cc13282390692 0x99465c4273805e 0x10745e0429f805e))))) (q (q (q (q (w 0x2d042bd436b84e6 0xa7c01785fb0692 0xf8c2b2827306d6 0x2a241ca4273838e) (w 0x19ec5c8802f0bee 0xcbc19d8339066e 0xbc2b282730646 0x18b4288857e84e7)) (q (w 0x98425185eb0fee 0x1c3a14fc02f04e6 0x71c2b28713071a 0x153c61b8e0a86d7) (w 0x13140a78c590002 0xbc1a28a7f0852 0x295462c438d87c6 0xf7434443958d5a))) (q (q (w 0xdbc1d78bd70ca2 0xe361c68423072a 0x18c5758c0d0989 0xe341cac02f00e2) (w 0x71c2b286f906d6 0xbc19d832f04e6 0xa7c2f6853d117a 0x15bc3df869a86d7)) (q (w 0xbc1a281a710f6 0xef4355438d829e 0x88c43d838d0e22 0xd142fd8a93029e) (w 0x1be41ca895d0aca 0xbc197836b0bce 0x202c0e3829f04e6 0xf3214fc36b0bce)))) (q (q (q (w 0xa7e017829f06d2 0xdae32382930cfd 0x9841b981cf1899 0xd0c48441cf805e) (w 0x5f40bb817b0df2 0x9cc14f81cf005e 0x2f5a0e7c1c700e2 0x17c41b7844712a6)) (q (w 0x2d145d4853d0a92 0x1ab41f1850512ba 0x386401782610df2 0x1be40e7869b038e) (w 0xbc1a28273053e 0xe520e7c5650bf6 0xdf40e780a30946 0xbc13086f9038e))) (q (q (w 0xf22051c273053e 0x73e52381c78526 0x17ec38088cb0c8d 0x28c2b2802f068a) (w 0x8e400f84f684e7 0x17ec111821f0342 0x5f40b681ce803f 0x28920e7c0a3005e)) (q (w 0x88e07980f91002 0x185a149c91d16f9 0x251c48589710dde 0x17cc2fc896910b6) (w 0x153c000834311e6 0x11a401783450692 0x13c40d085e4853f 0x1a7413c8c5b0d56)))))) (q (q (q (w 0x11a42e8829f0a9e 0x23cc2f985f10a7a 0xd24184806709ae 0xa7e01783450686) (w 0x1b4c48589711c0d 0xe14234885b128e 0x17cc2f884650b56 0x1ab42bb83430612)) (q (w 0x23cc017829f0692 0x252400b8400853f 0x24fc139401782fa 0x9ce107802f068a) (w 0x191c38085651b31 0xbc1a280a3002e 0xd2434d436f853e 0xd1414f836f06fb))) (q (q (w 0x182437b429f805e 0x1a6c123816d123a 0x1bc400b82730c8e 0x28c1a286ff0e02) (w 0x91e017829f065e 0x30d434e82930f91 0xcbc05186f90d5a 0xa7a139c02f053e)) (q (w 0x32121b7c02f06d2 0x6e41785a10036 0x91c19185650135 0xce419b801b00ce) (w 0x36017800d053e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491030),(3,98967590600839),(5,8043618184635646017659),(6,1121524958733230127),(7,657604719695413264),(8,932345737978658880),(9,13893034107),(11,16711688337),(12,16712048875),(14,14765203601),(15,38552297624472753115798739664146612238),(18,8966176086144683466816),(21,1085481322133446801),(22,65894058065251029718654998),(23,1572993),(24,864778000343965729),(25,64079414880733010771189889),(26,900811744359817350),(27,136903090692231),(28,105563720744993),(29,737845512785097024938428432422),(30,2312449737668424269810952225439778),(35,932345738784112673),(36,71032066612651783143350336),(43,475425196925401661345327464598),(44,864758206583922735),(45,1085494517749588141),(50,702645114417717281),(51,1982578),(52,120960172171409),(53,1002758937318736161087940681743),(54,16242262139),(55,1053940177594941527),(58,72846451592402331382431888),(59,8892389113700082729166),(60,1053968766843346968),(63,114363102060679),(66,8043645173793991540800),(68,8633787878807192477722),(69,936862535235526815),(71,6862891440529069260833),(73,8855301933380123099169),(76,128654806835287),(78,1053947878404218944),(79,16241598587),(80,508942495779127313),(81,132506855677999),(82,1085496717980950733),(83,8117414157133615882380),(84,136905372696736),(86,109407245885471),(87,98416425255046),(90,1053962170176331806),(94,614091408390024405217566900368),(95,8043645194136902647841),(96,8486484160890346070048),(97,1053962170042114076),(103,16242131067),(105,544759813722319185450640212047),(109,7084369466307731963937),(111,14228791503),(112,936862532081139847),(114,100066162573463),(116,132506923434153),(118,87971400261660),(126,8892195420977785741343),(128,4243165518152532975647),(130,549504033309073455),(132,8855279414832968810608),(134,8855270421928506237040),(137,8855279415932480438384),(139,70730204160229230425260170),(141,133606435250380),(146,16711630971),(152,923341288442667156),(154,122406174417886809864421391),(155,1058470171944542347),(156,17594266632214),(157,17594266632206),(158,17594266599438),(159,17044175241230),(160,8855148803294063091727),(161,132505916514461),(162,15436849263),(163,1117021362663121002),(164,132505044336838),(165,576527830633791543),(179,128655343706179),(181,120960507437201),(184,950361788171845811),(188,13892788369),(194,711654513299693601),(195,194621209395299),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(205,1080969475833340048),(207,1121525512382357657),(210,16711917725),(212,10847144907794660253702),(213,133053390495867),(216,1116998272919207993),(217,8670987648569691291822),(219,842216563175317526),(220,576527830096863287),(221,136903157612701),(222,128657491189824),(223,4243016880121228550169),(227,614090800347968784119477035037),(230,127006882013353),(231,74962034617483967368388637),(232,70376932425838),(233,819738697212878862),(235,1089990965181988974),(236,1117025763192995993),(238,62266542160183441509048346),(239,4501415426636164587551),(240,133606367961295),(241,4538444013425616412704),(242,8855473078960982540406),(243,136904835915997),(244,594258976740096120964541448222),(245,1062978718636040331),(247,8892389103253648261258),(248,7084369466306188484638),(249,864758206584152111),(250,8633941019887026421824),(251,9150296712871999447073),(254,133054665801851),(255,1058466322915647630),(256,121509928059022),(258,120960172171417),(259,1121528813870252205),(261,136905506914477),(262,16174932128),(265,34760712756848120325087279),(270,132506722099376),(273,74962255973909252255490075),(274,12214722614),(275,16711753881),(276,71335294263840300300902575),(278,1117013668095328408),(279,1080992565912526906),(281,1089990965181923415),(282,13490167961),(285,132505379938449),(286,1121528813198770333),(287,576523981604839483),(288,120960171901081),(292,1089941486756020311),(294,8855148803290908991518),(296,132506923532405),(298,932356186829086859),(308,1040445326866129038),(309,1080963428250927248),(310,981890279601078294),(311,355820107844632593),(312,974903),(313,75264266067892276069523486),(314,8855301933373747224606),(315,105561304514670),(317,1094498968963309715),(318,5608391188600238350353),(320,1058466322848489614),(323,1094477525801844870),(324,837769598330101906),(325,132505044123808),(326,553990588425560089),(327,1089973376486105234),(328,131957100691567),(329,9187199211518818639887),(334,1121528812326477993),(335,1121524962693226543),(337,16644980855),(339,1532033),(340,463901001410535466),(341,9150404801458388541468),(342,824242854582894678),(348,9187564043223227007144),(351,8560329705972183736494),(353,133604958503069),(358,1094503917570941109),(359,1085494517682487497),(363,1067469673812541582),(365,15704932475),(366,16712081601),(367,74960263545351978336100366),(369,9150666003644001427535),(370,1085497268072161425),(371,770172164820566063),(372,8966108523904472809640),(373,128655343706227),(374,85221747982367),(375,576527830432440367),(377,74962256091017690671734811),(379,132505916383377),(380,4243043903368260198426),(381,304557128347483404903075020831),(383,1121528264315601077),(386,292766964819157017),(388,16712097980),(389,132506990379184),(393,4169256924873861881881),(394,8043735295270669844679),(395,1094498968963555515),(398,9039999091788108751027),(399,113813010899089),(402,1089986572437373051),(429,120410483171473),(430,2029353534884803715089),(432,35738154827808),(435,409845160357371926),(437,55011880825167410387869727),(438,83566574952471),(439,1121524960881287215),(440,1425454),(446,106115086336030),(455,132505379897520),(457,869283249237753872),(459,132505044336782),(460,1044962122311278798),(463,1117024664621293736),(468,16712081537),(470,14228791441),(472,8892141388779454971934),(475,120960171901073),(477,864778000343892001),(478,3357663238224448061471),(482,69520835506141547400454226),(484,1117024658647949328),(486,16175030432),(487,211686226863013905),(489,824225809937866817),(490,594277112177051976973079470145),(495,1080969473349263407),(496,1117025214175772877),(498,12953551005),(499,113812742348942),(500,495439944778072078),(501,4929207431702367910972120286478471),(502,495439394686681102),(503,8855365002462174257199),(504,304567404733485990960005644319),(514,12281446446),(516,116562259992721),(517,65891770236650222117969942),(524,1085496717980590253),(525,450657327719861500639225053215),(527,1053944577050763280),(528,131953140301878),(532,1671321),(534,806210858115325990),(535,71335294236808805858263178),(538,132505849299097),(544,1360508812254935739502189928356846109486022690),(546,995409880751382726),(551,132505916629165),(553,1103480874954039442),(554,4390716941745265041422),(555,64877025181766),(556,64877025181718),(557,211686226594545681),(558,531472590289027094),(561,133605361361074),(565,72544035661015546520526862),(570,7489927596308710514775),(571,508942495779258400),(572,1035933475599663168),(573,7084252335878412132379),(577,100612898152512),(584,136355617005720),(588,1085495067438080145),(589,121510733349021),(591,8560329705972183711912),(594,1058472919313989746),(598,1035927978444275822),(599,14832697501),(600,133606770819285),(602,136902956515442),(603,131952066560058),(604,819711762399617038),(605,355810211233259542),(607,1089904099132366874),(608,124258908258418),(609,8043465026508482084886),(612,211686776753045521),(613,4464404830053214715921),(614,7600878292668978028559),(615,409860003831472150),(617,15705358563),(618,16242229475),(619,16242262243),(623,9150670557827942686920),(625,132506923434160),(626,15839232157),(629,515045623493308057539496787994),(633,9150512881256066441231),(639,111611974123661),(645,1117024659453255708),(646,65892286988692409758777366),(647,119859250684024),(649,9187573055373639614631),(650,9150670557827942711496),(651,74962256293718157952106630),(654,136905506914492),(655,1117024661466521658),(656,131952066560054),(661,72543149739865117754122262),(663,4169428079254035619857),(665,614087779435502952667635114014),(666,8855256894083166822423),(668,9187573052624592257192),(669,8634116679519987949772),(678,1117025764669874381),(679,100066162573335),(690,128651517878315),(691,576523981403512891),(692,4722875449008146145360),(693,128655344189563),(694,38689795687284129890050065),(705,37178933583177474428526617),(708,4501298320399858393117),(719,475423986523432632772171399199),(722,9187573055923462529205),(730,67078330392679),(733,136355684073591),(737,1035930181091385402),(740,923324245609709713),(742,355825057190502431),(745,517946396499173398),(746,136355549028406),(747,1121523864255914168),(748,7674777888649368551563),(749,8486213898727913283599),(751,569508638951760779115179466784),(766,136355684163789),(771,112162401140759),(773,131957100494959),(775,549505682912428097),(776,824220858578337824),(777,576527279737069624),(778,14942159955973048975366),(779,8043618171432110120982),(780,1121529913650503862),(781,508950193299922958),(782,13959930009),(783,990912328437547147),(784,11031603344631304355874),(786,80273610948675),(788,116009685147786),(789,711649014735487006),(790,16174973137),(791,1058466873409265803),(792,1035908187906162790),(793,1103514964378476704),(795,1085494517682217105),(796,576523981403381807),(797,1080944184179867760),(801,130307833077937),(802,16711819471),(812,41210936108198115941855641619839402015),(816,1053962171786944566),(821,67078129041473),(843,1116972981198831736),(844,1080981022584717456),(856,569510452340436139719323516975),(858,1121528814205984976),(859,133605428207773),(863,16644677784),(864,1053922586415644778),(866,927840490828922958),(867,517963990765592607),(870,3800470679781707800623),(871,391843406298734618),(872,414381198463688735),(873,133056813555917),(874,508942495175229478),(877,1053955574717079606),(881,121509995208846),(882,100067302621214),(883,132506722214088),(884,3210089288933306523673),(885,126454441369630),(892,1302657),(907,8634004073580612993071),(925,990912328639283339),(927,72544182757539843632652302),(936,1094487969752801310),(940,292764214429425678),(941,66499000698567076326113426),(945,4353823459647710224415),(947,1035942277397676171),(959,131956832059503),(960,14228791499),(961,113813011112078),(962,544997684231815238),(963,131956831797359),(964,4058499894839557218321),(965,4722659247634904252433),(966,391843957598208031),(968,4353724365611158724633),(969,1058459725644046478),(970,136905372819688),(971,8671010166567827783815),(972,1094503917638443206),(974,508963937799643153),(975,576525630872182843),(976,105564860842038),(977,391845605254864921),(978,1058466873409683663),(979,8966171583096624423118),(980,116562125701262),(981,10537345169),(982,8855148785696508166158),(983,1121528813870096557),(984,136905372786861),(985,8855301932278463569979),(986,3357699264821437128733),(987,9150296712868308394014),(988,128657491705979),(989,16644882551),(990,75263454510241022623727670),(991,409860003831472142),(992,4722659249284775665693),(993,136351656632407),(994,16644489335),(995,136354878374007),(997,579412159856348615777823473678),(998,113812742217870),(999,47833453879327),(1000,133606502006965),(1001,247715573772001294),(1002,1117025763193266329),(1005,132506923630800),(1006,120960977207450),(1007,136905506832562),(1008,132506923581642),(1009,16242270361),(1010,12952387614),(1011,80273610948694),(1013,6752269527285920596103),(1014,9150449851752139046976),(1015,864771402066083904),(1016,121510733422799),(1017,13892845721),(1018,8633913996085943459883),(1019,1810632),(1020,990912328437964954),(1021,569514683359254693258908262431),(1022,136904633532440),(1023,62266764043590907841478678),(1025,63227757641750),(1026,954878032853188672),(1027,864778000343957537),(1028,14765596832),(1030,120410752041120),(1031,463901001544753174),(1032,1117005969500332110),(1033,100066162303006),(1034,8043645194137707954209),(1035,14832853192),(1037,12953460790),(1038,136351925067834),(1039,136350046019614),(1040,12215066743),(1041,1116992773750186014),(1042,1080977170870689822),(1044,1117025761380720704),(1047,136905506963634),(1048,1094504467595583658),(1049,16175046865),(1051,132506990641312),(1052,8707921672962785812686),(1053,5829873772406635880476),(1054,1080983764786307162),(1055,8892371088853662244999),(1058,8855121781696299016225),(1059,66196437157192309309825038),(1062,355820106770726929),(1063,1080992564033478686),(1064,1035941174596984862),(1065,1053955573106466846),(1066,69521278119891482815455264),(1068,3357573164031870754841),(1069,1712316),(1070,132505916407953),(1071,1053955575388168256),(1072,132505111175335),(1073,9150670557827942449320),(1074,644062579161038879),(1075,16242229367),(1076,8486340030308973068315),(1077,16174882992),(1078,131957100232815),(1079,576525631207882811),(1080,4722911481653657034831),(1081,1040445877024571527),(1082,8892389117548708970705),(1083,279807698286494396312000520223),(1084,517946946456313882),(1086,355801964828901393),(1087,4353949547791886106646),(1088,1121528813870055600),(1089,1035941176207663182),(1090,9150639008432972570679),(1091,1035941727305842822),(1094,544983387358937113),(1096,8486430085806564491311),(1097,126457662529583),(1099,4464575984431777832985),(1100,69823804902845401987997718),(1101,544971293066715168),(1102,1116998270905163831),(1104,9150639005139001606187),(1105,126457729998987),(1106,990912328639144095),(1107,4353895502947090292758),(1108,113813212414094),(1111,1058466322848465038),(1112,14698561690),(1113,100059249369111),(1114,132506923581610),(1115,1121523314097250473),(1117,4722659249284775673885),(1118,134156593627341),(1119,72542633375163836296192038),(1120,16711393425),(1122,134156593750236),(1123,120958292951208),(1126,1121528813870285000),(1127,132505916399761),(1128,136355885498548),(1129,4665414777546452971141873311023151),(1131,4464643520833666670617),(1132,4353949547791953354774),(1133,9150666023438097121409),(1134,7084369463005371957271),(1135,15839494325),(1137,819685370898931738),(1138,8892389113699881304244),(1139,1094503917571096746),(1140,1035941176878686272),(1141,1085497268072218825),(1142,133605831123122),(1144,1117025764334076084),(1145,2040029),(1146,1058466323049865370),(1148,72541969292395322546577434),(1150,1080959577744744497),(1151,1080943079768596527),(1152,1117019164310954048),(1153,129207314825421),(1154,614090803521065507914061922360),(1155,1058466323184050376),(1157,136903157883037),(1158,9150422813657874776121),(1159,70727473587156436243439638),(1160,7600923336368410181665),(1161,1810641),(1162,15436529783),(1163,1053962172458033216),(1164,932341340871794833),(1165,134703865921693),(1166,16711803040),(1167,8634112174265387573287),(1168,1089991519904153746),(1169,1121528812259319953),(1170,1121528813870399694),(1171,7084401006900703273116),(1173,16711844044),(1174,127007486189734),(1175,4722659247085215539225),(1176,129207314784410),(1177,1094498968963555482),(1178,8043708259925788049435),(1179,553978492321464352),(1180,1058466322915647686),(1181,16376357052),(1182,6715263390866586460175),(1183,6715398548333900587023),(1184,6973675491067398676618),(1185,391830761847865369),(1186,124807925784691),(1188,16711811232),(1189,127007620407462),(1190,1099011915513651410),(1191,116562125734030),(1192,16376365229),(1193,8634067138824709456076),(1194,1099011914909565140),(1195,544971293066723360),(1196,9150449851754554531870),(1199,12617777309),(1200,1121528813870252208),(1202,7822360836893427728552),(1203,72845455022316501409726489),(1204,2040012),(1205,7600923336367873310753),(1207,265729972281516054),(1208,711654513233231905),(1209,62871780463815627778539664),(1210,7600878300365559554063),(1211,9150512907648506642489),(1212,129207784562893),(1213,355801964828868625),(1214,1035942277397692616),(1215,576527829895405623),(1216,98968060395688),(1217,1085494518957400233),(1220,1085496717980688557),(1221,98967590625448),(1222,13893116057),(1223,508950193568473105),(1224,129207784546474),(1226,1085496717980852429),(1227,9150449853955188408377),(1230,132505111232672),(1231,7600761162795520892959),(1232,1085497266461343889),(1233,1121523315976560841),(1234,129757137559709),(1235,1121523315976364201),(1236,1121529913046130869),(1237,9150666030035837517881),(1238,14631461010),(1239,8966176093294126809288),(1240,1116992771736944750),(1241,1040455772629491847),(1242,409875396927135769),(1243,576527280475324507),(1244,136905507045596),(1245,4501415413990170116127),(1246,55011733134119581199417375),(1247,127558852821198),(1248,1058472370229600461),(1250,1121529911972389045),(1251,1121529913046417620),(1252,5030513005692654323699894425223198),(1253,539804123892523426262806691871),(1254,133606502260949),(1255,5030631850959625915620378968064030),(1256,8707921672962785788108),(1257,16309387477),(1258,510077239536037506334190854176),(1259,14295892128),(1260,1058466323251216591),(1261,16376496328),(1262,851278747542053002),(1263,8855364983772758269967),(1265,704545),(1267,1117019165250486383),(1268,8043618172539943247899),(1269,6419876808651683659807),(1271,136905506963666),(1272,16711778457),(1273,1085494517279613073),(1274,1058470170803470504),(1275,8634058125577939419334),(1276,927841586246377526),(1277,1058470171474780360),(1279,515044717463179285298995609736),(1280,1099010266179010764),(1281,1117024662808698958),(1282,1080990367291924544),(1283,8855473096552094556231),(1284,1067458672252682287),(1285,13758603409),(1286,851283144514666529),(1287,1089973376619864118),(1289,477892611977197082115995582493),(1291,120409073909917),(1292,391848903789723673),(1293,391843406298734606),(1295,576525630872313915),(1296,596756922519140291203741106320),(1297,72544183117882244614504478),(1298,1117024663614005338),(1299,15839436988),(1300,12281847919),(1301,1121528813870252237),(1302,16174522521),(1303,4243142982560129671199),(1304,544983389170819097),(1305,16309305557),(1306,120410818969754),(1307,134155184070813),(1308,91819019985034),(1310,1581213),(1311,391830761847857166),(1312,1523798),(1313,1121501870935998497),(1314,133606435250389),(1315,1117024659587473438),(1316,576523981604872279),(1318,9187559541275551695048),(1320,120960977551507),(1321,1053968768386850874),(1323,4464621008333423632416),(1324,1121526064285843656),(1325,698105774689484831),(1326,132506923532469),(1327,1117025764334338260),(1330,8375371313497579864114),(1332,136355684122844),(1333,1085494518957547718),(1334,132506990485703),(1335,132506990485680),(1336,1094504467595583690),(1337,1044962120432017577),(1338,133605830860978),(1339,133605830877365),(1340,1058470172011749515),(1341,127008761258150),(1342,7600923335263932358715),(1343,1085494517749522601),(1344,139627533112123414),(1346,73450951463264434129682638),(1347,16175161545),(1349,133605830910133),(1350,1089992070801293514),(1351,1094507216374431913),(1352,133056679338189),(1354,129207381868717),(1356,1646745),(1360,73148646153823889913397452),(1362,1094495670428213395),(1363,136904768413877),(1364,129207784661197),(1365,129207381745837),(1366,136903963140277),(1367,129207314784443),(1368,78617229123610),(1371,14832853145),(1372,8633886968998272032847),(1373,132506923630804),(1374,130306826453197),(1375,986403230916870298),(1376,14698094737),(1377,136904768463029),(1378,1117024664419311718),(1379,1085496718316134569),(1380,4169256924873861890073),(1381,126457797533898),(1383,16376496337),(1384,1058462474557808840),(1385,8670987639222433071242),(1386,932356186828841099),(1387,1103511116020621519),(1388,8634058116775872938048),(1389,986399382491603098),(1390,8855148809891133005857),(1392,1058470171206344843),(1393,1040445877025063113),(1394,14765433011),(1395,132505111339181),(1398,63228026216470),(1399,1058460275534078091),(1400,1121529913046376658),(1403,16175161548),(1404,3357699267022003896351),(1408,132506923376816),(1409,1040445326933483655),(1410,1040455772629557383),(1413,1117024664487215302),(1414,1116958682647896093),(1415,129207784669357),(1416,1099010266179010769),(1417,1121530463137489065),(1418,1121528814138679501),(1419,409845160357371918),(1420,8523382166934332252302),(1422,13892837529),(1423,133055605498061),(1424,508942495779250208),(1425,16175161565),(1426,74962034874232586770841752),(1427,132505782575305),(1428,120410617741466),(1429,2176927487474480160785),(1430,1085481323207401670),(1431,1094503917570711699),(1432,864758206785503319),(1433,36876296263881447094837295),(1434,9150670557827942441133),(1435,9003002005453882687644),(1436,247715573772009497),(1437,85214298890254),(1438,8966135548799832473746),(1439,74962330125735402503880878),(1441,8523413684433464967302),(1442,132506655105200),(1443,7489927593560938135594),(1444,355820106770759697),(1445,1053962173397557326),(1446,127007083511974),(1447,8855473083357954695207),(1448,1117025764670005467),(1449,986402131404865678),(1450,1058470171944542378),(1451,129207314800844),(1452,8855274904080005603375),(1454,8855419042361449373723),(1455,120410550648986),(1457,136905507012792),(1458,127008760782983),(1459,4169459592354651783182),(1460,120410080534685),(1462,100065759912075),(1463,131955220668463),(1464,1094495119666118810),(1465,1121528813870399654),(1466,1085496717511106767),(1467,2914833287466285522969),(1468,113810192179353),(1469,1058472916629209118),(1470,927828394320977935),(1471,4722875446807444717585),(1473,47834259185695),(1474,7600896314770914394139),(1475,8855274911783164182555),(1476,9150404794861318774800),(1478,7600923336362504347663),(1480,837768498281513018),(1481,810742502202261534),(1482,864790096045736000),(1487,121510666330258),(1488,1117025214175502509),(1489,129207784399021),(1490,129207784300717),(1491,9150670557278186635437),(1492,132506722140336),(1493,614073270923579871696223854624),(1495,136905507045564),(1501,1085494518957547689),(1505,1121528814205984944),(1509,132506923442364),(1510,2040049),(1511,134156593750204),(1516,72542264296171569928200218),(1517,990912328639144093),(1518,1090003616210059433),(1519,1094503917571121354),(1520,1058432781837066270),(1521,1121523315976298665),(1522,1058432781971808286),(1523,72543149586752627638919200),(1525,1810585),(1526,120407261946010),(1528,58034195135515950376542222),(1529,129206643695786),(1530,8855419025868774957083),(1531,576525630670594095),(1532,134703866249397),(1533,3209999211442194341917),(1534,1117025214175510701),(1535,576527830231138359),(1536,72846488431799445993488416),(1538,1085495067773624465),(1539,1058466322848276625),(1541,1058466322848104590),(1542,869283249371987984),(1544,8707921672960638042284),(1545,986402128183541899),(1546,553969145600098318),(1547,4501523517975896342554),(1548,1116991675178483832),(1553,1117025764669620397),(1554,124806650757288),(1555,98967590600871),(1556,1121528813803233487),(1557,126457730384033),(1558,990912328102273181),(1560,1121483178768482438),(1561,4722875446807444709393),(1563,8486430102296889712670),(1564,8671005662968268054728),(1565,1040418382992457758),(1566,1121521114201645228),(1567,1053962169773678616),(1568,132506923368636),(1569,711631420401696798),(1570,1053941280395296874),(1571,3357573159633824243729),(1572,8486430115490425069607),(1573,100065758928919),(1575,133055739543675),(1577,481918149437243418),(1578,128658296397871),(1582,75264524642109965081100456),(1584,1035926881885814886),(1585,3357519108191891464209),(1587,9150620988537844391975),(1589,4058639521273291726862),(1590,3800421135787424604191),(1591,391843957598109727),(1592,265742616665235481),(1595,355810761995763743),(1596,292759816382890001),(1597,539804123892523433959388209184),(1600,128656685785135),(1603,8486213926217247629345),(1604,136355885154456),(1606,414381198463688730),(1607,136901411725335),(1608,981884780364947479),(1609,579421831705627409275840487456),(1615,1121531013564604623),(1616,1094495670428459155),(1617,1040445877024596103),(1618,1058466873409659027),(1620,1058466322915647623),(1622,1085496717511090311),(1623,1121530463808970936),(1625,1094506666081501295),(1626,1253521),(1628,132506990280849),(1629,3947895998188370518033),(1630,1085494517749383337),(1632,508942496047685664),(1633,136355683680375),(1635,1094498968896159890),(1636,120409476538522),(1638,126458535731405),(1640,13892821145),(1643,74960116241692341310070841),(1644,1117019162029252638),(1646,136349106495504),(1647,1080962878159519856),(1648,544971292731113504),(1650,864793391291850816),(1651,98967926169768),(1653,126456051982451),(1658,133057081778349),(1659,1053955574985613390),(1660,124807523311784),(1661,1117012566570098778),(1664,1117021362931589240),(1665,1053944577990287390),(1666,1099010266178789557),(1667,1117021365079072888),(1668,1094494568299462824),(1670,1053944579600900150),(1671,8855491099955487432747),(1672,7600896314764337471503),(1673,1089973375009251358),(1674,1058445978594369566),(1676,981886983952359454),(1677,1116994974384054330),(1678,136353267245134),(1679,409844610467241998),(1681,981886983549706264),(1682,1117024661198004336),(1684,981886985562972214),(1685,981883686357368922),(1686,9150269673130078494743),(1687,1085496718316282025),(1689,3210089279036695240729),(1691,1116991675178483831),(1693,136354072551514),(1694,136349911801884),(1695,136355548946544),(1696,3209945155602215018513),(1697,71032730817082911062605962),(1699,1117021364273741935),(1701,1080992565912625264),(1702,8892389113697733558444),(1704,1117019163908300858),(1705,65893320006336896987029526),(1706,1117024656970113136),(1708,1058470170803527819),(1709,981897980947685454),(1710,13826056343),(1711,576527830432489551),(1712,8670987639219748421766),(1713,131956831346800),(1714,126454307151900),(1717,837753101829955608),(1720,981886983012835344),(1721,1117007070220255384),(1723,8043492068451037167649),(1724,1080990366889271354),(1725,8855148809891132743705),(1729,4169428079254035374094),(1731,8523413688831377244328),(1732,8486484144393913065499),(1733,14698545312),(1735,3210089270790290874385),(1736,1053968769125048378),(1737,1053968771272532058),(1738,8633724803119682150415),(1739,8855148809893817745441),(1742,128658297176175),(1744,1035947773545898086),(1746,1035930177131929702),(1747,1080966173405634672),(1749,1116994970424639603),(1751,981871590654828571),(1752,1117024664419237999),(1753,4464621008332886638617),(1756,131953677172766),(1758,981890284366291008),(1759,120410617389210),(1760,1080983769819603056),(1761,5030616993865470451630607920750618),(1762,1053968769527701568),(1763,9150670554528199868616),(1764,1053925883138334744),(1765,74962330125735402235445422),(1766,614091105900292572028834799814),(1768,8892389113697934983342),(1769,1035941176476033082),(1770,1035941176878358592),(1775,1053968767246000158),(1778,265729972281516046),(1782,6715326495142204596306),(1785,16376488141),(1786,599234011486632664189098901639),(1787,531472589483597849),(1790,116006396289046),(1792,6715326495136432775182),(1794,4353895519991332724758),(1802,1581102),(1803,211686776753012753),(1806,1302574),(1807,1531950),(1811,139625333820366862),(1815,16712081639),(1818,1499182),(1820,78617229123606),(1823,100610615795727),(1825,86871620378763),(1827,576527830432489519),(1828,576527830432210991),(1830,355810211166109718),(1831,13959954589),(1832,12953321629),(1844,517963990765592601),(1845,1121528813870244013),(1846,132506923270320),(1848,1117025214511292585),(1850,132501755330590),(1851,783669768019501082),(1858,475423984568077760959764234271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ec3248b590f11 0xa7c19780a30aca 0x9ca006c00d005e 0xba006c00d06de) (w 0x142a006c00d002e 0x257c00dc033038e 0x291c153851f0962 0x34051802f0692)) (q (w 0x5dc0e7850a8137 0x147c017809b038f 0x340518067054e 0xcec1b4801a8137) (w 0xbc1a48a470136 0x19c153851f0962 0x341200dc00d0146 0x32d4178409b8b52))) (q (q (w 0xce41a2825906e6 0x73c1e783c8839f 0x88c017809b11b6 0x28c00682a70a3e) (w 0x91c1a48a46848f 0x91e017800d0146 0xce4123895f0a15 0x28c04d800d11b6)) (q (w 0xa9c28f81c7005e 0xbc0518067001a 0x26c0cc801a8137 0x15942fb86588037) (w 0x175400d851f04f2 0xc3204dc0a3001a 0x26c523816d0446 0x9e42b285f70a16)))) (q (q (q (w 0x6c01783430a3e 0x26e051800d0baa 0x2344321829b06e5 0xbc19d85f10be6) (w 0x236a051c4ab098a 0x71e0178339066e 0x6c2c080a30135 0x5dc04d400d801a)) (q (w 0xd72006c02f001a 0xb2c157401b82ae 0x204dc5f90346 0xbc1a280ed0f46) (w 0x1bc400d86488147 0x394400b83450146 0x7a051c02f0686 0x2e4c26a85d103aa))) (q (q (w 0x14c44dc85ed0a6e 0x151419c833706ca 0x20241c2885b0f02 0x247434c8293097a) (w 0x3400b83491292 0x9f432e401f805e 0x394400f80a30c7a 0xbc16e802f002e)) (q (w 0x197c2a78e16803f 0x5f40a783450c7a 0x28e00f802f02da 0x14642fc85f70881) (w 0x13642c340ed801a 0x9e42fc85f709b6 0x60c04d80ec8347 0x68c13c84dd0b8e))))) (q (q (q (q (w 0xd14006861900ce 0xcb4195830d005e 0x186403382790bee 0x21e40178345001a) (w 0xd14006861900ce 0x2a44495409b805e 0x26c07c80f50d4e 0x28c0bb817d1076)) (q (w 0x153c22f800d0c32 0xbc1a2801f02da 0x26c22d869c8137 0x7c0b6854f0146) (w 0x303204dc02f068a 0x26c324863f18e2 0x28c0b6817702fa 0xbc1a1801f005e))) (q (q (w 0x17ec5ac88d28137 0x1432051c02f068a 0xeac000854f182e 0x6cc5708daf15a6) (w 0x5dc1a285f70c8a 0xc2426a80670146 0x341b482a7041e 0x53c0be816d0752)) (q (w 0x28e04d802f003e 0x17e4000842b0789 0x1d02076c02f068a 0xc2403380ed08d6) (w 0x2df41d4809b06d2 0x7c0b6817d0146 0x2aa449540a3805e 0x117c18484d50146)))) (q (q (q (w 0xbc006809b06d2 0x3794378409b803e 0x19fc34d893f054e 0x53c10783450136) (w 0xbc0b6817702fa 0xbcc59c401f803e 0x53c0bb8e6d0baa 0x26e006802f06e6)) (q (w 0x3240818a810a15 0x17c42ea8a250956 0x26c14d8bcf1276 0xbc19b800d05ea) (w 0xd0c736851e8137 0xbc19b800d0136 0x1be47368a468137 0x3b630686728147))) (q (q (w 0x28c04d86771cda 0xbc19b801f001a 0x135431688ea8137 0x29743e88a270fee) (w 0xd0c3398d4d0a7e 0x7c10786770c1a 0xbc19b800d033a 0x345918a5c8307)) (q (w 0x2b2c3668a028347 0x2b144aa84c70a52 0x19c2d487d10236 0x259400080cd15da) (w 0x129c24a84a3144a 0xcdc006819d068a 0x68c00f85d50306 0x336017809b041e)))))) (q (q (q (q (q (w 0x60e4048c890be1 0x5f419b801f019a 0x26c10781a304d6 0x2a14033409b805e) (w 0xf244b88c46819b 0x5f40e741a3948e 0xd0c1a4851f0346 0x17cc24a8a250956)) (q (w 0x3404d88db0a8e 0x68e00f802f038e 0xbc61283431a99 0x39b20e3c00d041e) (w 0x68c0e3825b0672 0x26e04d800d005e 0x3400f801b0145 0x28e07686768037))) (q (q (w 0x3944019885b13ad 0x66400d83c902fa 0x26c69785d50146 0x6e00f802f001a) (w 0xf94523897106b9 0x17541e480a30692 0x34bc00f801b04be 0x6e017800d0136)) (q (w 0x5741a4835d148d 0x142c2ea80a30792 0x34bc00f801b0676 0x3b6017800d0136) (w 0xcc1118a45097d 0xcec28580ed02fa 0x147c2ea801b0646 0x7c01782a71a5e)))) (q (q (q (w 0x6e04d8199001a 0x291c1a18c710a3d 0xce2ea802f0692 0xbc0198a3d0a15) (w 0xcbc59f4033803e 0x9847388e6d151e 0x3b401980a281db 0xbc00f809b0036)) (q (w 0x12e200dc00d041e 0xb8c1e48063068a 0x32d4017898d1406 0x2f7a00fcac50036) (w 0x1a641c287e30f02 0x7c5f584c51012 0x6c0bd8cb5131a 0x20da00fc00d005e))) (q (q (w 0x5ec29f8a990fee 0x3400f802f0036 0x19a006c01b08d2 0x1e8c331401b8fbe) (w 0xbc0068e14803f 0x742017c9b1001b 0x26e3e38033801a 0x1416d828700d9)) (q (w 0x129c29d40a38012 0x68e12b899c81db 0x39220e3c99f0e39 0xa741b841cf801a) (w 0x88e00684ac83a3 0x91e329815b0e49 0x1bc212cc00d12fd 0xf54394425f8f7e))))) (q (q (q (q (w 0x154028842484c3 0x19040ac863c80a3 0x58c0ad865e80ab 0x346af405580aa) (w 0x9ce2b18e3484d7 0x19a13ec00d17fd 0x3443742939062 0xa7600688908537)) (q (w 0xa3a0a5c00d0295 0x9fc033428f8b02 0xa7e2d4806684ff 0x19a153c59500cd) (w 0x165c03342cb8b26 0xbc62cc806685c7 0x16c2179c4d100cd 0xa1c03343098b02))) (q (q (w 0xcae2c084d6850f 0x19a196c58f00cd 0x341b143378b1a 0xd8e2d0806686bb) (w 0x172a1b2c5a700cd 0x10c4033436f801a 0xe562c0843a871b 0x19a1d4c5810879)) (q (w 0x164403343c5886e 0xa0e14180668793 0x19a1e7c5a300cd 0x341af4285850a) (w 0xf562c0882886bf 0x23421eec58109a9 0x24cc03343e58b02 0x10064dc806687ef)))) (q (q (q (w 0x15a220bc9c500cd 0x274c033441d801a 0x10de25880668863 0x19a21dc58114bd) (w 0x23b4033443d8f32 0x11ae4e680668883 0x19a256c00d136d 0x160455044b194e2)) (q (w 0x12e62c08a8c8967 0x2a4225ec95500cd 0x160453444bf8b02 0x8fe006823e89a3) (w 0x19a26aca3300cd 0x2a940334317862e 0x13665b8806689af 0x21c226dc00d0f3d))) (q (q (w 0x345bf44f7801a 0x143641780668a17 0x287a288c00d1491 0x26bc033451f801a) (w 0x14962c08c228a47 0x19a298cbaf00cd 0x1604478453b94ea 0x15965b180668a8f)) (q (w 0x19a2b4cb3d00cd 0x16040ec456f9516 0x15c60068bf683b3 0x19a2b3c00d0acd) (w 0xb34033451d8a3a 0x15de53b8066859b 0x19a2bec9a900cd 0x1864033458d998e))))))) (q (q (q (q (q (q (w 0x16462c08b1e8b1f 0x19a2c9c8e700cd 0x3431c45959942 0x16663a880668b2f) (w 0x19a2cdc00d0f15 0x160415145a19966 0x168e2c088668547 0x184a2d3c00d1209)) (q (w 0x16042dd45a9801a 0x16ee0068c328b63 0x33d22e5c94d00cd 0x144c03345cf8b02) (w 0x9ee13d80668a27 0x1b4a2eac5811b95 0x16042a645e58b02 0x179e2c08d128a9b))) (q (q (w 0x330a2f4c5811be9 0x1e9c03345eb8b02 0x17e62c085fc8bef 0x24ba2fdcd0900cd) (w 0x271c03345fd801a 0x18264f780668c07 0x313a306c00d0f81 0x3445d46138b02)) (q (w 0x189e0068baa8c33 0x2f7218ec31d00cd 0x3412446398b02 0x169403342498b02) (w 0x7a600681e88b4b 0x33a319c5810c65 0x160403640cf8b02 0x190e2c087e280db)))) (q (q (q (w 0x19a231c46300cd 0x1604490464f95e2 0x7f62c081fc8cb3 0x1f52105c20b00cd) (w 0x2a3c033465d8b02 0x19ee35b80668ceb 0x15b233ec581141d 0x34177456d801a)) (q (w 0x6ae2c081aa85df 0x8ce00685810465 0x19a174c2e900cd 0xb0c03345398a72) (w 0x1a1e59780668587 0x19a08dc11b00cd 0x340dc4025804a 0x1a460068e468373))) (q (q (w 0x2f20f2c00d03c9 0x160404f40bd8b02 0x7860f08066813f 0x19a192c5810649) (w 0x16040eb43eb87d6 0x16045a8400d801a 0x19e3e8806683af 0x143a2c0cb890c95)) (q (w 0x1c5235bcd290592 0x2dbc01946bb8f66 0x1b2e6ce80328d93 0xca366c77f0065) (w 0x182c01946d380da 0x1b7667580328daf 0x1b8630585011b39 0x1bb6385855b0e25))))) (q (q (q (q (w 0x2fe2377c5eb0065 0x1be62f985f10a92 0xdc2381cc810065 0x9c4019470d8aba) (w 0x1c8e41e875e8e3f 0x29e05381230259 0x48e37f85510e01 0xca395c2910065)) (q (w 0x21b4019474b844a 0x1d4611286ee8e9f 0x1d2e00085bd0e95 0x1d4e34d83490de5) (w 0x323aaccb50c8d 0x1db600085bd044a 0x19f404f834f0a9d 0x4e434d409f8e96))) (q (q (w 0x109c24488a501e6 0xd0c379815f08b2 0x125400085bd0cfa 0x179421480330cc6) (w 0x16f433f822509a2 0x27c3b684950002 0x25a425f86d2813f 0x16f4112876d013e)) (q (w 0x5a40d8409f8002 0x206c1b9476d82da 0x33c2f289a486e7 0x12ac4b4874b0356) (w 0x2dc19045e5813e 0x2f6c2968a35072a 0x134419a8111185a 0x12ac0d580cf00da)))) (q (q (q (w 0xe5604f85e50ea2 0x41e0b2810717d9 0xd0c2f2cd290065 0x191c00b82250f8a) (w 0x19fc0af815d0de6 0x57633184950956 0x1d523a5c1610ea9 0x1d2c379837d02a6)) (q (w 0x16d437e415d82ba 0x574255867e8e97 0x1bf427e841c82bb 0x10c421b853d0b96) (w 0xffc04f844d0886 0x13140b587010e0a 0x1bcc34d88cf002e 0x53c33f815f02a2))) (q (q (w 0x5e65a866302ba 0x1c0469485cb0e95 0x41c3828443086e 0x233c1a7891b072a) (w 0x53c50588c102d6 0x1bca04fc01702ba 0x27c34d81591ca2 0x53c65a8663002e)) (q (w 0x10a40778130802f 0x55c19d866306e6 0x191c0a7869b01b6 0x36e1a4809f802e) (w 0x8944108b690bc9 0x1314230834f0f02 0x36c37981630cc6 0x191c0ae814f013e)))))) (q (q (q (q (q (w 0x5843a9409f802e 0x191c04f867f02a6 0x17242144017802e 0x14e0298428813f) (w 0xcec37981b106bd 0x5c1d682c30646 0x393c1ca88c10f56 0x11c422c40db82ea)) (q (w 0xcc1a186f31432 0x1a6c2a784db0de2 0x1792077c0010cc6 0x11bc0778131869e) (w 0x5dc19d818281df 0x109c146869a82bb 0x15ac1df87a516d2 0x1c140ae86f30c1e))) (q (q (w 0x1bec24b80010cc6 0x28c434d415d81de 0x2f6c2138a1702ca 0x3bc37d849702ba) (w 0x3be33187050002 0x387a0aec59b0db1 0x1f14077416198f2 0xd3437840ef844a)) (q (w 0xd5434d84cd0f7e 0x97c34d4163802e 0x60e00b83490686 0x400b8a3f0d35) (w 0xcee37286d884bf 0x572031c06300c2 0x60c0b186f30362 0x1bdc03180170df6)))) (q (q (q (w 0x18e06d864701de 0x41c0aec25f0cc5 0x41c098406380c6 0x1f1403180610d36) (w 0x1bdc06d8647044a 0x894098406381de 0x4c60318821020e 0x25a448983d70801)) (q (w 0xe540b281310376 0x58e1918e6c8263 0x1bea0c1c54f12f5 0x4e407981030ff2) (w 0x5c23489690a9e 0x119425781310d36 0x191448541bb8de2 0x5c234818284bf))) (q (q (w 0x4c434d80db0c8e 0x3ba0c1c1bb0dee 0x6ee0c180ef99a2 0x9ac19b8aa91a19) (w 0x1bec38085ed108e 0xffc3df8a2d07ae 0x131411280630852 0x1bdc37880171012)) (q (w 0x36c26683950956 0x1f0c098869b0376 0x5cc0ae41838306 0x6ec06d84cd0306) (w 0x40aec1310d36 0x18741eb85f28307 0x60c21481bb866a 0x18e03183738956))))) (q (q (q (q (w 0x117c2a7897b0f79 0x4c434d801700c6 0x18e1b980db0c8e 0x5c1a6893f1c01) (w 0x36c0c181310d36 0x30b2031c06302e6 0xc3c14440db8772 0x2b9a098cae50be2)) (q (w 0x12541b9c5f30c5a 0xca20ec54b08d6 0x17442bc444d824a 0x1336079887888c3) (w 0x17cc4a8820308c1 0xf3229ec54b092a 0x133459445c9829e 0x205c4a8843b088e))) (q (q (w 0x80c2a58a6f0646 0x10ee20e853d0a4a 0x1c1c4cb85c912ad 0x173c150843b0e32) (w 0x14f429283330646 0x286c000441d883a 0x133662a80328877 0x14f63968b0d0d25)) (q (w 0xe942bf82030a49 0x244c22584a7070a 0x6741f289510a96 0x674199854687cb) (w 0x152c12d830a833b 0xc2e253838484b7 0x30c48b815f187d 0x2a645938d9d0066)))) (q (q (q (w 0x18b41858a8700b6 0x17bc1b2825b0956 0x1074138854b0be6 0x18b42bd430b87ca) (w 0xc2c101854b0862 0x1584019430b87ca 0x2a4419894887cb 0x3172185c30b029e)) (q (w 0x112e0cc8bc3049e 0x174a2a3ca6d14d5 0xcfc272457f8592 0xce412d44e58a96) (w 0x1c9c30c871284b7 0x1c3401943398d1a 0x1796067871e8b9f 0x315470f4645883a))) (q (q (w 0x294a36cc7111746 0x1b642b083710832 0x15ea20cc3dd0c8a 0x93c59a8461159e) (w 0x11862a5856106e2 0x362434582f90e49 0x107412d84e508c2 0x106620e85e50832)) (q (w 0xcaa230c47b0e41 0x112c35a87af1796 0xd7c383444b8a96 0x80c5a2447b932e) (w 0xa8420c844b0a4a 0x25dc1b7874c8db3 0xd546d788788dcb 0x11ec322856306e2)))))))) (q (q (q (q (q (q (q (w 0x96c0ce85250646 0x1064225854b0616 0x1916150841d09ca 0x11841aa862706e1) (w 0x1b944d088791b5e 0x1b644a8859d0c8a 0x80c2bc84fb08f6 0x112c292819d0646)) (q (w 0x9c42a582a10832 0x96c272830b083a 0x80e164836e833b 0x82a20cc7b90065) (w 0x514019444b91e6 0x16c3fb446184e2 0x36f435b8c0080b7 0xa8402d84610a1e))) (q (q (w 0xbd412d830b083a 0x152c218862d0a96 0x152c2188373033a 0x113c23d405b833a) (w 0x300438343738896 0x11ee2a58719132e 0x2b64024c04906dd 0x17bc2ce889b0e4a)) (q (w 0x10740a2847b0666 0x16c1b987f711d6 0x10c431682710616 0xa840ce844b0a96) (w 0x119c44e433384b6 0xdcc3fb833306df 0x96c0ce844b00b6 0xd7a199c2a10616)))) (q (q (q (w 0x1fdc199872d06de 0x67402d83730896 0x16e150830b04b6 0x18b43fb88eb08c1) (w 0xc8c2f985ef08a2 0x245a199c54b00b6 0x9c439687250092 0x1fdc475859d083a)) (q (w 0x17cc2f784510c5a 0x152c02d83230a62 0x126199825b033a 0xdce5d3823906b9) (w 0x247c683842d05b5 0x1074199804906e6 0x23ac5d083710616 0x17bc228862d0fee))) (q (q (w 0x16c19185310be6 0x1fdc1b7819d0a96 0x17cc0ce853104b6 0x1262a5805b0646) (w 0x15ea02dc14f0419 0x36744b48549080e 0x96e1918360833b 0x2a9c2b981450bea)) (q (w 0x367402d82c70dfa 0x94c63085ad0472 0xb74392819d049e 0xd743b4870d0522) (w 0x67411c8d9d00b6 0x1ff414882dd0e4a 0x93e5048032833b 0x2d32185cd190065))))) (q (q (q (q (w 0x155c13e43338736 0x1a24080868086df 0xdcc0a884c286e7 0x278c1a2801706da) (w 0x123c09988070686 0x1f921b9c4ab092a 0xd4c00b441d8aae 0xd4c46e826c885b)) (q (w 0x12ac24a880713c6 0x2dbc55d8c8084db 0x2db4020814c8897 0x922020c9ff012e) (w 0xdc4020807b0896 0x35cc1d282a106aa 0x25a429e83a70b8e 0x278c0328807029e))) (q (q (w 0x19440383ad085a 0x129c067826d0fee 0x10625584a3092a 0x284c4f140658692) (w 0x125403286a70cf2 0x1042558373091e 0x25e036827c80cb 0x192136c6c906e1)) (q (w 0x1a441b8437397d6 0xe9e4b7867e874b 0x5c0318ac10835 0x11ac2a383848837) (w 0x112e17980a50a7e 0x4cc2a7841b0de1 0x1b45ab80ce8837 0x11862aa870088a3)))) (q (q (q (w 0xb8416c8c3d1b0d 0x11ee2a8803285b3 0x182c1298ab90d89 0x130e2a980328947) (w 0x2f6a272c5b30065 0x1bac0194525892e 0x14f66ef80328a63 0x1a9421380c708b1)) (q (w 0x207c22c45738dd6 0x109c06380e3006e 0xca2f7c0b10d4a 0x12fc61d46278026) (w 0x1c344d684290d5a 0x15cc05883510c4e 0x30c440f45738bde 0x2c42f780dd0ae6))) (q (q (w 0xd4426683708ae7 0xdc01087bb115e 0x17be00980b101c6 0x1704322c01307c9) (w 0xab41a883710c62 0xab605885ef01ba 0xcc62a88c50f0d 0xdc1a887bb06e2)) (q (w 0x111c5cf801301c6 0x38e15680b10872 0x3740c780af0b19 0x2c415683a901c6) (w 0xe0c2528116815f 0xe1206ec4390752 0x22a4195894b071a 0x8427c88af00fe)))))) (q (q (q (q (q (w 0x63c01080dd01c7 0x18a405880af09f2 0x37624b8240815f 0x4a208bc14f008e) (w 0x26b2021c043009a 0x5bc6a9404d822e 0xd441b886170086 0x15cc721804d018e)) (q (w 0xd2c21c8449173e 0x354a021c0b1015e 0x45e12a837115aa 0x45a0b7ce3907f9) (w 0x134063834b0086 0x2c42b980af1c86 0x134063816e8087 0xf0405885731c86))) (q (q (w 0x2d4a021c0af0086 0x13623f83c11c72 0x1360268497008d 0x3cc08780390271) (w 0xf041a2804d0916 0xdc43868d94809b 0x15cc063804c815f 0x45e6e1881c809b)) (q (w 0x136058804d1359 0x30c20b7cd3708b9 0x5bc05880430052 0x64c3f38195032e) (w 0x10c1c38029009a 0x10e0588427018e 0x22bc148841100fd 0xe32026c0210052)))) (q (q (q (w 0x22bc03f80df0da6 0x1343e280210052 0x38c02180b101d6 0x2c40758029004e) (w 0x10c07284690086 0x9e48786ac8043 0xa63b085530eb9 0x8605880211359)) (q (w 0x1952021c34d10d9 0x1a44357404d85de 0x38e22180de80ff 0x119c26288171359) (w 0x2c605880e702d2 0x84058808701c1 0x86010835301c6 0x21e16d8ae50511))) (q (q (w 0x3852058c5bf0d91 0x6ac01940e196de 0x1b405280ce81c7 0x1c342b08c4281cb) (w 0x1c3459940e786e2 0x59c1bd837706e2 0xd72075c7090a32 0x8e40b14167842a)) (q (w 0x58e164835d1136 0x13ec25782510405 0x5be29f85791602 0x64e1bc837703bd) (w 0x1cbc1bb83750b99 0xde41ba8456832b 0x1a842f18192832f 0xdd43c241938e12))))) (q (q (q (q (w 0x6bc25241df86f6 0x1cc42e281968407 0xa2617981b284a3 0xab612883510de9) (w 0x6d453d83650709 0x172c481873b0c4a 0x94437a82f304f6 0xe141dc8ad286f3)) (q (w 0x18940da8a7b0696 0x94437a82f304f6 0xbcc1bc838d14f2 0xca41b04379892a) (w 0x1bd41a580ea86f7 0xde439b80eb84a2 0xde612886f506a2 0x4120efc1df0e69))) (q (q (w 0x1c6c1a58383824a 0x77c39e86df068a 0x94437a8379055a 0x77c2e0873083bf) (w 0x30e20efc3790e6a 0xab436f81950822 0x77c39c83530d42 0x2a1c1bc82510dea)) (q (w 0x3aa0cac1df0e72 0x3ae0ca8737055a 0xb3445a8ce709c5 0x64a0cac2f31306) (w 0x3ac399834b06a6 0x1a82075c2510dea 0xdd41f6419386a6 0x92407541df86ee)))) (q (q (q (w 0x77c038819281d7 0x3aa0c9c2510dea 0x1bd40c9872f0026 0x3ae36f873104a2) (w 0x3ac30281970e61 0x3ae12886f506a2 0x6ec2628a2d0849 0x12ac4048cb50fe6)) (q (w 0x37c1e7839e8327 0x26442a183c710e6 0xc6c4c089f50526 0xb2c2608569052e) (w 0x14001843d0392 0x12940da82f316ca 0x10e417984d4832f 0x46a0cbc005032e))) (q (q (w 0x129411881b59322 0x65e0cb82f31686 0x4b4097817308a5 0x4be17981b4825b) (w 0xa9a0dac2f31615 0x6ee17982b70ba2 0x6ec0da88750329 0x65c21e84a505e6)) (q (w 0x6d62a2811a832f 0xc520ddc0df1071 0x6d421889d106fe 0x2b420e4c2f3032e) (w 0x255c4e541df8716 0x2dec1b6813d09e6 0x60c30e81750362 0x53c1a0835106aa))))))) (q (q (q (q (q (q (w 0xc8c188836913ba 0x2c3c46f84c50982 0x3340e485f30802 0x12c402781bb03be) (w 0x65c17981b50862 0x136c390404f825e 0x4be688813a819b 0xdc400985dd03b9)) (q (w 0xd4473b418386a2 0x6d60ac8b76832f 0x4862458a510241 0x17ca0ddc5db1891) (w 0x33c37741c98902 0x192c0ab869e83bb 0x11320efc0550cce 0x1f3c00042318efe))) (q (q (w 0x57c30c4251870e 0xa4e3e3827682bf 0x1c020f2c20f03c9 0xcc0b3813d1166) (w 0x1aba0b3c3591356 0xa5e3398159069e 0x3ac09e806b0271 0xab6285864880d7)) (q (w 0x1de472807714b9 0x1b416d82831a95 0xcbc18287288507 0xd343c342cb8646) (w 0x1abc6bd8b38859b 0xc6e3678756862b 0x1abc1a385890e51 0x369c085868f022a)))) (q (q (q (w 0x1c0408e871504f2 0x1abc079831a865f 0x4543948add06d3 0x343c62943758216) (w 0x1c5407986870ee2 0xdc4085811d0d76 0xde62de875686ef 0xcc6f2821506c1)) (q (w 0x1abc079818306f2 0x47435d868f0e2a 0x42c08a872915ba 0xdc41bb83750e02) (w 0x12541d5812086c3 0x1d2450389df18d6 0x358c01980130eae 0x454357811d0012))) (q (q (w 0xd441b887870216 0xdde6d3803286eb 0xdd4380811506d1 0x54c560865686d3) (w 0xdd634786af1b2e 0xda608a810b06d2 0xd441cfcbd90ead 0x1abc079868710da)) (q (w 0xcba1d4c369022a 0xd141cf43c786a2 0x1abc07983c706c2 0xe7e1d48369022a) (w 0xca1d4c5bf06ed 0x4540858375073e 0x2cc1b4868705b6 0xf3e2e28756878f))))) (q (q (q (q (w 0xea41a28701078e 0xe7c08e83450e02 0x47608a810b06ea 0x1a1c16d83cf0065) (w 0xd841a8832f0e02 0xe7c1b480b3023a 0x2ce08a810b06ea 0xa1417183631a7d)) (q (w 0xf3c3808379078a 0xf14142801a8217 0x4765b78e1c822b 0xcbe347837512dd) (w 0xf141b0c0b31161 0x6d44f8867286d3 0x42c1a8826c836b 0x2dc1b0426d9b4e))) (q (q (w 0xcbe19786ae86c3 0x286a1bcc52506e9 0x14aa1cfc6af13be 0x1c0406a8371194a) (w 0xd3c1a586af092a 0xea6051834d0eae 0xd3c1ba84a1146d 0x158c70f43a98752)) (q (w 0x245328d42878b 0x109c1b48da70216 0x42c2b88770878f 0x23d21f6c3710e2a) (w 0x9e405983ed078e 0x24a1e3c3690e2a 0x1abc3ab8a1b040a 0x389c33943ed86aa)))) (q (q (q (w 0x1abc06a865707da 0xa421f6c75706aa 0x10e603e8c0b1632 0xfb424b83751435) (w 0xd54357875707db 0x10e605984330872 0x13d221ec47d16a5 0xfec15883a30342)) (q (w 0x122c1d983850716 0x302c1958291087a 0xda4085843900ba 0xd5435780d50866) (w 0x42c01987570166 0x2cc60580b705b6 0xd3438a41a18842 0xd4438083a384f2))) (q (q (w 0x10e61b4805d0342 0x10840d083a306d1 0xd441f687008343 0x1abc21c81a100fa) (w 0x1d3a0d0c75706aa 0x23460583a385b6 0x42c0598009000a 0xfb61a781a1016e)) (q (w 0x2dc1d188651815 0xdd404f82968747 0x1ca41a786af0746 0x2ac08580b30686) (w 0xd2c38081a10eae 0xf1c380409f87da 0xa5e04f81a106a6 0xe8e04f81a1078d)))))) (q (q (q (q (q (w 0x6841b882970281 0xfb639f8370878f 0xfb460582970119 0x2cc004800507be) (w 0x27c38a81a106e2 0xe8c3804297878e 0x1d3a14bc297068a 0x369c0d083a38216)) (q (w 0x1eb21e3c369013e 0xe2c56d8375170e 0x24e402e807b07ba 0xf1c1df8c0b1a86) (w 0x68404f82970812 0xda405980090866 0xda419283a280f7 0x27e059807b11ea))) (q (q (w 0x126c24441a186aa 0xcc47a82911346 0xc942e982a11356 0x31c38a88f50656) (w 0x2cc03d83690216 0x6fe16381be818f 0x31c05c80bb0ce6 0x1abc38a83690e52)) (q (w 0x2cc03d83610342 0xc52063c09f068e 0x2e1c18d4297970e 0x68435780c706ea) (w 0x1d3c1a6809f0842 0x2cc03d832511ea 0xe7a03dc10b06d2 0xd2c380807b06f2)))) (q (q (q (w 0x1d5c1a68371069e 0xdd424b812a813f 0x2ac1cf834f029e 0xd2c3808757013e) (w 0x2cc1a68371069e 0x34cc33940ab80f6 0x1d5c25f8385044e 0x1abc1ba834d06e2)) (q (w 0xcd41988309069e 0x1d241b480a30752 0x27c21980ab00f6 0x1d2408583c50066) (w 0x42c1bb409f80f6 0x9b2055c369013e 0x31e1b4809f00f6 0x82402984ff0915))) (q (q (w 0x5cc24b812b0252 0x1c54059832f0176 0x1e443944053813e 0x1c0413c8bed02ee) (w 0x3540298673052e 0x42c05980c70e02 0x1abc1b4809f0e2a 0x47405540538eae)) (q (w 0x242029c05300f6 0x2400287f3196a 0x21b402787868123 0x5341aa8090813f) (w 0x1a1a048c0d702d2 0x1b34019860b0c86 0x44c6e08b1d1042 0xd4c0488053000a))))) (q (q (q (q (w 0x14c1aa809e8123 0x14c57687608167 0x2cc04883530a6a 0xb1c0af40918eae) (w 0x178c048871e8167 0xd4c38080530ec2 0x31e26d87608123 0x257a048c091096d)) (q (w 0x35e04886af0596 0x1d8406b84db0e29 0x42438a40d780a6 0x13141ec8129018e) (w 0x14c00284290952 0xf3c06b86730176 0x1dfc027860a818f 0xb34027804281af))) (q (q (w 0x104c37180688087 0x5640ab87290cae 0x35c3b0867310b2 0x1abc06380430e2a) (w 0x1b8a021c0530122 0x35c02182411226 0x389a021c053018e 0x195c5bc867306da)) (q (w 0x27c021805d00fa 0x1abc02980c701ae 0x250c3ab40438122 0x2d741a2872902b2) (w 0x1abc02187010696 0x31e33980530122 0xaf43d584670069 0x2ec142800501e2)))) (q (q (q (w 0x144053400581b2 0x1fcc2558235067e 0x14c00481930c3a 0x1c04002810d0122) (w 0x38d2002c0c70086 0x24435780358992 0x2443578b5d0cae 0x140ba814f00a6)) (q (w 0x58439440438696 0xdb40ba865702ee 0x140b980430e02 0x1c52028c0910d5e) (w 0x10c380805110b2 0x140a781730ce6 0x24435780530ec2 0x10e1a888f8800b))) (q (q (w 0x24402982610ead 0x1de2028c34b068a 0x190c234877109ee 0x1440b987f30e92) (w 0x14600280530ec2 0x56433987ab0125 0x2445c186ae814f 0x1421580510e02)) (q (w 0x163ab80530ec2 0x1462df88d90e29 0x14c3b08aed0ead 0x2ec06a87568177) (w 0xd205dc0910d5e 0x1c041a2872915ba 0x14c0028bf50176 0x32c3398cb50cae))))))))) (q (q (q (q (q (q (q (q (w 0x2fd409c80910d5e 0x1ca456e80530d5e 0x1405d8701068a 0xd205dc7570122) (w 0x244357800517ea 0x1ed4380403580a6 0x7432b8153006a 0x1434787610eae)) (q (w 0x2fac02980910d5e 0x1d844da8756806b 0x19cc02986af0d1e 0x1601a8091000a) (w 0x144c28684e90ac9 0x3ac30a4035857a 0xf6075803c8123 0x2902063c0eb0269))) (q (q (w 0xd3401540d985ea 0x3ae09989e88057 0x11a078c5550ad9 0x16dc6fb40478266) (w 0x42e11e80a88213 0x362086c5bf05dd 0x16dc01940d990aa 0x4764118a228227)) (q (w 0xe3402283c1129d 0x3374595881c8257 0x1a2a09acd3d103e 0xca0a6cd6507ca) (w 0x379438885610b82 0x14c20a6ca41029a 0xdc401c814d01ce 0x57e1c585d8829b)))) (q (q (q (w 0x304c02e8083029a 0xe3424b80df102e 0xd141e0848d0916 0x5861a9834b0026) (w 0x68635684c90ca9 0x11409582010eb5 0xd2c1a98161021e 0x2902095c3c10012)) (q (w 0x3f41dd41618b7a 0x8061248a4081fb 0x1962104c5a30065 0x8d609583c10012) (w 0x13b40d983971401 0x2cdc14a8299057a 0x164408783450be2 0x228c1fe84b9088e))) (q (q (w 0x4ac1a584850042 0x4ae11a80450782 0x1140958783102d 0xca095c3c1046a) (w 0xd4409542358b62 0xeec48c88068257 0x1b3c091423d829e 0x16f451185bd0066)) (q (w 0x37c0438485071a 0x1e0c0048397102e 0x20c095800107f2 0x8f408f80f30782) (w 0x260878119068e 0x205c59b831f0335 0xb5c11b8ad70aea 0x4dc29b8593128a))))) (q (q (q (q (w 0x9543c183470012 0xf04041888707f2 0xc08f810f0096 0x2606a887e8007) (w 0x2d4a043c5510d19 0xe1e080830006 0x4a412f84490459 0x37424b81df090e)) (q (w 0x20401f80730782 0x81201fc14f1826 0xeec041c971156e 0x304c0408073007e) (w 0x205c3f8815e807f 0x4f429940738006 0x423384650a9e 0xfc02e800306e2))) (q (q (w 0x4ac30f8073102e 0x1b4a01fcc130102 0x228c01f407398aa 0x37668180328103) (w 0x43c01c84130105 0xfc02283f90232 0x179c01940838782 0x162c21389d88253)) (q (w 0x4dc29b84c705ae 0x179c08682790d5a 0x1a6c025800306e2 0x1141e0812b1026) (w 0xfc08f81190d3a 0x164c07380dc826f 0xc0958813026e 0x20408c811f0096)))) (q (q (q (w 0x296a025c3c1007e 0x4ac000804b0106 0x24fc09d4081807e 0x20c02580810826) (w 0xfc079804507f2 0xe1e0812b0006 0xfe1b881b318a9 0x63c0018ca51ac1)) (q (w 0x7ba022ca510006 0x12e203854103d6 0x10d2040cb2d12f9 0x1eec019408382d2) (w 0x306060803281cf 0x199208cc81d0065 0x4ae385869d0dd2 0x4de434855f1709))) (q (q (w 0x2b720afc49514b9 0x29e39486af014e 0x14616380c900a1 0x2d740b4c6cf1481) (w 0x7ae1a887868337 0x1120f7c5631c29 0x8de654822d877e 0x158c2ae86690ce2)) (q (w 0x1ca42ab8e1c8483 0x9562b18e1c8493 0x42212fc2f30ad1 0x1d82130c673140e) (w 0xd72136c7410aaa 0x9e446b429792ee 0xcf425786f88533 0x98e1318cbc8597)))))) (q (q (q (q (q (w 0xb3639081030e0d 0x127a18ac5e5002d 0x155c14d431b85e6 0xcbe6a88032864b) (w 0xd364038ac10775 0x1a721aac5bf039d 0x1fba1b0c68102aa 0xda6315800f02b6)) (q (w 0xdde61d815b0ca9 0x38a1bcc5550959 0xac1b840e38aaa 0x7de0fb872c872f) (w 0x33921d1c25706e1 0xd860d585dd06c2 0xea62c0815b12b1 0x1ee2086c10d0ce1))) (q (q (w 0x5415843bb8686 0xf063708032802b 0x5a1e2c3bb0065 0x22dc1b843c784b2) (w 0xf662478100879f 0x1da1f6c2a30065 0xe3432743f985e6 0x6a404886228813)) (q (w 0x9e4215870e8123 0x2e4a0d4c5870b0a 0x140424c442194ba 0x10e64fc86fc8867) (w 0x10f635584c30d5d 0x11263b785590ee9 0x1bf2229c5590dfd 0x183222bc7010aa6)))) (q (q (q (w 0x1bec34487650592 0x11f6117803288bb 0xca043c0870d1d 0x157c37e447f940a) (w 0xa7c19e8bce8903 0x121e12c8a40867b 0x106e06a841b0ded 0x278a246c3871131)) (q (w 0xef471a449984b2 0x129625687188937 0x1f12254c0cf07d9 0xcc40e89eb06a2) (w 0x12c6254804f0f72 0x3f401c84231c9d 0x12c609984b1029e 0x19b225bc0cf09c9))) (q (q (w 0x4cc40a8159145a 0x12c469d44b98e42 0x12dc02787b90066 0x9cc258c4b10eca) (w 0x12de2fc8af684e7 0x1306258855b0e26 0x19c2261c4b71a8d 0x221414c8339145a)) (q (w 0xf8c26184b70db6 0x1304258855b0c0a 0x108c0d1427384e6 0x4cc139814f01fa) (w 0x9ce258856306e2 0x5a219cc0d51481 0xb0c5d444c18206 0x128c18285050646))))) (q (q (q (q (w 0x28b433d8671188a 0x124306868d0956 0x217c36d88850dda 0x156c1f18e35009e) (w 0x9cc258856306e2 0x1d340b186f684e7 0x320471a43058e3a 0xdc425b8c808947)) (q (w 0x1f32258c4a906a2 0x138c05e84e7012a 0x10441a885d50fb6 0x19c40bc8c92817b) (w 0x1c4c52081031286 0x2f41a883710e1a 0x12a409984b1041a 0x130e0b486f68963))) (q (q (w 0x89226ac1630de1 0x12a42588a410d8e 0x50c33d8c248963 0x1c2c68e84da89c7) (w 0x130437b44e984e6 0xfe42748c811c6a 0xfe625882730e16 0x2e42274c50514e5)) (q (w 0x462276c1430cf6 0x374462041198026 0x14fc179854709e7 0xdc408c855d0e26) (w 0x2c9c257411986a2 0x1414129821c895f 0x185c25784ed043b 0x4641ab86f101aa)))) (q (q (q (w 0xfe425881331482 0xbcc20684f28233 0x27da0cac351032a 0x9742fd440d888a) (w 0x1524510857b11be 0x9761a884e913ee 0x133c09a81791a59 0x4d652083710266)) (q (w 0x157464981790111 0xdc4081813509b6 0x4cc08c819506a2 0xb0a044c4b107f2) (w 0x288411c838504b6 0x50c2fd8637197a 0x9741c580890596 0xfe40ca835101da))) (q (q (w 0x33742e740898962 0x22420a84c90342 0xd441b881030bc6 0xfe40ca81330232) (w 0x16dc17740898962 0x654044872d0e4e 0x12c41a883711482 0x22608c85e307f2)) (q (w 0x19aa09ac2531979 0x40c2f186cf044a 0x2243e28a410232 0x4640448a411d0a) (w 0x4662db84da8113 0x1d7a05ec0bd0419 0xd441b880bd0b2e 0x9cc04487411482))))))) (q (q (q (q (q (q (w 0x34ec2e7875e8343 0x4c0d0819506a2 0x65613980890e82 0x1d94164878d1481) (w 0x65437d82790e42 0x34aa0d0c0890e1e 0x1174257867b043a 0x1d04099804906ae)) (q (w 0x1bec390870f04e6 0x2260d08089032a 0x4cc4888a2d038d 0x224139805b032b) (w 0x1c641bc87148113 0xd441d241a18e16 0x8761358778838f 0x1554335425b8bd6))) (q (q (w 0x1de42aa83ec84bb 0x73c71a4273819e 0x33c13985b3074b 0x1d3451484ac84e7) (w 0x9ce04482730e92 0x9cc0cdc19b0e01 0x9cc12d83790112 0x40c2618089019e)) (q (w 0x68604482730342 0x68413684e50ec9 0x12920d0c0cf0112 0x257a12dc7151452) (w 0x96c387427382ea 0x40c021425b8112 0xde651484a88087 0x328c4368aef0c75)))) (q (q (q (w 0xcc021841306a2 0x33c1bc8d55000a 0x1604481a104b6 0xa8c00281c70ec1) (w 0x66a002c0cf0112 0x1c62021c0050112 0x1d8a0e3c7050982 0xfec1c38a410856)) (q (w 0x284324841300fa 0x1bc44cb8a5706e2 0x1402181c70bd6 0x1b3c1ca40438342) (w 0x1402181031482 0xb2464885d28087 0x10c38787650df6 0x4cc0534005800a))) (q (q (w 0xde4021c0050112 0x244465a896a8143 0xa8c09980330aaa 0x10e00280cf0086) (w 0x29e04981790ce5 0x68632481790cc9 0x71e00b83a90ba5 0x71c209807d09d5)) (q (w 0x684081836f06e2 0x28400b80d5014e 0x33c04481330856 0x140ac815b13c6) (w 0x5e433640a18086 0x56402180a1017e 0x1c72002c133000a 0x286067804384d6))))) (q (q (q (q (w 0x1bca05fc4830065 0x33c05f81a18982 0x9da0e3c7070e42 0x22439480cf0906) (w 0x77a12dc00507aa 0xdc41d5831f0fe6 0x96c00b836f182e 0x71c0a789e30142)) (q (w 0x1c8416683d50e52 0x22409980cf000a 0x1d8424d8714800b 0x2243a480891a4a) (w 0xe9426087008143 0x370438a87490142 0x38d2050c0890ec2 0x126c40e41c787e2))) (q (q (w 0xb3665d837084b7 0x29f413983510c9a 0x1c2c3a386110646 0x1402780a104b6) (w 0x1ee404480d70066 0xdc212dc005009e 0x1c3c3af835110ee 0x35c050825b0e82)) (q (w 0x96e002804f0112 0x1c1442c88210ced 0x32d40d8860c86f3 0x16e432380630cfe) (w 0x346c1d7898f06f2 0xcc0a38cfb1022 0x13c06b87b904b6 0x28600280890142)))) (q (q (q (w 0x9cc1a882cd0cb5 0x184419183290d26 0x16dc52040d78eea 0x34fc40e80d7028f) (w 0x35e0028089009e 0x96e0198351013d 0x28400280890026 0x35e3e280a181ae)) (q (w 0x11f2139c005009d 0x9cc3dc80d70112 0x2be40918032859b 0x9cc3dc82cd1482) (w 0x28606b80a10112 0x13c3dc87230cd5 0x1404480d70142 0x120c08c8a408143))) (q (q (w 0x1ca439687070e42 0x1c8206bc0890142 0x35c37987070982 0x13c20c40a18142) (w 0x1c5440e855501af 0x46600280890e16 0x16dc66e87ab03ed 0x56c099803913c6)) (q (w 0x178c027860b0066 0x28400280890232 0x9b469d80d68233 0x35e00280890232) (w 0x16dc66e817903ed 0x28406b815b13c6 0x224009825b0266 0x29a08cc0d7000a)))))) (q (q (q (q (q (w 0xba0fbc1590266 0x46608c82730f72 0xddc12dc1790ce1 0x9cc0fb81190aa2) (w 0x284044815901ae 0x199a002c0050266 0x11ec39340d78212 0x1cb439485b704e6)) (q (w 0x2844f180051b7a 0x58c33f40058112 0xc8c19485f30942 0x9743bc40898a7e) (w 0x872050c5eb0bba 0x205c11b41198bba 0x73c38e41f796ea 0x9761ea8ce5043b))) (q (q (w 0x1c62136c1d70009 0x199208cc74d0232 0x12242138a310852 0x1254135818301e6) (w 0x46425f870b0e2a 0x1452082a304da 0x177415183a48233 0xf4c3a441838232)) (q (w 0x9b408c85dd0306 0x28438c41198546 0x118437b40a18e9a 0x160c46b41838066) (w 0x32d4332860f04e7 0x155406a884d0c92 0x17ac38587150de2 0xe5406a857e859b)))) (q (q (q (w 0x9b40508a41059a 0x2aa408d40a18232 0x9b6002811985e6 0x1a1c12f40a18142) (w 0x97e17983f7071a 0xb3640b87f115c5 0xff21bbc59116ad 0x122c1c880f31562)) (q (w 0x2841df82cd008a 0x97612e80a1800a 0x23621bcc96f0d05 0x1bcc06a83d50362) (w 0x1c1c5168378874b 0xde4135872886f3 0x1bcc52080d5074a 0x33941ea825d080a))) (q (q (w 0x9b4050871d0e0e 0x155c672803284bb 0x37c3948371071a 0x8dc6568b030b6e) (w 0x294424287ef1482 0x9741df8003059a 0x28600280a10e5a 0x37e1c5840f07e9)) (q (w 0x53c099885d01f9 0x25ac071809284bb 0x38c339426b8546 0x7624b801c81c7) (w 0x9ac00e80e31221 0xd3424b825d02b2 0x1405082a30266 0x76136800506ee))))) (q (q (q (q (w 0x125c12e80430e51 0x4cc1b080050072 0x278c00e872d0b6e 0x46400283770142) (w 0x1c45b3401d800a 0x144452040439142 0x21b2050c01d0eea 0x15443bc40e386a2)) (q (w 0x50c349426b8eea 0x1c42a382df102e 0xd4469b83710a96 0x45a0a1c9830aee) (w 0x1c6434980f50652 0x20fc34b41179a02 0x45c25084d709c6 0xb3a08bc00306a2))) (q (q (w 0x2c1434b426d968e 0x2902167c00304f6 0xa7c66b41138226 0xde62f985f10a96) (w 0x118c14f88bd0709 0xde457388c719ae 0x1de21bcc817026a 0x1b41f643a58d22)) (q (w 0xea600e84a3003a 0x28b40d6833308d9 0xb7c0a1869309c6 0x290468e85b700e2) (w 0xdc400e84950bee 0x50e00283a906a2 0x347469f85b70085 0x741a883711482)))) (q (q (q (w 0x2b0451040438286 0xadc199838508da 0x10c316803305b6 0xd4400e84950bee) (w 0x19ca0a1c0050752 0x91447e82df996a 0x146c1f443d386e2 0x2b0420f840301e2)) (q (w 0x1c41f887130256 0x50c0198cf70506 0x741a88a4106e2 0x10e0218133000a) (w 0x10c396809d0225 0x362a021c01d0946 0x12541e686331622 0x49c3f5800681e3))) (q (q (w 0xf5c1b485f3067e 0xeb41c2846d021e 0x362c404867b17da 0xe424b84d7029e) (w 0xea401c84970bee 0x7400281330086 0x4c30780a0800f 0x1a32021c0070546)) (q (w 0x25bc01380a186b6 0x157412087130196 0x290424a81330086 0x10a4208835106e2) (w 0x14003801d0b22 0x125400984d1049e 0x141a883710546 0xd44151874f000e)))))))) (q (q (q (q (q (q (q (w 0x9e003801d0026 0x74013814f01e1 0x45c1674027800a 0x2c62021ca410b6e) (w 0xa14231838f012a 0x10a40bf8ca3031e 0x104400181210766 0x63a087c3cd092a)) (q (w 0x43c26b84e3107e 0x189a087c4950006 0x1c013801d0086 0x2c14360855d000a) (w 0xc00e810f04f6 0xd441b88133000e 0x2942021c005004e 0x9b429388170756))) (q (q (w 0x76c2ae827b098e 0x10c38387270022 0xc00e835106e2 0x1401380070026) (w 0xe2c4b9892c8087 0x43e668835b08da 0x62419b8b3b0171 0x2c2c15d82b700ba)) (q (w 0xe2c49682691946 0xe1414f817f018a 0x4841d98a010852 0x362c21b8351021e) (w 0xc00e849503c2 0x1401380070266 0x7846c540438086 0x1a5c2098ca28173)))) (q (q (q (w 0x290431385b719ba 0x38c001849709ae 0x97426b801102b6 0x9c0218047092e) (w 0x7400280070006 0x4624a8004800f 0xcc6a3889b0db5 0x12cc223893b0646)) (q (w 0x1b4002854d12a6 0x4400385eb003a 0x7403685eb0dae 0x8ac1994011800e) (w 0x3062013c38f070a 0x237c2f98c0115ce 0x9c1bf854906f2 0x12542fb862d026a))) (q (q (w 0x44003801d06ae 0x1f12008c133000a 0x15ac0194043800e 0x443058007008f) (w 0x1fb2008c043003a 0x74008809d10be 0x259c3324011800e 0x29040d88a2f0e32)) (q (w 0x10442a683950852 0x1c2f580050022 0x17ac2b5847c8087 0x31600e8043000e) (w 0x38e37f81230a21 0x354335857f04d5 0x10c52080c501c6 0x74003856b0bd6))))) (q (q (q (q (w 0x5fc1d984288087 0x15a2062c0030242 0x138c520836d1bfa 0x3140778a2d09ae) (w 0x7843e2802b026a 0x7400284950172 0x4cc008804306ae 0x1f458c402b800e)) (q (w 0x24b451c83e680fb 0x334426b846d0716 0xac21b807d018a 0x125402180b906ae) (w 0xc003801d0266 0x200a015c0050022 0xcac51681b1091a 0x15443f6404381aa))) (q (q (w 0x25bc34180430e52 0x1cb43838a4101aa 0x1bcc00e8727013a 0xf9a021c0070056) (w 0x2e409e825100ba 0x10c3798a4101aa 0x7400280110056 0x3c40024011800e)) (q (w 0xae008814f003a 0x9742b580b90dad 0xac0998039092e 0x14008814f0f8a) (w 0x77a002c01d000e 0x1e0a78cd1076e 0x33c45a81d51375 0x9e41ee87e1077e)))) (q (q (q (w 0xae22480328023 0x1bf2021c0050469 0x224c71a407d88a6 0x3166d880328173) (w 0x36ac2d884b70055 0x16c46d580c5000a 0x28b4337402b800a 0x38e6e480c58d16)) (q (w 0x11646c984271161 0x250c06580f30206 0x10a4520807901df 0x36746c8841107c2) (w 0x12dc00285b10086 0x19cc028870080f3 0x35e43d98cd106a2 0x115a028c77f0f0e))) (q (q (w 0x3c66bc829903d6 0x1442a986430cdd 0xd4422b40518522 0x40c078805110f2) (w 0xf744bc8b570052 0xa446bc87870efe 0x142d880790086 0x2ff41a040438056)) (q (w 0x2a1c0af8c41124e 0x177448685a680a3 0x1e630985f10b3a 0x1e465a879d0c91) (w 0x7f45ab870b0646 0x13f42ee80cf00da 0xab203ccda51b4e 0xb541a88cb507a6)))))) (q (q (q (q (q (w 0x1e41af8997121a 0x1c2c0288da709fa 0x6ac6d281fd16ae 0x10c067806d0bba) (w 0x8b2015c0050056 0x339411a4043892e 0x1e8203cc02b000a 0x17541df87210022)) (q (w 0x1e44748dc50fc2 0xac383800507ba 0xac67285b108fe 0x39c433a4011800a) (w 0x1e6002832e8057 0x5d41d688091ae5 0x39a078c4ab196a 0x31b41b840e7800a))) (q (q (w 0x40e00983510e16 0x40c37880d508b1 0x1c3c23884731482 0x140738da10bfe) (w 0x35c411c8cb88207 0xdc41378071182a 0x4cc0098351126a 0x43e3dc853f0606)) (q (w 0x1d82089c6b7126d 0x4c0878935038e 0x40c2f182fd0226 0x1732081c0e70266) (w 0xdc424a848b0756 0x1c2c1c480f306a2 0x39c0818a410026 0x1992087c0050e22)))) (q (q (q (w 0x24c414684d908ce 0x43c458856b084e 0x3cc08180111482 0xcdc6e8410f81ce) (w 0x44e29f88c50be6 0x1d1c17b826f083d 0x22c424a81130d1a 0x1784079835106e2)) (q (w 0x44e009830301ea 0x4c3a681c70ef1 0x12ec06583d2822f 0x32e1a8837105f6) (w 0xdc46d981730cd1 0x1d24342835117da 0x3cc08b8a410196 0x44089801301ea))) (q (q (w 0x32e087810301ce 0x1d32089c2ab126d 0x1c141df80d51c0a 0x45e2ff876f1a02) (w 0x290408b81e300c5 0x12846df848b084e 0x3d417e80cb0226 0x3cc0738103021e)) (q (w 0x4bc1b840cb800a 0x40e009813306a2 0x1e408181690de1 0x12c57b40798196) (w 0x19bc65a8652821f 0x1f6c1ce85148227 0xf242f841178a7e 0x65c6ad41238646))))) (q (q (q (q (w 0x324409c41278026 0x1e407385e3024e 0x2a1c6e340798196 0x14fc235823b024f) (w 0x4ec0388b7d19ee 0x4cc009835106e2 0x44065807901ce 0xc9c660412b800a)) (q (w 0x4e406880c70322 0xdc459082d105a6 0x1d243a186c306a2 0x290409d8e3f0e9a) (w 0x32c09581030026 0x106c09c40c781ce 0x40e6668b5681a3 0x32c0028a4101a2))) (q (q (w 0x343203cc079018e 0x39c063807902d2 0xd4426a40798196 0xdc46c88d790e32) (w 0x1e400287110ac2 0x112408789e6818f 0x14fc28a40cb9b62 0xdc42088b2718aa)) (q (w 0x34605c835103d6 0x4ae164848112ed 0x14fc218862d024d 0x1d9c1e58c2a824f) (w 0x104459383e1098a 0x140a281271b3a 0x115a097c0790022 0x34409780290982)))) (q (q (q (w 0x3460028079018e 0x2e4095808906bd 0x1e406380cb1b3a 0x202044c0d1000a) (w 0x14fc0fb8b7514da 0x10a40714081877e 0x290466680ef0c1a 0xfc1a8807d0592)) (q (w 0x1814044808109a6 0x1403c80c70196 0x40c148407d81a2 0x1403c807d0efe) (w 0x2404066407981a2 0x1403c807d8e0e 0xdc41a881a08113 0x1c9438380890ac2))) (q (q (w 0x22603c8721000a 0x941df83eb110d 0x199c6c7864a8173 0x1f74341817302ea) (w 0x199a063c0f301ea 0x21f43258cb51286 0x1c1c24a8a41018e 0x31e03c80890e3a)) (q (w 0xf8c0ff80b91009 0x1409980c7004a 0x4604480790022 0x24040088dc503e9) (w 0x312008c00500f2 0x5543bf81950abe 0x5e4643402582b2 0x1e60128133048e))))))) (q (q (w 0x77c33984130345 0x5e407e4089829e 0x5e404940b98266 0x35c43d58d22818f) (w 0x22451680c68197 0x1e42a9856106e2 0xe406580e7004a 0x5640ad80050266)) (w 0x898022 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491030),(1,14698537099),(2,1117019714067316767),(3,8117499743118789156897),(4,35667554821614120716255263),(5,8043618184635646017659),(6,119854687215726),(7,657604719695413264),(8,1116998273186660383),(9,13893034107),(10,4353679326864226770951),(11,12214255649),(12,16712048875),(13,136903291977842),(14,9150643533478849101855),(15,55011732994509641951207453),(16,14161666199),(18,69520835551151701593694239),(19,1085494518018048175),(20,1080990369036755034),(21,1117025214510997618),(22,65894058065251029718654998),(23,136351656657006),(24,864778000343965729),(25,8188248174),(26,75264487536928995406954610),(27,136903090692231),(28,105563720744993),(29,737845512785097024938428432422),(30,282281462117727571998407254050),(31,69521573542564624594223215),(32,995401080966635553),(33,1058466322848129158),(34,8670960626971927199878),(35,1053944579600859246),(36,16174653495),(37,1085496716705767610),(38,8633724811920540033040),(39,129208120197234),(40,614091105937186060724935803036),(41,131956093378672),(42,711652313672458273),(43,475425196925401661345327464598),(44,864758206583922735),(45,16174932001),(49,12215099446),(50,121506236358689),(51,129754990026866),(52,120960172171409),(53,122407096755090495409217558),(54,15704481907),(55,1053940177594941527),(57,1053968764561678383),(58,72846451592402331382431888),(59,1085496717980942542),(60,69520318677521120106913823),(61,1080984320984899696),(62,74961887300271199591710784),(63,8855148791199837839390),(64,1085496718249386191),(65,132505849290905),(66,8043645173793991540800),(67,1080992563899260956),(68,9150566950844303417375),(69,936862535235526815),(71,6862891440529069260833),(72,252553672137058329290067755014),(73,8855301933380123099169),(75,128650578870327),(76,128654806835287),(77,1117019163639890030),(78,1053947878404218944),(79,1080983769014222959),(80,8634062629173405237276),(81,128655411011707),(82,1085496717980950733),(83,72543186993702263626932248),(84,136905372696736),(85,1080984316958081134),(86,109407245885471),(87,8633859932003519160335),(88,8855364963981750362159),(89,292766415063326745),(90,1053962170176331806),(92,8892262994214253764639),(93,131951261278320),(94,5030634339837465048903625989349491),(95,824225809937866816),(96,69521278246013715207798816),(97,1053962170042114076),(98,1085493960878817304),(103,14630740083),(105,544759813722319185450640212047),(107,58034047696683996455370807),(108,8486484145494565543968),(109,8670960626971792859293),(110,8633913982896099409950),(111,1040445326933696657),(112,131955221340271),(114,1085491768768553075),(115,9150449853951162302495),(116,132506923434153),(117,981886983817388059),(118,1053969321230467279),(120,136353670209681),(126,8892195421527541555231),(128,4243165518152532975647),(129,129208053096655),(130,549504033309073455),(131,14698143901),(132,544983388365709337),(133,136905372205213),(134,70727768807156594573172760),(135,132506923425978),(137,126450682494992),(138,1121516716020621426),(139,9150670557278186897607),(140,129208120205426),(141,129208120082546),(142,614090803668666511791135604766),(144,66499000662538279307149450),(145,990907928511660093),(146,16711630971),(147,1117025214511497330),(148,6862900429039982198814),(150,606657117106701645274896547980),(152,1098999267572736146),(154,1085494517749375145),(155,69520835524155948460269595),(156,17594266632214),(157,17594266632206),(158,17594266599438),(159,17044175241230),(160,8855148803294063091727),(162,15436849263),(163,12483240055),(164,132505044336838),(165,67078330368055),(166,4665429634036440574205847827005454),(174,837769596785844278),(176,12483223667),(177,8892389055965251952672),(179,41210936098284319352232472753111040031),(181,120960507437201),(183,596758129821416697581024059447),(184,950361788171845811),(188,13892788369),(193,8855364996967569473590),(194,711654513299693601),(195,194621209395299),(197,94018043199622),(198,98416089710726),(199,124804368777350),(201,102815075901593),(202,8892258490609593229343),(205,72543592795063481612369951),(206,1121524965511651430),(207,1121525512382357657),(210,16711917725),(212,4422025844167269766211133808238647),(213,102265118482547),(216,1116998272919207993),(217,8670987648569691291822),(218,5050914264187472144933524380966943),(219,842216563175317526),(220,67077793439799),(221,569514684466311547505743290383),(222,128657491189824),(223,4243043903368260214809),(228,1062969922207318171),(230,127006882013353),(231,67078128787503),(232,1121528812326428718),(233,819738697212878862),(235,1117025214511407219),(236,1117013114849796211),(238,1117012566570066030),(239,864778000075456545),(240,128656887898226),(242,1080990362594361391),(243,136904835915997),(244,72541378996580568948670494),(247,12952920143),(248,7084369466306188484638),(249,864758206584152111),(254,112712425103475),(255,1058466322915647630),(256,102262769606766),(257,8671010155020405497970),(258,120960172171417),(259,1121528813870252205),(260,126452025417838),(261,136903963025522),(262,16174932128),(265,34760712756848120325087279),(270,7600923316574919065647),(273,126456052007022),(274,12214722614),(275,16711753881),(276,71335294263840300300902575),(279,1080992565912526906),(280,9187559539075588767862),(281,119854485848151),(283,1058466873409667279),(285,132505379938449),(286,7637816833862081413153),(287,63229301415995),(292,1080969474356404288),(294,8855148803290908991518),(296,109413621227551),(298,10671218767),(300,67077591982135),(301,1053956121989824536),(302,1085488469360517151),(303,71032915284526946693070962),(304,594280739692353545168791199799),(305,1085494517749325969),(311,355820107844632593),(312,974903),(313,304569824024196453342768259097),(314,8855301933373747224606),(315,105561304514670),(318,67077927714871),(319,102816485367922),(320,1058466322848489614),(323,842271545871089778),(324,71032915284523648158122098),(325,132505044123808),(327,837768498751094899),(328,131957100691567),(329,9150620994039563894894),(331,614080526249628192074428186656),(332,36574359992890324420911129),(333,64878904459323),(334,1035941172181123119),(335,16443154546),(339,134155586650226),(340,463901001410535466),(348,9187564043223227007144),(351,8560329705972183736494),(353,117110606110834),(357,132504574402717),(358,1040453024655990986),(363,1067469673812541582),(364,9187518993483393589420),(365,15704932475),(366,16712081601),(367,131951127035928),(369,134154512908402),(370,1085497268072161425),(371,770172164820566063),(372,8117486236718893170802),(373,128655343706227),(374,85221747982367),(375,67078129016879),(376,1099002567986659442),(377,129208120270962),(379,132505916383377),(380,4243043903368260198426),(383,1121528264315601077),(386,614091105937077959489799962656),(388,1117027411990839411),(389,8043618172537393758238),(393,4169256924873861881881),(394,981884782043316257),(395,1017933926604693618),(397,71032952232041246404968562),(398,9039895508444775866482),(399,113813010899089),(402,531487985532100655),(405,15705333875),(406,134705409581170),(409,15503794342),(411,134705409843314),(412,102258272624663),(413,100059182383134),(414,1085496714960543858),(422,986393882114883617),(426,549502381759848495),(429,120410483171473),(430,35737886392352),(431,35738154893344),(432,7084387480704832659489),(433,16712114290),(434,16443416690),(435,409845160357371926),(437,55011880825167410387869727),(439,549502384041549871),(440,1425454),(441,14832001057),(442,8855423530570867408929),(443,129207314800755),(445,292766414593589277),(446,106115086336030),(449,9187316283116817489967),(454,120410819158130),(455,132505379897520),(457,869283249237753872),(458,12214755382),(459,132505043869742),(460,1044962122311278798),(463,594273484366368263637007982624),(465,132503030603822),(466,9150665991548769845295),(467,55011880442358691805782038),(472,8892141388779454971934),(475,120960171901073),(477,128657491763323),(478,3357663238224448061471),(480,9187532519127091462262),(482,1053962172525101166),(483,819722209773412385),(484,134704335839346),(486,16175030432),(487,1121523314097201198),(492,8153978844570387439647),(494,15436898419),(495,1080969473349263407),(496,1117025214175772877),(498,67078128984111),(503,8855365002462174257199),(512,136905037152370),(516,1121520566727778418),(517,65891770236650222117969942),(518,8634071641874446803142),(523,1121511768218574962),(525,66196289520228907738193943),(526,106110456291358),(527,1053944577050763280),(528,72846451592382538562387998),(532,1671321),(534,10670751777),(535,71335294236808805858263178),(536,15839436914),(537,9187564043225038971025),(538,132505849299097),(539,131957100552306),(540,1035941176207597622),(541,819685370898931726),(542,8855473070164486832158),(544,124259109585010),(549,1085496718316494962),(550,136901680873582),(551,132505916629165),(552,113813144690803),(554,4390716941745265041422),(555,1080990366620835894),(557,211686226594545681),(565,129757070663794),(570,7489927596308710514775),(571,508942495779258400),(572,1035933475599663168),(579,102262769565751),(584,136355617005720),(588,67077591719969),(591,8560329705972183711912),(598,66528171901019),(602,136902956515442),(603,136355617005683),(604,8892312533805926981663),(605,355810211233259542),(606,1099002568523808882),(607,129207314784371),(608,6862598655425328185375),(613,4464404830053214715921),(614,1053968764830138415),(615,409860003831472150),(617,15705358563),(623,9150670557827942686920),(625,8892353081600971612274),(639,111611974123661),(646,136904365719666),(647,119859250684024),(651,74962256293718157952106630),(654,136903963148402),(655,64878568890427),(656,131952066560054),(657,8671014676764458287218),(663,4169428079254035619857),(664,1035914783901990942),(668,9187537018878160076914),(669,124256962101362),(670,8634112141279972212766),(679,100066162573335),(690,136904768422002),(691,63229100089403),(693,128655344189563),(695,124257364779122),(696,64878367170607),(702,1121520564311597170),(711,1121525515335155826),(712,120410416455795),(714,990912327095312498),(716,927828392308236318),(717,292764765259038737),(719,475423986523432632772171399199),(720,1080988716816547951),(721,15436013683),(722,9187564043223428407410),(724,66527433646136),(730,67078330392679),(733,508963937799495697),(737,1035930181091385402),(740,16175030305),(745,517946396499173398),(746,74962293205220706565341299),(747,1121523864255914168),(748,7674777888649368551563),(751,569508638951760779115179466784),(754,119854485848119),(755,837756400364838942),(756,581898014790542441863391010931),(757,136351656632435),(766,292764215570325529),(769,1121520566660661362),(771,112162401140759),(772,136904365981810),(773,131957100494959),(779,8043618171432110120982),(780,292766415130460189),(781,508950193299922958),(784,11031603344631304355874),(790,16174973137),(791,1058466873409265803),(795,1085494517682217105),(796,1085492317383893107),(797,1080944184179867760),(801,15771836531),(802,932345736099323951),(814,1117013117064388723),(816,1053962171786944566),(821,67078129041473),(829,120958427046002),(830,837769594504372278),(840,67078129066031),(844,1080981022584717456),(856,569510452340436139719323516975),(858,1121528814205984976),(859,8043618185731868467257),(863,16644677784),(869,1053968770467315830),(870,1080990368231538806),(871,391843406298734618),(872,414381198463688735),(873,128650780237934),(874,508942495175229478),(878,1035927978041565294),(881,121509995208846),(883,132506722214088),(892,1085488469898657973),(897,1053955570690605103),(902,11677851755),(907,8634004073580612993071),(911,8188182583),(913,1080992568060010586),(917,1080992568865407094),(925,990912328639283339),(935,1080992565107310710),(940,292764214429425678),(950,1116992773951840313),(959,131956832059503),(963,131956831797359),(969,1058459725644046478),(970,136905372819688),(971,8671010166567827783815),(977,391845605254864921),(980,116562125701262),(983,1121528813870096557),(984,136905372786861),(986,3357699264821437128733),(987,9150296712868308394014),(989,16644882551),(994,16644489335),(995,136354878374007),(997,579412159856348615777823473678),(998,113812742217870),(1001,247715573772001294),(1005,132506923630800),(1006,120960977207450),(1008,132506923581642),(1010,12952387614),(1018,8633913996085943459883),(1019,1810632),(1021,569514683359254693258908262431),(1023,62266764043590907841478678),(1027,864778000343957537),(1028,14765596832),(1030,120410752041120),(1031,463901001544753174),(1033,100066162303006),(1035,14832853192),(1039,136350046019614),(1042,1080977170870689822),(1058,8855121781696299016225),(1063,1080992564033478686),(1064,1035941174596984862),(1065,1053955573106466846),(1072,132505111175335),(1073,9150670557827942449320),(1076,8486340030308973068315),(1077,16174882992),(1078,131957100232815),(1081,1040445877024571527),(1088,1121528813870055600),(1089,1035941176207663182),(1094,544983387358937113),(1097,126457662529583),(1099,4464575984431777832985),(1101,544971293066715168),(1107,4353895502947090292758),(1114,132506923581610),(1119,72542633375163836296192038),(1120,16711393425),(1123,120958292951208),(1126,1121528813870285000),(1127,132505916399761),(1131,4464643520833666670617),(1135,15839494325),(1137,819685370898931738),(1140,1035941176878686272),(1141,1085497268072218825),(1145,2040029),(1151,1080943079768596527),(1153,129207314825421),(1155,1058466323184050376),(1160,7600923336368410181665),(1161,1810641),(1162,15436529783),(1166,16711803040),(1169,1121528812259319953),(1170,1121528813870399694),(1174,127007486189734),(1176,129207314784410),(1178,8043708259925788049435),(1179,553978492321464352),(1181,16376357052),(1182,6715263390866586460175),(1184,6973675491067398676618),(1188,16711811232),(1189,127007620407462),(1193,8634067138824709456076),(1196,9150449851754554531870),(1200,1121528813870252208),(1204,2040012),(1207,265729972281516054),(1210,7600878300365559554063),(1212,129207784562893),(1216,98968060395688),(1217,1085494518957400233),(1220,1085496717980688557),(1221,98967590625448),(1222,13893116057),(1224,129207784546474),(1226,1085496717980852429),(1235,1121523315976364201),(1238,14631461010),(1241,1040455772629491847),(1246,55011733134119581199417375),(1247,127558852821198),(1248,1058472370229600461),(1252,5030513005692654323699894425223198),(1255,5030631850959625915620378968064030),(1258,510077239536037506334190854176),(1261,16376496328),(1263,8855364983772758269967),(1265,704545),(1267,1117019165250486383),(1272,16711778457),(1273,1085494517279613073),(1274,1058470170803470504),(1275,8634058125577939419334),(1277,1058470171474780360),(1282,1080990367291924544),(1285,13758603409),(1286,851283144514666529),(1291,120409073909917),(1293,391843406298734606),(1297,72544183117882244614504478),(1301,1121528813870252237),(1302,16174522521),(1306,120410818969754),(1307,134155184070813),(1310,1581213),(1312,1523798),(1313,1121501870935998497),(1318,9187559541275551695048),(1323,4464621008333423632416),(1324,1121526064285843656),(1325,698105774689484831),(1326,132506923532469),(1341,127008761258150),(1343,1085494517749522601),(1347,16175161545),(1354,129207381868717),(1363,136904768413877),(1364,129207784661197),(1365,129207381745837),(1366,136903963140277),(1367,129207314784443),(1374,130306826453197),(1375,986403230916870298),(1376,14698094737),(1377,136904768463029),(1379,1085496718316134569),(1380,4169256924873861890073),(1381,126457797533898),(1383,16376496337),(1394,14765433011),(1403,16175161548),(1404,3357699267022003896351),(1408,132506923376816),(1409,1040445326933483655),(1415,129207784669357),(1417,1121530463137489065),(1418,1121528814138679501),(1419,409845160357371918),(1422,13892837529),(1424,508942495779250208),(1426,74962034874232586770841752),(1427,132505782575305),(1432,864758206785503319),(1435,9003002005453882687644),(1441,8523413684433464967302),(1444,355820106770759697),(1445,1053962173397557326),(1447,8855473083357954695207),(1450,1058470171944542378),(1451,129207314800844),(1452,8855274904080005603375),(1455,120410550648986),(1463,131955220668463),(1465,1121528813870399654),(1467,2914833287466285522969),(1469,1058472916629209118),(1470,927828394320977935),(1474,7600896314770914394139),(1475,8855274911783164182555),(1478,7600923336362504347663),(1480,837768498281513018),(1481,810742502202261534),(1482,864790096045736000),(1489,129207784399021),(1490,129207784300717),(1492,132506722140336),(1501,1085494518957547689),(1505,1121528814205984944),(1510,2040049),(1511,134156593750204),(1520,1058432781837066270),(1521,1121523315976298665),(1522,1058432781971808286),(1523,72543149586752627638919200),(1528,58034195135515950376542222),(1529,129206643695786),(1533,3209999211442194341917),(1536,72846488431799445993488416),(1538,1085495067773624465),(1539,1058466322848276625),(1541,1058466322848104590),(1542,869283249371987984),(1544,8707921672960638042284),(1548,1116991675178483832),(1554,124806650757288),(1555,98967590600871),(1556,1121528813803233487),(1560,1121483178768482438),(1563,8486430102296889712670),(1566,1121521114201645228),(1567,1053962169773678616),(1572,8486430115490425069607),(1573,100065758928919),(1578,128658296397871),(1582,75264524642109965081100456),(1584,1035926881885814886),(1585,3357519108191891464209),(1587,9150620988537844391975),(1591,391843957598109727),(1595,355810761995763743),(1596,292759816382890001),(1597,539804123892523433959388209184),(1600,128656685785135),(1603,8486213926217247629345),(1604,136355885154456),(1606,414381198463688730),(1607,136901411725335),(1608,981884780364947479),(1615,1121531013564604623),(1620,1058466322915647623),(1623,1121530463808970936),(1626,1253521),(1632,508942496047685664),(1636,120409476538522),(1638,126458535731405),(1640,13892821145),(1644,1117019162029252638),(1647,1080962878159519856),(1648,544971292731113504),(1651,98967926169768),(1653,126456051982451),(1659,1053955574985613390),(1660,124807523311784),(1665,1053944577990287390),(1667,1117021365079072888),(1670,1053944579600900150),(1671,8855491099955487432747),(1674,1058445978594369566),(1676,981886983952359454),(1679,409844610467241998),(1681,981886983549706264),(1684,981886985562972214),(1689,3210089279036695240729),(1696,3209945155602215018513),(1702,8892389113697733558444),(1708,1058470170803527819),(1709,981897980947685454),(1710,13826056343),(1717,837753101829955608),(1721,1117007070220255384),(1723,8043492068451037167649),(1724,1080990366889271354),(1729,4169428079254035374094),(1733,14698545312),(1737,1053968771272532058),(1742,128658297176175),(1744,1035947773545898086),(1749,1116994970424639603),(1751,981871590654828571),(1752,1117024664419237999),(1753,4464621008332886638617),(1756,131953677172766),(1758,981890284366291008),(1760,1080983769819603056),(1766,614091105900292572028834799814),(1768,8892389113697934983342),(1769,1035941176476033082),(1770,1035941176878358592),(1775,1053968767246000158),(1778,265729972281516046),(1782,6715326495142204596306),(1785,16376488141),(1802,1581102),(1803,211686776753012753),(1806,1302574),(1807,1531950),(1815,16712081639),(1818,1499182),(1825,86871620378763),(1830,355810211166109718),(1844,517963990765592601),(1845,1121528813870244013),(1846,132506923270320),(1850,132501755330590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fc074846b0475 0x37cc19b8aa8818f 0x1a641c2880d0197 0x53c20f8d8b1012) (w 0x3361b08039092e 0xffc488838d01a5 0x53c6c58cb501e2 0x34601c849713c6)) (q (w 0xe424b825d019a 0x4cc044811306c2 0x440ad815901ce 0xe424b8007000a) (w 0x33604480110266 0x1e1c1488c070125 0x9403c825d0aa6 0x224066834d092e))) (q (q (w 0x9600880050266 0x1e6012800500f9 0xf203ec0cb1205 0xffc03e8385087e) (w 0xd8404e8d8b1012 0x1e423784970066 0x1eec4f1814f0e3a 0xe400287250d7a)) (q (w 0xf60998011004a 0xf403c8497000d 0xf609980110072 0x23a42b0839701f9) (w 0x94392803d140a 0x1609980050022 0x1f6c56785ab0475 0x8ac13340118a7e)))) (q (q (q (w 0x96103896110c2 0xae412b8aa718b9 0x1404103896104c6 0xba201ec5010732) (w 0x940e583330dce 0x159410389611456 0xcb402b40258a02 0xb14125835c80af)) (q (w 0x2264f8866880f3 0x1002049c5c30065 0xee408d40cb8a7e 0xbcc4d3857d13ea) (w 0x35340fd8e6c819b 0xf2069cdd1116a 0x4628080110656 0xf1201ec34503b9))) (q (q (w 0xd1401740e3809e 0xf402783bb01cf 0x1bc41de8e14807b 0x7040c0809081d3) (w 0x3be0a587188123 0x3bc32e82730cc9 0xf4520829b0e32 0xca089c3450bd6)) (q (w 0xd142f581130cfa 0x12ec08c8cf68227 0xdc452080d50066 0x1f1401e8113068e) (w 0x464686412b868a 0x4ac37b87c5039e 0xf4089834706e2 0x25d46f2403d868a))))) (q (q (q (q (w 0x574378867f0266 0xd1c1b88a4104b2 0xf601e8125068a 0x309a089c4cf0df5) (w 0x244158412b835e 0x16fc13c85d301f6 0x9f41bb806c8123 0xd141ca85e5007a)) (q (w 0x4be1a3828881f7 0x39c1a28d291a1a 0x19fa073c03d01f6 0xd1464741439bca) (w 0x116c323415b81ce 0x11a440b866300d2 0xf41a3837108ca 0x44c0ad80e7068a))) (q (q (w 0x39e0ad83450de2 0x15ac12887cd0099 0x17402f80f31816 0x39c01e8a1b0d9e) (w 0xdc41a287c51482 0x3ec071403d868e 0xf61a287c5007a 0xf4092848701cd)) (q (w 0x1361a3870c807b 0x286c071c3450449 0x282073c03d1482 0x21b438680af0822) (w 0x38c06a896f068e 0x2860738a41007a 0x286c02e8a5b1815 0x290401e80e30142)))) (q (q (q (w 0xf402687128143 0x4bc38940e786ee 0xf405080e7009a 0x39e1768abe8143) (w 0x10d2048c0ff0121 0x7bc37b40fb82f6 0xa6433440ff868a 0x158c5b7874d01f6)) (q (w 0x5404841138c0a 0x1b3c30280d504f2 0x290407f81131436 0x2460f7870a802b) (w 0x28401e84dd002a 0x140c5dd831a802b 0x97c05283850227 0xdc4640812f85e6))) (q (q (w 0x541a280e1068e 0x81200ac03d0142 0xa643398a4107b2 0x1c043b087150ef2) (w 0x155c00a8605068a 0x432050c03d06e2 0x1dd413c88d7131a 0xdc430286010e26)) (q (w 0x1b8c1db410d8e1a 0x17402f81770ca2 0x25bc208813d0d12 0x38c1b880d515f2) (w 0x290401e80150142 0x23ac3fb8a5c82b7 0x29fc024853f1722 0x38c086815b0822)))))) (q (q (q (q (q (w 0x1bfa050c03d0142 0x5dc59240e3809e 0x1c4a086c411145a 0x284071875f0982) (w 0xd1400a803d0e1a 0xd1c00a80a1009e 0x28407f803c8143 0x3540168e1481ff)) (q (w 0x290407f80a1002a 0x8c4a580e6802b 0x1ec0c785e91952 0x21b42ab83bf0366) (w 0xf41a3800306e2 0x66a016c03d01c2 0xb41a383710aae 0x5416e8345007a))) (q (q (w 0x16840d9886c805b 0xf4016809f068e 0xb7401e80e1068e 0x126400b4015802a) (w 0x1d3a016c345002a 0xd1400b85c500da 0xa6a01ec01513c6 0xddc01e407b8b8a)) (q (w 0xd1418a8014807b 0x2861a283c6813f 0x81432b81570ce5 0x1d84080848f00d2) (w 0xf404f85570e2a 0xf61b8801513c6 0x278c1a2807b002d 0x1a0203dc01500d3)))) (q (q (q (w 0x55c0a9866519a2 0xd1c01e409f8c92 0xf45b7807a807b 0xf45b7802c80f7) (w 0x19740a88d6a805b 0x33c070c1ab0d02 0x113403d8015005a 0xd1400b85c516de)) (q (w 0x385401e801513c6 0x2410b830c805b 0x385413c85dd0b8a 0x7bc2e4805b126a) (w 0xd1400b813300d2 0x26016801513c6 0x1924340842306b5 0x3ec332815702a2))) (q (q (w 0xf406780a0807b 0x544f18009005a 0x27c132828a807b 0xf40488069829e) (w 0x2600a802d0012 0x1d3a016c2f30225 0x544f180170b8a 0xf61a383450ad6)) (q (w 0xf403dc119009d 0x16c381403d8012 0x278c00b85c506e2 0xd142b5803d002a) (w 0x4bc0274015868e 0xd1401e8015068e 0xd1411140098012 0xf62b086dc802b))))) (q (q (q (q (w 0x24a02dce4d1ab5 0x1752048c3450012 0x1bc2049c3dd068e 0x2d5a04fc3450672) (w 0x1c3a050c0cf03fa 0x61c0d9863500d6 0xdc40d384e1098e 0x1ae428c80a1068e)) (q (w 0x13f41a286f10b86 0x27c38881250e32 0x246bc87150122 0x2d6465a866480d7) (w 0xdc40d38c7716ee 0x1bc4035870b068e 0x1ae00483450e22 0x181a014caf90051))) (q (q (w 0x4cc0048345199a 0xd1c3c380148123 0x106c520409f8012 0x5600480148143) (w 0x32441a280910141 0x240814091868a 0x39e52d8cc88143 0x286c3ee80610725)) (q (w 0x3cc07a8b85092a 0xbc2030c0e70266 0x12144a080e78a52 0x24ec4ed838d0e76) (w 0x1f744048c8908da 0x4e207fc4950d7e 0x178c0488a4100c2 0x186050809f00d6)))) (q (q (q (w 0xd140308063074d 0x27c03585e30122 0x18451e861680c3 0x1ac04f85e30122) (w 0x8dc2498b5680c3 0xd142a7406b8822 0x4da048c0fb0266 0x4cc00480f31992)) (q (w 0x1ac04880150272 0x43c030401580c2 0x2864498e148123 0x40604880090e3e) (w 0x1bdc00a80e90df5 0x561a281010122 0x49403080090125 0x3ec2484093802a))) (q (q (w 0x3a600a812500c2 0xac67c80670015 0x34a429f804900ee 0x1841a2809101d2) (w 0x2e0498015024a 0x35da00ac0a10065 0x99424783ab0da2 0x1a42628acb0852)) (q (w 0x27c208804b0516 0x53c00481330206 0x2448a80150016 0x17740704015868a) (w 0x18600a81250016 0x53c0998a3d01fd 0x18400a81250016 0x1c2c297864880c3))))))) (q (q (q (q (q (q (w 0x203c43440678e22 0xdd4033813f0602 0x1845608b7d147a 0x4cc081834706e2) (w 0x5c4f180d50012 0x18600a83450016 0x2234691898d00b5 0x3ac1a38371034e)) (q (w 0x1846d0850f147a 0x5c4f180d50012 0x16e00a83450016 0x2e02d85c90015) (w 0x16c00580cf024d 0x2e00a81250012 0x24541a3803f0065 0x2c2b5800909a6))) (q (q (w 0x24540234015868a 0x2c00a8d9d068a 0x2c02340158012 0xa441a28915068a) (w 0x1c7a01fc00b0012 0xd14005805b8ad6 0x5dc085810c80c3 0x2403182710d96)) (q (w 0x541a2800b0ad6 0xfcc5654067807e 0x1044262840d0dc6 0x1a46ce822280d3) (w 0xd14005856b0012 0x1bc200ac015007e 0xdc462a806106d6 0xd140058009068e)))) (q (q (q (w 0x2600a817d00ce 0x2e004841d0d5d 0x18ea00ac5bb06e1 0x5c4304403f9366) (w 0x49438f40618a1a 0xcc0818d1880cf 0x246004806984e2 0x154c34e82710535)) (q (w 0x24e00486af0d56 0x1904520852f0fc9 0x27e00486ab196a 0x28f404f80ff0615) (w 0x9c404886a30126 0x2435786ab0aa6 0x1aac2a980688123 0xd1c00a40698012))) (q (q (w 0x24460680690d46 0x1acc35786ab09fa 0x1aac2a980470012 0x9c400483450d5e) (w 0x482034c349002b 0x10f2048c3bf0006 0x24e09282710012 0x5b404fc91d0d99)) (q (w 0x1a409282710126 0x2a1c26f8af680d3 0x2429e40938a7e 0x24c1a2856b04e2) (w 0x83436540a180d2 0x24c2b580a102da 0xb740348271068a 0xb34048406980d2))))) (q (q (q (q (w 0x153c2e94091877e 0x3860c785168143 0xdc2046c20f0119 0x83c13340e984a6) (w 0x3ee107835681d7 0x21b207fc20f0f0d 0x83c24f4101841e 0x44e1078b42821b)) (q (w 0xdc2090c3b106e1 0x22c1b84127863e 0x4be1078c5c8117 0x1ffa099c20f1821) (w 0x8a41b84137841e 0x4fe10787ca8273 0xdc2069c20f01a5 0x2f8c1b84151980a))) (q (q (w 0x55e4f9837082a7 0x17620adcba506e1 0x83c03a415d841e 0x57e10782be80eb) (w 0xdc2057c20f015d 0x83c0a64169847a 0x5b62198370829b 0x10ba0b8c20f0635)) (q (w 0x83c02b4175841e 0x5de563837080af 0xdc20bdc20f0511 0x83c0164135826a) (w 0xfe01f8370805b 0xdc20becb0306e1 0x4a45bd4027804e 0x4a404980148253)))) (q (q (q (w 0x2f84226800917c2 0xd1402d83490012 0x2e1a4800b002b 0x1343564129896e) (w 0x1a200ac0150012 0x2400a812916f6 0xdf400582dd0692 0x5ba004c3450012)) (q (w 0x1a4a005c33d0242 0x45c04540158c32 0x58c0dc86ae809b 0x14034c69f0d56) (w 0x93423b408b8012 0x24ec33c836501e2 0x1abc1af83230652 0x45c0058050822f))) (q (q (w 0x9c404585e71a32 0x144ac869f0d3a 0x1aaa005c2a10012 0xe8c02a408b8b6a) (w 0x21440b4828b145a 0x1a7c04586af0066 0x1f4212408b829e 0x362c081880901a2)) (q (w 0xd8468c8495079a 0x53c04586010243 0x1435582710016 0x138c028400b8012) (w 0x125408b80d30056 0x1a7403485e71a32 0x2c15089590d3e 0xf92034c009000a)))))) (q (q (q (q (q (w 0x1584034814f0242 0x1413886ab0016 0x1044026400b8012 0x1a65168490809b) (w 0x1c72045ce1d0015 0x48658e8cb5117e 0x224c467841100e9 0x22c38f814501fe)) (q (w 0x35a03ac00b0012 0x48433340d79baa 0x1c940d38001111a 0x3702090c2a10012) (w 0x48416481031642 0x32d413080008253 0xa84670824511fe 0x2c04581290242))) (q (q (w 0x18b4600412980ea 0x33c6de86b70862 0x4a429f806900a2 0x4a603a82a10012) (w 0x17740d58429011d 0xa54073408f83fa 0x10c42f88b37090a 0x10a41c28c890886)) (q (w 0x1254083880900fa 0x13f42d4407d8012 0x36846e081210592 0x484047814f00fa) (w 0x2c09480750116 0x36c438f400b8126 0x1db400a40758016 0x143c03e8107029e)))) (q (q (q (w 0x1c6415080751b56 0x2400286b30e5a 0x279c01940158016 0x1acc00a8271009a) (w 0xf9400480050016 0x136005876f04e2 0x134287806900a1 0x2e004800b002a)) (q (w 0x154c357401580ce 0x40c014804d8d56 0xa84000877f1af2 0x201a014c0151c3a) (w 0x11a44b481df1416 0xa40a7809e80cf 0xa6005812504e2 0x1a61b18df312d1))) (q (q (w 0x2c09281e50051 0x694003402984e2 0x25a203ac169000f 0x296c000407d897e) (w 0x1e00380388117 0x15ea049c97915ed 0x150420383b50272 0x12c4b4409f92d2)) (q (w 0x2f3a025c00b0052 0x3a467383230b5a 0x29640ea8b01060e 0x1dc052853f116a) (w 0x49400a8dd304f2 0xf7402580290016 0x2c0928271053a 0x23cc06540158096))))) (q (q (q (q (w 0x2c01480150097 0x5670e869c8017 0x10a014ce1d0d3d 0x37b2021c3bf02fa) (w 0x1a9c215800119a2 0xa8400082710086 0x36bc17c86788087 0xcc41280430122)) (q (w 0x9c434e869f0bce 0x10e004800b003a 0x10a03bc2cd0089 0x186433c40439c3a) (w 0x12ac0bb84208197 0x35ca065c0cb0092 0x53c02a842302ae 0x154516803080ab))) (q (q (w 0x7c434e869f0196 0x2c00e82a10d66 0xc670e80430012 0x9c435785e70d21) (w 0x1c1c52b87148087 0x15600480310e32 0xc413883250e51 0x9f2065c0550012)) (q (w 0xb242ee835d0426 0xe9406580550062 0x1542ee803104e2 0x1c1c124829a80ab) (w 0x74018804304e2 0x3ba00ec0090016 0x10e01887150aae 0x190c4228065076d)))) (q (q (q (w 0xa6c2ab8b6f029e 0xc4138808f0086 0x7625b801d00aa 0x74018c07b0015) (w 0x17cc3178174803b 0x10e2a2849d0772 0x262a02ac509137d 0x264409988df02a6)) (q (w 0x1964b48545094e 0x56c58781e70219 0x237a047c0650332 0x1f400e40198032) (w 0x32e4b4801c80fb 0x167400085bf0351 0x32c25385450bda 0x2c04784c700fa))) (q (q (w 0xc400e81250542 0x19c4059868c8017 0x2c175827c803b 0xbac2df872a8063) (w 0x1544393407d8016 0x14c01f408f8e52 0x3344338403f8006 0x21c391803f0aa2)) (q (w 0x6fc0008bfb15f2 0x1f419582a1109e 0xc4047822f0c16 0xfe70e80090016) (w 0x182c42780750009 0xfc0188e1d0012 0x404019403f8016 0x2c2df82eb007e)))))))) (q (q (q (q (q (q (q (w 0x18414a82fe807f 0xfc00582a10a1a 0x24002801480a7 0x1d600480fa802b) (w 0xa2023c2a1008d 0x472014c009000a 0x15ac00480051c3a 0xf3a03ec2a10016)) (q (w 0x19ec5118c25015a 0x82c2e284d31c3a 0x2b0c09383c0810f 0x25240438b3702fe) (w 0x12d42e283d707a2 0x25a400087f713b6 0xd8c70e846508d2 0x242b5807d00a6))) (q (q (w 0xfe01f800b0542 0x11a029c00918f5 0x9c4005803f0202 0x11e1658b94807f) (w 0x1c9c04e81f30051 0xa613880090016 0x30042a484290141 0xa401888530822)) (q (w 0x256400a800b007e 0x2400286b30542 0x1a9c42984ac802b 0x540a783cd041a) (w 0xfc00480050d66 0x9a00ace1d0016 0xa7c17185490886 0x4d45c988c71802)))) (q (q (q (w 0x16646ef841101da 0x1244ac86b30066 0xa41388009000a 0xa84005856b002a) (w 0x52a013ce1d007e 0x53c359820d0b32 0x542b580271c3a 0x24002800b0542)) (q (w 0x340c1774015807e 0x24002800b0d5a 0x16a013c01504e2 0x72018c2a10016) (w 0x1c4c1068b1d02ca 0xa4018855d1902 0xfc0058027002a 0xa5425a8968802b))) (q (q (w 0x220200ec50d00c2 0x13c4097815f038a 0x39a433840278a02 0x30a42348d930002) (w 0xc40ce8d9d0ab2 0x5401f800b0542 0x2c15084d3003a 0x5401f8e2f002a)) (q (w 0x560b2810a8017 0x1aac34e804d047d 0x1a6a014c009000a 0x24002800b1c6a) (w 0x5a01fce1d0063 0x494111404d9c6a 0x2c22b8009000a 0x16e71a800b0676))))) (q (q (q (q (w 0x18c0488395009d 0x18670e800b00b6 0x5fa03ec00b0729 0x293423483d1024e) (w 0x119448e87f70802 0x18c34d800500fa 0x387400580610012 0x27c00240619c6a)) (q (w 0x2c03080090d36 0x159c37840879c3a 0x7400586fd0dfe 0x21c2698009000a) (w 0x9200ec00b0676 0x1a6c002816d0822 0x7400580610012 0x7671a8e1d00fa))) (q (q (w 0x10c6d984290cc5 0x1f1c34d82771a52 0x1bcc00b87010e0a 0x3fc00480050016) (w 0x33640824025803a 0x2400286af0d3e 0x10e009801d06a6 0x343413b4025804a)) (q (w 0x3fc004800b0f8e 0x960218025003a 0x1a6c66c86450d55 0x24002801d0016) (w 0x1bf42b0809a8087 0x3432030c01d0016 0x1840058d290102 0x960218353004a)))) (q (q (q (w 0x1a6a021c3e50d55 0x945bd800b017a 0x4143578009000a 0x1a7c34d801317ca) (w 0x14005801d0d66 0x207c01940618012 0x157434d80130103 0x2c00e80610d5a)) (q (w 0x1ab2009c009000a 0x2fc394406185de 0x5ec07140878012 0x74005851900fa) (w 0x15c437f4025804a 0x7400586f1004a 0x1c12012c01306a6 0x51c012407d86a6))) (q (q (w 0x4e009800b00fa 0x4a012c0750039 0x37c046407d889a 0xefc02288170502) (w 0x16f41c140458006 0x23e00e80131482 0x3fc00981250411 0x1a40094091803a)) (q (w 0x49404340918122 0x4c52085bd004a 0x6b461882bc810f 0x2a540328c3d19be) (w 0x2ec31d828f0786 0x1fdc00c8087011e 0x2442328025006e 0xefc03b40198026)))))) (q (q (q (q (q (w 0x1960098025006e 0x2440328019009d 0x63c0c682a68033 0xd8c01b8003022a) (w 0x139c489840c80cb 0xacc4c085650416 0x194304801b082e 0x80200dc3631626)) (q (w 0x640808013024a 0x134c25e4077803a 0xd2043c363086e 0x26b405b820b187a) (w 0x6c07686030042 0x10dc03281e1010e 0x8609280c08037 0x9400980770035))) (q (q (w 0xf7404980198032 0xd662a807c8037 0x2dcc27782b50bad 0x140403585910656) (w 0x1de58a8af680cb 0x81c3d78c9f0be9 0x2dcc4d38c270a96 0x2c9c37380770656)) (q (w 0x1962808aa700ca 0xd203ec09501d5 0x1942d1801d0036 0x6e00c8013004a) (w 0x8201ac10f0031 0x7401a8c551852 0x15a010c0190026 0x6b4589808d1c86)))) (q (q (q (w 0x2a404a898305c2 0x25a41e882d70572 0x117c2d284690dce 0x39ac23286b512c2) (w 0x2400d80210a02 0x4c00e8025006e 0x2400380190822 0x158411140198026)) (q (w 0x49400e800b0dfa 0x6e00c83530026 0x18c33f824506f5 0x1bcc37887010043) (w 0x74012c00b0012 0xe5200ec01906a6 0x233201ac00b06a6 0x6c232801d08be))) (q (q (w 0x2c00c842d0026 0x1aca00cc2310027 0x9402d401b8b6a 0x168c00c8028803b) (w 0x1edc65a81e88033 0x1abc27e8245022e 0x1aac34e869f0d46 0x4c00480050d66)) (q (w 0x1dfc226801900b6 0x1466c40258026 0x170452040378012 0x290419186b080af) (w 0x230424b80090a3a 0x16c00c8025006e 0x15e02b871080cb 0x532043c5df1481))))) (q (q (q (q (w 0x240438ac116fa 0x16c00c80250bfe 0x1a4200cc0650026 0x2400286af1a32) (w 0x4c029402580b6 0x1dfc226802480a7 0x15c012c0190026 0xd4c00c802501b2)) (q (w 0x2c0c14019803a 0xfc0928e350026 0x34a433e8118803b 0x1c0428f81050dfe) (w 0x2c00486f30de2 0x4c00e8b6f0032 0x179c5bd8d02804b 0x24002803300af))) (q (q (w 0x4c00e8b6f06a6 0x2dbc2268019004a 0x207c00ec013003a 0x1bc2012c009000a) (w 0x2c00486f30042 0x148401f802506a6 0x2902010c00b004a 0x18c33f8ac1003e)) (q (w 0x7e00586470de2 0x1bec65a8c4b099d 0x3d45a48647003e 0x18c37b869b0cfe) (w 0x2c00486f30de2 0x186c320401f8026 0x7e71a801e804b 0x18c34d89750285)))) (q (q (q (w 0xfe009800b0de2 0x13a02dc1610039 0x1e8c3414065819a 0x24383869f0cce) (w 0xc8c28e40879982 0x119440b8087011b 0x7c52088c11582 0x1932043c05b0042)) (q (w 0x23e00986691a82 0x1154699861b0c79 0x4fc0098b7d011e 0x21c1ef8b7d08d2) (w 0x7430280130012 0xfc02d80651482 0x7600c8021003e 0x119466087f70119))) (q (q (w 0x16c010801d00a6 0x23045c3401d803e 0x343c137813b0cae 0x8400c805b00ca) (w 0x24394800b0e02 0x7c4ef86af0e92 0x5aa00ec013003a 0x7e22f8465102e)) (q (w 0x117c23287f702d5 0x9ba01fc01d0042 0x191c2c780538fea 0x2c00486f30dee) (w 0x6470e803f0026 0xd4c010805b003a 0x14c3234019803a 0x2c00486f30dee))))))) (q (q (q (q (q (q (w 0x13400c401d8026 0x346400d40218016 0x4c412801901a2 0xa400480050d56) (w 0x1a8c5be80248037 0x278c61b80210036 0x2400280130032 0x209414d8b7a8037)) (q (w 0x207c06e80130d3a 0x4c0048005104a 0x6400b83530036 0x146dc401b8016) (w 0x2c00c80170012 0x2304521401b8036 0x2423481de8043 0x2401080190036))) (q (q (w 0x10b200dc0190036 0x6600c801b0016 0x6e211835b0615 0x128406980c709c5) (w 0xcc2f38d191a06 0x6442880371c6a 0x14009800b0d36 0x158c04040218012)) (q (w 0x1a8c01080570062 0x860098009000a 0xc451687b70b35 0x84320869f0032) (w 0x1a8a010c009000a 0x4c004800500b2 0x34640288d02804b 0x2400280210032)))) (q (q (q (w 0xc42b180370066 0x4c00480050d46 0x15c40f80248043 0xc40108009000a) (w 0x6451681848043 0x8400480050d3e 0x77c00d8806804b 0x8440f8019004a)) (q (w 0x1435180310ac6 0x10e2002c0130012 0x6e71a80130016 0x12010c4690009) (w 0x6e00d8025889a 0x6e00d8e351229 0x942e087fb0e49 0x8400d80131126))) (q (q (w 0x14c200dc0091482 0x494009801b10a2 0x1e54195401b800a 0x142808013124a) (w 0x18a010c0190036 0x7440bf82b90b4a 0x1404005800902a2 0xf6c05484690f62)) (q (w 0x117c31689690d6a 0xaf2004c0050032 0x70c0e6832d1aba 0x169416c82b9195e) (w 0x2ea44df800900ea 0x4c010845f0f62 0x6400d80050a02 0x12004ce1d000b))))) (q (q (q (q (w 0x954002401b806a 0x8600580130dee 0x20c01984911a19 0x8400280190f8a) (w 0x34a401740258016 0xd4c0058021004a 0x112c1114025800a 0x49400f8e1d003a)) (q (w 0x9400280210036 0x6c025401f8032 0x323200dc019004a 0x2400e88cf091e) (w 0x3e400d86ff075e 0x5433f801f0df6 0x4c00586f10dee 0xd4c01280050032))) (q (q (w 0x2617a8005800a 0x12005c3430009 0xcc4002401384fe 0x660f68004802b) (w 0x1200dc2870009 0x444002401d823e 0x861908004803f 0x12012c3350009)) (q (w 0x387c00240298696 0xc61a78004805f 0x1201ac30f0009 0xc6400240378622) (w 0x12e5578004807f 0x12026caab0009 0xc5c0024051955a 0x26004803a80a7)))) (q (q (q (w 0x1201dc56f0009 0x356400240578b2a 0x16e18e800480b3 0x12032cba30009) (w 0x67c00240759312 0x20e50b80048103 0x12043ca0d0009 0x113c002408d946e)) (q (w 0x2460518004811f 0x12049c0db0009 0x6dc002409b8326 0x1a6c670869e800b) (w 0x198447180b4813b 0x27604e86b2813f 0x17cc1e48abd12a5 0x7400f89411276))) (q (q (w 0x35c396401d892a 0x1bcc3da87208143 0x33ac07f86d28147 0x2b60f2802e8153) (w 0xdc51a83091275 0x33ac01780ff001a 0x2b667580ac8167 0x1b5410f82a90375)) (q (w 0x3fc36e40b7848a 0x2ddc65a86668177 0x69c45f802f0de6 0x1a7c39286f30e3a) (w 0x2c05d80cf16aa 0x2f61ee80b3005e 0x1d3205fca57005d 0x2fe05f8c6718ee)))))) (q (q (q (q (q (w 0xbc12283dd16aa 0x2f405980bb019e 0x2f44e48395005e 0x10ea05ec02f0016) (w 0x1abc38080c193be 0x2ec0678b55017a 0x2a4059802f07ba 0xdcc3ee40a9805e)) (q (w 0x33ac054800d029e 0x22054c02f01fe 0x199a004c1f90c42 0x4f440b80c9044e) (w 0x302c1df805d0916 0x10ea059c06d019e 0x1a7c05480b3171a 0x2ce017800b0de6))) (q (q (w 0x2ee01782450551 0x1d6440b82270cdd 0x302c1df805d0916 0x2ec05b806d019e) (w 0x2cc05480ff03aa 0xba05bc02f015a 0x1c404440bb8442 0x33c49883130176)) (q (w 0x226017824500da 0x1c459082a50279 0x2dc5aa80891892 0x33c05480ff07ba) (w 0xbc05680b300da 0x27c432f4089872a 0x24c405bcb21058e 0x2cc044869b005e)))) (q (q (q (w 0x2a405680cf00da 0xefc5af8ca88113 0x640c580c1019e 0x33c05587010d5e) (w 0x22401780ff015a 0x2d540da87488033 0x2b406789310032 0x1c0435780a907ba)) (q (w 0x2c0448729005e 0xbc07f8ceb0da6 0x6600580a900ce 0x1bf2044c7d30cdd) (w 0x32406240a987ca 0x2d5c3ae813d162e 0x15841ee8893132a 0x31bc00040ab805e))) (q (q (w 0x1c9416480ab0432 0xbc36e85610ede 0xbc021800b0032 0x33ac01780a919d6) (w 0x2ce675802f099a 0x194a05dc3e5005d 0x1c402f87451246 0xbc05d8c610876)) (q (w 0x64059807519d6 0x33ac017804307ba 0x2a4675802f099a 0xba059cceb005e) (w 0x564062403d807a 0xf4005872502aa 0xbc02180b30032 0x39457b403d99d6))))) (q (q (q (q (w 0x6401e83dd00da 0xf6040866e8033 0x86c02f81790ca5 0x10e01785fd0cde) (w 0x224c02182190875 0xcc39286ab005e 0x222021c00b19d6 0x224c10a899513e2)) (q (w 0x10c019802f07ba 0x10e35580ad19d6 0x3242fe82110279 0x7544c889f10cde) (w 0x1aac1ee802f0086 0x1dba021c00b0e4a 0x2c392804319c2 0xcc10a80aa8087))) (q (q (w 0x2b4675802f0086 0x33ac01783e50d56 0x10e675802f0152 0x206675802f099a) (w 0xf2044c93115ed 0xf600587250eb2 0x1dbc0058a570e49 0xf63b5802f007a)) (q (w 0x1740388c0b0e89 0x22401e40a9805e 0x22d201ec6ab0152 0x226036802f05ce) (w 0xbc0d386010441 0xc4c65a86688153 0x2c32687490e3a 0x174038805f1816)))) (q (q (q (w 0xbc03680cf0152 0x256424a80508153 0x1abc005869f1642 0xf401780890152) (w 0x6404080cf00da 0x54736403d87ba 0x302c1f7405180da 0x2c21d805d00e2)) (q (w 0x204067806d00a2 0xf411c802f0032 0x2c736827480a3 0xf411c8051002a) (w 0x2040368019005e 0x202437c403d872a 0x53c00c801506e6 0x2060568051807a))) (q (q (w 0x2b9446f852d0041 0x33c1b9848b002a 0x1b4c01e80190102 0x33ac017805101fe) (w 0x722010c08b0033 0x22d429f87e1007e 0x1b540048cc0807b 0x2c84160824500f2)) (q (w 0xcc067803d0d5e 0x15840d3800b0d3e 0x8434a86a90d56 0x6467583dd005e) (w 0x104c0ff40098a32 0x4ec02e8975127a 0x2434d8043019e 0x1cc00c80f3005e))))))))) (q (q (q (q (q (q (q (w 0x96a004c02f19d6 0x320405787270bfa 0xbc04b855d042a 0x16fc030843b0016) (w 0x19fa00cc06d005e 0xf637d8021962e 0x39d200cc0190729 0x64005869f02c6)) (q (w 0x2c34f89cf007f 0x12c05b4043805e 0x1abc1b780cf0086 0x64005869f007e) (w 0x1e5c022403f805e 0xc12022c00d0087 0x12e01783550016 0x6402581d7019d))) (q (q (w 0xe1401b8bf28097 0x3ac2d586390742 0x2f0c35a8011159e 0x12429f804b004e) (w 0x2400c800b005e 0x9e21d803e8023 0x1c45c683ef052d 0x4401f800b004e)) (q (w 0x2c40174037805e 0x12fc4f889d48097 0x2e344ef804b019e 0x4401b802700e2) (w 0xfc00c800b005e 0x155c02e80448023 0x2c0178729027a 0x12fc228403780ee)))) (q (q (q (w 0x17f416f4045819e 0xdbc0a0827d042a 0x1dc01b80450876 0x64017800101aa) (w 0x4401f85bf0012 0x1740218084806f 0xbc39485571436 0x1a0a022c00b0e5a)) (q (w 0x28c31b82e5008e 0x1ac09e805f0c96 0xbc02280490a7e 0x4400480190016) (w 0xfc00080d5006e 0x33c1b78166808b 0xbc013805d0086 0xfc2df80090032))) (q (q (w 0x9e02280370022 0xe1400a85af179d 0x1e4c31b82e51832 0x17c0b1853f0cb6) (w 0x9c0248a1b00ba 0x4401b8001008a 0x2400c802f007e 0x1fc0174009872a)) (q (w 0x2601480088023 0x2200ac3c300b1 0x201a00cc00b00ce 0x53c00581d90106) (w 0x6600c80278012 0x244f185bd001a 0x9a01bc02f16de 0xba013c00900ce))))) (q (q (q (q (w 0x33c4f185bd043a 0xfe00580090032 0x3401f8359004d 0xfc1ac81950ac6) (w 0x278c2de802f006e 0x8cc4f1400d8012 0x1ca40ac80a6806f 0x6401780370aae)) (q (w 0x660058009001a 0xe6c25c84750291 0x35cc228848f092e 0x1c26288070d7e) (w 0x53c07e84150172 0x3400c800913c6 0x9c06740078016 0x278c2de8010801b))) (q (q (w 0x1e003800d0012 0x28b40ef804105ed 0x2c00480070072 0x2603480078062) (w 0x1c72006c00700f5 0x199c34f86f316ee 0x21c16180f08023 0x66003803903be)) (q (w 0x9e33482c70ded 0x241a01bc137005d 0x1540b885390a0e 0x13c179802f0812) (w 0x145f3403f800e 0x1c5bd802f006e 0x125c049811a806f 0x106003804f0072)))) (q (q (q (w 0x141422080131301 0x2940168523070a 0x6c4020803700ea 0xbcc2a7804f007e) (w 0x1a6a009c007005e 0xba016c65f058e 0x1c40e940118022 0x220c4de4037805e)) (q (w 0xbc01b86f71892 0x153c157403f8026 0x1a6c68a86ab034e 0xfe009802f007e) (w 0xfc013854f0009 0x4401f802d0022 0x2844538c868023 0x153c48a88c10362))) (q (q (w 0x278c01c801703be 0xa401780130022 0x4e02d81308023 0x5e2e289750279) (w 0x1222016c0370e39 0x125400e89370246 0x9c33580991696 0x3204003802d000a)) (q (w 0x153c000802f0022 0xbc000854f002e 0x77c4608018800b 0x1600280178072) (w 0x2d424a805b1275 0x226c19180330132 0x2b243578bcd0d66 0xbc64080070002)))))) (q (q (q (q (q (w 0x5c409869b0cbe 0xa400880050d3e 0x4ac08940058062 0x1944fd838b14f6) (w 0xbc179853b0882 0x2232008c0070052 0x1c043398779169e 0x26041c882028033)) (q (w 0xec00a80650036 0x4600382f30022 0x1bcc39288970e59 0x6c459080158cce) (w 0x1743e6401b8002 0x42450d8657070e 0x1c04339877918f2 0x2400a801b0d5e))) (q (q (w 0xa401780010a9e 0x1242004c0050022 0x26002800900ee 0x204a008c0350969) (w 0xb5c019805d027a 0x276c00883d100de 0xd8c21b846512d2 0xa42a780010b8e)) (q (w 0x240178101000e 0x8c0704011800a 0x27dc0ae83fb00ae 0x11b41bf838b125a) (w 0x440f0843701da 0x240028007005e 0x4400d8018802b 0xa4000802f002a)))) (q (q (q (w 0x1f200acbcd0023 0xe2c43587a9039a 0xd417140198702 0x11b464484430be2) (w 0x834076808f0032 0x1c017801503c2 0x6600880050012 0x7c33d812d0119)) (q (w 0x2540bf84ff004a 0xe3c02b839b07f6 0x1254565846d011e 0xf8410684d300a6) (w 0x14003800903c2 0x6e00880150032 0xbc62a81bd08f1 0x30fc0848d06803b))) (q (q (w 0x1984598401f8cd6 0xe1c00e801f0e0a 0x540f0801b1b9a 0x4400c8c55122a) (w 0xa401780090002 0xc400b8007000a 0xe7c01740058016 0x4612280be8013)) (q (w 0xba00ac4690009 0x3ac43140178b3e 0x1c017853f0056 0x660068005196a) (w 0x2601780110011 0x1bda008c00d0205 0x1bf432387011b06 0x640088b7d0012))))) (q (q (q (q (w 0x4026800d002e 0x140178cb5092a 0x12400c400d802a 0x1c7465a88bf0023) (w 0x1c940d38015000a 0x1bcc003800d009e 0x17c5f84017805e 0xbc65a864b19a2)) (q (w 0x343908017000a 0x40088008802f 0x54003800d009e 0x25d40104009802e) (w 0xbc00486fb00c6 0xd9c31f4009801a 0x196a008ce170ca2 0x2704214401994ae))) (q (q (w 0x1c02780050826 0x17c00c81408037 0x24017801b027a 0x35400a800d002e) (w 0x5e400840178002 0x406a8017145a 0x240068005005e 0x191c49e8d1e8013)) (q (w 0x19fc0178005196a 0x3400486fb00c6 0x90c00a809c8013 0x1465a800d8c82) (w 0xa401780090d3e 0x53c04d80388013 0x2600280090023 0x10ea00bc02f0e2e)))) (q (q (q (w 0xbc379864b00be 0x4a00cc005196a 0x24416d8007092a 0x3dc20540138012) (w 0x1984061800101aa 0xbc00c8013013e 0x4e0028cb50012 0x6600281730135)) (q (w 0x132c35940138026 0x1a6c65a8641002a 0x1401780130d3e 0x17c439800e8027) (w 0x4f400181e100ba 0x2401780d5002e 0x15c0028cb50026 0x1f140008007092a))) (q (q (w 0xbbc37f4003802a 0x2401787c50006 0x1c82001c0150026 0xbc325868318c6) (w 0xc00c8005196a 0x4f4057866a800f 0xbc00087c501aa 0x1465a80130012)) (q (w 0xf2000c007002a 0xbc0018001127a 0x600c8005196a 0x462a80150525) (w 0x60098009005e 0x32d4000800d0d3d 0x140088005005e 0x580310052))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h95 h97 h107 h108 h112 h114 h126 h136
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1109 82),Z2018,(R u63 Z3238 63)⟩,⟨Z341,Z1271,Z2311,Z3945⟩,⟨Z633,Z1466,Z2678,Z4046⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),Z2912,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1154 u31 31) u151 151),Z2056,Z3498⟩,⟨Z406,Z1341,(R u126 Z2365 126),Z3967⟩,⟨Z665,(R Z1498 u125 125),(R Z2721 u181 181),Z4069⟩,⟨Z917,(R u108 (R u98 Z1836 98) 108),(R u126 Z2992 126),Z917⟩⟩,⟨⟨(R u65 Z225 65),Z1189,(R u34 Z2125 34),Z3897⟩,⟨(R Z509 u66 66),Z1395,(R u112 Z2476 112),Z3991⟩,⟨Z752,Z1547,Z2782,Z4104⟩,⟨(R u18 Z972 18),Z1893,(R u63 Z3035 63),(R u18 Z972 18)⟩⟩,⟨⟨Z309,Z1226,(R u112 (R u108 Z2262 108) 112),Z3922⟩,⟨Z555,Z1429,(R Z2616 u179 179),Z4022⟩,⟨Z791,(R (R Z1630 u31 31) u160 160),(R u63 Z2824 63),Z4129⟩,⟨Z1053,Z1955,(R u63 Z3139 63),Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1119 82),Z2041,(R u63 Z3244 63)⟩,⟨Z345,Z1282,(R (R Z2325 u111 111) u125 125),Z3951⟩,⟨Z650,(R (R Z1470 u31 31) u157 157),Z2682,Z4051⟩,⟨(R u82 (R u65 Z859 65) 82),Z1763,(R Z2935 u185 185),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1158,Z2065,Z3560⟩,⟨(R u65 Z440 65),Z1351,(R u112 Z2370 112),Z3973⟩,⟨Z719,Z1503,Z2732,Z4075⟩,⟨Z940,(R u98 Z1841 98),(R u126 Z2998 126),Z940⟩⟩,⟨⟨(R u65 Z233 65),Z1197,(R u98 Z2152 98),Z3902⟩,⟨Z518,Z1401,Z2499,(R Z3996 u107 107)⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1589 95) 127),(R u126 Z2793 126),Z4110⟩,⟨(R u82 Z1000 82),(R Z1901 u97 97),(R (R Z3092 u44 44) u188 188),(R u82 Z1000 82)⟩⟩,⟨⟨Z316,Z1230,(R u112 (R u108 Z2268 108) 112),Z3928⟩,⟨(R Z563 u107 107),Z1438,Z2624,Z4029⟩,⟨(R u112 Z810 112),(R u95 Z1635 95),(R Z2880 u184 184),Z4153⟩,⟨Z1064,(R Z1982 u167 167),(R u126 Z3222 126),Z1064⟩⟩⟩,⟨⟨⟨Z88,Z1132,(R u112 Z2045 112),(R u63 Z3273 63)⟩,⟨Z349,Z1287,(R u112 Z2356 112),Z3958⟩,⟨Z654,(R u95 Z1475 95),Z2692,Z4059⟩,⟨(R u18 (R Z900 u2 2) 18),Z1791,Z2948,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z175,(R u95 Z1166 95),Z2096,Z3756⟩,⟨(R u65 Z447 65),(R (R Z1367 u31 31) u155 155),(R u63 Z2394 63),Z3978⟩,⟨Z723,(R u126 Z1533 126),(R (R Z2747 u119 119) u125 125),(R Z4081 u107 107)⟩,⟨Z961,Z1867,(R Z3015 u114 114),Z961⟩⟩,⟨⟨Z287,Z1214,(R u98 Z2160 98),Z3908⟩,⟨Z525,Z1407,Z2525,Z4010⟩,⟨Z778,(R u127 (R u95 Z1597 95) 127),(R u63 Z2808 63),(R Z4116 u107 107)⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R u108 Z3111 108),(R u82 Z1012 82)⟩⟩,⟨⟨Z320,Z1234,Z2295,Z3935⟩,⟨Z612,Z1444,(R (R Z2642 u119 119) u123 123),Z4034⟩,⟨Z815,Z1646,Z2897,Z4158⟩,⟨Z1072,Z1988,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z1072⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1148,(R u112 Z2052 112),Z3328⟩,⟨Z402,(R u82 Z1325 82),(R u126 Z2361 126),Z3963⟩,⟨Z659,Z1481,Z2700,Z4063⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R Z2963 u125 125),(R u82 Z906 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1182,(R (R Z2112 u97 97) u107 107),Z3849⟩,⟨Z455,(R u95 Z1379 95),(R u63 Z2401 63),Z3985⟩,⟨(R (R Z747 u31 31) u143 143),(R u126 Z1541 126),(R Z2751 u125 125),Z4095⟩,⟨Z966,Z1886,(R u63 Z3025 63),Z966⟩⟩,⟨⟨(R Z296 u66 66),Z1222,(R (R Z2193 u44 44) u171 171),Z3915⟩,⟨Z541,Z1424,(R u34 (R u18 Z2551 18) 34),Z4017⟩,⟨Z783,Z1606,(R u63 Z2817 63),(R Z4121 u107 107)⟩,⟨Z1037,(R u98 Z1944 98),(R u63 Z3135 63),Z1037⟩⟩,⟨⟨Z333,Z1248,(R Z2300 u173 173),Z3940⟩,⟨Z628,Z1454,(R (R Z2646 u119 119) u123 123),(R Z4039 u107 107)⟩,⟨(R u112 Z821 112),(R u34 (R u1 Z1668 1) 34),(R (R Z2907 u119 119) u128 128),Z4163⟩,⟨(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),(R u63 Z3233 63),(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1113 82),Z2021,(R u63 Z3239 63)⟩,⟨Z342,Z1274,Z2320,Z3946⟩,⟨Z634,Z1467,Z2679,Z4047⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),Z2919,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1155 u31 31) u151 151),(R u112 Z2057 112),Z3505⟩,⟨(R u1 Z420 1),Z1344,(R u126 (R u112 Z2367 112) 126),Z3969⟩,⟨Z670,Z1500,(R Z2722 u181 181),Z4071⟩,⟨Z922,(R u98 Z1837 98),Z2994,Z922⟩⟩,⟨⟨(R u65 Z227 65),Z1190,(R u108 (R u98 Z2145 98) 108),Z3899⟩,⟨(R Z510 u66 66),Z1398,(R u112 (R u108 Z2479 108) 112),Z3993⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1583 95) 127),Z2783,Z4106⟩,⟨(R u82 Z997 82),Z1894,(R u63 Z3036 63),(R u82 Z997 82)⟩⟩,⟨⟨Z310,Z1227,(R u108 Z2265 108),Z3923⟩,⟨(R Z560 u107 107),Z1430,(R Z2619 u179 179),(R Z4023 u107 107)⟩,⟨Z794,(R (R Z1631 u31 31) u160 160),(R u63 Z2826 63),Z4130⟩,⟨Z1057,Z1958,(R u63 Z3140 63),Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1120 82),(R u112 Z2042 112),(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨Z346,Z1283,(R (R Z2326 u111 111) u125 125),Z3955⟩,⟨Z651,(R (R Z1471 u31 31) u157 157),Z2683,Z4053⟩,⟨(R u82 (R u65 Z862 65) 82),Z1778,(R Z2938 u185 185),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u95 Z1160 95),Z2076,Z3613⟩,⟨(R u65 Z441 65),(R (R Z1363 u31 31) u155 155),(R u126 (R u112 Z2371 112) 126),Z3975⟩,⟨Z720,Z1506,Z2733,Z4076⟩,⟨Z950,Z1852,(R u126 Z3003 126),Z950⟩⟩,⟨⟨(R u65 Z237 65),Z1200,(R u108 (R u98 Z2154 98) 108),Z3903⟩,⟨Z519,Z1402,Z2511,Z3998⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1592 95) 127),(R u126 Z2794 126),Z4111⟩,⟨(R u82 Z1007 82),(R Z1903 u97 97),(R Z3093 u188 188),(R u82 Z1007 82)⟩⟩,⟨⟨Z317,Z1231,(R u108 Z2269 108),(R Z3929 u107 107)⟩,⟨(R Z564 u107 107),Z1439,Z2630,Z4030⟩,⟨(R u112 Z812 112),(R u95 Z1637 95),(R Z2881 u184 184),Z4154⟩,⟨Z1065,(R Z1983 u167 167),(R u126 Z3223 126),Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1136,(R u112 Z2046 112),Z3317⟩,⟨Z353,(R u82 Z1316 82),(R u112 Z2357 112),Z3959⟩,⟨Z656,(R u95 Z1476 95),(R Z2696 u114 114),Z4060⟩,⟨(R u82 Z901 82),(R (R Z1794 u97 97) u107 107),(R (R Z2959 u123 123) u125 125),(R u82 Z901 82)⟩⟩,⟨⟨Z186,(R u95 Z1169 95),Z2097,Z3765⟩,⟨(R u65 Z449 65),(R u95 Z1368 95),(R u63 Z2396 63),Z3979⟩,⟨Z724,(R u126 Z1535 126),(R (R Z2748 u119 119) u125 125),Z4083⟩,⟨Z962,Z1880,(R u63 Z3019 63),Z962⟩⟩,⟨⟨Z288,Z1215,(R u98 Z2163 98),Z3912⟩,⟨Z529,Z1412,(R (R Z2537 u97 97) u114 114),Z4011⟩,⟨Z779,(R u127 (R u95 Z1598 95) 127),(R u63 Z2811 63),(R Z4118 u107 107)⟩,⟨Z1021,(R u98 Z1938 98),Z3112,Z1021⟩⟩,⟨⟨Z330,Z1235,Z2296,Z3936⟩,⟨Z618,Z1446,(R Z2643 u119 119),Z4035⟩,⟨(R u112 Z816 112),(R Z1658 u128 128),Z2898,Z4159⟩,⟨Z1074,Z1997,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1150 u31 31) u151 151),Z2053,Z3488⟩,⟨Z403,(R u82 Z1329 82),Z2362,Z3964⟩,⟨Z660,(R u95 Z1484 95),Z2708,Z4065⟩,⟨(R u82 Z907 82),(R u108 (R u98 Z1827 98) 108),(R (R Z2964 u123 123) u125 125),(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1184,(R (R Z2114 u97 97) u107 107),Z3866⟩,⟨Z486,(R u95 Z1384 95),(R u63 Z2402 63),Z3986⟩,⟨(R (R Z748 u31 31) u143 143),(R u126 Z1542 126),(R (R Z2752 u119 119) u125 125),Z4097⟩,⟨Z967,Z1887,(R u63 Z3029 63),Z967⟩⟩,⟨⟨(R Z298 u66 66),Z1223,(R (R Z2195 u44 44) u171 171),Z3916⟩,⟨Z543,Z1426,(R u34 (R u18 Z2561 18) 34),Z4018⟩,⟨Z785,(R (R Z1627 u31 31) u160 160),(R u63 Z2820 63),(R Z4122 u107 107)⟩,⟨Z1038,(R u98 Z1948 98),(R u63 Z3136 63),Z1038⟩⟩,⟨⟨Z335,Z1259,(R Z2302 u173 173),Z3942⟩,⟨Z630,Z1456,Z2647,Z4040⟩,⟨(R u112 Z822 112),(R u34 (R u1 Z1669 1) 34),(R (R Z2909 u119 119) u128 128),Z4165⟩,⟨(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3234 63),(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1114 82),(R u112 Z2039 112),(R u63 Z3241 63)⟩,⟨Z343,Z1277,(R (R Z2323 u111 111) u125 125),Z3949⟩,⟨Z647,(R (R Z1468 u31 31) u157 157),Z2680,Z4048⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2933 u185 185),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1156,Z2060,Z3517⟩,⟨(R u1 Z421 1),Z1349,(R u112 Z2368 112),(R Z3970 u107 107)⟩,⟨Z700,Z1501,(R Z2724 u181 181),Z4073⟩,⟨Z926,(R u108 (R u98 Z1839 98) 108),Z2995,Z926⟩⟩,⟨⟨(R u65 Z231 65),Z1191,(R u98 Z2148 98),Z3900⟩,⟨(R Z511 u66 66),Z1399,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3994⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1586 95) 127),(R u126 Z2787 126),Z4108⟩,⟨(R u82 Z998 82),Z1898,(R u63 Z3037 63),(R u82 Z998 82)⟩⟩,⟨⟨Z314,Z1228,(R u112 (R u108 Z2266 108) 112),Z3924⟩,⟨(R Z561 u107 107),Z1433,(R Z2620 u179 179),Z4024⟩,⟨(R u112 Z807 112),(R u95 Z1633 95),Z2859,Z4131⟩,⟨Z1058,Z1977,(R u126 Z3220 126),Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1121 82),Z2043,(R u63 Z3269 63)⟩,⟨Z347,Z1285,(R (R Z2328 u111 111) u125 125),Z3956⟩,⟨Z652,(R (R Z1473 u31 31) u157 157),Z2690,(R Z4054 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1779,Z2946,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z139,Z1161,Z2077,Z3632⟩,⟨(R u65 Z443 65),(R (R Z1364 u31 31) u155 155),(R u126 Z2374 126),Z3976⟩,⟨Z721,Z1508,Z2736,Z4077⟩,⟨Z952,Z1854,(R u126 Z3004 126),Z952⟩⟩,⟨⟨(R u65 Z238 65),Z1202,(R u108 (R u98 Z2157 98) 108),Z3906⟩,⟨Z522,Z1403,Z2512,Z4006⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1594 95) 127),(R u126 Z2799 126),Z4112⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),(R (R Z3094 u44 44) u188 188),(R u82 Z1009 82)⟩⟩,⟨⟨Z318,Z1232,(R u108 (R Z2273 u107 107) 108),Z3930⟩,⟨Z565,Z1440,Z2636,Z4031⟩,⟨(R u112 Z813 112),(R u95 Z1638 95),(R Z2883 u184 184),Z4155⟩,⟨Z1069,(R Z1984 u167 167),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1139,Z2047,Z3325⟩,⟨Z387,(R u82 Z1319 82),(R u126 (R u112 Z2358 112) 126),Z3961⟩,⟨Z657,Z1478,(R Z2697 u114 114),Z4061⟩,⟨(R u82 Z902 82),(R Z1795 u97 97),(R (R Z2960 u123 123) u125 125),(R u82 Z902 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u95 Z1172 95),Z2100,Z3773⟩,⟨(R u65 Z450 65),(R u95 Z1372 95),(R u63 Z2398 63),Z3982⟩,⟨Z735,(R u126 Z1536 126),(R Z2749 u119 119),Z4091⟩,⟨Z963,Z1881,(R u63 Z3023 63),Z963⟩⟩,⟨⟨Z293,Z1217,Z2190,Z3913⟩,⟨Z531,Z1413,(R (R Z2538 u97 97) u114 114),Z4012⟩,⟨Z780,(R u127 (R u95 Z1599 95) 127),(R u63 Z2814 63),(R Z4119 u107 107)⟩,⟨Z1023,(R u98 Z1942 98),(R u108 Z3117 108),Z1023⟩⟩,⟨⟨Z331,Z1236,(R Z2297 u173 173),Z3937⟩,⟨Z621,Z1447,(R Z2644 u123 123),Z4036⟩,⟨(R u112 Z818 112),(R u34 (R u1 Z1663 1) 34),Z2901,Z4160⟩,⟨Z1076,(R (R Z2005 u111 111) u119 119),(R (R u126 Z3229 126) u128 128),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1151 u31 31) u151 151),(R u112 Z2054 112),Z3495⟩,⟨Z404,(R u82 Z1332 82),(R u126 Z2363 126),Z3965⟩,⟨Z663,(R u95 Z1485 95),Z2713,Z4067⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2965,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1186,(R (R Z2116 u97 97) u107 107),Z3895⟩,⟨Z497,(R Z1391 u123 123),(R u112 (R u108 Z2472 108) 112),Z3987⟩,⟨(R (R Z749 u31 31) u143 143),(R u126 Z1545 126),Z2753,Z4099⟩,⟨Z969,Z1888,(R u63 Z3030 63),Z969⟩⟩,⟨⟨Z300,Z1224,(R Z2196 u171 171),Z3918⟩,⟨Z546,Z1427,Z2594,Z4019⟩,⟨Z788,(R (R Z1628 u31 31) u160 160),(R u63 Z2821 63),Z4127⟩,⟨Z1046,(R u98 Z1949 98),(R u63 Z3137 63),Z1046⟩⟩,⟨⟨Z336,Z1265,Z2307,Z3943⟩,⟨Z631,Z1457,Z2652,Z4044⟩,⟨(R u112 Z823 112),(R u34 (R Z1729 u2 2) 34),(R (R Z2910 u119 119) u128 128),(R u112 Z823 112)⟩,⟨(R u82 Z1107 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3235 63),(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1115 82),Z2040,(R u63 Z3242 63)⟩,⟨Z344,Z1280,(R Z2324 u111 111),(R Z3950 u107 107)⟩,⟨Z648,(R (R Z1469 u31 31) u157 157),Z2681,Z4050⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R Z2934 u185 185),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u95 Z1157 95),Z2064,Z3524⟩,⟨(R u65 Z437 65),Z1350,(R u126 (R u112 Z2369 112) 126),Z3971⟩,⟨Z703,Z1502,(R Z2726 u181 181),Z4074⟩,⟨Z935,(R u108 (R u98 Z1840 98) 108),(R u126 Z2997 126),Z935⟩⟩,⟨⟨(R u65 Z232 65),Z1192,(R u98 Z2151 98),Z3901⟩,⟨Z512,Z1400,Z2488,(R Z3995 u107 107)⟩,⟨Z761,(R u127 (R u95 Z1588 95) 127),(R u126 Z2788 126),Z4109⟩,⟨(R u82 Z999 82),(R Z1900 u97 97),Z3071,(R u82 Z999 82)⟩⟩,⟨⟨Z315,Z1229,(R u112 (R u108 Z2267 108) 112),Z3925⟩,⟨(R Z562 u107 107),Z1436,Z2623,Z4028⟩,⟨Z808,(R u95 Z1634 95),Z2866,Z4147⟩,⟨Z1059,(R Z1979 u167 167),(R u126 Z3221 126),Z1059⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1129,Z2044,(R u63 Z3271 63)⟩,⟨Z348,Z1286,Z2329,Z3957⟩,⟨Z653,(R u95 Z1474 95),Z2691,Z4055⟩,⟨(R u82 (R u65 Z866 65) 82),Z1782,Z2947,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z173,(R u95 Z1163 95),Z2089,Z3706⟩,⟨(R u65 Z446 65),(R (R Z1366 u31 31) u155 155),(R u126 Z2375 126),Z3977⟩,⟨Z722,(R u126 Z1530 126),Z2745,Z4079⟩,⟨Z953,Z1866,(R u126 Z3010 126),Z953⟩⟩,⟨⟨(R u65 Z239 65),Z1212,(R u108 (R u98 Z2158 98) 108),(R Z3907 u107 107)⟩,⟨Z524,Z1404,Z2513,Z4008⟩,⟨Z777,(R u127 (R u95 Z1595 95) 127),(R Z2802 u114 114),(R Z4114 u107 107)⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R (R Z3096 u44 44) u188 188),(R u82 Z1011 82)⟩⟩,⟨⟨Z319,Z1233,Z2276,Z3934⟩,⟨(R u108 Z607 108),Z1441,(R (R Z2641 u119 119) u123 123),Z4032⟩,⟨Z814,(R u95 Z1640 95),(R Z2884 u184 184),Z4156⟩,⟨Z1070,Z1985,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z1070⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1142,(R u112 Z2051 112),Z3327⟩,⟨Z401,(R u82 Z1323 82),(R u112 Z2359 112),Z3962⟩,⟨Z658,Z1479,(R Z2699 u114 114),Z4062⟩,⟨(R u82 Z903 82),(R (R Z1796 u97 97) u107 107),(R (R Z2961 u123 123) u125 125),(R u82 Z903 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1178 u119 119),Z2109,Z3774⟩,⟨(R u65 Z452 65),(R u95 Z1378 95),(R u63 Z2399 63),Z3984⟩,⟨(R (R Z745 u31 31) u143 143),(R u126 Z1539 126),(R (R Z2750 u119 119) u125 125),Z4093⟩,⟨Z964,Z1882,(R u63 Z3024 63),Z964⟩⟩,⟨⟨(R Z294 u66 66),Z1218,(R (R Z2191 u44 44) u171 171),Z3914⟩,⟨Z539,Z1423,(R (R Z2539 u97 97) u114 114),Z4014⟩,⟨Z782,(R u95 Z1600 95),(R u63 Z2815 63),(R Z4120 u107 107)⟩,⟨Z1025,(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),Z1025⟩⟩,⟨⟨Z332,Z1247,(R Z2299 u173 173),Z3938⟩,⟨Z622,Z1452,(R (R Z2645 u119 119) u123 123),Z4038⟩,⟨(R u112 Z819 112),(R u34 (R u1 Z1666 1) 34),(R (R Z2906 u119 119) u128 128),Z4162⟩,⟨(R u18 Z1077 18),(R Z2006 u111 111),(R u63 Z3232 63),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1153 u31 31) u151 151),(R u112 Z2055 112),Z3496⟩,⟨Z405,Z1337,Z2364,Z3966⟩,⟨Z664,Z1490,Z2720,(R Z4068 u107 107)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1829 98),(R Z2991 u62 62),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z221 65),Z1187,Z2117,Z3896⟩,⟨Z498,Z1394,(R u112 (R u108 Z2474 108) 112),Z3988⟩,⟨(R (R Z750 u31 31) u143 143),(R u126 Z1546 126),(R u126 Z2781 126),(R Z4103 u107 107)⟩,⟨(R u18 Z971 18),Z1892,(R u63 Z3031 63),(R u18 Z971 18)⟩⟩,⟨⟨Z308,Z1225,(R u112 (R u108 Z2261 108) 112),Z3919⟩,⟨Z550,Z1428,(R Z2615 u179 179),Z4020⟩,⟨Z789,(R (R Z1629 u31 31) u160 160),(R u63 Z2823 63),Z4128⟩,⟨Z1048,(R u98 Z1950 98),(R u63 Z3138 63),Z1048⟩⟩,⟨⟨Z340,Z1268,Z2309,Z3944⟩,⟨Z632,Z1464,Z2656,Z4045⟩,⟨Z824,(R u98 Z1735 98),(R Z2911 u128 128),Z824⟩,⟨(R u82 Z1108 82),Z2011,(R u63 Z3237 63),(R u82 Z1108 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
