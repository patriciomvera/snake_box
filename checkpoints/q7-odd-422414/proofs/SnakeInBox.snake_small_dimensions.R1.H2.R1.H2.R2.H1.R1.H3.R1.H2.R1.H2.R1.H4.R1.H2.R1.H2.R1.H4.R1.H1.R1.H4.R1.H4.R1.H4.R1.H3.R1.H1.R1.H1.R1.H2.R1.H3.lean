import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2577733 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 94300641405253634983526424) (lf 68727060930667) (lf 83572547584016)) (node (lf 118209782161559) (lf 56630687899719) (lf 136905574121656) (lf 102266795671606)) (node (lf 56628540203047) (lf 63228026216531) (lf 3162407) (lf 126458870415456)) (node (lf 62125695688745) (lf 68725987057693) (lf 3473751) (lf 62125695688745))) (node (node (lf 9887797121271134789642) (lf 1548349) (lf 62129454063665) (lf 85772107743256)) (node (lf 85232590831888008332066826) (lf 58829174300683) (lf 139104597278908) (lf 119859250413626)) (node (lf 12416589993) (lf 12617996333166656897046) (lf 3326259) (lf 138554572243056)) (node (lf 1466419) (lf 6376054815) (lf 3539297) (lf 1466419))) (node (node (lf 81605370723237347941498886) (lf 106115557187765) (lf 1666395641519685682) (lf 86871887822876)) (node (lf 1302683) (lf 12322848423588720590862) (lf 3187075) (lf 133053792796736)) (node (lf 128654538801323) (lf 66526426865689) (lf 3350935) (lf 128654538801323)) (node (lf 3825639475) (lf 1612345848116297798) (lf 3178861) (lf 3825639475))) (node (node (lf 99516339658901) (lf 1499311) (lf 13724936103172250435636) (lf 1294366)) (node (lf 15100780689) (lf 53331750395921) (lf 3457297) (lf 126457662455886)) (node (lf 26941189349391) (lf 14765744282) (lf 3342663) (lf 26941189349391)) (node (lf 1396146674501828630) (lf 13282196226605859799080) (lf 3375481) (lf 1396146674501828630)))) (node (node (node (lf 2617434119) (lf 136902151184537) (lf 68726792478765) (lf 100065222246416)) (node (lf 14563877001) (lf 12027664488512367419398) (lf 2072701) (lf 117659958689846)) (node (lf 10847144907794660253702) (lf 12470404365078758055954) (lf 3244331) (lf 136354475212896)) (node (lf 35737416605713) (lf 139103322218715) (lf 3473755) (lf 35737416605713))) (node (node (lf 17043571204103) (lf 68723839311931) (lf 13577380161131920359472) (lf 105563317338136)) (node (lf 102265185861787) (lf 5436448843) (lf 25636634718) (lf 131953878499386)) (node (lf 32438747504683) (lf 14497276054) (lf 3424567) (lf 32438747504683)) (node (lf 63225878454323) (lf 12987084341976450695256) (lf 3408231) (lf 63225878454323))) (node (node (lf 95668115996815) (lf 106115557138589) (lf 1990834) (lf 1277980)) (node (lf 10671595673) (lf 13960339598) (lf 3293443) (lf 1753174)) (node (lf 3020251149) (lf 136904298930391) (lf 3473729) (lf 3020251149)) (node (lf 7852236853) (lf 15571148966) (lf 3285391) (lf 7852236853))) (node (node (lf 30238650343447) (lf 1581121) (lf 138554908754100) (lf 123155906297886)) (node (lf 15101075609) (lf 101553310987325458780586000) (lf 3359007) (lf 136353267253326)) (node (lf 1360113478899384334) (lf 53332555817045) (lf 3408207) (lf 1360113478899384334)) (node (lf 35737953558581) (lf 131957033582760) (lf 3187075) (lf 35737953558581)))) (node (node (node (lf 1812062219) (lf 33539064422427) (lf 13429788191944845393964) (lf 113259361976336)) (node (lf 50031738724379) (lf 5973286983) (lf 14020102025498824900700) (lf 128655075131446)) (node (lf 126456052433063) (lf 7852433491) (lf 3457327) (lf 133056342933606)) (node (lf 62126769446929) (lf 6510338139) (lf 3342685) (lf 62126769446929))) (node (node (lf 43433863553039) (lf 68723570860077) (lf 132506990543024) (lf 119856968712216)) (node (lf 1302559) (lf 7315529805) (lf 8658067521) (lf 1572928)) (node (lf 58827026554891) (lf 53332287348821) (lf 3211577) (lf 58827026554891)) (node (lf 63225610002451) (lf 15101305041) (lf 3178857) (lf 63225610002451))) (node (node (lf 14026940553) (lf 139100905906333) (lf 66528306159669) (lf 126454307012636)) (node (lf 15100797081) (lf 53331750412365) (lf 3482023) (lf 1917034)) (node (lf 7315365933) (lf 136354476007576) (lf 3178821) (lf 7315365933)) (node (lf 16443220149) (lf 66528037642343) (lf 3359091) (lf 16443220149))) (node (node (lf 47830836371475) (lf 1441222253865304112) (lf 66528305946681) (lf 133051511095326)) (node (lf 1482921) (lf 132505178595473) (lf 3490079) (lf 128657222615126)) (node (lf 11745452175) (lf 68725718605909) (lf 3244369) (lf 11745452175)) (node (lf 66524279136297) (lf 1630362445917470794) (lf 3416479) (lf 66524279136297)))) (node (node (node (lf 5033385995) (lf 1414163272303001626) (lf 131957302050988) (lf 128652524994576)) (node (lf 50029859659787) (lf 7047159881) (lf 139104664527069) (lf 105565599039546)) (node (lf 7046832169) (lf 1761367) (lf 3211569) (lf 136355146301546)) (node (lf 132504104607917) (lf 6376087639) (lf 3440993) (lf 132504104607917))) (node (node (lf 25840603750407) (lf 68723839311917) (lf 64329148424243) (lf 131951596797976)) (node (lf 1288081172555055126) (lf 44535523106831) (lf 8657969249) (lf 123158187999296)) (node (lf 10994736881380184383498) (lf 66526426882121) (lf 3506491) (lf 10994736881380184383498)) (node (lf 133603213615283) (lf 194620672491619) (lf 3391851) (lf 133603213615283))) (node (node (lf 3422773267) (lf 1581215) (lf 68727597867061) (lf 138548935098396)) (node (lf 10537345169) (lf 62128917192783) (lf 3391755) (lf 2064508)) (node (lf 15906349229) (lf 12765570287955625000986) (lf 3293509) (lf 15906349229)) (node (lf 31339772796951) (lf 66527500754985) (lf 3277173) (lf 31339772796951))) (node (node (lf 47832447049751) (lf 1581233) (lf 13872528070710125068344) (lf 1425454)) (node (lf 30239724216359) (lf 50033618231379) (lf 3227941) (lf 128657491050586)) (node (lf 26941189365777) (lf 68725987057749) (lf 3277139) (lf 26941189365777)) (node (lf 35737953443865) (lf 1933547) (lf 3441023) (lf 35737953443865))))) (node (node (node (node (lf 1543626759) (lf 94300641436780481642561560) (lf 62129722712141) (lf 85771570872336)) (node (lf 118209782210711) (lf 56630687948871) (lf 136905573990584) (lf 105565330604086)) (node (lf 56628003266567) (lf 50033618214931) (lf 3211559) (lf 128657893703776)) (node (lf 35737416622097) (lf 68725718491165) (lf 3490135) (lf 35737416622097))) (node (node (lf 10470162573) (lf 35738222026805) (lf 13577380161132188991568) (lf 86871619387416)) (node (lf 85232590957988797898440714) (lf 58829979607051) (lf 139104060407996) (lf 123157785346106)) (node (lf 15637881001) (lf 12617996333166656798742) (lf 3391797) (lf 136355683172466)) (node (lf 32439284441139) (lf 6375989279) (lf 3162467) (lf 32439284441139))) (node (node (lf 113810124972175) (lf 139101174472891) (lf 1666395090623021106) (lf 100066027552796)) (node (lf 1302679) (lf 12322848423038629232654) (lf 3195139) (lf 136352327729216)) (node (lf 128655344124075) (lf 66526963769417) (lf 3375425) (lf 128655344124075)) (node (lf 4094074931) (lf 1612345848116297766) (lf 3244397) (lf 4094074931))) (node (node (lf 1237015) (lf 1499295) (lf 139104933028083) (lf 113260301500446)) (node (lf 15101075613) (lf 62128917192777) (lf 3211543) (lf 128656685744206)) (node (lf 26941189316623) (lf 14765744282) (lf 3195211) (lf 26941189316623)) (node (lf 1396146674501730326) (lf 136905372803303) (lf 3424633) (lf 1396146674501730326)))) (node (node (node (lf 4764917767) (lf 136901614182553) (lf 68727060930637) (lf 102264245534736)) (node (lf 1269787) (lf 12027736546106405347334) (lf 68727329366077) (lf 119858981978166)) (node (lf 10847144912192706764806) (lf 12470512453668838203410) (lf 3309867) (lf 138553498501216)) (node (lf 62126769446957) (lf 123709890977949) (lf 3490139) (lf 62126769446957))) (node (node (lf 43431850270727) (lf 33539064504349) (lf 132507057856721) (lf 1245208)) (node (lf 1286173) (lf 6241755211) (lf 8658067577) (lf 133053390143546)) (node (lf 58827026571307) (lf 14497276054) (lf 3473719) (lf 58827026571307)) (node (lf 63225475784723) (lf 12987084341976450695248) (lf 3424615) (lf 63225475784723))) (node (node (lf 1187857) (lf 139101174472885) (lf 2007157) (lf 113260167282716)) (node (lf 10671595665) (lf 13960339598) (lf 3326211) (lf 1785946)) (node (lf 7315234859) (lf 123709622509721) (lf 3506497) (lf 7315234859)) (node (lf 93091568025198314593337364) (lf 15571148966) (lf 3375473) (lf 93091568025198314593337364))) (node (node (lf 47830836387863) (lf 35738222010417) (lf 138555110105268) (lf 126454441230366)) (node (lf 15101075601) (lf 101553901283135817486237712) (lf 3408159) (lf 138552290541646)) (node (lf 1360112928808026126) (lf 53332555817037) (lf 3440975) (lf 1360112928808026126)) (node (lf 35737953558569) (lf 136355549880488) (lf 3219847) (lf 35737953558569)))) (node (node (node (lf 2885804043) (lf 32439015923739) (lf 13429788193594314162220) (lf 119856431841296)) (node (lf 32437673615379) (lf 7047028807) (lf 14020102025498824900668) (lf 131953610063926)) (node (lf 3288670247) (lf 6241853525) (lf 3506479) (lf 136354877866086)) (node (lf 91882494582086001678942224) (lf 6510338135) (lf 3318163) (lf 91882494582086001678942224))) (node (node (lf 25840603750411) (lf 68723570860061) (lf 132506722107568) (lf 123155503644696)) (node (lf 17044242358287) (lf 7315628109) (lf 8658034801) (lf 113262583201856)) (node (lf 58827831861259) (lf 66526426882133) (lf 3277113) (lf 58827831861259)) (node (lf 63225878437907) (lf 15101272273) (lf 3211625) (lf 63225878437907))) (node (node (lf 1812127763) (lf 1581243) (lf 68727329415253) (lf 128653330300956)) (node (lf 12953313425) (lf 62127843434573) (lf 3514795) (lf 1966192)) (node (lf 11879686315) (lf 1794139) (lf 3195205) (lf 11879686315)) (node (lf 9002857885867424759956) (lf 62129454243913) (lf 3391859) (lf 9002857885867424759956))) (node (node (lf 47832446984211) (lf 1441222253865271344) (lf 66527500640313) (lf 136350046027806)) (node (lf 1482925) (lf 132506252353681) (lf 3522847) (lf 138552827412566)) (node (lf 792729753094504590) (lf 68725718605901) (lf 3260753) (lf 792729753094504590)) (node (lf 66524279136281) (lf 1630362445917470762) (lf 3359103) (lf 66524279136281)))) (node (node (node (lf 5033517067) (lf 1414163272302936090) (lf 1974385) (lf 131951059927056)) (node (lf 50031738740763) (lf 50033081294923) (lf 139104664527037) (lf 1523770)) (node (lf 7046897705) (lf 48934106587159) (lf 3162419) (lf 138554169589866)) (node (lf 132504104607913) (lf 6376087631) (lf 3473761) (lf 132504104607913))) (node (node (lf 43432789794823) (lf 68723839311901) (lf 63228563054643) (lf 133051108442136)) (node (lf 1288081172555055118) (lf 43435743043599) (lf 8657969217) (lf 126456722931776)) (node (lf 102816082665643) (lf 66526426882073) (lf 3522875) (lf 102816082665643)) (node (lf 133603213631667) (lf 194621209362531) (lf 3441003) (lf 133603213631667))) (node (node (lf 5570256915) (lf 1532087) (lf 66528305913909) (lf 100066161770526)) (node (lf 12953297049) (lf 53331750412305) (lf 3178765) (lf 117661569302606)) (node (lf 8707709976289488486540) (lf 12765570287955624935450) (lf 3342661) (lf 8707709976289488486540)) (node (lf 31339772698647) (lf 66528037642281) (lf 3309941) (lf 31339772698647))) (node (node (lf 47832446984199) (lf 178126521466952) (lf 13872528070709319761976) (lf 123156980039726)) (node (lf 56628003282983) (lf 63227757764691) (lf 3260709) (lf 131956025983066)) (node (lf 62125695688749) (lf 53332555767837) (lf 3293523) (lf 62125695688749)) (node (lf 66524816023593) (lf 15839617194) (lf 3473791) (lf 66524816023593))))) (node (node (node (node (lf 2617368583) (lf 136901614297257) (lf 62129722712109) (lf 86871082516496)) (node (lf 100066162573463) (lf 47834057990151) (lf 1121530463204868280) (lf 1490998)) (node (lf 56628540137479) (lf 63227757748243) (lf 3309863) (lf 131956428636256)) (node (lf 62126769446959) (lf 105180088500219139439820828) (lf 3359067) (lf 62126769446959))) (node (node (lf 1171471) (lf 35738222026797) (lf 13577380161132188991536) (lf 100065759117336)) (node (lf 120407194837147) (lf 12175328513094859710474) (lf 1139544861982818492) (lf 126456320278586)) (node (lf 8560118009301034123400) (lf 12617996332616565440534) (lf 3359031) (lf 138554706460786)) (node (lf 63225610018867) (lf 1843297) (lf 3309923) (lf 63225610018867))) (node (node (lf 113811198713999) (lf 139100906021045) (lf 1999091) (lf 102265050841116)) (node (lf 87421577519247) (lf 1704143) (lf 3227907) (lf 138551351017536)) (node (lf 3288703019) (lf 53332287234073) (lf 3408193) (lf 3288703019)) (node (lf 4094107701) (lf 1612345298024710182) (lf 3309933) (lf 4094107701))) (node (node (lf 17044108140563) (lf 1433759) (lf 136905641320629) (lf 117658348077086)) (node (lf 12953264273) (lf 53331750363153) (lf 3244315) (lf 131955220676686)) (node (lf 1360113478899417126) (lf 1794202) (lf 3293515) (lf 1360113478899417126)) (node (lf 1396146124410372118) (lf 136904835915945) (lf 3449251) (lf 1396146124410372118)))) (node (node (node (lf 4765048839) (lf 33539064487979) (lf 68727060930605) (lf 105562780467216)) (node (lf 32437673631771) (lf 12027736550504451858438) (lf 68727329235005) (lf 123157516910646)) (node (lf 127005875364007) (lf 5973385299) (lf 3408175) (lf 128658296356966)) (node (lf 35737416572945) (lf 139103053766813) (lf 3539291) (lf 35737416572945))) (node (node (lf 25840603766799) (lf 68723570860085) (lf 132506990739664) (lf 113259898847256)) (node (lf 14832345243) (lf 7315497035) (lf 8658067569) (lf 136351925076026)) (node (lf 58827831877675) (lf 1761430) (lf 3506487) (lf 58827831877675)) (node (lf 32439284424723) (lf 12987084341976450662480) (lf 3457383) (lf 32439284424723))) (node (node (lf 10035389090457605750796) (lf 139101174472877) (lf 68727597867123) (lf 119857237147676)) (node (lf 15100797085) (lf 1695886) (lf 3350935) (lf 1835104)) (node (lf 4094042157) (lf 136903762043033) (lf 3522881) (lf 4094042157)) (node (lf 16443154611) (lf 1892518) (lf 3457393) (lf 16443154611))) (node (node (lf 47832447000599) (lf 11806492703664571351088) (lf 2039929) (lf 128653464518686)) (node (lf 368681) (lf 132506252353743) (lf 3440927) (lf 119861129461846)) (node (lf 11745452199) (lf 68725987057755) (lf 3457359) (lf 11745452199)) (node (lf 35737953558553) (lf 1925227) (lf 3375485) (lf 35737953558553)))) (node (node (node (lf 5033287691) (lf 11584825526706189451290) (lf 139104396091627) (lf 123154966773776)) (node (lf 50029859659795) (lf 5973352521) (lf 14020102025498824769596) (lf 136351656640566)) (node (lf 3825541159) (lf 7852466261) (lf 3522863) (lf 138553901154406)) (node (lf 91882494649641645356941328) (lf 6510338127) (lf 3375457) (lf 91882494649641645356941328))) (node (node (lf 43432789794827) (lf 35738221977629) (lf 1085497268139327664) (lf 126454038577176)) (node (lf 1288046537603203086) (lf 1695823) (lf 8658034785) (lf 117660629778496)) (node (lf 10994520702001000833034) (lf 53332287348809) (lf 3359035) (lf 10994520702001000833034)) (node (lf 11289668611578937106450) (lf 123709823844560) (lf 3309929) (lf 11289668611578937106450))) (node (node (lf 3422740499) (lf 1581239) (lf 68727329415221) (lf 131951865233436)) (node (lf 15100797073) (lf 53331750412361) (lf 3547567) (lf 1982578)) (node (lf 15906218155) (lf 51133398212635) (lf 3227973) (lf 15906218155)) (node (lf 1499191) (lf 62129454243881) (lf 3424627) (lf 1499191))) (node (node (lf 30238650327047) (lf 1581245) (lf 13872528070710125199448) (lf 138549069316126)) (node (lf 12081004712) (lf 123159329751184) (lf 3178789) (lf 123159932829786)) (node (lf 1450033) (lf 51133398229021) (lf 3342673) (lf 1450033)) (node (lf 35737953542169) (lf 1630362445917274154) (lf 3383707) (lf 35737953542169)))) (node (node (node (lf 80396297311661228071944203) (lf 1414162721943142426) (lf 62129722695729) (lf 136349106503696)) (node (lf 50031738707987) (lf 58829979639883) (lf 139104597410012) (lf 113262180548666)) (node (lf 12416524455) (lf 48934106488855) (lf 3277107) (lf 133057014022256)) (node (lf 132503030800529) (lf 6376087583) (lf 3490145) (lf 132503030800529))) (node (node (lf 43433863536647) (lf 95509714816837451367415836) (lf 1666395641519816786) (lf 136349643374616)) (node (lf 1288081172555022350) (lf 12322848423588720623686) (lf 8657838145) (lf 128655746220096)) (node (lf 129205167055019) (lf 66526963769429) (lf 3178813) (lf 129205167055019)) (node (lf 102266796671155) (lf 1892455) (lf 3457387) (lf 102266796671155))) (node (node (lf 5570453523) (lf 1532079) (lf 13724918087124272185396) (lf 102265185058846)) (node (lf 15100780697) (lf 62127843434513) (lf 3211535) (lf 119860592590926)) (node (lf 1433647) (lf 12765570287405265141786) (lf 3162439) (lf 1433647)) (node (lf 30239992635415) (lf 13282160193960348811304) (lf 3342709) (lf 30239992635415))) (node (node (lf 84023517546404981246148614) (lf 47834058006599) (lf 136905641238745) (lf 131953073193006)) (node (lf 56628540153895) (lf 63228026200147) (lf 3309861) (lf 136354072559706)) (node (lf 35737416622121) (lf 68725987057741) (lf 3342675) (lf 35737416622121)) (node (lf 66524816023577) (lf 1925290) (lf 3506559) (lf 66524816023577))))) (node (node (node (node (lf 4764852231) (lf 136902151184565) (lf 68726792478797) (lf 95667175669776)) (node (lf 1253401) (lf 56630151012359) (lf 136904768684216) (lf 113261912113206)) (node (lf 10846928735012546469894) (lf 63228026183699) (lf 3162411) (lf 133055940280416)) (node (lf 62125695688721) (lf 105181121517887267174711324) (lf 3391835) (lf 62125695688721))) (node (node (lf 17043571204107) (lf 35738222026781) (lf 13577380161132188794928) (lf 102264782405656)) (node (lf 120409073901723) (lf 12175328519691929477130) (lf 1056863) (lf 128655343566906)) (node (lf 1400875) (lf 1769687) (lf 3408183) (lf 138555109113976)) (node (lf 32439150206995) (lf 53332555800657) (lf 3342691) (lf 32439150206995))) (node (node (lf 113811198828687) (lf 139100906021037) (lf 16376553650) (lf 105563585773596)) (node (lf 10671579287) (lf 13960339598) (lf 3260675) (lf 1687630)) (node (lf 4094009387) (lf 66526963769369) (lf 3440961) (lf 4094009387)) (node (lf 7852204085) (lf 1900775) (lf 3342701) (lf 7852204085))) (node (node (lf 17044108140551) (lf 864793395251757214) (lf 139104933028021) (lf 119857371365406)) (node (lf 15100747921) (lf 62128917192721) (lf 3293467) (lf 133054732320846)) (node (lf 1360113478899417102) (lf 1810525) (lf 3342667) (lf 1360113478899417102)) (node (lf 1515577) (lf 136905372803241) (lf 3539321) (lf 1515577)))) (node (node (node (lf 10201727113) (lf 33539064487963) (lf 13429734148749316948012) (lf 1179664)) (node (lf 50029859676187) (lf 5436416071) (lf 68726792364093) (lf 126456051843126)) (node (lf 100067236446375) (lf 6241820755) (lf 3440943) (lf 131956831289446)) (node (lf 62126769446953) (lf 139103322218653) (lf 3244381) (lf 62126769446953))) (node (node (lf 43432789811215) (lf 33539064438813) (lf 132506990739632) (lf 117657945423896)) (node (lf 14832345229) (lf 6241787981) (lf 8658067553) (lf 138550948364346)) (node (lf 58827831894059) (lf 1777753) (lf 3522871) (lf 58827831894059)) (node (lf 63225878470707) (lf 15101305049) (lf 3539303) (lf 63225878470707))) (node (node (lf 14026940557) (lf 139101174472861) (lf 66528306159701) (lf 123155772080156)) (node (lf 10671562897) (lf 1712209) (lf 3449251) (lf 1884262)) (node (lf 7315267629) (lf 136904298930329) (lf 3547567) (lf 7315267629)) (node (lf 16443187381) (lf 1908841) (lf 3482023) (lf 16443187381))) (node (node (lf 30238650327059) (lf 1441222253865304120) (lf 66528306077785) (lf 131951999451166)) (node (lf 160532187676712) (lf 123709085573265) (lf 3473695) (lf 123159664394326)) (node (lf 96218744414351) (lf 53332555816989) (lf 3490127) (lf 96218744414351)) (node (lf 66524816023607) (lf 59930564976683) (lf 3391869) (lf 66524816023607)))) (node (node (node (lf 2885902347) (lf 1414163272303001642) (lf 139104396091565) (lf 126453501706256)) (node (lf 32437673615371) (lf 7047094345) (lf 14020102025498287898684) (lf 138550679928886)) (node (lf 3825606697) (lf 7852499029) (lf 3178801) (lf 131957099724906)) (node (lf 132503030849681) (lf 6510338079) (lf 3408225) (lf 132503030849681))) (node (node (lf 43433863536651) (lf 68723839311925) (lf 1990771) (lf 128653061865496)) (node (lf 10551960965571011592206) (lf 44535523139599) (lf 8658034753) (lf 119859653066816)) (node (lf 10994736874783114616842) (lf 66526963769431) (lf 3391803) (lf 10994736874783114616842)) (node (lf 11289920813158069854226) (lf 63229100089443) (lf 3342697) (lf 11289920813158069854226))) (node (node (lf 5570224147) (lf 1581231) (lf 68727597867093) (lf 136349911810076)) (node (lf 15101075615) (lf 62127843434569) (lf 3383707) (lf 2031736)) (node (lf 12685025453) (lf 12765570287955625001034) (lf 3260741) (lf 12685025453)) (node (lf 31339772796967) (lf 66527500755017) (lf 3178869) (lf 31339772796967))) (node (node (lf 47830836371463) (lf 1581241) (lf 13872528070710125199416) (lf 105564793733166)) (node (lf 1368103) (lf 131955422773392) (lf 3195173) (lf 126458467762266)) (node (lf 35737416622125) (lf 68725718605853) (lf 3162451) (lf 35737416622125)) (node (lf 66524816023605) (lf 1630361895557480490) (lf 3408255) (lf 66524816023605)))) (node (node (node (lf 15944059559947) (lf 12550758555) (lf 62129722499121) (lf 138548129792016)) (node (lf 50031738707979) (lf 50033081278475) (lf 139104597409980) (lf 117660227125306)) (node (lf 15637749927) (lf 12617996333166656897094) (lf 3309875) (lf 136355548954736)) (node (lf 132504104607889) (lf 6376054863) (lf 3514795) (lf 132504104607889))) (node (node (lf 43433863667727) (lf 95509714830349899516968988) (lf 1666395641519816754) (lf 138548666662936)) (node (lf 10551960965571011592206) (lf 12322848423588720623630) (lf 3162371) (lf 131954281152576)) (node (lf 102266259734699) (lf 53332287332377) (lf 3277117) (lf 102266259734699)) (node (lf 133053390700723) (lf 57731273482279) (lf 3539307) (lf 133053390700723))) (node (node (lf 46732801122323) (lf 1532063) (lf 13724936101522781667380) (lf 105563719991326)) (node (lf 12953297041) (lf 62128917192781) (lf 3244303) (lf 123159127523406)) (node (lf 26941189349415) (lf 1802459) (lf 3211591) (lf 26941189349415)) (node (lf 1396146674501828646) (lf 13282196222757367775272) (lf 3252619) (lf 1396146674501828646))) (node (node (lf 118208171548823) (lf 56630151028807) (lf 136905574121688) (lf 136351119769646)) (node (lf 30239724199943) (lf 63227623530515) (lf 3326245) (lf 138553095848026)) (node (lf 26941189333009) (lf 53332555702301) (lf 3424599) (lf 26941189333009)) (node (lf 94298575369917379513745432) (lf 1941613) (lf 3539327) (lf 94298575369917379513745432))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ee30a81870cf5 0x1ca60c381910ced 0x1ca430381850c19 0xb641ca82bc8c0f) (w 0x1cae01681668e53 0x150c396c5f509d1 0x1cc62f2850e8e5f 0x1cce38083d10e11)) (q (w 0x1cd61e883470c69 0x1c7c38283470c71 0x1ce604d80b88e6f 0x1bf433986ad0722) (w 0x153626a854c8e77 0x13c413984d30a95 0x1cfe2f285e28e7b 0x26c35147418a8e))) (q (q (w 0x178c2f285988e87 0x178e1cb83ac8b33 0x1a923a2c3d108e9 0x16523a3c6f70136) (w 0x17f425447498e5a 0x1d3627884d30e97 0x17cc254474f817a 0x1d462f084d789ae)) (q (w 0x12a42ca85f50be5 0x14d23aac3ad0ea7 0x164c27e45358bea 0x1d5e13d80ef0ab2) (w 0x16b23acc75108f1 0x1d6e1e285ad89a2 0xfaa3aec7510e89 0x17d42e5475f823e)))) (q (q (q (w 0xf4425484290be6 0x13ce26a84f28be7 0x12a42ff809b0176 0x1d8e2ef85c28ec3) (w 0x1d96077841109f2 0x9ec20887630aa9 0x1d9e08081648ec7 0x13ba3b4c18504e5)) (q (w 0x19523b5c5110b9e 0x89c326476d844e 0xb9c1d6476f84de 0xe441c986ec8ee3) (w 0x1bbc1cc86f48ee7 0x26c05d47738ee6 0x1dde09781668eeb 0xeb43bcc4730851))) (q (q (w 0x150c2ca85cb04e6 0x146e2f4851a8ef7 0x9b23bec1ef03bd 0xf6c212426d8452) (w 0x1dac05d43db8302 0x1e0629a85428eff 0x12bc114826f042e 0x1e1620a842c8f07)) (q (w 0x1e1e268851102d1 0x15523c4c0bd09de 0xe1413d858f0bbe 0x1e2e20a83f8870b) (w 0x152c2cec59f0b39 0x15b23c7c3ab0f1b 0x167c2b7456d8b9e 0x133e26785288adf))))) (q (q (q (q (w 0x15123c8c7490755 0x16123c9c5ef0be2 0x134c29c45858bea 0x1e5e2f885368f2b) (w 0x1e542c5479989d6 0x1bd425e86b68f2b 0x17e62fc84a88f37 0x14423c6c78d04e1)) (q (w 0x1e1c2a4479d89a2 0x14962fa85248f0f 0x150a3cfc74108f1 0x68410c45258a4a) (w 0x15fe2f2857e8f43 0x150a3d1c4cf09d9 0x1e9e13887a589ae 0x12a428885cf0bf5))) (q (q (w 0x14523d4c1690a23 0x1eae0b4851589aa 0x1a3434483370d29 0x1ebe2f885ee8f5b) (w 0x120a269c4d309e1 0x7bc38444f1869a 0x13da3d8c68d0d72 0x1ece07785310bd6)) (q (w 0x13fa3dac55104f5 0xeaa266c0ef099a 0x1e1c13844ff8ea6 0xe4e1c983aa8f0f) (w 0x19d23dbc5f10b0d 0x118c23f47b98956 0x1ef62b684ee8f77 0x1efe25784ab0e11)))) (q (q (q (w 0x1f0625984b90e11 0x1b22294c7310a51 0x1962398c6610742 0x1e9a3e1c229044e) (w 0x89c32847c58476 0x1cf405e47c78d4a 0x1f263d982008e7b 0x19c43e5c3b70cd9)) (q (w 0x1f3e1db87028f9b 0x1a94335808d0ca1 0x17f62cf85fc8fa3 0x1f0438284b50e3d) (w 0x1f4e26885cc8f83 0x193c38583770de9 0x8cc097821a8fab 0x1f660c182728faf))) (q (q (w 0x17423edc5e50ba9 0xffc21745d18bea 0x12543c9826e8fbb 0x1a2c08086f68fbf) (w 0x174c2f885268fc3 0x1f96294816a8fc7 0x13d43f3c5e9097d 0x4c43f4c0ef0002)) (q (w 0x113433941318256 0x1fb62f885d28fd7 0x16a23f7c12f02d5 0x19d23f8c5d30be2) (w 0x12fc00047eb8fd6 0x113422044bf8982 0x14362f8850c8983 0x1fce0f681ef0c79)))))) (q (q (q (q (q (w 0x19fe356812f0cfd 0x125226ac4d50a75 0x4041e2453b889a 0xbd617a84308feb) (w 0x11ea3fbc1ef04e5 0x13442a447f987a2 0x88425044d18b9a 0x7bc32f47fb8896)) (q (w 0x1ffe0f786d68ffb 0x16f2286c50d0ba5 0x6bc10c45d38b9e 0x200e09783f49003) (w 0x149c2dcc5f10b71 0x201e1ff84a2900b 0x16ee2ea85e50b75 0x85a2eac43d07e2))) (q (q (w 0x3dc1e5480989aa 0x15442f485768797 0x202e22686ea8aef 0x61433e81830c35) (w 0x129c3fc467d82ba 0x1fe62008496894f 0x109a406c1f30d85 0x17942d5480f8802)) (q (w 0x179611986468b57 0xd8a294c52902c9 0x73c23448118182 0x179a0e7c47f090e) (w 0xedc35e45e78f56 0x112c23f47ab8d76 0x120c09183e89027 0x99433b481588fe)))) (q (q (q (w 0x20662e983f4902f 0x3161b280c50599 0xbbc021c043058d 0x11e02382cc85df) (w 0x129a40dc2ed0589 0x43a253c1010bce 0x179e1e683c7023e 0x1b5c0f984a70d9e)) (q (w 0xcbc1a486850c56 0xcb4193808300fe 0x61c16680250cf2 0x11c33c881b0da6) (w 0xe6436482ef0c1e 0x1f9c2a840478d96 0x1fa203fc27b0002 0x1b1a041c1a3035a))) (q (q (w 0x1b1a177c6cb0736 0x11a253c6c9073e 0x14a40f24047818a 0x12f43c683a8818b) (w 0x15461c484a08a53 0x48e23f81230905 0x1e361d0806b0171 0x13aa0ddc1bb0891)) (q (w 0x1e6405d47e78be2 0x1d6240ec2290432 0x1d4c1d4481f889a 0x20863db85f68ea7) (w 0x1fa411c4a906ae 0x86a14dc29b053e 0x1e8c05e429f8f32 0x1e7c137482583c2))))) (q (q (q (q (w 0x10041f8479f896e 0x161e3f38586904f 0xbe618182f900fd 0x173c2fdc5fb0951) (w 0x20a61e784328fcf 0x20ae14e808f06b5 0x16f62de85cf0b11 0xb6c05d87490759)) (q (w 0x23405c4749805e 0x20be1b6835a905b 0xa9426585410acd 0xb8c21148318002) (w 0x1d3405c483387a6 0x20d6017874e8e9b 0x108a3d1c7a303c1 0xb541d6483785b2))) (q (q (w 0x20ee04d874c9073 0x17f625485fd0b05 0x1d4a41ec5f70951 0xdb43a9483f8702) (w 0x17bc2f885f69083 0x17de24885ef8952 0x125a2adc55b04f5 0x1e405e47938f26)) (q (w 0x108c3f385cc9087 0x160e2cf85828b9b 0x12a410e84d50bfd 0x21162f8883c8fcf) (w 0x17fc297c54f0a5d 0xeaa2a7c4a903c2 0xcbc193484785b2 0x212e03c80b89093)))) (q (q (q (w 0x121a426c3d10781 0x4761f283c9023a 0xf321f2c55504f5 0x14da2aac3c70ebe) (w 0x1d7e10d8537908a 0x872420c3911081 0x16541c948458136 0xd6a1c9c4e90bea)) (q (w 0x2041a844e98136 0x9ea1a8c327065a 0x73423545598ab2 0x11ea235c4450892) (w 0x53c3b145f58ea2 0x16662cc84748ea3 0x162a2bbc57704f5 0x1e40f0458b8b3e))) (q (q (w 0x31e06383608b3f 0xd6229bc5370431 0xaf2410c4a91042 0xbc05d484f8506) (w 0x214e0f6827290a3 0x178a3a2c4b30e89 0xe7439c45e3897a 0x20be1c8882e8e73)) (q (w 0xf6a3b8c4b90ee1 0xe5c3ba43db8966 0x1d261d1874890ab 0x1dea3e2c4b10f89) (w 0x1324000477b896e 0x132e26580008993 0x2261c4c30001 0x131c00044c5898a))))))) (q (q (q (q (q (q (w 0x7626c801c8003 0x3ba263c4f501dd 0x13e407744d989ee 0x13de27d80ee89eb) (w 0x72a077c4fd01dd 0x154c13d41cb8a46 0x9ee2ab827a89f3 0x72254c5ff0951)) (q (w 0x17c40e5401d8be2 0x13862e784e08397 0x157227dc5e90b45 0x17a428044fd8bd2) (w 0x141e2f485068a03 0x130a291c5eb0ac5 0x17ac26c44c38bd6 0x13e62f584f889b3))) (q (q (w 0x13d2262c5df0989 0x177c1f244f58bbe 0x154e2e4857287cb 0x13da000c5c90001) (w 0x172413d44f78b92 0x139e2c984e684f7 0x15ea2abc5930ac9 0x164c264455d8b26)) (q (w 0x15662c985588993 0x132a290c5410a41 0x12c413644cb8a82 0x15061d0884a84db) (w 0x15622b1c4af1081 0xb0a199c3390666 0x15b41ae83250166 0x17e42fd87b70afe)))) (q (q (q (w 0xa744274339907a 0x124c13584768acb 0x1f4c3d785e1084a 0x15ce2fd883d09ae) (w 0x208a2bdc22704dd 0xa543ab4593853a 0xf5c1ec87568b47 0x173e26884268b93)) (q (w 0x8622efc2290431 0x17ae11385e9811a 0x17c616187bd0175 0x17fe03b80710995) (w 0x8e426647bd817a 0x8a426882709047 0x21063d2827289a3 0x1e322e7c5cf04e1))) (q (q (w 0x9e4218484b811e 0x10f43ed856a909f 0xac14382c090af 0x2166183829a8057) (w 0x9ba42dc5ef0929 0x10e424a485d8f4a 0x2186031832a90bf 0x1712431c5590b69)) (q (w 0xf722e2c40f0ab2 0x16022d9c4d90b66 0xedc18f83f10ba6 0x2196180829d0506) (w 0x1d5a433c0250599 0xa2a434c40d0816 0x120a2b0c4cb0ac2 0x1e9a435c1e70896))))) (q (q (q (q (w 0xddc1ac486d8452 0xf3c216486f811e 0x21ce2af828c90e3 0x21d61f8814b0825) (w 0x171a43bc11b07b9 0x170c2074879899a 0x21ee0618328881f 0x11d423d81c708bd)) (q (w 0x206040832a90fb 0x21fe15782ab0579 0xaf400a80030995 0x15c18548818582) (w 0x11e2185c31f0646 0xe1a43bc47510ee 0x1d522c7c3e50b1e 0x174184488385b2))) (q (q (w 0xa9a442c43f087a 0x221e16082bd002a 0xeb2444c36706bd 0xacc3a8488b85b2) (w 0x1d461e884230852 0x223615982ab07e1 0xf02447c4cd0b6d 0x1e4405c487190e2)) (q (w 0x22462a182728f23 0x1252449c283063d 0x13ec1dd489588e2 0x22662058422912f) (w 0x1fee3ac87fb04dd 0x142627a8509026d 0x120a44dc1b30881 0x1c4192489d865e)))) (q (q (q (w 0x21ac137489f860a 0x9ba435c229092a 0x8a413848a18452 0x22961f183c69147) (w 0x229e2fc87db0879 0x128a454c3cf078d 0x814243425184a2 0x10bc0908486840b)) (q (w 0x10a2455c41507ce 0x3c423444d189a2 0xbf442c43e987d2 0x2166180889288d3) (w 0x1a405c45fd8bfa 0x22b6031832c9127 0x4fa457c23704dd 0x136428c413f82aa))) (q (q (w 0x79c24241938326 0x2c14544858896 0x157a145c321063e 0x63c266451989f2) (w 0x3f41e148b18316 0x176c22e48b387b2 0x1ce245ac3150ab2 0x15642ed48b780f2)) (q (w 0x22ee09983f69173 0x9ca2ccc5990759 0x150c1d6847b0842 0x17e426b859d0e7e) (w 0xc0419044218e96 0x22fe180831e917b 0x86a3cfc44d0f3d 0x126423f47958f2a)))))) (q (q (q (q (q (w 0x230e03488249183 0x11da462c09106b1 0x141c09c48c78f62 0x89c3d34139898e) (w 0x232e0fe86949193 0x228a466c22704e1 0x228a3c7c36d0f1e 0xd1c3a947938f26)) (q (w 0x24c04b84ca919f 0x22be0fb88ae91a3 0x8dc13781c70929 0x5dc0be84c691a7) (w 0x25404c84c891ab 0x88c0fa826e91af 0x5dc0be80ee91b3 0x29e053836491b7))) (q (q (w 0x21f246ec0151061 0x12f43a548b99172 0x23c1ce80ba91bf 0x21c62d6887091c3) (w 0x2052471c1af087d 0x10f20e7c1cf07d2 0xe5c36643e98fe2 0x7340de443d8cc2)) (q (w 0x124a0dec449088a 0x51c3f441cd8812 0xff409f83f88fe3 0x40c07d87e8827f) (w 0x239e0c3860a91cb 0x10f2060c0c10879 0x146414440c38186 0x10f63f684408513)))) (q (q (q (w 0x77a28cc51502c9 0x30c19648e9835e 0x30606083648187 0x85a429c18510a5) (w 0x16e42d448eb82be 0x23b6197832a8b53 0x2941b1c38d06c5 0xfd640383f491df)) (q (w 0x1dca403c1010e01 0x20a2060c0c30182 0x8b410b40c3859e 0xe64365422d8346) (w 0x20a61db843e8ee7 0x1812231c4630889 0x1842478c031007e 0x23c64788663005a))) (q (q (w 0x10a2479c2830581 0x14440b542dd85ba 0x23d601f874e8a23 0x1a323d4c1010f51) (w 0x1e41904807900e 0x222e25c888a91ef 0x1a74331808d0c95 0x19bc046865491f3)) (q (w 0x23432748fb8d52 0x23fe03c882491fb 0xafa480c4ad0845 0x12e441b490385b2) (w 0x202640484a8906f 0xfc32f49058452 0x132428549078d66 0xdb41b786589213))))) (q (q (q (q (w 0x243614e82bc9217 0x242c32683810dfd 0x202e40586e69217 0x111a487c3b70d1d) (w 0x242c3ea44478896 0x106620c849e8fab 0x45c0e282af0b45 0x124c2488423029a)) (q (w 0x1092248c4ad084a 0x242e0c285a387a2 0x127a488c3e3085d 0x1d4a489c467048a) (w 0xa741ad4915897a 0xfa61f483c0922f 0x173625684010b99 0x199a48cc12f07e5))) (q (q (w 0x114164491b86da 0x1c2c25a8726923b 0x7b442047bf8f7e 0x1d6c2fd491f897a) (w 0xcec313475b876e 0xd1c311433b8d5a 0xbb417988f09243 0x249606b866c9247)) (q (w 0x249e34982d90d0d 0x228a023c0470181 0xe7427448a38962 0x203e256880e89d3) (w 0x1fe229dc4ab0a75 0xe8447b47f9895a 0x22f61cc88bc91ef 0x1592415c39b1055)))) (q (q (q (w 0xe7443745658736 0x21461d1885090df 0x21623bac39d0ee9 0xe8444f48598736) (w 0x22be25588ae913f 0x237a421c3a11085 0x12e442348df872e 0x242e259890a908f)) (q (w 0x17f2494c4bd04dd 0x12cc3ae45fd8736 0x207e255881e8ebb 0x13423efc4b10fbd) (w 0xe443c744d1895a 0x234e25888d28f1f 0x1ef22ccc4b50b31 0xe8c19c47bd8742))) (q (q (w 0x15ce25585728673 0x20ca445c3951115 0xe6445f48338972 0x240e1ca8902917f) (w 0x214a423c395108d 0xe6c2c948538976 0x1e3e25e878e8b27 0x2412436c4b110d9)) (q (w 0xe7c43249058962 0x1d46259875090cb 0x137e26284df0081 0x1d5a495c36706c1) (w 0xedc1e1492d82a2 0x1bac1418714925f 0xfae1f583c89263 0x24ce38a83d10e4d)))))))) (q (q (q (q (q (q (q (w 0xf7a49ac503020d 0x225c1f9488f911e 0xa0417c4897898e 0x1c441e88722926f) (w 0x1bd445e86ee8e23 0xa741fb46ef8e0e 0x1c84226871c8e0f 0x14fe27b853e8e47)) (q (w 0x11da49cc44d0d29 0x19c265493b87a2 0x24fe458855a927b 0x18124a0c7ed087d) (w 0x136449a4943830e 0x12ac2f7853a928b 0x111e22384948bdf 0x7824a3c2830cc5))) (q (q (w 0xec40604949835e 0x1d8601787609297 0x253637081010d0d 0x126e240849b085d) (w 0x4940448051001d 0x121c21985e70222 0x95c0cd83e704aa 0x119c20b80f4801f)) (q (w 0x8a028c481085e 0x128c0ad80af009e 0x4fc20b81430862 0x2462011c46701ea) (w 0xedc08083c30b52 0x111434d86850daa 0x105433c86d10d9e 0xf8c011849f07fe)))) (q (q (q (w 0x94c12a8051079e 0x1932007c00f04ae 0x2ec3ba8023811a 0x24642dd843e809f) (w 0x592028c1af076e 0x3a044c43f0a1a 0x93407a400f84f2 0x1a12057c00f0496)) (q (w 0xf9c24d411184aa 0x3e057819b001e 0x2be36f829d0de9 0x3a011c09b0045) (w 0x20140ef400f84ee 0x6bc1db81011232 0xab41888862824b 0x10fc149811907c2))) (q (q (w 0xf0c1e283f70886 0xedc097812502ca 0x14ac2e985ad0f3a 0x6bc0ef85270fda) (w 0x1a431741258202 0x12d427f415b80f2 0x189c25a88ce8497 0x1d52126c0c10d46)) (q (w 0x26c3204277896a 0x23c32242798122 0x18940358688888b 0x1464254415b82b6) (w 0x1a5408087128903 0x14361d185f08937 0x1fc228cc4ad0bf5 0x149e0b481650026))))) (q (q (q (q (w 0x9c2295c08d1125 0x6b40f245a9830a 0x4540e380ee8b77 0x18be01f86de8be3) (w 0x1c32344c44b1139 0xb0415f8283053a 0x19f430386be900b 0x218e20089188c0f)) (q (w 0xd6a420c1ef1081 0xde42ac47958f2a 0x22760fe89289127 0x2262411c2371045) (w 0xde42ad489985be 0xd0c41c48cf86fa 0x224e1be88929073 0x4224a7c5a50775))) (q (q (w 0x140408449518012 0xacc3b14953898e 0x25562e983f28ec7 0x255e19e834310d1) (w 0x120a4acc097097d 0x13d4207495b869e 0x25761cb885c881f 0xb723eec3cf0fb9)) (q (w 0x1ebc22342dd8322 0x86c3cc80be888f 0x257e03a84be817f 0x3dc0b9c12702e5) (w 0x26c1b6879092c3 0x24fa4b1c4af072e 0x161c415493f85be 0x5ca4b3c85112cb)))) (q (q (q (w 0xdbc4624969804a 0x1186188846092d7 0x14da4b6c501098d 0x14d4400496f835e) (w 0x12cc49d49718a86 0x25d60c2886c92e7 0xf0c1e2829307c1 0x7c407c81de878b)) (q (w 0x5ac05981e483e3 0x2566049895887c3 0x3fc07c8977898e 0x85c11683e10462) (w 0x135429785150fce 0x1bc4af422d8952 0x25e61b6849492bf 0xc22404c12f1011))) (q (q (w 0x1184221497b8aba 0x17741dc8461887e 0x25f626384cd09f6 0x3bc1dc8451087d) (w 0xcc264497f8b4a 0x4a40b249818072 0x109414b83de9307 0x26160a68151084e)) (q (w 0x19924c3c4150861 0xbb4219466582b6 0x262e3b581669313 0x2572223c36d088d) (w 0x1e84223495d897a 0x4bc10b44478136 0x263617882c48f43 0x1d924c7c3b70885)))))) (q (q (q (q (q (w 0x1e943b4499183f6 0x11ec18a845e8f4b 0x21e4209445f88ee 0x264e156841290f3) (w 0x104a4cac1850f4d 0x265e26682ad0b8e 0x10624ccc91907ee 0x16dc1e2441988ce)) (q (w 0xfc3ba4467899a 0x26764c088da9337 0x190a401c29d1005 0xdb437e499f83de) (w 0x60c3fb49a18e4e 0x131427280a28fef 0x2f43b5816a8147 0x13960c68272898b))) (q (q (w 0x1e8c2a0476b83d6 0x14fc11e47a380f2 0x131a29fc1c3047b 0xec05149a383d2) (w 0x55c48849a5806a 0x36430a415782b2 0x135c2a187d89223 0x26a62568704934f)) (q (w 0x10ca42dc36d10b5 0x67617883e7033a 0x232e3f988cb0c49 0x20363f9880d0c51) (w 0xc640ad806d0c45 0x162c18d835880db 0x186c20a86189357 0x1d2c4d5874c935b)))) (q (q (q (w 0x7bc30449ab8ea6 0x9bc0c189af8c3a 0x7bc42e49b184e2 0x246e48d86749367) (w 0x156a470c96511c1 0x19ca1bdc37f06f6 0x26aa1bfc65b1366 0x1ef42ad49658136)) (q (w 0xc2e147830a9357 0x1d7c26981610ee9 0x26c114874b10da 0x26d610881669367) (w 0x1bb637680790d15 0xd6a4dbc09500fd 0x20f427f87b70552 0x208c46749b986d6))) (q (q (w 0x26f604d86809377 0x1f233fc67f0e31 0x61442049bf89c6 0x1c43a649c1896e) (w 0x270e01c898111ae 0x140646a85010215 0x26ca3f2c7e503c9 0x12ec4ca49b38962)) (q (w 0xd6c2348358932b 0x7bc19b847a88d3 0x267c32b49c5897a 0x1a1c0f786e8933f) (w 0x1ffe3ff8684938f 0x23224e4c38d0945 0x27c26448c9897a 0x22a441b409d813a))))) (q (q (q (q (w 0x80e3d98202813f 0xc8a17dc2fb00fd 0x21f23d9c321126e 0xda42ed855b07ae) (w 0x158c3a989c30996 0xe401987b300e2 0x15fc26b85e1066e 0xdac3a945db8bf2)) (q (w 0x21122edc3370bb6 0xdbc41547b3825e 0x264151835c9057 0x1a9c41586448547) (w 0x21f6080892e908b 0x22a637188590e19 0x1c6c38b800f0e31 0x270e19b8758926f))) (q (q (w 0x1a94354893b0d59 0x250e4a1866e9277 0x195c339808d0fad 0x1c823ebc6ad0e4e) (w 0x1c5a4e5c4b9095e 0x19d24e6c6a9025e 0x19724e7c6af0eea 0x1aa24e8c69d007e)) (q (w 0x23442848e791ce 0x27561a386ac93a7 0x275e31f83470e4d 0x20b24eac9d50c4d) (w 0xe0432b49d980d6 0x161c48b49db8e4e 0x37c47845878176 0x1cfc18b88b891e3)))) (q (q (q (w 0xf443ae82e3055e 0xc5e13b87530bf2 0x1bfa45cc9cf0dfd 0x1c624e7c6af0136) (w 0x207c38e47d78fae 0x4bc38d471d8e42 0x1c7438f49dd8d5e 0x274404d86dc8e3b)) (q (w 0x277e05e80b9007e 0x18b24f0c3d10be9 0x23c35049e385b2 0x20ca4f3c64513cb) (w 0x14cc27b827b081a 0x17d422b845903fe 0xf4444c85e10e8a 0x182a0ffc4d70b96))) (q (q (w 0x1ce4326445781ca 0x1dfc0b34533905a 0x1dfe226875c8e8b 0x1b2303c15d0c0d) (w 0xe7c479406d83aa 0x23ce1cd890c873f 0x25aa16ec4bb05b9 0xe74151490d8722)) (q (w 0x1da625d87688547 0x20e244cc4ad1131 0x12cc2d14395872a 0xe861d088fe8b47) (w 0x20121cbc3970f21 0x3b44c243998732 0x1e46257885a81db 0xe521d1c3a311e9))))))) (q (q (q (q (q (q (w 0x12bc4bc4395896a 0x20e61cd8916900b 0x21023fbc4b70fed 0xe443c84841896e) (w 0x11a61cd84688723 0x111a1cdc39b0ec1 0x54c0a04447895e 0x1d864a3866a82a7)) (q (w 0x1e462fa881f1265 0x216e32880910ded 0x1a7e34f83370d45 0x1c742fa87910e21) (w 0x1c2c19b86f28e23 0x1c7618b87148de7 0xa261e1800d0511 0x12423c8c3bf0901))) (q (q (w 0x8cc2f4449190d2 0x12602482cc8bd3 0xd7a34fc69f0d59 0x1dfc35548698712) (w 0x1aae35786a90d4a 0x1b0247ac2d9073d 0x18a247fc6c50efe 0x245e31c863f12ea)) (q (w 0x23fe35d88ff0d7d 0x18fc31a877f0c75 0x1c4447f81fd0c72 0x1a844ba86b68c77) (w 0x17223bfc71d0ac6 0x9dc157837908b2 0x24543ac85f502ee 0x1aa431c81fd10da)))) (q (q (q (w 0x19e435f87210e1e 0xd1c48b89d488b3 0x954130863b0cf2 0x1d4c444877e8c77) (w 0x18ec21b825508b2 0x1166130825b0cf2 0x21b431dc8af1161 0x1f4c2a188990ab6)) (q (w 0x1cd4314851909ae 0xd0c4ea89d70e6e 0x96c22c8347067a 0x1e9a1a3c3a504aa) (w 0x233c449882311b6 0x11d41eb84598ea6 0x1d7422785588e6b 0xb7c171822501de))) (q (q (w 0x9dc4ca87150e4a 0x1c8c39a473792ea 0x7dc39b87210e1e 0x1aac47f871103f6) (w 0x95426b85e10cf2 0x20436446ab84b6 0x1c8e19783370103 0x1aae13083470d56)) (q (w 0x59435e812707f5 0x3ec0c083ff0802 0x7fc3e9879d07b6 0x3ee35d86c50a32) (w 0x25d4247890b0d49 0x26543a985cb0e3a 0x21c07d843709ae 0x1aac33c81d504aa))))) (q (q (q (q (w 0x1b4c130825b068e 0x1292043c3470e46 0xd9c110890b07fe 0x1d4c3d385cb0896) (w 0x3ee0c284d70eba 0xb7c0fd81f71259 0x172c3bd87691216 0x61426b89950a86)) (q (w 0x19e407d833d0686 0x7fe12a86b081f7 0x7fc04380fb0d9d 0x3ee19486c8810f) (w 0x21e13080870da5 0x23642fa82250b91 0x135c2a181fd113a 0xd1e04386d683ff))) (q (q (w 0x1fa1edc03b0535 0x22fc03b80710502 0xc044c74281917a 0x2164140866287f7) (w 0x1b844cd866a8503 0x13960fd84e4891f 0x32433a85db1171 0x1abc3ea81ff0c7e)) (q (w 0xda419b83a50d8a 0xd541fa41ff86d6 0x4bc40487e70442 0x19e21fac1a106ce) (w 0xa8c33141ff83fe 0xc0442c88a90502 0x19c44cd86e68503 0x1b24162848f0502)))) (q (q (q (w 0xdac167826306a2 0xe941d483ad06d2 0x160c26984d70b2a 0x1a6c33c874b0b16) (w 0xd44364428184b6 0xe94140848f866e 0x7fe0ff87148503 0x7fc36883f50891)) (q (w 0x16e426984370d92 0x16541d4869b107a 0x19e426b874b0ac6 0xd4412a825b0502) (w 0x4fc1d2848f074a 0x17220ffc26104b6 0x22bc23a8493029e 0xde4226822910da))) (q (q (w 0x135c2f685e10a86 0xa063aa8753055e 0x1b2a1fac2610cf1 0x157418541ff83fe) (w 0x22bc0be88db08b2 0x1d543a9886d06f2 0x160c26b8543066e 0x9ac3c8430b8e96)) (q (w 0xffc4e184751232 0x88425084a30896 0x16e426b85e1066e 0x1fea22cc12f107a) (w 0x7fa2edc4d70a86 0xa0436746ab86ca 0x1a6c36a86d90d62 0xe9412a825b091e)))))) (q (q (q (q (q (w 0x4bc22c875e8503 0x1b4434d86b10d9e 0xd9c04586c908b3 0xa0435583f50ea6) (w 0xd42373c25b04aa 0xe9424786e7074a 0xa061a382810f16 0x1b6434d830b0d61)) (q (w 0xd9c22c430b86a6 0xc2c19b808b0ea6 0x7fc12d86790d92 0x9543558281086e) (w 0x7fe13083a506a2 0x9840ff825b027d 0xa061db870683ff 0x1e8217dc30505f5))) (q (q (w 0x98409f430b8f86 0x19841ce86ca86a3 0x11661d780c0873b 0xc9a05ac7990169) (w 0xd7c1ce448f8692 0x1aae0708640873b 0xe72036c06d0cc9 0xe76398832708b2)) (q (w 0xbbc1ce80c70659 0x1df2060c0c1075e 0x30419340c7834a 0x11c19640c1894e) (w 0xb140604047873a 0x6963b986c88183 0x1a1c30482dd0d25 0x3064a580c085bb)))) (q (q (q (w 0xd7c0d2804705dd 0xe2440840478182 0x69640686828183 0xbbe25984ab0e41) (w 0x1c6c37588390dfd 0xdfe023837e873b 0xebe25584ad0e3d 0xd66023809b06b1)) (q (w 0x1d2a22cc02f0c3d 0x11c3a944a7808e 0x1b9e065860a8ccb 0x225238ec04710d9) (w 0x20f43a9895d0f5e 0x4042884723808e 0xf9c1024511808e 0x13ac3cb8446840b))) (q (q (w 0x13fe02384fe888f 0x1c9a398c0e10c3d 0xc4307473585de 0x1b7416c86fa8e6f) (w 0x1d4e25786648e97 0x1dce37a899b0cd1 0x19ba26bc04709ad 0x131a3bfc66305b2)) (q (w 0x1e6410e479183ee 0x1b3425a86d68fab 0x1db63b686be8ff7 0xea2408c8cb04e5) (w 0x11c3d343a9808e 0x182c04789668f4f 0x1a7435386450cba 0x2176023885c90db))))) (q (q (q (q (w 0x1cd2444c0471329 0x21bc33143af875e 0x40430447358c96 0x11c2c348958c2e) (w 0x1b7c25786ea8b0f 0x1e9602387a49133 0x227638781010d25 0x22a64e589a90e15)) (q (w 0x17e2125c0470495 0x11c42045f9808e 0x208602388209083 0x1ba245cc06311d9) (w 0x11c05c480b9016 0x2f602380bc8173 0xeb218fc047063d 0x11c05d43ad808e))) (q (q (w 0x2de02380b68177 0xd6a3b8c0470ee1 0x11c1ab435b808e 0xeae02383aa86af) (w 0xc92191c0470645 0x11c1904325808e 0xd76023835c8643 0xafa3bdc0470ef5)) (q (w 0x11c16042bf808e 0xaf602382bc8583 0x1d3a161c0470585 0x11c3c4474f808e) (w 0x1cf6023873c8f13 0x20923e2c0470f89 0x11c2944825808e 0x2076023881c8a53)))) (q (q (q (w 0x20b240fc047103d 0x11c2a7482d808e 0x1d6602387588a9f 0x12a22b9c0470ae5) (w 0x11c41e44a9808e 0x17ee02385fa907b 0x2202443c047110d 0x11c3f34881808e)) (q (w 0x1d36023874c8fcf 0x21fa015c0470055 0x11c145487f808e 0x1d5602387548517) (w 0x231247fc0471209 0x11c2e648c5808e 0x1d6e023875a8b9b 0x1662453c047114d))) (q (q (w 0x11c48f4599808e 0x1d76023875c920b 0x13a2fbc0470bed 0x11c2f7404f808e) (w 0x14de02385368bdf 0x14aa3cac0470f29 0x11c13b452b808e 0x1466023851884ef)) (q (w 0x25d2404c0471011 0x11c1164915808e 0x2fe02380be845b 0x2592240c0470901) (w 0x11c3d44917808e 0x247e02389b88f53 0x20d23afc0470ebd 0x11c4644835808e))))))))) (q (q (q (q (q (q (q (q (w 0x24b602389b29193 0x230a4a3c0471381 0x11c4b748c3808e 0xc5e02383169297) (w 0x1c423a2c0470e89 0x11c4f04711808e 0x131602384c492cb 0x2762299c0470a65)) (q (w 0x11c2fa4967808e 0x25ae02389de8beb 0x7fa41fc047107d 0x11c4d341ff808e) (w 0xd1e023834692df 0x220a043c047010d 0x11c2104883808e 0x17ce02385f28843))) (q (q (w 0x176a41dc0471075 0x162c2534047808e 0x25d62c183228bb7 0x1b60ad806d0cb5) (w 0x56e36c84b10d61 0x94c4bcc2550379 0x19e24c2c46302b6 0x261436a498f84ca)) (q (w 0x1a6411987a0930b 0x1e8636286bd0c8e 0x38c4cac0a906c9 0x1cd24d3c25904a6) (w 0x1b6c37586dd0602 0xa741cc86f08db7 0x200412a865a8733 0x8cc462858d09aa)))) (q (q (q (w 0x1974180827906ee 0x3c33386410cea 0x200412a868a86ef 0x259c11984eb0f2e) (w 0x3c32686ff0c62 0x3a44c283770046 0x1bc64d380d701c6 0x111605c87390889)) (q (w 0x24c4141886f0ca1 0x206c18083190db6 0x13b43db857f064a 0xc04452844509d6) (w 0x26144d38377001e 0x1a821bbc0d701c6 0x1b2276c9a70de2 0xc64276837704aa))) (q (q (w 0x1b221bbc0e901ae 0x1b6e1bb84ed864e 0xddc36d83490d91 0x1b6e12b867886ef) (w 0x2f21bbc25306ed 0xd142ad46f1805e 0x16a41fa433f867e 0x233439780ba868b)) (q (w 0xfc1604735811a 0xb441b583aa918b 0x24c604680ba919b 0xb44b3c98b0179) (w 0xc3c02d807e9317 0x2408a87f0934f 0x5a40b38053002e 0x13cc28a80bd0176))))) (q (q (q (q (w 0x228c20847f1838a 0x46c4474411825e 0x9cc3f88270911f 0x134c05c47f18a9a) (w 0xcae1a6832a9353 0x20f24d9c4f30951 0x153425449b98f5e 0x270e09787e69383)) (q (w 0x1caa023c4b7008d 0xbb4165472b830e 0x272e22686c48597 0x2082086c10d0799) (w 0x38430649d98602 0x27862c188be93bf 0xfc24f4c30106b9 0x39c30d45bd8b7a))) (q (q (w 0x1ac425e86cc93d7 0x1ac425d86d293db 0x27c612e814093df 0xb144f782ed13d9) (w 0x1c0c25e86bc93e7 0x1a3425e868293eb 0x27e643489ec93ef 0x27ee36b84b70d61)) (q (w 0x21641ff88710b01 0x16061db828310ca 0x22608081af0111 0x27b242cc9f30d8d) (w 0x52c10d43b38766 0x232c0d2486582a2 0x1b2c2c086ce834b 0x216436886c9114a)))) (q (q (q (w 0xd2436a83b3065e 0x56c43489ed13f6 0xece0ad878b13da 0x10dc2c0c98513f5) (w 0x18321d9c9ef0766 0x6bc0f2487181ce 0x15941db88569197 0xc44c748578602)) (q (w 0xecc43d86c893fb 0x1b2a2c0c5810602 0x16062c0815b10d2 0x27b2044c3b70111) (w 0x204c2ea45818b02 0xd5a2eac29d076e 0x1b3c14e83b70b7a 0xd9c1c486d10d96))) (q (q (w 0x10541ff842b076a 0x216c12f86a48b7b 0x15b44fe82be9027 0xb3c409835d0b12) (w 0x33406a83b50c2e 0xa742ea88c1114a 0x261445285bd07fe 0xecc4f7858113da)) (q (w 0x105436886cb02b6 0x56c434815b13de 0xfe4368481393da 0x304365885710b7) (w 0x127422586cf09da 0x3064c283b5059e 0x1b3c365885709d9 0x10b43c582cf0da2)))))) (q (q (q (q (q (w 0x3042258389130a 0xecc4f789ed1026 0xf1c1d9847f02b6 0xfa41db885a8183) (w 0x112c36784ed0506 0x1a6a1f4c3e3079e 0x1a1412f86d1024a 0x99413183f90cf2)) (q (w 0x79c367846d0836 0x3041f483e30906 0x27bc2c089851026 0x18aa060c9fb0766) (w 0x183c32480e71096 0xa741ab858d09e6 0xd9c4fd89850602 0xbc365815b071e))) (q (q (w 0xc92092c0c10cc2 0x1edc2bf835d0166 0xa0c2b285690ad6 0x229430b4357853a) (w 0xbc309830106ae 0xed416782f30cc2 0x261406083b3024a 0xfe2092c9ef13f6)) (q (w 0xbc1abc619135a 0x106c1da82f30cc2 0xd5e20d835687c7 0xd5c0cb89870da1) (w 0xec401f802f0cf2 0x56c09283e30cc2 0x27b44f780c10766 0x56c4fc83b309da)))) (q (q (q (w 0x56c1c489ec824b 0x94620b8250832f 0x190a0cbc19706bd 0x1b44fb808f01ba) (w 0x2f442180bb0dda 0xecc1028197024a 0x27ec4f780c10cc2 0x1e6c14e89f486af)) (q (w 0xb0c16783b50f0a 0xd5c277856d073e 0x4941d9815b0506 0x27ec4f783e7032e) (w 0xf8e1d984ec86af 0x4741f183570d9d 0xecc19383b313f6 0xafc1cc86ca86af))) (q (q (w 0xb3c05e84ef0ada 0x484105843500da 0x22ac09184870932 0x198410283e7024a) (w 0xd5c193811d0182 0xecc4f789fb032e 0x2384324411d82b6 0x21b2090c38f0cc2)) (q (w 0x198412385870136 0xed4251825105e6 0x3041d989f30242 0x56c20b89ed024a) (w 0x1b3a090c3ed13de 0x55c22584ed10ae 0xed4251849d059e 0x26141d9812106ce))))) (q (q (q (q (w 0x56c20b89fb13da 0x56c20b885b13de 0x1054368412193de 0x16f42ea412390b6) (w 0x229427686cf0602 0x27b44c2812307fe 0x56c1d989ef13f6 0x143404d869a82af)) (q (w 0x1b3c07a82831226 0xa740ab88a509da 0x56c09086610246 0x47409280c10766) (w 0x65c36589ef13f6 0x135c44840c190b2 0x48601680ba823b 0x1ef2091c3010649))) (q (q (w 0x1edc269855b0546 0xda41b5831b066a 0x1d5441e84a70e9e 0xe4c05d412589fe) (w 0xd941af808b06ce 0xb3401281250d96 0x1b34167885b09da 0x944d5412585da)) (q (w 0x6c27682cd066a 0x134c44683f107e6 0x20f425383130b72 0x1b541db84ff0eaa) (w 0x105421586d10f76 0x1b34330812507fe 0xbb416780c10d9e 0x1a8c2bd864e8037)))) (q (q (q (w 0x1a82092c0c10d72 0x6a0abc533088a 0x17e200dc2c5114a 0x1aca0adc43f0fb6) (w 0x1f4c3bc4197938e 0x14b2102c5fb023a 0x160c192420b9352 0x9464dc8492848f)) (q (w 0xfc25384d30175 0xe4e21e883c86af 0xdc41ae82a3136d 0xa1413e87b706e6) (w 0xa7419c883d0b26 0xaec192427d8602 0x17ea142c35d016e 0xbc421843258ada))) (q (q (w 0xdce12e867886e3 0x17ea1ccc8190bf5 0x12b412843b38ba6 0x12ec3d242518802) (w 0xf9e079841887c7 0xf121f4c1190b65 0x94c060441783ae 0xe6614e83988833)) (q (w 0x1a0a215c7b90ce5 0xa741ae42dd85ba 0x1a1c3488301085b 0x26e424b44318d16) (w 0x18244e98642887b 0x35c07580e30cb6 0x3043b786b688ff 0xc09687e88907))))))) (q (q (q (q (q (q (w 0x1d3405d821b0026 0x20f43cb84a709a6 0xcc419a855a890f 0x14361928564893b) (w 0xb5e16b82d30ab5 0x14b6257838109fd 0x14ce04882270ebd 0x129a2b2c1910f4d)) (q (w 0x15ae141856992ea 0x10f22c0c1910e39 0x11342fb443d8452 0x6240c687908b1b) (w 0xc7a2d9c27104de 0x30441e45bd85f2 0xece1d983f68bab 0xfde35681ef0d31))) (q (q (w 0x190432684e90c89 0x120e24186a08edf 0x120c3b7808f06b5 0x12a441e854d0f6e) (w 0x1bec04d86a88edf 0x1e16159840e8ef3 0x5923c8c1af0fcd 0x23405a4165830a)) (q (w 0x149445040b58bd2 0x270445045259292 0x1e9611180ee8f37 0x1dd23dcc2f11239) (w 0x25dc05d47bb9366 0x1d40f481eb044a 0x1d3c08e87a709e6 0x1ef613480c10952)))) (q (q (q (w 0x257c10c8223098d 0x25644d148138166 0x204c3a6854f1033 0x30425484d50106) (w 0x53c3c2481384d2 0xd401d88129097 0x1ef411281eb10af 0x135c2a1827104e6)) (q (w 0x9ba3dec2690182 0x44c08b81df041a 0x20ea42cc2690182 0xb43a2485b80d2) (w 0x21b601f82c290d3 0x56a43dc02d0f11 0x12e4334415b876e 0x1f3c38048918cde))) (q (q (w 0x22ae0c2880e8f9f 0x1be2091c2830245 0x30425348299052 0x1c840c286c49183) (w 0x244e48d866891c3 0x19ac3e689410ba9 0x24c433a46718ce2 0x21ea3e6c6af0cb2)) (q (w 0x19d233dc6150cf6 0xdb448b487b895e 0x247614b888e9237 0x108a4a0c8a50da5) (w 0x1b5a4bac28f0526 0x21a24c2c6d30966 0x12ac3744869811a 0xd6421c8804930f))))) (q (q (q (q (w 0x1edc3d782191347 0x1dd404d84eb0f2e 0xfec35b49a986da 0x1af435d86b50d82) (w 0x1aec0ad86c08d6b 0x27320adc0c10d7a 0xddc06046c1830a 0x228625888a086ef)) (q (w 0x7fa2d4c4bb0b51 0x12dc27241ff896a 0x1396058896a896f 0x20fa292c4b10a49) (w 0x12cc2f9483f895e 0xd1625d83448be7 0x1082043c4b9010d 0x52c2084421897a))) (q (q (w 0x12ee25e87228823 0x1dba177c2ef0e21 0x30413844bd8182 0x1cb42a1871184d2) (w 0x11b40ff4723817a 0x12ce259896483ff 0x10f22c6c4ab0b19 0x12e4441443d8962)) (q (w 0x21e23680868963 0x12f2177c46d05dd 0x36430f44bd8162 0x28c00888428edf) (w 0x1ff63fe865a8147 0xa7a0e6c2310399 0x1872118c931011a 0x1aba441c61f0956)))) (q (q (q (w 0x27924b2c6ad0956 0x116433a496b8046 0x1964256865488b3 0x16741d686ee9357) (w 0x111c42a46ef8b06 0x1a434544478452 0x273c1ce49ad8c62 0x7f4356439d8cea)) (q (w 0x26c34e49b38c4e 0x10b24dbc6630dba 0xa7c027442d8136 0x216c35149b98046) (w 0x19a437a868d0c66 0x13c4f380ba9383 0x271e03484c4809f 0x13fa43dc87b0cd1))) (q (q (w 0x56407a49cd85b6 0x1c2439988c682b3 0x19ca399c7c10e0a 0xfdc34047c18ffa) (w 0x1afc0f7871e87ef 0x12c438f47fd8d26 0x274e0f488b0918f 0x1a624f2c1ef1141)) (q (w 0x1adc359860d0736 0x19a21cdc65f0182 0xdb4375462f8c5e 0x19bc01f86e493cf) (w 0x191411d86ae93db 0x8a425d423b8f86 0x279e4f386dc8f87 0x1e4a18fc283063d)))))) (q (q (q (q (q (w 0x6bc39247938452 0x86e10d821d0452 0x1c9634780790cd5 0x27be35f82d90d65) (w 0x233a4f9c2d90d51 0x27d61d483ad05aa 0x125c469814f098d 0x9c6138826f022e)) (q (w 0x5c4fbc1450a11 0xe124fcc219042e 0x176c41c43858566 0x240620089008bb7) (w 0x1a8404782790c89 0x89c35940238046 0x2144304408f8c96 0x129c03c84d30d0e))) (q (q (w 0x4bc3af42798e9a 0x184e070861293f7 0x18c631881ed0d6d 0x1ff24dec9bd0d15) (w 0x27f6060826f0b52 0x26aa4ffc185084d 0xa241e04a0186ee 0x190c12a86468513)) (q (w 0x1c22501c1f303fa 0xdea463c6e9118e 0x28161d585e3066a 0xff2501ca030c41) (w 0x260c2634a07827a 0x260e0f481eb11aa 0xfc2039c0730b75 0xf0a2ddc2a90562)))) (q (q (q (w 0x24a208dc11b022a 0x17da1e1c6c3101a 0xedc35245f7895e 0x243c348480d8d4e) (w 0x24a60978766921f 0x9da504c0dd0c01 0x26c1ae4a0b866e 0x181c4074a0d8602)) (q (w 0xb43f846078d7e 0x374328480f8306 0x19b2508c635141f 0x284e335866707f6) (w 0x285630d802d0cdd 0x12a2377c6ef094d 0x2454385480f901e 0x18e250bc6a30e0a))) (q (q (w 0x286633787790f1a 0x1ae430687710d7d 0x12d425789368ee3 0x107c21e49378182) (w 0x9da21ec71d09fe 0xe4250dc185040a 0xe4642e866508e2 0x124250ec0e70c05)) (q (w 0x12460fb81fb08e6 0x1ddc3b38981129d 0x14441dd494f825e 0x131c07784fb1302) (w 0x218c4a7817b0302 0x176c36f417b825e 0x99433941818e06 0xa44ac43bb8cfe))))) (q (q (q (q (w 0x1662014c0bd0172 0x107e20e841f12ae 0x262a27dc8d912ed 0x3e443c459980d2) (w 0x8ac117880302d6 0x26e42dc879d06ea 0xfc27584ef0b0e 0x8be048812f1336)) (q (w 0x1d541b482d50ab5 0x1674466833f0cca 0x7e408e4375894e 0x15c1ae458782fa) (w 0x129c2c580950e9a 0x1d9615887648bb7 0x17a62f487991261 0xa12296c2d90a59))) (q (q (w 0xb02142c30300e2 0x71c42e4303863a 0x1e66458882304a2 0x1992431c29707d1) (w 0x3bc4498559067a 0x12dc0c482e505c2 0xb8626b8543115e 0x1d3442e820f0a9d)) (q (w 0x19da172c2690182 0x110a33bc25504c2 0x12fc1f281ab05fe 0x104c43c85c10b86) (w 0x1c0a78119083a 0x5ac2408293002a 0x16b42548515125e 0xab441e87ed0bf6)))) (q (q (q (w 0x2e20d5c3b70766 0x38430040a38146 0x113412840b98c42 0xab619288f28527) (w 0x200a17fc8610de1 0x8842e9849f07fe 0xa7441c87950b12 0xdac3da4589825e)) (q (w 0x118c36a462186d2 0x6bc47588e888c7 0x8b6097822c8de3 0x6bc0d181ad02f5) (w 0x17ec11685150ba6 0x112436a417b8952 0x18f400786388347 0x12bc31f84b50972))) (q (q (w 0x182401786868893 0x187401786e88f2b 0x201c33d86689007 0x1f9233dc6790972) (w 0x19ec50a8693113a 0x12e4346467b8cf2 0x112431947e58d26 0x74e10381d28893)) (q (w 0x21a2103c4b50759 0x18243488681025e 0x1b421d6c6790c86 0x12e449b44b5825e) (w 0x94c25a86a69073 0x261c37544b58182 0x187c256861a91d7 0x1a5c256869291e7)))))))) (q (q (q (q (q (q (q (w 0x19ba49bc0c104aa 0x18aa4a7c675095a 0x106434d495780d2 0x1c5225ac4b5025e) (w 0x18f24c3c701095e 0x1efc074863f0956 0x12bc30a49b98182 0x11240604a1f8c3e)) (q (w 0x20e641c87028893 0x95434684af0d2d 0x12ac34a4a218182 0x262c0348a238d2e) (w 0xddc4dc842b1106 0x2896060825501ae 0x143c267895703c1 0x3020b3c02d02ce))) (q (q (w 0x9540df850f92f2 0x18e20dfc0c104a6 0x59c01681871186 0xb44618a2282cf) (w 0x95421588831372 0x230e06080eb01ae 0x24dc4a7816711e5 0x35c07588c306ee)) (q (w 0x23aa0b3c0c101d2 0xddc215803f0592 0x23ca164c0251246 0x3044a7802d01d6) (w 0x2d439042c98592 0x255c4b3818711ce 0x38c0758a0111e6 0x24dc1d780c101d2)))) (q (q (q (w 0x95451140b5929e 0x5641b843af8182 0x226450f819f033a 0x1efc43d803f005a) (w 0x12bc35741598182 0x964060419d8d46 0x13541f0821c86e3 0xfca10ec5150a5e)) (q (w 0x16bc2df892f0fba 0x94c0ce81af043a 0x12d406086d5076e 0x4041b8887b1072) (w 0x304129850f1442 0x1964257864e843b 0x11240348788895f 0x119404486d48a1f))) (q (q (w 0x143c03081d30896 0x10640ce8869095e 0x66450f80f5005a 0x8740ba819b033e) (w 0x6fc25a80c10202 0x21ec51087bf1072 0x564262406186e2 0x22944c380610202)) (q (w 0x112403484b50f7e 0x2261b8887b1442 0x12bc046829f0a55 0x3041208249033a) (w 0x112404482211442 0x21ec452898700c2 0x22625a87bf06e2 0x2fc01680e5143d))))) (q (q (q (q (w 0x12bc364808d00f2 0x744124819d09e2 0x22410482210482 0x22944c380610182) (w 0xdc443d87bf1442 0x10640ce4199896a 0x287c09084af011a 0x144c26980e501b6)) (q (w 0x2240cc815902d6 0x22944c3810100c2 0x1efc510837110f6 0x271a030c4b50182) (w 0x220c2158101005a 0xddc4dc80d7075e 0x1a405f40898182 0x1964215802d011a))) (q (q (w 0x30407189b901ae 0xb41184121875e 0x12ac44b871a82b3 0x12d44b287d7035e) (w 0x265c00e4199875e 0x83c0e1801f0332 0x48432c81670106 0x16e43eb84ab03e6)) (q (w 0x2f407f84eb0f2e 0x5e40bf8069098a 0x2241d789650856 0xddc4dc8a251106) (w 0x106c25a80e301d6 0x96403082c904a6 0x206c363401d8182 0x7400787fa803f)))) (q (q (q (w 0x18600f800f8182 0x14e4180858b06b1 0x35c33040838f66 0x192411786608113) (w 0x1b441af869b0d96 0x94c12c80e30d0a 0x122420d80c104aa 0x48600e800f00c2)) (q (w 0x94c34d80910b11 0x30436886cb0c92 0xe3c24c8061003a 0x7409083670712) (w 0xec42514091801e 0x4860078091003a 0x244090884f0181 0x486073862a8123))) (q (q (w 0x2fc307816780d2 0x22401f808d02b2 0x1a6c06082550d0a 0x884121824f0c92) (w 0x30400e84b50122 0x1a8a007c00f00c2 0x193a00ec6a90972 0x1aa2030c6550972)) (q (w 0x26ac3e68931095a 0x30406b80e3129e 0x255c26240899152 0x3c4a78937096a) (w 0x3c45480c101ae 0x2fe06b865a8123 0x5e6479802d129d 0xb430a84b91429)))))) (q (q (q (q (q (w 0x3dc1e6417f9122 0x37c0bf867b098a 0x224425a815d04aa 0x37e00780c104b2) (w 0x184295808d0fa9 0x224425a806901be 0x7436a81af04b2 0x37e00780c104a6)) (q (w 0x5fc04687d51261 0x112406d80e500c2 0x96444884b501be 0x94c00e86d5035e) (w 0x9540de800f0182 0x13b200ec0c104a6 0x1b2c04186c90692 0xe2434d8661035e))) (q (q (w 0x30412c825306ce 0x1441e386ce80c3 0x11f422584a307fe 0x25e436a80610942) (w 0x20e00e80c104a6 0x3ac30588e71315 0xd3c1a4806d0106 0x96400784b504aa)) (q (w 0x20e00e80c104a6 0xed4075804905ed 0x3dc06240df8182 0x3ac33589430792) (w 0x1b432e81af00a2 0xd3c1a4847d0106 0x12841ff844b01be 0x25e436a80610946)))) (q (q (q (w 0x9541298259003a 0x3c25a815d0182 0x61c2cc8924803b 0x1c5c25a80eb0c32) (w 0x3040748637001e 0xeb200ec01d1072 0x18240c380ab04a6 0x30412a800f0d26)) (q (w 0x38c321405182ba 0x3c3f280eb00a2 0x2fc00e80c104aa 0x30412a801d0fca) (w 0x26140608275001e 0x8cc0ac401d801e 0x262c39588e70e42 0x2d427781dd0f3a))) (q (q (w 0x23cc49b84b50112 0x2444a780e31356 0x3a407580d702f2 0x74060800f1152) (w 0x862007c0c104a6 0x4fa00ec22b0352 0x304007815d04a6 0x12a4007c0c10db6)) (q (w 0x186064865680a3 0x1afa041c00f0e9d 0x22636286bd0526 0x14dc41085ed10bd) (w 0xd5a048c00f09ae 0x24b434e40b5801e 0x2fe05a86eb0dba 0x177a060c14f081d))))) (q (q (q (q (w 0x25414240c58136 0x1aa442686a481bf 0x6bc0f489f881d7 0x1cdc3634159822e) (w 0x198401f86c682f3 0x61e490867282ff 0x9ca0ccc1b90da9 0x3c1d4419b801e)) (q (w 0x67e0078478833b 0x11d20dcc00f08f5 0x3c23b41bf801e 0x74e007842683a3) (w 0x125a0eec00f0845 0x3c2124209801e 0x8ae0078492843b 0x1252117c00f0755))) (q (q (w 0x3c1374231801e 0x90e00784288483 0x1992124c00f0e79 0x11ac36a424f801e) (w 0x9ce007874884df 0xce213ac00f0a9d 0x3c26b4285801e 0xb260078758853f)) (q (w 0x17e217bc00f10ed 0x3c41e4339801e 0xd3e00784a68693 0x164a1abc00f0bf5) (w 0x3c3f34359801e 0xdde007874c86e3 0x23621d4c00f0bf9 0x6f436a43ab801e)))) (q (q (q (w 0xeb60078754837b 0x1d6a0e7c437039d 0x3c45343af801e 0xf2600784fe8763) (w 0x14da1cbc00f072d 0x3c4044419801e 0x109600787a68847 0x3b2213c00f08bd)) (q (w 0x3c24040ed801e 0xdfe007837e8853 0x1f62215c00f122d 0x3c3d44449801e) (w 0xe8e00783a288bf 0x1d7a232c00f123d 0x3c3b5446b801e 0x11de007883488eb))) (q (q (w 0x24ea23cc00f0f0d 0x3c4a5447b801e 0xc5e007831688fb 0x17d2177c43705dd) (w 0x3c4b74481801e 0xd1e00783468927 0x144224ac00f1075 0x3c4084497801e)) (q (w 0x128e00788208933 0x2332253c4371015 0x3c3f844a9801e 0x12b600789d88957) (w 0x15ea08ec00f0239 0x3c39a44af801e 0x12e60078790896b 0x216a243c00f090d))))))) (q (q (q (q (q (q (w 0x3c4d844c5801e 0x816007820489af 0x15aa275c00f0b65 0x3c13e44ff801e) (w 0xece00783b284fb 0x14321ccc00f0731 0x3c2b4450d801e 0x1446007891a8a1f)) (q (w 0x56a289c4370d69 0x3c4ba415b886e 0x6ee0dd86d48a6f 0xe4a2a7c4370ce1) (w 0x3c0e64393801e 0x9e60078278839b 0x1592299c00f0a65 0x3c42e4565801e))) (q (q (w 0x15ae00785ce8ad3 0x270a2bdc00f0f25 0x10dc10d4589801e 0x164e00787ba8437) (w 0x28122ccc00f13e9 0x3c4e045af801e 0x9c600782708b67 0x161a223c4470da9)) (q (w 0x3c4074587801e 0x173e00789fa8b7f 0x10f20c0c00f0301 0x3c4e6443d801e) (w 0x17d60078a1a8bbf 0xdd21c8c00f0721 0x3c4ff4375801e 0x13ee00784fa8bf3)))) (q (q (q (w 0x10de00784370ddd 0x1e622edc00f0bb5 0x3c17045fb801e 0x6ae00781aa85c3) (w 0xab22fec00f0f35 0x3c43542ad801e 0xc9600783248ccb 0x5ea116c00f0459)) (q (w 0x52c3b3400f801e 0x15642da80ef07be 0x17e412182b30532 0x5ee0c287d30f3a) (w 0x89410a81450e21 0x7ac0f481d9098e 0x1aa210ac4d50a9a 0x285c35c43df8eda))) (q (q (w 0x19c60c8811c8bf3 0x15a233dc29f0bd9 0x6bc13a46b583da 0xd5c1db89548dab) (w 0x1bd419b86fc8ddf 0x1cde114822a8e6b 0x24ba074c0e912ad 0x247410e473d87a2)) (q (w 0x21f4340421d83a6 0x24fa3a4c6a70d4a 0x88c1b4874d85c6 0x4742b483ad049e) (w 0x1d5643e86828e9f 0x1af23acc5d908c1 0x1a723aac6bb0eaa 0x1d6e35486a30962))))) (q (q (q (q (w 0x1a4a3afc1af0b11 0x35c0d2476b8962 0xe14115476d81a2 0xce21c2c44d0a76) (w 0x27a23c3c8bd0afe 0x26405d8789802a 0x93c1478621097e 0x1e1c038807704ee)) (q (w 0x1e461a7858b09a6 0x17f634085fd0d2d 0x85a3c9c36d0791 0x16b41ab43bb8776) (w 0x1e6e04583648f33 0x11823d3c1ef0481 0x13342ec85b7082e 0x105e0f481eb09ee))) (q (q (w 0x4923d4c17d08cd 0x1d0412047bb8f62 0x77a3a0c1ef03a2 0x196a3dfc1e112a2) (w 0x1f56340868b0b26 0xbda304c0e70c11 0xc0414542f78b6a 0x224c49c82f68517)) (q (w 0x1dac34642f78d2a 0xcd414d476b8d0e 0x1f76112897c8fb3 0xd3a3f2c9a10e11) (w 0x2243614247848e 0x8ec2f286c48113 0x1f9e33d87f88bcb 0x7723f8c4010ddd)))) (q (q (q (w 0xcbc0df47fb859e 0x1d363a683c89013 0xd7a405c91507e9 0xfd2054c0a90716) (w 0xf8c34c480f830a 0x1bcc39348118d52 0x179411d86988de7 0x1c844ee872a8477)) (q (w 0x208609784968bcb 0x1a2c34089630d2d 0x1bca32dc65b0d1a 0x1bce0e881b9089a) (w 0x8a445081591145 0xc9619282c2906b 0x199209cc1470271 0x1ac1244665865e))) (q (q (w 0xd404c80ba80d7 0x926032893c8133 0x18cc334806906ed 0x2ec397819a9073) (w 0x67c22883e88e5f 0xb44117419f8372 0x20ee4d383208373 0x1d3241ec8410d2d)) (q (w 0x62c0c7823d06de 0x6140be88788e9b 0x150c4fe484f829e 0x65c1f1485b853e) (w 0x39c403485d8dca 0x17cc1e882d905ba 0x5a424d88410d1e 0x6141ab879d0fa6)))))) (q (q (q (q (q (w 0x9a41f181a510ba 0xb64073868c85bb 0x61434a868f0be6 0x69224dc269034a) (w 0x5ea0d2c26901ce 0x231c16c88470626 0x251c0f581a50f62 0xb7401889af0936)) (q (w 0x16741ab83e3038a 0x9a442e885b069e 0xf401b84be8063 0x2d400b895e806f) (w 0xf412f866e807b 0xdc0b5820d0d52 0x210402a81c311aa 0x1c7c3fe81e303be))) (q (q (w 0x21740188693113a 0xd5c3ce8339099e 0x1332018c26910b6 0x15820bdc3750b0e) (w 0xcd40088095000e 0x1e1c0418377048e 0xa440df41a58602 0x182a0f1c3d70782)) (q (w 0xcdc10342dd81aa 0xf5e4af8620840f 0x93c26982d50132 0xab224dc34f075a) (w 0x15861d386210522 0xb0c26182d510e5 0x20c2b78075057e 0x82c0f042c3869e)))) (q (q (q (w 0xc9c1a685548417 0x17ce0b089308b0f 0xae628782b90759 0x7942f881050991) (w 0x10a22f8c0790b3e 0xd5c3ce87ef133a 0x201e1d183f48f3b 0xb44141887f0791)) (q (w 0x132c282849d0212 0x25c01d82b90992 0x15bc1d183770106 0x16fc33c485d869e) (w 0x82a434c26110bf 0x82e3548779035e 0x1c1e14e88750e0d 0x15c404c802705d5))) (q (q (w 0xda431083e512be 0x15c6055896a87cb 0x11fa011c0b10045 0x106c043447f84aa) (w 0x21ae4da8710810f 0x134c2a685150176 0x11aa439c8c100a2 0x279438c4875811a)) (q (w 0x1c6c34886bd0d4e 0x1e663cc892e90ef 0x14243cc08b0169 0xfc33c44ab8956) (w 0xa3c15789a690f7 0x1bfc2c9867490fb 0x1bfc2c986ae9107 0xb2a448c67504b6))))) (q (q (q (q (w 0x220a165c891004a 0x96c33a86af007e 0xfd413182cb0dd6 0x220e2a183448597) (w 0x131a448c80b0df5 0x109408e823903f6 0x225e14f8543115e 0x48c141889f1349)) (q (w 0xa8615088ba9133 0x116c02f81a70395 0x13e426c822303ee 0x17e08385030986) (w 0x1bbc1f983bf084d 0x9ac266884f0bba 0xd5c2e982290446 0x24641188412834f))) (q (q (w 0x74416483bf0626 0x17043da81f708b6 0x173c02c84bf11ca 0x174c14f85ed0846) (w 0x5c10c41cb86ae 0x7641bb4219842e 0x25c438844138832 0x16b43ed8416884f)) (q (w 0xce408e83b7044a 0x210438e842506ae 0x1a4105445b8e2e 0x4c284484f83da) (w 0x12e42c98225113b 0x7a40f581af0832 0x4cc42c8812914f 0x12e42c985430a5e)))) (q (q (q (w 0x1c3c22d829f00a2 0x161e2c388a98e2e 0x1bec2c382250ad1 0x82c03a884f0c72) (w 0x6bc3bc87a30d92 0x7cc316420b8d52 0x4f42f341f38dd2 0x5b60b683cc8b0f)) (q (w 0x5b40a1c13f0285 0xf9a3d1c25b02db 0x91612288a50b0e 0x4f43c5810f07d5) (w 0x3c4079824513e2 0x3d2078c16d0f46 0xf1c1e6813b023e 0x1e8c0b680f38bce))) (q (q (w 0x87c1b240f181e2 0x6640d140f582da 0xcb403181e4821f 0xecc36484cf0876) (w 0x43c13e83590672 0x5bc16686c7053a 0x179c1e686d101ee 0x5b4093858701e6)) (q (w 0x1b341b687a30d0a 0x3c436c80f50d96 0x3ce08780f2823f 0xcb4193834b0109) (w 0x9f409dc6c9021f 0x1b440b782cd0d8e 0x1b642c385e7079a 0x3cc07a86cb01e2)))))))))) (q (q (q (q (q (q (w 0x47c058816d0f46 0x3c412f866081e3 0x34c35840f182da 0x10bc36940f3830a) (w 0x55421483cf083a 0x5040a986ef0f32 0x1a1408081270da2 0x3d633c80f10d9e)) (q (w 0x534069817b0d61 0xdb42fb820908aa 0x33c315829f0bda 0x29c36580d50d9a) (w 0xb34363817f02f2 0x1b6424b8429004a 0xffc33c81010f16 0x3cc21440d387f2))) (q (q (w 0x125c33c817f02f2 0x34c36986790202 0x3ce433849681a7 0x49c34280f501a6) (w 0x50c33c80f10d9e 0x3d643c836481a7 0x34e0a1825b01a5 0x6ec3428127092d)) (q (w 0x3c436780d30286 0x97c0bf411f8cf2 0xad40a18679023e 0x1a1409380f2823f) (w 0x1b3c06981430376 0x47c363867901e2 0x1b1c166817101a7 0xcd4198829a81e7)))) (q (q (q (w 0xea418080df050a 0x162c2c184d30506 0xdd403e411f869e 0x384324407d823e) (w 0x1f411386cd0283 0x132c12a84e30d62 0x11ac0d986850986 0x26c24a84b906e2)) (q (w 0xa04368813d0d36 0x34c09383570ba6 0x1b2c07886cf01e6 0x75403c813a80fb) (w 0xbe4123413b8162 0xa0c27f82b1052a 0x1b4436483990a1a 0x1a6c0dd8a07021e))) (q (q (w 0x34c09380b30136 0xec05880f10d9e 0x68a078c0f3006a 0x6ec34d83710342) (w 0x3c41bb813b0d0a 0x183c03e86cb024e 0x3cc01d8035005e 0xdd406c862a81e3)) (q (w 0x20ac2ed86490996 0x162c50386d1053a 0x1b2c07980d3069e 0x4f647686c8821f) (w 0x14740db88b70936 0x18c02a81c30002 0x26c24a837108d6 0xd3c269810f0d36))))) (q (q (q (q (w 0x1b3436580f3024e 0xd4307807d01e2 0x1f6079802f0076 0x34c03e82650cc1) (w 0x3c612e80d280fb 0x1504087c2610d09 0x1f433083650116 0x50e1a784d301a6)) (q (w 0xd9c1bb88b9049d 0x1b241b2835f0116 0x50e03e86610286 0x1b34054c0a906c9) (w 0x99403e80f10286 0x12e40d1407d81a6 0x68435882550d0a 0x19242358371044e))) (q (q (w 0x1a6c1b2808b014a 0x2652052c127014e 0x2652053c35f071a 0x2941b2835f015a) (w 0xc92052c0d304ba 0x215433040ad8506 0x1dd4330414384ca 0xd3c269814282a7)) (q (w 0x1b2c03e80f10d36 0x54a069c0d3014a 0x33434d834f09a6 0x1a6c35885330c92) (w 0x1b3407880d70287 0x1f405286cb01a6 0x4ec05b40d7824e 0x1a1406b86610136)))) (q (q (q (w 0x3c434d814304aa 0x34c366834f09a6 0x49c03e80a50d96 0x71414c888e80fb) (w 0x1654388819b1116 0x4c26f40a58a86 0x20043c087a6816f 0x2641ca83d681a7)) (q (w 0x1fa06bc4d30b3a 0xaa400a82fd0686 0x13a4486819d045e 0x134c2c5859d0176) (w 0xfa40e840f186de 0x5418388308277 0x1bac4f3882f0946 0x137a0a1c34f0b16))) (q (q (w 0xd9c0234153802a 0xec04a84ca808f 0xdd4124808306ee 0x5561a784d30132) (w 0xb4415f82ab0791 0x11a20b6c34f0ade 0x2920b7c0bb0076 0x5c612181d302a2)) (q (w 0x1a620bcc8db07e9 0x5ba0bdc6b70136 0x5be1bb80bb07ca 0xa440ccc4bf0c41) (w 0xd5415e82bf000e 0x26fa0cec099012a 0xcf43da41a18986 0x134c04c895f0936)))))) (q (q (q (q (w 0xb640b741a3869e 0x162c26982d105aa 0x44c0c9416f869e 0x21043be8223044a) (w 0x2d433c41b78f4e 0x74e0c286788377 0x19e2104c98101dd 0xb5445a4045808a)) (q (w 0x2014048839111a6 0x8a41b687930ac6 0x150c1a487af08ca 0x23b4258421f853e) (w 0x9260c284aa848b 0x68a12ec86106ed 0xa7c2ca84950952 0x9f601d88d084cb))) (q (q (w 0x30e1d680c30901 0x221447483bf0771 0x169c1bd836b047a 0x3bc266855d0ab2) (w 0x1400383ae850b 0x5c00c83b2852b 0x1c418e8880802f 0x11e023824e8537)) (q (w 0x18fa154c2b90105 0x1e444f042b18ac6 0x5c05d42b991be 0x44157883a802f) (w 0x93c2c1828f000e 0xd3c28783770106 0xabe3c384370dea 0x1c127887d0759)))) (q (q (q (w 0xc841bb80830022 0x143c003c34f0b06 0x1b7c0038322857b 0x1e1a784ff0b06) (w 0x1c37082a90e01 0xa2c27e8620800f 0xeb42c188bf051e 0x143a145c34f049e)) (q (w 0x12fa003c0070ec2 0x6405642f98546 0xc7c17d80350176 0x15fc2b6887f05aa) (w 0x93c1d6807709e6 0x13fc028833906ae 0x132428243078506 0x1bd2084c109063f))) (q (q (w 0x237405d43218e86 0x162c269846513d2 0x9ac0ac4323869e 0x232a192c94902b3) (w 0xc943de435580f2 0x1b7c351868d00f2 0x14bc1a487970d72 0xcdc15c435780a2)) (q (w 0x1f603e83fc8573 0x19cc3e084210cdd 0x10f433a43598cbe 0xdae32f866f1226) (w 0x69423285ff0939 0x36f8516 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(3,69521499697014589987938326),(7,37783101309035419481268255),(11,10552019549200142417931),(13,76473745654660274002067614),(14,11585073224685896048666),(15,16175079502),(17,981886983817388059),(20,14352854951277132693521),(21,12322888955985366491143),(24,74962256289203565623779375),(27,1751943688910684175),(30,117570950790810154263896087),(33,114363102126225),(34,113809185431598),(35,9334597490184165007416),(36,113811131711632),(39,10552519497145680912398),(40,432),(47,38091735721478972322813673483535752210114934816774),(48,1116980129030930460),(53,26296534905575736283963406),(54,963870386419859479),(57,11437373171306787553299),(62,235),(63,3099395317538511470598),(64,118759537975382),(65,2080555022),(67,1035928527730253921),(68,623996742056138868812214173756),(71,7600923335263932358715),(72,37783175028475312430604314),(76,1288079526508879883),(78,1824007880823758854),(79,13577844031893808095311),(81,47521726481594169395971312704257409030),(82,68457675951881792599830447053305413676),(83,139102919278750),(84,123709756489886),(86,463918595677175822),(87,8265123242997524987979),(90,43433863667738),(91,23575750776604730840965126),(92,1013393480921317392),(93,157232243359758),(94,157232243326990),(95,623987673857896919475488546842),(96,33853944816841031007215656),(97,8892123343589384847416),(98,94905288935630121780789279),(99,93696215650149293718151206),(105,36574249087246450819522586),(107,8701453330775956303823364344242199),(111,856757880895007686586643243027),(116,1013416022721683479),(117,886437612163849164542370693178),(118,111234457600773039487164461),(119,222104838832168),(120,583944648542483942448531210623009882783750),(121,1400910),(122,120401825226783),(125,14496743510),(132,30829305680793252013359110),(134,15503646895),(135,1433654),(136,1581110),(141,1612345298024603689),(142,4362534960),(143,284757342454570765627848646662),(144,15100682264),(145,103367400792108542871592982),(146,96722330575308749361905720),(152,32340684347767820887670790),(156,32038784983802034270830602),(157,62476170260689030679217743843805241388),(158,10067058774),(159,15772106926),(160,15100682268),(161,2810190655468767205212252371668176793111748614),(169,23576820701271804877070342),(170,436899196935856153),(171,10552519497145680912406),(172,6368961373794592712843636861444142),(173,70730646814484620961644594),(178,11142342363015744405542),(179,1013389634442616855),(182,53331616178190),(183,284755528844435374403641139226),(184,560846487607681651636061303842873134260272),(185,792729752825872427),(188,1819554859134124081),(189,8043645209524696244251),(191,113260301246479),(192,70730425516595134570651674),(195,9150296712870456139806),(201,33851841631294956146851856),(203,9150512907648506642489),(204,29319882629919617180581894),(205,175926222979120),(206,55501069833355360575853292907055538203),(207,62476170258213150600719049684406378540),(208,25993897478173524536410118),(209,2454411749915450809180565459427351),(210,284757040223115861970487861270),(211,281367657005209174628090922228988739307333822890442791),(213,2515303550009019421672902249234470),(219,53175407677989108762337414401774436368),(220,1585320401323024461),(221,95662813470746),(222,12483739762),(223,1693419988130267224),(229,2304963846643437458461948597161732893064301291438990245894),(230,14020088509751536082989),(231,9298280541413661409395),(232,1693419988130267192),(233,95665095450673),(238,1657386792527921232),(241,113652235457531251960594505),(248,11437526291494759424041),(249,9150512885651294593079),(255,126456119107681),(257,36270136028414079079350296),(258,4464621021529241034800),(259,1585333595798167632),(260,15717769847113483886411791),(261,39881586497192807100286871427202080799),(266,1072173342223984410392617238551),(268,1414163272303001611),(269,777502511240898437642916806682),(270,7464223873909382567510261274902572),(271,37782510941178462525153306),(277,1711436585663037500),(278,37782879731931553494065183),(279,193520556802128),(280,1711436585662906428),(285,1135012671697158205),(286,37478951172067865624117276),(288,175926223011896),(289,1657386792259289136),(290,968356390840836175),(291,47834259308566),(292,508942495175139342),(293,66526963794000),(294,8264979098123574673466),(295,6510313560),(296,563013732679901244),(302,118761684459546),(306,299610809315850926655153823775),(310,11806479192865622130736),(311,16913465458),(312,117279825469335655615569980),(313,3579064710499651502097),(314,30790016974870),(315,66526963761232),(316,7600878292671192621082),(317,220457719136328),(318,15089792469102649106447),(320,109412029908202684592807978),(322,1247025066186505569469065573353736485071504557857893624795360057983016),(324,7261360160768925175141195976376392),(325,34760380886610823061626958),(329,4612231017211802509372),(330,517972787932028935),(333,1012735900725291188677219966999),(335,413),(336,13355924648407215857675),(337,12765628834200420605963),(340,3579064714900919279638),(342,481935193277063238),(343,554663031952743786334015184918),(344,9297843613625395904536),(348,36574249231378683204739103),(350,436897548205285398),(351,1504246261309063182),(352,1504246261309030414),(353,16949624552938797363943297042956271626),(356,66528238829624),(357,9298244504369499660412),(363,1837530776011939919),(366,1013412181410529296),(368,37783396411916697859399697),(370,2398342472750273388566),(375,76171182108771461058199608),(378,8892393616199191494800),(379,4192877687674215211631825992392432482469347382),(380,963221926595435623717122752518),(381,34759827421229969580310534),(383,10552510505884177391633),(385,100948589850123809736286222),(387,34760417780097321146114079),(389,777502512753720606170252984367),(395,37481165033591828967596120),(399,162179173138438),(400,8265123232001669980187),(401,19109802615014026643901937684893024262),(402,52178486666293327997505573863945519126),(405,136903627317398),(409,1824024375511933004),(412,420),(413,9150422813659485626426),(415,1837521980254421017),(418,1441252493656334396),(419,1117024664419754081),(420,416),(423,428),(424,15772106935),(426,93695994163116321102151711),(427,304927232276735537453013825187724801720351),(428,614090802119094960405026111518),(429,1558296054712582170),(430,1558295504352788506),(433,139102919041178),(437,5111761499046967472980026435526686),(439,2332729673507765141262236559556618),(440,32438948806682),(441,1531950),(443,2080587798),(445,1837521980522823709),(447,9150404802557900193822),(450,63140865400600210088290008187105935388),(457,63779392602162),(458,1585333595798102089),(459,3579082725447916797974),(461,65894058092349051997651008),(462,7018337715373481954060030612308060),(463,12322888959833724805134),(464,3209985700644520189966),(465,43433863667734),(469,1441187618846318617),(470,6510280784),(472,63779392733266),(473,58830449360938),(477,6369290704535133238451958136061982),(481,792356585627693820369307140151),(482,891425031574052344718489354278),(484,6510313552),(485,15571148839),(493,225330477507074490446970503183),(495,8855301948774091194429),(496,6288294709540321106910483858055195),(497,62126769504303),(506,1499182),(507,9150449853955188408377),(509,111829881547431942942285874),(519,33853944816841031007174696),(520,7383589410300383460056998363914283),(521,2213875032562933686298),(523,4126125166683064173642484422395012804478689324),(524,32989308665882),(527,2535600817008984088950525611352104),(528,4464621025927824416824),(529,481918149437308975),(530,4362567728),(531,34759015660898587941142554),(533,3579082731498989117471),(534,104576031409769848825667615),(536,7018293144695921571928420030791706),(542,4612194978517769265211),(546,10552375365460568563734),(547,309519467786282299260091490318),(548,1441187618644942865),(555,869296992932020240),(556,9297870661063897899023),(557,4868357695575536308215592518082608),(559,463901001410535438),(560,921139219441970303187357696050),(561,16980582514),(562,53332421484570),(563,7261399777570449922909246547361830),(570,1441187618577784849),(571,43432789852177),(572,2398346971951317434382),(573,931005871798895159290219675704),(574,517946946456313882),(575,10552551026186196049974),(576,66527433523256),(577,96722109214379864847237176),(578,1121523865060548665),(579,264937304471315608136696676370),(583,16711950551),(584,517290344743233387603466977292448157933625),(585,35737886384145),(586,50031738740758),(588,11807033199947460124720),(589,29319808829436374234161175),(590,1837521980254511180),(595,9298276019114752237646),(596,1585320401255915597),(598,517964540790104090),(599,1441187618846343197),(600,62128917250127),(601,544997684231733304),(602,2398342468350616248334),(603,1441218405574451217),(604,517946396431958042),(605,37783396411922745173442591),(606,539799892430658709600728449055),(607,213856219643910),(608,13651153631026661179442),(609,216055242899462),(610,409860005374976025),(611,213308745809960),(612,222652312666118),(613,224851335921670),(614,224853617901608),(615,3449143),(616,37783101295536166142435376),(617,3514655),(618,3547451),(619,96723215973965195295293487),(620,216057524879400),(623,23575750664013640577925126),(624,3481873),(626,86446239810705904330072086),(627,3318043),(628,12765561280205473407007),(629,14316114619604186660881),(630,1769558),(632,1121530462063755417),(633,3547423),(634,218256548134952),(635,220455571390504),(636,216059672625224),(637,6490532023206920968054153402327046),(640,2068966728099994729561739118305286),(643,3186987),(644,32038452888361113923944458),(648,4612122917624860860447),(649,7505070978810781986962331767668786),(650,3547439),(652,28455182449),(653,3186995),(656,3350835),(657,3219787),(658,37783174906860530037088278),(659,6125438744705404038538038238920710),(660,3579082729848245289008),(661,10551803352778528759833),(662,563012082338488349),(663,3547447),(666,3383611),(667,1657386792527667271),(669,14020088512500852293692),(671,37478951172067315868303388),(672,1288077325875011610),(678,3547457),(679,579425458704447166655320440862),(680,1139544861244612796),(681,3285329),(682,16644964583),(683,3318091),(684,222656742391880),(685,224306009833544),(686,3318099),(688,117269752542751101043810383),(689,68725987041368),(690,62126769537041),(692,4362567736),(693,4169450593402942357552),(695,3514703),(696,981886975428763675),(697,37783396497502685851615297),(699,186372858675272),(701,4612172457769041354800),(704,563012080190840849),(705,3514711),(706,3383643),(708,481917599077490714),(709,3514715),(710,563016481593196636),(711,37480131907821365445066780),(713,50031738740750),(716,15054128499941815550031),(718,3514721),(719,11437373169657520209951),(721,13577348635934797389872),(724,1441214007528095791),(725,3449191),(726,3481959),(727,1010265461108056599137121198109),(729,67707889516604968001536096),(732,3416427),(733,1630361895557537869),(734,6936809416135599331503817682403334),(735,35737282273297),(738,33853944816845430664527916),(740,36573880323514957748928556),(742,563012083009781840),(743,481918149437284378),(744,3383667),(745,3481963),(746,3408064),(749,50032745373715),(751,53332488609809),(753,12986944725439260139551),(754,6125911694626787390532569165717521),(755,15503638702),(756,4611951758295274070030),(757,11584848044704326213661),(759,563016481593065532),(760,51509958133631061579194132508788801546),(761,86440373038948906868924445),(762,4464621025927287545903),(764,76171182081788900721557551),(765,123617277250579846629040168),(766,9297996782740225589302),(771,7464521003396424265348751452274735),(772,1013409981984587792),(777,1013429773462618128),(784,1747449987975569480),(791,8265069173412978876431),(792,8043645190834743615543),(797,123624471534819488685367345),(813,5111721883151140974732571075592214),(818,940931153109499728501597020219),(824,62126769504273),(827,12281446446),(829,381),(830,1080943079768596527),(831,9150639005139001606187),(836,136901546647641),(847,9150593984536695742522),(853,1013396787307986972),(858,35738154885145),(864,72544183090809514660061227),(874,517946396499173398),(877,1581102),(883,837756952401887248),(886,8043744286519219970071),(887,517973337956999210),(888,6369444173129812637842476311650351),(889,7626810007714493832351594782195768),(899,7383693401798483610300884095459404),(910,68723839295536),(913,2398346971950243561486),(914,8486322015906839584791),(916,12322934001327489499206),(917,11142342353119804121105),(918,3383583),(919,2398328957551734112270),(920,1135030811692597264),(921,7626800101776549316084055187292256),(922,9150593986729276547159),(923,14020088509751603241019),(924,1288079525166702614),(925,708176663915671796788658708502),(926,108203325485551235583762470),(927,3449209),(928,4464634540573453680695),(930,1771099123350428139534),(931,8486484160886587252763),(932,7261682063565781206096727329161263),(933,8855419053355559501905),(934,20605326087139282451872693515876466737),(935,34155733482339522803359800),(936,61147003124512628533347499552801423432),(937,68725987049560),(938,7261682063566002567025611843829807),(939,3099395317540793450536),(940,990463861641951598581708652594),(941,8855446074959296397370),(942,544999334170386520),(943,4243233054552609906714),(945,37480722275694266527842348),(946,37480722275687667310362664),(947,11142297321521979711530),(948,1441214007528063023),(949,8855446074959027961910),(950,1117016414861123641),(951,1134993428028817424),(952,106394327572154627270574144),(953,708169410360627974136431861807),(954,1288079525166702606),(955,11142315338119512449038),(956,8855419042361449373723),(957,124523824041332732282282032),(958,11437526296992653131814),(959,8855364983771751915550),(961,37782510824073876493189162),(962,33853944816850376856010792),(964,104576326557677773400432651),(965,16980517099),(966,1288077324264357913),(967,37782510941179012280967216),(969,68725987041360),(970,7600878292668978028559),(971,3416379),(972,517972787999858726),(973,1794075),(974,2170378777629410347189813675024402),(975,37783396492985339442855992),(976,6369300608055669179713394143805487),(978,14905261979072161218600),(979,1441218405574606903),(980,487304290122605574295806762269036482232358),(981,8634112159971199967296),(982,9150593984536427307062),(983,3416445),(984,9150593972441799458873),(985,94904624852840169098043423),(986,213310893555784),(987,3416411),(988,132505044115601),(989,792356586808465621361402019936),(990,2914878330061172637727),(991,767611684168065468537604784168),(992,9150449851754554531870),(993,37783396411922745173434399),(994,68723839205405),(995,8486340029205837258813),(996,36269877760486248263516184),(997,8633787858466026315806),(998,86447494099215538185011214),(999,8634112177563386011744),(1000,8486340030308973068315),(1001,3481969),(1002,8043618185734217187342),(1003,6369300612288459074867893543829551),(1004,1967619063543171568573044056276998),(1005,3449203),(1006,4125806661722910743014262085153365794906062888),(1007,4612208486566060326968),(1008,8486484158686758821927),(1009,3039543),(1010,9298276029017134923869),(1011,563012083009683516),(1012,1918659564040838266886),(1013,9298275992726473170974),(1014,3416435),(1015,11142315338119445266446),(1016,4612203994514123972650),(1017,1116976274834137143),(1018,13208332681418425950255),(1019,11806461178466844139537),(1020,14020088508102268911676),(1021,1657439569421631592),(1022,9150666030035837517881),(1023,136351656190009),(1024,11585073225236054728730),(1025,9150512881256066441231),(1027,100610615795734),(1028,1693472765024043112),(1029,824227458869370939),(1030,8634112156672665083962),(1031,100612897775665),(1032,8855301948767514066991),(1033,1318502717786347765769675554766854),(1034,1121530463741853912),(1035,105563787100206),(1036,1318502718391216521965959137943558),(1037,16175079631),(1038,37781330205426611837419534),(1039,563016481593032760),(1040,3948067134974747598862),(1041,1842040971433844776),(1042,2066283061724846407694),(1043,13356005721448725102666),(1044,916146359274931756155043266610),(1046,1288061931101593622),(1049,13577312604388663763017),(1050,6491148537296380845987170557026350),(1051,13577312604388730871887),(1052,8264852997332330274842),(1054,9297978736459637071920),(1055,68725987016733),(1056,66524816007216),(1057,1288077325875011598),(1058,7018293135022669957784852675117087),(1059,1585329197751697487),(1060,1761369),(1061,33853944816850376856051752),(1062,13208413754460270772294),(1064,1288072926217846801),(1065,11806425149669825175577),(1066,10551974509357457203214),(1067,195614173428622344027323490319),(1068,792375319292005981896594251817),(1069,74962256118053577792389167),(1070,1967609156999509520645767402012690),(1071,95661873946641),(1072,14497275927),(1073,33853797224876791600390188),(1074,1414190210337841178),(1075,1695759),(1076,100609676271633),(1077,792372901440366748789819793422),(1078,12322780866295170981919),(1079,12765709898993713274909),(1080,1013415479542808592),(1081,58030837683970552075902990),(1082,270248416054075421),(1083,792357796619918106011788296298),(1085,95662813470735),(1087,1504253408134668358),(1089,1855583659374420028),(1090,916177787583101432530488442964),(1091,827043686533867342118183862342),(1092,62126769537071),(1093,1585329197751664719),(1094,1630361895557636173),(1096,72543592781521345172742203),(1097,1824026575072108616),(1098,8486322008206566809616),(1099,1747465383017193520),(1100,465525387689586840804952064356009705127951),(1101,13651113095329265180691),(1102,32038452888361113923944463),(1103,12618090908207934595091),(1104,1441220604597854264),(1105,1441220604597854256),(1106,16712081639),(1107,19109802600150887121537648772040089626),(1108,21925134060230659347520827065118335169569914830854),(1109,111225787599529898595065903),(1110,1761303),(1111,1441220608355999797),(1112,1842034374364004401),(1113,13208413748962376736809),(1115,10551947485560669921311),(1116,14429134871),(1119,12618090910408166268998),(1120,3506368),(1122,12322785372643577421855),(1124,436884901942657053),(1127,1837537373954220104),(1128,1842004685268148230),(1129,14020966716625669070901),(1130,1747432393037717551),(1131,1824007878944710662),(1133,1819489987075645487),(1134,32039412254177976394047494),(1136,9298239982621621100591),(1137,13651113095330338922551),(1138,31131758528153741401669642),(1140,11437499272096421175334),(1142,14429634649),(1143,139102919057565),(1144,7600927839968372842511),(1146,100949475365906288218857486),(1147,12617969311018801094687),(1148,7600896314770914394139),(1149,8855274911783164182555),(1150,8264843959344266731547),(1151,562985691509047338),(1152,13577366650333239771216),(1153,12322934001327489499150),(1154,436884901674221593),(1155,7600923336362504347663),(1156,164378196393990),(1157,111225640025577860217970735),(1159,8634112154473641828406),(1160,1008892638462214160),(1161,9298167939323516395550),(1162,563012080190840879),(1164,13355929156955920621615),(1169,8892344068353730928655),(1171,8855364996965891448886),(1172,91277847448039477437923375),(1173,14698102877),(1176,1288061931101593614),(1177,9298276032309361516649),(1178,14462490573459618586630),(1184,16711999600),(1186,16322417233370934451429382),(1187,544997681681326127),(1188,11437499272096421175318),(1190,8486430115490425069607),(1193,30829527068746484547903494),(1195,83566574952471),(1196,1751932692720738310),(1197,1121530462734844057),(1198,436884902009831455),(1199,1751930493697449994),(1200,792729751214448679),(1204,792729752825061391),(1206,162181455118376),(1209,13872496542763753201720),(1211,17833574498879822037737478),(1213,14942268070955837972498),(1214,61479310120983581885907971940762877992),(1215,8195009592078595304595239553302568),(1216,1823983689688825871),(1217,960732746783178471124440047654),(1220,1085495068646301872),(1222,16174932113),(1223,1302574),(1224,2515318405289453831147565816905772),(1225,13429788193594314154028),(1226,120409006784668),(1228,492749472607348385689250130003689879191592),(1229,10551947481162623344671),(1231,9150404801458388541468),(1233,517286689366230118061172669833153459150879),(1234,222853085496267777941774155791),(1235,28110587807869520008265734),(1236,309519770017737200168606097422),(1238,8043600154838469697559),(1241,9150422813657874776121),(1243,8043708259925788049435),(1245,37782510950181813489213480),(1246,8043618185727237677083),(1250,113643491624268673533354039),(1252,1139540462795194525),(1253,9298023770806375309376),(1255,9298140900131283918875),(1256,7600896314764337471503),(1257,15089945594790259646513),(1258,9150422813660022513722),(1259,9298275989428407902297),(1261,9298275991627162722397),(1263,1013415479811244048),(1265,7600743167640612773912),(1266,11806479223652350386231),(1267,9298140911124588765262),(1268,12765664862997775466522),(1269,1080987615895617552),(1270,8855364983772758269967),(1271,8855365002463449587776),(1273,8855274878243026100282),(1275,32038452901873012317683722),(1281,702645112874147868),(1284,1013396237485015056),(1285,66526963753040),(1286,104576326557677776622018591),(1287,1035951619621830684),(1288,1035951616198672408),(1289,7505070978810781734718419558088734),(1291,76171182081785596146622511),(1292,708174246064032567532456902743),(1294,1013395688333213712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577733,get4 s2577733 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577733 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3c1b7858b0545 0x1e418386868547 0x1b84258870e86eb 0x1c403b82f88723) (w 0x1c64180842b0c42 0x1a7c39a873b0ce6 0xbe63648335066e 0x16c21ccc375000d)) (q (w 0xdd41c843a9897e 0x16fc3084375800e 0xa7c2a188348723 0x1aba1d7c3490f2e) (w 0xefe37f8697116e 0x164a1e6c915075d 0x1a044de836f0f12 0xdbe1a7858b0d1a))) (q (q (w 0x1e42a081a50641 0x1b241a784d306de 0xdbe2a08430834b 0xc5e34783170d29) (w 0x19ca1bfc22906fd 0x18321ebc6ad103a 0x25b43df43e588ee 0xa6e14d849c87cf)) (q (w 0x23521bfc37f0ce9 0x1b040b443e9915e 0xadc1ad416982d6 0x9840dd42b78792) (w 0xcf401d807e8377 0x5d40d180c30106 0xfdc356811d072a 0x26c04a89bd0952)))) (q (q (q (w 0x2642ce832102f6 0x68a03fc34f09a6 0x12a43568681072a 0x15821adc34f0b3a) (w 0x1c641f5c49b12be 0xd3c26980990d2a 0xe540d186848853 0x167425482b70852)) (q (w 0xddc1a784d30176 0x10c60d781b68347 0x1ae435187090d1a 0x1fc428878b0346) (w 0x134c2ea87b70836 0x144297854d069e 0x4ea03fc26102ba 0x22bc08e83950472))) (q (q (w 0xfdc35687a7089a 0x5ec04d89bd139e 0x15341a7859d0642 0x4ee14f85e100a2) (w 0x1f941b680d70d2d 0x134c05d8377056e 0x279438540d7869e 0x1ae435187090d1a)) (q (w 0xef403f813b01ae 0x15342ea87b70836 0xbfa03fc26100a2 0x67c37680d7865e) (w 0x1e9c0a686d5036e 0x1ef40f78395035e 0x1a8435b86fd0d16 0xef4130807f0dea))))) (q (q (q (q (w 0xd3c2ce84d30836 0x1784028852f0a9a 0x1a6a03fc15d053e 0xfc1a784d30eea) (w 0x42a09dc07f0cf2 0xf7422782230e82 0x16dc2ad88d50a06 0x2426584bf0986)) (q (w 0x2c43641a382fa 0x25fc2ab84c9054e 0x1fbc005c16b0426 0x24c0be81770346) (w 0x2d4272886b012e 0x1adc37e839502da 0xfc09d86f50d42 0x153428a807f0cf2))) (q (q (w 0x1fb4269856f0b3a 0xef42ea834f00a2 0x1a8a03fc2b50836 0x176c25f413b86b6) (w 0x26434887b5053a 0xe54132834f09a6 0x12a415b842906d2 0x2ec01d83770b3a)) (q (w 0x6f20b5c34f09a6 0x1fe03f821384c2 0x1fc33c899b0d35 0x1fe365834f09a6) (w 0x200a17fc0e70c15 0x1a121adc69502ce 0x984017841b0862 0x59c1cd44298cf2)))) (q (q (q (w 0x9841ad84290d06 0x2d42a1852f0cf2 0xa7c24a859300a2 0x26c03f82b50162) (w 0x8a440041678d36 0xd6e36186950e4e 0x1a6c4cd82130cf1 0x59e0b3834f09a6)) (q (w 0x84e24180dd1359 0xfc2df8613009d 0xb921cdc34f09a6 0x98434581ef0426) (w 0x1442a6839b0cf2 0x59c35086b70dfa 0x8a4069407f80fe 0x84e19686c882cf))) (q (q (w 0x164a1cdc06300f2 0x7ec08e442990ce 0x8944c080ef11b6 0x1ecc2e781b30352) (w 0x1442c9867909aa 0x26dc37486e304c2 0x1fc05886b30d3a 0x16fc4c6860a886f)) (q (w 0x10dc13086790d32 0x1e2c21b84290f16 0x44c0998812886f 0x12e44748075044a) (w 0x12542c980d31082 0x1ba43718687032e 0x2c4359869d136e 0x1b32069c0510a5e)))))) (q (q (q (q (q (w 0xcbc16282cf075a 0x206c1de81a5064e 0x1fc21b878b01a6 0x98405f8678886f) (w 0x2c435989b708d3 0x2124364446b80fe 0x1a8c15c836d0ea6 0x10a434c86ad0d5e)) (q (w 0x11ac40d843708d6 0x279437542b9886e 0x1acc34e86e90d0e 0xfdc40f86ae88d7) (w 0xcbc21484838d5a 0x37419d4429864e 0x21bc47b88b70c8a 0x69418083bf0d0a))) (q (q (w 0x153423584290d92 0x1443db84d30b06 0x10dc15c85d5069e 0x1e9215cc07f077a) (w 0x132427584b7044a 0x1fc3634301897e 0xb14178804880ff 0x1fc05882610093)) (q (w 0x12203fc2b9037a 0x1b2a086c0b1021a 0xa5c0cf407f80fe 0x1bd439a89c5040e) (w 0x1bb20cfc6fd03de 0x17d41fa42079092 0x1a8c354829785b2 0x2d215cc69d0d5a)))) (q (q (q (w 0x6ec36f42c58136 0x279c21e86ea8677 0x63c4af84c68853 0x125411282230026) (w 0x10641b887bd0b26 0x26c34a871f035e 0x9941a1849a886f 0x125e03180fa84cb)) (q (w 0x201c059824907e9 0x1a7435484a38376 0x255c07084448957 0xb9c3bd444581ce) (w 0x219c04144c38322 0x13ae434860a89c7 0x13f6197833709d9 0x1ab41fb84210d45))) (q (q (w 0x996132849489ff 0x29616c80a50485 0x8ea286c39b0929 0x219c439450f8e62) (w 0x1fc2aa4533830a 0x24c0d1800a80ff 0x20c1a7856f012e 0x5dc0be80510a2a)) (q (w 0x2e1ca816d016a 0x68e168837d045d 0x7d4266833f0b31 0xe042f7433f8346) (w 0x155e35786450476 0xa7c2ca800b0dd5 0x8ac1be840e8017 0x8a422688af0bde))))) (q (q (q (q (w 0x21ac0be81770016 0x17b402885150a9a 0xfa438e400b853e 0xfc01c86eb12b2) (w 0x17bc3c2822a87d3 0x1c2c114844d115e 0x21ac005817d02ee 0x14428a854d07d2)) (q (w 0x2212005c29f0bda 0x6344dd43b98772 0x21044ae85df0686 0xfdc34086ad0906) (w 0x224c2da456d8d5e 0x15b434e43dd87ba 0xd44305878b0d46 0xd443ff811c8adb))) (q (q (w 0xbd620a82f502ea 0x68c26d81490041 0x16744af8217009a 0x152c04b853509c2) (w 0xf5c39185430a92 0xb6c25a82291146 0x18744018727035e 0x20f2010c0b10d2a)) (q (w 0x86010804d8e3a 0x86010804d0dd1 0x134c0a4c95f0051 0x5640f48539098e) (w 0x4da20ac18d0312 0x1e0c03a84db9212 0x25c04984150a4a 0x1c9c0d7818907ae)))) (q (q (q (w 0x2c434a861d1006 0xeb427980d687af 0x1f8c3df40d780a2 0x9ca20ac50512fe) (w 0x1054264809711da 0x1b24031806f00ea 0x6240c683a1104a 0x1a5c30f81af03de)) (q (w 0xd443424273877a 0x51444984148743 0x1e7c3ef81190532 0x6bc0f787410f06) (w 0x9cc114844d0742 0xbd401083d7077a 0x9ce1f683510ada 0x7bc0b380b30a49))) (q (q (w 0x2c4139879508b2 0x15b417a802107ae 0x1baa010c3ed06a2 0xfb40108687075e) (w 0x8617a856d06a2 0xc4c14c87af0709 0x1f7c3a082738a8a 0x6bc4f285e90f3e)) (q (w 0x1ec40178229089a 0x1b7c30a870b0d1a 0x16fc30e43858e12 0x17543f6800a8743) (w 0xe841c8800b816a 0x15b417a83850042 0xfb403f8353077a 0xf72010c3510836))))))) (q (q (q (q (q (q (w 0x1f7c3a083430232 0x29a17ac44d0f3e 0xb542e243858162 0x15ec11783150296) (w 0x68c49585290462 0x14d43d7859d042e 0x150c2a2854b0116 0x6bc1f688a3084e)) (q (w 0xfb41d742d58452 0x260a1c8c6950e4e 0x23fc0ed8515007a 0xe441d180510ad2) (w 0x1a5439381af0452 0x15e41dc403d8dd2 0x224c13d83370b4a 0x68c1ca837905ee))) (q (q (w 0x1ebc39f859d0a76 0x15142a3854b0ba2 0x8aa0edc44d0a86 0x45c0c9814f0cf6) (w 0x76c45788a31142 0xef434b8229089a 0x233a0edc3ed06a6 0x24c03a83430996)) (q (w 0x14943cf87df012e 0x1b64114844d02ce 0xd4c00581db03de 0x1a6c1c2803d07da) (w 0x106c1a880210096 0x269a010c3bd00fe 0x1d4260834306fa 0x17443cf87df012e)))) (q (q (q (w 0x6bc11481670a4a 0x65c25386eb0a86 0xf4010846b0d0e 0x1fc1a8869b070a) (w 0x1f7c04682728043 0x59c4f2879f0e82 0x1a343d88229089a 0xe1401087090e16)) (q (w 0x1fc1a983510d36 0x105402b897a8043 0xa140e1844103c2 0x63c3b1883708de) (w 0x172c29787ed0316 0x21042b48343067a 0x1442ea824b1416 0x1ab44a384ff053e))) (q (q (w 0xfdc34086a305b2 0xd4c1de84890572 0x1aa434e83ed00fe 0x18ec467403d8042) (w 0x92c1a182050a86 0xf435784b1053e 0x1ab435486a305b2 0x29201ec0210d3a)) (q (w 0xef4112829f0b96 0x234432404b8e3e 0xc4c15987630b1e 0x90c423888b0532) (w 0x152c29a87d30b3a 0xd142b585430a92 0x12241f683530096 0x1c7c407871f05b2))))) (q (q (q (q (w 0x22c1b188fa8097 0x8403f81bb0162 0x8403f804b052e 0x88c2b4404b807a) (w 0x13543f6815912fa 0x17540c2818b031e 0x1c7c0d787bd00a2 0x13642af40a58d2a)) (q (w 0x5b443f803b051a 0x15a425782230b1e 0x63c3b1883708e6 0x150c2e5856f0316) (w 0x282c1a1833d040a 0x12c41e4829f069e 0x12c05286d305b2 0x1fc1f68353077a))) (q (q (w 0x12e244803d0042 0xddc02b844f1135 0x13344ac84bf0ab6 0xcc11287ed098e) (w 0x7ec16f82e30072 0x92444485d503ee 0x1b1a02bc3e30bea 0xf3c1e5404b8096)) (q (w 0x61411484d108f2 0xfc38f872705b2 0x59e16c85f4814b 0x98433c80a50016) (w 0xf34393400b877a 0xbd2052c6950e3e 0x1ff439082d50452 0x65e1f680a50d26)))) (q (q (q (w 0x7bc23884910d2d 0x6bc11183e683b7 0x63c0ed85fd0ad2 0x172c2f6852f0316) (w 0x1440268343067a 0xb6425885f5053e 0xef400580a5032e 0x8403f83ed06a6)) (q (w 0x1a1a005c04b007a 0x15c33c8261075e 0x2c37286e90dd6 0xf401083ed0096) (w 0x12e25187048017 0x894111818f07cd 0x251c3d387bd014b 0x12c34687b1035e))) (q (q (w 0xa7c02885430a5e 0x2c38287090dbe 0x2e1de8021007a 0x165446881a30939) (w 0xaa414f83770076 0x29c13740218106 0x1fc025c0b1007b 0xe1403f400b8016)) (q (w 0x62c0c78856832f 0x9220edc7bd0106 0x3cc1fe424b807e 0x2e358800b056a) (w 0x1aa079c1bb0dd5 0x192c06e862d03fa 0xbcc3088183096a 0x18a2035c0b11246)))))) (q (q (q (q (q (w 0x2a4005427390e2 0x1f32005c07f0162 0x1f5c2f786eb007e 0x134c26a82610cf2) (w 0x8ec058834f00a2 0xd6c2f7869684f7 0x13544cf808d1002 0x2652142c0510ad2)) (q (w 0x1b62146c07f0162 0x1a6c36b86cd0f86 0xd9c03f828d071a 0x2418f810a851b) (w 0x25c04987770226 0x17aa14bc3a30fde 0x1ab434a8657035e 0xae61af807e8553))) (q (q (w 0xb6c06b428d851a 0xb56218869681af 0x1aa216dc1fb0325 0xb7e34e86a302ce) (w 0x92202bc0570dc9 0xacc04f42e38c5e 0x29605287a6813f 0x19dc0dd8907052d)) (q (w 0x1acc1de80b103aa 0x166214bc0510a2a 0x68c1ca855b067a 0x20b401a895e85eb) (w 0xbde2c787b51262 0x85a146c28d0d61 0x1414085431f825a 0x109401c89810a4e)))) (q (q (q (w 0x14043ce403990e6 0x4bc0fd81f70072 0x89c20984ae8073 0x42e14f8543011a) (w 0x2f2171c0b105c5 0x9f41bb439180ea 0x1bc265427d8106 0xe8a1d0c27d00ea)) (q (w 0x5e433c84c900ce 0x1c9c1d5871d04c2 0x195c06e80a70c7a 0x6ec04680970126) (w 0x150c05886ad0dd2 0xe2c13d4179853e 0x1fc005828d06ce 0xc641a584ec84f7))) (q (q (w 0x1a6c45086d88633 0x150c18c862b03fa 0xc0c23b4319853e 0x15bc34e860b005e) (w 0x248c1fa4303869e 0xb0403586788773 0xee4041831d04c2 0xed416782f30606)) (q (w 0xd3c2b780b1065e 0x374046865880d7 0x129c357863f0376 0x12040df81fd089a) (w 0xf3c14f85e100d6 0x9ec18c86c9078e 0x1fc1468179032e 0x1ba4125871e80d7))))) (q (q (q (q (w 0x1aa44e8824882f3 0x256446a41bf8162 0xdda125c0bb10d6 0xa7c2a180bd07d2) (w 0x1baa13dc34f09a6 0x2c44f6803f122a 0xe400487ee8583 0x61447087171142)) (q (w 0xb0405d886b0126 0x5e40df819704f6 0x145403582610cf2 0xd3c028854309a6) (w 0x2c0ea83bd053e 0x1a6414b86bc8073 0x1fc025800b0072 0x179430f4039821a))) (q (q (w 0x14428a84eb122a 0x65c444823b01c2 0x98433c86d3051a 0x277a035c0390016) (w 0x224097823b0e56 0x145403586990d7a 0x984369867900a2 0x2c14681970072)) (q (w 0x1a6a005c07f0096 0xe2c1c4823b050a 0x2c146807f06ce 0x2c403f803d0572) (w 0x70402a84868073 0x45c04685eb105a 0x8ec2b48425133e 0x14426a834f09a6)))) (q (q (q (w 0x255c1a5832880d7 0x9ca03fc6c900c6 0x226046852b10a2 0x374070895707c9) (w 0x1a6414680890c8e 0xd3c26986830d66 0xa32005c0390016 0x155400582b5003e)) (q (w 0x1a7442286a28017 0x60437a401f8d42 0x2d404785ce8073 0x1bd405789e88113) (w 0x1a8c0ff8680821b 0x266c1fa41818d5a 0x134c37c86e3032f 0x13941fa41c1869e))) (q (q (w 0x9ce1a784d3115a 0x2c400387390e69 0x662003c34f09a6 0x164c45f8033051e) (w 0xeb4127834f0b06 0x1bdc18386dc8333 0xbe413086790332 0xd3c2c584d30162)) (q (w 0x1b24003807100ee 0xc8408640078016 0xd3c2c581c1000e 0x1e139878b0d92) (w 0x1a3434389bd02d5 0x162c0c080070d16 0x1e005878b069e 0x72a0e0c22710e9)))))))) (q (q (q (q (q (q (q (w 0x1fbc1ca81a70206 0x195c0bb817d025e 0x25c0b688730ca6 0x2d401f87d1011a) (w 0x17842ca800b0162 0x40e0288515053e 0x2c437188f90111 0x2d408188fc8113)) (q (w 0x106c1fa80898112 0x40e005878b0302 0x40c0d3c38d06bd 0x214416d4103800e) (w 0x12bc00e81c1028a 0x190c04488c9011a 0xd3c269829f0a86 0x1a1c346805109aa))) (q (q (w 0x60408181a70d2a 0x106c00580070f16 0x23c132864c800f 0x1eec15488010216) (w 0x150c0ea8023003e 0x13541a7858b053e 0x51429f401f80a2 0x1e9c14088b304ea)) (q (w 0x1a94406813b1082 0x1a7435686a707ee 0xa7c2a181d50d42 0x17542dc83390b56) (w 0x7e00f80ab0016 0xd3c2c5809b02d5 0x177c0b682f68047 0x6dc1ca844f005e)))) (q (q (q (w 0x8c37e86f71052 0xa7c2ca854303aa 0x1f6c267834f09a6 0x1b72044c1af0672) (w 0xfc410408f81a6 0x8c04486f70df2 0x21440db402383aa 0x8c19087090ee6)) (q (w 0x75400f81af011e 0xd3c269829f0a86 0x2c0588339099e 0x15641bd81b88047) (w 0x22611a80ef099a 0x8f422881c3087d 0x22cc0a6833d0112 0x21043d38395008e))) (q (q (w 0x1a8c1fb86a5101a 0x754244869d0d5a 0x16ac14f85950a86 0x1fa2044c3390fb6) (w 0x3f408282a100de 0xedc1728223044a 0x194c4cf87a70efa 0x150c0ea82a90ca2)) (q (w 0x135419c84cf053e 0x192c08581af00a2 0x224085835f071a 0x1e2c2ea85b90046) (w 0x106c244800b000e 0x2c0ff86d6800f 0x34e43387d48113 0x1c05886cd0112))))) (q (q (q (q (w 0x4ee0b986788207 0x164c3d984b9004a 0x14426a81af0136 0x1e409e80c282d7) (w 0x2104172817500c6 0x1a6c08186d703de 0x204c25b84de827b 0x1bc09681330a86)) (q (w 0x12e43af829f052a 0x1c243808593092a 0x4f437a83210e06 0x1c15a800b0206) (w 0x1e1c2869b0f16 0x11ec19e84510e99 0xfdc27f88410f4e 0x178404381038d02))) (q (q (w 0x1aa4350829f0a86 0x122400586ad0d46 0xfd434a4087800e 0x1de20b9c179027b) (w 0x59e05889b702ce 0x15e0b380b500ad 0xe5419e82d90ea1 0x1a1c3b58693108e)) (q (w 0x15c33c82610d1e 0x1654003848902e6 0x59e005829f0b96 0x5e637e84370dd1) (w 0x25dc05d89690971 0x89407b80090226 0x1df40ba82e50446 0x5e442081ef0f4e)))) (q (q (q (w 0x7540d780310cf2 0xa7c2a1800702ce 0xce4267834f09a6 0x216428441678016) (w 0x12e44208451028a 0x19e4130868d0e66 0x1c2436f87730132 0x2c40b386f50642)) (q (w 0xa7c2f08543000e 0xce4267834f09a6 0x1c419141678016 0x8543b481368303) (w 0x89426484bf0a16 0x12e423e806f0026 0x164c00183470d2a 0x1bf438f873b0136))) (q (q (w 0xa7c2a180510162 0xa220d3c34f09a6 0xda421d843903c6 0x4c274835d06e2) (w 0x162c14f85e1002a 0x6de19c85ab069e 0x176c26e85230549 0x2642020c4df0082)) (q (w 0xf8c4858223044a 0x6040db804110b6 0x125423284c30006 0x26f434983d10b26) (w 0xa7c2e5868f0d16 0x58c09d40418016 0x25dc05d84b9004a 0x89407b80090226)))))) (q (q (q (q (q (w 0x1df40ba82e50446 0x6bc42081ef0f4e 0x150c0d381ff0082 0x133c1a784d3053e) (w 0x2615a800b0672 0x283403882ab11b9 0x18c1098003095a 0x1bd41908593092a)) (q (w 0x162c0b382b50012 0xfb40038489069e 0xd405d4009810e 0x21e13086948083) (w 0x63c03a822312a5 0x76c3d3877d0316 0x1b8434781af1082 0xce4267829f0a86))) (q (q (w 0x261c280088303 0x98433c805705bd 0x15e00381d502e6 0x1a020b9c1790d59) (w 0x7e0048489003e 0x1c24480230d25 0x257c13e40238012 0xa1c3da855b00be)) (q (w 0x63c15083c1111a 0xcf41e883b70316 0x211c0c0873d040a 0x59c01182d90962) (w 0x23c0b98395003e 0xa7c2ca80570062 0x17542dc83390b56 0x7e00580070012)))) (q (q (q (w 0x8e0058007068d 0x1ab435481030d41 0xc614f85e10a86 0x4cc26f84751025) (w 0x1bc3af84b9025a 0x1a5404d859300ea 0x2c437e87190e76 0xd3c269829f0a86)) (q (w 0x1ff4105869280af 0x8c05880d280bf 0x4cc26f408f803e 0x1b444bb84b90176) (w 0x63c111807500de 0x251c3d381e10316 0x23c0d7884103de 0xc402b805f0986))) (q (q (w 0x122400f82b50046 0xd3c269829f0a86 0x1c0048339099e 0xbf43da401f8016) (w 0x9fc44685db097e 0xe405782a1085a 0x1bd41a7858b0dbe 0x1cf400688670e06)) (q (w 0x1c04382884d0b26 0xc8438186a30e12 0x16ac00f87cf0dea 0x242ea85b90672) (w 0x292003c00b000e 0x6bc42081ef128e 0xa7c2a1870f0d1e 0x1a004c339099e))))) (q (q (q (q (w 0x302003c0b1014e 0x212a00fc22b03f6 0x22bc118822b03f6 0x113411488a10e3a) (w 0x8e35187090e16 0x4fc0ae83af010d 0xc61f686ad0e4e 0x7442c683d91375)) (q (w 0xfdc1ff83430f4e 0xd441fc84830d02 0x150c35786a5089a 0x25da01cc29f0bc2) (w 0x12dc0c4822300ea 0xb543d383250436 0x113439b40578d2e 0x1341ff812700ae))) (q (q (w 0xd440ae83f907fa 0xfb40188039027e 0x133c14f85ed0a86 0x2c02884d50672) (w 0xa7c2a185ed0046 0x8e20d83ed000e 0x16143d789a30189 0x8a42a185450a6a)) (q (w 0xd0c24881d08063 0x172c2f085ed067a 0xf44226829f0eba 0x1ab435486af0d4a) (w 0x24541e6813c8073 0xf3434540578e3e 0x7fc02b405f8df6 0x8c00580390db2)))) (q (q (q (w 0x1242043c00707da 0xde43fe875d0686 0x15a400485cb0bda 0x1134114829f0976) (w 0xe436c8057010e 0x8c1f680070016 0x1d04130868c80af 0x11341e882290cf2)) (q (w 0x1c04382870b142e 0x8c02b86a30e12 0xbaa011c0070016 0x16341e4840705c2) (w 0x154c44982f5112e 0x147428f85210a36 0x17242dd83c880af 0x74411c89bb067a))) (q (q (w 0x7bc3d388b30906 0x17402b81b503aa 0x16e445781e3087e 0x16742f085ab0fb6) (w 0xce42ea841b0a9a 0x11341a783b1053e 0x1a94406803900a2 0xe635686a70d5e)) (q (w 0x13340b5857d0611 0x89407b806f0622 0x167c221843f0446 0x23a4459817504ea) (w 0x1340d781ef0f4e 0x16ac3ed81ff0d2e 0xedc19c854d0a5e 0x1c54393871b00a2))))))) (q (q (q (q (q (q (w 0x2c00380230072 0x4b420483f280af 0x23e472879c810f 0x108c04b80930352) (w 0x1c6433c867f0b9e 0x131c0a48192814b 0x1a541ad81e9012e 0x21c052815d04c2)) (q (w 0x134c26a85b9022e 0x1442ea871d0ad2 0x1c4c38c834f076e 0xe402b82290836) (w 0x2be00580070046 0x17b41be81f7003d 0xa7c38e84bb0ad2 0x78c3ab401f8452))) (q (q (w 0x7ec0e6890f0d1e 0xdf41bc81ef03ee 0x7c2f085ed0b56 0xa7c19c84bb0ad2) (w 0x2bc0ff844d0452 0x8c01c841b00ae 0x1c9a00fc00b000e 0x22e4379405783fe)) (q (w 0x6bc0f782750842 0x1c8449980570d2e 0x15e14f85e10e4e 0x17ec2008833119d) (w 0x1c6438f87f9015f 0xa7c2f685cb0e26 0x40e20f871681a7 0x1c3c3ab83b703c5)))) (q (q (q (w 0xde40a781030526 0x22bc25d822b06fa 0x228408b80d3089a 0x16ac02b82290e3a) (w 0xce42a185e10bda 0x2c01c801f053e 0x1d5a00fc023000e 0x45c4468039861e)) (q (w 0x17bc45781e3039a 0x17b42d585b90ad2 0x1c741d885430bc2 0xa7c19c85d50452) (w 0x1c24380870b089a 0x7c3e787030d46 0x1e00580070046 0x8341f989930765))) (q (q (w 0x13342e385dd08c2 0xce43ed8223044a 0x4b40a783f2803f 0x46408987988047) (w 0xedc2b4811d003e 0xc00a84c880af 0x8341bb80bb0766 0x177423081b3041e)) (q (w 0x88c11284cd01de 0xce43ed834f09a6 0x132401380ba802b 0xa4033806509f6) (w 0xa607784c70326 0x1cc2069c18d0e61 0x47406980290b7e 0x89406e863f03fa))))) (q (q (q (q (w 0x1abc20d823b0446 0xd3c269829f0a86 0x58400989f681a7 0x37432c87cd0382) (w 0x7dc0fe81fb0c7e 0x134c0698569084a 0x34e35780b1069e 0x34a081c9571291)) (q (w 0x1c36b83ed0f16 0x466130862481a7 0x464093c0dd0c91 0x2e406e8a1c8233) (w 0x46433c8873005a 0x1c0f781fd04d6 0x40c087402d844e 0x2e60938339099e))) (q (q (w 0x4661db812f1331 0x185a093c6530ca2 0x49c07086190232 0x2e433c818302fa) (w 0x88c112802d023a 0x106c36b8007044e 0x2c2ea85b901a6 0x9844cf402d8d36)) (q (w 0xc0d987e88173 0x24c42f581450026 0x134c05c81c1105a 0x2e602884d5069e) (w 0x5dc09385f30381 0x134c20d80b90cf2 0x7ec0fb8425069e 0x60c50440b98ad2)))) (q (q (q (w 0x2e4070810f0cf2 0x15a421287a703fa 0x150c2dc869b005a 0x1c005829f0baa) (w 0x1d92016c0d30dae 0x9ac2d1824302a2 0x2e61e881f703f6 0x19425e82d702a5)) (q (w 0xd9c31381dd00ce 0x3841ff8157009e 0x127c2a884a101ce 0x1144227860b099a) (w 0x19c40c5818f0896 0x2e4408811d08f6 0xa7c2f085cb0442 0xf44003834f09a6))) (q (q (w 0x1a9436b802d0d52 0xbfa027c3ed0016 0x15a421289b30322 0x10142df894480cb) (w 0x9ac07385a30c16 0x26cc0f781f703f6 0x19e032829f0b96 0x140c3508445020d)) (q (w 0x114430584d90aa2 0x19c40c5818f0896 0x19c408811d08f6 0x203439e80eb001a) (w 0x194110804f0d4e 0x1b5c00386a50d52 0x134c14f85e1005a 0x2c19c85ab069e)))))) (q (q (q (q (q (w 0x18e405c8634809f 0x2e41ef406583fa 0xfb40328a0f01ba 0x19e070861680cb) (w 0x34e38786510ce2 0xf7c321876907e9 0xf6433e802881d7 0x25cc0e880e10c72)) (q (w 0x3ac1c784a10896 0x17842a1810301a6 0x133c1a784d3053e 0x88c11382210672) (w 0x2872069c11d044a 0x3ae06e83df0ce2 0x172c113806501a6 0x22744984065853e))) (q (q (w 0x34e1a784d30382 0x280a087c3ff0ff5 0x62c30080d301c2 0x7dc31c8191030a) (w 0x2872069c1fb03fa 0x136a08cc6550322 0x51400980030366 0x20b449885eb02c2)) (q (w 0x13541a784d30382 0x37408c412780a2 0x15a421280d3024e 0xb436b83ed00ca) (w 0x19602780070016 0x180c28185bf020d 0x39c26c884d001a 0x1f1c32983b70e7a)))) (q (q (q (w 0x7bc19c85ab07be 0x3740fe81fb0c56 0x88c11381fd0c56 0x3449a40d3844a) (w 0xedc26c83c1027b 0xf443b4818f0e7a 0x54e1ef87c70ca6 0x19f430d818d0051)) (q (w 0x12920b0c63901c2 0xcbc22583b5021e 0x19c1e884b312e6 0x54c1c781610ce2) (w 0x17842e585430206 0x133c1a784d3053e 0x89c11083390b56 0x34c08e82250446))) (q (q (w 0x19e11380d301d6 0x61426c813d1099 0x18d41db873d0046 0x121a069c6370c72) (w 0x2342f581270366 0x7dc02884d50232 0x374212856903f6 0x7dc0fe81fb01a6)) (q (w 0x19c2b484250f4e 0x1b5c003804f00ca 0x16ac14f8543005a 0x2c2ea85b90672) (w 0x2e43388730809f 0x1c5414f85cb0476 0x1922032c3ed0e42 0x49c31f861f01b2))))) (q (q (q (q (w 0x15a421281fd0322 0x1b5c00383ed00ca 0x13c39086af0016 0x17941744065805a) (w 0x100c1478107016a 0x90c2ba850312b2 0x133426c84c70b46 0x172c0f781fb04d6)) (q (w 0x1c840288515053e 0x894111800d0e36 0x100c0ee40678d5e 0xa442ad40b98b76) (w 0xbbc4b988b1062a 0x17841118067023a 0x213439e86af053e 0x16ac38a871b076e))) (q (q (w 0x2512033c7210672 0x22240fb81fb0316 0x19c2b484250f4e 0x1cf4426800d0172) (w 0x24cc032871b076e 0x16e402787150e42 0x17542a185cb0b56 0xe94005829f0672)) (q (w 0x3601686d7000e 0x18742df81890051 0x37431e83ab01c2 0x228408b81270cae) (w 0x150c20d86ad0e3a 0xb61a784d3053e 0xbc2c682ab057d 0x182c167869d07fe)))) (q (q (q (w 0x3842198989085e 0x5d41a083cf0b92 0x207c0e8823b0472 0x26cc3138569023a) (w 0x15bc2f080070912 0x150c457844d069e 0x2c352800d053e 0x7ec1c180c0809f)) (q (w 0x15a421285ef0456 0x13c06e823b0c8a 0x11342f6841b0912 0x1c1f6802d115e) (w 0x13e006829f0a86 0x17bc11581171095 0x13c114871d1142 0x17b4016844d115e))) (q (q (w 0x106c006829f0a86 0xa2016c3ed000e 0x1f22014c11703ea 0x195c0ea808d003a) (w 0xa431e80dd00d6 0x16e401180a502ba 0x45c269854309aa 0xedc02885d50ad2)) (q (w 0x8a438e834f053e 0x2c38986ad0e32 0x106c0068489000e 0x102427b401d805a) (w 0x6d411d851d0456 0x26cc0f781fb01ba 0x22342c640238912 0x8e418685c9080e))))))))) (q (q (q (q (q (q (q (q (w 0x8c2b4881f03a2 0x16e4457843f00ba 0x150c2f085ed0fb6 0xa7c19c85d50762) (w 0x113435286a7101a 0xed41e788088047 0xac0d04029886a 0x192c3018097073e)) (q (w 0x24c405d80531422 0x2c403583b90106 0xd3c2b784d30016 0xae17982ed059e) (w 0xaa027c34b0d91 0x18ac207802901ba 0x8ac1ff82b3029e 0x7bc0fb81fd06ce))) (q (q (w 0x17842f68175022e 0xa7c38e85690bde 0x8a4226841b0912 0x1c016801d0046) (w 0x50200ec00d0016 0x160430e83ed024e 0xa638f86ad0e3a 0x156c1e985370781)) (q (w 0x9442fd888d08a6 0x1c6420083b70fce 0x16b42e981170052 0x146438e85690fa6) (w 0x1c4c356871f0452 0x3bc19980808053 0x26cc0fd840b081a 0x7442b988af07ee)))) (q (q (q (w 0xf4419785430bc2 0x1a94354875d053e 0x202c207402b889a 0x7dc0f781170d0a) (w 0x53c2f782b30ad2 0x8a414f85ed0456 0xb638e8029089a 0xedc1d881e30071)) (q (w 0x53c01684010e1e 0x45c0fb822b0566 0x17bc2f085ed0b56 0xa7c19c871d0ad2) (w 0xa40158229089a 0x34005801d000e 0x6a424340078d62 0x361bb841900aa))) (q (q (w 0x5ec04683630c8d 0x4ea00ec6990116 0x674423402982ea 0x26c365402b85b2) (w 0x1e4172402d8d36 0xd8201cc7b10d1a 0x1e6c01640538716 0x63c0c58812805b)) (q (w 0x85202ec7bd006a 0x144338802712be 0x154047406586ee 0x16240198223044a) (w 0x1b8c05d812f0b9e 0xddc05a84d30dc2 0x98433c878b069e 0xce05882610092))))) (q (q (q (q (w 0x16f202ac8ad06ed 0x1a343d68465072a 0x1a1c0738283006a 0x1b42a082790e4a) (w 0x2c402a86c90dda 0xc2c1829f0b2a 0xddc1a784d30176 0xc02019c00b0066)) (q (w 0xb340194067804e 0xd3c26980bb004a 0x286403389ea8067 0x822035c0b10e0a) (w 0xf8c111822503f6 0x1ac13086791112 0x22445686c900e2 0x150c26980bb0006))) (q (q (w 0xcc14f834f06ee 0x1ae016869b0dae 0x1a4a040c02d00a9 0x1b242a08337062e) (w 0x1b5c01980070102 0xd3c269802d0d36 0x1822019c00b00d6 0x1504038803900ce)) (q (w 0xcc02a86c900da 0x150c26980bb0006 0x1ac14f834f06ee 0x1b5c34d802d0162) (w 0xb2c0ff870a8067 0x1c2c28788888073 0x9840ff867910be 0x2c36b80390e42)))) (q (q (q (w 0x1dbc31f40398066 0x1bc034865900ce 0x150c01c86970216 0x164c14f83770006) (w 0xb436b80330dfe 0x1c025402d8d36 0x1cb4441402d805a 0x12241374033832e)) (q (w 0x972003c007005a 0x2692016c563065e 0xe613a808300b2 0x164c1a7858b056d) (w 0x1c358404b8d66 0x20e202ac8a5000f 0x1a141d680598642 0x1de40b786e480cf))) (q (q (w 0x170c208406b8e96 0xc02e406d89ea 0x1a340ed80818b26 0x266c1d3828a8113) (w 0xd3c26981bf0856 0x249c16c806a811f 0x23c33c8261034a 0x23e36483bd0e96)) (q (w 0x4344cd81bb06ad 0x1a8c36f86f50642 0xd3c269858b011e 0x23e02a83270d92) (w 0x1b1c16c87790375 0x7d4036821c814b 0x1f4c2a1812903f2 0x13bc39687450e5e)))))) (q (q (q (q (q (w 0x18ac3ba82d3030a 0x1b7c37a83210e0a 0x19e4052862f0d46 0xef423680b104c2) (w 0x23c003834d00aa 0x1ac26289e280db 0x1a143ad80590e96 0x1c058834d00da)) (q (w 0x166047832f00aa 0x1c12036c1990e95 0x6fc03680a585c6 0x1c434282610cf2) (w 0x1b24157807900ee 0x154047832f00b2 0x1bd4044870480b3 0x1392036c6a30dbe))) (q (q (w 0x178c2d084f3115a 0x98433c86cd065e 0xa8c1914089864e 0xc6c46286dd136e) (w 0x15bc05883ad063a 0x134c272807100ee 0xfd405286c9069e 0xe1a044c3bd0112)) (q (w 0x2cc047c59102da 0xf240ed83a10626 0x26f404b809b075a 0xd3403340a58ae2) (w 0x2240588327065e 0x19e003805500b2 0x1aa4340802b0a81 0xf6c2c940b38d42)))) (q (q (q (w 0x134c34580df141a 0x2e61a7858b0b06 0x2e42a080a50ef1 0x134c14f85950166) (w 0xcd4198834f0ade 0x69436e40b3875a 0x2e4059806c8173 0x16404480670d92)) (q (w 0x16602a83bd0912 0x8a4130887b1351 0x19e16c87210d52 0x279c11480310689) (w 0xc6372869d0dd6 0xca033c74b00ce 0x1bd438587050452 0x66a019c6a30dbe))) (q (q (w 0xc436e4089831e 0x1e4c11486a08063 0x150c4e78779068a 0x19c018829f0376) (w 0x6bc06240318066 0xb6426a869d0dd6 0x249c3a5806b00a2 0x1a4c114847c80cf)) (q (w 0x1ae3bc87210d52 0x1a84059c7930d5d 0x273c04083768173 0x1a12040c6ff0d2e) (w 0x2062060c09b08fa 0x15a40c7818b00ea 0x1a2c23e87bd03b6 0x2e404082290182))))) (q (q (q (q (w 0x1bac11480c08103 0x1ac05c80810dba 0x164018806d00ce 0x27cc34e403180aa) (w 0x19e44f6844680b3 0x19e058872104c2 0x19c16c880b0dd5 0x1e3a036c74b00b2)) (q (w 0x26c079826103a6 0x221a033c0b300ce 0x13e414882991202 0x224437f40818a46) (w 0xcc03680670d42 0x1c02a803108c6 0xb6410f87208067 0x10a437240678136))) (q (q (w 0x19e3a5805900ce 0x9c2036c1eb0111 0x12fc2da80ef01da 0x22604a88d311ae) (w 0xe5a01dc03b0721 0x1b401d80890736 0x13cc3e987af0132 0x16842cd85970a9a)) (q (w 0x1aa4340836d045e 0x2261de86af0d3a 0x1a5c03185110425 0x18fa04ac0b10cb6) (w 0x125403180690656 0x1e40ed40b38f26 0x1c8437580b30d92 0x11b404480950f26)))) (q (q (q (w 0x1bea033c46300ce 0x1a2c1cd86a103b6 0x15401880670dba 0x1a32018c033000e) (w 0xc435186f50a1a 0xa1c43640318066 0x170428384bf026a 0x2641f887070296)) (q (w 0x15bc1d985b90952 0x17542ed859509a6 0x1a9c14f834f053a 0xce352869d101a) (w 0x15c08d801f0019 0x17541db85ab0b72 0x11b437086e30672 0x26c0dd8067800e))) (q (q (w 0x106c244878b0066 0x160c09184ec8113 0x2562b1832f069e 0xc9c3648077023d) (w 0x1a742b1832f012a 0x3ca04ac6a50d5e 0x242059c0950136 0x26c059822906da)) (q (w 0x11a2044c089012a 0x22434d809b08c6 0x22636580070062 0x1212048c3b70029) (w 0x173412888a1079e 0x128c37d40b38452 0xb1436340b98dba 0x22425582610cf2))))))) (q (q (q (q (q (q (w 0xcea044c0890172 0x1a82044c0890642 0x5d44b04095812a 0x229c3de821b03be) (w 0x1a5c3758679035e 0x26c012802d017e 0x135419c84cf0b26 0x7a412540b980a2)) (q (w 0xebc01d88a1007e 0x150c36e868b0dfe 0x14541a784d3053e 0x2e436440bf80a2) (w 0x11940a1821f077e 0x12542c9809b0006 0xfb43c58095017e 0xdda05cc34f09a6))) (q (q (w 0xac2a0832f092e 0x1a7435486810eb6 0x134c14f85950d42 0x1b4a015c34f0ade) (w 0x125403180b9048a 0x89400987e8817f 0x200425c806f0446 0x2fc372868700da)) (q (w 0x12542c9809b0006 0x14426a829f0a86 0x29405d40bf8172 0x1a2c37d803b00ba) (w 0x134c02f874b0dba 0x1f64343405f869e 0x27a41ba833100e2 0x2fc00186c900f2)))) (q (q (q (w 0x17c24a85930136 0xd3c2c580b90056 0xfb404480310162 0x17c04481bc80bf) (w 0xeb410381da80bf 0x1d2c36e868b0df6 0xcc244809480e3 0x126a019c41b0d42)) (q (w 0x89428581370ac2 0x2004037895f0992 0x266c04c82b70972 0x1b2401680670d0a) (w 0x12542c9836f0006 0xd3c2c584d30136 0xcc20d805109aa 0x17445440338d96))) (q (q (w 0x13543428801044a 0x1254001809b00a2 0x24440040678b26 0x1b9434386e300da) (w 0x1b2401680670dc2 0x150c236809b06de 0xd3c2c584d3053e 0xac038805109aa)) (q (w 0x22401880070066 0x2641f5402b80be 0x1c6c34b86eb073a 0x125401684d30b16) (w 0x26c0588463069e 0x118c1df40318d36 0x1b24288834f09a6 0xac365869b0062))))) (q (q (q (q (w 0xae044800700be 0x42c01789110c9d 0x1bd434685b30b26 0x22401586a30dbe) (w 0xbe1c2802b8162 0x1b1c13080f50cf1 0xe41bb40318056 0xbec16885ae8067)) (q (w 0x91c01a88990996 0x150401d8335113e 0xe6414180791086 0x2c4352869d0d02) (w 0x160c269829f0b2a 0x45442e4039869e 0x15041aa859f0126 0xd3c26981af00f2))) (q (q (w 0x1c6a02fc339099e 0xd340424067875e 0x1c52038c32d064e 0x2c4038408591fe) (w 0x234402084ca8113 0x8424e889f00ee 0x1a5c1cc82830346 0x1654058805f0d1e)) (q (w 0xd3c2c184d3053e 0x3dc4a680288083 0xd5438e88ff004a 0x1a1c37581af1086) (w 0x22436480390082 0xce426984cf005e 0xc40038055069e 0x172c0b884248053)))) (q (q (q (w 0x234405d4039853e 0xd3c269803b00ba 0x104189808e8083 0x1654258884700ba) (w 0x134c01d810b053e 0xc40384041869e 0x1fa202ac0b1000e 0x7ac0f481450126)) (q (w 0x228447f847d0432 0x150c39087bd0452 0xec02884d5053e 0x1760d7834f09a6) (w 0x249c01081a30535 0x1a1c34086970ed6 0xd3c2b7829f0b2a 0xcc4e9849c8043))) (q (q (w 0x16429681a30072 0xa7c2ca86af0d52 0x1e415e805f00f2 0x159400284de8067) (w 0xd5416080930452 0xcc34e86eb0dca 0x8442185410022 0xd3c19c84d3099e)) (q (w 0x11b41de80550d92 0xc40158353000e 0x1062010c02f0052 0xcfc10081a90f36) (w 0x20408b818b0a62 0x10f438e81a306f2 0x17f434989270452 0x1a1c34086970ed6)))))) (q (q (q (q (q (w 0x172c2ca835308da 0xce1a7856f053e 0xe63ad832f039d 0xa7c2a180b30799) (w 0xb64258832f0082 0xcc1a9803900ba 0x1c7403680ae8073 0x1b941e68041887a)) (q (w 0xe4370869d0dd6 0xa7c2e585430066 0x1c014802f0042 0x55a010c0310056) (w 0xd3c26980e301d2 0x1a1c23f86808067 0x9541a784d30066 0xe608a81088067))) (q (q (w 0xce01980b10151 0xd344d682b10c65 0xe8c36d4055865e 0x17624a86dd00b3) (w 0xe6c02e80590d39 0x1894072879480bb 0x1a1c34081550b26 0x95402e868d0d16)) (q (w 0xc4c1c3405d8066 0x65400784b1108e 0x1fbc3bb80f9029a 0x145c16182a70846) (w 0x256404b85670b22 0x2d40b6893111a2 0x162007c6db007e 0x26044bf403f8736)))) (q (q (q (w 0x12e405d875f0252 0x7c43ed834f09a6 0x17e0d78339099e 0x19e402f80db11f1) (w 0x1bc034862d04ae 0x1a7437483bd0162 0x36c0f9405f807e 0x17c1bb827511f2)) (q (w 0x2c401f869d035e 0xf6058805d007a 0x3a01fc32b0c65 0xd4c1de8269035e) (w 0x14428a829f0b2a 0x35c1a784d30076 0x115c313400f8d92 0x1b2401f80d7001e))) (q (q (w 0x18c03c806f00d2 0x3e01e805d0066 0x2524049803903c9 0x3c02c4033835e) (w 0x1b24195862c801f 0xe6031807900d2 0x23e400288f10065 0x20c1bb81e50022)) (q (w 0x3c34e81af0072 0xef40588339099e 0x9540de400f807a 0x138c088800f0073) (w 0x4fa007c1110736 0x112c1c9403b84ae 0x10fc1888308807b 0xdf42bb403f8886))))) (q (q (q (q (w 0xc442f887f90612 0x20a422180870422 0x17b40d783b70fe2 0x16e419c87db099e) (w 0x26c04980970692 0xa7c2e584011066 0x22cc3f2824e80b3 0x2184263832f00aa)) (q (w 0x4cc21f895f0392 0x6bc25c83b7028e 0xce43ed85ab08fa 0xfa02ac37700d2) (w 0x15e4230823f01e2 0x40e4853d0bae 0x51c099843f12be 0x11f40d784b9076e))) (q (q (w 0x134c2a083390fb6 0xddc03a806f069e 0x4c0a384da8003 0xc23e84b900de) (w 0x1bdc01687148007 0x8b41b18714805b 0xf843f081010fa2 0x1d7c0d7808b0136)) (q (w 0x133c09780b104aa 0x3c02885150672 0x95c08886790072 0xc05d400f8da2) (w 0x1a6c01d800e8007 0x2ec00c8902801f 0x1e40274019806a 0x14c324403592ae)))) (q (q (q (w 0x22c04d808d0d96 0xd601a80fa8073 0x134c1bb854100fd 0xee34d8039069e) (w 0xf2201fc1ab0fe9 0xbea027c77f1226 0x1b2447a8335052a 0xa844468443064e)) (q (w 0x12c442387cb065e 0x198c335866f035e 0xd3c2ce856f0cba 0xd242dc83390fb6) (w 0xfe01f891880a7 0x3e12c800f0cc1 0x8cc41f86890461 0x17614f85ed0702))) (q (q (w 0x14429788611291 0x1f2c3f588e280bf 0x99a03bc65d0cd6 0x5742f3407f82ba) (w 0x20e3dc86788103 0x1ac2024c15d0091 0xbc40214089801e 0x236065823a8087)) (q (w 0x182047c0c913b5 0x3543014091907e 0x266066823a812b 0x150c0ea876d1141) (w 0x1ec29340a5853e 0x2a608081e500e6 0x3c03f40af841a 0x1d9c009813880ff)))))))) (q (q (q (q (w 0x25f2009c6a508be 0x4c0d782250152 0x222403683e3038a 0x145414f8543030a) (w 0xce43ed80510a5e 0x150400289768027 0x792054c84306aa 0x2c6028852f10c2)) (q (w 0x18c034832b0c51 0x6bc2cf89490d92 0x131c4ac80028167 0xb940a6822300ea) (w 0x144279895d023a 0x2c61a680b08007 0x2ee08080b98d92 0x214c38a80130c7e))) (q (q (w 0xa7c2a1846d122a 0x34431f40bf835e 0x34e0ea81bc8183 0x13e015804f0cd1) (w 0x150c1b686650ac5 0x2ba06ac29f0bda 0x4743b381c503d6 0x1442978515084a)) (q (w 0x1a64014865c815f 0x12a014c00f0d46 0x1adc0bd86c506da 0x12e00786b90cbe) (w 0x35e38e89050c7d 0x1ad206dc98f0cbd 0x344066863f0476 0xcdc1ac40d1801e)))) (q (q (w 0x19a206ec6730cd2 0x44c1f340df86b2 0x47447482250446 0x6bc028852f0ad2) (w 0x1354378826c81c7 0x396114854d0a5e 0x1972073c79b0971 0x3c34c86a30042)) (w 0x1b40f487dc8043 0xe82074c3e31112 0x15bc02884f30032 0x19869e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,20605366676720917797990832012993486874),(1,19109802615006167592957708471202283551),(3,136352328269855),(4,594280738806770214743078084667),(5,1117019714067316767),(6,34760565187400778536706074),(7,1581242),(9,313090684633481316903372031697453972906031),(10,20605468108577185647626643623637221407),(11,10552019549200142417931),(12,123616834456649089996480543),(13,76473745654660274002067614),(14,9334917294684364857371),(15,492749472769627473792103522737424108576808),(16,8265069188810302971962),(17,337598992569959004437814758874501599469626),(20,72846045700970218079019066),(21,67707889606682459985420319),(22,623991301078208245865556205594),(23,76472823159817406016659487),(24,67707446821770997436784671),(25,421969244703354975981790823339307602886662),(26,8301710420396095037463),(27,1751943688910684175),(28,123699017801755),(29,123707540824095),(30,134697892593714),(31,4036922185888840249218562394648995687376961574),(32,61150978486698464611927125758413594679),(33,132505043984529),(34,113809185431598),(35,9334597490184165007416),(36,132505043976239),(37,623989487689438337708730089531),(38,9297978734806611484720),(39,5111761499046967536049118889885761),(40,432),(41,326709956828441930071072134852473289891870),(42,23021148768185907040628254286080737145060784857114),(43,60150082125198666234387639801687269432),(44,2609483935223558156950341001415072293790670875),(46,9187307279764779655197),(47,7969961776988289433655),(48,1116980129030930460),(50,279794096100028195572698718223),(51,623992506203507668607664840750),(53,5111761497232398106877730495143967),(54,1441214007528054825),(56,136903627554974),(57,11437373171306787553299),(59,61481906586361469475084013708197158942),(62,235),(63,102266796490799),(64,15503638575),(65,132505043869742),(66,76170812597398444479758378),(67,13356005718149585920045),(68,1523776),(70,9298023806543322030141),(71,76171476936938659389382749),(72,74959267569841918987477080),(74,1013397337801981968),(76,9298172428631372193853),(78,1824007880823758854),(79,111229698309268028334399565),(81,47521726481594169395971312704257409030),(82,74961702567081242721214519),(83,139102919278750),(84,51513385890564639801941381178567491615),(86,463918595677175822),(87,31133049881311941774147631),(88,9187446906743572283430),(89,6288163529304264331702516748574751),(90,43433863667738),(91,23575750776604730840965126),(92,9187167646733035782182),(93,75261277438615265558806575),(94,157232243326990),(95,343046002743089533972910849754649573384239),(96,1135030811826815000),(97,8892123343589384847416),(98,94905288935630121780789279),(99,93696215650149293718151206),(104,76170628508311757492068407),(105,12483182647),(106,9187041551993199403067),(107,76167934882804947652894768),(109,105557411610654),(110,614090803299731630316944285726),(111,614090803299731630316944293918),(113,34760380742478040651980846),(114,1072093857196046178592678666287),(115,986351544272609322),(116,33800793651308889628642019996533274000631676682287),(119,222104838832168),(141,1612345298024603689),(142,4362534960),(144,15100682264),(146,96722330575308749361905720),(152,32340684347767820887670790),(164,117578587760875465768837130),(172,6368961373794592712843636861444142),(173,70730646814484620961644594),(178,11142342363015744405542),(180,747788327911460495553596801038),(189,8043645209524696244251),(191,113260301246479),(195,9150296712870456139806),(201,33851841631294956146851856),(207,281388759007465396295782325568666292221724128304308268),(222,12483739762),(257,36270136028414079079350296),(268,1414163272303001611),(270,7464223873909382567510261274902572),(280,1711436585662906428),(285,1135012671697158205),(286,37478951172067865624117276),(288,175926223011896),(292,508942495175139342),(293,53175245827218287413376583166444290054),(294,8264979098123574673466),(314,30790016974870),(315,66526963761232),(330,517972787932028935),(335,413),(342,481935193277063238),(356,66528238829624),(366,1013412181410529296),(389,777502512753720606170252984367),(399,11585037196439035723821),(412,420),(420,416),(423,428),(426,93695994163116321102151711),(437,5111761499046967472980026435526686),(441,1531950),(443,2080587798),(447,76171477040524195906674718),(465,43433863667734),(468,198463056855046),(477,6369290704535133238451958136061982),(481,792356585627693820369307140151),(482,891425031574052344718489354278),(486,37783175123059151278137399),(496,6288294709540321106910483858055195),(497,62126769504303),(506,1499182),(507,9150449853955188408377),(509,111829881547431942942285874),(523,4126125166683064173642484422395012804478689324),(529,481918149437308975),(530,4362567728),(548,1441187618644942865),(557,4868357695575536308215592518082608),(560,921139219441970303187357696050),(561,16980582514),(563,7261399777570449922909246547361830),(565,792357796619792005222221922382),(570,1441187618577784849),(574,517946946456313882),(576,66527433523256),(583,16711950551),(585,35737886384145),(588,11807033199947460124720),(599,1441187618846343197),(604,517946396431958042),(607,213856219643910),(610,409860005374976025),(611,213308745809960),(612,222652312666118),(618,3547451),(619,96723215973965195295293487),(627,3318043),(632,1121530462063755417),(633,3547423),(635,220455571390504),(638,8120967257),(649,7505070978810781986962331767668786),(650,3547439),(663,3547447),(665,62568995223723860239441951),(672,1288077325875011610),(679,579425458704447166655320440862),(683,623979815102064584239539298362),(685,224306009833544),(686,3318099),(692,4362567736),(695,3514703),(708,481917599077490714),(718,3514721),(719,11437373169657520209951),(724,1441214007528095791),(725,3449191),(732,3416427),(760,51509958133631061579194132508788801546),(764,76171182081788900721557551),(771,7464521003396424265348751452274735),(792,8043645190834743615543),(830,1080943079768596527),(853,1013396787307986972),(883,837756952401887248),(887,517973337956999210),(910,68723839295536),(916,12322934001327489499206),(924,1288079525166702614),(931,8486484160886587252763),(932,7261682063565781206096727329161263),(935,34155733482339522803359800),(938,7261682063566002567025611843829807),(940,990463861641951598581708652594),(943,4243233054552609906714),(947,11142297321521979711530),(948,1441214007528063023),(952,106394327572154627270574144),(955,11142315338119512449038),(956,8855419042361449373723),(966,1288077324264357913),(976,6369300608055669179713394143805487),(979,1441218405574606903),(980,487304290122605574295806762269036482232358),(981,8634112159971199967296),(992,9150449851754554531870),(994,68723839205405),(995,8486340029205837258813),(997,8633787858466026315806),(1005,3449203),(1008,8486484158686758821927),(1012,1918659564040838266886),(1015,11142315338119445266446),(1017,1116976274834137143),(1018,13208332681418425950255),(1019,11806461178466844139537),(1030,8634112156672665083962),(1032,8855301948767514066991),(1033,1318502717786347765769675554766854),(1034,1121530463741853912),(1035,105563787100206),(1041,1842040971433844776),(1043,13356005721448725102666),(1051,13577312604388730871887),(1056,66524816007216),(1057,1288077325875011598),(1059,1585329197751697487),(1064,1288072926217846801),(1065,11806425149669825175577),(1066,10551974509357457203214),(1069,74962256118053577792389167),(1073,33853797224876791600390188),(1075,1695759),(1083,792357796619918106011788296298),(1093,1585329197751664719),(1098,8486322008206566809616),(1104,1441220604597854264),(1106,16712081639),(1107,19109802600150887121537648772040089626),(1109,111225787599529898595065903),(1110,1761303),(1115,10551947485560669921311),(1120,3506368),(1130,1747432393037717551),(1136,9298239982621621100591),(1140,11437499272096421175334),(1143,139102919057565),(1151,562985691509047338),(1164,13355929156955920621615),(1172,91277847448039477437923375),(1184,16711999600),(1187,544997681681326127),(1188,11437499272096421175318),(1196,1751932692720738310),(1197,1121530462734844057),(1199,1751930493697449994),(1217,960732746783178471124440047654),(1223,1302574),(1231,9150404801458388541468),(1252,1139540462795194525),(1253,9298023770806375309376),(1255,9298140900131283918875),(1258,9150422813660022513722),(1259,9298275989428407902297),(1266,11806479223652350386231),(1271,8855365002463449587776),(1288,1035951616198672408),(1289,7505070978810781734718419558088734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577733 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x37c364832f00bd 0x1c32e87c101ba 0x150202fc1d5001e 0x13cc007865f003a) (w 0x14c33640dd80a2 0x1b42029c07d0cd2 0x1b3436786d30082 0x172c2a186b10db2)) (q (w 0x7540384041853e 0x13cc433884280e3 0x118206fc6c900a2 0x175c40983b7010e) (w 0x256404b803303d2 0x1e442185410b3e 0x16e4028852f09e6 0xce43ed81af0692))) (q (q (w 0x1a6c053804081d7 0x2020c07d001e 0x1aec35c86bd003a 0x6244807d001e) (w 0xc37c809b114d 0x26c1a68630803b 0x112c0068569102a 0x11b41db843f002a)) (q (w 0x122419c87db035e 0x3614f854300da 0x1940378075016d 0x1d1c39c88550972) (w 0x13cc007800d0dee 0x150c036801d00a2 0x11f200ec07d053e 0x116c3bc805704d6)))) (q (q (q (w 0xd242dc870f0e2e 0x34381406580fa 0xad4007801d0e02 0x122403e800100ca) (w 0x3ac37c400d88da 0x210c1aa88b7000a 0x194036800d0d92 0x13cc14f85430002)) (q (w 0x11b403e80510a5e 0x7b4311400d8912 0xc9c197834d0e9e 0x19bc3338a130d92) (w 0x3c00686690cbe 0x1a6c0d7804100be 0x3603e83390fb6 0x5ec35e80550a25))) (q (q (w 0x75400786bb0d72 0x6bc03e83390fb6 0x15402c89ce803b 0xb202ac07d03aa) (w 0x1bd2016c0550e8e 0x37a02ac70b018a 0x19c0358055005a 0x14426a81d5003a)) (q (w 0x1a6c0d7804100fa 0xdac334401d801a 0x3c34d800d003a 0xac000400d8082) (w 0x76010800f00a6 0x8400e804f0095 0x263c0078041001a 0x7601d8660801b))))) (q (q (q (q (w 0x72010c0a90d91 0x36006801d931e 0xa7c2a187a70775 0x6bc03e805109aa) (w 0xb600380768057 0x4c427b81b10eb1 0x5a40b28147052a 0xf441ea85a903d2)) (q (w 0x1a6435488110202 0x1a9440687490d4e 0xa7c2a181d5001e 0x1f6c2d580510a2a) (w 0xee006807d0672 0x1d54494841d1231 0x1aec35f86bd0f56 0x4c05d404183aa))) (q (q (w 0x6bc38b870d0c6e 0x16e4006803b0082 0x145419c85ab0692 0x11b4007807d00a2) (w 0x1c5c4a388530e32 0xec020829f0a86 0x16ac1a485b9001a 0x1f402885150672)) (q (w 0x9ac4744013801e 0x6bc21181011252 0x2744e487e08097 0x87407780ff07fe) (w 0x6141f1806d02ca 0x12c38780090f8e 0x108c1108223044a 0x104009812f0ebe)))) (q (q (q (w 0x754007803b035e 0x145414f85cb0a86 0xce42d580510a5e 0x3403e83490b72) (w 0x10434c40098912 0x16ac0288515001e 0x1f41a485b90672 0xb1c34e4013801a)) (q (w 0x5a415d82cf004a 0x4043fa88271156 0x203435386a90d5e 0x145414f85cb0d4a) (w 0x16e419c85ab00a2 0x4c006807d0692 0x2fc43b40258012 0x150c0ea800f0e2e))) (q (q (w 0x4c006807d053e 0x21201dc0250012 0x1060d7812f0096 0x4c00480250076) (w 0x14428a852f001a 0x2400580da8013 0x1143b8400d801e 0x4e19382cd065e)) (q (w 0x150404b80050065 0x161aa80791086 0x4c012c6c901b6 0x13cc14f8595077a) (w 0x1ada009c0510a5e 0x1ca415683ef01ce 0x172c14c8291106e 0x1afc1a7856f053e)))))) (q (q (q (q (q (w 0x156c00c80da8067 0x211c189809f0066 0x4c35989ef1116 0xa7c2e585950d72) (w 0x123c01240138d7e 0x14429784f3077a 0x1a64004800d0026 0x3603e800f0d7a)) (q (w 0x1fcc3e0822700c1 0x754007800b0056 0x2e1de80e303de 0x24006869b00e2) (w 0x1b240028660801b 0x14429784f3001a 0x263c004869b077a 0x4e0ea807f001b))) (q (q (w 0x1da424c80c9133d 0x89c14f8543030a 0x19f200cc1d510b6 0x195438f88410196) (w 0x75442d82270032 0x150c07487168033 0xce43ed81af053e 0x16c01e849e804b)) (q (w 0x3fc00883ff097e 0x5943bb84c7043a 0x150c0c2806d0ed2 0x14428a829f0b96) (w 0x88c110875f025e 0x1b4c0d78423044a 0xef400c846d004a 0x2400780890912)))) (q (q (q (w 0x1a6c009807d001a 0x183417386068013 0x172c35c80cb0d7e 0x13543d08013053e) (w 0x2436281af00a2 0x1f434d800f0d7a 0x3c3d080cd001a 0x1f4006805109aa)) (q (w 0x2434d81af0026 0x1c5c1e6871a8023 0x17e406480d68033 0x238426a830b0026) (w 0x3c0d7812f11fe 0x1a6c00480110032 0x304006807d00a2 0x4bc47f872110a6))) (q (q (w 0x6bc00480110032 0xa7c2a180130d36 0x1172004c07d001a 0x24069400d862a) (w 0x3c00380da8013 0x3c00386608023 0x3640c34013931e 0x12bc3028641008e)) (q (w 0x7543e080890fee 0xa7c2a1865d0ce6 0x19a400780070026 0x181200cc00f000e) (w 0x643fb84af0d56 0x1f04339829f0a86 0x3c00381d50cba 0x31a00cc0130112))))) (q (q (q (q (w 0x96352823d0202 0x9447480cb1129 0x124c00c848903aa 0x14429781ef0ad2) (w 0x4c420817d02ee 0x67a012c0ab0112 0x27419686c911de 0x3fc0af80ef0972)) (q (w 0x88c4a488e900c6 0x106c01283bd0dce 0x23042ce84930032 0x14bc14f85e1001e) (w 0x21040be817700a2 0x7bc00485690026 0x13f406140258112 0x3c0f78025024a))) (q (q (w 0x5d4004829f0a86 0x9606980891082 0x6b40eb80370fdd 0x1454212842311aa) (w 0x1b5a015c1e900a2 0xb7400c4025804a 0x33404a4033804a 0x124c00c8033095e)) (q (w 0x9414f854303de 0x4e36b80890026 0x6609581770ecd 0x1982012c05b0141) (w 0x634d8001131e 0x3f402b80030e05 0x14429788e901c6 0x82001c3490b72)))) (q (q (q (w 0x109400d8225069a 0x3c0ac8637005e 0x14426a852f09e6 0xc0f581ed03d2) (w 0x4c236869b0cc2 0x1f4004841b0912 0xce18f84168043 0x14426a83b7002a)) (q (w 0xce43ed81af0b56 0xd3400d401583d6 0x18d400286c9005e 0x14429784f3001e) (w 0x1a6c330800303da 0x106c244801308da 0x54000807d0012 0x1f433080030042))) (q (q (w 0x2423684890836 0x6000869b0026 0x13541db801f0065 0xd242dc85ab00a2) (w 0x7ac19c87db035e 0x6f44c78000800b 0x4c00488a503aa 0x4bc080803e8003)) (q (w 0x16ac35e86bb0f56 0x5619c83490b72 0x58c12580cb0cc1 0x3fc30b86510446) (w 0x12bc2b4811d0202 0xa7c2a188e90926 0x14429784f30a2a 0x122434d8001002a))))))) (q (q (q (q (q (q (w 0x18da00dc00f00fa 0x40402583550172 0x6bc028852f0a2a 0x89407f87e8803f) (w 0x108c049809707c2 0x7c386812f0b12 0x6bc028852f0a2a 0x12fc1358218803f)) (q (w 0x1b2403d8073015e 0x79431b89830162 0x14bc28a81010096 0x7b40d7805109aa) (w 0x108c06487c68043 0x1984010870d0c6a 0x7a40f681eb003e 0x3c0d780150036))) (q (q (w 0x4c34d848900fa 0x25040ea81bd0002 0x600980090836 0x263c06e80350cc1) (w 0x14bc4a480630002 0x1b4200dc69b00a2 0x1f400d80e300ae 0x11b424480090836)) (q (w 0x1a6c00983490b72 0x185c07087c68037 0x5422481010ad2 0x1f400788e90036) (w 0xa7c2a180010912 0x6e34d80510a5e 0x4b43778151042d 0x118408d85d909ee)))) (q (q (q (w 0x56c35d87ab038e 0x16ac02884d50d7a 0x200fc3390fb6 0x89c211401d803a) (w 0x74010870d1422 0x6bc00d801f03da 0x122403e800f0d36 0x118c000801308da)) (q (w 0x2420d89410026 0x272c0ad40018026 0x263c03b40138d86 0xce43ed800f000e) (w 0x155a00dc07d0002 0x1ab435187f70dce 0x76000800f0d32 0x740d780410025))) (q (q (w 0x1c43b80770036 0xa7c2a181d5001e 0x1f6c028852f0a2a 0x6e03e80010672) (w 0x1442798027002d 0x257c0d88274802f 0x16dc1e281050992 0x8e441180ef098e)) (q (w 0xa7c2a18241046e 0x1f1200ec3390b56 0xa5405185f10312 0xfec03c8843060a) (w 0x110c22584f10d92 0x14429784f3087e 0x7e00b83390fb6 0x2f41e282950751))))) (q (q (q (q (w 0x7c0d881d903ae 0x740f381ed0c4e 0x20c3058475002e 0x150c20d865d0052) (w 0x16ac02884f3053e 0x2400d846d0672 0x203400786990d4e 0x435786a500fa)) (q (w 0x24c1844017931e 0x1a4262855d06ee 0x46c10180a901de 0x115404384430166) (w 0x1eac362865f08a6 0x13cc35e815b0d76 0x16e42d580510a5e 0x1f6c0d7846d0692))) (q (q (w 0xc33a401d8672 0xe14f85431142 0x110a002c0050e29 0x1f2c06a805d004a) (w 0x139c0a486690cd6 0x51407784c70326 0x1c7447f847d0432 0x7a40f580050452)) (q (w 0x74033800303ce 0x14426a84f30836 0xce43ed81af08da 0x228402b80e28007) (w 0xd242dc829f0a86 0x5c4c78002803f 0x1f40008009001e 0x8dc3d440038036)))) (q (q (q (w 0xa7c2a18241023a 0x119a00bc3390b56 0x6400b81e903d6 0x203435286af0202) (w 0x106c00786a70d32 0x16ac02885150012 0x5e03e80010672 0x54211848b1231)) (q (w 0x16e435e815b0f56 0x39200ac1af0692 0x1c6c00cc70d0042 0xc00b80150082) (w 0x1454297801b08da 0x1f4000800f00a2 0x4c40b801c8007 0x40078699035e))) (q (q (w 0x2643d3401380fa 0x4007802c8037 0x112c4ad401d80fa 0x64c0a4854f0c46) (w 0x1c7410c8145098e 0x7ac002822911fe 0x7c0f381e903da 0x106c007801d08da)) (q (w 0x14426a84f30006 0x6bc00980670012 0x419c87db0d36 0x8a002c98f00fa) (w 0x1a64357801708da 0x1f40008003001e 0x6443b4003800a 0xc00a80410e36)))))) (q (q (q (q (q (w 0xa7c2a181d5001e 0x4028852f0a2a 0xe069800500fa 0x2754126848d0591) (w 0xfdc3d3823b0192 0xa7c2a181d50d5a 0x4357800f0d32 0x1c1bf40058d46)) (q (w 0x4e00081d5001e 0x187a00ac00101a1 0x5e3fb87a7011a 0x3c00380130cb9) (w 0x1ab400d80048027 0x414f8543001e 0x6600880058026 0x275c13b88630901))) (q (q (w 0x89411d82230192 0x1c9c0f787a7009a 0x106c0ea800f0e16 0xa7c2a18003077a) (w 0x4400980010012 0x23c118401b8032 0x13da00ec29f0bda 0x3430e85d90312)) (q (w 0x7ac048801d019e 0x228438483c303d2 0x6c11489e50e3a 0x414f8543001e) (w 0x4400c800b0026 0x4c00a800b8006 0x294009400d8022 0x3400580190022)))) (q (q (q (w 0x1600280888017 0x150c00789e5002d 0x11aa006c001053e 0x228426b802b0086) (w 0x1400687270452 0x2414f854310ee 0x75403e8001001e 0x229404480130016)) (q (w 0x1a14000c0090006 0x1b4a002c3f50007 0x1a6c002800f0a66 0x12004c6610112) (w 0xc13180090092 0xc01886608007 0x3c35880010d0a 0x16000868504c6))) (q (q (w 0x21443c681210c1d 0x123c02886c909e6 0x1a6c00780070072 0xe00186c7000a) (w 0x1a1400182630cc1 0xe12980018002 0x2002c25b0001 0x97c000400786e6)) (q (w 0x22c05a86608003 0xe8a004c6c706ca 0x1b2433086c7115a 0x1b3c00280808017) (w 0x24365829d015a 0x1f4368817f0016 0x1600080070d8e 0x198412480030d61))))) (w 0x2602480048007 0x219c00480030da5 0x38001000a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h80 h95 h97 h125
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2577733 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1418,Z2755,Z3895⟩,⟨Z548,Z1754,(R (R Z3119 u123 123) u128 128),Z4034⟩,⟨Z935,Z2076,Z3498,Z4135⟩,⟨Z1189,Z2345,Z3721,Z1189⟩⟩,⟨⟨(R Z272 u2 2),Z1500,Z2878,Z3918⟩,⟨Z640,Z1868,(R (R Z3226 u125 125) u128 128),Z4055⟩,⟨(R u82 Z1007 82),(R Z2193 u59 59),Z3561,Z4164⟩,⟨Z1235,(R u63 Z2401 63),Z3764,Z1235⟩⟩,⟨⟨Z323,Z1527,(R (R Z2935 u59 59) u61 61),Z3940⟩,⟨(R u95 (R u80 Z753 80) 95),(R Z1983 u55 55),Z3318,Z4076⟩,⟨(R (R Z1072 u69 69) u81 81),Z2239,Z3613,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1290 18),(R (R Z2615 u55 55) u59 59),Z3810,(R u18 Z1290 18)⟩⟩,⟨⟨Z497,(R u127 (R u95 Z1597 95) 127),(R Z2991 u50 50),(R u97 Z3968 97)⟩,⟨(R u80 Z818 80),Z2026,Z3395,Z4108⟩,⟨Z1132,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3651,Z1132⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2673 u50 50),Z3858,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1439,Z2762,Z3901⟩,⟨(R u80 Z609 80),(R Z1768 u33 33),Z3177,Z4039⟩,⟨(R Z940 u17 17),(R Z2086 u33 33),Z3521,Z4139⟩,⟨Z1196,Z2358,Z3738,Z1196⟩⟩,⟨⟨Z305,Z1504,(R Z2884 u55 55),Z3925⟩,⟨(R (R Z665 u69 69) u73 73),(R u34 Z1906 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4061⟩,⟨Z1025,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3575,Z1025⟩,⟨Z1242,(R Z2458 u16 16),Z3786,Z1242⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1538,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),(R u97 Z3948 97)⟩,⟨(R u80 Z804 80),(R (R (R Z2008 u101 101) u111 111) u119 119),Z3325,(R u97 Z4082 97)⟩,⟨(R u18 Z1082 18),Z2255,Z3617,(R u18 Z1082 18)⟩,⟨(R u18 Z1306 18),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3823,(R u18 Z1306 18)⟩⟩,⟨⟨Z518,Z1606,(R (R Z3016 u106 106) u114 114),Z3972⟩,⟨(R u80 Z822 80),Z2033,Z3460,Z4112⟩,⟨(R (R Z1154 u31 31) u55 55),Z2330,Z3682,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1395,(R (R Z2696 u100 100) u114 114),Z3866,Z1395⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1455,(R Z2778 u50 50),Z3906⟩,⟨Z628,(R u34 Z1801 34),(R Z3198 u61 61),Z4045⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z2125 34),Z3540,Z4155⟩,⟨Z1202,(R u63 Z2385 63),Z3749,Z1202⟩⟩,⟨⟨Z310,Z1509,(R (R Z2909 u119 119) u128 128),Z3930⟩,⟨Z724,(R u34 Z1917 34),(R u63 Z3268 63),(R u97 Z4066 97)⟩,⟨Z1039,Z2224,Z3582,Z1039⟩,⟨Z1251,(R u80 Z2476 80),Z3793,Z1251⟩⟩,⟨⟨(R u80 Z397 80),Z1546,Z2969,Z3955⟩,⟨(R u80 Z810 80),Z2013,Z3335,(R u97 Z4094 97)⟩,⟨(R u18 Z1094 18),(R (R Z2275 u100 100) u106 106),Z3632,(R u18 Z1094 18)⟩,⟨(R u82 Z1332 82),Z2652,Z3833,(R u82 Z1332 82)⟩⟩,⟨⟨Z525,(R (R Z1630 u16 16) u31 31),Z3087,Z3978⟩,⟨(R u82 Z907 82),Z2047,Z3465,Z4119⟩,⟨(R u95 Z1169 95),Z2335,Z3691,(R u95 Z1169 95)⟩,⟨Z1403,(R (R Z2721 u55 55) u61 61),Z3875,Z1403⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1470 u31 31) u61 61),(R (R Z2802 u102 102) u114 114),Z3913⟩,⟨Z633,(R u34 Z1813 34),Z3220,Z4050⟩,⟨(R u18 Z983 18),Z2170,Z3546,Z4160⟩,⟨Z1223,(R u63 Z2394 63),Z3760,Z1223⟩⟩,⟨⟨Z317,Z1515,Z2922,Z3936⟩,⟨(R (R Z747 u16 16) u31 31),Z1965,(R u63 Z3272 63),Z4070⟩,⟨(R Z1048 u17 17),Z2231,Z3595,(R Z1048 u17 17)⟩,⟨Z1268,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3803,Z1268⟩⟩,⟨⟨(R u1 Z423 1),(R u127 (R u95 Z1589 95) 127),Z2978,Z3960⟩,⟨(R u80 Z814 80),Z2019,Z3363,(R u97 Z4102 97)⟩,⟨(R u82 Z1120 82),(R Z2299 u61 61),Z3639,(R u82 Z1120 82)⟩,⟨Z1344,Z2656,Z3847,Z1344⟩⟩,⟨⟨Z531,(R u95 (R u80 Z1640 80) 95),(R Z3094 u59 59),(R u97 Z4021 97)⟩,⟨Z922,Z2065,Z3491,Z4128⟩,⟨Z1185,Z2341,Z3703,Z1185⟩,⟨Z1411,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),Z3883,Z1411⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1420,Z2756,Z3896⟩,⟨Z557,Z1763,(R (R Z3120 u123 123) u128 128),Z4035⟩,⟨Z936,Z2077,Z3500,Z4136⟩,⟨Z1190,Z2349,Z3722,Z1190⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z1501,(R Z2880 u55 55),Z3919⟩,⟨Z643,Z1872,(R (R Z3227 u125 125) u128 128),Z4056⟩,⟨(R u82 Z1011 82),(R Z2195 u59 59),Z3564,Z4165⟩,⟨Z1236,(R u63 Z2402 63),Z3765,Z1236⟩⟩,⟨⟨Z335,Z1530,(R (R Z2938 u59 59) u61 61),Z3944⟩,⟨(R u95 (R u80 Z756 80) 95),(R Z1984 u55 55),Z3319,Z4077⟩,⟨(R (R Z1075 u69 69) u81 81),Z2240,Z3614,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u18 Z1293 18),(R (R Z2616 u55 55) u59 59),Z3813,(R u18 Z1293 18)⟩⟩,⟨⟨Z512,(R u127 (R u95 Z1598 95) 127),Z2992,Z3969⟩,⟨(R u80 Z819 80),Z2028,Z3424,Z4109⟩,⟨Z1135,(R (R (R Z2326 u101 101) u111 111) u125 125),Z3663,Z1135⟩,⟨(R (R Z1366 u31 31) u59 59),Z2678,Z3860,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1440,Z2767,Z3902⟩,⟨Z618,(R Z1769 u33 33),Z3195,Z4040⟩,⟨(R Z941 u17 17),(R Z2089 u33 33),Z3524,Z4140⟩,⟨Z1197,Z2359,Z3739,Z1197⟩⟩,⟨⟨Z307,Z1506,Z2897,(R u97 Z3927 97)⟩,⟨Z671,(R u34 Z1910 34),(R u63 Z3265 63),Z4062⟩,⟨Z1027,(R (R (R Z2221 u99 99) u111 111) u123 123),Z3577,Z1027⟩,⟨Z1245,(R Z2459 u16 16),Z3787,Z1245⟩⟩,⟨⟨Z353,Z1539,Z2965,Z3949⟩,⟨(R u80 Z805 80),(R (R (R Z2009 u99 99) u111 111) u119 119),Z3327,(R u97 Z4084 97)⟩,⟨(R u18 Z1083 18),Z2256,Z3618,(R u18 Z1083 18)⟩,⟨Z1311,(R (R (R Z2643 u99 99) u113 113) u119 119),Z3826,Z1311⟩⟩,⟨⟨Z519,Z1617,(R (R Z3017 u106 106) u114 114),Z3975⟩,⟨(R u80 Z823 80),Z2034,Z3462,Z4113⟩,⟨(R (R Z1155 u31 31) u55 55),Z2331,Z3683,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1399,(R (R Z2699 u100 100) u114 114),Z3868,Z1399⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1464,(R Z2779 u50 50),Z3908⟩,⟨Z630,(R u34 Z1802 34),(R Z3199 u61 61),Z4046⟩,⟨(R u18 Z971 18),(R u34 Z2128 34),Z3542,Z4156⟩,⟨Z1205,(R u63 Z2388 63),Z3756,Z1205⟩⟩,⟨⟨Z314,Z1510,(R (R Z2910 u119 119) u128 128),Z3931⟩,⟨Z735,(R u34 Z1922 34),(R u63 Z3269 63),Z4067⟩,⟨Z1043,Z2226,Z3585,Z1043⟩,⟨Z1254,(R u80 Z2479 80),Z3794,Z1254⟩⟩,⟨⟨(R u1 Z417 1),(R u127 (R u95 Z1583 95) 127),Z2971,Z3956⟩,⟨(R u80 Z811 80),Z2014,Z3337,(R u97 Z4096 97)⟩,⟨(R u82 Z1103 82),Z2276,Z3633,(R u82 Z1103 82)⟩,⟨Z1337,Z2653,Z3835,Z1337⟩⟩,⟨⟨Z528,(R (R Z1631 u16 16) u31 31),Z3091,Z3979⟩,⟨(R u82 Z910 82),Z2057,Z3467,Z4123⟩,⟨(R Z1178 u119 119),Z2337,Z3692,(R Z1178 u119 119)⟩,⟨Z1404,(R (R Z2722 u55 55) u61 61),Z3880,Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1471 u31 31) u61 61),Z2859,Z3914⟩,⟨Z634,Z1854,Z3221,(R u97 Z4052 97)⟩,⟨(R u18 Z985 18),Z2174,Z3553,Z4161⟩,⟨Z1226,(R u63 Z2396 63),Z3761,Z1226⟩⟩,⟨⟨Z318,Z1516,Z2932,Z3937⟩,⟨(R (R Z748 u16 16) u31 31),Z1971,(R u63 Z3273 63),Z4073⟩,⟨Z1051,Z2233,Z3596,Z1051⟩,⟨Z1274,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3805,Z1274⟩⟩,⟨⟨(R u1 Z424 1),(R u127 (R u95 Z1592 95) 127),Z2981,Z3964⟩,⟨(R u80 Z815 80),Z2020,Z3372,Z4103⟩,⟨Z1126,(R Z2300 u61 61),Z3641,Z1126⟩,⟨Z1349,Z2665,Z3848,Z1349⟩⟩,⟨⟨Z532,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3096 u59 59),Z4025⟩,⟨Z924,Z2067,Z3493,Z4129⟩,⟨Z1186,Z2342,Z3704,Z1186⟩,⟨Z1412,(R (R (R Z2748 u113 113) u119 119) u125 125),Z3884,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1429,Z2757,Z3897⟩,⟨(R (R Z559 u67 67) u73 73),Z1764,(R Z3121 u123 123),(R u97 Z4037 97)⟩,⟨Z937,Z2080,Z3505,Z4137⟩,⟨Z1191,Z2351,Z3733,Z1191⟩⟩,⟨⟨Z300,Z1502,(R Z2881 u55 55),Z3923⟩,⟨Z648,(R Z1875 u33 33),(R Z3228 u125 125),Z4059⟩,⟨Z1021,(R Z2196 u59 59),Z3572,Z4166⟩,⟨Z1239,Z2435,Z3773,Z1239⟩⟩,⟨⟨Z336,Z1533,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z3945⟩,⟨Z761,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3321,Z4078⟩,⟨(R u18 Z1077 18),Z2241,Z3615,(R u18 Z1077 18)⟩,⟨(R u18 Z1299 18),(R (R Z2620 u55 55) u59 59),Z3816,(R u18 Z1299 18)⟩⟩,⟨⟨Z513,(R u127 (R u95 Z1599 95) 127),Z2995,Z3970⟩,⟨(R u80 Z820 80),Z2029,Z3445,Z4110⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3668,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2682,Z3861,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1452,Z2768,Z3903⟩,⟨Z621,(R Z1770 u33 33),Z3196,Z4041⟩,⟨Z961,(R u34 Z2119 34),Z3538,Z4153⟩,⟨Z1199,Z2365,Z3741,Z1199⟩⟩,⟨⟨Z308,Z1507,(R (R Z2906 u119 119) u128 128),Z3928⟩,⟨(R u80 Z701 80),(R u34 Z1911 34),(R u63 Z3266 63),Z4063⟩,⟨Z1032,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z3578,Z1032⟩,⟨Z1247,(R Z2460 u16 16),Z3789,Z1247⟩⟩,⟨⟨(R Z377 u16 16),Z1541,Z2966,Z3951⟩,⟨(R u80 Z807 80),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3328,(R u97 Z4086 97)⟩,⟨(R u18 Z1087 18),Z2259,Z3619,(R u18 Z1087 18)⟩,⟨(R u82 Z1323 82),(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z3829,(R u82 Z1323 82)⟩⟩,⟨⟨Z522,(R Z1628 u31 31),Z3071,Z3976⟩,⟨(R u18 Z890 18),Z2045,Z3463,Z4114⟩,⟨(R u95 Z1166 95),Z2332,Z3684,(R u95 Z1166 95)⟩,⟨Z1400,Z2700,Z3873,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z1468 u31 31),Z2781,Z3909⟩,⟨Z631,(R u34 Z1810 34),(R Z3200 u61 61),Z4048⟩,⟨(R u18 Z972 18),(R u34 Z2131 34),Z3543,Z4157⟩,⟨Z1208,(R u63 Z2390 63),Z3758,Z1208⟩⟩,⟨⟨Z315,Z1512,(R Z2911 u128 128),Z3934⟩,⟨(R (R Z745 u16 16) u31 31),Z1958,(R u63 Z3270 63),Z4068⟩,⟨(R Z1044 u17 17),Z2228,Z3589,(R Z1044 u17 17)⟩,⟨(R Z1256 u17 17),(R (R Z2482 u111 111) u128 128),Z3799,(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z420 1),(R u127 (R u95 Z1586 95) 127),Z2972,Z3957⟩,⟨(R u80 Z812 80),Z2016,Z3339,(R u97 Z4098 97)⟩,⟨(R u82 Z1109 82),Z2285,Z3635,(R u82 Z1109 82)⟩,⟨Z1341,Z2654,Z3837,Z1341⟩⟩,⟨⟨Z529,(R u95 (R u80 Z1635 80) 95),(R Z3092 u59 59),Z3980⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2059 u100 100) u102 102),Z3488,Z4124⟩,⟨Z1182,Z2338,Z3696,Z1182⟩,⟨Z1406,(R (R Z2724 u55 55) u61 61),Z3881,Z1406⟩⟩⟩,⟨⟨⟨Z218,(R (R Z1473 u31 31) u61 61),Z2872,Z3916⟩,⟨Z637,Z1866,(R (R Z3224 u125 125) u128 128),Z4053⟩,⟨(R u82 Z998 82),Z2179,Z3559,Z4162⟩,⟨Z1227,(R u63 Z2398 63),Z3762,Z1227⟩⟩,⟨⟨Z319,Z1525,(R (R Z2933 u59 59) u61 61),Z3938⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1979 u55 55),(R u63 Z3274 63),Z4074⟩,⟨Z1064,Z2235,Z3598,Z1064⟩,⟨(R (R Z1282 u73 73) u81 81),Z2594,Z3806,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z426 1),(R u127 (R u95 Z1594 95) 127),(R Z2989 u50 50),Z3965⟩,⟨(R u80 Z816 80),Z2021,Z3384,Z4104⟩,⟨Z1129,(R Z2302 u61 61),Z3642,Z1129⟩,⟨Z1355,(R Z2670 u50 50),Z3849,Z1355⟩⟩,⟨⟨Z536,Z1751,Z3111,Z4030⟩,⟨Z926,Z2070,Z3495,Z4131⟩,⟨Z1187,Z2343,Z3706,Z1187⟩,⟨Z1413,(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),Z3885,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1433,Z2761,Z3900⟩,⟨Z565,Z1765,(R (R Z3122 u123 123) u128 128),Z4038⟩,⟨(R Z938 u17 17),Z2083,Z3517,Z4138⟩,⟨Z1192,Z2354,Z3735,Z1192⟩⟩,⟨⟨Z302,Z1503,(R Z2883 u55 55),Z3924⟩,⟨Z660,(R Z1877 u33 33),(R u63 Z3235 63),Z4060⟩,⟨Z1023,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z3574,Z4167⟩,⟨Z1241,Z2446,Z3774,Z1241⟩⟩,⟨⟨Z346,Z1535,(R (R (R Z2961 u105 105) u123 123) u125 125),Z3946⟩,⟨(R u95 Z762 95),(R (R (R Z2006 u99 99) u101 101) u111 111),Z3323,(R u97 Z4080 97)⟩,⟨(R u18 Z1081 18),Z2242,Z3616,(R u18 Z1081 18)⟩,⟨(R u18 Z1303 18),(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z3817,(R u18 Z1303 18)⟩⟩,⟨⟨Z517,(R u95 Z1600 95),Z3004,Z3971⟩,⟨(R u80 Z821 80),Z2031,Z3447,Z4111⟩,⟨(R (R Z1153 u31 31) u55 55),Z2329,Z3670,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1394,Z2691,Z3864,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1453,(R Z2776 u50 50),(R u97 Z3905 97)⟩,⟨Z622,(R u34 Z1800 34),Z3197,Z4044⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z2122 34),Z3539,Z4154⟩,⟨Z1200,Z2371,Z3745,Z1200⟩⟩,⟨⟨Z309,Z1508,(R (R Z2907 u119 119) u128 128),Z3929⟩,⟨(R u80 Z712 80),(R u34 Z1916 34),(R u63 Z3267 63),Z4064⟩,⟨Z1038,Z2223,Z3579,Z1038⟩,⟨Z1248,(R u80 Z2474 80),Z3792,Z1248⟩⟩,⟨⟨(R u80 Z394 80),Z1542,Z2968,Z3952⟩,⟨(R u80 Z808 80),Z2011,Z3333,(R u97 Z4092 97)⟩,⟨(R u18 Z1089 18),Z2268,Z3620,(R u18 Z1089 18)⟩,⟨(R u82 Z1329 82),Z2647,Z3830,(R u82 Z1329 82)⟩⟩,⟨⟨Z524,(R (R Z1629 u16 16) u31 31),Z3085,Z3977⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2046,Z3464,Z4115⟩,⟨Z1167,Z2333,Z3686,Z1167⟩,⟨Z1401,Z2710,Z3874,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1469 u31 31) u61 61),Z2794,Z3912⟩,⟨Z632,(R u34 Z1811 34),(R Z3201 u61 61),Z4049⟩,⟨(R u18 Z981 18),(R u34 Z2134 34),Z3545,Z4158⟩,⟨Z1218,(R u63 Z2392 63),Z3759,Z1218⟩⟩,⟨⟨Z316,Z1513,Z2912,Z3935⟩,⟨(R Z746 u16 16),Z1962,(R u63 Z3271 63),Z4069⟩,⟨(R Z1046 u17 17),Z2229,Z3591,(R Z1046 u17 17)⟩,⟨(R Z1259 u17 17),Z2499,Z3800,(R Z1259 u17 17)⟩⟩,⟨⟨(R u1 Z421 1),(R u127 (R u95 Z1588 95) 127),Z2977,Z3959⟩,⟨(R u80 Z813 80),Z2017,Z3341,(R u97 Z4100 97)⟩,⟨(R u82 Z1113 82),(R Z2297 u61 61),Z3637,(R u82 Z1113 82)⟩,⟨Z1343,Z2655,Z3842,Z1343⟩⟩,⟨⟨Z530,(R u95 (R u80 Z1638 80) 95),(R Z3093 u59 59),Z4019⟩,⟨Z917,(R (R Z2060 u100 100) u102 102),Z3489,Z4127⟩,⟨Z1184,Z2339,Z3697,Z1184⟩,⟨Z1407,(R (R Z2726 u55 55) u61 61),Z3882,Z1407⟩⟩⟩,⟨⟨⟨Z249,(R u95 Z1487 95),Z2875,Z3917⟩,⟨Z638,Z1867,(R (R Z3225 u125 125) u128 128),Z4054⟩,⟨(R u82 Z1000 82),(R Z2191 u59 59),Z3560,Z4163⟩,⟨Z1228,(R u63 Z2399 63),Z3763,Z1228⟩⟩,⟨⟨Z320,Z1526,(R (R Z2934 u59 59) u61 61),Z3939⟩,⟨(R Z750 u31 31),(R Z1982 u55 55),Z3317,Z4075⟩,⟨(R (R Z1070 u69 69) u81 81),Z2236,Z3602,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1287 u73 73) u81 81),Z2598,Z3809,(R (R Z1287 u73 73) u81 81)⟩⟩,⟨⟨Z469,(R u127 (R u95 Z1595 95) 127),(R Z2990 u50 50),Z3966⟩,⟨(R u80 Z817 80),Z2025,Z3385,Z4105⟩,⟨Z1130,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3644,Z1130⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2671 u50 50),Z3854,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z545,Z1752,(R (R Z3118 u123 123) u128 128),Z4032⟩,⟨Z934,Z2074,Z3496,Z4132⟩,⟨Z1188,Z2344,Z3719,Z1188⟩,⟨Z1415,Z2753,Z3886,Z1415⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
