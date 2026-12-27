import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s1967033 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131953610063926) (lf 90119) (lf 90119)) (lf 1400875) (lf 1504246261309063238) (lf 3293453)) (node (node (lf 17043571204107) (lf 16643981413) (lf 17043571204107) (lf 17043571204107)) (lf 1080969475564830864) (lf 1810525) (lf 3260741)) (node (lf 48932092846101) (lf 136902151184553) (lf 1630362445917470762) (lf 3424633)) (node (lf 53328528777233) (lf 827465) (lf 139104664576181) (lf 1335326))) (node (node (node (lf 2617368583) (lf 12885450816) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 114912656949392) (lf 3440927)) (node (lf 82209907356971112272592904) (lf 1482805) (lf 138553297895580) (lf 3293523)) (node (lf 32437673615371) (lf 102816283967642) (lf 110016824868412175078228012) (lf 100065222246416)) (node (lf 1859747) (lf 1630343) (lf 8121131097) (lf 11677319203))) (node (node (node (lf 13745036271623) (lf 16241279043) (lf 13745036271623) (lf 13745036271623)) (lf 792729753094504590) (lf 14832804051) (lf 3326251)) (node (lf 3422740499) (lf 16443220149) (lf 860261) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 139101174472891) (lf 132507057856689) (lf 1335320)) (node (lf 1368103) (lf 15638077641) (lf 1711436585663037532) (lf 15704809578))) (node (node (node (lf 10403029131) (lf 16107044954) (lf 10403029131) (lf 10403029131)) (lf 62126769446953) (lf 1630359) (lf 3391803)) (node (lf 10182981059645553156114) (lf 100617260679318) (lf 66528037642281) (lf 3285391)) (node (lf 1288047087694594070) (lf 1441187618913386528) (lf 134706483585203) (lf 10940022812)) (node (lf 2751782921) (lf 7315529805) (lf 3195139) (lf 11677769774)))) (node (node (node (node (lf 9518817198302440800262) (lf 105565599039546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884478223274941366282) (lf 1712209) (lf 3424531)) (node (node (lf 43433863553039) (lf 131957099724906) (lf 43433863553039) (lf 43433863553039)) (lf 102816619602099) (lf 53332555816989) (lf 3211591)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 130307900334251) (lf 3375485)) (node (lf 53330676293649) (lf 1679561) (lf 136905641074869) (lf 12885426206))) (node (node (node (lf 4765048839) (lf 12885729344) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 63228026200147) (lf 3178789)) (node (lf 97317584773261) (lf 4094107701) (lf 53332287299617) (lf 3473755)) (node (lf 50031738707979) (lf 35738222026781) (lf 139104127639757) (lf 9664315408)) (node (lf 434217) (lf 7047028807) (lf 8120901689) (lf 12482723875))) (node (node (node (lf 110512261111943) (lf 786510) (lf 110512261111943) (lf 110512261111943)) (lf 96218677297294) (lf 16443482325) (lf 3506479)) (node (lf 5570453523) (lf 3825655847) (lf 1908965) (lf 3178857)) (node (lf 103914654638221) (lf 106115557138589) (lf 1085497268139327664) (lf 12885426200)) (node (lf 11745435815) (lf 50033081294923) (lf 139104664527069) (lf 16241680498))) (node (node (node (lf 11476787339) (lf 1876064) (lf 11476787339) (lf 11476787339)) (lf 106114751783081) (lf 53332287234073) (lf 3326269)) (node (lf 17044108140551) (lf 66524279136281) (lf 16712081641) (lf 3482023)) (node (lf 1318945) (lf 106115490054320) (lf 134156727763122) (lf 105563585773596)) (node (lf 7046897705) (lf 14027432139) (lf 3326211) (lf 133052584837166)))) (node (node (node (node (lf 1204363) (lf 12483035194) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 53331750412305) (lf 3522841)) (node (node (lf 43433863667727) (lf 133057014022256) (lf 43433863667727) (lf 43433863667727)) (lf 133602810945683) (lf 68725987057741) (lf 3359055)) (node (lf 17044376608779) (lf 1414163272302936090) (lf 1062978719843958954) (lf 3506557)) (node (lf 12886220944) (lf 1876173) (lf 9298262528114529304756) (lf 786462))) (node (node (node (lf 13355786375) (lf 133053792796736) (lf 13355786375) (lf 13355786375)) (lf 26941189349391) (lf 16309182611) (lf 3309861)) (node (lf 7674566190327676371080) (lf 7852236853) (lf 1585320401054597152) (lf 3318163)) (node (lf 102814874558603) (lf 68723570860061) (lf 1135037413930598604) (lf 128652524994576)) (node (lf 827445) (lf 7047159881) (lf 136905641107641) (lf 548899))) (node (node (node (lf 2885787659) (lf 16107044942) (lf 2885787659) (lf 2885787659)) (lf 35737416622121) (lf 1777875) (lf 3162419)) (node (lf 12013723795) (lf 11437233557518980268054) (lf 15638225063) (lf 3359083)) (node (lf 6936696433977169445004) (lf 864795044787683484) (lf 7852679267) (lf 827416)) (node (lf 100617059360903) (lf 99739700883462732043010058) (lf 139104597410012) (lf 16912769148))) (node (node (node (lf 13624500363) (lf 16643981408) (lf 13624500363) (lf 13624500363)) (lf 132504104607919) (lf 136354006204616) (lf 3440961)) (node (lf 12282159251) (lf 66524816023577) (lf 16712016041) (lf 3277173)) (node (lf 53328528793629) (lf 581699) (lf 68727597867093) (lf 10469769244)) (node (lf 15637749927) (lf 14832771277) (lf 3514795) (lf 105565330604086)))) (node (node (node (node (lf 1105927) (lf 131953878499386) (lf 1105927) (lf 1105927)) (lf 1053944578863022218) (lf 62128917192721) (lf 3490077)) (node (node (lf 95667176464522) (lf 138554706460786) (lf 95667176464522) (lf 95667176464522)) (lf 133603213598867) (lf 139103053717661) (lf 3539279)) (node (lf 50029725442059) (lf 103366643826858) (lf 68726792478797) (lf 85771570872336)) (node (lf 811043) (lf 43435608825863) (lf 942135) (lf 16107044894))) (node (node (node (lf 11208417415) (lf 737347) (lf 11208417415) (lf 11208417415)) (lf 1360113478899384334) (lf 7852466261) (lf 3326247)) (node (lf 7674638256168252833928) (lf 16443154611) (lf 13060808269526108487714) (lf 3473761)) (node (lf 102264984453258) (lf 68723839311901) (lf 1657386792527921200) (lf 138548129792016)) (node (lf 1482921) (lf 14564270279) (lf 136905573990584) (lf 1335386))) (node (node (node (lf 2885902347) (lf 786522) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 14564253847) (lf 3424567)) (node (lf 14161436819) (lf 100617327796375) (lf 15570878630) (lf 3539307)) (node (lf 8117414155484147122316) (lf 1581121) (lf 7718199347) (lf 16241279000)) (node (lf 6715398561535624495238) (lf 1679437) (lf 1139544861982818492) (lf 11677491246))) (node (node (node (lf 112710479126669) (lf 16107044965) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 1558296054712647754) (lf 3547567)) (node (lf 48929945346069) (lf 106115288719529) (lf 9150666052578913616040) (lf 3252619)) (node (lf 35736342749201) (lf 598083) (lf 139104933028083) (lf 133051376877596)) (node (lf 12416524425) (lf 14832738445) (lf 3178761) (lf 12214599734))))) (node (node (node (node (node (lf 155655) (lf 133053121708086) (lf 155655) (lf 155655)) (lf 58827831894059) (lf 1504246261309063182) (lf 3326221)) (node (node (lf 43431850270727) (lf 16644874360) (lf 43431850270727) (lf 43431850270727)) (lf 1466419) (lf 53332555817045) (lf 3293509)) (node (lf 48932092846089) (lf 864792845495992488) (lf 1630362445917274154) (lf 3449251)) (node (lf 53330676293661) (lf 827469) (lf 134706483601589) (lf 11677319198))) (node (node (node (lf 4764852231) (lf 12885540928) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 131955422757008) (lf 3473695)) (node (lf 82209907429036952849072140) (lf 3825639475) (lf 138553297830044) (lf 3342675)) (node (lf 50029859659787) (lf 1548349) (lf 110016824881924623227781164) (lf 102264245534736)) (node (lf 368675) (lf 1646665) (lf 8121131065) (lf 11678277678))) (node (node (node (lf 22541666164743) (lf 16643981379) (lf 22541666164743) (lf 22541666164743)) (lf 96768768688294) (lf 16443416787) (lf 3359023)) (node (lf 5570224147) (lf 16443154581) (lf 893029) (lf 3195235)) (node (lf 121506840682651) (lf 103916399665309) (lf 132507057660081) (lf 11677319192)) (node (lf 10846928735012546469922) (lf 15638143177) (lf 1711436585663037500) (lf 16107044899))) (node (node (node (lf 11476770955) (lf 16241279066) (lf 11476770955) (lf 11476770955)) (lf 62126769446929) (lf 118761350283414) (lf 3506491)) (node (lf 116560313360530) (lf 1515577) (lf 62129453998121) (lf 3375473)) (node (lf 1288047087694594062) (lf 1441187618644951072) (lf 133605898215603) (lf 95667980976156)) (node (lf 7046766631) (lf 5436448781) (lf 3227907) (lf 15369355310)))) (node (node (node (node (lf 1138823) (lf 12482797626) (lf 1138823) (lf 1138823)) (lf 90068884532266470469812234) (lf 53331750412365) (lf 3326229)) (node (node (lf 25840603750411) (lf 133056611369066) (lf 25840603750411) (lf 25840603750411)) (lf 100617462112403) (lf 68725718605853) (lf 3342663)) (node (lf 84628054252200188107194376) (lf 33539064422427) (lf 129758144512202) (lf 3391869)) (node (lf 106113677893777) (lf 1745097) (lf 139104664330421) (lf 548894))) (node (node (node (lf 79187223900077411688054791) (lf 15369502784) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315234829) (lf 63228026183699) (lf 3195173)) (node (lf 114909770817677) (lf 3825639445) (lf 1585320401323098192) (lf 3490139)) (node (lf 85231410240267290920763402) (lf 68723839311931) (lf 139104396091597) (lf 9664413712)) (node (lf 827433) (lf 4899528713) (lf 66528306077785) (lf 12483584058))) (node (node (node (lf 109962438189190) (lf 827470) (lf 109962438189190) (lf 109962438189190)) (lf 1450033) (lf 14832803989) (lf 3522863)) (node (lf 82814444134824463330082835) (lf 3825655831) (lf 1941733) (lf 3211625)) (node (lf 121508719763613) (lf 139101174472885) (lf 132506990543024) (lf 639000)) (node (lf 100616656707719) (lf 58829979639883) (lf 139104664527037) (lf 16643981347))) (node (node (node (lf 13624270987) (lf 15704342624) (lf 13624270987) (lf 13624270987)) (lf 97318524493969) (lf 66526963769369) (lf 3350935)) (node (lf 30238650343447) (lf 35737953542169) (lf 16175145161) (lf 3506545)) (node (lf 18144022470681) (lf 106115490054304) (lf 133605831098546) (lf 10469531676)) (node (lf 11879653543) (lf 14832738507) (lf 3350935) (lf 136351119769646)))) (node (node (node (node (lf 1335435) (lf 12483076154) (lf 1335435) (lf 1335435)) (lf 129205167022219) (lf 62127843434513) (lf 3244315)) (node (node (lf 96216999387275) (lf 136355548954736) (lf 96216999387275) (lf 96216999387275)) (lf 102816619585683) (lf 53332555702301) (lf 3408207)) (node (lf 32437673631771) (lf 1414162721943142426) (lf 129207784521898) (lf 3539325)) (node (lf 319523) (lf 1876181) (lf 9298276040562678857908) (lf 827422))) (node (node (node (lf 10134610055) (lf 136352327729216) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 1744981) (lf 3326245)) (node (lf 7674638247921714299016) (lf 12416622771) (lf 12986944727638820388896) (lf 3375457)) (node (lf 85772310036618) (lf 35738221977629) (lf 1135039063399366860) (lf 131951059927056)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 136904835801273) (lf 639011))) (node (node (node (lf 5033271307) (lf 16241279054) (lf 5033271307) (lf 5033271307)) (lf 62125695688745) (lf 14564352199) (lf 3309875)) (node (lf 14161207443) (lf 101717107957927) (lf 15235342503) (lf 3391851)) (node (lf 8117288054694580748428) (lf 1135012671898730652) (lf 7852679251) (lf 1875992)) (node (lf 12282355879) (lf 129206375243915) (lf 139104597409980) (lf 100067235512366))) (node (node (node (lf 9887797121270329483274) (lf 16912449632) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849681) (lf 51133398278219) (lf 3473729)) (node (lf 12282159239) (lf 94300641405253634983526424) (lf 15638012073) (lf 3309941)) (node (lf 18144022437905) (lf 614467) (lf 68727597867061) (lf 15369207836)) (node (lf 12416589993) (lf 15906513101) (lf 3547567) (lf 12214362166)))) (node (node (node (node (lf 2617319431) (lf 133053390143546) (lf 2617319431) (lf 2617319431)) (lf 3288703019) (lf 101553901283135817486237712) (lf 3522845)) (node (node (lf 95667176464518) (lf 138555109113976) (lf 95667176464518) (lf 95667176464518)) (lf 6863008549520194945170) (lf 139103053652125) (lf 3211601)) (node (lf 50031738724379) (lf 103366643826842) (lf 68726792478765) (lf 9663922192)) (node (lf 1368227) (lf 1468213065706651654) (lf 205616728391734) (lf 16241279006))) (node (node (node (lf 13355901063) (lf 786499) (lf 13355901063) (lf 13355901063)) (lf 1360112928808026126) (lf 5973385237) (lf 3162411)) (node (lf 1543675923) (lf 12685090997) (lf 16309379299) (lf 3490145)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 1657386792527724592) (lf 10469212184)) (node (lf 1876137) (lf 15638012103) (lf 136904768684216) (lf 1335392))) (node (node (node (lf 5033385995) (lf 827482) (lf 5033385995) (lf 5033385995)) (lf 35737416605713) (lf 1728711) (lf 3522871)) (node (lf 7748434236364146507923) (lf 101167352135846) (lf 15168225446) (lf 3244397)) (node (lf 8117414157133615890572) (lf 35738222010417) (lf 13651113095330339110962) (lf 16643981336)) (node (lf 1384489) (lf 6241755211) (lf 1139544861982818492) (lf 11677581358))) (node (node (node (lf 112159850864778) (lf 16108003440) (lf 112159850864778) (lf 112159850864778)) (lf 132504104607889) (lf 1558296054712647706) (lf 3178821)) (node (lf 31337759301641) (lf 136902151184567) (lf 1925227) (lf 3277175)) (node (lf 53328528793617) (lf 630851) (lf 136905641320661) (lf 136349911810076)) (node (lf 15637881001) (lf 15906480269) (lf 3326217) (lf 12214640694))))) (node (node (node (node (node (lf 286727) (lf 136351656640566) (lf 286727) (lf 286727)) (lf 58827831861259) (lf 1504246261309030414) (lf 3457297)) (node (node (lf 25840603766799) (lf 16912449637) (lf 25840603766799) (lf 25840603766799)) (lf 92487031301390908245950482) (lf 53332555817037) (lf 3342661)) (node (lf 84626873552489231146975240) (lf 1116994424628740264) (lf 1630361895557480490) (lf 3187075)) (node (lf 53328528744465) (lf 827477) (lf 139104933028053) (lf 12214255646))) (node (node (node (lf 2617434119) (lf 12885639232) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 131955422724240) (lf 3490079)) (node (lf 82209907429036952849072136) (lf 4094074931) (lf 53332555800657) (lf 3359067)) (node (lf 50031738740763) (lf 35738222026805) (lf 139104396091627) (lf 105562780467216)) (node (lf 434211) (lf 5436416071) (lf 8121032793) (lf 12214255651))) (node (node (node (lf 40133852209159) (lf 16912449603) (lf 40133852209159) (lf 40133852209159)) (lf 96768768688270) (lf 14832836821) (lf 3408175)) (node (lf 3422773267) (lf 9002857885867424759956) (lf 958565) (lf 3309923)) (node (lf 121508719730843) (lf 139100906021045) (lf 132506990739664) (lf 12214255640)) (node (lf 10846928731713944436742) (lf 8560262142083443769480) (lf 1711436585662906428) (lf 16107462768))) (node (node (node (lf 13624254603) (lf 16643981402) (lf 13624254603) (lf 13624254603)) (lf 91882494582086001678942224) (lf 1777753) (lf 3522875)) (node (lf 1237015) (lf 35737953558553) (lf 13282160193960214593576) (lf 3408241)) (node (lf 1288047087694561294) (lf 106115557171377) (lf 134156727894226) (lf 100066027552796)) (node (lf 3825606697) (lf 7315628109) (lf 3260675) (lf 128654538260526)))) (node (node (node (node (lf 1204359) (lf 12482887738) (lf 1204359) (lf 1204359)) (lf 102816082649227) (lf 53331750412361) (lf 3277079)) (node (node (lf 43432789794827) (lf 136355146301546) (lf 43432789794827) (lf 43432789794827)) (lf 133602945179827) (lf 68725987057749) (lf 3424585)) (node (lf 1269787) (lf 1414163272303001642) (lf 129758144512170) (lf 3416479)) (node (lf 10805805200) (lf 1876169) (lf 9298276040563618513076) (lf 639006))) (node (node (node (lf 10134560903) (lf 128655746220096) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 12470512450370236071954) (lf 3227941)) (node (lf 114910844690577) (lf 7852204085) (lf 1585320401323098144) (lf 3539291)) (node (lf 85232590957988797898440714) (lf 68723570860085) (lf 1135039063399416036) (lf 9664462864)) (node (lf 434221) (lf 5973352521) (lf 13872496542763149099064) (lf 12885426211))) (node (node (node (lf 1138699) (lf 1876046) (lf 1138699) (lf 1138699)) (lf 35737416622125) (lf 16443416725) (lf 3178801)) (node (lf 10403094675) (lf 3691405335) (lf 2007269) (lf 3309929)) (node (lf 121508719730837) (lf 139101174472861) (lf 132506722107568) (lf 737304)) (node (lf 12282306727) (lf 50033081278475) (lf 139104664395965) (lf 16644333688))) (node (node (node (lf 11476885643) (lf 16107044960) (lf 11476885643) (lf 11476885643)) (lf 132503030849705) (lf 16711885013) (lf 3375425)) (node (lf 30238247673863) (lf 66524816023605) (lf 16175145129) (lf 3539313)) (node (lf 18144022470673) (lf 106115489988768) (lf 2007157) (lf 10469621788)) (node (lf 12416524455) (lf 15906480331) (lf 3449251) (lf 138550143057966)))) (node (node (node (node (lf 1335443) (lf 15369453626) (lf 1335443) (lf 1335443)) (lf 837765199679471754) (lf 62128917192781) (lf 3277083)) (node (node (lf 96216999387271) (lf 138554572243056) (lf 96216999387271) (lf 96216999387271)) (lf 133603213631667) (lf 68725987057693) (lf 3457359)) (node (lf 50029859676187) (lf 103916399648939) (lf 1941613) (lf 3383707)) (node (lf 352291) (lf 125358554317000) (lf 991347) (lf 1875998))) (node (node (node (lf 11208351879) (lf 138551351017536) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417126) (lf 5973385299) (lf 3162407)) (node (lf 7674638256168252850316) (lf 12685058227) (lf 1859683) (lf 3408225)) (node (lf 102265051635858) (lf 68723839311925) (lf 1974385) (lf 133050571571216)) (node (lf 1384611) (lf 99135754527527676485877768) (lf 136905574121688) (lf 1335374))) (node (node (node (lf 1812062219) (lf 16643981390) (lf 1812062219) (lf 1812062219)) (lf 35737416622097) (lf 1777863) (lf 3326259)) (node (lf 12013756563) (lf 101717107957911) (lf 15571108038) (lf 3457387)) (node (lf 8117414157133615939732) (lf 1135011022429913244) (lf 64329148424243) (lf 15704342552)) (node (lf 11745419399) (lf 13691871370) (lf 139104597278908) (lf 102266258800686))) (node (node (node (lf 9887797121271134789642) (lf 15704342629) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 106114751733905) (lf 51133398212635) (lf 3506497)) (node (lf 100065692762246) (lf 106115288719541) (lf 136905372803241) (lf 3342709)) (node (lf 35736342749209) (lf 680003) (lf 112434528969722038816768052) (lf 128653330300956)) (node (lf 11879653513) (lf 14027432077) (lf 3383707) (lf 12214452278)))) (node (node (node (node (lf 4764803079) (lf 136351925076026) (lf 4764803079) (lf 4764803079)) (lf 4094009387) (lf 132505178579089) (lf 3359007)) (node (lf 1187857) (lf 8929043885775664726162) (lf 138553297895628) (lf 3162451)) (node (lf 32437673615379) (lf 103366643761306) (lf 68727060930605) (lf 10939924496)) (node (lf 1400995) (lf 1646791) (lf 2039929) (lf 16643981342))) (node (node (node (lf 13356032135) (lf 15704342595) (lf 13356032135) (lf 13356032135)) (lf 97318524510375) (lf 7852433429) (lf 3244331)) (node (lf 1812111379) (lf 12416622741) (lf 1089999767986790562) (lf 3514795)) (node (lf 33537051025429) (lf 106115557187765) (lf 1657386792259289136) (lf 245784)) (node (lf 1876149) (lf 13490512009) (lf 2072701) (lf 1335397))) (node (node (node (lf 5033517067) (lf 1876058) (lf 5033517067) (lf 5033517067)) (lf 62126769446957) (lf 1728663) (lf 3211577)) (node (lf 1220629) (lf 101167352135830) (lf 1908841) (lf 3309933)) (node (lf 18144022454287) (lf 35738221944865) (lf 134706483716307) (lf 16912449560)) (node (lf 3288670247) (lf 7315497035) (lf 3162371) (lf 11677679662))) (node (node (node (lf 112160656171146) (lf 16241279077) (lf 112160656171146) (lf 112160656171146)) (lf 1080969475564880040) (lf 1558296054712582170) (lf 3195205)) (node (lf 48929945346057) (lf 136901614297257) (lf 59930564976683) (lf 3309943)) (node (lf 53330676293663) (lf 696387) (lf 136905641320629) (lf 138548935098396)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 3195149) (lf 15369420854))))) (node (node (node (node (node (lf 548871) (lf 138550679928886) (lf 548871) (lf 548871)) (lf 90067113590792198824411146) (lf 1504245711217672206) (lf 3522833)) (node (node (lf 43432789811215) (lf 16913309820) (lf 43432789811215) (lf 43432789811215)) (lf 92487031319405306755432466) (lf 68725987057755) (lf 3162439)) (node (lf 84628054252200188107210772) (lf 1116998273120764072) (lf 130307900334283) (lf 3219847)) (node (lf 53330676293657) (lf 11953940565911115726914) (lf 139104933028021) (lf 12482723870))) (node (node (node (lf 4764917767) (lf 12885688384) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 1728595) (lf 3522847)) (node (lf 114909770817679) (lf 7852171315) (lf 53332555735073) (lf 3391835)) (node (lf 50031738707987) (lf 35738222026797) (lf 132507057873101) (lf 9664225296)) (node (lf 368681) (lf 5973286983) (lf 8121032761) (lf 12215148598))) (node (node (node (lf 9740205152083120300038) (lf 737358) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 96768768655502) (lf 16443449557) (lf 3457327)) (node (lf 5570256915) (lf 1499191) (lf 1876195) (lf 3342691)) (node (lf 103914654638229) (lf 139100906021021) (lf 132506990739632) (lf 12482723864)) (node (lf 100617059377319) (lf 1663051) (lf 1711436585126035516) (lf 16241279011))) (node (node (node (lf 10403045515) (lf 16912449626) (lf 10403045515) (lf 10403045515)) (lf 91882494649641645356941328) (lf 53332287332377) (lf 3277117)) (node (lf 17044108140563) (lf 66524816023607) (lf 13282196222757233557544) (lf 3457393)) (node (lf 1288046537603203086) (lf 106115288670369) (lf 134156727894194) (lf 102265050841116)) (node (lf 7046832169) (lf 7315496973) (lf 3293443) (lf 131953073193006)))) (node (node (node (node (lf 1335431) (lf 12482986042) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 62128917192783) (lf 3424537)) (node (node (lf 43432789794823) (lf 138554169589866) (lf 43432789794823) (lf 43432789794823)) (lf 133603213615283) (lf 53332555767837) (lf 3162443)) (node (lf 17044376608787) (lf 1414163272303001626) (lf 129758144315562) (lf 3473789)) (node (lf 12886220956) (lf 1745101) (lf 9150688575524852891828) (lf 737310))) (node (node (node (lf 11208302727) (lf 131954281152576) (lf 11208302727) (lf 11208302727)) (lf 26941189349415) (lf 16309199059) (lf 3260709)) (node (lf 6493974569610265067656) (lf 4094074901) (lf 1585320401323032608) (lf 3244381)) (node (lf 102814874558611) (lf 68723570860077) (lf 1080994218402152652) (lf 15369109520)) (node (lf 827437) (lf 7047094345) (lf 136905641238745) (lf 12886237248))) (node (node (node (lf 1006739467) (lf 15704342606) (lf 1006739467) (lf 1006739467)) (lf 62125695688749) (lf 9003002018649834406036) (lf 3326257)) (node (lf 10403111059) (lf 3691307031) (lf 15638225095) (lf 3342697)) (node (lf 121508719730829) (lf 139100905971869) (lf 1990771) (lf 786456)) (node (lf 11342766215) (lf 58829979607051) (lf 139104127525053) (lf 16912449571))) (node (node (node (lf 13624369291) (lf 16241279072) (lf 13624369291) (lf 13624369291)) (lf 106114751783057) (lf 16711885001) (lf 3408193)) (node (lf 10256632912558071889926) (lf 35737953443865) (lf 16712016073) (lf 3391859)) (node (lf 35736342749213) (lf 106115221553312) (lf 68727597867123) (lf 10469720092)) (node (lf 11342766217) (lf 13758980237) (lf 3482023) (lf 102266795671606)))) (node (node (node (node (lf 89070240874630) (lf 128655343566906) (lf 89070240874630) (lf 89070240874630)) (lf 1053937981793255562) (lf 62128917192777) (lf 3391773)) (node (node (lf 79174434898054) (lf 136355683172466) (lf 79174434898054) (lf 79174434898054)) (lf 133602945163411) (lf 105181121517887267174711324) (lf 3490127)) (node (lf 50029725442067) (lf 102816351084699) (lf 68727060930667) (lf 9663873040)) (node (lf 417827) (lf 1630279) (lf 991287) (lf 15704342558))) (node (node (node (lf 13355835527) (lf 639043) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417102) (lf 7852433491) (lf 3211559)) (node (lf 7674638256168252850312) (lf 12148170901) (lf 13060772240729089523746) (lf 3440993)) (node (lf 102265051635850) (lf 68723839311917) (lf 1657386792527921232) (lf 136349106503696)) (node (lf 1482915) (lf 14027399367) (lf 136905574121656) (lf 737315))) (node (node (node (lf 5033287691) (lf 16912449614) (lf 5033287691) (lf 5033287691)) (lf 62126769446959) (lf 1777815) (lf 3359031)) (node (lf 14161240211) (lf 101717107859607) (lf 15571108006) (lf 3506539)) (node (lf 8117414157133615939724) (lf 1135012671898681500) (lf 7718330451) (lf 16107044888)) (node (lf 12282290311) (lf 15705137290) (lf 139104060407996) (lf 105564793733166))) (node (node (node (lf 86321394720907) (lf 15705350250) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607913) (lf 50033349713947) (lf 3522881)) (node (lf 31337759301653) (lf 136901614297269) (lf 136904835670185) (lf 3162487)) (node (lf 53328528793625) (lf 811075) (lf 112434676557187076642734132) (lf 131951865233436)) (node (lf 15637815465) (lf 15906611405) (lf 3457287) (lf 12214550582)))) (node (node (node (node (lf 1543626759) (lf 138550948364346) (lf 1543626759) (lf 1543626759)) (lf 3020251149) (lf 132505178546321) (lf 3408159)) (node (lf 26940249612303) (lf 8929061900174174208146) (lf 121510263619740) (lf 3277139)) (node (lf 50029859659795) (lf 846779546229620890) (lf 110016382146554406048989228) (lf 95667175669776)) (node (lf 1466531) (lf 13490512007) (lf 8121131113) (lf 16912449566))) (node (node (node (lf 7305658333200028598407) (lf 16107044931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524477583) (lf 14564368595) (lf 3309867)) (node (lf 1812127763) (lf 16443187381) (lf 827491) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 13577312604388730732592) (lf 286744)) (node (lf 125356406538402) (lf 14564335817) (lf 68726792364093) (lf 15704342563))) (node (node (node (lf 9597722763) (lf 15704342618) (lf 9597722763) (lf 9597722763)) (lf 62125695672337) (lf 14161600663) (lf 3359035)) (node (lf 29138736029715) (lf 101167352037526) (lf 66528037642313) (lf 3342701)) (node (lf 17044242358287) (lf 1441187618913452064) (lf 134706483716275) (lf 10469228572)) (node (lf 3825541159) (lf 5167996941) (lf 3187075) (lf 11677728814))) (node (node (node (lf 1171471) (lf 16242221170) (lf 1171471) (lf 1171471)) (lf 1080961229026295952) (lf 1558295504352788506) (lf 3227973)) (node (lf 48932092846103) (lf 136902151184565) (lf 1630362445917470794) (lf 3342711)) (node (lf 53328528777241) (lf 696393) (lf 139104664576213) (lf 286750)) (node (lf 8560118009301034123400) (lf 43435743043599) (lf 3244301) (lf 128655075131446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x227639682590fbd 0x1f5a44fc4c30a41 0x1c92450c25904c6 0x2286450871f04ae) (w 0xe52451c40f0801 0x1c5430e48a5877e 0x584454c66d114f 0x22b638a866c9157)) (q (w 0x224c436846b0ead 0x22c60928160915f 0xd8c33bc5f30ced 0xd8c2f886749167) (w 0x43418d48b58c4a 0x1c063818700916f 0x190a45cc4bb09a9 0x5f425848bb8e2a))) (q (q (w 0x22fe45386b2917b 0x1c5432f48c182ca 0x230e0c484b08cbf 0xb72462c8ad0c85) (w 0x7c427c48c785c6 0x232e23587549193 0x1d52466c7150dc5 0x17cc31348cf85e2)) (q (w 0x19fc37c86da8c4f 0x922290c3870a42 0x80418e48d1841e 0x235645d86e291a7) (w 0x1dda46bc25706c5 0x188a46cc8610912 0x1dba46dc6470dd2 0xb7246ec35f0652)))) (q (q (q (w 0x4940b148df81ca 0x2002471c17d11c3 0x80c11b48e5839a 0x23a63c1878711cf) (w 0x23ae0be81790e59 0x23b60cf8299002d 0xa1431487050ca1 0xafc2c946518366)) (q (w 0x23c6017804a91df 0x592479c8db02c5 0xa6a47ac17701d6 0x197c33648f78566) (w 0xcac1af830d11f3 0x14942a248fb82fa 0x17bc323823891fb 0x594480c62311ff))) (q (q (w 0x24160e984d69207 0x20bc3eb87f109d2 0x15e42b449079066 0xd8445481649213) (w 0x20d419f881e9217 0xd341a38808921b 0x2304257490d921a 0x1c2c38686b4921f)) (q (w 0x1aea489c4af1223 0x245e33a89158d7a 0x1ba434a4919895e 0x246e13b836e8d2b) (w 0x192434bc6bd0d2d 0x17b62f68658923b 0x19ba32cc8bf095d 0x1a9248fc70b0e1a))))) (q (q (q (q (w 0x248e35989218e2a 0x1982492c5f10cc5 0x24a630f89278e1a 0x5a492c9250d55) (w 0x248438447b98f72 0x1ebe3d780169257 0x5a3ddc7bb002d 0xd541b547ab8f56)) (q (w 0xe1c2f58684925b 0x74c121492f8c66 0x24ce48b83609263 0x19ca323c5ef0c8d) (w 0x190c11c48ff91fe 0x4409a46438bea 0x1c5432b4135826e 0xa0c18741378cda))) (q (q (w 0x132c26685d08caf 0x1876466861c926b 0x24de29e85f30dd9 0x24e642a85970fe9) (w 0x192a3d3c7a7002d 0x74c170493b8be6 0x24fe386870a927b 0x18aa312c5f10c49)) (q (w 0x25060d9865d0e0e 0x174a4a1c67b070d 0x6fa4a2c4cb099a 0x1e723e8c8870fa2) (w 0x18ca4a3c7850b2e 0x1a142f5c1b30bd6 0x16e2155c3870556 0x9a40df46338af2)))) (q (q (q (w 0x252e26685669293 0x1b418c494d898e 0x83c121494f8636 0x254e107850e92a3) (w 0x255641985951061 0x255e3f885971065 0x1fe44acc59710e1 0x17c435d84af12b7)) (q (w 0x257613883688be3 0x14324afc5790acd 0x23fc1b049618976 0x25960e9824692c7) (w 0x1c54348496784e2 0x10144b5c6b312d3 0x25be38686a692db 0x22524b8c4bb0ad5))) (q (q (w 0x15e42da497389d2 0x25de34a862292eb 0x14ac2a54979880a 0x72427684d892f7) (w 0x66c0cf82da92fb 0x252415a82da92ff 0x13624a4c97f03a6 0x74c124497f83a6)) (q (w 0xcac194877c9303 0x1de4194881a9307 0x261e45a8164930b 0x2506440894105e5) (w 0x5a4c4c7a3002d 0x45442c47b58f6a 0x13342b2498b8ee2 0xa2418c498d898e)))))) (q (q (q (q (q (w 0x13342db498f867a 0xf0c2a649918992 0x17bc3734993877e 0x21624cbc53d132b) (w 0x26663b888730916 0x266e26583f30a65 0xc424cec7150da1 0x23fc1b1499f8406)) (q (w 0x18c03480ae9343 0x1b4645686d09347 0xd7a4d2c2930635 0x267438449a7923e) (w 0x26ae26585309353 0x26b615982bb0635 0x17724d7c66d06bd 0x2431489b18e0a))) (q (q (w 0x1c3437749b38366 0x26d6125854a8ddf 0x26de11b88c506c1 0x17762ef85dd0011) (w 0x19122efc93f0dc9 0x198633086e58e1a 0x26e617282e70eb5 0x1faa47cc8f90621)) (q (w 0x1f5a4ddc81d0406 0x19924dec7d305ce 0x14542e345f38be6 0x26fe32f87088ccb) (w 0x2706036806f0a25 0x270e034806b0a25 0x19ca348c8cd0d21 0x80412445ef8bde)))) (q (q (q (w 0x17be2f786e6919b 0x1d3a4e2c5250ba1 0x1ba436a49c785ca 0x175c16085d09393) (w 0x27360f582449397 0x140a4e7c34b0ba9 0x1c3436949d18406 0x275617c836893a7)) (q (w 0x175a4ebc26b048d 0x276e19189d98a2a 0x8da4eec4eb0a89 0x1b9436948d591aa) (w 0x1b9622485d68da7 0x1a7633d87050d39 0xf4433d87050d1d 0xd042ea43d1870e))) (q (q (w 0x277e125853a8d1f 0x1cca4f0c54d105d 0x8b412b87e704aa 0x279628b85c693c7) (w 0x14ea174c2e91065 0x14544da49e78a2e 0x16ec15f8590936b 0x15b42da49e98b6a)) (q (w 0x13742dd49eb89ba 0x27be159830293db 0x192a4f8c2110491 0x1d0400b464b926e) (w 0xdbc15d836c8e83 0x17d438485c6926f 0x244d8867a8beb 0xb042c9467b870e))))) (q (q (q (q (w 0x6d400b49b18b9a 0xdac0f98304836b 0x13344f449f386da 0xa5417049f58b6a) (w 0x27e614a832093ef 0x1742497c92f0365 0x24cc25649fb888e 0x12841c784a293fb)) (q (w 0x128e20c84b08943 0x6fa375c6bd0dd5 0xb7417082bb03da 0x15924ffc2950636) (w 0x11bc2da4a018892 0x7ec2dc44f789ee 0x9bc1224a038b6a 0x281e45f84ac940b))) (q (q (w 0x1c3430f4a0982c2 0xf241e6867a9417 0x280c15d81be941b 0xce41af4a0f8b72) (w 0x14c61fb85309423 0x17d623c85f50d49 0x12aa509c2770a8d 0x2856207840312d6)) (q (w 0x12a50bc51709fd 0x1532018c031077a 0x282c353404b89d2 0x49423e88b1077b) (w 0xf2c08a847c8d4f 0x286629885449417 0x1b5450dc6e90d51 0xf2c28284790dab)))) (q (q (q (w 0xae41608318943b 0x22fe45f84b0943f 0x21c2088a2182c6 0x289608981609447) (w 0x922513c48708f9 0x248c25649cd939a 0x1bac35d4a2988f6 0x1bae13085388d77)) (q (w 0x1baa515c2950acd 0x160c0df44e189c2 0x159c14681be8dd7 0x1bae0f883950dd6) (w 0x4943738a1b08fd 0x27fc20787d50a6e 0x109c22e87830fbe 0x1b9e3ee87e30f46))) (q (q (w 0x15942b582b9037d 0x1bac27587e70dce 0x136c26e81f103b2 0x12ec3f187a309aa) (w 0x5a41af46e78a2a 0x54c19187d7137a 0x1d8c4ff831d067e 0x289c09281150faa)) (q (w 0x1c3438a866f0d4a 0x121c2e0870b0e12 0x113422487eb0fda 0xe542b6857b0afe) (w 0x11843c185650fbe 0x1f74373845b073a 0x19403785150fb6 0x144c28683c707a6))))))) (q (q (q (q (q (q (w 0x1b9e25d87e30f46 0x15ac10985830535 0x1e8c25d86e70aca 0x5dc3a146e78022) (w 0x12c44b584008dd7 0x1c56191831c8e17 0x14da45fc8bf02c1 0x13b426b49bd881e)) (q (w 0x14cc50dc1cd13ff 0x15942c1857f037e 0xe3c3f187a30976 0x28be23584ac945b) (w 0x1b9a518c40f0fcd 0x1ad425646e7945a 0x144c4768214945b 0x1e8c37384bb0ad6))) (q (q (w 0xa5c2cb87d29467 0x15ec3f587a3002e 0x28cc28385650ad6 0xd1c3b145078dce) (w 0x121c24487ed0dcf 0x28d637587829467 0xe1a51bc46b0e85 0x61c3a146858d0a)) (q (w 0x27fa51dc7d71473 0x15fc0df8533039e 0xe3c25d85650b06 0x141e3f187a30a0e) (w 0xd7c48fc91f0b8d 0x17024ffc32b030e 0x84c4764a3d9222 0xa6c0088214947f)))) (q (q (q (w 0x1afc33b8a109483 0x196e33c865a9487 0x16e2521ca430959 0xcc41874a458566) (w 0x14dc35d84aa948f 0x292e34885369493 0xda2526c40f1146 0x2d438f4a4f84ee)) (q (w 0x1fc04f81690496 0x294617e85ba813f 0x12b2529c40f0a75 0x103c5244a5588ca) (w 0x73451f8a4094af 0x13c426a84d7007a 0x144c15c81bf0b26 0x14a425d85650ad6))) (q (q (w 0x1e8c283839507da 0x248c25745078fc6 0x296617887429483 0x16ea52dc1f305bd) (w 0x297627884d703da 0x16e452fc57d037d 0x295a530c4bb14ba 0x116c26a87db09ba)) (q (w 0x12ec2838515090e 0x298e0e684d694af 0x283c2ea4a6589e2 0x15e41ca843f0882) (w 0x10bc1ca4a0f8a52 0x159c15981be94cf 0x119452e8a6114be 0x283c3f687df14ae))))) (q (q (q (q (w 0x141c3f187a30fba 0xe1a507c7e70976 0x167c2e0467f8cfe 0x14dc2ef85c094af) (w 0x135446484da94bf 0x298626e85369193 0x283c464845b0a0d 0x16d2507c7e30976)) (q (w 0x149c5334a6989d2 0x141e28387e3141e 0x1742507c1250fa9 0x1acc2574a678af2) (w 0x8041e3850e94d7 0x29be092831294db 0x1712538c1890e3d 0xa342b44a738ada))) (q (q (w 0x49423e4a758afa 0x1a0e341838694ef 0x15942b582b90b25 0x100c4b584ae94f3) (w 0x10440bd8a7b810e 0x2916522856894fb 0x49408a86e70fa9 0x1a7634e83868dcf)) (q (w 0x1aaa4b6c96d0961 0x22b435246ab8d7a 0x22b603883d48d4b 0x1f5a53fc50d0a16) (w 0x17443f64a5994b2 0x118a540c481090e 0xda2541c39701ca 0xc5410a4a8583f6)))) (q (q (q (w 0x25841c788ac950f 0x22b628384bb0a16 0x6fa4dfc9bf0b89 0x2a263f187a309e2) (w 0xa5c0ec4a8b8572 0xf422a801714ba 0x29e454584d509ae 0x1c454385650bae)) (q (w 0xfac3d189610ad6 0x142c3f188ad072a 0x15123d1c5070976 0x21c0b148ad89d2) (w 0x2a2e1728362950f 0x2a3616e803905b5 0x21c4bcc97902c5 0x2a4617d85b8951f))) (q (q (w 0xa7a478c1ef11e1 0x66c0ec429f833e 0x163e266858e83b3 0x12f22c8c4cd0b21) (w 0x67c14e44bd8342 0x8560ce8214853b 0x85a10cc19d0431 0x13342c64217833a)) (q (w 0xa6e0cf829a8b1b 0x164a477c4cd11dd 0x132c2974593899a 0x13e626484f88a5f) (w 0x14b2299c4cb0a65 0x67c47b452d8996 0x26c622489b091ef 0x1392104c1950411)))))) (q (q (q (q (q (w 0xdc41cd44e58982 0x82e0ca820a8737 0x15da273c4c109cd 0x13142ba4577898a) (w 0xa1e0cb82868aeb 0x148a142c1970509 0x130c28f45238986 0x10b61ba842c8a3f)) (q (w 0x712103c195040d 0x64c0e141c58326 0x12e60cc84b88387 0x194225bc199096d) (w 0xd944a44651832e 0x25063e589409293 0x22c2506c3731419 0x179c0044a9382e6))) (q (q (w 0x17a62f480088bcf 0x222f0c5e10011 0x179400445e38bc6 0xae2fb802a8013) (w 0x6ca065c6090195 0x18ac0d945e58c52 0x182631681b28bef 0x6ca314c62f0365)) (q (w 0x19f41c341b38c62 0xe1e34083868c57 0x166a1dac68d0769 0x1bf42cd462d8df6) (w 0x18c637f859a8c5f 0x185a2cdc6f70b35 0x1c0c30746178e1a 0x32e38180ca8c1f)))) (q (q (q (w 0x18121dac7030769 0x1ba401546058dd2 0x186635e86188057 0x1842303c6790c0d) (w 0x19e430d46118cf2 0x19e638286c08c37 0x18d233ec7050d0d 0x1c1431d46358e0a)) (q (w 0x166e382859a8c77 0x17f2340c7070d85 0x1c1c2f045fd8e0e 0x17de38385f68bc3) (w 0x178a315c7070c55 0x1be430445e38df2 0x19fe37c867e8c13 0x18a2004c6e10011))) (q (q (w 0x1b841c346298dc2 0x18063588600870f 0x179a343c6b10d41 0x1ac434145e78d62) (w 0x17ee33585fa8d07 0x182a301c66b0c05 0x19ac31c460b8cd6 0x190633586408c73)) (q (w 0x1952327c66b0c9d 0x19ac33446558cd6 0x17a633585e88cd3 0x5a0cdc19b002d) (w 0x68400b41b7836e 0x6760ce80168343 0x5a0cfc19f002d 0x1e0400b466b8f7a))))) (q (q (q (q (w 0x1a863e480168d1b 0x5a358c7c5002d 0x1f3400b46bd8ec2 0x1b0e3e080168d83) (w 0x6fa00bc71d002d 0x4c0df400f801e 0x5600a81be8027 0x12da0dfc3770971)) (q (w 0x12fc0df44b786ee 0x12de25f84b6837f 0x26c225cc4c70979 0x5ec51144bd899a) (w 0x1ba64b786928dc3 0x2a4a37bc11b148d 0x23da37cc6ed0c4e 0x3c0cf46fb85aa))) (q (q (w 0xfdc2a546fd8026 0x1c0e03682168dff 0x1c1618d806d0265 0x140a383c2170641) (w 0xef40b1430b8616 0x194e2f386528e1b 0x280238ec1c105bd 0x110c2b547618882)) (q (w 0x25dc0b144438ace 0x11fa3dec4070f03 0xcdc2f547c1877a 0x171c495847c8f8b) (w 0x1f26198848b0236 0xd823e6c57b14d1 0xd7a4d8c32b0bde 0x122c5054a0185e2)))) (q (q (q (w 0x291e25a84fe9447 0x247c1b04a93933a 0x6fc2f486c6923f 0x2a5e19185c6952b) (w 0x1a8a54cc069042d 0x3c4c44a9b8bd2 0x15a254ec013002a 0x2a861418a9f884e)) (q (w 0xc1a551c201143d 0x2a964fb82dd039a 0x21c3c0c7810805 0x21c2098780954f) (w 0x2aae2748a189553 0x247a463c283118d 0x15142a685150496 0x274c27f491f89d2))) (q (q (w 0x2abe1a085d6955b 0x2ac607880f31311 0xdb2559c3a11311 0x171255ac24b0646) (w 0x10ac5064ab7927e 0x2aee33b835e9573 0x1a4a55ec5950fd5 0xf2c2fa4aad955a)) (q (w 0x14542a545f58a2e 0x155423d4abf8b8e 0x277a560c5c50dee 0xd1c2ea49df8a2a) (w 0x174428a85369587 0x2b1e01a819a958b 0x1b7246fc28311bd 0x8a4564c51f0d06)))))))) (q (q (q (q (q (q (q (w 0x2b3628b85369597 0x15642a989bf0ded 0x4340b046f78916 0x2b3e29785d0937f) (w 0x16e2568c125150d 0x2b02569c2e30ada 0x14f2560c48b0236 0x11ea56ac3630bde)) (q (w 0x175a56bc1150916 0x3340714ad98582 0x14ba066c15b02ae 0xe542bf8a810a0e) (w 0x8c54d4adb8fc6 0x100c10280c7085a 0x10043ea847908fa 0x12d414a83cb0a0a))) (q (q (w 0x1e8c2b285690fca 0x26742cb87d3085e 0x12ac35989691242 0xe54219857f15b6) (w 0x1fac3d087d90fc6 0x8163f3840f0fd2 0x103c3858a83117d 0x17442eb855d0dce)) (q (w 0x267425a84ff0a2a 0x12c41cb86b31192 0x1f8c3c186eb0e16 0x12041e587e7081e) (w 0xdfc2164a838fba 0x17a434586a30736 0x11f40118055018e 0x248454dc8a308f2)))) (q (q (q (w 0x12ac50a86b312d2 0x1e843ec83cb1506 0x1f743f3840f0fd2 0x23241e98ab29507) (w 0x1e8c25d84310a16 0x1f8c54187e50a0e 0x1f6c3ee82050fd2 0x11f437387829507)) (q (w 0x107453883609567 0x29c62a385450496 0x157451982150a19 0x28ce2408a810bae) (w 0x230a523c515148d 0x107433a871f122a 0x2a72461c54514e2 0x10244614a718fc6))) (q (q (w 0x1f5c53884ed0a8a 0x175c2c08323069a 0x1d8c240852b1502 0xbc455d48c38912) (w 0x1f5c3a186d9030e 0xc8c1a684b509fe 0x2a042ea85650a2a 0x230c1ca857f085e)) (q (w 0x1f8c24084890ec6 0x2aee0c189fc953b 0x92c538834b0fae 0x15142a5876309da) (w 0x174c1f8849b0646 0x2aca56dc52b0ba2 0x2ace25586b31242 0x2b762a284ed14e1))))) (q (q (q (q (w 0x2b72559cab30812 0x160455985d707e2 0x2b6e1e5852b15b6 0x10b256ecab30ba5) (w 0x1034205869d8d3a 0x11e423e84ab018e 0x13fc36b86ab122a 0x12d41468add0a2a)) (q (w 0x15fc21785650ad2 0x2a7456d83950866 0x1f8c1e585970fa6 0x2b6e3f487d90fc2) (w 0x28cc2ae83d30a15 0x16045594a339502 0xf1c1f589c50bae 0xe5451984bb0a16))) (q (q (w 0x1f9428387a3085e 0x1fa43f587e315b6 0x2ace1e584789467 0x1f743ed8a331505) (w 0x8c1cd4a338fda 0x103c20188a31507 0x2b7648a84aa95b7 0x1c7c51dc27b1475)) (q (w 0x12b420484110a96 0x16545194adf8956 0x1a2a519c7eb0fbe 0x154570c0230bd2) (w 0x228c2018adb0856 0x2b8e207847908fa 0x2b9624c849b0729 0x1f5c1a68ae78bae)))) (q (q (q (w 0x1f8c0b8817d0ec6 0x1b9c573876295d3 0x11e2373c7e3022a 0x12ec213850b078e) (w 0x28dc5194aeb8f46 0x17a2519c7eb0fbe 0x8c576c68b018e 0x11e423e8aef80b2)) (q (w 0x140c50a8adb1146 0x29243f284df0796 0x1e843ec85150a0e 0x1b9c3c144df881e) (w 0x2bce1c7847095e3 0x1f7c2328595040a 0x2ab2102c7ed0fd6 0x1a243628adb037e))) (q (q (w 0x1c2a556c62b0d06 0x8143ed4adb8796 0x11c422289fa840b 0x73422a84d893f7) (w 0x1f4c15a8a7109da 0x10fc2ea85970ad2 0x14ac1ca857f088a 0x11f257ac7eb0fc6)) (q (w 0x1acc4908af195e2 0x2bd44fd4af78956 0x8143f68abd0fd2 0xd7a102c7dd1466) (w 0x24fc2e049fb830e 0x2bd622d88c89467 0x147a57cc34d06d9 0x13ac26a451f8db6)))))) (q (q (q (q (q (w 0x28dc3f546db873a 0x434213847a946f 0x2bf613d836c95f7 0x1f5c38f8763069a) (w 0x5a40c3818502fe 0x2c061c48a7e95ff 0x10b2581c4bb0db5 0xf042a34b05818e)) (q (w 0x2c0c28343c18a96 0x10b434386c4960f 0x11e427f80c7037e 0x1c24490899d144e) (w 0x75c26d46878b82 0xf4c21889890742 0x2c0c2858a7f0f46 0xd8c3eb43d38976))) (q (q (w 0x11e2584c24b04f6 0x1002582ca27160a 0x1c7a541c4031506 0x12a4208854b1612) (w 0x19dc34a8a830812 0x1a7c58286ad0d52 0x146431583870d12 0xf2c3ec87e10d0e)) (q (w 0x2c1612583628953 0x11f44518aef1505 0xf2c2818a1508f2 0xe7426e88b90fca) (w 0x145426f8a490746 0x137e20787a10fb2 0x2bbe25d8b0115d5 0x1f941e58a9b1429)))) (q (q (q (w 0x24844ce84df15de 0x103c25586b312d2 0x1fa43f587a10fb2 0x153226fca37157a) (w 0x14ac3f64a9b84f6 0x10cc21b83950b82 0x1d0a577c5150fc6 0x12ec53c4aff95fe)) (q (w 0xf4e58383d29603 0x15401180c71529 0x100c23e847909fe 0x25a4490899d0802) (w 0x2a561e584ab0d66 0x267427f84b514f1 0x2bbc1ca87090a56 0x31c213869d0866))) (q (q (w 0x1f843f1847d08f2 0x2bbe28a87e90fb2 0x81434185710b81 0x1c2427f81bf0d8a) (w 0x2bbc35489211392 0x1f943f587d90fc2 0x15c628a87e907a6 0x1b5c48a8a350959)) (q (w 0x15c436d84b509fe 0x145454a840d0816 0xf2c51b87a10fb2 0x165c3e983d30fca) (w 0x1fa426f87e70fd6 0xdfc5414571957a 0x178434f8689085a 0x15401180c70012))))) (q (q (q (q (w 0x1004201847d08f2 0x12ac35989691242 0x9ec52c85ac86ff 0x1fac2a2854b09ba) (w 0x10dc56f86b70e02 0x11f423c80c70d3a 0x1f941e587d90fc2 0x1b163f487d307a6)) (q (w 0xd8a51aca3b0a95 0x1b1251dc7d714b2 0x28d425686b31242 0x103420584110e3e) (w 0xf2c2b8837f0812 0x165c3e983d30fca 0x1f6451b84df0fce 0x2af43f487eb0f42))) (q (q (w 0x15c625d850a89bf 0x2a72362c42f0ac9 0xf2c27f84b50db6 0x1fb428a8b070fca) (w 0x73426c4a35890e 0x1b1254ac39d14b3 0x9ec51d46c58afe 0x2a74275854d0496)) (q (w 0x102420884a70e3e 0x1f941e584870fda 0x19dc2cb87d307a6 0x137c51b8a350db2) (w 0xf4e3f58abd0fd2 0x24541e98aff0961 0x1fb451b8a350dae 0x1fa43f584df090e)))) (q (q (q (w 0x13b454a43d3957a 0xd3c2bf8a71072a 0x230c1e985d71502 0x12243b184810fc6) (w 0x1fa426f84870fda 0x165c3e98a37157a 0x1b8c53043d38fd6 0x2a0c3f289691172)) (q (w 0x1a2420787e9155a 0x129e3ec87e10c56 0xa3451ac5810acd 0x22e42798a711477) (w 0x129c1e587e50976 0x14543f483a3073a 0x120c2428abd040a 0x1f4c26f84870fda))) (q (q (w 0xf4c3f387eb0b2e 0x12c44b58a82894f 0x22e43f28a390796 0xd3c3eb8a7109e6) (w 0x175c1ce83a3069a 0x1f841d1862b0d12 0x28e63f3840f0fb2 0xb7a102c4870409)) (q (w 0x28e41024a61839a 0x1d8c51b83d3094e 0x121c24184890fda 0x1fa426f8481090a) (w 0x7c2f44205957a 0x15e202840100ae 0x29c21e9c18b06d9 0x1abc24b44a7869e))))))) (q (q (q (q (q (q (w 0x8143ee44978cfe 0x137e36d8394840b 0x12b2357c5eb0d9d 0x28e62e28a379222) (w 0xd7c54ac9170959 0x141c1c48532953b 0xeec26b4aad8ae2 0x189c0b043bb89b6)) (q (w 0x2b7e1a0831c957b 0x12ec2b883eb14fd 0xc7415a829c95df 0xe245794aff8642) (w 0x2c1e32c816095e7 0xc72584c28f0acd 0x2c361098b0b8262 0x2b5a587c3230b89))) (q (q (w 0x1f7a588c61f12de 0x13ac47e4205840a 0x2c5614a82da9627 0x26ca58bc5eb0de9) (w 0x98407380e9011a 0x5840b182230666 0x19dc313835f06c6 0xb8c2b685b69633)) (q (w 0x19dc49f835f0b8a 0x102425786bf0d6a 0xda248fc4e9123e 0x9ec2a54b1b85f6) (w 0x2c7e01e81d8963b 0x1352590c52b0ba1 0xa7a58fc4d7163e 0x2c8e17082df0566)))) (q (q (q (w 0xd8a592c4650b71 0x7cc5384b2785c6 0x11bc23683949653 0x2c9e33b8b269657) (w 0x229622283f11149 0x16ea596c4ef13d1 0x2ca62a385871652 0x592597c5290729)) (q (w 0xd7a07ec0a501fa 0x1b342734b318656 0x2cd619583609667 0x2b1626e85af1589) (w 0x161c59bc2f70b6d 0x161c1a285d49673 0xc7406a829c9677 0x137426a429d8632))) (q (q (w 0x26964d28988967b 0x1f4a59fc29305c1 0x29c45a0c59905fa 0x29a44f485bb0b12) (w 0x8143f487e309d2 0x17044f585369687 0x1ad449f86b9132a 0xc8c586898893d7)) (q (w 0x118c2e280f301e2 0x16643e984270aa6 0x2d1e17b85b8968b 0xbf45384b498b12) (w 0x2a2654485bb1697 0x2cb41ca4b499692 0x2cb610287e31692 0xe5c3b18b450fa9))))) (q (q (q (q (w 0x11f44518115024a 0x24844b4848708f2 0x2d1635a893f0d66 0x11ec072842708c5) (w 0xa2418d4b4982c2 0x1f545388b4d8686 0x43408a81250ec6 0xf1c28584cf1692)) (q (w 0xe3c4f484f1168a 0x24844f58515165a 0x12bc35f86b30c4e 0x16643e984870fc6) (w 0x1e0c10287e7081e 0x2cb63f487ed0fba 0x2cb25a2c2c10b21 0x1f7c3c18b430dd6))) (q (q (w 0x13a45948a68965b 0x129a594c2050a4a 0x16ea5a1c5d51406 0x161c53884f11682) (w 0x120424487631686 0x16ec59c8b4a9683 0x2d0e28a853709ba 0x1d8a5a7c4f114a1)) (q (w 0xe54373849b1632 0x1e843ec87e10fc6 0x19dc1af83230bae 0x2b8c23b8b489633) (w 0x1f5a5a8c3a3073a 0x161417182fb1632 0x133c07785b50b76 0xf1c004850b0c1a)))) (q (q (q (w 0x2d2423e808d011e 0x2d44373816102c6 0x189c3d087d90856 0x1acc49089690d7e) (w 0x12bc35c89951686 0x1f745a087830dd6 0x103c3f485990fa6 0x2cb459487e70fbe)) (q (w 0x2ce45384b19840a 0x2c6423d86e709de 0x24844ca8b43169e 0x1bac25786b30d72) (w 0x2d042cc87d30f06 0x1f7459487e7081e 0x2cb410287df0fd2 0x151c0f985ba8dcf))) (q (q (w 0x14f258cc52509ea 0x267450b49b19362 0x297c37185511653 0x1f9c20785170a6e) (w 0x1fa410284dd09d2 0x1f7424387e50796 0x2cb64f584ae8aa3 0x16d43e985891511)) (q (w 0x8143f1859913d2 0x1f7c3f685510fd2 0x283c3c14b418dce 0x80423f810d063a) (w 0x267427f85030aae 0x145429b86e31242 0x103c3f487e50796 0x1d8c25385d70fce)))))) (q (q (q (q (q (w 0x13a426e84810912 0x2484571455789e2 0x292437183a712d2 0x103c1e58a4d0a6e) (w 0x12bc5748782874f 0x1454578896f0d6a 0x1f9c2078557074e 0x1f6426e84e909de)) (q (w 0x1f941e587e90f42 0x2d043ef87dd0dce 0x161c54443a7840a 0x1fa42cc85b50fa6) (w 0xe9e1d382051682 0x4222abc4291571 0x1f5c0ae815f06b6 0x171419183690f06))) (q (q (w 0x100457185530756 0x1f6450a8a2708f2 0x25a435f86110f42 0x1ad449f86b31242) (w 0x92c243840f0956 0x1b9e26882de8213 0x4241e384570a16 0x1ae428a89950a7a)) (q (w 0x1f9c20784ab1492 0x13742d9855109d2 0x1f4c3ee848708ca 0x8143f487430b32) (w 0xa2416e4109874e 0xbdc26a87d508b2 0x29c425c89fd0656 0x1534293824b04f2)))) (q (q (q (w 0x1f8c59584650a8a 0x1d0c54d87d7030e 0x10443f3871f0aa3 0x2692507c409081e) (w 0x1f542e28323161a 0x49408685530ec6 0x11e425c81d7022a 0x135426c8783144e)) (q (w 0x1fa42cc87d308aa 0x1ad449f86b31242 0x269623284870956 0x1141cc84e30769) (w 0x18f42f1867f0c12 0xc4c28e832d0412 0x156423b85c10b8a 0x1f842a984290856))) (q (q (w 0xf341e587a10fb2 0xe6619589fc808b 0xb740e6828914e1 0xed61098ab105be) (w 0x143c18e8515152d 0xed417b8a708853 0x1f5428a850f076b 0x1f4c2a980450b82)) (q (w 0xf2c3f283c70b32 0x1f541da8428808b 0x15421dac10d024a 0x11438f87e7083a) (w 0x5dc1da847b150e 0x115426c8783039a 0x26941e383cb0fca 0x189c2f98921127e))))) (q (q (q (q (w 0x1afc35986b50d6e 0x1d0c0848a0f0956 0x16643e98b2b07b2 0x1fa43ee87e3090e) (w 0x11610283a708ca 0x2b1424083f715ed 0x103c25886b9132a 0x2cac23284e90fce)) (q (w 0x11f2084c46f0fc6 0x73453843b59246 0x424214cb3909b2 0x1f7422a87830dd6) (w 0x1f4c3ef80450fda 0xe9c10287e90b32 0x11de2d986e68213 0x142c22a84570852))) (q (q (w 0xf1c1e587e50a52 0x16643e98b2b0212 0xe9c3ee87e90fc6 0x8143ef80450fda) (w 0x42622a84d4808b 0x25bc20786b50955 0x141c2748aeb0fce 0xf0c2328487074f)) (q (w 0x114c3d144298fba 0x10a4229c8b90772 0x12ba214c205008a 0x1ad4201853d013e) (w 0xfbc1f48695132a 0xf1c53f86a912de 0x2ab42838aeb081e 0x12ec27484ef0fce)))) (q (q (q (w 0x27e26e87ed090e 0x812271c57d168d 0x171204fc045013e 0x297458f4551934e) (w 0x16ec2be8b4b0976 0x114102809f0b6a 0x1f7c3ee87ed0852 0x141c54083a6813f)) (q (w 0x15e422984650786 0x141c5778a66874f 0x1f7c1d385b509de 0xf0c45c43a78af2) (w 0x13bc2da44298772 0x27c1d387dc88a7 0x28c204fc205008a 0x1e843ec837f09d2))) (q (q (w 0x103c28b8a48874f 0x18f627487e68a0f 0x1f9410284dd0a0e 0x16da33fc48708ca) (w 0x12b42be86bf164e 0x92c13c818714e2 0x1c7c54d854d0fae 0x102420784110fce)) (q (w 0x153c3d087d906fe 0x1d0c1bfc205008a 0x119435bc7e50796 0x247a33fc67f090e) (w 0x19fc3f646e78656 0x1d8a33fc7df013e 0x120424485d5094e 0x12c21d3c3a709e2))))))))) (q (q (q (q (q (q (q (q (w 0x1f5c0c3835f122e 0x1f9c191834d081e 0x122446185d50ec6 0x16dc1bf82e30902) (w 0x1f8c5958743074e 0x11943f283cb0a9e 0x19fc02282050af2 0x1e0a1bfc09f0fbe)) (q (w 0x2484201847d02ba 0x14dc25786e312d2 0xf2c207851713d6 0x1f94102863d090e) (w 0x1aec257415d89ba 0x248421a8478874f 0x170425587090d0e 0xf2c207851713d6))) (q (q (w 0x121c35b44a7890e 0x1454254467f8fda 0x153c23484670d0e 0x1d0c24383cb008a) (w 0x1f9c2dd82e30cfe 0x5742da856d094e 0x1142a787e50fda 0xa5445b415d840a)) (q (w 0x12a615d8a70894f 0xe543718a930ec1 0x174c28a83f70a6e 0x103c27784a90baa) (w 0x280c2dc83cb0fc6 0x1142bc85b509ba 0x16d43f2863d040a 0x814022815d0af2)))) (q (q (q (w 0x11604f87df06fe 0xc6a04fc0eb02c1 0x1143ee415d852a 0x8162078acc808b) (w 0xdfe2be828f0ad1 0x12a61ca852b14cd 0x2b0231ec15f08f5 0x149c1ca467f8662)) (q (w 0x1ade5a2836a8d0f 0x14ea375c5890b71 0x4940b3471f8d76 0x1d8e2b785c48e87) (w 0x17aa3d0c38b093d 0xdaa3d1c25d04c2 0xbec1b547d58316 0x1a0c37985748fc3))) (q (q (w 0x1f8e31388b08de7 0x1bca3f2cb170ae9 0x1592158c2b10872 0x1702379c42f0af6) (w 0x1afa158c5c70562 0x7cc2a647e79166 0x22de2768a129167 0x15a2461c3bd02cd)) (q (w 0x1aec25849a58522 0xf0c46449a78a6e 0x7ac0ec4a0f89aa 0x28c635d853c944f) (w 0xc6a526c4190946 0x24941884a8191da 0x2a2614182da924b 0x16e2022c0450fb5))))) (q (q (q (q (w 0x161c2ea47db8b0e 0x2a5e07586a69527 0x288a556c6970dad 0xc042dd4ab18e1a) (w 0x17442d785449573 0x92c1b44ac18a56 0x16462238590958b 0x1c7c2514acd8b6e)) (q (w 0x28c425844a38832 0x2ba625d856695c7 0x13e2575c2010a01 0x11ea578c3c303ee) (w 0x137429e4af78236 0xe4069819a962f 0x2c9e0ea824681a7 0x122440383470ec9))) (q (q (w 0x121c1cc4b41890e 0xf8c21d82aa8733 0x50409f81e5044a 0xaae24a8a42844b) (w 0xc8221dc2f11009 0x25a42024a43841e 0x121c48c8b349687 0x2d1625d85129233)) (q (w 0x16b25a4c26f048d 0xbc454e44e589ca 0xcd41af45ad88d6 0xab42e24b4b85da) (w 0x1792156c33506be 0x2cd25a8c24d04a2 0x179a47cc32b11f2 0x148a5a9c11f0246)))) (q (q (q (w 0xbac1af452387c2 0x10744bd4b55864a 0x93412881b292f7 0xc7415a832096af) (w 0x5400987a696b3 0x8fc51347a78ffa 0x12245144a27806a 0x1e9e00787a696b7)) (q (w 0x159259ec4b51679 0x91a5aec447087e 0x4943704b5f812a 0x2d8e139824496c3) (w 0x12aa5b2c20f0639 0x17521dac125076a 0x8641244b67856a 0x2dae139824696d3))) (q (q (w 0x135a5b6c16906d9 0x248c23c4b6f8392 0xfb41ea4b71895a 0x100a5b9c5130a1a) (w 0x1ff43d3496b92d6 0x2dd614c831a8f4f 0xc25bbc34906d5 0xc605880b503ea)) (q (w 0x15c205ac3490f4d 0x15f42b341f58a66 0x16ac2e04b79851e 0x2dee0e482428b57) (w 0xc625bec33d0f4d 0x54a5bfc31d01aa 0x4540b1407b80f6 0x2e060c0875e82a7)))))) (q (q (q (q (q (w 0x14ea5c1c1c10471 0x24ec11b4b858a2a 0x192e3258238970f 0x23564f3820311a9) (w 0xa6a5c4c0d1033d 0x2e2e2b585650572 0x16e25c6c21d1365 0x83457f4b8f9656)) (q (w 0x2e460e982de95ff 0x2e4e0ce819b0491 0x135426d81f103b1 0x19863308310972b) (w 0x2e524e3c9c70ff1 0x8542894b97873a 0x2e6e1ce83949733 0x12ce4f386bb0965))) (q (q (w 0x174c5cec3f7093d 0x26444414b9f8baa 0x2a2e12b8a8a9743 0x8e2462c8c50469) (w 0x17fc0394ba38112 0xdc26d40738bc6 0xc8c4db45ff806a 0x2e9e2a58818974b)) (q (w 0x135a544c1c11511 0x264c3434ba989d2 0x2eae2bc8a2a8d0f 0xad428883150535) (w 0x14a42e885d307d6 0x159c2b280d91656 0xd0418145118af2 0x132c5d0829b0ba6)))) (q (q (q (w 0x167428881bd0376 0x15e42b3856501b2 0xacc26486fc8a23 0x2eb62dc8a030b6a) (w 0x159c2b280d90a22 0xfb428945118af2 0x104c54743ed8a1a 0x2a3e40687230f0e)) (q (w 0x2ebe04480910e35 0x2ebc3c680850e51 0x2ece209853c9763 0x12c24d3c40f134d) (w 0x2ed6207896b92d6 0x209c3c4817b0e49 0x1e640898776976f 0x12542564bb99032))) (q (q (w 0x2ef622885649777 0x2eb25dfc0eb130d 0x159c2b280d9177a 0x2ef62078402975b) (w 0x14e420782571045 0x14cc2864bc18a6e 0x2443c44bc387da 0x179c31f4bc59046)) (q (w 0x9bc4184bc7840e 0x3c3504bc98e6a 0x3a5e5c87f0026 0x9a45e54bcd84d2) (w 0x2f4613486fc979f 0x2054009800f0f55 0x2f56374840297a7 0x3c0ce819b0485))))) (q (q (q (q (w 0x19c5634bd78026 0x2f4a563c2450486 0x2dfc5634bd3802a 0x2f5e00a8bd697b3) (w 0x1a325eccbd90639 0x543ca800f0026 0x543d74bdb8f2a 0x2f76415800f0026)) (q (w 0x23be2b3844311dd 0x151c2a683f31355 0x2f8625d84d697bf 0x90a5f1c2bb0631) (w 0x163a5f2c1f303da 0xacc5f1458f8dca 0x7cc0f682408dcb 0x16362c7858c8483))) (q (q (w 0x163e208841910a1 0x2f8e24384890ef9 0x1cea1d3c3a70a79 0x1d325f3c77b08d6) (w 0x1d9a5f4c86508d6 0x100a5f5c8110912 0x14942a34bed92d2 0x17ac36381be97df)) (q (w 0x2fce1e5840097e3 0xb825fac3cb0805 0xc040074bf783a2 0x12544334bf985fe) (w 0x174a5fdcbe30ede 0x14642e04bfd8af2 0x300619e836a97ff 0x2dca601c3f70a5d)))) (q (q (q (w 0x15b454f4c05841e 0x26665fd8998953f 0x1e5a5fdc30106dd 0x300c2ea4c078a2e) (w 0x6142514c038ba6 0xe41234c0988d6 0x30365c48c0b8066 0x112457283f1093d)) (q (w 0x108c1c48424981f 0x10961c784208847 0xb0450f806d0635 0x103c2574a1f8572) (w 0x2db61258b6c9823 0x91c609c0690431 0x7cc0f68be5182b 0x306613c8bda982f))) (q (q (w 0x2f6a60dc34106d1 0x271260ec54d03d6 0x175a4e2c52515b2 0x151a56cc5d3181e) (w 0xd142e94c0f89d2 0x16643c24c1f8b0e 0xbf4611c79b1843 0x13d450185bb0af2)) (q (w 0x309e0c3873c984b 0x2caa614c3011835 0x1e542e88c2b8a56 0x30be2cc879a985b) (w 0x30945ed858714d1 0x30c615d85b6984b 0x22942a287951855 0x30ce2748c250f2a))))))) (q (q (q (q (q (q (w 0x15e425c8c1d09ad 0x12c260ec8fd185a 0xc8c3c881891266 0x1024232879515b2) (w 0x150c38d8789077e 0x30741258c1904ee 0x150e18085b6877f 0x1e541df8c2b0a8d)) (q (w 0x30cc2748c2517b6 0x161c61885da877f 0x13a461983bf1856 0x1e3a1dfc795184a) (w 0xf2c23e45db8796 0x306620f839495b3 0x13e260ec34f0ba9 0x16ce2d981fb0786))) (q (q (w 0x197c11b80550621 0x1402612c2031176 0x121c3c74c2b8406 0x1d7c0bf873c985b) (w 0xa6c0088b989863 0x135a5ccc1cd0392 0x2e6426b4c3389e2 0x7d451f8bdb09da)) (q (w 0x251a5ccc4bb0a26 0x7ec16f4c35852e 0x30d41d0868c986f 0x10c43464c3580e2) (w 0x30d42b58c398742 0x251a61ac4bb00e2 0x14cc27684d7039a 0x1b142b2858317b6)))) (q (q (q (w 0xfb41ce8395085e 0x12ec3ca8c350a1a 0x15942c18b98986b 0xe3c221842f0d8a) (w 0x23bc16e4b998976 0x6e427c8b1f051a 0x73461b84d69877 0x164c5ed85670536)) (q (w 0x14a453c845f1876 0x84c5cc83950a4e 0x1e5400580110422 0x12ec61a85130ae2) (w 0x2e645978a7888bf 0x12ec3ca83a11872 0x117e22f8c350ae2 0x8d45d8824b0165))) (q (q (w 0x15343cc4b2f8476 0x1c6c5d784050826 0xe7422f4b998166 0x72451f821488bf) (w 0x2f6c27884d7007a 0xe541f6845f0976 0x117c2be857b0f2a 0x30e41ce84bb0ad6)) (q (w 0xf461c8564807b 0x29945ed403d8976 0x14442b38c35851a 0x117a61bc4bb0af2) (w 0x2f6a61ac4bb186a 0xfb41ca83b914ba 0x15ec2be829b147e 0x4400584bb0f2a))))) (q (q (q (q (w 0x2eb461a845f007a 0x2cba61ac45f0976 0x7ac0f78b99123a 0x18c5ed899b0f06) (w 0x7043c682010422 0x1e541f68b9a9337 0x2cbe25d8c350886 0x15c44e183971335)) (q (w 0x2f6c27884d700e2 0x15f461b803d165e 0x12ec22f8c350ace 0xe544c98a5c9337) (w 0x135c0f5899b0a4e 0x1c42b88bdb09e2 0x159c221857d165e 0x1e5422f803d186a))) (q (q (w 0x13ac1ca403d8976 0xe240fa445f8a4e 0x15f42c0845f09f2 0x2f6c14685670886) (w 0x1c41088571172a 0x136c0f887950016 0x7d601e88b90976 0x85406c81d50d19)) (q (w 0x15f45bc85650ace 0x1a340ea82149337 0x15942b380d9051e 0x34c16e89468d1b) (w 0xae415f858114f2 0x1e544cd868d0b06 0x7d401e84bb09b6 0x7d649d86ac81a7)))) (q (q (q (w 0x15aa346c4810bad 0x34c5ed499b8862 0x22e425d84db03e2 0xa344a340d3807a) (w 0x2f6c2c08567165f 0x22e426d81f1186e 0x14ca5ccc4bb007a 0x34c2868b9907da)) (q (w 0x2cbc2214b998976 0x2e64274845f17b6 0x22e426d81f10f2a 0x12ec069850d007a) (w 0x1be0378138807b 0x16ea069c2fb05b5 0xbe41b74b2f85f6 0x223a5cdc2691733))) (q (q (w 0xae416d4c358796 0x30e6009819a986f 0x9bc38d8419074d 0x25741b487990496) (w 0x1a60348242874f 0xb7c16d80d1053d 0x30f61a48bda9877 0x1e5a034c069048d)) (q (w 0x23a411b840314da 0x1c6c3c68bb10822 0x9dc5ed47838f06 0x31062748946987f) (w 0x1654621c03d0f35 0x16dc2238686988b 0x91a223c5bb17be 0x2f7a343c1f703e2)))))) (q (q (q (q (q (w 0x5ac04f4c4789ea 0x4c00a86c2813f 0xc0417f887717f2 0x131c0e48bd69893) (w 0xc741068b889897 0x1c0e24c4d8636 0x1b2436586350c56 0x1e26081e309ce)) (q (w 0x23ac38d81890f21 0x23ae4ec853a8313 0x1fd24ecc2770f4d 0x1fd2627c801081e) (w 0x15b41624c518122 0xc3c2e280dd0506 0x185c493893f027e 0x103c25842c58662))) (q (q (w 0x31562c5839498a7 0x2eda298c4cb0a61 0x5437e41898312 0x2ede0798bf68dfb) (w 0x29e222fc4cb08bd 0xdd434e4a79931a 0x2f1e0ca8bc68d3b 0x26604c800b0135)) (q (w 0x1bda04dc01115fd 0x61c2d646f78662 0x2bfe40a8bd28b5b 0x164e22185930acd) (w 0x12b25e9c3390aa1 0xd2c1b44bf7922a 0x104439c4c5785ea 0x30541214c5990ae)))) (q (q (q (w 0x317617a836898b7 0xfa41ea4c5f97ae 0x31862658a7e87ab 0x31962638c638722) (w 0x319e17c82f514e1 0x31a626484cb0a8d 0xb7a635c2b505b9 0xa345ee4c6d8066)) (q (w 0x2b6e2078ada98df 0x13e2638c06d158d 0x1e42639c4d70776 0x1c410a4c75881e) (w 0x139a038c50d0a16 0xb042db46af8d5e 0x1cb4209884898ef 0x6160c2873c98f3))) (q (q (w 0x31ee2db82b905b9 0xa3463ec1d305b5 0x2e4e00a8b9298ff 0x2f361348bcd0026) (w 0x3c00980150d81 0xf2c28246c19106 0x320e06781329903 0x2f5a03ec3fb00f9)) (q (w 0x33c18d4c85867a 0x1c0e381831a990f 0x2752644c33d131e 0xa5447749d584ee) (w 0x1b5636a850491df 0x2c52645c3cb17d9 0x540d04c8d839a 0x323e263800f0026))))) (q (q (q (q (w 0x66a648c2890df9 0x104c4294c93802a 0x18a43334c958e6a 0x325e13483688ccf) (w 0x254c3ff4c998602 0x2f6264dc5150a2e 0x43c2f44c9d841e 0x3a42f4410f8222)) (q (w 0xcf413a8bda8223 0x60438d836b06de 0x6060c1878902d2 0x279a539ca730b71) (w 0xc822efc9e50bbe 0x2541244c9f9922 0x328e13a8c909943 0xb72652c2950631))) (q (q (w 0x329e14a8b150072 0xe40e58c9105b9 0x32ae19183189953 0xe2415f852f0ba5) (w 0x14be0fd84f9060a 0x26f2656c3a109b1 0xd46364caf932a 0x7460e88248806b)) (q (w 0xb72636c2590e35 0x7346484cb181e2 0x2f6a659c2dd05be 0x171265ac33d039a) (w 0x1d8a54fc47b153e 0xb6a65bc4ad1222 0xcf45ed82f9196a 0x32e65668b2e996b)))) (q (q (q (w 0x1e742788acd169d 0x2f6c3cd82f90b2a 0x32ee1a08295067a 0x32d265ec5950f39) (w 0xcfc6184cb59976 0xc8c33285469977 0x24fc19e8bdb04ee 0x32ec20484af0d6a)) (q (w 0xd043cf8791092a 0x32d4620833f0ebe 0x1994620854c8ccb 0xcf45ed8277196a) (w 0x32ee2b981b28ccb 0x16ea65fc03d0f2d 0xc04278818114aa 0x27943888915128e))) (q (q (w 0x30bc24a803d0f2e 0xc8c3c886650f32 0xd043cf833f0ebe 0x32d43c2833d17b6) (w 0x16dc2c885ba8303 0x30be18084f10ccb 0x136415f81ed191d 0x11842dd8a6909aa)) (q (w 0x323a65ac4e908ae 0x323a660c6e517ca 0x150e2db854305fe 0x330e17b82fd191d) (w 0x16e2662c3450635 0x543a04cc78606 0x1d4c00787530026 0x4c00786c28e83)))))))) (q (q (q (q (q (q (q (w 0x672361c877002a 0x164a664c015001e 0x3c3da4ccb991e 0x333642680150026) (w 0x1dba667c28b05b5 0x58c4708cd18226 0x335627485b699a7 0x1b4e27f86d30471)) (q (w 0x66c2cc82db13b1 0x54009800f1796 0x13342bc85870dfa 0x27661b48a4f19aa) (w 0x1bf44af85991795 0x16745d08015191e 0x1e9a4afc9d90696 0x3c0cd895f05b6))) (q (q (w 0x2e8400986fd002a 0x257e4ec834b0b3a 0x13d42db85cb116d 0x16da2e5c95f13b2) (w 0xf2c42c495f8af2 0x49466849d99092 0x33462cc87a6949f 0xc62353c3cb0d4d)) (q (w 0xd042e94cd78682 0x336e2748b1e99b3 0xc0464782fb045a 0x2f5a66ec5cb05fe) (w 0x29c41388cdf98d2 0x172c18082ff19ba 0x29c610082428b97 0x1ee266ec0690f55)))) (q (q (q (w 0x3c35e87bb0912 0x1fe2670c013002a 0x3c3dd4ce38b32 0x135a672c013002a) (w 0x16644024ce783da 0x165c4014ce9912e 0x21c2674cce90b2a 0x33b64378ceb8b2a)) (q (w 0x33be08d81250ebd 0x1fd2678c1150ecd 0x1cb2679c7ff17ea 0x238267ac17302ee) (w 0x5a67bc23711b6 0x21a467240178026 0x33e61a5836a99cb 0x100a5e5c0151795))) (q (q (w 0x33da48ec237123a 0x2fdc3244cf7810a 0x80c0bd8cf699f7 0x304404888c099fb) (w 0x33fe04884069183 0xd82680c28f1469 0x5d43a74d0384ae 0xb940ba835e9a0b)) (q (w 0x78e0f184e69a0f 0x66a684c4f11571 0xe41608a1f190e 0xae415f82db05ba) (w 0x16042c18b009a17 0x32d4438859510de 0x95c101886d10d6 0x2440ba89030476))))) (q (q (q (q (w 0x117442487910e9e 0x7043ef8869104e 0xae416e80e505b6 0x19246858811057e) (w 0x2c0604888488b07 0x39416d81c11206 0x1e441b4824b02d2 0xae416e82c106d6)) (q (w 0x2444814d0d857e 0x1f7c68685829a1f 0x216404887428b07 0x160c31288490f22) (w 0xb740728d0b1022 0x160e3ef82bf0572 0x165c437857d10e1 0x160e2c187f90b32))) (q (q (w 0x1d0e12a8085130d 0xa142ba86550de9 0x15b45924285854e 0x16d2153c5c5095a) (w 0x20ba2bac4cd0992 0x9f232ac9e31142 0x9bc1b646f583e6 0x228614a85688fbf)) (q (w 0x11f24f1c5251639 0x2140b14925924a 0x80c67b4085824a 0x343633b89fa99ef) (w 0x27ea688c48d0d05 0xcd43e24d1385e2 0x124424686848f8b 0x34462488d109a2b)))) (q (q (q (w 0x2fc268bc54f1875 0x7125f8c56f0ae6 0x8611a82370042 0x105c29b83b10961) (w 0x16ae2d584aa882f 0x1244246840f07a1 0x27944f38417090e 0x19d449f8995122a)) (q (w 0x145c1b0866f0ce6 0x105e1dd839487a3 0x862f286350041 0x1a2a246c0e502c1) (w 0xf9429044918f46 0x346624384ae8a43 0x17a468dc68b0735 0x1c442d48bf69a3b))) (q (q (w 0x2a7268fc5c50aa2 0x168e68f85a30b42 0x147a54ec1c91865 0x26d41b0451f8c12) (w 0x80450246098b8e 0x24fc4b78a9e936b 0x2a7e03f8246940b 0x304260acc1516f5)) (q (w 0x24a40b34c338d66 0x15f417f85b89a3f 0x346620c8d189a43 0x2ec00f83ad0cf5) (w 0x17141f1804f087a 0x58c0b084ad095e 0x24543848141027e 0x198c32f86190c4a)))))) (q (q (q (q (q (w 0xcc40898495061e 0x2ee13783d2809f 0xf8e0928487160d 0x10f615a82b312b9) (w 0x14ec25785150d19 0x19cc33a8995122a 0x19ee1de8a0a8c33 0x122457b468d950e)) (q (w 0x34962928c0e9a47 0x305a693c5790ba9 0x257a5f7c1fb17de 0xfdc1ca4d2989e2) (w 0x30aa695c54b1326 0xbfc1b54d2d837e 0x34c624385c49a5f 0x1442699c52b0729))) (q (q (w 0x2fdc36b45118976 0x34d6125823897ef 0xa6a2a1c4f10a85 0xebc2734d3781b2) (w 0x88c114853b0a72 0x34e6292854a875f 0x105e25d857f082d 0x2812695c4451a55)) (q (w 0x2d5a69dc487024a 0x195c69d4d3d9a22 0x19bc32f8d3f824a 0xf2c53b4d418cda) (w 0x18b61c3862c9a87 0x145c61283d10a05 0xd84336899d0406 0x30621e8c32b04ae)))) (q (q (q (w 0xa3416e4c19883a 0x351607288b0984b 0x2e4416d80691819 0xc3a6a3c1d3181b) (w 0x229c32f88b111be 0x237e09283610cda 0x2fba6a4c2bb0ba5 0xafc6a44bef84da)) (q (w 0x298e0fd8a629a93 0x105a6a5c40f0a79 0xf2c48e44178a52 0x13ac20f854c9a9b) (w 0x35464e985049a9f 0x354e15a82bb05b5 0x28126aac09111c1 0xf2c4e84d578916))) (q (q (w 0x35660e38c3a93a3 0x5940e080e505bd 0x80c33088e69ab7 0x111e22385468cc3) (w 0xf9c028822b00e5 0xc442e380e701d2 0x17cc49f8a250282 0x1afc35a86270c36)) (q (w 0x1df2028c1130662 0xa1a039c7790ade 0x121c43241418ca6 0x834585422b9136) (w 0xf9e1cb84d8850f 0x3c009819b05c1 0xc6a2b7cc91002a 0x184c096435786ae))))) (q (q (q (q (w 0x236c11d46538bc6 0x39410088db82ca 0xb6c16e83210382 0x187c49f82a69617) (w 0x112153c8a70d66 0x1fc0e08233048e 0x3140a042338496 0x13d42a640c5832e)) (q (w 0x199e333833a8283 0x111a6aec3390ed9 0x358613c8d5f89ea 0x1d7a650c20f1941) (w 0x157c26b4d63892a 0x13626b3ccd51acb 0x13a44004d6992e6 0x357e13b8d5e9ad7))) (q (q (w 0x163c394840f0e65 0x287e50f80128b1f 0x28226b6c1f105bd 0x13a46b34a09822a) (w 0x35be27884d89acf 0x35c60a581430635 0x12c42438411108d 0x9e42a64d73895a)) (q (w 0x31443c24d7589ea 0x26e421d874498a3 0x26e417487488877 0x26e60e083e685d3) (w 0x592582c2e31609 0x71c1234d778122 0x16544414d7984d6 0x71c52d82469af7)))) (q (q (q (w 0x33260098cc89afb 0x35fe00a80130265 0x22326c0c2790df9 0x2d5a6c1c8930a4a) (w 0x342c2e94d8596a6 0x12245044d87868a 0x36264c6887e9413 0x2f2a381c7030631)) (q (w 0x33242864bcb90fe 0x2244db4d8b991e 0x95c52949b784aa 0x36360cd82da94a7) (w 0x24d26c7c00f0026 0xe441c98d91893e 0x2c2e0488b0a9b27 0x294c6cac6bb1821))) (q (q (w 0x304435d89bc9b2f 0x103c5188c108d77 0x1ce4243872a9463 0x30b6616879e9b33) (w 0x366e3bb83391129 0x36763bb811510c1 0x304448bc91711ad 0x1bf466483209b3f)) (q (w 0x19ee33d81529b43 0x35fc1904da38912 0x123c3424da59992 0x129c418448f8926) (w 0x1afc313859502c6 0x129e31381528927 0x30ea6d3c4dd1499 0x7ac2a34da9839a))))))) (q (q (q (q (q (q (w 0x70417182de9b57 0xc426d6c23906c6 0x19d433183610462 0x1d942cb877a8463) (w 0x36c627485ba9b5f 0x17042e283e11595 0x2b2e664831887c3 0x16ea6c5c5251b15)) (q (w 0x2c5e23284a5162e 0xa3c3814db38dda 0x2c00681329b6b 0x4c6488cc49b6f) (w 0x369637e8da4998b 0x7fe0e084f103fd 0x5a6dcc7c51a29 0x1de200bc00f002a))) (q (q (w 0xd146d04dbb892a 0x2c00681389b7b 0x18cc0f88c3a9b7f 0x1bf46c74dc18b76) (w 0x36360cf8d8c9b1f 0x343a4ddc9bb1119 0x190a6e1c2c90596 0x214a321c66d059e)) (q (w 0xdcc3de4dc58b2a 0x2a340ce47bd86e2 0x2d5a6e3c319129e 0xf1c2b84dc98542) (w 0xc34544823a9b97 0x339e0fd8ce69513 0x21aa6e6c455141d 0x184c0954dcf93b2)))) (q (q (q (w 0x1dd2063c0c70bc6 0x1e62095c76d0796 0x178e26e8c41040a 0x11ea309c5991885) (w 0x19122abc47d0aae 0x70411a84b51aa2 0x213c28b88509887 0x1fd417388549aa3)) (q (w 0x3746608889285cf 0x4c00780150d79 0x2dc02f807c8d7b 0x358203ec54b0172) (w 0x543584d619322 0x1db26e9c013001e 0x20fc4974dd58306 0x217a497c7c310f2))) (q (q (w 0x23da6ebc88f090e 0x3662b2856701b2 0x23de2b28d370acd 0x145418c855f0ba5) (w 0x12e428284ff0402 0x15f42db4dd9896a 0x28fe51f83ec9bb7 0x29ba6eec1710ed1)) (q (w 0x12243b44a6f8406 0x378629588ac9bbf 0x29da6f1c4891415 0x170236ac2030daa) (w 0x16643504de59256 0x1e9c0078013002a 0x37a656c87969bcf 0x5c46f5c11302c5))))) (q (q (q (q (w 0x5c425386ac9bdb 0x37be04884a79bc6 0x37c61e581151551 0x205c3cb80850e61) (w 0x1e3404287289be7 0x1dd40488dec810b 0x37b640b884f0f2e 0x1dbc048817119a5)) (q (w 0x37d640788470f1e 0x54a6fbc34b191d 0x1fda6fcc4890cb2 0x1c626fdc8650b2e) (w 0x1b026fec17102f6 0xd2c6014dff8696 0x31b663687989c03 0x213a701c1531be9))) (q (q (w 0x2222702c80d11ce 0x1e7a703c8190406 0x332a704c81f11c2 0x165c44d4ccb8dfa) (w 0x22446a4e0b900e 0x3836424872d18f2 0x9fa6c7c0151b1d 0x2e0438d4e0f8372)) (q (w 0x2443c34b819bfa 0x80c5444dfd901a 0x188c323861f124e 0x214412c87289513) (w 0xc8c56288e69c23 0x2a263118a890c8e 0x1e12562c1711449 0x9645d946138c26)))) (q (q (q (w 0x380e70187669c27 0x23ac46c4e1599a6 0x265435984af0902 0x2072475c623114e) (w 0x332270bc7ef0b2e 0x318e6478b7318c6 0x300a70cc16d0ee1 0xd2c6c74e1b8b02)) (q (w 0xc6c4a781329c3b 0x1d5c0c3882e9c3f 0x5f40bb87489c43 0x309e0be8c269c47) (w 0x1d343a38d550e79 0x12e426f4e258e96 0x333226fc5810b16 0x137c3618aff13a2))) (q (q (w 0x175428a85250a56 0x224a26fc9350bae 0x29722c5c8010b2e 0xbd436041098212) (w 0x62c1b6836b04ea 0x4c00787b89c4f 0x5dc3a047b9802a 0x13c44af8c3a9c53)) (q (w 0xd041a58e2b839a 0x28243bd4e2d9c3a 0x298470e4e2f90ca 0x253c64182dc9c63) (w 0xdac0c68ca30636 0x5c439d4c8386d2 0x632618cc3102ee 0x328e1b5836904f6)))))) (q (q (q (q (q (w 0x374a719c9451b1d 0x13b42a64dd390f6 0x1d2c23588549c6b 0x103c6fc8be89c6f) (w 0x2f9c4578e370122 0xbd46c98da49c73 0x33842564e3b85f2 0x24470a88a70d66)) (q (w 0x1c5a670cd93199a 0x1b04235875513c6 0x30442048411115e 0x2fa42448de31bf2) (w 0x187c453896f0d66 0x2f9c71b80911c2a 0xbe417a8e3b19c2 0x214c0728c2493c7))) (q (q (w 0x215442385951412 0x23642564c258eda 0x229c47586b3081e 0x38e461280911c2a) (w 0x63412582751b1e 0x328c1b583691906 0x38c2475c9e31b26 0x1db44238a0901ca)) (q (w 0x9dc71a4c259b26 0x12c4204840f11b2 0x385445386b3095a 0x38741a08c250122) (w 0x30966c989e311d6 0x152c69c88cb1b05 0x102420788af04ee 0x2fa40488da31bf2)))) (q (q (q (w 0x38746128be71c6e 0x232e6c989e311d6 0x17542e9846d1739 0x9d46c785871522) (w 0x364c1b58369031a 0xbec71688eb85f6 0x2f6a465cd931196 0x1e6a4f1c2f505f2)) (q (w 0x14542e985810b2a 0x12c435c89950a76 0x1e725cec73d08d6 0x9d45ed8b9d11d6) (w 0x1e640c6824b18ea 0x23ae651836b06d2 0x1acc62289211bd1 0x1e3c244811b095a))) (q (q (w 0x1e1c39e879d08d6 0x1d7c4f188eb0302 0x387471588cb0f1a 0x278c47581810696) (w 0x30c446587950f1a 0x25146488aca9197 0x23ae17c82f5069a 0x35543dcc85d0f71)) (q (w 0x103c25886bf0c4e 0x2b2e6668aff1ba6 0x1acc256848109bd 0x238430f88a713a6) (w 0x2445658aff0f72 0x207226fc34d199a 0x38946aa8acb88d6 0x22325cecbe91c6e))))) (q (q (q (q (w 0x1b02612c75508d6 0x23ac26f874108d6 0x232c17a82fb05f2 0x189c6ad823889bf) (w 0xd3471948eb9276 0x12e423084d498eb 0x150415c858105ba 0x33862eb85d5138a)) (q (w 0x104439b846b0e2d 0x356e25684af1c6e 0x31d46ad848119c1 0x1afc116827f0b96) (w 0xd341b4836b0316 0x175c5c288ae98eb 0x12bc23284810b76 0x9dc0fb858f0962))) (q (q (w 0x23ac35f86ed18ea 0xda40c5824b1762 0x232c1a684df06d6 0xbd417c8e2889bf) (w 0xd3426f816906d6 0x2e164f184df9196 0x136263ac7951b1d 0x360e16f8ce188c2)) (q (w 0x31d46d1c1eb03ee 0x6ca63ac34d06d2 0x7841ef80750c02 0x28c201805d043e) (w 0x25a411c8237014a 0x1afc359893b0c0e 0x172c3ce846b0962 0x104463a82a11c1e)))) (q (q (q (w 0x62c1258bb10e36 0x4ec5c2836b06d2 0x8b439e88cb069a 0x137c3c687930efe) (w 0x5a44f1836a80bb 0x232c1a684df00ba 0x189c30380fc80bb 0x3944fb880881fb)) (q (w 0x16540b288e11062 0x27820f0c6bf0c4e 0x209210fc409081e 0x11ac10f84b103c2) (w 0x7cc0f681fb1066 0x786711874905fa 0x189c1efc8e11011 0x12b441286bf0926))) (q (q (w 0x1754419848108d6 0x2f7415d82bf05ee 0x2f143a4882303c2 0x124e02e87891c46) (w 0x4345a683df1049 0x16044aa43df82c6 0x12b424085d50b0e 0x11ac3ed883289bf)) (q (w 0x229c35984df08ca 0x2f143a4834f07be 0x124c02e87891c46 0x202448688d28c03) (w 0x20940e088e10476 0x58c072810d05be 0x232e49d862702ca 0x1c9413c84ed043d)))))))))) (q (q (q (q (w 0x12c42078411105e 0x234e3c48e231046 0x11942358b4f1065 0x2f7446586bf11a6) (w 0x1d242de84930c02 0x1743c48e23178a 0x18066fc88248927 0x267a465c1531049)) (q (w 0x2714404882d0226 0x12041918345105e 0x12c425684df081e 0x229c359861f124e) (w 0x388c24987691196 0x1743c48823178a 0x232e17b87da89bf 0x137c232846b1066))) (q (q (w 0x1f226fc05d0e92 0x1c9413c821f03fa 0x10242078411105e 0x63c26f8bdd0c02) (w 0x2f1471184930ed2 0x17602e87891046 0x25146488cc919ad 0x5e397801680fb)) (q (w 0x189c5ed8d5515fd 0x121c3e8421f8d7e 0x137e10f8493895a 0x3332300c48710ad) (w 0x11ac44d44df89be 0x11ac3a0472f8eba 0x234e17d82f51c4e 0x121c469821f1ab5)))) (q (q (q (w 0xbd426f8e370e5e 0x31146f6421f85f6 0x355456c84df8f3a 0x248435f862719de) (w 0x37f4701499f8d66 0x267c66649e18f0e 0x12b435f862713c2 0x189c4f049e39332)) (q (w 0x137a4cfc6bf133e 0xf2c3898627173a 0x2f9c19887c90b8e 0x2b2c3a344df9c6e) (w 0x102458e88ae8f93 0x356c2578c110a2a 0x1f2471b899f09be 0x278c26fc9990e5e))) (q (q (w 0xbec17a821f13c7 0x2b2e17a87b8843f 0x189c6fa421f843e 0x26642568b1d8d7e) (w 0x38a45ed4b8597d2 0x87e17a821f173b 0x1e744748c451be5 0x24ec1168baf11d6)) (q (w 0x2032474c6bf0c4e 0x1afc31388e9010a 0x12b42438c58810b 0x2ebe04288e98962) (w 0x1cbc04284871ab5 0x85975e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,36271648783038509220282407),(4,14794586003383372562438),(7,125356406538375),(9,125356406538379),(10,125356406538387),(11,98967321968656),(16,50180385215554181418736295569766285346),(21,128450951049373550557331463),(24,7674741838959682371724),(26,101167351849095),(30,16309379102),(34,1425454),(37,136905372598448),(39,20771215915279992755492794126762762269),(40,480499473145944359174848778923432426545168),(43,8296332496021207130562548075782162),(46,1139511317548761135),(52,96768768655499),(55,111612913737874),(56,1062978719843827886),(57,9298248970029465772060),(61,544755278406032920444406988938),(62,76471679380617293752336552),(66,343045835697159107090478687667150614028320),(76,11678122127),(77,8929066404873044705419),(79,10551785325185745502233),(90,7121294492848293650486),(93,869298093920854161),(98,282270278373146871828672757766),(99,1683603422718953213516427619811334),(101,127242468005662085500534803),(102,66498742345067554189582476),(105,1121502422369714342),(108,9003105606937009922230),(126,8782503735888453515113983645982734),(132,136904768766121),(135,123615100178952994481725446),(136,1012654900665982928595003260938),(149,1053928080819183644),(154,12483526811),(155,2629943),(160,1121528812326486185),(169,10551947455322220896270),(174,1094478076094898330),(192,106115557187614),(194,53328528785425),(196,12886081569),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,99515601338502),(223,23757471843),(225,1324087980348211239),(226,1324087979945549830),(232,824254950485901447),(236,819750800968704134),(240,3894680737030247995858382353588238),(241,1621361843598065703),(250,2842927),(255,9187307307807158632487),(258,111225787599529900205940815),(259,10994520702001000833034),(260,10994736874783114616842),(261,10994736881380184383498),(266,102266259726474),(267,128654538793098),(268,128655344099466),(271,5111645121801761647570357202985007),(274,212523165492200682788326650029407069528578917757329434),(277,1135043453593067613),(280,1059696320886729280101571313679),(281,3288653839),(288,833262149740863630),(322,36272091640008663909163026),(323,846779546028187787),(333,837769598330101906),(334,8929070911221921120426),(335,1089973376486105234),(339,710652844971044110869247524896),(341,37782510927659966457446429),(342,114859759342597481028821024),(344,517249969341432039186687935647780430217282),(354,69289822828910869351608530264234631194),(371,1116992768381034553),(372,136352327213111),(389,109411771653769707727052827),(427,76169411027718040785748122),(447,1121529911972421813),(451,14794739153262386675778),(460,309514329630174497402702397472),(461,179225227747334),(467,3914970574576588225931615683215390),(471,111234457600773036735569960),(474,240188176272918691969226989599),(477,15168250022),(478,2842911),(479,139104932995102),(480,132506990485680),(488,20771479611373918284407259527203119136),(489,869298093987963025),(490,14027415690),(495,5801244570934498003098770748989454),(496,517249969260297448407461202620828797698114),(497,309514329630138465305336471574),(499,15570616391),(502,129207784546474),(523,76473598089726430331830438),(529,16107839632),(530,117112015749264),(532,133606435135689),(534,1522279351851835410),(541,136351656190009),(542,1085473625216540847),(545,133605831123122),(547,76171514199765414210633904),(553,136905573990601),(559,1085497818096672980),(571,9187528012229667905686),(582,1288112508703596570),(583,123314123386407213708361757),(584,98833855168052293745909794),(585,871585956625127959772248342560),(587,2515266406971510306941989988876316),(592,16913244316),(593,34156139337730741036646417),(595,32342344752912628957028366),(596,626472924476876542457211945160),(601,2535581007247682056356713288040480),(603,23757406307),(604,16242262243),(606,136355885326525),(623,41875712382707631581324977879822753824),(624,13577348635934797078569),(625,1121529912375042229),(626,7627077364375599745621268613234728),(627,1621361843598065704),(635,136905573867689),(636,1117024664621220008),(643,309519165923820841466545766479),(648,1139547611231772854),(655,2271899778577775211286597128749090),(656,2515288693821595332952751874785324),(657,13429788193594314203180),(662,138554573168874),(663,626472622134709651906900730038),(664,138554371817693),(665,138554573168844),(673,1121530462869135529),(680,37783211921949166198521888),(683,57491443542417847953778846112267059206),(695,8412557571359268733078),(696,133606502392010),(698,16711983320),(699,13724936103172250435636),(705,134702322532448),(709,136355549462640),(710,9150688575525389566132),(711,131951059804241),(712,1135041812513890484),(713,9298276039463032750258),(717,213863065600054),(721,37783396411922745173442592),(725,7708187196958688130282974519984208),(726,4464548965583463874585),(729,131957033476281),(741,139104932995265),(749,58829174300702),(750,14351864145614343323654),(751,37783101309053563100954672),(752,14499438098204019736582),(753,911194295558210286089262456862),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,3449143),(759,3023169),(760,15828423408012115968032),(761,3547451),(762,309519165923766794971811274812),(763,14499591230488700059682),(765,3350793),(766,3219725),(767,15167774855),(768,1134960438653182030),(769,3350797),(770,3481873),(771,3547409),(772,7708108003858232444792497196466208),(773,3350805),(775,3449113),(776,3547417),(777,15772074014),(779,3416349),(780,794833976715789493584905240608),(781,3547421),(782,3023135),(786,3514655),(787,3547423),(788,14794739135668052885538),(789,14499591248083033849922),(790,297140067504077441804152619062),(791,222109402808374),(792,224308426063926),(793,1139547611231617208),(794,3186983),(796,3350823),(797,3186987),(798,104575478007447634317598735),(800,3350827),(801,11843057419692470886414),(803,3481903),(805,34155991687194967395319822),(807,3350833),(808,282280554095039643588122443794),(809,1825580289944514897476308764278790),(810,8855301942176215605295),(811,1414228693312036890),(812,1292586425543950368),(813,3547447),(815,3383611),(816,32340979549718945017839630),(818,9298280542513306992820),(819,2515266397298923014271456770277404),(820,3350845),(821,80273610948709),(827,3547457),(828,3187043),(829,264946977058585738679398146062),(830,3187015),(831,940939013525403965817992208413),(832,3219811),(833,14942313105852063088706),(834,15052993570294320398402),(835,128104850071694),(838,2170445636063934371261629612638225),(839,1139544860908855483),(840,3023183),(842,3481935),(843,3514703),(846,34458075586179676921987090),(848,1089951383434608754),(850,2842945),(851,264946977058585753522872246294),(853,3514715),(855,297137347420929252496962289698),(856,1080944184179867760),(859,76171366630305426696503456),(861,34156139369260889183739936),(862,1026919682362540060),(864,136351522816120),(865,128654941421674),(866,139104530219221),(872,2974017),(873,267427390867211961919565250574),(874,264948790484262715057731133471),(877,16175087817),(880,3579064710499651502097),(882,102816753819818),(883,616566981956874076480680189984),(884,2842959),(885,1121515068766748853),(887,3416435),(889,136905506963669),(890,1080969476101775534),(891,4612203982417885093917),(892,111526764432600378628030481),(893,837771247530205330),(894,125356406628520),(895,1085489020191482032),(896,3449209),(897,1053945679448522926),(898,6936818042713121456274),(899,8633918497494601515146),(901,29319698112943136233275424),(902,1562766664964194318),(906,102815746965565),(910,101167351906343),(911,1589832798117167152),(919,1135043453861503065),(928,12080971800),(929,19647110815760756311769105),(944,133605831188693),(945,14020088512500852293692),(960,24181431311140196295327758),(961,6775072594736872621048468771045406),(976,121509726724252),(977,123616834470152191827386402),(979,100067639099446),(981,837749804301860922),(983,864771402066083904),(986,80273610948686),(988,12080971866),(989,80273610948704),(990,2914887322415409610766),(992,1292583126337929242),(994,123617277192009961460531234),(996,1116994968679555130),(998,1121529914053034197),(1000,138550546071676),(1002,869298094524833937),(1005,1139547609419415733),(1007,869298093920878737),(1008,1121502422705299616),(1009,15975290227836303171606),(1010,2434178864865468816020628893401122),(1011,1589806406348177440),(1102,783705507583754289),(1103,13429788191944845393964),(1104,1099011913835569335),(1105,12322934001327489499206),(1106,125359158403281),(1107,3383583),(1108,2629919),(1109,1445673074652561430),(1110,136905372827856),(1111,136355548889177),(1112,10551947470165694996502),(1113,1085495067505270953),(1114,1292568830941724704),(1115,132506990420137),(1116,133606435258566),(1117,3383599),(1118,12986944725439260139551),(1119,29319698112917294823981078),(1120,279803768724178316658479456278),(1121,1562766114872803342),(1122,1445681871819456550),(1123,100615380738099),(1124,9150666049830000328902),(1125,1139547609419407541),(1126,96218408665131),(1127,1053908840372248633),(1128,1058448728514674830),(1129,3914970574879115117003817387565145),(1130,309519165923712734181814820878),(1131,11806425149669892284448),(1132,1080949679992873053),(1133,14206428078128464511811598),(1134,96719821358681035907727392),(1135,3732416480631746550397719739105311),(1136,10551947470165694996494),(1137,86441775180659589822799886),(1138,1080956830509563958),(1139,11142315338119512449038),(1140,106394769933672195751084064),(1141,1072111691360566120605158727694),(1142,1094477525801844870),(1143,76171477315281164759933111),(1144,13423141001),(1145,1364608281359892494),(1146,10551974489564368805902),(1147,9003105606937009897652),(1148,37781330205425513064038426),(1149,309514328670813196232205615135),(1150,1139543212648366288),(1151,1445681871819423758),(1152,1292559484488826894),(1153,14508844000472858901004302),(1154,127558516924591),(1155,68311392898444385069744174),(1156,1139547611231568050),(1157,19647258394216945615552526),(1158,851266649557827642),(1159,29319845686869884500361230),(1160,3121505),(1161,1715924790516776992),(1162,3514721),(1163,13023910258534722691104),(1164,309514329630138468605683433504),(1165,1085473625417785504),(1166,24181431311148993462222862),(1167,616566981956874076480680198176),(1168,3383643),(1169,2892123),(1170,27808651491857247890653210),(1171,3416379),(1172,2580767),(1173,3121499),(1174,76169447916704787734986908),(1175,594245071879327059109264850984),(1176,100617126535338),(1177,1589806406616612896),(1178,16980418780),(1179,106115020226720),(1180,16644489294),(1181,3547439),(1182,100617260753046),(1183,3416445),(1184,614054529363309102598229131288),(1185,14315123807345938333762),(1186,16980418748),(1187,16644489246),(1188,8412584596255769239727),(1189,133606032556210),(1190,16309330098),(1191,103366643826827),(1192,1058448728581857446),(1193,1062978718233223343),(1194,136355683762240),(1195,136352328237120),(1196,16643784759),(1197,16644489312),(1198,1085473625686343855),(1199,1139547611231748280),(1200,133606502391978),(1201,19647258394225192422604814),(1202,100617126535310),(1203,1085473625350725774),(1204,3383631),(1205,29319698112943136232964110),(1206,29319698112943135964528654),(1207,3416411),(1208,133606435078322),(1209,1135044010932404336),(1210,1139547611231748312),(1211,2744607),(1212,24181431293125797785845774),(1213,1139543210634641553),(1214,132504440135849),(1215,127556637876399),(1216,100617059385486),(1217,1134992872366907451),(1218,8929061886975671803965),(1219,19647110820264355939139598),(1220,783706608773414958),(1221,85768349671451),(1222,16309330130),(1223,869297544702107818),(1224,16711983288),(1225,132505715417264),(1226,3481969),(1227,1914091971019407408),(1228,16912711773),(1229,133605830836371),(1230,3383659),(1231,58657215812151964806354789751929036832),(1232,19647110820272602746191886),(1233,6494024117452704669832),(1234,1099011913835520147),(1235,34156139369260888915304480),(1236,3121515),(1237,138554371817676),(1238,102816753819802),(1239,1855518784631537696),(1240,309519165813032273038830600224),(1241,2028404384168011861222355525255174),(1242,869290945081884715),(1243,23878683284360327426474001),(1244,15569838119),(1245,9150639005139001606187),(1246,13577312604388730871887),(1247,1288114707726852118),(1248,129207784136843),(1249,129207784038539),(1250,1139543212648267957),(1251,100062001111097),(1252,3481963),(1253,139104060407989),(1254,96218677321870),(1255,1139544860908855477),(1256,109411771653779054783848495),(1257,3416427),(1258,1085473625686335657),(1259,788222854663643278),(1260,7181434955),(1261,139102985756733),(1262,132506990543049),(1263,1657454966879428688),(1264,86445058993856278021136416),(1265,343045835839140925170388866876126582399008),(1266,14020088508102268911676),(1267,13577366650333239574576),(1268,76171514204269013838266580),(1269,874060931337305936670510252112),(1270,136903694680169),(1271,864792845495984296),(1272,1058442130840731787),(1273,9150454358654328406176),(1274,9298280542513307254996),(1275,1094477526070509718),(1276,1094477526070542490),(1277,11806353092076122865689),(1278,29319845722916825407553568),(1279,309517654397557380915957006361),(1280,11806461178467179560985),(1281,136905573990569),(1282,1032515441575152628765896966170),(1283,1292586425544015904),(1284,29319808829410534100279318),(1285,104576031414278396255133725),(1286,2028466290842674116885172300431366),(1287,9150666049830000468166),(1288,11806479192865420607517),(1289,1085497268139204777),(1290,34155733486843123370377230),(1291,13356005721448725102666),(1292,76171219020335037466517712),(1293,132506319249577),(1294,32342381650910976496230442),(1295,1103507265582071947),(1296,29319698112917294823981070),(1297,104576695564619044209549341),(1298,10551803340134145040406),(1299,100067437764751),(1300,29319845736440270149648410),(1301,1099011914909311159),(1302,1873550777474809888),(1303,12987052816778924392473),(1304,34155991763780352463994912),(1305,1878069771875745884),(1306,1139544311555596466),(1307,1715924790516842528),(1308,37783211944482009621430304),(1309,1139544311555612853),(1310,1589839395724034140),(1311,73450914529229594131062918),(1312,1562802403186180128),(1313,1058448728716075162),(1314,9187577560621595115701),(1315,1630433372470599754),(1316,34156139369260889183813712),(1317,1508768004824694864),(1318,34155991763778151360233489),(1319,85765866643483),(1320,1121523865061089449),(1321,111225344855148633803726895),(1322,1585386372356341792),(1323,14020088512500382638172),(1324,127556637876393),(1325,824256049930616982),(1326,136904366031017),(1327,37783212016548400826384464),(1328,101167352062102),(1329,124257230577833),(1330,136904365760681),(1331,1139547611231781084),(1332,136905574195416),(1333,1855536378965262368),(1334,129758143275051),(1335,94904624852840169098043423),(1336,96768768655403),(1337,114857140314817161924935740),(1338,1121529911972389045),(1339,12765561280205473407007),(1340,9298276039463033012434),(1341,240188175867049786649616834577),(1342,3579082724901046706193),(1343,129758144512204),(1344,8965964399367460831366),(1345,12323893258702270578760),(1346,1049444828667314345),(1347,10551893412126692425745),(1348,710635920009830720334532567054),(1349,96718234826095207838384153),(1350,101167352135815),(1351,56220363783318729667117082),(1352,1121530462130938039),(1353,1139547609687883957),(1354,1445708812874612768),(1355,227808473021290068920909422617),(1356,128654538793103),(1357,1085495067505336465),(1358,136904365695145),(1359,96768768655375),(1360,134156726722611),(1361,134702725242923),(1362,614091708813482203124510113942),(1363,24181431311140196295327761),(1364,34155069322960886986653713),(1365,76171514199766513722564816),(1366,2974031),(1367,1139540462862344379),(1368,2535566147130843000300927109513230),(1369,12765628834750780817487),(1370,106113609998385),(1371,1878069771875614780),(1372,1121523865061171369),(1373,29319845722916825407553565),(1374,1950076232918056982),(1375,114856845130878787506634812),(1376,76473745654662473696542925),(1377,1139544860908806301),(1378,10551974491763392094230),(1379,792729753094414482),(1380,2271899778577775247328590166507564),(1381,869296445190373466),(1382,76171514204269013099806900),(1383,9335151511563212128460),(1384,86441553765684209432911889),(1385,136903694131257),(1386,34155991687204313848217632),(1387,12765709898993713274909),(1388,12765628834750780792858),(1389,279806791223248859707182989344),(1390,1932097572630626384),(1391,1139516821147566234),(1392,98832305488410670100766730),(1393,34155991763778153507848224),(1394,1139536064882999453),(1395,9335115476166841434269),(1396,134156727967922),(1397,1630397080600928354),(1398,98832748210268439733944326),(1399,133606502392029),(1400,1117024664621359281),(1401,16644776141),(1402,9150666049830000419016),(1403,12765561280206010277917),(1404,1139516820409286813),(1405,1558361479949549659),(1406,1085473625686147217),(1407,102266662355002),(1408,52779712503823),(1409,133606837936329),(1410,1441253597462929440),(1411,29319845686869884500394006),(1412,1099011914909311157),(1413,3793266213132243371076600690114591),(1414,1058449279075721355),(1415,1711471770639171676),(1416,10588994098295986184221),(1417,1139543212648169673),(1418,1094477526137757862),(1419,911199131335221672207444549680),(1420,9335174030111171870889),(1421,1121502422705299632),(1422,13024239071338051616815),(1423,1044959370579132584),(1424,1139544862318362829),(1425,8929061901822569136274),(1426,136905573728345),(1427,96768768458887),(1428,15237573616967099367498),(1429,136904500256972),(1430,5050854819189338533401534304747552),(1431,1121523865061171383),(1432,11806479192865622130720),(1433,1819520227202367528),(1434,11806479192865622065184),(1435,1121530463204597941),(1436,1139547610493149365),(1437,1139547609687875765),(1438,13288415331),(1439,842273746773524627),(1440,57128644878783260614418486),(1441,1860030631871299598),(1442,133606435012778),(1443,1121530462130856117),(1444,869290946491195534),(1445,11806479223652350337056),(1446,842273747780214938),(1447,136903694672041),(1448,117269494144196338226946082),(1449,122407096840658888262115334),(1450,11806208973589042167833),(1451,122105197422654854925770786),(1452,102816485294234),(1453,29319808829438021958082586),(1454,133605831155925),(1455,792729752825897095),(1456,29319808829436374502596625),(1457,1085463728873414798),(1458,1058449279075868826),(1459,1139544860908757171),(1460,8633913992245169733770),(1461,1085463728604979342),(1462,106115488948257),(1463,127558516859049),(1464,29319845736440270149992480),(1465,129207784259722),(1466,1094478076094660755),(1467,869295895300276381),(1468,1121529913046163637),(1469,96768768688297),(1470,7121294495598012334134),(1471,103366643761299),(1472,85771571437601),(1473,1360178899908419598),(1474,623996740063539175852167520288),(1475,1950085030084952078),(1476,98416425255046),(1477,8966135548799832473746),(1478,16616688737389691836617105506075492358),(1479,1121530462936334520),(1480,101167352111254),(1481,68915413334122701693993094),(1482,1017922379652120710),(1483,1017924028919562374),(1484,869295345208991904),(1485,869295345141883040),(1486,98967321583649),(1487,1139544860371943580),(1488,15369437304),(1489,11142189231282564939793),(1490,57124143269719434202447886),(1491,8707800053779794886714),(1492,136905372745894),(1493,9335174031210079281335),(1494,136905574211810),(1496,9664061455),(1497,13577312602188029493265),(1498,34155733468823776722681870),(1499,100617260753031),(1500,1080966175620202523),(1501,12987070831177165439005),(1502,12322934001327489499150),(1503,160949132097932079029763121166),(1504,111228259463236327041671215),(1505,1135039063265132714),(1506,105557411618831),(1507,163425616307353245215308726278),(1508,8929021365024385925136),(1509,133052987932786),(1510,8412584591307564245134),(1511,73147133340642768407642226),(1512,68915892971992665942253714),(1513,37783211921949165929889821),(1514,1562793056464879630),(1515,1026919682899566760),(1516,846779546095444138),(1517,12080971806),(1518,105565197238336),(1519,1135039612953886896),(1520,133606435258534),(1521,1134992874514653275),(1522,101716571013289),(1523,1116978476005138460),(1524,136345952141401),(1525,837755298839748666),(1526,1860030631871332366),(1527,9335137971074227364009),(1528,309521584144376938896866738210),(1529,12322906976431257542726),(1530,12322906976431257542670),(1531,1634859997224173600),(1532,1121521664494346375),(1533,1121502421899878560),(1534,1139547611231781052),(1535,14020088509751536353357),(1536,869297544769216672),(1537,1139544862251368636),(1538,1058470169796796554),(1539,1053911039865626654),(1540,36574175493945280184918033),(1541,96768768532615),(1542,828762948562706598),(1543,136905372827824),(1544,12987016787981905813536),(1545,128655344099471),(1546,8633913992795529748646),(1547,1053944579802652841),(1548,1085492868750647441),(1549,1139516821147680944),(1550,1139544860908757149),(1551,1139547610761617589),(1552,12214755358),(1553,16241836062),(1554,1117021357562667097),(1555,6510092321),(1556,9335174003719671251113),(1557,13355929156955920621615),(1558,138544975421470),(1559,9298280542510689714345),(1560,10469777441),(1561,15200626076827052007456),(1562,9298212923638247186507),(1563,1103483076057931942),(1564,8412526037914667335814),(1565,8929061902373466046630),(1566,869298643206905886),(1567,1085473625149415454),(1568,132506789003294),(1569,68612701957576669935296554),(1571,9298280541963685331113),(1572,1121524963029229674),(1573,1022416083272196263),(1574,6936818041062713122950),(1575,1080963972637270070),(1576,100059182391311),(1577,12987016787981637378080),(1578,9335156008563756302517),(1579,1139516820879220912),(1580,1134986279256858705),(1581,1053944579198673062),(1582,869298094457921712),(1583,68915893008023661917364392),(1584,129207986045132),(1585,129204697235594),(1586,1925349),(1587,869296445190422574),(1588,16175112368),(1589,851281496925184150),(1590,1080943078694838302),(1591,8965982411568625025088),(1592,792729752087707787),(1593,1117024664151195814),(1595,1121523863249158325),(1596,79172421288017),(1597,9187523484988258820246),(1598,101167352135855),(1599,1094475876803190959),(1600,13355924648408021327914),(1601,68915893008025861477556380),(1602,68915893012529460567990440),(1603,846779546229465235),(1604,70729281732942006387622062),(1605,15237492540077366697998),(1606,1094477526137757865),(1607,15235186856),(1608,1026923531660058792),(1609,8412526037914667270278),(1610,1089950282312196177),(1611,869298094524981417),(1612,1121502422705234089),(1613,500184299868763656465291255862),(1614,1058449279075877039),(1615,8412557571358597644442),(1616,8670811983992216232071),(1617,1085473625686343836),(1618,1094478076094898346),(1619,1094477526137757831),(1620,8412557571909225865351),(1621,102816283967549),(1622,15570616455),(1623,15680241428791619756111),(1624,101167352135827),(1625,1026923531727200406),(1626,16712081559),(1627,309521584070576447957808676896),(1628,623997044361371742119478616244),(1629,1000293335139089261252850286626),(1630,16643940382),(1631,16308322334),(1632,1022419932166873258),(1633,136904432885943),(1634,76472970648196653763477643),(1635,75264635255001721230229672),(1636,125356406562984),(1637,9298276039463166967976),(1638,12080971854),(1639,828762948898177171),(1640,100067639099507),(1641,10552240204141474078734),(1642,136905574195384),(1643,1139516821147631786),(1644,1139544861982597307),(1645,9187564040474582171816),(1646,56221544654215406439940154),(1647,1085466478055383208),(1648,15570616471),(1649,12214755424),(1650,12080971872),(1651,15168118953),(1652,16644980918),(1653,16643940448),(1654,16644980832),(1655,85768014356507),(1656,6862891406993494630427),(1657,100953939833753197487767566),(1658,79167052046361),(1659,264946673646399610962649014289),(1660,1139516820946329760),(1661,1364644019581943840),(1662,264948488215770193770485899281),(1663,12322780866295170981919),(1664,1139544311555645621),(1665,11806425149670160719904),(1666,52780920479775),(1667,11806208974138932191257),(1668,136903694753961),(1669,134702725259445),(1670,15975317252734481530905),(1671,23878056036510077672480790),(1672,122408351372412926619615298),(1673,11806461196059701379097),(1674,123315045737123898500644930),(1675,6863017558368784269427),(1676,106390084321065885076029457),(1677,224305204486150),(1678,21763284487978060213207046),(1679,1418650926796947470),(1680,1121529912375124149),(1681,12765583798204147130397),(1682,1139547611097555120),(1683,1139547611231649980),(1684,1139547611231355049),(1685,8892357585753643548848),(1686,109420847483397865002721327),(1687,1121502422705283232),(1688,14020088509750865256508),(1689,9335137999114659856584),(1690,1360184397399375886),(1691,950361788171845811),(1692,1139543212648169648),(1693,8458366497383650357368226083987487),(1694,170157800778040553344717729201773397532706),(1695,8458542304514273450104985848602655),(1696,794830952076878642830650073119),(1697,104576031414278396255363103),(1698,10552217703737335218207),(1699,101167352119471),(1700,139104060121269),(1701,13577312602189237706800),(1702,264946674421302474197661204494),(1703,132504641470609),(1704,1080992561818869838),(1705,103916131229862),(1706,86441553765684210439553055),(1707,1032515441575152628214060523546),(1708,73146875104243433854066857),(1709,12987624799770459734048),(1710,702630266581557309),(1711,76171514199763212838568105),(1712,9298280541960329830545),(1713,702630267856855070),(1714,1103515514939269286),(1715,9187573055920308379814),(1716,9298280518319621505136),(1717,1121524412534620214),(1718,1049439880529387670),(1719,136902486597798),(1720,995398333932773533),(1721,12987070831177165438993),(1722,1121528812326428817),(1723,10551893420373096783894),(1724,824254950418817166),(1725,16644874355),(1726,824254950418858126),(1727,1026919682362540187),(1728,8892357563211104788625),(1729,127555698352294),(1730,136128068075627420567365118791552516448262),(1731,1139540460647669941),(1732,15369650290),(1733,9335137998015147966632),(1734,828762946549137542),(1735,1026921882392625320),(1736,1139536614034866332),(1737,16980418716),(1738,13614206086488030568480),(1739,279807093454708262015361998880),(1740,1134986277444886544),(1741,9298239962829606625341),(1742,1080949679992332315),(1743,279803768724178326555694850080),(1744,1026923531458642074),(1745,101167352127657),(1746,1026923531458642076),(1747,70424098393610353373347857),(1748,8929061902373466046633),(1749,1085497268139008167),(1750,6491118844266153468700924303376398),(1751,136351656935452),(1752,136905372663992),(1753,1069655456363750347394532450352),(1754,8966171565502290632878),(1755,10470252679),(1756,20771215915288153484462613428554760226),(1757,8928926761944420720733),(1758,9335079425928473149594),(1759,12483518599),(1760,626472923480504640305651679401),(1761,23878388113937700028153887),(1762,16241336398),(1763,6936818046012461826194),(1764,122108185952827929656680482),(1765,133606502391883),(1766,1117024664285888729),(1767,15704260683),(1768,871584749912701461206173081632),(1769,131953476305008),(1770,702614873418768417),(1771,1135035756072149085),(1772,896345061634804591300392607818),(1773,1121529913448792245),(1774,7084252339176946802719),(1775,7084252339178893434944),(1776,1139547611097333965),(1777,104576031436796394391986205),(1778,1562817797959811164),(1779,1089996466364514472),(1781,10551803340134145040398),(1783,32342344752912630030786589),(1784,279806791001833856837592784913),(1785,708172431494522345095537483808),(1786,10552375365460971700271),(1787,1139535513248047272),(1788,29319808793381737081315342),(1789,16644489306),(1790,102258474082319),(1791,9335169500120178032760),(1792,9335151511563211907253),(1794,91282533294843413626478606),(1795,8855491099955487432747),(1796,86447494099196842124509198),(1797,138555109589116),(1798,356564514415498574931662602287),(1799,1080963428250927248),(1800,1080943080641011759),(1801,13577312602188029485073),(1803,136351925583930),(1804,702614320642777105),(1805,9335147007963584495797),(1807,846779546229506194),(1808,1080969471202172961),(1809,105559626096671),(1810,1288131751163723800),(1812,810740298413252639),(1813,76473745406944700699934889),(1815,614065412020169062122585841686),(1818,132505111232681),(1819,136345952133198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1967033,get4 s1967033 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1967033 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149c2b68b2b1521 0x14546f985c104fe 0x23ac3c3878311ce 0x8b45d88e09090e) (w 0x24ec12580851322 0x1acc4b486bf0c4e 0x2cba5d7c6b5127e 0x23ac6d94c4589d2)) (q (w 0x12bc2438c2d112a 0x23a42328c450b1e 0x2ebc63ac24b1762 0x1e3a5d7c24b010a) (w 0x1afc5d88db391d6 0x10443954de98496 0xdac0c58ded908e 0xdac0b48be90962))) (q (q (w 0x119462288609be7 0x1bb425884af162e 0x2ec41258db31bda 0x2ebc6f48df3162f) (w 0xda41b581690316 0x358c6084baf843e 0x358e3cf878d0f32 0x20646e982c50eed)) (q (w 0x304430f88951772 0x2c744cc8df5108e 0xcc415388b0963b 0x343c6fe876d10ae) (w 0x3945f18d631206 0xae416d82dd0382 0x137c2ba8a911b1e 0xa9e5f184ad08ca)))) (q (q (q (w 0x1db442b87b300a1 0x14635f86271aaa 0x1e7c3af82c517b5 0x33bc23d837500a2) (w 0x1ad45f18e2513c2 0x1acc49086bf0c4e 0x63404e8b1d054e 0x5a41258baf1946)) (q (w 0x14610f836b06d2 0x1194597808517d1 0xa9e2c784b0843f 0x1e643c185150945) (w 0x8b45d888eb0e36 0x1acc4b487839276 0x7dc10f82a70d7e 0x5a4125827504ee))) (q (q (w 0x14417c836b06d2 0x11946228be880a3 0x2fa210fcded0962 0x87e10f82a7162e) (w 0xdac0c589990959 0x2fa42ba8c829207 0x87c0c5890308ca 0x87e1b4836b00a2)) (q (w 0x240e6ad84870e5d 0x21ea58bc8e918ea 0x2f8c641884d1822 0x87c58b818b04f6) (w 0x87e1b4836b00a2 0x87a58bc27b1ba5 0x240c4744acb9596 0x2c5c6348da49207))))) (q (q (q (q (w 0x38dc5f18c11115e 0x2b2c481849311a6 0x87c17d82f500a2 0xdac0c58c82843f) (w 0x213404888ea8927 0xda412584930f2a 0x263c1008b868927 0x92c4758c3e91a7)) (q (w 0x124c5d888d304fe 0x124e1b4824b045a 0x3942ca887f0add 0x323c360816511de) (w 0x371442a48d397b6 0x333404888d291d7 0xbec17a862717b6 0x14410f86bf0926))) (q (q (w 0x58c048884680a3 0xbe46d18368843f 0xbe45ce405180a2 0x1440b4836b05ea) (w 0xb7422b8a9080a3 0x26446c782b50582 0x137c256449380a2 0x1e3226fcb8517c6)) (q (w 0x2f8c4f088b1133e 0x137c35f8b850c4e 0xd2415a82dd01ca 0x23843dc44df80a2) (w 0x24403886c31512 0x323c57f8ccd0996 0x234e1168d8f17b6 0x234a4cfc9e31709)))) (q (q (q (w 0x21fa249c49309be 0x28ac24a846b196e 0x323c26687731742 0xcfc6c787d10e82) (w 0x1441918493067a 0x121c5038d548927 0x1b04666846b0f72 0x30f43e8874115fe)) (q (w 0x16545e544df933e 0x323c36088ef11a7 0x124c17a82fb09be 0x38a461e449380a2) (w 0x1442498c310692 0x50613b81408927 0x137e13a818b17f5 0x12c415384090281))) (q (q (w 0x80c1f6885e8283 0x203c1868b2b0402 0x2cbc2db8cb90abe 0xb7c16e81f10506) (w 0x6e4191816501ca 0x2ec419f82f90376 0x31b43c142a789be 0x17cc4b482a71abe)) (q (w 0x50435f86b30c4e 0x14419f82f90376 0x21820a0c49309be 0x2654423872b1c26) (w 0x188c0b2878e854f 0x13d416f80e5054e 0x119459784dd03e2 0x137c5d882f90282)))))) (q (q (q (q (q (w 0x115c6b641418926 0xa9e17c8a910b6e 0x189c49f8d311c11 0x34223c1c6bf0d6a) (w 0x1e0c474899f88ca 0x2ec40a082a70ada 0xcfc249832309be 0x62c1b7414180a2)) (q (w 0x39453049e184ea 0x35cc35f862702ca 0x2fa43c788670e56 0xbe44f08bb10282) (w 0x2d4c65d49e38926 0x3a43d4880b103a 0x13140b2816311c2 0xf2c1e4851e940f))) (q (q (w 0x96420884030ae6 0x1dfc38d878d0f3a 0x121c2e38227140e 0x24fc2628e091c4a) (w 0x1ad43c1862712d2 0x21448186bf0d66 0xc8c0a08bb113c6 0x2784028833f03b6)) (q (w 0x32ca042c49305f2 0x2184460814181ca 0x6ec42389991abe 0x2141aa818105f2) (w 0x147e02884930372 0x2145f1899f0959 0x54a3c1c4930a3e 0x1df442b899f8122)))) (q (q (q (w 0x189c49f85c513c7 0x15b43c186bf0d6a 0xc8c28f8be3054e 0x6e404283550302) (w 0x2afa153c0510926 0x12b4257872f0812 0x187c453893f0d66 0x218c14a8b0a8a3f)) (q (w 0x219c10f8763021a 0x1ca10fc865108e 0x2c540728e2f1412 0x145450981f105be) (w 0x24fc17c85c50b8e 0x278c4cc84ad0d6a 0x12b435a893f043e 0x6e41aa818105f2))) (q (q (w 0x266424982770a3e 0x14419182a7010a 0x38dc4cf8be68ec7 0x9dc28f876317d2) (w 0x6e41aa81810646 0x266415380510926 0x103c457451f810a 0x12b42578e370ec7)) (q (w 0x45414a8a048f07 0x1ca4cfc76d11d6 0x3943bd82dd052a 0x267c048816502a6) (w 0x24fc10f89e30b8a 0x1e0c35f86b50c4e 0xbe419189990a3e 0x6e404283550302))))) (q (q (q (q (w 0x14615380510926 0x1c5a039c17b0309 0x1ce039871b02ee 0x144042cc3113c2) (w 0x246a028c49305f2 0x5fc3bb418185f2 0x354c61d41858eae 0xa9e25d8816843f)) (q (w 0x124e42b8d510b8d 0x12b428fc4871049 0x2f141ef88a70d66 0x246e3c48e23106a) (w 0x20ba4cfc05d00a2 0xb740728cb51182 0x209441182b9090e 0x119423588330b72))) (q (q (w 0x388c3a48835133e 0x267e02e80510f12 0x1443a4846b1235 0x267c17b883300ba) (w 0x123248dc05d00a2 0x44c16282dd0c3e 0x1ad469d8b84891b 0x11ac2ca84ad1062)) (q (w 0xa0c24682f71066 0x1da41988495009e 0x1eb43a488351236 0x388c40488291042) (w 0xd4c02e80510f12 0x1740288bdd1236 0xf7c0a9876886a7 0x11ac5a3883287bf)))) (q (q (q (w 0x229c35984ad08ca 0x147c4128bc507be 0x388c3a488351a16 0xf7e02e80510f12) (w 0x58c246c3bd15b1 0x1441ef8bdc8a3f 0x38a1a9c35300ba 0x38e0a881570896)) (q (w 0x20bc4198d610e49 0x12bc608846b0822 0x78445386b3095a 0x208c5e284871aaa) (w 0x20d43c48e23104a 0x14440483530e92 0x5040b2415180ba 0x20ac25686bf0c4e))) (q (q (w 0x50641a8825090e 0xb7c41780e51181 0x20cc52881f109ea 0x7840a0846508d6) (w 0x20944118bc5090e 0x1d2441a87891c46 0x5441a9805d00a2 0x1765d086fc80a3)) (q (w 0x2bf20a0c3490f71 0xd343ea41518316 0x7860dc8da882af 0x35ca1a9c52500e1) (w 0x240c6cc886717d2 0x382443343df9ab6 0x207c09288668897 0xdac1a48c389207))))))) (q (q (q (q (q (q (w 0xfc424e491b8316 0x281e2768bde933f 0x284e07880f30341 0x1b0255fc34918b9) (w 0x165439b4acb91a6 0x214c208873495fb 0x226c027877a9617 0x207442187cb1102)) (q (w 0x2c762ca8890809f 0x223a5a3c0911769 0x7825c2c81f0406 0xa246444b8785f2) (w 0x2ebe26484d4973b 0x35da58ecb1d1125 0x10445f64bb98c4e 0x3c6494bdf8d66))) (q (q (w 0xf2c5a34be38026 0x37f40928846968f 0x2fb60b281610122 0x281a5f5cbeb101d) (w 0x33bc1874c3984ee 0x31161ac8050987b 0x31763b38115101d 0x2c6a63ac5950eb5)) (q (w 0x2932641ce0f0582 0x22c43b74a4d84b2 0x80464f4c89944a 0x7340fb84d69927) (w 0x23ce4798236993f 0x363235ec7730d79 0x279443047738426 0x1dd44e8876c996f)))) (q (q (q (w 0x8b432a4cb98ede 0x2c5e13a8b168cab 0x42250fc4cd143d 0xbdc63d410989e2) (w 0x321e0688c8698f7 0x31aa617c1b9185d 0x13043574c6b8576 0x2b262618ac88d5f)) (q (w 0x14820ccc19917e1 0x133420b45218986 0x2fc617e8dc0882f 0x38aa3a1c1790e85) (w 0x5b46f84cbb85fa 0xebe0d383ae82db 0x3f2685c5cb1abd 0x13ec6ec40fd82e6))) (q (q (w 0x111e63484469a77 0x6626afc4bb0ac9 0x6e45f84199898a 0x32ee0dc8cba97e3) (w 0x2822695cc691a55 0x60c1554a0982e2 0x358e0b88df88557 0x100a685c1bb1a15)) (q (w 0xe2c2124d6d8822 0x1cac2448718884b 0x2d6e08d8b5a9ae7 0x33e25ccc2751731) (w 0x17cc1874cf985ea 0x36a628b886a9b47 0x2ca26d9c41311a9 0xd0403e4b298796))))) (q (q (q (q (w 0x71c4a8407d99f2 0x31ce0e98c729b83 0x2b2a6e2cd470089 0xbd41b54acb85f2) (w 0x31cc2638c8f1292 0x38643c84dd984d2 0x337a6f4cb810e5a 0x6040228271126e)) (q (w 0x37b624384ac8303 0x37646f8c1d318b5 0x37ce0b587709bb3 0xc426facbe70ee1) (w 0x13c4384df98402 0xc3c5508af6809f 0x356257bc65f1242 0x327c6a34d598372))) (q (q (w 0x36ca701cc7305f2 0x44c1874db384b2 0x21aa709c3311c13 0x351a706c8111c1a) (w 0x2dda70ac2f904d2 0x38666728b7785ea 0x29e26a2c6271a89 0xc0e24e1d8ec2)) (q (w 0x65c2fb86510c6e 0x12fc2618c2a8007 0x88c15281dd0006 0x239c53783110476) (w 0x274c32380038406 0x49430f8623124e 0x7761418a6e832f 0x323c26586fd0acd)))) (q (q (q (w 0x9bc1b442a58ba6 0x30444918ad8897f 0x3372615c11b0912 0x337607980f105ae) (w 0x3552712c11b15b1 0x1f2713c091032e 0x1f61a0836b05f2 0x31b43c784131a99)) (q (w 0x2ec43cc878d0e36 0x5ac0cb8cd298db 0xa4c6584d4d8122 0xb6c11e83189c57) (w 0xa245e84e2d9922 0x74c16d8d470526 0x38c60e380689c5f 0x1e22719c2971961))) (q (q (w 0x2ca71cce23184e 0x1d1a059c0b70292 0x15a205bc809030e 0x23bc6c641498892) (w 0x28dc6984d8d8342 0x103c5f94a37890e 0x71c1208b149c77 0xc841a280671afe)) (q (w 0x90614a820d194a 0xc8418d82011749 0xc6c149819c974b 0x23141b04d7f863a) (w 0x169c33b88d6918b 0x95c2588ae30d7e 0x37766ee87889c7b 0x169e1b185a70a79)))))) (q (q (q (q (q (w 0x209271fc42f0ad1 0x5f43af4ddf9bbe 0x1e326eecddd0306 0x16b2720c82302fa) (w 0x1ba45f94e438652 0x121c19585a28dd3 0x38c61368e309c8b 0x34f2723c1c70485)) (q (w 0xae45b34b4b9696 0x35406b856a96cf 0x1e5c56c878c81ab 0x34f63b0849c81af) (w 0x39263ca817d1055 0x392e493832b1a7d 0x198c1af88c7061d 0x7cc66448c78cea))) (q (q (w 0x38fa726c2470492 0xa5c4cd4e3f8afe 0x132426585449337 0x235c12b88fe9c9f) (w 0x283e5d78a0e91ff 0x1e343b68e131019 0x394653181e0975f 0x29c2729c0eb0ea9)) (q (w 0x32ac2e14a718496 0x2246d945c38402 0x198619486609957 0x16e450189ef0acd) (w 0x6ec181899093df 0x7ac6234db3837a 0x311e66d84e909ae 0x13a42c483030b75)))) (q (q (q (w 0xdaa66dca6914ba 0xcc47054bf997f2 0x1ba456c4e559b5e 0xba617487f08dd3) (w 0x223c42b8ad910cd 0x32de65b885e9caf 0x396639085970e6d 0x25bc72b847b196d)) (q (w 0x7943144e5b927e 0xab410d84c50d3e 0x171421b842d166a 0x3554427462986be) (w 0x19b410188a710be 0x18a247cc36111f2 0x393c5554e5d8192 0x2445a480449cbf))) (q (q (w 0x165c4414b4980fe 0x398e2cb888c9cc3 0xef4732c12508f5 0xcac2d64e679162) (w 0x1cc420889189cd3 0x267a735c86b105a 0x398c3ff4e6d884a 0x39be2d6874a9cc7)) (q (w 0x1d3c4ec8a970f21 0x310254bc7f910d6 0x1cc2738c3cb14ee 0x2484738879715a2) (w 0x356c35f86b30c4e 0x1cf2568cdfb152e 0x1e443c4879d1cd2 0x211c67e87289cd3))))) (q (q (q (q (w 0x33f6424878d109e 0x1cc3a78cf50f21 0x33d607586a680e7 0x39c642483e3108d) (w 0xf8e35383e310d5 0x20b2720ce411091 0x2092739c86b02fa 0x4943744e7582fa)) (q (w 0xb2c06086508dd3 0xc3c0f2825d0546 0x17cc59a835f1162 0x124c38986770c4e) (w 0x211c41181250656 0xa8e3c6884b10a2 0xcac53b892b13c9 0x216443589d90f22))) (q (q (w 0x231a328c82710da 0x1e3a355c0e50d56 0x39cc3cb4e759cea 0x34be1a48d2e9cef) (w 0x140c03f89b50089 0x272439688e11aaa 0x1ab43548aa90c4e 0x1e4428b8a77024a)) (q (w 0x21b442c886b13b2 0x2aa60bb874a936b 0x1d7255acab513c9 0x248456c4e7982ee) (w 0x39f655584709cf7 0x248438489e50b15 0xf2c67789249cff 0x1e3c0b7876e9d03)))) (q (q (q (w 0x46c19889249d07 0x39f2743c3cb1d0b 0x12741f883910712 0x20bc20784b29cfb) (w 0x146c3f243998732 0x7943e18879086e 0x2cc44f28d310b8e 0xc2a744c32b055a)) (q (w 0x3a2441789e50a2e 0x2b641e584790732 0x267449086bf0cee 0x12b435a893f0d66) (w 0x20941958cb68733 0x2b7656e87109d13 0x3a2e4308e89081e 0xa8e42b8e410545))) (q (q (w 0xe6453b8e450f11 0x12b435989210796 0xc4406186289d1b 0x4944588e650656) (w 0x3a343cb87bf105a 0x189c2f98921127e 0x1afc35986b50cee 0x2b744f24629895a)) (q (w 0xcac0be8799081e 0x1e2420783b495bb 0x39dc1e58add105e 0x24721dace8b0c52) (w 0xbfc42a46298112 0x92c29c859f199a 0xc8c1b5836d03e6 0x265449f84930b82)))))))) (q (q (q (q (q (q (q (w 0x354425686b90d6a 0x8e256ec85110ae 0x1fd24dcc4051372 0x14ec075824b1636) (w 0x11c43a589951ce2 0x52c0c586b90b1e 0x11942408add095a 0x111424e83890942)) (q (w 0x2aa442888571aa2 0x350c3cc4aa98f1a 0xc2c56c4add90c2 0xc2e4ce89210796) (w 0x1fdc738c08711e9 0x279c1258b1b0e56 0x189c0a5818b0b1e 0x3a3635c89950d7e))) (q (q (w 0x1fba55acab513cd 0x80c7434e8f8b2e 0x80c19589b69d0f 0x3a4642f88250e56) (w 0x3a4e42a82f10e95 0x1c6a740c2031d01 0xcac49289b7024a 0x29da4dbc2030796)) (q (w 0x26dc3c488e1077a 0x95447c43bd8796 0x20b439881250656 0x3a445d883bd0f2e) (w 0x341c07588aa877b 0x23e62638c609157 0x12724dbc6571409 0x12ba630c3890716)))) (q (q (q (w 0x2f7e208808917be 0x33f2748c57d14d1 0xef4411872904aa 0x168c42a43bd8312) (w 0x2a1c39b4e959092 0x256c72585a30c3e 0x37ec092832b1d2a 0x3a5e0c4894712ae)) (q (w 0x24847258dcf14ed 0x2cd4336866f1882 0x393c5558e969b9f 0x3a5274bce6d0902) (w 0x29dc7344e998656 0x39ac33683cb1242 0x3a6462d824b166a 0xc2424081d31556))) (q (q (w 0x1147368e4f0312 0xef674b8481077a 0x494734c48d150d 0x208c3c4882d0e4a) (w 0xef60c48481077a 0x1ad433b893f0c11 0xcac20884af0d7e 0x211c42c88250e56)) (q (w 0x392c3378b308c13 0x1822173c84905ce 0x12047368189077a 0x1c2473d888c877b) (w 0x14542e3895b0b46 0xb9c125854b024a 0x28645558dcf128e 0xb9e19584811c9e))))) (q (q (q (q (w 0x49418785f10cc5 0x1f342b489470506 0xfc424e84410892 0xcac24082e70812) (w 0x1e44722879c85cf 0x21ac725861e8be3 0x17c474a8e271aaa 0x37c22f8c32b0a9e)) (q (w 0x2aac2f8804504e6 0xb1c18484811c9e 0x118c01b819c8c13 0xb54123824300d2) (w 0x1141398d4703a6 0x1f342b485f1052e 0xfc424e84410892 0xb9c16384810c12))) (q (q (w 0x1b9c43242e7877a 0xcac17388590b46 0x168415842e78902 0x9cc2a585150b82) (w 0x114204840b081a 0x1c246aa84af095a 0x1ab449086270d66 0x1e24416812515b2)) (q (w 0x20944118821104e 0x153c24082e71052 0xa5c0ce42e7877a 0x1e4204ac2e1012a) (w 0x110424e45f19c72 0x14542a5856907e2 0x171c13982830ada 0x1c24022830f0b8a)))) (q (q (q (w 0x1ab449082030be6 0x4941e58ad9124a 0xef42f884811ce6 0xef619582e71c82) (w 0x209a166c2cd0005 0xef617383bd1c72 0xb9c1de8e7510b1 0x12ec1fb8d3c85cf)) (q (w 0x197c4db43bd95de 0x2a1a2f8c66d0cde 0x29ca304c4110cb2 0xfc437f482985c6) (w 0xb9e1de82e68dff 0x256c35386ab15b1 0x37c2355c12510d6 0x26de622804504e2))) (q (q (w 0x29ce1848791128e 0x267a69ec4b51c39 0x29cc4cfcaab0f9a 0x259a539c2e70f2a) (w 0x23844ad804500fe 0x2b6435686271aaa 0x259e092884910d6 0x21542cb89b70fe9)) (q (w 0x373e240830912ce 0x54605a81510e41 0x9ec0c589371995 0x54249bc8830e6e) (w 0x182449b8597136e 0xc2424089671b9e 0x259e61c81250942 0x6026e7ce1912b5)))))) (q (q (q (q (q (w 0x24dc2cb8151188a 0x259c0b48dcf02f6 0x1120a8c4a11872 0x92c13d827119fa) (w 0x259e2ba899e926f 0x5461738a7302a2 0x1cb4022808711cd 0x2124125827b04e2)) (q (w 0xef40a84a738f22 0xc244db8dfa82a3 0xef442e899f10b2 0x382a0a8c2e702a2) (w 0x114139899f12ca 0x189c2258d5500fe 0x221c1848e570d5a 0x20d40be86090e72))) (q (q (w 0x215c3cf8867024a 0x2942173c48110e6 0xef41734a5189ea 0x26dc70542e782a2) (w 0x5441de88730612 0x221c4cf42e785ce 0x5461de82e702a2 0x350a173c54f0545)) (q (w 0x26de4a38e631cfe 0x297e2d085a514bd 0x1e643ce8517081e 0x1ad46e84cfd8f2e) (w 0x33f4725817d0b46 0xcac1738651076a 0xed2173c4810a9e 0x20b4207851714be)))) (q (q (q (w 0x208c413882f1066 0xb9e2a7848105ce 0x1c3c4ca85a50409 0x3a24432885f1d16) (w 0xb9c42c884710c2 0x295a173c1510902 0x38dc35a8a49127e 0x5a40c5858f07be)) (q (w 0x24e462280451bb2 0x21246a8885110aa 0x12bc5b689e68b4b 0xc8c18586b30dc6) (w 0x398c4db840f0a2e 0x1e0a4dbc95b0b16 0x1143598dd902d2 0x21b456e8c451242))) (q (q (w 0x27244e84a498612 0x29dc6ec86a9008a 0xc244da879102d2 0x33f425549d18796) (w 0x1c44490891514ee 0x16842834a578e12 0x103c52b85c10b3e 0x26dc524851713a2)) (q (w 0x141e18485a50796 0x279c0f383a90d5d 0x2654196832f040a 0x1ba452b86a913ca) (w 0x1f2c449840f14ee 0xf2c28388710f3a 0x1cc2283c3090b4a 0x37640b4818b0c12))))) (q (q (q (q (w 0x1e5c6228125008a 0x16944db850710d6 0x54418484810942 0x21c5a1450785ce) (w 0x304439583970d66 0x13e40b4818b12fe 0x11470a8dd90f1e 0x21642078dfb188a)) (q (w 0x211c43084a118c2 0xc2424082e70a0e 0x131c2c942e782a2 0x10c414d4507837a) (w 0xb9e1de82e68b27 0xc3a2cfc3b10d5d 0x17cc72d83111cba 0x244460886bf0d6a))) (q (q (w 0x103434e45a19822 0x245423c84af0b4b 0x1ba633686751242 0x2cd415681e50fc9) (w 0xe6421c86e91662 0x171428c851b0796 0x102c2d244398b8e 0x11e42578519886a)) (q (w 0x1c243888921122a 0xe661e583990872 0x12ac10281e70b3d 0x103c35986e313ce) (w 0x20b441385170616 0xcbc3d68823105e 0xc3a0f3c32b065a 0x22c41cc85f30182)))) (q (q (q (w 0x392c0be86ad0c3e 0x21e43cc8add024a 0x306417854f0f86 0x4940be85f10b41) (w 0x1efc444882d0f2e 0xe5c59e432d8a9e 0x26545f984ff040a 0x1c243878969133a)) (q (w 0xf2c4f28517081e 0xa8c19680c10733 0x12041de81e70ca2 0xb9c2ce81510a9e) (w 0x79e06886fa8183 0xa8e28b8de515b1 0xcb64f2892b15b1 0x187c21cc9271a7d))) (q (q (w 0x16d426785648a37 0x17cc0ee85668b3f 0x2b6436a86ad096a 0xf8a0eec1250796) (w 0x3ac46043e381d6 0x16963aa85a182ee 0x16e417f8c8f01b1 0x17c668483091522)) (q (w 0x1cc236acc070f31 0x1b54092860915b2 0x1ad4490893f0b82 0x26d42c784af0d66) (w 0x374a374c1690316 0x2f6c09286c30546 0x17c42b6857d199a 0x5442408d09077a))))))) (q (q (q (q (q (q (w 0x164a060c2e70182 0x16e42b2856705fe 0x27ac68c45939522 0x21446a887290b1e) (w 0x39d460845f19092 0xef47448711122a 0x2184423848110b2 0x38a237dc0c102a2)) (q (w 0x5a41b5878f05fe 0x217c28b89eb1822 0x120468483bd0282 0x103c25082e70df6) (w 0x304430884710b2 0x290453b40c182a2 0x39e4608414182fa 0x215c72b89210d66))) (q (q (w 0x1e7c09283bd05cf 0x304433889510e6 0x1942060c48102a2 0x31842384151876a) (w 0x21b21dac0c1088a 0x392c51646519b52 0x27ea37dc78d1c82 0x1bec411470f85c6)) (q (w 0x1e5a37dc849108e 0x95c43047119566 0x17f62fe86ca8f5b 0x1fd458d89371551) (w 0x34fc0b0832301d6 0x1afc35a86270be6 0x1e340bb8125095a 0x1f9623284810e96)))) (q (q (q (w 0x21e6423840f10c1 0x2aaa2d7c5af0ac9 0x54437d4911931a 0x1f9442341518a9e) (w 0xacc1b546fb9092 0xc8c2b28569191e 0x1cc196856d09be 0x26d409282a302d2)) (q (w 0xa8e435879110da 0x285a196cadd1111 0xf8c3ff47e58796 0xcb43f287970eaa) (w 0x1594490899d096a 0x23a42c7856d0d66 0xf8e0b4818b0dd2 0x1e64400817719e9))) (q (q (w 0xe62374c7571112 0xc2e3cb86d50616 0x2b641918c4906d5 0x248418581251a7e) (w 0x1afc35986b50be6 0xf8c374840f0956 0x2e44022430b8546 0xc2c17d805107c7)) (q (w 0x32da151c3590546 0x92c49f836d0646 0x12b425986b51d1a 0x1e3c4308177081e) (w 0x12043a6885910be 0x1bec25084570546 0x2634452891102a2 0xed4240846508a2))))) (q (q (q (q (w 0x35543c841518182 0xef40a842a390b2 0x225409282e682a3 0x120422889110f3e) (w 0x21cc1da83bd10ce 0x3040a88887114a 0x36bc7128e628183 0x2c7a0a8c9211bf6)) (q (w 0xb9e26381bb0992 0x36bc7318c2b12b5 0xca4492430b8b16 0x1da4615882e876b) (w 0x16b43a644b3905a 0x39dc60846e98652 0x1d6a37dc86b1112 0xca44d748e98b2e))) (q (q (w 0x36bc4ab81510876 0x1db41948e6e82a3 0x1aaa488c82310aa 0x209c3b887910652) (w 0x223472187548d57 0x248456c89258eea 0x12ce25987830d66 0x209c3b8816f0f21)) (q (w 0x29dc3c8416f9bba 0x1c424d7c86b13b2 0x34143c847119cca 0x38e44dbc827136b) (w 0x1aae355884893a3 0x1e7419485ad0e79 0x316a4f5c75f0f12 0x2e4433b81d3160a)))) (q (q (q (w 0x389c07286ad008a 0x153c49286a715b2 0x24961638cef0612 0x11403f81d316d5) (w 0x1da43928051094e 0x18240a88925105a 0x1204355891113d6 0x12cc488415199de)) (q (w 0x33bc24081510d56 0x12ce1398d4e82a3 0x109c35f8d4508c5 0x1aae0928a29095a) (w 0x1e34572839d1c6e 0x24462408849109a 0x74c170856309b5 0x394022839d08c6))) (q (q (w 0x2b942cb86a71c4e 0x21c44ad886b0f22 0x24962a7848110d2 0x1cf4282846b17ed) (w 0x25fc25a80450406 0xf2c1ce84eb0db6 0x1e743cb894715ca 0x27724f5c4810f2a)) (q (w 0x393c57286db148e 0x50435484091392 0x255c73183cb15b2 0x30920a0c1250902) (w 0x1aac4bf80451c4e 0xb1c2a7839d09d6 0x263422d84d49453 0x502516c4c70992)))))) (q (q (q (q (q (w 0x249424089eb1452 0x169c2488a828283 0x19dc4b4899516aa 0x1afc35986b90e7a) (w 0x1e641e5840f1822 0x1e743c9877f0f2e 0x21d450644918f12 0x23c21a80c30f7e)) (q (w 0x23847328ad914ee 0x103c3138921160e 0x1e0c45786bf0d66 0x50424881250d56) (w 0x28b457283a3073a 0x54448889250902 0x1dba0a0c9d10182 0x54642c88650dd2))) (q (q (w 0x2445f48cfb0475 0x136402281c10406 0x386c183449192fe 0x92c19180451a8e) (w 0x103c51885ad1c7a 0x13cc4308be90e9a 0xe7424884dd09d6 0x39d40a88ae51bf6)) (q (w 0x209442c885f0f1e 0x50442e884710ca 0xf020a0c0c10902 0x1b1424f41518a4a) (w 0xf0657784bb07ee 0x28ec4ad45a78182 0xeec45c81f119ca 0x1ba606084bb073a)))) (q (q (q (w 0x30443485a715ca 0xe243d048758282 0x1e3420787988f43 0x27ae6d186be915f) (w 0x211c506c9bd10c1 0x1ae449089951cca 0x137421387830d66 0x14542e488b91abe)) (q (w 0x2bbc01e8b03073a 0x23e424c83950902 0x50443a85a70936 0x1d8c35541418182) (w 0x4940728461160e 0x1aae2c08c8e8933 0x5060a08e3910e9 0x1d8e5cf82bb0605))) (q (q (w 0x242243ac4ef15c9 0x1d8a0f3c45d03ce 0x36426784630882 0x167e2cf84628ec7) (w 0x167c2208351173d 0x280c2da876309c6 0xc2431981e70af2 0x21240ee87909453)) (q (w 0x2f020eec86b10b2 0x28a251dc8d70bde 0x15e42da857510ea 0x33920a0c0c10282) (w 0x1af43dc86c3094e 0x9ec49b8c3f1762 0x236a43ac8b70dfe 0x4944614a2981d6))))) (q (q (q (q (w 0x133415248c38e22 0x316a152c1bd0376 0xa6c068846309a6 0x127c3b08e3f087a) (w 0x251a523c2710dfe 0x398c6d789391bde 0x21d424f4a4992b6 0x21d62bf85c90b02)) (q (w 0x295e0228a491bf5 0x2b42523c309148e 0x151413d89371bd2 0x127c1f883f70dfe) (w 0x5042408a470882 0x24de06083c10182 0x24e44a381710615 0xf046fd895b1b5e))) (q (q (w 0x2442185c9370182 0x1acc21389210e22 0x10f454b8d5b0ad2 0x2f5c0b4818b0b02) (w 0x2574634836d17de 0xc2c1a6848104e2 0x24de18480c10282 0x34445b85c90ad1)) (q (w 0x136401c80f503b2 0x291e275839d08c6 0x230a52fc98d15ca 0x29bc0928091059a) (w 0x17cc4e48e63128e 0x1c4435686a91276 0x11452f84271272 0x3042a78481126e)))) (q (q (q (w 0xb366fd830b0282 0x1f7e0b487df00e5 0x248435988c38f06 0x24e44a383cb14ee) (w 0x24de1a6895b1cc6 0x2ec449c8c8b0d65 0x2a5c3c18e630b1e 0x1144f981690316)) (q (w 0x37ec1a68e1b126e 0x5041858481059a 0x9dc35542cd8182 0x14940a88a7f0ba6) (w 0x265426e89bc82a3 0xe7435c851509aa 0x162c4618aef0976 0x544240895b1272))) (q (q (w 0x126c1a688f915ca 0x55c70746ab8182 0x172406c88f706d2 0xc243558aef0976) (w 0xd3447c8ae502a2 0xc2c16680c10936 0x385437e40d98282 0x315c37f849f1c7e)) (q (w 0x7720abcd9304e2 0x55c0228875188a 0x21620abc0c10902 0xf040ab41dd988a) (w 0x2d2466941578182 0x1cb4166c62703a6 0x1e444d7816d0d5a 0x21ac424877110da))))))))) (q (q (q (q (q (q (q (q (w 0x1fc5e689648617 0x189c49080d719a6 0xc2c3c186bf0d66 0x33bc6c98e1b0fbe) (w 0x1d3c0b5830a8d57 0x11f2185c7710f22 0x1acc4908af70256 0x17341858c310f06)) (q (w 0x120467786ab0646 0x1afc166872a8257 0x30c43c18a4f0dc2 0x211c42c878f17d2) (w 0x1d3a095c4810256 0x21243b887911a9a 0x114028886b10b2 0xb1c1ac854f0256))) (q (q (w 0x50406081570782 0x315c66f412b81b2 0x55e1a689d504e2 0x212449281691b9d) (w 0x1144ea835900a2 0x4ac1a680d902ae 0x2b92166c0c10282 0xd3424d88f902a2)) (q (w 0x54416681dc82a3 0x5040608157008a 0x2a0a0abc12b01b2 0x4a40938bbd15c2) (w 0x1e5c06b83cb17e6 0x103c38883750efe 0x12641ce846283bb 0x263457283a303ba)))) (q (q (q (w 0x2484388832d084e 0x249446186b312d2 0xd3424087df1222 0x3040ab81410256) (w 0x17cc4e48002859b 0x24435686a91276 0x21243c889af024a 0xb34022805110d6)) (q (w 0x5041ac854f0902 0x380a001c0d9058e 0x14437442cd8976 0x23e457282cd008a) (w 0x4ac24d83590006 0x55c0a080c101b2 0x4740748d1c8007 0x2a1c0b284050242))) (q (q (w 0x189c4b4872b010e 0x11435f86b30176 0x103c25581770746 0x2fa43a68ae5188a) (w 0x211c42c88610f1e 0xc41c87b710ba 0x364095834d02ae 0xe06081410902)) (q (w 0xe5422081e708c5 0x2ff41fb84ef099e 0x16d450185931bee 0xc2bc86330aea) (w 0xe06083090282 0x11c206ccdd51045 0x47600184450f42 0x1b6c1258c4309b1))))) (q (q (q (q (w 0x2b9469583c30772 0x80c1e582e7114a 0x4860228e631272 0x17840df81950a09) (w 0x1a2409481270d02 0x2a0c56c83710046 0x25a4490899d1146 0x103c50a84ab0d66)) (q (w 0x398c49c858b0796 0x12b448b8044824f 0x1d2c0c382f112fe 0x4a6411885510a2) (w 0x367c022897f1bf5 0x5064bf80448257 0x21ac4ad82c71c4e 0x10a40abc7911092))) (q (q (w 0x209c3c8874f02ea 0xd8a0cac3c30a9e 0xa344ab830b8876 0x15a426c81eb191e) (w 0x151412585c90aca 0x12664c688a51a56 0xcb40ee8d550281 0x153c24c81270252)) (q (w 0x189c33b83c30746 0x1acc49089690d7e 0x6542328e39095a 0x11444c6811d15ca) (w 0x1204060800308aa 0x30408e8ae50852 0x4a60018451131a 0x92c695812b10c1)))) (q (q (q (w 0xbc435f867706c6 0x216473a874d095a 0x4a44238865104a 0x229408e8ae50786) (w 0x12042288455131a 0x4a600184650182 0x264c4d781f514e5 0x126c434886b072a)) (q (w 0xc2228481023a 0x3392095c0c10252 0x6560b480731732 0xee470d895b02ae) (w 0x474572834d0786 0xc2a7812b10d2 0xf04095c0c10252 0x10a457241578182))) (q (q (w 0x4ac434815703bb 0x482095c0c10006 0x264c138804500a2 0x2514572812b06b2) (w 0x4740608129069a 0x153c09341218006 0x49c0288140824f 0xe8c1e183b90242)) (q (w 0x4741a6894515ca 0xd6400184650902 0x48609580c10252 0x4741a682a503b9) (w 0x4a400180c10242 0x5dc2488dfa8243 0xf0c1dc874d0f1e 0x120442f811d15ca)))))) (q (q (q (q (q (w 0xc42e8859108e 0xf0208ec1210182 0x48442e811d03ba 0x15a208ec0030182) (w 0x17cc187828308a2 0x1dc408d8ad90d5a 0x4862bc884910d6 0x127c1fb83f11159)) (q (w 0x49e001811d088a 0x12ac06c840f1c41 0x2a8423d40d9895a 0x1afc2f98cef187a) (w 0x362094c6b31242 0xfc42328129115a 0xc8c090849f07ee 0x4742bc8445173e))) (q (q (w 0x36624080c10006 0x24242b285430df9 0x3642e58e0108a2 0x15e4222849f0722) (w 0x366001811d0182 0x49c43082571b89 0x27ec17182e50fee 0x12b412586bf0cee)) (q (w 0x1194240882513fa 0x15e42228b9f0646 0x1d343b7817f0182 0xc08e80d910b2) (w 0x49e1808d288243 0x4842e58e010f72 0x30408e857901b2 0x20ac68686ac81b3)))) (q (q (q (w 0xf2c191834d08f2 0x1d4c4a2842705c6 0x21344c6899110ee 0x364572886910ba) (w 0x47423780c10902 0x4862d380d98006 0x48424d88f915c9 0xc08e846f01b2)) (q (w 0x45434640038182 0x205c3b387870e46 0x357442b40c1901a 0x47621d835e81b3) (w 0x1e7a090c20111e5 0x215c3be888f1416 0x27e08a809e8257 0x5063b68ad70f19))) (q (q (w 0xf2c3ba8ad70f2d 0x1e320a0c4790282 0x2ac20abc76d02a6 0x77644487991b3a) (w 0x1e6440081ff1451 0xf2c5ef41f58eae 0x114391881103ff 0x1bf2152c80d102e)) (q (w 0xee66b8832d851e 0xf2c1e1c41114f5 0x205c3c387231022 0x286427683b9101a) (w 0x5a42408e6d1c9e 0x351c14683068853 0x15a450383b91c2e 0x1bfc1ca84410892))))) (q (q (q (q (w 0x3184214827318d2 0x10a61438a808773 0xee625080030771 0xa3c1d0897d001d) (w 0x2174407831b0852 0x50c0a580030772 0x2d4a1dcc4a112ce 0x2fb40b18b5701d2)) (q (w 0x1afc33b862706c6 0x1f241788335095a 0x20443a3881d0b46 0x202c40487871bfa) (w 0x3102237c7a91026 0x22ec11b89390122 0x2b41858a190cda 0x522248c1690496))) (q (q (w 0x124437f83950882 0x256a0a4c31f0402 0x281c37e431f94d6 0x255c0a4828f1b02) (w 0x1140a1814b05ce 0x12040c8846f02ba 0x50c0a581690006 0x114250896718c2)) (q (w 0x5746fd41498772 0xc4b38149101e 0x52625081430296 0x524173c4451cf9) (w 0xa3c4be87d08293 0xee6214831b0742 0x382c3598a55133d 0x2443ae88f5114e)))) (q (q (q (w 0x57440383b90fda 0x215c40f879f10e6 0x52c0a18149110e 0x1284001848102d2) (w 0x15404180c68293 0x2484201847915b2 0x104425786b312d2 0x337404a40838796)) (q (w 0x351c121824700d2 0x2caa04ac27303a6 0x165c40e899f0dfe 0x1c8c13980950fde) (w 0x205424087870786 0x2dc40b83cb1022 0x31e001880d1022 0x1dfc041c0830e35))) (q (q (w 0x398a1dcc7970f16 0xee472c83c30796 0xc6a1e1c95b1272 0x12041e1432d865a) (w 0x124600184a10276 0x23bc6c6820d1981 0x2edc1708b1501e2 0x124424cc29503a6)) (q (w 0x12467368e5f018e 0x2b1a255c1d516bd 0x133e098812f033a 0xc540ce84310ad1) (w 0x150e0e48b7b00d2 0x1b045ee85a319c9 0x120425e85430fa2 0x133c21483430646))))))) (q (q (q (q (q (q (w 0x12ac2988c0f0b27 0x1284063849104e6 0x2f5c7248ce48923 0x14c460784bd0a86) (w 0x12ac26784290686 0x31c248818904e6 0x12646fd40c78942 0x203c42e8e6d1556)) (q (w 0xc8c48f44918006 0x12ac26785930852 0x209473a849104e6 0x31c433880f10b2) (w 0x31e25080030902 0x39a2152c4810549 0x95414a8ba5021a 0x209c39687910786))) (q (q (w 0x12465d8884910d6 0x2e94652810d0241 0x1ca474a82550646 0x48614a8bb10f1a) (w 0x18240b1848d0e61 0x9542d18736891b 0x4340ae8ba50646 0x2ec409083b9091a)) (q (w 0x7fc3924121852a 0x1ce2246c823105a 0x48442b888f03fe 0x11424883c3091a) (w 0xa947368e5f0276 0x31c25080030902 0x114240846e8243 0x7fe001881f018e)))) (q (q (q (w 0xa9655588a512cd 0x7fe001881503fe 0xe6a237c8ed0e0d 0x2d44074840d0cfa) (w 0xc2c6bb8403080e 0x1acc33b862712d2 0x1d1423584ad0d7e 0xcd43fd87a50122)) (q (w 0x398c1e585a30b2e 0x12b2248c481008a 0x1acc23c84030a32 0x188c453896f0d2a) (w 0x23d43ad44cf8c3e 0x12444408805099e 0x398c1e5851f023e 0x153c49c89470122))) (q (q (w 0x1204063804512b6 0x27da248ce0b12ae 0x672267c1d701e6 0x32940ae806d025e) (w 0x9e40fc80ae8a33 0xc846648a99191a 0x14640a28343029e 0x124414a8507099e)) (q (w 0x48406381490942 0xb9c4b340c783fe 0x168a063c0c70243 0x37ec26785190646) (w 0xa940a4c80f10ca 0x2174433882510b2 0x12840018481018e 0x30e466540c793a2))))) (q (q (q (q (w 0x11142b487cd087a 0x1bfc24e84410892 0x3a3a0a7c27118d2 0x53c0228811188a) (w 0xc40e8003018e 0x1c0c1478cca83ff 0xcfc61c8a2d054b 0x1284063814f03fe)) (q (w 0x53e4bb88f4818f 0x662063c121018d 0x1c243f285c109c2 0x1aa449089951392) (w 0xf2c2fa8479066e 0x16ac10241218a2e 0x267448a86e30e12 0x66620785170dae))) (q (q (w 0x20440cc8d3d0fc9 0x206440e8121084e 0x203440b881f1012 0x27243f241218902) (w 0xe41dd41ff8d52 0x12f428c42e7972a 0x24e221ec4cf1456 0x1a1c27c44918932)) (q (w 0x7542318cad0066 0x4bc0d044e18742 0x14c614384290a0f 0xc641008a1d1cc5) (w 0x14c427084270ac6 0x6241e144e1896a 0x9ac25585428787 0xd0c25e8ccb0786)))) (q (q (q (w 0x126409d848109c2 0x12460908491145a 0x7546568af10955 0x332c135854289c3) (w 0x13842988343097a 0x12641e18a2d0922 0xf0e240813b0242 0xf0c3b08af514f1)) (q (w 0xf2c5da43c3945a 0x12666cf858a8923 0x256c4ab8e390876 0x27da270c0451272) (w 0x150e45081cd08ba 0x14641a184bd1996 0x120426384e1099e 0x31c0908c610786))) (q (q (w 0x222225ec0030942 0x10f42704593881e 0x48463083c3097a 0x31c25080030902) (w 0x30441ae89e68243 0x1b5c4ce89150dc6 0x39ec371435d881e 0x1e8c10389e700b2)) (q (w 0x140c0df86c70c82 0xcdc19a835d142e 0xf2c1cc8517081e 0x207c40488191022) (w 0x1ea440688171026 0x26a44f24337845a 0x21cc435886d0fca 0x13642788c8e8787)))))) (q (q (q (q (q (w 0x68221ec3a103aa 0x2f94230820d01b6 0x280c2dd84d90abe 0x53464781c909e2) (w 0xdfc21e8531028a 0x213c6a8850081b7 0x287437d414d90ae 0x24844e486b3029a)) (q (w 0x434100847b0d52 0x10f625a831b0632 0x280c21e8343191d 0x36c21385630aba) (w 0x7246b740db8902 0x11541bf8c8f087b 0x153c19b80db08a2 0x75426d40db8902))) (q (q (w 0x67418c44bd8742 0x10a4270c8ed025e 0x2a746d04429850e 0xe4425e8429028a) (w 0x36c3b08b79093a 0xc2a78481066e 0x36e2508121018e 0x95c207835d0bbd)) (q (w 0x206440880450fca 0x203440b881f1012 0x61c54a8a8a866f 0x208c42887f50e96) (w 0x1b4446b45319092 0x209c43689c70fca 0x1d522d3c87310d6 0x20b43ff88891516)))) (q (q (q (w 0x19dc4ce85ab9902 0x169c25686bf0d66 0xc74071820102d2 0x119425a81a10262) (w 0x141e09885068beb 0x101c20283cb0b25 0x1a0636a8d968b27 0x16963ff85a51111)) (q (w 0x11a4337893f0561 0x1d2c2988e411516 0x208c6a888510fea 0x2124425883710ae) (w 0x1a361dc87908563 0x6245d8862702c6 0x50c23d80b10d5a 0x1aae09d8481021a))) (q (q (w 0x14c2328c65110e5 0x18c2cf85f508ca 0x3d414785630abe 0x2dd418d831d0342) (w 0x2cb22fac5190a0e 0x214472082b1082a 0x167442488571aa2 0x2ec4479868c8563)) (q (w 0x43410086550312 0xc641f883f90162 0x157c24e8d710e0e 0x13c418185b90892) (w 0xb4019803909b2 0x2c09d837f08c6 0xcdc26782b10742 0x153c0228003096a))))) (q (q (q (q (w 0x158c381402d8902 0xc25a8337005a 0x5d42d3402d8902 0x62641387910e9e) (w 0x169656c85a501ad 0x43418e82010b55 0x19dc490899d0b4a 0x38e425686bf0d66)) (q (w 0xb423285310312 0xcdc02285f5099e 0x128409080db096a 0xb62408003018e) (w 0x6265d88ba50919 0xa5466181cd05b5 0x38e432a81888b4f 0xf0c38383211346))) (q (q (w 0xac42af86f503f2 0x13c42a78a030b76 0x12d419b85a7008a 0x223a0c4c4810006) (w 0x8042b68c811472 0x1acc4ce83210ad2 0x7b426c45ab895a 0x157c0f685b68beb)) (q (w 0x115471c85ab09b2 0x119429883c308a2 0x52c0a283230312 0x323c2d3804509e2) (w 0x12d419b802d0686 0x120400180c70942 0x365a016c0db0242 0x20440228517016e)))) (q (q (q (w 0x205c40f88091032 0x133c28c40b7901a 0xf2c63c86288297 0x626435886d0e5a) (w 0x123219bc13109c1 0x11ba1e1c4af1266 0x1aac383448d866e 0xbc23184270ac2)) (q (w 0x136c15889ef0072 0x153c1d084cf0bfe 0xbe0228481016e 0xbc23781450919) (w 0xfc41c881090026 0x120405b8b7907f2 0x1d5c0758d76805f 0x8205bc8010f32))) (q (q (w 0x130415482290592 0x28c46cf8d971a06 0x33ca010c19304ae 0x16bc26a4145859e) (w 0x1274017845108aa 0x48406d802d0ec2 0xb606384a10006 0x120442c8e750291)) (q (w 0x3042017c82510ce 0x39d46ca40db922a 0x75426c84dd137a 0x2baa090c4290742) (w 0x2a744ce8243096a 0x1ee4384824b0392 0xc8c1a18cb70bbe 0x103c42f85170242)))))))) (q (q (q (q (q (q (w 0x39d46cb412190c2 0xbc42c81210fba 0x209442f88610a2e 0xb44238867101e) (w 0x31c25080030902 0xcdc4d689f2805b 0x81a017c33f06d6 0x10c432087ab009a)) (q (w 0x1d8453c84bd0d8e 0x140c25a81bf043a 0x145c1cc8199142e 0x206440e88110796) (w 0x12044068817103e 0x2a12090c22d0a9e 0x75426c84f904d2 0x48419f84290742))) (q (q (w 0x1146228e168243 0x3ac38b41499022 0x162c5ef88c10e42 0x24e41e58c6d12b6) (w 0xbc0b4818b1cc6 0xcdc18e8201008a 0x4840a4833f0a32 0x120400180c718c2)) (q (w 0xa92017c4a1005a 0x6fe1b6836b03e6 0x50c103c2170639 0xbc0058a2d037e) (w 0x31840908149067e 0xb406384a10006 0x9a41008bd8805f 0x32b425a84f90a02)))) (q (q (q (w 0xcfc21481d5097a 0x1f746228dfa8243 0x318442c81990242 0x217c43088650a2e) (w 0xbc4238867101e 0x31c25080030902 0x29f4391402f805a 0xe6419187870176)) (q (w 0x16843a341218796 0x31143f7880d0f0e 0x20644088121008a 0x4864068817103e) (w 0x28b4196814317f1 0x52619f8c990852 0x17c470884650945 0x215c6a888510e52))) (q (q (w 0x22740c441999092 0x5146bb418990da 0x24ec31389690476 0xee425786bf0d66) (w 0x6242c781459762 0x38c0b4818b0332 0xc6c1008063051e 0xcdc246831d16ea)) (q (w 0x18e022833f0276 0x5dc0cc818b17f1 0x2124426878d0e96 0x8040c440e3867e) (w 0xcfc0a1818b063a 0x62619f886917f2 0xc742c782010289 0x12040b481430316))))) (q (q (q (q (w 0xee20a2c33f0276 0x6665d8807302c6 0x103c62489e70fa1 0x189c4ca8199162e) (w 0x92c2d286ad0d52 0x81a0ccc2ff03e6 0xdb41b58199021a 0x2c0718189028a)) (q (w 0xcfc09d848100c6 0xcfc0a4814b008a 0x1e3a031c4810242 0x1d343ee87f70b42) (w 0x216419f81490296 0x18c423880f10c2 0xc240802d005e 0x254a016c0c70942))) (q (q (w 0x1d5a017c3f707d6 0xef4016406381d6 0x110422488a0805b 0xdfc5018cc6818f) (w 0x8da071c4410892 0x129a090c2571bfa 0x51640687871bfa 0x1afc19182e51a19)) (q (w 0x11142568b9f0e8e 0x1d9c0c1848108ca 0x79c3b141499022 0x5243198a030b6a) (w 0x5262bc88090fde 0x2b940c4cb2b08a5 0x15e40a481998936 0xc40a802d1c2e)))) (q (q (q (w 0x6fe0018e168293 0x1e1c6f181711481 0x205c40784810ece 0xb42e58819081e) (w 0x15e40cc8003101a 0x20540168149037e 0x6fa0a4c0031022 0x52601681490a22)) (q (w 0x5c63b4867b1059 0x6660438263130d 0x1bfc4768e3f093d 0x2d8c13984ab041a) (w 0x29f403f8737037f 0x251c1e587eb094e 0x398c5248daf0b2e 0x524016848112b6))) (q (q (w 0x1a447641e79272 0x79e0f38dfa840f 0x378a152c59710c9 0x36bc4a38c111246) (w 0xa944ad8e630b16 0x12040f3816f1272 0x1c840df87d283cf 0x129c53e807f0122)) (q (w 0x1fe43b284810f0a 0x1e120dfc7f70796 0x1acc49082a59416 0x60c0df88011822) (w 0x1d943fc87ff0fe2 0x12040f387f70fea 0xb20dfc149005a 0x6fe0df81e78782)))))) (q (q (q (w 0x13ac2798e1b001d 0x251421481d5195a 0x189c36c42b1868e 0x1d6c0488d3b11ea) (w 0x398c2cb89470796 0xcde36d895b1bf6 0x10ec19b849912b1 0x1acc4ce8d3a866f)) (q (w 0x11ac40084ad0db6 0x1ffc3a28d9f0796 0xcdc3fb88050ff2 0xac4022843b1272) (w 0xd1c4a28ae5068e 0x12040168149037e 0xcdc61389b4866f 0x34042798c62866f))) (q (q (w 0x2c341ce84bb1172 0xd1c4a28ae5066e 0x255c01681bf0292 0xcde1a08c02837f) (w 0xee61a0870519ad 0x1e5a1dec4310ac2 0x101420080910bb6 0x11244b4831e8893)) (q (w 0xe5c12380451272 0x2a6c26c8409014e 0xa3c37e84ed03da 0xd9c37f849f1c7e) (w 0x25142408169031a 0x53c3411946 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16309264443),(3,36271648783038509220282407),(4,14794586003383372562438),(7,125356406538375),(9,125356406538379),(10,125356406538387),(11,98967321968656),(16,3568530311641453258307915508682694391587201056),(21,128450951049373550557331463),(22,16913424605),(23,1058467422225785007),(24,7674741838959682371724),(26,101167351849095),(30,16309379102),(34,1425454),(37,136905372598448),(39,623996740063539188493866762271),(40,100611824025647),(43,8296332496021207130562548075782162),(46,828761299496534136),(49,1080925486911315991),(52,96768768655499),(55,111612913737874),(56,1062978719843827886),(57,1179681),(61,544755278406032920444406988938),(62,1139516821147672736),(65,1605799311266002683757540822708370737977344028),(66,869295894494453793),(74,73451135710002398117371962),(76,11678122127),(77,8929066404873044705419),(79,10551947467966604615705),(83,344406966321081348933601364685432538013852),(89,62871116281940435107168392),(90,7121294492848293650486),(91,86447051359318076710838304),(93,869298093920854161),(96,579412159192202768836777689120),(98,282270278373146871828672757766),(99,1094496219781619895),(101,127242468005662085500534803),(102,66498742345067554189582476),(105,1121502422369714342),(106,133605830647955),(107,12766200791903456444442),(108,1134992873239355453),(109,15827815375333176762400),(113,616567589962094740832135897270),(126,1072082975572320985181528924174),(132,16711958697),(135,123615100178952994481725446),(136,1012654900665982928595003260938),(142,11807033199941621612576),(144,91280762078642418556985386),(147,1139547611231428777),(148,874059421176295198406792937531),(149,104581381609606656260014171),(154,12483526811),(155,2629943),(160,104580717175522187203534930),(162,56218998652211225994584093),(164,133605495357622),(165,1094478076094898333),(166,109417084915129649931599914),(167,12359755408787904864270),(168,76473524293741835787444381),(169,10551947455322220896270),(171,10552240221736747139086),(174,1094478076094898330),(182,34156102417216046910119953),(183,12886179873),(184,38883813485617791311710777597212483598),(192,1085473625350602798),(194,1080949679992872993),(196,1121530462936334537),(202,869295345476829217),(203,5821333838919109726230351664373774),(204,279798327561762279809043578897),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,99515601338502),(223,1117026313083289782),(225,1324087980348211239),(226,1324087979945549830),(232,824254950485901447),(236,819750800968704134),(238,39881586343669805999375561905334886414),(240,1089973376754573481),(241,1621361843598065703),(243,133606435168412),(250,2776769478865242419453027407723968186888224782),(255,104878927046553096636031055),(258,111225787599529900205940815),(259,73449143430113391803678854),(260,10994736874783114616842),(261,10994736881380184383498),(266,102266259726474),(267,128654538793098),(268,128655344099466),(271,8929075414271926919334),(274,212523165492200682788326650029407069528578917757329434),(277,1135043453593067613),(280,1059696320886729280101571313679),(281,3288653839),(288,626471110534501579180253347979),(322,36272091640008663909163026),(323,846779546028187787),(333,837769598330101906),(334,8929070911221921120426),(335,1089973376486105234),(337,10551969999160760197152),(338,856709517258293228830286331933),(339,1094499516503900218),(341,4612122915974116999197),(342,114859759342597481028821024),(344,76473524262197944416329885),(354,69289822828910869351608530264234631194),(358,74962367014719947812561071),(371,8338833653705685188759),(372,1116998272918487097),(389,11807033199941621514272),(406,8966144543904526303386),(411,9335151511563211907259),(425,9335137998015013798062),(427,76169411027718040785748122),(430,7362824205291480153206371719323709),(447,1121529911972421813),(451,14794739153262386675778),(460,309519165923789313520307920956),(461,179225227747334),(467,3914970574576588225931615683215390),(471,13578425000094364835885),(474,227808473021317092718367973402),(476,9334921798841399476370),(477,15168250022),(478,76473598089712133861761180),(479,139104932995102),(480,1139544312159903900),(481,318536199830804410884781747626161306198048),(488,20771479611373918284407259527203119136),(489,869298093987963025),(490,14027415690),(495,12987642871346728017952),(496,517249969260297448407461202620828797698114),(497,101167351906350),(499,15570616391),(502,129207784546474),(523,9335156016812308390054),(529,16107839632),(530,14295900304),(532,8965964399368870273158),(534,1522279351851835410),(540,1032515439619671655611281924127),(541,136351656190009),(542,136902486646953),(545,133605831123122),(547,9298280541963551178928),(549,10552672619530864033806),(559,1085497818096672980),(567,73450877460084016599351430),(571,9187528012229667905686),(583,123314123386407213708361757),(584,279806791223248859707182678030),(585,114857251103395480815124540),(587,2515266406971510306941989988876316),(592,16913244316),(593,34156139337730741036646417),(595,32342344752912628957028366),(596,626472924476876542457211945160),(597,96768768483463),(601,132504641462417),(603,23757406307),(604,16242262243),(606,15168036999),(607,869298094524981393),(615,133603213631623),(623,1121502421430018193),(625,1121529912375042229),(626,7627077364375599745621268613234728),(627,1621361843598065704),(635,136905573867689),(636,1117024664621220008),(643,1022419930287661190),(652,8965964399369407144070),(653,710651029405472784137509625887),(655,264946977058585738679398121486),(656,307042076882487431396084695084),(657,13429788193594314203180),(662,138554573168874),(663,626472622134709651906900730038),(664,72542633546307770572718127),(665,138554573168844),(673,1099011912292032681),(680,37783211921949166198521888),(683,57491443542417847953778846112267059206),(695,8412557571359268733078),(696,133606502392010),(698,16711983320),(699,13724936103172250435636),(705,134702322532448),(709,136355549462640),(710,9150688575525389566132),(711,131951059804241),(712,1135041812513890484),(713,827016490425324027076103684110),(717,213863065600054),(719,9187577560621595115670),(720,279803768724178321057532600345),(721,37783396411922745173442592),(723,9187573048223928344745),(726,4464548965583463874585),(729,131957033476281),(737,114854852747382799903588395),(741,139104932995265),(750,14351864145614343323654),(752,14499438098204019736582),(753,911194295558210286089262456862),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,3449143),(759,3023169),(761,3547451),(762,127556637892777),(763,14499591230488700059682),(765,3350793),(766,2957581),(767,15167774855),(768,1134960438653182030),(769,3350797),(770,3481873),(771,3547409),(772,29319845682366284873023505),(773,3350805),(775,3449113),(776,3547417),(777,15772074014),(779,3416349),(780,794833976715789493584905240608),(781,3547421),(782,3023135),(786,3514655),(787,3547423),(789,14499591248083033849922),(790,297140067504077441804152619062),(791,222109402808374),(792,224308426063926),(793,1139547611231617208),(794,3186983),(796,3350823),(797,3186987),(798,104575478007447634317598735),(800,3350827),(801,11843057419692470886414),(803,3481903),(805,34155991687194967395319822),(807,3350833),(808,1135039063197065312),(809,1825580289944514897476308764278790),(810,1080969473349263407),(811,1414228693312036890),(812,1292586425543950368),(813,3547447),(815,3383611),(816,264938815628572115872812056590),(818,9298280542513306992820),(819,2515266397298923014271456770277404),(820,3350845),(821,80273610948709),(827,3547457),(828,3187043),(829,264946977058585738679398146062),(830,3187015),(831,940939013525403965817992208413),(832,326709954698558637939305040810972184576030),(833,14942313105852063088706),(834,15052993570294320398402),(835,128104850071694),(839,1139544860908855483),(840,3023183),(842,3481935),(843,3514703),(846,34458075586179676921987090),(848,1089951383434608754),(850,2842945),(851,264946977058585753522872246294),(855,36271648728982117673140258),(856,1080944184179867760),(859,76171366630305426696503456),(861,34156139369260889183739936),(862,98967322066972),(864,136351522816120),(865,128654941421674),(866,139104530219221),(872,2974017),(873,267427390867211961919565250574),(874,1080992561818869790),(877,16175087817),(880,3579064710499651502097),(882,102816753819818),(883,616566981956874076480680189984),(885,1121515068766748853),(887,3416435),(889,136905506963669),(890,1080969476101775534),(891,4612203982417885093917),(892,111526764432600378628030481),(894,125356406628520),(896,3449209),(897,1053945679448522926),(901,29319698112943136233275424),(902,1562766664964194318),(903,11806749426435853090841),(906,102815746965565),(910,101167351906343),(911,1589832798117167152),(919,1135043453861503065),(928,12080971800),(929,2398328957001978265617),(953,71031291813405979613216902),(960,24181431311140196295327758),(961,12987624852547017867296),(976,14832705692),(977,123616834470152191827386402),(979,100067639099446),(981,837749804301860922),(982,1080913392954646575),(983,864771402066083904),(986,80273610948686),(988,12080971866),(989,80273610948704),(990,2914887322415409610766),(992,1292583126337929242),(994,123617277192009961460531234),(996,1116994968679555130),(1000,138550546071676),(1002,869298094524833937),(1005,1139547609419415733),(1007,106115489980449),(1008,1121502422705299616),(1009,15975290227836303171606),(1010,109412398870107956041179215),(1011,1589806406348177440),(1044,114857140314784724117061689),(1084,131947905630289),(1102,783705507583754289),(1103,13429788191944845393964),(1104,1099011913835569335),(1105,12322934001327489499206),(1106,125359158403281),(1107,3383583),(1108,2629919),(1109,19647258425742143007178777),(1110,136905372827856),(1111,131947905556510),(1112,10551947470165694996502),(1113,1085495067505270953),(1114,1292568830941724704),(1115,132506990420137),(1116,133606435258566),(1117,3383599),(1118,12986944725439260139551),(1119,29319698112917294823981078),(1122,19647258394225192691089440),(1123,1059731987518848873676346228762),(1124,9150666049830000328902),(1125,1139547609419407541),(1126,96218408665131),(1127,1053908840372248633),(1128,1058448728514674830),(1129,133052987932793),(1130,309519165923712734181814820878),(1131,11806425149669892284448),(1132,1080949679992873053),(1133,14206428078128464511811598),(1134,96719821358681035907727392),(1135,3732416480631746550397719739105311),(1136,10551947470165694996494),(1137,86441775180659589822799886),(1138,1080956830509563958),(1139,11142315338119512449038),(1140,16643448856),(1141,16644980814),(1142,1094477525801844870),(1144,13423141001),(1146,10551974489564368805902),(1149,309514328670813196232205615135),(1150,1139543212648366288),(1151,34154552733070276633559054),(1152,1292559484488826894),(1153,1135009369000501275),(1154,127558516924591),(1155,68311392898444385069744174),(1156,1139547611231568050),(1157,19647258394216945615552526),(1158,851266649557827642),(1159,29319845686869884500361230),(1161,1715924790516776992),(1162,3514721),(1164,309514329630138468605683433504),(1165,4624867290104531573915252033724550),(1166,24181431311148993462222862),(1167,616566981956874076480680198176),(1168,3383643),(1171,3416379),(1172,2580767),(1173,3121499),(1174,76169447916704787734986908),(1175,594245071879327059109264850984),(1176,100617126535338),(1178,16980418780),(1180,16644489294),(1181,3547439),(1182,100617260753046),(1183,3416445),(1184,614054529363309102598229131288),(1185,14315123807345938333762),(1186,16980418748),(1187,16644489246),(1188,8412584596255769239727),(1189,133606032556210),(1190,16309330098),(1191,103366643826827),(1192,1058448728581857446),(1194,136355683762240),(1195,136352328237120),(1197,16644489312),(1198,1085473625686343855),(1199,1139547611231748280),(1200,133606502391978),(1201,19647258394225192422604814),(1202,100617126535310),(1204,3383631),(1205,29319698112943136232964110),(1206,29319698112943135964528654),(1207,3416411),(1208,133606435078322),(1209,1135044010932404336),(1210,1139547611231748312),(1211,2744607),(1212,24181431293125797785845774),(1213,1139543210634641553),(1214,132504440135849),(1215,127556637876399),(1216,100617059385486),(1217,1134992872366907451),(1218,8929061886975671803965),(1219,19647110820264355939139598),(1220,783706608773414958),(1221,85768349671451),(1223,869297544702107818),(1224,16711983288),(1225,132505715417264),(1226,3481969),(1227,1914091971019407408),(1228,16912711773),(1229,133605830877331),(1230,3383659),(1232,19647110820272602746191886),(1234,1099011913835520147),(1235,34156139369260888915304480),(1237,138554371817676),(1238,102816753819802),(1240,309519165813032273038830600224),(1241,2028404384168011861222355525255174),(1243,12885688353),(1244,827035228701664509740657795086),(1245,9150639005139001606187),(1246,13577312604388730871887),(1247,1288114707726852118),(1248,129207784136843),(1249,129207784038539),(1250,1139543212648267957),(1252,3481963),(1253,139104060407989),(1254,96218677321870),(1255,1139544860908855477),(1256,1572897),(1257,3416427),(1259,788222854663643278),(1260,7181434955),(1261,139102985756733),(1262,132506990543049),(1263,1657454966879428688),(1264,869295894494945425),(1265,708177870553815886262413033503),(1267,13577366650333239574576),(1268,76171514204269013838266580),(1269,1589803657770450970),(1270,136903694680169),(1272,1058442130840731787),(1273,9150454358654328406176),(1274,9298280542513307254996),(1275,1094477526070509718),(1276,1094477526070542490),(1277,11806353092076122865689),(1278,29319845722916825407553568),(1279,309517654397557380915957006361),(1280,11806461178467179560985),(1281,136905573990569),(1282,1032515441575152628765896966170),(1283,1135039612953428137),(1284,3579078226246335963158),(1285,104576031414278396255133725),(1286,111230030328147205528698959),(1287,1117024664151597254),(1288,11806479192865420607517),(1289,124806851911818),(1291,13356005721448725102666),(1293,132506319249577),(1294,32342381650910976496230442),(1295,134702725136523),(1296,29319698112917294823981070),(1297,104576695564619044209549341),(1298,10551803340134145040406),(1299,100067437764751),(1301,1099011914909311159),(1302,1990885),(1303,12987052816778924392473),(1304,34155991763780352463994912),(1305,1878069771875745884),(1306,1139544311555596466),(1307,37783211944481459865616416),(1308,37783211944482009621430304),(1309,3894502450994833706587220494114848),(1310,1589839395724034140),(1311,73450914529229594131062918),(1313,1058448728716075162),(1314,9187577560621595115701),(1315,42041764588985551893522224504854986926),(1317,1508768004824694864),(1318,34155991763778151293124625),(1319,85765866643483),(1320,1121528812863414441),(1321,111225344855148633803726895),(1323,1117021362663571612),(1324,127556637876393),(1325,824256049930616982),(1326,136904366031017),(1328,101167352062102),(1329,124257230577833),(1330,136904365760681),(1331,1139547611231781084),(1332,136905574195416),(1334,129758143275051),(1336,96218407903275),(1338,1121529911972389045),(1339,12765561280205473407007),(1340,9298276039463033012434),(1342,3579082724901046706193),(1343,129758144512204),(1345,12323893258702270578760),(1347,10551893412126692425745),(1348,710635920009830720334532567054),(1349,96718234826095207838384153),(1350,101167352135815),(1351,56220363783318729667117082),(1352,1121530462130938039),(1353,1139547609687883957),(1357,1085495067505336465),(1358,136904365695145),(1359,96768768655375),(1361,134702725242923),(1362,614091708813482203124510113942),(1363,24181431311140196295327761),(1366,2974031),(1367,1139540462862344379),(1370,7708226831593123118503808989888592),(1371,1878069771875614780),(1372,1121523865061171369),(1373,29319845722916825407553565),(1374,1950076232918056982),(1375,869295345544593565),(1376,76473745654662473696542925),(1377,1139544860908806301),(1378,10551974491763392094230),(1380,277331515939597768003812868140),(1381,9150675037785049981108),(1382,76171514204269013099806900),(1383,9335151511563212128460),(1385,136903694131257),(1386,34155991687204313848217632),(1387,12765709898993713274909),(1388,12765628834750780792858),(1389,279806791223248859707182989344),(1391,1139516821147566234),(1393,34155991763778153507848224),(1394,1139536064882999453),(1395,9335115476166841434269),(1396,134156727967922),(1398,98832748210268439733944326),(1399,133606502392029),(1401,16644776141),(1404,1139516820409286813),(1405,1558361479949549659),(1406,136349106462736),(1407,102266662355002),(1408,52779712503823),(1409,133606837936329),(1411,29319845686869884500394006),(1412,1099011914909311157),(1413,1089950282312065105),(1414,1058449279075721355),(1415,1711471770639171676),(1416,10588994098295986184221),(1417,1139543212648169673),(1418,1094477526137757862),(1420,9335174030111171870889),(1421,1121502422705299632),(1422,136355684155504),(1424,1139544862318362829),(1425,8929061901822569136274),(1426,136905573728345),(1427,96768768458887),(1428,124826203070194478018682959),(1429,136904500256972),(1431,1121523865061171383),(1432,11806479192865622130720),(1433,1819520227202367528),(1434,11806479192865622065184),(1435,1121530463204597941),(1436,1139547610493149365),(1437,1139547609687875765),(1439,842273746773524627),(1440,57128644878783260614418486),(1442,133606435012778),(1443,2292177233700854658721241505202207),(1445,29231426707906249435325580566021436396928479019040),(1446,842273747780214938),(1447,136903694672041),(1448,117269494144196338226946082),(1449,122407096840658888262115334),(1450,11806208973589042167833),(1451,122105197422654854925770786),(1452,102816485294234),(1453,29319808829438023770046493),(1454,133605831155925),(1456,29319808829436374502596625),(1458,1058449279075868826),(1459,139102986346675),(1460,8633913992245169733770),(1461,1085463728604979342),(1463,127558516859049),(1464,29319845736440270149992480),(1465,129207784259722),(1467,869295345544462493),(1468,1121529913046163637),(1469,96768768688297),(1470,7121294495598012334134),(1471,103366643761299),(1472,85771571437601),(1473,1360178899908419598),(1474,9298212957725321977899),(1475,1089977225179488425),(1476,98416425255046),(1477,8966135548799832473746),(1478,16616688737389691836617105506075492358),(1479,1121530462936334520),(1480,101167352111254),(1481,68915413334122701693993094),(1482,1017922379652120710),(1483,1017924028919562374),(1484,869295344739156113),(1485,869295345141883040),(1486,8633945524040772264110),(1487,1139544860371943580),(1488,15369437304),(1489,11142189231282564939793),(1491,8707800053779794886714),(1492,136905372745894),(1493,9335174031210079281335),(1494,136905574211810),(1495,11585393033590585540658),(1496,9664061455),(1497,13577312602188029493265),(1498,34155733468823776722681870),(1499,100617260753031),(1500,15975236178043704958998),(1501,12987070831177165439005),(1502,12322934001327489499150),(1503,160949132097932079029763121166),(1505,1135039063265132714),(1506,105557411618831),(1507,163425616307353245215308726278),(1508,8929021365024385925136),(1509,133052987932786),(1511,73147133340642768407642226),(1512,68915892971992665942253714),(1513,37783211921949165929889821),(1514,1562793056464879630),(1515,1026919682899566760),(1516,846779546095444138),(1517,12080971806),(1518,105565197238336),(1520,133606435258534),(1521,125356406538407),(1522,101716571013289),(1523,1116978476005138460),(1524,136345952141401),(1525,102265051127866),(1526,10552375305533225426966),(1528,9335174016363987919017),(1529,12322906976431257542726),(1530,12322906976431257542670),(1531,1634859997224173600),(1533,1121502421899878560),(1534,1139547611231781052),(1535,14020088509751536353357),(1536,869297544769216672),(1537,1139544862251368636),(1538,1058470169796796554),(1540,36574175493945280184918033),(1541,96768768532615),(1542,828762948562706598),(1543,136905372827824),(1544,12987016787981905813536),(1545,128655344099471),(1546,8633913992795529748646),(1547,1053944579802652841),(1548,1085492868750647441),(1549,1139516821147680944),(1550,1139544860908757149),(1551,1139547610761617589),(1552,12214755358),(1553,16241836062),(1555,6510092321),(1556,9335174003719671251113),(1557,279806791223248854758038175773),(1558,138544975421470),(1559,1135044011536949417),(1560,10469777441),(1561,15200626076827052007456),(1562,9298212923638247186507),(1563,1103483076057931942),(1564,1135039612953567401),(1565,8929061902373466046630),(1566,11585257889863274291250),(1567,1085473625149415454),(1568,132506789003294),(1570,106115153797167),(1571,76171514199766513588027566),(1573,1022416083272196263),(1574,6936818041062713122950),(1575,1080963972637270070),(1576,100059182391311),(1577,12987016787981637378080),(1578,9335156008563756302517),(1579,1139516820879220912),(1580,1134986279256858705),(1581,1053944579198673062),(1582,837755296490446875),(1583,68915893008023661917364392),(1584,16913244361),(1585,129204697235594),(1586,1925349),(1587,869296445190422574),(1588,16175112368),(1589,103916131229846),(1591,8965982411568625025088),(1592,792729752087707787),(1593,9150666048727602815144),(1594,16643940376),(1595,1121523863249158325),(1596,79172421288017),(1597,1121523862846480534),(1598,101167352135855),(1599,1094475876803190959),(1600,13355924648408021327914),(1601,616568195125877223662843969680),(1602,68915893012529460567990440),(1603,103366643605651),(1604,10552240204141474078742),(1607,15235186856),(1608,1026923531660058792),(1609,8412557571358463311915),(1610,1089950282312196177),(1611,869298094524981417),(1612,1121502422705234089),(1613,500184299868763656465291255862),(1614,1058449279075877039),(1615,124257096310953),(1616,8670811983992216232071),(1618,1094478076094898346),(1619,1094477526137757831),(1620,8412557571909225865351),(1621,37783101309046414865981457),(1622,15570616455),(1623,15680241428791619756111),(1624,101167352135827),(1625,1026923531727200406),(1626,16712081559),(1627,114856808354456190638047292),(1628,109416420453971355838570524),(1629,1139547607406141609),(1630,16643940382),(1631,16308322334),(1632,1022419932166873258),(1633,136904432885943),(1634,76472970648196653763477643),(1636,125356406562984),(1637,9298276039463166967976),(1638,12080971854),(1639,828762948898177171),(1640,100067639099507),(1641,10552240204141474078734),(1642,136905574195384),(1643,1139516821147631786),(1644,1139544861982597307),(1645,75264524619586471466631350),(1648,15570616471),(1649,12214755424),(1650,12080971872),(1651,15168118953),(1652,16644980918),(1653,16643940448),(1654,16644980832),(1655,85768014356507),(1656,6862891406993494630427),(1657,100953939833753197487767566),(1658,2170445636063934492872013892542489),(1659,264946673646399610962649014289),(1660,1139516820879220896),(1663,12322780866295170981919),(1664,1139544311555645621),(1665,11806425149670160719904),(1667,11806208974138932191257),(1668,136903694753961),(1669,1121528811319918761),(1671,23878056036510077672480790),(1672,122408351372412926619615298),(1673,11806461196059701379097),(1674,123315045737123898500644930),(1675,6863017558368784269427),(1677,224305204486150),(1678,21763284487978060213207046),(1679,1418650926796947470),(1680,1121529912375124149),(1681,12765583798204147130397),(1682,1139547611097555120),(1683,1139547611231649980),(1686,109420847483397865002721327),(1687,1121502422235349149),(1688,14020088509750865256508),(1689,9335137999114659856584),(1690,1360184397399375886),(1691,950361788171845811),(1692,1139543212648169648),(1696,794830952076878642830650073119),(1699,101167352119471),(1700,139104060121269),(1701,13577312602189237706800),(1703,132504641470609),(1704,1080992561818869838),(1705,103916131229862),(1706,86441553765684210439553055),(1707,1032515441575152628214060523546),(1708,8929061902373466005673),(1711,134156727967954),(1712,9298280541960329830545),(1713,3579078221848289452046),(1714,1103515514939269286),(1715,9187573055920308379814),(1716,9298280518319621505136),(1717,1121524412534620214),(1718,12322861933837510909966),(1720,995398333932773533),(1721,702640713217318928),(1722,1121528812326428817),(1723,10551893420373096783894),(1724,824254950418817166),(1725,16644874355),(1726,824254950418858126),(1727,6936818045460759527558),(1728,8892357563211104788625),(1729,127555698352294),(1730,136128068075627420567365118791552516448262),(1731,1139540460647669941),(1732,15369650290),(1733,9335137998015147966632),(1735,1026921882392625320),(1736,1139536614034866332),(1737,16980418716),(1739,279807093454708262015361998880),(1740,1134986277444886544),(1741,9298239962829606625341),(1742,1080949679992332315),(1743,279803768724178326555694850080),(1746,1026923531458642076),(1747,70424098393610353373347857),(1749,1085497268139008167),(1750,6491118844266153468700924303376398),(1751,136351656935452),(1752,136905372663992),(1753,136904567161014),(1754,8966171565502290632878),(1755,10470252679),(1756,20771215915288153484462613428554760226),(1757,8928926761944420720733),(1758,9335079425928473149594),(1759,12483518599),(1760,8670811988390934077609),(1761,23878388113937700028153887),(1762,101167352119342),(1763,6936818046012461826194),(1764,122108185952827929656680482),(1765,133606502391883),(1766,1117024664285888729),(1769,131953476305008),(1771,1135035756072149085),(1773,1121529913448792245),(1775,864776896872423488),(1776,1139547611097333965),(1777,104576031436796394391986205),(1779,1089996466364514472),(1781,10551803340134145040398),(1782,12987070831177367224352),(1785,702614320642777113),(1786,136349911556124),(1788,1414224295265525786),(1789,16644489306),(1790,102258474082319),(1791,9335169500120178032760),(1792,9335151511563211907253),(1794,91282533294843413626478606),(1795,8855491099955487432747),(1796,11584825526706189361181),(1797,138555109589116),(1798,579412158749395354220035964975),(1799,1080963428250927248),(1801,11585118260681968443421),(1802,106115154436265),(1803,136351925583930),(1805,9335147007963584495797),(1807,846779546229506194),(1809,105559626096671),(1811,2312459641490674747247342876098591),(1813,102816686727315),(1814,564557484327566339441213956264),(1815,8412584595156324769967),(1816,1085468127255666827),(1817,133603012305043),(1818,132505111232681),(1819,136345952133198),(1820,12885696545),(1821,100949475383920686996774982),(1822,299615645240530850851462701088),(1823,139104530112690),(1824,12885540897),(1827,824255500577489065),(1828,125906967076897),(1829,1032515439619671655611617468447),(1830,8412548562510410989710),(1832,1089995367121346729),(1833,1053900590612209687),(1834,9298276005923229507643),(1835,12766281934764289785882),(1840,16644874295),(1841,136355146809450),(1842,12765561280206010277919),(1843,27808651527885493341773846),(1848,86441775126610894857117713),(1856,386269634417324117662334672943),(1857,85767947296801),(1858,37782326473734976247775261),(1859,309517351981630540618521763869),(1864,1121529914053034165),(1865,136344676868153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1967033 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb44f982711b69 0x22ba053c341014e 0x1fc086840502c6 0x23b472683970636) (w 0x14bc10681ed09b2 0x306c5ec84ab060a 0x27cc0b4894504de 0x189c4b48a570682)) (q (w 0x6343c186bf0d66 0x24e44f9895b02d2 0xd0424080a71c36 0x29e0168149037e) (w 0x251405382b115c9 0xb40a481bf0682 0x332413b8992860b 0x2b7c1478563148e))) (q (q (w 0xd044a281431ae2 0x36d44f9431f8db6 0x29c5728305063e 0x5240df8341128a) (w 0xb9c2314305805a 0x157c158839d1b9a 0xcdc4f98d710ac2 0x29c57283051c36)) (q (w 0x5240df8341128a 0x142466c40a7805a 0x79c05342b18abe 0xa3c13486fc85cf) (w 0x25141078cd717b2 0x14246a443058682 0xdac4f9831f9a02 0xcde1a08cd71ae2)))) (q (q (q (w 0x11741e281f1007d 0x29fc2e4856508a2 0x2b7c21180990562 0xe7c02481430316) (w 0xa3c47686fd13e6 0x2514572849b066e 0xc141a08b0d02a2 0x5240df80a705ce)) (q (w 0x5b43c8403f805a 0x1dc4435886d0e5a 0x1114071404990b2 0x27f41e188248133) (w 0x12432a8b810b1e 0x1bd40fc85310172 0x13c4501895f08ca 0x10f40c780450af2))) (q (q (w 0x36944568a0308aa 0x173c1a283f107f2 0x2645cf849f0646 0x5246c985790902) (w 0x242204cc02d007e 0x79c04c40a788a2 0x167c6db80f48133 0x2b7c5bf8b9f0882)) (q (w 0x18cc50182ff1992 0x33644a283f71656 0x15e40a480990682 0x62204cc02d007e) (w 0x126c2bc8347128a 0x2641a3894515ca 0xfe0168149007e 0x1acc60880951031))))) (q (q (q (q (w 0x51450580451242 0x203440b87870182 0x204440487670306 0xc407803f0902) (w 0x92c04886d28133 0x12d402285150382 0x2544ee84d91a9e 0x107c1ce86db09d6)) (q (w 0x205c3c38a7d0e46 0x23c57640959022 0x2a0c56c8479011a 0x1acc4b48921177a) (w 0x25440c840f1822 0x202c3d4878702fa 0x204440b83cb1012 0x203404c8ae50746))) (q (q (w 0xc2408815101e 0x11e204ac03f005a 0x329204cc3cb17aa 0x3692036c15d00da) (w 0xfc42a284ed1b0e 0x284c46440c187ee 0x74c12089f708c2 0x4c2e6854281c7)) (q (w 0x2a920a1c295129e 0x3c40994145852a 0x361c0a1846f028a 0x1e846c984cf01c6) (w 0x304063849f07ee 0x31c0168d93093e 0x85a060c03f012a 0x1464652806d176e)))) (q (q (q (w 0x25414a80c1068e 0x79c060c03f005a 0x1f2426e89a681c7 0x2c0c45c85151032) (w 0x2044406839d15de 0x5f40718ae50006 0x205440488110f0e 0x38e060802d0006)) (q (w 0x27dc0e5831f060d 0x146465280f3194e 0x30407181e7068e 0x2ea060c03f005a) (w 0x24846f18767069a 0x1f240bb84ad0d66 0x29f402287230e8e 0xf2c408878700a2))) (q (q (w 0x38e40683590902 0x203c07183c1102d 0xc01f80c1005a 0x4cc0a882cc8267) (w 0x205c4088051008a 0xd64001880f01c6 0x38e01f80c1005a 0x2cfc269847108c5)) (q (w 0xee41de80f11336 0x31c14a8b9f0f42 0x35c403e40c78682 0xa5401680c1018e) (w 0x2bfa03ec03f01c6 0x2b9459584f709c6 0xf0440a85790936 0x1f401f8003012a)))))) (q (q (q (q (q (w 0x169c6474095805a 0x133c0d0806d068a 0x15e445084311756 0x11470a8afe80db) (w 0xfdc5fe8c450696 0x2545488b2b1022 0x1f42bc806d102a 0xe001802d007e)) (q (w 0xb62cb8599112d 0xb845db80f10339 0x13e027879c807f 0x15bc64886e505b9) (w 0x67c019824880db 0x74203ec29305b2 0x7cc5e540338066 0x3061228044812b))) (q (q (w 0x1baa063c4f51571 0x2b3406340e385fe 0x172c0dc84f50602 0x4ce49a84a8818f) (w 0x50e1b482b500b9 0x280a0a2c48b1d09 0x3a043c341498af6 0x5463c6878f0f2e)) (q (w 0x203440b867b0ecd 0xbfc5eb416d901e 0x22c467841898602 0x21c0b2418f82c2) (w 0x14ec11486ae8343 0x45443141bf8a7a 0x3ac429840f160e 0x21bc61187790eb2)))) (q (q (q (w 0x7460b482c70316 0x79e26e81c109b1 0x95c46b8643130d 0x85e04882571b86) (w 0x14f41678bb90dd9 0x1cd464a82590c96 0x21ba120c8530122 0x12244314245881e)) (q (w 0xb3619c85c48563 0x16142348db91131 0xe5425788bd14d2 0x341c1f984091656) (w 0x1acc6a78c0f0a9a 0x13a412582510cda 0x22444c38735114e 0x85c04887431aee))) (q (q (w 0x1f1c420887d10fe 0xb940758853005a 0xb9e437875902ea 0x12e4181850917c9) (w 0x29a46d88cdb0b12 0x15341f98b2b072a 0x13a42598273181e 0x1141ac802d10fe)) (q (w 0xc161638c2305ce 0x37409e81590ef1 0x184468381070646 0xfd408686bf0cee) (w 0x2cac45288bf0962 0x3ac016887f08ca 0x3763ac817505ca 0x17a402380df0209))))) (q (q (q (q (w 0x11a434285fb0f46 0x22f4046808f08ce 0x229c307891511ea 0x3ac33686710cea) (w 0x984207817505ca 0x119c234868481bf 0xabc05e89b2827b 0x23d4083808d011e)) (q (w 0x12c435f86270c22 0x297218fc0eb117e 0xa746f3820f0972 0x1e8c15083251036) (w 0xc8c18f8465027a 0x97413080df1a0e 0x1f1c420887d10fe 0x1d640ba82e5005a))) (q (q (w 0x103c16382e7008a 0xcde1ec885310de 0x17a42de811f092d 0x11a409e89e9021e) (w 0x304445e846508ce 0x1374453891502c2 0x234047866d0cea 0xcdc4c3836315aa)) (q (w 0x21f443f838f07b2 0x3ac01687c71082 0x103c3ac817505ca 0x2cca087c85310de) (w 0x11a4181868303b6 0x22f415f83e508ce 0x16ec2da853b1822 0x19d426e8995122a)))) (q (q (q (w 0xd641b18ad50ce6 0x379a19bc40f02ea 0xa7410784b9153a 0xc8c15083251036) (w 0x37c09e8d070f46 0xcdc17380450f8e 0x21bc43f810f1656 0x165c429875905ca)) (q (w 0x21f442082c7005a 0x3274598881a81bf 0xe741ca85851132 0x297421e8a030972) (w 0x21fc595875905ca 0xf744de4367805a 0x1ae44b489951506 0x2a0a1cfc40f0d66))) (q (q (w 0x30441ed83e51496 0x1a2c36784e7073e 0xd9c6f3439f881e 0xb9c0228d070646) (w 0xe7c3d182a10496 0xcdc3e3817504c2 0x21bc448887f1656 0x165c429875905ca)) (q (w 0x21f442082c7005a 0x11c05e810486cf 0x584046808f0bd2 0x19c4453860f11ea) (w 0xe7c2fd83670cda 0x3ac3e3846901be 0x2cac19b826102ea 0xb94437887f021e))))))) (q (q (q (q (q (q (w 0xb42cb88530eb2 0x224443e8841058e 0x1afc33b8d06817b 0x98405e84b1063e) (w 0x43c595833704ba 0x2741828891081e 0x1f1c420887d10fe 0xb944298597005a)) (q (w 0x308c437875902ea 0xafc18140bd858e 0x29a46d8843d01bf 0x153420280dd072e) (w 0x188c12584e90d2a 0x6640d089871122 0x2f439a8b0b010e 0x5d443782e7008a))) (q (q (w 0x214c016835905ca 0x1d641638c2301d6 0x12bc2438862817b 0x21bc44c88530822) (w 0x5cc0b288a70d66 0x1d640758853010e 0x2cac0718de681bb 0x2a6c6a7841d072a)) (q (w 0x31c06e873504f6 0xb443f84e90b96 0x36ec0e840c7858e 0x6241b740dd8316) (w 0x244087c0451792 0x16e2173c83110fe 0x379c17f80e30d6e 0xb1c0168d0910fe)))) (q (q (q (w 0x37443740e39062 0x31c448889901c6 0xb1c61180bd1062 0xac43bc40dd8e6a) (w 0x62c0e8886f01c7 0x2f441880c71122 0x227a182c2c71846 0x93c27389bd09fa)) (q (w 0x43c68788db04a6 0x1b74344839b0052 0x11a4341862b0d9a 0x304425883db08ce) (w 0x1a5435984050806 0x5dc31188a7132a 0x914173886f11ea 0x21fc06e85bd060a))) (q (q (w 0x165c016884110fa 0x22443ac80eb10a6 0x308c05e8831018e 0x74206ec735058e) (w 0x23d4173818b01c6 0x103c25886bf0c4e 0x374232886f02ee 0x1d64429802d0e6a)) (q (w 0x2f441880c71122 0x1d206ec2c71846 0x7405280a104be 0x180c344839b0002) (w 0x11a41ed86850c56 0x12c4608813b08ce 0x210443e886f031a 0x38e209809d0eb2))))) (q (q (q (q (w 0xac43bc8d2f1bcd 0x10f443780e31822 0x1acc302802d10fe 0x10141cb8403114e) (w 0x5cc0b286230d2a 0x104c043875901d6 0x20c4063889101ba 0x214c1638c23017a)) (q (w 0x9040f38d0e805b 0xe5c01687e904b2 0x5943118695080a 0x274043841302e6) (w 0x20c4063889101ba 0x308c0758853017a 0xb42016c759058e 0x58419a8233018a))) (q (q (w 0x196c6838b3106c6 0xb9407586770c4e 0x3164548b30817b 0x92c6e240c791c2) (w 0xd84681835f05c6 0x38e07281a081bb 0x43e17b8c370b71 0x70431380e305bd)) (q (w 0x2445d9864b0dda 0x7461f3840481c7 0x7cc5318dc10971 0x74c5c882e11922) (w 0x9061458cb083cf 0x200c62282571061 0x1a72122c86f005a 0x43c61d424f886a)))) (q (q (q (w 0x12bc1f2853a84a7 0x97e20a86b30dc6 0x1e6c158c09110a5 0x8a44f6853885cf) (w 0xb8c17582ef0366 0x97c46b8d030d06 0x210443e866d0dc6 0x200c62288310f8e)) (q (w 0x265a12fc86f005a 0x250c33981e3082a 0x1642ee83630d92 0x8dc07380e901fe) (w 0xb9c0b2823902c6 0x1d6412f88a71176 0x1f1c420887d0b3a 0x3114418817d08ca))) (q (q (w 0x21bc3cd802d1006 0x225c235875884bf 0x97e437825f05cf 0x1012182c2e710dd) (w 0x161c5e5431f8122 0xbbc3e285b91132 0x21f41b1836105c6 0x43464943378f8e)) (q (w 0x238c0b182371036 0x5f443f88a71176 0xb44018c451062 0x1214257436790de) (w 0xcdc342839f8816 0x2441b3866d0d66 0x29443ac885310c6 0x5f412f8891060a)))))) (q (q (q (q (q (w 0x210443e8c451062 0x1194437802d1006 0x38bc129425f8f36 0x369c2db425383a6) (w 0x30ec3f082b902d2 0xb6c1258bc91292 0x21fc0e98d471c5e 0xbec4378c45008a)) (q (w 0x119401688031062 0x11443f8252866f 0x20c417d886f188a 0x94e19b802d1006) (w 0x2f2440d830516c1 0x11443f8d471c5e 0x218c429886f188a 0xb440188310f36))) (q (q (w 0xbd45e5425384a6 0x11470a8253060b 0xb44018831188a 0xc146a3425390de) (w 0x94c44882711c2a 0xb44018c45008a 0x1a82129c83110de 0x40c258430581e2)) (q (w 0x66430286b3014a 0x214c31188a704c6 0x24c0b287351616 0xcde129886f00fe) (w 0x2ef21b3c4590b75 0x351c40143a392ee 0x3cc18243b9805a 0x26c42ec8898860b)))) (q (q (q (w 0x206c518840f0902 0x22442848d530572 0x13a425c800f1922 0x25fc21e84db09ba) (w 0xb6c5c4803b0066 0xb4401887f03a6 0x1e6c0be83b90496 0xee429886f04a6)) (q (w 0x13a46d8845912fd 0xef622c810e8773 0x84414f84b909b6 0x224419b8981041a) (w 0x5f40e982db0772 0x4443782530f36 0x200c072803b0eb2 0xb44018b91005a))) (q (q (w 0xa7e30c83628077 0x2f2a19bc0e70bd1 0x200c01d82fd05ee 0x7cc6ac403b805a) (w 0x1d6417889868773 0x2e44072879b1c72 0x225c129835910de 0x90c125898100fe)) (q (w 0xb4401803b03a6 0x1e6c71c89868783 0x94c1ac886f01ca 0x7cc1598bca8787) (w 0xf0417183c305c2 0x2604121807f0496 0xf06016880303a6 0x102420785491121))))) (q (q (q (q (w 0x11ac28484b110a6 0x298c0fd87590972 0x21bc33a89151796 0xb841598095112e) (w 0x200c01d81d305be 0x226204ac3c1005a 0x14241ce8b3115ce 0x12e44bf881b130a)) (q (w 0x21fc53181fb03ce 0x2541af83230782 0x200c0e982df05c6 0xacc5e58253005a) (w 0x200c0e982df05c2 0x5f43cd4095805a 0x94c437809503cf 0x21c1398734812b))) (q (q (w 0xbc44c38c7310a6 0x38e41dc84b90496 0x844034879b0eb2 0x2540728305041a) (w 0xec44b81d30782 0xd64437802d1006 0x30dc66a403b84a6 0x79c437409585ee)) (q (w 0xbbc3ac430584a6 0x11a4233825e8783 0x97e01d87e910de 0x1e6c01d82b10fd1) (w 0xf76233862c878b 0x12bc1ed846b08d2 0xf721edc4030962 0xabc5ab43dd88d6)))) (q (q (q (w 0xbc468983c3020e 0x1fa412987c70c5e 0x19b4310860f0076 0xf6c206840b07ba) (w 0x188c34a88a70d66 0xf143cd80e502ca 0x21bc3ac8853060a 0x41e43e8841005a)) (q (w 0x1a0c1e1c48310c5 0x102c1ee84ad020e 0x21f442983db081a 0xb43ac886f1082) (w 0x229c35986230d2a 0xc1407283c502ca 0x77c5c641078f36 0x8dc05f8059004a))) (q (q (w 0x24ec0b281630472 0xac40efc2a90c4e 0x210443e836306c2 0xec3f482530f8e) (w 0x21bc25886bf0cee 0x42c1d580468563 0x3bc175835f055e 0x242fc8b510c1a)) (q (w 0x2fc013805b0bba 0x35dc18f840302c6 0x95412888530122 0x189c30889690562) (w 0x12c435f86b30cee 0xb43e3884110fa 0xec3f4825310de 0x120c5fb8502804f)))))))) (q (q (q (q (q (q (q (w 0x1b7c34283cb0a46 0x102c20685e90ca6 0x11c0918862808f 0x222c100823b004a) (w 0x206c44c8d39063a 0x21f419283350666 0x14d443787c71082 0x92c04880270812)) (q (w 0x24ec0868253049a 0x1fa43138d77017e 0x8ea023c3230076 0x2442f38059038a) (w 0x189c6bb80bf1276 0x3a43ac405b8c6a 0x11c5ab8b5100b6 0x1f1c420887d06be))) (q (q (w 0x35dc1298251005a 0x214c01d87e90c4e 0x16e68a85a2808f 0x22642a58d4f1a65) (w 0x210443e887f00b6 0x8ea02dc25310de 0x3a42f380590e3a 0x1974219805b05e6)) (q (w 0x2d5c2f585f70d06 0x200c3e3884110fa 0x9441258107005a 0x2fc01d87e9049a) (w 0x16e129835b05c6 0x11c02d82eb0eb1 0x94c49d86271aee 0x1fa40488b0b0812)))) (q (q (q (w 0x214c205840d0076 0x12a023c86f004e 0x1a0c6e4405b8496 0xe5427684331796) (w 0x152c6a7854d0a56 0x225c5a5889901df 0x11c35f84ad00b6 0x1f1c420887d10fe)) (q (w 0x102401d87e904a6 0x214c205840d1616 0x11e125886f004e 0x210443e887f01dd) (w 0xec3f482530f8e 0x15cc272405b8496 0x34442f586cd05da 0x225c02d88991a2a))) (q (q (w 0x21bc3e3884110fa 0x1fa412682510a6a 0x12b402582530076 0x19d4380891500b7) (w 0x2c2c20480470ce2 0x9c429840b081a 0x16a023c24b10de 0x188445387010d66)) (q (w 0x1024125804702c6 0xec3f480911616 0x9c429840b081a 0x34b4333404790de) (w 0x21bc2f586c7091e 0x77c36c82a90b7a 0x1fa4129836306c2 0x21f442087c70076))))) (q (q (q (q (w 0x3be1e0825280b7 0x16c1938cb31035 0xd8c1b082e301de 0x94c016880310fe) (w 0xec3f48091020e 0x123c241812c80b7 0x242f486150d0a 0x239c05f802500b2)) (q (w 0x35dc0b18239046e 0x16c33688a71176 0x210443e85251116 0x1fa4048886f0f8e) (w 0x17a202dc5150076 0x8dc05f802500b2 0x22ec6bb81630472 0x1f1202cc091114e))) (q (q (w 0xd8c1b080ef8782 0x226468a80590cda 0x1f1c420887d00b6 0x103401d87e904a6) (w 0x21bc01388530816 0x21f4077405b808e 0x94c1b183610f8e 0xc8c2eb88991a2a)) (q (w 0x21bc420887d06c2 0x1a12077c48104a6 0x3bc33680590786 0x1f1c420887d00b6) (w 0x102c206803b0fd2 0x11c437802710a6 0x19dc0ef8362804f 0x9c25689fd0d7e)))) (q (q (q (w 0x21f44298091008e 0x94c43787c71082 0x9e3cd803b0fd2 0xb9a023c25f0eb1) (w 0x21bc023824b0096 0x1f1448f4059804e 0x11ac24388970c62 0x1f1c43e875910c6)) (q (w 0x11c128886f005a 0x94c01d87e9004e 0xb9c2c28a6880b7 0x1194437805b1132) (w 0x11c12a87351832 0x94c01d87e9004e 0x1792013c87f00b2 0xaa40f482290b36))) (q (q (w 0x26541b183610a76 0x12c435f86b90cee 0xb43e3887d15c6 0x2244122825310de) (w 0xb601d87e9004e 0x214a02cc1e90d5d 0x21bc016805b881e 0x38f2016c0271122)) (q (w 0x94c437802d00b6 0xec3f480271122 0x1fa41228046805b 0x9c448802d0076) (w 0xd8c0ef8360804f 0x24ec6d6402d8cee 0x79c013403b8cee 0x143a013c86f04a6)))))) (q (q (q (q (q (w 0x44638404787e6 0x3be10789cc80b7 0x11e2083c40f12d9 0x7fc511410b890e) (w 0x77e07987ae825b 0x136a0f3c4b51439 0x14441341ff83a6 0x1ae44ca8204848b)) (q (w 0x16dc23284dd095a 0xaec2ea425f8b72 0xb9e2c385b90563 0x112176c3bf0f39) (w 0x3c5c942f38472 0x33dc3c843058026 0xc42192c72d10d6 0xba2199c2290442))) (q (q (w 0x2c6425c42e98876 0xd6e27a897514ba 0xeae09287c111c1 0x203a1e0c07f16d1) (w 0x22aa1e1cc89031e 0x209c3fc874f1316 0x142c1f48a7e878b 0xf760ba88aa87b7)) (q (w 0xbf41f2c1c71819 0x1c4c2e1814c87cf 0xfc642b8d510db2 0xfd616082b50ad1) (w 0xda21fcc2f9192d 0xcf420ac3f91c5a 0xf2c53e441f837a 0x11065f5816c8877)))) (q (q (q (w 0x1e643c78c2b0f2d 0x1d7c3c687870f22 0x46c12b8660888b 0x208c4288847109e) (w 0x16da224c76d101a 0x114e0f981eb1aca 0x8d2237c2bb18ed 0x19dc49d83630592)) (q (w 0x261c16789a08593 0x111a238c0911b86 0x257c196831b08a6 0xd8c1b082e30646) (w 0xcb416589be865b 0x13a433b862706c6 0x122e17f8dda865b 0x12362438a3d1bd9))) (q (q (w 0x37e2da80df0b75 0x11f220cc419095d 0x161c601448f8912 0x151c4c98d32892f) (w 0x25d42b481f3087e 0x10fe2bc84f512be 0x123a24cc8dd1049 0x12ec5b9448f8236)) (q (w 0x127e7078368893b 0x4c609781310d61 0x12a60e989f71639 0x374a259c5ff1301) (w 0xa245c884a905fa 0x1a2254c1d305c2 0xfc5f244c183e6 0x12a416b82d50982))))) (q (q (q (q (w 0x24c14044c19ba6 0x834267c0690492 0xfc37244e18372 0xb5c26082f509c2) (w 0xb6c16bc4a905aa 0xa5458e44c183a6 0x19c03e44c18982 0x1ac203ec2d90492)) (q (w 0x10f2270c0f101e6 0x13042548b4f08b2 0xb5c16d887b1922 0x3a0c41242d783a6) (w 0x1dbc53b87668953 0x12a424c44c18ebe 0x49440c4499901e 0x388c41344a990c2))) (q (q (w 0x8d612b823489cb 0x384a275cb11013d 0x321462f44f39252 0x107e17a841e89ef) (w 0x13f670981131a3d 0x20f209bc1371661 0x14061b9837709fe 0x142668185ef14a5)) (q (w 0x23f2288c0eb1579 0x247228ccd3903ee 0xb945df45238402 0xf5603583d48a63) (w 0x1bf22a1c71f095d 0xb544c88289169e 0xb544c88c908a93 0x13c422c84d885ab)))) (q (q (q (w 0xb5616c854905aa 0x13920eec1dd10c1 0x95c4f342d982ea 0x11e1f4804688b3) (w 0x136a1f4c4570b71 0x30b43c844e588c2 0x35dc4bb8cfe8a93 0x15ee72488688ae7)) (q (w 0x16262c78c7910d9 0x1e243cf85490d01 0x166e3cc878d0f22 0x135a2cfc2131785) (w 0x1bf426385a58992 0x330c2d286fc8b4f 0xb5414482df05fa 0xb4c4c88cb28b4b))) (q (q (w 0x32ca2d2c2d50b4a 0xb5414486fd05fa 0x16be6228cec8b57 0xa542d745c3808a) (w 0x10546bd8bce8b5f 0xa4c14a85af008a 0x172149c3690512 0x391a02ecbcb0b2a)) (q (w 0xa2414a805d04d2 0xa5414983150b86 0xa4e107850c80bb 0xa2414a8acb00b9) (w 0xbec5d085aa80bb 0x363a02ec05d0b3a 0x6da20ac41f038e 0xcf45ce8213190e))))))) (q (q (q (q (q (q (w 0x2e8420a8d8f131e 0x2a340e682fb0b3a 0xbec02e80d305ba 0x1eec6228988883f) (w 0x2a3416e894f190e 0x7346c745ab80ba 0xb6c20a85ab067a 0x28ac469441580ba)) (q (w 0x6f426684c70b57 0x107c20a88830376 0x13342d58882882b 0xbe417a841f098e) (w 0xd9418c441f882a 0xbe417a84f71992 0x33946228c6689ef 0x13dc17cc2f905ea))) (q (q (w 0x17620a805d083e 0x174c6a482b918f9 0x1054001858c882b 0x363a20ac5d30bae) (w 0x364c1b2cbd706ca 0x10541a6834b1c2a 0xd2c70a8364882b 0x30243a043658996)) (q (w 0x9c41378dd3002e 0x150a20fcbd70496 0x92c0b485150b1e 0x257467c8c5704de) (w 0x2d9c240841506ca 0x243a27bc2f505b6 0x13844f8807f0b1e 0x9bc0b484f70f32)))) (q (q (q (w 0x33e416f80e518ae 0xd944ae82b91c02 0xb6c5b38481082a 0x132c20f81d305ea) (w 0x10541b283f90a2a 0x3940b0879c86cb 0x1afc3138b9102d2 0x9bc44987370832)) (q (w 0xbd462b816912ba 0xd941fc86c119f2 0x106670a8dfe882b 0x10542408b6718f9) (w 0x10641fc86c105ea 0x4943ce43f986ca 0xd9402e881d07f2 0x1b021b2c36510ca))) (q (q (w 0x21521fccb771736 0x1cdc3ce81250c12 0x121c1fc81690316 0x226c02e881d10ca) (w 0x155414243f986ca 0x2d6c51c80c9086e 0xe7a142c331090e 0x225c1278a050d6a)) (q (w 0x121c44080c90dee 0x326141811b0662 0x186c09f80f90eb5 0x46c6918e670d5a) (w 0x11a4064885481f3 0x1e7402780f90eb6 0x1dec44d8331090e 0x27aa064c05d103a))))) (q (q (q (q (w 0xb1c0648bbb050a 0x1dec08d889b0662 0x1d6a064c05d103a 0xfe43bd80c902fe) (w 0x31ca064c36510ca 0x30c45bb8181191e 0x3e602281691736 0x2f6c09286091999)) (q (w 0x1fc4b24181802e 0x2f6c0c088e104de 0x11ac25686bf0c4e 0x2bfc3e884870e82) (w 0x31fc12941819c2a 0x94e17a83590b2a 0x322142c26f1a8d 0x32407c818104a6))) (q (q (w 0x32602e804506ca 0x12bc42b840f1129 0x31f20c0c5c501f3 0x385467282f5056a) (w 0xfe6458885884a7 0x1ac272850f0971 0x80412480331712 0x249c42c81250626)) (q (w 0x3943c883f90c3e 0x74c63e8b910506 0x94c1b5816918fe 0x204470a8ce505ea) (w 0x13744bf424980ba 0x3392129cc790a6e 0x10561388e31157e 0x1eec20a825310d9)))) (q (q (q (w 0x3c423080f3031a 0x188c4ca82490a2a 0x1e440b480e507f2 0x31ca124c05d1022) (w 0x43c4f8828d0972 0x94e17a81d318fa 0x339417a82850491 0x25241b542499c2a)) (q (w 0xbd4434828586de 0x2e421fcce1519ca 0x339417a83f90492 0xbd45c842499c2a) (w 0x1056243843a87f3 0x19c630805f02b1 0x6dc1b284f904a6 0x115c079897f021e))) (q (q (w 0x9bc15b818d08c2 0x31f44a48ccf04e2 0x9241fc81d31a8e 0xa1417a81bd0372) (w 0x363a02fc1bd05ea 0x167417d8ba11c2a 0x32470a87b880cf 0x17c124822d00ce)) (q (w 0x363c22b8b4e80bf 0x298417d859d1742 0xbec2ce8ba11b1e 0x3266aa884880cf) (w 0x1ca124cc450f21 0x30f2129c1691732 0x187c16d89270506 0x212442c82a3039a)))))) (q (q (q (q (q (w 0x9d44f083690646 0x339412982f91022 0x17c02e8045188a 0xc9426e8be0850b) (w 0x31e442c81cd01c6 0x21c42ca886f1092 0x94c142889d0e5a 0x204443682f919ca)) (q (w 0x1140338249188a 0x286a071c05d00be 0x21ac6728b870976 0x165442488591c4e) (w 0xb1c4088871032a 0x17c02280670492 0x11462280e300ba 0x311402240e380be))) (q (q (w 0x20441928858832b 0x5a4125827b032a 0x94e0228cf918ae 0x2dda0cac05f0329) (w 0x2a243b880c902d2 0x80c4ec8091028a 0x216443588731092 0x1140ca88110f22)) (q (w 0x38c17a805f00ba 0x212474387708193 0x204442c886b10e6 0x94c06441459332) (w 0x326071805f00ba 0x3352129cc450b05 0x6542c18ced05ea 0x2ba2142c05f01c6)))) (q (q (q (w 0x6542c18285051a 0x32606480e300be 0x1ddc3cc809103b9 0x58a0cac851112a) (w 0x10120cbc125032e 0x26b466441dd8826 0xea429b428583da 0x6241b442f9874a)) (q (w 0x71c62d4189990a 0x13cc51241c797ae 0x2ddc0c5849e864b 0x21221b2c2f50692) (w 0xe9602f8045188a 0x34c1fcc2d505bd 0x323c4a5441385f6 0x7b414a89f9050a))) (q (q (w 0x355c3cf42858576 0x229c0b1878f0ebe 0x187a20cc66d0cde 0x209441a81631aae) (w 0x10641af87890ed2 0xb84142815c8833 0x22320aec29505ba 0xfe416d4285919e)) (q (w 0x72e0e582fd07f3 0x332220fce530ffd 0x5d4298449f8996 0x13de1808d0a89e7) (w 0x182227cc5191b15 0xc5c03e451982f6 0x14c61ac8a3a80fb 0x2f2229c4ed08a5))))) (q (q (q (q (w 0x8411a40bd82ea 0x5d60bc81988043 0xe620bcc1bb087d 0xdc6b44199890e) (w 0x12ac39c824704c6 0x111a01bc24b03aa 0xd14647439989d2 0x17541fb8bfc868b)) (q (w 0x13c42778345072a 0xe8c0b243458af2 0x10fe1258a9e8747 0xd161a285f512bd) (w 0xd2c02282530ba9 0x334a129c0e300be 0x5ac1468a050c3e 0xcc41248ced0122))) (q (q (w 0x21cc40888590236 0x31144cc87710e9e 0x38c02f804506ca 0x94c1d280c900ba) (w 0x13740e08d8282d7 0x265432385390472 0x1e440488deb0c46 0x174c0b4824b0a2a)) (q (w 0xbd41a58cf918ae 0x21b41b28771074a 0x311440880e30b06 0x92602e805f008a) (w 0x38c02f83650942 0x236a0b5c0c902d6 0x3940b242538406 0x59e480816685eb)))) (q (q (q (w 0xcc66318c650025 0x2e8a1a5c2c11521 0x19a223c72d113a 0x24427e877106ca) (w 0xa0c40880e50f22 0xe94069841305be 0x3114439816b05f6 0x19a069c249008a)) (q (w 0x1eec658816b0516 0x11462280d303ae 0x19e02f816b05f6 0x2eca1b2c4dd0409) (w 0x1d3c3c888590df2 0x104e43688110e5a 0x164202fc05f01a5 0x2cbc1cb8c831172))) (q (q (w 0x1a5c26e84050b6e 0x111c04486490c96 0x22743968c791c1a 0xe940e0816b05f6) (w 0x114622887310da 0x34e124805f03a6 0x1e4404889011bd5 0x44c0b3444782d2)) (q (w 0x31ac07287910122 0x246c3b884470fc2 0x19c008800b039a 0x34c17d859d1742) (w 0x74c0228c451022 0x5ac1d2805f0382 0x7041d28447125a 0x34c48d87711022))))))))) (q (q (q (q (q (q (q (q (w 0x19c008800b039a 0x5ac17d859d1742 0x17c0e98045188a 0x115c1a541678492) (w 0x384c14182dd01c6 0x2446f5861f124e 0x2c6c1b7879102d2 0x21cc1d281670496)) (q (w 0x34c48d87711022 0x19c008800b039a 0x5ac17d859d1742 0x17c0e98045188a) (w 0x176064805d0492 0x18dc20383730bc1 0x64c01281c51c0a 0x12a405f88ff04ae))) (q (q (w 0x22ec4b48bed02c6 0x30440ca4025914e 0x1e1a02fc999028a 0x168c4dd406782da) (w 0x231c1888e57196a 0x187c312892712de 0x260c0a88a4f19a6 0x5bc4cc814500ce)) (q (w 0x19e02e8045048a 0x80c17186330509 0x231c188835f08ae 0x32e205fc05d048a) (w 0xc8c19485d70a2a 0x274c33680bf817e 0x187c4538625124e 0xc2208a4f19a6)))) (q (q (q (w 0x32602e824502de 0x80c1e584890769 0x1e5c3af878719de 0x34e3c6878f0f22) (w 0x91406980c900cd 0x17a033c05d008a 0x1acc0338449017e 0x189449389d30cda)) (q (w 0x293c669861f114e 0x11412280d30882 0x17e02e816f0006 0x208c033cddf02e1) (w 0x30c46f9874e817f 0x1e44517879c8193 0x248435983bf01a7 0xf2c184848f088a))) (q (q (w 0x1d7c244878d0f2e 0x1e62071c78f0f22 0x1e4460880d3077e 0x1e24387895e828b) (w 0x1e1c4de868f09ba 0xc8c1df81290f32 0x15e45338d270a2a 0x1afc33b875f0912)) (q (w 0x27e20a8c6b9132a 0x140c08689470402 0x35c22283cb02cf 0x12243c6803d197e) (w 0x24843c787910ebe 0x1743c2416b933a 0xc8c68985970f12 0x59c3c3416d8bae))))) (q (q (q (q (w 0x1e5c07180d70796 0x5b428a816b0a4a 0x24844ce81510f3a 0x51435f86b30cee) (w 0x1e443af84890f1a 0xce42d140e38f1e 0x1e744a3805d0f12 0x22843c341458912)) (q (w 0x15b42dc812908a2 0x37b41558a3705c6 0xce43c787910912 0x4a63af805d0f12) (w 0x24fc5088ad30599 0x54635f86b50cee 0x544608891f0f31 0x1e2419c812908ca))) (q (q (w 0x514244878d00ba 0x30c400180e30f3e 0x1cf43c787910ebe 0x1e6462085b48253) (w 0x5442a88c110ada 0x5463c2833905ca 0x1e642048c3f0095 0x1e246908c11095e)) (q (w 0x1e34244812902a2 0xc071879f028a 0x1e3c3c8875f1862 0x15b45ff41518e7a) (w 0x178c08b85b5049e 0x184c3cb80d70282 0x1ad44908995127e 0x11a40a886b30d72)))) (q (q (q (w 0x1e343c9854f08ca 0x38c3cf81450912 0x1e443af8c310006 0x35e094873d0f1e) (w 0x1b543c48c3f0a8d 0x5462e082cd0a2a 0x240e080ed05a1 0xb8c141869f09b2)) (q (w 0x16dc2b4842d08aa 0x5442b684370b6a 0x464213878706fe 0x178c0a0848f022e) (w 0x265449f83cb15b2 0x1ad43cb865b1242 0x184c35f86b30d72 0x4a43c280d71bda))) (q (q (w 0x1224071879f028a 0x1e3c3c8875f1862 0x1e2c3bf878d0e7a 0x2822004c0030a9e) (w 0x62206bca0b083e 0x209413782470392 0x2f41e1872b008a 0x1fc048808d011e)) (q (w 0x1fdc47a80eb1ce2 0x35c42e88390e9a 0x1acc49086bf0c4e 0x247c65b40bd895a) (w 0x1ad449f88250672 0x3b607b813e81c7 0x1d5441683390556 0x38c50581151412)))))) (q (q (q (q (q (w 0x186c2a780bd00ba 0x12b435989210d7e 0x1b0a05ec0090192 0x1146bc842707ea) (w 0x21c398847b1a4e 0x454095807f0122 0x1afc31381531416 0x2832071c6b31242)) (q (w 0x257c59584dd1642 0xc8c4fd82e30b72 0x20945338d270a2a 0x38c42e88670e9a) (w 0x24064800300ba 0x1ae44ca86bf0cee 0x341c347882481c7 0x349c07583230786))) (q (q (w 0x35c433874d0fee 0x19dc00180bd01c6 0x1acc49086bf0c4e 0x2f600480c9095a) (w 0x884048808f178d 0x1d9464084ff11ea 0x109c2b288a1096a 0x29dc5b8811f0246)) (q (w 0x1dbc1e58ad90982 0x2f43b587750e76 0x267449086bf0c4e 0x2406484ad0d66) (w 0xf3c2f3862e817b 0x282423e801f01ce 0x1db40ab809f022a 0x20dc42387b30e96)))) (q (q (q (w 0x16742a780bd109e 0x1acc49086bf0c4e 0x7e00480c9095a 0x1bf205ec9c301dd) (w 0x258422f8bc316ce 0x136c0cf81c90422 0x10bc2b384bd1172 0x357c25d843108b6)) (q (w 0x301206bcc650006 0x13b45b740bd817a 0x38fc1ca40e38662 0x316c034852b11da) (w 0x151c503839d0742 0x13b4136897d0392 0x3de386847a81df 0x45e1958d411669))) (q (q (w 0x466195851b11c5 0x18ec326811d04cd 0x5a418483230416 0x27040578b8b063a) (w 0xf540328011009a 0x80410d8b45093a 0x19dc49d823b0472 0x24e404884050d32)) (q (w 0x38d42048421013a 0x7040f781eb072e 0x13b450d8be11172 0x38c022833103b6) (w 0x10bc379838b0a6a 0x14cc01e838f09f6 0x1961c78a7f0d8a 0x38e3a680eb0fed))))) (q (q (q (q (w 0x162a08ec0f508c5 0x25a449c8e631c76 0x4a66fd87830d66 0x4fe6fd84871c15) (w 0x5166c08a071995 0x255c7058bd31b5d 0x4a40a2819100f6 0x3442318397027e)) (q (w 0x2e2c174801101aa 0x2d741c783930006 0x11342b686f30886 0x1b14032842f0aca) (w 0x240c72b407b9c72 0x286c66540d58f3e 0x2fcc3df8056828b 0x1a8c1cb81450b1e))) (q (q (w 0xdd4061842d08c6 0x63c5d7814101ca 0x153c0aa80090932 0x2d7421983930006) (w 0x1ec22684430506 0x17cc31386770322 0x171419189690d7e 0x194359892101aa)) (q (w 0x1b141ef86b5127e 0x15942b68e390de6 0x1840ad4057885e 0xf8a030c139026a) (w 0xb8c0728397063e 0xf0c5d788c90b1e 0x5540a280570012 0x3542e2832300c2)))) (q (q (q (w 0x17cc4b48921127e 0x1afc35986b50c4e 0xe2c001819107be 0x1bcc22182830726) (w 0x10bc2b2844d0ada 0x266c71c86c500ca 0x24402f405780f6 0x2ebc5c8805f808a)) (q (w 0x24841e180d501ca 0x1afc35986270be6 0x2417185a9095a 0x17e02f80088187) (w 0x2e440498687060d 0x2f4c3b640d5920a 0x4d6022805f048a 0x74c0cf84e501a9))) (q (q (w 0x4d442b40d5897a 0x38e402780c300be 0x219c713881e809f 0x30e42b879f111e) (w 0x2ac6cf89ab174d 0xcac0ac880d0152 0x207209ac5510646 0x215209cc74705e2)) (q (w 0x219444681970122 0x50619585a30f3a 0xc8c086813502a9 0x37f409c85a30a3e) (w 0x1e1c4078817103a 0xc0278141101a 0xb1c02280c3048a 0x15c06a854f1c72))))))) (q (q (q (q (q (q (w 0x1bcc2218283071e 0x10bc2b2844d0ada 0x1ec4cd86c500ca 0xbc410188fa809f) (w 0x30c243874d101e 0x15241638e39048a 0x7dc18340579bae 0x67c27280691722)) (q (w 0x11425e890503a6 0x266c027822b00ae 0x1bcc362854f00f6 0x13e03284430506) (w 0x30e467380850251 0xe4c09f8ccb00ba 0xe5c36280650de6 0x1745c580d108c6))) (q (q (w 0x2d742178443009e 0x1ee02e895a809f 0x19b43a782d91401 0x209c195830f0cbe) (w 0x2044438812500f6 0x13c3c8887310b2 0x1b1437984430506 0xa54379895a809f)) (q (w 0x4a03dc443009e 0x24e40cc858b01de 0xce44ab40859cc6 0x10a45e88daf01a3) (w 0x382c042832317b2 0x23b41068299052a 0x1bcc1c984bd1bf6 0x110c027829500ca)))) (q (q (q (w 0x27ca042c07b0d8a 0x5a471c8c31067e 0x1d6c2d1874881ab 0x16b44ab41358eba) (w 0x226c2a888328273 0x4d617481350272 0xe8426d803908c5 0x7640f58a068073)) (q (w 0x135c2768cca8273 0x2e541cb81290272 0x21409f80d50072 0x194027829500f6) (w 0x2d7436284430de6 0x332a01cc393085e 0x116c26d8b950392 0xa54516803914f2))) (q (q (w 0x2dbc0fb8206809f 0x135a032c6fd0392 0x14ac37e84ed1b56 0xe5451f812900f7) (w 0x1945ca8397073a 0xa5406a8a2d0072 0x2f45cb4065809e 0xe451f8331072a)) (q (w 0x118a042c295145a 0xe542b0839d141e 0x2f65168003159e 0x1ffc3fb8b471001) (w 0x11ac2cb87f50f0a 0x3ac1e585728273 0x1e7442a8865111a 0x1d1209cc139100a))))) (q (q (q (q (w 0x200209fc75b0b2e 0x1fd43ff87f715b6 0x10a20a0c46b0b2e 0x12243bd8145868e) (w 0x4e4022814110ca 0xe244648397027e 0xa5407a8a2d017a 0x1ec1ca40bd8532)) (q (w 0xe404280bd0db6 0x13c14a80d5145a 0x42437e404f80ca 0x13e516804f00cb) (w 0x1ee5b781f716f5 0x256a042ca2d0df9 0xa5402780850212 0x136c0e786fc809f))) (q (q (w 0x13e516804f0742 0x135426d81f117c5 0x13c042c56b08b6 0x494406404f945a) (w 0x94a05ec78d108e 0x3d642f880f01c6 0x2032042ca2d0109 0x4264238849022e)) (q (w 0x21844448e271031 0x136c0e686fc82a3 0x28b4218845b0536 0x16b20abc085009e) (w 0x21543b6874b0912 0x17c12288471092 0xb7a0b3c05d008a 0x1bf467381cd09ca)))) (q (q (q (w 0x38e20b5c085145a 0x4fc09c816906de 0x86403d804512b6 0x20643e48bb48273) (w 0x23846fd416d901a 0x5c618686630c4a 0x5a40b8816d1021 0x80403f80970172)) (q (w 0x258434383c707de 0xc8c03883db0ae2 0x13b40fe81f70bae 0x7dc09c8417007a) (w 0x15e414186fd09da 0xe5426d839709ae 0x7ec37e403d8776 0xe400184d7007a))) (q (q (w 0x2e2c008800d145a 0x1594042804f02d6 0x13b46d5403d82ae 0x1b6c1ca852b0dfa) (w 0xe5c24e813882db 0x7ac0e484d5042a 0x5b437e8ce703e2 0x28b401c8579007a)) (q (w 0x5ac5c580110aca 0xf6042804f02ae 0x55c01e806514f1 0xe601c8a2d010a) (w 0xf60b48bfb1c71 0x5a401e8bfb136d 0x206408c882e807b 0x21ca027c89510c2)))))) (q (q (q (q (q (w 0x24fc35985c101f2 0x58a032c61f114e 0x296a042ccd318ba 0xf4442840f983d6) (w 0x212442788571c82 0x2446fe88371096 0x1eac03b81908273 0x43459a815502b2)) (q (w 0x189433681630896 0x55e11c86491176 0xeaa0b5c04f10d9 0x219c40f888f0796) (w 0x20b20b6c8570f3e 0x1e5c42f88170232 0x62612b896282e3 0x19420c7c06b07ad))) (q (q (w 0x19449f86b30302 0x25a032c61f114e 0x219a006c00d0022 0x7ac01e4181986a) (w 0x277c1b4403d97c6 0x103c3c041938bae 0x30641db8420832b 0x67e2a3854d0a56)) (q (w 0xf2c0cc835d142d 0x382c49c8e63090e 0x7164ab858b1bf6 0x21820fec4bb0071) (w 0x2c9400f420786ca 0x1cc467a8722803f 0x205a10cc7210e2e 0x86428c843b024a)))) (q (q (q (w 0x31644818aa68433 0x375c2438d990796 0x274c640421b8432 0x21ac15182030c3e) (w 0x88642c88491022 0x1fd43a580eb17d9 0x32400442498f1a 0x215c0848822849f)) (q (w 0x392c41141098f1a 0xf2c27f4253901a 0x99e6fd89391cc6 0x1e62142c1c512b5) (w 0xb944ff429b82d6 0x15243c387890e7a 0xaae3c887850f3e 0x209c166c4f30e9d))) (q (q (w 0x1b5415542d98ff2 0x6040ca42ab8f3e 0x100a0c0c8571206 0x3120cac4ff155a) (w 0x1d34412816505ca 0x3163fb880f01c6 0x1ad44ce87e504a5 0x46441142538d66)) (q (w 0x121c1298c11101a 0xbee0c08171018a 0x1d2c186c32b07b9 0x1fd405e880d1046) (w 0x121c1298c108623 0x1b62129c80f102e 0x1d7464080eb0fc6 0x219c403881f111e))))) (q (q (q (q (w 0xd2e5c2831f90ae 0x398c2cb89bb1901 0x23d430f89d31bf6 0xd7647480450122) (w 0x1fdc3f781970ffd 0xd96022809106ba 0x1454133436f928e 0xc8c30f85d713a6)) (q (w 0x49407583dd1162 0xe2e6fd881d100a 0x1e1c65f82031901 0xb21d2c78d0f1e) (w 0x24407481631b0a 0x1e721d5c62717da 0x6642d687990dce 0x1e2439e8cbf0656))) (q (q (w 0x1e443cf85490f0e 0xed64e8878d0f1e 0x94a1dbc9650089 0x95c084840f11aa) (w 0x4e609c817102d6 0x19b416e88a705e9 0x1d3402b8d130506 0x91419581970b46)) (q (w 0x15e4e882c70186 0x168c35f83350755 0x1d1c3e484871bda 0x20343d4880b1026) (w 0xe20b5c59d101e 0x11b40a44197991e 0x94e16687f88293 0x1e44413886d04ae)))) (q (q (q (w 0xbd65808790859b 0x153c2cd81390185 0x2cc5d843358442 0x26741d2802500fe) (w 0xc8c1a8835f0cda 0x2b3c2e885d507e6 0x38dc2584025866a 0x1fc4b48915080a)) (q (w 0xd7c057866d0cea 0xc8c1a88077028e 0x17542048425089e 0x94503854d033e) (w 0x11541d081b5009a 0x88412284d9072e 0xb8c17e81fb03f2 0x158c14b81c7008a))) (q (q (w 0xb844fb82df0abe 0x131c25a800301f2 0x7f40e682c703b6 0x960cb89d10072) (w 0x1363cc815110a1 0x1342848e930a61 0x17442ea85150646 0x157c1108245066a)) (q (w 0x1a416d8b15008a 0x137427681f703f6 0x11845098b4f09b2 0x7344e8802508ae) (w 0x12d4001854f058e 0x9601c81fd032e 0x1fdc3ff8e270fdd 0xd2a026c7f50f0a)))))))) (q (q (q (q (q (w 0x136422a89750272 0x65c2a7836509e2 0x7f4110822d004a 0x2be01c84b513a2) (w 0x80c12b82c90db1 0x32fc3cc8787074a 0x274402684b5015e 0x153c0fe8039004a)) (q (w 0x9244548a8a815f 0xe92059c8510e96 0x2a2c3368471133a 0x85c39e413984ae) (w 0x2440fa41398272 0x4e43cc8e0706ca 0x2bc0f681eb03de 0x88411681970166))) (q (q (w 0x944e8804d096a 0x2be2a781fd0072 0x1d2407583cb0745 0x20b45e280b3905e) (w 0x2bc3c488251046 0x12d42a78221009a 0x2744012803903fa 0x4e627885ba815f)) (q (w 0x49445f895708ca 0x1d2440480eb081e 0x209c3f88825105e 0x16ea0a3c9d10f12) (w 0x13c40a8c43d08aa 0x165c1c581c4836b 0x1c820e2c8e912b6 0x2ed4370807f13ae)))) (q (q (q (w 0x1fbc23583cb024a 0x1fdc3ff87451002 0x51c0e288050ff2 0x251c0e48c1713a2) (w 0x11460b81b51272 0x65c25a8003015e 0x2be012803903fa 0x1e2441380671049)) (q (w 0x398c2488dfa80cf 0x51e49c895b0b16 0x398c6fd896917e5 0x377c185866d1272) (w 0x12442441c58252 0xe5c1428145038a 0x92c0fb84d9195a 0x7240578025096a))) (q (q (w 0xe40cb81fd13a2 0x358c5f440498b12 0x387c6fa8323078a 0x2b0c14241c58012) (w 0x158c2ae8147038a 0x341d08c0b08c6 0x1a4123807f012e 0x12d400185890092)) (q (w 0x27440e480af004a 0x3601c819703fa 0x51625a81450509 0x398c6d784a71bf5) (w 0x256c0e3c939038b 0x91c03f81450012 0x724057826b0956 0x9401c819703fa))))) (w 0x28b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1990877),(3,36271648783038509220282407),(4,16308731934),(6,614091710584500243537623113872),(7,125356406538375),(9,125356406538379),(10,125356406538387),(11,98967321968656),(15,616567893005287432580607254620),(16,435611610307794587195790467368492967723040),(18,133603549175988),(19,1982578),(21,128450951049373550557331463),(22,71946493676246668789299004826024402958),(23,1058467422225785007),(24,7674741838959682371724),(25,824254950485975175),(26,101167351849095),(27,76171513902474505509937201),(28,16309305524),(29,1072111387911702669827462397966),(30,1121521663621783585),(31,6752310067930112245898),(34,1425454),(35,129206643695786),(36,614091710584392150549295128720),(37,136905372598448),(38,70729023455969034641989664),(39,5111768931521947205981473100521486),(40,100611824025647),(43,188590163857553122289375844177791054285723015508647950),(44,36271648728984866989113378),(45,96768768565387),(46,1581239),(47,73450877455585366116630607),(48,66497856892333821424468114),(49,1080925486911315991),(50,710653753731935060901342183456),(51,70729244699785088062455822),(52,96768768655499),(54,8412557571358597644438),(55,111612913737874),(56,1062978719843827886),(57,1179681),(61,124256559382697),(62,6899906540717217112215),(65,1605799311266002683757540822708370737977344028),(66,10552375365456609140750),(74,1121528810648805542),(76,32342160285473544417697806),(77,8929066404873044705419),(79,10551947467966604615705),(83,1139547611231625394),(87,1094506663732789428),(89,326702975886457778370116683696705231904782),(90,7121294492848293650486),(91,86447051359318076710838304),(93,869298093920854161),(94,12482887707),(95,4746559263381262508412808141725710),(96,96768432914478),(97,623992508823026418805413109792),(98,475425196851375948081756626958),(99,309512515282083774287235506190),(100,10469253151),(101,127242468005662085500534803),(102,66498742345067554189582476),(104,9150449851752339972125),(105,12987624771178794827801),(106,9150427333757894402081),(107,134156727967919),(108,1134992873239355453),(109,15827815375333176762400),(110,11806740428032691372064),(111,9187523502581048852648),(113,100061598179351),(118,5760432126540293277546574053056535),(119,8966203115991201079465),(122,4746544415958550458754889798639630),(123,27808651527870649867649038),(124,100617193595030),(126,1072082975572320985181528924174),(131,34155733468823776454246414),(132,76171292618134849119977504),(133,12765709902292852555850),(135,1121515066753458342),(136,1012654900665982928595003260938),(139,4928935048016985983930494062166047),(140,601676641603635984366515249166),(142,7969939304628140261510),(144,91280762078642418556985386),(147,1139547611231428777),(148,614090803668621429061188108320),(149,104581381609606656260014171),(150,309519165923793816569373777949),(152,8855279414832968810608),(153,76473745663681218024734920),(154,5111781296414860974266977215807520),(155,11474437799538850201632),(156,136903694680233),(158,123314123386405014953541657),(159,16644489240),(160,594281947732589819474500386841),(161,7121271973201426317432),(162,74962367014696307440083089),(163,74962256307204763685224462),(164,136905506857129),(165,1094478076094898333),(166,109417084915129649931599914),(167,12359755408787904864270),(168,1121523862913540265),(169,10551947455322220896270),(171,12655985838304142076687050786408261987600770718068997953413134),(174,1094477526070411414),(179,614091710363004201716082245692),(181,3772837707862617048381610478796831),(182,76170960549685839991668750),(183,12886179873),(184,601709588337529731969444487182),(186,34155069282441684479819793),(188,9335174031211085840553),(192,5111746632278232418373983061401614),(194,1080949679992872993),(196,34154552751084675143041038),(199,15705137295),(201,911200341589567198147782778960),(202,32644945174223510810738702),(203,16308928680),(204,37783101309056312618377276),(205,91819019944070),(206,94018043199622),(207,76473450466229295408275632),(208,10551893412126692392977),(217,14905419600110310195234),(218,136901547122857),(219,99515601338502),(223,61146921975057198405520127935715278882),(225,1324087980348211239),(226,614088988361313529860448313358),(227,74962034712074405500149774),(229,1121499123834757255),(232,12323469967616364896270),(236,819750800968704134),(238,12322933991431280402446),(239,7084373966059203543104),(240,1089973376754573481),(241,1621361843598065703),(243,68610488280743178509344810),(254,16309379252),(255,124258102993071),(258,111225787599529900205940815),(259,911196413059962507208692547663),(260,10994736874783114616842),(261,10994736881380184383498),(266,102266259726474),(267,34155069282441135797829663),(268,38883691855548767701602488913961943071),(269,41875428411640810539402246370841853983),(271,8929075414271926919334),(272,8633913949909273665568),(274,212523165492200682788326650029407069528578917757329434),(277,1135043453593067613),(280,1059696320886729280101571313679),(281,3288653839),(282,11142342363015744405542),(288,101167352160403),(290,105565397712943),(295,16308731937),(297,6715047224131853737998),(303,41377170732348515110043435356102713376),(307,13356559730728378400866),(323,846779546028187787),(329,1062978719843836079),(333,76171292834310937016926222),(334,8929070911221921120426),(335,5131915129334377353029298560565280),(337,10551969999160760197152),(338,856709517258293228830286331933),(339,1094499516503900218),(341,76171182126824896995967006),(342,114859759342597481028821024),(344,1139544860908789941),(354,69289822828910869351608530264234631194),(358,8855301946571040874510),(362,1121499123834839191),(363,1080966727188471920),(364,7084369432216428863502),(371,1139547609688113333),(372,136352328237113),(374,139104395132958),(377,1360182748199043086),(378,6442835983),(380,1657386792527667271),(381,2810224688359319227941382213989366254128062478),(386,1026919682832400526),(389,11807033199941621514272),(390,37781330205429360616488985),(392,7084387493899106107423),(399,5111746632280372290226679697375263),(402,37781108803955435071840278),(406,589410436657656513927071510459903109234719),(408,15772057768),(409,1414190210337841178),(410,343045006025035656840809488832793044967456),(411,1012654900665982928595003195398),(418,5132066197314093015955565192896681),(421,5111746632280372290226680032919583),(425,9335137998015013798062),(427,76169411027718040785748122),(429,1139547611097399465),(430,41210814413748353709759494161437220895),(434,337598991677426513590940076494349261864991),(435,1121523863920246935),(439,41210814413748353709831552306439118880),(447,1121529911972421813),(451,14794739153262386675778),(460,1135044011469766832),(461,179225227747334),(463,12986944727088460570656),(467,3914970574576588225931615683215390),(471,13578425000094364835885),(474,1135040709646565406),(475,100617126264878),(476,8929061901823307538601),(478,9187374865650665439383),(480,8633913992245169700879),(481,10552375365456609140758),(482,58035154658959353117409311),(489,869298093987963025),(494,2398346975798534291481),(495,12987642871346728017952),(496,517249969260297448407461202620828797698114),(498,828762948562706601),(499,1121496924341788841),(500,136905573728407),(502,129207784546474),(504,8762624943101504550179002905280590),(506,133604757184693),(508,1121499123901980838),(521,594267439220725332579660988438),(522,37782879903088132489469969),(524,41875610968181315392596215903927091214),(529,16107839632),(530,14295900304),(532,8965964399368870273158),(540,1032515439619671655611281924127),(541,32342344757422828875407377),(542,136902486646953),(543,96218407903247),(546,8855491099958440099870),(553,9187573055919972819113),(556,111225787599529898595065903),(567,136904768463029),(571,9187528012229667905686),(581,1121529913448865973),(582,37783211994024354503131168),(583,12765583798203610259485),(585,114857251103395480815124540),(587,9335174029561348718773),(590,133606434750602),(591,130304208887976),(592,16913244316),(593,34156139337730741036646417),(596,1080966172666748955),(601,1017914132845117575),(603,23757406307),(604,16242262243),(606,15168036999),(607,869298094524981393),(615,72542633514825459504038027),(623,1121502421430018193),(624,1080964526017429616),(625,1121529912375042229),(626,15167963287),(627,1621361843598065704),(629,37782289539703984942719001),(633,2398324453952106733582),(635,136905372475561),(636,9335137998015148196020),(640,199027308986435),(643,1022419930287661190),(648,15975128083406243708953),(653,710651029405472784137509625887),(656,307042076882487431396084695084),(657,51684530623402246461054990),(662,138554573168874),(663,626472622134709651906900730038),(676,16912195614),(683,57491443542417847953778846112267059206),(695,8412557571359268733078),(697,23879015370789649801011222),(698,16711983320),(699,13724936103172250435636),(701,15369502753),(705,134702322532448),(708,16107307089),(709,136355549462640),(713,827016490425324027076103684110),(717,76171182126824887666606110),(719,9298240006267967332491),(720,279803768724178321057532600345),(721,37783396411922745173442592),(722,136901748514995),(723,98968060362918),(729,131957033476281),(741,139104932995265),(750,14351864145614343323654),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,3449143),(761,3547451),(766,2957581),(768,1134960438653182030),(769,3350797),(770,3481873),(771,3547409),(773,3350805),(775,3449113),(777,15772074014),(779,3416349),(781,3547421),(782,3023135),(786,3514655),(787,3547423),(789,14499591248083033849922),(796,3350823),(797,3186987),(798,104575478007447634317598735),(800,3350827),(803,3481903),(807,3350833),(811,1414228693312036890),(812,1292586425543950368),(815,3383611),(818,9298280542513306992820),(819,2515266397298923014271456770277404),(820,3350845),(821,80273610948709),(827,3547457),(828,3187043),(830,3187015),(831,940939013525403965817992208413),(833,14942313105852063088706),(839,1139544860908855483),(840,3023183),(842,3481935),(843,3514703),(850,2842945),(851,264946977058585753522872246294),(856,1080944184179867760),(861,34156139369260889183739936),(862,98967322066972),(864,136351522816120),(872,2974017),(877,16175087817),(880,3579064710499651502097),(883,616566981956874076480680189984),(887,3416435),(890,1080969476101775534),(894,125356406628520),(897,1053945679448522926),(901,29319698112943136233275424),(906,102815746965565),(919,1135043453861503065),(928,12080971800),(929,2398328957001978265617),(953,71031291813405979613216902),(961,12987624852547017867296),(979,100067639099446),(982,1080913392954646575),(983,864771402066083904),(986,80273610948686),(988,12080971866),(990,2914887322415409610766),(994,123617277192009961460531234),(996,1116994968679555130),(1000,138550546071676),(1002,869298094524833937),(1005,1139547609419415733),(1007,106115489980449),(1010,109412398870107956041179215),(1011,1589806406348177440),(1044,114857140314784724117061689),(1084,131947905630289),(1105,12322934001327489499206),(1106,125359158403281),(1107,3383583),(1110,136905372827856),(1111,131947905556510),(1112,10551947470165694996502),(1113,1085495067505270953),(1114,1292568830941724704),(1115,132506990420137),(1117,3383599),(1118,12986944725439260139551),(1119,29319698112917294823981078),(1122,19647258394225192691089440),(1123,1059731987518848873676346228762),(1125,1139547609419407541),(1126,96218408665131),(1128,1058448728514674830),(1131,11806425149669892284448),(1132,1080949679992873053),(1135,3732416480631746550397719739105311),(1136,10551947470165694996494),(1138,1080956830509563958),(1139,11142315338119512449038),(1141,16644980814),(1144,13423141001),(1153,1135009369000501275),(1154,127558516924591),(1155,68311392898444385069744174),(1157,19647258394216945615552526),(1158,851266649557827642),(1161,1715924790516776992),(1162,3514721),(1164,309514329630138468605683433504),(1167,616566981956874076480680198176),(1168,3383643),(1173,3121499),(1175,594245071879327059109264850984),(1176,100617126535338),(1180,16644489294),(1181,3547439),(1182,100617260753046),(1183,3416445),(1184,614054529363309102598229131288),(1185,14315123807345938333762),(1186,16980418748),(1187,16644489246),(1190,16309330098),(1191,103366643826827),(1192,1058448728581857446),(1194,136355683762240),(1195,136352328237120),(1197,16644489312),(1199,1139547611231748280),(1202,100617126535310),(1204,3383631),(1205,29319698112943136232964110),(1207,3416411),(1208,133606435078322),(1209,1135044010932404336),(1210,1139547611231748312),(1211,2744607),(1212,24181431293125797785845774),(1213,1139543210634641553),(1214,132504440135849),(1215,127556637876399),(1216,100617059385486),(1217,1134992872366907451),(1221,85768349671451),(1225,132505715417264),(1226,3481969),(1228,16912711773),(1230,3383659),(1234,1099011913835520147),(1235,34156139369260888915304480),(1237,138554371817676),(1244,827035228701664509740657795086),(1246,13577312604388730871887),(1247,1288114707726852118),(1248,129207784136843),(1250,1139543212648267957),(1252,3481963),(1253,139104060407989),(1255,1139544860908855477),(1256,1572897),(1257,3416427),(1260,7181434955),(1261,139102985756733),(1265,708177870553815886262413033503),(1273,9150454358654328406176),(1274,9298280542513307254996),(1278,29319845722916825407553568),(1281,136905573990569),(1283,1135039612953428137),(1284,3579078226246335963158),(1288,11806479192865420607517),(1289,124806851911818),(1291,13356005721448725102666),(1294,32342381650910976496230442),(1295,134702725136523),(1296,29319698112917294823981070),(1297,104576695564619044209549341),(1299,100067437764751),(1301,1099011914909311159),(1304,34155991763780352463994912),(1305,1878069771875745884),(1306,1139544311555596466),(1307,37783211944481459865616416),(1308,37783211944482009621430304),(1313,1058448728716075162),(1314,9187577560621595115701),(1318,34155991763778151293124625),(1319,85765866643483),(1320,1121528812863414441),(1321,111225344855148633803726895),(1324,127556637876393),(1326,136904366031017),(1328,101167352062102),(1329,124257230577833),(1330,136904365760681),(1332,136905574195416),(1334,129758143275051),(1336,96218407903275),(1338,1121529911972389045),(1342,3579082724901046706193),(1347,10551893412126692425745),(1349,96718234826095207838384153),(1351,56220363783318729667117082),(1353,1139547609687883957),(1358,136904365695145),(1361,134702725242923),(1366,2974031),(1367,1139540462862344379),(1370,7708226831593123118503808989888592),(1371,1878069771875614780),(1373,29319845722916825407553565),(1376,76473745654662473696542925),(1377,1139544860908806301),(1378,10551974491763392094230),(1380,277331515939597768003812868140),(1386,34155991687204313848217632),(1387,12765709898993713274909),(1388,12765628834750780792858),(1391,1139516821147566234),(1393,34155991763778153507848224),(1394,1139536064882999453),(1401,16644776141),(1404,1139516820409286813),(1405,1558361479949549659),(1406,136349106462736),(1411,29319845686869884500394006),(1412,1099011914909311157),(1415,1711471770639171676),(1417,1139543212648169673),(1425,8929061901822569136274),(1427,96768768458887),(1428,124826203070194478018682959),(1429,136904500256972),(1432,11806479192865622130720),(1434,11806479192865622065184),(1435,1121530463204597941),(1436,1139547610493149365),(1437,1139547609687875765),(1439,842273746773524627),(1440,57128644878783260614418486),(1446,842273747780214938),(1447,136903694672041),(1449,122407096840658888262115334),(1450,11806208973589042167833),(1451,122105197422654854925770786),(1452,102816485294234),(1453,29319808829438023770046493),(1458,1058449279075868826),(1459,139102986346675),(1460,8633913992245169733770),(1461,1085463728604979342),(1464,29319845736440270149992480),(1465,129207784259722),(1468,1121529913046163637),(1469,96768768688297),(1470,7121294495598012334134),(1473,1360178899908419598),(1476,98416425255046),(1479,1121530462936334520),(1480,101167352111254),(1487,1139544860371943580),(1488,15369437304),(1492,136905372745894),(1494,136905574211810),(1496,9664061455),(1497,13577312602188029493265),(1498,34155733468823776722681870),(1499,100617260753031),(1501,12987070831177165439005),(1506,105557411618831),(1515,1026919682899566760),(1517,12080971806),(1518,105565197238336),(1520,133606435258534),(1521,125356406538407),(1522,101716571013289),(1523,1116978476005138460),(1524,136345952141401),(1528,9335174016363987919017),(1529,12322906976431257542726),(1530,12322906976431257542670),(1536,869297544769216672),(1538,1058470169796796554),(1541,96768768532615),(1543,136905372827824),(1544,12987016787981905813536),(1545,128655344099471),(1546,8633913992795529748646),(1548,1085492868750647441),(1550,1139544860908757149),(1551,1139547610761617589),(1552,12214755358),(1555,6510092321),(1556,9335174003719671251113),(1557,279806791223248854758038175773),(1558,138544975421470),(1559,1135044011536949417),(1560,10469777441),(1561,15200626076827052007456),(1568,132506789003294),(1571,76171514199766513588027566),(1573,1022416083272196263),(1574,6936818041062713122950),(1575,1080963972637270070),(1576,100059182391311),(1577,12987016787981637378080),(1578,9335156008563756302517),(1582,837755296490446875),(1588,16175112368),(1589,103916131229846),(1591,8965982411568625025088),(1594,16643940376),(1597,1121523862846480534),(1598,101167352135855),(1600,13355924648408021327914),(1603,103366643605651),(1607,15235186856),(1608,1026923531660058792),(1612,1121502422705234089),(1613,500184299868763656465291255862),(1614,1058449279075877039),(1615,124257096310953),(1616,8670811983992216232071),(1620,8412557571909225865351),(1621,37783101309046414865981457),(1622,15570616455),(1623,15680241428791619756111),(1625,1026923531727200406),(1626,16712081559),(1629,1139547607406141609),(1630,16643940382),(1631,16308322334),(1632,1022419932166873258),(1633,136904432885943),(1634,76472970648196653763477643),(1636,125356406562984),(1638,12080971854),(1640,100067639099507),(1642,136905574195384),(1648,15570616471),(1649,12214755424),(1650,12080971872),(1651,15168118953),(1652,16644980918),(1653,16643940448),(1657,100953939833753197487767566),(1658,2170445636063934492872013892542489),(1663,12322780866295170981919),(1665,11806425149670160719904),(1667,11806208974138932191257),(1668,136903694753961),(1671,23878056036510077672480790),(1675,6863017558368784269427),(1677,224305204486150),(1678,21763284487978060213207046),(1680,1121529912375124149),(1682,1139547611097555120),(1683,1139547611231649980),(1688,14020088509750865256508),(1690,1360184397399375886),(1691,950361788171845811),(1699,101167352119471),(1700,139104060121269),(1701,13577312602189237706800),(1703,132504641470609),(1704,1080992561818869838),(1706,86441553765684210439553055),(1711,134156727967954),(1712,9298280541960329830545),(1713,3579078221848289452046),(1715,9187573055920308379814),(1717,1121524412534620214),(1718,12322861933837510909966),(1721,702640713217318928),(1722,1121528812326428817),(1724,824254950418817166),(1726,824254950418858126),(1727,6936818045460759527558),(1732,15369650290),(1736,1139536614034866332),(1739,279807093454708262015361998880),(1740,1134986277444886544),(1741,9298239962829606625341),(1742,1080949679992332315),(1751,136351656935452),(1752,136905372663992),(1753,136904567161014),(1758,9335079425928473149594),(1759,12483518599),(1762,101167352119342),(1763,6936818046012461826194),(1765,133606502391883),(1769,131953476305008),(1771,1135035756072149085),(1776,1139547611097333965),(1777,104576031436796394391986205),(1779,1089996466364514472),(1782,12987070831177367224352),(1788,1414224295265525786),(1789,16644489306),(1796,11584825526706189361181),(1797,138555109589116),(1803,136351925583930),(1807,846779546229506194),(1813,102816686727315),(1817,133603012305043),(1818,132505111232681),(1819,136345952133198),(1821,100949475383920686996774982),(1830,8412548562510410989710),(1832,1089995367121346729),(1834,9298276005923229507643),(1840,16644874295),(1841,136355146809450),(1842,12765561280206010277919),(1848,86441775126610894857117713),(1864,1121529914053034165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1967033 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c232807f028d 0x27440a28049001a 0x7f40cb81c9004a 0x1e2405f8824801b) (w 0x366c61980d88093 0x4340b18419114e 0x244cc83570092 0x2744278897505c6)) (q (w 0x7240da8e4d00fe 0x280c2af80af098e 0x65c0fe843d08aa 0xfc2024c039001a) (w 0x19b433b8969080a 0x20bc0cc890c817f 0xd7c4128823105a 0xc8c1fe8409017e))) (q (q (w 0xc024842900f2 0xb8c1cb8309096a 0x27440a4839d072a 0x25d4296818f00fe) (w 0x1154501855f0ada 0x7cc0348097087a 0x2bc26381b51c9a 0x72400684f1195a)) (q (w 0x12601c81fd032e 0x27646408aad080d 0x12442c884910d6 0x2f94726820100fe) (w 0x3421e81b5072e 0x65c26384b50392 0x4e2006c03903fa 0x19dc46b830b05c6)))) (q (q (q (w 0x41c20284650d32 0x164a024c257081e 0x2fe43080b712ee 0x1e243f8814f0e91) (w 0x2fc2078049080a 0x2094059882c8093 0x1a62059c7890fe2 0x1e943fd8cf3005a)) (q (w 0x2fe12b82170fee 0x166c1728347053d 0x4e63c280090e7a 0x2cc2078257017e) (w 0x1c0a05fc9d1059a 0x8bc19182d10506 0x17b43368c811a0e 0x187c31088a713a6))) (q (q (w 0x2dc07584f305ca 0x218444487571002 0xdc405980bf0f32 0x7f40cb84b50092) (w 0xb344e880af0072 0x126012800d008a 0x21443a5825709e5 0x1243c687f51046)) (q (w 0x1260068045004a 0x349c18e82010299 0xd1c3008492816f 0x1db408680b70646) (w 0x267449f809f02c2 0x19b43378939114e 0x1fd43a58a8b01d6 0x4e204fc78d108e))))) (q (q (q (q (w 0x95c04f8091081e 0xbd45e289d10006 0x1e640488850813f 0x114024809f016f) (w 0xe425a80af001a 0x3062006c02503fa 0x281c2a68ac30afe 0x2ec404882790012)) (q (w 0x3bc02284ed0006 0x7f401c84c7001a 0x157c3814049832e 0x2be1a38ac3013f) (w 0x281c2a482790105 0x32fc004813b015e 0x1e2c3bf878f0f22 0x3407789d10006))) (q (q (w 0x65c0fe8039098e 0xd8c4ab40838612 0xb6205fc6bf0cee 0x36c417480bf07be) (w 0x7ac13c84d908aa 0x13b4503824b03e6 0x257c0e340bf93a2 0x13b412581f304a6)) (q (w 0xc01280bf015e 0xe4263800d01de 0x47209cc19703fa 0xf1208ec5630532) (w 0x47438181c70646 0xd1426c8993039e 0x1094295819f072a 0x13b409c854d0a8e)))) (q (q (q (w 0x9405f80af13a2 0x7f4263800d01de 0x4760018039032e 0x175419181c50789) (w 0x25ec1ca81490afe 0x19c08e82791a9e 0x12404180bf015e 0x3bc4e880250006)) (q (w 0x7f401c84c7001a 0xd744a34049832e 0x4cc229899280cf 0x19c0a4817906b6) (w 0x13425a82210006 0x3bc02289d10092 0x940cb84c7001a 0x19e2a781fd0072))) (q (q (w 0x19c1da8091017d 0x3bc02280250092 0x7f401c84c7001a 0x52449c4049832e) (w 0x1ca413c854d1832 0x1d2c07582e50e86 0x1243c687f51046 0x3427680ef008a)) (q (w 0xe426381fd004a 0xd0404f400d832e 0x2be461840258d1e 0x17449c836502d2) (w 0x21ac4ec81948093 0x11428a80910092 0x944a3805d1272 0x22dc0778e350812)))))) (q (q (q (q (q (w 0x12d4001854f140e 0x13dc13b805d098e 0x12ec0068039032e 0x312c60a40498072) (w 0x1a54207840480cf 0x50431188d910aa 0x256c0b18129027e 0x136421483970012)) (q (w 0x14bc086807f195a 0x312c18d8369048e 0x157c2bc87df04d2 0xc3478341004a) (w 0x124006805d032e 0x19a012c03903fa 0xdbc110406784d2 0x349c4f981691272))) (q (q (w 0x20e022805d0a9e 0x114110835d1271 0x240268127015f 0x114041834d049e) (w 0x153c0fe802500ce 0x65c01c84b50006 0x3d2012c00d00ba 0xd5451b84df1762)) (q (w 0x7040f583690646 0x119422a856d09b2 0x13c468483010b6e 0x88402e834b015e) (w 0x32ac38d4083808a 0x251c3c3879f09be 0x1e342228cbf0f32 0x12d42a7804d0106)))) (q (q (q (w 0x19c022805d0092 0x940068039032e 0x1e640cc879e80cf 0x1e343c78791197e) (w 0x256c0bb813e8107 0x137c1b683230106 0x5a4039824f04ea 0x3402e804900ce)) (q (w 0x16da033c025032e 0x32642788301013e 0x4b43b8833f12b6 0x2124435886d10e6) (w 0x27e02e84b510b2 0x28e403289e310cd 0xf4191833f1332 0x157c26c80450e06))) (q (q (w 0x119422a81b50ada 0x13c468483010b6e 0x94033809f098e 0xe40cb800d0092) (w 0x162c28b8e62807b 0x24844ce812b04ce 0x26643c18dfb0d66 0x382c5948dfa80cb)) (q (w 0x24e4359858b1cc6 0xcfc4f9818b07be 0x27c01e80d500ca 0x3402e8049096a) (w 0x19c01281970072 0x12bc0b48ab4807b 0x267448a86e30e12 0x1e7c2a487e50dae))))) (q (q (q (q (w 0x1e4465f88af0f32 0x12d401e878d0f1e 0xe40128049001a 0x15a2006c0390976) (w 0x31f449e82bf08ba 0x1c0a012c00d051a 0x117440882dd0576 0x159c2b480c70976)) (q (w 0x94022858305ea 0x209c4e8874f05e2 0x21cc4ad805d051a 0x21c442c8791001a) (w 0x117416e895a8073 0x2d9c2ea85690576 0x3400180390b02 0x2d9c05382e68073))) (q (q (w 0x56201ec00d0006 0x1b6403c8627137e 0xe540ba87e50e5a 0x3a44277886b10da) (w 0x3ac27587710976 0xaf43fc874f13a2 0x138c41382e30576 0x10bc69085b50b72)) (q (w 0x15a425a842708a2 0x21243c881bd0ace 0x21cc001800d0afa 0x12642c8039007a) (w 0x104a032c30d104d 0x1d3c07584dd09d2 0x1dc40c587f90f22 0xdac1258169064a)))) (q (q (q (w 0x1d3c07580650286 0x20443fc85b7024a 0xa3c14682b3056a 0xf443980490506) (w 0x212401c859d0afa 0x340dc879110b2 0x1ce40c5877c8073 0x240c07586e11412)) (q (w 0xfd41bf875d06d6 0x201c42b846508a2 0x348417f879f10ce 0x12601c800d007a) (w 0xc02489cf1c15 0x16047054049801a 0x12600680490afa 0x189c11b8aa30109))) (q (q (w 0x2443c186bf1276 0x62c13d80451332 0x92c1b5816904de 0x19615f82c106d2) (w 0x29f428a8dcb0ffd 0x121c39085c10876 0x1ad46fd8597127e 0x15b42de806507be)) (q (w 0xb041b581690afa 0xe42be8939057e 0x15f44a3800d0092 0x189c7384067801a) (w 0x27e1ef87370d7e 0x201442a875b00ca 0xdac0b480670f3a 0x342be82bf0582))))))) (q (q (q (q (q (q (w 0x19602485bd0072 0x1d6c0bb809f10a9 0x1142d0889280cf 0x27e3ce826f04f6) (w 0x1dec2b4842709d5 0xdb41b4818b0566 0xf0c28d881c814f 0x29c191833d0692)) (q (w 0x5dc0758067013e 0x201442a822b0eb6 0x19e2de879d10ca 0x10e43f7409f8b2e) (w 0x112053c323067a 0x10e46aa8e550176 0x2bec2b440af8b7a 0x2bc3f7828f0636))) (q (q (w 0x1ad43138921014e 0x11ac6f686bf0d66 0x1fdc3a2848702ee 0x1fba04fc067013e) (w 0x1ffc47084bb1612 0x165c3908415010e 0x1d34738872a814f 0x1afc31380a70fee)) (q (w 0x16f404f807307be 0x19e4a3893900ce 0xe9c0c58c4104fd 0x16f40dc85490012) (w 0x5a41b4848b09ba 0x348422883f506d6 0x124032806705fe 0x2142039c00d0072)))) (q (q (q (w 0x8642c48d510a7e 0x33546af801f0316 0x121c6f686b9132a 0xdfc24584dd08ca) (w 0xda4125836b02d2 0xbfc690845107ea 0xe4024806500ce 0x269a039c073001a)) (q (w 0x357c430885f0a2e 0x1194039884719aa 0xdac0b4848b09ba 0xbfc690845107ea) (w 0xe4024806500ce 0xce451c4049801a 0x19670589571b5e 0x19e00684311349))) (q (q (w 0x19439780d117cd 0x24407b4065826a 0x357c08a8045084e 0x15b449c8daf01ae) (w 0x5bc01c8dfb00ca 0x1964cc80090092 0x398c50886a51445 0x24e470589571b5e)) (q (w 0x240b780651bf6 0x99a032c04905d2 0x255c25d835f0da2 0x145419182e9096a) (w 0x2d9c4e585d5146a 0x3400180650b02 0x38a032c04902de 0x24841e180850c7a))))) (q (q (q (q (w 0xd7c70f866d114e 0x11442dc82e30576 0x1240b78569084e 0x342be80670012) (w 0x1ce032803d1332 0x16e400f84511abd 0x15f401c80730566 0x19401e8999001a)) (q (w 0x1d9c19c881e803f 0xa3c70f40739306 0xf400f832300e6 0x34032857d00ce) (w 0x109c2328a44803f 0x20d407584eb1412 0x1fc441287490ed2 0x19401e801f0afa))) (q (q (w 0x12401c800d0012 0x7e2c08c1c8013 0x357c01ec45b09b5 0xf42b240658976) (w 0xbec66a829a807b 0x13401e84b506ba 0xacc15c854f00ca 0xe4024822d0122)) (q (w 0x34004801f051e 0x85c027403d8006 0x1344d5854b0166 0x64405480790156) (w 0x8540aa8159093a 0xf40ec800b1b7e 0x6e42a7822d0122 0x2400f80490072)))) (q (q (q (w 0xad415b828f0006 0x109c04c400b801a 0x3140b884870aca 0xbec0c0840f096a) (w 0x255c08c881c807b 0x219a026c5971c16 0x4643f7404f818a 0x13c0268e0b12ae)) (q (w 0xf601e829b19aa 0x1363f881170fdd 0x205c40c825f1039 0x19624381170b2e) (w 0x1d244048cf51059 0x136243804d00ca 0x201c2cb8b8f1135 0x2b429683fd009a))) (q (q (w 0x16c037824b04e6 0x86c03b815b02b2 0x2400f8039037a 0xacc15b828f0006) (w 0x3415c8291056a 0x136024800b008a 0x203c172813705a1 0x20943a680e310ce)) (q (w 0x7545b4405b8fee 0x1fc02d804d036e 0x2400f8039007a 0xacc14782830006) (w 0x2c02280d70522 0x16e00682b90092 0xe401e804d0781 0xa3c0018009003e)))))) (q (q (q (q (q (w 0x35c02d81c10566 0xae4024800b008a 0x21e456a400b801a 0xb941198d6710c2) (w 0x16dc3a6804f09ba 0x2c3fb88251bf6 0x12401c805b0382 0xae40018009003e)) (q (w 0x2e00682b3051e 0x12401ec31110ad 0xa3c0018009003e 0x1840aa404d801a) (w 0x5a4005804c809f 0xadc15a8291009e 0xc004800d051e 0x310430982aa8017))) (q (q (w 0xacc00589470b6e 0x7c02482b9051e 0x2e001800d0012 0x251c19586e70105) (w 0x1362a4879f0f0e 0x109c50e86130f2d 0x251c5bc837f096a 0x1341a183190402)) (q (w 0x1e343c787890a92 0x16e3008846809b 0x2b6421389711cc5 0x79c731406188f6) (w 0x118c10784bd084e 0x3940488465008a 0x1acc0b081631bda 0x18435689210c4e)))) (q (q (q (w 0x37ec70583a1090e 0x7c02681b71272 0x253c01c80490006 0x80418d812f021a) (w 0x2400683430632 0xcb444440658016 0x304441687ff0496 0x114359820f164e)) (q (w 0x1fc04886ad1242 0x80407b847b143a 0x3a4443c4067896a 0x1d2a037c0e3160e) (w 0x19c35687f50a22 0x2de40de806f08f6 0x2b52033c37f084e 0x25cc381840f006e))) (q (q (w 0xde26e88350976 0x188c2df8caf10c1 0x1d340b083dd1d22 0x121c3fb882501c6) (w 0xc64033805b006e 0xb8c5bc831b021a 0x15f42da84dd0b72 0x2de41bf850708a2)) (q (w 0x1341a1831b00ca 0x24001801f0016 0xde00680390092 0x203c1958d070e99) (w 0x1343fb882510ce 0x24001801f0016 0xdc00680390092 0x11e41e582a680cb))))) (q (q (q (q (w 0x3a4440e40679cca 0x1be3f788190b2e 0x79416580ff1281 0xcac59881170b46) (w 0x99c70589570666 0x18c6b54073824a 0x12ec03985b51d22 0x1bc45884b50542)) (q (w 0x272435984ad1822 0x1aa449086270be6 0x19c35280670d5a 0x15a42138451007a) (w 0x7c005804d0ace 0xe402480090006 0x34c201ec037001a 0x49419580611256))) (q (q (w 0x24e470589571c2e 0x13401e856d0afa 0x24001801f0016 0xdc00680390092) (w 0x19d406d8860807b 0x203c6fd80650dce 0xf4423882510ce 0x2400f80490072)) (q (w 0xf601b8003001a 0x375c2da8e91040d 0x15a44ca84bb08a2 0x1942be86730ace) (w 0x16c00588671bf6 0x34004801f007a 0xc7a030c0390006 0x2442688045119a)))) (q (q (q (w 0x11440b685b500fe 0x15a425a84bb084e 0x121c705857d0ace 0xdc01e805b00c2) (w 0x7c0248039009a 0x2c001800d0012 0x52a004c04913a2 0xa3422e82dd0576)) (q (w 0x55a005c00d0012 0x153412581090122 0x11412283351832 0x9425d81d709a2) (w 0x1744e882c7037a 0x70415e842f0862 0xc15d85d505c2 0xb7415f8567096a))) (q (q (w 0x34004828d08ba 0x13c1da81910016 0xaf4218805d0016 0xb7415f82bb0baa) (w 0x34004828d08ba 0x364122400b8006 0x12ec022816700be 0x1144271805d004a)) (q (w 0xc15f85d50ace 0xb7415d800b1c3e 0x34004828d08ba 0x189c1e1400b8862) (w 0x6441ef804f0d7e 0x454162401f93a2 0x2f9c5f487c90e5e 0x187c45386b3095a)))))))) (q (q (q (q (q (q (q (w 0x2b2201bc9990786 0x17041ba8435065e 0x11ec698839f0d4e 0x1f2471b872f0a6a) (w 0x12b43c183ad17d2 0x187c49f896f160e 0xf60b088a70d66 0x30c048805702d5)) (q (w 0x12ec0228dd7048a 0xf402d822b004a 0xdc03b8159021a 0x39450983b5003e) (w 0x160471982dd1b8e 0x15ac2b682bf0586 0x2c1fa856914ea 0xb1c02e828d13a2))) (q (q (w 0xc00680390012 0x127c28940038a9e 0x95c02240098a16 0x3610884ce8017) (w 0x175a00fc3ad0449 0x9657283950a56 0x387a01bc26d07c9 0x293c62e4039990e)) (q (w 0x1db41948822807b 0x1fc04880c08093 0x13e15f82b0809b 0xd7c257801f0959) (w 0x185c33686b306c2 0x7e194861f114e 0x15e60783f30095 0x8c02a842b1a39)))) (q (q (q (w 0x2fd42008ad908f2 0x8e1e589691242 0xb7c17081fb1921 0x95c57140558992) (w 0x17e3f38dec80b7 0x1664030c003004d 0x14f40f1823880c7 0x323c5d4406584b2)) (q (w 0x22cc2dd406797c6 0x8fc0e8406f89ea 0x1a445d9407380fe 0x22b411e804680ef) (w 0x24f2023c52700ae 0xcdc09e40838566 0x7dc0f584d8810b 0x27e0ea8ca08133))) (q (q (w 0x3242053ccc118f9 0x74c121882b03e6 0x2552054c05d041e 0x74c14a80a907f2) (w 0x27043d740a980ba 0x290c05380cf0066 0x17410780a9127a 0x1504230897e8067)) (q (w 0x24f402e850f0502 0x31f45f281d30486 0x1ebc4c0806b0126 0x1ae49e80f100ba) (w 0x1ac10881d3007d 0x7ec637406b976e 0x2f72053c05d1a8e 0x2f8414680a703ee))))) (q (q (q (q (w 0x29e03581d300ba 0x2e24006809512a9 0xa2c1598b23006a 0x1ac0e9882b0dfa) (w 0x260402e8033014e 0xd601980a70772 0x332414581df1645 0x20ac1dc80350422)) (q (w 0x1ac01981d300ba 0xbf44aa4033814e 0xcc6a382b30dfa 0x1f5c415806b014e) (w 0xd6609803380ba 0x12e40ff81d30779 0x1ae02e87d70066 0x2552053c1730341))) (q (q (w 0x33240088b2300d6 0x20ac728803516d2 0x1f5c01984b903a6 0x327c605403580ba) (w 0xc5c6488055189a 0x74c4158035062a 0x1f5c01984b9120a 0x1744aa403580ba)) (q (w 0x20ac17b8cc880ab 0x12e401a8c7d14c6 0x15402e87d70066 0x1c9403b81dc806b) (w 0x3c43d780931046 0xb1c02a859d120e 0x7fc1cb890509ba 0x1fc01984b90966)))) (q (q (q (w 0xd4121824b1302 0x15602e87d703a6 0x2e4449e82b317b9 0x12e401a807b00aa) (w 0xc02e80330fae 0xcac4148b308007 0x120c24289428067 0x1c8404387f4806b)) (q (w 0x14341e3852280ab 0x115404c406b8a16 0x1ee59587da80ef 0xc12049c2450005) (w 0x19640d040a984d6 0xbfc60040ab8822 0x2be2a784b8815b 0x9a059c54f13e9))) (q (q (w 0x153c04d40bb975a 0x2fe51580268137 0x379a060c54f185d 0x153c47540c38a9e) (w 0x31e2a7821e818b 0x33a2067c54f03c1 0x153c1dc40d18a9e 0x35e2a7829c81ab)) (q (w 0x9a06cc54f0cc9 0x253401340db82ba 0x8c1d48bf2804f 0x145c35986bb12d2) (w 0x20043ff8807095e 0x1e943fc87f50fee 0x3152011c5990fe6 0x6f42eb85d50a56)))))) (q (q (q (q (q (w 0x3ae62380d081c7 0x1ffa077c40f0e15 0x12b43598921054a 0x30a2078c7f508ca) (w 0x76c01087f100ee 0x143c02280c30402 0x20043fa80f1005e 0x128460f87f7115a)) (q (w 0x12b435f86771276 0xfdc1f587f902fe 0x11942408b2b0e8a 0x3443b287fd114a) (w 0x115421e87a68043 0x2b5c3fb402f9676 0x28e435985531242 0x201c19c84951776))) (q (q (w 0x843b28465005e 0x3443fc87850192 0x326424f80d680ef 0x30e1a08aaf1676) (w 0x2b417f84bf0319 0x30c0608b7d0f4e 0x34401080770fe2 0x92c02b880080ef)) (q (w 0xd043f889fd1a06 0x12b435f86770646 0x175c29480f0815b 0x11943fb8489015a) (w 0x2cac03b80450042 0x1d143fc817f0ffa 0x31440a940218eca 0x189c3fb80450f0a)))) (q (q (q (w 0x844038bbb0d7e 0x11943a287f902fe 0x8606880770eca 0x1de3b284890fed) (w 0x1e1408980ed1589 0x19dc313861b06be 0x1d1403b84ad0d7e 0x1d9419484650306)) (q (w 0x1de3fc80210fde 0x2b63fe8b2b01a1 0x172c02b8271188d 0x1fdc61587f48193) (w 0x1ffc05780c91002 0x1fe40bf80210fde 0x3443fe8b2b0eca 0x123a03bc0770fe2))) (q (q (w 0x17cc490831314da 0x156425686bf0d66 0x1fdc08d8b5b0912 0x843f784650a52) (w 0x2cac3b287f902fe 0x1de03b87fd01a2 0x248449f867f0fed 0x1afc35986b50be6)) (q (w 0x5fc03b88071776 0x843f7876508ca 0x332010c7450ff2 0x126c2eb8b3b07f6) (w 0x1de1a38b2b08da 0xf1c6818c9b0089 0x154c48f8b711002 0xcfc51b85c70fe2))))) (q (q (q (q (w 0x19dc06884870646 0x37b435a893f0d7e 0x1fe40bb87848193 0x16f407540cd8e8a) (w 0x199a06bc0af1002 0x16c11481e90552 0x103c52988d71a06 0x1ae44ca86bf0cee)) (q (w 0x2bcc05640eb98a6 0x103c560880081db 0x31440928a210812 0x33423287f50f0a) (w 0x1fe43f787f701da 0x84403849b0fa6 0x26540c940f1815a 0x314c07586b90fe2))) (q (q (w 0x3343d287fb081e 0x16c43fa88070612 0xe3c01288011586 0x1fe43e987fd0712) (w 0x3c41a384650276 0x2b440380210936 0x26e2012c0ad15e6 0x1acc044893b12d2)) (q (w 0x107425887210d7e 0x1fd412588ad0812 0x35ac06b80570a4e 0x1fe406684651002) (w 0x3b401287d3015a 0x704628823881af 0x92c57184dd09b2 0x1afc49d840f0fa6)))) (q (q (q (w 0x1f52075c0cd18a6 0x13c402d87f1016a 0x33423284dd0b66 0x2d41e940f18a6a) (w 0x8e412b87f10182 0x3ac62884d90382 0x314c35f893b0fa6 0x108c0788455019a)) (q (w 0x942de87d30042 0x1fe4207853501da 0x136205ac46501ae 0xc601880b111e2) (w 0x136451388f10171 0xc403f8107072e 0x314412b802c8063 0xc40c587f10f0a))) (q (q (w 0x1e943fd807901e2 0x1afc20783890fe6 0xc623280cd18a6 0x14c03a85fd00c9) (w 0x2946b683b30a3a 0x96425180890146 0x2d40188721149a 0x24ec3038969132a)) (q (w 0x314c35f86b30d72 0x4ec0668465081e 0x2b41ec87f90042 0x3b42ce80250fa6) (w 0x30a012c7f501ae 0x2d943ff40318936 0x1b8420a8053821a 0xc440387f50fee))))))) (q (q (q (q (q (q (w 0x1fe40c5833f0e42 0x2d9404f85068063 0x8146b54065980a 0x1ffc05784d509ba) (w 0x1ae4143899500ca 0x1fd40668ded0192 0x126c01740658fee 0x119422a8065100e)) (q (w 0x9405687f90042 0x1961398056805f 0x2bcc018802f0321 0x94056802108ca) (w 0x32402940318f0a 0x1fdc39086e1082a 0x1dc01788070fea 0x843fe80cd08ca))) (q (q (w 0xc43c280250ff2 0x276c187402181da 0x11fc077855905f2 0x1acc49086bf0be6) (w 0xbe62986b9132a 0x175c28783231bf1 0xf1c1e587ff0a52 0x121c01a8807005e)) (q (w 0x1fbc3f987fb0902 0x33462986bf0be6 0xc4c10e8208805f 0x399456c8559061e) (w 0x17742f3863f005e 0x1acc07385f31242 0x103c62988bf0d7e 0x23c04680651002)))) (q (q (q (w 0x1fcc3d287f500aa 0x1fbc3a28125019a 0x2b411687850042 0x9601284650ff2) (w 0x37b44038de1189d 0x288445384090d66 0x1194092802511c2 0x1e1405687f9019a)) (q (w 0x3b43fb80210fde 0x2dec10780ae8043 0x19a012c1f319ce 0x9b46d88a69057e) (w 0x7ac1fc80ce805f 0x2cda018c27d0dea 0x3982029cce50b06 0x1e5202ac7fd1b66))) (q (q (w 0xa4c022806b0122 0x1ff2032c4cb098e 0x13242638599120a 0x309c125805e80d7) (w 0x220c0598c0f08ca 0x132c26483930b2a 0x6ec3e8886917ba 0x2e8202fc85d037a)) (q (w 0x18402f82e30b2a 0x9c69b8d8880bf 0x9cc2104027837a 0x231203bc54518d2) (w 0x135c3a981c1030e 0x21dc1018c690496 0x1324263804506a6 0x21a40de81bb17ba))))) (q (q (q (q (w 0xe3403b830900be 0x1de26584c90722 0x17c03b83231289 0x25141a38d9080ef) (w 0xe4c1c88077102a 0x38ec42e405f80be 0x8d43248697109a 0x135c26a81c1072e)) (q (w 0x2f7443484c9098e 0x17c43d81bd0376 0x1c443b80778406 0x11440a84cb098e) (w 0x13242638027120a 0x1dc022402780d6 0x131c013807110ee 0x221a013c8150996))) (q (q (w 0x340c22c8323128a 0x1afc35c8677132a 0x15ec2ba846518a6 0x2134207806510ee) (w 0x131c05f85951106 0x95c0138869099a 0x21ec0de81bb17ba 0x17e022805500be)) (q (w 0x17c03580bf00a9 0x9e01384cd098e 0x16642cb80bb1105 0x1743fe84cd098e) (w 0x16640664027804e 0x17e013839480ab 0x4a00ac0270029 0x9c0074013804e)))) (q (q (q (w 0x1960138b2a801f 0x1bf2035c02715c9 0x9c5eb4071804e 0x1e60138c9080ef) (w 0x32ca044c0271951 0x9c2b7409f804e 0x2b60138dbc8147 0x3322058c02709f1)) (q (w 0x9c66240b3804e 0x2e60138c18816b 0xc12036c02700d9 0x9c5f140bb804e) (w 0x19e0138066817f 0x1ea054c0270151 0x9c017407b804e 0xbdc04483f8804f))) (q (q (w 0x208438a8d02805f 0x804101880b15be 0x58c422810d0a0a 0x274c312866d142e) (w 0xdcc32286491176 0xbf442140c186ee 0x2d64038859505be 0xb3c3f980db0642)) (q (w 0x242a061c1c101ca 0x2b7c41080c30e2a 0x4343de88368187 0x239c40582390186) (w 0x30e06082370402 0x1c3f9859501b5 0x14e407282cf021a 0x189c371816502c6)))))) (q (q (q (q (q (w 0x145c50b86d9133a 0x8e440580c3108a 0xddc1b980c111ce 0x1e1be837906f6) (w 0x3061ba83730215 0x2112061c3291c11 0x95c060883f1a4a 0x210c01d896f0496)) (q (w 0x2442ca86990d26 0x1841b9837119fe 0x174410878b02fa 0x20e403187f31076) (w 0xdc42b9403b906e 0x20843c5817d06e6 0x20ec03187f300ba 0xee01d80e5106e))) (q (q (w 0x1e2c0be8257000d 0x18c3f9805d1042 0x34d460740079076 0x14045d485150382) (w 0x210c49d89d3107e 0x165434c8693000e 0x2bc41b8cff0122 0xdcc1b8803b107a)) (q (w 0x14f2003c78b00c2 0x274c371850514e2 0x228c207869312d2 0x210c5d4883f106e) (w 0xddc1b983710b2a 0x241426e81d31076 0x1fcc03084fb015e 0xee00387d900c6)))) (q (q (q (w 0x189c1b1843f02c9 0x2dac39340c18cee 0x21c064c07f107e 0x1a6441b84071146) (w 0x1e2c41d837306e2 0x1f6403187f303a6 0x104406440cd800e 0xdc420084071146)) (q (w 0x1646a540c986e6 0xc9c1b182a1107e 0x92c0598b6b06c2 0x91c393880b01aa) (w 0x1fc043898111a2 0x1e2c0be83790f62 0x19dc01d883d1042 0x16544b486e3019a))) (q (q (w 0x1c3ec81d30192 0x18c3f9805d1076 0xbf4038403b80c2 0x39449e8b910566) (w 0x1654421803b02ca 0x20843c5817d00c2 0x18c3f9883b00ba 0x33431380070fb2)) (q (w 0x24c3f84007906e 0x48c0b1403b80c6 0x39c0884071811a 0x2d6405440c9800e) (w 0x362026c07f009a 0x58a066c4f105fa 0xb5c40c40cf916a 0xd8403e871481af))))) (q (q (q (q (w 0xb8c33682db05be 0x92c0b180cf114e 0x83c468824300fe 0xe0e9822d0006) (w 0x1f610980890339 0x84c03e84e105bd 0x34c39e407d9c56 0x19c2378a928113)) (q (w 0x34e02584e904f2 0x26e60289c10135 0x2ca06dc1f107f1 0x244022804d1af2) (w 0x239405f404d80fe 0x115423b84d918f6 0x1b2075c3ed1002 0x1b640080eb169e))) (q (q (w 0x1ac417e82f70029 0x2dca03ec21300fa 0x460088b3f09a6 0x3ae26985a505c1) (w 0x167c4e08b4f0169 0x118c00886b101d6 0x200403e806d00ca 0xb82008c0610b32)) (q (w 0x3cc0e5802f0b4e 0x1842cc880103ae 0x187c2a98ab6805f 0x4c40b180f71b36) (w 0xc82036c895021a 0x2254243806d0b4a 0xb5417e809e80db 0x2b618e8321015a)))) (q (q (q (w 0x13845a788cb0025 0x109c256801108ca 0x236445380f70d66 0x2b4086813102c6) (w 0x21b4400807d00da 0xbc03180b710c2 0x46022879900c2 0xbe4288bf51111)) (q (w 0x18e46c81850959 0x1b60b080710191 0x17a203ec0070bcd 0x1c1c340ad800e) (w 0x2de0038682816b 0x18aa075c0071285 0x1c2ee40ed800e 0x3c60038b5281df))) (q (q (w 0xf82079c0070a41 0x1c01640f5800e 0x3de003813c805b 0xd200fc007003d) (w 0x1c0424035800e 0x21602e8244800f 0x2aa049c05d0125 0x121407b40ab82f6)) (q (w 0xd9a083c8bd095e 0x252084cc7b05ee 0x23420d409583a6 0x3b4077869b0102) (w 0x2062418485006a 0x2f6a004cc8f0011 0x16543ce810b85ee 0x2ee6be80ba8223))))))))) (q (q (q (q (q (q (q (q (w 0x25fc03984610212 0x30843ce805d0062 0x22bc518859509ba 0x1e443c680610f32) (w 0xc635989690496 0x13a406c845718f5 0x1e7417680739b62 0xd8c17180610b2a)) (q (w 0x3084125805d0f12 0x18435f86770062 0x30840888db08063 0x22bc38d82790112) (w 0x12b425784650822 0x1e443c680610062 0x2261b180928063 0x2f6c0f981eb018d))) (q (q (w 0x3382063c347069e 0x2f6c07c81eb03ee 0x3645498cbc81b3 0x1e3c244875f018e) (w 0x152424080610f22 0xc60308c210062 0x165423288cb0f39 0xb72063cabb1842)) (q (w 0x1e43ce803905ee 0x1e1c0dc8c210b2a 0x122406383230652 0x1843c8878f0ebe) (w 0x2a4c24d807a8073 0x1e7417b807b869e 0x18401c8c210b2a 0x31e22b8a608073)))) (q (q (q (w 0x31c2dd80db17e1 0x18465e80c785fa 0x18401c8bdb1842 0xaa41d880588073) (w 0x1acc1b0836318a6 0x17461040598cda 0x18401c80d98f12 0x36606c80608073)) (q (w 0x1e746a382fd0215 0x11461080db8b2a 0x364030879904ae 0xbb201cc0310072) (w 0xe601c80610b2a 0x84406cc2b3007d 0x42649881d31a8e 0x74c6a3806901b1))) (q (q (w 0x32f206cc0311262 0xde030803705fa 0xde01b80d917b5 0xe6206cc2fd1ac1) (w 0x1702085cbdb05ee 0x36408541119226 0x95438d85950f3a 0xc40308037008a)) (q (w 0xde02e87890072 0x1e6412b80db0089 0x18402e8789006e 0x19453440378062) (w 0xdc61040d980ae 0x28cc337403780c2 0x303c1b1856d0a2a 0x184610809301b2))))) (q (q (q (q (w 0x1e7c3c88c2d0062 0x36e17180370072 0x1afc61086770111 0xb8c06d87991822) (w 0x16543ce80370f1a 0x1843c88039185a 0xc8c2d2894e8113 0xfe41b081d70336)) (q (w 0x1afc3c386771c56 0xdc3c784af1232 0x30b43cf85950f3a 0x24c04487910072) (w 0x22ba01bc0611842 0x1e7401b84090096 0x1843c880310b2a 0x26c26889508063))) (q (q (w 0x15c0328db0806f 0x13e027807a8073 0xe601c82bf01b1 0x15e0f981f702a1) (w 0x136426a8047015d 0x184013845500ca 0x20c5c8402789d2 0x1960e984e5008f)) (q (w 0xfa041c00d1425 0x24c40e9820d00f2 0xf9c04a8076807f 0x166406287f5004e) (w 0x1ac071402780c2 0x1946664077869e 0x1fd406280af153a 0xcc203cc0610b32)))) (q (q (q (w 0x20a044ca9d00ca 0x330c6a38b9100ae 0x74c03c80890107 0x166406287f500ba) (w 0x174041407980c2 0x20e03081d3015e 0x118450980990019 0x2bc02e8d471722)) (q (w 0x1e2006c06103a6 0xacc6664027804e 0x2fa03cc2e105be 0x2fa044c2d300f6) (w 0x22416e809985ee 0xcac42b8cbb00f2 0x14402e80c50092 0x18440685990fea))) (q (q (w 0x2264248027008a 0x734062809911bd 0x214204cc5990fea 0x26e12582570096) (w 0x19b4170865f0cad 0x102404d83610132 0x2244638915020e 0x1ecc42580e50192)) (q (w 0x16643fa8051018a 0x211c3a5880d017a 0xc4045884900c2 0x235a045c027008a) (w 0x43c4288d1705c6 0x19b403c8457196a 0xcac42b8cbb114e 0x22c0b086250462)))))) (q (q (q (q (q (w 0x3142cc87f500a2 0x9c022880d017a 0x1e603080311092 0x22422b88cb017d) (w 0xcac42b8cbb00f2 0x22c0b086250462 0x16643fa8051018a 0x184018880d017a)) (q (w 0x1e64248027008a 0x26c2f58409020d 0x1ecc4258251049a 0xb8c03d8d168113) (w 0xd8c0e0804910ae 0x22411c8361166a 0x191c33686b316aa 0x1e44708623114e))) (q (q (w 0x3143fa805d00a2 0xc4030880d0b32 0x1d2c0228849108e 0xbf46664027804e) (w 0x287c1f4404985ee 0x75c0e687b5013e 0x12401383f91c56 0x1fd2013c061018a)) (q (w 0x9e03080270b32 0x345c024c457021d 0x1e608f80ee80a3 0x1dc044c0af0db5) (w 0x38d203bc061138a 0x1dc045c6c104f2 0x1842ca80d30ef6 0x35d463d80668133)))) (q (q (q (w 0x26444d84e9196a 0x374a04cc0610b2a 0x18c44a80c7009e 0x13e03085951126) (w 0x3664063807700cd 0x13c04c8afd1ae6 0x12b46f684810912 0x3e4033404f80c2)) (q (w 0x12c2748cb518f6 0x39c04085568097 0x18e0b18161011e 0x120424384890131) (w 0x206047855680ef 0x22204dc11502a6 0x226c04c806b1626 0x12c03085950ef6))) (q (q (w 0x4945a6881c80d7 0x2040b14089821a 0x204044808a8103 0x1cdc03b809b0ef6) (w 0x9c018804b0f96 0x346a03bc0610b2a 0x5942c980e90192 0x35c5a6804d0022)) (q (w 0xec08681250952 0xc4013807100ba 0x1842ca88930f86 0x18e20680628117) (w 0x18c045c08b1b39 0x248403b87c30e66 0x1afc359862712d2 0x184204840d009e))))) (q (q (q (q (w 0xba027c0270062 0x35c5a6804d0022 0xc408681250952 0x2a41234011804e) (w 0x39402281d3008e 0x28840b0807f0122 0xbe25886bf0c4e 0x1ccc01780111b39)) (q (w 0x165401380311126 0x25a402e803b00c2 0x19a008c4b10d66 0x2e463d846d14a2) (w 0x18e02584e9196a 0x223400484ed14b1 0x100c5fa8397078e 0x22440e804d080a))) (q (q (w 0x494086802700c6 0x31c066404d8062 0x1c8c5a6806700c7 0x434092804d15fa) (w 0x13603085950062 0xbc57e809500cd 0x24407280451afa 0x134510816100fe)) (q (w 0x189c03080270062 0x12c435989690d7e 0x31ec03180a280ef 0xf43bd84e9196a) (w 0x9c2ca802f022a 0x5a044c0610062 0x13a465a8c7b00c6 0x4403b808915fa)))) (q (q (q (w 0x2a3a008c061009e 0xffc02280030186 0x11f404887310ab2 0x54c6f1802f08f6) (w 0x189c2078489022a 0x1acc49086bf0be6 0x18c059400398a6 0xc6c18e8289002f)) (q (w 0xbc191810d007a 0x103c3bd871901ba 0xf662986bf0cee 0x4c0eb83231afd) (w 0x299426d80dd169a 0x13e057888d102e 0x27c0e681fb09b1 0x142a03bcb4d0146))) (q (q (w 0x48428a80450106 0xe6c1d7820b05f2 0x37434586cf0c7e 0x1ea440e80c901e2) (w 0xf1c1cb804f00ee 0x10145fa80e501d2 0x1842ca8165176a 0x103c29a805d0076)) (q (w 0x1acc4b4893b0cee 0x189c03886b9132a 0x4340138c530d7e 0x192027c031024a) (w 0x91c17180a9001a 0x57c02281d30182 0xbc027807f0122 0x14d402e803b0062))))))) (q (q (q (q (q (q (w 0x9c62986bf081e 0x2d3400b831c801b 0x2bf408681250e46 0xf400680dd0646) (w 0x18401885950006 0x1afc33b805d0076 0x2ea001c02718a6 0x2440728045008e)) (q (w 0xc510816100fe 0x1afc313840f0062 0xe008802718a6 0x361b180fb0149) (w 0x11c4bf84e9060d 0x11406b897d1722 0xe5c006825504c6 0x25a4055840501ca))) (q (q (w 0x1acc23a86770c0e 0x12c44b581250d7e 0xc20880870dc2 0x17401d80270062) (w 0x12f44be8c8e8007 0x91c03480970742 0x11406b81d3008e 0x2384125825501ca)) (q (w 0xec31380fd014e 0x9c043809d00ba 0x96c03a400d8062 0x10430280a50142) (w 0x19f4543839b0c46 0xf3407584750c06 0x10141cf84af020e 0x358c34c86bf1ada)))) (q (q (q (w 0x32008c411010e 0x21c00880fd04c6 0xec01380310822 0xc234846700ba) (w 0x19a40d2833a801b 0x121c24280f7000e 0x19f4075401181d2 0x1014201839b0792)) (q (w 0x4425786b312d2 0x3fc1b1835f04ba 0x1c4470816501d2 0x11a423386770c4e) (w 0x26f2008c40f1ac6 0x98412e84e701e6 0x14ec1148058802f 0x19b400b83610a7a))) (q (q (w 0x58c1cd88a7000a 0x121c23a867d0d96 0xe7c25780eb01da 0x1bb4202840317ea) (w 0x119c00886990d7e 0x14ea002c40f08d2 0x1a643768bf301e6 0x3fc458833a8023)) (q (w 0x189c1b0836305d6 0x582008c0110cee 0x139c08f853d0c3a 0x68c0d380c9015a) (w 0x19a4365839b0022 0xd407b80ed0cfa 0x119c2438489090a 0x23c046840f08d2))))) (q (q (q (q (w 0x1f2c0df4011800a 0xb8c17582ef0b76 0x19dc4ca836106c6 0x28c435f86b909ba) (w 0x11a42328011095e 0x92c4b24011881e 0x1fc04880450022 0x32a002c595000a)) (q (w 0xb8c0808c7d0506 0x74c123824b06c6 0x10ac31088a70cda 0x11400380ef02c2) (w 0x121403f8091011a 0x1e4bc8469006a 0xe6c003812300f1 0x1e23480350cfa))) (q (q (w 0x31f42bb82830ab5 0x33c02282e305d6 0x42400440118472 0x7fc6a381fb015e) (w 0x82a004c06112fe 0x93411d8b5716aa 0x441258009008a 0xf1c2398475096e)) (q (w 0x100c5fa83970052 0x191c34a866d080a 0x187c31188a70dde 0x404780e902ca) (w 0x17401d8595000e 0x121c0308031004e 0xd431d8679016e 0x11a424280b50de2)))) (q (q (q (w 0x19a000c00308ce 0x1f0c3e580c705ce 0x120424380010f9e 0xc00284650b2a) (w 0xc4013805d0076 0x22c399400180c2 0x25a435f86270062 0xbdc35e40078d66)) (q (w 0x1343bd8a511b62 0x1654040809b000e 0x14006846908ca 0x9c02e803b0006) (w 0x1afc31380610062 0x12bc359892112d2 0xbdc03340018002 0x1f0c3e58a511b62))) (q (q (w 0x1423285950002 0x9c02e803b0006 0x1f22000c0610062 0x143c6a482410ee6) (w 0x1ac29280b1003e 0x12c39b888d0e5e 0x17401d80610b2a 0x2d3c4658330800f)) (q (w 0x1c4498889112a 0x642a983c701ea 0x155c23d8ad908fa 0x1b430f896f127e) (w 0x102400684650b2a 0x4252840b01ee 0x11a402e803b000a 0xc4013800308ce)))))) (q (q (q (q (q (w 0x8ec132400780c2 0x6a4175820b06c6 0x9cc39b4009835a 0x25fc6a380d709d2) (w 0x242c11385c68023 0x19b415687c50366 0x59430f893f114e 0xbbc0218104802f)) (q (w 0x182c15680e1002e 0x1884307861f127e 0x5e0b288a70cda 0x6c20383cb0011) (w 0xcec1578105003a 0x261b1835f0446 0x661258b571b89 0x70c00883970055))) (q (q (w 0xd8410e8237008a 0xbbc08181b30032 0x5c00482e305d6 0x183c32386950cda) (w 0x5943108623114e 0x45406480ad011e 0x1c0928123023e 0x1400685950b32)) (q (w 0x184018805d0076 0x11a423380b7094a 0x19a432786410c72 0x9c000840b01ee) (w 0x12c3e540078006 0x420480070f86 0x17401d8003000a 0x1842ca80270062)))) (q (q (q (w 0x145424381108003 0xd6c6078409100e 0x37c2b681f300de 0x20046b58a691b62) (w 0x8c64e87ee8007 0x92c2cc85bd1662 0x161af832306c6 0x3274012849719a1)) (q (w 0x39c03e400781a2 0x238445881b3011e 0x201c00387ef16aa 0x98412e8323000a) (w 0xd8c1af80450496 0x16643d282e311ae 0x1e9a002c0710a6a 0x1b408340078fb6))) (q (q (w 0x19d409288a7122a 0x2d041af87ef0cda 0x17c29485d70646 0x2bc2c284d9073a) (w 0x13c452e8a0303da 0xc424082e70606 0xd64001840f0f4a 0x166400080d10042)) (q (w 0x26171802700c2 0x1afc33b86270009 0x201a002c40f095e 0xc400284870012) (w 0x841ac8003004e 0x1842cc800101a2 0xcc01b87ee800b 0x95c33b893f008a))))) (q (q (q (q (w 0x8c35f86b50496 0x201c24384af1462 0x14d42cc802101a2 0x13c400384dd081e) (w 0xd6400180050b76 0x401080d1004e 0xda2001c0610b32 0x1ad4125893f161e)) (q (w 0x201c24384af1462 0x15b426e840f000e 0x36c42dc85bb1002 0x1e9a002c0211a12) (w 0xec684800505fe 0x406880210006 0x60308599004e 0x13745c8805b0089))) (q (q (w 0x232c59c846508ae 0x9c20787b905ee 0x16643fb80c70126 0x1842ca800110ca) (w 0x13a463d87b88007 0x31c0018861196a 0x43fb859510ca 0x1ee2001c0610b32)) (q (w 0x142002c2f705fa 0x1840e98b9107f2 0x2602482de800f 0x13a4195818910c1) (w 0x1404f8c7b101e 0x32d43d68d0e801b 0x240e0800d01ca 0x1c02280910126)))) (q (q (q (w 0x160188027000a 0x219c00280630f71 0x43fb88650006 0x603085950b32) (w 0x54009800f0cd5 0x36c4497400380c6 0x121c2468d9708ca 0x11b46358b9e800b)) (q (w 0x232c03d858708ae 0x1c0228005110a 0x130c262802705ee 0x6c40d581af0706) (w 0x220442d83850702 0x43fd80930b2a 0x220400180610b32 0x42cc87fb0b2a))) (q (q (w 0x1cc030400180c2 0x304401686be8007 0x121c001875704ae 0x1d443a680930b7a) (w 0x11404880010e7e 0xe0188027000e 0x358c39d807b0e81 0x244000874d081e)) (q (w 0x2fa002c031004e 0x32d427482df18f6 0x1d7406380050eae 0x400380450006) (w 0xbdc17e87408007 0x18463a80010006 0x16643a240038002 0x603080010006)))))))) (q (q (w 0x165443882f7000d 0x16643fc80d519ca 0x3392001c00100c2 0x1c1f3800585ee) (w 0x16643fc859510e2 0xe001800100c2 0x70417180091a2d 0x1744138239019e)) (q (w 0x191c17a85990ff2 0x165443882a30c46 0x20440928003008a 0x184013803110b2) (w 0x98002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,794656),(1,12483682336),(2,1121498024323121248),(3,136901547188399),(4,12482641952),(5,95665095450673),(19,639008),(24,262174),(28,136905372377264),(31,842273747444818088),(34,1425454),(41,9187523484437898920032),(42,12214755361),(43,136901077360809),(46,1581239),(48,114),(49,1121496924610175091),(66,12281446447),(103,19647110820264355939172366),(377,1360182748199043086),(378,6442835983),(475,100617126264878),(508,1121499123901980838),(803,3481903),(1221,85768349671451),(1256,1572897),(1446,842273747780214938),(1473,1360178899908419598),(1649,12214755424),(1650,12080971872),(1653,16643940448),(1699,101167352119471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1967033 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0xe4274806300a5 0x24125825710da 0xc022859510e2 0x16643fc805d104e) (w 0x3392001c00100c2 0x1842ca887100c6 0x21b2006c0010013 0x6e401c803f0016)) (q (w 0x1842ca8871001a 0x402e88270006 0x262c5a680088017 0xc08680010062) (w 0x351c0e082f28013 0x191c2ca887107f2 0x58c067862305c6 0xc4030800b0012))) (q (q (w 0x402e88270006 0x1fc04883b68017 0x338c01380310016 0xfe2005c00100c2) (w 0xb8c43886471706 0x58c06785950c46 0x16643fc80850012 0xc4030804505ea)) (q (w 0x2c12580030002 0x1c02b80048007 0x33ac00080030016 0x4671800100c2) (w 0x17402a400180c2 0x806113a2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h59 h76 h86 h95 h97 h107 h111 h115 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1967033 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4046,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1023,(R (R Z1979 u47 47) u55 55),Z3378⟩,⟨⟨Z302,Z4149,Z302,Z302⟩,(R Z1234 u86 86),Z2329,Z3637⟩,⟨Z581,Z1438,(R (R Z2722 u55 55) u61 61),Z3860⟩,⟨Z792,(R u34 Z1721 34),Z2998,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4065,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),(R (R Z2059 u103 103) u112 112),Z3463⟩,⟨Z375,Z1288,(R (R Z2378 u109 109) u112 112),Z3704⟩,⟨Z632,(R (R Z1499 u95 95) u125 125),Z2778,Z3901⟩,⟨(R u82 (R u65 Z866 65) 82),(R u115 (R u107 Z1792 107) 115),(R u59 Z3074 59),Z3981⟩⟩,⟨⟨⟨Z146,Z4097,Z146,Z146⟩,(R Z1176 u95 95),(R u98 Z2148 98),Z3525⟩,⟨(R u1 Z420 1),(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨Z695,Z1530,Z2898,(R Z3921 u76 76)⟩,⟨Z917,(R u98 Z1837 98),(R (R Z3198 u61 61) u64 64),Z4008⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4129 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1200,(R u111 (R u107 Z2214 107) 111),Z3591⟩,⟨(R Z484 u2 2),(R (R Z1393 u95 95) u123 123),Z2665,Z3823⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z2948,Z3942⟩,⟨(R u18 Z973 18),(R u34 Z1917 34),Z3319,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4050,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1046,Z2011,Z3405⟩,⟨⟨Z310,Z4158,Z310,Z310⟩,Z1262,Z2333,Z3644⟩,⟨Z590,Z1447,Z2733,Z3873⟩,⟨Z797,(R u98 Z1735 98),Z3007,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4071,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),Z2070,Z3488⟩,⟨Z393,(R u18 Z1299 18),Z2453,Z3738⟩,⟨Z638,Z1503,Z2787,(R Z3906 u103 103)⟩,⟨(R u18 Z891 18),(R u34 Z1802 34),(R u59 Z3081 59),Z3985⟩⟩,⟨⟨⟨Z177,(R (R Z4105 u103 103) u112 112),Z177,Z177⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3542⟩,⟨(R u1 Z426 1),(R u59 Z1350 59),(R u98 (R u82 Z2583 82) 98),Z3793⟩,⟨Z711,Z1538,(R Z2908 u119 119),(R Z3925 u76 76)⟩,⟨(R u115 Z950 115),Z1854,Z3220,Z4012⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4134 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1213,Z2241,Z3604⟩,⟨Z517,Z1404,(R u115 Z2678 115),Z3830⟩,⟨Z777,(R (R Z1654 u95 95) u128 128),(R (R Z2961 u123 123) u125 125),Z3946⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z3327,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4056 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,Z2020,Z3439⟩,⟨⟨Z320,Z4162,Z320,Z320⟩,Z1271,Z2343,Z3680⟩,⟨Z620,(R (R Z1471 u31 31) u61 61),(R Z2751 u125 125),Z3878⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u98 Z1740 98),Z3016,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4076,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1132,(R u107 Z2106 107),Z3495⟩,⟨Z401,(R u18 Z1306 18),(R (R Z2460 u47 47) u64 64),Z3756⟩,⟨Z652,Z1510,(R Z2804 u86 86),Z3913⟩,⟨(R u18 Z898 18),(R u34 Z1813 34),Z3113,Z3989⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4110 u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1187,(R u111 (R u107 Z2197 107) 111),Z3553⟩,⟨(R u65 Z446 65),(R Z1362 u31 31),(R u115 Z2624 115),Z3801⟩,⟨Z718,(R Z1547 u86 86),(R u59 Z2914 59),(R Z3932 u76 76)⟩,⟨Z960,Z1874,(R (R Z3224 u125 125) u128 128),Z4016⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4139 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1217,(R (R Z2275 u76 76) u112 112),Z3616⟩,⟨(R u107 Z554 107),Z1413,(R u115 Z2682 115),Z3847⟩,⟨Z781,(R u34 (R u1 Z1663 1) 34),Z2977,(R Z3952 u112 112)⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z3337,Z4035⟩⟩⟩,⟨⟨⟨⟨Z88,Z4061,Z88,Z88⟩,(R Z1074 u86 86),Z2031,Z3456⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4166,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1280,Z2374,Z3688⟩,⟨Z627,(R (R Z1495 u95 95) u125 125),Z2761,Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),Z1753,(R u63 (R u59 Z3031 59) 63),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4083 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2131 34),Z3506⟩,⟨Z405,(R u82 Z1323 82),(R Z2512 u51 51),Z3761⟩,⟨(R (R Z670 u79 79) u109 109),Z1516,(R (R Z2881 u55 55) u64 64),Z3917⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),(R (R Z3120 u123 123) u128 128),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4124 u109 109) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,(R u107 Z2205 107),Z3575⟩,⟨(R u65 Z452 65),Z1381,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3809⟩,⟨Z722,Z1606,(R u59 Z2928 59),(R Z3937 u76 76)⟩,⟨Z964,Z1905,(R Z3228 u125 125),Z4020⟩⟩,⟨⟨⟨Z288,Z4145,Z288,Z288⟩,Z1227,(R (R Z2297 u47 47) u61 61),Z3620⟩,⟨Z569,Z1425,Z2699,Z3854⟩,⟨Z785,(R u34 Z1714 34),Z2992,Z3958⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),Z3351,(R Z4041 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4047,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1038,(R (R Z1982 u47 47) u55 55),Z3380⟩,⟨⟨Z307,Z4150,Z307,Z307⟩,Z1235,Z2330,Z3639⟩,⟨Z585,(R Z1441 u76 76),(R (R Z2724 u55 55) u61 61),Z3861⟩,⟨Z793,(R u34 Z1724 34),Z3001,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4067 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),(R (R Z2061 u103 103) u112 112),Z3464⟩,⟨Z377,(R u18 Z1290 18),(R (R Z2379 u109 109) u112 112),Z3706⟩,⟨Z633,Z1500,Z2779,Z3902⟩,⟨(R u18 Z886 18),Z1799,(R u59 Z3075 59),Z3982⟩⟩,⟨⟨⟨Z149,Z4099,Z149,Z149⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3536⟩,⟨(R u1 Z421 1),(R u82 Z1334 82),(R u34 (R u18 Z2560 18) 34),Z3767⟩,⟨Z701,Z1532,Z2901,(R Z3922 u76 76)⟩,⟨(R Z939 u51 51),(R u98 Z1839 98),(R (R Z3199 u61 61) u64 64),Z4009⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4130 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1202,(R (R u107 Z2220 107) u123 123),Z3595⟩,⟨(R (R Z509 u66 66) u76 76),Z1394,Z2666,Z3826⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2958,Z3943⟩,⟨(R u18 Z974 18),(R u34 Z1918 34),Z3321,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4051,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1048,Z2013,Z3420⟩,⟨⟨Z314,Z4159,Z314,Z314⟩,Z1264,Z2339,Z3651⟩,⟨Z591,Z1455,(R (R Z2747 u119 119) u125 125),Z3874⟩,⟨Z817,(R u98 Z1736 98),Z3010,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z113,Z4072,Z113,Z113⟩,(R u18 Z1095 18),Z2083,Z3489⟩,⟨Z394,(R u18 Z1302 18),(R (R Z2456 u47 47) u64 64),Z3739⟩,⟨Z639,Z1504,Z2793,(R Z3908 u109 109)⟩,⟨(R u18 Z893 18),(R u34 Z1803 34),Z3085,Z3986⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4106 u103 103),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1182,(R u98 Z2161 98),Z3543⟩,⟨Z429,(R u59 Z1351 59),(R u98 (R u82 Z2586 82) 98),Z3794⟩,⟨Z713,Z1539,(R (R Z2909 u119 119) u128 128),(R (R Z3928 u76 76) u103 103)⟩,⟨Z951,Z1866,Z3221,Z4013⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4136 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1214,Z2242,Z3613⟩,⟨Z518,Z1406,(R u115 Z2679 115),Z3831⟩,⟨Z778,(R (R Z1655 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),Z3947⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z3328,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4057,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1069,Z2021,Z3445⟩,⟨⟨Z329,Z4163,Z329,Z329⟩,Z1273,Z2344,Z3682⟩,⟨Z621,(R (R Z1473 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),Z3017,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4077,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,Z2117,Z3496⟩,⟨Z402,(R u82 Z1316 82),(R Z2461 u64 64),Z3758⟩,⟨(R (R Z666 u79 79) u109 109),Z1512,(R Z2805 u86 86),Z3914⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),Z3117,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4111 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1189,(R u107 Z2198 107),Z3560⟩,⟨(R u65 Z447 65),Z1369,(R u115 Z2636 115),Z3803⟩,⟨Z719,(R Z1550 u86 86),(R u59 Z2915 59),(R Z3933 u76 76)⟩,⟨(R u115 Z961 115),Z1888,(R (R Z3225 u125 125) u128 128),Z4017⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4140 u112 112),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1218,Z2281,Z3617⟩,⟨(R u107 Z558 107),Z1418,(R u115 Z2683 115),Z3848⟩,⟨Z782,(R u34 (R u1 Z1666 1) 34),Z2978,Z3954⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z3339,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4062,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1077 18),Z2034,Z3458⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4167,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1282,Z2375,Z3690⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),Z2762,(R Z3897 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1770 u43 43) u51 51),(R u59 (R (R Z3042 u43 43) u51 51) 59),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4085 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2132 34),Z3517⟩,⟨(R u1 Z408 1),(R u82 Z1325 82),(R u115 Z2525 115),Z3762⟩,⟨Z671,Z1525,(R (R Z2883 u55 55) u64 64),(R Z3918 u76 76)⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),(R (R Z3122 u123 123) u128 128),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4125 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1196,(R u111 (R u107 Z2207 107) 111),Z3579⟩,⟨Z455,(R (R Z1389 u95 95) u123 123),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3813⟩,⟨Z723,Z1617,(R Z2937 u61 61),(R Z3938 u76 76)⟩,⟨Z970,(R u34 Z1910 34),(R Z3229 u128 128),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4146,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1228,(R (R Z2299 u47 47) u61 61),Z3632⟩,⟨Z573,Z1427,Z2700,Z3855⟩,⟨Z786,(R u34 Z1715 34),Z2994,Z3959⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),Z3359,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4048,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1043,(R (R Z1983 u47 47) u55 55),Z3395⟩,⟨⟨Z308,Z4151,Z308,Z308⟩,Z1259,Z2331,Z3641⟩,⟨Z586,(R Z1444 u76 76),(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨Z795,(R u34 Z1726 34),Z3003,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4069 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1088 18),(R (R Z2062 u103 103) u112 112),Z3465⟩,⟨Z378,(R u18 Z1293 18),Z2446,Z3733⟩,⟨Z634,Z1501,Z2781,Z3903⟩,⟨(R u18 Z887 18),(R u34 Z1800 34),(R u59 Z3079 59),Z3983⟩⟩,⟨⟨⟨Z150,Z4101,Z150,Z150⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3538⟩,⟨(R u1 Z423 1),Z1337,(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨Z707,Z1533,(R (R Z2906 u119 119) u128 128),(R Z3923 u76 76)⟩,⟨(R Z941 u51 51),Z1850,(R (R Z3200 u61 61) u64 64),Z4010⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4131 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1205,Z2223,Z3596⟩,⟨Z512,Z1400,(R Z2670 u51 51),Z3827⟩,⟨(R (R Z749 u31 31) u47 47),Z1643,(R (R Z2959 u123 123) u125 125),Z3944⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z3323,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4053 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1063,Z2016,Z3427⟩,⟨⟨Z315,Z4160,Z315,Z315⟩,Z1265,Z2341,Z3654⟩,⟨Z618,(R (R Z1469 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3875⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u98 Z1737 98),Z3013,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4074,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R Z2088 u43 43),Z3491⟩,⟨Z399,(R u18 Z1303 18),(R (R Z2458 u47 47) u64 64),Z3741⟩,⟨Z643,Z1507,(R Z2801 u86 86),(R Z3909 u112 112)⟩,⟨(R u18 Z894 18),(R u34 Z1810 34),(R Z3097 u64 64),Z3987⟩⟩,⟨⟨⟨Z194,(R Z4107 u103 103),Z194,Z194⟩,Z1184,(R u98 Z2163 98),Z3545⟩,⟨(R u65 Z437 65),(R u59 Z1357 59),(R u98 (R u82 Z2587 82) 98),Z3799⟩,⟨Z716,Z1542,(R (R Z2910 u119 119) u128 128),(R (R Z3930 u76 76) u109 109)⟩,⟨(R u115 Z952 115),Z1867,Z3222,Z4014⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4137 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1215,(R u107 Z2252 107),Z3614⟩,⟨Z520,Z1407,(R u115 Z2680 115),Z3832⟩,⟨Z779,(R (R Z1656 u95 95) u128 128),Z2965,(R Z3949 u103 103)⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z3333,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1070 u86 86),Z2025,Z3446⟩,⟨⟨Z332,Z4164,Z332,Z332⟩,Z1274,Z2345,Z3684⟩,⟨Z622,Z1478,Z2753,Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u59 Z3019 59) 63),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3498⟩,⟨Z403,(R u82 Z1319 82),Z2488,Z3759⟩,⟨(R (R Z667 u79 79) u109 109),Z1513,Z2859,Z3915⟩,⟨(R u82 Z901 82),Z1824,(R (R Z3118 u123 123) u128 128),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4112 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1190,(R u111 (R u107 Z2201 107) 111),Z3561⟩,⟨(R u65 Z449 65),Z1370,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3806⟩,⟨Z720,(R Z1551 u86 86),Z2922,(R Z3935 u76 76)⟩,⟨(R u115 Z962 115),(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R Z3226 u125 125) u128 128),Z4018⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4143,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1225,Z2285,Z3618⟩,⟨(R (R Z559 u76 76) u79 79),Z1421,Z2691,Z3849⟩,⟨Z783,(R u34 (R u1 Z1668 1) 34),Z2989,Z3956⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),Z3341,(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4063,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1081 18),Z2053,Z3460⟩,⟨Z353,Z1285,(R (R Z2376 u109 109) u112 112),Z3697⟩,⟨Z630,(R (R Z1497 u95 95) u125 125),Z2768,Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),(R u115 (R u107 Z1780 107) 115),Z3071,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1156,(R u34 Z2137 34),Z3521⟩,⟨(R u1 Z411 1),(R u82 Z1328 82),(R Z2539 u97 97),Z3763⟩,⟨Z677,Z1527,(R (R Z2884 u55 55) u64 64),(R (R Z3919 u76 76) u79 79)⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),Z3177,Z4003⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4126 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1197,(R u111 (R u107 Z2209 107) 111),Z3582⟩,⟨Z459,(R (R Z1390 u95 95) u123 123),Z2647,Z3816⟩,⟨Z726,Z1620,Z2946,(R Z3939 u76 76)⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),Z3317,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4147,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R Z1230 u86 86),(R (R Z2300 u47 47) u61 61),Z3633⟩,⟨Z574,Z1429,Z2710,Z3856⟩,⟨Z787,(R u34 Z1716 34),Z2995,Z3960⟩,⟨(R u82 Z1012 82),Z1955,Z3373,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4049,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1044,(R (R Z1984 u47 47) u55 55),Z3399⟩,⟨⟨Z309,Z4152,Z309,Z309⟩,Z1260,Z2332,Z3642⟩,⟨Z588,(R Z1446 u76 76),Z2732,Z3868⟩,⟨Z796,(R u34 (R Z1729 u2 2) 34),Z3004,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4070 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),Z2064,Z3467⟩,⟨Z388,(R u18 Z1297 18),Z2450,Z3735⟩,⟨Z637,Z1502,Z2782,Z3904⟩,⟨(R u18 Z890 18),(R u34 Z1801 34),(R u59 Z3080 59),Z3984⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z4104 u103 103) u109 109),(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3540⟩,⟨(R u1 Z424 1),Z1341,(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨Z709,Z1536,(R (R Z2907 u119 119) u128 128),(R Z3924 u76 76)⟩,⟨Z948,Z1852,(R (R Z3201 u61 61) u64 64),Z4011⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4132 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1208,Z2236,Z3602⟩,⟨Z513,Z1401,(R Z2671 u51 51),Z3829⟩,⟨(R (R Z750 u31 31) u47 47),Z1649,(R (R Z2960 u123 123) u125 125),Z3945⟩,⟨(R u18 Z983 18),(R u34 Z1924 34),Z3325,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4055 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,Z2019,Z3434⟩,⟨⟨Z318,Z4161,Z318,Z318⟩,Z1268,Z2342,Z3661⟩,⟨Z619,(R (R Z1470 u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z3877⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u98 Z1739 98),Z3015,(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4075,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1130,(R u107 Z2093 107),Z3493⟩,⟨Z400,(R u18 Z1305 18),(R (R Z2459 u47 47) u64 64),Z3745⟩,⟨Z650,Z1509,(R Z2802 u86 86),Z3911⟩,⟨(R u18 Z896 18),(R u34 Z1811 34),Z3111,Z3988⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4109 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1186,Z2166,Z3551⟩,⟨(R u65 Z443 65),(R u59 Z1361 59),(R u115 Z2623 115),Z3800⟩,⟨Z717,Z1545,Z2912,(R (R Z3931 u76 76) u112 112)⟩,⟨(R u115 Z953 115),Z1872,Z3223,Z4015⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4138 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1216,(R u107 Z2257 107),Z3615⟩,⟨(R Z536 u43 43),Z1411,(R u115 Z2681 115),Z3835⟩,⟨Z780,(R (R Z1657 u95 95) u128 128),Z2966,(R Z3951 u109 109)⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z3335,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4060,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1072 u86 86),Z2028,Z3452⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4165,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1277,Z2354,Z3686⟩,⟨Z625,Z1490,Z2755,(R Z3895 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,(R u63 (R u59 Z3025 59) 63),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4079 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2125 34),Z3500⟩,⟨Z404,(R u82 Z1322 82),(R Z2511 u51 51),Z3760⟩,⟨(R (R Z668 u79 79) u109 109),Z1515,(R (R Z2880 u55 55) u64 64),Z3916⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),(R (R Z3119 u123 123) u128 128),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4113 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1191,(R u111 (R u107 Z2203 107) 111),Z3572⟩,⟨(R u65 Z450 65),Z1375,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3808⟩,⟨Z721,(R Z1552 u86 86),(R u59 Z2926 59),(R Z3936 u76 76)⟩,⟨(R u115 Z963 115),(R (R (R Z1904 u97 97) u103 103) u109 109),(R (R Z3227 u125 125) u128 128),Z4019⟩⟩,⟨⟨⟨Z275,Z4144,Z275,Z275⟩,Z1226,Z2294,Z3619⟩,⟨Z568,Z1424,Z2693,Z3850⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),Z2991,Z3957⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z3345,(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4064,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1082 18),Z2056,Z3462⟩,⟨Z361,Z1286,(R (R Z2377 u109 109) u112 112),Z3703⟩,⟨Z631,(R Z1498 u125 125),Z2776,Z3900⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z1781 107),(R u59 Z3073 59),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z139,Z4095,Z139,Z139⟩,Z1161,(R u98 Z2145 98),Z3524⟩,⟨(R u1 Z417 1),(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3764⟩,⟨Z694,Z1529,(R Z2885 u64 64),(R Z3920 u76 76)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u98 Z1836 98),Z3197,Z4007⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4128 u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1198,(R u107 Z2211 107),Z3589⟩,⟨Z462,(R (R Z1392 u95 95) u123 123),Z2664,Z3817⟩,⟨Z735,(R (R Z1629 u31 31) u64 64),Z2947,(R Z3940 u79 79)⟩,⟨(R u18 Z972 18),(R u34 Z1912 34),Z3318,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z300,Z4148,Z300,Z300⟩,(R Z1231 u86 86),(R (R Z2302 u47 47) u61 61),Z3635⟩,⟨Z575,Z1433,(R (R Z2721 u55 55) u61 61),Z3857⟩,⟨Z790,(R u34 Z1720 34),Z2997,(R Z3961 u79 79)⟩,⟨Z1021,Z1971,Z3375,Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
