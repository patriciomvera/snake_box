import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2577922 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101167352135846) (lf 2007269) (lf 123155772080156)) (node (lf 1253401) (lf 1597507) (lf 134156727894226) (lf 13087752250)) (node (lf 88521357631633) (lf 113813078204559) (lf 3522847) (lf 131957099724906)) (node (lf 12684992683) (lf 15101272217) (lf 3309933) (lf 12684992683))) (node (node (lf 95118293082253) (lf 106115288719529) (lf 136904835915977) (lf 136350046027806)) (node (lf 102815008792731) (lf 1630279) (lf 1693419988130267192) (lf 128655746220096)) (node (lf 1859747) (lf 123709085573265) (lf 3408183) (lf 1859747)) (node (lf 96768768688294) (lf 120410617757850) (lf 3506553) (lf 96768768688294))) (node (node (lf 113811198828687) (lf 103916399648923) (lf 132507057873101) (lf 15033720928)) (node (lf 18144022454295) (lf 14564335817) (lf 1139544861982818492) (lf 123159127523406)) (node (lf 127005875314855) (lf 6241820755) (lf 3522881) (lf 127005875314855)) (node (lf 132504104607919) (lf 139103053766861) (lf 105562780467216) (lf 132504104607919))) (node (node (lf 5570256915) (lf 68723839311901) (lf 647215) (lf 128654538260526)) (node (lf 18144022437905) (lf 7315628109) (lf 3350935) (lf 128657893703776)) (node (lf 58827831894059) (lf 14497235142) (lf 3490139) (lf 58827831894059)) (node (lf 1089971177462849698) (lf 15101305049) (lf 13087473688) (lf 1089971177462849698)))) (node (node (node (lf 2617368583) (lf 1515577) (lf 7047274535) (lf 138548935098396)) (node (lf 119309428007063) (lf 1630403) (lf 2007157) (lf 12483076154)) (node (lf 88521223381137) (lf 113813011087502) (lf 3309861) (lf 138554572243056)) (node (lf 15906250925) (lf 9150593986187708924056) (lf 3482023) (lf 15906250925))) (node (node (lf 17043571204107) (lf 106115288703129) (lf 7315742795) (lf 12482723875)) (node (lf 102265185861787) (lf 15503794375) (lf 16712114361) (lf 13826023502)) (node (lf 1417379) (lf 123709085524113) (lf 3359035) (lf 1417379)) (node (lf 1450033) (lf 68725987057755) (lf 3375485) (lf 1450033))) (node (node (lf 1187857) (lf 846779546229620890) (lf 9298240007368016167084) (lf 15704342563)) (node (lf 1288047087694561294) (lf 99740291179273090748661770) (lf 2072769) (lf 131955220676686)) (node (lf 1384489) (lf 6241820693) (lf 3260741) (lf 1384489)) (node (lf 106114751733905) (lf 123709890863261) (lf 123154966773776) (lf 106114751733905))) (node (node (lf 117108525703317) (lf 106115557073053) (lf 7584161873) (lf 105565330604086)) (node (lf 53328528793617) (lf 15906480331) (lf 3383707) (lf 15435874405)) (node (lf 129205167038635) (lf 14497136790) (lf 3375457) (lf 129205167038635)) (node (lf 12685058227) (lf 106993846205060452603936802) (lf 15369175064) (lf 12685058227)))) (node (node (node (lf 109962438312073) (lf 66524816023607) (lf 127558852821158) (lf 105563719991326)) (node (lf 7969822190145161576596) (lf 11953940565911115726914) (lf 112434676543674628493180980) (lf 136351925076026)) (node (lf 1335331) (lf 53331750412305) (lf 3244331) (lf 1335331)) (node (lf 3288719403) (lf 1558296054712582170) (lf 3506547) (lf 3288719403))) (node (node (lf 43433863553039) (lf 9150449853405299277976) (lf 129758144512202) (lf 1597475)) (node (lf 86322065875085) (lf 7047094345) (lf 1711436585663037532) (lf 15436636262)) (node (lf 1876137) (lf 1728595) (lf 3506491) (lf 1876137)) (node (lf 35737416572945) (lf 68725987057741) (lf 3383707) (lf 35737416572945))) (node (node (lf 7674566190327676371080) (lf 35738222026797) (lf 925799) (lf 16241680498)) (node (lf 87971601793166) (lf 129207314800843) (lf 1974497) (lf 123159932829786)) (node (lf 11879653543) (lf 16443416787) (lf 3342667) (lf 11879653543)) (node (lf 1466419) (lf 9298167940976811344028) (lf 136349106503696) (lf 1466419))) (node (node (lf 30238247673863) (lf 1581121) (lf 16175145169) (lf 123157516910646)) (node (lf 53328528777241) (lf 15906611405) (lf 3277077) (lf 16643981413)) (node (lf 1053944578930204834) (lf 66526963769417) (lf 3514795) (lf 1053944578930204834)) (node (lf 16443154581) (lf 8929278099347788546210) (lf 136349643374616) (lf 16443154581)))) (node (node (node (lf 2885902347) (lf 66524816023593) (lf 66527500755017) (lf 123155906297886)) (node (lf 32437673615379) (lf 1679561) (lf 9150688575524852891828) (lf 119859653066816)) (node (lf 811043) (lf 114912858316945) (lf 3211569) (lf 811043)) (node (lf 3154468879) (lf 120410684874907) (lf 3375481) (lf 3154468879))) (node (node (lf 43433863667727) (lf 1414163272303001642) (lf 129207784521898) (lf 13825761358)) (node (lf 8117414157133615939732) (lf 14027399367) (lf 16980549869) (lf 16241942642)) (node (lf 56628540153895) (lf 14698586323) (lf 3408193) (lf 56628540153895)) (node (lf 106114751783085) (lf 123709890977997) (lf 9663963152) (lf 106114751783085))) (node (node (lf 1812111379) (lf 68723570860077) (lf 876623) (lf 16912769148)) (node (lf 18144022470681) (lf 5436448843) (lf 3162371) (lf 136354072559706)) (node (lf 15637815465) (lf 16443482325) (lf 3342675) (lf 15637815465)) (node (lf 102816619602099) (lf 53332555800609) (lf 10939990040) (lf 102816619602099))) (node (node (lf 10671562903) (lf 1441187618644951072) (lf 1666395641519816786) (lf 131953610063926)) (node (lf 53328528744465) (lf 5436465167) (lf 3359007) (lf 128658296356966)) (node (lf 7315234859) (lf 16711885013) (lf 3342691) (lf 7315234859)) (node (lf 1396146674501730326) (lf 958565) (lf 102265050841116) (lf 1396146674501730326))))) (node (node (node (node (lf 1589410) (lf 101167352135830) (lf 1892455) (lf 126454307012636)) (node (lf 84628054252200188107210772) (lf 614467) (lf 134156727894194) (lf 113262180548666)) (node (lf 123705863954589) (lf 114363102478534) (lf 3178789) (lf 136355146301546)) (node (lf 11611234445) (lf 16711885001) (lf 3342701) (lf 11611234445))) (node (node (lf 112710479126669) (lf 136902151184567) (lf 9150634525732254580904) (lf 138549069316126)) (node (lf 120407194837147) (lf 43435608825863) (lf 1693419988130136120) (lf 131954281152576)) (node (lf 368681) (lf 132505178595473) (lf 3424567) (lf 368681)) (node (lf 96768768688270) (lf 1810525) (lf 3539321) (lf 96768768688270))) (node (node (lf 95668115996815) (lf 103916399583387) (lf 139104127639757) (lf 1876131)) (node (lf 17044242358287) (lf 14027399305) (lf 2072825) (lf 13825253454)) (node (lf 127005875364007) (lf 7852433491) (lf 3547567) (lf 127005875364007)) (node (lf 132503030849681) (lf 121510733389981) (lf 13087408144) (lf 132503030849681))) (node (node (lf 5570453523) (lf 106115557187741) (lf 13503521123394619293742) (lf 131953073193006)) (node (lf 35736342749209) (lf 6241755149) (lf 3449251) (lf 131956428636256)) (node (lf 90068884478223274941366282) (lf 118761350283414) (lf 3539291) (lf 90068884478223274941366282)) (node (lf 1089973376486105250) (lf 15101304993) (lf 113259898847256) (lf 1089973376486105250)))) (node (node (node (lf 2617434119) (lf 35737953558581) (lf 6913024039) (lf 10940039198)) (node (lf 101715094446217) (lf 1663171) (lf 68727597867123) (lf 126456320278586)) (node (lf 106113677893785) (lf 1712209) (lf 3326245) (lf 138554706460786)) (node (lf 12684992653) (lf 1794139) (lf 3359091) (lf 12684992653))) (node (node (lf 17043571204103) (lf 106115288604825) (lf 7315742763) (lf 12483584058)) (node (lf 119857371906203) (lf 15503843527) (lf 16712016089) (lf 14631329882)) (node (lf 1482915) (lf 132505178546321) (lf 3391803) (lf 1482915)) (node (lf 35737416622097) (lf 68725718605909) (lf 3391869) (lf 35737416622097))) (node (node (lf 82209907429036952849072140) (lf 102816283967642) (lf 9298226494919463764140) (lf 15704809578)) (node (lf 1288046537603203086) (lf 120410416455883) (lf 2040049) (lf 133054732320846)) (node (lf 3288670247) (lf 7852433429) (lf 3293509) (lf 3288670247)) (node (lf 132504104607889) (lf 139103053717661) (lf 9664503824) (lf 132504104607889))) (node (node (lf 116560313385109) (lf 139101174472861) (lf 7584161841) (lf 13087719478)) (node (lf 53330676293663) (lf 13758980237) (lf 3178765) (lf 15436914790)) (node (lf 129205167055019) (lf 14094483606) (lf 3408225) (lf 129205167055019)) (node (lf 16443154611) (lf 133606435250403) (lf 126454038577176) (lf 16443154611)))) (node (node (node (lf 1812062219) (lf 66524279136297) (lf 127558852591782) (lf 13087522846)) (node (lf 7969822190145161576584) (lf 1646787) (lf 136905641320629) (lf 138550948364346)) (node (lf 319523) (lf 62128917192721) (lf 3309867) (lf 319523)) (node (lf 26941189316623) (lf 1558295504352788506) (lf 3539315) (lf 26941189316623))) (node (node (lf 43432789794827) (lf 1531963) (lf 129758144512170) (lf 1335363)) (node (lf 103914386186381) (lf 5436416009) (lf 1711436585663037500) (lf 15705071722)) (node (lf 1026919682631073954) (lf 63228026200147) (lf 3522875) (lf 1026919682631073954)) (node (lf 62126769446953) (lf 68725987057693) (lf 83572547584016) (lf 62126769446953))) (node (node (lf 7674638256168252850316) (lf 35738222026781) (lf 925775) (lf 16643981347)) (node (lf 87971601760398) (lf 981897982156300482) (lf 1974465) (lf 126458467762266)) (node (lf 15637749927) (lf 14295916693) (lf 3359055) (lf 15637749927)) (node (lf 63225878470707) (lf 9298167940976811278492) (lf 138548129792016) (lf 63225878470707))) (node (node (lf 30238650327059) (lf 35738222010417) (lf 1085497268139327664) (lf 12214640694)) (node (lf 35736342732817) (lf 8707854109071898132620) (lf 3375385) (lf 16644874360)) (node (lf 1053944579064422562) (lf 66526963769369) (lf 3539297) (lf 1053944579064422562)) (node (lf 1499191) (lf 827491) (lf 138548666662936) (lf 1499191)))) (node (node (node (lf 5033385995) (lf 66524816023577) (lf 66527500754985) (lf 126454441230366)) (node (lf 32437673615371) (lf 1745097) (lf 9298276040562678857908) (lf 123158187999296)) (node (lf 1368227) (lf 123709085573321) (lf 3162419) (lf 1368227)) (node (lf 11142049619144025096206) (lf 120960977617098) (lf 3408249) (lf 11142049619144025096206))) (node (node (lf 96217938927759) (lf 1414163272303001626) (lf 1941613) (lf 14630469667)) (node (lf 8117414157133615939724) (lf 14564270279) (lf 16980549853) (lf 16644595832)) (node (lf 88859811084653856798556166) (lf 16309199059) (lf 3440961) (lf 88859811084653856798556166)) (node (lf 132503030849709) (lf 123709890977949) (lf 10939924496) (lf 132503030849709))) (node (node (lf 3422724115) (lf 68723570860061) (lf 876591) (lf 105564793733166)) (node (lf 18144022470673) (lf 7315497035) (lf 3187075) (lf 138553095848026)) (node (lf 12416524425) (lf 14564352199) (lf 3359067) (lf 12416524425)) (node (lf 133603213615283) (lf 1585320401323098144) (lf 100065759117336) (lf 133603213615283))) (node (node (lf 12282175639) (lf 12953526449) (lf 1666395641519816754) (lf 136351656640566)) (node (lf 53330676293657) (lf 5302214671) (lf 3408159) (lf 131956831289446)) (node (lf 7315267629) (lf 14564368537) (lf 3211625) (lf 7315267629)) (node (lf 1396146124410372118) (lf 1876195) (lf 105563585773596) (lf 1396146124410372118))))) (node (node (node (node (lf 1006706695) (lf 101167352037526) (lf 7047274595) (lf 128653330300956)) (node (lf 84628054252200188107210760) (lf 680003) (lf 134156727763122) (lf 119859250413626)) (node (lf 88521357598865) (lf 114363102478478) (lf 3195173) (lf 138554169589866)) (node (lf 15906218155) (lf 14564270233) (lf 3285391) (lf 15906218155))) (node (node (lf 112161730035853) (lf 136901614297257) (lf 9150666052578913616040) (lf 11678277678)) (node (lf 120409073885339) (lf 13893181639) (lf 1693419987324829752) (lf 136352327729216)) (node (lf 10773348927599370633250) (lf 123709085556881) (lf 3506487) (lf 10773348927599370633250)) (node (lf 96768768655502) (lf 53332555817045) (lf 3187075) (lf 96768768655502))) (node (node (lf 113260302041231) (lf 103366643826858) (lf 139104127639725) (lf 15435874339)) (node (lf 1288047087694594070) (lf 15638143177) (lf 2072817) (lf 126457662455886)) (node (lf 819750800968704162) (lf 6241853525) (lf 3178821) (lf 819750800968704162)) (node (lf 106114751766673) (lf 139103053766813) (lf 113259361976336) (lf 106114751766673))) (node (node (lf 10182981059645553156114) (lf 103916399599773) (lf 1974385) (lf 136351119769646)) (node (lf 53328528793625) (lf 14027432139) (lf 3514795) (lf 136354475212896)) (node (lf 102816082665643) (lf 14497235094) (lf 3244381) (lf 102816082665643)) (node (lf 7852171315) (lf 15101272273) (lf 119856968712216) (lf 7852171315)))) (node (node (node (lf 92919001391241) (lf 66524279136309) (lf 128108608413863) (lf 100066161770526)) (node (lf 119309428007061) (lf 1728707) (lf 66528306159701) (lf 128655343566906)) (node (lf 106113677893777) (lf 53331750412365) (lf 3162407) (lf 138555109113976)) (node (lf 15906349229) (lf 1558296054712647754) (lf 3391859) (lf 15906349229))) (node (node (lf 25840603766799) (lf 136902151184537) (lf 7181459499) (lf 12885426211)) (node (lf 119859250954395) (lf 1035941177416278210) (lf 16712016057) (lf 15033983072)) (node (lf 1417385) (lf 132506252353681) (lf 3440955) (lf 1417385)) (node (lf 35737416605713) (lf 68725718605901) (lf 3416479) (lf 35737416605713))) (node (node (lf 79724190736521) (lf 1548349) (lf 9298240007367613317292) (lf 16107044899)) (node (lf 87421577519247) (lf 129206509478091) (lf 2040033) (lf 136353267253326)) (node (lf 3825606697) (lf 14564368595) (lf 3342661) (lf 3825606697)) (node (lf 8855301943827497320616) (lf 139103053652125) (lf 128652524994576) (lf 8855301943827497320616))) (node (node (lf 1237015) (lf 9298023808194401697964) (lf 7583965233) (lf 113261912113206)) (node (lf 18143888220177) (lf 14832771277) (lf 3457297) (lf 15704342629)) (node (lf 837765199746654370) (lf 1777753) (lf 3440993) (lf 837765199746654370)) (node (lf 12685090997) (lf 8634112179769926238370) (lf 128653061865496) (lf 12685090997)))) (node (node (node (lf 2885804043) (lf 66524279136281) (lf 127008761233574) (lf 113260301500446)) (node (lf 1269787) (lf 1679555) (lf 139104664576213) (lf 13087801408)) (node (lf 352291) (lf 123709085573325) (lf 3326251) (lf 352291)) (node (lf 3288719375) (lf 121510733439131) (lf 3342709) (lf 3288719375))) (node (node (lf 25840603750407) (lf 33539064422427) (lf 1062978719843958954) (lf 1597603)) (node (lf 121508719730843) (lf 7047159881) (lf 1711436585662906428) (lf 16107044931)) (node (lf 1368103) (lf 63228026183699) (lf 3350935) (lf 1368103)) (node (lf 62126769446929) (lf 105180088500219139439820828) (lf 85771570872336) (lf 62126769446929))) (node (node (lf 7674638256168252850312) (lf 68723839311931) (lf 925743) (lf 16644333688)) (node (lf 87421510402190) (lf 1053955576194228418) (lf 1843393) (lf 128657491050586)) (node (lf 12416589993) (lf 14832836821) (lf 3457359) (lf 12416589993)) (node (lf 63225610002451) (lf 9298154428528259072156) (lf 85772107743256) (lf 63225610002451))) (node (node (lf 30238650327047) (lf 1441187618913452064) (lf 1990771) (lf 126456051843126)) (node (lf 53330676293661) (lf 1695823) (lf 3490073) (lf 16912449637)) (node (lf 3288703019) (lf 66526426767385) (lf 3162467) (lf 3288703019)) (node (lf 1396146674501828646) (lf 860261) (lf 86871887822876) (lf 1396146674501828646)))) (node (node (node (lf 5033517067) (lf 106115288719541) (lf 108807456308923179341512744) (lf 128653464518686)) (node (lf 50029859659787) (lf 1745101) (lf 2039929) (lf 12885729344)) (node (lf 1400995) (lf 132505178595529) (lf 3309875) (lf 1400995)) (node (lf 96218744414351) (lf 120960977617050) (lf 3424633) (lf 96218744414351))) (node (node (lf 113810124972175) (lf 1414163272302936090) (lf 110016382146554406048989228) (lf 14631067738)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 16980549821) (lf 16913031292)) (node (lf 100617059377319) (lf 16309248211) (lf 3473729) (lf 100617059377319)) (node (lf 132503030849705) (lf 139103053766869) (lf 100065222246416) (lf 132503030849705))) (node (node (lf 1812127763) (lf 68723839311925) (lf 843855) (lf 13087653934)) (node (lf 35736342749213) (lf 6241787981) (lf 3293443) (lf 15033213024)) (node (lf 15637881001) (lf 14564253847) (lf 3391835) (lf 15637881001)) (node (lf 133603213631667) (lf 1585320401323032608) (lf 102264782405656) (lf 133603213631667))) (node (node (lf 12282224791) (lf 12953460897) (lf 1666395641519685682) (lf 138550679928886)) (node (lf 53330676293649) (lf 12322785372643846045710) (lf 3440927) (lf 136354877866086)) (node (lf 7315365933) (lf 15101272265) (lf 3309929) (lf 7315365933)) (node (lf 101717107957911) (lf 1908965) (lf 13087506460) (lf 101717107957911))))) (node (node (node (node (lf 2617319431) (lf 100617260679318) (lf 57731273482279) (lf 131951865233436)) (node (lf 101715094462613) (lf 811075) (lf 133605831098546) (lf 123157785346106)) (node (lf 123705863954585) (lf 114363102445710) (lf 3227941) (lf 136355548954736)) (node (lf 12685025453) (lf 16711884953) (lf 3309935) (lf 12685025453))) (node (node (lf 1171471) (lf 136901614297241) (lf 1925227) (lf 12215148598)) (node (lf 120409073901723) (lf 127007486189767) (lf 16712114393) (lf 138551351017536)) (node (lf 1384611) (lf 132505178579089) (lf 3522871) (lf 1384611)) (node (lf 96218677297294) (lf 53332555817037) (lf 3219847) (lf 96218677297294))) (node (node (lf 113261375897743) (lf 103366643761306) (lf 132507057627309) (lf 15436374118)) (node (lf 1288047087694594062) (lf 1663051) (lf 2072801) (lf 128656685744206)) (node (lf 1035927981128999074) (lf 7852466261) (lf 3227973) (lf 1035927981128999074)) (node (lf 132503030833297) (lf 123709890928797) (lf 119856431841296) (lf 132503030833297))) (node (node (lf 99516339658901) (lf 106115557138589) (lf 7584194665) (lf 102266795671606)) (node (lf 35736342749201) (lf 14832738507) (lf 3547567) (lf 138553498501216)) (node (lf 129204361732267) (lf 118761350283414) (lf 3318163) (lf 129204361732267)) (node (lf 12416622771) (lf 1013430876934635680) (lf 123155503644696) (lf 12416622771)))) (node (node (node (lf 109962438246537) (lf 35737953558553) (lf 127558852821190) (lf 102265185058846)) (node (lf 7969714099905612644488) (lf 1859779) (lf 66528306159669) (lf 131953878499386)) (node (lf 106113677861009) (lf 53331750412361) (lf 3309863) (lf 106113677861009)) (node (lf 1433647) (lf 1558296054712647706) (lf 3424627) (lf 1433647))) (node (node (lf 43432789811215) (lf 9150449853405433594024) (lf 130307900334251) (lf 12886237248)) (node (lf 119859250970779) (lf 5973352521) (lf 2072701) (lf 1876163)) (node (lf 1482921) (lf 8855446076609772716176) (lf 3473723) (lf 1482921)) (node (lf 62126769446957) (lf 68725987057749) (lf 3539325) (lf 62126769446957))) (node (node (lf 114908697059465) (lf 35738222026805) (lf 925803) (lf 16107462768)) (node (lf 87971601793174) (lf 129207314784459) (lf 2040001) (lf 138552290541646)) (node (lf 7046832169) (lf 14832804051) (lf 3162443) (lf 7046832169)) (node (lf 8855301943827363070096) (lf 9298167940976811344076) (lf 131951059927056) (lf 8855301943827363070096))) (node (node (lf 30238650343447) (lf 9298023808193998979228) (lf 16175177961) (lf 119858981978166)) (node (lf 35736342732825) (lf 15906513101) (lf 3178773) (lf 16107044965)) (node (lf 1053937981860438178) (lf 66526963769429) (lf 3490145) (lf 1053937981860438178)) (node (lf 16443187381) (lf 8929260084949279064226) (lf 131951596797976) (lf 16443187381)))) (node (node (node (lf 5033287691) (lf 66524816023605) (lf 1908841) (lf 119857371365406)) (node (lf 32437673631771) (lf 1745091) (lf 139104664576181) (lf 113262583201856)) (node (lf 417827) (lf 132505178595533) (lf 3359023) (lf 417827)) (node (lf 3154468903) (lf 121510733373595) (lf 3252619) (lf 3154468903))) (node (node (lf 43432789794823) (lf 32439015923739) (lf 129758144315562) (lf 13825064995)) (node (lf 8117288054694580748428) (lf 7047028745) (lf 1711436585126035516) (lf 16107724912)) (node (lf 30239724216359) (lf 12470404363979179180050) (lf 3375425) (lf 30239724216359)) (node (lf 91882494582086001678942224) (lf 123709890978005) (lf 86871082516496) (lf 91882494582086001678942224))) (node (node (lf 7674638256168252833928) (lf 68723570860085) (lf 876647) (lf 16912449571)) (node (lf 1318945) (lf 1053962173263995074) (lf 1135043461647171776) (lf 131956025983066)) (node (lf 11879653513) (lf 16443449557) (lf 3277139) (lf 11879653513)) (node (lf 92487031319405306755432466) (lf 1843297) (lf 86871619387416) (lf 92487031319405306755432466))) (node (node (lf 100615985504407) (lf 1441187618913386528) (lf 64329148424243) (lf 128655075131446)) (node (lf 35736342700049) (lf 5436465227) (lf 3522841) (lf 16913309820)) (node (lf 3020251149) (lf 15101272277) (lf 3309923) (lf 3020251149)) (node (lf 1396146674501828630) (lf 893029) (lf 10940022812) (lf 1396146674501828630)))) (node (node (node (lf 9887797121271134789642) (lf 136901614297269) (lf 136905372803303) (lf 131951999451166)) (node (lf 50031738740763) (lf 1026937276964864194) (lf 1693419988130267224) (lf 126456722931776)) (node (lf 1466531) (lf 132506252353743) (lf 3359031) (lf 1466531)) (node (lf 792729753094504590) (lf 120960977551514) (lf 3449251) (lf 792729753094504590))) (node (node (lf 113811198713999) (lf 1414162721943142426) (lf 139104396091627) (lf 15033172003)) (node (lf 1302559) (lf 13490512009) (lf 16980484317) (lf 119860592590926)) (node (lf 127005338443943) (lf 1089990970819895490) (lf 3506497) (lf 127005338443943)) (node (lf 106114751783057) (lf 121510733455517) (lf 102264245534736) (lf 106114751783057))) (node (node (lf 3422773267) (lf 68723839311917) (lf 843823) (lf 126455514972206)) (node (lf 53328528793629) (lf 7315529805) (lf 3326211) (lf 126458870415456)) (node (lf 1400875) (lf 14161600663) (lf 3440987) (lf 1400875)) (node (lf 837769598330101922) (lf 1585320401054597152) (lf 105563317338136) (lf 837769598330101922))) (node (node (lf 100066162573463) (lf 869298094524989600) (lf 1666395090623021106) (lf 105565599039546)) (node (lf 88521357631641) (lf 114912858267791) (lf 3490079) (lf 138553901154406)) (node (lf 11879686315) (lf 16711950553) (lf 3244397) (lf 11879686315)) (node (lf 100617327796375) (lf 1941733) (lf 113260167282716) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b12387c33d06c1 0xa7a388c45108a6 0x115432f47138582 0x117c331465f8df6) (w 0x13e232fc65f08a2 0x1c5629b84f98b62 0xdcc2f54717818a 0x1c6e38a82768e33)) (q (w 0x150238ec09f0189 0x1c7e13c854189ce 0x1c6637e87190dbd 0x13fc13c84e50a7d) (w 0x1c8e2cf859c8e43 0x27c34347258a76 0x1ca61f5840e8e4f 0xa7a395c4510dbd))) (q (q (w 0x16c428b4385870a 0x16742cf856c8a2f 0x1cb625183df0b3b 0x15a2397c4510c35) (w 0x16c42cc473189f2 0x14a62d885288e67 0x4942a585670a11 0x1cac37147358522)) (q (w 0x47409084328e57 0x1cce399851e8e6f 0xa39cc2d10735 0x10c239bc4b90e6e) (w 0x1cdc39dc28b051e 0x54c21244b98972 0x1cf619e839a8e6f 0xc1c39fc2e50e25)))) (q (q (q (w 0x1acc32580028e83 0x140225cc4b90c97 0x27c063850189ce 0x1d160b581a68e87) (w 0x181a3a3c1dd0489 0x1b4101460784a6 0x1d2e228869e8e93 0x18be31786950005)) (q (w 0x1d3622784570df5 0xc223a7c09f018d 0x39c2e447418e82 0x47c001475181d6) (w 0x146e2d2851a8ea7 0x126a3aac21103e9 0xb041b4475783de 0xc5c14f47598572))) (q (q (w 0x39403780c88eb7 0x1d7e0f381de8ebb 0x8e43b0c5290a6d 0x1d8e075825504ea) (w 0xa442b285970a8d 0x50c20843b5876a 0x159621f84308a8f 0x1d9613b87150191)) (q (w 0x15ae2d585ad0ad5 0x34a3b3c079019d 0x104068476980f2 0x15be2b8856e8ed7) (w 0x1dbe1ee876d8a7e 0x148a2aac5890aa9 0x1cc41ee44e389c6 0x16ac2d685388a47))))) (q (q (q (q (w 0x1dce2d8855a8ee3 0x139429847758ad2 0x14ae2d6852a8eef 0x1ddc2b0477989f6) (w 0x1a0431580028eef 0x1aac31e80028c57 0x1dee31580a50c7b 0xa3b3c0ff0ecd)) (q (w 0xa3bec6590d7a 0xc0a320c6410d5a 0xdec1c2477f8556 0x1e0618a829e870b) (w 0xe6a321c6430005 0x147a3c1c28b051a 0x1c94251451f8b62 0x1e1e28f85368f0b))) (q (q (w 0x14923c4c1d10475 0x1e2e27f81f909ca 0xa3c6c4e309f9 0x81a313c66b0c4e) (w 0xf0414f478f8286 0x16ae2d685aa8783 0x1b92272c4e509fd 0x13fe338869b0422)) (q (w 0x68a06ac04101a9 0x151414847918082 0x1bdc32c81328f27 0x1e5622986968cb3) (w 0x138609284e10a15 0x81a285c76d04ed 0xdaa3cbc11b023e 0x10da3ccc289051a)))) (q (q (q (w 0x16c42a9479b82d6 0x1e762d6855c8aa7 0x1e7e35884510d6d 0x1e8630f844f0c39) (w 0x18523d1c143034d 0x18723d2c61b08ba 0x18223d3c61508b2 0x180a3d4c25504a6)) (q (w 0x1a5a3d5c68b04a6 0x196e32d87ad88c2 0x1ebe144828f0829 0xa3d8c7210191) (w 0xa312c6250cba 0xa3cbc7990f2e 0x120231cc6a90c72 0x11ca3d9c3fb0802))) (q (q (w 0x1c02223c317088e 0x198a3dac45708a2 0x1982331c70108b6 0x19863318455089e) (w 0x1132331c45b0dc1 0x163a3dbc3ff05de 0x167e296858f8b3e 0x33a2c5c5b10b15)) (q (w 0xa341b140ff81fe 0x1dc413a43638512 0x16342d685208b63 0x112e1ff844a8b1b) (w 0x1ee613a87610475 0x12823ddc5a509b1 0x123425147bd882e 0x1efe1b984a2891b)))))) (q (q (q (q (q (w 0x1a823e0c48b0c41 0x188a3e1c7030422 0x136400047c18f82 0x122c23e44d989b6) (w 0x7e439984a489b7 0x5c60bf81708f8b 0x17c610782110be1 0x9d43e3c7610479)) (q (w 0x1a440b086648f93 0x199618e829e82c3 0x1efa273c4e70a65 0xfec1f74533842a) (w 0x14a42d443ef8242 0x1f2e21f84328f7f 0x1aea3e6c2110c21 0xf023e7c6950422))) (q (q (w 0x68a1dec39b077a 0x68a0c0c181030e 0x74c11d415182a2 0xa2c14683a08783) (w 0x153e2d2854e8fa3 0x18923e9c48b0d9d 0x85435247d58082 0x1f6615283688faf)) (q (w 0xcf41d047db86fa 0x1f7e15583088fbb 0xa7a3f0c25b0bf5 0xa9418147e386aa) (w 0x1f9e173839c8fcb 0x1fa61bb837d053d 0x3423f5c34f053d 0xc6c3c043e387c6)))) (q (q (q (w 0x1e0602083088637 0xa18fc31f0605 0x12da2ecc5e10bb2 0x1512274c4e90b52) (w 0x151614880010f76 0x92a093c1270005 0xfec1f647bb83ba 0x142e28583da87db)) (q (w 0xf461e8829d07a5 0xc0a1e9c3590901 0xeec1ce47ed85a2 0x1f9e3f383a08fdf) (w 0x13ea3f8c1dd090d 0x1de406345ad8b5a 0x1fce12a80e70476 0x32216ac2d50735))) (q (q (w 0x9d23fac1f70f1a 0x1e1413a47f784c2 0xe34274855a8f0b 0xafe15f801089d3) (w 0xf7a2adc5ad0ab9 0x16b6063855d8e62 0xb4a3fcc02f0622 0x1fee145829f0672)) (q (w 0xdaa3fec01100ad 0xea41c847ff8556 0x5460a881a69003 0x1dd61c7877507b5) (w 0x15420adc15b001d 0x416484df0a6a 0x200e22184308aa3 0xf4402c10501a5))))) (q (q (q (q (w 0x20260ee8482900f 0xf7a2aec55d0189 0x1534148480b861e 0x20363b884b68a9b) (w 0x1fda407c5a90961 0x149a3fbc5730a82 0xab41b045278a86 0xf7439880c69023)) (q (w 0x204e0a084108e63 0x1cde20787370829 0xe2240ac09f0721 0xe261b0836b00f6) (w 0x126a2a5c54b0521 0x205e240848703d6 0xf6a2b0c5710ac1 0xb4c21847f78fee))) (q (q (w 0x206e39282749033 0x12d240ec2ab06c1 0xbc063481f8f7e 0xfbe14783ee9043) (w 0x78a1f6c12107d9 0x46c0a241e3823e 0x12662008498828b 0x7821f8c12107e1)) (q (w 0xa3419f41e1823e 0x5b608e816c867f 0xb4a0b7c11d02dd 0x46c0a342d38516) (w 0xab614482ac828f 0x1d5a0efc11f03bd 0x100424d47578802 0x5ce08e81728803)))) (q (q (q (w 0x1cfa16bc28b05ad 0xff4212449b8516 0x11361ff844c884b 0x108a224c3ff0891) (w 0x47c3af442387fa 0x5c608e8170823f 0x10720b1c11502c5 0xfe4248441d87ea)) (q (w 0xb2614182c88923 0x10f20ebc11703ad 0xa1419b443d87ee 0x4ee089813a866f) (w 0xa08cc11907d1 0xa0c2a8411d823a 0x4a6094800287d3 0x226ec4dd0001))) (q (q (w 0x140c092400189be 0x140e282812489bf 0x492282c5070249 0x152414841258a12) (w 0x118e2c384628523 0x13d2276c58909d9 0x150c27b44f58ae2 0x141e2d2857489ef)) (q (w 0x140a284c5a50a19 0x165c28245038b4e 0xa462c282908a0b 0x152a26ec56709b9) (w 0x14d428a450d8ace 0x629a80008a2b 0xa08dc11b0005 0x484001412b8256))))))) (q (q (q (q (q (q (w 0x44608880028243 0xa29ac6330005 0x191c00145438c16 0x152e32880028a93) (w 0xa2a8c64f0005 0x195400145678bee 0xe2dd80028ae3 0x462099c6350265)) (q (w 0x190a08cc3f3050e 0xa3c1f642878d5e 0xfc61fd83f087db 0x442090c28f0241) (w 0xa0429a41118c62 0x4ce35781328503 0x15221f9c6130a85 0x1ae42a545358d62))) (q (q (w 0x152635b85508a87 0x15c22a5c5fd0acd 0x170c00145518d76 0x159e07487f88007) (w 0x12ca08fc1fd023d 0x106c39a41fd8f7e 0x137428e441b8832 0xf4e1a783d28a3b)) (q (w 0xd462418351090d 0x13822b8c2d70605 0x1c94252457584be 0xcc4242458584f2) (w 0x16260c2844c8b0f 0x16022cbc1d10e91 0x10722c0c43d0a1a 0x1da22bdc5030af6)))) (q (q (q (w 0xb6c1f44107820e 0x1696198836487d3 0xd922afc58f0abd 0xf3414f45a780f2) (w 0xcfc1b043cb8796 0x15fe2bf843c879b 0xda22ddc2a9081d 0xfac21845f780f2)) (q (w 0x182e15483688bfb 0xd5c318c33b0901 0x18c624a863086af 0xcda209c2a90825) (w 0x18e23d847900c6 0xf6a319c56b07b5 0x104231ac2750eda 0x2062321c415057a))) (q (q (w 0x191e1f585fd05ce 0x92c12381e903c1 0x194629180c48c9f 0x125e24b81db0905) (w 0xe7424280950f11 0x10c40b4844c8cab 0xaa41e646af8872 0x77410043cd8536)) (q (w 0xf0c1df829e8d73 0x10e417885888787 0x14440b145898862 0x51420845118a0a) (w 0x8140f381e28e4b 0xd3424d473f840e 0x1d2622084308937 0xe0e1c18379053d))))) (q (q (q (q (w 0x16ea3afc421081d 0xbb438944218842 0x95413a45bb86aa 0x1da612a82768e27) (w 0x9123fcc2cf1005 0x95428541e183c2 0x16c62d884b49007 0x342210c3eb0841)) (q (w 0x103a068c03d0202 0xd3439c41018556 0x208e0c2816c9033 0x6de0db85030a31) (w 0x140e3c9854f0591 0x206228cc3c3073d 0x11ac13c481986aa 0xb343a44825894a))) (q (q (w 0x209e24584b48e93 0x1382414c59d07b5 0xc0a0d7c1af0366 0xc5c33241b3859a) (w 0xc7618e87e489c3 0x1dfa332c71f0ae5 0xa942b8471f85ae 0x1f960f481de8ae3)) (q (w 0xcfa3f5c2e70fd5 0xb1439b482b869a 0xa9c3af482d881e 0x17de1c285f6854f) (w 0x8f23afc48b0f09 0xa9438747778eee 0x20c61528360905f 0x19b2419c06f0fe9)))) (q (q (q (w 0x200a41ac67708b2 0xecc3fb48038752 0x20de10d867a8fef 0x10e241cc16b0495) (w 0x96c25b483b87d6 0x20fe22e8674907b 0x19e2406c80d0ed1 0x86c31a4841889e)) (q (w 0x26c000463586e6 0x97413a48438132 0x1f1c3b44845842e 0xf1c14f47c784aa) (w 0x7a412548478792 0x70c0d14849848e 0x21360b582469097 0xd5a427c06d0ffd))) (q (q (w 0x51c0d3435787d6 0x10ac259485182a2 0x6940b881a690a7 0x215609f841082e3) (w 0xb5a42bc2550ebd 0xba4169485985ca 0xafa42dc4390866 0xafe028805302ae)) (q (w 0x120a42ec153028d 0x682249c1db0926 0x9842d8413f827e 0x105c09a87c490bf) (w 0x1d6a3e2c40f082a 0x9ba3adc303063a 0x77a0f4c18703d2 0x2186243848103d6)))))) (q (q (q (q (q (w 0xda242cc859060d 0x121a24dc3070936 0x7ac2434863867a 0x121a0f5c33d0902) (w 0x77e19e81eb03be 0x69a0f5c1430409 0x1e02432c11d0236 0x5123c0c2890516)) (q (w 0x516207841502a6 0x219e12980f304ed 0x208e21c88230861 0xc22434c2ab0829) (w 0xa7a435c2890516 0xaac0a2486d8552 0x167e2cf847c90df 0x7d2438c43b086d))) (q (q (w 0x404375487383a6 0x1ffa375c3fb07fa 0x126e15587df0936 0xd6e1a6835b0e81) (w 0xaf616282bd06d1 0x15c20c6c18d0899 0x1da22b8c2990eb2 0x57c43847598356)) (q (w 0x21d63a9820090e3 0x21de21982e90871 0xc601880390b6d 0xc430a802d0b89) (w 0x184407485c08063 0x28406740398d36 0x10cc0c6824690f3 0x46c0d0418d90ee)))) (q (q (q (w 0x21f6099811d10f7 0xe561ca834f067d 0x1d5e24183510ead 0x1052414c8290945) (w 0x7b4122487f87d6 0x1116222843283db 0x6060b28181048d 0x73a0f6c1e703d9)) (q (w 0xdcc2f241cf89a2 0xec00148818db2 0x221603e87969107 0x1b2a443c3a90ee9) (w 0x5ac42d46cb8fa6 0x216e0b584388fa7 0xa7a2c3c4890b0d 0x68a194c3250652))) (q (q (w 0xcac14f4889804e 0x222e1d486168657 0xb1616282bb0e51 0xc12394c4d10c31) (w 0x802446c321007e 0x9c0cf41e383c6 0x3f430c488f82be 0x10da3a8c7510b6e)) (q (w 0xee43f442ef85de 0xfc614783f09123 0x1892449c28d0235 0x1d4401c4895807e) (w 0x1d4614687ea8073 0x205a3f5c28d0ea5 0xa0c28147b38f66 0xd6e146835a8507))))) (q (q (q (q (w 0x1d4a20dc3f50835 0x3ec31a45038266 0xb5e1cb82d68c6b 0xe5e1a884010905) (w 0x174a200c40d10b9 0x21f2206c6cf0622 0x1a6a40bc221043a 0xb94169485d89a2)) (q (w 0x3c607885fa85a7 0x109620886430849 0x1132321c11b10e9 0x2192226c43310ee) (w 0x1140d248978266 0x226e0b381a09133 0x80a225c2e90895 0x7743ab420380f6))) (q (q (w 0xb5619c82d4913b 0x150a44fc3c90fd1 0x22862a8877d0916 0x1fa20ecc1d90a05) (w 0xa5435748a38596 0x762357c28f0516 0x766125824704ca 0xdac3cc82bb0fc5)) (q (w 0x624219424786ca 0x50c10047e3889a 0xe3c2c384b4914b 0x229e0e981f68b0f) (w 0x254198859f047d 0xe5a1cdc39f0736 0x22a6111859f8242 0x22ae22f845b0df1)))) (q (q (q (w 0x22b6146828906c1 0x22be09a815f0341 0xcf43f382470739 0x11160b48444848f) (w 0x12a644e84a91011 0x8e411d801902c5 0xb0c027800e8fcf 0x118422d86c6801f)) (q (w 0xa3414b87b2809f 0xec42542c3851e 0x22c61d7850c9013 0x15322bac25d0ae9) (w 0x1ae2459c3b1075e 0xdc440546b99126 0x22c61d888b09017 0x34209dc00b0275))) (q (q (w 0x57443a40d18142 0x22d62a38143084a 0x15fa45bc09b09b1 0xb3421b45058a0a) (w 0x11fa220c4410aff 0x1e742c34337866e 0x1d426c45878b56 0x142628484de9173)) (q (w 0xf02444c8890e9d 0x7d245dc5370a52 0x22da09bc213026e 0x1cc45c48b78132) (w 0x137c28381189173 0x464247847a8a0f 0x161a45ec577024a 0x27c3c483a9013e)))))))) (q (q (q (q (q (q (q (w 0x5fc0c48436917f 0xc9e193832a8313 0x21d2195c02100a5 0x165c11d48758286) (w 0x14dc27c85290e3a 0x204a2cbc09f04ee 0xd1c248481382ba 0x2e2248c4a1094a)) (q (w 0x1ed437c406780ce 0x14740eb47b58e9a 0x1c341d486d88a3b 0x64c0d286249183) (w 0x64e0d48027026a 0x17e08b805f0a39 0x1d9208bc3a90969 0xfac382451d805a))) (q (q (w 0x230e22e84590dfe 0x1b5a28ec1ab0a39 0x113c36448c5889e 0x117c36248c788b2) (w 0xc4435f48c988c2 0x232e1ed83df0752 0x176e2f888370bb5 0x17c62f887d70bbd)) (q (w 0x4723ebc4590bd9 0x110c2bf48378266 0x118422a86c88aff 0x174c1d485c6919b) (w 0x222e44586228b8f 0x14dc11e819104ed 0x233e27d84f90a56 0x1f1a0a0c14103c5)))) (q (q (q (w 0x233c3a781950332 0x103a0cac255013e 0xcaa0f1c28f0512 0xea43be41c7838e) (w 0x15d62ba88b28657 0xefe1df8069016d 0x5120b0c1610e05 0x1b323e3c28f0512)) (q (w 0x1cd2467c66d0422 0x193632686ef0d6a 0x1ad638283a90da9 0x2de136818b016d) (w 0x20da0c5c0df0bf5 0x25c063417f82fe 0x3ac07285de8ddf 0x3ac07d85d68e6b))) (q (q (w 0x178c1b986cc91a3 0x23561b9869091a7 0xc442e883730b65 0x235e1ed83dd11a6) (w 0x61641d81850bf9 0x17f62f983730e19 0x103241dc8d50bb9 0x23561ef83db0752)) (q (w 0x236646b83a90bf9 0x235246dc1cb0a91 0x133c2a848d591b2 0x4340e2827e91b3) (w 0x1b6c44088ca838b 0x171e46b88d50b8e 0x87610e85031151 0x1b6a0e2c2690389))))) (q (q (q (q (w 0x1982440c693013e 0x11542a448a9831e 0x20b4449881c9197 0x109420182ab0dd6) (w 0x224e26988ca903b 0x103a0a0c12f0281 0x63c32f48d587fa 0x2376099811a91af)) (q (w 0x2e23a0c28b0e81 0x1d04184410d821a 0x237e16888228e83 0x9fa470c11d0871) (w 0x872085c2630216 0x88411182c30252 0x88e17382d6843b 0x1762066c0cd07e5))) (q (q (w 0xfdc2c042d780f2 0x14161fb85048b03 0x146228ec0e70a39 0x3d43fb45198fa2) (w 0x238e0a184248fef 0x1c4437d845d0d91 0x5ac357887a8e23 0x50c3d788748d5f)) (q (w 0x1c1422b86fe91cb 0x1b7c22e86c091cf 0x23ae22e86ce91d3 0xf6a476c4510a91) (w 0x115c34548ef8752 0x115c30248f18d1a 0x115c36a46058c06 0xa5c1c448f38da6)))) (q (q (q (w 0xea436948f58512 0x21a40a9881c91ef 0x25c11d41538202 0x1b0247cc25b103b) (w 0xdb42d248fb88a6 0x23f622c86c48b4b 0x187a475c8eb0dfd 0x10c184472f8e5e)) (q (w 0x1892021c2890516 0xa3447a48939126 0x23b429a48f58526 0x1bf2480c4d311ff) (w 0x190a481c70708a2 0x1b8a482c4d511ea 0x474226490788a2 0xfc4264821c9213))) (q (q (w 0x50c0d0881702ce 0x224c48088e304f6 0x87626989050442 0x88639a88d10c21) (w 0x220a13dc0f90b81 0x176240bc62f01fa 0x114429a488381f6 0x1e5e03d879691a3)) (q (w 0xb0c090889d0c85 0x201601d8804913b 0x18ce1d48633022d 0x152a480c78110c9) (w 0x9ec2ef49058142 0x62e0c5861084f7 0xe441c783430505 0xd0e19d84848507)))))) (q (q (q (q (q (w 0x20923cbc7970bb1 0x15cc2b685410e46 0x11b42348584904b 0x8c2234c82507be) (w 0x190c093812b0102 0x17d2236c8f50f2e 0x62e0c580f501d6 0x161634b80eb0c29)) (q (w 0x1e5e34f80eb0c35 0x209631780eb07e5 0x1a8247ac4570c39 0x1a9a485c69f08ae) (w 0x2324312490d898a 0x11b610e846c9193 0x115c325490f87ae 0x117c34549118a6a))) (q (q (w 0x245622f86fe9227 0x1a2e345845d0d05 0xe5a48bc45f0a69 0x47409587530f96) (w 0x117c31249198242 0x1be647e86f89237 0x1b1a470c78311c1 0x1be637c845708ba)) (q (w 0x16ca47ac8f50c35 0x241247ec0fd01f6 0x152a482c62f01ea 0xf4c1e740f581ea) (w 0x212e01f884a923b 0x247e366845d0df9 0x24862958255117d 0xc1a491c4570e05)))) (q (q (q (w 0x104480492587ca 0xd0e24a83429203 0x1256144828b0605 0x190c10380770461) (w 0x4ac093811b0ea6 0x8c646a882c80ef 0x46c321c12110d1 0x5064098140905b)) (q (w 0xa7a409c28b1145 0xdfc1be86f30d76 0x228e1bf88ac8de7 0xf4c3d987510b11) (w 0x249e07985b291ab 0x24a607780f70b69 0x4843a9812b072d 0x249e49385d49257))) (q (q (w 0x1092484c1291211 0x24b6090811b024e 0xa484c1211211 0x22b4436492f81ee) (w 0xa34430470f8e1e 0xfac430486d851e 0x24a449349319022 0x17c62f88668924f)) (q (w 0x1c0646384530e01 0x16d607380dd0b69 0x174a494c09f071d 0x156c4944933805e) (w 0x95431a49358e3a 0x1b8435087030bda 0x16162c286c08c6b 0x24de37080eb0d41))))) (q (q (q (q (w 0x17ec2ef80d90c21 0x175607185d481b3 0xf5249cc0e30d29 0x191c1f582f107a6) (w 0xa6414d83ce9277 0x4ac3f5859e8537 0x116431a459f8b4e 0x18e426883a30b3e)) (q (w 0x13c312459f8996 0x179c07b85c88c6b 0x116435047eb91fa 0xbc432382ac91fb) (w 0xd941b4834f079e 0x2462156c29b00fa 0x1a7a2cfc59f0996 0x134c2cf493d88ba))) (q (q (w 0x24fe22c86ce8b3f 0xf3c17888c30861 0xab4498834f0ea2 0xa6c119893f0e0a) (w 0x167c36786f709a2 0xab647e86968467 0x167e36a84590d7d 0x248437bc5390e25)) (q (w 0x20823a8c6c1119e 0x1b842e6892109f6 0x1bda410c09f08b2 0x19dc38189210422) (w 0x1bde3a884590dc2 0x8240d0815f0f91 0x1be437b88750286 0x27c12a804f0c4a)))) (q (q (q (w 0xfac178891c8def 0x1e2424247518c8e 0x16bc1a7835909ce 0x10ec17884b7079e) (w 0x24f434b43598746 0x27c3bb89288f13 0x14e449086c08eef 0x6a40e187691042)) (q (w 0x1bde02786250dee 0x1bdc2c28459126d 0x10da37bc3f3055a 0xf3c1ac815f05ce) (w 0xcc41a782550eee 0x1bdc3a888110f12 0xa6c1d183f3013e 0x8ce26584d10466))) (q (q (w 0x117436a87510da5 0x134411986bf08b2 0x1164382423389a6 0x117437f43598d9e) (w 0x1b3c26883590ea2 0x1c0436342338466 0x1dde11986f7918e 0x162419882c709d1)) (q (w 0xfac21d83d30f66 0xf4e1d187110c8e 0x1a8a2c4c69704aa 0x16241e9845304aa) (w 0x1c421e9c7770466 0x13541e945898ea2 0xf4e11987770b12 0x162636b84530d7d))))))) (q (q (q (q (q (q (w 0x211a1e9c3d30466 0x108449d875107fe 0x1c441e987770c8e 0x14ac45f43d38466) (w 0x1c2422986ce87ff 0x1c22119c23307a6 0x3742ea43d388a6 0xf861f082328843)) (q (w 0x175631c84590c95 0x10da3bbc3e10ea2 0x1be417382f1023a 0xf841198355079e) (w 0x39c2e242338eee 0x1c921f0c6970c2a 0x4c61fd813107fa 0xfee37b84c50465))) (q (q (w 0x1a6c30080dd0c31 0x1164370418b8316 0x1e2c06243fd8d82 0x1c9625f8646886f) (w 0xfec39284c50e21 0x9ec34d42338466 0xaa40a2427b8fd6 0x181c35143fb87d6)) (q (w 0x1c9647d86e28c0f 0xa5c16188a3079d 0xa3424084bb052a 0x8ce1198297851e) (w 0x1762240c4d107a1 0x17d225dc54b01de 0x36421085d701de 0x108624086f681b3)))) (q (q (q (w 0x24ec240c4d10e21 0x1a8a1e8c3d10842 0x116434644218e96 0x1184312474b8d06) (w 0x1e2e265892a8eef 0x912050c0a10ecd 0x42a3d9c753023a 0x1e2c37b47c98456)) (q (w 0x13443a8868a8f17 0x1a3a3f5c2330f16 0x8cc34187eb08a6 0xd3c1aa88108467) (w 0x1fae0d4887a86ab 0x1ecc05a81210319 0x1e2c0b583d109a2 0xbc4173879a831b))) (q (q (w 0xb9c1aa83ce85cf 0x1e2c0c6829b0ea2 0xfec46a418d8466 0x134438883eb0262) (w 0x8cc44e878b031a 0x1d440c688c88263 0x4c6266878b0262 0xf3c11982e71191)) (q (w 0xa6c3c5875106aa 0x3cc2db41318262 0x1fac13c418d8bea 0x131432386f68467) (w 0x13143888131097e 0x632098c2970262 0x1b2c366418d8b6a 0x1b3422c8702852f))))) (q (q (q (q (w 0x211c44f83cc8537 0x8ec3df882685cf 0xbec17b873085e3 0x31c17c83dc85f7) (w 0x158c3b985010ad2 0x1ee217dc2fb0722 0x7ac103820903a2 0x2a43e842078286)) (q (w 0x13ec3ce838e86ab 0xf4601780c8879f 0xb9a1fdc2cb0efd 0x1c5438942e78776) (w 0x1c5406344bf8e9e 0xf722dac09710ce 0x15122fac30d074e 0x1512030c34100c2))) (q (q (w 0x32a02cc34900b2 0x5ac0a840cb812a 0xb0415d87ec8683 0x40e08188788577) (w 0xe4a1a4c1430829 0x1e3445343938ab6 0x7b60f681e08a8b 0x8f220fc41f03c5)) (q (w 0x17c20bec17d02f2 0x151c312455b8bb6 0x17c639d86b28bb7 0xe4e04f83930e9d) (w 0x8ca323c4570dc1 0x233c34b46cb82d6 0x1bdc1f587108e77 0x1c8639080c68ea3)))) (q (q (q (w 0xf723c5c1470341 0x5ac3e543138626 0x15ee0a7857a8f37 0x1ee625b84290721) (w 0x96c41e88710479 0x876267821c84b7 0x19fa38bc71704e9 0x21923dfc6910422)) (q (w 0x49c0e647eb807e 0x13543f584d10252 0x1b5c04f868e8fd7 0x1cd639a869a9023) (w 0x14ac2d588530471 0x229c3c387129043 0xb06160832e907b 0x214e10780e31065))) (q (q (w 0x140a433c0d701a5 0x10fc2f848718376 0x14d43cf891108ae 0x117c42d865c887f) (w 0xa2c09084031222 0x17c43d785348be3 0x1cd20ffc75303fe 0x8842f3861901c6)) (q (w 0x9dc3b881168443 0x9617580248be3 0x1862177c2e505dd 0x2334312465d9116) (w 0x1dc60b584328e6b 0xc1a43cc4950d51 0x45a172c30905ca 0x8ec445c92908ee)))))) (q (q (q (q (q (w 0x13ec295879d0b56 0x22761d4874f013e 0x18920ffc1ff0409 0x12f4254420588aa) (w 0x1fc20eec1dd0906 0x1d1c08e8121051a 0x1fc40ee86b88953 0x21ea0eec4a90242)) (q (w 0x7fc10042438486 0x1e408280ce83ff 0xc8416a4105814e 0x8ac13f42018652) (w 0x36c2e0422b8392 0x36e0c685fb0c22 0x1bca0c6c2f50e01 0x43c11542d586ee))) (q (q (w 0x8ae456811a821f 0x1442254c8ad1059 0x3742da44bd822a 0x15ee1fa857a8a23) (w 0xa0a030c28500c1 0xf4182428387f2 0x127448742858642 0x6ac38d80c6893b)) (q (w 0x28c07f402d805a 0x16d63e6860c81ff 0x17e235cc9330c45 0xe8c1d9839f0ef6) (w 0x2d43c146f38716 0x19ba380c3550fa2 0x2e22f2c5e500de 0x56409f40b7816e)))) (q (q (q (w 0x27c341413f90aa 0x1e2a0acc6150d7e 0x16d4310416782ce 0x18563df86668b6b) (w 0x19e435182110e0d 0x1d1e22987068e37 0x1b3a3bdc2110e25 0x51c0d247bf8752)) (q (w 0x17e413086928f9b 0x2bc05c45f98f52 0x1ea63df86be8173 0x20320dec1bd10e1) (w 0x48443747bf84aa 0x9540e9870a8fe3 0x121a385c23d047e 0x203619e87530242))) (q (q (w 0xf6c1ef830f1165 0x640ba84bc90ab 0xed2438c23b0472 0x134430f43b585c2) (w 0x113c346489f88a2 0xf3c06248a38d1e 0x17fc1298696879f 0x230e22786a2917f)) (q (w 0x231e147828b0871 0x1b2e36588c982d6 0xd92466c4d30b9d 0x1802467c33b06f6) (w 0xaec14f460181de 0xacc02c48d59032 0x207e40f823c91f7 0x187a47ec7531071))))) (q (q (q (q (w 0x247635185cf01ce 0x103e20784ab0461 0xb161ab82c5053d 0xd5e2b984e70471) (w 0x23a255c21d0c5d 0x12b40ff4921869a 0x1c4c38a871c895b 0x24861a989208e2b)) (q (w 0x1892494c0dd0a95 0x1174301492b88b6 0x57421245ff8bfe 0x29c0ef415d8822) (w 0x1c4a123c2470242 0x6d4350476d8eda 0xb9414f45cd8b9a 0x24ce01d88649263))) (q (q (w 0x1bae15586eb1261 0x1c0a498c4d10d0d 0x1e4414d4937889e 0x9f40b0815f0f23) (w 0x2543b5829a84fb 0x9f6310816104fa 0x7ea383c44f0e0d 0x35c03682770f0e)) (q (w 0x69c3b580d5026a 0x10414d40d58536 0x19ec3d186fc8ed7 0x1c0c3b580d508ae) (w 0x1a943c886210352 0x5840af862104fa 0x1a4411a8237012a 0x31401588b681ab)))) (q (q (q (w 0x1f8c357402b8192 0x28c3b3416182d6 0x9f61b684a8846b 0x1bba357c57b0941) (w 0x160a377c8f90ef2 0x10f60b1843d0a2a 0xc1a28ac1e70f1d 0x6ca200c1a50802)) (q (w 0xb6c21e4315862a 0x1efc1c88179003a 0xb6e3b485370ee6 0x17ba21ec4530bdd) (w 0x160e2f6844f09a2 0x17ac26884510bdd 0xc6c2c182cd0efe 0x17a42f087e90bc6))) (q (q (w 0x134421e431b86ee 0xcf432a431b8636 0x22921bbc5430912 0x20b42f1443d83a2) (w 0x178422884530bd6 0x150a2c1c4d10bde 0xe9c3c945e990fe 0x8c15f45eb874a)) (q (w 0x150a15fc31905ca 0xffc2a1465590c6 0x16f4017866c87ff 0x174401786cc8b7b) (w 0x1de603785dc8ed7 0x1aa2243c4870a85 0x1e1e144828b063e 0x150a3c8c18f10dd))))))))) (q (q (q (q (q (q (q (q (w 0x120c2a14397872e 0x1e8e49186fc8907 0x92431c8c30d41 0x1fac02981a30306) (w 0xfc446832110d6 0x189434b80d701b6 0x1a8c0c5845508a6 0x60e0c584d1004b)) (q (w 0xfcc2a580dd0049 0x1ee2012c18b09a2 0x189206ec79d0b56 0x654341418b9072) (w 0x1ee623086cf0d7e 0x16ca3f5c17b0a09 0x175a2d9c5b701c6 0x16ce2d980f701ce))) (q (q (w 0x8ea25fc027097d 0x21c22dbc09f04aa 0x175e0a681d30416 0x150a41cc1bb1135) (w 0x76c2a1433d867a 0x1216242854283b7 0x12621f5c3eb0a85 0x11d41f8449988ea)) (q (w 0xcfe23a833e87e3 0x150a19dc33b0a85 0x11d41f747dd8fba 0x18c6318854287df) (w 0xf321a8c3510a85 0x20bc2a143cd88ea 0x77e0ef8542905f 0x150a39fc4750e7d)))) (q (q (q (w 0x11d41ca44938926 0x1d5e3ab8542872b 0x150a438c4751141 0x21842a142c38586) (w 0x125e24b854290c3 0x150a2c3c5870a85 0xd0c2a14185830a 0x21fe48c85428687)) (q (w 0x150a0a0c4750281 0x1cf42a141318262 0x1c3e38785428e7b 0xa5a436c86d0a85) (w 0x1eec2a1429788ea 0x7b623a81ec8f77 0x150a0f0c47503c1 0x11d432741dd83ba))) (q (q (w 0x20ae23a882a8c9f 0x1c2a406c80d0a85 0x91c2a1470b88ea 0xb161628542848f) (w 0xb9a446c8cf0a85 0x1d442a142e788ea 0x150e020849a88eb 0x18e23a8c5fd0dcd)) (q (w 0x1f4c2ea489b88b2 0x29e09080a71202 0x23f22eac9011135 0x29c2ea864b1192) (w 0x17564428626814f 0x22b41b687c505a9 0x19044998289052a 0x83c07b80fb0006))))) (q (q (q (q (w 0xb5603682d70242 0x49c43d81cf0c81 0xec08e88170252 0x35c16a879901a6) (w 0x1e410785d881a7 0x1df4069883c839f 0x18e42298549098a 0x1b40e7862b1202)) (q (w 0x8e2069c0a704e2 0x231436a41cf83fa 0x9c605780ba83fb 0x1a0a16ac8410ced) (w 0x12ca36ac68f08a6 0xed62458827076a 0x19e240bc1d10909 0x20b2420c67508a2))) (q (q (w 0x16ac25948a18cd6 0xfac0b048b78a72 0x100422584729187 0xc1601f8323060a) (w 0x1e2a200c0f30005 0x1282225c12d02ca 0x1b3434b878b9036 0x8443c5481b8e76)) (q (w 0x7dc09d81f48f17 0x7d641286ac8277 0x1904074c0e90005 0x180607d8600918b) (w 0x176430080f10d35 0x18061c085a681e3 0x19de33b84570ce9 0x18ba07ac0f50c5d)))) (q (q (q (w 0xc32088c981fa 0x18e42298548919f 0x246646086e491f3 0x17b2491c21104e9) (w 0x9fa499c5ef089e 0x1ef20f6c21d03da 0x1f8435347bd8916 0x1dc431247e18bf2)) (q (w 0x24ee28f88728ee3 0x24f605483bb0f05 0x9c03680cb0199 0x33641286408197) (w 0x1b7a49fc82d122d 0x219431246478c8e 0x250e46586249283 0x19fa075c0eb0d45))) (q (q (w 0x1b4a2fcc7e10bf2 0xfca36bc6d708a2 0x131447f47e1918a 0xb1c12684e8918b) (w 0x10cc21c82490876 0xf3c49a80950c56 0x18f4462877d0752 0x4843a9882d0c82)) (q (w 0xa34036811d07e6 0x132441242498662 0x134c48443cf8c82 0xf3c1468641104a) (w 0x48421c42498492 0xa3412482d1023a 0xf3e146882c8493 0x9261e782491221)))))) (q (q (q (q (q (w 0xf3e146882d1221 0x13a626384d11211 0x9261468249079e 0x9221e7c44f0c95) (w 0x240448d493580fa 0x21bc29a491b8492 0x92448089351236 0xdec3a042498242)) (q (w 0x20c21aec28706ba 0x9241b047418492 0x21be19f81309063 0xe1214fc287053d) (w 0xa1c3f44385850e 0x1fee14387fa8fd3 0xe0a39bc2870e6d 0xa1c2dd4383850e))) (q (q (w 0xf0e14383c28b77 0xf2a2fbc2870bed 0xa1c24d43cb850e 0xef614383bc8937) (w 0xca21adc28706b5 0xa1c2704329850e 0x1466143851889c3 0x204a3adc2870eb5)) (q (w 0xa1c3874813850e 0x211e14388468e1f 0x802193c287064d 0xa1c1234201850e) (w 0xb1614382c4848f 0xb9a46ac28711a9 0xa1c2a142e7850e 0xa1e14388908a87)))) (q (q (q (w 0x1b84269844f0dc5 0x224622786e08dc7 0xb7404188fb0109 0x19561f6865485bb) (w 0x1d6a1c1c3830951 0xb4425482ab1032 0x1ce418e83c29033 0x12a239cc33d05a2)) (q (w 0xaec417437f86fe 0xaee19e82d1077a 0x111409f88dd0849 0x230c0b584c3092e) (w 0xc543f4413f87d6 0xaac0908230862b 0x10443243bd8952 0x94e129881c8083))) (q (q (w 0x111603680270935 0xb3e16787fb0739 0x1dfa24bc5190786 0x1ffa2ddc4a90b76) (w 0x190a3fdc4a91056 0x249425446438286 0x274063481d8556 0x61c0e6482b8066)) (q (w 0x123c2bd41878ffa 0x51a0e6c4a50946 0x225a0a3c7450682 0x5ac1a081811092) (w 0x10bc318829e8303 0xb443ee43418886 0x59e0968166885f 0x177c2e080e10c21))))) (q (q (q (q (w 0x24e42f040e18b66 0x15ac258448f8c26 0xc4a2b5c3a911de 0x182a189c0fd0cca) (w 0x16ce3cc829f058a 0x178643b87990239 0xb142d9833b06c9 0x16ce1f585e10f32)) (q (w 0x178634d88870d31 0x182e0fb878d0189 0x1f7a15ec2bd0825 0xaac118441390b2) (w 0x12a41c381528463 0x1e360df86a28e8b 0x1dbe1d4876f0e25 0x1c222c3c5870a71))) (q (q (w 0x74c30547dd898e 0x1ed2347c68f1022 0x1372118c6f70462 0xa0400044dd8502) (w 0xa4614082908003 0x1e4a286c2810a19 0xa042a647938502 0x136614084d88a9b)) (q (w 0x106a3fec2811085 0xa042c0441b8502 0x20be14088b08b03 0x22e2421c2811165) (w 0xa0402f48498502 0x166140805880bf 0xaa42ac28110a9 0xa042ba402b8502)))) (q (q (q (w 0x17ae14085ea8aeb 0xb721dac2810769 0x4fc37b42818502 0x2414412413f8e22) (w 0x1de10e807685bb 0x242211c423088d 0xd341a9892102b6 0xd3609088e082b7)) (q (w 0x1e4a223c0330001 0x7dc24681d509b2 0xe4e198839283ab 0x132c09681890845) (w 0xc5c220877f02da 0xf7a0c4c2cd0532 0x12420680fd0cca 0xb363f181a081fb))) (q (q (w 0x6611c80190475 0x1a3a211c8bb04ed 0x12f2246c20f00de 0x1d1437b4665802a) (w 0x12342f783f10f6a 0x141d380588fc7 0x20c1ed83df0566 0x149427a856f010a)) (q (w 0x20cc0fb860b0026 0xa02009c06f01ca 0xf6c1ef8005013a 0x15bc04280c50eba) (w 0x1bc07284f509ca 0xe9c23b8774800b 0x136414881d7013a 0x19427784f10a36))))))) (q (q (q (q (q (q (w 0xadc003805b0696 0x79407280850106 0xac40ea805e800f 0xf7c04e8009074e) (w 0x15cc062875d07b6 0x1c27984f709f2 0x14cc25281f903ca 0x4c00285a10a4a)) (q (w 0x161b980e500de 0x1712003c2d10699 0x114c46640099202 0x2041eb827b0012) (w 0x24240c6400981f2 0x114c26984c90d6e 0x4c34a811c8027 0x2407d803b0346))) (q (q (w 0x4c0e1878c8027 0x4e00480fb08a6 0x68c48086a90239 0x4c317803b037e) (w 0x3941f980fb0012 0x176407d862f1126 0x8743f885348013 0x4e480862508be)) (q (w 0xee14982890e6d 0x4c02cc4d311f1 0x4c07483f28027 0x4c46480028027) (w 0x16e075861e8027 0x47202fc16b0289 0x1f7c354406590da 0x48420a819d08b2)))) (q (q (q (w 0x192c08e828b0512 0x1ccc24f408182e6 0x22b4036836d03f6 0x1aec3be848b0f32) (w 0x1f7c47c841f0aca 0x20420b8135033a 0x74c0a281e3082a 0xa2c144812103e6)) (q (w 0x5ca040c11d0c56 0x20433583491046 0x47414582890242 0x5cc0c2816c8103) (w 0x48404080650692 0x19608e828b0512 0x192a040c7870d6d 0xd2403281691256))) (q (q (w 0x20e090811d0512 0xa341b0846f081d 0x5bc0f1828b0862 0x47409082890692) (w 0x76c24340838106 0x674435889a810b 0x17c0a284150c96 0x19408e82890242)) (q (w 0x189448b805f8106 0xea4291874e80cb 0x2541d1873081cb 0x39435583a10f06) (w 0xfc00988790616 0x18ac3208309004e 0x23fc3be816b063e 0xa24146843f1222))))) (q (q (q (q (w 0x1e041f9805f0516 0x4e032811d0d52 0x4a032c93d0fa1 0x17e02f853508ba) (w 0x3963c183c506a9 0x105c245810106b1 0x147c2cc84a50946 0x46c43440e987e2)) (q (w 0x3e6203847a81d7 0x23da0a2c06f0c15 0x5a63d488eb08ba 0x16241d483d30f51) (w 0x51610a814482db 0x5120b7c51503d5 0x1d84491414583a6 0x21242f541738782))) (q (q (w 0x15bc415880b030b 0xea432b86f509ca 0x1d54457823e831b 0x3220d1c5250a62) (w 0xf743c982f91092 0x756272856f0bea 0x14fc2d086af04f1 0x27c33f41d583aa)) (q (w 0x79c24241d78d32 0x2432041e383de 0xd7c2f4400989aa 0x6fc10286b683cb) (w 0x4cc133827f0396 0x1e644568089038a 0xea404f82f08113 0x21b435e81d30d56)))) (q (q (q (w 0x93413586810e02 0x2240e4810f0f92 0x1ab445683870d76 0x49c044c21d0c26) (w 0x874313800909aa 0x8432c410f81ae 0x4ce13f80bb0452 0x71613382690cb1)) (q (w 0x13240e280af0265 0x2be06b8009021e 0x2bc31e83a90c81 0x23fa057c3a309aa) (w 0x22c02b832702ba 0x32a02bc0bd00d2 0xe14047806d0a8a 0x15c011804d0162))) (q (q (w 0x48431588dd03be 0x8b4104821d0252 0x224a026c27f0452 0x8a441b88dd033e) (w 0x22402681290012 0x43c10e862709aa 0x35c13f80af0746 0x684023404d8012)) (q (w 0xda415c82a500aa 0x21c41b88dd053e 0x84034808d0116 0x13405d810d0046) (w 0x1354044827f0452 0x35c10e86270012 0x1412023c3a3021e 0x84c215846702f2)))))) (q (q (q (q (q (w 0x128c24f84b3041a 0x139c2cc85a90472 0x21c426d85930b16 0xcc426781d30aa2) (w 0x10142088534809b 0x21c424f847b082e 0x1c8c2c784cf0aa2 0xe7404a83c10a5a)) (q (w 0x74c08883d9009a 0x237432083b103be 0x9a40e281210c56 0x11c126826b04ce) (w 0x87431383a3015e 0xb32023c10f09aa 0x10b4312864b09a6 0x7ec11c847b032e))) (q (q (w 0x30429384e70b16 0x209c17885af0b52 0x74c267855110e2 0x18ac41b88dd03be) (w 0x9a41f981c50242 0x189c126826b04ce 0x136023810f043a 0x237c02ac4610c71)) (q (w 0x1894090845b0c96 0x9fc114810f10fa 0x4a400480d7009a 0x189c00484d50112) (w 0x812026c0d7043a 0x134c094854910fa 0x1354044827f0452 0x35c10e86270012)))) (q (q (q (w 0xbc446c4057821e 0xe5a034c09f03a6 0x18ac0908069099e 0xfcc31e87e5038a) (w 0x15c126826b04ce 0x8743138047009a 0x7b43ab4047821e 0x4a409088370a06)) (q (w 0x133c26482630452 0x135404480470216 0x35c10e86270012 0x115446d4047821e) (w 0x11e02381bf0c4a 0x152c1f980df0c81 0x11ea023c4d5008e 0x12a2026c1370a0e))) (q (q (w 0x1f8202bc49b06ba 0xe5a023c4d5008e 0x2342034c1210ea6 0x48408d8549084a) (w 0x1e43cc84cf09a6 0x11c03c8799024e 0xbfc17940098012 0x157c26d40478602)) (q (w 0xe540674087871e 0x170407685fa8113 0x5c4312408b924e 0x23e3cb86de811b) (w 0x6940d3815502fd 0x2c600480cc815f 0xcb403289090401 0xe0426383e7064a))))) (q (q (q (q (w 0x39c07180030b06 0x2406b862f07e6 0x134437b40bb8776 0x9405d80b08183) (w 0x3bc31740bb8012 0x1e42c187ef0a96 0x32e00480d7019e 0x152c07786010b05)) (q (w 0x2406580a30c5e 0xc14288f88197 0x18bc2a584d101e6 0x32c00480a30732) (w 0x3bc16b80ce8147 0x2431780d70a96 0x1ac26380b681bf 0x37c09582350776))) (q (q (w 0x32c14683390146 0x3fa035c0d70012 0x18bc07d85d905ae 0x2ec03580090c82) (w 0x28c07a86408147 0x1ae05d806b0012 0x2403c88830c5d 0x28c01e88668147)) (q (w 0x14c0ab8010816f 0x20143bb401180a2 0x2431786391106 0x14632080a3016e) (w 0x1460288009119d 0xd94152815b053d 0xe1403c80d70bee 0x180407b85d880a7)))) (q (q (q (w 0x2414686950b86 0x22e04585828147 0x241ea834f0c02 0x2ee004862e816f) (w 0x160c300805310dd 0x2dc1e380bb125e 0x35c26387e907ce 0xc6c497862e80a7)) (q (w 0x35c1e483e70702 0x2404540b78012 0x1e405680ce8117 0x14a045c0d70116) (w 0x14e051808b016e 0x3c04984cd045d 0x160c16b8381020e 0xc095812701ee))) (q (q (w 0x28c00488850c5e 0x144035805301ae 0x2214095822e801f 0xd4c4908091001a) (w 0x133400483290b4e 0x1e41c0836301ae 0x4c40448600801b 0xe0400683e7100e)) (q (w 0x1892006c0d700f2 0x17c23088f91012 0xbac00840538c72 0xa2c06b837d0fd2) (w 0x13a411183e28023 0xa14145801107ce 0x3406b8053007a 0x1edc21a83ce8023)))))))) (q (q (q (q (q (q (q (w 0x48402f81290a92 0xf9445684c7065a 0x1ac008832105a6 0x23e2007c00f00a2) (w 0x39c3174011865a 0x2472001c3f30006 0x441f084d108a6 0x3c0588009001e)) (q (w 0x23c228805a8023 0x23c48380090952 0xc6419183850952 0x24110803903ea) (w 0xa01ec011001e 0x4400780090642 0x1d043ed4003807a 0x22b401ec8470023))) (q (q (w 0xe406d838107ce 0x14600480d701c2 0xfcc42389290305 0x2406b83e70022) (w 0x1892008c00f0006 0x80c27f40539096 0x44066405b8412 0xc24a8009001e)) (q (w 0x2261c080cc8023 0x4600780090022 0x61c097812d04d9 0x8c15f8271007e) (w 0xf9a045c2990792 0x134404587e9007a 0x88424780d9098e 0x2406b80510022)))) (q (q (q (w 0x46001800f00d6 0x1174047403d8902 0x3c004803d0b0a 0xb9c01240118022) (w 0x2406b83e70262 0x12a4001800f00d6 0x1892008c011115a 0x4406640258386)) (q (w 0x24044800f0012 0x22c47c403d801e 0x131c00887e909a2 0x88424780d901c2) (w 0x1ac0078003007a 0xa7a001c00901ae 0xf3c2a4400f854a 0xe0445684d109d2))) (q (q (w 0x38c31740118162 0x24008858307e6 0x29c39a40118162 0x3201ec0030022) (w 0x360088003020a 0xb5a01ec4d10079 0x18bc08180d1125e 0x240018011007a)) (q (w 0x152c0068400807b 0x24317803d0976 0x190416e80ce801b 0x2406b80f100f2) (w 0xf600680030022 0x176432080fb0c5d 0x44006803d0142 0x1a2001c0090006))))) (q (q (q (q (w 0xd6c1b540098256 0x4840ef400d86d2 0xf60b286248023 0x1892028c76d11dd) (w 0x604312406b8466 0x22e36586248113 0x23e31287b90cb5 0x24610e81b902cd)) (q (w 0x1b42049c85b0c49 0x9cc2eb40a18e4e 0x2b60a088e28147 0x105c252873310e5) (w 0x2de0dd844a8163 0x1c1205dc0af03d5 0x1742065c709089e 0x33634886210fe6))) (q (q (w 0x2ea067c5090275 0x16ca05dc14302de 0x1ec39f40d180da 0x16cc08f875681af) (w 0xf0206cc8e507d6 0x1a9433d870d04aa 0x37e036820681b7 0xbea070c0450175)) (q (w 0x171a071c6e51232 0x39e17a86e701ae 0x1c542db82090879 0x3b638e84fb0a56) (w 0x70c077c05f0341 0x13e42b480ed01ce 0x13140a184ab0e3a 0x39e23086250c56)))) (q (q (q (w 0x5243908049036d 0x82402286570dea 0x9441278503004e 0x5bc05d81eb04aa) (w 0x39c03682070f1e 0xbd423280bf1072 0x18ac04f81430956 0x39e26284610c4a)) (q (w 0x3c61fe86b505f5 0x18ac04f84c501ce 0x752073c45905ea 0x97c04e837106de) (w 0x16c417d882904ba 0x1314349848b0752 0x19fc34886670c2a 0x100c34386890c52))) (q (q (w 0x52c067409d88ca 0x14fc292827910e6 0x182c128824f031a 0x19f40e9821102e6) (w 0xbec1d486570dea 0x5ca067c09f08c2 0x1b9c33880f384aa 0xbea067c09f019e)) (q (w 0x1a6c35380f58752 0x131407180cf01ef 0x100c073809d013e 0x37c076409d8006) (w 0x27206fc09f04aa 0x37c1ac409d89a2 0x12ac26280d90e96 0x21fc34640d98c4a)))))) (q (q (q (q (q (w 0x39e04e84590d02 0x3b633880f50cf9 0x4d42d981e510c1 0x3d606883eb086e) (w 0x3c207dc211013e 0x3da078c45905ea 0x38c07680f101f6 0x364073809f098a)) (q (w 0x134417a8461013a 0x70c0a180ee813b 0x18f4001809c81b3 0x38e222871c813b) (w 0x1b34336877b0d9d 0x234a073c6970d06 0x5cc33640d781ae 0x1b3c047825501be))) (q (q (w 0x1a5c34181590d9a 0x1a04416408f817e 0x3b604e84c5011e 0x37e0ca80df0c49) (w 0x1df2077c1210691 0x12ac3218625032a 0x274262808f01da 0x1394071874e81e3)) (q (w 0x38e04f80db0a62 0xdec1c284e10365 0x3ee35e85f301ef 0x3cc34a80f70bbd) (w 0xaac313814501f6 0x3a43aa40f78952 0x1d0c2d140e98422 0x122c02b849f004e)))) (q (q (q (w 0x105c07486a70bbe 0x5144348101026a 0xdb431383f103a6 0x27c07184a901ee) (w 0x131404780f101da 0xc8c021408f813a 0x13443604043892a 0x1a5c06f86ce81c7)) (q (w 0x3743d480e281d3 0x1c5429c80d10d8e 0x954074873b01ce 0x1a5c34181590d9e) (w 0x1314047809d017e 0xb0c16284a881a3 0xe2206ec3eb0e92 0xa7416380270726))) (q (q (w 0x1c7c3bf83070532 0x157433140e38556 0x138419d87ff00da 0xdb404f80e30616) (w 0x3bc31284d10952 0x131406880dd0556 0x10a071c62b011e 0x3a614782890692)) (q (w 0x38e06880bf01c6 0x13843ad82e908e5 0xdec1c281a9082e 0x1c8c2ee8279094a) (w 0x15cc2b680050a82 0x1a241b688ef0fee 0x199c30a89310c52 0x1633f86910d26))))) (q (q (q (q (w 0x1e74320832b1029 0xb1c013874f09f6 0x3b6155877f060e 0x1b42ae87150dcd) (w 0xe1419d855b0ffe 0x3b4185831709c2 0x134404f84a906da 0xc2c427865081df)) (q (w 0x178407683a90662 0x27c254836d0d36 0x1407784d10d4e 0x131404784a90556) (w 0x12fa002c0e301a2 0x21ac33586bd0f9e 0x38c00286950d02 0x20b2002c4c501a2))) (q (q (w 0x1404e86bf0d56 0xdb409a80b0800b 0x23e25488690202 0x27612a827d0ebd) (w 0x2b2002c0030009 0x2c600287350242 0x1c841b881b10c99 0x2e2068c02f0ace)) (q (w 0x4241b2833f06a6 0x2f40f884988173 0xdec22180230982 0x173c08480b9070a) (w 0xe8c1d283a701a2 0x944127806d05f6 0x1a3c2f7824d0c0e 0x1c6c24681730fc6)))) (q (q (q (w 0x27c05f86b70cf2 0x33c22980050e8e 0x8e00284030e8e 0x1c8418980290309) (w 0xf2c05c85c5036a 0xdb41b8806d079a 0x178c12688bf0d9e 0x5cc07984690c16)) (q (w 0x19b439d81d3028a 0x1aa436186370d9a 0x27c05f80230d92 0x1c9400280b10daa) (w 0x8e0028589000a 0x1f72014c0050da9 0x1b3a058c0df08a6 0x2c406f80b9898e))) (q (q (w 0xa601180050052 0x27c33c80f30fb9 0x1401180290daa 0x2c6002874708a6) (w 0x1b3433680f30171 0xa436a809f0162 0x142c48023000a 0x11a410488748047)) (q (w 0x16b2014c62504fa 0x9f423440b1804e 0x8c00283bc8173 0x12a415583148047) (w 0x8e0018022817b 0x12a402b836d0161 0xe1418581b280af 0x1a8425482ab00ae))))))) (q (q (q (q (q (q (w 0x19a40a285df089e 0x75c34a869b0956 0x1a8202bc7950cfe 0x1e5402b844f017a) (w 0x1a9435180030d2a 0x22d2011c0050046 0x118402bc62508ea 0x33e07a86f68163)) (q (w 0x1b2405886790e36 0x8c00288110d6e 0x2ee05d86248163 0x15a068c3eb1169) (w 0x15e22986a908aa 0x33a06fc4530161 0x37c0ac866d0e76 0x8c0588057017e))) (q (q (w 0xfac0a94057800a 0x15c01180050163 0x37e3218660819f 0x8140a187af01a1) (w 0x8c002854901be 0xfc20940d180ae 0x33c00288a281bf 0x3b6002854881c7)) (q (w 0x2242077c21105a9 0x12a41b680ef08d2 0x15c00280ed126e 0x1732078c0cf01a2) (w 0x1c84312844f01be 0x2074077802708aa 0x3b449b809f0556 0x1406780e301e2)))) (q (q (q (w 0x7f2068c0d100ae 0x1402b80d10162 0x113c35040238046 0x1401186a3019e) (w 0xec41ee40058006 0xefc1934023861a 0x860848021038e 0xf7a02bc0830341)) (q (w 0x13e403d85691076 0xbc188806d0192 0x1a0c05f85bf01c2 0x20c0e180568107) (w 0x1a1c23086250286 0x1d441ef40578d06 0xf4427c856900f6 0x1b3c37385d3081a))) (q (q (w 0x1ff4421408380da 0x16e42e580c51016 0xbc27c856f07ba 0x14dc29f82f9006e) (w 0x2c612a87690eca 0x6a43b2802710c9 0x1b404182551132 0x50c26280e10f5e)) (q (w 0x2c26e4083817e 0x8dc08c819b0aee 0xe74198847d08f2 0x16ac41383a3019f) (w 0x26c04c85170b16 0x147429b8539012a 0x1b3c12a8759005a 0x17140d584c5052e))))) (q (q (q (q (w 0x118401886370d9a 0x100c05f80830c4a 0x36402b8005084e 0x26c04c80ce805b) (w 0x109c0638765012a 0x14dc2c5851709f2 0x464031403184ee 0x1ff42bc855900af)) (q (w 0xc401a8199047a 0x16ac25a83a3075e 0x14dc29c85290b16 0x954213838b04ee) (w 0xb402a86248063 0xbf416386f2805b 0x154c2b782a107ba 0x1b429b853f06d2))) (q (q (w 0x128201ac7b104f2 0x15d42bd83dd0b3a 0x156396837104ba 0x18e20e882f0af9) (w 0x6c402a878b0b62 0xdb41b88035035a 0x100c349848b0e5a 0x1a443148689000a)) (q (w 0xc4401786150cce 0x16fc26286870d06 0x137201ac02d08ca 0x5dc00f405580ea) (w 0x8e4025802309d6 0x14a4276856f1092 0x14dc29e853f0136 0x9543b480cd0eca)))) (q (q (q (w 0x1c340e983110a22 0x194c33d85d10ed6 0xb8c1ee401f817e 0x13b42b7854d0096) (w 0x14fc1b8836f0ffa 0x9e407e80750a7a 0x103410887210f62 0x19f432b86f50ba6)) (q (w 0x155c2bb80568097 0xebc1fb82910a1a 0x209c25980231016 0x14fc2c585ab0ade) (w 0x122c3b485370a72 0x2c2025c04b04aa 0x16f435c80f30186 0x7e05f801f0096))) (q (q (w 0x14a400c809900a9 0x3cc41e825508c6 0x1cec367853703a6 0x18dc36680e70cda) (w 0x141c58403003e 0x1394424802a803f 0x28c105853109be 0x144a015c1b1035a)) (q (w 0x1d4025c16309ba 0xac41e876300ab 0x6b4066809b0132 0x17443b5870d03a6) (w 0x2fc37886530cf6 0x22f42c6813a8057 0xb431340578a1e 0x5d441780568107)))))) (q (q (q (q (q (w 0xfd40a782b5022a 0x1e2c3b1875f0b62 0x122c04181d30422 0xac201877d04aa) (w 0xd42628465003e 0xed200fc427005a 0x14e41a282b50b56 0x1d7c2d8878b0057)) (q (w 0x122c0e9877b0dde 0x19c427f802f04aa 0x1b9436085c90dce 0x6ac018402f8dba) (w 0x18dc2e282970d9e 0x1314017801f08c2 0x141c58403006a 0x53c031401f805a))) (q (q (w 0x1d7c2d8878b06e2 0x210c1ee402f8916 0xc3c15182fc8063 0x15dc26e882f006e) (w 0xcc4163847f0232 0x109c1d1839d073e 0x5e41878580806b 0x12d43df83dd068e)) (q (w 0x8e401180350a16 0x154c2c585ab0ade 0x25404d80990a52 0x108c29b85390a7e) (w 0x9540e984270ed2 0x5ec01a84b680c7 0x6dc2aa858f0b52 0x82c297852d0a52)))) (q (q (q (w 0x74c213814d0146 0x26404d809504aa 0x20f40ba8054806b 0x26c04c80350ec6) (w 0xd603181d3084e 0x15641d78119066d 0x1cc00083dd0af2 0x314019803705f2)) (q (w 0x13942b7858f018e 0xd406d85310a5a 0x194c37884270716 0x118433d81d30e1a) (w 0x1ff401840358d9a 0x1462018c03705f2 0x223c3854037859e 0xf0c01b80950e42))) (q (q (w 0x4d40368609057a 0x14a43aa88a704a6 0x74c13c85370a3e 0x19a01bc6bd0422) (w 0x841ee86590746 0x42435e802705f2 0xda415484968043 0x17f401087f500da)) (q (w 0x166440581cd06da 0x21cc292851f0ade 0x93c0db81490296 0x1194201824d04a2) (w 0x195c10881d30092 0x182404a86bd0dea 0x137402b4021812e 0x8e4005814b02ea))))) (q (q (q (q (w 0x147c2948755114e 0x26401089230a6e 0x74c21384030136 0x8637a86570422) (w 0x31c38580330095 0x149429084e50a56 0x1d40db814b10e6 0x182c128824f00e6)) (q (w 0x1bd401b802102e6 0x12423284270cae 0x8440e986250386 0x600088428043) (w 0x45403a837107ea 0x1e2c2d8809b0132 0x3cc3b1883d0ebe 0x84019c2550916))) (q (q (w 0x118431381d30422 0x12431584c5006a 0x14232802d003e 0xec403040218806) (w 0x26c03a84db06e2 0x20f42c5875f0b62 0x14dc0e9825501e6 0x19b439d82970d9e)) (q (w 0x84361863701ce 0x1242328403006a 0xb400f862b098a 0x25c015401f800a) (w 0x1dec3af878b0b62 0x13fc12a848b01e6 0x1b7437286e70ce2 0xb431584c5003e)))) (q (q (q (w 0x114c2a480050716 0xb0c406401f8c72 0x8600f8005098a 0x1fe416286310e1d) (w 0x141f580bf01ca 0x7e010801f09ae 0x206414780130871 0x7c00282d105ea)) (q (w 0x54c14785ba8043 0x84168834d05a2 0x7e3178005003e 0x2fc03284c71211) (w 0xc002801f09a2 0xebc0bd8580803f 0x209c25980231016 0x15042d5856f0ed2))) (q (q (w 0x9542d1859b0b42 0x1ec2f640218916 0x1284104821b03d6 0x151c20b84590042) (w 0x2082010c48b07e2 0x8242cd88a503a2 0x1b1c06b8857093e 0xd6412a848b0042)) (q (w 0x151c0a184c5082e 0x11943a5829b07e2 0x8602786250dee 0x637686490001) (w 0x844262803306b1 0x1d2c010883503a6 0x7c37b829b07fa 0xdbc42a40218006)))))))))) (q (q (q (q (q (w 0x8e011880b0a9a 0x8600f80210559 0x23a015c0e901d5 0xaa016c6270422) (w 0x1982015c3f1017e 0xae1f8802b015a 0x841f886bb01d5 0x1de43e24033803e)) (q (w 0x1a0425482ab070a 0x122c396830b07f6 0x199c30a84c50d26 0xac1f8868704fa) (w 0xcc002801f0042 0xac1f88033005a 0x1c0a015c01f0042 0xac0a9402d8e0e))) (q (q (w 0xc010801f07e2 0x7c3a540218c5e 0x78c3d780688057 0xcf44728143098a) (w 0x84002801f0c6a 0x322019c01f0dee 0xc601887fd00ea 0x31c03a8073088d)) (q (w 0x192401180310e2e 0x84422c880b0dda 0x15bc29b84f904aa 0xd6431c877b0a7e) (w 0x7c0158627098a 0x7c1fe80330aa2 0x8e001801f0dee 0x20b4015c0e50585)))) (q (q (q (w 0x140108023017e 0x122440b81f68047 0xdb43ff84a300da 0x12aa018c4a9067a) (w 0x1401080110046 0x82011c4d10043 0x1c3a019c01f0182 0xd61db83b9050e)) (q (w 0xdda01bc09501e5 0x8c0a940498746 0x8e00f803307e2 0x12a401a88130e79) (w 0x1405f80230056 0x68a002c0330042 0x1d3c39084e50352 0x8fc09c86648043))) (q (q (w 0x8e28f85290eaa 0x8604f82110041 0x1314015c00511fd 0xd63f584b28067) (w 0x150424e883f01cd 0x209c2d885af0422 0x23ac12a891f0916 0x1274474404b8d16)) (q (w 0x18c108802e80ab 0x117437486450cea 0x147c3aa402f84aa 0x206c29b81d30812) (w 0xbc07386c50cda 0x954025816900aa 0x23ac48f88e90916 0x119401980050d16))))) (q (q (w 0x16ac44585b6805f 0x14dc29c85290ee6 0xb64141405584aa 0xf7408b8017055e) (w 0x15bc2d4881511de 0x36c29885290ac2 0x230404f889d121e 0x1c3412a82f50db2)) (w 0x178d22 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4746393364304425531284703336808454),(1,33),(2,1117019714067316767),(3,129207382008015),(4,138555109687410),(6,113812742258830),(7,954876934147858626),(8,120409006981234),(9,1400910),(11,23021416377126960383110055250374009515448650170399),(12,1414163272303001611),(15,9150643533478849101855),(16,29079316804681810943363550983938629646),(17,309054344011655430898960198530976792139633421086572559),(18,132503030603822),(20,38385657317453449789471127818494918688),(21,1117024661869641759),(22,136355549888632),(23,337600155745864892608845335361227808047135),(24,7626953603620931704135374533492791),(25,1139547058053005343),(26,517249969260297448406575614772508329574434),(27,383799195574960857913384951840),(28,1008911880251637793),(29,1117024664487215299),(30,102815948431406),(32,113812474028191),(33,1085481322737418398),(35,71334740857013389673750668),(36,94908757040636509804789819),(37,343045836589639601734513444756127257993248),(38,276895188119542529707702894009510433681369394770706466),(39,15705161775),(40,309514329630174497402702463008),(41,1085481321059459118),(42,6510963002542203947807878729392159),(44,1687745),(45,74961665822241025969356857),(47,171),(48,2028471242300489109506482273075206),(52,1135043458559803506),(53,96721223671518607821881376),(59,136352462463135),(64,123708145270862),(66,1017928977057489010),(67,309521584070553929409513275418),(68,1058448727105191982),(69,96722736381093845670412320),(70,1053944578527313966),(72,1058472369222705325),(73,1058470170803527726),(78,4685749163403196508338317940949024),(80,8265123232001669980187),(83,12550791327),(87,833264898855452814),(91,8892366574258851537069),(92,571990864525631769989467275296),(93,1040432129304018990),(94,1058472921126265026),(101,138554573144188),(105,69821923159325994780205111),(106,74962034730069009176444955),(110,76171477306278916260487282),(114,1139531115335729310),(115,6490995069909336106780441988153376),(121,309521584070432314625576140826),(124,111829918476949987696984103),(128,127558852821199),(139,14020088509750865256508),(142,1589419),(144,227),(146,14905419600110310195234),(147,1589417),(148,1589421),(149,1589429),(157,767611684168065468537604784168),(159,1080977172817371250),(163,8671005645374336917646),(168,96218677321870),(169,1117024664487215311),(176,9298240006267967332527),(182,9298239996920775581789),(185,299616248522722925113529073690),(190,1414190210337841178),(196,8892389103253648261294),(197,1058448728715903022),(201,3288653839),(202,37782289463144991374442527),(215,123616834470152191827386402),(222,1085466478256726191),(231,37783211994004011390222378),(235,8043645209524696244251),(236,6899906535768945041562),(237,102816485367922),(238,12550856818),(239,1017933924792713330),(240,6936818044912748806259),(244,9298023808193931911324),(254,131957100593242),(255,102816686727334),(270,1581239),(272,1008911880251703329),(277,1769639),(280,1117024664688541913),(289,7158187983745028841627),(291,986388384623804530),(292,14161666199),(301,7708093146764150929878369727389722),(318,15503843417),(333,136355147006072),(335,116561924391106),(339,1121523315976560841),(349,9335110967619881549938),(352,8855446081008154804368),(353,138555109695602),(356,12175328513094859710474),(365,1393949039022681677936019624959045249339228186),(370,113813212414094),(375,129206643695786),(376,309521584070553912365539541018),(381,29319845736435318991872026),(386,5111763977948954719381432126767249),(398,132505044336841),(416,76473302905772110242996338),(417,139102516559986),(424,124259109585010),(427,1589803657770450986),(428,138554170261628),(447,136904701649103),(449,1121523314701467842),(450,119310703411353),(461,544759813427198308464242081834),(478,136355549864143),(480,11585073225236054728730),(485,1139532215182966941),(487,1917041),(500,269902967976462551764787347462),(501,129208120270962),(502,15705358563),(503,15436898419),(504,15705333875),(505,1294366),(509,1040451924406165709),(510,128657894522976),(511,1032479775902164654429017956383),(519,1080990919330308294),(525,299613227610234533879222730786),(528,131956831944768),(535,1058466322848104562),(544,1085496716705767594),(548,1135039063399415980),(550,9298240006267967209642),(564,36574175444400737622622240),(566,16644833463),(577,134155586650226),(579,124258908258418),(584,931043344219167655751412285492),(585,1121520564580032626),(590,12281913441),(596,15503917263),(597,1499200),(598,1121524412870746278),(604,16980549738),(606,262473513392659557448776220682),(621,13651153631026661179442),(622,1823976541990764550),(625,3449143),(627,3547451),(628,15772426434),(636,3383583),(639,9150593972441799458873),(640,3547423),(641,98968060395688),(646,1824012830304206920),(652,986399382491603098),(655,3383607),(659,3547447),(660,3383611),(661,3416379),(666,1884262),(673,1040445325121413270),(676,1966192),(679,3187019),(680,2031736),(688,3514715),(693,37783211994024354503131168),(695,3514721),(696,1053962173465305238),(703,1139539912234213546),(704,33853944816845430664527916),(707,794811307032386466852062593050),(708,131956026753114),(709,3383667),(715,3732416480631746550397719739105311),(719,128657491869786),(722,10067058771),(723,118761349963929),(725,3416445),(728,37783211921949166198521888),(730,9150449851754554531870),(731,94905288935630121780789279),(746,1302582),(748,1245208),(749,1044962122311065646),(754,8043600154838469697559),(760,309520072249192106574746091552),(764,1135012671697158205),(767,126457662898204),(770,128658296766492),(771,8855301932278463569979),(778,9150449853955188408377),(786,1425454),(787,1490998),(789,1523770),(791,1572928),(793,37783211944481459865616416),(796,1687630),(800,1835104),(803,128658297323616),(805,1917034),(807,842273197286178931),(810,1053968771340189810),(814,9298167939323516395550),(815,16108011694),(818,262473513392659557448776220687),(827,128658296979510),(837,126457663143994),(874,131955221282874),(875,131956832157786),(881,128657894416480),(885,69823288434587174737920102),(891,16108044494),(892,15705358542),(901,777502511240898437642916806682),(904,16108011726),(905,11806479192865622130720),(906,309512515282083774287235506198),(907,19647258430245742634549270),(908,9150621011629736509529),(912,19647110820264355939172366),(913,3449209),(914,131956429406304),(916,132501755133982),(917,131956832206944),(919,131956831666206),(924,72846451587898182133325938),(925,9150512907648506642489),(926,120960977551474),(930,1080990919330226329),(933,128656686399546),(934,16108011627),(935,10551947470165694996494),(937,1589427),(938,11437526296992653131814),(947,87421711761561),(951,309514329630138468605683499040),(952,1062978719843835950),(953,3383643),(957,96718677800160054364004384),(958,2064508),(959,127007553347786),(962,36574286084320138514333728),(964,126457663193152),(965,36574286156377732552253472),(968,1040455772629549103),(969,1747451636638908488),(973,9335137998015013806255),(974,3416411),(975,16108011715),(976,131957100101662),(977,136355147202680),(978,126457662914590),(979,128656686170142),(981,8486340029205837258813),(982,113262583087151),(983,15503745190),(985,13020659899),(986,16108044518),(989,842273747041992818),(990,13873000950870357991480),(992,9298275992726473170974),(993,9150639008432972570679),(995,127006680727726),(997,1139543212648317098),(998,8486322025807343845518),(1001,8670987648019868377263),(1002,113810124955694),(1003,128653061644312),(1004,118761148981398),(1007,127007486197902),(1011,777516413555760094553181634604),(1014,1058466322915647686),(1021,1040451374582775923),(1024,12765709902292852490266),(1025,309514329630174497402702397472),(1030,14698430578),(1031,1855551773738893404),(1034,12765561280205473407007),(1036,8892389116448727490754),(1038,127008694198414),(1039,37783211921946417352228890),(1040,126035128903319903525101618),(1043,14020088512500852293692),(1044,36574286124867380446691360),(1046,15503843522),(1048,118761148956823),(1051,98967590625448),(1054,309519768837001462063827255318),(1055,126456051654710),(1056,131956831862838),(1058,11806479223652350337056),(1062,1058449279075868826),(1064,1035927981598785678),(1065,2398324455051618361358),(1067,309521584070535900715809177632),(1070,132504036835392),(1071,37783211921949165929889821),(1073,131957100380224),(1077,13893132430),(1078,107214867447922),(1081,11437499272096421175334),(1085,106664440488106),(1087,1117025214511202418),(1088,9298140900131283918875),(1090,1499295),(1092,708154901664426648692720926751),(1094,117108257243250),(1098,113809185431598),(1099,810744151738220686),(1102,2535585955985303143781221217329166),(1103,123705662169118),(1104,127007486033974),(1105,131957100331066),(1107,11437499272096421175318),(1108,16108044335),(1109,15705358383),(1115,1445724207648178236),(1122,2072806),(1123,15772180650),(1125,1966127),(1129,9150512885652569923662),(1130,8670956122272788218050),(1131,16108011567),(1135,8670987648569691291822),(1139,138554170458236),(1141,138553901826172),(1142,1966183),(1143,12987070831177367224352),(1144,128658297012282),(1145,128658297274458),(1146,128658296782878),(1148,1966286),(1150,1058452577610752154),(1151,1966310),(1152,13892968607),(1153,136355549855864),(1156,138554573152450),(1157,128658297061440),(1158,132504037064768),(1159,16644497505),(1160,1917158),(1161,126456319918127),(1162,138553901154351),(1167,136354878570616),(1169,11806461178467179749408),(1174,136355549864130),(1177,131957100052504),(1181,15237528551280588808230),(1183,13893124143),(1184,13020282926),(1185,1966254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577922,get4 s2577922 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577922 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15e168805f0871 0x109c00283ef002e 0x840c98754802f 0x57c385852d09c6) (w 0x1992010c1d30872 0x1d3c3aa870b0296 0x74c280852709ce 0x18e0b98251049e)) (q (w 0x158c40a82c70041 0x86312842700c6 0x1c8413c80230a6d 0xfc3e640238422) (w 0x4940a481b10ba6 0x106c25283710a1a 0x842d183a7074a 0x94401181a900c6))) (q (q (w 0x74c1088173049e 0x117c312849d0cfa 0x1bfc44086f50cae 0x109c00283ef0db6) (w 0x18ac019802f002e 0x211410c84bc8043 0x16c4339801502ea 0x17c4079881f00aa)) (q (w 0x122c04f83a9113a 0x102449d402384aa 0x8443bd878b0a6e 0x95424586d30cde) (w 0x1540ca802280ab 0x109c0028021093a 0x18ac019802f002e 0x8618e8518802f)))) (q (q (q (w 0x141f78057002d 0x6a44444017805e 0x16bc0af82db0a02 0x9542458827103e) (w 0x16a401a40238c4a 0x7442cb85b70a52 0x82412a863f00b6 0x86c2f38219042e)) (q (w 0x8c1d6848b0dca 0x1b4405080f30ce2 0x1b9c00286df08be 0x119400b86870dca) (w 0x160201ac033084e 0x12cc250817d0832 0x14ec29485ab0e46 0xd438985370a72))) (q (q (w 0x28401183ad0756 0x122c23284270da2 0xcc37382550dca 0x5c36f845f0d0e) (w 0xfbc0178057000a 0x239c00bc02b000a 0x1e8a011c0050066 0x2015c005002e)) (q (w 0x26415a80751042 0x20f42d885390136 0x1dec079878b10ae 0x127433b81d30422) (w 0x8c12a802b0916 0x191c002801711e2 0x62688005002e 0x23fa00bc8b704e9))))) (q (q (q (q (w 0x2434000c0050002 0x8e00080050842 0x17ea015c3af0835 0x75c04b82d10042) (w 0x1e24210867f012a 0x8600080051216 0x12c403a801507d1 0x314063823f1002)) (q (w 0x140427385610b52 0xea42c985910b16 0x7410984bc802b 0x8fc40084a1003b) (w 0x13f4295879d0e46 0x57c428402f89f6 0x12c42d784e7047e 0x7440040338752))) (q (q (w 0x139c3b98873047e 0x95c2b985690a4e 0xea40e982f104b2 0xb7c1578580803b) (w 0xcc00e83dd07b6 0x101401780c7004e 0xccc00a847b0816 0x21c12b8259066a)) (q (w 0x127433481d305e2 0x19fc34e862d0752 0x114422e84570916 0x5634f845f0c4a) (w 0x8fc1d18529101d 0x127433481d30736 0x10e4218815f0876 0x8400a869905a2)))) (q (q (q (w 0x8c245867f07de 0x448587890d4a 0x14210885d000a 0x134436f40018002) (w 0x762ca8490802b 0x861fc83f70965 0x15a41c785a511dd 0xea427d84f90f3a)) (q (w 0x1ce4054842e8047 0x1c342628902805f 0x131424e872a8067 0x20fc39d4035898e) (w 0x11443d540558422 0x15fc00740578c0e 0x7440af800d0686 0x31c11d823d004e))) (q (q (w 0x14dc03684f90a52 0x72007c2750e2e 0x191437d81af08d6 0x14dc13c88ed0dd2) (w 0x84427e84f90e46 0xd041e584c0803b 0x9c0068851054a 0x7406280c700da)) (q (w 0x93412780570972 0x1d3432f8711001e 0x84404f87b50f3e 0x1400080331082) (w 0xd426286d70c56 0x363be80050066 0x1ed2007c49d03bd 0x39426287110576)))))) (q (q (q (q (q (w 0x40068005017e 0x1af405f802e803b 0x23ac47384510e12 0x14006801d0dfe) (w 0x1274320400d8002 0xe143ec829e803b 0x12bc161887e805f 0x14e2019c001001a)) (q (w 0x127433b877b07fe 0xcc3d188f30c8e 0x3412a8001000a 0x135a01ac4d10c56) (w 0x3601a800d095e 0x343da879f09d1 0x191a006c005006a 0x154401983ed001e))) (q (q (w 0x1344000800d000a 0x3c3cf880c801f 0x18bc0008005001a 0xde437540018006) (w 0x1643584030952 0x12a41f884d30461 0x10e414788d4801b 0x1fb400982d105de)) (q (w 0x12a415582f5001a 0x3602c821d0022 0xb02007c4d50e49 0x12a43ef877f007e) (w 0x4e26983bc8023 0x13240b682fb0c71 0x340098589013e 0x3626980130daa)))) (q (q (q (w 0x1902009c3f102a5 0x4c0a9828f017a 0xea019c4d3001a 0x13543714035851e) (w 0xcc006815307d6 0x34007403389a6 0xc26784d30066 0x3626988ed0a6a)) (q (w 0xa941c28831005d 0xbb439e400f853e 0xfca017c3fb0596 0x1044a1400d801a) (w 0x134c47c84d3001a 0xce02f88c6801b 0x3435b83cf001a 0x12a438c400d89a6))) (q (q (w 0x3e4250403b86da 0xfe0e9848b10e6 0x1892020c13d0c49 0x684312405782d6) (w 0x16e0e0862480b3 0x189202fc1430c49 0x5443124063833a 0x19e43d862480cb)) (q (w 0x237a039c7d30c49 0x225c3124075831e 0x20e426862480f7 0x1892043c79b0c49) (w 0x6f4312408f8486 0x26647e8624812f 0x189204dc1610c49 0x34c312409f8a86))))) (q (q (q (q (w 0x28e05b86248143 0x1892054c3050c49 0x29c31240ad9202 0x2c60a38624814f) (w 0x62205bc13f0c49 0x2bc31240bf831e 0x2460488624815f 0x1f1a021c18f0085)) (q (w 0x4431240c1831e 0x34000872e8023 0x10ec0e740c3898a 0xb4421c843102be) (w 0x197400185b0819b 0x1e92067c62304aa 0xfbc3e080cf019a 0x183c311825503a6))) (q (q (w 0x7cc2da80c30c22 0x21fa061c00d0002 0x34000861f0c26 0x430d84510186) (w 0x231426b40c3801a 0x223400740cf801a 0x34e006862e81a3 0x1b4a06bc0ad0185)) (q (w 0x122c01f80cd022e 0x96a066c3ef03a6 0x1cf430180950746 0x1ac41688739085e) (w 0x1c6403c80d081b3 0x2fc06c86d311de 0x15bc22f80cd0d62 0x14a42c585ab0e46)))) (q (q (q (w 0x14e429d853f0a3e 0x244c3bd82550a6e 0x231406180d7122a 0x2fe0698211019e) (w 0x182066c8c511d6 0xec41b886450016 0xfc439801909b6 0x12c0798857107a)) (q (w 0x147c108800d03a6 0x1c8c29b858b0a52 0x14e42d580210a76 0x21fa01fc2550ef6) (w 0x33c066803f0066 0x231406980bf0d16 0x247a01fc0030c82 0x117c01f80c3015a))) (q (q (w 0x227c01fc03f0dfa 0x12e00680010c36 0x134446b80ad0e21 0x17ca01fc04b007e) (w 0x132c47f404b81a2 0x2fe496803f807e 0x1f9a01ac03f006a 0x143c289813b0246)) (q (w 0x7c1f940c389ba 0x1df200fc00d007e 0x176201bc767006e 0x8443be885706e6) (w 0x18426d40cd806e 0x14a42c582e10032 0x5c2d8837500e2 0x3cc42b883d0a6e))))))) (q (q (q (q (q (q (w 0x1b9c3bd848b04aa 0x3342f3863f0dba 0x131410881d3006e 0x2c02e80c2806f) (w 0x21cc45380190226 0x5cc29b851f0a52 0xdc26285f91246 0xfc20184270422)) (q (w 0x18ac0e98035001a 0xc2a880d3003e 0x132005c03509a2 0x15cc2b485270b16) (w 0x18cc477825704b2 0x206435386990916 0x18b42018427098a 0x1eb413e81d30d3a))) (q (q (w 0x19fc05f800b0d36 0x66006803f0d4a 0xfc00c80bd0f59 0x2fa00cc00b001a) (w 0x1c342401f898a 0x122c41483a30752 0x1a0c13e84c50d26 0x3434886150d0e)) (q (w 0x8e40cb8754800f 0x14dc12a851f0a52 0x7cc00680e70d9e 0x215c3be403588c2) (w 0xd410884a906da 0xde00581d3007e 0x200c477819106ad 0x12a440c836d0db2)))) (q (q (q (w 0x1c3412a84610d9a 0x74c00f80370dca 0x2fc01f81f3000e 0x1e00584610032) (w 0x118401f80bd0d05 0xd200fc0070016 0x7c0e984c5017a 0x6405f800b007e)) (q (w 0x2f43664019800e 0xfc23080070032 0x2c06080030016 0x24b2003c03f03e6) (w 0x7cc01f886d10fe 0x2e2618007800e 0x132c00cc0331211 0x42003c0070016))) (q (q (w 0x2422005c3830516 0x1c3da40118986 0x1c0068862803f 0x1bdc009801e806b) (w 0x214c4994013800e 0x1401387d50f42 0xfc437b82a70e8a 0xd445181d30026)) (q (w 0x1c4548007003e 0x4e00388a2800b 0x1f5415582e50015 0x84405c86e08017) (w 0xd437b802d089e 0x1bda016c01f000e 0x430f8007015a 0x1c01688a9001a))))) (q (q (q (q (w 0xe1c254402d8006 0x32c261802c806f 0x1c540fe403f800e 0xbc30e820f00de) (w 0xdc1c1800b0bda 0x1422786b30dee 0x7c01a802d0026 0x22a42a48007007e)) (q (w 0x2072002c003000e 0x7c3d086f70faa 0x1c002800d0002 0x1c4548005099a) (w 0x2e3ea808c800b 0xa6c009c0a1013d 0xb62628004803f 0x22ac00080ad11e9))) (q (q (w 0x132c003800d0df2 0x116c009402f800a 0xbc346874b0c1e 0x34c003800d0002) (w 0xd640098622806b 0x3543de84108027 0x21cc1e08239026a 0x14ec28f85290e46)) (q (w 0x401787130a6e 0x74c00383f1001a 0x84400f403784aa 0xbc0f980370b6a) (w 0x4c003800d0002 0x40178007005a 0x4e01a80d3001a 0x1c1438187c30139)))) (q (q (q (w 0xd4009845b009e 0xb4003800d01a6 0x1d2a009c003005e 0x43078007015a) (w 0x2b4311401f801a 0x4003802d06b2 0xc430b4035801a 0x14ec028851f0e46)) (q (w 0x1e9c389827d0a6e 0x7cc2da86210c32 0x34000802f000e 0x34c00f80350026) (w 0x10a417b82c88063 0x153c1c7838d0036 0xb7c2d387930662 0x12dc1b6836f06e2))) (q (q (w 0x167c1d488ef0ede 0x9540108079048e 0xdcc3eb88d28037 0x1242cf40218536) (w 0x84028878507b6 0x1dcc2d5856f0036 0x14dc29c853f0a52 0xff414d82110ef6)) (q (w 0xc412a81f3015a 0x1c069801f006a 0x30400440078026 0x4c01681f3000e) (w 0x142688003005e 0x189c002c0050996 0x18440148618800f 0x183430f86210c26)))))) (q (q (q (q (q (w 0x23fc0068001000a 0x4e00288a08013 0x1f54009807d0175 0x62004c8ff0012) (w 0x242a483cf0986 0x1ebc05e80098006 0x6647f800700be 0x6400680010f41)) (q (w 0x2c47f800906fe 0x23fc003805f0032 0x188424e80068013 0x4394800d0002) (w 0x242658009001a 0x1600285d48013 0x2e46b80098012 0x117c37e849d0029))) (q (q (w 0x1e003800b0012 0x6006800107e5 0x22005c013000d 0xa3c03b400d9196) (w 0x4e000800900ea 0x4003807d0ff5 0x131406e40138026 0x340058013000e)) (q (w 0x2422d864a800f 0x132c0064007800e 0x15242298639000e 0x600280010996) (w 0x416881210125 0x1e3da8711000b 0x2004c64f0001 0x15c000400b83b6)))) (q (q (q (w 0x4e0528000801b 0x200ac2410001 0x92c0004019848a 0x7e01e80008037) (w 0x2010c2650001 0x1cc00040298926 0xbe0ec8000805b 0x2018c7b30001)) (q (w 0x78400040358f76 0xf60418000806f 0x201fc18b0001 0x21c00040498ee2) (w 0x13e0ee8000809b 0x2028c08f0001 0x22c000405783fe 0x18604c800080bb))) (q (q (w 0x2038c09b0001 0x28c0004073895a 0x1de053800080eb 0x203cc0b10001) (w 0x2dc000407d8112 0x604280008107 0x15a032c06500f5 0x217a020c2250082)) (q (w 0x242c24583b30422 0x19dc3d188e70c0a 0x1314323800709a6 0x5a03dc013000e) (w 0x23ac3c480550916 0x1e242ff8261123e 0x4c033805b11d6 0x124026843b0012))))) (q (q (q (q (w 0x1408e800707de 0x12609087ca800b 0x16c024812b04dd 0x6400d801300a2) (w 0x2c04b80668093 0x1c03a80050092 0x1ec0044005823a 0x140a004c005023a)) (q (w 0x2432a800b024e 0x160038075000a 0x2601284c50151 0x1a002c0030009) (w 0x11b2002c0050996 0x1600280070996 0x1e1f780710f69 0x6a005c00d0f69))) (q (q (w 0x126005801b8ea6 0x136063802700f1 0x84402e853709f2 0x132439788410842) (w 0xfbc2a8809500e2 0x1132024c0490f6a 0x14626480910242 0xec00787530685)) (q (w 0x8442a4846908a2 0x15442bf88410842 0x135c005804900a2 0x62005c00b00a2) (w 0x2c3da400f8ea6 0xe39587110006 0x1e003800b8986 0xa7a00cc00b1211)))) (q (q (q (w 0x1941b48571008e 0x8425382490892 0x121c1a880b50166 0x3c00a80ab0906) (w 0xfb408e80290036 0xc00280070032 0x9c03e40038016 0x1e06280c9012a)) (q (w 0xaa001c0030e21 0x1c8c25884a10762 0x14ec12f825d0b56 0x84402e80170a72) (w 0x1b4c36d86990916 0x1f2005c66f0c76 0xcc404a83670602 0x1b4163838d0722))) (q (q (w 0x16a42808773000e 0x15ac258836d0b5e 0x2c3be848b0752 0x10cc21c843b09a6) (w 0x342a884c507de 0x1b406885e48017 0x17429b84f9000e 0x19bc26986990422)) (q (w 0x12a00cc00d0882 0x13e4003806d00de 0x1a9c108805d0a6e 0x8e011804c8043) (w 0x924090800100d1 0x154401080018046 0x134c006801b012a 0x2c00c84c50882)))))))) (q (q (q (q (q (w 0x14001800d0aa2 0x6c04a80008043 0x64010867d001a 0x1400184c50016) (w 0xc26583f30aa2 0xeb41d5841a8003 0x16ac39184b10942 0x14e429d825f04ba)) (q (w 0x13fc34d805d002e 0x10cc245843b09a6 0x1b9c31f86df07de 0x342a886d1098a) (w 0x1bc06885e68017 0x14dc27c800700da 0x134c27f869b00ba 0x19c400684410016))) (q (q (w 0xc00086190996 0x14c01c4001800a 0x34001800109a6 0x4090802c8003) (w 0x13140014001800a 0x16c41268030800f 0x122c1d4890b0422 0x1e8c47988e709a6)) (q (w 0x1400080070006 0x161a005c0010cee 0x1ac1268095002a 0x84408e800f0036) (w 0x239c26983a91216 0xc00287a311e6 0x19dc00580070002 0x191c00184cb0002)))) (q (q (q (w 0x134c01c40058002 0xc03a8009000a 0x600086f90002 0x448786e5003a) (w 0x130c26580708007 0x15a002c3ef0f6a 0x7c0318837043e 0x132c00240078082)) (q (w 0x1dc000804f0006 0x134448484c70003 0x426887b50002 0x2001c92d0003) (w 0x1144a04005905a 0x4740018067004a 0x8ac20a4003800a 0x341f88001081e))) (q (q (w 0x1bda004c0010556 0x1fa004c009001a 0x103a005c7fb0e8a 0xfc400084a90556) (w 0x18437b400d80c2 0x44001400d801a 0x4a4267826e801f 0x2c2618013006e)) (q (w 0x4001800f07e2 0x26095800d0012 0x26004800f0ded 0x132c00480050105) (w 0xbc0f440058006 0x2610e803f007a 0x241f880730bb5 0xd4261804100b2))))) (q (q (q (w 0x15c10f80af000e 0x14000800300be 0x9c39083f28013 0x2c26682208017) (w 0x89c10484ab043a 0x25400380590352 0x15c10f80af0012 0x4002805f0006)) (q (w 0x18e4230800180ee 0xc49f80008007 0x2001c2930003 0xa2c00040058512) (w 0x2614a8000800f 0x1aca005c0330001 0x4354800b08b2 0x2007c2f5001b))) (q (q (w 0x46465800d0086 0x22143c8845f0d61 0x484000800d0022 0x14184800c8023) (w 0x141814013800e 0x192a002c007001a 0x4444a40078016 0x402008c013001a)) (q (w 0x34197891108e2 0x440058121000a 0x2001c0030012 0x113c001800f0102) (w 0xe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h67 h69 h73 h95 h107 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577922 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3952⟩,⟨Z565,Z1659,(R (R Z2959 u123 123) u125 125),Z4052⟩,⟨Z805,Z1997,Z3467,Z4158⟩,⟨(R u82 Z1107 82),(R u107 Z2256 107),Z3816,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,Z1425,Z2681,Z3979⟩,⟨Z647,Z1746,(R (R Z3093 u59 59) u64 64),Z4074⟩,⟨(R u82 (R u65 Z866 65) 82),Z2046,Z3574,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3863,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z346,Z1479,Z2782,Z4000⟩,⟨Z725,(R u98 Z1836 98),(R Z3228 u125 125),Z4105⟩,⟨Z952,(R u34 Z2122 34),Z3619,Z952⟩,⟨Z1217,Z2363,Z3903,Z1217⟩⟩,⟨⟨(R u1 Z424 1),Z1516,(R u63 (R u55 Z2826 55) 63),Z4029⟩,⟨Z782,(R u34 Z1922 34),Z3328,Z4136⟩,⟨Z1038,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3739,Z1038⟩,⟨(R Z1285 u73 73),(R u128 Z2473 128),Z3927,(R Z1285 u73 73)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1394,(R u55 Z2601 55),Z3960⟩,⟨Z601,(R u98 (R u65 Z1689 65) 98),Z2965,Z4057⟩,⟨Z814,(R (R Z2010 u111 111) u119 119),Z3495,Z4164⟩,⟨(R u82 Z1115 82),Z2275,Z3830,(R u82 Z1115 82)⟩⟩,⟨⟨Z302,Z1432,(R u55 Z2703 55),Z3985⟩,⟨(R (R Z665 u69 69) u73 73),(R u107 Z1780 107),(R u128 Z3110 128),Z4080⟩,⟨(R u82 Z902 82),Z2055,Z3589,(R u82 Z902 82)⟩,⟨Z1182,Z2332,Z3873,Z1182⟩⟩,⟨⟨Z353,(R Z1498 u125 125),Z2801,Z4007⟩,⟨(R (R Z749 u31 31) u47 47),Z1875,(R u128 (R u127 Z3294 127) 128),Z4110⟩,⟨Z970,(R u34 Z2135 34),Z3637,Z970⟩,⟨Z1225,Z2370,Z3909,Z1225⟩⟩,⟨⟨Z498,Z1540,(R u55 Z2865 55),Z4035⟩,⟨Z786,(R u98 Z1937 98),Z3341,Z4141⟩,⟨Z1058,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3758,Z1058⟩,⟨(R u82 Z1319 82),Z2511,Z3933,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1401,(R (R Z2642 u119 119) u123 123),Z3966⟩,⟨Z614,(R u34 (R Z1729 u2 2) 34),Z2990,Z4063⟩,⟨Z830,Z2020,Z3521,Z830⟩,⟨(R u55 Z1133 55),(R (R Z2300 u47 47) u61 61),Z3840,(R u55 Z1133 55)⟩⟩,⟨⟨Z310,Z1446,(R (R Z2747 u119 119) u125 125),Z3990⟩,⟨Z702,(R u34 Z1811 34),(R (R Z3198 u61 61) u64 64),Z4092⟩,⟨(R u82 Z909 82),Z2064,Z3595,(R u82 Z909 82)⟩,⟨Z1199,Z2343,Z3881,Z1199⟩⟩,⟨⟨Z401,Z1502,(R u63 (R u55 Z2811 55) 63),Z4012⟩,⟨(R (R Z774 u95 95) u111 111),Z1892,(R u128 (R u127 Z3298 127) 128),Z4124⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3670,(R u82 Z997 82)⟩,⟨Z1235,Z2378,Z3916,Z1235⟩⟩,⟨⟨Z520,Z1606,(R u128 Z2902 128),Z4041⟩,⟨Z790,(R u98 Z1948 98),Z3417,Z4149⟩,⟨(R Z1074 u69 69),Z2240,Z3763,(R Z1074 u69 69)⟩,⟨(R u82 Z1334 82),Z2539,Z3938,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1412,Z2655,Z3972⟩,⟨Z630,(R u98 Z1735 98),Z3015,Z4069⟩,⟨(R u18 (R u1 Z840 1) 18),Z2041,Z3546,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u55 Z1145 55),Z2320,Z3858,(R u55 Z1145 55)⟩⟩,⟨⟨Z320,(R (R Z1469 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),Z3994⟩,⟨Z720,(R u98 Z1826 98),(R u128 Z3214 128),Z4098⟩,⟨Z926,(R u107 Z2091 107),Z3615,Z926⟩,⟨Z1210,Z2357,Z3898,Z1210⟩⟩,⟨⟨(R u1 Z411 1),Z1509,(R u63 (R u55 Z2820 55) 63),Z4016⟩,⟨Z778,(R u34 Z1906 34),Z3317,Z4131⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3706,(R u82 Z1009 82)⟩,⟨Z1262,Z2448,Z3921,Z1262⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z1631 u31 31) u64 64),(R (R Z2933 u59 59) u61 61),Z4046⟩,⟨Z795,(R u55 Z1968 55),Z3460,Z4153⟩,⟨(R u18 Z1083 18),(R u107 Z2252 107),Z3774,(R u18 Z1083 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3945,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R Z1390 u95 95) u123 123),Z2594,Z3955⟩,⟨Z588,(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),Z4053⟩,⟨Z807,(R (R Z2005 u111 111) u119 119),Z3488,Z4160⟩,⟨(R u82 Z1108 82),(R u107 Z2257 107),Z3817,(R u82 Z1108 82)⟩⟩,⟨⟨Z288,Z1427,Z2697,Z3980⟩,⟨Z648,Z1753,(R (R Z3094 u59 59) u64 64),Z4075⟩,⟨(R u18 Z890 18),Z2047,Z3575,(R u18 Z890 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2329,Z3864,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1481,Z2787,Z4004⟩,⟨Z735,(R u98 Z1838 98),(R u128 (R u127 Z3291 127) 128),Z4106⟩,⟨Z961,(R u34 Z2125 34),Z3620,Z961⟩,⟨Z1218,Z2364,Z3905,Z1218⟩⟩,⟨⟨(R u1 Z426 1),Z1529,(R u55 Z2829 55),Z4030⟩,⟨Z783,(R u34 Z1923 34),Z3333,Z4137⟩,⟨Z1046,(R (R u107 Z2218 107) u111 111),Z3741,Z1046⟩,⟨(R Z1286 u73 73),(R u128 Z2477 128),Z3928,(R Z1286 u73 73)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1395,(R u55 Z2607 55),Z3962⟩,⟨Z605,(R u98 (R u65 Z1692 65) 98),Z2966,Z4059⟩,⟨Z815,Z2011,Z3496,Z4166⟩,⟨(R u82 Z1119 82),Z2276,Z3833,(R u82 Z1119 82)⟩⟩,⟨⟨Z305,Z1437,(R u55 Z2704 55),Z3986⟩,⟨(R (R Z666 u69 69) u73 73),(R u107 Z1789 107),(R u128 Z3114 128),Z4084⟩,⟨(R u82 Z903 82),Z2056,Z3591,(R u82 Z903 82)⟩,⟨Z1190,Z2335,Z3874,Z1190⟩⟩,⟨⟨Z377,(R (R Z1499 u95 95) u125 125),Z2804,Z4008⟩,⟨(R (R Z750 u31 31) u47 47),Z1880,(R u128 (R u127 Z3295 127) 128),Z4111⟩,⟨(R u18 Z971 18),(R u34 Z2137 34),Z3639,(R u18 Z971 18)⟩,⟨Z1228,Z2374,Z3910,Z1228⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1542,(R u55 Z2866 55),Z4037⟩,⟨Z787,(R u98 Z1938 98),Z3372,Z4142⟩,⟨Z1064,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3759,Z1064⟩,⟨(R u82 Z1323 82),Z2525,Z3934,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1403,(R (R Z2645 u119 119) u123 123),Z3968⟩,⟨Z616,(R u98 Z1730 98),Z2995,Z4064⟩,⟨(R u18 (R u1 Z833 1) 18),Z2031,Z3524,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1135,(R (R Z2302 u47 47) u61 61),Z3841,Z1135⟩⟩,⟨⟨Z315,Z1447,(R (R Z2748 u119 119) u125 125),Z3991⟩,⟨Z705,(R u34 Z1812 34),(R (R Z3199 u61 61) u64 64),Z4094⟩,⟨(R u82 (R Z916 u66 66) 82),Z2070,Z3596,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1200,Z2345,Z3895,Z1200⟩⟩,⟨⟨Z403,Z1503,(R u63 (R u55 Z2814 55) 63),Z4013⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1900 u69 69),(R u128 (R u127 Z3299 127) 128),Z4127⟩,⟨(R u82 Z1000 82),(R u98 Z2152 98),Z3680,(R u82 Z1000 82)⟩,⟨Z1248,Z2379,Z3917,Z1248⟩⟩,⟨⟨Z524,Z1617,(R Z2908 u119 119),Z4042⟩,⟨Z791,Z1955,Z3432,Z4150⟩,⟨(R Z1075 u69 69),Z2242,Z3764,(R Z1075 u69 69)⟩,⟨Z1341,(R u34 (R u18 Z2551 18) 34),Z3939,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1413,Z2656,Z3975⟩,⟨Z632,(R u98 Z1736 98),Z3017,Z4070⟩,⟨(R u82 (R u65 Z859 65) 82),Z2042,Z3553,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1150 u31 31),(R (R Z2323 u111 111) u125 125),Z3859,(R Z1150 u31 31)⟩⟩,⟨⟨Z334,(R (R Z1470 u31 31) u61 61),Z2753,Z3997⟩,⟨Z721,(R u98 Z1827 98),(R u128 Z3215 128),Z4100⟩,⟨Z940,(R u107 Z2093 107),Z3616,Z940⟩,⟨Z1212,Z2359,Z3899,Z1212⟩⟩,⟨⟨(R u1 Z414 1),Z1510,(R u63 (R u55 Z2821 55) 63),Z4019⟩,⟨Z779,(R u34 Z1911 34),Z3318,Z4132⟩,⟨(R u82 Z1010 82),(R u107 Z2198 107),Z3733,(R u82 Z1010 82)⟩,⟨Z1268,(R (R Z2458 u47 47) u64 64),Z3923,Z1268⟩⟩,⟨⟨(R u107 Z548 107),(R u128 Z1650 128),(R (R Z2934 u59 59) u61 61),Z4048⟩,⟨Z796,(R u55 Z1974 55),Z3462,Z4154⟩,⟨(R u18 Z1089 18),(R u107 Z2253 107),Z3794,(R u18 Z1089 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3946,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z1392 u95 95) u123 123),(R u55 Z2595 55),Z3956⟩,⟨Z590,(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),Z4055⟩,⟨Z808,(R (R Z2008 u111 111) u119 119),Z3489,Z4161⟩,⟨(R u82 Z1109 82),(R u107 Z2258 107),Z3823,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1429,Z2699,Z3982⟩,⟨Z654,(R u107 Z1777 107),(R (R Z3096 u59 59) u64 64),Z4077⟩,⟨(R u18 (R Z900 u2 2) 18),Z2052,Z3578,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2330,Z3866,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1495 u95 95) u125 125),Z2788,Z4005⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1839 98),(R u128 (R u127 Z3292 127) 128),Z4108⟩,⟨(R Z964 u67 67),(R u34 Z2128 34),Z3632,(R Z964 u67 67)⟩,⟨Z1222,Z2365,Z3906,Z1222⟩⟩,⟨⟨(R Z484 u2 2),Z1534,Z2859,Z4032⟩,⟨Z784,(R u98 Z1932 98),Z3337,Z4139⟩,⟨Z1051,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3745,Z1051⟩,⟨(R u18 Z1297 18),(R u128 Z2478 128),Z3930,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨Z184,Z1398,Z2630,Z3964⟩,⟨Z607,(R u98 (R u65 Z1694 65) 98),Z2968,Z4060⟩,⟨Z817,Z2013,Z3498,Z4167⟩,⟨(R u82 Z1120 82),(R (R Z2297 u47 47) u61 61),Z3835,(R u82 Z1120 82)⟩⟩,⟨⟨Z308,Z1439,(R u55 Z2713 55),Z3987⟩,⟨(R (R Z669 u69 69) u73 73),(R Z1795 u67 67),(R u128 Z3115 128),Z4086⟩,⟨(R u82 Z906 82),Z2057,Z3593,(R u82 Z906 82)⟩,⟨Z1196,Z2337,Z3875,Z1196⟩⟩,⟨⟨Z380,Z1500,Z2805,Z4009⟩,⟨Z761,Z1881,(R u128 (R u127 Z3296 127) 128),Z4112⟩,⟨(R u18 Z981 18),(R u98 Z2145 98),Z3641,(R u18 Z981 18)⟩,⟨Z1230,Z2375,Z3913,Z1230⟩⟩,⟨⟨Z512,Z1548,(R u55 Z2869 55),Z4038⟩,⟨Z788,(R u98 Z1942 98),Z3395,Z4143⟩,⟨(R Z1070 u69 69),Z2223,Z3760,(R Z1070 u69 69)⟩,⟨(R u82 Z1325 82),Z2537,Z3935,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1404,(R (R Z2646 u119 119) u123 123),Z3969⟩,⟨Z618,(R u98 Z1731 98),Z2997,Z4066⟩,⟨(R u18 (R u1 Z836 1) 18),Z2039,Z3525,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u55 Z1139 55),Z2309,Z3849,(R u55 Z1139 55)⟩⟩,⟨⟨Z317,Z1455,(R Z2749 u119 119),Z3992⟩,⟨Z707,(R u34 Z1813 34),(R (R Z3200 u61 61) u64 64),Z4095⟩,⟨Z917,Z2083,Z3613,Z917⟩,⟨Z1202,Z2351,Z3896,Z1202⟩⟩,⟨⟨Z404,Z1504,(R u63 (R u55 Z2815 55) 63),Z4014⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1901 u69 69),(R u128 (R u127 Z3300 127) 128),Z4128⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),Z3684,(R u82 Z1007 82)⟩,⟨Z1251,Z2380,Z3918,Z1251⟩⟩,⟨⟨Z529,(R (R Z1629 u31 31) u64 64),Z2912,Z4044⟩,⟨Z793,Z1958,Z3437,Z4151⟩,⟨(R u18 Z1077 18),Z2243,Z3765,(R u18 Z1077 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3940,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1421,Z2670,Z3976⟩,⟨Z633,(R u98 Z1739 98),Z3071,Z4071⟩,⟨(R u82 (R u65 Z862 65) 82),Z2043,Z3560,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1167,(R (R Z2325 u111 111) u125 125),Z3860,Z1167⟩⟩,⟨⟨Z335,(R (R Z1471 u31 31) u61 61),Z2776,Z3998⟩,⟨Z723,(R u98 Z1828 98),(R u128 Z3216 128),Z4102⟩,⟨Z948,(R u107 Z2102 107),Z3617,Z948⟩,⟨Z1215,Z2361,Z3901,Z1215⟩⟩,⟨⟨(R u1 Z417 1),Z1513,(R u63 (R u55 Z2823 55) 63),Z4021⟩,⟨Z780,(R u34 Z1916 34),Z3325,Z4133⟩,⟨(R u82 Z1011 82),(R u107 Z2205 107),Z3735,(R u82 Z1011 82)⟩,⟨Z1274,(R (R Z2459 u47 47) u64 64),Z3924,Z1274⟩⟩,⟨⟨(R u107 Z557 107),(R u128 Z1652 128),(R (R Z2935 u59 59) u61 61),Z4049⟩,⟨Z797,(R Z1980 u47 47),Z3463,Z4156⟩,⟨(R u18 Z1094 18),(R u107 Z2254 107),Z3799,(R u18 Z1094 18)⟩,⟨Z1370,(R u98 (R u82 Z2583 82) 98),Z3948,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z1393 u95 95) u123 123),Z2598,Z3957⟩,⟨Z594,(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),Z4056⟩,⟨Z810,(R (R Z2009 u111 111) u119 119),Z3491,Z4163⟩,⟨(R u82 Z1113 82),(R u107 Z2259 107),Z3824,(R u82 Z1113 82)⟩⟩,⟨⟨Z300,Z1430,Z2700,Z3984⟩,⟨Z660,Z1778,(R u128 Z3109 128),Z4078⟩,⟨(R u82 Z901 82),Z2053,Z3579,(R u82 Z901 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2331,Z3868,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z1497 u95 95) u125 125),Z2795,Z4006⟩,⟨(R (R Z748 u31 31) u47 47),Z1852,(R u128 (R u127 Z3293 127) 128),Z4109⟩,⟨(R Z967 u67 67),(R u34 Z2131 34),Z3635,(R Z967 u67 67)⟩,⟨Z1224,Z2368,Z3908,Z1224⟩⟩,⟨⟨Z497,Z1538,(R u55 Z2860 55),Z4034⟩,⟨Z785,(R u98 Z1936 98),Z3339,Z4140⟩,⟨Z1053,(R (R u107 Z2220 107) u123 123),Z3756,Z1053⟩,⟨(R u82 Z1316 82),(R Z2483 u111 111),Z3931,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1400,(R (R Z2641 u119 119) u123 123),Z3965⟩,⟨Z613,(R u98 (R u65 Z1695 65) 98),Z2969,Z4061⟩,⟨Z820,Z2016,Z3505,Z820⟩,⟨Z1129,(R (R Z2299 u47 47) u61 61),Z3837,Z1129⟩⟩,⟨⟨Z309,Z1442,Z2733,Z3988⟩,⟨(R (R Z670 u69 69) u73 73),(R u34 Z1810 34),Z3177,Z4090⟩,⟨(R u82 Z907 82),Z2063,Z3594,(R u82 Z907 82)⟩,⟨Z1197,Z2341,Z3879,Z1197⟩⟩,⟨⟨Z386,Z1501,(R u63 (R u55 Z2808 55) 63),Z4010⟩,⟨(R (R Z773 u95 95) u111 111),Z1886,(R u128 (R u127 Z3297 127) 128),Z4113⟩,⟨(R u18 Z983 18),(R u98 Z2148 98),Z3661,(R u18 Z983 18)⟩,⟨Z1234,Z2376,Z3914,Z1234⟩⟩,⟨⟨Z518,Z1552,(R u128 Z2896 128),Z4040⟩,⟨Z789,(R u98 Z1943 98),Z3412,Z4145⟩,⟨(R Z1072 u69 69),Z2235,Z3762,(R Z1072 u69 69)⟩,⟨(R u82 Z1329 82),Z2538,Z3936,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1407,Z2647,Z3971⟩,⟨Z621,(R u98 Z1732 98),Z2998,Z4067⟩,⟨(R u18 (R u1 Z838 1) 18),Z2040,Z3536,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u55 Z1142 55),Z2311,Z3854,(R u55 Z1142 55)⟩⟩,⟨⟨Z318,Z1464,(R (R Z2750 u119 119) u125 125),Z3993⟩,⟨Z719,(R u34 Z1815 34),(R (R Z3201 u61 61) u64 64),Z4096⟩,⟨Z922,(R Z2086 u43 43),Z3614,Z922⟩,⟨Z1205,Z2356,Z3897,Z1205⟩⟩,⟨⟨Z405,Z1507,(R u63 (R u55 Z2817 55) 63),Z4015⟩,⟨Z777,(R Z1903 u69 69),(R u128 Z3316 128),Z4129⟩,⟨(R u82 Z1008 82),(R u98 Z2157 98),Z3703,(R u82 Z1008 82)⟩,⟨Z1260,Z2435,Z3919,Z1260⟩⟩,⟨⟨Z544,(R (R Z1630 u31 31) u64 64),Z2922,Z4045⟩,⟨Z794,(R u55 Z1961 55),Z3439,Z4152⟩,⟨(R u18 Z1082 18),(R u107 Z2250 107),Z3773,(R u18 Z1082 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3942,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z1424,Z2678,Z3977⟩,⟨Z634,(R u98 (R Z1745 u66 66) 98),(R (R Z3092 u59 59) u64 64),Z4073⟩,⟨(R u82 (R u65 Z864 65) 82),Z2045,Z3572,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1176 u95 95),(R (R Z2326 u111 111) u125 125),Z3861,(R Z1176 u95 95)⟩⟩,⟨⟨Z336,(R (R Z1473 u31 31) u61 61),Z2781,Z3999⟩,⟨Z724,(R u98 Z1829 98),(R u128 Z3217 128),Z4104⟩,⟨Z950,(R Z2115 u73 73),Z3618,Z950⟩,⟨Z1216,Z2362,Z3902,Z1216⟩⟩,⟨⟨(R u1 Z423 1),Z1515,(R u63 (R u55 Z2824 55) 63),Z4028⟩,⟨Z781,(R u34 Z1917 34),Z3327,Z4135⟩,⟨Z1023,(R u107 Z2211 107),Z3737,Z1023⟩,⟨(R Z1282 u73 73),(R (R Z2460 u47 47) u64 64),Z3925,(R Z1282 u73 73)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z1653 u95 95),(R (R Z2938 u59 59) u61 61),Z4050⟩,⟨Z804,Z1991,Z3465,Z4157⟩,⟨(R u82 Z1103 82),(R u107 Z2255 107),Z3813,(R u82 Z1103 82)⟩,⟨Z1381,(R u98 (R u82 Z2586 82) 98),Z3949,Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
