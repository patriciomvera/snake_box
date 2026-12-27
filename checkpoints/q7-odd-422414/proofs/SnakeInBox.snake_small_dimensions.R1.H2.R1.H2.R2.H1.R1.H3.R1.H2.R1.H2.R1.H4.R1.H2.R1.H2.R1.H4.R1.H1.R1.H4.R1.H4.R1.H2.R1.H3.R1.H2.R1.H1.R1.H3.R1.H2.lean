import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10939990040) (lf 155655) (lf 155655)) (lf 123708011454621) (lf 1532063) (lf 7181459499)) (node (node (lf 25840603766799) (lf 16644333688) (lf 25840603766799) (lf 25840603766799)) (lf 129204361732267) (lf 6241787981) (lf 112434528969722038816768052)) (node (node (lf 117110136348821) (lf 126458870415456) (lf 117110136348821) (lf 117110136348821)) (lf 7084346957107568115856) (lf 6241820693) (lf 3424537)) (node (lf 8043618172539944263818) (lf 66524816023577) (lf 139103053652125) (lf 3375457))) (node (node (node (lf 10134560903) (lf 100066027552796) (lf 10134560903) (lf 10134560903)) (lf 368681) (lf 869298094524989600) (lf 139104127639757)) (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (lf 7315234829) (lf 13960298694) (lf 1135041812513849524)) (node (node (lf 10671546503) (lf 138553901154406) (lf 10671546503) (lf 10671546503)) (lf 6863008549520194945170) (lf 66526963769429) (lf 3227941)) (node (lf 8117414157133615939724) (lf 9150449853405433495704) (lf 123709823778976) (lf 3342701))) (node (node (node (lf 900812294115631238) (lf 105563719991326) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875314855) (lf 1630343) (lf 1974385)) (node (node (lf 6493974569610265067656) (lf 12483076154) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3154436111) (lf 15101206673) (lf 1711436585663037500)) (node (lf 720660063086346376) (lf 12685058197) (lf 120960977617050) (lf 3424567)) (node (lf 18144022470681) (lf 68723839311931) (lf 57731273482279) (lf 3424633))) (node (node (node (lf 13624270987) (lf 12483584058) (lf 13624270987) (lf 13624270987)) (lf 12416524455) (lf 1044949476249747592) (lf 1666395641519816786)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 35737416572945) (lf 14295916691) (lf 3285391)) (node (lf 50031738707979) (lf 12416639127) (lf 105180088500219139439820828) (lf 3178821)) (node (lf 35736342700049) (lf 106115557073053) (lf 132506789404873) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 105563317338136) (lf 1335431) (lf 1335431)) (lf 123708011454609) (lf 864793395251757214) (lf 130307900137643)) (node (node (lf 87420906365067) (lf 102266258800686) (lf 87420906365067) (lf 87420906365067)) (lf 129205167022219) (lf 14027432139) (lf 136905641320661)) (node (node (lf 30238650343447) (lf 136354475212896) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 14295916693) (lf 3375389)) (node (lf 85837127663781805736280084) (lf 136901614297257) (lf 9298167940976811278492) (lf 3514795))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (lf 1482915) (lf 11953940565911115726914) (lf 139104396091565)) (node (node (lf 82209907429036952849072140) (lf 123157516910646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685025453) (lf 13557612686) (lf 1693419988130267224)) (node (node (lf 1253401) (lf 138554169589866) (lf 1253401) (lf 1253401)) (lf 4094074931) (lf 53332287234073) (lf 3162407)) (node (lf 18144022454295) (lf 1414163272303001626) (lf 1859683) (lf 3482023))) (node (node (node (lf 2885787659) (lf 10604027934) (lf 2885787659) (lf 2885787659)) (lf 127005875298439) (lf 5973352521) (lf 7584161841)) (node (node (lf 7674638256168252850312) (lf 133053390143546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702695) (lf 132505178579089) (lf 139104664527037)) (node (lf 828750302635262088) (lf 1499191) (lf 53332555817045) (lf 3391803)) (node (lf 18144022437905) (lf 68723839311925) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 1155085) (lf 14631067738) (lf 1155085) (lf 1155085)) (lf 15637815465) (lf 14698520779) (lf 134706483716307)) (node (node (lf 12013756563) (lf 15704342595) (lf 12013756563) (lf 12013756563)) (lf 132503030849709) (lf 16309248211) (lf 3449251)) (node (lf 120407194837147) (lf 12282290327) (lf 123709890977949) (lf 3342661)) (node (lf 88521357631641) (lf 139100905906333) (lf 136905372803273) (lf 105562780467216)))) (node (node (node (node (lf 89070240874630) (lf 128653061865496) (lf 89070240874630) (lf 89070240874630)) (lf 319523) (lf 1441187618913452064) (lf 1062978719843958954)) (node (node (lf 10671497359) (lf 123156980039726) (lf 10671497359) (lf 10671497359)) (lf 1417261) (lf 14832771277) (lf 134706483601589)) (node (node (lf 10268893331) (lf 16107044965) (lf 10268893331) (lf 10268893331)) (lf 63225878470707) (lf 1098999269653364884) (lf 3359007)) (node (lf 103914386186389) (lf 136901614280857) (lf 53332555800609) (lf 3309923))) (node (node (node (lf 13356032135) (lf 133051376877596) (lf 13356032135) (lf 13356032135)) (lf 98967590600866) (lf 14228750536) (lf 1135039063399170220)) (node (node (lf 114908697059469) (lf 131953610063926) (lf 114908697059469) (lf 114908697059469)) (lf 15906218125) (lf 62128917192721) (lf 136905641238713)) (node (node (lf 84628054252200188107210760) (lf 136355683172466) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4094074901) (lf 1558296054712647754) (lf 3359023)) (node (lf 1288046537603203086) (lf 12550824107) (lf 133056343859362) (lf 3506547))) (node (node (node (lf 2885902347) (lf 133051511095326) (lf 2885902347) (lf 2885902347)) (lf 1384489) (lf 7047028745) (lf 132507057660081)) (node (node (lf 1812111379) (lf 119859653066816) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 132506252353681) (lf 139104597409980)) (node (lf 50029725442067) (lf 30239992635415) (lf 68725718605909) (lf 3277117)) (node (lf 53328528793617) (lf 106115557187757) (lf 127008761233574) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 15436374118) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123400) (lf 15772377291) (lf 134156727763122)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 1089990970819895442) (lf 3383707)) (node (lf 120407060603019) (lf 35737953558569) (lf 121510733389981) (lf 3162451)) (node (lf 123705863954585) (lf 9298023808194401632412) (lf 1117024664621465768) (lf 126453501706256)))) (node (node (node (node (lf 1543626759) (lf 138548666662936) (lf 1543626759) (lf 1543626759)) (lf 1368227) (lf 12953559217) (lf 110016382146554406048989228)) (node (node (lf 10671480967) (lf 131953073193006) (lf 10671480967) (lf 10671480967)) (lf 7315234859) (lf 14027415751) (lf 139104664330421)) (node (node (lf 10268893319) (lf 128658296356966) (lf 10268893319) (lf 10268893319)) (lf 133602945179827) (lf 1720470) (lf 3490079)) (node (lf 121508719730837) (lf 136901614182553) (lf 1585320401054597152) (lf 3342697))) (node (node (node (lf 110511187370119) (lf 10940039198) (lf 110511187370119) (lf 110511187370119)) (lf 30239724199943) (lf 13490512007) (lf 876647)) (node (node (lf 97317584773263) (lf 105565599039546) (lf 97317584773263) (lf 97317584773263)) (lf 3288719399) (lf 15101206729) (lf 16712007864)) (node (lf 101715094462601) (lf 16443154611) (lf 121510733439179) (lf 3277107)) (node (lf 10671579287) (lf 1548349) (lf 893029) (lf 3342709))) (node (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (lf 3288670217) (lf 13490512009) (lf 132506990543024)) (node (node (lf 3422773267) (lf 128655746220096) (lf 3422773267) (lf 3422773267)) (lf 62126769446959) (lf 12470404363979179180050) (lf 1139544861982818492)) (node (lf 32437673615371) (lf 1396146124410372118) (lf 53332555767837) (lf 3440961)) (node (lf 53328528777241) (lf 139100906021037) (lf 66527500754985) (lf 3383707))) (node (node (node (lf 918828892453707914) (lf 16107462768) (lf 918828892453707914) (lf 918828892453707914)) (lf 58827831894059) (lf 1053962173263995018) (lf 66528306159701)) (node (node (lf 86321931657363) (lf 131956025983066) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 7852433491) (lf 3522833)) (node (lf 120409073868939) (lf 66524279136281) (lf 139103322218701) (lf 3490139)) (node (lf 106113677893785) (lf 1581231) (lf 1925227) (lf 136349106503696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 95667712540696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677861009) (lf 1499311) (lf 7181262891)) (node (node (lf 25840603750411) (lf 16912449571) (lf 25840603750411) (lf 25840603750411)) (lf 129205167038635) (lf 7315529805) (lf 112434676543674628493180980)) (node (node (lf 954862087519248530) (lf 128657893703776) (lf 954862087519248530) (lf 954862087519248530)) (lf 8855301943827497320616) (lf 7852433429) (lf 3490073)) (node (lf 8043618172539877081226) (lf 136901614297269) (lf 9298167940976811344076) (lf 3408225))) (node (node (node (lf 11208302727) (lf 102265050841116) (lf 11208302727) (lf 11208302727)) (lf 10773348927599370633250) (lf 614467) (lf 139104127639725)) (node (node (lf 26939175854093) (lf 105565330604086) (lf 26939175854093) (lf 26939175854093)) (lf 11879686315) (lf 114362766901390) (lf 1135043461982617780)) (node (node (lf 12282224791) (lf 131957099724906) (lf 12282224791) (lf 12282224791)) (lf 8929061901273753084066) (lf 53332287332377) (lf 3260709)) (node (lf 8117414155484147122316) (lf 1531963) (lf 15101296800) (lf 3162479))) (node (node (node (lf 900812294652502150) (lf 10603749406) (lf 900812294652502150) (lf 900812294652502150)) (lf 127004935774343) (lf 15503777927) (lf 7584194665)) (node (node (lf 7674566190327676371080) (lf 126456320278586) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11142049619144025096206) (lf 16174948497) (lf 1711436585662906428)) (node (lf 828750302635278484) (lf 16443220149) (lf 120960977551514) (lf 3506487)) (node (lf 18144022470673) (lf 68723570860085) (lf 7047274535) (lf 3449251))) (node (node (node (lf 11476885643) (lf 12885426211) (lf 11476885643) (lf 11476885643)) (lf 15637749927) (lf 1663051) (lf 1666395641519816754)) (node (node (lf 10403111059) (lf 14630469699) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 133605361361107) (lf 3293443)) (node (lf 85232590957988797898440714) (lf 101717107859607) (lf 123709890978005) (lf 3227973)) (node (lf 53328528744465) (lf 139101174472877) (lf 132506789404841) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 119856968712216) (lf 1204363) (lf 1204363)) (lf 7084274890716363292816) (lf 1581121) (lf 129207851638955)) (node (node (lf 9731956875) (lf 105564793733166) (lf 9731956875) (lf 9731956875)) (lf 6862972516324592599178) (lf 14832738507) (lf 136905641320629)) (node (node (lf 30238650327059) (lf 138553498501216) (lf 30238650327059) (lf 30238650327059)) (lf 32439284441139) (lf 16443482325) (lf 3391773)) (node (lf 85837127663781805736280076) (lf 136901614297241) (lf 9298154428528259072156) (lf 3539297))) (node (node (node (lf 13355835527) (lf 126454307012636) (lf 13355835527) (lf 13355835527)) (lf 1417385) (lf 1679561) (lf 132507057627309)) (node (node (lf 82209907429036952849072136) (lf 12214640694) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906250925) (lf 1712209) (lf 1693419988130267192)) (node (node (lf 48932092846103) (lf 133057014022256) (lf 48932092846103) (lf 48932092846103)) (lf 7852171315) (lf 66526963769369) (lf 3244331)) (node (lf 1288047087694594070) (lf 1414163272302936090) (lf 106993846205060452603936802) (lf 3359091))) (node (node (node (lf 1812062219) (lf 126454441230366) (lf 1812062219) (lf 1812062219)) (lf 6715398561535624495238) (lf 7047094345) (lf 7583965233)) (node (node (lf 7674638256168252833928) (lf 136351925076026) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702671) (lf 132506252353737) (lf 139104664395965)) (node (lf 1269787) (lf 31339772796967) (lf 53332555817037) (lf 3440955)) (node (lf 35736342749209) (lf 68723839311917) (lf 127558852821190) (lf 3219847))) (node (node (node (lf 42333143965709) (lf 15033172003) (lf 42333143965709) (lf 42333143965709)) (lf 12416524425) (lf 15772262603) (lf 134706483585203)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 14698569875) (lf 3482023)) (node (lf 102814874558611) (lf 1515577) (lf 139103053766869) (lf 3424585)) (node (lf 88521357631633) (lf 7084401006900703232156) (lf 136905372803241) (lf 9664225296)))) (node (node (node (node (lf 1006706695) (lf 131951596797976) (lf 1006706695) (lf 1006706695)) (lf 352291) (lf 1441187618913386528) (lf 129758144315562)) (node (node (lf 11745239183) (lf 11677769774) (lf 11745239183) (lf 11745239183)) (lf 3288703019) (lf 15906513101) (lf 139104933028053)) (node (node (lf 87421443301511) (lf 16241279077) (lf 87421443301511) (lf 87421443301511)) (lf 63225610002451) (lf 14161600663) (lf 3408159)) (node (lf 103914386186381) (lf 106115288604825) (lf 1585320401323098192) (lf 3342691))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 1630279) (lf 925803)) (node (node (lf 88520417992841) (lf 133053121708086) (lf 88520417992841) (lf 88520417992841)) (lf 8707709976289488486540) (lf 15101206733) (lf 16712106216)) (node (node (lf 84122774184073) (lf 138554706460786) (lf 84122774184073) (lf 84122774184073)) (lf 12416622771) (lf 1558296054712647706) (lf 3457327)) (node (lf 10805829783) (lf 12550824091) (lf 133056612294818) (lf 3539315))) (node (node (node (lf 5033517067) (lf 136350046027806) (lf 5033517067) (lf 5033517067)) (lf 3288670247) (lf 99135754527527676485877768) (lf 132506789224625)) (node (node (lf 3422724115) (lf 123158187999296) (lf 3422724115) (lf 3422724115)) (lf 35737416622125) (lf 8855446076609772716176) (lf 139104597278908)) (node (lf 50031738724379) (lf 1396146674501828646) (lf 68725718605901) (lf 3350935)) (node (lf 53330676293663) (lf 106115557187741) (lf 1908841) (lf 3441021))) (node (node (node (lf 112710479126669) (lf 15704342563) (lf 112710479126669) (lf 112710479126669)) (lf 1400875) (lf 14698504331) (lf 133605831098546)) (node (node (lf 15944596496403) (lf 123159932829786) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766673) (lf 1744981) (lf 3244303)) (node (lf 120409073885339) (lf 35737953558553) (lf 139103053766813) (lf 3359067)) (node (lf 123705863954577) (lf 9298010295745849426076) (lf 1080992019110232232) (lf 128652524994576)))) (node (node (node (node (lf 2617368583) (lf 86871887822876) (lf 2617368583) (lf 2617368583)) (lf 1400995) (lf 12953526449) (lf 139104396091627)) (node (node (lf 11745222791) (lf 133052584837166) (lf 11745222791) (lf 11745222791)) (lf 4094042157) (lf 14027415695) (lf 1135043461982863572)) (node (node (lf 12282175639) (lf 131956831289446) (lf 12282175639) (lf 12282175639)) (lf 133603213615283) (lf 14094483606) (lf 3522847)) (node (lf 6936696433977169445004) (lf 7084382990303170461848) (lf 12986944727638820388896) (lf 3178861))) (node (node (node (lf 92919001391241) (lf 95668115193886) (lf 92919001391241) (lf 92919001391241)) (lf 56628540203047) (lf 15503794375) (lf 876591)) (node (node (lf 97316510998665) (lf 12482797626) (lf 97316510998665) (lf 97316510998665)) (lf 3288719375) (lf 16174948553) (lf 136905574121656)) (node (lf 101715094446217) (lf 12685090997) (lf 121510733439131) (lf 3309875)) (node (lf 10671546511) (lf 35738222026805) (lf 958565) (lf 3252619))) (node (node (node (lf 13624254603) (lf 12214255651) (lf 13624254603) (lf 13624254603)) (lf 7046832169) (lf 15638077641) (lf 132506722107568)) (node (node (lf 5570453523) (lf 131954281152576) (lf 5570453523) (lf 5570453523)) (lf 62125695688721) (lf 12470512450370236071954) (lf 3162371)) (node (lf 50029859659787) (lf 12416639155) (lf 68725987057741) (lf 3506497)) (node (lf 35736342732817) (lf 139100906021021) (lf 66527500509225) (lf 83572547584016))) (node (node (node (lf 1171471) (lf 16241279011) (lf 1171471) (lf 1171471)) (lf 58827831861259) (lf 5436448843) (lf 66528306159669)) (node (node (lf 117108257235091) (lf 133055537627226) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607913) (lf 6241853525) (lf 3178773)) (node (lf 6862900449933387776138) (lf 35737953542169) (lf 123709890863261) (lf 3539291)) (node (lf 123705863938201) (lf 1581215) (lf 7315742819) (lf 138548129792016))))) (node (node (node (node (node (lf 1138823) (lf 100065759117336) (lf 1138823) (lf 1138823)) (lf 123705863905425) (lf 1499295) (lf 130307900334283)) (node (node (lf 25840603750407) (lf 16912769148) (lf 25840603750407) (lf 25840603750407)) (lf 129204227498123) (lf 5436448781) (lf 112434676557187076642734132)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 14832804051) (lf 3522841)) (node (lf 1286173) (lf 106115288719513) (lf 8265136760400524181660) (lf 3440993))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 1384611) (lf 680003) (lf 130307900154029)) (node (node (lf 44533509398543) (lf 12214362166) (lf 44533509398543) (lf 44533509398543)) (lf 12684992683) (lf 13960298638) (lf 2039929)) (node (node (lf 12282159239) (lf 133056611369066) (lf 12282159239) (lf 12282159239)) (lf 1482805) (lf 66526426865689) (lf 3309861)) (node (lf 8117414157133615890572) (lf 33539064487979) (lf 123709823778976) (lf 3211631))) (node (node (node (lf 1138699) (lf 119857371365406) (lf 1138699) (lf 1138699)) (lf 127005875364007) (lf 15503777927) (lf 7584194609)) (node (node (lf 7674638247921714299016) (lf 128655343566906) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702699) (lf 132506252353741) (lf 1711436585126035516)) (node (lf 828746454143238280) (lf 16443154581) (lf 120410617757850) (lf 3522871)) (node (lf 35736342749213) (lf 68723570860077) (lf 6913024039) (lf 3506553))) (node (node (node (lf 13624369291) (lf 12886237248) (lf 13624369291) (lf 13624369291)) (lf 12416589993) (lf 58829979607051) (lf 1666395641519685682)) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (lf 62126769446929) (lf 120410819158163) (lf 3326211)) (node (lf 87421711769747) (lf 12282388631) (lf 123709890977997) (lf 3260741)) (node (lf 53330676293657) (lf 139101174472861) (lf 136904835915977) (lf 100065222246416)))) (node (node (node (node (lf 1335435) (lf 123155503644696) (lf 1335435) (lf 1335435)) (lf 8265006124671624741008) (lf 35738222010417) (lf 129758144512202)) (node (node (lf 87420906365063) (lf 11677491246) (lf 87420906365063) (lf 87420906365063)) (lf 8633859947400709554314) (lf 15906480331) (lf 139104664576213)) (node (node (lf 30238650327047) (lf 15435874405) (lf 30238650327047) (lf 30238650327047)) (lf 63225610018867) (lf 14832803989) (lf 3490077)) (node (lf 103914654638235) (lf 106115288703129) (lf 9298167940976408625308) (lf 3162467))) (node (node (node (lf 11208417415) (lf 128653330300956) (lf 11208417415) (lf 11208417415)) (lf 1482921) (lf 1745097) (lf 1080994218401956012)) (node (node (lf 79724190736521) (lf 126456051843126) (lf 79724190736521) (lf 79724190736521)) (lf 12684992653) (lf 53331750395921) (lf 1693419988130136120)) (node (node (lf 84628054144109948558278664) (lf 136355548954736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3825639445) (lf 1794139) (lf 3309867)) (node (lf 1288047087694594062) (lf 1414162721943142426) (lf 133606435250403) (lf 3391859))) (node (node (node (lf 2885804043) (lf 128653464518686) (lf 2885804043) (lf 2885804043)) (lf 8486322021408760414342) (lf 5436416009) (lf 132507057856721)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 11745452175) (lf 123709085524113) (lf 139104127525053)) (node (lf 32437673631771) (lf 31339772796951) (lf 68725987057755) (lf 3506491)) (node (lf 53328528793625) (lf 68723839311901) (lf 127558852821158) (lf 3375485))) (node (node (node (lf 86321394720907) (lf 15033720928) (lf 86321394720907) (lf 86321394720907)) (lf 15637881001) (lf 13758980235) (lf 134156727894226)) (node (node (lf 14161436819) (lf 16241279043) (lf 14161436819) (lf 14161436819)) (lf 106114751783057) (lf 16309182611) (lf 3514795)) (node (lf 120407060603027) (lf 35737953558581) (lf 121510733455517) (lf 3162443)) (node (lf 123705863954589) (lf 9298023808194401697964) (lf 132506789159081) (lf 119856431841296)))) (node (node (node (node (lf 1543577607) (lf 133051108442136) (lf 1543577607) (lf 1543577607)) (lf 417827) (lf 1441187618644951072) (lf 129207784521898)) (node (node (lf 10671480971) (lf 126455514972206) (lf 10671480971) (lf 10671480971)) (lf 4094009387) (lf 14027432077) (lf 139104933028021)) (node (node (lf 100615985504407) (lf 16643981413) (lf 100615985504407) (lf 100615985504407)) (lf 92487031301390908245950482) (lf 1720518) (lf 3440927)) (node (lf 103914386137229) (lf 136902151184553) (lf 1585320401323098144) (lf 3211625))) (node (node (node (lf 40134926016521) (lf 138548935098396) (lf 40134926016521) (lf 40134926016521)) (lf 30239724216359) (lf 1646791) (lf 925799)) (node (node (lf 97316511015049) (lf 136351656640566) (lf 97316511015049) (lf 97316511015049)) (lf 1433647) (lf 16174948557) (lf 136905574121656)) (node (node (lf 101715094462613) (lf 138555109113976) (lf 101715094462613) (lf 101715094462613)) (lf 12685058227) (lf 1558296054712582170) (lf 3211569)) (node (lf 10805829775) (lf 12550758555) (lf 827491) (lf 3277173))) (node (node (node (lf 9597722763) (lf 138549069316126) (lf 9597722763) (lf 9597722763)) (lf 7046766631) (lf 14027399367) (lf 132506990739664)) (node (node (lf 1812127763) (lf 12885729344) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 1728595) (lf 139104060407996)) (node (lf 32437673615379) (lf 1396146674501828630) (lf 68725718605853) (lf 3375425)) (node (lf 18143888220177) (lf 103916399665309) (lf 66528037642343) (lf 3506557))) (node (node (node (lf 112711552966797) (lf 15704809578) (lf 112711552966797) (lf 112711552966797)) (lf 32438747504683) (lf 15772246155) (lf 2007157)) (node (node (lf 46731190542357) (lf 126458467762266) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607917) (lf 5973385299) (lf 3457297)) (node (lf 120407194820755) (lf 66524816023607) (lf 139103322218709) (lf 3391835)) (node (lf 123708011454623) (lf 1581243) (lf 1117020816129196200) (lf 131951059927056)))) (node (node (node (node (lf 2617434119) (lf 10940022812) (lf 2617434119) (lf 2617434119)) (lf 1466531) (lf 12953526433) (lf 132507057873101)) (node (node (lf 11745353871) (lf 136351119769646) (lf 11745353871) (lf 11745353871)) (lf 3288702989) (lf 14027382927) (lf 1135043461982863540)) (node (node (lf 10671546515) (lf 133056342933606) (lf 10671546515) (lf 10671546515)) (lf 133602810945683) (lf 1622166) (lf 3178789)) (node (lf 8117288054694580748428) (lf 9150449853405433594024) (lf 123709890896033) (lf 3244397))) (node (node (node (lf 110511187435657) (lf 100066161770526) (lf 110511187435657) (lf 110511187435657)) (lf 56628540137479) (lf 13490512007) (lf 843823)) (node (node (lf 114910844559501) (lf 119859250413626) (lf 114910844559501) (lf 114910844559501)) (lf 3154468903) (lf 14027399313) (lf 2072701)) (node (lf 101715631349897) (lf 12416622741) (lf 120410684874907) (lf 3359031)) (node (lf 720663361889681550) (lf 35738222026797) (lf 1892455) (lf 3375481))) (node (node (node (lf 10403045515) (lf 12215148598) (lf 10403045515) (lf 10403045515)) (lf 3825541129) (lf 14027399305) (lf 1990771)) (node (node (lf 10134659219) (lf 133053792796736) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 14698586323) (lf 3187075)) (node (lf 50031738740763) (lf 101717107957911) (lf 53332555702301) (lf 3522881)) (node (lf 53328528777233) (lf 106115557138589) (lf 108807456308923179341512744) (lf 85771570872336))) (node (node (node (lf 17043571204107) (lf 16241680498) (lf 17043571204107) (lf 17043571204107)) (lf 90068884478223274941366282) (lf 6241755211) (lf 68727329415253)) (node (node (lf 99516339658901) (lf 136354072559706) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 7852466261) (lf 3277077)) (node (lf 8043492070650799079562) (lf 66524816023605) (lf 139103322218653) (lf 3244381)) (node (lf 106113677893777) (lf 1532087) (lf 7315742795) (lf 85772107743256))))) (node (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (lf 123708011454617) (lf 1433759) (lf 130307900334251)) (node (node (lf 9961448974183116652550) (lf 100067235512366) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 129204361715851) (lf 7315628109) (lf 139104933028083)) (node (node (lf 17044108140563) (lf 133055940280416) (lf 17044108140563) (lf 17044108140563)) (lf 8855301943827363070096) (lf 16443416787) (lf 3244315)) (node (lf 85837127537679366701088780) (lf 136902151184567) (lf 9298167940976811344028) (lf 3490145))) (node (node (node (lf 10134610055) (lf 119857237147676) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 811075) (lf 139104396091597)) (node (node (lf 44531361882121) (lf 119858981978166) (lf 44531361882121) (lf 44531361882121)) (lf 15906218155) (lf 13960265870) (lf 66528305946681)) (node (node (lf 6715326495144419672198) (lf 136355146301546) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825639475) (lf 66526963769417) (lf 3326245)) (node (lf 1302559) (lf 1414163272303001642) (lf 15101198496) (lf 3285391))) (node (node (node (lf 1006739467) (lf 123155906297886) (lf 1006739467) (lf 1006739467)) (lf 127005338427527) (lf 1646665) (lf 7584161873)) (node (node (lf 7674638256168252850316) (lf 131953878499386) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524510351) (lf 123709085556881) (lf 139104664527069)) (node (lf 828750302635278472) (lf 9002857885867424759956) (lf 1810525) (lf 3359035)) (node (lf 53328528793629) (lf 68723570860061) (lf 128108608643271) (lf 3539321))) (node (node (node (lf 13624500363) (lf 14630469667) (lf 13624500363) (lf 13624500363)) (lf 11879653513) (lf 12175328511995280900106) (lf 1666395090623021106)) (node (node (lf 14161207443) (lf 15435874371) (lf 14161207443) (lf 14161207443)) (lf 91882494582086001678942224) (lf 133604958691475) (lf 3350935)) (node (lf 87421711769739) (lf 100617327796375) (lf 139103322218715) (lf 3293509)) (node (lf 53330676293649) (lf 139100905971869) (lf 136904835915945) (lf 102264245534736)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 1335331) (lf 1441187618913452080) (lf 129758144512170)) (node (node (lf 9731956871) (lf 119858445107246) (lf 9731956871) (lf 9731956871)) (lf 8633913990596238000266) (lf 13758980237) (lf 139104664576181)) (node (node (lf 87421443301523) (lf 15704342629) (lf 87421443301523) (lf 87421443301523)) (lf 32439284424723) (lf 16443416725) (lf 3522845)) (node (lf 86322065875085) (lf 136902151184565) (lf 1843297) (lf 3195235))) (node (node (node (lf 13355901063) (lf 131951865233436) (lf 13355901063) (lf 13355901063)) (lf 1482925) (lf 1745101) (lf 1135037413930401964)) (node (node (lf 97316511015053) (lf 128655075131446) (lf 97316511015053) (lf 97316511015053)) (lf 15906349229) (lf 53331750363153) (lf 1693419987324829752)) (node (node (lf 84628054252200188107210772) (lf 138554572243056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852204085) (lf 51133398212635) (lf 3326251)) (node (lf 1288047087694561294) (lf 12685107371) (lf 128658297348258) (lf 3424627))) (node (node (node (lf 5033287691) (lf 131951999451166) (lf 5033287691) (lf 5033287691)) (lf 8486322024707295297670) (lf 7047159881) (lf 132507057856689)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (lf 792729753094504590) (lf 132505178546321) (lf 139104597410012)) (node (lf 50029859676187) (lf 31339772698647) (lf 53332555816989) (lf 3522875)) (node (lf 35736342749201) (lf 95509714816837451367415836) (lf 127558852591782) (lf 3391869))) (node (node (node (lf 112710479093899) (lf 15435874339) (lf 112710479093899) (lf 112710479093899)) (lf 15637749897) (lf 129207314784459) (lf 134156727894194)) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607919) (lf 133605361344659) (lf 3547567)) (node (lf 102814874558603) (lf 66524279136309) (lf 139103053766861) (lf 3342667)) (node (lf 88521357598865) (lf 9298023808194401697948) (lf 136904835670185) (lf 123154966773776)))) (node (node (node (node (lf 2617319431) (lf 136349643374616) (lf 2617319431) (lf 2617319431)) (lf 811043) (lf 12953559225) (lf 1941613)) (node (node (lf 11745222795) (lf 128654538260526) (lf 11745222795) (lf 11745222795)) (lf 3020251149) (lf 15906611405) (lf 136905641074869)) (node (node (lf 10671562903) (lf 16912449637) (lf 10671562903) (lf 10671562903)) (lf 92487031319405306755432466) (lf 14094483606) (lf 3473695)) (node (lf 121506572181645) (lf 136902151184537) (lf 1585320401323032608) (lf 3309929))) (node (node (node (lf 84122371432583) (lf 10603487262) (lf 84122371432583) (lf 84122371432583)) (lf 56628540153895) (lf 15503794375) (lf 925743)) (node (node (lf 114908697059465) (lf 138550679928886) (lf 114908697059465) (lf 114908697059465)) (lf 3288719403) (lf 14027432081) (lf 16712106168)) (node (lf 101715631349911) (lf 12148170901) (lf 1558295504352788506) (lf 3162419)) (node (lf 87421577519247) (lf 846779546229620890) (lf 860261) (lf 3309941))) (node (node (node (lf 10403029131) (lf 11677319203) (lf 10403029131) (lf 10403029131)) (lf 3825606697) (lf 15638012103) (lf 132506990739632)) (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 35737416622097) (lf 63228026183699) (lf 1139544861982818492)) (node (lf 50029859659795) (lf 1396146674501730326) (lf 68725987057749) (lf 3408193)) (node (lf 35736342732825) (lf 139100906021045) (lf 66527500755017) (lf 3539325))) (node (node (node (lf 918828891648401546) (lf 16107044899) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827831877675) (lf 129207314768011) (lf 68727597867123)) (node (node (lf 10182981059645553156114) (lf 128657491050586) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030833297) (lf 6241820755) (lf 3490065)) (node (lf 120407194820747) (lf 66524279136297) (lf 123709890928797) (lf 3440987)) (node (lf 88521223381137) (lf 1581239) (lf 1117024664621220008) (lf 133050571571216)))) (node (node (node (node (lf 9597689991) (lf 95667980976156) (lf 9597689991) (lf 9597689991)) (lf 1859747) (lf 12953460897) (lf 132507057873069)) (node (node (lf 6420178585566483398790) (lf 138550143057966) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7315365933) (lf 13624729743) (lf 1117027414004367540)) (node (node (lf 12282159251) (lf 136354877866086) (lf 12282159251) (lf 12282159251)) (lf 133603213598867) (lf 14094483606) (lf 3195173)) (node (lf 8117414157133615939732) (lf 9150449853405433594008) (lf 15101296848) (lf 3309933))) (node (node (node (lf 756688309946753158) (lf 102265185058846) (lf 756688309946753158) (lf 756688309946753158)) (lf 88859811084653856798556166) (lf 1892551) (lf 1648379043383132206)) (node (node (lf 114910844559497) (lf 123157785346106) (lf 114910844559497) (lf 114910844559497)) (lf 3154468879) (lf 16175079633) (lf 1711436585663037532)) (node (lf 6789122479188201341064) (lf 16443187381) (lf 120960977617098) (lf 3408183)) (node (lf 1318945) (lf 35738222026781) (lf 7047274595) (lf 3408249))) (node (node (node (lf 11476787339) (lf 12482723875) (lf 11476787339) (lf 11476787339)) (lf 11879653543) (lf 15638012041) (lf 64329148424243)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 16309199059) (lf 3227907)) (node (lf 50031738707987) (lf 12416639143) (lf 68725987057693) (lf 3547567)) (node (lf 53330676293661) (lf 139101174472885) (lf 136905372803303) (lf 86871082516496))) (node (node (node (lf 17043571204103) (lf 16643981347) (lf 17043571204103) (lf 17043571204103)) (lf 90068884532266470469812234) (lf 7315497035) (lf 68727597867061)) (node (node (lf 117108525703317) (lf 138553095848026) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 5973385237) (lf 3375385)) (node (lf 8043618172539944263826) (lf 66524816023593) (lf 139103053717661) (lf 3318163)) (node (lf 123705863938193) (lf 1532079) (lf 7315742763) (lf 86871619387416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x222a49bc4e90a29 0x1fa216dc2db05ca 0xb6e16d87e305b2 0x18dc44a80930fe1) (w 0x115425249398c6a 0x18dc44a493b8952 0x18f444c493d9236 0x1c4249ec93d0c6a)) (q (w 0x25063aa893f8fb2 0x14ac40749438356 0x24142958812928b 0x5740d54947925a) (w 0x214c46581d31293 0x17c04f494b91fa 0x253e25b84a4929b 0x1bbc3ae49518126))) (q (q (w 0x24024a9c4150ebb 0x1d6a4a2c91f128a 0x255638c84150dda 0x1d644abc7c30f81) (w 0x256e20a86ab12b3 0x172a4aec15d117d 0x1f64398495f8b5a 0x1f043e187848e63)) (q (w 0x1ab44b0c5990f83 0x23d40ae88c292c7 0x259e49f878092cb 0x1f643de4969835e) (w 0x25b63ec878092d7 0x1e043a3c7d90e8d 0x1d9c3bf872492df 0x25ce21489718446)))) (q (q (q (w 0x14fa4b5c96b0e79 0x98c2fb497588e2 0x25e6274853e92ef 0x10c24bdc027094d) (w 0x1c6a4bec4b7097a 0x1e2437b497f8dde 0x26061df882e8def 0x260e25881e30b31)) (q (w 0x246a4c2c1190a39 0x6b24c3c6330c72 0x262e0e9898982ba 0x26360e981cf0fdd) (w 0x424c7c43f0fe1 0x1cda4c8c21d063e 0xc5438e87378f92 0xdd41a943158446))) (q (q (w 0x103e1e0840e9327 0x10c24cac4550a39 0x4240d74997896a 0xccc1904999839a) (w 0xa9415386d09337 0x267e3a38754933b 0x186c32a49a1874e 0x1df43dd87629347)) (q (w 0x19c24d2c5610852 0x186c30649a78d0e 0x104c4a081ae9353 0x23841e988cc9357) (w 0x26b61c6823087a7 0xf4c1f283db1171 0x1f3c3e8878287a7 0x26c625f85a6935f))))) (q (q (q (q (w 0x26ce1fd83f91075 0x5024dac6f10f99 0x1e243c349b7822e 0x165c4ddc75b1373) (w 0x26fe26585a6937b 0xd5c374c6e90e81 0x27064da87108e83 0x1d5a4e1c9670b2d)) (q (w 0x104c4e2c7cf0fa2 0x5b40b88010938f 0x272e3ec87729393 0x1bb43a649cd8f02) (w 0x1d263e88748939f 0x273c3bc49d18e26 0x21844e488bc939f 0x21a6434801093a7))) (q (q (w 0x274c0b9816b02de 0x27564e587cc93a7 0x424ebc8850021 0x21b4008486590ca) (w 0x2186430801090db 0x15d44ecc4b90861 0x276e2d185a70af2 0x27624eec43f0941)) (q (w 0x15d421849d98aca 0xe4c4d649df8af2 0x15bc2348542935b 0x278e4dd841293c3) (w 0x5fa375c6eb0e65 0x10c20bfc1810016 0x5dc00841818966 0x1f6439e473382ea)))) (q (q (q (w 0x279e4b5835693cb 0x1d524f4c9590d59 0x27b61ab89eb93ca 0x1d0a4f7c3090751) (w 0x1c641ab89f18dda 0x27d6374871493e7 0x27c638c89f106b1 0x10c242ec85d0021)) (q (w 0x1f443e749f78ade 0x1bb6376871893f3 0x22a446983751211 0xc5c37087388e33) (w 0x1d8421446e18e46 0x221644282308e73 0x27ee31b863d0bb9 0x1b9e11186e70e4d))) (q (q (w 0xcb6214832d12e1 0x1462393c6870d6d 0x254432497189d6 0x27fe074801093fb) (w 0xea4500c7490e7d 0x1a1c3374a0386b2 0x281e2d6860e940b 0x129a504c7d10ee9)) (q (w 0x1a1c3594a0b886a 0x283e3138658941b 0x40a508c36b0d6d 0x284e1a0850d0332) (w 0x129c2508061013d 0x285e239853e942b 0x286642786331099 0x286e1e083bf1069)))))) (q (q (q (q (q (w 0x287646183bf1055 0x287e41883bf1191 0x288640f83cd113d 0x288e41683cd1251) (w 0x42512c955035d 0x53c4794a2790b2 0x138428c4a299052 0x97c131865a9457)) (q (w 0x195c22d85f4945b 0x18d44914a2f8cb2 0x18ec44c4a318c72 0x18cc44b4a339246) (w 0x240a519ca330c6e 0x23ca51ac8910c76 0x28de414890b0aaa 0x28e615282af0c25))) (q (q (w 0x134a51dc4930c61 0x129a51ec42d085e 0x9e41d54a3f8886 0x8b41cf4279878e) (w 0xb5c20a439f8742 0x1ebe3e187ae8743 0x1f643d54a418e96 0x291622084a69487)) (q (w 0xe76115822f0739 0x1042523c2650601 0x13742184a49938a 0x26d64da87aa9497) (w 0x166a526c4410951 0x9b42304a4f8f82 0x48408e801094a3 0x1afc4fc87be94a7)))) (q (q (q (w 0x1d542084a558d56 0x29663e486da94af 0x296e11180030e3a 0x1ab233cc6790d59) (w 0x19dc4294a5d8a56 0x1eb63e887ac94bf 0x1eae37887ab0cc5 0xa52fca5f10a9)) (q (w 0x166a36dc6dd0db6 0xbc253459b8a56 0x298633b86648dbb 0x25ae1ab896b0d5d) (w 0x205a531c5050b19 0xeaa532c37306ea 0xdd44454a67933e 0x12ec2184a69910e))) (q (q (w 0x1bbe377874e94d7 0x293c3a7c37914b9 0x87c2d84a4f8a56 0x29763a387cc8b63) (w 0x29b603180650c29 0x21b2537c4710951 0x18430a4a718242 0xdd420a4a7380be)) (q (w 0x29de30d860e94eb 0xd4a53cc6750cc5 0x186c3674a7b9402 0x29fe1ba884094fb) (w 0x27da540c3110ccd 0x2a0e29f89f78ad6 0x1b3a542c1110a2d 0xea2543c6d50686))))) (q (q (q (q (w 0xbe40604a898622 0x2a362f086549517 0x1dc2547c50b0da9 0x2a463b087718f92) (w 0x27623b6c7c90ed9 0x12fc2cf49d98ac6 0x26404e8a269527 0x2a5e2388544952b)) (q (w 0x1fd254cc6930da5 0xb6454dc89905ae 0xb6c54d4a9d856a 0x2a7e1bc88de9537) (w 0x1472550c4350a39 0x10c4282859f0932 0x1512551caa10a32 0x10fc2544aa589d2))) (q (q (w 0x60625c8180954f 0x10c2554c05d0949 0x15942184aab886a 0x2abe1e38824955b) (w 0x12924f3c9e70d55 0x10d42504ab1813a 0x27f604c89fc9567 0x10c255ac48b0a81)) (q (w 0x8bc1834ab788d2 0x196413485f4860f 0x110428f4ab98caa 0x2aee29e85188a3f) (w 0x1a8255ec5050861 0x2afe35986b9067e 0x169a556c5631559 0x6cc2d14ac18366)))) (q (q (q (w 0x1adc13685f29587 0x12fc2504ac58d66 0x20064008010958f 0x1bc637887cd0d89) (w 0x10a40018a590ec1 0xc2c1878a5a8ec3 0x1b2c1a186a2861f 0x146428285a294b3)) (q (w 0x89611280109593 0x168a565c4cb0861 0x200a566c5a70922 0x1652567c88706e6) (w 0x10bc2c449e393c6 0x19425445878b0e 0x1462568c095037a 0x11bc2a14ad389d2))) (q (q (w 0x142c3364ad58ade 0x2b66271854115af 0x1b4a56dc4710941 0x9b435b4add8ace) (w 0x2043f24adf8d66 0x1b841114ae1910e 0x2b8e1d786d08dc3 0x2b960d589670b29)) (q (w 0x1c4a55acab50a89 0x27440d64ae78fa2 0x2ba61e081cf0752 0x2bae22d84550b9d) (w 0x1b3a576c5ad0cd9 0x27d40d74aef855e 0xf342084af186aa 0x27a64f4841095e7))))))) (q (q (q (q (q (q (w 0x1dca57ac4970c5d 0x195a378c5310de2 0x1164021477385f6 0x177c32d4af7804a) (w 0x2bee57081ae95f3 0x1dd257ec3c1116d 0x14d44a4877595ce 0x174c32d4ae782ba)) (q (w 0x2c063578aff85a2 0x2bd2565c4c51595 0x2c0e32d86550556 0x6aa4b3c9670b31) (w 0x70c3fe4b05829a 0x7c0214b078fb6 0x14d2021c0cb018e 0x1945544b098a9a))) (q (q (w 0x14cc4e685949553 0x19843c487b09617 0x1d4c3b74b0d8ef2 0x2c3e00184670dca) (w 0x11ac588c6210c19 0x2c5604884a69627 0x1a24118861f0bed 0x3fc40f4b178d22)) (q (w 0x2c660df81c70292 0x2c6e0d589f506a9 0x8c258ec61b113d 0x259c0d54b1f8c3e) (w 0x2c862f185cc92cf 0x7344014b238482 0xee40d1881e964b 0x2c9e35f86c10aaa)))) (q (q (q (w 0x16542a68b1d1279 0x252438887d90f02 0x207a388c83b1112 0x153c44f8b1d87b6) (w 0x1da42144b298a9a 0x18c41218b208ed3 0xc42e642438462 0x90c1158b170b96)) (q (w 0x16b433686910d1a 0xd9428c4243885e 0x1a24595c6711643 0x20ec0e68710965b) (w 0x2a4c31a8898965f 0x22541fe8b2f1122 0x2cc625f893c965f 0x14ac599c8910b3e))) (q (q (w 0x46c0918803165e 0x22742858519020a 0x2cd608d8802965f 0x2cae5968b2f1655) (w 0x2c7e56f8b1f1589 0x2c7a596c99b0d6d 0x14640728b2d0636 0xd5a18dc6890ce2)) (q (w 0x1f8a58fc6ab0b86 0x25240e88b190076 0xdac53483f51112 0x24f430f8231163e) (w 0x1d3c40181171076 0x1f443df87130e7e 0x21642a686bf0f9e 0x19d444a88870c2e))))) (q (q (q (q (w 0x1a3444f81050d22 0x2c6628585191666 0xd542ca896d0e79 0x2c7e08481cd12db) (w 0x1044597c9c50d89 0x222a59bc3c103ca 0x74c4b64b399366 0xfd4443888b14d2)) (q (w 0x24f430d889f0a9a 0x1294261863092db 0x207c288808b0afe 0x71c11783370fc6) (w 0x25b4388832103a2 0xc2421788591076 0x222c59b88888e23 0x227c2a683fb0802))) (q (q (w 0x200c1bc893d0c36 0x221c30b8711022e 0x1c4628c80e5020a 0x12943c084ab0b2d) (w 0x1cf403d87d912db 0x29a40e9835515e2 0x10239ec8871116 0x7e40a4842105fe)) (q (w 0xcdc19a85110b0e 0x26b41fa8321045a 0x187c44f854d0e7a 0x45c41d893d0c36) (w 0x44388852b1006 0x163c28c810501ca 0x227458c86710612 0x223c59588590636)))) (q (q (q (w 0x1ec5348af08b0f 0x169c25281bf040e 0x20ec093893d097e 0x1292388c105110e) (w 0x4438880951662 0x161c448851901ca 0x227458c86710612 0x223c42c8b2b0636)) (q (w 0x161e32686b28637 0x1c4644583c11111 0xa2a39ec2891321 0x165a3ecc3210016) (w 0x12ac1e383a912de 0x440bc8aa91112 0x146433880e50612 0x272440f81c70296))) (q (q (w 0x227c42c87331076 0x158c2b5850b1122 0xc6c2a2853f0a8e 0x39423a80108637) (w 0x216433987338a32 0x2bca18dc31b0c0a 0x1d124d6c78b0eba 0xbc28c47458ebe)) (q (w 0x12ac25049c98a2a 0x129401584a09633 0x2cee01384a89657 0x1c4228fc51f0882) (w 0x1c4641d89b30802 0xea218dc9c90635 0x12fc5954b3d878e 0x8c45918320967f)))))) (q (q (q (q (q (w 0x16b4153873d0c62 0x2d061ac88869647 0x2c5c2e683670495 0x8cc5a043678b5a) (w 0x18c42f185cd06ca 0x1f4439f83670456 0x16c0328b270f9e 0x3940088b230c2a)) (q (w 0x10bc30b8519020a 0x1a4433a88590486 0x19cc184850b0a1e 0x16b4336868d113e) (w 0x27fa1b3c88f0636 0xd9c56c853f00ca 0x90c33686730a16 0x90e42c831b0b5a))) (q (q (w 0xc6e3f180911075 0x24f21b3c3890d71 0x1f3e12184310c3a 0x27fe02f873d0515) (w 0xc4120873d0fb1 0x1a8c2f385cb0b9a 0x19cc30a83390462 0x18943e785ad0cda)) (q (w 0x90c218848d0c42 0x27342cb424190b2 0x1cf60e9883a8487 0x18743e7c4df0861) (w 0x167a3ecc241127a 0x1eda56cc4970926 0x10a434187670efe 0x2c5e23186148f6f)))) (q (q (q (w 0x179c2e682610d71 0x123424989dc9647 0x90426f87d90862 0x1d8e3b184288483) (w 0x1f662e589770ba1 0x200a4bbc5df0d65 0x221c5348379040e 0x2d0634386ce964f)) (q (w 0x444592cb251075 0x294e42c801114a6 0x2d0e0e881e71671 0xdc0614b458fc6) (w 0x2d2633a86c2968f 0x10a25a5c15d0a69 0xce435147678ece 0x19c25a6c66d0ce6))) (q (q (w 0xa8c11889ff0d16 0x2cac32a86590bd6 0x11ac25a8613094a 0x7340f28b3893ff) (w 0x10c44ff893c969f 0xc6a4ffc8590482 0x200a18dc1d303ce 0x2d4629585190222)) (q (w 0x10c412084b51571 0x22224ffc9ff127a 0x2c760ae814f163a 0x2cb2548ca910851) (w 0x44309828906ca 0x14644e480e50e66 0x1e243bc4b2d90b2 0x19c41208b2c8ef3))))) (q (q (q (q (w 0x1512596c9ff0d12 0x100441d4b5382f2 0x1dc0d14b559112 0x53c1418289103e) (w 0x6ac1dc88890296 0x1f5438d86c31292 0x1e1c3c587890ebe 0x1f8c2a681d10b2e)) (q (w 0x200c0f38a4e8e37 0x101408b888b110e 0x1f8c38d883b1366 0x12ac24c84c30c26) (w 0x1454082893d1572 0x9042a6889d0a32 0x143c33a8b2d085e 0x27fc346889f0a16))) (q (q (w 0x1c6c4ba888e8e37 0x142c59989ff0a16 0x54c5aa471b93fe 0x3fc2884787829e) (w 0xc0420f819a949f 0x1b4425f84c30b12 0xcd449e8a2f0a22 0xc84252822d066e)) (q (w 0x18c02f8059050a 0x1ccc00886130512 0x14644e480e506ca 0x10bc12088590a5a) (w 0x1c6c3388b2d13fe 0x1014117832080b3 0x18c074817b0516 0x15b430985450762)))) (q (q (q (w 0x1b3a19bc97508e2 0xcdc44745898ad6 0x27fc120885900b2 0x165202cc71b0ce2) (w 0xe0459a4337935a 0x104238dc88b14d2 0x2166357873392b2 0x26b634685750d9d)) (q (w 0x25d24ffc6cf113d 0x174c32b4b2d8ac6 0x122c244859e9667 0x2d5621f8514966b) (w 0x2974361405980b2 0x2d662ef865496af 0x92a2d7c21f0b5d 0x864127424b8432))) (q (q (w 0x16ce10f85b2849f 0xa3a145c21b0515 0x86c146428f8436 0x93610c824c851b) (w 0xc82191c21d0645 0x8744cd4321843a 0x2a6e2058a9a9337 0x296254ac0951529)) (q (w 0x84c13e4a598a16 0x17762db85dc84fb 0x119a341c5bb0d05 0x84c13f44678846) (w 0x1a162dd868484ff 0xc5a340c5bb0d01 0x16e430c4317842a 0x136621284d88c33)))))))) (q (q (q (q (q (q (q (w 0x8fa26dc42509b5 0x85c2d542118422 0x8fe2db89fa842f 0xc522d5c1111455) (w 0x108c5874315842a 0x1b8e371800293f7 0xa372c6e50005 0x1c7411140038dbe)) (q (w 0x1c7638f82228dbf 0x88a38fc7210445 0x1c9411147218e46 0x10a63b284288447) (w 0x18fa229c76b08a5 0x1e8c31f47238f4a 0x1c2e3e8870a8c7f 0x114a380c7c30e01))) (q (q (w 0x1ea437a44538f86 0x1c0e3c487028deb 0x1be2386c7890e19 0x1d7c38246f98ebe) (w 0x1c3e3af870e8e0b 0x1ca2392c7c90f19 0x1f2431f47298f92 0x1d7e3e5878e8c7f)) (q (w 0xa38ec7cb0e39 0x1eec38f40038f76 0x1d8e3dd87628e3f 0x10a2390c7a70e41) (w 0x1dfc37144298f4e 0x1d963bf87668dc7 0x1b92397c7530e5d 0x86400846e58ea6)))) (q (q (q (w 0x8a611480108433 0x4210fc21f0021 0x86c008420f841e 0x87610e80108437) (w 0x42113c2270021 0x21c400847539072 0x1dae43e80108ecf 0x423bfc8790021)) (q (w 0x22040084789903a 0x1e3e43a80108f1b 0x8c2008c7e10021 0x3411840098012) (w 0x3e0078230801b 0x85e2da8427042d 0x289a118c7cf00b1 0x16d659584a500be))) (q (q (w 0x24f4262846b0c26 0x904118805909da 0x9241d8899a898b 0x110c3ec85d10d6e) (w 0x141c10d866f1526 0x19c218850509ce 0x183402c8a07166a 0x92626282410b5a)) (q (w 0xaac11585f50cb5 0x54c59e43b18c5e 0xd761ae899a898b 0x22523d1c0e50a31) (w 0x1e9e44b87a58c72 0x2410e42498492 0x122c25247a9801a 0x1f0e1df84108f77))))) (q (q (q (q (w 0x225a3e4ca95094d 0x125c32c47cb8c72 0x1f463138ab88f9f 0x175e2eb85d912e5) (w 0x6b23f0c1050a31 0x1b8c39d481d8eea 0x20e62828ad68e77 0x21c633785070ce5)) (q (w 0x129c250806108f1 0x196c155862e90eb 0x2d5412448798caa 0x1b9a43ec43109be) (w 0x137c5aa48818796 0x2c3e2218a2695af 0x12cc2cf848b13b9 0x2cf659784128967))) (q (q (w 0x92643e84b30491 0x12ce20a89590d5d 0x196432a82d10ba6 0x3c0048a2690fb) (w 0x13543384959801a 0x2cf25aec30916b7 0x195432d861705a2 0x4945134b3d8bbe)) (q (w 0x27e43614b5f823e 0x27564ea853296c3 0x185c0d589c10d7d 0x53c28c81051572) (w 0x19dc28281f51076 0x169c0df82491136 0x15d444f8577103e 0x24f42a38563111e)))) (q (q (q (w 0x27065988431113a 0x1d7428c871b0821 0x222c51086c30fae 0x226c33b85051382) (w 0x15dc2d381bf0492 0x22742a38575113e 0x2d5238dcb310862 0x1c6e218871b0a0a)) (q (w 0x6ac1e38b610e25 0x26cc1fa81c31112 0x10c42858ac49383 0x10c42828b550e36) (w 0x20ec4a18af29663 0x1e1c20e81b31116 0x14642d38105037e 0x141435b836b097e))) (q (q (w 0x15d444f8563111e 0x142c5988577103e 0x1b0a38dc71b0862 0x27561e3815313aa) (w 0x1b0c262865f0a65 0x2d864a084109663 0x4245b1c3111635 0x200c4438b271112)) (q (w 0x81c4d983f707ea 0x271c3614b27837e 0x271e33b8555079a 0x20ea5b2cb551279) (w 0x14740828ac30356 0x1d5449f893d087e 0x141c36983b90826 0xb6c4e3889f16ca)))))) (q (q (q (q (q (w 0x22643c38b271116 0x167c26085a3037e 0x2c9e1ed86d28f0f 0x252433b8889113e) (w 0x14742d481050cc2 0x10fc26a85070fb2 0x24fc521893d16aa 0x20ec1c084150eaa)) (q (w 0x7b444582db1006 0x1e1c40f820103f6 0x167c2d181bf0982 0x226c44e871b0862) (w 0x18c23c3c8990492 0x2d9e30a8b65854e 0x12642d88b698c1a 0x168a5b5c51516aa))) (q (q (w 0x1d943cf4b6d8e36 0x2dc614f8b6f8c32 0x1e5638e87950bb9 0x1e1e3c3871b1525) (w 0x150a5b9c061144d 0x38c5134b7588e2 0x1945bbc5191392 0x13745bcc53f0a82)) (q (w 0x2df638d843116f7 0x14f45548b2b144d 0x1e1c5be888e96ff 0x2df623f89fa8f0f) (w 0x67a4eac55513a9 0x1d1c2624b8187ca 0x2b3c20883110eaa 0x207c4458889110e)))) (q (q (q (w 0x7d420084050e22 0x6fc0d381ed03e2 0x188c19d895883eb 0x2b7c35b86cf0da6) (w 0x4244e047118d26 0x221c2aa814f0cea 0xfdc401881f0d6e 0x27061038201083a)) (q (w 0x1fc03e84d716f9 0x6b429985350d8a 0x1d5c49f89cb13f2 0x15540a784130eaa) (w 0x227c42b881f1442 0x68c0a581aa9443 0x143aa8077127e 0x49c20a822f07aa))) (q (q (w 0xd841b5839b0812 0x147456f86b7020a 0x10fc283850909c2 0x28840fd893d16d6) (w 0x2704445889905b6 0x17e444f81f51076 0x226c0df84c10fc6 0x28cc549859f0e22)) (q (w 0x2a4c1248b6d111e 0x7d621887870e36 0x1b3a1eac14b0a85 0x2dec0fa47878d26) (w 0x2da20fac4310e36 0x135428c471b88e2 0x15540a98b309133 0x53c2aa85329383))))) (q (q (q (q (w 0x19d433b89fe9443 0x2cc61a186d493ff 0x1dda5b4c3430d3d 0x2c342984b6b8f5e) (w 0x1b3c5b486d496db 0x136e54884da96d3 0x2a462a38b290da9 0x1732594c2930755)) (q (w 0x1abc4c985d30466 0x29a444588890622 0x10144d98401110e 0xc444434a699076) (w 0x14625c1c4051112 0x16042184b85822e 0x2e2636a8b878afe 0x74c40f888b07ca))) (q (q (w 0x2e2440f4b8b838e 0x1b525c6c14f163a 0x137c5274b8f8552 0x7942084a4f8d1a) (w 0x2e4e4fc86be9723 0x147428a80e709e1 0x18625cbc43b172b 0x2e6635f86c3053e)) (q (w 0x172a3cec79d0c31 0x2e5a5cdc43b0bc2 0x207429a4b97885a 0x46c125481d829e) (w 0x2e7e21d85ca973b 0x2e8622b84550ca9 0x2e8e32c845b0cad 0x88a5d2c1170a39)))) (q (q (q (w 0x11144c24ba78796 0x2eae17f865a9753 0x18325d6c1170379 0x137c3364baf8b5a) (w 0x2ce25d9c68d1763 0x183259cc1c703be 0x289a237c61d08de 0x14fc2a184eb02e2)) (q (w 0x2ede1ee800c976b 0x2c925dcc48f0185 0x294e52981210232 0x1082592c4e916f1) (w 0x10ec28a4b7985fe 0x26be4d785949777 0x26ec2ca4bbd8d86 0x2eec02c4bbf8822))) (q (q (w 0x1d943cf8b989777 0xa9c21586309783 0x16b45d786150482 0x5a404681bc9787) (w 0x200c40f87e30226 0x6fc5a781df03ce 0x2f164d9888b1076 0x2f1e2e884570b99)) (q (w 0x14525e4c4450a39 0x270c0d54bcb9742 0x2f3e4c28a26979b 0x289a5e5c61b1795) (w 0x3ba5e8c1190222 0x16a43304bd381f2 0x10b422a8b9497ab 0x2f66082889897af))))))) (q (q (q (q (q (q (w 0x2f6e3898a091441 0x40a5eec62716d1 0x2f7e0a3814901ba 0x10c25f0cbd90a65) (w 0x2d922b6c5710ada 0x15c63068615092e 0x1b0c1b586750d69 0x1e0c3ae89f90822)) (q (w 0x2cf425585970f16 0x1c7c395827c967b 0x2d960908bc88e57 0x1ae259ec5df1679) (w 0x4745134be384ca 0xc6018824a97cb 0x172a5c1c4011705 0x200a018c5cd0062))) (q (q (w 0x2f9e35c888b072e 0x2f964e48be50a31 0x177c4bb8507157d 0x1ae41af803097d3) (w 0x18321afc5cd1646 0x17a42184beb8c3a 0xa2a5f7cabf17db 0x18543128bf180c6)) (q (w 0x17945cf46258c1a 0x2fce0928bc8973f 0x25dc5fac50b157d 0xed45f84bf78bbe) (w 0x10b42f48abe97e3 0x2fee30e865497f3 0x1b525fec26512b1 0x185251cc6231472)))) (q (q (q (w 0x28e62a18a3917e2 0x10425f8c3970d71 0x5b42a04bff8782 0x300e1e084129803) (w 0x1b4a602c3e50da9 0x302634a8c0787ae 0x302e216845b157d 0x1a825f0cbe10355)) (q (w 0xfa436a4c0d8686 0x2f8c32b4c0f8c46 0x268a5f1c61b0bd6 0xa8c1804c118ba6) (w 0x10b421781f49827 0x305e2d8860c982b 0x2b142f9822d0d41 0xf9c1f489588be7))) (q (q (w 0x306e1e089e29833 0x207a60ec15d1075 0x307e2a3854f181e 0x2fea610c3bd0dbd) (w 0x29243614bfb9596 0x308e27786729493 0x10c2612c1090355 0x151c1ea4c278922)) (q (w 0x30a603880c087ab 0x195432d861f17f9 0x30ae31486d097fb 0xd7a616c5ad173d) (w 0x2ff443c435f8b5a 0x16c45f5893c97fb 0x2702617c46b13ba 0x177c44a49c1878e))))) (q (q (q (q (w 0x30c644b86391466 0x2254619c43f0b95 0x11ac2184c358c72 0x2a5408e8a2a986f) (w 0x1ec21889891076 0x30e625084a5086a 0x57426a8be51075 0x118c23a8b090a62)) (q (w 0x1e044bf89cb1872 0xa2a5f2c5950f16 0xfd402f8c3b854e 0x16c444586150c1a) (w 0x30f625289dd0636 0xa2461fc5ab144d 0x10c44cc86151006 0x277421a807b0b62))) (q (q (w 0xa2625084a51656 0x8dc11e83cb14b5 0x2c7c1ab8411061a 0x4145e88803159e) (w 0x13545aa8519112a 0xa2423184750a62 0x222c5f0815b02ae 0x10041fa88871076)) (q (w 0x25fc3a289cb07fa 0x1e2c3c088890eba 0x2234449859517ca 0x10c258fc89b10ae) (w 0x147421a8441187e 0x30f4401847517a2 0x30c46178b1f169e 0x30fe02983ac97cb)))) (q (q (q (w 0x2f043b6865f08ce 0x2b9c299847b0e72 0x47454a4bc182ba 0x224c0828bc11076) (w 0x2a5460e4bc1911a 0x146426a84e10a66 0x1e042cb84491782 0x24fc3a48a0913f2)) (q (w 0x13cc2528c390e26 0x2f0625084350862 0x1cd260ec6970d6d 0x8dc173c2e70e3a) (w 0x1ba436283570796 0x2894389871513f2 0xdcc08482890142 0x20ec04f888b1006))) (q (q (w 0xfd42d58325110e 0x289c4ac83fd0802 0x17c30b82a71112 0x185430685eb1782) (w 0x16c449e84310c6a 0x30f421a807b112a 0x12842528b2b13ba 0x2f9444d88571126)) (q (w 0xa266188c2f0bf2 0x6ec5e88b5f024d 0x147425384e1004e 0x2d545cb843f0862) (w 0x1b8c5d38a488e3b 0x6c11b830d0cbe 0xd5c1aa853102b6 0x27944e58be11332)))))) (q (q (q (q (q (w 0x182432c4735927e 0x10541dc82d1076e 0x39439a87550822 0x49c4018acf019a) (w 0x27245bb810517a2 0x215c44688930a32 0xff4443847508c6 0xfd444584011076)) (q (w 0x11044bd851c8e6b 0x2b9c39a888890af 0x41408e883b14a6 0x215c51384e10a32) (w 0x225449e8bf90862 0xa2423184750e3a 0x14b444d8c31185e 0x2ff449e4289913e))) (q (q (w 0x1a5c283842f16aa 0xa2435986b9157e 0x1cd63498ac48513 0x1834310861b0862) (w 0x12844ee84350b62 0x224e2bf87109113 0xa2a39ac42d0e69 0x10c4151869315c6)) (q (w 0x186c32c85e90c1e 0x1c742d8893d1346 0x1c76617888908ea 0x225c2d98c311869) (w 0x14b4144871d1113 0x1c7604584a88513 0x1c424bdc5070861 0x2d5421f8b950a0a)))) (q (q (q (w 0x10c424c8b10959f 0x289a588cbd7172a 0x90a5afc08f0116 0x118c23a853114a6) (w 0x25dc51e8b5f0952 0x2e5428e850709c2 0x22445aa843f09aa 0x25325bbc4ab0a5a)) (q (w 0x12a43088027152a 0x1354270853108c6 0x1832308c5150a3a 0x272c308c6110932) (w 0x2e9e25585970f02 0x130c3f1864d1686 0x1e0c30b8b929783 0x2e4e2558597174e))) (q (q (w 0x2e4c5a781e717cd 0x10c45e086b30cea 0x24f426184b50fc6 0xa245eb8b770b62) (w 0xfaa5d3c52d1122 0x15fc571833b082e 0x183c36886b7133a 0x2c4430d86930e22)) (q (w 0x2e9c2d8893d113e 0x2244144888916ee 0x1db423342898a5a 0x188c36847118e72) (w 0x7444b485968edb 0x2d7c0dd87e31076 0x128425484ab00f6 0x22244cec10508e2))))) (q (q (q (q (w 0x2d5421f84eb0a3a 0x142c283897495c7 0x223c57188909623 0xed42a24ae38512) (w 0x17c513828b09d6 0x2dea5bbc857094a 0x302c2c384310a16 0x1aca5d3c4931476)) (q (w 0x28e44fb86c708b6 0x18541538b77174e 0x223c44484710c1a 0x27dc3c384309113) (w 0x2b8c2d888888f0f 0x2dcc25342898512 0x222621f89dd10ae 0x1472571c56d0a85))) (q (q (w 0x2d5421f888901ce 0x10c43108b689113 0x18144ff8b6c974f 0x16a45af84a908c6) (w 0x1f6451e850509c2 0x10fc5cb84d5172a 0x223c44d889d16aa 0x14724ffc2891112)) (q (w 0x27fc49e4bc194a6 0x1afc23f8b9893ff 0x19845b687af0fa6 0x1c8c3cd875f042e) (w 0x29f444f86770c7e 0x2e5426a85050a0e 0x17e42de843f16aa 0x18fe320889b111e)))) (q (q (q (w 0x1c8e21684351729 0x18543afc05f0949 0x294c58f479b88ea 0x289c270851916a2) (w 0x186c218889f0f36 0x227442b8ab90c3a 0x19dc5c94a538b62 0x227c30d8610963f)) (q (w 0x165c3c089cb163e 0x12d43f184311686 0x1c8c52984ab0986 0x223c44e863f0b62) (w 0xa2444889ff1136 0x1474275899c8c23 0x24f431fc43f16aa 0x22424cec6111122))) (q (q (w 0x11c45bb463f8c7e 0x130c5a2859693ff 0x1f544dc89ff0956 0x186c44f86770d7e) (w 0x183430a86170c3e 0x2274448863f0b62 0x1844238889b0512 0x2d7c51e4611933a)) (q (w 0x10fc5aa8b9509c2 0x14745e888028c7f 0x192420a499d8a56 0x11ac5f549ff8d5e) (w 0x1e6c42b8a2694a7 0x2c7e0758b7e8f37 0x2d4623889750a86 0x29a45a18b8d17c1))))))))) (q (q (q (q (q (q (q (q (w 0x174c3548677113e 0x1d144e589571866 0x1e2c3c0878512fe 0x226c44e88910b26) (w 0x1f8c32684ab111e 0xa2421f87d90986 0x16cc619888908b6 0x145ce45938c22)) (q (w 0x14ac4ce851d1006 0x10c426e8b5494d3 0x222422d87d9096a 0x17441318a690b26) (w 0x2274448843f1866 0xa2630885b30512 0x1b0a2c9c0fb01dd 0x1f042ca4b6d8cee))) (q (q (w 0x12842398bc08f83 0x184414487a696ef 0x184621685848513 0xb7e16f82e30dcd) (w 0x15cc171c3e50da5 0xc9c18a4b7f903e 0x2e3623184a4864f 0x10c25c9c43500b1)) (q (w 0x10dc513805909ce 0x1cf444544e78886 0x2e661fb84050e7b 0x2eba5cec4711549) (w 0x2ecc120843108d6 0x24f45e0c5ad185a 0x12f456b843097a3 0x2d0c44487e3096e)))) (q (q (q (w 0xfd4200873c97af 0x71c5bf84088e7b 0x11c45e14b7f834e 0x13b422d879a97cb) (w 0x16b45dd895f0fb2 0x1a94519879b887e 0x13542f280589777 0x223c273853112be)) (q (w 0x2f94231846b08ea 0x1e044e58a331786 0x2f5c2cb44e7913a 0x139e27388890956) (w 0x289c5e1c4750949 0x47c28c4bd796be 0x1a243364be589da 0x2e4c28a4be789be))) (q (q (w 0x2244273893c9727 0x22741448bd10512 0x11ac4a744e79466 0x139c5dd893c929f) (w 0x12d453544e78512 0x184c25a85b494d7 0x13b426f82410862 0x12ec55942419726)) (q (w 0x2ace27685188b6b 0x1e2a1afc5df06bd 0x99432d495392a6 0x222426f8a6a9777) (w 0x10d443a4bd196aa 0x904235823097d7 0x129c5b984a08463 0x8c425d843510ae))))) (q (q (q (q (w 0x22543e58b9309da 0x12341d8423197a2 0xcd619a83208483 0x2ae21d8c3c10d85) (w 0x178c3b942418482 0x14d43ba81b096e7 0x8c41444b9382ba 0x186c5d1423189ce)) (q (w 0x139e2458abc8513 0x25825fec5df1865 0x29a24b0c6a90956 0x10fc61985d10bc6) (w 0x16c4312871a94d3 0x110425480271792 0x11c42a18bb502e6 0x207c2a386259466))) (q (q (w 0x227c2a6888f0abe 0x292a5dac8910462 0x2d444ba84b50976 0x8c42a6888f0a8e) (w 0x19dc4b04c0b9122 0x2ff42e9889d1112 0x227c44887a51866 0x29a444e4961912e)) (q (w 0x25843d28a6997fa 0x302c2d988971122 0x258644f889b176a 0x2584592c5471649) (w 0x8c444f854d111e 0x13bc60049619122 0x11d431f84a8976b 0x1b5a605c889087e)))) (q (q (q (w 0x141c30281ab163a 0x27245ca87d9020a 0x2b3c25487230a3a 0x151c21f878b12fe) (w 0x1b5e4b0888f0462 0x126c51e84f10a3d 0x302c51386d716be 0x2d94513451f9112)) (q (w 0x20ec54a84a908ea 0x2d5228fc43f0a3e 0x1b5e21f851d01ce 0x12ac444451f8a3e) (w 0x28cc448851f0b32 0x97e12f85ce8a3f 0x1b5460c85e30cae 0x141c5aa4a958c36))) (q (q (w 0x193421886d9159f 0x98c60c8889096a 0x16cc2e885cb1736 0x25842a3851f152a) (w 0x8c4447854f103e 0x2d5228fc43f1122 0x2d7c52246d989aa 0x11d41454a4597ae)) (q (w 0x2a4458ec60d0c1e 0x1f2c548c61b183e 0x147c44a85b1127a 0x8c44b08891111e) (w 0x227423a899c8a3f 0x2a5431f88930952 0x224421f8889172a 0x16c4548893c8c7f)))))) (q (q (q (q (q (w 0x223c2a7881f0c7e 0x18fe11885471122 0x92c1b1c3630d6d 0x141c3ec8263005a) (w 0x172c5348b950a3a 0x10fc5aa8b970ba2 0x18fc44b85b30f4a 0x147e44889610a3e)) (q (w 0x1ae231fc42f17b9 0x179e2f383998732 0x17451380271791 0x11c427585430952) (w 0x10fc118854712ea 0x289c02e84a89127 0x10c4016846913c2 0x116c5bd86d70a3a))) (q (q (w 0x16cc61985d11112 0x8c42a3843f1126 0x28e2449c9610a3e 0x258428f854708e2) (w 0x147e11888930b62 0x1f2a4cec4930861 0x147e44988950a3e 0x16b45488bc10f35)) (q (w 0x147c448888f0462 0x12ec4d1479b92c2 0x19a460c80590bda 0x2a4430d8a7d0daa) (w 0x1662a7881f0a8e 0x223c02c879b1279 0x224411889610a3e 0x1645e88a3280b3)))) (q (q (q (w 0x16444b87a50a3e 0x147c592823080b3 0x2c7c29f405980b2 0x129a234c46913c2) (w 0x10fc5bb44398872 0x164118854d111e 0x1394600451f9122 0x147c44f44e58862)) (q (w 0x223c2a38b510f4e 0x2244118889f0a9a 0x147c26186248a3f 0x1642a38b430fc6) (w 0x157c40f854d111e 0x18964488231113e 0x12942538473161d 0x285c24c8bce8f37))) (q (q (w 0x12f421884e30a7e 0x2d3c40187e3096e 0x207c3128bb500b2 0x227c2a6888f0abe) (w 0x147c11885471122 0x147e44880591686 0x69407180ad0281 0x1b40c14625833e)) (q (w 0x3fc1f2819f034a 0x7340e988031116 0x2e923d3c1bf034e 0x200c3d3883b087e) (w 0x10c42a38b4f0e7a 0x207c44484b7097a 0x147c118888f0a9e 0x6f23d3c89100b2))))) (q (q (q (q (w 0x16ac40147cb82ca 0x12f421887a7169e 0x224402c8889096e 0x1e9e4488059168a) (w 0x31c06182671831 0x2aa403681a11113 0x123c44486d49127 0x289c2d58431091a)) (q (w 0x129c44984350882 0x1e9c49e4889894a 0x200c0df88888f4f 0x207c3d384c3169e) (w 0x151c28f888f0a9e 0x1e9e44880590462 0x222c07c83e50c49 0x151c3d3831b16be))) (q (q (w 0x223c2a7881f037e 0x147c5a788030462 0x2d0c3f1889100b2 0x1e6a312c89100b2) (w 0x1396253843709ca 0x8c42a38b511465 0xac4316479b8c4a 0x2e2c5bf81a51622)) (q (w 0x2e640df89b307ca 0x2d3c401843101fe 0x43c2398a268563 0x5a40de8bc50a86) (w 0xac4445840903a6 0x6fc3cd84b7097a 0x2d3c401873d1732 0x8c42a3851f0c4a)))) (q (q (q (w 0x2e02158c89100b2 0x2d7c445816d01f2 0x151c158831b8636 0x200c28f81bf0462) (w 0x22443128059169e 0x224402c8b39103e 0x225c27287a48563 0x6fc18d44b796a2)) (q (w 0x2ce440f8b4f1006 0xac42618469096e 0x147c3128b39103e 0x2244118854700b2) (w 0x16602c8891168a 0x3054118c1810b4d 0xc6e02c81ff0563 0x1452234c67713d1))) (q (q (w 0x50225bc43509da 0x6042cf44e58222 0x189602c8c150a3f 0x162316c3dd0335) (w 0x197439142b18562 0x10d442b8a148e7b 0x7d415881ed0f37 0x30540c086250af6)) (q (w 0x1e6a158c31b00b2 0xc6e21a84b70f92 0x162c24589dd1279 0x30540c0859f0562) (w 0x197460b462580b2 0x16460a818113ba 0x189432a8ab91862 0x122c56c842b13ba))))))) (q (q (q (q (q (q (w 0x6042cf82b10b16 0xeaa312c059182a 0x14e428a479b939e 0x30540c084350942) (w 0x7d602c856503ea 0x189460a81810b3e 0x162c2cf453980b2 0x10ac1588c150302)) (q (w 0x16429c889b0492 0x30540c0859f03ea 0x10d428a41f580b2 0x277a29cc4e90563) (w 0x30540c0859f0e46 0xc6a2b2c1f500b2 0x159412484b7148a 0x2fac02c8c150302))) (q (q (w 0x6042b282490856 0x167a124c059182a 0x6040fa82490ace 0x10c202cc059182a) (w 0x42457841f58a16 0xc6e36386b28493 0x1ae22b2c68f0da5 0x157c5de4625872a)) (q (w 0x1e9624780768e47 0x1f623d3c1530a65 0x39c10c47c98b5a 0x110428e47e3805a) (w 0x229c23888ae9113 0x223e2a68c1a9117 0xcb2448c2870c25 0x95c14e848509fe)))) (q (q (q (w 0x217214ec18b0312 0x157c19b432d82ca 0xf342af89e2866f 0x224e1c088b489ff) (w 0x300a44ac1171009 0x225244bc54d137a 0x185244ac8b50a56 0xf1c362489f8b5a)) (q (w 0xcb60b3832c92c3 0x229a513cb2f1805 0xe045df4a3988e2 0x5643724a458a56) (w 0xf242084a6982aa 0xcbc3614a9186fa 0x300a197c3c90822 0x1b8a533c3c114ce))) (q (q (w 0x10c254ac15702b6 0x167c2bdc57b0aee 0xeec1bd841095b3 0x2bc62bf8a9886f7) (w 0x88a507c4c9141d 0x2542587c2d305aa 0x3442e495188d6 0x19dc3304b1f801e)) (q (w 0x2c7e0048b1e964b 0x221a592c5a91649 0x2ce64588637080e 0x12a25a1c637110d) (w 0x17fc3604b45812e 0x150c075853e969f 0x2d9604e84a696a3 0x14c25bbc48908f1))))) (q (q (q (q (w 0xf7458f49cd939a 0x37c0d24b7b87c2 0x117c02140df8342 0x1b52021c0cb04de) (w 0x9325bfc2a90556 0x22c42e4b8184c6 0x16b45b34b8b811e 0x26446114b67975e)) (q (w 0xaa432c4b9990ba 0x67c15680769737 0x2aa442e4ba5833a 0xe4c58f4bb581c6) (w 0x53c0d64bbf871a 0x2f160ee881a9783 0x129a5e4c09f0949 0x15025e7c441011e))) (q (q (w 0x2fd43594bd193ee 0x17ce2f98abe97af 0x265255fc4bb0941 0x9341674bdd820a) (w 0x2fae1f5822b0552 0x2fd628a87e30a39 0x17442e9823312d5 0xba4517496b8b96)) (q (w 0x16d44cb4c018456 0x27b420a49978942 0x302e072821c93db 0x15142a18505184d) (w 0x305e19c8320982b 0x129a60cc6730cda 0x13a43394b7796ee 0x19b419c86729837)))) (q (q (q (w 0xc84339433989d2 0x27b219cc4e90672 0x98c12549ed86e6 0x6f260fc5cb0ba2) (w 0x7944054c2382ce 0xefc0ed8412984f 0x241426187ee985b 0x28fa617c2d905ae)) (q (w 0x29ec1d440998132 0x185461d860c94f7 0x30d608e88009863 0x305261cc43f0ba1) (w 0x30ee25484a508aa 0x307a61ec43b0861 0x11c430a4c41887e 0x1b4424b85849887))) (q (q (w 0x29043324c458da6 0x290630b86128ccb 0xb644f64c4788c6 0x10d424884d29893) (w 0xd4a625c4a9094a 0x10fc28e4c4d8622 0x314622b851c989f 0x300a629c49f1861)) (q (w 0x9cc5204c5585ae 0x315e2558b8c9483 0x2f4262cc23b1201 0x129a62dc43109c6) (w 0x21e625d887908ae 0x169c62ec5770301 0x544079818898bf 0x5462f4865481e7)))))) (q (q (q (q (q (w 0x3186307848d0c29 0x1fa262ccc591151 0x318e469884103a2 0x1652632c4e90cd9) (w 0x4245124c678abe 0x31ae30f860e98d3 0x318a5f3cbe70861 0x31b60df80cb131a)) (q (w 0x31be00680090ed5 0x3c006800910c1 0x14ec28284f098e3 0x2400687528a77) (w 0x3c4324c73801e 0x1ab263ac009001a 0x16b42e847c18f82 0x2a3e547869e98ef))) (q (q (w 0x300263cc0390281 0x188c3074c7b8c52 0x1a7263fc28118fb 0x153c41a469d951e) (w 0x14ac3fe4a8f8a9a 0x14ac4054c819066 0x2b2c32d4c8391fa 0x22fc2a78822990b)) (q (w 0x322630d8656990f 0x23fa645c4e10861 0x2a3e54788270abe 0x32362d18acd0b15) (w 0x1e2647c6870da1 0x324606080c9092a 0x162a5adc67516b5 0x28da649c42b085a)))) (q (q (q (w 0x27240934a37951e 0x13342184a8f8a32 0xba463944c7898e 0x27dc2c24c9585d6) (w 0x142c5c3849113be 0x32661408c6a992f 0x1d4a64dc2650cad 0x31ca64ec08b011e)) (q (w 0x50264fc2f705fa 0x328e1018ca1807a 0x2cc630d8b3114f9 0x325e3688c970da9) (w 0x2e6a652c5df0cad 0x1940bd4b9b8c52 0x1a541eb86d0994f 0x212c31c884c9953))) (q (q (w 0x186c34a89771957 0x1a543594cad9952 0x32c6565859e995f 0x196a659c3f51081) (w 0x1ae4349826514d6 0x31cc65ac5eb15be 0x1a4c56f4cad995a 0x32e64ef86d2996f)) (q (w 0x121407a844909b5 0x6242cb85950622 0xea43d380f30316 0x1d1c4e5870b1372) (w 0x10443aa87570eb6 0x211440d83bf02a6 0x1b4c2a389f7170e 0x20f465c884703ca))))) (q (q (q (q (w 0xe441c188410ffe 0x210c1b5833b071e 0x3ce2f486951092 0x1ada65cc61b0da1) (w 0x31cc34a8caf01e6 0x3ce656883f196a 0x20ea656c4cf0861 0x213c2018caf8c6e)) (q (w 0x32ee2a68844996b 0x10c265ec0ed0f45 0x2d9a65fc61d0bc2 0x1a3c65f85f70856) (w 0xc6433788710d16 0xa145d78c1f18e6 0x98c0028067050e 0x10fc4af85ad0ba2))) (q (q (w 0x10fc2d685d117ea 0xc6631b884e850b 0x20ec12384750ea5 0x174430d884f0c6e) (w 0xa143078615087e 0xffc190483b8b5a 0x19bc657822f048a 0x98c2fb842d0d46)) (q (w 0x213c21f895f0ba2 0x20ec6308631045e 0x9162d682850c1e 0x257c12285e517cd) (w 0x16b41428c61087e 0x31cc3488bb0848b 0x98c1228c6b197e 0x183c21f895f0ba2)))) (q (q (q (w 0x21c2122c5ad050a 0x31ac65f8c73063a 0x10fc4af85d104c6 0x9142d682850c1e) (w 0x10b434487c88d23 0x2d342f284308f93 0x19b463986230f92 0x174413180ed063a)) (q (w 0x3184307843f12be 0x1a4412285ad050a 0x31cc31186a281db 0x8bc3478630848b) (w 0x21c421885e5048a 0x318434880ed0cde 0x174413182850c1e 0x3b62d6843f12be))) (q (q (w 0x1472122c0650305 0x11c4252428586d2 0x130404984a4863b 0xfbc11783f08c47) (w 0xfc622d85f687df 0x102348c9b50d81 0xf7463947c988ba 0xbd4639483b87c2)) (q (w 0xd9460b495f85f6 0x137c28c866d01ca 0x10ac43c466d90e2 0x10ac23c893a90f3) (w 0x2d9e0e08c24969b 0x1023b7c72f0edd 0x79c4234baf88b2 0x2c7a4c6c98d0fbe)))))))) (q (q (q (q (q (q (q (w 0x1b525d8c2fb05ea 0x2d0c4584be78c42 0x305e0d088209687 0x177c612c63d1159) (w 0x15b40cf4caf910e 0x52c0a688a71042 0x22c2660c1ad1312 0x1ae46578cc38c6e)) (q (w 0x32be1fc88870836 0x52c0a68547182d 0x2a40d6859700d2 0x1a637b86ed1372) (w 0x2a617982f9163d 0x1bde1fc8bb11685 0x1025a1c41f0b4d 0x50c05f8bb18042))) (q (q (w 0x162c28680bf8292 0xc1260bc4911926 0x2f82662cacb098e 0x1d340e086ed0ef2) (w 0x305c0a683a9100a 0x208418483c7114e 0x15dc1a388b70ac6 0x3314285850d0aea)) (q (w 0x106420d83f91686 0x8bc11683f51142 0x107c1fd883d0dee 0xbfc66145638a8e) (w 0x3304570cae11687 0x7342cd878b12fe 0x2fc4024c17910e 0x151c216850d182e)))) (q (q (q (w 0x3f40a440bf8956 0x2f7425e8afa982f 0x7342cd878b12fe 0x163422e8c17100a) (w 0x106420d80bf0862 0x22d41fa88a107f2 0xfec41e86f7045a 0x158c4548547083e)) (q (w 0x2fe24884ab195e 0x53445385731041 0x305c410459b82ba 0x2f340e681c7100a) (w 0x2bee255845d17ba 0x2bec64b86511985 0x106420d80bf0b36 0xfd445083f9110e))) (q (q (w 0x107c1fd883d0dee 0x2fe2b188a90a8e 0x6b429a807b1719 0x1e2c3c0897f1396) (w 0x146427384a48b37 0x6ac0d6810500f6 0x2e3603d84a495f7 0x8a4022863b0e21)) (q (w 0x11ec28c89c90222 0x2824299853509aa 0x14844028afb0e26 0x16542cb852b0a4e) (w 0x221c45588a50b36 0x20f437b88b507f2 0x158c454854707f6 0xd1a2cdc0bf195e))))) (q (q (q (q (w 0x1b0c07883090cea 0x1d244fc81890752 0x2bea1a3c3c70e16 0x208445b83470e26) (w 0x166c453856d13ee 0xfd445084190836 0x151c1fd883d0dee 0x39c5c5459b817e)) (q (w 0x129c28a851d142a 0xfec1fc843510ae 0x2b6a2cdc59b017e 0x18ec45688af086e) (w 0x20842b68afb8c7a 0x166c0ae814d114e 0xfd445083f9110e 0x2fe05f83fb107a))) (q (q (w 0x2fc0e88b430fc9 0xfe444385631152 0x2f2205fc3fb107a 0x158e1fd83f91656) (w 0x37c0808ab70489 0x2aa42b187a5034a 0x2d0c11783fb07ea 0x106437b83f9110e)) (q (w 0x158a122c41f017e 0x10c4247807300de 0x9140cf81a10202 0x107c05f86f70832) (w 0x9e45f0888a80df 0x6b43a389cb171a 0xd1c0c487130e12 0x1b4c45b855f078e)))) (q (q (q (w 0x106420d80f1068a 0x53437b83f9110e 0x20f40e383f51142 0x2fc2d288a907f6) (w 0x50c40240f1883e 0x6ac2ca81050a56 0x157c1a387130f06 0x22ba122c1c7029a)) (q (w 0x1a3c34c8ba70c76 0x3c412288b70da6 0x106420d806f1042 0xfd445083f9110e) (w 0xfec41e86f7116a 0x107c05f85a51152 0x2cc4457406f995e 0x22dc31b863b1162))) (q (q (w 0x221c20c841b048a 0x22d41fa88a107f2 0x22a41fd883d0dee 0x32bc20f80bf0b4a) (w 0x1dc0578a0a848b 0x20840cf81a500ae 0x1bdc1178419048a 0x1bc215841f017e)) (q (w 0x9e657d88a6848b 0x24fc3c085950a9a 0x221c505807b035a 0x1b4c45b806f07f2) (w 0x22d42958419068a 0x3f440281cd195e 0x91437b80f11042 0x107c05f85a51152)))))) (q (q (q (q (q (w 0x9e2078c3fb107a 0x221c03780f102ba 0x20f41fa88a107f2 0x1a64218406f87f6) (w 0x7442d188a881e3 0x9e61fd8245907a 0x1982247c0bf083e 0x16b445986770db2)) (q (w 0x18f445680310b52 0x22dc3d8863b115e 0x194445486d500d2 0xc1424784bf0ca6) (w 0x221c20c82d10fca 0x22d41fa88a107f2 0x1bdc117822d195e 0x2fc20f83fb107a))) (q (q (w 0x221c5a1806f0956 0x221c41e8ae107f2 0x66a034c3f907f6 0x305c0a0833b0372) (w 0x44c42e406f81fa 0x117c0a440bf821e 0x3ac29d41b98bea 0x1a61fb8068860b)) (q (w 0x2e0a247c09316bd 0xe145df453b880e 0x158e4c68c62870b 0x2fa2cdc0911939) (w 0x1a342c440bf822a 0x162600787a8822b 0x136a0a8c4bb02a1 0x108c38844db884a)))) (q (q (q (w 0x1b660d38c6c8cc3 0x1ba27fc1df09fd 0x16dc2eb406f83d2 0x175e2bf8a4e83d3) (w 0x21a37bc1e51489 0x20d2043c0030de6 0x19ba379c90b038e 0x5ea351c8710d46)) (q (w 0x1682384c005000e 0x11c43114711898e 0x1e961e68a488c47 0x20923d4c4711875) (w 0x2f1c2fb487183b2 0x25c3a945f78b9a 0xf1c5b6488b8136 0x293e08d87fe948b))) (q (q (w 0x2ade3078c610c61 0x24006800f0f19 0x2bee283851895c3 0x49a0bec0e302f9) (w 0x181c32b4b3181c6 0x18a434e8c2a8c0f 0x275c33b8c6e9687 0x24006800f0f1a)) (q (w 0x34007821e96bf 0x3c10c4b838012 0x1a8628386a08433 0x22d23a8c7210ea1) (w 0x13a44e44b8d8cee 0x2efe0b98542974f 0x2d4a5e3c4750c29 0x2d2435b4b5388ee))))) (q (q (q (q (w 0x2f2602e87529693 0x1ada34ec69d0da1 0x9c5e44bdd8d26 0x2adc155860e9793) (w 0x14cc5ad86c297c3 0x318e31a884a96b7 0x31b642880ed1099 0x198a64ec31106a9)) (q (w 0x48461a46918d22 0x2bbe57786d2986b 0x52c26a86650759 0x1e3a332c5430a7e) (w 0x32be007800d0012 0x330600780090435 0x330e35a86c90cad 0x1962662c5eb0d71))) (q (q (w 0x1a4c2188627192e 0x189c5ee8430998f 0x1ae42f48cc70da2 0x1b4432786b4998f) (w 0x18f431d89188d6b 0x332e0a688269993 0xc235ac6b5198d 0x18ec4ac40318bbe)) (q (w 0x86c53b8caf05ea 0x2e0c007800d0012 0x33141fc86b50d2a 0x256235accc705ea) (w 0x32bc31d895987f2 0x245c1821b14ee 0xf7c1f1800f001a 0x5746654cc58d6a)))) (q (q (q (w 0xbec2f58cc2998f 0x168a35ac6b5198a 0x18a44ac4cc393be 0x18ec35a8395071e) (w 0xe3c30d8629195e 0x1d9a662c6b5072a 0xe3c0048ccb8c7a 0xe5400686b5072a)) (q (w 0xe3c00786b5071e 0xad401886b5072a 0xe3c1ca8b83070e 0xe541c789590d6a) (w 0x14144e443878d6a 0x1ac461549598862 0xf8c17a86b50cae 0x21b21c3ccc5070e))) (q (q (w 0x1ac6006800f0012 0x1ad60a9815d1035 0x203a662c14f1045 0x1fba666c23b0212) (w 0x1d9a667c1c9039a 0x3346006800f0012 0x196a637c00f18dd 0x115c49b4cd38986)) (q (w 0x335e22a893699ab 0x31f266cc14d16cd 0x72c2084c7d8506 0x46410d4cdb86e6) (w 0xe0c0934cdd8222 0x337e00580050722 0x1ba41d582bd06ad 0x338638987150e92))))))) (q (q (q (q (q (q (w 0x67c0cd80730b05 0xb5c0408a248b07 0x1a6c53589a299c7 0x339633a86b68d37) (w 0xb6e54e82db11b5 0xc0a207cb2f081d 0x7c42d3430384ca 0x1e6e3cd8534953b)) (q (w 0x1d923cfc79f0c31 0xf244404b2f8aae 0x156c2ab87689103 0x2cbe2ad8b2e8aaf) (w 0x2d2a00ec01d0421 0x1b40cd4ce788c6 0x2dd60b98b7499d3 0x2d4251fc08f147d))) (q (q (w 0x11cc3f14ceb88e2 0x2cae2388b2a99db 0x33be04584730949 0x2cfa678c1590db5) (w 0x1c7c3ce4b3f88e2 0x1e7623586128e3f 0x13042d34cf38c3a 0x168c2bb84c699eb)) (q (w 0x12fc54e4cf78b4e 0x27e45048b5a99f3 0x33ee25f8af896b7 0x33f6345838f0d6d) (w 0x1d8267fc10d0db5 0x140c06780190892 0x165c3618485008e 0x6240d681ab0b2a)))) (q (q (q (w 0x1bb44dc87cd0316 0xea43a687470e1a 0x11e1e3814d0abe 0x12160ae854d1799) (w 0x196a386c5e31911 0x27da644c45f08ba 0x153c3d34d019746 0x341630086629a07)) (q (w 0x3212342c4f90d09 0x19d453e4d078bd2 0x342e34386d29a13 0x34363aa87471511) (w 0x343e3c586ef1511 0x334a688c46b0949 0x8d41a94d1385fe 0x554678423586ee))) (q (q (w 0x33fe0858cfe99e3 0x345636f8725042d 0x199a68bc69314d5 0x1ee410b86630d0a) (w 0x1a1636f86e70e4a 0x15fc5c385e10d35 0x198a34dc6d50da2 0x1e4411182170cf6)) (q (w 0x14f629e86148cf7 0x21604280830dc5 0x1962392c68d0da5 0x13442d24d198c36) (w 0x12fc32d45a583e6 0x15340ae8b5a9a37 0x29cc0318c3a9a3b 0x27bc68e4d1f8c2a))))) (q (q (q (q (w 0xaac30949ef82ba 0x18ac5f64d1d8546 0x32b2315c6590cb6 0x36419344c98992) (w 0x31a193c3ab074e 0xcec3684bed80e2 0x133c5464cad867e 0x1abc27e86829a43)) (q (w 0x133c32d44fd8d56 0x34845c446838bc2 0x348610285a29713 0x20d2691c0710349) (w 0x2462692c8310cee 0x2082693c9871462 0x1cec18b4d2986ea 0x24d42a688fc8e77))) (q (q (w 0x34b616b8a749a57 0x58a697c5e319a5 0x6b2001c0030e0e 0x36439d41639282) (w 0xb8420a40d9842a 0x318a39dc3710e0f 0x3b650c884f01da 0xf3a631c26f0289)) (q (w 0x153436143cf8ea2 0x34c604089aa8ea3 0x34ce15782a91949 0x23e2698c2d71a61) (w 0x117c0204d358c66 0x2b960a78ae49a6f 0x130c2f582fd0cb5 0x299444988049a73)))) (q (q (q (w 0x299454f88089127 0x2a7e0068cc094cb 0x1a54660c3910d6d 0x1886310879c9a77) (w 0x1ac23cec47d13f5 0x236269ec3d907ae 0x18dc31d88db0c36 0x213c30d884c9a7f)) (q (w 0x2b926a0c6370c76 0xdd43f24ae58a9e 0x15343f64d438ff2 0x32ec42a4d458ff6) (w 0x20bc0a788f89977 0xeac15b84129a8f 0x1c4c49f87490eaa 0x212a6a5c1ad1a93))) (q (q (w 0xafc1d54c6d98da 0xafc5334d4d8e8e 0x5746a489890576 0x304446d4a678782) (w 0x353e2ef86b89823 0x97636d825d0dbd 0x1afc361848316e1 0x2fb617b8bec96e3)) (q (w 0x1d0638a82b90e81 0x3026a8c0710341 0x16b45194d538076 0x5744504d55927a) (w 0x35661f48d509aaf 0x67a6adc0fd027d 0x352a6aec0fd07ce 0x35343aa4d4b83a6)))))) (q (q (q (q (q (w 0xaec0e984131a96 0x186c6544d4b9a96 0x34be17e8d2e9a9b 0x357e0b7816b10d9) (w 0x1f726b0c03b027d 0x1ada6b1c1df03ce 0x5026b2c3910d16 0x34a44194d678a1a)) (q (w 0x2c7c1ba8ae09a53 0x35ae07f81489ad3 0x34004800f0f11 0x24007877e9adb) (w 0x23ac4b94d6f801a 0x23da4b9c8771222 0x6726b8c9290a9a 0x1b8a156c3ed055a))) (q (q (w 0x20920afc15f02c2 0x71c412416187a6 0x35ce2a7882487a7 0x208a6bac2a3153d) (w 0x270c5e04d77838e 0x7443ee49c38a9e 0x1bcc42a4d79838e 0x35e45e287de8de7)) (q (w 0x35e60e18828978b 0x20226bdc1d10909 0x1ffa6bec1d3039a 0x21a26bfc1d303ca) (w 0x3606007800d0012 0x360e0e681c70ff9 0x360c3ff81d91035 0x361630d8b729b07)))) (q (q (q (w 0x361e17982ff1add 0x36260e881e30ffd 0x36243ef81cd0fb5 0x7f417984209b13) (w 0x36361ee8c6e9b17 0x36026c7c4711861 0x28126c8c3e107ba 0x186c58e45898b12)) (q (w 0x362e1f08d8a940b 0x364e466815d11fd 0x2043f6815d0fcd 0x2eda6cac1af0356) (w 0x11d438e4bb787c2 0x2e5c67689dc8e3b 0x30cc3ec83f116aa 0x150a3ecc5f7087e))) (q (q (w 0x141c5ca4b97891a 0x862676c43f16aa 0x1db210cc00d0012 0x574464476d87c6) (w 0x321e64388bc9b2f 0x67a6ccc4610861 0x2edc21041fd83fa 0x53c45e4d9b83f2)) (q (w 0x2c144a488269b3b 0x367e23889dc904f 0x222a6d0c21b0c29 0xad416d409d813a) (w 0x6de0db8bc885b7 0x361a445c1171869 0x8bc5a14bc985f2 0x2dbe2dc8b6e9687))))) (q (q (q (q (w 0x341a38fc5b90e3d 0x7dc67b4c35885a 0x34c60e78d309a0f 0x11a6c3c1cf19c5) (w 0x8541874047838e 0x6de07181b6842b 0x2b92187c3c1081d 0x77c19b440f838e)) (q (w 0x270e0e389c2866f 0x2b963f6854f0fb9 0xe9a6d1c2a7153d 0x7243ee4da58532) (w 0x2c1e58387fe9b4f 0x36a642a81c11069 0x36ae42781c1105d 0x10826d6c3dd0d61))) (q (q (w 0x7046d34daf87ba 0x54c47a4da7960e 0x18e448e4db19056 0x18e44904db3924a) (w 0x32240204db59252 0x1fbc6bc88469913 0x1f240a44d79978a 0x18e446147c98b4e)) (q (w 0x18e44164db7918a 0x18e447b4db99056 0x36ac4094dbb91ea 0x36f60e088289b57) (w 0x36fe30982c70949 0x272c1d48b5d0f4d 0x98c3ec4dc18e8e 0x98e6198c39189e)))) (q (q (q (w 0x29123eccac9098d 0x7543ef4a458aaa 0x2b266d38b071036 0x2c1e46386351185) (w 0x369e48286351201 0x23f26e1c54712e9 0x331c4224dc58a9e 0xbe42104dc78d6a)) (q (w 0x24b431a891e9b93 0x2ade10d8ab69b97 0x21024b8c11f12e1 0x1fa26e6cd7d1afe) (w 0x18d43b341e383c6 0x100c49e4dcf8efe 0x374e28586709ba3 0xd9628c858d06ca))) (q (q (w 0x26be2a689af0ea1 0x3756238857116a1 0x33a26ebc4051095 0x27842184ce983ee) (w 0x22c5e149e1886a 0x37660f188089787 0x376e07c81f7027d 0x20021e9c3d31081)) (q (w 0x19826eec0e30236 0x198629a853309f2 0x325e3cbc71a4d 0x137c3384ddf8076) (w 0x378e0fb819a9bc3 0x1e143ae895713fd 0x191c25949ff8f16 0x12ce4ff85990c96)))))))))) (q (q (q (q (w 0x206a325cd7311a1 0xf4c4ffc1df03a6 0x35ce2b9854087a7 0x379646b81d31095) (w 0x379e43281d30ea5 0x25b26f4c03d0185 0x14cc21889cb08da 0x147426a84df086a)) (q (w 0x18e446c496d8a32 0x1d7a6f6c8d71bd7 0x18e43c7406780ce 0x332402c475f8ece) (w 0x1c1e1bf87069bdf 0x37ba3e8c7d10861 0x18f44614df18806 0xc9a6fac0591be7))) (q (q (w 0x104416982b705aa 0x1d7437783c11806 0x18f43c5890d11ae 0x375a169c54d0b2a) (w 0x18f446b832794ce 0xff46fa83f700b2 0x37de31e89209baf 0x325a6ebcdd700b2)) (q (w 0xee402f80671276 0x57423a8d4b0c26 0x101431e88d71096 0x1646e88dd70c36) (w 0xff46f88df507ee 0xa945a14d4b8806 0x26ba6ebca0514ee 0x24826fcc6770782)))) (q (w 0x18f446b88c3064e 0xff402c85b11bae 0xc9e6e88def07ee 0x8a410e8a770d45) (w 0x2f9410ec21f0436 0x352c6e88def064e 0x64f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1825580289944514897476308764278790),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(14,10847144907794660253719),(24,75264524642109965081100456),(33,70427603630808318149271692),(35,2535548817783202240660741470543901),(44,1425454),(51,13960044683),(52,12953460790),(55,6678437513345541177480),(66,122406174417886809864421391),(67,163421989087055435124835434502),(76,127007552954503),(78,96217066496030),(84,7121262966551994310710),(95,716156463526002742),(108,282270278373146871828672757766),(111,8117414157133615882380),(118,133606770196510),(120,1139545409590984885),(121,9335174030106943537182),(138,1139544312226996437),(168,136905372827849),(175,122407096840672632358789126),(176,7084400972808057208860),(177,1445673074652561422),(190,8043492070650799120522),(191,981886983952629915),(192,15101231313),(219,85222285762590),(220,614088687900872197106937569428),(241,7084198295981418356761),(244,2454431560583041301546289728946210),(250,134705007132872),(254,66498041368780108440174737),(263,80273610948643),(264,10847144907794660253702),(266,2028404386284037923462673126735878),(267,194620672491619),(268,98967590600871),(269,94018043199622),(270,74962367019223544285446278),(271,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(280,15101231264),(282,11437526291494759424041),(287,1621353595046060072),(288,623996742093032377856596467912),(289,1562802403186180128),(290,66497635414310240307650577),(292,16926990841650492131713038),(293,819750800968704134),(294,1035927981128999046),(295,1035927981531652230),(302,16616688727486171559200521059907477510),(303,1044962120431968425),(305,1117025764602863842),(316,66498041341760153231564817),(318,10994736874783114616842),(319,10994736881380184383498),(322,13289054375),(324,1139543212648112304),(325,837765199746654346),(326,1053937981860438154),(327,1053944578930204810),(334,212523165492200682788326650029407069528578917757329434),(342,41875144472763757057525538908229812372),(344,1720521),(361,313091681574745704472479029328135944790048),(365,1080969473349263407),(367,123616834470152191827386402),(369,1139544860908855453),(371,2271877479334687806636249575604240),(385,8855301948225745174700),(386,133055739748507),(387,8855301946026721869968),(391,37782916774043986778587184),(394,282280554095039643588122443794),(395,11289920815357093109778),(396,131951998918686),(397,1139547610829095133),(398,129207314808974),(400,837769598330101906),(401,1089973376620331187),(403,614087779472468488514158944288),(406,6715331001493094449206),(407,114859759342597481028821024),(410,851282596369686674),(411,4612122915974116999197),(412,8966135553747634798738),(419,69289822828910869351608530264234631194),(430,837771247530205330),(431,9187573055923731357870),(433,1121530459916132503),(434,623995230308510003273462636700),(435,136904768413865),(445,11806208973589042167833),(450,869296444452053046),(451,139104932995265),(460,136904768299161),(462,1116998273120780461),(463,1116998273120780440),(464,11806208971939372072977),(472,14020088509750529499195),(487,2515266397298923014271456770277404),(489,864778000343506977),(490,120410079993883),(503,1135012671898730652),(504,1117024664621293736),(519,3579078226246335963158),(532,14794739153262386675778),(540,114362699333767),(553,127243279833567804797796360),(563,1486246156249423882),(564,309521584070535900715876286496),(567,1085496717980950733),(578,309514329630138465305336471574),(583,80274080784430),(601,36574175444400737622622240),(603,16309100691),(610,11585118278274758623261),(611,123709286916241),(612,132505379938449),(620,1522266157712302098),(621,34458075586179676921987090),(626,720660062952120456),(627,121510196502728),(638,931043344219167655751412285492),(639,4612122915974116933661),(655,15101296852),(668,16309248201),(669,87418892345390),(670,8670987648569959596187),(683,123315045737123898500644930),(689,1008911880251637793),(690,1139544311153000629),(694,121510733349021),(696,9298240006267967611082),(701,123709890822301),(705,41875225666782005104206695762565955729),(707,1121530463809020113),(708,76473745663672969002844328),(713,64383048328715367900954771),(717,80274080784414),(722,1085491220019667089),(725,14295441555),(727,15705358563),(728,16242229475),(729,16242262243),(730,16174891209),(747,1139544310682984601),(750,13282160193960348811304),(755,136904701190297),(761,76171514204273412018962632),(763,9150666051479267508390),(771,8892389116999019921579),(776,8265136760399987286172),(780,13429734148749316948012),(784,139103993176234),(785,1058469622188466321),(786,136904768495785),(789,9187564032779745624237),(790,58337349238422802915295372),(799,9335169527061703000269),(805,8043645193034236928064),(816,57491484122094753617131020108429475850),(818,544759813427198308464242081834),(822,133605831123130),(828,13872496542212319518776),(829,549957784193497929607120731413282958934050),(832,13724918087124272185396),(833,1085494517279621265),(834,4125806661722910743014263376384913609589063714),(840,37783212025555599678210098),(845,5132063721132262646182317793968285),(846,9335169527061367193780),(848,1135041812513841332),(849,9298276039463032750258),(856,1008905284121591904),(858,711654509138894875),(875,1892499),(876,554660008826812758685718421535),(877,14351864145614343323654),(878,114359343890567),(879,14315123789751604543522),(880,2312442300355490579888528234397714),(881,14942159955973048975366),(882,15089733908562725388294),(883,15089887040847405711394),(884,3449143),(885,3481903),(886,3514655),(887,3547451),(888,37782916774058281973399612),(889,9298167906338033598497),(890,3481873),(891,4464548965583463874585),(892,3547409),(896,3449113),(897,3514649),(898,3547417),(899,11806461178465904492561),(900,837756402579759239),(901,3416349),(902,9335137998015349260457),(903,3547421),(904,1013430876665806993),(908,9150593972441799458873),(909,9298240006267967594700),(910,129205905006731),(911,277331515939561726010775109666),(912,14794739135668052885538),(913,37783211944479808718897181),(914,1139544311153205436),(915,139104933011640),(916,3186983),(917,2150183021712667094620374800023562),(919,3350827),(920,3383599),(921,1697892797673570336),(922,1139547611030405333),(923,3186995),(924,14315123807345938333762),(925,11806208971389213605905),(926,14631379059),(928,10588683330128273858582),(930,3547447),(931,3383611),(932,3416379),(935,13872496542762679066649),(936,14020088509750865256508),(937,711649014735487006),(942,3547457),(943,1053968766440915078),(944,2028448957264014187361744988487686),(945,14647165200672710262850),(946,14942313105852063088706),(947,1035908187906162790),(948,15052993570294320398402),(949,1089951383434608754),(950,1139544861915488429),(951,2711851),(952,3187027),(953,1085497268139204777),(954,2842911),(956,3514715),(959,1080944184179867760),(963,9335174027361318961352),(964,702641815480746012),(966,1116972981198831736),(967,1053922586415644778),(970,2271889873848535090615370251567138),(973,27808651491857247890653210),(974,32039965651974048064815110),(975,14905473674646081077292),(977,14094327955),(978,37783211921949165929889821),(979,12765561280206010277917),(980,129207314366606),(981,1860050425496748082),(982,3416435),(983,3449203),(987,2515308503280075497729613917339700),(989,121509995192462),(992,36574286124867380446691360),(993,11806208973589243494429),(996,557128634464950065476003823750),(997,5903674262249538740366),(999,1085489020191482032),(1000,76473708761179823500034248),(1004,1013424825862111377),(1008,1720343),(1009,116009685147786),(1024,684627416971264024),(1038,27808651491841852848709646),(1043,86446239585456102966550550),(1052,133605831188693),(1053,7121294485151041167390),(1067,1704071),(1068,36573843362462369485094944),(1070,819735405792378934),(1072,837749804301860922),(1074,864771402066083904),(1076,981864992377716826),(1078,1008886590141939808),(1080,7084252339176946802713),(1082,1053962173532438726),(1084,1135039612953632910),(1086,596758433233301074223644999712),(1088,123617277192009961460531234),(1090,1135006073687965820),(1092,1228935),(1093,87421308977176),(1095,309514329630174497402702397472),(1096,1062978718233125003),(1097,1116992773347090489),(1098,74960116147105199498666038),(1099,309514329630138468605683433504),(1100,1228883),(1103,1094503917571096746),(1179,16309248198),(1180,126453434687504),(1181,13557637262),(1182,16108011694),(1183,3383583),(1184,2629919),(1185,1445673074652561430),(1186,9150621011629736509529),(1187,9150666047626010296409),(1188,10551947470165694996502),(1189,5801383230797183359292692140400662),(1190,6420237140058287759494),(1191,129206374768782),(1192,129206375014545),(1193,1589806406348177440),(1194,1292568830941724704),(1195,3449209),(1196,121509726716039),(1197,36574286156377732283760672),(1198,8264979067335235330075),(1199,8892199937224012447774),(1200,14020088505352482938909),(1201,36574286124865180886564896),(1202,8486484160886587252763),(1203,29319698112917294823981078),(1204,1589788262728384526),(1205,571996609764109550677930729494),(1206,4928996958621136755173226254172186),(1207,2892091),(1208,14698340499),(1209,594245071879327059109264850984),(1210,129207382008018),(1211,136905574195431),(1212,133605428519114),(1213,134704336044232),(1214,14228791441),(1215,3547423),(1216,8855139778499468304443),(1217,12987016787981636935697),(1218,13288808583),(1219,16108011627),(1220,10551947470165694996494),(1221,86441775180659589822799886),(1222,1008893187613794337),(1223,109411071475728),(1224,1094477525801844870),(1225,11437526296992653131814),(1226,14027399318),(1227,132505379881158),(1228,10551974489564368805902),(1229,837771247731761298),(1230,130306356682952),(1231,2629947),(1232,1445688469694595114),(1233,1139543212648366288),(1234,2028478672963555933725056765018140),(1235,1139547611231568050),(1236,1139543212648317130),(1237,19647258394216945615552526),(1238,1139544312227045589),(1239,37783211944481459865616416),(1240,16175079584),(1241,12952387614),(1242,3121523),(1243,720663361822556296),(1244,3514721),(1245,2892097),(1246,1445708812874547232),(1247,132506252288160),(1248,940939013525403965817992208413),(1249,3579078221848289452046),(1250,3121473),(1251,309521584070549411513952895005),(1252,1720455),(1253,3383643),(1254,1589821252104241226),(1255,2842939),(1256,2580767),(1257,707150362641645626),(1258,4612208486017445355549),(1259,1134987379708313724),(1260,123709890978001),(1261,16980385952),(1262,15503851722),(1263,139103322218696),(1264,1139531116476686490),(1265,29319845722916825407553568),(1266,3383607),(1267,36574286156372784414244886),(1268,36574286084320138514333728),(1269,2629943),(1270,19647073926779507122053142),(1271,8458542304514273450104985848602655),(1272,1292563332980850710),(1273,1292563883072208918),(1274,2547999),(1275,139103053766856),(1276,3416445),(1277,32039338462675541940060166),(1278,864778549428609088),(1279,711654509541597217),(1280,2580791),(1281,18136064257745605194104854),(1282,76473450479738993033724076),(1283,1094504467595583658),(1284,3416411),(1285,13960290446),(1286,139104933011688),(1287,1139543210634641553),(1288,16712106041),(1289,121508719665298),(1290,7674737343057508827270),(1291,120960977617035),(1292,131957100101662),(1293,1134992872366907451),(1294,8486340029205837258813),(1295,8929061886975671803965),(1296,12765709898993713274909),(1297,9298212941231439749181),(1298,19647110820264355939139598),(1299,309517654212968340240143351840),(1300,8265123215508995563547),(1301,14295416979),(1302,132505111175335),(1303,9150670557827942449320),(1304,16108044391),(1305,16108044462),(1306,128657894260832),(1307,1135030266030686301),(1308,1058457525076836406),(1309,1135039063399211180),(1310,1080987070167130256),(1311,127007552839815),(1312,129206173147179),(1313,3383667),(1314,114852565094406981922807837),(1315,7084382987553988771984),(1316,37783211921949166198521888),(1317,120410684883144),(1318,13557153927),(1319,824245603361079320),(1320,7674750867052342616200),(1321,132506923581645),(1322,37783396497499936804012088),(1323,1855518784631537696),(1324,136355885326525),(1325,2028404384168011861222355525255174),(1326,3121467),(1327,9298275992726473170974),(1328,13651153631026661179442),(1329,9298167940976341516444),(1330,1116998270905163831),(1331,37782289463144991374442527),(1332,123615100291544634567647238),(1333,16174973137),(1334,129207784136843),(1335,129207314727054),(1336,8264857500385557954656),(1337,129207784038539),(1338,11806461178466844147744),(1339,1139543212648317098),(1340,1666466560019808306),(1341,18136064262251954405949466),(1342,1139544862318485724),(1343,7084261359569871495198),(1344,13651108582383788974135),(1345,1139531116342493384),(1346,115462009725075),(1347,139104060407989),(1348,11585073225236054728730),(1349,58336906516558436010918024),(1350,1085497268072218825),(1351,945855987910377618),(1352,11806479223652350337056),(1353,16175079644),(1354,122407096840658888262115334),(1355,129207314825370),(1356,1139547609688088764),(1357,1080959577744744497),(1358,123709018071193),(1359,98967590625448),(1360,1646742),(1361,123708749996182),(1362,133605361270938),(1363,15503802510),(1364,13959913611),(1365,14228750535),(1366,123709890977992),(1367,7084252354570109820987),(1368,114362766712991),(1369,16308682899),(1370,120410617782426),(1371,623994324019996159026714984582),(1372,9150670557827942711496),(1373,120410147610774),(1374,121510196510920),(1375,132504708784326),(1376,123709018071191),(1377,123709823377559),(1378,1121530463741853896),(1379,132506252296390),(1380,711654513233231905),(1381,132506252378321),(1382,15101173920),(1383,16443564245),(1384,891800697821118603),(1385,16309248150),(1386,1139539913039519898),(1387,16309346517),(1388,123709018407069),(1389,129207314809030),(1390,1139544861244612796),(1391,16712106153),(1392,1116991675178483832),(1393,986399382491603098),(1394,8043483056850581823504),(1395,27808651491856696322809878),(1396,309504657042854804172140847118),(1397,127007620407462),(1398,1099011915513651410),(1399,139104597278893),(1400,1139547609218121885),(1401,11806479192865420607517),(1402,1135037413930541228),(1403,109412682498185),(1404,1121528813870252208),(1405,16443416726),(1406,9297978704020017471542),(1407,132505110650929),(1408,113647919311233919278841905),(1409,9298244509318241820880),(1410,10551803340134145040406),(1411,131956831895610),(1412,12765709902292852490266),(1413,29319845736440270149648410),(1414,1562812850090295378),(1415,122105197422654854925770786),(1416,134705946779861),(1417,139103993348301),(1418,114362498146449),(1419,129207784259659),(1420,13557612625),(1421,16926990841650492131721238),(1422,8707921672960638042284),(1423,819754099772031030),(1424,14094360755),(1425,136904701657257),(1426,13651613000388079149138),(1427,1139544860908806301),(1428,11584825526706122367002),(1429,129207314808967),(1430,1058469622188777682),(1431,122408351372412926619615298),(1432,6715326496793754263686),(1433,132506990280809),(1434,15101173963),(1435,309517654397557380915957006361),(1436,131953610448950),(1437,111063963197575),(1438,5050916748228279694518374927663136),(1439,1085496717913841799),(1440,1139547611231781084),(1441,9335169527061702738093),(1442,111063963394187),(1443,62870046267194771252543623),(1444,14020646993489933598780),(1445,12765561280205473407007),(1446,1053962173062168714),(1447,14020088509751536091179),(1448,120960977551507),(1449,1058466323049701515),(1450,1892562),(1451,1418702609883824188),(1452,1121528814205984976),(1453,1032515441575152628765896966170),(1454,134156726722611),(1455,76171477310752275358351477),(1456,1292568831210225696),(1457,284744042757759830836367278102),(1458,114362498277535),(1459,10551785325185745502233),(1460,9335169527061367455956),(1461,3039579),(1462,14020088512500852293692),(1463,277331515939597768003812868140),(1464,517249969260297448407461202620828797698114),(1465,1085497268072095913),(1466,1058466873409495197),(1467,8634058122828555862154),(1468,8892199941622528737425),(1469,7121294492848293650486),(1470,32947139632030936394186758),(1471,139102986313901),(1472,1049465169229701254),(1473,124806650757288),(1474,14094164121),(1475,139103053611165),(1476,76473450484245341574242449),(1477,819735406262214710),(1478,9150404784419448447030),(1479,1139540462862213293),(1480,11806353092076122865689),(1481,27808651491856696255627278),(1482,133055538430150),(1483,1067474072664383642),(1484,601707171482019217629267410998),(1485,1139543210836074669),(1486,133606435152026),(1487,136904701657289),(1488,132506990485703),(1489,132506990485680),(1490,544755278406032920444406988938),(1491,16309248135),(1492,15503401095),(1493,1085495067505336465),(1494,720663361889706126),(1495,896308694488260742),(1496,900812294585450633),(1497,139104530219221),(1498,7674665275017640591414),(1499,869298643206905995),(1500,62871706699349633019265160),(1501,1085495067505270953),(1502,37783211944482009621430304),(1503,990912328102273181),(1504,10551947455322220896270),(1505,129206576095371),(1506,711654512695975969),(1507,1080990369574109323),(1508,869293696008462448),(1509,1139543212648186057),(1510,29319845686869884500394006),(1511,13959831687),(1512,1139531116342476954),(1513,63475173277808086433841299),(1514,1666456664482406482),(1515,1135044011537268957),(1516,679959),(1517,10588994098295986184221),(1518,139104932765880),(1519,64079857652130375701569672),(1520,9298240006267967250602),(1521,1139547611097555113),(1522,16308953235),(1523,1139539913106628796),(1524,9298280542513911357651),(1525,313091682872998208164800610350533086134406),(1526,72845455256526777952116878),(1527,9298280542513911201996),(1528,136904768495769),(1529,15503646855),(1530,13288923274),(1531,9298280542513911357661),(1532,1135044011537342665),(1533,8892389116998885998797),(1534,136905372786914),(1535,11806479192865622130720),(1536,9150670557827942441133),(1537,11806479192865622065184),(1538,1139540462862344349),(1539,1139544860908806325),(1540,1139547609687875765),(1541,98416425255046),(1542,1135041812513849533),(1543,1139539913106366621),(1544,76473228997194221915807808),(1545,7084346957107501006992),(1546,986403230916870298),(1547,6789217058629136621704),(1548,8966135548799832473746),(1549,133605831172274),(1550,136903493353653),(1551,8523413684433464967302),(1552,960671696029296940649682370594),(1553,5903674262249538699403),(1554,126456051449903),(1555,8043465016613079097377),(1556,53199119357155448965939336),(1557,1139544862318100653),(1558,11806208973588706598929),(1559,8265082650124920168495),(1560,8670987639222433071242),(1561,15571149026),(1562,1121528813467541680),(1563,129206845006024),(1564,15503999142),(1565,120410080493710),(1566,127007821758663),(1567,11584893080700599877643),(1568,1040455770951762054),(1569,129207784661162),(1570,76473561110659443088392348),(1571,129204025663563),(1572,279794095952418218034696757270),(1573,8855446083206707806350),(1574,11437499272096421175334),(1575,1892502),(1576,15638012054),(1577,71032730726999372837544074),(1578,96718677547955175890878481),(1579,9530122315),(1580,8486511180284925698087),(1581,9335146996416699236506),(1582,123709890896029),(1583,123709890494621),(1584,129207784546474),(1585,8597011493599088656532),(1586,134156727894235),(1587,12987070831177165439005),(1588,160949132097932079029763121166),(1589,1085496717980573866),(1590,711631420401696798),(1591,1089970077414260850),(1592,837768498281513018),(1593,810742502202261534),(1594,864790096045736000),(1595,1094503917571063974),(1596,7416311777694326096007),(1597,9335169526511208620205),(1598,1139539913509134509),(1599,1139539913509036205),(1600,9150287705671201398812),(1601,9150566928848098377817),(1602,1085495068646342832),(1603,8265123232005697019962),(1604,8892123369431062618246),(1605,116012168577171),(1606,9298172442926768193692),(1607,1139547611231781052),(1608,435806883542358030672054009992),(1609,1135028616763613340),(1610,8892141388779454971934),(1611,1139540462124204220),(1612,1085496717980590253),(1613,1085497268139139241),(1614,11437499272096421175318),(1615,8892141388778314014750),(1616,7416311777694326096017),(1617,7416460396482029322385),(1618,1121528814205984944),(1619,7490215850328657715346),(1620,1139547610761617589),(1621,128658296782878),(1622,139104060121269),(1623,1053941280395296874),(1624,132506252443860),(1625,102814940921886),(1626,131953677549598),(1627,139104932765865),(1628,1139544862318485692),(1629,9298140884736309698590),(1630,1466515),(1631,8892398125847945208020),(1632,136905573703833),(1633,139103322046624),(1634,6862891406993494630427),(1635,981870484633411611),(1636,15705358383),(1637,1035908187906162735),(1638,69518842685763405895426071),(1639,1008885483583037465),(1640,1035926881885814886),(1641,132506721845393),(1642,133606300934345),(1643,133605361328329),(1644,10551803352778528759833),(1645,11806208974138932191257),(1646,94018513068170),(1647,9187311814154826997899),(1648,710595718614070529746301829142),(1649,19647110815760756311769105),(1650,16711614581),(1651,12766061180315008196639),(1652,56825306493165181198278795),(1653,129207382007955),(1654,134706416640218),(1655,120410483073163),(1656,117570471193471488694116358),(1657,132506923409578),(1658,15100805265),(1659,123705796829329),(1660,132506251944089),(1661,1121528813870391472),(1662,136905506693301),(1663,117570471175457090184601610),(1664,9335137998564434337968),(1665,12765583798204147130397),(1666,13651113095330942828587),(1667,123705595469969),(1668,1139543212648267893),(1669,1139547611231649980),(1670,11843327642267988451354),(1671,13023919262985399754778),(1672,129206576586894),(1673,132506721984657),(1674,262474119626695491017844785186),(1675,1139547611366039761),(1676,1139543212648169648),(1677,132506722246832),(1678,129206173704365),(1679,1058470171944501387),(1680,123709823328401),(1681,66497856833787026402869393),(1682,9298248970029465772060),(1683,16108044518),(1684,9150404801458388541468),(1685,9298276025712023183453),(1686,96718529974000387191210001),(1687,132506654679185),(1688,2398346971400487747601),(1689,1121528813870096557),(1690,131956025942106),(1691,1049431081818857606),(1692,136905372278929),(1693,139104932503705),(1694,9335061411529963667552),(1695,1139541010738053167),(1696,1139541008456212510),(1697,9150404794861318774800),(1698,9298140877039728304144),(1699,8855419025868774957083),(1700,86742825904327641916506138),(1702,9335174030111171633333),(1703,136905372786872),(1704,66497856833787026402918545),(1705,53198971783200660266270860),(1706,133606770761902),(1707,6863008500583537827867),(1708,76472675437228434505547921),(1709,55617266144289887205113992),(1710,76472675473257231524511897),(1711,8264983604474263158880),(1712,55616823422429918951276689),(1713,702640713217089569),(1714,136905506594969),(1715,8154420235271450837128),(1716,74960116241692341310070841),(1717,7859141725703172726920),(1718,810742502202245148),(1719,1080962878159519856),(1720,9298212975316300472413),(1721,1139531116342124698),(1722,98967926169768),(1723,6862891410292029530143),(1724,1008893188419747873),(1725,309514329630138465305269288977),(1726,864774697848676383),(1727,711652310518341665),(1728,981883686357368922),(1729,711654513232846881),(1730,9335137998015349399721),(1731,2398328957001978265617),(1732,711652313672720417),(1733,869295894763380881),(1734,73147133381172415805235314),(1735,8670987648568281907338),(1736,8043649714780571410522),(1737,9298140900131283918875),(1738,708167595791243854139286085654),(1739,8929061863884383838235),(1740,8560244127685135614088),(1741,58337459990950886725853323),(1742,8043618117555973234715),(1743,129208120205520),(1744,8670987639219748421766),(1745,130304208887976),(1746,11585046203638290464813),(1747,131956832206944),(1748,9297870667660967288857),(1749,8855148809893817745441),(1750,67706967192906584519057504),(1751,7121271974300937879709),(1752,8486484144393913065499),(1753,133056612319346),(1754,138554170458236),(1755,128658297012282),(1756,128658296766492),(1757,128658297274458),(1758,8264843959342521901081),(1759,8707921663066107158703),(1760,8377239354492949303023205873852442),(1761,129207314825309),(1762,9150566911255912357917),(1763,981871590654828571),(1764,7121289990348245041297),(1765,136355549855864),(1766,864778000075071521),(1767,1080990364205138054),(1768,16108011703),(1769,1094496219781808306),(1770,9298240006267967594643),(1771,626472622208528154501192302766),(1772,7084234350619175419937),(1773,55616380669045303061651592),(1774,6752206471942328336408),(1775,6641602569793717756041),(1776,134156727787698),(1777,56825306493165181198278796),(1778,8486367051903113371681),(1779,58034269170230913495998497),(1780,62871558931738411075223692),(1781,128655746195520),(1782,128658297061440),(1783,15705358510),(1784,15705358519),(1785,126456319918127),(1786,126456320868410),(1787,138553901154351),(1788,2535600816706162257166769389527072)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1284215848d1571 0x37e44eb448d90ea 0x352e43288610ed6 0x1f4258cc4631631) (w 0xc9a6fcc42f096a 0x187c60043278806 0x37f631e80589bf7 0x38062018dff91ea)) (q (w 0xa945024327864e 0x19dc5de4e0394ee 0x34063668d009c0b 0x30ea703c63d11ad) (w 0x3324665847714e6 0xc9c02c85b112e2 0x2e746644e098806 0x100c1938e0900b2))) (q (q (w 0x352e6a58868864f 0x3826470855f1049 0xc9a705c40300b1 0x38366f885b114da) (w 0xdfc707c2930629 0x1bbc20883a90756 0x16ec33f878b0eba 0x15344d785951c0a)) (q (w 0x382a447c88f0782 0x384646b89af8c7a 0xd2444789af1185 0x223c4d78920911f) (w 0x352c066814b1c22 0xc9c1fb83fd1c1a 0x10140c1488f9c02 0x14ac6ee851901d6)))) (q (q (q (w 0xff41938e0d111e 0x16c42388da0911f 0x38241e38e049a97 0x22e446e88e1104a) (w 0x1c8e1e687229c03 0x208c50d8dc31779 0x2ca418a47238e46 0x1e2c1bf80470dde)) (q (w 0x23b443d88511192 0xf3463384ff066e 0x16ec692867f0cee 0x25bc1d540478e46) (w 0x18542a382730b2a 0x233450d847112ea 0x5d40b68e01008e 0x52c6a580cd01d6))) (q (q (w 0x14f2023c5b114da 0x37744b885190436 0x223c53680470a56 0xfdc1a48df107fa) (w 0x375a023c5b1064e 0x11c2d88df10806 0x37da023c3fd1ba2 0x25b20bac34905a6)) (q (w 0x2514490811b0a9a 0x37fc6fa81750c7a 0x17403186130c36 0x19740a5821d00ca) (w 0x37c41fe80590b1e 0xfdc6e88327008e 0x5d6201804717ca 0x187427483650a7d))))) (q (q (q (q (w 0x18c0b886130c36 0xc9c2c7821d00ca 0x5d40238df11ba2 0x5d60758518808f) (w 0xc9c02382d381c6 0x79c0f287da808f 0x101431e8de4862b 0x11e02383f700b2)) (q (w 0x379a193c4c31785 0x7743f4436582da 0x11a27fcd63104a 0x130c67740478806) (w 0x247c31e889c8a7b 0x1b4a33fc403008e 0x2b6a1f5caef07d6 0x2b72391c471182a))) (q (q (w 0x1a346f0418d831a 0x227603084a6911f 0x6044b6c4df0a31 0x2a84645851892df) (w 0x2b76284814092e3 0x1b5c5fa821f1871 0xa142e746d7887e 0x13740c0445b88b6)) (q (w 0x2ef616686149653 0x215c4ee84750dad 0xb24011824a9787 0x196c2e78461145a) (w 0x10d44ef42c98bc2 0x33be6df8658945b 0x169a692c1db0fb5 0x7843ee4d4b837e)))) (q (q (q (w 0x34943fe4d6383ae 0x2ade1138ab69a4b 0x370e1e686771491 0xc7255bc21f156d) (w 0x30f449b4ddd836a 0x30f630284a0926f 0x2b126f0c1f10b45 0x37d6282850b16aa)) (q (w 0x2e126ffc4071881 0xcf40814e018a0a 0x1832081c141028e 0x358c6924e058926) (w 0x299653288a29a4b 0x358e01580270a39 0x1f760e781c50fb9 0x1dd4704c15d0a65))) (q (q (w 0x333c4234e0d9292 0x2362667cd89101a 0x3626426890303a6 0x209440481c11081) (w 0x384e0e587fc9c23 0x2042613cc2711a1 0x26fa70ac8d903ca 0x250a70bc57b03da)) (q (w 0x1fba70cccdb0212 0xc5618a880d03c2 0x19642f5861f18e5 0xdac5a44e1b8cb6) (w 0x1f3e24887ce9693 0x2ae270ec3f900b1 0x34743e74e1f892e 0x17ac1b34e218916)))))) (q (q (q (q (q (w 0x388e26685a686cf 0x38961bb823706ad 0x1fc21aec0e506b9 0x1d244f74e2785ca) (w 0x169a714c71313df 0x358c5a34e2b8402 0x74c1218b4a968f 0x384e0e28e128487)) (q (w 0x228a716c40700b1 0x18d44974e2f8806 0x8142d34e319242 0x261271ac4cd1c67) (w 0x38544814985887a 0x54c1df879a9c2b 0x295e1df8a568f37 0x211a71bc4910ca9))) (q (q (w 0xf4c4698829038a 0x3064072867287a7 0x27cc0d54e398a32 0x139607c84e49c77) (w 0x184271ec7b909f9 0x376446946118856 0x8247114dd9862a 0x38fe64b8ab88413)) (q (w 0x236a720c6b50751 0x224c20a49819302 0x39045ae85329c87 0x272c3c586ef0d6a) (w 0x54c6e04b5d8f02 0x231431988c69c83 0x1ffc0eb881a9c8b 0x2382708ce111c26)))) (q (q (q (w 0x2a3a709c835038a 0x14146e947a38f46 0x111412385d09ba7 0xa3614683b6848f) (w 0x169a222c1350335 0x1f7a266c4cd03e6 0x20f2723c81b03b6 0x38fa724c8a903a6)) (q (w 0x2e0c2c44e3f8c36 0x1f763ee8e468b13 0x29165228a5d0989 0x391e1d48a5d16d9) (w 0x1892725c5870d9d 0xe3c60e46258bd6 0xd6e1ad899a871f 0x347630f8d1d0cb1))) (q (q (w 0x393641583c71185 0x194e20f86530b4d 0x2a3a727caad0b3d 0x273c3d34a8f8016) (w 0x1c4c50485328f4f 0x129454784789ca3 0x6ac4a48cc4951f 0x32c43e7858a998b)) (q (w 0x16cc5fa8c389ca7 0x3956239843f08e2 0x67272bcd630dad 0xffc02c4e5980da) (w 0x2f665ec85369cb7 0x237272ec3f911b9 0x26ec2cc4e5f87f6 0x26244a08bfe9cc3))))) (q (q (q (q (w 0x12e46fa81809cc7 0x5340b18c2c9beb 0x399e04584a69ccb 0x2222515c11f1455) (w 0x17a44bd4e69824a 0x31ba4bdc6b90d6e 0x6b2735c4310d2e 0x3443b04e6d829a)) (q (w 0x5412e45018a02 0x9762f4865a802b 0x2be23b0c69312ed 0xe82155cb590556) (w 0x1bb40d54e619cc2 0x3440d54e6f99e2 0x6f2068c107025e 0x79c3fb81650122))) (q (q (w 0x21440df81df1062 0x2243b5410783a6 0x13240614e71811a 0x39ce0a080ff031e) (w 0x39cc73ac6371255 0x6f40b3876b006e 0x101c44d81071ce2 0x77c41881e70fee)) (q (w 0x74c42881e5102a 0x13246f44107837e 0x41a738c57f170e 0x7944288815022e) (w 0x397e72f810783a6 0xf740c98a8b18dd 0xbe4637419387c2 0x4d407e80c11b16)))) (q (q (q (w 0xbfc73a4a8b8266 0x4e46cd4e7391ba 0x226c73980c10076 0x2374036805d1cba) (w 0x31ba6cdc7f7102a 0xbe40a48e5d871a 0x2a2c06082f31ce7 0x39e631a891c9cef)) (q (w 0x20c40c780711ce5 0x39761c98e5c9ce7 0x39dc0388e730842 0x1dac01380210326) (w 0x205446e80e31b36 0x1daa0c9c8310fee 0x20c403681190222 0x31bc17c8d529b37))) (q (q (w 0x2a2c0cd83e107ba 0x1daa545c8311b36 0x9c0a480dd0116 0x10841ee8c6f0076) (w 0x3f43164d539cba 0x354c05782f918de 0xf842228d8a815f 0x64c54580af00e2)) (q (w 0x71c40a87f71062 0x397c42881cd03a2 0x2be08388dd037e 0x12440c9c9950861) (w 0x66c286813b0196 0x1c41f08d8b0342 0xec0a3444585e6 0x111472e80fd18de))))))) (q (q (q (q (q (q (w 0x66c01d8d8c8c5b 0x111472e862d027e 0x6546e48c6e8c5b 0x31ba545ce5d01fa) (w 0x4fc01d80bb1b5e 0x111472e862d1516 0x7440e387f71062 0x23740df83fb10a2)) (q (w 0x1daa222c0af020e 0x3e4060805d1ac6 0xc1428c462d8276 0xf846c5862d034a) (w 0x31ba316c2f300e2 0x39741ee81911ac2 0x31bc07e81428323 0x39740c8842105f2))) (q (q (w 0x71c3fb88310c5a 0x41c46e81bf03a2 0x2142057c445015e 0x2374057819187f6) (w 0x7340c840af820e 0x41c46e80af102a 0x41e0a581b0815f 0x241a0c8c1c30321)) (q (w 0x20c2222c0af1a96 0x1fdc2d1857b0322 0x6fc4df844509a2 0x168a0c8c0af120e) (w 0x18dc44d44458afa 0x2a2e49583f90c5b 0x12e454e41918322 0x20c42bd81cf10a2)))) (q (q (q (w 0x2374057890703b6 0x18b26a9c7f70322 0x20c40e28851080e 0x237405789071a0e) (w 0x352a6b0cd530322 0x241c6b0892b09a2 0x168a6a9cd53015e 0x241c6a98d61837e)) (q (w 0x13342bd4d53815e 0x72c42880af120e 0x75c41881e10fee 0x64446e8d53102a) (w 0x36342d28e749b1b 0x2bc48381cb10a2 0x354c40a81e10fee 0x2144716819111ba))) (q (q (w 0x23746a988150396 0x59c0ce40af8322 0x18ec492419180da 0x363604d876a9aa7) (w 0x14c25bbcb770951 0x4744324d9b9412 0x53c0b04daf8242 0xcec369416182ba)) (q (w 0x1dd63ba85369b93 0x185405c82c71825 0x3272163c471063a 0x17ac5dd4e5d93ea) (w 0x5442f4831a9777 0xa641d5431b93ee 0x224c532429f853e 0x29961888a7a9127))))) (q (q (q (q (w 0x29ee2be81ff0b45 0x7ce0f984cd1985 0x397e2be81ed0b45 0x1452661c9bf1985) (w 0x161a739ca7d0a0e 0x17ac1cc4e778d26 0x2c8c5f185b29cf7 0x2622506c5eb141a)) (q (w 0x10c2591c15d0eea 0x2d645c18627173e 0x283434a8a6b0556 0x1d7a155c9770ec2) (w 0x1d86007800d0012 0x1acc3148bbb0d2a 0x28364d186550d72 0x17ac314861b0ec1))) (q (q (w 0x29dc3af4761941a 0x3c0068009153e 0x28342f58b9f9706 0x29dc1748dee9777) (w 0x19641518c8f0b62 0x1d863b08bbb1736 0x100466f817d0519 0x311428283ff0a32)) (q (w 0xc6c5c389df0c36 0x28342f48c091952 0x1adc19d8333045e 0x37b20bec7610d2a) (w 0x24fc6db8db914ae 0x3844547807b035e 0x101c6f7428d81e6 0x1464082828d0667)))) (q (q (q (w 0x1b4c18d8b870a0a 0xe0c19d836b045e 0x189c21886950d6e 0x34ec0be861b0bd2) (w 0x1b4a0beca0d0ec2 0x5f4656428d93ee 0x5f63b086950d6e 0x5f218dc9d10755)) (q (w 0x32646f5417d8556 0x1e046e080590b62 0x270c2cb88b90102 0x234c3f483d902c2) (w 0x31d446b88d1104a 0xee42b186bd1082 0x33c31c89fa82c3 0x2d2c00c807d00d6))) (q (q (w 0x33145e0818b0312 0x211c3f78a29117e 0x34f447989011052 0x1c2c4dc859710d6) (w 0x1d5c3ad893f1396 0x158c0b084110eaa 0x29ac3c386930772 0x12fc25a84bb0956)) (q (w 0x33e155817d0986 0x58632686c90d65 0x31d435889bd0821 0xee425580cf07d2) (w 0x12fc261856302c2 0x2f7453540cf82fa 0x33e0be80cf06d6 0x234c45f87c31051)))))) (q (q (q (q (q (w 0x325c73b8a6a82c3 0x2a62359c4bb0313 0x1b2625d8a6b170e 0x33e0be80cf0d65) (w 0x5f40678cb714d5 0x1ace66288bc819f 0x1a543b0c33b0d6d 0x1ace41386b28f0f)) (q (w 0x1a5435985871951 0x12ac2cb878b12fe 0x240c6a688be8b0f 0x28a470c8639077e) (w 0x240441488a9101a 0xe0c3f0858711a6 0x1b4c35b85050722 0x29ac3c386c9051a))) (q (q (w 0x33c117869501e6 0x130c25f85630976 0x392a067c17d0556 0x33c2a380f39a2e) (w 0x326c35d40cf82fa 0x1d845cf428d8bd6 0x161e36686cb051a 0x29aa34ac6391205)) (q (w 0xa34393839b1c02 0x1b2c2c3822f0d9a 0x29dc199428d880a 0x161c152828d0b62) (w 0x161e30d8c96851b 0x3cc25d828d0311 0x33e155817d019e 0x3ce08481cb13d9)))) (q (q (q (w 0x9f20bec1cb1c31 0x11f40c4c4670ede 0x382429b829500a6 0x1bbc3bc83ad0752) (w 0x57433387b30f62 0xa560a78b66851b 0x168a155c4c30cb1 0x11f64df84678af6)) (q (w 0x196a364c54d0b29 0x3e40ce46cb8bc6 0x12c625885968ec3 0x1dbe6908e3513bd) (w 0x14d2194c3290dc1 0x178464246e18a9e 0x1e523c3c9df0aea 0x7ec23e479584b6))) (q (q (w 0xb442e9895a904f 0x2dd2435c6590caa 0xecc2a0495b8ada 0x17f429a43b38cd6) (w 0x29041d545fd8d8a 0x14d2335c3c712c2 0x54c37049bf82a6 0x274633b89d48dc3)) (q (w 0x4c14d833114b5 0x1054068812f04b2 0x2ab212cc1af0262 0x12bc39c43318996) (w 0x351c29a49d5895a 0x28242a3856711f2 0x329c2a049fb8e26 0x13dc0c3453f8a7e))))) (q (q (q (q (w 0x29c096418781ea 0x29e07a818709ea 0x2cc00f813d007d 0x11842e784a704c2) (w 0x179421b85a70d72 0xfe12c8410803f 0x2ce08f81250efd 0x3d646583751171)) (q (w 0x49647c815d118d 0x2bd2096cd7d11a5 0xe9a09ec2af0d9a 0x61e3a489f9169e) (w 0x9661158629145d 0x2ffa130cbdb0529 0x14da14acc9d13d6 0x1c4c5aa8a0909aa))) (q (q (w 0x41447d894902ba 0x2a9c62784631caa 0xffc4648093015e 0x2f62230c40710a2) (w 0x39e227ac94902ba 0x1824147446188c2 0x2e041678067054e 0x129c32d8659087e)) (q (w 0xbc4147cbcf094a 0xffc230892b0986 0x37f4153c0930806 0x1186253843f123a) (w 0x13de2038e7500b1 0x14ac2f2cb851029 0x19d41dc850713d2 0x2bc53e86d516d2)))) (q (q (q (w 0x101445983750d4a 0x13dc30d83fb11ba 0x287c37b85e48c13 0x2374200857f0a0a) (w 0x10c22f2c54707f6 0x28365d085c71c6e 0x15cc40a8a1f0ded 0x237428e8b95022e)) (q (w 0x1794506854707f6 0x101c6eb86090b62 0x13dc30d84010d4a 0x179620380591aa6) (w 0x23ec0b4847115c5 0x5a62af854d1062 0x165c304c4ab1785 0x11c455f4a0d815e))) (q (q (w 0x15340b488fb086e 0x18f4492891d141a 0x2ffc3ad863b1372 0x16405785e51266) (w 0xdd420088c9080e 0xfec46e84051166 0x26fc47d45e589ee 0x6d42528ddd08c6)) (q (w 0x1d544e589b1097e 0x151c70b88310f86 0x100446480af1526 0x237420288b306ea) (w 0x179448384f707f6 0x13de20380591aa6 0x33a2f2cd5300b1 0x26fe27b893107f6)))))))) (q (q (q (q (q (q (q (w 0x24742ef8bd70b3d 0x24c420380590c7a 0x26fe4df84bf09ee 0x249459e8bf902d1) (w 0xf0431e863b123a 0x101c02c80af1266 0xfec46e84011192 0x26fc48384f71262)) (q (w 0x13dc49883fb019e 0x5a620380591cea 0x5745738b191799 0x13dc082851c89ef) (w 0x23ec31a891d086e 0x15f45c38573120e 0x2bc50f83c11266 0x151c464816910a2))) (q (q (w 0x28a60828c4e937f 0x5a442880af1292 0x2a9c5a28e56945f 0x28bc47d8471087e) (w 0x226c492891d127e 0x18dc31986350eaa 0x232405789bf0826 0x2a9c5a28d8c937f)) (q (w 0x2474238843f16a2 0x18cc31a889b124a 0x31ba520c9bf0c6e 0x24c46078d3b0bce) (w 0xdcc1ba8a1f102a 0x300c20a84131266 0x22cc517893f0eaa 0x226c492891d0806)))) (q (q (q (w 0x2bc31b86330c6a 0x26fc52088fb1192 0x5743d488fa8bcf 0x26fe0b488510296) (w 0xb9444d82a70fed 0xa3a153c5e705b2 0x130c20182f10126 0x11862618460851f)) (q (w 0x2e222f3c2a71256 0x24941dc8a1f0c36 0x18f431d8d49123a 0x24cc2f3807b1312) (w 0x2144057815d14ce 0xa3c02c88c902d2 0xd1a2f3c2a71256 0xfbc3ab836b029a))) (q (q (w 0x15b4601830f1062 0xb4430b89330a8e 0x19544d18c6f16a2 0x3474697876b19a6) (w 0x16c404784370b8e 0x363c18e8adb08e2 0x23240b48851015e 0x14f414784c30816)) (q (w 0x1642f388fb1aa6 0xc3e153892b051e 0x24c21a3c63b00b1 0xfbe1b583751a9e) (w 0x2bc6d98a29144a 0x24c22f3c16910a2 0x1ed42e985df09fa 0xeec11987210b9a))))) (q (q (q (q (w 0xfbc5ff841106ae 0x24fc4ab86e90eaa 0x244c51481af0e2a 0x5a442880af10f6) (w 0x179c17082dd1b66 0x10522f3c5b31256 0x30e2390c0af07de 0x27941f783570466)) (q (w 0x39bc36f47b59452 0x10441aa83bb0e86 0x1c8416e83ef042a 0x28a43da87550e76) (w 0x179c03f807d1b66 0x2bc43d891311da 0x16cc495816910a2 0x24941a384031166))) (q (q (w 0xc3c3fb82a71192 0x185c1e086c4842b 0x15cc55f8ba11266 0x20c42a18ae30a8e) (w 0x23ec0a5814d08e2 0x21440578989035a 0x27e43aa893f02d2 0x1e7470445e78eae)) (q (w 0x10c426e88fb09ea 0x147428c843509aa 0x42c51485b114a6 0x6ac20181051166) (w 0x20403e89bf1136 0x272c2f3807b00fe 0x2bc43d8755127e 0x13d62fc816910a2)))) (q (q (q (w 0xa1e23a82870c29 0x10d421885ab0ed6 0x16c44448a530a3a 0x4140848a29102a) (w 0x5a442880af0356 0x30822f3c4031166 0x1b6c40a817d06f6 0x11043b580cd0b56)) (q (w 0x2bc43d891311da 0x10c4143816910a2 0x26fc20188b314a6 0xb4430382ce86f7) (w 0x16c42e485c70e42 0xdea2e4c4031166 0x14521bdc5c9086a 0x23ec231853709aa))) (q (q (w 0xdec303ca6f0952 0x1cec2f387131412 0x1f444d84031166 0x2144057807f0102) (w 0xdee4df84f502d2 0x38fa2f3c9bf0c0d 0xee450f893315e2 0x20541b9817d17fe)) (q (w 0x10d43b584310b56 0x294c143843f0882 0x100c45985e70b92 0x6b43898a0909ea) (w 0x24ac18787f706f6 0x232410a89bf054e 0x1726057816910a2 0x287c30d80cf0d35)))))) (q (q (q (q (q (w 0x352448e89330772 0x172402c863d18aa 0x2bc4df837b035a 0x13d4205816910a2) (w 0x24ac18787f7042a 0x375a1bdc8c9054e 0x12ec0a88a8d0b62 0xee430d86d5170e)) (q (w 0x399420989331062 0x2bc02c82d718aa 0x1726464816910a2 0x186c68c849b0c25) (w 0x2fe42f58e6a8bcf 0x16c435c86b71932 0xdac1ba83ef1262 0x33cc2f3893317fe))) (q (q (w 0x100c16582cd1166 0x13d41bd807b0b92 0x2bc18787f7042a 0x856153892b1192) (w 0x95c1a983a50821 0x8044d842a784a6 0x4241bc8ce0861f 0x33ec40a893119b2)) (q (w 0x5344d8841f040e 0x24741878831078e 0x214431b863d1256 0x1641fb88b302d2) (w 0x232410a88dd07f2 0x19643298654861f 0x24ac492861b097e 0xc3c49986370c76)))) (q (q (q (w 0x85446e83f900b2 0x85454588dc861f 0x20423087f686f7 0x1640b4885100f6) (w 0xdec10a88dd07f2 0x2b8c21b8abe874b 0x18f4492891d08e2 0x53447d88310c76)) (q (w 0x5a4428814b02ba 0x150c2a38a0c87df 0x29ac4ee441f88e2 0x24cc1f2858688c3) (w 0x165c4e1854d1062 0x118421684a10956 0x21440d6893f0f02 0x118621f80af02d2))) (q (q (w 0x151c418861b1809 0x2c245a586e11266 0x1c4c504846108c6 0x18f448e863b124a) (w 0x5a442883ef035a 0x11861fc8059015e 0x107c537805d1cad 0x247421f846111f6)) (q (w 0x1e0431d863d124a 0xe941f781ad127e 0x164187890706f6 0x2bc10a88dd07f2) (w 0x856464816910a2 0x29ac4fb8b1114f9 0x58c209430f8976 0xdee02a807882c7))))) (q (q (q (q (w 0x2ee21d2c4711a3d 0xfd410a43ef8912 0x11860fb8ca0883f 0x13d668c82691345) (w 0x31a22e4c4711275 0xa242c345e786e6 0x80c06546079a32 0x150c53185448ca7)) (q (w 0x24040e6880e8d37 0x72c09646e19096 0x37344068847025b 0x104c4e287508e43) (w 0x1e7628384f08ed7 0x32ec42347b58d6e 0x2a9c23a85b2937f 0x34c43f849c59872))) (q (q (w 0x25a2506c8d71096 0x1224253496980f6 0x18dc48244898952 0x382432f8750943f) (w 0x28244fc83a9145f 0x26240ae87130e92 0x22744cb4a418a9a 0x2d5426f8a5794d6)) (q (w 0x15bc31f4a5b887e 0xe662f783988adf 0x17be21684dd17a1 0x285231fc5eb0cb5) (w 0xe4c2104a639cce 0x70c3f44a8b85f2 0x1f763ee88251082 0x33a547c42f17f5)))) (q (q (q (w 0x12e400f40cf870e 0x4b6094812c803f 0x2a2a54cc28318d5 0x7ac0c842038406) (w 0x2a2e1028cf48323 0x1caa2f3c1cb0bcd 0x714732472b8426 0x16de2db8794957f)) (q (w 0x1b523cac00514c5 0x7dc7384a638c4e 0x29e0ea80a695e3 0x11a330c5bb0cc1) (w 0xb5c0b140478d4a 0xe3400441638102 0x29fc41e4af58726 0x2c664be8bce94ff))) (q (q (w 0x2cf649d899d0949 0x20a25a7c2010b45 0xf7c2b24b6782a6 0x2dd66638d9c8acb) (w 0x157c2a189d31045 0x3052296c52d0a8e 0x19c24e9c05d00c2 0x36f4406435d86ba)) (q (w 0x38a44c54b819b06 0x15c0d2498b8782 0x67a02bc18302fe 0xe0446542ad855a) (w 0x225c4204b89900e 0x2e7e422883f10aa 0x2ee62768cbd0ce5 0x214a5ddc05d0305))))))) (q (q (q (q (q (q (w 0x3d44504a7f94fe 0x236c1ba892c81eb 0x1bb40d64bd19162 0x342c1578b4097af) (w 0x2f661ba8bfe9683 0x210442782e50fbd 0x4446ed4b9f973e 0x2f8e0fb84e497b7)) (q (w 0x286c41183cd1199 0x15e02b819e9437 0x37f2513c3c1144d 0x7dc57b4bfb880e) (w 0x167a062c0c7018a 0x2a3c4bb801f03ea 0x23820fac5df097e 0x2a3e2a3854d14fa))) (q (q (w 0x235a602c4050ac5 0x24ca604c8db0c6a 0xeac1d683c10622 0x234c0ed87ee981f) (w 0x158a27fc4ff1052 0xbac31f4c2187f2 0x38c10f86728c7f 0x11dc28c85411816)) (q (w 0x11de4bc84e91392 0x7be01b81ef0281 0xe9c02882930e55 0xe044294c458752) (w 0x48c5274c558ffe 0xa76224829c949f 0x10d4535889d0b69 0x2e1c5318430913b)))) (q (q (q (w 0x31a61fc872094c7 0x2692635c4c70b4d 0xdc61449a5890e 0x321664a8e1a98df) (w 0x1294253848b1555 0x18f44254c9b8302 0x1645dc809c9943 0x27725dcc5af1942)) (q (w 0x329e28284e70302 0x162522c3111489 0x33161ff8cb78c6e 0x32ca653cca716a9) (w 0x29fa659c83f079a 0x185c52a4cd387ea 0x295632d86590ba6 0x1e9466cc1bf1361))) (q (q (w 0x213c66983f51082 0x20f4522883f0c6a 0x215455688450a8e 0x329c425857b1036) (w 0x21444ef8a5f10a6 0x1e96653884b135e 0x125c245860d1955 0x329c2d8850b0862)) (q (w 0xe2e1c586b68917 0x27046558a99107d 0x1d5c3a389cb13f2 0xe0c2088c730eaa) (w 0x38441b386b706d6 0x2ab4422848b0716 0x1e9465385b110a2 0x206c1fb8841079a))))) (q (q (q (q (w 0xd9e4ef88550af6 0xd9c1c5c635109d 0x212a1b3cca71096 0x337e6538cd38716) (w 0x3386425863d1365 0x26c466f4cfb994e 0x345e31e8e5a99bf 0x1f0a68fcca71096)) (q (w 0x2a243a387551422 0x6fc68f883f0d6a 0x210424583cd19be 0x1e941b3883d19f6) (w 0x2154556884510a2 0xd9e2bd881b13be 0xa3c3458cc10415 0x1644d983ff190a))) (q (q (w 0x329c2bd884b0c7a 0x326a245c59d06ce 0x122c2d788391772 0x122e4d88367194e) (w 0x151c4b08cb30d89 0x185c2bd881b10aa 0x277c653848b1572 0xf1c720459d8b3a)) (q (w 0x16743e68d1f107e 0x215455688450a8e 0xd9c4ef857b1036 0x2b2c70f459d9362) (w 0x122c2ce850b0862 0xd9c076848b994e 0x1e9631a8e268b3b 0x23d4415881d1095)))) (q (q (q (w 0x18f41658058903b 0x276c0df81b5103a 0x129c68c846300f6 0x151c25f8875158e) (w 0x28b42b385790afa 0x213c4fd8bc0836b 0x207431a882f11f2 0x2d942b3857d0a8e)) (q (w 0x1ec2508463127a 0x28b44ef84b9094e 0x6fc4ed41b5836a 0x31aa0dac1b5103b) (w 0x29d449349fb8aea 0x21aa516c8d9115e 0xcf40a04a7586ea 0x1ad4411433d828e))) (q (q (w 0x1ad666388bd029e 0x6aa1bdc37b0191 0x18a45464bb99ca2 0x2b7e3438ade98d7) (w 0x3216405837311a1 0x326e45181cf0fc9 0x20ba653cd57114d 0x1b5a659c84f038a)) (q (w 0x215c4ee84a700c2 0x20841fb8824998f 0x372266fc3790702 0xa742ca433f867e) (w 0x1e0420984110b2e 0x1c4c49f870b0eaa 0x337c3fe429d877e 0x33ee32e8bf899bf)))))) (q (q (q (q (q (w 0x9762188a6b04b9 0x1c9c56f833b0b11 0x15fc3924adf9a16 0x20340ef88088e4b) (w 0x75c4144d1f8ffa 0x34f61ff88b89a63 0x1aba6a4c97f1292 0x1e2c3e385990c8e)) (q (w 0x16446f88931a92 0x30444704d4d8c6e 0x1b243578d4d0956 0x35243c587c70b32) (w 0x4b444988df0a56 0x202445181090b1e 0x6c02580029823 0x6ac0688357193a))) (q (q (w 0x25fc38287451332 0x19dc63386ad0f8e 0x166425589a311c2 0x4b42958863119e) (w 0x34f2001c1090b1e 0x3460848745193a 0xc743f48b51091d 0xc46d898308e2)) (q (w 0x1abc25585470ba6 0x1e2c3e385990b2a 0xad460888d101a2 0x224c45188df0a56) (w 0xe404858f025a 0x23844d1864711b5 0x1d3c35786770ba6 0x346255852b0f8e)))) (q (q (q (w 0x20c323c44d0a01 0x4c409783570036 0x1c143a289990356 0x165424080d112fe) (w 0x218c46788d50b32 0x4242c7812d0a56 0x266416083568107 0x20c3c5897f0e8a)) (q (w 0x2024084800300b2 0xe44988a311be 0x2192041c4070ac5 0xeaa068c1110232) (w 0x13d4180412d96ae 0x26c02c43019a32 0xac63b88d70c7a 0x38d455640298052))) (q (q (w 0x21940718ad28057 0x260e0148b9d00ba 0x2d5e25f84b715b1 0xb2c12e87cf0559) (w 0x237c34386890d16 0x2d5c469820d0e9e 0xab604986751012 0x12b425780a709b5)) (q (w 0x282438589c31a06 0x6c438a87010e26 0x26c446940a782ba 0xab4412820b014e) (w 0x235432e80930fd2 0x1c544ab8809019a 0x234445c815d0362 0x164420807b1306))))) (q (q (q (q (w 0x228c68b863d1812 0x302c06e811f0ce2 0x235c082811d01a2 0x1464014886509da) (w 0x29e014886509da 0x219405380e31565 0x235c6fe8029012e 0x29e5a08ade8053)) (q (w 0x213a06ec26f1a6d 0x47e46d87f5039e 0x8c2156cc9b1079 0x1f742b18577037e) (w 0xb2e23a8b448463 0x268a345c6d7087e 0x44c0de47018b0e 0x15b44ba4113811a))) (q (q (w 0x10b43d484e30e12 0x1c260ae853689c7 0x1f3e49083cd1055 0x25065ff89411291) (w 0x23d236ec0270db9 0x12324d1c84b14ce 0x125c0d0448d94d6 0x224203ac0750566)) (q (w 0x19c30942b388ea 0x38c54b406788ea 0x116c391449781ce 0x2a9c21f89dd00ba) (w 0x11b44cb445b88e2 0x1c8e28a897b0a0e 0xc1a448ca01074d 0xff450d4307845a)))) (q (q (q (w 0x173413685f69403 0x20b4345882a8bef 0x313c08c86330c6a 0x18dc31a881f1056) (w 0x18dc201881e95bf 0x1d145148c9c96af 0x208c18886630f66 0x16a45ab882107fe)) (q (w 0x197456f826319be 0x190431b881f1066 0x20cc33b86351056 0xcd452c8670903f) (w 0x59c04481bc94b3 0x26ee4dd8bfe95bf 0x22225abc2730759 0x2e7661c8c41005a))) (q (q (w 0x331a608c4890861 0x2b5c5354c67887e 0xd7435b4ad798ce 0xd7626f86890a32) (w 0x11d42da8c9b8862 0x19646df828a99bf 0x33cc235861d1a3a 0x7ac56f4d03896a)) (q (w 0x304621f8c109a6f 0x3a69ecb5509be 0x33c26a4c3dd07c2 0x35360d781ab00fe) (w 0x169a6abc1ff19ed 0x852198c5a30662 0xe946c7421587fe 0x5a60b488509afb))))))))) (q (q (q (q (q (q (q (q (w 0x36361ec86290da9 0x24945e1cbc31239 0x130c6c7c63b0c7a 0x367644d86371256) (w 0x247431d86091249 0x3982304c89b0c7a 0x36ce0f283810a56 0x153447d8be912e9)) (q (w 0x353a5f4c9330b2e 0x1e2c3ae83a106d6 0x24c40678bf717d2 0x249448e86091b66) (w 0x79444d863b0c7a 0x1fdc20f88dd102a 0x1826316892b1b3a 0x12fc44d863d1785))) (q (q (w 0x226c73a8609120e 0x38ca304c89b1aa6 0xb5c49587f709a2 0x107c46e889b05b2) (w 0x28a46c342d98c12 0x23241fe88b306ea 0x7c44288081157e 0x24c420f88dd1362)) (q (w 0x18f448e81f505b2 0x209c418863b124a 0x18dc4958a8b0fee 0x5220f8c6091136) (w 0xf340b141f5832e 0x256c60a88310296 0xc3c49984710976 0x107c46e80af1136)))) (q (q (q (w 0x58a16ccd9d0fee 0x30541e083cd8296 0xc3c23884bb1266 0x237405782d91192) (w 0x226c6ce87f7083e 0xb662f2889b1cea 0x186c68c8b8f0601 0x18f46cf891c8603)) (q (w 0xb662f2889b05b2 0x52304cd8f1135 0xcbc1e580d502b6 0x104c0d781ad0156) (w 0x25fc37c89f90742 0x165c3c587830eba 0x5604082d70a9a 0xee41ed8d9702c5))) (q (q (w 0x20c400a89330b0e 0x182425584bb1386 0xb6447d86371256 0x36743fb80810bca) (w 0x226c48988ed10f6 0x23740f880af120e 0x2be10a8169083e 0x2a9a06ac52b0965)) (q (w 0x1cbc3d0416988ea 0x6220f8c27d0c32 0x14d414b804900d6 0x1d24504818b0756) (w 0x81c2d140498e16 0x110404d84a880d7 0x97a10ac4710313 0x11fc0f8425f84d2))))) (q (q (q (q (w 0x289c29a829900a6 0x7c660187551396 0x2092134c2070b4d 0x345c407427d82a6) (w 0xb6631e8802852f 0x2024449823117fd 0xfe42038a93051e 0x201c3ae863d00b2)) (q (w 0x20242a383b08463 0x18f402c83f91526 0x203c40c82310fae 0x49a118c297100e) (w 0xcc433880e50366 0xcc62748ad3174e 0xf1c4b08e410f99 0x2ae42bd86170ffa))) (q (q (w 0x202c2a38297100e 0x2a4c33a8331097e 0x20641188677015e 0x22744004297902e) (w 0xa5c2168331896e 0x19dc05784bf10ae 0x8c640b88190462 0x203a14bc42d1139)) (q (w 0x8c611883b1935e 0xcc6216833117f1 0x1ffc579814f1285 0x6fc20e81b31012) (w 0x146435b836b020a 0x26c454985050a16 0xbbc558820a829f 0x2cd425280b905b2)))) (q (q (q (w 0x1ff40a784311ca6 0xcc4727857b1016 0x2a4c4d884bf10ae 0x2e640c880f0462) (w 0x2e40a7c4bf18cd 0x2e40da8cb08173 0x6cc2ba8a928367 0x16205cc14f0172)) (q (w 0x18dc408880f0d16 0x200a0a7c6330c6a 0x204c20381b38c6e 0xc4414642318172) (w 0x135440285a91016 0x27245f98247042a 0x53c408880f00b2 0x204c31986350c6e))) (q (q (w 0x8c43ff80b9051b 0x91a118c807015e 0x204440780590b5a 0x18cc31a8637029e) (w 0x53e11880b91026 0x8c61e08b4917fd 0x2e440983ff0365 0x18142e640b9829e)) (q (w 0x193c307414f8caa 0x324145814f0b8e 0x34bc57b824b0802 0x2442528bed080a) (w 0x130c58a8327147e 0x204c4078811029f 0x200c31b863d0c76 0x31dc05741b3880e)))))) (q (q (q (q (q (w 0x15242a58738848f 0x10c421a8b1485b3 0x6cc68f433192fa 0x6fc18a8d7f0816) (w 0x306c05741b3901a 0xf6e4f780ae878f 0x129220fc1090171 0x19cc05744b7897e)) (q (w 0x10b422b848c8b0f 0x19645d18c968bcb 0x186666b80ae8c13 0x20f2316cacb0cb1) (w 0xe3c5f7464f87f6 0x2ba1c7c38719fa 0x2de46674673934e 0x2acc05746f9837e))) (q (q (w 0x1e8667a87dc8e5f 0x17f650489f90bf9 0x202231fc63f00b1 0x98441741b38366) (w 0x24bc40988f91162 0x2ec40a14261909e 0x8b460b80fd08ba 0x1f7c0e587da8fef)) (q (w 0x7840e787fe8fb7 0xf041d447db8fb6 0xdb462247fd82ba 0x2ba12bc2570622) (w 0x13a40574803940e 0x1a3e34780ae89d3 0x2ba337c66f015d 0x16b405746718ce2)))) (q (q (q (w 0x1a7e32e869e8b5b 0x16ca40ac991015d 0x19a405745b38cba 0x13c632e84f08cd3) (w 0x2ba343c687015d 0x137c057468d8d1a 0x13be27780ae89bf 0xc8a276c4ed015d)) (q (w 0x1a2405743238cba 0xc7e18f80ae8d13 0x16c2418caa5015d 0x26b405745b18cba) (w 0x21ee32e8b6890a3 0x2ba44dc65d1729 0x175c057489d9766 0x20e641c80ae8baf))) (q (q (w 0x2ba08ac115015d 0x2f94057435f86be 0x14e629c80ae9167 0x17ca19cc339015d) (w 0x316c05745f38cba 0x237632e8c0c9193 0xc12476cb99015d 0x1a8c05743058cba)) (q (w 0x23ee5d380ae8d47 0x2d0a483cc65015d 0x19745af49138cba 0x249664780ae923b) (w 0x1a72336c66d015d 0x3064057469d8cba 0x24c656980ae9257 0x2ba499ccd5015d))))) (q (q (q (q (w 0x1c9c05749439a16 0x256e5ad80ae8e4f 0x2ba44fc89f015d 0x355405740ed81da) (w 0x98e32e826292c3 0x33b24c8caed015d 0x223c05749a78cba 0x26b632e8dd6911f)) (q (w 0x2ba2b7c65d0add 0x25bc057421d843a 0x26be71c80ae92df 0x2ba4bcc979015d) (w 0x390405749c996ba 0x24de49b80ae93df 0x2ba350c65d0d41 0x19743da43b38766))) (q (q (w 0x281e52d80ae8f6b 0x1e724e2c65d1389 0x2d04057479d8cba 0x16262c480ae94b7) (w 0x2ba23bc477015d 0x197460745658aca 0xd9e32e8366954b 0x2ba32ec98b015d)) (q (w 0x1c94057498b95ae 0x260e4c180ae8e4b 0x2ba52cca59015d 0x34f40574ab199be) (w 0x29e05380ae9567 0x2ba1aec35d015d 0x138c057496d92da 0xa601480ae89c7)))) (q (q (q (w 0x2ba55fcdd3015d 0x35940574ad39936 0x2b5e6a187e8815f 0x231a015c02b1a41) (w 0x7940f14aed9302 0x2bce6e2890883c7 0x131257bc3751b85 0x189c07844c58f4e)) (q (w 0x1b02078c6d50da6 0x23da313c3a714ba 0x60c0d047a79a6a 0x18cc4584a5d81be) (w 0x27c40d84b15915e 0x20b40e3884c93e3 0xf946918384966b 0x2d0e1fd88a29683))) (q (q (w 0x71c3274b49907a 0x2d763b787e496b7 0x19dc5b689a50d81 0x1a60348420934b) (w 0x74c40288a3072e 0x4d44ca4b5f839a 0x124c5a0843116d3 0x175c05486d50842)) (q (w 0x1a7a2b2c3e50aca 0x1b4c1c68b410a1e 0xf942b28b5f00d2 0x228c41088050fca) (w 0x39240e381cd03a2 0x6fc41e8d611152 0x1f942bf897c8acb 0x22a40e381d11042))))))) (q (q (q (q (q (q (w 0x1a7e0df89db107a 0x26dc28b80e10205 0x277c2ba845508ba 0x26522bac1171cbe) (w 0x77c5a14b5f822e 0x22a45af8b871042 0x15d60df869f0aea 0x277c41081d91151)) (q (w 0x7945a4469f970e 0x133441e4b5f839a 0x20840ea81c10fca 0x1a7c5af88a90afa) (w 0x2d74454469f900a 0x2de60ef81db16bb 0x193c0e381c316b9 0x1a7c5aecb791146))) (q (q (w 0x7440f38b4896f3 0x2de4410857d1152 0x2b7c4c2885c9693 0x2b7e01e811717c6) (w 0x6f4061806d017d 0x2b7e56f8b86971f 0x2a403885750ca5 0xf94034838d070a)) (q (w 0xf456f8e491146 0x2e1c2be8b490fca 0x6fc34f8b791042 0x1c42b286528aeb) (w 0x2d041c280a90276 0x228c1f28069071a 0x1dbc2ba81bf1c92 0xcb43b0885c8acb)))) (q (q (q (w 0x2c60588089011a 0xc0c0a3469f975a 0x59c05f840716fe 0xfec07f84c90d3e) (w 0x2c7c132813e8607 0x6441f383e9017e 0x2c40608303034a 0xcb40c781ee8323)) (q (w 0x64403680bf037a 0x2fc0f740b18162 0x2e3c036832d031e 0x502058c0b10186) (w 0x23405f885d01f2 0x2c7a058c0b10112 0xec1968d591aba 0x6fc2b280b1006e))) (q (q (w 0x2d7441040b18aea 0x7cc45440b18162 0x20840e081d9107a 0x22a20c8c0b1100a) (w 0xfec45181e514f6 0x7060c880b1100a 0x20f40e684451151 0x2c440281910382)) (q (w 0x6fc12240b1837e 0x64605887e50aea 0x397c45441c187f6 0x6440e088a303ce) (w 0x22a20c8c0b10fca 0x201441e81c19bc2 0x20840ea81c303ba 0x15d405887e50322))))) (q (q (q (q (w 0x6465ad88a88163 0x20820ecc6371c59 0x6fc67a41918322 0x6440e187e503bb) (w 0x6461fd883d1042 0xac6908e011919 0x71441e81d7100a 0x76c3f281bf0162)) (q (w 0x64445181df1152 0x7d42d0402b9042 0x7160df81488323 0x2a45c78e491145) (w 0x6440e280fd031e 0xac0df80c30192 0x228c0898e488323 0x63c07c842110ba))) (q (q (w 0xac03681bf032a 0x2f605e81bf0292 0x6fc05e8d6b098d 0x6fc5d640bd8056) (w 0x59c05f8146832b 0x2a44518e49032a 0x30468381c501fa 0xac0df8191017a)) (q (w 0x224046885c817b 0x38c013885c811b 0x3e45c5419180ba 0x2f605e802b038a) (w 0x3a607580e90ce1 0x3e40c7811310b9 0x1b40df80bf0282 0x65c38840eb8056)))) (q (q (q (w 0x44442e411381fe 0x44c0a0806d0232 0x3ac72481bf0056 0xac03883851146) (w 0xaa41f640eb817a 0x304200806f1bc6 0x392405f808902ce 0x2c40df840b03ba)) (q (w 0x2f409a80eb0056 0x3040c8819a80df 0xe341c980a916f6 0x22609a802b037e) (w 0x228a058ccf71c91 0x3ac05e808900de 0x3ac4be80c280df 0x6fc037814101fe))) (q (q (w 0x23405840898056 0x1bc0a080f90112 0x302044c02b037e 0x22445180a91ac6) (w 0x6fc03780eb067a 0x17403a8192811b 0x304046885d00be 0xe140548b7b0196)) (q (w 0x3e404488a30726 0x1bc0a0833d01fe 0xac0df80bd01d6 0x217402f807480df) (w 0x66c07f80f90862 0x2ce203ac02b037e 0x2dec4518e490cb2 0x1d60158075055e)))))) (q (q (q (q (q (w 0xf7445180911c91 0x1d458f80fd1bc6 0xb4c42e40758056 0xdc01e807500ba) (w 0x2b405a80b70076 0x1d60158d0700de 0x228c724832d1759 0xdc01581bf16f6)) (q (w 0x77403a806f0076 0x4cc67480be8113 0xac0df832d037a 0x22403a806f006e) (w 0x228c09c8068811b 0x6fc0ee808d1c92 0x1462058c06f0112 0x66c05880b5860a))) (q (q (w 0x2de0df80890056 0x25b4218897d0f75 0x1bc01e8075016e 0xe140a140758162) (w 0xac0df807500e2 0x7740468e491146 0x2a421040758162 0xac0df80fd0276)) (q (w 0x2ec1c284208153 0x2a403a81a500e2 0x2240468e491146 0xac0df806f03ba) (w 0x1f940df827880df 0x79c0e0407580de 0x1f9403a88a3055a 0x11744db407580de)))) (q (q (q (w 0x79c454857b153a 0xac0df88a3055a 0x22603a806f0fca 0x23645481d10c9d) (w 0x1bc0158c5d0fca 0x23203ac08900ea 0x1f94044807504d2 0x26542bd407580de)) (q (w 0x22a408b85a30b4e 0x6fc1fd88a303ce 0x22603787e50056 0x6642bd8b6900d1) (w 0x1d40df85a30b4e 0x20f40e888a9055a 0xac03787e50112 0x20f40f08b428057))) (q (q (w 0xac40287e50392 0x2d7c454406983ba 0xae015880500d2 0xac451889317fd) (w 0x80462f8b4e80d3 0xffc31e888680df 0x24ea03acc67115a 0x1d5403d89cb19ce)) (q (w 0x1d445080691cc6 0x229c2d381ed107a 0x15ec2b488b70972 0x228c01585470afa) (w 0x1ea465340699126 0x1d60a5807b07fe 0x24fc51481ab144a 0x16472188ad0eaa))))) (q (q (q (q (w 0x20f431b82e50c6a 0x224c0f688b1162a 0x2d3c2d18a931146 0x2266ab87e50056) (w 0x15ec03484b91c55 0x31742d140698112 0x2360f680898b4e 0x2a645686351161)) (q (w 0x289a058c57d1525 0x54445082d10c2e 0x221c03483ff186a 0x2a4c2a3857b0c7a) (w 0x7ec45180b1116e 0x2a4456802b0402 0x1a2058c0a908fa 0x169c56c81fb003e))) (q (q (w 0xee4303401f8162 0x2ee25f801e816f 0x28a40d780750355 0x2c4046883d0056) (w 0x22c431b8887162a 0x1b0203ac93f0176 0x2c61e08c030c8a 0xdac4508bdd15f9)) (q (w 0xb94209841507fe 0x8040fd88a300d2 0x7c04487e50302 0x221c03a87551aae) (w 0xac05d88b10c6e 0x1d5c4fc86c0803f 0x2ee0fd808880eb 0x7ec2d1406980d2)))) (q (q (q (w 0x24cc30c8654817b 0x96205fc9f70c52 0x29ac5cd40c38552 0x18a408a80bf0daa) (w 0x33c0618912817f 0x2b3c57740eb817e 0x2e8c2b78d010862 0x244c07582a90c52)) (q (w 0x1a7205fc0bf019e 0x13fa075c22f07b2 0xaa41f486290556 0x44e0df8cc307c6) (w 0x1822099c1bf1985 0x546314813985ea 0x31445d081bb094d 0x29ac55c85630caa))) (q (q (w 0x18244c5868d05ee 0x54431489130da2 0x38b2089c1130266 0x33c08941338c76) (w 0x4ce09988d882cf 0x8ac65282e90061 0x33c1f489128063 0x33c63d8dee8323)) (q (w 0x6661748058832b 0x6560c8898b0329 0x29ac31e8a7511ad 0x18f448f41c19006) (w 0x16440181c1038b 0x65430382e91aea 0x33c0b3822b045e 0x64436886750e4a)))))))) (q (q (q (q (q (q (q (w 0xfa409c862907d2 0xf8c0a841398c52 0x646174834682a3 0x31f40caccc91cb5) (w 0xffc6db41c19186 0x70431e80591932 0x33c60041c18b62 0x75e314863d00b2)) (q (w 0x1f0c1ba80cf123d 0xefc54487470eaa 0x75c6d8882b11ae 0x2fc0a8813902ce) (w 0x1c640b041c18382 0x76e13e88d083af 0x1c0436a84cb0c21 0x177c5ac8d330b66))) (q (q (w 0x22fa018c6290062 0x1b3c2a387870b2e 0x255c4dc86ab0cea 0x22e420887590eb6) (w 0x195c2e988cb01ea 0x165c5b388f283c3 0x1d6c3a389b91512 0x54c68741ed8eaa)) (q (w 0x58446888250b2e 0x23f20b0c1ed0822 0x76c694837502a6 0x165c3c586ef1512) (w 0x1e1c1a481610e32 0x2e6c25581e10a8e 0x3ac48983b90552 0x70405f81390062)))) (q (q (q (w 0xd24314816702a2 0x3ae39986aa8063 0x70401889a715dd 0xdd40754031817e) (w 0x101c34689c881d7 0x54e1a38a6b0b2e 0x20cc47e892715e6 0x192c0a941618956)) (q (w 0x58407588d111b2 0x54409c8167017e 0x196425586570ba6 0x96430482a51006) (w 0x234a0a9c0310c52 0x174c0a9890901d6 0x5440b386290cae 0x262c55c4153819e))) (q (q (w 0x1844492849102c3 0x1b4428585850062 0x54c15486d5017e 0x3aa0a9c1390c52) (w 0x1b5446582a91666 0x7060b386291b1a 0x231407581911665 0x3ac49341919196)) (q (w 0xffc32a85d3068e 0x1b4428585850922 0x2fc314819107b2 0x54c0e0813902ce) (w 0x32e44c880c282cf 0x38842c2868d0a0a 0x4e405f81c102ce 0x582061c1530062))))) (q (q (q (q (w 0xf6436a8611192e 0x2fc31480c31172 0x54c01881510272 0x262c12c40c3819e) (w 0x30c33a8c2b0552 0x6d4061c0cf0062 0x54463589de82a3 0x54606184bf0186)) (q (w 0x54436a82a90c59 0xc4061862910a2 0x2b2c54681b48187 0x1b54368850b13be) (w 0x54631480c30772 0x1b442858df90b09 0x1b5405f81510c22 0x30c1dc89250272))) (q (q (w 0xc44c580310c52 0xd5400e83528063 0x2fe31c88ac803b 0x6fc5c3803d09c9) (w 0x32a061c7210ac6 0x2eaa09cc2f700e2 0x298c26486830bca 0xf941c382ff0c0e)) (q (w 0xe341c9800e82a3 0x66c07181538286 0x544667807701f2 0x30c1c383e50226) (w 0x6fc2bf85730b02 0xf432940c38016 0x54617f84c90862 0x54408880fb02a5)))) (q (q (q (w 0x586005807902a7 0x2e020b3c2ff141d 0x6fc6bc816702c2 0x30c1e983870226) (w 0x211c0a98d8282c3 0x44c0b3807902c2 0x30c1e98d79070e 0x522061c1bf0016)) (q (w 0x58657a8153806e 0x6461c683930019 0x10840a483df1bbd 0x14340b087530322) (w 0x54401e837a82c3 0x360c0b084c90862 0x59c17f80c3108e 0xe1c08981bf1af2))) (q (q (w 0x9bc0a4416187a6 0xf7c32b800d0383 0x64421086cd1426 0x21b40e3878883b7) (w 0x359c0138c9083c3 0x1e40f0803702a2 0x44c0b08b8103b6 0x35e41c382ff02ce)) (q (w 0x1e606181bf07a6 0x16457a863b0f1d 0xbfc1fc86070842 0x21b40e8801082a3) (w 0x2417d842082c3 0x66c07e816115ea 0x6fc0c1815100ee 0xf942c085730186)))))) (q (q (q (q (q (w 0xe1c089807907ea 0x59e14b843082a3 0x1e42c0857f02a2 0x115c44d866e82a3) (w 0x1a0c5d586c70b5e 0x15fc21884c90c12 0x1be4061835b0b02 0xfd42b982ff0c0e)) (q (w 0x7b603c83e5199e 0x9c230415182a2 0x3240cb806d1bce 0x1e406181bf0db2) (w 0x7be2b18721007a 0x3f40a48d3f1959 0xbc417e805918ea 0xf409c81d303de))) (q (q (w 0x6fc03c85630e42 0x50408c886c83df 0x2eea0fac19700da 0xcf40cd81191abe) (w 0xbf435883e701fa 0x15cc0fa86d915e2 0x6fc390803d0272 0x10c42b184c903de)) (q (w 0x1e42bf85810186 0x166c064413982a2 0x305c6a08cac82a3 0x5441788c9f00b2) (w 0x158c39084c9007a 0x4e421880c3037e 0xf603c857f0b02 0x1fdc01c84591429)))) (q (q (q (w 0xbfc4af838d182e 0x1d4a01cc43105de 0xe40ed842115ea 0xe1c1f281ed0226) (w 0x30c0df8139007a 0xe603c85810afe 0x18d4425843b1135 0xe4076884f0862)) (q (w 0xf62c085730afe 0x241403cc3f9196d 0x15f401c87210187 0x27ec5c04113834e) (w 0x4e60d381bf1592 0x44e09c81cd0225 0xe408986371025 0x15f439083f900b2))) (q (q (w 0x78a01cc1a70272 0x1c840d988d30662 0x44e2c0857f0afa 0x15f401c83fb0079) (w 0x4e608e8a70807b 0x1c8408983310629 0x15f42bf8581007a 0x44e0f28d30807b)) (q (w 0x6cc089887111a5 0x75426687e88227 0x3844412880913be 0x34920a8c03d0226) (w 0x3844089815103e6 0x76e1fd8151807a 0x76c1b38e231591 0x76e01e8039037e))))) (q (q (q (q (w 0xfec0f1cd83108d 0x54401c803d03b6 0x13fc1fd8d788073 0x1dbc01c403d903a) (w 0x71c0614039807a 0x54603c882e807b 0x1e4427403d807a 0x235c0ef882a83b7)) (q (w 0x39449841df9202 0x22ba0f6c339078e 0xecc48340bf817e 0x2fa0f7c1ed078e) (w 0x23ec49b885d16a6 0xf1c18f84e9156a 0x23ec47641f383da 0x7ca0fac1ed02f2))) (q (q (w 0x7be0f781f51072 0x21740f9c0e31261 0x25e42a0806511f6 0x2f3441e41f589d2) (w 0x21745da81770956 0x22a454b84970296 0x14e45aa8aad0b5e 0x151c0f784e90056)) (q (w 0x24c408288fb03ea 0x321414a88fe83df 0x24220fac8d1184e 0xdd420842459a56) (w 0x286c55788e084b3 0x9f63e6823084f3 0x3342154c9e51899 0x41c0db42ad8c7a)))) (q (q (q (w 0x1ed2083c07b020a 0x37f442541b786d6 0x1ada17bc0e7013a 0x214c22d8361134e) (w 0x12ac3ef8a4f1b66 0x21043a9806113ba 0x27417b802700b2 0xc6217ec3f701ce)) (q (w 0xbf42d9430397fa 0x293c6d988530606 0x1d4c03089dd0956 0xfdc42082f7004e) (w 0x39c04e80590fbe 0x2e7c1b0872685fb 0xbf427483fd140e 0x293c2558db310a6))) (q (q (w 0x21040f382f713ba 0x1d4c03087df07ee 0x39c013809d00b2 0xa5c2458cb085ef) (w 0x39c734875301da 0x226c23984a085fb 0x1d4c289818105fa 0x32d217ec0e71cd2)) (q (w 0xbf617e85051526 0xc0e56283631389 0x315406a43058116 0xbdc18140d590a6) (w 0x210442780d5060a 0xfdc3908847149e 0x10b426f85070236 0x39c734875305fa))))))) (q (q (q (w 0xc0e4e6859681ab 0x12ac0ce881b0a9e 0x129c231805b00ca 0x135417b820d0952) (w 0x39c73487530a26 0xfdc17e8721108e 0x211428285090236 0x130c733430589ba)) (q (w 0x39a43a98513060a 0x286206ac0d501ce 0x1d4c06a8a5708ea 0xc1628980e71cd2) (w 0xbf442382f70951 0x128a17bc513060a 0xbdc17ec08b12fa 0x144c3a980d5060a))) (q (q (w 0x332a06ac0e71cd2 0x12a4045848f0dae 0x24f217bce6901ce 0x227c5194305932e) (w 0x100c734894d060a 0x28ca182c99705ee 0xc1444d893d08b6 0x39a44cb8403013e)) (q (w 0x29f4500430585ee 0x20b44e18a34862b 0x26aa18fc34711ee 0x28dc2cb88d3062a) (w 0x134c0ce831f14fa 0x24fc3c083f7041a 0x18ac4ab035e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5030619471559233034823523358998559),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1393932703973667667987760962823637930990624785),(14,767611684168065468537604784168),(15,123707273224246),(20,8671005648120498241600),(21,12214255649),(24,139104395567159),(28,9335065932719696273441),(30,8855446067810457100319),(31,239478555724302879372056982676053456799775627191435274),(33,70427603630808318149271692),(35,1035928528602734689),(36,567608602161276513951392656056229189337105),(43,4462669911486872350414054800654482),(44,1425454),(51,129758144364683),(52,1117016414861107254),(53,123709823656089),(55,15101075613),(58,1445724207648178236),(60,1581169),(65,1008911881392488481),(66,122406174417886809864421391),(67,163421989087055435124835434502),(68,15100805277),(70,15100797085),(76,127007552954503),(78,96217066496030),(83,139104932823154),(84,131956831862838),(87,136901345615986),(88,940931148534666677368243314720),(89,1080964526017429616),(90,121506437972083),(91,1139543212647907389),(92,15100739608),(93,15100780697),(94,123709823361177),(95,128658296979510),(97,131956429299808),(98,515043206896254627164032450700),(103,16980582641),(104,864775251229229120),(106,950360137293553694),(108,282270278373146871828672757766),(110,128102769434758),(111,8117414157133615882380),(116,134150821666930),(117,36574286156377732552253472),(118,131951999467550),(120,9335137989766931775669),(121,2398324453952576544793),(122,9150449853955188408377),(129,64078972100324597892792456),(131,157240565883023),(137,1008911880117485601),(138,1139540462795399282),(143,8855301933380123099169),(146,8855419042361449373723),(150,37783211921946417352228890),(153,128655746654272),(156,1008893737839968352),(158,130307833176253),(167,4888642616120402971246338002583697),(168,131954348621852),(169,6789122479188067098759),(175,122407096840672632358789126),(176,67705232996282978609143839),(177,19647258389713345988214801),(179,132505379897483),(180,129208119574667),(186,10403102867),(190,2398346975798534291481),(191,981886983952629915),(192,15101231313),(195,126035128903319903525101618),(196,13557424263),(198,76473561115163589048770715),(200,869296444452053131),(201,116562259968150),(202,15705358523),(204,132503030833198),(217,1008911879848075288),(218,139103657795805),(219,9187460449434399039545),(220,614088687900872197106937569428),(224,8597011493599558443156),(226,136354877866031),(235,6490985159134950370192605347315744),(236,1302641),(237,131954348638238),(238,15100682273),(239,8486511185786510819361),(240,67705601940171652054917151),(241,8264852999535111446558),(244,2454431560583041301546289728946210),(246,1017933924792713330),(247,120408737988662),(248,1393949039022681677936019624959045249339228186),(249,120406926319730),(250,41875103907933364570541759968548675606),(254,66498041368780108440174737),(257,869298093518168209),(260,123708548587665),(263,80273610948643),(264,10847144907794660253702),(266,129207314538631),(267,194620672491619),(268,98967590600871),(269,94018043199622),(270,74962293205176722878677106),(271,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(280,940931153109499728499986358304),(282,11437526291494759424041),(287,1621353595046060072),(288,623996742093032377856596467912),(289,240188176272882659873069162527),(290,9298276029017134923869),(291,1058472919313989746),(292,16926990841650492131713038),(293,819750800968704134),(294,1035927981128999046),(295,1035927981531652230),(299,427413762655321143917864083924467887513646),(300,11806461178467179749408),(302,1121528812595151024),(303,127006882013353),(304,5111761497232250424861292434948178),(305,1117024664487215219),(308,123709018349721),(316,9298023806543120015419),(318,1020159315623764066093530308640),(319,10994736881380184383498),(322,13289054375),(323,129207784300683),(324,1139543212648112304),(325,837765199746654346),(326,8855121765749823365144),(327,132503634829457),(330,309519768837001462063827255318),(331,16174882955),(334,390660774542806199975480254115423709274138),(335,1414190210337841178),(339,6491138615640113003696900110884896),(340,15237528551280588808230),(341,132506990280849),(342,1035926881885814831),(344,1720521),(345,129758144094347),(355,581900130853547714323231867041),(356,8892371089404626256054),(357,129205905252491),(361,1269907),(364,117269494288334069109948482),(365,1080969473349263407),(367,123616834470152191827386402),(369,1139544860908855453),(371,2271877479334687806636249575604240),(379,7785435835094092931217),(382,954874184965693579),(384,626470506329994821430339289232),(385,29319845736436971480891424),(386,524950354947362327366991011983),(387,1080969475833340048),(391,1139543212648259793),(394,55188352233373447568280456769458122497826264130513857809568156155008667271182),(395,11289920815357093109778),(396,131951998918686),(397,1292566082363932698),(398,129207314808974),(400,837769598330101906),(401,837769598330101875),(403,132506922918027),(404,2312442301262406305528384630046738),(407,114859759342597481028821024),(408,116561924055185),(409,15705358495),(410,851282596369686674),(411,4612122915974116999197),(414,815239503753166984),(415,139102986379445),(419,1425515),(429,102266997989522),(430,136903493369970),(431,9187564045425672831090),(434,4442323119933164259420824033566753),(453,131951999377438),(455,1121528812058190005),(460,136902687924377),(462,1116998273120780461),(463,1116998273120780440),(464,11806208971939372072977),(466,129207784661131),(472,126456119361560),(483,124259512238194),(486,46848273857038281074794513),(487,2515266397298923014271456770277404),(489,1008911880251736097),(490,120410079993883),(493,1032479775902164654429017956383),(501,76473561092630749182853276),(503,7564079388915934544008),(504,1117024664621293736),(519,3579078226246335963158),(527,1013393482733314071),(532,14794739153262386675778),(540,114362699333767),(553,127243279833567804797796360),(560,7416298266895443984529),(563,123708481208477),(564,309521584070535900715876286496),(567,1085496717980950733),(571,129207382007922),(578,309514329630138465305336471574),(580,13758939278),(581,8892344074953620176926),(582,74962293200719308109021382),(583,80274080784430),(587,129207314342035),(600,12987016787981905428497),(601,36574175444400737622622240),(603,132506252296334),(610,37782326473739374294351901),(611,123709286916241),(612,132505379938449),(620,1522266157712302098),(621,34458075586179676921987090),(623,14295916658),(625,581898015011903361951812608114),(626,720662262310920328),(627,121510196502728),(628,14698569842),(630,14161174642),(631,120410684416114),(632,981901281160478835),(634,1139543212648169641),(635,490253575402747013183928786966),(638,931043344219167655751412285492),(639,1008911880117420065),(640,16617236399593237087901235419493253126),(655,15101296852),(662,542278794823679445675146977338),(668,14698487922),(669,87418892345390),(670,132505849176203),(671,66499000698567076326113426),(683,123315045737123898500644930),(689,1008911880251637793),(694,121510733349021),(696,9298240006267967611082),(701,123709890822301),(705,41875225666782005104206695762565955729),(707,124258908258418),(708,9335173996571838972018),(713,64383048328715367900954771),(717,80274080784414),(718,1013431425616298014),(722,1085491220019667089),(725,14295441555),(726,129208120270962),(727,15705358563),(728,15436898419),(729,15705333875),(730,16174891209),(731,277330306866150144393750085666),(740,129207314751630),(747,1139527814250438770),(750,13282160193960348811304),(755,2398324453952106733582),(759,139102919499930),(761,76171514195260713998024819),(763,9150666051479267647654),(766,126035128862779262621941786),(771,1139543212648005808),(784,139103993176234),(785,1058469622188466321),(786,136905372475561),(787,37783211994004011390222378),(789,9187564032779745624237),(799,1121528812326428718),(803,136128400686889749762659555718424179056646),(814,309519467786282299260091490318),(816,7018003432872599576236663391862794),(818,544759813427198308464242081834),(820,134705409843314),(821,7708093146764150929878369727389722),(822,124259109650546),(823,134155586650226),(824,134154512908402),(825,1139547609016713330),(828,13872496542212319518776),(829,549957784193497929607120731413282958934050),(831,1117019163707097185),(832,13724918087124272185396),(833,1085494517279621265),(834,4125806661722910743014263376384913609589063714),(835,139104933027954),(836,136905641074802),(837,129208119844998),(838,139104664330354),(839,139104664068210),(840,37783212025555599678210098),(842,128657893679200),(845,76170591763467142023053466),(846,9335169523759611019379),(848,1135041810433212531),(849,9298276030114096889970),(856,1008905284121591904),(857,86446239720617418101612566),(858,8043618172539943247899),(868,12987070831177367224352),(869,1085494517749383337),(875,15503278214),(877,14351864145614343323654),(878,13959880839),(879,14315123789751604543522),(880,8486511167094544711713),(881,14942159955973048975366),(882,15089733908562725388294),(883,15089887040847405711394),(884,3449143),(885,3481903),(886,3514655),(887,3547451),(888,37782916774058281973399612),(889,9298167906338033598497),(890,3481873),(891,4464548965583463874585),(897,3514649),(898,3547417),(899,11806461178465904492561),(900,12765556771658043711519),(901,3416349),(902,9335137998015349260457),(903,3547421),(908,9150593972441799458873),(909,9298240006267967594700),(910,129205905006731),(911,277331515939561726010775109666),(912,1008911880251703329),(913,9187582063120502685835),(914,1139527816330846322),(915,139104932528242),(916,3186983),(917,262473513392659557448776220682),(919,10067533938),(920,3383599),(922,1139547611030405333),(923,3186995),(924,14315123807345938333762),(925,11806208971389213605905),(926,14631379059),(928,10588683330128273858582),(930,3547447),(931,3383611),(932,3416379),(935,13872496542762679066649),(936,14020088509750865256508),(937,711649014735487006),(942,3547457),(943,1053968766440915078),(945,14647165200672710262850),(946,14942313105852063088706),(947,1035908187906162790),(948,15052993570294320398402),(949,309520072249192106574746091552),(950,1139544861915488429),(952,3187027),(953,1085497268139204777),(954,1292583126337929242),(956,3514715),(959,1080944184179867760),(966,1116972981198831736),(967,1053922586415644778),(970,936857585822449803),(973,27808651491859996669722653),(974,1103501769634365555),(975,14905473674646081077292),(976,8301899612269288063009),(977,945855989319712920),(978,1035907086716248113),(979,131957100593242),(980,129207314366606),(981,1860050425496748082),(982,3416435),(983,3449203),(986,9187460449436949430387),(987,2515308503280075497729613917339700),(992,36574286124867380446691360),(996,557128634464950065476003823750),(997,5903674262249538740366),(999,9298194926832661831741),(1000,76473708761179823500034248),(1004,1013424825862111377),(1005,711652313672458273),(1006,864778000343892001),(1008,1720343),(1009,116009685147786),(1022,94905288935630121780789279),(1024,684627416971264024),(1034,842271545871089778),(1039,9150287690829002579996),(1043,132506251927705),(1048,120410080493682),(1053,7121294485151041167390),(1064,1139540463198052466),(1067,1704071),(1068,36573843362462369485094944),(1070,819735405792378934),(1072,837749804301860922),(1074,864771402066083904),(1076,981864992377716826),(1077,596758433233301089616807788576),(1078,1008886590141939808),(1082,1053962173532438726),(1084,1135039612953632910),(1085,9335169523761758765171),(1086,596758433233301074223644999712),(1088,123617277192009961460531234),(1090,1135006073687965820),(1092,1228935),(1093,87421308977176),(1095,139102516559986),(1096,1400652473420890154),(1097,1116998272919207993),(1098,74960116147105199498666038),(1099,309514329630138468605683433504),(1100,1228883),(1101,119860996128883),(1102,139103389261938),(1113,12282126450),(1124,9335038901779036323954),(1134,1135041810500395123),(1166,76171477031524700146016371),(1173,8338874179505261527154),(1180,126453434687504),(1181,13557637262),(1182,16108011694),(1183,3383583),(1184,309512515282083774287235506198),(1185,1139547609687883890),(1186,9150621011629736509529),(1187,9150666047626010296409),(1188,10551947470165694996502),(1189,5801383230797183359292692140400662),(1190,6420237140058287759494),(1191,129206374768782),(1192,129206375014545),(1193,1589806406348177440),(1194,1292568830941724704),(1195,3449209),(1196,121509726716039),(1197,1032495794575179479632694444058),(1198,8264979067335235330075),(1199,8892199937224012447774),(1200,131956630470770),(1201,36574286124865180886564896),(1202,8486484160886587252763),(1203,29319698112917294823981078),(1204,1589849285690908694),(1205,571996609764109550677930729494),(1206,14295416946),(1207,123709085106290),(1208,13691437203),(1209,594245071879327059109264850984),(1210,129207382008018),(1211,136905574195431),(1212,120960977551474),(1213,1121528812528042168),(1214,14228791441),(1215,3547423),(1216,8855301932278463569979),(1217,8670956108524597166144),(1218,13490135175),(1219,16108011627),(1220,10551947470165694996494),(1222,1008893187613794337),(1223,109411071475728),(1225,11437526296992653131814),(1226,14027399318),(1227,132505379881158),(1228,10551974489564368805902),(1229,837771247731761298),(1230,130306356682952),(1231,2629947),(1232,1445688469694595114),(1233,4665493998454194643506903682244640),(1234,4237311749011185027091816076414821594164592668),(1236,1139543212648317130),(1238,626472622171607639805522198643),(1239,1017928976990388338),(1240,16175079584),(1241,12952387614),(1242,3121523),(1244,3514721),(1245,13023964301730452537376),(1246,1445708812874547232),(1247,9298167939323516395550),(1248,940939013525403965817992208413),(1249,3579078221848289452046),(1250,1040422782918287475),(1251,309521584070549411513952895005),(1253,3383643),(1255,2842939),(1256,37783396492986989851140125),(1257,986403230782185611),(1258,117269494288329120636485649),(1259,1134987379708313724),(1260,123709890978001),(1261,16980385952),(1264,1139531116476686490),(1265,29319845722916825407553568),(1266,3383607),(1267,36574286156372784414244886),(1268,36574286084320138514333728),(1269,2629943),(1270,19647073926779507122053142),(1271,1022612221130992629449635618845),(1272,16624574865262352122691598),(1273,1292563883072208918),(1274,2547999),(1275,139103053766856),(1276,3416445),(1278,864778549428609088),(1279,711654509541597217),(1281,18136064257745605194104854),(1282,76473450479738993033724076),(1284,3416411),(1285,13960290446),(1286,569510452340436130371662635030),(1288,16712106041),(1290,7674737343057508827270),(1291,120960977617035),(1292,131957100101662),(1293,1135009371148263485),(1294,8486340029205837258813),(1295,131956428505135),(1296,12765709898993713274909),(1297,9298212941231439749181),(1298,19647110820264355939139598),(1299,37782916774043986778521632),(1301,14295687315),(1302,792356587177400500631468638240),(1303,517286689366230118061172669833153459150879),(1304,16108044391),(1305,16108044462),(1306,128657894260832),(1307,1135030266030686301),(1308,1058457525076836406),(1309,1135039063399211180),(1310,1080987070167130256),(1311,127007552839815),(1312,2535585955985303143781221217329166),(1313,3383667),(1314,37783396492986988307603485),(1315,7084382987553988771984),(1316,37783211921949166198521888),(1317,120410684883144),(1318,13557153927),(1320,7674750867052342616200),(1321,132506923581645),(1322,596749969571990183645884940344),(1323,132505379848331),(1324,614085060385566118166249226354),(1325,1139547609687761010),(1326,4462669911486872350414054800588938),(1327,9298275992726473170974),(1328,13651153631026661179442),(1330,34758831188952601950732314),(1331,37782289463144991374442527),(1332,123615100291544634567647238),(1333,16174973137),(1334,129207784136843),(1335,129207314727054),(1337,129207784038539),(1339,1139543212648317098),(1340,1666466560019808306),(1342,1139544862318485724),(1343,9150449851754554531870),(1344,13651108582383788974135),(1345,1139531116342493384),(1346,115462009725075),(1347,139104060407989),(1348,11585073225236054728730),(1349,15100747921),(1351,604187585622731814663048880192),(1352,11806479223652350337056),(1353,16175079644),(1354,122407096840658888262115334),(1355,129207314825370),(1356,1085496717980688557),(1357,1080959577744744497),(1359,98967590625448),(1360,1646742),(1361,123708749996182),(1362,777502511240898437642916806682),(1363,15503802510),(1364,13959913611),(1365,14228750535),(1366,123709890977992),(1368,75264524660112269230825586),(1369,127007015944306),(1371,9298240006262598221958),(1372,9150670557827942711496),(1373,120410147610774),(1374,121510196510920),(1375,121510330515570),(1376,123709018071191),(1377,123709823377559),(1378,1121530463741853896),(1379,132506252296390),(1380,711654513233231905),(1382,15101173920),(1384,891800697821118603),(1385,1121508470824583282),(1386,1139539913039519898),(1387,9150449851753615007760),(1388,123709018407069),(1389,129207314809030),(1390,7859263322892843270280),(1392,1116991675178483832),(1393,986399382491603098),(1394,8043483056850581823504),(1395,27808651491856696322809878),(1396,309504657042854804172140847118),(1397,127007620407462),(1398,8855301948774091194429),(1401,9150593986731289845789),(1402,869296444452053127),(1403,309521584070553915114050027549),(1404,1121528813870252208),(1405,16443416726),(1407,132505110650929),(1408,113647919311233919278841905),(1409,9298244509318241820880),(1410,10551803340134145040406),(1411,131956831895610),(1412,12765709902292852490266),(1413,29319845736440270149648410),(1414,1562812850090295378),(1415,122105197422654854925770786),(1416,134705946779861),(1417,139103993348301),(1419,129207784259659),(1420,14228267143),(1421,16926990841650492131721238),(1422,8707921672960638042284),(1423,819754099772031030),(1424,14094360755),(1425,27506087995559712257204238),(1426,13651613000388079149138),(1427,1139544860908806301),(1428,123709756694737),(1429,129207314808967),(1430,1058469622188777682),(1431,122408351372412926619615298),(1432,6715326496793754263686),(1433,132506990280809),(1434,8633787881006215995425),(1435,309517654397557380915957006361),(1437,111063963197575),(1438,130306356625550),(1439,1085496717913841799),(1442,111063963394187),(1443,7674566194725924208775),(1445,12765561280205473407007),(1446,1053962173062168714),(1447,123709823656093),(1448,120960977551507),(1450,1892562),(1451,1414224295198343194),(1456,1292568831210225696),(1457,284744042757759830836367278102),(1458,114362498277535),(1461,3039579),(1462,14020088512500852293692),(1463,277331515939597768003812868140),(1464,517249969260297448407461202620828797698114),(1465,1085497268072095913),(1466,8043618171432042995739),(1467,1053962172860842122),(1470,32947139632030936394186758),(1472,8264852999535111446559),(1473,124806650757288),(1474,14094164121),(1475,139103053611165),(1476,9150422813657874776121),(1478,9150404784419448447030),(1480,11806353092076122865689),(1481,27808651491856696255627278),(1483,1067474072664383642),(1486,127008761102510),(1488,132506990485703),(1490,544755278406032920444406988938),(1492,15503401095),(1495,896308694488260742),(1499,869298643206905995),(1500,27808651527870649867649046),(1501,8043618172539877081231),(1502,1058470170803429519),(1503,990912328102273181),(1504,10551947455322220896270),(1506,711654512695975969),(1507,1080990369574109323),(1508,869293696008462448),(1509,1139543212648186057),(1510,29319845686869884500394006),(1511,13959831687),(1512,9150666030035837517881),(1513,63475173277808086433841299),(1514,1666456664482406482),(1515,1932061834408574990),(1516,96718677800160054364004384),(1517,6789108968389117878408),(1519,64079857652130375701569672),(1520,9298240006267967250602),(1523,1139539913106628796),(1525,313091682872998208164800610350533086134406),(1528,136904768495769),(1530,13288923274),(1533,1302631),(1534,136905372786914),(1535,11806479192865622130720),(1537,11806479192865622065184),(1538,1008911881929359393),(1539,1139544860908806325),(1540,131956831944768),(1541,98416425255046),(1544,127007821725838),(1545,7084346957107501006992),(1546,986403230916870298),(1550,136903493353653),(1551,8523413684433464967302),(1552,1008902534402801697),(1553,5903674262249538699403),(1554,126456051449903),(1556,53199119357155448965939336),(1558,11806208973588706598929),(1559,8265082650124920168495),(1560,8670987639222433071242),(1561,15571149026),(1562,1121528813467541680),(1563,129206845006024),(1564,15503999142),(1565,120410080493710),(1566,1067482319538487494),(1567,11584893080700599877643),(1568,1040455770951762054),(1569,129207784661162),(1571,129204025663563),(1572,279794095952418218034696757270),(1573,8855446083206707806350),(1574,11437499272096421175334),(1575,1892502),(1577,71032730726999372837544074),(1579,9530122315),(1580,8486511180284925698087),(1584,129207784546474),(1585,8597011493599088656532),(1587,1892560),(1588,1008902534402867233),(1590,711631420401696798),(1591,435807185773817442327222927495),(1592,837768498281513018),(1593,810742502202261534),(1596,7416311777694326096007),(1597,9335169526511208620205),(1599,1139539913509036205),(1600,9150287705671201398812),(1601,9150566928848098377817),(1602,8043645190834743615543),(1603,8265123232005697019962),(1604,8892123369431062618246),(1605,116012168577171),(1608,435806883542358030672054009992),(1609,1135028616763613340),(1610,8892141388779454971934),(1612,1085496717980590253),(1614,11437499272096421175318),(1615,8892141388778314014750),(1616,126454440779806),(1617,7416460396482029322385),(1619,8043618185727237677083),(1620,1139547610761617589),(1621,128658296782878),(1623,1053941280395296874),(1624,132506252443860),(1625,8855148809891133005857),(1627,1425521),(1628,1139544862318485692),(1629,9298140884736309698590),(1630,1466515),(1631,8892398125847945208020),(1632,136905573703833),(1634,1532017),(1635,15503851718),(1636,15705358383),(1638,69518842685763405895426071),(1639,1008893188151312417),(1640,1035926881885814886),(1641,131956831666206),(1644,16175079457),(1645,11806208974138932191257),(1646,94018513068170),(1648,126456790499358),(1649,19647110815760756311769105),(1650,16711614581),(1653,129207382007955),(1655,8892393622246639878319),(1656,117570471193471488694116358),(1657,132506923409578),(1658,15100805265),(1660,132506251944089),(1661,1135044011469906035),(1663,117570471175457090184601610),(1665,1085496716571394186),(1666,13651113095330942828587),(1667,123705595469969),(1668,1139543212648267893),(1670,11843327642267988451354),(1672,129206576586894),(1673,132506721984657),(1674,262474119626695491017844785186),(1676,1139543212648169648),(1677,132506722246832),(1678,1085496716772851885),(1682,702645114417717281),(1683,16108044518),(1684,9150404801458388541468),(1685,9298276025712023183453),(1686,96718529974000387191210001),(1687,132506654679185),(1691,716158662482206859),(1692,136905372278929),(1693,139104932503705),(1696,1139541008456212510),(1698,9298140877039728304144),(1699,8855419025868774957083),(1700,869298643206906003),(1701,15101198369),(1702,7890565457472423925014783756255249),(1704,66497856833787026402918545),(1707,15100780689),(1709,55617266144289887205113992),(1713,1171591),(1715,8154420235271450837128),(1716,74960116241692341310070841),(1718,810742502202245148),(1719,1080962878159519856),(1720,9298212975316300472413),(1721,1139531116342124698),(1722,98967926169768),(1723,6862891410292029530143),(1724,1008893188419747873),(1725,309514329630138465305269288977),(1726,1058470171944370350),(1728,981883686357368922),(1730,9335137998015349399721),(1731,2398328957001978265617),(1732,8634085138376321482785),(1733,869295894763380881),(1736,8043649714780571410522),(1737,9298140900131283918875),(1738,708167595791243854139286085654),(1740,8560244127685135614088),(1741,1878051628255952970),(1744,8670987639219748421766),(1745,130304208887976),(1746,11585046203638290464813),(1747,131956832206944),(1748,9297870667660967288857),(1749,8855148809893817745441),(1750,67706967192906584519057504),(1751,864778549764112448),(1752,8486484144393913065499),(1754,138554170458236),(1755,128658297012282),(1756,128658296766492),(1757,128658297274458),(1759,8707921663066107158703),(1763,981871590654828571),(1765,136355549855864),(1767,1080990364205138054),(1768,16108011703),(1770,9298240006267967594643),(1772,1008911879848984609),(1774,1058466322915270815),(1777,56825306493165181198278796),(1778,8486367051903113371681),(1779,58034269170230913495998497),(1780,62871558931738411075223692),(1782,128658297061440),(1783,15705358510),(1784,15705358519),(1785,126456319918127),(1786,1121528263711891665),(1787,138553901154351),(1788,9335169526511208865992),(1789,9150670557278186627245),(1790,1425511),(1791,1040455770951639174),(1793,76473450479738993235148974),(1794,1058470171273437386),(1795,126456722620463),(1796,12765561280206010277919),(1797,1499182),(1798,27808651527885493341773846),(1799,2312442299146564760276648040136722),(1800,864778000343957537),(1801,9298023790048297885727),(1802,8634085138375918829601),(1806,1581102),(1810,11437526317883373985814),(1814,1302574),(1815,105564860842038),(1816,138554573111420),(1821,16926990787607296603275286),(1822,1010272715659251607974130942004),(1823,76473708761182573486997692),(1826,131957100331066),(1827,309521584070553912365539541018),(1830,8486340029207381065789),(1831,123709756670152),(1835,15503319178),(1836,66496823744058005491163275),(1837,1531950),(1838,10588949044705781800982),(1841,309512515282083774287235506190),(1844,1499271),(1846,10551803340134145040398),(1849,9335137998014611366086),(1853,136905372278937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdac1c086b71259 0x2e456388db144a 0x41431b84a1062a 0xc5602c811b07ee) (w 0x234446989c31049 0x17402a8314863f 0x137428485070a0a 0xbdc182842d085e)) (q (w 0xc5603d80d5168a 0xcb60df819d0fb9 0x30bc16b8ae50b2d 0x834255819d063e) (w 0xb6c3c08ac70942 0xcb40d78315127e 0x2d1402e805500b2 0xbdc08d83f7020a))) (q (q (w 0x142426e807b01aa 0x27a06ac3050a0a 0x39a406a811b8806 0x1dd206ac4a905ee) (w 0x1f9c6ca82db82ba 0x11d43b342f78fda 0x2aca182c63d1992 0xa1418ac9c515d6)) (q (w 0x35425383050dae 0x2522142c0e71cd2 0x1a5448042db85b6 0xa161428e0a863f) (w 0x39a414280610235 0x19fc50f406181aa 0xda43da8059062a 0x25f426184df0806)))) (q (q (q (w 0x39a407384a70982 0x11cc030808b06c2 0xc1402c406181aa 0x18436b84030237) (w 0x1860738e6901aa 0x35602e80550659 0xa1602d80650339 0xc5647982db117d)) (q (w 0x3962196c1fb0509 0x74c46d433983ee 0x186289806086c3 0x9e613c8a1b1171) (w 0x2e921b1cba51af1 0x23d21b3c42f0a0a 0xb6c1b4c8f90c6a 0xe164a588de86f7))) (q (q (w 0x165a1b1c1bf06c5 0xc0a1c3c7ef1a8a 0x1b7425484ab08c6 0x123a017c027005e) (w 0x319c25384a1060a 0x144c073897d1632 0x126c6cc430389be 0x87430a8c610be2)) (q (w 0xece10d8225043e 0x29cc52b809712c1 0xece26f83b307b3 0xfb634585ad183d) (w 0x11d422e899d0c25 0x10ee04f8a15129a 0x39c04b821d1b9d 0x111421d83b2888b))))) (q (q (q (q (w 0xfb418184df01ce 0xece03085130232 0x27c5398a5712c1 0x15346cd443b89be) (w 0x6bc4eb84630e26 0x21a40b085890c2a 0x89410f822710da 0x10ec04e80970436)) (q (w 0x39c26a81050766 0x1ec08c83030a26 0x2741ec8228813b 0x144c08c84df01ce) (w 0x11d45358dce813b 0xfb404e84a9094e 0x144c03080e70232 0x1534017409d89be))) (q (q (w 0xb4123893c8767 0x215c26f851314d6 0x39c030809d024e 0x3b41bd8b0687b3) (w 0x29ac23183d907fe 0x9c42b82470952 0x2740938ccf005a 0x135408284df0606)) (q (w 0x276289806101ce 0x91e18a86b51799 0x1ffc41f83730529 0x91c420883d10aa) (w 0xfe41068ba5146e 0x135408283ff0306 0x118c0938005199e 0xc0e073879d14fa)))) (q (q (q (w 0x211c4228cbb005d 0x2c8c1d988cc805f 0x320c0db8c9c86f7 0x16641bd88a7117a) (w 0x24fc04086e90f02 0x365418a82f70e2a 0x118c42b84ab020a 0xbc28980270952)) (q (w 0x39c0308127199e 0x321467141b789aa 0xbde45387ed11a2 0x20416b83731449) (w 0x22dc3fd88e106f7 0xdec46943d99032 0xecc45487ef101a 0x6dc1fa82f707b2))) (q (q (w 0x29f41818059005e 0x215c25484ab147a 0x4140938ccf004e 0x39c3ce806109aa) (w 0x226c2828509085e 0x34aa0dbc513013a 0x1c642cb8a8f1a5a 0x165a17bc36b12f6)) (q (w 0x22da181c8d3151e 0x216c45288a9002a 0xb5c51282f71156 0x24fc3aa87810606) (w 0x20450a81af0956 0x25a42544015856a 0x1fbc6a284750b2e 0x285400a84ab0022)))))) (q (q (q (q (q (w 0x1e741fa83ff00b2 0x67217bc89b085e 0x1ad4299419d83f2 0x383445f4303946e) (w 0x14bc544437b8b2e 0xf664548315117e 0x22dc6c98a891199 0xee41bd83d90a9a)) (q (w 0x5418181f900ae 0x1d245048781070e 0x2854389893f0956 0x1e7426a82b51b2a) (w 0x21842a684f6802b 0x164165886d13ae 0x142421782f7002a 0x23f200ac89b0a0a))) (q (q (w 0x23d44bb8c1f164a 0x6bc389863d0f5a 0xb2c254805900f6 0x5443488ff08ea) (w 0x373a00ac79d09aa 0x28f463384a108ea 0x5644d801505ef 0x25dc60f8a5f17a9)) (q (w 0x18f43c0884b1486 0x1642558a3d0b2e 0x1d4c23a82cb0942 0x135400a88471976) (w 0x67200ac79d1136 0x11d4254805d00aa 0xc0c0b087528607 0xbda0b0c5631af2)))) (q (q (q (w 0x4640b0801514fa 0x1e740308105036e 0x226c282850901ce 0x373a00ac513013a) (w 0xee4378416194fa 0x18541db861708c6 0x38340a588610c1e 0x5844eb854d1772)) (q (w 0x302c36b886d10d2 0x46466e8753043e 0x39c3ce84d5020a 0x144c04e889b0a0a) (w 0x24bc66288cc82c3 0x6de08282db0766 0xbde4828cc50629 0x22f20dbc105036e))) (q (q (w 0x1641ff83f903ea 0x229c47c88f30c6e 0x1354082802f036e 0x545e784c3013a) (w 0x49c01384a908c6 0x144c073806102c2 0x30e430286ce805f 0x12a431a88f5036f)) (q (w 0xc0e0db873483eb 0x21020fac1f511f1 0x224c1c284b30006 0x18dc02c83ff07f2) (w 0xfc46d4003820a 0x24b40ad83f506f2 0x23ac43b8813024a 0xc42788b11222))))) (q (q (q (q (w 0x25fc38289cb0a6e 0x16643c587810eba 0x6dc4a24003820a 0xc4a384a90c6a) (w 0x9c0fa84a908c6 0xc17b88468007 0x12a4231802f0606 0x2f3c01384ab0986)) (q (w 0x13540828161024e 0x1414073879d00c2 0x54289809d1136 0xf9464840038fc6) (w 0x9c3b686d30832 0x6fc09387210042 0x7841718de68043 0x8408c875310da))) (q (q (w 0x218403d8b928043 0x130c1fa8463094e 0x153410f8ab70c2a 0x21b44348de713ae) (w 0x41408c8cdd0ea6 0x141400a80030042 0x2743ce85131136 0x201a010c0e700c2)) (q (w 0xa32017c83f039a 0xfe39081db039a 0x1c8401f83f5005d 0x840938bcf0986) (w 0xc03080e7002a 0x273c29b402f813a 0x22fc1dc815d1512 0x24145c08cc500ae)))) (q (q (q (w 0x118c017884711e6 0x2f3c01384c30952 0x6fc0158021024e 0x18407384d50006) (w 0x27444d85050a12 0x5438e80150a26 0x6bc6a040038a26 0x287c2cb878b12fe)) (q (w 0x8ac51d85731af2 0x184c57585470496 0x274c2d880590a86 0xe94165805d00be) (w 0x12ac537807b08e2 0x87c30a401595b6 0x265c4be80150436 0x29bc2388adb004e))) (q (q (w 0x41400184e909ba 0xe289806101ce 0x563f18c391a4d 0x265c00184e90b66) (w 0x28ca010c51309ba 0x144c4cb8021168a 0x22ea010c00309ba 0x11cc00a402f87fe)) (q (w 0x13a400185b30042 0x29ac36e875e802b 0x30e426e80e7002a 0x16cc01084730fc6) (w 0x2dda00ac4e90006 0xc6554021804e 0x395c5758c10807f 0x2762898cc70fc6))))))) (q (q (q (q (q (q (w 0xc26f8a6b1431 0x58601f8513198e 0x210453f829510a9 0x26cc41f86cf0ac6) (w 0x2ff4261864d07fe 0xb462082b51432 0x16cc2828c390b96 0x331c0b0889b0f3a)) (q (w 0x39c082883d007e 0x54001851300c2 0x23441ba8294807f 0x279a0b0c2db11fa) (w 0x58446580f50cee 0x23fc16d88cc82c3 0x229c16d88a0836f 0x1b3c2b181b702c2))) (q (q (w 0x2d141ff846307f2 0x31045fe85d30c9a 0x58626185b30b96 0x6de6db82db1b75) (w 0xffc5a284631842 0x8cc2618161049e 0x226c217887517ea 0x321c16d87a682c3)) (q (w 0x310412741e1848e 0x91e01683ff03eb 0x91c0f083f907a5 0x118c032833903ea) (w 0x58451e808b0952 0xb409388750956 0x18426a810517ea 0x16cc073879d007e)))) (q (q (q (w 0x1414284842f0006 0xb600a85131136 0x6dc0df828507a5 0x37bc5a283f908c6) (w 0x142401f84d5020a 0x54289889b0a0a 0xc2d9802d1872 0x11e459d875e82c3)) (q (w 0x226c21780e702c2 0xb461c80150a26 0x30e40ca80030b66 0xb600185b3005a) (w 0x295c00183ff1465 0x586016851309be 0x118c3d382db1c89 0x137c52b84d5168a))) (q (q (w 0x5408281611466 0x137c52b803f0006 0x28ca01fc513005a 0xc4be856307f2) (w 0x144c01684df14ae 0xfe43ca4161807e 0x37a421841958ac6 0x22c17e846d00b6)) (q (w 0xb426f8161032a 0x39c00281270a26 0xfe030803f037e 0x144c07380210ebd) (w 0xfc04e8003002a 0x1d7a001c02d09be 0x5607380271cae 0x2ddc010cb29094d))))) (q (q (q (q (w 0x560018513002a 0x2c8c04f83ff10c1 0x118c2d381bf040a 0x135456d84a110d2) (w 0x184093807b0a26 0xc00a80270ea6 0x126c30a402d81ce 0x9c10d821f005a)) (q (w 0x373a016c01501ce 0x129c25f80e70dae 0xfe289802d0006 0x327466989eb19b5) (w 0x1a41dc8b071812 0xc1c5f083eb0da6 0x2e41fc82cf1126 0x22e56285b107fe))) (q (q (w 0x2c1c18888911939 0x224c03481a30772 0x1dc2d183f90416 0x2b1404582730502) (w 0x12e427384bf0982 0x60426f85070a12 0x1adc1f8406987fe 0xb3c183825f0736)) (q (w 0x173c61c860b07f2 0x29bc1ff818300d2 0x12fc26084890952 0x1a625381810a0e) (w 0x1fd4045cd8711b5 0x107404ec637109e 0x58625f84c106d6 0x12fc26088930139)))) (q (q (q (w 0x2d3c31b8260813b 0x1b3c0b086b7013a 0x30e430284bf0b46 0x4640348059127a) (w 0x12fc2738507007e 0x129c25484b90302 0x1f8c00a802d14de 0x18407384d5020a)) (q (w 0x60200ac0030a26 0x81c03585a70a0a 0x1fd45e8808a805b 0x130425f83190c6e) (w 0x144c082879500b2 0x540028127005a 0xb600180e700c2 0xfe00a85130f29))) (q (q (w 0x14143da81370b45 0xfc0c084dd09be 0x140938003005a 0xb60738061002a) (w 0x3543ee832d0951 0x28641ff81b6807f 0x168c09b86b704c6 0x141c03585b3007e)) (q (w 0x12fc27384df0a12 0x118c25c84c10302 0x25c5a28021094e 0x14093802d0596) (w 0x1842898003002a 0xe07384d5020a 0x560c085051586 0x5600a8ac10005)))))) (q (q (q (q (q (w 0x2402010c1230005 0x101c60f402d97f6 0x137c2d9831f007f 0x240c319890514ae) (w 0x484289813908ea 0x18601080150006 0x8400181211bfd 0x153c0d18c8080d3)) (q (w 0x16642cb83b91906 0x1ae3aa87810822 0x27941aa83050a75 0x11e4032805b00d6) (w 0x12d4284850509ba 0x46a035c4ab14d6 0x16cc034806b16ca 0x144c09080e7020a))) (q (q (w 0x319c3af40698006 0x1a426f8a6b14ae 0xc07381210a26 0x2d94633811a80d3) (w 0x25dc203811a80d7 0x144c0358a6b0a0e 0x1a400180e70242 0x33c45b406980c2)) (q (w 0x14c42cc854d112a 0x38b2035c7791372 0x1f94035875b0742 0x129c45384ab0986) (w 0x144c42e809508e6 0xc07384d50242 0x18403484630042 0x21741b9880080d3)))) (q (q (q (w 0x48428986b70e46 0x39c034836b1126 0x224a034c0210006 0x37b2035c36b12f6) (w 0x25ac6f6408b92ee 0x1ac04588df0a56 0x295c28384df0b66 0x4142898daf0912)) (q (w 0xc07389fd00c2 0x8403488a31012 0x101c6fe876680c3 0x11d409086d700d3) (w 0x18600180e700c2 0x1d9c02c823b1891 0x1b5c445840710ba 0x39c082877f1b5e))) (q (q (w 0x1ae00181210042 0x37fc2d9840712c1 0xc09080211a4e 0xfec030806b08ea) (w 0x18600181170006 0x18428981bb0951 0x2fec00140618006 0x1ac620876680d7)) (q (w 0x87c00184070042 0x86001812101ce 0xcc427385090509 0xfec6ec8113097a) (w 0x144c25484a70912 0x25403081bf002a 0xc08b80030042 0x11cc0b885448007))))) (q (q (q (q (w 0x8600182b0802b 0x3322030c0030a29 0x66a035c5b114e6 0x2ac407f819d14b2) (w 0x26bc2d78cf30862 0x17c02e805500d6 0xfd45aa81f907ee 0x1fc46bd892080ab)) (q (w 0x212c48088f51186 0x1642eb863d00bf 0x26a402f406b87ea 0x1ac2d88cc90c7a) (w 0x12942558a6b0986 0x16403783f500aa 0x24f200acb55002a 0x1560018b5507f2))) (q (q (w 0xfe408280151279 0x49c001802116aa 0x1dca00ac3f7000a 0x4f40c8800d0382) (w 0x66c0ce83dd07c2 0x15414b843101fe 0x11d4032846d00b6 0x1409381f9002a)) (q (w 0x30e4156400d87ee 0x561c682191706 0x16400a8119044d 0x4c200ac00d07f2) (w 0x156240812f0c8e 0x1641a3863d18d9 0x2d540018c4e80bf 0x22e203884280d7)))) (q (q (q (w 0x2762b6816d033d 0x3561ff8bff1175 0x2da073c3f9119d 0x105412c80b785a2) (w 0x3424075411b86ea 0xa242e983b9170e 0x48e30d86570c0e 0x49e21284271501)) (q (w 0x4de21284230e11 0x11c44ba85b50ad9 0x1f8416d413d89d2 0x58642184250846) (w 0x60e28c81051799 0x23944c6814b0a8e 0xa3c25f8a9712ea 0x233c27484ab1086))) (q (q (w 0x137c0b0419587f2 0xa3c25f8a6b131a 0xfe4467819511c6 0x346447841619176) (w 0x73c20a80d505a2 0x1dec3ae828f0fd6 0x22ec4678843026e 0x5ec071851881ab)) (q (w 0x13a409e8a971552 0x58406a88e3032b 0x35620383f907fe 0x5862388bbd0639) (w 0x238c045c1370115 0x49c3d8877902c2 0xbc03580d50b62 0x18540a58b56805f)))))))) (q (q (q (q (q (q (q (w 0x22c4718471182a 0x1ec437787790976 0x22ec18881270f66 0x3542d8802f07fe) (w 0x18f4446402f80d6 0x1ac473802f0117 0x1ac04588e6805f 0x185c34840d587fe)) (q (w 0x1a242d883110c1e 0x2a7a093c6b70cea 0x10c40938281183a 0x109c1e086b90bd2) (w 0x22ec017836b00d6 0xdd407340d581aa 0x352073c02f11de 0xfe446786b90bd6))) (q (q (w 0xdac07380cf11e2 0x11ac677402f805e 0x22c01784b50c3a 0x23a2017c06b11ce) (w 0x1ac473802f0c72 0x11c429c8a82805f 0x18d447340d589d2 0xbe035802f11d6)) (q (w 0x22c01784031149 0x12ac0c1402f91ce 0x1ac017408b8a8e 0x39e5b081aa805f) (w 0x2caa093c9550359 0x4de38d84711c0a 0x5862a18b5102f5 0x20c20c1c4c70b3d)))) (q (q (q (w 0x13842c9419d88e2 0x6de2618bce833f 0x6aa0ddca4b0a31 0x72442041c18636) (w 0x7863ed88090fd2 0x12c20e0c15d0381 0x1eda0fac1e712a6 0x7e6017854b0a92)) (q (w 0x7244858d570ff5 0x72642a8da9039a 0x2ab44ec809b0871 0x81e15a893c840b) (w 0x8ee0d787411449 0x24ba0f5c1eb0f95 0x16bc0f642478e4e 0x98633a866e849f))) (q (q (w 0x7ec272826b0285 0x1b8c3cf426381f2 0x6423f804f0542 0x14d40c586c501ae) (w 0x1c2c4fc81ab1442 0x1d543ab893f1396 0x5f2140c02f0aaa 0x2752142c8db15da)) (q (w 0x1772146c02f1a9a 0x10d454242a18f32 0x6042cb8904855b 0x72c14a42b18956) (w 0x349a165c3730212 0xb4c2758a9700d6 0xb6e088851885a7 0x24f2171c06b1279))))) (q (q (q (q (w 0x101c49e42f7989e 0x313c2358d2685fb 0x26f45ff4303894a 0x101c17b43058a9a) (w 0x444397411d823a 0x58e0b18e0a85ef 0xc1e08e884f0782 0xc1c497857d14b5)) (q (w 0xff46b788c7024a 0x213c16983830712 0x80446d81bf023a 0xc1e04481ff0fea) (w 0x1b4c09283b902f9 0x204c2be8687164e 0xc5610088db03f6 0x231c09283c102f9))) (q (q (w 0xc5449783ff0633 0x22c420f8d8700b2 0x47442782d3060e 0x80446d81fb1026) (w 0xdac04481ff0fea 0x2a6c0408126860f 0x49418ac40300b2 0xdac183839f07fa)) (q (w 0x6fc08e884f05a6 0x1fd410088db03f6 0xc52183c08903fe 0x1fd4409892d0702) (w 0xb4c08e884f024a 0x58c1e08246862b 0xb4c4638125062a 0x7ec0df811d109e)))) (q (q (q (w 0x7fc3fa820111b6 0x58e1fe83070112 0xdcc123cd871cb5 0x1fd410088db1026) (w 0x58c458841f03fe 0x474427808903f6 0xc56392851e860f 0x5f449783b90afa)) (q (w 0x22c418381250632 0x80440988db02c6 0x213c169808903f6 0x1ac6e84163823a) (w 0x10422e85a6860f 0x341c08884e504c6 0x2d8a020c00703f6 0x1fd20fdc8c7024a))) (q (q (w 0xdcc0fd81ff048e 0x6fc409820111b6 0x22c4020841f0112 0x4744278163060e) (w 0x2604544404185a6 0x351c1ff88c707f2 0xb4c08e884f0082 0x351c0d587130e92)) (q (w 0x47442782d30082 0x7fe1ff88c682c7 0x1fd20b1c16305c5 0x58c0df81c319ea) (w 0x4744278041105e 0xc8c0bf819e82c7 0x3ec288869907fe 0x24f40da851f09c2)))))) (q (q (q (q (q (w 0x1b5c082834905a6 0x1c0b1800b083e 0x5fe020811d109e 0x155418888990989) (w 0x41447c892f03fe 0x104417893d02fe 0x58c00586d705a6 0x299c4634163800e)) (q (w 0x32cc42788f91c16 0x4741fb88db125e 0x58c45883fd05a6 0x28c0c5417f8082) (w 0x2cc2bc89708147 0x5fc0b188b10016 0x22c451581830167 0x2cc2d1417f82c6))) (q (q (w 0xfdc020811d0416 0x58e0bf81631162 0x58c2d580b30a3d 0xfe417140b385ee) (w 0x22c41ff828482c7 0x204c6a382e30806 0xb4c42780b302c6 0x7e2020c11d0082)) (q (w 0x1654364832b0896 0x255c3c086ad0d5e 0x259c58d8715127e 0x13b43f040b38356) (w 0x104482892d0166 0x213c48882d311f2 0x5fe45988b1023a 0x204a0c1c7e10355)))) (q (q (q (w 0x5fc1bc818b85b6 0x22cc49684ed1162 0x73417b881282ff 0x104482811d109e) (w 0xb6c4a3417f82fe 0x5fe276804102fe 0x136c504847b0a69 0x6ac5dc8bcd0e26)) (q (w 0x73429185290a9a 0x4443398813125e 0x33428c810501ca 0x47442788f91222) (w 0xb4c2768041120a 0x5f446d40e582fe 0x24bc4a183b907ca 0x1e042ca86c90a8e))) (q (q (w 0x6ac207893f105e 0x3940c581cd0212 0x22cc45884ed02fe 0x47442782d311f2) (w 0x1b8a072c041120a 0xbc372411d805e 0x62e017876282ff 0x1d920fcc02f0851)) (q (w 0xbc39c41ff805e 0x91e01787688403 0x2a52131c02f0db5 0xbc5344285805e) (w 0x7a601781e885b7 0x2cba17bc02f16dd 0xbc2ab4319805e 0x21601780848637))))) (q (q (q (q (w 0x33c2196c02f19fd 0xbc5b84331805e 0x36601780d88673 0x14020afc02f02bd) (w 0xbc043437b805e 0xa76017829c810f 0xb621c1c02f1a99 0xbc4d242d9805e)) (q (w 0xbe0178054870b 0x6b202ac3ff05c5 0x25c3bf42e3927e 0xa3e1ff828e8713) (w 0x2dd21cdc1a71701 0x69c35a439f830a 0x36005800c8743 0x37d20f1c39b03c5))) (q (q (w 0x11cc418439b897e 0x174239893a8767 0x124455443d98766 0x13a4202800b0a7e) (w 0xfae1d9817107fa 0xfac2188b21157d 0x2c0b8853f07b2 0x10141fe83b309d2)) (q (w 0xf660358df08767 0xf641d2806b0b61 0x2fac36a43b38766 0x27dc26e8b3d150e) (w 0x5c41ff893b1506 0x2a9c1d9806307f2 0xfae04b800508e6 0xfb60df87a107a5)))) (q (q (q (w 0x137418f808b142d 0x2f1c6558a6b096e 0x52c25285b1074a 0x2a9c03183f907da) (w 0x5c40bb809708e6 0x18c432882ce87db 0xc84116822f049a 0x16bc2c68613157e)) (q (w 0x25e40f68aad0922 0x18c0b883eb07da 0x129449d800b000a 0x25c2398aa707fe) (w 0x25c2398c3b0766 0x23145ec8926800b 0x93649488af11b2 0x27643ee82691591))) (q (q (w 0xe9466442cf8ad2 0x20c400280590b62 0x27c21f5c06b08e6 0x22c3f78c590102) (w 0x28ec29e8d7900be 0xc241908105045e 0x2cb42b58abf0a32 0x2cf40f7897909d2)) (q (w 0xe94309831d0b62 0x1641d984730016 0x5c4031814b000a 0xfac0bb817900ba) (w 0x2a9c00280591992 0x2e23983eb00ba 0x18e02c8d7d1991 0x87c0058ceb1b41))))))) (q (q (q (q (q (q (w 0x8020bbcb510016 0xd5433c831304c6 0x221457a8d5a82f3 0x1cc06082f905e6) (w 0x74c3fd88e1006e 0x6fc48586f303a2 0x10c456682f990aa 0x25b40df89d7130a)) (q (w 0xc4e39781c91032 0xc4c3978d6313ad 0xe960df8acc8627 0x275c01d8d4901bd) (w 0x23840df82f90182 0x1cc0e6881903a6 0x215448581d10ff6 0x6fc06384910de6))) (q (q (w 0x242c0e887fb00e6 0x24ba063c6f310aa 0x238417f82ed196e 0x37c05a819a85f3) (w 0xec4eb80f91a92 0xbe406380cb011e 0x10bc18981bf12fa 0x1bcc0e988e100e6)) (q (w 0x7443fd81cd1032 0x23e42a83a51216 0x384218843d13ad 0x16ac4eb40b581fe) (w 0x11840a08431004a 0x1bcc28e8519016a 0x9a2012c08f037e 0x960df80250fb2)))) (q (q (q (w 0x384c0e98d571215 0x206442a802511c2 0x13c428b40258392 0x15dc22e845509ca) (w 0x2d3c13485690af6 0x74441a88e11216 0x943fd81c3039e 0x6fc18981c91032)) (q (w 0x29b40de402590aa 0x18740338d02811f 0x1ff44054067896a 0x268460140b59032) (w 0x24146838812818f 0x32cc08f81d30396 0x10c2070c8db109e 0x34ec3498d6f0732))) (q (q (w 0x3e401b877e823f 0x7260fb8143028e 0xeb41dd83bd0e55 0x6b438987491512) (w 0x343420941cb8622 0xdcc08481fa839f 0x7de026872a83a7 0x9cc310811f0d6d)) (q (w 0x72208fc5b118fe 0x1d3437681ab020a 0x24bc143811f075a 0x231c18883c115da) (w 0x74c40985b1024a 0x102c1a48bd106d6 0x114270877e83f7 0x21c4a885190862))))) (q (q (q (q (w 0x414085873d1112 0x1bb40d681ab0032 0x21dc0fd8a890e9a 0x28415a8125118e) (w 0x1fd4627891b1462 0x10440d5810505ba 0xaec02c87470eaa 0x2a243a686ed035a)) (q (w 0x6609288c7039e 0x1b7c173807d0659 0xaec1b8836d0032 0x1d540d681ab0822) (w 0x73c3a687470dda 0x231c43b89111512 0x7243fa4019824a 0x414196804500fa))) (q (q (w 0x28643b81ad0356 0x16f4409811f1279 0x1d243d683ad0d0a 0xdd436f80a10e26) (w 0x24441b5837117a2 0x494188834910ee 0xef41dd81d31026 0xf04497840b15da)) (q (w 0x6646385f90032 0x2861e2829f0d89 0x1134009854b06f5 0x4c409785950b32) (w 0x12c3a187031372 0x73412483551636 0x56c017404b8212 0x26642ca85990026)))) (q (q (q (w 0x1bb44dc81310356 0x4e08481cd0e06 0x56c2a5865f1615 0x1cdc13181f9062e) (w 0x140c07b86fb0dfa 0x4bc228801701a6 0x5e19581cd0262 0x152c225817901b1)) (q (w 0x16542cc815b0036 0x24fc3c581ab1332 0xcac00b86ff0e0a 0x1d0c3a786af06ae) (w 0x42402580130f8a 0x1b7a009c52b039a 0x11c40bb401784c6 0x31a2025cb2b005f))) (q (q (w 0x34e094858f080e 0x2954114809d137d 0x1b40808379147e 0x31cc52f885510a6) (w 0x10c30f8cbf1076 0xac3418d1915f2 0x344c17f82ab1a5e 0x213c37083f70986)) (q (w 0x17c66781e3109a 0xd1c09481bf0e42 0x10e02c863d0c6e 0x163c0e680d307f6) (w 0x38540a788d680db 0x6fc036811311b6 0x18dc1a381e50252 0x34c02180590c7a)))))) (q (q (q (q (q (w 0x3762036c58f039a 0x34c021806d07f6 0x10e2c78129039a 0x1b63fa81d1109d) (w 0xeb4022814b06c5 0xaf411c811d1ace 0x298433d810501ae 0x290c11a8c9d189a)) (q (w 0x1f1c3de87450dde 0x29ac2e980ff0d56 0x297c32c8657096a 0x181c148861f10aa) (w 0x106c63988531912 0x6fc1b5838d072e 0x20dc424863d199e 0xc441a3884d00b2))) (q (q (w 0xfdc01583f5107e 0xfec41d83f900be 0x38c03b819a808b 0x34145875319e6) (w 0xbd44af80fd0286 0xfd40df80450842 0xfe41a3884d199e 0x333c5d483fb1076)) (q (w 0xfec02c863d1096 0x16a4619404587f2 0x185c21083b90d22 0xe4c312885514be) (w 0xbec2f1870d16e6 0x212c41f8311008a 0xac0df805f109a 0x333c1a383f507ee)))) (q (q (q (w 0xfe402c863d07f6 0x18f403587f0808b 0x1140e883f900b2 0xfec02c863700da) (w 0x162022c58f07f2 0x2f12036c3a7057a 0x236a022c04507f6 0x7643fa40d383b2)) (q (w 0x1142b180d303ce 0x9ac5d740d38b1e 0x16b40a18141007e 0x314c01f40d7880a) (w 0x196a07bc401080a 0x127c2e38d1d148e 0x3740a0411f893a 0x92c0a1811f0b9e))) (q (q (w 0x10c421b82c881bb 0x3bc679836714d6 0x8b411583230516 0x6f406b80f701ba) (w 0x44087816501f2 0x5a206bc401080a 0x1fc41a387f3012a 0x158c04180590c7a)) (q (w 0x2c72087c58f008a 0x177c326813f073a 0x8e2e885cb0046 0x1fc40878ba901ad) (w 0x1641a3863d0fe6 0x10c0d981bf0106 0x163c02284ff0ac6 0xd9c535408381a6))))) (q (q (q (q (w 0x97c19186cb01de 0x3e40de80dd045a 0x16b4444821f02ca 0x158c0df8ad1080e) (w 0x158c602840109fe 0x4fc13386ca81af 0x6f406e811f093a 0x13fc203816501f2)) (q (w 0x37622181bf0ac6 0x37443289fd1845 0x6fc60280d70886 0x23a06bc4ff0ac6) (w 0x3dc0de408f812a 0x110c047886502ca 0x8a047c1bf080e 0x2642008a6b01fe))) (q (q (w 0x3014047803f080e 0x13fc2b181bf01ae 0xfe5fd88d68047 0xfc09981170045) (w 0x158c069808303ce 0x10c2c780450366 0xfe1b0884e8047 0x20e03883e90349)) (q (w 0x10400282050efd 0x1062e08662800b 0xde4047c1091635 0x267c12c40958622) (w 0x57445c40999512 0xdc19e40d391a2 0x35dc41f40d78232 0x13ac0b68a9681bb)))) (q (q (q (w 0x18f4035880e81df 0x32da07bc3f900b2 0x10c07b410f85da 0x130c61e8c4081ef) (w 0x24040db82ab087e 0x16431b863d120a 0x4961fb811f946a 0x4a62108d8b1b59)) (q (w 0x355c07b83f90249 0xbfc6ab8a1e825f 0xfe402c80f7025e 0x36ac26885a681ef) (w 0x6fc07b81e300f2 0x1bc564407987f6 0x1e61fd8079199e 0x3de41a881f105d))) (q (q (w 0x1fec52283f50fcd 0x3dc0e187f90fda 0x169c649859d0736 0xac03785a30072) (w 0x168c16781bf07ee 0xe60df89b1037e 0xd6c190822d0f91 0x143455f83f707ea)) (q (w 0x25bc0c081110232 0x1e401c85a70b46 0xe60df8cf5037e 0x51c08c800d0449) (w 0x1e401d839317b6 0x1cc0c940f7837e 0x4ec09a80c10192 0x4be210805701fe))))))))) (q (q (q (q (q (q (q (q (w 0x20e07c8083001d 0x14740d080731555 0x4bc07f81351776 0x10841c6808300ae) (w 0x1c4442408387ca 0x4c621081a1071a 0x4ce1ee83e11109 0x2eec02e81110049)) (q (w 0x1c406f812e804b 0x4c41c68885004a 0x3dc04181330842 0x4ba012c1bf00f2) (w 0x68452e80df00ba 0xe346c0805d80e2 0x17206fcd910842 0x4a41c686b107c2))) (q (q (w 0xe401280df0a9a 0x151c07b81bf00f2 0x1766b18226804b 0x32c26485f71b9d) (w 0x37e0d280ff0276 0x5040828e5d020d 0x7b406f80ad031e 0x2e0c57a8c710432)) (q (w 0xe5c1b583f700ba 0x5c40b68421071a 0x5455d8c30815b 0xfe402c863b0f1e) (w 0x1e41c68b8315ea 0x89a06fc17102da 0x5c405680df18de 0x3dc1fb802b02da)))) (q (q (q (w 0x6fc21080250a8e 0x2a8421840ad80f2 0x1cc07f813501bf 0x108405681a103fa) (w 0x2b62a381bf00f2 0x17fc32182990e3d 0x1aa4360836f06ee 0x1ef43e683a70d5a)) (q (w 0x29843d98a430dde 0x1adc1888ae1123a 0x2372083c4d50d42 0xd1c35b878f1622) (w 0x4c61f283f90253 0x174c2df85cd19a1 0x2b8448e86a90cc6 0x1d2c4ab87af0262))) (q (q (w 0x41c2a0814b1512 0xc441078591082e 0x864358855b03da 0x4cc5c18c710012) (w 0xf741f08bb71a92 0x9405683b907ca 0xe41fb802b0a8e 0xfe4036402581ee)) (q (w 0x6a43a286ef06b2 0x1b65b68e470fae 0x241fc83970251 0x41e15e8e1c815b) (w 0xc44056806d15c1 0x4cc5c18c7103da 0xf8441d8bb71a92 0x1e41dc83e507ba))))) (q (q (q (q (w 0x9407b83f70056 0x18ec6be878e80db 0xfe402c80091706 0x10841c680f70322) (w 0x2b603c81bf00da 0x89c01b805d1851 0x4ec4ca80ca80bb 0x5c40d0819b0ada)) (q (w 0x2b4038805d001a 0x6fc036842100f2 0x3e4651809c80bb 0x1e4036805d0222) (w 0x5d46f1405d837e 0x44407c800f00e2 0x160c5dd80c4801f 0x10c45c3897d00e6))) (q (q (w 0x146428e84610a0a 0x25f4065405780ae 0x35445c1406d832e 0x20c09786a31776) (w 0x4ec28c84f100da 0x266c1cb805701fe 0xfdc210838d001e 0x10841c6800f002a)) (q (w 0x3dc0df80790072 0xb0402c400f80ba 0x280c37681b107f2 0x57454483110e9a) (w 0x54001892a802b 0x31c45c183f7020a 0x2a241308750802b 0x1dec4e586ef0f9a)))) (q (q (q (w 0x31c40ae8b831c12 0x4cc35880151132 0x20ec6a48d91066a 0xee41f283dd07c2) (w 0xac012805d001e 0xfd407b803907ee 0x3f40888142801f 0x8a40068142802b)) (q (w 0xe3407e8153002a 0x5431b8bc8802b 0xbb402c81bf00f2 0x71c358400f801e) (w 0x146200acd6d18e6 0x492012c10315ba 0x540e383f905e6 0x1e401c800f0406))) (q (q (w 0x17630f82aa80af 0x18dc31d882f166a 0x15c41483f900b2 0x1e4101801505e6) (w 0x213a02bc039001e 0xd1c31b884d00ba 0x15c17983f900b2 0xe403c8203002a)) (q (w 0x17620b8057801e 0x297c5b689b50cc5 0x1a8428a406d90a6 0x1b45f886b70b8e) (w 0x213430785a90b62 0x1b618889b30c76 0x1b4041c3f900bd 0xabc37980dd0abe)))))) (q (q (q (q (q (w 0xac1f183d1054a 0x15c1dc807907ee 0x3c40d8039108e 0x3ec19a402b80ba) (w 0x1765ef8149111e 0x1b65028d850b61 0x20c31d884d03b6 0xfd41f983f91366)) (q (w 0x15c007802b18e6 0xe4007803d0057 0x18ec59a8902807b 0xfd402c83f300da) (w 0x3c00a803d07f2 0xaaa036c0570072 0x15c03682af05e6 0x3c0e3815080db))) (q (q (w 0x1b4061806d0056 0xabc155402b8072 0xf601e82ff00ae 0xfcc01d839300b9) (w 0xac1fa803d002a 0x1e41fb81bf00ae 0x6e200ac039001e 0x1adc264865b18ce)) (q (w 0x108411683430682 0x6fc03c838d05fe 0xc9c317402b802a 0x10bc2d582290556) (w 0xf7c1a081530056 0x8bc0df82ff0842 0x5603c8015071a 0xae42781c7105d)))) (q (q (q (w 0xfe402c8637023e 0x54007803907ee 0xae01589048077 0x54015810f0075) (w 0x198a007c039001e 0x240200ac2351a2a 0xe402c863d00d6 0x3e1fc800f008a)) (q (w 0x2222015c11918f1 0x2dac53040398232 0xfec007403b8a66 0x1fc40f38900801f) (w 0x1254060403d91ae 0x48444440458192 0x1fa40ea882480af 0x10f4528405d9a4a))) (q (q (w 0x1cc03884310012 0x1b60df8b468013 0x1b4038c5a70ac5 0x1b602b800f037e) (w 0x1b4039c5a70e41 0x1b602b800f037e 0x15c00781bf00e5 0x15ec0cb802a80e7)) (q (w 0x3fc004402b8b42 0xdc06b81470282 0x1cc08c802b0ac6 0x15c00781bf00da) (w 0x242d383d28013 0x2602b800f037e 0x782015cde51201 0x1f72036ce111aae))))) (q (q (q (q (w 0x3c0df856308ce 0x1ce004845d00ae 0xdc3908d571c21 0xde02b800f00e6) (w 0x1b602b800f00d9 0x50400480ff0301 0xdc0df806d0232 0x6fc0368119004a)) (q (w 0x3622003c037000e 0x124c1f786330c26 0x35c0a382651aea 0x358c4c28431008a) (w 0x50407f84c901c2 0xf4c39080370232 0x6fc00785630012 0x77a003c057000e))) (q (q (w 0x101c02c863d189e 0x260078113022e 0x241462783270271 0x16431e86371202) (w 0x962038a35080e 0x3c08b80430365 0x7ac0344025804a 0x2440128d37189e)) (q (w 0xf2003c009000e 0x164007863d00d6 0xe94003c007080e 0x2e144ca8abc8013) (w 0x17405c4025822e 0x168c0078089004a 0x6fc00485a7037e 0x1e00381dd000e)))) (q (q (q (w 0x1ac0158635007d 0x1a243384009801e 0x18d4482402589be 0x130c035802b0012) (w 0x26003800f0ac6 0x13040f080bb0fb9 0x26003800f0012 0x1c2010c0211541)) (q (w 0x352a01bc00f037e 0xa3c02c403d8012 0x18d431e80e1007f 0xf40158009006e) (w 0x3302003c00f000e 0x1ac00340098d2e 0x1ac6648e1c800f 0xae1fc8dfc801f))) (q (q (w 0x147427584410f1d 0x96201bc00b0a32 0x19d43ae86d30772 0xf62cc89630f16) (w 0x19d433b8b271251 0xb9c25783188087 0xae41298223079e 0xd541ab829b061a)) (q (w 0x1f1c3ae8745145a 0x10c4f486ad12c6 0xd244878873118a 0x1c25986a50a8e) (w 0x10e416800f11b2 0x28b435784ab15fd 0x26e43aa87bd0b32 0xd2464e874313ca))))))) (q (q (q (q (q (q (w 0x1c25989230d4a 0x28b2022c00f11b2 0x1c3aa87bd1602 0x396a02bc6a5001e) (w 0x15c4f283570572 0x1e5c2ee405d8692 0x112c12a85c303fe 0x10543ac89570d5e)) (q (w 0x15c4f2835700ba 0x1574494803d0956 0x231402183370ab2 0x151c1a4890f008a) (w 0x236400384b31246 0x8fc02c4043801e 0x1772022c25105d6 0x231462682550b86))) (q (q (w 0x196c0228caf180e 0x24a40ff80310f2e 0x174c22584ab0902 0x19e42cc86750cee) (w 0x255c4dc86ad0d5e 0x1d543ac875b13ca 0x12cc4918547121e 0x11600788d9000e)) (q (w 0x26e402b84ab0b31 0x176003874313ca 0x19d42e287ab00ad 0xf4369801d0956) (w 0xae412986df0e52 0x243c4398311189a 0x1c259892300ba 0xc941a4800f11b2)))) (q (q (q (w 0x2044084884c803b 0x33240a28059080e 0x12ac32d85e108be 0xf419f80f1068a) (w 0x248c00e88c5180e 0x3c46c80070966 0x18ba00ec2d1020a 0x258c255887d172e)) (q (w 0x288c126867702e6 0x8bc00e89291ae2 0x10c25989230a8e 0x236412c829b0772) (w 0x1a941a48045145a 0xeda00ec00f000e 0x18f400a8da30612 0x12ac02c8a4310fa))) (q (q (w 0x1ab44b183ff0f7a 0x93433b83c902e6 0xc44948d711446 0xee44878873195e) (w 0x11451682590536 0x12cc491805d0d4a 0xd2400788d9000e 0x9045df4015803a)) (q (w 0x1c6b88a23049a 0x762a3800f11b2 0x1f44369850f0289 0x21340848811003a) (w 0x9b46648059080e 0x196c36585ed04de 0x28b416881050a8e 0x9641dc86a50692))))) (q (q (q (q (w 0x7600788d9000e 0x258c33b803d1251 0x151c00a801d0956 0x11402184b31246) (w 0x5600788d9000e 0x1b2200ec3c108d1 0x257447940319376 0x10e2068256807b)) (q (w 0x11648f8639124d 0x32e202bc2e90cb1 0x256a02ec68f07ce 0xf0454440698a8e) (w 0x1b646f88b5126a 0x25b2038c3c10131 0xa9c00b4073820a 0x1ba43aa83ad04f6))) (q (q (w 0x1c4c38a893f0e92 0x4340858989024e 0x2c8444740799636 0x9e4073408389be) (w 0x15f405e40898742 0x27604d83888123 0x1b7c376832d0705 0xb74021836d0e9a)) (q (w 0x47439640ad85c2 0x2f60bf831a8173 0x30618789f70095 0x632061c61b10f5) (w 0x147c2a181611622 0x2c238856713b6 0x243c43980bc818b 0x16c420189ac817b)))) (q (q (q (w 0xe8464385348193 0xb1409140cb917a 0x1d544e580cb01af 0x232c06488a10236) (w 0x11c423189ad14ee 0x32e03585b11352 0x39ca06ec54f0f35 0x2ae42188b870932)) (q (w 0x186c4d484710e7a 0x37441085b114a6 0x29dc13988a9114e 0x16c44d4847108c6) (w 0x37441940e18192 0x1d5408d81d711fa 0x3c61d083ad0e8e 0x146c21684991571))) (q (q (w 0x4142a384d50186 0x1de40d58b4b0a6e 0x5741d6874d0dda 0x186c2318a7704e6) (w 0x30e18885b11352 0x3c406180d711f9 0x32c06480e10622 0x26a4139846308e2)) (q (w 0x1ac2d889ad14ee 0x3240358db68193 0x35e03580448197 0x1ac05f80c907b1) (w 0x16ac3c740e18192 0x49a078c0970136 0xcb4373807d05c2 0x5429382d9048e)))))) (q (q (q (q (q (w 0x130c12187f30a96 0x13cc07884a50956 0x2c6c2da8df90862 0xef41dd831106ea) (w 0x2044439890f0132 0x123200ac15d012a 0x7da07bc0f1093e 0x1d1c4c983ad046e)) (q (w 0x3fc0d140f993ca 0x11e4218805b00ca 0x2d3202dcdf9170e 0x3dc02dc05b052e) (w 0xee404a8811002a 0x1d6200ac15d0132 0xd438385db08a6 0xcb416c86df0a4e))) (q (q (w 0x10cc121898f00fa 0x129425484ab0986 0x1e403d805b00f6 0x18e4407890d10de) (w 0x2546648059002a 0xee418883751636 0xefc6dc83bd0776 0x566dd815d0132)) (q (w 0xb843a48c3f0395 0xc444c481270e26 0x1c1c36f403582ba 0x3e40278755065a) (w 0x129426187f3006a 0x2464408843101e2 0xdd4188890f10e6 0x2641de83bb00b2)))) (q (q (q (w 0xd623185b502ba 0x1b7c04387550e0d 0xeb419680790e8e 0x180c232890d10de) (w 0x16d46fc80350c72 0x434085801508c6 0x26458d83bb077a 0x36ec664815d012a)) (q (w 0x32403580d706ea 0xc7c06580e10622 0x11a00ac0c900d6 0x26c3af40359cd2) (w 0x27846b984a709d6 0x5342f78db914d6 0x16c4031800b0296 0xde0828036808f))) (q (q (w 0xdd418880471636 0x34141d6405b817e 0x16da032c7490f5a 0x105435686ab0a4e) (w 0x19d403287570f7e 0xef450e85730da6 0xc4404c83b90776 0x11c31c886f06ea)) (q (w 0x18c20180bf00b6 0x35c320806b0b62 0xc7c06480cb002a 0x2c1a00ac06b0192) (w 0x373a023c01500d6 0x222439e85191916 0x16c4589893d050e 0x5741ba8b1b020a))))) (q (q (q (q (w 0x100c054831106d2 0x1ac0238dcb127a 0x100c45a4047802a 0x19617281f480b7) (w 0xb4c04e8a4d0efd 0x27da03cc4710016 0x373c0bb84eb055a 0x18d42598945042a)) (q (w 0xd4054837500f2 0x11c40058dcb127a 0x5403580471b4e 0x5603580151a4e) (w 0x272c4fc8a2f0ff9 0xf043aa87570e8e 0x112423d8660808f 0x1b242cb8751009e))) (q (q (w 0x1de44dc87cd1696 0x100c036874d0e8e 0x23f4695815d1482 0x13e46589350782) (w 0x27e41d583d50d89 0x1b63aa87570e8e 0x1b142a3821502ed 0x22d402187470f9a)) (q (w 0x1b45ff8c030806 0x183430a861704e6 0xf0402c804f08e2 0x247c46589350c7a) (w 0x17e403585b1122a 0x255c59986aa809f 0xce430b85970f0a 0x149c29086410d7e)))) (q (q (q (w 0xb9a03cc54d0f82 0x1aac2ec81e9095a 0x1f4c4dc89570b2e 0x190416880790faa) (w 0x15343e085210c7a 0x26e419c859680f3 0x10543ab875b13f2 0xf2c290852700f2)) (q (w 0x3d452487c10792 0x2304320854d0806 0x18f402c867710be 0x85443040799186) (w 0x208a043c00b01de 0x854043852d15ee 0x22f423884031142 0x230c31e805900f2))) (q (q (w 0x13c2fc806b119a 0x16ac2184079802a 0x86a064ca530b6a 0xa1c30a80c90312) (w 0x2a9412981f68193 0x1d1437789891326 0xef41dd831112fe 0x118c06440cb8132)) (q (w 0x17e4065877b1696 0x3e43aa40c980b2 0x3861ba8127082a 0x88c170828f0ff5) (w 0x7a4357852703fe 0x3243e3854b0a92 0xef440c80e10196 0xdd404c80950776)))))))) (q (q (q (q (q (w 0x16420188b70622 0x364c48b88830c7a 0x1ac2d888ff1242 0x1e400a804f0bf2) (w 0x2a441bf872a8193 0x2924455804d0526 0x1dac038812d008e 0x19dc0ae854d1482)) (q (w 0x170c15440478782 0xdd45ec80eb0eaa 0xf0433b88f5114e 0x11e53380468197) (w 0x1ac06480350196 0x1e400a804f0bf2 0x9e40a580988193 0x86c27580ef152e))) (q (q (w 0x2b8a065c00b042a 0x52c34d80e18b6a 0x1b043eb86ef0756 0x32c45b8b8d0782) (w 0x185430b840304e6 0x11bc03184710c1a 0x16c402780790192 0x22a2027c01500d6)) (q (w 0xf403880798806 0x22fc00a890b1212 0x13c480863d00b2 0x100c38c403d80d6) (w 0x185c139806d17fe 0xf4238860d0c2a 0x242c31e83c100b2 0x16c402788bf1202)))) (q (q (q (w 0xda201ec01500d6 0x1ac6e58307008e 0x4dc0058dce808f 0x2c1c71880471baa) (w 0x17e400a806b0b62 0x3ac03c4047807a 0x19dc2ea83c100b2 0x2404482890b143e)) (q (w 0xf402388bf1212 0x36d401ec01500d6 0x11200ac06b002a 0x2f2023c06b007a) (w 0x554227810d030e 0xa54524875702b2 0x2f6403880eb003a 0x37c405f831106ea))) (q (q (w 0x541e080470cee 0xc7c035803d1b6e 0x2a4a00ac06b007a 0x1ac00a803d836a) (w 0x1ac6e58935008f 0x20ac413880e809f 0x1c62358aa280db 0x2b6203cc403116d)) (q (w 0x1e205ec4bf0042 0x9e441a814d0132 0x248431e8059017a 0x13c0358047119a) (w 0x2444154047802a 0x204c0e988b080f3 0x2c1c4c080bb0806 0x69c69380c5127a))))) (w 0x2ee6e880a88123 0x256583815d012a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1728663),(2,8855450586807476281456),(3,33),(4,136903493329049),(5,1794187),(6,869281600038428811),(7,1917121),(8,657604719695413264),(9,164713282907300581937537245383196120678425),(10,614085966415834492645188829215),(11,247603725516224686323537100806),(12,326710122738502948880034163708071736770591),(14,309521584070535900715809177632),(15,123707273224246),(16,201),(17,9664471073),(18,136903493304434),(20,8671005648120498241600),(21,1581159),(22,126458870882400),(23,129207382007942),(24,309514329630174497402702463008),(26,126456119107681),(27,128657558159383),(28,1253511),(29,309521584070553929409513275418),(30,139104396034273),(31,16174424110),(32,111829918476949987696984103),(33,52174531574135881825906638357912756270),(34,136355147202680),(35,5030634326839851907238620110782495),(36,567608602161276513951392656056229189337105),(37,129207382008016),(39,5030513006900325796270197740666911),(42,1966267),(43,1085497266528444589),(44,1425454),(45,136351186878518),(46,9335137998011993661554),(47,95668115750942),(48,1622167),(49,1035952173807517870),(50,4169401060404111015953),(51,132506923409594),(52,1032508792483144760400063987738),(53,231),(54,8892366595144202551320),(55,15101075613),(56,129207717421206),(57,14295121943),(58,1445724207648178236),(60,9335088452916654948380),(65,139102516600946),(66,14942074387581001416719),(67,8670956105228210118714),(68,41875103907943641952497364479131246614),(69,66800900107524870496313370),(70,15100797085),(71,16926990841650492131721241),(72,2821370976906236824731540552396675010160492575),(74,4868347813513987418783875315523609),(76,299616248522722925113529073690),(78,1080960127635415152),(80,114859537981668596111482906),(81,5760432126539998129641394700165135),(83,139104932823154),(84,131956831862838),(86,86062899969516624201809365889015948418143135778086922),(87,136901345615986),(88,940931148534666677368243314720),(89,1349350269887736214376938461898709597021224982),(90,6369300603218489616740098515394584),(91,1139543212646965297),(92,1346594981489491974),(93,16108011574),(94,16175079581),(95,128658296979510),(96,1139543212648259784),(97,344406966280501673232989610478444386451487),(98,9335110970919221674142),(99,309504657079788835163043348512),(103,16980582641),(104,864775251229229120),(105,8043645209524696244251),(106,139103993290866),(107,16644915320),(108,34456525915544701768908806),(110,29319808766378283138105373),(111,14228750486),(112,1085487920276807834),(114,1080944732324888602),(115,19647258430245742634549270),(116,134150821666930),(118,131951999467550),(121,2398324453952576544793),(122,9150449853955188408377),(131,12952363047),(138,1139540462795399282),(141,792358098593123057195991621664),(145,5132046387853694033956232042569760),(147,19647110820264355939172366),(150,37783211921946417352228890),(155,9298240006267967594631),(158,1085496717510680690),(175,14942272559708702466054),(177,1966273),(179,132505379897483),(187,1058466873409618054),(190,2398346975798534291481),(192,15101231313),(193,1288144944296615962),(197,1787984033285242952),(202,72846451587898731352277106),(204,132503030833198),(206,129207314366578),(207,7859114700806605160595),(218,139103657795805),(219,16174424199),(221,120410215088278),(224,27505276271257128777539606),(226,136354877866031),(231,284745856294081232413839851546),(246,1017933924792713330),(247,120408737988662),(248,1393949039022681677936019624959045249339228186),(249,120406926319730),(256,1747451636638908488),(259,16108011567),(260,123708548587665),(264,10847144907794660253702),(266,129207314538631),(267,194620672491619),(269,94018043199622),(270,74962293205176722878677106),(271,124804368777350),(273,14905419600110310195234),(276,99515601338502),(280,940931153109499728499986358304),(285,160949132097927575430135726094),(288,623996742093032377856596467912),(289,240188176272882659873069162527),(290,9298276029017134923869),(295,8634112174819372351602),(300,11806461178467179749408),(302,1121528812595151024),(308,123709018349721),(316,1135012671697158205),(318,1020159315623764066093530308640),(319,10994736881380184383498),(320,3579439764158967585178246059538173872339894287),(322,14942272545964605792262),(323,129207784300683),(324,1139543212648112304),(326,389299645075102643614248539636182877913105),(327,16174669969),(330,309519768837001462063827255318),(331,16174882955),(334,47688082829932397421023843468236267546),(335,1414190210337841178),(336,15053047625036465766440),(341,132506990280849),(344,106394327518120775443513376),(345,129758144094347),(355,581900130853547714323231867041),(357,37783174906860529969782809),(361,16107921555),(365,15089702383366206349318),(367,123616834470152191827386402),(369,1860004240370647054),(371,2271877479334687806636249575604240),(379,33853944816845430664527916),(382,16108011679),(384,626470506329994821430339289232),(385,1080978273536753806),(386,309514329630138468605683499040),(391,1139543212648259793),(394,9335065932172088287346),(397,15053106169082507141192),(398,129207314808974),(399,128658297323616),(403,132506922918027),(404,2312442301262406305528384630046738),(406,14351814606019314769930),(407,114859759342597481028821024),(408,14351832620417824284678),(409,15705358495),(430,136903493369970),(431,9187564045425672831090),(434,4442323119933164259420824033566753),(436,131956832157786),(449,963203790936997240536834424849),(450,517249969361716922252418954640481151582236),(451,871585958248666644077842006032),(453,131951999377438),(455,1121528812058190005),(463,981886975428763675),(464,981886983817388059),(472,126456119361560),(483,124259512238194),(486,46848273857038281074794513),(493,1032479775902164654429017956383),(527,1013393482733314071),(567,1085496717980950733),(571,129207382007922),(578,309514329630138465305336471574),(581,8892344074953620176926),(582,74962293200719308109021382),(587,129207314342035),(603,132506252296334),(620,1522266157712302098),(623,14295916658),(625,581898015011903361951812608114),(628,14698569842),(630,14161174642),(631,120410684416114),(634,1139543212648169641),(638,931043344219167655751412285492),(662,542278794823679445675146977338),(689,1008911880251637793),(696,9298240006267967611082),(707,124258908258418),(717,80274080784414),(722,1085491220019667089),(725,14295441555),(726,129208120270962),(727,15705358563),(728,15436898419),(740,129207314751630),(747,1139527814250438770),(755,2398324453952106733582),(761,76171514195260713998024819),(766,126035128862779262621941786),(771,1139543212648005808),(784,139103993176234),(785,1058469622188466321),(786,136905372475561),(787,37783211994004011390222378),(789,9187564032779745624237),(799,1121528812326428718),(814,309519467786282299260091490318),(818,544759813427198308464242081834),(820,134705409843314),(821,7708093146764150929878369727389722),(822,124259109650546),(824,134154512908402),(832,13724918087124272185396),(835,139104933027954),(838,139104664330354),(845,76170591763467142023053466),(846,9335169523759611019379),(857,86446239720617418101612566),(868,12987070831177367224352),(879,14315123789751604543522),(883,15089887040847405711394),(884,3449143),(885,3481903),(886,3514655),(887,3547451),(890,3481873),(891,4464548965583463874585),(903,3547421),(908,9150593972441799458873),(911,277331515939561726010775109666),(914,1139527816330846322),(916,3186983),(917,262473513392659557448776220682),(920,3383599),(922,1139547611030405333),(925,11806208971389213605905),(926,14631379059),(931,3383611),(932,3416379),(936,14020088509750865256508),(937,711649014735487006),(942,3547457),(943,1053968766440915078),(947,1035908187906162790),(949,309520072249192106574746091552),(952,3187027),(956,3514715),(966,1116972981198831736),(977,945855989319712920),(978,1035907086716248113),(980,129207314366606),(982,3416435),(999,9298194926832661831741),(1000,76473708761179823500034248),(1008,1720343),(1022,94905288935630121780789279),(1034,842271545871089778),(1043,132506251927705),(1064,1139540463198052466),(1067,1704071),(1068,36573843362462369485094944),(1070,819735405792378934),(1072,837749804301860922),(1074,864771402066083904),(1076,981864992377716826),(1077,596758433233301089616807788576),(1078,1008886590141939808),(1084,1135039612953632910),(1088,123617277192009961460531234),(1092,1228935),(1095,139102516559986),(1097,1116998272919207993),(1099,309514329630138468605683433504),(1100,1228883),(1102,139103389261938),(1113,12282126450),(1124,9335038901779036323954),(1180,126453434687504),(1182,16108011694),(1183,3383583),(1184,309512515282083774287235506198),(1186,9150621011629736509529),(1188,10551947470165694996502),(1191,129206374768782),(1195,3449209),(1196,121509726716039),(1202,8486484160886587252763),(1206,14295416946),(1207,123709085106290),(1209,594245071879327059109264850984),(1210,129207382008018),(1212,120960977551474),(1214,14228791441),(1215,3547423),(1216,8855301932278463569979),(1217,8670956108524597166144),(1219,16108011627),(1220,10551947470165694996494),(1225,11437526296992653131814),(1226,14027399318),(1227,132505379881158),(1228,10551974489564368805902),(1233,4665493998454194643506903682244640),(1236,1139543212648317130),(1238,626472622171607639805522198643),(1240,16175079584),(1244,3514721),(1247,9298167939323516395550),(1248,940939013525403965817992208413),(1251,309521584070549411513952895005),(1253,3383643),(1256,37783396492986989851140125),(1259,1134987379708313724),(1265,29319845722916825407553568),(1266,3383607),(1270,19647073926779507122053142),(1271,1022612221130992629449635618845),(1273,1292563883072208918),(1274,2547999),(1276,3416445),(1279,711654509541597217),(1282,76473450479738993033724076),(1284,3416411),(1285,13960290446),(1286,569510452340436130371662635030),(1288,16712106041),(1294,8486340029205837258813),(1298,19647110820264355939139598),(1299,37782916774043986778521632),(1308,1058457525076836406),(1312,2535585955985303143781221217329166),(1313,3383667),(1316,37783211921949166198521888),(1321,132506923581645),(1327,9298275992726473170974),(1328,13651153631026661179442),(1330,34758831188952601950732314),(1333,16174973137),(1334,129207784136843),(1339,1139543212648317098),(1340,1666466560019808306),(1342,1139544862318485724),(1343,9150449851754554531870),(1349,15100747921),(1352,11806479223652350337056),(1353,16175079644),(1355,129207314825370),(1356,1085496717980688557),(1365,14228750535),(1366,123709890977992),(1371,9298240006262598221958),(1372,9150670557827942711496),(1375,121510330515570),(1378,1121530463741853896),(1385,1121508470824583282),(1386,1139539913039519898),(1387,9150449851753615007760),(1388,123709018407069),(1389,129207314809030),(1392,1116991675178483832),(1395,27808651491856696322809878),(1396,309504657042854804172140847118),(1401,9150593986731289845789),(1405,16443416726),(1409,9298244509318241820880),(1410,10551803340134145040406),(1411,131956831895610),(1412,12765709902292852490266),(1414,1562812850090295378),(1415,122105197422654854925770786),(1416,134705946779861),(1417,139103993348301),(1419,129207784259659),(1421,16926990841650492131721238),(1423,819754099772031030),(1429,129207314808967),(1432,6715326496793754263686),(1435,309517654397557380915957006361),(1439,1085496717913841799),(1445,12765561280205473407007),(1470,32947139632030936394186758),(1475,139103053611165),(1476,9150422813657874776121),(1480,11806353092076122865689),(1486,127008761102510),(1488,132506990485703),(1500,27808651527870649867649046),(1502,1058470170803429519),(1504,10551947455322220896270),(1509,1139543212648186057),(1510,29319845686869884500394006),(1511,13959831687),(1513,63475173277808086433841299),(1515,1932061834408574990),(1516,96718677800160054364004384),(1523,1139539913106628796),(1533,1302631),(1535,11806479192865622130720),(1537,11806479192865622065184),(1540,131956831944768),(1541,98416425255046),(1545,7084346957107501006992),(1546,986403230916870298),(1550,136903493353653),(1554,126456051449903),(1558,11806208973588706598929),(1560,8670987639222433071242),(1562,1121528813467541680),(1563,129206845006024),(1569,129207784661162),(1571,129204025663563),(1573,8855446083206707806350),(1574,11437499272096421175334),(1579,9530122315),(1584,129207784546474),(1585,8597011493599088656532),(1592,837768498281513018),(1597,9335169526511208620205),(1609,1135028616763613340),(1610,8892141388779454971934),(1612,1085496717980590253),(1615,8892141388778314014750),(1616,126454440779806),(1619,8043618185727237677083),(1620,1139547610761617589),(1621,128658296782878),(1623,1053941280395296874),(1624,132506252443860),(1628,1139544862318485692),(1629,9298140884736309698590),(1630,1466515),(1632,136905573703833),(1636,15705358383),(1638,69518842685763405895426071),(1640,1035926881885814886),(1641,131956831666206),(1644,16175079457),(1645,11806208974138932191257),(1648,126456790499358),(1650,16711614581),(1657,132506923409578),(1660,132506251944089),(1661,1135044011469906035),(1672,129206576586894),(1677,132506722246832),(1683,16108044518),(1684,9150404801458388541468),(1692,136905372278929),(1713,1171591),(1716,74960116241692341310070841),(1720,9298212975316300472413),(1726,1058470171944370350),(1728,981883686357368922),(1731,2398328957001978265617),(1737,9298140900131283918875),(1746,11585046203638290464813),(1747,131956832206944),(1752,8486484144393913065499),(1754,138554170458236),(1755,128658297012282),(1757,128658297274458),(1759,8707921663066107158703),(1763,981871590654828571),(1765,136355549855864),(1767,1080990364205138054),(1768,16108011703),(1774,1058466322915270815),(1782,128658297061440),(1784,15705358519),(1785,126456319918127),(1787,138553901154351),(1789,9150670557278186627245),(1793,76473450479738993235148974),(1795,126456722620463),(1797,1499182),(1799,2312442299146564760276648040136722),(1810,11437526317883373985814),(1814,1302574),(1815,105564860842038),(1816,138554573111420),(1821,16926990787607296603275286),(1822,1010272715659251607974130942004),(1823,76473708761182573486997692),(1827,309521584070553912365539541018),(1830,8486340029207381065789),(1831,123709756670152),(1837,1531950),(1841,309512515282083774287235506190),(1844,1499271),(1846,10551803340134145040398),(1853,136905372278937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x24431a8079101d 0x2ea03ccb07077e 0x57404a80790132 0x2c1c0d380c506d2) (w 0x1ac0238e311a4e 0xba023c04f002a 0xb2c02d402f8ad2 0x23f2027c059102e)) (q (w 0x39b44e0807b063a 0x1d544e58747127e 0x11a02dc75713f2 0x247c31e88cb009e) (w 0x28c736404f80d6 0x1b143eb897f0e1e 0x196430b8a930a8e 0x53402d8c2d05a2))) (q (q (w 0x209c54588330ff2 0x232c1e084bf009e 0x1042027c015008e 0x151c549405b80ea) (w 0x1e64fc86bf00eb 0x1e43df40918eae 0xb4468d85d30d56 0x21ac30b8091082a)) (q (w 0x1e625f86771712 0x16a048c40301e9 0x9e4048886b0c2e 0x12fc02c8079104e) (w 0x1af403588c30c7a 0x11c0278677002a 0xe041d8889280f3 0xa7c0ae83848123)))) (q (q (q (w 0x113c10582f7030a 0x255c2cf86ab09a2 0x121c2d1874713f2 0x1d642a384fb0b72) (w 0x292402d87550eae 0x69c048801d17fe 0x19dc2fc86410b1e 0x1d436140918782)) (q (w 0x19dc601875713f2 0x318c2fa40958782 0x162c64981050a1a 0x11c45de40998d66) (w 0x25fc04c831d00c6 0x185c30e86c10fae 0x16c432c859f0cb6 0xdac1e086770d7a))) (q (q (w 0x24404a84bf05a2 0x1ac00a804700f2 0x1d45244095809e 0xf040488827012a) (w 0x1ac027867700f2 0x35c027c047002a 0xdd420180be80eb 0x1642cf85471492)) (q (w 0x36dc1e08cc9097e 0x1ac02780750cee 0x1c7a027c047002a 0x100c054407590ee) (w 0x1e649e8dcb06ea 0x1df40ae814d0ac1 0x113c17b818b053e 0x1d1c4ab86ab0c86))))) (q (q (q (q (w 0x1d543ac85b9090e 0x2ffc524805b09f6 0xf044c38079003a 0x13c6e58677160e) (w 0x1ac00a858f008e 0x23440618e2e802b 0x37b44d489ad08e2 0x238445c806b0b62)) (q (w 0x1ac00a8c09002a 0x11c40708824803b 0x22e40a580d3029a 0x540358ded1812) (w 0x4340268b7c808f 0x6b41d68b090d7e 0x1bbc3bc87cd0356 0x1ecc3d88a4312fe))) (q (q (w 0xddc395404d8a9a 0xeb458486ab00a6 0x1c543a48a0912ae 0x112417b404f8e26) (w 0x16fc027818280a7 0x135426b804d0cc6 0x391c01d83c3078a 0x153420188a30622)) (q (w 0x19dc45c88d510c6 0x235c31e80590c72 0x1d1c3e686be809b 0xc4433283ad0a8e) (w 0x9cc30b84031146 0x234423886150c1a 0x22e42d88047009a 0x37b446f801d0cee)))) (q (q (q (w 0x5446b863d00b2 0xbc412404780d6 0x22e4069814d167e 0x270405e8824809b) (w 0x22e43a48a0913f2 0x22645868536809f 0x41403d84b708c6 0x13c38981ab035a)) (q (w 0x13446f801d0cee 0x30246f6804711a6 0xbda027c01500d6 0x1afc5a580a108fe) (w 0x20242a384470a4a 0x20944138a9315b2 0x27e44ab89c10d52 0x1c4c38a87491412))) (q (q (w 0x1aa202dc4bf0cee 0x255c40486ab0256 0x14dc4128777104e 0x12dc231889913a2) (w 0x6ac0d6810500f6 0x22e402785bf00b6 0x18e446f801d0cee 0x234c02688d70c6a)) (q (w 0x1ac6048ded008e 0x9cc096404f802a 0xbc30a854704f2 0x234459f84710096) (w 0x234c25f804d009e 0x19dc6048ded008e 0x22e446f801d0d7a 0x5603585b1002a)))))) (q (q (q (q (q (w 0x240200ec2371325 0xa24464402f80da 0x19c06f404795aa 0x13e082804d92da) (w 0x46c3aa893f0356 0x282c218405b9142 0x10d43e8406d92fa 0x16bc44e8a6b091a)) (q (w 0x20c0b3821c80f3 0x1e403388b31cd2 0x10d44b684308107 0x13602680788123) (w 0x25630d8bcb1571 0x242418480691525 0x1c4c3a483db0ffa 0x1a60ae83c11292))) (q (q (w 0x1c64b780710949 0x13b40888cbd17a5 0x21e412084b68133 0xca41aa40a1897e) (w 0x7436f40a39c4a 0x28c086832d01b2 0x104a00ec15b02ae 0x16e436040bb961e)) (q (w 0x151c36140c38b76 0x19c42d7867508ee 0x27e41d48309078e 0x31c2062c4e90e92) (w 0x228402e812305d6 0x36fc02340c98806 0x3241d08471061e 0x31ec201805b0296)))) (q (q (q (w 0x2c1c46580150c36 0x230c31e80591b6e 0x264430404780d6 0x12ac252885708ea) (w 0x26e40d7859700f6 0x7202dc54d0dda 0x1d0c2088a910796 0x16c403401d8eb6)) (q (w 0x228442f88c10026 0x230c31e80590806 0x11ec29840139b6e 0xcb428c820109aa) (w 0x165c2938521020a 0x22fc2a686c90026 0x228442f88c1017a 0x230c31e80590806))) (q (q (w 0x26e43bc88cb160e 0xe841cf815b003a 0x228442f88c1117a 0x230c31e80590806) (w 0x2182009c14b1196 0x2a5c3d484ef0136 0x36dc0a580130016 0x4e461863d00b2)) (q (w 0xf2c06d86e90145 0x39c58d8bb90e2a 0xa04171401d8356 0x9e441184110eaa) (w 0x14ca02dc8cd10be 0x15343898a091132 0x32621a8c368147 0x6b403d851d094a))))) (q (q (q (q (w 0x4144b68a6b0146 0x217c460854d003a 0x2f445f401d9196 0x18d431c805b003a) (w 0x100c07a80131142 0x36dc461863d00b2 0x5402388cd160e 0x19d4074401380d6)) (q (w 0x5ec296801d9492 0x4f40ce821504f2 0x69c238800b119a 0x22fc25f81948197) (w 0x3d400988bd0196 0x18f402c80470806 0x69c4618b071b6e 0x132009c01500d6))) (q (q (w 0xa745828047820a 0x57443f891515e6 0x13d2065c90911fa 0x1a3453e40d794d6) (w 0xa245358b8701b3 0x17457082eb09ea 0x6d44288cb081b7 0x4545d0899681c3)) (q (w 0x38406584710182 0x1646fd80db1066 0x372c022863d0c36 0x369a065c91f126a) (w 0x374201ac083006a 0xd601a81b51526 0x2f0461680a50b2d 0x12414e87570f06)))) (q (q (q (w 0x35a2041c3bf0a9e 0x34a402e85d701ae 0x229c455885b0106 0xdd438c8ad7194e) (w 0xa3c63d82b51126 0x4c01a80790bf2 0x3602041c06b002a 0x329c02e812305d6)) (q (w 0x6aa06bc15d0742 0x2dc20a4047808e 0x11c49f87550822 0xd403c808301ae) (w 0x1ac63d80150026 0x1e617882aa808f 0xd40d380470811 0x382023c06b002a))) (q (q (w 0xf402340838c36 0x18d450e404780d6 0x188455540b79302 0xc24139851d111e) (w 0x4143a383a90756 0x35e20880e70eaa 0x246c16f86491c79 0x129a06dc90d10de)) (q (w 0x25ca064c4a50192 0x152c3fa85270e76 0xac44be85990a92 0x39404e80c90956) (w 0x1e0420a80db0c6a 0x1c5449f89570eaa 0x36e1ba8d27127a 0x10d42188b8717cd))))))) (q (q (q (q (q (q (w 0x36c0d581050a3a 0xef405b8d270e4a 0x349c06b83b90776 0x369c054837502ba) (w 0x4c03580150196 0xee418a80b681b7 0x36c0da8d2701ae 0xda4054815d06ea)) (q (w 0x4c0658035008e 0x29aa01ac06b002a 0x170c32d8e3b00e6 0x1b9c3dc84fd0ba6) (w 0x1d5420a873b05a2 0xdd438a893f12ae 0x1ce048851c808f 0x364c0d58091820a))) (q (q (w 0xeec1de8046816f 0x2dc49f87550822 0x245c033828f0ff6 0x22dc1ba8d931106) (w 0x24bc31e80590806 0x32c6da89210c6a 0x1ac00a8013006a 0x18c20181ec806b)) (q (w 0x1ac06a80478b5e 0x5ea05bc015006a 0x4f40ce80cb83e6 0x18d4497800b034e) (w 0xd405b89211b6a 0x10c201ac01500d6 0x25b425580b79a22 0x1ec28e8597086a)))) (q (q (q (w 0xf6c32e81050f06 0x4c01a83c100d2 0x242412288fd002a 0x268a034c0350d7a) (w 0xa4c17340d78c7a 0x165c35380a5025a 0x1d5c3c18c030d92 0x216c2a6865d07b6)) (q (w 0xdf465388a71156 0x36e1e0837f06ea 0x148418d828d0b2d 0x170c16d88590a4e) (w 0x24fc0d7835700fe 0x1d6c4dc875513ca 0x2ffc3ab89f90186 0xa3c3f680910782))) (q (q (w 0x219c47a805900ce 0x2ffc3ab83db114e 0x69c06b864101b6 0x33cc55540918782) (w 0x414139896d0a3a 0x1d1c04880e70756 0xf0406d8bff0eaa 0x24632081a701ae)) (q (w 0x25b421a8a6b016d 0x1ec05bc1050a3a 0x23cc38c8e631282 0x16403484030122) (w 0x1ac009803501ae 0x1d5a034c015034e 0x2fc048cbd907b6 0x1146dd831f1be2))))) (q (q (q (q (w 0xf0400a806b00d2 0x12da034c013006a 0x16ac302821d012e 0xa3c336820b1572) (w 0x169c01089590b16 0x19c25f80bd1526 0x16435e8015017b 0x1ac009803501ae)) (q (w 0x300a06dc069034e 0x1ff41d580c31c1e 0x3343a489f90eaa 0x24fc1bf837506fa) (w 0x2624731875f0e26 0x57403d80970136 0x36c0228dbb0142 0xf0435e801500d2))) (q (q (w 0x4c01a80d700b2 0x2a2034c1a700d6 0xf046d384030122 0x4c01a80d700b2) (w 0x1a46e58369034e 0x10c2048c01500d6 0x25e010896d0606 0x250403d810512de)) (q (w 0x100c05483751cc6 0x1a41b48dcb0122 0x1ac0d380d700b2 0x1a601a8013002a) (w 0x1ea4277809b0f19 0x32a048c00b152e 0x24400581a7027a 0x247c022863d00b2)))) (q (q (q (w 0xdd42a3801c808b 0x8540f78979043a 0x76238800b033a 0x1a402283c10806) (w 0x1ac00a8013006a 0x1fc41e68c14808b 0x1462048c4c30976 0x87c277809b892e)) (q (w 0x11c403180911656 0x11402c863d0016 0x4c01a80690782 0x1ac023806b002a) (w 0x2ada009c01500d2 0x1af40ce821503e6 0x349c49e8015006a 0x1a403580130016))) (q (q (w 0x6740a580c48027 0x14ac05940358eae 0x41406888091126 0x34c15988d5009a) (w 0x228c30d88df11a2 0x235c31e80590806 0x2384009801500d6 0x20c46940458026)) (q (w 0x1ac00a88e1008a 0x315c57340458026 0x2dc023c54d090a 0xa646888b90052) (w 0x18f4034c0bd00b1 0x11435e802911a6 0x4c03588d7034e 0x4c0358c09002a)))))) (q (q (q (q (q (w 0xa603580131bda 0x138c58880e910c9 0x1164c187a90016 0x29ac4be8c4b12f1) (w 0x69c238831d008a 0xa400980151306 0xc7402281808107 0x540d380831306)) (q (w 0x4c6f680290026 0x311c362401380d6 0x1c00940158a6a 0x281415186068027) (w 0x161a014ce0314ee 0xeb2022c0031816 0x1bb43a481b1057e 0x1362041c7430e7e))) (q (q (w 0x246333866309f2 0x1b2050c08b12e9 0x35f44b240b3929e 0x2de2d880590c7a) (w 0x10c41cb8afb0d6d 0x33ec31e8a53101e 0x16c40148109020a 0xfe4007806b00b2)) (q (w 0x226401d40bd82c6 0x23d4490891f0a9a 0x41405e863d1afa 0x16c4014831100b2) (w 0x3c1fc80b702c6 0xaf41d6402980d6 0x20c38983590e92 0xc4405b80290356)))) (q (q (q (w 0x1ac1fc8059001e 0x18f40ce89648053 0xa402c814b00d6 0x65201dc00f07f2) (w 0x20e0d384e90142 0xe3c31282f519a1 0x1d9a050c35d04ba 0x25147268111001a)) (q (w 0x1b2402383db004e 0x1e0438981a70146 0x20c47a81ab127e 0xec31e80670142) (w 0xa41fc8059009e 0x360358163001e 0x254535808b01b1 0x34490804d0006))) (q (q (w 0x19c31e80830142 0x1ac1fc80590076 0x360148163001e 0xfe40068c2500b1) (w 0x2402006c3f700d6 0x1c035800d0056 0x1ac01588c2801b 0x37a006c00d004f)) (q (w 0xa6218843500c2 0xee006806f0741 0x115c04f82ef1a35 0x2b6c0258aad0412) (w 0x12fc0058b3f063a 0x12e0d3800d02c6 0xfdc20f802b1159 0x58c25f826900d6))))) (q (q (q (q (w 0x41c1ac402b801a 0x22da027c311075a 0x2a4c0da88211382 0x13c45383f700de) (w 0x1d2450489f90dd2 0xac0d587130e2a 0xec03583f7001a 0x9e0b1804b004e)) (q (w 0x162c26f87a3157d 0xfdc0378a93036a 0x19c02584bf04d2 0x340b1802700d6) (w 0x360078007034e 0x24c27785b11861 0x11c454b87a90b36 0x2e8456d400f8016))) (q (q (w 0x9e18780c10c36 0xfec035800d19c1 0xeac1398014801b 0x23d44618e4d1b62) (w 0x313402086aa8057 0x2c0a01dc3110cee 0x12fc727859f0bd2 0x12e15a84088083)) (q (w 0xd7a027c2cd00b1 0x325402c4061856a 0x20e64c805880df 0x162049c62300b1) (w 0xad44d6409f9b7e 0x28e15a8d7c8143 0x16205bc2b51825 0xad418040bd850e)))) (q (q (q (w 0x31615a8b9c8183 0x162065c2b300b1 0xad402f40d3842a 0x18e15a806280bf) (w 0x162002c00500b1 0x27402c405780ae 0x1e603c8058813b 0x162043c08700b1)) (q (w 0x4c669401d803a 0x57c1114059801a 0xc9411e8237077a 0x1bc62683a7075a) (w 0x1d5409189e50e8e 0x158c06e811b1036 0x20dc0138079108a 0x186c42088471092))) (q (q (w 0x183c23182730622 0x20fc2d880a11352 0x4c53f884b10a6 0x16430d8349001a) (w 0x17464f82aa81b3 0x210442389ff0ac6 0x1bc09140db8c36 0xefc024405d80ba)) (q (w 0x17440d8dc70a9e 0x1d5c31e80790fbe 0x9c42280db0236 0x2104423883f0bf2) (w 0x16406c861b001a 0x34009884b10a6 0x9cc30b8626804f 0x12623886150c1a)))))))) (q (q (q (q (q (q (q (w 0xf044df80071491 0x16c452f804910aa 0x20fc42a83c10622 0xd2453f80271082) (w 0x7202cc00d0026 0x20fc1e088530c7a 0x7600680131082 0x130c0078b2b06c9)) (q (w 0x2c00e89ff0ac6 0x4c420884b108e 0x52c04c400f801a 0x206c065829f043a) (w 0x215c30b848305ee 0x1d1c4fc86c513de 0x12ac29085270cea 0x35c52487550eae))) (q (q (w 0x17e45ff83050062 0x1ffc422884f14fe 0x211c1e088530dee 0x3c4df80071082) (w 0x4c427883f10aa 0x9c31a8059001a 0x3400983491096 0x760068c08801f)) (q (w 0x38b2013c2fd001d 0x3c2d880270142 0x166716800e8063 0x17602c800d1c0d) (w 0x254184888f14d5 0x134082800306aa 0x27941ba803101aa 0x9c02e811b0eaa)))) (q (q (q (w 0xc60038059038a 0x23d2026cbfb001d 0x19dc01d80490ea2 0x19aa024c5b10622) (w 0x25e4415814b0a8e 0x1be238813d033a 0x1b244a2811700e5 0x124033806f11ea)) (q (w 0x27e44ab89b90c7a 0x1d6c4f287471486 0xf043aa87570eb2 0x1646fb8df317b2) (w 0xdd40138031001e 0x1c007802d00ba 0x3c026891e801f 0x212c01e838a801f))) (q (q (w 0x340ca8068804f 0x290c4ab803b097e 0x1d543ac884f13ca 0x9c42a8bd90c6a) (w 0x2104425883f001e 0xd24006801314fe 0x4c425863d000e 0xb67168027801a)) (q (w 0x81c2d284bf0181 0x3c006802d036a 0x15540154031804e 0x20ac4d88ddd11ea) (w 0x1d1c4e589f9011a 0x12fc5ec87550eae 0x18f446188d71242 0x3401882fd005a))))) (q (q (q (q (w 0x3e0038027001e 0x340098e2d10a5 0x3c48f863d001e 0x17240278614801f) (w 0x1cd4218873d08e2 0x9e00785b11626 0x18d43f889390165 0xac50880648057)) (q (w 0x134c00189948057 0x324045849112fa 0x57401580e5013a 0x29c1ae83690a8e) (w 0x9c3438b0701aa 0x74669800f1b4e 0x12a001ce2d000e 0x81c001402b801a))) (q (q (w 0x9c0da80a68007 0xe1038003001e 0x11c409b857102ed 0x18d43fe8920804f) (w 0x2c6c38980190e92 0x57418880030356 0x141c2f9401986d2 0x41439e8519158a)) (q (w 0xc0138cd30032 0x2c1c00e800f0b62 0x6610380071c5a 0x2c16980d31b9d) (w 0x4142558096804f 0x1ec3c180470b2e 0xda42a6865d07b6 0x3b471883c1004e)))) (q (q (q (w 0xc583801d1b4e 0x104a00ec2070032 0x11da013c3c1006a 0x24c01387a5000a) (w 0x346048b07003a 0x160018e310032 0x2b14027866918c1 0x84038851900e6)) (q (w 0x860078019020a 0x1a0436080b100e9 0x154414986e70f72 0x540618c030aa6) (w 0x9cc50489f90eaa 0x24fc1b8836d0426 0x25244a081c10e26 0x141b4815d0042))) (q (q (w 0x30240768e310782 0x1a942fc800d160e 0x7400c8003001e 0x38b41a4800d0096) (w 0x66a001c007040e 0x83403b86b70676 0xfc34b81010b56 0x2f42188c7110c2)) (q (w 0x160068a530106 0x19c00ac35d0051 0x218407181ba8033 0x11c404380d30d36) (w 0x218200ec46f0016 0x5a010c5ab0072 0x266419783cb00fe 0x25fc4fc8cdb0e76)))))) (q (q (q (q (q (w 0x1e0c0ad81570eba 0x15342cb8bcd0f16 0x2cc400240178212 0x138428c83730112) (w 0x12ac31f885710c2 0x844038109002e 0x2f4218803f0fce 0x230442f834914a6)) (q (w 0x233400688b9117e 0x18f400e88bd107e 0xc00780cf1186 0x11ac04f8658800b) (w 0x1200bc61d096a 0xc2d880cf19f6 0x187c02b4005801e 0x185404d821a803b))) (q (q (w 0x2c23880d309ba 0x16ac01c89d68043 0x20641b9808e804f 0x238442a80271b26) (w 0x3444444027801a 0x294121402d90ca 0xf040ae8a41039e 0x185423187530a9a)) (q (w 0x86c008886910da 0x462d5802d0072 0x11c573804f162d 0x2344404854d0212) (w 0x1d5413e402d91a6 0x202c3a3854d0063 0xb4165880d016a 0x1d1c6d2402d8622)))) (q (q (q (w 0x1d5425784ad05ee 0xdcc5c88305166e 0x21143ef87ff0782 0xb442088471976) (w 0x19042fc803f0022 0x10c401084f30622 0x8401380cf19f6 0x33c0068cfb0862)) (q (w 0xc00b80050622 0x462d880bd001e 0x2482013c7470061 0x18f403188d71346) (w 0x33c00680050022 0x38b400780030b62 0x120c33e8052800b 0x225c3b589e3144e))) (q (q (w 0x9c1d382b704ea 0x23d418883c10a9a 0x230c46b89011242 0x33c002863d00c6) (w 0x19042fc800d0b62 0xc00c800f0006 0x30d2002c007001e 0x169c31f8e4f058e)) (q (w 0x16c45e4011897e 0xb61d0800d1172 0xb418887e11635 0x142c28286b706d6) (w 0x122c56c84310742 0x33c32085f919f6 0x5c2d381bf1526 0x142d88011097e))))) (q (q (q (q (w 0x38b4006800f0006 0xc0078017002a 0x18f406b88d6805b 0x346f98df70063) (w 0x28c0078003019e 0x299201ac02d0b62 0x203c0e783730572 0x33e431e88d71b62)) (q (w 0xd404682791be6 0x342d880cf0146 0xc0028007005a 0x3c0018019001e) (w 0x13ac3af400380d6 0xc69340058006 0x1ac655400f80d6 0x38b400680130006))) (q (q (w 0xb61a4824e8033 0xc01ac06b1991 0x33c00740198032 0x38b465540198032) (w 0x332400680130077 0x1428c403d8006 0x1ff46dd88890016 0x1d540828cab0e8e)) (q (w 0x33245ff82951c5a 0x346f680191b6a 0x160018db70622 0x27946dd803706b1) (w 0x300c0e7875502ba 0x2f5a01bc3110782 0x2b43a6815900fa 0x339433140438086)))) (q (q (q (w 0xdc3aa85c51486 0x24643f980431806 0xc44664890f10e6 0x3394360403786d6) (w 0x18041d387470f9a 0x242021c3110bf6 0x400d87ad1482 0x1dc41c182110e26)) (q (w 0x31a000c6df0e52 0x6e1e0827705ba 0x6188834f0001 0xcb4198807d15d1) (w 0x27d41c14049821a 0x1b7c000804906b2 0x24343f880430036 0x332401b863910de))) (q (q (w 0xdb41b583110782 0xfc002803b06e2 0x37b46db803d001e 0x332400c8db5001a) (w 0x1c001831f0006 0x167c2a382308003 0x1ff43a387550f9a 0x1046dd803b000b)) (q (w 0x37b400c8db5007a 0x36dc1888cc9001a 0x3c0008003097e 0x6007800119b2) (w 0x197200dc003005a 0xa4c170872b00fa 0x57418583ab03e2 0x36ec6b880270ffa))))))) (q (q (q (q (q (q (w 0x190448787f30036 0x36dc00c8db50782 0xfc000800d1bda 0x3c0018cc9007a) (w 0x2ffc1a68948805b 0x9c3ab87130ffa 0x36ec4b2854d0bfa 0xf0401686390036)) (q (w 0x37b46db80191b6a 0x6e01e800d0006 0x167c0cc8abf0c55 0x20440578caf004f) (w 0x9c668402d8c7e 0xb431c880f015e 0x574002817d0612 0x12fc020863f1b76))) (q (q (w 0xf04664801b063e 0x37b46db80191b6a 0xf4007800d0006 0xc19940018002) (w 0x600180011956 0x6fc01189b1063d 0xc664803f0002 0x22041504001801e)) (q (w 0x603580008007 0x160358e0b0152 0x222428c84e110b9 0x844538047020a) (w 0x16c405e88a1116e 0x40678cfb0862 0x140068013002e 0x290451c8614801f)))) (q (q (q (w 0x16c4007807b009e 0x4c06788b70782 0x228c4508005107a 0x5400088a9001a) (w 0x3441e8013002e 0x162a007c001000a 0x20c0088b1f0012 0x82c2cf863f019e)) (q (w 0xfc00b84bf0b4e 0x14006883d0026 0x26000800f003e 0x16c4057801d163d) (w 0x18fc2d3820b0012 0xfc00784bf003e 0x14006883d0026 0x160358e2d0002))) (q (q (w 0x1ac0028001017d 0x33ec60e8430800b 0x1c70580048013 0x12007c207000b) (w 0x4600680131942 0x600280011849 0x460358011080a 0x3a009c02b0009)) (q (w 0x37cc002400f80d6 0x33c6fb8004802b 0x540188011001e 0x16c4002800d0146) (w 0x3603580051992 0x10d410f80450a39 0x39a456988b3052e 0x19c008800f0026))))) (q (q (q (q (w 0x14664800d001e 0x16202800700d6 0x6002806b0001 0xfd400040058746) (w 0x3e72d8000801b 0x2008c0550001 0xa0c000401387ae 0x5e40a8000802b)) (q (w 0x200cc16f0001 0xedc000401b82d6 0x16002827e803b 0x200fc3fd0001) (w 0xed400040218802 0x9e1d780008047 0x2015cca90001 0x6c11440019532))) (q (q (w 0x81c00740198032 0xc341b683528037 0x186c013869c805b 0x332400d85b114ee) (w 0x39ec4074027801e 0x6c06780268063 0x4244f981ae804f 0xe2278002806f)) (q (w 0x2a5c3c8828511e9 0x298433184d5042e 0x49c3aa83511486 0x8e415c8415144a) (w 0x19dc31e886f0bf2 0x358c10d403b86ea 0x310c3d4800b09d6 0xc356400b952e)))) (q (q (q (w 0x1d543de82590d56 0xf2c524400386ea 0xbc196854d0dbe 0x2f04016815b0212) (w 0x2c47a81ad035e 0x24fc1ba85b10076 0x248433b800313ca 0x3c31e886f121a)) (q (w 0x67c3b3400b8c82 0xc9c0db802d80da 0x1fc41848105101e 0x2044c9835701e6) (w 0x2c03d82c10576 0xdd4128800313ca 0x248446b8cd10cee 0x294c437890d123e))) (q (q (w 0x9c320800f0c7a 0x3400d85b10002 0x3c612800f1942 0x3a01ec00f1992) (w 0x130c1c3403f8c7a 0xc2020c4ab097e 0x34e43f840318212 0x39ec66640438102)) (q (w 0x12ac01980aa808b 0xce17d865b04e2 0x1e4c10b8a790d75 0xcc46b8a0d1102) (w 0x2434437835506d6 0x1eb43f885eb04a2 0x1bd438a86e90e26 0x3c02181af0e2e)))))) (q (q (q (q (q (w 0x235c1ca8032808f 0x1bd4023834b144a 0xae402281af0e2e 0x34e43f885eb0466) (w 0x72019c00f0086 0xb5c1dc82c304e6 0xc2400688d7141a 0x1c5c37486eb06b2)) (q (w 0xcc01881af0e2a 0x33440218d390fe2 0x9c007803f1242 0x6c01e80010bf2) (w 0x33240078ca10b62 0x1c0078c25001e 0x261c88008803b 0x294c0798027901e))) (q (q (w 0x179c01340318b62 0x3c52980310582 0x235c425801d0b62 0xda013c00d0036) (w 0x1a5c660880f06e6 0xae415d8a5304ba 0x9c00782d10b62 0x235c425801b003a)) (q (w 0x186c0154027801a 0x9e00d801d004e 0x1d54398803b0585 0xb2015c375082a) (w 0xc240828327179e 0xd5c3f88041101e 0x2043d480f31326 0x3c425807b0582)))) (q (q (q (w 0x1d6c4dc875513ca 0x12016c375082a 0x42c08680510172 0x6bc093802b0442) (w 0x294c49f802d0016 0x16c400784150eaa 0x212c43785f90036 0x235c013891f06ea)) (q (w 0x2a002c921001a 0x3c00282d50576 0x3446b884b0036 0x21aa002c027123e) (w 0x38fc05b8675099e 0x29dc30d86071972 0x247c1ba80050026 0x16c400788d7004e))) (q (q (w 0x3400d801d045a 0x3c612800f0c7a 0x16003800f1992 0xdcc2f382b906ad) (w 0x96c20a400b8212 0x19dc1ba86ab0006 0x2c4078009123e 0x24fc4ab86e90eaa)) (q (w 0x21bc32081ad0e2a 0x3446b8921121a 0x140a5800f14a6 0xa0405d40098b62) (w 0x33441587cf010a 0x23d40db87670032 0x2043f884c3063a 0x17e4192800900f6))))) (q (q (q (q (w 0x21bc2d88a6d0c82 0x3446b8921121a 0x26002814b001e 0x247a001c6770005) (w 0x2c40780031cf6 0x6b438a893f0dd2 0x2484486886f0c82 0x9440a5800f11ae)) (q (w 0x4244e3802e8017 0x118c0d582bb1612 0x129449f89cb11ea 0x247c2618003063a) (w 0x1ec04080430fe2 0x2466882510016 0x21bc486892111ae 0x16c40008641001a))) (q (q (w 0x18f4002814b001e 0x30940078ca1001e 0x60078207001e 0x81c2d8802314ed) (w 0x33240008005001e 0x1c00f806b001e 0x381c00740018042 0x92002c06b0007)) (q (w 0x8ea004c4df0f46 0x324084837300f6 0x17c66488ad101e 0x3c0048a6b0c7a) (w 0x440358001003e 0xb044f64009800a 0x203c084823b0576 0x224c007863d115a)))) (q (q (q (w 0x7c004806b000a 0x402f800e800b 0x8400380050013 0x1840074005801a) (w 0x5c012400b8002 0x184c01c802908ea 0x334400a861f19e6 0x3c73d80af0c7a)) (q (w 0x440058001000a 0x3c2d680c48017 0x16ac10e40138002 0x130c19381b70192) (w 0x361c11d87f100f6 0x247c1ba8001000a 0x2ae2002c00f0c7a 0x1cc21584b50c3a))) (q (w 0x30940008005020a 0x4c008800f0006 0x1c00f80090016 0x401a800e8003) (w 0xd0042 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h95 h97 h103 h107 h108 h114
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3921,(R u1 Z9 1),(R u1 Z9 1)⟩,Z819,(R u127 (R u95 Z1595 95) 127),(R u55 Z2713 55)⟩,⟨⟨Z308,Z4014,Z308,Z308⟩,Z1053,(R u34 Z1916 34),Z2989⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,Z1229,(R u34 Z2135 34),Z3434⟩,⟨Z668,Z1413,Z2375,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3944,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z890 18),(R Z1658 u128 128),Z2787⟩,⟨⟨Z353,Z4034,Z353,Z353⟩,(R u18 Z1095 18),(R (R (R u103 Z2005 103) u111 111) u119 119),(R Z3016 u114 114)⟩,⟨⟨(R u107 Z556 107),Z4157,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1282,Z2235,Z3491⟩,⟨Z721,Z1445,(R (R Z2483 u108 108) u111 111),Z3817⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3966,(R Z190 u66 66),(R Z190 u66 66)⟩,Z952,(R u107 (R u103 Z1790 103) 107),Z2859⟩,⟨⟨Z400,Z4057,Z400,Z400⟩,(R u55 Z1148 55),(R u103 Z2046 103),(R (R Z3199 u61 61) u64 64)⟩,⟨(R Z613 u108 108),(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3575⟩,⟨Z778,Z1504,Z2598,Z3860⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3986,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z998 82),(R Z1850 u108 108),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4078,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1199,(R u107 Z2094 107),Z3324⟩,⟨Z638,(R u95 Z1373 95),Z2351,Z3632⟩,⟨Z794,Z1540,Z2679,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,Z823,(R u95 Z1600 95),Z2736⟩,⟨⟨Z328,Z4018,Z328,Z328⟩,Z1069,(R u98 Z1932 98),Z2994⟩,⟨⟨Z518,Z4139,Z518,Z518⟩,Z1235,(R u98 Z2152 98),Z3451⟩,⟨Z694,Z1429,Z2379,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3952,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z903 82),(R u34 (R Z1729 u2 2) 34),Z2794⟩,⟨⟨Z377,Z4041,Z377,Z377⟩,(R u82 Z1113 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z565,Z4161,Z565,Z565⟩,(R u18 Z1293 18),Z2241,Z3498⟩,⟨Z725,(R (R Z1470 u31 31) u61 61),Z2488,Z3830⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3973,(R u1 Z200 1),(R u1 Z200 1)⟩,Z963,(R u34 Z1810 34),(R u55 Z2866 55)⟩,⟨⟨Z404,Z4062,Z404,Z404⟩,(R u95 Z1160 95),Z2053,Z3221⟩,⟨(R Z617 u108 108),Z1341,Z2330,Z3591⟩,⟨Z782,Z1513,Z2636,Z3866⟩⟩,⟨⟨⟨Z247,Z3998,Z247,Z247⟩,(R u82 Z1009 82),(R u103 Z1880 103),Z2946⟩,⟨⟨(R u65 Z449 65),Z4093,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1212,(R u107 Z2102 107),Z3333⟩,⟨Z648,(R u95 Z1384 95),Z2359,Z3641⟩,⟨Z804,Z1546,Z2690,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3935,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z1629 u31 31) u64 64),(R Z2749 u119 119)⟩,⟨⟨(R u103 Z335 103),Z4025,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1076,(R u98 Z1942 98),Z3001⟩,⟨⟨(R u107 Z542 107),Z4145,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1248,(R Z2166 u108 108),Z3460⟩,⟨Z703,Z1436,Z2448,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3958,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2805 u114 114)⟩,⟨⟨Z383,Z4046,Z383,Z383⟩,(R u82 Z1121 82),Z2031,Z3112⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,(R u18 Z1305 18),(R (R Z2297 u47 47) u61 61),Z3536⟩,⟨(R (R Z750 u31 31) u47 47),(R u95 Z1484 95),(R (R Z2538 u97 97) u114 114),Z3840⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3978,(R u1 Z211 1),(R u1 Z211 1)⟩,Z970,(R u34 Z1815 34),Z2901⟩,⟨⟨(R u1 Z411 1),Z4069,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1182,Z2057,(R (R Z3225 u125 125) u128 128)⟩,⟨Z625,Z1355,Z2335,Z3602⟩,⟨Z786,Z1528,(R (R Z2646 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,Z1021,(R u103 Z1892 103),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z459,Z4101,Z459,Z459⟩,Z1218,(R Z2115 u97 97),Z3341⟩,⟨Z653,Z1399,Z2364,Z3697⟩,⟨Z810,Z1550,(R Z2695 u114 114),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3939,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z859 65) 82),(R u95 Z1634 95),Z2776⟩,⟨⟨(R u103 Z344 103),Z4030,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u18 Z1083 18),(R u103 Z1985 103),Z3010⟩,⟨⟨(R u107 Z547 107),Z4153,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1265,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3465⟩,⟨Z716,Z1440,(R (R Z2460 u47 47) u64 64),Z3800⟩⟩,⟨⟨⟨Z176,Z3962,Z176,Z176⟩,Z934,(R u103 Z1779 103),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z387,Z4050,Z387,Z387⟩,(R u55 Z1136 55),(R u103 Z2042 103),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z599,(R u82 Z1323 82),Z2307,Z3559⟩,⟨(R u95 Z762 95),Z1500,(R u34 (R u18 Z2560 18) 34),Z3849⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3982,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z982 18),(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4074,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1191,(R Z2086 u43 43),(R Z3229 u128 128)⟩,⟨Z632,(R (R Z1367 u31 31) u59 59),Z2342,Z3616⟩,⟨Z790,Z1535,Z2656,Z3881⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4010,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1038,(R Z1903 u97 97),Z2968⟩,⟨⟨Z486,Z4129,Z486,Z486⟩,Z1225,(R u34 Z2125 34),Z3399⟩,⟨Z664,Z1404,Z2369,Z3739⟩,⟨Z815,(R u127 (R u95 Z1588 95) 127),Z2700,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3922,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z820,(R u127 (R u95 Z1597 95) 127),(R u55 Z2716 55)⟩,⟨⟨Z314,Z4015,Z314,Z314⟩,Z1058,(R u34 Z1917 34),Z2990⟩,⟨⟨(R Z510 u66 66),Z4136,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1230,(R u34 Z2137 34),Z3437⟩,⟨Z670,Z1424,Z2376,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3945,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1666 1) 34),Z2788⟩,⟨⟨Z356,Z4035,Z356,Z356⟩,(R u82 Z1103 82),(R (R u103 Z2006 103) u111 111),(R Z3017 u114 114)⟩,⟨⟨(R u107 Z557 107),Z4158,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1283,Z2236,Z3493⟩,⟨Z722,Z1447,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3818⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3967,(R Z191 u66 66),(R Z191 u66 66)⟩,Z953,(R u103 Z1791 103),(R u55 Z2860 55)⟩,⟨⟨Z401,Z4059,Z401,Z401⟩,(R Z1150 u31 31),(R u103 Z2047 103),(R (R Z3200 u61 61) u64 64)⟩,⟨(R Z614 u108 108),(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3578⟩,⟨Z779,Z1507,(R u55 Z2601 55),Z3861⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3987,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1000 82),Z1852,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4083,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1200,Z2096,Z3325⟩,⟨Z643,Z1375,Z2356,Z3635⟩,⟨Z795,Z1541,Z2680,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3930,(R u65 Z28 65),(R u65 Z28 65)⟩,Z824,Z1606,Z2745⟩,⟨⟨(R u103 Z330 103),Z4019,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1070,(R u98 Z1936 98),Z2995⟩,⟨⟨Z524,Z4140,Z524,Z524⟩,Z1236,(R u98 Z2160 98),Z3452⟩,⟨Z695,Z1430,Z2380,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3955,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z906 82),(R u98 Z1735 98),Z2795⟩,⟨⟨Z378,Z4042,Z378,Z378⟩,(R u82 Z1115 82),Z2011,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z575,Z4162,Z575,Z575⟩,(R u18 Z1297 18),Z2242,Z3521⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1471 u31 31) u61 61),Z2511,Z3833⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3975,(R u1 Z205 1),(R u1 Z205 1)⟩,Z964,(R u34 Z1811 34),(R u55 Z2869 55)⟩,⟨⟨Z405,Z4063,Z405,Z405⟩,(R u95 Z1163 95),Z2054,Z3222⟩,⟨Z618,Z1343,Z2331,Z3593⟩,⟨Z783,Z1515,(R (R Z2641 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨Z262,Z3999,Z262,Z262⟩,(R u82 Z1010 82),(R u103 Z1881 103),Z2948⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,(R u107 Z2103 107),Z3335⟩,⟨Z650,Z1394,Z2361,Z3654⟩,⟨Z805,Z1547,Z2691,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3936,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1630 u31 31) u64 64),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u103 Z336 103),Z4026,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u18 Z1077 18),(R u98 Z1943 98),Z3003⟩,⟨⟨Z543,Z4147,Z543,Z543⟩,Z1251,(R u107 Z2211 107),Z3462⟩,⟨Z705,Z1437,(R (R Z2456 u47 47) u64 64),Z3774⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,Z917,Z1746,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z384,Z4047,Z384,Z384⟩,Z1126,(R u103 Z2039 103),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z593,Z4166,Z593,Z593⟩,(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3540⟩,⟨(R u95 Z756 95),(R u95 Z1485 95),(R (R Z2539 u97 97) u114 114),Z3841⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3979,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z971 18),Z1824,Z2904⟩,⟨⟨(R u1 Z414 1),Z4070,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1184,Z2063,(R (R Z3226 u125 125) u128 128)⟩,⟨Z628,(R (R Z1363 u31 31) u59 59),Z2337,Z3613⟩,⟨Z787,Z1529,Z2647,Z3876⟩⟩,⟨⟨⟨Z288,Z4007,Z288,Z288⟩,Z1023,(R u103 Z1893 103),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z460,Z4124,Z460,Z460⟩,Z1222,Z2117,Z3385⟩,⟨Z654,Z1400,Z2365,Z3733⟩,⟨Z812,Z1551,(R Z2696 u114 114),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3940,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z862 65) 82),(R u95 Z1637 95),Z2781⟩,⟨⟨(R u103 Z345 103),Z4031,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u18 Z1087 18),(R u103 Z1988 103),(R Z3012 u114 114)⟩,⟨⟨(R u107 Z548 107),Z4154,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1268,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3467⟩,⟨Z718,Z1441,(R Z2461 u64 64),Z3810⟩⟩,⟨⟨⟨Z184,Z3963,Z184,Z184⟩,Z935,(R u107 Z1780 107),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z391,Z4051,Z391,Z391⟩,(R u55 Z1139 55),(R u103 Z2043 103),(R (R Z3123 u108 108) u128 128)⟩,⟨Z605,(R u82 Z1325 82),Z2309,Z3560⟩,⟨(R u95 Z767 95),Z1501,(R u34 (R u18 Z2561 18) 34),Z3854⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3983,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z983 18),(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4075,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1192,(R Z2088 u43 43),Z3317⟩,⟨Z633,(R u95 Z1368 95),Z2343,Z3618⟩,⟨Z791,Z1536,Z2667,Z3895⟩⟩,⟨⟨⟨Z300,Z4011,Z300,Z300⟩,Z1043,(R u34 Z1906 34),Z2969⟩,⟨⟨Z489,Z4130,Z489,Z489⟩,Z1226,(R u34 Z2128 34),Z3412⟩,⟨Z665,Z1406,Z2370,Z3741⟩,⟨Z816,(R u127 (R u95 Z1589 95) 127),(R u55 Z2701 55),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3923,(R u65 Z24 65),(R u65 Z24 65)⟩,Z821,(R u127 (R u95 Z1598 95) 127),Z2732⟩,⟨⟨Z317,Z4016,Z317,Z317⟩,Z1059,(R u34 Z1918 34),Z2991⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,Z1231,(R u98 Z2148 98),Z3439⟩,⟨Z671,Z1426,Z2377,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z901 82),(R u34 (R u1 Z1668 1) 34),Z2789⟩,⟨⟨Z363,Z4036,Z363,Z363⟩,(R u82 Z1107 82),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3071⟩,⟨⟨(R u107 Z558 107),Z4159,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1288,Z2239,Z3495⟩,⟨Z723,Z1452,(R (R Z2485 u111 111) u128 128),Z3820⟩⟩,⟨⟨⟨Z194,Z3971,Z194,Z194⟩,Z961,(R u107 Z1792 107),(R u55 Z2863 55)⟩,⟨⟨Z402,Z4060,Z402,Z402⟩,(R u95 Z1157 95),Z2051,(R (R Z3201 u61 61) u64 64)⟩,⟨(R Z615 u108 108),(R u82 Z1334 82),(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨Z780,Z1509,(R u55 Z2607 55),Z3863⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3988,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1007 82),Z1872,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4085,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1202,Z2097,Z3327⟩,⟨Z645,(R u95 Z1379 95),Z2357,Z3637⟩,⟨Z796,Z1542,Z2681,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3931,(R u65 Z29 65),(R u65 Z29 65)⟩,Z828,Z1617,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z331,Z4020,Z331,Z331⟩,Z1072,(R u98 Z1937 98),Z2997⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,Z1239,(R u98 Z2161 98),Z3456⟩,⟨Z700,Z1432,Z2381,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3956,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z907 82),(R u98 Z1736 98),(R Z2802 u114 114)⟩,⟨⟨Z380,Z4044,Z380,Z380⟩,(R u82 Z1119 82),Z2026,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z587,Z4163,Z587,Z587⟩,(R u18 Z1302 18),Z2276,Z3524⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1473 u31 31) u61 61),Z2525,Z3835⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3976,(R u1 Z206 1),(R u1 Z206 1)⟩,Z967,(R u34 Z1812 34),Z2897⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,(R u95 Z1169 95),Z2055,Z3223⟩,⟨Z621,Z1344,Z2332,Z3595⟩,⟨Z784,Z1516,(R (R Z2642 u119 119) u123 123),Z3873⟩⟩,⟨⟨⟨Z275,Z4000,Z275,Z275⟩,(R u82 Z1011 82),(R u103 Z1882 103),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4097,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1216,(R u107 Z2106 107),Z3337⟩,⟨Z651,Z1395,Z2362,Z3661⟩,⟨Z807,Z1548,Z2692,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3937,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1631 u31 31) u64 64),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u103 Z341 103),Z4028,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u18 Z1081 18),(R u98 Z1944 98),Z3004⟩,⟨⟨Z544,Z4149,Z544,Z544⟩,Z1259,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3463⟩,⟨Z714,Z1438,(R (R Z2458 u47 47) u64 64),Z3794⟩⟩,⟨⟨⟨Z160,Z3960,Z160,Z160⟩,Z922,(R u107 (R u103 Z1777 103) 107),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z385,Z4048,Z385,Z385⟩,Z1129,(R u103 Z2040 103),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z594,Z4167,Z594,Z594⟩,(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3546⟩,⟨(R u95 Z758 95),(R u95 Z1487 95),(R u34 (R u18 Z2551 18) 34),Z3847⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3980,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z974 18),(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4071,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1187,Z2064,(R (R Z3227 u125 125) u128 128)⟩,⟨Z630,(R (R Z1364 u31 31) u59 59),Z2339,Z3614⟩,⟨Z788,Z1532,Z2652,Z3878⟩⟩,⟨⟨⟨Z293,Z4008,Z293,Z293⟩,Z1025,(R u103 Z1894 103),Z2965⟩,⟨⟨Z472,Z4127,Z472,Z472⟩,Z1223,(R u34 Z2119 34),Z3395⟩,⟨Z657,Z1401,Z2367,Z3735⟩,⟨Z813,(R u127 (R u95 Z1583 95) 127),(R Z2697 u114 114),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3942,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z864 65) 82),(R u95 Z1638 95),Z2782⟩,⟨⟨(R u103 Z346 103),Z4032,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u18 Z1088 18),(R u103 Z1991 103),(R Z3013 u114 114)⟩,⟨⟨(R u107 Z551 107),Z4155,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1271,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3488⟩,⟨Z719,Z1442,Z2476,Z3813⟩⟩,⟨⟨⟨Z185,Z3964,Z185,Z185⟩,Z937,(R u107 Z1781 107),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z395,Z4055,Z395,Z395⟩,(R u55 Z1142 55),(R u103 Z2044 103),Z3177⟩,⟨Z608,(R u82 Z1328 82),Z2320,Z3572⟩,⟨(R Z772 u111 111),Z1502,Z2594,Z3858⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3984,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z984 18),(R u98 Z1838 98),Z2912⟩,⟨⟨(R u65 Z434 65),Z4076,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1196,(R u107 Z2091 107),Z3318⟩,⟨Z634,Z1370,Z2344,Z3619⟩,⟨Z792,Z1538,Z2670,Z3896⟩⟩,⟨⟨⟨Z302,Z4012,Z302,Z302⟩,Z1046,(R u34 Z1910 34),Z2971⟩,⟨⟨Z497,Z4131,Z497,Z497⟩,Z1227,(R u34 Z2131 34),Z3417⟩,⟨Z666,Z1407,Z2371,Z3745⟩,⟨Z817,(R u127 (R u95 Z1592 95) 127),(R u55 Z2703 55),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z822,(R u127 (R u95 Z1599 95) 127),Z2733⟩,⟨⟨(R Z323 u39 39),Z4017,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1065,(R u34 Z1922 34),Z2992⟩,⟨⟨Z513,Z4138,Z513,Z513⟩,Z1234,(R u98 Z2151 98),Z3445⟩,⟨Z693,Z1427,Z2378,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3951,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z902 82),(R u34 (R u1 Z1669 1) 34),Z2793⟩,⟨⟨Z366,Z4040,Z366,Z366⟩,(R u82 Z1109 82),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3087⟩,⟨⟨Z559,Z4160,Z559,Z559⟩,(R u18 Z1290 18),Z2240,Z3496⟩,⟨Z724,(R (R Z1469 u31 31) u61 61),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3823⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3972,(R u1 Z195 1),(R u1 Z195 1)⟩,Z962,Z1799,(R u55 Z2865 55)⟩,⟨⟨Z403,Z4061,Z403,Z403⟩,Z1158,Z2052,Z3220⟩,⟨(R Z616 u108 108),Z1337,Z2329,Z3589⟩,⟨Z781,Z1510,Z2623,Z3864⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3997,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1008 82),(R Z1875 u39 39),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4091,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1205,Z2100,Z3328⟩,⟨Z646,Z1381,Z2358,Z3639⟩,⟨Z797,Z1545,Z2682,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,Z830,(R (R Z1628 u31 31) u64 64),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u103 Z333 103),Z4024,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1074,(R u98 Z1938 98),Z2998⟩,⟨⟨Z539,Z4143,Z539,Z539⟩,Z1247,(R u98 Z2163 98),Z3458⟩,⟨Z702,Z1433,Z2435,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3957,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z910 82),(R u98 Z1739 98),(R Z2804 u114 114)⟩,⟨⟨Z382,Z4045,Z382,Z382⟩,(R u82 Z1120 82),Z2029,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z588,Z4164,Z588,Z588⟩,(R u18 Z1303 18),Z2285,Z3525⟩,⟨(R (R Z749 u31 31) u47 47),(R u95 Z1475 95),(R (R Z2537 u97 97) u114 114),Z3837⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3977,(R u1 Z207 1),(R u1 Z207 1)⟩,Z969,(R u34 Z1813 34),Z2898⟩,⟨⟨(R u1 Z408 1),Z4065,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1178 u119 119),Z2056,(R (R Z3224 u125 125) u128 128)⟩,⟨Z622,Z1349,Z2333,Z3596⟩,⟨Z785,Z1525,(R (R Z2645 u119 119) u123 123),Z3874⟩⟩,⟨⟨⟨Z282,Z4005,Z282,Z282⟩,(R u82 Z1012 82),Z1886,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,Z1217,Z2109,Z3339⟩,⟨Z652,Z1398,Z2363,Z3670⟩,⟨Z808,Z1549,Z2693,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3938,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R u1 Z840 1) 18),(R u95 Z1633 95),Z2753⟩,⟨⟨(R u103 Z342 103),Z4029,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u18 Z1082 18),(R u98 Z1948 98),Z3007⟩,⟨⟨(R u107 Z545 107),Z4151,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1260,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3464⟩,⟨Z715,Z1439,(R (R Z2459 u47 47) u64 64),Z3799⟩⟩,⟨⟨⟨Z172,Z3961,Z172,Z172⟩,Z926,(R u103 Z1778 103),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z386,Z4049,Z386,Z386⟩,(R u55 Z1133 55),(R u103 Z2041 103),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z597,(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3553⟩,⟨Z761,(R Z1498 u125 125),(R u34 (R u18 Z2557 18) 34),Z3848⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3981,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z981 18),(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4073,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1190,Z2083,(R Z3228 u125 125)⟩,⟨Z631,(R (R Z1366 u31 31) u59 59),Z2341,Z3615⟩,⟨Z789,Z1533,Z2655,Z3879⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4009,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1032,Z1898,Z2966⟩,⟨⟨(R Z484 u2 2),Z4128,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1224,(R u34 Z2122 34),Z3397⟩,⟨Z659,Z1403,Z2368,Z3737⟩,⟨Z814,(R u127 (R u95 Z1586 95) 127),(R Z2699 u114 114),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3943,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z866 65) 82),(R u95 Z1640 95),Z2783⟩,⟨⟨Z347,Z4033,Z347,Z347⟩,(R u18 Z1094 18),(R u103 Z1997 103),(R Z3015 u114 114)⟩,⟨⟨(R u107 Z554 107),Z4156,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1280,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3489⟩,⟨Z720,Z1443,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3816⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3965,(R Z188 u66 66),(R Z188 u66 66)⟩,Z940,(R u107 (R u103 Z1789 103) 107),(R u55 (R Z2829 u39 39) 55)⟩,⟨⟨Z398,Z4056,Z398,Z398⟩,(R u55 Z1145 55),(R u103 Z2045 103),(R (R Z3198 u61 61) u64 64)⟩,⟨Z612,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3574⟩,⟨Z777,Z1503,(R u55 Z2595 55),Z3859⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3985,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z997 82),(R u98 Z1841 98),Z2922⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1197,(R u107 Z2093 107),Z3321⟩,⟨Z637,(R u95 Z1372 95),Z2345,Z3620⟩,⟨Z793,Z1539,Z2678,Z3897⟩⟩,⟨⟨⟨Z305,Z4013,Z305,Z305⟩,Z1048,(R u34 Z1911 34),Z2978⟩,⟨⟨Z498,Z4132,Z498,Z498⟩,Z1228,(R u34 Z2132 34),Z3432⟩,⟨Z667,Z1412,Z2374,Z3756⟩,⟨Z818,(R u127 (R u95 Z1594 95) 127),(R u55 Z2704 55),Z3919⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
