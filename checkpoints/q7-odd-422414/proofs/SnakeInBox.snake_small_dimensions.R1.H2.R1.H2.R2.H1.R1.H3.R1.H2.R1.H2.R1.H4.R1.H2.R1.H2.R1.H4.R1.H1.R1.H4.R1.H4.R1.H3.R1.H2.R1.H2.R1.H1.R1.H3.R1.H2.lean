import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 90119) (lf 16308936883) (lf 995415378645057692) (lf 3309933)) (node (lf 1771031555610981269512) (lf 680003) (lf 136904835915977) (lf 524318)) (node (lf 121506840682645) (lf 15906611405) (lf 65428660052019) (lf 14630469696)) (node (lf 3825541159) (lf 7852433491) (lf 576527829761228860) (lf 131957099724906))) (node (node (lf 10134610055) (lf 16443220149) (lf 4722803383716721328160) (lf 9664200720)) (node (lf 10403094675) (lf 127007486173319) (lf 130307900334283) (lf 1335354)) (node (lf 53328528793625) (lf 113813011087502) (lf 8121131093) (lf 16241279043)) (node (lf 32438747504683) (lf 4353854988144777674774) (lf 8658034785) (lf 32438747504683))) (node (node (lf 1138699) (lf 11511308765289616048152) (lf 1089999767986790562) (lf 10201071640)) (node (lf 47830836387863) (lf 1663051) (lf 132507057627309) (lf 16643981347)) (node (lf 88521156264080) (lf 114912858316945) (lf 2039929) (lf 15435874390)) (node (lf 7315234829) (lf 67626206978123) (lf 3326245) (lf 7315234829))) (node (node (lf 112709673787531) (lf 35738222026781) (lf 127558852821190) (lf 10469531676)) (node (lf 32437673631771) (lf 129207314768011) (lf 62129722695761) (lf 524346)) (node (lf 1482921) (lf 8855446076609772716176) (lf 1007723) (lf 133055940280416)) (node (lf 35737416622125) (lf 53332555816989) (lf 3162443) (lf 35737416622125)))) (node (node (node (lf 9518817198302440800262) (lf 3825639475) (lf 6510338127) (lf 3309941)) (node (lf 114910844559501) (lf 1745097) (lf 136904835670185) (lf 14630469662)) (node (lf 8117414157133615939724) (lf 61028331806795) (lf 134706483716307) (lf 15435874368)) (node (lf 7046897705) (lf 7852433429) (lf 1056863) (lf 136355548954736))) (node (node (lf 13355901063) (lf 12416508055) (lf 15101296800) (lf 123154966773776)) (node (lf 12013723795) (lf 7047028807) (lf 129758144315562) (lf 13825064995)) (node (lf 35736342732825) (lf 53331750412361) (lf 136905641320629) (lf 123159127523406)) (node (lf 129204227498123) (lf 48934106603545) (lf 8657838145) (lf 129204227498123))) (node (node (lf 10403029131) (lf 16711622825) (lf 958565) (lf 119856968712216)) (node (lf 10268893319) (lf 99739700883462732043010058) (lf 7584211051) (lf 548910)) (node (lf 352291) (lf 132506252353743) (lf 66527500640313) (lf 16643981398)) (node (lf 15906218155) (lf 4501428942383386017818) (lf 3244331) (lf 15906218155))) (node (node (lf 1171471) (lf 4362575917) (lf 1908841) (lf 123155772080156)) (node (lf 32437673615371) (lf 5436448843) (lf 4722875450107657584688) (lf 14630469690)) (node (lf 1876149) (lf 50033618214931) (lf 8255332443) (lf 15704342629)) (node (lf 62126769446959) (lf 6510321749) (lf 3162451) (lf 62126769446959)))) (node (node (node (lf 1204363) (lf 3825639445) (lf 6376087583) (lf 3187075)) (node (lf 7674638247921714299016) (lf 125358554317000) (lf 1925227) (lf 15435874334)) (node (lf 52228882915343) (lf 4058707078566841466894) (lf 134156727894226) (lf 16643981376)) (node (lf 15637749927) (lf 16443482325) (lf 974959) (lf 15637749927))) (node (node (lf 9740205152083120300038) (lf 101167016493206) (lf 1859683) (lf 131951059927056)) (node (lf 14161436819) (lf 7047159881) (lf 7584194667) (lf 15033720928)) (node (lf 35736342700049) (lf 62127843434513) (lf 1117027413064843444) (lf 128656685744206)) (node (lf 1417261) (lf 66526426882121) (lf 3350935) (lf 1417261))) (node (node (lf 11476787339) (lf 67624059232299) (lf 2007269) (lf 131951596797976)) (node (lf 101715631349897) (lf 129206509478091) (lf 7449960551) (lf 15033172014)) (node (lf 1400995) (lf 123709085556881) (lf 4722911483302723125304) (lf 128657491050586)) (node (lf 15906218125) (lf 120960977617098) (lf 3277113) (lf 15906218125))) (node (node (lf 25840603750411) (lf 12684984476) (lf 66527500754985) (lf 128653330300956)) (node (lf 85772310036618) (lf 7315628109) (lf 1085497268139327664) (lf 15435874362)) (node (lf 56628003266567) (lf 133604958691475) (lf 8255135803) (lf 16241279077)) (node (lf 62126769446929) (lf 123709890978005) (lf 3228003) (lf 62126769446929)))) (node (node (node (lf 2617368583) (lf 12148170901) (lf 1843297) (lf 9663922192)) (node (lf 5570207763) (lf 47834057990151) (lf 4501501009324950700106) (lf 16643981342)) (node (lf 35736342749213) (lf 114363102478534) (lf 133605831098546) (lf 15033172035)) (node (lf 15637881001) (lf 65426915254343) (lf 1056881) (lf 15637881001))) (node (node (lf 110511187435657) (lf 35737953443865) (lf 106994141370980030466244642) (lf 10200793112)) (node (lf 99516339658901) (lf 15638077641) (lf 110016382146554406048989228) (lf 16107044899)) (node (lf 88521223381137) (lf 62128917192777) (lf 7986896999) (lf 14630469718)) (node (lf 4094042157) (lf 66526963769369) (lf 3195173) (lf 4094042157))) (node (node (lf 13624500363) (lf 549471593488007194) (lf 4353927054535982596134) (lf 10940022812)) (node (lf 828746454143238280) (lf 129206375243915) (lf 7449927727) (lf 15704342574)) (node (lf 1384611) (lf 132505178546321) (lf 16712106168) (lf 15369764960)) (node (lf 495422350444281870) (lf 120410617757850) (lf 3227973) (lf 495422350444281870))) (node (node (lf 113809185431687) (lf 576496490458251296) (lf 108807751456828358694338600) (lf 286750)) (node (lf 1286173) (lf 15906480331) (lf 1990771) (lf 16643981370)) (node (lf 127004935774343) (lf 133055538421906) (lf 7852499005) (lf 128658296356966)) (node (lf 131953275011216) (lf 121510733389981) (lf 3211625) (lf 131953275011216))))) (node (node (node (node (lf 155655) (lf 16308920467) (lf 1008927826794610844) (lf 3211631)) (node (lf 2951695242168969052168) (lf 811075) (lf 136904835915945) (lf 548894)) (node (lf 6936696433977169445004) (lf 15906480269) (lf 4501537042520553046098) (lf 15033172032)) (node (lf 7046766631) (lf 6241853525) (lf 1056891) (lf 133056611369066))) (node (node (lf 11208351879) (lf 1515699) (lf 4722803383716452892704) (lf 113259361976336)) (node (lf 12013707411) (lf 113263121064070) (lf 130307900137643) (lf 524323)) (node (lf 35736342749201) (lf 1712209) (lf 8121131061) (lf 16643981379)) (node (lf 58827831877675) (lf 4353854987594686316566) (lf 8658034753) (lf 58827831877675))) (node (node (lf 5033385995) (lf 12416622745) (lf 827491) (lf 10201096216)) (node (lf 47830836371475) (lf 50033081294923) (lf 1080994218402152652) (lf 16644333688)) (node (lf 123156108116120) (lf 123709085573321) (lf 66528440393785) (lf 15704342614)) (node (lf 11879686315) (lf 4501428942933745877066) (lf 3162407) (lf 11879686315))) (node (node (lf 95118293082253) (lf 4362575931) (lf 127558852821158) (lf 113260167282716)) (node (lf 50029859676187) (lf 981897982156300426) (lf 4722875450107926216784) (lf 548922)) (node (lf 1876137) (lf 1728595) (lf 1007707) (lf 136354475212896)) (node (lf 35737416622121) (lf 6241869909) (lf 3195211) (lf 35737416622121)))) (node (node (node (lf 1138823) (lf 4094074931) (lf 6510338079) (lf 3342709)) (node (lf 114910844690577) (lf 1876169) (lf 8855486620552901755048) (lf 15033171998)) (node (lf 8117414155484147122316) (lf 61028197556295) (lf 134706483716275) (lf 15704342592)) (node (lf 7046766601) (lf 14832804051) (lf 1007735) (lf 136355683172466))) (node (node (lf 13356032135) (lf 1466535) (lf 123709823778976) (lf 15369109520)) (node (lf 14161207443) (lf 4899528713) (lf 1062978719843958954) (lf 704547)) (node (lf 35736342732817) (lf 62127843434569) (lf 134706483601589) (lf 13825253454)) (node (lf 94569476931722) (lf 53332287348809) (lf 3162371) (lf 94569476931722))) (node (node (lf 11476770955) (lf 16711622809) (lf 1876195) (lf 123155503644696)) (node (lf 83573018345606) (lf 99740291179273090748661770) (lf 7584211047) (lf 13825065006)) (node (lf 417827) (lf 123709085573265) (lf 4722911483303528562776) (lf 123159932829786)) (node (lf 12685025453) (lf 121510733439179) (lf 3162419) (lf 12685025453))) (node (node (lf 25840603766799) (lf 4362575901) (lf 66528037642343) (lf 10469810204)) (node (lf 50031738740763) (lf 6241755211) (lf 132507057856721) (lf 15033172026)) (node (lf 1026919682631073954) (lf 102158438020455122562727954) (lf 8255332411) (lf 15705350250)) (node (lf 62125695688721) (lf 6510321741) (lf 3293523) (lf 62125695688721)))) (node (node (node (lf 1335435) (lf 7852204085) (lf 6376054863) (lf 3219847)) (node (lf 7674638256168252850316) (lf 1630279) (lf 61030211084363) (lf 15704342558)) (node (lf 1318945) (lf 4058707078016750108686) (lf 134156727894194) (lf 13825065027)) (node (lf 12416589993) (lf 16443416725) (lf 909407) (lf 12416589993))) (node (node (lf 84122371432583) (lf 1515577) (lf 63229100089443) (lf 133050571571216)) (node (lf 7748434236364146507923) (lf 14027399367) (lf 62129722712141) (lf 15435874339)) (node (lf 53328528744465) (lf 62128917192781) (lf 8121147507) (lf 131955220676686)) (node (lf 3288703019) (lf 48934106505241) (lf 3293449) (lf 3288703019))) (node (node (lf 13624270987) (lf 549472143847866410) (lf 1892455) (lf 133051108442136)) (node (lf 6789122479188201341064) (lf 113813212455051) (lf 7449960527) (lf 827438)) (node (lf 1466531) (lf 132505178579089) (lf 136905641238713) (lf 131956025983066)) (node (lf 8707709976289488486540) (lf 990912328639266970) (lf 3350935) (lf 8707709976289488486540))) (node (node (lf 25840603750407) (lf 35737953509409) (lf 66528037642313) (lf 131951865233436)) (node (lf 119857237680274) (lf 7315496973) (lf 132506990543024) (lf 15704342586)) (node (lf 10847144904496058220550) (lf 133605361344659) (lf 8255348829) (lf 16242221170)) (node (lf 132503030833297) (lf 123709890977997) (lf 3309923) (lf 132503030833297)))) (node (node (node (lf 9597689991) (lf 16443154611) (lf 53332555800657) (lf 10939924496)) (node (lf 3422773267) (lf 127007486189767) (lf 4501501009324950700074) (lf 376867)) (node (lf 53328528793629) (lf 936862535504150670) (lf 2007157) (lf 15435874371)) (node (lf 15637749897) (lf 4353854988144777773126) (lf 1056865) (lf 15637749897))) (node (node (lf 756688309946753158) (lf 66524816023593) (lf 133606435250403) (lf 10939990040)) (node (lf 117108525703317) (lf 14027399305) (lf 132507057873101) (lf 16107462768)) (node (lf 123705863938201) (lf 62128917192721) (lf 7986896983) (lf 15033172054)) (node (lf 3288702989) (lf 103972048137830297449857048) (lf 3227941) (lf 3288702989))) (node (node (lf 7453250302387237781643) (lf 1548349) (lf 4353927054535982366758) (lf 10469359644)) (node (lf 828750302635278472) (lf 129207314800843) (lf 7449731119) (lf 16107044910)) (node (lf 1417379) (lf 132506252353681) (lf 136905574121656) (lf 126458870415456)) (node (lf 495422350444249102) (lf 1810525) (lf 3260741) (lf 495422350444249102))) (node (node (lf 79174434898054) (lf 576496490189815840) (lf 136905372803303) (lf 1335326)) (node (lf 3394471143134332141588) (lf 13758980237) (lf 65428794531891) (lf 548928)) (node (lf 15503515783) (lf 1744981) (lf 576527830298230876) (lf 131956831289446)) (node (lf 131953274978448) (lf 123709890928797) (lf 3309929) (lf 131953274978448))))) (node (node (node (node (lf 548871) (lf 1089970077883973778) (lf 6510338139) (lf 3285391)) (node (lf 88520417992841) (lf 11953940565911115726914) (lf 136905372803273) (lf 13825064990)) (node (lf 8117288054694580748428) (lf 8707854109071898132620) (lf 4501537042520553046066) (lf 827456)) (node (lf 3825606697) (lf 7852466261) (lf 1056887) (lf 136355146301546))) (node (node (lf 13355835527) (lf 12416606375) (lf 123709890896033) (lf 9664380944)) (node (lf 14161191059) (lf 126457260597382) (lf 129758144512202) (lf 1335360)) (node (lf 53328528793617) (lf 53331750412365) (lf 112434528969722038816768052) (lf 13825130574)) (node (lf 58827831894059) (lf 53332287348821) (lf 8657969249) (lf 58827831894059))) (node (node (lf 5033517067) (lf 16711622837) (lf 860261) (lf 113259898847256)) (node (lf 47830836371463) (lf 58829979639883) (lf 1067481769849749676) (lf 475182)) (node (lf 1335331) (lf 132505178595529) (lf 66528440295513) (lf 16107044950)) (node (lf 12684992683) (lf 4501428942933745877018) (lf 3211559) (lf 12684992683))) (node (node (lf 112710479126669) (lf 4094124061) (lf 127558852591782) (lf 10469687324)) (node (lf 50031738724379) (lf 1053955576194228362) (lf 4722875450107926216752) (lf 13825065018)) (node (lf 1482925) (lf 50033618231379) (lf 1007675) (lf 15435874405)) (node (lf 62125695688745) (lf 6241869901) (lf 3244363) (lf 62125695688745)))) (node (node (node (lf 1204359) (lf 7852171315) (lf 6376087639) (lf 3252619)) (node (lf 6493974569610265067656) (lf 1745101) (lf 9150634525732254580904) (lf 827422)) (node (lf 8117414157133615890572) (lf 4058707078566841499718) (lf 134706483585203) (lf 16107044928)) (node (lf 11879653543) (lf 16443416787) (lf 1007727) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 1466519) (lf 15101198496) (lf 126453501706256)) (node (lf 12013756563) (lf 5973352521) (lf 129207784521898) (lf 1335382)) (node (lf 53328528777233) (lf 62128917192783) (lf 136905641074869) (lf 15369617486)) (node (lf 128654404575394) (lf 66526963769431) (lf 3187075) (lf 128654404575394))) (node (node (lf 13624254603) (lf 136901614182553) (lf 1908965) (lf 15369175064)) (node (lf 1253401) (lf 99740291233316286277107722) (lf 7584211023) (lf 704558)) (node (lf 811043) (lf 132505178595473) (lf 4722911483303528562744) (lf 15369715802)) (node (lf 15906250925) (lf 121510733439131) (lf 3326259) (lf 15906250925))) (node (node (lf 43432789811215) (lf 12685050028) (lf 62129454243913) (lf 15369207836)) (node (lf 120407060603027) (lf 6241787981) (lf 132506990739664) (lf 827450)) (node (lf 1368103) (lf 133605361361107) (lf 8255266907) (lf 16107044965)) (node (lf 62126769446957) (lf 6510321693) (lf 3293529) (lf 62126769446957)))) (node (node (node (lf 1335443) (lf 7852236853) (lf 6376054815) (lf 83572547584016)) (node (lf 7674638256168252833928) (lf 47834058006599) (lf 67627280850987) (lf 16107044894)) (node (lf 18144022470681) (lf 114912858300615) (lf 134156727763122) (lf 704579)) (node (lf 11879653513) (lf 48934106587207) (lf 576527830432464990) (lf 11879653513))) (node (node (lf 110511187370119) (lf 35737953542169) (lf 106993846205060452603936802) (lf 136349106503696)) (node (lf 86321931657363) (lf 15638012103) (lf 7584194637) (lf 15436374118)) (node (lf 53330676293657) (lf 53331750395921) (lf 8121147495) (lf 133054732320846)) (node (lf 4094009387) (lf 66526426882073) (lf 3293453) (lf 4094009387))) (node (node (lf 11476885643) (lf 549472143847866394) (lf 65427989127207) (lf 136349643374616)) (node (lf 720660063086346376) (lf 129207314784459) (lf 7449960495) (lf 1876014)) (node (lf 1859747) (lf 132506252353737) (lf 16712106216) (lf 133055537627226)) (node (lf 61026184060971) (lf 120960977617050) (lf 3178821) (lf 61026184060971))) (node (node (lf 43433863667727) (lf 576496490458316848) (lf 66528037642281) (lf 133051376877596)) (node (lf 119857237680266) (lf 14027432139) (lf 132506722107568) (lf 16107044922)) (node (lf 11342766215) (lf 119860996235410) (lf 8255283293) (lf 16643981413)) (node (lf 132503030800529) (lf 123709890977949) (lf 3342691) (lf 132503030800529)))) (node (node (node (lf 11208302727) (lf 12685090997) (lf 4722803383716721393744) (lf 9664053264)) (node (lf 5570256915) (lf 113812943986823) (lf 4501501009324950503466) (lf 1335342)) (node (lf 18144022437905) (lf 114363102478478) (lf 8121131123) (lf 15704342595)) (node (lf 8560118009301034123400) (lf 3468384250458863616022) (lf 1056833) (lf 8560118009301034123400))) (node (node (lf 900812294115631238) (lf 66524816023577) (lf 1053968771944571042) (lf 10200924184)) (node (lf 954862087519248530) (lf 15638012041) (lf 132507057873069) (lf 16241279011)) (node (lf 123705863938193) (lf 123709085573325) (lf 7986798679) (lf 827478)) (node (lf 7315267629) (lf 1794139) (lf 3260709) (lf 7315267629))) (node (node (lf 9887797121271134789642) (lf 35738222026805) (lf 128108608643271) (lf 10469457948)) (node (lf 828750302635262088) (lf 120410416439435) (lf 110620845065368920025317422) (lf 16241279022)) (node (lf 1482915) (lf 8265082710607389065360) (lf 16712007864) (lf 128657893703776)) (node (lf 495421800352890894) (lf 53332555817037) (lf 3293509) (lf 495421800352890894))) (node (node (lf 113259295359110) (lf 581699) (lf 132506789404873) (lf 376862)) (node (lf 3394471143134332141580) (lf 14832771277) (lf 67627817787475) (lf 13825065024)) (node (lf 1035920284480454790) (lf 5973385299) (lf 576527830298230844) (lf 133056342933606)) (node (lf 1466419) (lf 123709890863261) (lf 3342697) (lf 1466419))))) (node (node (node (node (lf 155659) (lf 1482805) (lf 6510338135) (lf 3277173)) (node (lf 97317584773263) (lf 1679561) (lf 136905372803241) (lf 704542)) (node (lf 8117414157133615939732) (lf 1695823) (lf 4501537042520552914994) (lf 1876032)) (node (lf 7046832169) (lf 5973385237) (lf 1056879) (lf 133057014022256))) (node (node (lf 11208417415) (lf 1515687) (lf 15101296848) (lf 119856431841296)) (node (lf 10403111059) (lf 1646665) (lf 129758144512170) (lf 1335363)) (node (lf 53330676293663) (lf 62127843434573) (lf 136905641320661) (lf 119860592590926)) (node (lf 90068884532266470469812234) (lf 66526426882133) (lf 8657969217) (lf 90068884532266470469812234))) (node (node (lf 9597722763) (lf 12416524441) (lf 893029) (lf 10201251864)) (node (lf 10268893331) (lf 50033081278475) (lf 1080994217999302828) (lf 524334)) (node (lf 319523) (lf 114912858284177) (lf 66528305946681) (lf 16241279062)) (node (lf 11611234445) (lf 4501428942933745811482) (lf 3162411) (lf 11611234445))) (node (node (lf 918820095555379338) (lf 4362575925) (lf 127008761233574) (lf 119857237147676)) (node (lf 32437673615379) (lf 1053962173263995018) (lf 4722875450107926020144) (lf 704570)) (node (lf 1876141) (lf 63228026216531) (lf 8255332459) (lf 15436914790)) (node (lf 35737416622097) (lf 6241869853) (lf 3342667) (lf 35737416622097)))) (node (node (node (lf 1335431) (lf 4094107701) (lf 6376087631) (lf 3342711)) (node (lf 7674566190327676371080) (lf 1876173) (lf 9150666052578913616040) (lf 1875998)) (node (lf 18144022454287) (lf 4058707078566841499662) (lf 133605898215603) (lf 16241279040)) (node (lf 12416524455) (lf 14295916693) (lf 1007711) (lf 12416524455))) (node (node (lf 13745036271623) (lf 1368215) (lf 123709823778976) (lf 128652524994576)) (node (lf 14161240211) (lf 7047094345) (lf 1941613) (lf 14631067738)) (node (lf 53330676293661) (lf 53331750412305) (lf 1103514964915290292) (lf 126457662455886)) (node (lf 128654337392778) (lf 53332287348761) (lf 3326211) (lf 128654337392778))) (node (node (lf 10403045515) (lf 33539064487963) (lf 1941733) (lf 126454038577176)) (node (lf 2066179465188917542920) (lf 120410416455883) (lf 7584210991) (lf 14630469678)) (node (lf 1368227) (lf 132506252353741) (lf 4722911483303528431672) (lf 126458467762266)) (node (lf 15906349229) (lf 120410684874907) (lf 3211577) (lf 15906349229))) (node (node (lf 43433863553039) (lf 12685050012) (lf 66527500755017) (lf 126454307012636)) (node (lf 120407060603019) (lf 5436448781) (lf 132506990739632) (lf 1876026)) (node (lf 56628003282983) (lf 120410819158163) (lf 8255266875) (lf 16108003440)) (node (lf 62126769446953) (lf 6241755165) (lf 3318163) (lf 62126769446953)))) (node (node (node (lf 89070240874630) (lf 12416622771) (lf 6375989279) (lf 85771570872336)) (node (lf 1204243) (lf 56630687948871) (lf 59930564976683) (lf 16241279006)) (node (lf 18144022470673) (lf 114912858267791) (lf 1099011914909499570) (lf 14630469699)) (node (lf 15637815465) (lf 65426915254355) (lf 1056889) (lf 15637815465))) (node (node (lf 92919001391241) (lf 66524816023605) (lf 106994141352965631956762658) (lf 85772107743256)) (node (lf 99516339626131) (lf 13490512009) (lf 7584194605) (lf 15704809578)) (node (lf 53330676293649) (lf 62127843418129) (lf 8121147479) (lf 136353267253326)) (node (lf 7315234859) (lf 66526963769417) (lf 3178789) (lf 7315234859))) (node (node (lf 13624369291) (lf 549472143847800858) (lf 4353927054535982596166) (lf 10469228572)) (node (lf 828750302635278484) (lf 120410282221707) (lf 7449927759) (lf 15435874350)) (node (lf 10773348927599370633250) (lf 123709085524113) (lf 136905574121656) (lf 136354072559706)) (node (lf 495422350444281894) (lf 120960977551514) (lf 3195205) (lf 495422350444281894))) (node (node (lf 113809185431691) (lf 576496490458316832) (lf 108807456308923179341512744) (lf 136349911810076)) (node (lf 119857170497674) (lf 14832738507) (lf 1085497268139327664) (lf 16241279034)) (node (lf 15503532199) (lf 133055135768722) (lf 8255283261) (lf 16644874360)) (node (lf 97318323159184) (lf 121510733455517) (lf 3178857) (lf 97318323159184)))) (node (node (node (lf 13355786375) (lf 16443187381) (lf 4722803383716721393696) (lf 9664151568)) (node (lf 5570453523) (lf 127007083520135) (lf 4501501008774590709802) (lf 475171)) (node (lf 35736342749209) (lf 114363102445710) (lf 7852679253) (lf 16107044931)) (node (lf 1400875) (lf 4353854988144777773078) (lf 8658034801) (lf 1400875))) (node (node (lf 900812294652502150) (lf 11511056563710483300376) (lf 1089997568963535010) (lf 10201022488)) (node (lf 1237015) (lf 1044949476249747592) (lf 130307900154029) (lf 16241680498)) (node (lf 123705863905425) (lf 132505178595533) (lf 13798705064518622167126) (lf 1876054)) (node (lf 7315365933) (lf 67626206978131) (lf 3309861) (lf 7315365933))) (node (node (lf 86321394720907) (lf 35738222026797) (lf 127008828350631) (lf 10469507100)) (node (lf 1269787) (lf 129206509461643) (lf 1974385) (lf 16643981358)) (node (lf 1417385) (lf 8855378520966094717072) (lf 1007731) (lf 131956428636256)) (node (lf 1450033) (lf 6510321755) (lf 3342661) (lf 1450033))) (node (node (lf 1187857) (lf 614467) (lf 132506789404841) (lf 475166)) (node (lf 88521223397525) (lf 15906513101) (lf 64329148424243) (lf 704576)) (node (lf 3288670247) (lf 6241820755) (lf 576527830298099772) (lf 136354877866086)) (node (lf 11289920812058490978322) (lf 1008927827197329612) (lf 3244397) (lf 11289920812058490978322))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e360f581f10d8d 0x1e3430e81e90c41 0x1334204830c8f1f 0x13343974791865a) (w 0x133c36b47938996 0x9f414184568f2b 0x51c0a684588f2f 0xc84159831c8f33)) (q (w 0x1e7629a84568f37 0x1b6a3cac7950ef5 0x1e7e3ca84cb09b2 0x9ea3d0c06b03b1) (w 0x98413c47a383ce 0x1e9e028807a8f4b 0x11823d4c1f104f5 0x14d42a547ab8876))) (q (q (w 0x8f413d47ad88d6 0x1ec620584228f5f 0x18b23d9c5710b29 0x5a3dac77b0676) (w 0xb6c1e847b78406 0x1eee0c8848e8f73 0x1ef61a083470521 0x13a23dfc3230845)) (q (w 0x7a413d47c18646 0x1f1613086728f87 0x1ba23e3c4690a95 0x1d023e4c56d0ade) (w 0x1dea3e5c5350a6e 0x1d223e6c4c909a2 0x1f2e3e5877f0a7a 0x1f3e36f85370d99)))) (q (q (q (w 0x7623e8c04f07ad 0x1f5633f87d3834a 0x48c31447d78cfa 0x152427447d9824e) (w 0x1f6e13d84230a93 0x7fc2db86110b95 0x98c13a45cb82ae 0x1f7e10f85308fbb)) (q (w 0x11d60f2847509c9 0x9da3f0c46b0aa1 0xd2421647e384c6 0x1f9e35680168fcb) (w 0x10823f4c3550859 0x103434447eb8816 0x3b407780168fdb 0x1fc62b186e88fdf))) (q (q (w 0x1fce35087ef0dd1 0x5a357c6af002d 0x1ac400b46a58d4a 0x1a8635080168d63) (w 0x170414285b10bbd 0xfcc1a182908feb 0x3d400880f28fef 0x3d619e829081e7)) (q (w 0x1c923fcc7070dfa 0x1bfa3fdc685082a 0x1a1a3fec681082a 0x1fee3fd84170826) (w 0x16e23ffc1fd04a9 0x173e0ab85cf0c26 0x200639d85370ec5 0x5aa401c55f0afd))))) (q (q (q (q (w 0xa12356c73f0d5a 0x14dc37c48058baa 0x14dc34c48078dce 0x133434248098d0e) (w 0x136423b480b8d2a 0x16c42e0480d899e 0x8442ef85b182ae 0x101c3454211850a)) (q (w 0x14cc38745c1882a 0x14ec387480f8e22 0x2b400b48118dfe 0x205621d84a69027) (w 0x1c4240bc4070841 0xf1240cc59d0b2e 0x11ec3a0481b86ce 0x16943b1481d8e8a))) (q (q (w 0x11ec36d481f8b3e 0x168c36348218dae 0x19f420a86cc9047 0xc64029807a904b) (w 0x105439f4827863e 0x15c43a848298d1e 0x1b323e4c7c90de6 0x14dc39f482b8742)) (q (w 0x105c33e482d8eee 0x1fb4343482f8d96 0x105420887388fdb 0xb741e847ed8fda) (w 0x1a4426b86849063 0x20d62b2867e9067 0x20de37882610cdd 0x20e633a82610ded)))) (q (q (q (w 0x1bf241dc26b0cb5 0x1d2241ec6c709b6 0x90241fc699082a 0x1a7400b42418b9e) (w 0x1cec20586868b9f 0x10cc34945c18b82 0x86405e48418d2e 0x112c22885108433)) (q (w 0x5f60a7817c9087 0x211626884cb0f01 0x211e29e85390e8d 0x1bc434880e10cdd) (w 0x1d7c2d087889093 0x11442ab481f903e 0x135436d484b889a 0x132436c484d8f02))) (q (q (w 0x1b7a426c84d099e 0x1d72427c6cd075a 0x214e368885189aa 0x215633483e70e95) (w 0x215e22782ff098d 0x2166144828d06c1 0x9da42dc2a1063d 0x69412b485d84d6)) (q (w 0x12c424d485f84ca 0x218e23584e290c3 0x15ea432c19303ed 0x7ac27348678962) (w 0xc8c18f48698676 0x21b622784c490d7 0x16aa437c2650b01 0x147434c48718c22)))))) (q (q (q (q (q (w 0x21d60f381d890e7 0x99440148778b26 0x16b42d5800890f3 0x16b615982a48b57) (w 0xc7a43dc4b10b01 0x16b418e487d8052 0xe2c20145ad8642 0x22060ef827890ff)) (q (w 0x127a441c1df04f5 0x69436f48858866 0x1440d548878df2 0x222e1a282909113) (w 0x15fa446c4af0b01 0x112c21f488f84ca 0x15c256443f82aa 0xb6c190489180aa))) (q (q (w 0x14402984ac9127 0x225e03481d8912b 0x76244cc4af09cd 0xdb41e8489b83d6) (w 0x227e1c68376913b 0x17a2450c345063d 0x228e2ea85e98c22 0x1fda2f0c6110bc1)) (q (w 0x10a421687f787e2 0x229e1a48426914b 0x18c2454c2db07b1 0x7a4455c6db03ce) (w 0x22ae3c788aa915b 0x139a457c78f09cd 0xd0c3fc48b18962 0x13c18e47f98dfa)))) (q (q (q (w 0x22d61f982909167 0x197a45bc3f307a1 0xfc421348b984ca 0x223e28e888e9177) (w 0x13b427981970919 0x22fe257849c917b 0x15ea460c2f707a9 0x69437048c3895e)) (q (w 0x231e1c58290918b 0x15542ae821f0a5d 0x22d61f888b49193 0x7e60fd815f03f1) (w 0x13920fdc06f03b1 0x66424548cb88d6 0x138a466c5550ab2 0xd0c07a48cf8962))) (q (q (w 0x23462c987d281eb 0x5a469c3490631 0x21c42ea463b8c76 0x5a2eac2850012) (w 0xd54148415982b2 0x155422888c890e3 0x10b417e842891ab 0x2366234855691af)) (q (w 0x55a46dc1eb03b5 0x146c2bf47f58fea 0x1b3420686ce91bb 0x23861f3858091bf) (w 0x108a21ec44b0879 0x15c19048e38676 0x239e1c8851091cb 0xc62474c36d07aa))))) (q (q (q (q (w 0x1b2c07a88eb85b6 0x1b5421d86d7052e 0xebc20f48ed8526 0x1562477c58f0b06) (w 0xe7a478c5550332 0x107a479c58f0b16 0x23de1e888f587b6 0x10fa460c8c107b1)) (q (w 0x98c12a48f988be 0x23f6299859491f7 0x23fe202859b0b29 0xb0e16182c70ba9) (w 0xb1e15c82b308c9 0x95a2eac43b0a21 0x15c172490181c2 0x2172172c3d507a2))) (q (q (w 0x168c13b485d8b3a 0x10a409e835e9207 0x24161468289084e 0x1652262c3010989) (w 0xcb418749078b4e 0x12c424c4909899a 0xfa485c5610992 0x13d200fc01f056e)) (q (w 0x3ac1e3403f88f6 0x21c61a78870921b 0x15b416280e3078d 0x13b40e684c4921f) (w 0xebc1d044c589ea 0x117428b49118182 0x89c23149138aaa 0xf7c1e349158aa6)))) (q (q (q (w 0x8c41349178ac6 0x15c4594919863e 0x246e1d6839a9167 0x9ea48ec4db0b29) (w 0x14d42ca491f8f1e 0x248e3cf86d71243 0x11b6236833909c5 0x149c0b584bd091d)) (q (w 0xcb427149258a56 0x1b4197830e924f 0x24ae191830c9253 0x233410b84bd02d5) (w 0x249a10bc55911e2 0x158c2ca48f188d6 0x24be23f8462925b 0xca4211493182ee))) (q (q (w 0x24d61ef841e9267 0x196a49bc46908ad 0x15f41f3825b0216 0xf7c2bd49398af6) (w 0x24f61f6841e9277 0x1b5c49fc4d70b29 0x158c28d893a9283 0x177e2ef82849287)) (q (w 0x1b424a2c5650b29 0x5e449749479286 0x118a0bcc16b098e 0x57c49284610056) (w 0x10ec288852b02f2 0x1eb436d4179851a 0x24b2497c8a70f5b 0x109c1a489498f3e))))))) (q (q (q (q (q (q (w 0x2536235879c9297 0x24ea4a7c6db0f3e 0x24ee2b1851b095e 0x10824a7c94f0dad) (w 0x13ac2aa49518646 0x149c36a88cd12a7 0x10724aac2a50632 0x1e7c431495787be)) (q (w 0x98c36248638db6 0x213c191895692b3 0x256e4aa82a50632 0x256c36888d310c5) (w 0xc6419189550dbe 0x1b5c25788df054a 0x135c47848638d9e 0x158c207859491e3))) (q (q (w 0x1b5c365853d09ae 0x218e36788630d9a 0x9524aac43108ad 0x7f4362856504ca) (w 0x1a743f7865b01be 0xf641e883910a2a 0x24ec28847ef90c6 0x24bc36b48638942)) (q (w 0x24ee49f86ca925f 0x146c43186d1125e 0x149c36f85350722 0x144436785630dae) (w 0x1e7c2ca48638942 0x24e24aec8a712b7 0x13402b89398ac6 0x213c368894b05c6)))) (q (q (q (w 0x12bc36788df10c6 0xe441c9851b051a 0x144429386df0a6a 0xf52431c6d70942) (w 0xe4443182e11026 0x128434e85110a32 0x1eb436b47ef8fde 0x99407282548f5b)) (q (w 0x252e19184e290c7 0x257e366853d0b29 0x1b3c2b188df0dae 0xc74012831892c3) (w 0x2596191841c92c7 0x92c2ac496792c6 0x213c293895292d3 0xc8c1a486d112ae))) (q (q (w 0x1e7c26b86cb12c6 0x1fbc36b89610b26 0x23c436f49578d9e 0x250c49786d091e3) (w 0x149c36f83910a36 0x213c4ae86d0925f 0x1f2c46f8563125e 0xb8c28885270722)) (q (w 0x12bc36789570942 0x24be3f7800b051a 0x14f44a1c9450d89 0x2586368840712af) (w 0x258426b89670d95 0x258636884070dae 0x255e20389570dad 0x135c4a989630d95))))) (q (q (q (q (w 0x258442789570f3e 0xfc41c886d10d9a 0x1fbc36b83d107b6 0x20bc4a147ef925e) (w 0x1b2c29384d70f96 0x1fbc25082db0a22 0x258a3f7c6d7125e 0x20ec481492f8692)) (q (w 0xa8c16f87b692af 0x72449284ad08c2 0x251a492c43b02be 0x11fc23082a3114e) (w 0x1b3c49284c702d6 0x1b540bc828d095e 0x14641c8852b0d3a 0x24963f7843b0a22))) (q (q (w 0x23a41e880571025 0x144428c8391124a 0x1a743f7843b02f2 0x10ec10b41798daa) (w 0x1b7c29385110a2a 0x1b5434e81791046 0x85e28d857a82f3 0x16523f7c5990a22)) (q (w 0x258c15248138b32 0x49421049258632 0x1dc33e861d0676 0x1a7418e8963002e) (w 0x23642714947880a 0x23c4365832d0492 0x5ac4a386cb0dae 0x1a7428582030402)))) (q (q (q (w 0x1e7c36d85990daa 0x85c28a48d987be 0xbe425787ef11b2 0x1b6c2cc84bf05fe) (w 0xa441ef85630976 0x139a3f7c6d502f2 0x11a427148d9865a 0x248649086de91e3)) (q (w 0xbfc3f784270da1 0x5e436a82910602 0xbfc18084268fdf 0x258606083a0928f) (w 0x1b3a4b3c0550355 0xc0417c87ef07a2 0x1fbe36a81790522 0x25ae241817708c5))) (q (q (w 0x146410d816b0a62 0x12fc3f7843b0a22 0x1b5434e81790522 0x1fbe07583c482f3) (w 0x25b620286c50cfa 0x5e41b1856307be 0x25c61c688cc92df 0x249a4b7c96f0da1)) (q (w 0x10144b249278b4a 0x19f24b9c3df0b36 0x259c2564975824a 0xc041eb869d0a12) (w 0xdb414882f9097e 0x5e44b786cf0daa 0xdb414884bb119a 0x1b540bc896f0d9e)))))) (q (q (q (q (q (w 0x25e62b286c492ef 0x11ac49389250d95 0x1b6c3cf89770dbe 0xa4417c84bb05fe) (w 0x1b444b786cf06da 0x1b5c0bc84af0daa 0x251c4b88290924f 0x25be36a8179124e)) (q (w 0xe341c58953084d 0x1b544b784bb0522 0x249a4b7c92702f2 0xb041e14971928e) (w 0xa441c5842692ef 0x5e449389710daa 0x1b6c3cf846b1296 0x25bc36f8823095e))) (q (q (w 0x158c49d494b8dae 0xe2c36788df114e 0x252c25d829106da 0x25bc36f88230a6a) (w 0x1b5c0bc86d5124e 0x12b44b383d6924f 0xa4417c8301097e 0x252e21d893b86da)) (q (w 0x5aa4b3c2230ab1 0xe342948291097e 0x25be21d896b0ab2 0x12fc00881ab0959) (w 0x25c6148837505f2 0x144a4bdc2230a25 0xdd24bec5290402 0x1b3a4bfc5130162)))) (q (q (q (w 0xe344b8494b9296 0xef4493843b0d3a 0x25ba4b8c6d502f2 0x10ec4b885130446) (w 0x1b540bc89270d3a 0x25bc49d86ce92df 0x10ec0bc86d50d3a 0x1764142493b924e)) (q (w 0x25be100816a8bb3 0xac00b82df0545 0x123c256846108c6 0xa8a4b8c15f0392) (w 0x11844c0c4630056 0x119a4c2c4691307 0x24e23ddc4610f76 0x2c405285130a36))) (q (q (w 0xdd41808303015e 0x5e425786d50522 0x24e61de89270876 0x98c4c3c0eb04ad) (w 0xdc44b884c69313 0x5e434e8939051a 0x24ec49386d50876 0x5e436a869d1296)) (q (w 0x11ec2aa4939924e 0x12b4444831c9277 0x252e21d801705be 0x119c4b8c023063d) (w 0x252e21d894b0542 0x10ec4c1847f12dd 0x1b44427897292df 0x12f434e88a71296))))) (q (q (q (q (w 0x1b3c289893b12de 0xdc41b6838d0716 0x24e425e84bb0522 0x10ec0bc86d50d3a) (w 0xe342aa4939924e 0x1b6c25d847b0522 0x24e441186df0b32 0x5e60bc86d5124e)) (q (w 0x962493c1350845 0x252e362893981d6 0x252636b853d1291 0x14f43cf84071285) (w 0x24924b7c6d70d9a 0xa4407a897385a2 0x20bc4a486cc9317 0x1b544b786d11316))) (q (q (w 0x22da4a4c6db0b32 0x252436788b785aa 0x1b54148896f0da2 0x14524a4c6db0b32) (w 0x24824b7c5290402 0x177414249218ac6 0x146410d85308bbb 0x167c2a5498d8a22)) (q (w 0x22224c7c46b0a6a 0x12a418e84f30386 0x1b1a444c2d1067e 0x166c4af4991826a) (w 0x103c36b84d70ac6 0xa444a488890d96 0x264e34e86d502f2 0x129c16c81c30355)))) (q (q (q (w 0x14f414b8955094a 0x13b427984690d9a 0x135c4c986d1069e 0x5e434e88890d96) (w 0x252436a82910dae 0x22261a788bc85b3 0xbf40d581c309e5 0x230646083d100aa)) (q (w 0xc4249bc93709d9 0x1a74460499380da 0xa12460c2d50952 0x230436748a39146) (w 0x1b54148894905b2 0x49c36342d982f2 0x10824a4c67d1183 0xc8c1a6861d12ea))) (q (q (w 0x26564b3851492eb 0x266616c89978a4e 0x1e424cdc59d0d8d 0x15c4486499d852e) (w 0x15c407283c6921b 0x25964b288bc933f 0x5e436a884f0f5a 0xf7c28d89990dbe)) (q (w 0x1b6c49588bc8f5b 0x135c36682970f22 0xf4416082db0d96 0x5e436a87ad0d9e) (w 0xb641c886d71332 0x158c3dc86ce8f5b 0x255a495c8a71246 0x4fc31e86c7047a)))))))) (q (q (q (q (q (q (q (w 0x109c146890506be 0x250a4abc4290226 0x24ac365894389ae 0x1b7c29a87ad0da2) (w 0xb641c886d71332 0x237c3dc882e8f5b 0x1eb616c83910f5a 0x24ae0fe819f1295)) (q (w 0x248a4a5c4b509c5 0x24ac33e49238ac6 0x2594491492b8ac6 0x1b7c0bc86d507be) (w 0x1e7c1a488bc9247 0x135c4904965925a 0x39436249218dae 0x14d436a89649343))) (q (q (w 0x248436586d70dbe 0x248a490c1791332 0x266449086d1109e 0x1b7c29a89429243) (w 0x2b407849238dae 0xfdc25483d900aa 0x1b2a4a1c7b905b6 0x248436789431246)) (q (w 0x14544cc82d902f2 0x250c46f49218f5a 0x1eb428a8921105e 0xb8a16cc2d902f2) (w 0x1eb625384a500b2 0xb62490c3db0841 0xb664cc86df1046 0x260a411c3f10f71)))) (q (q (q (w 0x1640d5815f091e 0x248c15087b69247 0x146428885270f76 0x23ec36347b780b2) (w 0xf5406f86c50aca 0x229c0fe805905c6 0x1a7414683910f6e 0x1a7628885190daa)) (q (w 0xbdc3dbc2f5084d 0x1b5434e82911247 0xb6440a843b094a 0x213c3e3494382f2) (w 0x146c36f87cf1306 0x1f1e36885110a4e 0xb6c495c92b0d9d 0x129428c88150f8e))) (q (q (w 0x250c16c81790876 0xa4416a892a8f8f 0x146425286d50f8e 0x5e416c88150876) (w 0x24ae23d84ec8f8f 0xbd44c685990db6 0x1a7636a869d0522 0x1f1c34e859b0da1)) (q (w 0xb6421d8815094a 0x38c1e242d982f2 0x1a762b1865b081e 0x24fa3e3c06d0c39) (w 0x250e2b186d70a7a 0x14f44a1895d0d95 0xe2c46f86d70d9a 0x1b3c2b186d50522))))) (q (q (q (q (w 0x28c10c494385b2 0x8660aa843c8147 0x14ba102c1530409 0x554220443d88a2) (w 0x6ae0a881aa8883 0x1f7a0d6c1510359 0x1144298452f88a2 0x6be0a881ae8a63)) (q (w 0x123a245c44d0915 0x113c263448f889a 0x130e22784c2898f 0x11da246c44d0919) (w 0x9fc1664477888a 0xb2e13f82ca859b 0x69a164c27f0591 0x111423c41a78292))) (q (q (w 0x1496224852488f3 0x12e20ffc14b03fd 0xa041b544b9888e 0x51e0a3817286d7) (w 0x10d20b9c14d086d 0x53421c4435829a 0x10e6222880c886f 0x11d23efc405122d)) (q (w 0x169447144758b3e 0x172e0a585ca901b 0x23fa42fc56510bd 0xfec48248e38ac6) (w 0xb0e13f82c291ff 0x107a482c5630785 0x159447d49178b52 0x2576202893491f7)))) (q (q (q (w 0xf12488c40b1221 0x105c4c94965880a 0x168e2d187da9327 0x223edc8251055) (w 0x16dc0ab40098b5e 0x16de2dc81568b5f 0x55a2dcc5bb02ad 0x16fc0ab45bb8b7a)) (q (w 0x16f62eb828482af 0x1372142c5db0509 0x183c29f44dd8c06 0x16fe30885c28a7f) (w 0x178a2e1c6110b8d 0x184c2db45c78c26 0x16f630985bc8b6f 0x16e22ebc60d0be1))) (q (q (w 0x18342ec45b98c1a 0x16ee30285ba8bb3 0x16ca142c6050509 0x17bc2da45b38bde) (w 0x176e2f785ea8b6b 0x17722f1c5ef0bd9 0x174c2e645dd8bde 0x262e980088b9b)) (q (w 0x5a0a7c14f002d 0x55400b415d82ba 0x5160a2801682ab 0x5a0a8c151002d) (w 0x56c00b415382a6 0x174e353801682b7 0x5a2f5c67b002d 0x1afc00b45ed8d6a)))))) (q (q (q (q (q (w 0x17c635d80168bdf 0x5a301c659002d 0x1adc00b46058d86 0x5e30d80168c1b) (w 0x5aa007c00f02d5 0x540b540138026 0x5ae1418172802b 0x10da0b9c2830869)) (q (w 0x110c0b544358506 0x5ce221817282d7 0x110221ac4430869 0x133c23a44378896) (w 0x11d62ce87dc8883 0x2432307c4091211 0x166c4ae46118822 0xdb44cd89428c27))) (q (q (w 0x186e36a82d90522 0x155436f8889129d 0x144c218845708d2 0x14f430d81790daa) (w 0x248c25246598dae 0x186c0bc86590a12 0xe9c2ee465985b2 0xa5c32c467b8762)) (q (w 0x262c05886cb09ae 0xb6436a86cd06ea 0x196630d828d0dae 0x173a353c9a10789) (w 0x12a44b1831d00a2 0x135c1a786cb05a2 0x19f235ac6d70f3e 0xc4435bc61d00da)))) (q (q (q (w 0x71c182832306a2 0xfcc1eb80550356 0x20bc36582d50952 0x262c35a84a511da) (w 0x19641b982d50d9a 0xa3416c81790daa 0x5ec233461b8c36 0xb8c0a886598542)) (q (w 0x164148836d06e2 0x1b5416c88151246 0x186c0bc843b094a 0x57c24684f48c37) (w 0x1442246c86d039a 0x3c0a946b58432 0x13442ca46bb8026 0x1b0e2b685948d7f))) (q (q (w 0x13ca3eec23d10b9 0x11c43fa482b8602 0x98c13c446f88de 0x20be487867c88e3) (w 0x1b5c366853d0d7d 0x186c36c86c50ade 0x30433e4889904a 0xb3c49248ed873e)) (q (w 0x22264cd88889213 0x1462473c38b11cd 0x242a486c513071a 0x134c3614923858a) (w 0x253e4b387ce9287 0xd244ccc84d0b29 0x1b642b689430d96 0x269626985949347))))) (q (q (q (q (w 0xc7c18c805305cd 0x2134262845d134f 0x268c4a186cb0b2a 0x1b3c2b686d5129e) (w 0x239c46f85150db2 0x268e1f8838b0722 0x15b4269894f0b29 0x1adc187494f8a2a)) (q (w 0xc1c4ab835b0d6f 0xc8c30d86d909a6 0x253c29386df084e 0xc1c17286cf058a) (w 0x1b5414889a30db2 0x139a4a7c61b1112 0x18744abc4b10f1a 0xc8c1a586db109a))) (q (q (w 0x186c36c8427114e 0x13d40e6886c9353 0x268c4d449ab89da 0x1b2c30d86d50522) (w 0x1b6a4a7c889129e 0x255a4d4c6d91216 0x1b6436d84270646 0xf9c4824957909a)) (q (w 0x1f3c49d88ff0cb6 0x1b6436582c51286 0xd2c4ab861c9287 0x1b3c2138943114e) (w 0x253c1b1836d071a 0x222436a82911346 0x22ba4a1c8250c36 0x16c2457c3230696)))) (q (q (q (w 0x20ec13c426984d2 0x238613288e0929f 0x16524abc9a50db1 0x149c49d49a38f9e) (w 0x26be1f3890e935b 0x1f1c18749b18cb6 0x196a3e3c32306b6 0x20be1ed83fd105e)) (q (w 0x109c19183510d6d 0x250c16284d3105e 0x244a35bc61b0db2 0x146c489c5590446) (w 0x12c42ca857b0f9e 0x26ce36c86db109a 0x13b423d845d1319 0x26841e283631366))) (q (q (w 0xbdc1fe83190cb6 0x1b5421383db0602 0xcf436c856d051a 0x246648c84649343) (w 0x26ce31e878f0f5d 0x222435b89a10d95 0x261235bc61b1286 0x4f421548898862)) (q (w 0x26861358278930b 0x9e24d8c9b10cf9 0x1f8c36249b592b2 0x19f411e811f136f) (w 0x5400785ce9373 0xd8c28a49bb8026 0x26fe23d84c4937b 0x220623d888109e9))))))) (q (q (q (q (q (q (w 0x11624d80450591 0x1b6c42688ab1161 0x1b641918351069e 0x27062b089988593) (w 0xfcc36382c9084d 0x30447985948593 0x1adc16486ce9387 0x266c41289430c36)) (q (w 0x186e2b485948593 0x15a440d46b78a66 0x250e43386d89037 0x196c1ed83670d4d) (w 0x13fc1e246a78ad2 0xfec35386cc938b 0x1b5414883f10d9e 0xfc446f82c90dba))) (q (q (w 0x13ca353c6d50522 0xf1246fc581095e 0x271443149c781ca 0x39413285690afe) (w 0x272626684e2938b 0x272e1da80c1073d 0x273609d863d0cfa 0x1b2c4e7c4cd0b29)) (q (w 0x274e135857e93a3 0x14744eac56907ce 0x275436349d78dbe 0x14cc4e849d58a3a) (w 0x1b6c16486dd0ad2 0x4ec4d986c693a3 0x27441a589d50cb6 0x1a9c21384290226)))) (q (q (q (w 0x1b6c16486dd0dbe 0x27460e484c69367 0x276e25289d9895a 0x260a4eec6a70851) (w 0x140a4efc7ad09d6 0x17ea4f0c4310a36 0x22242a549e38bba 0x240a444c5330a06)) (q (w 0xb0a4acc23d12b2 0xc2c1d180c50186 0x196c07185950792 0xec431e813b0cfa) (w 0x30e34d86d3076a 0x16541e4830b0735 0x4ec33e865b01c6 0x23b431e430b8186))) (q (q (w 0x14cc1b380c30616 0x30e45386cb0ad2 0xc2e25c85dd0c01 0xa441bd80c30d99) (w 0xb2436e86a70daa 0x38c1f383c48187 0x1a6e4ac863c8c03 0x1b7c4d980c313b9)) (q (w 0x23b628e898e8187 0x26624acc3630735 0x14cc3dc86d90ace 0x268608989a09367) (w 0x4ec363878f0cb6 0x1b6c1da863d027e 0x165427e854e93cb 0x18f411e85331386))))) (q (q (q (q (w 0x133409f867d0d8e 0xb2436e86cb06be 0x109c36689e50db6 0x268227ec6a70852) (w 0x196c1a586c70f1e 0x1b6c4d98363139a 0x109c36684fd0a66 0xb2436e86a70852)) (q (w 0x26864e786da89fb 0x173a4d9c23304f5 0xf3e1e788b312c6 0x30c36784fd0dbd) (w 0x3640bb803c89fb 0x31c05080ad0462 0x18f409d80f1001a 0x44c4db89b90466))) (q (q (w 0x19f43e384d70dae 0xd6c21488a70d96 0x15c36386a7084e 0x1a9c1e883d50582) (w 0xfbc33d85f29373 0x140c401888902e6 0x1b4c28e855f0a66 0x135c26986d70d92)) (q (w 0x1b1c2af826b0b2a 0x196c16486dd0a66 0x1b1c34d86cb0276 0x44c45389b906c6) (w 0x13f436686a70852 0x30e06186cf0dbe 0x30a1f7c56b0b29 0xf9c43c40c3904a)))) (q (q (q (w 0x12dc25a87f489fb 0x19ee098827a896b 0x277a34dc2631205 0x135c36b893b13c2) (w 0x140443147f58b2a 0x1b1434e85018ad2 0x196c33e83e70c36 0x1b7436d88ff099a)) (q (w 0x1b5414886cb0592 0x1b341b387f48d3b 0x1b2c16486dd0ad2 0x1a9c21386cf0d3a) (w 0x14ec366469d8186 0xb2436e869d0feb 0x2226119885c8d3b 0xa4436588ff1361))) (q (q (w 0x1f1c33e48ff8daa 0x1b2c16284d311fe 0x1a7436c86a7084e 0x44c4da469d8d9e) (w 0xd2c36386db0f1e 0x1a744ee88a7084e 0x14ec4d0469d8d4e 0xb2436e855f0d96)) (q (w 0x8cc4db86c68f8f 0x1b5c23d855d11ff 0x157c3e3859509ae 0x1b3429d89dd0226) (w 0x1b2c16486dd0186 0xe3447f85588f8f 0x22ba47fc1131046 0x23fc36c884d0962)))))) (q (q (q (q (q (w 0x27743e388a70db6 0xa44353869d084e 0x276a34ec0c30daa 0xf9c4e246a785b6) (w 0x22be48f86c68f8f 0x26ea34ec8250d39 0x25dc25248ff8daa 0xf0c184841c9207)) (q (w 0x62423b43098b2a 0xc261b3830888ef 0xb6421d83631205 0x247e0f988fe9207) (w 0x108225cc5ff0971 0xacc27645ff9292 0xae427749b1856a 0x10ec4c649b589e6))) (q (q (w 0x26e64a4841e936f 0x10ec25249bb909e 0x27161ef89ba9387 0x1eaa49fc7cf127d) (w 0x26324edc17908fa 0x276c144829312b2 0x1f3c36686d502f2 0x134c36c843b109e)) (q (w 0xa441b682d892b3 0xa7c2e749dd8daa 0x11f44c687ab06e6 0x16416a89dd0512) (w 0x10ec4ac88151386 0x256626986d90daa 0x11de2a584770a9d 0x1b4c2a7c5bd0bf2)))) (q (q (q (w 0x14741f584df0d92 0x213c4a4842293bf 0x213c3e789df0652 0x1b3c4ac86df0dba) (w 0x271449f86d71346 0x24fe3e789a107d2 0x256625d82d50949 0x27724d1c5b10bf9)) (q (w 0x11f44e189c585aa 0x26e24edc7ab13b6 0x98c2bf493f927e 0x9da4efc6c70d8a) (w 0xa2416c49e1824e 0x24fa4f2c6d5136e 0xdc0ce493f909e 0x72414384c6833b))) (q (q (w 0x10ec4e184ad02f2 0x27a614f846693cf 0xb841eb80550959 0x173c0bd89e893d7) (w 0x24fe4bc893e93d3 0x27b623382b508c5 0x9da4f7c32d0845 0xbdc3d649f18466)) (q (w 0x2ca4f9c43b1386 0x2bc1bb40b3816a 0xb5445b89f587ae 0x109a45bc28d07e6) (w 0xa2436a89f790e2 0x30c3e789a113f3 0x196a061c93f0da2 0x14741ed83f510f2))))) (q (q (q (q (w 0x30c49f86d10dbe 0x1b7449f86d1116e 0xd9c4e684288187 0x1b4436687cf0d9e) (w 0x13f432d86df127e 0x21e636f86cf0a3a 0x141c1e2824f0afd 0x1b3c1b3887907b6)) (q (w 0x14743e786cd0186 0x1f3c4ab86df0dba 0x27e416440c38d8a 0x141e49f86d1049f) (w 0xf5428a80df0ffd 0x1f3c28389a090f3 0x276c44689b08a0f 0x255c164894104ca))) (q (q (w 0xfd432d83db0f9e 0x24fc36880c30a0e 0x141e3e789a10d8a 0x27941b189cd0859) (w 0x21c43e786cd0dbe 0x250416482890daa 0xa1c3e7824f0802 0x1b4416482890a0e)) (q (w 0x1f3c4ab80c3127e 0xb8c00883748187 0x1f3c06189a0849f 0x141e2a3857e8187) (w 0x12d411d81ef04e9 0x16042bf85230a42 0x30e4bc80c28a8f 0x109c1aa834f0d39)))) (q (q (q (w 0xa1c23e89aa911b 0x255e2d8860a927f 0xa424e6c3ed0841 0x23221fcc3f907ee) (w 0xfdc1fc89db8902 0x1b1c09789e58cb6 0xc044e849f98daa 0x22024e8c4a5095a)) (q (w 0x14e42ca488192a2 0x23224fdc6d712a3 0xcb421049fd856a 0x273a500c6db13ff) (w 0x11e24e7c6d70a72 0xe3446449e393c6 0x1572501c47b1276 0xd72502c463044e))) (q (q (w 0x13bc2768193123e 0x14b41e884a1123f 0x15745018289051a 0x11ec502893b1192) (w 0x133436b86db0daa 0x281e061830709ae 0xa42504c4bb0949 0x281c2ca4a0b890a)) (q (w 0x1540d54a078d9e 0x283625284ad097e 0x281e36e87f5140d 0x2322507c48108c1) (w 0x1b1c440883b07ee 0x11ec1ed86d51182 0xe44464483b8186 0x284e23d893b1423))))))))) (q (q (q (q (q (q (q (q (w 0x285614484851191 0x13b241dc83b1281 0x284c36b4a178976 0x30c36a883b0a72) (w 0x46c4f2483b8dba 0xcb41ed84210daa 0x1b44061883b0db6 0x1b7441d86db139e)) (q (w 0x1b3c33e8a070da2 0x273e0c988fe9077 0x260a4f2c9f507a1 0x278a4fac47b142a) (w 0x138c27382b1030e 0x108421183e907d6 0x114c2a086c90da6 0x1b6c46080c3065a))) (q (q (w 0x30c36a830713ea 0x230607683d4830f 0x27d436d84b1030d 0x30c26983070daa) (w 0x1b744fd86d9086e 0x1b64269867d0da2 0x11ec50241879076 0x1b742af81869077)) (q (w 0xa2415c88c8830f 0x27d445b869c93eb 0x61c36784270daa 0x23c446449fb8186) (w 0x1b544fa869d051a 0x133406184270646 0x1b6c4fd86d90962 0x140a478c187111a)))) (q (q (q (w 0x254436e451f8a3e 0x1a744ed86d709ae 0x1b3c47883f107e6 0x157c36a80c3030e) (w 0x12f447f41878dba 0x1574296891f049a 0x11ec49d8a151192 0x135c26686d70db6)) (q (w 0x2322478c3070daa 0x1b5c36d828d08f6 0x1b5426b84cd11e2 0xebc31e80c30b2a) (w 0x15a429d83df0612 0xc2636886dd030e 0x1b3230dc61b0db9 0x9142ac43098612))) (q (q (w 0x2546124855c91e3 0xdc06d49fb8906 0x232423d8940806f 0x1b5450a869d051a) (w 0x14ec06183090ad2 0x1a72184c1870dba 0x26824a0c289051a 0x1b7429d85690612)) (q (w 0x13344104309830e 0x1174252482189ae 0xc2618486cc9343 0x2692503c431094d) (w 0x61c36c86dd0ad2 0x1b6c19688ce934b 0x14e436b8a1988f6 0x1b740618469134a))))) (q (q (q (q (w 0x28024d2c6d909a6 0x1b1c09a88c3123e 0x146c296824b0c7a 0x15542ae8289051a) (w 0x30c18386d51192 0x61c1ef86dd0ad2 0x14b618486d1134a 0x20bc21383231391)) (q (w 0x11a423d86db0962 0x1b544ed88c90d3a 0x30c0c383090db2 0x1b32417c52d1282) (w 0x12642578937052e 0x14e421989a910e2 0x15a436a882f0dae 0x1b6416284d30dba))) (q (q (w 0x14b44a081870612 0xc264388a16830f 0x5e624081791205 0x23c224cc3df0b16) (w 0x14f4366452d8a52 0x30c24c882f8dae 0x146c4ef4499830e 0x1264478c58b0aaa)) (q (w 0x279a24cc0c307be 0x1b5c23d8481138a 0x1462481c6cd0a7a 0x10ec502491f86e6) (w 0x1b3429e86d7126f 0x12643678903134b 0x12660c386d10186 0x13de26081f309ed)))) (q (q (q (w 0x1f7a440c2631101 0x130447f47df81d6 0x26ac27b861c9207 0x145227bc323065e) (w 0xbe41e842238446 0x233c36d461d8602 0xbf414849a988f6 0x1b1c1d78926938b)) (q (w 0x2862493c24b0c7a 0x272636b80c308d2 0x1574493c9270185 0x1b3429e89c9065a) (w 0x277e2c886d90186 0x14b449384f711fd 0x277c36d855d13f6 0x1b3429e86d71392))) (q (q (w 0x1b642c880c3030e 0x12662ca86d10932 0x208436b89370db1 0x61c24c84d709a6) (w 0x18c04644998186 0x13d425e89ce89ef 0x25e424c482189da 0x23fe4bf85108933)) (q (w 0x120436b84cd12bd 0x30c0c384990592 0x44c13d492792f2 0x30c4d2818692bf) (w 0x249c2aa851b1286 0x249e26685950186 0x249a457c113115d 0x20844d5492792f2)))))) (q (q (q (q (q (w 0x12142aa855d0a52 0x1b5449386db10e2 0x61c16482871282 0x22ba493c0c30932) (w 0x8cc213842906ae 0x1b6c21382b90aba 0xb2449383db111a 0x30e0618499030e)) (q (w 0x1a9c4e8828d13c9 0xc6423d845d030f 0x1b5a24cc2db124a 0x1b64268884d08f6) (w 0x22be23d8998911b 0xe6a493c4bb0521 0x1fd436e494386ce 0x269628d880292ff))) (q (q (w 0x1b124e4c1c90355 0x1dc19046118c22 0x277e1c68290939f 0x280603c80770b9d) (w 0x281640285e10595 0x17624d4c4691351 0x13740b983390a3e 0xb2c2f285c70bae)) (q (w 0xf0c1e282e90086 0x17fc2b486c90da6 0x114c24883670186 0x25fc366861b0dba) (w 0x25dc49240438da2 0x30c36586d5142a 0x1e7c36e83670ad2 0x1e7c4ba86cd0c36)))) (q (q (q (w 0x1b2c4bf861b0086 0xe6a021c6d10186 0xa4c125863d075e 0x13442ae86d708c2) (w 0x10c36c8437111a 0x25fc36683670c36 0x1ee2021c6dd0da2 0x23240b9c391071a)) (q (w 0xc6414d84990aaa 0xc8224cc2db0daa 0x1a9c2aa8a0108ba 0xa341c6836f10b2) (w 0x27e43dc89e51406 0xb6c24c83230842 0x1b3c06186cb0daa 0x157224cc6d10086))) (q (q (w 0x18f445784dd8496 0x1b642b383af0a3f 0x107c4c8851e8ad3 0x1b642b387f50ad2) (w 0x1b7436886cd0932 0xc6414489fc8933 0x254a28fc2db124a 0x27d442b829102e6)) (q (w 0x12b40e4851f05fe 0x10fc36a82db094a 0x159c3fa86be8a3f 0x1b5c28f86dd0db2) (w 0x126406186cb0d9e 0xb6c0c340438086 0x12661fc83d6830f 0xc7228fc6bf0dad))))) (q (q (q (q (w 0xb7c256856980a2 0x175e14d83188b8f 0x10e02189bb0da1 0xf3a2ecc2d11411) (w 0x1ee41eb83cf815e 0x14cc4cc45e585b6 0x1a9e28e88028c37 0x7b60f681ef0b61)) (q (w 0xa420f7c2090b95 0x173c16c885786e2 0x223636a82a10536 0x1492457c9b90da1) (w 0x279a304c5dd0c12 0x270436c495385b6 0x1b644a986ce92ef 0x173a4bfc5610ac6))) (q (q (w 0xb64148837102f6 0x22343d584670902 0x10ec4f382d105be 0x11448549918daa) (w 0x20142f985e102d6 0x252421083330bba 0x1b24369839712da 0xe941d5845309f2)) (q (w 0x266425880c30d9a 0x25fc36d89910db2 0x11606186cb0dbe 0x1b3c44681790f55) (w 0x279c4a982d105be 0x1b2c4bf8045109a 0x1492022c6df0186 0xe14304417992ae)))) (q (q (q (w 0xb7c18e4215842a 0x223629385108c13 0x8562c082150af5 0xc6416d88e30d9d) (w 0x17cc21a84570526 0xccc10a85dd09c2 0x124436486d30646 0x13e42ff83a50756)) (q (w 0x20bc3cf86d70db6 0x1b344bc80c30d96 0x1b4402188af008a 0x1b44022882f12ee) (w 0x213a022c8af0086 0x85636888af0a82 0xbe42764045808a 0x17fe168831889c3))) (q (q (w 0x26aa417c33f1115 0x222e1488345090a 0x14f436b847b11e1 0x23c623d8936915f) (w 0x208249bc28712e5 0x20862aa855d0a52 0x26ac29481931205 0x24ec2ae84ed09ea)) (q (w 0xdb4288490388f6 0x1584481851e92af 0xb04482496d8db2 0x277449283630d9e) (w 0x24dc410848505b2 0x25b406186cb11e2 0x25d436f86cd115e 0x30c36580430da2))))))) (q (q (q (q (q (q (w 0x64c27a4043808a 0x1b642b086be808b 0x123617c848c85b3 0x22f2270c4e11355) (w 0x854021448d891a 0x85617b88c68087 0x26b4481833f1115 0x21ae149886a8d7f)) (q (w 0x173c50082a10641 0x10fc05780ef10b2 0xb6c0c383d713ca 0x14ec4cc85e50f72) (w 0xf6c06186cb0d9a 0xfb432d83df0d9e 0x1b742af86d10086 0xc8c21186d0915f))) (q (q (w 0x1b2c02183db0bca 0x12f40d548c78186 0x24ec21f84a5095a 0x3bc0b988c7109e) (w 0xcfc1a283d70522 0xf6c36a85e505b6 0xf7c36783ed0cb6 0x30c36586d10086)) (q (w 0x241621b883a9207 0x108c2a582af0a9d 0x14ec229851d0a9f 0x10c1f483eb09be) (w 0x1b7c36986c90da2 0x22bc48186cd120a 0x1b642af851f0dba 0x22bc48186cd0a76)))) (q (q (q (w 0x20ec28f49058dba 0x1b3429d8905109e 0x22bc48186d9086e 0x22be36e855f0da2) (w 0x10c1ef88c70d9d 0x27a414849038da2 0x23a416e82cf06e6 0x241636a83d707aa)) (q (w 0x3bc07686590b9d 0x5ec2324905920a 0xa442e78481053a 0xb74167836d06e6) (w 0x25b636a83d707aa 0x242c16087bf12c5 0x25b407780ed0b9e 0x14f436b89050862))) (q (q (w 0xfb432d83db0f9e 0x1b4402183df0d9e 0x1b3445780c30d96 0x1b6e48186d90db6) (w 0x1192460c3731181 0x173c481c17b0542 0x1b6c23d896d01de 0xfb432d88c10f9e)) (q (w 0xf6c36883df0d9e 0x22bc06186cb0086 0x11f44b884648db7 0x173c14882a1068a) (w 0xf5416e82cf06da 0x21e24b9c6d507ae 0x1b7c2a7851b0af2 0xf3c011846508f6))))) (q (q (q (q (w 0x114c36486d3063e 0x1b1426f86d90ac2 0x25cc07785cf0542 0xfac36d88c712ee) (w 0x196c45788c107d2 0x1b441ef86cf07da 0x30c365804307b6 0xb621e7c6d10f7e)) (q (w 0xf3c36b853d118e 0x1b441ef86cf0d9a 0x26a423242d98086 0x1b642e782a102f6) (w 0x24144b6843b01de 0x23042c8853d0dae 0x26621e7c0c30d96 0x153e06186cb12a6))) (q (q (w 0x15942a788f10d7d 0x30c36586d50d8a 0x10c36883df0d9e 0xcfc1a289dc8a9f) (w 0x1e7c26886d90bca 0x153c36b86c5128a 0xb6420d884f079e 0x1b3c32d88af0d9a)) (q (w 0x30c36583df07da 0x10e02183db0da2 0x283a16cc04f0641 0xbfc14843cf8536) (w 0x15e614e831e8a9f 0x10e36889490085 0x15422e7c367073d 0x10b2139c4e904e6)))) (q (q (q (w 0x1b2c2f2c94101ea 0x10c09e86d50186 0x1b163e585948d7f 0x1b4629d80c10b9d) (w 0x2504369c0f5084d 0x1b5406186cb0086 0x1b2c2f280428db7 0x18422f2c6d50186)) (q (w 0xa4c46946118582 0xf0c1d1879f0582 0x16544e586df13b6 0x1fd436680c106ce) (w 0x1b2c021894109f2 0x1b3c2b186d50186 0x120448c47bf8cfa 0x14f43e786d70536))) (q (q (w 0x184418c47f58d9a 0x1b2c021894101ea 0x184633e86d50186 0x26ac1da88210dbd) (w 0xa6c15a87db0f3e 0x1fd42ca86110526 0x1efc36e86cd0182 0x179409d867d0c7a)) (q (w 0xfd434e86cf0ac6 0x3d436d83db07fa 0x30c36580431282 0x250a2f2c6bf0daa) (w 0x268446446118a76 0x13e44cc89d50dbe 0xa1c4928319128e 0x3d4213840105ee)))))) (q (q (q (q (q (w 0x30c36586d51282 0x196c367855f0a76 0x18f62f280430d9a 0x1b1c31e8a1313ad) (w 0x100414382f7124a 0x250407a86cf084e 0x1b5406186cb0086 0x18f627c85e50cb6)) (q (w 0x1b7c18c82db0c35 0x1b3429d895a8c37 0xa6c30d465b8abe 0x157c27c865b13b6) (w 0x3d421383f30d3a 0x30c36586d51282 0x1b1a30dc0430c7a 0x1b5450a465b929e))) (q (q (w 0x230c4d846bf89f2 0x250407a82db0632 0x1b3e28e855f0daa 0x1e7428183950a95) (w 0x1b5c23484d10866 0x1b3c36c893f098a 0x14ec35f86df0a3a 0xfcc34e861b0d9a)) (q (w 0x3d431e842707b6 0x30c36580431282 0x109a1cac55f0daa 0x1b2c4a080f50802) (w 0xa1c2f286d50186 0x10c1ca86dd0592 0x186e11384648a07 0x1b5c240829b0aba)))) (q (q (q (w 0x18f6366853d0f9e 0x140c31e895312b5 0x30c36580430592 0x18f44cc83950dba) (w 0x10c1ca86dd0592 0x196a34ec0c30d96 0xc6415a84f503be 0x44c36a894101ea)) (q (w 0x1b6449f851e8cb7 0x18f434e865b05b6 0x1b7428182c90bca 0x250407a842d072a) (w 0x10c06186cb0daa 0xe44148404392f2 0x10e4cd80428187 0x12d2164c3ed0afd))) (q (q (w 0x1eea1cac5230a42 0x2ac0a744b58876 0x170c0d34027804e 0x23d41ea45038b5e) (w 0x170e47a83d68a3f 0x6ec17783870421 0x6ee07e80fb030a 0xf62108c19f03b1)) (q (w 0x168a177c2db06e6 0x10ec256438783d2 0x18f626488b08bcb 0x21ea32dc1f104f1) (w 0x1d40ec469d8ac2 0x1b2e0f482788d7f 0x2607380e90011 0x1b3e11b826704ed))))) (q (q (q (q (w 0x99c13b82130afd 0x7840f185ae8dab 0xff41fd82908daf 0x9da36cc42707fb) (w 0x55a36dc25d046a 0x11c23cec1e103c6 0x13e447c47bb83ce 0xf5c05783d08f7f)) (q (w 0x1f6e1a5842a8f9f 0x7a3fac5a90b29 0x6560478093032a 0x28608480a10219) (w 0x20864e1843b13b1 0x173a427c59b083d 0x39442f45cf8a76 0x21ee14d829090f3))) (q (q (w 0x126a096c12d0cad 0x22c625788af834a 0xc62461ca110aa9 0xbfc2e348c7868a) (w 0x23e60f884e89193 0x54a482c1a5093d 0xe2c4e240a98152 0x1e9248cc3d907ae)) (q (w 0xb0424f47a58256 0x12b44e484a49283 0xc7415989189287 0xb6c25649498642) (w 0x254e23484e4929f 0xd824adc84b0eed 0xd340fb436185fa 0x6be02881ae92db)))) (q (q (q (w 0x25ce011802508cd 0x12a24bac1e903b1 0x1a446842118422 0x25de1c5837691a3) (w 0x118a14ec29d1141 0xfec07a48a188f6 0x25fe2148979885a 0x126a4c8c1e704f1)) (q (w 0x10a42e0449b8866 0x266e15a82a49333 0x13b22c4c5890f5d 0xbe425647af890a) (w 0xcc447c49a1894e 0x186247cc4cd0b4e 0x188a4d4c06f00ea 0x26a64d4868500d6))) (q (q (w 0x1b2a4d8c5a513dd 0x18824dcc59904d6 0x26ee3818681024a 0x1bd434a80e10ce5) (w 0x271625e84a69383 0x9ea471c4cf11c5 0x275645589cb8b3a 0x275e37e80750d01)) (q (w 0x1dcc009800f0bdd 0x4c00786a093b3 0x17aa4edc0150dde 0x54347800f0026) (w 0x5435249dd8d1e 0x279e383800f0026 0x21b24f4c3e70af5 0x21b627784f505fe)))))))) (q (q (q (q (q (q (q (w 0xb24fac32f0841 0x10ec233402d8542 0x1c2414b86fe93f3 0x280621d846293fb) (w 0x1cca501c38b06e9 0x13d2504c32f0676 0xf7c4b24a0f90e2 0xf7c1f6866692cb)) (q (w 0x285e28e87349423 0x286621488d70801 0x26f250dc52701e9 0xa2420049bd8a36) (w 0x284442a4a1d850e 0x284650e842890ab 0xd461a883570521 0xf5a50fc1c913b9))) (q (q (w 0x15fa510c2e101de 0x133c2744a2387be 0x289e146835c944b 0x17aa514c24b1011) (w 0x1a22515c07700f2 0x28b63478563116a 0x232a517c8e7084d 0x2772518c4d903d2)) (q (w 0x10fa519c1f303ea 0x21c449f4a358a16 0x11ec277493f8512 0x28e602b80f0946f) (w 0x25024e3c571138d 0xd641484a3b834a 0x233e2cc88ce947b 0x12844b3c9670a25)))) (q (q (q (w 0x25ee21d897a947f 0x2906289843b1199 0x6ac02587c10609 0x270c254848b02be) (w 0x169c33e81e9099e 0x12e23486950d02 0x1a242138a230d15 0x169c02582d505ea)) (q (w 0x159434082630d2a 0xf6c2bf404b8cfe 0xa4413185650096 0x1a3c520851b0a4e) (w 0x1a5434085a70cfe 0x288e1ef86888f83 0x1444294817713b9 0x25ac4ee4a418876))) (q (q (w 0x291621d85291487 0xb7c4e1843b1191 0x2c42f582df1042 0x10ec52285131276) (w 0xb4442b48c98542 0x7240d489c30bd6 0xa6c150868f1192 0xa441b885ea90af)) (q (w 0x215c25689a105be 0xa6c150843b0d1e 0x2774241846290af 0x270c25f88c99482) (w 0x149c294829105a2 0x10ec34788570a22 0x27a432b44bf8536 0x2bc344810b0ac6))))) (q (q (q (q (w 0x171c2f5485786e6 0x14c4110885693d3 0xdcc05288ff0a36 0xc0c17f898d13d2) (w 0x270c2cf84af0602 0xa342ec82d10d2a 0x215e34c843b0d1e 0x2084453891b0d15)) (q (w 0xdc43f685eb05be 0x239c343836306da 0x24c44ee491b8876 0x270c25688210392) (w 0x42c32b49e98876 0x131c47081d1039e 0x17aa470c563095e 0x27a416f8a418406))) (q (q (w 0x243448d85110a56 0x1a6440488570522 0x1a3c150829b097e 0x19f225fc2930876) (w 0x202441a8597123a 0x1a6425f86850ff6 0xa8c006837490af 0x17aa48dc29105aa)) (q (w 0x93e127837305c2 0xa8e171800b0545 0x270c25681c91485 0x10ec143829f049e) (w 0x215c2948527097e 0x270c2418a1e853f 0xa4448d89831342 0x12fc21d868f053e)))) (q (q (q (w 0xa7e42b85290a4e 0x10ec4e181c91191 0xac52048c990ae 0x24ac025891b88c6) (w 0x232417a82f705f2 0x146c34782911342 0x146442b85290a4e 0x10ec48d404b8876)) (q (w 0xa7c28c804b0902 0x259a025c8570876 0x12e42b804b0876 0x6a42538a3f0959) (w 0xa7e21d88570096 0x12044f682250ab9 0x268414f85270522 0x8044b589dd0352))) (q (q (w 0x10ec42b804b0d1e 0x12b44d0824e853f 0x1464025800b097e 0x93e21d829f121a) (w 0x290a25fc4270b81 0x144c294824f0352 0x10ec42b804b053e 0x12ec23e82908097)) (q (w 0x123c1438820849f 0x144c4868529049e 0x6a44e189dd0402 0x119c0c8868f00b2) (w 0xa7e02587ab0876 0x5940d548579392 0x1f0248dc29f1193 0x1434298848108f6)))))) (q (q (q (q (q (w 0x1eac48d8857071a 0x5ec2f547c18096 0x144a48dc0b110af 0x119c14f891b0f82) (w 0x215a3e0c04b0876 0x146242bc4670406 0x10ec14f88570f82 0x26a446d429f8096)) (q (w 0x225416f80910c32 0x12c233816d10ae 0x133c21d829f095a 0xaf429885130cfa) (w 0x64424782890572 0x1a5402587ab08ce 0x131c0e881cd02ca 0x10ec14f84a71342))) (q (q (w 0x215c02b88e082db 0xdb41c786890cfe 0x149c473890d0a22 0x16640b684810522) (w 0x12c3d5868f0d2a 0xa7c25689a1094e 0x804486416d8876 0x5b44e2824f13ba)) (q (w 0x1eac23381910d1e 0x10ec14f84a70096 0x5b602b80f68097 0x1a62127c2db0639) (w 0x594138429f8aba 0x1674381426f84de 0xae424742718b36 0xeb41da864a8cfb)))) (q (q (q (w 0x19541d787628f83 0xee432347c18f82 0x2c410243b98e76 0xd7a058c21b0a1a) (w 0x1d221afc289051a 0x271a1dcc7c10772 0xebc39243e187c2 0xebc3b0450d8c8a)) (q (w 0x12c34b47c18ca6 0x14d4299869110af 0x21b6243886c91c3 0x155248dc1f109cd) (w 0x51a4b3c451089a 0x17e42df85bd000a 0x11140c184790bee 0x186409b868a800b))) (q (q (w 0x67c25445f78fb2 0x27262d28a248fb3 0x9944f4c0e104a9 0x2e406e4a1f8aca) (w 0x1f4e26a87d2947f 0x2906130812f04f1 0x11c24ddc5f71375 0x166431e44718b3a)) (q (w 0x1aee00a86ba8c7b 0x1a9a521c3450f5d 0x166434e46a78b2e 0x291620685ce8d3b) (w 0x11b2487c40f121d 0x1044300446d8996 0x218e2b188628c03 0x2852207c40f135d))))) (q (q (q (q (w 0x165c36749af8516 0x102e20587f48d9f 0x22ba3fac5a513fd 0x167c51848af8ade) (w 0x210e421898c93ff 0x281240dc40d1035 0x57c436498d84fe 0x23f62cb88fc90db)) (q (w 0x15fa484c2871211 0x16642744a058b3a 0x28c620683c8942b 0x1b52523c4050841) (w 0x111c1ca46d58b3a 0x1b4620886d0872b 0x2582237c44508dd 0x13244674961882a))) (q (q (w 0x2926209839a919f 0x11b2525c5a10845 0x158c300446d8b4a 0x103620686108c03) (w 0x22ba308c4090fe9 0x10244d847f589aa 0x1eee2ce87ba915f 0x273247ec55f11f9)) (q (w 0x16744a249b18b36 0x1f0e2d387c2939b 0x276a440c5a91101 0x14c428949db8dde) (w 0x340784a4d921a 0x9ac5024a4f8016 0x2226444855c94a3 0x44c44487dd0df1)))) (q (q (q (w 0x4fc370865d0c7e 0x25323eec2b5027a 0xf9c35348898996 0x1eac21d8980929b) (w 0x294e16d89489303 0x13be226844f09dd 0x123a524c2971491 0x6aa52ac46313da)) (q (w 0x295e25384a500b2 0x1a9a4d1c9a308f1 0x8842ab4a5987b6 0x28c61b38a308443) (w 0x296e25389a1098d 0x29763be846b0f15 0x3c00980150c09 0xb7c2d64a5f8eee))) (q (q (w 0x14743a34a618016 0x13b418189aa94c7 0x145e29585168607 0x19e261806703a5) (w 0x3c009801502a9 0x540a741d38896 0x10f61c6843c8987 0x14ae31983310e69)) (q (w 0x1562532c26b0d39 0x13c2f548dd91ba 0x29161da8a4494cf 0x299a534c2b90ab9) (w 0x7ac30c4a678042 0xf144de857e94d7 0x29b616d8924937b 0x1a4a537c5630afd))))))) (q (q (q (q (q (q (w 0x29c634b804b8096 0x12c42cc851d0af9 0x91412481d294e7 0x151e2cb85468493) (w 0x54009800f0c19 0x3c0a84a758ed6 0x13543bc4a77802a 0x3843334a7989b2)) (q (w 0x69426a849c94f7 0x15bc12b4a7d8ade 0x2a0614b891094ff 0x1bca53dc0eb14f5) (w 0x1652541c56b0ace 0x3c3584a858b42 0x195a543c013002a 0x1b9a072c0e501d6))) (q (q (w 0x2a2631f867f0182 0x2a2e08e81210c51 0x17b2543c759150d 0x1d9c0098015001e) (w 0x276600a89d8951b 0x1e82368c3b50da1 0x2a4626a8a8f834a 0xc4a549c34d09e9)) (q (w 0xd342784a95882e 0x11540c18478952f 0x2a6e03a87289533 0x2a7626d807503b5) (w 0xffa175c2eb1319 0x40e083810300ca 0x182a1ffc4d90b29 0x8340ff85250b9a)))) (q (q (q (w 0x22b43c7870c83ff 0x136c26a8730841b 0x263625887f48b9b 0x2a7e14b84d70621) (w 0x1bfa490c5a91241 0x10b40ef811308e2 0x2a8646982b509ea 0xa42551c59d0dfd)) (q (w 0x2a8639f88711542 0x9a2552c3e90bb9 0xccc4a5426984ce 0xfac1f485de9297) (w 0x24ce1db8932954f 0x152a552c3eb1549 0xede1db8423055e 0x1992554c07910b5))) (q (q (w 0xf7c1f687391182 0xb6c3e74aab87b6 0x2abe4b187e6955b 0x107a307c2c10c1d) (w 0x16c455385078a0e 0x2ac636782771266 0x258a283c50704ed 0x150c13b4ab385b6)) (q (w 0x150c2c5857e8a87 0x1dc16e831c8a87 0x98c2b28986956b 0x3a607485aa930f) (w 0x24ba55bc1df08e1 0x11ec2ab4ab985b6 0x2af62ce82769577 0x16e425c4abf84c6))))) (q (q (q (q (w 0x2b0607086648973 0x21862b284c910c1 0x1894561c35b09e5 0x1540784ac5895e) (w 0xb6c3ef8738958f 0x3bc55747df8582 0x1ce41ed8aab07ae 0xa245504aaf87be)) (q (w 0x1fb2564c349124a 0x10b2565c7fb05b6 0xfec1a84acd8696 0x1994567c42d0852) (w 0xb743f34ad18c4a 0xfc44454ad39552 0x464568873a95ab 0x1cfc08981270246))) (q (q (w 0x248649087b895a3 0x2b5e28c890d06e9 0x242256cc9ad10e1 0xd442164adb867a) (w 0x2b7e2d3827a95bb 0x27a2520c5a91481 0x121450749e984c2 0x1e6c1b0831c95c3)) (q (w 0x2b8e0f4847086c3 0x2b96131859d13e1 0x1fd2573c81d0ab9 0xb1453e4ae98862) (w 0x26b45074a7d8962 0x1d0439f8745103a 0x7a41198ae6903b 0xc041484aeb84ee)))) (q (q (q (w 0x1f7e3ef85e495db 0x95a073c0e701d1 0x16a44f040e98aca 0x254e257895295df) (w 0x13d2578c35b0855 0x1ac44d4af38692 0xf7c07589bc9137 0x2bbc39d4af58aca)) (q (w 0x2bde3738aef84c6 0x1a1a57ccae30e89 0x67c3ef4af795ee 0x13643a084d50e86) (w 0x25223efc4db0e4a 0x12b457dc89500aa 0x2bfe16d894315fb 0x10ec3ef89870e72))) (q (q (w 0x136c3a187410e4a 0x1b9c39f84d509b2 0x78455847df8d9a 0x98c2b285a908e2) (w 0x29b424649878e4a 0x2a941a682a7155e 0x79c3ce87450c4a 0x1cf438a847103d2)) (q (w 0xfb433286ab0e7e 0x159428383df0e72 0x16a413187490b82 0x2b4c557448d8e76) (w 0x79c3a28625069a 0x1ce41f6866503d2 0x12342388aab07be 0x159428386cd046e)))))) (q (q (q (q (q (w 0x1d2434381270b82 0x1cec37385a904c6 0x1cf438a898715ee 0x2bdc366823b0d56) (w 0x1d2434381270b82 0x1a9a246c73b0dce 0xedc553450784c6 0x11c42be81bd0b62)) (q (w 0x98c2b285a90d4e 0x1cf438a81270a66 0x1b9c39d85c10d56 0x298c34387470e92) (w 0x2bdc11d8237091a 0x1ffc57a43b78e92 0x1a1a246c56501d6 0x25ba355c73b0fbe))) (q (q (w 0x121414886ad06da 0x13d425e84bb090e 0x156239ec73f09e6 0xd3446f479d8a4e) (w 0x11c43dd81df0c4a 0x98c2b285a907be 0x2ada3efc73b024e 0x1b9c343873b024e)) (q (w 0x20bc1b689208fff 0x170439f873d0646 0x149c4ab48df8e76 0x242424282911243) (w 0x1eec312834d1526 0x8cc57384530432 0x1ce43ff88df15de 0x1b9c39f84df0fbe)))) (q (q (q (w 0x1cec3438127076e 0x73425447df8d9a 0x98c36547ff8386 0x1f7c57c48df8b52) (w 0x1cec34381270dce 0x27c0ff47df8d9a 0x9541e2857f0702 0x27e2b283df01d6)) (q (w 0x1cec343812708e1 0xdb44ca41ff8dce 0x255e14883818a4e 0x1cf4312835306b2) (w 0x1cfc0ff81df03ce 0x1a1c366809f0e72 0x98c1db854109f2 0x1b9c2e0873b0b52))) (q (q (w 0x1a1c11989e0813f 0x1b9c39d85a904c6 0x13d42608a0a83ff 0xd4c51e44c189e6) (w 0x1e74260c4c106a7 0x114c10c897d0d5a 0x1cfc43681ff15ce 0x7640ef84df076e)) (q (w 0x1d0c0d288750c4a 0x1d437386ab013e 0x1b3434387df0e4a 0x27c3658744813f) (w 0x98c34381270d9a 0x27e373873b0b52 0x98c39d85a913e1 0x26c0f741ff8dce))))) (q (q (q (w 0x165204dc25704a6 0x18c04941ef908e 0x2b9c26c81ee84a7 0x1cec2d485c103fe) (w 0x27c1db86e70aca 0x16a436586ff0d9a 0x1b3437382630e76 0x49c343409f8dfe)) (q (w 0x27e39d86ff013e 0x1f9a0f7c5330e8d 0xe406c41ff818e 0x11f41ac84f4876f) (w 0x92c240855c8b53 0x1bfc23886e68d57 0x1d043e583fe8e7b 0x1bfc373859d0aca))) (q (w 0x28bc49384f28fbf 0x77c312835b0b52 0x1b9c39f84710f76 0x2be421d809f0dfe) (w 0x21d63ef86ff0dce 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(4,123615100291544634567647238),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(15,109412682498185),(19,116009685147786),(22,69823103782471361639809159),(27,6789163015433339715729),(31,1121528813870252208),(33,770094),(34,1085495067505270953),(37,133606165790750),(51,39881586462531092713983585345520926858),(77,2474736252199820223822533220450344),(79,1835094),(80,8117414157133615882380),(81,116560246309013),(84,98416425255046),(88,16443400371),(89,63475173277808086433841299),(97,1103507267864068296),(114,85768014356507),(115,117570471193471488694116358),(116,32989308600346),(121,14631010459),(122,1026944424327389391),(129,4543799557155107736773363735101585),(150,702614870398582801),(162,80273610948643),(163,1324114368224616454),(167,91819019944070),(168,94018043199622),(169,98416089710726),(170,124804368777350),(171,14905419600110310195234),(172,92918531571846),(173,95117554827398),(174,99515601338502),(181,194621209362531),(182,119860391796882),(185,1103511116020621519),(188,2434178864865468816020628893401122),(190,126455112851590),(195,8929305124793776562383),(202,62871485144761566481203340),(206,70124486732194071539032209),(211,10994736881380184383498),(213,11544125578),(214,15704883371),(215,15704875151),(221,9135411188751258165245873797788206449078548275226),(233,124806650757288),(246,123616834470152191827386402),(247,133049028108374),(252,16107577488),(253,4058639506978097152017),(255,689133765377704022),(258,133052988022930),(262,131951059410991),(264,71335294236765365886902286),(266,1026942225236975816),(267,1103452285638115420),(268,15705358563),(272,1121523863249158325),(273,134156727763129),(288,297135834677144667480610062360),(292,136904432885932),(295,1058466322915647630),(297,62870636653085369849487502),(308,15089887047995372142626),(311,1548444),(312,1835137),(313,21270102396308701303088187693498638369),(322,14794739153262386675778),(334,1085481323139809415),(335,127555697836062),(337,8043708269824413597895),(353,2028466290842674116885172300431366),(355,127007620407462),(356,4722915985802368876573),(357,12175328513094859710474),(358,12175328519691929477130),(364,932356186828923019),(370,8634067138824709456076),(373,262473514905463726972644950026),(375,8966176086145690189971),(385,1085496168627699853),(388,72846451646456524242059469),(389,2271899778577775247328590166507564),(424,1026944424327389329),(425,1085492868750647441),(431,1080981022584717456),(432,72543814313632103021019278),(437,12470512453668838203410),(448,136905506906325),(451,2454451369739769748374696365514784),(458,299616854756740847033538379810),(475,7416419864085382987921),(476,136354475475033),(487,1121523315976560841),(496,3579091738697908314141),(503,4722897970854976274491),(508,1026942225773822109),(510,1026944424931295389),(511,4722915986902283436079),(517,4501537039220809932831),(518,517963990832963654),(519,481935193209561117),(538,194621209395299),(539,16242262243),(540,13282155690358707970088),(542,134706416476340),(543,16242229475),(544,544997684566941737),(566,508966138433773641),(567,2454431560583041301546289728946210),(568,35738087718944),(570,35738087784496),(571,7301984406539018407394448899768392),(572,13282196222757367775272),(581,1080992019110232232),(582,601677548298014220430996889631),(583,1117024664621220008),(588,8412701696994047139994),(589,36876480744838482845556778),(602,614091710584585833374241325254),(604,2271899778577775211286597128749090),(607,14765654111),(608,75264524628591469214933137),(609,68915413320611904489603206),(610,8892384613399460028624),(611,131957301805228),(622,16712007833),(624,1085496168627699915),(631,16175112368),(635,53199119357155448965939336),(638,4722888963654446178333),(640,4390843053533370474525),(641,2150183023526277184971203076702218),(643,544998783004975163),(646,927825092632322126),(651,8966135550450710519986),(655,542281211494700017224956706848),(658,13724918087124272185396),(661,8929151952371149840465),(662,16712097973),(663,136355885252793),(664,136355885252788),(671,15053083661530871677014),(673,38690090875712908856623136),(675,20273181387086684332415868167225049122),(676,316949224232560298457716695088),(679,1067478470241165512),(692,936862535503929483),(700,936862535436583047),(708,4464539943539661078553),(721,2454451369739769748374696365522976),(724,1085494517279621265),(725,14351864145614343323654),(726,1035941727305842822),(727,14315123789751604543522),(728,15089887040847405711394),(729,3318025),(730,3318029),(731,14499591230488700059682),(732,14647165183078376472610),(733,14794739135668052885538),(734,14499591248083033849922),(735,3186983),(736,1835103),(737,542278793643060787966607294496),(739,1058470171206344843),(741,34458075442046894512341010),(742,128656685785135),(743,4243174525351855054870),(745,80273610948675),(746,1099011915513651410),(747,1040445877025063113),(748,1085496717980852429),(749,3318099),(750,14942313105852063088706),(751,15052993570294320398402),(752,3187019),(753,3318105),(754,1094503917571096746),(756,3187027),(757,80273610948638),(758,1035908187906162790),(759,1089951383434608754),(760,1080944184179867760),(763,123154966519841),(767,1058460275534569670),(768,50033282244637),(769,702641815480746012),(770,1116972981198831736),(772,1058460275534053515),(774,1053922586415644778),(775,914292853273387022),(776,508960090381475872),(777,53332421574688),(781,127558852591801),(782,130306826453197),(797,684627416971264024),(798,62129588273200),(812,127008761307271),(813,4722875425365692776465),(829,4722659247634971303953),(830,1117024664621293736),(845,544971292999614496),(846,62129588371516),(848,80273610948666),(850,80273610948672),(851,66528171753532),(853,136904701452441),(854,98967590600790),(855,981864992377716826),(856,1008886590141939808),(858,1099011915446534354),(859,4722911481653858386011),(861,1026919683100868776),(863,4058639506978097152031),(865,4722897968105995878491),(866,9150620958851165175902),(869,4722875425365692899360),(871,66524815990816),(872,4464630029828476887065),(873,1026944424864284879),(874,549489736436588576),(875,117269494144196338226946082),(876,1026944424058880157),(877,4722659249284574347289),(926,5771755552),(966,7583703057),(967,9664602161),(968,508960089509019718),(969,126457662546031),(970,131956831281254),(971,531485236149411907),(972,531485236149411875),(973,113813011112078),(974,136905506857144),(975,16108011631),(976,4058499894839557218321),(977,4722659247634904252433),(978,4722659249284238778385),(979,94017909022854),(980,4722875425365424341009),(981,1094503917638443206),(982,8707921672962785788108),(983,1121528814205796553),(984,4722803380417380745247),(985,4722897968105123438651),(986,8855473062466563088465),(987,123709823754443),(988,1058466873409683663),(989,292766414526480401),(990,1026937277300465809),(991,124807925784691),(992,8929233021562488823895),(993,508942495779250208),(994,8855139778499468304443),(995,4722884448509946716189),(996,15705260155),(997,16644882551),(998,131956831281259),(999,120960977551507),(1000,990912328101912715),(1001,481917598943272974),(1002,4058765607767663427598),(1003,495454786104311822),(1004,129758144315435),(1005,1013430876330262673),(1006,8301940166106612375610),(1007,1117019157734015023),(1008,38690090871220856651710520),(1009,576496490391207968),(1010,132506252337312),(1011,80273610948694),(1012,132506252288160),(1013,4722803382616404000799),(1014,1785951),(1015,36875705900513246224801823),(1016,14630740026),(1017,707150362641645626),(1018,486447590205251631),(1019,8412728729038447321295),(1020,1013426478417297472),(1021,1687647),(1022,778304),(1023,129206173704365),(1024,136354475204704),(1025,576524531696107580),(1026,14315123807345938333762),(1027,16643973178),(1028,16643973150),(1029,131955220668446),(1030,4169401061505165950993),(1031,136355683164224),(1032,16241320000),(1033,549504033309442142),(1034,1094504467595583658),(1035,4722803382616874156064),(1036,2031745),(1037,517964540790104090),(1038,75264598402037169666179158),(1039,136355549806721),(1040,8966198612941531087050),(1041,8670983144970466771151),(1042,778286),(1043,936862535235272838),(1044,1876063),(1045,1085489020191482032),(1046,16644874359),(1047,1085492868750647503),(1048,990912328639307915),(1049,126457662529566),(1050,1007646),(1051,1035913683047817277),(1052,1089956879381569597),(1053,136905372786914),(1054,13825335360),(1055,16643981407),(1056,1089999759597133854),(1057,1117026313418997970),(1058,131957099716711),(1059,16241320039),(1060,126454307012635),(1061,16711983288),(1062,16108044399),(1063,436900847076180000),(1064,1053965465556877359),(1065,128657893744736),(1066,123159933321309),(1067,129208119345182),(1068,1080987070167130256),(1069,1040445877024571527),(1070,35737886261277),(1071,481917598876016666),(1072,508965588342104106),(1073,50031738896413),(1074,101716705247376),(1075,4722915985803443003484),(1076,38689795687284131097862161),(1077,113808983597127),(1078,1121528814071316649),(1079,4722915981403986812957),(1080,1085492869623087313),(1081,136347294523422),(1082,74962366992124426924187680),(1083,3505174133821935853582),(1084,481935191867514909),(1085,8523422699330979070151),(1086,936862532081139847),(1087,1008927826727501980),(1088,5050916748227246663339448310652960),(1089,797207507151290400),(1090,36876480744837932821069866),(1091,136347495784491),(1092,544997684231815238),(1093,75264524655621865488376012),(1094,1121529913046376658),(1095,38690127778220901726117917),(1096,129207784136843),(1097,1058466322848465038),(1098,129207784038539),(1099,644075223075119146),(1100,8744333213820420489264),(1101,4169459582458711498769),(1102,1094495670428672202),(1103,134706416476306),(1104,1121528813870399654),(1105,12507342888122402275394),(1106,1026944424797135008),(1107,132506252443855),(1108,1058466323049865370),(1109,131951059542065),(1110,1080943079768596527),(1111,508960090113040416),(1112,71633356313175553191927855),(1113,114363102093451),(1114,1026944424931451080),(1115,1090000317541212365),(1116,85766202433595),(1117,123709756711120),(1118,74962293209726508034818248),(1119,8744306190573187448874),(1120,1094495670428213395),(1121,1121529363693338845),(1122,58828167438379),(1123,1085481323207401670),(1124,12148105354),(1125,38690090848701209583083568),(1126,9187577558973267345608),(1127,62129588469840),(1128,5276250742471822540847),(1129,1085491219147604166),(1130,136905439903956),(1131,15101173920),(1132,38689795687284131098124336),(1133,4169459582458442948622),(1134,9187307281415725088828),(1135,4169401045560301314080),(1136,129200737411102),(1137,531486884946993199),(1138,932353984919879819),(1139,133605831188693),(1140,1094498968963555482),(1141,1058466322915647686),(1142,544998784414572632),(1143,4538335941879778246681),(1144,1121529914053189863),(1145,553991138517336086),(1146,8154037394664548139040),(1147,542281213265587448301073661984),(1148,508963937799643153),(1149,35738087735322),(1150,66528171901022),(1151,1099011914909565140),(1152,4501275802401184669725),(1153,127558852665479),(1154,36876296263881447094837295),(1155,4501537040870950027329),(1156,1035948324778795213),(1157,62129588420682),(1158,133605831123122),(1159,3948017612972643049501),(1160,4353868498392762802201),(1161,9187577560622601748679),(1162,1121531012893655225),(1163,3579091739248066830368),(1164,8412701700842472407194),(1165,38689795687284129957158929),(1166,4722915986901679333423),(1167,1094498968963268755),(1168,1121529913046425813),(1169,508965588342366287),(1170,1035942277397692616),(1172,33249039131134402605867025),(1173,1121528814205984976),(1174,576525630872207451),(1175,1085491219147604103),(1176,132506655146153),(1177,38690090776634817505730592),(1178,4722803383716654284832),(1179,1058472370229600461),(1180,4501415413990170116127),(1181,136905574195431),(1182,4722803383716452499485),(1183,8892384612849704247497),(1184,7489927593560938135594),(1185,129207784521866),(1186,576525630872207419),(1187,15906644173),(1188,8412701699742960402574),(1189,4722875450107657723981),(1190,544998782937825309),(1191,1058470171944542378),(1192,16712007849),(1193,8744806100027833172016),(1194,8375353294700285845574),(1195,9187573048775831814344),(1196,1085496717980950733),(1197,15369437304),(1198,576514084724998176),(1199,725149913113362480),(1200,4353827965996116467737),(1201,114363102478471),(1202,549492486960726042),(1203,2040037),(1204,16712106137),(1205,136904701657257),(1206,8892272009661457465512),(1207,136905506832565),(1208,936862535235461255),(1209,127008760782983),(1210,4169459592354651783182),(1211,133055739748498),(1212,8412728729037641613469),(1213,1099011915513651385),(1214,136905506963637),(1215,1026944423991443613),(1216,8966176093294126809288),(1217,1044962122311254216),(1218,1013430876397346961),(1220,4501415417289308979231),(1221,71032878431577794735104200),(1222,508965588342104111),(1223,544999334170386520),(1224,4722659249833927507985),(1225,4058644027621698166801),(1227,136905506857170),(1228,14765260895),(1229,128108541304966),(1230,4169428084752130891850),(1231,3468402267055859392541),(1232,129207784546474),(1233,2434149150677748454006948261855266),(1234,1103452285168222268),(1235,8634058125577939419334),(1236,113259361722383),(1237,1085496168627699916),(1238,1121529914053157077),(1239,136905439977673),(1240,436900846270414877),(1241,833236304170188832),(1242,132506990485680),(1243,74962366992199753001500882),(1244,508942495175147549),(1245,15033565217),(1246,4929066279031469165008113487020058),(1247,75264524655623515829674192),(1248,131951865233435),(1249,1094504467595583690),(1250,1085496717980573866),(1251,3468402267056396263453),(1252,4169432588351288246319),(1253,35737886392352),(1254,531485235478011963),(1255,932356186828841099),(1256,1080993118353596618),(1257,4722915985802033373213),(1258,1080943079768653856),(1259,113253993013263),(1260,8929251051358054056050),(1261,98967590600762),(1262,98967590600734),(1263,1103507267192979656),(1265,2434149150677748508063339809095720),(1266,1089992070801293514),(1267,98967590600768),(1268,4501298320399858393117),(1269,1058470172011749515),(1270,127008761258150),(1271,38689795628729638756933664),(1272,833236304170287136),(1273,73450951463264434129682638),(1274,38689205319407381053177873),(1275,1085492869623152852),(1276,1094503917571063974),(1277,16711999657),(1278,126449139376192),(1279,4464621031976145002543),(1280,1094503917638443174),(1281,121510666330258),(1282,549502932388159548),(1283,129758144053347),(1284,1080977166776803345),(1286,1058470171004977307),(1287,8892375604000980631728),(1288,1013429776415981724),(1289,9187568552323835527389),(1290,508967238012370992),(1291,1089984367642452046),(1292,1013429777154179228),(1293,75264672270106852683555023),(1294,121510666248348),(1295,32438948716573),(1296,1058466873409249419),(1297,119853277749278),(1298,4722875446807511826479),(1299,8265100726655300206736),(1300,101715094200350),(1301,932325396946477086),(1302,1013431425616011294),(1303,1094498969366208720),(1304,4501523517975896342554),(1305,1085466478122246174),(1306,134705611301043),(1307,1121528814205984944),(1308,111610900471954),(1309,61357486846451205206925359),(1311,6789217058629136621704),(1312,436884901942657053),(1313,1121528814205788361),(1314,4464630029828476837910),(1315,4722803382617142591520),(1316,4353895520541424107599),(1317,4464548966684519170080),(1318,1117026313418735794),(1319,10470252679),(1320,549502932388159517),(1321,8670996655768945770638),(1322,9150666051479267508390),(1323,129758144512172),(1324,121504155983932),(1325,1080993118353195178),(1326,9150675058121249792105),(1327,1116991675178483832),(1328,1058472370161959051),(1329,133049028091990),(1330,508965587939500061),(1331,698140965169389598),(1332,136903225057464),(1333,648580472037040158),(1335,576524530152595516),(1336,127001244287006),(1337,4501550552769545199676),(1338,1053941280395296874),(1339,8412526040113959207050),(1340,128658296397871),(1341,981870484633411611),(1342,4169446095851568455727),(1343,481918149437243418),(1344,35667112144807742734065689),(1345,15704481907),(1346,4501550554418611232862),(1347,1008905284121591904),(1348,10201022487),(1349,1008885483583037465),(1350,1035926881885814886),(1351,33249407908372845596762129),(1352,3947868970543292342289),(1353,1085495067438088337),(1354,4058639521273291726862),(1355,8892393620597305114769),(1356,13282196230454150496295),(1357,8265069139324829949967),(1358,355810761995763743),(1359,3800452665383265624078),(1360,596755108835258459931913404475),(1361,1056854),(1362,14942313113000029519938),(1363,15052993577442286829634),(1364,1040445877024596103),(1366,1058466873409659027),(1369,1058466322915647623),(1370,986402681496150155),(1371,97311141617696),(1372,8892389113150192607367),(1373,1121530463808970936),(1374,35738154893344),(1375,35738087784480),(1376,702608824829468699),(1377,1085497267669303441),(1378,8892344050208501055504),(1379,94018714427538),(1380,596756620472148324134830129211),(1381,15772246111),(1382,123708950970513),(1383,1026944420837302417),(1384,47283362340895),(1386,5050916749138774665040212115710156),(1387,1094498968896159890),(1388,75264598474125008059506897),(1389,1035951624051876045),(1390,1026944424326987921),(1391,508942495779258400),(1392,75264524628598618456662192),(1393,508942495980576800),(1394,101709188128800),(1395,1121497469802037334),(1396,1022376496222134319),(1397,5050636934790104525833926160539680),(1398,1067478470845169864),(1400,1085491220019675281),(1401,1085495068646301872),(1404,8854824500686626349088),(1405,581900735574761486513668972683),(1406,71032804635591001771688075),(1407,1058471271926030543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a60d2826301d1 0xfe41ea836d13ed 0x3ac07087390cca 0x24fc07480df0d0e) (w 0x21d43a186cb0e8a 0x98c2ce809f0e7e 0x1b343ef86ff0dce 0x79c562857c8fbf)) (q (w 0x2b8c3a2847103be 0x159404f87df14c6 0x1bfc37382630b3a 0x2be23efc6cd0e92) (w 0x250a43acadb1592 0x21d421d85e515f6 0x1cfc56587fb0fda 0x1b3404f86ff0dce))) (q (q (w 0xfd44c249278fbe 0x21dc3328625130b 0x1fb408880e10692 0x1bfc07486870ff6) (w 0x2be437381a5013e 0x1bfc37389270e86 0x22ea074c7df0d9a 0x1fec55081118692)) (q (w 0x27c3f688b71596 0x1bfc3738af90dce 0x1f7e07487df0d9a 0x191c43bc13f0859) (w 0x1d14312823d06b6 0x159453987bb04ee 0x1f7c3a182630b3a 0x1d2436680e90e8e)))) (q (q (q (w 0x3a637386ff013e 0x11ec323c9f10ab9 0xd6c1ed84268fbf 0x211c0fe8625137a) (w 0x3ac2ca82550f76 0x1364131859d0aca 0x22ec14848b78e82 0x13cc24284bb1177)) (q (w 0x79c312835b09ea 0x22dc39c873d03be 0x27c37f86e70e7e 0x1f7c34386cd01d2) (w 0x1bfc37382630b3a 0x1bfc3738af901d2 0x2bac238473d8d9a 0x1fec3f6887508a6))) (q (q (w 0x27c366873d1596 0x1bfc37382630b3a 0x1304356473d81d2 0x21b410c897d145e) (w 0x20743a2835b08a6 0x1eec0ef81e90c4a 0x1b9c04f873f08e2 0x1cfe39e80e90dfe)) (q (w 0x2b9c27984331161 0x1894119874506b6 0x1eec13b81df03d2 0x159404f874708e2) (w 0x1bfc37382630b3a 0x1cf43a184d501d2 0x247a04fc6cd0e7e 0x11540ed40e98406))))) (q (q (q (q (w 0x115609f84288867 0x1bfc04f8ad10d0d 0xfec438842c813f 0x1cf61218a3e8d9b) (w 0x19d215dc2bb01a9 0x21143bc473f8a3a 0x157c3aa47cd8f9a 0x14dc29d878a8fbf)) (q (w 0x107c1cb83c4903b 0x107c1df88f2872f 0x21160f387a0877f 0x1f7a436c3df14dd) (w 0x157c3c147df8ac6 0x72c51b48758ac2 0x132439941cb839e 0xcb431848b189a6))) (q (q (w 0x1cba45bca090c46 0x247e26d88f389b2 0x107c19d83ad0f11 0x16643af49278842) (w 0x165448e88f2930f 0x26560fa84f491e7 0x29da4dec34d090e 0x29e42ca49e18026)) (q (w 0x7cc0fa86ba9413 0x1036149840c9417 0xe5e2ca858b072d 0x23624ecc77313b1) (w 0x79c0fd48d983d2 0x136c267873283f7 0x28fe1ef8a46947b 0x19ca051c3930145)))) (q (q (q (w 0x38c3a94a4784d6 0x21942ae4a638ce6 0x29be13586a694db 0xe5e0758571072d) (w 0x163412b81d504f1 0x1a42550c0eb14ef 0x8241204aab94e2 0x16541318aa0955f)) (q (w 0x11142a54aa18ae2 0x11ec2ae4ab18892 0x94e0f98252958b 0x32403c817b0059) (w 0xeb4309402d8066 0x2b4610d86ba9593 0x2b4e005800d01ed 0x2b9e3cf843b1099))) (q (q (w 0x1bd2575c5650de9 0x2ec0824aef928a 0x2e40694af587ee 0x221e44387848173) (w 0x1cd257bc47f09e9 0x91c01b4af98a66 0x2a862ce8aa0806f 0x23a109c2130af9)) (q (w 0x169c3654afb80be 0x29de2c38a769603 0x1d22361c4d50d85 0x17aa0f7c81d03de) (w 0x15b43a94749818e 0x158c3a94b038f02 0x1d0429d877c960b 0x14d43484b07908e)))))) (q (q (q (q (q (w 0x2ec06b4b098d32 0xfbe1f786969617 0x1d42586c03915f5 0x14d41ff4b0f87be) (w 0x2c4e08d865e9623 0x2b1249cc1a51271 0x15ac3704b158496 0x2c660e189e0962f)) (q (w 0x15bc53a4b1b832e 0x5456b4a7593b6 0x15bc3984b1d8d76 0x6944804b1f8dca) (w 0x1be42b787849643 0x1a4c2b7867e9647 0x46c0928616964b 0x29ae5358694964f))) (q (q (w 0x1d5a35dc6bb15ad 0x1be43c2867710f2 0x2cae2b286f29653 0x2cb637a81a50f01) (w 0x1862430c43110c1 0x19fa096cb27025a 0x1a5a593c6e500ea 0x15943f84b2f8ad6)) (q (w 0x19fc2b886888fe3 0x2cce2b289da9663 0x2cd62b2855f0ded 0x1cda59bc1170cd1) (w 0x2b043734b398a6e 0x194409a870c9583 0x49c09086409677 0x49c09a8638967b)))) (q (q (q (w 0x19242b8863e967f 0x16541d783be9683 0x74c35d43bf8182 0x7244e146bb802a) (w 0xfb43314b438bca 0x27bc1f68672968b 0x1ab24f7c41f168a 0x4cc31c46ad8a6e)) (q (w 0x48430a4133824a 0x1c92099c1330c32 0x14f43a747259672 0xebc3274b398e72) (w 0x1d5c29b8738968f 0x19dc29b86648e73 0x1d1429b87889693 0x2cae2b08b2a9697))) (q (q (w 0x29825a6c2db1285 0xc8c5544b4f912a 0xf6428789d096a3 0x15bc3bc4b5387ae) (w 0x5cc2974b558de2 0x5ce0b985308a5f 0x14c637885350df1 0x1df629985350ef9)) (q (w 0x18d23c5c5390f15 0x287c33b4b578a66 0x23f43c34a1f8df2 0x108c1968b4496b3) (w 0x1e2c3bf4b45883e 0x2d643c4477d8efa 0x2d6629987888f17 0x1dea57ccaf90e6d))))) (q (q (q (q (w 0x3c2614b5b8a72 0x1df450440138026 0x2d7610d82048987 0x287a5afcb350b29) (w 0xac0be4b6183fa 0xa1425b846c96c7 0x148c11f85d10b76 0x252c4c785510a42)) (q (w 0x19fa11fc53508d6 0x65c231428587de 0x544256419782ee 0x11b629d868687df) (w 0x1d0a25bc5350ecd 0x1d12290c7790a7a 0x19ca291c651075e 0x1d122e8c6170676))) (q (q (w 0x19924a5c77b0a7a 0x1b9a5b2c66f0a7a 0x1bd25b3c63f075e 0x24fa5b4c61f101a) (w 0x104c54f493f8516 0xf8620283e08827 0x24ca147c28f0611 0x167c46543098812)) (q (w 0x167e2b2886e8813 0xc2a222c4451345 0x111c25c430b888e 0x21be09c8acc8973) (w 0x2b3a465c28915c1 0x136c46c49338272 0x268e26d81fa91b3 0x1e8a54fc1231321)))) (q (q (q (w 0x15b449c4ae18246 0x13060b384c08adb 0x2472436c59b10d9 0x101c4934417882e) (w 0x173e20285ce880f 0x22122a1c5850a85 0x1014246488589a2 0x12360538a66880b)) (q (w 0x1022184c5a10611 0x169c46c44098996 0x13060f984c091b3 0x221248ec56114e5) (w 0x166c20245678ace 0x104620886c2880b 0x2782361c289144d 0x14dc31a48858392))) (q (q (w 0x1ab452f46258c4a 0x249e258875c8d5b 0x24e637882970dc9 0x289e30f85710c4d) (w 0x19ca4a6c2651299 0x1bca52fc695022a 0xeb43754a678d3a 0x135c3994a738dce)) (q (w 0x1a623c9c7930ef6 0x23f452e4a1f943e 0x2cdc34545518aa2 0x1e2a096c12d0c52) (w 0x134437845518aa2 0x297c328478b8de6 0x1dec0f5862c94bb 0x2cde03a87d294bf))))))) (q (q (q (q (q (q (w 0x51a504ca090085 0x16dc2e585c50006 0x111c3fa40038296 0x82c0bf80030886) (w 0x15b453f81dd0372 0x3ac26a81a50fa6 0x5fe269872e8007 0x19fa0dcc7d70d25)) (q (w 0xf6c3dc41dd965e 0x1f5e2b586f48417 0x1e243a283ad0ebd 0x2dae2b586f8965f) (w 0x1d72539ca730df1 0xa5b6c6eb0ade 0x54452d4b6f80ea 0x18ec11e87c294b7))) (q (q (w 0x1a0231dc6a50be2 0x1c3a59fcb3d167e 0x2dc6384870d11da 0x194432788ed0ca5) (w 0x1e7c2a88b71047a 0x154620c83b90f96 0x18fa476c26310d9 0x18825b8c6e1026a)) (q (w 0x2da42388a4b0676 0x1c025b4c043041a 0x2dce30986e915c6 0x27bc19181950635) (w 0x2dcc07781431496 0x10c20c83b916d2 0x50e02b8049009e 0x23ca0cac79f15dd)))) (q (q (q (w 0x107c1ed83d705ba 0x23ce20c83b90f96 0x23cc59582e10b85 0xee4021819516e6) (w 0x6540a187cb0832 0xdcc28f41438f96 0x8c40b0817c8a3f 0x2d14297c52f02e6)) (q (w 0x86428f80a701da 0x80c1b985150a32 0x6545b981430c76 0x10641dc85510086) (w 0x1f3a0a1cb3f0f96 0x1bda28fc2db13a2 0x67c503455184c6 0x12c40eb84590e16))) (q (q (w 0x11040b781e5095e 0x1c2429a846b047e 0x75e37d87050d46 0x75c48388df0a61) (w 0xce41ca41e5819a 0x1e644c7840909d2 0x1f8411d846b0f2e 0x79409386910a6a)) (q (w 0x10c06681d703d2 0x10242ba891683cb 0x298211fc5650de2 0x7a411f433980ee) (w 0x79402180cd03ae 0x20d211fc1430f3e 0x75c0f2823f024e 0x50c066879f0086))))) (q (q (q (q (w 0x75e07784988287 0x50c3bd85350329 0x6561d6809e8287 0x1dc30441438286) (w 0x1a842b886ae83cb 0x2d409c80d2847f 0x1464454821881a7 0x1a021cac20306e6)) (q (w 0x7f412c44099626 0x11061b188f684b3 0x116637085710e01 0x15d609781270cad) (w 0x49c34244098812 0x49c34846098dfa 0x49c2f5463b8e12 0x49c22c46a38d4a))) (q (q (w 0x1c1644382568d5f 0x1b7c3888ae30df1 0x9da3cbc1430f12 0x7a436f42138426) (w 0x1f8616d85ac8dbf 0x1e5c479c1270d31 0x1c2a0a1c1430e22 0x15a23cbc70909a2)) (q (w 0x1344306405980b2 0x130c02145698bda 0x10c53c86c48987 0xf7c13185428d8b) (w 0x14c42a1c5350e12 0x14c41ff86f091ef 0x2a8434843ff8086 0x10c2ca84d90e12)))) (q (q (q (w 0xffe1ff854307fe 0x5540ae81531499 0x263e588874e8a87 0x152c2be81bd08dd) (w 0x147413184710d9e 0x108c20f82ed07d2 0x263c02143e98a6a 0xffe3f883ff08df)) (q (w 0x1cbc16d8b4f1285 0x10fc2ca84d909b6 0xffc3be84c30086 0x27be15b80d8931f) (w 0x17b2503c26104ad 0x165426c8a7905c2 0x27f437e4aef8086 0xdcc3e58aee9627))) (q (q (w 0xffc4c783d507ae 0x23d60ca88f4931f 0x170a0bfc17f0ef1 0x23d44c745c3875a) (w 0x263a577cb35131f 0x23d41ea498f9656 0x20bc18c48f587fe 0x24e62b28938968b)) (q (w 0x150c04f82e10b85 0x2bbc1ff88f506e6 0x21d426145c3931e 0x23d61f6865e8987) (w 0x174c2f6814507d1 0x51635085ef0d4a 0x11ba1f4c36712c9 0x24d60ca8b35126a)))))) (q (q (q (q (q (w 0x223a0a2cb350289 0x1b84387865f11ea 0x9ac164488f966a 0x198c105857e8593) (w 0x19bc32e84d704c6 0x24f439f420b8592 0x2d7c4478b350416 0x22440a280af01da)) (q (w 0x130c49a8195087e 0x1cc20a2c77d0b86 0x5fe0bf84d109ae 0x82e02b804f0b59) (w 0x2822164c9ef0549 0x1f2423788f70f92 0xd8c1ed83d088df 0x1106220839a8987))) (q (q (w 0x15bc350473f80ae 0xa5c39f488f8c1a 0x223c5aa820b163e 0x170c04f83ad0d8a) (w 0x1462237c7cb08de 0x11bc362c0ad015e 0x11be2e181450432 0x110239fc565164d)) (q (w 0xeb448f85951272 0x13c3e5809f14c2 0x170c021854300ae 0x11061ff814508de) (w 0xdfc1b582ed1145 0x107c21182af0502 0x24e4558854b0736 0xef4297891f0b2a)))) (q (q (q (w 0x1f2c04f851b0086 0x29c0578515032a 0x170c2208097015a 0xffc0a2846f09f2) (w 0x2c443578b30815f 0xd340f241458c76 0x10c0a280ae85db 0xd3416e8318828b)) (q (w 0xffe1498b1306ff 0x18ec26c88fd0e1d 0x1a12220c0af0086 0xdfe149829706fe) (w 0x14d422081270509 0x2bc021863b09b2 0xb8410c8842850b 0xffc1cd444187b2))) (q (q (w 0xdfc1cd43ff813e 0x27c1d683ff024e 0x17c57a844106c6 0x10644dd8b3f0226) (w 0xdfe31d85350812 0xdcc10180c70165 0x50c142837f0d46 0x2bc0a28409167e)) (q (w 0x3bc07686a28287 0x2bc0a284090286 0x1a3c0938706815f 0x5161a68ab48287) (w 0x27a142c2630809 0x44c238437f882a 0x266409e861903ce 0x20943fe85c107ea))))) (q (q (q (q (w 0x19a1ffc67f149e 0xdfc1ff406784de 0xdfe45285c084df 0x1d0a137c26f15a5) (w 0x19921ffc693082a 0x105456086e710be 0xf5c2128962880b 0x2b8c34a44418b82)) (q (w 0x1fec1bf811308df 0x2b5445345c39052 0x19fc2208acb0b86 0x1ff404f841506fe) (w 0x2094414826f15b6 0x23aa220c5c10ff6 0xffa2e1c2db1232 0x1a5433f85c3131a))) (q (q (w 0x120423d8431082a 0xa842328467013e 0x20a4137844102f6 0x9be3f687fb104a) (w 0x44c09d85890c71 0xa42220c4150b82 0x293a2c4c0f50af2 0x1106474837f0882)) (q (w 0x162422088411319 0x170410c8adb0d22 0xffc41f87fb1052 0x110620a869503d2) (w 0xa8423384311319 0x9bc34a844102f6 0x19fc41287fd0ff6 0x11061ff809f082a)))) (q (q (q (w 0xb0442d88bf1179 0x11044978349053a 0x20a42e0858f0b26 0xffc0d2826f0ff6) (w 0x27c20a867f104a 0x18640f381b884df 0x164c137806900f2 0x105441287fd0ff6)) (q (w 0x11a450a426f813e 0x10fc0bd82a108ca 0x3d40f487b906da 0x258c34a83230fee) (w 0x9bc16d8b4d125e 0x1ff404f8825082a 0x20a400585c10b26 0x47c322426f8ff6))) (q (q (w 0x9be13787ec853b 0x11062c78a510cb9 0x7a416e88d10b59 0x105433f86950bd6) (w 0xffc3fe809f104a 0x1fec10c80e904de 0x55424682ee8b13 0x9bc04f8b4d082a)) (q (w 0x1054238867e85df 0x27c10681130b27 0x20a4412837f0ffa 0x1f8417783390ccb) (w 0x2812177c58904de 0x1ec3ee86af84c6 0x146c475837f0ffa 0x14541ed87f71316)))))))) (q (q (q (q (q (q (q (w 0x80c1b987cf1046 0x163c5a6844b02aa 0xb6c13787e10b82 0x11d433f437f8b12) (w 0x83411884150466 0x57c0be87fd013e 0xf64254850f098e 0x2d3c19c8051104a)) (q (w 0x2b6c177837f0416 0x9bc2e087e105b6 0x1102177c7fb0b12 0x1b640a0437f8d5e) (w 0x11d610085168883 0x17aa177c2ef0fd9 0x1a4228bc7e7082a 0x1a522c4c741082a))) (q (q (w 0x2092357c745082a 0x105433f8841131a 0x1abc2c482ef013e 0xbbc21f818707fe) (w 0x250a0c3c7fb0fda 0x163c1bf42ef85a2 0x16261c780d486ff 0x77c3fe8593013d)) (q (w 0x1f941448a0f0226 0xb7446989251336 0x17041a4826f0a2e 0x145e41487ed030e) (w 0xf6c34b887306fd 0x14ba1bfc5c107ea 0xe5410c8515014e 0xdfc074820306e6)))) (q (q (q (w 0x10543fe851704de 0x61c2e088a7013e 0x28cc536426f8fda 0x232c4458485097a) (w 0x9bc52189af0a5a 0x20a445383f10522 0x1fb42e083491212 0x61e0c3809f082a)) (q (w 0x9be226844f09d9 0xf5a0c3c1870ff5 0x19fa1bfc2dd1166 0x1ff40f484050fa6) (w 0xffc03486af104a 0xa4414d88eb063e 0x12fc1f983f107ea 0x1fec41487ed0b82))) (q (q (w 0x2b2c4634395830e 0xfc4148893f0536 0x20a41ca84bf07e6 0x61c2e087fb0fda) (w 0xe560f484e4830f 0x61c2e083490ff5 0xfcc33287ec87e7 0x17040c387fb0696)) (q (w 0x85e2588216830f 0xfce146836d05c9 0xffe0aa815b14b5 0xc82202c26f1115) (w 0x22d41f9441585ce 0x145e131869c897f 0x224a2c7c95f0851 0x113c25245938542))))) (q (q (q (q (w 0x61c2ca45c18896 0x22c426687808b2b 0x48c08c86168ccb 0x1abe0c387ee8d3b) (w 0x4cc3258a8b0d15 0x182630487288267 0x1b9e3ae81270e15 0x188a3a0c1270e01)) (q (w 0x4de39486fd026e 0x1a22210c1870841 0x1b9c34947418e82 0x1a2408c86668dcf) (w 0x190408a86808e87 0x47c31b41158cbe 0x1f760c3899e8c6f 0x107a3f0c1871025))) (q (q (w 0x49c308441f830e 0x1fbe0c3892c8fdb 0x27d23fdc59d153d 0x14a449d47fd830e) (w 0x208e55b84f29027 0x209637e84d30e15 0x23723a0c7410e95 0xbf441548298466)) (q (w 0x1bf426b87089057 0xbdc3ff882a907f 0x210624389509057 0x210e38885350e11) (w 0x199645886650e61 0x11c2447c1130859 0x259c46648a39156 0x16642ce870c914b)))) (q (q (q (w 0x18de08c86369163 0x1d4a45fc9270ebd 0xf12466c727065a 0xd5c43b43c5830e) (w 0x1a14091862286af 0xbf427648778dfa 0x19a408c868a91a3 0x1d72204c4090e06)) (q (w 0x1eca46ec72909a6 0x12dc3bb47b3830e 0x1dde2b886ae896f 0x2cea3e2c7c50e19) (w 0x4a432b48f5865a 0x45608a86370c72 0x76231bca650d29 0x1c0247bc9a9041a))) (q (q (w 0x16642bd48fd8b3a 0x61c494457b8962 0x24a613789be924f 0x24b60f981f513b5) (w 0x1b8437581270cfd 0x257e3d18628926b 0x1f0a1e1c1870785 0x22dc21049658466)) (q (w 0x8cc091827a916f 0x261e2cd8986931f 0x1c2a4ccc3911149 0x2a12487c65f121e) (w 0x4ac30c499f830e 0x23cc3b149ef8cae 0x27d63e186f491e7 0xd6c34ec69d13dd)))))) (q (q (q (q (q (w 0x1cda4f7c113085a 0x134c3c24a05942e 0x61c1cd4a098e6e 0x108e0c384228737) (w 0x10721e3c187078d 0x61c1d0441d830e 0xe8e0c383a28743 0xf221cfc187073d)) (q (w 0x61c1ce43c9830e 0x168e0c385a2873b 0xc42187c187061d 0x61c1864311830e) (w 0xc4e0c38312861b 0x203248bc187122d 0x61c3e3480d830e 0x1ade0c386b68f8f))) (q (q (w 0x26c2440c1871101 0x61c02149b1830e 0x27360c389cc8087 0x292a4e3c187138d) (w 0x61c4a24a17830e 0x213e0c3884e928b 0x2a821cbc187072d 0x61c1df4a33830e)) (q (w 0x241e0c38906877f 0x2ba49ec1871279 0x61c1c340af830e 0xe1e2ce870e830f) (w 0x1c22525c59d0c81 0x16743834a5b8b3a 0x2a161b1839a94db 0xe7a3eec3e70fb9)))) (q (q (q (w 0x259c4fb4a8b86c6 0x14a40c986ba9543 0x12140e685550aba 0x2ac64b388cb0f5e) (w 0x13ca55ac59d0df9 0x1a02560c4bd0ffe 0x92c5254acb8b3a 0x641614ad58182)) (q (w 0xc341b483b30886 0x1e6422b845b0826 0x92c52583a30742 0x161c2c28acb15aa) (w 0x1554234855906f6 0x296c19182970a4e 0x109c5518ab5135a 0x661c38aa1114e))) (q (q (w 0x23f4161c36d0445 0x2a8429385590032 0x16744874019870e 0x243e47e8acb156a) (w 0x1554276852715d9 0x16144aa88e69497 0x14b40e949558b0e 0xbdc487882b094a)) (q (w 0xa5c4aa8291128e 0xff455183db156a 0x296c1c3801914da 0x8544cb8400921f) (w 0xff4487892505ee 0x292c23d848708d2 0x2ac41c3801914da 0x255452d490f870e))))) (q (q (q (q (w 0xa5c293855508d2 0x2ad44d68aa314b6 0xe1c487834910e2 0x279a487ca6d0032) (w 0x1ebc0c981cd0b3a 0x25561aa8a6d1196 0x265e012801b057d 0x15542ae852912a9)) (q (w 0x29b448788b5090a 0xc3a00cc019070e 0x109a1c3c3d10582 0x2404337490f916a) (w 0x1eb24aac6f10d22 0x95a1a7c34f09d6 0x6fc22244eb94f6 0x13a2525c4e909ce))) (q (q (w 0x274a550c5910b0a 0x10f24e9c58b0b0a 0x10f649d8ac5043e 0x412558c3db0841) (w 0x24cc33a4ad580be 0x15742348aa095db 0x7cc33d86329543 0x10dc25e8a3703be)) (q (w 0x276445386531306 0x1c3c119821f0496 0x24ec42089af1426 0x11ec2c287730aba) (w 0x8cc3d4467b960e 0x19d42ac81170e1e 0x10a431983fb0722 0x16143b9834b01ea)))) (q (q (q (w 0x10a4ecc67b0f0e 0x27642164aef8d96 0x1c3c41c8aee93b3 0x44c33d87870b0a) (w 0x17241cc69713b2 0xbc0418081066e 0x16fc2da81470002 0x7640da85af02ae)) (q (w 0x2b840ed820f0472 0x7c413c86dd00d6 0x4f438786530c66 0x44c41c80f90276) (w 0x1af43b8884713b2 0x19ec3c385910b0a 0xaac188402f8d2e 0x83c11c8a4b0106))) (q (q (w 0x16442c287a9153e 0x23e202ec1e900ea 0x194c125855d08d2 0x1af4319852b00ba) (w 0x1cd433d87870a82 0xb3202ec697005e 0xea424b839d06ca 0xc9c23c85df09ca)) (q (w 0xa6418883130656 0x17f42df81470002 0x6d42d885af0bce 0x9ec0c0820f03b2) (w 0x1d40608a9d04f2 0x83c120408183d2 0x9e413d81bf0302 0x3e60f484e503b6))))))) (q (q (q (q (q (q (w 0x194c125855d08d2 0x1af439087710102 0x1e1c2a085910b0a 0xbc39a80750cf6) (w 0xbe22987470d2e 0x47c08c8aed0ca5 0xbe34b8773005e 0xbc319812300b9)) (q (w 0x1c3c02184530d2e 0x4c43d1402f960e 0x90603b831e80bb 0x1c3a017c02f03dd) (w 0xb742f742ab83d2 0x278a193c31d10b6 0x20c21082f10316 0xcec09284e709d2))) (q (q (w 0x20c03580428107 0x1c843b886330f1a 0xbc3b085910b0a 0x2c1c1258ac50f0e) (w 0x1cd403a80428107 0x227c1c88830824b 0xd041a382910ab2 0x62e5838773064e)) (q (w 0xe5c155841b1541 0x1c3c37b86dd024e 0x1e1c3b085910b0a 0xbc3e0824b158a) (w 0x62c3aa881d160e 0x2c1c125802d0bde 0x20743e083a50106 0x14dc01787610756)))) (q (q (q (w 0x1c3a041c6970a7a 0x62e0178761024e 0x1410783331495 0x76c07c87c30306) (w 0x1dc457786dd0556 0x2b143c385910d7a 0x1d84387818b0496 0x492002c585005e)) (q (w 0x1a5c00280690106 0xebc1d585370a7a 0x1f045838761074a 0x139a041c81d005e) (w 0x2014199842105e2 0x1403980710b56 0x164435e87210ee2 0x2b143c382ab012e))) (q (q (w 0x92c36e870f024e 0x20c01787610b0a 0x1f041d783a5160e 0x14f429b83ab103a) (w 0x1634b802f0ec2 0x15742ac848513bd 0x1564058823080e3 0x16002874680e7)) (q (w 0x20e00580110195 0x2b1207cc1270d2d 0x16142114125848a 0x7bc23d8a928307) (w 0x79c31981df160e 0x1d820c5c70f0dba 0x84a0c1c02f0306 0x12bc55385b104d2))))) (q (q (q (q (w 0x161435e87210ee2 0x1c3c01787610b16 0x1b740f081e309e6 0x1d842c2841f0e1e) (w 0xca419181df005e 0xbc3b081830e6a 0x1c3c23886f68307 0x84a0c1c1830427)) (q (w 0x1600281830316 0x6720c1c48509e9 0x62e0bb847f048e 0x67649581cd007d) (w 0x1112109c4bd146d 0x154438741898312 0x1e1c38785850d96 0x1c3c07c86dd000a))) (q (q (w 0x1652002c02f0ec2 0x3e4387402f899e 0x226044810c81f3 0x1652122c4db0b29) (w 0x48c34b4247899a 0x2bea155c6330e1e 0x46434b432780ee 0x1d843b989330cea)) (q (w 0x3e6155870f01f2 0x3e4329811f0d2d 0x1d454a40f98e1e 0xcce09f842e8557) (w 0x226a19bc4cf120d 0xc8c1864365899e 0x111608e86408753 0x1c4223cc3310621)))) (q (q (q (w 0xd9c1e1447f815e 0x14ae1a4819c8787 0x25822d5c323142d 0x230c45345af8526) (w 0x206400c84f914da 0xf0a2dac2711162 0x22d449288fd0582 0xf6c50985b5090a)) (q (w 0x29b42c18349114e 0x2064458801909f2 0x1b821e1caa304e2 0x271c32f45b58b3a) (w 0x2064458801906ce 0x16d447e859d04e2 0x9c4551842707b6 0x16d44d788b48b6b))) (q (q (w 0x6427c8a6d084e 0x16d640c88b104e2 0x109c2da89af07f9 0x9c400c84f914da) (w 0x18822dac8191162 0x161c18845bf8b3a 0x16d419183c3156a 0x11ec30d8ac48b0f)) (q (w 0x1b42c382931032 0x22c42da835b0b7e 0x296c1e18ab504e2 0x2a8c0368587052e) (w 0xd6c2df83c3156a 0x2b2c13888b10b6a 0x1574243804480db 0x6fc0db8256808b)))))) (q (q (q (q (q (w 0x9c6060839e837f 0xf221e1c47b1305 0x1b42ca458781d6 0x16fe3d987008b6b) (w 0x1eb22f7c53d0b29 0x11822fec4a505ea 0x9ea30dc9830566 0x46433145498a92)) (q (w 0x1fa41fe84288ca7 0xb1426989268ceb 0x87610e822089a7 0x1f82110c33b0841) (w 0x133c46d467b8ac2 0xc7c167887a8d7b 0x1652390c7bd063a 0x132433d44cb8996))) (q (q (w 0x19d609d86748cf7 0xf1a3a3c4d50b29 0x1652249c5810926 0x165c34c476189b2) (w 0x1dc645a84288b2f 0x1f623b9c2f70631 0x9942cf8257095e 0xe941d585de8f1b)) (q (w 0x166e2cd893c8f83 0x16523ecc06d0845 0x15942c044d789ae 0xd5445a47e184c6) (w 0x20663e9878086ab 0x20761e88a3907a9 0x21400d80d10075 0xafc232831f031e)))) (q (q (q (w 0x120414d842d0aba 0xee3a187008037 0x21638881190ced 0x1c0a068c5370b69) (w 0xbc425c418f967a 0x132e2cc84ca857f 0xe841d1837d06d5 0x916122804286d7)) (q (w 0x9e22ccc3ad083d 0x154603680f90aa2 0x1b72017c06d005d 0x1d1a2a8c55103d2) (w 0x1451946dd80da 0x10c37b869701f2 0x117455b8a928e87 0x3e45a688eb087e))) (q (q (w 0x20c60a2834d0dee 0x1d5441886dd0f05 0x1e1c00280430e86 0x1b7402145518aa2) (w 0x3e43dd80428e87 0x3e637b85510c66 0x1cd403680050489 0xa6c46340f981f2)) (q (w 0x3e607c870e848b 0x9e22a8c58d03b1 0x160c03a855104a2 0x3e42b286f68c67) (w 0x1bde44c84a481f3 0x2bf2319c1e90c65 0xd406c473585b6 0x1e0e0f48a248eab))))) (q (q (q (q (w 0x7fa1e0c3c1061d 0x160c21041ff8192 0x20e644b831c9063 0x22243dc32310b5) (w 0x83c28140898116 0x9e413d8181036a 0x16342c181d903b6 0xf5c43f83d88117)) (q (w 0x169c091865a836b 0x1a2c08f818e84f7 0x18f20c7cb3f0c96 0x14ec002450383d2) (w 0xff409e8428800b 0x196e00285948c97 0x1c0c3af88bf0729 0x219c20d839580da))) (q (q (w 0x1d7a433c06d119e 0x291c13c45238a46 0x288c345487f8e1a 0x50e0a18758912f) (w 0x236089808d1375 0x1c243488a9f0c59 0xe64188475980da 0xe662b286f08623)) (q (w 0x1c2a44cc96715b9 0x289427181e90962 0x2b1434a44e380da 0x2bbc35c489b95de) (w 0x149455d86070b76 0x7041c484490a36 0x3ec4e986d50b02 0x162c44d80e301fa)))) (q (q (q (w 0x8cc1f385370a76 0x21741358279030a 0x5e61c481788893 0x3ec4e986d503c2) (w 0x1dd436080e30086 0x14ec2c584490d32 0x9e40c283e70a6e 0x5e21c4c85d04d6)) (q (w 0x274c36a85810382 0x1d9407180fd01f6 0x6141c486b30d22 0x162c135885d04f2) (w 0xf9c29b853d0a76 0xb043ee86e082f3 0x24ec38641c19386 0x146c0e0870b0962))) (q (q (w 0x1b42c0857f095e 0x1b820e0c71107ce 0x5e438481c104ca 0x14f4002858b00da) (w 0x134c38141798a6e 0x20bc43886210dfa 0x24ac4d6870706a6 0x70625784b10e1a)) (q (w 0xdc41c5816d0215 0x10ec2ea88ff071e 0x1a041b1858682db 0x96428c43898582) (w 0x67c37080eb0712 0x20544e1843b04b3 0x162c25781c10e16 0x1a0429b8711000a))))))))) (q (q (q (q (q (q (q (q (w 0x9620e0c53d0e12 0x2c745a186810b16 0x10ec4be896b0e0e 0x1c241de85370e22) (w 0x10a12cc0050a7a 0x1eac37e82930556 0x149c1488481079e 0x26840e881cf02da)) (q (w 0x2d0c1608259094e 0x10ec4b5897d163a 0x1c441de80050b22 0x1c2434087070a6e) (w 0x164424e41cf8a7a 0xf7c1cb41d18b16 0x1e6c325862084b3 0xb04001806900d6))) (q (q (w 0x2dbc0d286fd03a2 0x1b1c29d853d0e0e 0x164403682590e06 0x7040e786e10e16) (w 0x7060bc865f0d02 0x73e0b38ad90339 0x140c27282af0311 0x51c00081a70962)) (q (w 0x16dc2dc85c50b92 0x7640ed82670302 0x60f487c30d96 0x1bbc29689fb0d75) (w 0xc7c3de861e828f 0x40348b2700d6 0x2b1422e85270dea 0x1644021855d0ab2)))) (q (q (q (w 0x19fc29e86f1000a 0x1bb429b86f90d3e 0x107a0c0c1b10dde 0x187a0d3c3df16ce) (w 0x1bac0e8c64b0f52 0x120423d86f5034e 0x205a133c2330dde 0x73c19186eb07be)) (q (w 0xa6c0e84389833a 0x1bac49186e508ca 0x99c1c486f5034e 0x1b40c082330496) (w 0x1bcc21886ef0382 0x14dc37c81470876 0x14f437881790cba 0x27d20c0c005077a))) (q (q (w 0x70403682330712 0xef429b86f9028e 0x14f43788043000a 0x74609e8acc834f) (w 0x1a418f83230a05 0x1a7c29e85910002 0x99e02186ed0a6e 0x10c413389230dc9)) (q (w 0x1bc4002843b0de6 0x2b1437a42678a7a 0x60422f81a704ce 0x1403681470362) (w 0x14f437881c1077a 0x276a0a3c5370df2 0x11ec30d852d033a 0x26b441741819262))))) (q (q (q (q (w 0x60440989db033a 0x1b620c0c6ef1262 0x2d9a0d3c5551436 0x69c375895d09ba) (w 0x1be41e780050dde 0x69e29e86f10a6e 0x1b9404084dd0c7d 0x1b8c37c869f0cfe)) (q (w 0x164402181a70dda 0x14f437881810dea 0x20600285370df2 0x1bd40f4859109c9) (w 0xa44293816c834f 0x129c16881c7038a 0x12bc25886f31686 0x69c021416d8dde))) (q (q (w 0x11a40c086f502da 0x20424189db0902 0x1be44be853d0de2 0x5b600283bd0a6e) (w 0x5b40218b270001 0x20424189db0362 0x51c0c086f512fa 0x197434f86f90dda)) (q (w 0x142c8806d0de2 0x7040bc85370a7a 0xe7414a82ca8003 0x177c2be83b3092e) (w 0xf241f183e50a4a 0x182c00383690d5e 0x6cc2d885cb0bce 0x1f8c23886db030a)))) (q (q (q (w 0x14ec2c585850182 0x20613180eb0a6e 0x11c40df8185155d 0x162c2c2857d0fc6) (w 0x14f43b286b30a6e 0x92c2ac851b04c6 0x162c12b80810c9e 0x1d9438d86b30f96)) (q (w 0x14f4384826301d6 0x98c075858b04aa 0x14f4348853d0e12 0x3d42bc898a8103) (w 0x5b6005820a828f 0xc7a040c0811671 0x25c20c0c32105ea 0x21b20d3c17d16c6))) (q (q (w 0x3ac12a86af09fe 0xeb421141b387be 0x70614e8684837f 0x22120e3c24b0ea9) (w 0x15bc385420b889e 0x90441342678dc2 0x1a0408b86208483 0xa3a14ac69d0cbe)) (q (w 0x3243a4428f851a 0x6e1a1801a853b 0x62a165c28b1195 0x1694110418b83ea) (w 0xaae26d82aa8443 0x2ba1b4c4cd08f1 0x15c42c340af8b42 0xece09f8acc8713)))))) (q (q (q (q (q (w 0x22f21f1c26f0989 0x1b423f426f84de 0x112629b899e87cb 0x90223cc53d09ad) (w 0x4841df42418016 0xefe2d38aee8243 0x6ca23fc06d10fd 0x1b413c41b38ad6)) (q (w 0x2be2a080ae893b 0xd3a253c59d0fc1 0x3240e3434f8692 0x10460368410838f) (w 0x1272262c5a510d1 0x15bc37144d383be 0x3fc05e44d78e3a 0x1e6c2a7831c81ff))) (q (q (w 0x69412d8a7e89ff 0x140628087768a4b 0x19722a7c5650dd5 0xf6c1f683d70fe6) (w 0x14f4343459d877a 0x20437845a18d22 0x14c48c45a58a7a 0x2dc437545a7809e)) (q (w 0x16e629389128b6f 0x17f42798b1b09d9 0x43225dc9a10976 0x12607b80f30092) (w 0x43631f823d0df1 0x3da2ddc89101ed 0x26ec45b45c5809e 0x43e087830e8b93)))) (q (q (q (w 0x177e08981090811 0x1c422a4c1f10a91 0x11642ca45e791e6 0x182e3d986e08c0f) (w 0x181e421806d0c0d 0x1562325ca9b0d15 0x9ac32e469f93e2 0x171408546af84c6)) (q (w 0x1240834047808e 0xf5c4bb83d88093 0x3d43fb889c820f 0x12b22e2c8eb05b6) (w 0x75a365c4a50416 0x4e400f41d785ba 0x109a00fc0930122 0xa3c49d801b0186))) (q (q (w 0x1c3a049c47b0692 0x2cca061c6e10ad6 0x1ebc0c9828f897a 0xa2c1aa82cb0aba) (w 0xd5659587f1090a 0x153c418830d026d 0xb04191809f1272 0x1ffc40a8a4309da)) (q (w 0x2ccc58c81f3039a 0xa2c59a858d0326 0x16da09bcb2b090a 0x1bc02141938aca) (w 0x13d409b855c8b6f 0x12141458289105e 0xd644ca8b328e93 0xd6624282890982))))) (q (q (q (q (w 0x159430f87fd0dc9 0xa3c4da47558b06 0x64c2ae8137049a 0x2cac24287490eaa) (w 0xf6c1aa83590a9e 0x64e2948554826f 0x4de59a8485026e 0x149c201830111a1)) (q (w 0x259c2aa88b507f2 0x2cca126c7f1166a 0x149c29482911056 0x121c2268b2b166a) (w 0x9244ac428f849a 0x9263f88b2b1056 0x156412482c30521 0xa3c3f8824d089a))) (q (q (w 0x1bba09bc137166a 0x1072124c74d0ae2 0x18fa126c41f11ea 0x93437e428f8aca) (w 0xebc2c188ef026a 0xae4475813707b6 0x1fc404f82b51656 0x3ec32f4135851e)) (q (w 0xc40678235041e 0x27404c814100fe 0x16c42d985db06d6 0x5bc0b885f30bea) (w 0x115c22d8443086a 0x2cd427c858d0f32 0xa9c3f883bd0ac2 0x162c1d18113051e)))) (q (q (q (w 0x23ac49c839908d2 0x12043f8809f056a 0x12242948b330362 0x2cac02182b9085a) (w 0x30441a4031966a 0x4d42a783f50062 0x1fc404f83db051e 0xdf41dd40318ab2)) (q (w 0x36405f83a30742 0x3a42f980bd0bc6 0xfd422b8431086a 0x15042c5858d0832) (w 0xa9c144856109f2 0x24e41cc82bd08d2 0x27c15a82b911d6 0x33429484810fe2))) (q (q (w 0x2cd459585590062 0x2762c185c88133 0x2c640ad82e10955 0x36c04a80c9039a) (w 0x3a404e813900c6 0x162c2c684570862 0x2ccc59587f10516 0xf6c04c84030a9e)) (q (w 0x11a41448287026e 0x24e41cc8489057a 0xad459582b911d6 0x14a424087f1013e) (w 0xc60188559166a 0xe6204cc5650dd9 0x1634218843b08ae 0x1bf204ecb2b0b16))))))) (q (q (q (q (q (q (w 0x27a05ec70d065a 0xa4c3d580c19272 0x1b92066cb2b166a 0xc42ae40cf8aca) (w 0x131c56384a88063 0x145424580ad02be 0x6d41b683910ab6 0x112c1fc843b0522)) (q (w 0x24da056c2db13a2 0x274421d80ad05fa 0x1fc409b8b3505b6 0x2baa056c0311656) (w 0x3ee067854f0c22 0x197407d812f0dc1 0x2b42b286ef07f2 0x1fc409b83db0a9e))) (q (q (w 0x1f0c02140ad8062 0x4be09386e081f7 0x4dc57580fb0dc1 0x2b441a812f0466) (w 0x1b82056c5650a9e 0x8cc1fa865d10ba 0x1fc405688b50062 0x1b82018c5650dde)) (q (w 0x44c44c861f0256 0xfd41f8865d0062 0xc63f88565015a 0x2cd4242819306b1) (w 0x3ee19686f4815b 0x4be21d896b0d95 0x5a40b181671665 0x4de2b286e0826b)))) (q (q (q (w 0x25f204ec4690139 0x8242d8416f8876 0x64e1968aea82e3 0x153a0d8c5650c3d) (w 0xb0404f8427133a 0xb6c1cc8031019e 0x16341d487f11656 0xb6c06080cf0582)) (q (w 0x36a0e6c7f11656 0x73201ac03501fe 0x3fe5958b350876 0x3fc57583a90f5d) (w 0x163428a85270522 0x33c16a82c1026a 0xb6c21d80c10942 0x3fe59a87f11656))) (q (q (w 0x3fc285809d0aa9 0xb6c59a843b0182 0x64a07fc7f11656 0x109c0d8854f015a) (w 0xc3418983230b6e 0x33c16080310b1a 0x2b63f88b2b05b6 0x71c064824b0069)) (q (w 0x24e424080cc806b 0x2b614880ad013e 0x2cd409a80ff111a 0x1fc459582db05aa) (w 0x3341b680ac819b 0xb6c16a8b35026a 0xf42056c7f11656 0xebc056858b150a))))) (q (q (q (q (w 0xc43f8809f0a9e 0x16dc1b440cd851e 0x3d457581b1019e 0xf441b689f706a2) (w 0x1fc409a80cd084e 0x3360568b350062 0x24e421d897d025d 0x2cac04f81350b8a)) (q (w 0xa4c0568b350fe2 0x11ec506882081ff 0x108a097c43b0f56 0x23ac19187bd0266) (w 0xf441b6812f0182 0x2b409a858307ae 0x3fc2a783af0526 0x1fc4595809f019a))) (q (q (w 0x3361478b350062 0x13140f584af0421 0x64e57581b10086 0xc8441787bd00d2) (w 0xdb409780c111d6 0x3fc2a783d707a2 0x2cac09a858d0526 0x2b459a80310fe2)) (q (w 0x1a40c9854e8183 0xc842e28b450f7a 0x4d43f8858d11d6 0x250c59540ff9656) (w 0x2742ad412f815a 0x2b41e885090182 0x92c59a87f10062 0x306066812f013b)))) (q (q (q (w 0x30402a84ad1655 0x1fc4056803107ae 0x1b2a018c0cd013a 0xca4553409d92fa) (w 0x6ea056c41f0846 0x299432b40c1855a 0xd5c45a842a819b 0x64e1ed8454825f)) (q (w 0x6ee43a85330b29 0x26420e6c4d90b69 0x936021820980da 0x1a0200cc0190b2d) (w 0xa9e28d828b94a2 0xf6c24082170aa9 0x85e025858b0b0a 0xf6c34783fd0199))) (q (q (w 0x202402582170d02 0x18da066c6950b42 0x1a3c1fe865707b6 0x25444ee42178d02) (w 0x85c409847b039e 0x25a408a41cf8096 0x1b42bf83bf0a36 0x1a5432b868104d6)) (q (w 0x28b41ed81cf1426 0x1a020e7c68f07fa 0x85e34c865714de 0x1a2402188790cfd) (w 0x85c34b804b0cae 0x1a3c45a83fd039e 0x2b0c34e41cf87b6 0x9d413b84af03be)))))) (q (q (q (q (q (w 0x1a04135806d0b02 0x44c566869c842f 0xc0619b80428587 0xff41ed828b0cad) (w 0x1a5c3478873145a 0x1a5c1ed89a48517 0x195c340826b00da 0x1a7a1aac68f07fa)) (q (w 0xa2c1aa8969022a 0x195c340826b00da 0x85a145c68f07fa 0x195c51683db0466) (w 0x277210bc68f07fa 0x14a424382911056 0x85c2ac855d0a4e 0x23fa10bc28b0d1e))) (q (q (w 0x85c10c88e7054e 0x195c51688b507b6 0xa2c0e7868f07fa 0x28b44198594842f) (w 0x2c2414584f90032 0xa9e3f281cf042e 0x195c1ed859f0cfd 0xa2c27c801907fa)) (q (w 0x73c10b826f095e 0x6615384250d1e 0x28b40e784cb0d21 0xa2c00c80cd0d2a) (w 0xb0421889d08033 0x1bca0e7c30d08ae 0x197210bc6f50992 0x29ec37480e301ca)))) (q (q (q (w 0x3960d2873081c7 0xefa137c3510665 0xc42ca428b84c2 0x1c040918626854f) (w 0xd5649887ca861b 0xd6634a81190ce5 0x18e21b4c3311235 0x1bf21bec699076a)) (q (w 0x30420f41c18382 0x98413c82770842 0x9de27c89ae8183 0xe6630f82630c41) (w 0xbfe51b82ff007d 0x60e148882f0305 0x1c0a1c0c381105d 0x1d7c33481eb0f4a))) (q (q (w 0x203433943a9930e 0x1fc09683a90b36 0xeee4c38944876b 0xe1419a82ad0615) (w 0x15fc21081a10e3e 0x217c12b82210b3e 0x996070826507da 0x9945358a410d01)) (q (w 0x1af2132c58b00fe 0xac455285fb1532 0x1ac11084e90a8a 0x195c330866b03d6) (w 0xed413286730ba2 0x1fc09683bb0752 0x151454c407f930e 0x88615884e8825b))))) (q (q (q (q (w 0x2802132c6df0e21 0x67c443881512a6 0x1614021807503b2 0x14dc0f787cb0b22) (w 0x10ec36242ad813e 0x1e2413282ac8617 0x119c40482a10e4a 0x10ec448860502f6)) (q (w 0x9963e581ef0616 0x1b2c16082ab0085 0x2564148836d08ea 0x20242dd826506aa) (w 0x119c14982a10e4a 0xc2c302817b13da 0x7bc3e5843b1122 0x161454f4265905a))) (q (q (w 0xcd64ac84ba855b 0xe7a1aac59f0dc1 0x27f41894385875a 0xed6036860a8753) (w 0x1c241ddc4d90085 0x107e16083a8883b 0x2512212c53d1491 0x1b8429e843580da)) (q (w 0x27e420e86ff0e12 0x1a9220ec023004a 0xea2221c04f01da 0x22a437e883f00d2) (w 0x107422183d90582 0x136415383e48753 0x28841fa87030086 0x1b41d483730d4a)))) (q (q (q (w 0xea629e8453083a 0x1b425484af06a9 0xf6c02883a90cbe 0x22d21aac05307ae) (w 0x20fc20f43e586ae 0xdcc45483d90dfa 0x107403483550d4a 0x10d4370435588a6)) (q (w 0x107e29e8453107e 0xf6c09b806d0f19 0x1b8420f82db0f72 0x37c02786a506e6) (w 0x10741d4865f06aa 0x225407486a4826f 0x107409b87090876 0xd2410641378dfe))) (q (q (w 0x1d8438443558696 0x1b406185948753 0xd5c4cc8350883f 0x4a4095864f0c5a) (w 0x19ba094c4df0ece 0x4ae21681131372 0x19bc09581291371 0x44c323412987ea)) (q (w 0x4a43bd87e9090a 0xfd445a866f04d6 0x1a52094c06d0ece 0x4ae38686310246) (w 0x1c1c31086750889 0x185431586748887 0x110e221811f0246 0x6fe03681bf0e21)))))))) (q (q (q (q (q (q (q (w 0x2a42222c3ad0b55 0x188437080430f1e 0xa840bd89f90e16 0x1c24481847b0e1a) (w 0x115e29b87110a7a 0xc843708a3b0085 0xa840bd84670862 0x1a0422b845b80f2)) (q (w 0x5ec15089f90e16 0x162c408853d0e12 0x115e35286ff0b22 0x1d1a23ac2670b29) (w 0x1ee2244c70b04ce 0x104438044ab87f2 0xa4416882cf0e16 0x1c1c3de857912c6))) (q (q (w 0x1046021868100f2 0x12b6021806d0911 0x294c1b684ab149d 0x21ac3d844ab8512) (w 0x190459f83af1222 0x35225dc68100da 0xcc09c80bb8176 0x74438184bb0192)) (q (w 0xb41d440d580f2 0x216c38443a980da 0x1c0c3d9834b09b2 0x11641d484bb8976) (w 0x104425684ab0e02 0x1e437f870700da 0x12ea208c0430dc2 0x1c041d4807900da)))) (q (q (q (w 0x6942b387088753 0x1c2c16084d508b6 0x293c1d48a53020e 0x1b8403c86ff0e0e) (w 0x1044061870f0086 0xea406a86fe8753 0x1c2c0d2856681ab 0xa4438482c105a2)) (q (w 0x1ef42bc885b12c6 0x10c208870f01aa 0x1a9438380790dc2 0x136420f40d588ae) (w 0x1b423a43a98086 0x1b416d85be8823 0x10c26c84110dc2 0x13fc1068210883f))) (q (q (w 0x1ecc38084ab105e 0x104420e841f12c6 0x1c1c03684d90752 0x1884021806b0dc2) (w 0xeb450b42118d02 0x1c0c4dd81be8753 0x133c386834908f6 0x1bfc4b183230b6a)) (q (w 0x10ec06189030086 0x1c24150817b08ce 0x1a9422b80d50422 0x1c041b383888187) (w 0x1c3c06182c105b6 0x1a0437086ff0876 0x1c24150817b08ce 0x1a9422b80d50422))))) (q (q (q (q (w 0x115c03680430912 0x3561d6839a8187 0x1a520dfc30d0d11 0x1a62108c63100d6) (w 0x16d2186c655023e 0xbdc4b1441d8f3e 0x115e23886ea883f 0x29e404f80810b29)) (q (w 0x116430986e888b3 0x4e4455845b88ae 0x36406d85df0146 0x122c0af819b04da) (w 0x116a051c04300da 0x13cc0ef8a0b1376 0x28e021806d0146 0x11640cdc5ef0de1))) (q (q (w 0x1b42798a0b1376 0x1bca22dca79013e 0x177c22c86f510ce 0x116c245815f04da) (w 0xbd417d8ad30146 0xa1c03682cf05f2 0x10c53c851b08d2 0x116451286f48147)) (q (w 0xd0441789bb1156 0x28c4b183d10646 0x11a4285865905de 0x8042ae855900e6) (w 0xc400680c300da 0x8c4425800b0086 0x28e146824b0192 0x28c102821b0ab1)))) (q (q (q (w 0x92c0648231001a 0xbd62d285b48147 0x36c3cf83d50226 0xa4415e8485006a) (w 0x81428585270cb2 0x15742ac80730436 0xc404f800d0146 0x92c06482311096)) (q (w 0x1ce17e841e806b 0xaf40e3810101b5 0x92c06482910806 0x1cc2ae85590722) (w 0xd6125884b006a 0x29a42ac83930521 0x6044b380a381b2 0x8c12580c9034e))) (q (q (w 0x74015817502f6 0x66c04f4035806a 0x2b8c37840d984c6 0x36e04f894b0a7a) (w 0x240a080c0310b69 0x1bd4378819b88f6 0x27220e3c4cf09b2 0x7a4481846910f6)) (q (w 0x10c005800d0186 0x3406184df01b6 0x10a10dc0430016 0x2aa403488ab0fa6) (w 0xaf6150833d0302 0xd2c2ac812b15c9 0xaf414889a70a4e 0x96215ec7810542)))))) (q (q (q (q (q (w 0xaf401a875f031e 0x2c00680c300da 0xa844fc84810b22 0x113404f800502f6) (w 0x66c3a986f51206 0x145215ec19b0d2a 0x604148836d0a4e 0x12041508021045a)) (q (w 0x1d7a116c903089a 0x255a17cc6950f62 0x240c22684810302 0x148c17c42fb8542) (w 0x8c41198adf05f3 0xcf42878035031e 0xb3c4b183d10646 0x834061895700e6))) (q (q (w 0x10c11682fb00f2 0x1964036800d0016 0x5ec226819b0902 0x4ac4d9422d9206) (w 0x30c44f8a250ab2 0x11a4036800d0016 0x10c10688eb0646 0xfe43dc80790336)) (q (w 0xa8444985c3149e 0x10dc481844d0902 0x1e0a116c659045a 0x30c481846900da) (w 0xb3e021800b001a 0x1564010850b0461 0x259432c817b10b6 0x3406182cf0646)))) (q (q (q (w 0xd40c780430016 0xaf40908694859f 0xb3c3af86510ea6 0x1964036803515ce) (w 0xaf60cd822d013e 0x1ce2138073134d 0x22ac03383fb0b1d 0xc8411981af03f2)) (q (w 0xcf429382e70ab2 0x3c039834b01ea 0x1b44fc82bd0a5a 0x113424182a102f6) (w 0x2c00680c31206 0x1a52033c19b045a 0x289437a87531466 0x1ce23480431156))) (q (q (w 0x22ac0398a250255 0x11a4036834b0086 0x2c00680c31206 0x8b404f8067000a) (w 0xbe2039c3230336 0xd40c780430f06 0x11a4036832300e6 0x2c00680c31206)) (q (w 0x1418040738336 0x30c0188067013e 0x9c20d7c00b001a 0x1d4c34a865106ce) (w 0xd40d785230f0e 0x8b404f8067000a 0x25a40a0419b8336 0x10b421386d90722))))) (q (q (q (q (w 0x66c2ff8aa90522 0x1134033843700e6 0xa8448186590902 0x69c0c080a280cf) (w 0x8c0ba802b003a 0x212c06480670462 0xbdc200401d8496 0x258c21684270276)) (q (w 0x2c45ae888d01ea 0x1564425801d146a 0x76033800d0496 0x8e24285a50839) (w 0x109c08982f70522 0x27c018855d085a 0x3d44b1806701ea 0x1102039c52708a2))) (q (q (w 0x28e2168079132e 0x51c0218a7905e9 0x154c21681130146 0x114429380f500e6) (w 0x27c00e803100ce 0x19c0a386b480e7 0x28e006837500e6 0x44c0a0802307f9)) (q (w 0x1e42aa842d084e 0xc403380f50146 0x8e039809f003a 0x24bc45382150445) (w 0x8c14488a50ab2 0x2b92011c07300ce 0x1934425868f023e 0x30c00e80230dde)))) (q (q (q (w 0x1e7a00ec00b001a 0x3e451882c1125e 0x2c1c0368595013e 0x8e075803100ce) (w 0x402039c0310399 0x28e00e8067160e 0x19c34880230e9d 0x13640514023803a)) (q (w 0x1bc2011c0430046 0x19c583802300e6 0x255200ec01d0086 0x211431681d1106e) (w 0x14843788043034a 0xc404f853d0b42 0x212c09740238f9a 0x9e41198113022a))) (q (q (w 0xd2c357806d04ea 0x18aa039c34b130a 0x28e425868f131e 0x22ea011c0230b29) (w 0xd5403c876f0af2 0x2c602188ab03d2 0x740338adb00e6 0x1ce005800d0186)) (q (w 0x1b44b182db0045 0x74033879f0062 0x8e005800d0186 0x10a408980d904f1) (w 0xc403680a3116a 0x19c56d80b10f3e 0x2c00680c3003a 0x8e011834300e6))))))) (q (q (q (q (w 0x229c56d83f10809 0x740118ab90692 0x2424202401d80ce 0x19c4b182db0047) (w 0x28e010887c80e7 0x1cc08089210009 0xb6c53c8219013e 0x16021806712c6)) (q (w 0x27a039ca330e9d 0x1cc34840b18b4a 0x71c09086e880e7 0x1b431f86eb0cfe) (w 0x1d8403940d9803a 0x63c00280b101b2 0x27c01a80310086 0x1b4006800b0186))) (q (q (w 0x1852002c01d00ce 0x257c21183af0f46 0x141a6832300da 0x27c005800d0186) (w 0x7401a818f0086 0xebc3b0864e81b3 0x1d843ad4121813e 0x15642938b070242)) (q (w 0x1d82090c03100da 0x108c018875b0a7a 0x20bc06c82330242 0xd44b38043031e) (w 0x1b40028323013e 0x2d1a002c01d00ce 0x74033809f006a 0x143da806d0846)))) (q (q (q (w 0x14f404f40d980ce 0x1e7c08080d90243 0x252a06cc067000a 0x1403381010436) (w 0x19c002879f00f2 0x211c15340d981b2 0x14f4080412f80da 0x3640a3c75b0e76)) (q (w 0x19c002879f003a 0x1401a818e800b 0x90c05c4005803a 0x23c05d87bc803b) (w 0xdc007403580c6 0x10240a1801d006a 0x44c4dd80790066 0x9444c8400f8192))) (q (q (w 0xd631a86f9003b 0x154401a83ad122d 0xdb455887b8806b 0x1704417854f166a) (w 0x258c191834d1376 0x1fc40368ab905b6 0x3c0c740379656 0x171442c80fe801f)) (w 0xb6c59a8079004a 0x12c7f11566 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,535978389275099168),(1,282282671486287045049010348046),(2,16711803015),(4,123615100291544634567647238),(7,123159194951713),(9,1026919682631073959),(10,1026919682631073939),(11,657604719695413264),(12,123709890822174),(13,1121523315909451977),(14,316949826924352968022963781649),(15,515043206896254627164032450700),(17,616566985978863333128657305807),(18,72544220173526918063251579),(19,116009685147786),(22,1040445323644903559),(23,67078129066031),(24,2039931),(26,2765488428531286639233463216746474995747913742),(27,132505043787899),(29,119857237147681),(31,1121528813870252208),(33,46),(34,1121528813937361065),(35,544759510679419236475584241803),(36,66498963705985443386523794),(37,133606165790750),(44,114363102224523),(46,4722659247634904195089),(54,129),(56,9187564041576040202424),(57,569518308882334928039152312352),(63,72543814020844791330627601),(64,8486484124051941318688),(65,10201784459),(66,1116978477548183583),(68,66498631664601462463430801),(69,167436538824447784260765907661516171231242),(70,8264934056631018258465),(73,75264524660127115457077455),(76,1007717),(77,2474736252199820223822533220450344),(78,9187573052624592257192),(79,86),(80,8117414157133615882380),(81,114363102060679),(84,98416425255046),(86,1010197761372883684740854988832),(87,126452830773345),(88,126458467901472),(89,63475173277808086433841299),(94,1080977166776803392),(96,174241189181089337212774003788819126788122),(97,113809252499520),(102,8966198607443301163038),(103,13825433678),(104,67078330368087),(105,55616380669045303061651592),(106,4464643543925894299718),(109,8855473048720184303648),(113,119857236664347),(114,8634004010904221769771),(115,117570471193471488694116358),(116,133605831172243),(121,14631010459),(122,1026944424327389391),(124,1982578),(125,1080917242319331386),(128,16711073902),(129,4543799557155107736773363735101585),(131,1089991519904153746),(134,1116976274834145337),(135,33248411874279150540021787),(136,1085491219953000655),(138,10470228001),(144,974951),(146,136905372786869),(148,616563661100777467167625453615),(149,131951059927073),(150,13282191719156867989543),(151,136905438904423),(153,123155504037921),(154,1876091),(155,1094503916765306944),(161,15369764897),(162,1085487920612253835),(163,1121522766085734496),(167,91819019944070),(168,94018043199622),(169,98416089710726),(170,124804368777350),(171,14905419600110310195234),(172,92918531571846),(173,95117554827398),(174,99515601338502),(181,194621209362531),(182,126457729998987),(183,1121529913650503861),(184,123616354661143794283773986),(185,9150688571675958173876),(188,535978389274886173),(190,126455112851590),(191,128658297176175),(192,113813212414094),(193,75264524628591471295561904),(195,299615645720186729164557377568),(196,297137347494716231541116469282),(197,1085494515131949201),(199,15033630753),(201,123705326968925),(202,8120967257),(203,127008761061545),(206,1121528813870252205),(213,11544125578),(214,15704883371),(216,9664684048),(217,4243188036148857888799),(218,8265127745504016564378),(220,1053902789165694990),(221,8929278044365092970606),(223,119856431841313),(224,113259898847265),(229,1121528813870096557),(230,67078128984111),(231,39881606787009499064232679686095364166),(232,123708950945937),(233,124806650757288),(235,8412701699742826209419),(238,16241352734),(242,1058460275534078091),(246,123616834470152191827386402),(247,16644980855),(253,4058639516323945988113),(255,84122774093910),(258,133052988022930),(260,292766964282294289),(261,130304208887976),(262,131951059410991),(264,1080943082922696719),(265,9187564045425672847533),(266,1026942225236975816),(267,131957099716666),(268,15705358563),(270,136904768463029),(272,38689795687273684596760624),(287,981864992377716859),(288,114363102445707),(290,1085494517682487497),(291,576527830432489551),(292,15369715835),(294,35738154696721),(295,1058466322915647630),(297,72845455256526777952116878),(300,316945899096174978374939443231),(306,1117021910607003767),(307,15704481856),(308,15089887047995372142626),(311,8412728728488221286545),(313,21270102396308701303088187693498638369),(315,136905372541043),(317,508942496047554577),(322,8965554519018838646815),(325,508942495980453917),(327,10201554968),(330,10470162465),(334,84122774093854),(335,127555697836062),(337,8043708269824413597895),(341,355825057190502431),(342,4390617856507155570705),(349,7711644334306893152404),(351,277331515939638287204440408098),(353,1013423726081351713),(355,127007620407462),(356,69520577260728968090386566),(357,1121528813467541680),(358,12175328519691929477130),(364,932356186828923019),(370,8634067138824709456076),(373,262473514905463726972644950026),(374,1085496716705276043),(375,1058470171139219594),(383,1121528813870227632),(384,67078129066049),(385,1085496168627699853),(388,544988886527975456),(389,1094503917570711699),(390,1116976278525190177),(391,495439944778072078),(392,35969601818099635010002958),(393,495439394686681102),(403,62871780292669494613074056),(409,1013430876397314193),(410,72846451628441024945823924),(411,549504033309073455),(412,1058472370161983627),(423,72846451650959024357851345),(424,1026944424327389329),(425,1085492868750647441),(426,1013424829015400495),(427,123708548259985),(428,1080949679992610849),(431,1080981022584717456),(432,72543814313632103021019278),(434,508932599234945041),(436,38689795687284129890050065),(437,836883134074858717998156529682),(446,1116976276444995614),(447,990912328505090187),(448,75264598474123358187954383),(450,4464643543925894299670),(451,66499000698525289649135630),(452,409872651033993247),(458,72544183261971043203153967),(459,2596420805395902334365444822269983),(460,9664176144),(461,531473140380483654),(462,396364601467912214),(463,531473140380483606),(464,531473140380385302),(465,531472590289027094),(468,544988887064903712),(473,123708950913169),(474,64878568759360),(475,7416419864085382987921),(476,136354475475033),(477,909415),(479,62126769537056),(480,37178527655730861717446670),(481,9187564043226314293448),(482,549489738181656602),(483,549489738181591066),(484,549489187821797402),(487,1121523315976560841),(496,436899197137412125),(497,1085496168627806416),(498,8412728729038446862481),(500,4501523521274699767834),(503,8670987639219748421766),(505,8966171583096624423118),(508,1026942225773822109),(511,1080993112984207494),(515,614090799757528876717321748497),(516,15033663521),(517,4501537039220809932831),(518,896279553872953431),(519,481935193209561117),(520,128650780196928),(521,463918595744325646),(522,70730204160229230425260170),(523,4722915986900672438303),(528,576514084792041504),(530,463919145969926223),(537,35969601890166022993207310),(538,7919747131),(539,16242262243),(540,13282155690358707970088),(542,1121529364297343187),(543,16242229475),(545,8892344039765488967711),(546,941318849084186656),(548,549505682375450711),(554,123709823328401),(555,1008859097451593760),(566,7986896926),(567,8854729921795111256094),(568,35738087718944),(571,7301984406539018407394448899768392),(572,576527829425643599),(575,1080949679992471584),(582,85222285762590),(583,1117024664621220008),(585,316949526390214716671295717402),(588,8412701696994047139994),(589,36876480744838482845556778),(590,35738154827808),(595,59379802447931),(597,601709891897298876106819092615),(602,614091710584585833374241325254),(603,136354878759031),(604,277331515939561726010775109666),(607,601709589665870997346227699912),(608,1121528812594897041),(609,120410079993939),(611,131957301805228),(617,97311141625888),(619,15704481859),(622,16712007833),(624,1085496168627699915),(625,8633585193734082527279),(629,65892213102620431249391647),(631,16175112368),(635,53199119357155448965939336),(638,4722888963654446178333),(639,8744783628215493673102),(640,35969786299053368601206813),(641,508965587134193711),(643,544998783004975163),(646,927825092632322126),(651,508965587939500091),(655,8855495625552529318035),(658,851239157404917786),(661,9187564043226247192749),(662,16712097973),(663,5030644243357742492509119091753094),(664,136354877857850),(671,15053083661530871677014),(673,1117026308049682566),(675,20273181387086684332415868167225049122),(676,2596448044913133964965615702900753),(679,15033393248),(691,517972787932512298),(692,8634112134683976319087),(694,3948013091778883608607),(698,85768417058849),(701,549502933797789788),(707,4501415426636164587551),(708,7859263322892843270280),(713,8671010166567827783815),(716,4722911471757045719072),(718,8080583705083301830714),(720,15436013598),(721,299615645720186729164557385760),(723,8412701700842337722507),(724,1085494517279621265),(725,941318849084194848),(726,1035941727305842822),(727,7342335614476781608985),(728,15089887040847405711394),(730,8188248174),(732,9187573050424696651975),(734,14499591248083033849922),(736,15772459210),(739,1058470171206344843),(741,34458075442046894512341010),(742,128656685785135),(743,4243188036150737166358),(745,80273610948675),(746,1099011915513651410),(747,1040445877025063113),(748,1085496717980852429),(750,14942313105852063088706),(752,3187019),(754,1094503917571096746),(755,136354475212833),(756,3187027),(757,80273610948638),(758,1035908187906162790),(760,1080944184179867760),(763,123154966519841),(766,8707921672962785812686),(767,1058460275534569670),(768,50033282244637),(769,702641815480746012),(770,1116972981198831736),(771,1117019166055710784),(772,123159127375905),(774,1053922586415644778),(775,914292853273387022),(777,53332421574688),(781,1044962122311278798),(782,130306826453197),(786,136349106495504),(793,304567404733485990960005644319),(797,126450683093025),(798,62129588273200),(805,1008919572671488015),(809,7600761162795520892959),(812,127008761307271),(813,1089941486756020311),(818,131957100494959),(826,1085492869622636697),(829,7919771755),(830,1117024664621293736),(845,544971292999614496),(846,85771571175457),(848,80273610948666),(849,657601420891791393),(850,80273610948672),(851,66528171753532),(853,136904701452441),(854,1116991675178483831),(855,10469515325),(856,1008886590141939808),(859,576527280475324507),(861,8966144560396730990760),(863,4058639506978097152031),(865,1008923428546789520),(866,133605830647955),(869,1058470170803470504),(870,8892357587952934846621),(871,66524815990816),(872,4464630029828476887065),(873,1026944424864284879),(874,549489736436588576),(875,117269494144196338226946082),(876,1026944424058880157),(877,4722659249284574347289),(878,67078129016879),(883,128657893703713),(891,581900130225998084411711160368),(898,74962034441838634165821466),(912,69823878784447326914224270),(914,136353267245134),(922,8670996659618042208395),(924,136354072551514),(926,815239504021627016),(927,113257952436239),(928,123159932780577),(929,8188248171),(940,1035907085978009647),(952,1026944424797077664),(953,995409880751382726),(955,414381199000559647),(958,136355684073591),(965,128658296397882),(968,508960089509019718),(969,131956832059503),(970,131956831281254),(971,128658296397888),(973,113813011112078),(974,136905506857144),(975,16108011631),(976,4058499894839557218321),(978,4722659249284238778385),(979,94017909022854),(981,1094503917638443206),(982,8707921672962785788108),(983,1121528814205796553),(984,4722803380417380745247),(985,576525630872182843),(987,123709823754443),(988,1058466873409683663),(989,292766414526480401),(990,1026937277300465809),(991,124807925784691),(992,123314123386405015691821122),(994,1080949679992578107),(995,576523980329410589),(996,15705260155),(997,16644882551),(998,131957100691567),(999,120960977551507),(1000,990912328101912715),(1002,4058765607767663427598),(1003,131949650665584),(1004,53332220182560),(1005,1013430876330262673),(1007,16242131067),(1011,80273610948694),(1012,132506252288160),(1013,4722803382616404000799),(1014,4169401060405050613791),(1015,70376663924827),(1016,1785979),(1018,486447590205251631),(1019,8412728729038447321295),(1020,1013426478417297472),(1021,292766964282286097),(1024,136354475204704),(1025,576524531696107580),(1026,14315123807345938333762),(1027,16643973178),(1028,16643973150),(1029,131955220668446),(1030,508960090112655377),(1031,136355683164224),(1032,16241320000),(1033,1121529914053157045),(1034,1094504467595583658),(1036,72544182757539843632652302),(1037,517964540790104090),(1038,990912328638890130),(1039,136355549806721),(1040,8966198612941531087050),(1041,8892393607393635164192),(1042,128656685785152),(1043,936862535235272838),(1044,9187055076536043929657),(1047,1085492868750647503),(1049,126457662529566),(1050,1007646),(1051,1035913683047817277),(1052,62871780481794833929068586),(1053,136905372786914),(1054,13825335360),(1055,126457662529600),(1056,16712081577),(1057,136354877857856),(1058,4058576456033222516753),(1060,126454307012635),(1062,16108044399),(1063,53332488683552),(1064,1053965465556877359),(1065,128657893744736),(1066,123159933321309),(1067,129208119345182),(1070,35737886261277),(1071,481917598876016666),(1072,1022379245001203754),(1073,50031738896413),(1074,101716705247376),(1079,1013423726149181585),(1080,1085492869623087313),(1081,136347294523422),(1082,16242262139),(1083,113259361976353),(1088,616566985867583820107105132576),(1089,797207507151290400),(1091,136355146301483),(1092,544997684231815238),(1093,75264524655621865488376012),(1094,1121529913046376658),(1095,15101198369),(1097,1058466322848465038),(1098,129207784038539),(1099,123159932805150),(1100,1121520016501768337),(1103,134706416476306),(1104,1121528813870399654),(1105,1080943079768678432),(1106,1121530463741853896),(1107,132506252443855),(1108,1058466323049865370),(1109,131951059542065),(1110,1080943079768596527),(1111,508960090113040416),(1113,114363102093451),(1114,1026944424931451080),(1116,85766202433595),(1120,1094495670428213395),(1122,58828167438379),(1124,12148105354),(1126,8855419053355559501905),(1127,62129588469840),(1129,1085491219147604166),(1130,136905439903956),(1131,15101173920),(1132,4169450602749730758703),(1134,1053965471932342368),(1135,4169401045560301314080),(1136,129200737411102),(1137,531486884946993199),(1138,932353984919879819),(1139,133605831188693),(1140,1094498968963555482),(1141,1058466322915647686),(1142,522470889196363835),(1144,1121529914053189863),(1147,8855364976076042657834),(1148,508963937799643153),(1149,35738087735322),(1151,1099011914909565140),(1152,4501275802401184669725),(1153,127558852665479),(1154,36876296263881447094837295),(1156,1035948324778795213),(1157,62129588420682),(1158,133605831123122),(1159,1026944424797143240),(1162,1121531012893655225),(1166,544998784414605372),(1167,126457662529583),(1170,1035942277397692616),(1172,9187564044875917402320),(1173,1121528814205984976),(1174,1085466478122246202),(1176,132506655146153),(1177,1026944420635943057),(1178,15032860705),(1180,1035941172247978055),(1181,136905574195431),(1183,1085496168560730313),(1184,7489927593560938135594),(1185,129207784521866),(1187,15906644173),(1188,8412701699742960402574),(1189,131956831346800),(1190,544998782937817117),(1191,1058470171944542378),(1196,1085496717980950733),(1197,15369437304),(1203,2040037),(1204,16712106137),(1205,136904701657257),(1206,8892272009661457465512),(1207,136905506832565),(1209,127008760782983),(1210,4169459592354651783182),(1212,8412728729037641613469),(1213,1099011915513651385),(1214,136905506963637),(1215,1026944423991443613),(1216,8966176093294126809288),(1217,1044962122311254216),(1220,4501415417289308979231),(1222,508965588342104111),(1225,4058644027621698166801),(1229,128108541304966),(1232,129207784546474),(1233,355820107844632593),(1235,8634058125577939419334),(1236,113259361722383),(1237,1085496168627699916),(1238,1121529914053157077),(1240,53331682918429),(1243,74962366992199753001500882),(1244,508942495175147549),(1245,15033565217),(1246,1121528812259319953),(1247,75264524655623515829674192),(1248,131951865233435),(1249,1094504467595583690),(1250,1085496717980573866),(1253,35737886392352),(1254,64878568546363),(1255,932356186828841099),(1256,1080993118353596618),(1258,1080943079768653856),(1259,113253993013263),(1262,98967590600734),(1264,1026919682631098536),(1266,1089992070801293514),(1267,98967590600768),(1268,4501298320399858393117),(1269,1058470172011749515),(1270,127008761258150),(1271,1085491215723929633),(1273,73450951463264434129682638),(1275,1085492869623152852),(1276,1094503917571063974),(1279,4464621031976145002543),(1280,1094503917638443174),(1281,121510666330258),(1282,1117025762320228430),(1283,4501298320399321505818),(1284,1117021364273741935),(1285,8892357563211104788625),(1287,8892375604000980631728),(1288,1013429776415981724),(1289,9187568552323835527389),(1290,508967238012370992),(1292,1013429777154179228),(1294,121510666248348),(1295,136349911810098),(1296,1058466873409249419),(1297,119853277749278),(1298,4722875446807511826479),(1299,119856432111632),(1300,101715094200350),(1301,932325396946477086),(1303,1094498969366208720),(1305,35666669278819390318706719),(1310,131955220668463),(1311,576514084724932640),(1313,1121528814205788361),(1314,4464630029828476837910),(1315,1080949679992610877),(1318,1117026313418735794),(1321,8670996655768945770638),(1322,9150666051479267508390),(1323,129758144512172),(1324,121504155983932),(1326,1080949682677350433),(1327,8855473062466562695215),(1328,1058472370161959051),(1329,8855419025868774957083),(1330,508965587939500061),(1331,1053904441386172474),(1332,136903225057464),(1336,127001244287006),(1337,136354474958906),(1338,1053941280395296891),(1339,33550089841283958229434394),(1340,128658296397871),(1342,4169446095851568455727),(1343,481918149437243418),(1344,35667112144807742734065689),(1345,15704481907),(1347,1008905284121591904),(1348,10201022487),(1349,950324398467506198),(1350,1035926881885814886),(1351,33249407908372845596762129),(1353,1085495067438088337),(1354,4058639521273291726862),(1355,8892393620597305114769),(1362,14942313113000029519938),(1364,1040445877024596103),(1365,62679277158430),(1366,1058466873409659027),(1368,995365892903272480),(1369,1058466322915647623),(1371,97311141617696),(1372,8892389113150192607367),(1374,35738154893344),(1375,35738087784480),(1376,1085496716772851885),(1378,136905372786872),(1380,544988887333396512),(1382,123708950970513),(1383,1026944420837302417),(1384,1103507265045233832),(1386,66496823744058005491163275),(1387,1094498968896159890),(1390,1026944424326987921),(1393,508942495980576800),(1394,101709188128800),(1395,133606770761839),(1396,1022376496222134319),(1397,16107135088),(1400,1085491220019675281),(1401,1085495068646301872),(1403,1085494517749383337),(1404,1117025762320244814),(1407,1058471271926030543),(1408,508942496047685664),(1409,1080992568060108912),(1410,131956026073200),(1411,16242229367),(1412,136354877857822),(1413,7859141725703172726934),(1414,515043810768819082324989821067),(1415,1053962166686457949),(1418,136905372786841),(1419,8255332416),(1424,36876185371726380062203933),(1425,136355146326136),(1426,15704481822),(1427,113253590360079),(1428,9150639022729979691055),(1429,1917051),(1430,1080992560945946667),(1431,1117024664016519257),(1432,14630739998),(1434,1982587),(1435,3947959048583220944927),(1440,119856968982552),(1441,1094503917571096749),(1442,8892357580805170086086),(1444,136349911801884),(1445,136355548946544),(1446,1058470171944542346),(1448,1040445323107950673),(1449,73451099037210425460940954),(1451,1116971880411979792),(1452,1117024656970113136),(1453,1080990362393010288),(1456,1116991124348534815),(1458,126454307151900),(1459,83569393999930),(1461,136347697217651),(1462,128657893843040),(1463,282282671486287056044932063263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67c02187a11069 0x13fc0d884a903e2 0xb6c575858d0f7a 0x3406180251566) (w 0x2cac01b87f10016 0x2cd43f880250956 0x922012cb2b006e 0x2cac01285c105b6)) (q (w 0x14544648172804b 0x80c595803106e6 0x940a887f1166a 0x15bc4a7860c806f) (w 0x19e11f81550d42 0x3a428a843b0a5d 0x80c595803106e6 0x1fc4012803700ce))) (q (q (w 0x17945304037966a 0xf5c02a804f1656 0x1abc13c406785ba 0x48c01a854f07ea) (w 0x27c41a81b103ce 0x1a403b81370086 0x29841ed803100da 0x19c59587350876)) (q (w 0x29d201acb35006e 0x58c0b3844f094a 0xb7401a81690896 0x22a201ac7f1006e) (w 0x250a01bc0ab014e 0xdc16d802502aa 0x22a012c0350fe2 0x48c4228149003a)))) (q (q (q (w 0x1a409b81e7106a 0xce453080430362 0x104248858d00da 0xb6c2e087350876) (w 0x2cd401287f10132 0x464336401d9656 0x1022012c7070d1e 0x102414a834b111e)) (q (w 0x19e08c8602806b 0xb4c030805900b5 0x1a92030c0771166 0x136c2da406780ce) (w 0x22e1ab877080f3 0x73a04cc10f078d 0x1754337846b052e 0x2d2404c82c50ce2))) (q (q (w 0xf6c32b8563010a 0x19c204cc673099a 0x15542ea8469119e 0xe441c58099114a) (w 0x10b450c86630646 0x44c566845506ae 0x19cc01d869d022a 0x228204cc40913de)) (q (w 0x112053c01303a6 0x2b8c3524045890e 0x80456b40b98be2 0x36609e8ace8177) (w 0x3fe43a88a90fbd 0xf42087c7e90ee1 0x4f618782c11562 0x9b20a4c263077d))))) (q (q (q (q (w 0x133c36341738396 0x66e26a804282eb 0x10a0cfc1bb01f1 0x6be2da81a7899e) (w 0x6ee1318829157d 0x126a0e3c9f901f1 0x101c3b141cb89a2 0x19c20e7c81f0c6a)) (q (w 0x7e632e8617151e 0x2b42100c497061d 0xd2418e421b88a2 0x8b628c80f88447) (w 0x3e211fc4bf01f1 0x13e4408424993e6 0x25a42938adc84a3 0x44c04f8537010a))) (q (q (w 0x45414a80250d02 0x21612880f90812 0xa5421a83b31079 0x2160428409022a) (w 0x10bc514879d06a1 0x9b608980cd1012 0x22c08c8099013d 0xa54012811304da)) (q (w 0x29a136c409022a 0x223a138c19d1026 0xa54204827586b6 0x21604286e084f3) (w 0xea136c27904da 0x1c3404581a70fde 0xa5408a826d004a 0x9e603681130812)))) (q (q (q (w 0x9e408c808b0131 0x102414a8115004a 0x9ba04cc09f0226 0x146c4528289143a) (w 0x64c532857f0096 0x1a540458b3104d6 0x45401286570d02 0x1b40898409052a)) (q (w 0x194c37e404b8132 0xec4195827284df 0x64c135854708e6 0x1a1434c808b1662) (w 0x19e4340880b0d2a 0x26432b868d0d06 0x940898acd013e 0x9b42048115052a))) (q (q (w 0xa5413a806d0096 0x1b43f740258812 0x22e03684928097 0x1e43938a330dc9) (w 0x133427440998fe2 0x1b4123419380da 0x186408f8614848f 0x4c4091863884d7)) (q (w 0xd3c4c0413184d6 0x1b420b426b8876 0x9ce13181b284db 0x16b213ac4db0085) (w 0x1cbc16e80770016 0xa5e40a80f884f3 0x3e2102c4f90409 0x144c07c42a78a52)))))) (q (q (q (q (q (w 0xb1628880f8857b 0x3e2167c51501f1 0x13e421b42d38876 0xbd628480f885cf) (w 0x153217bc06d0a95 0xdb407c42f980da 0xc3e1b880f885f7 0xde2195c4f906ed)) (q (w 0xdcc07c433d89f2 0xd3e03684e68683 0x13921a8c06d0b01 0x1b42be435780da) (w 0xdc6036842086db 0x3e21b9c06d0afd 0x80c07c43778a4e 0xde603687ea8407))) (q (q (w 0x203a1e3c06d1005 0x13e444f43fb89f2 0x101627c843e87fb 0x3e2203c4f911a9) (w 0x1b43d8441791d2 0x107e4b780f8883b 0x3e2210c9b701f1 0x1eac07c4423935a)) (q (w 0x10de03684fc885f 0x3e221dc06d08ed 0x243407c443f91ce 0x116603687c68883) (w 0x284a22dc06d0d6d 0x23c407c446b89f2 0x11d64e180f888e7 0x3e223bc4f913c9)))) (q (q (q (w 0x14b407c448391fe 0x122625a80f8890f 0x3e2245c06d0db5 0x208407c44939182) (w 0x126e03687a4892f 0x2892252c06d0f65 0x25ec07c44ad80da 0x12ee51780f8896b)) (q (w 0x3e225fca4d01f1 0x25f407c44c59302 0x132e56b80f88993 0xe5a272c5e501f1) (w 0x2b9c07c439780da 0x7be27c81ee89cf 0x3e2274c4f9160d 0x13e43be44fd9686))) (q (q (w 0x142627c8af889ff 0x3e2285c4f91669 0x3a407c450f96a6 0x14462a180f881d3) (w 0x3e20eec4f903b9 0xfcc07c45138d8a 0x145627c8a0487e7 0x3e221ec4f90879)) (q (w 0x1b402e45198d76 0x148650080f880bb 0x166223cc06d08f1 0x1b432d452380da) (w 0x1b412c452789f2 0x14a640980f884b3 0x3e2296c4f90fbd 0x223407c452f8b72))))) (q (q (q (q (w 0x41e27c81068a83 0x1522066c0cd01f1 0x1b41b4454380da 0x2b603680ac86d3) (w 0x8821c0c38101f1 0x1b4060422180da 0xa1614280f88183 0x220a04ec09d01f1)) (q (w 0x1b451f454580da 0x2ee05d80f88a8f 0x3e2185c30b01f1 0x1b437b4137826e) (w 0x3fe27c80fe8a93 0x3e2097c4f9025d 0x1b409e44ab8956 0x13e4036819e827b))) (q (q (w 0x1b603681ba833f 0x3e20ddc27101f1 0x9ac07c4025804a 0x3e60b780f884d7) (w 0x1bd20b7c3e508a9 0x15b438542718f8a 0xf9638086810dc2 0xdca27cc6650b69)) (q (w 0xc8c1b8454b8a36 0x2de05b810a8a9b 0x13222a8c5cd0b69 0x19da2a9c5290432) (w 0x4221f0c76307c2 0x16d2050c0a101ee 0xf6c42740f78a72 0x155642685b48213)))) (q (q (q (w 0x272a2b6c4af06d9 0x134c17f456f8466 0x42da457984c6 0x16d22b1c5630afb) (w 0x29e42da457f91ba 0x15462a880428b03 0x2522c1c78b0b69 0x1d7a031c1f300c6)) (q (w 0x28f42da4095805e 0xf6c1b945858086 0x10ee2fd843a86e7 0x24ac2c7c3230fb1) (w 0x18a424d86688b2b 0xf0a2cbc7030dd6 0x1abc45c43c384ee 0x12de4b384b68b33))) (q (q (w 0x13b4277835b03ed 0x113c226816702c6 0x167e00e85b48b37 0x16d22d2c5330b69) (w 0x247415e44b7896e 0x89c115826312b6 0x295c23186ef0ed6 0x112c25b859b0ede)) (q (w 0x279c227844d08a2 0x11460b4816702c6 0x10c2cd84cf0edd 0x118c09a845088c7) (w 0x13bc4b6872c826b 0x59c0b184db09da 0x1146021844f089a 0x1dac0d286bf13b9))))))) (q (q (q (q (q (q (w 0x7dc1a6872d14ae 0x112c27684ef03be 0x58c377844f089a 0x1144021816902ce) (w 0x10c0a18ae28897 0x5a40b189e70dde 0x112c3b7813502ce 0x50e35186b0826b)) (q (w 0x16d20b1c9bb00ee 0x1a4426c81678b42 0x29c20b4c043003a 0x79c2da846d0faa) (w 0xcf2225c6810c32 0x112c0cd8a71020e 0x17ac029848d00d2 0x5a402180210156))) (q (q (w 0x7340214053803a 0x141be4069803a 0xe7a1bec5eb053a 0x32c1be80051012) (w 0x1a1c1b180bf0106 0x20241c2437d8156 0xd5a225c6870d32 0x1a5423484b103d2)) (q (w 0x112c12584230ab6 0x29c434080430336 0x2fc1ba833d071a 0x1a2c055816906c6) (w 0xcac088833c8897 0x66c2678a710d2a 0x12b434a41118086 0x904191834906aa)))) (q (q (q (w 0x44c06e444d8086 0x5dc1148543007a 0xe3c34a86190d32 0xd241a584dd08ca) (w 0x11a4191834301ea 0xe8c149844d0482 0xa740648681073e 0xd8c343816906fa)) (q (w 0x2ac0888135017e 0x28ac029403d82d2 0xb741d182930642 0xd8c05f803d0896) (w 0xdf414e86870156 0xc843de8052807b 0xbec14e82dd0482 0xf4236837d0896))) (q (q (w 0x82430c4053826a 0x98434585750086 0x14c14d81d70cae 0x19fc340844b02d2) (w 0x14e09a837d053a 0xbec02980770e41 0xdf414e81690896 0x14e09a803d08da)) (q (w 0x25a406683770da5 0x20245148053158a 0x5a41be803d08da 0x1ef418d403d826a) (w 0x161c30f405380ee 0x161c37040cd8c4e 0x160402140dd8e02 0x1401087cb1126))))) (q (q (q (q (w 0x44600e80ab0196 0x15a20b4c01d0399 0x54400e85b5129e 0x7fc2f6853d02aa) (w 0x44605581110192 0x16d426c80730de1 0x32c00287cb0086 0x44405580c3003a)) (q (w 0x55405484ca82ef 0x44419e81770192 0x71c20a41118156 0x5de1ba833d051a) (w 0xb9c16382fb0521 0x119c44980a30302 0x840bb81350042 0x2ac088846702aa))) (q (q (w 0x3640984021804e 0x28e09a818f022a 0x19c358886f002d 0x49c09180a30192) (w 0xf405580c30042 0x19e1fa84288043 0xd403381630641 0x19e089800b05ba)) (q (w 0x26ec02f88e50209 0x94089800b02c6 0x13402b81048147 0x44c21480a28193) (w 0x280c1ba833d071e 0x694503406780ce 0x1c043a886e90cce 0x372051c0e30792)))) (q (q (q (w 0x4e412d80cd0ff6 0x10c05180c90216 0xb0416f804d00ae 0xf4041801d06c6) (w 0x841ba838f1406 0x66c2be404d8156 0x28e04f86e90de6 0x211429e80030e01)) (q (w 0x1ac0cd81a50b6a 0x1eec38540cd8086 0x29fa06ec043019a 0x189c0d280eb0732) (w 0x27c00e80dd0c5e 0x744e780a30086 0x37629e81cc8147 0x11c272825b0eb2))) (q (q (w 0x273c05183210f4e 0x10c04f800b003a 0x1c2441b8758808f 0x1e9c27280dd0147) (w 0x10c005832100ee 0x1d5c1f08806820b 0x14dc4b48b288217 0xe3402381050086)) (q (w 0x1345018375071e 0x20c033833d013e 0x7401e80210156 0x19c41308a768223) (w 0x5de0cd870b0de6 0x4140bb81110b69 0x134021804701c6 0xdd419e838f013e)))))) (q (q (q (q (q (w 0x84033801d1406 0x165a023c0ab007a 0x90419180f506e2 0x4d45a28043041a) (w 0x14e09a8052809b 0xb641eb83db0099 0x1f2a026c2dd00a6 0xae411785b508ca)) (q (w 0x902082c01d0482 0x414088c24b14d2 0x2d14426804d03ae 0x2ac041806705f6) (w 0x4d4010804705ba 0x229c1c28852809b 0x16d40cd884d0f0a 0xff429d838b12d2))) (q (q (w 0xd8c05f804d0656 0x8404f8083003a 0x14dc0e7404d8156 0x139c1ed85b50222) (w 0xd0c1a283d7020e 0x2bfc03b85a7009e 0x27c026889311d6 0x20c033804705ba)) (q (w 0x4d400e80ab0042 0x139444388448043 0x14dc3e586250e22 0x1fc3704047813e) (w 0x7e423f89b90c42 0xa6c10688b507f2 0x228a026c135137e 0x242438486f100e2)))) (q (q (q (w 0x1394026407f826a 0x14f4023824b00fe 0xc5c02885b50086 0x27c16e801d00ee) (w 0x4d41e682dd1292 0x11c2c883a2808f 0x11e04f829306c6 0xacc15b83271375)) (q (w 0x44c01a81d707ea 0x28a023c135008e 0x26e4385404d84f2 0x83423f81f90c7a) (w 0x13941bf8323105e 0x164429e804d0e42 0x3bc02180250746 0x11c1eb804f00aa))) (q (q (w 0xa4c1b1830705f6 0x11e09a809f05ba 0x27c023853b0745 0xa4c01e8363017e) (w 0x8405580290196 0x13609c8ad4808f 0x1bd203fc705100d 0x138c1ca875304b2)) (q (w 0x1fc125855b08d2 0xc8c1a6804904b6 0x22cc02184e50272 0x37c02b805501e6) (w 0x15e29b8591003a 0x1ba40fe86af04a9 0x11741e284cb0e02 0x42c125855b10aa))))) (q (q (q (q (w 0x7402b804d01c6 0xd2c19940578a6e 0x1baa02bc0570107 0x7f41f28255024e) (w 0x37c22e80430996 0x1c42ad849704b6 0x324024804d0496 0x15c08980350bce)) (q (w 0xe3c00e83630a6e 0xa94146809f071a 0x20c19e83750512 0xa4c1d181351406) (w 0x1c32026c09f06c6 0x19ec3174057824e 0x1ac00140718c4a 0x48c363870b0dc2))) (q (q (w 0x4ac064849700e2 0x114c08981bf004a 0x1c440ba80d080e3 0x4ec02440838e1a) (w 0xefc12d82611692 0x2d2c403809f0746 0x27c03880830746 0x741b188a712d2)) (q (w 0xe3c146833d1406 0xbaa024c375071a 0x1dd42c380cd0756 0x1ce431288010eee) (w 0xe741d18a730a6e 0x741b18307013e 0x1061bd80410526 0x102038c8ab0939)))) (q (q (q (w 0xa94026804912d2 0xdd419e8289071a 0xa4c01e80bf008e 0x8405580290196) (w 0x11e35683a28083 0x56c0ac833d0a31 0x84014804102ba 0x11a024c1350156)) (q (w 0x5740ad87e702b2 0x266c48489aa809b 0x5c05c88a1069a 0x18340d2819b108a) (w 0x1343508b4d0086 0xa4c1b186b1024e 0x1b4a00bc1550186 0x266c240838d116a))) (q (q (w 0x12400b84dd12d2 0xa40658041004e 0x2fc055803d0042 0x56c0ae8047026a) (w 0xa402081590fce 0xd8c05f80210526 0x2cac2da40178156 0x9e2b085b48043)) (q (w 0xa62cc86af0dc1 0xc6201ec7f10b69 0xf2c50140418a9a 0x12609a86d8808f) (w 0x16d2026c13501b1 0x147417c40838a16 0x176409a83348147 0x2e609a82908157)))))))) (q (q (q (q (q (q (q (w 0x21c205fc13501e9 0x4d421040c9826a 0x5609a80148197 0x11aa066c1351115) (w 0x4d41fc40d1826a 0x38e09a848881b3 0x27da079c1351291 0x4d43fb40f5826a)) (q (w 0x42e09a882e820b 0x283a088c1350429 0x4d44bc4159826a 0x57609a893282b7) (w 0x12620bbc13513c1 0x4d45a24181826a 0x73e09a8a0a837f 0xd4a0fcc1351169))) (q (q (w 0x4d428c41ff826a 0x8a609a8674842b 0x1c82117c1350f79 0x4d439a425b826a) (w 0x4e09a80128523 0x60a149c135121d 0x4d40494183826a 0xa7609a8ace8127)) (q (w 0xe020ebc13503ad 0x4d452942b3826a 0x29e09a80a68573 0x43a16cc1350da5) (w 0x4d457f410f826a 0xbe609a84aa85d7 0x8fa0b7c13502dd 0x4d40dd423f826a)))) (q (q (q (w 0xc5e09a86cc8377 0x16d209ac13512fd 0x1364555431b90a6 0x16d2190c0430336) (w 0x76c1b2812d092a 0x111c25985bd0bf2 0x8841c1834f095a 0x4b6406837103d6)) (q (w 0x9fc021819b1209 0x1b8c24884d70506 0x7ae15586c883b7 0x161a110c3df0eed) (w 0xaaa193c28104fe 0x9a155c27f04fa 0x9f406a402789a2 0x15c419340d58502))) (q (q (w 0xcae37183278d06 0x1c7c141827f1215 0xa0c13e88888667 0xcd63c887188507) (w 0x23ea19ec2d305d5 0xf5437181fd01be 0xd1616986fb045a 0x27b405c82d51285)) (q (w 0xb4c07485d302f6 0xd1417d89eb069f 0x12bc253434585a6 0xb84371835388ea) (w 0xd141ed83f1069e 0x76c38e43458df6 0xa0c38d4345868a 0xd3e01883368507))))) (q (q (q (q (w 0xa0c39186c90df6 0x14f438a4283868a 0xa0e1a2871b0506 0x77c1aa82cb0525) (w 0x44c15584710e26 0x1b8c36486fb021e 0xa0e141871f0d06 0x1b8c36484d90869)) (q (w 0x1c6c14187230a6a 0xcdc37d4283868a 0x18cc38942cb8d92 0x1a0c09382cb003a) (w 0xa0c38c86fb0d92 0xa440a842cb8dc6 0xb4c16d84e501d2 0x544199871c82a3))) (q (q (w 0x14dc3918713000a 0x1c7c165853d0e36 0xa0c19a41518e2a 0x1c7c0a8827d04fe) (w 0x1c5429b80d482a3 0x74a141c2830e32 0xbac5608841090e 0x1c4c148c2b305b6)) (q (w 0x1a0c0ed82ab0e3a 0xa0c39186c902a2 0x544195871682a3 0x9fc13e831282a3) (w 0x1b24267871e83b7 0x1c8c321824b158a 0x1c541cd80d5075e 0x3562c8828104fa)))) (q (q (q (w 0xa0638d84d90d91 0x16d40a8856b0dc5 0x54438d85390502 0x16d429d87148503) (w 0xa0438c80d502a2 0xa06293815081ab 0x35400e81eb0e25 0x35613f827d0d06)) (q (w 0x76e0ed80750d05 0x76c389801d0501 0x229a0edc6c90e2a 0x23ac14d81eb83f2) (w 0x1c5a06ac0d50692 0x1c4c37180d5064e 0x135426d871f0e3a 0x35636481db099e))) (q (q (w 0x13640a885390b3d 0x35636480d50e36 0x1c4c36482ab0d05 0x5ec0e340d581aa) (w 0x76e187854082a3 0x71c169822b0459 0xb4c115844084fb 0x4413e8375038e)) (q (w 0x80c0b284be84fb 0x544169814f0356 0x1eda0b2c27d038e 0x8ac11680b90222) (w 0x6441698481013a 0x27621781c702ca 0x4462208203029d 0xb64200804d104d)))))) (q (q (q (q (q (w 0x13944d082e3017e 0x54413e8111013a 0x32a04ec2d3038e 0x2e44f682250aba) (w 0x132c1ba82d31342 0xa6c15a82e30022 0xb4c4d084e50172 0x12d42ac4111813a)) (q (w 0x13120a8c11106ee 0x123c015814f05be 0xb4c263815f14aa 0xac45382a28057) (w 0x26842728297061e 0x44421f8289013a 0x86a0b2c15105a6 0x44422089c51262))) (q (q (w 0xac0b282d3058a 0x2744d084e5052e 0x54416981110512 0xb8c18a84ba82a3) (w 0x268427281510022 0x4461698111013a 0x2e20a8c0bf0bf9 0x109a0b2c29b05a2)) (q (w 0xb4c0a881650492 0x109a0a8c475013a 0xa3421f87ad062a 0x274169847502a2) (w 0x9ac16984ba82a3 0xa3421f8497114e 0x54425182d30512 0x251c05c41658222)))) (q (q (q (w 0x6aa0c8c16502a2 0x63410d84cb0022 0xad424b81590906 0x274169828713da) (w 0x4440a881c90946 0x1e204ec19102ca 0x4f2088c6fd0062 0x1f3c07841518646)) (q (w 0x47434040f187ae 0x47609886410c42 0x1f62098c2d3097d 0x7920b2c5b50622) (w 0x291c1a8418d845e 0x1b5417984b88323 0x291c35c819101fa 0x11fc339885d030a))) (q (q (w 0x3f623f8191037a 0x16d44a5853b0615 0x29fa0c8caeb0e8a 0x37c1858781165a) (w 0x10c07682710dea 0x72629d87448357 0x72410dca770b69 0x9c437a80df0a16)) (q (w 0x6ac076870d06b2 0x64410c41ab8086 0x16d20c8c79f01d2 0x147c3c942258fae) (w 0x14e420282250f9a 0x18c20c8c77b0322 0x46c08b875f02de 0x46e339869514ba))))) (q (q (q (q (w 0x10a0c8c1ab0321 0xb4c1318257165a 0x1c3437a858b01d2 0xdcc24941ab8392) (w 0xb3c131851b0b16 0x1bd438683410406 0x252c0d589c10392 0xb3c131854a8357)) (q (w 0x2bac1a082030e1a 0x6441ea83db0dea 0x84402141c98682 0x89640c80428423) (w 0x834112807b0571 0x10c0c88011001a 0x1552006c2110dea 0x8460e487d70356))) (q (q (w 0x1c3408d89c101f9 0x10141ed829b0302 0xb6c5a68aad11d6 0x3411782110922) (w 0x644008836f0fae 0x22a42aa400d8392 0x7240c8800d01fe 0x6ac2c2400d8356)) (q (w 0x360e487d7001a 0x3fe426809d0f3d 0x199208dcb050b69 0x18c20c8c793013a) (w 0x6ae386804d049a 0x10a09ac13b0269 0x98c0d5413b9466 0x4aa0d5c70d0dea)))) (q (q (q (w 0x6ac08f865102ba 0x28ca0d5c70d0d2a 0x10c37a83e70a02 0xd6433986950ea6) (w 0x124407e41c98e1a 0x6ac00681c881fb 0x6ac138824c8393 0x115431881170e1a)) (q (w 0x45e34a81ab0ce6 0x291c2c6808b0f01 0x298c3a980fd0e1a 0x1634012870d0d2a) (w 0x45c006811b07b6 0x940bc81ab0392 0x6ac339800d0ea6 0x19ca045c1c90e8a))) (q (q (w 0x1e040d58695081e 0x343a981c9013a 0x252c08d40fd8e66 0x72407e800d0322) (w 0x1a64a5877b00d2 0x8e411a85cb13d1 0x9c44808abd0346 0x2743c08b030dea)) (q (w 0x194452e870d00d2 0x19cc3b680970116 0x72400686950356 0x9642c88a3280d3) (w 0x10c3a2808b824e 0x1a5400687530dea 0x25e38680690ebe 0x201207ec0d50bb9))))))) (q (q (q (q (q (q (w 0x354004411781aa 0x46e06a8aa48013 0x1f02073c0d501cd 0x35405641a381aa) (w 0x30606a80c0815b 0x16d206ac0d50259 0x13341b4412d81fe 0x72618b84288357)) (q (w 0x28a040c081013d 0x81411840a383de 0x58633e81610332 0x824318822f1165) (w 0x666021870d04e2 0x9e452f849b0c59 0xc1c37887090cde 0xefa102c04301de))) (q (q (w 0x1ac06a42118d5e 0x188438586810e06 0xc8c05f821101ab 0x814272831d04b6) (w 0x15404f82dd0a7a 0x940cc84cf009e 0x81602182fb01de 0xcdc06ac4cf01a9)) (q (w 0xc7412d8323017e 0x13c02a82dd09ca 0x3bc0128199040a 0x5b400e804305f6) (w 0x5b4085831c82db 0x5b617d82dd009e 0x126a0ccc2090c49 0x1bcc338862f03ce)))) (q (q (q (w 0x10c0cc85b50336 0x1b84590865e8333 0x664102c70b0d02 0xa6c0eb80250052) (w 0xf5c00e84e51252 0x6fc0858059028a 0xb7402183d905f6 0x66629e85b480b3)) (q (w 0x18b2108c0dd0e11 0x9841048a770332 0x734337422581c2 0x37437841cd96ca) (w 0x27c0e6822501bb 0x7341908166839b 0x10c04f80250422 0x18a4057863482cf))) (q (q (w 0x2c0ef81e70306 0x2bc23880dc815f 0x2be021809f003a 0x58c057813707c5) (w 0x24244cd816707ea 0x42c0df80f300b2 0x74008800b028a 0xb741eb83d905f6)) (q (w 0x2be0ba859e80b3 0x4dc310833b01a9 0x1c0c36380f300ee 0x35602c870d05ba) (w 0x14f4388801b0e11 0x740fc85b50a6e 0x5d416e809f07ae 0x23a06ec0590e1a))))) (q (q (q (q (w 0x8bc0eb805f056e 0x26ec012806702c6 0x2c06e80d50226 0xb741ec82fb0022) (w 0x58c1178b0c80cf 0x75c1fa85f7031e 0x440058113004a 0x2440e181ac811f)) (q (w 0x14c02f82b700b6 0xb7403b822f031a 0x16e16e80f280a7 0x16d406d829b0081) (w 0x10c4268457003a 0x8cc4ea40419156 0x131c0af817d0462 0x10425484970a1e))) (q (q (w 0x2c029805b00a2 0x23c02c83db002e 0xf5c1ec82fb00ce 0xa1c201828705ba) (w 0xb741eb83d905f6 0x3cc03b80708017 0x16400581d70052 0xf6417d8067011e)) (q (w 0x902005c2dd07ae 0x16c03b81670536 0x2c1fa80bf03f2 0xb741ec83d705f6) (w 0xb743cd400b803a 0x1bd2020c00b009e 0x22ca028c25514ce 0x5b4008881d05fa)))) (q (q (q (w 0x862029c00b01de 0x14c05c843f14c2 0x3bc40e8041009e 0x14e005816d0022) (w 0xf6c06f801d00a1 0x7f402a84e50052 0xbf405c8391059e 0xb740278053063a)) (q (w 0x44077881d0082 0x1c2a028c00b02da 0x14dc36e862f0412 0x1440a2893b143e) (w 0x2e41c882cf03fa 0xc74021809f05fa 0x104014805309ca 0x13c0b6881d004a))) (q (q (w 0x44005805501de 0x27a005c01d05ba 0x29e42cf40418a76 0x26ec221829480a3) (w 0x15653c804280a7 0x16638182090c51 0x197a033c9b10c2d 0x16403382091362)) (q (w 0xa5411183230086 0x3bc02788b30052 0xb740088145020e 0x86c37a404f8016) (w 0x2c00e8041066e 0xa402180df009e 0x1c3412880ae80cf 0x13c005806700e3)))))) (q (q (q (q (q (w 0x10419b4067806a 0x16d2047c00b003a 0x2c00e808f04a2 0x126c318408f899e) (w 0x24638686f50ce6 0x1dc021820d011e 0x824316404f809e 0x2be293809e811f)) (q (w 0x13e033804f00b5 0x1e7c02dc4e90b69 0x440834067803a 0x13c077800b05ba) (w 0x13e27f85b48017 0x29e206ac43d07a1 0xfba06dc04305d6 0x2c0aa800b155a))) (q (q (w 0x10cc25640dd8f9e 0x41e3e585b481e7 0x2cda0a2c0b10b69 0x16d20b1c04303d2) (w 0x5743284167962e 0x4ac093811f0ebe 0x5b6386869506b2 0x3720bec8c50e15)) (q (w 0x636559818385b6 0x1a8a0d6c4191375 0x6fe176834d1552 0x6fc0d380570d29) (w 0x9d43044057835a 0x1b2a02bc41900ae 0x11a414f41ad83a6 0x272c0c985a30466)))) (q (q (q (w 0x83c15881888327 0x6fe24e89cb115e 0x1d4a025c5390095 0x272a0e1c727099a) (w 0x7d457b41cd847a 0x12740de835083a7 0x55e36a826902ae 0x75e38080eb0dc1)) (q (w 0x6020fec54f0b69 0x14c42da418185ae 0x86e31d875a841f 0x16d2112c7c90b69) (w 0x5bc14a422b84ea 0xc385416f822a 0x8e6266845a846b 0x2092120c4cd0105))) (q (q (w 0xddc167405780ae 0x96e1868710849b 0x16d2134cae51589 0x97c24e426b83de) (w 0x122c2d880ac84e3 0x98c24e81e103c6 0x9f617d854084f3 0x1ba212cc2590001)) (q (w 0xd9c110427f8b9e 0x10c04c883c8443 0x5243af40998b22 0xa0e21184c08503) (w 0x17c2144c2330a89 0x2c3c1cb400d801a 0x225c28b428d8ea2 0x2db42bf42958d02))))) (q (q (q (q (w 0x31c07680b2852f 0x86a059c3410406 0x2adc27a429f8332 0x1d8c13986f88547) (w 0xaae29983fb0eae 0x1c42158c52d0b6a 0x14dc04f42b3850a 0x201c40082b3056b)) (q (w 0xf2159c03d0562 0x1be201ec2b30e72 0x116433b42b388b6 0x10c1568b57009a) (w 0x129429983fb04c6 0x187a156c03d0566 0x13431f810d00ba 0x10c207865d0452))) (q (q (w 0xab404e86e10de6 0xad43c2405d807a 0x114c02e804316de 0x16d401e82ad013a) (w 0xf4156809d0f92 0x43629685a480bb 0xec08f82290c91 0x134313403b8e02)) (q (w 0x10c0d284eb1346 0x1f2438086e904c6 0x1d5c086809d0ea2 0x28202ec05d007a) (w 0xa455e410d838a 0x1904114865e838b 0xec3a042ad929a 0x17613a805c8077)))) (q (q (q (w 0x10a15bc52d04d5 0x103418c42b98b9a 0xe243ec82c10646 0x184a162c3ad06ce) (w 0x2912165c6eb14e6 0xb2c09a863f1512 0x27c1b386010cba 0x66c37942cb8df2)) (q (w 0xadc165809885a3 0xb5e09d87108597 0x1c0a16ec5910275 0x1b4416282dd055a) (w 0x4ec38542ad813e 0xb2c15682d6858b 0xab615b80990b22 0x4ea165c773134d))) (q (q (w 0x17437286fd0e4a 0x2ec27e81ac85af 0x2ee169801105be 0x2e414d847d085d) (w 0x2ec28882030882 0xb4c49886590bb2 0x1bcc4038742835b 0xab416b81ad0fe2)) (q (w 0x1e1429b82c485bb 0xbce0d2898885c7 0x1c44185c5370949 0x10c171819b05e6) (w 0x6b43f882dd013e 0x15b2156c2ad05ae 0x98c00e88230a3a 0x98c2b6882285af))))))))) (q (q (q (q (q (q (q (q (w 0xb5c3ab42dd8a3a 0x1d5c3a584450dd2 0xd2416e42d7813e 0x743ab82d705c7) (w 0x1ce42da42d78dd2 0xb5c0d687510336 0x1c0402e8727003a 0x8a413742ad855a)) (q (w 0x28a137c1c10c12 0x12f40f98a9708d2 0x35c1198243002a 0xbb40a180b5018e) (w 0x62c1a68aa90226 0x7bc18d85e7031e 0xd340898127085a 0x174137803500a6))) (q (q (w 0x1c0a051c52d055a 0x206a06bc09f07d2 0x75c06b842b07b6 0x27c089852d0146) (w 0x9bc029834d0076 0xc6a01dc2ad00ba 0x6b421680a39002 0x14c1a68113024e)) (q (w 0xab4137801d0076 0x1b7438540d780ba 0x35c3888537035a 0x27c021803b003a) (w 0xee02e82ad04de 0x1b9437c82390de9 0x10c51e818680bb 0x7640db81be81af)))) (q (q (q (w 0xcb40f488d9095a 0x1e42998b590d82 0x114c02184db00ea 0x1ccc28481ae830f) (w 0x14cc1234187830e 0x1ca43b1875f035b 0xcb406b4187830e 0x14b401d8186836f)) (q (w 0x75e1238788830f 0x62202ec03b00b9 0x97c12e88f90552 0xcc44c9827b1396) (w 0x1334360863503e2 0x13414586768313 0x62622987890312 0x14b40c485330455))) (q (q (w 0x1cdc0d3845a8313 0xec02e81890e66 0x16943ab405d830e 0x14b401d805d0386) (w 0x1bd40d382b280bb 0x12920c3c03b0dd2 0x4ec0c34189834e 0x69c15841f18556)) (q (w 0x7c601d81f10ea6 0x8f404881350ca1 0x2463c489d51156 0x2aa442681e50be1) (w 0x1a425280910696 0x69c15b406996b2 0x7c40c380690123 0x1d4a02ec03b00ba))))) (q (q (q (q (w 0xec0f7805d035e 0xec0b6405d8a5a 0x1bf202ec09100ba 0x5d42524069848e) (w 0x16d2048c6e10e02 0xec386852d02ea 0x1c3202ec05d07f6 0xec5a540918122)) (q (w 0xec58287330456 0x1be40db86ea830f 0x6fc50a41a78dca 0x68c29f41b7865a) (w 0x97c12e81b703da 0xde420e83dd077e 0x1d8c196859108a6 0xad43ba86c10e6e))) (q (q (w 0x233406b41a7834e 0x69c06bc7570e96 0x2c9c1e087ec834f 0x1bac196822b0086) (w 0x133425284cd034e 0x62437241bf834e 0xec06b81a7037e 0x61a06bc18700ba)) (q (w 0x1b920c3c8070292 0x61c2da41898292 0x2743e4803b0322 0x201a06bc05d01ae) (w 0xec0c3cb4b0292 0xc8c597841c8323 0xb4c32c85f10b8e 0x1e020d3c75f012e)))) (q (q (q (w 0x69e00e81a70e86 0x69a0dfc01d0601 0x7402e803b0602 0x12920d3c19101ae) (w 0x69c18086f501fe 0x35c00e805d0076 0x6fc3a940ff8322 0xec07f819101ae)) (q (w 0x3fe15a85b481af 0x1c040ba830b013d 0x35c38687110dc2 0x27411240d78076) (w 0x1bd440384cd02eb 0x17401d86e5126a 0x2004123419181ae 0x49c04e86090ebe))) (q (q (w 0x18940ae825a834f 0x9404f85371002 0x19942da8123024e 0xec0c88571034e) (w 0x5d20c8c0d700ba 0x6440e187410e72 0x5d606b805d0076 0x2743af8801035d)) (q (w 0x35c093805d0076 0x28a0c8c175003a 0x5d400e80d7024e 0xecc12d40a38322) (w 0x48c04f85370c4a 0x4b406b81750146 0x17401d801d0146 0xec048405d82ea)))))) (q (q (q (q (q (w 0x27c02e87110a6e 0xc941f583708077 0x9ac13a86e480bb 0x1b3c15f40a38a16) (w 0x78c0f0836d078e 0x1cdc28a826308e2 0x28c02184db0d52 0x137c248850b04d6)) (q (w 0x4b603c873681af 0x1be20bac56b00f1 0x142c37a86e5035a 0x13340db419181ae) (w 0x6b62b5802e834f 0x5d20dbcae30f11 0x35c02181b70a66 0x6b402141758322))) (q (q (w 0x35c0ba87330a12 0x46c21d40d78322 0x1e418485230ae6 0x1be437684530086) (w 0x27c539880709be 0x183c2a441758dd6 0xcb4593819183d2 0x1bd40d6c043099a)) (q (w 0x35c16986eb02ea 0x6d402f801e82eb 0x79c17088950c6a 0x5ec24e851103be) (w 0x11f44f6842f0c36 0x3a44ac84170172 0x16d200fc2d31262 0x98c26d801f04ca)))) (q (q (q (w 0x1e200fc0430aca 0x2a2c065405f8a6e 0x37c0738417018a 0x159402f40e785a6) (w 0x27c0ba801f0086 0x64200fc0d70076 0x64603a8789065a 0x27c02f863315d5)) (q (w 0xb4c0218a3d0322 0x17e00f817501ae 0xba0c8c271034d 0x1d7c02186331002) (w 0x7e0ba805f003e 0x75436b80e704ad 0xeb41318237093a 0x1cac35487370816))) (q (q (w 0x27c3928abf0086 0x1ca4372803b019e 0x8c200fc0d7003e 0x1efc01b80d916c2) (w 0xc640c686050536 0xbac16d834d005a 0x82431a402d8016 0x16bc32a405f8086)) (q (w 0xd3401683190772 0x7bc04f82db00be 0x1be457286f904c6 0x17e2d5818c805b) (w 0xf6c06c80290d4d 0x163c0c6405f80be 0x42407840cf81b2 0x2c04f83ad019e))))) (q (q (q (q (w 0x3c2067c2db048a 0x35e375826314b2 0x3640c6834d00b1 0x1bac131804301ae) (w 0xb6c0168245019e 0xb600f803b0016 0x743c481ef035d 0x1bd202cc02d003e)) (q (w 0x163c55940cf805e 0xeb4017800b001a 0x164299801d013e 0xec00f802d0086) (w 0x1642998043012a 0xcf400f801d005a 0x1bf200fc03b003e 0x14dc363856500f2))) (q (q (w 0x7c38886e1013e 0xeb40848aac805b 0x1c0c388809f0186 0x7c01d802d0016) (w 0xb60a48788803f 0x14cc37282410de9 0x1642b5858480b3 0x7bc5b5812c80b3)) (q (w 0x11f455b815881af 0x1912073c1f907e2 0x126c3318229039a 0x4261ad862303ce) (w 0x28c2b5807905ba 0x7c0f7804301ae 0x2dac0eb87368147 0x1660f780a300b2)))) (q (q (q (w 0x11f401484d302b1 0x28e0fc83f107ea 0x109c17d8323070d 0x136c051c0a301ea) (w 0x28a06bc6e5164e 0x109a051c4db00ea 0x28c39b810901ce 0x7c02c804301ae)) (q (w 0x11c06540a38076 0x11e16983f113a2 0x2954015815f14ad 0xb540bd81c713da) (w 0xb4c074894307fe 0x28c02389eb0057 0xb4c01d801f01d2 0x9140f5404780b2))) (q (q (w 0x7e408285d680b3 0x2ab402c81608147 0x240c3dc8017031a 0xb6c05180dd02f6) (w 0xa841a480e300b3 0x28c0c680dd0686 0xec00f804705b6 0x1b842b2826c808f)) (q (w 0x1c4404f85370d8e 0x10d206bc0470dfa 0x133c0b340e3899a 0x2fc386804305f6) (w 0x27c0c68ab90a6e 0x28c3e783d10d4a 0x1c4406b82db0016 0x7e01d801f008e))))))) (q (q (q (q (q (q (w 0x142c09388010455 0x632023c01f0c12 0xb6c1a6824501b2 0xa6c1a38318817f) (w 0x5c019858881af 0x3643dc80dd08ee 0x11c073c2db01ae 0x10240c781130076)) (q (w 0xd4a023c01f1376 0xf6c1fb80cb0796 0x73c27b41058812 0x62c39e8131150e) (w 0x42616989730066 0x4243af84cd03f9 0x41451084930d62 0x63c089803b0c12))) (q (q (w 0x20044dd8409126a 0xbac023801f024e 0x11e01d804705a6 0x4160898af100a5) (w 0x7bc43b82410255 0x4ae12086508213 0x702096c3f508a9 0x47c084812d0256)) (q (w 0x7bc0b783f5020a 0x164023803b003e 0xaa084c03b008e 0x5bc1fa81051442) (w 0x42401d801f008e 0x1c0c41e84488057 0xac388850b013e 0x214089803b01ce)))) (q (q (q (w 0x7c4dd818f0056 0x159402b85b4808f 0x14dc1fb80cb0682 0x10d2065c711013e) (w 0x15c388809f0a6e 0x1b8438180cb0926 0xec023802b010a 0x11c16982eb003e)) (q (w 0x1a438640478076 0x11c04283f5020a 0x1c4429b850b0076 0x16400f809f0056) (w 0x1bf202bc03b008e 0x1c4429b86e101c6 0xfd4082870d013e 0x7c0158085008e))) (q (q (w 0x124c35285930076 0xfd45108057026e 0x7c0158085008e 0x7bc2a8401f8076) (w 0x2b2015c01f1506 0x2a0c13540478346 0x7a40c84057803e 0x1cdc37c87630f12)) (q (w 0x30202cc0430d82 0x20a034c0e107da 0x66c3c2408383de 0x46c2fd84388197) (w 0x16441d482f7055e 0x98c28e86a7075a 0x1a6c04f823b0086 0x1da2065c0cb05a2))))) (q (q (q (q (w 0x15c42980cb0336 0x66c0414057803e 0x15e02b801f0dce 0x1c2c36384d5033d) (w 0x15e02b801f0e22 0x1be4070826100fd 0x194182407f9646 0x11f406c83f30172)) (q (w 0xc8c25782c109e2 0x77c0b287f5093e 0x1fc0ec86250cee 0x10c44380751346) (w 0x1e143b18b230df2 0x10c404f8a090e6e 0x179c5048b230b6a 0x20e01d801f00ae))) (q (q (w 0x106c0d180fd02ad 0x1f4403e40cb874a 0x18c12982c10066 0x81c0b586ad093e) (w 0x46c2d881390be6 0x213c056865507b6 0xc8c19480cb04f2 0x7840f1816500ba)) (q (w 0x189403f81d90cee 0x10c44389a300ea 0x1be4360877508a6 0x282439b87851646) (w 0x27c04185b51262 0x2c8c2f3803b00ae 0x16400f8a090ec6 0x19da02cc5e708a6)))) (q (q (q (w 0x1be4360877500d2 0x18e4a0824480bb 0x1eec312834d1551 0x18c06c84930c0a) (w 0x2c8c37c859100ba 0x1d0c218800b0f0a 0x2c8c01d8043110e 0x181202ec01f0f0a)) (q (w 0x18e00580e90cb2 0x164031805d0059 0x1be42f380570076 0x217c021402d8ec6) (w 0x102a02cc66901c2 0x27c29b801f1656 0xa5c00f82b9005a 0xb400f809f0a6e))) (q (q (w 0x192c0d2897480bb 0x14dc2cf40638086 0x66c03ec09f00d3 0x2d44317407f8de6) (w 0x66c02187fb0752 0xfb433884930c1a 0x66c131852307b6 0x2c00f807f00d2)) (q (w 0x172034c03b013e 0x1a4429802d00fa 0x1740168057003e 0x1a60598142805b) (w 0xb40c78409001e 0xec02e800b00ae 0x99c07f8710801f 0x7c38584d5005b)))))) (q (q (q (q (q (w 0x3d2007c00f0d8e 0x7c49f823f03f2 0x61c01d802b001e 0xae4016801f0042) (w 0x58c3c24021803e 0x14dc39288071696 0xb459584f8805b 0x941fa8105013e)) (q (w 0x84007803b0056 0x14dc123402d803e 0xb438886fd0e1a 0x941fa81051656) (w 0xec010809f0056 0x7aa010c00f003e 0x7c007803b127e 0x7bc2aa402b8042))) (q (q (w 0x8400f801d0056 0xac0c3859e805b 0xac00f884d0042 0x69443080e880af) (w 0x1b1c061870d00bb 0xac02b86e10e16 0xb4010800b003e 0xd2c554402b8076)) (q (w 0x167c29b86250c0a 0x2c1fa8493013e 0x124c0618123109a 0xac01a83f5020a) (w 0xec010800b005a 0x472007c00f003e 0x7e08981350fb6 0x86285800f009d)))) (q (q (q (w 0x84015c91f0085 0xeec3bf402d801e 0x1bc202bc00f0077 0x1d3a03ec00f0776) (w 0x3c04f8ac90776 0x101406d802100ae 0xb6010802d001e 0x8401683bb0eb5)) (q (w 0x8a4327402d801e 0xfd40c1407f8cde 0x15e02b80208107 0x141a056c07d0041) (w 0x157c16e40b387b6 0x52c0a6850481c3 0xf1c17881bd0972 0x157c27f847106da))) (q (q (w 0x98c28e849109be 0x8ec11b800f015a 0x15c056869b00ae 0x1dfc013878480af) (w 0x9e02b800f09fe 0x2b62af84ff0b05 0x840bf834901c1 0x3c02b8027015a)) (q (w 0x1e7c0104027805a 0x13a013c00f004e 0xeec013800f162e 0x9e00780270e12) (w 0x1092016c00f041d 0x13e0ca85230986 0x41a02bc73f0085 0x3863f880ad801e))))) (q (q (q (q (w 0x15c18982c1009d 0x1b9437886f90a9e 0x13e00e809f1272 0x17a4166800706d5) (w 0x104c17481170bc2 0xec41d38057152a 0x158437886ed0742 0x1e00e89390dca)) (q (w 0x4fc01482090c3d 0x27fa02bc10f0452 0x15c5758b010aee 0x1c54486f10086) (w 0x14c4016809f009e 0x9c1de800f0df2 0x1594056400781c2 0x15940834007800e))) (q (q (w 0x13e03e8006805b 0x15e2c884d900e5 0x3c003804f0086 0x1f61a6808e80e7) (w 0x6341ed8523013d 0x247c26c875b00fa 0x1cc01d82630086 0x1540078007009e)) (q (w 0xaa01dc007001e 0x2bca015c007001e 0x2ae4469899b156e 0x13c007802b05b6) (w 0x5fa015c03b00e6 0x3c015821901b6 0x3c3cf8073000e 0x3c3038007800e)))) (q (q (q (w 0x1c00787090776 0x3c42185b48057 0x1c3708565000e 0xb6c17c85ac8077) (w 0x2ab4061404f826e 0x13c085822f06c2 0x4dc00582db049e 0xee41f803a80ab)) (q (w 0x3c003802700aa 0x11e404f40558056 0x93c02787f880e7 0xec027c137060e) (w 0x1c013800f00aa 0x1e5c20840278056 0x3c0038843004e 0x86c1dd8020800f))) (q (q (w 0x1e52013c007001e 0xeec08f811900fe 0x3c01380210057 0xeec01e4021800e) (w 0x9e003800f0436 0xee513815d1681 0x9c01d802b0159 0x48c0078021004a)) (q (w 0x153a010c007023e 0x9e00380ad024e 0x940d8815d051d 0x47c05680270a16) (w 0x86a013c0070246 0x4143cf402b8776 0x9c015816f07ea 0x1e003800f0042)))))))) (q (q (q (q (q (q (q (w 0x1c007802d0dc1 0x3c00387090776 0xfc4328ac4800f 0x1b0c203400f833a) (w 0x3e003847b001e 0x6740e98125014d 0x22410980a68043 0xe4c0e281731082)) (q (w 0x2b1449d8233043e 0x1c01081ff01a2 0xb9c41d400f801e 0x4a007c007001e) (w 0x2ac3d6896b097a 0x11ec07c82d30a42 0x8602281ba8027 0xa245624027800e))) (q (q (w 0xd7411382c68057 0x9c562802b05fe 0x155a013c007001e 0x77c05382a70ade) (w 0x11ec0ce803f03a6 0xae0138007001e 0x9c015842303fd 0x1d4a007c007001e)) (q (w 0x9cc37a40278a8e 0x624399402b865a 0x1baa015c8cd0056 0x151c374402d8502) (w 0x9c46f80428077 0xb401580278076 0x3ec372402b801e 0x9c46682850077)))) (q (q (q (w 0x3e007802b005a 0x1c00780310289 0x7a407980ce801f 0x2ba013c6f5164e) (w 0xb6003802b8062 0x4f401ec2f51275 0x542022c3230c36 0x15649d802105ea)) (q (w 0x24b430f832f02c9 0x1f4022803e80fb 0x14a40218b27013e 0x1c018847b005a) (w 0x140c02140458dca 0x1b9416981ac80fb 0x1fc03e86f280ff 0x11437a803b005a))) (q (q (w 0x524399403b801e 0x2e417d852e808b 0xffc0bd81c713da 0x1b2c16a82e108e6) (w 0xb4c4b580e90992 0x1d402a883a80fb 0x3bc0c040558086 0x226196816480ff)) (q (w 0x78c0f0809b1579 0x1db4596826303b2 0x10c03a808900ea 0x1c018807d00aa) (w 0x3c01d802d013e 0x23e2bc80b88113 0xa1c172803d1075 0x22041ed83f3011e))))) (q (q (q (q (w 0xb4044804500fa 0xee00780070076 0x1acc33788490181 0xfb4337403d8eca) (w 0x1d94023403d807a 0x1c018805a808b 0x1cc37840478076 0x7d4546405b8062)) (q (w 0x1214039c4f50982 0xc8c29e83f701b2 0x9540b880448113 0x2af424e81a1030a) (w 0xf5406f808f84ae 0x1acc3b2841f0112 0x594197862d064a 0x226131853d00ea))) (q (q (w 0x26e06c84850545 0x1ebc03984a10991 0xf5c16a80b9090a 0x3141ce40738136) (w 0x32c02280090532 0x1de40d281d903c6 0x1acc3b280df00e6 0x18b419483250646)) (q (w 0x14f403a8165065e 0x2241b182fb011e 0xc944a58263007a 0x5943b286b3065a) (w 0x16c03a80310a7a 0x10c0188079013e 0x3c023803b000e 0x1cbc0cc809e8013)))) (q (q (q (w 0x1c018803b0012 0x7fc06c83f28013 0x77c314803f0b52 0x192c0d281d91346) (w 0x1d74394804300b2 0x18c3ae403b80fa 0x1bac01d875f00fa 0x1c007802d028e)) (q (w 0x13ec43140098012 0xddc2ac400f886e 0x5c054822c805b 0x34421e87b8802f) (w 0x10c23985cc8077 0x4cc05282ba807b 0xa6c06b88a911d6 0xb6c08980d901da))) (q (q (w 0x77c1ab4037806e 0x11e36e86f2808b 0x16616d800b01e1 0x6202dc8330b69) (w 0x724214810f1422 0x109c24283e28033 0x162031c3490526 0x2e202cc2db0146)) (q (w 0x56c00f4073890a 0x28cc3a9401f8226 0xf7c036407595c6 0x1c0c110870080f3) (w 0xb4039855c8113 0x136402b870880e7 0x1e603c868880af 0x19fa01bc0371559)))))) (q (q (q (q (q (w 0x23e49a86e10012 0x23a04dc3370de9 0x212047c6e509b6 0xbbc05c4085803e) (w 0x21ca008c01103b6 0xcc410040a3800e 0x1be0fd81ab00de 0x8a052c29b0171)) (q (w 0xf4a011c27d0216 0x2a6085836f062a 0x2ae0aa814f1141 0x2b610b85630dd1) (w 0x1a42060c30f0499 0x1c0218b0902d2 0x1a241ed81828187 0x65413186130d4e))) (q (q (w 0x19fc34088570d16 0x31600380c30d32 0x238419b82e30d29 0x19fc340801d10ae) (w 0x1c02180c30d32 0x11f402f8a228197 0x65448182630d4e 0x1a54065868b018a)) (q (w 0x10c42b88e1066e 0x1a0433f86990186 0x16d202fc007003a 0x135400e80c59012) (w 0x1c021805f0d26 0x7440481ae80bf 0x28c47640cb800e 0x26ec34580bf0d12)))) (q (q (q (w 0x17c340867f0812 0x32c34a80c310ae 0x2cc21540a3800e 0x32c34a80a30692) (w 0x19fc34c80c310ae 0x17c08980070d02 0x17c36e869280bf 0x1c00e88090086)) (q (w 0x1bc429c802e803b 0x10c00e80310dea 0x17e07b8708805f 0x28e3cf801d0062) (w 0x2d6a059c79f0b3d 0x28c02180b315c6 0xd3c00e402f805e 0x28e02186e10dea))) (q (q (w 0x4da059c6f10242 0x100c17e831d1602 0x30445480ed0052 0x341ff82030682) (w 0x10c00582db01ba 0x16d205fc01d000a 0x1e7c00e80310102 0xbc05980bf0183)) (q (w 0x28e29d80a2805f 0x2c00684cf015d 0x7400280310086 0x2fe12880908167) (w 0x10a051c0a3013d 0x1c4059804100ea 0x1c4051846f0146 0x54c26540718086))))) (q (q (q (q (w 0x132400886cb05be 0xb4c19e896b079e 0x74002802f00e2 0x18840e8865e805f) (w 0x4a4090833680e3 0xb6c02780dd001a 0x1401880430016 0x13e033802f003a)) (q (w 0xed2033c06b00e1 0x1e7c37087010102 0x6fc37a406b809e 0x304035804f0162) (w 0x14ec048404f809e 0x166041805880d7 0xbc00e8005017e 0x1402c4071809e))) (q (q (w 0x26c0214059803a 0x7404f853b0062 0x20c03a846e8107 0x27c021853b00e2) (w 0x274017804f00b2 0xbe017804f00b2 0xb2411785ff0171 0x34c05a8b0b0072)) (q (w 0x1419c8143018e 0x92c4dd84090226 0xdc0aa4039831e 0x102400282eb0016) (w 0x25201bc01d0072 0x14ec0188043024e 0x7404f803700d6 0x238c345404f805e)))) (q (q (q (w 0x10c29d804f0d2a 0xbc01b8741013e 0x4405d8142809f 0x13c169896b079e) (w 0x740028039006e 0x7c1614011805e 0x44027c085006f 0x21340804011805e)) (q (w 0x167a017c01d0022 0xcdc3524059909a 0xc400580e9001a 0x864021801d000a) (w 0x3a409085ec801b 0x1c6090870880d7 0x1d633f846f0d01 0x14005805d0d49))) (q (q (w 0x1c0412c809e80bb 0x1c0c017825100ba 0x74370870d0e16 0xbe0218011109a) (w 0x176008804100b1 0x242c2bd82c10b39 0xd0421882cf0a36 0x2c350820301d2)) (q (w 0x20e00e80050062 0x1bac04180ad013d 0x20e02e80110de6 0x2160aa81530579) (w 0x8bc18f80610149 0xbc0a480828123 0x256146875c8107 0x2c3a9808b013d))))))) (w 0x17c2045c6f50086 0x20c3af808b012e 0x1d400e8005005e 0x2f8086))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,535978389275099168),(1,282282671486287045049010348046),(2,16711803015),(3,2031647),(4,8265069147022619312159),(5,14698537099),(6,72544183289052571263484018),(7,535991583683076125),(8,16108052687),(9,75264524660127114785833074),(10,98967590600851),(11,8338860649461973041266),(12,132506251952158),(13,1121523315909451977),(14,2031823),(15,123708950945825),(16,1121528813870252146),(17,616566985978863336977417756786),(18,10469916705),(19,4868288373048882724277751124541487),(20,1278013),(21,16711049326),(22,136903493353586),(23,131956429414432),(24,2039931),(26,13892812833),(27,123708950192161),(28,9187537021078660046881),(29,75264524660127114852950131),(30,9187564043224971362415),(31,1121528813870252208),(32,974963),(33,46),(34,797199263834407016),(35,1053909390933311535),(36,123709018407069),(37,63229301416027),(38,15100780689),(39,15101190177),(40,1053968770534391855),(41,132500815093791),(42,41377110001514477641525852085900541983),(43,8486484119652015661088),(44,131957100503158),(45,1035941172181123102),(46,16107823219),(47,1035894992222928960),(48,936862535705043083),(49,9187564044875514732751),(51,68009714593625623587160079),(52,554663332081441029865205547041),(53,69521573542526687952953458),(54,9187028038443793342496),(55,34156213169738085487206417),(56,15436013632),(57,1121528812058116210),(58,131944549711902),(60,616560030522730813076858470430),(62,1121525515335458930),(63,986401031759044747),(64,1035947769049079840),(66,1098958582689349746),(68,67707889196797161346916383),(70,8264934056631018258465),(71,123159127212079),(72,8523350638984000815243),(73,9187564045425673248975),(74,4746638510282606659689710948188191),(76,981897975913775135),(78,1058472921126355058),(79,86),(80,66498963705985443386458250),(83,9187564043223227007144),(84,596753597936247367525700157587),(85,9187564043220945027206),(87,8188223598),(88,126458467901472),(91,66497856869814173953056908),(92,14228750536),(94,1080977166776803392),(98,136347630026782),(100,132506252378321),(102,9187564044874642219212),(104,1121528813870358643),(106,75264524642106669029474419),(114,8634004010904221769771),(116,124259511984242),(122,132506252443860),(124,1121525515335147634),(128,16711073902),(129,4543799557155107736773363735101585),(133,132505379938511),(134,544759510126079971256888819850),(135,132506252435616),(136,1121509564832284719),(138,10470228001),(142,10201727009),(144,974951),(148,616563661100777467167625453615),(151,136896916078695),(157,4353841464699632484383),(161,1008886590141939745),(167,91819019944070),(169,98416089710726),(170,124804368777350),(178,302090618624732396830691950606),(179,64878904459328),(182,16107044897),(187,98967590625448),(188,535978389274886173),(190,128647155802155),(197,1085494515131949201),(199,15033630753),(201,2292184661340684502093176129191966),(203,127008761061545),(206,1121528813870252205),(217,4243188036148857888799),(220,1053902789165694990),(228,132506251952285),(229,4501523527323087593514),(232,123708950945937),(238,8255332382),(252,123709890977992),(257,12013690994),(258,8633778855112444706863),(261,130304208887976),(262,131951059410991),(264,1035894990343503919),(266,981883686357368946),(268,15705358563),(269,126458870415393),(270,136904768463029),(273,1085491219147604110),(279,116562259992721),(282,4746366128414413941763607793754126),(292,71335294367430789385797746),(296,7986896960),(300,35969601854130631521599519),(308,9187564043215508561952),(310,549504031027224607),(315,136905372541043),(319,65890700357031791423864854),(321,9187564043222757023858),(328,9187564045424867795058),(329,123709756670152),(330,8265123191870233993246),(334,123705796829329),(335,8486511147300516716577),(354,70726514356488794414514207),(357,8634071641874446803142),(359,134154512908402),(361,129208120270962),(364,123709823811791),(371,15705333875),(373,129207784661199),(383,1121528813870227632),(385,1085496168627699853),(416,120410684416114),(431,1080981022584717456),(443,136905641074802),(475,7416419864085382987921),(481,9187564043226314293363),(497,1085496168627806416),(514,15436898419),(516,15033663521),(529,1121528813870293106),(554,123709823328401),(568,35738087718944),(569,1121528814138876018),(572,67077122220111),(579,16711590002),(608,1121528812594897041),(617,97311141625888),(624,1085496168627699915),(628,15436013683),(646,927825092632322126),(649,124255217016946),(658,851239157404917786),(660,1121528813870030962),(661,9187564043226247192749),(681,1121528814071357554),(691,517972787932512298),(714,75264524664630706292064288),(719,13892501614),(720,15436013598),(726,1035941727305842822),(730,8188248174),(742,128656685785135),(772,123159127375905),(782,130306826453197),(853,136904701452441),(883,128657893703713),(928,123159932780577),(969,131956832059503),(976,4058499894839557218321),(989,292766414526480401),(997,16644882551),(1021,292766964282286097),(1028,16643973150),(1029,131955220668446),(1041,8892393607393635164192),(1043,936862535235272838),(1049,126457662529566),(1050,1007646),(1052,62871780481794833929068586),(1056,16712081577),(1062,16108044399),(1064,1053965465556877359),(1067,129208119345182),(1088,616566985867583820107105132576),(1100,1121520016501768337),(1104,1121528813870399654),(1110,1080943079768596527),(1131,15101173920),(1147,8855364976076042657834),(1162,1121531012893655225),(1167,126457662529583),(1170,1035942277397692616),(1173,1121528814205984976),(1178,15032860705),(1189,131956831346800),(1204,16712106137),(1205,136904701657257),(1209,127008760782983),(1217,1044962122311254216),(1222,508965588342104111),(1232,129207784546474),(1233,355820107844632593),(1236,113259361722383),(1245,15033565217),(1246,1121528812259319953),(1248,131951865233435),(1254,64878568546363),(1259,113253993013263),(1310,131955220668463),(1313,1121528814205788361),(1332,136903225057464),(1340,128658296397871),(1342,4169446095851568455727),(1343,481918149437243418),(1344,35667112144807742734065689),(1348,10201022487),(1353,1085495067438088337),(1378,136905372786872),(1396,1022376496222134319),(1408,508942496047685664),(1413,7859141725703172726934),(1418,136905372786841),(1426,15704481822),(1430,1080992560945946667),(1459,83569393999930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x32041c02b0039 0x74002800b00d6 0x36008821900ba 0x3400880b100b1) (w 0x1ae0148b00801b 0xd04167837705b1 0x8c2045c01d0406 0x54c0a78017122a)) (q (w 0x7e40458155010a 0x7400d80050016 0x16400086e8802f 0x3400b809f0022) (w 0x19a000c02f00ba 0x164380800302f2 0x114c00880430e16 0x1740068017013e))) (q (q (w 0x2001c001005e 0x10c00181e908e2 0x22b40e886728037 0x16d43a9847102f2) (w 0x5c00080030036 0xc402e800d013e 0x10c008884d003a 0x60218075005e)) (q (w 0xe04f884d053d 0x360c7800b00d1 0x19422f82cb0141 0xedc05c822f0a26) (w 0x2d458582310206 0x440a18203018e 0x63c12589bb0226 0x740028001001a)))) (q (q (q (w 0x1dc0168090802f 0x63c12589bb002e 0x3ac292801d0002 0x174001800d0e82) (w 0xc402189350dce 0xd4008801d000a 0x401a801f0002 0x1a4c14a86948007)) (q (w 0x1740028409001a 0x19fc0088001003a 0xc34080370006 0x136402540018002) (w 0x10c17586f10dd2 0x6cc3a74003880a 0x98c2cf85390eb6 0xbac001805700be))) (q (q (w 0x101400e80310086 0xc53c81008007 0x16b2001c01d0086 0x36002834d00f6) (w 0x159c008c7bb0c59 0x6941a6800d0582 0xe2748002801b 0x7401880470085)) (q (w 0x29c10e80b6802f 0x3b4054819d0606 0x1c2c44083ed0ce2 0x5c04184d510a2) (w 0x25ac230814f01a2 0xec00582e71142 0x27c29d847b000a 0x7400080430006))))) (q (q (q (q (w 0x2a245b3827e8037 0x2a4a00fc09f0dd6 0x98c3fd862709a6 0x2c5400f80890276) (w 0xc04f853b08f6 0x6c00e80010086 0x135416287508007 0x4148801c8037)) (q (w 0xbe058859e803f 0x7c02186f109b2 0x7c01740358006 0x7c01a80570006) (w 0x8a01ac0030086 0x2c400b40238432 0x7401a80030046 0xd402840378002))) (q (q (w 0x8c01b80810086 0xc000801d006a 0x42c30e892a806b 0xd041678377019a) (w 0x1400580ab0406 0x5c26a8258806f 0x10c37986eb0dd2 0x5c00d859e802f)) (q (w 0x10c0018473006e 0x400e8035013e 0x11cc21180cc8037 0xd4000801d0006) (w 0x77c27088388077 0xec23d82ff067e 0x6c2c88095034a 0x27c2398037002e)))) (q (q (q (w 0x40218003006a 0xbac03c4003803a 0x19fc00e8031080a 0x5e001868b0d02) (w 0xc400b801f00f1 0x1a2c340867f003a 0x3441140178006 0x72c25780790016)) (q (w 0x1a0400e80010062 0x1a4c0d286910d16 0xc33f8043002e 0x2c01180788017) (w 0x740008031002e 0xc34586810cfe 0x2c13486808017 0x400e80030cfe))) (q (q (w 0xd2413b82928007 0x3604381f68017 0x7437884d9025d 0x1b40b340178086) (w 0xd24018842707b6 0x4001800b00ae 0x6e0218017003a 0x9dc00780490cdd)) (q (w 0x5c00d85390e9e 0x4001800b0692 0x34214400b803a 0xf8c17381970446) (w 0x14ac049803f09c2 0xd2400e800b08f6 0x209a005c0010006 0x290c27982a503e6)))))) (q (q (q (q (q (w 0x21042438215097a 0xd2400e8005003e 0x18c017400d8002 0x74021800d14f2) (w 0x8400580010006 0xc1a4801d0016 0x290c49240038002 0x72c2b384af0582)) (q (w 0x130400a81428017 0x1cc016855300c2 0xe437381a50016 0x63c12580050436) (w 0x2b144dd89bd069a 0xc40c789350496 0xc00e80010086 0x64a000c003009e))) (q (q (w 0x1a2c342832d03d2 0x27a001c0090d2a 0x275c003803102ca 0x1a0437e8703017a) (w 0xc0008043147a 0xe0008043147a 0x1600080e50dc9 0x2e021800700e9)) (q (w 0x43c9800d8202 0x187c1988026801f 0x1e4c37a86e50de2 0x83423880430002) (w 0x3c038858b009a 0x3a00ac0030086 0x3c038806b1296 0x2c92007c0150086)))) (q (q (q (w 0x1bca00ac1dd10ae 0x3200bc61f00de 0x360008043147a 0x1f404e401b8082) (w 0xa45808204803b 0x6c00e800d0b16 0xc007800b0086 0x23da00fc003009a)) (q (w 0x188a011c00102fa 0x5c00080050f42 0x8c0dc859108e2 0x400f820d1352) (w 0x6c00e800d0b22 0xc007800b0086 0x275c11a8700800b 0x3600086e10d02))) (q (q (w 0x29fc318804d1381 0x2cb43c082631346 0x3c001801b003a 0x1ccc37a870d0016) (w 0xe00080050086 0x19fc40588091399 0x1600386810002 0x43c9829f013d)) (q (w 0x2e00180050062 0x25a422a83911131 0x2c007c29d022a 0x2e00180050226) (w 0xd7c53488d70171 0x26ec08e842d0496 0xc00281130002 0x182426680ae802f))))) (q (q (q (q (w 0x4002816d0062 0x6a4086401b8006 0x25ac10581770492 0x1f416980f91342) (w 0x50a00ec1130002 0x10c43a080e900fe 0x4304898d14fa 0xc37389350812)) (q (w 0x11a4022808c803f 0x1824266898312e6 0xcc20480650002 0x2ba449a4023831e) (w 0xc0b686e70962 0x1b9c258801f0046 0xb405c8065003a 0x92c021801b0d56))) (q (q (w 0x5b4005818f0812 0x3c00b8003000a 0xc0028113002e 0x1c3e5805a8007) (w 0x1600388350002 0x5402184db0189 0x40038685000a 0x1e0008008800b)) (q (w 0x1c24090803104d9 0x448f80070dfa 0xc4108809e8013 0x448f81008017) (w 0x3d2007c0050086 0x13a429e8129005a 0x92c007809f0162 0x1402180090016)))) (q (q (q (w 0x40400240098006 0x27c29e8a808017 0x1bf438186410e12 0x10c48f8009000e) (w 0x134008400f8002 0x2c29e87090de2 0x10c000891f001e 0xd6c2134011813e)) (q (w 0x43c09480110282 0x14f43848003000a 0x448f800f0016 0x2c4004809f0086) (w 0x4021891f0016 0x142d081008013 0x2600480011066 0x10c12880010221))) (q (q (w 0x2c54286400f800a 0x1652008c0010006 0xf0c00880d50942 0x136c394888107b6) (w 0x3c00385cd0132 0x140008043011e 0x32008c0030012 0x114c00180010026)) (q (w 0x1c37e870300aa 0x40088043007a 0x1e00480050006 0x2c26d82690dc9) (w 0x10c007809f0a76 0xc00480050002 0x108c06480208017 0x2400280070016))))))) (q (q (q (w 0x9a400140078006 0x1a0433f80050012 0xac0024007800e 0x260008043123e) (w 0x240038b15031d 0x10a2005c0050006 0x1c089800b01a2 0x260018009000a)) (q (w 0xc4dd80530031 0x62c053400b8226 0x86a006c5290506 0x18240c7800d08f2) (w 0x2c00480250392 0xc40038113013e 0x18001000a 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h62 h91 h95 h97 h107 h108 h126 h143
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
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
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u91 Z1265 91),(R Z2380 u126 126),Z3816⟩,⟨(R Z374 u136 136),(R u34 (R u1 Z1668 1) 34),Z2681,(R (R Z3966 u79 79) u96 96)⟩,⟨Z710,(R u98 Z1948 98),Z2928,(R Z4069 u96 96)⟩,⟨(R u18 Z972 18),(R u34 Z2125 34),(R (R u62 Z3201 62) u190 190),Z4158⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1332 82),(R Z2459 u176 176),(R Z3903 u96 96)⟩,⟨(R u65 Z437 65),Z1791,Z2732,(R Z3986 u93 93)⟩,⟨Z784,(R (R Z2010 u111 111) u119 119),(R u62 Z2977 62),Z4097⟩,⟨Z1025,(R Z2195 u171 171),(R u63 Z3270 63),Z1025⟩⟩,⟨⟨Z194,(R Z1418 u27 27),(R Z2539 u97 97),(R Z3925 u96 96)⟩,⟨Z519,Z1852,Z2795,Z4013⟩,⟨(R (R Z824 u79 79) u96 96),Z2041,Z3071,(R Z4118 u107 107)⟩,⟨(R u18 Z1095 18),Z2284,Z3496,(R u18 Z1095 18)⟩⟩,⟨⟨Z277,Z1503,(R (R Z2641 u119 119) u123 123),Z3947⟩,⟨Z621,Z1898,Z2871,(R (R Z4050 u93 93) u96 96)⟩,⟨(R u82 Z907 82),Z2063,(R u63 (R u62 Z3126 62) 63),Z4138⟩,⟨Z1184,Z2333,Z3661,Z1184⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1290 18),(R u63 Z2390 63),Z3848⟩,⟨Z395,(R u98 Z1736 98),Z2693,(R Z3971 u79 79)⟩,⟨Z721,Z1961,Z2946,(R Z4073 u96 96)⟩,⟨(R u18 Z985 18),(R u34 Z2137 34),(R u63 Z3235 63),Z4163⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1375 91),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3909⟩,⟨(R u65 Z446 65),(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3993⟩,⟨Z789,Z2016,Z2995,Z4105⟩,⟨Z1059,Z2227,(R u63 Z3274 63),Z1059⟩⟩,⟨⟨(R u65 Z225 65),(R u91 Z1429 91),(R u34 (R u18 Z2561 18) 34),Z3930⟩,⟨(R u91 Z546 91),Z1874,(R u63 Z2808 63),(R Z4020 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2045,Z3091,(R Z4122 u107 107)⟩,⟨(R u82 Z1109 82),(R Z2302 u173 173),Z3521,(R u82 Z1109 82)⟩⟩,⟨⟨Z300,(R u62 Z1515 62),Z2647,Z3952⟩,⟨Z632,(R u34 Z1906 34),(R Z2884 u184 184),(R Z4055 u93 93)⟩,⟨(R u82 Z914 82),Z2077,(R u63 Z3136 63),Z4143⟩,⟨Z1191,(R u62 Z2341 62),Z3697,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1302 18),(R u63 Z2398 63),Z3866⟩,⟨Z402,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700,(R Z3975 u79 79)⟩,⟨Z739,(R Z1983 u167 167),(R (R Z2959 u123 123) u125 125),(R Z4077 u96 96)⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),(R u63 Z3241 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R Z164 u2 2),(R (R u91 Z1391 91) u123 123),Z2488,Z3914⟩,⟨(R u65 Z452 65),(R u34 Z1813 34),(R u62 Z2755 62),Z4000⟩,⟨Z794,Z2021,(R Z3017 u126 126),Z4109⟩,⟨Z1076,Z2231,Z3328,Z1076⟩⟩,⟨⟨(R u65 Z232 65),Z1456,(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨Z608,Z1881,(R u63 Z2817 63),(R Z4025 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2052,(R Z3096 u188 188),Z4128⟩,⟨(R u82 Z1121 82),(R (R Z2323 u111 111) u125 125),Z3585,(R u82 Z1121 82)⟩⟩,⟨⟨Z314,(R (R (R Z1550 u93 93) u96 96) u126 126),Z2656,Z3956⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 Z1922 34),(R Z2908 u119 119),(R Z4059 u93 93)⟩,⟨Z936,Z2100,(R u63 Z3140 63),Z4147⟩,⟨Z1202,Z2356,Z3769,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1322 82),Z2435,(R Z3897 u79 79)⟩,⟨(R u1 Z415 1),Z1764,(R Z2721 u181 181),(R Z3979 u79 79)⟩,⟨Z780,(R (R Z2005 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),Z4085⟩,⟨(R u82 Z1011 82),Z2178,(R u63 (R u62 Z3266 62) 63),(R u82 Z1011 82)⟩⟩,⟨⟨Z185,Z1411,Z2513,(R Z3919 u79 79)⟩,⟨Z497,(R u98 Z1837 98),Z2776,Z4009⟩,⟨Z814,Z2028,(R u63 Z3029 63),(R Z4114 u107 107)⟩,⟨(R u18 Z1087 18),Z2242,Z3489,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1473 u31 31) u157 157),(R Z2616 u179 179),Z3942⟩,⟨(R Z615 u108 108),Z1888,(R u63 Z2824 63),(R Z4029 u87 87)⟩,⟨(R u82 Z901 82),Z2056,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4134⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z2328 u111 111) u125 125),Z3635,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z333,(R (R Z1630 u31 31) u160 160),Z2671,(R Z3961 u79 79)⟩,⟨Z671,(R u98 Z1937 98),Z2912,(R Z4063 u93 93)⟩,⟨Z953,(R (R Z2116 u97 97) u107 107),(R u62 Z3196 62),Z4153⟩,⟨(R (R Z1232 u87 87) u96 96),Z2364,Z3794,(R (R Z1232 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1277 91),(R Z2381 u126 126),Z3820⟩,⟨(R Z378 u136 136),(R u34 (R u1 Z1669 1) 34),Z2682,(R Z3967 u79 79)⟩,⟨Z718,(R u98 Z1950 98),(R Z2933 u185 185),(R Z4070 u96 96)⟩,⟨(R u18 Z974 18),(R u34 Z2128 34),(R u63 Z3232 63),Z4159⟩⟩,⟨⟨(R u65 Z126 65),(R u95 (R u91 Z1368 91) 95),(R Z2460 u176 176),Z3906⟩,⟨(R u65 Z440 65),(R (R Z1794 u97 97) u107 107),Z2736,(R Z3987 u96 96)⟩,⟨Z785,Z2011,(R u62 Z2978 62),Z4099⟩,⟨Z1032,(R Z2196 u171 171),(R u63 Z3271 63),Z1032⟩⟩,⟨⟨(R u1 Z212 1),(R u91 Z1423 91),(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z525,Z1854,(R Z2800 u126 126),Z4014⟩,⟨(R (R Z826 u79 79) u96 96),Z2042,Z3075,(R Z4119 u107 107)⟩,⟨(R u82 Z1103 82),(R Z2297 u173 173),Z3498,(R u82 Z1103 82)⟩⟩,⟨⟨Z287,(R u62 Z1504 62),(R (R Z2642 u119 119) u123 123),Z3949⟩,⟨Z622,(R Z1900 u97 97),(R Z2880 u184 184),(R Z4051 u93 93)⟩,⟨(R u82 Z909 82),Z2064,(R u63 (R u62 Z3127 62) 63),Z4139⟩,⟨Z1187,(R u62 Z2335 62),Z3663,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u18 Z1293 18),(R u63 Z2392 63),Z3849⟩,⟨Z399,(R u98 Z1737 98),Z2696,(R Z3972 u79 79)⟩,⟨Z722,Z1970,Z2947,(R Z4074 u96 96)⟩,⟨(R u18 Z986 18),(R u98 Z2148 98),(R u63 Z3237 63),Z4165⟩⟩,⟨⟨(R u65 Z130 65),(R u95 (R u91 Z1378 91) 95),(R (R Z2485 u111 111) u128 128),Z3911⟩,⟨(R u65 Z447 65),(R u34 Z1803 34),(R Z2751 u125 125),(R Z3995 u107 107)⟩,⟨Z791,Z2017,Z3001,Z4106⟩,⟨(R (R Z1070 u87 87) u93 93),Z2228,Z3317,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z226 65),(R u91 Z1430 91),(R u98 (R u82 Z2577 82) 98),Z3931⟩,⟨(R (R Z560 u79 79) u107 107),Z1875,(R u63 Z2811 63),(R Z4022 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2046,(R Z3092 u188 188),Z4124⟩,⟨(R u82 Z1113 82),Z2307,Z3553,(R u82 Z1113 82)⟩⟩,⟨⟨Z308,(R u62 Z1516 62),Z2652,Z3953⟩,⟨Z634,(R u34 Z1910 34),Z2897,(R Z4056 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2089,(R u63 Z3137 63),Z4144⟩,⟨Z1192,(R u62 Z2343 62),Z3704,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1303 18),(R u63 Z2399 63),Z3868⟩,⟨Z403,Z1746,Z2703,(R Z3976 u79 79)⟩,⟨Z777,(R Z1984 u167 167),(R (R Z2960 u123 123) u125 125),Z4079⟩,⟨(R u82 Z1007 82),(R u98 Z2163 98),(R u63 Z3244 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z172,Z1394,Z2499,Z3915⟩,⟨Z455,(R u98 Z1826 98),Z2756,Z4005⟩,⟨Z795,Z2025,(R u63 Z3019 63),Z4110⟩,⟨(R u18 Z1077 18),Z2232,Z3357,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1469 u31 31) u157 157),Z2594,Z3937⟩,⟨Z612,Z1882,(R u63 Z2820 63),(R Z4026 u87 87)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2053,Z3112,Z4129⟩,⟨Z1126,(R Z2324 u111 111),Z3613,Z1126⟩⟩,⟨⟨Z317,Z1623,Z2664,Z3957⟩,⟨(R (R Z667 u79 79) u93 93),(R u34 Z1924 34),(R (R Z2909 u119 119) u128 128),(R Z4060 u93 93)⟩,⟨(R Z941 u27 27),Z2109,(R u62 Z3183 62),Z4148⟩,⟨Z1224,Z2357,Z3773,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1323 82),Z2446,Z3899⟩,⟨(R u1 Z423 1),Z1778,(R Z2722 u181 181),(R Z3981 u87 87)⟩,⟨Z781,(R Z2006 u111 111),Z2965,Z4091⟩,⟨(R u82 Z1012 82),(R Z2191 u171 171),(R u63 (R u62 Z3267 62) 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1412,Z2525,Z3921⟩,⟨Z498,(R u98 Z1838 98),Z2782,Z4010⟩,⟨Z816,Z2031,(R u63 Z3030 63),(R Z4115 u107 107)⟩,⟨(R u18 Z1088 18),Z2249,Z3491,(R u18 Z1088 18)⟩⟩,⟨⟨Z244,Z1500,(R Z2619 u179 179),(R Z3943 u87 87)⟩,⟨(R Z616 u108 108),Z1892,(R u63 Z2826 63),(R Z4030 u87 87)⟩,⟨(R u82 Z902 82),Z2057,(R (R Z3121 u108 108) u123 123),Z4135⟩,⟨(R (R Z1154 u31 31) u151 151),Z2329,Z3637,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z1631 u31 31) u160 160),Z2678,(R Z3962 u79 79)⟩,⟨(R Z694 u142 142),(R u98 Z1938 98),Z2916,(R Z4065 u96 96)⟩,⟨(R u91 Z963 91),Z2117,(R (R u62 Z3198 62) u190 190),Z4154⟩,⟨(R (R Z1233 u87 87) u96 96),Z2368,Z3799,(R (R Z1233 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1286 u93 93),(R u63 Z2385 63),Z3823⟩,⟨Z384,(R u34 (R Z1729 u2 2) 34),Z2690,(R Z3969 u79 79)⟩,⟨Z719,Z1955,(R Z2934 u185 185),(R Z4071 u96 96)⟩,⟨(R u18 Z981 18),(R u34 Z2131 34),(R u63 Z3233 63),Z4160⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1369 91),Z2476,(R Z3907 u107 107)⟩,⟨(R u65 Z441 65),(R (R Z1796 u97 97) u107 107),(R (R Z2747 u119 119) u125 125),(R Z3988 u96 96)⟩,⟨Z786,Z2013,Z2989,(R Z4103 u107 107)⟩,⟨Z1038,Z2224,(R u63 Z3272 63),Z1038⟩⟩,⟨⟨(R u1 Z213 1),(R u91 Z1424 91),(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨Z530,Z1866,(R Z2804 u126 126),(R (R Z4018 u87 87) u93 93)⟩,⟨Z830,Z2043,Z3079,(R Z4120 u107 107)⟩,⟨(R u82 Z1107 82),(R Z2299 u173 173),Z3500,(R u82 Z1107 82)⟩⟩,⟨⟨Z288,(R u62 Z1510 62),(R (R Z2645 u119 119) u123 123),(R Z3950 u107 107)⟩,⟨Z628,(R Z1901 u97 97),(R Z2881 u184 184),(R Z4053 u93 93)⟩,⟨(R u82 Z910 82),Z2065,(R u63 (R u62 Z3128 62) 63),Z4141⟩,⟨Z1189,(R u62 Z2337 62),Z3665,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1297 18),(R u63 Z2394 63),Z3854⟩,⟨Z400,(R u98 Z1739 98),Z2697,(R Z3973 u79 79)⟩,⟨Z723,(R Z1979 u167 167),Z2948,(R Z4075 u96 96)⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),(R u63 Z3238 63),(R u82 Z997 82)⟩⟩,⟨⟨Z139,(R u95 (R u91 Z1379 91) 95),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3912⟩,⟨(R u65 Z449 65),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),(R Z3996 u107 107)⟩,⟨Z792,Z2019,Z3007,Z4107⟩,⟨(R (R Z1071 u87 87) u93 93),Z2229,Z3318,(R (R Z1071 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z227 65),Z1440,(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨Z565,Z1877,(R u63 Z2814 63),(R (R Z4023 u87 87) u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2047,(R Z3093 u188 188),Z4126⟩,⟨(R u82 Z1115 82),Z2309,Z3561,(R u82 Z1115 82)⟩⟩,⟨⟨Z309,(R (R (R Z1548 u93 93) u96 96) u126 126),Z2653,Z3954⟩,⟨Z651,(R u34 Z1916 34),(R (R Z2906 u119 119) u128 128),(R Z4057 u93 93)⟩,⟨Z917,Z2096,(R u63 Z3138 63),Z4145⟩,⟨Z1197,(R u62 Z2345 62),Z3730,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1306 18),(R u63 Z2401 63),Z3895⟩,⟨Z405,Z1751,Z2709,(R Z3977 u79 79)⟩,⟨Z778,Z1985,(R (R Z2961 u123 123) u125 125),(R Z4081 u107 107)⟩,⟨(R u82 Z1008 82),Z2172,(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u82 Z1008 82)⟩⟩,⟨⟨Z176,Z1406,Z2511,Z3916⟩,⟨Z486,(R u98 Z1828 98),(R u62 Z2767 62),Z4006⟩,⟨Z796,Z2026,(R u63 Z3023 63),Z4111⟩,⟨(R u18 Z1081 18),Z2233,Z3378,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1470 u31 31) u157 157),Z2603,Z3938⟩,⟨(R Z613 u108 108),Z1886,(R u63 Z2821 63),(R Z4027 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2054,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4130⟩,⟨Z1133,(R (R Z2325 u111 111) u125 125),Z3632,Z1133⟩⟩,⟨⟨Z320,(R (R Z1628 u31 31) u160 160),Z2665,Z3958⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),(R Z4061 u93 93)⟩,⟨(R u91 Z951 91),(R (R Z2112 u97 97) u107 107),(R u62 Z3185 62),Z4149⟩,⟨Z1227,Z2359,Z3774,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1325 82),(R Z2456 u176 176),(R Z3900 u87 87)⟩,⟨(R u1 Z424 1),Z1779,(R Z2724 u181 181),(R Z3982 u87 87)⟩,⟨Z782,(R (R Z2008 u111 111) u119 119),(R u62 Z2966 62),Z4093⟩,⟨Z1021,(R Z2192 u171 171),(R u63 (R u62 Z3268 62) 63),Z1021⟩⟩,⟨⟨(R Z190 u66 66),Z1413,(R Z2537 u97 97),(R Z3922 u87 87)⟩,⟨(R Z510 u66 66),(R u98 Z1841 98),Z2783,Z4011⟩,⟨Z818,Z2039,(R u63 Z3035 63),(R Z4116 u107 107)⟩,⟨(R u18 Z1089 18),Z2276,Z3493,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z272 u2 2),Z1501,Z2623,(R Z3945 u93 93)⟩,⟨(R Z617 u108 108),Z1893,Z2829,(R Z4031 u87 87)⟩,⟨(R u82 Z903 82),Z2059,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4136⟩,⟨(R (R Z1155 u31 31) u151 151),Z2331,Z3639,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R u34 (R u1 Z1663 1) 34),Z2679,(R (R Z3963 u79 79) u87 87)⟩,⟨(R Z695 u142 142),(R u98 Z1942 98),Z2918,(R Z4067 u96 96)⟩,⟨(R Z966 u87 87),(R u34 Z2119 34),(R (R u62 Z3199 62) u190 190),Z4155⟩,⟨Z1235,Z2370,Z3800,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1288,(R u63 Z2388 63),Z3847⟩,⟨Z387,(R u98 Z1735 98),Z2691,(R (R Z3970 u79 79) u107 107)⟩,⟨Z720,Z1958,(R Z2935 u185 185),(R Z4072 u96 96)⟩,⟨(R u18 Z983 18),(R u34 Z2132 34),(R u63 Z3234 63),Z4162⟩⟩,⟨⟨(R u65 Z128 65),(R u95 (R u91 Z1372 91) 95),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3908⟩,⟨(R u65 Z443 65),Z1799,(R (R Z2748 u119 119) u125 125),Z3991⟩,⟨Z787,Z2014,Z2994,Z4104⟩,⟨Z1048,Z2226,(R u63 Z3273 63),Z1048⟩⟩,⟨⟨(R u65 Z221 65),(R u91 Z1428 91),(R u34 (R u18 Z2560 18) 34),(R Z3929 u107 107)⟩,⟨(R u91 Z541 91),Z1867,(R Z2805 u126 126),(R (R Z4019 u87 87) u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2044,Z3087,(R Z4121 u107 107)⟩,⟨(R u82 Z1108 82),(R Z2300 u173 173),Z3517,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z295 u66 66),(R u62 Z1513 62),(R (R Z2646 u119 119) u123 123),Z3951⟩,⟨Z630,(R Z1903 u97 97),(R Z2883 u184 184),(R (R Z4054 u93 93) u107 107)⟩,⟨(R u82 Z912 82),Z2076,(R u63 Z3135 63),Z4142⟩,⟨Z1190,(R u62 Z2339 62),Z3670,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1299 18),(R u63 Z2396 63),Z3857⟩,⟨Z401,(R u98 Z1740 98),Z2699,(R Z3974 u79 79)⟩,⟨Z726,(R Z1982 u167 167),Z2958,(R Z4076 u96 96)⟩,⟨(R u82 Z998 82),(R u98 Z2152 98),(R u63 Z3239 63),(R u82 Z998 82)⟩⟩,⟨⟨Z146,(R u95 (R u91 Z1384 91) 95),(R (R Z2487 u108 108) u128 128),Z3913⟩,⟨(R u65 Z450 65),(R u34 Z1811 34),Z2753,Z3998⟩,⟨Z793,Z2020,(R Z3016 u126 126),Z4108⟩,⟨(R (R Z1075 u87 87) u93 93),Z2230,Z3327,(R (R Z1075 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z231 65),Z1453,(R u98 (R u82 Z2586 82) 98),Z3934⟩,⟨(R Z586 u140 140),Z1880,(R u63 Z2815 63),(R Z4024 u87 87)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2051,(R Z3094 u188 188),Z4127⟩,⟨(R u82 Z1120 82),Z2320,Z3582,(R u82 Z1120 82)⟩⟩,⟨⟨Z310,(R (R (R Z1549 u93 93) u96 96) u126 126),Z2655,Z3955⟩,⟨Z653,(R u34 Z1918 34),(R (R Z2907 u119 119) u128 128),(R Z4058 u93 93)⟩,⟨Z924,Z2097,(R u63 Z3139 63),Z4146⟩,⟨Z1200,(R u62 Z2349 62),Z3756,Z1200⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1316 82),(R u63 Z2402 63),Z3896⟩,⟨Z406,Z1763,Z2710,(R Z3978 u79 79)⟩,⟨Z779,Z1991,(R Z2962 u123 123),Z4083⟩,⟨(R u82 Z1009 82),Z2173,(R u63 (R u62 Z3265 62) 63),(R u82 Z1009 82)⟩⟩,⟨⟨Z184,Z1407,Z2512,Z3918⟩,⟨Z491,(R u98 Z1829 98),(R u62 Z2768 62),Z4008⟩,⟨Z797,Z2027,(R u63 Z3024 63),Z4112⟩,⟨(R u18 Z1083 18),Z2240,Z3488,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1471 u31 31) u157 157),(R Z2615 u179 179),(R Z3940 u79 79)⟩,⟨(R Z614 u108 108),Z1887,(R u63 Z2823 63),(R Z4028 u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2055,(R (R Z3119 u123 123) u128 128),Z4131⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2326 u111 111) u125 125),Z3633,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z330,(R (R Z1629 u31 31) u160 160),Z2670,Z3959⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z1936 98),(R Z2911 u128 128),(R Z4062 u93 93)⟩,⟨(R u91 Z952 91),(R (R Z2114 u97 97) u107 107),(R u62 Z3186 62),Z4150⟩,⟨(R (R Z1229 u87 87) u96 96),Z2362,Z3793,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1329 82),(R Z2458 u176 176),(R Z3902 u93 93)⟩,⟨(R u1 Z426 1),Z1782,(R Z2726 u181 181),(R Z3985 u93 93)⟩,⟨Z783,(R (R Z2009 u111 111) u119 119),(R u62 Z2971 62),Z4095⟩,⟨Z1023,(R Z2193 u171 171),(R u63 Z3269 63),Z1023⟩⟩,⟨⟨(R Z191 u66 66),(R Z1415 u27 27),(R Z2538 u97 97),(R Z3924 u93 93)⟩,⟨Z512,(R Z1850 u108 108),Z2789,Z4012⟩,⟨Z821,Z2040,(R Z3042 u27 27),(R Z4117 u107 107)⟩,⟨(R u18 Z1094 18),Z2282,Z3495,(R u18 Z1094 18)⟩⟩,⟨⟨Z275,Z1502,Z2636,(R Z3946 u96 96)⟩,⟨Z618,Z1894,Z2859,(R Z4032 u87 87)⟩,⟨(R u82 Z906 82),Z2060,(R u63 (R u62 Z3125 62) 63),Z4137⟩,⟨Z1182,(R u62 Z2332 62),Z3641,Z1182⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1666 1) 34),Z2680,(R (R Z3965 u79 79) u93 93)⟩,⟨Z698,(R u98 Z1943 98),Z2922,(R (R Z4068 u96 96) u107 107)⟩,⟨(R u18 Z971 18),(R u34 Z2122 34),(R (R u62 Z3200 62) u190 190),Z4156⟩,⟨(R Z1259 u27 27),(R Z2376 u126 126),Z3813,(R Z1259 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
