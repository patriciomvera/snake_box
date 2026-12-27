import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2400953 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126458870415456) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349415) (lf 114912858284177) (lf 8658067569)) (node (lf 43433863553039) (lf 16443220149) (lf 53332287332377) (lf 126453501706256)) (node (lf 118207768879251) (lf 106115557138589) (lf 123709823844560) (lf 11678277678)) (node (lf 1482915) (lf 14564270279) (lf 132507057660081) (lf 14362001466))) (node (node (node (lf 11208302727) (lf 1015909) (lf 11208302727) (lf 11208302727)) (lf 96218677297294) (lf 14430150867) (lf 3178773)) (node (lf 1187857) (lf 101167352135830) (lf 136903762026649) (lf 113259898847256)) (node (lf 12416393367) (lf 35738222010417) (lf 127558852821190) (lf 1335397)) (node (lf 127005875314855) (lf 13893197963) (lf 68727329415221) (lf 15369502784))) (node (node (node (lf 1138699) (lf 16644014200) (lf 1138699) (lf 1138699)) (lf 132503030849709) (lf 14832803989) (lf 3260741)) (node (lf 5570256915) (lf 101717107974297) (lf 1663131) (lf 105563585773596)) (node (lf 8117414155484147122316) (lf 1728707) (lf 136904835915945) (lf 11677491246)) (node (lf 12416524455) (lf 1695823) (lf 2039929) (lf 15436636262))) (node (node (lf 86321394720907) (lf 8855301943827363070096) (lf 119311441748167) (lf 3342711)) (node (lf 99516339658901) (lf 9150449853405299277976) (lf 6510338135) (lf 12214255646)) (node (lf 105563586494608) (lf 127007486189767) (lf 132507057627309) (lf 13087719478)) (node (lf 94569476931722) (lf 113813011087502) (lf 576529479565672540) (lf 13825294414)))) (node (node (node (node (lf 1597575) (lf 136354475212896) (lf 1597575) (lf 1597575)) (lf 4058562945784431853606) (lf 132506252353741) (lf 8658034785)) (node (lf 43432789794823) (lf 31339772796951) (lf 103972048106303450790821912) (lf 136349106503696)) (node (lf 118209782145171) (lf 103915929829532) (lf 860261) (lf 1335354)) (node (lf 1482925) (lf 15638077641) (lf 132506990543024) (lf 15435874362))) (node (node (node (lf 13355835527) (lf 15435972710) (lf 13355835527) (lf 13355835527)) (lf 26941189333009) (lf 963886882651390098) (lf 3260709)) (node (lf 9731956873) (lf 1515577) (lf 136903761928345) (lf 126454038577176)) (node (lf 7969822186296669536392) (lf 576496490592534576) (lf 127008761233574) (lf 1335402)) (node (lf 127005875298439) (lf 6241787981) (lf 134705476960436) (lf 12885835840))) (node (node (lf 5033517067) (lf 106114751783057) (lf 48934106587207) (lf 3244363)) (node (lf 10403111059) (lf 136902151184567) (lf 53332555767837) (lf 117658213859356)) (node (lf 423372451913875470) (lf 1679555) (lf 8855486620552901755048) (lf 123156980039726)) (node (lf 15637815465) (lf 4058707078566841499718) (lf 4722911483303528562776) (lf 16107724912))) (node (node (lf 112711552835723) (lf 100067639189666) (lf 118761685926086) (lf 85771570872336)) (node (lf 1237015) (lf 279256166205571098) (lf 6376054815) (lf 1597470)) (node (lf 123158188458128) (lf 127008023109831) (lf 7584211047) (lf 12214640694)) (node (lf 11879686315) (lf 62128917192783) (lf 1056887) (lf 13825441870)))) (node (node (node (node (lf 1335443) (lf 868453) (lf 1335443) (lf 1335443)) (lf 97318524510375) (lf 123709085524113) (lf 8657838145)) (node (lf 96216999387271) (lf 4353710855362368126998) (lf 123709622509769) (lf 10200834072)) (node (lf 963870386017198226) (lf 4362592287) (lf 2007269) (lf 1335363)) (node (lf 1368103) (lf 15638012041) (lf 65428660183091) (lf 16643981370))) (node (node (node (lf 7305658333200028598407) (lf 933994) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605713) (lf 14564368595) (lf 3326247)) (node (lf 14026940559) (lf 66524816023607) (lf 9150593986187708924056) (lf 136349643374616)) (node (lf 32437673615379) (lf 106115490054320) (lf 62129454243881) (lf 1335410)) (node (lf 8486322024707295297670) (lf 15906480331) (lf 8121147447) (lf 13826023502))) (node (node (lf 10403045515) (lf 132504104607917) (lf 52232641470487) (lf 3342675)) (node (lf 14161240211) (lf 106115288703129) (lf 15101305045) (lf 10469851164)) (node (lf 15100780697) (lf 1876169) (lf 495455339820105770) (lf 11677810734)) (node (lf 8560118009301034123400) (lf 114912858300615) (lf 136904835801273) (lf 16644595832))) (node (node (lf 774704907479523466) (lf 7852171315) (lf 118211594469526) (lf 100065222246416)) (node (lf 47830836387863) (lf 35738222026797) (lf 576514084926357592) (lf 827422)) (node (lf 811043) (lf 7896134315035445444742) (lf 7449960527) (lf 131953610063926)) (node (lf 12685025453) (lf 62128917192777) (lf 974959) (lf 126458199326806)))) (node (node (node (node (lf 1543626759) (lf 933989) (lf 1543626759) (lf 1543626759)) (lf 792729753094504590) (lf 8855378520966094717072) (lf 3326211)) (node (lf 113811198697607) (lf 101717107859607) (lf 119311441666201) (lf 10201022488)) (node (lf 48929945346057) (lf 4228309039) (lf 4353927054535982596134) (lf 14362001443)) (node (lf 88859811120682653817520134) (lf 12175202411205714526218) (lf 531487984525656114) (lf 113262583201856))) (node (node (node (lf 92919001391241) (lf 136355548954736) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 14832836821) (lf 3277117)) (node (lf 14027202705) (lf 35737953443865) (lf 1810635) (lf 10940022812)) (node (lf 85772310036618) (lf 680003) (lf 136905372803303) (lf 1335420)) (node (lf 7046766631) (lf 14027432077) (lf 7986798679) (lf 15033983072))) (node (node (lf 13624369291) (lf 132503030800529) (lf 4353854988144777773078) (lf 3309929)) (node (lf 10182981059645553156114) (lf 136902151184553) (lf 14832738461) (lf 10469998620)) (node (lf 12953264273) (lf 1026937276964864194) (lf 68727060930667) (lf 11677958190)) (node (lf 58827831861259) (lf 114363102478534) (lf 1121530463204868280) (lf 123159127523406))) (node (node (lf 25839664226315) (lf 12148170901) (lf 66526963769431) (lf 113259361976336)) (node (lf 30238650327047) (lf 68723839311925) (lf 123709890961617) (lf 16107044894)) (node (lf 1859747) (lf 7047028807) (lf 7449731119) (lf 12885426234)) (node (lf 15906349229) (lf 132505178595533) (lf 909375) (lf 136353804124246))))) (node (node (node (node (node (lf 1138823) (lf 15033253984) (lf 1138823) (lf 1138823)) (lf 26941189349391) (lf 132506252353743) (lf 8658067553)) (node (lf 25840603750411) (lf 16443154581) (lf 66526963769417) (lf 9664544784)) (node (lf 100615582834823) (lf 106115557073053) (lf 63229100089443) (lf 12214255651)) (node (lf 1417385) (lf 15638012103) (lf 132506789224625) (lf 15033172026))) (node (node (node (lf 13355786375) (lf 1876092) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 118211795902611) (lf 3178789)) (node (lf 360314359609671692) (lf 828762948696850582) (lf 136904298930377) (lf 117657945423896)) (node (lf 14563877015) (lf 4722659250934311747632) (lf 127558852821158) (lf 15435874339)) (node (lf 100617059360903) (lf 927853687049044106) (lf 68727597867093) (lf 126456722931776))) (node (node (lf 5033287691) (lf 106114751783081) (lf 16443416725) (lf 3293509)) (node (lf 5570453523) (lf 136901614297269) (lf 120960373571738) (lf 10469531676)) (node (lf 52228882915351) (lf 1859779) (lf 136905372803273) (lf 13087653934)) (node (lf 11342766217) (lf 44535523139655) (lf 66528440393785) (lf 868419))) (node (node (lf 95117487743115) (lf 1466419) (lf 119311441748119) (lf 3187075)) (node (lf 117110136316053) (lf 33539064422427) (lf 6510338127) (lf 475166)) (node (lf 123155772539024) (lf 113812943986823) (lf 131957302001836) (lf 113261912113206)) (node (lf 1417261) (lf 1712209) (lf 576529479565672508) (lf 131955220676686)))) (node (node (node (node (lf 1204363) (lf 15033401440) (lf 1204363) (lf 1204363)) (lf 4058562945784431853582) (lf 123709085556881) (lf 8658034753)) (node (lf 43433863667727) (lf 31339772698647) (lf 123709622509781) (lf 9664692240)) (node (lf 118209782145159) (lf 4362592315) (lf 1876195) (lf 12885426211)) (node (lf 1876141) (lf 14027399305) (lf 132506722107568) (lf 868410))) (node (node (node (lf 11208417415) (lf 136354877866086) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 1744981) (lf 3309861)) (node (lf 97316511015049) (lf 35737953558581) (lf 9150593986187843240136) (lf 10201415704)) (node (lf 1269787) (lf 12953559225) (lf 1908841) (lf 16107044899)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 8121147507) (lf 136352327729216))) (node (node (lf 9597722763) (lf 132504104607919) (lf 52232775721031) (lf 3342667)) (node (lf 12013723795) (lf 101717107875993) (lf 68725987057741) (lf 123155772080156)) (node (lf 423372451913842702) (lf 1745091) (lf 9150634525732254580904) (lf 11677769774)) (node (lf 12416524425) (lf 4058707078566841499662) (lf 4722911483303528562744) (lf 933955))) (node (node (lf 95118293082253) (lf 98968060313746) (lf 972895731106496662) (lf 9663922192)) (node (lf 17044108140563) (lf 279255615845777434) (lf 6375989279) (lf 13825064990)) (node (lf 1335331) (lf 118211393151111) (lf 7584211023) (lf 15369420854)) (node (lf 12684992683) (lf 53331750412305) (lf 1056879) (lf 123159664394326)))) (node (node (node (node (lf 1597587) (lf 1876074) (lf 1597587) (lf 1597587)) (lf 97318524510351) (lf 132505178546321) (lf 3162371)) (node (lf 113809185431687) (lf 4353710855362368028694) (lf 136904298930391) (lf 10939990040)) (node (lf 963870386017198214) (lf 4228341815) (lf 1892455) (lf 1597603)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 531488535422451794) (lf 1015866))) (node (node (node (lf 9740205152083120300038) (lf 16643981418) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 62126769446957) (lf 14832804051) (lf 3244331)) (node (lf 11879456909) (lf 66524279136281) (lf 14832787659) (lf 10201563160)) (node (lf 32437673615371) (lf 1597507) (lf 66527500755017) (lf 16643981347)) (node (lf 3288670247) (lf 13758980237) (lf 7986896999) (lf 14362001475))) (node (node (lf 11476787339) (lf 132503030833297) (lf 65426780905495) (lf 3277145)) (node (lf 14161436819) (lf 136902151184565) (lf 15101305037) (lf 131951865233436)) (node (lf 12953297041) (lf 1745101) (lf 495455339819909162) (lf 131953073193006)) (node (lf 1400875) (lf 114912858300559) (lf 136905574121688) (lf 1015875))) (node (node (lf 918828892453732493) (lf 4094107701) (lf 1777753) (lf 9664151568)) (node (lf 47832447000599) (lf 35738222026781) (lf 576514084926357584) (lf 1875998)) (node (lf 1368227) (lf 8486430125394151096454) (lf 7449960495) (lf 12214747190)) (node (lf 11879686285) (lf 53331750363153) (lf 974943) (lf 14362165334)))) (node (node (node (node (lf 2617368583) (lf 1876082) (lf 2617368583) (lf 2617368583)) (lf 96768768688294) (lf 8855446076609772716176) (lf 3350935)) (node (lf 783705509597364358) (lf 100617327796375) (lf 136903762043033) (lf 105563317338136)) (node (lf 396330512580509704) (lf 4228309023) (lf 4353927054535982366758) (lf 14362632278)) (node (lf 100617059377319) (lf 13893214411) (lf 2007157) (lf 117660629778496))) (node (node (node (lf 756688309946753158) (lf 16107143280) (lf 756688309946753158) (lf 756688309946753158)) (lf 91882494582086001678942224) (lf 16443449557) (lf 3350935)) (node (lf 7674638247921714299016) (lf 66524816023577) (lf 1810587) (lf 95667980976156)) (node (lf 414364153013288980) (lf 811075) (lf 132506789404873) (lf 100067235512366)) (node (lf 3825606697) (lf 15906611405) (lf 7986798647) (lf 1597541))) (node (node (lf 13624500363) (lf 132504104607889) (lf 4353827965996922093590) (lf 3342697)) (node (lf 86321931657363) (lf 136902151184537) (lf 123709890928797) (lf 286750)) (node (lf 15100747921) (lf 1630279) (lf 62129722712141) (lf 12214288438)) (node (lf 90068884478223274941366282) (lf 936862535504150670) (lf 136904768684216) (lf 13825253454))) (node (node (lf 17043571204103) (lf 16443154611) (lf 53332287348761) (lf 117657408552976)) (node (lf 47830836371463) (lf 68723839311917) (lf 15101305049) (lf 933918)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 1974385) (lf 548922)) (node (lf 15906218125) (lf 114912858316945) (lf 778303) (lf 14362312790))))) (node (node (node (node (node (lf 1204359) (lf 131956428636256) (lf 1204359) (lf 1204359)) (lf 61026184060943) (lf 123709085573265) (lf 8658067521)) (node (lf 43432789794827) (lf 9002857885867424759956) (lf 53332287234073) (lf 131951059927056)) (node (lf 118207768879239) (lf 105565801316508) (lf 125359560868002) (lf 12215148598)) (node (lf 1482921) (lf 13490512009) (lf 132506990739664) (lf 827450))) (node (node (node (lf 10134610055) (lf 15435907174) (lf 10134610055) (lf 10134610055)) (lf 35737416622125) (lf 14295916691) (lf 3195173)) (node (lf 360314359609671688) (lf 101167352037526) (lf 123709622395033) (lf 123155503644696)) (node (lf 12416393353) (lf 576496490592567352) (lf 1044962122311188646) (lf 15436374118)) (node (lf 127005875364007) (lf 1679437) (lf 68727597867061) (lf 12885770304))) (node (node (lf 2885902347) (lf 97318524493969) (lf 9003002018649834406036) (lf 3342661)) (node (lf 10134659219) (lf 106115288719529) (lf 1810525) (lf 13087506460)) (node (lf 279240221072211982) (lf 11953940565911115726914) (lf 136905372803241) (lf 113261375242286)) (node (lf 15637749927) (lf 44535523106831) (lf 66528440164409) (lf 1597546))) (node (node (lf 112709673787531) (lf 63225878470707) (lf 119311441649815) (lf 3219847)) (node (lf 117110136348821) (lf 279256166205636650) (lf 6510338079) (lf 12885426206)) (node (lf 123158188490904) (lf 127008023060679) (lf 130307430383788) (lf 117659958689846)) (node (lf 3288703019) (lf 53331750412365) (lf 576529479565541436) (lf 13825359950)))) (node (node (node (node (lf 1335435) (lf 15435874405) (lf 1335435) (lf 1335435)) (lf 4058562945784431820814) (lf 132505178579089) (lf 8657969249)) (node (lf 96216999387275) (lf 65424767508503) (lf 136903762043093) (lf 85772107743256)) (node (lf 819738705199775878) (lf 4362592311) (lf 1908965) (lf 12886237248)) (node (lf 1876149) (lf 15638143177) (lf 1085497268139327664) (lf 16107044922))) (node (node (node (lf 13355901063) (lf 15436054630) (lf 13355901063) (lf 13355901063)) (lf 62126769446959) (lf 6241820755) (lf 3326245)) (node (lf 114908697059465) (lf 35737953558569) (lf 8265118743802991411352) (lf 131951596797976)) (node (lf 17044376608779) (lf 12953559217) (lf 66528037642343) (lf 16107462768)) (node (lf 8486285992611741450374) (lf 14027432139) (lf 8121147495) (lf 12885917760))) (node (node (lf 11476770955) (lf 132503030849681) (lf 48934106488855) (lf 3162451)) (node (lf 14161207443) (lf 136901614297257) (lf 53332555702301) (lf 15369207836)) (node (lf 10537345169) (lf 1679561) (lf 9150666052578913616040) (lf 15369355310)) (node (lf 15637881001) (lf 4058707078566841466894) (lf 4722911483303528431672) (lf 1597554))) (node (node (lf 112710479126669) (lf 100067571941522) (lf 118761685926038) (lf 10939924496)) (node (lf 17044108140551) (lf 1548349) (lf 1843297) (lf 14362001438)) (node (lf 319523) (lf 127007486173319) (lf 7584210991) (lf 126456051843126)) (node (lf 11611234445) (lf 62127843434513) (lf 1056863) (lf 14362124374)))) (node (node (node (node (lf 873787397950750854) (lf 16107044965) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524477583) (lf 132506252353681) (lf 3187075)) (node (lf 113811198713999) (lf 4353710854812276670486) (lf 123709622509721) (lf 95667712540696)) (node (lf 963870385950048390) (lf 4228341807) (lf 65427854647335) (lf 13825064995)) (node (lf 56628540203047) (lf 1663051) (lf 531488535422451762) (lf 12885450816))) (node (node (node (lf 9740205152083657170950) (lf 1015914) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35737416572945) (lf 16443416787) (lf 3211569)) (node (lf 114910844559501) (lf 35737953542169) (lf 1810643) (lf 10469228572)) (node (lf 10537361555) (lf 581699) (lf 108807456308923179341512744) (lf 16644333688)) (node (lf 3825541159) (lf 14832771277) (lf 7986896983) (lf 14362894422))) (node (node (lf 13624270987) (lf 106114751733905) (lf 4353854988144777773126) (lf 3318163)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 15101304989) (lf 10469916700)) (node (lf 15100780689) (lf 1876173) (lf 495454789460115498) (lf 11677876270)) (node (lf 58827831877675) (lf 114912858267791) (lf 136905574121656) (lf 1597564))) (node (node (lf 1171471) (lf 12416622771) (lf 53332287348821) (lf 105562780467216)) (node (lf 30238650327059) (lf 68723839311931) (lf 576514084926324816) (lf 15435874334)) (node (lf 1400995) (lf 8486466154191170060422) (lf 7449927759) (lf 136351656640566)) (node (lf 15906250925) (lf 62128917192721) (lf 974911) (lf 131955757547606)))) (node (node (node (node (lf 2617434119) (lf 16643981413) (lf 2617434119) (lf 2617434119)) (lf 96768768688270) (lf 1728595) (lf 3178761)) (node (lf 927820697673220230) (lf 828762948696850582) (lf 136904298930389) (lf 10201096216)) (node (lf 396347555212083220) (lf 4228243487) (lf 4353927053985891008550) (lf 15033172003)) (node (lf 127005338443943) (lf 113813212455051) (lf 68727597867123) (lf 123158187999296))) (node (node (node (lf 900812294115631238) (lf 16643981426) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751783085) (lf 14564368533) (lf 3178821)) (node (lf 1812111379) (lf 94300641405253634983526424) (lf 1728715) (lf 100066027552796)) (node (lf 10537361549) (lf 1630403) (lf 132506789404841) (lf 11677417518)) (node (lf 7046897705) (lf 15906480269) (lf 7986667575) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 7084346957107568115856) (lf 4353854988144777674774) (lf 3285391)) (node (lf 117108257235091) (lf 7084382990303170461848) (lf 123709890863261) (lf 1335326)) (node (lf 15101075609) (lf 56630687948871) (lf 62129722712109) (lf 105565330604086)) (node (lf 96218878664843) (lf 114363102478478) (lf 68727329366109) (lf 15369617486))) (node (node (lf 25840603766799) (lf 12685090997) (lf 66526426882073) (lf 123154966773776)) (node (lf 47832447049751) (lf 68723839311901) (lf 15101305041) (lf 16643981342)) (node (lf 1384611) (lf 5973286921) (lf 132507057856721) (lf 1597498)) (node (lf 8707709976289488486540) (lf 123709085573321) (lf 576525630872207422) (lf 15033213024))))) (node (node (node (node (node (lf 1335431) (lf 15033319520) (lf 1335431) (lf 1335431)) (lf 61026049777679) (lf 132505178595473) (lf 8658034801)) (node (lf 25840603750407) (lf 1499191) (lf 66526963769369) (lf 9664610320)) (node (lf 118209782161559) (lf 105565801250972) (lf 827491) (lf 475171)) (node (lf 1876137) (lf 14564335817) (lf 132506990739632) (lf 1876026))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 14430134419) (lf 3227941)) (node (lf 9731956877) (lf 100617260679318) (lf 136904298930329) (lf 15369175064)) (node (lf 14564139161) (lf 576496490592567344) (lf 127558852591782) (lf 868387)) (node (lf 127005338427527) (lf 6241755211) (lf 136905641074869) (lf 131954281152576))) (node (node (lf 5033385995) (lf 132503030849705) (lf 1761367) (lf 3162443)) (node (lf 12013707411) (lf 106115288719513) (lf 68725987057749) (lf 113260167282716)) (node (lf 423372451913875478) (lf 1646787) (lf 136904835670185) (lf 117659421818926)) (node (lf 12416589993) (lf 61028331806735) (lf 66528305946681) (lf 16107044931))) (node (node (lf 112710479093899) (lf 100617462112403) (lf 118211661586583) (lf 83572547584016)) (node (lf 954862087519248530) (lf 279256166205636634) (lf 6376054863) (lf 548894)) (node (lf 123158188490896) (lf 118210990497927) (lf 7584211051) (lf 123157516910646)) (node (lf 4094009387) (lf 53331750412361) (lf 576529479028670524) (lf 136353267253326)))) (node (node (node (node (lf 1597579) (lf 15436914790) (lf 1597579) (lf 1597579)) (lf 4058562945234340462606) (lf 132506252353737) (lf 8657969217)) (node (lf 113809185431691) (lf 4353710855362368127014) (lf 119311441764505) (lf 10200793112)) (node (lf 963853893275631750) (lf 4362592303) (lf 1941733) (lf 1597475)) (node (lf 1026919682631073954) (lf 14564270217) (lf 64329148424243) (lf 933946))) (node (node (node (lf 13356032135) (lf 16107044970) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 7852433491) (lf 3309863)) (node (lf 11879456911) (lf 35737953558553) (lf 9150562459341049888920) (lf 10201481240)) (node (lf 32437673631771) (lf 12953526449) (lf 62129454243913) (lf 933923)) (node (lf 8486322021408760414342) (lf 14832738507) (lf 8121147479) (lf 13825065027))) (node (node (lf 13624254603) (lf 106114751766673) (lf 65426915254295) (lf 3277139)) (node (lf 12013756563) (lf 136901614297241) (lf 68725987057693) (lf 126454307012636)) (node (lf 12953297049) (lf 1745097) (lf 495455339820105802) (lf 126455514972206)) (node (lf 15637749897) (lf 4058707078016750108686) (lf 4722911483302723125304) (lf 16643981379))) (node (node (lf 112711552868493) (lf 1482805) (lf 118761685827734) (lf 95667175669776)) (node (lf 30238650343447) (lf 35738222026805) (lf 4722803383716721393744) (lf 15033171998)) (node (lf 352291) (lf 127008023044231) (lf 7449960551) (lf 12214681654)) (node (lf 15906218155) (lf 62128917192781) (lf 1056831) (lf 15369683030)))) (node (node (node (node (lf 2617319431) (lf 16108003440) (lf 2617319431) (lf 2617319431)) (lf 96218744414351) (lf 8265082710607389065360) (lf 3293443)) (node (lf 113811198697611) (lf 101717107957911) (lf 136903762043081) (lf 100065759117336)) (node (lf 1253401) (lf 4228341791) (lf 4353927054535982596166) (lf 13825761358)) (node (lf 88859811084653856798556166) (lf 58829174317131) (lf 531488535422320690) (lf 13087801408))) (node (node (node (lf 84122371432583) (lf 16107061360) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446953) (lf 14295916693) (lf 3211577)) (node (lf 14026940553) (lf 66524816023605) (lf 14832787611) (lf 10469269532)) (node (lf 10537361547) (lf 614467) (lf 108807751488355205353373736) (lf 1015843)) (node (lf 2751782921) (lf 15906513101) (lf 7986896951) (lf 15033172035))) (node (node (lf 11476885643) (lf 132504104607913) (lf 3468384250458863616022) (lf 3211625)) (node (lf 1220629) (lf 106115288604825) (lf 14832803997) (lf 136349911810076)) (node (lf 15101075613) (lf 1876181) (lf 1941613) (lf 136351119769646)) (node (lf 58827831894059) (lf 113813078204559) (lf 136905573990584) (lf 117661569302606))) (node (node (lf 17043571204107) (lf 12685058227) (lf 53332287348809) (lf 13087408144)) (node (lf 47830836371475) (lf 68723570860061) (lf 576514084792107088) (lf 868382)) (node (lf 1466531) (lf 1646665) (lf 7449927727) (lf 12214829110)) (node (lf 12684992653) (lf 123709085573325) (lf 909407) (lf 14362230870)))) (node (node (node (node (lf 9597689991) (lf 16644874360) (lf 9597689991) (lf 9597689991)) (lf 96768768655502) (lf 12470386349580669698066) (lf 3293449)) (node (lf 927837190347636870) (lf 101167352135846) (lf 123709622493337) (lf 13087473688)) (node (lf 10268893321) (lf 1581121) (lf 128108608413863) (lf 15033720928)) (node (lf 100616656707719) (lf 13758980235) (lf 68727329415253) (lf 12885729344))) (node (node (node (lf 900812294652502150) (lf 1015922) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524526737) (lf 16443482325) (lf 3195205)) (node (lf 1812127763) (lf 106115288719541) (lf 1728667) (lf 10469457948)) (node (lf 12684861589) (lf 1663171) (lf 136904835915977) (lf 105564793733166)) (node (lf 11879653543) (lf 8707854109071898132620) (lf 113038991888536552793096246) (lf 15435874371))) (node (node (lf 1155085) (lf 8855234388183685070992) (lf 4353854987594686316566) (lf 3252619)) (node (lf 99516339626131) (lf 9150418326558640242840) (lf 1008927826794610844) (lf 11677319198)) (node (lf 15101075601) (lf 118211393167559) (lf 68726792478797) (lf 12214362166)) (node (lf 95669055742114) (lf 114363102445710) (lf 68726792364093) (lf 126457662455886))) (node (node (lf 43432789811215) (lf 16443187381) (lf 66526963769429) (lf 15369109520)) (node (lf 100615582834835) (lf 95509714816837451367415836) (lf 15101272273) (lf 1015838)) (node (lf 1417379) (lf 14027399367) (lf 132507057856689) (lf 13825065018)) (node (lf 1433647) (lf 132505178595529) (lf 8658067577) (lf 15369764960))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210e33e822f0e91 0x211611782390e7d 0x2114337822d0ce9 0x15a42b587de908b) (w 0x21261c38358908f 0x212e1f0837f07b9 0x1d3a426c5ad0a2d 0x1d4a427c8270ada)) (q (w 0x213e42785690aee 0xca2428c07d0415 0x65428e48538456 0x2004296880890ab) (w 0x216624386a890af 0x20e440284870d59 0x2541fd83dc90b7 0x20ac42c880090bb))) (q (q (w 0x217e11c832890b3 0x172224cc49906b1 0x1cea430c52d0b5a 0xca2431c30f061a) (w 0x139427a48658576 0x21a6188814a90cf 0x21ae41383f50d01 0xa3a436c5690bf9)) (q (w 0x1462437c30d0562 0x1532438c29f0322 0x16c42e54873838a 0x21de01283de90eb) (w 0xf7c43cc3ad1091 0xd641ce801490f7 0xd6243ec35f06d6 0xd6243fc3fb0802)))) (q (q (q (w 0x6541044881873a 0x22161f184f49107 0x1b4a443c22d0651 0xd6c1ef488985e6) (w 0x223623c85cc9117 0xa82447c2a90b99 0x644153489181d2 0x14ac2e448938a3a)) (q (w 0x13d244bc521112b 0xc343ad489987ea 0x16bc3f8489b8616 0x15bc413489d8b5a) (w 0x16e43fc489f8ace 0x1dd244ec89d1056 0x1d92450c5af0b7a 0x228645087f90b62))) (q (q (w 0x1db243dc87b07c1 0x20aa451c5ad0b62 0x228e45187750b76 0x1b8c452c1d70415) (w 0xc2c39e48a78dbe 0x147c2a548a9861e 0xbd419148ab8706 0x162c1db8586915b)) (q (w 0x22c6010803e915f 0x22ce1bf838708dd 0x15bc45ac52d0a35 0x14b42e748b78b5a) (w 0x22ee1fc83589173 0x52a45ec37f06e6 0x230618d88bf81de 0x180c461c2f50649))))) (q (q (q (q (w 0x231e2188878918b 0x14e4464c1a50a45 0x1e9c39f875d0f46 0x126c2ed48cb8f56) (w 0x52467c539119b 0xc9a468c7b50e36 0xc4c37148d38616 0x4d409b801491ab)) (q (w 0x2366302880a91af 0x236e3be870911ad 0x237639c87d50029 0x237e3cb870d0029) (w 0x238638f87b90029 0x1c263be87090029 0x18b41a2861b0c89 0x23961fe835891c7))) (q (q (w 0x2392473c36907b1 0xe843cc48e589a6 0x1266247849891d3 0xd62475c1a50435) (w 0x1e843cc88ed87ee 0x1bfc27487fa91df 0x1bac27487d691e3 0x3c009813891e7)) (q (w 0x1b94274879a91eb 0x13ac27386ec91ef 0x98c17348f391e6 0xc2c18b86e491f3) (w 0x1d84382801491f7 0x23f60ee821c8e0b 0x1e6c3b282b10ff1 0x24060d282a691ff)))) (q (q (q (w 0x175a481c56d0419 0xac440449058936 0xd62483c7670f3a 0x8f40c7490989a2) (w 0x208c39c87591217 0x24341218758921b 0x1fbc38d818e921b 0x243e31e83448e37)) (q (w 0x1ce64118739031d 0x244637685af0df9 0x244e37085b10df9 0x186e0bd861b0c59) (w 0x18b627484e10ddd 0x11b2485c2431215 0x5dc1534915884e 0xd04238491782e6))) (q (q (w 0xc6439f4919867a 0x1eac2d587a89237 0x1d742d887aa923b 0x1d9c2d88808923f) (w 0x1e6c2da87a89243 0x249612583309247 0x1eaa493c5ff0dfd 0x20ea494c6050bfe)) (q (w 0xf7a495c82d0a72 0x92c41d492d86d2 0x14e43f8492f8eb2 0x17fc40449318fea) (w 0x180435649338c06 0x52c36f49358d66 0x1b7c2748746926f 0xf6402a809a9273)))))) (q (q (q (q (q (w 0xcf41ba493b87be 0x1bcc27487ee927b 0x1b7c18b873c927f 0xc7418a86e29283) (w 0x1b7a4a0c9411287 0x1bda4a2c74509d6 0x1ed24a3c6f90ace 0x8824a4c6e909d2)) (q (w 0xdd402d894b834a 0x253604b83df07ba 0x253e37585710ded 0x254617a82f30db1) (w 0x254e36a82f30f1d 0x14a24aac5790f31 0x86a4abc33d0686 0x100c120858903de))) (q (q (w 0x1bd445a86f892b3 0x1bf427587e6916b 0x1bf427487f892b7 0x1be42b488b492bb) (w 0x1d0c00a48b58dea 0x245c00a47018e02 0x1c5c00a49179232 0x139437647178f62)) (q (w 0x1bd2316c62d0fd6 0x1bda4afc80109ca 0x258e37d89618a06 0x201c4b2c5031005) (w 0x39a4b3c96309ca 0x13943ff496984f2 0x139436e496b8de6 0x16b445a471f8e3e)))) (q (q (q (w 0xc7410648b58dfa 0x25be45e858a92db 0x6b2211c42308d9 0xe242a5497182e6) (w 0x20ba4b9c5890b0e 0x9aa4bac56f0ad2 0x90c10f497784f6 0x16cc3fb49798336)) (q (w 0x4bc367497b8b72 0x17524bec7890dea 0x162a4bfc50d0a22 0x106a4c0c387071a) (w 0xf7c1f08387075a 0x20bc2b987529307 0x15b42b38750930b 0x11e43ab4985930a))) (q (q (w 0x15cc40149878e8e 0xe4a4c5c7491313 0x106a4c6c3ff0a76 0x17324c7c34f06a6) (w 0xdb41ef49918b3a 0x265617e83249327 0x265e17b81d705d1 0xb7e0c1818905bd)) (q (w 0xc24ccc26505cd 0xbf42f2499b86d6 0x267e2f684cf133b 0x17824d0c4870b99) (w 0x10841ac49a38ab2 0x269e1328594934b 0xba24d4c50f0ac9 0x99414a49ab85ee))))) (q (q (q (q (w 0x26be0eb820e935b 0x184a4d8c5fb0bee 0x431189b38cc6 0x167437e49b582f6) (w 0x165c2288290936f 0x88c10644518bf6 0x26de4db86fe9373 0x82a4ddc2fd064d)) (q (w 0x26f62fd85f70456 0x133c4dfc2f70bc9 0x185430980009383 0x18561bf893c8c27) (w 0x26824e1c5030aa1 0x15642f349a18566 0x271e2ce85e4938b 0x178a4e4c02d07bd))) (q (q (w 0x16742cb49cb8b36 0x273e2fd82e8939b 0xf724e8c2b30525 0xba230ac3e10c2a) (w 0x7824e9c21d03a6 0x88c19349d583d2 0x17ec2f688c293af 0x276e0c8829293b3)) (q (w 0x1ac24eec2230651 0x15524efc2af0562 0xc2419849e18a06 0x6144f2c25713c7) (w 0x75c3ab49e78306 0xacc2e649e98f22 0x27b61ff835893d7 0x27be01280c90029)))) (q (q (q (w 0x17824f8c5ed1381 0x26fc36549f3899e 0x27d62fd8998937f 0x8324fbc59d08a1) (w 0xac419449f9832a 0x138c27286ea93f7 0x1f6427586ee93fb 0x99414749fd93fa)) (q (w 0x1a3c27286a493ff 0x280e15886e49403 0x28163b384e50dc1 0x17dc3a488430415) (w 0x13943744a078bf6 0x1c7e38f801511c2 0xacc504c0ef0521 0x283613282909417))) (q (q (w 0x282a507c24b0df1 0x139436f4a1184ca 0x139437b4a138e92 0x7c410e4a159006) (w 0x6fc10e4a1783d6 0x286e2ab854e9433 0x166250ec1d70aa5 0x10d42144a1f883a)) (q (w 0x288e16283309443 0x1552512c3ff07bd 0x198c3264a278bee 0x1612514c63d0c9b) (w 0x198c3234a1b9436 0x198e07982908c8f 0x2392515c59d0fd1 0x100c28048e589a2))))))) (q (q (q (q (q (q (w 0x28be29585ce945b 0x8b43a9822b0d09 0xacc3d54a3183fe 0x28d617b89ca9467) (w 0xd62513c1d7144d 0x28e62488a378736 0x122c1ac4a3b8916 0x28f6238846d06be)) (q (w 0xe841cd8015084e 0x28fe38687a10f2e 0x28fc08483a111bd 0x13ac3724a3f91ee) (w 0x28fc521c7991483 0x291627286e4947f 0x291e248835f08dd 0x10cc28083d108dd))) (q (q (w 0x291c51e83590862 0x291451f879c9493 0x11c42188a38947f 0xac47b802f08de) (w 0x28e63d08797147e 0x28e451fca450f39 0xf8451cca410f32 0x2916521802f004e)) (q (w 0x23ba525c36907c1 0x29363cc879707fa 0x11841ac84d30a01 0x29341ec842106be) (w 0x1e843cb8421149f 0xd7c1ac4a518f32 0x2956269835894a7 0xf64028835f0986)))) (q (q (q (w 0x13442804a5787ba 0x2540d64a598916 0xf7415081610382 0x134c26188d7019e) (w 0x11b451e8369092a 0x295c00a810908e2 0x235c0b041ad94b2 0x28f426881070986)) (q (w 0x6b41fb8405149a 0x1b94272879d14a2 0x28e45228a410f32 0x23dc38687a10f2e) (w 0x28e617b86c0835b 0x1de43d480e91359 0x1e5c2fd85f3147a 0x1d7447b81910f42))) (q (q (w 0x14b42e549ad835a 0x26b61fb89ac948b 0x2946015802f08e1 0x11b452bc43906b1) (w 0x28fa52dc3b51166 0x294c1ec49ad935a 0x294e52c84c309a6 0x1c41df88af0ac5)) (q (w 0x294c1ac88d709a6 0x25c04a835f14b2 0x6fc0e283dd07b2 0x1e5c0d881af0306) (w 0x28fc0d6870d0f42 0x6b647b89ad11ce 0x6b4013802f07b5 0xf620d6ca43135a))))) (q (q (q (q (w 0x1e6452681b186be 0x2904527879891af 0x6b447b87a10f2e 0x28fc0d688f70842) (w 0xe6c52c8358835b 0xd7c37284e50f3a 0x23dc3d0879707a2 0x174c3d549ad835a)) (q (w 0x290a527c59b0b3a 0x122c51b49ad935a 0x1394275879d0f32 0x1e5c21384690dca) (w 0x26b40d688f70f42 0x6b402a8a37802a 0x28fa529c7970e1a 0x294c21384690922))) (q (q (w 0x15400a89ad11ee 0x294e3cb870d035a 0x28de3cb870d146d 0x1e743cc8a4d07bd) (w 0x294c4d684e509d6 0x28dc529c34f0dca 0x297625e8468946f 0x11a2474c4e311d1)) (q (w 0xe7c1ac84210916 0x26b447b87a10f2e 0x28dc474879d14a6 0x231c23748e9835a) (w 0x23dc3d0879714a2 0x23a401589ad035a 0x23a401389ad07be 0x7242a541ad9486)))) (q (q (q (w 0x26aa463c5850b12 0x12441ac48e98bf6 0xa943ae49ab8916 0x11c24d6c2a90566) (w 0xe3c4cd4a3786d6 0x21f41ac88df08de 0x1e843cb8421084e 0x21f61cd83a10e1a)) (q (w 0x1e5c43e8a3d147d 0x1e641cd81ad0f42 0x100c2c4487d9482 0x294e25183589337) (w 0x164a43ec87d11ed 0x26ac2354a5f8b3a 0x298613182a688d7 0x23da531c1d70ef1))) (q (q (w 0xe6c25c85011356 0x21f41e987a10f2e 0x60c1704a65947e 0x1e6c25e847094cf) (w 0x29a6532879909ce 0x1ea4535c9910f59 0x124c34d87ab135a 0x109c2368473092a)) (q (w 0x17b45348029002a 0x6b438687970be6 0x138c3ce887d00aa 0x29943cc84e70f36) (w 0xebc259846a90fb 0x17b44d68a6a875f 0x11cc3d481ad0be6 0x125424987ab0d36)))))) (q (q (q (q (q (w 0x11ae51f88f708de 0x174c2ed827f0b51 0x1ea452785e4935b 0x23a60eb88e8949f) (w 0xa9c3d48a110eb9 0x1254249869b0f56 0x344067846d0ef2 0x14446f86e511ee)) (q (w 0x17ec2f983dd0052 0x2996235887d035a 0x290a534c4d114a9 0x17b45274a6594ca) (w 0x11ac1c18381098a 0x134c1ac877905ee 0x1b043d0879709a2 0x23da527c7ad09aa))) (q (q (w 0x293c261850108c2 0x11ae235887d14ca 0x28f243ec8e90e7d 0x1e6452683f70842) (w 0x1e5c37288f709d6 0x11ae51f846b0f42 0x235a527c1950a31 0xf041af84690966)) (q (w 0x134c4d584d106b2 0x235e3cb87a1147e 0x29962eb82a90521 0xf6a46bc8d71485) (w 0x26ac4778a6b8736 0xb423484910916 0x1e5c4f780c911be 0x1c363cc870d0f42)))) (q (q (q (w 0x1404477c3d108d1 0x1c34261839b1356 0x1e5c37284eb0f32 0x235c51f846b0f42) (w 0x130c1d08a428e1b 0x1e924f7c70d11ae 0x1b0411087ad10fa 0x4dc02b80510ef2)) (q (w 0x6b438689ef0256 0x14045208a4c835b 0x11ac23188d7147e 0x146a0d6c1ad0842) (w 0x7342a4446b8a56 0x146a386c5d30bae 0x179a43ec5f70be6 0x6b447b48d78bda))) (q (q (w 0x23b61fe88ec835b 0x25c247bc40307b1 0x27be15382a10382 0x1a4e34f86930029) (w 0xd1400089b30c79 0x5f60be80148c7b 0x26b24d9c40f06b1 0x5ea51fc5d30a22)) (q (w 0x17b419448e391c6 0x18443d64a418bf6 0xe041b84a438c06 0x29b617988d2949b) (w 0x29be2e981cd0bad 0x29c639d807d0ce1 0x2682539c12b028d 0x3c40a349a18b62))))) (q (q (q (q (w 0x242a53bc4e914eb 0x99c1504a79857e 0x242e4858a7914f7 0x29e618b82f505cd) (w 0xe0c0e682c90a99 0x694291829f0a52 0x29fe2d585fc94fb 0x149a540c6030bf9)) (q (w 0x29da541c38906fe 0x124c2364a85825e 0x26563028994950f 0x1062544c60b0649) (w 0xd4c1a7850102aa 0x15961dd85649517 0x153a546c60f0bf9 0xfa547c5670ab2))) (q (q (w 0x72c011c023070a 0x2a4629c858a8397 0xd62549c317028d 0x294a252c4a5093e) (w 0x10244d94a53893a 0x16140fa85649367 0x7740c74a958b16 0x2a5e0d3819d002a)) (q (w 0x26042c3856106b1 0x2a6e03f81489533 0x2a7618b812f028d 0x88254fc36908e1) (w 0x9c49d4a199432 0x1441ee4aa187be 0x16b42fe4aa380b2 0x2a9e079845c954b)))) (q (q (q (w 0x52a554c0e908b9 0x1fc4344aab80fe 0x2abe07e845c955b 0x2ac618d80fd028d) (w 0x2ace0d0853d0a45 0x25c255ac52b0a2d 0x5740874ab7837e 0x2aee1ae845c9573)) (q (w 0xd1255ec4cf09e1 0x14b442646458c8a 0x282618d8a08957f 0x13ca560c0750295) (w 0xacc2e74ac387c6 0x2b1e2dc85fc958b 0x11b2564c15b0135 0x1762565c469005a))) (q (q (w 0xa41ec45d9859e 0xf8c2774acd87ba 0x2b3e16785d689df 0x28dc1b5802507c1) (w 0x2b4e2018acc95a3 0x2b56565837308d1 0xdd61ec8acd06e9 0x140256bc4930e19)) (q (w 0xac4b84ad98926 0x176a56dc29f0542 0xbd41724add956a 0xeec1db850095bf) (w 0x2b8e06682a095c3 0x150429181c10bb5 0x2b9e0d0852295cb 0xbc1b84ae98a82)))))))) (q (q (q (q (q (q (q (w 0x14a2575c5210a46 0x21cc2944aed86da 0x14e42e948738a42 0x2bc601383de95df) (w 0x51a579c2c90549 0x7142a44af581de 0x12c257cc5db15ef 0x2bee2348471020e)) (q (w 0x1722321c6430689 0x2bf629685ad0c0e 0x145c28e81b90a6d 0x2bfe2498ad48373) (w 0x13c2580cab50b09 0x28a41a24b0388e6 0x2c161ae85169453 0x13ca583c1d305c9))) (q (q (w 0xda42344b09898a 0x2c3629c85849617 0xca2587c6010bf9 0xb242eb4b11855e) (w 0x22c60e188b09627 0x9aa4b4c0c712d1 0x5cc0d5426b82ee 0x16a628885a88357)) (q (w 0xdc2282c1790a09 0x5d40ef4371867a 0x7860ba81e083bf 0x6ba214c3410851) (w 0x5dc13641af82e6 0x22ae28688aa84db 0x9a21b9c33d06e5 0xcfc1d1426982ee)))) (q (q (q (w 0x21e619f88788747 0x15322a4c50d0a91 0x143c2b1454d8a1a 0x152e286854a8ac7) (w 0x28824bbc17712ed 0x5d44ea4a218682 0x293619e8a4c93ab 0x14d20edc16f03b5)) (q (w 0x184443345358a12 0xe6619b839890cf 0x107a284c5090a6d 0x5b40cc441f8672) (w 0x65e0b681968333 0x263229bc4e51181 0x18244d048c186c2 0x26863068898931b))) (q (q (w 0x22b245ec33d1179 0x246452d48ad8616 0x11462db845094b7 0x16524fbc5af13ed) (w 0x444854b158b6e 0x2a2e26d8a8a9217 0x229a54bc175152d 0xc4446248a79282)) (q (w 0x2536007894c918b 0x28f258bc3130529 0x16dc4d34a3d9232 0x282e18d8a0a934f) (w 0x117258cc31b0521 0xc5c5424b1b89c2 0x2c7630884f0950b 0x13d21d7c33f075d))))) (q (q (q (q (w 0x13ac54d4b1f89c6 0x2c8e27281469643 0x2aba592c5690a2d 0x22d437a4aaf8b7a) (w 0x25be19e896e916b 0x2922593c6050bf9 0x11ec5534a499232 0x2ca649c8936954f)) (q (w 0x230bc6170001 0x188c0bd40018c32 0x188e312817a8c33 0x5ea312c62702f5) (w 0x18ac0bd46278c52 0x18a631f834482f7 0x16fa1a2c6410689 0x199431145bf8cc2))) (q (q (w 0x18a633286288c47 0x189a312c65f0c49 0x19741a246278cba 0x187e32a861e868b) (w 0x190a30bc6550c2d 0x18ec318462b8caa 0x631d80008c63 0x520b9c1730029)) (q (w 0x5e400a41818302 0x5ae0b5801482f3 0x520bac1750029 0x5fc00a417782ee) (w 0x18ee388801482ff 0x5231fc7210029 0x1c9400a46418dba 0x195639880148c87)))) (q (q (q (w 0x5232ec72d0029 0x1cd400a465f8d72 0x199639480148cc3 0x63a00ac66d0029) (w 0x340c74007800e 0x46008818e801b 0x14120c7c713031d 0x71445545058a16)) (q (w 0x5e61a181788cdb 0x18ea0b5c70f02d5 0x1eec31f463b8666 0x63e3de818e8c7f) (w 0x190a320c6e90c81 0x1f3432a46438f82 0x19763e4865c8cab 0x198232fc6c50cbd))) (q (q (w 0x1f1433246618fa2 0x5633b80148ccb 0x21ba33bc6051159 0x13a455846b98b62) (w 0x1b7618a89968d8b 0x282a388c0031299 0x13a455747138b62 0x1c962de8aa68e43)) (q (w 0x17f2394c35b07b1 0x152c2c5472d8ade 0x1cc64d481f50306 0x844b84735918e) (w 0x3400381768f77 0x22ae1dd858890df 0x22b600280cd13dd 0x21144a6c2f511a5)))))) (q (q (q (q (q (w 0xe6c1ba49978e7e 0x2abe07e8b18954f 0x17f2558c9850bf9 0x52436f4b2b8ae2) (w 0x162c0fa89a8965b 0x3c454e4b2f8b0a 0x3ec07b80009663 0xbec30d4b338296)) (q (w 0x2cd6202899685f7 0x1c024eec9dd0b11 0x2cde0068011000e 0x162a59cc5391529) (w 0x52a4ebc53913ae 0x6fc14f4b3b81fa 0x2cfe2818592967b 0x2d0639d85b70bf9))) (q (q (w 0xf7a582c56f1609 0x1d344844b43927a 0x3a423749098e86 0x2d1e0138172968b) (w 0x1c02448c2631121 0x167457e4b4980aa 0x117403a888a9697 0x2d3e1548328969b)) (q (w 0x2a6a5a8c5590bc5 0x19bc35d86df025e 0x2caa54dc15f02ae 0x28b45584b538b56) (w 0x1d444a08b530e8a 0x1d543ab85ab1212 0x2d56008826a96a7 0x1aec36f812f14e9)))) (q (q (q (w 0xbd45444b5782ae 0x2d5c39f8b598576 0x1a544a0873d0eb2 0x2d4c245849f0e8e) (w 0x1d5c3a1874d06b2 0x2d4e2818b24893f 0x2c2c3a9874f0a5a 0x11a41ad8945145a)) (q (w 0x2d5e2d589390842 0x1d445ab848b1271 0xd643aa8757093e 0x127e48487430e9a) (w 0x17f25abc0f10295 0x2d763a38b5b8b6a 0x2d7e21a8b4f0bad 0x1d3c5b0c5b30bf9))) (q (q (w 0x2cae595875096c7 0x1cfa5b2c53915d5 0x166c2eb4b679186 0xa642364b698552) (w 0x2db62ed852316d7 0x11b25a0c2c91681 0x51c3a380e90842 0x1b7c34a812f14ea)) (q (w 0x1064545815b0d76 0x12744a0873d0a02 0x24243a1874d06b2 0x2cac3a24a75893e) (w 0x14e45b64a8b9282 0x1cec3a3874f0842 0x2a2c2db85b50b66 0x127c24e875514ea))))) (q (q (q (q (w 0x1d0c282874d06b2 0x1aec51a85d694eb 0x156459a81571682 0x29d45168753130a) (w 0x1d4439e89410eb2 0x127448487550a02 0x1d0c3a68359093e 0x29d61798326946b)) (q (w 0x434545c2c90bb5 0x130c59280c90a56 0x1d3c1ad83d10a06 0x11a42368acb02ba) (w 0x24e42108b351616 0x17cc3a8873d0eb2 0x127451687530a02 0x242424f8a35128a))) (q (q (w 0x1d543a1874d06b2 0x22b606988ac893f 0x14d2484c74d166d 0x14ec29041bd837a) (w 0x41c0d5453586ca 0x2cd61b28520946b 0x2cde2c483890b0d 0x234a5a0c25b0b15)) (q (w 0x41c2374b6d8446 0xea41d383c896df 0x10c00c800096e3 0xe8a00cc3cd0792) (w 0x6f42e640438762 0x18a432b81bd8b92 0x164c061841e8c53 0x4dc38040c38b2a)))) (q (q (q (w 0x2dce180800c8caf 0x1d5c59585ab0ea9 0x157c51480c296eb 0x268e2ce89a28abf) (w 0x4a201cc03903a1 0xe0c29141d192d2 0xfa427a4a298a52 0x2de61b7846e96ef)) (q (w 0x1c025bdc36706b1 0xa825bec1050202 0xe345974b7f819e 0x171e2e385e49703) (w 0x14042078409093d 0xd3429d8b2e9707 0x2e1e54d873c970b 0x29fa5c4c0e90295))) (q (q (w 0x3a455d4b8b930a 0x2e3626784f29577 0xd625c7c2a90649 0x275a5c8c4d909ae) (w 0x18cc0ed49d79586 0xfa427941db8c4a 0x2e4e323890e8c67 0x153a5cac2c90661)) (q (w 0x118426145dd8bba 0x2bac1a983b1135a 0x14845c28585165e 0x6aa5cbc5050a72) (w 0x2e662918521005e 0xa9c152827504d5 0xfa459c87529737 0x2dd4584874d07c6))))))) (q (q (q (q (q (q (w 0x2c263a8857116c6 0x2d8e1b2849708dd 0xd625cec43110f1 0x12341ac4b9f8a86) (w 0x14fc2904ba1892e 0x2cd629f8b349747 0x2baa5d2c10b16f1 0xd625d3c5210702)) (q (w 0x16a25d4c4a90942 0xb3c2ea82a104f6 0x3c407e86950e76 0x10fc4d64bab81d2) (w 0x2ebe29c8aef175b 0x212621c83b51091 0x2ec61a785431359 0xba25d9c53f1359))) (q (q (w 0xb6c2ed4bb5825e 0x2e642108b6a976f 0x26b457585db0a46 0x2ee629c8bb115ca) (w 0x46605281190295 0x1a54111866f00fe 0x1cfc0a7833102a6 0x166c2f182ed05ea)) (q (w 0x2d9a5ddcb750bae 0x2dd45dd82a90592 0x13d426786bb0e7a 0x17f42db873b09e6) (w 0x2d9e3aa875907d2 0x176c237851f0549 0x2ef61678bbb820e 0xf045dc8b670ea5)))) (q (q (q (w 0x15645ba87430e9a 0x1d343a18bb90ea6 0x2dd43ac85710782 0x1aec09a865696cf) (w 0x13c41f184cf172e 0x1d643a6874309ea 0x14e45d3852106de 0x2d9c2398b750782)) (q (w 0x195e3a887430a0a 0x11cc32b8b770ea5 0x1d443a1850516ce 0x1d442b88b608caf) (w 0xf0c2ee80c296cf 0x1d3a0dcc1b906ba 0x1d243aa865716ce 0x2c243aa43c38dbe))) (q (q (w 0x2c6a1e1c7490786 0xe244d645dd81e2 0x2a6c4cb4657869e 0x195c39e849f0816) (w 0x1d345c185010ea6 0x265e3ac83c316ea 0x1d3c2ba8b610ea9 0x1344269849f1766)) (q (w 0x1d345ba83c3132e 0x1d1c2da8b2a932f 0x2dd41e189970926 0xa042d443c38eaa) (w 0x2a6e16685da932f 0xd4c24f4b098a82 0x6142d44b2b869e 0x2b945cc4b678a92))))) (q (q (q (q (w 0x2e0e17a89d696eb 0x1d3a5cbc0e91645 0x1d442b789850a72 0x2c0e58187489767) (w 0xdd25dcc3690a41 0x2cb25dfc3d90702 0x140c28b4b2d80ea 0xf64473835b0e9e)) (q (w 0x2f0e2d385d69783 0x8ee11d86230c69 0x18d61b5887708dd 0x2ecc2b78bb90e9d) (w 0xd6243bc7510a0a 0x23c3804bc5886a 0x1d0c43b4bc78126 0x151429c897090ef))) (q (q (w 0xe8456183d89793 0xda45d284270e02 0x1d1c3a7873b1616 0x1d142da85b30b6e) (w 0xb3c5ba4ac38786 0x2b0c2fe4bcb8bb6 0x1cfc5c1873c979b 0x2ecc2ed8b750592)) (q (w 0x14143ac8bcd130a 0x2c0c3aa87490e86 0x2dd61fa84f28e7b 0x1cf43a7872d0ea1) (w 0x2c0c3aa87491586 0x18d45a483de8e7b 0x11ba561c36911ce 0x2c2c1b48ac3019a)))) (q (q (q (w 0x2c0e02983dc9587 0x121c2378b7d0d29 0xc51a4b4988e6 0x121c5a4846f0d2a) (w 0x42454f4a3588e6 0xd6438081ab0842 0xe341cd83a1004e 0x1d0c56188e707be)) (q (w 0x1c060e283690e9a 0x14a40e28a3509de 0x1d5c3a483691772 0x1d143a185050e7a) (w 0x261c27844ef8786 0x13be39e874909de 0x1d44277872d0e9d 0x1d5439e87570b56))) (q (q (w 0x8cc11b861a89df 0x1cf601381aa8467 0x11b2561c38307b1 0xec42c24b498212) (w 0xfe429c88e716fb 0x2f3e23083d8979b 0x2cba4f6c3f913d9 0x2f461ac83ff0a86)) (q (w 0x239a5e9c3ff0361 0xd4c2554bd58736 0xec43984bd7869a 0x2df65be8b2e8e63) (w 0x52a398c731118d 0x22143804b4d969a 0x1c061b48bb90a52 0xf825ecc98516c1)))))) (q (q (q (q (q (w 0x11bc25e80e91582 0xda4380847308d2 0x2d741e187450e92 0x1c064c28bd90e9e) (w 0x1d3c560c5391771 0x2d762d585b30eae 0xe6c28b852b165d 0x2f661ef83dd06b6)) (q (w 0x11c45edc3d70985 0x2d7443b85fc97bb 0x1d543a185050e02 0x2ee25efc3c30e8a) (w 0x17f42b7874f112a 0x1d445ef87570b3a 0x1d64282870116ba 0xf0c3a287550e86))) (q (q (w 0x108447784c297bf 0x4ac5ec83f917a2 0x23be0a5814700ea 0x26b445e852b1781) (w 0x11bc21084bd06d6 0x140c47780e908da 0x1d3443b8ac10e9e 0x1d0c2828b5d0ea2)) (q (w 0x21de1e187450eaa 0x2ee4294853d1469 0x140c06148bd86d2 0x243c32688bd0e9e) (w 0x21dc3ab859d0906 0x1d1c5ae8bdf08e6 0x131c26287410e96 0x1d441e187450996)))) (q (q (q (w 0x1d2427785050e02 0x30e3ac87550e86 0x2f2a326cb5b0ea9 0x3c45d586950942) (w 0x1d3c290835b1636 0x1d44326856f1766 0x1d542da87430a0a 0x17241bc8b1a8c9b)) (q (w 0x15ec3a0874b0c52 0x1d2e44a87568c53 0x38409480ab0079 0x15841ee89090582) (w 0x16142c58bd70736 0x68427a83e3165e 0x1484291836106da 0x3c439d86950e96))) (q (q (w 0x1d3c31480e901fa 0x1d5c2ce85fd0ade 0x1aec26584c70c9a 0x1d441e18745099e) (w 0x1d2427785050e02 0x16d422387590e86 0x1d3a055c7550186 0x2d6c2b78bb31796)) (q (w 0x11cc4c3847b0d2a 0x141406184470156 0x1d543a487430ea2 0x30e2da8ab08157) (w 0x2bb2055c0ab0dbd 0xdb429340e18352 0x11bc0668b0a89df 0x32454f462986d2))))) (q (q (q (q (w 0xe34439464d81a2 0xd845d146bb8a42 0x1d2e0958b2c8e03 0x2ca243bc1bf0355) (w 0x124c3a3889581e2 0x1d2c26148bd8dbe 0xe6c1ec83dd08c2 0x2cac47689ab09a6)) (q (w 0x1d341e187450156 0x2e2c3ab474b8e86 0xf7403a88bc91df 0x22f6253839b0d2a) (w 0x2cac476898794a6 0x1d341e187450156 0x127a477c8ef0e86 0x1d3459588ed1702))) (q (q (w 0x10a42614a358e86 0x26c0058aa31563 0xf7445e84af02b6 0xd34269839b159a) (w 0x23b43a588ef146a 0xf0c3a280ab1656 0x24da3a5c7430e9a 0xf641d7807501d2)) (q (w 0x2cac476835f07be 0x1d0c3a683c30e8a 0xebe05584d3093e 0x14041d780c30e8d) (w 0x1d0c3a68b2b11da 0x1d2c05583c30e8a 0x22f63a68bb08187 0x21342c984490b91)))) (q (q (q (w 0x1d3c295856f0a06 0x16743a88b85152a 0x1d1c2da88bd0eae 0x134c24f80c3075e) (w 0x2cac476874b0a02 0x1d341e187450156 0x2ae3aa87590e86 0xa7a061c35f08d1)) (q (w 0xeec2c243af84c6 0x99458b43c386b2 0x127e30187588893 0x14e4290474b8156) (w 0x1b7c03f88948e9f 0x57c3a386950cde 0x1d5c39f8493094e 0x1d243ac85ff0c0a))) (q (q (w 0x19be05587450e96 0x1d0c30189870e91 0x19bc05587590e9a 0x1b7e1fb8a528d2b) (w 0x1a5436f849f0e91 0x19bc055874d0e86 0x1d5c2ff87588cdf 0x19be055866f0d2b)) (q (w 0x181439f8b870e89 0x2ac3ac86030e92 0x1d2e16c85da8e8b 0x1d643008bd10ea5) (w 0x1d0c28084d109a6 0x1d0e24f87490e9a 0x100c3a986010eb1 0x1a5424f87490e86))))))))) (q (q (q (q (q (q (q (q (w 0x2ae055866f0e8a 0x2aa24fc43f132d 0x88c198466f9282 0x1d0e21d85a88d2b) (w 0xa042ea47458baa 0x1d362f784f48e93 0x26423a8c4cf0bc9 0x5ca3a9c5f50bde)) (q (w 0x11ba426c02b019a 0x15c43b1489586d6 0xda445148bd8ede 0x125423748a19142) (w 0x23be15d87749147 0xdac237843110f5 0x8b41934937946e 0x4c40998000930f))) (q (q (w 0x8941138618946b 0x137426d8358962f 0x5ea594c50109b7 0x176a596c225044e) (w 0x2d7601181cb039e 0x1dac008800d0e09 0x159c5978770970f 0xe1c1c6834d0ede)) (q (w 0x9c10a88769717 0x14943b8858b10ef 0x1d843b785050ace 0xf7c3b7856f0eda) (w 0x2e8e3b785710ec6 0x7e40a089c10d79 0x26a43ad859d03f6 0x10e421e84c10eee)))) (q (q (q (w 0x21dc2c483b106b2 0x2e2c2f5876b0a52 0x15c43b183df07b2 0x1dc45d185390eea) (w 0x1dbc2b7876d0ace 0x1d9c3b085050ee6 0x3540c482689383 0x10c426081131352)) (q (w 0xd6425289ab087a 0x14a443b85890762 0x1dac3b085051382 0x1db42b387711716) (w 0x1cec04c87050ade 0xf7c1ec80550ae6 0x10f63b785710ec6 0x1d42260c007170d))) (q (q (w 0x24410f49c192a2 0x2e1e126821c8123 0x8725d1c22b1299 0x17dc27a4bab8482) (w 0x17ac201876708e6 0x1dc42b8876307c6 0x10f621e876f0ace 0x1d725d9c09707c1)) (q (w 0x1ddc12584cf163a 0x15c09b821d0d7a 0x1d9c1ac84310986 0x17dc239840307f2) (w 0x25c1ee88491716 0x1dba58ec7610ed6 0x2c745e0c7710ace 0x28640d78220963b))))) (q (q (q (q (w 0x2c761d08b1c9797 0x2c7439d85730edd 0x1af40a88696963b 0x5240a5812f01e2) (w 0xda43b285f70bf2 0x1d6c21e856f0eda 0x100c1ee80750dc2 0x2f7e3b785670ee2)) (q (w 0x88252ac43914a9 0x147c5f0c21f13aa 0xf5c1cd8be3965e 0x2c7421e840317be) (w 0x159c3b885730e76 0x2f7e3b7856f0eda 0x1dc42b98be30e75 0x1dbc2b7876d0ace))) (q (q (w 0x10f41e883d7163a 0x21dc2914be38736 0xfe429c83dd115e 0x2e2c3b583590956) (w 0x2f7c1b485670ee2 0x15bc3b68be30a0a 0x2f963b0843d0ede 0x130c09a8abd0d79)) (q (w 0x2f8c3bb8be50862 0x1c142fb85eb08e6 0x1dbc2b7876d06da 0x2f7c3b38b1d087a) (w 0x212459c84aa963b 0x1d845ef8b1d0872 0x159c3b88b8b0ed6 0x1dbc2b7876d06d2)))) (q (q (q (w 0x93410f443d887a 0x2c760ce85228957 0x130221ec43d1179 0xc0c18084c18ed6) (w 0x2f7e0e281ae9717 0x86a1cbc3970aa5 0xbdc4e24be3833a 0x17ec2f6832497cb)) (q (w 0x2fa62fd82e697cf 0x2b425f5c1910441 0xf84028871f097e 0x27f4316864d06d2) (w 0x29865308a0497db 0x29825f7c2a71409 0x17ec1068599032a 0xf72530c5f30bee))) (q (q (w 0x2d2c4af4bf18136 0x11cc5d086fd10e6 0x1be44fe83d108d2 0x18b44b583590842) (w 0x1ba428286fb0dfe 0x2fb4430895e90e7 0x2e8426186fd136e 0x25ac2f684731092)) (q (w 0x6b25f9c6e90c5a 0x269c4cf8a050592 0x32438f81370d6a 0x176c2cd843f0986) (w 0x14ac29686fd0e1a 0xd6c4af8967164a 0x2fcc234846d1616 0x1b8c37d887315a2)))))) (q (q (q (q (q (w 0xd6437c84210dfe 0x17cc1fd8401080e 0x1ba44fe862d12d6 0x32438f48738dde) (w 0x10fc047899f8986 0x239c4b5870d07ba 0x18b42368acb13fa 0x14b42f98b5297e7)) (q (w 0x28545a9c6fb0dfa 0x21cc4fe88e712be 0x2fcc1ad86f90c5a 0xd64439862d08d2) (w 0x2d4a5f9c6e912d6 0x2fcc5d08a150e52 0x21cc4fe88e712be 0x25ac37486f90c5a))) (q (q (w 0x4d417b86b48e53 0x1b8c0eb871f139e 0x28540958acd1546 0x28524e7c9fd0986) (w 0x1ad42f686e317ca 0x284c4e784c51722 0x25ac37f872910ba 0x27f443986f90dd2)) (q (w 0x21cc4fe862d0362 0x1ca60eb85508363 0x23c1ee49cf8aae 0xf6a5a9c87313fa) (w 0x2ad25f2c36b0126 0x17dc2618a9512ce 0xd6c473895f0be6 0x25ac31689fd07b2)))) (q (q (q (w 0x2fd636e8a1497e7 0x4ac09a86e30d6a 0x25450986ff17e6 0x27f421381b107ba) (w 0x1c7a0d8c62d10e6 0x18b45f281b116a6 0xf7a0d8c87313fa 0x2f625a9c36b0126)) (q (w 0x259c5ecc5f30bee 0x21cc1ef836912be 0x14a25fbc62d13fa 0x1b8c39889b10322) (w 0x28545c086e90a0a 0x2e8404a8a1300ea 0x25ac1cd86e908d2 0x1c7c2138bf707ae))) (q (q (w 0xe84316887316a6 0x8324d8c9fd0362 0x42c38f4bf78322 0x2a3a5fcc62d0212) (w 0x18b41b4895f12ce 0x1be437f89fd072a 0x2fee0d88a151362 0x2e8437e8b4b0df5)) (q (w 0x1ba4213846908e6 0x2ff45a9871e97fb 0xe6c439862d12d6 0x1be40d889fd0742) (w 0x2ff65fd86ff1362 0x18a45d085050d75 0x18b44b58b530e3e 0x2ff44af4b5393fa))))) (q (q (q (q (w 0xe844d88bfb16a6 0x27f443981b10736 0x2e0439841b18dd2 0x18b4568899e90e7) (w 0x26dc4d3499f93fa 0x281437d89670dc6 0x11a45d0847117f2 0x26c6374896b0c5a)) (q (w 0xf8442480510985 0x26c4568c3a107b2 0x11a437489fd12d6 0x21244cf49b18c5a) (w 0xe6c1ec8ad1133f 0x25ac23484711362 0x26c637489fd0c5a 0x1c227bc3e309ed))) (q (q (w 0x2d4e2c483bf03e6 0x13dc5a9855711ad 0xbdc26789c50df2 0x27c227bc5ed0d6a) (w 0x13dc5d089f1936e 0x4d437186fb0d6a 0x1bbc374896b0986 0x1c7c50a86ff0362)) (q (w 0x26c423989fd06d6 0x2c0437c41b18c5a 0x259c37182f7138a 0x2e441ac86b50776) (w 0x6c42628a5b0872 0x17cc2fb85ed08ca 0x285437f86e912d6 0x18b44d8835f06b6)))) (q (q (q (w 0x29944db41b193fa 0x1b8c13289a70b36 0x2fe450286fb12ce 0x17ec0d8846d01d2) (w 0x174a0d8c62d0be6 0x14ac4f884f7975a 0x17cc2fb84650a2e 0x2e4435a835b0dfe)) (q (w 0x25ac31689fd06be 0x259c37d86ef0dd2 0x27145f986f8934f 0x1b8c17b89a714b6) (w 0x131450a86ff0bda 0x26c41af8b910d6a 0x1ba44b5862d13fa 0x1b7450944bb8976))) (q (q (w 0x17dc28e81910442 0x1bfc371835b0be6 0x15c02889670d6a 0x12ec261812b026e) (w 0x6c64d88a150362 0x1be225dcbd913f9 0xf5c4b384bb151e 0x26c40d8839507a2)) (q (w 0x6c650a86ff13fa 0x12ee4d68b670e19 0x269e2f989b70b25 0x644131826517dd) (w 0x17cc2fb85190b32 0x16842cf88e29363 0x17dc2a8859303aa 0x26438f45a18be6))))))) (q (q (q (q (q (q (w 0x14bc2d048e3812e 0x12ec23189b10a62 0x1ba44b58359074a 0x144c37886e70db6) (w 0x15644d386e30842 0x259c37c8a150dfe 0x6c420e862d0df6 0x125c32b83d88a5f)) (q (w 0x25ac4d3852f06be 0x259c37d841d13fa 0x14be0d884bd0c5a 0x12c50989cf077d) (w 0xf74566871f012e 0x14bc5e9835907f2 0x17dc25a84bd0dc6 0x285437489fd12d6))) (q (q (w 0x6c44b38421084e 0x189432441b18c5a 0x156c2ae839904e2 0x15542c985990326) (w 0x17dc2fd82090aa2 0x22d20c9c1d70be6 0x11ba138c2210322 0x1722297c469109a)) (q (w 0x11cc5d086fd136e 0x1484294852b0a5e 0x17cc2f686fb0a0a 0x1bd41b486e912d6) (w 0xe841cd862d0362 0x109c261453193fa 0x14bc01388490e3e 0xf8447386e912d6)))) (q (q (q (w 0x2fb44fe862d06d2 0x15760d886f50a62 0x15742d0c5050a51 0x1bd44fe83690dd2) (w 0x16822aec62d0362 0x1bd431683690dd2 0x2852312c9fd0362 0x17dc2fd86e3135e)) (q (w 0x157404b8a1300ea 0x18b41b4853107c2 0x6444fe81b10dea 0x276c29441b18c4a) (w 0x202415985050a63 0x17ec247848d1402 0x2fe450280e90be6 0x1ee41b48b0b15a2))) (q (q (w 0x2a7c4b581b109ca 0x239a247c9fd0c5a 0xe341ac839b133e 0x2b4424785050a42) (w 0x25ac1b48a9f1616 0x13943dc89fd0c5a 0x267c1ec448f8362 0x18b42348ad108e2)) (q (w 0x27f40d884e50f72 0x9943c1455d92d6 0x3a42f985fb0522 0x28145d088090566) (w 0x28042388ad117f2 0x27f42ae839b0932 0x6c427287b912d6 0x1394403862d08d2))))) (q (q (q (q (w 0x17dc449455d8362 0x75c2aa46258be6 0x4d45fa86ca8c93 0x13943c1880b0256) (w 0xf4439846db8362 0x16040f7821c933f 0x9044b945819352 0x2a240d649a78306)) (q (w 0x874150890b0552 0x16044d381e11796 0x284c17b873507aa 0x33c09a86db0d96) (w 0x2bf4402899f0986 0x2e8421c88090b3a 0x25ac2fd846d08e6 0xd4c403835f0f72))) (q (q (w 0xdac38f848f12be 0x202c31689fd0aba 0x16060d884e50f06 0xa4236dc59d1629) (w 0x2b724cfc5f30bf6 0x1b6c404899f0552 0x11945fc8a0504ca 0x202c3c1858101d2)) (q (w 0x15741ad85f30bee 0x6c427288070c5a 0x1606247895f12ce 0x135e26284d7137d) (w 0xd6c2f985f715b9 0x1574247895f12ce 0x2d4236dc62d091a 0x26f24cfc2f70bda)))) (q (q (q (w 0x284c0d681d700fa 0x71c006824104a2 0x19f42f185570b0e 0xbdc4cf8805080e) (w 0x130c09b8aa30d96 0x174c27b859b0b4e 0x1b6c246880b0bda 0x139431689fd0742)) (q (w 0x28542c0896b0362 0xd6c2f985f7156a 0x1574247895f12ce 0x13942f684d68db7) (w 0x289a26bc59d0362 0x8843238a130732 0x14742998191121e 0xf042f985f70a2e))) (q (q (w 0x13943fe87b713fa 0x17942f183ab0362 0x15c09b86cb05ee 0x167426b84c300a2) (w 0x202c3c186db1012 0x259c2c080410742 0x123c4af85ed142a 0x201c4fe855d06b6)) (q (w 0xeae21581b109ca 0x281226bc5fb11f1 0x135c312858193ea 0x257c4b3880706b6) (w 0x202c3c182f7091e 0x135e0d884e50aba 0x130c09b81350e3d 0xd641cd836b1722)))))) (q (q (q (q (q (w 0x18b42ae835f0756 0x6c427287b912d6 0x215c28b462593fa 0x201426b84650976) (w 0x259c1ad85f30bee 0x1b2c097848f12be 0xd7c1d587830c4a 0x25ac31689fd0aba)) (q (w 0x160226bc1b109ca 0x33c261458197f2 0x14ac0c88a95054e 0x27d450285170a3a) (w 0x284c04b871f0b02 0x135c1fc83dd17ea 0x1894365812f05ee 0xe6c40589670f06))) (q (q (w 0xd7c40383ab06b2 0x17dc2ae835b06d6 0x27f4316896b0be6 0x257c0d884e50f72) (w 0x107453043ab891e 0x17ec106448f900e 0x135e0ff88430bee 0xfec26b80971425)) (q (w 0x2e8438f839b07b2 0x14a435d8191004e 0x27f44b5887b00ea 0x109c0d884e50f72) (w 0xeac31684610842 0x238c43d44d78af6 0x13943dc89fd12d6 0x118421084270362)))) (q (q (q (w 0x1e0a2aec3ab0c5a 0x10404788430326 0x1c743fe89fd0782 0x15745098807083a) (w 0x135c4af8967142a 0x6c427287b90a0a 0x118c24741938756 0x135c4af89671426)) (q (w 0x18b41d587b90a0a 0x6c4272855d1086 0x64c38f80270126 0x18b41d5842713fa) (w 0x27f44b5887b00ea 0x10840d884e50f72 0x64e1d5862d08c2 0x257c4b385f71435))) (q (q (w 0x14141ac8535071a 0xe541cd8879142a 0x25ac2108193100a 0x6c427287b913fa) (w 0x22ea247c3ab0c5a 0x201424783d917a6 0x27f44b584610326 0x10840d884e50f72)) (q (w 0x1e0a0c9c62d0756 0x284c4218a15114a 0x1d4012871f012e 0x17dc2fd846f07c2) (w 0x64c31683ab084e 0x27f41fc880507f6 0x26c2247c1b109ca 0x25ac25d878310ae))))) (q (q (q (q (w 0xeac4038421083a 0x6c427288050c5a 0x119c4af896712be 0x27f41fc848f06d2) (w 0xeac21083590326 0x13943dc896b0c5a 0x1ca43c1448f8362 0xefc50a89670aae)) (q (w 0x257c04b804b1426 0x18d447383dd0e3e 0x25ac2fb8359091e 0x108421387b913fa) (w 0x6c4272862d0756 0x75c503404b8326 0x25c5098a150f06 0x1d401284010e3e))) (q (q (w 0x11bc1f083d9100a 0x27f4025835f17a6 0xeac21381b109ca 0xeaa025c1930c5a) (w 0x26f2025c04b097a 0x12d4025419383ae 0xabc192404b8756 0xeae06581768363)) (q (w 0x2f2c0d7818303c1 0x123e5e5805717c2 0x11ba26bc5030a39 0xdca2aec3df173a) (w 0x1606238846d0702 0x79c4da4625884e 0x1b6e11c894c8c5b 0x2f8238fc3a30985)))) (q (q (q (w 0x69415248bb8346 0x23e61da84c291c7 0x8824afc1910529 0x161a4b3c17502e6) (w 0x7140d5496b83de 0x200a0d5c5210a52 0x10c4237499f83ae 0x1e0a4d8c36b146e)) (q (w 0xdbc294499f933e 0xa9415f826a937b 0x99438449bf854e 0x27c61b4852893b7) (w 0x6aa4fac35b0a39 0x17dc26b41ab86d2 0xa8226bc1950be6 0x25c40c281c104d6))) (q (q (w 0x14b459249fd9736 0x281611688d29403 0x12ea503c22f0ce5 0x272c2eb4a1386be) (w 0x28564bf881e9397 0x203a50dc3b50835 0x289e285850d1772 0xda4525855d153d)) (q (w 0x10c4230887a8abb 0xcec28389b494c3 0xe341c1846e8a0f 0x2996040820c936b) (w 0x29bc13e832b05b9 0x75c1724a6f8bae 0xa445b48596962b 0x27325a9c5f30bf6)))))))) (q (q (q (q (q (q (q (w 0x9c5cd4b678be6 0xa42944b8193fa 0x8b41054b9d804e 0x2f66069846c975b) (w 0x27da5f6c5ed11a5 0x6441d749f784ca 0x2a221d7c20905ca 0xd8c5124bef85fa)) (q (w 0x2cbc1c183de86c7 0x14e42914a2587fe 0x2fd603a820c97e7 0x2cfa4e8c0f313a1) (w 0xe0c49e4b3f8be6 0x2fee1c0893c97f3 0x19aa5fec5030b29 0x19e25ffc0810116))) (q (q (w 0x2ffe5ff86eb00fa 0x23ca600c9450155 0xf32601c04b0926 0x246c3ae4c0586ba) (w 0x18345bb486390c6 0x301e045814a9237 0x1dfc375812f0d8d 0x1be409786d29813)) (q (w 0x2af43634c0b8f1a 0x183c41d4c0d8fd2 0x1e6404586e4981f 0x304e0ae87829823) (w 0x1ea260ac6990ef2 0x195260bc6870492 0x306640d800d000e 0x306e121823d000d)))) (q (q (q (w 0x3076121823d1831 0x21be121823d10dd 0x1c2260fc7870021 0x307c3c3800d000e) (w 0xc4e2608313183f 0x86a46ac8d50dc1 0x34003817502e6 0x1445a34c21831e)) (q (w 0x1d6a5a3c21d0436 0x308e46a831b062e 0x446104c25858e 0x1c00686409843) (w 0x309e37980110de6 0x172a614c9630a31 0x17bc2e54c2b936e 0x23ec3714c2d8bea))) (q (q (w 0x4446f4c2f984a 0x17d42f78a449863 0x1c0068c30948b 0xc443bc4c318f42) (w 0x309661288fb185e 0x161c2c583b71351 0x30ce2ce8bfc985f 0x30d639f83150ef1)) (q (w 0xdc2018c36d0061 0x70410d43719452 0x16745224c37838e 0xfac1fa87e2948b) (w 0x30ee0d182209873 0xd742fd85f90799 0x1b5c243868c987b 0x22a64548c34987f))))) (q (q (q (q (w 0x162a61ac9b50a95 0x34c1354c419366 0x31162138a9e9887 0x1e32623c3d508e1) (w 0x68c5cd4c499342 0x31360d182a69897 0x1a1a515ca2b0fc9 0x1d4a627c68b0b3a)) (q (w 0x140c3b64753890e 0x314e2ac86f698a3 0x31562368acb0219 0xd6262bc1a7043d) (w 0x87a62cc40b0822 0x1bd262dc0250056 0x15cc2b780ab034a 0x2bda62ec5f70bf2))) (q (q (w 0x317e2ea85d7071a 0x16a421d834f15f1 0x5c01a4af998be 0x2444446401786fa) (w 0x105a01ac5c10dda 0x24c320437d86a6 0x1ba4534488d811e 0x14c0f04c618de6)) (q (w 0x60c61b8c63843e 0x23ca61bc1c70382 0x26cc5c24c6588e2 0x161a633c34f068e) (w 0x1d410e4c698a72 0x31b630885fc98d7 0xd62637c9b30a01 0x2641d54c718826)))) (q (q (q (w 0x87c14f82a5012e 0x31d621a88ec98e7 0x153263bc5b30a2d 0x31e62e881cd071a) (w 0x2f7a63dc56d0bf9 0x31f600280cd0542 0x55c35a82f70dc5 0x2541ee4c7f8bc6)) (q (w 0x176c37e4c81880a 0xc1a641c47308f2 0x272a182c3050312 0x2102183c6010ab2) (w 0x24ce499880b0c12 0x236652188d90f39 0x1a624e5c2c9053d 0x14ba521c79108fa))) (q (q (w 0xe242a64c85805e 0x11e423e86a4990f 0x1ac423d88089913 0x121c3514c899912) (w 0x9ec6214c8b8fd6 0x31bc1c48af69887 0x10fc2d44c8d8a02 0x15242c1821c991f)) (q (w 0xd4c20c4c918712 0x322c3fc4c93869e 0x11ec3eb4c8b9912 0x9ec14f4c958d42) (w 0x11b462182a0992f 0x326e1648b131933 0x87264ec91711a1 0x15c02881630492)))))) (q (q (q (q (q (w 0x42c0848641026e 0x1bb41648b131932 0x11cc243847b0dfa 0x25da64fc68f0dde) (w 0x4e2650c2a1019e 0x3284064810f0006 0x11f437e82c91626 0x328634784730dda)) (q (w 0x134c234838306b1 0x29662808a59096e 0x32440cd82430431 0x15c0288a591296) (w 0x326408581090c82 0x1ba41648b131516 0xd6c5924a598de6 0x14b425f896308d2))) (q (q (w 0x30a264cc24b0df2 0x872651c6f90a5a 0x1444a586f51932 0x11b264cc6fd00ae) (w 0x326409c810901a2 0x327c0ab8ca114b2 0x308c18b85f508e6 0x42432040d191f6)) (q (w 0x32662368acb14b3 0x19040d1810b137d 0x1be264ccc99084e 0x258c6378c770a5a) (w 0xd6c0d286f5096a 0x1bcc374846f137e 0x108464c800b0dfa 0x31bc65149bf8df6)))) (q (q (q (w 0x108437986e9096a 0x327e0c881a50dea 0x17d44db89630b25 0x328618b86fb083a) (w 0x327c65085a10de9 0x17e42fa89bf08ce 0x168618b86fd0dd2 0x26fe269839f0985)) (q (w 0x1bd437c89631401 0xdfc1b28383165e 0x1541104a0186b6 0xd6426884c300b6) (w 0x26fc37986e91402 0xe842614c9f8dfa 0x28041ac8ad509a2 0x11a44df8c9f034a))) (q (q (w 0x1bb43778c990b42 0x11cc37e847d090e 0x34447d8c230bea 0xc5c34786f30dd2) (w 0x1544a58afe81a3 0x140426183d100b6 0x26fc1c1835909a2 0x32322d0ca8b08d2)) (q (w 0x310c14f81a5096a 0x1ba464c85a10842 0x2a2c58982c90de6 0x69461486f48b43) (w 0xc5c2fc85f50322 0xa7c06589769403 0x2c4c1648a01054a 0x2b52500ca8b0a56))))) (q (q (q (q (w 0x342646c4690706 0x23ec61184731402 0x200c23d86aa81a3 0x1abc23d88069933) (w 0x9245ba866a993f 0x2dd649283310df2 0x9aa650c0530435 0xa9414f8ca38196)) (q (w 0x329e1ea8372994b 0x1bb2068c0d11281 0x2a2c37e847908de 0x5743778391070a) (w 0xc2c372811f08e6 0xe16068831711aa 0xa940cd81a30079 0x564612811f070a))) (q (q (w 0x34418586e51282 0x1bb21c2c31711aa 0x2c4c37e847908da 0x4a44b484370886) (w 0x1bfa654c4730542 0x32ae2cd82ed0ea2 0x32ac5ba84cf0dfd 0x1bb423c86fd1626)) (q (w 0x1ad41c28ca9020e 0x11cc0ae86ef029e 0x34461285fb0bde 0xc2c18b86e511aa) (w 0xc0461340d19282 0x328410f43858606 0x100c20a8bfe91ab 0xb641698c2696eb)))) (q (q (q (w 0xd744b185169943 0x14ac1d883750dd6 0x128c12588af0b12 0x16e43798a530812) (w 0x15bc37484930dda 0xa82654c6f50dee 0xdd437086eb1576 0xc942e883b1055e)) (q (w 0x253411188af0b12 0x294c20484a308e6 0x129c34786f30dd2 0x1bd424986ed0b72) (w 0x1b9447d860505ea 0x87a1bac6ff1952 0xf7a55dc1c9038a 0x2892654cbf91922))) (q (q (w 0x15146174a25869a 0x11a41c185da9957 0x32be1ae8b1a995b 0x32c623985db1915) (w 0xd5c28684ad0ba5 0x1d8a659c3510a22 0x52265ac77107d2 0x4bc36e4cb7825e)) (q (w 0x32ee09782e69973 0x22c3b14cbd85ee 0x98c2cd8284997f 0x4ec17385e501ae) (w 0x15cc45240d785ee 0x14161a185048277 0x1592426c3411099 0x143457b45658a1e))))))) (q (q (q (q (q (q (w 0x2bde04a8bc6914b 0x253200bc1b7002d 0x17fc4e341b78c0a 0x271630089c4938f) (w 0x2ec25e3c10b1899 0x12c3374bb186a2 0x2cee2748b3a989b 0x141a48dc4e31235)) (q (w 0x1834319417182e2 0x18ce24b8cac8a0f 0x1772392c4e10e49 0x183c36d45dd88f6) (w 0x2eb61878bac8db7 0x317a530c34114c1 0x60c6554c5f92fe 0x32b62ff8a7e9957))) (q (q (w 0x2a9a54cc18b1531 0x18142f24aa7869a 0x2536300894c9983 0x82a3a8c6030ea1) (w 0xc345884cc3861e 0x2b460078ad09623 0x2b7a49bc009126d 0x13a45ab4adf8616)) (q (w 0x331e2b38b0e998b 0x2cca664c60909e9 0xc3c4434b3389d2 0x277630589dc910f) (w 0x14c218ac315075d 0xc2c5c143af8b62 0x44400281128617 0x44e18d8b3a8223)))) (q (q (q (w 0x1ca2271c4e30a0d 0x181c4d145078ae6 0x1ca63028ba28a63 0x2e324d1c18b134d) (w 0x16cc39649a78c06 0x221e30788869677 0xc2a5c1ca191951 0x18444eb430b8c22)) (q (w 0x2e8e6258c2293af 0x32a600180050271 0x161a55fc569157d 0xb7c1984ccb8ba2) (w 0xbc28f8bde999b 0x7e46108908999f 0x24262c585890a1a 0x33462fd85ef1579))) (q (q (w 0x334e3f483eb0d15 0x335633483eb0d8d 0x334266bc1ef03c1 0x235466b4cd981a2) (w 0x173c37e4cd78436 0x336e19882a90592 0x17bc66b819b070a 0x250461180d10bea)) (q (w 0x1bfc66c86b50a56 0xafc1984cdd862e 0x1bcc1c28c2119bf 0x162466e858a99c3) (w 0x2fe41ec4ce387c6 0xb1415f8c2099cb 0x33a65298b1299cf 0x152a675c34d1351))))) (q (q (q (q (w 0x26a41a68ae106ea 0xdd60fc830904ee 0x17ec2fa85ef19b6 0xc5c0ab852b01a2) (w 0x250466b81a50336 0x338c66dc6ef1846 0xf8c2c4858b062e 0x17d422e4ce391f6)) (q (w 0x9dc1504ced8bf6 0x33be6738c210662 0x7bc50b8b9512e5 0x6944bc821d0316) (w 0x269c3fd4cf1843e 0x1d32679c6c90fd6 0x25c23a6c0d10bf6 0x33d6652826b000a))) (q (q (w 0x143c2c34cf784ee 0x14142944cf98a1a 0x1fa41ae882c99f7 0x1d46718c3c99fb) (w 0xc5c3798ce719e2 0x30f661188fb1282 0x7bc04e80b10b11 0x33fe0d2821b11aa)) (q (w 0x33c43758c3d0dea 0x250418b86f319ce 0x14a261ecc2311f6 0x7bc2c4850507aa) (w 0x1bea680c1a50436 0x1bbc01a8d03936e 0xd637e85ef0806 0xd42c58cdd19b5)))) (q (q (q (w 0x1bb461e8d0112e6 0x339c67882c50552 0x23ec4a083170de6 0x10c429740359846) (w 0x335c1ea89ed08e2 0x34044b98c350b16 0x30f637980971232 0x2d040af8cdd0ddd)) (q (w 0x336e47d83170162 0x26ac207837308dd 0x3374459841699bb 0x2740078c350b16) (w 0x30f44b9856119b6 0x1bcc6738cf1006a 0x308c47d8941058a 0xd461e8cff062e))) (q (q (w 0x1bcc6738cf1058a 0x308c47d8941062e 0x28be5178586806b 0x68c61ec21b03de) (w 0x3442fa85ef006a 0x1bcc67382a90dfa 0x308c47d8941062e 0xd414c8c3c806b)) (q (w 0x17d42f782a919ce 0x1bcc47d8c2301a2 0xd618b86fd1282 0x7e40f588eb1345) (w 0x6940cd897291d7 0x336e01282a4987b 0x30f4631cc630435 0x178a61ec8eb0de6)))))) (q (q (q (q (q (w 0x152a67fc6fb136e 0x33fc37f4ceb99d6 0xcc41768c3d0aae 0x23ec61185ef006a) (w 0x280201ac941062e 0x308c01a894109fe 0x13d43774a0191f6 0x3442fd85ef1402)) (q (w 0x1bba500c31719c6 0x1bfc35a8cd906ea 0x151429c81f919c2 0xc5c2fd858b0b12) (w 0xd416483311282 0xd650088fb1846 0xa7c66d80cb0c81 0x87c46a8375854a))) (q (q (w 0x30f60d28c5e9403 0x30f40d2828115f1 0x2e5450a89411402 0xd418b88fb0592) (w 0x5ca500cc230b82 0xa9266cc00d031e 0x15c5a34ce1987a 0x148c514854c99c7)) (q (w 0xb1467fc5050a9b 0x280401a82a51a0b 0xa7a683cc2311f6 0x341c01283ab1a0a) (w 0x308c4ab821f11aa 0x341647d8a01006a 0x1be437e88b90de9 0x34418b85f50bde)))) (q (q (q (w 0x34141548a01006a 0x87c611831706ea 0x57c335437591aa 0x16743a848b98dde) (w 0x30a2682c2f70ea3 0x14b40c885f90bea 0x69437a8a010dfa 0x308c18b80350df2)) (q (w 0x148201ac94106ea 0x14e42ea43758a0a 0xa76133829c9403 0xfd447d82490cd5) (w 0x30a64a08035062e 0x341e33e83ed0fb1 0xf741d088bb0c81 0x26404b86409a13))) (q (q (w 0x2bf2684cd091a17 0x34418b86fd136e 0x15642f78c7e9a1b 0x30a437786f70dfe) (w 0x2d0a63fc31711f6 0xa8414f802b042a 0x1754545827b0946 0x166c6744b43857e)) (q (w 0x152463f8347069a 0x308c2898d0d1686 0x309c37983e30af6 0x1bbc37d8243047a) (w 0x19ac1f686eb1852 0x250401a88fb0492 0xb41d54b43862e 0x14a44ab82a50e22))))) (q (w 0x1bd40d28a7d1452 0xf8c2bd85051686 0x8f461382bf0de6 0xfb43758c230486) (w 0xd447d82490cd6 0x53ec3171282 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1188999232510689289),(12,67959012582317134502898406325194252306),(17,109412682498185),(24,69823103782471361639809159),(26,11811676219),(28,70124486732194071539032209),(33,130305953980554),(37,1835103),(72,792729752825897095),(85,95663820357678),(97,972895731106570441),(104,5973205051),(107,31240590312485579380233183539824402458),(112,1040455772629557383),(136,117659959230615),(137,47832447049742),(140,1906766880251053822287523365396494),(157,3947882487389555646478),(181,80273610948643),(184,29922832695026112912244742),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,14905419600110310195234),(190,873791246241448070),(191,873793445264703622),(192,873797843311214726),(199,107214464712872),(201,32342270848831749764554766),(203,10847144907794660253702),(204,10847144912192706764806),(213,69823804979453883109982342),(214,12885680192),(215,1035927981128999046),(216,4722659250934311739417),(219,68723839295536),(220,148112384208338605252131698888333815527873684424752051409866317896),(222,7301984406539018407394448899768392),(229,109413823348873),(232,534854176828931903333271257224),(237,2150183021712667094620374800023562),(239,11678351531),(240,11544125578),(281,123616834470152191827386402),(285,2271877479334687806636249575604240),(308,12215287987),(309,12081062034),(310,12215279762),(312,614090803521015991409649958942),(334,6789226077373867409555),(367,1116994424628682904),(381,1012672734756945604285477224482),(386,12886450332),(387,75263602093181567148843068),(389,5050916748228279694519476251271227),(393,819754099772031039),(394,455617246871821255080178737194),(418,14794739153262386675778),(433,1085481323139809415),(440,69823804974949734867583110),(441,1035941177416278150),(442,15571148998),(446,8265100726655300206736),(450,869298643206905886),(459,4058770143805031686186),(460,1486230763086635018),(465,113263389532298),(469,873796744135131270),(471,571996609764109536384279568406),(481,596757225045801650684908077250),(527,1522263958689046546),(529,972895731307430035),(532,117661972979858),(542,119309226336310),(548,4353949547791886106646),(552,35063091947850996377903154),(565,8596714223584733085734),(583,8486322025256245641350),(588,8412692696941886718105),(591,16443482301),(594,8412728726838417309849),(597,1085463728604979342),(605,75264487744119319828267208),(608,819754099772031030),(619,34760565381075355736399919),(621,8412728729037172129949),(625,62128917282895),(631,1044962121035858055),(635,1121523865866707160),(642,227),(643,486447590205251631),(644,13282196226605859799080),(663,7969961822627082592394),(664,4612231017211802509404),(666,1085494518957662409),(667,436879402505281550),(676,1080992019110232232),(677,1117020816129196200),(678,9150666051479267508390),(686,8523422700980246069390),(687,1393957207461489315189708223736992745145303106),(689,16108069036),(690,15906611372),(704,8486470663288824971398),(720,5050877129616871585123585859207198),(724,16443408564),(735,123314861355260900778098742),(739,38690238458672699398389817),(748,9187577554574280941721),(750,4353868498392762802201),(777,14351864145614343323654),(778,8486466158039661658246),(779,14942159955973048975366),(780,14315123789751604543522),(781,15089887040847405711394),(783,3318025),(785,14499591230488700059682),(786,8486470661086043594886),(787,14794739135668052885538),(788,1040450275608486035),(789,14942313105852063088706),(790,16616688737389691836617105506075492358),(792,3350823),(793,1121514518809747640),(794,972895730972352647),(797,80273610948675),(798,2028448957264014187361744988487686),(799,80273610948709),(800,80273610948638),(801,1035908187906162790),(802,15052993570294320398402),(803,3187019),(804,4058765635257266298927),(806,1040449725315375251),(810,80273610948722),(811,1121521666038046921),(814,1080944184179867760),(815,702641815480746012),(816,1116972981198831736),(817,35666521691354353029759001),(818,80273610948714),(822,136355079839911),(823,11677712430),(827,562985691509096496),(841,684627416971264024),(842,106115490054193),(860,544971292731129894),(861,74962256293719262833090758),(866,47832447049754),(877,563012080190840849),(878,4612167936026263920666),(879,75264044999737504878420162),(896,1121523315976560841),(898,819735405792378934),(900,80273610948666),(902,75264635363109006095352008),(904,64685206127272410331078795),(905,544965794837291033),(907,927821796849270862),(909,963869287847886934),(911,8117513261617339646090),(912,396364600662482975),(914,436896997308817433),(916,562985691509022737),(918,4722897966456460001342),(920,74962293182703809416749256),(922,74962293182703809416757448),(924,98967590600828),(926,819750800968704143),(929,16443449524),(930,1121523865128206516),(932,1121523863249158325),(933,1121523865061171369),(934,53331683172411),(935,1121528813870399686),(936,4612231017210728382493),(937,37783396492990287110930457),(989,1035923583082487945),(1057,8264925050529462878257),(1058,864786795631353905),(1059,126457662546031),(1060,1026942225639678146),(1061,113813011112078),(1062,116009685147786),(1063,131956831797359),(1064,33247747651866065744683025),(1065,4722659250934043238417),(1066,35667370426252419142180911),(1067,9150621011627119288416),(1068,9150621011629736509529),(1069,9150666047626010296409),(1070,932357836364963985),(1071,4722875425365827190801),(1072,4722911482203815600216),(1073,105565331505215),(1074,4722911454162846089241),(1075,436897547735801887),(1076,423374101181284366),(1077,8855473062466563088465),(1078,4722897969754994884670),(1079,564559297937638673671957897362),(1080,455617249380839685924370309218),(1081,614091105752709611690147807435),(1082,4722911482203211235383),(1083,100067437764751),(1084,1026940026280878283),(1085,68916778559838786648817806),(1086,468430992471277606),(1087,8412670175645416308881),(1088,68916594069877852527411339),(1089,33249260347934903160397866),(1090,941322697374941272),(1091,62126769504303),(1092,8855139778499468304443),(1093,114363101986887),(1094,932325396946477086),(1095,6825871834553210798168),(1096,101167351095319),(1097,453139857111976738960301637702),(1098,972895730904776839),(1099,571996609764141094021425430616),(1100,4722875442960160981009),(1101,12214345791),(1102,136354878636151),(1103,131956831281259),(1104,1117006520397512823),(1105,1013428126947156118),(1106,1080992019110232231),(1107,6419962392437028274190),(1108,12886327359),(1109,1085489020191482032),(1110,1035943925054292115),(1111,132506722082992),(1112,109962371203209),(1113,118211527385238),(1114,9150666050919041646622),(1115,4464621031426389229606),(1116,106109314777104),(1117,824254948606820487),(1118,113261912383542),(1119,3468267139272943017998),(1120,8892371093803075444872),(1121,4722929468561355661368),(1122,4612122903329330626591),(1123,74962293209726508034818248),(1124,1044962122311065775),(1125,559606930624056423382736355374),(1126,1121523864993988761),(1127,9187564043225575915673),(1128,963850593868234838),(1129,576496490458341424),(1130,96768768655499),(1131,563009333425307708),(1132,15033958529),(1133,86322065752122),(1134,80273610948732),(1135,864771402066083904),(1136,1008886590141939808),(1137,1040432681274695830),(1138,8412728729037776216258),(1139,1040449725382910154),(1140,37782879894063338901184538),(1141,74962292998031483535220909),(1142,8412728724089973891266),(1143,9150404751430072582169),(1144,14362312799),(1145,14362984543),(1146,13087506587),(1147,1085491219147604166),(1148,945870834471878810),(1149,12885418043),(1150,792729753295634571),(1151,9150548936445525671993),(1152,1040432131183337622),(1153,4169243410226689130510),(1154,1121530462063755417),(1155,9150593972441799458873),(1156,72845455328595368381579310),(1157,68915892985502365178314899),(1158,869293696008290350),(1159,14315123807345938333762),(1160,136353804115998),(1161,136351656632350),(1162,118761685434515),(1163,7932924192900087103622),(1164,14430003350),(1165,62128917250127),(1166,136352327721024),(1167,1116998272918937664),(1168,1117015865104982112),(1169,117660630048832),(1170,1085473625686343855),(1171,8658034718),(1172,136352327803005),(1173,1121524408642306150),(1174,1040449725382910094),(1175,869292043183980590),(1176,9187528005075795230806),(1177,16644833409),(1178,131951596937240),(1179,8412683685340961161351),(1180,117659421892654),(1181,7674777888649368436870),(1182,1035945575462789254),(1183,15369683039),(1184,1425471),(1185,516143),(1186,113261375381550),(1187,16107036702),(1188,14362894431),(1189,1040432130981970062),(1190,563012080190840880),(1191,13825335326),(1192,85766269542459),(1193,85769557909565),(1194,927847083804196911),(1195,15503745190),(1196,8892344067255361183910),(1197,136353267253343),(1198,136353804124255),(1199,6161743979463571816470),(1200,63228831621150),(1201,6913024030),(1202,1008869545362612320),(1203,7158124910807975280774),(1204,116560246309013),(1205,1085495065357689003),(1206,4058499894839288782862),(1207,596757225119620152176533700742),(1208,1035923583082487942),(1209,74962293209726508034556072),(1210,16107036775),(1211,16443138194),(1212,869295345141883022),(1213,14362271847),(1214,126454307012635),(1215,16711983288),(1216,132505715417264),(1217,72543814295617704243101838),(1218,16107552879),(1219,4722875425365827223599),(1220,123152752181295),(1221,123156980162656),(1222,544999333096251417),(1223,1080987070167130256),(1224,38690238458686994794610744),(1225,1040445877024571527),(1226,562985691710423069),(1227,16443408573),(1228,4243030393119402549274),(1229,1085497267669557424),(1230,4722929496600915484701),(1231,123151745146923),(1232,508960090515767313),(1233,9150670557827942441133),(1234,8412683687543608770754),(1235,563003286044147741),(1236,15906472108),(1237,8412728726839155589314),(1238,1121523865866666196),(1239,33249407921889691792883726),(1240,968391031765778567),(1241,8892357587952331268290),(1242,128107534688406),(1243,136347294523422),(1244,6530642832140206915598),(1245,4722929468561355571229),(1246,1040455773166289031),(1247,1013425378637856907),(1248,386275982495474803216956743709),(1249,4243246592293017018410),(1250,563012083009683516),(1251,563016481593065532),(1252,936862532081139847),(1253,1121502422369714342),(1254,4612231018861203963954),(1255,8744252145727787458607),(1256,36574359866791184122036249),(1257,53199193063014718004224026),(1258,11879669898),(1259,5050916748227246663339448310677564),(1260,563002184586190904),(1261,5387070839946763231283),(1262,72846488431799445993537592),(1263,1116976274834137143),(1264,4243246591742992531498),(1265,7121271973751182164124),(1266,72844901903755158689751196),(1267,1085473625417785500),(1268,1116988373153439787),(1269,38690090871222504912248857),(1270,8892357580805304344770),(1271,8486326530506415587462),(1272,1040455773166624934),(1273,4722929496601989488669),(1274,7342335626572483805222),(1275,309521584070567438007828676663),(1276,33249260347934903160397838),(1277,4722911454162846146608),(1278,8486326528305781686406),(1279,35667554709024130099240998),(1280,1121530463808970936),(1281,864757652734271518),(1282,4722875425365692997679),(1283,648580472641036335),(1284,4353683833214512390169),(1285,4464643520833666670617),(1286,35667554709024130099240982),(1287,869292046606532638),(1288,299617157061771050655619997721),(1289,5050914272049770234129337491775687),(1290,15369437304),(1291,103915594293390),(1292,96218677321870),(1293,8855446083207178027152),(1294,4058770143804695994415),(1295,950324400279535666),(1296,134704537428114),(1297,869298094457880745),(1298,132505044328590),(1299,125908511481958),(1300,127008761258150),(1301,113257818792014),(1302,1085491220020134095),(1303,596758432052740996849124180024),(1304,1080943079768596527),(1305,9150449786876590481433),(1306,123615100291544634567647238),(1307,968389382498336903),(1308,7084252354570109820987),(1309,68917073730266362789060802),(1310,68917073721256414755258518),(1311,136904768684244),(1312,52231164854320),(1313,1116976276444995642),(1314,37783396492999085888364600),(1315,1013428127551529110),(1316,68917073721254765286482070),(1317,1040449725315760270),(1318,977398780709625990),(1319,35667370430758769427669039),(1320,118211594215559),(1321,9187505493132019597506),(1322,8412728729038313029826),(1323,8412710712439907877058),(1324,7932924193449306013726),(1325,8412710711340798976150),(1326,118761685868742),(1327,4612231018861204095058),(1328,8412692696942356586638),(1329,864749956622573611),(1330,33248374904215516744040465),(1331,9150449853405299318936),(1332,1026944424931295426),(1333,936862535705477262),(1334,576496490391142429),(1335,9187577545776375971992),(1336,6715398548333900587023),(1337,698109623449935894),(1338,4722659250934244573213),(1339,391847254522282009),(1340,4611978784842115702810),(1341,828762948898046099),(1342,963832448100589627),(1343,4722911481653858385982),(1344,4612217503663067480126),(1345,127007620407462),(1346,391845605254864921),(1347,1121520016703504534),(1348,544971293200973880),(1349,1121523865061171383),(1350,4353940568632795340862),(1351,563012083009732682),(1352,1121528813870252208),(1353,423370802646433814),(1354,1085495068847743184),(1355,571997214079711165617330774162),(1356,72846340898429289400500397),(1357,1121523865061089449),(1358,423370802646458390),(1359,1040449725517127830),(1360,7674777888649368625296),(1361,114363102093451),(1362,4722911478904609554494),(1363,8486466158589753532610),(1364,5571448186699267104838),(1365,3468343704314898989073),(1366,3468343705964166430737),(1367,4353823445353052389407),(1368,8117531279314249793682),(1369,1085494518957400233),(1370,8596714223584733315142),(1371,1035925232752582790),(1372,8301998709602562228358),(1373,128104850071694),(1374,4722929486155689426973),(1375,544997684231815238),(1376,9187564043226314367183),(1377,1049453076279804105),(1378,38690090871215907842482201),(1379,4722861935459813744702),(1380,8301818543626697916550),(1381,118761685926023),(1382,114363102478471),(1383,1121530462130856089),(1384,8412692694193309008011),(1385,1085491219147604103),(1386,69521204589670402503540930),(1387,616567892894588977933727752392),(1388,1121520017039089872),(1389,8486331036855090659496),(1390,616559428347311871236395253830),(1391,562985691509047338),(1392,130307229155533),(1393,950360688727310483),(1394,1121523315976634537),(1395,1044962122311065769),(1396,1121523315976364201),(1397,70126220951341723301773506),(1398,1040455772629418119),(1399,1121530463808970968),(1400,936862535235461255),(1401,1121502422369616022),(1402,3468267139272943026201),(1403,932325396946477102),(1404,75264487744119317680521383),(1405,614085967264501865862003212471),(1406,544999334170386520),(1407,616563661100750440629039333570),(1408,596758433233287575521941274694),(1409,936862535503929483),(1410,35667259750294327170621519),(1411,770149625167831090),(1412,1121523315305275561),(1413,1040450275608510671),(1414,1121528814205984976),(1415,4612217505313207337022),(1416,576496490122706969),(1417,1121530462130938039),(1418,3947882487940049682479),(1419,117269494144196338226946082),(1420,4353683833214512390166),(1421,4353868498943659786262),(1422,1044962122311000233),(1423,576514084523606095),(1424,355818457503318033),(1425,436883250795986966),(1426,4353940565334864707654),(1427,4612217503662865915966),(1428,68917073725758914401157277),(1429,1013427025824710702),(1430,122105197422654854925770786),(1431,132506722107596),(1432,3468379731462650568729),(1433,1012661248707267142652369420298),(1434,1121523315976626377),(1435,132506990485680),(1436,9187564043226448634064),(1437,4722884455657577889854),(1438,828762948696940713),(1439,4280162597888548659282),(1440,1085495067505336465),(1442,118761685827607),(1443,7158129430352400441490),(1444,972895731106373779),(1445,4612231017211802476632),(1446,4219253740402591658496854679871510),(1447,833236304170303536),(1448,4722929496602325114940),(1449,616559425801557590876663201814),(1450,1026919683100868776),(1451,3468379733111917977614),(1452,4612230989720588869657),(1453,4722884457306241294398),(1454,1121515067826962569),(1455,616559429417641872169948921904),(1456,4722884457306845331518),(1457,1121523315238314134),(1458,616566985868164851538708725954),(1459,4612231017210594345010),(1460,136903694131257),(1461,7969961829223548510375),(1462,797207507151323195),(1463,972895730301067417),(1464,4058707085713667104838),(1465,68915893012521213693763723),(1466,1085491219280551951),(1467,4722875442960160981071),(1468,1040450275608019079),(1469,68916704772860842610278535),(1470,132506722107595),(1471,828762947153215635),(1472,8486326528305781686415),(1473,576949579437753854169768378502),(1474,132506654998729),(1475,1085463728873414798),(1476,680095224940453902),(1477,7121294492848293650486),(1478,4722929486155689361437),(1479,833236304170303548),(1480,1026942224498704541),(1481,12212194982943049449538),(1482,1121502422705299632),(1483,680096874207895578),(1484,8560329705972183711912),(1485,100616455241874),(1486,127008760782983),(1487,75264524651118265860980930),(1488,9187505488733838868674),(1489,788212407960920127),(1490,1040450275608289415),(1491,70126220951343373106135234),(1492,9187505488733100589209),(1493,1085463729074946190),(1494,4169459592354651783182),(1495,9187564043226448634072),(1496,136905372664009),(1497,932356186829086859),(1498,2287666513556038475805),(1499,1121523865061171353),(1500,1044962122311327951),(1501,75264155639668449299849369),(1502,9187518998982964994201),(1503,69521241478653850850771138),(1504,131953610055734),(1505,1121515068766748853),(1506,9039931532844889342146),(1507,968374537145409671),(1508,9187564044322335940742),(1509,8486322025257252274310),(1510,9187564043225576104141),(1511,8006855317922267128010),(1512,75264524628591471295561922),(1513,1085485721589465289),(1514,1040449725382910157),(1515,1117015867454570701),(1516,972895729025728659),(1517,8117513262166759915663),(1518,66498853124626031253307535),(1519,1049465169229701254),(1520,96218408665226),(1521,1040428282691272873),(1522,7933036814230610911367),(1523,52231164887096),(1524,427874953908863002),(1525,96218677100583),(1526,427877702755115056),(1527,4612230989720588845085),(1528,62871780481830024744353926),(1529,1121528813870399654),(1530,5276264235128024588326),(1531,6161707950666083065870),(1532,1049465171377447046),(1533,1035947225669755014),(1534,4353954082181329248306),(1535,113259361722383),(1536,113261375111214),(1537,136903761969247),(1538,33249260492067685570043918),(1539,3468343704315972804630),(1540,113260167282715),(1541,131951865233435),(1542,62265435670818484803797070),(1543,131950053392449),(1544,927847080649941007),(1545,106113140523066),(1546,52780853575704),(1547,797233348962942992),(1548,810742502202163314),(1549,8412584591307564245127),(1550,7121253957703337918578),(1551,98967590600762),(1552,8412526042313250930856),(1553,1491007),(1554,12416393279),(1555,98967590600734),(1556,508960089643147323),(1557,614056949576419838306195800094),(1558,544999333566079032),(1559,132506721845420),(1560,864790096045736000),(1561,37783396506510984550866994),(1562,9150634525731381903510),(1563,12416573609),(1564,1080977166776803345),(1565,824254950485901447),(1566,75264635363083714307678375),(1567,9150287705671201398812),(1568,72846340947976033335263408),(1569,16443400371),(1570,1040449725315334291),(1571,7933045822529712865423),(1572,8854874056227392274449),(1573,824254949143756935),(1574,15033810990),(1575,79172958330896),(1576,8486321992267675230262),(1577,68727060930590),(1578,7969961829223346929810),(1579,1040428282691043463),(1580,8412728724089973784721),(1581,96768768532615),(1582,824250548479680542),(1583,9187577558973266985127),(1584,123709890822174),(1585,96768768704678),(1586,945869184734249055),(1587,1085494519091962057),(1588,1121528814205984944),(1589,96768768688143),(1590,4353927050687087648830),(1591,72846193360509896266252482),(1592,72846193301957052991029393),(1593,62569069330520607659778214),(1594,74055119180119577168830658),(1595,4243246590093725286470),(1596,131957033476281),(1597,4722897969754390642735),(1598,70428415445186744212054163),(1600,1013423729169260689),(1601,8560117965864955469854),(1602,7969961820426247159943),(1603,1117024664621293736),(1604,1117015863091470423),(1605,1117015867252736089),(1606,70428415467721786926940354),(1607,16443482292),(1608,70428415436174596618125454),(1609,1080981022584717456),(1610,7896134288640320413774),(1611,1103483076057931942),(1612,1008889886528970839),(1613,9187451444437322227862),(1614,6752183951195412414550),(1615,1008889887065841751),(1616,1121502422503882782),(1617,12081062039),(1618,101167352152230),(1619,8486443636193032790150),(1620,10470252679),(1621,136905372336297),(1622,4612231017211601076286),(1623,35667112144808293027143702),(1624,8560298174177856389209),(1625,1121522216330772632),(1626,8855364996965891448886),(1627,3468267141471966306318),(1628,4612167936026263937053),(1629,2287666513556575346717),(1630,4611965274043233591325),(1631,7600878243190485016591),(1632,563013731270271036),(1633,4058576456583313965070),(1634,391847254522273806),(1635,4612217505313006010430),(1636,544988887534731344),(1637,9187564045974489211056),(1638,74960522106096258035064984),(1639,128106460790951),(1640,563003285641355293),(1641,927820696397815889),(1642,7600761199081552486428),(1643,130303940485286),(1644,68915413320611904489668742),(1645,828762947891355783),(1646,328070421641610022747772854963700692598918),(1647,869298094457921712),(1648,75264635363083714307678358),(1649,7158129430351393734795),(1650,70428415458710739180142726),(1651,68915892994512863035252908),(1652,616567892451844588970341572791),(1653,9150652541780165492904),(1654,396364600662548502),(1655,564558995337230871942604849302),(1656,72844901899249360240484494),(1657,8265105201110352314448),(1658,69520023853918002529812648),(1659,69520208325863988520140968),(1660,16175112368),(1661,15503769766),(1662,1035941172315086919),(1663,1117024664486740134),(1664,596756922039412339352549040271),(1665,16643956766),(1666,4612231017210728374301),(1667,8265069165717538734161),(1668,7674777880403098353694),(1669,932341339932188702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400953,get4 s2400953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29f25a1c0991391 0xe745244a7d888e 0x8540d1864107ba 0xafc37982a51216) (w 0x242e121823d184e 0x1bb448581091a11 0x19ac1f686eb14fa 0x30a447d86ef0492)) (q (w 0xd4611831707c6 0x16c138490b9282 0x119432085491516 0xc5c084835f06d2) (w 0x23ec121857b1846 0x9c61ad8941006a 0xd6c138845d0dd9 0x17ec2fa83df07ba))) (q (q (w 0x2d0c07480d1062e 0x99c14f42719282 0x9c410a8d0b1493 0x90c11e8c27057e) (w 0x308c18b80351282 0x9ec150427191f6 0x317c45a4a7d8baa 0xa94150819104f6)) (q (w 0x309c15f88e30af6 0xc5c01a8243047a 0x22d6611894111f6 0x30a613883df06b6) (w 0x30a410a829d1a15 0x8f461382bf04e2 0xc5c01a89410486 0x1d32138c8fb1846)))) (q (q (q (w 0x1414291429d9216 0x2aa445a474d834a 0x1bf46818afc916b 0x1682485c31701a2) (w 0x2a2c2a48633096e 0x12de15f8ad90926 0x12dc376835d1169 0x17ec2fa85131216)) (q (w 0x309c2bd8c2301a2 0x250447d8243047a 0x9c4375829d0dde 0x2f82138c035062e) (w 0x43c00184b7804a 0x57467f8b130926 0x238c14f827b04ce 0x1bbc13886f5034a))) (q (q (w 0x309c15f857b053a 0xd44a08243047a 0x9c647d8c23062e 0x308c2d0c1a519fd) (w 0xd44a082430af6 0x340c2e448b591f6 0x17bc45a86f50a5a 0xc5c37e80d10bea)) (q (w 0xa7614e86ee81a3 0x13fc14e48b5862e 0x6941088c911516 0x344138829f042a) (w 0x90c11e8c27057e 0x308c18b80351282 0x13fc45a429d91f6 0x34414e827b1626))))) (q (q (q (q (w 0x2504121823d184e 0x23ec6118317006a 0x14b441e40d184e2 0x444b342719052) (w 0x63c60d800d053b 0x198245ac23d0486 0x207c003800d0022 0xdc61b885289217)) (q (w 0x3292554cae904c1 0x16743fd4c1b830a 0xef45974c278fee 0x283c47d4c298b0a) (w 0xc5c01a894101a2 0x2354012809c806b 0x32408640d1843e 0x23ee01a86e2862f))) (q (q (w 0xc0c14f819b183d 0x283e01a832b0602 0xaa414c8cd7145d 0x283c5ca89250f22) (w 0x32c12585f50bde 0x1a64084878108f6 0x1e4a507c03501fe 0x2492517c03519a2)) (q (w 0x28bc35f4c7f85da 0x1e043c1847b141e 0xd407f81090d32 0x28be66b8588941f) (w 0xec44d44c918496 0x7e41ae877f11ee 0x1e245fc892519da 0x162464881a50532)))) (q (q (q (w 0x92c62d80e90b16 0x249267fc0350f02 0x25e46738c1f0502 0x26cc04e844519e2) (w 0xd420184fd09fe 0x11160af824b19f2 0x24942eb82811211 0x66c14c84731486)) (q (w 0x283c2228c9119fe 0xd408480ff0f02 0x4c1258c5b03fe 0x308c06280cd0016) (w 0xa6446a8708888b 0x283e1258c5b006a 0x17ec2f78b8d0f05 0x3232648c0350d7e))) (q (q (w 0x26cc0878ce9086a 0x32440ae840909fe 0xf8c0078097034a 0x1c243c9821b0b0e) (w 0x7ac0fc83031212 0x6240c18cf111d6 0x316c67c81ff006a 0x111450789250496)) (q (w 0xdcc21084689923 0x103c20184ff1366 0x33ac2498b1299ff 0x43c67f858b0b12) (w 0x6940078cf902ba 0x23540cd8c1f0502 0x32441258c5b0e12 0xd42228a0f124a)))))) (q (q (q (q (q (w 0x340e1c8803e99ff 0x152c1ac848d1625 0x340c05d8389081a 0x23410e804d185e) (w 0x316c67c810f02c6 0x23540d2819b001e 0x11e46684d098496 0x1e042eb879119a3)) (q (w 0x1e0c68481070246 0xc0435f879319fe 0x23540cd8c1f0502 0x92c62d80350e12) (w 0x32442228a0f124a 0x100c0b144459846 0x33e46774a0f880e 0x308c0cd84450496))) (q (q (w 0x45c5c68c149923 0xd418f85fb0bde 0x2c4bb4b8d87c6 0x283c27f809d0bae) (w 0x2c41508b8d02c6 0xc0c48487930d7e 0x32440c48cf111d6 0x92c0ff8035124a)) (q (w 0x308c0d1819b088a 0x242625c8a2c91d7 0x19b44c08b8d87b2 0x58c60ac58b0e6a) (w 0x324667c8095141e 0xd7452180f119d9 0x1e02521c0350d32 0xd43c48a43186a)))) (q (q (q (w 0x337460287809487 0x2c40b1809d001e 0x17e4521858b07c6 0x1d43c48cf90bf6) (w 0x309464880350efe 0x1e4c2ce878e9487 0x55c3c184870b9a 0x268c3c885611486)) (q (w 0x339c164869919e2 0x69447582a9184a 0x17d42f7819b0346 0x23ec1258cf9006a) (w 0x268a475cc23088a 0x33e46738d0103de 0x87c10d82a50496 0x23ac1524a438496))) (q (q (w 0x2e8a602c4451846 0x1624058809d000a 0x290c6028ce703de 0x86c611844519f2) (w 0x92c47588d5043e 0x111461188eb15e6 0x23ae12b8a22888b 0x2502511c1070541)) (q (w 0x12cc2344445888a 0x206c2ce88229487 0x440bc4af3903e 0x2e8e2858007001a) (w 0x34602c01102e5 0x10d42d44c25831e 0x1a1c1f687e49923 0x20ec2ce883699bb))))) (q (q (q (q (w 0x33b62fa8bfc99cf 0x1dd231cc6270c71 0x90c1984cef8b3a 0x10fc25d4cf185b2) (w 0x15241c48ac299ff 0x2efc19e83d89587 0xf7a680c4ff177f 0x133c2714d09805e)) (q (w 0x343e27186f89a1b 0x295a688c465021d 0x11b423889190702 0x29665e38a5894af) (w 0x176a66dc02719b5 0x43a689c389070e 0x162268ac493094e 0x2af435a4d178ac2))) (q (q (w 0x346e083868e9a33 0x2ad268ec22f0cd5 0x33ac6174d1f86ba 0x348608482a099d7) (w 0x2bf2691c1a5053d 0x1d145454d2588fa 0xa92694c5451a4f 0x271c37e4d2b8216)) (q (w 0x34be3a185da9a5b 0x10d45654d318baa 0x1a62699c7430b52 0x12e41ec4d35806a) (w 0x1344269835906c2 0x11a425983d89a6f 0x3400886929a73 0x34ee35380070d4e)))) (q (q (q (w 0x114e2fa84530295 0x4400680070cc9 0x1c0ba4d3d9026 0x1c38b4d3f8022) (w 0x35063ee8011001a 0x293a174c03505d1 0x293e2b985030b76 0x350e2bb85731049)) (q (w 0x2c162d985031609 0x141a6a2c0350275 0x14e45cc4d478a06 0x2c5601a8b149733) (w 0x154a6a4c07d12d9 0x1d6a6a5c1d70ae6 0x27fa6a6c0350632 0x353e18c85bb032a))) (q (q (w 0x35460bf81af11a9 0x1a8a6a9c5bb1051 0xa426aac0fd01de 0x1dba6abc2650b6e) (w 0x13ca6acc75b03ae 0x1c4704d5b8c12 0x27fa6aec00d0022 0x32124ffc0350b6e)) (q (w 0x872642c0030012 0x357e001802703c2 0x1a6437180f10f01 0x1a5c07887649ac3) (w 0x1ffc6ae4d639aaa 0x4400386429abb 0x30626b2c80f001a 0x6544b64c198022))))))) (q (q (q (q (q (q (w 0x19cc3c486e300fa 0x1a0c03e86f69acf 0x11945d34d6983ae 0x35b603e813a9ad7) (w 0x162a6b7c4450bf9 0x13ac1e74d71880e 0x2c3e01a8b0e9ae7 0xb9a6bac0fd0525)) (q (w 0x15043a54d77806a 0x35ee04587d89af3 0x21a26bec26515bd 0xc4447d4d7f80fa) (w 0x360e01a85fc9b03 0x36162db85bd0fed 0x2b61c580ad0079 0x1446288850d0ba5))) (q (q (w 0x211651888450f4d 0x4ec3b781951049 0x15cc3f04a31841a 0x15642834d878af2) (w 0xd742ba83cc9b13 0x299e0c48a669b17 0x36631080d90239 0x1bb208ec07d0291)) (q (w 0x131c315462180fa 0xbe617c82fa9b1b 0x2c3a17dc97b0bf9 0x131c3224d8f8096) (w 0x132c6c64d918996 0x2bb60d38aec9b1b 0x6626c9c5730bf9 0x3656104820b0036)))) (q (q (q (w 0x365e2918abb0a99 0xf7a6cccc270bc5 0x24c4c94d9b80ea 0x367e2b38b0e9b3b) (w 0x36426d0c0970439 0xe844264da38002 0x17942e183249b4b 0x23c1d083dc8b87)) (q (w 0x184e09986129b4f 0x175a6d4c223036d 0x23fc5444dab894e 0x1e6c17a80350ff2) (w 0x36be01a83249b5b 0x1b226d8c2f50c0a 0x7bc6174db3825e 0x10542c44db598d2))) (q (q (w 0x36e63028d829b6f 0xbec506814305cd 0x361417a8605006a 0x19ea0a1c7f704ca) (w 0x24c217dc4050db6 0xc1e25385db060e 0x189c2cf864f083d 0x75409885950b32)) (q (w 0x167e17a8adf1aee 0x28b455384d117a1 0x189e3da87ef0806 0xbec28084c51389) (w 0x167a17dc6270fea 0x140c0a182ad0556 0x1c643f687f10ade 0x9946c286ed0f36))))) (q (q (q (q (w 0x52a0a1c7650fee 0x5c407c82950036 0x167c0ec81d50262 0x1fb40258adf1aee) (w 0x99417a80350e32 0x7666d8879a82e3 0x50c0b88513060d 0xaac15786a30fe6)) (q (w 0x76415488ff055a 0x1d9437687f71b0a 0x50e3c0879b05ea 0x1c6a0b8c2b11b61) (w 0xfdc55341d98606 0x167e01a89d2860f 0x1b2238cc4031521 0x1fb601a814f1976))) (q (q (w 0xa5403a81910431 0x74c3518d630a6e 0x4bc36482e5029e 0x361401a87eb1aee) (w 0x14de3b287f704ca 0x23fe0258a810fd5 0x92c3fa85670fe5 0xd4583821c938b)) (q (w 0x76618081d893a7 0x24943fc8cab02c6 0x25458c82a90566 0x1fb43518d6313a6) (w 0x1f5c3b282650dda 0x1fcc2b387f50ae2 0x1fe42ab8d988fdb 0x1fb420187190b12)))) (q (q (q (w 0x15bc3eb87f50fe2 0x27143f985710ace 0x1e043b287f71b0a 0xaa450647ed8bd6) (w 0x1fcc2b387f5124a 0xbdc364814f1ac6 0x1bb401a87ed05da 0x1e043b287f71b0a)) (q (w 0x4bc0ab86c88fdb 0x363c173c2e7138b 0x99401a824b0fea 0xb9c29b49d38eca) (w 0x9946c2803513a6 0xb9e3c087650fee 0xbdc364815711fd 0xd46c287ed05ce))) (q (q (w 0x1bb40a187810eca 0xb9e0e982e88287 0xc9229bc2f71aed 0xd465e47ed851a) (w 0x9dc13a892491ff 0x1fac3088b6c93a7 0xe441c5858a941b 0x1fac30883268717)) (q (w 0x9c5ef4a81806a 0x2c663078328960f 0x29d25b6c8ed0a01 0x150c6204a758c22) (w 0x266601a89989977 0x286e4258a1b07b9 0x2bd6097803515e9 0x17f20a1c1430ff5)))))) (q (q (q (q (q (w 0x32f601a85bb0aee 0x1fca6c7c22d036d 0x36a43fd4dbb8ae6 0xd45c74dbd8f36) (w 0x370617a86051b7f 0x10ec54c4dc38f36 0x24c45008c2f0bb6 0x37163f887b50fea)) (q (w 0x36f46e18cbd1b1e 0x1d1c3b2804b1b5a 0x32f63fd879b0c0a 0x36e26ddcdbb0e8d) (w 0x36ec3cd87651b0a 0x36e60a187810ff6 0x14e45538a530c4d 0x1fd433d84151ae2))) (q (q (w 0x6dc111822d0456 0x36b46dc862791e6 0x1e043da87ef197a 0x1e6c3fd81430e8e) (w 0x14741bc8508997b 0xeec1ac43798a32 0x2ed21ddc5891302 0xd41724509806a)) (q (w 0x35c228ec26505cb 0x50c6dd4dad84b6 0x184e09886129b73 0x180c6dc8d851b05) (w 0x1fec3b2804b0fd6 0x266c3fa4db98f02 0x294a4cdc5570ab2 0x27141754dbd89a6)))) (q (q (q (w 0x1d9413286ed006a 0xbdc4cc42eb8fee 0xbac0eb87f28ecb 0x50c3a387811b72) (w 0x8bc33d4143997a 0x21c041861685d7 0x32f66b186ec938b 0x162a1ddc4390775)) (q (w 0x18441924db98806 0xd454487f89b87 0x371e3c087fb05ea 0x1fca636c03518d9) (w 0x1c426e4c7f10ade 0x28a42a683710b06 0xeac28288d51192 0x329414f8103030a))) (q (q (w 0x1ed46e481a511c6 0x16ac6364dc98286 0x31b46e48dba98db 0x1fe43c087eb0096) (w 0xaa415d86a30fee 0x2e7a636c7f91b8e 0x2e7e2c4858b0ac2 0x2e7c638c40d18e1)) (q (w 0x36fe3088dbe9b77 0x36fc3f54dc785ea 0x36fe3c087fb05ea 0x1e043fd82f51419) (w 0xaa459d8dc4941b 0xd43f98a0d064a 0xbd43f586110096 0x1fdc63687810ff6))))) (q (q (q (q (w 0xbd45404dc98af6 0x1e02540c7810ff6 0x316c1d54dc79b8e 0x694471829f11aa) (w 0x316c5b087f098b7 0x12c01a87b51b8e 0x1fdc3c087eb0c22 0x1fcc2b381430e8e)) (q (w 0x1fd454082230ff6 0x28343cd4a819b92 0x37142bb8b60941b 0x12c01a8a0d1b7e) (w 0x31b43c087eb0c22 0x28143cd8a810fee 0x1fec17a87eb0c22 0x28163cd8a810f02))) (q (q (w 0x2be2506c03516c1 0x2cea540cc5f04f6 0x36fe3f88c6d806a 0x1fda6e3c72d0fe5) (w 0x3fc4684dc98b56 0x2b9e0e68ae69b97 0x104e29d84130b15 0xb3c29f84a90bb5)) (q (w 0x373626284e28953 0x373e13b827d053d 0xd43f8889d1b8d 0x1e6c3c087fb0c0a) (w 0x88c1548c5a9b8f 0x181401a81b7064a 0x1ed46e38dd185ea 0x50c3cd87810ff6)))) (q (q (q (w 0x28b426288d69b8f 0x1fbc183899b094a 0xaec35188f30f6a 0xd40db83250446) (w 0x1fec17a8605140a 0x371c3fc879b0f02 0xaec4ec48d78fe6 0x1fd42ac8d989337)) (q (w 0xbd430287f311ae 0x1fe43cd87810ff6 0x1ed43a38dd10e8e 0x1e6c3c087fb0286) (w 0x276617a82e891af 0x1a8a6c9cd930fe5 0xc9433d82bb02b6 0xbd430280350e52))) (q (q (w 0x28143fd87f911ae 0x36fa351c7810f36 0x1fec30287b51ba2 0x1fdc3f9879b0f02) (w 0x273a46bc1430e8e 0x10546e285890a06 0x8b433d82a90fea 0x6dc39483250446)) (q (w 0x181450280350fee 0x1e6c3c087fb05ea 0x235c3f985730d46 0xc1c52982fa91af) (w 0x1fec17a87b50fde 0x1ed44798dd10fe6 0x1e6c3c087fb140a 0xbee0a186a311ae)))))))) (q (q (q (q (q (q (q (w 0x1fec3da87ef0c4d 0x1a8c46b82fb0e8e 0xbee502879b0f02 0xa92313c19b1949) (w 0x83c0a5819101d2 0x1d1e0408cc28d47 0x2b6a46bc5ab0b91 0x273e16485390496)) (q (w 0x25d644f89751049 0x281641885710fc9 0x20f26ccc2b10d79 0x44a2d7c5af0b6a) (w 0x2fbc35a4dbf80fa 0x37162b98b5a97df 0x117a6e3cb3b1065 0x315a6e8c3350672))) (q (q (w 0x36042fe4c578132 0xbfe31c82fe9ba7 0xd6231cc35d10a9 0x16f45574dd5874a) (w 0x7e40f88c68955f 0x644022820e83e3 0x376603e814a9baf 0x1b940558c110295)) (q (w 0x37760588b869bb7 0x19a26efc0750225 0x159c3f14de180fa 0xe4401e4de38ae2) (w 0x19e41f486849bcb 0x15dc3ef4c399872 0x11e441c4de78af2 0x37a627984f107ea)))) (q (q (q (w 0x200a6f5c49f0bad 0x18044024ded9b8a 0x10e41c684ac9bdf 0x87a6f8c5d70baa) (w 0x32fc3704df3838e 0x37d648d882e997f 0x1a5a6fbc0751989 0x1a6a477c9df11de)) (q (w 0x1a3a4efc9df1466 0x28ce2238d6301e6 0x37e635085710d55 0x87a6fdc0f1180d) (w 0x34fa6fec2450336 0x4a269fc18f001a 0x15dc4fc40e781ce 0x306640d8c1893f3))) (q (q (w 0x1d1a6ffcc3909e9 0x16c02147478456 0x38060b9829e8087 0x380e3cc80810ce9) (w 0x20aa702cc070e2d 0x20ea6e3c83d1b8e 0x1912703c6d305fa 0xa92264c4cd0992)) (q (w 0x4bc36244cd97ee 0x52c07484cc97ef 0x382e2da86d49c13 0x1afa706c1a11949) (w 0x14e42ed4e0f957a 0xd0c19e85209c23 0x24c0d480309c27 0x1a22018c0370206))))) (q (q (q (q (w 0xde3458687195a 0x329270ac4cf0da9 0x5dc7004e17838a 0x27a64f488329c03) (w 0x185a70cc3990aa5 0x1f926ebc2a51bae 0x22446bb4e1b8b56 0x16bc6e487f89c3b)) (q (w 0x387e07f86409b93 0x190a31cc5bd0c71 0x1b5a710c00f0026 0xac43f34d999b32) (w 0x16d44144e238ec6 0x1b224bdc97b0fe2 0xc3c1934e0b9c16 0x1bf42d686f49c4b))) (q (q (w 0x1c008865c9c4f 0x70c3dd4e29801a 0x161c0fc8c2e8387 0x38ae48f85fc8f77) (w 0x161a552c5771549 0x7a469f4e2d83f2 0x1bec2db86e09c5f 0x16dc2d9876c9c63)) (q (w 0x38cc6a987729c67 0x38d65ff820c9aa7 0x1be2615cc2b0df9 0x32e437e4d1d9a3a) (w 0x38de3c888410dae 0x13d46698abd19a9 0x33560978b2099a7 0x38e630686031075)))) (q (q (q (w 0x38ee3c681d7105d 0x74608381d11445 0x38f60c2818904bd 0x38fe3bf808b0dc5) (w 0x1e32720c13b0dc5 0x16cc4124a07940e 0x1f8c11786789c87 0x35366a6866e9c8b)) (q (w 0x1a1437c8c0b1641 0x36ce6d987809c8f 0x1a1a724c5731959 0x11ec2da88371342) (w 0x39366ec867a9c97 0x58a727cdd90d11 0x38a2728c33104b6 0x30240a34e29902e))) (q (q (w 0x39560458cc49ca7 0x1f9a72bcdc90bf9 0x1e4272cc6a1090e 0x121c4854e5b890e) (w 0x19ac4d086f89cbb 0x398603e86729cbf 0x398e35984871081 0x52a72dce5b0d31)) (q (w 0x3c46ec4e6597fe 0x399e26786d69bb3 0x39a636384cf0fd1 0x39ae359847b0ff5) (w 0x1bb2733ce671081 0x2ea736c67b023a 0x32546064e6f83f6 0x32565078588981b)))))) (q (q (q (q (q (w 0x46a5c4cbff1711 0xfa442d40338066 0x13b427884f31cb2 0x39c623d86a88237) (w 0x3292739ccad1831 0x4bc06b4e759b9e 0xa840d4810e9cef 0x368a73ccadb053e)) (q (w 0xfc404180870262 0x1f6c3f1814b028e 0x19aa6d1c7af0e2a 0x1ad273dc9431bf6) (w 0x39ec0a989431bf6 0x54c7324dfb87d6 0x250c3758c0d01e2 0x13d46fd8117088e))) (q (q (w 0x169c2564c0d899e 0x280429c8d271516 0x37ee6e4897b170a 0x392a73dca1516a9) (w 0x13b46fd8e0b02a6 0x37ee1f18117088e 0x250c341807d1989 0x3c44a18b4c9c17)) (q (w 0x1e42ef8e189cfb 0x1bdc0eb88a7062a 0x1e637183c103fe 0x1e418ac5730ded) (w 0x88c1f9890f0c8e 0xe140a983310cd6 0x39f437386f10d6a 0x37ec1f184cb098e)))) (q (q (q (w 0x2d322efc4cf181a 0x177c27a464781e2 0x243e16485ae8bbf 0x191e27a83e30c8d) (w 0x250c60685df121e 0x1bec18a8cac921f 0xb2448786fd1286 0x20fa18ac4f10bbe)) (q (w 0x301c3f445df8b6a 0x15cc41a490f81e2 0x13d41f18b4c981b 0x177c323890e969b) (w 0xc564a183150dfe 0x2a822efcba71515 0xa7c4f684ad06c2 0x349c545827b0b4e))) (q (q (w 0xb24500853902a6 0xb140c28d289bf7 0x9540a989e29a53 0x95c6558dc893c7) (w 0x6144f18e4a9c33 0x111c70c82c50306 0xc524f1c47b062a 0x301c7294e1988f6)) (q (w 0x37ea729c9431c97 0x9ec7288e790026 0x280429c8d270502 0x368a6fdc2c912fe) (w 0x6fc27884f5185e 0x301c652877f038a 0x614078847b121e 0x250c5a682c50306))))) (q (q (q (q (w 0x38644f180f108f6 0xcc418186c8921f 0x1fec3c0825111fe 0xbc2c049e38e36) (w 0xcc25a6c2a508e2 0x4ec679822303b2 0x1fcc3fa808b07d2 0x33ce27687810fae)) (q (w 0x4ee03e822f0275 0xc24198825502c5 0x152212ac183030a 0xb2458985d5092e) (w 0xcc40f981409b47 0x7dc1984e198606 0x25b4181869483ef 0xcc234acbff02c6))) (q (q (w 0x22ba716c2511c5a 0x12c41ac846f0a3e 0x39e60c5853504a2 0x1a2212ac15304a9) (w 0x121c42d88330276 0xc0466c4e7d9cb6 0x39fe643893a99b3 0x11ba740c6bb08dd)) (q (w 0x3a0e01f81cb071e 0x3a0c04780630175 0xd4c2584e83922e 0x58c1808cde9d0b) (w 0x2e82743c18904be 0x2b045e68a8b0686 0x14e42ef4e898a72 0x177e16487b519e6)))) (q (q (q (w 0x14e43a784651515 0x3a1c34a800c99e7 0x1b743634e8b83fe 0x3a363bf87e91812) (w 0x1f844178d0d0da1 0x301c7464d0d906a 0x381474581531a1a 0x361c2ef8d2119e6)) (q (w 0x2b6c4bf894309da 0x14140c882c903fe 0x343607489cb0056 0x54c3648db30db9) (w 0x37ec3fa813b0cf6 0x7fc3fd87810fe6 0x2b42745c94309da 0x16a40b98b1308c6))) (q (q (w 0x3a1c20d898f0692 0x197a746c02b1276 0x1c2446e86651972 0xe840478a4a9d1f) (w 0xda474681531d1e 0x1c047458d2119e6 0x2b6c01585051a1a 0x45c27681ff1396)) (q (w 0x33ce164897f121e 0x3932686c93b1cc9 0x1e0447f86c902a6 0x3432748c9430ff6) (w 0x14a46d1825b0b06 0x1414748810b08ca 0x9ec5ca8b130baa 0x32c14d826b04ee))))))) (q (q (q (q (q (q (w 0x7fc1648cf304c6 0x33ce074890f1286 0x242a686c9431cc9 0x392a6d1c7391ce6) (w 0x20a2725c94302a6 0x1f5a732c5ab0b5a 0xc0c5b94e73980e 0x88c67c833102c6)) (q (w 0x20ca5b9cbff12da 0x392c5b94e379c6e 0x361c73981091c0a 0x243c08b894309da) (w 0xc0c66c4b7381d2 0x160c2be8331192a 0xda45dc8a271276 0x250c0ff8e4d0212))) (q (q (w 0x1414074890f022e 0xf622bec5130056 0x147c0fc89a90736 0x96c6d685890662) (w 0x6445b9857d080e 0x1a5472e457d8056 0x13b40ff8e871bfe 0x33cc0748e4b022e)) (q (w 0x1a560ff89850322 0x39341b48e7f1771 0x51a5b9c94303fe 0x239a66cc1531b66) (w 0x1aec2348c87097a 0x33641b48bb9144e 0x144c2be869516e6 0x7fc14f8adb0056)))) (q (q (q (w 0x33cc074890f1286 0x3a4686457d8a0a 0x14144f88e4c8d2b 0x52c03e803696e7) (w 0x121c72740379286 0x2dcc6a180369a1b 0x3a448789430d2a 0x38162be829919e6)) (q (w 0x2972727c0e91c95 0x152c5e9835f1302 0x393c6d68cd913e2 0x243c4a18e0504b6) (w 0xa642828cf301d2 0x13b473e4a5d8afa 0x3a401b4e05822e 0x20f201bc1ff130a))) (q (q (w 0x8c05d4e4f8b66 0x18c27a83e307b6 0x54c74783a1011e 0x26144a18da3049e) (w 0x16cc6cf406383fe 0x216441e88331cbb 0x396c731848710b6 0x42c72589f100c6)) (q (w 0x297401b8cd90212 0x14142be82bf0532 0x243c08b894309da 0x130a01bccf301d2) (w 0x5dc3988063826e 0x24ec19e835f08ce 0x13c427a84c507c6 0x16ac344457d8196))))) (q (q (q (q (w 0x15f252ec68710b7 0x2dcc726810b1a1a 0x7fc728825b0d2a 0x243c08b894309da) (w 0x337c0c6829701d2 0x32c135829b1b9e 0xe84539805c852f 0x54c0858e8f1ca6)) (q (w 0x3a1c66c80b3015e 0x62466f81df052e 0x32c14d826b1b9e 0x7fc0748cf3006e) (w 0x243c08b894309da 0x11c46478df0806f 0x33c06380d31c32 0x349c73d826b0a3e))) (q (q (w 0x2a042e08e8702c6 0xb2415282a112fe 0xb2453e8d268167 0x1f941f58686852f) (w 0x160c5508e348afb 0x9dc5ca822304b6 0x350c002802f04d6 0x250c0ff85391792)) (q (w 0x2e41df46958322 0x62413b8563172a 0x2e841358c9d00ca 0x11bc06984bd096a) (w 0xb24150891908e2 0x29cc74585de94e7 0x2a0405981a90a3e 0xa9428282970d2a)))) (q (q (q (w 0x7fc164897f0542 0x337a059c94309da 0xa844a182771372 0x2ffc6c382a50322) (w 0x38b41ab8b548bbf 0x11b429a851f0962 0x14213897108e2 0x7fc2ef826b13c6)) (q (w 0x45c48780b309da 0xdc15282a104c6 0x15cc10445df8a0a 0x29ce3c087f303ae) (w 0xe8447385831771 0x24da5b9c1a9193a 0x29cc5b989711702 0x9dc1338cdf0446))) (q (q (w 0x14140c881ff031a 0x109c54f897094e7 0x29cc13589e3000a 0xa8413182a503fe) (w 0x11c428f858694e7 0x1406981f912e2 0x9dc13589e30612 0x177c12d81530662)) (q (w 0xa84152826314e6 0x243c01b894303fe 0x11bc21889ec8bbf 0x2a7c1b48a271542) (w 0x1fda4f1c9190a26 0x1fec3f987f91c92 0x14144f8871e94e7 0x323e1e884c296e7)))))) (q (q (q (q (q (w 0x2dcc2c08c350b16 0xd5c1a98b5504a2 0x11b41c084b10872 0x2c06780d308e2) (w 0xe065cd82a7000a 0x11c4258c51f0b15 0x39e41a98421082e 0x278c6c38da304a2)) (q (w 0x45c4a184ed03fe 0x278e28285351232 0x147c23988851681 0x39e4210847108da) (w 0x45c4a184ed1b46 0x2dce4f189190a0a 0x101c54f84271d05 0x2dcc2b98d871a7a))) (q (q (w 0xe040d489e304b6 0x278e2768117057e 0x94423784311531 0x30d46d1802f14a2) (w 0x24644f18d4312e2 0x177c15f8a730702 0x2cc4a184ed03fe 0xe0608b890f006e)) (q (w 0x177e41d8cad106d 0x13c427a83e91cd1 0x278c2ef8e6693c7 0x38146ff45df89e2) (w 0x243c01b80b30702 0x399a4f1c943022e 0x54c08d85df090e 0x243c01b80b31286)))) (q (q (q (w 0x7fc1c08985022e 0x54c364411b93c6 0x4ec278867b099e 0x1e043f98c8b0fea) (w 0x3a022efc4ed0ff6 0x46c4f1c369144e 0xe042ef85050a26 0x45c48780370166)) (q (w 0x4ec41c411b9286 0x177e3c886891066 0x177c528ce650bf9 0x243c01b80b31286) (w 0x7fc1c08985022e 0x75c41a4a738236 0x29447334a998f26 0x1b744194b7389e2))) (q (q (w 0x398c2438c3f025e 0x29cc0a98b731cb6 0x2cc1c089850236 0x45c4a181ff006e) (w 0x36944734037921e 0x2ee435d8c871616 0x15342898369144e 0x20cc72e88388167)) (q (w 0x1e44420883d1056 0xe0628989e28237 0x2e6c5c08d0913f9 0x2e6c01789fc921f) (w 0x29ce23789e3915a 0x162a5b9c1851c19 0x61465281c5110a 0x221601b82c504ae))))) (q (q (q (q (w 0x1a2c33985591a8d 0x336634186850d0e 0x1f44d08e3b041d 0x46c664886b19b2) (w 0x250c276825515f2 0x22144278187022e 0x32940c881ff16e6 0x221601b82c5030a)) (q (w 0x33664fe88ad08d9 0x1a2403e814b01d2 0x67c0e28cb11516 0x2dcc0c281ff194a) (w 0x250c12a8473058a 0xdc4428487058a 0x20aa01bc11709da 0x148212ace651c9e))) (q (q (w 0x2ddc6a048858a1a 0x9542fe4b779c52 0x33ce1628b729963 0x1f9a684c5ab1071) (w 0x16cc4134d0d9c36 0x1f7c2d987e49a83 0x368e1b4846e9a8f 0x30126d2c1d705d1)) (q (w 0x3016006818f000e 0xcc26f8cd430bf9 0x37fe14f8adb037e 0x292c702c33f10f5) (w 0x54c35a4e0d86d2 0x13c41f584cf0cd6 0xdc37586ff09ea 0x2b6c6218ad49c33)))) (q (q (q (w 0x386e2a285430a72 0x34745ff8e410ded 0x386c6874e499286 0x1bf41648a8b0bae) (w 0x11cc23d86ed090e 0x1bac0ff86e91c32 0x2d8437d4d0f806e 0x1ad40a98e4896c3)) (q (w 0x386c37f8d0f099e 0x1bf41648a8b0bae 0x11cc23d86ed090e 0xdc0ff86e91c32) (w 0x30bc12b8dfa9a1f 0xb2429c8e891c5a 0x1e41f98b929bf7 0x131c0a982230cd6))) (q (q (w 0x13c47288b950996 0x34a456d8cf709ea 0x7fc6fd86f50aee 0x1b9c379811709da) (w 0x343c01b86ff0de2 0xdc72f40798592 0x1bc40a98d188de3 0x1e601b80790dfe)) (q (w 0x2b6c6218b4912ed 0x175c5458dfb0a8a 0xfec74646f18592 0x12f44e5835911ce) (w 0x2c2c4bb846f0842 0x18a46bc853f06d2 0x1bc416485d71516 0x15b44a18b609693))))))))) (q (q (q (q (q (q (q (q (w 0x2d2437a86f10df2 0x1e4239847b0dda 0x45c37986e91a1e 0x1e601b81ff09da) (w 0x60c12b853d185d 0x2d2655089f08de3 0x332437683e306d2 0x7fc6798505062a)) (q (w 0xdc03c86fd090e 0x26dc46b43159a1e 0xc546d6852b0df6 0x1e437e84871a1e) (w 0x2a9437a4315806e 0x1e437e8943062a 0x32b437f4315806e 0x15b44a186fb0dfa))) (q (q (w 0xdc03c83150df2 0x1e62bb8b60806f 0x26843398cb90cd1 0x302c36e86d2862b) (w 0x20ec3c6882f029e 0x2a9655e86d091af 0x1a2a5b0c835029e 0xc5618a87930276)) (q (w 0x293601684651499 0x39b25c9c26311fd 0xf82687c9431b66 0x34a603a8d199c0a) (w 0x37ec5458d6b052d 0x1ac26b5c74f0a72 0x1aac2b98d6b14fe 0x7fc34f86a70d5e)))) (q (q (q (w 0xa5a6b5c5051286 0x36b629c8a8b0246 0x242c7338e770dad 0x1b526fdc8410f22) (w 0x16ac511878f1726 0x35b435f4b939b92 0x13c426786690da2 0x35b453f883e9adb)) (q (w 0x88c128832d1bf6 0x35b673384f094ff 0x2ed25c9cb930bf9 0x2e4c3c986d903ae) (w 0xcc41768b611ada 0x29fe0a7815914fe 0x20c44198d050da1 0x29fc2b98c0d0f16))) (q (q (w 0x13b46b58dad029e 0x29fe5b980371286 0x32e433381530d19 0x1acc35686ab0276) (w 0x250c18a4b938d32 0x53c5b088d702b2 0x250c01b8a7f1726 0x235e07f8a7a862b)) (q (w 0x2a2a53dc5ab1b3d 0x1f43514a7f8a72 0x54c65c8c3e8d47 0x75c2b986a30cce) (w 0x250c34c86b30d56 0xc542398a7f006e 0xf421081d096c3 0x41c5d2853508da))))) (q (q (q (q (w 0x38dc23c8d0e976b 0x2d840ac814f176a 0x11cc53f8b730a0a 0xa045ca4b61862a) (w 0x9e40944bb59c7a 0x1e02606c26b007a 0x2e240944c3f8276 0x110c4c7803d1542)) (q (w 0x32942d481a90a3e 0x175c0ff84ed176a 0x35e45c98a8b0a7e 0xdc5b0831508e6) (w 0x250c5c981591286 0x199a5c4cb61006e 0x1a6435686ab0276 0x19ec61f87f49727))) (q (q (w 0x34c6064c3f8fe6 0x2e94237846d06ca 0x11e461f81071446 0x2dcc23985df1726) (w 0x1ac453d86ae8bbf 0x1a6435986ad0d56 0x2d845c485df02b2 0xc5601b8943062a)) (q (w 0x17f410685150799 0x2e5228ac22f0aee 0x2be465245df8612 0xbc4b84a7b92fe) (w 0x2e2623782a516c3 0x2a725c9c9430bf9 0x224634688ff1122 0x199a606ccf515b5)))) (q (q (q (w 0x75c44886a302a6 0x250c34c86b30d56 0x1a8e18a8d43006e 0x1e24412813b0d01) (w 0x2b1c61f413b904e 0x6fc09d82a5020e 0xc246a1833104ae 0x2ff209dc1850306)) (q (w 0x224641b882f19ce 0x2094563c59d16a1 0x2d46413882d1052 0xa925fec14f0d45) (w 0x337c091825f0d2a 0x62413b8b130baa 0x4ec56d8c0d04f6 0x1a8c18a894303fe))) (q (q (w 0x350c4a18cb117fa 0x4ee3518159062a 0x4ec01b814f0d1d 0xc5624d8bba84bf) (w 0x15b418a8b5b0dd9 0x1bec4a18dad0df2 0x1ad426782f71a5a 0xdc34786fb04be)) (q (w 0x97e09d86e30dfe 0x4ec12f80790de9 0x32b435840799286 0x97e2b986aa8277) (w 0x1abc01b89430276 0xb2401b82c70d66 0x16ac63d403780f2 0x4ee590868080f3)))))) (q (q (q (q (q (w 0xc560d081c90a45 0x279234ac5b50dd9 0xe8470046a38306 0xfd436949e5867e) (w 0x32643f94bbb8cd2 0x209c2dc87f497fb 0x1a6423d8780987f 0x13d455e8bba9933)) (q (w 0x1a2c44c883a9973 0x312662486729133 0x1b2244cccb91131 0x1e4265cc68d08f6) (w 0x1a643c9878f0ea6 0x73c6814753806a 0x2b600f80ac99eb 0x28ca422c1ff1089))) (q (q (w 0xd446334a33850e 0x139e2738d8a98cf 0x2a9a272c4e51539 0xb0c53e4aa78692) (w 0x340e2de8d7494fb 0x114a0d8c30d0361 0x180c4f944538be6 0x273e2a289ce93e7)) (q (w 0x214a183c349060d 0x15d431c4853861e 0x25ce67c89728c73 0x274232bc3510cad) (w 0xd3c65d49d18b62 0x27e618c89f89977 0x25ba3a3c5790e8d 0x18242e6496f99f2)))) (q (q (q (w 0x28c601a8a309a1f 0x27ea191c30f0645 0x57c02549fb861a 0x2e7e0c58b9e9a5b) (w 0x301a6b5c18b1b75 0x13846f44c0789d6 0x35b62b989ae89c3 0x349a6bac5ad0b9d)) (q (w 0x25fc57c4d278592 0x35460c18d5095f3 0x2a022e1c5e90b85 0x23ec7204a8192fe) (w 0x22462d688909b17 0x278206bc03501ad 0x17ec6a649e18ade 0x340e18d8d029a9b))) (q (q (w 0x195a6abc0351aad 0x34c63e4657870e 0x32ee1a38cba98fb 0x29d26d6c31d1ca9) (w 0x350c5184a75806a 0x27ee30589fa9463 0xeea6ddc3111b85 0x94c6b543bb99f2)) (q (w 0x370e18e8c069ad7 0xdf22e1c5f50b85 0x15644f9437d869e 0x28ae5158afc93e7) (w 0x224641c8891104d 0x35126f4c1ef1a7d 0xb1470b4dfb845e 0x1faa702cc35030a))))) (q (q (q (q (w 0x250c01b88071bda 0x1a1c6ec86ae9bdb 0x15cc70586aa9bb3 0x2e4c2b986f71c17) (w 0x37244a18d931b92 0x364e6f6815f02ba 0x385e344847d0ccd 0x33a66748bb514f5)) (q (w 0x57437b8e0b0fe5 0x37b40af8b930ae6 0x1bb42da86fa9727 0x37662da8dd89c17) (w 0x1fd403e822f1c11 0x17c41648dd90cf6 0xec40058bf09bb3 0xd645868aeb021e))) (q (q (w 0xa5c27f833d005a 0x14e453f874f0876 0x14146ec8c671402 0x57c164897f03fe) (w 0x25ec4a18d9302ba 0x10ee6f68b931c16 0x75c71d822f0d05 0x2fc621884c29727)) (q (w 0x242a6c9c0550985 0x139a6ecc3010606 0x11f43554ded87da 0x90c3374e098fe6) (w 0x6143138c4c9c33 0xc2270dc2c50876 0x61470d8e2d82ae 0x10ec70c83310306)))) (q (q (q (w 0x15644e14e19858a 0x1fdc3fa87f30fe2 0x1a224e1c9750ff6 0x138640487f909c2) (w 0x201c4028b4b1001 0xd46244e1b9016 0x322c70d897514a2 0x92444c4c498492)) (q (w 0x1b2244cc14f0662 0x1fec3fa87f313e6 0x53c44c8479184e 0x31246c18c4d0f06) (w 0x313419889751b92 0x53c64448998876 0x1a242708e671342 0x226440487f91072))) (q (q (w 0x10ec62683310492 0x25d43a98a5089c3 0x30b23a9c2c70552 0x20142ce8cad10ae) (w 0x25d43a9880b100e 0x28343c847538552 0x1d4c42bc83d1056 0x1532270c97509c2)) (q (w 0x14142708753834a 0x138621d8c4d1c32 0x22663c084790f05 0x211c41385750fc5) (w 0x27ce2ce8d24908f 0x29463f8847d0d51 0x1e3c3c689f30f11 0x27ce34c87810f26))))))) (q (q (q (q (q (q (w 0x2d4641682f716a1 0x37244ba8d8313e5 0x1bf459886d693e7 0x27cc3fc86b10f22) (w 0x13840ae815713e7 0x14143a9866e89c3 0x138670c843b09c2 0x1e4c3c18cd10d7d)) (q (w 0x37242fe80350f02 0xd43234b3192ea 0x357460f8d3b16ee 0xe1418083031916) (w 0x3724598814f03b2 0x202473385e683b3 0x20cc2ac8dd91082 0xbb40ec88411072))) (q (q (w 0xe160d28e7483b3 0x386421d8c4d03b2 0x316a0ecc4e10656 0x19bc323c1a512ae) (w 0x7640ab815d13e6 0x10ec270832b065a 0xb1c4928c4c83b3 0x20d459d882c89c3)) (q (w 0x2cc662e86f693e7 0x2dde418856f1051 0x307e41a856f1059 0x30b62fe8b771322) (w 0x1fe43588b570df9 0x87403a8445185a 0x25cc67c8c2103de 0x249412582a9057e)))) (q (q (q (w 0x322c4758dc90cde 0x138621d81d909c2 0x162429483d506e1 0x30840f78505173a) (w 0xafc10d821f19f2 0x19bc49281a50496 0x76421d88eb09c2 0x1fe6675897289c3)) (q (w 0xcb45abc97303f2 0x764270832b13ce 0xc0c3138c20985b 0xcb467c8c2d0602) (w 0xcac21d866f070a 0xf2270c1d909c2 0x279c5ab438b8716 0x268c2828b9c96af))) (q (q (w 0x23544ac81ef013a 0x3052616c21b043e 0x2dda60accf9141e 0x26466e48e571322) (w 0x29424f9c9f3107d 0x371c4c88e090e5a 0x308461681a513e6 0x23ac4928cdf0552)) (q (w 0x33e40af815d1b92 0x10ec22280ab0496 0x3312396c1d909c2 0xe145ab48eb80fe) (w 0x2ac125872d0656 0x7642708157088a 0x2d2c3c641d98876 0x1e4c70787828657))))) (q (q (q (q (w 0x202c23c87fa870b 0x92c5ab89248877 0x1fe40e28c6289c3 0x15bc3c4472d985e) (w 0x15bc36849918f16 0x1f434149f38d9e 0x33b4131887094a3 0x21c6296859d0a06)) (q (w 0x20144058ac71005 0xd2c57d4ac7900e 0x1fc3f24afb867a 0x27d64fa83e096af) (w 0x1e225a2c35b1689 0x1e3c3c6878b10e2 0x21c64ba80350f26 0x2d463c48b510d9d))) (q (q (w 0x9544ba88710bf9 0x1e2242bc97510ae 0x1e4c3c7878d148a 0x9544ba85fd006a) (w 0x46e08d88570552 0x1bf242bc5ad1b05 0x57c723487180fa 0x189e0c28626948b)) (q (w 0x30b6181823d0661 0x27c41c081c50165 0xbdc56340b39772 0xe0640586cb0f06) (w 0x29744188dfb0f1d 0x2cc5ff8c7b0b56 0x25041c0815f0a0a 0x46c0ec866f006e)))) (q (q (q (w 0xe0608d8cf30b42 0x302c37c811d0d09 0x19bc01b880502be 0xe042d0878d006a) (w 0x214208ec11b19e6 0x1e44034381845e 0x4740ab88051286 0x316a03cc66f006e)) (q (w 0x168408ec2c50486 0x46c2d0c1a512ae 0x21c40a4407980f2 0x1b5c37e8689025e) (w 0x1e4401a815702be 0x1e43ab80371012 0x202a03cc11b0b42 0x19ba2d0c759006e))) (q (q (w 0x1e422287599be2 0x4bc3c8485184aa 0x24b45ff48718292 0xba2496c07516ea) (w 0xbdc0978783133e 0x1e0c2d086ef0d96 0x31022d0c66f006e 0x32dc37d4ac78842)) (q (w 0x2d22624c6d50f1e 0x14146c383690806 0x24b462485ab1ade 0x76422285a102be) (w 0x1686337807910a2 0x83c31782290331 0x4cc4cf86170416 0x52c07580ed0292)))))) (q (q (q (q (q (w 0x262c03e871d0f6e 0x1bbc33e84450d4a 0x55c0a9814f0f06 0xa1c33780370b42) (w 0x8a603c88510a26 0x111437e892d10e1 0x20240ab815f0dae 0x7641148757006e)) (q (w 0xd62114c07910a2 0x168626884d318ce 0x1a8e0c282c50d45 0x1f7a428c2231a89) (w 0x2c42c548718ae2 0xa6410e81631c0a 0x138466b81ef058e 0x92c35189730e5a))) (q (q (w 0xb1e03c81d90452 0x24647028ac70b01 0x15840d18299182a 0x33e439684e119ae) (w 0x57412586a312e6 0x1e411482c70b03 0x108462342c783b2 0x162c4598359082e)) (q (w 0x87414c89191c0a 0x30b40f7856119ae 0x92c67c872d1346 0x24b61628626882f) (w 0xb1c0ab8153082d 0xb1e03c822903b2 0x14144f88b9d0139 0xafc6f485890162)))) (q (q (q (w 0x87c46a811d18b6 0xb1c0d2821b12ae 0x1e4114824b19f2 0x26c1f0407983b2) (w 0x2419e800f067e 0x76645386f6823b 0xefa114cb3d15b5 0x11e46ae406980d2)) (q (w 0x1e42163c71b1216 0xd459044179132 0xd40ab8a448e37 0x2a7436748998f1a) (w 0xd6c2ee48a78dea 0x242e1ad8abe8bbb 0x25ce1a3834115f5 0x24524cfc19b11a9))) (q (q (w 0xaec44349158212 0x2ec0308164948b 0xd46c08778958f 0x2cf60838c9c95f7) (w 0x2e6a5a4c2f50f1d 0x35d260ac2a701a6 0x41c6e54c478552 0x11e423682fa9893)) (q (w 0x31243494c5d88e6 0x2cf43494c7b8192 0x60408b82e08d27 0x25cc3498e0102fa) (w 0x27a41744693888e 0x1ce1fc8072967b 0x32763d1856f0f49 0x2e1a581c05b1605))))) (q (q (q (q (w 0x15bc3324b87811a 0x2cec3d24cb78c86 0x32668c7a30f52 0x307c2fe4cdf8582) (w 0x21642b786aa99d7 0x267e123899e90b3 0x1e445482550eb1 0xd464e85fc8eb3)) (q (w 0x33b66c088a98ef2 0x18541ee842113d9 0x34c5714d258682 0x349604b8d2495c7) (w 0x15bc2ba88130fc2 0x15c469287de9a77 0x380469d880f104a 0x3496261834115c6))) (q (q (w 0x268c0fd81f90281 0x36c46b8d3d03f7 0x15d435587e113ca 0x7ec00849a38ade) (w 0x1f7c4f280db11ae 0x203c41286a90ae2 0x27cc3138d251346 0x131426782a90576)) (q (w 0x264417a84f11512 0x1d6467688a91962 0x33ac03c811b04aa 0x7ee03c825519da) (w 0x1e412a8dd31151 0x16c6d4821c9347 0x90466f4cb180aa 0x203c4b784b51a4a)))) (q (q (q (w 0x11bc2108cb11a76 0x21640838c5d186a 0x267c4d18991183e 0x121c17d89150d26) (w 0x22a40fd847308f2 0x46c27680790eb2 0x22b44fe41fb84aa 0x1d6643888248d27)) (q (w 0x1b0242cc9ed07b1 0x2a62438c7ad099e 0x254417481d7154a 0x13b41c284f110e2) (w 0x334c1f18aa2870b 0xe143378b8709ea 0xe160958057026e 0x1c243218cb710ad))) (q (q (w 0x27cc2ce89c090af 0x2ddc60f8991193a 0x2bec42b81350bfa 0x133c6604385870a) (w 0x27cc2ce82f510af 0x2ddc60f8991193a 0x22a603c81371346 0x237446f8dc10545)) (q (w 0x31ec0bb81730e12 0xbec4b989151152 0xe142398479090e 0x7ec08d84ed00f2) (w 0x15d43f041fb84aa 0x1d663ac83858ade 0x22a637a856f0ded 0x16602c80510c29)))))))) (q (q (q (q (q (q (q (w 0x369a456c39b0985 0x12dc5cd496f880e 0x2e9225bc0050006 0x33ea4b9c04b0926) (w 0x12da1b6c1a906da 0x17b44dd44b78346 0x1be44cfc22d0bf6 0x267c3fa49a38d6a)) (q (w 0x267e4d184e90d92 0x268e37b84e90fe5 0x33a24ddc39b14a5 0x270602582c91a5a) (w 0x1be4552c6db0cd5 0x267c27481550dc6 0x24e44e081ad05f6 0x267e025893f11e2))) (q (q (w 0x294c4cf890915a5 0x12dc49f8009060e 0x1414070804b11e6 0x31bc25d490991e6) (w 0x10841b3835909a6 0x25cc236846f0a22 0x24484810b0926 0xaec42943678096)) (q (w 0x25ce4a88bec9213 0x1cc24cfcd8911e1 0x12c569840306c6 0x1bec281899e86c7) (w 0x268c37186f90dea 0x1e040eb89c2933f 0x24fc1b1899f09d2 0x23cc4d1893906ce)))) (q (q (q (w 0xd8e479850501c2 0xd8c01380251735 0x31da1b1c4b7000a 0x26dc57e85f70896) (w 0xf6a225c6fb12c6 0x2bf24cfc39b1702 0x207c407881715e6 0x2706239804b1356)) (q (w 0x144e083f7133d 0x11bc02583670012 0x267e1b1810b06d6 0x27060d1809917c1) (w 0x1f724cfc003133e 0x2dea379c6f309d6 0x26ac565846f0842 0x1a3a3eec0090096))) (q (q (w 0x1f8a4e1c6f9148a 0x270c515c4eb1456 0x1bd427587de9387 0x125423989c2948b) (w 0x28ac72449c38096 0x11cc4e181ad02be 0x29cc56549c38096 0xd9c4ad810b1386)) (q (w 0x267c6258945148a 0x267e1b1810b000a 0x270e37c84eb0fc5 0x28ae08580051895) (w 0x42c51b84bd15a5 0x1a8251bc04b06c6 0x38d2539c68f09d6 0x12c2fb85fb02be))))) (q (q (q (q (w 0x21940d64afd8446 0x30d4457822315fa 0x17b45cd8191033e 0xd9c4ad80050bf6) (w 0xd4c637849514e6 0x1bcc08587dd09a6 0x25141b1804b0012 0x1bfa1b3c99f146e)) (q (w 0x12dc1b347dd97de 0x6a41b78cfa86cf 0x1b8a1b1c36306ce 0x13ac38b43678cee) (w 0x13ac3f446778c82 0x23b41ec48658dfe 0x267e025848b08ca 0x3251bc05507bd))) (q (q (w 0x190247ec8b511fa 0x1bd257ec8d109d2 0x1be25bdc7f109d2 0x112a5f6c7f509d2) (w 0x112e4ae84e90a5a 0x60408382e11c01 0x207a5f7c36302fa 0x30d640d88231696)) (q (w 0x204c4118531103d 0x1782625c8171036 0x208c2ac85ed15e6 0x31de27587e48bc3) (w 0x31ee37b84eb0fc1 0x2cfa63bcc770df5 0x108456a4b3f883a 0x2352660c4bb1963)))) (q (q (q (w 0x2cfc2344cd38322 0x33a62398b4a99bf 0x55c36482f70bc5 0x156461382fb0f02) (w 0x268c478895d0896 0x12c2f68b7b17da 0xe6c48583d88897 0x208c41f89ab0a06)) (q (w 0x242e02587d5106a 0x245c0678c470541 0xf6423084c300a2 0x26ac1cd83dd133e) (w 0x11cc1b1804b0bda 0x2d2e5a5881a984f 0x311e19e833f07b1 0x11cc4858b4b184e))) (q (q (w 0x2bcc430490b8a5a 0x4ac0a248618bda 0xf8426180e900ea 0xd0419e89190dd2) (w 0x242c43088ed10f2 0x12c24584730bf6 0x1984067889290f3 0xd6c23084c300a2)) (q (w 0xe6c1ee899f07b2 0x20f447689ab0a06 0x21e440f88330fa2 0x122c1b185f30bee) (w 0x30d452a48798096 0x12e427c83d9067a 0x12c248847310f2 0x33c44782a090f3)))))) (q (q (q (q (q (w 0x11845ee8051122e 0xe6c1ee83d9133e 0x12c2f985ed1356 0x223e623847306c6) (w 0x224e00780130cb9 0x224c52a88ed111d 0x21e440b883919ce 0x12c248848b06c6)) (q (w 0x245c09a8b5090f3 0x267c2308bdd00a2 0x26ac1cd83dd07b2 0x203c1b1804b0bda) (w 0x388452a88ed188e 0x124443c882b101e 0x112c1b1804b0916 0x4e40ab8bee90f3))) (q (q (w 0x140c55f41398096 0x1b74595488f907e 0x140c110878f0daa 0x223c45b8b250322) (w 0x14b402585f30bda 0x224e2f685e2911f 0x8840a2807d1655 0x1bdc341887d0322)) (q (w 0x17ec2f6852d111e 0x17dc28b487d8096 0x157c44945178be6 0xbdc28185170a66) (w 0x339c41d88370f1a 0x1b4c3e38815105e 0x4e409b805710fa 0xf441ea84c30256)))) (q (q (q (w 0x11b423480e906b6 0x111c2f9842b0842 0x1404202844b122a 0x1b3209cc8790096) (w 0x224c3d082f702ae 0x2bcc33f85590db6 0x205c40988230f0e 0x4e4476442b8096)) (q (w 0x12c28084050856 0xcf4234413990f2 0x312c1ac45178682 0x134425a846906be) (w 0x145c02584c509a6 0x27d45f58b2a8a67 0x4ac02b86d711d2 0x11a4261815707aa))) (q (q (w 0xe8436d84210f56 0x198434488ed0a06 0x20e4419883d0f22 0x4e4202881f1082) (w 0x17dc2f685330a02 0x24541b1804b0be6 0x4e622588790a2e 0x1084261813716a1)) (q (w 0x12c2f6850111da 0x14ce1d0880f0a2e 0x134425a80c306b1 0x203c321853309a6) (w 0x245428b81391056 0x112c1b1804b10f2 0x2c941ad8cde8187 0x14b4281859d19d2))))) (q (q (q (q (w 0x31ec63b886512b6 0x112c0618a451386 0x2a9437140c38be6 0xb240d682fb09d2) (w 0x23b438685a714f6 0x294c280840507fa 0x24fc5f6830711e2 0x4e6061804b1292)) (q (w 0x237432e86db0029 0x6b40b0813711b6 0x41c1e882c90986 0x169c236846914f6) (w 0xff44768ad70842 0x24542888517080a 0x12c09c849315b2 0x26b209cc0c306c6))) (q (q (w 0x24fc4768a5319ca 0x284a225c04b1292 0x112c24984690a22 0x134c26884b50972) (w 0x30c1b1804b0272 0x112e28b8cc08273 0x1404296c4b51919 0x112c1a78657135a)) (q (w 0x23cc3798c030a2e 0x30e02580c30272 0x106209cc8870359 0x21cc68044198cae) (w 0x2a9c49f894914a6 0x2fe45c6804b0806 0x100c1b18aa7165e 0x2df2225c0c30096)))) (q (q (q (w 0x290a299c7310a1a 0x157e1ac8bd306be 0x195e597850d0e69 0x1cb233fc2231985) (w 0x33c4f782a7042a 0x15845ee8051122e 0xf744cf88c708c2 0xd541a484d311ee)) (q (w 0x124c24886570a66 0x30c025840306c6 0x14341ac43498896 0x134425c8b2f17a6) (w 0xd24516851709a6 0x112c061804b0806 0x74616781d08693 0xd56286850f0b09))) (q (q (w 0x1892225c34911e5 0x302436e45338212 0x1722c2c6c70efe 0x1cb41088625842a) (w 0x26fc23189fd1736 0x13ac6c546cd873e 0x2ffc3fc85850446 0x12c061815f0d46)) (q (w 0x1cc61a48c7b10ca 0x1f7417a84eb0efd 0x21942fd82bb1512 0x160439889448e6b) (w 0x1b3409b8735035a 0x1bcc4d5895b0186 0xd8c2998677001e 0xd24025849514e6))))))) (q (q (q (q (w 0x231c2b083bd0896 0x2b6428084911356 0x3c379804b0186 0xd2422585330cee) (w 0x25a4151458186c6 0x12d46468a948547 0x3c2c084d31356 0xd8c37985330cee)) (q (w 0x112c1a4804b0186 0x26cc4d58cb08b03 0x1bcc2998677001e 0x103c225834906c6) (w 0x12c06185810812 0x13a46a587808187 0xd2450e86e28693 0x2d6434743498bee))) (q (q (w 0x6b417d84e90dc6 0xd2449c444b8bf6 0xe542258cf30ea6 0x43c21880c90986) (w 0x25741b18123095e 0xd844788bed0ab2 0x30c479893f0d76 0x12bc0938ae28b03)) (q (w 0x130a366c4310852 0xd22398c3a11546 0x56c2254349872a 0xf723eec04b02be) (w 0x23cc49c809b0692 0xd264ae88f10fba 0xd244718ae70ea5 0xd842c086cd0e62)))) (q (q (w 0x14144d186bb0ab2 0x2fb449f836311e2 0x12c28088f30186 0xc8c4a886e28b03) (w 0x26c11684e902aa 0x6940d682fb1272 0x2b8c15382a90592 0x10a400580cd01a6)) (w 0x30c1b1804b0bda 0x647 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1188999232510689289),(12,67959012582317134502898406325194252306),(17,109412682498185),(24,8523328107792261324935),(25,5354774034573095824041765148688390),(26,516155),(27,7121267441558950232111),(28,70124486732194071539032209),(33,130305953980587),(37,1835103),(44,8486466158036507517062),(49,990907380299702411),(52,71334740861516989502693515),(57,72845492303143909704466573),(60,1116998822741934174),(72,792729752825897095),(85,95663820357678),(86,114910240563337),(89,9150666051479267893455),(97,15436537951),(104,7600851288121161212048),(107,3813548622129587326688620836003866),(108,7869792829053270832865959347404818),(112,1040455772629557383),(115,4381525416582647045594305558364296),(136,117659959230615),(137,47832447049742),(140,1906766880251053822287523365396494),(141,9150666050926625685598),(142,113812541128848),(156,864753257237905455),(157,69518547749545002758561818),(161,14362787926),(181,80273610948643),(184,563016478237351991),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,14905419600110310195234),(190,873791246241448070),(191,873793445264703622),(192,873797843311214726),(199,107214464712872),(201,32342270848831749764554766),(203,10847144907794660253702),(204,10847144912192706764806),(213,69823804979453883109982342),(214,12885680192),(215,1035927981128999046),(216,576496490458308633),(219,68723839295536),(220,148112384208338605252131698888333815527873684424752051409866317896),(222,7301984406539018407394448899768392),(225,126455515504777),(229,109413823348873),(232,616559429491433382307091914888),(236,783686811523465230),(237,2150183021712667094620374800023562),(239,11678351531),(240,11544125578),(248,1121528813870096557),(251,869295894964838541),(253,614087779472288341232139903070),(276,8486331036855090684078),(281,123616834470152191827386402),(285,2271877479334687806636249575604240),(298,16644882551),(303,83570333179928),(308,12215287987),(309,12081062034),(310,12215279762),(312,1117019159076413545),(331,1121523863517585558),(334,4624869764775942602002249773301894),(337,64079857665644473118539925),(355,74961665921321318558793817),(367,1116994424628682904),(370,32989308665898),(371,94012271190042),(372,32989308600346),(373,7895855044022208176175),(380,123617277192009961460531234),(381,14362869846),(383,2515266397298923014271456770277404),(386,12886450332),(387,1035951623716331725),(389,5050916748228279694519476251271227),(393,819754099772031039),(394,1040455771018895529),(395,819740354534367366),(401,616558824917838606949747138655),(405,72540161407894961613635642),(418,14794739153262386675778),(420,5030567482912991116365366257606751),(426,16175112400),(433,12282028127),(435,562985691307704350),(438,127007486042247),(440,8523413693231168536710),(441,1035941177416278150),(442,15571148998),(444,7301964598591474088643648282755110),(446,1008923428546789520),(448,34156212967058508525854737),(450,13825335399),(453,8892123369431062618246),(459,4058770143805031686186),(460,1486230763086635018),(465,113263389532298),(469,873796744135131270),(471,571996609764109536384279568406),(477,8892326058356624605360),(481,596757225045801650684908077250),(521,1085494517279621265),(523,1117015867252219962),(524,9187559527530716823696),(527,1522263958689046546),(529,972895731307430035),(532,117661972979858),(533,1117024664352325727),(541,1008923972597653593),(542,119309226336310),(546,16174817343),(548,4353949547791886106646),(549,7896071238247416537183),(552,35063091947850996377903154),(553,535976189177880590),(565,8596714223584733085734),(583,8486322025256245641350),(588,8412692696941886718105),(591,16443482301),(594,8412728726838417309849),(596,1121523314298642585),(597,1085463728604979342),(600,8892371089404491858087),(603,12282355847),(605,75264487744119319828267208),(608,819754099772031030),(612,123314123386407213708361757),(614,455617248347785962607578832910),(619,34760565381075355736399919),(621,8412728729037172129949),(624,74962293182684566352421020),(625,62128917282895),(626,436881601528569878),(627,463918595744325646),(631,1044962121035858055),(635,1121523865866707160),(642,227),(643,486447590205251631),(644,270248416054075421),(648,16711983320),(650,21269940099887927406602969670811262990),(651,14497276099),(654,517946946456313898),(662,70428415490240335155151042),(663,7969961822627082592394),(664,4612231017211802509404),(665,8486470661088258187398),(666,1085494518957662409),(667,562982392370012186),(676,1080992019110232232),(677,1117020816129196200),(678,9150666051479267508390),(686,8523422700980246069390),(687,4888625281939088201115227999797442),(689,16108069036),(690,15906611372),(702,927820695726727249),(704,74962256244171969142382687),(706,7600761188636863086639),(719,6494042121949904592922),(720,8892371100401353334978),(724,16443408564),(727,16643973207),(735,123314861355260900778098742),(737,4612231019409416134716),(739,38690238458672699398389817),(748,9187577554574280941721),(750,7342335619424583933977),(751,75262753538480817680253084),(752,9150616447004193841244),(777,117570471193471488694116358),(778,8486466158039661658246),(779,14942159955973048975366),(780,14315123789751604543522),(781,15089887040847405711394),(783,3318025),(784,963817602411536399),(785,14499591230488700059682),(786,500181277295937707954779816075),(787,101167352111273),(788,1040450275608486035),(789,14942313105852063088706),(790,16616688737389691836617105506075492358),(792,3350823),(793,1121514518809747640),(794,972895730972352647),(796,3800470679781707800623),(797,80273610948675),(798,2028448957264014187361744988487686),(799,80273610948709),(800,80273610948638),(801,1035908187906162790),(802,15052993570294320398402),(803,1040432681274704047),(804,4058765635257266298927),(806,1040449725315375251),(810,80273610948722),(811,9150670554527931400392),(814,1080944184179867760),(815,702641815480746012),(816,1116972981198831736),(817,35666521691354353029759001),(818,80273610948714),(822,136355079839911),(823,11677712430),(827,927821796849270879),(831,6530642833789474390030),(841,8486452634044761030790),(842,117655731068958),(849,1085473625350676636),(860,544971292731129894),(861,74962256293719262833090758),(866,47832447049754),(870,9150562459340982780087),(877,563012080190840849),(878,4612167936026263920666),(879,75264044999737504878420162),(888,132506654875817),(889,15369617503),(896,1121523315976560841),(898,819735405792378934),(900,80273610948666),(902,75264635363109006095352008),(904,64685206127272410331078795),(905,544965794837291033),(907,927821796849270862),(908,9187564043226247192752),(909,355816808235876369),(911,8117513261617339646090),(912,396364600662482975),(914,436896997308817433),(916,562985691509022737),(918,9150670554525783679148),(920,990907380702765195),(922,7600761186437034418201),(924,98967590600828),(926,819750800968704143),(929,16443449524),(930,1121523865128206516),(931,355820107844632593),(932,1121523863249158325),(933,1121523865061171369),(934,127558852468911),(935,1121528813870399686),(936,4612231017210728382493),(937,74962256293718160435437736),(940,15436726383),(946,4612203964823819755546),(989,132506721951920),(1006,963850043239899231),(1014,38690016845525741130407959),(1020,9150670554525783654568),(1057,8264925050529462878257),(1058,1080969473349263407),(1059,131956832059503),(1060,1026942225639678146),(1061,113813011112078),(1062,116009685147786),(1063,131956831797359),(1064,797195961876471822),(1065,576496490189807633),(1066,35667370426252419142180911),(1067,4612208489314839396381),(1068,72846193301955953345216706),(1069,1116971880411979792),(1070,932357836364963985),(1071,4722875425365827190801),(1072,74961849969890452038213720),(1073,105565331505215),(1074,13825441887),(1075,436897547735801887),(1076,423374101181284366),(1077,8855473062466563088465),(1078,4722897969754994884670),(1079,564559297937638673671957897362),(1080,864776896872423488),(1082,4722911482203211235383),(1083,100067437764751),(1085,68916778559838786648817806),(1087,8412670175645416308881),(1088,68916594069877852527411339),(1089,33249260347934903160397866),(1090,127008962789574),(1092,8855139778499468304443),(1093,114363101986887),(1094,932325396946477086),(1096,1117024664419172402),(1097,563013732344258620),(1098,972895730904776839),(1099,571996609764141094021425430616),(1100,1080987618579972175),(1101,12214345791),(1102,136354878636151),(1103,131956831281259),(1104,1117006520397512823),(1105,1013428126947156118),(1106,1080992019110232231),(1107,8486204891529665273878),(1108,15435948062),(1109,1085489020191482032),(1110,990907380635639962),(1111,132506722082992),(1112,109962371203209),(1113,118211527385238),(1114,8412584591307564245134),(1116,106109314777104),(1117,824254948606820487),(1118,113261912383542),(1119,3468267139272943017998),(1120,8892371093803075444872),(1121,4722929468561355661368),(1122,4612122903329330626591),(1123,74962293209726508034818248),(1124,1044962122311065775),(1125,559606930624056423382736355374),(1126,1121523864993988761),(1127,9187564043225575915673),(1128,963850593868234838),(1129,576496490458341424),(1130,96768768655499),(1131,828762948898070675),(1132,15033958529),(1133,86322065752122),(1134,80273610948732),(1135,864771402066083904),(1136,1008886590141939808),(1137,1040432681274695830),(1138,8412728729037776216258),(1139,1040449725382910154),(1140,37782879894063338901184538),(1141,3210089287282965291025),(1142,8412728724089973891266),(1143,1116992773347090489),(1144,14362312799),(1145,14362984543),(1146,13087506587),(1147,1085491219147604166),(1148,945870834471878810),(1149,516126),(1150,68915892971990466314748043),(1151,562982392370028573),(1152,1040432131183337622),(1153,4169243410226689130510),(1154,1121530462063755417),(1155,9150593972441799458873),(1156,4722911454161839267857),(1158,869293696008290350),(1159,69520909405721580576882834),(1160,136353804115998),(1161,136351656632350),(1162,118761685704851),(1164,14430003350),(1165,62128917250127),(1166,136352327721024),(1167,1116998272918937664),(1168,1117015865104982112),(1169,117660630048832),(1170,1085473625686343855),(1171,8658034718),(1172,136352327803005),(1173,1121524408642306150),(1174,106115154436265),(1175,869292043183980590),(1176,9187528005075795230806),(1177,16644833409),(1178,131951596937240),(1179,8412683685340961161351),(1180,117659421892654),(1181,7674777888649368436870),(1182,1035945575462789254),(1183,15369683039),(1184,1425471),(1185,516143),(1186,113261375381550),(1187,16107036702),(1188,14362894431),(1189,1040432130981970062),(1190,563012080190840880),(1191,13825335326),(1192,85766269542459),(1193,85769557909565),(1194,927847083804196911),(1195,15503745190),(1196,8892344067255361183910),(1197,136353267253343),(1198,136353804124255),(1199,6161743979463571816470),(1200,63228831621150),(1201,6913024030),(1202,1008869545362612320),(1203,7158124910807975280774),(1205,1085495065357689003),(1206,4058499894839288782862),(1207,132505043869835),(1208,1035923583082487942),(1209,702613773034676272),(1210,16108011631),(1211,16443138194),(1212,869295345141883022),(1213,15436791927),(1214,126454307012635),(1215,16711983288),(1216,132505715417264),(1217,72543814295617704243101838),(1218,16107552879),(1219,4722875425365827223599),(1220,123152752181295),(1221,123156980162656),(1222,544999333096251417),(1223,1080987070167130256),(1224,15435948090),(1225,1040445877024571527),(1226,562985691710423069),(1227,16443408573),(1228,517946946456313882),(1229,4612231006213464612889),(1230,4722929496600915484701),(1232,508960090515767313),(1233,14362165343),(1234,8412683687543608770754),(1235,563003286044147741),(1236,15906472108),(1237,8412728726839155589314),(1238,1121523865866666196),(1239,33249407921889691792883726),(1240,968391031765778567),(1241,8892357587952331268290),(1242,128107534688406),(1243,136347294523422),(1244,6530642832140206915598),(1245,75264044999737504744169666),(1246,1040455773166289031),(1247,1013425378637856907),(1248,932345739924816007),(1249,131955220676703),(1250,122406174417886809864421391),(1251,563016481593065532),(1252,936862532081139847),(1253,1121502422369714342),(1254,4612231018861203963954),(1255,75264524651099022461124785),(1256,4464503913093844484121),(1257,1085473625216540847),(1258,11879669898),(1259,5050916748227246663339448310677564),(1260,562985691508981786),(1261,5387070839946763231283),(1262,72846488431799445993537592),(1263,1116998270905163831),(1264,517972787932512298),(1265,8486452642841458229398),(1266,7637866378407462453382),(1267,1085473625417785500),(1268,136351119769643),(1269,38690090871222504912248857),(1270,8892357580805304344770),(1272,1040455773166624934),(1273,126454307086364),(1274,512568232257444774751155011622),(1275,309521584070567438007828676663),(1276,463901001410535438),(1277,66524816007216),(1278,8486326528305781686406),(1279,517946396499173414),(1280,1121530463808970936),(1281,864757652734271518),(1282,13825359983),(1283,1080943079298834479),(1284,4353683833214512390169),(1285,4464643520833666670617),(1286,4722884457306845331515),(1287,1085482423054205080),(1288,299617157061771050655619997721),(1290,15369437304),(1291,103915594293390),(1292,96218677321870),(1293,72543814313632103021019278),(1295,950324400279535666),(1296,134704537428114),(1297,968375087236792473),(1298,132505044328590),(1299,125908511481958),(1300,127008761258150),(1301,118209782341767),(1302,1085491220020134095),(1303,1085481871218172070),(1304,8486321961477389803534),(1305,83568722632727),(1306,123615100291544634567647238),(1307,936862535571259531),(1308,7084252354570109820987),(1309,68917073730266362789060802),(1310,68917073721256414755258518),(1311,136904768684244),(1312,52231164854320),(1314,126457662455903),(1315,1013428127551529110),(1316,828762948898177171),(1317,1040449725315760270),(1318,119310837670039),(1319,4243233079294842822703),(1320,648576623611994127),(1321,9187505493132019597506),(1323,8412710711340798935190),(1324,64986515114354246910296094),(1325,8412710711340798976150),(1326,136349106495504),(1327,4612231018861204095058),(1328,8412692696942356586638),(1329,864749956622573611),(1330,33248374904215516744040465),(1331,1116998273120706712),(1332,1026944424931295426),(1333,936862535705477262),(1334,576496490391142429),(1335,9187577545776375971992),(1336,6715398548333900587023),(1337,113259898986520),(1338,436884901942657053),(1339,391847254522282009),(1340,4611978784842115702810),(1341,9187559539074112348340),(1342,1121523862846480534),(1343,9187564043225643098295),(1344,9187559539074112315559),(1345,127007620407462),(1346,391845605254864921),(1347,1121520016703504534),(1348,544971293200973880),(1349,1121523865061171383),(1350,4353940568632795340862),(1351,563012083009732682),(1352,1121528813870252208),(1353,423370802646433814),(1354,1085495068847743184),(1355,571997214079711165617330774162),(1356,8321884203),(1357,1121523865061089449),(1358,423370802646458390),(1359,1040449725517127830),(1360,7674777888649368625296),(1361,114363102093451),(1363,1035945575999725773),(1364,5050914272351927793952714355212432),(1365,3468343704314898989073),(1366,3468343705964166430737),(1367,391843957598208031),(1368,8117531279314249793682),(1369,1085494518957400233),(1370,8596714223584733315142),(1371,1035925232752582790),(1372,8301998709602562228358),(1373,128104850071694),(1374,4722929486155689426973),(1376,9187564043226314367183),(1377,8855486620551492485288),(1378,38690090871215907842482201),(1379,4543774792309250173201555955736712),(1380,8301818543626697916550),(1381,118761685926023),(1382,114363102478471),(1383,1121530462130856089),(1384,8412692694193309008011),(1385,1085491219147604103),(1386,69521204589670402503540930),(1387,616567892894588977933727752392),(1388,1121520017039089872),(1389,8486331036855090659496),(1390,616559428347311871236395253830),(1391,562985691509047338),(1392,130307229155533),(1393,116010826260627),(1394,1121523315976634537),(1395,1040455771153162409),(1396,1121523315976364201),(1397,70126220951341723301773506),(1398,1040455772629491847),(1399,1121530463808970968),(1400,936862535235461255),(1402,3468253628474060939289),(1403,932325396946477102),(1404,9187559539074112323751),(1405,1572927),(1406,963850593868234847),(1407,616563661100750440629039333570),(1408,596758433233287575521941274694),(1409,114363102224523),(1410,4243233079294843084879),(1411,1049465169229701263),(1412,1121523315305275561),(1413,1040450275608510671),(1414,1121528814205984976),(1415,4612217505313207337019),(1416,576496490122706969),(1417,1121530462130938039),(1418,481918149437308975),(1419,117269494144196338226946082),(1420,508942496181977136),(1421,4353868498943659786262),(1422,1044962122311000233),(1423,576514084523606095),(1424,355818457503318033),(1425,436883250795986966),(1427,4612217503662865915966),(1428,68917073725758914401157277),(1429,1013427025824710702),(1430,122105197422654854925770786),(1431,132506722107596),(1432,100616522031134),(1433,1012661248707267142652369420298),(1434,1121523315976626377),(1435,132506990485680),(1436,9187564043226448634064),(1437,4722884455657577889854),(1438,9150368752869824749594),(1439,7785048479891305848927),(1440,1085495067505336465),(1441,936862533691826311),(1442,118761684787223),(1443,7158129430352400441490),(1444,68727127679037),(1445,8449171802240433578072),(1446,69521167673662056447795350),(1447,833236304170303536),(1449,616559425801557590876663201814),(1450,1026919683100868776),(1451,927804197481619471),(1453,4722884457306241294398),(1454,1121515067826962569),(1455,616559429417641872169948921904),(1456,1035937327380496551),(1457,1121523315238314134),(1458,616566985868164851538708725954),(1459,4612231017210594345010),(1460,136903694131257),(1461,7969961829223548510375),(1462,68917073743777711762563266),(1463,972895730301067417),(1464,4058707085713667104838),(1465,127005942538409),(1466,1085491219280551951),(1467,15435972719),(1468,1040450275608019079),(1469,126458199326815),(1470,132506722107595),(1471,828762947153215635),(1472,8486326528305781686415),(1473,576949579437753854169768378502),(1474,132506654998729),(1475,1085463728873414795),(1476,569517707998462831072566902934),(1477,7121294492848293650486),(1479,833236304170303548),(1480,1026942224498704541),(1481,8855085706165807865899),(1482,1121502422705299632),(1483,680096874207895578),(1484,75264524642109965081100456),(1485,100616455241874),(1486,127008760782983),(1487,75264524556531677361733805),(1488,9187505488733838868674),(1489,124806650757288),(1490,1040450275608289415),(1491,70126220951343373106135234),(1492,9187505488733100589209),(1493,1085463729074946190),(1494,4169459592354651783182),(1495,9187564043226448634072),(1496,136905372664009),(1497,932356186829086859),(1498,616568195125877223662843969680),(1499,1121523865061171353),(1500,1044962122311327951),(1501,8855139796093801996316),(1502,9187518998982964994201),(1503,8486479672687237652682),(1504,131953610055734),(1505,1121515068766748853),(1506,9039931532844889342146),(1507,968374537145409671),(1508,9187564044322335940742),(1509,8486322025257252274310),(1510,9187564043225576104141),(1511,8006855317922267128010),(1512,75264524628591471295561922),(1513,1085485721589465289),(1514,1040449725382910157),(1515,1117015867454570701),(1516,972895729025728659),(1517,8117513262166759915663),(1519,1049465169229701254),(1520,96218408665226),(1521,1040428282691272873),(1522,7933036814230610911367),(1523,52231164887096),(1524,427874953908863002),(1526,131955757547615),(1528,990911229328965786),(1529,1121528813870399654),(1530,5276264235128024588326),(1531,391845606865494045),(1533,1035947225669755014),(1534,1008923974476578905),(1535,113259361722383),(1536,113261375111214),(1538,1026919682631073959),(1539,355818458577100822),(1540,113260167282715),(1541,131951865233435),(1542,8486331036855224877224),(1543,131950053392449),(1544,927847080649941007),(1545,106113140523066),(1546,116010759012502),(1547,797233348962942992),(1548,98967590600818),(1549,101167352062118),(1550,7121253957703337918578),(1551,15436054639),(1552,8412526042313250930856),(1553,1491007),(1554,8412526040113757872262),(1556,132506722107533),(1557,74958123714077863405092894),(1558,869295894897729693),(1559,132506721845420),(1560,864790096045736000),(1561,37783396506510984550866994),(1563,12416573609),(1564,1080977169931051089),(1565,824254950485901447),(1566,75264635363083714307678375),(1567,1080990368768385136),(1568,72846340947976033335263408),(1569,16443400371),(1570,1040449725315334291),(1571,13960339651),(1572,6752197464743073595478),(1574,15033810990),(1575,79172958330896),(1576,8486321992267675230262),(1577,68727060930590),(1578,7969961829223346929810),(1579,1040445325188653191),(1580,8412728724089973784721),(1581,8523269561548874842287),(1582,7748497284557959864409),(1583,9187577558973266985127),(1584,123709890822174),(1585,96768768704678),(1586,945869184734249055),(1587,132506655137993),(1588,1121528814205984944),(1589,96768768688143),(1590,4722884455657577889851),(1591,72846193360509896266252482),(1592,8892357580805304238225),(1593,62569069330520607659778214),(1594,74055119180119577168830658),(1595,13825359967),(1596,131957033476281),(1597,13825294431),(1598,8597218682273772396691),(1599,1085473625417834557),(1600,1013423729169260689),(1601,8560117965864955469854),(1602,118761685573767),(1603,1117024664621293736),(1604,1117015863091470423),(1605,1117015867252736089),(1606,70428415467721786926940354),(1607,8117513263266808783002),(1608,16443400372),(1609,1080981022584717456),(1610,8892393606851329228952),(1611,1103483076057931942),(1612,963853889651286074),(1613,9187451444437322227862),(1614,126456723005504),(1615,1008889887065841751),(1616,1121502422503882782),(1617,12081062039),(1618,101167352152230),(1619,8486443636193032790150),(1620,10470252679),(1621,136905372336297),(1622,4612231017211601076286),(1623,35667112144808293027143702),(1624,69521204589672051770982594),(1625,1121522216330772632),(1626,8855364996965891448886),(1627,1035908187906162799),(1628,7895909108658951888924),(1629,9187564041576979701936),(1630,963870386016665623),(1631,927841582420713487),(1633,4058576456583313965070),(1634,391847254522273806),(1635,4612217505313006010430),(1636,544988887534731344),(1637,9187564045974489211056),(1638,74960522106096258035064984),(1639,128106460790951),(1640,8486367035409901813822),(1641,96768768434215),(1642,2914864819260679757841),(1643,130303940485286),(1644,69521204589655556948672646),(1645,101167351849095),(1646,927820695726858321),(1648,75264635363083714307678358),(1649,7158129430351393734795),(1651,131949516464240),(1655,9150404784419448447030),(1656,1121502422705234089),(1657,127006546518185),(1658,128103306305670),(1659,69520208325863988520140968),(1660,16175112368),(1661,15503769766),(1662,1035941172315086919),(1663,616568195126043881590753001672),(1665,391843957598109727),(1666,4612231017210728374301),(1667,8265069165717538734161),(1668,1117024656970113136),(1669,932341339932188702),(1670,136353267245134),(1671,4464643554371925901368),(1672,8006783227888810475654),(1673,136903225057464),(1674,9187491977930661314694),(1675,1085481873164337325),(1676,8412692695292820635790),(1677,968374535332282392),(1678,1080943078694838302),(1679,70424282919606135317782607),(1680,968375087236792467),(1681,1040432681274720431),(1683,1121523863517585588),(1684,8412692695292820635663),(1685,968375087236694151),(1687,1121531012960420020),(1688,136904768422068),(1689,134704604283015),(1690,10201063448),(1691,69823878811473872548389058),(1692,8154433776310594166982),(1695,1026919682631098536),(1696,1080990362393010288),(1697,15435948079),(1698,481917598943272974),(1699,126457662595150),(1700,4058499894839288782865),(1702,12215238719),(1703,4243215040154167599151),(1704,569511057688933808552142848134),(1705,15436529783),(1706,963853886832238615),(1707,517946396499173398),(1708,100059182391339),(1709,544988887534764112),(1710,1008905284121591904),(1711,792729753228730503),(1712,117657945194519),(1713,963870386016215063),(1714,1035926881885814886),(1715,69518547785562254435811375),(1716,648550785088839695),(1717,9187564032778806075537),(1718,3947882487389488463886),(1720,1085495067438088337),(1721,4058639521273291726862),(1722,4722911475606074622008),(1723,32989308665882),(1724,1121523315305357481),(1725,8265069139324829949967),(1726,4612203968122623287338),(1727,3468280645673778593809),(1729,576525630872207419),(1730,14362271799),(1731,13825335343),(1734,122408351372412926619615298),(1735,563012080190840879),(1736,123315045737123898500644930),(1737,990907377078362251),(1738,5963300801112129927959924936359976),(1739,74962256293718159898493070),(1740,9150404801458388541468),(1741,114363102445583),(1742,1040445877024596103),(1743,4612217505313006010427),(1744,932341891634380939),(1745,1040450275608486038),(1746,481918149437284378),(1748,97315168198715),(1749,1121530462734844057),(1750,391856601444900889),(1751,576496490458341432),(1752,68723839295544),(1753,963856087935868955),(1754,9187564043776405405867),(1755,1085497267669303441),(1756,1085495068646301872),(1757,436884902009831455),(1758,9187505493132288139458),(1759,391843407305367569),(1760,101713214709819),(1761,43433863667734),(1762,38689869460741929801596975),(1764,16644751479),(1766,121503618965583),(1767,103916131229862),(1768,531476438915244054),(1770,1026937276696379469),(1771,36996312112608362776636199268972924544131107241990),(1773,62266764043555723469635606),(1774,1085482420906836113),(1775,78620920307743),(1776,5756032695184325312527),(1777,131955220668523),(1778,1049431081818857606),(1779,126457662529583),(1780,1067478468093370536),(1781,1121517817747185848),(1782,4169428079254035374094),(1783,1080987064529297504),(1785,833262149673730190),(1786,1080922191195471951),(1787,644062579630792729),(1788,113259899117592),(1790,824254950418817166),(1791,69520355917831526730317998),(1792,7158165463545855164550),(1793,7600923328665922953231),(1795,1080949679992610877),(1797,14362271774),(1798,69823878775441777262977166),(1800,1121528813870317752),(1801,15571148995),(1802,702630268997738589),(1803,9150269686874108518416),(1806,6789226010846232264727),(1807,6752197464743073595422),(1808,126456924520550),(1809,9150512902143969075257),(1810,576496490458251311),(1811,136354877857822),(1812,1080962878159519856),(1813,614076294640081482612380008510),(1814,1013416031715492012),(1815,1026919682966642856),(1816,12214788126),(1817,126456051982451),(1819,136349911810095),(1820,16107184225),(1821,131948911910955),(1822,1080963428250927248),(1823,113253590360079),(1825,126451824091242),(1826,8855364976073895190575),(1828,1080977169930641438),(1833,7600761171590405939222),(1836,9150512885652569923662),(1840,648550235332927503),(1845,963853891463290969),(1847,71636529450430093679771784),(1848,8486186877131357364311),(1850,103916198355110),(1853,6789212565475876470904),(1858,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa416481391271 0x33c15382a1034a 0x1cc42618afd0192 0xf7424e83630646) (w 0x140449f8a530736 0x23cc06189490096 0x12c69b8bed0b02 0x30c479893f1292)) (q (w 0xcbc52480108273 0x129428f844b04a2 0x155c1cd8b7d0b12 0x24ec04d834907ba) (w 0x1f744d1893f1292 0x141455988f112ba 0x2e14366873115fa 0x30c0258139145a))) (q (q (w 0x112a191c36311e6 0x86c52482c10496 0x6944ac81e10022 0x2acc3988afd0646) (w 0x23c45c285050d9a 0x28b4061893f06c6 0x2574025813911e6 0x2c21487308647)) (q (w 0xd2628288c90136 0xec42c583dd015e 0x2c3429c849d14a6 0x25241b18a2d0646) (w 0x4e406188f3127e 0x24fc09c85a10096 0x4e6061804b1292 0x26ea191c8850d75)))) (q (q (q (w 0x5e44f8444b867e 0x16061b486290a5e 0xf7c19f80551476 0x12c51388e706d2) (w 0x4e4061851306c6 0x39146a2877e8d77 0x2ffc63d8e4909d6 0x3c00986768d9b)) (q (w 0x1b343a98c008fbb 0x17ec0af850519e6 0x21ce35d80c30096 0x21e63bf84eb0dc5) (w 0x6b415d8a8905ea 0x256c2fd886510e6 0x12c280849514e6 0x11a2439c6bb0272))) (q (q (w 0xd641b2887d896a 0x21cc26984d11356 0xd8c02586f30fba 0x21ce35d81390186) (w 0x13441ac853f09ed 0x144456c851709a6 0x30c02588730926 0x118444b48738272)) (q (w 0x256c2f985ed137e 0x14044d5847315b2 0xd5409c83630fba 0x1aec43980c30096) (w 0x147c4dc858a910b 0x2ffc44284bf18ca 0x2e6c0c881a5128a 0x16742fb85fb0016))))) (q (q (q (q (w 0x57c2828c7710ca 0x29cc4ad8735035a 0x4e456c8501092a 0x12c43980c30d76) (w 0xcbc5bf84c2897f 0x2216213858b16fa 0x99c1978d170021 0x221428f82a7054a)) (q (w 0x12fc33b842718ca 0x29cc4ad8735035a 0x1f7428089ab092a 0x4e456c835506c6) (w 0x1aec02585051566 0x225a25fc8730186 0x6b40ab84bf08ca 0x17b428288791336))) (q (q (w 0x125453984730be6 0x30c28088650b3a 0x4e40258ad912b6 0x1f742d086bb18ee) (w 0x12c35d887306aa 0x26ba09cc0c306c6 0x6440d2894516ea 0x31ec43c85f70bf6)) (q (w 0x4e402584030186 0x1aee73a8330897f 0x16142758c2b0552 0x14ac2c188d5128a) (w 0x58453f84bf0a46 0x19dc20a85f30bda 0x10842368107122a 0x10244d5840f06b2)))) (q (q (q (w 0x1bcc47983630fba 0x141463d886518ee 0x4e402584030186 0x19e4275866a897f) (w 0x25145ba81928e6b 0x130c02a805b1296 0x4dc43c8c7b035a 0x108406184bf02ae)) (q (w 0x23cc4d589150cee 0x1bcc207835909a2 0x1cd41b187dd0812 0x4e40258403082a) (w 0x272c4bb85d68327 0x23544968c87065e 0x30040d681a51192 0x17ec39a86cd0db6))) (q (q (w 0x21940c989c30186 0x245433b850510f2 0x23cc025813909fe 0x261c4a244bf86c6) (w 0x30c2fd85ed034a 0x2512439c1931386 0xbd443988d51b1e 0x270c0af80b9035a)) (q (w 0x245433b88790326 0x23cc025813909fe 0x12fe43284bf06c6 0x2c2c28b842111d9) (w 0x12c28280b30926 0x144c51381930272 0x822439c4bf0186 0x19ea442c5f70bf6)))))) (q (q (q (q (q (w 0x2fb41178d1d09d2 0x1b8c53b8698910f 0x221c44281d70f02 0x252c5cd89390322) (w 0x17ec0058057021e 0x12fc20280c306c6 0x4ac0c981390096 0x225e27486e2911f)) (q (w 0x22de0d682fb036e 0xe842618051111d 0x33c4e5488f897e 0x6441ca854d0986) (w 0x64c2fb88850aa6 0x1e02485c5590186 0x242c57e4897912e 0x22dc0ae8cf3111e))) (q (q (w 0x30c1b1888703ae 0x4e402584bf080a 0x223e44b819317da 0x242e5f080570985) (w 0x14a41ea83d11296 0x4e44478939034a 0x14144d180c3097e 0x305455c88b6911f)) (q (w 0x221c0eb88850322 0x225c0c9840506c6 0x4e44a488ed084a 0x221649f84bf0096) (w 0x43c0908dab0ea5 0x232404b8c151576 0x2bf44428939034a 0x14144478425086a)))) (q (q (q (w 0x24fc47888ed1346 0xd8c02588731292 0x30c25f81930272 0x289c28b88e48327) (w 0x12c27c80c30a26 0x24fc47240c38272 0x4e402580c31292 0x2dca061c193097e)) (q (w 0x13ac3b1413995ce 0x29ca0c9c0c30dc2 0x11cc24a859d13d6 0x17b456c850112b6) (w 0x2194479804b0be6 0x32438f43638326 0x233c4ad44bf8016 0x6b44a88be70562))) (q (q (w 0x4340ae81510242 0x1084565846d097e 0x30c27f851718de 0x10240c986f311e6) (w 0x243ee44eb8096 0x26ac2758cb08e3f 0x12c20784091366 0x13ae38f86f311e6)) (q (w 0x32425f83ad0985 0x23cc061846d18aa 0x19dc0ee81fc8fbb 0x2b845bc8ca1065e) (w 0x3a453785d70772 0x165c077859b0832 0x109c5b3895b16a6 0x29cc60087dd083a))))) (q (q (q (q (w 0x17ec0af815d0d9a 0x99447980c30be6 0x219443c84eb0326 0x12c63b836309fe) (w 0x56c21087dc83fb 0x6b436d873518b2 0x23cc02584ff03fa 0x270c432871f0de6)) (q (w 0x31dc43c836309d6 0x57450f87dc83fb 0x21e40c982650be6 0x12c27f8c7b0a06) (w 0x166c2088ad68833 0x30cc2ca873512b6 0x17cc20c81ad0db6 0x99437988f30096))) (q (q (w 0x140c4e188790326 0x13ac0fe8c7b148a 0x31dc432887906c6 0x7f60ae81ac8327) (w 0x1cb21b1c33f1475 0x6b4474873b0496 0x1a5c09a899b0d7a 0x4ac061876f0e0a)) (q (w 0x57c270809a8833 0x138615489df02ae 0x17b42ce84190b9a 0x355a20cc04b0be6) (w 0x1ac427084eb81de 0x12c20c87750dfa 0x3bc0a244198186 0x1abc37d8773028b)))) (q (q (q (w 0x1d406185fb0832 0x51434c44198256 0x17ec20c875b0dc6 0x51609580750186) (w 0x210435982650e25 0x20fc3c986ff0eee 0x30c39884c3028a 0x64c1ee804b15a6)) (q (w 0x231c32b856108c2 0xd541b188e707b2 0x125424984730326 0x224a0a2c04b0922) (w 0x7d419881ad05ea 0x155c2b181f905be 0x7cc0fb44198186 0x29c038816105be))) (q (q (w 0xcf44d583bf027a 0xd8c1ee83d90986 0x12c24a84930186 0x2d2c40b40718e62) (w 0x167420c8071101e 0x514059849508e6 0x12c24985050326 0x6bc66b8756827b)) (q (w 0xd6c0c181f509ae 0x1c456683d90ac6 0x207c415883306c6 0x2cc061813d0eea) (w 0x124c2828193028a 0x2b1441e40718096 0x20dc35782710ee6 0x11cc06185f30bda))))))) (q (q (q (q (q (q (w 0x4f602584950926 0x1c43c4832b0f21 0x64c059813d08e6 0x12c0a284930a0a) (w 0x210450886b280e3 0x1c43c986ff0eee 0x30c2f985fb027a 0x64c0a280b3092a)) (q (w 0x1c602584930a0a 0x64c03884bd179d 0xac40fe868e80e3 0x1b8402589f70566) (w 0x1ad209ec0c309d2 0x190409581350eca 0x13a437087310986 0x116a0a2cacd0186))) (q (q (w 0xf641ad8145083a 0x257422584a71466 0x13a437086fb027a 0x50c49f88f1112e) (w 0x30c02585f300e2 0x432038c4730326 0x23b451e80090026 0xd0402583f70186)) (q (w 0x207a0a2c04b11da 0x514407881710c2 0x124c24a848b0166 0x12c20184730a0a) (w 0x9941598450828b 0x1bec4db86fd0d1e 0x13a436f84a50dc2 0x50c4a4893f112e)))) (q (q (q (w 0x12c03883f7028a 0x2902038c1930186 0x25343ad41458562 0x21140a287710eee) (w 0x3154595815d035a 0xf4426180c9091e 0x2b2c236846907aa 0x28b406185ed0842)) (q (w 0x1c40c98501080a 0x10ac47641458096 0x145c2808405028a 0x1c451685050166) (w 0x130a0a2c04b0326 0xf4462a81f78192 0x6b4236846902ba 0x1a2447686db0842))) (q (q (w 0x207c41c88410f22 0x101451680c3028a 0x145c02581930a02 0x140c4fa414580e2) (w 0x1e3c3c4878b032a 0x6b442289730eb6 0x3154595815d02a2 0xf4426180c9091e)) (q (w 0x2c2c236846907aa 0x144447684211596 0x17dc2f68517028a 0x101451680c30be6) (w 0x12c03881930a02 0xf444af8528828b 0x17ec5f4812b0986 0x166c2ca41fd8be6))))) (q (q (q (q (w 0x17cc5bd870d12c6 0x2d4a138c6fb127e 0xbdc13881fd083a 0x55c0ae86b51466) (w 0x4f436d895d035a 0x1b8437d866b04ca 0x23c444b8bed09d2 0x10141fe81450286)) (q (w 0x14140388501145a 0x1c60c980c30096 0x225c274813d0df5 0x32f2061c0c30286) (w 0x14c44e1413d9466 0x1c4262804b18ce 0x2cba0a2c86518f6 0x1c7c37989ab191a))) (q (q (w 0x2cfc025807109a6 0x167426285311386 0x31ec522807110ca 0x1bcc2688359028a) (w 0x12c03884d30e3e 0x26b429f852c828b 0xd6463b814512b6 0x1c7c37989ab09a2)) (q (w 0x516038804b09a6 0xd5427d85170abd 0x64e02584d109a6 0x204a0d6c5050165) (w 0xd7c69c41fd8bc2 0x13ec025427186b2 0x14440fe432b80e2 0x145c13881fd902e)))) (q (q (q (w 0x134426984c50326 0x12c03881450656 0xdfc27c887c828b 0x1344269871f06b2) (w 0x514379804b00e2 0x145c0fe88e48327 0x12c20184f9098a 0x5160a280710326)) (q (w 0x30e0a280c311e1 0x2ec42a384b91585 0x257452989ad0a7e 0x134426983590186) (w 0x23cc4a48071127e 0xf6a025c1450096 0x33fc38640718966 0x19c436d875a8187))) (q (q (w 0x23bc19441458eee 0x1af436e875a8327 0x14e45d341fd8ede 0x1c6038846884e3) (w 0x32aa195c35517a1 0x2e6429c8523037e 0x169c16e85da877f 0xfde5778ae50a72)) (q (w 0x355a20cc37f08d1 0x12c2fe442b81e6 0x116e4ef875c88a3 0x123e30385ff1075) (w 0x12466f1856b105d 0x1e22259c1f304c1 0x11ba26bc75b13f2 0x20e2270c029004a)))))) (q (q (q (q (q (w 0x1e4274c5ff0c02 0x1fc34544f98096 0x14c60258e2a8a5b 0x2c3a2a3c0351185) (w 0x12c278455f8096 0x17b615983ae8bc3 0x1e922f9cda90b11 0x36ea2fbc7990ae2)) (q (w 0x13c602584f10b8e 0x1e8a2e3c3b51155 0x2a6a2fdc7990aea 0x12443f045fd8a8a) (w 0x12c6c146579bc6 0x20942dd876e8cef 0x1bce1678a228d9b 0x1e9a386c5110e19))) (q (q (w 0x1be2389c6010c0a 0x123c420471f98a6 0x13ce02584f2891f 0x1cb63ec85711005) (w 0x51a398cb8f11c5 0x93420941478096 0x1d5e07481468e6b 0x1be23b2c2f31b5d)) (q (w 0x2a4a3eec6eb07d2 0x16ec3b3481f8096 0x2196077814690c3 0x1eb2439c8890f4d) (w 0x182e49488410c16 0x123a43cc30f130d 0x654338448f89d2 0x69c04844e98d02)))) (q (q (q (w 0x52602581488123 0x1fa2430c8611001 0x14a243ec7d90c06 0x1eb21b7c36f034e) (w 0x2b52389c713181e 0x1dc2219c4330872 0x202a442c827032a 0x1c32443ce391bde)) (q (w 0x22c0a4470d887e 0x223e0258aac9113 0x20f2449c04b117d 0x1dd244bc5b10b6e) (w 0x22ae44b87730b56 0x22de3f385711065 0x22fe3f485711069 0xa9c5e3810902e9))) (q (q (w 0x52e025814a82eb 0x13d222ac04b08a9 0x12c4d044f58096 0x1176025845c9187) (w 0x116222fc04b08bd 0x12c22b44598096 0xf2e02583ca88af 0xf221e6c04b0799)) (q (w 0x12c1e743c98096 0x21a60258868879f 0x32b2463c04b164d 0x12c54e48cf8096) (w 0x66025801891cb 0xc2a474c04b16e1 0x12c4d3430b8096 0x23ce02589d691e3))))) (q (q (q (q (w 0x2aa48bc04b1419 0x12c66340ab8096 0x24e60258b3a9253 0x2d6a49fc04b1991) (w 0x12c33749458096 0x25260258af48cdf 0x367a4adc04b1ab5 0x12c636495d8096)) (q (w 0x25a60258dc492c7 0x37424b9c04b1bb5 0x12c6bf49878096 0x267e0258aaa9337) (w 0x2a3208cc04b0231 0x12c01b49a18096 0x21b6025886c806f 0x2af228ac04b0a29))) (q (q (w 0x12c72949a38096 0x1e60258078934f 0x33420fdc04b03f5 0x12c08d49b98096) (w 0x12e02588a68237 0x229e50085391a5d 0x11424ddc0251875 0x180c41f49bf8ade)) (q (w 0x1f3440d8a689387 0x1d466286fa93af 0x100c2f783b107ba 0x277c5868aa693bf) (w 0x294c25387f70d5e 0x206c4eb8a2d15b2 0x2ec24ebc4030f9a 0x29da4ebc9d70946)))) (q (q (q (w 0x17bc66249df8bde 0x1a1c03f815d0d5e 0x1bec4eb87e502be 0x27ae41f86050f52) (w 0x124c56c8bb114d1 0x27be3e6881b0fee 0x181441f49eb93d6 0x1bea4fac1570f52)) (q (w 0x1f942f7878f19aa 0x1b5420a868713ae 0x1d2a4ebc9eb13ea 0xb4c5e1474b8a8a) (w 0x27d6097814893d7 0x151416c87450e95 0x4f43704745830a 0x18143cd413d9ac6))) (q (q (w 0xd54225474b8ff6 0x27de2498403177e 0x1fbc35386630ed5 0x1fbe2f785e91366) (w 0x27e634d86050d65 0x283641686050f45 0x2e5427f81f90b11 0x359c3ad4a1184a2)) (q (w 0x1d3c19e82709427 0x208c30287a0943b 0x1f5430287969047 0x115620e8454943f) (w 0x1a2a51dc35b08b9 0x380c30287e90102 0x29061288b9e947b 0x290e3f486050f31)))))))) (q (q (q (q (q (q (q (w 0x291609e841d08bd 0x295637f86050dc9 0x117a537c6051069 0x3a40a54a7386ba) (w 0x2a4e302868a951b 0x1f5c3b18aaf0dd5 0x16162c287e08faf 0x29ca54dccf715b5)) (q (w 0x16143f44a738bd2 0x1bd454287888b0b 0x29cc54ec6a90d9e 0x2a9601381ae94e7) (w 0x124c15482650fdd 0x25fc3c38d270982 0x14343de851106aa 0x1d140c6818b06ae))) (q (q (w 0x176a1abc9d702ba 0x13062c1832f09fe 0x17ac5098bff1461 0x14023dec25b0446) (w 0x27dc5d887ef94d2 0xd5c26087bd188e 0x16142738a9c8983 0xf8c5ff8cb10286)) (q (w 0x28b4280815702be 0x1ec23deca6918de 0x1c1447b85030c72 0x145c3da87c51c42) (w 0xcf40078013067e 0x117231cc7bd0012 0x2a742f487bd86ba 0x50c0ab813d0b0a)))) (q (q (q (w 0x18e4239849313ee 0x5741df84c11976 0x2ac1ab89d70a0a 0x331434c44c18bde) (w 0x16162f787810dc6 0x1fcc3558cc50ded 0x2ffc2f785851a8a 0x2a6c5ca822304b6)) (q (w 0x14140ae8745143a 0x130416485ef0156 0x2b6c13d8c0c8b0b 0x18e61648a7f1626) (w 0x6a41ee825b0691 0x311c29c85230b42 0x100c4fb844b0e32 0x18e424e84930b0a))) (q (q (w 0xd5c28287450982 0x27dc5348a2c8693 0x32ec2018719188e 0x2740288d928983) (w 0x329450b84350346 0x16161648b951626 0x6bc46a809d043d 0x1a84542877e8e33)) (q (w 0x29cc509c6c70dd6 0x1074210813d0286 0xc65483a30986 0x27ac61085850e32) (w 0x31bc0ab815f06a6 0x32ec0ae874514d2 0xd5c1a4824b0982 0x26b42818d1e8b0b))))) (q (q (q (q (w 0x1ed43e287b11c42 0x1614004834b0a2e 0x13044eb85eb0bd2 0x16161ab83490496) (w 0x43c1d88c7d03ed 0x9dc2c482a11352 0x30bc6af84ff09f6 0x2e545088e751842)) (q (w 0x92c0ae87450592 0x13fc51741f78926 0x26cc52044fb8496 0x13ec0d780091abe) (w 0x1d142c2849d03ee 0x7de1a4824b06ae 0x108423684bf18a9 0x2bac5348c4114a6))) (q (q (w 0x148c0d28e13115e 0x32ec26081f70a72 0x14141ab83490496 0xb4c61041f782ba) (w 0x2c1c10e434985b2 0x37ac28043578436 0x161603e814a89f7 0xde2310c6210cf5)) (q (w 0xfec4d243798322 0x11bc0868d9d0802 0x1f3440d8b0b0c52 0xa1c6a98d8506d2) (w 0x2e841fd8bd48c53 0x225c3e6881b0c52 0x18a61438d531b0a 0x201c31484e30fc9)))) (q (q (q (w 0x1602314c15f02b2 0x14bc4f847199742 0x206c1cd8ba10a0a 0x21a2457c3690f9a) (w 0xe8445749ad81de 0x23f64f588fc915f 0x354c6c288af112d 0x13842c04a11850e)) (q (w 0x20dc46186869483 0x2e84403885907f6 0x206c2398493091a 0x239c1b488970f9a) (w 0x36141438d531422 0x2ecc28281aa87f7 0x292c1fd84e11482 0x36143e683691422))) (q (q (w 0xf321fdc2871aa6 0x33543c74a1186b6 0x53c3438e310daa 0x1f9414385f502b2) (w 0x267c37d4a7387f6 0x1a1c11c8329051a 0xfec3f285f50bd2 0x384441b8a730f52)) (q (w 0xa1c6a98d850936 0x133c41f428d912e 0x1b5440384e3153b 0x1f94146814d02b6) (w 0x126c708883707f6 0xa1c6a988971b0a 0x254c3f688e4851b 0x1e3c2fa85e90daa)))))) (q (q (q (q (q (w 0x17c4508846e8fdb 0x361424d83fb0fca 0xfec3f2807f112e 0x201c343857d1c62) (w 0xfec1438151029a 0x29cc3f687a88afb 0xa34090857d0df6 0x15f65a283cc851b)) (q (w 0x2bbc708827f1921 0x17d42f4832494e7 0x1a1a555c2a91692 0x17d40aa8aad933e) (w 0x1abc07783fb0fca 0x301a3f6c7ed051a 0x3bc1fd87e50bea 0xfda55cc28d0d5e))) (q (q (w 0xedc5d083590a0a 0x1cd41268c690b16 0x225c3e6881b0a72 0x2ac146831f1b0a) (w 0x354c2fa8e311572 0x50436a4735850e 0x120424286449573 0x2afe2f484f4957b)) (q (w 0xca2562c2f9107d 0x1e3a565c5f50bd2 0x364427945478a8e 0x6c441f85e905f2) (w 0x1cbc11b83e90bd2 0x1fb440388371596 0x1f9414686af055e 0x121440c87cb07f6)))) (q (q (q (w 0xa3435787ed100e 0x1cd441b83e909ea 0x201c1fd87e50bd2 0x8de1438e310fda) (w 0x2ab216ec27f05b9 0xfec3f285f5046e 0x1abc1438e3101de 0x17d44cf4237851a)) (q (w 0x1abc07783fb0fca 0x37745cc42f9851a 0x2e844f58de90a0a 0x104c634840d06b2) (w 0xbe4343825b1682 0x1f3440d85390e8a 0xa1c6a98d85112e 0x104e2fa814a85f3))) (q (q (w 0x201c0a98e150c51 0xbe441b883f02be 0xa1c71882370f52 0x1f942fa899f0d0e) (w 0xa1c71880ef07f6 0x20fa11bc28d0d5e 0x2baa146c5e90a8e 0x28b4282852316d6)) (q (w 0x176c5398bb1175e 0x8dc3b987cd1036 0x6445fa42f98a72 0x148c111875507ba) (w 0x31045be88c904e2 0x294c24e84090a0a 0x1f3440d82f90926 0x8dc3b985f10bea))))) (q (q (q (q (w 0x108457f42f98a72 0x206c20189b307f7 0x25ec2498bb10f9a 0x17f431c454785f2) (w 0x18e65348ad88c53 0x20a42dc854713dd 0x73c07342f985f2 0x23342a48435030a)) (q (w 0x2c523846d1b56 0x58404d8107059e 0x1952073c49309c2 0x1dcc0478547922a) (w 0x1cd624984e1046e 0x2a2c16488a51949 0x1fb41a785a88fdb 0x124c0738b13176a))) (q (q (w 0x39c04b854681cf 0xbe411b87730e6a 0x2c4a073c49309c2 0x239c0b088ed086a) (w 0x11bc02a808f020e 0x39c1b48b0b1482 0x8dc3b987cd1036 0x22bc52540e78926)) (q (w 0xb2453d473581ce 0x11b408381610fdb 0x23b456b85a7086a 0x1dcc3e6881b07fa) (w 0x1cd424982f9046e 0x30e40d80c2912f 0x2b64061835f00e1 0x101444b40718926)))) (q (q (q (w 0xbe4073873500e2 0xf44031865480e3 0x34cc23684690212 0x13f456b85a7086a) (w 0x1f3440d83fd11da 0xbe424982370ee6 0x39e26a8ad88187 0x23b40618b5f1615)) (q (w 0x1ea4343823901ce 0x206c038815702aa 0x20dc2fa85e90f9a 0x2aa038c49305f2) (w 0xaa411180c398b6 0x88c11780c287a3 0x1cd603a814a8187 0x1abc3fb8a850f1d))) (q (q (w 0x225e038815d0df6 0xc9c43c83d10649 0x225c3d4895307a3 0x17d42f487cd0daa) (w 0xbe441b82370ee6 0x2aa244bc07112f6 0x21a20f4c1e90a0a 0x1dcc4a588af80ea)) (q (w 0xf542804953846e 0x316c10f84db18f2 0x7a438088c90a52 0x206c0d289530a0a) (w 0x1dcc17c87a90f9a 0x266c3aa41e9846e 0x1abc34380f103d2 0x55c0a881550f52))))))) (q (q (q (q (q (q (w 0x1c43fb897b112e 0x114c1e640718df6 0xbe441b85f119ba 0x1bec03887e50116) (w 0x56c6d686ae83d3 0x1bec03887e503d2 0x12410541e98fee 0x11bc000835b1ae6)) (q (w 0x21a407480ed01d6 0x12604585f10bea 0x12435784a914d1 0x1cbc3e587cd1036) (w 0x8b403887e50ee6 0x111c2df82f9106e 0x124c28982370b82 0x4a2229c6fb03d2))) (q (q (w 0xf4649851f0546 0xb3c0ad88cd08de 0x12435784a9020e 0x1c43f2872f0f96) (w 0x16fc17c8837045a 0x2e9428985c1088e 0x124c11b87731612 0x7a42298ad90df6)) (q (w 0x36540f383268093 0xca415a82b90c36 0x5443578631045a 0x7a422385bf0092) (w 0x17d42f4872f1032 0x20dc2e082370be2 0x267a024c51305f2 0xaa447181e781d2)))) (q (q (q (w 0x1dcc2f486870652 0x1c43f286fb046e 0x7a62fa80490156 0x175c14f810912ed) (w 0x2f62151c1a511c6 0x86c32a81750212 0x8dc3b987cd11aa 0x8fc1618c1882eb)) (q (w 0x5d411181e90546 0x6942498ba51612 0x1dcc2fa80490156 0x325c2eb4175846e) (w 0x14141b841e98586 0x24611f80910547 0x26ea229c1b7107d 0x129c087800313aa))) (q (q (w 0x29240f488e318b6 0x2ac0d287cd0586 0x8dc3b985f50092 0x91462d44a982ea) (w 0x1f340488c19059a 0x24611b8773034a 0x1aba122c1a51949 0x914167888f01e2)) (q (w 0x1fdc25480910d0e 0x1bec11b877302ea 0x12405580710fca 0x267c60b40498bea) (w 0x1f344718c5b01d2 0x1dcc3d482c90bea 0x79c1524091846e 0x5d6045820d0322))))) (q (q (q (q (w 0x57c34387cd0186 0x1f9416480910eaa 0x17c417c883700e2 0x1dcc02487a90bea) (w 0x2c4a024c6fb046e 0x12d456c4091932e 0x24467885490712 0x2c4c21a8a8b05f2)) (q (w 0x8dc3b9897b0926 0x88c0ba86868123 0x17c42fa8b9502be 0x1d5416487e50df6) (w 0x1dcc5458c8d0122 0x124c3e68071046e 0x1a1a0f3c04912f6 0x13ec0af83e30a2a))) (q (q (w 0x2443aa808b03ce 0x1f341648a8b191a 0x8dc3b985f50bd2 0x1f9437d82f9106e) (w 0x25ec249882900e2 0x344c25d40918092 0x267436a41e79036 0x2b6426284d5107e)) (q (w 0x166c646843503ce 0x17a43e685d70bb6 0x25ec249807105f2 0x91604887a90092) (w 0x12a641f89950da9 0x91415485f509aa 0x223a26dc0910f52 0x1044459868701d2)))) (q (q (q (w 0x316442f86868823 0x104457f8ad7086a 0x91415484db15b2 0x1244bd80910f52) (w 0x206c37d80710fca 0x20dc2fa85e90f9a 0x2c843f2404985f2 0x228c36a8369025e)) (q (w 0x9542fa8151020e 0x8dc3b980491b92 0x37ca038c78f0df6 0x2c54f82e1013a) (w 0x2e6c60a8275000a 0x2460d288e3054e 0x95404888530ea9 0x1e43d486af0576))) (q (q (w 0x8dc3b985e91b92 0x2460248a5d107a 0x1f9403a83a11495 0x4244cf814b0caa) (w 0x1c404880e90216 0x372452e82550bea 0x1bec11b87730092 0x12a2048c15b00e3)) (q (w 0x1ea415d85f502aa 0x1dcc41e85e900f2 0x1243578071046e 0x15f40a540498122) (w 0x3062038c5f10bea 0xb0c16781cb1cde 0x11b423784350bae 0x18a2048c2370ee6)))))) (q (q (q (q (q (w 0x33d432a8ac711fa 0x244083810b0212 0x1f3440d8ba106b2 0x162402482370ee6) (w 0x2462c585450a86 0x175c458827b0de5 0x34aa122c2c303d2 0x91424d8cf51162)) (q (w 0x158405d8c190586 0x8dc3b98091077a 0x162c2a285430b12 0xa9e0a081648123) (w 0x6045ca827900a2 0x336c5248dcf053e 0xef61338d2085f3 0xbe45e4808d02e6))) (q (q (w 0x17446b58cdb1832 0x1f34246849b0776 0x151402482370ee6 0x5ca17cc0a70b16) (w 0x2f2413d808d1a42 0x104616181e90bae 0x25404783ab15b5 0x175c6488ad508da)) (q (w 0x42421144a989c2 0x10dc16782a68847 0x23c0288433191a 0x2e5425484230caa) (w 0x104460c8b9f03f2 0x24405382f909c2 0x162c29c85430a8a 0x8dc3b987cd0b12)))) (q (q (q (w 0x8b43d440a78092 0x8dc3b985e9006e 0x151a153c049100e 0x8dc3b984e1011a) (w 0x30640f680ba85f3 0x2b8c16182cf0396 0x1954297810908da 0x72e11b87730f9a)) (q (w 0xb0c12283910bb5 0x7740268c190176 0x87410f8c850396 0x8dc3b982f91bfa) (w 0x19540848a7c8397 0x2ec03780651832 0x6940d188b10a92 0x1f92032cdfd043e))) (q (q (w 0x125c03280951236 0x72c239849b1742 0x29c41b82a70156 0x1dcc2fa87cd1036) (w 0x1960248807046e 0x1ae05d806b02c9 0xf744c983a10ca9 0x106c4f288f880df)) (q (w 0x1bc4c784291506 0x25ec02482370ee6 0x40c1d5805716ae 0x6944a588e3053e) (w 0x52c03a807d0156 0x38442fa87cd0d0e 0x25ec11b8773059e 0x238c08182a280df))))) (q (q (q (q (w 0x1f9404580ab034a 0x25ec11b87730bea 0x147c4bb829e814f 0x8dc3b985db0bae) (w 0x72e4bd83a107c2 0x1952122c1e91949 0x1dcc16780310396 0x113c037897b046e)) (q (w 0x111c02485af193e 0x1d405384730df6 0x111c22786fb0826 0x1dcc0248c9f059e) (w 0x1b52018c5af046e 0x1be3c788e5029a 0x1bc053c5850d0d 0xc407f88e30eaa))) (q (q (w 0x327c227897b059e 0x1dcc2fa84470b5e 0xc637d8049046e 0x20fa037c10b1129) (w 0x17a401b87a9129a 0x12440382370ee6 0x171419441cb8f1e 0xdc3d485f5107a)) (q (w 0xa8e11b87730bd2 0xd1217cc049100e 0x150c32984351baa 0x233424485d708da) (w 0x11cc08b82cf020e 0x150c5e241178b82 0x2d3c1c8c5db0bae 0x17d43e6881b074a)))) (q (q (q (w 0x1dcc2f480370f52 0x11b40248807046e 0x104e04583cc8823 0x2b12034c56100d1) (w 0x206419483270572 0x19142fa85e90e5e 0x17a401b87a90822 0x45c3578473100e)) (q (w 0x1fdc0e5883705f2 0x8dc3b980490062 0x206c3e688190f96 0x1f9420380908823) (w 0x1a1c03a808b04a6 0xb0c4cd88691832 0x1dcc2f480370f52 0x3a40248807046e))) (q (q (w 0xd642d38c188867 0xf74563839d04a6 0x1d404587e5080e 0x52c37d87cd1036) (w 0x1bec2f480370bea 0x1dcc2fe8049100e 0x176c2a185d7046e 0xe744cd8686873b)) (q (w 0x195421985db19ea 0x1044074810b0212 0x1bec2f480370f52 0x45c23985fd100e) (w 0x1fdc0e5883705f2 0x8dc3b980490062 0x206c3e688190f96 0x2961fa80a4822f))))))))) (q (q (q (q (q (q (q (q (w 0xa820e5c0e910d1 0xbe615288e31502 0x201c2f480370156 0x1dcc16485f50092) (w 0x17d4546839d846e 0x912208c7a90af6 0x305a122c97b034a 0x1f3462d84339186)) (q (w 0x201c2f480370156 0x1ea416485f50092 0x2e5221bc2370ee6 0xdc05582810866) (w 0x8dc3b985e90f52 0x11cc02488070bea 0x125c2a485d50e86 0x15ec239843712f6))) (q (q (w 0x8dc3b987a90592 0x8dc3f687728867 0x10dc60e8c5a886f 0x17a401b80ab0f9a) (w 0xb242fa8049100e 0x8dc3b9839d0212 0x1fc1ef87e4873b 0xe0c60b82150822)) (q (w 0x6944528b9503ce 0xe740f4828113d6 0x17a401b80ab0df6 0x15ec2fa8049100e) (w 0x1ea45458b130592 0x2ac12282370ee6 0x12440385e9006e 0x1dcc3d482c90bea)))) (q (q (q (w 0x189c21941e7846e 0xdc05582c903ce 0x8dc3b985e90f52 0x79e2fa8049100e) (w 0x1dcc2f480790f51 0x79e0f38245846e 0x2e840b1840d0121 0xc044e98b131446)) (q (w 0x85c0f58c190502 0x1f3462d897b1036 0x92c5ca87451cea 0xdc05581e7106e) (w 0x17d402488070bd2 0x1dcc3d482450592 0x2e1c0b94091846e 0x274c5118d2102c6))) (q (q (w 0x13ca1cec1a30602 0x1b542c48a9d07c6 0xe7460c8c2d03f2 0x316c4bd8e750122) (w 0x9141648745172a 0x2ac0f388370496 0x17a43e687a9006e 0x201c11b87730bea)) (q (w 0xf545cf40918092 0x2d342368471091a 0x3064150826b15c6 0x316c4bd821d0336) (w 0x2a343e682370ee6 0x87403a85f50df6 0x1bec2fa8a8c83cf 0x175c24d8168848b))))) (q (q (q (q (w 0x2e1c12282a104f6 0x24418f804902e6 0x68c3e68c5b12f6 0x8dc3b9821d00ea) (w 0x25ec0f383bd03ce 0x1f3411b877318b6 0x1b5454e85e083cf 0x11cc5d085c70282)) (q (w 0x9dc13d82790bae 0x201c2f487cd1036 0x171c26142458092 0x1f3440d8ba108c6) (w 0x171c54e8ab884f3 0x20fc1ac82f50bca 0x166c14082830b4e 0x9e42ed85d70a86))) (q (q (w 0x316c4bd85e91036 0x1e3c3e682370ee6 0xa8402488070122 0x13402b805b048a) (w 0x316c4bd83bd02e6 0x8dc3b981a30f9a 0x23fc41f424583ce 0x11b442481410daa)) (q (w 0x33c06382630df6 0x5cc0848d2115c6 0x7ac0ee85890f1e 0x91460c8de903da) (w 0x206c0cd81a303ce 0x8dc3b98c5b12f6 0x42432a40c78f9a 0x23541528cdb03cf)))) (q (q (q (w 0x316c4bd80c7043e 0x31e3e682370ee6 0xe5a122c5f50e69 0x22451a86450ab6) (w 0x17c42fa814b028e 0x176a13cc481090a 0x11cc13c87e51586 0x201c39787cb1032)) (q (w 0x16c0e988370092 0xa0e23285da84f3 0x87402d83e11586 0x195412288d50336) (w 0x25ec37d810b0212 0x1dcc62d80c701d2 0x219a1cbc7cd046e 0x9e41cb87e507d2))) (q (q (w 0x66c10e878f1062 0x42432a824511aa 0x12440380910216 0x25ec37d81070d5e) (w 0x1f3411b877318b6 0x916063883701d2 0x31c135827b18bd 0x316c12282a1054a)) (q (w 0x2c11b87730f9a 0x99c0638a7a84f3 0xa840d1827902e6 0x91415287cd18b6) (w 0x982063c2370ee6 0x2d413042458172 0x79e08581e6816b 0x242019c0bd0065)))))) (q (q (q (q (q (w 0x88c05ec78f08a6 0x26d42a440c7818e 0xe5e075800084f3 0x20fc0488aab018d) (w 0xe760e38626818f 0x238c07488690df5 0x9544a580750122 0x2d3c11b8773018e)) (q (w 0x17d42f4821b0446 0x31c12a81a50122 0x242208c2370ee6 0x69415282a9051a) (w 0x8dc3b980c704aa 0x1fc1268686851b 0x292c43487530fca 0x16c37d839d0a0a))) (q (q (w 0x3a40f3805311aa 0x37240d28411051a 0x8dc3b980c704aa 0x325c50040c78122) (w 0xf8c27a428d8586 0xc005810e8823 0x17a4208858a8867 0x12b221bc049100e)) (q (w 0x169c6388b850246 0x30641618a011c22 0x14e421b825304b2 0x8dc3b987cd1036) (w 0xc46e4897b0092 0x30431e42538fee 0x222c3f240c1885a 0x21c04180c108ae)))) (q (q (q (w 0x20640a3814b00ea 0x3a4603872f0f96 0x17842fa80c70eaa 0x17a427a83ef07e2) (w 0x12440386fb0062 0xc412988370822 0x12440385e90fee 0x121424081168107)) (q (w 0x31c3aa8049100e 0x187c01989c48183 0xbc43c74033810e 0x9cc15c803302f6) (w 0x20641948327028e 0x17d42f4872f0f96 0x3a406387550122 0x41c35780c10142))) (q (q (w 0x1bec11b87730106 0xa9c0608abf07e2 0x41c3578049100e 0x1d5411b87730106) (w 0x25bc41b4033818e 0x8dc3b981e70066 0x31c3aa808b0fca 0x17d40a580830df6)) (q (w 0x1bec05386fb01d2 0x31c3aa85f501d2 0x740da862c8067 0x83410580bf008a) (w 0x20e139814b0292 0x15746e485391ae1 0x25ec0328254814f 0x88c019881b014e))))) (q (q (q (q (w 0x1d541158687080e 0x201a032c091018e 0x1e3a053c049157e 0x178208bc09105de) (w 0x185c09682ff1b22 0x301c05f85e90c26 0x1e3a096c61b0bea 0x4b400e820f05c6)) (q (w 0xc9408b8b2d162e 0x17a439787cb1032 0x29c1f3808b0be2 0x8941138049100e) (w 0x31c3aa8c070122 0x170a08bc5f50fca 0x206441f812d9b22 0x24402488070f96))) (q (q (w 0xaf40768dd682f7 0x186c311863702f6 0x1cbc3e58819165a 0x8dc3b985f10bea) (w 0x1d5411282270066 0xc8415480bf018e 0x15145c4417b8122 0x2a444bd88cd0936)) (q (w 0xadc15a883d0d5e 0x301c08b82a902f6 0x24411b87730bea 0x1d5404583e30066) (w 0x29c3f283e7018e 0x45e1118049100e 0xcc11b82a50ee5 0x17d408b814882f7)))) (q (q (q (w 0x1f9406387550116 0xca40418326822f 0x1cbc3e588190107 0x2442f885f50bd2) (w 0x1f9406387550116 0x31146e44117822e 0x79e32a80331522 0x25c40bd85d119b1)) (q (w 0x25ec12a8cab0b16 0x1a1c047809303ce 0x2f4111822b00ca 0x1dcc05383e3022e) (w 0x31c3aa8091046e 0x278a032c6fb0066 0x1dcc237846d06d2 0x11cc01980c7046e))) (q (q (w 0x29e03280310fee 0x1ac2708bb106e5 0xb0c1678c1916ba 0x1242378b61054a) (w 0x9542fe8033063e 0x1a1c11182370ee6 0x24406387550456 0x11cc05380310fee)) (q (w 0xb3c5c4406b80ca 0x17f403580c10d5e 0x31c11b877304aa 0xc43fb84730066) (w 0x29cc151406b80ca 0x1d54024880708da 0x1fdc2398033018e 0x15844d240bd8062))))))) (q (q (q (q (q (q (w 0xcc23687cd1036 0x186c5a4812c8183 0x1f2c40c8c1904de 0x24402488070e5e) (w 0xd940608588822f 0xcc05e822308de 0xc43fb806b08e6 0xb2c01c403380ca)) (q (w 0x20fa01cc1a10a7a 0x120c1128227022e 0x20f424386af0072 0x1a1c02488071522) (w 0x24406387550456 0x1ac03280bd0446 0xce01982370ee6 0xc43fb847300e1))) (q (q (w 0x1bec06387550116 0x19405387e507c6 0x7d454840318066 0x88c2294033961a) (w 0x12628282708073 0x2443c782f5107d 0x20dc04885e910f2 0xc606387550062)) (q (w 0x1142032c39b17c9 0xc4228406b8ada 0x20fc301845080e3 0x29e54580788123) (w 0x1c405ec0350f1d 0x20fc494883080e3 0x20dc05e80310183 0x45e0058ce2818f)))) (q (q (q (w 0x2682096c2c11831 0xe3c01f417b861e 0x7d617e887883cf 0xe020bdc56d02f5) (w 0x5da11bc9430ada 0xfb41e64177812e 0xf74039805c84a7 0x9660d2852880e7)) (q (w 0x24fa138c4030065 0xd43bc427387c6 0xa9e44480aa8547 0x112c15ccdf707b9) (w 0x1024249874b0bde 0x1c4c4118a1f14a6 0x236430584a713f2 0x287c6de42bd94aa))) (q (q (w 0xbc646c88230c16 0x27e409589df14a9 0x182c249874b094e 0x115426142ff91b2) (w 0x11cc2f48cfd05fe 0xbc415e84930e96 0x287c02488d90c16 0x236430584930e26)) (q (w 0x140c5804049857a 0x275c2f585e9106a 0xec45868cfd105a 0x287c52984090092) (w 0x124c3a587131046 0x12615e88d90c16 0xae6204839b0571 0x1fc36081550ce9))))) (q (q (q (q (w 0x1de44ef8cc5025e 0x1d2c2f782b91486 0x181425389f90926 0x182c50f8a530092) (w 0x295446c87131046 0x208c54a8a2c8093 0x236438980490806 0xae42a18a688573)) (q (w 0x1c4c4118a1f145a 0xae602488d90c16 0x2c1415eca6f0f49 0x290c3a58a950a56) (w 0x14045d78a0d0572 0x12446c89d71046 0x19d2178c60b0e26 0x1c14e42ff9526))) (q (q (w 0x1d3c5064007801a 0x182c389835b06ba 0xa7615c8a430e96 0x290c2f58505079a) (w 0x23643898415147a 0xdce17883e30572 0x1c120896b1755 0x17ac61b83cd00ea)) (q (w 0x2ac14e83e31486 0x17bc15c850506e6 0x182c02485d30b4e 0x287c38982f11366) (w 0x17a455a88d91046 0x2834281829d0bd6 0xbc4207850516ca 0x275c15e8a1f0572)))) (q (q (q (w 0x2b7446c860b0e26 0xa745b28a0d0a06 0xae402485eb0bd2 0x14141788a1f081e) (w 0x2364305871313ae 0x2ec41fd429d857a 0x100c3058049053a 0x208c50f87131366)) (q (w 0x17bc4cf42b991b2 0x29cc23680e914aa 0x182c024829d0572 0x100c521841505fe) (w 0x2ec43f788d90e26 0x182c50f88230092 0x2aba024c8d90e26 0x25c02e429d84ca))) (q (q (w 0xae61d08aa31606 0x116a15ec5391c25 0x174446442f191de 0xbfe413877111c6) (w 0x355a1b9c5170f69 0x384c575438185e2 0xf8c1e5438f8a72 0xfc603e814887df)) (q (w 0x11421fdca3109ad 0x15bc40144158092 0x10de43180aa885b 0xdfe575837f0a41) (w 0x1e62225c9290fc1 0x18043f4444f9c46 0x66c46a809c88a7 0x23ac346445592f2)))))) (q (q (q (q (q (w 0x115e0af815d0cd2 0x162222dc7570541 0x53c17d4489880e 0x135e03a81488953) (w 0x136e3f985bd0edd 0x176a13ec27d0e91 0x86a16ec5d305ba 0x114227dc21d154a)) (q (w 0xf5429245158ace 0x2a22292c21f0b16 0x21dc1ef45478562 0x15862b984508ab7) (w 0x220a2d7c57708a1 0x249c37e45bf8aee 0x19c466a86bc8b87 0x17160af81570dc2))) (q (q (w 0x281a2e3c0350eb5 0x1796106820f1726 0x1ddc302c6031345 0x187e18f84148c17) (w 0xea311ce3d0661 0x704054801f024a 0x176c1c9852707be 0x7e251853f06c2)) (q (w 0x140c3de847315b9 0x42c32e403b86ba 0x239436940a98212 0x24e44438157024b) (w 0xb2454082a101d2 0x1e3401a883b09f2 0x7064178827106e 0xd763c882b10ef1)))) (q (q (q (w 0x2bec024894708a1 0x1dcc08986fa8727 0x13e62db86768947 0x1f0a1c3c3870835) (w 0x106e19b833b0a9e 0x1522293c5b30061 0x17540c2854f871a 0x15743fb462994f6)) (q (w 0x18c62b986768c5b 0x206c07480fd0c59 0x18de07e845e8c5b 0x20f231eca0508a1) (w 0x18042ff883713ae 0x1a1e09781468ca7 0x20c2389c31b11f5 0x1e3c01a80310a2a))) (q (q (w 0x1d262b583ca8e5f 0x1d2e403815d0d5d 0x28223a7c1031891 0x11e427a47b5855e) (w 0xeee42483ba8f97 0x20662498dab021d 0x1142411c31d0295 0x9045aa482992f6)) (q (w 0x217e427845090a7 0xc2431c9651001 0x222e22888838b6a 0x201c3f5803b1005) (w 0x1bbc2c2867c8077 0x22567058450911f 0x260a44bc30f0545 0xc9a451c3df09fe))))) (q (q (q (q (w 0x175a458c7a71c0e 0x341c40248199032 0x51c37748b39872 0x23ae232893c91b3) (w 0x23be4bf82cf1965 0x1bfa47cc24b19f1 0x23f63c986d913ea 0x1b2a436c5ad10d9)) (q (w 0x23fc405492791ca 0x19f44218d4892a7 0x25ae30186fe92cb 0x21a24c9cc470f61) (w 0xaf43e4499581e2 0x26761d08966932f 0xe845f0802b0e11 0xdc60949a1806a))) (q (q (w 0x225c2f780351a9a 0x1660018058912f 0x268e0918d111145 0x2bec2f789cb00f1) (w 0x345436f8b42934b 0x11cc46187831377 0x21bc12481e90ce6 0x1df44d28c730196)) (q (w 0x1dfc222878d0f0e 0x1e41648941006a 0x26824d2cafb0bde 0x30f41408b95042a) (w 0x2bec03c84450592 0x29a4d0c9410bde 0x26840848b8317f6 0x69401583dd07be)))) (q (q (q (w 0xa045ca82150422 0x1e422282c9187a 0x26864a085ef15f6 0x12ec4c1846517f5) (w 0x9244d08d1311da 0x169c1408b95042a 0xac01a87870efa 0x1e41648c3d034a)) (q (w 0x2bec22289410bde 0xb244d281a514f6 0xd43bf844500f2 0x1d6c2f78afb1282) (w 0xc6e47d831b006a 0x260e150827b14f5 0xbe603c82c905f1 0x111418d8c231282))) (q (q (w 0x1f8a18dc5ef15f6 0x1fa4293831b0896 0x1522225c1a50fbe 0x29342ea838d19f6) (w 0x90c43781e904f6 0x32c3d882c912fe 0x112c35d80791396 0xe3617c80790592)) (q (w 0x66e610819b18c5 0x29ea225ca590dd9 0x39d461e86bb8502 0x1e416486470662) (w 0x29c5fd887a9343 0x25fc30a8b83067e 0x2b0a4d2c0790592 0x34844d180a713ca)))))))) (q (q (q (q (q (w 0x85453d85a7134a 0xa6c0d28c3d0422 0x92403c82c90056 0xb44d142158486) (w 0x940bb49a39146 0x9ec31489571346 0x272c65280cb03d2 0x92403c82c9042a)) (q (w 0x5de17c838d1342 0x85619e833f07c1 0xbe61f083ad07bd 0x2c4c2ea851f1145) (w 0x22521c6c0790592 0x222c310489592da 0x2ac4c2888b912a 0xbe41ac84351616))) (q (q (w 0x1d0c053853f0a3e 0x6fc612824f071a 0xb244bf82230452 0xa6c015819100f2) (w 0xbac445424f842a 0x220c49887eb02be 0x10d4585898508a2 0x14fc28f82f906b2)) (q (w 0xdc4bf80a71626 0x144c10a81910156 0xe32053c0790592 0x29c0af849d0b52) (w 0x249c3c140a780f2 0x29c3a1c6ef05d7 0x30941988303006e 0xb2412780e912fe)))) (q (q (q (w 0x2ac01581a100f2 0x2b6c0e28d30814f 0xa6c03c82c9014e 0x1e45da838c814f) (w 0x1e0c34386ca8343 0x57c0a9824f9172 0x25c40d080370142 0x3a405580a7030a)) (q (w 0x57c12740a78056 0x1bbc2b6896c8343 0x2c2a127c8051086 0x206421988e718ea) (w 0x154127815d1a2a 0x25fc04d800f0016 0x1d401581910592 0x317c14087ec849f))) (q (q (w 0xdc164824f1bfe 0x682127c29b0156 0x54c05080e9006e 0x2ac03c80a7049e) (w 0x54c17588b8814f 0x3a401b80a102be 0x1a2c2c286fe8343 0x336c016887a849f)) (q (w 0x2c4c40c849d0012 0x38f465242eb92ee 0x68403c82c9172a 0xbaa0d0c0ab014e) (w 0x32c03c82c912fe 0xb2473a81a085d7 0xb92053c0a700f2 0x17920d0ca071726))))) (q (q (q (q (w 0x1b8a104c2091ad2 0x82610486731a92 0x644176815f0342 0x124c64d41a184c6) (w 0x57c104430380f2 0x2ac0d08b950446 0xb2415082a50322 0x6864c280a700f2)) (q (w 0x1b2c150826312a5 0x29c0a987830dde 0xdc0d080790592 0x15b437789650156) (w 0xa940c881a1100a 0xdc03c82c9014e 0x2ffc4fa40a78156 0x6860ab86c70dd6))) (q (q (w 0x29c01b87d90efe 0x57c18d81770156 0x2ac01b80a70fb2 0x1f8a053c31b02ee) (w 0x57c443417788a6 0x38b41984209814e 0xb140c18185037e 0xb1405388871836)) (q (w 0xe3624780a6837f 0x114e34283f10155 0x8f419884d7142d 0x55c37c8c0b08a6) (w 0x702229c8870592 0x3a4472449d834a 0x1a1e16482a509af 0x317c36f851f1541)))) (q (q (w 0x12745da8b130baa 0xb244bf86f90d0e 0x38a40ab86d30f92 0x1f8c3c6888708a6) (w 0x6fc10480a70636 0x239437f41bf871a 0xb2454082a101d2 0x18a2229c1570db2)) (q (w 0x114c4e581e904f6 0x221c3c982c90fda 0x32c4dd81e888a7 0x238c32389cb121a) (w 0x25fc0ff8453034a 0x114e3ea88870592 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,68915929865478614002499726),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1188999232510689289),(12,8295777898883607280199393268129810),(15,9187519003930297753801),(17,109412682498185),(24,974962),(25,1121528813870252205),(26,516155),(27,869295341987176495),(28,97314430001211),(29,41376765158450676274078043520132309014),(33,130305953980587),(36,1572993),(37,1035913683047768086),(44,1035945575932190859),(49,990907380299702411),(50,7933036814230812237959),(52,72845898136035275971076235),(53,576525631073271855),(55,972895730905047175),(56,8590868590),(57,40047192331988312521137636160897663115),(60,136352395354240),(65,174242850776866923984185120144642984370190),(72,531487435575271486),(82,4169401036211633635336),(83,1080970025722970190),(84,8855405529915917942896),(85,11677450286),(86,114910240563337),(89,9150666051479267893455),(90,72543260780689007853240461),(94,933951),(96,64878837375038),(97,571986937841323036501860556817),(99,1966194),(104,7600851288121161212048),(107,3813548622129587326688620836003866),(108,7869792829053270832865959347404818),(112,1040455772629557383),(115,1121520016703488157),(136,117659959230615),(137,47832447049742),(139,873795096478441611),(140,220377507796802436481744510990),(141,1117024664419754112),(142,113812541128848),(146,8855139778499065405462),(150,6826119560573618430066),(156,127008761110697),(157,69518547749545002758561818),(158,117659959230487),(161,14362787926),(162,819734304602464310),(163,34086941048854),(164,34086941048846),(165,34086941016078),(181,80273610948643),(184,563016478237351991),(185,873790146729820294),(186,3732416486374660711402424060076049),(187,131955220815950),(188,124804368777350),(189,64878769872943),(190,873791246241448070),(191,873793445264703622),(192,873797843311214726),(199,107214464712872),(201,74960116115567355575648304),(203,10847144907794660253702),(204,10847144912192706764806),(205,8412539555311223431340),(208,557135284479223050790446260271),(213,69823804979453883109982342),(214,1117024664487125199),(215,1035927981128999046),(216,576496490458308633),(219,68723839295536),(220,148112384208338605252131698888333815527873684424752051409866317896),(222,7301984406539018407394448899768392),(223,1080970025722839118),(224,72544035548447001480658975),(225,126455515504777),(229,83017490227214),(232,616559429491433382307091914888),(236,783686811523465230),(237,2150183021712667094620374800023562),(239,11678351531),(240,11544125578),(243,977373488317800582),(244,1121515066753458342),(248,1121528813870096557),(250,4722929494949835956253),(251,1121528813467476097),(253,74961887142613322904313953),(254,6715317473095247585306),(260,1080970025723109454),(266,13893132430),(276,8486331036855090684078),(281,123616834470152191827386402),(283,508932599234945041),(285,2271877479334687806636249575604240),(290,8855378513267701153960),(295,648586520223408150),(297,4169459600052776476686),(298,16644882551),(300,1040455772025577647),(303,83570333179928),(308,12215287987),(309,12081062034),(310,12215279762),(312,9187564043226247192749),(313,114907086069848),(316,8855486620552029077654),(318,136904768463029),(321,9187523502031762817175),(326,9187564043223428407462),(331,1121523863517585558),(334,4243142982560129671199),(337,12885426239),(339,783669770032767002),(348,936862533691736203),(350,136905372786883),(355,74961665921321318558793817),(366,75264192533143952200892568),(367,1116994424628682904),(370,32989308665898),(371,94012271190042),(372,32989308600346),(373,68009715174664752241762432),(376,1116998272919207993),(380,113813212414094),(381,14362869846),(383,5050914270840438401461761145094198),(385,8302003213204337115264),(386,12886450332),(387,1035951623716331725),(389,616566985867709923647262564411),(393,819754099772031039),(394,1040455771018895529),(395,819740354534367366),(397,639039),(401,9150666051479267909830),(405,75264524556531678234378434),(418,14794739153262386675778),(420,75264044855604722401665196),(426,16175112400),(427,8597218666330316988586),(430,1116998264596930615),(433,8412728726839155613899),(435,562985691307704350),(438,127007486042247),(439,1040455773166362759),(440,8523413693231168536710),(441,14497112150),(442,15571148998),(444,7302080965559851194136735783862312),(446,1008923428546789520),(447,70126220951341723503149250),(448,614076294640189571749867085846),(450,13825335399),(451,8855446081008154804368),(453,8892123369431062618246),(454,1117024661936726094),(455,75264524642109967228846280),(456,616566985757439349450776002744),(457,131954281201694),(459,1012654900665982928595003195398),(460,1486230763086635018),(462,100617193644201),(465,113263389532298),(469,873796744135131270),(471,571996609764109536384279568406),(477,8892357585753643434160),(478,968375087236817043),(479,9187564043226314096814),(481,596757225045801650684908077250),(484,495439944778072134),(485,495439944778072078),(486,495439944778039310),(487,495439394686681102),(488,571986937804181850375137509436),(503,941312800562167822),(504,279249017500811281),(507,5050916748232006472816148891484312),(509,1035927973074952206),(520,114907555831896),(521,4058644027621698297887),(522,105561036013630),(523,1117015867252219962),(524,972895731106586825),(525,7382859843),(527,1522263958689046546),(529,972895731307700371),(532,117661972979858),(533,4243142982560129671193),(534,123152752238688),(537,117657945956491),(539,105565331505198),(541,1008923972597653593),(542,119309226336310),(546,16174817343),(548,4353949547791886106646),(549,55314924076472482522644510),(551,9150512907648506642489),(552,70376663924798),(553,616566682751117596511142158460),(554,510089633608674139846841860230),(555,557131354104993537162117111836),(556,531473140380483606),(557,6789226075717619671066),(558,531473140380385302),(559,531472590289027094),(565,8596714223584733085734),(580,1085497266461343889),(583,16644964481),(584,131955220668495),(588,8412692696941886718105),(591,16443482301),(593,100063209250830),(594,8412728726838417309849),(596,117658281517142),(597,1085463728604979342),(600,8892371089404491858087),(601,8855301943827094438029),(603,12282355847),(605,75264487744119319828267208),(607,8117513261617339621523),(608,9187564041576979751088),(612,123314123386407213708361757),(614,455617248347785962607578832910),(619,83017087574045),(621,117659958960234),(624,118761685377159),(625,62128917282895),(626,436881601528569878),(627,463918595744325646),(628,8486322008206566809616),(629,4243016880121228550169),(631,1044962121035858055),(632,316950433453469273119349243935),(633,70375254491216),(634,70375254458448),(635,1121523865866707160),(636,576523981604479031),(637,8486322025807343861928),(642,227),(643,486447590205251631),(644,270248416054075421),(648,16711983320),(650,576525631073640510),(651,14497276099),(654,517946946456313898),(658,596757225156504630374375481510),(659,974951),(662,648586521364127759),(663,7969961822627082592394),(664,74960485185556821607710782),(665,8486470661088258187398),(666,1085494518957662409),(667,562982392370012186),(675,544971293200973879),(676,1080992019110232232),(677,1117020816129196200),(678,9150666051479267508390),(679,1080992019110371496),(685,7674777888649905578151),(686,8523422700980246069390),(687,563014832191553595),(688,576525630670618671),(689,16108069036),(690,15906611372),(702,65289926854581615318982670),(704,69823436044572409723961478),(706,279249017500778513),(719,6494042121949904592922),(720,8892371100401353334978),(724,16443408564),(727,576525630402183215),(735,3800308532600855978026),(737,16644055070),(738,68009198616233910016106550),(739,12214329398),(748,9187577554574280941721),(750,7342335619424583933977),(751,75262753538480817680253084),(752,70375254491224),(754,72540862334601025858879502),(758,571996609764109536384212213782),(761,8892393607397661745211),(763,113262583472192),(765,1035941176878686272),(766,1121528812863414441),(770,68725987016733),(773,819708464401399837),(777,117570471193471488694116358),(778,8486466158039661658246),(779,14942159955973048975366),(780,14315123789751604543522),(781,15089887040847405711394),(783,64878568546366),(784,963849490866233359),(785,72542670466868099532832912),(786,500181277295937707954779816075),(787,101167352111273),(789,14942313105852063088706),(790,69823103674365173534285847),(792,576525630670594095),(793,1121514518809747640),(794,972895730972352647),(795,4353823459647710224415),(796,75264044999736405299626178),(797,80273610948675),(798,927811899902279742),(799,80273610948709),(800,80273610948638),(801,1035908187906162790),(802,15052993570294320398402),(803,1040432681274704047),(804,4058765635257266298927),(806,1040449725315375251),(809,123703716192370),(810,80273610948722),(811,16107815023),(814,1080944184179867760),(815,702641815480746012),(816,1116972981198831736),(817,35666521691354353029759001),(818,80273610948714),(822,136355079839911),(823,1425454),(827,70376663924795),(831,6530642833789474390030),(835,75262753538473113245966365),(841,8486452634044761030790),(842,117655731068958),(849,1085473625350676636),(860,544971292731129894),(861,75264672256597150896947383),(866,47832447049754),(870,126456051982442),(877,563012080190840849),(878,4612167936026263920666),(888,132506654875817),(889,1121514516997619865),(896,1121523315976560841),(898,819735405792378934),(900,80273610948666),(902,75264487744115471537578184),(904,64685206127272410331078795),(905,516151),(907,927821796849270862),(908,5050891988524120531592713103032454),(909,355816808235876369),(911,131949784834078),(912,396364600662482975),(914,436896997308817433),(916,562985691509022737),(918,123159127646304),(919,8590868593),(920,571983612963129092403693600828),(922,78619242389526),(924,98967590600828),(926,819750800968704143),(929,123155772080150),(930,136905372475561),(931,355820107844632593),(932,508950743660183566),(933,106110523277336),(934,127558852468911),(935,824242854582894678),(936,4612231017210728382493),(937,74962256293718160435437736),(939,83017288900634),(940,15436726383),(946,576496490391207965),(986,4353724365611158724633),(989,132506721951920),(990,4353895520541424082966),(997,576527279267176528),(1003,7896134305131719491634),(1006,1080977166776803358),(1015,8412728726288929980610),(1020,9150670554525783654568),(1036,75264635295529717749399686),(1039,32437673607190),(1041,25840603807758),(1044,1035945570630221886),(1057,8264925050529462878257),(1058,1080969473349263407),(1059,131956832059503),(1060,1026942225639678146),(1061,113813011112078),(1062,116009685147786),(1063,131956831797359),(1064,797195961876471822),(1065,72846193157825370428661928),(1066,35667370426252419142180911),(1067,4612208489314839396381),(1068,72846193301955953345216706),(1069,1116971880411979792),(1070,932357836364963985),(1071,8855473078960982507582),(1072,1035951071812313184),(1073,1035951067315855456),(1074,279253415547322393),(1075,436897547735801887),(1076,35736208457742),(1077,8855473062466563088465),(1078,576527280341049406),(1079,564559297937638673671957897362),(1080,864776896872423488),(1081,8855301932278463569979),(1082,4722911482203211235383),(1083,100067437764751),(1084,576522879072960559),(1086,123159127793742),(1087,8412670175645416308881),(1088,68916594069877852527411339),(1089,974935),(1090,8855473083357954695207),(1091,16107962497),(1092,355818458577100826),(1094,932325396946477086),(1095,8264789916148939743254),(1096,1117024664419172402),(1097,279253415547314190),(1099,95667779788847),(1100,1080987618579972175),(1101,12214345791),(1102,136354878636151),(1103,131956831281259),(1104,1117006520397512823),(1106,1080992019110232231),(1107,1121528813870055604),(1108,15435948062),(1109,16644489335),(1110,990907380635639962),(1111,78619443716118),(1112,72542633429233973080866864),(1113,1080987069696835665),(1114,8412584591307564245134),(1115,136353267253359),(1116,106109314777104),(1117,824254948606820487),(1118,113261912383542),(1119,13825441903),(1120,8892371093803075444872),(1121,62128917250065),(1122,4612122903329330626591),(1123,563014831989858366),(1124,1044962122311065775),(1125,559606930624056423382736355374),(1126,1121523864993988761),(1127,563016481593212990),(1128,963850593868234838),(1129,576496490458341424),(1130,96768768655499),(1131,828762948898070675),(1132,1008859097250086934),(1133,86322065752122),(1134,80273610948732),(1135,864771402066083904),(1136,1008886590141939808),(1137,1040432681274695830),(1138,32437673631766),(1139,1040449725382910154),(1140,495447091603677254),(1141,8486479664990051819654),(1142,8412728724089973891266),(1143,1121522216330772663),(1144,68725986951197),(1145,616566985867583820107105157180),(1146,13087506587),(1147,1085491219147604166),(1148,132506520658095),(1149,516126),(1150,85770228973582),(1151,562982392370028573),(1152,1040432131183337622),(1153,4169243410226689130510),(1154,1121530462063755417),(1155,9150593972441799458873),(1156,4722911454161839267857),(1157,66498668621138906093764750),(1159,69520909405721580576882834),(1160,136353804115998),(1161,136351656632350),(1162,118761685704851),(1163,576523981604839483),(1164,14430003350),(1165,62128917250127),(1166,136352327721024),(1167,1116998272918937664),(1168,1117015865104982112),(1169,117660630048832),(1170,1085473625686343855),(1171,8264843959344266731542),(1172,563014832191529022),(1173,1121524408642306150),(1174,106115154436265),(1175,869292043183980590),(1177,16644833409),(1178,131951596937240),(1179,8412683685340961161351),(1180,576523981403512894),(1181,7674777888649368436870),(1182,1035945575462789254),(1183,66526963761232),(1184,1425471),(1185,516143),(1186,576523981604708414),(1187,16107036702),(1188,265742616665235481),(1189,1040432130981970062),(1190,563012080190840880),(1191,13825335326),(1192,85766269542459),(1194,927847083804196911),(1195,15503745190),(1196,8892344067255361183910),(1197,66526963794000),(1198,563014832191529019),(1199,6161743979463571816470),(1200,63228831621150),(1201,576523981403512891),(1203,7158124910807975280774),(1204,4722884455656503885871),(1205,8657838110),(1207,132505043869835),(1208,1035923583082487942),(1209,7600923345158597492758),(1210,16108011631),(1211,16443138194),(1212,869295345141883022),(1213,15436791927),(1214,126454307012635),(1215,16711983288),(1216,132505715417264),(1217,75264672256597150561394838),(1218,16107552879),(1219,64877025058838),(1220,123152752181295),(1221,123156980162656),(1222,544999333096251417),(1223,1080987070167130256),(1224,15435948090),(1225,13960241230),(1226,391848903789715470),(1227,136904701403248),(1228,517946946456313882),(1229,292759816382890001),(1230,62569401416945530645364870),(1231,355818457503285265),(1235,927827288299659286),(1236,15906472108),(1237,8412728726839155589314),(1238,292764214429425678),(1239,33249407921889691792883726),(1240,968391031765778567),(1241,8892357587952331268290),(1242,128107534688406),(1243,136347294523422),(1244,1035933476001939518),(1246,1040455773166289031),(1247,576525630670954558),(1248,932345739924816007),(1249,8657977441),(1251,563016481593065532),(1252,936862532081139847),(1253,1121502422369714342),(1254,4612231018861203963954),(1255,75264524651099022461124785),(1256,4464503913093844484121),(1257,1085473625216540847),(1260,562985691508981786),(1261,5387070839946763231283),(1262,72846488431799445993537592),(1264,517972787932512298),(1267,1085473625417785500),(1268,136351119769643),(1270,8892357580805304344770),(1272,1040455773166624934),(1273,126454307086364),(1274,279255614570602510),(1275,9187564042676491460815),(1277,66524816007216),(1278,8486326528305781686406),(1279,517946396499173414),(1280,1121530463808970936),(1281,864757652734271518),(1282,13825359983),(1285,4464643520833666670617),(1287,1085482423054205080),(1288,896276804355612686),(1289,927827295346548814),(1290,15369437304),(1291,103915594293390),(1292,96218677321870),(1293,72543814313632103021019278),(1294,75264524642109967430238414),(1296,134704537428114),(1298,132505044328590),(1299,125908511481958),(1300,127008761258150),(1301,118209782341767),(1302,1085491220020134095),(1303,1085481871218172070),(1305,83568722632727),(1306,123615100291544634567647238),(1307,936862535571259531),(1308,7084252354570109820987),(1309,896281202939060246),(1311,136904768684244),(1314,64685316695120469262262342),(1316,828762948898177171),(1317,1040449725315760270),(1318,119310837670039),(1319,4243233079294842822703),(1320,648576623611994127),(1321,9187505493132019597506),(1323,8412710711340798935190),(1324,64986515114354246910296094),(1325,8412710711340798976150),(1327,4612231018861204095058),(1328,8412692696942356586638),(1329,864749956622573611),(1330,33248374904215516744040465),(1331,1116998273120706712),(1332,1026944424931295426),(1333,936862535705477262),(1334,576496490391142429),(1336,6715398548333900587023),(1337,1121528813870317779),(1338,436884901942657053),(1339,391847254522282009),(1340,4611978784842115702810),(1341,9187559539074112348340),(1342,1121523862846480534),(1343,9187564043225643098295),(1344,9187559539074112315559),(1346,391845605254864921),(1347,1121520016703504534),(1348,544971293200973880),(1350,83017288900622),(1351,563012083009732682),(1352,1121528813870252208),(1354,1085495068847743184),(1355,571997214079711165617330774162),(1356,8321884203),(1357,8486353555403318870184),(1359,1040449725517127830),(1360,7674777888649368625296),(1363,1035945575999725773),(1368,8117531279314249793682),(1369,1085494518957400233),(1371,1035925232752582790),(1373,128104850071694),(1374,123314123386405014953541657),(1376,9187564043226314367183),(1379,4543774792309250173201555955736712),(1380,8301818543626697916550),(1382,114363102478471),(1383,1121530462130856089),(1384,8412692694193309008011),(1386,69521204589670402503540930),(1388,1121520017039089872),(1389,8486331036855090659496),(1391,562985691509047338),(1392,130307229155533),(1393,116010826260627),(1396,1121523315976364201),(1398,1040455772629491847),(1399,1121530463808970968),(1400,936862535235461255),(1403,932325396946477102),(1404,9187559539074112323751),(1405,1572927),(1407,616563661100750440629039333570),(1409,114363102224523),(1413,1040450275608510671),(1414,1121528814205984976),(1416,576496490122706969),(1417,1121530462130938039),(1418,481918149437308975),(1419,117269494144196338226946082),(1420,508942496181977136),(1421,4353868498943659786262),(1422,1044962122311000233),(1423,576514084523606095),(1424,355818457503318033),(1425,436883250795986966),(1428,68917073725758914401157277),(1430,122105197422654854925770786),(1431,132506722107596),(1432,100616522031134),(1433,1012661248707267142652369420298),(1434,1121523315976626377),(1435,132506990485680),(1436,9187564043226448634064),(1438,9150368752869824749594),(1440,1085495067505336465),(1443,7158129430352400441490),(1456,1035937327380496551),(1457,1121523315238314134),(1460,136903694131257),(1462,68917073743777711762563266),(1463,972895730301067417),(1466,1085491219280551951),(1467,15435972719),(1468,1040450275608019079),(1470,132506722107595),(1472,8486326528305781686415),(1474,132506654998729),(1475,1085463728873414795),(1477,7121294492848293650486),(1479,833236304170303548),(1480,1026942224498704541),(1482,1121502422705299632),(1483,680096874207895578),(1485,100616455241874),(1486,127008760782983),(1487,75264524556531677361733805),(1488,9187505488733838868674),(1489,124806650757288),(1490,1040450275608289415),(1492,9187505488733100589209),(1493,1085463729074946190),(1494,4169459592354651783182),(1495,9187564043226448634072),(1496,136905372664009),(1497,932356186829086859),(1499,1121523865061171353),(1500,1044962122311327951),(1501,8855139796093801996316),(1502,9187518998982964994201),(1503,8486479672687237652682),(1504,131953610055734),(1508,9187564044322335940742),(1509,8486322025257252274310),(1510,9187564043225576104141),(1512,75264524628591471295561922),(1513,1085485721589465289),(1514,1040449725382910157),(1515,1117015867454570701),(1517,8117513262166759915663),(1519,1049465169229701254),(1520,96218408665226),(1521,1040428282691272873),(1522,7933036814230610911367),(1528,990911229328965786),(1529,1121528813870399654),(1531,391845606865494045),(1533,1035947225669755014),(1534,1008923974476578905),(1535,113259361722383),(1538,1026919682631073959),(1540,113260167282715),(1541,131951865233435),(1542,8486331036855224877224),(1544,927847080649941007),(1546,116010759012502),(1548,98967590600818),(1551,15436054639),(1552,8412526042313250930856),(1553,1491007),(1554,8412526040113757872262),(1556,132506722107533),(1558,869295894897729693),(1559,132506721845420),(1560,864790096045736000),(1564,1080977169931051089),(1567,1080990368768385136),(1568,72846340947976033335263408),(1569,16443400371),(1570,1040449725315334291),(1571,13960339651),(1574,15033810990),(1575,79172958330896),(1576,8486321992267675230262),(1578,7969961829223346929810),(1579,1040445325188653191),(1582,7748497284557959864409),(1583,9187577558973266985127),(1584,123709890822174),(1585,96768768704678),(1587,132506655137993),(1588,1121528814205984944),(1589,96768768688143),(1591,72846193360509896266252482),(1592,8892357580805304238225),(1599,1085473625417834557),(1600,1013423729169260689),(1601,8560117965864955469854),(1602,118761685573767),(1604,1117015863091470423),(1605,1117015867252736089),(1606,70428415467721786926940354),(1607,8117513263266808783002),(1608,16443400372),(1609,1080981022584717456),(1610,8892393606851329228952),(1612,963853889651286074),(1614,126456723005504),(1615,1008889887065841751),(1617,12081062039),(1618,101167352152230),(1619,8486443636193032790150),(1621,136905372336297),(1623,35667112144808293027143702),(1626,8855364996965891448886),(1627,1035908187906162799),(1628,7895909108658951888924),(1629,9187564041576979701936),(1631,927841582420713487),(1633,4058576456583313965070),(1634,391847254522273806),(1637,9187564045974489211056),(1638,74960522106096258035064984),(1639,128106460790951),(1641,96768768434215),(1642,2914864819260679757841),(1643,130303940485286),(1645,101167351849095),(1648,75264635363083714307678358),(1651,131949516464240),(1655,9150404784419448447030),(1656,1121502422705234089),(1660,16175112368),(1661,15503769766),(1665,391843957598109727),(1666,4612231017210728374301),(1668,1117024656970113136),(1669,932341339932188702),(1670,136353267245134),(1671,4464643554371925901368),(1673,136903225057464),(1674,9187491977930661314694),(1676,8412692695292820635790),(1677,968374535332282392),(1678,1080943078694838302),(1680,968375087236792467),(1681,1040432681274720431),(1683,1121523863517585588),(1684,8412692695292820635663),(1688,136904768422068),(1690,10201063448),(1695,1026919682631098536),(1696,1080990362393010288),(1697,15435948079),(1698,481917598943272974),(1699,126457662595150),(1702,12215238719),(1703,4243215040154167599151),(1704,569511057688933808552142848134),(1705,15436529783),(1706,963853886832238615),(1707,517946396499173398),(1708,100059182391339),(1710,1008905284121591904),(1712,117657945194519),(1713,963870386016215063),(1714,1035926881885814886),(1717,9187564032778806075537),(1718,3947882487389488463886),(1720,1085495067438088337),(1722,4722911475606074622008),(1723,32989308665882),(1724,1121523315305357481),(1725,8265069139324829949967),(1726,4612203968122623287338),(1731,13825335343),(1734,122408351372412926619615298),(1735,563012080190840879),(1736,123315045737123898500644930),(1739,74962256293718159898493070),(1740,9150404801458388541468),(1741,114363102445583),(1744,932341891634380939),(1745,1040450275608486038),(1746,481918149437284378),(1748,97315168198715),(1750,391856601444900889),(1752,68723839295544),(1753,963856087935868955),(1754,9187564043776405405867),(1755,1085497267669303441),(1756,1085495068646301872),(1757,436884902009831455),(1759,391843407305367569),(1760,101713214709819),(1761,43433863667734),(1764,16644751479),(1766,121503618965583),(1767,103916131229862),(1775,78620920307743),(1776,5756032695184325312527),(1778,1049431081818857606),(1779,126457662529583),(1780,1067478468093370536),(1782,4169428079254035374094),(1786,1080922191195471951),(1788,113259899117592),(1790,824254950418817166),(1792,7158165463545855164550),(1797,14362271774),(1798,69823878775441777262977166),(1800,1121528813870317752),(1801,15571148995),(1803,9150269686874108518416),(1806,6789226010846232264727),(1807,6752197464743073595422),(1810,576496490458251311),(1811,136354877857822),(1812,1080962878159519856),(1815,1026919682966642856),(1817,126456051982451),(1819,136349911810095),(1821,131948911910955),(1823,113253590360079),(1825,126451824091242),(1836,9150512885652569923662),(1840,648550235332927503),(1845,963853891463290969),(1848,8486186877131357364311),(1850,103916198355110),(1853,6789212565475876470904),(1858,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc24ec07d11f9 0x1a2c22980ab02ae 0x6fc300888702ee 0xc6c0538209071a) (w 0x93c301888e814f 0x373c5ca825b03ee 0xb2415280e90636 0x5de1648ca5014e)) (q (w 0x1a2436b807d13e9 0x55c0af85ff0f22 0x1a2a0dfc9330b86 0x55c2e181bf093a) (w 0xc6c0bb893302be 0x96c175888e82ef 0x3a46518dcf172a 0xdc16489cb054a))) (q (q (w 0x29c18d817700f2 0x28042c1890e82ef 0xa6c133827b14fa 0x119449d41bf8592) (w 0x25fc4f68123021e 0x2df41ee42098592 0x824005809b049f 0x29fc50085a713da)) (q (w 0x8a44e7802b132e 0x15ec12d81bf0542 0x2b6a04dc2c912fe 0x2e5413b82811402) (w 0x309204dc2c90136 0xa8456d802b03e2 0x39ec0f88a9a837f 0x25fc2e08b95037e)))) (q (q (q (w 0x94460241bf8592 0x26c164897f037e 0x83403a824e8137 0x88c12d8aa10cda) (w 0x100c2f581910156 0x6fe04d80791266 0x36e4336815f1541 0x1e44998403037e)) (q (w 0xc6c05581770136 0x2d84578409b814e 0x385c310417792e2 0x194c41f41bf80fa) (w 0x93e49980788413 0x26c35181570e8a 0x57c0d0409b814e 0x96e2ff87e68343))) (q (q (w 0x684055426780f2 0x68604d877f0636 0x6843ec887d006d 0x26e18d80ab0136) (w 0x30ba0d0ce1d028d 0x1464604852b185a 0x39d428181910342 0xbb418d8d470fca)) (q (w 0x191c3ef8385172a 0x92c43e80790592 0x29c04d877f0fc2 0x274c22d42eb8dd6) (w 0x302404d82c90636 0x29c03c86eb02ae 0xe44261438585d6 0x102427e811700aa))))) (q (q (q (q (w 0x285c2c4809d09fe 0x68c1c28c2103f2 0x1b1c35186eb0d0e 0xb245ca815f02ae) (w 0x26c1258cf900f2 0xbac3bf87b1014e 0x7dc13387e8870b 0x99e1c282eb014e)) (q (w 0x152c25c89811459 0x256433681a511ee 0xb1461082c91b72 0x24cc1258cf9057e) (w 0xf7a162c2c900f2 0x23ac5078163012a 0xa842a18b130246 0x9f414083010346))) (q (q (w 0x191c4928dcf13a6 0xbae127824b058a 0x137c1a088f50985 0x4a21c2c4a11752) (w 0xd2c2218b470192 0x32442d4849f0986 0xfe41e983851626 0x2642c48c950716)) (q (w 0x7ac50b81f9012a 0x93c1758c21185a 0x92c162892519f2 0x6140c1819a85d7) (w 0xbae1258cf905d6 0x7e435184c10ff1 0xbac20181570b12 0x99c16289250c8e)))) (q (q (q (w 0x29c04d824b19f2 0xc040a986228137 0x147c45240a7857e 0xafe18d845084cf) (w 0x37a2162c5850ce9 0x8b471d42eb8a1e 0xe162228afa8697 0x387a1c5c3c10921)) (q (w 0x7dc024438d8206 0x7e1fe801e83ef 0x235a1a8c3511975 0x1429942c18582) (w 0xff6307887887a7 0x45a209c5790825 0xc642df4117801e 0x111601a89f48633))) (q (q (w 0x14ba129c56b04a5 0xd46b644538a2e 0x7ee30481fa88b7 0x7d2248c5ab1399) (w 0x33e41dd41f58c1e 0x12761aa8a948777 0x13da24fc51715a9 0x145c64644a18a22)) (q (w 0x130615189b88973 0x12fa0e8c49b03a1 0xc742c244bf819a 0xdfe709837e863b) (w 0x76a003c18f000d 0xd041c8418f82de 0xe462da845c83b7 0xf4226fc5b90f79)))))) (q (q (q (q (q (w 0x12445843d18c1e 0x12ee28884ba89ef 0x14c227ec2a312e5 0x145c534450f8092) (w 0x13c630884f08a23 0x20a28bc0350e61 0x15e40ba40838622 0xc7c024832682eb)) (q (w 0xc9e0ff88968623 0x21b20fdc5c103f5 0x124260452f8c0e 0x14c60c488a68983) (w 0x1152287c2a30a1d 0x14e461742438486 0x20945fe8cae88ab 0x280c37045338fc2))) (q (q (w 0xc70684528a97 0x6ac4f88b9d06d2 0x1616045844488a7 0x1a2403f84450f21) (w 0x55c0af85c30dae 0x16fe12780790136 0x17ae1118d45125d 0x1a2c303c07f0889)) (q (w 0x55c0af85c30db2 0x16fc2ff87930136 0x23f203cc24f00f2 0x115c364424f82ae) (w 0x1a2c2ff868888af 0x39ec602829e8b7f 0x1e416485c1142a 0x99e1c182668c13)))) (q (q (q (w 0x18042f7824f110d 0x57c29686fe849f 0x1804306809b1016 0x226404d424f849e) (w 0x93e12788870a5b 0x183636c86010da5 0x137c36488e50dd9 0x26c0ab804b8096)) (q (w 0x183e03c849308e6 0x3a41508a810549 0x183e03c82c90c1e 0xf0464983890975) (w 0x1e416485db0136 0x211c12788288713 0x1846223809b0782 0x36cc310ca8d0605))) (q (q (w 0x26c03f8b2102ae 0x4bc17b81a08c47 0x188c334868b0c53 0x57c0ab86110592) (w 0x12e2311c079049e 0x1bb425acad9096a 0xb242ed83c10c46 0x57c30783890c22)) (q (w 0x1882307c09b00f2 0x35844cf4611849e 0x19cc371807f0c22 0x57c0ae809b0c1e) (w 0x1fc6f687888c1f 0x26c0af80350ce6 0x12d2308c60f11f6 0x1e0424985db0712))))) (q (q (q (q (w 0xb2430780350c22 0x26c1e0815f00f2 0xbdc01a81a08713 0x1e3441d86f91816) (w 0x1e416483890da6 0x1c7c2f141a182ae 0x267c35a86ff05ee 0xc0c58980e90b36)) (q (w 0x93c03c809b0926 0x382c494430382ae 0xc0c29686ff0dee 0x115c303809a8713) (w 0x238a22bc09b02ae 0x115c1c444b5951a 0x5d433743038606 0xb24296877d0186))) (q (q (w 0x26c37181a100f2 0xc0c371807f096a 0x26c0d080790592 0x5d666d8be08187) (w 0x32c4bb88190006 0x25040d28d2311c6 0x22e2065c0790592 0x19a4339868b0c52)) (q (w 0xb240d080cb0186 0x55c0af807909da 0x19f44218a648187 0x1fac2dc855e8197) (w 0x2be20d0c4710f06 0xc0e03c82c9030a 0x2d8414d8c430341 0xb2462f830315b6)))) (q (q (q (w 0x201404d857900f2 0x313401b88011016 0x1bba0d0c24f0186 0xa94181c0e91b86) (w 0x1e4164809b0342 0x30c1278c4d006e 0x1b2c0538ca48343 0x98c3c186ef11fe)) (q (w 0x202c03c82c91396 0x30c1278c4d006e 0x1fac441855e814f 0xa5c3c1826708e2) (w 0x201404d85790536 0x93c62680371016 0x1e41648ae30186 0xa5c18182a0852f))) (q (q (w 0x68405381a911c2 0xb2404d8c4d006e 0x686061824f00f2 0x238c4ab81750755) (w 0x1e416481a51a46 0x7a42a785d482eb 0xb2453d892d04f6 0x1e44e581a102ea)) (q (w 0x230c23984ba852f 0x238432e8015068e 0x3264461430382e6 0xe2649480350ce6) (w 0x267a22bc5330fe5 0x1e4c34586ff006a 0x5d40e086f888e3 0x11c20e0c2970342))))))) (q (q (q (q (q (q (w 0xe261e084570712 0x7041c4803b1001 0xc0c69082c112f6 0xa8419880e90492) (w 0x2be454082810b4e 0x317c04d83c1108e 0x1e406181750592 0xee0d082970346)) (q (w 0x13d473588f11971 0x3a413c8a7c82eb 0xb2453d81850296 0x37b43f581a180f2) (w 0x2004377807f006a 0x30c402867d0f06 0xd40d041c18136 0x1aa214bc09b00fe))) (q (q (w 0x1fc40a7814b01e2 0xd441688f10d9e 0x43c4c18b128607 0x1b2427a84a908e6) (w 0xc0c6f687fb11e2 0xc03c82c9052e 0xf0461c803b0016 0x26c03f824f0382)) (q (w 0x211c61f8450852f 0x1fc14b81a10782 0x68601a824f0136 0x1a1434185271251) (w 0xd40d086810d16 0xa5e29386f48343 0xa5c181c9290ded 0xd40d086f90dfe)))) (q (q (q (w 0x17c0e986248343 0x28c2a8839503d2 0x88c461874908e6 0x1afc09b83010662) (w 0x1e3c28184f3099e 0xec03c82c914f6 0x313404d83c1108e 0x1e24061824f006e)) (q (w 0x1e2c3c687930ab2 0x68433986e300fe 0x26c1e081c11872 0x2e5435d8c5e80bf) (w 0x17c03c82c90492 0x8640ee83088147 0x2e540a980a31b9e 0xec03c8249011a))) (q (q (w 0x249c45c40a380be 0xb2415280e902a6 0x6863c180a100f2 0x6140c181530bbd) (w 0xdc0d08971156e 0x1e402f80a3189a 0xec00180c3049e 0x7a45268cfa80bf)) (q (w 0xa94053864710de 0x285404d83c11396 0x3c03c82c90b82 0xee02f803b0016) (w 0x26c2bc81910195 0xdc3c18035100a 0x17c01d81a5189a 0x1bba051c0c3049e))))) (q (q (q (q (w 0x1b2c3c1809b0b0a 0x313401b80a302a6 0x30c02f803b034a 0x22c37f403b849e) (w 0x28e0f8845480bf 0x1e4c02f845b1069 0x22c22d40a78136 0xda061c6ef0f06)) (q (w 0x30c40140378c06 0x64405380370136 0x29fc5268374814f 0xf041508229139e) (w 0xec03c82c90136 0xcc402f85ea8187 0xb2404d857b1cea 0xec01b88350f26))) (q (q (w 0xcc201bc0a700f2 0x1e0c1648e7510a2 0x1e40d0867d0102 0x200c04d8037014e) (w 0x218c28c4037806e 0x1b2202fc8070a4e 0x206376867b19aa 0x29e4be813b0de9)) (q (w 0x29c27380810f01 0x2b41be816303a2 0x1d42c483e30162 0x60c6168a1703f2) (w 0x191c492809b0782 0xb2401b866f0496 0x20601d838500f2 0xdc337814b0895)))) (q (q (q (w 0xb2415080e900ea 0xd4c4d440a780f2 0x16240538447095a 0x48c0b1808d0162) (w 0xa0415085431626 0x249418489d304fa 0xb2401b866f0496 0x20401d838500f2)) (q (w 0xc041218608814f 0xf0466d80a702a6 0xdc33789250136 0x20403c82c90076) (w 0x2e8420680ba814f 0x7840078433009a 0x2c4c09181e702c6 0x274c18082810542))) (q (q (w 0x8744bc81a31a7e 0x285404080a7043e 0x19bc12589250b82 0x1e4164803b006e) (w 0xec4e9826a806f 0x2bfc20481da8103 0xa8468a810f0c72 0x274007800b0102)) (q (w 0x92c0af83510c8e 0x170450a809b0782 0x336c01b815d0076 0x30a040c0790592) (w 0x1b8a053c03b0496 0x11cc249804b1b86 0x3a414d828d03d2 0x18240ab80790136)))))) (q (q (q (q (q (w 0x92c055825704a2 0x29c01d8037070a 0x2ac2bc8bff099a 0x26c1e082230496) (w 0xe1403c82c902be 0x2eaa025c03b006e 0x2e540f5803b0102 0x303204dc0790096)) (q (w 0xc2404d82c913ce 0x1e45ca827702ae 0x7c401d80370096 0x55c01d82770612) (w 0x1e40258b95006e 0x2e5413e8d26814f 0x782056c0790096 0xa0410e88190016))) (q (q (w 0x15145e486090102 0x2e5401b803b015a 0xa8414f802b0096 0xde03c82c9014e) (w 0xdc0c1809b15b5 0x12c5ca80a70146 0xde03c82c90076 0x130a01dc05f1001)) (q (w 0x16c4228404b898a 0x2c740e48be280bf 0x14005809c80f3 0x26e4b586ee8103) (w 0x1d6a04ec54b0df9 0xac441c40a786ba 0x308a056c7710f4e 0x1e22061cafb006e)))) (q (q (q (w 0x1bba065c75b0b76 0xfa41e6413b9af6 0x1be404587e282c7 0x1afc17e87928343) (w 0xbd427841a392a2 0x72612388528383 0x8e05d814d0045 0x7463d385690f45)) (q (w 0xf0a0edcba9176d 0x50a0f8c4391092 0x1e620fcc2fb006e 0x1c3210cc7a707d2) (w 0xfa43c642298872 0x13d41f38d908487 0x7940c7424f8bc2 0x63e6bb82e5008a))) (q (q (w 0x79634782bb0df9 0xd7c4f68a3717a5 0x9ae49486f884af 0x2eba13bc9f70fdd) (w 0x1e2a0f8c53903e2 0x1052140c78d0ace 0x21140414297806e 0x1cac40a87c70092)) (q (w 0x36b434d429b8f4e 0x113c3eb429f8f32 0x1bf423e868e8593 0xc260fb860c85f7) (w 0x239c1ef80550b01 0xedc54843518c6a 0x1f4222435d98d2 0xe1636586ef06eb))))) (q (q (q (q (w 0xe261ba88c30df1 0xe141c488c30da5 0x1be41fa88f08713 0x18721dbc3750dfe) (w 0x29400b801d0c26 0x464106814b0292 0x1b0c35b807d045e 0xedc3698bbb0d6a)) (q (w 0x2844a183850712 0x2962fa83f0802f 0x4663c585030f11 0x237a117cc510edd) (w 0x1b02082c101020a 0x7d44164385888a 0x176a0fac4d50d9e 0x7d44138543171e))) (q (q (w 0x20b43678a5305fa 0x1f0426a84d314d2 0xc7c024830f101e 0x73e0e78de483eb) (w 0xbf602487cb0f55 0x13d2187c47904e5 0xdc491438987d6 0xf0e2b387a4876f)) (q (w 0x1582206c479127d 0x1e9402483c10636 0x27040554415806e 0x237c1e0831b082a) (w 0x20a1dbc3b7006e 0xafa20ac22b00fa 0x12442f42bf8782 0xc45d4439806e)))) (q (q (q (w 0x40c15240998132 0x110c1ac444b859e 0x2ea40948d130bae 0x240bb82f911de) (w 0x9c04c82cf0206 0x84017819f0352 0x363c41640218896 0x363c40540278f12)) (q (w 0xa5a017c783100a 0x10e20bbc3c10636 0x67e1e0831b0132 0x1ba14bc2a91631) (w 0x220c0fc44398926 0xdb44ba817782ee 0x134419544438872 0x100c4fb8a2d060e))) (q (q (w 0xdb400484390886 0xcae01289c8860f 0x2ac1b68d4302ed 0x5de1e0831b0132) (w 0x1bc566839b1741 0x5de004835502ee 0x11cc5d084f50ffd 0xdc024800900de)) (q (w 0x5dc1fc83e3060e 0x11ec2d786a886ab 0x16bc400443983f2 0xf0418d897b0872) (w 0x16ba21cc0370092 0xf0418d88010b72 0x84055843909ea 0xf8c1aa81f90132)))))))) (q (q (q (q (q (q (q (w 0x1241e0831b02ee 0x5de183836d006e 0x1bc0fc80211ce1 0x13d4183836d08e6) (w 0x5dc43580370092 0x5dc0cf852706da 0x21fc535402186da 0xafc293880f1742)) (q (w 0x1bc085836b1362 0x213c01b80490012 0x24c1b6817703fe 0x25ec0cf40218042) (w 0x861b681770042 0x42c4d8887f00c9 0x843ff806f1742 0xf0418d80990156))) (q (q (w 0x1bba032c009060e 0x124032867d082a 0x1ff43db884f006e 0xc1c010871d06da) (w 0xc6c04c80ab02ee 0x16e40cf40658782 0x8440080650fd6 0xf0418d80ab060e)) (q (w 0x861b681770132 0xf8c1fa8be50ce9 0x1e9c02484f50736 0x11cc183879d02ee) (w 0xdc3d0806f1742 0x1401083b70012 0x180c41a40218006 0xc5ef88d480cb)))) (q (q (q (w 0x13ec0f581e1185e 0x24e492824b1956 0x15320bbc10711c5 0x1b420cfc523039a) (w 0x9ac37f41cd8ace 0xafe2db803084d7 0xc1e1f18ad91165 0xd566028ba317e5)) (q (w 0x2ee44f885830ab5 0xac49b436d86d2 0xae4f881ab0e7a 0x127a17cc2f906b1) (w 0x363c46f44198832 0x114a21cc8dd0cba 0x289c17c4443944e 0x257441942f986d2))) (q (q (w 0x1ec309444b8f22 0x1ee01a814b028e 0x224a048c091100d 0x2f42b0445580fa) (w 0xc404882090062 0x1d544188573017a 0x270c10488068123 0x115e02480708413)) (q (w 0x1492038c9c300e1 0x116e29e819d048e 0x1bea238c211185d 0x824228447d8296) (w 0x191a254c0bd0062 0x3a423e44b5971e 0x90460c447d817a 0x28142b3883708b6))))) (q (q (q (q (w 0x116e04885051062 0x4bc17b859f0121 0x1e3c41f86d50df6 0x2524267874a899b) (w 0xcbc196877301ae 0x6dc3d48037116a 0x4bc11180911036 0x1bec104883f099a)) (q (w 0x111206bc78f0daa 0x1bec06b832d80ea 0xf7a06bc78f0daa 0xc431e432f8962) (w 0x1bea258c209017a 0x55c06b44cd8292 0x2f403a84cc89a7 0x139e4ec87a8899b))) (q (q (w 0x133405e862d028d 0x1abc43286fa899b 0xdc3b980bd029e 0x35e41f84e701ae) (w 0xf32096c2cb0259 0xb2e48d83e9089a 0x1abc3b9812d11c5 0x24407480f101fa)) (q (w 0x20f416a8e10825b 0x13b42398c9f08f2 0x139e13a8900879b 0x36d21cbc3971579) (w 0x333c1ef44f18a72 0x311432a4519843e 0x162a292c09118ae 0x292c08a45198a32)))) (q (q (q (w 0x235404b805b034a 0x2302296cc570016 0x5045c88123023e 0x78406d81eb03da) (w 0x4bc36a852d0caa 0x1f3440d878f01ae 0x28145bb8c570df6 0x20c42b388370122)) (q (w 0x163208fc1d300e2 0x5045c8853b07fe 0x7840f581ef03da 0x20dc06d87cd1036) (w 0x315c32a88310ace 0x2440388a0516ee 0x1e3c09780d683db 0x74c37d81ed0daa))) (q (q (w 0x18b41e68b1a81af 0xf843b987f706b6 0x16c54b81a50aba 0x35c00588d5012e) (w 0xc43e6881b023e 0x2ddc50286fb0122 0x1c44188567106e 0xf842ee87f681af)) (q (w 0x25c02d852d0aba 0x1bec04880311036 0x47e0388b77140a 0x1dca0f6c9c30821) (w 0xf7c0d2835b0e4a 0x1abc5028091043e 0x7b439a807116ee 0x13b405e8c9f01e2)))))) (q (q (q (q (q (w 0x17b2078c6af0df6 0x20f4292877301d2 0x1fdc1b48ac104b2 0x35c357811f01e2) (w 0x28145bb8505017a 0x20c42b388370122 0xf5429040d780e2 0x1fda078ca910a72)) (q (w 0x1d4251847d0a4a 0x86c0d28da1043a 0x1c45028b770122 0x2ddc03840d781ae) (w 0x24042668772823f 0x315c32a80c9019e 0x35c08b812b0df6 0x1c4502811f0122))) (q (q (w 0x92c01c87a881af 0x159c41b878f0122 0xe603880d71062 0xaec3b981770d5d) (w 0x1c615480910562 0x1c441e84931c21 0xca401c88070552 0x2f412580490f52)) (q (w 0x1c611187f70122 0x824038872f106d 0xec4473863c80e3 0x206c4d584ff0b12) (w 0x1c405e80310f9a 0x1fdc01c88070412 0x1c451684b080e3 0x206c2d08039100e)))) (q (q (q (w 0x1c601c88070f9a 0x2f403880c1106d 0x1240d840318062 0x1b52038c773063e) (w 0xe440388e502a2 0x3f403880c18d5e 0x12d417a80310ee6 0x12404880bd05ea)) (q (w 0x36e41bf4071863e 0x20fa06bc5391522 0x1c637d878f00e2 0x1ea401c84d3100d) (w 0x92c063407180e2 0x115c063c09100e2 0x1e3c58880c0823f 0x31c3d480490446))) (q (q (w 0x47c22d8189025a 0x30637d803100e2 0x195452482a913b9 0x28a42bf883d0e22) (w 0x69446480e1051a 0x20dc20180c10ee6 0x47c2b3845b140a 0x24401c8807017a)) (q (w 0x20c42828031088e 0xc606387a900e2 0xc60188b770951 0x67c12c83d50b11) (w 0x114201cc647034a 0xa8c02480390bee 0xe601b873f0a0a 0x1cfc0d2891506e1))))) (q (q (q (q (w 0x14544654071806e 0x12414380390b82 0x14143d285130546 0x27c40384039806e) (w 0xe448e89230ba2 0x191c66b81e102fe 0x1e5c1098053173a 0x1cfc28288c9034a)) (q (w 0x29340f44039806e 0x1e6a038c259034a 0x159c03889f1128a 0x12414385c11196) (w 0xc43d285130546 0xdc39f81a50a0a 0x1e644cf86e480e3 0x9342c186750572))) (q (q (w 0x2e6c07480710a9a 0x2f84717800b009a 0xa8c09c8039043e 0x141446481a50f42) (w 0x1b9201cc0370e7e 0x1d401b82a30296 0x1cfc01c894b01d2 0x33143cd404d806e)) (q (w 0x94c3cc89f10dca 0x67c33a82cf0d36 0x30c40e4823f0f4e 0x134471890104ea) (w 0x252c10d807900ea 0x141412c835b0072 0x1cfc0d287a10546 0x15b40e88039806e)))) (q (q (q (w 0x233c359404d8af6 0xc435486b10ade 0x2f54355831b0926 0x1a7c35088ed1356) (w 0x1722038c48b0d4e 0x114203cc59d0bfe 0x1c435585711a6a 0x2462d5803080e3)) (q (w 0x1c624986b100e2 0x1ac403885ff0d65 0x16ac49440718926 0x1eec6668c2e817b) (w 0x199a060c0370496 0x26fc35540c78456 0x1ac42d686b30bfe 0x47e34c80350d52))) (q (q (w 0x1062096c34f04ad 0x1a9c56c8c6f0842 0x5de08f80710d3e 0x1a9c0bb8bb10a21) (w 0x9da0bbc11f00e2 0x47c0bb84031762 0x47e038869f0d4e 0x5de201836906a1)) (q (w 0x47c35385a10a01 0x31520cfc69f00e2 0x11b47088bf30532 0x1aac2b884508363) (w 0x6c435885ab0d42 0x11b40bb8409097e 0x1084282840f14d2 0x47c34f819f1366))))))) (q (q (q (q (q (q (w 0x17fc01886a700e2 0x141425f81b10d62 0x29a420481770d66 0x26cc210846d081e) (w 0x1c4353869f033e 0x1aaa038cd35023e 0x1ab433b811f8ace 0xf420cfc04900e2)) (q (w 0x1ab434f86b305ea 0x1a5c34d8d3500e2 0x67c2d986a90b6e 0x267a038c6990062) (w 0x1aca0cfc07f0afa 0x1a5c01882650a6e 0x1a34347812f006e 0x6c634c807102ae))) (q (q (w 0x72623982dd1911 0x1f9a0f6c6030d65 0x1a92104c68900fe 0x4bc73041ed83da) (w 0x52c6f081470296 0x86e0ab86d08427 0x20bc03281f71005 0x27a42ff8a9880cb)) (q (w 0x20d2032c1ff00ca 0x2a62032c0650c02 0x1940eb87830c06 0x94e12d87e8847f) (w 0x95e34586010d09 0xdc3bb86010ee1 0x180c39c425b8092 0x180437c42759aba)))) (q (q (q (w 0x1154371428d8dfe 0x5740af86990ce6 0xdc2f78d59047e 0x19603281d70092) (w 0x8fe40086031059 0x57435985ff0d61 0x1dda16ec0491266 0x12401b87670c06)) (q (w 0x1ddc2ff8774869f 0x16fc18e80ef06a3 0xdc0fb82dd0b86 0x3bc0d842dd8092) (w 0xf3628283be863b 0x20ea1ffcc4308d9 0xdc1a8440f91fe 0x180c3c943518092))) (q (q (w 0x147401844118f06 0x1044176834f00ca 0xf3601b83cc88ab 0x7fc1e68319047d) (w 0x24cc16983310446 0xd3c032804908aa 0xaa46a7841080cb 0x9d411f82510662)) (q (w 0xdc2828745077e 0x124499834f03fe 0x196018806508aa 0x124032815f05ba) (w 0x8fe20183dc80cb 0xcf419f88f70f61 0x1114300878c84a3 0x55c146860d11fa))))) (q (q (q (q (w 0xb7644380490bde 0xb7412b807d0519 0x124032888702be 0x1e34300879280cb) (w 0x95e249849e80fb 0x1f5216ec341068e 0x9d218cc7b90c06 0x9d602482d905a6)) (q (w 0x87216cc31d1aa9 0x100c28c431d865a 0xdc03a807f04a6 0x2ac247824b1266) (w 0x52c02485ef00ca 0x24cc16c815f0b7e 0x5742f7804906a2 0x94e2e180491266))) (q (q (w 0xcfe024815d0135 0x26a1a8ccab09f5 0x26e129828d03ee 0x92c129803706a1) (w 0x1242f780650156 0x76c44981ec86a3 0x94c1a8853906ba 0x87403a8cf90136)) (q (w 0x17bc03280ab0496 0x7dc18c834f0092 0x252403e41db84a6 0x1f4472809a8633) (w 0x57416c81570612 0x76c12d88870136 0x96a04dc2530092 0xc2449a828d0632)))) (q (q (q (w 0x94c024815d02ae 0x355c20841db910e 0xb6c0f680ef0552 0x2ac04d81eb124a) (w 0xd3c02485ef00ca 0x76c018825303ee 0x26c0e9851c84b7 0x104412981f7069e)) (q (w 0x9d419882ed0062 0x2ac024824b04b6 0x76c0fb85ef00ca 0x1474208425b84a6) (w 0x74c17680310613 0x76c0fb834f0136 0x17a4331431984a6 0xaa412d833f03da))) (q (q (w 0x24941a7841104ca 0x19405580490632 0x94c0ed81f70bde 0x87c0148ca683db) (w 0xa3c074819108de 0x9940f681431aae 0xaa41a780370bd2 0x10446348b370b12)) (q (w 0x33c416982eb03ee 0xc64492824b0136 0x17bc03280ab03b6 0xa601882530092) (w 0x7ac0f78ccb1249 0x17bc03280ab0092 0x7b6014809b04a6 0x55c3068a8500f9)))))) (q (q (q (q (q (w 0x24d402480370286 0x94c0148887094e 0xbb4184407d851a 0x7dc13a834f0662) (w 0x74c129804903da 0x1f204dc0310136 0x94c04d88870926 0x92c0ed40298052)) (q (w 0x17bc03280ab0052 0x12622880298092 0x1be2032c95f0441 0x1bfa03ec6ff0606) (w 0x266204dc6e506ce 0xaac0c741db85ea 0x18a0c7c1bb04ca 0x1b3a0ddc3a11722))) (q (q (w 0x108441681bb11e2 0xf7442583e310fe 0x1f0464088010c2a 0xe840478003101e) (w 0x1e2436e882483db 0x7b60f680ab105a 0x19da0fbc02909f1 0x11ac2ed42538052)) (q (w 0x17e014805e84b7 0x13d213ac0290651 0xa42f0428d8052 0xb4e01485cc851f) (w 0x1722181c0290b9d 0xa42e543098052 0xca601485e68633 0x13ca198c0290bc5)))) (q (q (q (w 0xa4192433f8052 0xd3e01488d2864b 0x6f21a8c029163d 0xa448b41bd8052) (w 0x10460148b1086cf 0x24e2228c02914d9 0xa44a244558052 0x116e014896288af)) (q (w 0x3892235c02912d1 0xa46ba447d8052 0x46e014811a891f 0x64a251c0290a2d) (w 0xa404141938052 0x12a601487648107 0x1582258c02910e9 0xa40ba44b58052))) (q (q (w 0x1336014863082eb 0x1052127c029049d 0xa448444158052 0x1ae014806a89a7) (w 0x1e32014c0290711 0xbc3ce438990e6 0x41c24d83fe805f 0xffe16789050de6)) (q (w 0x122216c42d1001 0x1438c44f38b66 0x249227ac00b0026 0xa8a051c24b0146) (w 0xcfc40542a3861a 0x13e62db8048861b 0xca227fc5710091 0x14e43ac43298aae))))) (q (q (q (q (w 0x15c43c545118cae 0x22ac02445158efe 0x147618d80488a2f 0x92c46a8bdf185d) (w 0x122292c003006e 0x1644172452d8186 0x1e2441682f50aa2 0x16cc71980370f46)) (q (w 0x155c0e987590a5a 0x130c1a984288a67 0x2c0f785651352 0x94c3c5442980ae) (w 0x14ce3ac85331c86 0xbac2bf81e90ea5 0x4e410f8b9b08ca 0x14140d288c904b2))) (q (q (w 0x7bc0ef80530016 0xbae06f814080a7 0x27fc17282a918fd 0x13c4248883288cb) (w 0x14de13288350496 0x99429b8adf0f49 0x130c029841d0ede 0x158c41a80570852)) (q (w 0x7840ef878b0aca 0x14cc02181ef03a6 0x2fcc10884f08a6f 0x1e446be87748a7b) (w 0xc7c27f844e8a8b 0x11c4291431f9136 0x167418f8318889f 0x1ae218fc8ab0a8a)))) (q (q (q (w 0x1e4c3bb884104ca 0x994232431f863e 0x11963c987770f5a 0x22dc3b182650921) (w 0x122238c5170ae2 0x30c45584710a2a 0x23540c8831f08ca 0x14f4227852b0afe)) (q (w 0x10a42618053083a 0x10c0e985650ac6 0x15c29b85330a0a 0x148a021c1ef03be) (w 0x2aa029ccd70afe 0x7820efc5f90ae6 0x10e01881ef0086 0x26a41fc8b0303c1))) (q (q (w 0x1b3a021c04303de 0x1e2218fc6d108aa 0x158a214c78b08aa 0x141a021c1ef0086) (w 0x7be37a86f712c2 0x8ba232c15d05b1 0x25d4024447184ca 0x1e24527875a8923)) (q (w 0x246c3b144ff8f16 0x14ce4c280488a0f 0xcc229bc43d0a2d 0x10f446745458aae) (w 0x153671980488a97 0x10f424988ab04a5 0xd34742454f8eb6 0xd7412583be8aa3))))))))) (q (q (q (q (q (q (q (q (w 0x1af4239860a8ab7 0x50a2a7c54f0ece 0x10f42e3854f08ae 0x152e611854a8a9f) (w 0x267c09588ad0ec5 0x10740aa867114ee 0x137434b85b508b2 0x294c25381431ac6)) (q (w 0x308c2a587750926 0x153c23987610ed6 0x12226ec7770dc2 0x233c3ba454b8b8e) (w 0x171c29b4561887a 0x1ddc2e389288a6f 0x14722b1c7710ede 0x368c09e45658782))) (q (q (w 0x8e40c9457d81d2 0x55c516875d0ee2 0xf0418d81550ce2 0x15920c9c4d5087a) (w 0x4320c9c1931156 0x15bc3b745658102 0x1db42e3854d0aff 0x54400f81928a9b)) (q (w 0x13743b0876b1652 0x8e414b401f8a9a 0x2db421a87710bae 0x1d843b58b0b02ee) (w 0x5dc0cf876282ef 0x19c40ab83e30eba 0x50c0aa84d515b2 0x1b842a588ab0b6a)))) (q (q (q (w 0x5de2a684dd0b8e 0x100c00f4239917a 0x7e0bb8bc10472 0x5440c941778062) (w 0x26a41d883da8327 0x101c6b88489199e 0xc0a11cc095043e 0x7746d042978a56)) (q (w 0x161613a87aa8913 0xb4616882d70019 0x1af216bc4cd0155 0x13cc3b6458d91ca) (w 0x239c0a784ac8b23 0x363c279875d0eda 0x1cec1a9834d087a 0x153c3ad84dd0eee))) (q (q (w 0x239c5eb459b8736 0x1c122cfc3f9077e 0x11840dd84c3026a 0x2b34282859f154e) (w 0x13641cd83f910b2 0x1dac3b0834d06a6 0x158226cc4dd0a9e 0x167e3b587611742)) (q (w 0x2efc1ca8d5913c1 0x13643b7876d0b3e 0x19640de44d983fe 0x131c184837b0c56) (w 0x33bc147828d0752 0x144c1df87751156 0x1d9c239875f0ed2 0x6f6282877109ba))))) (q (q (q (q (w 0x13641bdc3e30519 0x1d9c2398771037a 0x50a1d4c1ff09ba 0x1d842da88ab1742) (w 0xc6c2c844d98ed6 0x10f426c80488b23 0x110c71944d98b8e 0xc9c2b044438b66)) (q (w 0x1cec26c84dd0aa2 0x166c28343278eee 0x141e14683e309b2 0x158626e876708e6) (w 0x15843bb81bd045d 0x6f40dc876c845f 0x8bc19385c10ede 0xd143278d8d0cb2))) (q (q (w 0x15841d4876307ce 0x131c3b4828d0e76 0x1d9c21e8473051e 0x13641d2877709ba) (w 0x6f43bb41b98ebe 0x11cc28381b91c66 0x6e66a684dd0ece 0x1dc4338824d06b9)) (q (w 0x6f63b183e907d6 0x8be09a81370e09 0xa341f5814d0ce1 0x3ec51a432788e6) (w 0xfcc22e81490c8a 0x19c41ad8075098e 0x21741ec83dd0eee 0x1da419387630736)))) (q (q (q (w 0xe942a7875f0e06 0x12b43ad86e10372 0xa3c26c8353069a 0x50c2da828d07c6) (w 0x13743b384730b8e 0xf8c5ea81bc864f 0x13640dc8327051a 0x38cc26e876708e6)) (q (w 0x14dc2e3843d0092 0x6f62ce82d28373 0xdfa193c56b0ee1 0x11e445b43458a0a) (w 0x9fc1aa43a98e5a 0x91c1208e1115de 0x12b62b3804887e7 0x2ec208fc11f0d59))) (q (q (w 0x1eb21c7c38f143a 0x2a42263c1a31472 0x23e440b44d98496 0x14de01a87868a0f) (w 0x1222a7c8c9101d 0x88c67c45618ade 0x2640fd459b836e 0x1ce42cd8c308b3f)) (q (w 0x1e1c0c6818b030e 0x16cc2a7876a8b37 0x24a4409454f8b6e 0x1ce42cd88170a6e) (w 0x16860c6818b030e 0xc4286850b0a9d 0x363c055450b8b42 0x30c43c387390a16)))))) (q (q (q (q (q (w 0x14dc0c5818d030e 0x2332285c59b102e 0xafc3b5450d859e 0xc4c024850b006e) (w 0x62c0c3850b006e 0x141c0ef4187831a 0x142c40981870ace 0x62e4cc8030830f)) (q (w 0x2ac018857709e5 0x342c37a83c10636 0x382c28e418d819a 0xc4c0ef86f68627) (w 0x64448186f88627 0xf0418d89f11582 0x346c26986fd0a0a 0x1b94115818d0626))) (q (q (w 0x342c055866b006e 0x1d41e0831b019a 0xe3401082fa831b 0x244422c422b8c82) (w 0x10cc087822b0042 0x334376841d01d2 0xf84446818c8457 0x3a41d0845f06b6)) (q (w 0xe3437680cd083a 0x1084115ce0b0456 0x4b4440885885f7 0xe84320412d830e) (w 0x8ac066846300de 0xc4c0c683e08627 0xf6a0c6c22b08ce 0xc4c0c6808f10fe)))) (q (q (q (w 0x1bc233864105f6 0x3341a0822b08c6 0x1cd41f0418d830e 0x8ae07483c10636) (w 0x16cc3c481d71c85 0x8ae115818c85f7 0x52189c86911bd 0xc6c162899b0742)) (q (w 0x1bc11580370782 0x3a4066818d08c6 0xb144ce80aa858b 0x8ac1a083c10636) (w 0xb16066846300de 0xb1403a80550625 0x63401b80cd01d2 0xb16115846300de))) (q (q (w 0xc405485b300d5 0xf7c4b384070156 0x160432183c10636 0x334231806f0682) (w 0x33407488df115e 0x118c037818d006e 0x1ae11583a1058a 0x11640df84051915)) (q (w 0x7e404c80ab0296 0x43c010832b113a 0x107407483c10636 0x1be035818d019a) (w 0xb1c21a85490bb1 0x101443f84070802 0x1d400a83df08b2 0xc6c2bb814b082a))))) (q (q (q (q (w 0x5f41db841d0782 0x5fc31d816b0c7e 0x190c2dc83410302 0x1cd44b3410f830e) (w 0x34a20b5c3c10636 0x2ac087814b0862 0x1bc081874f02d6 0xd0407483c10636)) (q (w 0x61c035818d019a 0x8aa035c84d19f6 0x1de2035c06b0742 0x2942037c675002e) (w 0x117a081c0ab03be 0x7e4018810f8b6a 0x119c1ad841d01d2 0x10ec420406b80d6))) (q (q (w 0x5f617e879c82d7 0x5fe26381a30ef1 0x9401684bd07c1 0xb603580cd022a) (w 0x190c28189db0b31 0x107401286650e0a 0x27c41f08e33019a 0xc4282806b109a)) (q (w 0x122012c02d08ce 0x945d989850886 0xd041e0831b10b2 0x1414210846700d6) (w 0x12f40c3802d0062 0xb625a8682804b 0x1eb2035c39d04c1 0x636360879d11e2)))) (q (q (q (w 0x68e4428201046d 0xdc001814f0219 0xc0c2ce816a837f 0x61c1ac416b8632) (w 0xb160c384988457 0x23b2163c18714b5 0x61c4d542fd830e 0xc4e0c38a968607)) (q (w 0x346218dc1871365 0x61c252432b830e 0xe360c38b3886b3 0x32008c1870021) (w 0x61c5e8400d830e 0xede0c38bae873b 0x21221edc1871741 0x61c5c84401830e))) (q (q (w 0x10d60c38ba88867 0x157221dc18715a1 0x61c5304499830e 0x131e0c389ec894b) (w 0x295a269c1871881 0x61c69f4507830e 0x14de0c388588a17 0x29a21b1c18706c5)) (q (w 0x61c6384549830e 0x1e0c380068a9f 0x38ba1a4c1870691 0x61c31c455d830e) (w 0x166e0c3887e8b03 0x30120cdc1870335 0x61c22945a1830e 0x169e0c38c6e88a7))))))) (q (q (q (q (q (q (w 0x7c213bc18704ed 0x61c01541f1830e 0xd560c383548057 0x13d20ddc1870375) (w 0x61c16844f5830e 0x61e0c383f285a3 0x15821f9c4ad1009 0x2eaa2d7c80110c2)) (q (w 0x3bc2d784f10e6a 0x200c1a482db0d4a 0x1bbc01b87670e26 0x14e404945af8496) (w 0xdc2d789250f76 0xa2c18c45af8496 0x52c018859d0076 0x1fe42958abb00ea))) (q (q (w 0x1d9c389880b0f76 0xdc490824b0dde 0x20042b785af1012 0x7ac1ab403b9006) (w 0xdc12587bb0076 0xcb4365403b924a 0x1bbc6168a170f06 0xb9c18e41eb924a)) (q (w 0x1e0c18086cb025e 0x92c37786f11aba 0x7ac01d892505da 0x12c42ce80308077) (w 0xdc3b38c2f0a56 0x202c15485af1012 0x1d9a0f5c03b0496 0x1b2c17b812f0316)))) (q (q (q (w 0x1e0c0f582df029e 0xdc2d786ef1016 0xfcc401403b8076 0xdc3b38713057e) (w 0x11845fd403b8076 0xce419d8a5e8317 0x77c32441eb8fa6 0x1dec19d83370cde)) (q (w 0x1b9c07e898685bf 0x368a176c2bf05cf 0x1f3a17bcb0b004a 0xe6c28283db0bda) (w 0x48c34e83170986 0xa1c19980e9004a 0x48e17b8369006a 0x126404b8c450c75))) (q (q (w 0xccc17b83bb0246 0x315c3bd82ed0f66 0x31ac1e741238496 0x15c4176c55503a6) (w 0xb7c12581230f5e 0x48e19d8337066a 0xcec19b833505d9 0x2c343e742ed8ae2)) (q (w 0xc061f1855713f6 0xcdc19a83c90836 0x88c2b881230f2a 0x80c180431785da) (w 0x15541e783c90836 0x1e5419d8337066a 0xc5c14384370ae2 0xbda101c7af0246))))) (q (q (q (q (w 0x1ecc180cbcd07b6 0xccc2d885bd0f9e 0x2f52173c20305ce 0xbdc19982c507f2) (w 0x1a7403a89ac862f 0x80c17387b3062e 0x5a218ec1230f2a 0xda418e83df080e)) (q (w 0x80c17387b3062e 0xd8c47b41238246 0x1ecc17b83690246 0x1f0c373820305ce) (w 0x80e5cb82c68247 0xbb2163c8550e81 0x1582173c7c30496 0x1efc2dd82e70546))) (q (q (w 0x16ec28e87c30246 0x48c3df87c30ade 0x16ec3e1856f058e 0xcec19a81230f7e) (w 0xa8e16f87c28247 0x1dea163c49305ed 0x12b43e14035806a 0xafc01a81230f8e)) (q (w 0x48e54787c6806b 0x239a16fc247043d 0xcaa173c2f70802 0xbb61b482f70916) (w 0xc43e785ab03d5 0x14145f9812283d7 0x69419d83370f86 0x1f4c01a875f0546)))) (q (q (q (w 0x116c3e1403583d6 0xc401a87bf0ef6 0x48e0ce82de806b 0x8aa0f5c54f0b11) (w 0xa8e28389190842 0xd6c1b487210285 0x4260848c4485bf 0x144c17b848d05f1)) (q (w 0xc5e60a84c285f3 0x14b2166c2cd0c4d 0x1d64296431d8bee 0x30c4be81488657) (w 0xcce20686fc865b 0xcd6548837d147d 0xa4219bca491949 0x11cc14b42918186))) (q (q (w 0x23c1818386852f 0xce61f083d908d2 0x2ca191c3690645 0x25d219dc2f70936) (w 0xc921b1c657188a 0xdf606187a70712 0x1e3437c80ef103d 0xf2636287f4870f)) (q (w 0x994369840f0df1 0xf3e3b881350f1a 0x1e340958da5105d 0x30c05581350712) (w 0xa8415484a887e7 0x33c06480370f4e 0xa8609a86d30f1a 0x16cc207c9750a59)))))) (q (q (q (q (q (w 0x1e344ba81f68837 0xa8601882a10ee2 0x33c0648901079d 0x19343f143cf8542) (w 0x2ac07e88890fea 0x1dc401883cf028e 0xa8437c812b006e 0xa246bb43cf8186)) (q (w 0xe243c6814706fa 0xfcc48087710186 0x33c064812b079e 0x32609a82a10df2) (w 0x1f8c28282ff054d 0x109c48a80a9153e 0xc42da8d090fea 0x30c289800b0ee2))) (q (q (w 0x350401840cf857e 0x38ec045867e8513 0x2ac04f83070176 0x4e417f835103ce) (w 0x130c28283b3075a 0x2a7c21988050fc6 0x125c249849b07b6 0x245405487a708e6)) (q (w 0x1dc43fa8037084e 0xc42db85b51a12 0x4c00280cf1816 0x144c2f880c90016) (w 0x27e37c80c30512 0x2a637c814d0249 0x27c024838b0fc5 0xd8c02440cf8186)))) (q (q (q (w 0x2c00983ab013e 0x1be20f3c0c3000a 0x128c3b84125824a 0x49429680fd12ea) (w 0x1400580130756 0x1e9c17a8b150156 0x98c3c6809f105e 0x2f6a092c0c30df2)) (q (w 0x1d4c29f8be10866 0x4e446481a504b2 0xa26282800b0026 0x224467082a90649) (w 0x2c5405581250512 0x1e3441787a705ea 0x2c00983ab04c6 0x79c3fa883b000a))) (q (q (w 0x30c06980c9019e 0xa866ef86f8824b 0x98420880a90d59 0x784150821d0446) (w 0x9a407e81850312 0x2ac37c81250ee2 0x98c3d382f5162a 0x1fd4417878d0016)) (q (w 0x2a6061883b03ce 0x1cd406180fd00c9 0x1fd404f86f901fa 0xb5c06180370ee2) (w 0xdc134818903c2 0x1e3441781e70152 0x30c0058263013e 0x2a6061853280cb))))) (q (q (q (q (w 0x14ca055c0c308a9 0xf5c5f04125813e 0x4920c2c259034a 0x44c3fa41258186) (w 0x52a0c4c6f9084e 0x257c5f041e78186 0xa8603a82638186 0x3f404f800b0312)) (q (w 0x62621387f50df2 0x98e13280fd04c5 0x20bc061889f0091 0x334069809f1202) (w 0x1e3413281888093 0x49402487710062 0xa5400d814a8093 0xab415586190c26))) (q (q (w 0x1e9c37c88150e56 0x355c01a80c30f1a 0x1e3441781d504ca 0x27c0748d7705ca) (w 0x1e9c17a803104ca 0x9a200dc78d1076 0x13aa032c06504f6 0x36c35680cd855e)) (q (w 0xc43d3801b01aa 0xa1c03286f90f1a 0xc200dc0c90092 0x1ab4077878d1aae) (w 0xa1c03280d501b6 0x34e37c80c90092 0x30b4714813f19e1 0x34c15482b31072)))) (q (q (q (w 0x35406f80db0d5a 0xa1c03280490192 0x2f2a032c1250036 0xf6c27a846907ae) (w 0x10cc0f084c30736 0xacc41c8633185a 0x4c00286ad0222 0xa1c06480490016)) (q (w 0xaa403281250036 0x3a46ab801b029e 0x163c6803100ca 0x94a00dcc0b070d) (w 0xcec1e4406592ea 0x1ab43c6850500ca 0x1be40028c0b0036 0x1d5c2514005813e))) (q (q (w 0x27c605852d12ea 0x20ec17a81250df2 0x143b880370f4e 0x124200dc0c30f1a) (w 0x143b8801b0512 0x324024809f024a 0xf1c14640058186 0x12600280ce8037)) (q (w 0x25d2032c0c30a8d 0x51a04fc6570646 0x40423640c98186 0x34e061820c819f) (w 0x83a06ac0c30415 0x30c13a40db8186 0x446061831081bf 0xa4a092c0c30291)))))))) (q (q (q (q (q (q (w 0x30c192413f8186 0x5260618294828f 0x2a220a5c0c3118d 0x30c46741898186) (w 0x82e0618b2283ab 0x185a106c0c313b9 0xd4000420f806a 0x30c01a8b328003)) (q (w 0x9d601a864484d3 0x23ca00cc0350031 0xd451a427b8186 0xa4e06183ae8513) (w 0x115a14ac0c31251 0x30c4e842a78186 0xb9601a8d8c85af 0x184a17fc0351b21))) (q (q (w 0x30c2354311806a 0xc9601a84c88647 0x14ba1a8c0c3133d 0x30c2f643638186) (w 0x20e01a808286fb 0x2af21c3c0c307a1 0x30c2f24389806a 0xeb6061861e8717)) (q (w 0x17121d7c0c307e1 0x30c25a43c78186 0xf3e06188d88793 0x17a1e8c0c309ed) (w 0xd4127405f8186 0xf5e01a8414849f 0x1ea135c0c304d5 0x30c109407b806a)))) (q (q (q (w 0xfc606188888427 0x7b201ac035072d 0x30c0cf41ed8186 0x2f606180bc833f) (w 0x145a18fc0c3063d 0x30c03e43978186 0xfce06184f280fb 0x26ba208c0c30b09)) (q (w 0x30c21444158186 0x40e06181028853 0x80a016c0c30059 0x30c27c42038186) (w 0x10de6e1866e8187 0x13222ac0490cb9 0xdc5c5404d806e 0x6fe00581be88af))) (q (q (w 0xf1a16ec2dd0b01 0x16f40a443c7806e 0x11ae2b483f288c3 0x3172245c5b70999) (w 0x37240b54491806e 0x1266489839282d7 0x24a165c56b0595 0xa9c3fa4093806e)) (q (w 0xdd61ba86c0895b 0x352258c3850ef1 0x356092811105c6 0x16ac0fc8ac10f21) (w 0x77c0a542e38b6a 0xf720a5c0370ef2 0x25c46488d50b06 0xb8c0a544b5834a))))) (q (q (q (q (w 0x141425a87930f16 0x14b20a5c3a10062 0xb8e1d084b503be 0x20d401b87290f49) (w 0x141425a866f05c6 0x25bc016814b0742 0xe8428284b50cde 0x4b4218843a805b)) (q (w 0x4b6007836905ee 0x4b401685b503f1 0x79c377402d8062 0x23dc1ec83e3067e) (w 0xe0c24e412d80ea 0x131409683d5127a 0x27f407480250986 0x111c02c8615012e))) (q (q (w 0x1661d0800b0006 0x19bc096cd430a59 0x4bc101414b812e 0x45c46a84c31662) (w 0x19bc2168a750446 0x264464e8d4313e6 0x131c21081bb0a5a 0xdc007823f07ba)) (q (w 0xb402c81f917a6 0x52e016814b0742 0x131c34980670571 0x6ec01284210456) (w 0xe845e9800f0006 0x25c052866e80cf 0xe841ee86f512fa 0x100c4788800814b)))) (q (q (q (w 0x19c36780a507c6 0x52c2d98681105a 0x25bc018805903f2 0xd3c371402d805a) (w 0x19ca02cc0370dca 0x16409583af069e 0x19d2033c037108a 0x164033877906ea)) (q (w 0xdc0bf802d108a 0x1a0436d882c80b3 0x10a42968d410b66 0x19bc4a589750982) (w 0xdc016803100b2 0x7b202cc05100ae 0x25d418f852d0b66 0x4ac01680311296))) (q (q (w 0x3502033c05100ae 0x16cc0fc8a4b004e 0x2a402883a10b6a 0x19c337802d0062) (w 0x1342af405980b2 0x248c52587a2809b 0x1de43d6804d0b66 0xc41d080590f4e)) (q (w 0x1360288037005a 0x5c37e82c70de9 0x15b42d585b30d2a 0x1b9437c86e302f6) (w 0xb1c0fc40178cd6 0x5ec66185b505f6 0xdc258856d0062 0x1e4422886d680b3)))))) (q (q (q (q (q (w 0x164258817b0b56 0x1ba02cc031006e 0xf442b6805908fa 0x25c3378845002e) (w 0xb40188075011e 0xa5202cc03702fe 0x11ac3d18a4b1246 0xeba033c7ad0f4a)) (q (w 0x292c34086f512fa 0x5ec2da85b303f2 0x2352033c03700ce 0x365c57481dd04c2) (w 0x1be01b894b034a 0xa0a035c03700d5 0xe4a052ca7d0586 0x10a405282550a12))) (q (q (w 0x23540cd88a5063e 0xdc0e981dd00d6 0x28642598da08297 0x1bc30a814b00ba) (w 0xe840018bb31096 0x1be0188505006e 0x19bc422806707a1 0xb401883a100de)) (q (w 0x13402c803702fe 0x5ec438833e80cf 0xf8c20285b5005e 0x292c1ee84ad03f2) (w 0x19c01b80310742 0x16401689850cde 0xe840018614805f 0x130c114811a80df)))) (q (q (q (w 0xf742cd814b8842 0xe84017806f1096 0x3c0268059005a 0x52c037402f80ce) (w 0x52e007822b0742 0x69446a82230221 0x2174425814b0072 0x164033802f03fe)) (q (w 0xdc1d0817f009a 0x12ec08d402f805a 0x694037818b0842 0x212c0dd8025182a) (w 0x3c00180971766 0x136017802d0742 0x6ec1a6835f0671 0x1a4a02cc3a1001e))) (q (q (w 0x19e0018059004a 0x211407481e703b1 0x1bc03a808f1702 0xdc005884f00ce) (w 0x23c1c540678cde 0x16d4054411b80ea 0xb4026803103f2 0x141419d81688297)) (q (w 0x164047843105fa 0x52c52582f711ce 0x3c017804d00ce 0xb601680370742) (w 0x6ba017c2550a59 0x15c5e5404d8306 0x25c1d08a4b0006 0x271c1864059805a))))) (q (q (q (q (w 0x128414282a90822 0x1314200843f0882 0x6ec261817f060a 0x160c29284210a16) (w 0xf8c42584c7048e 0xc4005826d07ba 0x3c02c8bcb03ba 0xc1d08a4b005a)) (q (w 0x38cc2078223012e 0xe840168a4b0062 0x10842614067812e 0x212c007854905fa) (w 0x52e1d0809707ba 0x30bc0c1ce33081d 0x52c03388d5199e 0x1640188bcb03ba))) (q (q (w 0xe845258bb30006 0x1d7202cc02d012e 0x1bba033c771028a 0x1bfc35a89b710ae) (w 0x2c6c1e741458dca 0x1ddc47887668297 0x3f4224418b8d7a 0x16d41408bc10337)) (q (w 0x6bc4b78166835f 0x25c1108191028a 0x16d40bf852d00ae 0x4dc01880590286) (w 0x6bc4a34145805a 0x10d409e814a835f 0xd6c0a2818708e6 0xfe400186151766)))) (q (q (q (w 0x16d408b852d035e 0x15c1108191001e 0x1640a1812b0062 0xe8404b83dd005a) (w 0xe8429681af047e 0x1640a180310b6a 0x25c1108191005a 0x3244a3414580ae)) (q (w 0x3f45e0414b8a5a 0x1b140c541af928e 0x57401d828d1906 0x16d40a5813d05a2) (w 0x514125823d0286 0xc408b8221199e 0xb40958057026e 0x25c1ee83e31766))) (w 0x8bc0590742 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1841990940500246534),(2,131955288072304),(3,810744151738220686),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,594273787852399954030263394334),(12,1012668200547315341819067424786),(13,499952890858299407),(15,1013409982253522998),(16,136903090692231),(17,515043206896254627164032450700),(18,14161666199),(19,1035890043547820079),(20,53332220174353),(21,69823804979453883109982376),(22,13893034123),(23,16644882542),(24,114),(25,1121528813870252205),(26,16617317561419300461217300369379508230),(27,1581239),(28,127005874454574),(29,123158255755360),(33,1941675),(36,16107331696),(37,115462278168669),(38,1035927981464543366),(41,8892398123648451731622),(44,118211392954507),(47,8121073719),(49,990907380299702411),(50,66524816048183),(51,1080969475900178486),(52,72845898136035275971076235),(53,8855261411430918094992),(55,1035945575932084363),(56,1013428126544494616),(57,40047192331988312521137636160897663115),(60,4612231018861204144216),(61,14351832620417824243729),(62,16107094046),(64,113259563843727),(65,272377034186566954412335685646),(72,991351),(73,9187564042674343706799),(76,113811735830663),(77,105556874756126),(78,1116998272918429726),(79,9150666048729884844143),(81,9187564043224099520687),(82,9187523502031762809013),(83,1116998272918437945),(84,16107552886),(85,7718396007),(86,9150666030035837517881),(89,9150666051479267893455),(90,72543260780689007853240461),(94,563016481593237611),(96,9150670555626436157592),(97,7718420535),(99,5608458752491461664792),(100,2080587798),(101,126456051982394),(102,4243043903368260214809),(103,972895731106128019),(104,7600851288121161212048),(105,495422350444249102),(106,33247858381870653994426382),(107,75264524642109967967109296),(108,7869792829053270832865959347404818),(109,495421800352890894),(111,4362534960),(112,1040455772629557383),(115,1121520016703488157),(120,75264524642109966758838415),(129,783705507449004047),(130,7932964726946336424000),(132,1040449725315604627),(135,517961791406915606),(136,4362567728),(137,47832447049742),(139,113811198795915),(140,126451555524666),(141,72543186773015436391211046),(142,113812541128848),(143,131951596789784),(145,1085494515534733454),(146,2080587790),(150,15436005423),(156,127008761110697),(157,1008919572671488015),(158,117659959230487),(159,531455546046595094),(161,14362787926),(163,4362567736),(164,531454995955236886),(177,4169459609948985540622),(181,74961665921288879140044856),(184,563016478237351991),(185,873790146729820294),(186,963856092365594704),(187,123707273224246),(188,124804368777350),(189,64878769872943),(190,9150593972435423985728),(191,12886179901),(192,873797843311214726),(193,131956831862899),(194,69823804943422887134879882),(195,9187564043225642967215),(196,66524816048184),(198,1008911880116895808),(199,19109802622433807865576990167013924910),(201,9150598484287764537398),(203,10847144907794660253702),(204,10847144912192706764806),(205,35667554821614120716255263),(207,65289926854581615319048209),(208,1080977167783157775),(209,594280738806445918182283927569),(213,69823804979453883109982342),(214,1117024664487125199),(215,1080963973576843287),(216,123709487775768),(219,68723839295536),(220,119309226369078),(221,7748564866045060554891),(222,4612231018861204013112),(223,106113409409163),(224,37783396411922745173434399),(225,126455515504777),(228,574471885158684338592804446295),(229,83017490227214),(230,85769491177500),(231,128102769434758),(232,1080990367291924544),(234,68727597850734),(237,4612203968122623287322),(239,11677851755),(240,11544125578),(242,1116976274834137118),(243,2080555022),(244,1121515066753458342),(245,8892393609601316421777),(247,8486020247241129058334),(248,9187564043225978699970),(250,75264118786715991558070319),(251,63229301055543),(252,1753174),(253,1035928528602734689),(254,6715317473095247585306),(260,9150512881256066441231),(261,53328394534934),(262,8892393607397393309752),(263,1823976541990764550),(265,702640709861367830),(266,13893132430),(268,8855365002463449587776),(269,123708011003932),(277,116561924391106),(279,819741454247182390),(281,123616834470152191827386402),(283,508932599234945041),(284,72845418403579824480551057),(285,2271877479334687806636249575604240),(287,1085491219147604110),(289,1080917242319331386),(290,8855378513267701153960),(295,15053106169082507100239),(296,132506252238926),(297,7919747131),(298,16644882551),(299,75264118786712700272099528),(300,1040455772025577647),(301,616559428347311871236395024422),(303,83570333179928),(305,3549773297322494098456732171165727),(307,131957033328807),(308,15089828484155772616714),(309,131949315055646),(312,9187564043226247192749),(313,114907086069848),(314,1837523629186318408),(315,616566985831266856493194477762),(316,8855486620552029077654),(317,75264524642039040540418108),(318,136904768463029),(320,16107036730),(324,15089702383366206349318),(326,6510280784),(327,6510313560),(328,531455546046693398),(329,69823804902845401987997718),(331,1049458018310078520),(333,594269252609490791014875783182),(334,4243142982560129671199),(335,62266763944472683376664607),(336,52895596440959366184747023),(337,995413728840712342),(339,7718420567),(350,136905372786883),(351,974903),(352,100617461899411),(354,977399330331181209),(356,74961296950417645088915506),(357,4169401057656271200270),(358,136901480013993),(361,545000433883217976),(363,544983387358937113),(364,1013393482733314071),(366,75264118786712700137881800),(367,69823103931107737904537631),(370,14942425704640249831496),(371,8523391175782854901954),(372,32989308600346),(373,66497856869814173953056908),(374,1040455223410811022),(376,1116998272919207993),(379,127008090284239),(380,75264155635160452699799694),(382,1013426478418354370),(383,15053106169082507141192),(384,9187564043225576104130),(385,1013429227600052418),(387,75264487699076176057335889),(388,545000433883349080),(389,616566985867709923647262564411),(391,114907086069847),(392,14351832620417824284678),(393,69822624230189585816412306),(394,1040455771018895529),(395,8117477220173386825878),(396,545000433883349048),(397,1085491219483205826),(398,113262583529536),(401,63229099958319),(402,15052993577442286829597),(403,1080963973576777782),(404,130300517253180),(405,15436726390),(406,1035913683047538702),(407,72846303964405995347959950),(408,68727262249020),(409,1116946039740956702),(410,5050916748534422431190990506557584),(411,101167352037523),(413,8855477611153751400601),(415,6510313552),(418,1044962121505972430),(420,9187347845152077373612),(421,1080899647985541163),(424,43432789852177),(426,9187564043223227007144),(427,8597218666330316988586),(428,1013429226861772953),(430,1121528813870227632),(433,8121098343),(435,63229301415995),(438,72846304045475188767637681),(439,1040455773166362759),(440,8523413693231168536710),(441,14497112150),(444,7302080965559851194136735783862312),(445,14026547288),(446,69823804902845401920643094),(447,8560329705974331482318),(448,614076294640189571749867085846),(450,7084252321034669383694),(451,8523269560994420498492),(452,15052993577442018426905),(454,1121528813870358736),(455,9187564043226314358990),(456,517962341498273814),(459,16644489326),(460,1486230763086635018),(462,9187564032779678744770),(465,113263389532298),(468,9150593980133616066647),(469,873796744135131270),(470,7919747137),(475,1121528813870358744),(477,1085489020795371696),(478,968375087236817043),(479,9187564043226314096814),(481,105560700477504),(483,1013416024332525622),(484,7919722543),(485,495439944778072078),(486,1121528813870129326),(489,1035946125621125267),(491,33249149680976860799033361),(493,1121515618656944322),(503,941312800562167822),(504,43433863667738),(505,7718420583),(507,5050916748232006472816148891484312),(509,1035927973074952206),(510,62126769537071),(511,136903627563161),(512,121510599205058),(518,66526963753040),(519,16108011638),(521,360331405596942367),(522,4058765613814977445902),(523,1117015867252219962),(524,8486475169637500330190),(525,131956831314023),(527,1522263958689046546),(529,972895731307700371),(533,4243142982560129671193),(537,121509458231453),(538,1121515617918664857),(539,95662813470742),(540,72542633384203475841671215),(542,119309226336310),(545,559613885342148003015496228979),(546,32437673631758),(549,1116961435118649457),(551,72846340961487379489980587),(553,69823804979456633566838958),(554,131950657454192),(555,869298643206905910),(556,531473140380483606),(557,63229100089403),(558,531473140380385302),(559,531472590289027094),(560,391843407506751510),(562,1013416022721683479),(568,8486321992267138031667),(574,35738154827823),(580,932341891634405515),(581,517972784979566639),(583,544992736429408312),(584,7748456752161313529945),(588,1117024661869608990),(590,132506722214096),(591,8486475169637500305608),(592,136904768725208),(593,69822218379288215059660859),(594,977399330801049742),(596,35738087784477),(597,1085463728604979342),(603,12282355847),(604,8597218685024632193230),(605,9187559539076260069576),(607,990905181410615443),(611,1085484072456282306),(614,64878367170607),(617,8892375602350840627376),(619,83017087574045),(620,9187564043225106227375),(621,117659958960234),(622,1013429225384730678),(623,463919145969901590),(624,118761685377159),(625,62128917282895),(626,436881601528569878),(627,8523229028602338467990),(628,8486322008206566809616),(631,1044962121035858055),(632,1121528813869990059),(637,8486322025807343861928),(638,927847088032055318),(639,8486321992267473567791),(642,227),(646,1121523864993980569),(647,1116998272918863936),(648,136904835711087),(650,13825335354),(652,72845455409661261185933454),(658,8892366577556916633739),(659,974951),(662,966766),(664,1121528813870055597),(666,1085494518957662409),(667,8892285520462017511618),(670,9187564043226314039467),(674,130300517449788),(676,123709890822338),(677,100063477874742),(678,126456051949622),(679,1085484072456175761),(680,1117015867454496920),(685,75264524642109966624759990),(686,98967926169768),(689,131953610113078),(690,62266395009626398927216774),(702,8523368653384993406999),(703,100063008055350),(710,6715317436811363737622),(712,8486321992267876384822),(717,954878033860771985),(719,8486434619646318420065),(720,98967590600871),(723,8892344074404938547394),(724,16443408564),(761,8892393607397661745211),(763,113262583472192),(765,1035941176878686272),(766,1121528812863414441),(770,68725987016733),(778,8486466158039661658246),(780,14315123789751604543522),(781,15089887040847405711394),(795,4353823459647710224415),(800,80273610948638),(801,1035908187906162790),(803,1040432681274704047),(811,16107815023),(814,1080944184179867760),(815,702641815480746012),(816,1116972981198831736),(818,80273610948714),(823,1425454),(842,117655731068958),(866,47832447049754),(870,126456051982442),(877,563012080190840849),(896,1121523315976560841),(898,819735405792378934),(900,80273610948666),(904,64685206127272410331078795),(907,927821796849270862),(909,355816808235876369),(918,123159127646304),(929,123155772080150),(930,136905372475561),(931,355820107844632593),(934,127558852468911),(936,4612231017210728382493),(937,74962256293718160435437736),(940,15436726383),(986,4353724365611158724633),(1006,1080977166776803358),(1039,32437673607190),(1041,25840603807758),(1058,1080969473349263407),(1059,131956832059503),(1061,113813011112078),(1069,1116971880411979792),(1075,436897547735801887),(1076,35736208457742),(1081,8855301932278463569979),(1083,100067437764751),(1103,131956831281259),(1104,1117006520397512823),(1108,15435948062),(1109,16644489335),(1111,78619443716118),(1115,136353267253359),(1118,113261912383542),(1119,13825441903),(1121,62128917250065),(1122,4612122903329330626591),(1124,1044962122311065775),(1126,1121523864993988761),(1128,963850593868234838),(1130,96768768655499),(1133,86322065752122),(1135,864771402066083904),(1137,1040432681274695830),(1138,32437673631766),(1140,495447091603677254),(1144,68725986951197),(1147,1085491219147604166),(1151,562982392370028573),(1155,9150593972441799458873),(1157,66498668621138906093764750),(1160,136353804115998),(1162,118761685704851),(1164,14430003350),(1165,62128917250127),(1166,136352327721024),(1167,1116998272918937664),(1169,117660630048832),(1173,1121524408642306150),(1182,1035945575462789254),(1187,16107036702),(1189,1040432130981970062),(1190,563012080190840880),(1191,13825335326),(1194,927847083804196911),(1195,15503745190),(1197,66526963794000),(1203,7158124910807975280774),(1207,132505043869835),(1210,16108011631),(1213,15436791927),(1214,126454307012635),(1218,16107552879),(1220,123152752181295),(1221,123156980162656),(1222,544999333096251417),(1223,1080987070167130256),(1224,15435948090),(1225,13960241230),(1226,391848903789715470),(1227,136904701403248),(1228,517946946456313882),(1235,927827288299659286),(1242,128107534688406),(1243,136347294523422),(1246,1040455773166289031),(1251,563016481593065532),(1268,136351119769643),(1272,1040455773166624934),(1273,126454307086364),(1275,9187564042676491460815),(1285,4464643520833666670617),(1288,896276804355612686),(1289,927827295346548814),(1292,96218677321870),(1293,72543814313632103021019278),(1296,134704537428114),(1298,132505044328590),(1300,127008761258150),(1301,118209782341767),(1302,1085491220020134095),(1303,1085481871218172070),(1305,83568722632727),(1309,896281202939060246),(1311,136904768684244),(1314,64685316695120469262262342),(1317,1040449725315760270),(1318,119310837670039),(1324,64986515114354246910296094),(1329,864749956622573611),(1331,1116998273120706712),(1336,6715398548333900587023),(1337,1121528813870317779),(1340,4611978784842115702810),(1342,1121523862846480534),(1347,1121520016703504534),(1352,1121528813870252208),(1363,1035945575999725773),(1368,8117531279314249793682),(1369,1085494518957400233),(1376,9187564043226314367183),(1379,4543774792309250173201555955736712),(1380,8301818543626697916550),(1382,114363102478471),(1383,1121530462130856089),(1388,1121520017039089872),(1389,8486331036855090659496),(1392,130307229155533),(1396,1121523315976364201),(1398,1040455772629491847),(1399,1121530463808970968),(1403,932325396946477102),(1409,114363102224523),(1419,117269494144196338226946082),(1430,122105197422654854925770786),(1431,132506722107596),(1434,1121523315976626377),(1438,9150368752869824749594),(1440,1085495067505336465),(1457,1121523315238314134),(1460,136903694131257),(1463,972895730301067417),(1466,1085491219280551951),(1468,1040450275608019079),(1470,132506722107595),(1472,8486326528305781686415),(1474,132506654998729),(1475,1085463728873414795),(1485,100616455241874),(1487,75264524556531677361733805),(1490,1040450275608289415),(1493,1085463729074946190),(1494,4169459592354651783182),(1496,136905372664009),(1497,932356186829086859),(1499,1121523865061171353),(1500,1044962122311327951),(1502,9187518998982964994201),(1504,131953610055734),(1513,1085485721589465289),(1514,1040449725382910157),(1519,1049465169229701254),(1520,96218408665226),(1528,990911229328965786),(1529,1121528813870399654),(1531,391845606865494045),(1534,1008923974476578905),(1535,113259361722383),(1540,113260167282715),(1541,131951865233435),(1544,927847080649941007),(1546,116010759012502),(1551,15436054639),(1556,132506722107533),(1559,132506721845420),(1569,16443400371),(1570,1040449725315334291),(1571,13960339651),(1575,79172958330896),(1578,7969961829223346929810),(1584,123709890822174),(1585,96768768704678),(1587,132506655137993),(1600,1013423729169260689),(1602,118761685573767),(1607,8117513263266808783002),(1608,16443400372),(1614,126456723005504),(1618,101167352152230),(1621,136905372336297),(1626,8855364996965891448886),(1627,1035908187906162799),(1631,927841582420713487),(1633,4058576456583313965070),(1639,128106460790951),(1641,96768768434215),(1651,131949516464240),(1661,15503769766),(1665,391843957598109727),(1666,4612231017210728374301),(1668,1117024656970113136),(1669,932341339932188702),(1670,136353267245134),(1671,4464643554371925901368),(1678,1080943078694838302),(1688,136904768422068),(1696,1080990362393010288),(1697,15435948079),(1698,481917598943272974),(1699,126457662595150),(1704,569511057688933808552142848134),(1705,15436529783),(1707,517946396499173398),(1714,1035926881885814886),(1717,9187564032778806075537),(1720,1085495067438088337),(1724,1121523315305357481),(1731,13825335343),(1735,563012080190840879),(1739,74962256293718159898493070),(1740,9150404801458388541468),(1741,114363102445583),(1748,97315168198715),(1750,391856601444900889),(1752,68723839295544),(1755,1085497267669303441),(1756,1085495068646301872),(1757,436884902009831455),(1759,391843407305367569),(1760,101713214709819),(1761,43433863667734),(1764,16644751479),(1766,121503618965583),(1775,78620920307743),(1779,126457662529583),(1786,1080922191195471951),(1788,113259899117592),(1790,824254950418817166),(1792,7158165463545855164550),(1800,1121528813870317752),(1811,136354877857822),(1817,126456051982451),(1819,136349911810095),(1821,131948911910955),(1823,113253590360079),(1825,126451824091242),(1836,9150512885652569923662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400953 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c4c78a1b1561 0xe8404b814587ba 0x5d20a5c11700b2 0xec0a5815302b2) (w 0x25c1d083dd07c6 0x2914261417580b2 0x212c0ba854902ba 0xc42da8bb306b6)) (q (w 0x3c04b83a1022e 0x5d601680590286 0x12240c5cccf185d 0xb40ba824b11aa) (w 0x23520bac3a11766 0x340c3ae418b8316 0xbc204dc0df0136 0x29cc04d82a90252))) (q (q (w 0x6ec07280250862 0x113c29180730322 0x340c582230b06 0x141401681431766) (w 0x48c01e83dd098e 0xc42580590c2a 0xe8408b896f02ea 0x122201ec00f012e)) (q (w 0x17201ec03d0482 0x2d2039c1dd03e6 0x25c039805d1432 0x2d62008bf08137) (w 0x148c6cb85410489 0xf74039809b0422 0x141402c80030c2a 0x5d404b81170742)))) (q (q (q (w 0x7241c84073807a 0x26e0a1814d027a 0x59407180b70251 0x6340a382a9022a) (w 0x166c05a809b02fe 0xf741f1835b1902 0xb466781750062 0x2354189819d1766)) (q (w 0xc02c86150016 0xe8408b8073043a 0x126204dc00f012e 0x288403385d30c6e) (w 0xbf426180b5083a 0x333c04d814b0a92 0x5d401e807311aa 0x50c08b80310b6a))) (q (q (w 0x212c1ee835b00b2 0x2c00780971766 0x5a01ec02d0742 0x117c09e80fd02a2) (w 0x16d41f0835b00ce 0x107421080310286 0x19bc01684d10986 0x5e01e83a1047e)) (q (w 0xe8400b82fd07b9 0xe840a24017801e 0x2a202cc017088e 0x50c52580311c66) (w 0xf401683a100b2 0x3a419f874280b3 0x5c219816680cf 0x5e00783a11096))))) (q (q (q (q (w 0x1e943c581711065 0x29cc19188350ede 0x130c210814300de 0x131c01880b5002e) (w 0xb41d0805907ba 0x5e007803d0cde 0x1664db823719cd 0x26dc02c82371071)) (q (w 0x164627868880b3 0x4f4087814280b3 0x130c0ae8421083a 0x3c016854905fa) (w 0xf744258031002e 0x5e1d083e106b6 0x228471982f90285 0x11c408c406f8b6a))) (q (q (w 0x74c02c85930b2e 0x8ac25d83b900ba 0x292c21084a5098e 0x1bc1ee803d0cde) (w 0xc41d0884b07c2 0x16620e800f005a 0x1dbc37b81030225 0x1640a1852d03be)) (q (w 0x212c1f0806f007a 0x3c01680310742 0x19f46df86ee80b3 0xa8c0a1833f0ece) (w 0x6ec26283b500ce 0x19bc00b80590986 0x212c1ee83e3007a 0x5e007802d0742)))) (q (q (q (w 0xe841f0806f0a59 0x5c4b78985005a 0xe84425800f007a 0x154c41240178062) (w 0x192c2c88399032a 0x5b4100801d0002 0x146c41240599a86 0x49405f8059082a)) (q (w 0xfec27f81ef03ce 0x68c27440599a86 0x350c047811b1a3a 0x14ac1d2805880bb) (w 0x162c1ad822b0aae 0x131c29b8bd30b12 0x110c1fd822300ba 0xf0421085050356))) (q (q (w 0xb4020800f0006 0x5c03a803d0cde 0x1b8a02cc3a10062 0x16240f3855703de) (w 0x11a423683d501d2 0xfec111805d0776 0xc402c84c305ce 0x19bc01683a1001e)) (q (w 0x16600b8075007a 0x77c3b781130ded 0x1d401e8031054e 0xb402c8143002e) (w 0x1661e486f6802f 0x4ac02ec1fd0eed 0x19bc0168017026e 0x2ac3c44067807a)))))) (q (q (q (q (q (w 0x7dc3c5406f8916 0x350c018806700de 0x1bda033c03d0cde 0x1b8401e866f0916) (w 0x1be37d86e3005a 0xf4362805d0cdd 0x50c03781370256 0x1441d080671496)) (q (w 0x117200bc02d002e 0x79a016c1e7078a 0x310c56d405181d2 0x17f42ed85d70972) (w 0x19e154814680bb 0xac4169858f0521 0x1ce60f852c80df 0x23e29c81870669))) (q (q (w 0x1a6204dc22301bd 0x2d63bf86e31b5a 0x14b205bcd870a59 0x298c3d240bf92f6) (w 0x3960e686d281c7 0x36a087c2510f91 0x15c408741158322 0x15dc1f9410f8ace)) (q (w 0x234412b87d0822f 0xd041a385b90b5a 0x1345f041198c86 0x149c321404d83c2) (w 0x48e2ba852c8237 0x3cc2828a3b06f9 0x1454296412b8b6e 0xda42db81459aae)))) (q (q (q (w 0x4ac0a182b306fa 0x5ca0a5c505006e 0x253c01e89f1188a 0x3a407789190186) (w 0x50c282836f0296 0x14b201ec0370256 0xf6c577412b8b56 0x14c4617414b86ba)) (q (w 0xf6c70841658a72 0x52a0b3c2bd06ba 0x59e0b382bd04fe 0x282a0bac4e711c5) (w 0xbd40c4418d84ca 0xf2c1d3833e8313 0x191c337419d87ca 0x6ae11680828347))) (q (q (w 0x26f20ddc66f0116 0x30c01841a98352 0x6c60d886a48393 0x7363c881d50f25) (w 0x16220e9c1910291 0xd9411541d58652 0x786719852c83b3 0x14b20f6cbe10cdd)) (q (w 0x71c2ae41ef8cae 0x130a0e3c21f0442 0xf720f9c427026a 0x112c42041f78b36) (w 0x80604a866e83fb 0x2e6a101cb870cdd 0x2dbc16785db04ce 0x24742964211820e))))) (q (q (q (q (w 0x8a6126866e8443 0x8de15d803905e1 0x8f601b84db0a59 0x350c4ba80930cdd) (w 0x2edc16d851105ee 0x23fc41a42458936 0x53c368878b04ca 0xc437b80370ede)) (q (w 0x32142708be0848f 0x22414442578006 0xe940f380c904ea 0x26d400b822b0fc2) (w 0x108451f810d0cca 0x1f14408872718aa 0x1dbc37b80ef0f16 0xa840f342618d56))) (q (q (w 0x3bc130800b04cf 0x16dc24284810dee 0x1dbc018878b04ca 0x121c4198257006e) (w 0x13b41238bfd0d56 0x35440c5426188e6 0x246c417824b14e6 0x9843e28c5508de)) (q (w 0xc08680170fc2 0x62e123800b006e 0x209429c834509b1 0x98448d84df105e) (w 0x3bc136c7f30fc2 0xdc12386ab0ede 0x62e00b86f70316 0x2354060803d17bd)))) (q (q (q (w 0xc01b824b0062 0x91c355876f1bea 0x20cc00b87e104c2 0x62e0c580c1806e) (w 0x92c2ad8d510a49 0xf6c282891b105e 0xc13080370f8a 0x62c00b87e10016)) (q (w 0x5c13640038182 0xc3f980f30182 0xdc3b782470d56 0x99413386f68007) (w 0x3c410e400b8f16 0x2a060c24b0a7a 0x1fcc07984db0006 0xdc3b782470d56))) (q (q (w 0x230c341400b8062 0x3c61258249105e 0x3ce36881530d05 0x20bc146860507ea) (w 0x11a20a9c261106a 0x95c210804d07aa 0x161c2c485d1098e 0x2b0404984fb0086)) (q (w 0x1d141258505006e 0xa430280f2809b 0x20d40a9804d0fc2 0x2c00182610f8a) (w 0x20bc139858a8007 0x20cc078882506c6 0x123a005c2610006 0xacc412800b0a56))))))) (q (q (q (q (q (q (w 0x1dbc12386ab1066 0xf41308003006e 0xc41982610062 0xdc3b782470d56) (w 0x2e01e80308007 0xbdc246850508a5 0x96a014c003006e 0x4fc23482a906b6)) (q (w 0x1992026c0e9004a 0x11b4237842706d6 0x1992026c04d002e 0x1b442628acd03e6) (w 0xa34302828f07c6 0x13423983db0736 0x6546a186cd0f8a 0xc3378029104a))) (q (q (w 0x20d400b80370ede 0xf346a14029847a 0xc3378029130a 0xafc001866f016e) (w 0x82a014c0370ede 0x2634419404d81de 0x1aac01b876f0052 0xc4406c4093848e)) (q (w 0xc3378727010e 0xa441984870566 0x1aac01b876f01de 0x16942d18131048e) (w 0x1340f388350126 0x1bdc07780291066 0x91c35580370ede 0x167468740038f16)))) (q (q (q (w 0xc2678834809b 0xa44198487051e 0x1552001c2470d56 0x62022c045008e) (w 0x19ba00cc0f7089a 0x370470840478482 0x24e6e4852c810f 0x79a016c02d0519)) (q (w 0x1bc22c401b8036 0x116022812480df 0xe1a06cc4390cdd 0xa440140f185ea) (w 0x3ce2ba82a68053 0x65c07bc20f0c5d 0x54e190818e827f 0x6c164418b9aae))) (q (q (w 0x6e132814301fa 0x6da09cc1390ea5 0x3f4037418b8316 0x20ac2b7883280df) (w 0x5bc0b680da831f 0x6560e388e282df 0x65e41d85671069 0xcca0e8c1d10a59)) (q (w 0xd6c149420b8fba 0x9066d4858a847b 0x34e06d834b01a5 0x36e0d281750329) (w 0x65603a84ab0411 0x494074807501b5 0x6540e542098192 0x21020cac1a50946))))) (q (q (q (q (w 0x72e3d5877503b6 0x1242040c0811735 0x36c20edc107182a 0x76c72c42478576) (w 0x5cc4f841db8fce 0x311c203811c84b7 0x1c444578be0823b 0x5d6074817484c3)) (q (w 0xd0c19e82590239 0xbd42a285f284db 0xa5c5dc427f8b3a 0x14ac0b5428385ee) (w 0xfc4104866e82d7 0x11cc17b84168413 0x11e417b81f8850b 0x6b46e4429388e6))) (q (q (w 0xa5620681f8835b 0xa4617882d90521 0x2060d2808101b5 0x36c415a8b2d08f9) (w 0x36e17a80ed041e 0x1e4c35f817f0ea1 0xa34239819e841f 0xa862418324852f)) (q (w 0x1f9c23c81db03f1 0xa8e09c866e83b7 0x49418880fb03cd 0xa7207dc205162e) (w 0x1d8a102c6bd1b32 0x239436042b3864e 0x83c3c142b989aa 0x65459e420f8f22)))) (q (q (q (w 0xb1e2d586d7025e 0x14b445b89c7117d 0x1314107817f058e 0x1e341f4895a8593) (w 0xb463bf87910f06 0x1b5c1f488f11081 0x16ac6868d091012 0xb2432b82d104a6)) (q (w 0xea400d42c9898a 0x1dda00dc8bd0e5a 0x4bc4cc81cb138e 0x83c0bf81471b32) (w 0x19ba0e5c2c9098a 0x14ec6e488c9016e 0x1f5205bc5050a6a 0x1df43e887b90382))) (q (q (w 0xb2628a81cc8383 0x3724164801b0a59 0x141429a80b703f2 0x2de12c866e8037) (w 0x342442083651b1e 0x14b428285ab1b92 0x195c1cb865705a2 0x72c0e084330036)) (q (w 0xb1c296401b898a 0x8a0e0c20f02fe 0x2acc12c824d011a 0x88c0ea402380c2) (w 0x19bc4f4808b1986 0x2e9442d86610046 0x11cc1f183eb122a 0x34346e4828f067e)))))) (q (q (q (q (q (w 0x14142d5884105ea 0x1862338c148047 0x53401f83ef0175 0x18c02a804f072a) (w 0xe8c0a68550809f 0x15633081f3122a 0x534358838910cd 0x2cb430d82e507ce)) (q (w 0x153c034800d04de 0x13c21084bd0456 0x89c11281a900aa 0x1d1c661885b0446) (w 0x65433789e90116 0x210417a80230996 0x343440e87331012 0x141455985ab1b92))) (q (q (w 0x16c5f0400d839a 0x3dc0cc40239296 0x14b200ec1b3003a 0x3600d81c1001a) (w 0x36006812b0fa1 0x14d429d837f1709 0xa5a006c505001a 0x341cb401b87d6)) (q (w 0x27a40458bac801b 0x4ac33787e71072 0xe5c00685050272 0xbd426b84a2801b) (w 0x1aac08381f8809f 0xaa415d847911c6 0x17c42b883190612 0x167428288c90a56)))) (q (q (q (w 0x1540ed830880ab 0x69429588bf0b3a 0x22dc2f885051192 0x22fa02acd870cde) (w 0x15445e82b1118a 0x3445b872d0a2a 0x351400e8414801b 0x30446e181330262)) (q (w 0x144c14380390412 0x88200ec7990e16 0x7e2006c00d0bee 0x19840848055854e) (w 0x16e00b850501c2 0x16e02d88ab0759 0x5c4f8810902e5 0x4ac02d406981c2))) (q (q (w 0xac4141405b801a 0x3de2d582f70372 0x232429580790f25 0x1e443c5828503be) (w 0xc5a03cc5050be2 0x4d421984c3004a 0xd84420804f0dae 0x77c12c81a5030a)) (q (w 0x38400b88330cc2 0x96282826d00f2 0x4260d283371c01 0x77c41a80fb036d) (w 0xaa415b81090cde 0x1a40fc80e1002e 0x2322095c50504da 0x1414136806902d6))))) (q (q (q (q (w 0x37c17780fa82d7 0x4ac0b5866f028e 0x9b403481f900f2 0x62206fc0250a0a) (w 0x42441080fb8552 0x1cda095c81103be 0x1c9c0ef810901f6 0x38400b812b01be)) (q (w 0x94282826d00f2 0x9409c8984804b 0x4041c040258a0a 0xdbc0b98c4501d2) (w 0x1dd43e8801713e2 0x8c411c868880f3 0x8ea06fc22303c6 0x15ec06f861900f6))) (q (q (w 0xab407e8733103a 0xbd408887750556 0x7e407e8d571082 0x1dd42b981df00f2) (w 0x9428287911066 0x1e4a03cc00d00b6 0xa1406fc0a7037a 0x3402d80250be2)) (q (w 0xa743b740fb80f2 0x4ae14e87668203 0xac43bb830f04fd 0x3ec07b81f9120e) (w 0x3403c805b004a 0x1bc3bb416b8a0a 0x5ac09584790312 0x1e407d80f703f2)))) (q (q (q (w 0x16c01285f10a0a 0x159c41c406f801a 0x1432e40799066 0xac408080058ace) (w 0x26140fc8aed00f2 0x1bc5e080b30502 0x5c282805b004a 0x15cc02a4025801a)) (q (w 0x1e5c282803900d2 0xf8c5ea405b8f4a 0x11cc178828d058a 0x366a037c2f70506) (w 0x11e408983e305be 0x141403781f902fa 0x1e743d58797001a 0x1be012875d123a))) (q (q (w 0xa0c622810505e1 0x1e648e87ab002e 0xe6c1fc8ddf07b9 0x3402d806e81ef) (w 0x3f4272400d804a 0x360068030804b 0xc7202dc0f903cd 0x55471b406f923e)) (q (w 0x19bc4f4874710b6 0x343442082f5032a 0x6ea07dc5ab0f22 0x1ccc07d88390272) (w 0x14142d58d0d103a 0x11b4210831a81f7 0x1254083850106e6 0x5545ff4101888e)))))))) (q (q (q (q (q (q (q (w 0x14b2082c1e7134e 0x51a07dc00d01f6 0xbd40808071046e 0x28a445f83710a92) (w 0x19bc0d284b712ae 0x195c45b85151b0e 0x1c6282800d01f6 0x1de43d285f70039)) (q (w 0x1b4200ec03100e2 0x5d4130407182aa 0x694084812705c2 0x1a455980e1002e) (w 0x319c2a48a2d0a0a 0x74006840304da 0x12bc564823e81f7 0x40600b83530736))) (q (q (w 0x141413680690125 0x91c41a4093803a 0x15cc12f878b1066 0x19bc08083590126) (w 0x141403480e101f6 0x9b46338549145a 0xe2049c01d001a 0x7e404987a50646)) (q (w 0x74282826d00d2 0x6b409c80a88127 0xc400e85050126 0x22dc03288bc803b) (w 0x19400e839680cb 0x512032c01d02fe 0x7c0a882f105b2 0x74455800d00ca)))) (q (q (q (w 0x7e00e806f0062 0x1e42032cbc1054d 0x28b423988ab01be 0xf041288c670a92) (w 0x1be00e800d003e 0x12540fc8bf70409 0x1bc13288ab0522 0x319c2a48a2d09ba)) (q (w 0x3400f83c104a2 0x5441484093803a 0x137403782650126 0x9446338549145a) (w 0x22ac00f83c1001a 0x22ac2b1406f803a 0x1e4a049c06f003a 0x1e443c5878d017a))) (q (q (w 0xac40fe40a980de 0x3f40548d57015a 0x1bc05981f90126 0x7c00e85051156) (w 0x159c287406f8062 0x8f41c840938f4e 0x28b40a8847305e2 0x1b0404980fd0a0a)) (q (w 0x7e407e82b911ca 0x19bc57688df00f2 0x5c0068505099a 0x1e943d58779003e) (w 0x74037891f0eba 0x2644296400d8062 0x9540c78252803b 0xbe006802e803f))))) (q (q (q (q (w 0x7ea037c57f0ed9 0x7e203cc66f1456 0x95400e409381e6 0x3412a80728153) (w 0x2b622d883280e7 0x7e006801f0151 0x1d646a1859f0cdd 0x5c403740b38a5a)) (q (w 0x1cc00f80b30a5a 0x7e00680a904aa 0x200c3c1845b1001 0x1e4200fc00d003e) (w 0x1be006882b015a 0x1d64056c40304fd 0x3403780a9005e 0xba00fc073003e))) (q (q (w 0x7e006801f12ea 0xba037c11303f1 0x36006801f193a 0xc200fc0990cdd) (w 0x5bc041400d801a 0x1ce07887e8805f 0xba04cc2430efd 0x22402d40a9845a)) (q (w 0x22616183bc80b7 0x2ce0f88497076d 0x52c1ed8c9108d9 0xf8c20940bd86ba) (w 0x2fcc05285a10066 0xd6c464866f15d2 0x29629c85050a42 0x343bf8505071e)))) (q (q (q (w 0x3860d5866e81bf 0x1e140708a1104b1 0x12c27140e18e0e 0x8c5f0806100ae) (w 0x19bc0d282591296 0x141407080751c7e 0x37c04c878d0efe 0x152025c03100aa)) (q (w 0x2f202bc00d014a 0x88c0b281670532 0x2324337809988fa 0x1fa417a850517e6) (w 0x15c02a82bd0a72 0xba02bc04b001a 0x22c116894d1042 0x130c03a8022814b))) (q (q (w 0x1b4c09b843310d2 0x19745cd804f01d2 0x14fc28980491256 0x8c485404f834a) (w 0x37340b180751296 0x9641ad8061009e 0x3428281a51456 0x13e0d484548047)) (q (w 0x36a030c0610a51 0x1ab441180db81d6 0x24ac027804107fe 0x1414289872b102a) (w 0x8c337808b001a 0x19bc052804b00ae 0x8e02b804b0046 0x1ab402080db1b85)))))) (q (q (q (q (q (w 0x1cac40a883b009e 0x19bc28680a50a0a 0x362027c5051192 0xcf4007801304b2) (w 0x141402780230012 0x15402b804b001a 0x1ec403987e28047 0xc402580570046)) (q (w 0x12e1f987888047 0x2e1c126804303d5 0x127a021c6810c86 0x5a2027c421091a) (w 0x10e02780430142 0x3202bc4971761 0x93456340438086 0xd9c02140738a9e))) (q (q (w 0xf4c0258a2b07fe 0x10e006802300ae 0x2e045cd81c30175 0x18c231805c8143) (w 0xec408582c30302 0x7ac65580a11aca 0x88c2a7806d1ad6 0x1d1c66184330d02)) (q (w 0x16cc72181d7065a 0x15c027822b07a6 0x10c296866f0116 0x2fc011804b001a) (w 0x29f400340438046 0x130c231827903ba 0xe7c25d8dfd043a 0x23409b804f0456)))) (q (q (q (w 0x1aa415a8146800f 0x125c17f82110466 0x138c003c00706ee 0x44434082231b9a) (w 0x20b417a832d0db6 0x190c6a08723101a 0x1761e985b31456 0x1b3c2628223000d)) (q (w 0xbd447884e30222 0x17403f8681105a 0x12c0068a2b0c86 0x16cc391880d07a6) (w 0x10c0118d4107d2 0x12e04580a8800f 0x350440680070cde 0x14b401180430b66))) (q (q (w 0x10e16581e6800f 0x1e0118007017d 0x3a432d83790549 0x1dfa02ec1e704d2) (w 0x8c00387df06ce 0x1c1f987c0800f 0x150c12040078046 0x1c01840238866)) (q (w 0x18e29c874c800f 0x208c0b380e90179 0x200c0eb8cc30446 0x34031866f0276) (w 0x18e00387b90f06 0x18c40280f11015 0x15400387b90f06 0x18c1b3880080c7))))) (q (q (q (q (w 0x18e01880070f06 0x1dda036c0c30eb5 0x30c043c1b9010e 0x14b2036c06d001a) (w 0x18c03680a19aa6 0x36c45b4833080db 0x1dc43b7855905ea 0x1b43ad81b90eee)) (q (w 0x1b6061800d00c6 0x5b409f40a58062 0x5240428131036a 0x4140f380c91aae) (w 0x16c132851308ca 0x3240ab8c0880b7 0x57c339408588ca 0x1fe3bf81e700fe))) (q (q (w 0x2a63b183c70eb5 0x1194042805b00fd 0xdc05480310b6e 0x1fe0ac869680b7) (w 0xfac29c8b410ce1 0xdc3b183e3196a 0x1adc0a78690810b 0x11bc21081d88153)) (q (w 0xdc1cb40bb88da 0x9240cf867081b3 0xdc51f851f11aa 0x36c209866e81b7) (w 0xd4c1ad84270e0a 0x2de405d846f08da 0x21401b87630ec2 0x64474827481b7)))) (q (q (q (w 0xa3423a8477089a 0x3a406d81f9067e 0x6e438187690ec6 0x16c3b380d9010a) (w 0x50200cc1c9006e 0x3140f984bf0766 0x115c21981bf0e0a 0x2cd427286bd045e)) (q (w 0x1d6c3b0850504ae 0x10dc01b81b91af2 0x3640dc876301b6 0x72401b805b0ece) (w 0x1fc33840858032 0x16d4016835108f6 0x1d9c00c808503f2 0xdc0e4876300b6))) (q (q (w 0x5e412d40198062 0x16e1bd803a805b 0x152a03fc21505f1 0x6e417b81f90b6a) (w 0xc406180370032 0x21622286bc8033 0x111409e814f0d79 0x1462062c03703ce)) (q (w 0x2f040ef824b061e 0x31403a80370ede 0x7e400c80370eea 0x66a037c06f018b) (w 0x98c0ef40d98322 0x6400b85f10006 0x7e4062806f00ea 0x64c2be858c80df))))))) (q (q (q (q (q (q (w 0xdc21e876702ba 0x36e01d898a818b 0x1bc0fc81130189 0x1c408140df8032) (w 0x17c4472826303be 0x36c06280fd002e 0x1bc0fc80750032 0xcba037c03101be)) (q (w 0x44c03a8be104e6 0xdc3ad801708f2 0x1e2c0ef82810496 0xb5c34c40718032) (w 0x100c517815d0322 0x77c12580710f06 0x1d6c00c878b0502 0x1bc3c881f9006e))) (q (q (w 0x311448c802c80df 0x16c197402d802e 0x11cc0f3807505da 0xdbc01680e905ee) (w 0x2ee41b681c50056 0xbdc282809f13e2 0xae00c803700de 0x44c03a81d3043d)) (q (w 0x3f412582650be2 0xdc45e8d870cde 0xac00c85150cae 0x16e1038148805b) (w 0x2ea016c02d03f1 0x53c363406f858a 0x3bc35087e91a0a 0x1c601b87630fce)))) (q (q (q (w 0x9942f8805b03cd 0xc403880370ec6 0x16e00c802b0cde 0x207c350814f1811) (w 0xc4038805b007a 0xac3f380370ec6 0x1c5c0208000807b 0x11b41d2842704ea)) (q (w 0x3d407c806f16f2 0x1c543d887db01d2 0x53c604881e8083 0x3964241847f0082) (w 0x1d8c3f3803d08e6 0xac018802d006e 0x1062b88002807b 0xac020803d0efd))) (q (q (w 0x6340d8403d8032 0x1d8c3f387d902ba 0xb401e85f1006e 0xb600c802b0062) (w 0x57416c88e50435 0x15e433788bd0076 0xf401b802d0ae2 0xac28a80190056)) (q (w 0x2bb4002402b8032 0x644c285050052 0x2392002c0170056 0x55c072815d05b2) (w 0xdc00282811782 0x1600c86570032 0xdc28280c1077d 0xb615e83008053))))) (q (q (q (q (w 0xf601580290009 0xf400c8d870cdd 0x2ec05885648033 0x2eac1c7836f07b6) (w 0xd24282835d09e2 0x28c12584d905b6 0x1415e80370032 0x200a002c03d0056)) (q (w 0x2ac3b640038006 0x144ba80a08033 0x10bc20f402b806e 0x1aa201ec5990b2a) (w 0xf4281897d029e 0x3bc05482890ca2 0xdc71980fd01f2 0x4c40978265000a))) (q (q (w 0x99c6698148807b 0xdc719824b007a 0xc01ec265000a 0xa8419f40418056) (w 0x441589f3051a 0x1dc122814f07c6 0x1c8c34086a90a32 0x94c2b78759101a)) (q (w 0x3bc0fc812500ea 0x207c07e80f501f2 0xac12580030082 0x6400280371c66) (w 0xc40018005006e 0x1d6420385188003 0xf4092807504a6 0x1401b8e330496)))) (q (q (q (w 0x6600280370032 0xf620380950a31 0xac00080190061 0x354c26640018006) (w 0xdc00180010cde 0x122c3374001800a 0xdc3b380030076 0x72000c0310002)) (q (w 0x400280370196 0x1d6c00cc4650003 0x55c000401d806e 0x40af82128077) (w 0x85c1ab403b8076 0x92c5178db90a32 0x42018005006e 0x1af453884448083))) (q (q (w 0x55c01d801d0032 0xac020866f02be 0x282000c001006e 0x140008759006e) (w 0x1602f86fc8003 0x1bd200cc427019d 0x4377401d8156 0xee576865c8057)) (q (w 0x227c2b38049002e 0x16dc2968505130a 0xc42db81ef0006 0x16e454852c8083) (w 0x1202fc2bf0002 0x10402f80290002 0x1be30286b4800b 0x1bc0a7800b0d1d)))))) (q (q (q (q (q (w 0x17c37f86fd0526 0x4001800503be 0xe020805f0052 0x4001894f0391) (w 0x150c24e40038056 0x100c4fb82770a02 0x415f807c800b 0xae0d3866e8017)) (q (w 0x19ba020c21f0cdd 0x7fc12e406f8496 0x2560d2866e80e3 0x19ba04bc0970cdd) (w 0x774337408d811a 0x28e0ff8984813f 0x19ba054c7110cdd 0x259c33740ab8626))) (q (q (w 0x30646a866e8163 0x19ba062cd0b0cdd 0x232433740cb9296 0x36e52c866e819f) (w 0x19ba06fc1ff09f9 0x7fc1df40e1896e 0x3ae517866e81cb 0x19ba077c36f0cdd)) (q (w 0x14c33740f1830e 0x3ce631866e80a7 0x19ba035c06b0cdd 0x71c337408f811e) (w 0x1ce039866e81eb 0x19ba07dc1ff0239 0x204337403d807a 0x406166866e8103)))) (q (q (q (w 0x19ba068c0d10cdd 0xec33741038212 0x416515866e8077 0xdc00180010dc1) (w 0x4260c884608007 0xb5c1d883030dd9 0x318434788f7145a 0x14ec0ae8191199e)) (q (w 0x1bc2c4858b01d6 0x1bdc4a785730806 0xc00080371152 0x437e800b0392) (w 0x17c014894e80df 0x724000800b00de 0x2c08787c48017 0x437080030392))) (q (q (w 0xe0e88001806e 0x67a005c2af0855 0x363c37f402987da 0xa60148674806f) (w 0x8aa01ec2290079 0x13e1ed8bb1009e 0x1b8a02fc153036d 0x1be000877900da)) (q (w 0x103a00ec01d0ded 0x126c00c40eb8b6e 0x42e36d86808033 0xee02480170075) (w 0xcec4a387b5023d 0x43e28286570b6e 0x62a089c3c30f4d 0x6bc01d85671022))))) (q (q (q (q (w 0x1414143810f0286 0x9940cb865701d6 0x406181130502 0x3ae051852c8187) (w 0x30e01885b70186 0x112087cdb10dfd 0x36c460f404580ee 0x1de4c88001193a)) (q (w 0x17e6a1881100bd 0x6da03dc07b0c31 0xa2c03d41138462 0x3e41888a7880f7) (w 0x44c30c807b0292 0x15bc391880d0d02 0xab4155826500be 0x1d6401e80771152))) (q (q (w 0x307c64e8d431322 0x30c14380010392 0x11c5cf403d857e 0x131c553839c808f) (w 0xf601e803080bf 0x2f203bc39b07b9 0x124c0b383f70242 0x265c06b816509a6)) (q (w 0x1b9203dc5390af6 0x13205ec001001a 0x1e440538783050a 0xf414385150f26) (w 0x13600081c90be2 0xa1c37f809d1b61 0x13405e8001001a 0x3437f404d8062)))) (q (q (q (w 0x34371409d8002 0x2b44a740a78002 0x29c04e86fd0dca 0x134000800d0392) (w 0x2fca026c0310186 0x3f428282650212 0xa1c01681430dca 0x29e01584ee813b)) (q (w 0x43bc809d0061 0x27601e80c3009a 0x2cbc056c425191d 0x236c38480f7073a) (w 0xa1c0168143002e 0x1c040f885390a42 0x15ec02689970a0a 0x2f6371803d0186))) (q (q (w 0x35e28280d917e5 0xf72056c0ad098d 0x14e45488b7d10ee 0x190409a80ac81b3) (w 0x17c405e80d7002e 0x29c01681430392 0x1c040f885390a42 0x2fcc06c857b132e)) (q (w 0x30c01e804d0a0a 0x133c13d40a7850e 0x30c3c987830d7e 0x40bf804d007a) (w 0x1bfc01286d8817b 0x10d470840259016 0x2fdc0a3868d0552 0xc2a06bc57b132e))))))))) (q (q (q (q (q (q (q (w 0x35c37786b5099e 0x5fc05e80250016 0x2fcc06c83f9014e 0xb40a180010a0a) (w 0xa1c01e80c3009a 0x23a005c031013a 0x80a012c49b029a 0xb54047865f0156)) (q (w 0x233424d8019004a 0x2fcc1c7802b1bf2 0x15ec4cb8505019a 0x30c01e804d0a72) (w 0x145400085f7129e 0xc2c26780310392 0x22fc2fb872d0a2a 0xf406180010016))) (q (q (w 0x392005c04d0392 0xa1c00580198a0a 0x2e01e80c3009a 0x7242f88a3308b9) (w 0x129c239802d0286 0x23dc1ad838d0a02 0x2c201853916fa 0x13401e80c3050e)) (q (w 0x124c078807a804b 0x946c38505071e 0xf40e4804d0016 0x2e00082870186) (w 0x1b82012c255081d 0x3400585050546 0x42a015c0250002 0x12341ed839b03ee)))) (q (q (q (w 0x8400b80b1122a 0x1e8c3c4882d0f82 0x804085403d8002 0x1e243d1882d007a) (w 0x103c6a0897b0b66 0xc40c1802b0002 0xbdc0328142807b 0x136005803d0372)) (q (w 0x27c58180b900d5 0x25406581ed0082 0x159c4ca86aa8083 0x40c167803b0a5a) (w 0x10403a809700fa 0x14144f881f90b6a 0x8404a803912ae 0xc4015803d009a))) (q (q (w 0xc4005854c8057 0x21c00686e08077 0x4015875d0eb6 0xf6018803b0016) (w 0x15c1ed84230455 0x73c06e81288083 0xb0407f8d310b52 0x1361678435159e)) (q (w 0x76000800d0039 0x101c026c04d02d1 0x4020893d07be 0x7400b80b1144a) (w 0x19601e801f0056 0xac03283f900ed 0x5cc0288b9a80cb 0xf400b801f018a))))) (q (q (q (q (w 0x1114346406b80ea 0x136000804c80ef 0x17c02380890021 0x1ac026835307f2) (w 0x40400f80650402 0x4601e802b003a 0xaa4239805d06e5 0x1d41468045046a)) (q (w 0x6dc6dd850307c6 0x32dc57b801505ea 0x1ba44c982150236 0x1f543dc87c50f82) (w 0x4c38787970efa 0x15ec1e080010022 0x7400b85c1003e 0x12008c03d0056))) (q (q (w 0xf0400e801104a2 0x389c02d40118056 0xc200ac001001a 0x14c10640118022) (w 0x1bf404a80390056 0x2dc1ea8001001a 0x40c1548011007a 0x141400f895703da)) (q (w 0x76008803d012a 0x7406085830151 0x141406789f11452 0xf400880950056) (w 0x742828bf2803b 0xf400880950056 0x7608786e28023 0x4200fc00101c5)))) (q (q (q (w 0x164008402b825a 0x1bf40488001001a 0x1e9201ec001001a 0x11600880010792) (w 0x1d6c3ae8d8f0eed 0x4400587710002 0x4400c803a808f 0xa00cc047007a)) (q (w 0xe00087a30b66 0xba01dc17b0021 0xd9c3d1402f80ea 0xec2d98026808f) (w 0x8422a80110006 0xc400b8019007a 0x141403489228007 0x6402280010f2e))) (q (q (w 0x3ac00840278006 0x64403a80d28077 0x1c040fc89f100fe 0x28c01e85050b6a) (w 0xc013803b0022 0x5fc1fe40038062 0xcb401181f2804f 0xfe41cd83dd00ea)) (q (w 0x20b43d186430082 0xac2d9897b0f12 0x640108001002e 0xc00880fb007a) (w 0x88c01783dc8047 0x19cc2038d7116fa 0x1e2c3bc857307ae 0x4400087070f0a)))))) (q (q (q (q (q (w 0xf401680548057 0xd5413e82ea805f 0x4d405680331852 0x20d418584cf0da2) (w 0xbc2b989890f4a 0x14840b981f10056 0x14145f98ae90e02 0x8c29c8021002e)) (q (w 0x64001801101f6 0x5e0188001007a 0x4400b81170de9 0x1a5402c40218062) (w 0x5c0108031005a 0x5e0018011007a 0xc5411f80af00e1 0x9c45488b7d0a0a))) (q (q (w 0x100c07d80050a72 0xf400c8003002e 0x1b2001c0010022 0x43ae86e10566) (w 0x7e2002c0030016 0x3a4239835b08de 0x37c48d84130086 0x460887990dca)) (q (w 0x11a008c2190006 0x400186570072 0x5c00887a6802f 0xc32b806f0f3a) (w 0x7e2008c001000a 0x1bf410582a300f2 0xeac06d40178006 0x254082806108da)))) (q (q (q (w 0x68c06085d10d2a 0x16cc37a8095019e 0xbd4088822304d6 0x1bc28280170dfe) (w 0x18c37786f70dd2 0x400186570022 0x18c37c8037000a 0x4002806f0022)) (q (w 0x1601880030cae 0xba2008c001004d 0x108451f401790e6 0x662498a8704f2) (w 0xd444be81550d01 0xc3ef86f50192 0x64074841b000a 0x211c01281e10202))) (q (q (w 0x211c05f80050006 0xe1200cc0310006 0x43bc86e51822 0x203402540218006) (w 0x35046a386f50f46 0x211c000840f0b66 0x2b6200cc0190006 0x6401840238832)) (q (w 0x966c787d48033 0x5fa013c00303dd 0xae002800102aa 0x9c016c0910df9) (w 0x1bea017c001001a 0x102c56c40338b56 0xde5b180bb0a92 0x43456c840b097d))))) (q (q (q (q (w 0x2cd40ad80370a92 0x16d40fc850501de 0xbc01380030372 0xc400580050032) (w 0x1af4097871b0ce2 0x1d6c0bb87630dc2 0xde00280030016 0x6401c802b070d)) (q (w 0x26c068402b806e 0xe4001802b0102 0x124c0f48ca50552 0xbc01385b503f2) (w 0x6401b8095000a 0x32fc042402b8062 0x2c3ad81770dc2 0x55401040378006))) (q (q (w 0x140aa80108043 0x1401580210056 0x1b9401487988023 0x860fc80030002) (w 0x1c1c3c280830dc5 0x2ffc00088450be2 0x67c3f040298006 0xc1c6a286f70d06)) (q (w 0x84014816109aa 0x2ef4008884517fe 0x42da81f90926 0x9c2f880190006) (w 0x140158037005e 0x22c03b40118062 0x1d407a40219b5a 0x29340f48869194a)))) (q (q (q (w 0xc67d8b9b01d2 0x1be402480010f4e 0x2c0088771012a 0x5a014c019005e) (w 0x1400081551816 0xa40088e3b0f1a 0x9c2f880010536 0x4401481a10df2)) (q (w 0x9405b40058006 0x1d843cb877d0f92 0x640028343067a 0x3ca002c00b0002) (w 0x8a40d1809514ce 0x2c000800d0dc2 0xb42964011800a 0xc37580110af2))) (q (q (w 0xcc2964011802a 0x1bf400186eb0af2 0x340a68010802f 0x41c04040118002) (w 0x6600586e10006 0x1bbc012c3eb052a 0xc37586fd02a2 0x400680110cd6)) (q (w 0x743724011802a 0x1b9400881e50002 0x3400b8001001a 0x19c0d140118002) (w 0x19aa00ec0050452 0x1b8437e801d004a 0xbcc00186eb0016 0x1ad400a86e30dca))))))) (q (q (q (q (q (w 0x76000800d0022 0x64488894f0a59 0xc00e86ef02b6 0x56000800d002a) (w 0x1b8c00a81e50951 0x3400886b50dca 0x3400b40118002 0x292008c0110002)) (q (w 0x1d6400ac0030002 0x2841ff80be802f 0x6600187590022 0xd4c01f808d00e5) (w 0x13c02b867511be 0x3843ce801b07a6 0x1e6400c85fb0202 0x43ae80050006))) (q (q (w 0xc404980110016 0x43d180030f32 0x128200bc003002e 0x2b846db401b8a86) (w 0x40b0804f0452 0x4424980050006 0x96001832a803b 0x74027840901cd)) (q (w 0x6400880050006 0x5e012897b002e 0xa2401a824f0f59 0xfc40ce80ed0266) (w 0x1c2c3bc8de701be 0x30443ce87990f3e 0x64000869b0006 0xc00b8de7002a)))) (q (q (q (w 0x169c00d82dc803b 0x1400184210636 0x4b400b401b8926 0x6c0fa8022804b) (w 0x43d184930006 0x4401280310b66 0xa7a00dc01d002e 0x31a011c0030002)) (q (w 0x846d680d502aa 0x55433c40218116 0x1c543ed8a1307ae 0xc01180b50042) (w 0x5c0018de7003a 0x5e00d81f90032 0x5c37a852700b6 0xc28a806e802f))) (q (q (w 0x401c875c8033 0x1414067401b8016 0x6400d8087003b 0x6600285390016) (w 0x141400f811517e5 0x140008c1112aa 0xc00880170032 0x7c6c38014803f)) (q (w 0x5c00880030032 0x21c3ad40158062 0x7400d80050016 0x2a1a00cc0050a72) (w 0x2b645398b7500a2 0x5400c80b30926 0x560028011002e 0xc00a8505071d))))) (q (q (q (w 0xc400280170022 0x141404c8bf2802b 0x14b434a86ff05ea 0x5c00280190af2) (w 0x1b8c00586e10022 0x5437580010dca 0x4600a86fb0006 0x1d8400180070dd1)) (q (w 0x1ee400087970016 0x46c09140078022 0x241a180b70f82 0x1d84009800f067a) (w 0x4400187b10016 0x2c2bc80068017 0x1e00880030f62 0x15d400381190a59))) (q (w 0x2400187b10f82 0xe008800f0026 0xc15e800d0dd1 0x80050022) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h79 h80 h95 h109 h125 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2400953 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4135,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1130,Z2044,(R u63 Z3266 63)⟩,⟨Z310,(R u82 Z1332 82),Z2236,Z3912⟩,⟨Z542,Z1538,(R (R Z2482 u111 111) u128 128),Z3982⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),Z2901,(R Z4054 u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4151 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1181 u95 95) u119 119),(R u109 Z2091 109),Z3412⟩,⟨Z353,(R (R Z1390 u95 95) u123 123),Z2265,Z3928⟩,⟨(R u80 Z597 80),Z1617,(R (R Z2641 u119 119) u123 123),Z4003⟩,⟨Z952,(R u109 Z1893 109),Z2972,Z4072⟩⟩,⟨⟨⟨Z194,(R Z4167 u126 126),Z194,Z194⟩,Z1212,(R u98 Z2161 98),Z3637⟩,⟨(R u1 Z424 1),Z1423,(R u125 (R u109 Z2322 109) 125),Z3946⟩,⟨Z722,(R u98 (R u65 Z1694 65) 98),Z2682,Z4020⟩,⟨(R u82 Z998 82),Z1958,Z3071,Z4092⟩⟩,⟨⟨Z275,Z1234,Z2198,Z3857⟩,⟨Z497,Z1446,(R u63 Z2388 63),(R Z3964 u79 79)⟩,⟨(R u80 (R Z824 u79 79) 80),Z1778,Z2795,Z4037⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z2010 u111 111) u119 119),(R (R Z3198 u61 61) u190 190),(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4139,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1151 u151 151),Z2051,(R u63 Z3270 63)⟩,⟨Z318,Z1344,Z2247,Z3916⟩,⟨Z554,(R (R Z1551 u93 93) u126 126),(R u34 (R u18 Z2557 18) 34),(R Z3986 u93 93)⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),(R Z4059 u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4155 u121 121),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1188,(R Z2114 u121 121),Z3493⟩,⟨(R u80 Z384 80),Z1394,Z2269,Z3934⟩,⟨Z615,(R (R Z1631 u16 16) u160 160),(R (R Z2646 u119 119) u123 123),(R Z4008 u117 117)⟩,⟨Z963,(R u34 Z1916 34),(R (R Z3016 u121 121) u126 126),(R Z4076 u121 121)⟩⟩,⟨⟨(R u1 Z213 1),Z1216,Z2172,Z3665⟩,⟨(R u65 Z443 65),Z1427,Z2342,Z3950⟩,⟨(R (R Z748 u16 16) u143 143),(R u98 Z1731 98),Z2696,Z4025⟩,⟨(R u82 Z1009 82),(R Z1979 u167 167),(R Z3092 u188 188),Z4096⟩⟩,⟨⟨Z283,(R (R Z1283 u93 93) u121 121),(R (R Z2217 u111 111) u123 123),Z3896⟩,⟨Z512,(R (R Z1471 u61 61) u157 157),(R u63 Z2401 63),(R Z3968 u79 79)⟩,⟨(R u80 (R Z828 u79 79) 80),Z1789,(R u63 Z2811 63),Z4042⟩,⟨(R u82 Z1103 82),Z2019,(R u63 Z3233 63),(R Z4113 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4143 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1156,Z2055,(R u63 Z3274 63)⟩,⟨Z332,(R Z1364 u155 155),Z2254,Z3920⟩,⟨(R Z561 u79 79),(R u63 Z1563 63),(R u98 (R u82 Z2587 82) 98),Z3991⟩,⟨Z917,(R u98 Z1841 98),Z2927,(R Z4063 u93 93)⟩⟩,⟨⟨⟨Z139,(R (R Z4159 u117 117) u121 121),Z139,Z139⟩,Z1196,(R u98 Z2145 98),Z3506⟩,⟨(R u80 Z388 80),Z1401,Z2275,Z3938⟩,⟨Z630,(R (R Z1654 u95 95) u128 128),Z2654,(R Z4012 u121 121)⟩,⟨Z969,(R u98 Z1937 98),(R u63 Z3025 63),Z4080⟩⟩,⟨⟨(R u65 Z231 65),Z1223,Z2183,Z3706⟩,⟨(R u65 Z450 65),Z1432,(R u109 Z2356 109),(R Z3956 u117 117)⟩,⟨(R u80 Z816 80),(R u98 Z1737 98),(R (R Z2722 u61 61) u181 181),(R Z4029 u117 117)⟩,⟨Z1021,Z1985,Z3117,Z4100⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3901⟩,⟨Z519,Z1502,(R (R Z2458 u16 16) u176 176),(R Z3973 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1794,(R u63 Z2820 63),Z4046⟩,⟨(R u82 Z1113 82),Z2028,(R u63 Z3241 63),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4147 u121 121),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1176 u95 95),Z2060,Z3327⟩,⟨Z345,Z1375,Z2258,(R Z3924 u93 93)⟩,⟨Z574,(R u63 Z1571 63),(R Z2616 u179 179),Z3995⟩,⟨Z941,(R Z1874 u45 45),(R (R Z2938 u61 61) u185 185),Z4067⟩⟩,⟨⟨⟨Z184,Z4163,Z184,Z184⟩,Z1202,(R u98 Z2154 98),Z3602⟩,⟨(R u80 Z399 80),Z1411,(R u125 (R u109 Z2310 109) 125),Z3942⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 (R u1 Z1668 1) 34),Z2678,(R Z4016 u126 126)⟩,⟨(R u18 Z974 18),(R u98 Z1944 98),(R u63 Z3035 63),Z4086⟩⟩,⟨⟨(R u65 Z238 65),Z1227,(R Z2193 u171 171),Z3799⟩,⟨(R Z484 u2 2),Z1438,(R u109 Z2364 109),(R Z3960 u126 126)⟩,⟨(R u80 Z820 80),(R u98 (R Z1745 u66 66) 98),Z2755,(R Z4033 u126 126)⟩,⟨Z1043,(R (R Z2005 u111 111) u119 119),(R Z3121 u123 123),Z4105⟩⟩,⟨⟨Z303,(R u82 Z1322 82),Z2229,Z3906⟩,⟨Z529,Z1513,Z2472,(R Z3977 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R u63 Z2826 63),(R Z4050 u93 93)⟩,⟨(R u82 Z1120 82),Z2040,(R u63 Z3245 63),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4136 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1132,Z2045,(R u63 Z3267 63)⟩,⟨Z314,(R u82 Z1334 82),Z2240,(R Z3913 u117 117)⟩,⟨Z546,Z1540,Z2499,Z3983⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2904,(R Z4056 u93 93)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4152 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,Z2094,Z3488⟩,⟨(R (R Z377 u16 16) u136 136),(R Z1391 u123 123),Z2266,Z3929⟩,⟨(R u80 Z598 80),(R Z1628 u160 160),(R (R Z2642 u119 119) u123 123),Z4005⟩,⟨Z960,(R Z1901 u117 117),Z2977,Z4073⟩⟩,⟨⟨(R u1 Z207 1),Z1213,(R u98 Z2163 98),Z3639⟩,⟨(R u1 Z426 1),Z1424,(R (R u109 Z2324 109) u111 111),Z3947⟩,⟨Z737,(R u98 (R u65 Z1695 65) 98),Z2690,Z4021⟩,⟨(R u82 Z999 82),Z1959,Z3075,(R Z4093 u117 117)⟩⟩,⟨⟨Z276,Z1235,Z2200,Z3866⟩,⟨Z501,Z1455,(R u63 Z2390 63),(R (R Z3965 u79 79) u93 93)⟩,⟨(R u80 (R Z825 u79 79) 80),Z1779,(R (R Z2801 u117 117) u126 126),Z4038⟩,⟨Z1076,Z2011,(R (R Z3199 u61 61) u190 190),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4140 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1153 u151 151),Z2052,(R u63 Z3271 63)⟩,⟨Z320,Z1349,Z2250,(R Z3917 u126 126)⟩,⟨Z558,(R u63 Z1557 63),(R u98 (R u82 Z2577 82) 98),Z3987⟩,⟨(R u82 Z912 82),(R u98 Z1838 98),(R (R Z2910 u119 119) u128 128),(R (R Z4060 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,Z2117,Z3495⟩,⟨Z385,Z1395,Z2270,(R Z3935 u117 117)⟩,⟨Z618,(R u80 Z1644 80),Z2647,Z4009⟩,⟨Z964,(R u34 Z1922 34),(R u63 Z3019 63),Z4077⟩⟩,⟨⟨(R u65 Z221 65),Z1217,Z2175,Z3670⟩,⟨(R u65 Z446 65),Z1428,Z2343,Z3952⟩,⟨(R (R Z749 u16 16) u143 143),(R u98 Z1732 98),Z2697,Z4026⟩,⟨(R u82 Z1010 82),(R Z1982 u167 167),(R Z3093 u188 188),(R Z4097 u121 121)⟩⟩,⟨⟨Z287,(R (R Z1286 u93 93) u121 121),(R Z2218 u111 111),(R Z3897 u79 79)⟩,⟨Z513,(R (R Z1473 u61 61) u157 157),(R u63 Z2402 63),(R Z3969 u79 79)⟩,⟨Z830,Z1790,(R u63 Z2814 63),Z4043⟩,⟨(R u82 Z1107 82),Z2020,(R u63 Z3234 63),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4144 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,Z2056,Z3317⟩,⟨Z333,(R Z1366 u155 155),Z2255,Z3921⟩,⟨(R Z563 u79 79),(R u63 Z1566 63),Z2594,Z3992⟩,⟨Z924,Z1850,(R (R Z2933 u61 61) u185 185),(R (R Z4064 u93 93) u126 126)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4160 u117 117),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1197,(R u98 Z2148 98),Z3521⟩,⟨(R u80 Z393 80),Z1404,(R u109 Z2307 109),(R Z3939 u126 126)⟩,⟨Z632,Z1659,Z2655,Z4013⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),(R u63 Z3029 63),Z4081⟩⟩,⟨⟨(R u65 Z232 65),Z1224,Z2190,Z3729⟩,⟨(R u65 Z452 65),Z1433,(R u109 Z2357 109),Z3957⟩,⟨(R u80 Z817 80),(R u98 Z1739 98),(R (R Z2724 u61 61) u181 181),Z4030⟩,⟨Z1023,Z1988,(R (R Z3118 u123 123) u128 128),(R Z4101 u126 126)⟩⟩,⟨⟨(R Z299 u66 66),(R u18 Z1299 18),Z2223,(R Z3902 u93 93)⟩,⟨Z522,Z1503,(R (R Z2459 u16 16) u176 176),(R Z3974 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1795,(R u63 Z2821 63),(R Z4047 u121 121)⟩,⟨(R u82 Z1114 82),Z2029,(R u63 Z3242 63),(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4148 u121 121),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1177 u95 95) u119 119),Z2063,Z3328⟩,⟨(R Z347 u79 79),Z1381,Z2259,Z3925⟩,⟨(R (R Z587 u16 16) u140 140),(R u63 Z1572 63),(R Z2619 u179 179),Z3996⟩,⟨Z948,(R u109 Z1880 109),Z2965,Z4068⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4164 u126 126),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1205,(R u98 Z2157 98),Z3613⟩,⟨Z402,Z1413,(R u125 (R u109 Z2312 109) 125),Z3943⟩,⟨(R (R Z694 u16 16) u142 142),(R u34 (R u1 Z1669 1) 34),Z2679,Z4017⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),(R u63 Z3036 63),Z4089⟩⟩,⟨⟨(R u65 Z239 65),Z1228,(R Z2194 u171 171),Z3800⟩,⟨Z486,Z1439,Z2368,(R Z3961 u79 79)⟩,⟨(R u80 Z821 80),Z1746,Z2756,(R Z4034 u93 93)⟩,⟨Z1046,(R Z2006 u111 111),(R (R Z3122 u123 123) u128 128),Z4106⟩⟩,⟨⟨Z305,(R u82 Z1323 82),Z2230,Z3907⟩,⟨Z530,Z1515,(R u80 Z2474 80),(R (R Z3978 u79 79) u121 121)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2859,(R Z4051 u93 93)⟩,⟨(R u82 Z1121 82),Z2041,(R u63 Z3246 63),(R Z4123 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4137,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1139,Z2046,(R u63 Z3268 63)⟩,⟨Z315,Z1337,Z2241,Z3914⟩,⟨Z547,(R (R Z1549 u93 93) u126 126),(R (R Z2539 u117 117) u121 121),Z3984⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4153 u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1184,(R u109 Z2097 109),Z3489⟩,⟨(R (R Z378 u16 16) u136 136),(R (R Z1392 u95 95) u123 123),Z2267,Z3931⟩,⟨(R u80 Z608 80),(R (R Z1629 u16 16) u160 160),(R Z2643 u119 119),Z4006⟩,⟨Z961,Z1905,Z2978,(R Z4074 u117 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1214,Z2166,Z3641⟩,⟨(R u65 Z434 65),Z1425,Z2329,Z3948⟩,⟨(R (R Z745 u16 16) u143 143),(R u34 (R Z1729 u2 2) 34),Z2691,Z4022⟩,⟨(R u82 Z1000 82),Z1965,Z3081,(R Z4094 u117 117)⟩⟩,⟨⟨Z277,Z1248,Z2205,Z3868⟩,⟨Z504,(R (R Z1469 u61 61) u157 157),(R u63 Z2392 63),(R Z3966 u79 79)⟩,⟨(R u80 (R Z826 u79 79) 80),Z1780,(R (R Z2804 u117 117) u126 126),Z4039⟩,⟨(R u18 Z1077 18),Z2013,(R (R Z3200 u61 61) u190 190),(R Z4111 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4141,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1154 u151 151),Z2053,(R u63 Z3272 63)⟩,⟨Z329,Z1351,Z2252,Z3918⟩,⟨(R Z559 u79 79),(R u63 Z1560 63),(R u98 (R u82 Z2583 82) 98),Z3988⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),(R Z2911 u128 128),(R Z4061 u93 93)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4157 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1191,(R u34 Z2122 34),Z3496⟩,⟨Z386,Z1399,Z2271,Z3936⟩,⟨Z620,(R u80 Z1646 80),Z2652,Z4010⟩,⟨Z966,(R u98 Z1932 98),(R u63 Z3023 63),(R Z4078 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z1218,Z2179,Z3697⟩,⟨(R u65 Z447 65),Z1429,Z2344,Z3954⟩,⟨(R u80 Z814 80),(R u98 Z1735 98),Z2699,Z4027⟩,⟨(R u82 Z1011 82),(R Z1983 u167 167),(R Z3094 u188 188),(R Z4098 u121 121)⟩⟩,⟨⟨Z288,(R (R Z1287 u93 93) u121 121),(R (R Z2219 u111 111) u123 123),Z3899⟩,⟨Z517,Z1500,Z2435,(R Z3970 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1791,(R u63 Z2815 63),Z4044⟩,⟨(R u82 Z1108 82),Z2021,(R u63 Z3235 63),Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4145,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1161,Z2057,Z3318⟩,⟨Z336,(R Z1367 u155 155),Z2256,Z3922⟩,⟨(R Z564 u79 79),(R u63 Z1568 63),Z2614,Z3993⟩,⟨Z935,Z1852,(R (R Z2934 u61 61) u185 185),Z4065⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z4161 u117 117) u126 126),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1199,(R u98 Z2151 98),Z3546⟩,⟨Z395,Z1406,(R u125 (R u109 Z2308 109) 125),(R Z3940 u79 79)⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1663 1) 34),Z2670,Z4014⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),(R u63 Z3030 63),Z4082⟩⟩,⟨⟨(R u65 Z233 65),Z1225,(R Z2191 u171 171),Z3756⟩,⟨Z455,Z1436,(R u109 Z2359 109),(R Z3958 u121 121)⟩,⟨(R u80 Z818 80),(R u98 Z1740 98),(R (R Z2726 u61 61) u181 181),(R Z4031 u121 121)⟩,⟨Z1032,Z1991,(R (R Z3119 u123 123) u128 128),(R Z4102 u126 126)⟩⟩,⟨⟨Z300,(R u82 Z1316 82),Z2224,Z3903⟩,⟨Z524,Z1504,(R (R Z2460 u16 16) u176 176),(R Z3975 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1796,(R u63 Z2823 63),Z4048⟩,⟨(R u82 Z1115 82),Z2031,(R u63 Z3243 63),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4149,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1179 u95 95) u119 119),Z2064,Z3351⟩,⟨(R Z348 u79 79),(R Z1388 u95 95),Z2261,Z3926⟩,⟨(R (R Z588 u16 16) u140 140),(R u63 Z1573 63),(R Z2620 u179 179),Z3999⟩,⟨Z950,Z1882,Z2966,Z4070⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4165 u121 121),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1210,(R u98 Z2158 98),Z3632⟩,⟨(R u1 Z411 1),Z1418,(R u125 (R u109 Z2319 109) 125),Z3944⟩,⟨(R u80 Z699 80),(R u98 (R u65 Z1689 65) 98),Z2680,(R Z4018 u93 93)⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),(R u63 Z3037 63),Z4090⟩⟩,⟨⟨Z244,Z1229,(R Z2195 u171 171),Z3823⟩,⟨Z489,Z1441,Z2370,(R Z3962 u79 79)⟩,⟨(R u80 Z822 80),Z1763,Z2757,Z4035⟩,⟨Z1052,(R (R Z2008 u111 111) u119 119),Z3194,Z4107⟩⟩,⟨⟨Z308,(R u82 Z1325 82),Z2233,Z3909⟩,⟨Z531,Z1516,(R u80 Z2476 80),(R Z3979 u79 79)⟩,⟨(R u82 Z901 82),(R u34 Z1814 34),Z2897,(R Z4052 u93 93)⟩,⟨Z1126,Z2042,(R (R u63 (R Z3247 u61 61) 63) u191 191),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4138 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1148,Z2047,(R u63 Z3269 63)⟩,⟨Z317,Z1341,Z2242,(R Z3915 u121 121)⟩,⟨Z548,(R (R Z1550 u93 93) u126 126),(R u34 (R u18 Z2551 18) 34),(R Z3985 u93 93)⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128),(R Z4058 u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,(R u109 Z2103 109),Z3491⟩,⟨(R u80 Z381 80),(R (R Z1393 u95 95) u123 123),Z2268,Z3933⟩,⟨(R u80 Z610 80),(R (R Z1630 u16 16) u160 160),(R (R Z2645 u119 119) u123 123),(R Z4007 u117 117)⟩,⟨Z962,(R u34 Z1910 34),Z3007,Z4075⟩⟩,⟨⟨(R u1 Z212 1),Z1215,Z2170,Z3661⟩,⟨(R u65 Z440 65),Z1426,Z2341,Z3949⟩,⟨(R (R Z747 u16 16) u143 143),(R u98 Z1730 98),Z2693,Z4023⟩,⟨(R u82 Z1007 82),Z1968,Z3087,Z4095⟩⟩,⟨⟨Z282,Z1264,Z2211,Z3895⟩,⟨(R Z510 u66 66),(R (R Z1470 u61 61) u157 157),(R u63 Z2399 63),(R Z3967 u79 79)⟩,⟨(R u80 (R Z827 u79 79) 80),Z1781,(R u63 Z2808 63),Z4041⟩,⟨(R u18 Z1081 18),Z2016,(R (R Z3201 u61 61) u190 190),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4142,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1155 u151 151),Z2054,(R u63 Z3273 63)⟩,⟨Z330,(R Z1363 u155 155),Z2253,(R Z3919 u79 79)⟩,⟨(R Z560 u79 79),(R u63 Z1562 63),(R u98 (R u82 Z2586 82) 98),Z3990⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),Z2922,(R (R Z4062 u93 93) u121 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4158 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,(R u34 Z2125 34),Z3505⟩,⟨(R u80 Z387 80),Z1400,Z2273,(R Z3937 u121 121)⟩,⟨Z621,(R u80 Z1649 80),Z2653,(R Z4011 u121 121)⟩,⟨Z967,(R u98 Z1936 98),(R u63 Z3024 63),Z4079⟩⟩,⟨⟨(R u65 Z227 65),Z1222,Z2180,Z3703⟩,⟨(R u65 Z449 65),Z1430,Z2345,Z3955⟩,⟨(R u80 Z815 80),(R u98 Z1736 98),(R (R Z2721 u61 61) u181 181),Z4028⟩,⟨(R u82 Z1012 82),(R Z1984 u167 167),(R Z3096 u188 188),Z4099⟩⟩,⟨⟨Z289,Z1288,(R (R Z2221 u111 111) u123 123),Z3900⟩,⟨Z518,Z1501,(R Z2456 u176 176),(R Z3972 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1792,(R u63 Z2817 63),(R Z4045 u117 117)⟩,⟨(R u82 Z1109 82),Z2025,(R u63 Z3236 63),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4146,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1167,Z2059,Z3325⟩,⟨Z342,Z1370,Z2257,Z3923⟩,⟨Z565,(R u63 Z1569 63),(R Z2615 u179 179),Z3994⟩,⟨Z940,Z1855,(R (R Z2935 u61 61) u185 185),Z4066⟩⟩,⟨⟨⟨Z172,(R Z4162 u121 121),Z172,Z172⟩,Z1200,(R u98 Z2152 98),Z3582⟩,⟨(R u80 Z397 80),Z1407,(R u109 Z2309 109),Z3941⟩,⟨(R u109 Z653 109),(R u34 (R u1 Z1666 1) 34),Z2673,(R Z4015 u126 126)⟩,⟨(R u18 Z973 18),(R u98 Z1943 98),(R u63 Z3031 63),Z4085⟩⟩,⟨⟨(R u65 Z237 65),Z1226,(R Z2192 u171 171),Z3794⟩,⟨Z459,Z1437,(R u109 Z2362 109),Z3959⟩,⟨(R u80 Z819 80),(R u98 Z1742 98),Z2753,Z4032⟩,⟨Z1038,Z1997,(R (R Z3120 u123 123) u128 128),Z4103⟩⟩,⟨⟨Z302,(R u82 Z1319 82),Z2228,Z3905⟩,⟨Z525,Z1510,(R (R Z2461 u16 16) u176 176),(R (R Z3976 u79 79) u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,(R u63 Z2824 63),(R Z4049 u126 126)⟩,⟨(R u82 Z1119 82),Z2039,(R u63 Z3244 63),(R Z4121 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4150,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2086 u45 45),Z3357⟩,⟨(R Z352 u79 79),(R (R Z1389 u95 95) u123 123),Z2262,Z3927⟩,⟨(R u80 Z596 80),Z1606,Z2630,Z4000⟩,⟨Z951,(R u109 Z1887 109),Z2971,Z4071⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4166 u121 121) u126 126),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1211,(R u98 Z2160 98),Z3633⟩,⟨(R u1 Z417 1),Z1421,(R u125 (R u109 Z2321 109) 125),(R Z3945 u93 93)⟩,⟨(R u80 Z709 80),(R u98 (R u65 Z1692 65) 98),Z2681,Z4019⟩,⟨(R u82 Z997 82),Z1955,Z3042,Z4091⟩⟩,⟨⟨Z247,Z1231,(R Z2196 u171 171),Z3854⟩,⟨Z491,Z1444,(R Z2381 u126 126),(R Z3963 u79 79)⟩,⟨(R u80 Z823 80),Z1777,Z2761,Z4036⟩,⟨(R (R Z1071 u93 93) u117 117),(R (R Z2009 u111 111) u119 119),Z3197,Z4108⟩⟩,⟨⟨Z309,(R u82 Z1329 82),Z2235,Z3911⟩,⟨Z541,Z1525,(R u80 Z2479 80),(R (R Z3980 u79 79) u126 126)⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),Z2898,(R Z4053 u93 93)⟩,⟨Z1129,Z2043,(R u63 Z3265 63),Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
