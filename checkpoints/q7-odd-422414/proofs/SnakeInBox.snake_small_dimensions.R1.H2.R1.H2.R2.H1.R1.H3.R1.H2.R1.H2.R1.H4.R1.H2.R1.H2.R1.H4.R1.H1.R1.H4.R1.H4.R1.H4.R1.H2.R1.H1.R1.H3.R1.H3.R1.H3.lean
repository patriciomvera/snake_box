import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 136354877866086) (lf 548883) (lf 548883)) (lf 11745468587) (lf 16443416787) (lf 3506497)) (node (lf 1812127763) (lf 133602945179827) (lf 68725987057693) (lf 86871082516496)) (node (lf 12550643867) (lf 1531963) (lf 1925227) (lf 133051511095326)) (node (lf 123705863954585) (lf 117661570236615) (lf 745531) (lf 126456722931776))) (node (node (lf 1400973) (lf 15906250925) (lf 118761685926038) (lf 3293523)) (node (lf 47830836387863) (lf 12148170901) (lf 15101304993) (lf 85772107743256)) (node (lf 103914386137229) (lf 1548349) (lf 1974385) (lf 113261375242286)) (node (lf 352291) (lf 12175328519691929477186) (lf 3187075) (lf 1015875))) (node (node (lf 1171471) (lf 96768768655502) (lf 136903762043093) (lf 3359079)) (node (lf 117659959230615) (lf 100617327796375) (lf 1892455) (lf 136349643374616)) (node (lf 720663361889681550) (lf 851282596235411612) (lf 68727597867123) (lf 117659958689846)) (node (lf 56628540203047) (lf 15906611405) (lf 3244315) (lf 131955757547606))) (node (node (lf 113811198828687) (lf 132503030849705) (lf 121510733439179) (lf 3277173)) (node (lf 6789122479188201341064) (lf 106115288719541) (lf 66527500755017) (lf 10469998620)) (node (lf 18143888220177) (lf 614467) (lf 1693419988130136120) (lf 123157785346106)) (node (lf 7046832169) (lf 7584096333) (lf 3440943) (lf 131956428636256)))) (node (node (node (node (lf 2617368583) (lf 136355146301546) (lf 2617368583) (lf 2617368583)) (lf 12550791339) (lf 16443482325) (lf 3260741)) (node (lf 5570256915) (lf 133053122248883) (lf 121510733455517) (lf 105562780467216)) (node (lf 14698143899) (lf 3959840811) (lf 129207851638955) (lf 12482723875)) (node (lf 88521223381137) (lf 598087) (lf 8389500989) (lf 136352327729216))) (node (node (lf 1663119) (lf 8707709976289488486540) (lf 53332287348821) (lf 3473751)) (node (lf 47830836371475) (lf 16443187381) (lf 133606435250403) (lf 102264782405656)) (node (lf 8117288054694580748428) (lf 35738221977629) (lf 132506990739632) (lf 11677769774)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 3293443) (lf 13825253454))) (node (node (lf 25840603750407) (lf 35737416622121) (lf 123709622509721) (lf 3539303)) (node (lf 84628054252200188107210772) (lf 100617260679318) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 87421510402190) (lf 1441187618913452080) (lf 112434528969722038816768052) (lf 15369420854)) (node (lf 100617059377319) (lf 1504245711217672206) (lf 3473695) (lf 123159932829786))) (node (node (lf 82208726765350394861289480) (lf 106114751766673) (lf 120960977551514) (lf 3375481)) (node (lf 7969822190145161576584) (lf 106115288719513) (lf 108807751456828358694338600) (lf 102265185058846)) (node (lf 53328528777233) (lf 1679561) (lf 16712016089) (lf 128655343566906)) (node (lf 11342766217) (lf 120410953392339) (lf 3277107) (lf 15435874405)))) (node (node (node (node (lf 92919001391241) (lf 16107143280) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 1540279456911474758) (lf 3342667)) (node (lf 99516339658901) (lf 3825639475) (lf 1008927827197329612) (lf 123154966773776)) (node (lf 1286173) (lf 103916399648923) (lf 1062978719843958954) (lf 14630469667)) (node (lf 123705863938193) (lf 7047028745) (lf 2040049) (lf 14630469699))) (node (node (lf 909820593553129612) (lf 1360113478899417102) (lf 53332287348761) (lf 3375457)) (node (lf 47832447049751) (lf 1499191) (lf 827491) (lf 117657945423896)) (node (lf 1302559) (lf 68723839311901) (lf 134706483716307) (lf 131953073193006)) (node (lf 1482925) (lf 15772278987) (lf 3482023) (lf 131955220676686))) (node (node (lf 11745239183) (lf 62125695688721) (lf 123709622493337) (lf 3342697)) (node (lf 119307280507029) (lf 35737953558569) (lf 127008828350631) (lf 119857237147676)) (node (lf 35736342749213) (lf 12953559225) (lf 134706483601589) (lf 133053121708086)) (node (lf 100067236446375) (lf 113813011087502) (lf 3195173) (lf 128657491050586))) (node (node (lf 97316510998665) (lf 132504104607889) (lf 53332555817045) (lf 3187075)) (node (lf 32437673631771) (lf 136901614297241) (lf 136904835915977) (lf 117658348077086)) (node (lf 53330676293657) (lf 1876173) (lf 1024107) (lf 12483264570)) (node (lf 15637815465) (lf 119861130461395) (lf 3473719) (lf 16108003440)))) (node (node (node (lf 109962438246537) (lf 12684992683) (lf 119311441748119) (lf 3490127)) (node (lf 1237015) (lf 7852204085) (lf 1008927826794610844) (lf 131951059927056)) (node (lf 103914386186381) (lf 103366643826842) (lf 132507057873069) (lf 100067235512366)) (node (lf 123708011454609) (lf 15638143177) (lf 1974465) (lf 15704342595))) (node (node (lf 13758603405) (lf 96218744414351) (lf 53332287332377) (lf 3539297)) (node (lf 118209782161559) (lf 1396146124410372118) (lf 1876195) (lf 126454038577176)) (node (lf 1288047087694561294) (lf 103916399665309) (lf 134156727894194) (lf 102266795671606)) (node (lf 1368103) (lf 761933) (lf 3211529) (lf 119861129461846))) (node (node (lf 113811198713999) (lf 97318524526737) (lf 1794139) (lf 3457393)) (node (lf 101715094446217) (lf 66524279136281) (lf 127558852591782) (lf 128653330300956)) (node (lf 53328528793625) (lf 12953526433) (lf 2039929) (lf 12482797626)) (node (lf 126456052433063) (lf 7583948873) (lf 3309863) (lf 14630748250))) (node (node (lf 792721505079378060) (lf 8855301943827363070096) (lf 68725718605853) (lf 3416479)) (node (lf 10404369013426366930962) (lf 136902151184537) (lf 9150666052579048063144) (lf 15369224222)) (node (lf 106113677910173) (lf 118211393167559) (lf 942171) (lf 119859653066816)) (node (lf 8560118009301034123400) (lf 7852433491) (lf 3375425) (lf 1876092))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15436054630) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 129204361732267) (lf 14832836821) (lf 3522881)) (node (lf 3422740499) (lf 133603213615283) (lf 123709890978005) (lf 95667175669776)) (node (lf 14698127515) (lf 4094124083) (lf 130307900334283) (lf 136350046027806)) (node (lf 106113677910161) (lf 126457663258823) (lf 8389566573) (lf 128655746220096))) (node (node (lf 1663117) (lf 12684992653) (lf 118761685827734) (lf 3342675)) (node (lf 30238247673863) (lf 16443154611) (lf 123709823844512) (lf 86871619387416)) (node (lf 121506572181645) (lf 35738222026781) (lf 1657386792527921200) (lf 117659421818926)) (node (lf 417827) (lf 120410416455883) (lf 3195139) (lf 117661569302606))) (node (node (lf 25840603766799) (lf 96218677297294) (lf 119311441764505) (lf 3424615)) (node (lf 117659959279767) (lf 101167352135846) (lf 1612345848116297798) (lf 10201563160)) (node (lf 87971601793174) (lf 864795044384964764) (lf 68727597867093) (lf 119858981978166)) (node (lf 56628003266567) (lf 15906480269) (lf 3326235) (lf 133055269191766))) (node (node (lf 927837191354318991) (lf 106114751783057) (lf 121510733439131) (lf 3309941)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 66527500754985) (lf 10603487262)) (node (lf 35736342732825) (lf 680003) (lf 1693419987324829752) (lf 12483076154)) (node (lf 7046897705) (lf 7584096273) (lf 3457327) (lf 133055940280416)))) (node (node (node (node (lf 4764852231) (lf 15704490090) (lf 4764852231) (lf 4764852231)) (lf 129205167055019) (lf 14832803989) (lf 3293509)) (node (lf 5570453523) (lf 133053390684339) (lf 121510733389981) (lf 9664225296)) (node (lf 120409073901723) (lf 3959840795) (lf 129758144512202) (lf 12885426211)) (node (lf 106113677893785) (lf 7047028807) (lf 8389369917) (lf 12885917760))) (node (node (lf 1400987) (lf 1433647) (lf 66526426882133) (lf 3490135)) (node (lf 47832446984211) (lf 12685058197) (lf 128658297356515) (lf 105563317338136)) (node (lf 8117414157133615939732) (lf 68723839311925) (lf 1990771) (lf 15369355310)) (node (lf 1417385) (lf 14698520779) (lf 3326211) (lf 15369617486))) (node (node (lf 43432789794823) (lf 62125695688745) (lf 136903762043081) (lf 3178857)) (node (lf 84628054252200188107210760) (lf 1515577) (lf 128108608643271) (lf 102265050841116)) (node (lf 1318945) (lf 1441187618913452064) (lf 112434676543674628493180980) (lf 126456051843126)) (node (lf 127005338443943) (lf 13893189830) (lf 3490079) (lf 14630559834))) (node (node (lf 79724190736521) (lf 132503030833297) (lf 990912328639266970) (lf 3424633)) (node (lf 7969822190145161560200) (lf 136902151184567) (lf 108807751488355205353373736) (lf 105563719991326)) (node (lf 53330676293661) (lf 1745097) (lf 16712016057) (lf 131953878499386)) (node (lf 15637749927) (lf 133605092925651) (lf 3309875) (lf 15436914790)))) (node (node (node (node (lf 110511187435657) (lf 136355683172466) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 1540279456911474710) (lf 3359055)) (node (lf 117108525703317) (lf 4094074931) (lf 1008927827197329564) (lf 15369109520)) (node (lf 86322065875085) (lf 103916399583387) (lf 129207784521898) (lf 16107044899)) (node (lf 123708011454621) (lf 14564270279) (lf 2040033) (lf 15033172035))) (node (node (lf 10537279629) (lf 1360113478899384334) (lf 66526426882121) (lf 3440993)) (node (lf 47832446984199) (lf 1396146674501828646) (lf 860261) (lf 119856968712216)) (node (lf 17044242358287) (lf 106115557187765) (lf 134706483716275) (lf 133052584837166)) (node (lf 1876141) (lf 15772377291) (lf 3514795) (lf 133054732320846))) (node (node (lf 13892722831) (lf 62126769446953) (lf 123709622395033) (lf 3285391)) (node (lf 88520954929289) (lf 35737953558553) (lf 127558852821190) (lf 123155772080156)) (node (lf 53328528793629) (lf 12953559217) (lf 1117027414004498644) (lf 136351656640566)) (node (lf 1035927981531660455) (lf 6510207053) (lf 3260709) (lf 131956025983066))) (node (node (lf 6493974569610265067656) (lf 8855234388183685070992) (lf 53332555817037) (lf 3219847)) (node (lf 32437673615379) (lf 106115288703129) (lf 136904835915945) (lf 119857371365406)) (node (lf 53330676293649) (lf 125358554317000) (lf 1024091) (lf 12885450816)) (node (lf 12416524425) (lf 133055269994707) (lf 3506487) (lf 16242221170)))) (node (node (node (lf 109962438312073) (lf 11611234445) (lf 119311441649815) (lf 3539279)) (node (lf 17044108140563) (lf 7852236853) (lf 1843297) (lf 133050571571216)) (node (lf 121508719730843) (lf 103366643761306) (lf 1080994218402152620) (lf 102266258800686)) (node (lf 8265006124671624773784) (lf 14564270217) (lf 1843393) (lf 16107044931))) (node (node (lf 95118293082253) (lf 792729753094504590) (lf 53332287234073) (lf 3162467)) (node (lf 118209782210711) (lf 101717107957927) (lf 1908965) (lf 128653061865496)) (node (lf 1288046537603203086) (lf 103916399599773) (lf 134156727763122) (lf 105565330604086)) (node (lf 30239724216359) (lf 893005) (lf 3457297) (lf 123159664394326))) (node (node (lf 11745353871) (lf 132503030849709) (lf 6241869907) (lf 3482023)) (node (lf 119307280490633) (lf 35737953542169) (lf 127008761233574) (lf 131951865233436)) (node (lf 35736342749201) (lf 12953460897) (lf 66528306077785) (lf 113262180548666)) (node (lf 1384489) (lf 7584096335) (lf 3162411) (lf 15369764960))) (node (node (lf 792721505079378056) (lf 1466419) (lf 68725987057749) (lf 3383707)) (node (lf 10671595675) (lf 136901614182553) (lf 8855486620552901755048) (lf 126454441230366)) (node (lf 123705863954589) (lf 127007486189767) (lf 942139) (lf 123158187999296)) (node (lf 1400875) (lf 7852499029) (lf 3408193) (lf 128658296356966))))) (node (node (node (node (node (lf 1006706695) (lf 131957099724906) (lf 1006706695) (lf 1006706695)) (lf 12550774955) (lf 16443449557) (lf 3547567)) (node (lf 5570224147) (lf 133603213631667) (lf 123709890977997) (lf 100065222246416)) (node (lf 120409073885339) (lf 4094124075) (lf 130307900334251) (lf 10604216350)) (node (lf 123705863954577) (lf 126458200129735) (lf 8389566557) (lf 131954281152576))) (node (node (lf 1269903) (lf 15906349229) (lf 118211594469526) (lf 3359063)) (node (lf 47832447000599) (lf 12685090997) (lf 1859683) (lf 95667712540696)) (node (lf 121508719730837) (lf 68723839311931) (lf 16175177905) (lf 119858445107246)) (node (lf 811043) (lf 129206509478091) (lf 3227907) (lf 119860592590926))) (node (node (lf 43432789811215) (lf 1450033) (lf 123709622509769) (lf 3457383)) (node (lf 1253401) (lf 101167352135830) (lf 1612345848116297766) (lf 86871887822876)) (node (lf 87971601793166) (lf 1581121) (lf 68727597867061) (lf 123157516910646)) (node (lf 56628540137479) (lf 1062970472097464460) (lf 3359007) (lf 136353804124246))) (node (node (lf 2214731791) (lf 132504104607919) (lf 120960977617098) (lf 3342709)) (node (lf 7969822190145161576596) (lf 136901614297269) (lf 66528037642281) (lf 95668115193886)) (node (lf 53328528777241) (lf 811075) (lf 16712114409) (lf 15369453626)) (node (lf 11879653543) (lf 1728595) (lf 3506479) (lf 136354475212896)))) (node (node (node (node (lf 2617434119) (lf 133057014022256) (lf 2617434119) (lf 2617434119)) (lf 15772016811) (lf 16443416725) (lf 3342661)) (node (lf 29139004497941) (lf 133053390700723) (lf 123709890928797) (lf 113259361976336)) (node (lf 14698373275) (lf 3959775259) (lf 129758144512170) (lf 548899)) (node (lf 123705863938201) (lf 729161) (lf 68727329366077) (lf 13825065027))) (node (node (lf 1663131) (lf 26941189316623) (lf 53332287348809) (lf 3539287)) (node (lf 30238650327047) (lf 16443220149) (lf 133056343867619) (lf 10201096216)) (node (lf 8117414157133615939724) (lf 35738221912093) (lf 7852679219) (lf 126455514972206)) (node (lf 1482921) (lf 129207314800843) (lf 3350935) (lf 126457662455886))) (node (node (lf 43433863667727) (lf 35737416622097) (lf 119311441666201) (lf 3211625)) (node (lf 84122774184073) (lf 35737953558581) (lf 128108608643239) (lf 105563585773596)) (node (lf 18144022470681) (lf 1441187618913386528) (lf 136905641320661) (lf 128655075131446)) (node (lf 127005875314855) (lf 13893189774) (lf 3522847) (lf 15369715802))) (node (node (lf 97316511015053) (lf 106114751733905) (lf 120410617757850) (lf 3449251)) (node (lf 1269787) (lf 101717107875993) (lf 132506789404873) (lf 10603749406)) (node (lf 35736342700049) (lf 1876169) (lf 1121530463204868280) (lf 133053390143546)) (node (lf 12416589993) (lf 133605361361107) (lf 3359031) (lf 15705350250)))) (node (node (node (node (lf 110512261177481) (lf 16241361010) (lf 110512261177481) (lf 110512261177481)) (lf 3020251149) (lf 1540279456911376406) (lf 3440975)) (node (lf 116560313385109) (lf 7852171315) (lf 1008927827197264028) (lf 126453501706256)) (node (lf 103914386186389) (lf 102816351084699) (lf 1941613) (lf 16241279011)) (node (lf 106113677861009) (lf 15638012103) (lf 2040001) (lf 827459))) (node (node (lf 11611021453) (lf 1360112928808026126) (lf 66526426882073) (lf 3490145)) (node (lf 100615985504407) (lf 1396146674501828630) (lf 893029) (lf 123155503644696)) (node (lf 1288047087694594070) (lf 106115557187757) (lf 133605898215603) (lf 136351119769646)) (node (lf 1876149) (lf 1679437) (lf 3547567) (lf 136353267253326))) (node (node (lf 96217938927759) (lf 62126769446929) (lf 136903761928345) (lf 3375473)) (node (lf 101715094462601) (lf 66524816023607) (lf 127558852821158) (lf 10469810204)) (node (lf 18144022437905) (lf 12953559201) (lf 1103514964915290292) (lf 12214829110)) (node (lf 126455515512999) (lf 7583948877) (lf 3309861) (lf 133055537627226))) (node (node (lf 720655664502898824) (lf 8855301943827497320592) (lf 68725987057755) (lf 3375485)) (node (lf 50029859659795) (lf 136901614280857) (lf 136904835670185) (lf 123155906297886)) (node (lf 88521357631641) (lf 1630279) (lf 1024059) (lf 113262583201856)) (node (lf 15637881001) (lf 133055538430163) (lf 3522871) (lf 16644874360)))) (node (node (node (lf 1171597) (lf 15906218155) (lf 118211661586583) (lf 3162451)) (node (lf 30238247673875) (lf 12416622771) (lf 1585320401323098144) (lf 136349106503696)) (node (lf 121506840682645) (lf 846779546229620890) (lf 1067481769849749676) (lf 105564793733166)) (node (lf 8265006124671624773776) (lf 15638012041) (lf 136355549806784) (lf 16241279043))) (node (node (lf 112710479126669) (lf 96768768688294) (lf 66526963769369) (lf 3309923)) (node (lf 100066162573463) (lf 101717107957911) (lf 1941733) (lf 131951596797976)) (node (lf 88521357615255) (lf 106115557138589) (lf 133605831098546) (lf 12214362166)) (node (lf 56628003282983) (lf 14832738507) (lf 3424537) (lf 15369683030))) (node (node (lf 13892837519) (lf 106114751783081) (lf 6241869851) (lf 3539313)) (node (lf 119309428007061) (lf 66524816023605) (lf 1908841) (lf 133051376877596)) (node (lf 53328528793617) (lf 869298094524989600) (lf 1693419988130267224) (lf 117660227125306)) (node (lf 3825541159) (lf 6510206993) (lf 3244331) (lf 126458870415456))) (node (node (lf 792721505079361672) (lf 92487031319405306755432466) (lf 53332555767837) (lf 83572547584016)) (node (lf 102815008792731) (lf 9150449853405433594024) (lf 9150634525732254580904) (lf 128653464518686)) (node (lf 88521357598865) (lf 127008023060679) (lf 876635) (lf 12885729344)) (node (lf 10994736881380184383522) (lf 14564368595) (lf 3440961) (lf 131956831289446))))) (node (node (node (node (node (lf 1543626759) (lf 133056611369066) (lf 1543626759) (lf 1543626759)) (lf 129205167038635) (lf 14564368533) (lf 3178821)) (node (lf 3422773267) (lf 102266796671155) (lf 123709890977949) (lf 102264245534736)) (node (lf 12550660251) (lf 4094124059) (lf 130307900137643) (lf 11677319203)) (node (lf 123708011454623) (lf 1646665) (lf 8389566525) (lf 133053792796736))) (node (node (lf 1400975) (lf 15906218125) (lf 1777753) (lf 3424599)) (node (lf 30238650327059) (lf 12416622741) (lf 106994141370980030466244642) (lf 100065759117336)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 16175145137) (lf 123156980039726)) (node (lf 368681) (lf 13893214411) (lf 3285391) (lf 123159127523406))) (node (node (lf 43433863553039) (lf 35737416622125) (lf 136904298930391) (lf 3506535)) (node (lf 48930482233367) (lf 101167352037526) (lf 1612345848116068390) (lf 95667980976156)) (node (lf 87971601760398) (lf 35738222010417) (lf 66528305913909) (lf 12214640694)) (node (lf 88859811120682653817520134) (lf 1695823) (lf 3440927) (lf 14362312790))) (node (node (lf 3288604689) (lf 132503030849681) (lf 120960977617050) (lf 3252619)) (node (lf 7969822186296669536392) (lf 106115288719529) (lf 108807456308923179341512744) (lf 100066161770526)) (node (lf 35736342732817) (lf 11953940565911115726914) (lf 16712114361) (lf 126456320278586)) (node (lf 12416524455) (lf 102158438020455122562727954) (lf 3522863) (lf 15033401440)))) (node (node (node (node (lf 9740205152083657170950) (lf 136355548954736) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15772115115) (lf 1761367) (lf 3244363)) (node (lf 46731190542357) (lf 1482805) (lf 123709890863261) (lf 119856431841296)) (node (lf 981886983952629915) (lf 103916399648939) (lf 129758144315562) (lf 13825064995)) (node (lf 106113677893777) (lf 860233) (lf 14020088509751603462204) (lf 14362001475))) (node (node (lf 1663147) (lf 1360113478899417126) (lf 66526963769431) (lf 3318163)) (node (lf 47830836371463) (lf 9002857885867424759956) (lf 133056612303075) (lf 113259898847256)) (node (lf 8117414157133615890572) (lf 68723839311917) (lf 63228563054643) (lf 128654538260526)) (node (lf 1876137) (lf 14698537163) (lf 3449251) (lf 128656685744206))) (node (node (lf 10671497359) (lf 62126769446959) (lf 136903762043033) (lf 3309929)) (node (lf 101715094462613) (lf 31339772813337) (lf 128108608413863) (lf 113260167282716)) (node (lf 18144022470673) (lf 1441187618644951072) (lf 136905641320629) (lf 131953610063926)) (node (lf 127005875364007) (lf 13893157006) (lf 3178789) (lf 126458467762266))) (node (node (lf 97316511015049) (lf 132503030800529) (lf 1810525) (lf 3539321)) (node (lf 17044376608787) (lf 136901614297257) (lf 132506789404841) (lf 113260301500446)) (node (lf 53328528744465) (lf 1745101) (lf 1024115) (lf 136351925076026)) (node (lf 11879653513) (lf 133605361377491) (lf 3424567) (lf 16107044965)))) (node (node (node (node (lf 110512261243017) (lf 16644014200) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 1540278906820018198) (lf 3457359)) (node (lf 116560313417877) (lf 4094107701) (lf 995415378645057692) (lf 128652524994576)) (node (lf 121506572230805) (lf 103366643826858) (lf 132507057873101) (lf 1015843)) (node (lf 123705863905425) (lf 13490512009) (lf 1974497) (lf 15435874371))) (node (node (lf 11611119757) (lf 97318524477583) (lf 66526963769429) (lf 3514795)) (node (lf 118208171548823) (lf 1396146674501730326) (lf 958565) (lf 15369175064)) (node (lf 1288047087694594062) (lf 106115557187741) (lf 134156727894226) (lf 11677958190)) (node (lf 125356406571176) (lf 630859) (lf 3383707) (lf 13825441870))) (node (node (lf 113810124972175) (lf 106114751783085) (lf 9150593986187843240136) (lf 3441009)) (node (lf 119307280507017) (lf 31339772715033) (lf 1044962122311188646) (lf 15369207836)) (node (lf 35736342749209) (lf 12953526449) (lf 1117027413064843444) (lf 105565599039546)) (node (lf 126456052383911) (lf 6510207049) (lf 3326245) (lf 136354072559706))) (node (node (lf 792713258540826760) (lf 8855301943827497287824) (lf 53332555816989) (lf 3391869)) (node (lf 50031738740763) (lf 106115288604825) (lf 9150666052579048063176) (lf 10604027934)) (node (lf 88521357631633) (lf 56630687948871) (lf 942187) (lf 117660629778496)) (node (lf 15637749897) (lf 5973385299) (lf 3350935) (lf 1015909)))) (node (node (node (lf 1269901) (lf 12685025453) (lf 118761685926086) (lf 3277139)) (node (lf 30238650343447) (lf 12685058227) (lf 15101305049) (lf 9664692240)) (node (lf 121508719763613) (lf 102816283967642) (lf 1080994217999302828) (lf 11677491246)) (node (lf 319523) (lf 1663051) (lf 3162371) (lf 16643981379))) (node (node (lf 112711552966797) (lf 96768768688270) (lf 123709622509781) (lf 3342691)) (node (lf 117658348617879) (lf 101717107859607) (lf 2007269) (lf 133051108442136)) (node (lf 88521357615247) (lf 106115557073053) (lf 2007157) (lf 113261912113206)) (node (lf 56628540153895) (lf 15906480331) (lf 3490073) (lf 128657222615126))) (node (node (lf 13892968591) (lf 97318524493969) (lf 6107586587) (lf 3178869)) (node (lf 119309428007049) (lf 66524816023577) (lf 66528037642343) (lf 136349911810076)) (node (lf 53330676293663) (lf 581699) (lf 1693419988130267192) (lf 119859250413626)) (node (lf 3825606697) (lf 7583948817) (lf 3359023) (lf 128657893703776))) (node (node (lf 1812111379) (lf 102816619602099) (lf 68725987057741) (lf 85771570872336)) (node (lf 120407194837147) (lf 9150418326558640242840) (lf 9150666052578913616040) (lf 131951999451166)) (node (lf 106113677910169) (lf 127008023109831) (lf 876603) (lf 15369502784)) (node (lf 102816082665643) (lf 14832804051) (lf 3473729) (lf 133056342933606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7240cc3ef083d 0x1a2240dc25104aa 0x206e40d8683049e 0x203c3f283db0f69) (w 0x207e0218230903b 0x17e4410c67b0c81 0x171633d85c49047 0x209e09a88258bf2)) (q (w 0x190c414c66d0bc1 0x20b601383cc9057 0x17e2417c43d0d71 0x10f435e48318cf6) (w 0x4d2419c80f0fc2 0x16d430140f781ee 0x190c33685c68c07 0x200441787dc906b))) (q (q (w 0xd3c2d98600905f 0x3b418c48378b96 0x20ee336866a9073 0x19b432b483d8bfa) (w 0x12a4269483f8cd6 0x210e22683729083 0x18ca422c67b0bbd 0x1572335c66b0cda)) (q (w 0x1714318484789be 0x1f5c2c0876e9093 0x1bcc2c086e89097 0x213e33d8668909b) (w 0x1a02428c67b0c61 0x1daa429c6ff07c6 0x1d9a42ac7d30b02 0x17f242bc7cf0b02)))) (q (q (q (w 0x16c432248598cda 0x20c641885de90b7 0x1192427c84f0bd9 0xdd41e5485d875a) (w 0x21861bf83ca90bf 0x1192431c1eb09fd 0xe9c1b9486587de 0x219e01283cc874f)) (q (w 0x21ae1d7886988d2 0xf32436c82d0a1d 0x16d42e6486f874a 0x21ce105824290e3) (w 0xb1243ac1c1045d 0xa1418b4877850a 0x21ee127834e90f3 0x21f62f1865b0b91))) (q (q (w 0xf3a07bc0b101ed 0x2206020887f86ea 0x1d7a441c5810f91 0xb0a442c57d0afe) (w 0x221e0e684d903ea 0x22260af815b0d21 0x522445c185028d 0xb54159488d8176)) (q (w 0x10842028536911f 0xaa42ab489187d6 0x92c27285229127 0x139641f85228497) (w 0xa4287483f8ac6 0x21f409b4895847e 0x4dc1908838912f 0x16c42fc85c90696))))) (q (q (q (q (w 0x16de2ef85e30b6e 0x177e0ac809f0271 0x135241cc29d050d 0x209409c4899839e) (w 0xcdc3b8489b869a 0x2dc0a3489d8f16 0x228605b8142913f 0x18d2451c05b0e31)) (q (w 0x229630086358c6e 0x3aa30bc65b0c2d 0x18dc30c48a788aa 0x16be2d785ee8c33) (w 0x22a63af85730ee1 0x22ae08081030ebd 0x178a421c4431085 0x17fc11985e38b62))) (q (q (w 0x22be33d85ec915b 0x17e2458c83d0ac1 0x22d615b88b3915e 0xadc45bc5b30be5) (w 0x19b431348b98b96 0x105445dc5c70c4f 0x22fe33d8624917b 0x16bc2e348c18cd2)) (q (w 0x172c45b82b89187 0x16d62da85e6918b 0x8fa2f3c6270c29 0x10bc3a948c78402) (w 0x18c2464c7450e82 0x19e433b48cb917e 0x16ce2d985ca8cef 0x1d143bd82d50fc9)))) (q (q (q (w 0x19e602e81448b97 0x17a2466c257036d 0x169e2e9827d0b4e 0xd9a2e9c7bd036d) (w 0x1fe40db45e98c0e 0x6a42d685d68f7b 0x175e1d784688b5b 0x14e2467c05b0289)) (q (w 0x234e25c88d1897e 0xc6446ac02b062d 0x514013831e91af 0x22941a648d9820e) (w 0x2376105823c91b7 0x237e083805b0291 0x143a470c05d0ee9 0x12a428648e38416))) (q (q (w 0x239e456834c91cb 0xf3a309c67b0c25 0x185c2e448e986fe 0x20a641485ee91d7) (w 0xaac2058125012d 0xf3c01483ca91db 0x23c645e813891df 0x22143b485810fa1)) (q (w 0x23ce1d78464910b 0x23d619283230dc1 0x1cda47bc2090485 0x202a47cc6c70662) (w 0x131a47dc6d90662 0x20dc09c48fd89be 0x2406150809691ff 0x240e25c84bf0a6d)))))) (q (q (q (q (q (w 0x2416119887d0271 0x1cd232cc5b10cb1 0x1f22483c723085e 0x11e636987e708f2) (w 0x242610c82250a1d 0xbfe0d581b105fd 0x11b2485c24d069d 0x9c039490d87ca)) (q (w 0x5d40a1490f8042 0xbf2489c0b71223 0x1f3a48ac1ab0362 0xc5a48bc7430382) (w 0x246e0fd891984f6 0xc6248ec6690ac5 0x167a48fc29d054a 0x6a400185cf0ce2))) (q (q (w 0x248e21e85609243 0x1322492c84f0ac1 0x101c04b49278372 0x24a61cd8018880f) (w 0x24ae40482d50f05 0x24b611888310699 0x167e2d0859f0005 0x158a2d0c3af0799)) (q (w 0x1262427c2b7109e 0xc841a5492f87fe 0xb4c16a86c09263 0x1c6416a871c9267) (w 0x24de0858466926b 0x142a49cc2d90ac1 0xb64491493b875a 0x24f60e084c89247)))) (q (q (q (w 0x17c2256c4b90959 0xb428945b18b62 0xf324a0c02b127f 0xf7c3f04943875a) (w 0x9c0148512928b 0x252616a834e928f 0x158a4a5c3e30f61 0x82c11f494d89be)) (q (w 0x25461f186fe929f 0xf2a4a9c2d50dd5 0x22cc15a495586f2 0x8fa4acc34b12af) (w 0x8fa4adc219043e 0x16c4322495d83ca 0x17bc42c834a8b63 0x19160e082b28bdf))) (q (q (w 0x11b230ec6710c39 0x24c418c4859875a 0xe5c1ca81f89263 0x1cc4126869892bf) (w 0x258e115824f12c3 0xc7a4b0c81b12c1 0xb643c4496583f6 0x25a61bc842292cf)) (q (w 0xfbc236496b888a 0x190e336864292db 0x25be0ea81e70589 0x11a24b8c37f07a1) (w 0x12141b94973890a 0x25de242846492eb 0xdca193c3270d99 0xf7c34449798806))))) (q (q (q (q (w 0x25f61c9842092f7 0xdca4bfc97b0f09 0xdca4c0c4050736 0xdca4c1c43f088a) (w 0x120c4ba498587fe 0x9dc0d58274930f 0x9de250814484eb 0x262613b802d0799)) (q (w 0x262e26385b1056d 0x11b24c6c53f0abd 0x79c0ea498f8766 0x25be4b782c89323) (w 0x49a4c9c2ad0aad 0x5124cac037067e 0x129429c4997809e 0x266e14282c89333))) (q (q (w 0xc6a4cec285063d 0x70435c499f866a 0x13c0c281449343 0x269615683429347) (w 0xe02255c4b90955 0x236c24e49a78726 0x124c1b7849491b7 0x12561f784208927)) (q (w 0x119c4d4c4090a6d 0xeb41e549ab87da 0x26be2438466935b 0x10924d8c4310939) (w 0x22cc1a7497d92fa 0x6a24dac2b51367 0xa5429685a78b4e 0x4d445d84128a5b)))) (q (q (q (w 0x11b41de8466936f 0x26ee05081349373 0x12b24dec2850a79 0xb423249bf89a2) (w 0x230c09c49c188ce 0xcc41a549c3856a 0x22c6458834a938b 0xc6228ec3c10a39)) (q (w 0xe5c00d49c78216 0x114c22883729393 0xa8c156831688a3 0x28421888bc9397) (w 0x53c35049cd9376 0x6c03e49cf8cfa 0x25764ae82428037 0x219a4e8c59b0685))) (q (q (w 0x5f40a34867805a 0x27561f1868293a7 0x5124ebc2850a71 0xfbc39249d981fe) (w 0x276e2b785730e66 0x18aa4eec3db0e4d 0xf7434148b7916e 0x278646182b493bf)) (q (w 0x189409a845f0825 0x18c4302867b0b9a 0x22ec09c445f8c72 0xf6c39845cd8826) (w 0x2c445e813493c7 0x27962b98736917b 0x1d24f3c20f1339 0x7940ea49e98066))))))) (q (q (q (q (q (q (w 0x1836306836693d7 0xc7a4f6c5750e6d 0x129428949ef90ce 0x27ce433831a93e3) (w 0x12742f6c8510bd9 0x1740a449f5856a 0x24d40af89f493ef 0xf324fac7190e3a)) (q (w 0x279439249f980a6 0x278e2c889e293f7 0x278e4f185930e4d 0x1c6a4fec6370c55) (w 0x1cdc08689ff8aea 0xe0a500c9fb08da 0x1c92501c41f0762 0xecc4fd4a058ae6))) (q (q (w 0x180c4e24a019402 0xf6c3904a078c72 0x17d630285f49413 0x1c82302c0290289) (w 0x281c24e49dd93ba 0x23e40af88b0940f 0xa1c08581050dca 0x1c6a505c71d126a)) (q (w 0xe0c20f49ed93da 0x1a0c02b86e4941b 0x28461c283ca941f 0x7541614a139412) (w 0xb0c0d681d4942b 0x28660588134942f 0x145c39883ef1425 0x1c941f68373077e)))) (q (q (q (w 0x1c9c3958a0113ca 0x1a0a50dc5931427 0x287e0cb8a1d87be 0x181a510c1970d49) (w 0x129c1b3863b0ce2 0x211c26183d90a86 0x19ec31b86690c8e 0x137c20886250c56)) (q (w 0x287c35243d986ee 0xf6421384350946 0x276c3918a110e42 0xed41df83c10e6e) (w 0x14ac39487070e3e 0x284c50083e50a02 0x1cb450d87350e62 0xdcc1f689fa876b))) (q (q (w 0x28041da872b07b3 0x198a1daca130b2e 0xd9c2a5860b0c5e 0x189626f84c28c0f) (w 0x104a0cbc1970d05 0xb0a315c6330c4e 0xa0429c467b85ce 0xac234454f8a9e)) (q (w 0xf044edc5130e0f 0x1c941f68373077e 0x12a4500872b13ca 0xe0426943b5876a) (w 0x134c43184da9403 0x284e156831890c7 0xec4416c82d0a25 0x25da50fc4a91437))))) (q (q (q (q (w 0x7ac27d49778752 0x289601589b89447 0x155a305c60b06cd 0x289e29b853d0546) (w 0x28a616f81630695 0x283e0af8173141d 0x143a515c4fd0a51 0xdcc1d483b5144a)) (q (w 0x28964f287250e56 0x280e5068a0310d9 0x27fa516c10d08d9 0x28be287846d062a) (w 0x1cdc51783ad1411 0x1c9c398854d0a76 0x279439285930b22 0xad2504ca25076a))) (q (q (w 0x10fc5064a318162 0x28d6017850a9467 0x18943984a378a1a 0xed45014a398e5a) (w 0x158c41e834a9407 0x28f61d68a109477 0x28fe39283b3145d 0xed4520c53b0e6e)) (q (w 0x65c2514a4393ca 0x23e4458419787be 0x52c0c8843505be 0x65c25186830d4a) (w 0x166c398871d07be 0x87c51541978b2e 0xc5c08283430356 0x14f42ba85090e36)))) (q (q (q (w 0x28241da872b147e 0x279439285990e6e 0x65c39383db0e62 0x1194233885d0e42) (w 0x290c29f85510812 0x1c945048735144a 0x29020cbc72313ca 0x28941da8197080a)) (q (w 0x2174506419793ca 0x28fe21f84831457 0x2794392819713ba 0x1cda4eec731144a) (w 0xed44ee83ad145e 0x277629d89e50e4a 0x1b9404f858513e9 0xa1408587191416))) (q (q (w 0x1a942ba871b0506 0x109c201884308ce 0x9ec1b7872b141a 0x100c5014a0b8e6e) (w 0x27742cc8a0b10ba 0x1c9c50487350a76 0x27943928197147e 0x1024515485d944a)) (q (w 0x1c940cb885d080a 0x19020cbca2513ca 0xcdc18c464190a2 0x23942548a3490a3) (w 0x65e1da819710bb 0x28124eec37f083d 0xb7c4584a03875a 0x282e02281369413)))))) (q (q (q (q (q (w 0x154a512c2d3069d 0x12fc2aa4553897e 0x224e25f88928aab 0x13e22abc4bf0aad) (w 0x12ec27b44f98976 0x13ee25d84fa89ef 0x147a27fc4bb09fd 0x12f428d451f897a)) (q (w 0x13f625d84fc8a37 0x26024b0c34512c1 0x10244c94981897e 0x139e25984e69327) (w 0xe822a5c4b70a95 0x6840fe43a186c2 0x13a625984e883fb 0x1522275c4b309d5))) (q (q (w 0x68c13e4549896e 0xf9e1b183e684fb 0x129a0e3c19f038d 0x12dc29644a7834a) (w 0x14b602e8988896f 0xa2d4c5a90005 0x168c00145ab8b56 0xe2d280028b47)) (q (w 0x6a22d2c5cf0351 0x17540d445cf8ba2 0xd9e30483668353 0x16ea2dec66d0b79) (w 0x18dc2df45bb8cb6 0x1746338863a8b7f 0x168a2eac6710bb5 0x19cc2e745a38ce6)))) (q (q (q (w 0xe33380028b9f 0x18821b3c65306cd 0x18bc2d445db8c5e 0x1826317860a8b53) (w 0x16aa2e1c5f70b85 0xd9425345ab8bee 0x12e425744a78962 0x12c625f8992895f)) (q (w 0x273225bc1a3096d 0xf640cb45f782b2 0x10ac30443d98e56 0x18f425344338866) (w 0x143c24287068c17 0xf641da89fb0752 0x188615e883887b3 0xd2a317c5710e6d))) (q (q (w 0xb7c1a746378646 0x194e2d485ea8c77 0x1cba1d1c3a31421 0xf661ec862f8c5e) (w 0x10420a85e70791 0xffc4d445e78132 0x14e4200853c8cb7 0xf2447581368ccf)) (q (w 0x2bc05485aa8cdb 0xcbc2d646718272 0x206c47c834c8ce7 0x6660cc8a1c8e0f) (w 0xaae09682ab0129 0x20f61a7883d0ac5 0x147a4c4c27b1331 0x26662898993843a))))) (q (q (q (q (w 0x26421149a98a16 0x28760528412939b 0x28ae2e7864d09cd 0x26a2517c56f0e6d) (w 0x18ec35249a9875a 0x64c0c6871d1036 0x104231dc1910296 0x78c27348cb9196)) (q (w 0x28fe0b8834a946b 0x134a520c3f5083d 0x134a521c37d09da 0x12a45214a4586fa) (w 0x176e2ed863c9487 0x289a523c2e30589 0x12a42854a498952 0x158c14c854a9497))) (q (q (w 0x2141f342998aba 0x11a2042c411082a 0x293e0818a4d8766 0x187c0cb838706cd) (w 0x1ca4208808507ca 0x158230fc7330e3e 0x142a2aec55d146a 0x6da51ac5170752)) (q (w 0xfbc4e04a51867a 0x29562d6865094a7 0x295e4b681030931 0xd2c52cc8a50939) (w 0xda41b58a5694b7 0x295e1f781970766 0x293252ec10312d9 0x28bc3994a5f821a)))) (q (q (q (w 0x298e00881f894c3 0x12a4532c20f0a25 0x1cdc2ba871b0766 0x8741b4851e94cf) (w 0x12a45258513076a 0x276e1d989da94d3 0x1352533ca6714c1 0x18ba535c4db072a)) (q (w 0x18ac24e462f94ce 0x65c1b585568c57 0x14ec25585091396 0x1c62533c285137a) (w 0x1b940a98a67117a 0x3b4082810b0d8e 0x1cb41bb846708ca 0x241c530862f13da))) (q (q (w 0x224c50b49ed8e46 0x41418c4a178aae 0xdac29d84990962 0x1c6c0cb828506d2) (w 0x1cdc2b885750e5e 0x179c0a14a678936 0x5dc4ef45e7828a 0x9ec4fa45e78bce)) (q (w 0x1424372831f0162 0xe7c2cc8a270bce 0xdac24c810508da 0x1cbc38d819706d2) (w 0x1cac39b85710aea 0x299c38c83770936 0x1cb423783db0e62 0x18bc4f687350e46)))))))) (q (q (q (q (q (q (q (w 0x1cba2f3c90714c2 0x15d438d857114be 0x1b924efc7370e33 0x166438e815f132e) (w 0x18cc237849d0296 0x1cc41ee86830c4e 0x10444ef846307b6 0x1cb41bb85e707ca)) (q (w 0x27ec48387230c5e 0xc6c14f82888bcf 0x294c530462f863e 0x295c39749df8bce) (w 0x298424d87370ae2 0x179e4fd85e713be 0x83c4efc1010635 0xdbc1f9897693db))) (q (q (w 0x179c2cb872693eb 0x295e1f2841093f7 0x28a2383c7070e39 0x1c1a514c6c711f2) (w 0x1a0c363871d02ce 0x1a0c5148a208d07 0x81c28f47078e3a 0x18ee31d87069443)) (q (w 0x1cac53484611491 0x15cc38c87248e0f 0x23b446b47198e6e 0xb2c49a80eb050a) (w 0x1b9408589a294cf 0x4c53389c502a2 0x1cdc51486830d4a 0x121c363849f07b2)))) (q (q (q (w 0x288428546838e3a 0x129451384610a26 0x1a0c2fc88211472 0x1c64383872d06ee) (w 0x1c9439187350e56 0x1c6c2b8872f0ae6 0xf641b583690aea 0x1c9c39b856f0e66)) (q (w 0x1a964fd87310bce 0x1b1e19a82070635 0x179c393859b0d49 0x187c2a188468d4b) (w 0x129c31e83d50866 0x1c1c39683771472 0x22fc410883b0e32 0x1ca431d85f90bfa))) (q (q (w 0x1c9439187350e3e 0xdac2b8872f0ae6 0x1cdc2b7873307b2 0x27ec39885e70e4e) (w 0x1cc435281990d4a 0x6662f3872713f6 0x29022a1c4490945 0x281230fc36b06fa)) (q (w 0x664530873714a6 0x1c6c30186828c77 0x129451c85750c92 0x2064513837506fa) (w 0x1cdc39a872b07de 0x11142cb873106d6 0x298431d8a0507b2 0x1cdc2f387270332))))) (q (q (q (q (w 0x18f614288d68333 0x1c9c31d84a10331 0x179c393859b0bce 0x179e14282c28333) (w 0x18ee245848906e5 0x142c28983c11325 0x1c1e0e884d48d4b 0xdca38cc5170a15)) (q (w 0x134a225c44b0882 0x13c4522472989e2 0x134c1c98a008e5b 0x264e30883a0908f) (w 0x11924fdc12501d5 0xc941a54a0587e6 0x28861448316864b 0x662514c04511fd))) (q (q (w 0x44074419993c6 0xa14103831693c7 0x291604c84249483 0xc6a529c2850631) (w 0xec0394a679212 0x29be1428a1494db 0xf2a2e8c5d10b49 0xdbc5024a71874a)) (q (w 0x134a502c9a90d4a 0xe4c5084a7386fe 0xebc1e54a758796 0x28762188a1c94ef) (w 0x11a2502c3ad1409 0xdec1e54a798c76 0x29f61d6886094f7 0x21a238cc3a50e31)))) (q (q (q (w 0x19ac24e4a7f875a 0x138c0df84c48cd7 0x138e0588138837f 0x25e2540c5710e5d) (w 0xeb45344a83877a 0x27964f287251502 0x1cda42fc3ad10bd 0x4344f349e593ca)) (q (w 0x2a161d883cc94d3 0x15361f5854d0a6d 0x1c944ea83ad13f1 0x1c9c39b87310ae6) (w 0x1cdc54081990e42 0x21b2543c59113ab 0x2a1c39a43b5876a 0xdcc1f58196950f))) (q (q (w 0x65e1da83a50e56 0x65c1dac37911dd 0x1cdc0cc87211502 0x287c5018a10832f) (w 0xa1a395c1990e42 0x219c0a24a11853e 0x1cdc3958a80943f 0x1c8450183ca8e57)) (q (w 0xb12501c7370332 0x2a26142853b1126 0xd2c19089ed11f1 0x1c742ac8a89126a) (w 0x104404c83e513fe 0x1cdc5018375082a 0x166454088bf06d6 0x127431c86310c06)))))) (q (q (q (q (q (w 0x156448387230e6e 0x1b920cbc1970e56 0x1c74507815f143e 0x1c9c0cb814b0b32) (w 0x66439089d514c2 0xef44c24197950e 0x65c2378a7e8dcb 0x1c9454081990e42)) (q (w 0x65c393873708ea 0x134c1cc8862832f 0x1c8e1bd87288e3b 0x12b2393c33d024d) (w 0xde440c472986f6 0xdd44118a388e57 0x12841e584a50d06 0x1c9453f83ad1352))) (q (q (w 0x15cc4f2872f0e36 0x1cc439a85710aea 0xda42cd85970b26 0x65c517873307b2) (w 0x65e39b81990e42 0x270a0ccc379083d 0x2d40a343d9813e 0xe640f884fe8d07)) (q (w 0x1c8625488628e37 0x1cbe2ab81b10a3d 0x15c43a183ad0e99 0x17540fe47318ae6) (w 0x3ec0a247358b4a 0x1ce42c087429047 0x241e083810911f3 0x5dc36484810ea9)))) (q (q (q (w 0x51439f83dd0d0a 0x11bc2348029075e 0x15c43aa4935920e 0x27562b78754930b) (w 0x104c3a083ef0ea2 0x1d341d9846d07ca 0x241c0a48099130a 0x24d424e8631117e)) (q (w 0xc8418d873893cb 0x934118834d060a 0x13c45180270d0a 0x180c2da89e50082) (w 0x241c49a849d0c72 0x24d61f186849147 0x1d0c4f2c5730ea9 0x8fa451c8a313ff))) (q (q (w 0xc6a501c50f0a4a 0xf6c39f4a0f8412 0x28e60278822945f 0x57c34286c90dce) (w 0x29860a5817302d6 0x2a062cb83df0e9d 0x108a543c3dd0e8a 0x17439f4a898892)) (q (w 0xf6c3a24a87950e 0x12045034a8b8e9e 0x2a361ed874e940f 0x2a1e543804f0d09) (w 0x2a32547c2df0ea5 0x2dc3534a8d8b22 0x2a4e105831e9523 0x1d4c464843d1521))))) (q (q (q (q (w 0x12a42894a918936 0x28be517874e952b 0x1d3a4a6c94d0e95 0x60c49ac745126a) (w 0x241c0a2859b0b32 0x3040a44a97950e 0x2a6e107831e9533 0x1d3454ec57d0e85)) (q (w 0x1cfc1e68a85075e 0x6143a7868507be 0x2a1c48381450b2e 0xf341d78a9c953f) (w 0x2a143a64a9d950e 0x1ce254eca87153a 0x2a444514aa18aea 0x2a1c0a2814b0292))) (q (q (w 0x1cec4838a9f0e8a 0x2a7439f8a8d152e 0xf32451ca9f0e8a 0xb7c52d490780be) (w 0xcac1a54a87887a 0x9242d24a8d85ba 0x3d42d44a91848e 0x123c246837281eb)) (q (w 0x91c12481a8952f 0x2a76085846c8353 0xc6c54fc29f063d 0x2a963a481b69547) (w 0x2a9e20283fd0a6d 0xc6a554c5970e89 0x12a45534aab8416 0x2abe12d823e955b)))) (q (q (q (w 0x90a1fec3fd07e1 0x25d2558c95d03ae 0x28447849758806 0x2ace0e584d491e3) (w 0x2ad607e817b0289 0xc5a48ec8bf1239 0x7bc4e44ab78506 0x2a9255cc07500f2)) (q (w 0x20f255dc33f067a 0x75a41ec24f09be 0x12a44cc4abd83d6 0xe641b949999496) (w 0x211e2548aad108e 0x2a9255fc1cb0479 0x1ad2560c2f305ee 0x2b0e16985cb089e))) (q (q (w 0x1bd2562c1690d89 0x213a563c68112a2 0x134c26d84dd0372 0x2b2e14f83429593) (w 0xb0418f4acd843e 0x22d645a834e959f 0x14f429b82a3050d 0x10841c9838295a3)) (q (w 0xf7c3484ad3884a 0x2b5e1f7853c95ab 0xfbc29b82a30a79 0x2b6e109892095b3) (w 0xfbc56c82870a79 0x2b76104862e95b3 0x22d256fc1cf058d 0x7ac0e848b585a6))))))) (q (q (q (q (q (q (w 0xd32570c4d309b6 0x1d12191c32302ce 0xccc1444ac39586 0x147a571c31b063e) (w 0xdfc26d4ae58782 0x2ba6084814495cf 0x2b82575c37d06e5 0x6f44904aed86fe)) (q (w 0x17542d241bd8386 0x12ec53987ea8387 0x93c51249218972 0x20c6418822e944b) (w 0x108a539c41b079d 0xaca577c399072a 0xc2578c5f9115e 0x11a2579c21d044e))) (q (q (w 0x89428f4af58d4a 0x2be61be842295ef 0x108a57dc3211259 0xffc2344afd884e) (w 0xfca57fca2d07e6 0x7043ee43f387fe 0x2c0e1de83cc9603 0x144a582c3930709)) (q (w 0x1a1a1dfc50d077e 0x1dd2583c75b07be 0x2c2e3bd8b0987b6 0x2c36023804d0d01) (w 0x2c3437780430d19 0x2c3e1ed877a961b 0xf6c580cb010e89 0x2c4e05884129623)))) (q (q (q (w 0x1e1258ac03d00f9 0x5743444b179616 0x1bd258cc77b0dd6 0x25ca58dc6ef07b6) (w 0xf6c3d549738752 0x2a2e545873e963b 0x1d6c37780f10d9d 0x2c86240849c963f)) (q (w 0x1432591c09f11fd 0x2c6c37f4b258a32 0x1f44448b18964f 0x2c44e14b298296) (w 0x2cb61ed86ee9657 0xf6c3d14b2f8dfe 0x93c3ba4b318f82 0x143457b831a9667))) (q (q (w 0x1343754b35877e 0x1fcc0db4b378eea 0x233612e88cc9673 0xc7a3b2c765036d) (w 0x9411f4b3b8216 0x2cfe083831a967b 0x7fc5a0cb3d0635 0x1bba5a1c6f9036e)) (q (w 0x1be40db4b4587be 0x2d263bf81b6968f 0x2d2e29c86671125 0x2d3634483dd0ef5) (w 0x1a243bd83dd0ee9 0x2d463358560969f 0x136a5a9ca6b0701 0xddc3bb4b558952))))) (q (q (q (q (w 0x12a426a4b578f02 0x2d6e152831696b3 0x2d760f681e70479 0x1eda5afc3ff07e1) (w 0xf7c4074b6187ba 0x256c18d4b638f6a 0xa745ad4b6583fe 0x252e1ee894a96b7)) (q (w 0x11de23a84770dc1 0x1a1a5b3c1070ec1 0x1f4a5b4c76b07c6 0x2db63d28b6b87b6) (w 0x2dbe3eb843d0d65 0x1daa27ecaef09f9 0x16644a24aef960e 0x2c265848784928b))) (q (q (w 0xc6a5b8c3db0d31 0x42c18d413f827e 0x2dd64b9898296e7 0x11dc36884810fb1) (w 0x2dde1ee87a488ef 0xc6a5bcc3e30d35 0x2dee0838145004e 0x1aba5bec02912d9)) (q (w 0xf743574b7f87be 0x2e0e008807a9703 0x144a5c2c0c10285 0x2b543f04b878416) (w 0x2dc43464ad58f4e 0x2b5656a894b9296 0x125a5b8c1e900f5 0x11e25c4c36906d6)))) (q (q (q (w 0x2f4210447988ee 0x824028823e9717 0x2e3e26f8522971b 0x4c0714b91849e) (w 0x2e5608284669727 0x21025cbc4750de5 0xa1a5ccc3990726 0x13cc26a4b9b839a)) (q (w 0x2e7e2b98704973b 0x1bca5d0c4ff0e0d 0x2e8e1d98b9f973e 0x2e9637485750e09) (w 0x12a45d18513041e 0x2e9e16382869747 0x2ea628b84ed06e5 0x164558802100ed))) (q (q (w 0x1ad25d5c1d903d2 0x1f925d6c42f086a 0x2ebe5d686c10862 0x1eee3dd843d0d61) (w 0x1e8a5d7cbaf0f8a 0x1bfa5d8c6af0862 0xe545064b45968a 0x9c11e4bb3883e)) (q (w 0x2ede1ed86fe976b 0x2252145c28b0585 0x2ed41204895841a 0x2ee65d18700976b) (w 0x2eee0f881eb0481 0x222434081730de9 0x9a41368aa49113 0x2efe04880ea977b)))))) (q (q (q (q (q (w 0x25d25e0c04d0e7d 0x12f428e4445888a 0x25d625d8a228a3b 0x2c62511c2e91581) (w 0x2eb43dd48899112 0x2b061a28ac28f77 0x289a561c4bd1751 0x4c45944a279206)) (q (w 0xe8e1b483a29633 0x2a1a0dec19f0379 0x54c3704a8782e2 0x155c29c4b298fce) (w 0x165c3b54ba98cce 0x2f0e2378466975b 0x1a7a5e2c3811081 0x2f263db8bc787ba))) (q (q (w 0x2f2e17382e1036d 0x28da5e6c377098d 0xddc4014bcf897a 0xbc1e64bd18f6e) (w 0x2f560b286cc97a7 0x13fa5ebc02b1679 0x1a025ecc4d514d6 0xf7c34e4b45968a)) (q (w 0x200c26f881697b7 0x2f7e29a84ac97bb 0x13a25f0c0b50285 0x15444544e994aa) (w 0x14341df851e94ab 0x2f963fa81b697c7 0x11b25a9cb5309b5 0x6da5f3c4af0a6a)))) (q (q (q (w 0x235a5f4c3350666 0x2e41624beb8666 0x2fbe1428b4a97db 0x2fc65d481cd0955) (w 0x260a5f9c2850bce 0x7942f34bf5891e 0x12e45e54bf794de 0x1fcc2a087f89797)) (q (w 0x1eca2a0c1b70fea 0x6da5fcc69b07be 0x9fc0db4bfb8972 0x1006200855497fb) (w 0x2d025ffc4df0abd 0xfbc29b4c018416 0x301607785aa9807 0x2a12603c10508d1))) (q (q (w 0xecc5164c09804a 0x3036133823e9817 0xc7c18d833b17f9 0x25462cc8950981f) (w 0x1084212839312f1 0xa1413f85549823 0x304e4a388728aab 0x143260ac21f0479)) (q (w 0xb0a60bcbe30442 0xf945e14c19839e 0x306e0138bd29787 0xb1416381cd17f9) (w 0x307e0e68b52983b 0x1c1410785710df9 0x308e26f84c49843 0x2e7a612c56f0e01))))) (q (q (q (q (w 0x3086610831f021a 0x1c1461082851849 0x309e12e8abe9843 0x257a614c3770ddd) (w 0x28f44d686811756 0x15cc37e86f307c6 0x103c37f87050ae2 0xeb41f78a2c92bf)) (q (w 0x15c42b986fd0de6 0x257c378856f0e02 0xd4419a8333168e 0x3084596870506a6) (w 0x257e2cc86ff0dea 0x15c43808ba30df9 0x1c144af8b2d8ade 0x2eae1058c2692bf))) (q (q (w 0xb6421a80a5109d 0x2d6c5ae8bfa909f 0x284e50989d69843 0x30ae015802f12d9) (w 0x6da616c8ad0691 0x1fb40db4c2f8d6e 0x30ce5fd8ba89863 0x6da61ac2eb05ce)) (q (w 0x70439f4c378f56 0x20ac1194c398f5a 0x15ec2bb87689877 0x2c404f86b0987b) (w 0x262e0e0898a8d63 0x30fe0b481650cf9 0x1aa437480a10eb9 0x1a9c05087409883)))) (q (q (q (w 0x56434846b18d62 0x1f6c0db474182aa 0x1fae3f581b69887 0x2002622c1c11209) (w 0x119a623c7530382 0x31261f789b91822 0x312e1ca83991031 0x206426583af1765)) (q (w 0x312c1b98a830cb6 0xfbc23389b912da 0x2ece02683c89373 0x2c415b4c4d86ee) (w 0x31462ba87e6989f 0x83c2898bdf063d 0x1f9a5efca2d021a 0x2f7c629c7df0ae2))) (q (q (w 0x314662887610982 0x31563e485730fcd 0xecc3ef4c5198a2 0x15cc2b887c918af) (w 0x314662887e718b3 0x223c262853f1311 0x20ec2d786430abe 0x2fbc2b389d69313)) (q (w 0x16c62d884c48acf 0x30824f8c39f13e1 0x9142944c15982a 0x3176127834c98b7) (w 0x143a62fc0a51169 0x149460b4c618752 0xf0c28f45258a1a 0x318e02687a68787))))))))) (q (q (q (q (q (q (q (q (w 0x154a632c04d1209 0xf42484c67880a 0x23fa634c12b024e 0x1e12635c24d0086) (w 0x1bea40dc9631036 0x8f24b1c6b902ae 0x21e2636c3170576 0x14ea637c335040a)) (q (w 0x255c5124c71850a 0x15bc3e14c7385a6 0x31de083899698eb 0x182263cc3b30a25) (w 0xb7c51f4c7b88f6 0x31fe2ba875c98fb 0x157a195c32b0ce5 0x8945a044e589ca))) (q (q (w 0x82c2868be30a4a 0x11fc23d860c8ce7 0x32060fd8be288f7 0x8ba641c20f17c5) (w 0x83c4e54c8583fa 0x321e4eb82851752 0x2f6223fc47f18f5 0x320a5ddc4d51776)) (q (w 0x7c45da4c7b8356 0x322644c81cf17b2 0x49a645c17b16f5 0x16342914c8d8066) (w 0x1044a1458d8abe 0x32461d789f8991f 0x512649c0531509 0x31fc3e34c9580aa)))) (q (q (q (w 0x325e106823e98ff 0x8fa463c051118d 0x13fc5004c9980be 0x2f7e1d98bde9937) (w 0xecc18f85350a25 0x15cc3dc810d1816 0x31fc3e387bf041e 0x1f1c63a87c70ae2)) (q (w 0x1efe1d789068f73 0x241e19b817916f5 0x31825cec1cb1739 0x1844a14c618a2e) (w 0x14f433383f098eb 0x8ee0dc823a98ff 0x167a64ec1b9111d 0xc2c09a4c9f815a))) (q (q (w 0xeb44164ca18b8a 0x13241c584ea905b 0x3cc2cf438b898a 0x327e0538c9e89d7) (w 0x152a1c5c4a70715 0x6541ae454b8cc2 0x328e35886f08cc3 0xb12652c87d0461)) (q (w 0x12a45a94ca79696 0x85c110850e9953 0x32ae0e78bb48443 0xb0a656c0570799) (w 0x882657c29f054a 0x15cc3e842218052 0x15cc3bc47d18ae2 0x1f52659c78b1963))))) (q (q (q (q (w 0x194c13e4cb58ade 0x252612689488ca7 0x20424efc20913bd 0x8641a14cb787c6) (w 0x3e265cc319063e 0x15222e0c0030b82 0x19941dd858f0ade 0xb340d485ad0c12)) (q (w 0x1da1ddc24705a2 0x8d22a4c021004e 0x188a332c13910fa 0x2241f380f90b86) (w 0xd7c1b1841681f3 0x8b412081968b87 0x8b612280410372 0x68e0d180870ca5))) (q (q (w 0x194e05889e11431 0x257222dc45b136d 0x10c44d487d80be 0x27861ed880c936f) (w 0x201a65ac5731969 0x24f265dc5710ade 0x9344db4cbd86ee 0x1f642bc8814936f)) (q (w 0xf7434d4cb5996a 0x1f7a660c7b3197f 0x13cc26c4cc38ae2 0xc6c1128aca998b) (w 0x33262048554998f 0x25625bbc47516ed 0x1272665c2d3014a 0x96411f4b7796ee)))) (q (q (q (w 0x1eda667c1ff199b 0x334e4088cd187b6 0x1a9a5e0cbc10dcd 0x1aaa547c933151e) (w 0x1a8a499c93312ce 0x259e20786b1014a 0x28466ac04d0271 0x97c0e4824099af)) (q (w 0x336e14a81a299b3 0x24b266ec9030fe5 0x1a1266fc24d008e 0x143a670c69d05aa) (w 0x11d43474ce38766 0x2e5c3824ce58d3e 0x8d4414888e972f 0x131e61d84c699cf))) (q (q (w 0x1f62045c08b096d 0x73414544b78aea 0x30ee16582c68517 0x313a674c1cd0bcd) (w 0x117422d4ceb9166 0x57c675834e88b7 0x162c2c288b099db 0x117c22d849c99df)) (q (w 0x117e1028c0e88b7 0x1ca678c03b0259 0xcc03e4cf38022 0x33de195847a99eb) (w 0x6da67cc0d900f9 0xc8411442a38546 0x33f62ba876a99f7 0xf40944cff9022)))))) (q (q (q (q (q (w 0x12de2c084b69a03 0x278a415c82b0469 0xa045f649e385da 0xedc1d04d0385c6) (w 0x11ee1eb847a9a0b 0xec10385190451 0x342600880e09a0f 0x342e0b581730cfd)) (q (w 0x1daa4f0c9e10f65 0x246c4474d0d87b6 0x2f360e08bcc9237 0x343e40885711009) (w 0x34463ec857d1015 0x10bc2b147d18fa2 0xa0c18c4d1385aa 0x20442b987d29a2b))) (q (q (w 0x1cfc16a87b49a2f 0x2a9416a8be49a33 0x3476686875a9a37 0x75268fc16b0d9d) (w 0xf6c3d94d2183d2 0x34960f480e89a47 0xae227ac4f506e5 0x54c3664d2784f6)) (q (w 0x34ae10b81b69a53 0x34b63b2857f1861 0x30f43b6857f100d 0x15de2bb880a900f) (w 0x30f63ad857f0f5d 0x1d9c3b58bff0edd 0x1dbc2bf88089a5f 0x1bf42bf86e89a63)))) (q (q (q (w 0x54c0ae867e9a67 0x20242be87d69a6b 0x1da62ba87689a6f 0x34e62bf85710ee1) (w 0x1d32594cb290e09 0x1c1269dc7390afe 0x7e269ec6fd0ae2 0x2b143404d3f81a6)) (q (w 0x1343744ac59a6a 0x15ec3804d418eb6 0x22a625b88a89a87 0x1ef26a2c4bd036d) (w 0x20526a3c7650aea 0x352e2bd8d498aea 0x352c3b8856f0ed9 0x353e1ef869e9a9b))) (q (q (w 0x1a3a6a8c7b71022 0x15cc3e74d538ae6 0x354e6a9869e9aab 0x354a6abc14f0da5) (w 0x5c43c24d5987c6 0x16043b64d5b8d7a 0x5643554d5d8af2 0x15ec3ea4d5f82be)) (q (w 0x1a8a3eacd5d0ebe 0x1aa26aec15f02e2 0x116a6b0c6b30b02 0x1a8222dc0a10862) (w 0x1b126b1c15902a6 0x358e6b186a302ca 0x1ff26b2c7f1036d 0x10f43da4d6786ee))))) (q (q (q (q (w 0x20cc1ed8d698d5e 0x1a7421e867c9067 0x35a624e8d6907ba 0x19fa6b5c693036d) (w 0x30fe61f86a102de 0x35b654a821d1495 0x35be361843d102d 0x35c63618cd70e09)) (q (w 0x15d43748cd70d51 0x35c631c88711ae2 0x35ce36784810f6d 0x35d624e84751791) (w 0x35de6b484751add 0x35e636184310f8d 0x12726bacd771ae9 0x1a8a419c49b1066))) (q (q (w 0x19f26bbc15d02de 0x35de6bb868102b2 0xb126bdc56f1671 0x15d43ad4d7d817e) (w 0xf6c2cc8cfc9aff 0x35c46bf4cfd9afe 0x9a41ae4d71818a 0x2ce26c0c18f1aff)) (q (w 0x34e43b44d83867a 0xeb445584688ed3 0x11bc22c85750ed2 0x15d43654d8599fa) (w 0x1ba26c2c4811b0a 0x35c424e4d878aea 0x21fc20a4d719b0a 0x127431888bf1b13)))) (q (q (q (w 0x21c405081390082 0x35c46c2849d0c72 0x5646c34d719b0e 0x16644084d719ae2) (w 0x361e3db83db1b0b 0x29fe69c8a7f1015 0x21c44058c8f0271 0x11bc24e86391a72)) (q (w 0x5640508d8714fe 0x35f253fcd710e0a 0x29fc4544d71850a 0x15fc3b54a7f8862) (w 0xddc4784d8b900a 0x321e2548c869b1b 0x2fea6c7c3351481 0x36465f58ba918de))) (q (q (w 0x29fc6c9c595050a 0x365e2b789e09b2b 0x365a6c6c04d1b19 0x20526cbcd870b32) (w 0x35f22bbccbb0aee 0x1b1a65dc4b917fa 0x32ee65d8d99821a 0x32ec1708d9917f5)) (q (w 0x365c2cc8577140a 0x365453f840f018a 0x361a53fcd95196a 0xb9c6be4cbb99fa) (w 0x11b429a86a499fb 0x217c2fb4d7d88d2 0xeb467e8d7d01da 0x17de2cc840f018a))))))) (q (q (q (q (q (q (w 0x202e69c87691015 0x22a453f8cbb0bee 0x6b414584ac8bef 0x166450288068517) (w 0x17dc145840f1b2e 0xa2e4548a7f05ce 0xb9c20780c51ae1 0x30722fbc28b14fe)) (q (w 0x6ac50284ad017e 0x3142cc8577035e 0x365c65a82e7081e 0xa2e1458a7f0bee) (w 0x292444882c115ad 0xfbc48184a917b2 0x4d442488328bef 0x212623280ed08de))) (q (q (w 0x2b4c04c83b31afa 0x16541f785f7142a 0x56414585990f72 0x11b22fbc22b018a) (w 0x100c24c48499092 0x1d424d894b031e 0x8c4e089811296 0x212440c83ab0052)) (q (w 0x14f429d809909a2 0x22461f782c50586 0x4e409a804d163d 0xdf431c863b10e2) (w 0x11bc16084d91066 0xb44e08c491372 0x20ce1f789031092 0x10942688aa7144d)))) (q (q (q (w 0x20cc04c82c7092a 0x10962ca83ef1122 0x289c1b584051419 0x101621284ab1806) (w 0x17dc3dc859507de 0x3140ac828b0b32 0x224c20489c0884b 0x8a41e08c108bef)) (q (w 0x30ac016801f08ca 0x14ec5fd82bd1892 0xfbc48185f70a6e 0xbac3dc835706a2) (w 0xbae145842505c2 0x109614585991661 0x6ac2548c2b17c5 0x2641d988488bef))) (q (q (w 0xfbc2ca85f715a6 0x17dc2ca84048bef 0xb9c2cc842507de 0xbae0ac80c505d6) (w 0xeb4202c86712d9 0x17de1bf8a76884b 0x12ac513865b11e5 0xfbc21285950bee)) (q (w 0xbae14582eb0f72 0x33943ec8b6f16ed 0x22a2212cd691aea 0xcfc6c042eb85d6) (w 0x212602983ce9067 0x19ee0d68bf10cf5 0x30d2448c03300f1 0x2a144a5489385c2))))) (q (q (q (q (w 0x7c012807311e7 0x235c4f381e906aa 0x321c50a8bf71303 0x363c44985e70b2a) (w 0x2fca502c2850b32 0x2fac6c982e70b2a 0x8ac1758285140a 0x29fe1d8886085d7)) (q (w 0x2942553cd7b0f79 0x15d440b4a51867e 0x2032598c76f163f 0x35ca5bbc8110ade) (w 0x1eda5f8c49d07b6 0x187a61ac7b30ade 0x248438e88630bee 0x35322fbc4c106fe))) (q (q (w 0x15bc409461f85d6 0x2faa490c81710c7 0x15bc3de4beb84fe 0x1b1c5fd8b349977) (w 0x33f625d84d299cb 0x339269cc2eb1b2d 0xec41078971004a 0x1ee42fb84af17d6)) (q (w 0xbac14585951a72 0x24fa2fbc5990c3e 0x2a9a363c6c7040e 0x1b1c2bb493f84fe) (w 0x7560ea82c68d8f 0x12b450a86c7127d 0xb843638aa692e3 0x8ac2fb84ad12e2)))) (q (q (q (w 0xd722fbc61f05d6 0x30d2363c337031e 0x18e44388139009a 0x9b43638b7717e2) (w 0x29fc25749719296 0x307404c897115ce 0xb9c0d781ab039a 0x29fe5ef857692e3)) (q (w 0xa2c3dc8971196a 0x56430f85f70b32 0x320c2bb428b85d6 0xdfc21145f78356) (w 0x16544318d6e8c3f 0xa2c21e82eb018a 0x63e0c7812a8517 0xbae3778599176d))) (q (q (w 0x235a4b8c28b1749 0x25c4612828512be 0xa2e14587050936 0x1c044b8c56f0e09) (w 0x29042558bee95cf 0x2fc61f1869e976f 0x1b0a612c41b134d 0xa2c61ac6a90aea)) (q (w 0xda46818c9a9907 0x12a428f81b71436 0x9a43304c9b897a 0x8946b683b11296) (w 0x16642548a371936 0x6dc1f186928cc3 0x1654330880a8d27 0x286c60f46619906)))))) (q (q (q (q (q (w 0xd041ae4c1f8952 0x2e460f880a9937 0x320c33081cd058e 0x2fec6a28a368cc3) (w 0x19863308d4c946f 0x334a0eac0b903a9 0x1a1a60fcd1d0aea 0x574669c69f0aea)) (q (w 0xeb46048d7c9a73 0x8ac4a58a151152 0x11a2604c6610b32 0x9c012850f15ca) (w 0x6ac1d888a9079a 0x35342cc894b1812 0x28541408a369813 0x441368cf4946f))) (q (q (w 0x8ac4198195146e 0x6ac1368c9a99eb 0xecc4844c9b835a 0x28dc134835d1152) (w 0x19841158cf51936 0x35346048c83032a 0xba461a46619016 0x1eba330c28b0cc2)) (q (w 0x16543604a3787b6 0x31bc0db4c098516 0x7342ca87f517d6 0x16544904c838bce) (w 0x302417486611906 0x4342b987d69907 0xa14537867b13ce 0x218c2ca881705d2)))) (q (q (q (w 0x30246418595102e 0x1afa431c6610456 0x15c435d4c098ade 0x15643308c871907) (w 0x302414586c310c6 0x19ea64dc28b0d86 0x30241428a6f140a 0x1564330822b1936)) (q (w 0x281614586c310c6 0xcd464d8bb71811 0x281417082e7185e 0x1b0c43185590cc2) (w 0x19ec6c84a058516 0x267a617c285190e 0x135264dc2050202 0x32d267ac1cd03e2))) (q (q (w 0x83c6728d45821a 0x16642ac8c2f17d6 0x1e2672c66110c6 0x33942bb4d6984d2) (w 0x19844318559185e 0x297c1f98c0a99cb 0x2e46b6ccb50aee 0x33940d581af183a)) (q (w 0x218c2ac8661185e 0x8c260eca0505d2 0x1b5c0db4897912e 0x11a4497846c99cb) (w 0x3b43d983ad125f 0x18e4438813707ba 0x1a6c2408043093a 0x32d424d856f0dba))))) (q (q (q (q (w 0x12062178bc90aee 0x179c5fb89810cf5 0xba42ac828514de 0x81c13949818b32) (w 0x62c1ae42738a4a 0x7543dc4d71866e 0x81c1df89a90902 0x9cc13f8d71154e)) (q (w 0x12b42cc82e9142a 0x30744c08577196a 0x8ac3308863140a 0x9ce19a8d7e83ab) (w 0x75413f8195154e 0x12b42bb8c7b142a 0x8ac60e85991302 0x281417488630cc2))) (q (q (w 0x7c012807283ab 0x7a46b889e71a6a 0x2ea45378bf70956 0xa142f38beb185e) (w 0x1a6a240c14b05d2 0x12040ae869f0ade 0x218c2ac8a0503aa 0x28524c0c22b0cc2)) (q (w 0x19840a58273127e 0x12b42cc85f70456 0x7542408981183a 0x218c2ac8a0505d2) (w 0x1a020eac6610456 0x2d1a240c1d512a2 0x257c1ae826d17d6 0x1204174819504e6)))) (q (q (q (w 0xa2c33081d50d46 0x32dc34f41d58936 0xa2e1e7894a84e7 0xba635484310eb9) (w 0x2a12240c57516d1 0x120413945f780ba 0x2ba2240c59904e7 0x60c4548661809e)) (q (w 0x51a240c1d50902 0x3122431c04f0176 0x240e1f781091206 0x206a113c2270785) (w 0x12ec4dc43c38456 0x231e12c88c69037 0x28e249fc2b112cd 0x9fc509495182ee))) (q (q (w 0x26061358d0692cf 0x26da274c4b309d1 0x56c63549b782b6 0x28160d68bf29373) (w 0x14da1ddc2d50775 0x5e44ec4a138952 0x260619d89809473 0x281a553cd6d1a99)) (q (w 0xa457f4a0782d6 0x2fae083814295d3 0xb1409e83550631 0x15da09ec359050a) (w 0xd5418d8359841e 0x2fce0ea8481027a 0x4f45f9810b1969 0x51209ec1d50902)))))))) (q (q (q (q (q (q (q (w 0x4f465a810b15d2 0x19ea574c1d50902 0x30bc537810713ce 0x8ac5748595050a) (w 0x224a33dc48103aa 0x19ec574828518de 0x4f45f5467b8902 0x75433d80bb0902)) (q (w 0x7565c787d2827b 0x1f8a10ec21d036d 0x120609e87e70ade 0x120233dc5750ec1) (w 0x41442844818b36 0x2e3e62887dc95d3 0x15d43ef8761190e 0x4f424087e70ae2))) (q (q (w 0x120661486fa827b 0x2fae3b383770eb5 0x2fce34f85710d2d 0x1a3a09ec59b0279) (w 0x4f2347c6870b02 0x15e43e4413d8b2a 0x30760aa867e97ef 0x2ce24e7c9cf0d45)) (q (w 0xd72614c3350666 0x53460e4c2f867a 0x2dfc33e4c1d939e 0x170e2e1878e96ff) (w 0x203a635c22517c5 0x72446e4bdb97b6 0x31ee0e78bd898df 0x1d763ae842f0ec1)))) (q (q (q (w 0x2f8e19a820b17c5 0x2b143488d570de9 0x32de02f8a84958b 0x341e3f3842f0f8d) (w 0x205a69ac56f1021 0x5343694d578ade 0x35ce2b987c89adb 0xfbc4bb89831419)) (q (w 0x19ee33d87e69aeb 0x1a020eac1d50fad 0x30744e786c502c2 0x2f942178c42939f) (w 0x33643b24c1d8ba6 0x35fe1ed86b49af7 0x1f8a6a1cd430dd1 0x1f826c0c7610af6))) (q (q (w 0x361e40787c1085e 0x1f7a6c7c75d0edd 0x65a6c8c7610afe 0x9b41ae413d827a) (w 0x365660085769b27 0xd721adc35506b6 0x15dc5f1820b182e 0x166409e84ad06b6)) (q (w 0xd5c1a88d9486b7 0x30ca1adc13d06b6 0x72446b8333066a 0x224a5f1c2850bce) (w 0xa145f18351176e 0x23321adc13d06b6 0x73c1618cab04fe 0x2f2c0ff8c6c976f))))) (q (q (q (q (w 0x12e45db835706a2 0x4f42cc835b1912 0x202a5dbcd4d06b7 0x1a4c6b24bcb86b6) (w 0x97413182570502 0xb0c11b88f284bb 0x98c5db8bcb04ba 0x8fa12ec13d0b32)) (q (w 0x252c02f83cd005e 0x2da42ba8bf08d27 0x166467f835b0b32 0x83440548f386b6) (w 0x9744798051047e 0x2df212ec35b027a 0x23ce615823f167a 0x19ea4a5c051192d))) (q (q (w 0x9761ad859b04ba 0xaec44988c70d25 0xd5c09e8599176a 0xd6c33d8bb704ba) (w 0xb7c41e413d8b36 0x357c6ae86ea84bb 0xd6e0b786888577 0x1a4e3ab81710d51)) (q (w 0x279c25589671751 0x404366483d850a 0x224e3758153107a 0x1b14463c1011079) (w 0x224e449816b02be 0x22425b4c10314f1 0x4f42ce489180a2 0x13c0a44bb78936)))) (q (q (q (w 0x2f8e0c48c8c9797 0xc6457dc1fb15f5 0x20c41a64bf1863e 0xf94237862a9063) (w 0x1de2315c46d08d2 0x1aaa60bc7570b02 0x2f844cb835b86b6 0x5943554c338296)) (q (w 0x3ec0a386cd016a 0x1baa636c0250296 0x2d43504c899a52 0x83463c4c8d81f6) (w 0x325e0c4812698f3 0x32240b5815f0d89 0x1dd40af86ee9913 0x1e040af86fa9a53))) (q (q (w 0x39449480e09b2b 0x365e0af8c169253 0x205a6ccc05b1119 0x205a6cdc7d70ae6) (w 0x2f826cec8090ae2 0x1446064d9f82ea 0x251c292823e981b 0x72411e4da1841a)) (q (w 0x20f44544da384c2 0xbc57f4da5996a 0x36a61d98afe9b4f 0xe0a6d3cda70635) (w 0x2d5c3ba4dab872e 0x15dc52f8d4c96af 0x353460585769b5b 0x11845324daf9b4a)))))) (q (q (q (q (q (w 0x15dc6a68dad1b5e 0x202a6d6c4ad1b4a 0x263c6d7cdad107a 0x15d45f5498f9b4a) (w 0xdd41e58beb97a2 0x127431888bf0822 0xecc217846908de 0x263c1f283ef0f72)) (q (w 0x36bc6d68da5107a 0x15dc2568941107b 0x36961228b3c931f 0x275c01589cb1751) (w 0x12ac4c7883d050a 0xf9423784649397 0x189c3188411093a 0x36b609b85c70b8a))) (q (q (w 0x29ba4e5c9cb1015 0x24241a181ad16b6 0xb4015810111ae 0x4f44548daf850a) (w 0x36c64c789cb107a 0xb4012802b1405 0x2edc41e8db11407 0x15d43db4db19396)) (q (w 0x2e946a0804d1b67 0x2fac5d28dad1a83 0x36b63dc8a85085e 0xdac20189431419) (w 0x36b41f784650932 0x424081850f0a2e 0x65c01680250056 0x3b424d813d1b5e)))) (q (q (q (w 0x263c4e58bb7107a 0x20f44e58a031b62 0x5c433e4465976e 0x2d44cb883d82e6) (w 0x52c0a1814b1866 0x5ac0b88c8c931f 0x52c0128c6d028e 0x30ce0808c889397)) (q (w 0x224c426cd971099 0x32d4232813d131e 0x323609e89ca98db 0x4f42328c331099) (w 0x31b62328c6d191a 0x22724c7c9cb131d 0x22761808da70ade 0x113442183ab14f1))) (q (q (w 0x278c22f81b69397 0x2e44b7827f1396 0x117e3bf8787113a 0x222422f815f15cd) (w 0x32240a582bb0936 0x15ec3c3445f931e 0x1194636845f0eae 0x57c6a1489d827a)) (q (w 0x31b44c7845f113a 0x1e2a22fc13d08ca 0x25be3ab889d8aea 0x224c4b7815f1749) (w 0x4f4232898f08be 0x31b44c78c890206 0x124222fc465027a 0x5a434448938cb6))))) (q (q (q (q (w 0x22424e5cd0b0d9a 0x117c0a58bb704ce 0x263c644849b1112 0x366c22fc13d08ca) (w 0x22460ab86ae88cb 0xd224c7c209063d 0x180c32a86690b1a 0x2bfa4f1c6491042)) (q (w 0x4342344ae7821a 0x93c45643ab8756 0x33f438e4aff90f6 0x181630284688e3b) (w 0x2b9a5dbc24f0a45 0x24fc6514c6d875e 0x289c37286a4927f 0x59c33e46e58cb6))) (q (q (w 0x58c0b6867e991b 0x323664686a09947 0x33f634c816d0d79 0x2062526c1091499) (w 0x8245584aeb95d6 0x365e4a381449a17 0x25a6d6c2270a1d 0x36be07180e9054e)) (q (w 0x1b2a646cca31919 0x1cea651c6a902c6 0x311439d49339266 0x31163758b370f02) (w 0x19fe0ad81510cfd 0x28a26d8c0450d3d 0x1a1c12a809f05a6 0x6340c887570d52)))) (q (q (q (w 0x1f9a0c9c14b0326 0x1d0437a4a299792 0x1e9a3a0cd770d6a 0x57c3c14d299a52) (w 0x57c3bc4d778fbe 0x1dd40b9868c9b6b 0x5cc34b4db78f4e 0x36d66da86f29b73)) (q (w 0x20426ddcd770df9 0x58c3684dbd87b6 0x5443684dbf8d66 0x5343754dc18de6) (w 0x1a820a6c6cd0d56 0xf6c6ad4dc382ae 0x44136807c9ab7 0x371e1ed87609b8b))) (q (q (w 0x125a564c2d91591 0x217425483c10cb6 0x2f3e25c8bce9b93 0x372e1b4836b0921) (w 0x1a426dccdb90fbd 0x20f641e86b502da 0x224a6dacdb50f91 0x217642e84a90782)) (q (w 0x1f9a449c3db0f49 0x5446e14dcd87b6 0x16445b587c89b87 0x1bbc0ad868c96d7) (w 0x12ec383468d8eea 0x1bd26e7c4b9035e 0x32243bd86d302a2 0x374645c81349913))))))) (q (q (q (q (q (q (w 0x1dea6e9c24f0691 0x2b821adc83d06b6 0x2efa6eac4a906fa 0x1dd26ebc2871072) (w 0x2a3c1a74d1f9a3e 0x1a8c0b186c49bb3 0x28ca0a6c14d1b86 0xf7c6a94a3387fe)) (q (w 0x376e107850e9b87 0x22a26eec1fb112d 0x125c1e083bd1bb6 0x124c3e88dc91466) (w 0x5443c544979712 0xb4c3a74a338dc2 0x7043424b898d7a 0x3f44894dc98d2a))) (q (q (w 0xc840fd831c9227 0x33160e58cc49bbf 0x1abc0b88a591449 0x1e9c3ba87b10e7e) (w 0x378617b8d7094b3 0xa1431e811b131d 0xffc2018a0c9bc7 0x379e07e88ce9bcb)) (q (w 0xd2c12283211681 0x2e2c00b80ea9bd3 0x2fec6108de30a6a 0x49419d8b35063e) (w 0x379c4ef811b0672 0x2f3c4c183730942 0x125c246848f0b2e 0x238a08dc7d10416)))) (q (q (q (w 0x12424efc3c1077a 0x372c42e89df1bca 0x2e2e45487d10236 0x12a46e78dd50dc9) (w 0x262616a8988979f 0xc840268c8b0e09 0x17f42f083490466 0x93c0e082d51312)) (q (w 0x200c3aa881717ba 0x15cc68b87b70f16 0x165c5e788a9032e 0x166c24b87d11716) (w 0x2e2c64388c69717 0x231e45487d1092e 0x12441e083bd1bb5 0x372c4548b8b9bca))) (q (q (w 0x231e3e888c710ba 0x15cc68b8dcd0f6d 0x21746e58b8a979f 0x321e2c988c69717) (w 0x322e3fe81c10e9d 0x321c4638591179d 0xd242c481d4918f 0x137c4c485fd0cae)) (q (w 0x1f4c3e781c1049e 0x46c2cb8dd50e4a 0x1f343e88497152e 0xb543ec84b70ebe) (w 0x231c3eb87430ef2 0x12dc3af87d11716 0x20ac262411b918e 0x1c940fd81c1009a))))) (q (q (q (q (w 0xf041de89df0a1e 0x379426f84a50922 0x1f4c37286f30f9e 0x16644838dcb10ba) (w 0x125c3eb811b0b36 0x1d7c3d287cd0fa2 0x46e4638743096e 0x231c3d28b6b0b26)) (q (w 0x22ac4f3411b8236 0x12dc08d84970ebe 0x49a08dc8c70fa2 0x22e466a41d5819e) (w 0x1b140b38680877b 0x125e05b89d28923 0x1c0a25bcde9069d 0x1b9a32bc7e502be))) (q (q (w 0x3172362c74502be 0x19fc24846e5904a 0x1c962c987e28923 0x1b9a3afc23f032d) (w 0x105a415c6b1127e 0x2af411e485d9176 0x11602281389157 0x183245cc3db0fc5)) (q (w 0x203221cc4390876 0x4da21dcbf90b2e 0x3c419188c7904a 0x24fe0828c0e8647) (w 0x10c4e9cca50271 0x2af62c8881293bf 0x20400681dd15b5 0x4e409b82330462)))) (q (q (q (w 0x2b6e14b88710b6a 0x8cc040800d0b55 0x17144228cd5026e 0xbb45314b6b809a) (w 0x13a25c5c1cd09de 0x2b6c1a641e383c6 0x4d2274c603069e 0x1fe04d80c900fe)) (q (w 0x1c0436e89510d35 0x26e0af816b02e6 0x2544411805d1981 0x35243b64adb8296) (w 0x13c0a28107179f 0x2b6c36e81690d36 0x9b459c4adb8296 0x33c04880731066))) (q (q (w 0x40c3ea4c87819a 0xbcc59c4ca58202 0x37361e78d229a93 0x1b726a4c2f71a91) (w 0x2e0c59c4ca5994a 0xec6a4835d067a 0xdcc1c98dcc9707 0xcf45df818f0806)) (q (w 0x1c44068b390122 0x35245c1827104da 0x1b743f9803b007a 0x2ce41368cf2831f) (w 0x321c093833f067a 0x2f3a0c7c6dd031e 0x1c9a201cd490d8e 0x1b41368b390122)))))) (q (q (q (q (q (w 0x754419406d8806 0x63c036803b067e 0x1afc34d86dd194a 0x1c040ac815d02a6) (w 0x26c3c3814b15b6 0x63e67c812680db 0x9a401d833f1066 0x2446e28b3883ab)) (q (w 0x446c1440383aa 0x352420180e1024e 0x364c59c440383aa 0x352404881210e4f) (w 0x1c46178b3895b7 0x100c56d80e10022 0x1a6c36e81d51a92 0x50c380815d02a6))) (q (q (w 0x1b404d87870296 0xd7403880e083ab 0x348a089c1190226 0x4bc0378a83079a) (w 0x4c59c833d06ba 0x1fcc07080e50022 0x4666a48599101a 0x46408a80910e4d)) (q (w 0x32d2089cd490226 0x4bc03e80130c76 0xec19f883319f2 0x1b743f9811304d2) (w 0x52c0ae81530d36 0x754036809b0f0e 0x1c0401281468137 0x1b40a581d50136)))) (q (q (q (w 0x1a6c02781468137 0x1afc0ac816f0e02 0x1b60a5806d0136 0x26e036859b0fc5) (w 0x2a6a089c05b155d 0x14b45fc4119820e 0x56c3808597101a 0x1e1c03687e30d36)) (q (w 0x198465a41478136 0x32d20a3c14b028e 0x1c040a886dd090e 0x1e1c03687e3028e) (w 0x27d465a41478136 0x75622484510aee 0x1fcc0a3814b0946 0x1f20a3c06d0fc6))) (q (q (w 0x2ad2201c12901b6 0x55c3808d4d009e 0x58c36e816d0d36 0x26c3c381470d7e) (w 0xa62036c06d0fc6 0x317204dc60d071e 0x118435241478662 0x1c9e0bf81428a5b)) (q (w 0x27d62e385af189d 0x207a1c9c3931359 0x42c234481f84a2 0x8f411082429507) (w 0x88610482c117fa 0x2ac254dc45f0f11 0x2d940db4aaf8416 0x11a256dc20912ba))))) (q (q (q (q (w 0x73c26d4b83823e 0x2efe663850e89b7 0x1052617c85d0275 0x2d6c5104c87916e) (w 0x2d6e0a1882a9443 0x329635580a50e75 0x335a499ca8f1265 0x22640cb4cc782ae)) (q (w 0x27c0ab88b49133 0x33e66aa880299e7 0x13e225bc20b096d 0x34643ba44f983e2) (w 0x33361018ccc9a33 0x4ea6a4c1571375 0x123c680413b809a 0x355623a849c9a03))) (q (q (w 0x4da091c12300f9 0x7b403e4837906e 0x364e19b831a9b07 0x8f254cc0271531) (w 0x93c6794dc583ae 0x169e14985a69b9b 0x32720f0c1e11455 0xce40db4a2b84f6)) (q (w 0x5743734c9d8676 0x375631287809b9f 0x10a6214842d0c19 0xa22216c94d0ea5) (w 0x20ac47f494d87de 0xa941624ddb9266 0x7243f88bfd1aca 0x4dc020895a9bc7)))) (q (q (q (w 0xb2c4e285f90b8a 0x41c37f8151058a 0x1e1440880ed0622 0x378c19d86db066a) (w 0x37944ce8b769bcb 0x283c6f1cde30432 0x378c43c8b769bcb 0x2ff446a4b7783fe)) (q (w 0x378c0e487f116ee 0x2dde16388d59bca 0x8f45ae821f1ac9 0x82446a8bfd854a) (w 0x945074b7796ee 0x23541048b770486 0x4f62ca813c91ab 0x2ed25bbc107131d))) (q (q (w 0x235415f8de383da 0x14413c4de59aca 0x379e1048bb50486 0xafc6f282e1035a) (w 0x209c1a542e191aa 0x7fc5fe83169bcb 0x235415f82bd05c2 0x209c1a642bf8586)) (q (w 0x914199878502a2 0x1fc44ad8b3d036e 0x1b6c07686ff0642 0xafc0e48101004a) (w 0x235404c8b77063e 0x1bfc0ad889a857f 0x233402d86990f0a 0x8f40208051048a)))))))))) (q (q (q (q (q (q (w 0xafc13f82c10486 0x235404c87f10642 0xb040128242857f 0x235415f83170636) (w 0x37043bc42bf8412 0x209e1d887d085c3 0x1d5a466c4510945 0x209a46ac76f05aa)) (q (w 0x2dde4fc8827875e 0x1d44380806d09c5 0x357e6af877a97fb 0x370618d820f1985) (w 0x315a661c1191985 0x2b2c11180310ae2 0xd5408f8cc3061e 0xd560a287e71b82))) (q (q (w 0x1f9c1aa8c591505 0x315e112851c86ab 0x2afa62cc24f045d 0x250c4034cc384c2) (w 0xfdc1f347d58faa 0x24b21fbc415082e 0xd32403c897060e 0xc141868897918e)) (q (w 0x93c463c04d100e 0x2e4e0c48b929b83 0x2ff2591c2d31645 0x10d412e4de980c2) (w 0x8fc0f2887284bb 0x26cc4474deb8416 0x55c1ec49b385aa 0xe6c4bc4ded85a6)))) (q (q (q (w 0x31ca1cdc0e101ca 0x3b46ee4979814a 0x4da6eecbf1062e 0x377407683210dca) (w 0x2cfa372c24f17e2 0x137c4c54b3f841e 0x2ecc1ea89929bbb 0xb4c15b4b6b96d6)) (q (w 0x10c456890a9bdf 0x184c5b54df1849a 0x184e127834f0bf2 0x77410982970e69) (w 0x274c482889b11fe 0xb8c13f82c483bb 0x37ce0ca807c96d7 0x2176058885d09c5))) (q (q (w 0xa142568c130aed 0xdbc28f4c138582 0x30942b6850f0aaa 0x2e7466284f3095e) (w 0xa140d58da31826 0x17c0148209057a 0x2ed410f8de69827 0x304c2c882c1141e)) (q (w 0x6da5dac13d004a 0x368c11e8c1384b6 0x55c6af4da384fe 0xaee15d86b50dea) (w 0x1b0a6afc4310cf9 0x16ac2144c099812 0x23de02e88f68853 0x15da6f3c2851969))))) (q (q (q (q (w 0x2ec1428de71b52 0x10645164da9820e 0x1e2a6d3c10d1b4e 0x1ec26f3c811049e) (w 0x2e5c37a4b339666 0x33544758bb2972f 0x37d62b987a491d7 0x270465a4df78f6e)) (q (w 0xa14664827f0802 0x8245da82428803 0x11a465a4bb58582 0x12ec27a8c0e9993) (w 0x2b9c24484190ada 0x332465a848b145a 0x6a20cc0250052 0x2b9c1b480b90336))) (q (q (w 0x6ac6648493125e 0x100420c8acd1596 0x16542c982bd050a 0x2ed4031801d0052) (w 0x6e012831b1b52 0x24c06885550ad9 0x11042b64419857a 0x106405f8095081a)) (q (w 0x2566d482bd04fe 0x35142568b350aed 0x29fa206cc2509b2 0x12ec6078cb509e6) (w 0x1dc069819a8833 0x2b2c1118ad500f2 0xa1418d8419159a 0x16542c9801b0b22)))) (q (q (q (w 0x6e1428d451b52 0xa1400d840d0ad9 0x10042c882c1057a 0x15b46d38cb48037) (w 0x52c039888881a7 0x2c344e98b448337 0x7c40cd85490786 0x34c25d81b703ee)) (q (w 0xc3c1028021005e 0x100400d81fb004e 0x16542c98bb5032e 0xaf404c827f050a) (w 0x306c00dcda90b22 0x94112831a81a7 0x132c27983d1036e 0xec42878a65095a))) (q (q (w 0xa1425d80d30aee 0x27ca069c01b04fe 0x34fc094419b841e 0x14c04a83c104ea) (w 0xc41a181b70a3e 0x2fc0cd83111212 0x89c25684d906fe 0xec42878a65097a)) (q (w 0xaf413f8285041e 0x2ed400d85910582 0x15dc0698da90b2a 0x82c286401b850a) (w 0x1d9c2ba8802812b 0x66e441876081a7 0x78a113c2ef19d1 0x31fa0f1c523071e)))))) (q (q (q (q (w 0x247c0db4275850a 0x29420a427f83ce 0x2672187c431057b 0x133c4ba43119836) (w 0xf4600d82c6871f 0xa145d4810d12cd 0x347c017862a8803 0x4f45b583390132)) (q (w 0x165c3d387a3085e 0x294c4ce85910f6a 0xbb4502440d821a 0x294c10c840d17f6) (w 0x117c08684a9133a 0x10043da85970f4e 0xcec31e44018b22 0xbb45038bfb0d9e))) (q (q (w 0x103609e87750596 0x9d425485710f5d 0x1e9c3db840108be 0x9d62c887b50b2e) (w 0x22fc638837514ad 0x30dc2fc853f110e 0xcec19c8c7d1162 0xa1422f863d0642)) (q (w 0xb7c50386cf02e2 0x1e8c21782750d5e 0x16443da85970f4e 0x9d609e87750f6e) (w 0x11d43d283ef1729 0x18f41908a8708de 0x10f416f8a070d9e 0x2bf2200c13d0eea)))) (q (q (q (w 0x2ea4164840d09a2 0x1abc6818bed0172 0x1ed413a845f0802 0x165c14287a70f6e) (w 0xdfc47742758b22 0xc4643383108803 0x9d2206cc1b13dd 0x4346fa42758622)) (q (w 0x159c3db84ab1526 0x1eda20cc991050a 0x12a4244c7af0ae2 0x2394244449393ae) (w 0x133e31e8205044a 0x106424982a9036e 0x235a154c7ab03ce 0xa142678c37055a))) (q (w 0x65a20cc493039a 0x17e462e834d1b4a 0x1bbc0a881350b8a 0x3b408081070d9e) (w 0x4f43ba8285063e 0x4938132 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965338231652358),(13,1121499123834839191),(34,10551893412126692392977),(54,16241279009),(63,708186330525489717430808944659),(66,846853145309220565352855535686),(69,4316911943906366947368),(74,1062978719843836079),(77,555403304076136881680630361676716557566018),(105,15436562534),(122,122407096840658888262115334),(123,86441553801713007995387935),(124,34457706651298201522634779),(137,1085463729074946207),(140,129205167079583),(141,1094496220117393614),(145,66799645508284469707153544),(157,10551893420373029634070),(158,1581239),(159,6936818038314403881103),(163,96718677764131256539545629),(166,864778000343957537),(199,3813551096499689358700880822673548),(201,4564002723181297032928555589623839),(203,1425454),(204,972895731106570441),(205,123159933567072),(209,34456821090472030252523526),(212,122105197422654854925770786),(222,255045873673483133110347685906),(223,13208413748962376736809),(225,11031603344631304355874),(227,10847144912192706764806),(234,1089996469250498713),(238,144296340242925459747641795266243249487886),(240,2271889873848535090615370587144226),(241,61146921975065661993044060364001869858),(254,1342130966965354539),(270,1067478468093370536),(272,581900734135753303782763856023),(275,9187573050422951600297),(278,3288653839),(285,792729753094307879),(293,13577348635934796931113),(302,299615645461887267888804659225),(313,131953878761569),(314,1094507213153034318),(315,1013431422864801934),(318,11289920815357093109778),(319,8412557572458243481754),(325,1080972771884908641),(332,931043344219167655751412547668),(337,1103507265045233832),(340,73449844442421938124808270),(341,544757696257672149703024877708),(349,1008911880251703329),(350,12617969311017995788313),(351,1080966727188471920),(368,8043645194137707954209),(372,7896044216647773003834),(373,927847636714397726),(383,1116994424628682904),(391,12618009843414642122777),(392,133604555841719),(401,160950038533970314825782403086),(402,11806479192865622130720),(403,7084252354570109820987),(405,123617277192009961460531234),(426,67707926414584070395773024),(428,16241877163),(429,1008911879848984609),(435,14794739153262386675778),(453,59822521789457141373682874577469112358),(455,1080992017096958119),(457,1058466323519627465),(461,564567458592767445992035500180),(464,1486246157188956235),(465,1035948325181448397),(467,1026937277166215368),(469,120960977576123),(474,14430101705),(477,284361177655804617240669902433188085618758873109618722),(478,195611453197918226425913270294),(479,129207784546474),(481,1080969473349263407),(488,9187320823005027131558),(492,16926990841650492131713038),(499,12470512453668838203410),(505,133055739773139),(507,846853145309220564801958363154),(510,119861331804371),(512,15503909071),(513,4462667431979057076604786407776396),(514,1094495120404373706),(515,119309092487317),(518,13893066930),(524,73450766865195116034056270),(530,871584749101432061770966245408),(532,2028481147634597968372238003617798),(534,931005871429744064899861381174),(537,122408203798455938494070850),(540,123314123386405014953541657),(541,1089994818707390578),(546,8412728729038447386839),(549,1121521666105204940),(552,1026944424662892697),(557,3579078225696647274521),(559,1117019163706990689),(562,1117019166056308833),(571,119857237205085),(572,123159933321309),(573,123315045737123898500702274),(575,122408351372412926619615298),(576,8486430102296889712670),(580,15705161806),(584,711654512695713825),(585,4929135621507575830702289479909436),(586,1094495120471548054),(587,968361341327909006),(595,194621209395299),(597,15705358563),(598,16242229475),(599,16242262243),(600,136355885326525),(603,96722736381154319414001696),(611,31435871654537908059422734),(621,1040455772025577647),(625,10551929453568162258958),(626,36574286196933771651383344),(627,13282160193960348811304),(628,71946493676246668789299004826024402958),(629,117570471193471488694116358),(635,1117024664621465800),(636,1117024664621465777),(637,1080992019110232232),(638,9150634525731381903510),(639,1117024664621220008),(653,131957302050988),(654,130307833176236),(655,131957301805228),(658,129207784317098),(662,8855495625552663634131),(672,9150675030637351862389),(673,1013430876867133593),(677,14757953769650516557876),(678,1121529913046393045),(679,1121529913046130869),(681,136355885498580),(683,136355885252788),(686,931039717331005828323848421448),(691,1094498966815842487),(699,1982698),(710,7627097172625338603273428251639856),(719,1751936541212688390),(720,14698537102),(721,1769950939722170374),(722,14315123789751604543522),(723,2312442301262406305528384630046738),(724,1823994135250616326),(725,1842008533760098310),(726,15089887040847405711394),(727,3449143),(728,1400676665629884454),(729,3514655),(730,3547439),(731,750248187656341085507639566350),(733,3481873),(734,3449113),(735,3514649),(736,222849156487367541195838472198),(737,188030850195478),(738,3383583),(741,9150593972441799458873),(742,26599578134303431016497166),(743,14499591230488700059682),(744,13097638680886774136866),(745,963869287847886934),(746,3186987),(747,120960977592474),(749,2908499),(751,10551974489564368805902),(753,3481903),(755,1094477526137757862),(756,14315123807345938333762),(758,2892087),(759,1400655222267117600),(762,3547447),(763,15772278943),(769,3547457),(770,990912325283471514),(771,2515308503280075497729613917339700),(772,14942313105852063088706),(773,222109000089699),(774,15052993570294320398402),(777,1260136398395972121675823779675341625254739999),(779,3481935),(780,3514703),(782,3187027),(783,1040450275608486038),(784,102266997989527),(786,13208413754460270772294),(787,3449175),(789,542278793642921171429886263318),(791,1089973926376063130),(794,3514721),(795,11806208973589243494429),(797,1026942225773822109),(798,133603280773303),(800,2941281),(801,3449191),(802,11437445227251558137903),(809,26296202859679909463449626),(811,9150593953745940783137),(812,3481969),(813,133605831188693),(816,120407261962385),(818,14206428078128464511811598),(819,133605831123122),(821,1697910392007360544),(822,23879015370781403396653070),(824,1012721393541574235948188950542),(825,1080993118353318063),(827,3416445),(828,113810192195738),(829,15033909344),(831,702640711069343775),(833,824246703410585742),(838,7600923336367873310753),(839,119859250855952),(841,7084387477404552478753),(850,1080993118353596618),(856,963870386016215063),(866,8264961087019841667105),(867,7121285486749087408273),(882,463043376060961994285355622414),(899,8560329705972183711912),(908,1085496717980852429),(909,1117024664621359281),(910,9150666051479267909830),(912,614091710584585833374241325254),(913,1121523315976560841),(914,136905438937184),(915,869282149592932502),(916,1089995918286594247),(917,8966104026902922125513),(918,1121523315976626377),(919,9150688574425945243852),(920,932356735510749238),(922,262473513614047507931055063074),(928,1008893188151312417),(942,8265105217604838694970),(943,96768432914478),(946,837768498281513018),(948,15704998013),(988,1753174),(989,1008923974476701785),(990,98967590600828),(991,14698537135),(1000,1917146),(1002,133054800019598),(1013,1035926881885814886),(1027,160950038534037874867708354574),(1029,1917114),(1036,1094495120471548102),(1037,1094502817254269082),(1038,1117024664017289336),(1039,11142342353119804121105),(1040,3383655),(1041,87971601817742),(1042,2629919),(1043,1695947),(1044,2548015),(1045,963870386419859479),(1046,129207784661199),(1047,9150621011629736509529),(1048,19647258394225192691089440),(1049,869295894763380881),(1050,2941215),(1051,19647110820264355939172366),(1052,102266998014131),(1053,3449209),(1054,1008889889078911009),(1055,36574175493949131160223792),(1056,1094503917638443206),(1057,1026940026482163865),(1058,3383599),(1059,601709892008019875145216278732),(1060,13893157009),(1061,136354073100408),(1062,8043645209531005018145),(1063,4464580488031405129753),(1064,869297544366366874),(1065,1080950781651984414),(1066,131956026589296),(1067,126458468450406),(1068,1058466323049865370),(1069,3481959),(1070,26297162157928485549760526),(1071,129207314800711),(1072,127008023109834),(1073,968374535937319057),(1074,1094495670428688586),(1075,1695899),(1076,120960977592522),(1077,14765744335),(1078,129758144356554),(1079,129206509478030),(1080,3547423),(1081,1058448728514674830),(1082,11142297321521979711530),(1083,1094477526137757846),(1084,1094478076094898346),(1085,11806425149669892284448),(1086,113811198918825),(1087,13892698183),(1088,13892116495),(1090,15705260218),(1091,1040440377856114857),(1092,1008911880251637793),(1093,1013397337400287374),(1094,968374535870169230),(1095,11437526296992653131814),(1096,7600743148397011410975),(1097,981897976048525402),(1098,129758144102575),(1099,19647258394216945615585294),(1100,1044962122311065646),(1101,19647258394216945615552526),(1102,12885426235),(1103,968361891486441614),(1104,968361891486449817),(1105,12215115830),(1106,2892097),(1107,75263048690878600000471176),(1108,1786042),(1109,8597218666330316988586),(1110,1445681871819423758),(1111,3383607),(1112,36574286084320138514333728),(1113,2629943),(1114,19647073926779507122053142),(1115,2810167),(1116,1089994262777307215),(1117,2810143),(1118,26599578080272879938953242),(1119,3383639),(1120,3088727),(1121,2547999),(1122,1292563332980850710),(1123,23878683279857277890461727),(1124,9150593984536427307062),(1125,1589819052812550214),(1126,8412728728487684472985),(1127,96218006151322),(1128,133606032556210),(1129,16309330098),(1130,9150449853946866901047),(1131,12617998514),(1132,102816283885727),(1133,29319845722916825407553568),(1134,1058448728581857446),(1135,102816082550934),(1136,864778549226750016),(1137,1062978718233223343),(1138,1094504467595583658),(1139,19647258394225192422604814),(1140,127008023109774),(1141,23879015370789649801011222),(1142,14832607381),(1143,1695942),(1144,26599578080260235488075790),(1145,1094495120404119727),(1146,85766269542459),(1147,932347938948300959),(1148,119859251167286),(1149,1053928081825734717),(1150,13208413754460270542886),(1151,19647110820264355939139598),(1152,116560246309013),(1153,1094495120403980438),(1154,14508844000472858901004302),(1155,106115422740637),(1156,129206173802669),(1157,11806208971939372072977),(1158,120410080493651),(1159,792727553399988360),(1160,716158662750707862),(1161,968376734893449369),(1162,1116998273120780461),(1163,8486484158686758821927),(1164,103366643761203),(1165,767579650770084912868771586086),(1166,1544801199621603384),(1168,16644980856),(1169,13872496542762679066649),(1170,1400686012351053880),(1171,1612380482732572742),(1172,55616786528941771532173456),(1173,9150639008432972570679),(1174,19647258394225192691040270),(1175,8265127745504016564378),(1176,96720965453179301778620448),(1177,1116998272919207993),(1178,1080987068086222902),(1179,990912328639144095),(1180,13872496542762075086873),(1181,1062978719844098255),(1182,13208332681418425950255),(1183,68916852234211894783967389),(1184,15772434587),(1185,129207314800782),(1186,1008912425846169617),(1187,15772434575),(1188,96718529974000387191210001),(1189,129204428857489),(1190,8080642294215360282803),(1191,1058448728581857422),(1192,10671595665),(1193,7084261359569871495198),(1194,118211393175753),(1195,1445686270402904086),(1196,19647258430258388293386262),(1197,103915594293390),(1198,96218677321870),(1199,8265010643666361106462),(1200,1080959577744744497),(1201,8486213926217247629345),(1202,102816283836459),(1203,8966135536155247419546),(1204,972895730905194646),(1205,1013428127551529110),(1206,1094495120404332698),(1207,12886425664),(1208,10604142622),(1209,1058469622188712090),(1211,1058469622188753101),(1212,279800745413397015364444094489),(1213,864770300876283968),(1214,118211594494102),(1215,1080969473349509184),(1216,8892389092256384262289),(1217,1026944424662982860),(1218,12214689846),(1219,1026944424931451080),(1220,1042418959786412277015595376678),(1221,31435871654542306642878486),(1222,1693488158186733624),(1223,102816284008602),(1225,1837526928123854923),(1226,7121222423158889595028),(1227,87971601793169),(1228,8966198612941531087050),(1229,1094477526070509718),(1230,1094477526070542490),(1231,869297544030929050),(1232,8486186851289478258712),(1233,123705729695889),(1234,1103487474507022492),(1235,119311374598343),(1236,8855495625552529318092),(1237,1094498968963555482),(1238,129207314800838),(1239,1013430326775750810),(1240,12986944727638752886809),(1241,36572404367797585294180384),(1242,19647110851799450076315670),(1243,2398346971400487747601),(1244,2398328957001978265617),(1245,10551929440923711389721),(1246,1094498968359362743),(1247,133056142303399),(1248,14765744338),(1249,16926990841650492131688462),(1250,11806479192865420607517),(1251,986391685037965471),(1252,109412682498185),(1253,864776900026572833),(1254,118761685827607),(1255,711654513233231905),(1256,1013413832088191132),(1257,14508844018487257410486286),(1258,12214755382),(1259,1099011914909311159),(1260,986376289995956366),(1261,129207784669403),(1262,1040450275608510671),(1263,14508844018487257410486289),(1264,1090003065044353121),(1265,888878731603387024313852297264),(1266,12214558774),(1267,1094503914618151066),(1268,720662261774008456),(1269,126455716888743),(1270,129205234262173),(1272,129204025581643),(1274,10588822942266880737311),(1275,113810125045910),(1276,13893189777),(1277,547234786332095281645961289864),(1278,3514711),(1279,14631223350),(1280,8560329705974331457736),(1281,132506923163803),(1282,74962366987671961165291689),(1283,4612122915974116999197),(1284,36574286084320138514137113),(1285,10551893412126692425745),(1286,8486475169637500305608),(1287,103366643802266),(1288,103916332564659),(1289,1099011915513651410),(1290,8486331036855090659496),(1291,74962440756647601322213550),(1292,10551929453568162258970),(1293,15772434639),(1294,12618009843415447429145),(1295,113810192195726),(1296,8929070911222122463402),(1297,869296444452053046),(1298,96718234826095207838384153),(1299,1117026313418997970),(1300,123159127916668),(1301,11437787561850562945079),(1302,120410617757883),(1303,1080977172481187894),(1304,11437373169657520209951),(1305,864776898683871263),(1306,1085496717980950733),(1307,1053955570086527073),(1308,986394431937814670),(1309,36573843362462369485094944),(1310,8671005662968670707912),(1311,11806353092076122865689),(1312,8966176069101918019757),(1313,8966203116541158547657),(1314,118211594469399),(1315,824258249557745814),(1316,74962366992199753001500882),(1317,1094504467595583690),(1318,129207382007967),(1319,129207382007965),(1320,1026926830597505181),(1321,1094478076094898330),(1322,1013406134097330321),(1324,39881383643388025501506792008601681967),(1325,29319845722916825407619104),(1326,1094495120404332701),(1327,129207382007995),(1328,819708462857895969),(1329,70124486732194071539032209),(1330,129207784521915),(1331,8670879544584166523034),(1332,1094503916765667511),(1333,127008761258150),(1334,53199119357155448965939336),(1335,73450729886136926427529384),(1336,129206509478086),(1337,977399330532155534),(1338,1035947225669820618),(1339,14698537158),(1340,8412701696994047139994),(1341,127007486197961),(1342,1058472920723677391),(1344,1013409977018531857),(1345,990912328102273183),(1346,15772278926),(1347,4464548965583463874585),(1348,1013428126947156118),(1349,1080987069697146934),(1350,11806479223652350337056),(1351,1116992773347090489),(1352,117269494144196338226946082),(1353,1058448728716075162),(1354,1094503917571096746),(1355,1026944424931295389),(1356,7896026212698785267864),(1357,9150620994039630798912),(1358,986403780672577695),(1359,851283146058317978),(1360,102266796220470),(1361,102816485294234),(1362,819754099772031030),(1363,1982678),(1364,132503365746742),(1365,1058449279075868826),(1366,1094503917571219669),(1367,8671005645374336917646),(1368,1035927981598785678),(1369,1044962122311000233),(1370,1013412731167154318),(1371,1094478076094881962),(1372,7342524800849396482188),(1373,7121294492848293650486),(1374,133057081180274),(1375,1040428282691272873),(1376,67707852753721205614714937),(1377,8892398125847945208020),(1378,1008893188419747873),(1379,1080987066475610142),(1380,571996609764109550677863374870),(1381,864795044317855900),(1382,864795044317896860),(1383,6899906535768877908119),(1384,1094498968359354550),(1385,1035946125889749142),(1386,131956429406352),(1387,1094498968963571890),(1388,8966135553749580988598),(1389,8412557569709665632398),(1390,1089973926376104090),(1391,1040432681274695830),(1392,1040455772025569454),(1393,8929093429220057890970),(1394,131957301944492),(1396,986394433817034909),(1397,601708682971479263127449272524),(1398,8523413693780991590574),(1399,1080977172750008378),(1400,1445686270402904102),(1401,1067464173972308110),(1402,8855495625552529277082),(1403,131957301805245),(1404,1040450275608436886),(1405,57128054056024804384047118),(1407,34154552733070276633559054),(1408,8486511180284925698087),(1409,121509928083598),(1410,126458401571015),(1411,927843787484307514),(1412,1080977173152276544),(1413,1008919579114479680),(1415,1008911877231206464),(1416,69521499588903459315114023),(1417,12617969311018801094687),(1418,7563957791726800871560),(1419,1080987069697228864),(1420,67706930240854047609593887),(1421,1008919576832778270),(1422,125907906732129),(1423,16643981371),(1424,12987070831177165439005),(1425,19647073926776208520060942),(1426,1085496717980573866),(1427,1080987069696950302),(1428,1008893188419584033),(1429,26296202859679909463449614),(1430,127004197232670),(1431,1080977170870575134),(1432,16644522104),(1433,8855365002462174257199),(1434,8855495625550381531290),(1435,7600923336362504347663),(1436,1089970077414260850),(1437,986391134678106271),(1438,96768768688283),(1439,129205234262175),(1440,846779546095444138),(1441,465521978694990563564387024926),(1443,810742502202261534),(1444,864790096045736000),(1445,1117026313418776754),(1446,1008911879311581248),(1447,1008919579114733632),(1448,36574286124867380446691360),(1449,1040455773099507878),(1450,1094503917571063974),(1451,8486466157489234174016),(1452,1094503917638443174),(1453,64684246684886104099962903),(1454,101716571013289),(1455,121510666354899),(1456,113258019954705),(1457,1117024662808625169),(1458,842269349196808334),(1459,1008893738108059706),(1460,1026941125121343645),(1461,842273747780182166),(1462,1080983771161567322),(1463,9150566928848098377817),(1464,6494015114102747308174),(1465,986391685037899935),(1466,71032804631087402815512730),(1467,1695889),(1468,1089950282312196193),(1469,103366643679391),(1470,1094495120403939471),(1471,927825095786635288),(1472,927825092631789585),(1473,8080583735324167086234),(1474,7896026206651471315096),(1475,1058470170803527855),(1476,8855256894083166642233),(1477,72846303851798961763590289),(1478,102816149790865),(1479,15436873824),(1480,111225640025577860217970735),(1481,65289410557456870878118033),(1482,990912328639144093),(1483,1008926173902381086),(1484,1094503917571219657),(1485,8523233530552564129959),(1486,1121523315976298665),(1487,14631026718),(1488,614090803558139179633424580776),(1489,1094503917570736158),(1490,12483543070),(1491,6863017556719449718934),(1492,1117026313418735794),(1493,8671010152272834715817),(1494,123707541291066),(1495,1117015867252736089),(1496,7896134288640320413774),(1497,12322780866295170981919),(1499,13577312604388730609711),(1500,1058472916629209118),(1501,74962256293718159898493070),(1502,7121262966551994310710),(1503,581892876302411263828397621402),(1504,7600878300365559554063),(1505,120406858768467),(1506,73450914556265487358607560),(1507,79173159493711),(1508,113259362353249),(1509,87421510402193),(1510,108202698242195238399959087),(1511,16241868914),(1512,1035941172315086919),(1513,13892935822),(1514,7084252339176946802713),(1515,11812593819),(1516,9150666051479267508390),(1517,1117024658647875663),(1518,1117019159747502185),(1519,129208053096635),(1520,824246703410593945),(1521,6936682921528952782993),(1522,1116991675178483832),(1523,8634098664021563957402),(1524,1026926830597660840),(1525,1035941176475836487),(1527,9150679559526753444023),(1528,463043377573595008880301309966),(1529,15704653840),(1530,8412728729038313152669),(1531,123159932985440),(1532,1089984369185931377),(1533,124806650757288),(1534,86447125146319662665621518),(1535,13872496542763753201720),(1536,1058449279075877039),(1537,1099011914909573335),(1538,123615100178952994481725446),(1539,990912328102273181),(1540,16241590296),(1541,129207314825403),(1542,132502896590993),(1543,68915671624569631903293594),(1544,8412710711340798935190),(1545,8892357563210970554536),(1546,68613513974664914764382374),(1547,119859653853248),(1548,1040432681274720431),(1549,1695915),(1550,74961665921321318558793817),(1551,131955221282913),(1552,8375664084311025746090),(1553,13208413754460270772262),(1555,1040437628540108969),(1556,8929093430319905046642),(1557,133605361377451),(1558,19647258430254539801411598),(1559,26297162157915291007500302),(1560,1053941280395296874),(1561,7084391984306607366177),(1562,12483493912),(1563,927840490828922958),(1564,8486430115490425069607),(1565,100616455241785),(1566,128656686399566),(1567,702645114417979425),(1568,7896044219949998620695),(1569,1008905284121591904),(1570,38219483530618670629929661365341126678),(1571,9150620988537844391975),(1572,8966144560948835467414),(1573,1094502817254269129),(1574,100949106358957323512569887),(1575,11437373169657520111647),(1576,15033229408),(1577,15705309280),(1578,15034171488),(1579,130307833176253),(1580,11142342363015744405542),(1581,132506990739505),(1582,11806425149670160719904),(1583,26296534901072137126412313),(1584,1085496717511073962),(1585,8265069139324829949967),(1586,23878056036510077672480790),(1587,136355885498585),(1588,4543799557155107736773363735101585),(1589,8855504637700055998634),(1590,1089991520709894331),(1591,8670811988390934077609),(1592,1099011913835569335),(1593,279794095952431733781381193750),(1594,1058466322848276639),(1595,102815075917969),(1596,129207784661167),(1597,74962256293718160435437736),(1599,1094498968896454834),(1600,1080993118353195051),(1601,128653062021144),(1602,747805852612901954708832616486),(1603,1400667868462891030),(1604,1008911880251736097),(1605,8855473083357954695207),(1606,702645114417717281),(1607,129207314800655),(1608,14698537105),(1609,15772278929),(1610,788217906391629969),(1611,56825306493165181198278796),(1612,113811266068650),(1613,106115422855325),(1614,1026924631440031901),(1615,14351864157160289329175),(1616,15237276345301798739990),(1617,6862891440529069260833),(1618,7084369463005371957271),(1619,9150679559526484951190),(1620,8966176092743230144678),(1621,127005875372207),(1622,113813010768017),(1623,103916131229862),(1624,119859653353536),(1625,14631305280),(1626,1982682),(1627,15772278959),(1628,7084391996402779259034),(1629,98967590600819),(1630,108202661326189092844003375),(1631,1089950282312065103),(1632,1089984369185931361),(1633,1085494515534741673),(1634,1121523314097250473),(1635,86441406191734919298015257),(1637,26296534923593984359268377),(1638,1058442131310518414),(1639,842269349196734606),(1640,113258020085857),(1641,12483428368),(1642,10551893420373096783894),(1643,86441406191725022686732313),(1644,824254950418817166),(1645,35365286378646173804355590),(1646,15369650290),(1647,23878683284360327426474001),(1648,9150404794861318774800),(1649,129758144454826),(1650,810742502202245148),(1651,299601136580997818180438376462),(1653,11843201539279130247199),(1654,240186664156269352916145717279),(1655,37783396393906147640672288),(1656,66497856833787026402918545),(1657,2398324453952576544793),(1658,1040455771018895529),(1659,20771215915288153484462613428554760226),(1660,15436824678),(1661,8707655931444491026493),(1662,8855121781696299016225),(1663,16107651184),(1664,68009641239055374371422353),(1665,1094492919233421465),(1666,181426532859979),(1667,1008923972597653593),(1668,55616823422429918951276689),(1669,1035930730847658126),(1670,1080966171660509242),(1671,16108044400),(1672,15705260156),(1673,113643491624268673533354039),(1674,1094478076094881946),(1675,16107913328),(1676,9150512907648506642489),(1677,74960116241692341310070841),(1678,1080977172749623354),(1680,126455515504777),(1681,1089984367172657249),(1682,65288783422209257534333078),(1683,1396214294466838550),(1684,8265069192108837552161),(1685,1026919682966642856),(1686,1053944579467083944),(1687,931005871798895159290219675704),(1688,136355146842232),(1689,128655343992862),(1690,16107069552),(1691,136355147104376),(1692,837748702037942303),(1693,128655344189494),(1694,15704768542),(1696,927843788423290895),(1697,133053390503966),(1698,16241877147),(1699,102266662387880),(1700,10551929459065653248025),(1701,1982523),(1702,1982650),(1703,79173159624783),(1704,131955220938876),(1705,14630912016),(1706,12987070831177367224352),(1707,16643981427),(1708,119856432029793),(1709,8855301930078433828897),(1710,711652310518341665),(1711,5608458770086332391440),(1712,119859250921496),(1713,711654513232846881),(1714,1080962878159519856),(1715,8855473044873370263623),(1716,7121222423158084190348),(1717,810742502202146832),(1718,8264843959342521901081),(1719,1116976278793887833),(1720,7121285486749087408281),(1721,123159933067360),(1722,4929207435027467398317500863725768),(1723,8634085138372831223839),(1724,963853891463290969),(1725,460569009612024922585177374778),(1726,73451099037210425460940954),(1727,1008889886998650904),(1728,133055940870240),(1729,6826056503580221866120),(1730,12953026672),(1731,9150666047630171045977),(1732,12618505269611430862870),(1733,131957100331120),(1734,255042247670909137507758366745),(1735,9150593984536695742522),(1736,128657894359136),(1737,869297543829495962),(1738,8486367051903113371681),(1739,1058470167984726170),(1740,968374536943952026),(1741,16644784248),(1742,16644915320),(1743,824246153520562329),(1744,15772434607),(1745,596756014607177867081553363110),(1749,126457663250569),(1750,1080993116742566029),(1751,65289816399338940839149704),(1752,648586521364127759),(1753,13825065019),(1754,8265123235304366096417),(1755,8265069192107898028065),(1756,8634085111984552419361),(1757,8634085138376321482785),(1758,131949717626959),(1759,8043483061248158343201),(1760,34155069282443334821085215),(1761,119856432029775),(1762,8486322025807343861928),(1763,1008908578696323130),(1764,8486322008206566809616),(1765,123160135155913),(1766,34154552728566677006180377),(1767,6715326464901339422737),(1768,16926990787607296603275286),(1769,11806425149670160793647),(1770,886434588447054839993682411584),(1771,534846318737317434148089176200),(1772,96723215973969593341706272),(1773,337595668729131504088866364965738403586062),(1774,299615645461810701747874029590),(1775,842270997188419627),(1776,7121285482350571135129),(1777,101716571005094),(1778,19647258430245742634549270),(1779,1080969472007086127),(1780,5801368372192018433410412634103822),(1781,1058448728514699406),(1782,2398324455051618361358),(1783,11437274089914821189654),(1784,19647110815764054913835025),(1785,7121235930108675588232),(1786,119860592877646),(1787,14631419982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c48781450d19 0x224437744cf8296 0x93c267883089eb 0x8240cb8d2113d6) (w 0xc8424981fb0626 0x6e409e87750f62 0x106414282a9058a 0xaa614288d704ea)) (q (w 0x4d461580f50f49 0x1c3c3c686ef017e 0x10d420a40f58132 0x176407a80bb0f46) (w 0x171445f81c706ea 0x24b400484c1110e 0x93c41884ab0bf2 0x133c0cb856718ba))) (q (q (w 0x1abc3da8de3041e 0xbb40f681f305de 0xc4c10c8c3703b6 0xc84152849303f6) (w 0x266c2f3809911ae 0xac43d887750552 0x3d613a8285027a 0x9fc0e3cbfb11a1)) (q (w 0x79c142899d0432 0xc4407a41f3854a 0xb240f98a5281eb 0x1aea0f9c285058a) (w 0x5440b186fd17c2 0xc4c59e42758296 0xaa602686e484ff 0x1272164caf110f5)))) (q (q (q (w 0x1342744419885e 0xb0e1e882c28927 0x15da1e8c40701d1 0x14a440244078c7a) (w 0x14744188245049e 0xbc3e8846904ea 0x4340cb899d03f6 0x1b6425581cf099a)) (q (w 0x1e0c3e889d70372 0xccc1568caf0672 0x15dc0d884070642 0x2a0c08f89d884eb) (w 0x1f441a183ef017e 0x179c17680bf8aee 0x7cc10c8c31039a 0x101e01785770626))) (q (q (w 0x2fc1778017114d 0x12c4092863b023e 0x14e43e88469134a 0x7cc3f684070956) (w 0x9c13a8c310aee 0x5e189802f0432 0x89c258846b0fa1 0x5c63889bd0956)) (q (w 0x30c4189802f0aee 0x5e09e82750432 0x15dc00b810d1339 0x4343e840178fa2) (w 0x15dc00b863c824b 0x5440268664802f 0x1f9c6bc862a844f 0x51405a82770296))))) (q (q (q (q (w 0x1edc3e382270e0a 0x1f441e68c2b08d2 0xccc19c878b0dc2 0x7ec04c81b917f6) (w 0x15dc31e82190626 0x8240cb802f004e 0x12fc0db4227839a 0x734113853912ce)) (q (w 0xc4c2f380170ae2 0x15dc162863d0432 0x18ec22a89fa802f 0x285c05f8469023e) (w 0x9c10c87d10686 0x6bc4b389bd1a42 0x14e43338a6f027a 0x82401780170956))) (q (q (w 0xb1431e83130bce 0x4944ce40178aee 0x5e2bb8017023f 0x1bcc3bc82e11bc9) (w 0x47e08f8576844f 0x6da10ec4bd0439 0x2fc51641c7838e 0x18f410c8027005e)) (q (w 0xbb417387d10aee 0x18f41528219038e 0x5e00b8577023e 0x15dc00b812503e5) (w 0x19fc4b088e6802f 0x15fc34b40bf832e 0x5c405411f8d0e 0x9b417b835c802f)))) (q (q (q (w 0x1bac0a78688824b 0x1f7a0e3c4910d9a 0x2ca42b886d902a6 0xc645bd81051a7a) (w 0x166c40587d10296 0x34f4330869684eb 0x1f7c0a9816904ef 0xb9e3e8814b0db2)) (q (w 0x5a4189c6610d3d 0x15c437087e71652 0x166c13a833705ce 0x9d63e8880b0296) (w 0x5440b383130e09 0x9c4ec42e78296 0x121c0178c068627 0x34f40af87e7080f))) (q (q (w 0x1b84082831f0626 0x202c0a5878b05ce 0x35da173c2750fa2 0xc7c1898d3d080e) (w 0x1f44405814b020a 0xc4e13a82e70ae2 0x1b640a8816704ed 0xb9c2b887830626)) (q (w 0x9d613a87d10296 0x15c43c5815f0fcd 0x81c59242779aee 0x4960ca812485cf) (w 0x44a189c26f1715 0x64468041138402 0x101e0ab8b228403 0xc8a22ac15b1be1)))))) (q (q (q (q (q (w 0x12cc0f0432382a2 0x116e0ac845a83c3 0xeea235c10715b5 0x156422f4347868e) (w 0x117e02d846a8777 0x11ae021824d112d 0x1f44248c10d1015 0x14762cd87e6899f)) (q (w 0x22e209808b0ac1 0x2024217859b0fbd 0x15564c2874c8a93 0x14ec18c84b108cd) (w 0x17663e8880b0aee 0x68c088828f1971 0x138c043800b0b82 0x25642fc85c51432))) (q (q (w 0xb5418c83210696 0x1e8405883010f16 0x341c22c859b0e2e 0x2c42078b13082e) (w 0x1e2c16a89308017 0x103c68380878b36 0x18b43018086851f 0x205c2ec83e50016)) (q (w 0x15dc295880b099e 0x1f4413a80170aaa 0x15840048cda810f 0x1cda33fcc4f1462) (w 0x1b3e40580490412 0x16a42d586630135 0x1b84077847d0d9e 0xb543c58851063e)))) (q (q (q (w 0x1f9c24e83b90cfe 0x2864271828f010e 0x21c42fa86310cd2 0x2c31688bf0c06) (w 0x14ac40b85d907ca 0xc043e882750aee 0x5c2aa84cf1016 0x2e3fb87170f42)) (q (w 0x1f440178b83121d 0x21e405831f0632 0x1f44043801514f1 0x56405831f005e) (w 0x1ef400a85951971 0xc7c18c82190ff2 0xf343db40159016 0xccc3c586e5009a))) (q (q (w 0x65c2c88d0f002a 0x9d41048027005e 0x133c18f83190016 0x824405400b9016) (w 0x1e2c1288d84802b 0x540cb89b713be 0x9d4005869f03f6 0xc7c18c83210162)) (q (w 0x202c00b8555099e 0x13420687b68017 0x2c413a819713a6 0x1554267831f03f6) (w 0x2c122880b002e 0x202c267831f0412 0x202c267898e8017 0x21e12689de802b))))) (q (q (q (q (w 0x26e44d8ddf13a5 0x1343d78bd3063d 0x202c13a809b0082 0x5c2aa80b1099e) (w 0x202204dc00b0ae2 0x17e41a582d50b22 0x32443d78cd50b8a 0x202c13a83190642)) (q (w 0x155405884cf0fa2 0x343c0058571002e 0x15c43c1809b049e 0x2434209409b8016) (w 0x1522128c5c70c4e 0x2c409c82510b2a 0x1341e687ae84a3 0xc7c013802f04a2))) (q (q (w 0x1f4440582750136 0x15c400b8555099e 0x1664687409b8016 0x178c043881f0f06) (w 0x1a5c02181390b92 0x2c400585710136 0x259413a80170aaa 0x65a005c4cf1016)) (q (w 0xc7a005c00b002a 0x1f442bb896d005e 0x1f44405810d1016 0x2e00587b9002b) (w 0xe042c8828b06a9 0x5d42d0892f06d2 0xbc0a2818102fa 0x42c18f8015004e)))) (q (q (q (w 0x202c3e8800b1a7a 0x34f4085831f1532 0x5440587d10016 0x12c429d409b802e) (w 0x2a640c0814484a3 0x42c18f8017004e 0x202c3e8800b1a7a 0x264315428b802a)) (q (w 0x9d4013802f0292 0x2c69e810b063e 0x3674217880b0fa2 0x314c00a87b90136) (w 0x3fc488400b8516 0x1e642bf8758802b 0x9d62178b508137 0x1062145c9530dcd))) (q (q (w 0x220420a428f914a 0xca400481a286ab 0x138c50c8c4f1462 0x180c43885f50696) (w 0x8b61168c4e8013 0x5e00b82851109 0x1bfc37d848111f9 0xe3a194c6f10e06)) (q (w 0x36c4382438f872a 0x11f61bb88ea881b 0x15264108beb0985 0x1ad22ecc6930ec1) (w 0x37aa331cd631ada 0x27c3a1467f928e 0x7c09746938d66 0xb7c3b7410f821e))))))) (q (q (q (q (q (q (w 0x65400c46cf8d52 0x2afa378c0e701ca 0x65a39bcab303e2 0x80c6e2474d999e) (w 0x1ebe14881a28407 0x1c0a32bc6570f11 0x235439c428b8516 0x1e1416a880e8f8f)) (q (w 0x2ffc38148098e9e 0x7b42f348518df6 0x1bd2441c1c918de 0x11d43db488598c6) (w 0x1bfc02687b0910f 0x1b2c19887709123 0x279448b489791ea 0x4aa452ccf90382))) (q (q (w 0x221c3d2410f821e 0x9861308c12910f 0x90a453c3770821 0xfcc23648d180be) (w 0x87428943f388d2 0xebc5b4421d8a16 0x1dc0c489c891ab 0x2a6c3bd407780f2)) (q (w 0xae445b841691cf 0x23f66b387b091eb 0x1272487caa10ea9 0x29435c49119ab6) (w 0x229e45384130e96 0x1b4c3bd81670d21 0x14b429b49179396 0x2640748b5a8a5b)))) (q (q (q (w 0x2b540bb882a923f 0xb1448f811d01ce 0x118c29a84170132 0x15d417440e787ca) (w 0x127456a81890d86 0x4763dc814b1362 0x3ac08b83b31af9 0x10c44888774822f)) (q (w 0x45c61a89b102e2 0x27f4073853b023a 0x130c2a486470c62 0x314424c852d094a) (w 0x164423785950b26 0xe6426e836b06d2 0x26b45f580d3073a 0x312c3dc83951016))) (q (q (w 0x39e27888a91a9a 0x1d8a08bc90d082d 0x39a08ec7f70aea 0x130c06940e78aca) (w 0xba640584a50952 0x30d42ec81711139 0xe661d98a5c872b 0x19ea231cdb30eb5)) (q (w 0x15d468644c39b7a 0x118c2c8867b0986 0x14c408188588987 0x130c1c989a90ada) (w 0xdac07385930932 0x22a42c88d4d06d2 0xac28740e79016 0x15b427d81ab0a3e))))) (q (q (q (q (w 0x12a41b9892f0812 0xeb435284b90c76 0xac1e0886c8057 0x101453a402b875a) (w 0xeb435284a90056 0x202c45485911a9a 0x1eda015c4c301ce 0x188460883db147a)) (q (w 0xfb42048a130a76 0x33fc4058d4d0932 0xac33d863b0b22 0xae3fc88a9130e) (w 0x292c51e8c2b0a1d 0x10141ed8462880b 0x19ec01583a90782 0x202c4548d4d130e))) (q (q (w 0x15d43fc859119fe 0x101606780148057 0x87c616804114d9 0x70420281270642) (w 0xec64a8197049e 0x1ef448780ff0026 0xbc417a8ba50d3e 0xe540af817305f6)) (q (w 0x22a40a585950f16 0xbd633d82cb19fe 0x10a217dc5930985 0x127407980af07c2) (w 0x171431a81370272 0x1a7a079c5f90c02 0xd3c0cb825500b2 0x3284318425590f6)))) (q (q (q (w 0x30d44158b2b1362 0x1e2c09e82f9121e 0x47409880f304aa 0xb2c2ba87170f42) (w 0x2e92079c7b90082 0x126417a80f300ba 0x1cac06985930cf6 0xeb41c983cd1332)) (q (w 0xda41b580e705f6 0x11bc6a685750056 0x164467f880b1152 0xf6c4a1875a8057) (w 0x1d6c029868681cf 0x22a41ed83e301ce 0x1644073ccff1016 0xae2c9802b0cf6))) (q (q (w 0x6d40d781b31a8d 0x9560ac8d8c81e7 0xbea17ac3b310c9 0xe4e454880b075a) (w 0x1b821cac3df19a5 0x22a21f0c6cb0aea 0xbec1c9802b10d2 0x127217dc84b0057)) (q (w 0xb7c381439388f6 0x165c37f44058d46 0x15cc5ef86f28853 0x1c142b787011746) (w 0xa9c071447b9a7a 0x9ec00542a781d2 0x130e21a8d8c8933 0x13ee39d815b0d09)))))) (q (q (q (q (q (w 0x14b638184350d45 0x21e227ac4f50ee9 0x46a10dc2230436 0xa0c005422392da) (w 0x52c03c45318aee 0xfac22184208a93 0x1ad40b586aa8acb 0x58c36946878d42)) (q (w 0x1cae0278b4c8de7 0x14d456582250a21 0x15d43ab8119167e 0x11a439584870f16) (w 0x2384013802908da 0x1444085896e8a23 0x1cae1228b188a23 0x261c0a684531b5d))) (q (q (w 0x52c3bf8483090e 0x21a6014846c9097 0x1cac119486d804a 0x4c2da81970382) (w 0x222415d862d00a2 0x104058885d082e 0x279c015472b803a 0x2d5c395873b1536)) (q (w 0x1dec260840f0dd6 0x3d40158a9a8e57 0x26b41ba885d0e76 0x1cac1e380531112) (w 0x293c53c84870ef6 0x9443683e50052 0x1444375877f0082 0x3d44b7472b8982)))) (q (q (q (w 0x26b41ba885d0e76 0x1041e38053038e 0xf9439585110dd6 0x19b2436c02908da) (w 0x261a336c0f11a0a 0x71c644884b0026 0x1aac2d586110cda 0x26405080a9015e)) (q (w 0x1dcc3bf80f1185e 0x1b3437584590e16 0x2845ef87568143 0xf94436877516ae) (w 0x104014846d08d2 0x130420785110a02 0x251a050c0250e56 0x28605087810952))) (q (q (w 0x2843bb802516f9 0x147c2828a668143 0x3452207c6a50782 0xccc55b45058666) (w 0x1a640ad86fe8a23 0x13ec37346118f0a 0x134c2b4871c89f7 0x2ab45cc837289a7)) (q (w 0xaae01982aa8ad3 0x32d2336c56b0585 0x55c3814017802e 0x91467d471d8d82) (w 0x13a2395c34f0696 0xc1c0d087630eb2 0x4dc2da88db0462 0x1dde24e863910e2))))) (q (q (q (q (w 0xc36186830508d5 0xfc11483c10259 0x1dbc4038702807f 0x8c42f286350832) (w 0x1dbc18687028453 0xc1437448078d3a 0x201c21788db0eee 0x3d440542298452)) (q (w 0x202a3bbc3c70aee 0x201e2bb800b050a 0x1b0a425c95d032d 0x2822359c6b30ae6) (w 0x218425647bb8f76 0x32d41d68c6d14ca 0x3534188c3110aee 0x191c31a841890db))) (q (q (w 0x243632484c891b7 0x163a488c3111151 0x19dc20882e90ab6 0x17e42fd88bf1042) (w 0xc8c1a6876f0ee2 0x121c1ba83e1112e 0x56c114867b135a 0x14545d28cd3049a)) (q (w 0x312428783e50f72 0x9c050819708da 0x14c02e805f004a 0x11bc1d7802b0082) (w 0x21ac3bb89431436 0x8a64368311027a 0x6cc25e850b1a59 0x8a40da84b9035e)))) (q (q (q (w 0xc444548311075e 0x68418681dc8453 0x9345d2815b010e 0x334c020805d0142) (w 0x32dc6498a85032e 0xc4409e811d0a02 0x21e48882290132 0x12b453e886707e5)) (q (w 0x24441d68a1b010e 0x17c68540878eee 0x8a61e0852883bb 0x1dfc37c81510dad) (w 0x261c2b982e085d3 0x112451982e90946 0x4f4644814b029a 0xc341cb8dae861b))) (q (q (w 0x1124251842107fe 0x32240a580b91512 0x2aaa186c13d029a 0x1b82188ca931596) (w 0x2a545ef43238ae2 0xf8436e86d1041e 0x142e370856f0ae6 0x156e237846908ed)) (q (w 0x1b842b8850b0db1 0x15cc1d986d08a17 0x93c3af458f8db2 0xc8c2c745fb848a) (w 0x2172191c50b0dc2 0x1352285c3750082 0x160436545278a4e 0x19de12288dc8b1f)))))))) (q (q (q (q (q (q (q (w 0x1b5e26a81f517b1 0x7de1ce81f709fd 0x138a1cec5810da1 0x21c42fa834f045a) (w 0x18b4589422d8c06 0x180c2c3834a8df3 0x12745a887778c72 0x1436635850c8eff)) (q (w 0x502128ca1104a1 0x2b42436c0fb009e 0x2a7a46ecae1083a 0x2446507845f0412) (w 0x2b52393c0b70e4d 0xfac506491f8b26 0x21b2220c36b0882 0x5e4411486d82ee))) (q (q (w 0x24b60c28c9482f3 0x1f92498c28118fd 0x213e3a286b5109e 0x254e16c827b07b1) (w 0xc6a26bc50309ad 0x30a4281c20b1a8a 0x257633984ad1756 0x18ba4b0c42f1641)) (q (w 0x13621acc13d06b2 0x35141ac471b8e36 0x25961a98a6286b3 0x353233cc1090cf1) (w 0x33bc40a435986b2 0x25d62c3881492cf 0x10f44b38b51150e 0x1e1c35f817105be)))) (q (q (q (w 0x27c66a496786b2 0xf6c64987b2930b 0x204c2bb8591101a 0xdfc3ff496792ce) (w 0xc3c11987c30382 0x26b44a183750082 0x242c2fc8845117e 0x32d4043875105a6)) (q (w 0x1afc0b887b30aee 0x1e1c4b3869b049a 0x259c65f873306b2 0xdec26b83ca8fff) (w 0x259e2cb87e289af 0x17dc380498f8ffe 0x250c3a88041080e 0x1afc1268cb5010e))) (q (q (w 0x1a6c39983590f0e 0x10ee3ff87e30876 0xdd40768b751399 0x335430981370f86) (w 0x1e7438a804d198e 0x32d422c85010fe6 0x203443d85f90b8a 0x1f8c0368733131e)) (q (w 0xd643c386bf0ffe 0x26460c286608c27 0x32d421d86130e02 0x1c02309c7ff0fc6) (w 0x1d446568041080e 0x1ecc04383ad1286 0x20341278cb50c26 0x1e1c35f8733131e))))) (q (q (q (q (w 0x1c9221dc43b06b2 0x10ec16f88130ffe 0x15dc1ac87870d7e 0x85400780688877) (w 0x17742dc81fd034e 0x3404080030b46 0x207c44d846b017e 0x15da006c24f0086)) (q (w 0x3e6a68cb514be 0x353463b867917f1 0x165c406800f0942 0x3434d4069996a) (w 0x10ec062879d0e2a 0xe1c6a585770a02 0x211419887f3130e 0x51c2ff85bb0bf2))) (q (q (w 0x205400784870dba 0x1e1c2cb880d0e66 0x1c0465a806d06b2 0x264071400d80d2) (w 0x2fe1548cd51202 0x1ecc4d687291351 0x1c040068013017e 0x51c2fc85c500d2)) (q (w 0x120c24384850dba 0x203400784a1130e 0x7542cb88151a9a 0x1fcc2bb8cb500da) (w 0x10ec1ac87870e66 0x15da007c8b9001b 0x3c3d980699926 0x2fe0c48402801f)))) (q (q (q (w 0x35342bb84ad14c9 0x38e65a85770766 0x51e1bb842f0829 0xa4c12381e10abd) (w 0x270c1a5834f12ea 0x134007871505aa 0x171c41d80e30982 0x33542e283d70bf2)) (q (w 0x1a43d987e30e66 0xd643c3800d00da 0x1d4405c8aa68313 0x69e21d80990312) (w 0x1b742668c3b1389 0x9ac4c082e70a52 0x35345b58b390a32 0x1d442fc8313102a))) (q (q (w 0x1ccc66a81890b8a 0x10ec1ac878700da 0x1ecc007880d0aee 0x1a60d380e300d2) (w 0x2ce428c820719c5 0x10ec1898d4d16d6 0x1dfa0c4c577196a 0x31820eac2d519de)) (q (w 0xfa41be8373041e 0x75421384210846 0x1f8c3f988151a9a 0x32d42bb800d00da) (w 0x2c43e183590f0e 0x20340d381890ea2 0x2af40718069001e 0x24ba007c00f101a)))))) (q (q (q (q (q (w 0x132c4df84d714f2 0x144c2878867095a 0xeb44d6802718c2 0xf8c4068cc11286) (w 0x1a6c00687e30fe6 0x3e65a8577001e 0x10ec034c17d0cc1 0x3302071c00f0e02)) (q (w 0x1c0407185770bee 0x32d400687e3001e 0x41c3f98910801b 0x91444d400f801a) (w 0x37ac63787870082 0x18bc1908221027a 0x2643f98aab1526 0x1b46a2800d0412))) (q (q (w 0x3e2bb800f0e02 0x33041ed82671019 0x62616c82b681c7 0xaf20d3c00f179d) (w 0x1643ea41d5886a 0x96412f8b3880b3 0xc943b64215801a 0xb54036800d096e)) (q (w 0x99e0e783ba8443 0x37a2154c95d0019 0x2de215ec00d0082 0x166440682a900b2) (w 0x16644f08577001a 0xa26043828880b3 0x2cf4549829f1a46 0x15dc6a68c010416)))) (q (q (q (w 0xb542f742a9801a 0x9ec3a88313911e 0x8f454981b904ce 0x30041058b3d0642) (w 0x3534006857700da 0xaa440685911026 0x3202cc0590f0e 0x16602c83c701c6)) (q (w 0x434549829f0511 0x15dc65a80590f66 0x4345554059801a 0x32d42bb800d00b2) (w 0x189c6c44059979e 0x1644b3406d8b8e 0x7c40f284d881c7 0x8540868aa284cf))) (q (q (w 0x32d45fc800d0416 0x38c5e7880d0aee 0x8dc223871a842b 0x8541bf88e90c3e) (w 0x1643f18bcf001e 0x85607187c3001a 0x8f2144ca5517f1 0x108c339820b137e)) (q (w 0x127c0d3c1a71a9a 0x1f0c00680590fc6 0xaa62bb80e3042a 0x8543e181a70019) (w 0x3532071c57701c6 0x260c1548cb50756 0x1643f180e30fe6 0xa245fe40e38f86))))) (q (q (q (q (w 0x1f8c0068041057a 0x1c020d3c00f00b2 0x6e413c8c4f14aa 0x253c4398deb12b6) (w 0x17e42e288af034e 0x164c409822105aa 0x38c02c87e30ea2 0x1e1c40a800f101a)) (q (w 0x38e6a6800d12ba 0x38c0e78c1515bd 0x3534339820b001e 0x346a68503001a) (w 0x15dc02c87e30b2e 0x38e0308b52801f 0x15dc6a685970ce5 0x12b402c87e3001a))) (q (q (w 0xa04130400d801e 0x1b0a007cc191956 0x15bc36140599906 0xc7c2d78d26834f) (w 0x1f4210ac2330bc2 0x886317896d152a 0xfbc2b88c0b0d75 0x302436186b3186a)) (q (w 0xa265aa800c84f3 0xaa623884730bd1 0x1a1a15ec0c110d9 0x1ad46ae834512a2) (w 0x2b5c0064325907a 0xfbc05e8c108663 0x2544604813d0d6e 0x2e5461a43598916)))) (q (q (q (w 0x1aac1ac8c0907de 0x1745c04359864a 0xd643a0867d1472 0xd6619286ab0d6a) (w 0x358c1bfc661187d 0xd6635a814b06b2 0x1f743f084df109d 0x1d3a1d5c7e51602)) (q (w 0x8ca201c6bd014a 0x16bc0dd8c4f03be 0x77e2e485e30b8e 0x10ee415809f04f1) (w 0x32151c4bf0545 0x129429784478a7a 0x424467446b87ca 0x2f9410f8c988997))) (q (q (w 0x219c43e8aa30636 0x330c12f8bda899b 0x9845ed44d7957e 0x1ed4121823d00a2) (w 0x140e3fa8aa3099a 0x2b4c29a867f1a6d 0x112289c4cd0132 0x25b4289452f918a)) (q (w 0x56c29780b10f8a 0x1c0c18f827b0f6a 0x1d4c3fa8aa308be 0x1a7411f80290372) (w 0x26740eb81e5171a 0x2cd2289c4cd0a06 0x2b4c2cc8d370a6a 0x26405887c512da))))))) (q (q (q (q (q (q (w 0xcdc36f814f0a5e 0xa434e85130f12 0x75c0f2823f171a 0x117c38185030372) (w 0x2a8c26687b50fea 0x9ec4ce87530636 0x2f920a7c921063e 0x82c5518deb16ca)) (q (w 0x2f94014890883af 0x75c1058aa30636 0x75c26b814e83af 0x75e10584cd0f6a) (w 0x1e0a11fcd9d004a 0xc7a266c78b0ae2 0x7c01083b31afa 0x297c4c3801300ea))) (q (q (w 0x15cc3c182e10142 0x28cc44e87570ae2 0x71c174814b02a2 0xb866448323029a) (w 0xb84174c47b1749 0x1222170cc890b2e 0x11ee6298d0f07b6 0x2f4426bc5710ff5)) (q (w 0x1aaa281c48906ee 0x55c33e4325864a 0x56c35145138d02 0x1e12289c51302da) (w 0x18943b3453d9baa 0x154450945a38ed6 0xed44c345519492 0x166c56a45b990d6)))) (q (q (q (w 0x1776472800c8b77 0x321f7c3ef0019 0xa0c00642818502 0x14e629c800c8507) (w 0x3229bc5370019 0x12a4006453b8a76 0x154e29585528953 0x32257c52b095d)) (q (w 0x14d400645338a66 0xfd629583f48a6b 0x321f5c3eb0019 0x14ac14643ed87da) (w 0xa16142800c851b 0x12b22f7c96d0019 0x26ac00644ad8a56 0x187e513800c8c27))) (q (q (w 0x3233cca490019 0x2104006467f9486 0x196e32d800c8d0f 0x32333c6670019) (w 0x292c006454d8a9a 0x1a7640c800c8d37 0x3235fca6f0019 0x2b6400646dd8e42)) (q (w 0x1c064cc800c8dbf 0x2b7238ac52b15c5 0x211c006471b8a56 0x1c965a5800c8e43) (w 0x32394cbef0019 0x2f1400647339752 0x1db6601800c8ea3 0x322a0c52b0a81))))) (q (q (q (q (w 0x21e4006477f93ae 0x179e2f3800c8f0f 0x323ceca050019 0x30ac00647b395a2) (w 0x1f1643b800c8f87 0x323eaca410019 0x206c0064495892a 0x1fce624800c8fc7)) (q (w 0x322b3c5670019 0x31fc006454f8a9e 0x1ffe54a800c8ff7 0x32406cca70019) (w 0x284c00648139a06 0x20662958d4c902b 0x3240dcd750019 0x14ac553481f9afa))) (q (q (w 0x2106481800c907b 0x350a423c52b1b01 0x23cc006484f8a56 0x46e08d800c90d7) (w 0x32432c8650019 0x2bac006463d8c7a 0x21e64c4800c90ef 0x288243ec99d0019)) (q (w 0x2d64006489d8a56 0x2316529800c9173 0x319a07ac0f50019 0x7cc00648cf8a56) (w 0x18be295862e83e7 0x15da472c52b1969 0x234c00645778a56 0xfce29583f291a7)))) (q (q (q (w 0x3217ac2f50019 0xe6400642238446 0x86e10d800c8733 0x32295c8830019) (w 0x144400645058a0a 0x220e498800c8a23 0x322b4c5690019 0x94400640a18142)) (q (w 0x237646e800c84a3 0x32474ca690019 0x110400645658aca 0x3e007800c8883) (w 0x32479cca90019 0x154400642e185c2 0x15466708688801b 0x41c55184b908bd))) (q (q (w 0x35bc3f349018416 0xfbc66e89109207 0x24460838d990e36 0x37ac5b28bfb1b41) (w 0x82455189110fa2 0x2ac2488c10700b6 0x1af2490c05b041a 0x54c37e49319afe)) (q (w 0x165439d495d8db2 0x25b645186e692cf 0x24ca4bac59b0e75 0x259a0c3c1870302) (w 0x5644b6496782be 0x1d140a986e69303 0x1f24c4c59b1146 0x2ef403e498f81be)))))) (q (q (q (q (q (w 0x26264c486c89333 0x266e1b7840b0735 0x262439d815112d9 0x52c4f4496d8d92) (w 0xcc4b6498992da 0x4a44ea8222933b 0x14c01480250186 0x52c070804f0066)) (q (w 0x88a4d2c98912da 0x1b1425189ab8ade 0x9403e8bbd0e76 0x34406180330052) (w 0x13c04887550296 0x26244b689a500a6 0x26f62b98742936f 0x11444ff89730aa9))) (q (q (w 0x1d245de873b0d8a 0x52c4ce807c937f 0x27fc082890e9387 0x270c4b68091137e) (w 0x269402789b701d2 0x26624d2c14b1312 0x2a924dbc14b05e6 0x1f409781ed054a)) (q (w 0x52c2c9848f122a 0x13c03a407d92da 0x52c03e848f8d8a 0x1f639d89a501ba) (w 0x1d2403e8451091d 0x1d1203ec73b0296 0x1f401e845114c2 0x1f64b687490e76)))) (q (q (q (w 0x1f4511803b136d 0x4a203ec9a512da 0xa401280c31356 0x1d540a5804f00a6) (w 0x26944ce80cf12da 0x123e4ce814b00ea 0x1b142c98d8305f9 0x26941a28989009e)) (q (w 0x52c24782a7133a 0x266439d498980fa 0x267424782a71312 0xfa03ec14b00fa) (w 0x49c0498373004e 0xfe4b6814b0e92 0xfc55d8a610e75 0x1b1201fc74512da))) (q (q (w 0x325c19e873b009e 0x25b401f8aa50122 0x1bc0088013004a 0x2fa01fc07d00d6) (w 0xfc54b84a3004a 0x52c3a4806f00d6 0xfe03e801312da 0xff2035c2a505f9)) (q (w 0xab414f853b0206 0x128c55289d50892 0xfc0088549043e 0x1f40098a970296) (w 0x128a037c74912da 0x36e0098a9701b6 0x4c54b803d1199 0x4bc0378128853f))))) (q (q (q (q (w 0x1d2454b80db053e 0x1f4009896d0296 0x1cec41186c480df 0x444b6814b1576) (w 0x36e037803f00fa 0x3ec0a080cd17c5 0xfc03e896d0296 0x15e408d414181b6)) (q (w 0x1c409388670186 0x1cec06a80cd06ba 0x52c03781410d8a 0x25b431d874301b6) (w 0xa7e03e80130e92 0xa960a58d691445 0xa94378899b08ad 0xdca152c14b0e92))) (q (q (w 0xa9408d85651606 0x259c01f801113aa 0x1b1439d87450dce 0x25b431d806f0282) (w 0xa7c03e80130e92 0xec511839a807f 0x52c3a4803f007a 0x504362873b12da)) (q (w 0xd7201fc29f00de 0x52c04880d9177a 0x288c1ae429f92da 0xfc097803b00e2) (w 0x504362873b053e 0x52c03e806f01b6 0x373c3a2403f92da 0xfc342859b1146)))) (q (q (q (w 0x1bc45184fa80df 0x55c4ba403f807e 0xfc35388a30dce 0x1bc4c0874480df) (w 0x219201fc03f0d4e 0x121c08d406f8752 0x1f6339870680e3 0x1d0a06dc48713fd)) (q (w 0x5062b98731180e 0x19ca14fc3a9180d 0x5043aa42a58952 0x243c06d8a810e7e) (w 0x229c460842c8283 0x109c22987211266 0x1cfc3dc83730946 0x1cc41f283ef07da))) (q (q (w 0x1d0c6038b950752 0x64406d85730aaa 0x1d543a781410d0a 0x243c2cd85970b26) (w 0x14a206dc74913aa 0x5cc347414184d6 0x1d820c8cc170336 0x9ae3ab86cb02d6)) (q (w 0xa9e17982f7036d 0x1dea17ec1710de5 0xbf619282fd17aa 0x1a5a1fecd630de9) (w 0x1f220b4c6d902d2 0x25ea216c6d102a6 0x1db2229c8e1009e 0x216222bc4a50a7e))))))))) (q (q (q (q (q (q (q (q (w 0x302c487448f90ce 0xecc2f744fb87de 0x13ee27d85548a93 0x28022bcc64f0ab9) (w 0x1062327c36d0976 0x41c38d45ed8bda 0x193e25c864e8d1f 0x1a42362cbb10f4d)) (q (w 0x38c5dd46f19abe 0x1bce16a834a81c7 0x1a3e34781cf11ed 0x30dc6b583df1ac9) (w 0x99413185ba8e43 0x253c2bb42658d1e 0x12bc071426584ca 0x1c842ca8bab0396))) (q (q (w 0xccc2cc80550d1e 0x240425740e384ca 0x4f444e835c8e43 0x2d4c11c8237027e) (w 0x1a3c13280e30e42 0x2394085831081c7 0x1ada09fc3390aee 0x15045f281b70f76)) (q (w 0x37ac2bb42659692 0xd0c55a817504ca 0x41c0a2814b027e 0x2cfc2bb413f8642) (w 0x38e071805b027e 0x37ac0db81071545 0x1a3c32785770416 0x1e2a09fc19700b6)))) (q (q (q (w 0x65a0bac897064e 0xa3c37942659222 0x12f425d8c5a851f 0x346a188c24f0fe2) (w 0x6cc0d781b50b26 0x6bc2b987bc864f 0x15063e681b50366 0x128a327c4871729)) (q (w 0x278c5e6468f890e 0x1eac3a887eb09be 0xc442cb87f11352 0x164c04a87f5032e) (w 0x1fb42e98749064e 0x3cc2b8876d0efe 0x12e42a087bd1976 0x12ec1b884bf06da))) (q (q (w 0x6d40d78b49097a 0x12e449d43118366 0xdb658e8327897a 0x15043f883110fb6) (w 0x1fb42b887f886e3 0x31e4383437186e2 0x15c43bf87cd0fda 0x6d43de80f30ae6)) (q (w 0x12ec0d984bf035e 0x6bc0da8cbb0972 0x6d465d44bb8366 0x10422a0c1b3035e) (w 0x1fd460e888f116e 0x1eac2c881c106ee 0x25419385d3032e 0x1f343f687490eda))))) (q (q (q (q (w 0x3cc2b985710efe 0x337413d83e50f7a 0x12ec3f5854111a6 0x12f425f84b906e2) (w 0x6cc0da81af1692 0xdb43f640958622 0x1ef42b985710f9a 0x1fc40da81b3035e)) (q (w 0x1f6a079c0950b32 0x25604a80f30b36 0x2222079c09914a9 0x247420941af80a6) (w 0xed41d383ca8367 0x57c3c241b5812a 0xc9e20b87b88623 0x205a1b6c0870185))) (q (q (w 0x225c3ab43719a0e 0x1cbc29c417582ea 0xdb420e88ee874f 0x12e60c5812886db) (w 0x22d2230c46116bd 0x209c1e644bb8382 0xc9a1b6c36d00ba 0xf9404c8375083a)) (q (w 0x12f602e8a1e864f 0x2ac20bcc05d02f1 0x17c53989dd17a6 0x11b225fc36d027a) (w 0x6622a0c3af0206 0xdb420f419986da 0x12e412881268ba7 0x2392128c18b027a)))) (q (q (q (w 0x4b225cc36d0a82 0x8429b861f0812 0x4044f6831b0956 0x375c29d4541866e) (w 0x102c06680910aae 0x2a12205c12d024e 0x7e40db453b803a 0x24241a88353019a)) (q (w 0x219c2058251067a 0x15043d984ab0a76 0x7640c5859509ee 0x4f40cc84bf13ba) (w 0x36b20fcc09506da 0x12e40fc42518042 0x4f406180bd0b32 0x364c25c87b283f3))) (q (q (w 0xec4255802f005a 0x30c1b689dd03f2 0x110c0da41f9827a 0x2f406181f90836) (w 0xe403a41b5827a 0x11240c58ad5004a 0x2b520fcc0951086 0x9b46f943518892)) (q (w 0xcfc0db835106a7 0xe40fc8127067a 0x30c06880d71086 0x6d409e80bd0316) (w 0x442dd4039812a 0x4f405e81b501a3 0x7e604a8a5081af 0x1a741468553055d)))))) (q (q (q (q (q (w 0xdb61fa811a86a3 0xd4609e871506a1 0x88c1a8859b1b95 0xdac1cb80230b2a) (w 0x62c09581270032 0xdc01081b70066 0x35406b81f9024e 0x4f405e818b0186)) (q (w 0x8604a8039036a 0x840758995054d 0xe409e80bd0316 0x239408d4021812a) (w 0xecc6c9880a81af 0x18c096803101ae 0x95c01b82171066 0x16ea018c18b06ba))) (q (q (w 0xc40db8037824a 0x24406781b50186 0x25409e80bd0042 0x18e0da85ba8063) (w 0xc40fc812106a6 0x4f405e8021019a 0xa9c06880ea8043 0x62c19f81f9022a)) (q (w 0x10242a94031812a 0x43c08d828d055e 0x9a41ab80cd036e 0x940c5807900ea) (w 0x4040188037003e 0x6d401c80210206 0x165409e80c3017a 0x7e2cc8063012a)))) (q (q (q (w 0xdca010c5311015 0x2544214031812a 0xe604a8982806f 0x19e2031c09508a1) (w 0x2540db40cd812a 0x34604a844a819f 0x1b72075c0950c75 0x254607412b812a)) (q (w 0x6d604a8be88317 0x1fca0dbc0951821 0x25440d41f9812a 0x95e04a8876842f) (w 0x2fd21a8c095130d 0x25454b4353812a 0xdce04a845e86af 0x3272205c095127d))) (q (q (w 0x254695441b812a 0xe6e04a839a8887 0x2352225c0951b45 0x2541304451812a) (w 0x117e04a856884c3 0x3a006c0950019 0x2542dc400f812a 0xa9e04a82a68973)) (q (w 0x62204ac0950889 0xf5c67b4189814a 0x1bb437b86e30696 0x11142c8828a888b) (w 0x1bfc12485f90562 0x1bba222c6eb049e 0x126c5cb84451922 0x1116375824d0d02))))) (q (q (q (q (w 0x1a0225fc5910e05 0x1bbc5cf824d1922 0x14ee195834a8a63 0x19d42fc83470c1a) (w 0x10dc25f43478492 0xe3429883d3068e 0x1bdc3718445093a 0x93c37f86310dda)) (q (w 0x15c43d043478dd6 0x1e3c05885c2871b 0x12fe2c08790888b 0x1db4018840905e9) (w 0x1026254867f146a 0x14c63c885730f41 0x15bc3d045418812 0x22e451585388aa7))) (q (q (w 0x344c2b084dd0a7e 0x18b445f85f50cd2 0x1e4c16a842f0822 0x16442cb87730f3e) (w 0x12a41b1835f0b32 0x15043c7838d0f32 0x15062a9838d0f32 0x302c2abc5750eb1)) (q (w 0x1e842b9879107de 0x187c32d89c08ad3 0x15cc3c885b987de 0x1e842c885690956) (w 0xd2433b871e8ad3 0x161c0dc81c10eb2 0xd941af84c90aea 0x19a42b085710f32)))) (q (q (q (w 0x18a445f860310b6 0x1e3c21784110c5a 0x1e8416a856f0ad2 0x165c3b9879f0f26) (w 0xd8c1af85990b22 0x1e422a0c5410f2e 0x21cc4a1875901ee 0xd8c1af885d0082)) (q (w 0x15a64a1879081ef 0x16ee3ac85750f41 0x15a231dc4dd1319 0xd7c49e45698ae6) (w 0x2464447465b86ca 0x57c2c987928ceb 0x1e3233bc7730dda 0x15a43c6467987b6))) (q (q (w 0x164c3c983db0f42 0x19242da82330082 0x1e6c38f81c10cb6 0x83c59a45698a82) (w 0x1e842b987910216 0x15042b487970952 0x1e6c4a186788ad3 0x251c2a085930f26)) (q (w 0x154c1c687990952 0x19e63d085730f22 0xb3416882130e69 0x21d433b834f069a) (w 0x196c32486030b6a 0x1e542b486790f2e 0x1dcc12783010e1a 0xe343cc85410f36))))))) (q (q (q (q (q (q (w 0x246a2b4c5530e3e 0x17d46e988750642 0x189432486030b6a 0x93c1b2835f0382) (w 0x19e616a85410f36 0x169426e829b09c9 0x1e540dc81bb1172 0x6ee2a0879b0e1a)) (q (w 0x22e438381e516e1 0x148c03284dd0d16 0x8cc2f880410cb2 0x1e6c12782b10cea) (w 0x14540a584a90a82 0x1c7c33c87970bba 0xacc12585a689cb 0x178442285af0caa))) (q (q (w 0x14542ea81bb09ca 0x7ec10985dd03fa 0xc04000870d0f2a 0xb542a0879b049e) (w 0x1c7c3cc86790f2e 0x79c69240018642 0x31c45c87070d5a 0x157c2b084dd084e)) (q (w 0x26413d85390a7e 0x12a415882b70566 0x6ee2d7883b0296 0x22e426e858d0f41) (w 0x20ec32a81bb0372 0x15043cd85e1108a 0xad406386ac8497 0x14e4193827b01d2)))) (q (q (q (w 0x158c29f8427102a 0x20ec2d786270abe 0x1a2a063c14b0952 0x7dc0f8806500f6) (w 0x6e402088b917b2 0x4125822f0462 0xb542a0879b049e 0x1e7c33c87970952)) (q (w 0x60a587990e3e 0x1b5c26e81f7018d 0x6ec0dc82891172 0x93c00083490bfa) (w 0x12a416a85410f36 0x1c7c3cf86790f2e 0x160c3d040018f32 0x15043cd855f0a46))) (q (q (w 0x320462c40c78f3e 0x22e438381b90356 0x20ec32c80c709ba 0x17e42fe85ff108a) (w 0x1e5c2548001069e 0x15a43cf82d50cf2 0x1e6c3b9824f0562 0x1c7c1c687990a82)) (q (w 0xf6c3c940018aa6 0xeb41f78a2c818f 0x15bc2b987990f22 0x286a0ddc7a10ae2) (w 0x1e643cb81f78952 0x18a442d85710cb6 0xd8c1af842f0822 0x166c3c9422f8f42))))) (q (q (q (q (w 0x16543cf822f0497 0x1e842b781bb0f1e 0x92a0ddc0010e3e 0x1e6c0dd878d07b6) (w 0x1d62000c0010a82 0x42dd41bb8af6 0x8be254882c8003 0x123a125c4a915d9)) (q (w 0x7743ac84bf07de 0x772193c0010562 0xc9c04d80010562 0x15f455787988137) (w 0xac43c885810eb2 0x1e62193c00100c2 0x1844a18363871a 0x1e62193c3270002))) (q (q (w 0x19dc3d080f70ae2 0x6e437680010b2a 0x216c31284c90f3e 0x1114316862910e2) (w 0x26c3c783270dda 0x1e6c3cb836506be 0xeb45c3409b8a82 0x6ec000857711ca)) (q (w 0x1bb204dc09b095a 0x422285c301e6 0x180c17084b681e7 0x1e4432483ef0c9e) (w 0x1e7c2b982d50c4a 0x166c2c987a10ee6 0x15043cd836506be 0x1e5c1b180011222)))) (q (q (q (w 0x12b4339857681ef 0x31c000854101ee 0x26c3c685410f36 0x3cc34540c78b76) (w 0x27f41ed879307be 0x26c3c685410f36 0x248437640f3818e 0xf2430a8627088a)) (q (w 0xac41b088730082 0x16ec04d878d0002 0x191c26481b9018e 0x1e5c1af836501e6) (w 0x26e3d085710f32 0x42a082a50b75 0x604d855306c6 0x1cf43d088e90aad))) (q (q (w 0x2a000c3630002 0x2ec420409b850a 0x3ce6108728818f 0x2762000c0010a61) (w 0x154c00040f78082 0xdac1f880cc8003 0x12a46d08ae08377 0x4ac1b580cc864f)) (q (w 0x111c1518b250b26 0x1a1c0f584a90a6e 0x2c9409542a38512 0xfac44180cf0b26) (w 0x1a1c0f584a906d6 0x4ae19382a30512 0x108c27882c1074d 0x4ac1f880311586)))))) (q (q (q (q (q (w 0x17741df845f0546 0xc9c34382890952 0x13fc1b487008257 0xa042a786671586) (w 0x4ac017869b043a 0xa2434381eb0952 0x164c066412b864e 0xefc018837d07e2)) (q (w 0x1d420f5c12b0952 0x147c0d584ff0762 0x17741f585970547 0x7ac1b583bf0ffe) (w 0x1eca193c5930952 0x2f6427f82c100fa 0x147c15181ab0842 0x117c3ff85dd0b2e))) (q (q (w 0x7ac333836b077e 0x1f619385930952 0x7ae03e802f0d35 0xdbc151c5970e01) (w 0xc9e03e81eb0a0e 0x12a40d682810e0d 0xd7c5cd821c86bf 0x2e9a10ec4a91172)) (q (w 0xe3c27f86d7035a 0x2e8210ec4a9043a 0x874399880d035a 0xe0420e8da1041e) (w 0xc428b8593019a 0x7ac283812b0952 0xa8a095c32700fa 0x1f40f5850706d2)))) (q (q (q (w 0x1f40fb812a80fb 0x4ae4438a5880fb 0x7ae3578d490f45 0x15dc287840f1031) (w 0x434107862e843b 0x2b3c2bb88e51032 0x108c10e84ed09b2 0xfa41e0803106fa)) (q (w 0xecc6058a5f0a1e 0x2064472820f021a 0x1f9a10ec4270aee 0x18ba151c59b02b2) (w 0x2f7c2bb4327821a 0x8764728819043a 0x23921afc2490b59 0x355a1b0c819021a))) (q (q (w 0x83c16f831f0036 0x1e2c2bb80b9034e 0x20641b0856f027a 0x2b2c1128ce2834f) (w 0xc6c162813d11ca 0x15dc16581a7041e 0x2f7a1b1c81906c2 0x83c1b1840b039a)) (q (w 0x239416581a7058e 0x1f9a0d3c8190aee 0x11bc243832114b6 0x4f43c58a5f13da) (w 0x8742b7857711ca 0x15da0d3c1a71032 0xecc18f8819177e 0x15dc47281a7041e))))) (q (q (q (q (w 0x69e1b08819027a 0x1b0c3f384490d1d 0x52c186815702be 0x1e2c4728131034e) (w 0x34d20d3c56f027a 0x1edc2cb81851a9e 0x1c1405d8143010e 0x8761b0856f034e)) (q (w 0x13c3f380871791 0x69c382888d043a 0x1e2a0d3c3610ade 0x69c193421d8b36) (w 0x1e2a0d3c8e51032 0x55c10e430d8a3a 0x69a10ec1590fce 0x69e2bb8819041e))) (q (q (w 0x37ac5b28aa3019d 0x5dc43143278416 0x80e0d5820286c7 0x286415c87af189d) (w 0xd9600088710bea 0x1aac34481550dd5 0xaac10041558a26 0x11cc23886068403)) (q (w 0x12a4399436f8002 0x5940b1830c871b 0x13c6a9430d8dc2 0x3f43c5814502da) (w 0xe3e454814b120e 0xe3c10ec21d0e09 0xaf4382430d861a 0x5b40ab86e10d3e)))) (q (q (q (w 0x2e1215ec0c502c6 0xe3e06282b101fe 0x52c1c782a30e09 0xa8e15882bd0f16) (w 0xa8c37081650a39 0xa8e15882bd0f16 0x58c37080ff135d 0x8741f7859b0f16)) (q (w 0x1e2c0278a3882c7 0x5bc0b886e10d3e 0x8740b187e702ca 0x58e18682a3034e) (w 0x14e20b7c07d0fa1 0x2c25488b90c76 0xad415b827b0372 0x7e2151c5af1076))) (q (q (w 0x2be215ec7d10922 0x354a1c7c03108be 0xfac21043a7849a 0x22a21c7c45f071e) (w 0xe3c1df87c3041e 0x14fc29c438f8952 0x3b419343b184f6 0xefe2718a190082)) (q (w 0xf0615a88c30269 0x2cd20f0c29b03c1 0x83c3ff84a9005a 0xfa6254800a8537) (w 0x26b21f8c1830285 0x622205c9430a16 0x2094271440f8382 0xa541b744458de6)))))))) (q (q (q (q (q (q (w 0x18c42b0849d1aaa 0x171c2e283891076 0x57c50c88bd0ca6 0x1d3c3f787851012) (w 0x42194471901e 0xe00080028867 0x16aa239c0010b51 0x4338448f8002)) (q (w 0xd9e00083668923 0x17a225fc0010c11 0x430644e58002 0x13fe000859e89e3) (w 0x30120dec0010379 0x423f45078002 0x142e0008c9e88ff 0x1702275c00109d5))) (q (q (w 0x40d145138002 0x13a600084e88347 0x2221cc0010871 0x424940098002) (w 0xe4e00083928927 0x21f2000c0010551 0x302c68742a98202 0x198a28ecd1707de)) (q (w 0x30ca1fec3fd0262 0xdb45af4523820e 0x10ee098843a86db 0x38a12ac43104a9) (w 0x942d040e39222 0xdee1bd88ee8a63 0x166433d8d3910a5 0x9c49781af1b26)))) (q (q (q (w 0x14c02e83af0746 0x36bc4e743a38b42 0x1a3c1d145378296 0x2c141b583970a6e) (w 0x30c0a58053070a 0xdae2d0805d010e 0x334c5d2815d0cf5 0xdae1b58a76870b)) (q (w 0xebc234837b06a1 0x2b1453d845086f7 0x14c1d7836b06f6 0x3aa1b5c5a100ba) (w 0x14c5628469076a 0xebc1b585a100ba 0xc721b5c36b0972 0x2e94287881f15ee))) (q (q (w 0x376c39d431d9a7a 0xdd41cb885d1b5e 0x23bc18e83c307ca 0x12842cd846d07e6) (w 0x30c2cb8593093e 0x65c04383af0f72 0x9c02980410f7e 0x120c1a8848706d6)) (q (w 0x168402e85d7090a 0xebc2eb835112aa 0x12b450d8576863b 0xebc43083af0bde) (w 0xdd442e855486a3 0xdac2d080410796 0xf941a880870f72 0x17469e83af08da))))) (q (q (q (q (w 0x16641a3437b8b42 0x192441085b50466 0xf2c38283750992 0x1bd437d88530382) (w 0x10621a3c1970dce 0x16443a988c91196 0x1ee41e5840b06ea 0x1ffc50d84a5068e)) (q (w 0x11a4237837b004e 0xd441f9846d07ca 0x14c02e836b063a 0x21c3df85a10082) (w 0x102c49a43a3875e 0x12941a387b90746 0xdec01387ff1436 0xd441f9846d07ca))) (q (q (w 0x14c02e836b063a 0x21c3df85a10082 0x102c3a243a3875e 0x1ffc25283470746) (w 0xfcc1f2837b1436 0xc741a887b908da 0x14c013805d06d6 0x21c1d785a10082)) (q (w 0x119a02ec5310f7e 0x16d411a431d87de 0x1324287864903f6 0x128a1a3c4a50956) (w 0x11c118435186ae 0x3b441b436b849a 0x13041dd437b97e2 0xe8c1f488028747)))) (q (q (q (w 0xdec6f38591102e 0x1e2c14282cb0ace 0x1dc407a804d027a 0xb43ff8d1086f7) (w 0x21f440b83bb021a 0x19946f381fb0b22 0x179c04c81b9120a 0x13409e837b0f8a)) (q (w 0x2042016c77101ea 0xb43f385970dca 0x13409e878b050a 0x1e72016c77101ea) (w 0xcec19c87bd0b26 0xce6154863d041e 0xbb43de82190c79 0x1f9c154833905c6))) (q (q (w 0x55c0af82e10d86 0x86609e878b0262 0x3d219cc02d032d 0x1044a78197009a) (w 0x26c3b8437b826e 0x3cc10f827e8137 0x65c10583171526 0x26c3b88285005a)) (q (w 0xb408c8704805b 0xb63b882850136 0x1c1204dc2850231 0x17e42e2809b06f6) (w 0xc8410f80ed0696 0x1e2c10387d510fa 0xc0419c409b827a 0x9144a7800a81e7)))))) (q (q (q (q (q (w 0x942e285f9069a 0xc8443e80ed026a 0xb1431e80990412 0x3cc09e878b050a) (w 0x1ef404d800a81e7 0xb2c01682e505de 0x26e142830101e6 0x18f419d81071971)) (q (w 0xbbc3de8285027a 0x1c14180802d05ca 0x156c543402d8136 0x268c3f38591102e) (w 0x337c6f3869f12a2 0x82401781971062 0x41c361831f03f6 0x18f40dc80b50642))) (q (q (w 0x3d401685e7058a 0x1e2c142809b0e0a 0xa1446c402d827a 0xb410c87050296) (w 0xbe1228232805b 0x90a031c0630945 0x8346d084a5124e 0x104c5e1849c8137)) (q (w 0x17e430088bf0c6a 0x1fc002851281e7 0x12a43d940058196 0x86618886fe8417) (w 0x9fe3ab815f0dd1 0xc46382815f0f15 0xce61bb843111e1 0x7521bdc0c301d1)))) (q (q (q (w 0x338a1d1c6bd11fa 0x2bcc57243af841a 0xebc1d9810900b6 0x142c00043b5949a) (w 0x11d438b87f707ae 0xf2e65581968003 0x13920d4c2450352 0x5641754245886e)) (q (w 0x3fc4348a3885d7 0xdfe0a5837f07de 0x22a42b989070da1 0xbac0b2837f061a) (w 0x41c2c742eb834e 0x15c33081450da2 0x126c0a583fd187e 0x2e7a02bc2eb02ca))) (q (q (w 0x5e40ac830d80ba 0x206202bc2eb00ae 0xbfc41942eb8602 0xd6435942ff827a) (w 0x1a4202bc49b00ae 0x5e43d38951128a 0x2d9c4cb417980ae 0x15c0cd43598602)) (q (w 0x98c4a58c5286ff 0xd64330837e84c7 0x1b4c0b086910296 0x166c02b827902f2) (w 0x166c131874082f3 0x35ca131c17900ae 0xa743f3867b15d2 0xd7402b82ff1886))))) (q (q (q (q (w 0x165417f8c43067a 0x314a14ec0570296 0x1b1c33d42ff80ae 0x22e45c7437f80ae) (w 0xfa21f9c2eb07d3 0x79c3f383e98ade 0xa7417f837f03ea 0x235a0f3c59b00ae)) (q (w 0xcf401981270542 0x9b462181f58202 0x20a415b429d84d2 0xa762cd829c8543) (w 0x13e40e983f31b21 0xa220e9c761027a 0x3644006838f083a 0x744175859503a6))) (q (q (w 0x166c621829d0ec2 0x79c138826d04d2 0x98c02b813d0296 0x15c2cd83fc80af) (w 0x166c3a0405782f2 0x2fa02bc17900ae 0x45407488ed0242 0x4417b801f01c2)) (q (w 0x52c02b826d024a 0x43c06c807a817f 0x206436f407b86ba 0x351a070c13d17f6) (w 0x45605f833d067e 0xd7417980bf01c1 0x38602b814b022a 0x38401d8103031d)))) (q (q (q (w 0x52c08a835d00ae 0x31a401280768077 0x2e4c1ff8031007a 0xf608784210846) (w 0xf401b80df1629 0x946788bfa807b 0xfd4091807b0e66 0x24c06e80d90842)) (q (w 0xbcc41c82f9007a 0x166c00f813d06ba 0xec05f814b00ae 0x15ec2ca87328077) (w 0xcfc508876517f6 0x2fc09e803b067a 0xbcc64d80ce8077 0x2fc02b803b1ae2))) (q (q (w 0x7d413480ce8077 0xf601d80bf0296 0xaba03bc8670235 0x40c03b828d119e) (w 0x394093812f089e 0xbcc048801f0066 0x15c01e80cf027a 0xec13480bf0296)) (w 0x7b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,29319882629923467954479127),(1,218255339962374),(2,214036185039945389884543622185169514101459907418177551),(4,71946777681974601931646337049015083037),(5,1917106),(6,9150643533480057020530),(7,8892371076209278574706),(10,986375740105891990),(11,15705260215),(13,1121499123834839191),(15,106113476567191),(16,1917109),(21,2039994),(22,102816619135090),(23,1360184397399375886),(24,14228750536),(27,119311441690777),(28,123709622509772),(29,64986884040219176400461857),(30,64986884094262371928907809),(31,12214255649),(34,10551893412126692392977),(43,118210453241889),(44,15704719384),(46,1794255),(49,1013430876128936089),(52,120407194804369),(53,9150449855604658192552),(54,10589363421503380185110),(55,8670960626972464095346),(56,8302030246898272804978),(62,1058472921126355058),(63,708186330525489717430808944659),(66,846853145309220565352855535686),(67,1695927),(69,511841506800300719987525046715560516452374),(74,1013431426891849943),(77,13208927198905268756550),(80,8670956108524597166144),(95,64986884008693979008868385),(99,986406528176349298),(102,9150643533480191475826),(103,12081004712),(104,136903762043084),(105,15436562534),(107,121510666363086),(109,123707273224246),(113,74961924054138411774369907),(115,131953878376506),(117,121510733349021),(121,794823699591872109683300106262),(122,102816619053134),(123,986376289995956239),(124,34457706651298201522634779),(137,132502896615583),(139,103371238160766872184209430),(140,129205167079583),(141,995415378846400626),(142,1523813),(143,128655343878160),(146,869298093518168209),(149,326708295050058285496685299771450795343919),(157,10551893420373029634070),(158,1581239),(159,69823362131476081516896302),(160,1085497268139040913),(163,103367622153040725921095702),(166,864778000343957537),(167,74961887160650264221007992),(170,864778000075456545),(177,68173412179993),(180,8633778867209891487777),(183,127008694288498),(186,105565599793213),(195,9150598470542459920441),(196,11437526309087280939033),(197,6899906535768945041562),(200,8265123235306245586977),(201,4564002723181297032928555589623839),(203,1425454),(204,972895730905194647),(205,123159933567072),(209,4206118886174890352646),(211,1761395),(212,1000325373960628733631382560802),(215,8265073695708465455137),(217,36573843362474465589395478),(218,106115557187752),(219,995413729243398294),(221,74962071826273027373998194),(222,31133529438104465258635282),(223,13208413748962376736809),(225,11031603344631304355874),(227,864778000343892001),(234,12618117929805699014681),(235,9150643509288452178040),(238,1035941726299537583),(239,86743637538542289527496718),(240,2373319253934111589751169952874530),(241,61146921975065661993044060364001869858),(245,708166387603330048300157231130),(249,842273745968218226),(251,129208120107122),(252,986406526230118514),(254,1342130966965354539),(256,4564086918519543738016916707672209),(257,8671005642625155195053),(261,8671010161618616500338),(266,3793231542041892811781556156940302),(267,581901340000777810079152406642),(268,8855301933377975492641),(269,842273747243212914),(270,86869740363801),(272,69823399092526471227719834),(273,8154429267762761384050),(275,4422040710329475402731867395538966),(276,1085495068377850032),(278,130869429999517199419834399),(279,1058472920723611762),(285,792729753094307879),(287,1116995523670302840),(290,117270269065098162682298440),(293,71032915266509249380204658),(296,131957167571085),(298,31133418915283602346598425),(299,69823546729544850863652978),(302,299615645461887267888804659225),(304,132503232192687),(306,118210050646062),(307,127006882013353),(309,8265006138415385100321),(313,131953878761569),(314,36574286124867380379582496),(315,1053965470992179231),(316,14429650968),(318,11289920815357093109778),(319,7084387480703087362081),(320,100617462112370),(321,102816485367922),(322,102816619585650),(325,9150449851754554531870),(327,299610809352780439751368302624),(332,931043344219167655751412547668),(333,1080993118688862322),(335,8670960626971792859293),(336,1364621477110136854),(337,127247965455200005283831830),(338,8855495628299160641650),(339,106115288629401),(340,842273747042017394),(341,544757696257672149703024877713),(349,1008911880251703329),(350,128657290084466),(351,1080966727188471920),(353,1121499123901980838),(356,279794095989347741577211330592),(368,864778000343646241),(371,1085496717980688557),(372,1294366),(378,1058466873409724530),(381,14631256184),(382,1008911880117485601),(390,13892829214),(391,12618009843414642122777),(392,864777998196023329),(393,36572404390318332344320032),(398,990912328974418034),(401,1277980),(402,1008911879848075288),(403,1058448728514576526),(404,7261716728910819203424703360581662),(405,123617277192009961460531234),(408,1017933926738837618),(412,255044967754003262176997089294),(419,4787218187493858706623236904632334),(424,1013428676837245085),(425,1013431426757615773),(426,12618505239924549271567),(427,123709890822301),(428,8264983606123799126112),(429,1008911879848984609),(431,1012665177679242374300905603106),(432,1269875),(433,968374535870193809),(434,71946777681972486200700469567958466566),(435,1805998431794724936),(437,11142189240628413808657),(438,995415378645115086),(439,2515308503280075556285756197109812),(440,1117015867252506713),(441,102816418226335),(445,534854781291855223646099546248),(450,1008908581716754465),(453,59822521789457141373682874577469112358),(454,9150643533478043730034),(455,1058472920454709362),(457,1010265462141132823407404638240),(458,102264245985359),(460,1058466323385000050),(461,66800678634040638034854036),(462,119857236893724),(464,1486246157188956235),(465,6937178365188563638535128731017271),(467,981863887966445615),(469,5030631862445970836595770831593519),(471,129758144454831),(472,124252666609715),(474,1080993117883457695),(477,126456119107681),(478,195611453197918226425913270294),(479,708172733763010338040922243103),(480,16926990841650492131721238),(481,1080969473349263407),(485,127005875372078),(488,455616342022563348727372882056),(492,16926990841650492131713038),(496,12483526684),(499,12470512453668838203410),(500,8671014672913482621024),(501,118211795902578),(502,120410819158130),(503,120410953375858),(504,869282149592907921),(507,846853145309220564801958363154),(510,1008893188419813409),(512,15503909071),(513,8855256894083166822423),(514,9150296712868308394014),(515,2398324453952106733582),(516,8892389116448727556210),(518,711647914283884559),(519,93696215596118192817561625),(524,12987052816778924843040),(525,103916399558813),(530,871584749101432061770966245408),(532,123705662242846),(534,8265123215508592926751),(537,14942407690241203429452),(540,15052993577442018426905),(541,819738698756382743),(544,9187514494833447780466),(545,98967926169768),(546,299607786041985620508739362830),(547,124258908258418),(549,72844680538322124993282214),(553,864778549227036736),(554,2398328957002448101393),(555,986406523746795619),(557,436899197472727065),(559,1058472920589369458),(560,121510397894859),(561,13825949774),(562,1117019166056308833),(565,97863179329587),(568,2765619107595204950145381918234197714673066010),(569,222653386473478),(571,119857237205085),(572,123159933321309),(573,131957100642510),(574,255041945144283810672975011862),(575,14942425704640249831496),(576,8486430102296889712670),(580,15705161806),(583,224852409729030),(584,123623216985037856403873806),(585,8782530970267713599941270992846879),(586,986407080079573106),(587,968361341327909006),(588,1916979),(595,194621209395299),(596,129208120270962),(597,15705358563),(598,15436898419),(599,15705333875),(600,136355885326525),(603,96722736381154319414001696),(605,255035295166715121084143968278),(606,13892845727),(607,1824012830304206920),(609,299612622557006382263531986969),(611,31435871654537908059422734),(613,120408268603551),(614,15705047104),(615,1917083),(617,1080990919330308294),(619,128658296512614),(621,1040455772025577647),(625,10551929453568162258958),(626,1747451636638908488),(627,13282160193960348811304),(628,8782530966035846037480816169443342),(629,14351832620417824284678),(632,1837523629186318408),(634,7600923336368410181665),(635,1117024664621465800),(637,986406528108871734),(638,9150634525731381903510),(639,213857293451270),(641,1053968770467029063),(642,869297544567668850),(643,15089589791726120427526),(645,1751930493898842135),(646,1080993118353334442),(648,869297544567799922),(649,27202970916779489044348934),(653,131957302050988),(654,1080982120619196528),(655,131957301805228),(657,864793943195000865),(658,129207784317098),(659,1085494518957351078),(661,8670811988390866919538),(662,9150296712869919252510),(663,195611150781955346336275677201),(665,134705409581170),(666,124808731189362),(669,8296297847301297351307029624668192),(670,886437612163876186140134916160),(673,1013430876867133593),(676,1058466323384975474),(677,14757953769650516557876),(678,1121520566459342962),(680,9150449851753615007760),(682,15704965174),(686,931039717331005828323848421448),(690,968391028141899890),(691,1017916332539568242),(699,1917043),(700,1000369195234265582234898202696),(721,886437612163849164542370693178),(722,14315123789751604543522),(723,2312442301262406305528384630046738),(726,15089887040847405711394),(727,3449143),(728,1400676665629884454),(729,3514655),(730,3547439),(731,750248187656341085507639566350),(732,1117016967100424306),(734,3449113),(735,3514649),(738,3383583),(741,9150593972441799458873),(742,26599578134303431016497166),(743,14499591230488700059682),(744,13097638680886774136866),(745,972895730905170071),(746,3186987),(748,8265006138415116664865),(749,2908499),(750,1062978720179241074),(751,10551974489564368805902),(753,3481903),(755,842274297670320242),(758,11474419802734741610528),(759,986406529451376754),(762,3547447),(763,15772278943),(765,765690009562390577),(769,3547457),(770,990912325283471514),(773,222109000089699),(776,8855301933380123099169),(777,1017933926604423282),(779,3481935),(780,3514703),(782,3187027),(783,1117016966630621298),(784,102266997989527),(786,13208413754460270772294),(787,3449175),(789,542278793642921171429886263318),(791,842273197286178931),(794,3514721),(795,11806208973589243494429),(798,103366643867762),(800,2941281),(801,3449191),(802,11437445227251558137903),(807,1013430326775996573),(809,26296202859679909463449626),(811,9150593972440189042721),(812,3481969),(816,120407261962385),(818,14206428078128464511811598),(819,124259109585010),(821,1697910392007360544),(822,1121524412870746278),(825,1080993118353318063),(829,15033909344),(833,824246703410585742),(838,7600923336367873310753),(839,1013430327178428573),(841,8043600154838469697559),(846,986407080079966322),(850,1080993118353596618),(856,963870386016215063),(857,14630977560),(863,69520134538887693346340978),(866,8265105228602035347534),(871,9150422813657874776121),(879,8338914727845095194738),(882,463043376060961994285355622414),(888,8264825971336050040848),(889,11806461178467179749408),(892,15938383244286520385567),(899,8560329705972183711912),(908,1085496717980852429),(909,842273197621723251),(910,9150296712871999447073),(913,1121523315976560841),(914,1117016964818419826),(915,968380033428308121),(916,9150602976892477169778),(917,792352958149339777467081490464),(918,1121523315976626377),(923,1040455770481967273),(934,842268247806033966),(936,71032952232058840738758770),(942,8265105217604838694970),(943,96768432914478),(948,15704998013),(950,1099002568590942322),(955,13023964330318157512736),(959,1099002566443196530),(963,846779546565165170),(988,1753174),(993,120410953048178),(995,9150449853955188408377),(1000,1917146),(1002,8670816494190054449266),(1009,1049459124130234482),(1021,1017933376915914866),(1027,1917111),(1028,9150666030035837517881),(1029,1917114),(1033,968374537346556018),(1036,1523827),(1038,1117024664017289336),(1040,3383655),(1042,2629919),(1045,963870386419859479),(1046,129207784661199),(1047,9150621011629736509529),(1048,19647258394225192691089440),(1050,2941215),(1053,3449209),(1054,1753203),(1055,36574175493949131160223792),(1056,986406526565662834),(1058,3383599),(1059,123157785501792),(1060,13893157009),(1061,93469830922286),(1062,8043645209531005018145),(1063,102265185525790),(1064,931005871429635980159749652510),(1066,131956026589296),(1067,126458468450406),(1069,3481959),(1071,129207314800711),(1073,968374535937319057),(1074,990912328974811250),(1075,1695899),(1077,986406527706718322),(1078,87421711728785),(1079,129206509478030),(1080,3547423),(1081,1058448728514674830),(1082,11142297321521979711530),(1084,1042382087290659613793833115686),(1085,11806425149669892284448),(1086,842273747041992818),(1087,13892698183),(1088,13892116495),(1090,8265069173412978876431),(1092,1008911880251637793),(1093,1013397337400287374),(1095,11437526296992653131814),(1096,8855364983772758269967),(1097,981897976048525402),(1098,129758144102575),(1100,1044962122311065646),(1101,19647258394216945615552526),(1103,968361891486441614),(1104,968361891486449817),(1105,12215115830),(1106,1035947773276839975),(1107,846820506821127387566534443087),(1108,1786042),(1109,8597218666330316988586),(1110,1445681871819423758),(1111,3383607),(1112,36574286084320138514333728),(1113,2629943),(1114,19647073926779507122053142),(1115,2810167),(1116,1058473471284396146),(1117,2810143),(1119,3383639),(1122,846779546565034098),(1123,23878683279857277890461727),(1128,113811198918822),(1131,12617998514),(1133,13245307233810858565664),(1134,571996610391591634844800704626),(1135,102816082550934),(1137,1062978718233223343),(1138,1785971),(1139,9150621011632421527616),(1140,1058466321506164850),(1141,23879015370789649801011222),(1142,14832607381),(1144,26599578080260235488075790),(1145,8671010163818981802098),(1146,26297162157928486757777430),(1148,119859251167286),(1149,1053928081825734717),(1150,8855473096552094556231),(1151,19647110820264355939139598),(1153,1117015863091757145),(1154,14508844000472858901004302),(1155,106115422740637),(1157,11806208971939372072977),(1158,1945611670450126886),(1159,12483739702),(1160,118210050777247),(1161,968376734893449369),(1162,1116998273120780461),(1163,1008911880117420065),(1166,1544801199621603384),(1167,136905305473168),(1168,1058472368484507807),(1169,13872496542762679066649),(1170,1400686012351053880),(1172,55616786528941771532173456),(1173,9150639008432972570679),(1174,1013406134097363089),(1175,8265127745504016564378),(1176,1080987066072424472),(1177,1116998272919207993),(1179,990912328639144095),(1180,13872496542762075086873),(1182,13208332681418425950255),(1184,15772434587),(1185,129207314800782),(1187,15772434575),(1188,96718529974000387191210001),(1190,8080642294215360282803),(1192,10671595665),(1193,54103894787536067051593742),(1195,1445686270402904086),(1196,19647258430258388293386262),(1197,103915594293390),(1198,8633787881006215995425),(1199,8265010643666361106462),(1200,106390084357094681826557981),(1201,8486213926217247629345),(1202,574462515872910868524393767057),(1204,972895730905194646),(1205,1013428127551529110),(1207,12886425664),(1208,10604142622),(1209,1058469622188712090),(1211,1058469622188753101),(1212,279800745413397015364444094489),(1213,864770300876283968),(1214,118211594494102),(1215,1080969473349509184),(1218,86441110935733452277014553),(1221,31435871654542306642878486),(1223,65591051802122410878181516),(1224,123709756268689),(1225,1837526928123854923),(1231,869297544030929050),(1232,8486186851289478258712),(1233,123705729695889),(1235,119311374598343),(1240,12986944727638752886809),(1241,36572404367797585294180384),(1242,19647110851799450076315670),(1244,2398328957001978265617),(1245,10551929440923711389721),(1246,119858982264886),(1248,14765744338),(1250,11806479192865420607517),(1251,986391685037965471),(1256,1013413832088191132),(1257,14508844018487257410486286),(1260,986376289995956366),(1261,129207784669403),(1265,888878731603387024313852297264),(1266,12214558774),(1268,720662261774008456),(1270,129205234262173),(1272,129204025581643),(1274,10588822942266880737311),(1275,113810125045910),(1276,13893189777),(1278,3514711),(1279,14631223350),(1280,8560329705974331457736),(1281,132506923163803),(1283,4612122915974116999197),(1285,10551893412126692425745),(1287,103366643802266),(1290,8486331036855090659496),(1292,10551929453568162258970),(1293,15772434639),(1294,12618009843415447429145),(1298,96718234826095207838384153),(1300,123159127916668),(1302,120410617757883),(1303,1080977172481187894),(1305,864776898683871263),(1306,1085496717980950733),(1307,1053955570086527073),(1309,36573843362462369485094944),(1311,11806353092076122865689),(1314,118211594469399),(1315,824258249557745814),(1318,129207382007967),(1319,129207382007965),(1327,129207382007995),(1330,129207784521915),(1333,127008761258150),(1336,129206509478086),(1347,4464548965583463874585),(1349,1080987069697146934),(1350,11806479223652350337056),(1351,1116992773347090489),(1352,117269494144196338226946082),(1353,1058448728716075162),(1358,986403780672577695),(1361,102816485294234),(1364,132503365746742),(1365,1058449279075868826),(1367,8671005645374336917646),(1372,7342524800849396482188),(1375,1040428282691272873),(1376,67707852753721205614714937),(1378,1008893188419747873),(1379,1080987066475610142),(1380,571996609764109550677863374870),(1381,864795044317855900),(1382,864795044317896860),(1385,1035946125889749142),(1386,131956429406352),(1392,1040455772025569454),(1394,131957301944492),(1399,1080977172750008378),(1402,8855495625552529277082),(1405,57128054056024804384047118),(1407,34154552733070276633559054),(1408,8486511180284925698087),(1411,927843787484307514),(1412,1080977173152276544),(1413,1008919579114479680),(1415,1008911877231206464),(1416,69521499588903459315114023),(1417,12617969311018801094687),(1419,1080987069697228864),(1421,1008919576832778270),(1423,16643981371),(1424,12987070831177165439005),(1426,1085496717980573866),(1427,1080987069696950302),(1428,1008893188419584033),(1429,26296202859679909463449614),(1430,127004197232670),(1431,1080977170870575134),(1432,16644522104),(1433,8855365002462174257199),(1435,7600923336362504347663),(1437,986391134678106271),(1438,96768768688283),(1439,129205234262175),(1440,846779546095444138),(1441,465521978694990563564387024926),(1443,810742502202261534),(1447,1008919579114733632),(1448,36574286124867380446691360),(1449,1040455773099507878),(1451,8486466157489234174016),(1454,101716571013289),(1456,113258019954705),(1457,1117024662808625169),(1458,842269349196808334),(1459,1008893738108059706),(1462,1080983771161567322),(1463,9150566928848098377817),(1465,986391685037899935),(1467,1695889),(1469,103366643679391),(1471,927825095786635288),(1474,7896026206651471315096),(1476,8855256894083166642233),(1479,15436873824),(1480,111225640025577860217970735),(1486,1121523315976298665),(1487,14631026718),(1490,12483543070),(1494,123707541291066),(1495,1117015867252736089),(1497,12322780866295170981919),(1499,13577312604388730609711),(1500,1058472916629209118),(1504,7600878300365559554063),(1507,79173159493711),(1509,87421510402193),(1512,1035941172315086919),(1515,11812593819),(1518,1117019159747502185),(1519,129208053096635),(1523,8634098664021563957402),(1525,1035941176475836487),(1529,15704653840),(1531,123159932985440),(1533,124806650757288),(1539,990912328102273181),(1541,129207314825403),(1542,132502896590993),(1547,119859653853248),(1548,1040432681274720431),(1549,1695915),(1551,131955221282913),(1552,8375664084311025746090),(1553,13208413754460270772262),(1555,1040437628540108969),(1562,12483493912),(1564,8486430115490425069607),(1566,128656686399566),(1568,7896044219949998620695),(1569,1008905284121591904),(1570,38219483530618670629929661365341126678),(1571,9150620988537844391975),(1574,100949106358957323512569887),(1575,11437373169657520111647),(1577,15705309280),(1578,15034171488),(1579,130307833176253),(1580,11142342363015744405542),(1582,11806425149670160719904),(1583,26296534901072137126412313),(1586,23878056036510077672480790),(1593,279794095952431733781381193750),(1594,1058466322848276639),(1596,129207784661167),(1597,74962256293718160435437736),(1602,747805852612901954708832616486),(1603,1400667868462891030),(1604,1008911880251736097),(1605,8855473083357954695207),(1606,702645114417717281),(1607,129207314800655),(1609,15772278929),(1613,106115422855325),(1617,6862891440529069260833),(1618,7084369463005371957271),(1622,113813010768017),(1624,119859653353536),(1625,14631305280),(1630,108202661326189092844003375),(1633,1085494515534741673),(1634,1121523314097250473),(1637,26296534923593984359268377),(1638,1058442131310518414),(1640,113258020085857),(1641,12483428368),(1642,10551893420373096783894),(1643,86441406191725022686732313),(1644,824254950418817166),(1650,810742502202245148),(1651,299601136580997818180438376462),(1653,11843201539279130247199),(1654,240186664156269352916145717279),(1655,37783396393906147640672288),(1657,2398324453952576544793),(1658,1040455771018895529),(1660,15436824678),(1662,8855121781696299016225),(1663,16107651184),(1668,55616823422429918951276689),(1670,1080966171660509242),(1671,16108044400),(1673,113643491624268673533354039),(1675,16107913328),(1676,9150512907648506642489),(1678,1080977172749623354),(1684,8265069192108837552161),(1687,931005871798895159290219675704),(1688,136355146842232),(1689,128655343992862),(1693,128655344189494),(1694,15704768542),(1696,927843788423290895),(1699,102266662387880),(1703,79173159624783),(1704,131955220938876),(1705,14630912016),(1708,119856432029793),(1712,119859250921496),(1720,7121285486749087408281),(1725,460569009612024922585177374778),(1731,9150666047630171045977),(1733,131957100331120),(1734,255042247670909137507758366745),(1735,9150593984536695742522),(1736,128657894359136),(1738,8486367051903113371681),(1739,1058470167984726170),(1741,16644784248),(1742,16644915320),(1743,824246153520562329),(1744,15772434607),(1749,126457663250569),(1751,65289816399338940839149704),(1753,13825065019),(1754,8265123235304366096417),(1755,8265069192107898028065),(1756,8634085111984552419361),(1757,8634085138376321482785),(1759,8043483061248158343201),(1760,34155069282443334821085215),(1761,119856432029775),(1762,8486322025807343861928),(1763,1008908578696323130),(1764,8486322008206566809616),(1766,34154552728566677006180377),(1768,16926990787607296603275286),(1769,11806425149670160793647),(1772,96723215973969593341706272),(1774,299615645461810701747874029590),(1776,7121285482350571135129),(1778,19647258430245742634549270),(1782,2398324455051618361358),(1783,11437274089914821189654),(1786,119860592877646),(1787,14631419982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf419b833d1a8d 0xee05f803b04d2 0x33945a381531885 0x1de01a898e807b) (w 0x9401485ef18a9 0xd601a826900e6 0x1254039c5730859 0x15c0a5803501aa)) (q (w 0x15c1ae8077034e 0x2ca40a9814b04d2 0x15c01d8125007a 0xec19140358b36) (w 0x2d0c5d24035806a 0x214422b8b9e80ef 0x22bc42d8669098a 0xc5c13d82b30be2))) (q (q (w 0x137c2ba86e9040e 0x1c0c5dc86fb0382 0x1dc0cb856f1a7a 0xb2c2cc86ff1652) (w 0xd7417c813d007e 0xf40a5803504d2 0x166c01d8057024a 0xd419a8ba4806b)) (q (w 0x166c4af8340807b 0xd601e80350076 0xc8a01ec95d0fbd 0x166c33d407782a6) (w 0x1de01a803b00ee 0x314c03983ef1815 0x1dc594832302a6 0x69c01a859b0076)))) (q (q (q (w 0x19ec0a98ba4806b 0xee2cd803b07c2 0xccc0d3828311ad 0x24a201ac0350076) (w 0x24417981ad003e 0xd4562814b00ae 0x7c562403b8b36 0x1c1200fc59b006a)) (q (w 0x1ce3f3869f02ba 0x640f78de10709 0x7c0748423072e 0xd456280570296) (w 0x326c1c2401f8b36 0xec0678ac500ef 0xe1203dc59b006a 0x1ba048c59b006a))) (q (q (w 0x34f45cf806f81d6 0x1bc34b4093834e 0x15c4049815d1aa6 0x7c01b844d034e) (w 0x166c01a8ac500ae 0x7c1f48c52803f 0x2446b881f103ca 0x166c01a8057158a)) (q (w 0x1dc067401f80f6 0xec562805705ee 0x1cc00f80350b36 0x1c9a00fc59b006a) (w 0x7c0a5889f004a 0x5cc3f3401f80ae 0x1f7201ac78b0d3e 0xee3c0869502e6))))) (q (q (q (q (w 0x1f7202bc38f0579 0x9fc3b0406f9b2a 0x90c0f6844280e7 0x21340cd40778482) (w 0x24618887e680f7 0x52c45086611919 0x58433086888127 0x24c36688a104f2)) (q (w 0x1812049c14b003e 0x52c0848093090e 0x2fe51987048127 0x107a06ac2190fc1) (w 0x6644b540d987d6 0x1124251835701bb 0x52c0aa8889038e 0x1c743c440df803e))) (q (q (w 0x396155812881c3 0x2cba081cc0d032d 0x1644584410f8b22 0x202c24382f4822b) (w 0x53440c81219152 0x22a2091c01f0576 0x49e09180938126 0xd8c2ba8163007d)) (q (w 0xc941ad82fd0bb2 0x48e00f8123024e 0x644436839d04d5 0x210460b819b02d6) (w 0x206409180b7003e 0x48417040938126 0x36ea090c093003e 0x1cc03d857f0732)))) (q (q (q (w 0x24c40c82e10242 0xa44f4407b803e 0xc742f780eb0026 0x322415d814b020a) (w 0x24e03d801f1112 0x24c6da85730121 0x7c048856f003e 0x10fc1a980e48127)) (q (w 0x3741b640e58066 0x128c1ab8487091a 0x3ac3278cb081d7 0x1ec0a5810101ca) (w 0x3140a68155043a 0x18ba062c093003e 0x37403a811b004e 0x2e425183570026))) (q (q (w 0xcc075864f0842 0x112403d814b0202 0x69c17040138126 0x7c06282790026) (w 0x1a344bd86108067 0x7c01980930b2e 0xd42019c03301be 0x5444b840758296)) (q (w 0x37403a82e10646 0x1d60498033003e 0xe40a6820102a9 0x1d4224843f093e) (w 0x219c049801f0296 0x9e4009869e8073 0x2fc382821d02b6 0x128a019c033003e)))))) (q (q (q (q (q (w 0x554224868f01ae 0x24c01c801f0296 0x128c2b7807080eb 0x40403a801301ca) (w 0xcc01c807b0296 0x15bc17040138126 0x4e00f80330026 0x65c10a82211b91)) (q (w 0x2640a280411222 0x1ec0a180bb007e 0xce0b680130296 0xcc01cc4530f09) (w 0xa401380b704f2 0x268c0a281430786 0x65c0a5801f020e 0x165c03d80131222))) (q (q (w 0xd6429181428067 0x52c17e8917016e 0xcc03d8013003e 0x244c4a8835a80e3) (w 0x1ec009803300e2 0x19846dc4013803e 0x126c3c187d11b76 0x19840b4401f8296)) (q (w 0x33a019c14b120e 0xcdc64d8697024a 0xcc37e803d02ba 0x843e8880b0936) (w 0x241c36c4033803e 0x1aec0ac81650dfa 0x7e00f880b0066 0xe001860f0741)))) (q (q (q (w 0x20143e8805d146d 0x17d415a40338b32 0xee41b3854a807b 0x158c047808d0722) (w 0x32c24e8b211272 0x16fc31a86690192 0x9ec15a85f3115e 0x10f416c800b0aee)) (q (w 0x1d612d819680e3 0x65a03dc1ff032d 0x33140cb408d96ca 0xae413d846a811f) (w 0x65a049c1c1197a 0x161c13a40bb99aa 0x2fe16f8cef150e 0x65a01ec03d0c59))) (q (q (w 0xefc05d40c5864e 0x32615281968177 0x1732065c4b7032d 0x187427240d787ca) (w 0x209425b4085810a 0x67c11a40dd877e 0x18cc20c40df8342 0x3ae12c820281cb)) (q (w 0x243a090c19d1251 0x27d427141238162 0x129c247863e824f 0xe3c31087248253) (w 0x136c53583810952 0x3e25481cf001e 0x34a2097c5970fcd 0x363a0a6c1310b2e))))) (q (q (q (q (w 0x8b4316415d8802 0x7543554161882e 0x5b621c839282d3 0x5e61e982db0b5a) (w 0x10642c2847f0af1 0x63e31c866f07ae 0x2a4405780a909fd 0x21c42498a8d19aa)) (q (w 0x3c0cb818f0c06 0x1dbc38487630982 0x392054c7710a42 0x1f1c0918cef0546) (w 0x363c3b880a90e72 0x206445484090f72 0x1d8468687610ede 0x2bc06b80cc8153))) (q (q (w 0x12a407684eb0c26 0x15741fd841881af 0xf4c41d8631097e 0x4dc2e385c507ae) (w 0x2a442e7864d01ae 0x13426082dd0352 0x3961238249085e 0xe1c41d84e70531)) (q (w 0x169401885fd0a8e 0xd2c458864b0cbe 0x3b418380d70c26 0x15d438b84a90982) (w 0x158c0f0834a81af 0xf5c41d85f90ac2 0x35c09b85c70b8a 0x1c5c124824701ca)))) (q (q (q (w 0x10bc08e8575118e 0x2c7c0078197009a 0x28d429080a90982 0x22a420487b90952) (w 0xc1c50c400f9032 0xa8c2fe85c70de6 0x2c7c48780d785aa 0x10243dc800f0246)) (q (w 0x167405488191152 0x25043f1400f8cf6 0xe3c19882c11172 0x3c23140a98952) (w 0x3e4b788a900ba 0x118406640e58b2e 0x63e25484830d4a 0x3c05480e513b6))) (q (q (w 0x2a640c84a91152 0x17f2072c3ed0415 0x66637981918546 0x128c11684270df1) (w 0x1f1c0cc81750326 0x1d6c3b7876b0e72 0x243c16a81988327 0x36a0cccb1f02ea)) (q (w 0x64c58f819901ae 0x165c06683e5031e 0x1b7c3dc812301ca 0x22a440c80a90952) (w 0x25bc454805d001e 0x1cc2ba8090801f 0x18a039c00f0262 0x121c5274063890e))))))) (q (q (q (q (q (q (w 0x54403983230153 0x3e4b788a9001e 0x1ce3b784190ec1 0xf5c27884370725) (w 0x11bc03940cd87a6 0x17141f286311382 0x4e2039c1390b9a 0x7e43dc40d7815a)) (q (w 0x67c62c87128247 0x121404a825682a3 0x3c40541938906 0x6360c685428333) (w 0x10620cdc23b032d 0xeec09741a98c62 0x16720e3c817025f 0x71c370880b0152))) (q (q (w 0x1dc407888a90332 0x26405881228153 0x205c48782d512b2 0x1dc418583070152) (w 0x2a640c80ed1152 0xc2078c8790bf9 0xa04523412390de 0x379418183c0838f)) (q (w 0x94455c869c83a3 0x128405c83b300a2 0xfbc17a8ad3012a 0x74e2528c78812b) (w 0x2543dc83770c4a 0x171c32183df19a6 0x202c0438463026e 0x2640e386c283cb)))) (q (q (q (w 0x192443881351376 0x351c3dc83770136 0x10346668cd9012a 0x65c2ce81e50082) (w 0x118c09788111b82 0x1dc440188171016 0x20640cc8131010e 0x51a04ac8a90152)) (q (w 0x194c3dc409b8162 0x34ec36f827b05aa 0x4be2558d310016 0xf8431c86030c6d) (w 0x2194237848b093a 0x112401b87e70752 0x1ee43618495084e 0x74404c80b1013e))) (q (q (w 0x1dc440b875505aa 0x2a44548095025e 0x19ea04ac8190332 0x4be3b780a98776) (w 0x168c1ea84330c15 0x171c3138643082a 0x147c1d741d18ec6 0x1140208cd3199a)) (q (w 0x165c67f81d10272 0x2fac3ad85710ede 0x25cc04385490f72 0x45a022c76901da) (w 0x11f42e3839f0c4e 0x1d9c022819719aa 0x15243dc8beb0eb6 0x116043876901da))))) (q (q (q (q (w 0x264a08bc1d30b45 0x21c430c83c90922 0x45c324864707aa 0x1c2422c859719fe) (w 0x15243dc8beb0eb6 0xa0e9c08701da 0x2eb2001c3c9076e 0xc30d8493049e)) (q (w 0x4cc05781d3032e 0x2fac09780450102 0x116407685490f72 0x1da43b787090ec6) (w 0xe043875b0ae2 0x3792022c3bb0edd 0x26405c81750d9e 0xbd44bb81b7090e))) (q (q (w 0x1da41f780450cf6 0x206404a88a90006 0x74467f40458332 0x1d6c2b881350b2e) (w 0x45a040c08717d6 0x16245c840af8b2e 0x65c2cb8cff18ba 0x190c32c85f9015e)) (q (w 0x1d9c2e385c90b8a 0x33346bd40af8ed2 0x35046698197038e 0x2bc09b8a0b0082) (w 0x4bc04080991882 0xc02287b917d6 0x1dbc3b480870eb6 0x22a440c80950332)))) (q (q (q (w 0xe04a85750262 0x1b7c2f783b30955 0xc40c88a90332 0x161c147404581da) (w 0x363c040ccef16a2 0x21e3dc876f0ec2 0xf941d68beb02c1 0x2c4243846708d2)) (q (w 0xfdc2838622815f 0x250c6278beb038a 0x17e4020862d115e 0x1bcc22280ef0012) (w 0x1da405781750d96 0x1143dc80b1010e 0x22a422c809501da 0x1d9c3b787091032))) (q (q (w 0xc3e387390332 0x37941cc81748013 0x1b7c25580090f8e 0x66445480031032) (w 0x219424586ca808b 0xdc3b083a9140e 0x125435484270892 0x12ac0228099013e)) (q (w 0x25440c81990dbe 0xc3e387391152 0x20ec2cb8d2e808b 0x28646f285c70b0e) (w 0x1143dc80870162 0x25439c87c70012 0x2542ba81990006 0xdc4b480308007)))))) (q (q (q (q (q (w 0xa040e480ce8013 0x18aa022c2c5058e 0x138a043c13501da 0xc4b74095991e) (w 0x2be05089428007 0x3be1f7897d042d 0x105408bc4270d1d 0xc0af8b8e825f)) (q (w 0x293c40541338332 0x4cc40c82e1090e 0x25bc00181311152 0xb44129834e8007) (w 0x12e02580d68267 0x65a06bc39f1765 0x1664517416190d6 0x6662cd813d0e8a))) (q (q (w 0x34720dbc59b108d 0x6dc2bd81c58b32 0x2c402b87b8836f 0x31e20e3c1b70132) (w 0x36420e8c80b0952 0xc2415c41d38066 0x6e45a941e5846a 0x74c25486df03ca)) (q (w 0x7960cb813d0afe 0x178c0f281c50ec1 0x1342e385c90b5e 0x166c0e8819719aa) (w 0x118c0e388a9036e 0x8bc69d41998332 0x20640cc813d11f2 0x7162bf8032836f)))) (q (q (q (w 0x6642bf822f03a5 0x1ca0e3c49b1032 0x126c058806d0082 0x21c1d6880a80e7) (w 0x126c0e3815d00e6 0x6dc3dc80b10332 0x6641178d9080e7 0x1ce2cd80731032)) (q (w 0x1ca043c1c51b21 0x165445481990802 0x7e00f87de80e7 0x22a440c822f1015) (w 0x16d42fa81e482bb 0x187c1f28b130c5a 0x2c40988d4106e2 0x4c3dc813d007e))) (q (q (w 0xac0cb881900e6 0x12a40ae80e50aea 0x22a409e8819010e 0x21c2548da080e7) (w 0xc2039c81900e6 0x21e25480e5146a 0x8bc3ad80731b8d 0x1cc3b588191016)) (q (w 0x1ce2cd85991152 0x3342019c0330fbd 0x15d4454881100ba 0x3940398b8e81cb) (w 0x3960d2812880e7 0x1ca094c3db1871 0xa440d140738b32 0x70402482b9056e))))) (q (q (q (q (w 0x57602e88a88263 0x1ce03980e70ec1 0xde401b85d30011 0x4c409c40098062) (w 0x39e43885f5026a 0x1ce2cd859900e5 0x1f3c3eb8c230fa5 0x68e4a08d968333)) (q (w 0x1664039815d164d 0x18b42fa840e834b 0x2e3c0ae8c1e836f 0x71425481a2838b) (w 0x202c2cc81a51032 0x696200882e8347 0x9ca039c0731749 0x19ec0d180730306))) (q (q (w 0x60e052807080e7 0x68e50e88a70d5d 0x1ca0d2c1a5175d 0x137c35e40738b32) (w 0x7240cb41c5881e 0x72611581d8838f 0x65a0e8c20d032d 0x90c0cb41d3847a)) (q (w 0x796104819683b3 0x65a0e7c1cf032d 0x1540cb405b80b6 0x79e11c819680ab) (w 0x65a0f6c237032d 0x1840cb405f80be 0x146028819680c3 0x65a0e5c1cb032d)))) (q (q (q (w 0x9640cb41f184be 0x7fe4ad819683eb 0x1afa100c22b0e0d 0x238c0cb42098456) (w 0x83638d81968417 0x65a10ac22b15c1 0x2d040cb4217957e 0x87659e81968433)) (q (w 0x65a110cb5d032d 0x22540cb422d90e6 0x8de1158a14845f 0x65a11ccc21032d) (w 0x280c0cb423b98f6 0x9066d08196847b 0x65a121c8df032d 0x22ac0cb4251973a))) (q (q (w 0x95e555819684a7 0x65a12ccbd7032d 0xdcc0cb425b9526 0x44e089819684bf) (w 0x65a131c2bf032d 0x330c0cb42699b8a 0x9c660c819684d7 0x65a139c44b032d)) (q (w 0x9840cb427f91a2 0xa0639b819684c3 0x2372144c52b032d 0x7740cb428d8456) (w 0xa46339819683bb 0x65a14cc92d032d 0x53c0cb41d783ae 0x8fe11f8196829f)))))))) (q (q (q (q (q (q (q (w 0x65a14eca0f032d 0x38c0cb42a59242 0x8ae115824a81c7 0x65a125cc79032d) (w 0x80c0cb42ab955e 0xabe1da81968407 0x65a03bc077032d 0x3740cb42bd984e)) (q (w 0xafe265819681bb 0x65a162cc75032d 0x3ac0cb4045808a 0x65e00987b881d7) (w 0x19603380650465 0x2e12033c39508c5 0x1ca163c0130296 0xc5d240738b36))) (q (q (w 0xe8a16dc07305a3 0x7163fe81c5116e 0x167216ec3751489 0x159400442eb80e6) (w 0xbe6039896e85e7 0xb543dc875d0101 0xadc16e893c85ff 0xb760e088af1042)) (q (w 0x2a34066832f06bd 0x17e431886f3069e 0xfbc25282a505ba 0x1c243b882ff0dbe) (w 0xbe416a82db0562 0x574231811d1032 0x334a17fc8a901a6 0x2544669430796c2)))) (q (q (q (w 0x17e4379890b02ea 0x1b7c1f784a505ba 0x206416a82b100e6 0x22fc042430b9152) (w 0xa3c45885f907f6 0x339a042c2d50de6 0xc0c182817701ee 0xf4c1eb808502ea)) (q (w 0xdc41ee8bd119a6 0xa940e0830b0f72 0x22a422c82ff0aea 0x206408e846301a6) (w 0xb6c158807302ba 0x21b2042c67b05f2 0x3de16a82b70132 0x2ac1fc85db07cd))) (q (q (w 0x10542088561094e 0x216c4fe8669197a 0x2ae2f885f3115e 0x1742318beb01ee) (w 0xf8466981c108b2 0xa9440c80d31152 0xbe416a816b02e6 0xb6c28082b1085e)) (q (w 0x2cc433d8085032e 0x3de0c082be810b 0x247208ecb5702d1 0x308a0b4c1d5086a) (w 0x1c041876b01ca 0x26cc11982b70612 0x22bc42281c110ea 0xb541a785f91042))))) (q (q (q (q (w 0x5ae16288a8800f 0xbd20b4c37702d1 0x5a43dc82bf0942 0x137c61a816b08c6) (w 0x22a440c8cff01ee 0x3de2cb82f905aa 0x206467f824f000d 0x34c07b859705f2)) (q (w 0x1e16d80850a02 0x1c0a582bf1151 0x16d403240f785b6 0x32b42628cd30c92) (w 0x22a441683ad094a 0x264020888a80cb 0xf7c6ee84c719a6 0x137c032846317d6))) (q (q (w 0x33fc0e082d5049e 0xb6c04280d305f2 0x165c07b8007032e 0x1e0158b31010a) (w 0x19637081670d3d 0xe3a042c17d0181 0x902069c4a9051a 0x307c33d40f78952)) (q (w 0x5ac41688a882d7 0x5ae00388190952 0x8040d682870719 0x3dc254808709da) (w 0x20640b588a9010f 0x29320b5c2b1000e 0x5ac03e8087031e 0x3c5dc80f701a6)))) (q (q (q (w 0x2064158800700e6 0xacc1d88560800f 0x18e431985f51076 0x6e426e88b8801f) (w 0x1e0158006810f 0x305a069c51503c5 0x42457a416b80e6 0x1c40541738766)) (q (w 0x1a5c0b386d8800f 0x63e00388a282eb 0x167207dc0fb1945 0x2f2a0f1c0730056) (w 0x57457742018212 0xa1e0ae8b068483 0xb42146c59303c5 0xa62147c0730056))) (q (q (w 0xf7c61e42998212 0xabc14c815d023e 0x362a08fc1e3051e 0x47e147811f055e) (w 0x22a20c7c18f051d 0x26444bd411f823e 0x57403987850eea 0x9040ae8db28533)) (q (w 0xabe0f1828f1322 0x3fc4ec802908d1 0x353a0bdc17b090e 0x264412082af0aea) (w 0x15d440881e3051e 0xa3c0f189910482 0xbec12e8d608483 0x1a0c42a87b910ae)))))) (q (q (q (q (q (w 0x5ac0c28863009e 0x47c0c7828f0482 0x5746a8411f83c6 0x47c67f82870aea) (w 0x213c5dc8d32823f 0x1f2120c0730006 0x47c0f184a902e6 0x47c12088191016)) (q (w 0xa640b5411f851a 0x3ec2c08dbe82d7 0x13c4d189510d06 0x47c01f814b1322) (w 0xb6c175816b000e 0x3ec0ae806681f7 0x52c330885480cf 0x47c03980030dfe))) (q (q (w 0x1b6c00a885481f7 0x33f434c80b502ce 0xc37f878501f6 0x1c08f803f00e6) (w 0x2c3c694400380ce 0xe0158002802b 0xf4c0b6402b8b2e 0x3ee05a820080cf)) (q (w 0x4240158d9f06b5 0x1c01f895100e6 0x1cc5a7402b851e 0x2cc2084c95102ba) (w 0xc2cb818f0152 0x2fc4a883068153 0x42433d8c351662 0x57407f8d9f175e)))) (q (q (q (w 0x20640c780c70f72 0xecc49740c7851e 0x202c2548a351282 0xc0548819018e) (w 0x2a600185971152 0x3ec17e402b8056 0xa3c039802b122e 0x165c00380a9007e)) (q (w 0xc2c888a90006 0xa003c3010007 0x3743e0402b83ba 0x1d3c28e86ff1012) (w 0xa039c003068a 0x83400140a997be 0x3761418002818f 0xa07dc2070005))) (q (q (w 0x43400140ff841e 0x41608280028213 0xa085c10b0005 0xc540014107820e) (w 0x4060808002821b 0xa07ec0fd0005 0xc6c001411f866e 0x59e18c800282bb)) (q (w 0x7f20b5c31f0005 0x1c13e416d800e 0x63e142800282e7 0xa03dc07b0005) (w 0x81400141dd83ca 0x79619d800283c7 0xa0fec5b70005 0x27b4001420194be))))) (q (q (q (q (w 0x81e1048002840b 0xa104c20b0005 0x2dcc001420b945a 0x83e5bd8002841b) (w 0xa120c00716cd 0x267c00142198432 0x8b6116800284bb 0xa046c08d0005)) (q (w 0x62c001427d8e52 0xa0e60580028317 0xa142c77f0005 0x179c00142878f0e) (w 0x6d60da8002851b 0xa147c0071909 0x159c00142998faa 0x8e611c8002855f))) (q (q (w 0x3e2158c0070a25 0x1d3400140f9800e 0x90e1218002858b 0xa168c9130005) (w 0x301c00142db920e 0xbd6532800285d7 0xa17cc87d0005 0x464001425784ae)) (q (w 0x96e12d80028233 0xa17dc9370005 0x106c001425f84be 0x98e131800285ff) (w 0x22a180c8c50005 0x2cfc001408b800e 0xc1654e80028607 0xa07ac0f50005)))) (q (q (q (w 0x6c00142c38586 0x9ce13980028037 0xa0f9c1f30005 0xb9c00143078c7a) (w 0xc264e3800285cf 0xa185c6e50005 0x86c00140cb8196 0xa2614480028437)) (q (w 0xa188c5050005 0x23a400143158a22 0xa461488002862f 0xa18cc66d0005) (w 0x53c00141d783ae 0xc6e5518002829f 0xa11fc23f0005 0xa74001431f9676))) (q (q (w 0xc9e3278002853b 0xa132c2650005 0x4fc00140e381c6 0xa7e14f8002827f) (w 0xa064c0c90005 0xaac00142a98552 0x31606280028557 0xa197c00706c9)) (q (w 0xb4001429b8536 0xcce28e8002805b 0xa002c0070009 0x326c00140bb8176) (w 0x4c600381308007 0x39a19ac0070b4d 0x212c0674007800e 0x23618d808d01cf))))))) (q (q (q (q (q (q (w 0xcde2b882d50f15 0x138c15c80410335 0x66e2fa88710162 0x2a419dc05d08f5) (w 0xcfe1ed80f4867b 0x71e17781c70585 0x21c42aa84e31a79 0x2a42bb42ef8c5a)) (q (w 0x11a462b85288683 0x8643af82530052 0x2c06e8261043a 0xcf40ee80a90682) (w 0xbe4256824a8433 0x864403810903a2 0x1e12125c8e50433 0x434005407380e6))) (q (q (w 0x94e6688332821b 0x94e129857316d9 0x345c449857319a1 0x31219ec02b0432) (w 0x4d409c80ed0082 0x86419e8c54826b 0x142c122849c867b 0x4d41eb83d30002)) (q (w 0x17e430085c50c6a 0x205c3c582d50196 0x1c5c3ec87f70f6e 0x29c24740018eaa) (w 0x18d409a804b019a 0x32c2fc86010b8a 0x1c443e5877905aa 0x15cc3a187a50fae)))) (q (q (q (w 0xac2cc8b9f0002 0x164462a8219067a 0x2222000c33d0432 0x7442cc80010206) (w 0x610c87d1067a 0x1cec3ba809b0f01 0x8645fb409b8f12 0x32e000821908ca)) (q (w 0x32c17c823d0b39 0x5c000813d03a2 0xb0a065c0010432 0x1ec0f380cf05ca) (w 0x1042fd41e7838e 0x98a11ec137069a 0x32c1258591067e 0x15cc01640cb8002))) (q (q (w 0x92c10c80cb0f92 0x8412f40018002 0x312065c001054a 0x5c120824580b6) (w 0x32c000821908ca 0xc7c00d82428433 0x91400b401b83ba 0x32c00082190036)) (q (w 0x119a000c001020e 0x9a200bc48307da 0x121c4e88acd0356 0x166c046802908d2) (w 0x77414e816b0636 0x165c148401b8002 0x166c00040cb895a 0x90600d88e48433))))) (q (q (q (q (w 0x313c197804b1a31 0x1f42025c0b10bea 0x92e0e882458036 0x66c09a8a450f71) (w 0x137c262864910e2 0x2e7c0e981b919f2 0x8bc28f83690706 0x80c56580db0056)) (q (w 0x12940ae827b029e 0xa442cd80730a6a 0x4125816b0036 0x63405e40738482) (w 0x346208dc11b15a6 0x2e7c595844512fe 0x36c0f8811b0f72 0x7b456680cf04fe))) (q (q (w 0x14d42cd8073043e 0x406280410522 0x9ec18d814f0036 0x92c0ae832102d6) (w 0x165c00d87d10482 0x149410e401b8002 0x32e065800080e7 0x46e0f781e903a5)) (q (w 0x3ae07581f1019d 0x6a09ac4df13c5 0x94155414f8212 0xcdc495401b8036) (w 0x6c0a787d0831b 0x53e2d882b88037 0x74c0758dc30d19 0x345c26f814f0372)))) (q (q (q (w 0x9ec0e8803f19f2 0x3ac05882e881d7 0x251c252859b0b2e 0x31412d831b0056) (w 0xfc0cb800103ae 0xae05481d10036 0x42cd810105c1 0xae01580cb0036)) (q (w 0xac12240cb8aee 0xb8408287d081d7 0xac06580eb0432 0x7ec0ae401b8036) (w 0x974067402b8642 0x42c9801a8197 0x3ae04c82428037 0x16413d803d03a9))) (q (q (w 0x3ac0058d9d0a06 0x228c15f8181030e 0x1ee4000805d0152 0x6a01ec01b04ca) (w 0xf43e8401b854a 0x4743c4401b8036 0x3ae12d800a807b 0x6e00085930035)) (q (w 0x31417c84ad128d 0x424062c1d10036 0x204c10f80ce823b 0xa240e8828704b2) (w 0x6c0628941095a 0x180c438823c829f 0x1de43eb86250c92 0x2e7c67c857306ee)))))) (q (q (q (q (q (w 0xc8407a813d0f72 0x89a0c3c02d050e 0x15cc3bc87d705be 0x9e411c80450132) (w 0x61c12c814f043e 0x164c1708321005a 0x12942568101050e 0x4f4131811d1282)) (q (w 0x3b40e8801b0002 0x201c0008597018a 0xb040ec40018036 0x774075824300b6) (w 0x408380010036 0x15541ec80588003 0x12841cd89331a7a 0x11a424280970186))) (q (q (w 0x1f442ce80170bde 0x3ac06e80c904f6 0x79412e89150082 0x574000808d0052) (w 0x1f4200bc0c703ba 0x33c140802917ce 0x3ac06e80c9002e 0x40ee80c7011a)) (q (w 0x6e15e81b4802f 0x99c0aa89a706f5 0x88408d827f03e2 0x79406781cb042e) (w 0x52c009801b05c2 0x31c06e815d002e 0x5e00080eb03ba 0x49a00dcceb0695)))) (q (q (q (w 0x2ebc0d9404585aa 0x48426e89331056 0x30c1f288ed0452 0x11b4234892f0f72) (w 0xa43e8806b02c2 0x8940f285dd0206 0x2340678261047e 0x774135815d0636)) (q (w 0x5c06385990b2e 0x74408680178002 0x1ae1b0801680b7 0x406484cf002d) (w 0x12a4039409780d6 0x16c10e40738002 0x8406740c5802e 0x1cc13580c500ea))) (q (q (w 0x16c0358001012e 0x33d41e54017802e 0x25cc472405b8476 0xa4104859d0a3e) (w 0x4f40e9815d043e 0x16c257822d03a2 0x940008017039e 0x16c0e784af045a)) (q (w 0x201a035c001002e 0x5c02d806b0952 0x8e4293405b8002 0x74c139807504e2) (w 0x5c02d81cf03ba 0xd8406340178002 0x34411183c480b7 0x884299856d134e))))) (q (q (q (q (w 0x146c128808f09e6 0xa40ae81e505fe 0x2340b5805f003a 0x14d4396406b8002) (w 0x406c841f0062 0x1534018407381a2 0xf1403984d106fa 0x1bc2018c0010446)) (q (w 0x2c4c41586c50a5e 0x15ac17780e9158e 0xe04500801909a6 0x24bc1f283691516) (w 0x1ee413d8be70416 0x6e401880c30fa2 0x2b340d5822503a6 0x74035819d0686))) (q (q (w 0x164c02f80510052 0x5ac06480170b2a 0x774046804102ba 0x43200cc05b0002) (w 0x64000805b0192 0xc601280e6803b 0x2b52028c8670031 0x164c018821d03ea)) (q (w 0x14400e8019002e 0x6413b82e88033 0x32400b85950b26 0x324010800100b6) (w 0x5c2c8800100b6 0x95c0c58acc8033 0x226200ec13d04b6 0x74c00e84af0632)))) (q (q (q (w 0x1dc0f382f9038e 0x5c0e782c305ca 0x1dc01280190002 0x73c00b82c305ca) (w 0x57200bc0010032 0x5a00cc06103fe 0x324010401d84be 0x400e81b101c6)) (q (w 0x41c00b4025802e 0x14602a82c48063 0xc400c891f0049 0x99409f805100f6) (w 0x97a00cc001002e 0x9600b81dd0636 0x6408580c90fa1 0x660008017004a))) (q (q (w 0x9940008113027d 0x7200bc019002e 0x400b80f70042 0xbdc0ca8d088003) (w 0x1d543228802802f 0x84c0e1828e8033 0x960498416803b 0x4cc62c801d18b9)) (q (w 0x544385401d849e 0x3fc28740318342 0x17540b640518766 0xb6449240558b4a) (w 0x2b9202dc189086a 0x3fc028815d044a 0x14ea028c2010212 0x19c123824902f2))))))))) (q (q (q (q (q (q (q (q (w 0x1862fc863100bf 0x51a035c16d0469 0x1aa039ccd51176 0x91c54881bd0baa) (w 0x1ae2da80df09d2 0x12cc25a8bb70fdd 0x1de09e88e680eb 0x1ee41881291601)) (q (w 0x23618f8afb02cd 0x51203dc24f00f5 0x2160278149010a 0x1aba047c1a71079) (w 0x92049cc391bde 0x52c25e409786ee 0x12f40bf80c0818b 0x142060c13d13ee))) (q (q (w 0x2f41c740518b2e 0x12c5e08138817b 0xdd420a862d10e2 0x2ee447982150372) (w 0x1ee404780010952 0x27c0e083bc8097 0x1bac39d87750f02 0x261461c8dcc818f)) (q (w 0x31e06386aa8193 0x22bc5e0804d0125 0x21ec12785f911fe 0x26407681f281a3) (w 0x3d40008cd5026e 0x3d4000804d011e 0x130c3fe40e3811e 0xc2c40786bd0f82)))) (q (q (q (w 0x23c07a818f009a 0x281c15840e78002 0x1edc22d81eb00fe 0x16f438786af0d8a) (w 0x12402688850b8a 0x21ec47f85f90bfa 0x1fe41587b9049e 0x138c47f85c500c1)) (q (w 0x1fbc38988110e9e 0x22443f087b10d7a 0x1fe41587b900fe 0xa5c32c80d30bb9) (w 0x17240cf81fb0426 0x335463289d31136 0x93c260808f009a 0xb4c39f40d38002))) (q (q (w 0x34c5c440e98d5e 0x458b807f01d2 0x23c05e882b1772 0x1fe2ac85910576) (w 0x1e2405d82a30b8d 0x23c5dc873b0eea 0x1fc5d7804a8177 0x23c05e882b0576)) (q (w 0x203c151874e80ff 0x335447f85c7049e 0x34e0478001009a 0x1ed4075c19110f5) (w 0x2ec06987b10e7e 0x2ee0478bb90002 0x121c14f845f0945 0x23c03e814b05c2))))) (q (q (q (q (w 0x34c2cb80ba81a7 0x20ac03f85931266 0x1fe04780bd0f72 0x2ee0268b1115fd) (w 0x2ec35780c90e7d 0x2c9c43d85f90b8a 0xaec000807f018e 0xcca05dc08f0666)) (q (w 0x3192064c08f1616 0x2b02069c0011622 0x279207bc49507b6 0x3dc359869305a6) (w 0x93c04780d30132 0x3a404783330002 0x1a8c16986e681a7 0x2ec06480d301ef))) (q (q (w 0x19a05dc2bb00fe 0x199431882110b5a 0x27c0e085c5188a 0x31c2ef82d7059e) (w 0x1aac3c58b370f02 0x1df43bd873b0eea 0x32615d86eb0e16 0x1ae43f4805f1005)) (q (w 0x23fc1de8b010382 0x171431885f9009a 0x17c3aa40d399aa 0x34c3a387450d4e) (w 0x178c2fc863101be 0x23fc66a85c90b8a 0x281c350405f809a 0x12540fc8427020a)))) (q (q (q (w 0x27c35a86c30d66 0x1a4a069c099011e 0x34c3aa84fb0ae6 0x34e000805f011e) (w 0x18fc32889230715 0x17e41a5832b0b0e 0x22bc12486490cde 0x27c15b8cf3000e)) (q (w 0x1cfc61c87ad0f6e 0x1ea438787a70d5e 0x4280808f01a6 0x22bc03040d38a42) (w 0xcc2081c8b5056e 0xfbc13d82dd094a 0x1844578b9f0566 0x1c1437b86e3011e))) (q (q (w 0x19a086c0010382 0xd3c3008635091e 0x40c04e80a3021a 0x1b9c37d87050382) (w 0x1bdc35186ef0dea 0x19e00080d30dc6 0x2ec0338591151d 0x403f80c90576)) (q (w 0x18e42c589b080cf 0x1eb43db80070036 0x1e9c357873f1872 0x6e000808f00be) (w 0x1bec38281c10205 0x1a8c37786f50dce 0x400d86e30dee 0xb4c04b86b88037)))))) (q (q (q (q (q (w 0x190c31385af0002 0x1a9c12a874a80bf 0x33542e3805f0e8a 0x6c07480f70002) (w 0x32403387b91056 0x6e03f80010576 0x3114332821100a9 0xb5c21d82cf0382)) (q (w 0x1aac59b8781018e 0x1bac385877d0e76 0x271436440558002 0x322a02fc75501b6) (w 0x17e402f83bd0b2e 0x17e66a80d10b8a 0x1ac43aa84fb1379 0x23c000805f0876))) (q (q (w 0x33cc2cb8b3280bf 0x17c357873f1872 0x1fc00d80550002 0x93c214405f8a02) (w 0x2e7a033c001116a 0x19c04c882b01de 0x1a8c37386fb0382 0x154000808f00be)) (q (w 0x17e280807f0036 0x15402f8593151d 0x15600d850100fe 0x1aac3c081b70079) (w 0x37742cb81c4807b 0xf44b183771316 0x20ac2c9893301c2 0x4c0cb803f09ea)))) (q (q (q (w 0x403f801b00aa 0x143459280ce8037 0xc1c07f81cd055a 0x12a414282af051a) (w 0xc5c3bc4055811e 0x23c016808f0ae6 0x1b54030405f8036 0xc0408086d30d42)) (q (w 0x27141a5834f0642 0x178c06f85c50bf2 0x3d402680e30b92 0xaa2030c001011e) (w 0x6e41a1823503f6 0xa3418381ad0356 0x19e000808f040e 0x178c03382cb00c1))) (q (q (w 0xb402680e30b92 0x154000808f01ea 0x16441dd870280c3 0x23c07a83db0dfe) (w 0x17c03086f500aa 0x39a030c01b0576 0xb2c43d83330b26 0x17142f185f900ce)) (q (w 0x402680e30b92 0x2e7a03fc08f01ea 0x1fc04bc08f062e 0x1842cb805500be) (w 0x264097407f8036 0x404359862703e6 0x1af412782310bc2 0x407a804d02ae))))) (q (q (q (q (w 0xaa40fd81970296 0x180c6e940bb811e 0x158c41f866f0b12 0x1014296824f09be) (w 0x258c1bb80bb0dfe 0xb842c980e100be 0x1842cb807f032e 0x6c07a802d00aa)) (q (w 0x133400dc08f0002 0x17e24c8c72805b 0x2c02c827b1bd9 0x4244804d0aaa) (w 0x34f2016c02d0036 0x6c403802d0036 0xb61f782828037 0x186266808f1966))) (q (q (w 0x21203fc1150ef5 0x2ee17e835b01fa 0x19a415b80870ac5 0xc3c31688bf0bea) (w 0x10c42548ac906ea 0x1e2401e84cd010f 0x1ee4652807f1266 0x4047877b00c2)) (q (w 0x51201ec73b0d56 0x61401cc039020e 0xf43ba801b12fe 0x6a01ec03d0b2e) (w 0x23c01e818f0232 0x2bea01ec03d100e 0x5240b3816b0082 0xf6c62a40618002)))) (q (q (q (w 0x23c016833300ff 0x31e047802d1bee 0x2064c08f0535 0x5c4192407b80f6) (w 0x7ec01e807b01a3 0x6c1848321063e 0xb4c1508c5880f7 0x1ec35a87451602)) (q (w 0x6c000831f03f6 0x31cc3a2407b807a 0x9ec16383db0d6a 0x42c000803d00f6) (w 0x40a03dc0990036 0x204416380d385a6 0x1af43f787131916 0x26403d874f0fc2))) (q (q (w 0x6c085803d0002 0x1ad44bc874480f7 0x93c030827b07b6 0x50c0a587b90002) (w 0x34c40840618216 0x1fbc38984031916 0x1843a787e10d7a 0x403d81430296)) (q (w 0x6c08587b9007a 0x5c40798a2480c3 0x1cfc36287b1014a 0x32403087a70d5e) (w 0x1ee401e80010216 0x345a030c01b018e 0x1b14095407b80fe 0x31c030807b0f4e))))))) (q (q (q (q (q (q (w 0x1644030c47b0002 0x9ec190895880ff 0xe3c04c81190606 0x11e2063c08f0026) (w 0x354c24e80d392a2 0x22d42f9824d0c6a 0xdba06dc013056e 0x2a1c51d829509c2)) (q (w 0x59a06fc8b10626 0xcd2073cad30a6a 0x17d44108019037e 0x127419686390c62) (w 0x39c07e84770646 0x4c0478001094a 0xc8438b87f71146 0x1274069842481cf))) (q (q (w 0x27406f80e7001e 0x1f6448180db0132 0x23c00988170fee 0x44528cf91146) (w 0x161c5a8400f8d66 0x1f5c5b78cef150e 0x4c359800f0ae6 0x23c451802d018e)) (q (w 0x3e047802d18aa 0x25643e183210419 0x1f4402b827b0132 0x31e009808f0016) (w 0x228a069c7c30419 0x1fc499800f018e 0xbea063c01b007a 0x25343b680d30962)))) (q (q (q (w 0x8600580210fa2 0x23c00780c70956 0x1fc499803d0036 0x31e1d982f4801f) (w 0xad2069c08f0952 0x6ec3a840db990e 0x1fec06e80cf09de 0x23c25482e701a6)) (q (w 0x1b0c04086c081bf 0xf944fe81a28103 0x184c15a861f0be6 0x834184850904f6) (w 0x3cc3158a3f0642 0x2060858081014a 0x1f7420783770155 0x435a87a70fca))) (q (q (w 0x34404040e7811e 0x24cc01e808f01ce 0x37c2808baf0f72 0x6c030807f001e) (w 0x2fc3aa408188b2 0xfc35387450ea6 0x2ebc3dc803d0102 0x37d2040c07f001e)) (q (w 0x27f420a8bd106ee 0x1acc05282b70be6 0x24cc00088a519f2 0x3c06f8baf0f72) (w 0x228c040806100fe 0x5dc51440618036 0xc84038820f0dc2 0x2fc0528ccb0fee))))) (q (q (q (q (w 0x314c6ce805904f6 0xf43dc8baf0016 0x3c03080bb00fe 0x3e00d88a30036) (w 0x9ec6e480470119 0x415a8093056e 0x2945bf40618216 0x93c62f407f8806)) (q (w 0x20668b88a50d66 0x182046c593001d 0xf0c03f8dd91166 0x400d8933007a) (w 0xb43dc810b1346 0x3c04680d3011e 0x6145c240618036 0x3c2cb806080ff))) (q (q (w 0x13142b98bdc80c3 0x27405180e50332 0x20844528cf9116a 0xccc127887b0bf2) (w 0x23c000807d0a02 0x3c01e82790b2e 0x24e030808d1266 0x1ee42cb80810001)) (q (w 0x23c030807d0126 0xb1a030c00f007a 0x137c0b440818216 0x33e42b987a50fae) (w 0x1acc0cb81631a2e 0x165c00740939266 0x184040807d0126 0x234007801b011e)))) (q (q (q (w 0xdaa030c01b1146 0x17c40fd869f0bc6 0x23ec15a820d0ae2 0x16466580a50642) (w 0x64c18e40938912 0x1264049409d811e 0x23449982c7007a 0x42c03f817b0f72)) (q (w 0x3c000801b00c2 0x17a03fc0610aaa 0x13ec19981f90132 0xf4047807f04f2) (w 0x42c0008061058e 0x3e00785970036 0x3e00780610fa1 0x201c047818f0231))) (q (q (w 0x252007c00f0036 0x10c43bc80a100da 0x1aac39d877b08b6 0x3d441587b90dd6) (w 0x6e047800f078e 0x3a01ec401001d 0x199c091405f80ba 0x31cc203827b0082)) (q (w 0x23c0008d17049e 0x116c3a240618d66 0x6c03086a70e86 0x2ee4254807d0e46) (w 0xf402f882b0f72 0x23c00783c701ea 0x6e2c8805f0fa2 0x33ca01ec05f1965)))))) (q (q (q (q (q (w 0x4359824f114a 0xf1c07a806193fe 0x27c359406d811e 0x1b203fc69313ca) (w 0x23c199800f00be 0x17c5cf801b007a 0x1b9c25d86fa80db 0x345c12780610d46)) (q (w 0x1b4030c0011056 0x3c1e380f5007a 0x164402f801b011e 0x23c0fb800e8037) (w 0x354a036c05f0fa2 0x23600089b91926 0x6c01e893300be 0x23c00783c701ea))) (q (q (w 0x3d421d84fa8127 0x3d4049807f078e 0x1fe047800f078e 0x1fc25585b90fa1) (w 0x1fe047801b00da 0x20ec31384350115 0x171c0ef8c47048e 0x138c595812711fe)) (q (w 0x10409389a10117 0x1ee449980011286 0x23c00783c701ea 0x24c4fc86848127) (w 0x3d449989b9075a 0x4047800f078e 0x24f404480e48127 0x19241e78375082e)))) (q (q (q (w 0x374402080490c5a 0x33e4452808b000e 0x23c1e380f50d66 0x116c55440498002) (w 0x18402486a70e86 0x1ee403685010126 0x6c499807f1056 0x23c00783c701ea)) (q (w 0x21fc06d4049807a 0x22c21a827b0082 0x46ce80590016 0x155404783c701ea) (w 0x1fc3dc882b0092 0x6c036803d1266 0x23c00783c701ea 0x1aca00dc00f061a))) (q (q (w 0x3c00d815700ba 0x217c5cf4049807a 0x17cc4fe81d51a7a 0x1c145968963081e) (w 0x38401e80490d46 0x65c15d803f0b26 0xf1c07a80010036 0x7da00dc08f001e)) (q (w 0x1743e8403d811e 0x18604780ae8093 0x462036c78b1962 0x17c3e8407f84f6) (w 0x3c2fb801a80bf 0x24c4357400f80be 0x21c44288f08037 0x456482d906ea))))) (q (q (q (q (w 0x2a2c04784a91772 0x20ac5d7881d0036 0x166405e859b0f72 0x3c09e808f0b2a) (w 0x17e2ca800e8037 0xef2043c08f0059 0x22946fb8d9b05b2 0x21c3598001013e)) (q (w 0x3c09e801b00be 0x3c2cc83331636 0x4f42cc8a8b011e 0xce43a24089801e) (w 0x2f0439f86a70e96 0x10642c289228117 0x1f74400883b0c62 0x36342e385c51006))) (q (q (w 0x18e420c409399ae 0x1edc02d80070b0a 0x30e43d687b50f4e 0x16e000808f0126) (w 0x1b0435c80730d69 0x4f4000805b0d5e 0x6dc187405b801e 0x120437d87030dea)) (q (w 0x16e000805b0d46 0x2ebc02d808b0dcd 0x2243dc882b00be 0x6c007813d0002) (w 0x3a00dc00f0b36 0x135c401405b8b36 0x2c4a980588113 0x1554000804d1b3a)))) (q (q (q (w 0x3c09e805f0036 0x6c69e801b0912 0x23c2cc829a8037 0x17cc2df80048117) (w 0xad41e080710b8e 0x1fdc38b82a307b2 0x15c416c827b013e 0x2c02c8c530afa)) (q (w 0x69404580331b3a 0x3c2ca859b0982 0x22c69e808f0036 0x4f40458555001e) (w 0x1c3374005801e 0xb6421e809f0ac6 0x33e46cd86b309be 0x17c0008b8f00ba))) (q (q (w 0x6c2cc8333000a 0x6a049c08f001e 0xd54093409580ba 0x229400382d90c5a) (w 0x25467c8d9b0d66 0x1400d808f0002 0x3c09e882b0f72 0x166c02f8093175e)) (q (w 0x1600d830d001e 0x6c2b9805d0e85 0x3c09e80050eaa 0x6e045800e800b) (w 0xb6421e866b0ac5 0x1acc23c8c5509be 0x166468b8cf91b36 0x3c04782db005a)))))))) (q (q (q (q (q (q (w 0xb6002805f0036 0x42c05283b30c55 0xb45d787b9000a 0x2641f8409380be) (w 0x22fc1ee84150cfa 0x1a841bb89610c62 0x1abc36186c10d72 0x1ee400d82db0126)) (q (w 0x17c0168baf001e 0x39a049c0050216 0x24c35a87e505b2 0x2ebc3dc801b0a02) (w 0x30422c805f005a 0xb4002800f0216 0x31542f6840e8127 0x33e46cd86b308f2))) (q (q (w 0x6c01687b90126 0x3c00282db0002 0x1c4370402d80be 0x1646298d9d0fee) (w 0x1416d80570132 0xcc2b8805f011e 0x1b82038c00f005a 0x1f9c6ce87f70306)) (q (w 0xcc2b887b900b2 0x8403884aa8067 0x4f402f802d0066 0x3c047800505b6) (w 0xaa016c00f0b36 0x78c12e402b81da 0x1401688a28067 0x812002c00f027a)))) (q (q (q (w 0x141fe800f023e 0x314c0ac8058805b 0x166c002802d1a7a 0x594359402d801e) (w 0x16542cc83230756 0x20416d81970002 0x3c09e8005005a 0x20200dc05b0036)) (q (w 0xb4002800f027a 0x24f2002c01b0fa2 0x23f43fe84e3106a 0x1742007c6ff1122) (w 0xef42538211059a 0x138c0ef866518ca 0x322c3f7800f0162 0x1e1444887130f62))) (q (q (w 0x3e000808f0dfe 0x9d200dc48b053d 0xb6677849d0eee 0x22bc02cc1311431) (w 0x2c404780010b8a 0x12e217804a80b7 0x2a2016c42f0059 0x23c129405f81a6)) (q (w 0x17c659407198aa 0xe9429a82f48103 0x241404c82f30842 0x93c002808f0616) (w 0x1c48640938002 0x36404c84a506ea 0x21bc00482f30a9a 0x229467c80930082))))) (q (q (q (q (w 0x14227808f0002 0x1c44ff808f0666 0x2604080c900be 0x17942d785b300b1) (w 0x2c404780010bc2 0x164018801c80b3 0x1d4166805b0bf2 0x93c32e8ced120a)) (q (w 0x229467c8d17000e 0x2c4000808f18aa 0x20400487b913fe 0x2e7c064805f0a02) (w 0xe7c475400980be 0x85417a83751bee 0x41c7822b0132 0x3aa00ec08f0952))) (q (q (w 0x23c0008d9b05aa 0x20400e87b90162 0x17c004808f1772 0x17c68b805f13fe) (w 0xc622e8418803b 0x6a202cc4df01e1 0x11c4093845d00b6 0x20243fe8c8b0f72)) (q (w 0x203c6c387d30fc2 0x23c37f83330e9e 0x16467c405b8002 0x366c16a887b114a) (w 0x27fc659808f0002 0x17c004801d00b6 0x6ac15483428013 0xc1c11b80ff035a)))) (q (q (q (w 0x63c002800105e2 0x167400ec055011e 0x1662c880098012 0x17c430b8bb31bed) (w 0x13bc45c81b90572 0x111c1cf80cf04f6 0xdd420e82f5001a 0x41c78099042a)) (q (w 0x3604784a905ce 0x17c62a804b1b35 0x1ee405887b900b2 0x164004805f001a) (w 0x12a450d805f13fe 0x14640a0400d811e 0x332025c4fd019e 0x39424784c90c82))) (q (q (w 0x140401b842306ea 0x33202dc08f000a 0x17f431986f30656 0x145c29484dd10f2) (w 0x1c443e587d900b6 0xa4c00c4071811e 0x180c2fa806b0de6 0xdd407284c90c92)) (q (w 0x140400080370846 0x1fdc047800505aa 0x8d401581368033 0x17f42f085c70de6) (w 0x145c29484dd10f2 0x9bc03885730032 0x29c0268cf903b6 0x23c1de8099015a)))))) (q (q (q (q (w 0x229416a84551aa6 0x7f4017402b8002 0xbe00085170a52 0x15cc38887cb00b5) (w 0x12c06e802f0032 0x29c056802b09fa 0x1341de8d530132 0x229467c8df708aa)) (q (w 0x366c16a808f18aa 0x1cc6fb40198002 0x2c462a8d9b19f2 0x32cc4ff80190f72) (w 0x34004805f0002 0xdd41a3401980b2 0x21bc53883a50082 0x26417985170e32))) (q (q (w 0x1400082d5011a 0x27fc67c8d9b011e 0x17c6598001114a 0x6402c800d0012) (w 0x18e401887d88033 0xb540038dd1005a 0x27fc04780010162 0x31544528d9b19f2)) (q (w 0x643dc8cb30002 0x2e7c02c805f001a 0x1cac03b400780be 0x2fec10d80fb0a32) (w 0xb2c17682e3055e 0x17142f185f900ce 0x4071804d0b92 0x1542c880f5000a)))) (q (q (q (w 0x2e7c0038009011e 0x262c9800780be 0x37dc16a804d15fd 0x165c19988a51b36) (w 0x112006c08f0002 0x22946cd8df7009a 0x1f4000800d0f72 0x24003808f00be)) (q (w 0x3602f89ff0102 0x23fc48282d5188d 0x229416a8afe8033 0x324c6a980431b36) (w 0x23c03e80010666 0x17c040800d0b2e 0x354a015c0070012 0x324c1e180190086))) (q (q (w 0x34047807d0002 0x1c004805f0102 0x165c01587b90162 0x2602f89ff000e) (w 0x3c194824f0269 0x1c0c04387b90b2e 0x17438285930516 0x70437580070a02)) (w 0x1b9c0478bb90df6 0x245cf80010012 0x13 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,12953428125),(2,152),(3,1058469070620573728),(4,1058451477763440672),(5,1917106),(9,1761313),(10,67707446821755599576367137),(11,7121204404911619604625),(13,129207314784413),(14,136904969814199),(15,128657893703713),(16,74962034910265230402773106),(18,59489890163013391590610494728813535254),(22,37783396411919996394340384),(25,12953428122),(26,1008911879311949857),(28,1080969474423906368),(29,8486511185785705512993),(30,15772475599),(31,12214255649),(36,1917135),(40,15772426459),(42,15772475575),(43,127008022642802),(46,1794255),(48,1058466322848415808),(49,8302021233648617103513),(50,702640715029028897),(51,11142869354000330186766),(52,120407194804369),(54,129206509371456),(55,8486511185786645037089),(57,2454426607009606124568040807063574),(61,131956429504591),(62,1058472921126355058),(63,15771885619),(66,963870386486984849),(67,15772377303),(68,15705358438),(69,15772475585),(71,115),(72,1008911880251473953),(75,129204898480158),(77,56829527426901544016257403370200367135),(78,1040455223679312026),(85,28409287425890310251487321304264585782441577734191),(98,13892837409),(99,15772434651),(100,16108052711),(101,869293695538888858),(103,12081004712),(105,15772475611),(106,8855446067260836151329),(107,12323339315397743992863),(109,26599578080273431238426646),(110,12148170866),(111,9150670557278254055630),(113,157242443956255),(114,513468638280433670),(122,12281856078),(124,4206263018957299744795),(125,15772000427),(126,10671595675),(127,1925291),(128,1286299),(130,14698127515),(131,1302683),(132,1794203),(133,14698143899),(135,1121509567516909598),(139,1013430323420307545),(140,15772041375),(143,12953559197),(146,869298093518168209),(157,10551893420373029634070),(158,1581239),(166,8892258490609593229343),(174,12617859226),(181,11946770586),(183,127008694288498),(185,1378164161628233746),(186,8633778867209891225633),(189,123709756268701),(198,9150639008433979203639),(203,704545),(215,8265073695708465455137),(217,36573843362474465589395478),(228,126456052375599),(240,2373319253934111589751169952874530),(249,100615649935474),(269,100616924930162),(302,106114483306650),(315,1053965470992179231),(318,1117016964818460786),(321,15772377298),(325,9150449851754554531870),(332,1058449278807416946),(337,127247965455200005283831830),(339,106115288629401),(340,100616723734642),(356,279794095989347741577211330592),(360,118208171581593),(368,864778000343646241),(373,120960977551517),(385,15772123295),(386,120410617757855),(390,13892829214),(392,106115020046450),(394,106115020177522),(401,1277980),(403,123709756686493),(404,7261716728910819203424703360581662),(409,131955824672880),(413,131957100642523),(455,1058472920454709362),(467,981863887966445615),(481,1080969473349263407),(488,455616342022563348727372882056),(512,15503909071),(544,9187514494833447780466),(569,222653386473478),(572,123159933321309),(573,131957100642510),(576,8486430102296889712670),(580,15705161806),(586,986407080079573106),(587,968361341327909006),(597,15705358563),(606,13892845727),(614,15705047104),(635,1117024664621465800),(666,124808731189362),(670,886437612163876186140134916160),(680,9150449851753615007760),(682,15704965174),(727,3449143),(729,3514655),(730,3547439),(732,1117016967100424306),(738,3383583),(741,9150593972441799458873),(753,3481903),(763,15772278943),(779,3481935),(787,3449175),(801,3449191),(811,9150593972440189042721),(917,792352958149339777467081490464),(988,1753174),(1000,1917146),(1009,1049459124130234482),(1021,1017933376915914866),(1027,1917111),(1040,3383655),(1056,986406526565662834),(1060,13893157009),(1069,3481959),(1075,1695899),(1088,13892116495),(1090,8265069173412978876431),(1095,11437526296992653131814),(1105,12215115830),(1106,1035947773276839975),(1110,1445681871819423758),(1111,3383607),(1133,13245307233810858565664),(1146,26297162157928486757777430),(1163,1008911880117420065),(1185,129207314800782),(1188,96718529974000387191210001),(1195,1445686270402904086),(1196,19647258430258388293386262),(1202,574462515872910868524393767057),(1233,123705729695889),(1241,36572404367797585294180384),(1242,19647110851799450076315670),(1265,888878731603387024313852297264),(1272,129204025581643),(1278,3514711),(1279,14631223350),(1386,131956429406352),(1408,8486511180284925698087),(1419,1080987069697228864),(1429,26296202859679909463449614),(1435,7600923336362504347663),(1451,8486466157489234174016),(1457,1117024662808625169),(1467,1695889),(1487,14631026718),(1500,1058472916629209118),(1507,79173159493711),(1523,8634098664021563957402),(1529,15704653840),(1533,124806650757288),(1549,1695915),(1574,100949106358957323512569887),(1575,11437373169657520111647),(1577,15705309280),(1578,15034171488),(1625,14631305280),(1630,108202661326189092844003375),(1642,10551893420373096783894),(1660,15436824678),(1671,16108044400),(1673,113643491624268673533354039),(1675,16107913328),(1684,8265069192108837552161),(1694,15704768542),(1705,14630912016),(1708,119856432029793),(1741,16644784248),(1742,16644915320),(1749,126457663250569),(1751,65289816399338940839149704),(1755,8265069192107898028065),(1769,11806425149670160793647),(1774,299615645461810701747874029590),(1787,14631419982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x32cc22480b90929 0x1cac3c4853d16ae 0x86c07d8299044a 0xb8c13e8bfb094a) (w 0x17e403382cb05da 0x17242e286430bc6 0x14071804d0b8e 0x23c07a83c70b2e)) (q (w 0x25c00e80550002 0x322003c0070012 0x34c65940098b22 0x189c3218024801b) (w 0x1c0368014801f 0x662c880d4802b 0x2c5a00ac007002a 0x27c200eccb300c2))) (q (q (w 0x8d46268cbd03f6 0x18a42da861710b6 0x53404d8b370c5a 0x1c01f81c1032e) (w 0x5400e806d0002 0x1c3bd800d00de 0x57c0698c54801b 0x3a00ac007001a)) (q (w 0xddc11985e10b5e 0x40cb8d29110a 0x1c0d78942801f 0x93c0078c55003b) (w 0x2c0401f81970162 0x54037800d02be 0x1c00c8001000e 0x105c21580f8801f)))) (q (q (q (w 0x34a41bb813b082a 0x27f462a8573003a 0x172c62785f30b66 0x1bc580800f0cae) (w 0x2c4006815f002a 0x23c17081110002 0x1c0488197007e 0x1bd400e810e801b)) (q (w 0x3e0068b9f001a 0x5cc33485450ac1 0x11cc65e85eb1042 0x2cc047800101ca) (w 0x2ac44782b70106 0x116400e8d290902 0x1bac37180910a02 0x23c5dc86fb0382))) (q (q (w 0x10bc1458001007e 0x1c0cb800f0cae 0x345cf800d0dea 0x23c07f82a8801b) (w 0x3c2c9800c801f 0x56047800705c2 0x340a5801b00c5 0x1c1708005001e)) (q (w 0x1f467c4019811e 0xb84007800d0032 0x377200dc007011e 0xddc6cd8d1705aa) (w 0x6c6fb81970162 0x5400c80011966 0x3c01f800d0b2e 0x6e003808f05c2))))) (q (q (q (q (w 0x56c00d8b771aa5 0x6600380191966 0x137c4f1830d0651 0x1bfc38181c1049e) (w 0x2ee437d87050516 0x165c00a80190dd6 0xb84007803f001a 0x23c00080070026)) (q (w 0x1c2c8833a800f 0x3400387d0801b 0x9ec12789b4801b 0x36740058d0f05aa) (w 0xdd406b8be6801f 0xae40dc84d909aa 0x171c2e485af0c2e 0x4243f1827b19aa))) (q (q (w 0x15c04c84010912 0x56005808f0002 0x122200cc18d1b39 0x1040268375079e) (w 0x10bc00c8b2b01b6 0x9ec00a87b90162 0x46ce800b18a6 0x1c2aa800d000e)) (q (w 0x1eda00ac0070fa2 0xb406d8b2b1102 0x64217827b00e6 0x36740058c530112) (w 0x155400084cd0162 0x12ac04785b90f72 0x1f440068015000e 0xe240f0400d800e)))) (q (q (q (w 0x91c3348d130ac2 0x256406d88af049e 0x130400082b5136a 0x1c69e4015885e) (w 0x1c403400d801a 0x9da006c00d0037 0x1c69e800d000e 0x1f44084809c801b)) (q (w 0x2c42cb800e803b 0x42c9801d0f72 0x1c2668555001a 0x962c9800c803b) (w 0x6416485971a1d 0x7404481c1004a 0x340008555099a 0x34f4003800b04f6))) (q (q (w 0x8c096401d800e 0xa8c2fe8dd30642 0x6468784cd1b3a 0x414175808f0002) (w 0x165c0a5803f090e 0x34047801d05c2 0x23c012816f000e 0x65c01f80b1001a)) (q (w 0x45c0d94025803a 0x646ce83e509be 0x1f440448593064e 0xb842cb80071a1e) (w 0x2c4006814b011e 0x9400e8197007e 0x1e00d80071a7a 0x1a462983e317e5)))))) (q (q (q (q (q (w 0x1c00287d11a1e 0xe3a004c0090b22 0xf42ce80df016e 0x360038005011e) (w 0x1404780b71081 0x5f41ee8bf28037 0x1c5c00a80990286 0x42c00d87b9005a)) (q (w 0x1246ce84890032 0x314c2aa87d1099a 0x24006800b04f6 0x21200ac007000a) (w 0x21401a401b820e 0x4c3e885710216 0x240068007003e 0x13c24b4009802a))) (q (q (w 0x6c0028007001b 0xccc00d4013800e 0x1a40024015811e 0x108c6d58dae803b) (w 0x2dc168844f0882 0x6c002817d011e 0x1c002817d097a 0x960048ad5003f)) (q (w 0x7c015cd5918a9 0x345c012805d0012 0x7e2ce802500ba 0x3600d800d0009) (w 0x22944a480471159 0x354c1268d9b1bee 0xa0c29a80c68037 0x96003808f0232)))) (q (q (q (w 0x94451801b1965 0x4c00f80070b22 0x7a012c0090002 0xb43dc401f8b22) (w 0x842aa8019178e 0x36742448c53099a 0x23c012801f0956 0x660098009000e)) (q (w 0x6402480070bee 0x8cc1d38cb28033 0x17c41f285e3060a 0x5ac13d82b911ea) (w 0x2640208029004e 0x36dc0a1814506ee 0xfc06280fd0382 0xec48b814b032e))) (q (q (w 0x400480130032 0x60401c4009800e 0x23c069807c8027 0x7e2c980088033) (w 0x22946cd807f1365 0x54127801d13fe 0x2400980190002 0x2200ac005000e)) (q (w 0x6c4ff401d80a2 0x140098015003a 0x2400c801f0002 0x560048597000e) (w 0x50c04c800f0aa9 0x540c080010216 0x1c0048013003e 0x23c004816f000a))))) (q (q (q (q (w 0x26ca007c0090b2e 0x36740e0827b049e 0x2240058d0f0aaa 0x1400080130b26) (w 0x3c00a8009000e 0x60425e80090b2e 0x2e00280070012 0x9ec04c89570691)) (q (w 0xc0c08c81430642 0x15c40ba400f820e 0x268a00ac17b00ca 0xb545b14019820e) (w 0x6042c9800f0aa2 0xf0c0028013007e 0x1c004800b0032 0x543e8400f8002))) (q (q (w 0x640028013001e 0x165c00380090016 0x240c084bd0012 0x7ca004c007000a) (w 0x1c00480b5020e 0x1654003c005011e 0x2e18880ce8013 0x3e003808f0212)) (q (w 0x4400b811f07a1 0xcc00782a7024a 0x23c06181090622 0x140038195027a) (w 0x1c2cc847b010e 0x3e003859915aa 0x1664007807b1bed 0x4f4006400f800e)))) (q (q (q (w 0x166456a8007001e 0x3e02e800d800e 0x3c003808b0fa1 0x13dc15389648023) (w 0xde412e815d0196 0x306c4248867062a 0x140e48009011e 0x34003813d0002)) (q (w 0xc00540138022 0xe003808f0202 0x345c26f88db0989 0x467c88a51b36) (w 0x240088007027a 0x600987b9001e 0x8c067826d00f1 0x14c43383cd0066))) (q (q (w 0x1c0028195001a 0x129404787fb01ba 0x4c62a84790002 0x4940014001801e) (w 0x1c0008003823e 0x54c5cf4001800a 0x3c000832318aa 0x600380050006)) (w 0x3c000802b1a2d 0x12f2000c0070b32 0x14006800102fe 0x3859b000e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h40 h59 h61 h69 h95 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4156,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u69 Z1052 69),(R u98 Z2151 98),Z3618⟩,⟨(R u1 Z417 1),Z1265,Z2345,Z3897⟩,⟨(R u69 Z652 69),Z1447,Z2700,Z3978⟩,⟨Z810,(R (R Z1794 u67 67) u97 97),(R u63 (R u61 Z3140 61) 63),Z4073⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),(R u82 Z1115 82),(R (R Z2219 u111 111) u123 123),Z3704⟩,⟨Z519,(R u82 Z1322 82),(R u128 Z2477 128),Z3918⟩,⟨Z714,Z1500,Z2859,Z4022⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1877 u5 5),Z3318,(R Z4101 u126 126)⟩⟩,⟨⟨Z300,(R (R Z1180 u95 95) u119 119),Z2252,Z3784⟩,⟨(R (R Z562 u67 67) u73 73),Z1381,Z2594,Z3938⟩,⟨(R Z772 u111 111),(R Z1551 u126 126),Z2966,Z4039⟩,⟨Z935,(R u98 Z1948 98),Z3445,Z4120⟩⟩,⟨⟨Z346,Z1215,Z2307,Z3847⟩,⟨Z612,Z1421,Z2655,(R Z3960 u126 126)⟩,⟨Z788,(R u34 (R u1 Z1666 1) 34),(R (R Z3094 u59 59) u64 64),Z4056⟩,⟨(R u18 Z983 18),(R u40 Z2025 40),Z3539,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4160,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u69 Z1063 69),(R u98 Z2160 98),Z3637⟩,⟨(R u1 Z424 1),(R (R Z1285 u73 73) u81 81),Z2362,Z3903⟩,⟨(R u69 Z659 69),(R u61 Z1465 61),Z2745,Z3985⟩,⟨Z814,(R u40 (R u34 Z1800 34) 40),(R u61 Z3186 61),Z4077⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1126,Z2224,Z3721⟩,⟨Z525,(R u82 Z1329 82),Z2525,Z3924⟩,⟨Z719,Z1512,(R (R Z2908 u104 104) u119 119),Z4026⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,Z3325,Z4106⟩⟩,⟨⟨Z317,Z1187,Z2256,Z3792⟩,⟨Z588,(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3944⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1628 u31 31) u64 64),Z2989,Z4043⟩,⟨Z948,(R (R Z1984 u47 47) u55 55),Z3464,Z4124⟩⟩,⟨⟨Z374,Z1222,(R (R Z2326 u111 111) u125 125),Z3858⟩,⟨Z616,Z1426,Z2671,Z3965⟩,⟨Z792,(R u98 Z1735 98),(R u128 Z3114 128),Z4060⟩,⟨(R u82 Z999 82),Z2091,Z3559,Z4141⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4164 u126 126),Z184,Z184⟩,(R u18 Z1077 18),(R (R Z2191 u47 47) u59 59),Z3670⟩,⟨Z497,(R u18 Z1290 18),(R Z2376 u126 126),Z3909⟩,⟨Z671,Z1479,(R Z2751 u125 125),Z3997⟩,⟨Z818,(R u34 Z1815 34),(R u128 (R u127 Z3295 127) 128),Z4083⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1153 u31 31) u55 55),Z2230,Z3758⟩,⟨Z531,Z1341,(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨Z724,Z1516,Z2946,Z4030⟩,⟨(R u82 Z910 82),(R u69 Z1894 69),Z3335,Z4110⟩⟩,⟨⟨(R u69 Z329 69),Z1192,Z2262,Z3800⟩,⟨Z595,Z1399,Z2636,Z3951⟩,⟨Z780,(R u128 Z1645 128),Z3001,Z4047⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2010 u111 111) u119 119),Z3489,Z4128⟩⟩,⟨⟨Z391,Z1228,Z2330,Z3866⟩,⟨Z621,Z1430,Z2681,Z3970⟩,⟨Z796,(R u98 Z1740 98),(R u63 (R u61 Z3126 61) 63),(R Z4064 u126 126)⟩,⟨(R u82 Z1009 82),(R (R Z2112 u73 73) u97 97),Z3577,Z4146⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u82 Z1107 82),Z2200,Z3686⟩,⟨Z512,(R u18 Z1303 18),(R Z2381 u126 126),Z3914⟩,⟨Z705,(R (R Z1496 u95 95) u125 125),Z2783,Z4017⟩,⟨Z823,(R u98 Z1839 98),(R u128 (R u127 Z3299 127) 128),Z4093⟩⟩,⟨⟨(R u69 Z282 69),Z1167,Z2236,Z3764⟩,⟨Z548,(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3934⟩,⟨(R (R Z749 u31 31) u47 47),Z1532,(R (R Z2960 u123 123) u125 125),Z4034⟩,⟨Z917,(R u40 (R u34 Z1916 34) 40),Z3352,Z4114⟩⟩,⟨⟨Z336,Z1211,Z2276,Z3829⟩,⟨Z605,Z1404,(R (R Z2645 u119 119) u123 123),Z3956⟩,⟨Z784,(R u128 Z1651 128),Z3071,Z4051⟩,⟨(R (R Z969 u67 67) u81 81),(R u40 Z2017 40),Z3505,(R Z4132 u126 126)⟩⟩,⟨⟨(R Z403 u104 104),Z1234,Z2339,Z3875⟩,⟨(R Z643 u5 5),Z1439,Z2695,Z3974⟩,⟨Z806,Z1777,(R u63 (R u61 Z3136 61) 63),Z4069⟩,⟨Z1021,(R u34 Z2125 34),Z3614,(R Z4152 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4157 u126 126),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1053,(R u98 Z2154 98),Z3619⟩,⟨(R u1 Z420 1),Z1268,Z2356,Z3900⟩,⟨(R u69 Z653 69),(R u61 Z1454 61),Z2732,Z3979⟩,⟨Z811,(R (R Z1795 u67 67) u97 97),(R u61 Z3182 61),Z4074⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R u82 Z1119 82),(R (R Z2221 u111 111) u123 123),Z3706⟩,⟨Z520,(R u82 Z1323 82),(R (R Z2483 u104 104) u111 111),Z3919⟩,⟨Z715,Z1503,(R (R Z2881 u55 55) u64 64),Z4023⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,Z3319,Z4103⟩⟩,⟨⟨Z308,(R (R Z1181 u95 95) u119 119),Z2253,Z3787⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1389 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),(R Z3939 u126 126)⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1552 u126 126),Z2977,Z4040⟩,⟨Z936,(R u98 Z1950 98),Z3449,Z4121⟩⟩,⟨⟨(R Z351 u67 67),Z1216,Z2309,Z3848⟩,⟨Z613,Z1423,Z2656,Z3961⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),(R (R Z3096 u59 59) u64 64),Z4057⟩,⟨(R u18 Z985 18),(R u40 Z2031 40),Z3540,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4161 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1064,(R u98 Z2161 98),Z3639⟩,⟨(R u1 Z426 1),(R (R Z1286 u73 73) u81 81),Z2364,Z3904⟩,⟨Z660,(R u61 Z1466 61),(R (R Z2747 u119 119) u125 125),Z3987⟩,⟨Z815,(R u34 Z1802 34),(R u61 Z3187 61),(R Z4078 u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1129,Z2226,Z3722⟩,⟨Z528,(R u82 Z1331 82),(R (R Z2537 u81 81) u97 97),Z3925⟩,⟨Z720,Z1513,Z2912,Z4027⟩,⟨(R u82 Z906 82),(R u69 Z1887 69),Z3327,Z4107⟩⟩,⟨⟨Z318,Z1189,Z2257,Z3793⟩,⟨Z590,Z1394,Z2623,Z3945⟩,⟨Z777,(R (R Z1629 u31 31) u64 64),Z2990,Z4044⟩,⟨Z950,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3465,Z4125⟩⟩,⟨⟨Z380,Z1224,(R Z2327 u125 125),Z3860⟩,⟨Z617,Z1427,Z2673,Z3966⟩,⟨Z793,(R u98 Z1736 98),(R u128 Z3115 128),Z4061⟩,⟨(R u82 Z1000 82),Z2093,Z3560,Z4142⟩⟩⟩,⟨⟨⟨⟨Z185,Z4165,Z185,Z185⟩,(R u18 Z1081 18),(R (R Z2193 u47 47) u59 59),Z3680⟩,⟨Z498,(R u18 Z1293 18),(R Z2378 u126 126),Z3911⟩,⟨Z702,Z1481,(R (R Z2752 u119 119) u125 125),Z4009⟩,⟨Z819,(R u98 Z1827 98),(R u128 (R u127 Z3296 127) 128),Z4085⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1154 u31 31) u55 55),Z2231,Z3760⟩,⟨Z532,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3930⟩,⟨Z735,Z1527,Z2947,Z4031⟩,⟨(R u82 Z912 82),(R u69 Z1898 69),Z3337,Z4111⟩⟩,⟨⟨(R u69 Z330 69),Z1200,Z2267,Z3823⟩,⟨Z596,Z1400,(R (R Z2641 u119 119) u123 123),Z3952⟩,⟨Z781,(R u128 Z1647 128),(R Z3012 u126 126),Z4048⟩,⟨(R Z965 u81 81),(R u40 Z2013 40),Z3493,Z4129⟩⟩,⟨⟨Z400,Z1231,Z2331,Z3868⟩,⟨Z630,Z1432,Z2682,Z3971⟩,⟨Z797,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u61 Z3127 61) 63),Z4065⟩,⟨(R u82 Z1010 82),(R (R Z2114 u73 73) u97 97),Z3578,Z4148⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1108 82),Z2205,Z3688⟩,⟨Z513,(R u18 Z1306 18),Z2435,Z3915⟩,⟨Z707,(R (R Z1497 u95 95) u125 125),(R Z2801 u126 126),Z4018⟩,⟨Z826,(R u98 Z1840 98),(R u128 (R u127 Z3300 127) 128),Z4095⟩⟩,⟨⟨Z287,(R Z1176 u95 95),Z2241,Z3765⟩,⟨Z557,Z1369,(R u98 (R u82 Z2583 82) 98),Z3935⟩,⟨(R (R Z750 u31 31) u47 47),Z1534,(R (R Z2961 u123 123) u125 125),Z4035⟩,⟨Z922,(R u40 (R u34 Z1917 34) 40),Z3395,Z4115⟩⟩,⟨⟨(R u69 Z340 69),Z1212,(R u61 Z2282 61),Z3830⟩,⟨Z606,Z1406,(R (R Z2646 u119 119) u123 123),Z3957⟩,⟨Z785,(R u128 Z1652 128),Z3085,Z4053⟩,⟨Z970,(R u40 Z2019 40),Z3517,Z4134⟩⟩,⟨⟨(R Z404 u104 104),Z1235,Z2341,Z3881⟩,⟨(R u69 Z646 69),Z1440,Z2696,Z3975⟩,⟨Z807,Z1778,(R u63 (R u61 Z3137 61) 63),Z4070⟩,⟨Z1023,(R u34 Z2134 34),Z3615,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4158,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u69 Z1057 69),(R u98 Z2157 98),Z3620⟩,⟨(R u1 Z421 1),Z1274,Z2357,Z3901⟩,⟨Z654,(R u61 Z1456 61),Z2733,(R Z3980 u126 126)⟩,⟨Z812,(R (R Z1796 u67 67) u97 97),(R u61 Z3183 61),Z4075⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R u82 Z1120 82),(R (R Z2222 u111 111) u123 123),Z3716⟩,⟨Z522,(R u82 Z1325 82),Z2488,Z3922⟩,⟨Z716,Z1504,(R u128 Z2900 128),Z4024⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,Z3321,Z4104⟩⟩,⟨⟨Z309,Z1182,Z2254,Z3789⟩,⟨Z565,(R (R Z1390 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3940⟩,⟨(R (R Z774 u95 95) u111 111),Z1606,Z2978,Z4041⟩,⟨Z937,(R Z1955 u104 104),Z3460,Z4122⟩⟩,⟨⟨(R u40 Z362 40),Z1217,(R (R Z2323 u111 111) u125 125),Z3849⟩,⟨Z614,Z1424,Z2665,Z3963⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),(R u128 Z3108 128),Z4058⟩,⟨(R u82 Z997 82),Z2064,Z3542,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u69 Z1065 69),(R u98 Z2163 98),Z3641⟩,⟨Z471,(R (R Z1287 u73 73) u81 81),Z2368,Z3906⟩,⟨(R u69 Z664 69),(R u61 Z1467 61),(R (R Z2748 u119 119) u125 125),Z3989⟩,⟨Z816,(R u40 (R u34 Z1810 34) 40),Z3195,Z4079⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1135,Z2228,Z3724⟩,⟨Z529,(R u82 Z1332 82),(R (R Z2538 u81 81) u97 97),Z3926⟩,⟨Z721,Z1514,(R u61 Z2919 61),Z4028⟩,⟨(R u82 Z907 82),Z1892,Z3328,Z4108⟩⟩,⟨⟨Z320,Z1190,Z2258,Z3794⟩,⟨Z593,Z1395,Z2624,Z3946⟩,⟨Z778,(R (R Z1630 u31 31) u64 64),Z2994,Z4045⟩,⟨Z952,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3467,Z4126⟩⟩,⟨⟨Z382,Z1225,(R (R Z2328 u111 111) u125 125),Z3861⟩,⟨Z618,Z1428,Z2679,Z3967⟩,⟨Z794,(R u98 Z1737 98),(R Z3121 u123 123),Z4062⟩,⟨(R u82 Z1007 82),Z2096,Z3572,Z4144⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z4166 u126 126),Z186,Z186⟩,(R u18 Z1082 18),(R (R Z2195 u47 47) u59 59),Z3683⟩,⟨(R (R Z509 u66 66) u73 73),(R u18 Z1297 18),(R Z2379 u126 126),Z3912⟩,⟨Z703,Z1490,Z2753,Z4011⟩,⟨Z820,(R u98 Z1828 98),(R u128 (R u127 Z3297 127) 128),Z4087⟩⟩,⟨⟨(R u69 Z276 69),(R (R Z1155 u31 31) u55 55),Z2233,Z3762⟩,⟨Z544,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3931⟩,⟨(R (R Z747 u31 31) u47 47),Z1528,Z2958,Z4032⟩,⟨(R u82 Z914 82),Z1905,Z3339,Z4112⟩⟩,⟨⟨Z334,Z1202,Z2269,Z3826⟩,⟨Z599,Z1401,(R (R Z2642 u119 119) u123 123),Z3953⟩,⟨Z782,(R u128 Z1648 128),(R Z3016 u126 126),(R Z4049 u126 126)⟩,⟨(R (R Z966 u67 67) u81 81),(R u40 Z2014 40),Z3495,Z4130⟩⟩,⟨⟨(R Z401 u104 104),Z1232,Z2332,Z3873⟩,⟨Z631,Z1436,Z2693,Z3972⟩,⟨Z804,Z1746,(R u63 (R u61 Z3128 61) 63),Z4067⟩,⟨(R u82 Z1011 82),(R (R Z2115 u73 73) u97 97),Z3579,Z4150⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u82 Z1109 82),Z2211,Z3697⟩,⟨Z515,(R u82 Z1316 82),(R (R Z2458 u47 47) u64 64),Z3916⟩,⟨Z710,(R Z1498 u125 125),(R Z2804 u126 126),Z4019⟩,⟨Z827,(R u98 Z1841 98),(R u128 (R Z3316 u126 126) 128),Z4097⟩⟩,⟨⟨Z288,(R (R Z1177 u95 95) u119 119),Z2242,Z3773⟩,⟨(R (R Z559 u67 67) u73 73),Z1370,(R u98 (R u82 Z2586 82) 98),Z3936⟩,⟨Z751,Z1538,(R (R Z2964 u123 123) u125 125),Z4036⟩,⟨Z924,(R u98 Z1936 98),Z3434,Z4117⟩⟩,⟨⟨(R u69 Z341 69),Z1213,(R u61 Z2286 61),Z3832⟩,⟨Z607,Z1407,Z2647,Z3958⟩,⟨Z786,(R Z1653 u95 95),(R (R Z3092 u59 59) u64 64),Z4054⟩,⟨(R u18 Z972 18),(R u40 Z2020 40),Z3521,Z4135⟩⟩,⟨⟨(R Z405 u104 104),Z1260,Z2342,Z3895⟩,⟨Z647,Z1442,Z2697,Z3976⟩,⟨Z808,Z1780,(R u63 (R u61 Z3138 61) 63),Z4071⟩,⟨(R Z1048 u5 5),(R u98 Z2145 98),Z3616,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4159,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1058,(R u98 Z2158 98),Z3632⟩,⟨(R u1 Z423 1),(R (R Z1282 u73 73) u81 81),Z2359,Z3902⟩,⟨(R u69 Z658 69),(R u61 Z1457 61),Z2736,Z3981⟩,⟨Z813,Z1799,(R u61 Z3184 61),Z4076⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u82 Z1121 82),Z2223,Z3719⟩,⟨Z524,(R u82 Z1328 82),Z2513,Z3923⟩,⟨Z718,Z1510,(R u128 Z2903 128),Z4025⟩,⟨(R u18 Z890 18),(R u69 Z1882 69),Z3324,Z4105⟩⟩,⟨⟨Z310,Z1184,Z2255,Z3791⟩,⟨Z572,(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3943⟩,⟨(R (R Z775 u95 95) u111 111),Z1617,Z2981,Z4042⟩,⟨Z941,Z1958,Z3463,(R Z4123 u126 126)⟩⟩,⟨⟨(R u40 Z373 40),Z1218,(R (R Z2325 u111 111) u125 125),Z3854⟩,⟨Z615,Z1425,Z2670,Z3964⟩,⟨Z791,(R u34 (R Z1729 u2 2) 34),(R u128 Z3110 128),Z4059⟩,⟨(R u82 Z998 82),Z2089,Z3543,(R Z4140 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4163,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u69 Z1069 69),Z2170,Z3665⟩,⟨Z472,Z1288,Z2370,Z3908⟩,⟨(R Z667 u73 73),Z1478,(R (R Z2750 u119 119) u125 125),Z3993⟩,⟨Z817,(R u40 (R u34 Z1811 34) 40),(R Z3203 u64 64),Z4081⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1151 u31 31) u55 55),Z2229,Z3756⟩,⟨Z530,Z1337,(R (R Z2539 u81 81) u97 97),Z3928⟩,⟨Z723,Z1515,Z2932,Z4029⟩,⟨(R u82 Z909 82),(R u69 Z1893 69),Z3333,Z4109⟩⟩,⟨⟨(R u69 Z328 69),Z1191,Z2259,Z3799⟩,⟨Z594,Z1397,Z2630,Z3949⟩,⟨Z779,(R (R Z1631 u31 31) u64 64),Z2995,Z4046⟩,⟨Z961,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3488,Z4127⟩⟩,⟨⟨Z385,Z1227,Z2329,Z3864⟩,⟨Z619,Z1429,Z2680,Z3969⟩,⟨Z795,(R u98 Z1739 98),(R u63 (R u61 Z3125 61) 63),Z4063⟩,⟨(R u82 Z1008 82),Z2102,Z3575,Z4145⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z4167 u126 126),Z187,Z187⟩,(R u82 Z1103 82),(R (R Z2196 u47 47) u59 59),Z3684⟩,⟨(R (R Z510 u66 66) u73 73),(R u18 Z1299 18),(R Z2380 u126 126),Z3913⟩,⟨Z704,(R (R Z1495 u95 95) u125 125),Z2782,(R Z4015 u126 126)⟩,⟨Z821,(R u98 Z1829 98),(R u128 (R u127 Z3298 127) 128),Z4091⟩⟩,⟨⟨(R u69 Z281 69),Z1161,Z2235,Z3763⟩,⟨Z545,(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3933⟩,⟨(R (R Z748 u31 31) u47 47),Z1529,(R (R Z2959 u123 123) u125 125),(R Z4033 u126 126)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u40 (R u34 Z1906 34) 40),Z3341,(R Z4113 u126 126)⟩⟩,⟨⟨Z335,Z1210,Z2270,Z3828⟩,⟨Z600,Z1402,(R Z2643 u119 119),Z3954⟩,⟨Z783,(R u128 Z1650 128),(R Z3017 u126 126),Z4050⟩,⟨(R (R Z967 u67 67) u81 81),(R u40 Z2016 40),Z3496,Z4131⟩⟩,⟨⟨(R Z402 u104 104),Z1233,Z2333,Z3874⟩,⟨Z634,Z1437,Z2694,Z3973⟩,⟨Z805,Z1763,(R u63 (R u61 Z3135 61) 63),Z4068⟩,⟨(R u82 Z1012 82),(R u34 Z2119 34),Z3613,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u82 Z1113 82),(R (R Z2217 u111 111) u123 123),Z3703⟩,⟨Z518,(R u82 Z1319 82),(R u128 Z2473 128),(R Z3917 u126 126)⟩,⟨Z713,(R (R Z1499 u95 95) u125 125),(R Z2805 u126 126),Z4020⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z3317,Z4099⟩⟩,⟨⟨Z293,(R (R Z1179 u95 95) u119 119),Z2250,Z3774⟩,⟨(R (R Z560 u67 67) u73 73),Z1375,(R u98 (R u82 Z2587 82) 98),Z3937⟩,⟨Z752,Z1540,Z2965,Z4038⟩,⟨Z926,(R u98 Z1937 98),Z3437,Z4119⟩⟩,⟨⟨(R u69 Z342 69),Z1214,(R u61 Z2295 61),Z3842⟩,⟨Z611,Z1413,Z2652,Z3959⟩,⟨Z787,(R u34 (R u1 Z1663 1) 34),(R (R Z3093 u59 59) u64 64),Z4055⟩,⟨(R u18 Z981 18),(R u40 Z2021 40),Z3536,Z4136⟩⟩,⟨⟨(R u1 Z411 1),Z1262,Z2343,Z3896⟩,⟨Z648,Z1444,Z2699,Z3977⟩,⟨Z809,Z1789,(R u63 (R u61 Z3139 61) 63),Z4072⟩,⟨Z1051,(R u98 Z2148 98),Z3617,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
