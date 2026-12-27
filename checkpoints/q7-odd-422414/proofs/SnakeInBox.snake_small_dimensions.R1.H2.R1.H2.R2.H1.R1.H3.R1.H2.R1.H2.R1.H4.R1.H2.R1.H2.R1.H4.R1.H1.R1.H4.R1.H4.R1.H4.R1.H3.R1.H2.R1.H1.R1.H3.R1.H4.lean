import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2574723 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1876163) (lf 90119) (lf 90119)) (lf 8560118009301034123400) (lf 936862535504150670) (lf 3277107)) (node (lf 25840603750411) (lf 97318524493969) (lf 14564368537) (lf 3391851)) (node (lf 47830836371475) (lf 12416622745) (lf 1908905) (lf 133051108442136)) (node (lf 157232243326990) (lf 13893181639) (lf 68726792364093) (lf 1335420))) (node (node (node (lf 1543626759) (lf 133054732320846) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 114912858316945) (lf 3522881)) (node (lf 113810124955787) (lf 133602945163411) (lf 53332555817037) (lf 3309941)) (node (lf 10330428896601853558792) (lf 102816283967642) (lf 68727060930667) (lf 15369207836)) (node (lf 1368227) (lf 13490512009) (lf 3383707) (lf 102266795671606))) (node (node (node (lf 1138699) (lf 14630748250) (lf 1138699) (lf 1138699)) (lf 7315234829) (lf 1089990970752647314) (lf 3408207)) (node (lf 1204243) (lf 12685090997) (lf 1585320401323098192) (lf 86871082516496)) (node (lf 87421711769747) (lf 35738222010417) (lf 1657386792527724592) (lf 10604027934)) (node (lf 1026919682631073954) (lf 129207314784459) (lf 3522841) (lf 13087752250))) (node (node (node (lf 13624369291) (lf 133056611369066) (lf 13624369291) (lf 13624369291)) (lf 96768768688294) (lf 16443482325) (lf 3318163)) (node (lf 14161436819) (lf 101167352135830) (lf 1876195) (lf 85772107743256)) (node (lf 6862900449933387776138) (lf 696387) (lf 2007157) (lf 1597603)) (node (lf 3825541159) (lf 14832738507) (lf 3326245) (lf 786496)))) (node (node (node (node (lf 1204359) (lf 1597552) (lf 1204359) (lf 1204359)) (lf 32438747488267) (lf 1712209) (lf 3391803)) (node (lf 43433863667727) (lf 97318323159184) (lf 1558296054712582170) (lf 3539307)) (node (lf 87421443301523) (lf 33539064422427) (lf 1630362445917470762) (lf 10940022812)) (node (lf 10671595673) (lf 927851487757353094) (lf 1711436585126035516) (lf 11677491246))) (node (node (node (lf 13355786375) (lf 827478) (lf 13355786375) (lf 13355786375)) (lf 6862972516324592599178) (lf 114912656949392) (lf 3227973)) (node (lf 113811198697607) (lf 1482805) (lf 68725718605901) (lf 3342711)) (node (lf 12416393367) (lf 35738222026781) (lf 68727060930637) (lf 10469998620)) (node (lf 368681) (lf 15638012041) (lf 3178765) (lf 113261912113206))) (node (node (node (lf 1812062219) (lf 917600) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 7852433491) (lf 3162451)) (node (lf 1812127763) (lf 1499191) (lf 1585320401323098192) (lf 102264245534736)) (node (lf 102814874558611) (lf 175926222979120) (lf 7852679251) (lf 133051511095326)) (node (lf 100617059377319) (lf 129206509461643) (lf 3522845) (lf 12483035194))) (node (node (node (lf 15944059559947) (lf 16241361010) (lf 15944059559947) (lf 15944059559947)) (lf 1450033) (lf 5973401623) (lf 3490145)) (node (lf 86321931657363) (lf 1515577) (lf 15638225095) (lf 100065759117336)) (node (lf 1286173) (lf 1679555) (lf 16443662517) (lf 14630469667)) (node (lf 3288670217) (lf 15906513101) (lf 3326247) (lf 16241279040)))) (node (node (node (node (lf 1335435) (lf 1597564) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 62127843434569) (lf 3277117)) (node (lf 113809185431691) (lf 63225878437907) (lf 120410684874907) (lf 3285391)) (node (lf 100615582834823) (lf 1414162721943142426) (lf 130307900334251) (lf 10469507100)) (node (lf 10604478616) (lf 5973352521) (lf 3195139) (lf 119858445107246))) (node (node (node (lf 11208417415) (lf 16241279062) (lf 11208417415) (lf 11208417415)) (lf 8633913991695749628042) (lf 63228026216531) (lf 3162439)) (node (lf 7600842263877932630150) (lf 3825639445) (lf 68725987057741) (lf 3375485)) (node (lf 50029859676187) (lf 35738221912093) (lf 130307900154029) (lf 102265185058846)) (node (lf 1417379) (lf 58829979639883) (lf 3293455) (lf 12214640694))) (node (node (node (lf 5033385995) (lf 15705350250) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 7852499029) (lf 3539287)) (node (lf 5570453523) (lf 3691405351) (lf 106994141370980030466244642) (lf 9664380944)) (node (lf 120409073885339) (lf 680003) (lf 134706483716307) (lf 12214255651)) (node (lf 12282306727) (lf 8634058123378647646346) (lf 3473695) (lf 12483166266))) (node (node (lf 95118293049483) (lf 62126769446959) (lf 12617969311018801217558) (lf 3195235)) (node (lf 1237015) (lf 35737953542169) (lf 15571108038) (lf 13087473688)) (node (lf 10478164998020038606860) (lf 1745101) (lf 205616325509174) (lf 1335397)) (node (lf 11879653543) (lf 1695823) (lf 3309867) (lf 704579)))) (node (node (node (node (lf 873787397950750854) (lf 13825253454) (lf 873787397950750854) (lf 873787397950750854)) (lf 96218878664843) (lf 62128917192781) (lf 3408193)) (node (lf 96217938927759) (lf 133602945179827) (lf 120960977551514) (lf 3482023)) (node (lf 819742003734659206) (lf 846779546229620890) (lf 1062978719843958954) (lf 10469687324)) (node (lf 319523) (lf 7047028745) (lf 3350935) (lf 128654538260526))) (node (node (node (lf 40133852274697) (lf 15369715802) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 133604958691475) (lf 3195211)) (node (lf 10035389090457605734408) (lf 7852171285) (lf 121510733455517) (lf 3506557)) (node (lf 50029859659795) (lf 103916399665309) (lf 62129722499121) (lf 113260301500446)) (node (lf 1876137) (lf 99740291233316286277107722) (lf 3178773) (lf 133053121708086))) (node (node (node (lf 10403045515) (lf 16242221170) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 14832804051) (lf 3473755)) (node (lf 12013723795) (lf 101717107957911) (lf 827491) (lf 128652524994576)) (node (lf 120407194820747) (lf 1728707) (lf 134156727894226) (lf 524323)) (node (lf 11745419399) (lf 7315529805) (lf 3195173) (lf 1597504))) (node (node (lf 25839664226311) (lf 35737416572945) (lf 53332287348761) (lf 3211625)) (node (lf 30238650343447) (lf 12416639157) (lf 1908841) (lf 10201374744)) (node (lf 1302559) (lf 47834058006599) (lf 1908953) (lf 1335408)) (node (lf 12416589993) (lf 1504246261309030414) (lf 3457327) (lf 786499))))) (node (node (node (node (node (lf 548871) (lf 15704342595) (lf 548871) (lf 548871)) (lf 1400875) (lf 114363102478478) (lf 3309875)) (node (lf 43432789794827) (lf 97318457409704) (lf 1794139) (lf 3441003)) (node (lf 30238650327047) (lf 12416524441) (lf 1925227) (lf 10201563160)) (node (lf 10671579287) (lf 113812943986823) (lf 1711436585663037532) (lf 100067235512366))) (node (node (node (lf 2617368583) (lf 13825441870) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 114912858284177) (lf 3547567)) (node (lf 113811198697611) (lf 133603213598867) (lf 68725987057755) (lf 3342709)) (node (lf 10330573028832560988180) (lf 1548349) (lf 62129722712141) (lf 128653330300956)) (node (lf 1400995) (lf 14564335817) (lf 3178761) (lf 12214337590))) (node (node (node (lf 1006739467) (lf 827488) (lf 1006739467) (lf 1006739467)) (lf 11879686315) (lf 1744981) (lf 3457359)) (node (lf 1543675923) (lf 16443187381) (lf 193520556802136) (lf 10939924496)) (node (lf 87421711769739) (lf 1441187618913452080) (lf 1657386792259289136) (lf 15369224222)) (node (lf 1368103) (lf 120410282221707) (lf 3375389) (lf 113262180548666))) (node (node (node (lf 13624500363) (lf 15704490090) (lf 13624500363) (lf 13624500363)) (lf 96768768688270) (lf 9003002018649834406036) (lf 3375457)) (node (lf 7748434236364146507923) (lf 828762948696850582) (lf 1908965) (lf 86871619387416)) (node (lf 8043492070650799079562) (lf 630857) (lf 68727329415253) (lf 13825761358)) (node (lf 2751782921) (lf 15906480331) (lf 3162407) (lf 1876032)))) (node (node (node (node (lf 1335431) (lf 16241279043) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 53331750412365) (lf 3473723)) (node (lf 81605370651179753903570950) (lf 1466419) (lf 1558295504352788506) (lf 3244397)) (node (lf 100615582834835) (lf 1414163272303001642) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 10671595665) (lf 1646665) (lf 14020088509751603462204) (lf 13087653934))) (node (node (node (lf 10134610055) (lf 1876054) (lf 10134610055) (lf 10134610055)) (lf 8633913991695816810658) (lf 1728595) (lf 3260741)) (node (lf 113811198828687) (lf 3825639475) (lf 68725718605853) (lf 3449251)) (node (lf 14563877015) (lf 68723839311931) (lf 68727060930605) (lf 10940039198)) (node (lf 434217) (lf 8560262142083443769480) (lf 3244301) (lf 12214517814))) (node (node (node (lf 2885804043) (lf 16241279072) (lf 2885804043) (lf 2885804043)) (lf 12685025453) (lf 6241853525) (lf 3359063)) (node (lf 3422740499) (lf 3825655859) (lf 1859683) (lf 9664200720)) (node (lf 120407060603027) (lf 1597507) (lf 7852679219) (lf 10604216350)) (node (lf 96218610196615) (lf 129207314768011) (lf 3359007) (lf 12483076154))) (node (node (lf 9887797121271134789642) (lf 35737416622125) (lf 5839151175) (lf 3514795)) (node (lf 99516339658901) (lf 35737953558581) (lf 15638225063) (lf 102264782405656)) (node (lf 51129237069837) (lf 1679561) (lf 942167) (lf 14631067738)) (node (lf 7046832169) (lf 15906611405) (lf 3162411) (lf 1015872)))) (node (node (node (node (lf 1597579) (lf 13825130574) (lf 1597579) (lf 1597579)) (lf 90068884478223274941366282) (lf 62128917192783) (lf 3309885)) (node (lf 87420906365063) (lf 92487031301390908245950482) (lf 120960977617098) (lf 3375473)) (node (lf 100615985488019) (lf 103916399648923) (lf 129207851638955) (lf 10469531676)) (node (lf 10604478608) (lf 7047094345) (lf 3260675) (lf 11677728814))) (node (node (node (lf 13355901063) (lf 1015894) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 50033618214931) (lf 3211591)) (node (lf 1187857) (lf 7852204085) (lf 53332555702301) (lf 3391869)) (node (lf 32437539397651) (lf 68723839311917) (lf 130307833233612) (lf 10603724830)) (node (lf 1482915) (lf 58829174300683) (lf 3457297) (lf 15369420854))) (node (node (node (lf 5033517067) (lf 917605) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 6241820693) (lf 3211609)) (node (lf 10134659219) (lf 3691405335) (lf 16309379299) (lf 119856431841296)) (node (lf 102815008776339) (lf 811075) (lf 134706483716275) (lf 12215148598)) (node (lf 11342766215) (lf 1679437) (lf 3490079) (lf 133053390143546))) (node (node (lf 774704907479523466) (lf 62125695688721) (lf 1777753) (lf 3309923)) (node (lf 17044108140563) (lf 35737953443865) (lf 15571108006) (lf 113259898847256)) (node (lf 12684861595) (lf 1876173) (lf 2007273) (lf 15704342563)) (node (lf 12416524455) (lf 44535523139599) (lf 3326251) (lf 1597526)))) (node (node (node (node (lf 1105927) (lf 15369617486) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 53331750395921) (lf 3440961)) (node (lf 113810124972175) (lf 133603213615283) (lf 120410617757850) (lf 3506545)) (node (lf 1253401) (lf 103366643826858) (lf 129758144315562) (lf 119857237147676)) (node (lf 352291) (lf 14027399367) (lf 3482023) (lf 11677859886))) (node (node (node (lf 9740205152083657170950) (lf 128657491050586) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288702989) (lf 133605361344659) (lf 3244363)) (node (lf 114910844559497) (lf 12416622771) (lf 121510733389981) (lf 3539325)) (node (lf 32437673615371) (lf 103916399599773) (lf 62129454063665) (lf 10603905054)) (node (lf 1482925) (lf 120410416455883) (lf 3277077) (lf 12214829110))) (node (node (node (lf 11476787339) (lf 1015909) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 16443416787) (lf 3490139)) (node (lf 14161207443) (lf 101717107859607) (lf 860261) (lf 9664593936)) (node (lf 120409073901723) (lf 1859779) (lf 134156727894194) (lf 1335360)) (node (lf 12282290311) (lf 5436448781) (lf 3227941) (lf 13825065024))) (node (node (lf 25840603766799) (lf 62126769446953) (lf 53332287332377) (lf 3309929)) (node (lf 47830836387863) (lf 101717107875993) (lf 62129453998121) (lf 15369175064)) (node (lf 17044242358287) (lf 47834057990151) (lf 1908921) (lf 16241279011)) (node (lf 15637815465) (lf 1504245711217672206) (lf 3506479) (lf 1597536))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15705071722) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747504683) (lf 114363102445710) (lf 3211577)) (node (lf 25840603750407) (lf 97318457409680) (lf 1558296054712647754) (lf 3457387)) (node (lf 47830836371463) (lf 833265998702641304) (lf 59930564976683) (lf 86871887822876)) (node (lf 87421577519247) (lf 13490512007) (lf 1711436585663037500) (lf 102266258800686))) (node (node (node (lf 4764852231) (lf 14630469718) (lf 4764852231) (lf 4764852231)) (lf 129204361715851) (lf 114912791199888) (lf 3178821)) (node (lf 96217938911367) (lf 6863008549520194945170) (lf 53332555816989) (lf 3211639)) (node (lf 10330573028832560988168) (lf 35738222026805) (lf 62129722712109) (lf 10469900316)) (node (lf 1466531) (lf 15638077641) (lf 3211529) (lf 12214362166))) (node (node (node (lf 1812045835) (lf 1876064) (lf 1812045835) (lf 1812045835)) (lf 12684992683) (lf 5973385299) (lf 3490127)) (node (lf 1812111379) (lf 16443220149) (lf 193520556802128) (lf 95667175669776)) (node (lf 102815008792731) (lf 175926223011896) (lf 1990771) (lf 128653464518686)) (node (lf 30239724216359) (lf 129207314800843) (lf 3391773) (lf 12482953274))) (node (node (node (lf 7453250302387237781643) (lf 16241279088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768655502) (lf 5973401683) (lf 3408225)) (node (lf 10182981059645284720658) (lf 101167352037526) (lf 1941733) (lf 10939990040)) (node (lf 8043618171440365453450) (lf 696393) (lf 13724904574675183108148) (lf 704547)) (node (lf 7046766631) (lf 13758980237) (lf 3211559) (lf 15704342592)))) (node (node (node (node (lf 1597575) (lf 16241942642) (lf 1597575) (lf 1597575)) (lf 58827026554891) (lf 62127843434573) (lf 3506491)) (node (lf 87420906365067) (lf 32439284441139) (lf 121510733439179) (lf 3309933)) (node (lf 87421443301511) (lf 1414163272303001626) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 10671562897) (lf 5973286983) (lf 3162371) (lf 113261375242286))) (node (node (node (lf 11208351879) (lf 15704342614) (lf 11208351879) (lf 11208351879)) (lf 8633859947400709554314) (lf 50033618231379) (lf 3293509)) (node (lf 6420178585566483398790) (lf 7852171315) (lf 68725987057749) (lf 3187075)) (node (lf 1269787) (lf 68723570860061) (lf 110016382146554406048989228) (lf 95668115193886)) (node (lf 10773348927599370633250) (lf 1663051) (lf 3293453) (lf 119858981978166))) (node (node (node (lf 5033287691) (lf 1015904) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 7852466261) (lf 3424599)) (node (lf 3422773267) (lf 3825655847) (lf 13060772240729089523746) (lf 13087408144)) (node (lf 102814874558603) (lf 581699) (lf 7718330451) (lf 11677319203)) (node (lf 11745435815) (lf 8043708269824413548682) (lf 3408159) (lf 15369453626))) (node (node (lf 86321394720907) (lf 35737416622121) (lf 5839151127) (lf 3539297)) (node (lf 117108525703317) (lf 35737953558569) (lf 15637995687) (lf 10201071640)) (node (lf 51131384569883) (lf 1745097) (lf 942135) (lf 786467)) (node (lf 7046897705) (lf 15906480269) (lf 3195179) (lf 13825065027)))) (node (node (node (node (lf 1335443) (lf 119860592590926) (lf 1335443) (lf 1335443)) (lf 90068884532266470469812234) (lf 53331750412305) (lf 3350935)) (node (lf 96216999387271) (lf 102816619602099) (lf 990912328639266970) (lf 3408241)) (node (lf 100615985488007) (lf 103916399583387) (lf 129758144512202) (lf 13087506460)) (node (lf 10604445840) (lf 7047159881) (lf 3293443) (lf 11677769774))) (node (node (node (lf 13356032135) (lf 14630518874) (lf 13356032135) (lf 13356032135)) (lf 4094009387) (lf 102158438002440724053245970) (lf 3293511)) (node (lf 10035389090457605750796) (lf 4094074901) (lf 68725987057693) (lf 3416479)) (node (lf 50031738724379) (lf 68723839311901) (lf 130307833233580) (lf 10603749406)) (node (lf 1417385) (lf 99739700883462732043010058) (lf 3490065) (lf 128655075131446))) (node (node (node (lf 11476770955) (lf 1876080) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 7852433429) (lf 3359067)) (node (lf 14161191059) (lf 3691307031) (lf 8929278099347788546210) (lf 9664462864)) (node (lf 120407194820755) (lf 1630403) (lf 134706483585203) (lf 12482723875)) (node (lf 100617059360903) (lf 5436448843) (lf 3522847) (lf 12483264570))) (node (node (lf 918828892453707914) (lf 35737416605713) (lf 53332287348821) (lf 3342691)) (node (lf 47830433718291) (lf 11511025036863824265240) (lf 15570878630) (lf 10201251864)) (node (lf 14832607389) (lf 1026937276964864194) (lf 2007225) (lf 15704809578)) (node (lf 11342766217) (lf 1504246261309063238) (lf 3359023) (lf 14630469699)))) (node (node (node (node (lf 1006706695) (lf 128656685744206) (lf 1006706695) (lf 1006706695)) (lf 129205167038635) (lf 62128917192777) (lf 3473729)) (node (lf 113811198713999) (lf 102816619585683) (lf 1810525) (lf 3539313)) (node (lf 48929945346057) (lf 103366643826842) (lf 129207784521898) (lf 10469769244)) (node (lf 417827) (lf 14564270279) (lf 3514795) (lf 133052584837166))) (node (node (node (lf 84122371432583) (lf 14630649946) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 981901281160872082) (lf 3342667)) (node (lf 14027202705) (lf 12685058227) (lf 121510263619740) (lf 3383707)) (node (lf 50029859659787) (lf 103916332548268) (lf 1657386792527921232) (lf 119857371365406)) (node (lf 1876141) (lf 129206509478091) (lf 3326229) (lf 12482773050))) (node (node (node (lf 13624270987) (lf 1876092) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 14295916693) (lf 3539291)) (node (lf 12013756563) (lf 100617327796375) (lf 893029) (lf 133050571571216)) (node (lf 120409073868947) (lf 598083) (lf 134156727763122) (lf 1597475)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 3260709) (lf 704576))) (node (node (lf 43432789811215) (lf 62126769446929) (lf 53332287234073) (lf 3342697)) (node (lf 47830433718279) (lf 12416639145) (lf 1621353596925313064) (lf 128653061865496)) (node (lf 157232243359766) (lf 12027628456416746422278) (lf 1777849) (lf 16241680498)) (node (lf 12416524425) (lf 113813078204559) (lf 3522863) (lf 1876035))))) (node (node (node (node (node (lf 1138823) (lf 917571) (lf 1138823) (lf 1138823)) (lf 58827026571307) (lf 113813011087502) (lf 3359035)) (node (lf 43432789794823) (lf 97318457376912) (lf 1558296054712647706) (lf 3506539)) (node (lf 47832447049751) (lf 1531963) (lf 1630362445917470794) (lf 10469269532)) (node (lf 87421510402190) (lf 13893165191) (lf 1711436585662906428) (lf 11677466670))) (node (node (node (lf 2617434119) (lf 786518) (lf 2617434119) (lf 2617434119)) (lf 129205167022219) (lf 114912791167120) (lf 3195205)) (node (lf 113810124955783) (lf 8929061900174174208146) (lf 68725718605909) (lf 3252619)) (node (lf 10330573028832560971784) (lf 35738222026797) (lf 68726792478765) (lf 133051376877596)) (node (lf 1859747) (lf 15638143177) (lf 3227913) (lf 13087719478))) (node (node (node (lf 5033271307) (lf 15704342624) (lf 5033271307) (lf 5033271307)) (lf 11611234445) (lf 6241820755) (lf 3539279)) (node (lf 5570207763) (lf 9002857885867424759956) (lf 193520556769360) (lf 100065222246416)) (node (lf 120407194837147) (lf 175926223011888) (lf 7852679267) (lf 10604118046)) (node (lf 10846928731713944436742) (lf 120410416439435) (lf 3490077) (lf 119859250413626))) (node (node (node (lf 1155085) (lf 1015920) (lf 1155085) (lf 1155085)) (lf 96218677297294) (lf 5973401671) (lf 3473761)) (node (lf 10182981059645553156114) (lf 100617260679318) (lf 2007269) (lf 95667712540696)) (node (lf 8043618172539877081226) (lf 11953940565911115726914) (lf 16443662549) (lf 1335382)) (node (lf 3825606697) (lf 14832771277) (lf 3309863) (lf 917568)))) (node (node (node (node (lf 1204363) (lf 1015875) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 53331750412361) (lf 3522875)) (node (lf 96216999387275) (lf 63225878454323) (lf 121510733439131) (lf 3342701)) (node (lf 100615985504407) (lf 1414163272302936090) (lf 130307900334283) (lf 102265050841116)) (node (lf 10537345169) (lf 7047028807) (lf 3187075) (lf 11677646894))) (node (node (node (lf 13355835527) (lf 917590) (lf 13355835527) (lf 13355835527)) (lf 8633913990596238000266) (lf 47834460741651) (lf 3342661)) (node (lf 7600770206283894702214) (lf 4094107701) (lf 53332555767837) (lf 3219847)) (node (lf 32437673631771) (lf 68723839311925) (lf 110016824868412175078228012) (lf 100066161770526)) (node (lf 1384611) (lf 58829174317131) (lf 3326221) (lf 12214599734))) (node (node (node (lf 2885902347) (lf 15704342629) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 5973385237) (lf 3473751)) (node (lf 5570256915) (lf 3825655831) (lf 13060808269526108487714) (lf 113259361976336)) (node (lf 120407060603019) (lf 614467) (lf 7718330419) (lf 11678277678)) (node (lf 100616656707719) (lf 8634004080183119200394) (lf 3440927) (lf 128655343566906))) (node (node (lf 112709673787531) (lf 35737416622097) (lf 5839052823) (lf 3162467)) (node (lf 954862087250813074) (lf 35737953558553) (lf 15235342503) (lf 10201096216)) (node (lf 10478164998020038606868) (lf 1876169) (lf 712759) (lf 1335392)) (node (lf 7046766601) (lf 8707854109071898132620) (lf 3244331) (lf 13826023502)))) (node (node (node (node (lf 1597587) (lf 13825212494) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 62127843434513) (lf 3375425)) (node (lf 113809185431687) (lf 100617462112403) (lf 120960977617050) (lf 3457393)) (node (lf 711652314142883974) (lf 102816351084699) (lf 129758144512170) (lf 113260167282716)) (node (lf 10470228112) (lf 5973286921) (lf 3326211) (lf 15369355310))) (node (node (node (lf 7305658333200028598407) (lf 14630559834) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234859) (lf 133605361361107) (lf 3162443)) (node (lf 10035389090457605750792) (lf 7852236853) (lf 105180088500219139439820828) (lf 3473789)) (node (lf 32437673615379) (lf 95509714816837451367415836) (lf 130307430383788) (lf 13087522846)) (node (lf 1482921) (lf 99740291179273090748661770) (lf 3522833) (lf 12214730806))) (node (node (node (lf 13624254603) (lf 16241279077) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 14564368595) (lf 3391835)) (node (lf 10403111059) (lf 101717107957927) (lf 1876069) (lf 9664503824)) (node (lf 102815008776331) (lf 1663171) (lf 133605898215603) (lf 12483584058)) (node (lf 12282355879) (lf 6241755211) (lf 3178789) (lf 548928))) (node (node (lf 1171471) (lf 62126769446957) (lf 53332287348809) (lf 3178857)) (node (lf 17044108140551) (lf 101717107974297) (lf 15168225446) (lf 119856968712216)) (node (lf 8117414155484147122316) (lf 1630279) (lf 16443580601) (lf 917539)) (node (lf 15637749927) (lf 1504246261309063182) (lf 3408175) (lf 14631329882)))) (node (node (node (node (lf 2617319431) (lf 13825343566) (lf 2617319431) (lf 2617319431)) (lf 129204227498123) (lf 62128917192721) (lf 3506497)) (node (lf 96217938911371) (lf 133603213631667) (lf 53332555817045) (lf 3277173)) (node (lf 48932092846101) (lf 103366643761306) (lf 1941613) (lf 10469810204)) (node (lf 811043) (lf 15638012103) (lf 3547567) (lf 11677958190))) (node (node (node (lf 900812294652502150) (lf 133055537627226) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 1089987672217763986) (lf 3359055)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 53332555800657) (lf 85771570872336)) (node (lf 50031738740763) (lf 103915929829532) (lf 1657386792527921200) (lf 10603986974)) (node (lf 1876149) (lf 113813212455051) (lf 3424537) (lf 12482797626))) (node (node (node (lf 11476885643) (lf 15704391786) (lf 11476885643) (lf 11476885643)) (lf 96218744414351) (lf 14832836821) (lf 3244381)) (node (lf 14161240211) (lf 101167352135846) (lf 958565) (lf 9664692240)) (node (lf 120409073868939) (lf 630851) (lf 133605831098546) (lf 1335363)) (node (lf 1384489) (lf 14027432139) (lf 3309861) (lf 14630469696))) (node (node (lf 43433863553039) (lf 97318524526737) (lf 12691760790363645214744) (lf 3359083)) (node (lf 47832447000599) (lf 12416639129) (lf 1908937) (lf 10201464856)) (node (lf 157232243359758) (lf 12027664485213765386246) (lf 134155989614776) (lf 1015843)) (node (lf 15637881001) (lf 114363102478534) (lf 3162419) (lf 1597541))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ae36a82730f25 0x1e1a436c4dd0a5d 0x1b2a437c27304fa 0x21be43786c504e2) (w 0xdd2438c41307e9 0xe6c20148738746 0x1ec12c4875880e 0x172e35e85ca90ef)) (q (w 0x21ee0be88798c2e 0xd1a43ec6bd0c2d 0x4fc0be487f90f2 0x220e06b831c9103) (w 0x187a442c59f0c41 0x221e2e983490b3a 0x13c2444c13f0f91 0x1af42fa488b89a6))) (q (q (w 0x223e2e58662911b 0x224e26388918302 0x181a44ac88f098d 0x107c36046078d7a) (w 0x19842ef48978e8e 0xd9c44cc1ad0c5a 0x227644a817c9137 0x21f42fa489f827e)) (q (w 0x228617482e08beb 0x21ce20283df10e5 0xdd2451c6bd0d25 0xb82452c4210846) (w 0x1452453c10b0542 0x167c2ea48a989a6 0x18a4353868a8bab 0x16d2297c3670a5e)))) (q (q (q (w 0x22ae34d85b58cd6 0xb82456c22304cd 0x223434948af853e 0x22ce13883489163) (w 0x22d641e84a50e49 0x22de2fc86990ba1 0xb8245cc3290e49 0x134c28b48bb81e2)) (q (w 0x22fe20f84c6917b 0x5fa460c155092d 0x21cc20348c3827e 0x2316105825890e7) (w 0x13d2463c72d0e62 0xa8c00c48c983b2 0x1ab42ff48cb834a 0x17fe0d682930bae))) (q (q (w 0xa92466c8b702fd 0x181c30b48cf8576 0x1c8a469c30b11a3 0x235638d8717078a) (w 0x235e2cd85f904b5 0x18a246cc1810ba2 0x12dc1b3865f0d4e 0x197e0eb84f2896f)) (q (w 0x236e1a388790301 0x237635986b50cc9 0x1d9c00c48df898a 0x2ac3d448e18fe6) (w 0x27c00c48e38f06 0x23963c187a70ea6 0x187c473c66b0cd1 0xd1c475c4c511d3))))) (q (q (q (q (w 0x190e34c864291db 0x19162fd866b0c89 0x1862477c88f0989 0xd1a478c6b30d6a) (w 0x23ce334859d0c3e 0x23d60a5814f0031 0x198c47bc6bd0ca9 0x23ee2ce860c91f3)) (q (w 0x1734304c6b50c11 0x23ee47d865a91fb 0x1f043ab88f50f8d 0x1fdc3b5801891eb) (w 0x5440a4814d0ed7 0x23dc35848f591ea 0x1e04408801891ff 0x1f643ad80189203))) (q (q (w 0x1dbc3fd80188eb7 0x1f043ab80188edf 0x16ec34885dc8eaf 0x18ba2ddc0e5035a) (w 0x240e2f083670b32 0x17e2482c56b0e75 0x235c30e45f98b36 0xd5c1ac849291af)) (q (w 0x2426145830c920f 0x192a326c6ab0c99 0x167c34e464b8d7a 0x1886310890b8a86) (w 0x24363ee856f0f45 0x243e397856f0e75 0x1d4e3d387530031 0x98a488c59f0bf9)))) (q (q (q (w 0x15bc3dd49138432 0x245e0eb82e6922b 0x1aca48cc64b0cc5 0x16742e9491b8d6a) (w 0x181435785d88ba7 0xbfc1704605835a 0x20ac3b381c0923b 0x247e31283668ecf)) (q (w 0x1e0642e87810381 0x16660d685990bc1 0x17861b382b11131 0xb5c00c805904cd) (w 0x85c18f831b01ba 0x21761e3849885af 0x138444cc4e70ab5 0xc7402f831a9243))) (q (q (w 0x249644686629247 0x249e2d0863f07f1 0x198a494c2230a35 0x15ac3f44927924e) (w 0x15bc3d7492b8fba 0x19a42628827125b 0x24341a3861f0b3a 0x235e46b83468b3b)) (q (w 0x18fa497c1d704c9 0x24ce33189318d7a 0x157a49ac6b50cad 0x190c2e8493789a6) (w 0x24ee0c083f91273 0x10141ff805d0159 0x24f61e38492815b 0x99a49fc1d709e9)))))) (q (q (q (q (q (w 0x100c031894183ae 0xca439449438146 0xca43e949458656 0xcd43cf49478e4e) (w 0xd6c27b49498e16 0x221c0c0494b86aa 0xbd630282f4929b 0x18163a7878b0031)) (q (w 0x1d8e3f787630031 0x253e27084e70ab1 0x28c4a8c22104c5 0x86c298851892a7) (w 0xa741704519877a 0x166c34b49558216 0x2134255883492af 0x93c28d49598e3a))) (q (q (w 0xfa429b495b848a 0xdc4214495d89ca 0x1af433f495f86da 0x25861c384048d7b) (w 0x258e196820b061d 0x19fa4b2c26f0691 0x21f433f49679146 0x25a647883448cff)) (q (w 0xc724b5c4090809 0xd124b6c2bb0582 0x2344186496f8c2e 0x1ab42c64971868a) (w 0x6b400285d712e7 0x25de103820d12eb 0xd1a4bcc617068d 0x124bdc2590bea)))) (q (q (q (w 0x10122c6c58f0b1a 0x90c117458f8066 0x25fe22c84bc92fb 0xd144c0c8d1061d) (w 0x167e2cf860e9307 0x1472307c6070d61 0x145a4c2c05f00c2 0x161410189878a3e)) (q (w 0x262e1e284069313 0x263602d805d0a39 0x150c31fc8a30c7d 0x166e2cd861c9147) (w 0x9924c7c20304cd 0x88c1314991806a 0x166e2cd86969327 0x1dc12c49958692))) (q (q (w 0x266634c8684932f 0x2676286899b8c16 0x267e122824b04c5 0x142a4d0c1f104c5) (w 0x266c18749a38416 0x1ad4340499b8a16 0x26962cf830a8d03 0x126a458c8b104b1)) (q (w 0x19224d3c35706b2 0x18da324c6250d5a 0xed431286378d5a 0x2ac30249a986ce) (w 0xe7c10049ab814e 0x9bc36d42018742 0x95413889ad8f36 0x26b643789ac935f))))) (q (q (q (q (w 0x15024d8c5210b11 0xcb438849b38a42 0x26de0558402936b 0x1ef24dcc1bb0511) (w 0x11641ba49bb8416 0xa1c0da8284937b 0xa1e1128266850b 0x17f24dfc8b10a81)) (q (w 0x1b9400c45fd9216 0x1ac42c446e58de2 0x25cc31245a18b42 0x62378c367000a) (w 0xa7c17341af835e 0x25ce14f83209217 0x130a4e0c39d0711 0x19ac34d48f391e6))) (q (q (w 0x271623085589387 0x1b1a4e3c437092e 0x90444d49c980f6 0x5f444784c29397) (w 0x126c1f08496939b 0x274607d817c939f 0xb824e9c29f0abd 0x1ad42e649d5852e)) (q (w 0xe941cd84f493af 0x276e269855893b3 0xf3a4eec8fd061d 0x277e24b849300c2) (w 0xc724f0c3350689 0x168432a49e382b6 0x148428345a1890a 0xa41d0803e93cb)))) (q (q (q (w 0x130a0fec1fd0053 0xcac3dd49e788d2 0x275c32b49e98f46 0x10cc21686f08caf) (w 0xec4098848893af 0x1a1434c865893d7 0xb1418d4685890a 0x22540bf49ed857e)) (q (w 0x27c6097817c93df 0x99a4f9c4a30911 0x16420149a19342 0x23e426149f580c2) (w 0x19a24fcc48713ef 0xa7c2ad46699386 0x14fc0f683489387 0x1a4c30b878704f6))) (q (q (w 0x6b4226890293f7 0x1d343c489fb0986 0x107420c86630f2a 0x240e358879f0b06) (w 0xcbc2c582b30689 0x131448186b10c2e 0x162e33187870f3e 0x240e263893307e9)) (q (w 0x25ca4fdc4130a79 0x199426149fd844e 0xb92359c6b30d6a 0x14f24ffc1cf05f6) (w 0xd9a500c4c30cd2 0x159c2ac462f8c5e 0xb7a502c4d31407 0x4a41824a078aa6))))))) (q (q (q (q (q (q (w 0x282647885888253 0x232a505c0770301 0x3c1144a0d844e 0x183c2c44a0f854a) (w 0x284e447817c9423 0x2856201802f07fd 0x131250bc32d0619 0xcc1724a198826)) (q (w 0x104c2a04a1b806a 0x7445068a0e943b 0x140427884f3006a 0x157c28e82bf0382) (w 0xf8c29884d30ab2 0x1e5c3a78a0506ea 0x28441854a0f8f16 0x23e42624a118656))) (q (q (w 0x288646f8588943f 0x1a5c34c8667098d 0x5f2511c53d0d2f 0x1ab43124a25820e) (w 0xb82312c3670cde 0x15d421e866f81b6 0x1472513c45b0aaa 0x14dc2d08249075a)) (q (w 0x10f43c283710656 0x289c2ad80e1053e 0x1e5c24184a30f0e 0x1e0c215851f0f16) (w 0xb9a513c78f0ade 0x76c14f84f70066 0x126402f80190452 0xf8c1f585310a3a)))) (q (q (q (w 0x134c21b843b06ea 0x1e44513879e9453 0x1e3c2b787831452 0x283c3c587970e9e) (w 0x13ca3a7c79309a6 0x156a507c50103a2 0xd9a513c5690532 0x27dc24246298c52)) (q (w 0x13cc01a838893ef 0x28ae27c8a2989e2 0xc42516c38709ed 0xa642ae4a2f827e) (w 0x18b41b34a318ad2 0x28ce26585588c5b 0x131251ac59b068d 0x28de1fb89339266))) (q (q (w 0xd9a51cc41500fa 0x249c26346498c92 0x196e335865a9477 0x131251ec15f0935) (w 0x21f432a4a3f893a 0x118a43ec3450cab 0x70c16f40ed81da 0x2906289840688c7)) (q (w 0x15643c585731451 0x291630785869487 0x28141ba83bd1485 0x134c28a878b0f2e) (w 0x1f40bf4a058e9e 0x291e17783489487 0x2926170803105bd 0x772153c1a5054d))))) (q (q (q (q (w 0xd6421e41dd8342 0x13560d384d4887b 0x8a21c4c3550711 0x68c11542298346) (w 0x8be0d1822e8457 0xf32116c1a30459 0xd6421f43cd86ae 0x11061ac8440887f)) (q (w 0x8c2152c1a50549 0xd5c1e842318346 0xf3e1ab83ce87a3 0x14ca29bc4e50a6d) (w 0x139429a453389ca 0x233e0d288ce8a6b 0x25f24d5c0a11355 0xd544e0497d8346))) (q (q (w 0x84e0cd82129383 0xee21bfc34d06fd 0xd3c1db43b9869e 0xed61a783b4876f) (w 0x13f210ac19b0429 0x137c2b244fd89b6 0xa4e0ce82928acb 0x10d2296c4dd0a59)) (q (w 0x66c108443586a2 0x71e0cc81c68423 0x133a1bec34d06f9 0x67c26644cf833e) (w 0x67e0cf84d0899b 0x27fa143c09f050d 0x6742ff44d18222 0x17fe0cd8976833b)))) (q (q (q (w 0xb5a4bbc35113ad 0x165400242d78362 0x165e2cb80048b2b 0x122c8c5910009) (w 0x175c0d640058b26 0x175e2ec81ac8b27 0x6b22ecc5db0359 0x177c0d645db8bba)) (q (w 0x17763138366835b 0x15c21b3c62b06cd 0x1aa42b845df8d4a 0x171635a85c48ae3) (w 0x16ca2dfc6ab0b7d 0x19ac2e345b38d32 0x16de31185b68b8f 0x17222e0c6230b81))) (q (q (w 0x1ab431845c98c46 0x178e35685e28c47 0x19c22f5c6ad0bd5 0x1abc2f646278d5e) (w 0x18ae35786388bdb 0x175a2c8c6af0b21 0x1abc2ee45d78d5e 0x169e35385a68bbb)) (q (w 0x18a22ecc6a70bb1 0x1a4400246298d4e 0x176e34885da800b 0x16b21b3c69106cd) (w 0x19842d845ad8cc2 0x18c633086348b63 0x18b22cac6610b29 0x18542d7462d8cc2)))))) (q (q (q (q (q (w 0x16f630a85bc8b5f 0x17ca2f4c6150bd1 0x18542cb45f38c2a 0x6860d080188b2f) (w 0x620d9c1b30031 0x68c00c41a7834e 0x6960d280188347 0x620d8c1b10031)) (q (w 0x1dc400c46158ebe 0x18e639580188c6b 0x62330c77d0031 0x1c2400c466b8ef2) (w 0x1a463ba80188ce3 0x70200cc6c30031 0x440e0400b8016 0x5600a81c08023))) (q (q (w 0x133a0e0c7610381 0xd4c26644cf86a6 0x67e1a9819e899b 0x1332267c4d9099d) (w 0x13640cf44cd89b2 0x135627084d4833f 0x18520d3c35b034d 0x1ffc31a44d98696)) (q (w 0x70640081c08c2b 0x198231ac7370c71 0x20243354639901a 0x19ae38a86708cc3) (w 0x62338c8050d21 0x76c15240198d9a 0x1a66070843c8d23 0x285a352c9350c81)))) (q (q (q (w 0xb6446746a7826a 0xc3430785848d53 0x4400581a48d57 0x1abe19483448d5b) (w 0x8b235ac05f0459 0x1b0e190831d048a 0x1502366c00f01be 0x1cae1a387098b36)) (q (w 0x1d7e14985950c05 0x27123b0c1c305c9 0x116c2af477188b2 0x24e40bf47758ab6) (w 0x1cb23bec3fb0ef3 0x195c24547ff82fe 0x41408085969003 0xccc2cc48058302))) (q (q (w 0x162447f8488919f 0x23fe19684ab026a 0xdee1bd83790de1 0x271608a8113034d) (w 0x28ca4ebc32b1469 0x26644f249ff8856 0x28ce4ab8540942f 0x28aa525c4cb0a0d)) (q (w 0x1a4c4f2853d0996 0x148432089310d02 0x293606d843c9457 0x8b2527c4cb13c9) (w 0x10ac2ae422d80b6 0x1de63bc83f694a3 0x105c3bc4a5380fa 0x44c1704a5580fa))))) (q (q (q (q (w 0x13ac16f4a578542 0x142402983b494b3 0xcac0a8878494b7 0x29764f083450e16) (w 0x1e3a352c6a50909 0x121a52fc79d0ad6 0x21e41a246578cae 0x18fc1fa4a6182fa)) (q (w 0x92429b4a638a7a 0x1454533c51d14cb 0x29ae01681a094d3 0x19ea45dc28b1175) (w 0x18b43464a6d8c5a 0xf1424c452d8a5a 0x29c606b860494df 0x29ce29585291135))) (q (q (w 0x126253ac5210a79 0x29e61d68a77825a 0xd22534c3c514d1 0x12ac24346218c42) (w 0x192421a4a7b8262 0x96012837e886b 0x10ac28a83ad0909 0x921bfca0509a6)) (q (w 0x17741fb83f50c66 0x192629085828c67 0x961fb802507e9 0x29f634388e70985) (w 0x1e2c1ba84371409 0x1341dc4a7f8f2e 0x131a026c3f907ea 0x166433e4a818826)))) (q (q (q (w 0x29fe1e08a7e8cfb 0x14da359c6b30b0d 0x14743a7824906d6 0x13da541c4d31152) (w 0x2a1630281db070a 0x13ca543c4d30542 0x23ca1cfc4f7073e 0x54418e4a898652)) (q (w 0x2a3625a84c29517 0x21c2477c8ef02f9 0xc7a499c3ad1266 0x2a461138a8f829a) (w 0x2a4e24c80df087d 0x35c54ac0dd05c1 0x15740968908952f 0x3c21e4a99892e))) (q (q (w 0x3843664a9b879a 0x2a7619185868d9b 0x147428a821d0a6d 0x2a8614f82de953f) (w 0xdd232bc65702f9 0x299225dc4bb0972 0x299628a851d07d6 0x1502536ca6d09f9)) (q (w 0xcb45104aa38c7e 0xd40ee4a21896a 0x13c2552c4f309e2 0x11d42604aa789fe) (w 0xe745144aa9895a 0x2a4c2494aab89e2 0x2dc08e81809527 0x2abe1958344955b)))))))) (q (q (q (q (q (q (q (w 0x15041ca81eb14d9 0x52c24b4ab18a7a 0x2ad619583469567 0x84255bc5950bcd) (w 0xb9a108c5930bd6 0x23ec2434ab9853a 0x275e4eb85429577 0x287a55ec32b11e5)) (q (w 0x1e6c3a7837f0826 0x297c3cf84a309fe 0x1d3e4b4858686ff 0x25a614f821d0635) (w 0x222c54183771265 0x128c1bf879b0826 0x2a0a1bfc79f14be 0x157a499c4ff14fe))) (q (q (w 0x18145438a1f8876 0x28a40ed8a830796 0x15bc3c184d309e6 0xdfc3c889330f1e) (w 0x297c3c983f10f16 0x104c2908a0086ff 0x21f6195887c9267 0x23dc438846b0909)) (q (w 0x104c26086631262 0x1194352887088d7 0x1e3c3cd846b08ce 0x1e641d8879f0946) (w 0x13f2235c37f0f26 0x1a7c33c856506ca 0x1a9611c85db0bae 0x160c2c481eb056e)))) (q (q (q (w 0x19944ab891b0a82 0x148449984c10cce 0x2a2a499c5450826 0xcac4a48785053e) (w 0x1e7c499879a9293 0x297c3cc874d0f2a 0x28063c9837f08e6 0xde4312c625099d)) (q (w 0xde62908a6313ca 0x104c23984f91445 0xdfc3cc85210f26 0x4440ed82e494c7) (w 0x131c473868694ff 0x2afe1d689e51517 0x11cc3cc87930926 0x53c55f84989583))) (q (q (w 0x155c16f81db0c0a 0x2aac2658ac10876 0x1e2c2098a630afa 0x1e0c239879907e2) (w 0x12d4385878f0ade 0x11ac3c88a01093a 0x1e6c52f879306fe 0xf9c1ba457d8f3e)) (q (w 0x124c24e85889403 0x27943c283ad0656 0x15642ae84cb053e 0x1af452f85730f0e) (w 0x14f434a891b0d26 0x13e43cd85210826 0x2aae23c84c694c7 0x156a55fc2ff0dce))))) (q (q (q (q (w 0x127453b4a5994b2 0x1e141958589061a 0x1e1c52c828b053e 0xde41d68abf0ae6) (w 0x298c21b837507a6 0x1af4473891b1552 0x1a4c34d86950b3e 0x104c290853d0d3a)) (q (w 0x1e2c27c84ff0f36 0x15143c487950f2e 0xa7c18e437994be 0xc8c195878514b3) (w 0x19b4442834514ba 0x297c1748abf0f0e 0xb840ed8a7094bb 0x28a41bb855309ea))) (q (q (w 0xf0c1b58a2b10e2 0x124c4ef8497075a 0x104c3cc83f10f16 0xebe1d78ab09457) (w 0x119c498895710e2 0x24cc35886b708ea 0x1e54515849d0b06 0x15bc3c1874d0f12)) (q (w 0x1e6429084130f1e 0x2aa41d749338ac2 0x255c473887108e2 0x1adc35c89310c96) (w 0xebe29084130d62 0xc8c19589230f09 0x3c430283af0b0a 0x13c41708377070a)))) (q (q (q (w 0x10ec2a885551452 0x15843c389330856 0x104c2908a5d0afe 0xfc43c487950f16) (w 0x1e3c2b7878306f2 0x1e6c3cc879f14be 0xdfc23587910afa 0x104c53a43798f26)) (q (w 0x15a414d855c86ff 0x11ae1978344875f 0x15f62ac86990ab5 0x1ffa34cc64707f1) (w 0xdd23ffc0771356 0x9241144933877a 0x25c04886049357 0x247c31b83b69457))) (q (q (w 0x13e453a879a94bb 0x29c6174857e94c7 0x150253bc2c50639 0x12ec24c4aa98cd2) (w 0x2afe02d84029563 0x1662560c3c90a3a 0x602561c27704f6 0xaac0ce4ac5820e)) (q (w 0x2814543855e958f 0xf243c884850856 0x134c54183ad078a 0x1e3c543c56f0f06) (w 0x23dc52f83790f1a 0x10e41ba4ac98cc6 0xe043028a051597 0x2b363cb878b070e)))))) (q (q (q (q (q (w 0x2b263c98ac90985 0x27fe4f289ff0909 0x14f42a081eb0d49 0x242c3c241eb856e) (w 0x156c46180db09de 0x26c150872d0aba 0xffc20180771456 0x1e1a352c9ff075a)) (q (w 0x1b1435287911292 0x7ac3c18409083e 0x1d343ca878f0ade 0x17542a283790f1a) (w 0x198c35e88f70cda 0x160c2b0866712ae 0x199448d85890646 0x1a963cf87990a42))) (q (q (w 0x1a8631686a10ac9 0x1e4c56486a50985 0x2a0a352c79b14be 0x10643504785878a) (w 0x16242c181eb056e 0x1e5454387990a42 0xde43c6874d0f12 0x23dc3cf879b0a8a)) (q (w 0x246c33389570cc6 0x1e3c23b84750cca 0x15bc0ed878283d7 0x28141ba84390c0a) (w 0x2b3444584f709fe 0x134c54183bd0792 0x27923a6c7970f16 0x229c51546858d0a)))) (q (q (q (w 0x133c34283ad0806 0x1064362862d0ce6 0x1e542628409083e 0x1a1617f85450f12) (w 0x1adc2c583330b11 0x1e1c3cf89990d7a 0x162c52d89e48b17 0x247c3398637099e)) (q (w 0x1a1426284190c5a 0x1e542b784650f06 0x11d423b85450f12 0x1e343c784790dce) (w 0x1e643cf852106f2 0x7ac3c7879b0e9a 0x1a820f5c3790f1a 0x100a15bc2b7089a))) (q (q (w 0xadc2c1458b8792 0x7ac3c942b78b12 0x2a720f5c6a514be 0xcac2c346378ac2) (w 0x1a9615183208d0b 0x15721f0c3e11379 0x282a31bc31d0c6e 0x141a362c4070baa)) (q (w 0xe1c20343b5876a 0x83e107850c8a0f 0x297c1bc87850f19 0x7ac3cf84a30f22) (w 0x2a141ba46e78f26 0x271c1e383bb0876 0x1e5c3c58499092e 0x1e160ed8a2c8e9b))))) (q (q (q (q (w 0x1d340a7814b0c0a 0xe0c0ed84f48e9b 0x10ec1ba860509fe 0x125c1e383bb086e) (w 0xe0e3cb878b0932 0x239c3ff896b098d 0x1e3434486870baa 0x22543ff478b86f2)) (q (w 0xeb450a84070812 0x18141c3878b13ca 0xe0c096814f0296 0x15bc3c1874d0996) (w 0x1e4425a870b093a 0x1e4c0f5879f0946 0x1e3c52f83790f1a 0x1b9e37387990f36))) (q (q (w 0x13d23c5c43b1565 0x1e5e0ed8795870e 0x13d42e8895714c5 0x1cb41c381db02fa) (w 0x53c0a387990c0a 0x1d341c184d3025a 0x1e2c2b784690f06 0x1b9c25f83790f1a)) (q (w 0x1e443858a5f0f1e 0x1e4c3cf84a3096a 0x2a9a0f5c1eb093a 0x19a42a143798702) (w 0x181620f88bf0707 0xc3a373c8cb0639 0xa2c16f470b91f6 0x107c55488be8e9b)))) (q (q (q (w 0x1ace25a86b28f1b 0x121a3c8c383098d 0x36c0d04793826a 0x76413247998062) (w 0x131425a87ba8f37 0x187c473841f0f3f 0x6343db86c70f5e 0x9943c147ff868e)) (q (w 0x13d247dc26904e2 0x1ee24a4c54309f2 0x104c3db496b926e 0x26f618f87a09333) (w 0x128c3dd49ff8646 0x1e0c4728262940b 0x23ca472c26904e2 0xc7c1918a0b940a))) (q (q (w 0x297e2518abc94b7 0x1c342908a910f69 0x150419183350f42 0x1eec1388347156a) (w 0x221420184090f6e 0x298e33389570cda 0x296c3d089e91415 0x23943db4a0b8f5a)) (q (w 0x18c03083c71416 0x28843864a0b8ea6 0x1e843da818b0a42 0x9f44a982250d8e) (w 0x296e3a9826911ca 0x55c541c221063d 0xd1c55a83230f42 0x1eec442878314b6))))))) (q (q (q (q (q (q (w 0x131c3368a630f6e 0x28450584030812 0x89c3da4a0b8ea6 0x1e842908157063e) (w 0x150419189e90f76 0x12742c349e9868e 0x67424c854b0f76 0xbc409a81330f5a)) (q (w 0xca41a2830f0616 0x6343d0870d0dd2 0x1e0c36382210316 0x9ec101805f00c6) (w 0x2394138827d04ee 0x167c4ab891b13d2 0x19b43338665110a 0x1d4c3d88413098e))) (q (q (w 0x1edc099ca0b0f52 0xac406385ba8a97 0x79c11d811f089e 0xd1c0b8816f090e) (w 0x22142e488f7068a 0x31e194866d0cc6 0x27d408fc9990f51 0x152c06384c50812)) (q (w 0x1c343d087ad094a 0x4b40a1815702b2 0xac63a987b10ea2 0x1eec15582ad0e9d) (w 0x1eac30084310526 0x3441ea844506ce 0x23dc1868489090e 0xe443d887a50c0e)))) (q (q (q (w 0xf6c22785e081a3 0x5c40b781e70476 0x170c1a283470477 0x1e9409a80d10c2e) (w 0x3461c887b10ea2 0x147c290851b0f69 0xd1c55a89fe86cf 0x1eec1b3870907ab)) (q (w 0x962227c26f0f6e 0x221448883d50406 0x16ee13987b68a97 0x127425184990f59) (w 0xfdc26283ad0bc3 0x1e8c2a586470cda 0x119c26346018f5e 0x191c336870987f2))) (q (q (w 0xcd40a2870c8e9f 0x221455a83470f42 0x18043d189998e9e 0x10542dd87bb0f5e) (w 0x1ea43c186c70f5e 0x1dc05380a50126 0x1ebc20a844e814f 0x2c402e805b00b2)) (q (w 0x2cc12a80a707e2 0x1ba40c4870c8163 0x22fc2628479096a 0x152c33687b7083e) (w 0x1eec3d785bb00ee 0x23dc2328486889f 0x12941a388f30c2e 0x1c343d687a10652))))) (q (q (q (q (w 0x4b40a0815502a6 0x2843a987af089e 0x29c2dd80b10f52 0x1eec2098998814f) (w 0x1eda058c7b70f5e 0x2c6058844f84e2 0xc8c19482031379 0x2214488834704b2)) (q (w 0x1c3423c84c70cda 0x104c0c6818b0dd2 0x1ea405887b704e2 0x29c36380770136) (w 0x12d447940a78f5e 0x22a43da40b1866a 0x9f43c6851f0a42 0x15ac1d687b90f6e))) (q (q (w 0x131c331893107ee 0x18063dd87af082a 0x6241a383350e19 0x11e43a786e9110a) (w 0x1edc3d7841f04fa 0x238c03b86010f76 0x29c3c180990d8e 0x180611187b4814f)) (q (w 0x1e82053c0a70f45 0x238e191832b063a 0xcd425a844f11e5 0x113e0c5870d0f46) (w 0x1312053c0a70f55 0x152e2a5866d0bc2 0xc821d3c3a709e9 0xca41a345e18446)))) (q (q (q (w 0x128c4758ab49333 0x27a6269851c937b 0xeb41d884070f51 0x101c21083d093ff) (w 0x12943d74a5b880a 0x2a16196858894c7 0x1e0c187820304c5 0x167c3db8271150f)) (q (w 0x1e841948269025a 0x29c3d1818b0e1a 0x12d42c44a9d8d8e 0x1ebc3db87bb0a72) (w 0x62c38687a10652 0x2a7435d86c70f46 0x1c343d78aa78f3e 0x2a7433686c70316))) (q (q (w 0x264c3c14aa982b6 0x9a452d87b704e2 0x23ee47d87b69327 0x29c3d18993006a) (w 0x29c47d4993800e 0x27fc24448fb8f46 0x198c11188f70f6a 0x104c3c1879f04c6)) (q (w 0x1ea401a87b704e2 0x1c00481651326 0x298c13487a3025a 0x1eb447d818b0e1a) (w 0x1b1c05387af1552 0x2a743368aa69327 0x1ebc4c982b102a6 0x1b1c0c5870d0f46)))))) (q (q (q (q (q (w 0x27fe23c87aa9327 0x1eb43d08a631512 0x1e8c3d7815502a6 0x62c386818d0dd2) (w 0x1ba252dc9930d8e 0x1ebc0c689ff93fe 0x18041b34a9d8d8e 0x16241b3c7830a42)) (q (w 0x1edc3dd8335089e 0x23dc48d8489075a 0x2a7426186630cca 0x4b42418a6302ca) (w 0xac4003818b0e1a 0x1b1c3d787a314b6 0x10244b0811e82cb 0xd1c30f88e70f3e))) (q (q (w 0x1eb40ad87a10652 0x264c0c5870d02ca 0x1ebc3d18a5b0562 0x2a1a0b2c0a70d8e) (w 0x19b413485bb0b3e 0x113e19484c31512 0x113c06880c70989 0x1eb43d08a630652)) (q (w 0x5040aa81530e1a 0x4b405387b10ea2 0x107c3db40c782ca 0x25da227c4c501a3) (w 0x121c0b880470a52 0x246c19a89f30b12 0x198c33285c911ee 0x1ec43a8844f0cda)))) (q (q (q (w 0x5143d040478036 0x9f402389bd0e1a 0x1eac23b87bb0f6e 0xac40b2812d01a2) (w 0xab40ce4047818e 0x161c186827504f2 0x10c43dd832b157a 0x5143d089f90866)) (q (w 0x167c0b2812d0f62 0x130c332891b0cda 0x16e407240d1808e 0x10b435982b90b1a) (w 0x1a40b789f90866 0x130c33685c902e2 0x65c08d87bb066a 0x1e943d580d10e1a))) (q (q (w 0x594059812d0ea2 0x11c06382b10036 0x9f43db4047940a 0x1c340cb83290ffe) (w 0x1eb40ad81470f42 0x1e8c0b280b3008e 0x282455a40478f5e 0x1e0c2dd89b280d3)) (q (w 0xc7c11382210f6a 0xcc0188948818f 0x255c20f87a304fa 0x1ba423c88bf0cce) (w 0x11c0c387ab021a 0x47a068c7b7014e 0x61c0198409080a 0x1672072c0a7008e))))) (q (q (q (q (w 0x23ec3d184b5066a 0x1b1c0c5870d0062 0x11c0c380e501a2 0x3463d787bb014e) (w 0x153420e84190869 0x26cc2228465019e 0x255c4f9848513ca 0x185c30e88f70d7a)) (q (w 0x1eec47283d50946 0xf1c50587ad0f6e 0x1ec43d2800f00c6 0x1ebc06887a3008e) (w 0x23043d640e5875a 0x36c3d7849d0946 0x4360538047030e 0x1ee43db8a4f0abd))) (q (q (w 0x130c33186bd0ad6 0x11e406c80db021a 0x42437487af0f56 0x1eec0538047030e) (w 0xeb406880e50ea6 0x25aa072c0a70806 0x36c06c87ab0ad6 0x1ed42c587530237)) (q (w 0x29c023818701ca 0x1a143d040e581a2 0x11c2ae86370ac2 0x11c47141658f46) (w 0x15ac3dc419d8f46 0x19943d5891b02ca 0x131c06d80d9021a 0x29c02381871416)))) (q (q (q (w 0x10243d780d10f46 0x4244ff416581ca 0x9f425a88ec84eb 0x6340c486c70e1a) (w 0xbc4539858884f3 0x246c1a2834703ce 0x13143368665110a 0x1ba43d887510f4a)) (q (w 0xac63d187af04f2 0x1274251885d0f59 0xac215cc7af008e 0x9e4374847d08f6) (w 0x9e63d187af0f6e 0x1e840c580c70d8d 0xc8c19a832b0e1a 0x1314333895704f2))) (q (q (w 0x1edc13a87530572 0x29c023818702ca 0x10243d780d10f46 0x61a063c7bb01ca) (w 0x39605380470236 0x67407289b10f69 0x130c332891b01b2 0x61c13a87bb021a)) (q (w 0x1edc3d780a7008e 0x3962cd89b2814f 0x9f43da810d868e 0x62c24c86c70796) (w 0x12d4251870d0f5a 0x4cc3a98279093a 0x3443d18047014e 0x31c3d487b70826))))))))) (q (q (q (q (q (q (q (q (w 0x152a08dc7bb0f5e 0x10543c185bb00fe 0xc7c36380630442 0xcac38687a10316) (w 0x46c19187bb066a 0x31c3d480a70ea6 0x11c3d180d10f5e 0x4dc09d8596808f)) (q (w 0xd141598586814f 0x9b42c940c7865e 0x260455a40d184d6 0x274131411b8656) (w 0x4e409e85948267 0x6762528a8882cb 0x9d619282f10689 0x9e6135826d0359))) (q (q (w 0xc82158c323068d 0xf5618f82b9857a 0x1ecc00a80110ea5 0x113e25289f8885b) (w 0x992216c00b0859 0x88c18f454b812a 0x167613789bc8a9b 0x10f22dcc0a3080d)) (q (w 0x25f413345bb88ae 0x37c24945c984ca 0x23742c246018932 0x115c5264637898e) (w 0x1a161ef83d088af 0x1ace28b83e30799 0xc72216c7b30859 0x134c53347838546)))) (q (q (q (w 0x232c50f479f9152 0x156a3ffc7a70ea6 0x982460c29b0ad2 0x37418d48e3839a) (w 0xe041ba48e5863e 0x258c30789b091f7 0x17f412d4949865a 0x26cc10588b08bfb)) (q (w 0x25ae4c083469163 0x25f612582bd067d 0x28024c0c0d90349 0x264e24d849908b2) (w 0x157c2ac82bf0549 0x1a163428404857f 0x25d24ffc05f0b91 0x39455a4a01846a))) (q (q (w 0x75c17240e584fa 0x12561f384949413 0x282e0d181a104cd 0x13c427b81f703b9) (w 0x2936138884883bb 0x26ae28e89ab0a29 0x101c201839b1325 0x26cc33484c88737)) (q (w 0x293e1f384288993 0x95a523c271148d 0xefc20145f58bea 0x298e03f825a94b7) (w 0x13da533c24f0a6d 0x25ea543c02d005e 0x44c4704a898646 0x116424c4a9d822a))))) (q (q (q (q (w 0x61a51eca3d087e 0x80c4cb4a9d953a 0xc2c0e1874c932f 0x2a9e488859f04ae) (w 0xb9416f81151301 0x2ace22c843e9553 0x126424d83eb12fd 0x36c2ae4abd8a36)) (q (w 0x145c1f1851c9593 0x1fc04486c087c7 0x1ce403d86ce959b 0x105c2a14acf959a) (w 0x288e2098a2295a3 0x1c92569c3350e39 0x2b563e88747025e 0x2b5e3d6856f1049))) (q (q (w 0xf3248ac9151065 0x104c1fb43cd80c2 0x147424883cc95b3 0xc7a1e6c31707c6) (w 0x299e1f1851714ce 0xe8e1d183a50afd 0xe963ed80890e65 0x156c2ac83cd14cd)) (q (w 0x147c5518870879b 0x104c28e8517075a 0x4400586389547 0x2c3ab4adb90b2) (w 0xc8256ec7cd0022 0x6841304adf82b6 0x704008800b0346 0x98402c8a6a95c3)))) (q (q (q (w 0x5456e4a6b84c6 0x2b8e0ab831e95bb 0x2b82572c8e514d5 0x2b9418f4ae1802a) (w 0x2b84573c21715cb 0x18d2574c7370e86 0x543a1800b0022 0x543ad4aeb8e86)) (q (w 0x85c110800b15db 0x445764aef8fc6 0x1d6a576c7e30016 0xda578c09f014a) (w 0xe7c1c44af3870e 0xea41d084f495eb 0x2bde26984f68753 0xc6a57cc4d309e5))) (q (q (w 0x7cc1304afb8582 0xddc27b4afd83f2 0x27fe4ff826695ff 0x1722580c4590879) (w 0xc7a581c2670436 0x2bea582c217133e 0x107c40f4afb8576 0x12943944b07882a)) (q (w 0x24c41fb4b098946 0x166433a84ce9617 0x126c4e783ce961b 0x1c6c25a8840961f) (w 0x13e42794b099612 0x29462b08a509623 0x14224accb0912b1 0x37c2ae4b138996)))))) (q (q (q (q (q (w 0x14843a24b158f06 0x2c66543879a962f 0x18d258dc1cb0a95 0x99258ec095011e) (w 0x2baa58fc02b0062 0x6ec5744b218492 0x2ba6127824d036a 0xf2c591c14f0931)) (q (w 0x128c25a873d0e0a 0x18c28a4b25893a 0x7c01d4b278a2e 0xdac213401f872e) (w 0x16c1174425884a 0x4d455d422f84ca 0x2aee0308160884f 0x1222594c56f0e5d))) (q (q (w 0x54424b4b2b8762 0x71c0d58292965b 0x3342ca85e70c06 0x964185830f0046) (w 0x185c446860704ae 0xc3a149c20b0686 0x223430382590092 0xd0c14986170c07)) (q (w 0x82c30142938416 0x2cbe10585088c07 0x26aa598c4a30e79 0x7440e682a5001e) (w 0x157c2b48a0d15d6 0x2cce26987370ab2 0x37c3c182711511 0x1dc31a89ab0e5a)))) (q (q (q (w 0x100c5608733039a 0x1d1c45484f307d2 0xdd457583bd0a02 0x1d0c39b85670ad2) (w 0xfa45604b3589a6 0x1e7c1e488a909a6 0x156c07086350792 0xe041c384d3166a)) (q (w 0xef45654b358406 0x92410f88a90c6a 0xe1c3a18737166a 0x10e431a4acb8702) (w 0x14741f183c906ea 0x134c3a187371596 0x13ca565c381070e 0x2ccc5758b358a02))) (q (q (w 0xf8c1de88a90a62 0x15642b3856906ea 0x134c3a187371596 0x5da298c381070e) (w 0x5dc3824acb8646 0x14dc47f8251049e 0x10f247fc74b0a3e 0xdd41e083890012)) (q (w 0x10ec1e586349667 0x9c45514a9b9536 0x2fa551c73f0e66 0x97412b8acf04d2) (w 0xfe420b8746959f 0x2b3605f86c1159a 0xdac1c28a9b0f3d 0x2c8259bc5670a62))))) (q (q (q (q (w 0x28a41f188a90a02 0x1cdc59b83751666 0x159c29884d30e86 0x28341144b218ad2) (w 0x14042798035039a 0x2cce269873715d6 0x2a9401a82a10c69 0xb941524b3789e6)) (q (w 0x15dc1c480090066 0x87410d8b3709da 0xdd41f18b33036a 0x159c29887430e6e) (w 0x13b6269855f0ad2 0x1cec31a82a11651 0x2c842af84ed070a 0xa6459444ed89a6))) (q (q (w 0xb92590c4d30ab6 0x3841528b298af6 0x134c51485590ab6 0x2ccc10e83cc9667) (w 0x28a42808b2115d6 0x18d41c280350066 0x15642ad80e10e76 0x14c4269873709da)) (q (w 0x98c551872c879b 0x9344c6873906ee 0xf3410f87470a2e 0x1cc2276c53109a6) (w 0x2c941018a0d1422 0x1cfc399851f07c6 0xa2c2768b270a6e 0x1c3a584d30e6e)))) (q (q (q (w 0x191456744ed879a 0x1cb40f881f5159a 0x89402a8aeb12ba 0x70c39c82030492) (w 0x14741f18a9a83eb 0x157c1e680070a62 0x1cb626984ed0eea 0x2634298837703e9)) (q (w 0x140427980631152 0xf34396821f15d6 0x134c276855b0ad2 0x7745138aea83eb) (w 0x7dc0038225043e 0x7d444584d309ee 0x3840ec8634843f 0x23042ac855b0452))) (q (q (w 0x92457583cd8ad2 0x222c26984f703ee 0xf32276c21f03ea 0x7d426984f70376) (w 0xb840ee43cd843e 0x155421e80090aee 0xf34575821b08b6 0x13dc3cc888b03ee)) (q (w 0x1cdc10f84d303ea 0x15de34886348a63 0xf04298469181c2 0x156c3ba84ff06ea) (w 0x87c3a187370d22 0x2bac10e84ed1152 0x134c27b81f7079a 0x772276c1f51116))))))) (q (q (q (q (q (q (w 0x13dc2bb80090542 0x774276855e83bb 0x2bac10e821f0436 0x134c27b81f7079a) (w 0xa9210fc1f51116 0xf360dd81d715d2 0x1cc40ee806111fd 0x117439e890f053e)) (q (w 0x1dd42ac83cd086e 0x13fc1ba85670ee2 0x1d0c39b85370376 0x145c0fa84f71116) (w 0x87c28e83ad07c6 0x13fc1ba41dd89a6 0x3842ac8567079b 0x7d444587430e6e))) (q (q (w 0x774269821f07c6 0x7743ba83cc83bb 0x7d4445821f07c6 0x7763a1873709a6) (w 0x100a0b3c06102cd 0x2544c041f5878a 0x87e13282e505be 0xf360aa81590341)) (q (w 0x204a276c3b110c5 0x1bf2298c6f308f2 0x212a2bbc84708f2 0x982348c70108f2) (w 0x364153472d80b6 0x9923a1c2e505be 0x7743a4472d8e5a 0x7ec0fb826491ff)))) (q (q (q (w 0xc7c110898083ef 0x125c4ac495d863a 0xc0e34a11893a 0x19dc33c85e30bba) (w 0x2a6e26d81e509fa 0x1ea203ac05700e9 0xca44764aa38112 0x13561ad84d4959b)) (q (w 0x28aa3ccc3590f31 0x78c00f4a2b813a 0xf861ac83e0803f 0x277a356c0150d59) (w 0xd4421a49df920e 0x1a8626f86a0886b 0x264a52ec34f14b9 0x13745394993934e))) (q (q (w 0x1ab60e086ac94e7 0x2b72567c2a31629 0x240b04add8f9a 0xf141cd4ae9800e) (w 0x4c00b875a962b 0x275608989d49643 0x1c644138a211065 0x2cce15e82e0964b)) (q (w 0x26c259bc02b05c9 0xb9a59cc6651236 0x2bc459dc1130542 0x2bb410c81b0967b) (w 0x2c8659082990542 0x29aa59fc5210a11 0x275400a4b4180be 0x1454031822893ab))))) (q (q (q (q (w 0x19f427e4b438a2e 0x2aa40ea81a08cfb 0x1b5420b8816968b 0x2a40518634968f) (w 0x2d2e4c082de9693 0xb7a5a6c29905bd 0xf8c29b4b4f83ae 0x545054b518a2e)) (q (w 0x2bd657a84f696a7 0x126a54ac1131529 0x61a5aac4d50aae 0x14843c64b578226) (w 0x2d6e00688e096b3 0x58a5aec3b10a19 0x1640574b5f81ae 0x1ad635a831c96c3))) (q (q (w 0x2da5b1c1d11541 0x540d348ab9156 0x2d96270800b0022 0x6825b3c2950d59) (w 0x7040088b69802a 0x1b7420b882096d7 0x84611a821096db 0x2dbe22e845b058d)) (q (w 0xd6c1ab8369153d 0x237646e8a18953f 0x165a59ccb391431 0x54424c4b7181ee) (w 0xc7c19d8b6696e7 0x2541334b758642 0x2de614f831a96ef 0xb825bdcb671491)))) (q (q (q (w 0x2df614f8aa10062 0xc40e78b6705c1 0x2dfe33489b2839f 0x2cda5c0c0590c69) (w 0x1644cf4b37805a 0x754133499f8642 0x267e4cf831a9707 0xa7418c80d705c1)) (q (w 0x2e060158b808633 0x2e165a8824d0a2d 0xb7a5c3c2730d81 0x7445b34b89852a) (w 0x45a5c5c2e105ca 0x29442c34b8d8256 0x5745354a51890e 0x1d240ee8744971f))) (q (q (w 0x2bec57e8b649723 0xbe417e8b649727 0x29de53b89c2972b 0x1b9237ec5210df9) (w 0x1b925cbc113022a 0x2c37d8011002a 0x11bc0c046e58df6 0x2e6610b88e48df7)) (q (w 0x2e6e00a800b0345 0x54008800b0ec5 0xa5c16f4b9d9036 0x2e7e097871a852f) (w 0x2e7a4cdc20b1335 0x1fc4104b9f827e 0x41c07c86f49743 0x54005876e9747)))))) (q (q (q (q (q (w 0x4fc3824ba58022 0x4c43874ba7826a 0x1cc407d87c49753 0x3ec3d54bab8dd6) (w 0x2e925d1cba30dd2 0x249412c4ba5908a 0x2b6e00a8ada975b 0x191612c864507ed)) (q (w 0x22425d7c3ad0a15 0xfea448ca190112 0x15d44e143fb8112 0x2ece10182569763) (w 0x16125dac271068d 0x19d42b085990a56 0x67e265819f0ab6 0xc2c186804f0425))) (q (q (w 0xa8456482e08427 0x2b264c08ac8976f 0x13f21f6c3ed0a6d 0x22446c4bb983ca) (w 0x2ef604481809777 0x2efe2b6856f1061 0x21be4d7886f0fcd 0x1572597c521165d)) (q (w 0x1c2c2444bc1853e 0x72e0e582648e17 0x18b25e1c0910805 0xf144124bc5895a) (w 0x233e19788ce978f 0x1f141118b8515c9 0x2f263f983230656 0x87447084d116f5)))) (q (q (q (w 0x25544158517164e 0x2e141278ae489a3 0x2dee111851716a2 0x28ac47089910809) (w 0x2eba4a9c25512a6 0x98c20189918406 0x2b0c3514a2b813a 0x26564ca853e975f)) (q (w 0x204a5e5c2a3143d 0x14f44fd840912a6 0x27ee025821492a7 0x2ad25e6c9f3178d) (w 0xa043b34bcf8c2e 0x1a825e8ca2b04fe 0xd1425884ad0566 0x2f4e29089b10b0a))) (q (q (w 0x2f5625884ad0c5d 0x2f5e40984091455 0x1af44ab837f0a7a 0xdfe29086170c3a) (w 0x12b41598baf0ac9 0x239c48d84c50b0a 0x2ebe29e869b0d2a 0x204c35886bd1455)) (q (w 0x102420e841317a6 0x20a43f88345175e 0x1b441bf85210eca 0x9a4138878f04fa) (w 0x8cc1018b509457 0x2f4e109830b175f 0x96a5ecc3cb0a39 0x2f124fdc25713f6))))) (q (q (q (q (w 0x147c5934bc58962 0x1d9c10d851697b7 0x77c5efc51f17bb 0x15842b4819f0b0a) (w 0x20c42ef855b051a 0x20bc5e9828b0a9e 0x20b426587651052 0x133433a85f30c4e)) (q (w 0x186448d86170c0e 0x2624185419f8f1e 0x181c265854f0a8e 0xa3630c891b0c2e) (w 0xa9410181bb16a1 0x156414580e10616 0x2ecc28b49898ab6 0x1614279851f0386))) (q (q (w 0xb244c485610ae6 0x67c14688310bbe 0x186444686071236 0x189c41684cb0c2e) (w 0xcac55a87c5099a 0x2cd43b3428d8f8a 0x145c4fd821d0386 0x20b4265851f0a56)) (q (w 0xc1c26686750be6 0x10745e24bd3905e 0x4441724be18a82 0x255453f88e097c7) (w 0xbb417987ab0dea 0xccc38c85991522 0xd1c191832f066a 0x1d94414834905d2)))) (q (q (q (w 0xbe414a846297cb 0x16142958bd313f6 0x17cc2b685470f56 0x20bc18384cd0cea) (w 0x132c4168b7b0f1e 0x2f842c44be78fe6 0x2f9c41888c117a6 0x1fc44178b7b0f1e)) (q (w 0x20b426587f31052 0x2e225f0c4cd0ce6 0x13cc3d58bd30af6 0x7940e181c5132a) (w 0x1e3c2cc89fb03c2 0x20bc5bd832f0666 0x223448d895717c2 0x2f9430b86190c3a))) (q (q (w 0x20a4413828d060e 0x20b426587f30eca 0x71626686750be6 0x20bc5bd82710f1d) (w 0x9c4417428d8fe6 0x67e0e2832b033e 0x177c0eb85450e85 0xd1417482eb0f56)) (q (w 0x9c4561878f0552 0x17ce3b28829105e 0xa343e2832b033e 0x133433a8627038a) (w 0x28b20cfc4cb105a 0x1cb447041c583b2 0xa3650481d7163e 0x14fc20e81ed0cf9)))))))) (q (q (q (q (q (q (q (w 0x1d9441483491366 0x2f5c26244cd8a42 0x8c0e34a2d9432 0x18925c4c25704b2) (w 0x12c42568547083a 0x255c4d885851366 0xd1c30c861d1236 0x148441487f117a7)) (q (w 0xe543124bd7833e 0x131c25884ad0a8e 0x239c29d89b10b0a 0x186430f837f1236) (w 0x9a429088290fe2 0x151c1598b0c86ff 0x14f41ca84c68c4b 0x17742f9453d883a))) (q (q (w 0x12c4256853d17aa 0x1af44ab88e7145a 0x161435886b70d72 0x1b441bf83450c4a) (w 0x9a413b827d04f6 0x20a43f8882717ae 0x67c41785210eca 0x15c22f9c7c50656)) (q (w 0x153c16880cd0b2e 0x95c185830f0046 0x22343038603118a 0xcac3b287f1179e) (w 0x1e3c0cf820b04e2 0xb4641787c50be6 0x2f443d588c1177d 0x13e440986d10cbe)))) (q (q (q (w 0x14fc2048413083e 0x187435e89571366 0x209c29084cb0c2e 0xbb44e187aa8a9f) (w 0x15842a386251062 0x151e26587651052 0x54424c8991063d 0x160c24e84a3104a)) (q (w 0x1a5435e891b0a8e 0x17ce1a484cd0d26 0xcd419987190a9e 0x209c5eb8323065e) (w 0xb440cf882f0a42 0x18964aa86f48a9f 0xbac17889530f56 0x2f1433d81ad09fa))) (q (q (w 0x255c4738a2d0a7a 0x1ac435b86b90d7a 0xd1417485470b0a 0x1d9441487f106fe) (w 0x9dc134819f0a42 0x9f4368882704f6 0xdfe41782d10a9e 0x151e5b3857b05bd)) (q (w 0x1eac507865f03ae 0x85c33a84cf0ada 0xc8c1978ae51586 0x20a42a7826906fe) (w 0x132c3f987651056 0x2f4a1bfc2d1105e 0x534470454f8a42 0x95c10188e5063e))))) (q (q (q (q (w 0x204c27881e5070e 0x14f420984f90cfa 0x255c47389b30a7e 0x185c30e861f111a) (w 0x148426587651052 0xcd419987190be6 0x209c2a78323065e 0x67c29088290fe2)) (q (w 0xdfc3c7827105a2 0x14fa0cfc833105e 0xcc27c898117b6 0x13dc27982e505be) (w 0x95c5d789fa85a3 0x67e0cf87dc86ff 0x197c0eb857b05a1 0x2f241a3861d12ae))) (q (q (w 0x1422168c8330fe6 0x260435e80a3131e 0xcc16f869315ea 0x2ca42bd84f70a7e) (w 0x153e32f81d709f2 0x12c425684131351 0x8844cf45f38946 0x20b4290854e8ceb)) (q (w 0x67c3f9883305a2 0x7345ee42d18fba 0x15a42c284f30a3e 0x2efc4c485610ae6) (w 0x185c30c86071236 0x2dec5e487c5068e 0x153e41987ab0fe6 0x26c44d9853d0be5)))) (q (q (q (w 0x255c47380530ae7 0x187c4f285091236 0x2ad435e86190c3a 0x20a43f8832b179e) (w 0x20cc2908827033e 0x255c47385728be7 0x186430e861f1236 0x13ca2b9c521068e)) (q (w 0x265446584f903b2 0x84438c82ed029a 0xcbc19a831f0636 0x14c10185730646) (w 0x20a43f889e50a12 0x9540cf87f30eca 0x8465df87c50a42 0xbac35bc3330cf9))) (q (q (w 0xd1c29e853f05da 0x221447386930692 0x84434486870d7a 0x17cc29087651052) (w 0x209c419854f105a 0x52447042118f56 0xb44108454f863a 0x2f1c40942118fba)) (q (w 0x2a7439d8089027e 0x46c4bd812d00ee 0x33c21a42d18656 0x12142c384490a92) (w 0xf1441284a313e6 0x20a420e84131026 0x246c30b88f7075a 0x70c58844358c32)))))) (q (q (q (q (q (w 0x33c22286f08d73 0x20944f984850092 0x204c2c083c50986 0x150c20e8413086a) (w 0x95c12c80230d72 0x223447b895711ce 0x1fc430b861d0c3e 0x80c29487651052)) (q (w 0x147c28a83ad0a2e 0xb244468b88888b 0x11f423d8a7292a7 0x178c4a986630986) (w 0x134437a82f30b26 0xd1c174832f0b02 0xb443e284450692 0x145c59385150406))) (q (q (w 0x20a43f8851f0a56 0xb46413878f0eca 0x160c22485490d41 0x10d42518485065e) (w 0x7d428e8825075a 0x96c409820300ee 0x102420c841304ae 0x14fc2a0853d0d72)) (q (w 0x23dc48d895711ce 0x186430e861f111a 0x2092268c7f10c2e 0xeb4096815113e6) (w 0x1526413851d14ce 0x7842c985e312a5 0x23dc2a4820304ae 0x1ae63b28829111a)))) (q (q (q (w 0x18b42c1844d0985 0x7b420c81ad178a 0x1ac429e853f0a82 0x1c6435c86630d26) (w 0xcbc19a83330f8a 0x13441a48347156a 0x20a43f8882705a2 0x8443ee878f0eca)) (q (w 0xb34222834885a3 0x147c28b820304ae 0x2d42222c88d104e 0x13cc0da81c31766) (w 0x28d429f44d1954a 0x223422284d109f2 0x11164bc87ab0f1e 0x1524280821d0ecd))) (q (q (w 0x1e3c44688f709a2 0xd4465854e89a3 0x1d9c28084f109e6 0x17dc49a8549043a) (w 0xb342c985eb06fe 0x134430b834905da 0x1c645488bbf1182 0xcac19a83330f8a)) (q (w 0x20a42228323065e 0x20b43c787f30eca 0x54453742cd8f56 0x20b416882cc86ff) (w 0x204a166c2110fba 0x76c1d884f7070e 0x5340a888e1104a 0xcd4472831f0e32))))) (q (q (q (q (w 0x14c10185730646 0x20a43f889e50a12 0x17cc3e28521033e 0xcbc35b42d1904e) (w 0xd1c29f853d03da 0x221447386930692 0xb4434486870d7a 0x14843b28829104e)) (q (w 0x204a168c2cd0fba 0x209454383b10a0e 0x1c640a6815111c2 0xc8c19a88e5063e) (w 0x14c3e282030ae6 0x27945978509075a 0x14840cf88290fe2 0x13341998346888b))) (q (q (w 0x2214349834905d6 0x209c22286890d7a 0x1f7416682d10f56 0x2e22108c2110f1e) (w 0xb462c982cd8bc6 0x5f2108c2111065 0x35c2f0444581e2 0x28c0d3829d1572)) (q (w 0x100a268c8ad0152 0x1b4404e89410a26 0x1c622a4c409083e 0x128c25a882506fe) (w 0x3c4090437f893a 0x7b40f782e701ce 0x11fc145828f0522 0x16f4329821309fa)))) (q (q (q (w 0x2f542ee85f10cf6 0xe5425a84ad178a 0x131c26285290a56 0x16fc19589d70a82) (w 0x239c30e89570c36 0x204a073cab50c3e 0x151a090c4130a92 0x24a449f824d0a02)) (q (w 0x2b641fc83ad06ee 0x22b4130881300ee 0x39c3e2822309a2 0x20c40eb88270242) (w 0x181c41588290fe2 0x134c3c7882d1262 0x134c5df40e7905a 0xf1401288128243))) (q (q (w 0x80c104851b0772 0x247c12b863b0c46 0xe542568a9b0c52 0x1314412851f0a52) (w 0x26f44eb8541098e 0x24c444688290fe2 0x239c30e8957105a 0x964138ab50c3e)) (q (w 0x209417380e10935 0x5fc46180f1025a 0x26c277873b0302 0xffc04881a700ee) (w 0x204c3688a150806 0x1064209841f086a 0xcac55a80250812 0x209c3d580e70b96))))))) (q (q (q (q (q (w 0x27ea012c82d0242 0x12b45e28a9b0be2 0x1314294852b072a 0x239c2a18541098e) (w 0x82630e861f12ae 0x2f54409838d0099 0x131425184b106fe 0x20b441487f1098e)) (q (w 0x410a428f8c7a 0x178c4fd8953038e 0x7b42ec85930bde 0xa3c33389570a86) (w 0xd1c1a4832f0666 0x20a43f8820917ca 0x20b4498888d0eca 0x8263e288270f56))) (q (q (w 0x100c101807712f5 0x106420484350a36 0xa3e41384131026 0xa4628d89970805) (w 0x144c18f812d1799 0xc8c14883b9875a 0x102447b888d051e 0xa3e41384131026)) (q (w 0x158c03b8a9b04b5 0x143c29f85830806 0x246c4ab828f0a3e 0x48444686190c3a) (w 0xdfc20e84190812 0x20c441384131026 0x69c28888e4851f 0x2a441dc8a150522)))) (q (q (q (w 0xd1c19183350e32 0x10242098813051e 0x209c01287c50412 0x1eac07388f7111a) (w 0x20b4269882d0242 0x9610887dd1066 0x1f12073c09712c1 0x1dc28342098be6)) (q (w 0x69c1d8817f1026 0x5140a688250e76 0x239438c812d02a2 0x15cc1918335063e) (w 0x14241018053104e 0x1fc44f28521075a 0x824419819f1052 0x1f742e586bd004a))) (q (q (w 0x160426240258422 0x11ec31240538a82 0x2f94073862f034e 0xd2417488290fe2) (w 0x204c368837f0986 0x1074209841f1522 0x14c38c84090832 0xd1c3e28323066a)) (q (w 0x209c41987ab156a 0x8443ee882d0242 0x9434986630c2e 0xcbc19984cc80a7) (w 0x185c4138833068e 0x1f7401280530d26 0x99404a88e0804b 0xf7429740538e5a))))) (q (q (q (q (w 0x263411282628413 0x2a1c04e83888423 0xa3e132839f09ee 0x15842b48bdf0b09) (w 0x75c3d58bbf1312 0xc1c419828f039a 0x186448d86170c0e 0xc2c5ca874c8523)) (q (w 0x75c13082030436 0x181c14881210f56 0x1e2c38c42918c2e 0x127425184b5104a) (w 0x162429c84c486ff 0x239c358837f0773 0x17bc109860d0c0e 0x2efc16582eb0bb2))) (q (q (w 0x7640eb88e10f56 0x1d944148211051e 0x1b4413d827704d2 0x1e3c413882d04fa) (w 0x846419832b04e2 0x75c14682970e85 0x84409084d30f56 0x9a4148834505d2)) (q (w 0x1e3c416827d0da2 0xcac183802504e2 0xee2108c8330fba 0x186430f891b11ce) (w 0x9840eb87aa8427 0x1f145bd82230242 0x1e3c13487f30422 0x20b43ee802504e2)))) (q (q (q (w 0x84604789508243 0x14e02981d911c1 0x12c4256853d14d9 0x187c109895711ce) (w 0x15b41a28a2b0c3a 0x20cc3d585210656 0x1fc414781d7104e 0x1e3c13d82691052)) (q (w 0x9413e86d104e2 0x18da146c1210fba 0x1a8c1b283950aca 0x2b0c33e853b0523) (w 0x14842b682eb1456 0x75c41388330f56 0x9a43b28829051e 0x9c43c7827b04ee))) (w 0xd04090827d0da2 0x14bc7dd004a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,1188999232510689289),(18,7584006192),(20,109412682498185),(35,12215115830),(38,827043686533867342118183862342),(41,6494042124154632749142),(52,37782916774043986845720624),(58,918845935957803149),(83,123615100291544634567647238),(86,62871780463815627174445190),(88,4612122915974116933661),(99,14020966716625669070901),(104,117269494144196338226946082),(114,37783101309046965024546833),(115,114363102011527),(118,73752592536779443454320793),(134,37783101309046965024555056),(141,4611978784841981575194),(143,927841585306673206),(144,7584170070),(148,833265998702641303),(153,932341891634380945),(178,122407096840658888262115334),(179,8043694749126906568850),(206,29319808829428677921341469),(207,811094),(208,873790146729820294),(209,873792345753075846),(210,873796743799586950),(211,124804368777350),(214,14905419600110310195234),(215,873791246241448070),(216,873793445264703622),(217,873797843311214726),(224,107214464712872),(226,124258706907271),(227,1324087979945549830),(229,792729753027199111),(231,68915671629080378624761991),(238,133606434652190),(245,1425454),(250,1058466322915647630),(251,128104850071694),(254,109413823348873),(256,7416487435123968778406),(260,2515288693821595332952751874785324),(263,13355924648406880313355),(264,842269899086766219),(265,97020909219052509039394865),(266,10994736881380184383498),(271,480376352582730880333418471562),(276,837765199746654346),(277,1053944579064430763),(278,1053937981860438159),(279,70729023428980979902275750),(280,1053944579064422538),(285,25942769225122153660684405521167855167062856146970),(314,1441187618846318617),(316,122105197422654854925770786),(322,11879694480),(323,1058442130840871051),(326,1017875643964547128),(327,1017910284554387601),(328,67793163368514139805346599773651042356),(329,155186539079191546771280519075977541050402),(331,124252397944889),(338,837769598330101906),(339,1089973376486105234),(344,175934544551984),(347,63140865383266934065693321275441217602),(348,851283146058317978),(351,8966135548799832473746),(358,117579178034163979120885800),(360,50180385215554181418736295569766285346),(363,480377561656164984347566645382),(378,247605237042488134778759692312),(396,6936818046012461760659),(435,500184299868538469886584078382),(444,15168299209),(445,16617114724944771795730637837180223498),(446,1468216364308684806),(447,8965779717694052606038),(449,1589832797848731696),(452,113263121064070),(461,68916852324294334302339214),(463,15168250022),(465,134154445988024),(466,927828388952268815),(467,119310502117542),(468,13490241673),(471,133604757168309),(474,7343049349592778218679346689310730),(475,12175328513094859710474),(486,8080547694432385982598),(487,1053955576194228362),(488,1053962173263995018),(490,102816485294234),(496,1026942225236975816),(497,129207784546474),(502,15906209933),(509,12322780866295170981919),(530,14027440272),(531,11621863147636018077725),(534,819754099772031030),(542,119860996235410),(543,133055135768722),(544,133055538421906),(546,157240296464410),(551,3579078226249758515226),(555,119861331779735),(561,101167352135719),(565,1441220604597829685),(586,8080619775119255486618),(603,2028478672963555933725056765018140),(605,8412710713539151020189),(612,309519165923789313520106602544),(615,23757471843),(618,16242262243),(620,80273610948675),(630,1053910488633172043),(638,197919140020264),(652,8670987641972487217325),(662,2271899778577775247328590166507564),(664,927825092632322126),(665,15906717900),(666,15906717868),(667,15906472108),(670,13578388967448719925321),(677,792729752825897095),(678,1058449279075868826),(690,1675403390463148084),(696,224308023181366),(697,170159960976375138586196315947073758691338),(699,1053925882802675799),(702,1099011914909565140),(709,1058460275534053515),(710,14351864145614343323654),(711,936862532081139847),(712,14499438098204019736582),(713,14315123789751604543522),(714,14942159955973048975366),(715,15089733908562725388294),(716,15089887040847405711394),(717,3023169),(718,309514329630138468605683425297),(719,3547451),(720,37782916774058281973399612),(723,3252489),(726,3318029),(727,3350797),(728,3318031),(729,3481873),(730,3514641),(731,3547409),(732,932356186829086859),(733,119861331779730),(735,3449113),(736,3547417),(738,3416349),(739,3514653),(740,8633913992245169733770),(741,3383583),(745,3514655),(746,3547423),(747,14499591230488700059682),(748,14647165183078376472610),(749,14794739135668052885538),(750,14499591248083033849922),(751,215511930159158),(752,1058448728716075162),(753,3186983),(756,3350823),(757,3186987),(758,3219755),(762,1445681871819456550),(764,3481903),(766,34155991687194967395319822),(767,2170465435547780508135207559380998),(768,120960977551507),(769,124825538748690652589318155),(770,4169432588351825117201),(771,3383611),(772,3416379),(775,3121467),(778,80273610948709),(784,4169432579004432842800),(787,3219811),(788,14647165200672710262850),(789,3219787),(790,14942313105852063088706),(791,15052993570294320398402),(792,3318087),(793,55497297277931680011908531937650212930),(794,711649014735487006),(796,1089951383434608754),(799,3023183),(801,3481935),(802,24181431311148993462222862),(804,14020088509751939129436),(805,3383639),(806,3449175),(810,2842945),(811,3394610782210705539094),(813,3514715),(815,127558516924591),(816,80273610948720),(820,3023201),(821,702641815480746012),(823,950360688727310483),(824,1053922586415644778),(826,842270998598623371),(830,31737992437986521172475938),(831,2974017),(832,3416427),(834,70730204160228680669446282),(840,1089954680358510679),(843,202866405605456),(844,1945599024791339022),(848,35365286459720864111280180),(850,1094477525197996179),(851,11585118278274758623261),(852,837771247530205330),(853,37783211994004011390222362),(854,1026919683100868776),(855,1441187618846343197),(857,71032730812578762820239498),(858,70729097265498520043225259),(862,3383659),(865,8633918497494601515146),(866,15975812724019299606550),(870,1053958323832209555),(882,810742502202212376),(883,73449401725068866288173190),(888,2028448957264014187361744988487686),(893,1288077326948753422),(894,8633760842366491402264),(900,106397794988025603334725646),(901,27808651491857247890653210),(917,4169450593402942357552),(918,96768768655499),(929,8929061902373466046630),(935,15938423776683032698894),(937,819735405792378934),(939,837749804301860922),(941,80273610948672),(943,2312358119223893354409706884513798),(944,101167351906343),(945,927821796849270862),(947,98967590600790),(949,981864992377716826),(951,80273610948704),(952,133605831188693),(954,133605831123122),(956,2951834876848101343246),(958,2914918868503522131982),(960,98967590600828),(961,1094478076094660755),(962,124258706972807),(965,1094495670428213395),(966,4169450602750334599185),(968,4169432588351825379376),(969,12765561280206010277917),(970,127557241716871),(971,127557241856135),(972,116009685147786),(973,96768768458887),(975,133606435029194),(1023,601707171482019217629267410998),(1024,1292583126337929242),(1026,1012721393541574235948121702410),(1070,990912328437547147),(1077,783705507583754289),(1078,13429788191944845393964),(1079,95667175694383),(1080,12322934001327489499206),(1081,68916778559838786648817806),(1082,113813011112078),(1083,11142049619144025038865),(1084,2629919),(1085,176473696845846),(1086,1562817794536857656),(1087,157784281153584),(1088,1288079525166702614),(1089,846779546229465235),(1090,3547457),(1091,157784281120816),(1092,837722313356206107),(1093,133606435258566),(1094,3383599),(1095,2892063),(1096,34155733486838173420216342),(1097,3579064711049407283214),(1098,157786428866640),(1099,711647912471961630),(1100,133606032556210),(1101,2028448957264014187371642338213922),(1102,3579064711049407315990),(1103,29319808829436924258410518),(1104,100617260548153),(1105,1508768004556062768),(1106,8412670175645416308881),(1107,1094475876802961555),(1108,133606502392010),(1109,13614057440757258764296),(1110,1058448728514674830),(1111,1094477526137757846),(1112,309519165923712734181814820878),(1113,1441214007528063023),(1114,981870488190722141),(1115,2482463),(1116,702623118883528763),(1117,101167351095319),(1118,133606502391978),(1119,1585329197751664657),(1120,133605830910133),(1121,1288079525166702606),(1122,11142315338119512449038),(1123,747772005199160331514836926478),(1124,127556637810823),(1125,8965991420966902775942),(1126,166578092195854),(1127,123617277192009961460531234),(1128,2629947),(1129,1445688469694595114),(1130,7490080713748104462364),(1131,2398346971951317434382),(1132,1771099121151404851214),(1133,2398346971950243561486),(1134,1715933586945441871),(1135,209463475404880),(1136,80273610948694),(1137,96768768688297),(1138,103366643761299),(1139,3514721),(1140,2892097),(1141,176478126571600),(1142,3579082725450198777904),(1143,3579082725447916797974),(1144,3121473),(1145,3579082729848245289008),(1146,707150362641645626),(1147,3383643),(1148,2892123),(1149,8412670174545703395522),(1150,2580767),(1151,129203220398110),(1152,80273610948732),(1153,3579064711052628934726),(1154,10604142622),(1155,14765744323),(1156,1414228693312036890),(1157,1094477526070509718),(1158,1491008),(1159,12215107614),(1160,3547439),(1161,792729753295634571),(1162,1491068),(1163,100617260753046),(1164,2892119),(1165,3416445),(1166,100617260572822),(1167,14315123807345938333762),(1168,16309330098),(1169,103366643826827),(1170,2892079),(1171,1589814654229069838),(1173,1982528),(1174,12214599767),(1175,100617126535310),(1176,3383631),(1177,71032804572534009650282690),(1178,3416411),(1179,133606435078322),(1180,2744607),(1181,2951834874649078054926),(1182,990912328639307915),(1183,127556637876399),(1184,100617059385486),(1185,936862534228893835),(1186,85766269542459),(1187,8929061886975671803965),(1188,309519165923766777377276010522),(1189,1597606),(1190,2398328957551734079502),(1191,16309330130),(1194,842274297670213779),(1195,3481969),(1196,14631010397),(1197,129206173802669),(1198,58639839069350577686372486),(1199,14295900304),(1200,114363101986951),(1201,94905289007684416478355482),(1202,1441187618644942865),(1203,3023211),(1204,8966176069101918019757),(1205,2398346977998698528794),(1206,102816753819802),(1207,226503757889592),(1208,2398346977999235465242),(1209,1094477526070542490),(1210,2028404384168011861222355525255174),(1211,2028466291749516060052333485178886),(1213,2398346971951317467150),(1214,103915862761628),(1215,121510196510876),(1216,873796744135131270),(1217,2398346977999235399706),(1218,129207784136843),(1219,129207784259693),(1221,1058466322848465038),(1222,129207784038539),(1225,8412701700842472407194),(1228,1441187618846277661),(1229,32644945066126123295170586),(1230,1418692713071067178),(1232,96218677321870),(1233,13355929156954310008879),(1234,1950091627960090666),(1235,14698438810),(1237,8670987639222433071242),(1238,95667175825457),(1239,79169199677487),(1240,14020088508102268911676),(1241,13577366650333239574576),(1242,702630265642000443),(1243,936862535503962271),(1244,99517681959056),(1245,837728358858350635),(1246,37782510941179012280967216),(1247,34156139261147557071765518),(1248,119310837670022),(1249,1099011914909311159),(1250,1022417731398590602),(1251,1094498968963555482),(1252,6715263390866586460175),(1253,18112759891526742782501742838389424141),(1254,3579082729845963309078),(1255,120410617782426),(1256,1288077324264357913),(1257,1094498968359362743),(1258,68915560944106289157628051),(1259,37783101295536166142435376),(1260,14027399334),(1261,134156727967954),(1262,1292566082363932698),(1263,8634067138824709456076),(1264,1441220604597829661),(1265,986391685037965471),(1266,13356005721448725102666),(1267,1585320401323089943),(1268,133606435012778),(1269,104576031414278396255133725),(1270,134702725243050),(1271,3579064711049407315982),(1272,1288061931101593622),(1273,12765709902292852490266),(1274,114363102093451),(1275,3579082731499056414794),(1276,3579082731499056414746),(1277,747805852612901954708832616486),(1278,8966176068551893532811),(1279,8633913992245169840270),(1280,16616688737389691836617105506075492358),(1281,133605831123154),(1282,819708464737247286),(1283,9039999095634050605222),(1284,101167352111254),(1285,7158124910807975280774),(1286,73450914385104509913620614),(1287,15168102569),(1288,115459191160925),(1289,194065882890262),(1290,114363102478471),(1291,15680295474736128606282),(1292,1585329197751697487),(1293,109413756493959),(1294,13577312604388260962352),(1295,1094498968963268755),(1296,4612172460518827057181),(1297,4169450606599229603919),(1298,1288077325875011610),(1299,133605830877365),(1300,1044959372189958338),(1301,20771499908640918286080612539956690993),(1303,11584965138294637936671),(1304,133604757135541),(1305,1914091971287842864),(1307,3579082725451138416654),(1308,3579082724901046706193),(1309,3579064711052628901902),(1310,73148092670419289255329931),(1311,193528878342224),(1312,8670992145571644792974),(1313,1288072926217846801),(1314,1418702609883824188),(1315,11806425149669825175577),(1316,101167352135815),(1317,1630427866926506058),(1318,52780920610863),(1319,121510062260368),(1320,7708172377343631389729685710012442),(1321,2951834876848101343249),(1322,4169319985712931749905),(1323,1094475876803010707),(1324,1094478076094898330),(1325,936862535705018507),(1326,262473514573395310948597170186),(1327,37782510941183410327478320),(1328,2398346976348290105366),(1329,11142189231282564939793),(1330,129207784677578),(1331,1058470169796755610),(1332,1058470171944542412),(1333,7158129430352400441490),(1334,31737992492042912719716392),(1336,134155989614649),(1338,13577366650333239771216),(1339,73450582312183786861117594),(1340,120960976511003),(1341,12765709898993713274909),(1342,199567870754904),(1343,101167351931015),(1344,1585329197751664719),(1345,846779546028163211),(1346,14020088505352482938909),(1347,15167774855),(1348,6973162020229423120398),(1349,199567870722128),(1350,1585335794821431325),(1351,846779545692643467),(1353,1089992070801293514),(1354,828762947421692051),(1355,101167351947411),(1356,777500098112323837167787278395),(1357,3874194599633979097127),(1359,15772180667),(1360,1094477526137757862),(1361,7600878243190485016591),(1362,1044959370579132584),(1363,1072111691360620170398830813226),(1364,7158165463547197513866),(1365,1585320400987488281),(1366,5801442612927300169785577878724622),(1367,1441220604597854264),(1368,68916852301775236653883546),(1369,133055739748498),(1370,1441220604597854256),(1371,10883876259756947619846),(1372,842273746773524627),(1373,7490215850328657715346),(1374,8670956114023967588506),(1375,936862535503929483),(1376,1058470171206344843),(1377,123616834470152191827386402),(1378,1288077325875011598),(1379,282280554205729115229634494482),(1380,73753440987893553203069062),(1381,8117274542246028476477),(1382,29319845686888028321480733),(1383,1099011912359174291),(1384,13577312602188029493265),(1385,702630267789516861),(1386,837756402579406875),(1387,14631223386),(1388,12322934001327489499150),(1389,8929251051358054056050),(1390,837768498281513018),(1391,986391134678106271),(1392,8412526042313250930856),(1393,846779545692659851),(1394,7158183480145401471146),(1395,7158183480145401471149),(1396,837756402579759239),(1397,810742502202261534),(1398,98967590600768),(1399,6899893027719043416128),(1400,788217355763310656),(1401,7637699726526800527495),(1402,124258639724678),(1403,133606434980006),(1404,133606435258534),(1405,102816753819818),(1406,101716571013289),(1407,15167963207),(1408,121510666330258),(1409,6862977020473640075402),(1410,842269349196808334),(1411,113256207884305),(1412,119857237205085),(1413,1860030631871332366),(1415,8634062630277010899082),(1416,15167963241),(1417,1630427866926506026),(1418,71032804604059206437519502),(1419,8633787863964255625246),(1420,124256626532487),(1421,792729753027223687),(1422,6457072074813548388382),(1423,96768768532615),(1424,601694174053664785228046057536),(1425,990912328102027403),(1426,702620921269715003),(1427,129758144512139),(1428,128105386918038),(1429,12765628834750780792858),(1430,990912328639144093),(1431,109412398870107956040917039),(1432,8043492053604476100638),(1433,851281496925184150),(1434,15167987878),(1435,101167351849095),(1436,37783101309056312685486140),(1437,1094475325906346131),(1438,73448995838140904985714752),(1439,13356005721448725102634),(1440,7158129430351393734795),(1441,8707921672960638042284),(1442,58639691477383589835980938),(1443,927820695659610193),(1444,7637740263321761865758),(1445,58639691477378641496719494),(1446,1094475876803190950),(1447,101167352135855),(1448,129207784276138),(1449,4624869764775942602002249773301894),(1450,8634098664021563957402),(1451,824246153319178382),(1452,37783101309056312416796689),(1453,107212182732886),(1454,13355924648408021327914),(1455,8043492070650799120522),(1456,7600770212331275804806),(1457,1094477526137757865),(1458,124806650757288),(1459,8412557571359201657000),(1460,564559297457987292910505246854),(1461,8412526040113757872262),(1462,8929151952371149840465),(1463,7859263338288086687922),(1464,1012654900665982928595003260938),(1465,990912328102273181),(1466,68915671624569631903293594),(1467,788223404419457159),(1468,1094478076094898346),(1470,1094477526137757831),(1471,13023964328121953026096),(1472,5829869268257387700254),(1473,824254950485901447),(1474,129207784317098),(1475,5829819707764255350814),(1476,91284746309640615218200616),(1477,8412557571909225906326),(1478,977367990692626566),(1479,66195846802871445708161179),(1480,86869069873182),(1481,8375664084311025746090),(1482,124806986391724),(1483,6752224486891466080280),(1484,846779546028318867),(1485,68915929865476964667949194),(1486,927840490828922958),(1487,981870484633411611),(1488,8929151935873978343439),(1489,100065758928919),(1490,98967590600800),(1491,711654509138894875),(1492,6862891406993494630427),(1493,837756402310529047),(1494,1589797059895312398),(1496,1094498966815842487),(1498,1441214007528095791),(1499,1099011912090706067),(1500,197919140020263),(1501,2914801762269296582678),(1502,1288072927291629590),(1503,1982519),(1504,1099011913835569335),(1505,936862535503716491),(1506,122408351372412926619615298),(1509,1094498968963342483),(1514,123315045737123898500644930),(1516,1058470171944239243),(1521,828762947891437703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574723,get4 s2574723 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574723 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244a10fc72d043d 0xa5c1464365811e 0x14c1d68b22851b 0x128c1bf89e5104a) (w 0x84c59286bd093a 0x28ac1a2853b0c2e 0x209c41985210656 0x9c43c78269033e)) (q (w 0x1f74012827d0da2 0x140c14684d50a8a 0x75c10f419f8242 0x2b0c148867c8427) (w 0x14ec10987ab05d6 0xba41a085211456 0x15140cf88271066 0x1d94414828d09aa))) (q (q (w 0x9ec13b82690fe6 0x9f436882710f1e 0x48428187dd004a 0x85c06f86a4833f) (w 0x230415187670abe 0x7340eb87ab177e 0x84e108828f00a6 0xcd418e81490e31)) (q (w 0x14ec46f421f8646 0xdfc10f8a2b1362 0xa8c2a288271066 0x84c26a821100a6) (w 0x9c43c7827d0da2 0x140c01282690fba 0x960cf87c50242 0x2bd2029c4a30989)))) (q (q (q (w 0x102450a4121950e 0x84e05485c8833f 0x87e59b81d504c9 0x1432146c3c51429) (w 0x181c35e830f14f2 0xa461e38402851f 0x1632012c025105d 0x73459a413b8276)) (q (w 0x26da151c4d3052f 0x9f456842eb8812 0x157c3ba843c8683 0xee6134826286ff) (w 0x10d648d893514a1 0x1bc2029c41f00a5 0x115406180210722 0x13142c383db0086))) (q (q (w 0x5bc0bf817d0986 0x174c47386b102e2 0xc3430686070b8e 0x10e196812f096a) (w 0x30e09f84a311dd 0xc321edc4a50f25 0xb2c186447f825e 0x293c20142cb868a)) (q (w 0x4dc09d44cd90ea 0x161a268c5930277 0x2042ca45078946 0x384152450f810a) (w 0x14fc1c984fc8a23 0x14be11c823f0a82 0x96229dcba30e75 0x4fc21a4547916e))))) (q (q (q (q (w 0x134c57a45498946 0x18c02e89408a9f 0x263402f839a8ac7 0x24242a445bd8a3a) (w 0x93428d4549827e 0x15cc28545c78486 0x1af410585210c06 0xcac13883470c2e)) (q (w 0x17c6105830a8ae7 0xc3c18580cd158d 0x17de27c865e8be7 0xb7c3968b1f1301) (w 0xc32301c1d71412 0x172c30388811176 0x188e09f83470c2e 0x4ea312c0bd1285))) (q (q (w 0xb0416f4637804e 0x22446142bd857a 0x194e25584348c7b 0x268a351c2a1143d) (w 0x1742e346b78762 0x9bc03f82588d73 0xce419d842c8da3 0x1d361108a8e8deb)) (q (w 0x1d961fc837709e9 0xc741908245067d 0x1e4e20c86a08f1f 0x1eae0c088b704b9) (w 0x5fa409c0a904c9 0x9940f5482590f2 0x130c2368a12904f 0x11a432b482993f2)))) (q (q (q (w 0xfe232bc82908ca 0x198c2ea89310df6 0x119c49d48298cda 0x20a641484c708d2) (w 0x236a415c05502ed 0x2c140f548b780f6 0x237e1118b769177 0x99a484c56b0e4d)) (q (w 0x9bc45b49138152 0x1b3c20986da916f 0x15ac43246cf960e 0x24ee5b18b649253) (w 0x13d24a8c1311399 0x15bc3db49538a02 0x85c13f826292f3 0x263e551872e9313))) (q (q (w 0x3fe5d180ff0dc5 0x9924c8c0fb1779 0x2e6a4cac2810392 0x24ca4cbc1c10022) (w 0x14fa499c51506ae 0x74c1cf499f8b36 0x254625289509347 0xc6a4a7c94f10b1)) (q (w 0x216456d46b58d6a 0x9bc03f897a9353 0x284e51985d0939b 0xb7a50ac2711439) (w 0x1fc3654a1d8342 0x19a450c4a1f8fb6 0xe0c50c4a2b942a 0x2cc43a543838826)))))) (q (q (q (q (q (w 0x1c9419a8866945b 0x286447488b29467 0x23b619a88ec946b 0x12ce25984af0c5d) (w 0x1d0a32bc13f0cad 0xaac1864a4f83a2 0x169e2d385aa8557 0x16ae0e182e905c9)) (q (w 0x13c2528c25b0692 0x1ad2537c35b06aa 0x12943934a738536 0x76c5794a79907e) (w 0xf601e8111012e 0x2a3e1a288b31465 0x195a50ec1a51439 0x1441db4a918946))) (q (q (w 0x182430b82ca876f 0x1212165c5cd0b96 0x42c31a46558caa 0x2a8e0ed81a6953b) (w 0x2b1e40e8521103d 0x19aa56dc8e91431 0x2bce008800b002a 0x1982484c9090e31)) (q (w 0x2c1e008800b002a 0x1ddc42988071135 0x218c251883a9137 0x28be1058a2e961b) (w 0x5fa58fc243132d 0x541bf4b23825e 0x2e1c3a34b258d5a 0x2cd6356837e9663)))) (q (q (q (w 0x2dde3e8820b10bd 0x2696336820b1349 0x2dee3e180890e61 0x26fe101851f137d) (w 0x6825c3cbad098d 0xb8416f8a490216 0x545b28b349493 0x44005876a966b)) (q (w 0x2d7c1704b9b802a 0x2c1e42a8b06975b 0x2e6a5d7c8b50985 0x16dc55648399072) (w 0x62c3654aad8baa 0x27a412488a89737 0x2f1e03d81809767 0x2f2643384b50e49))) (q (q (w 0x20ce38184791065 0x16225e6c5bb1461 0x27425e7c823158e 0x6dc5274bd1825a) (w 0x1f5409f8840949f 0x1b4c09f86c897a7 0x2f5e0c0817d00f6 0x296e1ba842114b5)) (q (w 0x2f6e41084150db9 0x2f763ea820b10c5 0x224e04484131125 0x2c2e33184151615) (w 0x440e0800b16d1 0x2f7e007811696d3 0x18125f0c41f1365 0x220438d460584e6))))) (q (q (q (q (w 0x7ec2794be593e2 0x68c28e4be783a2 0x2336466825897d3 0x2872579c72115e5) (w 0x20ba5f5c357078e 0x1c925f6c6ff08f2 0x20f25f7c6bf083e 0x15dc4164bf19362)) (q (w 0x1bac23c87c497e7 0x28862908a208f8b 0x2fd637084790e31 0x2aa2213c4270d4d) (w 0x1b72353ca1d03b6 0x2840c34aa99742 0xfb25fbc1571743 0x2ac5a443ed84a2))) (q (q (w 0x21be12a886e9693 0x2e5a0c2c1851701 0x9fc1b24b81821e 0x3fe16480fe86cb) (w 0x220a5adc01316b5 0xa5453b488381b2 0x2b260048ac894ef 0x19f2599c2c11665)) (q (w 0x1374296467d89b6 0x82626e82088a5b 0x14ba4d3c9a71561 0x35c0c2452f8352) (w 0x2ac600b8b5a830b 0x20ba564c0171591 0x44c0d149299252 0x9244cb4b5b822a)))) (q (q (q (w 0x113e09a844e8493 0x22c25cbc521108d 0x93c5a848b1882e 0x540d08af497f3) (w 0x560e0800b0022 0x2b925fdc29d0349 0x180a54fc223153e 0x130a5fec1d71296)) (q (w 0x1f44104bff8946 0x22c613988b09803 0x1d1223fc32d08fd 0x8bc13048c7918e) (w 0x300e10b8996845f 0x223e029888f1185 0x1802602c1a316a1 0x53c4d34c07878a))) (q (q (w 0x26604c81969813 0xc8418e82031511 0xc7414e81a29513 0x5343824c0b863e) (w 0x43c54e4c0d82ae 0x17d62fa8346953b 0x26aa607c0910b15 0x112452e4c11878a)) (q (w 0x2f62224c489090e 0x63c37f4bd9844a 0x2afe0318abe9827 0x19ba541ca831815) (w 0xca4187466f81c2 0x1fac25a87109817 0x241e4838be8982b 0x157a5f4c26914d5))))))) (q (q (q (q (q (q (w 0x17c260bc0dd01be 0x7541094c198516 0x99c0fc8c029837 0x5645d04c0384ca) (w 0x3c0af8a3c983b 0xf0e1e18492947b 0x126242ec15910b9 0x162a60fc3c713ea)) (q (w 0xf0c4ef4c218142 0x308e138853e8787 0x14ea51ec3c71479 0x1fc45840ff81fe) (w 0xdc421b89de8a77 0x69c0d88c049163 0x2a4e1e28a92980b 0xd0a1e8c3d1080d))) (q (q (w 0x3943d04c258b36 0x5c15f4c278d8e 0x68a614c35b06b2 0x275c3d04c2b844e) (w 0x1452616c7bb0f6e 0x25040f543e987d2 0x1c344a487b6985f 0x21024a4c7bb0f6a)) (q (w 0x2cae43188231656 0x121c5f8cbf11075 0x2cae48d89351656 0x30c609a832d0e15) (w 0x23e42604c338762 0x1fc58584c48983 0xba455748f9882a 0x185c2e5863c9617)))) (q (q (q (w 0x2344557463d83d6 0x15cc0f548d1861a 0x36606c86a8986b 0x1aa62b088dd0b0d) (w 0x17342a4c6090a91 0x2c5e58b874691bb 0x212261bc08903d5 0x148435b4b97972e)) (q (w 0x2054209883c8d6f 0x30ee1d889e49873 0x1c2a61ec05f1281 0x25ba385c1350652) (w 0x9c41a1496f8652 0x64617f81908687 0x7aa45cc8b90fcd 0x180c0f54c3f927e))) (q (q (w 0x218c4f5874a9883 0x1eda4f5c8230e52 0x2ed2621c6ff05de 0x85c3564c4591e2) (w 0xec451c4c478536 0x1b9e3a686e69473 0xc7618f8c470639 0x68a2a5c1d90a95)) (q (w 0x2de452c805f0292 0x31260a481a6988f 0xc6a4a9c1cd12a5 0x1b9c46581490346) (w 0x6d409446e78e9a 0x1d360a68c488253 0x1d8a5cbcb971099 0x26c2624c14d0292))))) (q (q (q (q (w 0x8840d14c45988a 0x31361a387e09897 0xd14134832315c9 0x9c45bd8258989f) (w 0x1f413e894c98a3 0x313e627834898a7 0x315652c805f16f1 0xb9c174828b12e1)) (q (w 0x2e0a4b8c1d71412 0x98c0f54b838056 0x2e8c07f872e98af 0x2e8e2558c3081ff) (w 0x30c62be85691649 0x2ea60be88811751 0x19f262cc07d0301 0x150c2a08c5b847e))) (q (q (w 0x317e2ea818098bb 0x18ba630c3350b0d 0x1b7223dc47b08fa 0x82c322447d8316) (w 0x9a462046458762 0x3102632c2e918c7 0xd12620c26904e6 0x31961a38bb518ca)) (q (w 0x8fc0f082af05e9 0x14fc12d83470692 0x172c4ab85f90c2e 0x135217ac2710ba2) (w 0x152c1308af50436 0xa043014c6784fe 0x203463389a905fa 0x319e5df87b903ae)))) (q (q (q (w 0x31a613e82e90c41 0x70c3ce8aa90bf9 0x9f463482e51412 0x2db436e8bbf0f72) (w 0x1e74554825a98d3 0x2efc3dc81c303ae 0x2084554876498d7 0x255c1a084f918d6)) (q (w 0x185c30e888d1262 0x1b7413e8b6d1042 0x2db60e185f48683 0x209609788251331) (w 0x1fa24ccc0910809 0x91c05f4c6d84e2 0x21a20fec1fd1352 0x31c64258c6f8946))) (q (q (w 0x150c15781ed18b5 0x255c1a483470a82 0x13143368667110a 0x31043bd87e918e2) (w 0xbfc432841f101a 0x316e4258bbf0f72 0x100c4b083c70c71 0xf740f78a6c98e3)) (q (w 0x15042a180b7098a 0x172c4ab85b30cc6 0x29b620f81810ba2 0x27642148beb0929) (w 0x1ee4638895f087e 0x260402f8c01177e 0x250450482df0222 0x1dc03d81eb03ae)))))) (q (q (q (q (q (w 0x310462d883f14da 0x202c42b880d0dba 0x1ee417f88651096 0x89426a443f977e) (w 0xb7c088898115ea 0x7ac0eb89411412 0x1ee440688210112 0x12d44774495977e)) (q (w 0x4b40a788690e4e 0x212c40688590736 0xf1c63884090e92 0x30060c7872697d7) (w 0x3002620c84b094a 0x212c20488ef0262 0x148419185a098b7 0x2afc1d68861063e))) (q (q (w 0x316c201858b13ea 0x310443486570fa6 0xf431c8beb107e 0x2efc3dc886508ca) (w 0x1a4423a8469087e 0x162e3a4884b08ee 0x16861a38bb518c5 0x2d9c3e98ab510d1)) (q (w 0xb7c134827f0502 0xbfc40681d70c06 0x21645df87b90fd2 0xabc20c8c5c98c7) (w 0xbd445981e51536 0x318c3ce8c6d11b2 0x172c4ab86170b42 0x215c40681810ba2)))) (q (q (q (w 0x1fa417f88650ef6 0xbd65df87b91096 0xbd403b858b0929 0x11e423b8749087e) (w 0xbfc234884b08ea 0x10fe5df87b90d22 0x1a4c26283dd0a81 0x30021eec4190cc6)) (q (w 0x247c1ee85cb13e2 0xbd404280810b1a 0x3043bd880b10ae 0x219463689550fa6) (w 0xbfc0858a090f3a 0xbd64258bbf0f72 0xbd436e807b14d9 0x42c504879d18da))) (q (q (w 0x11a417f8865087e 0x11dc348847908ea 0x2efc3dc880b10ae 0x20c417ac7491096) (w 0x125620f80b6887f 0x180a2c5c93915b1 0x16865df87b9101a 0x27c65df8a090f71)) (q (w 0x2bd44db80bd0511 0x13541218063052e 0x75c04f828704ce 0x27c408981150c72) (w 0xa1e2d08bbf0f72 0x88452786250511 0x2efc3dc89410486 0x227a312c0a30b42))))) (q (q (q (q (w 0x10043e9883f0812 0x13542898b671316 0x2e0c4a984f70486 0xb7c4c08b37070e) (w 0x189441882f503ae 0x2efc3dc880d10b2 0x212c14387490b42 0x275c434462581e2)) (q (w 0x2d9c43287d30826 0x24fc4a9824309f2 0xb7c4c080331706 0x1ee4406885903ae) (w 0x1fa42d08269177e 0x168631288211096 0x23c0c08bdb1129 0x1354112894100ee))) (q (q (w 0x20c417a81d715ea 0x212c3a48bbf0f72 0x3c431285a1000e 0x2efc3dc8a09050e) (w 0xbe404e8c66850f 0x16865df87b9050e 0x197a312c0a31281 0xbe44d4821b09aa)) (q (w 0x15ec5df87b905fa 0x9fc099489f850e 0x14c50c86dd1042 0x168436e41338946) (w 0x20c43488941117e 0x2efc3dc828705fe 0x239c44f88651096 0xba43e98aaf0c3e)))) (q (q (q (w 0x168643482870fd2 0x1b724dbc15116e9 0x218441081f5013a 0x26c450c8409083e) (w 0x1c9c19a84b5098a 0x239c099883f136e 0x313c30c861f1236 0x2194434889f0b42)) (q (w 0xba417c82fd1352 0x212c4068859050e 0x4ce5df87b90fd2 0x1ec143c5470301) (w 0x90c09982828a8f 0x13540198c2a8b43 0xb7c14e8be709ea 0x6dc0fc81fb0e86))) (q (q (w 0x2efc3dc880d0b42 0xba445988648b43 0x26042e582df0c2e 0x1dc02d802b0302) (w 0x1fa45df87b9101a 0x1d0e07881330f3a 0x96444fcc6d10c9 0x1e740c085d10bf2)) (q (w 0x26de10180f10266 0x2fac41f8c4118b5 0x1c0078117157e 0x2d2a4f8c74901e2) (w 0x13d41a4803305d2 0x1e4433684f9110a 0x144c26a4a4f898e 0x7f2536c40109ee)))))))) (q (q (q (q (q (q (q (w 0x42c16f82f905fa 0x29b401981a31302 0x7f65df87b9101a 0x10244328c6d149d) (w 0x20c417a89f103fa 0x1ec04486dd1042 0x20343a48743136e 0x1fa44258bbf0f72)) (q (w 0x7f62d081330f3a 0x784178833105a1 0x31b44598bb504ae 0x215c0c5872710ca) (w 0x1e743f48bbf0ef6 0x28f441f43318266 0xc9c2c887d30866 0xbc45c482d10bca))) (q (q (w 0x1e41a3825703c2 0xcc436e826f12ca 0x2214488864b08e2 0xddc263866d0cc6) (w 0x215c55f84070812 0x212c5df877b1016 0x80c099879d0fd2 0x20c4031805b0082)) (q (w 0x1c9c058886880f3 0x2aa44328c6d0316 0x1e743f4884b00f2 0x20345ad80f10266) (w 0x20c408786910e02 0x1e65df87b903fa 0x21946368413170d 0x4cc3ce884b1042)))) (q (q (q (w 0x9bc36e44338406 0x244412c83310b43 0x1024263866d110a 0x1a4403c8433157e) (w 0x2d6c08788310e02 0x2efc3dc880d03fa 0x4cc3ce87e91096 0x168412b40798406)) (q (w 0x19b444289110662 0x212c55f8409098e 0x80c099879d0fd2 0x4cc44f879c83fb) (w 0x131c20988648663 0xcc412b85fb11ce 0x1c0434881fd1042 0x20345ad810f1062))) (q (q (w 0x80c099879d1096 0x2efc3dc80790386 0x91c441822883fb 0x34e00780d302ee) (w 0x1c9c0698abf0345 0x4b40b68409093a 0x239c0be84c70986 0x17d42fd83230ba6)) (q (w 0x1fa4425880d04ae 0x208441882f50062 0x70c3a487ab0112 0x3c4099879d00f2) (w 0x1e619881fd0406 0xb42069c00717bd 0xd1c15782f3047e 0x7f644289110692))))) (q (q (q (q (w 0x2084638818b14f1 0x1b742048413011a 0x212c45f84c70986 0x22c2d885e68663) (w 0x1e3450a80231712 0x24440fe825704b2 0x22e442834905e6 0xc8c3f48ae3128d)) (q (w 0xe403580b883fb 0x181420f867d06c6 0x16b40fe816908fa 0xbcc0458235035a) (w 0x255c1a48347055e 0x19b433388850b6e 0x1dec42b8c6d0662 0x4cc3ce87e91096))) (q (q (w 0x18e4020870100f2 0x20c43488113022a 0x2efc3dc8749021e 0x33c238403990ca) (w 0x31740d6838f0a1e 0x1e442a081ed047e 0x10bc2384079855e 0x18c4316850f06fa)) (q (w 0x25dc238408b810a 0x10146388377107e 0x6b417987010216 0x1064045867b0a5e) (w 0x2140408079083a 0x5f40c082af00ee 0x192c4ab8349068e 0x198c33388850baa)))) (q (q (q (w 0x1dec40588570cda 0x31b43f48bbf0f72 0x5e417a88931042 0x4cc3ce80f10072) (w 0x33c37841fd9096 0xddc20240cf888e 0x31c441f43319042 0x95a1bec0c10272)) (q (w 0x6b4184838f83c2 0x19e45ea852f066e 0x16442cb850f0c22 0xabc0b6837d000a) (w 0x24444ab8349068e 0x11c4328864f110a 0x21404080cf0662 0x215c0be818100ee))) (q (q (w 0x31b43f4877b1016 0x1e7407888931042 0x106420e84c30266 0x5e417a81fd098e) (w 0xcda002c84b0072 0x31c4105883f12a2 0x95c085858110da 0x7b40f087010a7e)) (q (w 0x1a3429781ad05e6 0x1dc04586130cf6 0x1ee43bd880b10ae 0x3c44498821177e) (w 0x131c20c841d0986 0xe40bc82f503fa 0x255c2e7864d1096 0xd2415785d10bf2)))))) (q (q (q (q (q (w 0x142e58617068e 0x1fa4099879d18da 0x21b410583368117 0x1a2c29f8bc50966) (w 0x19f40d685990c22 0x78411a85db0bb2 0xabc04588d9050e 0x255c30b8349068e)) (q (w 0x106400285d10b96 0x7f426384c3083a 0x212c3bd880b10ae 0x5e417a80f10fd2) (w 0x4cc3ce8c6d0072 0xd1c03c8180800b 0x175432589570692 0x19b43318667110a))) (q (q (w 0x1420484c7113a 0x20c417a886518da 0x212c3bd880b10ae 0x3c4099879d0fd2) (w 0x2802002c03902f2 0x324027802703c2 0x6040bf825b04b2 0xe615785d51222)) (q (w 0x1ee411a876104ad 0x14099879d177e 0x9c027859680f3 0x5fc12d82590192) (w 0x2242e5888d177a 0x82c55a886c8117 0x1f4c3458363019f 0x2e2c2ec867d05a2)))) (q (q (q (w 0xba415781ed047e 0x22144888349068e 0x22fc302878d0cda 0x1ee43bd885710b2) (w 0x143f4884b177e 0x4cc3ce886518da 0x30742ce883e82db 0x26a44ea81b310d2)) (q (w 0x2e2c0e881db0fa6 0xbd434882ff05ca 0x2efc3dc880d10b2 0x4cc3ce87e91096) (w 0x107c0b68831000a 0x235a0fec84b10ca 0x6240c3894700ee 0x31b43f482a7152a))) (q (q (w 0xb84099879d10ca 0x1ee400282e50386 0x2fdc31c42a7977e 0xb940ed82a712aa) (w 0x1ee417a869105fe 0x2e2153c005177e 0x80c1cc825300ce 0x7b419182d118ba)) (q (w 0x255c1a48347055e 0x147c44289110b6e 0x18143c6866d0cce 0x19e119841f117e) (w 0x6ec03382a71061 0x2efc3bd885703fa 0x1e744328c6d1096 0x4cc3f482850dba))))) (q (q (q (q (w 0x22343498c5c8173 0x31a4635839503da 0x2efc3dc877b05ca 0xd2415782e9000a) (w 0x107c05c8341068e 0x2194636884b0dba 0x2e63f481330f3a 0xa1405c806702d9)) (q (w 0x2efc3bd88570dba 0x219463687e91096 0x21a2033c1330f3a 0xc1c4fd80b98a42) (w 0x1d84099879d18da 0x17ac34780cf0fa6 0x31742c9859906c6 0xabc0f6823f05a2))) (q (q (w 0xd241a3854105d2 0x199c442891112ae 0x215c3c884c70cda 0x212c5df87b90ef6) (w 0x219463680050fd2 0x2182067c1330f3a 0x2e64328c0f0172 0x14fc0b6c1ed0cf9)) (q (w 0x76c14e86390172 0xabc03c82e505c2 0x31b4002877b05d2 0x102403381330f3a) (w 0x33c2098821083a 0x2efc3dc88651096 0x31c4637883e80f3 0x1ee442583190173)))) (q (q (q (w 0x114c37841fd977e 0x49409380f501fa 0x20c40fe82ff0e02 0x95c03b804b0406) (w 0x215c0f781e504b6 0x2efc3dc877b1016 0x106420e840918da 0x16fc06784131042)) (q (w 0x187c47384c30c36 0x4cc3ce88651166 0x21a207ac84b0fd2 0x1dec07a867d065e) (w 0x219419180cf083a 0x21a207ec84b0fd2 0xb3433b41278b02 0x3d407e84fd046a))) (q (q (w 0x239c26181270a7e 0x2efc03c88b30c3e 0x4cc3ce8c6d0fd2 0x219442580cf083a) (w 0x80c0fe40798646 0x70c12d825700ee 0xd2426182e905ca 0x1a7434d888511ce)) (q (w 0x31b400287e900f2 0x208420481330f3a 0x219442580cf0826 0x1e65df87b90646) (w 0x2e2c0f682330cf9 0x49c17482af0a7e 0x185c34984c30692 0x1e42fd888d11ce))))))) (q (q (q (q (q (q (w 0x2efc3dc877b10b2 0x1e7463680050fd2 0x212c067841d0266 0xe3c168407990ca) (w 0x1f4c195886881eb 0x146a03cc7e900f2 0x21a452f883f078a 0x31b43f4884b0a3e)) (q (w 0x82c430820310ca 0x21a207ec1330f3a 0x1dc0fa883f14be 0x14fc33e81e504b6) (w 0x1dec105886101fa 0x4cc3ce8c6d0fd2 0x104c410841d0812 0x49e432884b019e))) (q (q (w 0x12406680230ebd 0xc3c18585f512f6 0x2efc3bd880b024e 0x185c303888d18da) (w 0x1fa45da861d12ae 0x49e099879d10ca 0x1240668023156d 0xc2c2fa897b1712)) (q (w 0x2a4c41f4023861e 0x19e42ee8443093e 0x3f4430853f09fa 0x49c0d580230416) (w 0x2efc3bd880b10ae 0x104c4108419083a 0x212c479849d019e 0x185c303888d18da)))) (q (q (q (w 0x1fa45da861d12ae 0x126099879d10ca 0x1240d482050045 0x31b45df877b1016) (w 0x2ed430b8607111a 0x4cc3ce88650fd2 0x1dc55c80b88047 0x212c2fa897b0386)) (q (w 0x21943f48c6d000a 0x2efc3dc81330f3a 0xc840708638800b 0x5445968c1f01ce) (w 0x2c42518727107e 0x1f4c002820310d2 0x1e4479849d0046 0x33c20484131042))) (q (q (w 0x219463687e91096 0x1603381330f3a 0x10fc418818d0d21 0xd1a002c00500ce) (w 0x8e44283490072 0x3cc09180c502f9 0x22144888a508073 0x19e0078b408093)) (q (w 0x28ea03cc0890ef9 0xcd45da40b98826 0x3362468a64818b 0x1a72067c27310ed) (w 0x62c38840e18046 0x49e0ad849881fb 0x692099c4a30909 0xc820d4c9130146))))) (q (q (q (q (w 0x101a0f2c29d01ae 0x18fc1fc41ed8d0a 0x98435c826683eb 0x7f611082dd16ce) (w 0x26c2153c5750ab9 0x268400842cd8646 0x1f8217ac221160a 0xbf4170430988f2)) (q (w 0xcc60eb84f68633 0x2d4a19bc0bd0851 0x1921a0c0110016 0xf1c4fa8abf0146) (w 0x8fc11b830e86c7 0x8fe5378a28846f 0xdf609f88011185 0x1f1a148c0a10521))) (q (q (w 0x313a1c7cbe51752 0x9f42a0442f8446 0x10fe4428c648867 0x7aa221c46d02f9) (w 0x126a217c965085e 0x15bc3da4447878a 0x37c0d94453905a 0x6ec141447d875e)) (q (w 0xe1c0d1448d836e 0xc7c3c189530442 0x1dc3b244b3863a 0x734471826703f6) (w 0xe6422589ca8b03 0x150426280b503de 0xf7424a88bf0bfa 0x17ec47385b5083e)))) (q (q (q (w 0x9cc12d888d0d26 0x16762518a188733 0x100c20283bb11f5 0x107c26243bb914a) (w 0x122625284888b43 0x2f822d6c1d91225 0xce457045b184fa 0x15ac01245bf8676)) (q (w 0x96c0e189d88b9f 0x17ae262866d1222 0x18ba2fec56f0049 0x1222302c47508ee) (w 0xad44ba4489826a 0x48c0f4801d0472 0x60409283490072 0x131c2d98666803b))) (q (q (w 0x2aec24b4039816a 0x92c58341238926 0x496160826115fa 0x7a6504822103ae) (w 0x202413380591505 0x75c11081e9000e 0x1354543894083d3 0xbf458382171216)) (q (w 0xa7433082951412 0x290a11cc1d703d2 0x1d1c096842f10f2 0x294092854d0db6) (w 0x207c11c88ad11be 0xbf458382171226 0x19843f38a0905d2 0x75c404829d052a)))))) (q (q (q (q (q (w 0x7a60eb82e703d2 0x2c1a00ec01d0689 0xc6a11cc2f905fa 0xb6411c8217024a) (w 0x2a82092c1e905b6 0x49609281e983ae 0x24a211cc56b105d 0x6bc1414125824a)) (q (w 0x4fc3e842838362 0x9c412b4295907a 0xb662cd8a14856b 0x10be1e482250a39) (w 0x1ec20f8a1302fd 0x16ce1e285bc8b37 0x2c3a2dec6171769 0x1846007815d0d9a))) (q (q (w 0x22b216cc2d91769 0x7c6111826303e2 0x98e1348271104d 0x184e24c897f0935) (w 0x1230dc56b11c1 0x23c428346318ad6 0x9c44d94507868e 0x193e31880248c73)) (q (w 0x15ac3ee4677853e 0x1d61f280748cfb 0x1f844248b971845 0x1a165f6884887cb) (w 0x7aa345c3351889 0x28cc1a3468d84ce 0x9c43f5468f8fce 0x28b439f469190ce)))) (q (q (q (w 0x1b7656987e08d73 0x1bc63678b471091 0x1c06262827116fd 0x1d0e0af814d12b1) (w 0x29ea3a4c4a31471 0x23dc2e581310886 0x110c0ee8b168887 0x185c30c891b0b12)) (q (w 0x2eb20eec4ab0c62 0x29645bc829f00be 0xba455a83230e1e 0x1c945478271176a) (w 0x80c13c8b6c8ebf 0x143c19182bd0552 0xa7c52c878f12e6 0xe3c0c0812d0272))) (q (q (w 0x1d7c30b85cb13a2 0x1c4c38f870501f6 0x1c3437087110e0e 0x9e624186310ade) (w 0x110c399833503b9 0x31943a341dd8c2e 0x1d42154c90f0e6e 0x176c3ae877718ca)) (q (w 0x115426f85650d3e 0x318406385890482 0x170c358817102de 0x15bc15481310886) (w 0xd1c0f384ab0ad6 0x1ef20b7c9e1066a 0x80c1d689c31746 0x5c645e88a909a6))))) (q (q (q (q (w 0x1f94154c5210fcd 0x161c28f856102e2 0x1f9a0b8c4ab0b12 0x134c2b087e50c92) (w 0x58c06f8c170aba 0x1ef414f8a5918aa 0x1ac40b88323065a 0x5bc3d187330886)) (q (w 0x15bc0b484ab03ba 0x1f820b4c4830c62 0x5da0b7c7db0e92 0x117421c845902ce) (w 0x5c626989db0afa 0xe940bb837907c1 0x10f41be80df01aa 0x1ccc3f184830856))) (q (q (w 0x11b424541dd875a 0x18342e9865b02fa 0x7742af828b0622 0x1ef409f81710ace) (w 0x874123824503d6 0x289c59281dd8436 0x134c10183ad141e 0xaa43f288bd1152)) (q (w 0x1c4424186310a3e 0x1f8c2b787a302d2 0x80c0ee42a98e66 0x2c945d983ad0e66) (w 0x134c5138a0f0fc6 0x18c4241856f0f46 0xddc03c81ea83bb 0xde4445865f0fb6)))) (q (q (q (w 0x159c09f837509fe 0x93c4b481710f7a 0x77428b83e304a2 0x289c5928bb3075a) (w 0x120c31884d3141e 0x1f643f1856f0f46 0x2a443f040798e66 0x2bbc19d8b7883bb)) (q (w 0x2a8417e82f9166a 0xdfa127c7e303ae 0x2de40a482031626 0x946318829f14b2) (w 0x2bb21f0c2fd16c5 0x1bb21f1c6b50672 0x1a2417f85d517a2 0x2964623825116fa))) (q (q (w 0x93c1f083e30676 0x1f940ee87bd053e 0x1f6439982a900f2 0x18c42b787110f46) (w 0x1d1a03cc1690906 0x22142ea88b302fa 0xeb4203881e83bb 0x80c2868b3f16ba)) (q (w 0xcc01584cb16f2 0xdfc0d381db1216 0x29640a48483053e 0x22ca127c63118aa) (w 0x93c42f874510f6 0x242c07881dd0d12 0x69c5be81db05d2 0x52410b837f03d6))))))))) (q (q (q (q (q (q (q (q (w 0x296462a8b79025a 0xa7c241833b12d2 0x19d45af41dd8c62 0x172c222424f922e) (w 0x1d7c17f861705c2 0x4b412781eb04f2 0x120c0ee87050f1e 0xa7c0dd807902d2)) (q (w 0x9fc0f541dd8c62 0xc745e381ea849f 0x23bc336812d0baa 0x1edc2518053083e) (w 0xeda128c1bd036a 0x121424385210c76 0x11d423282b70c52 0x130c50c8419083a))) (q (q (w 0x197433686bb098a 0x15bc3d887a50ad6 0x63c37442798946 0x143c15781ad05e6) (w 0xc740f588b3176a 0x5f40c0812d0272 0x1edc13c88850baa 0x6d431882510d8e)) (q (w 0x1e943978233037a 0x1c3419d87b10ea2 0x7743d7807902d2 0x9b401142518ade) (w 0xc74063859303d6 0x5ec442891b0b1a 0x19b43328051025a 0x11b44f389f713f2)))) (q (q (q (w 0x9440808469020a 0x18c403c87af0946 0x1cbc11981bd036a 0xcec3d887510f4a) (w 0x5a42b781dd0e1a 0x41620b83f880a3 0x77629f839302d9 0x410a85210c72)) (q (w 0x17642f285ef038e 0x236419781e10bae 0x9c44598bb5050e 0x172c30b85d112ae) (w 0xa5c59240018302 0xb3425942519182 0x2e433287a91236 0x1bec23489e7025a))) (q (q (w 0x9e42ea818102fe 0x1ecc31887af0946 0x1ed43db856f0f4e 0x120c318825109a6) (w 0x1eba05cc56f0f66 0x9c4011827984f2 0x1ec43a887a50e5e 0x2e40f587b70ade)) (q (w 0x1b9a05cc56f0e5e 0x22141c383470646 0x2cfc03e86890f52 0x9a414082030d8e) (w 0x132c13282670f6a 0x9440e681f112a6 0x1dc3d387b30c62 0x5f20f8c56f0f6e))))) (q (q (q (q (w 0x6b42ff81650202 0xd1c197833305a2 0x9e444289110baa 0x18c457c87b504a3) (w 0x9c43d887510f4a 0x94213cc56f0f6e 0x15bc3d887510f4a 0xfac565425184e2)) (q (w 0x52406a837507da 0x157c3ba89330bea 0xde410182270346 0x114c2698b51141a) (w 0x9e40e181d304a2 0x22404282710f52 0x14043db81f103d6 0x1ecc318848303be))) (q (q (w 0x29ca06ac56f0f4e 0x2cfa0e9c8c109a6 0xba43db83490cfe 0x80c3cd8b6f04d2) (w 0x1b9c567831b087a 0x132c26987b503a6 0x15a414d88c1075e 0x1dc06a842d0dea)) (q (w 0x1cbc38687a70172 0x2e631884830ade 0x75c06acb951541 0x36c18c8c3083a7) (w 0x274c1bf877509ce 0x18c20efc29f1386 0x134c31841d383a6 0x9c419c872483e3)))) (q (q (q (w 0x70c0e885f5132e 0x2cd2128c2030646 0x242c15e80d305f6 0x1b0c4b982511542) (w 0x18c414f86b503d6 0x28c422b857e84f3 0x2cd416089ed1666 0xc5406a81d109d6)) (q (w 0x74c0f886b504f2 0x77c2708631053e 0x25b44cb40d58c62 0x9440f541d383e6) (w 0x14406a80b883bf 0x14603c81690906 0x15a42bf8bb71799 0x2e540e884eb16ca))) (q (q (w 0x15fc22b82e28173 0x2e3206ac5510aae 0xa840f8c4f50066 0x15fa128c50105be) (w 0x14041728251140e 0x2e543e68b4d166a 0xb7c3d040b98172 0xeb44f242518ade)) (q (w 0x1dc34984070d7a 0x2244000853f0f86 0x14843e5875504e2 0x1f0c051898084f3) (w 0x90c1c189411706 0x9e40f5860304d2 0x13a43e480f10946 0x1e842bf84f91652)))))) (q (q (q (q (q (w 0x1f3c26587c10ade 0x154c3e8823309a6 0x15e40f842798c62 0x15bc3d086310542) (w 0x1e84128827905ca 0x14220f8c7310ade 0x1af40c0801d0096 0x198c44285d50b82)) (q (w 0x128c3e284c30cda 0x1bac3e587bf0eaa 0xba400ec5210f92 0x2e40f882ff1756) (w 0x1f3c241856f0f42 0x1cc4265863109a6 0x1443e8807900a2 0x2eac00e87d08097))) (q (q (w 0x1cc403c82e905fe 0x18c426987cf0996 0x76028856f0f42 0x128c20284090e01) (w 0x15bc00080770f92 0x7c60f587cb0eaa 0x21cc3c680910d91 0x1d5c2bf84810f92)) (q (w 0x11a417082a10aa6 0x1e840f880f11756 0x1f3439887c10ade 0x18c426987cf0a42) (w 0x1a220f8c1eb04e2 0x1f0c5bd8c3b0046 0x1f2c3df87550e62 0x1f3c26581f104e2)))) (q (q (q (w 0x1f440f5863109a6 0x76c27584ef003a 0x2e4119804b03ae 0x1e8403c84830c62) (w 0x1f3a00ec0510ade 0x255c2648541130e 0x27e2025c4c30cce 0x10744bb847102f6)) (q (w 0x204101804b0832 0x192c1a480f5010a 0xcbc44289110046 0x130c479866d0cc6) (w 0x1f2c3df87550946 0x7ac13884f106ee 0x15bc3d087d10cbe 0x1cc423987c90097))) (q (q (w 0x159c52d87568173 0x1ec2bf88a70d92 0x1f1400082ff00ee 0x2e43e4804b08d2) (w 0x197c27981eb03b6 0x1f2c3aa87310f82 0x15bc3d087d10f9a 0x197a025c3790c62)) (q (w 0x2e62b787a10af6 0xb7c12186251301 0x1f0405c86031412 0x1e840eb84f7070e) (w 0x289c56e40b98ade 0x1e8450786310172 0x16743e440b98ade 0x1f0c5bd80230cda))))) (q (q (q (q (w 0x1f2c3df87550e62 0x8cc56e41f184e2 0x7ac0f8804b141e 0x1e8451387d10cbe) (w 0x14fa025c6310ade 0x1cc41388b7b01c2 0x3863e587bf0eaa 0x160c23a84770f25)) (q (w 0x1f242518bff098a 0x239c48d8c65065e 0x1a7434d8695110a 0x15bc3d0856b0a7e) (w 0x1f4413887bf0f82 0xdd42b3817083e3 0x145c1de8247048a 0x147c29087cf1766))) (q (q (w 0x7aa0b8c7cd0f82 0x1f440b881f10172 0x140456e84ff09f2 0x15bc3d08a270096) (w 0x2c0a05cc6310906 0x75c57a8007150e 0xfec1d68bb282e3 0x1484323846f0f9e)) (q (w 0x2dec07080230002 0x1f0c0b881eb04e2 0x140456e82330172 0x1f44513804b09f2) (w 0x1d543df87cb003a 0x1443d0870f0e62 0x1e40b486310ade 0x19c05e89f48003)))) (q (q (q (w 0x2b840e4822e803b 0x101c1ef84048097 0x1c8c105854680a3 0x151c3a540b98d7e) (w 0xe6a070cbdd0dbe 0x27d4190416980c6 0x74c17341f1957e 0x91414f8ac9176e)) (q (w 0x2f0406f8a5912e6 0xd4019890a845f 0xc42bd84f4848f 0xb9a123c24716fa) (w 0xa7c123825183b6 0x2c419d8716848f 0x1b343b1853118aa 0x270c5e0882309a6))) (q (q (w 0x15d417f881716d6 0x7cc40d824705f2 0xa7c48b81eb04e2 0x9e640f87db05b6) (w 0xaa60f282451105 0x2ed41a38be903d5 0x1ce40be85cb0c2e 0xc843b1812d02ae)) (q (w 0x1f6c3f7829f03ca 0x9c42fa42bd81e2 0xaf410181e903d6 0x1f6c40f82470646) (w 0xa7c13c82e10386 0x248c4418762859b 0x9e417082cd05a3 0x2e7213cc247053e))))))) (q (q (q (q (q (q (w 0xb0415e824505fa 0x242c55082d10646 0x91c14f881f04f2 0x15d45ca89c284f3) (w 0xaf662a8aa1048a 0x5f42e686530fd5 0xb3639987df0e22 0x1cf4168c6530e95)) (q (w 0x18642e5817d181a 0x57c16688b30c2e 0x4b462a8323029a 0x99c0f5815701e2) (w 0xba414f832100b2 0x21ec3a342db9542 0x57c16682db068a 0xc84096814d02ae))) (q (q (w 0xc8c55082e9057a 0xaf6078829f18aa 0x29345da88b50989 0xd1c134806703d6) (w 0x198c30b84090026 0xb46168861885b7 0x2ed4134806703d5 0x303439e82d1068e)) (q (w 0xb6c2e5817d0e8e 0x31541918013053e 0x57c0ab814d025a 0x5340ab815f059a) (w 0x7c462a8323025a 0x2daa0f8c0f1053e 0x13bc2ad8a7709ce 0x16c031840703a2)))) (q (q (q (w 0xaf40f88973048a 0x22620f8cc55053e 0x25cc12281d316ca 0x74e16081f3053e) (w 0x16420384ef1761 0xb9c17081d300c2 0x7c614f8c5503e2 0x13840d38575045d)) (q (w 0x2ec40f8829f05c2 0x274a15ec29f05c2 0xb060d181a706b2 0x2a82166cb791106) (w 0xb464e98bb10f32 0x8bc16282a91275 0xb3416884e1034e 0x8bc2ba81f1057a))) (q (q (w 0xaf416884e1034e 0x7c6123827903e2 0xb8417381d314b1 0x19dc16f41d3853e) (w 0x91e08a8186845f 0x45a124c4e50491 0x266405642798876 0xaf60888a9c815b)) (q (w 0xb32033c01300cd 0x24f41e142c598aa 0xb462558c32859b 0x30f20e0c1c10681) (w 0x4c00e42db80b2 0x2b600380ac803b 0x1122171c15705e9 0x9cc2cd42f589be))))) (q (q (q (q (w 0xc6600985b285f7 0x5fa171c09f05c5 0xcbe03d826f10fe 0x6020e5c0a90395) (w 0x1fc36d43418b16 0x1b544358a62876f 0xf7e2098a208787 0x1c3a1f0c7c50f19)) (q (w 0x127425a849911ea 0x26945ff43e38906 0x1f7c3f087e50f7a 0x3642ae43f98fd6) (w 0x20cc25186f681b3 0xfee26384c508f2 0x10b619588dd1185 0x7aa221c9eb1081))) (q (q (w 0x26f436944459312 0x112636486cb0dbe 0x1cc43a589bd0e65 0x3c05744558e7a) (w 0x13b442044578012 0x11b6044844488b3 0x212436a8b4714a5 0x211c1d8873f102e)) (q (w 0x1122259c835102e 0x7aa224c6d50d9e 0x9f436044c9925e 0x1154276c7330e8e) (w 0x13c6251882288ab 0x14c63a38089103d 0x251438783350fa9 0x13c627888148a8f)))) (q (q (q (w 0x64a0d4c1a904cd 0x2acc24d45658122 0xcac03445798932 0x1454124851c80d3) (w 0x15f61e38c088493 0x15622c1c27103d5 0x104c3ed40cd819a 0x104c3e8458b8fce)) (q (w 0x131c2078bd48b37 0x8f42c9459d8986 0xd140f38589018e 0xe545ea4593868e) (w 0x22c50c8a8113ae 0x239c30b82710826 0x22e1958bb50c3e 0x2baa11dc3910475))) (q (q (w 0xc3a2d9c27f0502 0x1c3a2e0c5890c1e 0x2e7c3e38131174e 0x11b603b846c8263) (w 0x15022e1c1d703d5 0x105c21945d7984a 0x176617f8a7e8867 0xd14262823b0985)) (q (w 0x171430b8663068e 0x176e19485cd0b96 0x9cc03d88250fc1 0x1796424871d0e7e) (w 0x107c3318a8d10cd 0x4bc59189ef0b96 0x2c439945ef80f6 0x2cc2f78b310e96)))))) (q (q (q (q (q (w 0x60431b85a88bdf 0x1754022806b04b6 0x14a401c89ef1222 0x1e3403d866d0a56) (w 0x1c4c38388bf04e6 0x1c945f787050e52 0xe605985e50bde 0x113420d83910a59)) (q (w 0x161c2628205100e 0x258c18785a1150a 0x1824097832d096a 0x172c33185cd1236) (w 0x822102c07b1646 0x231411b84af072a 0x9cc17d85a10a86 0x8144078867083e))) (q (q (w 0x18244ab85f90cc6 0x2c8c2e685d10b96 0x1cca097c07b025e 0x1d1c25a841f159a) (w 0x2cc0978b310e96 0x9c09d85a2825f 0x6040bf8495003e 0x17542db8aad04b6)) (q (w 0x81603d82731222 0x2ee41cc81ab09f9 0x150c1ca8bc50cf6 0x814336869d0b42) (w 0x1c7c383827300f6 0x2fbc38287290e26 0x179401c812f0e4a 0x22ac2a140398166)))) (q (q (q (w 0x1f22059c395072e 0x1c7439f87e1104a 0xa8406b8916825f 0x8162698c168357) (w 0xca4187860712dd 0x8de4748c648413 0x12742d042fb8986 0x2914187432d91ce)) (q (w 0xe66351890c872f 0x106e016802f15ed 0x134c4c683990eb5 0x26fc28e43998836) (w 0xbfc5f1441b8a2a 0x76c5948796889b 0x25840288428892b 0x13fc1c384950056))) (q (q (w 0x11e454544298f2e 0xeb410587e10a1a 0x1ef42e481eb0812 0xfc40f880e7080e) (w 0x1bb404b84f70996 0x76c57b87e5007a 0x1f744958429070e 0x4fc245403d8eb6)) (q (w 0x1f7c218837c812f 0x1f9c43789b28853 0x9bc03d8022892b 0xfc40f8864e895f) (w 0x14562bd822e89fb 0x29a43c08a5f1071 0x2b745b2837308f2 0xf40058ba50dca))))) (q (q (q (q (w 0x172458180250012 0x994134800709fa 0x6521b9c0a903aa 0xdcc0fc8995168a) (w 0x9940038009001a 0x1e120cac0a903aa 0xa2405e84010a26 0x6dc05482651226)) (q (w 0x2c0c0ea82f91436 0x65405481d50b92 0x75422684fd000e 0xdce1de89aa832b) (w 0x1d1c13a84d113a1 0x201c42987770fa2 0x9b4135844d8dfe 0xf400d88b30692))) (q (q (w 0x13f401280070012 0x13462ec819503d6 0x6c13582710899 0x1e4420489608037) (w 0x6c3cb84f90fa2 0x1cc4179818100ee 0x1bac3e487c51756 0x940038009007a)) (q (w 0x17640ca81eb09fa 0x454594401b89a2 0xeb44ce419583b6 0x101c19585f116ee) (w 0xac433828b03d6 0x2ca42bd82df0426 0x1e142658797000e 0x76c57b885f0fa2)))) (q (q (q (w 0x2f7407a444d870e 0x2ad4192885b0efe 0x24442ea801b176a 0x18842a1869d110a) (w 0x8cc204844d04e2 0x1ab40f58961007a 0xb7c109802b0532 0x2bdc0ca8b290af6)) (q (w 0x2400383f103e2 0x14041c381db0592 0x18c43cb84e309f2 0x21e4440401b804a) (w 0xac2c74195955e 0x1b2c45f87e68427 0x1c60d42338fc2 0x13461388790889b))) (q (q (w 0xdfc06f80db03a5 0x146a289c29f13a6 0x111a294c3c9157e 0x192223c0db01ae) (w 0x27d41df806f157e 0x9a457343bf8122 0xd24191854703d6 0x18c2295c345151e)) (q (w 0x23544f284cb0d46 0x1c6c24e8601075a 0x239c5408bff0986 0x14ac30b861f0d7a) (w 0x1c9438887290e2a 0xbe417e8bf515e6 0x2422296c2e905fe 0x8840ef458f853e)))))))) (q (q (q (q (q (q (w 0x1c843c783210376 0x163c491822f0e22 0x104c4fa871683bf 0x1d0c47785a38812) (w 0x1c740ef812d181a 0x163c17080f10e4a 0xcfc518863083bf 0x1e6415488830e32)) (q (w 0xb8401881df0cd6 0xbea0efc22f0b1e 0x1c54170810b17ea 0x1c442a387250e3a) (w 0xa84484410b83be 0x2a5c3378a110216 0x7540338a1c8217 0xd1c5da826903d6))) (q (q (w 0xa2c18686070c2e 0x1c9438a82e105ca 0x77c38787110a8e 0x7aa154c12d0216) (w 0xc3413386070b7a 0x7aa17dc28b05ba 0x2ed4134806780ce 0x2564261458f868e)) (q (w 0x1c1408783cd17ea 0x187c2e588e702fa 0xbec16f858f0c2e 0x1c54335805f00b2) (w 0x1c442a387250e3a 0x4b408581df0e1e 0x2ba217dc2a901e2 0x77c15482fb022a)))) (q (q (q (w 0x27e04f81ea8553 0xb413e866b11ae 0x61c35f81c300ee 0x1c94087818d05ca) (w 0xaa408581df0a8e 0xf2c4f4402d8e22 0x242439182031612 0x9c42b985f511e6)) (q (w 0x170c39487130e3e 0x1c7438887250386 0x1ab414c864e85f7 0xb7c390899506ca) (w 0xb438e8bf505f6 0x77c2a3870f011a 0x217457a43cd8e22 0x1c8c24e8b0909a6))) (q (q (w 0x9c42b988f30c9e 0x2fd417d83cd03d6 0x1c94389871f0cd6 0x77c38785470e52) (w 0xb438e87110216 0x91e59b824685f7 0xb412382fb032d 0x2af438d402d8552)) (q (w 0x9f407289bd0e46 0x1c9438e86bf17de 0x7aa123c7110e52 0x24404787170116) (w 0x1c7c02e805b048e 0x1c9438e87130e0e 0x7aa123c7110e52 0x256462286230772))))) (q (q (q (q (w 0x146c30987230e36 0x1c9403283ed00de 0x1c1412385470e52 0x1c3c1548711005a) (w 0xa2c469406f83be 0x1c9438a8b4f18ca 0x77c38787110a8e 0xe6c38d42fb8406)) (q (w 0x9c404586230e2e 0x1c8403782fb03d6 0x1c4c383871f0e2a 0x91c2a387290e4a) (w 0x1c74388802d0e0a 0x1be0ef870f0552 0x15cc045862311a9 0x1c4c383871f04e2))) (q (q (w 0x1c3c2a387290e4a 0x1c1438e871103be 0x1bc0318c2f005a 0xaa40168705048e) (w 0x1262037c1df0e1e 0x1c6c30f83cb065a 0x3943118ab50e46 0x1bc35f8bef04fa)) (q (w 0x1c3c2a387290e4a 0x1c7438882a903be 0x2be2037c02d0e0a 0x9a44eb890909f2) (w 0x7ac0ea821f0b92 0x2cdc38b84130116 0x1c14037866b0036 0x77c387810b005a)))) (q (q (q (w 0x1c7438987070e3e 0xb638887290e4a 0x2a02037c5fd0e19 0x1c9438e808b97ea) (w 0xb6016806e8217 0x77e134827118ad 0x87e39285a30e39 0x7ac38782110d7d)) (q (w 0x2a3c557826904fa 0x1c4439487250692 0x2fba108c02d05d2 0x131438b84091786) (w 0x84430f88e71432 0x1c5a123c7250e3a 0x239c50c84c505d6 0xbf4579852b0c3e))) (q (q (w 0x1c9438e871505f2 0xaa601682e90e22 0xc0c0f980991805 0x266016872115e6) (w 0x1ba154c2a900dd 0xbee01682eb85f2 0x2c6c38b8c530d7d 0xc1407c81f90396)) (q (w 0xba438887250e1a 0x14aa07cc6e1005a 0x6c579871715b6 0x1c9438e871505fa) (w 0x72e01682e90e22 0x2864262819f0e2d 0x2bcc295861f11ce 0x1c540e580f90606)))))) (q (q (q (q (w 0xba438887250e3a 0xaa438282fb005a 0x67e4d8872281f3 0x1864191895b1236) (w 0x1c9438a852b1732 0xb417487110e52 0xaa612380f90cd6 0xbf4393856d0e19)) (q (w 0xaa419f8af3159e 0x15d417d80f90cd6 0x67a07cc247005a 0x2394191833f12b6) (w 0x100c03b82590406 0x246c47384c50812 0x185c30c861f111a 0x1c7451a88b30e2e))) (q (q (w 0x9c401682e90e52 0x1c9407c81eb0e22 0x19ac0e5806e8553 0x130a0e5c2470552) (w 0x291c30f88e717ea 0xbe4180870d0dc2 0x1c7407c81eb0396 0x3e601687110e4a)) (q (w 0x1dc04e825903d5 0x14e428d84030406 0x147c38b840917de 0x162450c84c50e46) (w 0x223448d88e71362 0xd1430b86190c3e 0xba439487250e3a 0x3e43888547005a)))) (q (q (w 0x60c128806e81f3 0x185c303830d0516 0x49c2a3870f068a 0x4b401682e90e22) (w 0x2c24300866b0932 0x72e07c849d0e3a 0x185c2e5846d02fd 0x6c00587170a56)) (q (w 0x1c5439082f905fa 0x4b401682e90e22 0x72c0b087050cd6 0x1c7458484990c02) (w 0x2e03780f9093a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,711637466708893754),(2,1982578),(5,909812896367722524),(8,1026919682631073931),(10,8412733224389119934632),(12,657604719695413264),(13,13893034119),(14,932341340536184971),(15,1188999232510689289),(17,8782530966338704686193726175043598),(18,86),(20,109412682498185),(22,12349308956),(28,711654506991312913),(30,932345737978658880),(33,2535548817783202240660741470543901),(35,12215115830),(36,130872972157190267312922638),(37,579424854020289055635369484460),(38,827043686533867342118183862342),(40,113813212414094),(41,12987070839973862924305),(51,96767426256942),(52,4612172457769041354800),(55,12215091228),(58,111611974221965),(60,711637466708893760),(69,106391228194847637031739420),(75,12765556771658043711519),(76,56523923683074952817508380),(79,87420772114478),(83,123615100291544634567647238),(86,7674777888649368551563),(88,4612122915974116933661),(89,34155438284886500071055374),(92,4746470128070254355975396061839382),(97,37782510941179011878084630),(98,11806479219254303776797),(99,14020966716625669070901),(102,9003105611887496896731),(103,11142342353119804121105),(104,117269494144196338226946082),(105,86871620378763),(106,601708985166036172286836793510),(108,9003105598140916899991),(112,579412159265989762720916168726),(114,37783101309046965024546833),(115,114363102011527),(118,73752592536779443454320793),(122,50180385222982426264936842372453842978),(124,111061144141852),(126,87420905717788),(127,100066162573335),(130,12322933991431280402446),(133,1585352840942575644),(134,37783101309046965024555056),(141,4611978784841981575194),(143,927841585306673206),(144,124258639724687),(145,66499000698567076326113426),(146,102816619552880),(147,990912328102273183),(148,833265998702682263),(151,6862900449929427550222),(152,8043618172539943247899),(153,12765709902292852555850),(157,117570471193471488694116358),(178,122407096840658888262115334),(179,8043694749126906568850),(180,564566854240583145163360157835),(182,3874140545991747928098),(183,62264291878107022088200209),(184,8338856165106819391661),(194,85222285762590),(200,101717107785884),(202,37782289463144991978414102),(206,29319808829428677921341469),(207,940905157773283627809437614108),(208,873790146729820294),(209,873792345753075846),(210,873796743799586950),(211,124804368777350),(212,62569069307998211073687698),(213,1094475326510293139),(214,14905419600110310195234),(215,873791246241448070),(216,873793445264703622),(217,873797843311214726),(224,8412526041763293757582),(226,124258706907271),(227,1324087979945549830),(231,68915671629080378624761991),(233,1094477526070411414),(238,7464206541236678970823413623783458),(239,765690009562390577),(242,842273747041968275),(244,1094477526137757871),(245,1425454),(246,8634058125027579117706),(248,133603213631566),(250,1661872248266997774),(251,128104850071694),(254,4766930814040091064588401508540555),(256,7416487435123968778406),(258,133606434627731),(260,2398342472749400956954),(263,13355924648406880313355),(264,175932330565660),(265,114363102060679),(266,10994736881380184383498),(271,702646763349745692),(276,837765199746654346),(277,1053944579064430763),(278,1053937981860438159),(279,102816686727334),(280,1053944579064422538),(281,193523710885952),(283,13024275114979551092796),(284,942192),(285,3166841946426044148030950735741819418986127386),(287,127558517113032),(292,1058470170803470504),(295,97318390079534),(305,747675611052908593),(314,1441187618846318617),(316,73450324165839400142561414),(321,7158133933400661246086),(322,11879694480),(323,1771099123350428106766),(326,1058466322915647623),(327,1022604971449958754996294475818),(328,986402681496264843),(329,155186539079191546771280519075977541050402),(330,981886980864598043),(331,15168037033),(337,133606434791593),(338,837769598330101906),(339,133604757151922),(341,11584825526706659303450),(344,175934544551984),(346,11142342363015744405542),(347,63140865383266934065693321275441217602),(348,851283146058317978),(350,824242854582894622),(351,8966135548799832473746),(352,73449143448125039587704966),(354,8965964399369407094918),(357,10588723865274370416666),(358,1053963273782313099),(360,37782879876059936313393181),(363,480377561656164984347566645382),(364,34156139337725794375401519),(365,100617059262603),(369,8412557569709665673355),(373,101716973551644),(378,57491484122092335728539755907505143818),(381,12147982364),(388,48934106431513),(396,8670996659618042208395),(398,73450656103665879947215002),(407,2398346971400487780369),(408,124258102993071),(411,114912656949425),(416,34155733428288628411514894),(417,11806425149670160793647),(433,8080610766818475344011),(434,96218878451851),(435,500184299868538469886584078382),(441,71032730763038616022532234),(444,15168299209),(445,16617114724944771795730637837180223498),(446,3357676757270472679438),(447,1094498968896159890),(449,4169432588352093806640),(452,113263121064070),(455,10552519497145680912406),(459,37783211921946417352228890),(460,1094503916765306944),(461,68916852324294334302339214),(463,15168250022),(465,134154445988024),(466,927828388952268815),(467,119310502117542),(468,13490241673),(471,133604757168309),(474,7343049349592778218679346689310730),(475,648579924294492175),(477,68916852346815081218187406),(479,936862535705043083),(481,747768377314694175176274599974),(487,1053955576194228362),(488,70730204160229230425260170),(490,102816485294234),(493,12765583798204147130397),(494,1855545175393804336),(495,37783101309056311812907037),(496,460559637964757420919434379281),(497,542278794823679445675146977338),(498,1657453312712900655),(500,1058470171273437386),(508,579421831705312113318372458543),(509,12987489696179685089360),(525,581900130225930512271197724686),(530,14027440272),(531,37782326473739374294351901),(532,539776616955806490831010127886),(534,601676641603635984366515249166),(535,1058470171138973835),(537,13577312604387052888081),(538,1032515441575152628765896966170),(542,119860996235410),(543,15975754166773079351356),(544,133055538421906),(545,856725237389638850569405694044),(546,842268247806033966),(547,1058466322848080019),(548,8043708259924848279568),(550,8634008573885799587975),(551,3579078226249758760989),(553,15704965226),(554,65893320069440622446641182),(555,927828394523099279),(556,1053962167894270027),(561,101167352135719),(565,1441220604597829685),(573,123314123386405014953541657),(574,73449401720561968193028230),(575,11585118260681968443421),(580,12765583798203610259485),(582,12148154542),(586,111226488629847895086465071),(599,1072086299601892661338254336017),(601,70730204155700338406195226),(603,2028478672963555933725056765018140),(605,8412710713539151020189),(608,1562802403186245712),(612,100617126264878),(614,995409330659524750),(615,23757471843),(616,34155991763778153507987503),(618,16242262243),(620,80273610948675),(630,86871082672158),(632,981897974974750798),(638,13893066935),(643,37783211944481458322112560),(647,122406174417886809864421391),(648,950361788171845811),(649,1094498968896233655),(650,128105655492774),(652,8670987641972487217325),(660,1062978718636040331),(661,11806790000620048228408),(662,55919571368149939510763548),(663,1657522582549143597),(664,927828392173494287),(665,15906717900),(666,15906717868),(667,15906472108),(669,37783101309046414865981457),(670,13578388967448719925321),(675,102265050898493),(676,1032515439619671655611281924127),(677,96768768483463),(678,1058449279075868826),(679,1094503915893080198),(689,111612712575115),(690,932331994754441355),(696,224308023181366),(697,2535581007247792759327058047754287),(699,1053925882802675799),(700,1089991519904153746),(702,8412701699742826209419),(704,12323213264642600730703),(705,95665095450673),(709,113256207884352),(710,14351864145614343323654),(712,14499438098204019736582),(713,7870515857365382719099762832277538),(714,14942159955973048975366),(715,15089733908562725388294),(716,15089887040847405711394),(717,837722862441324602),(718,1010265462141132823407404638274),(719,3547451),(720,1585329197751697425),(723,2203913),(725,100615380738087),(726,113811198918791),(727,3350797),(728,111225787599529899735916561),(729,6641625099887354978334),(730,3514641),(731,3547409),(732,932356186829086859),(733,119861331779730),(735,68915745429563624255717533),(736,37782916774041237999403034),(737,12282290222),(738,3416349),(739,129206173704365),(740,8633913992245169733770),(741,3383583),(743,115),(745,3514655),(746,3547423),(747,34156139261156903793131568),(748,12282175623),(749,47688082829932397457944366957449158682),(750,14499591248083033849922),(751,215511930159158),(752,1058448728716075162),(753,3186983),(756,3350823),(757,517519688522807315472920731662),(758,3219755),(761,52174511276858908223245567086349860904),(762,2398346971951317467174),(763,124257096294505),(764,3481903),(766,55),(767,2170465435547780508135207559380998),(768,120960977551507),(770,123314123386405015691821122),(771,3383611),(772,3416379),(776,8634062628076712738963),(778,80273610948709),(781,80273610948723),(787,3219811),(788,14647165200672710262850),(789,3219787),(790,14942313105852063088706),(791,15052993570294320398402),(793,55497297277931680011908531937650212930),(794,711649014735487006),(796,111225787599529898595065903),(798,11843593371689775751199),(799,3023183),(801,3481935),(802,264946674421302480245042307086),(804,14020088509751939129436),(805,3383639),(806,3449175),(809,1032515441575152628214060523546),(810,1445706064028385354),(811,3579082731498989117471),(815,127558516924591),(816,80273610948720),(820,3023201),(821,702641815480746012),(823,116010826260627),(824,1053922586415644778),(827,12550856883),(830,942144),(831,2974017),(832,3416427),(834,10201464921),(837,37783101309053562094215197),(838,93469629595694),(839,175932330344496),(840,8321900591),(843,202866405605456),(844,1945599024791339022),(848,35365286459720864111280180),(849,1094498968963309715),(850,1094477525197996179),(851,7158165463546727645322),(852,74051318646374554720133180),(853,37783211994004011390222362),(854,1026919683100868776),(855,1441187618846343197),(857,71032730812578762820239498),(859,896306371543924372040243961903),(860,119857371389982),(862,3383659),(865,8633918497494601515146),(866,15975812724019299606550),(872,11142189240628413808657),(878,85770296361021),(883,73449401725068867697614982),(888,13825605713),(893,1288077326948753422),(894,8633760842366491402264),(900,106397794988025603334725646),(901,27808651491859996669722653),(917,4169450593402942357552),(918,96768768655499),(929,102814740209757),(934,1022419930287661190),(935,15938423776683032698894),(937,819735405792378934),(939,837749804301860922),(941,80273610948672),(945,927821796849270862),(947,98967590600790),(949,981864992377716826),(951,80273610948704),(952,133605831188693),(954,133605831123122),(956,2951834876848101343246),(958,2914918868503522131982),(960,98967590600828),(961,1094478076094660755),(965,1094495670428213395),(966,4169450602750334599185),(967,842272098311438490),(970,127557241716871),(972,116009685147786),(975,133606435029194),(981,1734183115005848895502),(994,837753100084912186),(1023,601707171482019217629267410998),(1024,1292583126337929242),(1026,1012721393541574235948121702410),(1033,932341891634348167),(1043,96768164479022),(1044,3579060207453001211918),(1045,66497856824778177679360139),(1049,83571206004825),(1079,9664077871),(1080,12322934001327489499206),(1082,113813011112078),(1086,1562817794536857656),(1088,1288079525166702614),(1090,3547457),(1091,157784281120816),(1092,837722313356206107),(1093,133606435258566),(1094,3383599),(1095,309519165554827392302383767566),(1096,34155733486838173420216342),(1097,34155733468823774910734358),(1098,157786428866640),(1099,711647912471961630),(1101,33853022344527157685223464),(1102,3579064711049407315990),(1104,100617260548153),(1105,1508768004556062768),(1106,8412670175645416308881),(1110,1058448728514674830),(1111,1094477526137757846),(1112,8966171583096624423118),(1113,1441214007528063023),(1114,981870488190722141),(1115,2398346971400487747601),(1116,85769423659067),(1117,842268248410013742),(1118,133606502391978),(1119,1585329197751664657),(1120,133605830910133),(1121,1288079525166702606),(1122,11142315338119512449038),(1123,747786512751789650465547075598),(1124,127556637810823),(1125,8965991420966902775942),(1126,1771099123350428139534),(1127,123617277192009961460531234),(1128,37781330209935160945033242),(1132,1771099121151404851214),(1133,2398346971950243561486),(1138,103366643761299),(1139,3514721),(1140,2892097),(1141,176478126571600),(1142,37782510945682611908247581),(1143,3579082725447916797974),(1145,3579082729848245289008),(1146,707150362641645626),(1147,3383643),(1148,3579082724901046837265),(1150,2580767),(1151,129203220398110),(1152,80273610948732),(1153,3579064711052628934726),(1154,10604142622),(1155,581900130890490747562029564038),(1157,1094477526070509718),(1158,1491008),(1159,12215107614),(1160,3547439),(1162,1491068),(1163,100617260753046),(1164,2892119),(1165,3416445),(1166,100617260572822),(1167,14315123807345938333762),(1168,16309330098),(1169,103366643826827),(1170,2892079),(1171,1589814654229069838),(1173,1982528),(1174,12214599767),(1175,100617126535310),(1176,3383631),(1178,3416411),(1179,133606435078322),(1180,2744607),(1183,127556637876399),(1184,100617059385486),(1185,936862534228893835),(1188,579410950266148948882554740762),(1189,1597606),(1190,2398328957551734079502),(1191,15369650290),(1193,13288988841),(1195,3481969),(1196,14631010397),(1198,58639839069350577686372486),(1199,14295900304),(1200,114363101986951),(1203,3023211),(1205,2398346977998698528794),(1206,102816753819802),(1208,55314813283370765346365466),(1209,1094477526070542490),(1212,12214730839),(1213,2398346971951317467150),(1214,103915862761628),(1216,873796744135131270),(1217,2398346977999235399706),(1218,129207784136843),(1220,842269349196734606),(1221,1058466322848465038),(1223,7600878300365559554063),(1224,10551929466763308425241),(1225,8412701700842472407194),(1227,1026919682631098536),(1229,32644945066126123295170586),(1231,1445717610041507888),(1232,96218677321870),(1233,124258304204935),(1235,8412701696994047139994),(1237,8670987639222433071242),(1238,95667175825457),(1239,79169199677487),(1240,14020088508102268911676),(1241,13577366650333239574576),(1242,702630265642000443),(1244,99517681959056),(1245,837728358858350635),(1246,37782510941179012280967216),(1248,119310837670022),(1249,1099011914909311159),(1250,1022417731398590602),(1251,1094498968963555482),(1252,6715263390866586460175),(1254,2914878330610391531537),(1255,120410617782426),(1256,1288077324264357913),(1257,1094498968359362743),(1259,37783101295536166142435376),(1260,14027399334),(1262,1292566082363932698),(1263,8634067138824709456076),(1265,986391685037965471),(1266,13356005721448725102666),(1268,133606435012778),(1271,3579064711049407315982),(1273,12765709902292852490266),(1274,114363102093451),(1276,3579082731499056414746),(1278,8966176068551893532811),(1279,8633913992245169840270),(1281,133605831123154),(1282,819708464737247286),(1284,101167352111254),(1285,7158124910807975280774),(1287,15168102569),(1290,111225344855148633803726895),(1291,15680295474736128606282),(1292,1585329197751697487),(1294,7158165463545855164550),(1295,927820692370874383),(1296,37783101309056311880015901),(1297,4169450606599229603919),(1298,1288077325875011610),(1299,133605830877365),(1301,34156139337732942140547119),(1303,94904624852840169098043423),(1304,133604757135541),(1305,85769423691837),(1306,34155733486838174628380719),(1307,3579082725451138416654),(1309,3579064711052628901902),(1310,1089991520239968395),(1311,193528878342224),(1312,8670992145571644792974),(1313,1288072926217846801),(1316,7158165463548002771082),(1317,1630427866926506058),(1318,52780920610863),(1321,2951834876848101343249),(1322,4169319985712931749905),(1323,1094475876803010707),(1326,262473514573395310948597170186),(1327,37782510941183410327478320),(1328,2398346976348290105366),(1330,129207784677578),(1331,1058470169796755610),(1332,1058470171944542412),(1333,7158129430352400441490),(1336,134155989614649),(1338,13577366650333239771216),(1342,199567870754904),(1344,1585329197751664719),(1346,14020088505352482938909),(1347,15167774855),(1348,56523849801464234482458638),(1350,1585335794821431325),(1351,1441237647028060207),(1352,4612122917624860860447),(1356,777500098112323837167787278395),(1357,3874194599633979097127),(1359,1058449279075877039),(1360,1094477526137757862),(1361,1022417731935420554),(1362,1044959370579132584),(1363,1072111691360620170398830813226),(1365,1585320400987488281),(1366,1072082975572320985181528924174),(1367,1441220604597854264),(1368,1597526),(1370,1441220604597854256),(1372,842273746773524627),(1375,114363102224523),(1376,1058470171206344843),(1377,123616834470152191827386402),(1378,1288077325875011598),(1379,1053955570891857998),(1384,13577312602188029493265),(1386,837756402579406875),(1387,14631223386),(1388,12322934001327489499150),(1390,837768498281513018),(1391,986391134678106271),(1394,7158183480145401471146),(1398,98967590600768),(1400,788217355763310656),(1401,810742502202245148),(1402,124258639724678),(1403,133606434980006),(1404,133606435258534),(1405,102816753819818),(1406,101716571013289),(1407,15167963207),(1408,121510666330258),(1409,6862977020473640075402),(1410,842269349196808334),(1412,119857237205085),(1413,1441253593973268539),(1414,1053962166686457949),(1415,8634062630277010899082),(1416,15167963241),(1418,71032804604059206437519502),(1419,1053929182612791326),(1420,124256626532487),(1421,792729753027223687),(1422,6457072074813548388382),(1423,1026919682966642856),(1424,601694174053664785228046057536),(1427,129758144512139),(1428,128105386918038),(1429,1032512722968162813316231036954),(1431,109412398870107956040917039),(1434,8966144560396730990760),(1435,101167351849095),(1436,37783101309056312685486140),(1437,1094475325906346131),(1438,73448995838140904985714752),(1439,13356005721448725102634),(1441,8707921672960638042284),(1444,932341339932188702),(1447,101167352135855),(1450,8634098664021563957402),(1451,824246153319178382),(1452,37783101309056312416796689),(1453,7158160953350030549130),(1456,7600770212331275804806),(1458,124806650757288),(1459,8412557571359201657000),(1460,1026919682631073959),(1464,1012654900665982928595003260938),(1465,990912328102273181),(1466,68915671624569631903293594),(1467,1053944574902657067),(1468,1094478076094898346),(1469,7600896314764337471503),(1470,1094477526137757831),(1472,824246153117777944),(1473,824254950485975175),(1474,129207784317098),(1479,66195846802871445708161179),(1480,86869069873182),(1481,8375664084311025746090),(1482,124806986391724),(1483,15704367200),(1484,846779546028318867),(1485,87421711024144),(1488,932332544376094859),(1495,12987489698379715059800),(1496,1094498966815842487),(1497,133606435012781),(1498,1441214007528095791),(1500,197919140020263),(1501,2914801762269296582678),(1502,1288072927291629590),(1506,122408351372412926619615298),(1508,85769423954013),(1509,1094498968963342483),(1511,14020579451587936239676),(1513,981886981669904411),(1514,123315045737123898500644930),(1515,86446239720610822038478870),(1516,1058470171944280203),(1518,1053944575707963435),(1523,124257096310953),(1527,702640713217220636),(1528,114856586921469712085499964),(1529,128653061865561),(1532,1067482319471222954),(1533,7158178974346951868550),(1534,101167352119471),(1535,1585335794821455960),(1537,68915671633582329186009230),(1538,1058452574858985606),(1539,1058466873409659027),(1541,11584848044703789326362),(1543,1058460275534078091),(1544,71032730817082911062605962),(1545,86321394483224),(1546,85768417288256),(1547,133605830647955),(1548,11585361481450796834863),(1550,986402128519151755),(1551,990912328505090187),(1552,1058460275534192779),(1553,13577312604388730609711),(1555,3772978839979452278384916831936566),(1556,133603750527158),(1558,56221765695341432974786608),(1559,100616723611694),(1560,73450656274819710700585128),(1562,3529448790201314456593888015032379),(1563,95662813470735),(1564,981897974974726225),(1565,109412398870107956041179215),(1567,127556637876270),(1569,819738702581866553),(1570,37783101309053562094321711),(1572,7600900817820719300686),(1573,7158178969948368552070),(1574,175928303386672),(1576,6125797787819870336855373083172906),(1580,1288072926217814033),(1583,238046347968526),(1586,11806790006114720686140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574723 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c2cb86050049 0x5f418684c70042 0x172c30388e702fe 0x1c3c10886170c3e) (w 0x57c10f87050a8e 0x1c1c38f804102b2 0x1ca425887110e26 0x1c745848499025a)) (q (w 0x1caa010c0f9093a 0xc3c101851b0a3e 0x126409685470e1e 0x2fbc07c849d1612) (w 0x16c439186170c0e 0x9f41a4861d12ae 0x1ca4388802d05d2 0x1c74010800b0d7e))) (q (q (w 0x6c38b40cb8e4a 0x49c3828a4300de 0xd2430b85cb0196 0x19ac00586bf04fa) (w 0x1264300812d0042 0x1c7407c849d1612 0xb417487110e4a 0x1c5c27e806e8017)) (q (w 0x300c0f98af28043 0x2240f582fb1312 0x29543bc86bf00ee 0xb439287210042) (w 0x32e0058705075a 0x1c7406584130041 0xa7403740218e4a 0x1e3c33b806e8197)))) (q (q (q (w 0x23dc4f9871b02b6 0xeb4394871d0c2e 0x2640f540f98016 0x1c5407c8a8f0a56) (w 0x8401682e90e22 0x2c12010c02d05d6 0x4b44b68099014a 0x1c5a04cc02d0042)) (q (w 0x1bc17f801b0216 0x7ac459861f11ce 0x1c44392866b0132 0x1e3a04cc02d05d2) (w 0x84096896d0196 0x19dc09440cb805a 0x17418f8187067e 0x2c065809900c6))) (q (q (w 0x84096896d0f1e 0x6440374021805a 0x1c92010c021005a 0xd1430f88e70116) (w 0xba438e806f05fe 0x1c440108547005a 0x19ac29680248117 0x1bc04587170036)) (q (w 0x67a016c02d0e3a 0x1ca41e383c912b2 0xe34233863280df 0x21c454084b1095a) (w 0x1bc38b84131432 0x187c498891b11ce 0xb410886170c32 0x2c1d680210a8e))))) (q (q (q (q (w 0x1c7439287290e22 0x26e2005c7130e3e 0xc5c1334021836e 0x2940ea818705ce) (w 0x22cc4748a80805b 0x22e5fc851680df 0x257417182210571 0x32e19582ca8133)) (q (w 0x220416982cf11a1 0x1b7a07cc32b0196 0x2abc1a4886704fa 0x19c42b9875a8217) (w 0x2404330861509b2 0x36606c857e8253 0x5860d380a50b91 0x2b420c8c29906fd))) (q (q (w 0x2e1454f419f8c7e 0x16920e5c2230116 0xc6460841d58b22 0xeb424e8a3683e7) (w 0x124a108c49b092e 0x172c1d68663147e 0x844096817f0ef2 0x87e15d89168423)) (q (w 0x2ae2123c10f1411 0x92c5c9425183ae 0x75c1308b4f0636 0xfdc27c88a284b3) (w 0x1b2c017841709ea 0x171c13f82d7075a 0x1f8c0fc8b670496 0x98413488ad00ee)))) (q (q (q (w 0xa743ec81a90fb6 0xaa611187e703ae 0x105c62c89390b01 0x287404781fd0d96) (w 0xaa45048b3701e2 0x6a457887db0e66 0x22b43f187d9053a 0x7f611187e703ae)) (q (w 0x35c5c189850eb5 0x7f448b85e104b2 0xbdc06941fd8446 0x98448b85c715da) (w 0x1745a78afd03ae 0x2504578875b1282 0x111c214800480bb 0x9341d680af117a))) (q (q (w 0x3c03b85c704fe 0x157449540af8e66 0x1f740578aed0586 0x2bf402e811301b6) (w 0x1ef40eb894104c2 0x17648b8b4f03fa 0x1d6c06d89371255 0x17648b805d044a)) (q (w 0x1740198af71255 0x2c8202ec1d7122e 0x2ff41308b1903fe 0x93445e40af83ae) (w 0x2bc0fd8b1f15da 0x1f8c57c84d30532 0x1e1c495805d03ae 0x2be0cf810480bb)))))) (q (q (q (q (q (w 0x67e2a1841f0fc1 0x1e426586a30fbd 0x7f610187eb167e 0x1e41fe849b0fbd) (w 0x67c27c87eb127e 0x75c0fe826104d2 0x1743ee81ab0fca 0x255c2e6868101b6)) (q (w 0x245c07881810ba2 0x2a4051875b0542 0x1e1c05587331256 0x259c53a40798fce) (w 0x24fc27c87eb167e 0x1d6c58c802f0996 0x75c130872d0406 0x1f9c02e87e50f0e))) (q (q (w 0x175437d87dc833f 0x13e456880af0d3a 0x2be36587e70e66 0x24c434989b30fd5) (w 0x2bc49f8377020a 0x2cf402e87e504d2 0x105c3c381d71256 0x1b2c03c87db0fce)) (q (w 0x24ac59e8457033e 0x1f9c20b878703ae 0x1e636580790fb6 0x15fc3f5847316b1) (w 0x2d3c2a986cb0fc2 0xa245f381fb03f2 0x24ac02e87e50fce 0x99413489410486)))) (q (q (q (w 0x1e1c0eb8079015f 0x1e403b80ae80f3 0x2d3a03cc78703ae 0xa04576829905f2) (w 0x1e4495878704fe 0x142462f8688815f 0x1f943f387eb0a42 0x2cf439980770406)) (q (w 0x132c48b80f100ba 0x24ac3ad82a115ea 0x99404e82610e5a 0x1e4057854b03ae) (w 0x4d438840798f0e 0x41643788c4815f 0x120cfc28b169d 0x119424241ab95ee))) (q (q (w 0x120fdc641126a 0x1f43d441fd8a92 0x2e438741ff8d8e 0x88e2af80048173) (w 0x16ca112c6a50009 0x9365a78bfd0532 0x96609f832b0619 0x1214ec3b7103d)) (q (w 0xa6400242a9917a 0xa6e14d80048533 0x1215cc5690009 0x156400242bb8ab6) (w 0xb2e2ae80048587 0x12169c4d30009 0x151426a42d79196 0xb9e2a9800485c7))))) (q (q (q (q (w 0x12175c5570009 0x10dc00242fb8aa2 0xc0e21c80048603 0x12182c5450881) (w 0x1554002432d8876 0xa7e14f8004876f 0x121dcc5670009 0x274c00242a18542)) (q (w 0xfb64e38004879b 0x12214c9fd0009 0x28c400244379216 0x10ee44580048873) (w 0x12220ca570009 0x1dd400244478ee2 0x11b654c800488af 0x12269c78b0009))) (q (q (w 0x230400244d58f3e 0x14263ff800489eb 0x1228bc7830009 0x270c002451b96fa) (w 0x14b65bc80048a57 0x1229ccaa10009 0xafc00243af875e 0x15264578004857f)) (q (w 0x122a8cbb10009 0x289c00245539796 0xdfe1bf80048aab 0x1221ac4350009) (w 0xa8c002455793d2 0x15665d980048547 0x28f22adc6a30009 0x305c002455d8a8a)))) (q (q (q (w 0x159e37380048abf 0x122b4c8b10009 0x30a4002431d863a 0x16064b980048aeb) (w 0x122c7cb350009 0x30c400242a7854e 0x11f623e80048b23 0x120f4c1e90009)) (q (w 0x7c400245a395f2 0x35606a800483e3 0x122d2c6530009 0x74c00242c18582) (w 0xb16162800483a7 0x1213cc2790009 0x280c00245a99242 0x15162a285788b63))) (q (q (w 0x12066c0cd0009 0x644002442d885a 0x81610280048323 0x121ccc3990009) (w 0x144c00240d981b2 0x15e659d80048a27 0x122a7c54f0009 0x93400245b3926e)) (q (w 0x93645c87d0800b 0x20f441d820b0569 0x28bc3f245bd8f8e 0x171e3ef87330f7a) (w 0x21345cb832b0bad 0x312c18f45d79092 0x11cc2bf45178a2e 0xa0413f80108bcb))))))) (q (q (q (q (q (q (w 0x17c602f882a8bdf 0x1f943ed82d10e21 0x1f7c2de81ea85a3 0x15022dec1c303ae) (w 0x11e444a41dd83ba 0x92c19e46039322 0x72e16981ca867b 0xe9a057c0af0fbd)) (q (w 0x9c44cf439d873a 0x7dc0e043a7976a 0xdbc271823e83ef 0x1f44227872486df) (w 0x183e0d38af4889f 0x521b7c4e106dd 0xdbc17e82f9172a 0x151c4da87ea802b))) (q (q (w 0x14ac2b5876686df 0x6fc0de84e109ce 0x197c0f544e78372 0x15b432f87b28a57) (w 0x253a309c4e309c2 0x14460df85a90a22 0x2d0a2d4c5fd0f65 0x13960de84e509c2)) (q (w 0x1446309865f0a21 0x139627184e109ca 0x30d427184e10a21 0x1f343c084e510a2) (w 0x6e457687fd09ae 0x215442281bd037e 0x3820dcc5a909ce 0x1cc4105897b0656)))) (q (q (q (w 0x24140f888ff1722 0x3c439986c104de 0x2d241f881eb00ee 0x157418241bd81b6) (w 0x45a0dfc3f103e2 0x257a26bc0db0036 0xaf44a182ff000a 0x1606d8305087a)) (q (w 0x9c429f8aa70d39 0x1d1c27c85210656 0x82c17f857f0e96 0x145c8873303d6) (w 0x16ec21e830508b6 0x36c15e81bf0e62 0x1416d8168800b 0x2d244a08359057a))) (q (q (w 0x11320b4c1b901b6 0x13f401981c51482 0x2d244a08169022e 0x22940de416981b6) (w 0x5a41ac80ad080e 0x1418082bd078e 0x11360dc890509ae 0x9bc1cd812d12d5)) (q (w 0xf1c1ac86c1037a 0x2e440b481eb0416 0xe042be87050652 0x1ccc0028905089a) (w 0x135c15e81bf0e62 0xeea0b4c1b901b6 0x1418081690122 0x241426b82bd06b2))))) (q (q (q (q (w 0x229420040058372 0x4fc40041698122 0x1b4c3648bd7037b 0x1ef40de888084df) (w 0xc041ba41bd8fbe 0x84c02882e313b2 0xac27b83591316 0x6ac1e840518372)) (q (w 0x10f418283710427 0x13dc0d3802b00a2 0xdfa194c79901b6 0x158c19443d185ba) (w 0x1c6c1058c0a8803 0x122c3ef883b0f8e 0x4c42e68609126a 0x22dc0de444d871e))) (q (q (w 0x5dc0c7832304de 0x18420081eb089a 0x3c41d683c900ae 0x2c0400280d30856) (w 0xca40df843d08ba 0x24420341bd81b6 0x16e44af80ac84df 0xca406d81bd087a)) (q (w 0x6f619481bd04de 0x4ba137c059080d 0x101c2048077098a 0x16e40f5886f015a) (w 0x4be0dc8168815b 0x127405686c50cd9 0xf1c097826f0932 0xbfc1d183fe815b)))) (q (q (q (w 0x1dc23188d882d3 0x7ac0b483b7080e 0x2b42be82ff0b72 0x3c4180812f10de) (w 0x6fc00280d306b2 0xf1c2dc81eb01b6 0x15ac0dc8329037a 0xe43de40ad804a)) (q (w 0x38434780c50d96 0xe0443784bb0172 0x172c30b85570372 0x28c02d818103d6) (w 0xf1c1ac80770122 0x123c1e383590736 0x3143f241698372 0x1a3c05c80e11366))) (q (q (w 0x155c60f840910de 0x172c4ab86170776 0x53c0f5817d0ba2 0x4b416d805900be) (w 0xd6418081690932 0x942b581b9078e 0x36c00280f1037e 0x7c41c740b9815a)) (q (w 0x7c20b4c3f1031e 0x151c18641bd87e2 0xdfc3ef87c70516 0x15fc4ac84e9090e) (w 0x6f40c7813105fe 0xc1421e845b0856 0x17540b441318b76 0x4c618281310cba)))))) (q (q (q (q (q (w 0x4c430685d302d1 0x9a41584131860a 0x25040eb82650be2 0x2f5c1c781eb00f2) (w 0x174c0c08077037a 0x5a630386170c1a 0x171c137c9ad068d 0x94c2e583230c2e)) (q (w 0xa2c2998bd700e2 0x7ac14281930022 0x2afc0c8837f1582 0x257c27485011286) (w 0x5a40de82ff0afe 0xdc422e845b0262 0x16ec580843d060a 0x45c00280f10172))) (q (q (w 0x6e405680db0066 0xd6417f8a1c800b 0x2b40198117000a 0x151c3de400581b6) (w 0xc4028407186de 0x1406d81190066 0xc4003821280a3 0x1408c802b0066)) (q (w 0x14421e8371060a 0x2ac497400581b6 0x10f41e3839a8057 0x250a018c1b906b2) (w 0xc41b68371066e 0x2ac50582db0056 0x1408a80db06b2 0xb7427782ba8057)))) (q (q (q (w 0x239c1fd83e480a3 0x2b630e861f12ae 0x2934342844f1079 0xfe205cc347176a) (w 0x2b405c86ed0612 0x13cc15d84f90516 0x1faa056c0710812 0x1f943f387bd1442)) (q (w 0x29342eb41178fc2 0x187c47383fb0f92 0x35417481170172 0x1c402880ad09d2) (w 0x7ac012842b080e 0x116c06d81bf0812 0x2294180802b021e 0x140c5800b06b2))) (q (q (w 0xfec41a40518372 0x187c47b88e7090a 0x256408b80b90c2e 0x1441d6840900e2) (w 0x7ac012842b0016 0x43c0c580db037e 0x2294180802b000a 0x1c42028c1b906b2)) (q (w 0x15ac02840ad822e 0xc1426a4051804a 0x36c0288b150792 0x60c0dc83590842) (w 0x5640184051800a 0x36c028895f087a 0x2c442684031800a 0xf43b7866108f2))))) (q (q (q (q (w 0x36c3cc8b81138a 0x7ac0128005022a 0x284018403d8056 0xc60028409007a) (w 0x146263891908e1 0x1be438185730dd9 0x11e45f987c50dde 0xac411940b98d0a)) (q (w 0x25640c5817710de 0x192c44286630986 0x117405c84710ca2 0xddc21e8b0100ae) (w 0x101414889f50806 0x94087842b01e2 0x36c0df80a103d6 0xac00280311842))) (q (q (w 0x142c33f8ab480af 0x100c1d68b97109a 0x21243f082710142 0x36c0df87c90416) (w 0x15c423802b03d6 0x15e00280311842 0xa405f818b00e9 0x6404d84050806)) (q (w 0x1984141803d083e 0x15c3b781b1035e 0x36c1ac802b0062 0xa60028115021e) (w 0x14a015c37700a1 0x11a018c9b30cd2 0x14014803d8bfa 0xa620f8030800b)))) (q (q (q (w 0x42018c1b906e9 0x6e425d40118372 0x15e0dc899280a7 0x1ab203ac1b90735) (w 0x6e45ba40b98372 0x36e0dc81ce81ab 0x269a08bc1b9132d 0x6e418e41198372)) (q (w 0x5a60dc81c08263 0x16420c1c1b90b1d 0x6e42df41918372 0x6c60dc8b1e835f) (w 0xc620dec1b91149 0x6e402541bf8372 0x7060dc8b688097 0xeea0e7c1b90af9))) (q (q (w 0x6e404c42138372 0x7ce0dc81f28133 0x7da119c1b90bdd 0x233c1a241b98372) (w 0x19b425787e483ef 0x200c24c849d0b42 0x1aa129c84f0ee6 0x174c05a817f02d6)) (q (w 0x2ee412d406b8b6a 0x16bc33c806b0bf6 0x1494291862f0bba 0x112c2a0854309ba) (w 0x7a059c2730166 0x66401380c903aa 0x96c0c0817f016e 0x24442ea85b7155a)))))))) (q (q (q (q (q (q (q (w 0x22fc26280b30d3a 0xb540e340b384e6 0x3240f185950bce 0x5fc05b8199004e) (w 0x17542db825b0302 0x9cc059866d1222 0x2ce2b787f0804f 0x1142fd85b50169)) (q (w 0x9cc10688cd019e 0x1ac2d3803a808b 0x150c12081ef023a 0x60445f84c50a82) (w 0x239c34980b5016e 0x17ec44685b50ba6 0x169c035403b84e6 0x22fc262811d003e))) (q (q (w 0x7e2e988e70302 0x1a1c035c9e5101d 0x2da05ac353069e 0x81c05a85b5003e) (w 0xd7401d825b019e 0x9cc013835f0006 0x7e03b80450007 0x9e1a8834f012d)) (q (w 0xee1a8834f0265 0x68a022c2d303e5 0xf142ab855b037e 0x2cc3d2834b05a6) (w 0x279421f8688812f 0xd4c1a5834f0656 0x201c05987a50fae 0x1efc04b8803101e)))) (q (q (q (w 0x1e943f6801b03e2 0xd4c03540978166 0x1fe443886410d02 0x16c2035c34d069e) (w 0xe7c01880b58602 0xf041e584d903b6 0x156c50785550492 0x25c035880305a6)) (q (w 0x201c05987a50696 0x25e0ad81d280d7 0xee01d84a30981 0x1fe420984791205) (w 0x1bbc403834f069a 0x128c0fd803a816f 0x1fe440788710826 0x1fd41a7834d03e2))) (q (q (w 0x2cc3d2880700d6 0xff4581403b8fe2 0x1554124842f0306 0x75c16982a30662) (w 0x1dc1be8734819f 0x47626c85c90af2 0x1ac3fa8351069e 0x1e9400d803b0f7e)) (q (w 0x86400841338166 0x155409980a31282 0x2cc3d281d7141e 0x11c40dc85e48267) (w 0x1934078829905ce 0x2e543418a09169e 0x250410182190a1a 0xd4c1a7834d0146))))) (q (q (q (q (w 0x47405987a506a2 0x75c06788030266 0x1ac3fa8351069e 0x1e9400d803b0f7e) (w 0x203a067c7f10166 0x95c54d853f0a42 0x1a2435e89110d26 0xd4c1a7820b0a1a)) (q (w 0x1efc1b0835d06be 0x2cc3eb82710076 0xa8422b411d900e 0xf241de84d90062) (w 0x15541bc8a0f0492 0x1e2408e880305a6 0x1e941a5801b019e 0x1fe2059c7ed0166))) (q (q (w 0x1964321880710e2 0x1efc03587f5004e 0xd3c1a680b30076 0x1fc40c480b6804f) (w 0x190449a83db0e26 0xd3c1a687f910e2 0x1fd401d87bf06a2 0x1cd440380b300d6)) (q (w 0x15ac3f84027804e 0xc0c2d84027804e 0x20c09e817e8077 0x9c0798b7080d7) (w 0x2de24480fc8167 0x140c10582d10fd5 0x5cc29640cf87e2 0x476443817e81e7)))) (q (q (q (w 0x29a41e283e90519 0x87406d81a28267 0x24c0c340db844e 0x18d45058c368127) (w 0x5f209ec0770ec6 0x225c22a416b93ba 0x60e1dc82ca82e7 0xdea0dfc6470e11)) (q (w 0x6f460741d5804e 0x7be0c5872483c7 0x155c169806114cd 0x245c0f541f3844e) (w 0x89e5bb850c83f7 0x2ddc10482cf02d5 0x1d1c096856d040a 0x57412687250fa2))) (q (q (w 0x5ae0a581550fce 0x8145bb88a10411 0x1f4406e80d7025a 0x52c3f3815d0e4a) (w 0x8e40f5816b0f6e 0x5ae2b7882e8297 0x52c48b82418f6e 0x7aa06bc0dd01ae)) (q (w 0xcac1cb893f16ee 0xc4433838109fe 0xf3c24e84610ac2 0x126c24b82cb05a6) (w 0xcb4150855b139e 0x1f4406b800f002e 0x5ac3db82390fce 0x1af411381ea81bb)))))) (q (q (q (q (q (w 0xe0427f86b1127e 0x127402983ad0b0e 0x5c269849b161e 0x217c2b084cb001e) (w 0x219c195855b05a6 0x35c19682a10596 0x17ca0a5c7d10fce 0x167c1a3834503ce)) (q (w 0x52c12041e7910a 0x5e406e8ad50472 0x90409286c281bb 0xb5c196822305a6) (w 0x3c00b80090472 0xa8415340d781ae 0xcb40b587b70882 0x8e406b80dd0e8e))) (q (q (w 0x212434284c281af 0x1f44213886681bb 0xa2c1508bfb0862 0x3c00b8009123a) (w 0x42441780d7107a 0x21240c488b50e4a 0x15e2084c0d70482 0x23ac557412583ae)) (q (w 0x1a1452f414b8946 0x20f40c589ad1092 0x4263f3810901ae 0x1abc25584350c31) (w 0xcac0848725026a 0xa84092886705d2 0x20f43f3856b0882 0x20bc4bc882f01ae)))) (q (q (q (w 0x21243428bae8213 0x44c2b581d2826b 0x20bc08487d102a6 0x7aa084c82f12f2) (w 0xbfc524416b969e 0x89e150800f002e 0x172c3318bff10cd 0x1bfc417868513a2)) (q (w 0x1d1c06b883d044e 0x8e612088490212 0x165a120c0270bfd 0x9c4024257804e) (w 0xa1601386288507 0x247a146c0270c59 0x9c3174291804e 0xaee01385dc8563))) (q (q (w 0xada168c0270b19 0x9c35042b7804e 0xb7601384b685ab 0x29a0b2c02702c9) (w 0x9c14940a7804e 0xc0e0138bc48527 0x15ca182c02717a9 0x9c0214309804e)) (q (w 0xc66013850e8087 0x8a09dc0270275 0x9c23d4023804e 0xca60138604863b) (w 0x167211dc0270475 0x9c2ed4337804e 0x9e01384ae8697 0x160204cc1570131))))) (q (q (q (q (w 0x28c33040f381e6 0xb608a802c869b 0x126a04cc0070131 0xf1c0ac8c1d000a) (w 0x8242748a70869f 0x2ddc230844708be 0x1b6c2ab8213080e 0x164392824d065e)) (q (w 0x126c096805f029e 0x1f9c1e388090926 0x1d1c1f881f10fa2 0x6f44fa4209869e) (w 0x1d1c126832f0db6 0x7ac09680130fce 0x2c5c070424d85b6 0x2e5c263846902fa))) (q (q (w 0x185c30f85cb11ce 0x940f58bb50e56 0x1ec00140e18a8e 0x1b2c3f287330fc2) (w 0x102443780e10007 0x4c2ab84030426 0x17c09683c70082 0xc040a7824d00b2)) (q (w 0x7ac1f881f1069e 0x107c00140e185b6 0x1d404883990d96 0x10400987e100f2) (w 0xe3f383c7069e 0xd8c05f82430455 0x4bc03683a100ca 0x4c04881bd03c6)))) (q (q (q (w 0x4c03a4065878e 0x10242f5412f878e 0x21320f1c38107fe 0x78c5cb87c900d2) (w 0x26b40f583f103e2 0x4bc03b80a309aa 0x12741f881f100ca 0x126424d83010006)) (q (w 0x4ba032c36b078e 0x1961a780650aca 0x231c36c8253108d 0x2ddc5ee888d188a) (w 0x26b4137897b0c2e 0x126424e80770122 0x14a403a81eb078e 0xc44a1807107d6))) (q (q (w 0x4c0328057039e 0xc0400183f103e2 0xd3c1e384990936 0x1641e388748007) (w 0x31143e740578006 0x1963de87d10faa 0x185c2628c650fc1 0xc34306860711ce)) (q (w 0x1274096820900ca 0x25040f5855700e2 0xb2c145840900be 0x100c1f3803108c2) (w 0x15c00983c700b2 0x7c4007814f0246 0xc070834f07e2 0x6f40c940038b9e))))))) (q (q (q (q (q (q (w 0x5640a784030026 0x257a02bc3c70146 0x28c2018057003a 0x309c3db401d878e) (w 0x15e4868453122a 0x4c051801d00e9 0x107c00f401d878e 0x1b1c01c87a0803f)) (q (w 0x1ed400f87b68073 0x7ac2b787af0d8e 0x940978091003a 0x4bc050890f0006) (w 0x16c2a285570006 0x7e1e3800f025e 0xc04166849d1291 0x16c109803880b7))) (q (q (w 0x7ac009856f0f42 0x57c0a7812d003a 0xc02c802502b2 0x7c02f83c70aae) (w 0x241a001c0250ad6 0xc0d38003180e 0x4b408e401d8c02 0xa7c17486911512)) (q (w 0x1f540f880890fd6 0x1d0c2ab8442803f 0x794480815f00c2 0x80c49a858101e6) (w 0x70c5de87ab0b9a 0x152429c851b01e2 0x2241f88179003e 0xc1c0f587d503e2)))) (q (q (q (w 0x146c16282e0803f 0x7a400f4039853e 0x2984078891680b7 0xc6c2c08323025a) (w 0xbe417e8781042e 0x1fac14f805b05d2 0x2a8c289401f803e 0x10dc0e9815702a6)) (q (w 0x1e3a02dc01f0e96 0xb14480833b02ae 0x1d614f8113022a 0x1e0403a809700b5) (w 0x7c3a582f905fa 0x7ac34885f480b7 0x55c19082030442 0xe40e189010646))) (q (q (w 0x16c22085390a36 0x1fac14f801f0e96 0x55c0a18070803f 0x1d61d9820e80b7) (w 0x13e185804f0619 0xafa048c9bb0fc9 0x15bc3f9409785a6 0x3862ba81a28143)) (q (w 0x1e9c19889ab0461 0xd5c1aa81a70ada 0x156411440f38346 0x3cc07083310462) (w 0x68c1ab8355034e 0x3ce2b58ab081c3 0x386070861b0581 0x3ae07582f7058d))))) (q (q (q (q (w 0x1d4a091c4130421 0x2860d180e10142 0x2a04157839502d9 0x185c33183470692) (w 0x4be10f8a0881c3 0x6b446d823d0b11 0x172c30b80c7119e 0x50e0c085cd1236)) (q (w 0x7aa0a9c2d31549 0x7e40d8416d8b92 0x7aa0d1c26504ce 0x2c441a41cf813a) (w 0x78e38d87df1082 0x7aa0f2c21703d5 0xc9c1a341e992a6 0x9d42cc833683f3))) (q (q (w 0x9ac13686170cc6 0x2244c888db0b96 0x7aa104c32b01f6 0x214c10441cb8396) (w 0x3ec44987d10eee 0x83e09481ea8413 0x85e0bc8a910001 0x134210fc17103d5)) (q (w 0xba4149422989f2 0x8c644488348457 0x8f6118811b1099 0x5c1ab80a10a39) (w 0x35e06b8660849b 0x94e41d8b0d0cad 0x99e0cd819904b9 0x91a137c1a31411)))) (q (q (q (w 0xf7c3db424785fe 0x1ea43d0870d0f6a 0x175433181be8583 0x105462c807d0b96) (w 0x28ea163c56f0d8e 0x1054166c46908de 0xb6e08386c703fe 0x1ea40ff82cd058d)) (q (w 0x9ac0f342f78ade 0x75c097826e8617 0x9be0788970825f 0x65412c82e9033d) (w 0x9bc44085cd0c12 0x920cac13f0656 0x3842a1419f820e 0xca42b840e18826))) (q (q (w 0xc9c19280e11586 0x12844ab861718ca 0x23bc44e85d10b96 0x104c09f82c91102) (w 0x9be09781ea84b3 0xc3603b80f1025d 0x1342197c0f51165 0xd321a3c41d09f6)) (q (w 0x12c4262434d8152 0xc7419b434f8816 0xd3c1788599063b 0x38634980e0866f) (w 0x8c1d6864715b1 0x5e45bd82710836 0xd4620987550f96 0x38630b81f901c1)))))) (q (q (q (q (q (w 0xfb41808205012d 0x108c1ff41f985a6 0x18c2e443538702 0xa340a1435d9282) (w 0x11a423a84bf0652 0x40e08181808287 0xa360cc82b50eed 0x1c2a04ec09d0425)) (q (w 0x2540f5435f894a 0x137c26e8584812b 0xd2e1a5817e86c3 0xd8e48882670045) (w 0x319210dc21b022d 0x212419581950c7a 0x1fec40b8835109a 0x9ec1a4436f8f92))) (q (q (w 0x98417c821a84f7 0x29d413487cf17fa 0x75c27c85010a86 0x227418689ee8437) (w 0xd265488024861b 0x10b21bac59b0f85 0x219c0ca81eb0a62 0x7f430c437b82f2)) (q (w 0x1fbc411832b18ca 0x30e41ba837b0826 0xe0c2fb81ea83fb 0x1f3c5618c5105a6) (w 0x30ec0638333042a 0x1af448d8c6500d6 0x133c44289110baa 0x17b433686630cca)))) (q (q (q (w 0x177c2b884c50c4e 0x1f0c3e884a30002 0x1f043e587550faa 0x26f210ac2c902f2) (w 0x30da0cac1950b06 0x9423482cd061a 0x216c3bf881104b2 0xdec09f81951046)) (q (w 0x29d40264195842a 0x18ac15d838d072a 0xa4409d817c809b 0x6fc23b8469010e) (w 0xd3c256804d0bbe 0x255c47384c7098a 0x187c44285cb1262 0xcac63286170c3a))) (q (q (w 0x20dc40a8841107a 0x6543e387f70ed2 0x173c164836f03fa 0xb3c43e89f2809b) (w 0x32c461888107e6 0x32e09f841310ce 0x32c411813f01f1 0x32e08f8c3906ea)) (q (w 0x164a09dc2ed04f5 0xb4433d81ad0a5e 0x31e09c80c702ca 0x23ba081c0870205) (w 0x4ec08180c7033e 0x17544ab891b00d6 0x19b43338665110a 0x1f443d084a3098a))))) (q (q (q (q (w 0x1f2c3aa87d50f86 0x31e1a487ba80d7 0x24540a582cf0185 0x2b5c065806b018e) (w 0x3e43d7406b809a 0x1f2441a8231109a 0x12a026c04d00d6 0x7d2025c23306ca)) (q (w 0x197c198821b06ee 0x18e4011869c80d7 0x5c456e402384e2 0x283c1a8855503d6) (w 0x24fa061c7c305a6 0x15ec17f82790066 0x48c1758b4f122e 0x3aa035c17900d6))) (q (q (w 0x1c457a8b550572 0x34c02f804b0646 0x1724364872b000e 0x4bc4a0835d04c6) (w 0x75c035807700fa 0x1f5429087c302f2 0x1f441ba80c30f9e 0x7ac5bd80228097)) (q (w 0x30c3e787d50096 0x1d543e883750b9e 0x8e02681790f96 0x2b54025c34b0e49) (w 0x1ae532849880bf 0x14c50c8071046d 0xd8c34e407d893a 0x9c44eb854310b6)))) (q (q (q (w 0x1dc10840c38112 0x1274029805e818f 0x17e429877702f2 0x5e456a8bc90095) (w 0x2ca2025c8530eee 0x76c2d181ab0066 0x155412483cb180a 0xce1698a0f0ab6)) (q (w 0x250417586f1018d 0x2e40d8817104fe 0x15ec5fe8b4f0532 0xbc2e440c78a02) (w 0x31c49f8389000e 0x17a063c03303ae 0x824609405f80fa 0x19b40df840f0286))) (q (q (w 0x1b6c136826b03ce 0x12c19589cd12f6 0x1ddc429886716ee 0x12e1e981eb0112) (w 0x30c26d83630e9d 0x12c03ec41304e2 0x22402f85690062 0x9416480c703d6)) (q (w 0x13401185cf0066 0x23cc23488da8097 0x35c195872d04d2 0x249c50c405f90ce) (w 0x2d3a02fc05f0826 0x90c0a7801516aa 0xd744a082650b92 0x127425e805f00ee))))))))) (q (q (q (q (q (q (q (q (w 0x34a02fc1d7004a 0x69c5a7891705fe 0x17c4ef832d05d6 0x197c49f8377070a) (w 0x13fc1b6836b02f2 0xd3c0a184c280bf 0x9ac0f3866d037e 0x2ddc195897b04da)) (q (w 0x2243bb885310ce 0x104c16688908187 0x17ca061c0890186 0x1d41a2828311fa) (w 0x79c14786890c2e 0x19cc136826b099e 0xc14195830312f6 0x214c42f886716ee))) (q (q (w 0x30c24e80890eee 0x17c0f5808900fa 0xb24019804b0716 0x13401185cf004a) (w 0xcc426a820e8097 0x4c00b835706d2 0x17e1ad800d06aa 0xab4267804f0769)) (q (w 0xa1416a86730c76 0x14f425884ad0606 0x255c4738bcf0b0a 0x187c30386bd1236) (w 0x319430b86190c3a 0x207c411832b158e 0xcc025881d1032 0x120c01185cf00be)))) (q (q (q (w 0x4b43554023809a 0xb0c24b828b0ac2 0xca4028404b8446 0x4dc0bd80a703aa) (w 0xaaa027c083010e 0xca42e68ac30c12 0x14644e817d14c2 0xb5416e82ad08fd)) (q (w 0x17e2288411081a 0x75c2a5872d0edd 0x1d431c81ea80eb 0xcb402f89b304d2) (w 0x12742b086d508da 0x255c4d885850866 0x186430e86071236 0x2e5c1958c650c2e))) (q (q (w 0xcc4238849109a 0x210c3fd87c90906 0x13401185cf102e 0x1ea416d82c68047) (w 0x1440c780fe80bf 0x1ec40bc8497025a 0x2c2c2bf40758ea2 0x288c33684f9110a)) (q (w 0x13c02884691502 0x12c403a842b05f6 0x2ce4395849d095a 0xb4c22982c10a42) (w 0xcac02f87510f62 0x20a43d087b70f76 0x17e3d4811f004a 0x1d624e86a90199))))) (q (q (q (q (w 0x1f615f8205092d 0x168c27c82631859 0x1f41968c0503b2 0x1edc2ba8bd900ea) (w 0x1d63d087bb0656 0xc1427c838b047d 0x40423482571446 0x12c215804f00a2)) (q (w 0x1cac24e84ad0962 0x1d422985211672 0x1eec19587510f62 0x21c03b87a10f6e) (w 0x20a44c781eb0106 0x5e43d4811f004a 0x79c10181de8097 0x2a04395866d04ee))) (q (q (w 0x17c22984730a42 0x20a403b804b05a6 0xcac08f87b1004a 0x1e843d487b70f76) (w 0x8c02680250ade 0x2ffc61c404b8b9e 0x2604111404d898e 0x4c126404f800a)) (q (w 0x11c397400d801a 0x17e139802880a3 0x2a1203ac7c70d92 0x7aa03ec521096a) (w 0x2a40f540838392 0x29e0ec81ea810f 0x7aa054c8c903d5 0x9840f540a5814a)))) (q (q (q (w 0x31e11081ea8187 0x7aa065c25f03d5 0x2ac0f540a38146 0x23e04781ea8157) (w 0x7aa066c1cd03d5 0x8640f540eb8502 0x40628c81ea81f3 0x26aa081c9a103d5)) (q (w 0x282c0f5412384aa 0x4de57281ea825f 0x7aa09cca6b03d5 0x1cb40f5413b95fa) (w 0x52e5cc81ea8287 0x2d0a0a7cb8f03d5 0xa8c0f5416584aa 0x5e612a822c82e3))) (q (q (w 0x7aa0bdc56703d5 0xa5c0f541318262 0x6562a581ea82fb 0x7aa0b4c16903d5) (w 0x17840f5419f8a9a 0x6be0d781ea8357 0x18420dfc42f03d5 0x95424641c984aa)) (q (w 0x7562d681ea839b 0x7aa0ebc2550785 0x2c740f541a98352 0x77e58d81ea83b3) (w 0x7aa0b0c16103d5 0x9541b940998132 0xb601681ea83eb 0x7aa0fec81303d5)))))) (q (q (q (q (q (w 0x312c0f5420584a2 0x6e60dc81ea8413 0x7aa0e2c1c503d5 0x27fc0f5420f8a2e) (w 0x49609281ea8423 0x7aa10ac24703d5 0x9540a941a38346 0x11612a804482a7)) (q (w 0x7aa10cc34d03d5 0x2740f5421b86ba 0x361ad800c813b 0x1c20f5c4790049) (w 0x8ec26242218316 0x4cc532801c8447 0x5cc39f401d878a 0x5ce28f81dc8267))) (q (q (w 0xec0c881010061 0x5c40e281bf180a 0x4061698379003a 0x3c01d81f50061) (w 0x59629b81648077 0xa9421e81bb06e2 0x40401d809706fe 0x15d4169801d06f2)) (q (w 0xf2c0ac806a812f 0x54c0da81648323 0x48c1e0803109fe 0x15d416981f90322) (w 0x54e0cd828c8247 0x596290833303b9 0x1f9c365841f0929 0x105c28283f68323)))) (q (q (q (w 0x6d6368843300fe 0x12e4240830101d9 0x2e6c05640ed8772 0x3b410940ad8a76) (w 0x1b7c22c8a5281db 0x42a0dfc74b1046 0x6d436f41c58c2e 0xe0401841b590c6)) (q (w 0x7d6053879483bb 0x620fcc05309a5 0x1dac480876f111e 0x28c0e780770432) (w 0xeb450b860a8033 0x1c34029849308da 0xb2c265828b0086 0xdb41dc8301016a))) (q (q (w 0x10e3d387b10ea2 0x1edc363841f00ad 0x10c04e40538bfa 0x14c01282170f5a) (w 0x1e843d187bb0656 0x4043da87af0f6e 0x1442fe85cf0f4e 0x9f41f040438bfa)) (q (w 0x1d5c3648521044e 0x1463e787d50f92 0xa8419682a702d5 0x69402781fa80a7) (w 0x6c0018053034e 0x1f1a027c5c31296 0x362029c7d50002 0x6e40be82e70256))))) (q (q (q (q (w 0xbfc0b582990172 0x5b400280f901a6 0x252c080826f185e 0x15e2e780430b86) (w 0x3c40c085cb0389 0xa840b581fb05d2 0x1dc0e781330032 0x1e400d805300ae)) (q (w 0x10c2e7804f004a 0x3bc19e81768033 0x257c01084cd032e 0x86c55f8055017a) (w 0x844346882702da 0x640558215024a 0x10c2e1894b0202 0x26c08240198b9e))) (q (q (w 0xcb4153404380ee 0x3d2027c2a10882 0xc2c336405784ea 0x25e2e78096813b) (w 0x25c3da83090f75 0x1edc3d887a10f46 0x17f43d780190bfa 0xf240d2837e812f)) (q (w 0xde42aa803b0492 0xb4c022800d141e 0x25c00d80190b9e 0xf7415b84c2801b) (w 0xbd201dc6630d62 0x141c20e841911ee 0x26f4020813f0c2e 0x2c3441d8ab50656)))) (q (q (q (w 0x11642388630ce2 0x1924388849d09a5 0x2cbc35e86b100fa 0x132c16587eb0ac2) (w 0x1d6c150855b065a 0x1faa055c01b0006 0x2ac3ef8025042e 0x1f9c3f287e10cfa)) (q (w 0x6400680970f7a 0x2d615781648157 0x279432483ad07c5 0x1b2205ec6890d76) (w 0xd8c01380770426 0x1f542b083b9017a 0x156c19684cb0596 0x6c00187570542))) (q (q (w 0x1f2c3aa801904e2 0x14c01240278f82 0x25c3e787c9004e 0x9e05585cf001a) (w 0x1c8a029c1290edd 0x161c24e84b509a6 0xcac55a86191236 0x1c0a05ec84710c6)) (q (w 0xcac09680e301d2 0x233407880fb00e2 0x1b52069c28712f6 0x84c36b86df0612) (w 0x82c069807700f6 0xb2c2b083b9017a 0x5c150832d004a 0x9c400d800300a6))))))) (q (q (q (q (q (q (w 0x20dc18440178032 0xaa05ec13f17a6 0x1c0c203840901f6 0x63c0b389f51066) (w 0x10ac21e845d02ee 0x772015c06d004a 0x4c0de8405077e 0x185c19740138306)) (q (w 0xc4430586070bf2 0x127401580130516 0xc9419386570dbe 0x1dc03d832300e2) (w 0x1dfc42d8841004a 0x2f408d88cd12d6 0x114029820b047a 0x9c400d83f10bfa))) (q (q (w 0x173c01380170032 0x4e04b800d0156 0xac2015c253108d 0x128424f8329068e) (w 0xc9c32b8257035a 0x2140408319064a 0x25ac3bf885b1082 0x8f405e811b119a)) (q (w 0x304012802b0416 0x9c401380170026 0x2ac00c800d012e 0xd2441e40138b9e) (w 0x8e200bc7d10006 0x5c33080d7052a 0x173c009884910ce 0x1d2a009c0970036)))) (q (q (q (w 0x1d1c39f87450612 0x5e39887410e66 0x4e00c800d0026 0x18e4159839305a9) (w 0x1f841f283430b0a 0x266c25184a707ae 0x182c4ab85210b82 0xc3c30386b10c2e)) (q (w 0x3f40c840278416 0x1f9c3f287eb00fa 0xae00980190f7a 0x9a022c0530ead) (w 0x1b2c0c58071015e 0x1f843f587df00be 0xc3de87e70fca 0x11400980250ad6))) (q (q (w 0x6400680970036 0x62c0388064804f 0x14e3e380750946 0x4c00c87d50f9e) (w 0x16c4b5405f8006 0x15c085405b825a 0x19b429288851222 0x62c36f88bf0f1a)) (q (w 0x20cc381819d0e52 0x218c02d8ba1021e 0x1dfc42d884117ba 0x6413880030bfa) (w 0x121202bc01300be 0x1064232847514ba 0x2c344de8a5f083a 0x246c1b083091076))))) (q (q (q (q (w 0x2ad430b861911ee 0x9c402f80570656 0xc020801907e2 0x11945464041804a) (w 0x1c9432e866d07b6 0x26bc135818b03ce 0x15e19588530ad6 0xacc1ec85271135)) (q (w 0x141c1c8847503c2 0x297c2fa829300d2 0x128c1958057137a 0x20f44338b7710be) (w 0x17f402087770fa2 0x15ac00180130032 0xe4c54d4041804a 0x1cac1d384a9094e))) (q (q (w 0x82c19585f500d2 0x211c41a884d04e2 0x1043e48849172e 0x17f40228003004e) (w 0x25c00d8019001a 0x1a4c358802a804f 0x504038830e8057 0x181c0218b57025a)) (q (w 0x1f94048802b111a 0xae00980190f7a 0x9404d856b00a1 0x3c00d815516ae) (w 0x3404b80270212 0x1f543e780530026 0xac00981090032 0x3e0068097004e)))) (q (q (q (w 0x4c012856b009d 0x2f745f98bfe8037 0x239c15a85bd0416 0x22cc30b861f111a) (w 0x15e417482ff0386 0x3c00d856b0882 0x9408480190056 0x4c0068097004e)) (q (w 0xcac1158440801f 0x211c42682710ad6 0x3c3e4876d0fc2 0x25c0138109004a) (w 0x4c00c85fd001a 0x1cbc02587ae801b 0x3e00685fd0f46 0x8c47f401380ba))) (q (q (w 0x173c007800d0033 0x20a401240138026 0x1f6c3f0858b074a 0x3400987330037) (w 0x342e7800f0032 0x3401180788027 0x7642644019801e 0x127435c826909a6)) (q (w 0x2ce439587050d82 0x2c5c1958a2101ca 0x1cfc3a284130e96 0x1cc439987390e8e) (w 0x3c00680130032 0x8c00d40198b9e 0x5c00c800f001a 0x11c007c0130032)))))) (q (q (q (q (q (w 0x12434c40138bfa 0x15540908168802f 0x341698171043e 0x27c0d240198b86) (w 0x6e13781fb014a 0x6e406c89c103d1 0xa6417582e70362 0x30bc07c8b9502d6)) (q (w 0x2bd40b0809f0286 0x252c00c801b022a 0x3400985c3024a 0x1912009c5cf001e) (w 0x33c0c5886f143e 0x9e04681868047 0xcc3f280ad0fd5 0x1ef400985cf001e))) (q (q (w 0x17f43d187db0fb2 0x1ef2015c00d0b16 0x8e00687db0046 0x198c36588f7016d) (w 0x128c1d68a1911f2 0x283c2aa87eb0492 0x173c01187e505a6 0x162c3ed87bd0026)) (q (w 0x3c2fe87a3001a 0x8c01587de8047 0x1ed409187ac8047 0x47c3dd8309137a) (w 0x342fe87a10f62 0x8c13885cf001e 0x119432a402b8026 0x92452f8ab5075a)))) (q (q (q (w 0x155440a882309e2 0x1fbc1698033141e 0x207418488228083 0x343e188190082) (w 0x8c13880250b9e 0x1a9a020c02b0026 0xba428f8441164e 0x1f1c2518a351456)) (q (w 0x1f543e082d30066 0x2aac0c486ea8087 0x1a6c16c88e700e2 0x10c3e786390a42) (w 0x382021c4130faa 0x191c498891102a6 0x8a421d404784e2 0xeb41fa837708ce))) (q (q (w 0xb4c50785550492 0x1bf4381404b8826 0x11403885d905b2 0x61c0aa8159028e) (w 0x11e4233801700ee 0x11c025841304e2 0xac020800f0086 0x173c00980250046)) (q (w 0x2ad45ee82b4808b 0xb9444289110386 0x1bc54082e90cda 0x12c1388045009f) (w 0x1040078043008e 0x4c01280230056 0x1be418440458b9e 0x14623c88330aee))))) (q (q (q (q (w 0x2ed455a82210369 0x199c442891112ae 0x43c0288a810cda 0x10c023804b04e2) (w 0x8c0158041001e 0x14e2e78013004a 0x5c03f818d0891 0x104c138846700a2)) (q (w 0x3c02180470096 0x94011802b0082 0x1142e78013001a 0x12c029804f00a6) (w 0xac0208043008e 0x4c012802304e2 0x6200bc5cf001e 0x17f400b87b70b9e))) (q (q (w 0x20f45aa816a8033 0x9a407c8a5f002a 0x50c617821b0422 0x219c3308af5013e) (w 0x6c10a81150d0a 0x202400680190b86 0x3c08487d10fce 0x562fe80170f6e)) (q (w 0x1d3a00cc159004d 0x1bc4437829d0092 0x17f43db881f0fce 0x5c00a8025001a) (w 0x4b445c89828037 0x1a9c049818b05d2 0xcc5bb80190cc2 0x1f443f388090b9e)))) (q (q (q (w 0x17f400b87b70212 0x6600d8015001e 0x8e0468985030d 0x1a9c0ed857b0b45) (w 0x202416980230cc2 0xd7c0f740278212 0x9c42f8b770762 0x173c00d8019107a)) (q (w 0x3440f87d10fce 0x3c2fe80170f6e 0xf442a74019802a 0x2a3200dc2d30066) (w 0x1c9443380b1013a 0x1f443f388531172 0x6c5bb810f0d0a 0x3c0848019022a))) (q (q (w 0x173c2fe87b71012 0x9e00a8017001a 0x1b6c55589250da1 0x9a015c81f0de2) (w 0x6c5bb802b0316 0x6408a810f0dfe 0x1f9c0848015004a 0x17f400b87b71012)) (q (w 0x562e7800f001a 0x17d200bc32b1099 0x82c00b82930b56 0x1db43fd8033108e) (w 0x80c35940198f5e 0x205c0eb85f50046 0x2ca42d1402384e2 0x185c44680230386)))))))) (q (q (q (q (q (q (w 0x283c1958ab50492 0x9c4169884d0aaa 0x2ad433f86b68047 0x8c423884d04e2) (w 0x1f242e78019106a 0x17f43d7800d102e 0x21240098271001e 0xb7a00cc0150fc2)) (q (w 0xba40e186071832 0x2ed414985f50c2e 0x211c00b820b04e2 0x6408a81130036) (w 0x1db43f088490026 0x543d787c90ff6 0x342fe800f0b9e 0x3e1a7831c801b))) (q (q (w 0x32009c3070019 0xce400640158536 0x6610e800c802f 0x3200dc2d70019) (w 0x574006402382be 0xae0a8800c804f 0x32020c15b0019 0xc5c006404382ae)) (q (w 0x11e189800c808b 0x32024c14d0019 0x524006404b828a 0x14618d800c809f) (w 0x32029c31f0019 0xa7c00640578642 0x1760f2800c80b7 0x3202fc0c70019)))) (q (q (q (w 0xc5400640658676 0x1b600988f480d3 0x32037c3cd0019 0x10a400640719246) (w 0x1ee21b800c80eb 0x3203ec2250019 0x299c006407f91ca 0x21627a800c8103)) (q (w 0x32046c5090019 0x22ec0064091826e 0x25e57d800c8127 0x3204dc0d50019) (w 0x14e4006409d86ce 0x2961d7800c813f 0x32055c14b0019 0x154c00640ad8aa2))) (q (q (w 0x2de0a7800c815f 0x3205ec4450019 0x5ec00640c19892 0x33e3a6800c818f) (w 0x32069c1310019 0x160400640d596e6 0x3660cf800c81af 0x32070c1ab0019)) (q (w 0x11f400640e3824e 0x3a60d7800c81cb 0x2077c1c90019 0x7c400640018026) (w 0x3d6117800c8027 0x3207cc6770019 0xb1400640fb83a6 0x4063a1800c81fb))))) (q (q (q (q (w 0x32082c9e30019 0x145400640998132 0xb6016800c8213 0x32085c5130019) (w 0xf54006411b840a 0x48e56f800c8243 0x32093c2090019 0x72c0064129841e)) (q (w 0x36e06d800c8257 0x32098c1f30019 0xe4006401f803e 0xeb424e80d4801b) (w 0x4ce08181688073 0x3ac0ef40938126 0xbf404180f4826f 0xd601a81ec8107))) (q (q (w 0x15c0d280870125 0xd203ec07d0242 0x1fc00d81a9010e 0x11c1bf403580a2) (w 0xd603e80350abe 0x3d2023c1cf0179 0x174065811705f2 0x484049407d8106)) (q (w 0x5fc51281fe80ff 0x3a403282888127 0x32e1968b0e817b 0x5e03280170381) (w 0x1fac365816f0fbd 0x2ce43d740e98fca 0x1edc3da87bb0f52 0x1cf401486c0827f)))) (q (q (q (w 0x1d2c276873f0e8a 0x8c0d940298e8e 0x2bfc3be4141804e 0x18d4338813d0762) (w 0x12403680c10342 0x4ca024c12d009e 0x209a023c047039e 0x2b5a027c1cf01d6)) (q (w 0x7e4036c9150002 0x173c0f48381004a 0x2b5c502813e8183 0x9449683230ade) (w 0x4a419f80c10196 0x17c2e7812b024e 0x1eba060c05d022e 0x1bc4065c56f05ee))) (q (q (w 0xa2094c025121e 0x4a209ec6f10196 0x3041c38129826e 0x30602e811703d2) (w 0x4ec17389c10afd 0x2f40be81e90a02 0x6c051808f00a6 0x4fa051c07f00ae)) (q (w 0x28c0c940bd8ade 0x1fc02b801b011e 0x2d92047c5cf0182 0x2a1c06181e90496) (w 0x1fc04780a7005e 0x64a029c0c100a6 0x1a40fa804f018e 0x13e2e78501019a)))))) (q (q (q (q (q (w 0xe2409e80eb0401 0x37c01382a7004a 0x7a4022812b024e 0x4a42e7804f019a) (w 0x14c02e8117009e 0xac0678034804f 0x16400d8051067e 0x31a01ac1d50266)) (q (w 0x11c01a819300ca 0x14c2e7812b03aa 0x33c0244035804e 0x2e402c8102808b) (w 0x6e19f80510036 0x12cc0df88ed01d1 0x4bc01181010052 0x92c5b086f10156))) (q (q (w 0x11e0968269049e 0x256419180bd0049 0x6c02380b70122 0x14c09580450016) (w 0x6e2e78035004e 0x1bc401482f70965 0x185c2a1868e8053 0x1162e885cb12ae)) (q (w 0xac0228093121d 0x1bc427c80250052 0x9a401780950152 0x2405381390d1a) (w 0x4b401380350036 0x262e7812b00a6 0xcb400dc06d0049 0x48402f80a5034e)))) (q (q (q (w 0x9e2e78009010a 0x1401b80bb0041 0xe1c04381fd12c2 0x47c0864005814e) (w 0x245448687b70f5e 0x4ac012856f08a6 0x92010c0d30646 0x65437884ed0196)) (q (w 0x9c002802104d2 0x173c00480a5036e 0x78c4fc8c4c8043 0x15fc59584730c32) (w 0xc8c27784eb080e 0x40404b868d04d2 0x18402c806700e2 0x39406781270282))) (q (q (w 0x10ac15c8015010a 0x5605280df025a 0x9e010802b0035 0x1ebc08f809d0e55) (w 0x24342b783350f6e 0xeaa014c025122a 0x13fc1c283a9073a 0x109403983ef0062)) (q (w 0x123c0148269032a 0x2c0b183010922 0x1c0538005004e 0x29401080df002a) (w 0x4ac00481bb0a6a 0x26c4be40058b9e 0x14aa004c0e101b2 0x30c00482e30212))))) (w 0x68c03e80d70106 0x142e180f505f2 0x13 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,86869807947863),(1,14698537099),(2,106664843001902),(4,106663232356398),(5,1277980),(6,103366442541170),(7,123323420671525002857275417),(8,98967590600843),(9,12281856078),(11,103915124482205),(12,15772000427),(13,14631223454),(14,129207784661199),(15,12281938034),(17,14698111115),(18,86),(21,14698127515),(22,100615985356846),(24,116561924391106),(25,1058466321975926898),(28,120407060095051),(29,68457777366408109009767006178523021360),(30,1491103),(32,14698143899),(33,10671579275),(37,10671595675),(38,12987489725868378169432),(40,12617924778),(43,11946770586),(45,12282388594),(53,1058470171944501402),(55,124258908299378),(58,1058446528081911922),(60,12281446446),(61,100616455241842),(62,100616790728750),(64,129207784259738),(66,15168086130),(69,129207784415402),(70,68312389301861840631775286),(76,873785749018861614),(79,101167352037490),(80,94018043199622),(86,124257230577778),(87,124259511984242),(88,4612122915974116933661),(89,15089589791725851959306),(90,7464236253309738361193875993133090),(97,96768433111086),(98,11806479219254303776797),(104,117269494144196338226946082),(106,120960977551517),(107,100616723710066),(109,71031550067823011547111570),(110,193524247953500),(113,120960977551519),(115,114363102011527),(118,542280306276205467328782123122),(119,1053962723153567791),(121,1597555),(122,12349530278),(124,1499315),(125,100615649935474),(126,846777345394131058),(127,100066162573335),(130,120409141166239),(132,15637864614),(133,124259445170290),(139,98967590625448),(140,986399382491603098),(141,100615381475374),(142,2398328957551734112270),(143,927841585306673206),(145,120408470012063),(146,824246152849145902),(152,15771721842),(154,1585386926072070256),(185,911195501938072943531999461410),(188,1053936882281472047),(194,85222285762590),(209,833264898251276334),(211,124804368777350),(227,1324087979945549830),(230,12148154415),(245,6510288921),(251,1012731670813146649329471389730),(273,3925317732327529427855651474731282295419019290),(288,264949393471234821048244518918),(307,166029410197518),(323,1771099123350428106766),(326,1360122824748253219),(340,129758144053362),(348,16443154546),(350,824242854582894622),(361,15772442738),(384,120410819158130),(411,479138343840596640478417246265181223534617),(416,34155733428288628411514894),(425,113813011112081),(433,130869909614858717284786190),(502,1017933926604423282),(540,115461003321458),(553,15704965226),(565,1441220604597829685),(617,990912325082046578),(664,927828392173494287),(709,113256207884352),(722,1032495794575179479080858001434),(729,129206710583410),(733,119861331779730),(737,12282290222),(738,3416349),(741,3383583),(743,115),(753,3186983),(756,3350823),(762,2398346971951317467174),(764,3481903),(766,55),(769,29319661219454987001913369),(775,927832792502452358),(794,711649014735487006),(796,111225787599529898595065903),(820,3023201),(823,116010826260627),(834,10201464921),(837,37783101309053562094215197),(839,175932330344496),(843,202866405605456),(862,3383659),(878,85770296361021),(966,4169450602750334599185),(981,1734183115005848895502),(1090,3547457),(1094,3383599),(1096,34155733486838173420216342),(1113,1441214007528063023),(1115,2398346971400487747601),(1133,2398346971950243561486),(1139,3514721),(1151,129203220398110),(1158,1491008),(1159,12215107614),(1162,1491068),(1165,3416445),(1166,100617260572822),(1190,2398328957551734079502),(1195,3481969),(1196,14631010397),(1223,7600878300365559554063),(1233,124258304204935),(1250,1022417731398590602),(1252,6715263390866586460175),(1266,13356005721448725102666),(1290,111225344855148633803726895),(1292,1585329197751697487),(1294,7158165463545855164550),(1298,1288077325875011610),(1305,85769423691837),(1317,1630427866926506058),(1342,199567870754904),(1344,1585329197751664719),(1350,1585335794821431325),(1351,1441237647028060207),(1378,1288077325875011598),(1388,12322934001327489499150),(1415,8634062630277010899082),(1419,1053929182612791326),(1436,37783101309056312685486140),(1453,7158160953350030549130),(1482,124806986391724),(1501,2914801762269296582678),(1502,1288072927291629590),(1508,85769423954013),(1528,114856586921469712085499964),(1546,85768417288256),(1553,13577312604388730609711),(1565,109412398870107956041179215),(1567,127556637876270),(1569,819738702581866553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574723 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x18d40178109187d 0x16408e81850236 0xba403c8009025a 0x1f4061826900ee) (w 0x170c07a82f90346 0x2601e8005800a 0xfc401680990c1d 0x173c009812500f6)) (q (w 0x1600280090b86 0x260cd828d0eb1 0x1c3200ac24104b9 0x12d41d6849d01aa) (w 0x19b43238ad91432 0xbf40e880f48043 0xc8c1018050804f 0x3c407c88db050e))) (q (q (w 0x9b419b81f68053 0x185c331800f04d6 0x71c106825c805b 0xbe07b85e90166) (w 0x3442f181c70029 0xbc4235401584da 0x3c3368885002a 0x32407b826d005e)) (q (w 0xb42e5817f177a 0x3e016888d0112 0x2c3c24d806300ad 0x13746118852802b) (w 0xbfc07a402f89b6 0xac1a98118806b 0x11625a868a806f 0x5fc078812d01f5)))) (q (q (q (w 0x173c0098005177a 0x173c00980050112 0x1bb42c58602808f 0x263a024c7e10fb6) (w 0x94138894d0ade 0x172c016404f81fe 0x219c3db8ac5129a 0x207c37f88530eee)) (q (w 0x9402785311092 0x5cc154404f81fe 0x80c11a82af12ae 0xa1c46d85d10332) (w 0x173c0448bbd1776 0x1ea2028c00504e2 0x310a029c6f305de 0x124027805300a2))) (q (q (w 0x3fc01288ff000a 0x36c045404f8b9e 0x2b4337809f001a 0x173c02d82d30b66) (w 0xcda027c04f00a7 0xa1c33182f3040e 0x60400785cb129a 0x263c3d486e90f5e)) (q (w 0x114c2b787510f62 0x13c01280ff122a 0x3e487890d000a 0x96c17481c3013d) (w 0x173c00282711166 0x1402487dc80af 0xa401580fa8093 0x374026802d1792))))) (q (q (q (q (w 0x1bfc342884910a6 0x15c1338663003e 0x17e42e586170092 0x4c04480470ba2) (w 0xa6002800f0b9e 0x1d1c50a86691501 0x1cfc39d8479162e 0x7c01486e30e66)) (q (w 0x3c009804f000a 0x2d6c07d400f8b9e 0x173c02d80410246 0xb6029890c8053) (w 0x18c59c849d01c5 0x48c08280290646 0x30ea024c5cf00b6 0x1f7c26584a314fa))) (q (q (w 0x1f9400f80490216 0x3c2e787e7005a 0x1f7423c890d0fb6 0x45a016c6ed0fc2) (w 0x6405080311346 0x21405783ed0782 0xb4c098806b0102 0xf400740198b9e)) (q (w 0x73401f80be8063 0xcfc1b583e7036e 0xc040ba8197097a 0x5e402a801501c6) (w 0x1c03a824500c6 0x1040148123020a 0xc402d800f000a 0x1b742d240078b9e)))) (q (q (q (w 0x4d450c871d106a 0x2a3c30c861f11ce 0x4b402582e912b2 0x16c00280fb05c2) (w 0x1c2e7801f0026 0x56007802d0062 0xae421c85bb0afd 0x9c04f801109d6)) (q (w 0x35c122810b172a 0x44c07e89c50086 0x3c0858015022a 0x1e00385cf0062) (w 0x18e2007c2d30039 0x1af401d40118d2e 0x132c26989e5093a 0x1074073808d034e))) (q (q (w 0xdc1d680110812 0x2c43c6870d0d8e 0x1eec13881eb0a42 0x1ba43db87af0f6a) (w 0xfc400985fd0f62 0x142e7800f0006 0x1c1f88013121a 0xfc4009801b0b9e)) (q (w 0x4c01e85cf000e 0x1e2e7800707e2 0x1f9c3ed8c151121 0x28cc1118a8c802b) (w 0x76433868f1792 0x7406280511045 0x1400a8a8f005e 0x2124062884c802b)))))) (q (q (q (q (w 0x198c00480150fc2 0x17144ab85f90c2e 0x28942e685d10b96 0x260058005020e) (w 0x1eec13883630041 0x1ebc3db87a9131e 0xac00487b10f46 0x173c47f8019025a)) (q (w 0x3a004c025000a 0x173c01980090b9e 0xd02004c0530036 0x2e04488910072) (w 0x236c363807701d9 0x1c2e78005116e 0x1dc07689c8801f 0x5600385cf000a))) (q (q (w 0x25341b1869d0169 0x2c3d4800f002a 0x1c3413887b10ea2 0x292a005c005008a) (w 0xd8c1d6808d0d12 0xc00a803701ce 0x1e34204811f0d8e 0x1c3400584690022)) (q (w 0x9c43dd8521008a 0x143da87b10f6e 0x1ebc3d185cf004a 0x243c00d80090bfa) (w 0x80c01180d68007 0x4440e187ab143a 0x247417f803501e2 0x14044805b000e)))) (q (q (q (w 0xfc407785cf0026 0x2e00285cf0026 0x25645f880010049 0x340e88323002e) (w 0x246c00382ff006a 0x7c00580470b9a 0x2600480030b9e 0x80c2fa82710e8d)) (q (w 0x1619181c3000a 0x35c01180010e79 0x3439d801f000a 0x247417f8035057a) (w 0x1ccc2e7805b000e 0xf4000c0030012 0x16c087891c8007 0x1c2e780010006))) (q (w 0x2001c35b0003 0x3cc037400586b2 0xc00085fd0f4e 0xa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h80 h95 h107 h115 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574723 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4090,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1021,(R Z2006 u111 111),Z3559⟩,⟨Z314,Z1214,(R u124 Z2265 124),Z3803⟩,⟨Z525,(R u124 Z1436 124),(R u124 (R u115 Z2682 115) 124),Z3937⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u115 Z1778 115),Z3197,(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4111,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,Z2041,Z3619⟩,⟨Z341,Z1277,Z2331,Z3848⟩,⟨(R Z586 u16 16),(R (R Z1499 u95 95) u125 125),Z2755,Z3954⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),Z3341,Z4034⟩⟩,⟨⟨⟨Z194,(R Z4132 u126 126),Z194,Z194⟩,(R u18 Z1095 18),(R Z2116 u107 107),Z3682⟩,⟨Z406,(R u82 Z1325 82),(R (R Z2456 u47 47) u64 64),Z3897⟩,⟨Z645,Z1617,(R (R Z2883 u55 55) u64 64),Z3973⟩,⟨(R u82 (R Z916 u66 66) 82),Z1886,Z3439,Z4052⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4159,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3756⟩,⟨(R u65 Z452 65),(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3918⟩,⟨Z665,(R u34 Z1716 34),Z2965,Z3992⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),Z3496,(R (R Z4070 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4096 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z2011,Z3591⟩,⟨Z320,(R (R Z1234 u96 96) u120 120),(R (R Z2300 u47 47) u61 61),Z3809⟩,⟨Z539,Z1455,(R (R Z2722 u55 55) u61 61),Z3942⟩,⟨(R u80 Z804 80),(R Z1794 u107 107),(R (R Z3201 u61 61) u64 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4116 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1070,(R (R Z2063 u112 112) u120 120),Z3635⟩,⟨Z345,Z1288,Z2337,Z3857⟩,⟨(R u80 Z597 80),Z1503,Z2767,(R Z3960 u126 126)⟩,⟨(R u18 Z890 18),(R u98 Z1841 98),Z3372,Z4038⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4137 u112 112) u120 120),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),(R u34 Z2125 34),Z3697⟩,⟨(R u1 Z417 1),Z1341,(R (R Z2461 u16 16) u64 64),Z3902⟩,⟨Z650,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u59 Z2915 59),Z3978⟩,⟨Z948,Z1894,Z3458,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z249,(R Z4166 u126 126),Z249,Z249⟩,Z1182,(R u59 Z2180 59),Z3762⟩,⟨Z486,Z1394,(R u115 Z2623 115),Z3923⟩,⟨Z671,(R u98 Z1731 98),(R u124 Z2995 124),Z3997⟩,⟨(R u18 Z982 18),(R u98 Z1943 98),Z3506,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4102 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,Z2017,Z3602⟩,⟨Z330,Z1254,Z2320,Z3823⟩,⟨Z546,(R (R Z1473 u31 31) u61 61),Z2733,(R Z3946 u96 96)⟩,⟨(R (R (R u80 Z826 80) u96 96) u112 112),(R u34 Z1810 34),Z3319,Z4024⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4121 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1075,Z2076,Z3642⟩,⟨Z349,(R u18 Z1302 18),Z2343,Z3873⟩,⟨Z622,Z1514,Z2789,Z3965⟩,⟨(R u82 Z902 82),Z1866,Z3388,Z4042⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),(R u34 Z2134 34),Z3724⟩,⟨(R u1 Z426 1),(R u59 Z1356 59),Z2513,(R Z3907 u107 107)⟩,⟨Z654,(R u34 (R u1 Z1668 1) 34),Z2946,Z3983⟩,⟨(R u115 Z952 115),Z1903,Z3464,(R Z4061 u120 120)⟩⟩,⟨⟨Z281,Z1191,(R Z2192 u47 47),Z3767⟩,⟨Z512,Z1406,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3927⟩,⟨(R Z695 u16 16),(R u98 Z1739 98),(R (R u59 (R Z3042 u51 51) 59) u60 60),Z4003⟩,⟨(R u82 Z997 82),Z1958,Z3524,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4106,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1052,Z2025,Z3615⟩,⟨Z334,Z1265,(R (R Z2326 u111 111) u125 125),Z3830⟩,⟨(R Z564 u107 107),(R Z1494 u95 95),(R Z2749 u119 119),(R Z3950 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1815 34),Z3328,Z4029⟩⟩,⟨⟨⟨Z159,Z4126,Z159,Z159⟩,(R u18 Z1087 18),Z2100,Z3663⟩,⟨(R Z379 u16 16),(R u18 Z1308 18),Z2362,Z3878⟩,⟨Z631,Z1532,Z2875,Z3969⟩,⟨(R u82 Z909 82),Z1877,Z3412,Z4047⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4148,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3738⟩,⟨(R u65 Z446 65),Z1370,(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨Z659,(R u98 (R u65 Z1694 65) 98),(R (R Z2959 u123 123) u125 125),(R Z3987 u96 96)⟩,⟨(R u115 Z962 115),(R u34 Z1917 34),Z3489,(R Z4066 u96 96)⟩⟩,⟨⟨Z306,Z1199,Z2230,Z3794⟩,⟨Z518,(R u124 Z1424 124),Z2647,Z3932⟩,⟨Z724,Z1751,(R u128 (R u124 Z3114 124) 128),(R Z4010 u120 120)⟩,⟨(R u82 Z1007 82),(R (R Z1983 u47 47) u55 55),Z3540,(R Z4085 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4093,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1023,(R (R Z2008 u111 111) u119 119),Z3560⟩,⟨Z315,(R (R Z1230 u96 96) u120 120),Z2276,Z3805⟩,⟨Z529,(R u124 Z1440 124),Z2700,(R Z3939 u126 126)⟩,⟨(R u80 Z751 80),Z1779,(R (R Z3198 u61 61) u64 64),Z4017⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4113 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,Z2044,Z3620⟩,⟨Z342,Z1280,Z2332,Z3849⟩,⟨(R Z588 u16 16),Z1500,Z2756,Z3956⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),Z3351,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4133 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1103 82),Z2117,Z3684⟩,⟨(R u1 Z408 1),(R u82 Z1329 82),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3899⟩,⟨Z646,(R (R Z1628 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z3974⟩,⟨Z917,Z1887,Z3451,Z4053⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4161 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1179 u95 95) u119 119),Z2166,Z3758⟩,⟨Z455,(R Z1391 u123 123),(R u98 (R u82 Z2583 82) 98),Z3919⟩,⟨Z666,(R u34 Z1719 34),Z2971,Z3994⟩,⟨(R u18 Z973 18),(R u98 Z1937 98),Z3498,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4097,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,Z2013,Z3594⟩,⟨Z322,Z1235,(R (R Z2302 u47 47) u61 61),Z3813⟩,⟨Z541,(R (R Z1469 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨(R u80 Z805 80),Z1799,(R Z3203 u64 64),Z4021⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4117 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1071,Z2064,Z3637⟩,⟨Z346,(R u18 Z1290 18),Z2339,Z3861⟩,⟨(R u80 Z598 80),Z1504,Z2768,Z3962⟩,⟨(R u18 Z891 18),Z1850,Z3375,(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4138 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1113 82),(R u34 Z2128 34),Z3716⟩,⟨(R u1 Z420 1),(R u59 Z1345 59),Z2488,(R Z3903 u96 96)⟩,⟨Z651,Z1659,(R u59 Z2916 59),(R Z3980 u126 126)⟩,⟨Z949,Z1898,Z3460,Z4057⟩⟩,⟨⟨(R Z272 u2 2),Z1184,(R u59 Z2184 59),Z3763⟩,⟨Z497,Z1395,(R u115 Z2624 115),Z3924⟩,⟨Z680,(R u98 Z1735 98),(R u63 (R u59 Z3030 59) 63),Z3998⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z3517,(R (R Z4078 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4103 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1046,Z2019,Z3603⟩,⟨Z331,Z1259,(R (R Z2323 u111 111) u125 125),Z3826⟩,⟨Z550,Z1479,Z2745,Z3947⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),(R u34 Z1811 34),Z3323,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4123 u107 107) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,Z2077,Z3644⟩,⟨Z353,(R u18 Z1303 18),Z2344,Z3874⟩,⟨Z624,Z1515,(R (R Z2800 u120 120) u126 126),(R Z3966 u96 96)⟩,⟨(R u82 Z903 82),Z1868,Z3395,Z4043⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4145 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,(R u34 Z2135 34),Z3726⟩,⟨(R u65 Z434 65),(R u59 Z1357 59),(R u115 Z2525 115),Z3908⟩,⟨Z656,(R u34 (R u1 Z1669 1) 34),Z2947,Z3984⟩,⟨(R u115 Z953 115),Z1905,Z3465,Z4062⟩⟩,⟨⟨(R Z294 u66 66),Z1192,Z2223,Z3773⟩,⟨Z513,Z1411,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3928⟩,⟨(R u80 Z700 80),(R u98 Z1740 98),(R u128 (R u124 Z3108 124) 128),Z4007⟩,⟨(R u82 Z998 82),Z1962,Z3525,(R Z4082 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4107,Z88,Z88⟩,Z1053,Z2026,Z3616⟩,⟨Z335,Z1268,(R (R Z2328 u111 111) u125 125),Z3831⟩,⟨Z565,(R (R Z1495 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z3335,(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4128,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1088 18),Z2109,Z3665⟩,⟨Z398,(R u82 Z1316 82),Z2364,Z3879⟩,⟨Z632,Z1534,Z2878,(R Z3970 u107 107)⟩,⟨(R u82 Z910 82),Z1880,Z3417,(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4151 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3739⟩,⟨(R u65 Z447 65),Z1375,(R u34 (R u18 Z2557 18) 34),(R Z3914 u120 120)⟩,⟨Z660,(R u98 (R u65 Z1695 65) 98),(R (R Z2960 u123 123) u125 125),(R Z3988 u96 96)⟩,⟨(R u115 Z963 115),(R u34 Z1918 34),Z3491,(R Z4067 u96 96)⟩⟩,⟨⟨Z308,Z1200,Z2236,Z3799⟩,⟨Z519,Z1428,Z2666,Z3933⟩,⟨Z735,Z1764,(R u128 (R u124 Z3115 124) 128),Z4011⟩,⟨(R u82 Z1009 82),(R (R Z1984 u47 47) u55 55),Z3542,(R Z4086 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4094,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1025,(R (R Z2009 u111 111) u119 119),Z3582⟩,⟨Z317,(R (R Z1232 u96 96) u120 120),(R (R Z2297 u47 47) u61 61),Z3806⟩,⟨Z530,(R Z1441 u96 96),Z2710,Z3940⟩,⟨Z761,(R u115 Z1782 115),(R (R Z3199 u61 61) u64 64),Z4018⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4114 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1065,(R (R Z2061 u112 112) u120 120),Z3632⟩,⟨Z343,Z1282,Z2333,Z3852⟩,⟨(R Z590 u16 16),Z1501,Z2757,(R Z3957 u120 120)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),Z3352,Z4036⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4134 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1107 82),(R u34 Z2119 34),Z3686⟩,⟨(R u1 Z411 1),(R u82 Z1332 82),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3900⟩,⟨Z647,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2912,Z3976⟩,⟨Z922,Z1892,Z3452,(R Z4054 u107 107)⟩⟩,⟨⟨⟨Z244,(R Z4162 u120 120),Z244,Z244⟩,(R (R Z1180 u95 95) u119 119),(R u59 Z2173 59),Z3759⟩,⟨(R Z483 u2 2),(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3921⟩,⟨Z669,(R u34 Z1720 34),(R Z2989 u60 60),(R Z3995 u107 107)⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),Z3500,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4098,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,Z2014,Z3595⟩,⟨Z328,Z1236,Z2307,Z3816⟩,⟨Z543,(R (R Z1470 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨(R u80 Z808 80),(R u34 Z1801 34),Z3317,Z4022⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4119 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1072,Z2065,Z3639⟩,⟨Z347,(R u18 Z1297 18),Z2341,Z3866⟩,⟨Z618,Z1510,Z2776,Z3963⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z3378,Z4040⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4140 u112 112) u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3719⟩,⟨(R u1 Z423 1),(R u59 Z1350 59),(R Z2511 u51 51),Z3905⟩,⟨Z652,(R u34 (R u1 Z1663 1) 34),(R u59 Z2926 59),Z3981⟩,⟨(R u115 Z950 115),Z1900,Z3462,Z4058⟩⟩,⟨⟨Z275,Z1187,(R u59 Z2186 59),Z3764⟩,⟨Z498,Z1399,(R u115 Z2630 115),(R Z3925 u96 96)⟩,⟨Z681,(R u98 Z1736 98),(R u63 (R u59 Z3031 59) 63),(R Z3999 u112 112)⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z3519,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,Z2020,Z3613⟩,⟨Z332,Z1262,(R Z2324 u111 111),Z3827⟩,⟨Z555,Z1481,(R (R Z2747 u119 119) u125 125),Z3948⟩,⟨(R (R (R u80 Z828 80) u96 96) u112 112),(R u34 Z1813 34),Z3325,Z4026⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4124 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1081 18),Z2088,Z3649⟩,⟨(R Z377 u16 16),(R u18 Z1305 18),Z2345,Z3875⟩,⟨Z628,Z1516,(R (R Z2801 u120 120) u126 126),Z3967⟩,⟨(R u82 Z906 82),Z1874,Z3397,Z4045⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4146 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,(R u34 Z2137 34),Z3733⟩,⟨(R u65 Z441 65),(R u59 Z1361 59),Z2539,(R Z3909 u112 112)⟩,⟨Z657,(R u98 (R u65 Z1689 65) 98),Z2948,Z3985⟩,⟨Z960,(R u34 Z1906 34),Z3467,(R Z4064 u126 126)⟩⟩,⟨⟨(R Z298 u66 66),Z1196,Z2224,Z3774⟩,⟨Z516,(R Z1418 u60 60),(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z3929 u107 107)⟩,⟨(R u80 Z713 80),(R u98 (R Z1745 u66 66) 98),(R u128 (R u124 Z3110 124) 128),Z4008⟩,⟨(R u82 Z999 82),(R (R Z1979 u47 47) u55 55),Z3536,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4109,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1058,Z2028,Z3617⟩,⟨Z336,Z1273,Z2329,Z3832⟩,⟨Z574,(R (R Z1496 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),(R Z3952 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z3337,Z4031⟩⟩,⟨⟨⟨Z172,(R Z4129 u120 120),Z172,Z172⟩,(R u18 Z1089 18),(R Z2112 u107 107),Z3670⟩,⟨(R u80 Z399 80),(R u82 Z1319 82),(R (R Z2381 u112 112) u126 126),Z3881⟩,⟨Z633,(R (R Z1548 u96 96) u126 126),(R (R Z2880 u55 55) u64 64),Z3971⟩,⟨(R u82 Z912 82),Z1881,Z3420,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4152 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3741⟩,⟨(R u65 Z449 65),Z1381,(R u34 (R u18 Z2560 18) 34),Z3915⟩,⟨Z663,(R u34 Z1714 34),(R (R Z2961 u123 123) u125 125),Z3990⟩,⟨Z964,(R u34 Z1922 34),Z3493,(R (R Z4068 u96 96) u107 107)⟩⟩,⟨⟨Z309,Z1202,Z2241,Z3800⟩,⟨Z521,(R u124 Z1429 124),(R (R Z2671 u51 51) u60 60),Z3935⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z1769 u51 51),(R u128 (R u124 Z3116 124) 128),Z4012⟩,⟨(R u82 Z1010 82),Z1997,Z3543,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4095 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1027,(R (R Z2010 u111 111) u119 119),Z3589⟩,⟨Z318,(R (R Z1233 u96 96) u120 120),(R (R Z2299 u47 47) u61 61),Z3808⟩,⟨Z531,Z1447,(R (R Z2721 u55 55) u61 61),Z3941⟩,⟨(R (R Z776 u95 95) u111 111),(R u115 Z1791 115),(R (R Z3200 u61 61) u64 64),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4115 u107 107) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1069,(R (R Z2062 u112 112) u120 120),Z3633⟩,⟨Z344,Z1286,Z2335,Z3854⟩,⟨(R Z591 u16 16),Z1502,Z2762,Z3958⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),Z3353,Z4037⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4136 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1108 82),(R u34 Z2122 34),Z3688⟩,⟨(R u1 Z415 1),Z1337,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3901⟩,⟨Z648,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u59 Z2914 59),(R Z3977 u120 120)⟩,⟨(R Z941 u51 51),Z1893,Z3456,Z4055⟩⟩,⟨⟨⟨Z247,(R (R Z4164 u120 120) u126 126),Z247,Z247⟩,(R (R Z1181 u95 95) u119 119),(R u59 Z2178 59),Z3761⟩,⟨(R Z484 u2 2),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3922⟩,⟨Z670,(R u34 (R Z1729 u2 2) 34),(R u124 Z2994 124),(R Z3996 u107 107)⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z3505,(R (R Z4075 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4101 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,Z2016,Z3596⟩,⟨Z329,Z1242,Z2309,Z3817⟩,⟨Z544,(R (R Z1471 u31 31) u61 61),Z2732,Z3945⟩,⟨(R u80 Z814 80),(R u34 Z1802 34),Z3318,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4120 u107 107) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1074,Z2068,Z3641⟩,⟨Z348,(R u18 Z1299 18),Z2342,Z3868⟩,⟨Z621,Z1513,Z2778,Z3964⟩,⟨(R u82 Z901 82),Z1855,Z3380,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4143,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),(R u34 Z2132 34),Z3721⟩,⟨(R u1 Z424 1),(R u59 Z1351 59),(R Z2512 u51 51),Z3906⟩,⟨Z653,(R u34 (R u1 Z1666 1) 34),(R u59 Z2927 59),Z3982⟩,⟨Z951,Z1901,Z3463,Z4060⟩⟩,⟨⟨Z277,Z1190,(R u59 Z2190 59),Z3765⟩,⟨(R Z509 u66 66),Z1400,(R u115 Z2636 115),Z3926⟩,⟨(R Z694 u16 16),(R u98 Z1737 98),(R u63 (R u59 Z3037 59) 63),(R Z4000 u112 112)⟩,⟨(R u18 Z986 18),Z1955,Z3521,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4105 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1051,Z2021,Z3614⟩,⟨Z333,Z1264,(R (R Z2325 u111 111) u125 125),Z3829⟩,⟨(R Z560 u107 107),Z1490,(R (R Z2748 u119 119) u125 125),Z3949⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R u34 Z1814 34),Z3327,Z4027⟩⟩,⟨⟨⟨Z139,Z4125,Z139,Z139⟩,(R u18 Z1083 18),Z2096,Z3661⟩,⟨(R Z378 u16 16),(R u18 Z1306 18),Z2351,Z3877⟩,⟨Z630,Z1525,(R (R Z2805 u120 120) u126 126),Z3968⟩,⟨(R u82 Z907 82),Z1875,Z3399,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4147,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3735⟩,⟨(R u65 Z443 65),Z1369,Z2541,Z3910⟩,⟨Z658,(R u98 (R u65 Z1692 65) 98),Z2958,Z3986⟩,⟨(R u115 Z961 115),(R u34 Z1910 34),Z3488,(R Z4065 u96 96)⟩⟩,⟨⟨Z300,Z1197,Z2228,Z3793⟩,⟨Z517,Z1423,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3930⟩,⟨Z722,Z1746,(R u124 Z3112 124),(R Z4009 u120 120)⟩,⟨(R u82 Z1000 82),(R (R Z1982 u47 47) u55 55),Z3538,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4110 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1059,Z2031,Z3618⟩,⟨Z340,Z1274,Z2330,Z3847⟩,⟨Z581,(R (R Z1497 u95 95) u125 125),Z2753,Z3953⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z3339,(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4130,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),(R Z2114 u107 107),Z3680⟩,⟨Z402,(R u82 Z1323 82),Z2446,Z3896⟩,⟨Z634,(R (R Z1552 u96 96) u126 126),(R (R Z2881 u55 55) u64 64),(R Z3972 u112 112)⟩,⟨(R u82 Z914 82),Z1882,Z3434,Z4051⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4158 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1167,(R u98 Z2154 98),Z3745⟩,⟨(R u65 Z450 65),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),(R Z3917 u126 126)⟩,⟨Z664,(R u34 Z1715 34),(R (R Z2964 u123 123) u125 125),Z3991⟩,⟨Z970,(R u98 Z1932 98),Z3495,(R Z4069 u96 96)⟩⟩,⟨⟨Z310,Z1211,(R Z2247 u60 60),Z3801⟩,⟨Z522,(R u124 Z1430 124),(R u124 (R u115 Z2681 115) 124),(R Z3936 u120 120)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z1770 u51 51),(R u124 (R Z3121 u123 123) 124),(R Z4015 u126 126)⟩,⟨(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),Z3553,Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
