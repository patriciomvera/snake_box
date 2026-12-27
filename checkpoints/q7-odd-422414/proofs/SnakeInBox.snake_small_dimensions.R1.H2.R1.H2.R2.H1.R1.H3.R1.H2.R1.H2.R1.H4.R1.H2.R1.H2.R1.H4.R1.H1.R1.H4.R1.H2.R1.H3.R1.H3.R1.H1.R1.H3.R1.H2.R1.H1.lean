import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155659) (lf 68723839311925) (lf 136905574121656) (lf 155659)) (node (lf 1237015) (lf 114912858300559) (lf 3457359) (lf 1237015)) (node (lf 123705863954577) (lf 66526426882073) (lf 131951596797976) (lf 123705863954577)) (node (lf 97318524510375) (lf 127558852821158) (lf 827456) (lf 97318524510375))) (node (node (lf 13355835527) (lf 1630279) (lf 8389369917) (lf 13355835527)) (node (lf 7896026202252887867526) (lf 123709085573321) (lf 3359079) (lf 7896026202252887867526)) (node (lf 1482915) (lf 123709622493337) (lf 10603724830) (lf 1482915)) (node (lf 1466419) (lf 1117020816129196200) (lf 14362034262) (lf 1466419))) (node (node (lf 112710479126669) (lf 7047094345) (lf 3440927) (lf 112710479126669)) (node (lf 121506572181645) (lf 1728595) (lf 3539321) (lf 121506572181645)) (node (lf 3825541159) (lf 68725987057749) (lf 737315) (lf 3825541159)) (node (lf 16443187381) (lf 1974385) (lf 131956428636256) (lf 16443187381))) (node (node (lf 7674566190327676371080) (lf 113263389532298) (lf 3309875) (lf 7674566190327676371080)) (node (lf 53328528793629) (lf 1540279456911474710) (lf 131951059927056) (lf 53328528793629)) (node (lf 129205167022219) (lf 123709823844512) (lf 12214550582) (lf 129205167022219)) (node (lf 35737953558569) (lf 134156727763122) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 1335431) (lf 1532079) (lf 1024115) (lf 1335431)) (node (lf 47832447000599) (lf 113813011087502) (lf 3424599) (lf 47832447000599)) (node (lf 123705863905425) (lf 53332287234073) (lf 10940022812) (lf 123705863905425)) (node (lf 11745419407) (lf 66528037642313) (lf 16643981376) (lf 11745419407))) (node (node (lf 84122371432583) (lf 127007486189767) (lf 3293443) (lf 84122371432583)) (node (lf 84628054252200188107210772) (lf 123709085573265) (lf 3309929) (lf 84628054252200188107210772)) (node (lf 98967590600866) (lf 136904298930329) (lf 123155906297886) (lf 98967590600866)) (node (lf 133603213598867) (lf 130307900137643) (lf 136353804124246) (lf 133603213598867))) (node (node (lf 43433863553039) (lf 15638012103) (lf 3178789) (lf 43433863553039)) (node (lf 8117414157133615890572) (lf 133605092909203) (lf 83572547584016) (lf 8117414157133615890572)) (node (lf 11879653543) (lf 123709890863261) (lf 16107044899) (lf 11879653543)) (node (lf 1396146674501828630) (lf 1657386792259289136) (lf 16107044965) (lf 1396146674501828630))) (node (node (lf 1812127763) (lf 14027432139) (lf 3506487) (lf 1812127763)) (node (lf 35736342749201) (lf 119311441748119) (lf 86871619387416) (lf 35736342749201)) (node (lf 4094042157) (lf 106994141370980030466244642) (lf 136351656640566) (lf 4094042157)) (node (lf 66524279136281) (lf 136905641320661) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 89070240874630) (lf 1441187618913386528) (lf 942171) (lf 89070240874630)) (node (lf 118207768879251) (lf 62128917192783) (lf 3318163) (lf 118207768879251)) (node (lf 811043) (lf 119311441764505) (lf 123155772080156) (lf 811043)) (node (lf 35737416622097) (lf 132506789404873) (lf 117661569302606) (lf 35737416622097))) (node (node (lf 1138699) (lf 127008023109831) (lf 3482023) (lf 1138699)) (node (lf 7969714099905612644488) (lf 132505178579089) (lf 3482023) (lf 7969714099905612644488)) (node (lf 56628540203047) (lf 6241869899) (lf 136350046027806) (lf 56628540203047)) (node (lf 7852171315) (lf 1062978719843958954) (lf 15435874394) (lf 7852171315))) (node (node (lf 43433863667727) (lf 15638143177) (lf 3162411) (lf 43433863667727)) (node (lf 1288047087694561294) (lf 14564368595) (lf 95667175669776) (lf 1288047087694561294)) (node (lf 15637815465) (lf 121510263619740) (lf 11677466670) (lf 15637815465)) (node (lf 101717107957927) (lf 132506722107568) (lf 15436054630) (lf 101717107957927))) (node (node (lf 10403094675) (lf 14832771277) (lf 3440961) (lf 10403094675)) (node (lf 35736342732817) (lf 118761685926038) (lf 102264782405656) (lf 35736342732817)) (node (lf 15906250925) (lf 860261) (lf 12482986042) (lf 15906250925)) (node (lf 136901614297269) (lf 2039929) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 11208302727) (lf 1679561) (lf 8389566573) (lf 11208302727)) (node (lf 118208171532435) (lf 62128917192721) (lf 3514795) (lf 118208171532435)) (node (lf 1859747) (lf 136903762043081) (lf 10469998620) (lf 1859747)) (node (lf 132503030833297) (lf 136905372803273) (lf 126457662455886) (lf 132503030833297))) (node (node (lf 13624270987) (lf 963883583378350214) (lf 3522841) (lf 13624270987)) (node (lf 50029859676187) (lf 132506252353681) (lf 3252619) (lf 50029859676187)) (node (lf 127004935774343) (lf 12765561280206010400794) (lf 12483584058) (lf 127004935774343)) (node (lf 12416622771) (lf 132507057873069) (lf 16643981402) (lf 12416622771))) (node (node (lf 113810124955787) (lf 129206509478091) (lf 3457327) (lf 113810124955787)) (node (lf 1318945) (lf 14832836821) (lf 117657408552976) (lf 1318945)) (node (lf 90068884532266470469812234) (lf 123709890961569) (lf 11677958190) (lf 90068884532266470469812234)) (node (lf 828762948696850582) (lf 134706483585203) (lf 16644014200) (lf 828762948696850582))) (node (node (lf 86321931657363) (lf 1504246261309063182) (lf 3547567) (lf 86321931657363)) (node (lf 53330676293657) (lf 53332287348821) (lf 10201284632) (lf 53330676293657)) (node (lf 1360113478899417126) (lf 1612345848116297766) (lf 13825065024) (lf 1360113478899417126)) (node (lf 833265998702641304) (lf 1693419988130136120) (lf 833265998702641304) (lf 833265998702641304))))) (node (node (node (node (lf 9518817198302440800262) (lf 68723839311917) (lf 136905573990584) (lf 9518817198302440800262)) (node (lf 17044108140563) (lf 114363102478534) (lf 3490127) (lf 17044108140563)) (node (lf 88521223381137) (lf 66526963769429) (lf 136349643374616) (lf 88521223381137)) (node (lf 11879702699) (lf 127008761233574) (lf 15435874368) (lf 11879702699))) (node (node (lf 11208417415) (lf 47834058006599) (lf 3162371) (lf 11208417415)) (node (lf 7896026205551489900678) (lf 132505178595529) (lf 3424615) (lf 7896026205551489900678)) (node (lf 1417385) (lf 136903762026649) (lf 113260301500446) (lf 1417385)) (node (lf 92487031319405306755432466) (lf 1117024664621220008) (lf 123159664394326) (lf 92487031319405306755432466))) (node (node (lf 1171471) (lf 7047159881) (lf 3473695) (lf 1171471)) (node (lf 8117288054694580748428) (lf 133605092925651) (lf 3187075) (lf 8117288054694580748428)) (node (lf 3825606697) (lf 68725987057741) (lf 1335386) (lf 3825606697)) (node (lf 16443154581) (lf 1657386792527921232) (lf 136354475212896) (lf 16443154581))) (node (node (lf 7674638247921714299016) (lf 128656552321162) (lf 3359031) (lf 7674638247921714299016)) (node (lf 18144022437905) (lf 1540279456911376406) (lf 136349106503696) (lf 18144022437905)) (node (lf 6862972516324592599178) (lf 123709823778976) (lf 123157516910646) (lf 6862972516324592599178)) (node (lf 35737953558553) (lf 133605831098546) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 1204363) (lf 1532063) (lf 1024107) (lf 1204363)) (node (lf 30238650327059) (lf 1712209) (lf 3490135) (lf 30238650327059)) (node (lf 319523) (lf 66526963769369) (lf 10469507100) (lf 319523)) (node (lf 1450033) (lf 108807751456828358694338600) (lf 1015872) (lf 1450033))) (node (node (lf 110510650499207) (lf 113812943986823) (lf 3326211) (lf 110510650499207)) (node (lf 84628054252200188107210760) (lf 132505178595473) (lf 3342697) (lf 84628054252200188107210760)) (node (lf 1368103) (lf 136903761928345) (lf 126454441230366) (lf 1368103)) (node (lf 6863008549520194945170) (lf 129758144512202) (lf 14362312790) (lf 6863008549520194945170))) (node (node (lf 25840603750411) (lf 14564335817) (lf 3227941) (lf 25840603750411)) (node (lf 1302559) (lf 117661972979858) (lf 85771570872336) (lf 1302559)) (node (lf 12416524455) (lf 123160135106764) (lf 16107462768) (lf 12416524455)) (node (lf 1396146674501730326) (lf 132507057856721) (lf 1015909) (lf 1396146674501730326))) (node (node (lf 3422773267) (lf 14832738507) (lf 3522871) (lf 3422773267)) (node (lf 53328528793617) (lf 118211661586583) (lf 10200834072) (lf 53328528793617)) (node (lf 11879686315) (lf 133606435250403) (lf 12214829110) (lf 11879686315)) (node (lf 35737953542169) (lf 136905641320629) (lf 35737953542169) (lf 35737953542169)))) (node (node (node (lf 1006706695) (lf 1441187618644951072) (lf 876635) (lf 1006706695)) (node (lf 87421443301511) (lf 53331750412305) (lf 3375457) (lf 87421443301511)) (node (lf 1368227) (lf 123709622509769) (lf 126454307012636) (lf 1368227)) (node (lf 62126769446959) (lf 132506789404841) (lf 13825163342) (lf 62126769446959))) (node (node (lf 1812062219) (lf 118211393151111) (lf 3514795) (lf 1812062219)) (node (lf 7969822190145161576596) (lf 132506252353737) (lf 3506545) (lf 7969822190145161576596)) (node (lf 56628003266567) (lf 6241869851) (lf 10604216350) (lf 56628003266567)) (node (lf 4094107701) (lf 129207784521898) (lf 15704342618) (lf 4094107701))) (node (node (lf 113809185431691) (lf 15638012041) (lf 3244331) (lf 113809185431691)) (node (lf 88521357582479) (lf 14832804051) (lf 100065222246416) (lf 88521357582479)) (node (lf 12416524425) (lf 1585320401323098144) (lf 11677679662) (lf 12416524425)) (node (lf 12416639143) (lf 1990771) (lf 15704490090) (lf 12416639143))) (node (node (lf 12013723795) (lf 15906513101) (lf 3473729) (lf 12013723795)) (node (lf 53330676293661) (lf 118761685827734) (lf 10201071640) (lf 53330676293661)) (node (lf 15906349229) (lf 958565) (lf 123157785346106) (lf 15906349229)) (node (lf 136901614297257) (lf 66527500640313) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 13355786375) (lf 1745097) (lf 8389566557) (lf 13355786375)) (node (lf 118208171532423) (lf 123709085573325) (lf 3539297) (lf 118208171532423)) (node (lf 10773348927599370633250) (lf 119311441666201) (lf 10940039198) (lf 10773348927599370633250)) (node (lf 132503030800529) (lf 136905372803241) (lf 131955220676686) (lf 132503030800529))) (node (node (lf 13624500363) (lf 1035941177416278150) (lf 3244315) (lf 13624500363)) (node (lf 85232590957988797898440714) (lf 8855446076609906966728) (lf 3375481) (lf 85232590957988797898440714)) (node (lf 127005338427527) (lf 1810525) (lf 524323) (lf 127005338427527)) (node (lf 16443154611) (lf 130307900154029) (lf 1015898) (lf 16443154611))) (node (node (lf 113811198697611) (lf 113813212455051) (lf 3506479) (lf 113811198697611)) (node (lf 18144022470681) (lf 16443449557) (lf 9664413712) (lf 18144022470681)) (node (lf 129205167038635) (lf 123709890896033) (lf 12214337590) (lf 129205167038635)) (node (lf 1515577) (lf 133605898215603) (lf 1515577) (lf 1515577))) (node (node (lf 99516339658901) (lf 1504246261309030414) (lf 3293509) (lf 99516339658901)) (node (lf 53330676293649) (lf 53332287348809) (lf 123155503644696) (lf 53330676293649)) (node (lf 1360113478899417102) (lf 1612345848116068390) (lf 14362001472) (lf 1360113478899417102)) (node (lf 1116994424628740264) (lf 1693419987324829752) (lf 1116994424628740264) (lf 1116994424628740264))))) (node (node (node (node (lf 1138823) (lf 68723839311901) (lf 1121530463204868280) (lf 1138823)) (node (lf 30238650343447) (lf 114363102478478) (lf 3539279) (lf 30238650343447)) (node (lf 123705863938201) (lf 53332287332377) (lf 10201563160) (lf 123705863938201)) (node (lf 11745452199) (lf 1908841) (lf 15704342592) (lf 11745452199))) (node (node (lf 13355901063) (lf 56630687948871) (lf 3227907) (lf 13355901063)) (node (lf 7896026205551422750854) (lf 114912858284177) (lf 3457383) (lf 7896026205551422750854)) (node (lf 1482921) (lf 136904298930377) (lf 117658348077086) (lf 1482921)) (node (lf 133602945179827) (lf 1925227) (lf 126458199326806) (lf 133602945179827))) (node (node (lf 25840603766799) (lf 14027399367) (lf 3490079) (lf 25840603766799)) (node (lf 8117414157133615939724) (lf 118211795902611) (lf 3416479) (lf 8117414157133615939724)) (node (lf 3288670217) (lf 68725987057693) (lf 15033720928) (lf 3288670217)) (node (lf 1499191) (lf 1657386792527921200) (lf 15033401440) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 5436448843) (lf 3424567) (lf 7674638256168252833928)) (node (lf 35736342749209) (lf 1540278906820018198) (lf 9664692240) (lf 35736342749209)) (node (lf 3288703019) (lf 123709555343520) (lf 12214640694) (lf 3288703019)) (node (lf 66524816023607) (lf 2007157) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 1335435) (lf 1433759) (lf 1024091) (lf 1335435)) (node (lf 30238650327047) (lf 53331750412365) (lf 3539287) (lf 30238650327047)) (node (lf 352291) (lf 123709622509781) (lf 117658213859356) (lf 352291)) (node (lf 35737416622125) (lf 108807751488355205353373736) (lf 737347) (lf 35737416622125))) (node (node (lf 110511187370119) (lf 127008023060679) (lf 3350935) (lf 110511187370119)) (node (lf 101715631349911) (lf 132506252353741) (lf 3375473) (lf 101715631349911)) (node (lf 30239724216359) (lf 9150593986187708924056) (lf 128653464518686) (lf 30239724216359)) (node (lf 3825639475) (lf 129758144512170) (lf 15033172058) (lf 3825639475))) (node (node (lf 25840603750407) (lf 15638077641) (lf 3260709) (lf 25840603750407)) (node (lf 1288047087694594070) (lf 5973385299) (lf 86871082516496) (lf 1288047087694594070)) (node (lf 15637749927) (lf 123160135106716) (lf 1015843) (lf 15637749927)) (node (lf 1396146124410372118) (lf 132506990739664) (lf 131956831289446) (lf 1396146124410372118))) (node (node (lf 5570256915) (lf 15906480331) (lf 3350935) (lf 5570256915)) (node (lf 53330676293663) (lf 118761685926086) (lf 10939990040) (lf 53330676293663)) (node (lf 15906218155) (lf 128658297348258) (lf 12482773050) (lf 15906218155)) (node (lf 66524816023577) (lf 134706483601589) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 2617434119) (lf 811075) (lf 876603) (lf 2617434119)) (node (lf 118208171548823) (lf 62127843434513) (lf 3440993) (lf 118208171548823)) (node (lf 1400995) (lf 136904298930391) (lf 131951865233436) (lf 1400995)) (node (lf 62125695688721) (lf 136904835915977) (lf 123159127523406) (lf 62125695688721))) (node (node (lf 2885902347) (lf 127007486173319) (lf 3547567) (lf 2885902347)) (node (lf 7969822190145161576584) (lf 123709085524113) (lf 3539313) (lf 7969822190145161576584)) (node (lf 127005338443943) (lf 6107586587) (lf 12214255651) (lf 127005338443943)) (node (lf 4094074901) (lf 1941613) (lf 16107044954) (lf 4094074901))) (node (node (lf 96216999387271) (lf 8560262142083443769480) (lf 3359023) (lf 96216999387271)) (node (lf 10805829783) (lf 16443416787) (lf 9664200720) (lf 10805829783)) (node (lf 15637881001) (lf 1585320401323032608) (lf 123156980039726) (lf 15637881001)) (node (lf 12282388631) (lf 7852679219) (lf 16107143280) (lf 12282388631))) (node (node (lf 14161207443) (lf 15906611405) (lf 3506497) (lf 14161207443)) (node (lf 35736342700049) (lf 118211594469526) (lf 113259898847256) (lf 35736342700049)) (node (lf 15906218125) (lf 1892455) (lf 128655343566906) (lf 15906218125)) (node (lf 136901614280857) (lf 1693419988130267224) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 10134610055) (lf 1745101) (lf 8389566525) (lf 10134610055)) (node (lf 6715326495144419672198) (lf 132505178595533) (lf 3162467) (lf 6715326495144419672198)) (node (lf 1384611) (lf 136903762043033) (lf 100066161770526) (lf 1384611)) (node (lf 797232803100295312) (lf 132506789159081) (lf 136353267253326) (lf 797232803100295312))) (node (node (lf 86321394720907) (lf 1035945575462789254) (lf 3359007) (lf 86321394720907)) (node (lf 102814874558603) (lf 8855378520966094717072) (lf 3424633) (lf 102814874558603)) (node (lf 127005875298439) (lf 68725987057755) (lf 1335360) (lf 127005875298439)) (node (lf 12685090997) (lf 132507057627309) (lf 126458870415456) (lf 12685090997))) (node (node (lf 113810124955783) (lf 129206375243915) (lf 3522863) (lf 113810124955783)) (node (lf 18144022470673) (lf 16443482325) (lf 123154966773776) (lf 18144022470673)) (node (lf 129205167055019) (lf 123709823844560) (lf 113261912113206) (lf 129205167055019)) (node (lf 35737953558581) (lf 134156727894226) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 117108525703317) (lf 1504245711217672206) (lf 3342661) (lf 117108525703317)) (node (lf 123705863954589) (lf 66526963769431) (lf 10201374744) (lf 123705863954589)) (node (lf 1360113478899384334) (lf 1612345298024710182) (lf 737344) (lf 1360113478899384334)) (node (lf 12550824107) (lf 136905641238745) (lf 12550824107) (lf 12550824107))))) (node (node (node (node (lf 1204359) (lf 1532087) (lf 136904768684216) (lf 1204359)) (node (lf 47830836387863) (lf 114363102445710) (lf 3359063) (lf 47830836387863)) (node (lf 123705863938193) (lf 66526963769417) (lf 86871887822876) (lf 123705863938193)) (node (lf 96218744414351) (lf 66528037642343) (lf 16107044928) (lf 96218744414351))) (node (node (lf 13356032135) (lf 118211393167559) (lf 3285391) (lf 13356032135)) (node (lf 1253401) (lf 132506252353743) (lf 3539303) (lf 1253401)) (node (lf 1482925) (lf 123709622395033) (lf 10603937822) (lf 1482925)) (node (lf 133603213615283) (lf 130307900334283) (lf 131955757547606) (lf 133603213615283))) (node (node (lf 43432789811215) (lf 14564270279) (lf 3522847) (lf 43432789811215)) (node (lf 8117414155484147122316) (lf 133604958691475) (lf 3383707) (lf 8117414155484147122316)) (node (lf 7046897705) (lf 123709890928797) (lf 15436374118) (lf 7046897705)) (node (lf 1396146674501828646) (lf 1657386792527724592) (lf 15435874405) (lf 1396146674501828646))) (node (node (lf 1812111379) (lf 7315628109) (lf 3473719) (lf 1812111379)) (node (lf 53328528793625) (lf 119311441748167) (lf 85772107743256) (lf 53328528793625)) (node (lf 4094009387) (lf 1859683) (lf 131953610063926) (lf 4094009387)) (node (lf 31339772715033) (lf 112434676543674628493180980) (lf 31339772715033) (lf 31339772715033)))) (node (node (node (lf 1335443) (lf 1441187618913452064) (lf 1024059) (lf 1335443)) (node (lf 47832447049751) (lf 53331750412361) (lf 3391835) (lf 47832447049751)) (node (lf 417827) (lf 136903762043093) (lf 10469720092) (lf 417827)) (node (lf 35737416622121) (lf 136905372803303) (lf 1015875) (lf 35737416622121))) (node (node (lf 900812294115631238) (lf 118210990497927) (lf 3449251) (lf 900812294115631238)) (node (lf 6789122479188201341064) (lf 123709085556881) (lf 3457393) (lf 6789122479188201341064)) (node (lf 56628003282983) (lf 6241869907) (lf 131951999451166) (lf 56628003282983)) (node (lf 4094074931) (lf 129758144315562) (lf 827482) (lf 4094074931))) (node (node (lf 43432789794823) (lf 14027399305) (lf 3326245) (lf 43432789794823)) (node (lf 1288047087694594062) (lf 7852499029) (lf 10939924496) (lf 1288047087694594062)) (node (lf 12416589993) (lf 123160135041180) (lf 1335420) (lf 12416589993)) (node (lf 12416639155) (lf 132506990543024) (lf 136354877866086) (lf 12416639155))) (node (node (lf 5570453523) (lf 13758980237) (lf 3375425) (lf 5570453523)) (node (lf 35736342732825) (lf 972895731106496662) (lf 100065759117336) (lf 35736342732825)) (node (lf 12685025453) (lf 827491) (lf 117660227125306) (lf 12685025453)) (node (lf 101717107974297) (lf 136355885252788) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 10134560903) (lf 11953940565911115726914) (lf 745531) (lf 10134560903)) (node (lf 118207768879239) (lf 62128917192781) (lf 3490145) (lf 118207768879239)) (node (lf 1466531) (lf 123709622509721) (lf 136349911810076) (lf 1466531)) (node (lf 62126769446929) (lf 136904835915945) (lf 13825253454) (lf 62126769446929))) (node (node (lf 11476787339) (lf 127008023044231) (lf 3424537) (lf 11476787339)) (node (lf 7969822190145161560200) (lf 132505178546321) (lf 3309941) (lf 7969822190145161560200)) (node (lf 127005875314855) (lf 6107521051) (lf 12215148598) (lf 127005875314855)) (node (lf 7852171285) (lf 132507057873101) (lf 16241279066) (lf 7852171285))) (node (node (lf 113809185431687) (lf 1663051) (lf 3440943) (lf 113809185431687)) (node (lf 10805829775) (lf 14295916693) (lf 113259361976336) (lf 10805829775)) (node (lf 1400875) (lf 1585320401054597152) (lf 131953073193006) (lf 1400875)) (node (lf 100617327796375) (lf 134706483716307) (lf 16241361010) (lf 100617327796375))) (node (node (lf 14161436819) (lf 44535523139655) (lf 3522881) (lf 14161436819)) (node (lf 53328528744465) (lf 1777753) (lf 117657945423896) (lf 53328528744465)) (node (lf 1433647) (lf 1612345848116297798) (lf 12483264570) (lf 1433647)) (node (lf 136901614182553) (lf 1693419988130267192) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 11208351879) (lf 14228750536) (lf 8389500989) (lf 11208351879)) (node (lf 7896026205551489900690) (lf 114912858316945) (lf 3342691) (lf 7896026205551489900690)) (node (lf 1417379) (lf 136904298930389) (lf 102265185058846) (lf 1417379)) (node (lf 1080961229026328744) (lf 1080992019110232232) (lf 13825441870) (lf 1080961229026328744))) (node (node (lf 95118293082253) (lf 7047028807) (lf 3408159) (lf 95118293082253)) (node (lf 837756402512576650) (lf 8855446076609772716176) (lf 3449251) (lf 837756402512576650)) (node (lf 6715398561535624495238) (lf 53332555816989) (lf 13825064995) (lf 6715398561535624495238)) (node (lf 12416622741) (lf 131957301805228) (lf 128657893703776) (lf 12416622741))) (node (node (lf 6420178585566483398790) (lf 129206509461643) (lf 3277107) (lf 6420178585566483398790)) (node (lf 35736342749213) (lf 1761367) (lf 126453501706256) (lf 35736342749213)) (node (lf 129204361715851) (lf 1013430876934635680) (lf 117659958689846) (lf 129204361715851)) (node (lf 31339772813337) (lf 134156727894194) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 954862087519248530) (lf 114912858300615) (lf 3359055) (lf 954862087519248530)) (node (lf 123705863954585) (lf 53332287348761) (lf 126454038577176) (lf 123705863954585)) (node (lf 1360112928808026126) (lf 127558852821190) (lf 15033172032) (lf 1360112928808026126)) (node (lf 12550824091) (lf 136905574121688) (lf 12550824091) (lf 12550824091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155626e81950aa9 0x15460ca81970aa1 0x1544268819309a9 0x1546125821e89a3) (w 0x176e14482450509 0x11bc21ec4c70879 0x177e25f84568bbb 0xdc02f45e18946)) (q (w 0x179614f82848bc7 0x110223bc43508ed 0x11d22f3c4a3097e 0x17a622282130866) (w 0x11c42f5c4bf0979 0x17be1b5837e8bdb 0x11522f8c31b043d 0x12fc24a4455898e))) (q (q (w 0x3b41ab4495897a 0x17ce21e8492897b 0xe8a2fac4c70925 0x7414345f7829a) (w 0x154613485508bf3 0xa9410f45fb850e 0x96c10f429f853e 0xa9621a844684b7)) (q (w 0x84a2fec3d70755 0x12c422145ff8326 0x105c2d6460188b2 0x181604b82f28c07) (w 0x181e20984150ae1 0x13722fdc5fb0511 0x42304c0ed01d2 0x71a305c1170352)))) (q (q (q (w 0x7041f7460d83ca 0x91412582f28383 0x184630080ce8c1f 0x184e073808501a1) (w 0x101a30ac1b90355 0x17740684617863a 0x126424b45dd8422 0x120230dc4750c33)) (q (w 0xacc1b244818962 0x120e24c84828963 0x10bc232461d88b6 0x15c42068576885f) (w 0x150e2a180108aef 0x4230fc54f0021 0x1514008453d8a7a 0x14e629c80108a8b))) (q (q (w 0x11622f8c3110be1 0x11cc0be84598862 0x188e14d821e8c43 0xfe2231c4c708c5) (w 0x118c23746258bda 0x11a2314c1cb0c4f 0x18ae22281cb0866 0x1104244c4bf0911)) (q (w 0x18be26384868c5b 0x10bc22044bb8976 0xf2421a84b48c63 0x14de29b8010896b) (w 0x124a21ac43508b9 0x10cc22246338c5e 0x68c213845e8867 0x153c0944427889a))))) (q (q (q (q (w 0x46c216844e888b 0x113630d8210885b 0xeb20aec15d075d 0x1884108444f86d6) (w 0x11fe263847e88bf 0x110a247c4c5091d 0xe3c2d244c58902 0x177c232454f8b4e)) (q (w 0xa0c01c805e88cb 0x105c2d945a5850e 0x3422bac6070aea 0x180406845a78bd2) (w 0xb1417845df82fa 0x9441e842c58622 0x10c425745e98496 0xefa31ac3c90c0f))) (q (q (w 0x8d4143463784e6 0x18ee0c882128c73 0x16c231ec14f0339 0x95231fc5610262) (w 0x11940bf425582aa 0x1124261842288cb 0xfda211c11b0006 0xc2c1fc4641870a)) (q (w 0x191601282868c87 0x191e0f181e50a05 0x190a324c2a3043d 0x4c41be464383d2) (w 0x193621884668c97 0x193e01b80390765 0x84c257843108e5 0x12be31381c88863)))) (q (q (q (w 0x71a252c64d0949 0xa9c1ae464d8262 0x155c0c884e08ca3 0x194e0bb81930aaf) (w 0x16222abc4d10aad 0x8a4143465583d2 0xbc4123823a8caf 0x89c179465985ea)) (q (w 0x128a32ec3130cb7 0x89c14144a3897e 0xf3c0a883a08cbf 0xc4c10f4661879a) (w 0x8cc17a4313861a 0xc96192821e8cc7 0xd82332c2d3043d 0x12940e540d581aa))) (q (q (w 0x5541cf44a586f6 0x188a333c3ff0806 0x12d422e42a18542 0x12d6276801088bb) (w 0x87a08ec11d0021 0xd9c1ef42b38566 0xd94138836089db 0x113622683528c47)) (q (w 0xd361a6821d069d 0x18121a7c4990965 0xb741ee44b38be2 0xffc0aa840285bb) (w 0x109e213811a82ab 0xb820d8c1b107aa 0xd4a1eac0cd0c5a 0x19a606686058be6)))))) (q (q (q (q (q (w 0xf72335c0870199 0x18c4068466d86d6 0x814107466f8392 0x1896312820e8ce3) (w 0xd741b081070579 0xd5a15ec21d0436 0x19d617186738c66 0xc9e1938321043d)) (q (w 0xaca18fc31f0649 0x17cc1ab42b3855a 0x17ce11882f4864b 0x15621a7c34f092d) (w 0xcd41704497881a 0x131c2238487019a 0xcd624d849308f2 0x111e170862d01a1))) (q (q (w 0x4dc243c3930701 0x131e1478356826f 0x85a24bc4970aa5 0xa4057447d88fa) (w 0xefc09c84868ab3 0x16414444878252 0x122e24c848a8cef 0x126624d84770ce1)) (q (w 0xbc2235c47908d5 0xa0a338c2ed004a 0xd4a33cc2850042 0x8ec17644998932) (w 0x19e411e423b8ce2 0xa441e346798506 0x19f618a86668cf7 0x33233fc31506b9)))) (q (q (q (w 0x9cc1ae4681811e 0x124425b468384ea 0xf9e10b83e708f6 0xdde1b3838706ed) (w 0xe5c1c0814b080d 0x73e0e783de8297 0x6961f581a507bd 0x12de13080050471)) (q (w 0x1a161c080270471 0x17dc1c1468786fe 0x96433c45f786fe 0x85e23d82168cf3) (w 0xf741f181bb07dd 0x1a2618a823a88f7 0x100a198c33104f1 0xc3411d468b8646))) (q (q (w 0xeac01d82608d1b 0x17d4250468f875a 0x17d611882ec8943 0x33a348c38f0799) (w 0x78c1094047808e 0xdb608c836c8d27 0x58a09fc113027d 0x45c0d54163822a)) (q (w 0x185608b86148357 0xe2a0acc10d02b1 0xdc41c6438b86e2 0x68e08781a2871b) (w 0xb121b4c11106d1 0xd1c15e42c58122 0x6c61b981b0857b 0xa1b9c009090d))))) (q (q (q (q (w 0x10ac00144298852 0xe21280028857 0x46a212c4490235 0x12fc21b411b8896) (w 0x10e623c8438886f 0x1142224c4c30939 0x12e4001444b8986 0x46e25c811a8007)) (q (w 0x85a214c4910851 0x11b421542178922 0x44e08980108857 0x42090c1210021) (w 0x45400841198232 0x45e08b8010822b 0x4208fc11f0021 0x151c00844518a36))) (q (q (w 0x11e62a5801088db 0x42243c5090021 0x240944011899e 0x3600681288013) (w 0xda2007c00f0251 0x6c2094c36f042a 0x4f40d541b1821e 0x8dc0b18383024e)) (q (w 0x1dc08b81fd0596 0x45c11b82ca842b 0x2408b436980ee 0x9d41e7436f801a) (w 0x10a621484608923 0xf8a16ec2d305b9 0x10b2230c3df05aa 0x181c1e342038406)))) (q (q (q (w 0x12e603a82ca893b 0xd8a25fc0770595 0x130e1a482af020e 0x133e10985ed07f5) (w 0xefa276c1a109d9 0x146e1d9850982da 0x12a22a3c08105e5 0x8417a4217842e)) (q (w 0x12a6116837e85eb 0xeaa2a5c36b08f5 0x10b425545ed86d6 0x1a5e11682ec8d2b) (w 0x83a34cc61b06a5 0x9241c0469b883a 0x9ac347469d8706 0xbca34fc36b0bda))) (q (q (w 0xacc1b146a1846e 0x1a8c18683608d47 0xecc13a85088d4b 0x9c09f45098756) (w 0x74c353c38106fe 0x74e1c0814b080e 0x1aa61db82b10799 0x87a355c3b70755)) (q (w 0xc3c10f46ad8732 0xe541bf43198632 0x12a61ca84a88d5f 0x1a1e1bf82470d0d) (w 0xc8e1958323043d 0xf32195c6650475 0x5ac0ce46b1876e 0x1ac615986b08d67))))))) (q (q (q (q (q (q (w 0xf7a35ac0850199 0x12a225fc3dd097e 0xdac0e946b786d6 0x1126224842483a7) (w 0x87a35cc23106fd 0x5b40b146bb84b2 0x8cc2fc82f28d7b 0x1afe16a821e8bf3)) (q (w 0xecc360c0370509 0x96435546c384be 0x125624a83528d57 0x4fa362c08f01a1) (w 0x97c14246c7803e 0x1b2e1f483dc8d93 0x9642f246cd8586 0xa0a367c21f0bcb))) (q (q (w 0xa7432446d184b2 0x197e151865e8c93 0x19e20e9c38f03a5 0x9ac33246798432) (w 0xbcc03a85f48ccb 0x7dc20346d38462 0x8a435746d5872e 0x1b5e139821e8d5f)) (q (w 0xa1a36cc34f0791 0x17e42d2422b8456 0xdac2fb46db844e 0x8c03a81128bef) (w 0x15ac20685608dbb 0x1b8618b82f28dbf 0x1262371c40d0ad5 0x7b42b44345868a)))) (q (q (q (w 0x1b961b583b28933 0xbcc373c2d10bf5 0x1092331c6630466 0x87a212c18d031e) (w 0xf72374c349068e 0xdac16dc2db05a2 0x1bb602d82888dd7 0x12f2377c2d10595)) (q (w 0x4d41c044bd8c66 0x12e616884b8826b 0x133a319c2a906c5 0x322267c193070e) (w 0x146a038c0c500e2 0x87a28dc5ed06d6 0xfac1ef46f184a2 0x2e406746f3834e))) (q (q (w 0x8cc02b82868deb 0x1be625183788def 0x1bee17686dd05e5 0x84a22ec45d02f9) (w 0x6ec0d546298c52 0x1bfe1f183dd0dfb 0x18a2380c1670845 0x2642a1462983c6)) (q (w 0x53409f47038136 0xeaa1bfc37f0706 0x12d235ec3b30d7a 0xe0a25ac4f70132) (w 0x8841be47058462 0x1c26118837e8e0f 0x4be099812f0845 0xbca099c1930d25))))) (q (q (q (q (w 0xe0a349c2510492 0xbca385c01f0042 0x2c050470d845a 0x4c42de470f800a) (w 0xd941a382a08e23 0x1c56124823c8e27 0x100238bc3990799 0xefa378c6150de2)) (q (w 0x7e4091814f07a2 0x87c2a882510802 0x1bcc1d683b30646 0xf7403b86f103fa) (w 0xeca2a8c2db07be 0x8e2378c3ad04da 0x57c361837f05ce 0xda41c14719800a))) (q (q (w 0x49c0b181150276 0x1c6403b81fd0356 0x86413983b7073e 0x1bc40fe81ab024a) (w 0xe0c1cf436980ee 0xb9c0c18185079e 0x97413484bf02c6 0x49c20083690756)) (q (w 0x7f40d58615024a 0x1dc2a882190de2 0xda616d83df07ba 0xe7e02480510999) (w 0xe7c291804509ad 0x15f4206858a8803 0x1c6620685ac8aa3 0x10342c9471b8b8a)))) (q (q (q (w 0x89413d471d8b3e 0xa6414884d68e3f 0xa541e447218792 0x175420685b48e47) (w 0x1c4638885628e4b 0x64c393c1310c51 0x16c420685d08e53 0x148407584d48e57)) (q (w 0x2142d3472d8afe 0x1cc61dc83ac8e5f 0x159c2a786810a5d 0x153c31881c68a9f) (w 0x181c1e1454f8ace 0x71e36f81c708ce 0xe0c145812b0a9e 0x45c3858235050e))) (q (q (w 0xdd41c281a104be 0x1411c837e8787 0x2e428a454f84c2 0xf0c0e385b50a5e) (w 0xa1c14583850342 0x8d41c1812b0e16 0x2c406c825f022e 0x8d41c186dd0032)) (q (w 0x31c2a7825f022e 0x82c10481ff03f2 0x87c36682dd05ae 0x1bc439881db0cce) (w 0x5d40b983b50766 0xdbc30a815b075a 0xffc0aa84030372 0xf7c1ee807706d2)))))) (q (q (q (q (q (w 0x194304872c818f 0x23c337417381b2 0x15fc2688720838f 0x155c2d341ff8b0e) (w 0x344221860703fe 0x1034293417382e6 0x10040b981ff8a66 0xd9403286db092e)) (q (w 0x1a4c0fc8081015a 0xe140ed820b0412 0x86c25f824d04a6 0xeb40ba8171018e) (w 0xdbc30a815b0e62 0xffc0aa84030372 0xf7c1ee807706d2 0x92c126840480ef))) (q (q (w 0x15e40288520815b 0xf7c23081c0818f 0x5ce24a83f882ab 0xe0a0bac69d0471) (w 0x8942bd41b986d6 0xdac1c041c18b06 0x94e16982ca83f3 0x166a016c02d0161)) (q (w 0xe8214cc2930532 0xacc1e843698d26 0xf0e16486588743 0x10161b0862306a1) (w 0x125610c821b06a1 0xabe15782b5043d 0xd722a7c29106a9 0xf122abc2db05ba)))) (q (q (q (w 0xacc1ae4615870e 0xade15b821e8c47 0x73e1b581cf00ed 0x17ba32cc33d0a4d) (w 0xb2a123c251048e 0x5f2128c239000e 0xe4410f461d8c3a 0xe5410f4391876e)) (q (w 0x1b3612683a28d27 0x1b6e17e830109f5 0x1b6c28182ff0b85 0x168c18584f68db7) (w 0x16422d4c6db0b52 0xba36dc4f505fe 0xc9c258402f849e 0xae420046dd8432))) (q (q (w 0x75437e4401854e 0xb0c17883dd00e6 0x1ad2039c46105b6 0x3ec29441d581b6) (w 0xd92304c609099a 0x1442ae46b58626 0x18de09386368dfb 0x1cb225cc2e90971)) (q (w 0x3c1b746098c12 0xa8e151871686df 0x28a097c10b025d 0xf7a04fc09f000e) (w 0xbd2051c46107de 0xdac34242f5803a 0xa4c27246858bde 0x1a741d147218b3e))))) (q (q (q (q (w 0xe1c2ec472d8702 0x5ac0b147338ba2 0x1cd622785ed0076 0x16521c5c6950715) (w 0xefa34ac4dd052a 0xe0a1d6c3ad0de2 0xd24189417582ea 0x3400781188e6f)) (q (w 0x3c08947398012 0x93412584068e77 0x7c40f987388497 0xb7c04d84b483e3) (w 0x3c004811483e7 0x1664098855c896b 0x1cfe2f0817c8e7b 0xe322f0c5e106f1))) (q (q (w 0x21427b4217842e 0x4c42524741811e 0x13bc043855e894b 0x39c26e455f8e82) (w 0x4c42ef474181c6 0x15a409885ce8e87 0x9f6028827c8b9f 0x13b23a2c08f0395)) (q (w 0xfdc306837907ca 0x13b62f5842f0946 0x5e2218c4310e45 0x64c108460d82ae) (w 0x1d2602885948e8f 0x169a3a5c0510bbd 0x161a3a6c191008a 0xc9a268c65309a2)))) (q (q (q (w 0x39429546538692 0x12bc099474f89fe 0x105c2d044af83c6 0x16ac20685a08ea3) (w 0x80610082028b43 0x80e1a1834108f9 0x15ba183c307098d 0x9641d743418ea2)) (q (w 0xaa41b244c7876e 0xd841a382ae8adf 0x130c193875186ca 0x168c26c850d0ea7) (w 0x36407680e901be 0x1c8a26cc0e509ee 0x11841654197832e 0xabc1b244f787c6))) (q (q (w 0xa6e14d83268a1b 0xd722d1c3e50c81 0xe641d046418542 0xd8c19082ae8e47) (w 0x8fc1c6475586c2 0x87a11fc37906fa 0xde61e785e904ea 0xd9211fc129047d)) (q (w 0xd1c1a482a1063e 0xd941a4831e871b 0x157c29245e986c6 0xde616c83788eaf) (w 0x5d23acc60102f5 0x5c41d7417586d6 0xef4356417182d6 0xada1dec3cf07a2)))))))) (q (q (q (q (q (q (q (w 0xade1de82b18562 0xd821cec39d043d 0x4243aa43bd863e 0x103420585b28d5b) (w 0x16ce0f2820e8817 0x1d562ec840d0b71 0x102620684090b6d 0x10242dd84110bad)) (q (w 0x68e21481a28813 0x10462ec833d0b71 0x1812214c41b0c49 0x103426d45b7867a) (w 0x18c43a245d789ca 0xc21d80ba8c0b 0x344300817e8007 0x10ee02285de8177))) (q (q (w 0x1ac0d146018322 0xcbc1ea406b821e 0xcbe1dd83ae8347 0x1da1ddc2250c95) (w 0x19d21eac3d907b6 0x88e11182fb051e 0xd4a197c15b065d 0xa4427043d985fa)) (q (w 0x19a214cc29909ae 0x104c2dd46258172 0xf42205c40b0ba6 0x104e155839b0336) (w 0x13ba2e9c6fd0a39 0x13ca24cc6470932 0x13a2323c6470caa 0x195616f855f0112)))) (q (q (q (w 0x19a627c840d0a09 0x34233ac15b0e61 0x1d6e04386fd80a2 0xeaa25ac00d0969) (w 0xcfc312475d8d76 0x138c0f284d2867f 0x18960c9867a89c7 0xd3e312834f0a9d)) (q (w 0x189614886d90a9d 0x19ee272833d09b5 0x17fa32cc6590a65 0xcc230dc54f0c36) (w 0x6442eb4331890a 0xcc619883548db3 0x103e20b840f0b75 0x1cfc1bd45778aee))) (q (q (w 0x4c430e871e8e7f 0x1be03781b08c3b 0x6c62b684170af9 0x68a313c6270e89) (w 0x189c10941a38666 0x1084214462781da 0xcd40d183528853 0xcd60dd836e8347)) (q (w 0x150c3afc4170a71 0x1d8e03d80ae8ec3 0x7323b2c39b0c2d 0xfac201446588ca) (w 0x3cc1a2476783ea 0x15740f2859c868b 0x1da6070850a8b3b 0x5460a8816b0969))))) (q (q (q (q (w 0x1dae1b7800f09ed 0x147e29684150a3d 0x13ca296c36f09ed 0x13a23b6c0ed01ce) (w 0x13c23b7c0ed01f2 0x68a3b8c4f9082e 0x14b2043c08705fe 0x150a0d1c00f0e72)) (q (w 0x3e007800d0012 0x1612296c2250b99 0x16aa3b9c56d082a 0x1bd23bac50505fe) (w 0x1bd628c859f00a2 0x1dde07580f709d1 0x1ddc26680e70991 0x164c02484da8eef))) (q (q (w 0x1de40ca817c8ef3 0xcb23bcc5b509b6 0x8c4179432d843a 0x1df60b083b28ef7) (w 0x1cee00680090e75 0xf223bfc2310bf5 0x18440bd4781895a 0x13460bb84d08c23)) (q (w 0x19520f9c09503e5 0xdc41c54655838a 0x1c8e10d87228717 0x1d323a9c1030ea5) (w 0x66415b474d81d2 0x386070833e856f 0x12d2149c29304f1 0xc84351433f82da)))) (q (q (q (w 0xbf42d5432186c2 0x8842a345ab8b8a 0x1a5e34b821e8a8f 0x133a1d6c1150759) (w 0x1dbc29044cf83da 0x3dc26a46a38eda 0x15b407c84f081ef 0x15b6103857689e3)) (q (w 0x106e20e841b0899 0x13ca226c0530d91 0x1da429040f781ee 0x3cc07685068ed3) (w 0x3b429540f38ed2 0x3b422847698b06 0xec360476f8a7a 0x48408b80a28077))) (q (q (w 0x7042bc40a38232 0x7063248282822f 0x3ee07d80f90991 0xd2a360c2ab0899) (w 0x39427a478385ba 0xe601c82868f0b 0x2c233ec3e90cf9 0x64c310478785ae)) (q (w 0x16436447898bfe 0x1bec08c87048d93 0x5fa369c2310da6 0x19543ab478b886a) (w 0x11ec33285088cab 0x47c1d6475785ba 0xbbe11782ee875b 0xbb21d6c1190759)))))) (q (q (q (q (q (w 0x58408a4245848a 0x2d40df807e82c3 0x191c2ad407f8162 0x160c3a1855a8c8f) (w 0xbca3c6c521018e 0x132a010c021003a 0x14a23c7c0e901be 0x1d063bb84fb0e82)) (q (w 0x16162df80ed0b09 0x16fe29380ed0af9 0x1dde29380df0a1d 0x142c27980db0a41) (w 0x139e07284e681b7 0x3f637480fd0961 0xdac13a82dd06a1 0xe6c35947918d3e))) (q (q (w 0x1ac433083af079e 0xd6c080868304d6 0x8ec169840506a2 0xd6e10684950f22) (w 0xe6e10c821b0695 0x3ec27d80f509b9 0x1a0e2df85ac81f7 0x1a7c1b582750f05)) (q (w 0x124613884908d63 0x198613882750cc1 0xd1c1a4869307fd 0x139e06f84e687ff) (w 0x135a359c2b506c9 0x1e0e2bc852301d2 0x14a23c9c22f0965 0x3cc2bf851101be)))) (q (q (q (w 0x144631580cc81e7 0x1e5603c80910161 0x15fa13bc27706ed 0xdfa07bc0fb01ee) (w 0x8b434e82f30046 0x3bc28340fb86d6 0x36e06d84e709d2 0x3be33083130655)) (q (w 0x10c2195c2d30d19 0x40428285d703da 0xf22080c0d901fe 0x181c1d8833904ee) (w 0x110c0ab848f0946 0x1bd4308843f0882 0x4040ff80b900a2 0x162c2e887330326))) (q (q (w 0x1c942cf85190bb2 0xd6411d82c1081a 0x125c077833b01b2 0x9d4135857702ba) (w 0x102c3c8832b06a2 0x1412080c495069a 0x101417b8317099e 0x1c942ec858b0ba2)) (q (w 0x57424b80ef081a 0xd4413a826b0aee 0xd3420587910656 0x162a080c101092a) (w 0x7fc13bc51901be 0x15dc080820b081a 0x37c10585268203 0x4240f684f88673))))) (q (q (q (q (w 0x65c20c84db07ee 0x11cc2f586070c2a 0xe1c06c874708e2 0xbdc20241978326) (w 0x181c30a841907ea 0x1d1c23884730bd6 0x125c0c981970672 0xe1c13a826b02ba)) (q (w 0xcac2d885b506a2 0x814205879101de 0x15c42dc850f0afa 0x103c08085930b76) (w 0x752077c34d092a 0x145c29885690172 0x6543c041018a06 0x1de426d8455052a))) (q (q (w 0x159a0cbc5b50b26 0x18420eac50103c6 0x146429980510172 0x117a19cc40d0b3e) (w 0x158410280510262 0x143c2be85b10a4e 0x7c419c85930b76 0x5c40c18403092e)) (q (w 0x12440ab83d70316 0x19941ad83af0756 0x3641a882750d12 0x102c3c8832b080a) (w 0xd340778315092a 0x137c09884d282e3 0x5c42fe86668307 0xcac332835104ea)))) (q (q (q (w 0xc5420587910d12 0x3be24a834d01de 0x5c60ed80810e99 0x1a5c1eb84a90dd1) (w 0xd1c1a4831507fe 0x8dc09d838283e3 0xce634c81328657 0x5721a4c0850df9)) (q (w 0x15da0aec27504d6 0x2143a5434d8412 0x14cc28281910262 0x167c2c585d10ad6) (w 0x414083840d0bae 0x3ec258849701b2 0x81c39b86e90416 0x3bc1a685770816))) (q (q (w 0x1d5c39b80fa86a3 0x3a4295435986d6 0xdde08386b286b7 0x14ca1c1c1e509d9) (w 0x115c0be80510416 0x1ccc0c981310706 0x162c2e8856b0bb2 0x125c20687250b3e)) (q (w 0xd341a883590aee 0x15dc10380ef0816 0xb4c16c823a86a3 0xb64330834a85b3) (w 0x102c1a886b10736 0x1ccc076862486b3 0x162c2e285330326 0x82c20687250b3e))))))) (q (q (q (q (q (q (w 0x102c35885770676 0xd3424b835106b2 0x41c1dc863c86a3 0x12c438b8723080e) (w 0x11a159c2b30732 0x9e42eb833701d2 0x1412023c28b055e 0x17a406c81050266)) (q (w 0x10cc241846f008e 0x1440be845b08aa 0x15ac29981930262 0x1c942cf858b0ba2) (w 0x125c159820b081a 0x1ba40f883470816 0x15dc10480ef062a 0x1832023c56d06a2))) (q (q (w 0x9d424883af0316 0x4c42f0833784d6 0xd9c20685d10ad6 0x9c41e683ab070a) (w 0x57424b826b04ea 0x4c42b343598696 0xf5c33343b18b9a 0x78c30d43c98476)) (q (w 0xf2428443ff81f2 0x15ac1ff8505063a 0x1c942cf858b0b8a 0xd4419d8359081a) (w 0x15dc0ae849704d6 0xe6c35882d90696 0x11e2b6840b008e 0x13e426d80850e99)))) (q (q (q (w 0x3f408281070a4e 0x65a07ec6e90962 0x3f42da838706ee 0x3ec2a985b10262) (w 0x3bc39b86e90412 0x79420785710816 0x3ee02385610afa 0x154c2da85bf0c35)) (q (w 0xd2c0ae86610416 0x15c42c9833b05b2 0x1ac41cd857d081e 0x3ec02385ad0816) (w 0x16e42b0857d03ca 0x5c426d40fb808e 0x3f6157824b0c1e 0x364082813309f1))) (q (q (w 0x115423780fd0bd2 0x149c0c9805102fa 0xacc098820b0b6a 0x1ba410485b10aa6) (w 0x3bc1a3831503e2 0x103c2b885930816 0x11c2be80fb0ac2 0xd9c1c286f881df)) (q (w 0xcdc1d583cd08ae 0x3ee135827504e2 0x1441a7841f08bd 0x64c10585270b7e) (w 0x3ec2da40fd8afa 0x5742a9813101fa 0xd2a07dc5710676 0x16b42d880fb05b2))))) (q (q (q (q (w 0x102c077839b0d62 0x158420785bb0b26 0x103c2b88207008e 0x18ac37e4047808e) (w 0x3ee21b847081df 0x133207ec08501dd 0x14c2078c50701e2 0x3f2099c5c301da)) (q (w 0x1e3c07840fd8262 0x157c32a851c81e3 0x12fc1f5876a82bb 0x65e31682e482e3) (w 0x7c615683cb0d1d 0x30a125c54704f5 0xc2423e403d807a 0x14c14340c3860a))) (q (q (w 0x9ee1bc836484e3 0x12b41aa8267078d 0x1afa133c2970926 0xace20384030732) (w 0x2a216cc75901a1 0x1c0207dc5ff01f6 0x1a401a80150282 0x344067817d02f6)) (q (w 0x560d982a5086a 0x84201ac1470715 0x5623b8213002a 0x20c05480670199) (w 0x1a6104849680cf 0xb3c0db829707cd 0xd5c1a983890836 0x17ac30c83fb07f2)))) (q (q (q (w 0x17fc07d847108ea 0x14f2041c19303da 0x1a1a067c09b0132 0x1a4433c40fb871e) (w 0x5061518649043e 0xf420bdc4990c8d 0x9a434741b78732 0x39431441ed8756)) (q (w 0x16742bc4211810a 0xa8e072866a852f 0xf3a167c20b0a49 0xb3c1a043058556) (w 0xc82167c57b09b2 0xd4a184c6dd0dd2 0x1bf40344321867a 0x494093819e866f))) (q (q (w 0x67e0c98210824f 0x11f2184c1050611 0x108a17cc2f905f6 0x5140098169036a) (w 0x2ac10980670152 0x15f2009c20f01a2 0x96420540a98eee 0x1022055c56f064e)) (q (w 0x2ac33c81458bda 0xc9c13a83170552 0x2ae20586ad0ade 0x15ca0b4c76d0afd) (w 0xedc0a041b5882a 0x84e33982e08283 0x1cba15dc2bd0575 0xe1c25242bd83c6)))))) (q (q (q (q (q (w 0xc9e14f865685f7 0x18ea19dc1e30395 0xd060c880450c42 0x65e04781970d89) (w 0x13ec29480e502d1 0xbfc26441698d46 0x130c08383bc868f 0x1964294434b8dd2)) (q (w 0x1bf4262827c869f 0xa6434a85c086a3 0x15543a0843a8533 0xd2065c0cb09ba) (w 0x22417142418482 0xa24134828686b3 0xde63c2852286ef 0x16921c4c0510029))) (q (q (w 0x3b40da438b84e2 0x6d628f87730b0a 0x142c29080dd09a9 0x3b42e240dd81e2) (w 0x8643c940f18b16 0x2ae08480aa8737 0xd0215ec0e50579 0x86c33e434181d2)) (q (w 0xc9e10d8326877b 0x21a1c5c0050715 0x86c15d408781ce 0x20e18580828577) (w 0xaea0f8c2a703e1 0x1bc1fc42a7843a 0x82c2ba406f85c2 0x5ce17e81728577)))) (q (q (q (w 0x1bea185c29f0ded 0x1c2c11880050efe 0xa121e4c7090e0a 0xd421f3c5db0dae) (w 0xcf427c43ff844a 0xd5c1aa82ff0eea 0x13c42b942df85be 0x10163b485bc867b)) (q (w 0xf3220ac3bf0d1d 0xedc0f683cf02a2 0x2142b041518de2 0x2142b543cd89f2) (w 0x10661e6840d0a0a 0x6a616481a907c5 0x162220dc1ad00d5 0x1d2429441338266))) (q (q (w 0x14bc028859a883f 0x4c4371863e8847 0xcfc1d944318e56 0x14b42cd433f8756) (w 0x161c14885788757 0xc7e18f8406887f 0x6961f581a500ed 0x180c19e43eb867e)) (q (w 0x3e60d8877101f2 0xd4c1ab828f0405 0x192401c865e8363 0xad41a54039844e) (w 0x69c20442038bd2 0xabc15c82a6834f 0x130c35a83130552 0xa9e194856e851f))))) (q (q (q (q (w 0x134c26f861d09ad 0x1240ca861c856b 0xc4e25f84088093 0x6fe05a81bf0161) (w 0x102219ec3e10811 0x37c28a434b87a6 0xde42bc43578a5e 0xf0e00383c286f3)) (q (w 0x6da0a0c21d0281 0xbc20dbc21f0c92 0x1a72188c2c30622 0xdac11682470df6) (w 0xf860ab878a87a7 0x161c27080e90a5d 0x11ce12f86ec88ab 0x87a23ac6d30462))) (q (q (w 0x52123c6eb048e 0x144a241c191008a 0x1022102c5d1040a 0x39429841b98372) (w 0x96435e448f8a06 0x125600e86448923 0xeba0f7c1ef0ec5 0x2a201dc25f0076)) (q (w 0x37c24340a9881a 0xaac24a40df8a7a 0x126c23b869a890f 0xd8c14d83608933) (w 0xa2c33f82988537 0x1b1c01186628533 0x87a251c7050e12 0xb0c11d44a586ee)))) (q (q (q (w 0x8ea254c21b061e 0x2642f9423b848a 0x17402c81190592 0x8c425240998efe) (w 0xa3e083828e848b 0xb8a13dc27b06c5 0x85a252c22505fa 0x51e0a3824307e6)) (q (w 0xd620f4c1e90395 0x1a7c20442178602 0x188c161823a8487 0xe211dc65106ba) (w 0x97c20540398436 0x3e610580f886b3 0x4b43a2814302f9 0x110c22c8441085e))) (q (q (w 0x50e0428668825b 0x17542e881950e85 0x2e428843f3808a 0xf8e1f184088173) (w 0x122256c2c106ce 0x123c2c44049852a 0x7e60fc8408852b 0x9da1e1c3c30811)) (q (w 0x1022054c1ff0152 0x10c43c443e987d2 0x133407284c8891f 0x3d407484e88963) (w 0x7c434240f58962 0x42c23244b186d6 0x19b2087c10d021e 0x10221f6c54b07da))))))))) (q (q (q (q (q (q (q (q (w 0xdac0d2444f889e 0xf7e1ef8408834b 0x10221eec3dd0811 0x182c204436b86d6) (w 0xf6e1ed840888cb 0x10221ebc3d70811 0xb1c20442c38586 0xb261648408858f)) (q (w 0x102223dc47b0811 0x17bc20444bf8a96 0xb7616e84088987 0x1022230c4610811) (w 0x74c20444c58d6e 0x13262fb840883a7 0x102216dc2db0811 0x1dc20444cd8dd6))) (q (q (w 0x133e28d840880ef 0x1022269c6f30811 0x155c20441cf839e 0x5560aa840889af) (w 0x102226cc6850811 0x1bfc204407380e6 0x139e39a840889c3 0x1022276c4f70811)) (q (w 0xef420444f18dca 0x28e0518408877b 0x1022023c0470811 0xf5420443838706) (w 0x68e0d1840887ab 0x10220b8c1710811 0x6a420444f78d96 0xfae1f584088353)))) (q (q (q (w 0x10221e9c3d30811 0x2642044247848e 0xc4618884088133 0x1022254c4a90811) (w 0x8ec204417582ea 0x140e3b384088477 0x1022258c4b10811 0x69420443ed87da)) (q (w 0x102627184d4834b 0x1c603880bf0189 0x9061e382410789 0xc92196c2190659) (w 0x7ea192c75b05fe 0x41c3a841bd837a 0xf1616182a083f7 0x194c1e3c71306c1))) (q (q (w 0x1a9a14dc1050536 0xfc03244e38412 0x1b6c2ca45078332 0xd1e1a384dc8a13) (w 0x15a2208c4110b85 0x17ac21783f70396 0x14c3b7854487ef 0x12ec1fd40538c12)) (q (w 0x96c0e043fb85c2 0x40c01e40398072 0xaa4084835e807b 0x96e1f984e48383) (w 0x10ea1f9c5ab0bb1 0x96c2b54195832a 0x1a6034857684b7 0x10c421d80d906c1))))) (q (q (q (q (w 0x15dc2eb8209092e 0x9401181b90102 0x12ec26880688977 0xa2410e826303fe) (w 0x294012801d000a 0x1d437782530596 0xafc24a44bb8ada 0x86c2b680a50976)) (q (w 0xafe03a82cb043a 0x12ee26e867b06a9 0x182421d81910aa1 0x175c10484970862) (w 0x8c04081b90aee 0x19442b680a5004a 0x1d43778253057e 0x141318288857f))) (q (q (w 0x7fa26ec01d004a 0x15b405284dd057e 0xafe03a82cb043a 0x15f417e84bd05c1) (w 0x2da25ec5b90b5a 0x3840ed85190206 0x1ccc2ec83f307f6 0x168404084bd081a)) (q (w 0x7fc333871b0e4a 0xa2414582630372 0x8c00282c1092a 0x86c00e8017004a) (w 0xb2c16a82d7043a 0x1bbc12981c1090e 0x1d4052809f057e 0x103430f409f8ada)))) (q (q (q (w 0xc2c1388543014b 0xb0c1758075053e 0x3ac0ca40b7813e 0x149c26d85b50c7e) (w 0x110c24e83b081c3 0x10c02980d10bbe 0x4c41c3845c80a7 0x1474295852f0a62)) (q (w 0xed4268804300a6 0xa0c1d784970516 0x97c01c805b006e 0xdfa01bc2c30146) (w 0x1d7a029c47506d6 0x16e02d85430412 0x2dc03a8081006d 0xba4175809700a6))) (q (q (w 0x7fa01bc56d013e 0x182426885510b4e 0x9cc10f80ad03b6 0x193c01c83af07ae) (w 0x17c2d285e304be 0x16c02182c3092e 0xbac03a8081006e 0xde04f8097016e)) (q (w 0xa1c12f86490759 0x1d404b80370512 0xde04f82c305d6 0xe62e087110195) (w 0xe4070840d04b5 0x125c3a0808103fe 0x192401181b9016e 0x2742fc82c305d6)))))) (q (q (q (q (q (w 0xba403a856d006e 0xde205834d013e 0x14e201cc0e90a79 0x42420b805f0412) (w 0xbac36885430d6a 0x742b6809d013e 0x14e03a80370816 0x46402982810765)) (q (w 0x102c03a801d022a 0x741e28286803b 0x7601b809f05d6 0x7417583c50715) (w 0x102a01bc09f006e 0xbac00e803708e6 0xb4406a401d813e 0xde15082d3003a))) (q (q (w 0x28407f86ef06c9 0x34c143405380ea 0x14c17482eb06ca 0x15b400e8037092a) (w 0x3dc1a38212806f 0x14e160828b0556 0xdc38c80370b89 0xb84145867280b7)) (q (w 0x168405085a9092a 0xdc03a82c10102 0xacc0bd405f8ada 0x18ec279409f83b6) (w 0x834170849705fe 0x124c23b862f013e 0xa2c02982df0936 0x2042d080a1092a)))) (q (q (q (w 0xdc00e80750582 0x12e412c805b0ada 0x29438140538816 0x102c12f80530136) (w 0x125a029c01d00ea 0x83429b846d0e52 0x11e406786d303e6 0x26c2b680750102)) (q (w 0x14c1ac82e9003a 0x26c38782628137 0x874165409f8ada 0xb54333805e814b) (w 0x1b9c16581b90436 0x17401280a5013e 0x14c04d80a10046 0x15b400e807500b6))) (q (q (w 0x47409081a280a7 0x24c03a825f023e 0x14e00e8053012a 0x14c02dc2bb0039) (w 0x1a9c1e5863680a7 0x1b0c3be81ab024a 0x51408a815f08c2 0x16c02fc4f106d6)) (q (w 0x94165821b047a 0x14c2b6807505d6 0x4641d9840a804b 0x16e0298075022a) (w 0x7402980250ced 0x16c02e82888137 0x94029801d0136 0x1d41058760804b))))) (q (q (q (q (w 0xdc07c4053803a 0x740498025804a 0x9400e403780a6 0x1641ac8288804b) (w 0x9fc02f840a80a7 0xb2c10d8053047a 0x25401b800500ea 0x962b6801d004a)) (q (w 0xdc01286c90815 0x1aac0a8401d803a 0xde04481e8804b 0x1dea029c201041d) (w 0xc6402cc5f5003a 0x163c206858c80b7 0xdac355824680bb 0x87c1f4840280bf))) (q (q (w 0xfa410f40758732 0xc8c03a84068113 0x24e18a805880eb 0xdac02c82db0791) (w 0x16418685fa812b 0xfa4366409b8462 0xee413086390542 0xdbc19f844f0de2)) (q (w 0xf8c27081bb03fa 0x14261814d07ba 0x4f41b5870b000e 0x7c4264409f8372) (w 0x86c23084d707aa 0xf32050c4c306d6 0xfdc21983f90202 0x5e422b845b0bd6)))) (q (q (q (w 0x82c08383e503fe 0x139c0ce83df02f6 0x55c10a816b0316 0xab43528391079e) (w 0x87c26482f70de2 0x1b8402383d30d42 0x27c05082cb0136 0x130c0a683850256)) (q (w 0x1c011836b0e16 0x4f409d8497000a 0x9ac1ae409f8372 0xfa41fe821f04d2) (w 0x27c03b839507d6 0x4f4261814d06d6 0x9341ae409f8372 0x26c123821f008e))) (q (q (w 0x6140c480730de2 0xdfc26181b90412 0x13da04dc09f06d6 0xa840f886cd058e) (w 0x5340898261050e 0x138405082ca814b 0x13c437880a50016 0x6e410481850312)) (q (w 0x27c1b5837f0986 0x12fa04dc56d0136 0x87c34e81d1063e 0x138a04fc36b0de2) (w 0x27c27084bf0296 0x98400584ed0596 0x87c1148249045a 0xdac378824709e2))))))) (q (q (q (q (q (q (w 0x73c201409f8136 0x27c378824707d2 0x97c26c40a186d6 0x1cb41d180270226) (w 0x9e1b583bf0246 0xb0c0138651096d 0x91c278844f058e 0xb7410d809b0de2)) (q (w 0x296050836b013e 0x9f414b866f0ab9 0x100406884430902 0xd7404080d903fe) (w 0x125c17886a50416 0xe4c09a823909c2 0x194419a8373026e 0x95c22782210e62))) (q (q (w 0x26c378824709e2 0x11840d082dd0436 0xfb41b583dd013e 0x1382056c0a1014a) (w 0x1cb41d181d709c6 0xefc013812305e2 0x91c278844f015a 0x118410d809b0de2)) (q (w 0x294050836b013e 0x98413f84d6804f 0x1bc427880270016 0x9e1b5809f0136) (w 0x94204fc2a103d9 0x8a435d40a185ce 0x19fc1fe84d8814b 0xdac05083dd097e)))) (q (q (q (w 0x864050c35d0136 0x27c052868f0486 0x27e0a2809b06d6 0xb74347827f06b9) (w 0x51404f821d05b6 0x135a04fc09b06d6 0x7f403940a586d6 0x133c32880a50962)) (q (w 0x87416d846105ba 0x27c1d4836b0436 0x9cc0504073804e 0x1cc04f821f04ea) (w 0x81c00581628143 0x60419a86a709da 0x133c1d083130292 0x86434e8249045a))) (q (q (w 0x5b41d4809b06d6 0x2e0398027013e 0x3640ff815d0175 0x52c194836301ae) (w 0x81c09f812507de 0x4ac0c384970922 0x1b0c11a827502ae 0x8c4189821f04e6)) (q (w 0x2841f3804306d6 0x27c1d4809b0016 0xfba052c073004e 0x1cb2056c125072e) (w 0xc4c1c080ad02e2 0x2843558231014a 0x5b4039800b043e 0xdac04d8027013e))))) (q (q (q (q (w 0x9e157867e8017 0x1ce27a82a30b21 0xd7a04dc0ed0b15 0x3942c5409f855e) (w 0x29615586f68143 0x7343a280330835 0xa9423586810d8a 0x38c29040ad80ba)) (q (w 0x2de07a84f309aa 0xf7a050c0a10a65 0x102c1b581f90b46 0x7240e581a10256) (w 0x1c32065c42f0bd6 0xd4a067c21f048e 0x17ac30c83f50822 0x1b62069c45708b6))) (q (q (w 0x34c0bc818b00c6 0x364137871b0aa2 0x70c057814503da 0xf7c0aa83b707ca) (w 0x134c0d3832d0992 0x125c2bb815b096a 0xbdc00283d30656 0xe1438584cd0efe)) (q (w 0x4e400c812b0986 0x91c37881570372 0x8dc005836b0d42 0x33c16182f08033) (w 0x6a40b04063848e 0x6403186f10aee 0xfa419e406386d6 0xc7416482f0815f)))) (q (q (q (w 0x8dc0dc40cf8122 0x2ca00cc0190046 0xc5c082879502a6 0x4c401b402380f2) (w 0x1e602e842a806f 0x4ba059c05d08f9 0x17400140d380ba 0x1ae02e806a8007)) (q (w 0x30a00ac05d0029 0x17404140c380ba 0x4e02e80128107 0xe2206ac05d05f1) (w 0x1740d840d780ba 0x38e02e814681c3 0x38a02ec05d0905 0x11c12940e386e2))) (q (q (w 0x39e073832481d7 0x26e2e2809b0a65 0xdf41d783e1094d 0x139207ac36706da) (w 0x9dc07486e9013e 0x28428283170b16 0x87410c853301b2 0x171204fc53301e2)) (q (w 0x162c13b80ed03f6 0x28428285f10a66 0x3a42c5409f813e 0x27e299809f09ca) (w 0x3942e087530a01 0x14bc1ab845501da 0x1ce419f40a18b0e 0x3de00a849a81e3)))))) (q (q (q (q (q (w 0x3e604b8029037d 0x156207fc36b0d4d 0x1e1c1784101812e 0x25c016407f80fe) (w 0x82c2bb402d8636 0x416031840a8207 0x3140a7816f0011 0x8bc12a40c580ca)) (q (w 0x10401f821f0012 0x860108060807f 0x1ba2089c0d90052 0x44c304835f0736) (w 0x82089c10301b2 0x2dc1af86e90056 0x40c06c811302d2 0x3641b281688043))) (q (q (w 0x304016402b8206 0xfa016c35f0dd2 0x3e405a80b100fa 0x25c01686090052) (w 0x40c06c80210056 0x25c014807e8043 0x36401080db01ba 0x322010c103000e)) (q (w 0x1ec0f78101037a 0x25c283819b0012 0x3640148065063a 0x182407985f10082) (w 0xae0818021062e 0x58c1ed86f10369 0x1c4062816f03b2 0x1c0028207017e)))) (q (q (q (w 0x1540328127003e 0x3cc02080d900c2 0xe0c22b40058c12 0xe1c098855102fa) (w 0x414202401f8086 0x28400286df003e 0x25c17a80470056 0x1940c5831d0266)) (q (w 0x18402b8055092e 0x17c402080d90052 0x8418b860901e6 0xa3c05b40058206) (w 0x140b4801f81b6 0x1ba41b040058206 0x2dc30480dd062e 0x14127810301b2))) (q (q (w 0xabc18682f28043 0x5c010802902d2 0x5e00281030036 0xabc18682c30ce1) (w 0x6e0028103016e 0xd8437480eb05dd 0x14003807d0542 0x6c18b80970162)) (q (w 0xc5c03f801701b2 0x1c06c801b012e 0x10343414005802e 0x160818005013e) (w 0xd8200bc29f0509 0x8c017401b808e 0x1406c80910f2a 0xe40084021862e))))) (q (q (q (q (w 0xb0c057401188a2 0x7600e82ec8047 0xf0a014c65d044e 0x103404d402b8122) (w 0xb14286402d8d06 0x37a017c31701b2 0x14017845103f6 0xd92017c02d062e)) (q (w 0xbc06e80110042 0xb400280d9062e 0x7a002c02d003e 0xaba008c02d014e) (w 0x7e01e835f00fa 0x7c3748029008d 0x142bb80d9017a 0x19a4054802d062e))) (q (q (w 0xc5c00d40058022 0x36401680110cd2 0xc5c00280dd078e 0xb406c80110cd2) (w 0x12b2002c5770416 0x4c41dd81cd0342 0x6e043857c8023 0x5fa00fc2590111)) (q (w 0x1b12010c10d0216 0x1e424f40298c0a 0x85c279402d8252 0xa341a18354805f) (w 0xf606180e08073 0xfe01c81eb085a 0x382020c0cb08e1 0xe418380b30606)))) (q (q (q (w 0x18604680d080ab 0x36414d8633016d 0x1c602e848480cb 0x87a03dc38308e1) (w 0x1cea03ec5f10cb6 0x91c347814b0772 0x6941b581f9004a 0x13c0304025871e)) (q (w 0xa9412580d0809f 0x186249847f0936 0x1fe02c830f0489 0xb2044c3e90d15) (w 0x4c4383402d8222 0x72c0d6806a812f 0xcc098804d039a 0x17c400e807c8067))) (q (q (w 0x34200ec21f044e 0xa9423580cd0066 0x1234235803680d7 0x1f60bb81d2806f) (w 0xf2204dc17706fd 0x5dc251409f82ee 0x2560bb80948143 0xb3a053c17701fd)) (q (w 0xc4400e40af800a 0xbe08b802e8163 0x64413d82b909bd 0xe3403240b38316) (w 0x8cc259406581b2 0xe5c343814a816b 0x2fe1da8240817b 0x7e03b801f07d5)))))))) (q (q (q (q (q (q (q (w 0x16410e8099013d 0xc7402c409980b6 0xddc02182bc813f 0x16c11885050a66) (w 0x2660e2809f0132 0x1fa04fc229043d 0x1f202dc05b0432 0x11c013405f80be)) (q (w 0x11c11d4027877a 0xe601c803c80ff 0x15da01ec3b7079d 0x56c2bb40c1834e) (w 0x31623285768187 0x15da064c40f02b1 0x134c2bb40cd83fa 0x386197857681bf))) (q (q (w 0x15da001c40f0005 0x103c03740eb8efa 0x3ce207842680df 0x15da07cc6750aed) (w 0x103c05640ff8352 0x40619b8576815b 0x1aa019c40f0065 0x13c14b406b881e)) (q (w 0x23c2358745015a 0x2b61f48666809f 0xa2017c02f0b11 0xaa437b410583ca) (w 0x15ac32685d0821b 0x44e0fb87648223 0xa2c20082ab0975 0x4560218069050e)))) (q (q (q (w 0x1b42008c01105c9 0x5340504119853a 0x14a050c7050d72 0xe40c6818f007e) (w 0x14e2378493007f 0x129208ec0c902fd 0x47208fc6fd0c5a 0x63421280d30896)) (q (w 0x5621a8021002a 0x7ea069c25f01d5 0xa9c06e411d85ee 0x19606c806501b6) (w 0x36e39e833b09e9 0x161a06ec2250021 0x15e42c184d50092 0x3fc04e40498ab6))) (q (q (w 0x34204ec36b00c6 0x1234152804f0ba6 0x26c095822105c6 0x1a41b581ff02ea) (w 0x272027c5a10696 0x3f42c1409d8032 0x3f6290855b0af2 0x4861a4873d033d)) (q (w 0x36a07ec0fd09e5 0x169c23185d300a2 0x36e2ff819308de 0x15e4279843f01cd) (w 0xd1400140e78afe 0x167c043807300ce 0x10dc29f84f50a12 0x134028841f087a))))) (q (q (q (q (w 0x169c23784710096 0x5742d081930bfe 0x169c21e80528007 0x15242ea85670d8a) (w 0x17042cd85010b92 0x5742d080030846 0x181c05f844e8007 0x42c0ab81670366)) (q (w 0x1d2c16c85dd0886 0x64c1ba80510dfa 0x78c2ae405380d2 0x14c0ea406789ea) (w 0x1a4073800300ce 0x2740ae85a103fe 0x3ec03e405382d2 0xdac03483f100a6))) (q (q (w 0xc0734053813a 0x1102001c1690b42 0x15e42c481010196 0x1362039c1ff0ab6) (w 0xfb410d80090726 0x261b580f908f6 0x165c29f801309e9 0x14423b82a50872)) (q (w 0xb84223848d0096 0xc03980090582 0x14c0bd85a9009e 0x16840ff806902d2) (w 0x17fa001c09d02ba 0x2c00140138082 0x106028848e8007 0x10427a81210ab9)))) (q (q (q (w 0x7fc2ff846f087a 0x5a4034800301fa 0x10c43a540418e4a 0x78c371405380d2) (w 0x64c0298669079a 0x14e033872500d2 0x14c27481e30a39 0x5a400180410aa2)) (q (w 0x59421680388083 0x10f43c680bb0926 0x79c0ef80850262 0x31c2c180fd0c26) (w 0x156c2bc84f30b16 0x148429d85810afe 0xfc2e8403982d2 0x1c4409884ff0b8e))) (q (q (w 0x11bc02885a701de 0x14e37e843d0926 0x158c277803f0ad5 0x124c01080530aca) (w 0x110c21e845908de 0x106402885a70dfa 0x190c11f402180d2 0x80420e849f0956)) (q (w 0x129c260846f041e 0x8440358463031e 0x16642cf80850396 0x165427a855d0e7a) (w 0xd2c01085970a7e 0x7fc1e08069074a 0x1b7c0f186688043 0x5a40208021007f)))))) (q (q (q (q (q (w 0x8603480030072 0x114c07980010191 0x594217811b039a 0x4c43c684410176) (w 0x79c0a181df0692 0x13cc063858301fa 0x14ec2c0855b0af2 0x6034834b0a42)) (q (w 0x60c10281070165 0x1b7c07783b10262 0x169c21e846f041e 0x14437e80db0e9a) (w 0x438e80690832 0x7fc1d280030042 0xe940018001007e 0x160c01b802e8003))) (q (q (w 0x474171402f89e6 0x8940e584690916 0xa54017874f0262 0xde40ae820302f6) (w 0x2bc05486df016e 0x8400080d9000a 0x62b680690006 0x102a001c0e50cd1)) (q (w 0x1362000c1030002 0x105425a8219072e 0x161b580df0186 0x15fa010c31500fd) (w 0x168429084f30036 0x158c04185688037 0x1a42b284ef0ace 0x21c2b1402f8696)))) (q (q (q (w 0x34201bc4ef0ac2 0x15f42c580850b6e 0x1484279855b0afe 0xfe07b83208073) (w 0x13ec27e84eb09f2 0x24c0348099057a 0x16417b805b0086 0x158c01f856a8083)) (q (w 0x10429a85650ac2 0x10c049856d00d2 0xfe02c82f700b6 0x14741a783390a51) (w 0xe40c9803f09d2 0x164392804305ee 0x15b4034809300b6 0x118436740398002))) (q (q (w 0x12bc15e81a10086 0x1d3439285d70326 0xfe334806903c6 0x2c357801b006e) (w 0x5742d081ff06d6 0x102c000856d0072 0x6c02f840a8037 0x84200dc00100d2)) (q (w 0x1a433481930862 0x1c942b680378dbe 0xe60ff801b0aa2 0x13a428e87270a55) (w 0x5743928193006e 0x8c0db404180d2 0x1b040c580c5007a 0x175c10880a50556))))) (q (q (q (q (w 0x1d342b680690862 0x50c334806903c6 0xe42b686df0816 0x7fc000801b0aa2) (w 0x86c1d3801e8047 0x10c0db83cf050a 0xa420982ab0316 0x19a421885d70422)) (q (w 0x5042b680690e9a 0x168433481e30816 0x1b7c2b6815d03fe 0x6c01c85510046) (w 0x102a00dc0010ada 0x7e2b68069012a 0x175c04d8057064d 0x1d34017803f0452))) (q (q (w 0x1a4000856d02f6 0x27a011c00b06d6 0x1a4062809b08c2 0x5341b7402f8ada) (w 0x13b426181b90182 0x1e0178007046a 0x34c01180f90d56 0x574205800106d6)) (q (w 0x42b6801b003e 0x45200fc1ff0aa2 0x3fc0688367012e 0x129c23480a30866) (w 0x72c36080a50936 0x1cac21885d700d6 0x1d341a5856d00d2 0x1c9436f802380d2)))) (q (q (q (w 0x7c2a8817b006e 0x1064000856d0036 0x1ba017c40b0ada 0x6342f584890602) (w 0x169c220812d0b9e 0xa636281c70052 0xb94325806d0059 0x123425382870442)) (q (w 0xaac021804d0096 0x175c014806b0a22 0x15b4334872b0862 0x1b7c034874d0696) (w 0x168400f83a50082 0x6c0bd802f02ba 0x102c2a880010ada 0x7fc2a8800303fe))) (q (q (w 0x37403440018206 0x6e10d80ac8007 0x107c2e081930bbd 0x7e294857f0e22) (w 0x189c2d380510e79 0x1b142f3864a8053 0x14bc21183ab0b9a 0xa4431a8442805f)) (q (w 0x77422440378202 0x1d2c077812902ca 0x23c362812d0176 0x166c1d885c9005e) (w 0x14bc2c384230a92 0x42017c0690696 0x110424684a7085e 0x160c08b86c500d6))))))) (q (q (q (q (q (q (w 0xd2c03480c70af2 0x12640b94011811e 0xe617e842906a6 0xb6430e81670069) (w 0x88c01b810f0bba 0x64c04780510522 0xcc340403583ba 0xd2c034843d08c6)) (q (w 0x3541a94033811e 0x99c3a384210402 0x1ac24d803308de 0x165c29f859f0bbe) (w 0x78401a873d0b32 0x4400f81930052 0xe941a5808f005e 0x462d083f100d2))) (q (q (w 0x13c22382c10011 0xfaa004c5a103fe 0x1b5410f83ad04ba 0xc74262801901fe) (w 0x29a00fc36b0002 0x1405e86f10d26 0x1dc1f4801f00d2 0x65c36f400586d6)) (q (w 0x10c11083e30582 0x1bc41f38283019a 0x1d7410f826d04e6 0x7c2d080050d5e) (w 0x7fc1b5807707d2 0x35c0308330800b 0x16ec2cf80510522 0x7e0c985cb0a9a)))) (q (q (q (w 0x10c42a7842108bd 0x64c028829100c2 0xc74034801f0e3a 0x1c6c39285510002) (w 0x4436f401f83fe 0x4600281ff003e 0x10c02280170bad 0x151c39f401780d2)) (q (w 0x1cac03480170bbe 0x15440c980690862 0x7412c872500d2 0x7dc30b83850002) (w 0x96428180e101e2 0x4418e801b003a 0x5e0ff80050002 0xa1c203822b0e29))) (q (q (w 0x179414f8323043e 0x10c0ed85d70112 0x64c2ef86270876 0x1a400084310e4a) (w 0x1c6c36f85a1011e 0x4400b81ff0aa2 0x3fc1d64005800a 0xeb2008c36b0032)) (q (w 0x95c1a84017889a 0x26c07582210e3a 0x25400c80110102 0x461b5806900c6) (w 0x1a43aa81e50025 0x154400885a1011e 0x1c9436f800503fe 0x4e19983d88023))))) (q (q (q (q (w 0x10c4395838700f5 0x1a43aa81e50bfe 0x4439286df0aa2 0x92002c56d000a) (w 0xa4a008c06900be 0x175c12b805d090a 0x30c1dc82b7075e 0x1442a085af001e)) (q (w 0x1c413c401f80d2 0xebc39085d704ae 0x111406183b9056e 0x7c20685cb0a9a) (w 0x1a438d871d00a2 0x140c00884a90226 0x142a88001063a 0x99416680e2803f))) (q (q (w 0x1c7c0cb82e306f6 0xffc242848d094e 0x1ac028822501de 0x23c218872b0e3a) (w 0xf041a5801f0b42 0x1b7c002801100d2 0x2d412f85428023 0x30c1dc84c7075e)) (q (w 0x187a007c001001e 0x131c1d780b504be 0x103422280c30772 0x140c08980cf001e) (w 0xc12007c001063a 0x3c002401f8332 0xee400f85d6804b 0x7dc0fa874d0346)))) (q (q (q (w 0x504047807503b6 0x403480250b42 0x1b7c00285510022 0x9f438e401183fe) (w 0x4ac0e684670902 0x340d0839303f2 0x3ac1f683e304ae 0x26c051822105d6)) (q (w 0x18c00c80ff0102 0x361b580f900d2 0x1c7417e80510011 0x14034871b0eaa) (w 0x168404785a10022 0x1b7c0088005001a 0x1aac06980068013 0xdac07c80090142))) (q (q (w 0xe72003c00500d2 0x152004c3d1007a 0xb403c837d0942 0xe6c11080a30062) (w 0xe942f8821f05e6 0x361a580010622 0x542d981af0221 0xdf4253847708d6)) (q (w 0x8840518031005a 0x17c410f82f30736 0xc440f283a500d2 0x562e5834b0002) (w 0xc44158819b0011 0x175c00080ef0102 0x1a421881e50682 0x15042d7800c8013)))))) (q (q (q (q (q (w 0xda43548015081a 0x204045808d0012 0xd0402880ef0bae 0x1c6c218872b0e3a) (w 0x1d540f280010056 0x47c38e400980d2 0x23c38d87550e56 0x154436f80090b42)) (q (w 0x44003800500d2 0x10c11080f48013 0x1aac2f2811904b2 0x2042eb80b1076e) (w 0x1a40f280230682 0x1b7c39587550002 0x1544006c0690862 0x240088007000a))) (q (q (w 0x126c00985ba800b 0x79403585110072 0x1b7c1a58069011e 0x1c6c21887550e56) (w 0x142d0855100d2 0x15b40ff8011000e 0x76c1c28616800b 0x14414c878908ba)) (q (w 0x438e8027008e 0x1e03487250326 0x7413a803b0759 0x1c15086410bf2) (w 0x4194801b019e 0x42428640078016 0x1684047843b0bae 0x6c3928193000e)))) (q (q (q (w 0x1a400083290862 0x3c01040078016 0x18c400140098016 0x1ac253848d0dfa) (w 0xe1a58069011e 0x1c7405586010bad 0x242d0808f0006 0x1cac0348431000e)) (q (w 0x154436f80010016 0x1443c44003800a 0x10c43aa871d03ca 0xc5c023823b0e4a) (w 0x412003c00100d2 0x10c43aa871d00a2 0x2c03480070b42 0x1b7c2a88003000a))) (q (q (w 0x177c0f285ce800f 0x2e426540098b4e 0x3e26d81830812 0x3c02281910011) (w 0xb2404882f0801f 0x43400b40118002 0x418b80110552 0x10c40f287888023)) (q (w 0x442eb80450eaa 0x3400580690e4a 0xc2a880070016 0x2ac000400d800a) (w 0x2402285d68023 0x2c034801109a2 0x140018551000e 0x2600685a1011e))))) (q (w 0x2418480ab001d 0x1a400685a1011e 0x1400580030002 0x7fc36f80070aa2) (w 0x38ada 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,152),(1,15771877408),(5,15772475617),(36,594280739692488665800318124079),(50,1121520016166207521),(52,46),(84,10604478497),(85,123708950913169),(87,704545),(129,159),(255,1294366),(257,1121520013012082833),(346,38219483505848382429570116017480400910),(381,299615645461810701747874029590),(388,132506251927705),(429,8486213898726973644817),(463,711647911263723535),(517,234),(616,131951059410991),(680,64),(694,183),(747,1179664),(756,1121520016233332893),(782,255041945181199821217651351566),(879,1490998),(909,1835104),(910,1687630),(914,1966192),(917,1884262),(938,2031736),(961,927828394321231905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0xc2a880ed0e35 0x18741ad400583fe 0x1344024828b056a 0x80c2f48783073e) (w 0x36403480650016 0x1418486df015e 0xc05480010ada 0x14005872a800f)) (q (w 0x1c940f282fa8013 0x2bc04782250eaa 0x1a42a880090e3a 0x140008309000e) (w 0xc054856d0dbe 0x405585d6800f 0x142a880e9000e 0x40c20581ff0006))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h95 h96 h97 h109 h114 h123 h126
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1513,(R (R Z3119 u123 123) u128 128),(R u1 Z12 1)⟩,⟨Z512,Z1988,Z3684,Z512⟩,⟨Z812,Z2233,Z3936,Z812⟩,⟨Z1156,(R (R Z2642 u119 119) u123 123),(R Z4071 u96 96),Z1156⟩⟩,⟨⟨(R u65 Z127 65),Z1746,(R u61 Z3187 61),(R u65 Z127 65)⟩,⟨Z562,Z2042,Z3784,Z562⟩,⟨(R u82 Z903 82),Z2262,(R Z3966 u96 96),(R u82 Z903 82)⟩,⟨Z1235,(R Z2697 u114 114),(R Z4114 u109 109),Z1235⟩⟩,⟨⟨Z288,(R u34 Z1811 34),Z3463,Z288⟩,⟨Z715,Z2064,Z3864,Z715⟩,⟨(R u18 Z972 18),Z2341,(R Z3997 u109 109),(R u18 Z972 18)⟩,⟨(R u82 Z1329 82),Z2859,Z4137,(R u82 Z1329 82)⟩⟩,⟨⟨Z401,(R (R Z1900 u97 97) u109 109),Z3560,Z401⟩,⟨Z781,(R (R Z2193 u47 47) u59 59),Z3914,Z781⟩,⟨Z1069,(R (R Z2484 u111 111) u128 128),(R Z4040 u109 109),Z1069⟩,⟨Z1399,(R (R Z2961 u123 123) u125 125),Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 (R u95 Z1594 95) 127),(R u63 (R u61 Z3125 61) 63),(R u65 Z26 65)⟩,⟨Z522,(R (R Z2010 u111 111) u119 119),Z3719,Z522⟩,⟨Z821,Z2241,Z3942,Z821⟩,⟨(R u95 Z1172 95),Z2664,(R Z4077 u96 96),(R u95 Z1172 95)⟩⟩,⟨⟨Z172,Z1778,Z3325,Z172⟩,⟨Z588,Z2046,Z3799,Z588⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2268,Z3972,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1280,Z2736,Z4122,Z1280⟩⟩,⟨⟨Z310,(R u98 Z1828 98),Z3488,Z310⟩,⟨Z723,Z2106,Z3895,Z723⟩,⟨(R u82 Z997 82),Z2370,Z4009,(R u82 Z997 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2884 u55 55) u64 64),Z4145,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1932 98),Z3578,(R u1 Z417 1)⟩,⟨Z785,Z2200,Z3919,Z785⟩,⟨(R u18 Z1087 18),Z2513,Z4048,(R u18 Z1087 18)⟩,⟨Z1404,Z2994,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1630 u31 31) u64 64),(R u63 (R u61 Z3136 61) 63),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z542,Z2019,Z3756,Z542⟩,⟨(R u18 (R u1 Z840 1) 18),Z2253,Z3952,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1190,Z2679,Z4103,Z1190⟩⟩,⟨⟨Z194,Z1789,Z3335,Z194⟩,⟨Z613,Z2053,Z3830,Z613⟩,⟨Z935,(R u61 Z2284 61),Z3979,Z935⟩,⟨(R u18 Z1297 18),(R Z2751 u125 125),(R Z4127 u109 109),(R u18 Z1297 18)⟩⟩,⟨⟨Z320,(R u98 Z1839 98),Z3517,Z320⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z2145 98),Z3900,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),(R (R Z2380 u109 109) u126 126),(R Z4019 u96 96),(R u82 Z1009 82)⟩,⟨Z1369,(R (R Z2910 u119 119) u128 128),(R Z4157 u126 126),Z1369⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1942 98),Z3616,(R u65 Z437 65)⟩,⟨Z791,(R (R Z2219 u111 111) u123 123),Z3924,Z791⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2557 18) 34),(R Z4055 u109 109),(R u82 Z1115 82)⟩,⟨Z1424,Z3071,Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1735 98),(R u61 Z3182 61),(R u65 Z117 65)⟩,⟨Z551,Z2031,Z3763,Z551⟩,⟨(R u82 (R u65 Z866 65) 82),Z2257,(R Z3960 u126 126),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1224,Z2690,Z4108,Z1224⟩⟩,⟨⟨(R u65 Z233 65),(R Z1794 u97 97),Z3439,(R u65 Z233 65)⟩,⟨Z622,Z2057,Z3854,Z622⟩,⟨Z953,(R Z2298 u47 47),Z3986,Z953⟩,⟨(R u82 Z1316 82),Z2783,(R Z4131 u109 109),(R u82 Z1316 82)⟩⟩,⟨⟨Z341,Z1881,Z3540,Z341⟩,⟨Z777,(R u98 Z2154 98),Z3907,Z777⟩,⟨Z1048,Z2474,(R Z4033 u126 126),Z1048⟩,⟨(R Z1391 u123 123),Z2948,(R Z4167 u126 126),(R Z1391 u123 123)⟩⟩,⟨⟨Z486,(R (R Z1982 u47 47) u55 55),Z3620,Z486⟩,⟨Z796,Z2224,(R Z3930 u109 109),Z796⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2616 u55 55) u59 59),(R Z4067 u96 96),(R (R Z1151 u31 31) u55 55)⟩,⟨(R Z1441 u96 96),(R (R Z3094 u59 59) u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1515,(R (R Z3120 u123 123) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨Z513,(R (R Z2005 u111 111) u119 119),Z3686,Z513⟩,⟨Z814,Z2235,Z3938,Z814⟩,⟨(R u95 Z1157 95),(R (R Z2646 u119 119) u123 123),(R Z4073 u96 96),(R u95 Z1157 95)⟩⟩,⟨⟨(R u65 Z128 65),Z1751,Z3317,(R u65 Z128 65)⟩,⟨Z563,Z2043,Z3787,Z563⟩,⟨(R u82 Z906 82),Z2265,Z3969,(R u82 Z906 82)⟩,⟨Z1260,(R Z2699 u114 114),Z4115,Z1260⟩⟩,⟨⟨Z300,(R u34 Z1813 34),Z3464,Z300⟩,⟨Z719,Z2093,Z3866,Z719⟩,⟨(R u18 Z981 18),Z2343,(R Z3998 u109 109),(R u18 Z981 18)⟩,⟨(R u82 Z1334 82),(R (R Z2880 u55 55) u64 64),Z4139,(R u82 Z1334 82)⟩⟩,⟨⟨Z402,(R (R Z1903 u97 97) u109 109),Z3572,Z402⟩,⟨Z782,(R (R Z2195 u47 47) u59 59),Z3916,Z782⟩,⟨Z1070,(R (R Z2485 u111 111) u128 128),Z4041,Z1070⟩,⟨Z1400,(R (R Z2964 u123 123) u125 125),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 (R u95 Z1595 95) 127),(R u63 (R u61 Z3126 61) 63),(R u65 Z28 65)⟩,⟨Z524,Z2011,Z3722,Z524⟩,⟨(R u18 (R u1 Z833 1) 18),Z2242,(R Z3946 u96 96),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,Z2671,(R (R Z4078 u96 96) u126 126),Z1182⟩⟩,⟨⟨Z174,Z1779,Z3327,Z174⟩,⟨Z590,Z2047,Z3800,Z590⟩,⟨Z917,Z2269,Z3975,Z917⟩,⟨Z1282,(R (R Z2747 u119 119) u125 125),(R Z4123 u126 126),Z1282⟩⟩,⟨⟨Z314,(R u98 Z1836 98),Z3491,Z314⟩,⟨Z724,(R (R Z2112 u97 97) u109 109),Z3896,Z724⟩,⟨(R u82 Z998 82),(R (R Z2376 u109 109) u126 126),Z4010,(R u82 Z998 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2897,(R Z4151 u126 126),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1936 98),Z3579,(R u1 Z423 1)⟩,⟨Z786,Z2211,Z3920,Z786⟩,⟨(R u82 Z1103 82),Z2525,(R Z4049 u126 126),(R u82 Z1103 82)⟩,⟨Z1406,Z2995,Z1406,Z1406⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1631 u31 31) u64 64),(R u63 (R u61 Z3138 61) 63),(R u1 Z89 1)⟩,⟨Z543,Z2020,Z3758,Z543⟩,⟨(R u82 (R u65 Z859 65) 82),Z2254,Z3955,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1191,Z2680,(R Z4104 u109 109),Z1191⟩⟩,⟨⟨(R u1 Z205 1),Z1790,Z3337,(R u1 Z205 1)⟩,⟨Z614,Z2054,Z3831,Z614⟩,⟨Z936,(R u61 Z2286 61),(R Z3980 u126 126),Z936⟩,⟨(R u18 Z1299 18),(R (R Z2752 u119 119) u125 125),(R Z4128 u109 109),(R u18 Z1299 18)⟩⟩,⟨⟨Z330,(R u98 Z1841 98),Z3521,Z330⟩,⟨Z755,(R u98 Z2148 98),Z3901,Z755⟩,⟨(R u82 Z1010 82),(R (R Z2458 u47 47) u64 64),(R Z4024 u109 109),(R u82 Z1010 82)⟩,⟨(R u95 Z1372 95),Z2912,(R Z4161 u126 126),(R u95 Z1372 95)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1943 98),Z3617,(R u65 Z446 65)⟩,⟨Z793,(R (R Z2221 u111 111) u123 123),(R Z3925 u96 96),Z793⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2561 18) 34),Z4056,(R u82 Z1120 82)⟩,⟨Z1429,Z3091,Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1736 98),(R u61 Z3183 61),(R u65 Z118 65)⟩,⟨Z556,Z2039,Z3764,Z556⟩,⟨(R u18 (R Z900 u2 2) 18),Z2258,Z3962,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1227,Z2691,Z4110,Z1227⟩⟩,⟨⟨(R u65 Z239 65),(R Z1795 u97 97),Z3445,(R u65 Z239 65)⟩,⟨Z643,Z2058,Z3858,Z643⟩,⟨Z962,Z2329,(R Z3987 u96 96),Z962⟩,⟨(R u82 Z1323 82),Z2789,(R (R Z4132 u109 109) u126 126),(R u82 Z1323 82)⟩⟩,⟨⟨Z342,Z1882,Z3542,Z342⟩,⟨Z778,(R u98 Z2157 98),(R Z3908 u109 109),Z778⟩,⟨Z1058,Z2476,(R Z4035 u96 96),Z1058⟩,⟨Z1394,Z2958,Z1394,Z1394⟩⟩,⟨⟨Z497,(R (R Z1983 u47 47) u55 55),Z3639,Z497⟩,⟨Z797,Z2228,Z3931,Z797⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2619 u55 55) u59 59),(R Z4068 u96 96),(R (R Z1153 u31 31) u55 55)⟩,⟨(R Z1442 u96 96),(R (R Z3096 u59 59) u64 64),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1516,(R Z3121 u123 123),(R u65 Z24 65)⟩,⟨Z518,(R (R Z2008 u111 111) u119 119),Z3688,Z518⟩,⟨Z816,Z2236,(R Z3939 u126 126),Z816⟩,⟨(R u95 Z1166 95),Z2647,(R Z4074 u96 96),(R u95 Z1166 95)⟩⟩,⟨⟨(R u65 Z129 65),Z1763,Z3321,(R u65 Z129 65)⟩,⟨Z564,Z2044,Z3789,Z564⟩,⟨(R u82 Z907 82),Z2266,Z3970,(R u82 Z907 82)⟩,⟨Z1265,Z2700,Z4118,Z1265⟩⟩,⟨⟨Z308,(R u98 Z1826 98),Z3465,Z308⟩,⟨Z721,Z2094,Z3875,Z721⟩,⟨(R u18 Z982 18),Z2345,Z4000,(R u18 Z982 18)⟩,⟨Z1341,(R (R Z2881 u55 55) u64 64),(R Z4140 u126 126),Z1341⟩⟩,⟨⟨Z405,(R u34 Z1906 34),Z3575,Z405⟩,⟨Z783,(R (R Z2196 u47 47) u59 59),(R Z3917 u126 126),Z783⟩,⟨(R u18 Z1077 18),(R (R Z2486 u111 111) u128 128),Z4042,(R u18 Z1077 18)⟩,⟨Z1401,Z2965,Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 (R u95 Z1599 95) 127),(R u63 (R u61 Z3127 61) 63),(R u65 Z29 65)⟩,⟨Z529,Z2013,Z3724,Z529⟩,⟨(R u18 (R u1 Z836 1) 18),Z2250,Z3950,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1184,Z2673,(R Z4083 u109 109),Z1184⟩⟩,⟨⟨Z176,Z1780,Z3328,Z176⟩,⟨Z597,Z2051,Z3826,Z597⟩,⟨Z922,Z2275,Z3976,Z922⟩,⟨(R u18 Z1290 18),(R (R Z2748 u119 119) u125 125),(R Z4124 u109 109),(R u18 Z1290 18)⟩⟩,⟨⟨Z317,(R u98 Z1837 98),Z3493,Z317⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z2119 34),Z3897,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1000 82),(R (R Z2378 u109 109) u126 126),(R Z4015 u126 126),(R u82 Z1000 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2906 u119 119) u128 128),Z4154,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1937 98),Z3613,(R u1 Z424 1)⟩,⟨Z787,(R (R Z2217 u111 111) u123 123),Z3921,Z787⟩,⟨(R u82 Z1109 82),(R (R Z2537 u97 97) u114 114),(R Z4050 u96 96),(R u82 Z1109 82)⟩,⟨Z1413,Z3001,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 (R u1 Z1669 1) 34),(R u63 (R u61 Z3139 61) 63),(R u1 Z102 1)⟩,⟨Z545,Z2021,Z3760,Z545⟩,⟨(R u82 (R u65 Z862 65) 82),Z2255,Z3957,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1192,Z2681,Z4105,Z1192⟩⟩,⟨⟨(R u1 Z211 1),Z1791,Z3339,(R u1 Z211 1)⟩,⟨Z616,Z2055,Z3832,Z616⟩,⟨Z950,(R u61 Z2295 61),Z3983,Z950⟩,⟨(R u18 Z1305 18),Z2753,(R Z4129 u109 109),(R u18 Z1305 18)⟩⟩,⟨⟨Z332,Z1850,Z3536,Z332⟩,⟨(R u95 Z756 95),(R u98 Z2151 98),(R Z3903 u96 96),(R u95 Z756 95)⟩,⟨(R u82 Z1011 82),(R (R Z2459 u47 47) u64 64),Z4025,(R u82 Z1011 82)⟩,⟨(R u95 Z1379 95),(R u61 Z2919 61),(R Z4164 u126 126),(R u95 Z1379 95)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1948 98),Z3618,(R u65 Z447 65)⟩,⟨Z794,(R (R Z2222 u111 111) u123 123),Z3928,Z794⟩,⟨(R u82 Z1121 82),Z2594,Z4060,(R u82 Z1121 82)⟩,⟨Z1436,(R (R Z3092 u59 59) u64 64),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1739 98),(R u61 Z3184 61),(R u65 Z125 65)⟩,⟨Z559,Z2040,Z3765,Z559⟩,⟨(R u82 Z901 82),Z2259,Z3964,(R u82 Z901 82)⟩,⟨(R Z1229 u96 96),Z2692,Z4112,(R Z1229 u96 96)⟩⟩,⟨⟨Z275,(R Z1796 u97 97),Z3460,Z275⟩,⟨Z652,Z2060,Z3860,Z652⟩,⟨Z963,Z2332,(R Z3988 u96 96),Z963⟩,⟨(R u82 Z1325 82),Z2795,Z4135,(R u82 Z1325 82)⟩⟩,⟨⟨Z344,Z1888,Z3543,Z344⟩,⟨Z779,(R u98 Z2160 98),Z3909,Z779⟩,⟨Z1064,(R (R Z2482 u111 111) u128 128),Z4038,Z1064⟩,⟨Z1395,(R (R Z2959 u123 123) u125 125),Z1395,Z1395⟩⟩,⟨⟨Z498,(R (R Z1984 u47 47) u55 55),Z3641,Z498⟩,⟨Z807,Z2229,Z3932,Z807⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2620 u55 55) u59 59),(R (R Z4069 u96 96) u109 109),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u95 Z1484 95),Z3111,(R u95 Z1484 95),(R u95 Z1484 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u95 Z1592 95) 127),(R (R Z3122 u123 123) u128 128),(R u65 Z25 65)⟩,⟨Z519,(R (R Z2009 u111 111) u119 119),Z3716,Z519⟩,⟨Z818,Z2240,Z3940,Z818⟩,⟨Z1167,Z2652,(R Z4075 u96 96),Z1167⟩⟩,⟨⟨(R u65 Z130 65),Z1777,Z3324,(R u65 Z130 65)⟩,⟨Z565,Z2045,Z3792,Z565⟩,⟨(R u82 Z910 82),Z2267,(R Z3971 u109 109),(R u82 Z910 82)⟩,⟨Z1268,Z2732,Z4120,Z1268⟩⟩,⟨⟨Z309,(R u98 Z1827 98),Z3467,Z309⟩,⟨Z722,Z2100,Z3881,Z722⟩,⟨(R u18 Z985 18),Z2368,Z4006,(R u18 Z985 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2883 u55 55) u64 64),Z4141,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z411 1),(R u34 Z1922 34),Z3577,(R u1 Z411 1)⟩,⟨Z784,Z2198,Z3918,Z784⟩,⟨(R u18 Z1081 18),Z2488,Z4046,(R u18 Z1081 18)⟩,⟨Z1402,Z2990,Z1402,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1629 u31 31) u64 64),(R u63 (R u61 Z3128 61) 63),(R u65 Z31 65)⟩,⟨Z531,Z2016,Z3735,Z531⟩,⟨(R u18 (R u1 Z838 1) 18),Z2252,(R Z3951 u109 109),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1187,Z2678,(R Z4101 u126 126),Z1187⟩⟩,⟨⟨(R Z190 u66 66),Z1781,Z3333,(R Z190 u66 66)⟩,⟨Z612,Z2052,Z3829,Z612⟩,⟨Z924,(R u61 Z2282 61),Z3977,Z924⟩,⟨(R u18 Z1293 18),(R (R Z2750 u119 119) u125 125),(R Z4125 u109 109),(R u18 Z1293 18)⟩⟩,⟨⟨Z318,(R u98 Z1838 98),Z3496,Z318⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z2134 34),Z3899,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1007 82),(R (R Z2379 u109 109) u126 126),(R Z4016 u126 126),(R u82 Z1007 82)⟩,⟨(R u95 Z1368 95),(R (R Z2909 u119 119) u128 128),Z4156,(R u95 Z1368 95)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1938 98),Z3614,(R u1 Z426 1)⟩,⟨Z789,(R Z2218 u111 111),Z3923,Z789⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2551 18) 34),Z4054,(R u82 Z1113 82)⟩,⟨Z1423,(R (R Z3017 u114 114) u126 126),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u34 (R Z1729 u2 2) 34),(R u63 (R u61 Z3140 61) 63),(R u65 Z116 65)⟩,⟨Z547,Z2025,Z3762,Z547⟩,⟨(R u82 (R u65 Z864 65) 82),Z2256,Z3959,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1202,Z2682,Z4106,Z1202⟩⟩,⟨⟨(R u65 Z232 65),Z1792,Z3434,(R u65 Z232 65)⟩,⟨Z617,Z2056,Z3848,Z617⟩,⟨Z952,(R u61 Z2296 61),Z3984,Z952⟩,⟨(R u18 Z1308 18),Z2782,(R Z4130 u109 109),(R u18 Z1308 18)⟩⟩,⟨⟨Z333,Z1852,Z3539,Z333⟩,⟨(R u95 Z758 95),(R u98 Z2152 98),Z3906,(R u95 Z758 95)⟩,⟨Z1023,(R (R Z2460 u47 47) u64 64),Z4030,Z1023⟩,⟨Z1381,Z2946,(R Z4166 u126 126),Z1381⟩⟩,⟨⟨(R u65 Z452 65),Z1959,Z3619,(R u65 Z452 65)⟩,⟨Z795,Z2223,Z3929,Z795⟩,⟨Z1129,(R (R Z2615 u55 55) u59 59),(R Z4064 u126 126),Z1129⟩,⟨Z1440,(R (R Z3093 u59 59) u64 64),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u61 Z3186 61),(R u65 Z126 65)⟩,⟨Z561,Z2041,Z3774,Z561⟩,⟨(R u82 Z902 82),Z2261,Z3965,(R u82 Z902 82)⟩,⟨(R Z1230 u96 96),(R Z2696 u114 114),(R Z4113 u126 126),(R Z1230 u96 96)⟩⟩,⟨⟨Z287,(R u34 Z1802 34),Z3462,Z287⟩,⟨(R Z670 u109 109),Z2063,Z3861,(R Z670 u109 109)⟩,⟨Z964,Z2333,Z3993,Z964⟩,⟨(R u82 Z1328 82),(R (R Z2805 u114 114) u126 126),Z4136,(R u82 Z1328 82)⟩⟩,⟨⟨Z347,Z1894,Z3559,Z347⟩,⟨Z780,Z2170,Z3912,Z780⟩,⟨Z1065,(R Z2483 u111 111),Z4039,Z1065⟩,⟨Z1397,(R (R Z2960 u123 123) u125 125),Z1397,Z1397⟩⟩,⟨⟨(R Z510 u66 66),Z1985,Z3680,(R Z510 u66 66)⟩,⟨Z810,Z2230,Z3934,Z810⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2641 u119 119) u123 123),(R Z4070 u96 96),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u95 Z1485 95),(R (R Z3118 u123 123) u128 128),(R u95 Z1485 95),(R u95 Z1485 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
