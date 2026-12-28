import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369420854) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218744414351) (lf 6241820755) (lf 66528306077785)) (node (lf 95667176464522) (lf 3825655831) (lf 122060556288154) (lf 3195173)) (node (lf 10537361547) (lf 16980091061) (lf 66528037642281) (lf 3441003)) (node (lf 88858040197222780681601030) (lf 13490512009) (lf 1080995317913796782) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 133053792796736) (lf 11208351879) (lf 11208351879)) (lf 62125695639569) (lf 1540279456911376406) (lf 9187586568371679461560)) (node (lf 12013707411) (lf 1515577) (lf 139103053652125) (lf 3350935)) (node (lf 2214846487) (lf 1581121) (lf 1925227) (lf 3506547)) (node (lf 3288670247) (lf 128656552321162) (lf 1085497268139327664) (lf 14362001438))) (node (node (node (lf 5033287691) (lf 136353804124246) (lf 5033287691) (lf 5033287691)) (lf 132504104607913) (lf 66526426882133) (lf 139104127525053)) (node (lf 47830836387863) (lf 136902151184567) (lf 1089997568963535010) (lf 3457357)) (node (lf 35736342732817) (lf 811075) (lf 1071986469458690218) (lf 3506557)) (node (lf 11611234443) (lf 15906480269) (lf 68727597867123) (lf 1335374))) (node (node (node (lf 918820095555379338) (lf 133056342933606) (lf 918820095555379338) (lf 918820095555379338)) (lf 1482805) (lf 136903762026649) (lf 3514795)) (node (lf 1253401) (lf 12013887643) (lf 128108608643271) (lf 3440993)) (node (lf 811043) (lf 56630151012359) (lf 139104127639725) (lf 136349106503696)) (node (lf 11611234445) (lf 132505178546321) (lf 9298276040563618513076) (lf 117659421818926)))) (node (node (node (node (lf 1204363) (lf 133053121708086) (lf 1204363) (lf 1204363)) (lf 792729753094504590) (lf 14564368595) (lf 1693419987324829752)) (node (lf 26940249612303) (lf 135802102669491) (lf 68725987057749) (lf 3326245)) (node (lf 1269899) (lf 106115557138589) (lf 132506789404841) (lf 3285391)) (node (lf 100616656707719) (lf 14564270217) (lf 1657386792527921232) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 786510) (lf 13356032135) (lf 13356032135)) (lf 97318524526737) (lf 119311441748119) (lf 68727329366109)) (node (lf 12013756563) (lf 66524279136281) (lf 1585320401323098192) (lf 3522881)) (node (lf 18144022470681) (lf 11806208974138999439392) (lf 1630361895557480490) (lf 3424633)) (node (lf 11879653543) (lf 5167996941) (lf 1666395641519685682) (lf 15435874334))) (node (node (node (lf 13624254603) (lf 15704342624) (lf 13624254603) (lf 13624254603)) (lf 8855301943827363070096) (lf 66526426882121) (lf 139104060407996)) (node (lf 100615582834835) (lf 106115288703129) (lf 860261) (lf 3457359)) (node (lf 53328528744465) (lf 1745097) (lf 1941613) (lf 85771570872336)) (node (lf 15772016811) (lf 1504245711217672206) (lf 68727329415221) (lf 1876131))) (node (node (node (lf 1171471) (lf 136355548954736) (lf 1171471) (lf 1171471)) (lf 12416622771) (lf 1117012018828214424) (lf 3326221)) (node (lf 88520954929301) (lf 12617859226) (lf 9076870068535266394278) (lf 3539297)) (node (lf 1859747) (lf 127008023044231) (lf 139104127393965) (lf 10939990040)) (node (lf 12684992653) (lf 47834460741651) (lf 16712130803) (lf 126455514972206)))) (node (node (node (node (lf 1105927) (lf 12885540928) (lf 1105927) (lf 1105927)) (lf 1071952929991475342) (lf 14832836821) (lf 136905775456441)) (node (lf 6493974569610265067656) (lf 100617327796375) (lf 68725718556701) (lf 3211569)) (node (lf 85837127663781805736230924) (lf 9298023808193998979228) (lf 136905372803241) (lf 3457393)) (node (lf 127005875364007) (lf 58829040082955) (lf 132507192107185) (lf 136349911810076))) (node (node (node (lf 40133852274697) (lf 16643981390) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 122609976533143) (lf 1711436585663037532)) (node (lf 1220629) (lf 66524816023577) (lf 12986944727638820388896) (lf 3260741)) (node (lf 35736342749209) (lf 106115288670369) (lf 130307900334283) (lf 3539321)) (node (lf 12416589993) (lf 14027432139) (lf 134706483585203) (lf 16643981342))) (node (node (node (lf 11476885643) (lf 16912449632) (lf 11476885643) (lf 11476885643)) (lf 133602945179827) (lf 66526963769417) (lf 1958111)) (node (lf 118209782161559) (lf 136902151184553) (lf 1941733) (lf 3359063)) (node (lf 106113677893785) (lf 1876181) (lf 68726792478765) (lf 100065222246416)) (node (lf 1417261) (lf 62128917192783) (lf 136905641320661) (lf 16241680498))) (node (node (lf 43433863553039) (lf 12685090997) (lf 14832787611) (lf 3522833)) (node (lf 119309428072601) (lf 68723570810909) (lf 9076870067985174806694) (lf 3359079)) (node (lf 1417385) (lf 5436416071) (lf 9298226494919463764140) (lf 10201186328)) (node (lf 3288719403) (lf 16309199059) (lf 16577880295) (lf 136351119769646)))) (node (node (node (node (lf 10134560903) (lf 15369502784) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 16443416725) (lf 136904835801273)) (node (lf 5570224147) (lf 1107986675685277862) (lf 14832803997) (lf 3244349)) (node (lf 121508719763613) (lf 450607) (lf 9150666052579048063144) (lf 3359091)) (node (lf 8486322024707362447522) (lf 15772262603) (lf 1085498367919587536) (lf 12214255646))) (node (node (node (lf 900812294115631238) (lf 126458199326806) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751766673) (lf 9076798002144061472918) (lf 14020088509751603462204)) (node (lf 954862087250813074) (lf 101717107974297) (lf 106994141352965631956762658) (lf 3162443)) (node (lf 53330676293663) (lf 106115489988768) (lf 131407411962027) (lf 3391869)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 1108019665060905138) (lf 12214255651))) (node (node (node (lf 24740957921293) (lf 16242221170) (lf 24740957921293) (lf 24740957921293)) (lf 16308953267) (lf 119311441764505) (lf 3326211)) (node (lf 963853893275631750) (lf 9150449853405299277976) (lf 1612345848116297798) (lf 3244381)) (node (lf 105563922071696) (lf 56630151028807) (lf 139104396091627) (lf 9664462864)) (node (lf 4094009357) (lf 62127843418129) (lf 134706483601589) (lf 100067235512366))) (node (node (lf 96216999387275) (lf 9002857885867424759956) (lf 14966939803) (lf 3440927)) (node (lf 7969822190145161576584) (lf 12953559213) (lf 62129454243881) (lf 3506535)) (node (lf 1876141) (lf 99135754527527676485877768) (lf 16175194287) (lf 131951596797976)) (node (lf 97318524510351) (lf 16309182611) (lf 16577781943) (lf 12214452278))))) (node (node (node (node (node (lf 1138823) (lf 126456051843126) (lf 1138823) (lf 1138823)) (lf 131403384971431) (lf 7852433491) (lf 1693419988130267224)) (node (lf 95667176464518) (lf 3691405351) (lf 120960373571738) (lf 3227941)) (node (lf 10537361547) (lf 12684992669) (lf 108807751456828358694338600) (lf 3457387)) (node (lf 100617059377319) (lf 14564335817) (lf 1974385) (lf 95667980976156))) (node (node (node (lf 13355835527) (lf 136352327729216) (lf 13355835527) (lf 13355835527)) (lf 62126769446929) (lf 1540278906820018198) (lf 1121531562716496056)) (node (lf 10403111059) (lf 35737953558553) (lf 1135028616360984732) (lf 3375425)) (node (lf 2080563215) (lf 4362575905) (lf 1630362445917470794) (lf 3252619)) (node (lf 3825606697) (lf 1679437) (lf 1990771) (lf 786462))) (node (node (node (lf 5033517067) (lf 138552827412566) (lf 5033517067) (lf 5033517067)) (lf 132503030800529) (lf 53332287348809) (lf 139104597410012)) (node (lf 47832447000599) (lf 101717107875993) (lf 1089999767986790562) (lf 3359055)) (node (lf 53328528777233) (lf 696397) (lf 1071986469458493610) (lf 3539325)) (node (lf 15772000427) (lf 1504246261309063238) (lf 66528306159701) (lf 14362632278))) (node (node (node (lf 918828891648401546) (lf 138553901154406) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094107701) (lf 136903761928345) (lf 3547567)) (node (lf 31338296188951) (lf 103366039781530) (lf 131407143526599) (lf 3473761)) (node (lf 1368227) (lf 127008023060679) (lf 130307900154029) (lf 138548129792016)) (node (lf 15906218155) (lf 114912656949392) (lf 9150688575524852891828) (lf 11677728814)))) (node (node (node (node (lf 1335435) (lf 136351656640566) (lf 1335435) (lf 1335435)) (lf 1071953480082866342) (lf 14832804051) (lf 136905775554777)) (node (lf 82209907429036952849072140) (lf 101717107859607) (lf 53332555767837) (lf 3211559)) (node (lf 1286173) (lf 139101174472885) (lf 136904835915977) (lf 3375473)) (node (lf 127005875314855) (lf 15638012041) (lf 1657386792527921200) (lf 10469769244))) (node (node (node (lf 7305658333200028598407) (lf 1876046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849709) (lf 122610110881943) (lf 68727329366077)) (node (lf 14161240211) (lf 66524816023605) (lf 1585320401323098144) (lf 3547567)) (node (lf 35736342749213) (lf 106115557171377) (lf 131407546245347) (lf 3449251)) (node (lf 12416524455) (lf 6241787981) (lf 1666395090623021106) (lf 15704342558))) (node (node (node (lf 10403045515) (lf 16107044960) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 66526426882073) (lf 1139544861982818492)) (node (lf 118207768879251) (lf 136902151184565) (lf 893029) (lf 3490127)) (node (lf 53330676293657) (lf 1876169) (lf 68727060930667) (lf 9663922192)) (node (lf 129204361715851) (lf 1712209) (lf 68727597867093) (lf 15436374118))) (node (node (node (lf 43431850270727) (lf 138554572243056) (lf 43431850270727) (lf 43431850270727)) (lf 12685058227) (lf 14967087315) (lf 3375377)) (node (lf 101715631349911) (lf 11946770586) (lf 8781695141208057757862) (lf 3162467)) (node (lf 10773348927599370633250) (lf 117661167575174) (lf 9298240007368016167116) (lf 95667712540696)) (node (lf 15906349229) (lf 63227623530515) (lf 16712130791) (lf 128654538260526)))) (node (node (node (node (lf 1543626759) (lf 117660629778496) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 16443449557) (lf 136905641238745)) (node (lf 7674638247921714299016) (lf 135801968418983) (lf 68725718491165) (lf 3162419)) (node (lf 121506840682651) (lf 532535) (lf 132506789159081) (lf 3482023)) (node (lf 127005338427527) (lf 58829174300683) (lf 132507057856721) (lf 286750))) (node (node (node (lf 92918464454791) (lf 16912449614) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783057) (lf 9076798002144061571270) (lf 1711436585663037500)) (node (lf 29139004497941) (lf 66524279021593) (lf 1859683) (lf 3293509)) (node (lf 53328528793625) (lf 869298094524989600) (lf 130307900334251) (lf 3187075)) (node (lf 15637815465) (lf 14832738507) (lf 135805995344051) (lf 16912449566))) (node (node (node (lf 13624369291) (lf 15436914790) (lf 13624369291) (lf 13624369291)) (lf 12148170899) (lf 53332287234073) (lf 16510730462)) (node (lf 118209782145171) (lf 136902151184537) (lf 2007269) (lf 3424599)) (node (lf 106113677893777) (lf 125358554317000) (lf 68727060930637) (lf 105562780467216)) (node (lf 3020251149) (lf 53331750412305) (lf 136905641320629) (lf 16644333688))) (node (node (lf 43432789794827) (lf 16443187381) (lf 14832722075) (lf 3375385)) (node (lf 119309428007049) (lf 68723570745373) (lf 1908841) (lf 3408231)) (node (lf 1482921) (lf 7047028807) (lf 9298240007367613317292) (lf 117657945423896)) (node (lf 3288719399) (lf 14295916691) (lf 16577880279) (lf 138550143057966)))) (node (node (node (node (lf 11208302727) (lf 126456722931776) (lf 11208302727) (lf 11208302727)) (lf 62126769446957) (lf 1761367) (lf 1121531563521933528)) (node (lf 5570256915) (lf 1107986675685277846) (lf 16980353229) (lf 3277117)) (node (lf 121508719730829) (lf 450591) (lf 8855486620552901755048) (lf 3391859)) (node (lf 8486285992611741450374) (lf 13758980235) (lf 1085498367919587504) (lf 12885426206))) (node (node (node (lf 900812294652559497) (lf 128657222615126) (lf 900812294652559497) (lf 900812294652559497)) (lf 132504104607917) (lf 9076798001593970114710) (lf 139104664527069)) (node (lf 954862087519248530) (lf 136901614297269) (lf 106994141370980030466244642) (lf 3244363)) (node (lf 18143888220177) (lf 106115221553312) (lf 131407411765419) (lf 3416479)) (node (lf 1400875) (lf 15906513101) (lf 1099011914909499570) (lf 12215148598))) (node (node (node (lf 42333143965709) (lf 16644874360) (lf 42333143965709) (lf 42333143965709)) (lf 133602945163411) (lf 136903762043081) (lf 3350935)) (node (lf 963870386017198226) (lf 12685041835) (lf 1612345848116297766) (lf 3318163)) (node (lf 319523) (lf 56630687899719) (lf 132507057873101) (lf 15369109520)) (node (lf 7315234829) (lf 62128917192777) (lf 139104933028053) (lf 105564793733166))) (node (node (lf 96216999387271) (lf 1499191) (lf 14161633435) (lf 3473695)) (node (lf 1269787) (lf 12953559197) (lf 66527500755017) (lf 3342697)) (node (lf 1876149) (lf 14027399367) (lf 16040943847) (lf 136349643374616)) (node (lf 131403519221931) (lf 1089988771796639890) (lf 16577650871) (lf 117659958689846))))) (node (node (node (node (node (lf 1204359) (lf 128655075131446) (lf 1204359) (lf 1204359)) (lf 131403384971407) (lf 5704933397) (lf 1693419988130267192)) (node (lf 1187857) (lf 101717107957927) (lf 122059885199514) (lf 3260709)) (node (lf 1286299) (lf 16980091053) (lf 136905372803303) (lf 3506539)) (node (lf 96218610196615) (lf 15638077641) (lf 62129722695729) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 138551351017536) (lf 11208417415) (lf 11208417415)) (lf 91880723694654925561987088) (lf 122610110882003) (lf 1121530463204868280)) (node (lf 12013723795) (lf 66524816023607) (lf 1827031) (lf 3440961)) (node (lf 10551681742394114621454) (lf 4362543153) (lf 1630362445917470762) (lf 3375481)) (node (lf 7046832169) (lf 6241755211) (lf 1666395641519816786) (lf 827422))) (node (node (node (lf 10403029131) (lf 1876064) (lf 10403029131) (lf 10403029131)) (lf 132504104607889) (lf 66526963769431) (lf 139104597409980)) (node (lf 47830836371475) (lf 136901614297257) (lf 1876069) (lf 3408207)) (node (lf 53330676293661) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 3383707)) (node (lf 129204227498123) (lf 1504246261309063182) (lf 66528306159669) (lf 1335392))) (node (node (node (lf 918828892453707914) (lf 136355146301546) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852204085) (lf 1117012018962530504) (lf 3383707)) (node (lf 84628054252200188107210772) (lf 12617924778) (lf 131407143526567) (lf 3490145)) (node (lf 1400995) (lf 118210990497927) (lf 139104396091597) (lf 85772107743256)) (node (lf 12685025453) (lf 1728595) (lf 9298262528114529304756) (lf 11677769774)))) (node (node (node (node (lf 1335443) (lf 138550679928886) (lf 1335443) (lf 1335443)) (lf 1071953480082866318) (lf 16443416787) (lf 136905775554745)) (node (lf 82209907429036952849072136) (lf 135802102669479) (lf 68725987057741) (lf 3162411)) (node (lf 51131384569877) (lf 106115557073053) (lf 136904835915945) (lf 3408241)) (node (lf 127004935774343) (lf 1663051) (lf 1657386792527724592) (lf 15369207836))) (node (node (node (lf 1122313) (lf 16107044942) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 119311441649815) (lf 68727329235005)) (node (lf 14161436819) (lf 66524279119897) (lf 1585320401323032608) (lf 3178821)) (node (lf 53328528793629) (lf 106115557171361) (lf 131407546245323) (lf 3473785)) (node (lf 11342766217) (lf 7315496973) (lf 135806129692899) (lf 16107044894))) (node (node (node (lf 11476787339) (lf 16241279072) (lf 11476787339) (lf 11476787339)) (lf 11289650596080848748562) (lf 66526963769429) (lf 2023663)) (node (lf 100615582834823) (lf 136901614280857) (lf 1876195) (lf 3539279)) (node (lf 53330676293649) (lf 1745101) (lf 62129722712141) (lf 10939924496)) (node (lf 15771984011) (lf 62127843434573) (lf 68727597867061) (lf 15704809578))) (node (node (node (lf 25840603766799) (lf 138554706460786) (lf 25840603766799) (lf 25840603766799)) (lf 12148170901) (lf 14967087259) (lf 3457297)) (node (lf 119307817394327) (lf 1548349) (lf 9076843046387410583718) (lf 3309923)) (node (lf 1384611) (lf 126457260597382) (lf 9298240007368016167084) (lf 100065759117336)) (node (lf 8707709976289488486540) (lf 63227757748243) (lf 16712130775) (lf 131953073193006)))) (node (node (node (node (lf 4765048839) (lf 12885688384) (lf 4765048839) (lf 4765048839)) (lf 62125695688745) (lf 16443482325) (lf 136905641238713)) (node (lf 7674638256168252850316) (lf 135801968320663) (lf 12839492372788570325020) (lf 3277107)) (node (lf 121506572230805) (lf 532527) (lf 136904835670185) (lf 3506545)) (node (lf 127005875298439) (lf 12175202411205714526218) (lf 132507057856689) (lf 1335326))) (node (node (node (lf 92919001391241) (lf 14362083414) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607919) (lf 8191327264458147414166) (lf 1711436585662906428)) (node (lf 86321931657363) (lf 94298575369917379513745432) (lf 63229100089443) (lf 3342661)) (node (lf 35736342749201) (lf 106115490054320) (lf 130307900137643) (lf 3219847)) (node (lf 12416524425) (lf 15906480331) (lf 1108019665061036242) (lf 11677319203))) (node (node (node (lf 13624500363) (lf 15705350250) (lf 13624500363) (lf 13624500363)) (lf 16308936883) (lf 66526963769369) (lf 3162371)) (node (lf 118209782145159) (lf 136901614182553) (lf 1892455) (lf 3473751)) (node (lf 106113677861009) (lf 1630279) (lf 68727060930605) (lf 9664315408)) (node (lf 4094042157) (lf 62127843434513) (lf 139104664576213) (lf 16912449571))) (node (node (lf 43432789794823) (lf 16443220149) (lf 14967005387) (lf 3522841)) (node (lf 7969822190145161576596) (lf 11658630518499183001628) (lf 66528037642343) (lf 3424615)) (node (lf 1876137) (lf 4899528713) (lf 16175194347) (lf 10201333784)) (node (lf 3154468903) (lf 16309215443) (lf 16577880247) (lf 105565330604086)))) (node (node (node (node (lf 13355786375) (lf 128655746220096) (lf 13355786375) (lf 13355786375)) (lf 62125695672337) (lf 1540279456911474758) (lf 1121531563521933496)) (node (lf 5570453523) (lf 1107986675685179542) (lf 14832738461) (lf 3309885)) (node (lf 8117288054694580748428) (lf 385055) (lf 9150634525732254580904) (lf 3424627)) (node (lf 8486322021408760414342) (lf 129206375243915) (lf 1085498367919390896) (lf 548894))) (node (node (node (lf 1138699) (lf 131955757547606) (lf 1138699) (lf 1138699)) (lf 132503030833297) (lf 1777753) (lf 139104664527037)) (node (lf 1237015) (lf 106115288719529) (lf 133606435250403) (lf 3293515)) (node (lf 35736342732825) (lf 614467) (lf 129207851638955) (lf 3441021)) (node (lf 10994466657705893576714) (lf 15906611405) (lf 1108019114164240562) (lf 12885426211))) (node (node (node (lf 9887797121270329483274) (lf 16912449637) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16308920467) (lf 119311441666201) (lf 3449251)) (node (lf 963870386017198214) (lf 12685041819) (lf 1612345848116068390) (lf 3375457)) (node (lf 352291) (lf 56630687948871) (lf 132507057873069) (lf 131951059927056)) (node (lf 11879686315) (lf 62128917192721) (lf 139104933028021) (lf 11677491246))) (node (node (lf 783705509597364358) (lf 3825655859) (lf 122060556353738) (lf 3522847)) (node (lf 10537361555) (lf 16980123837) (lf 66527500754985) (lf 3359083)) (node (lf 1026919682631073954) (lf 14564270279) (lf 16040943791) (lf 138548666662936)) (node (lf 131403519221927) (lf 1744981) (lf 9150697582724241866934) (lf 12214599734))))) (node (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (lf 131403384938639) (lf 6241853525) (lf 1693419988130136120)) (node (lf 26939175854089) (lf 101717107957911) (lf 1810525) (lf 3309861)) (node (lf 1269907) (lf 16980091037) (lf 132506789404873) (lf 3244397)) (node (lf 127005338443943) (lf 15638143177) (lf 62129454063665) (lf 105563585773596))) (node (node (node (lf 13355901063) (lf 1876035) (lf 13355901063) (lf 13355901063)) (lf 106114751783085) (lf 119311441748167) (lf 2072701)) (node (lf 14161207443) (lf 66524279136297) (lf 53332287299617) (lf 3473729)) (node (lf 1318945) (lf 4362477601) (lf 1630362445917274154) (lf 3408249)) (node (lf 7046897705) (lf 7315497035) (lf 1666395641519816754) (lf 1875998))) (node (node (node (lf 11476770955) (lf 15435874400) (lf 11476770955) (lf 11476770955)) (lf 8855234388183685070992) (lf 53332287348761) (lf 139104597278908)) (node (lf 47832447049751) (lf 136901614297241) (lf 827491) (lf 3440975)) (node (lf 35736342700049) (lf 1679561) (lf 1071985919098699946) (lf 83572547584016)) (node (lf 11745452171) (lf 1504246261309030414) (lf 68727329415253) (lf 1876003))) (node (node (node (lf 918828892453732493) (lf 133057014022256) (lf 918828892453732493) (lf 918828892453732493)) (lf 7852236853) (lf 977398781112287384) (lf 3293453)) (node (lf 84628054252200188107210760) (lf 12617924762) (lf 9076870068535266394310) (lf 3514795)) (node (lf 1466531) (lf 127007083520135) (lf 139104396091565) (lf 10200793112)) (node (lf 15906250925) (lf 63227757764691) (lf 9298276040562678857908) (lf 15369355310)))) (node (node (node (node (lf 89070240874630) (lf 12885450816) (lf 89070240874630) (lf 89070240874630)) (lf 1071953480082833550) (lf 14295916693) (lf 136905775456473)) (node (lf 114909770817679) (lf 135802102669463) (lf 68725987057693) (lf 3309867)) (node (lf 85835946946058649289785356) (lf 139101174472877) (lf 136905372803273) (lf 3441009)) (node (lf 100617059360903) (lf 58829174317131) (lf 1657386792259289136) (lf 131951865233436))) (node (node (node (lf 13745036271623) (lf 16241279054) (lf 13745036271623) (lf 13745036271623)) (lf 97318524493969) (lf 118211661586583) (lf 68726792364093)) (node (lf 7748434236364146507923) (lf 66524816023593) (lf 1585320401054597152) (lf 3227973)) (node (lf 18144022437905) (lf 106115557105825) (lf 131407546245291) (lf 3506553)) (node (lf 15637749927) (lf 100344827939109294114947084) (lf 134706483716307) (lf 16241279006))) (node (node (node (lf 13624270987) (lf 16643981408) (lf 13624270987) (lf 13624270987)) (lf 12282405043) (lf 53332287332377) (lf 2023647)) (node (lf 118207768879239) (lf 106115288604825) (lf 1908965) (lf 3342675)) (node (lf 88521223381137) (lf 1876173) (lf 62129722712109) (lf 95667175669776)) (node (lf 8633859947400709554314) (lf 62127843434569) (lf 139104933028083) (lf 16107462768))) (node (node (node (lf 43432789811215) (lf 138555109113976) (lf 43432789811215) (lf 43432789811215)) (lf 16443154611) (lf 14832787659) (lf 3490065)) (node (lf 119307817394325) (lf 68723839311901) (lf 9076870068535266164902) (lf 3342691)) (node (lf 1417379) (lf 1646665) (lf 8855504637150434525356) (lf 105563317338136)) (node (lf 1433647) (lf 12470512450370236071954) (lf 16712130743) (lf 133052584837166)))) (node (node (node (node (lf 9597689991) (lf 12885729344) (lf 9597689991) (lf 9597689991)) (lf 62126769446959) (lf 14832803989) (lf 136905641107641)) (node (lf 1204243) (lf 828762948696850582) (lf 16980353237) (lf 3211577)) (node (lf 121506572230797) (lf 532511) (lf 9150666052579048063176) (lf 3539313)) (node (lf 6715398561535624495238) (lf 12175328511995280900106) (lf 132507057660081) (lf 11677319198))) (node (node (node (lf 110511187435657) (lf 15369683030) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849681) (lf 9076798002144061571222) (lf 1711436585126035516)) (node (lf 117108525703317) (lf 106115288719541) (lf 106993846205060452603936802) (lf 3457353)) (node (lf 53328528793617) (lf 106115490054304) (lf 131407411962059) (lf 3375485)) (node (lf 15637881001) (lf 13758980237) (lf 1108019665061036210) (lf 11678277678))) (node (node (node (lf 7453250302387237781643) (lf 16108003440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12282388627) (lf 136903762043093) (lf 3293443)) (node (lf 819738705199775878) (lf 9150418326558640242840) (lf 57731273482311) (lf 3490135)) (node (lf 88521156264080) (lf 47834058006599) (lf 110016824868412175078228012) (lf 117657408552976)) (node (lf 7315267629) (lf 62128917192781) (lf 139104664576181) (lf 16912769148))) (node (node (lf 43433863667727) (lf 16443154581) (lf 14967005339) (lf 3522845)) (node (lf 7969822186296669536392) (lf 12953559221) (lf 62129454243913) (lf 3457383)) (node (lf 1482925) (lf 5973352521) (lf 16175194343) (lf 15369175064)) (node (lf 97318524510375) (lf 133605092909203) (lf 16577781975) (lf 12214362166)))) (node (node (node (node (lf 10134610055) (lf 131954281152576) (lf 10134610055) (lf 10134610055)) (lf 62126769446953) (lf 1540279456911474710) (lf 1121531563521802424)) (node (lf 10403094675) (lf 1107986125593821334) (lf 16980353181) (lf 3244351)) (node (lf 8117414155484147122316) (lf 1432179869500162078) (lf 9150666052578913616040) (lf 3473779)) (node (lf 1384489) (lf 15772246155) (lf 1085498367650955440) (lf 639006))) (node (node (node (lf 2885787659) (lf 133055269191766) (lf 2885787659) (lf 2885787659)) (lf 106114751733905) (lf 53332287348821) (lf 139104664395965)) (node (lf 30238650343447) (lf 106115288719513) (lf 1053968771944571042) (lf 3342667)) (node (lf 53328528777241) (lf 680003) (lf 1071986469458690250) (lf 3473789)) (node (lf 11745468587) (lf 14832738445) (lf 2007157) (lf 12886237248))) (node (node (node (lf 86321394720907) (lf 16913309820) (lf 86321394720907) (lf 86321394720907)) (lf 8929043885775664726162) (lf 136903762043033) (lf 3482023)) (node (lf 963870385950048390) (lf 12684976283) (lf 1612345298024710182) (lf 3408225)) (node (lf 417827) (lf 47834057990151) (lf 139104127639757) (lf 133050571571216)) (node (lf 12684992683) (lf 132505178579089) (lf 139104664330421) (lf 11677581358))) (node (node (lf 79174434898054) (lf 31339772796951) (lf 122060556353690) (lf 3178789)) (node (lf 10537361555) (lf 12685058205) (lf 66528037642313) (lf 3391851)) (node (lf 1368103) (lf 15638012103) (lf 16040911023) (lf 10469228572)) (node (lf 131403519221903) (lf 5973385299) (lf 2039929) (lf 12214640694))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4a438c3d10785 0x1d1437848738706 0x211c27a884e90eb 0x212c22a877890ef) (w 0x13403e487990d2 0x1aa633186a890f7 0x1c3a43ec72b0e51 0x2206394887f8e56)) (q (w 0x12f427348838b1e 0x221e22e8352910b 0x222618a83130fb1 0x222e394872b0dc1) (w 0x223e303888d895e 0x1c92448c4f50c05 0x1d1436e48938e8a 0x225e43a8724912b))) (q (q (w 0x226627a889109b2 0x147a44dc65f0ded 0xec4439489d835e 0x22863a2870a913f) (w 0x1c1a331c6630cf9 0xd142ab86af0e46 0x19be373866e8aaf 0x224233ec1c90421)) (q (w 0x13d411183dd1106 0x228e12c829a8e0f 0x2296066818f0539 0x1e5a453c25905c9) (w 0x52425748a98392 0xc6c3cd48ab87ba 0x33c21c48ad8fea 0x4e409a8758915f)))) (q (q (q (w 0x59c12e800e826b 0x1a4e39986929163 0x162a459c2730bcd 0x1bc210ac2150a02) (w 0x22042c548b59142 0x152c27a88b78c12 0x83402785429173 0x77c0f186449177)) (q (w 0x22fe2ac8598917b 0x5f2460c19109d1 0x1cec36f48c38592 0x17dc32948c58e72) (w 0x23263e1800e918f 0x1b92465c6650e6d 0x1c4c36448cd8dce 0x2346120833a919f))) (q (q (w 0x3a365c6e70d95 0x1efc00748d38fae 0x1f163e2800e8f7f 0x1a241a2865b0d69) (w 0x230e16788c291ab 0x82a22cc459110d 0x17cc21948878322 0x1f2400748d787ea)) (q (w 0x23662fd829a8f93 0x19e446dc72b0da5 0x1d1436848dd8842 0x1084470c72511bf) (w 0x1eec00748e38c0e 0x108446d86c691cb 0x126c1a948e7878e 0x1fec222880a91d3))))) (q (q (q (q (w 0x237c36e48eb8ffa 0x23be39d873891db 0x12b2478c1af02f9 0x5f2330c6610dca) (w 0x1f64479c2f7045a 0x1eee0f288010f76 0x20dc3e188f30fc1 0x1f5c46148f383ca)) (q (w 0x23d617c82fd10be 0x1f5c3f9822702f9 0x237409248f790be 0x23dc11687f291bb) (w 0x20dc3e1817c91ef 0x20de35683448f87 0x23e60b2816705c9 0x23ee26884d30c89))) (q (q (w 0x5f247cc8f91186 0x23e43ebc85f0fae 0x1e5a47cc2c9059e 0x23fe3ec88fd8636) (w 0x240618e83190f31 0x196c344490391fe 0x17d4329465b82d6 0x241602582108d13)) (q (w 0xb940548285001e 0x1e62483c1bf05d2 0x42417449098626 0xcd40ee82e49217) (w 0x174c478490d85f2 0x58c30f862309a6 0x243e17e82e691e3 0x2446173805105c9)))) (q (q (q (w 0x244e3f181c70f89 0x1f6a48ac1c90415 0x7242a149178632 0x246e11a83349233) (w 0x150248ec8c50961 0x1d14361491f897a 0xf1c491c6dd1243 0x249e1e3879e924b)) (q (w 0x1b52494c8cf0cf5 0x24ae21084dd1136 0x1e7a496c72b0d8d 0x13ba497c7a111ce) (w 0x842498c1910afe 0xc543cb49338322 0xc743ed49358f36 0x137249ac935062e))) (q (q (w 0x1ea43d6893789ea 0x24e445a858e9273 0x24e63d487ad09ea 0x19440e3890505d1) (w 0x24ee3db800e920b 0x27c20b81150175 0x204c4738810813f 0x105e3e0800e822b)) (q (w 0x1f063d784b50f55 0x1ec205dc26d0175 0x134c2da49399272 0x58c0cd493d899a) (w 0x166c1c2851c8337 0x8b4107493f8b3a 0x93c17249418306 0x18724a2c2f71287)))))) (q (q (q (q (q (w 0xa6a4a3c4cf09a6 0x167a4a4c0c904ae 0x1c424a5c383070e 0x1c462c7865f8cbe) (w 0x253602985430985 0x253e3f084450fe1 0x25460ef81eb0a85 0x1c944a9c7450df9)) (q (w 0x5c40bb82d692ab 0xe341f2848492af 0x256e395871c92b3 0x2424aec10502ad) (w 0x1bf24afc047009a 0x1d1438c49619142 0x16244b0852492c7 0x6660d5819892c3))) (q (q (w 0x1c624b2c9630e15 0x1c9430448cb9196 0x18d432e873c92cf 0x13442b8465d8e52) (w 0x9a413882e68ae3 0x25ae477872692d3 0x181a32ac7330ca9 0x17043d8496d88aa)) (q (w 0x25c639d871a92df 0x25ce2d389630e49 0x25d633287190b4d 0x1bca4bbc17f09bd) (w 0x1eca38dc71b0e76 0x77419a496f92de 0x14924bcc1cf05f2 0x1c3237ec6650dfa)))) (q (q (q (w 0x8d42cf470d91de 0xa8c152877a92f7 0x1f6415287da8547 0x25b6154896c854b) (w 0x25f60b484cd0981 0x151a4bfc48f0c61 0x151a4c0c05100a6 0x18224c1c04d009e)) (q (w 0x18224c2c4b11116 0x16fc2d3498789ea 0x228645086c29313 0x163a4c5c5bf0c85) (w 0x1564321498d87ba 0x17bc2f687fa931f 0x17ac2f484c09323 0x17d42fc84c09327))) (q (q (w 0x23a624b88e8932b 0x104c2f1499788fa 0x266e23882e89333 0x11fa4cec5bf0c8d) (w 0x1c4c381499f820e 0x77c0f2820c8e07 0x1bfe39d86fe9343 0xfea4d1c5bf0c89)) (q (w 0xaf419a49a5881a 0x1c743958700934f 0x26a620a86488e3b 0x26161ee84f51309) (w 0x1ae24d5c4f309b1 0xe5435686b98e66 0x13cc2754395868a 0x26be17e8646935b))))) (q (q (q (q (w 0x18da4d8c59f103d 0x237c38549b38a96 0x26de1548822936b 0x16324dcc3f50909) (w 0x1cac37a49bb8a96 0x94014843a937b 0x27062088352937f 0x1472449c8930d85)) (q (w 0x270e2cc859d0366 0x2716209838906a5 0x1fd24e3c0530741 0x272615082a9053a) (w 0x16924e5c17105b1 0x2072332c6650e32 0x136a38cc5490a86 0x9cc2f249cd912e))) (q (q (w 0x181a4e7c61b0c46 0x13cc0dc49d18896 0x275625a881c93a7 0x146a4ebc61f1045) (w 0x276630d861f036e 0xa6c4edc1ab0335 0x1da400749dd853e 0xcec13883388ed3)) (q (w 0x432a86ac93bf 0x15f425f4655868a 0x9d42f349e18afe 0x5b400749e38c7e) (w 0x279612c829e82db 0xba24f3c25905d5 0x23540b549e985f2 0x27ae209864291ab)))) (q (q (q (w 0xdaa25fc4cd097d 0xf7425749ed86fa 0x27c6373871493df 0x27ce1fa85f3086d) (w 0x16d2457c459115d 0xfc423f89f5882a 0x186c0db861e93ef 0x247e2bd891e93f3)) (q (w 0x27ee06980d5001d 0x27f624283b308fd 0x13024ffc2590b79 0x11f2260c5f30bee) (w 0x5f24e3c47f138e 0x27e4321827103d6 0x16c42f14a018c3e 0x152c2914a0384de))) (q (q (w 0x108447684ae940b 0x28260a88336940f 0xb92505c5eb0c39 0x1822506c26f04ea) (w 0x13d4446c455111a 0x27c64f886e4941f 0x1622508c2590b6d 0x1f7a509c4f707b6)) (q (w 0x285e2c68a1587a2 0x147a50cca150959 0x17642e8817d0aba 0x28761cf85469437) (w 0x12bc50fc9230785 0x288e17682e89443 0x279a512c3d10b11 0x14242744a27839a))))))) (q (q (q (q (q (q (w 0x42451388fe9453 0x28b608f87829457 0x22c42de853305d5 0x28ac00781070c9e) (w 0xb0c14e4a2b8f6e 0xbec5044a2f8312 0x17644a8817c9463 0x14cc2dc818905ca)) (q (w 0x28ce4ff825913ca 0x1daa35ac6b50689 0xaf41884a3581ea 0xa644a8810502fa) (w 0xb9417585d90baa 0x28cc29985b9004a 0x1edc3ec89ff04b2 0x23f4328864f0fce))) (q (q (w 0xbec3c149519456 0x18e41528a33891e 0x1d1439287370c0e 0xba421082ed0da2) (w 0x253c4ff87d9018e 0x1f8c3ef879706ba 0x1fcc25284790fc2 0x16fc2e885d50fe2)) (q (w 0x254429885350b6a 0xa9632785490fd2 0x5f42b9818d1451 0x139c01484e88a63) (w 0x175429881711436 0xd3425e85b50bb2 0x193c3288a2b054a 0x1822152c7e70f6e)))) (q (q (q (w 0x18e627a84d9112e 0x225e061814b140d 0x22d62c488b509b1 0x1b5a4a8c4f507a2) (w 0x7344584a1b8dce 0x230e461833a9457 0x1f6251bc36d0865 0x253c3f14a398636)) (q (w 0x28f62fa88fe9477 0x28fe2198027086d 0x10542da852b0ca5 0x194a295c2a508fa) (w 0xa96152852b0a5a 0x14ae21087130da9 0x1624520c9f10951 0x1cec39c86369487))) (q (q (w 0xa9651e82a48e73 0x28da39dc2410669 0x2543a74a37947e 0x1a404481270426) (w 0xa6c012819a8113 0x9643ec4a458532 0x14ac37b4a478636 0x23c405e84df087a)) (q (w 0xb1414c829b02fe 0x151a295c5d302fa 0x1e5a37bc5bd05c2 0x13cc45a4a47948e) (w 0x16e42958a389493 0x12cc4a887f1148e 0x1f7c3cb835d0dee 0x194425287e10fc6))))) (q (q (q (q (w 0x15243db847d0906 0x1fb42b183bd076a 0xa941a9855b0fd2 0x193c23e46f78fce) (w 0xd4c1de83b50dee 0x28aa37bc7e7054a 0x143427384e90052 0x151c137817d0bce)) (q (w 0x17c42bd85b50b7a 0x157c2b186f7097a 0x1edc1528353076a 0x26d420e42a58fce) (w 0x1bde1e8835d0b12 0xf1a071c0e31469 0x1b1c257858d0112 0x1d1439586dd0e16))) (q (q (w 0xf4420e86d10da6 0x188c25d8a488113 0x5f436d82d50dda 0x1dac1a285d30d66) (w 0x110c223843f13b2 0xf441ae8089087a 0x1edc3da87dd0fbe 0x14842d187e70fca)) (q (w 0x1fa415283e50a92 0x156c1d185630fda 0xfc41a983bb0782 0xa941fa87e10fce) (w 0x1bdc3ef44438fc6 0x110c3f8894f09ea 0x1f841a9855b0fda 0x1f9c3f183f507e2)))) (q (q (q (w 0x1fa415283e50a92 0x1bac39986ac8887 0x172c25d86ad868a 0x162444884d9079e) (w 0x1b9c38587250df2 0x107436886d70e8a 0x1e0a368c35d09ea 0x1b5e093812d023a)) (q (w 0x49c09c83390fb5 0x1bde17e89348dd7 0x13624dac3f106a5 0x21fc2c44a3589ea) (w 0x1b4420e83cd0da6 0xa72368c4f506ba 0x91446146d38362 0x4cc3ed874f0ed6))) (q (q (w 0x1edc0938139026e 0x236c20f487f8fce 0xaf414c48c38dc2 0x29262ad89b49473) (w 0x143427481ab0c45 0xd4c2b1817c9497 0x187c526c40d0ba6 0x293e2bd84bd1496)) (q (w 0x1434528c18b09d1 0x102c500864694a7 0x157c2e783530812 0x151c17084809403) (w 0xfc41a983b5077a 0xd1252ac57b097a 0x63400746af8d5e 0x1204286805109d2)))))) (q (q (q (q (q (w 0xed41de8a4d0a8e 0xfe452a83530b6e 0xa943f387b707e2 0x636221857b097a) (w 0x16dc136826b1459 0x290c526817d091e 0xd5427384f30a1a 0x12f41f285490112)) (q (w 0x28043f984430af6 0xf443db87e7054a 0x1dac166817c9403 0x10f42238a4b149e) (w 0xeec2b183c11402 0x1f841a987e30fbe 0x11dc1fa83f108d6 0xa943f387b7031a))) (q (q (w 0x1fb4221857b097a 0x16243868630831b 0x13a4014836a859b 0x22742784a0189ce) (w 0x2243ef489d89ce 0x253c1a983bb0782 0x15241fa83f10fc2 0xd543f682a507ca)) (q (w 0x12f42bd818d113a 0x29243f187e70886 0x1b42044c2a50fce 0x157c3f987df1476) (w 0x14843f287b50fba 0x1fc43f087e90a92 0x168c3f389b50fda 0x17cc2f882a507ca)))) (q (q (q (w 0xa9452480890bd2 0x173c32140898fce 0x10ec08489fa831b 0x3544f242a586da) (w 0x23f43ec82a5137e 0x1f9c1a989fd0f6e 0x243429542a5894a 0x96416084b30b72)) (q (w 0x146a221c93513fe 0x1edc221452b835e 0xd743f387e10fd2 0x1fa415287e10fbe) (w 0x16fc31a42a591fe 0x108447684a88da3 0xc6c22187d891db 0x110e3ef879706ba))) (q (q (w 0xd64359c6b30689 0x12cc34384d90db6 0x17340d185b502d6 0x18242c785bf0b96) (w 0x1cbc37c87151122 0x12a42aa86e50dce 0x1a1e1e884f51486 0x1a1c243839908f9)) (q (w 0x1f8c3ef8a37087a 0x1fa43f287b50fba 0x1fb43f383530746 0x179a372c2a50fe2) (w 0x1b9e2da85bd04de 0x1f8c3ef894f0d0d 0x1b941cc847d090e 0x1fa43f287b50fba))))) (q (q (q (q (w 0x1fb43f383530746 0x262a372c2a50fe2 0x1c942548891090e 0xe644cb498b8dba) (w 0x1f9c1a986e50fe6 0x11340eb85568dcb 0x262c2c4858f08a2 0x13d43f287dd0e16)) (q (w 0x222c30145578fe6 0x155c31484a89317 0x226437887450dba 0xd741e884d912a2) (w 0x14fc3ef894f0966 0x12943f083990fc6 0x1fc427a86e50ca2 0x22429087ed054a))) (q (q (w 0x1f9c1a983a30fd2 0xf1449184ac854b 0x129422187e08aaf 0x1f9c3db86530887) (w 0x15d432946e58aea 0x12ba4cbc2a51247 0x4dc0378925924a 0xf7c222835d0e9e)) (q (w 0x1f8c3ef87970796 0x265c25289c30fc2 0xa942ba86e50fe2 0x1fa404487e706a6) (w 0x1f6c122874e854b 0x11f2372c139026e 0x15d429b89d90822 0x265e08484848fb7)))) (q (q (q (w 0x16d43f387db0ca5 0x1edc22182a50ba2 0x2242221c7e90fce 0x38a3edc8711126) (w 0x181c21082a1017a 0x1d1438987250daa 0x288436186c9024e 0x15d44e183cb0786)) (q (w 0x253c1ae87db0fda 0xe343ef8a370fc2 0x1fc404487e708fa 0x104c2df87e90886) (w 0x1f8c15284150832 0x1b262a98a4281c7 0x16d4329853708f9 0x224e07182a50822))) (q (q (w 0x1f8c4a783d10951 0x1d1436e847d090e 0x13d41ae84d90de2 0x1f7c51b87ed0fc2) (w 0x1fc43f485750a6e 0x38c2da84b30886 0x125c32140e39126 0x38c32945378fe6)) (q (w 0x1a1c1e886c881c7 0x18a444c468789ea 0x18a61ae868712a2 0x14da343c92d0de9) (w 0x1ed43ee87ed0c52 0x1fa42da84b30fca 0x12bc44a86f08a6f 0x5c4279887f09b2)))))))) (q (q (q (q (q (q (q (w 0x1fa43f3893f0b36 0x94406387d88d93 0x8f4372817d140e 0xf8c3cb86c90486) (w 0x253c29b89c30796 0x1edc3ef835d0fc6 0x1fc43f4834d0fce 0x12cc2dc87e10ca2)) (q (w 0xa9422180e30b6a 0xe3429f45378112 0xd7431487db0966 0x1b5c0f0887e8c53) (w 0x14fc1c684791442 0x1b5e3cb86510a82 0x1b24121823d02f9 0xf8c3cb86d70966))) (q (q (w 0x18a43f689c30796 0x1ed43ee87df06ba 0x1fa43f387e50f6e 0x1fcc3f1894f0ca2) (w 0x176420c84150baa 0x38c3f085370b7e 0x224152834d0fe2 0xbb419a42a58886)) (q (w 0x38c25282a48887 0xa9617d82e681c7 0x21c2071ca3d01c5 0x18a63ef853786ba) (w 0x28044a784f30c05 0x29400746c98fe2 0x1b242528437147e 0x21c436187450e4a)))) (q (q (q (w 0x1fb41c687b70fbe 0x17c43f3889d06aa 0x17c432946c380aa 0x16741e584ae8daf) (w 0x1cac0ee86e10dd6 0x1e5c284872902fa 0x1294500894f0d92 0xb6c13787e70dae)) (q (w 0x104c2e886c30f6e 0x16f42da85bf0fc6 0x12f429f891f0be2 0x1b0e071857b0112) (w 0x1b0c364c39906a5 0x12f42bd853f0fce 0x136a071c08901c6 0xb0449a46c382fe))) (q (q (w 0xf1a372c8fd0fb2 0x9414c46eb86aa 0xb0430f46f18536 0x2ee05080ba8deb) (w 0x65a25fc169097d 0x134c2f1419782c6 0x179626985e48bc7 0x97a261c1690985)) (q (w 0x5940e7425f82ce 0x6760b1819c839f 0x22ca2f0c4d30bc1 0x134c2f3472989a6) (w 0x15be268856e8bcf 0x145a28cc4cf0a31 0x133c28d4517899e 0x147e267851e8a37))))) (q (q (q (q (w 0x15aa2b9c4d10ae5 0x13442b6456b89a2 0x1476267851c8adb 0x26e2395c5f91261) (w 0x58c0cc4745894a 0x1ede26989c48333 0x264a3edc4d31331 0x5a44ca487f82d2)) (q (w 0x22560b489e09127 0x280a44cc5f513fd 0x10544f148b389a6 0x13060b484c0925b) (w 0x23f2498c5f513c9 0xcf41cb48fd8632 0xe5e2648502867b 0x6020afc15f0499))) (q (q (w 0xcfc1f7415b82b6 0x6f60ae81bc8303 0x12da126c1610971 0x58425d433f82c2) (w 0xfbe0668a2e82c3 0x23e225bc5ef14a5 0x17a447844b991ea 0x140e0b289788977)) (q (w 0x2722478c5eb1495 0x5a44a648f58562 0x241e0b7890691f3 0x14c244bc447112d) (w 0x195c0004531800e 0x632c80008caf 0x5aa32cc67f02d5 0x1a0c0b5467f8d02)))) (q (q (q (w 0x5ae342816a8d03 0xd1218fc69f063d 0x1adc1bc43458d62 0xebe36083ae86f3) (w 0xde2336c7130cd9 0x1c4c1d743798e26 0x19c63558670875f 0x19da33ac6ab0ce9)) (q (w 0x1ccc34646778d56 0x19fe39a867e8d07 0x1aba340c7230d01 0x1c240b546858e46) (w 0xd16384834482d7 0x1af2333c6db0ccd 0x1b6c32b468d8db6 0x1a7e36d86b28caf))) (q (q (w 0x2334c6a10cd1 0x58c00740018d42 0x5a60b4800e82c7 0x3a0b2c165001d) (w 0x5bc007416782ce 0x1a863ca800e82df 0x3a355c7cb001d 0x1f3c00746af8fa2)) (q (w 0x1ace3c0800e8d63 0x3a35bc7d3001d 0x1d3400746bd8f9a 0x1e003817c801f) (w 0x5f2005c00b02f9 0xd04126400d801a 0x9361a0833e82fb 0x5f20b0c34102c1)))))) (q (q (q (q (q (w 0x131c126417d898e 0x5862638160849b 0x225219fc4cd0985 0x10344594341899a) (w 0x131e269892c8987 0x14c2360c05111f1 0xb043ec453189a2 0x2c00381668db7)) (q (w 0xdde1bb88d48e13 0x13ee27d84fd11a9 0x277227ec051039d 0x73a389c005014e) (w 0x2ac17582e703be 0x238420f47238012 0x27d239ac6070e67 0x10342de474d8816))) (q (q (w 0x15dc32947818b6e 0x140427f88d48f2b 0x1f3603783c48f97 0x16343e7c70d0c65) (w 0x34003893a8fa3 0xbf432447d38016 0x22ce1f2841e912b 0x23e606980d51275)) (q (w 0xa62496c3691275 0xda421d494d8352 0x25464ad86c6929f 0xf1a4bcc2bf0ed5) (w 0xf12035c06b06c2 0x1bca1b0c5a712a2 0x30c39a495191de 0x1b6e18d86da8e6b)))) (q (q (q (w 0x1f9c16582d10fa5 0x265635483289327 0x15ca4ccc40d0c8d 0x26e62a389b583c6) (w 0x58a4e2c0c3083d 0xaa439a49c98042 0x197632e86068e6b 0x27763ec85f90fd1)) (q (w 0x15dc4f0c5f90ca5 0x22444aa8a0493c7 0x23724aac5c1096a 0x24ea46ec35d00de) (w 0x17043f949e58146 0x15542a988d493eb 0xcdc0f2824693f7 0x154446a49ff8676))) (q (q (w 0x8ec17c83389407 0x28be2a58588945b 0x1c4a524c35d09b1 0x9d43244713815a) (w 0x293613a85e29497 0xbec527c2bf1411 0x294e18d89350fb2 0x192252ac0230875)) (q (w 0x1f4a526c643149a 0x295e0f287d38fce 0x15ec0e6892d1139 0x2243f3891f097a) (w 0x27aa44ec0e307ee 0x181248fca4d0822 0x24b6280858f0346 0x16624f5c54b0c61))))) (q (q (q (q (w 0x166a52cc37f06f6 0x22121c2c59d070a 0x9142cf48858af6 0x297625e853e94b7) (w 0x175c2db4a5f8af6 0x298e0c5829c94c3 0xf0c02080130001 0x2640c086cf078e)) (q (w 0x38a04cc41d0842 0x6063f3835307e2 0x125634286d90929 0x9fc3ec85f90535) (w 0xa8405e85a90496 0x156c1cc853e84ff 0xf0c020833c8d9f 0x15d445f43c3878e))) (q (q (w 0x22fe06a894e8db3 0x1bea13fc27f083d 0x231425546fb8cb6 0x194a532c635129f) (w 0x17044f54a67894a 0x29a61fa843693d7 0x1202535c57b0ca5 0x120a536c109073e)) (q (w 0x3da537c109073e 0xd1c2b94a718176 0x29742a3808903c6 0x1b5a539c57b097a) (w 0x237c20f46d78af6 0x13c41bf84e894eb 0xbac18281ce94ef 0x29ee17e82e894f3)))) (q (q (q (w 0xb9a461c8c30955 0x29642194a7d820a 0xe0c1c386d894b3 0x1b662ba855914b2) (w 0x73452cc10105d1 0x120405583fa94ff 0x1c8e05687229503 0x2212541c35d0841)) (q (w 0x70c2b94a858be2 0xba2543c5470a7e 0x1622544c2f90386 0x1202545c3cd0aa6) (w 0x96414c4a8d8742 0x123c2564a8f8bea 0x127424c83529523 0x151c1de89b4893b))) (q (q (w 0x1ae441b49b58a7e 0x22842c646b98786 0x2a4e1608334906f 0x12b454ac8c50c6d) (w 0x139c0148196952f 0x10f4257419789d2 0x2a6e2f58a6a9533 0x3161f680c50845)) (q (w 0x2a7622d845706a5 0x10fe244843f0951 0x139e273837d1401 0x1186231846106a5) (w 0x273a54fc2d30675 0xee44394aa1882a 0x2a0423e43b98822 0x2a062af835290e7))))))) (q (q (q (q (q (q (w 0x2a5a551c2d30c45 0xaec30e4a97891e 0xc143244aa58bba 0xc043234aa78ac2) (w 0x1940494aa98bba 0xba4054825e80cb 0xa6c3ec4aab85ca 0x2abe2bd897c955b)) (q (w 0x1d4000c0010d7d 0x3141e383c300e6 0x1a0c0de407386ba 0x95c14f40758cb2) (w 0x2ac615d861e8d7f 0x2ace17f824f05cd 0x188a55ac2750bc9 0x2ade2f5850d058a))) (q (q (w 0x146c55cc1730bc9 0x1d041e586609577 0x62c12787d28cc3 0x70c47c829d11b2) (w 0x109c0714abd839a 0x12f42bd837d09ce 0x70c1724427910a 0x23c40cb488584b2)) (q (w 0x2afe1fc85bc832f 0x290e1e8854b1485 0x11f2560c9f10959 0xf0a561c3bd076a) (w 0x15d434687ed07a2 0x12cc0b0853f0dda 0x1b54467889b09b2 0x297c3f4835d083a)))) (q (q (q (w 0x6041f283a30732 0x168c29080e30112 0x1a361e88a2e8303 0xcf2356c6ad02c1) (w 0x4c1a183e90002 0xf1c04c841d0082 0x1b7449088df10e2 0x61e884a911da)) (q (w 0x1512009c5670c89 0xbe419a404188e6 0xcf600180d68133 0x18721a1c1b30a35) (w 0x19fc34843e98b7e 0x1444282819a8ddb 0x28be2b0864491db 0x12b24e2c4471389))) (q (q (w 0xb9a562c3dd0286 0x27c42c64ac784ea 0xcea565c4ad1593 0x170431a4acd82ae) (w 0x2b4644584aa959f 0x196a153c2a713f5 0x277210dc21b043e 0xcda4b6c96d1122)) (q (w 0xecc4e049dd8582 0xfdc069843695a7 0x2b5e143843895ab 0x16d256cc40901c5) (w 0xd342324adb87e2 0x2b642324add868e 0x2b662df85b888cb 0x12ba56fc25d05d5))))) (q (q (q (q (w 0x12ba570c58913e2 0xf6c27f898b9316 0xd342b28a4c95c7 0x2b961a6856e949b) (w 0x27bc573c9f10b1d 0x92c14c4ae987ba 0x1f4c2ee861c95d7 0x2bb611d82411326)) (q (w 0x188a577c0ad07f5 0x79c3224af185a2 0x2bd617b87d295e7 0xcec19b81b303ca) (w 0xcd257cc61915ef 0x21c1124afb8426 0xd6434883c706f2 0x171c2e489fb0cfe))) (q (q (w 0x75c3da87dd0fca 0x21e32f85890b1e 0x38c0c083f50fc1 0x123c31a80870fde) (w 0xbb40cf82fb0f06 0x15ec19a87e90a36 0x1a342c787eb0426 0x1b7c490865f11de)) (q (w 0xf4425786dd0dc6 0x13cc21e83210fda 0x194c0938619070e 0x2a5425540e38c1e) (w 0x38c3ef4379891e 0x38e3f187f315f2 0x2bd2307ca410b1d 0x1cc3f44a418132)))) (q (q (q (w 0x60452087ef0a1a 0xcd425287e10f2e 0x2a2c2c787eb0426 0x248446f865f0d1a) (w 0xf4425786dd0dc6 0x13cc3da87dd0fbe 0x186457b8127070e 0x291c3f74073887a)) (q (w 0x1fb403980e28303 0x2272039c7e30fe6 0x1fac3f784650be2 0x18dc31a854b0b82) (w 0x123c25586df11de 0x49c17682fb0f06 0x6cc0db833b066a 0x1fb43f885170a3e))) (q (q (w 0xe1c21e87e30fe6 0x10a4556407380e6 0x179423e826f11fa 0x17b422b83990c3a) (w 0x1ae2071c7e7153a 0x1f841ae841d07ce 0x2a6c3f484f701c6 0x154c21e87dd0fca)) (q (w 0x1fbc3f9854b0fd6 0x104c2f240e387a2 0x17bc28bc61d08af 0x38a346c31b0fb2) (w 0x163c36e88df1242 0x12bc371865f0b1a 0x84c21e8337024e 0x22763f683d1066a)))))) (q (q (q (q (q (w 0x1f6247eca471219 0x1e5c523831b0532 0x2bde3e981a9155b 0x2bf62e98af991fa) (w 0x1f7c44e85e90c3a 0x5dc346489d866a 0xcd40a982470f2e 0x17bc329468d866e)) (q (w 0x2bfe3cb831b0fb2 0x2b261ee8ac913dd 0x7343ec88f90535 0x55423387970636) (w 0x18743e9824704de 0x26d42a2864d03ba 0x2a6c1a383b312fa 0xcdc19a868d0946))) (q (q (w 0xe3429b468d8822 0x21fc3f487e1136a 0x1874505864d0bda 0x1a3229bc7ed0fce) (w 0x182c57e84111572 0x15242a587eb0a6e 0x1b8c490865f0b1a 0x22741e884af0dba)) (q (w 0xcdc10981270fbe 0x1f8c3f987ed066a 0x2902305c073087a 0x21a346c2f714ae) (w 0x2a6c31b87e901c6 0x248446f88ef0c6a 0x1b7437186df091e 0x49c17d84af0f06)))) (q (q (q (w 0x67c3f782ed0642 0x1fcc21e83d10d1a 0x197c071858e810f 0x1b74371892111be) (w 0x123c0a184ab1592 0x8fc3a782fb0f06 0x1a34043833b0426 0x21e3f9843d07a2)) (q (w 0x179436e89210a6d 0x21c24384110952 0x1fb41e882f7087a 0x1b7c2478738810f) (w 0x49c17d84af0f06 0x50c3c140e385da 0x8fc3a782fb1592 0x152c071833b0426))) (q (q (w 0xf4434680870fd6 0x1f7c21e87f30fda 0x38e2478a64810f 0xbb409382fb0f06) (w 0x123c0a18a648a6f 0xcec0f28af68d1b 0x18742df85370e73 0x182c17b80870bd2)) (q (w 0x1cc21e87e30fe6 0x182e16088fe810f 0x28c06c4087810e 0xa6414d842b004a) (w 0x5543cb831b0fb2 0x5dc137824705ce 0x2be244ec64f02e6 0x22742f283350c9e))))) (q (q (q (q (w 0x18742098335066e 0x1ce42f2489d8c9e 0x1fcc44e82f70a6e 0x187420985bf087a) (w 0x1f8c043860b0c9e 0x22443f4408780e6 0x1b84329887d0af6 0x54c3a789ef0e73)) (q (w 0x1ce4255489d824e 0x49c44e8783091e 0x13d457384ae8e73 0x109c3ef87e907a2) (w 0x10f439c85c10fde 0xbcc46a4739824e 0xf5c1ed85010b96 0x16342c586310c6e))) (q (q (w 0x1b8c36f865f11de 0x1f4c24782610956 0x8fc0a982390f06 0x1f743f28ac90e9e) (w 0xf5e09382130f6a 0x1dac4f7888b12d9 0x49c0a981510e9e 0x1f841f3827e913b)) (q (w 0x14043f489fb0bee 0x180c448860705e2 0x258c477887d0c6a 0x1b7436f86e111be) (w 0x22743c1848f0956 0x1f743f285c115c6 0x1fba13fc1270f6a 0x1fac39c827f147a)))) (q (q (q (w 0xcdc10983d70a96 0x1fc421e87e3066a 0x1d3c11f8af484ff 0x170417d87830d1a) (w 0x79417687ef113b 0x233451984a892db 0xf4427a858f0e2a 0x25b421387df0fd2)) (q (w 0x26d619d8213087a 0x22760f282ed1139 0x123c3a783dd0c1d 0xbec3e98783047e) (w 0x17c43f484f505ee 0x794109889d0fde 0x1cfc32f8a168c1f 0xbec3c1848f0c6e))) (q (q (w 0x183c4da87eb0a96 0xbb421e833b0426 0x1bbc0b084d8913b 0x68c4fd865b06b2) (w 0x16143ef87e90c12 0x1f743f28739084e 0x15543f7843d0f6a 0x18220b0c54b0fd6)) (q (w 0x1f6427a836f054e 0x17cc2fa87e908ca 0x152c3f581610be2 0x21d4477887d0c6e) (w 0x12ac36e86df0dc2 0x17342e5848f0fde 0xbec29b87830b82 0x9fc176889d024e))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c3da87dd0fca 0x18d20b0c7f1087a 0x27ec34d848905ea 0x181c49682ad02d6) (w 0x1b8432f88ef10fa 0xf744f786e30dbe 0x54c0a8874f0ed6 0x1ed43ee87e50216)) (q (w 0x170457185550642 0x9f40af427f824e 0x9342d285a707d6 0x196c32c86ef0d26) (w 0xbc4280824d93f6 0x18d430188910c0e 0x1b844b188ef10fa 0x123c25586dd0dbe))) (q (q (w 0x1704571827f0f06 0x49c3da87dd0fca 0x91a13fc5550a96 0x23f455682a78352) (w 0x193c21343eb82a6 0xacc0aa876a884f 0xf6c1ee89fb0e9e 0x18242c785cd0b96)) (q (w 0x109c3f484f51122 0x1b8c370865f10fa 0xfac3c1848f0956 0x152c3f5827f0fde) (w 0xcdc109812707ae 0x1ed43ee87e5066a 0xfae327843d0fda 0x79432782f715ed)))) (q (q (q (w 0x1f8c21e87f112da 0x5fc25984da88cb 0x12265238aad0b6e 0x1fac21387e909ea) (w 0x21d447786370a96 0x1fbc25586dd0dbe 0x1e0c2df85c1091e 0xcec09382fb0a6e)) (q (w 0x193c1f582ed08ca 0x10f43f187ed02c2 0x8e43a741618fe2 0x1dac15b88ab0fa6) (w 0x6c418d8a530fb2 0x285425443eb8f2e 0x119650a858e884f 0xe440de46938cbe))) (q (q (w 0x27ec50b43918a4a 0x140427f85cd0b96 0x197c43e86090c0e 0x1f743f286e30dc2) (w 0xfae1f587398f6a 0x84c3f682a1087a 0x1ce4213489d8672 0x84c44e8783091e)) (q (w 0x1fb4150843d0672 0x18dc2c28608913b 0x1b84477887d0e72 0x123c21388fd8dbe) (w 0xa8417682fb0f06 0xbd42468636925b 0x196c4fd869b0d6a 0x17342e581d102d6))))) (q (q (q (q (w 0x181c3e9850109fe 0x21f415b82bd0c12 0x1b7c37087d911de 0x1d3c3cb89ef0636) (w 0x1f743f2810b02a6 0x49c15083210f6a 0x894042815682d7 0x18dc0ea867f0d22)) (q (w 0x17342e589fb0e72 0x1824303850109fe 0x1b7c37088ef10fa 0x5ac3c1848f084e) (w 0xa84496889d01e2 0x1cc04387f102c2 0x1fb43da87dd0fca 0x10f43f183210fe6))) (q (q (w 0x17342e589fa80e7 0x18e1db8062810f 0xbc428084ff0499 0x181c301889105e6) (w 0x170431a89eb0c62 0x1b7c47786dd12c6 0x18c20b0c6e110fa 0x1822126c5c104fe)) (q (w 0x1faa159c5010566 0xebc1c68a730722 0x1f6202dc22500b6 0xe4618d813312f2) (w 0x183c2e08aad0fdd 0x6cc0d486250fe2 0xcec0f282f70fa6 0x2bd21d7c5bf066e)))) (q (q (q (w 0xcec0f286250366 0x13fc2c7460f866e 0xebc31a43db87b6 0xcdc17686df11de) (w 0x183c3f843af884e 0x163c31a86010b7e 0x1b8c36f865f11de 0x4b43a783dd095a)) (q (w 0xbec3e98783047e 0x794109879705ee 0x28cc1d782ed0676 0x11921d7c7ed066e) (w 0x197c2f7862309e6 0x84c09384ab0dc6 0x940e689e4884f 0x1fac17282e70536))) (q (q (w 0x152c52385f5155a 0x1fc412683d70fde 0x1e5c18d87d9084e 0x49c25586df11de) (w 0x1cc1d787ed066a 0x18a2213c7f30fc6 0x1fa43f0853f071a 0x19342f585ed10fe)) (q (w 0x24843f687e70c3e 0x1fa2232c4ab0dba 0x2ab427f818b0912 0x1f640cf85f5010e) (w 0x1f943cb831b1482 0x1fbc2df87b50fba 0x1fac23287f1049a 0x18dc2df85490a96)))))) (q (q (q (q (q (w 0x109c176832f0a6e 0x1b7436f887511de 0xebc09387ed0956 0x9363f987e300e6) (w 0x13cc50c86930dc5 0xc6c3ec85ef0c46 0x109e10981270f2e 0x18044fd82f10c69)) (q (w 0x23bc2c7858d0a02 0x12b437186df0cbe 0x5543c1874f07ba 0x114422a876b1412) (w 0x84c21387f1089a 0x1ed43ee87e5066a 0x193457f4427824e 0x18d42df861f0c9e))) (q (q (w 0x1d044668a18889b 0x109c1768127089a 0x18d40438636889b 0x12b40cf86df11de) (w 0x5543a783dd1482 0x1fc422884550ed6 0x109c176832f089a 0x1ed43ee87e5049a)) (q (w 0x1cc1d781270fda 0x188a126c7f30fc6 0x9fc1eb44278bde 0x6cc21387f108aa) (w 0x291c0ee87ef048e 0x4143ec82e705d2 0x1dac3cb83350636 0x1e0c0a9815105f6)))) (q (q (q (w 0x1fb41d7824d091e 0x1ce03987e30fe6 0x181c3a780871591 0x21f411c82b307b6) (w 0x1b843e9876b0cbe 0x12ac15b82bf0dc6 0x1f9418d83910fb2 0x84c15087b50fba)) (q (w 0x182c3f887970362 0xbe44c9424d8672 0x12ac1c8879684ff 0xbb413f87f111fa) (w 0x1fc2126c2a1049a 0xce410986e507d6 0x9342478a330f06 0x23fa126c2a10fda))) (q (q (w 0x11543b5827f857e 0x936126860b0fe2 0x1a44341817d00b5 0x19643f486ef0d6a) (w 0x161c2e5865b0cfe 0x6942c284f509fe 0xbc430486070fde 0x254c43e81d502c2)) (q (w 0x1b8c37087390f06 0x12ac47e816b0dba 0x1fb43da87dd0fca 0x49c15083210fe6) (w 0x1cc126860b0fe2 0x1fc202dc7f30fc6 0x5ac0bec7970db6 0x1fb402d848f0f06))))) (q (q (q (q (w 0x1fcc3f18073049a 0x16c22a817c80b7 0x1f8c039827f0ed6 0x94053816280b7) (w 0x5ae0e382e880e7 0x20220bec4870901 0xac4405424d8b72 0xe460e482ea8567)) (q (w 0xebe49086eb0871 0x27ea1ebc4551015 0x9321f5c4ff0a02 0x2392126c5bf0b82) (w 0x1136400800d0016 0x82a228c10505d1 0x1c2264465846a 0x104c20485b4889b))) (q (q (w 0x14de03d820e8913 0x151a2c2c1c905d1 0x12f4244458792fa 0x183e115820c8c17) (w 0x182a314c26b0c8d 0x16ec2fe460b8be2 0x1ccc3044659897e 0x1a4646f89668d07)) (q (w 0xb92349c41f09e6 0xe3448c469b84aa 0x193411b894a8db7 0x1136400844c8dcb) (w 0x1bae11f82cf0675 0x115422389911015 0x6760d7819c8ddf 0x26e2399c87d1121)))) (q (q (q (w 0xd4a39cca5d097a 0x15ec30584e7070e 0x22c455f489d897a 0x174c2db48fd91ca) (w 0x61c10548ff84aa 0xbe417b844c925b 0xba405482e492cf 0x1fe43e6879892db)) (q (w 0x1e123e6c921071a 0x1b74256848f020a 0x8410547cd8f9a 0x8643ec8979841a) (w 0xf543a849918426 0x193448a49b5900e 0x27961de85429373 0xee07981b50075))) (q (q (w 0x26ca079c8e908fd 0x186a0dac3dd123a 0x2aec4ec491d9542 0x1c6c2d249cf939e) (w 0x285e2a4858c942b 0x28660b8822b127d 0xf8a38dc71b0b4d 0x104423f43b18762)) (q (w 0x9ac18843e386a6 0xa441754a3383ca 0x29060528166947b 0x10dc1b6c37d06d9) (w 0xfd42de4a538876 0x16d413785bc94af 0xd944744a7387ea 0xf942df843b0c8e))))))) (q (q (q (q (q (q (w 0x2a8625a85ab0b4e 0xa721f1c9fd07c5 0x58c1084aad8322 0x1c4438f4ab982ca) (w 0x2aee38185288e23 0x12c255fc36306a5 0x162a258c9bb13e2 0x187c27985bf0f9e)) (q (w 0x251c42d4ae38c46 0x2bde137864495eb 0x10e257cc23b0131 0x2ad257ec38706fe) (w 0x25642d54aff8c7e 0x8c1b64b018a52 0x15121b6c43b086e 0x2c0e1cc8481077a))) (q (q (w 0x13c2582c1eb0ae5 0xf8a583c0210046 0xf8e21d843706c6 0x120253cca7905cd) (w 0x2c264cb83fb0816 0x3ca4b5c96b0c65 0x3ce1a484971332 0x28424ccc54b0c65)) (q (w 0xb6c2a24b0b8b9e 0x11be321864508de 0x12024cdc6411335 0x194a586c5470ca2) (w 0x2c32587c52d08ea 0x266e4cd864705ba 0xb6c329846b0c8d 0x11bc587899b0a5e)))) (q (q (q (w 0x17a42e785b70b6a 0x15041da854688d7 0x1c403b874a88df 0x1e7c036875480ef) (w 0xd741e3406d80ee 0x266e1e8875480ef 0x1fd2586c3d50b1d 0x24d2444c889122e)) (q (w 0x18640e482db066a 0x16dc1c3851b0366 0xf4457049178bd2 0x11bc3288b0295c3) (w 0x17a4244838706a6 0x4dc3a94b03899e 0x2222588c8150f36 0x16dc58182dd066a))) (q (q (w 0x15f430c851b0366 0xe1c1a9891708de 0x186626785e90912 0x1c242b181c30a89) (w 0xd3c1cc846705aa 0x206216ac269068e 0xd4c16988010626 0xd3e05682d508ce)) (q (w 0xf2403480db0055 0xd7420e86d5119e 0xc643f043c9887a 0x200a1e4c3c90ff6) (w 0x1fe248bc7e90632 0x245c1e487df0632 0x194c0b3857d0332 0xf941c68475073e))))) (q (q (q (q (w 0xc643ef4199815a 0xf263fc86530afa 0x2226444831900b5 0x421f848d0d71) (w 0x201c3fe880d07a2 0x22243dc87f70ffe 0x1b5446f88cf0dba 0x621e835d083a)) (q (w 0xf2400088890ff5 0x2a1c328857d122e 0xdf423183890332 0xfd416a834f06de) (w 0xf9423585a30a42 0x2b430c861d0912 0x62f485b70b6a 0x1c220ccc31b0f59))) (q (q (w 0x13442b1850d04aa 0x11d452f873909ce 0x11ac36b857b084a 0x17a42db85b5015a) (w 0x6c430e40018002 0x1c241a985151296 0x151c47f81c309a2 0x15d436784750a7e)) (q (w 0x2b424480011246 0x62f485b70b6a 0xb562ba855d0a81 0x151c2a08b0f0b69) (w 0x187c13487090386 0x430d84cf13f2 0x17a42db85b5015a 0xd3e4808a468003)))) (q (q (q (w 0xf121c4c3f50b69 0x15f41a743c987a2 0xd3e2f485b70002 0x11bc2a08b0505d1) (w 0x152441b8870884b 0xf442a38541071a 0x60618e8180887f 0x1a3a235c3171021)) (q (w 0x1a3a23ac1bd0cae 0xfc0de805d0cce 0x2c00386ae807f 0x121c44a44e790b2) (w 0x1a2b1c5490abb 0x1c2230cc22d044e 0x1ff232bc22d044e 0x1ae615f86678636))) (q (q (w 0x1c0b281630415 0x1e9c00548718016 0x245e3d380069113 0x222648b88890d41) (w 0x3248bc44d0636 0x113418d89170f4e 0x291e025807e922f 0x2a1e106820b0042)) (q (w 0x26142228a690f41 0x271a534c7b10f46 0x19242618b038ad2 0x121c24787b30c8e) (w 0x1ea43d6825f14d2 0x15fc2bc896d05ca 0x2a1c328864d0afa 0x1e8c3bf874b05d2)))))) (q (q (q (q (q (w 0x19444e34a69837e 0x130c2b48979150f 0x191c3248aa711ca 0x121c247880d0212) (w 0x27224bcc1bf05ca 0x2726106820b0096 0x12b447583af0db9 0x25e41e8880b130a)) (q (w 0x1fe4401880700de 0x1944326857f0af2 0x41c18d81bf1392 0x1ae43c2875105d2) (w 0x5440788a690636 0xce409380eb02aa 0xa8448b82f9037e 0xb3c16982c9057e))) (q (q (w 0xafc480827e81d7 0x3435040eb81d6 0xc6c3d386190016 0xb2415f8227089a) (w 0xafc48180eb059e 0x3c64b689c881d7 0xba213fc00d10e1 0x9fc0df80f181e2)) (q (w 0xc5c48442c98f4e 0x27221d7c8ad059f 0x79448346b9820e 0xf12438c005001a) (w 0x152c49087ab0db6 0x50419487d10d46 0x1dfa36dc3d505de 0x170436d88ad820a)))) (q (q (q (w 0xba40df88888db7 0xf12438c7a710e2 0x3444449099142 0x1a436d48898f4e) (w 0x10542f146db8f3e 0x261632489798c8a 0x1ebc36d8a698f66 0xb940c782590422)) (q (w 0x1eb43d882a1120e 0x8a411588710e96 0x84c0ee81e503ce 0x152c35646db9112) (w 0xdc44b785cb07b2 0x136c302858f0b16 0x21d443e865f09ba 0xca435186a50d4e))) (q (q (w 0xbb4181877f0282 0x1e943ce86270592 0x6443d484f502fe 0x1ec444481bf0416) (w 0xc1448343d98446 0x1a9e08382ea8d4b 0xf643a580790d42 0x6fc105818f041a)) (q (w 0xb221ecc7b31112 0xf643d6893f03d6 0x644142818f0d4a 0x1e9c15086db0416) (w 0x18121ecc889037e 0x1f044b786ad92e6 0x1ec412582590f5e 0x21c64b586048db7))))) (q (q (q (q (w 0x16fc4b785b70f5d 0x1b6c17282ed10e2 0x13d43d587b30a96 0xf543a5496b8f62) (w 0x1a841ae807b116a 0x8241b6804b0f42 0x191c2a481e708e2 0x25ce3d4879f0c8a)) (q (w 0x25cc582c5bf0d59 0xa1c14287af0f82 0x25b4174824b04b2 0x13d44b5830505ca) (w 0x15e41a087a90f5a 0x1944326857d0afe 0x1e6c44481bf07b2 0xae449a82a10f62))) (q (q (w 0x3ac1d782c3058e 0xa7c068881287b3 0x169c0bf835d0496 0x25ce25a84db09b2) (w 0x71c05580070f7d 0x96417282e7037e 0x20744b988211132 0x19342be83411022)) (q (w 0x343df49739032 0x6fc0e38007161f 0x15044ea4b139032 0x27244be81e70b4e) (w 0x1c9443a896312e6 0xba426a84f50c0a 0x20644b687090496 0x2c4c17282591042)))) (q (q (q (w 0x169c279871092e7 0x204425984ef07aa 0x8a458380230ea6 0x84435287118426) (w 0x25cc40d857f1392 0xba416388230542 0x1c2414282890496 0x964410881912da)) (q (w 0xae41618b1305ca 0xf6418b83af126a 0x2bcc4e446a581d6 0xba44b689350afe) (w 0x22d61ae88b493ab 0x22bc3a9881307aa 0x15a425a807b0046 0x191440e87bf0a92))) (q (q (w 0x11ac328857d0096 0x13d4579820b0412 0x1a942df89d51036 0xa2414287091042) (w 0xb944b682e904b2 0x2c4c16388231032 0x24d41d782b90586 0x11ae07583d9062e)) (q (w 0x2064003800b161d 0x15e411589c88d4b 0x25b4174881f115f 0x24d4589830508d6) (w 0xb0c1ec83170d4a 0x11ae07583af0572 0x27241088711120d 0x207c4b9881b0afe)))))))) (q (q (q (q (q (q (q (w 0xa1441085c1115e 0xba412582590512 0xb1c41182a105ca 0xb0c35289351626) (w 0x11ac41283af0572 0x1c461ec831701d6 0x25ce105828505c5 0x24d4589896d0e21)) (q (w 0x3ac1d782b90586 0x21c2388c3d9062e 0x22ba4eac54b09ea 0x17044ea881f020e) (w 0x2bce18b881b1046 0x1ca62db87810e51 0x148425f8af31042 0xbac18b88250542))) (q (q (w 0x20742be86b895e7 0xa1414682eb15e6 0x2082579c3170322 0x27542df85c11422) (w 0xd0440e881b103e 0x19342be857f0af2 0xbb40f28af30416 0x1a9423588250e22)) (q (w 0xf6418b88231626 0xebc15c82c70586 0x3ae07582a1126a 0x15c21ecc5790415) (w 0x11ae2cd859f0776 0x204a388cad10c0d 0x29dc1b54af3888a 0x12cc1c68360961f)))) (q (q (q (w 0x204a1b0c5410a86 0xb9258ac81b06ba 0x6ac1054b1784e2 0x25e45534b198362) (w 0x136a4bcc3050ac2 0xc145554b1b90ea 0x26a64d485e2963b 0x73c1de85790add)) (q (w 0x2c7e45e86470c8a 0x159c50cc5791431 0x6fc4d082e89643 0x2c5e1348b169647) (w 0x2c960d881ab0411 0x20b24d4c9a90bc1 0x163a593c3d307ba 0x22fc1b64ac19582))) (q (q (w 0x27bc4cd84ae917f 0x2ca610c8ac89337 0x2cae3c1813f0ed5 0x2492596c3410b6d) (w 0xf745074b2f87a6 0xea599c1491663 0xae21c802b08b6 0xe8201dc6fd0db9)) (q (w 0x2c0237ec48513fa 0x16aa580c95312c6 0xe341f285290e3a 0x12b4243848108fe) (w 0x1c7625a8b010dba 0x2c062fd818f053d 0x2cd616582d1000d 0x13ba59bc3d3095d))))) (q (q (q (q (w 0xc644c94b398af6 0xb4416582c1089a 0x25a412f82e69327 0x15d42bb84be9677) (w 0xf5403888e6967b 0x12d4401407186ba 0xf1c1b9858e91cf 0x19ac33789210e2a)) (q (w 0xc61ea8031011a 0x15ba1b9c2f7066d 0x19140e4866b877a 0x2cfe58b866f8c8e) (w 0x1eec19d4b4184e6 0x1db407587bb866e 0x3ac19d83ae9687 0x89c1b98888968b))) (q (q (w 0x1d9c0758b45045a 0x2d0a5a2c3af1206 0x7bc1d78b450636 0xd745974b439206) (w 0x239418d86a0968b 0x19f62be867c968f 0x1e8a5a4c1c90a8d 0x2b41734b4b8cce)) (q (w 0x201a5a6c107090a 0xc6c3fc41998332 0x25bc3884b4f8f3e 0x1dfc3d78455027e) (w 0x41c4b44b518f62 0x2d5619c83ae96a7 0xcec25f81c91631 0x16ec2dc83410be2)))) (q (q (q (w 0x20242df88b107f2 0x1b7c4778acf0c6a 0x1448184550956 0xbdc48b82ed0012) (w 0x123c5a1812905f2 0xc6c3c282fd101a 0x2d5e1d78b5505f6 0x1ca25acc2d10675)) (q (w 0x2d6e00480051162 0xc6c4058b570ff9 0xbe417b891716b2 0x1eaa5abc3af16aa) (w 0x15f40cc87a913aa 0x1e825aec5790afe 0x21f42fb86070896 0x18cc3d4873d09d2))) (q (q (w 0x11ac0cc854b13aa 0x2c640e487ab067e 0x1ecc3d7896f16ba 0x6ac3cc87b10552) (w 0x12cc2924b5d836e 0x1cdc2f8895309d2 0x152c4ea86330f52 0x17c41fc85b893ab)) (q (w 0x30c225868296bf 0x13d42f983e50f42 0x12fc3d48b5b0b76 0x6644ea85bf16be) (w 0x6ec0e487ab08d6 0x1ec415487b31632 0x22c40db81ab0f32 0x245c5ac8b5716ba)))))) (q (q (q (q (q (w 0xebc17c82fd05ee 0x240c5a18b5505da 0x2d6a341c009000a 0x2d74341864d0682) (w 0xbf41768b431206 0xbe417b891716b2 0xcec5ab83af16aa 0x152c3d54683875e)) (q (w 0x1914335864693ab 0xb9a5aac2730cd7 0x94c17b8b57820e 0x1a0c113822d122e) (w 0x1eea129c903075e 0xc6c1d7890303de 0x1ff422a8ac88d07 0x2c5c0e488050a96))) (q (q (w 0x84c165880b1686 0x8d40cc82330ea2 0x20325adc903075e 0x1d440978b5b167e) (w 0x2d0c4818233046a 0x1a0c13981770636 0xbdc19c83af05ee 0x15e42cd4683875e)) (q (w 0x18242a483eb100e 0x1b84477887d0c6e 0x12ac2e585cd0dbe 0x1fdc22a848f0e22) (w 0x11aa1f5c7ff0f72 0x2cfe1ec85790392 0x4a440583eb0ff9 0x259c3c28b59036e)))) (q (q (q (w 0xa8419c82ed05f6 0xc6c1d78b431206 0xebc48181ef0f76 0xbf419c43eb8636) (w 0xc6c1d783eb101a 0x89c116891687d7 0xebc481868307d6 0xbdc5a0833687d7)) (q (w 0x1eee23885ba8d07 0x2d6e22a81491591 0x1eac2a58b5f8f46 0x8cc3a582131686) (w 0x8d434187b30332 0xbdc19b82cb0f62 0x240c113822d122e 0xb925b0c3eb075e))) (q (q (w 0xcdc1348b611152 0x245c17b83eb03de 0xebc4818227045a 0x2c1c0c9820e96c3) (w 0x14de0c2853696c7 0x6fc0e381651112 0x1ec03c816296cb 0x2d965b2820d0416)) (q (w 0x1eac2bd88a91259 0x123c59881b50f52 0x1e8c09d81ef08aa 0x1ec43d982a105da) (w 0x1ec03c86a08277 0x1ca416d8b25036b 0x1d2c5b2864d0682 0x2d7459f81990276))))) (q (q (q (q (w 0x1dfc5ac81ab036e 0xbec17e82f71112 0xce419d82ed05f2 0xebc12983eb16c2) (w 0xba209dc9031686 0x24402f80450622 0x5cc03c8209035a 0x822022c22f02e2)) (q (w 0x8bc0c2809180f6 0x1a8419d804484a7 0x83a022c253045e 0x1944454c01f004a) (w 0x6e41dd87b69663 0x60c311859b0c3a 0x194432782c50a22 0x2d0e0f188888f6f))) (q (q (w 0x1ede2cb87b707b2 0xa7414c8b311481 0x8ac4444b318c9e 0x23a43244b5d8462) (w 0x5c40bb82c896c3 0x2d9e0f581e70afa 0xb9417581e50d71 0xe1c29546b984b2)) (q (w 0x188a5b4c61d0c3e 0x179420983490a56 0xeac1bb4b6b96d2 0x16240ea81a304c6) (w 0x68e2c586330c62 0x29b2131c4db0f51 0x1cdc31a8487094a 0xfd43d785a912c6)))) (q (q (q (w 0x2ea1bbc3e50f56 0x3dc07c840f02a2 0x2b41bb86a10036 0x17ec068829b053a) (w 0xdde3b3843d0f42 0x103e3d08445111d 0x9bc50681f70531 0xc841d7893516ba)) (q (w 0x1441734b6d8c9e 0x2dbe1378275141a 0x12b25b8c1911209 0x13d42c54b7387a2) (w 0x2dde183845096eb 0x23a25bcc2fd0669 0x292c4c74b7b8f4e 0x127c0ab498f8ab2))) (q (q (w 0xce419a80eb1497 0x15e437b89350c92 0x8ec49a4b7d870a 0x159c1f08b7d0456) (w 0x2df41828b6096fb 0x19125b0c7a70ace 0x25a25bec5dd0602 0x15e430e8b1709fa)) (q (w 0x23a25bfc59f0c9a 0x17743d38b7f0a1e 0x2dfe5be85591552 0x17bc5c0c2cb075d) (w 0x164c1dc861b0c4a 0x296c5254b838f4e 0x1184189879b066e 0x17bc3cc8b810c4a))))))) (q (q (q (q (q (w 0x2e0252dc5dd0f4e 0x177452d861d154a 0x2e0c5bf85910b2a 0x2aa41808b7d077a) (w 0xb141d745918bba 0x2a963118a5b85a2 0xeba5bfcb5d1205 0xb445bc4b818bde)) (q (w 0x1d9a5c0cb811707 0x2dfc5c04897912e 0x296c30e4b7f8bde 0x1edc2cf4a5b8a22) (w 0x8c40c186530b36 0x144416789350af2 0x2de2167c32116fe 0x185c167879b0482))) (q (q (w 0x2dfc5528b7f14b6 0xb3e2c888890a22 0x191a2c8c2c5084d 0x2c7c4bd461791d2) (w 0xb941738051039e 0x240a3dbc6450ab2 0x25ee12782691236 0x55c52dc3e111d1)) (q (w 0x165c552c3390226 0x1e9c4bd82e70f6e 0x165e18086450c8e 0x1ea22ddc5bb0f5d) (w 0x11b44f186890f82 0x12ac36e89530a4a 0x1eac243844b0296 0xb9417381bb0f46)))) (q (q (q (w 0x24d41d78579049e 0x15242ac85970f36 0x1e8418086470c8a 0x165e3b382cf0f62) (w 0x17ec5bfc46d0ca5 0x8d45524b81875e 0x73c58f8b810f6e 0x1e9c17282e700a2)) (q (w 0xc0432285590c8e 0x41423f45978b2e 0x285650a84d88f6f 0x2a12552c2ef1159) (w 0x16f25c0c38706fa 0x2e1625e85f11456 0x12f42bd8a2b0a8d 0xdac25283e2970f))) (q (q (w 0x1e6c1e8889687c7 0x106419a87a301ee 0xd4c44e83f10b6a 0x12f42f887a70732) (w 0x1eb43d0879f06aa 0x280428481b70366 0xd9c00e80271112 0x22c40e1879906d2)) (q (w 0x15ec12a825905b6 0x106602a84bd0be2 0x225e1b483f70d41 0x1b241b383f90d41) (w 0x15420c85bd0f02 0x106625e85f10f4e 0x22761fc839f0d41 0x1e8c3cd8217087d))))) (q (q (q (w 0x6a40c38797066a 0x18f43d688890356 0x1b9c13785590ac2 0x29dc44e85b50b7a) (w 0x17c43d3834906ce 0x10642a0879f06aa 0xf8a10bc4bd0af6 0xf8e00280a9014a)) (q (w 0x28040b882d50a3d 0xf8c35083690a62 0xfc42da85d90baa 0xd4c3c08541073e) (w 0x15ec20c846f042e 0x85e2f884bd0f4e 0x12f42f88b870f01 0xf8c54086e687c7))) (q (q (w 0x17c43d38369112e 0xf8e10b8a5f097a 0x16d42ec85d50a61 0xfc62f8834d07e2) (w 0x1aec22084490d09 0x248446f83c3083a 0x1d2c1ea85890e16 0x1b9c0d983e50126)) (q (w 0xeec2af87ad0a3e 0xd4c1d186cf0782 0x13cc583801d07e2 0x1e9c3d08a0106d6) (w 0x17c429087a50f3a 0x15243d8879f06aa 0x85c2a38a5f03c6 0x1e1c4bd0af6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,75264635376624203493818550),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1139544862318100653),(21,338962115717352401848830562615069030596743),(24,279798327856874156190974746638),(29,1589830049271136298),(31,2804112288978852511757),(32,8707921672962986819739),(34,5111622834951455229097265597653022),(45,1135039060446134318),(49,914325292021031050),(50,4219246330294658328979492876402824),(53,12322888955985366491143),(54,9664061455),(56,279805581965369832402776670225),(57,116009685147786),(58,247603725590029681966163705866),(59,12322888959833724805134),(67,20771641895413477735266988153133924386),(68,8966185102140568354862),(72,6494042137350181625991),(76,106115221553325),(79,121508115734677),(93,116560246309013),(98,12618090908207934595091),(113,37783211944479808718897181),(117,1515673),(120,1071960077219782826),(121,9335079444072160002202),(138,529896368500471543287483908110),(154,79169199546399),(157,1491104),(173,10846928735012546469894),(175,1378131176279400466),(176,480499473734255572127530993747382554083357),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,103365838323851),(182,92918531571846),(183,95117554827398),(190,122059347935325),(192,98417968562207),(198,1139547611231781084),(203,5050929129748240939434526299832494),(204,16107618416),(205,1035923583082487942),(206,1049465169229701254),(209,34714767393885933500583382057903757640672481845282),(218,788210208870621214),(222,1342097980676988938),(231,1053937981860438154),(266,13577348635934796931113),(267,74962366992199751323672606),(269,123616834470152191827386402),(294,609129974649353415573587796022),(297,788223404620783751),(303,1089971177462849682),(305,13208904641871515795486),(319,71939498793112749145948328),(337,1116976274834137143),(338,106114818744474),(339,8855234388183685062800),(345,9150404751430072582169),(356,71938023053586852381786142),(358,37783212016548400826384464),(359,1139547611097038878),(362,1085496717980573866),(399,1783460640435060766),(414,819738705199775883),(415,16242262243),(416,16040878255),(417,1080992019110232241),(418,14794739153262386675778),(423,9187577560622870315190),(432,39549320105150911104733245580687851534),(438,74357424408490929508499599),(441,106115221594272),(443,19275705114691171118746975573286817337416349892632),(444,37782916796574629366071325),(450,1085498367919333552),(452,1108019665061036247),(456,129204563075226),(458,247613398177322352499382304778),(459,13282196222757367775272),(471,1573046),(472,114912589840528),(476,125359158403281),(481,614091710400100368890908434462),(484,12322934001327489499150),(491,9150404769024406110233),(492,1085464278964977830),(493,13577348635934058946608),(497,5030639291597622226457921523367966),(500,1121531562716233845),(501,12215123999),(503,1107986124989735047),(519,529874911100267618438054412318),(523,80273610948686),(530,76171182144862937689702554),(531,1121523865061097655),(545,106115221553213),(550,819754099772031030),(552,12617859229),(555,1135041812513890484),(556,1026940026482163865),(560,1121521666105114777),(562,8892402606353935581350),(565,76171219038350535755694252),(567,1071985919098724522),(570,163421989456102916485516705798),(580,1108019114164297941),(586,307039356319737415769300418588),(590,125359158263965),(600,2535581007247682056356713288040480),(603,9187550532427431993513),(604,869296444452053116),(605,9187573042176412975271),(607,15705358563),(608,135804988711127),(609,136355885244595),(611,136355885326525),(627,8929034874177625145458),(637,20106703344301110340738612848971055138),(638,1053937981860438171),(641,8633945522390900760714),(651,623997044508990752148120076468),(652,1117024664621465768),(653,1080992019110232232),(654,1117020816129196200),(655,1117024664621220008),(661,8855486620552901755047),(667,8781442908838773792903),(683,29319845686895725909377038),(686,139104060186717),(689,139101173817437),(693,1135039063399416012),(694,1135039063399415980),(695,1080994218401956012),(696,1135037413930401964),(697,1135039063399170220),(706,129205234163866),(707,8929296117594790117546),(712,1121523865061089449),(715,5132053817309384619113814988881950),(733,9003029036946714148894),(752,1135043461982863540),(753,1117027414004367540),(754,1135041812513849524),(755,1135043461982617780),(773,1094503917571219669),(775,8892402596458196713614),(779,1139544861445783740),(780,8412584591307564245127),(788,1139544860908757171),(796,36574175471427834488602680),(810,2028448957264014187361744988487686),(811,68915892971992665942253714),(812,5030649197838130351659170347270322),(813,15089887040847405711394),(814,37783396497491139636985912),(815,3481969),(816,1715986363503575072),(817,3547423),(818,1860050425496748114),(819,12214599711),(820,3350797),(821,9335151511563211866284),(822,3481873),(823,76473561182700541968744619),(824,3547409),(826,3547417),(827,3547421),(830,129204361674894),(831,14499591230488700059682),(832,14647165183078376472610),(833,76473413397074921515221152),(835,2941263),(836,133606636503223),(838,37783211944479808718872593),(840,1544801199621603384),(841,70424393500982588605923350),(845,133603280724138),(847,14942313105852063088706),(848,80273610948638),(850,864790096045736000),(851,11946770579),(852,3547457),(853,1035908187906162790),(854,36574286205938771480215602),(855,1089951383434608754),(856,1080944184179867760),(857,702641815480746012),(858,15052993570294320398402),(859,1116972981198831736),(860,8966189577151215673514),(862,1053922586415644778),(863,1107986124788383891),(864,73148793799839022436278411),(865,1612380482799722594),(868,1058471270986375368),(869,3514703),(872,1711502556964552764),(873,9076622340315030012054),(875,133606435250398),(876,626472017708697830293858042057),(877,5111781309108619257439356522528798),(882,9113777059233216716945),(883,623996742277540349892034724050),(885,869287647553724561),(886,11252964273515818975266),(887,9113511280876987007001),(888,1107986675685277831),(890,9187586568370605531319),(891,16980091054),(893,13318999609771288756258),(894,1053964372689502346),(895,3416427),(897,3481963),(899,299616552525258935523852427281),(900,8412526043962317013138),(902,3121521),(904,36574286124867380446691360),(905,9076834028190153687187),(908,71938539616460808813101120),(909,1616856045618741298),(910,36889200658868929432104260688543039520),(913,128657021845651),(916,76171477328801312108126386),(917,1044962120432017583),(921,15532703509397612847192),(922,36574286084332234618626073),(924,623995230898882388571541045450),(925,1085473625686343849),(930,133605092835482),(934,1108019114164330709),(948,684627416971264024),(960,1108019114164265138),(970,135256105345246),(987,122060556353693),(989,9003105606939358675099),(991,864771402066083904),(992,1089999759597133854),(993,963869287847886934),(994,80273610948704),(996,125903880405126),(997,20106865608529699711243525526577840162),(998,4117779806566076607459811144237073),(999,1661896989761962044),(1000,37783212016548399215509552),(1001,810743601982406702),(1003,1135006073687965820),(1005,1117027414004408500),(1051,1508768004824498224),(1080,37783396497499936803749944),(1081,8929224051753341321418),(1082,3383655),(1083,1117019159009239136),(1084,1117024659184681049),(1085,783720353071489158),(1086,3449209),(1087,136905775415523),(1088,3088753),(1089,1697919188905623600),(1090,1094503914685259949),(1091,8781690611216795689130),(1092,98967590600734),(1093,3088737),(1094,36573843403003012200005657),(1095,36574286124865180886564896),(1096,13872496542763753201752),(1097,135804988711095),(1098,139104060408001),(1099,73450766905740707893428254),(1100,133605831098551),(1101,3481959),(1102,8966176081747375079454),(1103,1026940026280878283),(1104,3023183),(1105,1108019111345447062),(1106,9076626847213594812551),(1107,133603280740522),(1108,1071953480082710663),(1109,12987016787981636935697),(1110,10402119708),(1111,8892118868581959295122),(1112,133602676392070),(1113,1540347076943732758),(1114,279807093713012229090033926223),(1115,36574175493949131160223792),(1116,309521583996834513706558095408),(1117,71939794188715908004135051),(1118,139104596893867),(1119,609133602644441515401801752711),(1120,74357719601440902302064815),(1121,29319845722928921511723030),(1122,3121505),(1123,130857387671767),(1124,963850593868234838),(1125,3121523),(1126,3514721),(1127,3481935),(1128,1085473625417785504),(1129,1134987379708313724),(1130,2028448957264014187371642338213922),(1131,1094496769738989766),(1132,968375087236792470),(1133,3449175),(1134,2089306092920087586909012038434833),(1135,3383639),(1136,3088727),(1137,36574286084332233813327894),(1138,819735405792378934),(1139,8486321992267675230262),(1140,139103523545288),(1141,1117010367546597430),(1142,9187564044322335940742),(1143,3416445),(1144,9187550532427432263849),(1145,7896075762191498395694),(1146,74356022203704008348475417),(1147,9298028306845622304814),(1148,7932924206094562181166),(1149,16980418748),(1150,74357904041833097692495926),(1151,1121531563454775477),(1152,1490991),(1153,1491118),(1154,1004406082742042763),(1155,71938023076108698809376902),(1156,1661872248267030542),(1157,12617859211),(1158,106115221569709),(1159,139101174382746),(1160,12617924747),(1161,770195809622556718),(1162,1071985915743035558),(1163,100067639132328),(1164,1071986469458493615),(1165,1085473625686343855),(1166,623997044508990752148858577112),(1167,9335169527061367455961),(1168,3383631),(1169,135256105378014),(1170,29319698112943135964528654),(1171,1504246260704722958),(1172,2744607),(1173,31435871735624143372337174),(1174,8781690607368437842089),(1175,64680778336666088837922830),(1176,133602945056918),(1177,8781690611216728539278),(1178,1573038),(1179,13208413754460270542886),(1180,614090803520588094463159877662),(1181,783706608773414958),(1182,135256239546578),(1183,614091106047893552814687125672),(1184,8781519474430888452238),(1185,103366375415978),(1186,106115154485418),(1187,136905708314808),(1188,1107986675685073043),(1189,1085498366644265136),(1190,9076626847213796335785),(1191,1715924790516842528),(1192,3121511),(1193,3383659),(1194,309521584070648513799190675530),(1195,1116994424628682904),(1196,122056126128203),(1197,3449203),(1198,88521089155216),(1199,6494024117452704669832),(1200,34156139382775536759210026),(1201,3383667),(1202,3039601),(1203,869298644146520118),(1204,12416622746),(1205,343045836914227490310899186801359693742110),(1206,12617859219),(1207,1135043453391888414),(1208,3416435),(1209,589316285039482461196305907866),(1210,1860050425496748082),(1211,1612380482732572742),(1212,9335169527061300019373),(1213,1085473625686319283),(1214,16242229475),(1215,14020088509751603503133),(1216,1071985919098314891),(1217,1071985919098216587),(1218,9335169527061367193780),(1219,13872496541113814548536),(1220,1666466560019808306),(1221,36574286156395326617550880),(1222,13577312602189237452817),(1223,1139543212648267957),(1224,589314471097134509616406077457),(1225,1121502422503899308),(1226,15975173134797358104608),(1227,122059885199499),(1228,14020088509751939129404),(1229,12987156408366782939168),(1230,139102986403957),(1231,122060556353683),(1232,1071960626908471438),(1233,139104060145781),(1234,1103514963975757970),(1235,869298094457880745),(1236,9150688575525389566132),(1237,1612416766616289350),(1238,8781690634857772007529),(1239,139104597278913),(1240,71939646493174924548374592),(1241,14020088508102268911676),(1242,8855256889683039871030),(1243,9150449786876590481433),(1244,1112518312389370022),(1245,13577366650333239574576),(1246,3449191),(1247,9076798001593969860743),(1248,1026942225639637192),(1249,614091106047893552814687387848),(1250,12618009843415447429145),(1251,1053964373361049804),(1252,8781442908838840983698),(1253,9150449853405299318936),(1254,1697914241036337190),(1255,41875732796355807458372374233542721736),(1256,13872496542762007986201),(1257,6789194545579405934697),(1258,1053911039865626654),(1259,74357940890290749482926144),(1260,616568497505117774933978185928),(1261,1035929630799093894),(1262,1121502422705299616),(1263,106115020226720),(1264,130857387671735),(1265,132506655113399),(1266,8781708646507972477098),(1267,133602945089690),(1268,106114483306650),(1269,114852565094406983399596124),(1270,119311374540934),(1271,12987016787981636993041),(1272,3023201),(1273,1094496769738989718),(1274,9297942706013082640430),(1275,9076892583234264277146),(1276,1121531563521802409),(1277,20771479616325677961960456857401491490),(1278,122059885224090),(1279,72542670448848202592682128),(1280,74357719601440902302318792),(1281,170159296362377242199287870806293202927650),(1282,13356005721448725102666),(1283,29319698144468883111936022),(1284,869298094524833945),(1285,1121530463204991160),(1286,16443154602),(1287,299615645461932312132019552281),(1288,1108019665061036215),(1289,13577312604388663763017),(1290,35063091988392191936053318),(1291,1657454962584191024),(1292,74962293209726508034547885),(1293,3514711),(1294,1071985919098437771),(1295,1589814654229102662),(1296,29319698112943136233275424),(1297,11409768509),(1298,13577312604388730871887),(1299,1094503914349478027),(1300,74357830308926942323482790),(1301,1094503914081181830),(1302,132504104575136),(1303,1139544861915447469),(1304,106115221397657),(1305,9298023808193931911324),(1306,13208413754460270772294),(1307,74357424408491479600349384),(1308,9076667379610442604710),(1309,1117010367009726510),(1310,824252201505603735),(1311,9076798002144061571207),(1312,98416425255046),(1313,309519165923820841466545766479),(1314,74357424237336549335089320),(1315,85221816000646),(1316,13208337187768711700559),(1317,1139532212565377168),(1318,9335169527061703000269),(1319,869298094457725081),(1320,74357719601440902302064809),(1321,74357424408490929508499590),(1322,74357129229057799958421639),(1323,1108019114164281522),(1324,103365502804107),(1325,9335137994166387744913),(1326,8966189606292300816586),(1327,1094504467595583690),(1328,9335160520411197120690),(1329,9076838516946374041750),(1330,37783211944482009621430304),(1331,16510730455),(1332,74962330103191562487824414),(1333,135255702692062),(1334,129207516233867),(1335,129207381934219),(1336,534854176828931903333271257224),(1337,1108019114164281525),(1338,1860035030454779926),(1339,9076870067985174831270),(1340,9335106441478050889866),(1341,139101174317210),(1342,12617924765),(1343,129205234016395),(1345,12618036865563303206934),(1346,1094503917638443206),(1347,1076488968567668940),(1348,129205569691802),(1349,13577366650333038239821),(1350,8634076146573316931722),(1351,133603012305062),(1352,12987070831176628568093),(1353,1121502422705299632),(1354,1589839395187032124),(1355,37782916796570231319560221),(1356,1585386372356243488),(1357,136904970133726),(1358,1121521666105204940),(1359,1121502421899804825),(1360,33800046742420480658598237227875607854711137165362),(1361,9187586561773535764633),(1362,698126666081738782),(1363,139103993299117),(1364,139104932823221),(1365,1089974476131958954),(1366,9076838516946374090902),(1367,133056947904739),(1368,9187586568370605449397),(1369,100617461932186),(1370,1135041812513849533),(1371,1121523315305275561),(1372,8781438389294415822982),(1373,1914088672081821738),(1374,4990054664140174064479704779677742),(1375,8523422700980582056135),(1376,34155991763780352531103776),(1377,130307027779789),(1378,12987016787981905403921),(1379,134702322565274),(1380,34156139337730741036646417),(1381,34156139337732942207516704),(1382,7121271971550816567440),(1383,14020088512500852293692),(1384,1697910392007360544),(1385,1026942225639629000),(1386,74357904023837396048470163),(1387,609133602681357529796044054707),(1388,1108019113090236533),(1389,1108019665061036245),(1390,136354006221005),(1391,133602072543379),(1392,34156139369260888915304480),(1393,5050929123097377566679299564994608),(1394,1080994218402029740),(1395,1589832797848731696),(1396,34155991763778151360233489),(1397,1107986675685179443),(1398,5132066198221267018520004889264174),(1399,1089988771796639923),(1400,9187586561773535764649),(1401,7896071221203106996288),(1402,135255299653752),(1403,1139540460714762419),(1404,132504104665261),(1405,106115490054193),(1406,9076847545038497456278),(1407,1103514964445528253),(1408,7932924208295196147847),(1409,76473302901280606988681389),(1410,74051171081433012991623218),(1411,9076870067985174356103),(1412,73148203404935173378293899),(1413,9335174032860487893175),(1414,13577312602188029493265),(1415,609138438938087858916962910342),(1416,105562780467233),(1417,7084360468456138932288),(1418,8486466149785069477952),(1419,12416622762),(1420,1071958427885191337),(1421,1860043827621675046),(1422,9335142472474495918250),(1423,76473561178222231981219978),(1424,76473708761179824573505709),(1425,1071952930192703630),(1426,833262149740863630),(1427,131947905556497),(1428,34156139337730740969537553),(1429,6420169582762187407393),(1430,9076897096180881047727),(1431,29319698108434585984573454),(1432,67404403669590202182320266),(1433,36574175471427282584936465),(1434,9187505475537685807239),(1435,12986944725439192760337),(1436,9076856557736384053414),(1437,8929070910122409279634),(1438,16175194339),(1439,76171219011297048329027750),(1440,76473413374559122804301996),(1441,1067452079210299422),(1442,255044967790932804960025452558),(1443,100065357152390),(1444,1071985919098699951),(1445,1491040),(1446,122059348213907),(1447,1491022),(1448,5111781311525474403186864887676953),(1449,12416622739),(1450,76473413581726355199271084),(1451,12617924755),(1452,1121502421899878560),(1453,36574175493945280184918033),(1454,1085466478122491934),(1455,36574175493918340942077969),(1456,1139543210903052318),(1457,74357719596934550540116103),(1458,71937727887666722817318942),(1459,1067482316048539678),(1460,616568497505117774933977923751),(1461,41875732796355807458372374231394975911),(1462,74055598786443448806809630),(1463,16443154571),(1464,8523400168137091833995),(1465,12987016787981905813536),(1466,13577348635934797389872),(1467,16979935389),(1468,139101174431920),(1469,139103053611038),(1470,139104932954293),(1471,135255903936667),(1472,1094503917571219657),(1473,1139547607875846313),(1474,8966176092742961422470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c3a2805107c5 0x12f42bd82170a8e 0x85c0e685468787 0x120a1f1c4bd0af6) (w 0x16f437380a90c76 0x1cd2054c3f90b6a 0x2a435043f18896 0xf0c1a4836707c6)) (q (w 0x17c43d3821714be 0x23c444440a9897a 0x227452f854703c6 0x12f42bd837d06ce) (w 0x2d0a10bc0a90ba6 0x28042378a5f0a1a 0x225c10b83530d92 0x12f42f8857b0f4e))) (q (q (w 0x85e05485d30ba2 0x143427480291709 0x15ec52f81e31112 0xe6405484bd0be2) (w 0x15ec3d3835308de 0x12f405485d30ba2 0xf0c1b388b08787 0x12f42f882170b7a)) (q (w 0x16dc12c834e842f 0x2a425e85f1042e 0x7142bd8a1c842f 0x12dc44484bd042e) (w 0x12f42bd80a904a2 0x65c5b38888838b 0xd4c1be850b11e2 0x174c515854108de)))) (q (q (q (w 0x17c42bd87a70ba2 0x2a410b8003097a 0x15ec0e28001038a 0x151a000c0a9097a) (w 0x85c001857b113a 0x17c425e80010b7a 0xd4a000c217039a 0x1ce2054c55b0a0e)) (q (w 0x175c054851f068e 0x7162f888fe832f 0x17c410bc2550b6d 0xd3c2ec8196869f) (w 0x78c29a8889038a 0x17c427881af0f4e 0x454284bd0af6 0x297423d82e6832f))) (q (q (w 0x17643738275032e 0xd3c13785d70f4e 0x12f42bd85f1038a 0x7165b0859c832f) (w 0x6bc0cb81c31111 0x12f42bd85f109e2 0x85a0cbc001150a 0x6bc2b088890bae)) (q (w 0x454285f109e2 0x15ec25e81970a82 0x2d9c12c8902842f 0x147c1a485e70b6e) (w 0x2a142f884f1035e 0x11bc2b981770002 0x12f40cb8541042e 0x174456d42178af6))))) (q (q (q (q (w 0x1e9c10b850b06a6 0x11bc2f88001150a 0x85e25e857b032e 0x2a444485d915b5) (w 0x6bc3d3821705aa 0x454285f109e2 0x15ec25e81970a82 0x111431187b08003)) (q (w 0xb0404c40a9887a 0x85e07580f4832f 0xb56405844b0ed9 0x2bd21a7c2c1084d) (w 0x1dd21e1c845088a 0x213a1f1c4450896 0xf8e1f1877b088e 0x106641a84550ee5))) (q (q (w 0x10763d184550ecd 0x10fe11682bd0675 0x2102220c54b0fa1 0x1a8220cc3e30832) (w 0x232c319444981a6 0x14c622a87a288f7 0x156e219837f146d 0x16f22e8c95109b5)) (q (w 0xc3c19a45d5897e 0xf7456045d9844e 0x1eb410982330e96 0x82a342c91b066a) (w 0x60c44446bb809a 0x1b3e2be86528d93 0x17bc2fd8af31045 0x1ec422287a08e6b)))) (q (q (q (w 0x2a4239cc5ef0bf6 0x5443a5877f07ba 0x1e823bdc12702aa 0x2a414e883581a2) (w 0xc2444481b30352 0xafc19b833b061a 0x72c45d48978e72 0x1aee35d820e8397)) (q (w 0x2276120823b1111 0x22ee16882cb1111 0x232e0d981af041d 0x295a478c51108d5) (w 0x6fc4b948ff8be6 0xcd415e82b704fe 0x25ce1ae8a0692a3 0x287621e86230831))) (q (q (w 0xb9c17481c71481 0x28de243847e9457 0x295e16982fb066d 0x4d43a5814d0f45) (w 0x5360e48a0c826b 0x9e252ec3d30ff1 0x177c1a94a5f8b7e 0x21fe266887e8bbf)) (q (w 0x1302449c4cd1125 0x105457f44c1899a 0x18e02480629503 0x235a295c4cf0a55) (w 0x15f448c48d7894a 0x2a1609a8b109233 0x295a375c1550dd5 0x17ec56a4a5782a2)))))) (q (q (q (q (q (w 0x29ce2f98a729523 0x1c22560c5f51615 0x74c01f4709801a 0x74e2bf892c807f) (w 0x2c8237ac5ef0de9 0x1934596492d82f2 0x2b6e06a8b0095ab 0x25e2360c4cd0d81)) (q (w 0x15f40e5497982ee 0x1b9e49e86e68397 0x3ca23ac15d08e9 0x5dc34140f386a2) (w 0x1a0e4a38b6886a3 0x2a1a45fc01f117d 0x5c4478493d8afa 0x27ee26589fa91e3))) (q (q (w 0x13ea043c4cb010d 0x17e455e44c98992 0xae2f6802a8997 0x20604080030105) (w 0x20e06d800501b9 0x25ea06dc1791431 0x17ec45f40dd84d6 0x22fe11a8aec89f7)) (q (w 0x2a82265c1c90995 0x78c2b7497b894a 0x200c54187f89433 0x255c04c4a838afe) (w 0x1e042f385b6950f 0x1e0600f8a548bcf 0x26d2499c57f1265 0x1f7a4dac233046a)))) (q (q (q (w 0x15e43a787e307a6 0x2a8646684aa94ab 0x9fc55ec2b70669 0xaf415b827e95db) (w 0x2bfe1a3857095e7 0x1f4a1f6c3ed0ca9 0x166a580c2bd056e 0x1672585c4cf09a2)) (q (w 0x12bc3d14b11811e 0x2cb6047807e9643 0x7ac0ef888701b5 0x60c49f40db8af2) (w 0x1472443c5790322 0xd743cf4aff95fe 0x2d8607187a29687 0x26ca5b4cb2f0ea5))) (q (q (w 0x6443414b8591de 0x10a406c4b878bde 0x266c593875c9713 0x29dc28f499b895e) (w 0x2ccc3d14a7789d2 0x92c4d185a69717 0x24961e889249347 0x13d4348c6910841)) (q (w 0xf444b94b8d86ba 0x2e461e887a2971f 0xad633f86970569 0x1e7a34bc01f01b1) (w 0x2e563d18b9387a2 0x218e43184f510dd 0x56a5cbc5c10d19 0xcac322415b8d16))))) (q (q (q (q (w 0xe5e37d83968d17 0x208a37dcb01066d 0xf544144b99884e 0x13d43d848298eb2) (w 0x2ab62fc8aac9737 0xd541ae872b0f51 0x13d430e87b0973b 0x11bc2b94b9f89e6)) (q (w 0x3455c4ba18a82 0x89c11686190016 0x2c00686aa9747 0x186611682270c32) (w 0x2e96429881b056e 0x1c005800d0d6d 0xadc1608ba790b6 0x20925d4c1b1044e))) (q (q (w 0x2c3c2784bab9376 0xefe1df8066961f 0x20fe41f85c11085 0xb225d6c4730a7d) (w 0x8d415b832d057a 0xb6c14b4baf8af2 0xbdc13f818307b2 0x2c2c5d7891b0132)) (q (w 0xde25d8c579046a 0x1d9c2ce84550a92 0x2d2c03f8155011e 0xbb45d88127000a) (w 0x83c17d877f0f66 0x2cfc28887b10d76 0xbdc04c827f16f2 0x15e411a8b0b1236)))) (q (q (q (w 0x172c2e68a029767 0x18d431b8359071e 0x248447783c7078a 0xf4c25686dd0dbe) (w 0x1e7c5a585cb891e 0x1ea45d98b650e96 0x144428487ab0f62 0x83c59f81c900d2)) (q (w 0x1e943c9879d07b2 0x1ecc1768bb1024e 0x67c17d877f16f2 0x246c17b809904fe) (w 0x17362bc82351616 0x15241e58a971695 0x17340d7859b0b3e 0xbec13f87b30efe))) (q (q (w 0x2645bc82ed05ee 0x15e411a8b0b1236 0x3c22e6cbb1024e 0x2d4c1644a038392) (w 0x25b40df846b036e 0x2a5e11a85791406 0x2a5c35081c701e1 0x1c4254bc579046a)) (q (w 0xcb454b4bb388aa 0x6fc45782e8952f 0x123c4564bb5800a 0x1cbc46684ab176f) (w 0x1154164860912d2 0x11ac3d884f3036e 0x1ecc54b8bb51176 0x3ac3b382a1024e))))))) (q (q (q (q (q (q (w 0x8d42bc832d1406 0x2b443044a979696 0x191c279848715a3 0x115415082730b2e) (w 0x223a5dcc0eb0ece 0x44c1e586470b7e 0x2d940db81570b3e 0x15e41708bb905ae)) (q (w 0x1ec422a82a1024e 0x2eee07587671696 0x223c2df849f0c8d 0x55c2cf83cb177b) (w 0x25a416b8b65036e 0x22ec3d884551776 0x49c0028bb501e2 0xcb407587670542))) (q (q (w 0x2a5c5a582350af2 0x167c596820e977f 0x71c16b81b70356 0x3ac2bc82e912d2) (w 0x23c07e8156965b 0x2c642cf820f1776 0x3ac2bc81b70356 0xb2406e8bb89777)) (q (w 0x22ec3d88b2d1776 0xcb40938579046a 0x2ee65df8a971696 0x2a5c5dc85670389) (w 0x10da0e2c579046a 0x7142e64a97881a 0x28b457945cd9762 0x8d4585813b0676)))) (q (q (q (w 0x2ebc0e24bb18af2 0x17cc2f341c59762 0xaa45a5848f16a2 0x23c428487b1097e) (w 0x29417581c908d6 0x2de43d985790146 0x8d404c82f71112 0x71448d82fb0efe)) (q (w 0x173404187670f32 0x152454a4baf9762 0x2a561e9859b095a 0x2d2c3cf81af091e) (w 0x2d1c5b286bb0e96 0x2de43d982ed024e 0x1dfc04c82f71112 0x22a40e2891b05f6))) (q (q (w 0x8d42bc8bb10b9a 0x16fc4b785ba9773 0x1ec425f844501c6 0x1e8423588f10a12) (w 0xbac06581c91696 0x28c05280a7175e 0x173409385791772 0x2de43d982ed1762)) (q (w 0x8d404c82f71112 0x71448d82fb0efe 0x1ebc4b780e28b77 0x3242fa84190f46) (w 0x1a84288829901a6 0xf6435d8b3f05b6 0x1dfc45485bb0306 0xbdc17d87b31112))))) (q (q (q (q (w 0x246c04c8b7905da 0x2ec409385cd038a 0x1bf20e2c579046a 0xbac0c181c91662) (w 0xcb417c82f7001a 0x15e411a8b0b12a2 0x28c05280a70012 0xe8425284848b77)) (q (w 0xf7c047820d0392 0x242bc808302ae 0x932041c0a70146 0x23ac4c585bf0cb2) (w 0x23c427985091016 0x203417581c908d6 0x246c04c8b7912ce 0xf2c04180eb0196))) (q (q (w 0x2940518579046a 0x16ec3fe8127014e 0xde2041c1c50636 0x259c406851111d6) (w 0x32c48d8b7905da 0x32e3fe823501d6 0x203428883d706f1 0x246c5bc82ed12ce)) (q (w 0xcb4173424d846a 0x1524065876d049a 0x1ff4041859f0b3a 0x15e40e2831b0f0a) (w 0x49c05280a3046a 0x29405182a50b76 0x2bcc16080da8107 0x2c2c19d833907d6)))) (q (q (q (w 0xf62065c579046a 0x2c2c579828b037e 0x246a06dc2350af2 0x5b2152c0db05f2) (w 0xbdc13f81830d76 0x2c2c06d891b054a 0x20c11a85791152 0x97a06dc1c50196)) (q (w 0x13c17b82eb0e8a 0x3ac10689c91236 0x239406f80d7038e 0x8d4454808301b6) (w 0x714065831b0af2 0x1fe40d78a948107 0x232a06bc5790d76 0x18dc2a4859b00fe))) (q (q (w 0x1e1424780d70af2 0x259c5bc880d02a2 0x1ff4075891b05da 0x32c09381550ea2) (w 0x35e11a81c50636 0x1d044668a5d0959 0x5443c2848f01ae 0x1ff40758b79101a)) (q (w 0x32c09381550ea2 0x35e11a81c50636 0x1fe440585cb1005 0x1a42888509100a) (w 0xf641078b3f0392 0x20340cf80d7030a 0x1ff43c282ed12ce 0x246c04c8b790ea2)))))) (q (q (q (q (q (w 0x8d4075815502a2 0x1fdc06581270af2 0x71418d87ff0f72 0x32c17d815681af) (w 0x2ef206dc1c501ae 0xf2c3fe815708aa 0x6dc405859f167e 0x36c48d82a1166a)) (q (w 0x5c40c2820f00f6 0x49c2bc82351616 0xc6c06b876d0196 0x44c0ab40db838a) (w 0x9cc59f864712d2 0xa961e9888c81bf 0x1d4406f84f31696 0x32c093820f00f6))) (q (q (w 0xb5c40582a10eda 0x8d45858bb5166a 0x259c48d80d70af2 0x37e0e2831b01b6) (w 0x167c23583e10c2d 0xd1c03243d79616 0x55c1eb851d0b26 0xea032cb0b127e)) (q (w 0xf4c59784af09ae 0x1d4403782a508aa 0x20143fe806502a6 0x8342a481bb0392) (w 0x8400d8803127e 0x32c09380df0326 0x202c15080030eda 0x2ed459a82d704e6)))) (q (q (q (w 0x35c2bc82351616 0xc6c06d89671236 0x71418d87f9038a 0x246c1688b2c8077) (w 0x32c11a82fb01fa 0xec0e38b47038a 0x6dc5a9800c80cb 0x152458888ca81b7)) (q (w 0x36c48d824d12ce 0x8d458587fd02ae 0x1db406581270af2 0x1e1401d8b4701ae) (w 0x120a06dc1c50636 0x18ec1a9810707e6 0x2c2c0ab83d707c2 0x11ac2cd859f0776))) (q (q (w 0x11ac1dd82fd0742 0x8d406d859b0b3e 0x6fc06b80cb0af2 0x71401d81c7168e) (w 0x341658b2c81bf 0xbec07e80651236 0x71c0df8b4701be 0x32c2bc82351616)) (q (w 0xba2032c03b038a 0x54c03f80df8096 0xec0e280cb05f6 0x93611a8579041a) (w 0x259c17c81af08d5 0xc6c02580df14f6 0x19410683d9038a 0x2a1a06fc2350af2))))) (q (q (q (q (w 0x167c06d819d0a0a 0x93406f807f011e 0x8d403283d9041a 0x35c0e280cb0af2) (w 0x6bc4b340658076 0x23c5a3859f12da 0x714065831b00f2 0x72410683d90076)) (q (w 0x55c11a857900ca 0x32c03281c9049a 0x9fa01dc0d7038a 0xb92032c2f905ee) (w 0x19448d80cb850a 0x8d458583d90306 0xa5a06bc03b0af2 0x246c16d80650306))) (q (q (w 0x2c2c06b81bf15e6 0xec0418579046a 0x35e11d81968107 0xd3c30e84131569) (w 0x9045c185111526 0x251c06e82590e12 0x240c06b85ef0582 0x1c8c5c440db8106)) (q (w 0x37e59e85751132 0x252c0cec42b08cd 0x3b42f280df0ca6 0x17bc1a7861d0826) (w 0xbdc1608b790676 0xc743e940df9526 0x90406b81c5913a 0xa6401288ed01be)))) (q (q (q (w 0x17bc16080db0536 0xb9a126c0831206 0x10ac32942a58146 0x3b415283bb81b2) (w 0x15dc12682f7066e 0xd3c06f82410336 0xa6c14c802511da 0x240c2f782c101b6)) (q (w 0xc7435040db8106 0x25140e684cb01bf 0xb9a126c903056e 0xbdc0bb894509fa) (w 0x37e06f893a87af 0x66c06c824d07ad 0xa9414c802502e6 0xbdc48182b70536))) (q (q (w 0x9e2126c08301ba 0x37c12680e916de 0xa6c14c82a5004a 0xadc17b833701ba) (w 0x1e7a06ec0831206 0x1e8c3d08739168a 0xc7403687a90e96 0x2d12126c5fb0bf2)) (q (w 0x1f8c3f087df00de 0x28ec3cb87e90e9e 0xcd412280db049a 0x17e42fd8337024e) (w 0x240c06e82f7056e 0x9044d340dd8106 0x9e622a8378849b 0x1d9c3d8877f0f46)))))))) (q (q (q (q (q (q (q (w 0xf84044831d0f66 0x2262a4812702ae 0x7121f5c0d111b1 0x374041823b0482) (w 0x111441a8766838b 0x1ebc4b780e308aa 0x1ecc3d8877f0f46 0x132e22a80e287e7)) (q (w 0x2c0426bc31d1111 0xcec51682bd09fb 0x71406e80831206 0x20c27e89028a3b) (w 0x96439444fd81ba 0x135e26b87d28b27 0x16ee2f3818b097d 0x172e12c85f5151e))) (q (q (w 0x169c12583f3052d 0x49c481873712c6 0x1e8a2e6c7af12de 0x196631a8617891e) (w 0x1ea44b787c10b9a 0x36c3d9877f0f5e 0xcd417d82ed16f2 0x1736041851d038a)) (q (w 0x1cdc31a848f0fc5 0x92c2d389630e47 0x20d63f782ed0532 0x223651d80e30fc5) (w 0x170425a88350bf6 0x1fcc3c187ef0fd2 0x173418e87f10fd6 0x2de409380db1206)))) (q (q (q (w 0x71419a82fb05da 0x28a22e6c0830a3a 0x240c2e685f90aee 0x1cda2e6c33f0106) (w 0x2b0c31983e50cca 0x11fa2b8c5490ae2 0x23e421981090772 0x92c1f287e10536)) (q (w 0x169c2d2835506ba 0x1c8c43a896309be 0x170425a85710b42 0x1e0c3f787e90fbe) (w 0x19443f887eb0fe6 0x19621dcc46b0c9a 0xa6a2b8c31d0e6e 0x258c2d3824b07e6))) (q (q (w 0x1ea44b787c10ae2 0xc743d9877f0f5e 0x62c235864d0772 0x240c2e6817f035e) (w 0x2645bc812701b6 0x71419a82fb05da 0xee60ba80830a3a 0x1fca2b8c5fb14cd)) (q (w 0x1e8a2e6c7b3063a 0x25bc5b08659888a 0x1ec43bf87af0f42 0xbb409380db063a) (w 0x173428e833505f6 0x15d42b881c516f2 0x199604189030772 0x1e0c3f785c11119))))) (q (q (q (q (w 0x15d42b886650fe2 0x49c06d89030772 0x147419a82fb05da 0x20c0e28b790b9a) (w 0x2524084816c8773 0x167c299808905d6 0x6240d785750b36 0x17d454785cb0bce)) (q (w 0x36c48183b904b2 0xbec1768b7901ba 0x20c28e81c5066a 0x374041809909ae) (w 0x2b642074089838a 0x167425284770796 0xee62fa82590d12 0x164c44c84710c91))) (q (q (w 0xb940f183b9167a 0xa8412c85f505ce 0x54c3bf43b98f62 0x1c441e9848f0e96) (w 0xa842e6896f111e 0x3ac3b387b108aa 0xaf427e83b90f5e 0x14740938089065a)) (q (w 0x20c48180db038a 0x159c4d480128ccb 0x1c8c332879e8e47 0x49c0e280dd0772) (w 0xaf427e851d065a 0x22406d80831206 0x1c4206ec31d0f46 0x278c247847715b2)))) (q (q (q (w 0x4140e184bf0f06 0x17d417382e50e52 0x1fc422a82a104b2 0x29521dcc0eb0ed6) (w 0x123c2ce878302a6 0x170444787110796 0x7142e683b90fde 0x147419682a1024e)) (q (w 0x115448182bd09fa 0x1dac06d87f10fc6 0x224075808301ba 0x121c2df8710838b) (w 0x71432480130773 0xa8409387e308aa 0xaf427e851d065a 0x1dac06d87f11206))) (q (q (w 0x224075808301ba 0x115424787108027 0x1e0c2e087e3038b 0xb942e681050302) (w 0x4c0f1856713d2 0x3743cb87f10ed6 0x3ac19682bd09fa 0x147409380890542)) (q (w 0x4e041890301b6 0x124424982f10f95 0x20e31886330b16 0x152c25a85d10c65) (w 0x112c1ae892a8113 0x37645083c681b7 0x170442f41819376 0x139a248c85b10b2)))))) (q (q (q (q (q (w 0x3435b88d30b82 0x124e24880070016 0x7b227ec39308e9 0x32c104406180c2) (w 0x5a22cec04b0197 0x1334003800b001a 0x174612787088b9b 0x262332c00d02c5)) (q (w 0x10342f247cb844e 0x1d7c1ea882e906b 0x21ac2e088668ebf 0x219e0c18064905f) (w 0xcd2446c3350416 0xbdc4a2889d83ee 0xcd416d888c91db 0x162a446c175045a))) (q (q (w 0x12d427a85a712ca 0x1a0434c82f491e3 0x1dfc18d87848d33 0x245c1378a7c91f3) (w 0xcd42f6822d0c3e 0x10f422388bb0f42 0x1d2c5ad8ac90f62 0x66409389030ece)) (q (w 0x2d2c0a881530026 0x1fe22f6c13b075e 0x19c4045893b80de 0x1d441ee858d0e2e) (w 0x54c5a585ed0636 0x155417981d911f2 0x4ec09381d103aa 0xbb41d780130332)))) (q (q (q (w 0xbd4130825e83ab 0x1a7417380ad07ea 0x1a7c25281050f6e 0x113c243848d0ff6) (w 0x22ac256844708a6 0x1fdc176813b024e 0xe5a056c3dd0ffe 0x16a44f5836f0b92)) (q (w 0xf94243849d0e3a 0x1d1424284811012 0x26ec2c4838d0442 0x92c402854b0a4e) (w 0xba417381bb0392 0x4ec09384a5020a 0xf7440087ff0f72 0x884133869883b3))) (q (q (w 0x8862a589bb0c62 0x1f344c88a171231 0x29fc4b682e9168e 0xbb40ec890284cf) (w 0x197c36e896312a6 0x2b436f88ef0dc6 0x54c3a881510eda 0x75447c813b1696)) (q (w 0xebc19080130332 0xe34293880485eb 0xba424181bb0392 0xbb4243862f020a) (w 0x20140e4826686df 0x107c1f2836f0442 0x1fec22380c11506 0x254c32f88ef05ea))))) (q (q (q (q (w 0x1b7437186df11be 0x1d443b683dd015a 0x240c3cc87b90ffe 0x4c0cc81270642) (w 0x5440a981d505da 0x4ec1d788f91696 0x1eac0e48450815b 0x1b7c32f88ef0442)) (q (w 0xc8448184ad0dc6 0x1e4c0ea82ed024e 0xc6c3a583dd0f4a 0x23e45a58153015a) (w 0xebc00981990276 0x2e41a683a08443 0x18c08f826d0142 0xfc445d87b080c7))) (q (q (w 0x12941f283350f42 0x84c03184810906 0x71c0e481bf0bda 0x18bc08282e905ce) (w 0x1d9c11084870c5a 0x54c0a880ad0636 0x4ec48183af11f2 0xf541b0406385da)) (q (w 0x1d2c3d7879f0143 0x202405087f8815b 0x286056831b0ea2 0x18c110c48f1695) (w 0x4c050819884cf 0x286481857d075e 0xbd640485c11015 0xc6c1b0c96f0f5d)))) (q (q (q (w 0x26d43fc42f585ea 0xdbc18d8b9486df 0xebc00981991206 0xbd631382f486df) (w 0xb441cbc22d0669 0x123620a89ce87e3 0x1e843d487c11491 0x245c0df8aaa893b)) (q (w 0xc6c401462d9206 0x112c5c6462f8f52 0x1e8415480c30d33 0x6643b387990f62) (w 0x2012154c3af0026 0x1a762a4854b1232 0x1a7438ecafb0b19 0x3ac03783c9071a))) (q (q (w 0xbb448181570ea2 0x24841e880630216 0x2dcc371865f0dba 0x664133813b024e) (w 0xc6c5a583af0026 0x69437682248793 0x1a761e88a250b1a 0x1f360e4857d01e1)) (q (w 0x8cc34e854b100a 0x1ee43ff83c9010a 0xc8448089030636 0x18c17881d505da) (w 0x49c5b986e30cbe 0x4c0cc82670276 0x1eaa1e4cb4b075e 0x1a74119854b0f9a))))))) (q (q (q (q (q (q (w 0xc8448089030e96 0x18c17881d505da 0x49c5b986e30cbe 0x4c0cc82670276) (w 0x1e943c98b4b075e 0x9543d741d58792 0x92c25986570b4e 0xb944b685411406)) (q (w 0x18ac3d581c90afa 0xbb448185490a96 0x49c5b986dd12c6 0x4c0cc82670276) (w 0xf243d38b4b075e 0x2140ab80eb0e3a 0x2dcc371865f03aa 0x66409d812707a2))) (q (q (w 0x42c17683af0026 0x18e5a5826700c6 0x20120eac3dd1595 0x2d3a133c7ab0636) (w 0x64c4be406380c6 0x2d1c0838ade8793 0x72c0e9818512fa 0xbdc19789170416)) (q (w 0x15041d7813b05f2 0x616481857d0392 0x28417a84791535 0x25f40c9821100d2) (w 0x8cc32b8b4704aa 0xba4078824b00a6 0x13340c282e512da 0x7242be89190a82)))) (q (q (q (w 0x240c2a4854b04ce 0x2861d780130332 0x21fc5a58a9915c5 0x18c09d81270a8e) (w 0x1c5446689030afa 0x4c0cc80a10b1a 0xf240b14185875e 0x1a41088ba100a6)) (q (w 0x24840c2838d078a 0x163412a82f50e16 0x8b41b789170fa2 0x189c1098331044e) (w 0xebc00981990276 0x240c2be80a100c6 0xba44b682e5169e 0x6641e88b4a830b))) (q (q (w 0x2dca17ac3af0026 0x2d2c2478637118a 0x49c07882fb11f2 0x28403181990276) (w 0xebc00989030afa 0xcbc0c243c9969e 0x61609d83af0792 0x10f43778ae31015)) (q (w 0x1d443b68ac908aa 0x5442f68b4b0636 0x18c0098199024e 0xcc411982130142) (w 0x4ec1978903044e 0xbec22843c9875e 0x2d2a2f6c3af08a3 0x26cc3a088cd16e6))))) (q (q (q (q (w 0x4c0cc813b024e 0x6141338063075e 0x17cc1c44185969e 0x17cc1fa8a3e8713) (w 0x23e411081848c57 0x15fc46341858bda 0x1a765b98b4e8bdb 0x49c4d98741119a)) (q (w 0xebc00981990276 0x6140e4826700c6 0x12943fd471d9206 0x12bc1c684470902) (w 0x1d044a988cd0a4e 0x9a448b47f78e6e 0x115440589f90c3e 0x22ca134c43d0dde))) (q (q (w 0xe343fd84830182 0x258c32f852703b2 0x1b8c10e88df12a6 0x9a42578ac90dba) (w 0xf743fb86330b7e 0x4143a8876d05ce 0x23e417d815302a2 0x49c38e8487091e)) (q (w 0xebc00981990276 0x6fc0dd80a100c6 0x240c0c281c904ce 0x2d2a0eccb4b0f32) (w 0x4c0cc813b0ef6 0x8760ec831b075e 0x4ec093869d1695 0x9a61d780130332)))) (q (q (q (w 0x11543d888bb0669 0xf243a58b4b13de 0x4ec09382fb02a6 0x6fc1d780130332) (w 0x76418d8903030a 0x23e411082688793 0x27143d042218792 0x120c24083e5094a)) (q (w 0x2d2c24788f9020a 0x149c4d9838d090e 0x1b7c46f895311de 0x4c0cc82210dba) (w 0x6ec0508063075e 0x240c0c281c904ce 0x2e12050c1d90636 0x2d2c47c86df091e))) (q (q (w 0x2843b38151043a 0x72413381d90636 0x4c0cc8063030a 0x18e1d789030276) (w 0x69410c8681063d 0x2861ee85890b1a 0x8e444485d107ad 0xccc0c2c233047e)) (q (w 0x1e6c050874b02aa 0xbb417782f105e6 0x1b7c32f88ef1366 0x1e9c031827b0dc6) (w 0x148407587a50f26 0x1e9c0c240a18a96 0x1e8406880f8830b 0x1ec44448445006a)))))) (q (q (q (q (q (w 0xccc54f82f905ee 0x5143cd8185087a 0x3ac25684a9024e 0xbdc11f8888806b) (w 0x69619b833b05f2 0x60c5b282291111 0x76614d829d049e 0x2b143a58b930069)) (q (w 0xd603185210142 0x2d9c0c8897d0a81 0x62c4be40a1926a 0x87612c85d11742) (w 0x79c02986c10a7d 0x87405080991512 0x18c12c87a70c4e 0xddc21b40a1839a))) (q (q (w 0x111419a87a105da 0x66c3d8896f0352 0x15f42bd893516d6 0x189c00180a10ca2) (w 0x1ce421e80eb0f4e 0x9643d7824f0496 0x160c3d580630522 0x13d4573419b8ece)) (q (w 0x2643d8877b0426 0x17443d48b6b01f2 0xfbc0ca801b126a 0xa440cd86a1031e) (w 0x10f42c187a70c4e 0x1d9c07587391292 0x6e031824f04b2 0x17944d2841514dd)))) (q (q (q (w 0x11143d8819b8c3e 0x33406886a10f42 0x964127801b053a 0x1ce44a4843d0c4e) (w 0x1e7c1e880eb00c6 0x1e8c3b380350f56 0x87608482ea8037 0xa6c06686a1039a)) (q (w 0x18c39c89490036 0x1d9c01a87ab01d6 0x6943cd401b8f46 0x1a3409381450e96) (w 0x6943a5422181c6 0x16e20a1c1270286 0x50c3cd42678bea 0x62414b4143828a))) (q (q (w 0x37c0aa80cd048e 0x1440838337066a 0xb9c3cd81c90386 0x18c17682ef05ca) (w 0x17bc1b0426981d6 0xfb43d742f38bea 0x1e741f284030b72 0x230c2df87a50f26)) (q (w 0x1a841ab835f007a 0x2f4066879f0842 0x154c17989490536 0x237c134822106f2) (w 0x189c0a184ab0dba 0x1e8401a87ab0b06 0x18c3b380eb07d6 0xc7e1cf899684d3))))) (q (q (q (q (w 0x33414e819516d5 0x15ec05043578bde 0x9643d3862716d6 0x28603185ef049e) (w 0x66c32889e508c1 0xf941cf8a6f063e 0x2f406887a11186 0x1a840e680a1053a)) (q (w 0x5843d885ef06ae 0x95c3d781430956 0x6c1348259049e 0x189c2c180350f56) (w 0x1e4c3ce87a700c6 0x1d9c07587a30f4a 0x117c48c849c8037 0x6443cf804f09e6))) (q (q (w 0xf64106859b0c3e 0x93c3d78b5d12de 0x71c2bc80eb04b2 0xbcc2df8013126a) (w 0x21d410e862700c6 0xde407186dd0a92 0x1e6c17781450956 0xd60098935038e)) (q (w 0x1cdc43a8b4309b9 0x13cc30f85bf0c6a 0x111405487a90f62 0xa643d0817f0322) (w 0x4c49a80eb07d6 0x2860318739087a 0x3d401c83490175 0xa440c1815901f2)))) (q (q (q (w 0x93c5ae83d916ca 0x71c01a843d0142 0x3ac03180030012 0x1e6c17787a30216) (w 0xd600989350af2 0x2a64a488a50d41 0x189c39c82f301c5 0xd405440bb80c6)) (q (w 0x24d40a282ef0176 0x6c3d680130f36 0x1d9c07587a300c6 0x23bc368861e8037) (w 0x2dcc22286df0f62 0xa74068879f0f42 0x18c39c843d01d6 0x13d404487aa81eb))) (q (q (w 0xc0c3d8896f14fe 0x93c2e887af16d6 0x1ea451e829b04b2 0x3d40bf81830322) (w 0x3ac3d386270f5a 0x18c39c81c70202 0x174418182e881eb 0x2d741ec818301f3)) (q (w 0x1e9c07a80a1049e 0x288c03181c70202 0x26ea050c1c70202 0x66e4d980f58e1a) (w 0x9a62bc82370419 0x289c2be897d0849 0x9a43d6819b0f56 0xc9c19180791266))))))))) (q (q (q (q (q (q (q (q (w 0x129c44b879b150a 0x189c0e380a1024e 0x4043b387a300c6 0x225a050c01b0efe) (w 0x18c050893502a2 0x6c3bf87670f46 0x27ac1ee80f48143 0x1eac0c287af0e96)) (q (w 0x29fc3d882590426 0x295c3d689110666 0x18c00982fb02a2 0x24cc4be40f581d6) (w 0x15f4212804f0337 0x15243d58919144e 0xf741118ac90962 0x18c313874b150a))) (q (q (w 0x24d40e3879b0f46 0x3e417542ef8f5a 0x243d3804501f3 0xb8a022c1c70202) (w 0x3e2191c2ff049e 0x2d741ec83578306 0x71c19187a705de 0xbbe0318101126a)) (q (w 0x24d4177814f0089 0x18c31380a101ea 0x1dfc3b380eb0f46 0x8bc5b240458036) (w 0xbac19180f904ae 0x1ec10840a18f4e 0x28407e86a1031e 0x3340c782968143)))) (q (q (q (w 0x3d607e82e10d42 0xa5c107822f0ba1 0xbbe066818f00f6 0xb9c14b82ff0d91) (w 0x1a841afc2570192 0x2840df80f505de 0x286054864d0f4e 0x22343908a851541)) (q (w 0xa5c12585d10b4e 0xd7c35080cd031e 0x7240df80f50f82 0x1e8c39c864d0f4e) (w 0x17d43d785f90f52 0x3d607580a10152 0x195c3d687070f35 0xa5c105824f16ba))) (q (q (w 0x1e9c35080cd031e 0x17e43d487390c9a 0xd7e05485ef0f62 0xd7c12b80fd05d5) (w 0xbcc050874b01ea 0x1e8c03186270152 0x6c3bf876701d6 0x28c449a4045808a)) (q (w 0x3ac00d877f008a 0x2abc2a2401b8ece 0x114449a40458a86 0x8e411f85d08143) (w 0xd7e0b084aa81eb 0x27ec46f835b0841 0xde41f385c90dba 0x111c46182210956))))) (q (q (q (q (w 0xfcc28687a10f52 0xa740dc80bd01aa 0x17440cf81890066 0xcd417682f90176) (w 0x1e743d3862701ea 0x1ebc00987ad0f26 0x1dfc09f806304b2 0x1ec2019c01b0f46)) (q (w 0x2ec567863507d2 0x13cc19b836185da 0x1b7c32f88ef0b1e 0x2b1410c83dd0dc6) (w 0x4fc019874b02ae 0x3843d180a10efe 0x4c3d687970036 0x18c12c87af126a))) (q (q (w 0xb040508b508067 0x189c12c80330542 0x24d400d87a300c6 0x24d417d82e48067) (w 0xaf40c4829886ef 0xbdc17c80bb000e 0x1dfc09f82e505da 0xddc35087a700c6)) (q (w 0x6c3d186a10066 0x14c0224033926a 0x16343d5854905d2 0xf74371865f1376) (w 0x96407a874b158a 0x4c3d687a700c6 0x42417143778426 0x2843bf893506ee)))) (q (q (q (w 0xd821bbc7a30066 0x2b143d786df11de 0x6a40d9874b151e 0xcac1978889034a) (w 0x4fc1bb82f705f2 0x1e8c03180a10efe 0x24d400987ad0036 0x6c0708acc8143)) (q (w 0xbe417b8889057a 0x98a0d2c063126a 0x16dc00081f30966 0x1ebc27f83db04b2) (w 0x16fc04388750cbe 0x38c36e86e302c2 0x1e7403184550956 0x2ec3cb87a50f26))) (q (q (w 0x22240cf813f05da 0x152c3d582f905ee 0x649a80130f5a 0x3642a2839d1539) (w 0x1434547829d12fa 0xc30f861d035e 0x19a402e8110810f 0x27ec35a86770166)) (q (w 0x18d4229844f0e86 0x1ec404385bf0442 0x154c2aa87ab0002 0x1e743d385490a96) (w 0x4c3d687a50f26 0xaf40cf80bb007a 0x18c17c82f71112 0x38449a813f05da)))))) (q (q (q (q (q (w 0x23345b9879e80bb 0x21402e86370e82 0x4c3d682ed034a 0x4fc0508033126a) (w 0x17600d87a30efe 0x12ac0b088a70f5d 0x17454987b108aa 0x1e74031877f027e)) (q (w 0x6c3d187a50f26 0x28449a80130f5a 0x21e17d8a5880bb 0xce49a803300ba) (w 0x17617d80fd05c5 0xa6c050c0a305d5 0x2ec44482bd0223 0x25b417682f705f2))) (q (q (w 0x95c02e877f027e 0x6c3d180630066 0x16e45b54033926a 0x38c00085bf0f62) (w 0x62c3d0844706f2 0xa6c14c80d3014e 0x222409f82bd0176 0xbec17b82f90efe)) (q (w 0x4c3d3862705da 0x60318257126a 0x4031825716ad 0x27aa000c01b0f46) (w 0x1eba02ec455129e 0x14944f584b30b26 0x1b7436f895311de 0x152c3d880630c4e)))) (q (q (q (w 0x22240ee83388177 0x49c03182b7057a 0xcdc09f877f05f6 0x49c09f877f05f6) (w 0x198404942e3926a 0xbb417d81a51366 0x6b40268047066a 0x243444481cf0352)) (q (w 0x1eb4031829907ae 0xcc17189350026 0x1363d587a30036 0x6cc594843d069d) (w 0x6143d885d10e96 0x1ebc19a805d03ba 0x1e9c031825905b6 0x4c3d687ab0a96))) (q (q (w 0x1ebc02e87b0830b 0x61402685f50bde 0x1eb43cb80630f56 0xcc17189350026) (w 0x2242026c7a30036 0x1ea43d884ab1116 0x17e42f7873905e6 0xa7202ec0630c4e)) (q (w 0x13cc0ca8b39004e 0x61644886030f52 0x96454780250535 0x6242e8829a834b) (w 0x25cc3cf4361804a 0x1d2c59c83dd0f52 0x1e8411f81b3088e 0x2f401380d5066a))))) (q (q (q (q (w 0xa6414e82db0ba2 0x7340e186a106c2 0x1743d38063009a 0x6c019800105c6) (w 0x1e8c49a80130f5a 0x12ac05d87aa8003 0x1ec444484550386 0x415b82c1057a)) (q (w 0xcc0dd82e300ba 0x18c49a80130f5a 0x26ea000c01b0f46 0x13c350401b93e2) (w 0x25f45568933003e 0x2d9c48c85410d72 0x1a82019c57d0392 0x10a4215838d132e))) (q (q (w 0x254c24e852301aa 0x1ad2026c52110ea 0x16242c583cf0436 0xaec14c405d9516) (w 0x2ee3d388890ba2 0xe342788919067d 0x1a41e383c506aa 0x6fc105821103ce)) (q (w 0x2e443d6421b8afe 0xaec5ae42e38026 0x1eb4282859f1416 0xb8c49a857f1722) (w 0x8c48343778796 0x15fc0df893309de 0x228410d439d8322 0x84c2f78377161a)))) (q (q (q (w 0x79445382290e96 0x6fc0c8857f0416 0xe74279821b8f3e 0x82c5ae81e50f5a) (w 0x6fc2f7857f0322 0xdde16282bb1112 0x1c5c1e4caa51329 0x19221e7c3d51376)) (q (w 0x51c1e787b316fe 0xa7415080eb0ece 0x150403f87ab003e 0x1e7c3a5879b0096) (w 0x6fc10882e907b7 0xf5c486888887db 0x114656487a2889f 0x11e42a144538a96))) (q (q (w 0x129e54d857b08bf 0x146c25384530f55 0x84c1c3843d0b06 0xba409381e70366) (w 0x24d2229c1dd03ca 0x362253c01316ba 0x114c3a544b1885a 0x86c49a80f5066e)) (q (w 0x1ecc25387ad0a36 0x2ec0f281e70c8a 0x13cc12787a70366 0xa642f7861f070e) (w 0x24d417c82c1066a 0x2b5c24e44538bde 0x19442be88750c3e 0x2c3417283ed0e16))))))) (q (q (q (q (q (q (w 0x8a4453874b12fa 0x6fc10981e503ce 0x1bd410d85ef0f3e 0xf540da874a8a43) (w 0xd7437c86cb078e 0xa1c57e87a1093a 0x1a43d484f304ae 0x14fe02586a0836b)) (q (w 0xbac2a2c01f0146 0x28440da8553853e 0x19442be83410c3e 0xdfc290820b0412) (w 0x86c3cf851b070e 0x1eb42798453037e 0x1eca0dac5ef02e2 0x169c2df8645154a))) (q (q (w 0x1c2c35489630652 0x12b43d1421b8e2e 0x16fc2d38721119a 0x1ecc3248645090e) (w 0x1d9c0a3821b1376 0x92c3cd82a101d6 0x86e1ea87af096a 0x1c8446684a90f45)) (q (w 0x16fc21385a7087a 0x192432287b1090e 0x163c3d984f309ea 0x1eac25a87ad1376) (w 0x25bc0da861c88a7 0x258c2d385bf0c8a 0xf5410d84530e16 0x1ea43cf824b096a)))) (q (q (q (w 0x15fc17282e90f56 0x79c109864d0afa 0x1d2c0bb84a70f5a 0xebc45387af0452) (w 0x12a60f281bf044e 0x1a84179818f07d9 0xba412581090b4e 0xe4c23a809705ca)) (q (w 0x1f040358a050a4a 0x79c10981d10f3a 0xc5449a83d5010a 0x229c19f87af0f36) (w 0x24840f281dd075e 0x1ecc2a5896312a6 0x1eac0bb84a70f5a 0x1e8c09a8b7280d7))) (q (q (w 0xb9204bc64b090e 0x1ebc3e0806b1346 0xebc49a81bf114e 0x25f42a081e712c6) (w 0xebc49a81bf114e 0x12a2035c1e709aa 0x1ae49a806b03fa 0x1a841ae84fb0f41)) (q (w 0xe4e034804b078e 0x5fc3418b9b09b5 0xf941c982090196 0x92c2d385ab0b7e) (w 0xb94174896d0f82 0x160c328864d0afa 0xb2445387af09aa 0x248443a896300d6))))) (q (q (q (q (w 0xebc1ea817102ee 0x114a035c935037e 0x154c174824b0436 0x15242c18205040e) (w 0x2b043d785ef0b1a 0x15f43d589bb0f66 0x1ec449a8341075e 0x1e6c111858f09ea)) (q (w 0x18744b7420587aa 0x23342d385bf012e 0x114c385871512c6 0x25e3d683af0f36) (w 0x1c2c32389631311 0x15b42b7858d077a 0x6cc0d880970a92 0x92c127888907aa))) (q (q (w 0x1ea43cf87af0f82 0x1eb445382e50952 0x15f40fd81fd0afe 0xebc042864d0af2) (w 0x169a04bc213126a 0xa643d4824b0f82 0x16fc2f185ef096e 0x15bc1a683bd0c8e)) (q (w 0x1ebc0b88173067e 0x1cac2c3421b951e 0xf1c1e28355071a 0x86c0e4867d00d2) (w 0x1634385892112c6 0x6cc04b821307aa 0xebc0d88183151e 0x152449a82310f5a)))) (q (q (q (w 0x7c350421b8f3e 0x25b4449804b053a 0x7245d0867d05d2 0x5c404b821b0ada) (w 0x8c40d883af0306 0xffc0d14097926a 0x1cdc30186050b4a 0x254c43e895b0e16)) (q (w 0x1f0427a85250e02 0x152c3d287930f3a 0xa6210dc7af0f56 0x2c1c0db816d04ae) (w 0x1a821c9c5f909d2 0xa7414c80a51152 0xbcc10d87b087ff 0x238a229c7b30bde))) (q (q (w 0x1ec4395844b06aa 0x12fc44482c5036e 0x16e42de89690b7e 0x34c05380a30f42) (w 0x24c405e88a90d42 0x6fc0e483af04b2 0x1d9c1508935038e 0x112c348447581d6)) (q (w 0x34c3d880bd0f42 0x1a841aa80bb0d7e 0x2c1c278839309e6 0x3ac3b382a109d2) (w 0x1a8405189688727 0x22242e8829f1152 0xebc0df81c70f4e 0x166c3d644b7926a)))))) (q (q (q (q (q (w 0x1494304854909ea 0x1b5446f87030e4a 0x2e743cf44fb8f62 0x112c27d84210a43) (w 0x1afc06980bd0f42 0x1d9c15087ab0376 0xe4c3d487c101d6 0x6fc0e3820f067e)) (q (w 0x11d449a81c9075e 0x13ee25b81b70f62 0xebc5ce8b2f0f45 0x10ea2aac79f126a) (w 0x25ba2b6c3e5094a 0x181c2a485bf0c8a 0x258c38187250a4a 0x8c2b685ab0e3e))) (q (q (w 0x2b6c107824b05b6 0x6ec35088a9031e 0x24d40e487ab038e 0xebc2fd87b10542) (w 0xe342528b4c8adb 0x13d42cb87ac8b0f 0xa84303860912de 0x18d613987b101d6)) (q (w 0x1c944a985870a51 0x60c44482710c6a 0x6ec2b6825709f6 0x24d40e487ab037e) (w 0x1ea22c3c3af0bf6 0xebc2fd85871182 0x24d40e485a3067e 0x64443a82628b0f)))) (q (q (q (w 0x182425b872502fe 0x24d41d784f3036e 0x16da131c7b10542 0x64444484bf04e6) (w 0xebc12c84750306 0x11d649a81bf0392 0xaec2fd82630b0d 0x1f040df81831112)) (q (w 0x7241d781910f52 0x1ec429885a3126a 0x6fc0c188890576 0xebc0758767126a) (w 0x13ec298856c8b0f 0x1f0407587670f62 0xcfc10783930f52 0x6fc0e385870bf6))) (q (q (w 0x168c49a81c9075e 0x15b616280ba8727 0xebc2fd85870726 0x15521c9c935037e) (w 0x6dc5b2874b028e 0x12dc27d844b02e6 0x83c034856d0f62 0x1d9c0df83af0f36)) (q (w 0xe4c3d0893501d6 0x21d429084de896f 0x112c13186350e4a 0x1ea415d87c10f62) (w 0x60c0c882851112 0x6fc1d784b702fe 0x3ac3b389350392 0x98e1c987a10b46))))) (q (q (q (q (w 0x21d41c9c49d0f3d 0x1ec427986090e4a 0x13641ad8344896f 0xf9c0af84c90d2a) (w 0x15442d285a7013a 0xe9c32287b312de 0x258c29485250a92 0x18d4392887512a6)) (q (w 0x9841398271096e 0x1e943c9879d1112 0x6fc0dd879b0626 0x1ebc14482a10f56) (w 0x7242fc87a90f82 0x1ec422585f5126a 0x1e8407587670bde 0xe4a04ec3af0bf6))) (q (q (w 0x15242cd87ad09ea 0x193443a89530a4a 0x1ea44dc87c10f56 0x17ec29087a082bf) (w 0xf2c1078069124e 0x1c14365864d0b3e 0x1eb42cd85490a4a 0x57c392860909ea)) (q (w 0x24d44dc87ab0f82 0xa8415e81b70362 0x17e43d4828d0c9a 0x17ec3d0844b0bea) (w 0x57e3d880eb0ece 0x78c4d4864508a5 0x1eb444481df0386 0x57c04e8013056e)))) (q (q (q (w 0x6ec2fc85f50f52 0x57e0bb8b54813b 0x18bc154c2a9169d 0x178c189c5f10be6) (w 0x15bc1a683bd0c8e 0x1ecc1d789030076 0xc4c4d4434580c6 0x5c45c183450c8a)) (q (w 0x1ecc501815f0592 0x18c01d8331065a 0x3ac1d789030276 0x2c6449a43138c9a) (w 0xbe416c4345857a 0xb9458b83451112 0xc4c2f78289013a 0x2b4204ec0eb0c9a))) (q (q (w 0x191c24387a308aa 0xce409386ad0b7e 0x25ac3e0898503ce 0xcfc53b87a909ea) (w 0x27407587670542 0xb043d880130f5a 0xa1412588a70f5e 0xadc44482f905ca)) (q (w 0x196c17888ac8627 0xeac26e83710d6a 0x162c2c4840103e6 0x197c2d48631042a) (w 0x1cb443a896311de 0x21c430287250e4e 0x15242b087b312de 0x135427a897d0a82)))))))) (q (q (q (w 0x1ec43d287930f3a 0x2d9c3cb87af03a2 0x12cc53b85410f52 0x181c39289630b4e) (w 0xc4c4bc896f083a 0xb94174824b050a 0x1eb404e80eb0542 0x1ebc16087b10026)) (q (w 0xadc44482f9114e 0x16e423b82e683e7 0x22f44b787af04b2 0xa8430385bf0ca6) (w 0xb043d882f9083a 0x1a8210ac0eb013a 0x65417382f1820e 0x1f043d48a77050a))) (q (q (w 0x152c29284b30b26 0x4c3d6809d0f66 0x70c3d581c10376 0x1c944a982c105f2) (w 0xadc44481f3042a 0xd1625587a28627 0x49c1898895090e 0x85439788cd0672)) (w 0x7cc0ee81e3083a 0xbe416087b101d6 0xf9c2b71112 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95665900978206),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1974465),(13,13023964328121953026096),(21,41376724596111582761792540675497115783),(24,279798327856874156190974746638),(25,71031181128433539816243230),(26,72843425961537036754337821),(29,132504104648879),(31,342298863333408781),(32,8707921672962986819739),(34,1090000867967975594),(38,37727709716868790370236652285654467521941812666398),(45,1135039060446134318),(46,4103507276490631325495189350901363381203533858),(48,4787153802823830210221431613161610),(49,1491069),(50,71939498851666691194478760),(53,8377110592109122075416238804418577),(54,9664061455),(56,279805581965369832402776670225),(57,116009685147786),(58,247603725590029681966163705866),(59,12322888959833724805134),(64,11678122127),(65,34714767393886764328940357050597903606720961462301),(67,106114281873547),(68,2535588437306359771240771785031718),(72,6494042137350181625991),(75,71635939208665131135516689),(76,106115221553325),(78,16577404958),(79,121508115734677),(80,97867944616083),(84,74355727132373768704442398),(86,329432880499573583544684375429399674339342),(93,75264708893348232309293086),(98,12618090908207934595091),(101,56826339641450344322777230),(107,1121528811319910573),(109,299612925378793142669138927638),(110,1661872248266997774),(111,95667310641286),(113,37783211944479808718897181),(117,1515673),(120,1071960077219782826),(121,1139532765811146906),(122,8412584592956965920913),(124,8412539549813128274074),(136,9076626847213796278419),(138,529896368500471543287483908110),(154,9664208929),(157,1491104),(161,828715659964956701),(166,134705946468527),(173,14462490573459618586630),(175,9335133493863080468661),(176,480499473734255572127530993747382554083357),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,103365838323851),(182,92918531571846),(183,95117554827398),(190,122059347935325),(192,309519165923712745178407501838),(194,511825558376783709317944184481770432561182),(198,1139547611231781084),(203,1121502422369697965),(204,16107618416),(205,8929246549407895470222),(206,8228225254555254980759),(209,34714767393885933500583382057903757640672481845282),(210,1108019111345447047),(218,616567892894602463990108176414),(222,1342097980676988938),(226,309521584107469916310260129817),(229,1062978716488294539),(231,1053937981860438154),(233,1040428282691272873),(234,34156139337732940059901969),(236,4990062077574350764118203492868126),(249,8781519475530936942622),(258,61149335777427202778192129767403405329),(267,972865490711134356),(269,4908922517805486298066573116915742),(270,11946770571),(272,455599717668964420971596595229),(294,1085473625686335657),(297,788223404620783751),(303,1089971177462849682),(305,609138437499057152690295300126),(307,1099011913835536562),(308,1085463728873414798),(316,309521583812322013329930559513),(319,71939498793112749145948328),(337,1116976274834137143),(338,103366039625875),(339,8855234388183685062800),(340,9150548930945954406430),(345,9150404751430072582169),(346,2028399433919380983149711151349784),(356,71938023053586852381786142),(358,37783212016548400826384464),(359,1139547611097038878),(362,9150404799260976144438),(369,106108308545566),(375,4827778041944351693133222597763207),(376,85221413273630),(377,1135042908065275934),(378,12214476879),(399,129207516151947),(401,824258249020907674),(414,819738705199775883),(415,16242262243),(416,16040878255),(417,1080992019110232241),(418,1585317652275134494),(423,1121523865061171383),(424,9335133471322622255264),(427,68915524014588245140807834),(431,1393961290683698279873004679899624454106644509),(432,74357350450360254094172295),(438,74357424408490929508499599),(439,12215263313),(441,106115221594272),(443,75264635322551867417157662),(444,37782916796574629366071325),(450,1085498367919333552),(452,134156727894231),(456,129204563075226),(458,247613398177322352499382304778),(459,869298094524981417),(462,609136625549187284243368501421),(471,1573046),(472,114912589840528),(476,74054860457265503704383520),(477,74357719533843472148742278),(479,995390086119030925),(481,1108011414763282519),(484,1072102924508628168135875493918),(487,210995838970593214917535474224358981091345),(491,8633945521841614766254),(492,1085464278964977830),(493,1508153726515222627336964472137817251432774410576782032926),(497,136349643120727),(500,1121531562716233845),(501,968375087236792473),(502,184100796693752762126094295916772310528764757330493470),(503,1107986124989735047),(504,1121502422705234089),(505,5111781311526470793111659079794718),(511,4990062077574350768635548357705758),(519,529874911100267618438054412318),(523,80273610948686),(524,136353804386393),(526,83571004612638),(530,76171182144862937689702554),(531,1121523865061097655),(543,869295345141883040),(544,37783212016547849459695664),(545,106115221553213),(548,7932924193449306013726),(550,819754099772031030),(551,579414275845580450235606695966),(552,34156139297176353083998225),(553,5111778835648273911822929759649822),(555,1135041812513890484),(556,1026940026482163865),(559,8781713157805388939419),(560,1121521666105114777),(562,8892402606353935581350),(565,76171219038350535755694252),(567,1071985919098724522),(570,609139950353463655903572353054),(573,1670904189016703036),(580,1108019114164297941),(582,343046003067754202944054055705417078210760),(584,1135043461781430389),(585,76171477310752275358351477),(586,307039356319737415769300418588),(590,886438216774531133957932179486),(595,132503232192542),(596,8818340900586088874014),(600,8006783227888810475654),(604,869296444452053116),(605,9187573042176412975271),(607,15705358563),(608,16577749207),(609,136355885244595),(611,136355885326525),(613,309521584107469918509283385369),(619,98967724851368),(627,8929034874177625145458),(638,2170413444786730120627591636467718),(641,8633945522390900760714),(651,623997044508990752148120076468),(652,1117024664621465768),(653,1080992019110232232),(654,16174817440),(655,1117024664621220008),(661,1080992019110232231),(664,66526426415129),(667,8781442908838773792903),(671,698138216188919838),(674,85222285762590),(681,74355690216364875241873438),(683,29319845686895725909377038),(685,74357535124988017478656210),(686,139104060186717),(689,139101173817437),(693,1135039063399416012),(694,75264708902361479146422302),(695,1080994218401956012),(696,15973671095),(697,1135039063399170220),(706,129205234163866),(712,1121523865061089449),(713,76171477328801312108126391),(715,5132053817309384619113814988881950),(718,465521374342761220692191174795),(733,41875712513946505816584229485754523815),(741,623996742166819328860989325481),(742,124806650757288),(744,1026921332368310440),(746,9076892587632847634610),(748,1139516820946280621),(751,9335156008563756302517),(752,1135043461982863540),(753,1117027414004367540),(754,1135041812513849524),(755,76171477328801312108085426),(758,127008492937391),(773,1094503917571219669),(775,8892402596458196713614),(779,68725718106141),(780,69521647212432485109850214),(788,1139544860908757171),(789,1094496769738989703),(790,1089974476131958952),(791,15436529766),(794,511825890622937902013159709788298550116382),(796,36574175471427834488602680),(810,2028448957264014187361744988487686),(811,68915892971992665942253714),(812,66526426882078),(813,15089887040847405711394),(814,37783396497491139636985912),(815,3481969),(817,3547423),(818,68915413320611904489603206),(819,12214599711),(821,9335151511563211866284),(822,3481873),(823,76473561182700541968744619),(824,3547409),(826,3547417),(827,3547421),(830,129204361674894),(831,14499591230488700059682),(833,75264709168105197135134887),(834,3914970574576588225931615683215390),(835,2941263),(836,133606636503223),(837,9335151509361437122737),(841,70424393500982588605923350),(843,963853893275631759),(844,299615645461887275585989976086),(845,133603280724138),(847,14942313105852063088706),(848,80273610948638),(850,864790096045736000),(851,11946770579),(852,3547457),(853,1035908187906162790),(854,36574286205938771480215602),(855,1089951383434608754),(856,1080944184179867760),(857,702641815480746012),(858,15052993570294320398402),(859,1116972981198831736),(861,1071953480082833547),(862,1053922586415644778),(863,1107986124788383891),(864,8929296118144344219787),(865,1612380482799722594),(868,6752319075129434103838),(869,3514703),(871,135255702618287),(873,9076622340315030012054),(875,133606435250398),(876,626472017708697830293858042057),(877,5111781309108619257439356522528798),(882,9113777059233216716945),(883,76171477328801312108347602),(885,106114214731921),(886,11252964273515818975266),(888,1107986675685277831),(890,1121530462130938039),(891,16980091054),(893,58337607596431973335433262),(894,1053964372689502346),(895,3416427),(897,3481963),(900,1026919683100868776),(904,36574286124867380446691360),(905,9076834028190153687187),(908,71938539616460808813101120),(909,1616856045618741298),(913,76473708765689468830515373),(916,76171477328801312108126386),(917,1044962120432017583),(921,15532703509397612847192),(922,9113556364152797864000),(925,1085473625686343849),(930,133605092835482),(934,1108019114164330709),(943,1089950282312196177),(948,684627416971264024),(960,9076798001593969664135),(970,135256105345246),(987,122060556353693),(989,9003105606939358675099),(991,864771402066083904),(992,1089999759597133854),(993,963869287847886934),(994,80273610948704),(996,125903880405126),(997,106115221545133),(998,129205234172079),(999,1661896989761962044),(1000,37783212016548399215509552),(1001,810743601982406702),(1003,1135006073687965820),(1005,1117027414004408500),(1044,79172421288017),(1047,9298249016208954138736),(1050,1135041812513841332),(1051,1508768004824498224),(1055,9298249001915302977622),(1073,9298276032309361516649),(1075,589328374592853538113527865511),(1081,8929224051753341321418),(1082,3383655),(1083,1117019159009239136),(1084,1117024659184681049),(1085,783720353071489158),(1086,3449209),(1088,3088753),(1089,1697919188905623600),(1090,1094503914685259949),(1091,614091105974070521880817033383),(1092,98967590600734),(1094,71938207539045836545974441),(1095,36574286124865180886564896),(1096,13872496542763753201752),(1097,16577749175),(1098,139104060408001),(1100,133605831098551),(1101,3481959),(1102,7121289990348647784615),(1103,1026940026280878283),(1104,3023183),(1105,1108019111345447062),(1106,9076626847213594812551),(1107,133603280740522),(1108,1071953480082710663),(1109,12987016787981636935697),(1111,8892118868581959295122),(1112,133602676392070),(1114,279807093713012229090033926223),(1115,36574175493949131160223792),(1116,309521583996834513706558095408),(1117,1121502422503882782),(1119,626472924587557009096680284206),(1120,74357719601440902302064815),(1122,3121505),(1124,963850593868234838),(1125,1071984816164249742),(1126,3514721),(1127,3481935),(1128,1085473625417785504),(1129,1134987379708313724),(1130,2028448957264014187371642338213922),(1131,133605160050886),(1132,968375087236792470),(1133,3449175),(1134,2089306092920087586909012038434833),(1135,3383639),(1136,3088727),(1138,819735405792378934),(1139,8486321992267675230262),(1140,139103523545288),(1141,1117010367546597430),(1142,7121271975400785174695),(1143,3416445),(1144,2454458798891753094050231674617904),(1145,7896075762191498395694),(1146,74356022203704008348475417),(1147,9298028306845622304814),(1149,16980418748),(1150,74357904041833097692495926),(1151,133605831139506),(1153,1491118),(1154,1004406082742042763),(1156,1661872248267030542),(1157,12617859211),(1158,106115221569709),(1159,139101174382746),(1160,12617924747),(1161,770195809622556718),(1162,1071985915743035558),(1163,100067639132328),(1164,129758144315567),(1165,1085473625686343855),(1166,623997044508990752148858577112),(1167,9335169527061367455961),(1168,3383631),(1169,135256105378014),(1170,34155733468823776454246414),(1172,2744607),(1173,31435871735624143372337174),(1174,9335169526511208620205),(1175,64680778336666088837922830),(1176,133602945056918),(1177,1040432130981970062),(1178,1573038),(1179,13208413754460270542886),(1180,614090803520588094463159877662),(1181,819684821075894287),(1182,1076481271315136687),(1183,614091106047893552814687125672),(1184,8781519474430888452238),(1185,103366375415978),(1186,106115154485418),(1187,136905708314808),(1188,1107986675685073043),(1190,9076626847213796335785),(1193,3383659),(1194,309521584070648513799190675530),(1195,1116994424628682904),(1196,122056126128203),(1197,3449203),(1198,88521089155216),(1199,6494024117452704669832),(1200,34156139382775536759210026),(1201,3383667),(1202,3039601),(1204,12416622746),(1205,343045836914227490310899186801359693742110),(1206,12617859219),(1207,1135043453391888414),(1208,3416435),(1209,255044967790932805512935505942),(1210,1860050425496748082),(1211,1612380482732572742),(1212,1139547061408850093),(1213,4125982268361875063055970429058071974445375538),(1214,16242229475),(1215,14020088509751603503133),(1216,1071985919098314891),(1217,1071985919098216587),(1218,9335169527061367193780),(1219,13872496541113814548536),(1221,36574286156395326617550880),(1222,13577312602189237452817),(1223,1139543212648267957),(1225,1121502422503899308),(1227,122059885199499),(1228,14020088509751939129404),(1229,12987588770973440737312),(1230,139102986403957),(1231,122060556353683),(1232,1071960626908471438),(1234,1103514963975757970),(1236,9150688575525389566132),(1237,1612416766616289350),(1238,8781690634857772007529),(1239,139104597278913),(1240,71939646493174924548374592),(1241,14020088508102268911676),(1243,9150449786876590481433),(1245,13577366650333239574576),(1246,3449191),(1247,9076798001593969860743),(1248,1026942225639637192),(1249,614091106047893552814687387848),(1251,1053964373361049804),(1252,8781442908838840983698),(1253,9150449853405299318936),(1254,1697914241036337190),(1256,13872496542762007986201),(1257,6789194545579405934697),(1258,1053911039865626654),(1259,74357940890290749482926144),(1260,616568497505117774933978185928),(1261,1035929630799093894),(1262,1121502422705299616),(1263,106115020226720),(1264,130857387671735),(1265,132506655113399),(1267,133602945089690),(1268,106114483306650),(1269,114852565094406983399596124),(1270,119311374540934),(1271,12987016787981636993041),(1273,1094496769738989718),(1274,9297942706013082640430),(1275,9076892583234264277146),(1277,2535581007851665260734022372622370),(1278,122059885224090),(1279,72542670448848202592682128),(1280,74357719601440902302318792),(1282,13356005721448725102666),(1283,29319698144468883111936022),(1284,869298094524833945),(1285,1121530463204991160),(1286,16443154602),(1287,299615645461932312132019552281),(1288,1108019665061036215),(1289,13577312604388663763017),(1290,35063091988392191936053318),(1292,1080994218401956011),(1293,3514711),(1294,9076843037038742798425),(1295,1589814654229102662),(1296,29319698112943136233275424),(1298,13577312604388730871887),(1299,1094503914349478027),(1301,846772947549085830),(1302,132504104575136),(1303,1139544861915447469),(1304,106115221397657),(1305,9298023808193931911324),(1306,13208413754460270772294),(1307,122059884806237),(1308,9076667379610442604710),(1309,1117010367009726510),(1310,824252201505603735),(1312,98416425255046),(1313,309519165923820841466545766479),(1314,74357424237336549335089320),(1315,85221816000646),(1317,1139532212565377168),(1318,9335169527061703000269),(1319,869298094457725081),(1320,74357719601440902302064809),(1321,74357424408490929508499590),(1323,136902150955161),(1324,103365502804107),(1325,9335137994166387744913),(1327,6936804533563976482933),(1328,9335160520411197120690),(1329,9076838516946374041750),(1330,37783211944482009621430304),(1331,16510730455),(1332,74962330103191562487824414),(1333,135255702692062),(1334,129207516233867),(1336,534854176828931903333271257224),(1337,133605831139509),(1338,1860035030454779926),(1339,614092617278964055144869986470),(1340,9335106441478050889866),(1341,139101174317210),(1342,12617924765),(1343,129205234016395),(1344,134706416558269),(1346,12886081569),(1348,129205569691802),(1350,8634076146573316931722),(1351,133603012305062),(1352,8966117537701804040339),(1353,1121502422705299632),(1355,74357977810813690886922390),(1357,136904970133726),(1358,1121521666105204940),(1361,9187586561773535764633),(1363,139103993299117),(1364,139104932823221),(1365,1089974476131958954),(1366,1040432681274695830),(1368,9187586568370605449397),(1369,100617461932186),(1371,1121523315305275561),(1372,8781438389294415822982),(1373,1914088672081821738),(1374,869298094457921712),(1375,8523422700980582056135),(1377,130307027779789),(1378,12987016787981905403921),(1379,134702322565274),(1380,34156139337730741036646417),(1383,14020088512500852293692),(1385,1026942225639629000),(1386,1099011915781652655),(1389,968374537145409671),(1390,136354006221005),(1392,34156139369260888915304480),(1394,1080994218402029740),(1395,1589832797848731696),(1396,34155991763778151360233489),(1397,1107986675685179443),(1398,4827778044664619290737872855204008),(1399,1089988771796639923),(1400,9187586561773535764649),(1402,135255299653752),(1403,1139540460714762419),(1404,132504104665261),(1406,9076847545038497456278),(1407,623996741945458426917663637672),(1408,7121276478999942758446),(1409,76473302901280606988681389),(1410,74051171081433012991623218),(1412,73148203404935173378293899),(1413,132507124932784),(1414,13577312602188029493265),(1415,74357719596934553090179206),(1417,7084360468456138932288),(1418,8486466149785069477952),(1419,12416622762),(1420,1071958427885191337),(1421,1860043827621675046),(1422,9335142472474495918250),(1423,76473561178222231981219978),(1424,1585315452715008030),(1425,1071952930192703630),(1426,833262149740863630),(1427,131947905556497),(1428,34156139337730740969537553),(1429,6420169582762187407393),(1431,29319698108434585984573454),(1432,67404403669590202182320266),(1433,36574175471427282584936465),(1435,12986944725439192760337),(1436,9076856557736384053414),(1437,8929070910122409279634),(1440,76473413374559122804301996),(1441,56630687883294),(1443,100065357152390),(1444,1071985919098699951),(1445,1491040),(1447,1491022),(1450,76473413581726355199271084),(1452,1121502421899878560),(1453,36574175493945280184918033),(1454,1085466478122491934),(1455,36574175493918340942077969),(1457,74357719596934550540116103),(1460,3894579199952133019351631326871566),(1461,41875732796355807458372374231394975911),(1462,74055598786443448806809630),(1463,16443154571),(1464,8523400168137091833995),(1465,12987016787981905813536),(1466,13577348635934797389872),(1467,16979935389),(1468,139101174431920),(1469,139103053611038),(1470,139104932954293),(1471,135255903936667),(1472,1094503917571219657),(1473,1139547607875846313),(1475,75264635363083714307678375),(1477,36574175471404740851736593),(1478,299615645461891783585207615510),(1479,279805582297415733729370046486),(1480,62127843434526),(1483,309521584070576445756906119185),(1484,70125667395880630466052160),(1487,74357940746132125396033566),(1488,76171182144862937689718954),(1489,71939498851661743459262606),(1490,69520060747404500412448832),(1491,1116991675178483832),(1492,7121276479000144109688),(1493,911200038324734293855363924016),(1494,8781713157805590683803),(1497,36574286124867378299011097),(1499,698126668229484574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c10acbb30f45 0x70458f83390b7e 0x3ac3b382a103ba 0xc4e17c82c10f62) (w 0xdc626184710c8d 0x10dc21d837d1381 0xd4c1b384ec8727 0x1a8427984f50f52)) (q (w 0x21f408484970c12 0x112c3d184ab0dc2 0x1e9c32383930f42 0x27407587670542) (w 0x19443d880130f5a 0xa1c142833f12da 0x79c19c81270ad2 0x27a41728371130a))) (q (q (w 0xbe40f98313114e 0xd9e16082b71112 0x49c1b385bf0429 0x229c4c281e70672) (w 0x3ac3b382a10626 0x222417c82c10f62 0x25e210ac1f3056e 0xc4e17c81c3114e)) (q (w 0x27a41728371138d 0x121c44a856903c6 0xbe41608313042a 0x7cc32882b71112) (w 0xe340f88526842b 0xf943bf847d0106 0x23bc32f85a9020a 0x1c9c396895312c6)))) (q (q (q (w 0x1e943c9879d0e4a 0x20e00987ad0a96 0x1e5c04185310c0d 0xcfc4b587a90afe) (w 0x3ac3b382a10f56 0x1ec400987ad013a 0x27a43d9865103a2 0x1ebc4b782e50496)) (q (w 0x20e16082f9114e 0x27a43d98bb70f45 0x20c2be800083e3 0x1eaa041c1f10f66) (w 0x27ac25985490082 0x258c47785a70c62 0x112c30387250e4e 0x10607587670542))) (q (q (w 0x1044189c37d08d1 0x1043d084370876 0x25bc0f8808308e2 0xb943d7824b050e) (w 0x27407588a713d2 0xb043d880130f5a 0x1063d9865105f2 0x1dfa041c0010f65)) (q (w 0x2d7a0f8c1530c2e 0x20c0f8874b0432 0x1e5c19c87ab0a96 0x1040df81dd0386) (w 0xbe40f982150f66 0xadc3d687b11112 0x3ac3b380130582 0x20e4b7821a8083))))) (q (q (q (q (w 0x15b439487b10f5e 0x6ec0df82030ba2 0x15f4313809d0f4e 0x1ea42bc87ad0682) (w 0x70e02089350afe 0xf344dd83271641 0x186c32d843d0d6a 0x17427984f709f2)) (q (w 0x1c144a988cd0e16 0x1f042e385c90a4a 0x1e742df8a110f5e 0x152c3cd87a50f26) (w 0xa84313896b0f56 0xbb4172405d813a 0x1cdc2d386330496 0x1494380895312b6))) (q (q (w 0x63c04841f1896a 0x88c3a581090d42 0x1d0c09e86a90652 0x79405586330efe) (w 0x279c44c82ed0606 0x1740f887af114e 0x1e6c07587670542 0x1e7c2bf87a90682)) (q (w 0x1eb42be87ab0a96 0x1760e889350af2 0x1a82048c5530411 0x8560c781f38212) (w 0x22640f280ab0122 0xd0412c88a713ce 0x2cc07d810e8157 0x92c03a803f05d6)))) (q (q (q (w 0x87c1118043071e 0x258c19485230b4e 0x4f4354867712a6 0x18cc3bf87430e6e) (w 0x1e943c982ed0606 0xc5407587670542 0x1d2a01fc1d10a96 0x197c350820500f6)) (q (w 0x12a4104871f0b3a 0x25b412582850b4e 0x1f0401f82e505d2 0x1e6c04e80ab0f5e) (w 0x15f43d585790f5a 0x24d43cf857f0f52 0x88c1e7403f80ba 0x1a8403d874b028e))) (q (q (w 0xa1425482090b3a 0xa8417282e912da 0x1eb43cd80eb0ece 0x1e7c2be87ab0af2) (w 0xde43d1405d926a 0xa140da861b087a 0x4f43d6854b013a 0x2ce3cd80eb0ece)) (q (w 0x2440c7810905e1 0x7943bf80b305d6 0x16fc02e82ed0606 0x2c5c4b58889007e) (w 0x1eb43d587a90386 0x15e42be83410afe 0x10449a809d0542 0x12c178403f8c4e)))))) (q (q (q (q (q (w 0x82c010828505d6 0x22240df81e51342 0xfc020893504e2 0xe7430a837680bb) (w 0xfb43d640b3813a 0x129c0f38229050a 0x25f416482e50426 0x6fc16c88a70166)) (q (w 0x24d404e80eb02ee 0x43e02e803f0082 0x112c30383c90e61 0x1d2c56d81470f42) (w 0x1eb405182370d42 0x84c0fb821b053e 0x164c3d7826312de 0x1d9c15087a9097e))) (q (q (w 0x189c3cd809d01d6 0x7240e381bb0f62 0xf9453a41c3926a 0x18242dc82198e4a) (w 0x13c422584f3067e 0x2b6c01387a10e56 0xa7c05e80a30d42 0x71c0e481c30322)) (q (w 0x1d9c15082e505ce 0x1ec449a809d01d6 0x174444482bb04e6 0x1e9c01f805d021e) (w 0x98c3d7403f8082 0x7dc101805d88ea 0x24d404e82e5053e 0xf6c3d6410f8082)))) (q (q (q (w 0x84c25381e70452 0xba412782c90422 0x24d43d385d1037e 0x9c418288888387) (w 0x814035870a843f 0x1674350807b0e96 0x15e425487ad0196 0xba43d4897d0386)) (q (w 0xb640df80b30f3e 0x93c12b82850ba2 0x27407587a704b2 0x1ecc10f8041126a) (w 0x1654322406b807e 0x101424a40b38b2e 0x107c25583ab021a 0x2334507832901ca))) (q (q (w 0x1cbc354867511be 0x18d41ad87310e4a 0x1ea43e085190c72 0x1e743d7833f09e2) (w 0x112c04e82a10f4a 0x1e8c0a587ad0f62 0x43607587671112 0x12fc1f286930e55)) (q (w 0x2cc0868a610b72 0x1e84107844b0426 0x7c01387b1163e 0x1a842b6827315b6) (w 0x28c05e828b1112 0x43c0df81c70392 0x87c03582e505ce 0x1e6c49a803f0f66))))) (q (q (q (q (w 0x3ac3b382a10082 0x174105403f813a 0x24d40d881ab013a 0x1e82020c03f057a) (w 0x1a8456d805d8d32 0xb9c14f80a3017a 0x27407587670542 0x1eb416287b10356)) (q (w 0x1e7c2bf87a90af2 0xfc15e89350082 0x1f045828b1e80d7 0x92c12c86db0f5e) (w 0x15f415081c700d6 0x1ec42bf87a909ea 0x1042bc87ad058a 0x1ae01f82bd126a))) (q (q (w 0x15bc35683bd1339 0x26143d787c10496 0x1ac4b588a705ca 0x5c40b9809d0542) (w 0x1ea427a83410afa 0x1eb416287b10afe 0xaf449a80410af2 0xed4240406b807e)) (q (w 0x18e2059c56f0c82 0x1e8a086c44b06ba 0x16ac39088cd16e6 0x4343d0836d07ca) (w 0x16fc0598643090e 0x1ebc3e0813d0d5a 0x96414382dd0efe 0x24410483070496)))) (q (q (q (w 0x3ac3b382a112d6 0x6c40d58171013a 0xd042be86510f36 0x15fc3d484f50f3e) (w 0x15e43d682c50f62 0xfc15e89350082 0x2b6c224409180d6 0xb6c14f80bd00ba)) (q (w 0x1e7c0358091038e 0x15e42bf87ad0f52 0xb1449a87b10082 0xa8401f81ab057a) (w 0xfe04e80eb0ece 0x10601f80eb0551 0xd1c1398a190c89 0x1760db851f05ae))) (q (q (w 0x1a449782f5169d 0x15fc277820f06aa 0xcc404e80410f52 0x1ec422587990186) (w 0x22ec02e87a10ece 0x18c3d981c9037e 0x240c01d813b065a 0x1ae075803f075e)) (q (w 0x1ac0d58b5505ad 0x3ac0df81c91176 0x4ec19689030076 0xfc03187b3075e) (w 0x191c23885b480d7 0xb5c16485cf0682 0x74c020862e8123 0x25b412f809105a2))))))) (q (q (q (q (q (q (w 0x1ac58b82e905ca 0xcc4481809d01d6 0x1ecc1d7813b065a 0x1e02020c03f00c6) (w 0x19440258b4707ea 0x25b4105820904be 0x240c58b82e905ca 0xebc09d832d0662)) (q (w 0x121c5d98b4a80d7 0xed43a24091824e 0x2cec04888950ade 0x10407587670542) (w 0x18c3d9866b0b7e 0x240c01d813b065a 0x178a048c03f075e 0x2ce335898515ca))) (q (q (w 0x1ec4170825d0121 0x240c07589570392 0xda42774091807e 0x223a087c4bf0682) (w 0x23fa0e1c45507ba 0x41c4818b47021e 0x1740e3809105ce 0x274020806b0392)) (q (w 0xcb403187b301d6 0xebc481803b0276 0x9cc059405d807e 0x1ac0e4866b00ba) (w 0xec04e80eb12ae 0xebc09d832d1206 0x10401f80630f66 0x173c1a0838880bb)))) (q (q (q (w 0x1ae165862d0592 0xcc4481805d05a2 0x1ecc1d7813b065a 0x176020803f00c6) (w 0xcb4198806b1205 0x18c3d983af0276 0x1740d58041007e 0x255c5a082d68083)) (q (w 0x1ecc02e81ab0082 0x4ec031803b065a 0x3ac01f83af1206 0x1c941418b1a807f) (w 0x13d43e086050d5a 0x1ebc2df81990f32 0xec17e866b0bae 0x2de411685d9122e))) (q (q (w 0x240c01f80630f66 0x17dc53b4041875e 0x49c020840f0f52 0x16fc0fd81f70f62) (w 0xbf433585d7067e 0x72411685d9122e 0x1d2c09d8b4b07ba 0x18c3d98b790466)) (q (w 0x240c01d8199007e 0xd544d64041875e 0x1e842228a071316 0x1ec40938a770bee) (w 0xcfc2df81fb03ee 0x245c17e866b0bae 0xf740e4822d0bb2 0x8cc3a5813b1696))))) (q (q (q (q (w 0xfc03187b316f2 0xebc481803b0332 0x1763cc80410502 0x1f042c789650b4d) (w 0x9f402e862f09ea 0x1ebc5a583dd0082 0x72433585bf0bae 0xbf401d81990f32)) (q (w 0x8b42ec89170426 0x1ecc5bc82330e96 0x240c1d7803f00c6 0xdbc2c640418f62) (w 0xec0cc871f0cbe 0x17610983af1206 0x2d2c56486010d09 0x151c259805d0b4e))) (q (q (w 0x121c2be87af08e6 0x19ac12582550a92 0xba417286450c8e 0x6643d88041141a) (w 0xbf409d81270076 0x8b42ec89170426 0x1ecc5bc82330e96 0x240c1d7803f00c6)) (q (w 0x121c0ea8b4a8083 0x1045be8aa90a92 0x8cc11689170e96 0x1ecc5bc85d90426) (w 0x18c01d8199024e 0xfc1d789030276 0x176c208861e8077 0x1b743e089748083)))) (q (q (q (w 0x50c23984ab008a 0x229c3d782e9007e 0x121c172824b0076 0x17424f877e80bb) (w 0xe1c30e85bf0c76 0xec2f7803f087a 0x12a41f6406b96f6 0x24d41098229031e)) (q (w 0x45c350833703da 0xec01f81010226 0x1d9c06680f68123 0x1a8421987a1088e) (w 0x1dfc02e810908da 0x18ec3d685d10122 0x14541bf838b0b7e 0x1ac213861f0a1e))) (q (q (w 0x25b43d387a912fa 0x93c04f88a708e2 0xec2f782e905ca 0x55a02ecb7b007e) (w 0x2a4c089806b81ea 0x118c3958935066e 0x174285862306fa 0x17bc01f87a716f6)) (q (w 0x1e8c17482e50076 0x197c512879e80bb 0x2463e085a70e3e 0x1ebc2b2855f0f5a) (w 0x27627985490496 0x1eb42e885610121 0x2741a9850f0a2a 0x1e9c21384f30f46)))))) (q (q (q (q (q (w 0xec45387af007e 0x176c2df82e50496 0x17432485490c8e 0x151c2b740918f52) (w 0x3c45b6847903ce 0x1e6c49a893d0ca6 0x2a4a04ec2e9007e 0x269404e833700d6)) (q (w 0x1e9c1a3845b08c6 0x229c4b682e50bde 0x17432486470076 0x122c1ca406b807e) (w 0x12bc255804307a2 0x233450985230a4a 0x1c7c390865f0e06 0x1eb43d587c10b4e))) (q (q (w 0xd4c1d185650abe 0x1e743d3814300d6 0x92c3d7803f0f4a 0x191c2ed85bf05ca) (w 0x1ea402e86490a92 0x1dfc01d88a712fa 0x1ae3d18091087a 0x86010801f0539)) (q (w 0x1d2a035cb7700d5 0x1eb409380f51652 0x1e5c00983371526 0xdf43d1872b126a) (w 0xd4c2858623087a 0xec2f7803f0f4e 0x9c216836a8123 0x2adc0c5829d09da)))) (q (q (q (w 0x157c2e8833f0a1a 0x1ac04883470ad2 0x191c32485db0a92 0x1e9c45382e500ba) (w 0x17601d85ef007e 0x194c277842b13d9 0x15fc2868ab7003e 0x1bdc0c1829d1266)) (q (w 0x17418083051112 0x1ae01f803b0bde 0x7c350804f0901 0x18fc10582090ca2) (w 0xb74213861f0366 0x60c14c829d014a 0xc0418288890dee 0xfc01d85ef00ba))) (q (q (w 0x23344f787a28123 0x5045868715013b 0x1a8403c874b0446 0x6cc104801f0f3e) (w 0x1dfc17e879b09e6 0x29416787ad060e 0x1bdc0c18299053a 0x17418083051112)) (q (w 0x10f401f803b0bde 0x274390409f8122 0x1d2c3e081410b4e 0x13c03c8919013b) (w 0x27208bc43d0f5e 0x45c104867d045e 0x1dfc17e879b0d42 0x1ebc16787ad060e))))) (q (q (q (q (w 0x92c14e80a5151e 0x222437b81830532 0x1ac3d48301060a 0x18f42df8091087a) (w 0x17bc01f809f0c3a 0x11fa035c05d0076 0x35410889a50ca2 0xa740528a8f0042)) (q (w 0x1ac01f803b0532 0xb7404f861d0c7e 0x1bdc44481830532 0xfc02e8301060a) (w 0x145a02ec03b0bde 0xfc5478299049e 0x1ae02e803b0bde 0x424780870efd))) (q (q (w 0x1ecc043c9350f46 0x276350805d0123 0x27e12c824f0bc9 0x45e175804b1341) (w 0x115c44488a70156 0x174209809f0bde 0x17bc30e8a0d0076 0x1ac04e81830d42)) (q (w 0x842035c03f0076 0xd8414c41d5831e 0x104c22b809f02ee 0x1e9c03581a50c3a) (w 0x17401d85ef007e 0x1a0c009893480d7 0x7b62f7818f032a 0x1dfc3d1848f0001)))) (q (q (q (w 0x22240d9833505f6 0x93c49a8013036a 0x17bc30981ed0532 0xd0a102c03b007e) (w 0x8144998209094e 0x840f68299049e 0x1ecc01d85ef007e 0x1ac1c3861300ba)) (q (w 0x8165ae83d883db 0xf542c4804d0e15 0x1eac3e0874b0a96 0x82c104857d00f2) (w 0x13cc3d4851b0366 0xec01f8a8f070e 0x1434444404d8f5a 0x1e7c10281b5009a))) (q (q (w 0x1ac309805d0f66 0x93c14e81ed0d42 0xec01f85ef0532 0x1a8402e87b3010e) (w 0x7b404e404d83da 0x1e8c09a8b36813b 0x1e7c26d86f9119a 0x17443a580330f82)) (q (w 0x1e9c14d81d904b2 0x10f401d85ef007e 0x4d6009879b0af2 0x87e44488af05d5) (w 0xeea131c1010645 0x98c3bf848f006a 0x1ecc2f787a3043e 0x4d4148857900ba)))))))) (q (q (q (q (q (q (q (w 0xfc5c381910f52 0x5fc0d7809d0c26 0x1ac27981ed0d42 0x136a01ac04d0076) (w 0x1ebc3e0804d8e36 0x5fc035c24b04b2 0x2224102821f0066 0x13cc506803b007e)) (q (w 0x1ea42f7861f0b7e 0xfc01a84270a0a 0x12a4108409d8076 0x840c782090176) (w 0x4d601d85ef007e 0xd2444480ab0bc9 0x109c30f851b141a 0xec2f7803f0afe))) (q (q (w 0x45c17240ab80ba 0x7b60f286ba822f 0xd2428d819116e2 0x17bc3298117013e) (w 0x2ac09a86a100ba 0x87e01d8035013a 0x281431883a50d3d 0x197c38187371426)) (q (w 0x6f438f89630d1e 0x1ea43e081f10b4e 0x1ebc19f83fd1182 0x1e8c1258259013e) (w 0x1e943ce821f022e 0x1a8401e81ef0bde 0x74401a80ab026a 0xfc01987ab0a96)))) (q (q (q (w 0x1eb402e87b30076 0x1ac3d441bd813a 0x13cc0bf8191022e 0x17bc0de8621036a) (w 0x27405581350d42 0xec01f8033006a 0x1c2c111898c80d7 0x136c0ec88750e96)) (q (w 0x1ea412c82910f82 0x5fc0c881170f46 0x18840da879b09e6 0xcc03585bf0dea) (w 0x1eb401d85ef007e 0x27405581350d42 0x174410e406b806a 0x1a84035803b0f4e))) (q (q (w 0x2b44ea406b826a 0xd3417685730fa2 0x16fc2f283d505d2 0x1a84310874b0096) (w 0x84c0d9822f0f3e 0x8441058069003e 0x5c401a805d0f66 0xa64125829d151e)) (q (w 0x8143d6803f0bde 0x1ac0b9803b0306 0x1c7c44d849c813b 0x1f0420685a70ab6) (w 0x1e7c27985bf0bca 0x15f4213861f0f52 0x92c04e86510afe 0x60c54782990f5e))))) (q (q (q (q (w 0x17bc01f806b02e6 0x1ae01a805d0076 0x152c04481f503e1 0x11fc3288ba10f56) (w 0xbb416e8a81081a 0x2a4c3d785e512fa 0x6cc3d48a8f0532 0x5cc0b88ab7035e)) (q (w 0x1743d985ef007e 0x16fc00987ad0f2e 0x24d41a784f30dea 0x27601a803b00d6) (w 0x9c043c0870d41 0x1ac02e87b30157 0x13c422f833e815b 0x2a3c14e89e9015a))) (q (q (w 0x146c05d809903ce 0x17bc14c809f0692 0xd3c02e86f5007e 0x24d400980350076) (w 0x17bc329809d00d6 0x65404340ad8076 0x222417c88a716d6 0xfc3d380ad128a)) (q (w 0xec02e87b30bde 0x27403589350026 0x146c2bd89c6815b 0xd241a68415081a) (w 0x2514444890d013e 0xd3c04e80ad0ca2 0x1ac49a80130dea 0x17401d803f006a)))) (q (q (q (w 0x2dac0c58888806b 0x1e9c00982f905ee 0x17601d85ef007e 0xd4035c2570221) (w 0xd601d803f0bde 0x27601d82570d4d 0x2e82056c25705c9 0x24d4227801305f2)) (q (w 0x424350818f0312 0xec449864d007e 0x1b2205dc09d05d6 0x2ec37b8301060a) (w 0x7c52340bb8076 0x27241088889045e 0x27437b8301060a 0x45e00f853e8223))) (q (q (w 0x114c3d581f50111 0xbe43d68ba109ea 0x84449a87970026 0x4443d982f3022e) (w 0x1ea43d780bb052e 0x19342fc88930bea 0xd43d8803b007e 0x2ee17582ed013a)) (q (w 0xa6414d802503e5 0x27401f803b0176 0x1e43a540bb85d6 0x44610982230412) (w 0x4d633e857d1305 0x1d2c58683d51211 0x1d20dac06900f2 0x14a429182ab0a9e)))))) (q (q (q (q (q (w 0x1c2c35489530652 0x1d2c0a08b0d0e2e 0x1e4c0da8209045e 0x7bc01a87b10f4a) (w 0x4443cf803d033e 0x12020dac03b0306 0x194411780670936 0x19e108820900ae)) (q (w 0x127415880d10ecd 0x1c2c35488750652 0x1d2c0a08b0d0e2e 0x6d41c6806700f2) (w 0x44409a87ab0f82 0x29ec3cd877f0f3e 0x13d44be803b0306 0x19e01a87b10f52))) (q (q (w 0xac43cf87c10219 0x3543b3867d0f42 0x19c35080a90042 0x27401a87b10f52) (w 0xfc14e8a7b0f36 0x20da033c03b0306 0xf5448c83c70a92 0x1d2c027833f06aa)) (q (w 0x1e7c35088c10e56 0x7c10981b3045e 0x24cc2bf81d300d2 0x27401f829d00ce) (w 0x372033c03b0306 0x1d2c586835d07aa 0x84c11784f50f3e 0x82c3d487a100d2)))) (q (q (q (w 0x19342fc85fb0422 0x60c10287ad00ce 0x1e9c18383050ba2 0x96417680350f62) (w 0x2ec16e803b049e 0xcec09383f280cf 0x195c105864d053a 0xd401f87a70622)) (q (w 0x93c12c82ed013a 0x1143d5410d8076 0xf543e885490a96 0x44402780790e96) (w 0x11043d541118f3e 0x1d2c212822307aa 0x84129864d1126 0xbec3cd81110d42))) (q (q (w 0xbb401f8171021a 0x19c4b787b305ba 0x1eb401a82590f5e 0xec05d824f040a) (w 0x1a82086c09d0f3e 0x44432681418042 0xbe40f2879b0416 0xfc3d3810d0ba2)) (q (w 0x25bc3d982ed013a 0xd412c87af00ce 0x2ec12782050f5a 0x152c478410d8076) (w 0x1ea410987ab0223 0x43449982090cfa 0x92c3d882050f5a 0x19c4b787b3049e))))) (q (q (q (q (w 0xec05d82590f5e 0x185c567410d806a 0x6d62d389630e6e 0x1ea4019877f0f82) (w 0x60c0c885d101f2 0x19c3d9896f021a 0xd43d8803f0f4e 0xb7412582ed013a)) (q (w 0xec05d82590f5e 0xec0c4808680cf 0xfca043c7b3013a 0x193414e87a30286) (w 0xec01f897d1742 0x1dfc01a89350026 0x109425981b4821b 0x4c3d8810d0af6))) (q (q (w 0x1ebc4b787b3126a 0x13c2086c77f006a 0x17e414e809d0156 0x2055c03f0076) (w 0x1ea40558651146e 0x169c2d487c107ca 0x152c319873712c6 0x21c08687ab067e)) (q (w 0x1ecc4b787ad0ba2 0x1bdc00982fb05f2 0xb743d78067126a 0x1e9c05d824b04b2) (w 0x617680350076 0x1ea4033c4f50111 0xbdc3d688890316 0xbb401d801305f2)))) (q (q (q (w 0x19a043c5c102fe 0x44a140678b82 0x2d7407840898076 0x4c49a85790002) (w 0x13d43d680ab8112 0xb9205dc0350f62 0x101c0d1410d8002 0x26120a1c54b13d6)) (q (w 0x2de40d1c0b303ce 0x1cdc44881430f66 0x1c7c4b1865f0e4a 0x1eac3e085a70d5a) (w 0xfc3d287930f3a 0x229c3d780350f62 0x92c044803b0002 0x2ec05587ad021a))) (q (q (w 0xa74068841c8287 0x224432c87a10bf6 0x6a42c5870f10fa 0x84c4c285d10a92) (w 0xfc3d38b7912f2 0x445380350f62 0x1eb408680890076 0x1e6c0a180bb0156)) (q (w 0xd545c883c6836b 0x1944219879f00da 0x15020dec03b0bf6 0x1e820e9cba103ce) (w 0x1e5c0e98659037a 0xec3d380f50cae 0x1eb404e80350f62 0x22441f28335087a))))))) (q (q (q (q (q (q (w 0x24844b1887d0b52 0x1ec401f870b0e1e 0x13544be87af006a 0x22401d8001114e) (w 0x2ac3d6810d0496 0x2260da879b0286 0x40a1c03f0669 0x6f61ea879e836b)) (q (w 0x84c07a858f0e96 0x1e9c3cd8089036a 0x2ac3d6810d0076 0x25c3a540898176) (w 0x17442a089c9045e 0xfc3d380330afa 0x4174809d0076 0x19fc0ad4033926a))) (q (q (w 0x136c51a854f002a 0xaac157889b11e2 0x169c356871f064a 0xc5401987ab0f82) (w 0x43412580890642 0x25f405d80ab0f5a 0x9ec3d2879309aa 0x229c3d780350f62)) (q (w 0x2ab200ac03b0002 0xec01f8933022e 0x12c0a04089813a 0x220a04bc03b007e) (w 0x1e7c30182131722 0x1d9c279844b066a 0x9c06687a109da 0xfc0ca829d01aa)))) (q (q (q (w 0x17e400080350f62 0x2ae01d80150f52 0x2ee2a4854b14d1 0x24d401f8b790121) (w 0x24d405581f28123 0x2ae04e82e90112 0x229c19f80150f52 0xa62086c03b0002)) (q (w 0x24d40c88205049e 0xec2fc803f0026 0x45c05587ac822f 0x2ae00a87a90002) (w 0xfc066841d0309 0x6f42c641418076 0x1e9c10980f50e96 0x1b042a480910076))) (q (q (w 0xba404489350af6 0x12cc2d3871f0cbe 0xec45387af0156 0x1eb408682e50496) (w 0x400a87a9022e 0x6540a0829c8123 0x258c39280910d42 0x92c05584b30b4e)) (q (w 0x45c3d6810d05ca 0xfc00a87a90bf2 0x1ebc04e80350f62 0x5601d8001114e) (w 0x11cc2a3889316fd 0x25bc17485bf0c8e 0x445387af002a 0x2352048c0350076))))) (q (q (q (q (w 0xf1402c83a906ea 0x2484045808d078e 0x162c38b870b0ce2 0x1e7c0368b9f1722) (w 0x244326857b0f52 0x44c2e8877f033e 0x1d2c4bc81270a92 0xcdc32286470f2e)) (q (w 0x84c32b80f50346 0x1e4c3ce87a716f2 0x16fc04e803f0f4a 0xba43d885c30b8a) (w 0x544b782e5049e 0x401a88a70f5e 0x82202cc5830076 0x193404b81a3042a))) (q (q (w 0xcc2c1824f013a 0x24d404482e512fa 0x544b782e900b2 0xd401d88a70f5e) (w 0x68c4e440918002 0x2244be80330122 0x2742c18059126a 0x25bc172824f05d2)) (q (w 0xd445387af002a 0x272200ac03b0002 0x4c25389350af2 0xba412780150f5a) (w 0xec04e800105ca 0x9405186a08003 0x14417082990536 0x56000803b007e)))) (q (q (q (w 0x1ebc02e80870f61 0x8843d140338f66 0x12ec2df8035887a 0x12fc01985cb0b6e) (w 0x9435081cd0f56 0x1bdc3d982ed0536 0x22240c582fb0efe 0x77c101893505ee)) (q (w 0xa64000801505ce 0xce01f803b0c9a 0x17843d88b9f01b5 0x14e444c879f00ba) (w 0x29c0e787670f42 0xcc004894901a6 0x1eb4444818b0f52 0x24d437b801305ee))) (q (q (w 0x5fc10180bd03be 0xfc14c829b05ce 0x193400a80010076 0x77407a82a68067) (w 0x80c49a8013066a 0x112c038405985b6 0xfbc06a87670f42 0x15ec35087a90f3e)) (q (w 0x16414e80bd039a 0x77412387ad0c9a 0x93c32b87970026 0xcd407a874b04ae) (w 0xcc00082db007e 0x26ea044c03b0f4e 0x2e440c040919142 0x13b43cf806d06aa)))))) (q (q (q (q (q (w 0x1ecc4b7821b0f52 0x1643d7864d0376 0x6cc3cb82130f5a 0x95c1278657048e) (w 0x1e9c07a801303ba 0x416d803f066a 0x1ec4044833f0f56 0x2cc01d803304b2)) (q (w 0x93c12c87b10112 0xcd40ee80130076 0x401982db007e 0x55c250811e80db) (w 0xc02380d9153a 0x1c43cf404781da 0x2a6c3d087a900e3 0x11c35081cf01aa))) (q (q (w 0x104c07684570172 0x1b4311861d087a 0x91c3cb874b0366 0x1eb40ee865701ea) (w 0x19440098335066e 0xb6c1278259002a 0x16414e80bd04ae 0xec3d380010066)) (q (w 0x1212023c64d007e 0x2564294406d871a 0x1bcc50d86ff0846 0xd7427984d90df2) (w 0x643e087a10372 0x1eac3d4879f01aa 0x7ec2bf8a2b0ba2 0x11c49a81bf0392)))) (q (q (q (w 0xb6c02c829d017a 0x193400a803304b2 0xec01f87a70ca2 0x174200cc0010376) (w 0x63c01082991196 0x11e12b82e68067 0xfc3d380330d42 0x71c0df80190076)) (q (w 0xce00a8001126a 0x11e00a80470075 0x188c243843d0689 0x15242a587b30c92) (w 0x1c8438188cd0a4a 0x40dd803f0e3e 0x1641f485a680b3 0x40e487ab007e))) (q (q (w 0xac45c540598f5a 0x1d2c0a380590f62 0x1744253822f0f5a 0xa64107824b049e) (w 0x11c350818f0042 0xcc46087a90f82 0xfc3d380a90ece 0x6fc3cd80190076)) (q (w 0x72419f87af038e 0x114a019c001126a 0x6fc0dd87ad0166 0x1ea42f780010392) (w 0x6e2023c03b0bf2 0x11c253820f002e 0x95c2e882930d42 0xec01f87a7049e))))) (q (q (q (q (w 0x40e381bf0032 0x2262a2829680b3 0x22242538183041e 0x6fc00c803b007e) (w 0x80404440978002 0x226000803b007e 0x27646f8b430841 0x39430380b114bd)) (q (w 0x51c04e86730e4a 0x1d9c3a582b10896 0x83c05e80cd046e 0xec01f818f052e) (w 0xbc449a879b0032 0x40e380970157 0x25e49a82e70112 0x71c01d818f05e1))) (q (q (w 0x27439240b18002 0x1d9c158844b0c0e 0x28c12486a105de 0x2c414b820f017a) (w 0x114c0b9866b0b7e 0x22404b87ad008e 0xfc3d3805905ce 0x6fc3cd80190376)) (q (w 0x1e842f787b1038e 0xcc2fc87a90bf6 0x449a81c90076 0x1464055888880b3) (w 0x6417380891196 0x449a81c7037e 0x270a044c7b10f52 0xf1c29283cb0a92)))) (q (q (q (w 0x1be437986cb0dfe 0x1a43cf849d06ba 0x174402388cb0a26 0x1642798089049e) (w 0x17ec3d487a10f82 0x1e9c01985f90bde 0x6fc00c81bb0076 0x449a81c90f56)) (q (w 0x25bc183877e8067 0x1c941948607027a 0xac4225809d0d46 0x1ea43d882130ece) (w 0x17bc05e88a9019a 0xa6414b87a10bf2 0xec01f818f15b6 0x1ebc49a879b0032))) (q (q (w 0x401982db05da 0xca404e86a280b3 0xbb4183877f027a 0x112c3cd82b10426) (w 0x22601d85ef0f62 0xbcc32e8487133d 0x112c04480978f66 0x32410787670562)) (q (w 0x6405e8295014e 0x1a8401982ed0f36 0x449a81c700b2 0xec2f787b10c9e) (w 0x27657f846a8113 0xc0422987ad110e 0x1e9c0c181f71112 0x7240df80190376))))))))) (q (q (q (q (q (q (q (w 0xec2f784d50002 0x112c32780968157 0x25e01d85ef0f62 0x6ec4a9806d0a51) (w 0xb44e9406d8002 0x19cc39280e70c12 0x1dfc444813d00da 0x112c04b83070602)) (q (w 0x2243b381f90562 0xa5c05e80a70192 0x193c2f787b10156 0x6fc3cd803b007e) (w 0xb7c16d82ed0f56 0x71c02c86a10066 0x449a81c90f82 0x10f45a1892a805b))) (q (q (w 0xfc30e861f09e6 0xbfc3bf813d07e6 0x2f4444830104ea 0xa6c3b3817f0306) (w 0xfc01680a90532 0x71c0df879b0076 0x24d401982db05da 0x34c46c402d8002)) (q (w 0x2260c8829880db 0x1e8401687a90bf2 0xb6c02c86a100da 0x71c01d803f0066) (w 0x1752016c001126a 0x2a3c14d819100e6 0x72401682590bea 0xec01f8935038e)))) (q (q (q (w 0x2734448402d8002 0x4c3d6841d09ea 0xd425d4033805a 0xd601d803f151e) (w 0x62c3d480330f62 0x16fc3bf87b31112 0xbec17e82f70966 0x16f42dc82ed03be)) (q (w 0x1cc35082e70192 0x69400a829b02fe 0xec01f85f5151e 0x172019c02d0002) (w 0x54173802d05fa 0x166019803b0bde 0x1e7c1ae8b911271 0x17e42fd87a90f42))) (q (q (w 0xcd410982e7002a 0x4c3d6803b007e 0x5602c817f005a 0x1c9443a8b43126d) (w 0x1b43d086591122 0x62c0c487a90d42 0xbf417b896f1112 0x1643d8801503be)) (q (w 0x401d803f02fe 0x1ebc01680130f5a 0xf9c4fd40158066 0x108420f863306b6) (w 0x1c9439388df11de 0x107404b8891055a 0x1e7405380c90ece 0xb400987ad0f26))))) (q (q (q (q (w 0x1ec42fc87a9017a 0x25bc3d985fb0f42 0x28da02cc03b0bde 0x23bc20f8acf07ca) (w 0x2244392872711be 0x16435080cd083a 0x1ecc4b78889033e 0xbb416f82fd05ee)) (q (w 0x1ebc00987ad0002 0xa5c05e864f0066 0x17e43d4802d121a 0x17ec3d085ef0f62) (w 0xec01f80150532 0x1e7c5c889728067 0xb400987ad0f46 0x3343b3844b024e))) (q (q (w 0xb9c19b80a30d42 0x1ea43d887a10066 0x17e42f785fb017a 0xfc00a8299052e) (w 0x140a00ac02d0076 0x1e9c2e881bf1512 0x4170802d007e 0xffa019c03b002a)) (q (w 0xfc3d38657008e 0x96401680130032 0x62400082db049e 0x5412b86a10066) (w 0x50c01640478076 0x166000801505b6 0x4c3d6841d00e1 0x3d43a580470f2e)))) (q (q (q (w 0x2f41f787a7005a 0x13bc3d480d50f42 0x6401f829d004e 0x5412b86a10312) (w 0xcc02c81b30076 0xd3c21e8070812f 0x13bc3d480970f62 0x2f406a80270f42)) (q (w 0x1eb400c803f053a 0x95c35081890026 0xcc0d980470f2e 0xb402c80f50e96) (w 0xce01d87a7002a 0x196427a8ae90f45 0x1ea43d887a1024e 0x17e42f785fb066e))) (q (q (w 0x84c07a874b0066 0x1e9c00a82db00b2 0x1eb4000803b007e 0x174200ac02d0026) (w 0x17e414d829d0316 0x11e171802c8067 0x17e43d440598f3e 0x25bc043821b0532)) (q (w 0x22243d985cb0f5e 0xfc17383d705fa 0x4c3d681bb0076 0x1440e081c7005a) (w 0x400a81cd0f56 0x114c3d440718bfe 0x1eb40dd85f90166 0x7040e6802d0026)))))) (q (q (q (q (q (w 0xec1278259002a 0x2c3a043c00105b6 0x1f0445a40978316 0x1e7c04b87a909ea) (w 0x1e9c2e880590032 0xb6c12780bb067e 0x7343d582590f5a 0x70420d8071010e)) (q (w 0xb400980150006 0x1662ff803b0002 0x21e01d825900e1 0x2de43d480830f65) (w 0xec01f81a90316 0xb400987ad0376 0x17fc0008015039a 0x2582041c0870f5e))) (q (q (w 0x1eb40dd84f50f82 0x7343d5802d0026 0x1e7c0238001002a 0x10bc4cb4047810e) (w 0x11c3d484f10862 0x174405d8083053a 0xfc3d3824f05b6 0xb400987ad0032)) (q (w 0x17fc3d580550382 0xec02c87a10bf6 0x540e68087067e 0x362023c0710002) (w 0xd3c14e80ed0856 0xcdc2e881b30352 0x1662f782e71526 0x62c01a85bf0d05)))) (q (q (q (w 0x113c3bf87b300ba 0xb6c17d82fd0532 0x17bc329805905da 0x70402880470f62) (w 0xc00481cd038e 0x640168013002a 0x1e9c01f803b0002 0x5628b834e8003)) (q (w 0x17cc53340198a22 0x282c22b8622805b 0xd616885eb0a1a 0x73a01fc47b0b4d) (w 0x11e0f1857f0a5e 0x284202ec30105cd 0x1543a24071958e 0x343b4408380a2))) (q (q (w 0x1ddc00387770016 0x19443278b62810f 0x2c00386bc812f 0x25b2054c855001a) (w 0x1c0b240ab837e 0x17342f340b1801a 0x105a05cc2c1057a 0x20ac006800b000e)) (q (w 0x36e07681568177 0x18942308a4b0c8d 0x191426885650b2a 0x39619a8245066e) (w 0x2c003816505c9 0x134c2ee8709001a 0xcd411d873b01ca 0x193423240e585fa))))) (q (q (q (q (w 0x4361ef835281cf 0x58c0b280e71325 0x159c005800d000e 0x39416882cb09a2) (w 0x39c345859a81cf 0x39432686110c1a 0x59419682e481cf 0x1c24005800d000e)) (q (w 0xb44165856709a2 0xbf42ca833901ca 0x1f4c45f83d8822f 0x1c0b2816301ce) (w 0x13442b3800d0016 0x45c07282d10596 0x45e17e82e481cf 0x159c226831901cd))) (q (q (w 0x39416882c10596 0xb0418c844c81cf 0x50607282cb05a2 0x9fa0a1c2fd0c89) (w 0x8d42bc81479616 0xb4416581410fa6 0x2fc3b9414181ca 0x296c52540bf818e)) (q (w 0x191430a85a10672 0x8ec0bc80e505a6 0x19240738141061e 0x31e0738141061e) (w 0x2c00680070f89 0x1db406087fa81cb 0x4cc3ac40bf817e 0x2c00740e7825e)))) (q (q (q (w 0x39642280e48283 0x2c00680070d55 0xc2c19b415b90a6 0x61600684e68303) (w 0xfd44fe839308fd 0xe1c46b4189894a 0xe0c46b41b586fe 0x13842ad41b986f6)) (q (w 0xd4c569874d11ae 0x27f42f98745036a 0x6f61fa84a508fe 0x1e8a0ecc5f51471) (w 0xf042b941f18256 0x7d6160829883e7 0x1e8a102c50d15e1 0x22210ac815062e))) (q (q (w 0xc743d140898c9e 0xc5c000421b8fc6 0x88618e8000843f 0x82a111c2330671) (w 0x229a11dc2e5050a 0x99a122c2f90382 0x8e419c424984b2 0x9f60bb89ca84cf)) (q (w 0x29da140c1c916ed 0xb9a141c4e91196 0x734485429381fa 0xa9e1fc899e852b) (w 0xaa658c8b1705b1 0xde2155c13f01c5 0x141450542ad827e 0xac62bc8652855f))))))) (q (q (q (q (q (q (w 0xb262e982cb0c3d 0xb3e320838511d1 0x283a169c5cf0c8d 0x2fc3d042e387a2) (w 0x2ce419f84ec85df 0x7740f3854285e3 0x1aec4548a4085e7 0xbd60c88aad0532)) (q (w 0xc66341826f16d5 0xc8e13982710c89 0x2942192c6bb1661 0x2982193c5f9036e) (w 0x167a194c5f504a2 0xa621a1c50707c2 0x1362135c26b04e2 0x14b4439434586b2))) (q (q (w 0x13c17943598bb6 0xd9e0df85d086b7 0x1aea1b7c18f0649 0x1efc0e3810106ae) (w 0x24d410f881906de 0xdbe327894906af 0x22921bac1c714b1 0x98c05d43778c9e)) (q (w 0x105c1158231038e 0x27bc25783d3105a 0x98e1bb864f1292 0x2b244dd804f0e31) (w 0x6a440f821107ba 0x1b8c07c865f0462 0x1efc13181c70202 0x87c1bb8819104a)))) (q (q (q (w 0x25241b78213126a 0x87c41142638c9e 0xebc131844506df 0x1d4a1bfc12702b2) (w 0xdfe075837f043e 0x1c0058163053d 0xe0e32785d1001a 0x47a1c2c10501f1)) (q (w 0x47e18180f903c2 0xb9c17581df0621 0x7860f182e883bf 0x207c49b835d1021) (w 0x24cc134817f1036 0x1efc0e380790422 0x1b7443a893506ee 0x1e1c222848f0956))) (q (q (w 0x252410f88251046 0x53c3278127075e 0x25a40ef431186fe 0x854075831086bb) (w 0x6bc08f85d08623 0x187407680ef053a 0x193c16389470c3e 0xdfe134881e81df)) (q (w 0x4045b7811f0d49 0x109c30f87bf035e 0xa6407680e9019a 0xb1c4a488190536) (w 0x6cc21340e98c9e 0x71c07780f908ae 0x24d41bb87bf0202 0xb1c4a4881906ae))))) (q (q (q (q (w 0x3a412782590c9e 0x87c1d7831102b2 0x1a0c5b786a481d3 0x844134822f0452) (w 0x71c03c820d1266 0xb1c4a483770f7e 0x3a4077c9350c9e 0x3a6188821f075e)) (q (w 0x1d7208fc2db0415 0xc46593875507a2 0x18c01d831b1019 0x2640ee89e88077) (w 0xe2e5b7800a80c7 0xe564a08ba304fd 0x60c1f8822d023d 0x1f2c32789470ba2))) (q (q (w 0xf742228868823f 0x2b121cec4ad0956 0x215c3eb848f02c2 0x209c1e1875b0f1a) (w 0x2e9c27384c50f8e 0x93c08f888d0ba2 0x47e3e5864f04b2 0xb94175832f1391)) (q (w 0x47c14c8163038e 0x884009805b06ee 0x193c01d82bf1292 0xe8e074815502a2) (w 0x195c13f43a59696 0x8843f187cb111a 0xafc4a48845049e 0x60c10d43a78c9e)))) (q (q (q (w 0x1f1448882f701ca 0xa6c14c890d019a 0xe9415f8949074e 0x3a632780e90746) (w 0xb9a10dc50d09dd 0xd721d1c1190226 0x27a1aec3a308da 0x7741ab409f882a)) (q (w 0x3b414e81af0ba2 0xb1c57a861f0c3a 0x27c12b864f0bfe 0x44c08c82e9075e) (w 0x1114131409f81d2 0xddc1ba800f0d6e 0x4641d78127126a 0x27c075814f01d2))) (q (q (w 0x3ba04fc3af04ae 0x27c0ac83af043e 0x1e40e3837e81df 0x11143df84ab02c2) (w 0x208c3c3882106ee 0x205c3de880f104a 0x3bc075821f126a 0x96412b809f02b2)) (q (w 0xebc0748487024e 0x1efc0e38934813f 0x11b406682eb043e 0x27c1ae89490536) (w 0x27e1d780e90c9e 0x884009811f00b5 0x544327894902aa 0x3be04f803b057e)))))) (q (q (q (q (q (w 0x16c10081c71571 0xbac06682210026 0x2524077829b0532 0x27c01d82bf08da) (w 0x85404fc0e90c9e 0x4661d38b4a81df 0x25241f782211225 0xbe419680e51696)) (q (w 0x46417582e705ee 0x3a404f80ef08da 0xe1c233409f8c9e 0x3a630f861d0822) (w 0x832077c51506a5 0x1db208cc1bf0452 0x1dba08fc2a30566 0x1d9a0a7c2a3136e))) (q (q (w 0x30e20d80bf0186 0x5661178183041d 0x193c0c186d3041d 0x83632786f082c3) (w 0x1c22058c00b0161 0xe0a10ac23d0486 0x193c14d82c30572 0x61642c8184847b)) (q (w 0x73a0f0c30503c1 0x78424180550a6a 0x191c17386490986 0x2ddc24f8307020a) (w 0x19441cf854283c3 0x98e0b182988487 0x2ca151c0070016 0x2dca159c2e9039a)))) (q (q (q (w 0x8f215cc3d115ce 0x1414311423d8ba2 0xc140e082e8858f 0xd5e2e88a44865b) (w 0xd7600585d100b9 0x506003800d0281 0x4721bfc26f0e11 0xa8a05bc499016e)) (q (w 0x98a08ec64f0e12 0xb0c531426382ce 0xa4e12b82928547 0xb94488820d02c9) (w 0x6dc0d584e88587 0x26121d1c6510c9e 0x3435943a595ee 0x1ac21d3c00b000e))) (q (q (w 0xea60058007001a 0x1e1a1d5c5d30c39 0x193c15143b5825a 0xeee08087be8547) (w 0x1c221dec1dd0161 0xbf447d80b30482 0xf0e18787228783 0x18c0f3846d1129)) (q (w 0x476006811c8793 0xf360688a7107d5 0xf3e0b98177048d 0x2904084832d00b1) (w 0xbf416188fb019a 0xf6e32782bf1292 0x8841efc01300b5 0xf9e0758b7907c3))))) (q (q (q (q (w 0x14741f4c22100b5 0xfb6075833705fa 0xa740d483c90fa5 0xb0c12c81a307b6) (w 0x884009805b079e 0xf9c1f68155065e 0x193c07589031292 0x11e417942c3926a)) (q (w 0xb6c52242f39512 0x13442b88a010a82 0x4742e6834b099e 0x194432782f705f2) (w 0x83448880de8697 0x1f0c47d809e8793 0xbcc12786510ba2 0xcdc19a85710792))) (q (q (w 0x194432789490696 0x24d448182bf0586 0xbce1cf816c813f 0x11641d883490799) (w 0x2e842a3846f0b3e 0x25f45bc833505b6 0x9640d481af035a 0x3441f5829d0546)) (q (w 0x5d40b886510c9e 0x6b615f8a310dd6 0x73412181f300ad 0xbf4009816d0212) (w 0xafc4a482f302e2 0x2b220b6c64f07de 0x8843a787ed1476 0x1f1408482b2839b)))) (q (w 0xfa41d28549039a 0x2a3c14e80ed1546 0x9040d981a90792 0xcdc19a81270426) (w 0x2044a481ad02da 0x5cc0b883ef0dd6 0xb0c48182bf013e 0x4fc9350c9e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,30),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1974465),(10,5111783788617652241584205526917300),(12,41875732796355807495099205003278450857),(13,13023964328121953026096),(16,1107986675684991111),(21,41376724596111582761792540675497115783),(22,16309403863),(24,279798327856874156190974746638),(25,8523422683936205406358),(26,76171514204268461733347497),(29,2064566),(31,37783212025555599678210098),(32,9335174032859011391672),(34,1090000867967975594),(35,1076490618572988554),(38,35063091988392191935791142),(44,338959124974589823007688276789603698098310),(45,1135039060446134318),(46,139100369076378),(48,4787153802823830210221431613161610),(49,106115221528730),(50,71939498851666691194478760),(51,309521584070648513799190446118),(53,1107986675685212307),(54,968375087236792467),(56,74357904041833650334351514),(57,116009685147786),(58,247603725590029681966163705866),(59,12322888959833724805134),(64,11678122127),(65,133605092581515),(67,810742502202212376),(68,8523400165938068603055),(72,12359881541468409167920),(75,8523413698176957669511),(76,106115221553325),(78,41875712501565594377366083961204605096),(79,14966702233),(80,97867944616083),(84,1053941280395296874),(85,103365838479507),(86,103366375325843),(88,1026919682631098536),(89,626472622208523650349258932396),(91,7859033637662647066764),(92,5111776360068914171997680402055340),(93,98967590600782),(95,963870386016215063),(97,819738700904062999),(98,12618090908207934595091),(99,139104932995265),(101,56826339641450344322777230),(107,1121528811319910573),(109,977369640295653520),(110,1661872248266997774),(111,95667310641286),(113,37783211944479808718897181),(114,98967590600800),(115,79167052046361),(116,75264709168094750700929176),(117,1515673),(119,9187528012779088347305),(120,1071960077219782826),(121,1139532765811146906),(122,8412584592956965920913),(124,8412539549813128274074),(134,8892357580805304287377),(135,609137230049166236582979879047),(136,2535600817009057893946719939739696),(138,529896368500471543287483908110),(139,139101174382762),(140,1071952930192629902),(142,68916999794653686249390248),(143,1116992773347090489),(154,1058470168991416459),(157,1491104),(160,8412526040113757683728),(161,139104597409985),(163,72846562092705195218010280),(166,134705946468527),(167,1116998270905163831),(172,8781474434036165386382),(173,1035926881885814886),(175,9335133493863080468661),(176,71939314339182260773896334),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,103365838323851),(183,95117554827398),(190,122059347935325),(192,1139516820946329760),(194,1089970077414260850),(196,9076892584333305659542),(198,1139547611231781084),(203,1121502422369697965),(204,16107618416),(205,8929246549407895470222),(206,8228225254555254980759),(209,626472622208523650349258932401),(210,1108019111345447047),(218,133606300901577),(220,133605092892873),(222,1094502817858248858),(225,299616552525231891382341410833),(226,309521584107469916310260129817),(229,1062978716488294539),(231,1053937981860438154),(233,76171182144862937689759914),(234,8781474434036232470663),(236,8965986915168185295014),(239,9298023803246062305434),(240,139104865337501),(246,8781501455634198216843),(248,52780920479773),(250,9187586540330844307622),(258,9187586561223779950761),(262,1004403884255756423),(266,8892357563211104788625),(267,972865490711134356),(268,1697973063901700118),(269,75264709141078649420980390),(270,11946770571),(271,65),(272,47),(273,869298093920878737),(285,71938023076108698876502186),(286,68916999790144038502604950),(290,1094480824605450379),(292,134156727763127),(294,1085473625686335657),(297,788223404620783751),(303,1089971177462849682),(305,9076626847211648532614),(307,869298093786661009),(308,1085463728873414798),(309,1107989424464371878),(316,309521583812322013329930559513),(318,1116998273120706712),(319,71939498793112749145948328),(320,139103992930461),(321,5030646720749273539746775398924430),(329,103366375219347),(330,15772123275),(338,103366039625875),(339,133605562744979),(340,74962182331078939604500632),(341,37783211944479808718872601),(342,37782916796574629366046745),(343,1121530463808970936),(344,135256105271471),(346,2028399433919380983149711151349784),(348,34155991763780352463994912),(355,9187586566722344911032),(356,9187586567820849717429),(358,37783212016548400826384464),(359,76473450493250893776396464),(361,1139547611231649980),(362,9150404799260976144438),(369,299615645461932311582263738393),(375,963870386016665623),(376,9076888082933775646886),(378,74357719596911461265703087),(392,131951059804241),(393,1117012018828206232),(396,41875732796355807458372374231394967719),(399,129207516151947),(401,139104060121269),(402,71939314343690258917744806),(403,8781690634856899731625),(404,1139544311555612853),(406,139099832008843),(414,819738705199775883),(415,16242262243),(416,16040878255),(417,8892402627246401388689),(418,13208337187768711635017),(423,1121523865061171383),(424,9335133471322622255264),(427,609136020975578996987898724520),(428,42041886293353041827052630464945422550),(429,8781708622316568699019),(430,76472970630176207940042891),(431,1393961290683698279873004679899624454106644509),(432,74357350450360254094172295),(435,8412539554761400475816),(438,74357424408490929508499599),(439,16644571256),(440,9335169510015715664027),(441,106115221594272),(442,103365838348427),(443,8228076619822955438215),(444,37782916796574629366071325),(447,1103507265045233832),(449,68916999790148436817674390),(450,1026921331764297885),(452,134156727894231),(453,1103507264575438987),(456,129204563075226),(457,609135416291474911569611686038),(458,589328374592826514866429067406),(459,869298094524981417),(462,871584749912597875665628561425),(465,1040455773703315625),(467,8412526040113757782044),(468,8855464075063215849584),(469,9187586567821923385525),(471,1573046),(474,7084252339176946802719),(476,74054860457265503704383520),(477,7084256874667915132992),(478,1026919682966642856),(479,995390086119030925),(480,5132063721132004198080261823799468),(481,76473708765689469166059693),(487,1080963428250927248),(491,8633945521841614766254),(492,1085464278964977830),(495,138551418535982),(496,16913014958),(497,136349643120727),(500,138554572808366),(501,968375087236792473),(504,1121502422705234089),(523,80273610948686),(524,136353804386393),(530,76171182144862937689702554),(531,1121523865061097655),(543,869295345141883040),(545,106115221553213),(552,34156139297176353083998225),(555,1135041812513890484),(556,1026940026482163865),(560,1121521666105114777),(580,1108019114164297941),(582,343046003067754202944054055705417078210760),(584,1135043461781430389),(585,76171477310752275358351477),(600,8006783227888810475654),(604,869296444452053116),(607,15705358563),(608,16577749207),(611,136355885326525),(613,309521584107469918509283385369),(619,98967724851368),(638,2170413444786730120627591636467718),(651,623997044508990752148120076468),(653,1080992019110232232),(661,1080992019110232231),(667,8781442908838773792903),(683,29319845686895725909377038),(686,139104060186717),(689,139101173817437),(693,1135039063399416012),(695,1080994218401956012),(696,15973671095),(706,129205234163866),(712,1121523865061089449),(713,76171477328801312108126391),(733,41875712513946505816584229485754523815),(742,124806650757288),(744,1026921332368310440),(748,1139516820946280621),(751,9335156008563756302517),(753,1117027414004367540),(755,76171477328801312108085426),(758,127008492937391),(773,1094503917571219669),(775,8892402596458196713614),(780,69521647212432485109850214),(788,1139544860908757171),(789,1094496769738989703),(790,1089974476131958952),(791,15436529766),(810,2028448957264014187361744988487686),(811,68915892971992665942253714),(813,15089887040847405711394),(815,3481969),(817,3547423),(818,68915413320611904489603206),(819,12214599711),(821,9335151511563211866284),(822,3481873),(823,76473561182700541968744619),(824,3547409),(830,129204361674894),(833,75264709168105197135134887),(835,2941263),(836,133606636503223),(843,963853893275631759),(845,133603280724138),(848,80273610948638),(850,864790096045736000),(851,11946770579),(853,1035908187906162790),(854,36574286205938771480215602),(855,1089951383434608754),(856,1080944184179867760),(857,702641815480746012),(858,15052993570294320398402),(859,1116972981198831736),(861,1071953480082833547),(862,1053922586415644778),(863,1107986124788383891),(865,1612380482799722594),(871,135255702618287),(875,133606435250398),(876,626472017708697830293858042057),(882,9113777059233216716945),(883,76171477328801312108347602),(886,11252964273515818975266),(890,1121530462130938039),(893,58337607596431973335433262),(894,1053964372689502346),(895,3416427),(897,3481963),(900,1026919683100868776),(904,36574286124867380446691360),(905,9076834028190153687187),(913,76473708765689468830515373),(917,1044962120432017583),(921,15532703509397612847192),(922,9113556364152797864000),(930,133605092835482),(934,1108019114164330709),(943,1089950282312196177),(948,684627416971264024),(960,9076798001593969664135),(970,135256105345246),(987,122060556353693),(989,9003105606939358675099),(991,864771402066083904),(993,963869287847886934),(994,80273610948704),(996,125903880405126),(997,106115221545133),(998,129205234172079),(999,1661896989761962044),(1001,810743601982406702),(1003,1135006073687965820),(1005,1117027414004408500),(1044,79172421288017),(1047,9298249016208954138736),(1050,1135041812513841332),(1055,9298249001915302977622),(1073,9298276032309361516649),(1075,589328374592853538113527865511),(1082,3383655),(1083,1117019159009239136),(1084,1117024659184681049),(1085,783720353071489158),(1086,3449209),(1088,3088753),(1090,1094503914685259949),(1095,36574286124865180886564896),(1096,13872496542763753201752),(1097,16577749175),(1098,139104060408001),(1100,133605831098551),(1101,3481959),(1102,7121289990348647784615),(1103,1026940026280878283),(1105,1108019111345447062),(1107,133603280740522),(1108,1071953480082710663),(1109,12987016787981636935697),(1112,133602676392070),(1115,36574175493949131160223792),(1116,309521583996834513706558095408),(1120,74357719601440902302064815),(1122,3121505),(1124,963850593868234838),(1125,1071984816164249742),(1126,3514721),(1127,3481935),(1128,1085473625417785504),(1129,1134987379708313724),(1131,133605160050886),(1133,3449175),(1134,2089306092920087586909012038434833),(1135,3383639),(1136,3088727),(1138,819735405792378934),(1139,8486321992267675230262),(1140,139103523545288),(1141,1117010367546597430),(1142,7121271975400785174695),(1143,3416445),(1144,2454458798891753094050231674617904),(1145,7896075762191498395694),(1146,74356022203704008348475417),(1147,9298028306845622304814),(1149,16980418748),(1150,74357904041833097692495926),(1151,133605831139506),(1153,1491118),(1154,1004406082742042763),(1157,12617859211),(1158,106115221569709),(1159,139101174382746),(1160,12617924747),(1161,770195809622556718),(1162,1071985915743035558),(1163,100067639132328),(1164,129758144315567),(1165,1085473625686343855),(1166,623997044508990752148858577112),(1167,9335169527061367455961),(1168,3383631),(1169,135256105378014),(1170,34155733468823776454246414),(1172,2744607),(1173,31435871735624143372337174),(1174,9335169526511208620205),(1176,133602945056918),(1177,1040432130981970062),(1178,1573038),(1181,819684821075894287),(1183,614091106047893552814687125672),(1186,106115154485418),(1187,136905708314808),(1188,1107986675685073043),(1190,9076626847213796335785),(1193,3383659),(1194,309521584070648513799190675530),(1195,1116994424628682904),(1198,88521089155216),(1199,6494024117452704669832),(1201,3383667),(1204,12416622746),(1206,12617859219),(1208,3416435),(1209,255044967790932805512935505942),(1211,1612380482732572742),(1212,1139547061408850093),(1213,4125982268361875063055970429058071974445375538),(1214,16242229475),(1215,14020088509751603503133),(1216,1071985919098314891),(1217,1071985919098216587),(1218,9335169527061367193780),(1219,13872496541113814548536),(1221,36574286156395326617550880),(1223,1139543212648267957),(1227,122059885199499),(1228,14020088509751939129404),(1229,12987588770973440737312),(1234,1103514963975757970),(1236,9150688575525389566132),(1237,1612416766616289350),(1239,139104597278913),(1240,71939646493174924548374592),(1241,14020088508102268911676),(1246,3449191),(1247,9076798001593969860743),(1251,1053964373361049804),(1252,8781442908838840983698),(1256,13872496542762007986201),(1259,74357940890290749482926144),(1260,616568497505117774933978185928),(1261,1035929630799093894),(1262,1121502422705299616),(1263,106115020226720),(1264,130857387671735),(1265,132506655113399),(1267,133602945089690),(1268,106114483306650),(1269,114852565094406983399596124),(1270,119311374540934),(1271,12987016787981636993041),(1273,1094496769738989718),(1274,9297942706013082640430),(1275,9076892583234264277146),(1278,122059885224090),(1279,72542670448848202592682128),(1282,13356005721448725102666),(1283,29319698144468883111936022),(1284,869298094524833945),(1286,16443154602),(1287,299615645461932312132019552281),(1288,1108019665061036215),(1290,35063091988392191936053318),(1292,1080994218401956011),(1294,9076843037038742798425),(1295,1589814654229102662),(1296,29319698112943136233275424),(1299,1094503914349478027),(1301,846772947549085830),(1302,132504104575136),(1303,1139544861915447469),(1305,9298023808193931911324),(1306,13208413754460270772294),(1307,122059884806237),(1309,1117010367009726510),(1310,824252201505603735),(1312,98416425255046),(1313,309519165923820841466545766479),(1314,74357424237336549335089320),(1318,9335169527061703000269),(1319,869298094457725081),(1321,74357424408490929508499590),(1323,136902150955161),(1328,9335160520411197120690),(1330,37783211944482009621430304),(1333,135255702692062),(1334,129207516233867),(1337,133605831139509),(1339,614092617278964055144869986470),(1340,9335106441478050889866),(1341,139101174317210),(1342,12617924765),(1343,129205234016395),(1344,134706416558269),(1346,12886081569),(1350,8634076146573316931722),(1351,133603012305062),(1352,8966117537701804040339),(1353,1121502422705299632),(1355,74357977810813690886922390),(1358,1121521666105204940),(1363,139103993299117),(1364,139104932823221),(1365,1089974476131958954),(1366,1040432681274695830),(1368,9187586568370605449397),(1369,100617461932186),(1371,1121523315305275561),(1373,1914088672081821738),(1374,869298094457921712),(1375,8523422700980582056135),(1377,130307027779789),(1378,12987016787981905403921),(1380,34156139337730741036646417),(1386,1099011915781652655),(1389,968374537145409671),(1390,136354006221005),(1392,34156139369260888915304480),(1396,34155991763778151360233489),(1397,1107986675685179443),(1398,4827778044664619290737872855204008),(1399,1089988771796639923),(1402,135255299653752),(1404,132504104665261),(1406,9076847545038497456278),(1408,7121276478999942758446),(1409,76473302901280606988681389),(1412,73148203404935173378293899),(1413,132507124932784),(1417,7084360468456138932288),(1418,8486466149785069477952),(1419,12416622762),(1420,1071958427885191337),(1422,9335142472474495918250),(1423,76473561178222231981219978),(1425,1071952930192703630),(1426,833262149740863630),(1429,6420169582762187407393),(1431,29319698108434585984573454),(1433,36574175471427282584936465),(1437,8929070910122409279634),(1444,1071985919098699951),(1445,1491040),(1447,1491022),(1452,1121502421899878560),(1453,36574175493945280184918033),(1460,3894579199952133019351631326871566),(1461,41875732796355807458372374231394975911),(1463,16443154571),(1466,13577348635934797389872),(1467,16979935389),(1468,139101174431920),(1472,1094503917571219657),(1473,1139547607875846313),(1475,75264635363083714307678375),(1478,299615645461891783585207615510),(1479,279805582297415733729370046486),(1483,309521584070576445756906119185),(1484,70125667395880630466052160),(1488,76171182144862937689718954),(1489,71939498851661743459262606),(1490,69520060747404500412448832),(1491,1116991675178483832),(1492,7121276479000144109688),(1493,911200038324734293855363924016),(1494,8781713157805590683803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dba0b6c2f904cd 0x1d9a0d6c1390266 0xea20a5c1390296 0x115441841cd90ae) (w 0x44c32441f38ee2 0x90e05881168483 0x502133c8fb0ba2 0x115443741418eb6)) (q (w 0x123c3c842a38efa 0xf4443c42b390de 0x7ce25584ad03e6 0x4de09b81490ecd) (w 0x4dc3a581330e8d 0x4de15e88d08267 0xcca161caf50e11 0x5dc1e142398472))) (q (q (w 0xcce17c888485e7 0x29121a4c5f914d5 0x3cc577434b81ea 0x41424f87b705ce) (w 0x10ec0148a5281e7 0x10b42764029853a 0x17d438480b8874b 0xd3423440b9856e)) (q (w 0x17d42dd81d88753 0x139425f43b182e6 0xa6c49882c10b26 0x5a21e1c2590bea) (w 0xd5a1e4c0d301aa 0xd5e160894701ae 0x214a1e6c24f07ad 0x2e9c2e884931122)))) (q (q (q (w 0x621ebc24f039a 0x225200cc2bd02e6 0x1c33243db88e2 0xc3c51743e78016) (w 0x10dc189843a87db 0x15844d483ec8627 0x2a5c2f1430f861e 0x6940b243ed8fb6)) (q (w 0x22640588713057a 0x160419985390652 0xb9c02885f511f6 0xca617e88a704b2) (w 0xcce1f683930c8d 0x174211fc23f0695 0x2de414d829d0352 0xf6a1a5c2fd11f6))) (q (q (w 0x229c44c82e703c6 0x27b21edc2fd04b2 0x91a1f7c027085a 0x17044cc424783ce) (w 0xff60aa876087e7 0x1a241e684e50bcd 0xd242fc8259151e 0x62c0d984e887ff)) (q (w 0x123c4f544018bf2 0x1ac435786b30d7a 0x1e341d3440591a6 0x8e617c8238874f) (w 0xf344c785591759 0xb9c52280b10c9a 0x23ec57c85d1022e 0x1142c0440785fa))))) (q (q (q (q (w 0x3b41a5440d88e6 0xbf419b85ef069e 0xf743c7440f857e 0x5bc05c44158e92) (w 0x18aa05cc7c9057a 0x17bc0fa441d894a 0x8162f5820483eb 0x30a0dec4cf0379)) (q (w 0x214c30c40c384f6 0x107e2bf88c084f7 0xd0a0afc27102bd 0x134c1c543438aee) (w 0x58632881608717 0xc3a179c0c705e5 0x294152430f82ee 0xd60b98034854b))) (q (q (w 0x1c2087c4c1021d 0x17cc0c44071849e 0xbd62bf82f48313 0x62192c6510649) (w 0x2c2c49f4019818e 0x10b60bb87228847 0x71203ac15d00e9 0x5240e1413f827e)) (q (w 0x5616080148293 0xa2079c30701e5 0x11cc17440298bf6 0x70e4a38b6a82bb) (w 0x6920e2c9470631 0x17d450841a58bea 0x107e2fc841e8633 0xbd2038c5f500e1)))) (q (q (q (w 0x17bc00c42f58bf2 0x10be2fa85928033 0x162218c2b711d9 0x2e5c469405980c6) (w 0x1abc359800f0d6e 0x11060278b088867 0x150417284d10e11 0x152c4bf4449928a)) (q (w 0x7343eb8493074e 0xd34546444d8152 0x102e37e83fb0816 0x3c35b8b5b0d61) (w 0x78c058444f8ed2 0x90e384824288a7 0x177a22fc4f515d1 0x5ec4748647149a))) (q (q (w 0xc2c1e78abc88c7 0x11960ee81ce879f 0x2de20c0c2b70301 0x114c0f183c1057a) (w 0x261447d8a7b05ce 0x3cc0ab43c185fa 0xdce15b837281e7 0x2e9a233c65f16e9)) (q (w 0x2e9a184c309061a 0x45a186c2f905ee 0x68c2b084530ba2 0x1da235c8fb130a) (w 0x774133446f87aa 0x60417e88a70672 0x11e6116805a88eb 0x3640aa844100fd)))))) (q (q (q (q (q (w 0xb6c16e82090042 0x60c14c829d04ae 0x88423c833500b6 0x2bac01f447b857a) (w 0x152c25a817f0917 0x1fcc3f480670b82 0x1fbc3f687f10fd6 0x2dd44408890892b)) (q (w 0x17042a58a3b0933 0x1fb43f887eb0fd2 0x84c11688f70fde 0x29c37e449d82e6) (w 0x10ca253c0d9014f 0x1f1446486b7088a 0x22a425380c902aa 0xb6c17d82df052e))) (q (q (w 0x16c0c186bb0416 0x127419a82ed0c9a 0xaf4110847b0bf2 0x10ce110847885bf) (w 0x11e60c1857d1229 0x10cc16f822100b6 0x10ce12b816685bf 0x1d841ce83dd0035)) (q (w 0x2104437886910ca 0x444429401b909e 0x124442f885910ae 0x21a088c24b0ba2) (w 0x52624981cd0292 0x4462e8811110a9 0x84c0ab810505ce 0x10121cec233044e)))) (q (q (q (w 0xa5c0e38107019a 0xf5c218894505ce 0x1b84477887d089a 0x282419a82270dbe) (w 0x21ac4f7876287af 0x12ac2578415091e 0x282419a823307ae 0x123c1ee82cc87af)) (q (w 0x1e243ab854b09ea 0x210c41e883b1072 0x8cc1eb8445107e 0xa5a166ca09066a) (w 0x10c40838913019a 0x3942e882e705ca 0xcd411382cd108a 0xb7c093839d00b6))) (q (q (w 0xb36110805b066a 0xacc564815107c5 0x21943b0801b0a96 0x213c420886f10d2) (w 0xcd41098233059a 0x6e110805b024e 0x6fc0a4875b0161 0x55c0a4c10505d2)) (q (w 0x4fc1d342cd8542 0xe7624987d7010e 0x32c03c807b02dd 0xa841ce81bf0156) (w 0xb340a982bf056e 0xb3615f8331056e 0x1ab412581bf05c9 0x211c2e08877096a))))) (q (q (q (q (w 0x2144426884b1092 0xadc15082cd01ca 0x5bc03d8156859b 0x32c1748109020a) (w 0x2e9c055c1bf0156 0xadc19882bf059a 0x88402d82df0036 0x6442bf8a768037)) (q (w 0xcfc00d82cd8bf2 0x6e110805b05be 0xf5e2be81c90891 0x10164be8335044e) (w 0xb7c20283310f99 0x278400d822100b6 0x88402d801b0afa 0xf5c11387cc8037))) (q (q (w 0x1f5c22280e2880b 0x3941d387c30926 0xbb417d82f705f2 0xff41f14415824e) (w 0x1d044668379158a 0x49c15987910c6e 0x152c184886f109e 0x2104437886910ca)) (q (w 0x2e82184c2ed082a 0xde62be82f90392 0x194a184c97d0612 0xff62fc83e38afe) (w 0xb7c110805b0612 0x22440ad401b8036 0x112c319873d10fa 0x1f5c0e680870a96)))) (q (q (q (w 0xbe405487c30926 0x1f4a0adc2ed05ee 0x6a16fc2f705f2 0x274211401b8026) (w 0xc261ce80e4813b 0xcdc15082b71752 0xc3220ac227045a 0x8b420a837902b6)) (q (w 0xe745d3415b92fa 0xbe415082bd01ca 0x56c4ef83390676 0x1cf4222873282b7) (w 0x11345d3849304f6 0xde447981cd01ca 0xcdc3e5822d05ee 0x25f40ad82bf0676))) (q (q (w 0x22e4054415b80b6 0x106447b8405039a 0x2ea41098227174a 0x293c15082b70362) (w 0x56c17d83370672 0x6c19083fd12fa 0x15020adc22100b6 0x1f3c5ba43fd8afa)) (q (w 0x9ec1bc80a90a96 0x734176821312fa 0x9ee0f282f7045a 0x51a16fc2df0df5) (w 0xb7c11a857913be 0x6c0ad8a2d026e 0x10c4547401b8442 0x16c1a0842f0bce))))))) (q (q (q (q (q (q (w 0x4de2fa868904b2 0x4da0a3c57d0d11 0x291209bc01b0442 0x96421785790762) (w 0x17d449184bf0d12 0x4dc4f1801b026e 0x21d436182988037 0x162c478870b0496)) (q (w 0x13d42e084b50a96 0x1fcc3f487ef0fd6 0xcc411087ed0fe2 0xfcc42441378426) (w 0x56e426884b10a2 0x2e9a16fc4430929 0x7ec4a282e50222 0xcbc329822d0426))) (q (q (w 0x9e2197c7cb0bf6 0x1da435882798a96 0x1e435986bd11a6 0xb6c0c1820904a6) (w 0xde617682570222 0x7340438279074d 0xa640c180a90fae 0x1cfa13cc2ed06f2)) (q (w 0x21240ad854b08ce 0x9e4425884710a2 0x1154156415b85da 0x1af43b482798a96) (w 0x94c10480790d66 0x9e41d342ad8306 0xab213cc0a9010e 0x60c14c825705b6)))) (q (q (q (w 0x1bb213cc2ed04f2 0x75c4c582250b8a 0x1f5c57083d1033e 0x217415188631066) (w 0xc8413c886d0faa 0x21417d82f703de 0x1e3c43c82aa810b 0x214435882f0ef2)) (q (w 0x122a042c2fb05da 0x170425a854b0306 0x211c428884901ca 0x56c042884d1096) (w 0x21617d82f705da 0xacc4d988c503e5 0x213c437886910ca 0xbb417d8157010a))) (q (q (w 0x6c2fd832f066a 0x21609383e90f96 0xfa0adc17d1365 0x1d7c01fc5c1096a) (w 0x5f62a584f50b12 0x17042d483e5132d 0x258c32f817d10c2 0x56e0ad87370e7e)) (q (w 0x23dc186849304f5 0xcdc19d82f7045a 0xfa40f787cb010a 0x39422a88b8810b) (w 0x23dc05481cd010e 0x84c1138ba51752 0xadc15081ef0642 0x54c0a4417d857a))))) (q (q (q (q (w 0xce405580e5073a 0x5f415e82b70542 0xbe417d83088293 0xaf415b82a10292) (w 0x2e9c05583388293 0xaf40be8149061a 0x2161f48085056e 0x2a3c10189450bcd)) (q (w 0x214217868904b2 0x17ec1f486cf097e 0x8e44ff40858036 0x84c09b81a90222) (w 0x88416f411184b2 0x44418641498bf6 0x52409b81a9066e 0x9642fd80d1053a))) (q (q (w 0x6c04282bf07d6 0x13d425a804c8223 0x73424985d110a6 0x60c5d380a9030a) (w 0x93c12581110f96 0x17ec068829d02fe 0x21415f83eb04b2 0x1b3c1f4404d8036)) (q (w 0x13600d85fb009a 0x10e0d0804300e9 0xbd203ac38d00ad 0xb342bf82bd0802) (w 0x1341a4833f07d2 0x173412280b8810b 0xffc06a80d30bce 0x15fc1e183b1079a)))) (q (q (q (w 0x1b5c2fd868904b2 0x4461fa847c8173 0x6c02680b90109 0x10c292401b8026) (w 0x21d44a984db0a46 0x182445b85c50e4a 0x1dac125844b0d5a 0x114c15082bf022e)) (q (w 0x5c40e880990a92 0x2cc4c281a3096a 0xbf447d83cd0fd6 0x1fb427a87ef0fca) (w 0x2e3c3f140438fe2 0x3043ef87e11476 0x1d3c0aa80010ed6 0x1f8409387e315d2))) (q (q (w 0x1fc43f687e909ea 0x2c0419a8a3b0426 0x1f843f48043061e 0x10e00d82fd0442) (w 0x45c14383710665 0x5c404c856908a6 0xf0405989850346 0x17ec17e88fb079a)) (q (w 0x29fc22787c4809b 0xf3c4c2854902ae 0x34406a80d3047e 0x23ec10983310696) (w 0x17ec026830f05fa 0x99a042c01b0086 0x2145bc8abd057a 0xbf4021804d061e)))))) (q (q (q (q (q (w 0xaf423540438036 0x10c19c8373066e 0x1a22021c01b05fa 0x10e00d80430652) (w 0x10b413382b7080d 0x21617e824d12fa 0xb9c02883db039d 0x248c12c88a7097e)) (q (w 0xbf402180850bea 0x7ec4a240438036 0x3ca042c2fd0346 0x111422f40b98466) (w 0x1ac435586b7001e 0x2e406688c91226 0x8cc109812703de 0xa5c0518945038e))) (q (q (w 0x68c02e83310862 0x10c11682270ba2 0x3e00d82fd11f6 0xafc15e80ab04cd) (w 0xbf40078b79157a 0x11e2007c0430036 0xbf418783d7045a 0xa1c1b8836c8157)) (q (w 0xf0422981170196 0x2de455e82bd130a 0x23ec2fd8653010a 0x2164be80ab05fa) (w 0x3c19c83730345 0x25f405582fd010a 0x2bb2007c01b0086 0x93411a8579125a)))) (q (q (q (w 0x6fc0ec8266810b 0x229c25f8a610406 0x17d40a3868904b2 0x23ec0218085001e) (w 0x2912007c01b05fa 0xc2c55e4043929a 0x2e9c22280e4810b 0xaf413f40ab8f86)) (q (w 0xd541c78a208173 0x170c276865b0d6a 0x13cc28084ff0b8a 0xf44570888f050a) (w 0x1f7c3f782a1022e 0x1fb43f58a3b0fc6 0x1fc43f287b50fba 0x15245bc81d103c6))) (q (q (w 0x26140d180b30442 0xf3417e833f009a 0x3c00d85f914d6 0x1fc438887e2809b) (w 0x10ea065c2210832 0xf6c27183c90b5e 0x121c15082bf0196 0x2c7c44a890d0b7e)) (q (w 0xb9c0288047039e 0x194c0268259114e 0x3c2fc8a6b05fa 0x11d2023c1270036) (w 0xce419b81a3057a 0x11c026c18105fa 0x6c00785f914d6 0x1e5400785f907c6))))) (q (q (q (q (w 0x1b200dc00f0bf2 0x123c1af404784ae 0x3640518a2a80a3 0xa640fb82e480db) (w 0x3ce0df80b08197 0x1aea09bc5d10195 0x104c18941478306 0x2a4412d80d30b72)) (q (w 0x6c49a414987ee 0x606025844082fb 0x52e0d6814b0f35 0x209441080510f0d) (w 0x203c40b87bd103e 0x6865c7881080a3 0x206c40f81a38182 0x418b88130ede))) (q (q (w 0x6c0a584190036 0x2a3c1018a0c835b 0xd0456a842f0bce 0x179a0ebc5f504b2) (w 0x17d451384bf00e2 0x2b84408407184b2 0x13d42a5814b03b3 0x207c412881d08aa)) (q (w 0x418b876f1036 0x17ec00d817d0d9e 0x42403841ad835a 0x13d42a581d883e7) (w 0x76640d8825103a 0x207a0fdc6cf043e 0x7ee0fd8225843e 0x10940e980fd1391)))) (q (q (q (w 0xc5c02881d90392 0x193449a897d0002 0x6c49a822503f6 0x255402f807480a3) (w 0x1e1c0e3810100f2 0x209441087bf103a 0x2a1418b812d1036 0x3ac4a486cf0002)) (q (w 0x74e58a881080eb 0x237c2fd88130842 0x13d42e086030e4a 0x48440d88251042) (w 0x14403a8001062e 0x6b400d8935044a 0xd541f28a1480a3 0x10dc27a85c1096a))) (q (q (w 0x208440e80d10872 0xc5c409881b104a 0x1cd203ac6cf0002 0x24d41128075043e) (w 0x6c028843d088a 0x276c35f4051835a 0x98a03ac0c91292 0x4862fa8169085e)) (q (w 0x1a240eb807503e6 0x1460d680510bea 0x15418c863f0901 0x289c17382eb097e) (w 0x21d41a286b480eb 0x1b7413285c30cb6 0x283c4c5854d0a9e 0x12d41e88ae1095e)))))))) (q (q (q (q (q (q (q (w 0x4d40cf881d1022 0xbac18282910ba2 0x205c40c880f1456 0x4240e384f50f7a) (w 0x6860d08812833f 0x2f40cf87bf01a6 0x6b61718810833f 0xd720ebc18311ea)) (q (w 0x4240ecc2e9060a 0x20640e381d703e7 0xa6c15081ac83af 0x67c0eb87bf04ae) (w 0x67e00d814b0ede 0x204c40d81a30001 0xbac02e8b12835b 0x6b20ebc10700bb))) (q (q (w 0x1dbc0a5819f0bf6 0x6820cfc01b1036 0x68640d80bd01a2 0x71c40c818303e5) (w 0x1e45748752835b 0x193435d82110426 0x6b60e381ad053a 0x95c14b818303ad)) (q (w 0x3ac0d081ad0f7e 0xdd414987be835b 0x6b40cf41d7860e 0x67e00d881b09ea) (w 0x2c0ec830506e1 0x93c0b381831626 0x3ac14d829d1292 0x204c3b780d1086e)))) (q (q (q (w 0x10f422284550e6a 0x4b400041ad9032 0x1e1c0d6819f03e7 0x25f400d882103ae) (w 0x6b60e3821c833f 0x68c40941fb84b2 0x40fd87bf0292 0x17d410f881b0ede)) (q (w 0x3ac0d0829a8293 0x9642fa821f0292 0x1dbc07583ea8293 0x68622284551026) (w 0x9640d081f30291 0x87c0eb819f0f0e 0x894028801b02fa 0x96403a40518036))) (q (q (w 0x7640e0835c80eb 0x1e1c07e83ba8293 0x59207ec79b025a 0x67e17482e704ae) (w 0x68608481070d61 0xa720d1c3b50f35 0x34c35f41d78c9a 0x72412b82ea83b3)) (q (w 0x51409c877e83e7 0x4e435041458346 0x40c07f81a38f7e 0x14400d836e81ff) (w 0x40e03c826880a3 0x7cc0e4816705d5 0x51e118814683f7 0x8c411cc1830415))))) (q (q (q (q (w 0x24584423f8af2 0x5ac0cf405580aa 0x1c7c0dd8aba82d7 0x1a941c685a5047e) (w 0xc0c17f848107ca 0x29943c384870f6e 0x24d40b582ed01c6 0x144410881d096a)) (q (w 0x2c22071c01b1036 0x7ee0f981fb073e 0x38c2ba8571126a 0x6c41085c100a2) (w 0x226c4bb829c81c7 0x12d42d2871f01d6 0xf94491881b103a 0x34421c843706aa))) (q (q (w 0x115439a88130ede 0x1704071843d088a 0x14400d8821104a 0x15417440e3843e) (w 0x29341d04055833e 0x8c40a382cf0902 0x87c2bc88190d4a 0x194c18085fb03f6)) (q (w 0x5f42bc892d02d6 0x38e028801b01c6 0x3da0a3c26f0c51 0x4820cfc37d0702) (w 0x11fc1fc807180e2 0x131c124412181c6 0x96403882e707f2 0x29e2038c0e30242)))) (q (q (q (w 0x17d412c892300ea 0xac4071807100a2 0x1c602880e30bea 0x42435083170f7d) (w 0x1c6038801b020e 0x1b9456e840906a5 0x85c40c80471292 0x2bc064821f01d6)) (q (w 0x324542812704ae 0x5140a581a3016a 0x1e9c09c881880eb 0x25401b810c815f) (w 0x17c03c895f016e 0x2bc03a82370206 0x6c0a58a85028a 0x144038812702fa))) (q (q (w 0x6c038814501fe 0x8440d880f2806f 0x4245844051841e 0xe6c23e405f8012) (w 0xe6c084848080e3 0x1c603889c680eb 0x276204ac0c305dd 0x27d43f740af891a)) (q (w 0x2de55f88d6816b 0x10e2061c14f0fe9 0x1e8a071c023003e 0x39e099877501ce) (w 0x1e6a07fc2370ea5 0x40e3c3876f0252 0x43609581310ec9 0x51440a81f10f15)))))) (q (q (q (q (q (w 0x4a60a982228243 0x4343b3813d0efd 0x6fc38441038206 0x43617482e704aa) (w 0x4ae2bf81870435 0xa7c56d80d302c9 0x2c5c14d40d38bf6 0xa72099c3830ba2)) (q (w 0x194409981831632 0xe2c558800a8267 0x16440d986ba8017 0x2e328800b0306) (w 0xa440b3801f0421 0x7c0ea413984ae 0x19440f68904827b 0x2fc04a8798828b))) (q (q (w 0x1d9c18d876c812b 0x53e2f482c8817f 0x54e16882cb04fd 0x36400682f70549) (w 0x174414d81f506c2 0xb0406b8019128e 0xb2c55540d78bde 0x3ca0becb7905fa)) (q (w 0x2e0c0be82cb11f6 0x13b2079cb7905fa 0x5f62868ab713da 0x6c41938479067d) (w 0x2ab414f827d0ba2 0xd9a0d1c1910afe 0x2b6c14e8209058a 0x8220eac0d5031e)))) (q (q (q (w 0x7b60e38109147a 0x183a0f8cafd0a35 0x2406c41fb8af2 0x4e414e42178006) (w 0x15f40e481830532 0x88e0e98b688437 0x9241a0827300a1 0x207a122c1a51132)) (q (w 0x15fc2bc881b08de 0x206c20c88dc84ab 0x3ac013828f09e2 0x233c12a80510576) (w 0x1e6c03781250cf6 0xebc40c89351026 0x23742fc881a84b7 0x208c12d844b053e))) (q (q (w 0x233c12a80510576 0x206403781250cf6 0x1dbc1d789350f36 0x209212dc81301d6) (w 0x17e40af881b1172 0x208c40f82a1103a 0x2e3440842638576 0x182410c824884cb)) (q (w 0x1cac27884f3067e 0xa7c01382651036 0x112c3df80c104c6 0x34c41181071026) (w 0xaec1398969103e 0x71c10982370ba2 0x464107815900a2 0xebc3cd88190422))))) (q (q (q (q (w 0x1dbc15089350cfa 0x99440f421981d6 0x3ac3b780c10542 0x237440842498f36) (w 0x1d4c097896901f6 0x9242bc820f046e 0x206c1d782bb1046 0x3ac3b780c1126a)) (q (w 0x4bc46e42498f36 0x8a4174875301f6 0x1a94589820903ca 0x207c5c68823058a) (w 0x92402885791022 0xa841d789351032 0x3ac3b780c11036 0x24a423742498f36))) (q (q (w 0x3ec097806f024a 0x79411482e90ea6 0x15e44088209103e 0xb1402886a51626) (w 0x92422588230576 0x24d43cd88190182 0x206c075876f075e 0x7662fd81d88493)) (q (w 0x16aa08cc0790231 0x98e36e84b512c6 0x11dc12d8245067d 0x9ac4b4806d01f6) (w 0x864028814b0ea6 0xebc40c829901d6 0x204425288150c9e 0x2f449a86510cfa)))) (q (q (q (w 0x74c0378b2e8433 0x52c2788753143a 0x9c19f81591196 0x964127870906ee) (w 0x206410c82871482 0x205432783af0f36 0x6fc33e8811094a 0x24d43288211038e)) (q (w 0xa7c0b085d08433 0x206410881bf0432 0x194432783af126a 0x25c03d822282c3) (w 0x71c0fc8165067e 0x25e03488110392 0x3ec37486630249 0x8a411582e91336))) (q (q (w 0x25c099820b03ca 0x1dbc0a580c1088e 0x24c414e86bf01d6 0xebc49a879b1032) (w 0x204c40a86510c9e 0x25e0b08069094a 0x4e4051830503bd 0x5140b7838512da)) (q (w 0x20640bb8171037e 0x4ce32883af126a 0x2c52050c2570141 0x208a09cc3550e56) (w 0x281c21e84450016 0x1c241e981b30272 0xa641358753150a 0x1efc075890500f2))))))) (q (q (q (q (q (q (w 0x206410580a101b2 0x194432783af126a 0x20442528813102a 0x58400f8133017a) (w 0xf2c4d8400b812e 0x4e45038925028b 0x25a4223800d036e 0x324051876f0296)) (q (w 0x71c0fc8165064a 0x2f400f81330016 0x20640b08069012e 0x205432883af126a) (w 0x2e40884a51026 0x19445c7814512e5 0x1d4c08c87be801b 0x2cbc0758949047a))) (q (q (w 0x2f406081230ede 0x1944327879b1032 0x63c4088813102a 0x2c0c881d30306) (w 0x25e25283af126a 0x207c1e980ff0019 0x24ac5c7897309e6 0x20444098815012e)) (q (w 0x6440e9881b02fe 0x12941d789350016 0x13c41a8482801b 0x2c8c19682591502) (w 0x4241c582eb02d6 0x187c3df8b6f038e 0x1dbc41180eb1292 0x193c21e8447088a)))) (q (q (q (w 0x129440988150ca2 0x24d40058183031e 0x2c4c1c24097875e 0x48407e8ab301ff) (w 0x63c0c18097001a 0x24d440c88150016 0x193c035400b875e 0x4e40d982f4801b)) (q (w 0x17e4278406b962a 0x95c170840a812f 0x1bc1ea811481fb 0x1dbc3a9881f0896) (w 0x22a406681590462 0xebc49a879b003e 0x46605e88111026 0x1efa053c107014d))) (q (q (w 0x208c053864d0232 0x3f414c82970bde 0x2c0e3881100d6 0xebc49a8183151e) (w 0x10f42258b988233 0x1bc1ea81b3022a 0x3343a982090ede 0x60c3cd8253003e)) (q (w 0x1ac11f881f1026 0x2f449a83af1022 0x10f451a8b988243 0xf543638115137a) (w 0x1d4c25a806f04aa 0x24cc0d9822f1036 0x42422082110412 0x2f405081210f7e))))) (q (q (q (q (w 0x2a3c410800b0f36 0x207c40e88130306 0x464408806b047e 0x11ba090c935075e) (w 0x1a451a87530d0e 0x84441184b5045e 0x75c2f7881b0416 0x1ac090829d155a)) (q (w 0x46411f881f1022 0x60c5478821103a 0x1ae40983af126a 0x15041cf88930435) (w 0x1c2c2c685491232 0x1d4c1ea83c71242 0x8bc40f88110272 0x8fc03482130366))) (q (q (w 0x7242be867d08f2 0xebc49a818300d6 0xd5406e858c80d7 0x1d4c395854907aa) (w 0x84c0d9897d1232 0x260c034804f00f2 0x60c2be867d08f2 0x71c11f881f1022)) (q (w 0x195206ec3af126a 0xeb4017809b0806 0x2342d585a70b1a 0x25c438581250116) (w 0x1b1449086630ce2 0x194a017c12f0d9a 0x46c1df408d8016 0x424240816b00ae)))) (q (q (q (w 0xc401783c5071a 0x1d4c03783d5025e 0x205c10981ff045e 0x2c3cd880f0f7a) (w 0x207c408803d02e2 0x12d41d781c7047e 0xbe49a857f1036 0x208c018c0371029)) (q (w 0x2a04214861f006f 0x15fc0058481132e 0x824025816b009e 0x207404681c7005e) (w 0x1efc068876f01ba 0xa6412580bd008e 0xa7406a8a8f1042 0x1ac49a81830bf6))) (q (q (w 0x10a44eb402f875e 0x12044cb815b1502 0x82440f804f00f2 0x28cc17682f507b2) (w 0x5240b58291104a 0x17ec084838505d6 0xbc00583af1032 0xf649a81c70006)) (q (w 0x5242208a3303d9 0x42402a838505d6 0xf40e380090006 0xbc00583af1032) (w 0x92c10e403d926a 0xf649a81c7007a 0x1744105835b0421 0x1562be81c70522)))))) (q (q (q (q (q (w 0xbac025819b1301 0xf440e857d00aa 0x71c01783af1032 0x81c329403d926a) (w 0x17c02b85fb053a 0x5ac2e881e90016 0xebc0e3821d0006 0x15649a802f1032)) (q (w 0x13c50281fb103d 0x1c7c3818055071a 0x72c40e84b5104a 0x5ac51985d103d6) (w 0x71c07c821d0006 0x206c01788190292 0x20841d78935155a 0x7ec5c3820880ab))) (q (q (w 0x170401488230882 0x16ac2d383e50b7e 0x72c40e84b500aa 0x5ac4128a3303d6) (w 0x2c084814901f2 0x2ab440d80090006 0xf410e85d10496 0xebc49a81c71042)) (q (w 0x872014c02f1032 0x24d40e3802904b2 0x7cc25f4029875e 0x64403980a31132) (w 0xf60d28a8f0f7e 0x11e02380d50f7d 0x11bc40e80911049 0x207c2a0898507aa)))) (q (q (q (w 0x79411581e70ea6 0x82c034807b0426 0x59c4098b130422 0x17bc12782570ba2) (w 0xa740eb82970bf6 0x206c014802f1032 0xebc49a8aad12fa 0x274033881e80ab)) (q (w 0x7dc176881d1046 0x19342f78825037e 0x174175816b03e6 0x1efc12b81070536) (w 0x208402a817f031e 0x2ab440d8029005e 0x228a02ac3af126a 0x1561d780550bea))) (q (q (w 0x15e08381f3014d 0x95402ec9290249 0xba43a980fb00de 0x82408181e50452) (w 0x174407e813d070a 0x204c05e879b1032 0x63c00f867d019a 0xebc00580570f7e)) (q (w 0x1bc03b406b926a 0x8dc2cc87530796 0x149440f84f30a92 0x226c3818a3509b2) (w 0x112c21086d5119e 0x74c41181bb096a 0x17bc09e88a91036 0x1ac14c864d0bf2))))) (q (q (q (q (w 0x33433e876f103a 0x15c3df818f003e 0xf402388211026 0x1e6c0148055017a) (w 0xbc00583af126a 0x63c12b81628053 0x2042017c29d0536 0x26ac2cf40298052)) (q (w 0x207c36a83cb1136 0x74c5c68421022a 0x7e440e84b51022 0x112c03482a90392) (w 0x208c41080c10492 0x17d4146881b1026 0x19342fc85fb0bde 0xa841d789350f36))) (q (q (w 0xf601480eb0ede 0x2c58982bb006d 0x6440c1818f0052 0x58c35383af126a) (w 0x24d401e829f031e 0x31427e4037875e 0x1bfc46d85230a4a 0x1b1436384b50a96)) (q (w 0xac412a881d103e 0x1c0e886530d9e 0x1e6c4078819058a 0x2c1d789350442) (w 0x2742008c0110052 0x112c2e0842111c2 0x4615080111046 0x9644108289049e)))) (q (q (q (w 0x3ac3b780c1075e 0x207a01ec79b0052 0x24d42258b8d0562 0xebc14482a10016) (w 0x3ac3cd876f0182 0x3ec02e40478052 0x194c18282e904aa 0x208c16280071626)) (q (w 0x1d4c01e8825008e 0x1a403d881103a6 0x20641f1881b0492 0xa24127800b126a) (w 0xdc12b8167050a 0x1dbc060841b075e 0xa407581030f36 0x1dbc0608010807b))) (q (q (w 0x463cd802901d6 0x209414080fd16ed 0x20440e987530022 0x206c124806900f6) (w 0xa24127800b126a 0x95c0b38029050a 0x106c1d782591042 0xdc14483e3007a)) (q (w 0x24d41d7800b0052 0xf640c80fe8023 0xb6c58f85c11049 0xb6427a8b250d5a) (w 0x92c150882307da 0x15e440f80111026 0x19f440e84b500a2 0xa2414283e31036))))))))) (q (q (q (q (q (q (q (q (w 0x2c01480eb049e 0x9644108819126a 0x2eaa023c3af006e 0x24844b8870b12f6) (w 0xf541aa83c70d8a 0x8a43a9802b00de 0x207c003821303ca 0x204440e82c503aa)) (q (w 0x14433e80470af2 0x206c410824b0f36 0xa1412b816707c6 0xdc12c824f0512) (w 0x24d41d7800b0052 0x1e00888131032 0x207440f82631155 0x24d436782b1102a))) (q (q (w 0xa4075876f0016 0x1d4c1f2802b887a 0x1c071807b0f02 0xf8c40d80111026) (w 0x95c14481671042 0x24d401b824b04b2 0x1e014800b075e 0xebc40c81a30061)) (q (w 0x1c49a80030016 0x4601480eb1046 0x44018c28905d5 0x24d400381c70096) (w 0x2472008c3af0052 0x12040f883e50056 0x15fc40d8441090a 0xa1451986bb07b2)))) (q (q (q (w 0xbac0b580f90496 0x13c00480030016 0x208401880790ea6 0x279c00882c50292) (w 0xebc0148935038e 0x46003804b1032 0x5ac1428a330411 0x42401e814905d6)) (q (w 0x2c9400183af1032 0x1c0e38b170022 0x232003c029126a 0xebc0148007051e) (w 0x106c34b82488023 0xebc003828b01d6 0x24d4008857f0052 0x3540d687be8023))) (q (q (w 0x1c143828b03b2 0xae49a8029075e 0x204c10b80570021 0xa407580070056) (w 0x1e49a83af0016 0x2e2f7818b02f9 0x191a008c09f0339 0x2c5c555402984e2)) (q (w 0xc62f485b48057 0x205201bc11f0185 0x1a01ec14b0262 0x2e8c1074047843e) (w 0xaf41cb40518ca2 0x15409b833480ab 0xbdc02bc7cb0c9e 0xbec094405d82f6))))) (q (q (q (q (w 0x14242bb859e80d7 0x1de17d82e880df 0x6fc17c822701e1 0x23616583aa80f7) (w 0x1e82011c02306d5 0x12b2048c7fb0636 0x5540b6409b87ba 0x78c4c240c18972)) (q (w 0xf4425740c38056 0x26c2b1858c818b 0xc8c4c2409b87ba 0x13ac1bd802281a3) (w 0x14240c3806f041e 0x115c16340238af2 0x261c401406f855e 0x9452040dd9016))) (q (q (w 0xef2071c67d0722 0x3ae19c83370362 0x22c257866d0dc5 0x3e608486b08117) (w 0x60c0e682f7008d 0x40e17c804681ff 0x63c0b540ff81fe 0x3fe0c781a101fe)) (q (w 0x842056c89d0159 0x75c32785fb0302 0x2407f8931053a 0x7940e64115838e) (w 0x466138820b1632 0x46e02382c10035 0x194408d411f920a 0x71c08a811f0232)))) (q (q (q (w 0xbe40e6411581fe 0x4660238271057a 0x17bc08dc01b008d 0x45408c802f0c9e) (w 0xa7c327801a805f 0x1ec13f411583ea 0x2a4c00d865100aa 0x45412b824f0cae)) (q (w 0x3fc42b802f008e 0xc9403d80b8805f 0x57c05940b98ca2 0x73415e804681ff) (w 0x45415b8046822b 0x6fc08182e4822b 0x40e0178287022a 0x84409e804b0d61))) (q (q (w 0x40c01782990c9a 0x4540c780f8822b 0x3e601780a105d6 0x15fc007c00f008d) (w 0x195c11241158ca2 0x93c14881150416 0xbc050885701f2 0x3e632b80468143)) (q (w 0xb9442b804b0412 0x12fc44c411585d2 0x724547819100e6 0xbdc1ca4073838e) (w 0x2840df8857008e 0xc9417a800e8233 0x40c08c820103f2 0x324036400f8142)))))) (q (q (q (q (q (w 0x7c52086b101a6 0x1b601781c70402 0x3e2064c64f0235 0x32414c8257049e) (w 0x1b40818857041e 0x11a036c0a1001e 0x1b40c786b1015a 0x28408181c7001e)) (q (w 0xb8406a840a801f 0x80c14c82571482 0x1cc00786510c9a 0xbc05081c9038e) (w 0x145c213400f8206 0x2b413a81cc80db 0x1ac414c8183170e 0x1f2c2f7802f1482))) (q (q (w 0x822039c103001e 0x174432b83f105b6 0x9400f8299049e 0x215c3e58073000a) (w 0x3c2f78103005e 0xc940384073808e 0x11c53d8657106a 0x2442b897d026a)) (q (w 0xb741278073038e 0x2a0400785ef0532 0x4aa038c103151e 0x2862f78ab707de) (w 0x11c17d80db16b1 0x18740d9820900f2 0xbc05080710c3e 0x3c2f78073038e)))) (q (q (q (w 0x1f2c023402f8206 0xa6442b802f0ba2 0xbe081800f0bde 0xbc0e380090229) (w 0x17bc14c824f00e6 0x732017c103001e 0x11c3e58b87141a 0x1cc0e3802f0306)) (q (w 0x6a017c103001e 0x19457640718bde 0x60c05c40738ca2 0x1d6c03d807302e6) (w 0xadc02e40a18ca2 0x6fc17c823a80bb 0x2b632887cb044e 0x2b40a0822d0141))) (q (q (w 0x14cc08b40a180ba 0x16b42d984bf0286 0xc6c00040b98be2 0x73c0cb825e8193) (w 0x34e17482e708ca 0x6cc0c583a50015 0xef40018033040a 0xb042f5846503ba)) (q (w 0x121421480ae8017 0x5428a8b090902 0x1ecc0278317104a 0x2942f7801f1482) (w 0x5632882dd04b2 0x822036c5ef00d9 0x1b40d9820b002a 0x60c14e823f04b2))))) (q (q (q (q (w 0x562f789470e12 0x105c35e8a430f89 0x55c2148079146e 0x10fc17d80ed01b2) (w 0x11e4279843d008e 0x7c288802f0366 0x17bc03681af053a 0x29040278482805f)) (q (w 0xcd4057883505ba 0x2adc0d9851516f2 0x7c12782590032 0xd3c14385ef128e) (w 0x3d404040798dea 0x1e438480990f96 0xa1c2f78947049e 0x1f402589e880f3))) (q (q (w 0x2643e581dd01ea 0x251c00f824f0e12 0xbc2040c2870bde 0xd4286840f0962) (w 0x29ea01ac1710bde 0x3d443d807d0096 0x17bc4a383e91706 0x7c0408019050e)) (q (w 0x10ac017404b84b2 0xb6c16e801501b2 0x8b41f880ed16f2 0x5c401a804b087e) (w 0x95c12c80790102 0x7c1488287049e 0x1c22017c047002b 0x93c11f83d90456)))) (q (q (q (w 0x12e2be8b48806b 0x662f7801906ad 0xa441278051008d 0x17bc4a384330042) (w 0x9040ab4051850e 0x18c5bc89ff048e 0x2572031c305018e 0x2de406989dd01ea)) (q (w 0x93c12b825905fa 0x1f607a833a80f3 0x52c3ba803d0f45 0xf609380e700fa) (w 0x24d45c780d70fd9 0x1f8c3b587e1088e 0x14405e82210fd2 0x3342f78947007a))) (q (q (w 0x96421980d5050e 0xf411087de807b 0x3d4031403d80a2 0x251c49a805b16f2) (w 0x173428282210bde 0xf404b82f10a1a 0x9642f7865100a2 0x3341488287049e)) (q (w 0x190a01ec433004e 0x11fc24089a50a5a 0xba429d848480a3 0x104074863f07f6) (w 0x11cc022404180a2 0x191a022c0e90c76 0xb84022864906b2 0x96403c804105ba))))))) (q (q (q (q (q (q (w 0x1062f7865304ae 0x19f432b80fd0411 0x116127825704b2 0x251c022804100b5) (w 0x84148825901ae 0x35406685ef050e 0x11c110803d0866 0x82416d83348043)) (q (w 0x31c023403d8cae 0xd60e380348083 0x11654e846101b1 0xd40378019008d) (w 0x17bc0108291128e 0x93c14382590082 0x1e18a80068033 0x18740228a8100e9))) (q (q (w 0x79438481b3084e 0x12940b5802f03da 0x93c12b82590212 0x17bc4a380210006) (w 0x8400180d9050e 0x6402d402f84ae 0x42453d4035926a 0x96419f800b0083)) (q (w 0x2de42f78947049e 0xbc49a8021006a 0x29fc0ab400b850e 0xbf44ee800b00a3) (w 0x8401a8b7901ea 0x24d414385ef128e 0xbf4028400b805e 0x164080815680a3)))) (q (q (q (w 0x2c02885810ca6 0xbf45bc89dd01ea 0x95c0178935006a 0x251c00c80210006) (w 0x1572005c2870bde 0x13cc0d982b9048e 0x84c07a80ed0c46 0xbf45bc812d13ba)) (q (w 0x1e0c3f687df0f2e 0x295c01e87e300b6 0xa441278257002a 0xa1c2f789470032) (w 0x1602005c0470016 0x1924309855f05e2 0x44329849b0c8e 0x1141f78347069a))) (q (q (w 0x129406c40158006 0x1604329802f813e 0x15a43848ab7006b 0x84001824f04ae) (w 0x6400581ef128e 0x242a01ec5ef050e 0x7bc00a803d1432 0x8400c89470016)) (q (w 0xa1c12c82570522 0x3bc384403d8bde 0x192401e8aa70abe 0x5430f85db0c46) (w 0x251c00581ef049e 0x95c14880210032 0xf62f7828704b2 0x23a2028c90b0041))))) (q (q (q (q (w 0x14417081490a2a 0x96400a8623007a 0x251c010829104ae 0x2c0f782870bde) (w 0x10a44cb40158032 0x95c2868034807b 0x7bc2f780210006 0xa1c03680190016)) (q (w 0x5612c8015049e 0x5438481c11215 0x17bc4a38021049e 0x560108295050e) (w 0xecc008803d00bd 0x18740228411070e 0x251c0018a810c3e 0x52441a40118bde))) (q (q (w 0x16040228ab70c3e 0x194c03a8a6d08fe 0x17bc4a38003005e 0x5416e8011049e) (w 0x8400c800b03de 0xe12c8257050e 0x2e18888291095 0x46162851100d9)) (q (w 0x4414e80330389 0x9642f78709058a 0x1f8a008c003049e 0x2b41f040159656) (w 0x13d457087de8033 0x1dac3f687e908aa 0x88404f87f10fc6 0x13419f812714ee)))) (q (q (q (w 0xb0406889790a92 0x5c4328864f050a 0x96417980ad05f2 0x3d403189848043) (w 0x964010809903ce 0xbe40bc8171049e 0x6600c80ad013e 0x3d400181e102ad)) (q (w 0x27c19b83350696 0x23ec3848055057a 0x64127864f05fa 0x262c25280aa8043) (w 0xb341ee885309ea 0x216c24888450282 0x8cc116800f099a 0x964110805b00ae))) (q (q (w 0x49c0108019049e 0x135a017c335066e 0xcd4017824d046a 0x132a017c019049e) (w 0x543c187f1016a 0x8843f987e30ed6 0xbb40108259013e 0x2c2c032401585f6)) (q (w 0x194400a8235047e 0x152c01f401585b6 0xb345d088530152 0x1f5c0c285cd0586) (w 0x92c328864f0e12 0xcc11682388067 0x93c12c8651001e 0xbb416d801507d2)))))) (q (q (q (q (q (w 0x3e0108019005e 0x12d442a81c907f9 0x181c39289630b4e 0x88422a88531602) (w 0x21c26784d109d2 0x17340728ba70926 0xafc15e8709030a 0x193c00782a1050a)) (q (w 0x93c12c824b0ca2 0x42007c0210032 0x3c2ff82c115ea 0x3e32780190042) (w 0x4602e81830239 0x17fc57a890d07c2 0xb0400781f50c9e 0x244415280de802b))) (q (q (w 0x4400a82fd0033 0x2bd4486829b041a 0x193c2ff82c103ea 0x6414d4015801e) (w 0x66007820d0c9e 0x4400c82fd07c1 0x3c3278299121a 0x2a403388568023)) (q (w 0x340f981f7013a 0x217c0bf86510146 0x134c2668319030a 0x214c42d817502f6) (w 0x340d68162801b 0x193c14d829905da 0x13440a1890d041a 0x8843f3808909a6)))) (q (q (q (w 0x340658334801b 0x193c00882210fce 0x2c2a006c015001e 0x1e32008c651046a) (w 0x2ccc050813f00d6 0x107c429801110ae 0x884249885f1602 0x21143bb83190286)) (q (w 0x5e426784d110b6 0xa8400a84cd09a6 0x3415e82b7057e 0x2c419582e48023) (w 0xaf415b80ad00e6 0x861108b008033 0x115432283b90c91 0x1f8c3b583df0fe2))) (q (q (w 0x78c07581270442 0x6401082f905ca 0xa8415f82b70022 0x360078015001a) (w 0x3e0d589690161 0x60c3e584310175 0x4023831d0fbe 0x3400d40118516)) (q (w 0x6602381f5002b 0x8602380030029 0x4601080110031 0x1fe200cc64f00e1) (w 0x46000831b0022 0xbf408b815d028d 0x1f2c0c185d08043 0x2ea017c29d0536))))) (q (q (q (q (w 0xb0415e801b015a 0x44415802f056e 0x1f7c0238b4f0032 0x194a008c001063a) (w 0xe1c295401b83fa 0x9440a7808d03ea 0x64021402f8bde 0xadc00683cd0692)) (q (w 0xa7200cc085049e 0x17bc0fa80038006 0x5dc58e40338582 0xf650c856f006b) (w 0xe2f780030531 0x29f201fc4d108a5 0x4c0234043860e 0x442022c1990027))) (q (q (w 0x173c018404d894a 0x14600480a68063 0x15aa02acb8d0021 0x8c4011403d807a) (w 0x5dc18280c28047 0x11c405c85b880af 0xbf417389af0f76 0xbf447d824280b3)) (q (w 0xb0c1f3829880b7 0x17bc16085ff15ea 0xb045bc405d802a 0x126c54e405f802a) (w 0x641de804080c7 0x2bd4006865303fa 0xc0d485ef0bfe 0x37c00a805f0582)))) (q (q (q (w 0x641de896d032a 0x2bd4006865303fa 0xc0d485ef0bfe 0xbf402f80150582) (w 0x229c0f38895081a 0x641de805d14f6 0x340d4865303fa 0x2bd402f800305fa)) (q (w 0x542f782c10bfe 0xf8a020c3e90033 0x5202fc0150bde 0x1f2c02e40338066) (w 0x60c00a82c1005e 0x104006805f0066 0x9d400d8334805f 0x17c01781c30d06))) (q (q (w 0x640198041001a 0x3600a85ef0582 0x15e411a88671235 0x342f785ff15ea) (w 0xf8400a82c10006 0xe0068015018e 0x26bc01d400d808e 0x1fa00ac0470006)) (q (w 0xea002c0050012 0xa2004c0470006 0x239c402401984e6 0xfd42f987808037) (w 0x22c41c84029894a 0xce17b869a805f 0x1063058b8106a5 0x11c00180c91011)))))))) (q (q (q (q (q (w 0xe34243855680bb 0x2aaa02fc48508fe 0xc0e4804b0042 0x9400f867c8043) (w 0x9647f805c803f 0x12e38586dd0135 0x2cc1d185ed0045 0x8e19f805705ae)) (q (w 0x6dc2cf808f12b9 0xc02c827305ae 0x23ec03d81530672 0xbf407882e1066a) (w 0x2744064880a80af 0xa84092867910fa 0x3ec0348339024e 0x1f3402b866b0b7e))) (q (q (w 0x23ec03d81530122 0xc04a82fd066a 0xb400180bf0002 0xf5444787fc80af) (w 0xc33588070b7e 0xce409383350542 0x202c3a8801305fa 0x23ec0a9831b05aa)) (q (w 0xbf419a802d0122 0x14dc5a780010006 0x15c487810d1162 0x1ec07881c70f9a) (w 0xb600182fd11f6 0xb8402d85d700b1 0xbf447d800f0356 0x3c016820e801f)))) (q (q (q (w 0xbf419a807b01e2 0x202c02a8806801f 0x244317831b05aa 0x24ec3a8402d812a) (w 0x4001802c80ab 0x173c31384b90542 0x1f3417e83350cd6 0xb62bf857905fa)) (q (w 0x15e16984710061 0x16623885b1135d 0x182032cb031129 0x424032863b0936) (w 0x3040a880590b6a 0x27a4172805712ae 0x19341a0802d037e 0xcd431380030ca2))) (q (q (w 0xb617e87cd0672 0xb403d84b9001d 0x3e17e83350c4e 0x16c01985d70cdd) (w 0x3c11a822d044e 0xbf4010400f85fa 0xbf40848584805b 0x15e56487508067)) (q (w 0x199c21e80450192 0x1d2c22887ac80b3 0x55c07b843d00b2 0x7c0c9867d002e) (w 0xb44be803302ce 0x44c172896d04da 0x19ac2a485850392 0xbf40018143135e))))) (q (q (q (w 0x49c1198213001e 0x8b402d83510662 0x76c15a4017846a 0x1c440d3808b1592) (w 0x1ffc405875100aa 0x3245a582b90f72 0xc840008011008a 0x32447540018006)) (q (w 0x55c07080010023 0x121c08981270006 0x32402b8b4a8003 0x22542a48011008a) (w 0x84c001800b0002 0xd4409382610466 0x9bc17385dd0b7e 0x16c00b823505fa))) (q (q (w 0xd0c2314001845a 0x9cc4d7811302ae 0x12e419c802312d2 0xac0e480ff0c4e) (w 0x419a800301e6 0x62005c2fd001e 0x2cea008c96908da 0x23c0ab8005020a)) (q (w 0x6dc0d5859f041e 0x17f4158801104fe 0x72407f85790016 0xce4079802b0972) (w 0x189c0018001066a 0x600782fd11f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139528366422352044),(1,1581239),(3,1572911),(4,252),(6,183),(7,1139544310750388399),(9,241),(10,1999068),(13,8634112154473641828406),(15,129204361552007),(16,76473487373227140922704047),(18,124259243802738),(20,133605092352135),(21,1089974476333301930),(23,8966176061952877478022),(24,1139547611231699154),(26,1139543758846927018),(27,1116998272919207993),(29,2064566),(30,8929305125893824938166),(31,130304208887976),(32,8966176092744169758924),(33,16980000925),(34,1491056),(35,192),(37,1020139064050196144351493750801),(38,133605428486346),(40,128657759854739),(46,1982578),(47,549708851730272677939047038990),(49,9335174022963406774487),(59,106114281873562),(65,133605092581515),(91,73450766964290252902662348),(98,12987016787981637378080),(100,55),(110,931005871429744064899861381174),(113,8670757929250809036938),(127,626472622208523650349258973356),(135,70730720759141332610760839),(139,139101174382762),(157,1491104),(161,139104597409985),(166,134705946468527),(174,121509659508906),(178,94018043199622),(180,124804368777350),(196,1094500068206264470),(198,1139547611231781084),(207,7416487435122425118868),(214,11946811531),(218,133606300901577),(220,133605092892873),(222,133606300901530),(266,8892357563211104788625),(320,139103992930461),(321,5030646720749273539746775398924430),(339,133605562744979),(393,614092616614777675253462270102),(399,129207516151947),(414,819738705199775883),(415,16242262243),(447,1103507265045233832),(452,134156727894231),(457,609135416291474911569611686038),(468,1117012018358452376),(504,1121502422705234089),(526,133605160050823),(556,1026940026482163865),(562,1053939631262097546),(580,1108019114164297941),(588,36574286196933771584536624),(607,15705358563),(611,136355885326525),(748,1139516820946280621),(758,127008492937391),(790,1089974476131958952),(811,68915892971992665942253714),(821,9335151511563211866284),(876,626472017708697830293858042057),(883,76171477328801312108347602),(894,1053964372689502346),(904,36574286124867380446691360),(930,133605092835482),(934,1108019114164330709),(998,129205234172079),(1005,1117027414004408500),(1082,3383655),(1086,3449209),(1096,13872496542763753201752),(1098,139104060408001),(1103,1026940026280878283),(1131,133605160050886),(1138,819735405792378934),(1140,139103523545288),(1150,74357904041833097692495926),(1153,1491118),(1159,139101174382746),(1163,100067639132328),(1167,9335169527061367455961),(1193,3383659),(1195,1116994424628682904),(1201,3383667),(1214,16242229475),(1247,9076798001593969860743),(1251,1053964373361049804),(1273,1094496769738989718),(1275,9076892583234264277146),(1278,122059885224090),(1282,13356005721448725102666),(1286,16443154602),(1295,1589814654229102662),(1296,29319698112943136233275424),(1306,13208413754460270772294),(1337,133605831139509),(1358,1121521666105204940),(1364,139104932823221),(1365,1089974476131958954),(1377,130307027779789),(1392,34156139369260888915304480),(1468,139101174431920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1872411 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x3c00081bf0069 0xc48140018006 0xe2000c001000b 0x10d407b819f003a) (w 0x3e269837e8017 0x172008c3f500b9 0x12f402e40178be6 0x8e2d1833e8033)) (q (w 0x172016c25d00b9 0x168c4be40338e8a 0xe62d187da806b 0x17202ac9f700b9) (w 0x63402e40578dce 0x16e3a6805c80b3 0x247a030c8d700b9 0x122402e40658b46))) (q (q (w 0x1ae539805c80cf 0x172036c8fd00b9 0xe2402e406f883a 0x1ce2d1862c80e3) (w 0x17203ac08300b9 0x6e402e4079837a 0x1f60c4805c80f7 0x17203fc1b500b9)) (q (w 0x168c5554081854e 0x136026805c8107 0xaa042c0b700b9 0xc402e402b8b46) (w 0xf62d1803c8063 0x172010c5a30041 0xbc02e40418082 0x21e4f9805c805f)))) (q (q (q (w 0x3fa014c02900b9 0x4437e405d8b46 0x22e2bf82828113 0x2de43e6895700b9) (w 0x11c0ab823305fa 0x2409d80131206 0x23424d8458811b 0x18a046c8010012)) (q (w 0x402340639002 0x1ca031c0630003 0x1ce02382fd07e2 0x240318aa91206) (w 0x6000803a80c7 0x126440185f70115 0x2de410981f903ee 0x28340a682730046))) (q (q (w 0x22542df80390a92 0x4c0228047002a 0x404689030076 0x8e21e80631016) (w 0x2aa41f8803f0105 0xea201cc2fd112a 0x49c09d403b868e 0x12cc2df8070807f)) (q (w 0xd544018a351122 0x18e4008061010a 0x2b842df85490285 0x1fe401b84f51122) (w 0x10422c880301ba 0x4436c880700c6 0x200447484970936 0x1b8443e86dd10ea))))) (q (q (q (q (w 0x202c01f84870956 0x195c03a84648083 0xa8401b8b7905d2 0x131c02b87fd0e22) (w 0x10f422c8a9d1016 0x1c42df806b007e 0x1544008025005a 0x121c4fe8017097e)) (q (w 0xde252801108fe 0x201c3a882150125 0x18e40083d107a6 0xfc0318a1f0959) (w 0x1fe402780490ffa 0x18447283550702 0xe3403d803700de 0xcc4fe8353090e))) (q (q (w 0x129400b805508fe 0x94016806b0022 0x271a01bc801097e 0xec32486530a5a) (w 0xb7402680610062 0x42403680cf004a 0x44252843b08fe 0xda024c009002e)) (q (w 0x1bc04288e5063e 0x4425289fd153a 0x13e4008025005a 0x13b440188910089) (w 0x1fc1b2880b10fa 0x12ac47480310dc2 0x26fc21e87fd0012 0xfc084806d00de)))) (q (q (q (w 0x200400884a5002e 0xc624380710b7e 0x10f42768041006d 0x129403789bf004e) (w 0x1ff4400807d00f2 0x4402d804f00ae 0x1d40ae4027802e 0x13c263802711ca)) (q (w 0x9401680710066 0x9e018801700b6 0x1ff41db80631441 0x19c44f83530ff2) (w 0x1bc1b2801d087a 0x4241aa806d0052 0x13423f8049071a 0xfc012806b004e))) (q (q (w 0x4425280171002 0x11a402c8008803b 0x12fc1b4843b019e 0xd1c1a68ac30732) (w 0x1bc026801d002e 0x271a012c011094a 0xc743ec40198032 0x6425f801f004f)) (q (w 0x443cc84a5003a 0x104c00a4019804a 0x2a7422c80190626 0x5c0088801004a) (w 0x239200ac06f094a 0x11fc02980150102 0x5600884a5009a 0x5400cc8e90011)))))) (q (q (q (q (w 0x43c013401f9002 0x4240b48799137e 0x9419e8088804b 0x42c251804100a2) (w 0x10f43fe8411003a 0xe4c22d845d00fe 0x129400a801f068e 0x964008011002e)) (q (w 0x14f43ec8077000d 0x2814402831f01c6 0xcc02f838d00d2 0x1e1424f8105101a) (w 0xf4400e84b3004a 0x1ff406286dd12a6 0xe4c01f843d0ff2 0x5c2528015068e))) (q (q (w 0x201c00f88010022 0xc7c47240078026 0x1c043806f0146 0x1f62008c011094a) (w 0xe7c3cc831d005e 0x1c03780110066 0x12fc1b180188023 0x5400e88010022)) (q (w 0xf2003c00700c2 0x240c24f80650502 0x4c4008a9d0012 0xea008c0010046) (w 0x11c250803902a2 0x44011813b0012 0xc00040119206 0x340224015808e)))) (q (q (q (w 0x16941f2800a801b 0x5940ab8963019e 0x10c0258277020e 0x245c4878117035a) (w 0x8b42df800f0ea2 0x2de433582130466 0x3409d81270bb2 0xd4010801b0022)) (q (w 0xc064801305fa 0x1400484a50bda 0x17413980728017 0xc01581bf0cd6) (w 0x3600482fd0026 0x84006800b0ff9 0x32417e85ed006a 0x1425280030012))) (w 0x1c0004005802a 0x11c00280030192 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h79 h93 h95 h97 h103 h109 h112 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4043,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1167,(R u34 Z2122 34),Z3085⟩,⟨(R (R Z350 u79 79) u103 103),(R u31 Z1347 31),(R (R u109 Z2326 109) u125 125),Z3489⟩,⟨(R u93 Z652 93),(R u93 Z1533 93),Z2665,Z3805⟩,⟨Z938,(R u98 Z1829 98),(R Z2855 u103 103),Z3942⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1201,(R (R Z2195 u47 47) u59 59),Z3121⟩,⟨(R u65 Z440 65),Z1394,Z2375,Z3613⟩,⟨(R u31 Z730 31),Z1606,Z2700,Z3840⟩,⟨(R u18 Z971 18),(R (R Z1901 u97 97) u103 103),(R Z2911 u128 128),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1226,Z2226,Z3223⟩,⟨Z519,Z1427,(R Z2538 u97 97),Z3675⟩,⟨Z791,(R u34 (R u1 Z1669 1) 34),(R Z2748 u125 125),Z3878⟩,⟨(R u93 Z1057 93),(R u98 Z1950 98),Z2966,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4155,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1288,Z2265,Z3337⟩,⟨Z565,(R u93 Z1490 93),Z2623,Z3760⟩,⟨(R u18 (R u1 Z840 1) 18),Z1765,Z2788,Z3916⟩,⟨(R u82 Z1108 82),Z2056,Z3013,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4047,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1176 u95 95),(R u98 Z2145 98),(R (R Z3096 u59 59) u64 64)⟩,⟨Z361,Z1371,Z2341,Z3496⟩,⟨(R u109 (R u93 Z664 93) 109),Z1538,Z2680,Z3823⟩,⟨Z951,(R u98 Z1840 98),(R (R Z2880 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4105 u103 103) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1211,Z2200,Z3194⟩,⟨(R u65 Z449 65),Z1404,(R (R Z2456 u47 47) u64 64),Z3619⟩,⟨Z778,(R Z1632 u64 64),(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨(R u82 Z997 82),(R u34 Z1912 34),(R (R Z2935 u59 59) u61 61),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4136 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1234,Z2231,(R (R Z3227 u125 125) u128 128)⟩,⟨Z541,Z1432,(R u34 (R u18 Z2557 18) 34),Z3684⟩,⟨Z795,(R u98 Z1736 98),Z2753,Z3896⟩,⟨(R u93 Z1064 93),(R (R Z1984 u47 47) u55 55),Z2972,Z4004⟩⟩,⟨⟨⟨Z300,Z4163,Z300,Z300⟩,(R u82 Z1316 82),(R Z2275 u112 112),Z3380⟩,⟨Z592,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2642,Z3764⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,Z2799,Z3921⟩,⟨(R u82 Z1119 82),Z2068,(R u127 Z3045 127),Z4028⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4067 u103 103),Z88,Z88⟩,(R Z1181 u95 95),(R u98 Z2154 98),Z3106⟩,⟨Z400,Z1381,Z2348,Z3546⟩,⟨Z697,Z1552,Z2691,Z3829⟩,⟨Z961,Z1862,Z2889,Z3959⟩⟩,⟨⟨⟨Z159,(R Z4112 u103 103),Z159,Z159⟩,Z1215,Z2214,(R (R Z3198 u61 61) u64 64)⟩,⟨Z459,Z1413,(R Z2461 u64 64),Z3637⟩,⟨Z783,Z1649,Z2732,Z3864⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),Z2948,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4140 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1265,Z2240,(R u127 Z3260 127)⟩,⟨Z548,Z1438,(R u98 (R u82 Z2586 82) 98),Z3716⟩,⟨Z815,(R u98 Z1742 98),Z2762,Z3901⟩,⟨Z1076,Z2019,Z2994,Z4012⟩⟩,⟨⟨Z310,(R u82 Z1325 82),(R u109 Z2309 109),Z3399⟩,⟨Z610,Z1519,Z2646,Z3784⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),Z2804,(R Z3928 u103 103)⟩,⟨(R u31 Z1131 31),(R u109 Z2096 109),(R u127 Z3055 127),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4072,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,(R u98 Z2163 98),Z3117⟩,⟨(R u1 Z421 1),(R Z1389 u95 95),(R u109 Z2362 109),Z3601⟩,⟨Z713,(R u63 (R u31 Z1571 31) 63),Z2695,Z3833⟩,⟨Z965,(R u109 Z1886 109),(R Z2906 u128 128),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4118,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1222,Z2221,(R Z3203 u64 64)⟩,⟨(R Z509 u66 66),Z1423,Z2512,Z3661⟩,⟨Z787,(R (R Z1656 u95 95) u128 128),Z2739,Z3874⟩,⟨Z1021,(R u98 Z1942 98),(R Z2961 u125 125),Z3983⟩⟩,⟨⟨⟨Z261,Z4148,Z261,Z261⟩,(R u93 Z1274 93),Z2253,Z3327⟩,⟨(R Z560 u79 79),Z1446,(R (R Z2615 u55 55) u59 59),Z3745⟩,⟨(R (R Z827 u79 79) u112 112),Z1752,Z2781,(R Z3909 u112 112)⟩,⟨(R u18 Z1093 18),Z2027,Z3001,Z4017⟩⟩,⟨⟨Z329,Z1337,(R u109 Z2317 109),Z3463⟩,⟨Z616,(R u93 Z1528 93),Z2654,Z3791⟩,⟨(R u82 Z912 82),Z1824,(R u127 Z2841 127),Z3936⟩,⟨Z1158,(R u109 Z2109 109),(R u127 Z3062 127),(R Z4038 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1168,(R u34 Z2125 34),(R (R Z3092 u59 59) u64 64)⟩,⟨(R (R Z351 u79 79) u103 103),(R u31 Z1352 31),(R (R u109 Z2327 109) u125 125),Z3491⟩,⟨(R u109 Z653 109),(R u93 Z1534 93),Z2671,Z3806⟩,⟨Z948,(R u98 Z1836 98),Z2859,Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4077,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1202,(R (R Z2196 u47 47) u59 59),(R Z3122 u128 128)⟩,⟨(R u65 Z443 65),Z1400,(R Z2381 u112 112),Z3614⟩,⟨(R u31 Z741 31),(R u31 Z1609 31),(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨(R u18 Z981 18),Z1905,Z2912,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4123,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1227,Z2228,(R (R Z3224 u125 125) u128 128)⟩,⟨Z522,Z1428,(R Z2539 u97 97),Z3680⟩,⟨Z792,(R u34 Z1723 34),(R Z2750 u125 125),Z3879⟩,⟨(R u93 Z1058 93),(R (R Z1979 u47 47) u55 55),Z2968,Z3996⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4157,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1299 18),Z2269,Z3339⟩,⟨Z571,(R (R u93 Z1494 93) u95 95),Z2632,Z3761⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,Z2789,Z3917⟩,⟨(R u82 Z1109 82),(R (R Z2059 u103 103) u112 112),Z3015,(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4048,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1177 u95 95),(R u98 Z2148 98),Z3100⟩,⟨Z377,Z1375,Z2342,Z3500⟩,⟨Z671,Z1539,Z2681,Z3826⟩,⟨Z952,(R u98 Z1841 98),(R (R Z2881 u55 55) u64 64),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4107 u103 103),Z139,Z139⟩,Z1212,Z2203,Z3195⟩,⟨(R u65 Z450 65),Z1407,(R (R Z2458 u47 47) u64 64),Z3620⟩,⟨Z780,Z1643,Z2727,Z3861⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4137 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,Z2233,(R Z3228 u125 125)⟩,⟨Z542,Z1433,(R u34 (R u18 Z2560 18) 34),Z3686⟩,⟨Z796,(R u98 Z1737 98),Z2755,(R Z3897 u79 79)⟩,⟨Z1065,Z2011,Z2977,Z4006⟩⟩,⟨⟨⟨Z307,Z4164,Z307,Z307⟩,(R u82 Z1319 82),(R u109 Z2303 109),Z3392⟩,⟨Z597,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2643,Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1794 u97 97) u103 103),Z2800,Z3922⟩,⟨(R u82 Z1120 82),Z2074,(R u127 Z3049 127),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4068,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,(R u98 Z2157 98),Z3111⟩,⟨Z402,Z1382,Z2349,Z3553⟩,⟨Z701,(R u63 (R u31 Z1560 31) 63),Z2692,Z3830⟩,⟨Z962,Z1868,Z2897,(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z173,(R Z4113 u103 103),Z173,Z173⟩,Z1216,Z2217,(R (R Z3199 u61 61) u64 64)⟩,⟨Z471,Z1414,Z2488,Z3639⟩,⟨Z784,(R Z1653 u95 95),Z2733,Z3866⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z2953,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4142,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u93 Z1267 93),Z2241,(R (R u127 (R (R Z3263 u95 95) u125 125) 127) u128 128)⟩,⟨Z554,Z1439,(R u98 (R u82 Z2587 82) 98),Z3719⟩,⟨Z817,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2767,Z3903⟩,⟨(R u18 Z1082 18),Z2020,Z2995,Z4014⟩⟩,⟨⟨Z315,(R u82 Z1329 82),(R u109 Z2311 109),Z3432⟩,⟨Z611,Z1520,Z2647,Z3786⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),Z2805,Z3929⟩,⟨(R u31 Z1134 31),(R u109 Z2097 109),(R u127 Z3056 127),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4073,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1197,Z2170,(R Z3118 u128 128)⟩,⟨(R u1 Z424 1),(R Z1390 u95 95),(R u109 Z2363 109),Z3602⟩,⟨Z717,(R u63 (R u31 Z1572 31) 63),Z2696,Z3835⟩,⟨Z966,(R u109 Z1887 109),(R Z2907 u128 128),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4119,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1223,Z2222,Z3220⟩,⟨(R Z510 u66 66),Z1424,Z2513,Z3665⟩,⟨Z788,(R (R Z1657 u95 95) u128 128),Z2742,Z3875⟩,⟨Z1023,(R u98 Z1943 98),(R Z2963 u125 125),Z3984⟩⟩,⟨⟨⟨Z262,Z4150,Z262,Z262⟩,Z1277,Z2257,Z3328⟩,⟨(R Z561 u79 79),(R u93 Z1478 93),(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),Z1754,Z2782,Z3911⟩,⟨(R u18 Z1095 18),Z2028,Z3003,Z4019⟩⟩,⟨⟨Z332,Z1341,(R u109 Z2320 109),Z3464⟩,⟨Z618,(R u93 Z1529 93),Z2655,Z3800⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),(R u127 Z2843 127),Z3938⟩,⟨Z1159,(R Z2114 u97 97),(R u127 Z3063 127),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1171,(R u34 Z2126 34),(R (R Z3093 u59 59) u64 64)⟩,⟨Z353,Z1369,(R (R u109 Z2328 109) u125 125),Z3493⟩,⟨(R u109 (R u93 Z654 93) 109),(R u93 Z1535 93),Z2678,Z3808⟩,⟨Z949,(R u98 Z1837 98),Z2872,Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1203,Z2197,(R Z3123 u128 128)⟩,⟨(R u65 Z446 65),Z1401,(R u127 (R u109 Z2420 109) 127),Z3616⟩,⟨(R Z746 u47 47),(R u31 Z1611 31),(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4134 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1228,Z2229,(R (R Z3225 u125 125) u128 128)⟩,⟨Z525,Z1429,Z2541,Z3682⟩,⟨Z793,(R u34 (R Z1729 u2 2) 34),(R Z2751 u125 125),Z3881⟩,⟨Z1059,(R (R Z1982 u47 47) u55 55),Z2969,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4160,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1303 18),(R Z2270 u112 112),Z3341⟩,⟨Z588,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2633,Z3762⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,Z2793,Z3918⟩,⟨(R u82 Z1113 82),Z2064,Z3016,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1179 u95 95),(R u98 Z2151 98),Z3101⟩,⟨Z378,Z1376,Z2343,Z3517⟩,⟨Z690,Z1540,Z2682,Z3827⟩,⟨Z953,Z1852,(R (R Z2883 u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨Z141,(R Z4110 u103 103),Z141,Z141⟩,Z1213,Z2205,Z3196⟩,⟨(R u65 Z452 65),Z1410,(R (R Z2459 u47 47) u64 64),Z3632⟩,⟨Z781,Z1644,Z2729,Z3862⟩,⟨(R u82 Z999 82),(R u34 Z1924 34),Z2940,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4138 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1256 u29 29),Z2235,(R u127 Z3257 127)⟩,⟨Z546,Z1436,(R u98 (R u82 Z2577 82) 98),Z3688⟩,⟨Z797,(R u98 Z1739 98),Z2756,Z3899⟩,⟨(R u93 Z1069 93),Z2014,Z2978,Z4008⟩⟩,⟨⟨⟨Z308,Z4166,Z308,Z308⟩,(R u82 Z1322 82),(R u109 Z2306 109),Z3395⟩,⟨Z598,Z1500,Z2644,Z3773⟩,⟨(R u82 Z901 82),(R (R Z1795 u97 97) u103 103),Z2801,Z3923⟩,⟨Z1126,Z2080,(R u127 Z3050 127),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4070 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1189,(R u98 Z2160 98),Z3112⟩,⟨Z403,Z1387,(R Z2354 u45 45),Z3559⟩,⟨Z704,(R u63 (R u31 Z1562 31) 63),Z2693,Z3831⟩,⟨Z963,(R Z1874 u45 45),Z2898,(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z184,(R Z4115 u112 112),Z184,Z184⟩,Z1217,Z2218,(R (R Z3200 u61 61) u64 64)⟩,⟨Z486,Z1415,Z2499,Z3641⟩,⟨Z785,(R (R Z1654 u95 95) u128 128),Z2736,Z3868⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),(R Z2959 u125 125),Z3981⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4144,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u93 Z1268 93),Z2242,Z3317⟩,⟨Z558,Z1440,Z2594,Z3721⟩,⟨Z820,Z1746,Z2768,(R Z3906 u103 103)⟩,⟨(R u18 Z1087 18),Z2021,Z2997,Z4015⟩⟩,⟨⟨Z318,(R u82 Z1332 82),(R u109 Z2313 109),Z3439⟩,⟨Z614,(R Z1521 u29 29),Z2652,Z3787⟩,⟨(R u82 Z909 82),(R u34 Z1803 34),(R u127 Z2834 127),(R Z3931 u112 112)⟩,⟨(R u31 Z1140 31),(R u109 Z2102 109),(R u127 Z3057 127),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4074,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1198,(R (R Z2191 u47 47) u59 59),(R Z3119 u128 128)⟩,⟨(R u1 Z426 1),(R Z1392 u95 95),(R u109 Z2364 109),Z3603⟩,⟨Z719,(R u63 (R u31 Z1573 31) 63),Z2697,Z3837⟩,⟨Z967,Z1888,(R Z2909 u128 128),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z194,Z4120,Z194,Z194⟩,Z1224,Z2223,Z3221⟩,⟨Z512,Z1425,Z2525,Z3668⟩,⟨Z789,(R u34 (R u1 Z1666 1) 34),Z2745,Z3876⟩,⟨(R Z1044 u29 29),(R u98 Z1948 98),(R Z2964 u125 125),Z3987⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4151,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u93 Z1280 93),Z2258,Z3333⟩,⟨(R Z563 u79 79),(R u93 Z1479 93),(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,Z2783,Z3914⟩,⟨(R u82 Z1103 82),Z2031,Z3004,Z4020⟩⟩,⟨⟨(R Z347 u79 79),(R u31 Z1342 31),(R (R u109 Z2323 109) u125 125),Z3467⟩,⟨(R u93 Z650 93),(R u93 Z1530 93),Z2656,Z3801⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R u127 Z2847 127),Z3939⟩,⟨Z1162,Z2117,Z3068,(R Z4041 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1174,(R u34 Z2128 34),(R (R Z3094 u59 59) u64 64)⟩,⟨Z359,Z1370,Z2329,Z3495⟩,⟨(R u109 (R u93 Z663 93) 109),(R u93 Z1536 93),Z2679,Z3813⟩,⟨Z950,(R u98 Z1839 98),Z2878,Z3946⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1210,Z2198,Z3177⟩,⟨(R u65 Z447 65),Z1403,Z2453,Z3617⟩,⟨Z777,(R u31 Z1614 31),(R (R Z2724 u55 55) u61 61),Z3859⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4135 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1231,Z2230,(R (R Z3226 u125 125) u128 128)⟩,⟨Z531,Z1430,(R u34 (R u18 Z2551 18) 34),Z3683⟩,⟨Z794,(R u98 Z1735 98),(R Z2752 u125 125),Z3895⟩,⟨(R u93 Z1063 93),(R (R Z1983 u47 47) u55 55),Z2971,Z4002⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4162,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1306 18),(R Z2271 u112 112),Z3378⟩,⟨Z590,(R (R (R u93 Z1496 93) u95 95) u125 125),Z2641,Z3763⟩,⟨(R u82 (R u65 Z864 65) 82),Z1782,Z2794,(R Z3919 u79 79)⟩,⟨(R u82 Z1115 82),Z2067,Z3017,Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4065,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1180 u95 95),(R u98 Z2152 98),Z3105⟩,⟨Z388,Z1377,Z2345,Z3524⟩,⟨Z692,Z1541,Z2690,Z3828⟩,⟨Z960,Z1855,(R (R Z2884 u55 55) u64 64),Z3957⟩⟩,⟨⟨⟨Z146,(R Z4111 u103 103),Z146,Z146⟩,Z1214,Z2211,Z3197⟩,⟨Z455,Z1412,(R (R Z2460 u47 47) u64 64),Z3635⟩,⟨Z782,Z1646,Z2730,Z3863⟩,⟨(R u82 Z1000 82),Z1929,Z2946,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4139 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1262 93),Z2236,(R u127 Z3258 127)⟩,⟨Z547,Z1437,(R u98 (R u82 Z2583 82) 98),Z3706⟩,⟨Z814,(R u98 Z1740 98),Z2757,Z3900⟩,⟨Z1072,Z2017,Z2992,Z4010⟩⟩,⟨⟨⟨Z309,Z4167,Z309,Z309⟩,(R u82 Z1323 82),(R u109 Z2307 109),Z3397⟩,⟨Z604,Z1516,Z2645,Z3774⟩,⟨(R u82 Z902 82),Z1799,Z2802,Z3925⟩,⟨Z1129,(R Z2089 u45 45),(R u127 Z3051 127),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4071,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1191,(R u98 Z2161 98),Z3113⟩,⟨Z406,(R Z1388 u95 95),(R u109 Z2361 109),Z3582⟩,⟨Z706,(R u63 (R u31 Z1563 31) 63),Z2694,Z3832⟩,⟨Z964,(R Z1877 u45 45),Z2901,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z185,Z4117,Z185,Z185⟩,Z1218,Z2219,(R (R Z3201 u61 61) u64 64)⟩,⟨Z498,Z1421,Z2511,Z3656⟩,⟨Z786,(R (R Z1655 u95 95) u128 128),Z2738,Z3873⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),(R Z2960 u125 125),Z3982⟩⟩,⟨⟨⟨Z244,Z4146,Z244,Z244⟩,(R u93 Z1273 93),Z2252,Z3325⟩,⟨(R Z559 u79 79),Z1444,Z2597,Z3722⟩,⟨(R (R Z825 u79 79) u112 112),Z1751,Z2778,Z3907⟩,⟨(R u18 Z1089 18),Z2025,Z2998,Z4016⟩⟩,⟨⟨Z320,(R u82 Z1334 82),(R u109 Z2315 109),Z3458⟩,⟨Z615,(R u93 Z1527 93),Z2653,Z3789⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),(R u127 Z2837 127),Z3933⟩,⟨Z1156,Z2106,(R u127 Z3061 127),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1200,(R (R Z2193 u47 47) u59 59),(R Z3120 u128 128)⟩,⟨(R u65 Z437 65),(R Z1393 u95 95),(R u109 Z2365 109),Z3609⟩,⟨Z722,(R u31 (R Z1574 u29 29) 31),Z2699,Z3839⟩,⟨Z970,(R u109 Z1898 109),(R Z2910 u128 128),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4121,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1225,Z2224,Z3222⟩,⟨Z518,Z1426,(R Z2537 u97 97),Z3670⟩,⟨Z790,(R u34 (R u1 Z1668 1) 34),(R Z2747 u125 125),Z3877⟩,⟨(R u93 Z1051 93),(R u98 Z1949 98),Z2965,Z3988⟩⟩,⟨⟨⟨Z275,Z4152,Z275,Z275⟩,Z1285,Z2259,Z3335⟩,⟨(R Z564 u79 79),(R u93 Z1481 93),(R (R Z2620 u55 55) u59 59),Z3759⟩,⟨(R u18 (R u1 Z838 1) 18),Z1764,Z2787,Z3915⟩,⟨(R u82 Z1107 82),Z2053,Z3010,(R Z4022 u103 103)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1344,(R (R u109 Z2325 109) u125 125),Z3488⟩,⟨(R u109 Z651 109),(R u93 Z1532 93),Z2664,Z3803⟩,⟨Z917,(R u98 Z1828 98),(R u127 Z2850 127),(R Z3940 u79 79)⟩,⟨Z1165,(R u34 Z2119 34),Z3071,Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
