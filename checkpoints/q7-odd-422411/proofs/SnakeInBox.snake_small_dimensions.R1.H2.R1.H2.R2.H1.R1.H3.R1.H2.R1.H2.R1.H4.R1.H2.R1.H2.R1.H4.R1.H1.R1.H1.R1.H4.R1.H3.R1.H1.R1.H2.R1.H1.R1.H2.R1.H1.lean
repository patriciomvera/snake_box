import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2573637 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3490145) (lf 90119) (lf 90119)) (lf 127004935774343) (lf 1745101) (lf 6376054863)) (node (node (lf 783713206245867654) (lf 100065759117336) (lf 783713206245867654) (lf 783713206245867654)) (lf 1450033) (lf 13758980237) (lf 1974385)) (node (node (lf 119307280490633) (lf 105565599039546) (lf 119307280490633) (lf 119307280490633)) (lf 34638441930803) (lf 119861130461395) (lf 68727329235005)) (node (lf 10805829783) (lf 102816283967642) (lf 136903762026649) (lf 3457327))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 127008023109831) (lf 1013430876934635680)) (node (node (lf 3422740499) (lf 102265050841116) (lf 3422740499) (lf 3422740499)) (lf 132503030849709) (lf 62127843434573) (lf 1666395641519816754)) (node (node (lf 32437673615371) (lf 1572928) (lf 32437673615371) (lf 32437673615371)) (lf 1515577) (lf 14832836821) (lf 2072769)) (node (lf 35736342732817) (lf 106115557187765) (lf 990912328639266970) (lf 3391803))) (node (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (lf 102815948431499) (lf 14027399367) (lf 127558852821158)) (node (node (lf 47830836371475) (lf 113260301500446) (lf 47830836371475) (lf 47830836371475)) (lf 63225878454323) (lf 123709085573321) (lf 68727329415253)) (node (node (lf 981886983952629915) (lf 131955757547606) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107974297) (lf 119311441748119) (lf 3350935)) (node (lf 123708011454623) (lf 9298010295745849426076) (lf 68725987057693) (lf 3293509))) (node (node (node (lf 10671497355) (lf 100065222246416) (lf 10671497355) (lf 10671497355)) (lf 15906218155) (lf 113813212455051) (lf 136904835915977)) (node (node (lf 118209782145159) (lf 126455514972206) (lf 118209782145159) (lf 118209782145159)) (lf 4094074931) (lf 1728595) (lf 66528305946681)) (node (node (lf 121508719730837) (lf 1884262) (lf 121508719730837) (lf 121508719730837)) (lf 33539064487979) (lf 53332287332377) (lf 3473695)) (node (lf 1482925) (lf 35737953509409) (lf 123709890863261) (lf 3342675)))) (node (node (node (node (lf 1130630) (lf 3260771) (lf 1130630) (lf 1130630)) (lf 127005875298439) (lf 56630151028807) (lf 53332555800657)) (node (node (lf 927837191354269830) (lf 117657945423896) (lf 927837191354269830) (lf 927837191354269830)) (lf 62125695688745) (lf 14832738445) (lf 62129454063665)) (node (node (lf 6789122479188201341064) (lf 123157785346106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579666835947542) (lf 5973385299) (lf 1711436585662906428)) (node (lf 18144022470673) (lf 35738222026781) (lf 1794139) (lf 3277107))) (node (node (node (lf 92919001325703) (lf 3539313) (lf 92919001325703) (lf 92919001325703)) (lf 15637815465) (lf 963883583378350214) (lf 1884387)) (node (node (lf 5570453523) (lf 119857237147676) (lf 5570453523) (lf 5570453523)) (lf 106114751783057) (lf 53331750412305) (lf 134706483716275)) (node (node (lf 87421711769739) (lf 117661569302606) (lf 87421711769739) (lf 87421711769739)) (lf 35737953558553) (lf 14832803989) (lf 1974497)) (node (lf 53328528744465) (lf 103916399665309) (lf 1810525) (lf 3350935))) (node (node (node (lf 1400971) (lf 3416479) (lf 1400971) (lf 1400971)) (lf 102266125508746) (lf 14564335817) (lf 1908841)) (node (node (lf 47832447049751) (lf 126454441230366) (lf 47832447049751) (lf 47832447049751)) (lf 11289920813158069854226) (lf 123709085573265) (lf 13724936101522781667380)) (node (node (lf 33537319477275) (lf 123159932829786) (lf 33537319477275) (lf 33537319477275)) (lf 136902151184567) (lf 118761685926038) (lf 3547567)) (node (lf 106113677893777) (lf 4362592303) (lf 123709890978005) (lf 3162443))) (node (node (node (lf 11745239175) (lf 117657408552976) (lf 11745239175) (lf 11745239175)) (lf 15906218125) (lf 119860459298954) (lf 1117024664621220008)) (node (node (lf 963870386419851398) (lf 136351119769646) (lf 963870386419851398) (lf 963870386419851398)) (lf 7852236853) (lf 63227623530515) (lf 1693419988130136120)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051498) (lf 66526963769369) (lf 3178789)) (node (lf 56628003282983) (lf 11806208975238511067168) (lf 9298167940976811344076) (lf 3490135)))) (node (node (node (node (lf 4764917767) (lf 3424615) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 12027664488512367419398) (lf 12986944728738600452128)) (node (node (lf 11879456909) (lf 1245208) (lf 11879456909) (lf 11879456909)) (lf 35737416605713) (lf 1504253957957607498) (lf 1657386792259289136)) (node (node (lf 7969822190145161576584) (lf 133053390143546) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107957911) (lf 7852466261) (lf 139104664395965)) (node (lf 35736342749209) (lf 68723570860061) (lf 12765570287955625001034) (lf 3424567))) (node (node (node (lf 110512261243017) (lf 3539315) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 5436416071) (lf 56631493189671)) (node (node (lf 116560313417877) (lf 131951865233436) (lf 116560313417877) (lf 116560313417877)) (lf 106114751733905) (lf 62128917192777) (lf 134156727894194)) (node (node (lf 120407060603019) (lf 1687630) (lf 120407060603019) (lf 120407060603019)) (lf 35737953542169) (lf 48934106587159) (lf 3162371)) (node (lf 88521357631641) (lf 139100906021021) (lf 53332555816989) (lf 3473729))) (node (node (node (lf 13624500363) (lf 3441023) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 15638012041) (lf 66527500755017)) (node (node (lf 100615985504407) (lf 138549069316126) (lf 100615985504407) (lf 100615985504407)) (lf 133603213615283) (lf 123709085524113) (lf 1135043461982863572)) (node (node (lf 121506840682651) (lf 133055537627226) (lf 121506840682651) (lf 121506840682651)) (lf 106115288703129) (lf 53332287348821) (lf 3211543)) (node (lf 8265006124671624773784) (lf 4228341791) (lf 139103053766869) (lf 3457359))) (node (node (node (lf 13892968593) (lf 1179664) (lf 13892968593) (lf 13892968593)) (lf 11142112670088899674150) (lf 6241755211) (lf 68726792233005)) (node (node (lf 84628054252200188107210760) (lf 117659958689846) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443154611) (lf 63228026183699) (lf 136905641107641)) (node (node (lf 1302559) (lf 2064508) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 136903762043093) (lf 3309861)) (node (lf 56628003266567) (lf 12953526449) (lf 9298167940976408625308) (lf 3391835)))) (node (node (node (node (lf 1237127) (lf 3342697) (lf 1237127) (lf 1237127)) (lf 7046832169) (lf 127007486189767) (lf 15101305041)) (node (node (lf 97316510998665) (lf 138548666662936) (lf 97316510998665) (lf 97316510998665)) (lf 62125695639569) (lf 13893198023) (lf 1990771)) (node (node (lf 50029859676187) (lf 117660629778496) (lf 50029859676187) (lf 50029859676187)) (lf 101167352135846) (lf 14564368595) (lf 25636356158)) (node (lf 53330676293663) (lf 68723839311901) (lf 121510733439179) (lf 3277113))) (node (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (lf 1342097980676988938) (lf 7047094345) (lf 1612345298024710182)) (node (node (lf 30238650343447) (lf 95668115193886) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497287824) (lf 101553901283135817486237712) (lf 2007157)) (node (node (lf 120409073901723) (lf 138552290541646) (lf 120409073901723) (lf 120409073901723)) (lf 94298575369917379513745432) (lf 12617996333166656897046) (lf 3260675)) (node (lf 88521357598865) (lf 139100905906333) (lf 68725987057749) (lf 3178821))) (node (node (node (lf 95118293082253) (lf 83572547584016) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 50033081278475) (lf 13282160193960348811304)) (node (node (lf 118209782161559) (lf 113261375242286) (lf 118209782161559) (lf 118209782161559)) (lf 133053390684339) (lf 8855378520966094717072) (lf 1135043461982617780)) (node (node (lf 121508719730843) (lf 1835104) (lf 121508719730843) (lf 121508719730843)) (lf 136901614182553) (lf 53332287348761) (lf 3490077)) (node (lf 434221) (lf 1581121) (lf 139103053766813) (lf 3342673))) (node (node (node (lf 11745353863) (lf 138548129792016) (lf 11745353863) (lf 11745353863)) (lf 1360121175480811558) (lf 7315628109) (lf 138554573168844)) (node (node (lf 101715094462601) (lf 1490998) (lf 101715094462601) (lf 101715094462601)) (lf 12685058197) (lf 120410953392339) (lf 1121530463204868280)) (node (node (lf 10551960982613844549654) (lf 136355683172466) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 103366643826858) (lf 136903762043081) (lf 3162411)) (node (lf 96218610196615) (lf 696397) (lf 6510338079) (lf 3375457))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (lf 100617059360903) (lf 14228750536) (lf 6376054815)) (node (node (lf 927837190414745734) (lf 102264782405656) (lf 927837190414745734) (lf 927837190414745734)) (lf 35737416622125) (lf 14832771277) (lf 62129722695761)) (node (node (lf 119309428007061) (lf 113262180548666) (lf 119309428007061) (lf 119309428007061)) (lf 31339772796951) (lf 133055269994707) (lf 68726792364093)) (node (lf 87971601793174) (lf 1548349) (lf 123709622395033) (lf 3506479))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 118211393151111) (lf 1859683)) (node (node (lf 5570224147) (lf 105563585773596) (lf 5570224147) (lf 5570224147)) (lf 106114751783081) (lf 53331750412361) (lf 1666395641519685682)) (node (node (lf 50029859659787) (lf 131954281152576) (lf 50029859659787) (lf 50029859659787)) (lf 35737953558581) (lf 16443449557) (lf 2040049)) (node (lf 53328528777233) (lf 106115557187757) (lf 120960977617050) (lf 3506491))) (node (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (lf 102816082649227) (lf 14564270279) (lf 1044962122311188646)) (node (node (lf 47832446984211) (lf 117658348077086) (lf 47832446984211) (lf 47832446984211)) (lf 32439284424723) (lf 132505178595529) (lf 68727597867093)) (node (node (lf 981886983818403978) (lf 133055269191766) (lf 981886983818403978) (lf 981886983818403978)) (lf 136901614297269) (lf 119311441649815) (lf 3449251)) (node (lf 88521223381137) (lf 9298023808193998979228) (lf 105180088500219139439820828) (lf 3342661))) (node (node (node (lf 11745239179) (lf 102264245534736) (lf 11745239179) (lf 11745239179)) (lf 12685025453) (lf 120410282221707) (lf 136904835915945)) (node (node (lf 819742003801809030) (lf 1425454) (lf 819742003801809030) (lf 819742003801809030)) (lf 4094107701) (lf 50033618231379) (lf 66527500640313)) (node (node (lf 121508719730829) (lf 131956831289446) (lf 121508719730829) (lf 121508719730829)) (lf 33539064487963) (lf 66526426865689) (lf 3490079)) (node (lf 12081004712) (lf 11806208975238779568176) (lf 139103322218653) (lf 3359063)))) (node (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (lf 819750800968704134) (lf 56630687899719) (lf 53332555800609)) (node (node (lf 1187857) (lf 119856968712216) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 8707854109071898132620) (lf 1657386792527921232)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437260579666835849238) (lf 6241820755) (lf 1711436585126035516)) (node (lf 35736342749213) (lf 68723839311931) (lf 51133398278219) (lf 3326259))) (node (node (node (lf 110511187370119) (lf 3359091) (lf 110511187370119) (lf 110511187370119)) (lf 12416524425) (lf 1035941177416278150) (lf 1982691)) (node (node (lf 99516339658901) (lf 123155772080156) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607919) (lf 62127843434513) (lf 134706483585203)) (node (node (lf 102815008792731) (lf 119860592590926) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023607) (lf 16443416725) (lf 1974465)) (node (lf 53330676293657) (lf 139100906021045) (lf 53332555817045) (lf 3375425))) (node (node (node (lf 1663115) (lf 3359103) (lf 1663115) (lf 1663115)) (lf 3288703019) (lf 15638077641) (lf 66528037642343)) (node (node (lf 47832446984199) (lf 1294366) (lf 47832446984199) (lf 47832446984199)) (lf 11289920815357093109778) (lf 132505178595473) (lf 13724936103172250435636)) (node (node (lf 51129505521691) (lf 126458467762266) (lf 51129505521691) (lf 51129505521691)) (lf 101717107875993) (lf 118761685827734) (lf 3383707)) (node (lf 123705863938193) (lf 4362592287) (lf 123709890977997) (lf 3293515))) (node (node (node (lf 13892722823) (lf 119856431841296) (lf 13892722823) (lf 13892722823)) (lf 8707709976289488486540) (lf 119860593516682) (lf 1941613)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 12416622771) (lf 63228026216531) (lf 1693419987324829752)) (node (node (lf 8117414157133615939724) (lf 1966192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11584834534455804051482) (lf 66526426767385) (lf 3195173)) (node (lf 56628540153895) (lf 12953559225) (lf 9298167940976811344028) (lf 3539287)))) (node (node (node (node (lf 4765048839) (lf 3457383) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 12027736546106405347334) (lf 12986944728738332016672)) (node (node (lf 10805715081) (lf 131951596797976) (lf 10805715081) (lf 10805715081)) (lf 62126769446957) (lf 1504253957957607494) (lf 16175177961)) (node (node (lf 7969822190145161560200) (lf 136351925076026) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107859607) (lf 5973385237) (lf 139104127525053)) (node (lf 53328528793625) (lf 35738221977629) (lf 12765570287955625000986) (lf 3506487))) (node (node (node (lf 900803498022609030) (lf 3277173) (lf 900803498022609030) (lf 900803498022609030)) (lf 1400875) (lf 5973286983) (lf 1612345848116297798)) (node (node (lf 1237015) (lf 133051376877596) (lf 1237015) (lf 1237015)) (lf 8855301943827497320616) (lf 53331750363153) (lf 134156727763122)) (node (node (lf 120409073885339) (lf 131955220676686) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023605) (lf 48934106488855) (lf 3187075)) (node (lf 88521357631633) (lf 106115557138589) (lf 68725718605909) (lf 3506497))) (node (node (node (lf 86321394720907) (lf 3473791) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 8560262142083443769480) (lf 66527500754985)) (node (node (lf 118208171548823) (lf 100067235512366) (lf 118208171548823) (lf 118208171548823)) (lf 133603213631667) (lf 132505178546321) (lf 1135043461982863540)) (node (node (lf 86322065875085) (lf 136354072559706) (lf 86322065875085) (lf 86322065875085)) (lf 136901614280857) (lf 66526426882133) (lf 3424537)) (node (lf 8265006124671624773776) (lf 4228309039) (lf 121510733455517) (lf 3490127))) (node (node (node (lf 11745353867) (lf 131951059927056) (lf 11745353867) (lf 11745353867)) (lf 11142112670088899674150) (lf 6241787981) (lf 1639371844329504812)) (node (node (lf 84122774184073) (lf 119858981978166) (lf 84122774184073) (lf 84122774184073)) (lf 12685090997) (lf 12470404365078758055954) (lf 16712016089)) (node (node (lf 18144022454295) (lf 133057014022256) (lf 18144022454295) (lf 18144022454295)) (lf 103916399583387) (lf 119311441764505) (lf 3326245)) (node (lf 10847144907794660253702) (lf 12953526433) (lf 6510338139) (lf 3490139)))) (node (node (node (node (lf 1368199) (lf 3244397) (lf 1368199) (lf 1368199)) (lf 7046897705) (lf 127008023060679) (lf 15101304993)) (node (node (lf 7674638256168252833928) (lf 86871887822876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 114363102478534) (lf 64329148555315)) (node (node (lf 50031738724379) (lf 119859653066816) (lf 50031738724379) (lf 50031738724379)) (lf 101167352135830) (lf 14832804051) (lf 2072825)) (node (lf 18143888220177) (lf 68723570810909) (lf 121510733439131) (lf 3309881))) (node (node (node (lf 2885902347) (lf 3375481) (lf 2885902347) (lf 2885902347)) (lf 1342104577746755594) (lf 5436416009) (lf 128108608643271)) (node (node (lf 47830836387863) (lf 100066161770526) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 123709085573325) (lf 68727597867123)) (node (node (lf 120409073868939) (lf 119861129461846) (lf 120409073868939) (lf 120409073868939)) (lf 94300641405253634983526424) (lf 12617996333166656798742) (lf 3285391)) (node (lf 106113677910169) (lf 9298023808194401697964) (lf 53332555767837) (lf 3195205))) (node (node (node (lf 112710479126669) (lf 85771570872336) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 1486230763086635018) (lf 13282196222757367775272)) (node (node (lf 100615985488007) (lf 117659421818926) (lf 100615985488007) (lf 100615985488007)) (lf 133053390700723) (lf 8855446076609906966672) (lf 2039929)) (node (node (lf 121508719763613) (lf 131956428636256) (lf 121508719763613) (lf 121508719763613)) (lf 9150449853405433594024) (lf 66526426882121) (lf 3359007)) (node (lf 160532187676712) (lf 35738222010417) (lf 139103322218709) (lf 3162451))) (node (node (node (lf 13892837511) (lf 85772107743256) (lf 13892837511) (lf 13892837511)) (lf 97318524510375) (lf 14027432139) (lf 138554573168812)) (node (node (lf 119307280507017) (lf 131953610063926) (lf 119307280507017) (lf 119307280507017)) (lf 16443220149) (lf 133605092925651) (lf 2072701)) (node (node (lf 10551960982613777399830) (lf 138554706460786) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 103366643826842) (lf 119311441666201) (lf 3309867)) (node (lf 127005338443943) (lf 178126521466952) (lf 6376087639) (lf 3408225))))) (node (node (node (node (node (lf 141838208024582) (lf 3539297) (lf 141838208024582) (lf 141838208024582)) (lf 127005875364007) (lf 1630279) (lf 6375989279)) (node (node (lf 927837191354318986) (lf 105563317338136) (lf 927837191354318986) (lf 927837191354318986)) (lf 62125695688749) (lf 14027432077) (lf 62129722695729)) (node (node (lf 119309428072601) (lf 117660227125306) (lf 119309428072601) (lf 119309428072601)) (lf 31339772698647) (lf 133055538430163) (lf 1711436585663037532)) (node (lf 1318945) (lf 35738222026805) (lf 136903761928345) (lf 3522863))) (node (node (node (lf 9740205152083657170950) (lf 3482023) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416589993) (lf 127007486173319) (lf 23757373539)) (node (node (lf 3422773267) (lf 113260167282716) (lf 3422773267) (lf 3422773267)) (lf 97318524493969) (lf 62127843434569) (lf 1666395090623021106)) (node (node (lf 50031738740763) (lf 136352327729216) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136309) (lf 14564368533) (lf 2040033)) (node (lf 53330676293661) (lf 106115557187741) (lf 120960977551514) (lf 3522875))) (node (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (lf 102266259734699) (lf 15638012103) (lf 127558852591782)) (node (node (lf 30238650327047) (lf 119857371365406) (lf 30238650327047) (lf 30238650327047)) (lf 63225878470707) (lf 114912858284177) (lf 68727597867061)) (node (node (lf 981886983952621706) (lf 136353804124246) (lf 981886983952621706) (lf 981886983952621706)) (lf 106115288719529) (lf 118211661586583) (lf 3482023)) (node (lf 106113677893785) (lf 4362592315) (lf 105181121517887267174711324) (lf 3162439))) (node (node (node (lf 13892722827) (lf 105562780467216) (lf 13892722827) (lf 13892722827)) (lf 11879686285) (lf 120410416439435) (lf 136904835670185)) (node (node (lf 963857191877664902) (lf 131953073193006) (lf 963857191877664902) (lf 963857191877664902)) (lf 3825639445) (lf 63227757764691) (lf 1693419988130267224)) (node (node (lf 6936696433977169445004) (lf 133056342933606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33539064422427) (lf 66526963769417) (lf 3522847)) (node (lf 1368103) (lf 11806208975238779568160) (lf 139103053717661) (lf 3424599)))) (node (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (lf 1035923583082487942) (lf 56630687948871) (lf 12986944728738600517712)) (node (node (lf 10035389090458612408332) (lf 123155503644696) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 62126769446959) (lf 1695823) (lf 1657386792527921200)) (node (node (lf 7969822190145161576596) (lf 1523770) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437260579116744491030) (lf 7852433491) (lf 16980549853)) (node (lf 53328528793629) (lf 68723570860085) (lf 51133398212635) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3391859) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 1035945575462789254) (lf 1892455)) (node (node (lf 117108525703317) (lf 126454307012636) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849681) (lf 62128917192781) (lf 133605898215603)) (node (node (lf 120407194837147) (lf 123159127523406) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136297) (lf 9003002018649834406036) (lf 1843393)) (node (lf 53330676293649) (lf 103916399599773) (lf 53332555817037) (lf 3408193))) (node (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (lf 4094009387) (lf 14027399305) (lf 62129454243913)) (node (node (lf 84023517546404981246148614) (lf 131951999451166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 102816619602099) (lf 123709085556881) (lf 136905641320661)) (node (node (lf 85837127663781805736280084) (lf 1785946) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297257) (lf 118211594469526) (lf 3293449)) (node (lf 106113677861009) (lf 4228341815) (lf 139103322218715) (lf 3342667))) (node (node (node (lf 11745353873) (lf 123154966773776) (lf 11745353873) (lf 11745353873)) (lf 1433647) (lf 1679437) (lf 68727060930637)) (node (node (lf 48932092911641) (lf 105565330604086) (lf 48932092911641) (lf 48932092911641)) (lf 12685058227) (lf 50033618214931) (lf 16712114393)) (node (node (lf 8117414155484147122316) (lf 1982578) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11584834534455803985946) (lf 103972048106303450790821912) (lf 3227941)) (node (lf 30239724199943) (lf 12953559217) (lf 9298167940976811278492) (lf 3211609)))) (node (node (node (node (lf 1122439) (lf 3211625) (lf 1122439) (lf 1122439)) (lf 3825541159) (lf 12027736550504451858438) (lf 15101305049)) (node (node (lf 11879456905) (lf 133051108442136) (lf 11879456905) (lf 11879456905)) (lf 35737416572945) (lf 1504253957890457670) (lf 16175145169)) (node (node (lf 1269787) (lf 138550948364346) (lf 1269787) (lf 1269787)) (lf 100617327796375) (lf 7852499029) (lf 1139544861982818492)) (node (lf 35736342749201) (lf 68723839311925) (lf 12765570287955624935450) (lf 3522871))) (node (node (node (lf 900812294115631238) (lf 3309941) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747504683) (lf 7047028807) (lf 1612345848116297766)) (node (node (lf 17044108140563) (lf 136349911810076) (lf 17044108140563) (lf 17044108140563)) (lf 8855234388183685070992) (lf 62128917192721) (lf 1099011914909499570)) (node (node (lf 102815008776331) (lf 133054732320846) (lf 102815008776331) (lf 102815008776331)) (lf 66524816023593) (lf 47834326425623) (lf 3195139)) (node (lf 106113677910173) (lf 106115557073053) (lf 68725718605901) (lf 3522881))) (node (node (node (lf 95118293049483) (lf 3506559) (lf 95118293049483) (lf 95118293049483)) (lf 3288702989) (lf 1663051) (lf 66528037642313)) (node (node (lf 100615582834823) (lf 102266258800686) (lf 100615582834823) (lf 100615582834823)) (lf 102266796671155) (lf 8855446076609906966728) (lf 1117027414004367540)) (node (node (lf 103914386186389) (lf 138553095848026) (lf 103914386186389) (lf 103914386186389)) (lf 106115288604825) (lf 53332287348809) (lf 3326235)) (node (lf 8265006124671624741008) (lf 4228309023) (lf 139103053766861) (lf 3539279))) (node (node (node (lf 13892837515) (lf 133050571571216) (lf 13892837515) (lf 13892837515)) (lf 1360121175547961386) (lf 7315529805) (lf 1639378441399271468)) (node (node (lf 101715094462613) (lf 123157516910646) (lf 101715094462613) (lf 101715094462613)) (lf 12416622741) (lf 12470512451469814947858) (lf 16712016057)) (node (node (lf 86441664369572614550798358) (lf 136355548954736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 102816351084699) (lf 123709622509769) (lf 3162407)) (node (lf 10847144912192706764806) (lf 12953460897) (lf 6510338135) (lf 3244381)))) (node (node (node (node (lf 1630343) (lf 3309933) (lf 1630343) (lf 1630343)) (lf 11879653543) (lf 118210990497927) (lf 15101272225)) (node (node (lf 1812111379) (lf 95667980976156) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 1712209) (lf 64329148424243)) (node (node (lf 32437673615379) (lf 123158187999296) (lf 32437673615379) (lf 32437673615379)) (lf 101167352037526) (lf 16443416787) (lf 2072817)) (node (lf 35736342732825) (lf 68723570745373) (lf 120410684874907) (lf 3326265))) (node (node (node (lf 5033385995) (lf 3424633) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 7047159881) (lf 127008828350631)) (node (node (lf 47832447000599) (lf 102265185058846) (lf 47832447000599) (lf 47832447000599)) (lf 32439284441139) (lf 132505178595533) (lf 66528306159701)) (node (node (lf 837756402579759242) (lf 123159664394326) (lf 837756402579759242) (lf 837756402579759242)) (lf 94300641436780481642561560) (lf 12617996332616565440534) (lf 3293443)) (node (lf 123705863954585) (lf 9298023808194401697948) (lf 68725987057741) (lf 3227973))) (node (node (node (lf 774704907479523466) (lf 86871082516496) (lf 774704907479523466) (lf 774704907479523466)) (lf 12684992683) (lf 1486237360156401674) (lf 132506789404873)) (node (node (lf 118208171532423) (lf 119858445107246) (lf 118208171532423) (lf 118208171532423)) (lf 1482805) (lf 8855446076609906933904) (lf 66528306077785)) (node (node (lf 103914386137229) (lf 136354475212896) (lf 103914386137229) (lf 103914386137229)) (lf 9150449853405299277976) (lf 66526426882073) (lf 3408159)) (node (lf 1417385) (lf 35738222010401) (lf 123709890928797) (lf 3277139))) (node (node (node (lf 13892968583) (lf 86871619387416) (lf 13892968583) (lf 13892968583)) (lf 11879702695) (lf 14832738507) (lf 131957301805228)) (node (node (lf 119309428007063) (lf 136351656640566) (lf 119309428007063) (lf 119309428007063)) (lf 9002857885867424759956) (lf 133605361361107) (lf 68727329366109)) (node (node (lf 88521357615255) (lf 138555109113976) (lf 88521357615255) (lf 88521357615255)) (lf 103366643761306) (lf 136903762043033) (lf 3359023)) (node (lf 100616656707719) (lf 1679561) (lf 6376087631) (lf 3440993))))) (node (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 47834058006599) (lf 1843297)) (node (node (lf 927837191354318982) (lf 113259898847256) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622121) (lf 15906611405) (lf 62129722499121)) (node (node (lf 119309428007049) (lf 119859250413626) (lf 119309428007049) (lf 119309428007049)) (lf 11437260579666835947558) (lf 133055538446547) (lf 1711436585663037500)) (node (lf 18144022470681) (lf 35738222026797) (lf 9150593986187708924056) (lf 3162419))) (node (node (node (lf 84122371432583) (lf 3506545) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 127008023044231) (lf 23757471843)) (node (node (lf 5570256915) (lf 117658213859356) (lf 5570256915) (lf 5570256915)) (lf 132503030849705) (lf 62128917192783) (lf 134706483716307)) (node (node (lf 85232590957988797898440714) (lf 138551351017536) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953558569) (lf 16443482325) (lf 2040001)) (node (lf 35736342700049) (lf 139101174472891) (lf 120410617757850) (lf 3277117))) (node (node (node (lf 1269899) (lf 3391869) (lf 1269899) (lf 1269899)) (lf 95669055742090) (lf 13490512009) (lf 127008761233574)) (node (node (lf 47830836371463) (lf 123155906297886) (lf 47830836371463) (lf 47830836371463)) (lf 11289668611578937106450) (lf 132506252353743) (lf 13724918087124272185396)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 106115288719513) (lf 118761685926086) (lf 3514795)) (node (lf 123705863938201) (lf 4362592311) (lf 105181121531399715324264476) (lf 3211591))) (node (node (node (lf 10671497351) (lf 113259361976336) (lf 10671497351) (lf 10671497351)) (lf 15906349229) (lf 113263389532298) (lf 1117020816129196200)) (node (node (lf 963870386017198214) (lf 133052584837166) (lf 963870386017198214) (lf 963870386017198214)) (lf 7852204085) (lf 63228026200147) (lf 1693419988130267192)) (node (node (lf 8117288054694580748428) (lf 136354877866086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 32439015923739) (lf 53332287234073) (lf 3178785)) (node (lf 30239724216359) (lf 11806208975238779502624) (lf 139103053652125) (lf 3473751)))) (node (node (node (node (lf 2617434119) (lf 3359079) (lf 2617434119) (lf 2617434119)) (lf 1035927981128999046) (lf 47834057990151) (lf 12986944728738600517664)) (node (node (lf 10035389090458612408328) (lf 126454038577176) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 62125695688721) (lf 12322848423588720623686) (lf 1657386792527724592)) (node (node (lf 7969822186296669536392) (lf 131953878499386) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107957927) (lf 6241853525) (lf 16980353213)) (node (lf 18144022437905) (lf 68723570860077) (lf 50033349713947) (lf 3408183))) (node (node (node (lf 110511187435657) (lf 3424627) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 1646665) (lf 57731273482279)) (node (node (lf 116560313385109) (lf 1277980) (lf 116560313385109) (lf 116560313385109)) (lf 106114751766673) (lf 53331750395921) (lf 134156727894226)) (node (node (lf 102814874558603) (lf 126457662455886) (lf 102814874558603) (lf 102814874558603)) (lf 66524279136281) (lf 1761367) (lf 1135043461647171776)) (node (lf 87046201075363972785569808) (lf 139100906021037) (lf 68725987057755) (lf 3440961))) (node (node (node (lf 13624369291) (lf 3408255) (lf 13624369291) (lf 13624369291)) (lf 3020251149) (lf 15638143177) (lf 62129454243881)) (node (node (lf 87421443301511) (lf 136350046027806) (lf 87421443301511) (lf 87421443301511)) (lf 133602945179827) (lf 132505178579089) (lf 136905641320629)) (node (node (lf 85837127663781805736280076) (lf 131956025983066) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614297241) (lf 1777753) (lf 3490065)) (node (lf 123705863905425) (lf 4228341807) (lf 123709890977949) (lf 3359055))) (node (node (node (lf 13892837521) (lf 126453501706256) (lf 13892837521) (lf 13892837521)) (lf 26941189349415) (lf 5436448843) (lf 68727060930605)) (node (node (lf 84628054252200188107210772) (lf 113261912113206) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12148170901) (lf 63227757748243) (lf 16712114361)) (node (node (lf 8117414157133615890572) (lf 2031736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399648939) (lf 123709622509781) (lf 3260709)) (node (lf 56628540203047) (lf 12953559201) (lf 9298154428528259072156) (lf 3359067)))) (node (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 118211393167559) (lf 123709890961569)) (node (node (lf 11879587985) (lf 136349643374616) (lf 11879587985) (lf 11879587985)) (lf 62126769446953) (lf 114912858300615) (lf 1085497268139327664)) (node (node (lf 32437673631771) (lf 113262583201856) (lf 32437673631771) (lf 32437673631771)) (lf 828762948696850582) (lf 6241820693) (lf 778303)) (node (lf 53328528793617) (lf 68723839311917) (lf 12765570287405265141786) (lf 3211577))) (node (node (node (lf 900812294652502150) (lf 3342709) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747488267) (lf 5973352521) (lf 1612345848116068390)) (node (node (lf 17044108140551) (lf 138548935098396) (lf 17044108140551) (lf 17044108140551)) (lf 8855301943827497320592) (lf 101553310987325458780586000) (lf 133605831098546)) (node (node (lf 120407194820747) (lf 136353267253326) (lf 120407194820747) (lf 120407194820747)) (lf 66524816023577) (lf 12617996333166656897094) (lf 3219847)) (node (lf 123705863954589) (lf 139101174472861) (lf 68725718605853) (lf 3547567))) (node (node (node (lf 112710479093899) (lf 3539327) (lf 112710479093899) (lf 112710479093899)) (lf 7315267629) (lf 50033081294923) (lf 66528037642281)) (node (node (lf 118207768879239) (lf 105564793733166) (lf 118207768879239) (lf 118207768879239)) (lf 133053122248883) (lf 8265082710607389065360) (lf 1135041812513849524)) (node (node (lf 121506572230805) (lf 126458870415456) (lf 121506572230805) (lf 121506572230805)) (lf 136902151184537) (lf 66526963769431) (lf 3391773)) (node (lf 8265006124671490523280) (lf 4228243487) (lf 121510733389981) (lf 3244369))) (node (node (node (lf 13892968587) (lf 136349106503696) (lf 13892968587) (lf 13892968587)) (lf 1360121175547961382) (lf 5436448781) (lf 132507057627309)) (node (node (lf 119307280507029) (lf 126456051843126) (lf 119307280507029) (lf 119307280507029)) (lf 16443187381) (lf 12470512453668838203410) (lf 136904835801273)) (node (node (lf 10551960982613844549658) (lf 138554572243056) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 846779546229620890) (lf 123709622509721) (lf 3211559)) (node (lf 100617059377319) (lf 869298094524989600) (lf 6510338127) (lf 3318163)))) (node (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 127007083520135) (lf 15101206689)) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (lf 97318524526737) (lf 53331750412365) (lf 1666395641519816786)) (node (node (lf 50029859659795) (lf 126456722931776) (lf 50029859659795) (lf 50029859659795)) (lf 100617260679318) (lf 14295916693) (lf 2072801)) (node (lf 53328528777241) (lf 95509714816837451367415836) (lf 120960977617098) (lf 3359035))) (node (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (lf 96218878664843) (lf 5973286921) (lf 127558852821190)) (node (node (lf 30238650327059) (lf 105563719991326) (lf 30238650327059) (lf 30238650327059)) (lf 63225610018867) (lf 114912858316945) (lf 66528306159669)) (node (node (lf 981871590655615114) (lf 1753174) (lf 981871590655615114) (lf 981871590655615114)) (lf 106115288719541) (lf 119311441748167) (lf 3326211)) (node (lf 106113677910161) (lf 9298023808194401632412) (lf 53332555702301) (lf 3260741))) (node (node (node (lf 918828891648401546) (lf 95667175669776) (lf 918828891648401546) (lf 918828891648401546)) (lf 11611234445) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 118209782210711) (lf 123156980039726) (lf 118209782210711) (lf 118209782210711)) (lf 3825639475) (lf 8855446076609772716176) (lf 66528306077753)) (node (node (lf 121506572181645) (lf 138553498501216) (lf 121506572181645) (lf 121506572181645)) (lf 1531963) (lf 66526963769429) (lf 3440927)) (node (lf 1482921) (lf 35738221944865) (lf 139103322218701) (lf 3293523))) (node (node (node (lf 13892968607) (lf 95667712540696) (lf 13892968607) (lf 13892968607)) (lf 96768768688294) (lf 15906480331) (lf 138554371571884)) (node (node (lf 101715094446217) (lf 138550679928886) (lf 101715094446217) (lf 101715094446217)) (lf 1499191) (lf 133605361377491) (lf 68727329366077)) (node (lf 10805829787) (lf 846779546229620890) (lf 123709622493337) (lf 3408175)) (node (lf 127005875314855) (lf 1745097) (lf 6376087583) (lf 3473761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25fe147829b11ad 0x25fc42f828d10c9 0x129c2fb848e92ff 0x260e22484029303) (w 0x1d6a407c84d101d 0x26163d5875b909a 0x261e4ab864b12b9 0x192c4c4c569111d)) (q (w 0x263642687aa9317 0x224a4c7c98507cd 0x26464ba895b0ad2 0x6641e5812502e9) (w 0x254c46789130be6 0x1ed63a487b49327 0x26264b3898912ad 0x1d8c1f487470f65))) (q (q (w 0x265e08a837a932b 0x1ebc4ccc83f1079 0x267609289089337 0x100a4cfc4490b0d) (w 0x21343be49a18af6 0xf241e388d29347 0x20f441f87fc934b 0x1b924d3c613107b)) (q (w 0x49448549a98c96 0x1d6c3fc49ab9296 0x1c624d7c179135b 0x20ea4d8c74b1096) (w 0x21343fc49b3909a 0x26de426884a936b 0x26ee38c89b98ff2 0x21343cf49bd8c26)))) (q (q (q (w 0x21ba4dfc7f90f3f 0x204a4e0c963096a 0x26dc41d48138e8a 0x1df64c6877c936f) (w 0xc6a4d9c9b30f19 0x112c33449c38642 0x271e1118668938b 0x167a4e4c9b11075)) (q (w 0x12c00449cb89fe 0x273e23d8982939b 0x2746425884d1041 0x274e32587190d22) (w 0x100a234c04b08d1 0x100a262c4bf098a 0x118420149d58916 0x2766027800893af))) (q (q (w 0x276e23280470b49 0x206a4eec7490ec9 0x19d43b689df9072 0x19d44ef87bc93c3) (w 0x200c3a7467587f6 0x277e0f782728e9f 0x22c24f1c28d07d1 0x1c624f2c94f0b62)) (q (w 0x1d2442b49e790aa 0x1d823b2c7650e32 0x22c24f4c781104a 0x2cc18d49eb8712) (w 0x18e40f2831e93db 0x12d40d486128c73 0x27c61e788d693df 0x27ce47683d5117d))))) (q (q (q (q (w 0x5da4fac0d70a95 0x8b418c49f7824a 0x21b24fcc1ff0c8a 0x23524fdc199032a) (w 0x1a4246ac3c9078a 0xfa430989fd8dc6 0x27fe3d587f91042 0x1e1a500c2070c89)) (q (w 0xb243b487879082 0xcac1834a0383b6 0x152429186ae940b 0xe2c1f14a0789f6) (w 0x282e17b86d89413 0xa2614486570d19 0x283622084490a95 0x5e24cbc383132d))) (q (q (w 0xbac16a4a0f8172 0x1cec3b781da9423 0x285641c87bc9427 0x170c50bc3fb0fea) (w 0x286610286408b87 0x8e639987790471 0xf2c1f3898502f1 0x1cec3df83fa9437)) (q (w 0x28761a881e28f7f 0xdf450fc2430011 0x211c42487fa9443 0x289606981829447) (w 0x60c069807f1251 0x28a60398008944f 0x4223a5c74b1089 0xf141f34a2b8696)))) (q (q (q (w 0x28be4018800945b 0x28ce3088a318f66 0x1f4a3e8c8250fa1 0x28d63c187d39006) (w 0x18423a1c7430f21 0x21243d64791935a 0xf3445e4a37908e 0x28ee09880089473)) (q (w 0x1fba51ec12f0011 0x28fe3fc87ef909a 0x1e82520c7470f45 0x290e3ae87a19092) (w 0x241a520ca410fe5 0x2251dca3d1476 0x8e43b44a458252 0x1d043e1423983b6))) (q (q (w 0x100a523c77307f6 0x108424d4a498982 0x29262e58a489497 0x100a428c8510e31) (w 0x28722edc5df0bb6 0x117c2d245df86aa 0x15cc4d04a1d8baa 0x1ccc3e4845a9343)) (q (w 0x151a3e4c3fb0f72 0x180449d4a4d89fe 0x1d143c04a4f8bfa 0x294e3d8827714a3) (w 0x100a52ac0750011 0x4dc0044a578976 0x1e36426878c94b3 0x1eaa52dc99b0dd1)))))) (q (q (q (q (q (w 0xaec1b54a5d8f1a 0x1e4e3a3879294bf 0x1f92530c7630616 0x298e3af87e5907e) (w 0x1d7a3f1c84d0fc5 0x1e4c1864a658e86 0x209442947938ec6 0x9dc3c0c7190f02)) (q (w 0x1e163a48784904b 0x100a533c205063d 0x155c47e4a698baa 0x1fe2535c8f511e2) (w 0x21244234a6d8fc6 0x1d8e3a3876294df 0x23d448e832b12b9 0x1e5c421876a94e3))) (q (q (w 0x2004308479783b6 0xa740f147478e8e 0xb2c39d878894e7 0x1ee41fd473b8ede) (w 0x76c3a087728edf 0xfec17287c30e83 0x1dce09a800885cb 0x22ea53ac4650b49)) (q (w 0xa8c5394a77878e 0x29e61d081e294e7 0x1cde39b876b03b5 0xde23b5c7970679) (w 0xe0253dc37b009a 0x268c3fc4a7d8092 0x28c41f34a7f84ee 0x1d403988d89503)))) (q (q (q (w 0x2a1623e84669507 0x235a543ca55122d 0x1e5c19d4a8987a6 0x2a2e12080088f2f) (w 0x224f0c9e103b5 0x1340044a8d88ca 0x294e52983e6951f 0x1fe43e7c84d0f9d)) (q (w 0x1fc2549c4931523 0x7dc0f147f19092 0x7ec32f8644952b 0x18dc40987e6952f) (w 0x58405848138a76 0x20254cc2f90a52 0x167a040c49b0096 0x8143224a9b88ca))) (q (q (w 0x2594275894a953b 0xe2c1c488b6953f 0xf9c4c6884a9543 0x2a8e1cc898d8e32) (w 0x2a9648583891159 0x1ca4492864b1245 0xe644b84aa78e4a 0xf2445c4aa9915e)) (q (w 0xf5c46b4aab917e 0x18da555caab0796 0x26540bc46378c96 0x17e44ac49958796) (w 0xbbc0584aad9196 0x2ac62eb8166955f 0x2ace45581191291 0xf5c13b89e902f1))))) (q (q (q (q (w 0x12f433b869693d3 0x215640188548cef 0xde23b2c76502f1 0x208a55ac3a1059a) (w 0x155c4744ab78e8a 0x16dc4a44ab991b6 0xfa255dc8ab12be 0xb5c1bc4abd8516)) (q (w 0x20be41f882e957f 0x1eac426c84d1055 0x2b0e0d881829583 0x7841ad4ac581a6) (w 0x2a142d3435b83ba 0x1ec0044a858b46 0x2b2651b83e4958f 0x2b2e47981ef1295))) (q (q (w 0x20aa566c4f90805 0x29523a5c7090e96 0x20ec375482b80f6 0x2b462fb8930959f) (w 0xdec1c0825d048d 0x2b56420873095a7 0x2b5e0ed80050ed2 0x1ba256cc6bd0dd1)) (q (w 0x21244164adb8ad2 0x2b76426883a905b 0x248256fc07f11c5 0xf9a570c96f0656) (w 0xc5a3bec2750efa 0x12571c1e50576 0x22398c7330e62 0x1aec351473381b6)))) (q (q (q (w 0x2b9e28d85f095cb 0x2ba6194832b112d 0x100a568cad112b1 0x1d243d24aeb8986) (w 0x1e961978ada8e93 0xfa256dc5c10e09 0x20f43754aed8656 0x2bc632586ea95df)) (q (w 0x1d1641187450f61 0xcac45f482387d2 0x29a62e88a6895e7 0xda257ac2c506d5) (w 0x21043ed4af78e92 0x60a57cc7b90fb7 0x1aec49c41c18382 0x29262e48a4895f7))) (q (q (w 0x21ca57ec0790011 0xa3457fc8e50516 0x25fc57f4b0184da 0x2c0e197892495ff) (w 0x1524582c4430855 0x105c2a54b078a9a 0x13fc2d34b098aea 0x204641f88109617)) (q (w 0x100a586c2d90635 0x172c2014b0f882e 0x2c4e29084029623 0x2a1a58ac4170935) (w 0x119a543c91700f6 0x15d42014b1788f6 0x108c2a64b198ade 0x2c7630e81829637))))))) (q (q (q (q (q (q (w 0x1a8a58fc1dd06b9 0x2b7635d86e915ba 0x2c42590c0490011 0x15743744b238b92) (w 0xae40ee82b6964b 0xae63a586a2856f 0x295a24bc4970a8d 0x87c106474b8982)) (q (w 0x2c9e18f8a578636 0x2ca649885fd1299 0xfec0028ad50f71 0xaf41618ad68f73) (w 0x2b5617d86d88587 0xed40b24b2b8e22 0x17f44a94b2d80aa 0x17f44454b2f926e))) (q (q (w 0x188c3584b31910e 0x2cd6169831e9667 0x293c49585fb1251 0x2cde2fd894c949f) (w 0xe0259cc0190011 0x18044984b3b85a6 0x2cfe1d1837c967b 0x24fa523ca4703b5)) (q (w 0x110c2144b3d967a 0x2d0e540860e9683 0x17ae2f584010bd9 0x209a2f6c4b50c25) (w 0x13fc2a448279006 0x27d64d089f4968b 0x168c5a3c5270d5d 0x110c2a44b4989fa)))) (q (q (q (w 0x1cec0ed4b4b8a9a 0x2d364d6860e8e77 0x11f42d14b4f82ea 0xb4c35b4b518b4e) (w 0x1c644db86e896a7 0x183a5aac6bb136f 0x1fc44274b579376 0x16bc38c859116b3)) (q (w 0x11643dc4b5b8be6 0x11043224b5d88ae 0x13c2334b5f8896 0x5e25b0c5a30b3e) (w 0xf925b1c30914ca 0x1aac36a4b658732 0x296c1f246d585e2 0x2d9e243867e94b7))) (q (q (w 0x184a5b4c13906f5 0x5d25b5c53b14da 0x1f5a5b6c12507a2 0x12de25b83fb142a) (w 0x1f5e27684e30f71 0x28562c1857f0805 0x7ec004823f03c5 0xbec1bc4b6f840e)) (q (w 0x26b43094b7185e2 0xf4408b817496e7 0x269e4d386ea96eb 0xda5bbc64b0ad2) (w 0x153201bc09b002a 0x1c7c1e14b798842 0x28fc3074b7b8e5a 0x8ac01a4b7d8b26))))) (q (q (q (q (w 0x1cfc3d487cc8457 0x200222dc00508b6 0xb4c35847cd904e 0x1934258868a9003) (w 0x209e5b981748c9b 0x183a5b9c4a30c25 0x8741064b7f8ad2 0x1c6442a87e89703)) (q (w 0x1c625c1c53b10ab 0x17045ab4b85909e 0x7f41a5831c970f 0x2e2e2d78b569713) (w 0x1c644238849109d 0xfea427c705108f 0x9c08447c38f86 0x234e1ea88d2971b))) (q (q (w 0x18325c7c1850305 0x1fa2425c84b136a 0xf545c147e99006 0x1d2442b49b58192) (w 0x1e563db87949707 0x1ede38c830910ae 0x15225c8c0bd065e 0x2d5a5c9c5470042)) (q (w 0x7424d4b958356 0x2e661c8836a972f 0x2e6e5c9842b0a8d 0x10b624d8b970859) (w 0xc6c5cbc01f0419 0x77c5cb4b9d8632 0x5d25cbc3190636 0x274438c4b9f8192)))) (q (q (q (w 0x2e86325863293a3 0x14e25d1c2250639 0xc625d2c7fd0fca 0x7fc3204ba7868a) (w 0xfea5d5c6631753 0x8c21447bd8f7a 0x191a5d6c63f0c82 0x271c3234baf884a)) (q (w 0x1bc418d49c78c7e 0x2ec609285948de3 0x1c623e0c7c107f5 0xbc436c4bb38bfe) (w 0x19d25dac6af0d6e 0x20f43724bb784ae 0x212e42587189773 0xfea5ddc0670011))) (q (q (w 0x2a4c3094af995f2 0x1fce40187f29527 0x169a5dec5210b3d 0x2e0c38c4bbf8276) (w 0x2f0606483089707 0xc62296c0ad0a59 0x2e0c1b54bc383ca 0x22e646988b89707)) (q (w 0x1842469c99b07c9 0x26e62d78bb31372 0x2d6638c8b590b25 0x151a5d9c3a506f5) (w 0x10142494bc58842 0x2f2619483e8978f 0x2bfa553c72d154d 0x149c5954aff87b2)))))) (q (q (q (q (q (w 0x2db62ff8b6c9657 0x28225c4c0d51711 0xf1c5024a09878a 0x2e7e1ea8b9e940b) (w 0x2daa5b1c3d516c5 0x17cc5c54b6b8bea 0x209e2fc88269717 0x26e25bec5f316f9)) (q (w 0x1cf400249b98bf2 0x1cfe39f80048e7b 0x1239ac7350009 0x1da40ed40058e72) (w 0x1da63b681da8e73 0xfea0edc77103b5 0x215c38c43fb8f76 0x1c6642987188edb))) (q (q (w 0x1d4a3abc8490ead 0x200c3ac4753907e 0x1dc642088068eb3 0x1dd23ddc8410f89) (w 0x21043bc47759082 0x1cd642187348ef3 0x1da21fdc84307f5 0x20e43de47699072)) (q (w 0x1f1640f88088f7b 0x1d32002c81f0009 0x1fdc3e5474d8fee 0x1f7e3fb87de8f97) (w 0x1f0239ec7f70e79 0x1ea43aa47c18fee 0x1e2e3d4878a8eab 0x1cfa3cec7a90f39)))) (q (q (q (w 0x147436a473f8f52 0x1ea63018b9e8dab 0x1f023fbc6031369 0x78a401c55b0aa6) (w 0x101424d480785fa 0x207e08d8b989013 0x1a3438383db0dcd 0x26c455b8a6f1076)) (q (w 0x83241cc719170a 0x6c18f4017802e 0x21061c483e4907f 0x291a421c437148d) (w 0x39a424c6510ca6 0x13412348538032 0x26d64d887aa90af 0x76a5ccc4630b49))) (q (q (w 0x117c2164b9f852e 0x2d1e28d8b469797 0x2f36358851d0d6d 0x1cfa234c4690935) (w 0x2f3e0bc80c70182 0x1ee25e8c3970e81 0x59a5e9c40f080e 0x1fc45c24bd5807e)) (q (w 0x5ac17c80ae97af 0x91a5edc16717b3 0x26d41f44bdd8092 0xfa44cd86ea97bf) (w 0x2f8627086b29337 0x270a599c2bb1665 0x38400449c38576 0x2f96213800897c7))))) (q (q (q (q (w 0x14e408a84e10b45 0x2fa623d859e97cf 0x5d25f5c4270a99 0x2d725f6c9e70ec6) (w 0x1ed41f244f189e2 0x2fc6422870897df 0x1c225f9c9b507c9 0x6c0044bf58d3a)) (q (w 0x2fe615d89ec97ef 0x103c5fdc40716b9 0x19cc3e0881c97fb 0x19625ffc259103b) (w 0x78a40ac737102a 0x19b45234c018766 0x13842a44c038cde 0xfa43a28690980b))) (q (q (w 0x4642db85928e8b 0x302600e854c980f 0x13d2605c26303c5 0x129c4254af995f2) (w 0x303e10d8658981b 0x100a608c0d30a91 0xf92609c5e50bce 0x14142a34c158356)) (q (w 0x19ce40d8672982f 0x206e20d865d0c7d 0x18fa60cc6230d41 0x34c2a54c1b8836) (w 0x1bac17386c8983b 0x3642a54c1f8dca 0x11cc238848e9843 0x14ec05184f69847)))) (q (q (q (w 0x11fc2334c258a6e 0x1b9460786e888ff 0x306615d8c18981f 0x17163de87f50b89) (w 0x1a8434f80a909e5 0x1fd60708bea8f7b 0x1a2c3488479176d 0x10142a54bb78c96)) (q (w 0x309e3a0881897d7 0x183a614c41b0a8d 0x183a615c7091446 0x30be1f28c2d9462) (w 0x1902618caaf021d 0xdf2619c647088a 0x2e9430743a7874e 0x1b645058b96974b))) (q (q (w 0x30d6099837a972f 0xb5a61bc4270a95 0x30e61c0837d05da 0x5d261dc41d0805) (w 0x87c0f14c3d8f22 0x31063d583e8987f 0x22621c12f06f9 0x101431f4c4581ae)) (q (w 0x1acc08a8a5e988f 0xcd45044c498b46 0x26d45164c4b852e 0x31c5ae4c4d8716) (w 0x31462068536989f 0xf8a629c6e10e11 0x1b0c6018335052e 0x315638587090d8a)))))))) (q (q (q (q (q (q (q (w 0x1a2a62bca7b0011 0x316e2508c598cda 0x31761ff841b182d 0x169262fc0b31809) (w 0x119c2d24c6188aa 0x31962818b6098c7 0xc62633c2f3187d 0x174c2014c6985a6)) (q (w 0x37461b4c6b8bae 0x31be06e854a98db 0xb623a3c74713cd 0x31c618f831d05d6) (w 0x152a639c0db0412 0x15c42014bc7978e 0x198460d4c758af2 0x31de0708c369837))) (q (q (w 0x16062c285810805 0x161629084831305 0xf924c1c5030b3d 0xe2c5164c798716) (w 0x31f6206849298f7 0x31fe428882f0d3d 0x78a640c2fb0dad 0xb40884c83869a)) (q (w 0x139e27384f0990b 0x3142278c38b1685 0x215642a8c5189d6 0x1c22378c6f10d61) (w 0x120c2014c879592 0x322e169837a9913 0x323636782d10d65 0x2022647c2d31739)))) (q (q (q (w 0x108431f480988aa 0x126c221842c9923 0x325622f89829927 0x152a64bc62b0c8d) (w 0x326e2118c998032 0x1ac64ec0650011 0x12d40d18610993f 0x328e17d837a9943)) (q (w 0x104a652cc6b0b49 0x104e29c85370022 0x1c22653c6d50e29 0x20f43074ca98d76) (w 0x1f1e1fd87c6907b 0x32ae14982970e81 0x280a656c0c902f1 0x20d43634caf85be))) (q (q (w 0x11f45894cb18f82 0x32d632486449967 0x1aba65bc5111961 0x32ee27d8cb98d9a) (w 0x2c5225ec4bd15d5 0x105c2344aeb8986 0x32fe17682d4997b 0x20d2660c0470011)) (q (w 0x155c30948358f82 0x33161048bae9987 0x271a663c5190a09 0x184a664c63f089e) (w 0x1a241f44bb99772 0x26643d586130dd6 0x279c42889b1145e 0x1f363e686909997))))) (q (q (q (q (w 0x78a666c4b50bda 0x13ac29c4ccf876a 0x30764d08c1c99a3 0x296a669c4eb0a6d) (w 0x105c2a34cd58d76 0x2e45b14cd789fe 0x336e3a4836c99b3 0x1a842748301058d)) (q (w 0x20343c386250d3e 0xc0660187410e72 0x300a274c6230c69 0x17a66ec6c50d86) (w 0x1954180405f8902 0xe741cd83910cae 0x1c1437486e51352 0x1fe442686bb0e12))) (q (q (w 0x1ff44cc87fb14de 0xe7608d85928603 0x2266fca710dcd 0x1840044ce1803e) (w 0x13c62d784f099c7 0x95423b851305c9 0x5360a7814d042e 0x23f20a7c5770a95)) (q (w 0x2c742a54255866e 0x2a4a172c019003a 0x15242a6854f080a 0x15a45c544778bee) (w 0x16bc5198c7a8a27 0x195432b8c029467 0x15a419b8c2e9527 0x33962af8a46985f)))) (q (q (q (w 0xeb4673c3a903c5 0x474090873e99d3 0xccc1ca83e499d7 0xb9e173870899db) (w 0x1ce2677c39507ca 0x1cf2678c283050e 0x100a679c11f0246 0xf9267ac5e10bba)) (q (w 0x76a67bc3850662 0xe0267cc283050e 0xdf267dc37d05da 0x16c45be4cfd8266) (w 0x148c28c86ae99ff 0x340e28c85009a03 0x1902588c5211621 0x8c40f14d0583f6))) (q (q (w 0x183c51f85909a0f 0x34265488490947f 0x2c8241ac835183d 0x342e0c1837d0032) (w 0x279a600c3b51801 0x192c4cd4d0d8796 0x114401b499b851a 0x83a687c09b045e)) (q (w 0x1b3c3584d118446 0x7ec13f4d1385a2 0x29e61d18a789a2b 0x5da389c71316cd) (w 0x223268bc1190bfe 0x34661948a710afa 0x1a5a68dc1a31135 0x168a68ec2810c92)))))) (q (q (q (q (q (w 0x79413b4d1f94d2 0x161402385a09a43 0x22691c4650936 0x349e03b8d2580fa) (w 0x152a690c7851a41 0x1e1413a4d2999c2 0x34b617683c29a57 0x331c2a54d2f84c6)) (q (w 0x169428d8c889a63 0xbc416a4c898b4e 0x1ada699c6b70d5e 0xbc435b4d3589fe) (w 0x2b5a178c4ff0d5e 0xb5435b4d37849a 0xc7269cc4ff05e2 0x15142d34d3b840a))) (q (q (w 0x191c111820a9a7b 0x6845164d3f8c7e 0x346447a4d418712 0x2c6c28c854a9a33) (w 0xe8416b4d438846 0x19126a2c37d0702 0x10843234d47889e 0x352e20d84029a93)) (q (w 0x2ab26a6c4211a7d 0x2c32556cad11056 0x31c410681df043e 0x7c40f48ad695a3) (w 0x7c63e3841083d3 0x9ca208c82d0d45 0xb1418347c78f0a 0x2c361468bc895af)))) (q (q (q (w 0x111622784450a95 0x2c125e4c7111901 0x2c162a68549003a 0x3206568801b18e1) (w 0x191a6a7c54f17d5 0x1b9a6a8c01b003a 0xaec5724d538d76 0x355e20d854a9aab)) (q (w 0x24826acca1d0805 0x283465e4d5b8e56 0xe2c1f34d5d87fa 0x146c2d24d5f8516) (w 0xc726b0cbbf0a06 0x146c2814d638e66 0x359e0f789569acb 0x25526b4c4191a8d))) (q (q (w 0x1a643154d6b8d76 0x9ae13581e29adb 0x35be39a877703e9 0x23b26b8c4ab0d21) (w 0x22ea4d2c9a51512 0x23d2544c3d707a6 0x34243094d679ace 0x32429c4d09894e)) (q (w 0x35d61cc88aa9ae7 0x21926bbc05b0135 0x35e648e88bf032e 0x22926bdc12b0305) (w 0x35f648188c1022e 0x243c46681171161 0x36062e0860e9aff 0x2d8a6c1c0b91329))))) (q (q (q (q (w 0x129c2484b638192 0x258c20684949b0b 0xa3448b4d879266 0x112422586f89b13) (w 0xe2c57b876c8897 0x362e09c838095ef 0x2fda51cca391175 0x23aa5fbc27f008e)) (q (w 0x2bf26c6c3d507a2 0x2a2445c4afd80e6 0x238c1e988f89173 0x363e03c88e29513) (w 0xdf26c8c23d03c5 0x78c0048241026a 0xf4c1e6890d1b1e 0x363451c4d9391f2))) (q (q (w 0x36365fb837c9473 0x28e46cac1e3047a 0xfc41f58d931172 0x364e1a3835106aa) (w 0x27ce4f983cb14ed 0x29de2cd851b0a09 0x232c6cbc3cb1241 0x24826cdcd931b33)) (q (w 0x35418f4d939b26 0x2f345054d9d8406 0x20f43744d9f8d62 0x27c64f88900907b) (w 0x19126d0cc330851 0xde2228c451088e 0x87c13f42f385e6 0xebc55f4225844a)))) (q (q (q (w 0x369628d85009b47 0x23726d3c62b0c85 0x36a62d485b10b4a 0xbca6d5c0611775) (w 0x12d449942f385d6 0x16c445b4dad8952 0x1dcc4844daf8b5e 0x366e57e8d9a9b63)) (q (w 0x238a6d9c7f51609 0x366c6c98db58792 0x366e11e88e29b27 0x21fa6dbc4ff0285) (w 0x238a6dcc89d033e 0x15a467f4dbb879e 0x22d42b4887a99ff 0x254c2b4888a9b7b))) (q (q (w 0x235646a89f09b7f 0x237444e8cff10fd 0x12d45bb49f191d2 0x28a46dd890c99ff) (w 0xc7c35686469b83 0x31cc10487f5084e 0xbac18f4dc381be 0x364c46a835d0406)) (q (w 0x371e03c88d49b8b 0x6a467f4dc9868a 0x238446f88e519ff 0x372e474887f10be) (w 0x218c4848cff121d 0xf3c44189131216 0xc8438b872b1b96 0x1e4033872d1b26))))))) (q (q (q (q (q (q (w 0x37046e48dc51b86 0xd246e34dc381be 0x23e26e0cdc11b86 0x370448683cd879a) (w 0x23e41e389209b83 0x3716101831e9b87 0x2bf46e3cdb51241 0x746988db29b93)) (q (w 0x4d409c800900f6 0x37361e489209b67 0x2a226e7c13906f9 0x374657e8dc90692) (w 0x78a6e9c3f31b91 0x23d26eac345067e 0x25526ebc8df07a6 0x36be6d788a90b82))) (q (q (w 0x25a26eccafb1269 0x1aec4b64ddb9092 0x21d26efc9711bbb 0x20f26f0c8790d76) (w 0x15a4448483d8e2e 0x3796024837c9bc7 0xf4c6e54de7826a 0x2cd43568c3311f2)) (q (w 0x152c28c85050b0e 0xde4396872b0a9a 0x2bf46c983210e2e 0x740338dd11b92) (w 0x3740c181390036 0x27c26f4cdc11ba6 0x23e46eb83d31b72 0x1cb42a6831f09c2)))) (q (q (q (w 0x2bf46c98de906ea 0x6c00e8dd11b92 0x60c0958139022a 0xfac6e08dd301ba) (w 0x37c54449f19b92 0x364e00481350306 0x364a6dccd011769 0x37046e98afd13e2)) (q (w 0x364e12d81e293e3 0x33726e0c40d11dd 0x12c5854dc98816 0x116422b87d69ba3) (w 0x374e1d583788faf 0x23e46ebc3d51195 0x37ae57e8a889bd3 0x17ba5f0c6b917c1))) (q (q (w 0x2aea6f6c3fd07fe 0x37ac6f44abb9b5e 0x15245c980e29bd7 0x37c603180089bdf) (w 0x13442014df380d2 0xa840f144cd899a 0x210a6fac2a709a3 0x94c10b82e308e6)) (q (w 0x1a3438387050d16 0x10fc00680249087 0x943a681da804b 0x96046808f049e) (w 0x23626d83fd09b9 0xdea047c40109ad 0x129c308424f809a 0x9260248248887f))))) (q (q (q (q (w 0x1a3226bc1dd044a 0x137614684db8c96 0x33f23a6c02f0215 0x1eec39c4df78762) (w 0x37ee027813c9bf3 0x168a269c4d30805 0x2ab42784dfd8266 0x113c33444f18c0e)) (q (w 0x231237bc6f7045a 0x198c3204dff8b5e 0x380e32f86969c03 0x1ce2702ca3504ed) (w 0x1a40044e078f0e 0xef40f083be9c13 0xefe23e8468877b 0x11f60d5832917bd))) (q (q (w 0x223246fcab911bd 0x257255cc5570aba 0x2ae655c88970ab2 0x382e49e85691111) (w 0x1362706c3c51241 0x251226cc3ff0802 0x232a55ccab91c16 0x15644484e0b87a2)) (q (w 0x9fa707c93f12b2 0xb6418c4e118092 0x233c2b488c69c27 0x22fc43e87270e5a) (w 0x385e1018a289c2b 0x2daa70ccafd11c5 0x7ec0f14b6b881a 0x111c01a4e1b8c52)))) (q (q (q (w 0x38762a581110046 0x27ec42e81ad118d 0x27264e489a893f7 0x387e47d84a711dd) (w 0x44a240c48102d5 0x15d45884e218156 0x388e2a08d029623 0x17a5e4c5271791)) (q (w 0x27ec6bc405f808a 0x2ec62ff8bb093f7 0x33426b9c6031ae5 0x3846e24d798bf6) (w 0x301e2ff8c069b8b 0x27da712c60502ed 0x17f46284e278bfe 0x33de1e28cf698a3))) (q (q (w 0x3462656c6031959 0x17e46864d1987b2 0x21562fe88549a1b 0x2c326afc3c91abd) (w 0xff45e54b0d878e 0x28ce2f98a329797 0x31323bec3c90ef9 0xf1457b4c4d878a)) (q (w 0x2bde5568dca878b 0x2f3a23ec3c708f9 0xf244cd4bcf8c06 0x372e3028c7c9337) (w 0x2160428007010d 0x334a043c3d11c4d 0xf546564cd38bf6 0x36162fb8d84995b)))))) (q (q (q (q (q (w 0x342221fc5f7087d 0x17dc6064d098bee 0x30be0d58c2e981b 0x19f2713c3891319) (w 0x63445b426184c2 0x1b643584e2992be 0x646044e2b979a 0x38b61018c709813)) (q (w 0x321a717c0070279 0x16a42d14e318732 0x38d612c8a469c67 0x21e271bca2f0c1d) (w 0x229271cc9390952 0x189a71dc85b0952 0xed46ea4e3d901a 0x24e420689689c7f))) (q (q (w 0x390e215854a9c83 0x320a124c24904fd 0x1c9c4904c838686 0x391e0cf88a29c8b) (w 0x19a2409c7171025 0x232a724c6411866 0x38441e8800900f2 0x2dae2538b6a87a3)) (q (w 0x392e4b4864b12f9 0x382c1e68e1707a1 0x385e660818287a3 0x1a2a726c40d1261) (w 0xf444714dc99b92 0x3440c143cf879e 0x196e613865a87a3 0x22613c20d0639)))) (q (q (q (w 0x39466b18e4f8406 0x394e43684ab1259 0x18aa72ac0770011 0x192c4bc4e57859e) (w 0x192c4b74e5992ca 0x36843234e5b92c2 0x18ac35685a69b43 0x25246bc893c9cbb)) (q (w 0xfc413e831c9cbf 0x38346dd83cf079a 0x250c35d894684fb 0x36c5148dba879f) (w 0x9f670583cd04fa 0x7dc1e6ce110011 0x24326ddc1e31287 0x215c1bd4e0b84fa))) (q (q (w 0x215e1d081e1156a 0x367a706c0d90635 0x7fc3144e6185a6 0xb4c6348e639c56) (w 0x399e1eb88ca9ccb 0x20f62b485c11079 0x25ba734c5e11631 0x78a735c96d0d76)) (q (w 0x147436b4e6d859a 0x25dc35d89728a3b 0x1e9e50987a69cdf 0x1aba738c64b0dcd) (w 0x13fc5c94e7389fe 0x39de09985a49ceb 0x39b2650c7171941 0x39e61c0837d075a))))) (q (q (q (q (w 0x39ee1d482cd06ed 0x39f615782b11cd9 0xc7273fc2d306f1 0x7c18d4e818042) (w 0xc6a741c2d318d2 0x3a1600f81fd1cda 0x2c4a743ccab0f85 0x2c4e2a4854d0886)) (q (w 0x1912744cdc50011 0xc72745c629084e 0x1b5a746c01b0032 0xe0236bc2d3059a) (w 0x4bc73d4e8f808e 0x3a4674680089cf7 0x38ca749c2050631 0x7fc7364e3389c2))) (q (q (w 0x368274ac31b063a 0x211c6544e9783fe 0x164c5f08708908f 0x26c43f9884517c3) (w 0x38418e4e9993ce 0x3a761518d149d37 0x2fc274fc40d1181 0x156c3724bf19362)) (q (w 0xc22750cc031526 0x8940f14ea3858a 0xeac1bd4ea585e6 0x328e65188009d4f) (w 0x1252754c7291559 0x2c2a755c9e70fa6 0x126a756c04d00a2 0x22a22ccc5470b32)))) (q (q (q (w 0x5dc0438eaf822e 0x3abe0928eae9d63 0x2222759c2c51219 0x216275ac0c90172) (w 0x67e45781a3033e 0x2b5a75bc56912dd 0x49444d4ad784fa 0x17fc4604eb98236)) (q (w 0x4644504ebb8bfa 0x220405d88f09d7b 0x223a478c8cb1d6a 0x21b275ac1ef0172) (w 0x183275fc18f0326 0x1f1c3b64ec18ad2 0x23f40f789668f8f 0x2d4458985a29d87))) (q (q (w 0x11245264ec589fe 0x26bc21f4ec78882 0x3b2e064830a9d93 0x13725c1c27d1705) (w 0x2cca411c28d1046 0x1b9c50286350d72 0x2cce4cc87431022 0xf9a766c0190305)) (q (w 0xfcc7464ecf851a 0x36c41f4ed19d9a 0x3b56742831c9da7 0x5a40b2805b0bd1) (w 0x265614589949daf 0x9aa76cc3cb1195 0x2582135c049007e 0x248a76dc493081a))))))))) (q (q (q (q (q (q (q (q (w 0x2582580cb0112fe 0x3b7613b88f903de 0x3b7e4b88a091241 0x3b8644781911191) (w 0x39fa5efc32b17bd 0x1aca771c3a30482 0x78458f4ee585a6 0x3b9e0398e50963f)) (q (w 0x1f02774c2570e0d 0xcdc60a4eeb8b72 0x2f461ca8bd0982b 0x20da62cc4ad18b1) (w 0x1345b84eed9956 0x16f42dc87c2809b 0x2dce2b28b7296e3 0xc72775c5bd1dd5))) (q (q (w 0x2eba777c20901aa 0x641e64baf840e 0x196a778cd3b040a 0x197c682421b8436) (w 0x8a41168ef08cb7 0x3bce50c82051c92 0x1d0277ac00f03e5 0x3a3a77bc32d064a)) (q (w 0x1b7c3834ef98486 0x1bfc34646df8d1a 0x11e433a46ff8dce 0x3bee7088e088ceb) (w 0x368277ec5af0c21 0x1cfc5b84eff9aa2 0x157c2b28c029e03 0x21146298b569e07)))) (q (q (q (w 0x2dcc3a08b711362 0x26c43fc8ced07ca 0x3382782c9b10f56 0xfd46c64ce188ca) (w 0x48439843f587de 0x38060fd8e009e0f 0x229a339c7690ce5 0x336c3b64769822e)) (q (w 0x17e40cc8bf299b7 0x3c2e02c81e29e13 0x35c2513c1b1144d 0x2f342804f0d8536) (w 0x12a43a34f0f8d6e 0x3c4e25488689e23 0x2f8653787f117c1 0x325278ac4bb1795))) (q (q (w 0x3bf264ac4010b96 0x17043a34efd896a 0x24f6556893d096a 0x5da78bc0c50e61) (w 0x45c1b587a30ec6 0x1e8e2fc827d0722 0x9f409285af1879 0x12b47434f198bf2)) (q (w 0x344600d8d109d0f 0x1b2a78dc5b10739 0x1dd439c46cb8a1a 0x3c7e12582389e3b) (w 0x3c1a57ac27d15e9 0x3c8639c8f07823a 0xb0a78bc0bf1e2d 0x8d411b81ed03ce))))) (q (q (q (q (w 0x8de2b2860c846b 0x189435086cb0d49 0x1ce43a08771106e 0x189435f86a08d97) (w 0x1ce2791c80b03b6 0x4945f04f259e2e 0x367c18d4f278b5e 0x3cae7758cf89e53)) (q (w 0x9f40928a5f1e4d 0xfec3f6856c94bf 0x133e26784d287f7 0x32ba269c2cf1739) (w 0x9f41b68369014a 0x1fb61168ba88adb 0x1b9c37585110d91 0x2ea60e1816a8d93))) (q (q (w 0x3182657c28d1899 0x1aec45b4f278b52 0xcac44f48b39166 0x3cbe2ab896e9e5b) (w 0x1ba2798ce2b12d9 0x3cce41d83e50e02 0x1a8a79ac28b15d9 0x26bc3094f3789d6)) (q (w 0x310e1218c429e73 0x18442ab84a9126d 0xcac47c4f3b8c1e 0xe0412e83c29e7b) (w 0x287c1c04f3f86f6 0x3d0e169896c9e83 0x238a7a2c73d19f1 0x32447c4f479b3a)))) (q (q (q (w 0x3d2e5fb88e29e93 0xfa27a6c27f11c5 0x3d461938f4f852a 0x25da1cfc7a7073d) (w 0x1dc47147a7896a 0x3d562d787089ea7 0x22927abc54f021d 0xb40874f598732)) (q (w 0x3d7650f88e29eb7 0x286a7afc399115d 0x1dec11d4a1b8516 0x155c43b477b8e7a) (w 0x330a79dcf3b0c1e 0x330a7b0c8b51c76 0x3d842e0897d1c72 0x36b44384cc39e76))) (q (q (w 0x22bc2e089709b5b 0x2d3e08c8b4e9e77 0x25d27b0c4b50e8d 0x184430784b50aae) (w 0x17041808ca09ec7 0x3d9665688f89943 0x198c3224f678ec6 0x3dae195896e9ed3)) (q (w 0x24aa7b6c5270dad 0x184c2d78f6f8952 0x16bc5f84f718c1e 0x2ba412a888097e3) (w 0x2ba4581888484ab 0x22141e4887e9103 0x2ba6146898c90ff 0x2c0e3f985310b25)))))) (q (q (q (q (q (w 0x345a412c1ef1049 0x1d427b9c76d13ba 0x33e2066c0cd0e6a 0x3dcc457475199e6) (w 0x279c5818bec9eeb 0x16c45a74b0396ae 0x21dc1958860969f 0xf9c1f2828b1eef)) (q (w 0x11fe028847e9ef3 0x23644738c5111c1 0x1f3421f48e791ba 0x16bc43547cd894e) (w 0x37fc4684c5190f2 0x22c41cc89769bff 0x22c408c894e9ef7 0x10fc51889e29efb))) (q (q (w 0x16fc2dd87c29eff 0x16fe2af876e8b77 0x2f42690cd210639 0xe2c4b84f81866a) (w 0x3e162d789709f07 0x2fb2581c1251605 0x38e43a34f87824a 0x7bc7028c7c9f13)) (q (w 0xa0c3a085ba9c0b 0x34827c5c3350666 0x34863b2876d0166 0x2e0a7c6c28b10e1) (w 0x134c0f14f8f8576 0x3e460ff8e1289a7 0x3e4e4f38763010d 0xc727cacf0719e1)))) (q (q (q (w 0x3e660f28f978642 0x23ca7cdc27707d2 0x345a7cec93b0192 0x11d45ff4f9f8ec6) (w 0x78a5ffc7050e12 0x4644574ea79d4e 0x1fc423785949f43 0x3e8e2d68b850e8e)) (q (w 0x3a9a7d2c2090011 0x1640b54ea79cda 0x24ec7b988a69f4f 0x38de71b87829f53) (w 0x59a7d5cbd116e1 0xee47d34fad80b6 0x3ebe2c081129f4f 0xc727d8c0ab0211))) (q (q (w 0xd2c6424fb38442 0xd041678e0c990b 0x3ede1468bde9f6b 0x19027dcc3cb1f25) (w 0xb145c14fbb843e 0x6940d6885a9f7b 0x8de25182369f7f 0x139e2ca84e70b25)) (q (w 0x25aa7e0c28d12d5 0x3f164988fc3894e 0x22d27e3cce71149 0xcac49b4f2d9e5a) (w 0xcac4be4fc991de 0x294e1e48a529f97 0x389a7e6c1a51149 0x88400b4e27834a))))) (q (q (q (q (w 0x3f3e2d7894c802f 0x14c0044fd192e2 0x3ece7d981109fa7 0x19942014fd58696) (w 0x139627287b89faf 0x228a7ecc18d1145 0x45c0bb4fdb8b62 0x25aa7efc18d1fbb)) (q (w 0x27dc4654fe18e3a 0x3f7c45749f7921a 0x3ac27efc90d1196 0x241c46288a9031a) (w 0x25ac738896e9fc7 0x39c44894fe592c2 0x345a7f3c90b121e 0x21c27f4c5b10f22))) (q (q (w 0x8743204feb832e 0x65c42d4fed8452 0xa3c4384fef831a 0x26b47ef4ff192d6) (w 0x345e68b8fe29fbf 0x23427f9c19710c5 0x24fa7fac915010e 0x30c47064f2f9e5e)) (q (w 0x78415a4c3181b2 0x346c42e4ff783be 0x36449f4d1b9fde 0x24cc14788669fdf) (w 0x3fee0c68b749ff3 0x3ac468bcd171141 0x3ff60f282309d63 0x24120c4c1891155)))) (q (q (q (w 0xffc61847698ed2 0x27de4fb894c9fff 0x248a800c18d115d 0x2212801c8930356) (w 0x21f2802c1990326 0x21f2803c1990356 0x40264458883010e 0x24da805c4b51379)) (q (w 0x3ac2806c8870ad2 0x21c4354eb19cce 0x195c6b7500f90c6 0x35be147869104ee) (w 0x40464878087129d 0x244a6b7cb771add 0x244a809c953024a 0x402404390158ad2))) (q (q (w 0x15a442c50099b7e 0x184480684a910ee 0x15a44be50178c1e 0x345c45e50199132) (w 0x405680a88829a2f 0x24e280dc5c11169 0x38e280ec8a50b82 0x407e309860f0b5e)) (q (w 0x22c2810c0bb0ec9 0x4062811c9770b82 0x251a812d0170b5e 0x25f2813c8990ab2) (w 0x409480f501ba036 0x40a60bb88c2a04b 0x184480684a71321 0x21f2815c6070c1e))))))) (q (q (q (q (q (q (w 0x2162816c1970352 0x40b6816885d0326 0x253c435828f04ed 0x40c61878e48a05f) (w 0x6a444585af1131 0x36b4819c84b18a2 0x254281ac6071572 0x22a44aa894f0602)) (q (w 0x33fc497430192a6 0x221c49b88671266 0x25141e7870892a3 0x14a405743cf928e) (w 0x2db281bc16502d6 0xfda5a6c5af169a 0x40ee0e49039855e 0x21445f687e517cd))) (q (q (w 0x399c8104be78176 0x64c465503d9196 0x25ba81ed03d207f 0x1a0c37250418e4e) (w 0x1a0e4288999109e 0x2d364818b4d1255 0x1d92821c72112e1 0x16a45f350459cce)) (q (w 0x2f9e2ac819316ae 0x399241ac5151069 0x8c5834e658e4e 0x40aa823c31d0a9a) (w 0x4542d48175135a 0x12c824c5a70b3e 0x41364ee8178a097 0x1fd40048e672095)))) (q (q (q (w 0x18f46dc504b89fe 0x2cc18e8b450a9a 0x412e39384ff2096 0x413e1ff85231735) (w 0x282a828cd010b0d 0x149c5b0504fa09e 0x4122829ca0b0802 0x3840048b49009e)) (q (w 0x18a48238bb50166 0x24fc39384ff2096 0x64c0758e670e56 0x129c4de5049a07a) (w 0x24a44a08ab92097 0x2ef42c350558c0e 0x1524004841b009e 0xc443fa8ec50a9a))) (q (q (w 0x414c35786b30c52 0xd24395905509fe 0x3ac73386072092 0x225ded03d0326) (w 0x1fd42108bc51a46 0x39d454d8008a093 0x18a45da8d01168e 0x24fc27f87272092)) (q (w 0x3f8a5ded03d177a 0x20144ee8d1716da 0x399c3038abb2056 0x403c14790109a03) (w 0x20143c289dd04ee 0x399c6d686131a2f 0x20144ee8eb09fc7 0x3ac63038abb2056))))) (q (q (q (q (w 0x1fe430990251b7d 0x7246d681770eb6 0x399c0b6816f022a 0x406478c8dbea093) (w 0x36fc7b85053a02a 0x405c8128c5112aa 0x3fd67fa89549ee3 0xda7fcc4931ff1)) (q (w 0x3dc282ac2af0392 0x2d3282bce67135e 0xfda5a6c939201a 0x27a414090599802) (w 0x2cc0f290570392 0x9da82dc31b0632 0x41547338dad1ff2 0x271c3c287cf080a))) (q (q (w 0x40ac1fe88050ff2 0x41242d485e90906 0x794104800900aa 0x78c0578e49076a) (w 0x181c82d82cf0d5a 0x3ac481e893f09f6 0x64c5de872b0e4e 0x27146874ff981d6)) (q (w 0x151482b864500b2 0x17a282ac31f0166 0x1542c3904907fa 0xc4c31e80090a96) (w 0x181c6cf90550412 0xc4e27d833f015e 0x78c18986ad2061 0xcfc1f983f107d6)))) (q (q (q (w 0x24fc0758eb11ff2 0x1cac0c9903d177a 0x416c68043138e4e 0x40ea7fcc31b0166) (w 0x18f42a65031876a 0x40c482b503b863a 0x4126393872b1a02 0x152481d841b20a1)) (q (w 0x78c82480b30a9a 0x1cac3038ff9059e 0x9ac0044ff98e4e 0x1acc50584010cf2) (w 0x19e41354a0b8fea 0x152420d85870802 0x282c18880090a9a 0x3fe419f83f107d6))) (q (q (w 0x3ac30383130fea 0x64c81e8bbd127e 0x3f8a189c7270e56 0xc744ee81e52012) (w 0x41247b880b3100a 0x3ac75881e32062 0xb3c39587270326 0xc4c5de826d173a)) (q (w 0x367e3148d9e9417 0x124401e8d6f12dd 0x2adc0bb9011201e 0x2dc3c289dd0f9e) (w 0x20143fc87ff016a 0x36b47b8905712a2 0x1f3e0c980eb1cce 0x3b5c4a8c0470289)))))) (q (q (q (q (q (w 0x3ac405787cf1adf 0x3ac30382ff09f6 0x64c81e8bbd127e 0xc8418987270e56) (w 0x282c1f583f3067e 0x1acc1888b048f9f 0xc4c50587cf209e 0xc4e81e893f0e4e)) (q (w 0x1f3e35685450c8d 0x184c322849d1a1d 0x243a505c54f0a86 0x129c4bb894f14be) (w 0x282c2a384050926 0x1e843e887f90f9e 0x1d743b0875b0706 0x14c0e4817907ee))) (q (q (w 0x2d3468080090562 0x399c395872720ae 0xc7407080b3174e 0x38aa3b0c34503fe) (w 0x28ea3e7c1df0c52 0x4541b589150b5e 0x13ec2928b9a9417 0x282c0b380af07fe)) (q (w 0x72402983f70706 0x1cac8158d010b52 0x1e843fc87cf0576 0xac40bc875d0eb6) (w 0x2cc07090570012 0x1d841a281df1cce 0x345c7b845258e4e 0x267c72147cf9cce)))) (q (q (q (w 0x724029809b141a 0x243958eb10f9e 0x8840fe821d09f6 0x149418e904703ca) (w 0x1c9c3b083450c0e 0x64c075893f0626 0x1e9a189cbbd207a 0x184c3078c511f9e)) (q (w 0x25523b0c9af0a4b 0x1d823d3c915024a 0x36f23b0c1931d6e 0x21da3e7d0151ff6) (w 0x15a46df89911dfa 0x26be07586072032 0x399c5de80b30ec1 0x32723b0c7270e56))) (q (q (w 0x32743b04a0b81c2 0x40f4189893f01c2 0x2d36664854a8ec3 0x34065bc84210d5a) (w 0x1c9c6808e8d0419 0x1d8418d831d0e56 0xc4c81e826d127e 0x345e24185e89a1f)) (q (w 0x27da4d7c9af0a49 0x26bc40289dd1cce 0xd244d7cbbd0326 0xc4c64f8d0f0e56) (w 0x2ef6200858693ef 0x2e9e0ef8e63174d 0x7f40048065135d 0x1cac3938761063a))))) (q (q (q (q (w 0xc4e18989f7068a 0x1d865f18fa51669 0x38ac31481e31dc6 0xb4c42b893f0e4e) (w 0x26bc1a28e64935f 0x9b418982d310ae 0x4c42d04313a07a 0x25f43d188b4935f)) (q (w 0x2d544b949f79226 0x129c80e4d0f92ee 0x24e2731c60f0c26 0x2d32732c93516aa) (w 0x33845254b4d8842 0x33244e389c518ba 0x338672484211922 0x64c758c0b32089))) (q (q (w 0x1cc4251876e9daf 0x11cc4bb89330b72 0x12c478089389f9f 0x184c780cfcf094e) (w 0x26ee4dd8fcf8c1e 0x3f8e13c803b02ed 0x2dc4dd80390111 0x399c0c99045016a)) (q (w 0x18ac724820904da 0x22639587270626 0xc4c3158b4d1d6e 0x1c9c81e893f0e56) (w 0x1e147f14eb79dae 0x3f8e4f3876d0ec6 0x3adc76b83131901 0x8c5684eb784da)))) (q (q (q (w 0x3e460ef8f909daf 0x64c73380b302f1 0x7f44f3876315a2 0x3e440ef8e671c26) (w 0x9b41898eb7068a 0x3ade2b490409c27 0x24a479cc4a71e71 0xb3442b4ff99282)) (q (w 0x399673289369ff7 0x2ad41d0824f0011 0x343c4ba424f859a 0x24fc3158ce0956b) (w 0x24fc3158b4c9a1f 0x40f439380891a1e 0xdf2044c72b0626 0x3f144134d0f9516))) (q (q (w 0x78c1d18d0f022a 0x315a804c0b3059a 0x3848048b9d07d6 0x64c73380b31ff2) (w 0x1cac0448e13207a 0x2d43b24c5784da 0x26f45ab8fe31e02 0xc740f2820d0016)) (q (w 0x2ad2780c26d0326 0x3c041908e652096 0x64c7338c570e4e 0x315e39580890626) (w 0x27044398de11351 0x45468749c190ee 0xe8c05980e117da 0x399600d820c9a1f)))))))) (q (q (q (q (q (q (q (w 0x2e747368d0f063a 0x20ec64f89c09a1f 0x2ad44de89b1096a 0x24fc3938d0f0642) (w 0x9b4395808918ae 0xc4c81e81931cce 0x29d455d40899c26 0xe940e483f68627)) (q (w 0x7747588e948393 0x2401c89ba98af 0x2cc05a80b71daa 0x399c1a281dd208a) (w 0x64c70980890e56 0x2de0598764816b 0x8cc1be83a50625 0x16a43c2804704f2))) (q (q (w 0x243038b570eda 0x2dc18e8ed503ca 0x2240ee8345016a 0x22670981931cce) (w 0x22205ac4210a95 0x26c456740899d6e 0x218a4ddc64b0627 0x244c485890f19fe)) (q (w 0x232c3908088959f 0x282c680831a8113 0x28bc341860c9417 0x12c441a468393ce) (w 0x2d5c4e4883b095a 0x20d632589b1137a 0x224267fc6291cc1 0x150c5a04d0f8112)))) (q (q (q (w 0xa3c53f4e138042 0x71482c4ed58bda 0x79476a896a9e03 0x1cac43880b7063a) (w 0x1e8e3d188b09fc7 0x3b547fcc977121e 0xc6c18e82bb03ca 0x399c7f14ed5816e)) (q (w 0xb3c758831a9fc7 0x1947e7500983c6 0x411451780c1018e 0x3f3e01c8e6713ce) (w 0xaec3d18fdf1cc5 0x3f3c49f8e0d1416 0x24818872b1cce 0x3f8c8048eef0e4e))) (q (q (w 0x1e8e4b8890d1a1e 0x1a0a505c72b12d5 0xbf40b786b90b52 0xfb40f182cf0156) (w 0x3ed40f14f019e02 0x14c7804fb5927e 0x40c44b78a0b0012 0x3fac45789711dde)) (q (w 0x399c3d18185031a 0xfda3d1c7271a1e 0x3f443064f018782 0x3a5c72e89e7145e) (w 0x1274032804b008e 0x14c1e04e978136 0xb415883f71d2e 0x3ac40c2819710e2))))) (q (q (q (q (w 0x7fc18e831901b2 0x243d181df03ba 0xf067338d0f1dde 0x1da673387692051) (w 0xce40ec82c11e45 0x195432b8eeb0f36 0x1a0c41d882d0dca 0x1aec5aa89b1170a)) (q (w 0x22644498895112e 0x2cc5f641d99106 0x5a404c81150212 0x33040b5409982de) (w 0xad45ab82650b52 0x78a132c26d1cce 0x2d5c2d480990156 0x3bbc1fb82652062))) (q (q (w 0x1c9c0ec81c51f22 0x22431683c10e56 0x300417f83d91cce 0x59204cc3c11f22) (w 0x2ac132ccc11fa6 0x3e44438903103c6 0x2646008197038a 0x1c9c0ec8eef1f22)) (q (w 0x399c044862d0782 0x26639582ff07b2 0x399c04c8f3b16ad 0x387204cc0992002) (w 0x155c49f43c181b2 0x43405582d88d07 0x21da3cdc0d91c1a 0x1e8e4ba901b1ec2)))) (q (q (q (w 0xb6401a82ef021d 0x43428f8aae9c3b 0x3a5e06c8e0d0a92 0x106c0e280351861) (w 0x152c27d81ff0782 0x36463b8549063a 0x25bc2ab8891127e 0x155c7da4eb18a9e)) (q (w 0x3cba79dd03112de 0x153c79d8c8501b2 0x3a5c7974f3b839a 0x343c0e68f3b1ec3) (w 0x2642a780891d62 0x106c70e4eb18e4e 0x3647068c770a96 0x25bc4488557127e))) (q (q (w 0x3cba70ecf910a9e 0x3d840e6854f0f36 0x3ac470e8891039a 0x22404c854f0e4e) (w 0xa3c4e88d708133 0x12d414786908f37 0x3b5c18e49d18c96 0x216a70ec0d90a96)) (q (w 0x3b545ab88790b82 0xc74011820c9d63 0x24fc06c8ed58a96 0x2e7415d89f70aae) (w 0x88461849f78a9e 0x3642a4831d09f6 0x244c7ee88b49daf 0x346c73387690aae)))))) (q (q (q (q (q (w 0x1efc337864c8ed3 0x1b1419c87991426 0x20ec4d483130d86 0x26c4410864b18b2) (w 0x7741588f008673 0x27444b5464d83be 0x25844d8882110e2 0x1b0e393872b12de)) (q (w 0x21c418e8197016d 0x9b42694f01843a 0x1014526893e89a7 0x124c63e894d0a9e) (w 0x25ac49881250672 0x279c3e9836b12e2 0x25bc4b0876d0e92 0x26c032849d121a))) (q (q (w 0xfdc15d80530706 0xb41588ba70012 0x1c9c26982111712 0x714361872b2062) (w 0x22473383d905fe 0x3ac2269cd0f0132 0x9b4395872713ee 0x346c68780991cce)) (q (w 0x3b5c3b446c389a6 0x279c75887630a9e 0x346c361872b0e4e 0x1b0e2698d0f1cce) (w 0x20d419c86fd0511 0x3fe44fb89a916ae 0x1a6404483d905fe 0x20841368b9d0576)))) (q (q (q (w 0x25bc4b089b11076 0x734326872b0e4e 0x399c2698d0f0d86 0xa2626990010132) (w 0x153c2ab8e1d127d 0x25ac6ef89a88673 0x1cac4b789610672 0x1c9c4d8883b04da)) (q (w 0xa2468780991cce 0xd1c44840999196 0x22639080890132 0x22a204cc28f1999) (w 0x78a144cb7516da 0x408c5ab43399dc6 0x134e4d887f91cc6 0x19361698ba7191d))) (q (q (w 0x2e9c42b83390011 0x4bc59f433985a6 0x8a432046c38482 0x28f459f476983fe) (w 0xe941fb81e304b6 0x18ac3b4826d1ff6 0xd1c1d281c507ee 0x9040238b3e90af)) (q (w 0x9b47fd81e30012 0x22468783471dde 0x343c1a3808918ae 0x2cfe08a817693ef) (w 0x408a5d3cfff0855 0x2d5c4de89c1096a 0x251a62bc9b11076 0x21a44a088a7127a))))) (q (q (q (q (w 0x1b6c3038c570aae 0xd1c36d864c927b 0xe940e283f68c9b 0x3642a78ed4991f) (w 0x39e26efc93d18ae 0x323c15a825b167e 0xd1c6ef826d068e 0x1b6c39589e70ec6)) (q (w 0x410468789f70c9a 0xad61368e670112 0x2241a38f01191d 0x2cfe68782b51cce) (w 0x884618851f021d 0x3642a7831d0a92 0xad459f893d18ae 0x193439583470db6))) (q (q (w 0x2248208d0f13ee 0xfda087c26d1cce 0xb340f18e7d0746 0x7341a382b5973a) (w 0x134e03284d28c9b 0x153c2ab8e97127d 0xac4647800909a6 0x43c0e6864d1712)) (q (w 0x224687872b068e 0x41044fb826d1cce 0x134e1d19038821f 0xd1c19cce830671) (w 0xd1c77788568c9b 0x24f67f5810e90af 0x24fc32485570dc9 0xac401680d90462)))) (q (q (q (w 0x20ec0f18e9503fe 0x22cc77789b1049e 0x19340c68e6710ae 0x134c13690410db6) (w 0xd1c0878185127a 0xad2127c0891a1e 0xad61368089030a 0xad41588c8f115d)) (q (w 0x43c0c6893d049e 0x1c840448d0f068e 0x170471d40899196 0x36c52a410f9c72) (w 0x43c4de424f9902 0x17046de42b596ae 0x67c15a90172032 0x22c215ac9b10ff2))) (q (q (w 0x26f2269c85b096a 0x134a326cdad206a 0x25da269c9bd170e 0x134c42bc8792016) (w 0x21ec2ac88a69167 0x181c55c88b2914f 0x274442c493d833e 0x2644bb49f78ad2)) (q (w 0x39ac3844b3f90f2 0x215c0cf84d2973b 0x4a47484857833e 0x16a44254d0f8306) (w 0x36b44de90350b4a 0x2ae409480750096 0x343c06d80df0012 0x2243958607036a))))))) (q (q (q (q (q (q (w 0x392c59f4ddf8e4e 0x20ac6d64b3f92ee 0x1cac0cf8089137a 0x26fc40f4e1d9bbe) (w 0xaec6808dbf1ee2 0x2ae406f831b168a 0x153c80c8dbd202a 0x1cac04486071c3a)) (q (w 0x26fe6ef819f0e4e 0x36fc40f8a410739 0x2aec48684d31b7a 0xaec27084ff12e2) (w 0x37c503831b176a 0x67c4df893d0c52 0x1cac04486071bbe 0x36b2269ce0b0e4e))) (q (q (w 0x1cac04489bd14aa 0x26fe06f8d0e903f 0x2ae40ec81a9103d 0xbfc0da89bf10e2) (w 0x1c9c39583d90c0e 0x134c0448c730c5a 0x37c5a682b4903f 0x207c31588571572)) (q (w 0x1c9c39580890c0e 0x93c6d642b589a6 0x93e13680890c26 0x6a40ec89d11125) (w 0x25bc55c824f10e2 0x181c17f81b5137e 0x1c6455b808907b2 0xad439389b10ff2)))) (q (q (q (w 0x26420ecc4d30e56 0x315c3d1898913ee 0x1c6455b81d9033e 0x1c9c3958607056a) (w 0x343a0ecce0b09a6 0x8246b1424f8e66 0x134e03082b58012 0x7660ec8dab0111)) (q (w 0x1e8e0c180471d21 0x2240ec81bb01a2 0xfc71f903683b3 0x6d41a3833f0252) (w 0x181c55c864c903f 0x2b3c44148579c16 0x153c81989bc937f 0x36b442b89f10a96))) (q (q (w 0x60c096801d0e56 0x207c00480db00f6 0xd241a38089036a 0x4dc762481f83b2) (w 0x27de1f981d890af 0x2ae4486827d1165 0x207c0cf83490c0e 0x281e39581d9068e)) (q (w 0x11c6608db70fe9 0x22450380df0306 0x3022503c9f7103e 0x50c0048a4189fe) (w 0x24f406f8183008e 0x281c39589bf04fa 0xc84044881f13ee 0x36ac0ec8349068e))))) (q (q (q (q (w 0x1aec41e481f8112 0x245448889131142 0x385a41ec27d1106 0x333c81b4a0781be) (w 0x2b3e0048129007e 0x2b3c0cf883d1165 0x31cc5038ab90e56 0xcfc19080890c0e)) (q (w 0x7641a28349068e 0x320241ec9f7103e 0x4b43264c5781be 0x2b3c06d807b0306) (w 0x1cac4df827d127a 0x27dc41e8c571572 0xc84044860704da 0xd141a48347067e))) (q (q (w 0x2246d5881f03b2 0x19361368b0083b3 0xdb21b5c27d06d5 0x9f41b4436d84fa) (w 0x18063008c7c86d3 0x328a40fc5f31e35 0x17dc5b9483d859a 0x27de2f98efc927b)) (q (w 0x3d4255ec3c91579 0x9f42784acf878e 0x2c063018b6289e3 0x20925b1c3c91e69) (w 0x65450d482587a6 0x26560ca89949437 0x30f25b9c3d31f6d 0x9f476e45f98bf2)))) (q (q (q (w 0x17ee2fd8eda987b 0x3b221e3c3c717bd 0x17cc5a74bdf8bee 0x315e3028764969f) (w 0x3d8a63ec27d19b5 0x17cc7f44ca38bea 0x336e2fe8eaa999f 0x31222fac5f51985)) (q (w 0x17cc52f4c4984fa 0x330e2f98f7294bf 0x3a8a687c3d51d95 0xf244f14d6384fa) (w 0x8de2fb823693c7 0x208a2fbc3d51781 0xf5c5ef48238792 0x2f7e1e58f089783))) (q (q (w 0x3dfa2f9c5f317e1 0x6345a74bf18792 0x315e1eb8c56969f 0x3812667c18d199d) (w 0x17f42734ddf87a6 0x330e0c68cc289cf 0x23a702c04b1ac1 0x36cc0c1408f87fe)) (q (w 0x5f41f7837a9b67 0x38761f982d30636 0x3b4471fcb2106f9 0x398e04481d907de) (w 0x318a4e0c4b51381 0x2a14281851b0802 0x2df4275896c98c7 0x2ae4459860f0602)))))) (q (q (q (q (q (w 0x6fc0c28727127e 0x1cac70e81150376 0x76473181391576 0x6fe3038089036a) (w 0x387634884b510e1 0x22bc4b88ca112d9 0x22cc438896b12de 0x25ea731c6071572)) (q (w 0xe0c5ce83cf19a2 0xc046f387e314de 0x149400487f90ff6 0x2cc0688ab91166) (w 0x181c55d81830032 0x25cc4e88978879f 0x24fc54f84eb10ea 0x2adc55d88b30602))) (q (q (w 0x181c55c85250ffe 0x14941808b7d056a 0x1cac0448ab91166 0x2e02180c6071576) (w 0xe0c1fb831d1d1a 0x1cac1368b3f173a 0x14943fd8a6f056a 0x2243038abb0e56)) (q (w 0x44400a80088a4b 0xc0406885250a9e 0x2241e78115026a 0xc060df872b03b2) (w 0xfdc1be825b17b9 0x2212dc12b074a 0x60c00c83cf9c0a 0x4d474845258272)))) (q (q (q (w 0xc040cf80d10306 0x224136825b0a4a 0x36ac39381bf03b2 0x1c9c19c425b8112) (w 0x96e0ec826d04b6 0xdea180c19f1cc5 0x4ac1d281830622 0xd1c1a4872b0602)) (q (w 0x2240ec81bf04b6 0x220dfc0891b56 0xb4c6ea8ee31da6 0x764044825b037e) (w 0x1241f7837c837f 0xfcc0bf8e8d0012 0x34c212dc1d90112 0x36ca180cc09003a))) (q (q (w 0x6fc06f81d904b6 0x3e9467f425b8112 0xc6c6ea83491dc6 0x37c12d82d3166a) (w 0x22604481d9037e 0x6fe45785b11299 0x2620ecc64b1999 0x1c84044425b8c96)) (q (w 0xce606f87a28113 0x25c2044c08912b1 0x157444843498d76 0x1e8e74f88c88a4b) (w 0x25e62d18dfb0b3d 0xdda4e8c2bb06d5 0x2d5472543778576 0xe9467e4b3f8626))))) (q (q (q (q (w 0x2e7639689589703 0x14ec6bc840d1295 0x33f6255860099a3 0x33fe43b8967126e) (w 0x3922292c525127d 0x7644844d31840a 0x9f4487890b10c6 0x24142ab890883b3)) (q (w 0x76613e81d9120b 0x2cfe1898b3f1cb1 0x22826d9cd3111c5 0x243c48488631942) (w 0x328613e89151222 0x231a6eacef111c5 0x62668d886d0312 0x218a55acb3f1569))) (q (q (w 0x233259fc9090bda 0x22c44a781b517ce 0x224c4ad8b871716 0x2f9e0c289771282) (w 0x251a68dc55712b1 0x38726f3c95f0aae 0x37743734dfb8c96 0x18d400981f09c3b)) (q (w 0x392e4f88ee683e3 0x22ba72cc2ed05b1 0x24340f18b75076a 0x2dd41d988ae9cc7) (w 0x7dc465890d1cc6 0xc6c18c80b301be 0x382c3b689dd1cb2 0x36f66de88aa96eb)))) (q (q (q (w 0x39662b484b510b1 0x192c2b484b51771 0x220c48488630d76 0x210a731c9111216) (w 0x88c67048439806 0x88e6488d49169a 0x2d360238db71811 0x60a044c08911c5)) (q (w 0x355c2014ce1948a 0x1fc42c9894c9aaf 0x30a661484029b6f 0x2ed2735c54f1809) (w 0x25e627f8979168e 0x76613e81d91225 0x216259fcb3f121d 0x17b4434885d2042))) (q (q (w 0x291a73ec9e7145e 0x155c4ad4a47895e 0x25624a0c9751282 0xc725b5c93116d6) (w 0x24144894a95952a 0x3a562d88952920b 0x3a7e20281e50c6d 0x3641a3854b063a)) (q (w 0x20442b4854f1122 0x222751c27d10a2 0x27c419c40898e5a 0x3a3450f83f49d57) (w 0xcfc6ca43f387e6 0xcfe1f5834507e2 0x39b418c827b06f1 0xfda13dc29d0546)))))))))) (q (q (q (q (q (q (w 0x250a13dc27b07e6 0x9ec1f68a791d1a 0x258213dc089067e 0x2adc4b5896f1bf6) (w 0x9ec3958e0b0e32 0xaa604482a90502 0x26244c8898b0c69 0xcfe42889bd1022)) (q (w 0x241473181c51941 0x9f44898915121e 0x27044b543eb830a 0x26640c28557137a) (w 0x71480d43f390a2 0x17b465183f59572 0x28bc1f9897510ee 0x24fc1f5818513ce))) (q (q (w 0xfae390872d0e56 0x21444cc89c11379 0xfcc751896087e7 0xfac0c2872b12d6) (w 0x243413d872104fa 0x25bc13d82a907ee 0xfce1fa874687d7 0x2247468df107d5)) (q (w 0x1a2c335826a87d7 0x192c25a87ff156e 0x243c4858863167e 0x71473e8be687eb) (w 0xfd413e88b3036a 0x26f24a1c557030a 0x21dc13e84b507e6 0x250c1f9c9751226)))) (q (q (q (w 0x6143968721127e 0x111c61849438e56 0x71403b842b09f6 0x153c80a854b0a92) (w 0xc540c2872d07ea 0x38440fb872b1286 0xfac1678e8d0012 0x22413d82a907ee)) (q (w 0x262e03b8dac87eb 0x1d1c2a78b451fa1 0x9f40c28721137a 0x7dc4a1831507ea) (w 0x9ec1fb82cf1c22 0xfac74680091316 0xfd639580890552 0x254c4fb89ad010d))) (q (q (w 0x2fdc0398ec5119e 0x244c43b81e3047e 0x250c1fa897d12ea 0x2470881f7062a) (w 0x3a3413d872b059e 0xaa41fb81850112 0x372211fc72107d6 0x1ffc4098bb9156e)) (q (w 0x2cfc14c864b096a 0x2454487890b10c6 0x7662ab827d03b2 0x6d442e85ed1199) (w 0x279c4598765145e 0x7940ec8557030a 0x2cc49f81850632 0xaa41fb823f0636))))) (q (q (q (q (w 0x9ec390872b0e5a 0x1cb4395872107e6 0xaa41fb818504f6 0x203c27486b083b3) (w 0x27bc5dc87f90d72 0x218c44190150c96 0xa6613e890f1216 0x38543118d3520a5)) (q (w 0x34d219fc9bd067e 0xa6419f43f38c52 0x3c641f989528533 0xa644be8913119e) (w 0x383406f80091316 0xc6405981e503b2 0x1cac1ec823f0636 0x224746827b0e5a))) (q (q (w 0xfac15483f7030a 0x2247468df10e42 0x26f44c5800883b3 0x155c13d8e0b1d1a) (w 0x8fe3958089127e 0xa661da83b31b75 0x9f425a87472036 0x8fc4ba891310ee)) (q (w 0x1c84746827b0e56 0x8fe04481d907da 0x622154c1f71801 0x1cb4773823f0532) (w 0x2240ec83ed1d1a 0x9ec0ec8b75047f 0x9ec70542998112 0x3ab45fb8dd0867f)))) (q (q (q (w 0xfce3a48a5e87d7 0x222c43e89b91131 0x26f42a785690782 0xfbc19c8721067e) (w 0x38440fb872b1316 0xa64746800907d6 0x2240ec83ed047e 0x20141f987fa867f)) (q (w 0x244c43b88cf13ee 0xcfc4a9897d12ea 0x1c8414c800907d6 0x3a341c1827b0e56) (w 0x8fc19c808907da 0xc7214cc1d907de 0x62481680d90552 0x1cb411f83390532))) (q (q (w 0x6260ec83ef0112 0x2240c48e8d1be1 0x395c5394189973a 0x81418c8ef31de2) (w 0x626044872b0312 0x24708830f1b3d 0x22543258d5283b3 0x262480c89911076)) (q (w 0x382c55a89b10ad2 0xc8413d872b0e42 0x8fe3968189068e 0xfc4044872103b1) (w 0x7664b7823f0312 0x26f211fc4a70c01 0xa6613e902d1572 0xa642a5854f1379)))))) (q (q (q (q (w 0x40b400e80190e5a 0x9f403e8dad00f2 0x7640448069137e 0xd1c395832104f6) (w 0x2ae44d341d98312 0x2a7435686490fea 0x7418f902d1b5a 0x64034807900fa)) (q (w 0xd1c190872d0012 0xfc4102862b1c22 0xd1404481d91a62 0x2e744b7872b0312) (w 0x401480388be8113 0x248c12d88648313 0x2bda0ecc3c9123e 0x181c0ec88d7066e))) (q (q (w 0x884106425b90fe 0xa660d4886484f7 0x38aa154c3371121 0xc3e1698629107a) (w 0xcfe1698a571669 0x1cba1a2c135061d 0x167a1a3c0890c0e 0x232a1e0c5a313b2)) (q (w 0xfbe1e583ed9452 0x232a1f8c0531751 0x33e44c643f387a2 0x2d5c5b88eeb17a2) (w 0xf941c5891087eb 0x3292274c6e10d76 0x338c55547ff8262 0x2192407c08904b6)))) (q (q (q (w 0x2aac40781a919c6 0x762407c08910fe 0x203c1e881850372 0x224555877311ae) (w 0x1d413d8ba683b3 0x3aac004831d0362 0x221406c854b13e2 0x153c2ab85691232)) (q (w 0x7660448aab03b2 0x2ddc253806f11b1 0x21fc0d5833704b6 0xf2447080891556) (w 0x333442f425b83b2 0x4d41e8480f92fe 0x204e55581b90012 0x204c42f81ad101d))) (q (w 0x2384325808904b6 0x227212dc1d90792 0x6c44bf87cd1b52 0x2a0c023804b030a) (w 0x21fc75580091026 0x192c12d856911be 0x181c0ec83c911c2 0xecc0891556))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(11,126455515504777),(18,370242004494155684002153376734995881852945),(27,515043509127709532471063355532),(38,1103484725190942859),(47,111611974123661),(64,62871780463815627174445190),(66,113261375897744),(67,1288079525166710815),(68,136352395354206),(70,1080987069898670224),(71,1008923428546789520),(76,279805884528897659532036276241),(90,1040450275608486038),(91,680095224940462111),(102,25993897478173524536410118),(135,76169927396920719559073873),(166,386576056749472643801173466243810168381466),(167,1013428126947156118),(196,864778000075071521),(207,702645114417979425),(223,119857237205085),(224,1013416029702013078),(228,7121285486749087408273),(236,2765619113909139513026215709660088863443107903),(237,222104838832168),(244,31131758528153741401669642),(248,59485062437019035034756677438475403335),(269,36271648864101102483046444),(273,74962330121229603585056975),(274,101716571013289),(277,900821639964467334),(282,2176963526717933445159),(283,12987052816778924777545),(284,1918668573440794230794),(287,12322934004627232448591),(292,837766299459616934),(295,6789226065828525613194),(298,1116992773347090489),(304,131957301805227),(306,6936696433976766767238),(309,8707709978488713052299),(317,1035923583015133318),(318,516155),(324,708167594684214036332414230550),(332,7084198295981418356761),(340,83571004416057),(346,1040432681274564746),(347,1080969475564880016),(348,37783212025546802511446066),(353,17833685210871661313736710),(370,1013428124329918599),(371,14020088496554242416693),(376,1094498968963571893),(377,102816753819818),(384,1089990971020722311),(391,76171477315283363783172250),(393,4464580491881910616120),(412,968375087236645023),(415,73450729886136376067539078),(418,623996742166801316111747113099),(419,9298276037810878947422),(420,138546586230899),(429,1116998273120780461),(436,1414163272303001642),(437,1414163272303001626),(438,1414163272302936090),(443,846779545692618803),(462,104575551798932480008347677),(463,37478951172067865624117276),(467,1139516821147566234),(478,1135012671898730652),(479,8154442779661491069126),(480,120960977617030),(482,4612109392530448465962),(483,4464535439940503601184),(486,96768768655494),(487,8929210537654111912070),(488,824246703410593945),(501,8966104026350548803723),(502,11745148958),(503,96216260550719),(504,66497856761726133561598091),(505,824246703075041310),(506,170157302256682525789880618200588611813408),(509,36271058496239748084465688),(520,1878064824006098994),(521,6937391252185562137352696987500616),(534,8486466158589753508040),(543,12987016787981905813536),(546,128107534688406),(549,1121530461661241528),(552,127007083249801),(557,2878034390303264292870),(564,981899081869263046),(571,64987511112390551941013536),(574,3579091724402445123609),(575,130305953980587),(576,66498484158208914712928410),(587,7969961829225159319755),(603,29017319088589939268976656),(606,132505379938511),(610,116562259992721),(614,123709286916241),(615,132505379938449),(616,1085466478122492072),(617,1040432681274564753),(619,102266997956777),(620,1080981022584717456),(621,13577348635934797389872),(622,111225640025577860217970735),(626,284752506234715910802440798214),(627,856689267197407851383156326406),(628,53174028635072196631058332996952637472),(632,309514329630174497402702397472),(649,37783396411922195216072729),(654,1135041812513841332),(658,117657945710681),(662,73752592536779443454320793),(694,6368958884011645846577117779017768),(704,136903761952921),(706,14832836817),(716,66801232180508277658476742),(733,1837521980522823709),(735,14315218390085811142728),(737,29017651170518961222123548),(738,37480131907821365445066780),(749,139103322218696),(751,106115288629401),(757,1135030266232520860),(758,106389641527148872540094481),(761,4612208489316584243260),(762,7140032177226189398194071995605024),(763,11437373169657520209951),(764,240188175866973202366140203030),(765,12323460919185893883983),(768,1504258906229702735),(795,13208413754460270542886),(796,108205613165563492789141574),(806,1080969473349263407),(813,1085494518957334697),(825,4132561606655254822952),(826,4575283473772280610860),(827,8892375592454766067885),(833,117655865139289),(865,869297544030822539),(868,931043344219167655751412285492),(869,7504798598752878630140239046606888),(874,136355885244595),(875,9298262511619103187123),(879,7708226811039945284971416212938800),(888,75264598406563314047271062),(891,131957033476281),(895,7627097172625338603273428251639856),(905,130306960498860),(908,28454928446),(920,213856219643910),(921,100615985488010),(922,216055242899462),(923,216057524879400),(924,213308745809960),(925,34456525915544702910005266),(926,222652312666118),(927,224851335921670),(928,224853617901608),(929,3449143),(930,279805883901577742343670726688),(931,3579091739247529934880),(932,3547451),(933,123709286916303),(934,65289410570967669760229521),(935,3514641),(936,225324734113190033643867955206),(937,3449113),(938,3350811),(939,3416349),(940,3514653),(941,3383583),(944,8966158069546815512714),(945,3514655),(946,423372451981025302),(948,1040455771018895529),(949,36270136028414079079350296),(950,28991799358),(951,213310893555784),(952,3187043),(953,102815008776326),(954,3186983),(956,3186987),(957,2140020494574620327942),(958,2398346971951317467168),(960,20334755902),(962,3547439),(963,3186995),(965,3350835),(966,3383607),(968,10588867999156358742048),(969,10588710351726105116694),(970,3547447),(971,36269877760486248263516184),(973,34155991750262405615443985),(974,3350841),(975,3383611),(976,3416379),(977,8486430102296889712670),(978,13872496542762679066649),(979,9298140900131283918875),(980,10551929453568162258970),(986,3547457),(987,3468267139824309649430),(988,3099395317538511470598),(989,3187015),(990,916177787583101432530488442964),(991,220457719136328),(992,222656742391880),(993,224306009833544),(994,3285347),(995,3468267135425726201894),(996,3099404326940615180298),(997,3318091),(998,34155991763780352463994912),(999,47524931347453296399949773378207080470),(1000,3481935),(1001,3514703),(1003,27506272503543844001349638),(1005,3187027),(1007,3318099),(1009,3383639),(1010,3449175),(1012,3514711),(1014,1040455771153162409),(1015,3383643),(1016,3416411),(1017,3514715),(1018,1040449725516931207),(1019,396364600662482975),(1023,986399382491603083),(1024,1099011914909311159),(1025,1824024375511933004),(1027,73751411801024293963628692),(1028,114363101438023),(1032,3449191),(1034,33853797224871843798024232),(1037,1085494518957662409),(1038,4132561611054912176172),(1039,12765583798204147130397),(1041,299615645646426766220542205984),(1042,463922442357047343),(1043,240186966941153587736965496854),(1045,1695903),(1046,3416435),(1047,3449203),(1050,20605488388512722794067303033911885856),(1052,2535600817008984084450777093382206),(1054,8966135536155247419546),(1055,100617260548231),(1056,96716463925155532466552861),(1057,4237642504136466491769222900821201007961079848),(1059,37783396492988639789695036),(1060,36573880323514957748928556),(1061,3579091739248066953278),(1062,3383667),(1063,4612208495364099768382),(1064,28186492990),(1065,117659959230615),(1066,34760417753075723381891134),(1067,8966104026349407748235),(1087,864786796167815192),(1088,1116998270905163831),(1107,7895909108658951888924),(1116,100067236364351),(1129,13909137799641668452384),(1130,105565599940671),(1135,9150593984535890436142),(1139,6937183316949163745137512682283054),(1144,963870386419859479),(1154,9150593984536695742522),(1182,12987052816778052313120),(1184,9150666047630171045977),(1192,119859250970779),(1212,5111781311830288951767624748089500),(1215,864786795631353905),(1216,12322934001327489499206),(1217,8929215044004330766538),(1218,2629919),(1219,9150621011627119288416),(1220,9150621011629736509529),(1222,3468280653922062172192),(1223,10588723866373949095968),(1225,5801383230797183359292692140400662),(1226,28412155089900787583860753),(1227,102816283074587),(1228,3449209),(1229,299615645461891771489036132384),(1230,8264979067335235330075),(1231,9150593986187708997784),(1232,119311441690777),(1233,3383599),(1234,105565331505215),(1236,13872496542763753201752),(1237,8486484160886587252763),(1238,2892063),(1239,8117553796212875042955),(1240,27716730942),(1241,3088695),(1242,21542715454),(1243,4464634535077439062072),(1244,37782510941179012079419423),(1245,36574175471425635465281592),(1246,3579091737048506679328),(1249,100615380738099),(1250,1117024664621293736),(1251,9150666051479267770566),(1252,36574286196931022201487422),(1253,1094495670428688586),(1254,1663110),(1255,119311240405195),(1256,1414228693312036890),(1257,36574175471425634928410672),(1258,71334740879533037279838348),(1259,954876934080757899),(1261,120960977592459),(1262,3547423),(1263,91277699689437103546294314),(1264,4575283464424284061736),(1265,11806425149669892284448),(1266,8855419025868775497821),(1267,28723363902),(1268,28411527860064937077628950),(1269,8855139778499468304443),(1270,101167352135703),(1272,118209916428351),(1273,105565331374143),(1274,968386083359498375),(1276,1040440377856114857),(1277,1008911880251637793),(1278,111225640025567413313937456),(1279,68457696234288978104637167672406442016),(1280,1044962120431952007),(1281,34456378341592113233592338),(1282,11437526296992653131814),(1283,968374535937319046),(1284,11806479192865622130736),(1285,1581168),(1286,118211527385238),(1287,86441664369585259001667609),(1288,102266998014131),(1289,220455571390504),(1290,123709622419609),(1291,191870416814152),(1292,1044962122311065775),(1293,28412155107915186093342737),(1294,1139531116141191322),(1295,102816082649222),(1296,846779546028163206),(1297,3121505),(1298,968361891486449817),(1299,52896371379905280191676494),(1300,11745353862),(1301,55314591967526261657600136),(1302,11806208974139200765984),(1303,3514721),(1304,2892097),(1305,309514329630138468605683433504),(1306,2744623),(1307,3121473),(1308,102266796490815),(1309,707150362641645626),(1310,102814874558598),(1311,240188780772735502628699062304),(1312,133605361377415),(1313,2580767),(1314,87421711769734),(1315,240185758052272508247472406545),(1316,1013431426891784399),(1317,1040449725382910154),(1318,1094495120471548102),(1319,119861130412127),(1320,3481903),(1321,2398346971951317434400),(1322,13892837510),(1324,120407194820742),(1325,299616551602750575809202159648),(1326,2629943),(1328,10588710352276196474902),(1329,2810143),(1330,2547999),(1331,1040432131183337622),(1332,139103053766856),(1333,9150593984536427307062),(1334,2892119),(1335,3416445),(1336,9150593972441799458873),(1337,106114953126063),(1338,990912328437547147),(1339,133055739748507),(1340,106115557187752),(1341,103366643826827),(1342,102816283836555),(1343,1589804756543856678),(1344,13023694084103609909280),(1346,986403780940742794),(1347,105563787214912),(1348,12215238719),(1349,102815948431494),(1350,120410416439430),(1351,11476885638),(1352,2892111),(1353,37783396483989687744757812),(1354,6789226076824715755670),(1355,1085494517078286505),(1356,14832607381),(1357,990912328639307915),(1358,1044962120432017583),(1359,8929260079443331440723),(1360,1134992872366907451),(1361,37782400143611082966302749),(1362,8486340029205837258813),(1363,123702105399360),(1364,138548934615101),(1365,105564794503231),(1366,1835103),(1367,116560246309013),(1368,66196252509633430609363084),(1369,8265123215508995563547),(1370,41875712504042078660083253263066447928),(1371,3481969),(1372,1117015867252736089),(1373,1135030266030686301),(1374,11806208971939372072977),(1375,8929070911221921120426),(1376,3039553),(1377,716158662750707862),(1378,968361341596418201),(1379,13892837514),(1380,14056711752231344865312),(1381,8486484158686758821927),(1382,986406530055766216),(1383,11806208971389213605905),(1384,73148498426729119146492038),(1385,842270998531358858),(1386,1135043461982617789),(1387,11437499272096421175334),(1388,13872496542212319518776),(1389,14020088509751603503133),(1390,37783396492985340583673906),(1391,13892837422),(1392,136352327213111),(1393,828762946816860199),(1394,13651153631026661179442),(1395,9298167940976341516444),(1396,34155622684767196247613472),(1397,1085485721589465289),(1398,96718529974004236018909216),(1399,1589837195895308344),(1400,13872496541113814548536),(1401,7084261359569871495198),(1402,11585073225236054728730),(1404,34457559077345613054541842),(1405,9298086821201158496334),(1406,1433759),(1407,1080959577744744497),(1408,3209985700644520198175),(1409,1967626492090249233019706968113183),(1410,1035946125889749142),(1411,8486470663288824971398),(1412,1013428127551529110),(1413,1094495120404332698),(1414,96718234826095207838384153),(1415,968390482010407111),(1416,1013431426891849943),(1417,995413729243398294),(1418,968388282987135177),(1419,114912791191690),(1420,123709622509772),(1421,968389382498336903),(1422,1013429223841546390),(1423,1116998273120706712),(1424,1400966),(1425,123709890977992),(1426,13872496542762007986201),(1427,8486326530506415587462),(1428,14631419999),(1429,136355885326525),(1430,58337054090517623562469515),(1431,1117012568180719711),(1432,981897978665754648),(1433,8539496118570289373311757392994342),(1434,1094477526070509718),(1435,14630510679),(1436,1237130),(1437,1094477526070542490),(1438,14362984543),(1440,977398780709625990),(1441,1967626492090138453476072975892512),(1442,1094495120471548054),(1443,133605831188693),(1444,1094498968963555482),(1445,118211594494102),(1446,8966085996007778377863),(1447,29319808829427026774695958),(1448,120410617782426),(1449,1094498968359362743),(1450,37783396492988639521259576),(1451,3579091739248066805792),(1452,3468402267056396288026),(1453,4612122917624525439038),(1454,27506161805062804009533446),(1455,127007620407462),(1456,990912328639299788),(1457,96718529974000387191210001),(1458,96718677547956825762299933),(1459,138554371711148),(1460,986391685037965471),(1461,554659401448988596361633202198),(1462,10551947470165694996502),(1463,1040430481714536615),(1464,1837537373954220104),(1465,36574175430877293685628960),(1467,2454451367624149564049094705676313),(1468,1040449725517127830),(1469,1013413832088191132),(1470,29319845736440270149648410),(1471,106389936675054052161355801),(1472,986394433816969373),(1473,423371354281492506),(1474,27918057534),(1475,37782510954694209008042013),(1476,100616656593031),(1477,4612122917624927993888),(1478,55616491349509745386070151),(1479,87421510402081),(1480,36573474423075646063656985),(1481,118761685926023),(1482,29319919527920163474620441),(1483,623996742240588306150480822446),(1484,990912328303329419),(1485,8486475169637500305608),(1486,1581152),(1487,14905478154052828536876),(1488,13208413754460270772294),(1489,824256049930616982),(1490,240188780772721991280060792854),(1493,1121523315976364201),(1494,8560329705974331457736),(1495,1040455772629491847),(1496,12765561280205473407007),(1497,869297544366366874),(1498,9298276039463033012434),(1499,7464233779847732961745848897241160),(1500,299616552193190518950048956448),(1501,10671497354),(1502,9150593986187239162008),(1503,986403780672577675),(1504,279803768724178316658479456278),(1505,101167352135719),(1506,1040450275608510671),(1507,100953275899617768179892303),(1508,134706416558269),(1509,8486488679886492393677),(1510,133605831123122),(1511,123623216985053249566662666),(1512,1842040971433844776),(1513,26297235985448724523532298),(1514,8117288054694580748427),(1515,23287545918),(1516,544757696257672149703024877708),(1517,66498742218954119836795020),(1518,11678351531),(1519,436884902009831455),(1520,8458366497383650343857979038072858),(1521,118209782145162),(1522,127008023044234),(1524,990912328639324365),(1525,118761685434439),(1526,3468267126628559306774),(1527,15975173135897138233376),(1528,279803768724178326555694850080),(1529,3468280653922062237728),(1530,114852565067372739238002739),(1531,96768768688283),(1532,101167351095319),(1533,225331384385924658206408327174),(1534,27506272508047443628711954),(1535,940872213068901044927098134600),(1536,106115557032093),(1537,37783101318056363772248104),(1538,118761685434451),(1539,12765709898993713274909),(1540,14430126215),(1541,103915929870504),(1542,4169401060405654708286),(1543,931039717331005828323848421448),(1544,972895731106177177),(1545,139103053611165),(1546,96718530118121073832067097),(1547,8929206035155875692742),(1548,1666456668710273139),(1549,1121523315976626377),(1550,968386083359547545),(1551,931043344219167655751412547668),(1552,972895730301067417),(1553,12322848430735546228806),(1554,6937420966373282454330931436748870),(1555,69520023853914703256535174),(1556,8523368657785053659340),(1557,309520072249205632218914324512),(1558,11843246596168608317472),(1559,299610809426589934044477620249),(1560,534855084556336815274632355976),(1561,127008761258150),(1562,986391685037965469),(1563,1040450275608019079),(1564,1089973926376063130),(1565,968390481809039495),(1566,11142869348494382333999),(1567,101716906573991),(1568,15200409884801068564512),(1569,846779546028187787),(1570,118207768879242),(1571,127558852821063),(1572,777500098112323837167787278395),(1573,96718677800186443045756969),(1574,4612109392530448449568),(1575,1845914700889494800027447644577810),(1576,9298140877039728304144),(1577,114852565094394337404878905),(1578,63144820480378256494233441151901745212),(1579,355810211233259542),(1580,13577366650333038387277),(1581,13577366650333038239821),(1582,8929264583050610270409),(1583,118761684885527),(1584,120960977158219),(1585,8929210537655386980490),(1586,73148129640483477639512268),(1587,103916265373863),(1588,1094477526137757862),(1589,121510733349021),(1590,1040450275608092807),(1591,972895730300870791),(1592,1089973376687325334),(1593,8929264565456209174663),(1594,136903762043084),(1595,1040450275608289415),(1596,96718677547956825963823136),(1597,11806479192865622065184),(1598,423371354281426970),(1599,4280162592940142247998),(1600,8929260061856581927062),(1601,136901614297260),(1602,65288746528717261354746001),(1603,309520072064607570598071566368),(1604,986403230916870298),(1605,1094478076094898330),(1606,1121529911972421813),(1607,7121285486749087408281),(1608,1044962122311327951),(1609,8486479672687237652682),(1610,8929237562002467578061),(1611,133056410730662),(1612,118761685827719),(1613,118761685901447),(1614,13892722822),(1615,1695889),(1618,986399382491603098),(1619,76473708738656327737770163),(1620,14020088512500852293692),(1621,1842034374364004401),(1622,1288077325875019807),(1623,37783101250491923128770592),(1624,36272091640008665385730100),(1625,121510599155912),(1626,127006881923177),(1627,36272091640011414164799540),(1628,1121529913046376658),(1629,1121529913046393045),(1630,8043748804420351656137),(1631,103916332564659),(1632,1269894),(1633,436899195795005469),(1634,1040455772629557383),(1635,133055538471123),(1636,9150666051479267909830),(1637,2454451365810650127132864987725856),(1639,3579078221850369843229),(1640,6937153602757642903437406078885910),(1641,12618090910408166268998),(1642,2535600816705830098665558319235104),(1643,8966104026902922125513),(1644,28411823044005510519185433),(1645,409871001766641726),(1646,37783396502006285545832488),(1647,7626800096939443895885715120914528),(1648,720663362091008134),(1649,10671497350),(1650,299610809242050439560963653672),(1651,851283145454321821),(1652,103916399558813),(1653,1842004685268148230),(1654,96718677800160054565314592),(1655,940931148534558564588705980448),(1656,1747432393037717551),(1657,1824007878944710662),(1658,123709890822301),(1659,11806208973589042167833),(1660,1819489987075645487),(1661,102816485294234),(1662,12322934004626561294353),(1663,827018908129880225243970019415),(1664,614091710584567810178229362838),(1665,119861331804371),(1666,1044962122311000233),(1667,70124486750212318741971080),(1668,4169401058206027431968),(1669,846779545021571226),(1670,235301998436383),(1671,11437373169657520111647),(1672,128108541165735),(1673,1121529913046163637),(1674,1040428282691272873),(1675,9298167940976811344081),(1676,67707852753721205614714937),(1677,123153423212631),(1678,1085497266527871025),(1679,1139531116342476954),(1680,455617246281534445873346641951),(1681,8080651300866537078923),(1682,13892968586),(1683,1695919),(1684,972895730300936330),(1685,1950092726733496362),(1686,9298023808193931870364),(1687,9298023808193931911324),(1688,74962256293718160435437736),(1689,1094498968359354550),(1690,1094498968963571890),(1691,18438037404183536125165574),(1692,8966135553749580988598),(1693,1040432681274695830),(1694,8080642289268698595479),(1695,8523413684433464967302),(1696,11806208973588706598929),(1697,968391031765778567),(1698,8929093429220057890970),(1699,1040450824424702118),(1700,1040455773166624934),(1701,1040449725651321031),(1702,69823804979453883109982342),(1703,118207567044679),(1704,15503999111),(1705,13872514559911175979064),(1706,13651396827605965365330),(1707,8523368657785053610134),(1708,9335038906177552973978),(1709,1974336),(1710,981902930159935638),(1711,96718677547955175890878481),(1712,73148092724470733335642251),(1713,11437499272096421175318),(1714,133055739773139),(1715,8486511180284925698087),(1716,1040450824827379878),(1717,9298140864396686942298),(1718,1859699),(1719,343041848662278185814620495891771715387537),(1720,13577312602188029493265),(1721,12617969311018801094687),(1722,8264843975289668640829),(1723,62871706577752443885592712),(1724,12618090910408166268950),(1725,842261101920100502),(1726,7600896314770914394139),(1727,8855274911783164182555),(1728,106390084249006641569333277),(1729,232752374496503290030526291993),(1730,1504264404458922058),(1731,827016490278240978391689519178),(1732,7600923311624432263215),(1733,986391134678106271),(1734,846779546095444138),(1735,10671415342),(1736,842272098110234792),(1737,98967926169768),(1739,12885418015),(1740,12886196287),(1741,102815948431406),(1742,824256600088977543),(1744,8523413693231168536710),(1745,76473487157030168680571050),(1746,121510666354899),(1747,1089998668676251814),(1749,1302673),(1750,1080977169931051089),(1751,1135026963334570077),(1752,8264857502583775559738),(1753,74962256293718160435380270),(1754,11677474879),(1755,15385566393875754008602),(1756,9298276039463033053394),(1758,9150593952648576835612),(1759,9150566928848098377817),(1760,7600878270131204579382),(1761,12886392895),(1762,968374537145409671),(1763,12886327359),(1765,12322888959833724805151),(1766,12885418031),(1767,986391685037899935),(1768,1094495120403939467),(1769,1139513522210095274),(1770,1040432681274703918),(1771,10603716663),(1772,9298248997517256466510),(1773,5111736710019457214804648511569964),(1774,133049296560245),(1775,255044061059643080644877484079),(1776,9298248963432396005392),(1777,83571004678233),(1778,103366643630219),(1779,9298167937122211668057),(1780,12215107647),(1781,1491007),(1782,1135028616763613340),(1783,7969961829223346978968),(1784,11745239174),(1785,1433745),(1786,132503232192687),(1787,1139531114798727325),(1788,179773641162792),(1790,990912328639144093),(1791,9298140884736309698590),(1792,1121523315976298665),(1793,8892393620047616409769),(1794,8929210537654111912075),(1795,168778524885032),(1796,11745239178),(1797,1523775),(1798,968375087236792473),(1799,123159664853081),(1800,96768768655499),(1801,119310837670039),(1803,87971601760390),(1804,1302574),(1805,1022416083205062823),(1806,13873041483267004235832),(1807,8855364996965891448886),(1808,65288783476248604570755208),(1809,119861331779735),(1810,10551893428619433992218),(1811,29319919406308679481688093),(1812,9298167905236373741599),(1813,9298276039463032750258),(1814,8929061901823173116039),(1815,837756402579759239),(1816,309520072064607570597802934301),(1817,120406858768467),(1818,32946327979816186408239144),(1819,11179163809515064459296),(1820,9298086833846011830353),(1821,7600761199081552486428),(1822,27381350499),(1823,103366643630214),(1824,9298194954321929101383),(1825,69521204589668203077222534),(1826,2039872),(1827,7084252339176946802713),(1828,9150666051479267508390),(1829,968374536943951935),(1830,113256610586695),(1831,100617059360906),(1832,828762948495466634),(1833,8265069165717538734161),(1834,13892968582),(1836,45944494352646820818788433),(1837,136354877808745),(1838,1022437525493801114),(1839,846818694760842776950768074774),(1840,76171477315281164759933111),(1842,126455515512999),(1843,10603716655),(1844,1013431426757615773),(1845,118207567044691),(1846,842273747646120104),(1847,9298249016208954138736),(1848,13872496542763753201720),(1849,1099011914909573335),(1850,1094495120471548039),(1851,990912328102273181),(1852,6899906535768945041562),(1853,6899906541816393212043),(1855,1094478076094898346),(1856,896317493198766215),(1857,1094477526137757831),(1858,6899911046515666509959),(1859,279803768429039432424491483185),(1860,968374537145409674),(1861,1044959922549473415),(1862,12349530247),(1863,102816283967627),(1864,12349530250),(1865,1040432681274720431),(1866,9150566911255912357917),(1867,65289927187904618030137497),(1868,4929066278123741773621262914387994),(1869,968375087236694151),(1870,1040437628540108969),(1871,13208765064919227703399),(1872,62476251402708055010567876863376916520),(1874,842274846889312426),(1875,9334894775044209442970),(1876,1974367),(1878,1094495120404078731),(1879,981870484633411611),(1881,102262299353139),(1882,69518842685763405895426071),(1883,106109382369305),(1884,711654509138894875),(1885,113260301639771),(1886,6862891406993494630427),(1887,1008885483583037465),(1888,106389936675054052161749017),(1889,9150620988537844391975),(1890,1094495120403939478),(1891,1094495120404390089),(1892,2292152473993411439351175558979606),(1894,87971601793159),(1895,96718234826099057001619488),(1900,10603733055),(1903,11807051219837286547504),(1904,8486213926217247629345),(1906,1099011913835569335),(1908,14020088509748381884461),(1909,1824026575072108616),(1910,1679904787778666545),(1912,1040432681274704047),(1913,9150666051479267631279),(1914,10847144907794660253719),(1915,1842038771873669164),(1916,102816284008587),(1917,96768768655505),(1919,1040455773099507878),(1921,309521583996843517607345029160),(1922,170161290001531966744545949786908897116192),(1923,1751932692720738310),(1925,810740302440702093),(1926,13577312602188029632529),(1927,1094498968896454834),(1928,29319919527915215470723089),(1929,7895855035226115416143),(1930,8486515704233438339277),(1931,1751930493697449994),(1934,162181455118376),(1935,1918682085339187970058),(1936,17833574498879822037737478),(1937,1000367381845531651190460612648),(1938,16624648679265192862998538),(1939,120406858768459),(1940,76171477315281164491440278),(1941,309514329703889416103032922159),(1942,9150404801458388541468),(1943,136353803935833),(1944,9298276030114096889970),(1945,68461732463517919247960888197639503904),(1947,13651113095329869389874),(1948,2292152473993263865398585882566678),(1950,100063678832697),(1951,76169411027718040785748122),(1952,842270998598467718),(1953,102816619585650),(1954,19646963250823611354791942),(1955,824256598612434990),(1956,100061396852759),(1957,96768433020974),(1958,96768433111086),(1959,96716463925153882192478225),(1961,13892673582),(1962,14020088509750865256508),(1963,6789090952341407989849),(1964,7600761188634916823101),(1965,65288783422201560281809041),(1966,102815813910574),(1967,85770296107069),(1970,1288129554824822815),(1971,1932144301538803743),(1972,1121523314097201318),(1973,136343804387383),(1974,9298262516566905512115),(1975,8043708210992957235217),(1976,58491143595840572172175143682689450016),(1978,5755807539394293006367),(1979,9150404794861318774800),(1980,6490985146439457831806390843596832),(1981,9298239962829606625341),(1982,8855419025868774957083),(1984,15089999668772650590265),(1985,138542827675707),(1986,138544975421531),(1987,28413114347620815381717014),(1988,5111677294942311259065743097446432),(1989,2454411750519655415023005472251933),(1990,79169199677487),(1991,806196014372839450),(1992,8929264565456276480169),(1993,3468397747512306565151),(1994,160950038681620837405351436294),(1995,100616455241785),(1996,100615380738087),(1997,6491118844266153468708620952002592),(1998,8043744286519219970071),(1999,15827716276895894200349),(2000,85768014127131),(2001,29319919523410516331724826),(2003,76472675437228434505547921),(2004,539806540415582719162378879007),(2005,37782510950181813489213480),(2006,66498483964537087903039633),(2007,75263159371343042257780872),(2008,55617266144289887205113992),(2009,65288783485260751829147798),(2012,3468397749161574006815),(2013,1044962122311082153),(2014,4243174508307478405146),(2015,702640713217089569),(2016,131945757810735),(2017,131947905556559),(2018,131955220553809),(2019,62266653421680964301078556),(2020,9150512902143969075257),(2021,9298275974031285362743),(2022,7600761173241754034209),(2024,138553095626845),(2025,86321394720902),(2026,7969817691493806317718),(2027,1121524414548639913),(2028,7084252339176946802719),(2029,7084252339178893434944),(2032,2072688),(2034,13873068568094002020408),(2035,931005871798895159290219675704),(2038,127008761061545),(2039,100615582834774),(2040,131951059410991),(2041,6862837367096501084191),(2042,86447494243346119557873696),(2043,1080963428250927248),(2046,8560118009301033877543),(2049,8855301930079440609313),(2050,864774697848676383),(2054,9150512885652569923662),(2057,9150566947541339070491),(2058,9150422813660022513722),(2059,7140022261010161706769271583637536),(2060,9298275989428407902297),(2061,9298275991627162722397),(2063,7140032164530180630235459468591136),(2066,58491143595836943402431885198790189088),(2067,9298122867041077305433),(2069,7140022271288023457882377219178528),(2070,711652313672720417),(2071,747788327320975547755443642406),(2072,869295894763380881),(2075,56826155070416369027842188),(2079,86867928424473),(2080,1581176),(2081,1581180),(2083,69521167673662056447795350),(2085,34155733495850322625019936),(2086,15975303740284452724758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573637,get4 s2573637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200478787110b49 0xdec1c0862900a2 0xdf41d78ea684b7 0x203e04489208e23) (w 0x203a409c18d1195 0x232a0ecc1d907de 0x235448083cb15fa 0x76613e808903b2)) (q (w 0xf241e583ed11c9 0x76604481d91246 0x3d6a12dc2d304b5 0x90475343ed8696) (w 0xcdc42c47118e22 0x217e325899b0132 0x265244ec465125d 0x223c43788c9066e))) (q (q (w 0x1d6c0bc485f90be 0xa34253888f93fe 0x137433587149167 0x2584154899a91af) (w 0x236640788e30553 0x23244568cc31295 0xa3472c888e915b 0x238620b8d58911f)) (q (w 0x342a46ccde311b1 0x250e1d888e58256 0x6940d5818910f6 0xd1c04488d9030a) (w 0xe0c3be48d9901e 0x1df61c0837b0466 0x37944c5c38315d1 0x240ec88e3101e)))) (q (q (q (w 0x1ae42d488d69323 0x26c44e48b571042 0x22b44c588e311af 0x238c09a812f0276) (w 0x2644407834703b2 0x235e1c188d69317 0x74a4c5c98b0011 0xd2e1a58fb307da)) (q (w 0x208a1f6cfa91185 0xd2c335820d1f2e 0x29dc36a851f0e2a 0x2c9c2a483710a0a) (w 0x3fbc19f88ad07da 0x22409a812f0276 0x264400488e30c0e 0xd1c4c5854f0aae))) (q (q (w 0x83646c880f03b2 0x6640c283f311b1 0x226a1a5c80f041a 0xd2c0048135025e) (w 0x203c10681a50332 0x16a453a420d92d6 0xaa4490434b922e 0x181c04480df1572)) (q (w 0x3ce448b42a991c6 0x15a404c886500ca 0x247c44288bf0c96 0x3e1c4a540998166) (w 0x221a1b8c90b1192 0xcdc43e80651166 0xfb6059885f1336 0x223c45980652019))))) (q (q (q (q (w 0xfce059856910fa 0x232403288b3125d 0x2641f9885f07da 0x76447180890552) (w 0x235c57440998166 0xfb62ab83710553 0x169427085a91749 0x181c5b543f38b4e)) (q (w 0xfcc23289610aae 0x24fc2ab892107da 0x2cc04c80d101b2 0x76447183470112) (w 0x192c3cd4099841a 0xfb648f8a8710ca 0xfb41f9c9b113fd 0x1d46d6897f11c6))) (q (q (w 0x246a1f6c08900c2 0x19ae48088bf1f26 0x12b419a83331c69 0x20844ff89e309ba) (w 0xa344d88ae90f56 0xaa42af85650f37 0xfce14683f28553 0x22433582a912c1)) (q (w 0x8340ec83ed11c6 0x412c1a543ed868e 0xaa4471434b96ae 0x17645528b428553) (w 0x3424497466b8b52 0x19ac2d2845508ca 0x129c1f9466b851a 0x152c27c88e1125e)))) (q (q (q (w 0x153c2ab893f0a92 0xfb449082a90cd6 0x238c1a380890132 0x216204cc20d03b2) (w 0x2212106c3d100c2 0xf4403082998532 0x83446542a9830a 0x24840d681990356)) (q (w 0x2660448099030a 0x157c41a86bd1391 0xa344e984b10f36 0x26604c8008841b) (w 0x153c2ab8549127d 0xfce7ec88be87db 0x262335c0d91121 0x2664b58009008e))) (q (q (w 0x1d9442e479b80e6 0x2a52411c0b300c6 0x1eac41183e50642 0x208e4c689b10536) (w 0x248242fc2811c21 0xe0c1d583af1046 0xeae044824306fa 0x279c3b180871201)) (q (w 0x152c74f8c709047 0x24fc44280d91d8a 0xd2c2a785570ad2 0x214440888231236) (w 0x136a1a5c91f117e 0x32ac3a0898d04b2 0xcd419985150f86 0x26c441089bb1392)))))) (q (q (q (q (q (w 0x2324043894a9047 0x12c4411888f9216 0x1d8c4de8b57095a 0x1f3c43e48ad93ce) (w 0x36fa3e7c0b301b2 0x36443e901516da 0x3bb436448b38166 0x1b9c1f283e905d2)) (q (w 0x31c418e86990642 0x1b26325863703ca 0x22cc2a58405111e 0x153c2ab8569127e) (w 0x26c441d87ab115a 0x214440889e70ec6 0x208c44e85a4911f 0x2d5c25684b10b52))) (q (q (w 0x1b22411d04b137a 0x1bec335854b080a 0x20444d8883b0f56 0x24fc2b4854f10a2) (w 0x3c9c4c0466b8aae 0x1014470892f087e 0x3641f6854b09f2 0x155c49f866b1312)) (q (w 0x1f4c44788230a9e 0x181c4d889e70ff2 0xeac044834b0df6 0x2640ec83470f36) (w 0x70c0b241d9808e 0x7660ec8008868f 0x226a1a5cfdb1235 0xeae1f981a50332)))) (q (q (q (w 0x232c1f9c1991241 0x245c0cc88c08cd7 0x1e6e2ec85a28d93 0x2322411c0730cd5) (w 0x22447c91f0332 0x76404c80891046 0x7660cc88ca8133 0x263204cc09912d5)) (q (w 0x1c441c181f710be 0x2122388c24306fa 0x305467b8313070e 0x208e4d887ab066e) (w 0x164a04cc09912dd 0x279c3f98b571cd6 0x96e12d830e9093 0x217e5f680b31091))) (q (q (w 0x236c3078a6d11cd 0x3c4a44ec60711be 0x2d5c2ab89291b56 0x1d444e83c90e8e) (w 0x6fe039825b037e 0x407a44ec52b02d9 0x22b64d887f90e3a 0x22b2461c1b107a1)) (q (w 0x18403a80731b6a 0x24840df88c31572 0x235e30380990112 0x23661e489b51579) (w 0x21ac19b807311ba 0x18446188d71116 0x232c0448921037e 0xffc28c8e42837f))))) (q (q (q (q (w 0xcfc46bcb050a0a 0x232c03980df00ea 0x1c446d741bf837e 0x30420587b891b7) (w 0x239e6bc8cd3018e 0x16b42d587e912da 0x25fe4f38a2f0c1e 0x31c06084310f71)) (q (w 0x25fc4b28d7919a6 0x16b42d589bd0fd2 0x24fc4f38a2f0c1e 0x5c401c8aab0d06) (w 0xf2c388897a92ff 0xf2c388896892f7 0x239c38889469303 0x16ac2d6897b1302))) (q (q (w 0x1fa401c8b571716 0x248434183cb13ce 0x6fc12d808912fe 0x2aac7ba425b929a) (w 0x228a341c1710112 0x217a388c5b111b6 0x1a0c6cb87111f42 0x1a0e12d81bf0112)) (q (w 0xa2c46c83211a41 0x2d5c38e8fd08e23 0x2240b88aab11b7 0x1d1c35d8bfe92f7) (w 0x21143408fd112e2 0x1c742b2855f1362 0xeb428d816c92ff 0x321473685050a3e)))) (q (q (q (w 0x3640e18b270a92 0x25fc43a889500a6 0x153c2b489210e22 0x22455588e312f6) (w 0x96c0df81710132 0x1dc45646838d06 0x1dc215471180c6 0x15242a5850507fe)) (q (w 0x365c388854f016e 0x96c0df80990112 0x1c7418740b78d06 0x253404c80b7037f) (w 0x19441fa40b78012 0x2d5467686e5066a 0x1eac42889990d76 0x155c46d425b9362))) (q (q (w 0x26405b8e0b127e 0x24047c388be8ca3 0x1c4646d80988d07 0xdc605980df06e1) (w 0x2b4443ac0df1165 0x1d8c32887110ad2 0x194605b8e0b13ce 0x1d8c47380871221)) (q (w 0x16b42d589e70fd2 0x1c4601c88cb16ae 0x1c4446480871215 0x155c4f3876300e6) (w 0x232c46188908e23 0x22b638e8970912b 0x21f2388c711127d 0x245246dc8bd1046))))))) (q (q (q (q (q (q (w 0x1a0c46d8f870e3a 0x2e2c05980d906e2 0xdc65ab85ad0b56 0xdc4341c07711ad) (w 0x3d3a1b8c71100e6 0x22cc34148db866a 0x279c3b183710ad2 0x2dc705871100e6)) (q (w 0xdc632880890132 0x208c44c88c31fe9 0x181c49389151576 0x1c742d685ab0aae) (w 0x279c5ab8b8b0ec6 0x258449f855711aa 0x2e2c45646518112 0x22405b88d50132))) (q (q (w 0x49444a88ae8d07 0x279c3f9881f1092 0x243438e8f850e23 0x15a443a83ed09c2) (w 0x279c3b180990ca2 0x1a0c04480b711aa 0x1a0e09288ca8ca3 0xcd412b82390ad9)) (q (w 0x29bc1f2870b19da 0x13c41c587b50e92 0x183c49088050ff6 0x8e64b8827d0b5e) (w 0x8e2278c2ff0aae 0x1c4211cc26d0072 0x1d8c43a83ed09c2 0x16bc2b4827d13ce)))) (q (q (q (w 0x13c449f823912e2 0xe404482ff121a 0x194438e826d0d32 0x2de1b880b70132) (w 0x1f043708cf907d1 0x2d6c3a3846f17fe 0x21143d585af19da 0x8e62b2855f1362)) (q (w 0x9fa05bc0b70011 0x25321b8c2a703ee 0x159479540b7816e 0x96c6268ced108e) (w 0x9f44d887ab0716 0x1b84775870884b7 0x313467683e519f2 0x26c442287ab0716))) (q (q (w 0x2da237c56504fa 0x3c146ec43cf879e 0x1b9421c83f489e3 0xa0c41d89bd09e2) (w 0xf94199898d050e 0x36d21fac9b10f56 0x203c1e588cb1c96 0xfd44b843cf879e)) (q (w 0x1194028837d0706 0x238c5ab85a90b4a 0xf3c40780b70012 0x25c435d8c2a879f) (w 0x27342d243f592da 0xfd42b6c5a909e3 0x2dc1e78a210706 0x13e413d8c30879f))))) (q (q (q (q (w 0x37c4618c11063a 0x2aac43f88df13e2 0x9ee2a786070792 0xaec3518f051269) (w 0x138454680510702 0x1c242d485a30b4a 0x26c4428882f108a 0xa0c14386e112e2)) (q (w 0x37941c1898d07ca 0x238c4d887ab0012 0x203c05b808904f6 0xae213dc3cf0ad2) (w 0x13842d4896d0d76 0xaec02585a70b4a 0x244b882430702 0x2dc13d8a210706))) (q (q (w 0x3caa13dc0990e3a 0x242c4b48c7b19da 0x23542b68b568573 0xf3e05b808904f6) (w 0x13a4384838b1219 0x96e12d890c87eb 0xae2237c46f1221 0x15941fa846f04b6)) (q (w 0x25c44d888450f56 0x248446a88e3079e 0x263212dc08904f6 0x2dc45e887411dd2) (w 0xccc19a86e50872 0x26f45aa883b108a 0x382c35d89b116ae 0x9ec490897112da)))) (q (q (q (w 0x3645f542b98112 0x1f4c44889310926 0xfd4304807713ce 0x26c442287ab0ad2) (w 0x153c00480731db2 0x248415c8557127e 0x25c4044827b04b6 0x240212dc0990e3a)) (q (w 0x13c405b427b87de 0x18a42e98bb48573 0x13fc2a480df0f9e 0x155c2b48763127e) (w 0xc3c5ab89e70a9e 0xae42d480b704b6 0xc3c04488d5016f 0x9f413d42b984b6))) (q (q (w 0xae405b8089061e 0x2de04c871d04b6 0x2da12dc4bd0935 0x170445140b79982) (w 0x92c501427b924e 0xf3e7b7886a8573 0x21621f7ca9b16c1 0x1841fac1ad0356)) (q (w 0x60c00482a901a2 0x28f41d542a9830a 0xaa4044866a88df 0x2de6608089016e) (w 0x3efc45181a310c9 0x12f605b896e8553 0x1392274c0491b9d 0x180c49f44e589de)))))) (q (q (q (q (q (w 0x2cdc49f44ef9196 0x180e3928aac8adb 0x3aec46286051255 0x1c463968aac8ca3) (w 0x1f3e277807b1679 0x1b62407ce611d05 0xbc4739856f0e3e 0x1f3c3018aad1cea)) (q (w 0x212658c8aac9047 0x2e4c2a584f91875 0x24c243acaad1632 0x65443846058c0a) (w 0x232a44ac8cb10ff 0x1c7c55646058c0a 0x235657289709167 0x2bc441d884d12da))) (q (q (w 0x259456e896891bf 0xaec4b7896b11be 0x6c746831f0642 0x22cc31488230c06) (w 0x152c2a78b1b09c2 0x18143e780e10846 0x1e40708c8091bf 0x4e417248e78f9e)) (q (w 0x8c2a542e5955a 0x237c17288e69223 0x1ca431488230f9e 0x13fc64b42e5955a) (w 0xb9410487f5084e 0x13ec61d42e58f9e 0x2ab458c8b930a96 0x232c2ff894c8f9f)))) (q (q (q (w 0x24ba411c2e50bff 0x2ca246fc94b0bfa 0xb96411807b05ca 0x208e6a185051635) (w 0x17f64a785fd1265 0x2952473cac115c9 0xb94004496585ca 0x2cf44b284ee92f7)) (q (w 0x2606121838092ff 0x17342e487251769 0xb945568a8d0b3e 0x4c45a4498989fe) (w 0x22cc3928bb512f2 0x2427f8b53155a 0x262458380df05ca 0x25fc31484ff05ca))) (q (q (w 0x15b406f85fe92f3 0xcdc3a2498992f2 0x232a4c5c7170c96 0x25e42ff49918322) (w 0x11c58e499592ca 0xb944c48009155a 0x266e4bc89950ca2 0x21c466e8d711271)) (q (w 0x266455b86e709b6 0xfa410887af0f62 0x2cc41de833704d6 0x60c0c281bd036e) (w 0x1cc02382b715fe 0x2cbc167864b1b56 0x1c9479483450cf2 0x10ac1fe842f0e3e))))) (q (q (q (q (w 0x2ab438b899b0a96 0x15b400485fd11be 0x1c4449082e51312 0x18a44bc89950ca2) (w 0xd1609d8d6084d7 0x13e42a2874b0935 0x167a1decaad0b3e 0x1d2c24bc4f9092e)) (q (w 0xef403b8ad08adb 0x9ac17285a50276 0xef64bd846509de 0x18640238d3d0935) (w 0x25ec23284ef155a 0x2c2420145fd877a 0xef42e585c90bfa 0x167a1dec4ef155a))) (q (q (w 0xef4302446388c6 0x1b9c0d38de0877b 0x17f632583371316 0x17f4373829b1bc1) (w 0x17fa2fec64b066e 0x4dc53a43bd877a 0x13c652c84f08ca3 0x2cf446fc9650779)) (q (w 0x77458f8c2692cb 0x2b4459384e91a5a 0x6f40db800900e6 0x37c52c81830382) (w 0x9ac1728aad12ca 0x2ab439288b3077a 0x293c06f88d68383 0x9ac1de81c111be)))) (q (q (q (w 0x2e620e0cea905ca 0x276c004426b826e 0x237e02585a4877b 0x27345254137826e) (w 0x25fc0e082e512cb 0x2d824bdc60512f3 0xb94278446388c6 0x185c6ab44f192f6)) (q (w 0x60c27885cb0b92 0x2ab44bd80df14b2 0x2ca44bf81c105ca 0x4d453e44f192f2) (w 0x131c302461785a6 0x88a263c4f1155a 0x2ab426387250c56 0x131e27781c10c0a))) (q (q (w 0x1d2c58c84fb1789 0x13c430284bb0382 0x70627784c7155a 0xb960e082e51c2d) (w 0x37c172861f09e1 0x3e420e0caad0382 0x7044bf42e58fda 0x1c5c56487068383)) (q (w 0x13c65f48b60898f 0xcac16288e71411 0x239e22f8b188c3f 0x2ab24bcc0b91121) (w 0x14fc24d497b91ce 0x14fe302897b0b3e 0xef230fc29b0c3d 0x13bc29f86051936)))))))) (q (q (q (q (q (q (q (w 0x12ec424856c877b 0x13bc5568605077a 0x14fe2328344877b 0x294a1dec3bd0bfd) (w 0x22d447483991d86 0x16622b6c1c112fa 0x17242e58615161e 0x16661de8605155a)) (q (w 0x1814424ca491559 0xef62778599077a 0x17fa277ca151121 0x67466a43bd877a) (w 0x25cc44989771ef6 0x17fe09c8d0a8b33 0xe0c5508399122a 0x68442c4605877a))) (q (q (w 0x18fa4b9c19d11d3 0x17f44b08649084e 0x226400489990e8a 0x37743d784ab0536) (w 0x296c1f28dd91bc2 0x15dc45785990c56 0x25cc38b854f155a 0x2ab42bb88af0c0a)) (q (w 0x60c2a08b508b33 0xef41358599025a 0xef2135caad1632 0x9ac030800900ce) (w 0x4b45a6426b877a 0x118c54280090272 0xef44b7826b09fe 0x166600d864484d7)))) (q (q (q (w 0x2484440826b1651 0x1ca439688f90c3a 0x2ab42bb81c10e3e 0x2ca45888aac84d7) (w 0x70479e426b84d6 0x296a2fec7111242 0x61438b83991bba 0x1ef44b6460592e2)) (q (w 0x1dbc3b887db0c4a 0x131c33686dd0c96 0x26644b58e1d0dba 0xe643d587af109a) (w 0x1624297871716ca 0x18142b1856b12e2 0xef40de8891030a 0x5f42d144c7955a))) (q (q (w 0x22bc26384ff168a 0x2ab43108729036e 0x17f43888921077a 0x166c0c1417d84d6) (w 0x2ab4591817c84d7 0x5f6594896f1166 0x131e20084fd16c1 0x216a0bec17d1679)) (q (w 0xef22b1c19d034e 0x3d7c64345fd9056 0x238a302c7171bba 0x2b1c1de461d9caa) (w 0x5f62fe817c92e7 0x216a2fec8e910f5 0x1c5c6f088791c62 0x19463288ac691d3))))) (q (q (q (q (w 0xff41de80dd0f9d 0xff465e47cf8012 0x2cdc49f817d1652 0x3dec737870892f7) (w 0x3c34498497f92ee 0x29bc474897f0c96 0xfa43d88ab70f5a 0x6041de47178e2e)) (q (w 0x169402584668303 0xff40c0887514b2 0x25ec556861b077a 0x29641de418182fa) (w 0x1f3e6e887ce8f63 0x34fc2b6871712c1 0x2bfc2d3819d0a8a 0x184039804b115e))) (q (q (w 0x1ec43e7862b0012 0x37406982551122 0x173c2d481c10e52 0x15222b6c3bd155a) (w 0x18842b683bd04d6 0x1c4445989210302 0x25ec0be8aad0aea 0x1d44b9817d967a)) (q (w 0x29320bec17d077a 0xca447c41819a96 0xef42118c6e84d7 0x5f6301817c8847) (w 0x15b60be86191559 0x2482301c60512dd 0x29541de46058e22 0x12ec58c84231652)))) (q (q (q (w 0x108e0be8aad1652 0x24fa388c29b10e1 0x13c2211cb370846 0x2ab476384ff1646) (w 0xef238bc42302fa 0x3aa44b54137826e 0x9542b186028f63 0x13342208c1d1122)) (q (w 0x120c2e485cf1646 0xef40e08aad0b52 0x180e38b842302fa 0x23e4438861f1219) (w 0x4dc58b41c18382 0x4de211817d0b4a 0x4dc09c81c112dd 0x138427c84cd12da))) (q (q (w 0xef4556860309e2 0x1ec438b842302fa 0x2ab438f89710c0a 0x706424817c826f) (w 0x12ec2018b19092d 0x7040be8aad0982 0x2ab43928423026e 0x108c1de8651167a)) (q (w 0x158c2fe41378ada 0x70644088ec82fb 0x284a1dec1371b6d 0x33bc12587dd042e) (w 0x1c2428684f518f6 0x7464c442387ca 0xdac0548422892f 0x216a054c36d077a)))))) (q (q (q (q (q (w 0x164a211c1950316 0x247225dc137024a 0x13c649288850a26 0x25bc448838b185d) (w 0x4dc13e89591242 0x23e0478d1689eb 0x221c80681a916ad 0x143609b892d10ce)) (q (w 0x224425481a90e8d 0x143409b895910e2 0x4dc0c286108a1b 0x249c0d686108a27) (w 0x231a2b1c13712be 0x15b6816888d1d7e 0x4dc47c882512c1 0x180e364892c8bfb))) (q (q (w 0x246a1f9c3f312b1 0xfcc46546058332 0x245c0d688668c3f 0x6b448d4651925a) (w 0x6b443846c990d6 0x1ec64ac89210e2f 0xef23e7c27d18f1 0x23121dec0b3180a)) (q (w 0x67445746058c0a 0x62c45447dd9122 0x61c45f4849918a 0x22ba0c3c8a3110a) (w 0x22ce46588758316 0x19c4384187830e 0x4a44908009035a 0x23a60c280d30306)))) (q (q (q (w 0x25ce49081ab1121 0x4dc13e8f8f1d31 0x25fe4e88be092f7 0x17a24c4c1371899) (w 0x20a4c5c3fd07fe 0x1c5c4ac4995892e 0x34c03c8ce08e2f 0x17ac0d885eb1337)) (q (w 0x1ca42d484f5134f 0x3c1443b44f58e46 0x4dc1c5827d10da 0xa2c14382831b56) (w 0x1ca427a88e31312 0x21b227ac7231262 0xfd61fa888d034e 0x26524d3c9a700da))) (q (q (w 0xfd406981830252 0x13d44d38dab030a 0x1cac49087290bd6 0x158c43c44f592e2) (w 0x21922b1c95f1c72 0x4dc48b891d1e22 0x2f7c5378c52932b 0x269e09b8b8516ae)) (q (w 0x4dc0f7878104f1 0x26fe3028948936b 0x1eac3d6879f12fd 0x128c6778cb08f3f) (w 0x1ed45378511093e 0x2e142f98b8b0e8e 0x38924bfc1370eda 0x1e4609b84a90f22))))) (q (q (q (q (w 0x232c4ac89a712dd 0x16a430f838b04fa 0x1ca427a87231242 0x248227ac9710e56) (w 0x25ee4bd89c18716 0xe2c67a842f18a9 0x22bc490896b12de 0x25ec3da8a6f0236)) (q (w 0x9f42d4876d170a 0x27464a684f5026e 0x25ac4b7823718a9 0x24c4490838b12b2) (w 0x279c3da8a6f145e 0x4dc13e876d170a 0x274627a89d10b52 0x27424ecc4bb1195))) (q (q (w 0x34c5e349d18e5a 0x25bc2538ec11122 0x28bc3e9895912d6 0x27be09b827d13ce) (w 0x115c57c80a302f5 0x4945d884bb0abe 0x25bc4658c0d046e 0x24c44f7895912d6)) (q (w 0x279c4ee87f1145e 0x1a64297876d170a 0x16a44e8813704fa 0x1e7a4e8c94d09ea) (w 0x7ac185479f826e 0x1c944e849ef865a 0x1fec3a480a893e3 0x288c13e843f100a)))) (q (q (q (w 0xa3470c40a9887e 0x6ac474889093ef 0x256425389f71466 0x23a6498892112d6) (w 0x4940cc879f0151 0x1a644b589211196 0x270447489591262 0x16a429789f10bd6)) (q (w 0x2e45e040a989ea 0x1c9c05444f58326 0x2a64b8894d13a2 0x2a23cfcdc511c5) (w 0x4544bd48e98c2a 0x27060d880d30306 0x2562341c68312f5 0x2704341497b83b2))) (q (q (w 0x238c0d8899a8d07 0x17ac2d486829337 0x23a44c585210b0e 0x224a341c94d0152) (w 0x4dc4ac8b95181a 0x15f42a7827d0b52 0x1a0c49887231242 0x1a0e39580a911d2)) (q (w 0x1a0c13e8c0d12d5 0x153c47489591262 0x232a054c5a90152 0x25ac44888f909ea) (w 0x24ac253894e89eb 0x224c0c988cc8d07 0x23a609b8b57181a 0x22ba054c0a912e1))))))) (q (q (q (q (q (q (w 0x34ca1cec137073a 0xe724e0c54901be 0x4dc13e8b850fe2 0x27463258f0c873b) (w 0x232c2a480b30511 0x279c3b1839d09c2 0x219a4f8c13704fa 0x27de48b88c1032a)) (q (w 0x27d2509c71f0151 0x2dfc4484a23883a 0x279c517895912de 0x2e544434a33826e) (w 0x294e2d48a32949f 0x25244458dbf1729 0x256252bc1371236 0x294e529897392e6))) (q (q (w 0x12a420e8ce310e1 0x28bc4ac86111826 0x296e09b85a913ce 0x1c5c52fc41d19c5) (w 0x2a2536c9211826 0x40ac4ac4a778e3a 0x4dc13e89e7145e 0x3044270839c9507)) (q (w 0x129c3a34a839506 0x2a364a4894f150f 0x4dc498827d1506 0x281e6368a069507) (w 0xe742708c1112e5 0x22a40d28948873b 0x16a4541839d1236 0x293a1ceca771426)))) (q (q (q (w 0x304c20d8c1d201a 0x179c2d4892d122e 0x30744b94a83826e 0x25ac609843f0836) (w 0x16a44f38a2f12b2 0x9f454181370bce 0x2a41ce8a771426 0x40ac51388e29507)) (q (w 0x24cc49b827d041a 0x297c60e420d826e 0x83432881ab110e 0x1fc45178593022a) (w 0x24bc6098b8513ce 0x16a4297892d122e 0x4dc2f386fb04fa 0x152c5368a5a841b))) (q (q (w 0x9f41068a5301a6 0xe7453b8a130152 0x2a0c31489c109c2 0x184364420d86be) (w 0x129c20e87470012 0x253c52b8c13183a 0x179c106892b1292 0x9f42d48a77073a)) (q (w 0x83609b8a130152 0x27c41cec3ab12b1 0xeac546892a8757 0x9f42d48a77073a) (w 0xeae09b820d1426 0x13842a480d91a65 0x3643148d32883b 0x276427085491852))))) (q (q (q (q (w 0x1fc451789592056 0xd7c13e8b8513ce 0x17942f385a9026e 0x2f5c4ec46c98152) (w 0x9f42d48c2909c2 0x179609b85e50bce 0x25644ec841d0311 0xd7c13e8b850fe2)) (q (w 0x1b242f28629026e 0x83450980a90b52 0x2a1a1d5ca770756 0x24ac4a4894f0c0a) (w 0x284c1068a770756 0x83609b827d0b52 0xeae09b8a6102e9 0x107646084a71199))) (q (q (w 0x21aa2f2c3330e71 0xa341f146c98342 0x2a438d820c9383 0xfd414c891c841b) (w 0xb545088e208533 0x2a4390820c93b3 0x15d62ba85da841b 0x25622edcfcd122d)) (q (w 0x15d44ac49f18bc6 0x22c22bac0a9041a 0x176c6068923034a 0x153c13e813716ae) (w 0x27ae4f589228bb7 0x29dc2d485db0ae9 0x2a44f88575841a 0x303452789168bb7)))) (q (q (q (w 0x153c5ab89a12006 0x83413e85a9026e 0x2a42ba85e714ee 0x2a605487210bb6) (w 0x83640082d3172d 0x2fca2bac7290bd5 0x176e490813704aa 0xcdc5b28be10f59)) (q (w 0x22c444988cd1efa 0x1df24f8c13712ea 0xf9c3d68be1022a 0x248409b89f1051a) (w 0x1f7449049f192e2 0x1fc47d085929427 0x4dc4f988cb170a 0xe0c3b98d0a944f))) (q (q (w 0x281c6368deb0bb6 0x293e7ac8938940f 0x37ac4908aa90bb5 0x238c55589f08bb7) (w 0x2453d83831df2 0x281c2ed8c7705a6 0x16a40548575121a 0x15d62f586150c36)) (q (w 0x2004715804d0011 0x176c169880f061e 0x2a448685750c52 0x125c3b9404d9426) (w 0x15dc0de80d30306 0x15d630d85ea861f 0x4dc5c283bd17d9 0x16a46f588cb1f42)))))) (q (q (q (q (q (w 0x152c31e8f28877b 0xb4c06c831f0bb7 0x17ac1878577077a 0x289c7308e96877b) (w 0xef43148b9b09c2 0xc3c2bb8ded0aea 0x17ac054890d009a 0x22cc49043bd8b52)) (q (w 0x13418783bd0aeb 0x1362f580a9121a 0xc3e59a8911067d 0xcfe45b818b124d) (w 0x25321dec3c91d9d 0x2a4486404d809a 0x244660388ae8c37 0x1362f5872d0099))) (q (q (w 0x13230bc6170011 0x2182026c5eb0e4a 0x23b24f8c86f03de 0x281e733891f136a) (w 0x1c8c286c9a50a19 0x31b4514890d0c2e 0x148439185869427 0x6cc5098a279316)) (q (w 0x1ca405485a90362 0xb446c84a13809a 0x311461b800894af 0x30da52fcc4314b7) (w 0x310c0044a618032 0x2a4530890d14db 0x78a53bc04d02b6 0x8f41688427152e)))) (q (q (q (w 0x2a0e1be837b14da 0x238c140878104e9 0x380c0f14a87826e 0x2a1c52d824116ce) (w 0xdf41bd823305a2 0x2a404781d5121a 0x134394815102b6 0x28ca52dca131556)) (q (w 0x6142d48a5b0386 0x2aac02687290e46 0x243252dca771426 0x5440ad80a91506) (w 0x4dc3c04a77809a 0xa2c5c5886c8f03 0x1e041be823304ea 0x153c2d4890d132a))) (q (q (w 0x2d5c4a4478191c6 0x70c53b8aab0f02 0x16a452d854f144e 0x5440ad81850152) (w 0x4dc509804d0e52 0x1594523478192e2 0xe541cb82950abe 0x269c1e38b8b0e8e)) (q (w 0x24dc46088ef10ce 0x12a44dc4295826e 0x256414a88cb10e2 0x2bba14ac9f3132a) (w 0x4dc49b8f71201a 0x35c00a810a932b 0x284e09781570012 0x289e1be8a5706f5))))) (q (q (q (q (w 0x284c51383ad1f8d 0x51c324865f132a 0x201405c904c932b 0x284e09b8f71110e) (w 0x2d9c0f182a70d2d 0x284c52f83a9075a 0x23c7e488ef132a 0x3c924cac04d0e52)) (q (w 0x2b3c1f481790522 0x1ed44ee8a6f19de 0x184409188050ff6 0x23e419584a90f22) (w 0xa4609b896f10e2 0x26641f48d1d0dd5 0x121c40287fd0f6a 0x284c2a789a1203e))) (q (q (w 0x24dc7e488ef132a 0x248446589590522 0x186c57e85a913e6 0x4dc394808f0f02) (w 0x2c7c1218ea4811f 0xc7c63480d90012 0xa4616982051b8a 0x186c148808f12e1)) (q (w 0x1a4536408f8e46 0x1fee4d3897e8f23 0x78c04d802d09e1 0xea40b183ad0ff6) (w 0x127446587910706 0x27cc4ac86990e8e 0x58e4b881370b52 0xea40f181fb0799)))) (q (q (q (w 0xab40348a6d075a 0x13430d808f079b 0x23c1e689fa811f 0x134394861b15fa) (w 0x34c286408f929a 0x4ac0c18ecd0c2e 0x4dc14a8f88879b 0x3642ed8b34852b)) (q (w 0x26c42a787f9204a 0xa5409b82d316ae 0x1c8c1e68aab12b2 0x2a42d4890d0e52) (w 0xf360478781009a 0x13c60958ecd19c5 0x25bc11c855f15f1 0x127c3b18177023e))) (q (q (w 0x2d5c3a389e7086e 0x8e609b86990a5e 0x256434089311196 0xf342788aab11c6) (w 0x23c30d87290f02 0x25c449085a9009a 0x8240708b34811f 0x39fc5478c8a879b)) (q (w 0x2534391808e8a1b 0x60c06983f4811f 0x1ca44ac43f589e2 0x4ac1fa892089e3) (w 0x1343c0808f0e52 0x2a448684f10cd6 0x1e4536408f811e 0x29b4034829487eb))))))))) (q (q (q (q (q (q (q (q (w 0x269c08a8383037e 0x24dc4608ed910be 0x4dc4968939122e 0x70c156816289e3) (w 0x13c44ac82951466 0x1ca4026890d15fa 0x58e2d4808f0152 0x6fe0df880f1479)) (q (w 0x2bf40df8de902c5 0x18a4054804d121a 0x2bf430f4163811e 0x28ca0b1c72902c6) (w 0x4ac10689a5158a 0x8e449041bf8c52 0x232c498895912e2 0x6fe0df8aab11c6))) (q (q (w 0x6fc30f8ac514a5 0x2e143f88593022a 0x2434394820d134a 0x16a45da84e102c6) (w 0x2d1c340804d0152 0x58e09b808f0c52 0x58a0dfce230de1 0x1e4443541638e46)) (q (w 0x1d1c4d384a90706 0x3b6439489490c0a 0x25542d48afd118a 0x8e609b89531236) (w 0xb2c32982591c0d 0xb74373884f0e12 0x2843588e2b0d72 0x1d0c502830b0576)))) (q (q (q (w 0xcac0f78a6f1076 0x23cc5c289b110a2 0x8e446e820d0792 0x2d1c34c85a912a6) (w 0x252c48d890712aa 0x4ac5624239826e 0x24ac3918238852b 0x2a4047862902c6)) (q (w 0x6d4472408f809a 0x1cac0474163874a 0x17847348c28811f 0x31b451442398bba) (w 0x164c4cb8c5485bb 0x26c43f88a6f0f56 0x25bc490896b170a 0x1ab467a842f12e2))) (q (q (w 0x13c609b84e10b52 0x34a40fd8ce91885 0x185467a841b1866 0x18546f58c2909e2) (w 0xa462f085dd0522 0x2482278c9a509e1 0x4bc53e45db87c6 0x13c41e686058012)) (q (w 0x8e614882390d5a 0x152c69f801f1865 0xa447348cf50836 0x2cac286401f8472) (w 0x8e400f83cd1002 0x134047890d0e5e 0x3b244b5401f8152 0x44a11cc1371196))))) (q (q (q (q (w 0x624148c359005a 0x78c4ac823913f6 0x29b40b083ad02b6 0x32342a48b930166) (w 0x8e616e87250b52 0x8f437a8663100d 0xde42138a0102ae 0x1a9c3568a6d06f6)) (q (w 0x198c745800882af 0xe040f1824316de 0x55c0ac83a9075a 0x27cc11c41578d5a) (w 0x24340ab82dd1262 0xb762138a008473 0x6241528dad08ed 0x78c4ac8d1501c6))) (q (q (w 0x241d6836f00e6 0x1acc49882dd14da 0x8e42be86ed0de6 0x1c944868157191a) (w 0x8143778c688473 0x24340ab82391dca 0x8e60fd8f6882af 0x11de21382070c8d)) (q (w 0x29b41d68e0103c5 0x24340ab8d1308ee 0x13400f808f0152 0x13c651e837c82af) (w 0xfa43d589a304e9 0x1840c2864d1242 0xc841ac8def206e 0x29ec02186a90df2)))) (q (q (q (w 0x32340f18247025e 0x2a2c11989a511c6 0x18ec5c9850d09e2 0x1340ab890d0a8e) (w 0x13c600f80a9011e 0x221c0d58c2d1619 0x24b448b893311de 0x2c344484617826e)) (q (w 0x1ed449088f912d6 0x6144ac860f100a 0x153c004812f206e 0x3f0c249463b826e) (w 0x28d413a4653826e 0x18ec471466b8ca6 0x323439285a90a1a 0x302463a84890afa))) (q (q (w 0x7c0ab890d09e2 0x13c6054808f009a 0x183a31dca3d06f5 0x1fe409b895912e6) (w 0x4dc08a85930fde 0x125c2a7857d06f6 0x13c427086ad0c76 0x13400f8725121a)) (q (w 0x176a278c5a90152 0xc8432987d50f6a 0x1aa42a386f9080a 0x1841c0864d0d5a) (w 0x238c4ac800917ba 0x1ab453e80088bb7 0x18ee054890d1bde 0x19344fd877d1241)))))) (q (q (q (q (q (w 0x1be408986a9005a 0x238c2ed863b06b2 0x24344988663134a 0x7fc18c45db8152) (w 0x176c31dc2d31906 0x212a2edc0a9121a 0x4dc00480611b5a 0x24841de896a8ca7)) (q (w 0x62430788050f6a 0x256409b83830ca6 0xe0c2ed854f0afa 0x238c0ad816102b2) (w 0xea40f1863b134a 0x1c9448684f1075a 0x16a4054808f009a 0x19122edc157003e))) (q (q (w 0x198c2ed84270402 0x13c41d483ad03c6 0x13400f80a9121a 0x9cc1908ffc89e3) (w 0x20143da878507d2 0x198c4ac8dad0a26 0x8cc120892103c6 0xadc32680330012)) (q (w 0x342c0d9837d030a 0xce471812b052a 0x37bc3558fbb0df1 0x28f471f42b78cc6) (w 0x176e14687cc8a27 0x191a289c5131219 0x144c00384271a52 0x184454089208a27)))) (q (q (q (w 0x25646d68973026e 0xa5400480610c9a 0xa44042463b91c6 0x78c0248381056e) (w 0x269431d8d130012 0x78a148c3ad0706 0xeb468982911756 0x34a433186428523)) (q (w 0xa44003842703c6 0x5640b083ad02b6 0x1c944868d130a26 0xa346c142918b52) (w 0x256c68c88c7111a 0xade09b891d11ea 0x23ec4668a0f1125 0x23a415b4513826e))) (q (q (w 0x344c51e9037030a 0x153c4d288e30c2e 0x2694019857d0a1a 0xada019cd130a1a) (w 0x2474463888d0322 0x185c09584f5056f 0x38dc13a44f58a9e 0xdf4326823312b2)) (q (w 0x18ee09b81850366 0x40dc31d88e9056d 0x2694471861709ea 0x1c942d48033079a) (w 0x15f42a78d130912 0x28bc38485628067 0x9dc3bf878314de 0x198c35c864303ca))))) (q (q (q (q (w 0x1840f186af0c9a 0x60c00485431c46 0x248227ac8e31a26 0x1ed44ee8513077a) (w 0xadc0c4860f100a 0x153c4d288e309ea 0x2d4a15bc1370afa 0x190a0dfc2d3037e)) (q (w 0x109c0f186630402 0xeb40ad81bf056e 0xa44019838302b2 0x2d1c2f4890d1a26) (w 0x1c944c5815709e2 0x13405485a9003e 0x302200fc94d011e 0xfdc0a8837b0d5a))) (q (q (w 0x191433482a3045a 0x29b4213820708ee 0x19aa019c90d074a 0xd542028c8f0502) (w 0xdf41198def0a8e 0x54645c88e3074a 0xa042a684050cd5 0xd540b28c8f01ee)) (q (w 0x5442908587038a 0xdec356893112b2 0x238c1d2837d0466 0x71451941519172) (w 0x3fb46474157830a 0xdf4021903706aa 0x28f41bd82d10012 0x16a40a88157074a)))) (q (q (q (w 0x28f4004837d0086 0xe9428681631172 0x241be824103c6 0xe9451e837b05a2) (w 0x1cb44c58033121a 0x13400f80a9011e 0x15342708b5882a3 0x125c290858701ae)) (q (w 0x16a4213898b022a 0x35c2c34157826e 0x8065c9854d0a42 0x55c1bd86ad138d) (w 0x24341e688b9074a 0x262c21382010152 0x262c019890d02c6 0x23c00f804d0e5a))) (q (q (w 0x1c9c4a681510152 0x6dc472401f803e 0xe5c1ca8b9e8067 0x164c62a86ff19e6) (w 0x20ec325832b085e 0x1fc453787ab1042 0x258447c896b19ea 0x2e144d8897112de)) (q (w 0xcc4f988cb1242 0x16a4536800b101e 0x2d1c5da84e1121a 0x134047801f0c52) (w 0x25aa0a8c1370152 0x1c2c384896f19ba 0x78c537842f0422 0x37ac5c2897119ea))))))) (q (q (q (q (q (q (w 0xea41d68b2b1002 0x4dc31485a90706 0x24847e085fc82af 0x544106820191c6) (w 0x18a45a3890d02ae 0x134054808f003e 0x23c39741518e5a 0xd54647415782a2)) (q (w 0x40dc0c28a328523 0x289c1688a730522 0x1fc42c9811506f6 0x29b44078de9170a) (w 0xade09b83a50c52 0x8cc4b089b511f1 0x1fc42c9811506fa 0x8346f488e3170a))) (q (q (w 0x55c1d28163056e 0x24340a885e90912 0x138402680a90b52 0x7c3148b47176a) (w 0x1c940a8c94d026e 0xfcc25389b882af 0x25c44ac88cb12d6 0x55c4988afd13e6)) (q (w 0x23c00f8201011e 0x14340ac8f40811f 0x18120abc2d31b8a 0x55c169830f01c2) (w 0x544486808f037e 0x7c31480a9009a 0x7e4a681510e4e 0xf9414083831b19)))) (q (q (q (w 0x23e1958b32809b 0x2a628d85211735 0x5460f78eb51191 0x55e4b181ef11f5) (w 0x7a0acc71f003d 0x2fc44ac41638e3a 0x21c20dfc32b12d6 0xfa414d80731c12)) (q (w 0x256421f88050f6a 0x16a40df88e312d6 0x6944ac41bf8656 0x24844b781bf115e) (w 0x6fe0b181591262 0x232c4b584a7199d 0x287a100c959115e 0xe0c4358d8d00d2))) (q (q (w 0xfa41f282810536 0x10fc46e88050f6a 0x253c4a4832b17e2 0x8041ce89531236) (w 0x16a40b181bf1262 0x56647c81590c36 0x58e45781a51241 0x23a0accdc302b1)) (q (w 0x255c4c387af03de 0x23e1958bf113c6 0x25aa026c04d07d1 0x22420dfc32b17e2) (w 0x129c09b896116ee 0x22044b7895912d6 0x16a4047896a8403 0xa3453f843e811f))))) (q (q (q (q (w 0x8364ba895d1d86 0xade4ae8199119d 0xec40c288e512f5 0x113c24b430f8c36) (w 0x24c21e6ca6d05ba 0x238c4ac896f037e 0xec42d48c13079a 0x23e400f871d0bc6)) (q (w 0x8320dfc1590c36 0x288c53688e3011e 0x1c7460989310402 0x179c2f183b1037e) (w 0x16a430d8159003e 0x5642f1830f11f2 0x27ca047c921003e 0xec404789a507ea))) (q (q (w 0x23e30d801f02b2 0x23a0acc13716b1 0x7c38d801f0e42 0x20043b08628811f) (w 0xb4c387870d14f6 0x7e047801f0c36 0x7c5cd80a90a09 0x6fe6ec8936811f)) (q (w 0x80667a8e6918b9 0x5e20bac13702e9 0x4dc29b4179826e 0xc3e09b8612841b) (w 0x5da1e6c1370c1d 0x4dc0bd4177826e 0xfd609b859482f7 0x1642227c1370b25)))) (q (q (q (w 0x4dc3084489826e 0x13d609b860c89e3 0x14f2286c1370a75 0x4dc29c4513826e) (w 0x14de09b85968a43 0x124229cc13713fd 0x4dc2494491826e 0x123e09b848e8927)) (q (w 0x1d9224ac1370929 0x4dc4f4453b826e 0x150e09b8aa28a7b 0x2d0a2b1c13716ad) (w 0x4dc2f64591826e 0x165609b8b548b27 0x2e422cbc1370f6d 0x4dc4d845e7826e))) (q (q (w 0x17b609b89b68bd3 0x1db22fec1371071 0x4dc4284605826e 0x183e09b8b848c1b) (w 0x1c62308c13713cd 0x4dc6124613826e 0x186e09b8bec8c2f 0x2f1a31dc1371845)) (q (w 0x4dc2094643826e 0x194e09b8d868827 0xf12335c1371379 0x4dc63f43c5826e) (w 0x1bb609b8bb88d4f 0x1d1a23ec13708f9 0x4dc4e446ef826e 0x1c2609b884e8de3)))))) (q (q (q (q (q (w 0x2e0a386c137108d 0x4dc74c470f826e 0xf1e09b83c68e33 0x26323a3c137195d) (w 0x4dc5f04761826e 0x1db609b87c68ecb 0x20923bec1371605 0x4dc6ef477f826e)) (q (w 0x1e4609b8fa28f03 0x286a3d7c13718f9 0x4dc80b47b7826e 0x1f3609b902a8f8f) (w 0x3ee23f7c1371c4d 0x4dc5b947fb826e 0x201e09b8cd89003 0x3ef2412c13715d1))) (q (q (w 0x4dc41a4839826e 0x211e09b8ab4906b 0x3342425c1371375 0x4dc144484f826e) (w 0x214609b8d808513 0xc4a42fc1371ee1 0x4dc5c34313826e 0x22609b80889103)) (q (w 0x236205bc137016d 0x4dc04c48d9826e 0x237609b904a8133 0x274a474c1371995) (w 0x4dc7c34973826e 0x25fe09b8a3e92f7 0x184209bc1370979 0x2c8c04744bd9f3e)))) (q (q (q (w 0x26563f4850c931b 0x238a4cbce4d12c1 0x8c74042ab8556 0x269627085128047) (w 0x144a4d8ca630a25 0x6c10749b7881a 0x26e6688827e841f 0x24ea2fdc5fb127d)) (q (w 0x24ee2fd894b0c02 0x26ee0ba8b6d1d79 0x238a180c0190601 0x14c0b3406d80da) (w 0x8062e78200937b 0x15862b085670f85 0x37522b3ca31061d 0xef41f283210502))) (q (q (w 0x26140bb49c987ce 0x1a3a4e9c1171a82 0x1fe441084f108f2 0x16b427849e7895a) (w 0x45c0bb49e9893e 0x27fe0998e7893e7 0xc3a507c00701c9 0x5e4253875b0ff2)) (q (w 0x142c05387b89427 0x145c04e87b8814f 0x3c10a8d36813b 0x9dc13a809f0076) (w 0x27743c2817902ee 0x2a44278451785c6 0xfa428b83e68f73 0x1e147cd45178f6a))))) (q (q (q (q (w 0x16140894a1b8f6a 0x27743024a1f82ce 0x3152519c17b1453 0x18142f487b5108a) (w 0x183a51ac27d0716 0x99c33d4a3f94de 0x59c080809a948f 0x159e253856694a7)) (q (w 0x1fac52bc9dd02f1 0x20961e4882494b7 0xc3c52fca910925 0xe641de4a6d894e) (w 0x6ee0dd818294e7 0x9d253bc28d0b21 0x29ee0b88e67051e 0x29f60f18e6d1ba5))) (q (q (w 0x169253fc1b71af5 0x35e448d4a818272 0x2a1e05b89249507 0x191a545ce4f0639) (w 0x9746334647840a 0x2cd459d8c8b0636 0x1aec592425d85a6 0x2a3e2758158951b)) (q (w 0x14da548c7e919a5 0xa9c4714a9589d6 0x1f544ee81769547 0xbce1798abe954b) (w 0x14822e3ca170b8d 0x1441a24a1794c6 0x2f447e4a63848e 0x9441b64aab912e)))) (q (q (q (w 0x9540e0425184b2 0x956162830c8383 0x238a556ca1911c5 0x2a942484ab59bea) (w 0x9165318244954b 0x23aa531c5e91881 0x2afe61e890b0efe 0xdb2227c4eb089d)) (q (w 0x13ac289436d9486 0x242442088aa9487 0x26ec4834ac1923a 0x16a427842898512) (w 0x2b1e15d85f69377 0x245a564cab70c25 0x2ec2904acf9f92 0xa6c34740bb8aba))) (q (q (w 0x298c55b89fc95bb 0x1fa428949fd8c26 0x5ec29a849495d3 0x104430745358fa6) (w 0x1812577c4eb0823 0x17847d64af197de 0x2be626c8bda95ef 0x28ae01480d51455)) (q (w 0x42a581c5af0799 0x26c0a98b0d8032 0x26140ba4153804e 0x2c5e05684cc961f) (w 0x363258ec3a506f9 0xe8e11e83a3053a 0x13c2107c20f04fd 0x28439d4b29896a)))))))) (q (q (q (q (q (q (q (w 0xb86170873a965f 0x2052598c4a7061d 0x1f4c30848158432 0x146c2cd85009667) (w 0x49e0528126966b 0x2cde4628f9d02f5 0x137a51fca3f0e15 0x29245af86450d2a)) (q (w 0x120c004806b0036 0x32b44654b3d8936 0x9da3c1c7830ec6 0x4442b64b3f9fe2) (w 0x87c59f8783030a 0x11345af81e50416 0x238c49f80e90986 0x292445c8b0b1912))) (q (q (w 0x19402388f90b0a 0x126c59e800700ea 0x15442aa87c28417 0x11361298814843f) (w 0x1d82261c5c10ddd 0x18422b6c1a10712 0x26223c1c40d132a 0x9f42f448b98536)) (q (w 0x28fe1c58a3e932b 0x1dba59ec6bb0e11 0x2102257c4af0966 0x12ce0b88ed90316) (w 0x183a587cb0f07c9 0x62c2a14b439b32 0x2126424891a9693 0x2d364b885b7115d)))) (q (q (q (w 0x2d4e457818b1241 0x334c2868f9d1189 0x244c195890096ab 0x24940c588b496af) (w 0x253c092890e96b3 0x226393808896cb 0x37aa5b3d0051239 0x11e43394b6b8112)) (q (w 0x1c4e133871296db 0x3452139c28d04e5 0x112426f42a7854e 0x144c28484f689bf) (w 0x9f44e944f78a1a 0x1c1c28a86c68a13 0x17a4422838b147e 0x274e4d881748d8f))) (q (q (w 0x1d325b7c7ab0779 0x4054598474d8386 0x2dd606a800896e7 0xc6a5bbc8290d21) (w 0x26a5bfc341059a 0x26c46564b83839a 0x2b9c2d349b18192 0x1d8445f4ae78b4a)) (q (w 0xa0451083830a76 0xc540598e111b32 0x18c4fd80470032 0x9fa510c0730112) (w 0xdc6166837109a2 0x9d2268c7251441 0x2d9a510cd990c9a 0x62444688c70322))))) (q (q (q (q (w 0xf9c51b8f548313 0x158c7198520946f 0x3a325b3c60d0fca 0x25325c2c0090622) (w 0x10345214b8789d6 0x2a0e54189189487 0x160663a858101c9 0x1b5a5c8c12f1cf1)) (q (w 0x148244ecf6d113a 0x24c449f8783153e 0x238c6e6860d0fca 0x2e5603a8b84953f) (w 0x2a7a5cbcdcd0c21 0x2cc3158da11c1e 0x22406880df000e 0xb4c18a8b85172a))) (q (q (w 0x38143928b8500e6 0x2e1416980df026a 0x2e562d886ee8c57 0x2e664bb828d124d) (w 0x22fa5cdcd891265 0x233446088c70bb6 0x22c45a7894e8bb7 0x2dbc48e4b9f92b6)) (q (w 0x284e0bc8a130eb6 0x22944968b4f1255 0x176a509cb9f1426 0x245a2edc8c71bfe) (w 0x24ca5a7cbc1104a 0x16bc5a74b6f98ae 0x315c49c892b125a 0x231a2edc5db16de)))) (q (q (q (w 0xa3451b4b4f9bfe 0x22fc46888c5146f 0x2dbe6cc88cd118e 0x24b448b8a371255) (w 0x315c51bc9331272 0x3664059838316de 0x1c9435c862b0e4e 0x147436b840116c2)) (q (w 0xb4c38d8f6d059a 0x2cc30d4b9f8e46 0xe645b74ba59b32 0x226e45f889b11a2) (w 0x2dbe08a812f174a 0x293c1be80431139 0x1ae448b8a370706 0x2dbc5cf837c946f))) (q (q (w 0x1b5c2008f6d16c2 0x1c6c35c82cd0a3a 0x1c8c31587270e4a 0x226a5cfc2d3170a) (w 0xdbc021889d18ae 0x2cc5b78a37173e 0x1ae431587271b32 0x10045b087230e4a)) (q (w 0x2e14166851d0dae 0x1476169871b1eda 0xe744fd812f1379 0x13445c2489b830a) (w 0x227632485da89a3 0x2cc20085810df2 0x22722c0c37d0706 0x341a44ec37d0706)))))) (q (q (q (q (q (w 0x2bc0b38093012e 0x384c6d38a9f01b2 0x160444e86f90a9e 0x21447180b30b4a) (w 0x22fa049c37d075a 0x366446688c714ee 0x1be42a7853b012f 0xe0c6cc80b3113a)) (q (w 0x3f5c73c458186fa 0xd142e985410df2 0x16a42c085d7177e 0x12c47180070126) (w 0xda049c03f008e 0xff424180d903a2 0x7462f58ae7068a 0x1be42a78a13012d))) (q (q (w 0x169455d85db0c92 0x34bc69681dd03a2 0xb34169851d0126 0x1c8c18a83110166) (w 0x3664471871b0e4a 0x21401f804b0e4e 0xdf41c1862b09a2 0x1be2049cb85008e)) (q (w 0xc4405680f70dae 0x14ac2b886f8812f 0xb3404b80e5015e 0x18ac5c280070622) (w 0x7464478958812f 0x24fc5cb87d30c02 0x127426a8401182e 0x8bc114842b0136)))) (q (q (q (w 0x1bcc73c86650cc6 0xb4c2d2889b012e 0x1c8c471871b000e 0x2e1401f80470096) (w 0xe740c284d1010a 0x18ac39280930c06 0x23c07240978e4e 0x198c1178ca50226)) (q (w 0x2a643798e790cca 0x381454f408f86fa 0x3640c4422f808e 0x153c7098da7045e) (w 0x25c5e4808f0df2 0xdf40498185073a 0x2cc169804b008e 0x2e1400383150622))) (q (q (w 0x134439287270c56 0x24e6ba891c811f 0x25e6d68e5312b5 0x23e5c28049011d) (w 0x2562117c0491709 0x19443943118dde 0x2cc46689230f6e 0xc544128920862b)) (q (w 0x238c023837d0706 0x1c8c5c2822f0e4e 0x8be268808f0c56 0x8bc4fd8065011d) (w 0x2e14393862b0e4a 0x8be1cc885a811f 0x245445b89f311a1 0xd165148086862b))))) (q (q (q (q (w 0x238a268c5af0ef9 0x12ac24944d5853e 0x15c61028efe8a3b 0x16060b88dd71465) (w 0x232a2edc0bd0a19 0x2246e6407f80fe 0x24c403f88e31512 0x17ae10288e280ff)) (q (w 0x1fc0b880891b31 0x1fe03f81711bd2 0x18ae30d8bf90e1d 0x832332c08f0639) (w 0x12474746d789c2 0x27ea3bec00905a6 0x6441f489d80f6 0x108c490483f85a6))) (q (q (w 0x279427844239196 0x1df641f877c9427 0x28a64b780b712b1 0x368a1b9c37317ed) (w 0x155c4d44a3383c2 0x984519867c946f 0x19f62ab83cc84c3 0x2562332c6650631)) (q (w 0x13e468f4a338e3e 0xd343324a7787fe 0x80c47141fd83fa 0x2a7e03280809513) (w 0x2dbe158835507ed 0x25625c2c3b11869 0x7345b74b9f831a 0x2dbe1eb8178839b)))) (q (q (q (w 0x2bda4efc3d313bd 0x9f44f941cb8396 0x118e54d846293e7 0x2102511c3fd1445) (w 0xf24139484184fa 0x1fbe13e87ee84e7 0xeaa4bdc27d12f5 0xffc05443ab87aa)) (q (w 0xf5613e856c8153 0x14222b6c3cb1691 0x70c0a945098316 0x28fe13e8a3e82a7) (w 0x2a7a130c2610cf1 0xf247bc4679800e 0x2a7e2978b549537 0x145a1ebc3d71985))) (q (q (w 0xf2450d45178796 0x2de36d80b69437 0xce21e9c3d31369 0xf2c4d3417f82fe) (w 0x211e36d88468797 0x263e145898f02ed 0x19fa4d3c57d1ce9 0x10344d849b584ce)) (q (w 0x2d262ab904095ef 0x2cac3594b5590a2 0x2b0e0968ac29657 0x26025d2c12d1d99) (w 0x1c7449149818276 0x2bce57988ba974f 0x19f25d4c2831029 0x231c1f28bab9462))))))) (q (q (q (q (w 0x3244db4bb1917e 0x2a5e54b88e2936f 0x24725dccc610921 0x27746564bc18e3e) (w 0x297652e8a04978f 0x13fc42b8be50a99 0x2f262c28a4a90af 0x40da5ebc11b1155)) (q (w 0x13ac5724be1807e 0x2f9e275891097cb 0x229a0fbc1f711c5 0x229e33590270986) (w 0x21b25f4cb3319f9 0x43c2b14beb8516 0x2246f4410f8cd6 0x1040b74bed9b32))) (q (q (w 0x244a020c1450282 0x17b20a0c883066e 0x8a468a4bef865e 0x4944814bf39a0a) (w 0x2432460c8c11256 0x2fe64a68bf7824a 0x2a864868aa11241 0x1bba5d1c21d1745)) (q (w 0x301e0cb8c058952 0x30567e8843f1261 0x337a043c0871299 0x308e4ad895d130e) (w 0x233a612c2b71249 0x2d5c4754c2795e6 0x248c195897496af 0x23744ba4c2991f6)))) (q (q (q (w 0x30b63b181769857 0x1b62617c4931261 0x22451c45238a46 0xcac3e74a399b32) (w 0x233414d885c9867 0xa6c3b04c35917e 0x30f62d789389877 0x5b2620c5691109)) (q (w 0x5a20b6c03f12a2 0x30f449540418082 0x310e206820c987b 0x31362d28d650b4d) (w 0x24723ffc4650ffd 0x2a1e3918729150e 0x314e47b80c91191 0x21b262ac4e10a41))) (q (q (w 0xaa4455891d0342 0x248c25389168553 0x3186253890e98bb 0x8346b98dc118a5) (w 0x1e8e10687a30a42 0x2dc2633caff0ec1 0x31a61e6830f0946 0xdac1b4803b1e3d)) (w 0x18db 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289410566),(11,126455515504777),(15,1094496220117393614),(17,109413756493959),(18,370242004494155684002153376734995881852945),(25,1013413282802032797),(27,515043509127709532471063355532),(32,544759510679549847462653173908),(38,792338148881836433322642178080),(47,111611974123661),(54,10671497262),(63,639039),(64,62871780463815627174445190),(66,113261375897744),(67,1288149344155074591),(68,1581239),(70,1080987069898670224),(71,1121499123834839191),(73,8265006121920630620221),(75,1080987069696835665),(76,9150666050926625734753),(78,28110329535413350150782982),(83,28110587807869520008265734),(84,1035949424760234190),(90,1040450275608486038),(91,1035928528602734689),(93,12618117929806504124441),(102,25993897478173524536410118),(135,623984045235574534627597467680),(147,85232590958001442349342730),(155,1117019163707097185),(160,9150422813657874776121),(166,386576056749472643801173466243810168381466),(167,1013428126947156118),(168,69519064483545852848431127),(169,534852967607865303783185719431),(171,8855473083357954695207),(172,414381199000584218),(177,105563586043937),(182,544759510679549846363074363531),(186,10551816850933027127318),(187,1288063580436160538),(188,1288063580436160534),(189,1288063580369010710),(190,702645114417717281),(191,968375087236636827),(192,73450766923757856256327884),(195,864778000343957537),(196,1008911880251703329),(207,702645114417979425),(221,869282149592932502),(223,9298276038911934242894),(224,1116998272919207993),(228,7121285486749087408273),(229,8301958157414907936913),(230,869298093518168209),(232,8486511185786645037089),(236,86867928686625),(237,222104838832168),(244,31131758528153741401669642),(248,59485062437019035034756677438475403335),(251,100616656707630),(254,1121499123834757255),(256,8929264586899236511901),(261,4929197528786737898674918973161646),(262,1540279456911474758),(263,8486322025807343861928),(269,36271648864101102483046444),(271,1837521980254511180),(273,74962330121229603585056975),(274,101716571013289),(277,900821639964467334),(279,5756032738067560767504),(282,2176963526717933445159),(283,12987052816778924777545),(284,1121523314097250473),(287,12322934004627232448591),(290,8929210537653239644331),(292,837766299459616934),(295,6789226065828525613194),(296,1414190210337841178),(298,93695994050526330417889302),(301,1085484072322023622),(302,1094477526070411414),(304,8929305125891811532982),(306,6936696433976766767238),(309,100059920670745),(313,11142342363015744405542),(317,9298023790046486437952),(318,516155),(324,708167595791297905581151739926),(328,7121285482350571135129),(330,968376734893449369),(332,1008911879848984609),(339,1085494515534741673),(340,1008911880117420065),(341,132504104607790),(346,1040432681274564746),(347,9150593953745940783137),(348,282266651374322594358569009170),(353,17833685210871661313736710),(366,1044962121572802695),(368,34456636623030742931537938),(370,8929264587446643253417),(371,14020088496554242416693),(376,1094498968963571893),(377,8929070911222122463402),(384,133055538454663),(391,1585320401054597152),(392,1008856899435085856),(393,544992735422562360),(394,708177871660773688811612258336),(412,968375087236645023),(415,9298023790048297885727),(418,409861654910861343),(419,56825306493165181198278796),(420,138546586230899),(421,8043645193034236928064),(429,1116998273120780461),(436,1414163272303001642),(437,1414163272303001626),(438,1292566082363932698),(440,72844680538322124993282214),(441,851283145722814619),(443,846779545692618803),(462,1008911880251736097),(463,37478951172067865624117276),(465,106115422871725),(467,1139516821147566234),(469,16926990787607296603275286),(478,11806425149670160719904),(479,8154442779661491069126),(480,120960977617030),(482,562985691509047338),(483,544971292731113504),(485,309521583406471128460841713695),(486,1585320401323098144),(487,8043708236831950323793),(488,824246703410593945),(489,56628540203050),(490,292766414593564689),(491,436899194788372509),(501,8966104026350548803723),(502,945838393240854617),(503,990912328639283339),(504,66497856761726133561598091),(505,123158187483167),(506,1558296054712582170),(509,36271058496239748084465688),(520,522480784197009458),(521,846849518089030855946956030024),(526,8855364983771751915550),(529,864778000343892001),(534,8486466158589753508040),(543,12987016787981905813536),(546,128107534688406),(549,1121530461661241528),(550,33853797224871844402069553),(551,12765664863547799822362),(552,127007083249801),(557,2878034390303264292870),(561,120960977617035),(564,981899081869263046),(567,58035339135439730027274273),(571,1040455773166362759),(574,436884901674221593),(575,130305953980587),(576,66498484158208914712928410),(580,1558296054712647754),(583,1504246261309063238),(584,183623811194954),(585,183623811194950),(586,183623744045126),(587,14497276039),(599,1747449987371507729),(601,11806208973589243486237),(603,29017319088589939268976656),(605,12765561280206010277919),(606,409861653098913821),(609,4612122911575868964893),(610,116562259992721),(611,1094495670428672206),(614,123709286916241),(615,132505379938449),(616,309514329630169992153807454239),(617,1040432681274564753),(618,97318390079534),(619,102266997956777),(620,1080981022584717456),(621,13577348635934797389872),(622,111225640025577860217970735),(623,8855446081008154804368),(626,34759827421229969580310534),(627,856689267197407851383156326406),(628,986391685037809803),(631,123709622419480),(632,1585320401323032608),(634,1585320401323098192),(635,846853145309220564801958363154),(644,2398342468350616248337),(646,1540279456911376406),(649,1540278906820018198),(651,15975173128199684227103),(654,1504264403250888721),(656,1540279456911474710),(657,1135043461982658740),(658,117657945710681),(662,73752592536779443454320793),(666,8701861847966236941350090089685018),(667,1558295504352788506),(668,8356652372349728709480075435048992),(669,34087008198678),(670,1771099121151472033814),(671,8929210537655454359691),(673,4611978786491248934941),(688,1837521980254421017),(689,436899747295903776),(691,11843318655411645177888),(694,562985690770694173),(696,8523413693231168676015),(698,105563720744993),(704,30238650351638),(706,14832836817),(712,240188176162134634838995894304),(713,12987016787981636993041),(714,4612231017210124419128),(715,279253966913945622),(716,127558852591751),(733,1837521980522823709),(735,14315218390085811142728),(737,29017651170518961222123548),(738,37480131907821365445066780),(739,37480242601796606584487964),(749,12617969311017995788313),(751,106115288629401),(754,14315218372491477352488),(755,4464503913093844582425),(756,3383358),(757,127005875298350),(758,544999332492329016),(761,4612208489316584243260),(762,7140032177226189398194071995605024),(763,11437373169657520209951),(764,240188175866973202366140203030),(765,12323460986806127427663),(766,309521584107542002496432513086),(767,986391685037818015),(768,1504258906229702735),(769,8265069192108837552161),(770,3539006),(774,3440702),(775,3407934),(776,3506238),(777,3473470),(779,846853145309220565352855535686),(781,279240771163602966),(782,13892632622),(783,123158188507169),(789,455617245100933824002987909146),(795,13208413754460270542886),(796,108205613165563492789141574),(797,1504253408134668358),(801,12323397936965059477583),(803,1040455772025577647),(806,1080969473349263407),(808,8265069192107898028065),(809,100954161410918088182521930),(813,1085494518957334697),(818,1121499123901980838),(821,436897547735777312),(825,4132561606655254822952),(826,4575283473772280610860),(827,8892375592454766067885),(828,7674777888649368551563),(830,12987052816778924843040),(833,8855419053355559501905),(851,522480785270915134),(865,869297544030822539),(867,7545365893840223675289281323556916),(868,8043428983966091452445),(869,7504798598752878630140239046606888),(874,136355885244595),(875,1540347076943732806),(879,7708226811039945284971416212938800),(886,36574286156395326617550880),(887,436899746759032864),(888,4464634545523806371902),(891,131957033476281),(895,7627097172625338603273428251639856),(900,563013732344234046),(902,4612231017210392854588),(903,32989308665882),(904,79172421034033),(905,15906611389),(907,123154966519841),(908,601692660903768064224295092250),(920,213856219643910),(921,100615985488010),(922,216055242899462),(923,216057524879400),(924,213308745809960),(925,34456525915544702910005266),(926,222652312666118),(927,224851335921670),(928,224853617901608),(929,3449143),(930,279805883901577742343670726688),(931,4612194960923368480800),(932,3547451),(933,123709286916303),(934,65289410557456870878118033),(935,3514641),(936,225324734113190033643867955206),(937,3449113),(938,3350811),(939,3416349),(940,3514653),(941,3383583),(944,292768064666468384),(945,3514655),(946,1032515441575152628765896966170),(948,1040455771018895529),(949,36270136028414079079350296),(950,279249568330498086),(951,213310893555784),(952,3187043),(953,102815008776326),(954,3186983),(956,3186987),(957,2140020494574620327942),(958,16308986039),(959,56628540211247),(960,31133049948876931300982831),(961,3800425643785434152982),(962,3547439),(963,3186995),(965,3350835),(966,3383607),(968,3579078220201102409754),(969,10588710351726105116694),(970,3547447),(971,36269877760486248263516184),(973,1139531116342124698),(974,3350841),(975,968374537145081902),(976,3416379),(977,846820507706706249576388157522),(978,13872496542762679066649),(979,9298140900131283918875),(980,10551929453568162258970),(983,32989308600346),(984,123158188392481),(986,3547457),(987,2398346971400487747601),(988,1508759207657734176),(989,3187015),(990,916177787583101432530488442964),(991,220457719136328),(992,222656742391880),(993,224306009833544),(994,3285347),(995,871584748658467005220858331168),(996,3099404326940615180298),(997,3318091),(998,871584749913088801011032358944),(999,11806479192865622130720),(1000,3481935),(1001,3514703),(1003,27506272503543844001349638),(1005,3187027),(1006,85772108046369),(1007,3318099),(1009,3383639),(1010,3449175),(1012,3514711),(1014,1040455771153162409),(1015,436884901942657053),(1016,3416411),(1017,3514715),(1018,1040449725516931207),(1019,396364600662482975),(1021,409863304178303007),(1023,986402131270672523),(1024,4464621008333423632416),(1025,1824024375511933004),(1027,2066283061724913590297),(1028,114363101438023),(1031,76171477315281164759916679),(1032,3449191),(1033,86867928424477),(1034,33853797224871843798065196),(1037,1085494518957662409),(1038,4132561611054912176172),(1039,12765583798204147130397),(1041,8929206034605582499975),(1042,508942496047685664),(1043,240186966941153587736965496854),(1045,1695903),(1046,3416435),(1047,3449203),(1050,2515318406800869481697668424515616),(1052,517946946456313882),(1054,8966135536155247419546),(1055,133603213631623),(1056,11806208973589243494429),(1057,4237642504136466491769222900821201007961079848),(1059,623994928667391393435467890744),(1060,8043645194137707954209),(1061,4464621029226359275576),(1062,3383667),(1063,846820508149126327687409426454),(1064,12987070831177165439005),(1065,117659959230615),(1066,34760417753075723381891134),(1067,8966158071747717619862),(1071,7140032177226632345236223594078240),(1082,85766269313055),(1087,79169199546399),(1088,4612122915973915475997),(1095,8486367051903113371681),(1098,86871082803233),(1101,554663635604321152065554440225),(1102,8265073695707525865505),(1107,623986463087249792682428973088),(1110,1974396),(1113,86871888109601),(1116,4612194960923368357905),(1120,8043708259925788049435),(1121,824246153520562329),(1129,13909137799641668452384),(1130,13651725588179337232434),(1131,73148498570861901555875974),(1132,292764765259038737),(1133,96718529974004235079254033),(1134,4169401058206027333664),(1135,120960977158283),(1136,76472638732920062094139546),(1138,846779545021571229),(1139,8302021240799134081227),(1140,299615645240530842604924239904),(1144,963870386419859479),(1154,9150593984536695742522),(1160,12765849529274463830047),(1181,12323460989013405073487),(1182,12987052816778052313120),(1184,9150666047630171045977),(1185,1139513520800653469),(1192,119859250970779),(1202,1040449725382910086),(1209,4464621029225822404656),(1212,83566574952471),(1213,409860003831472150),(1215,29319845736440270149992480),(1216,986391134678147211),(1217,8929215044004330766538),(1218,2629919),(1219,9150621011627119288416),(1220,562985691509030944),(1221,1135030266232520905),(1222,69521536658088626178605256),(1223,160950945671124438110993334289),(1224,86865780940825),(1225,5801383230797183359292692140400662),(1226,3383355),(1227,126457662332999),(1228,3449209),(1229,968361341596409902),(1230,8264979067335235330075),(1231,9150593986187708997784),(1232,119311441690777),(1233,3383599),(1234,1540347076876484630),(1235,9187573043827760636039),(1236,13872496542763753201752),(1237,8486484160886587252763),(1238,2892063),(1239,8117553796212875042955),(1240,3210102802481504583711),(1241,3088695),(1242,138554371571901),(1243,103366957998188231465033759),(1244,8597218666330316988586),(1245,1585388571379499040),(1246,66496823744058005491163275),(1247,8265123235304366096417),(1248,96718234826099057001693231),(1249,100615380738099),(1250,1117024664621293736),(1251,9150666051479267770566),(1252,792351447360743394244156686368),(1253,1094495670428688586),(1254,1663110),(1255,119311240405195),(1256,111225640025575109828288529),(1257,215426352397781678821029920790),(1258,71334740879533037279838348),(1259,954876934080757899),(1260,534846318737317434148089176200),(1261,120960977592459),(1262,3547423),(1263,11142297321521979711530),(1264,4575283464424284061736),(1265,11806425149669892284448),(1266,8855419025868775497821),(1267,15200626076826045120544),(1268,12986944727088460570656),(1269,8855301932278463569979),(1270,101167352135703),(1271,93696215596104448922165270),(1272,8486322008206566809616),(1273,1288061931168718877),(1274,968386083359498375),(1275,7600923336367873310753),(1276,1040440377856114857),(1277,1008911880251637793),(1278,299615644945346908628552384544),(1279,8080516178031825715357),(1280,1044962120431952007),(1281,34456378341592113233592338),(1282,11437526296992653131814),(1283,69520318997307479908802602),(1284,11806479192865622130736),(1285,1581168),(1286,118211527385238),(1287,963857191877664907),(1288,102266998014131),(1289,871582331249567630537861496864),(1290,123709622419609),(1291,1292581477406097430),(1292,1044962122311065775),(1293,130872972157190267312922656),(1294,1139531116141191322),(1295,4239479217460481894408915371786376),(1296,91282754682837882812882986),(1297,118210990121095),(1298,968361891486449817),(1299,8965964399368870363290),(1300,1117019166458962054),(1301,6752269527285920596103),(1302,11806208974139200765984),(1303,3514721),(1304,2892097),(1305,2072672),(1306,37783396483980339681173563),(1307,113643491678320666228826199),(1308,12483543103),(1309,707150362641645626),(1310,102814874558598),(1311,563009333223759931),(1312,133605361377415),(1313,103367400792108542871592982),(1314,87421711769734),(1315,138554573168829),(1316,1013431426891784399),(1317,1040449725382910154),(1318,1094495120471548102),(1319,9298086840439994327101),(1320,3481903),(1321,36558171682005433899783182154179158156),(1322,13892837510),(1323,1950092725659623446),(1324,120407194820742),(1325,1544768759196278806),(1326,11843354666614263267366),(1327,194069171658822),(1328,127008090284167),(1329,292768064398032928),(1330,2547999),(1331,1040432131183337622),(1332,139103053766856),(1333,9150593984536427307062),(1334,4169401058206027399200),(1335,3416445),(1336,9150593972441799458873),(1337,96718677764131256539545629),(1338,990912328437547147),(1339,1139531116678127770),(1340,106115557187752),(1341,11142342353119804121105),(1342,9334894775044209459368),(1343,1013412731167154326),(1344,990912328102273183),(1345,846816881224440323224990384150),(1346,986403780940742794),(1347,8892366577007697379392),(1348,100616522227758),(1349,828762948495392906),(1350,113643639274792352479641625),(1351,4243165518152533000218),(1352,15827824379233628250182),(1353,37783396483989687744757812),(1354,12765664862997775466522),(1355,1085494517078237230),(1356,14832607381),(1357,792356585258722879859044245536),(1358,1044962120432017583),(1359,846816880043695580120248672326),(1360,1135012671697158205),(1361,132503030800430),(1362,24181431311156689036894234),(1363,123702105399360),(1364,138548934615101),(1365,9150404799263056519191),(1366,1044962122311065646),(1367,116560246309013),(1368,66196252509633430609363084),(1369,8265123215508995563547),(1370,132503232192558),(1371,3481969),(1372,1117015867252736089),(1373,1135030266030686301),(1374,11806208971939372072977),(1375,11142869350701659979823),(1376,6490925728341436618938218147414048),(1377,986375740105891990),(1378,968361341596418201),(1379,11437787517865735675935),(1380,3022910),(1381,8486484158686758821927),(1382,986406530055766216),(1383,9150512907648506642489),(1384,73148498426729119146492038),(1385,842270998531358858),(1386,1135043461982617789),(1387,11437499272096421175334),(1388,13872496542212319518776),(1389,14020088509751603503133),(1390,13577312604387119996945),(1391,13892837422),(1392,136352327213111),(1393,828762946816860199),(1394,13651153631026661179442),(1395,76170591763467142023053466),(1396,1932092074401251350),(1397,1085485721589465289),(1398,96718529974004236018909216),(1399,4280162589091381624882),(1400,292768064666533920),(1401,7084369466306188484638),(1402,11585073225236054728730),(1403,31133049957884130555592735),(1404,39881302521181481559271841915175305356),(1405,9298086821201158496334),(1406,1433759),(1407,1080959577744744497),(1408,3209985700644520198175),(1409,12987070831177367224352),(1410,1035946125889749142),(1411,8486470663288824971398),(1412,1013428127551529110),(1413,1094495120404332698),(1414,7969714099905478328455),(1415,160950945671164970507639668758),(1416,1013431426891849943),(1417,995413729243398294),(1418,968388282987135177),(1419,8301976171813350318225),(1420,123709622509772),(1421,968389382498336903),(1422,869297543829495962),(1423,1116998273120706712),(1424,1400966),(1425,123709890977992),(1426,13872496542762007986201),(1427,8486326530506415587462),(1428,12987016787981905428497),(1429,9150679556779517911218),(1430,58337054090517623562469515),(1431,34456525915544702910005271),(1432,12987016787981637378080),(1433,2744382),(1434,121510397894811),(1435,708167596824432720079648964634),(1436,1237130),(1437,1094477526070542490),(1438,4612231017211466842174),(1439,11142914363600136429606),(1440,977398780709625990),(1441,27918860446),(1442,1094495120471548054),(1443,133605831188693),(1444,106109382369367),(1445,118211594494102),(1446,138548934844507),(1447,9298167939323516395550),(1448,120410617782426),(1449,105563585519647),(1450,106392593132303104835059741),(1451,9150449853955188408377),(1452,9150449837458353037343),(1453,4612122917624525439038),(1454,27506161805062804009533446),(1455,127007620407462),(1456,990912328639299788),(1457,96718529974000387191210001),(1458,8855419042361449373723),(1459,542264284430116438528821035030),(1460,986391685037965471),(1461,1581119),(1462,4132561616001103659048),(1463,1288055334098952214),(1464,1837537373954220104),(1465,7140022254965532469084536254709792),(1466,100615582834826),(1467,1945617168411000880),(1468,1040449725517127830),(1469,1013413832088191132),(1470,29319845736440270149648410),(1471,842273747780182166),(1472,986394433816969373),(1473,62871263855890825760309384),(1474,1139531114798792861),(1475,119854485659731),(1476,100616656593031),(1477,4612122917624927993888),(1478,55616491349509745386070151),(1479,87421510402081),(1480,6899906535768945041547),(1481,118761685926023),(1482,3579078221850369851421),(1483,28724166703),(1484,9298239982621621100591),(1485,8855365002462174257199),(1486,1581152),(1487,123147517157405),(1488,13208413754460270772294),(1489,100617193595030),(1490,986376289995956359),(1491,139101106733120),(1492,277330306866150151540777033775),(1493,11843354684208932642848),(1494,8560329705974331457736),(1495,1040455772629491847),(1496,304924905437980027919108192499964821372958),(1497,869297544366366874),(1498,9298276039463033012434),(1499,7464233779847732961745848897241160),(1500,12323415953562860650575),(1501,10671497354),(1502,9150593986187239162008),(1503,986403780672577675),(1504,139101106602048),(1505,101167352135719),(1506,1040450275608510671),(1507,1950106471098482719),(1508,8523391176882903441610),(1509,8486488679886492393677),(1510,133605831123122),(1511,123623216985053249566662666),(1512,1842040971433844776),(1513,26297235985448724523532298),(1514,8117288054694580748427),(1515,8264843959346414444571),(1516,544757696257672149703024877708),(1517,66498742218954119836795020),(1518,11678351531),(1519,436884902009831455),(1520,56826155070416369027842187),(1521,118209782145162),(1522,111830250545370408986271794),(1523,104577839343829602439716895),(1524,4169428079254035742737),(1525,8264789916149141086255),(1526,1294399),(1527,4464634531777159290905),(1528,279803768724178326555694850080),(1529,1040455770481967273),(1530,114852565067372739238002739),(1531,102260688543771),(1532,119859249930267),(1533,225331384385924658206408327174),(1534,27506272508047443628711954),(1535,940872213068901044927098134600),(1536,106115557032093),(1537,37783101318056363772248104),(1538,3579082724900241408017),(1539,3579082724900241399825),(1540,14430126215),(1541,103915929870504),(1542,4169401060405654708286),(1543,931039717331005828323848421448),(1544,972895731106177177),(1545,139103053611165),(1546,106394770266998493036683296),(1547,8929206035155875692742),(1548,1666456668710273139),(1549,1121523315976626377),(1550,968386083359547545),(1551,931043344219167655751412547668),(1552,972895730301067417),(1553,7626800101776549316084055187292256),(1554,9150593972440189042721),(1555,9150449851754554531870),(1556,9150666030035837517881),(1557,614090799462380969338409041952),(1558,1932078327150141466),(1559,183632266920006),(1560,534855084556336815274632355976),(1561,96718677800160054364004384),(1562,8855301933380122583070),(1563,1040450275608019079),(1564,1089973926376063130),(1565,4169256928723025002513),(1566,9298140911124588765262),(1567,101716906573991),(1568,7084234337974791905344),(1569,12618036865563303231567),(1570,118207768879242),(1571,127558852821063),(1572,777500098112323837167787278395),(1573,96718677800186443045756969),(1574,1089991520709853338),(1575,1845914700889494800027447644577810),(1576,9298140877039728304144),(1577,8486322015906839584791),(1578,1540347076943732758),(1579,355810211233259542),(1580,13577366650333038387277),(1581,13577366650333038239821),(1582,8855365002463449587776),(1583,118761684885527),(1584,8855274878243026100282),(1585,8929210537655386980490),(1586,73148129640483477639512268),(1587,72541969292369486036828192),(1588,123323420671523352985853984),(1589,121510733349021),(1590,777444480735463047443700367400),(1591,972895730300870791),(1592,1089973376687325334),(1593,8929264565456209174663),(1594,136903762043084),(1595,1040450275608289415),(1597,11806479192865622065184),(1600,8929260061856581927062),(1604,986403230916870298),(1605,1094478076094898330),(1606,1121529911972421813),(1607,7121285486749087408281),(1608,1044962122311327951),(1609,8486479672687237652682),(1610,8929237562002467578061),(1613,118761685901447),(1614,13892722822),(1615,1695889),(1619,76473708738656327737770163),(1620,14020088512500852293692),(1621,1842034374364004401),(1622,1288077325875019807),(1625,121510599155912),(1626,127006881923177),(1627,36272091640011414164799540),(1628,1121529913046376658),(1629,1121529913046393045),(1631,103916332564659),(1632,1269894),(1634,1040455772629557383),(1635,133055538471123),(1636,9150666051479267909830),(1641,12618090910408166268998),(1643,8966104026902922125513),(1645,409871001766641726),(1649,10671497350),(1650,299610809242050439560963653672),(1651,851283145454321821),(1652,103916399558813),(1653,1842004685268148230),(1654,96718677800160054565314592),(1655,940931148534558564588705980448),(1656,1747432393037717551),(1657,1824007878944710662),(1658,123709890822301),(1659,11806208973589042167833),(1660,1819489987075645487),(1661,102816485294234),(1662,12322934004626561294353),(1663,827018908129880225243970019415),(1664,614091710584567810178229362838),(1665,119861331804371),(1670,235301998436383),(1671,11437373169657520111647),(1674,1040428282691272873),(1677,123153423212631),(1679,1139531116342476954),(1681,8080651300866537078923),(1682,13892968586),(1683,1695919),(1685,1950092726733496362),(1686,9298023808193931870364),(1687,9298023808193931911324),(1688,74962256293718160435437736),(1689,1094498968359354550),(1690,1094498968963571890),(1692,8966135553749580988598),(1693,1040432681274695830),(1695,8523413684433464967302),(1696,11806208973588706598929),(1698,8929093429220057890970),(1699,1040450824424702118),(1700,1040455773166624934),(1702,69823804979453883109982342),(1703,118207567044679),(1704,15503999111),(1705,13872514559911175979064),(1706,13651396827605965365330),(1709,1974336),(1710,981902930159935638),(1711,96718677547955175890878481),(1713,11437499272096421175318),(1715,8486511180284925698087),(1716,1040450824827379878),(1717,9298140864396686942298),(1718,1859699),(1719,343041848662278185814620495891771715387537),(1721,12617969311018801094687),(1723,62871706577752443885592712),(1724,12618090910408166268950),(1726,7600896314770914394139),(1727,8855274911783164182555),(1730,1504264404458922058),(1733,986391134678106271),(1734,846779546095444138),(1735,10671415342),(1737,98967926169768),(1741,102815948431406),(1742,824256600088977543),(1744,8523413693231168536710),(1746,121510666354899),(1749,1302673),(1750,1080977169931051089),(1752,8264857502583775559738),(1753,74962256293718160435380270),(1756,9298276039463033053394),(1758,9150593952648576835612),(1759,9150566928848098377817),(1763,12886327359),(1765,12322888959833724805151),(1766,12885418031),(1767,986391685037899935),(1770,1040432681274703918),(1773,5111736710019457214804648511569964),(1776,9298248963432396005392),(1778,103366643630219),(1779,9298167937122211668057),(1782,1135028616763613340),(1784,11745239174),(1785,1433745),(1786,132503232192687),(1787,1139531114798727325),(1788,179773641162792),(1790,990912328639144093),(1792,1121523315976298665),(1798,968375087236792473),(1799,123159664853081),(1800,96768768655499),(1803,87971601760390),(1804,1302574),(1805,1022416083205062823),(1807,8855364996965891448886),(1812,9298167905236373741599),(1814,8929061901823173116039),(1815,837756402579759239),(1816,309520072064607570597802934301),(1820,9298086833846011830353),(1821,7600761199081552486428),(1822,27381350499),(1824,9298194954321929101383),(1826,2039872),(1827,7084252339176946802713),(1828,9150666051479267508390),(1832,828762948495466634),(1837,136354877808745),(1838,1022437525493801114),(1839,846818694760842776950768074774),(1842,126455515512999),(1844,1013431426757615773),(1846,842273747646120104),(1848,13872496542763753201720),(1849,1099011914909573335),(1850,1094495120471548039),(1851,990912328102273181),(1852,6899906535768945041562),(1853,6899906541816393212043),(1858,6899911046515666509959),(1859,279803768429039432424491483185),(1860,968374537145409674),(1862,12349530247),(1864,12349530250),(1865,1040432681274720431),(1866,9150566911255912357917),(1869,968375087236694151),(1870,1040437628540108969),(1872,62476251402708055010567876863376916520),(1874,842274846889312426),(1878,1094495120404078731),(1879,981870484633411611),(1881,102262299353139),(1883,106109382369305),(1884,711654509138894875),(1889,9150620988537844391975),(1890,1094495120403939478),(1903,11807051219837286547504),(1904,8486213926217247629345),(1909,1824026575072108616),(1912,1040432681274704047),(1913,9150666051479267631279),(1914,10847144907794660253719),(1915,1842038771873669164),(1917,96768768655505),(1921,309521583996843517607345029160),(1923,1751932692720738310),(1925,810740302440702093),(1927,1094498968896454834),(1930,8486515704233438339277),(1931,1751930493697449994),(1934,162181455118376),(1936,17833574498879822037737478),(1937,1000367381845531651190460612648),(1940,76171477315281164491440278),(1941,309514329703889416103032922159),(1942,9150404801458388541468),(1943,136353803935833),(1944,9298276030114096889970),(1945,68461732463517919247960888197639503904),(1947,13651113095329869389874),(1950,100063678832697),(1951,76169411027718040785748122),(1953,102816619585650),(1954,19646963250823611354791942),(1955,824256598612434990),(1956,100061396852759),(1957,96768433020974),(1958,96768433111086),(1961,13892673582),(1962,14020088509750865256508),(1963,6789090952341407989849),(1966,102815813910574),(1970,1288129554824822815),(1971,1932144301538803743),(1973,136343804387383),(1974,9298262516566905512115),(1979,9150404794861318774800),(1982,8855419025868774957083),(1984,15089999668772650590265),(1985,138542827675707),(1989,2454411750519655415023005472251933),(1990,79169199677487),(1994,160950038681620837405351436294),(1996,100615380738087),(2003,76472675437228434505547921),(2005,37782510950181813489213480),(2007,75263159371343042257780872),(2008,55617266144289887205113992),(2016,131945757810735),(2017,131947905556559),(2018,131955220553809),(2021,9298275974031285362743),(2024,138553095626845),(2025,86321394720902),(2026,7969817691493806317718),(2032,2072688),(2034,13873068568094002020408),(2035,931005871798895159290219675704),(2041,6862837367096501084191),(2043,1080963428250927248),(2057,9150566947541339070491),(2058,9150422813660022513722),(2060,9298275989428407902297),(2061,9298275991627162722397),(2071,747788327320975547755443642406),(2072,869295894763380881),(2079,86867928424473),(2080,1581176),(2081,1581180),(2083,69521167673662056447795350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573637 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c43e8337119d 0x31e6190831b1c1a 0x2baa0a6c4370299 0x39d449f4c7d8096) (w 0x170a63fc54f0aae 0x2bb44b74c8388f2 0x238a576c92111f2 0x298c4904c859ca2)) (q (w 0x44417a810a990f 0x46475c88a085eb 0x245a64bceaf120e 0x14d264cc8a50712) (w 0x64449045358ec6 0x222c194891a9943 0x24ee599893a9947 0x2cce48d819510d5))) (q (q (w 0x193443981950a2d 0x2bbc49a4ca59246 0x13da49ac9291256 0x12ac43844f7881e) (w 0x259664d896495df 0x228a0f8c1f10c65 0xcbc19b889f0112 0x24dc615895c913f)) (q (w 0x326e0a683cc9857 0x1fe451683e509e2 0x1d743ad87570f56 0x7a3abc38904fa) (w 0x6b443b4a2d9616 0x16c41e74caf92ba 0xf3e2b1866b1c76 0x32c645a81b310ed)))) (q (q (q (w 0x216244fc89f10f5 0x21944fd8191142a 0x14244844cbd90ba 0x330e45588c7123a) (w 0x15223f6c7ed1c91 0x22aa665c4fb0ae6 0x155c3354ccd833a 0x27621d809c999f)) (q (w 0x233221dc7d30929 0x33464918873032a 0x160e2c184c10c41 0x18fe31f86f31991) (w 0x2f62664c2f902d5 0x6a43354bd980a6 0x2244904cd58952 0x2b26564869099b3))) (q (q (w 0x65466ec28b0a2d 0x1ec30288711196 0x1fc66c807d11c6 0x14640854cdf891a) (w 0x337e0358cde8217 0x35aa670c6f50cc9 0x341635286a109d6 0x21ac43b8be510f1)) (q (w 0x2276044889c97cb 0x39b2683cb331189 0x342618e831f045a 0x233a685caff14c5) (w 0x184244bc8970322 0x223c4c34d118fd2 0xadc1468ac912e6 0x23340cc895a930f))))) (q (q (q (q (w 0xd0418b4987930e 0x1812689cd931cda 0x1d1c4af4cdd99ba 0x3ec268bc90912b6) (w 0x1ac44e43418682 0x21942c98922913b 0x147c0854593923a 0x5bc13487148217)) (q (w 0x38458d42698772 0xb4e1698f0e8773 0x120e24184870d2d 0x108a1dfc3bf0935) (w 0x238a243c089193e 0x1a1c51f406980d2 0x238a51fc9890dde 0xa34531407380e6))) (q (q (w 0x37344fe866a9a33 0x17ca4fec28d07b2 0x347657885630dc2 0xc72690cdb91725) (w 0x39223f6c2090fda 0x3cca116c641045a 0x1f8e3f587e30f6a 0x34a61f186850e0d)) (q (w 0xccc19a86e31085 0x159e2b389e28dc7 0x210e44f8a8d10f5 0x6ea4f1ccbf1655) (w 0xa6c49041bb81a6 0x18943534a8d90e2 0x1cf45ae880b0d82 0x2bf45f646c188b2)))) (q (q (q (w 0x2fb60de83d09657 0x2cae5b58b2b1b8d 0x1b1a35ac6b512d9 0x9f613e8cab106e) (w 0x1a143438f030dd9 0x1bb62ab88508d8f 0x2eca33fc67f0d2d 0x176473b48378266)) (q (w 0x294e0e18a5290a3 0x11542d487b90921 0x167a3dcc5a70b46 0x1d6c22a87f91376) (w 0x1ee408a8177154a 0x5363ac814c8f73 0x184444084c315e2 0x11d44f049bb8b82))) (q (q (w 0x2a96197830a93c3 0x130a5b5c3370f9d 0x15742ed4d37894e 0xd4e1a982fc8abb) (w 0xd4a2edc2570ce5 0x3040bd43538156 0x350e29984929a7b 0x355e46e8d4b894e)) (q (w 0x20520d2c1a51729 0x81405b4b958872 0x12bc18742038406 0x1ecc2c88a2f0b72) (w 0x165a257cc7b0716 0xd8e30d8af106c6 0x3a4c77882cf1be9 0x52c0a48ca88b23)))))) (q (q (q (q (q (w 0x52e1c8870c8293 0x26221c8c4970011 0x1a426acc29b032a 0x1dba6b0c6e707c2) (w 0xda22d5c5ab0b5a 0x35961628ad704de 0x124a69acd3512d9 0x17342d14d6b8faa)) (q (w 0x1ade35b896c8b9b 0x5e2161c2c306d1 0x30b430847938f26 0x5644228bf4985b) (w 0xc4a5fac5e90e1e 0x1954252869107c2 0x1b7a6b8c5e91042 0xf8c19983351806))) (q (q (w 0x13da36fc7c31956 0x18c47140038006 0x21bc0ca891e89ef 0x234450488bc9aeb) (w 0x64442c4d7b917e 0x65443e485d90ba 0x25aa42ec85d034e 0x1aec353487d9cb6)) (q (w 0xe2c1b546a789d6 0x19b43844d81824a 0x116429b47098b6a 0x47c69e4d838246) (w 0x2ff65fe84909a7b 0x85c162832318d9 0x119463589ae9b0f 0x105c03b86789b13)))) (q (q (q (w 0x276c5918a4900ea 0x13fe27f896c9b23 0x25b216cc69905b1 0xb444b642cf859e) (w 0x1b3e367896c85a3 0x25b2358c6b112d9 0x1acc4b646af8d5e 0x1b4634c86d08d67)) (q (w 0x25b2354c6a912d9 0x1a6416b46ad8d5a 0x141634c850485af 0x25b227dc4fb12d9) (w 0x1a6428144fd89fa 0x141e34c85068a07 0xb6a355c6ab12d9 0x1a6436942db8d32))) (q (q (w 0x1b36366896c8da7 0x25b2585cb0b12d9 0x1a6460b4bb5976a 0x2d1e5a3896c982f) (w 0x25b25e6cbcd12d9 0x29344b64cbb9976 0x319634c8c64949b 0x25b2639c69918e5)) (q (w 0x1a644c14c499892 0x335e66b896c9307 0x25b269ccd3912d9 0x1a6463842f185e2) (w 0x351634c8d4498e3 0x3782640c6991901 0x39d44b64d958d32 0x3666739896c9b2f))))) (q (q (q (q (w 0x25b2646cc8d12d9 0x1c644b64d9f9d5a 0x20f641e896c8e33 0x25b26d1cec512d9) (w 0x1d944b64da79e1e 0x325634c8c948ecb 0x211a6d4cf2912d9 0x1a6411148478d32)) (q (w 0x3406680896c8447 0xc02568c69915a1 0x1a6441143018d32 0x235e34c88d69047) (w 0x25b2407c80f12d9 0x1a6417243eb87d6 0x14fe34c853e85cb 0x25b200fc01f12d9))) (q (q (w 0x131c4b64d339a66 0x272e4e5896c898f 0x25b2513ca2712d9 0x1a640df41818302) (w 0x2cee59d896c837f 0x318a122c6990489 0x1a641794c638d32 0x82e105896c85e7)) (q (w 0x982645cc8b12d9 0x1df44b642618d32 0x97612e896c8efb 0x331a61cc6991871) (w 0x269c4b64cc78d32 0x215e42b896c934f 0x25b241fc83f12d9 0x1a646264cb99972)))) (q (q (q (w 0x28b6516896c989b 0x25b249ac6991269 0x278c4b64c7f98fe 0x36be34c8e2c93c7) (w 0x25b25a2cb4512d9 0x34844b64ccb9996 0xb4e169896c9a43 0x802520ca4112d9)) (q (w 0x16444b642018d32 0x1a667bb88648b23 0x25724b6c9eb121d 0x40644af49eb9d2a) (w 0x36de27f8a849b6b 0x245a6dcc32915e1 0x155c4a94c05980a 0x286c4904dbb9292))) (q (q (w 0x5160a2816a9b83 0x207e4ae881f1169 0x3a1a68dcd1b12dd 0x23744814dc38962) (w 0x165a6e2c90f1212 0x204c4574dc7858a 0x28bc11b84e69b93 0x2ef211bc6110fe6)) (q (w 0x14644c144e787fa 0x320c38349838b3e 0x35e25dec6bb1952 0x48c0bb4c839a22) (w 0x10c42d587311a23 0x304063866b0ac6 0x374630887631906 0x2b408084cd0c41))))))) (q (q (q (q (q (q (w 0x1aca017c02f19ea 0x16bc37741018576 0x375e37e86ee9ba7 0x24920bec17d1241) (w 0x4a40c14caf995e 0x377615088e29bb3 0x22f240fc81f12a5 0x83a6efcd0f15ae)) (q (w 0x252211ec1dd047a 0x234c3734bd797ae 0x19c438548d38656 0xc2477a83068ce3) (w 0x378e2ab884a9bc3 0x3592221c4431a8d 0x6ac6664d4787be 0x6ac723891c8357))) (q (q (w 0x6344a441ab9122 0x1c841ce4ccd9152 0x285c0bc4d658e3e 0x40635c8100942f) (w 0x18ce21c840b0c65 0x16ac3dd84eb0825 0x1eee21c85c48827 0xdec0b482ef05ad)) (q (w 0x1b2e1c386ca85df 0xf52014c0290211 0xcdc46c43d58516 0x21b419488d89bd3) (w 0xa6448e888d11ea 0x37be0598a1a9bd7 0xf9212ac25511f1 0xbcc1fb4df58656)))) (q (q (q (w 0x1ed41f142f38112 0x16dc22743e38c0a 0x123e22a848e9bf7 0x30425d5cbab1be9) (w 0x173c6fe4c118aee 0x37fe24e86209bfb 0x2da701c2bb0e1d 0x155c4744e0580fa)) (q (w 0x3846d74e078656 0x370e6e186ee9c13 0x2b72705c0e11045 0xa3c3bf4add896a) (w 0x38560a789789c27 0x141a64ecc9d13f5 0x96a70ec77d0a7e 0x14ea4ebcc7d13ae))) (q (q (w 0x217463ec48d00fe 0x36404480b31242 0x108a710c8cb193e 0x28a2711c18502ce) (w 0x640724e258e46 0x276a713cb751c42 0x121c64e8e2b8b9e 0x3272716c0070112)) (q (w 0x38d60448e33800e 0x388e023803f1c45 0x13e022804f02cd 0x38d431084c91c45) (w 0x140428f81850112 0x38b67168d031b4a 0x24843db838302d9 0x224438807711c6))))) (q (q (q (q (w 0x325c30d416d80ca 0x140428f8e1d02da 0x2cc246807f1b4a 0x232c7108e271c5a) (w 0x13c4661886c82db 0x193433c849d0e96 0x330e12d807711c6 0x16a46618a571009)) (q (w 0x123403f80470b4a 0x126a661c46500ca 0x1cba225c34f0896 0x2f0c29e4e358112) (w 0x1dc471844b0d56 0x173c2ec8e35069e 0x330c09887ff0b4a 0x13f412d80650c9a))) (q (q (w 0x283c71680890166 0x238c7108e1d1196 0x389c0b6846500ee 0x140c28d89da8897) (w 0x3884713816d0896 0x112e574861082db 0x1fc4edca5b0a25 0x24fc20284e1091a)) (q (w 0x121c2e78e3294b7 0x274a243c08914b6 0x169408a81310aea 0x1384246807f090e) (w 0x24fc23284050112 0x5b42a288cb0166 0x26f60e189bc890f 0x4544de877d0511)))) (q (q (q (w 0xa26246807f02ea 0x73e26481cf0c41 0x1fac4ee83f30511 0x248a144c0890a26) (w 0x73c14449d38332 0x340c20284e1127e 0x1404283851f1b4a 0x21c40ca8cd88513)) (q (w 0x123403f893f13b6 0x2cc243828909c2 0x8407284051196 0x84004816d0a8a) (w 0x379c4be40e582da 0x21c40cb895882db 0x3a2243c8cb0513 0x14f2283c0e50032))) (q (q (w 0x21c44b081ef051e 0x59a147c96b11f2 0x384c438453d838a 0x256c0cb817893b7) (w 0x65c29d4a5b90e6 0x23e2574c86f12ae 0x232c52d8ae913b6 0x238c6a686110ec6)) (q (w 0x2ce4003806500ee 0x2cc246807f04b6 0x35b427c854501ca 0x2ce25e1c50709fe) (w 0x5ea5e1cbc308ca 0x2dbc0c28bd5192e 0x5ea661c48d00fe 0x18443b18cc3022a)))))) (q (q (q (q (q (w 0x123403f807711c6 0x146c28f88cb0166 0x2f0c2a08545182e 0x2f52661cb390a0e) (w 0x24447144bd5825e 0x226c3908bd5199a 0x1fc30887f3030a 0x330c59c8c7d091a)) (q (w 0x2cc60b851f0a36 0x2f0c2a2854109c2 0x31f244dc8cb0a0e 0xa22488c8cb0166) (w 0x226c27d88cb098a 0x296a144c9110a0e 0x1dc4718ae913b6 0x123403f86110ec6))) (q (q (w 0x2cc144896500ca 0x13ec4eb88cb0a82 0x23e428385451136 0x232a072cb3901ca) (w 0xa26246807f0a76 0x233445f8c271a31 0x147c71182888a83 0x19e4264874b0c32)) (q (w 0x141c2a280b30e5a 0x2ce403b8b3901ca 0x39400c8a5481cb 0x100422f850081cb) (w 0x140640f89128513 0x55a283c72b0f61 0x1ec64f88d67096a 0x22ec0f782551219)))) (q (q (q (w 0x4bc6f242559192 0x4c42d3481f874a 0x3942a3489b88ca 0x14f44f181649177) (w 0x25963148d329223 0x24460e280891221 0xc341628ff31211 0x2ba45b788f903de)) (q (w 0x18343a186110ec6 0x956306874304aa 0x242c4edc1250b01 0x296e46488f71296) (w 0x1c9c48786371225 0x23e40f7830d058a 0x1834408874314b6 0x238c059881f0112))) (q (q (w 0x1dc202848d00fe 0x3a4072889b178a 0x5aa40fc089000e 0x10c3578bb50a4e) (w 0xe94097837d0c52 0x1b644ec86b28a4f 0x59429480f30156 0x149c4b2452982d6)) (q (w 0x2f140e287270e42 0x1cac40f80e50112 0x1c07480e31176 0x18a435a45278112) (w 0x292c12a89e28d5f 0x59429e8a1f074a 0x238c39681c50112 0x15c230848d00fe))))) (q (q (q (q (w 0x3ec4d08065008e 0x149c07b80fd0afa 0x3a405980e500ee 0x1fe044800701c6) (w 0x122c1db83b50cf5 0x13d44ac42558082 0x184451782550b52 0x95604b808d1472)) (q (w 0x118641c85811179 0x32cc2bb854f04a9 0xe94558853d0af6 0x268402b81c502ca) (w 0x9541588b8284ab 0x287c1d983b503c6 0x268402b804702ca 0x3a407b80fd01f6))) (q (q (w 0x22400380e3038a 0x1f4c24940f780fe 0x28e423086111182 0x23e407dc547080a) (w 0x1414089802d012e 0x7c67a85df03c6 0xe0c1d983a5076a 0x15c55881650a7a)) (q (w 0x71404483fd0802 0x146c01f853c81fb 0x244207dc0b301f6 0x23e407d84fb007e) (w 0x2cc07480fd0806 0x38c07b872700fe 0xfba07dc089000e 0x25c07d84f918d6)))) (q (q (q (w 0x323c1fb83830e5a 0xc401682270806 0x1fc07b80fd038a 0x38c07c80b301d2) (w 0xbf2018c089000e 0x293416d85d90da2 0x3f6282801e81f7 0x3ee0448d4501f5)) (q (w 0x3ec390872d1315 0x111c02f8727145a 0x5a40b2803507fe 0x10c0f18053038a) (w 0xc4600816500aa 0x38c0e280e901f2 0x3dc03f8089000e 0x44c59685de8063))) (q (q (w 0x1c07181c50062 0x212018c0f70112 0x7141fb829d2062 0x734151808480bf) (w 0x7141fb805f03c6 0xc405580f500fe 0x17e044800701c6 0xc343148eb31e61)) (q (w 0x1d0c0f280b311f2 0x38440fd87270c1a 0x1fc05580850546 0xc400380e31802) (w 0x28e41db8089197e 0x1cea042c05f074a 0xc94052824b06ce 0xc2c186827904ee)))))))) (q (q (q (q (q (q (q (w 0xa14161890c81f3 0x8c4324869104de 0x25bc07c81e503da 0x1d24465858116ca) (w 0x18143a188210f0a 0x84451c860d0bd2 0x2241d288f90706 0x3ee3e98c2e81f3)) (q (w 0x3e460b8611080a 0x12741d28a390e4e 0x169447182b11706 0x574042804b00c6) (w 0x2b402f8c0102c2 0x2cc01880f501e6 0x1c07180e90072 0x11c07b807f0112))) (q (q (w 0x17e62280318e56 0x1b9c37586bb02d9 0x10042eb80fc80c7 0x216695860480ff) (w 0xdea079c0bd1549 0x3d61c183dd158e 0x3c207bca710bed 0x27623980ef013a)) (q (w 0x124a077c6291a69 0x3a1433240f997fa 0x298a089c1e10686 0x39405a4161860a) (w 0x204430640b5978a 0x8460688ac283db 0x78a118cbc90169 0x1b62089c11303fa)))) (q (q (q (w 0x2d820fec1df0cc6 0x339c51342558be2 0xdc13182b284df 0x98e0c88890806f) (w 0x173c31042859242 0xa0c14387408567 0x13e405485a28587 0xbf6396892685b7)) (q (w 0x5d2182cacd1625 0x63c45f432586da 0x63e42e888510ca 0x298a1a1cbd90395) (w 0xf1a1b6c8bf186a 0x248c47d8873035a 0xf7c6e143dd92ea 0x10843fb893e87bf))) (q (q (w 0xbf44af43ef880a 0xbf646881930322 0x15320cec19d1081 0x30dc213863f0d5a) (w 0xef46148af08803 0xef66e685e90f56 0x11864998acf1a31 0x23e2282c5170c09)) (q (w 0x294413b8ec3078e 0xde2293c28d0c26 0x8cc1b0890f0706 0x30a418382bb04f2) (w 0x1d0c29388fb02ae 0xef43098a510c1a 0xf2429d436187b2 0x3a4c47143c98192))))) (q (q (q (q (w 0x14f61d7837c8a4f 0x156c2a98b5d19b5 0x7b431a46b59656 0x2cac30241ed9656) (w 0x18d62ac830e8c0b 0x3c5c2d5473b8952 0x158c3b184a31a22 0x16ae59586110cd6)) (q (w 0x2cac1848a6502e9 0x19458c84de903f 0x88a26fc49b0a8e 0x2e5a42ec0b50afa) (w 0x2bc244dc4930fa6 0x2446595892312da 0x186c48883030e1d 0xc0e595896d121e))) (q (q (w 0x191a488c8190cb1 0x2cac6dc44998932 0x25b61f08d4692cb 0x2cac30887d301f1) (w 0x32b24ecc49d1317 0x26165958df5130a 0x287e5958cdd11c5 0x9da51cc6291e61)) (q (w 0x2cac13842779656 0x9d6595827484e3 0xfa213ccb2b04f1 0x2cac1f343e99656) (w 0x5d6595817487cf 0x5da0bccb2b02f1 0x2cac0bd41779656 0xc26595830882f7)))) (q (q (q (w 0xf92185cb2b0615 0x2cac29c43e59656 0xc1e59583068a73 0x14ea186cb2b0619) (w 0x2cac2a1453b9656 0x158e59585628a87 0x165252dcb2b16b5 0x2cac5c545959656)) (q (w 0x165e595859694cb 0x209a2f3cb2b0bcd 0x2cac2f448279656 0x17b659585ec8bd3) (w 0x30322fecb2b0bf9 0x2cac3064aa59656 0x183e595860e8c1b 0x184a308cb2b0c21))) (q (q (w 0x2cac5e746139656 0x186e595861a9563 0x33ba42acb2b10a9 0x2cac6764ac79656) (w 0x19ae595866a959b 0x17e2377cb2b0ddd 0x2cac37845f99656 0x1c36595870c8de3)) (q (w 0x1d8238ccb2b0e31 0x2cac3b647619656 0x17ce59585f28edb 0x40ba3c8cb2b0f21) (w 0x2cac41a4ae99656 0x211e5958846906b 0xc4a425cb2b1095 0x2cac44043139656)))))) (q (q (q (q (q (w 0x1d1659587449103 0x23a246ecb2b11b9 0x2cac4b948e99656 0x136595804c92e7) (w 0x562589cb2b1c61 0x2cac4f741599656 0x2a3e5958a8e93df 0x298a4e4cb2b1391)) (q (w 0x2cac5604a639656 0x2cb65958b3e9583 0x2cf259bcb2b166d 0x2cac46d4b3d9656) (w 0x1e0e595878291b7 0x130a25ecb2b0979 0x2cac5b344c39656 0x134659584d0967f))) (q (q (w 0x2ec218acb2b0629 0x2cac3154b5b9656 0x229e59588a68c57 0x1042087cb2b021d) (w 0x2cac5f444119656 0x263e595898e96cf 0xf3a49dcb2b1275 0x2cac61543cf9656)) (q (w 0x2ec65958c669717 0x2bc25e1cb2b1875 0x2cac6434af19656 0x2f265958bee978b) (w 0x24d21a2cb2b0689 0x2cac29a49359656 0x2bb65958aec8a6b 0x261a5e7cb2b19b9)))) (q (q (q (w 0x2cac68c49879656 0x2fa65958d0a97ab 0x301a51fcb2b147d 0x2cac68e4bef9656) (w 0x2b265958ac897fb 0x1b02603cb2b1a51 0x2cac66a46c19656 0x26ee59589ba981b)) (q (w 0x1ee23f1cb2b0fc5 0x2cac69b47b99656 0x30b65958c2c9857 0x2fd20d2cb2b0349) (w 0x2cac2574bf59656 0x1c265958708895f 0xd8a36fcb2b0dbd 0x2cac3c943639656))) (q (q (w 0x1a9e59586a68f27 0x333a617cb2b1aad 0x2cac69e4c379656 0x270659589c09877) (w 0x1502633cb2b1ae1 0x2cac04245419656 0x2eae5958baa810b 0x234a63ecb2b1c0d)) (q (w 0x2cac6fa48d39656 0x32ce5958de2990f 0x52a602cb2b1809 0x2cac225414b9656) (w 0x330e5958dc68897 0x3712188cb2b0621 0x2cac6e94ccf9656 0x8de595823699ab))))) (q (q (q (q (w 0x37821f1cb2b07c5 0x2cac6e84cdb9656 0x339e5958dd699bb 0x3ca50bcb2b142d) (w 0x2cac0b040f39656 0x295e5958a5682c3 0x2c3a676cb2b1a21 0x2cac1924b0f9656)) (q (w 0xdb6595836c864b 0x320a1efcb2b07bd 0x2cac2304c839656 0x1416595850488c3) (w 0x165a1b0cb2b06c1 0x325a080c5ed0202 0x1dcc2374b2b82e2 0x3f607e8da488df))) (q (q (w 0x2de264bcac719f1 0x1422677c0b5198e 0x243445788710516 0x340e49088e31196) (w 0x1df404484190ffe 0x13f412d806500ea 0x342e23280770b4e 0x228c4f989dd0c09)) (q (w 0x2f3c4314d119202 0x347614589889a33 0xd961f3836504e9 0x1c8c43680b710ed) (w 0x5da694c0070516 0x1d8c3da878506ca 0x224695cb970c0a 0x1df44658d291a32)))) (q (q (q (w 0x173c64e8a8711c6 0x19403b8d0b1a06 0x1d43be8089000e 0x3272543c4650b4a) (w 0x342e00385750b9e 0x329469584b510c5 0x22430288cb0dde 0x2bfc47189590efa)) (q (w 0x2a1c2d4806500ee 0x11942d28cd91a16 0x22d2543c08900ea 0x1dc6814aff913e) (w 0x19e620c8678994b 0x2a1c2e780651949 0x1df404484650b4a 0x1a92543c04700ea))) (q (q (w 0x9c425783670a62 0x1ca431281e512b2 0x2ac4783880d18e2 0xa2c4c7893f018e) (w 0x1d6c1c587b70166 0x357c3d5884d1346 0x9c60448921032a 0x10845bc84f913ad)) (q (w 0x232c3db80b304e2 0x25c4490838b00ea 0x238c31680890072 0x21c44868a8700ee) (w 0x1464691427180ca 0x12be21080b513ae 0x2a1c257853f04e1 0x12be39489fa84e3))))))) (q (q (q (q (q (q (w 0x3202352c7611241 0x232c25781790166 0x1d403b86110ec6 0x9c40328a870112) (w 0x7743338676895f 0xdf41c08d2d1a5e 0x3946358049060a 0x2efc39185a515d6)) (q (w 0x9c4257853f0276 0x9c6543808908ca 0x22403280750845 0x22fc41288cc860b) (w 0x209468844af9542 0x142443946678112 0x199c491890f1162 0x1dc471864d095e))) (q (q (w 0xc14138806500ea 0x137a182c0891542 0x11946c483fd082e 0x137e506849a895f) (w 0x1c25780e515a1 0x2a1c2328c4d150e 0x19459645098262 0x2a1c2328c4c8ccf)) (q (w 0xb6233bc3050262 0x75418d816b05da 0x35b4648885d0dee 0x1d428c874b01ca) (w 0x292c2578065007e 0x142433b80b50462 0x1194182813100ee 0x7561388a870112)))) (q (q (q (w 0xd3422285790df1 0x2a1c29f8b910ffe 0xb662328bbf01ca 0x399433283211789) (w 0xdf416c8d2d03ba 0x1940248c9d0c9a 0x1d40448d910e5e 0x2c9c7b688e304e2)) (q (w 0x8c45df80e5000e 0x11942d28a870a7e 0x75603b81d50276 0x39453488e109bd) (w 0x31342d385a514ee 0x11c0ea8a8708ca 0x9c63148d3883ab 0x147c085822b0219))) (q (q (w 0x2d6c467410b8a32 0x30cc4b7422b984e 0x25c447c8921121a 0x1842176c7b505b3) (w 0x19424343058fd2 0x137e71584af80ea 0x12bc26f872d0845 0x19e2257c07500ca)) (q (w 0x137e03b8b231492 0x238c147cf49051d 0x137c03288cb127e 0x75403b8075095e) (w 0x292458a872914ea 0x137e2328a751646 0x16a424d849d0621 0x12bc26f84650b4a))))) (q (q (q (q (w 0xc443d886668a13 0x1e1426f84af00ca 0x75403b88e30c0a 0x25bc550870c8623) (w 0x16a418a87230e56 0xc4461c86110ec6 0x142447084170ffe 0x7542d285a90462)) (q (w 0x2c2c25780750092 0x11942d384f908ca 0xc467b288ca8463 0x23e226fcf670c21) (w 0x96c284c4051362 0x24fc2578065051e 0x169428d84e10462 0x238c0ea84650b4e))) (q (q (w 0x1424105428f80ee 0x24fc2578077051e 0x13841188c4d03aa 0x232c23285a70b4a) (w 0x32430d407780ea 0x1de023807683ab 0xc3a105c0b302f1 0xba422642319c72)) (q (w 0xc4c5ef8a630946 0xa3e0cc8c370bda 0x124a226c4ff0b45 0xa2c13a44af9a9e) (w 0x1ba434e83088a13 0x2ca443c45198656 0xe2c37f89128a7f 0x17a41f188211076)))) (q (q (q (w 0x199e61a8d7a8af3 0x25f233bc7cf10f1 0x18e233cc899066e 0xdaa31ccda90c46) (w 0x1c2a1b4c3690076 0x2332128c38f04a2 0x66445e469d93a6 0x66449346ff9202)) (q (w 0xd647d7470b91a2 0x1ec61a7810c86b3 0x2a3a3b2c2bb0ec9 0x129c3dc47b78b52) (w 0x213607481108fff 0x21ce1cc89bb0ec1 0x10ee206843b0c21 0x2cc4171843d0435))) (q (q (w 0x1eac3fc83e707d2 0x10de21b83fa8437 0x1bbc5ef814d0ec1 0x24820a6cd0d0ac6) (w 0x11c4377498f990e 0x18443e9849f0922 0x1a3c12c821a9347 0x145c5bb421b8d22)) (q (w 0x2a74471468f851a 0x246c09289009363 0x16362c684909377 0x33b478b85bf0b55) (w 0x9da2d5c6110ec6 0x36ac6d645bf83ca 0x36ac62849d389ea 0x15a46d588769493)))))) (q (q (q (q (q (w 0x6a43958a4913a6 0x274e2f487f9207e 0x4b45d289cd0b4d 0x36ac0cf49cd89fe) (w 0x40fc4e98185139a 0x15a45e4419f8e42 0x1c846d588771b2a 0x40fc0d4808911f2)) (q (w 0x20ac81f419f833e 0x67e4488727033e 0xbae17b82eb0d65 0x256217bc07d11c5) (w 0x39a45ed419f833e 0x1cb40cf49cd8ade 0x274e0188008833f 0x153420280fb0c21))) (q (q (w 0x12fc23d8c89198e 0x268402d809b093a 0x252207dc02d0af6 0x13d446389090976) (w 0x49478b85808977 0x24b44a487671b06 0x18443f981af1212 0x1fcc25d8b4f1fa2)) (q (w 0x13842f486110ff2 0x322407d85230d66 0x268424e84bf08f6 0x294c2a7857d0af6) (w 0x5540888a9902ba 0xedc16a805f0212 0x73401683550522 0x3ac1ec81df0562)))) (q (q (q (w 0x67c39681470116 0x22e0c2808911f2 0x240b78103092d 0x3c2c0b540fb80b2) (w 0x12ee0458c00835f 0xfdc1a8808b03c5 0x1d9e0cf81850976 0x245118c6b01f5)) (q (w 0x3fc506809a9493 0x4c40b5816518d6 0x1d9c02c8a490062 0x61425d83f7033e) (w 0x146c6098d6e8977 0x1d3602085490e9a 0x268408385851aed 0x26a020c0410e9a))) (q (q (w 0x57e0af80fd098a 0x15240af8951035d 0x104056810301fe 0x1cb402f83f706a2) (w 0x12ec0458185033e 0x22020c08b1802 0xe9417982410602 0x1ac00f80fa80bf)) (q (w 0x1b0c647805f0012 0x78c3618a49074a 0x10464783a506a2 0x1060458185033e) (w 0x2ac13280d71719 0x6140cf81e306a2 0x300402082af0116 0x1cb45cf40418116))))) (q (q (q (q (w 0x17c02088ae80bf 0x22e1cd870c80bf 0x10402f8dc9118d 0x10639684870e5a) (w 0x35c2ef802903c5 0x17e0238bba8053 0x16bc27a40fb8376 0x1fe44ab894b12d2)) (q (w 0x8a42f4877f0c8a 0x2c40aa83f70502 0x6c01485df03c6 0x1e44718a41003a) (w 0x1cb4395807b012e 0x2424b854f01f6 0x6ec02380d31996 0x1e145658ae88053))) (q (q (w 0xa5455d860502b2 0x19a43228a3905aa 0x238c270802903ba 0x745208a231812) (w 0x1c9c00480790036 0x45402380890e56 0x23e407d872d0376 0x10439081850112)) (q (w 0xbe41fb4029833e 0x5407dcff70212 0x1cac660806700f2 0x6ec0c2802906a2) (w 0xa60cf804101a6 0x2cb207dc35101f5 0x1bdc32288471d86 0x3ec05881090642)))) (q (q (q (w 0x15cc09686050f0a 0x125c18088e30a9e 0x1e400a801b003a 0x6ec069808900ce) (w 0x6ea07dc7270e56 0x1c8401480fb1982 0xa60cf81850082 0x40c0f186ab04d1)) (q (w 0x3ee2be84968083 0xba41268df90829 0xc4c2f683e3086a 0x9dc13a832b03ce) (w 0x1f4c3c284931242 0x2c3bf8b970c0a 0xc7c020831c8207 0x40c47c8b890682))) (q (q (w 0x61438e864d012e 0xaa4328801b002a 0x1cba020c54f195e 0x740a780fb0a0e) (w 0x2b0c18080410052 0x27d460482a900fe 0xa4297814f18de 0x19c03c88e301ba)) (q (w 0x10607d807b003a 0x1e62a58cc70a99 0x247c43781ad12ad 0x24840d3887080ff) (w 0xa403380fb9122 0x18a45da40418082 0x16c66481ca8207 0x67e37f890882bf))))))))) (q (q (q (q (q (q (q (q (w 0x15dc0d6c0290c3d 0xa465088ca835f 0x99644880410397 0x6b41328577092d) (w 0x1c2c4af40418082 0x9a6020800884cb 0x9a42e7813111bd 0xa42ba42d5835a)) (q (w 0x10452c42d585aa 0x61451287dc85e7 0x66c030886485f3 0x228c0048a251122) (w 0x614020802905f2 0x242e788de8337 0x66e02082f30336 0xa62179c0d31585))) (q (q (w 0xa413482f300c2 0xaa2179c2d50336 0x10401482f319c6 0x58a0cdc2d50336) (w 0x2a8441c41638052 0x58e0b1895885ab 0x9a2179c0291241 0xa6406981851bb2)) (q (w 0xbe60b18dab0052 0x152420b810b0805 0x34c0208185183a 0x30440be43419342) (w 0xe6e01485ef0a36 0x105643181a71201 0xe2c03a870d003d 0x69c43b88790012)))) (q (q (q (w 0xa420a85a90082 0x30441a080fc834f 0x177417981a71122 0x2c6439286210736) (w 0x27320d3c1850e3e 0x242bb812900ae 0x1040c285e10c42 0xd06014817c80af)) (q (w 0x34c0c180470285 0xd060c281438682 0x15e1a08057034d 0x1864562872915f1) (w 0x9a40948075007e 0x6140a18057030a 0x249a02bc2f90336 0x240445189250296))) (q (q (w 0x15c03082688287 0x52e44881cb00af 0x177405680471379 0xa42ba814b099a) (w 0x1c7c4b8414b80ae 0xcac392896e834f 0x52e0a582688397 0x1ed430242f990fe)) (q (w 0x1c9438f8c270cce 0x15c0a5872905f2 0x53a1a0c2ff0052 0x1f4c059851d080a) (w 0x26ec43286110b02 0x33440cd8341117e 0x52c4fb818f0e52 0x33621a0c02900ae))))) (q (q (q (q (w 0x52c1a088f9112a 0xa402b861f00ae 0xd0634e895a8297 0x6b21cdc4fb0a8d) (w 0x1b34357441580ae 0x3643d8443589f6 0xaec21a883911f2 0x1c6c132838b1b02)) (q (w 0x4941ce80ad030a 0x62405a8b430f42 0x1c447144358052 0x231c21a8987090f) (w 0x268405a82f303b2 0x26fc25f84cb098a 0xa40c489fb033e 0x52c24e80570336))) (q (q (w 0x248402b88cb05f2 0x105c45d414b8052 0x188467a81d99612 0x27ec211857705f3) (w 0x105e0148185031e 0x18840ec8cf50ae9 0x15c0a58029030a 0x10d60cc89588847)) (q (w 0xa402b84230c3d 0xeea211c057035e 0x1c401b81df03ba 0x178402d8065028a) (w 0x2c6417c403787fa 0x61c38f8729006e 0x61420b84230312 0x52c02b819b0052)))) (q (q (q (w 0xbe644b892480cb 0x1b9419b8aa7123d 0x3f921ddc6bb0b2a 0x17a441d83bb01da) (w 0x2ba076c7290d76 0x16c4a8816702be 0x7c310856f1632 0x224417e819b01da)) (q (w 0x61c0c2814b0e3e 0xbe40328189031e 0x59a057c02900ae 0x37cc47140ed97b2) (w 0x3f4c04d8281157e 0x21c20afc6050f0a 0x57c4fb8cd10a3a 0x111c3e988d701b2))) (q (q (w 0x37b460b8611080a 0x1ca438f898d0152 0xa40c285770c42 0x52c02b819b0082) (w 0x15c0d680af00ca 0x10542bb86208153 0x19405780a9003e 0x1960a5819b030a)) (q (w 0xa4054c7250c3d 0x1b92032c05700ca 0x8042ba40af8d76 0xa40c28621003e) (w 0x2d40a580570336 0x15c30f806580ca 0xab4471415f8052 0x15c0d7815e85fb)))))) (q (q (q (q (q (w 0x3b602380ec82bf 0x5142358a470915 0x16c394803701da 0x19458c856f1cd2) (w 0x6240c3818f0e3e 0x66c02b814b02be 0x59201bc029030a 0x1b9a02bc0ab0752)) (q (w 0x147c266405b980e 0x3f2032c62102ce 0x33d42e785dd03b2 0x2c5c310406580ca) (w 0x12461c40ed937a 0x3b467a81d9003e 0x1946fe854901b2 0xdc0c2812f00a6))) (q (q (w 0x1960d6857704d2 0x1d2c0c780ad1c45 0x61467a86210992 0x9a401481d90aea) (w 0xd0c0c740ed835a 0x15bc30a8b19030e 0xa40c280ed0aee 0x9a40238269035a)) (q (w 0x90c51088e281db 0x65461340fd8466 0x3f41c041458d32 0x18142cb87850576) (w 0x2cc07ec8f9028a 0xdc2208a0d1842 0x15dc39282f304d2 0x6b43948029031e)))) (q (q (q (w 0x51438883e28297 0x1ca4668872505e6 0x3f520afc029035a 0xeb40f1815f01b2) (w 0x121402b816b0706 0x186426c814b0806 0x4bc39480ed030a 0x63c2bb8269006e)) (q (w 0x3f202bc1ad0052 0x80446b80b301b2 0x15c1598621003e 0xa40c2818f0aee) (w 0x1ca407682f30082 0xdc09781ad0e4a 0x2644448405784d2 0x15d4179805700ca))) (q (q (w 0xe0c1bb40578052 0x23e405983e30b2e 0x61401b818301be 0x37c47c832900ae) (w 0x248402b81850306 0x193402480d31122 0xa409a80610306 0x15c57e88e3030a)) (q (w 0x1ca40208009006e 0xa62032c1630083 0x10403282951b56 0xa6014803700ae) (w 0x2ff456384a3196d 0x33545328f5517ea 0x29bc3c8838b0b5e 0xde2f487ab0c1e))))) (q (q (q (q (w 0x3174020c4af11b9 0x1f4c014891d122e 0xa3428240578c22 0x3b65d28ce280cb) (w 0x248430f8dab0e2d 0x338c07440fd8c0e 0x3f44552414b8032 0x273c498896b0b4a)) (q (w 0x2b40aa84c5099e 0x444084854f0b0a 0xa4044809b0296 0xd54158802d076e) (w 0x3f41da83b303c6 0xa40a5415f830a 0x57408480fd0112 0x78c1aa802d02be))) (q (q (w 0x3f40c283b3076a 0xd4404883f6805b 0x7340c2805903c6 0x42202cc0fd005a) (w 0x2ac044814b012a 0x61481883f703c6 0x3f401681cd0052 0x16140838b828123)) (q (w 0x41e0a98cc0812b 0x28440648d630d65 0x4a409788cb121a 0x2c320a5c32111f2) (w 0x1ae40a58009004e 0x1ff43ca89990dd2 0x41c24e84f5100a 0x5bc2d48b35012a)))) (q (q (q (w 0x1640448185068e 0xd5c4b785570642 0x78c1578029127e 0xb40e6809106a2) (w 0x1664004402781fa 0x5ac2498047080a 0x18444b085a90fa6 0x25ac4e28cb3154a)) (q (w 0x127426284cf1262 0x9c05680ff0136 0x25bc0f18557055e 0x244190835706a2) (w 0x734014893f030a 0x9e02c80fd005a 0x25ac552806f1261 0x3b4390872b1fa2))) (q (q (w 0x232c3038e0f030a 0x3f401388910326 0x8a432240278052 0x31544d7402d843a) (w 0x2b0c00480b30096 0x13d42d48fd1174a 0x24fc395896b096a 0xa43088a2f0fd2)) (q (w 0x232c0d488910e42 0x21c40c280fd032e 0xa449f8b49004e 0x1846e4402781fa) (w 0x9c45781a310e2 0x68c43880670012 0x9e01388af1b92 0x3f4402cc0770011))))))) (q (q (q (q (q (q (w 0x24c44b5807b0e3a 0x19ac2b184a9096a 0x2466d58871004e 0x24fc0dd84971981) (w 0x153c393896f0aae 0x19bc77b86e6812b 0x2edc3458ce716e2 0x9c4b7887d0aca)) (q (w 0x26e287896b12c2 0x1fe2048c0950121 0x317c0ac40958bd2 0x2e4c4e940ed8c36) (w 0x2b9482140fd8a92 0x20b407e84e101ff 0x23e448682c50c1e 0x24344f988af0112))) (q (q (w 0x277404888cb004e 0x41e393896f0c0a 0x1384307882d01fd 0xf421f87c881ff) (w 0x157c23a8259103a 0x1c1452d80ed0aca 0x1aec5328cd50be6 0x253439089711fa2)) (q (w 0x138407f82bb106e 0x244465802701fa 0x21143fc872712de 0x1b9a07fc1070bd2) (w 0x2ffc6018a93065a 0x2b6c2e085650abe 0x9c35d88810986 0x22c2f488451076)))) (q (q (q (w 0x22bc39089710b82 0x25bc04488f901fe 0x2374498408b8e4e 0x9c4b5885d01ff) (w 0x22c2a7872b1ada 0x1bc435d9042820f 0x41c4b0872b12d6 0x22c2a7872712de)) (q (w 0x34e4099844c8117 0x22042d48fd1115e 0x41e4b880270ac6 0x7c4253809b087d) (w 0x157c3b787710c4e 0x25c40838c590aca 0x25bc29788f9004e 0x1fe443e896b0c52))) (q (q (w 0x20442f4883b1042 0x22439089610c1a 0x26e393872b0116 0x1fe44bd89e90b55) (w 0x3f409e41078bd2 0x253427f844d08c6 0x24c421f85a9020e 0x9c2a78565016a)) (q (w 0x244465808911f2 0x26c045872712de 0x3f62f487f9121a 0x292c4d0845f010d) (w 0x237424e8931016a 0x232c01380fd0cd6 0x1d8c486809b0122 0x25c2043ca0b0c22))))) (q (q (q (q (w 0x22bc1d389311856 0x367c018813b00ee 0x24401380d70012 0x22c043872b12d6) (w 0x2de42a780fe8063 0x9c27f8031168a 0x26c045872b12d6 0x16342d5861a8063)) (q (w 0x159437787d30b5a 0x24c446e84a70c22 0x22ba06bc96b004e 0x2df408a81191766) (w 0x9c5bc8d0109c2 0x82c05a854f0e56 0x3f441e6880513ba 0x35c05a87210a9e))) (q (q (w 0x21c3958031129a 0x1c9c4b7808b0136 0x232c04488f9004e 0x2f1c40240318122) (w 0x9c39089711606 0x23e4018893f129a 0x2d2404888cb0112 0x1bba043c031127e)) (q (w 0x19c43df408b894e 0xcf43b58799071e 0x26c17182e68137 0xf3410a85510aaa) (w 0x1fe46b1830d0cfa 0x1d7c3ad8a6f0e86 0x3ac65682c50eba 0x2434390897107b2)))) (q (q (q (w 0x232c018893f0192 0x9c04488f90122 0x9c1628b008137 0x232c04488f9121a) (w 0x3f6018893f0122 0x87c2868431061d 0x143207fc5bd16e2 0x24fc06480131692)) (q (w 0x232c04488f90062 0xe343a041078122 0x41c6758af5071e 0x1fe4186821501fe) (w 0x1d6c3d087430fca 0x3f4656875d0ebe 0xb1439089710136 0x24fc0648027121a))) (q (q (w 0x232c04488f90062 0x16a433e409b8122 0xe94099896f05de 0x22401381c50e4e) (w 0x21c04d8031127e 0x3f45aa88ae81fb 0x9c3d4875b0ff2 0x232c04488f9127e)) (q (w 0xc439089710122 0x3fe2ab856281fb 0x4104018893f004e 0x7141d282ee820f) (w 0x41c2d485c1115e 0x1c844b880fd022a 0xa4204dc0890136 0x10c0f182470546)))))) (q (q (q (q (q (w 0xb441be816b04be 0x71441b83a50266 0xd5415183f68087 0x83c103827e81fb) (w 0xa7402a825f0012 0x71404480fd03c6 0x2dc4675861a80ab 0x24201800b085e)) (q (w 0x169449884650512 0x1544718c570b46 0x5a40b580ab015a 0xc449f80c9004e) (w 0x244465808911f2 0x22bc021890d038a 0x21c04d85a90b82 0x4442a78a1680ab))) (q (q (w 0xa2400484030056 0x138427e80e508ca 0x315c2d185a51262 0x24fc064802711c6) (w 0x32fc798402b8b52 0xa8c39382491c36 0xecc0f183550056 0x22447c8055076a)) (q (w 0x71401880911196 0x16a42e088af0086 0xae37d80870136 0x9c01581150c35) (w 0x23e4018893f0192 0x410c04888cb0112 0x10e08a8b3e8057 0x21c40289dd0f52)))) (q (q (q (w 0x3240158027079a 0x244465808911f2 0x24fc5a48031127e 0x3adc448402b8062) (w 0x237450540318056 0x1dc4988031004e 0x2374692893080ab 0xc4013872b12d6)) (q (w 0x2994821405580aa 0x1544a68087804e 0x15a404340318062 0xac448872712de) (w 0x11cc38085c480ab 0x1bac1e685150872 0xc944cc87f90f4a 0x5d411a875f0eb6))) (q (q (w 0xcbc413881f0756 0x272043c0b90ad2 0xc2c18783cd001a 0x1d4c3a187f901e2) (w 0x15a4197875f0eb6 0x154043812102f2 0x1c9c4b7803111c6 0x22447c88cb0172)) (q (w 0x36013802b1122 0x243441b82bb100d 0xcbc01388cb001a 0x1c9c4b7808911f2) (w 0x2534457802b1122 0x1134073400d80aa 0xf343d285a90d76 0x25c42f487f91076))))) (q (q (q (q (w 0x4b45d281830e42 0x1544a6800d036a 0x15a404488f9004e 0xac448872712de) (w 0x2204821400d915e 0x1c9c4b78569004e 0x360158891001a 0x3f82015c6bb1159)) (q (w 0x1aec4b886750d16 0x15942f488210dba 0x1892018c6090abe 0xe7c3de8ad70c5e) (w 0x1f0440685bb0b5a 0x1560ed87410fbe 0xafc1848c5f0d45 0x1b9c10c8fab00aa))) (q (q (w 0x20b42f4883b0062 0x153c30287950c1e 0x34490855f0aca 0xc61298557127e) (w 0x1a244b58bff1159 0xac4b540558dce 0x1bbc02a86bf07be 0x24845768af10062)) (q (w 0xbfc00685650abe 0x17a4422883b0f56 0x324186402b8db6 0x1561d188e28063) (w 0x254a043c23911c5 0x1c0457840919af2 0x26e19b85630bda 0x289a026c04d11c5)))) (q (q (q (w 0x18ca04ec26f075a 0x2ae3eb873f1c7a 0x1d0c3f285190a41 0x26b41e640ad9332) (w 0x343466e8a9081cb 0x3c627e8cb881cf 0x104a07ecfab12c9 0x19ac3f48cd30862)) (q (w 0x10ea083c6110ac6 0x310c2728177007a 0x1f943e8863b0946 0x158c33580c713ba) (w 0x1e0c302860d0c26 0x26744a4403d881a 0x52e1ed8d86827b 0x2463f280ad0121))) (q (q (w 0x34c20a9c7e51506 0x26cc56b415d85ca 0x372a0afc6490dd6 0x23a44664163894e) (w 0x59645f88cf184e 0x22f448189050079 0xa8411e4167927e 0x24bc46e896282df)) (q (w 0x14ec6a5893682f3 0x155c30887d31282 0x253407389208327 0x21ac6ac89068337) (w 0x24820d1c8c512aa 0x52c3e741a980ca 0x1e842f487ab1312 0x6b63a3814b8c1e)))))))) (q (q (q (q (q (q (q (w 0x153c0b987b70c41 0x1fa40c28cd30896 0x1b920d7c4eb0c22 0x32429d41b58c92) (w 0x7167e88a3e8377 0xc3c2188013014d 0x28bc2868d730616 0x1f8c2de81210f1a)) (q (w 0x2eac58787ab0f66 0x4e195838b1866 0x29e47b883511f9 0x4a0e6c2ed0c09) (w 0x25bc47c890d0192 0x4e4658d1b1242 0x76621f867d126d 0x6720f8cf1d19b5))) (q (q (w 0x234c0fa419d866e 0x1ddc32c86bd070a 0x1cd440c87c319e2 0xa1c007873f0e62) (w 0x117400884948403 0xd9c79187cb0e7a 0x30b2008c20104f2 0x25340b8861f17ee)) (q (w 0xe5c2b588148403 0x2bc453185950dce 0x17a441d88830282 0x80210ac9130d76) (w 0x84c0f842018e52 0xab41028efa8433 0x5c439489be843b 0x153c0f2815e8453)))) (q (q (q (w 0x57e05a8d491922 0x8d60b887290c05 0x299a0cfc729033d 0x27f44b742398166) (w 0x92603288e2847b 0x97e14d84b50a71 0x9a62a780b51209 0x2422137c71f12ed)) (q (w 0x9a44898b5711d2 0xa2624e81ae84ff 0xa4630289dd02f5 0x24844a687fb1219) (w 0xaec6ce8df0853b 0x225444889711b02 0x18143a4819102e2 0xa7448683f30e3e))) (q (q (w 0x2cc7cc8ede8543 0xa8e0bd871f04ee 0xfcc15088e3051a 0x1ed43c289dd12d6) (w 0x80448681250c0a 0x2432100c94d053a 0x24fc47c80c913b6 0x253414e82010052)) (q (w 0x156c2a984b68403 0xa860388862853b 0x42100c2011241 0x18443e98121023a) (w 0xa1c30287850a76 0x24f44d18c2d0506 0x127c2de84f08023 0x1d042b08c68855b))))) (q (q (q (q (w 0xabe3cb82ad0662 0x228455085c10e19 0x4449c42b1922a 0x19ca008c5e90ff2) (w 0x2b3438687070b7a 0xa0c008838b0d76 0x1e143da8365050e 0x462f488450c0a)) (q (w 0x2b343868b6d0e0d 0xa0c4af838b0d76 0x1ed41b28011050e 0x17a442286050f0a) (w 0x26241e388fe8023 0x2d0c416801085cb 0x27f2008c171185a 0xa5c0f842e7894e))) (q (q (w 0x9e20f8c387070a 0x17920fac1f50076 0xa1c141828f1e0e 0x14ec6168d2b018e) (w 0xa3e2ab88dd0aae 0x1f6c77584310c2d 0x1fa42dc8cf119f2 0x34344c483cb0666)) (q (w 0x155c1c58c3717be 0x2b606480ac85db 0x2f4a177c32b06c5 0x138422585210aa6) (w 0x454090811d0b46 0x18443f4876302f6 0x4542508bb885e7 0x1f4c3b1817b05e6)))) (q (q (q (w 0xb0475042f38c22 0xc2622a85348583 0x1d8c4b7870d0629 0x1c7455081710c22) (w 0x22c48743158b52 0x22aa045c9031212 0x30b408b8d7f087e 0x32640a6432d82e2)) (q (w 0xcb449688a51afa 0x22c0b889950ff2 0x14ea0a6c5a9062a 0xcb62a583158166) (w 0x1fe44b7867d12b1 0x35b440d893f0bd2 0xcf632388e28663 0x345c3e6857b1841))) (q (q (w 0xd0e20d864711c6 0x76633e81d912e9 0x1fe41a1893f12b2 0xcc40e68d6d0bd2) (w 0x8040a685d918d6 0x5360b8861f0b52 0x244c484871d0561 0x4631680108663)) (q (w 0xc8477888e312de 0x2a843b08af10502 0x8042c483310e3a 0x206c63243318d02) (w 0xfc4004434387fe 0x153c431838318ee 0x24242b18bef0e1a 0xd1e4898c2d022a)))))) (q (q (q (q (q (w 0x138401c812715c9 0x153c1f68c770012 0x3bac3aa8817181e 0x18b406c834716e2) (w 0x1aec48481470b12 0x20bc2f4883b185a 0x2eb201cc9130c1a 0x85401c8905036a)) (q (w 0x28bc41d8acd127a 0x343435d85e90f6a 0x244c48489150c0a 0x1c74340862d1206) (w 0x151463840399ada 0x80c08a85a3024f 0x6d66b68c2d0c8e 0x24b42d084550929))) (q (q (w 0x6d408a8405024e 0x238c6168647040a 0x1a042c4896f0022 0x8040a68d6d0e3a) (w 0x31a20dac6110fa6 0x4845588215843e 0x25744be8c2d055a 0x1d8c2f487f9126e)) (q (w 0x8c21443478c22 0x18c47183210c8e 0x2eb432483470022 0x17a441d81b5127e) (w 0x35b438e86810b12 0x8040a683310072 0x441fe83428023 0x460a68d6d0402)))) (q (q (q (w 0x17a43d5871d05b1 0xb9c48740118022 0x34aa011c9031212 0x25bc01180399f82) (w 0x446b6815d11c6 0x16ec1c98caa836b 0x169402984668663 0x70c51d846d02d6)) (q (w 0x11dc19888a10b8a 0x218c14b83831f56 0x321c482850f11c6 0x24f45b9825f078e) (w 0x23ac667808b0046 0x16244818909121e 0x17a43fc87ab1ada 0x1ce47838c2c80a7))) (q (q (w 0xe1c1c280c50426 0xf1c643836315ae 0x17a43d588fb1852 0x124a045c60d0e86) (w 0x18443e9832d080a 0x24fc46e854f094e 0xcb604588dd0aae 0x2f7c1f482c503e1)) (q (w 0xcb456788ef08c2 0x18343a185e90f56 0x321a196c62d0116 0x20041e382c503e2) (w 0x22c19688f514e2 0x1eac3a1896f00a6 0x440da85e90c1a 0x460a682010c5a))))) (q (q (q (q (w 0x23e453880c91985 0x5c430f801080a7 0x1f0c2af8c688023 0x2482045c2ad127a) (w 0x331402c40118022 0x45436b85a0829b 0x191c6168499080a 0x420dac6110fd2)) (q (w 0x7c61008d6d029a 0xc4c12986bf1729 0x19ac1e38c870bda 0x242413488eb16ae) (w 0xcac0af42698c5a 0x2b447c415f91f2 0x35b40af893f0aae 0x57c49f80530c1a))) (q (q (w 0x18143da81f104d2 0x446b6868112de 0xa34695890c80a7 0x5740afc96b11c6) (w 0x243a0f8cd6d00a6 0x1c4124426984fe 0x2b447d825f10c2 0x9262f4860d0aae)) (q (w 0x23d453882c50bed 0x7c4134896f0492 0x88c49f860d0e86 0x187c0088d6d00a6) (w 0x2de2008c92102e2 0x14e03b84ff17c6 0x186c2d481150899 0x4c46d141f18ac6)))) (q (q (q (w 0xbac1ae80d90012 0x13fc3fa859109ae 0x153c0728b6e8263 0x175c5a581810166) (w 0xf042d48c6b0ba6 0x21ea072c4ff0fea 0x45c19b8da301b2 0x2a846168af1022a)) (q (w 0x25bc00882010e3a 0x3944714223921a 0x4410082230262 0xe2c71c40e592b2) (w 0x1c741908bdf186e 0x24e2098c591043a 0x238c38e828f05da 0x8042c4862d0262))) (q (q (w 0x39449f890d0022 0x602072c95912de 0x175453485d10886 0x13fc3fa800908c6) (w 0x2cfc35682388263 0x30b42d481150b46 0x24fc2ab821d8ac6 0x4c61028ef30262)) (q (w 0x24c4111cfc30f71 0x13fc2ec83c08473 0x8e627f82388493 0x8e449f828f1261) (w 0x804316813111c6 0x24344b780110e5e 0x5c430f895901ca 0x153c40a831281cb))))))) (q (q (q (q (w 0x28bc5a28939127a 0x94c059838b070a 0xb941b18bdf1a1a 0x18b438e88f90656) (w 0x32417741318d02 0x73211cc93f11f2 0x4c4b8425381ca 0x2434098893f0e3a)) (q (w 0x25bc008820102e2 0x368c49f401381ca 0x4e00989588263 0x109c47482490605) (w 0x368c2a6854f022a 0x13fc1b180b3168a 0x243411c88f90656 0x3944b780110402))) (q (q (w 0x4e4ac82530026 0x1dd400189c103e5 0xa5c65587390fc2 0x17a43d583e30526) (w 0x4a001c6110fd2 0x186a009c1710c3e 0xbb44b840438086 0x396190859111c6)) (q (w 0x12cc3e785150f75 0x1c7407285ed0626 0x30dc2b187ab08e6 0x24342ab85890bd2) (w 0x25641008053127e 0x396008896f0026 0xf6c69d851711c5 0x243c47489c90642)))) (q (q (q (w 0x2cc2f487ab0c0a 0x14c49f85570086 0x16a410e81b48087 0xe447141b58ac6) (w 0x24fc2ab8043036a 0x44009820100a6 0xe64ac80e512de 0x1dc01c889d0011)) (q (w 0x40201cc2010026 0x153c1958b790166 0x10e05a88f909fe 0x1dc27f8b3916f1) (w 0x39603b8d2480a7 0x24fc07283c911c5 0xe400988f900a6 0x5c430f82010022))) (q (w 0x153405981f08023 0x2d421084ff0a9e 0x4600889208027 0x1944ba40398e52) (w 0x396032890e80a7 0x4060bb8f9506c9 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1271296300895576361800472935665744144610156566),(2,220453289410566),(6,1581153),(8,9150625515232048922655),(9,571994494771501847447356047391),(11,126455515504777),(15,995415378846400626),(17,4868332964280543196030610499297312),(18,370242004494155684002153376734995881852945),(19,794657),(20,1761313),(21,36574249231377581612654624),(22,127006882013353),(23,68007981018575742270840969),(24,11437373169107428753439),(25,1013413282802032797),(27,309514329630133965006055931930),(28,9150670555076613324831),(30,284757342454557254828966543391),(32,827008931539970492153197092896),(33,571994494771501884832362676289),(38,96720965417101575888158752),(39,8117481711128026448011),(41,74962255793730081983299615),(42,106115422855214),(43,594278926635908749966892212288),(44,14698537094),(45,63145956778113885530151118148204986424),(47,10671579281),(49,7626810007714493832351594782195768),(50,508942495175147551),(52,9731891246),(54,10671497262),(57,10671448110),(59,14698537099),(60,981902929555538035),(63,8486511185785705512993),(64,62871780463815627174445190),(66,3221610538),(67,1121523314097201198),(68,1581239),(69,123323420671536547729367072),(70,1080987069898670224),(71,1121499123834839191),(72,8539508527287539113596986302324758),(73,8265006121920630620221),(74,353),(75,1080987069696835665),(76,9150666050926625734753),(77,37783396411920546149957657),(78,6899870505871676227698),(83,41210733274188887150868609200074178592),(84,136902083854369),(85,3991988576411953850705612070411677629077864454),(86,1042382087327481035551121268767),(87,13872514559911175979096),(90,127008090284239),(91,1035928528602734689),(93,12618117929806504124441),(102,25993897478173524536410118),(107,72543149780425006150770719),(114,72542411658439035206238239),(115,284755528844466903999750340639),(118,65289926773522866186215450),(119,1035948325248319602),(120,1121520566727778418),(121,11437526309087280939033),(122,6288010013253564645046023434280991),(123,51512615428902368443526764086327394335),(124,100948663637102303665315858),(125,105563317993505),(126,2535541388934262096717694361665561),(127,544988887400505376),(128,53175245827218287413376583166511538182),(129,9298276032315267891314),(131,284757040223115862520848039968),(133,527426234951974958342899630214),(135,76169927396920719559032864),(137,1121499123834781831),(147,64987548226604016281632883),(152,986372990856740950),(155,1117019163707097185),(158,8265123232001669980187),(160,9150422813657874776121),(161,623996740285035245162774364224),(162,614076294640216609290952581153),(164,114852565094406978030247963),(165,37783174906860529969905696),(166,1040455773435060407),(167,1013428126947156118),(168,69519064483545852848431127),(169,69955653855569445169670854628402978838),(171,8855473083357954695207),(172,50583642456090),(174,614090803558139171936910303347),(175,72542633564367247515058207),(176,2398324453952643661847),(177,100949475365906288218857503),(178,5030631850959625915637973905571870),(179,337597330710398676098632265746109478420512),(182,9298276029016866521177),(183,8892366574258851537069),(186,1288047087694594070),(187,157232310509594),(188,72544035606949261717733408),(189,157232243359766),(190,864776900563828769),(191,968375087236636827),(192,69823546729544850863652978),(195,864778000343957537),(196,1008911880251703329),(199,864778000075456545),(201,41210936202299091192614968490950131743),(205,539799889810955336557806223391),(206,11806461178467112427545),(207,8892195436921644072993),(209,623987673119901099172679073857),(210,436899197003243549),(211,1843324),(212,864753254016483359),(213,1008911880117485601),(214,37783175123036610887082016),(215,557135886064202096774431907871),(221,47832447057951),(223,9298276019114752237646),(224,1116998272919207993),(226,623987670869195634355137372192),(228,7121285486749087408273),(229,123699420667959),(230,9298276011422801903648),(231,8302025743848468324497),(232,8486511185786645037089),(234,391843406298734618),(236,871584749913088770774127009824),(237,222104838832168),(244,31131758528153741401669642),(246,57181517660198),(250,6126015639875505131857889691000838),(251,100616656707630),(254,9298262523166928306345),(256,119859653853215),(257,824254950284402785),(261,157240296472607),(262,1540279456911474758),(263,8486322025807343861928),(264,986388934379675801),(266,1010265462141119307110360383520),(268,51509653781110971594074648733632790567),(269,4594454426482128090202614201080816715860148256),(271,1837521980254511180),(273,72543629796591288629592095),(274,101716571013289),(276,8892312533805926981663),(277,41210611604507597074156980532410581022),(278,9150666051479267647654),(279,5756032738067560767504),(280,871585957584250580057897762848),(282,8892258490609593229343),(283,299616249703458678612812840966),(286,74957570217160815872958496),(287,12322934004627232448591),(290,8080637770274096636019),(295,6789226065828525613194),(296,114859537981668596111482906),(298,623989487726358860651275321500),(301,1085484072322023622),(302,842273745968218226),(303,124523824041332731275378705),(304,8855504620655008465011),(305,83567246057503),(306,9298167925029865488417),(309,100059920670745),(311,131956495843440),(312,8486488680434771607666),(313,11142342363015744405542),(314,166029477404714),(315,166029477404710),(316,166029410254886),(317,9298023790046486437952),(318,2535598340524442603861469882122289),(322,105563317084191),(324,557107777653434323411017146399),(328,2080587798),(330,968376734893449369),(332,1008911879848984609),(334,299610507010645080449118470160),(336,932347389191602192),(337,435611613816968391504568894173754897457178),(339,1085494515534741673),(340,1008911880117420065),(341,132504104607790),(342,12987070831176561827872),(343,3925101316065237668261483763708924827911127072),(344,623979815102064584239539298362),(345,8302021240248908120221),(346,1040432681274564746),(347,9150593953745940783137),(348,282266651374322594358569009170),(352,4192710258614144100361688105824511435815149608),(353,1842007985212497967),(359,100617462112370),(360,102816485367922),(361,8338910223695779127410),(362,623979815102064580937245974554),(363,100067639189619),(364,96723363845181756778397728),(365,8486488680436583743642),(366,1044962121572802695),(368,34456636623030742931537938),(371,36574175444395789820223520),(374,170161290346340360972217733465384341995551),(376,1017933926738862194),(377,4462672367114749889188594243067926),(378,7969808679346279465096),(379,13892640814),(380,9150449838560012861473),(382,132503030603822),(384,119861196939379),(386,343),(387,1396146674501828646),(388,129664783923621707680833562),(389,1396146674501730326),(390,1396146124410372118),(391,1585320401054597152),(392,1288129559590002720),(393,66527433523256),(394,10133700639),(402,18136064199188913963876374),(412,968375087236645023),(414,1040455772025577518),(415,9298023790048297885727),(416,8855446067260836151329),(418,50031738748959),(420,138546586230899),(421,8043645193034236928064),(425,75264635128894884081279129),(428,75263159303789047847223432),(429,1116998273120780461),(432,74962256289190363632361504),(433,19647221536770239666315286),(434,792372901440366748789819834395),(436,1414163272303001611),(437,1414163272303001626),(438,72542633438249964670287902),(440,72844680538322124993282214),(441,851283145722814619),(456,14497276042),(461,972895731307823218),(462,1008911880251736097),(463,37478951172067865624117276),(476,968389382498607239),(478,614090802119094909275252056096),(479,995415378376646854),(480,120960977617030),(482,562985691509047338),(483,544971292731113504),(484,3210026233040965206047),(485,309521583406471128460841713695),(487,65894057930196371574030368),(488,824246703410593945),(489,56628540203050),(490,292766414526455825),(491,436899194788372509),(494,614090802119094952709451423792),(497,35738154893360),(498,1441187618913452064),(499,1441187618913386528),(500,1441187618644951072),(501,8080642274973436698738),(502,945838393240854617),(503,8523328116583991533599),(505,123158187483167),(506,1558296054712582170),(509,36271058496239748084465688),(512,72544072541012140537995378),(520,63779392602162),(526,8855364983771751915550),(534,8486466158589753508040),(538,123149664657439),(539,36271058496239748420042776),(541,56630687948874),(543,12987016787981905813536),(545,127008157278374),(546,128107534688406),(549,47834259308566),(550,990912328974418034),(551,12765664863547799822362),(552,127007083249801),(557,2878034390303264292870),(560,5030631855191235327246594361122848),(561,120960977617035),(564,981899081869263046),(567,7084391982655930638369),(571,1040455773166362759),(574,436884901674221593),(575,130305953980587),(576,66498484158208914712928410),(577,1085495068377850032),(579,13892722734),(580,1558296054712647754),(583,1504313881341321286),(584,183623811194954),(585,183623811194950),(586,183623744045126),(587,14497276039),(603,29017319088589939268976656),(606,50029926801437),(609,563003285104230429),(611,990912328840626290),(614,123709286916241),(616,37782510941182860168790047),(617,1040432681274564753),(618,97318390079534),(621,13577348635934797389872),(622,111225640025577860217970735),(623,100061396860959),(627,1117015867454496920),(628,986391685037809803),(631,123709622419480),(632,1585320401323032608),(635,9731924014),(637,118211795902578),(638,120410819158130),(639,120410953375858),(640,856729468851422489244722987090),(641,117661972979827),(642,292760367212527647),(644,1360122824748253201),(649,1540278906820018198),(651,15975173128199684227103),(656,1540279456911474710),(657,1135043461982658740),(658,117657945710681),(659,1040432681274720302),(660,188591442939127396983696156356798960403760381107994738),(662,73752592536779443454320793),(667,1558295504352788506),(669,2147737622),(670,1139513521673158810),(671,871585955296764236878052032544),(672,614090802119094960401670209566),(673,562985690770702365),(686,12618117929805699014681),(689,53332488683552),(691,279803768576604373966018437152),(694,562985690770694173),(696,8523413693231168676015),(698,105563720744993),(700,614074479148355678970837401648),(704,30238650351638),(705,8302025738900263403673),(710,12322843926036474355739),(713,871582331471090706600543387680),(715,30790016974870),(735,166037463367727),(737,29017651170518961222123548),(738,37480131907821365445066780),(739,37480242601796606584487964),(742,1139534415481421978),(749,4132561606655254863912),(751,106115288629401),(755,544983387359035417),(756,413),(757,127005875298350),(758,66528238829624),(762,7140032177226189398194071995605024),(763,11437373169657520209951),(764,29319845686869884500394006),(765,12323460986806127427663),(766,37783396497502685851615297),(767,986391685037818015),(768,1504258906229702735),(769,8265069192108837552161),(770,432),(774,420),(776,428),(777,424),(781,17594266632214),(782,13892632622),(783,123158188507169),(789,55617339480852335115362330),(794,12986944724889504055321),(795,13208413754460270542886),(796,7261726634847250969592856341962822),(797,1504253408134668358),(799,1080990919330308294),(801,12323397936965059477583),(803,1040455772025577647),(806,1080969473349263407),(808,8265069192107898028065),(809,100954161410918088182521930),(813,1085494518957334697),(818,1121499123901980838),(821,53332220182560),(825,4132561606655254822952),(827,792357792782234157216927318032),(828,9298275989428407640121),(830,12987052816778924843040),(831,76171219011314642461261996),(833,8855419053355559501905),(839,34155991687204313244106783),(844,9150449851753615007760),(846,8855301933377975492641),(850,105557143191584),(851,4612231017210795745367),(852,134705409581170),(854,124808731189362),(856,134155586650226),(857,134154512908402),(858,299608995853370561062601113606),(859,124258908258418),(864,20771520163811004558456401839370944518),(867,20771641892937597656682705808196436000),(868,8043428983966091452445),(869,503638508511097501599067267999990800597032),(871,136905640812658),(872,1135043461982617715),(873,1135043461982355571),(874,136355885244595),(879,4237642536536581450522740695042061408007585844),(881,517290344743233387603466977292448157933625),(886,106390084357094681826557981),(887,53332488618016),(888,544999334170386520),(900,563013732679770189),(902,563016481593065532),(903,32989308665882),(905,15906611389),(908,53801811172330366824841242),(921,100615985488010),(922,216055242899462),(923,216057524879400),(925,106389051186294267465375761),(926,222652312666118),(927,224851335921670),(929,3449143),(930,34155991687204313848217632),(931,4612194960923368480800),(932,3547451),(933,123709286916303),(935,3514641),(936,225324734113190033643867955206),(939,710606902395427608525661249562),(940,3514653),(941,3383583),(944,35738154827808),(945,3514655),(946,1032479775902142136430881038362),(948,1040455771018895529),(950,26391433527334),(953,102815008776326),(954,3186983),(956,3186987),(957,2140020494574620327942),(958,12550856818),(959,56628540211247),(960,31133049948876931300982831),(961,463919145969901590),(962,3547439),(963,3186995),(965,3350835),(966,3383607),(969,2029367048982287867926),(970,3547447),(973,1139531116342124698),(974,3350841),(975,968374537145081902),(976,3416379),(977,846820507706706249576388157522),(979,9298140900131283918875),(980,10551929453568162258970),(983,32989308600346),(986,3547457),(988,66196436693305054948753439),(993,224306009833544),(994,3285347),(995,871584748658467005220858331168),(999,11806479192865622130720),(1000,3481935),(1001,3514703),(1006,85772108046369),(1007,3318099),(1012,3514711),(1014,74962256293718160435232903),(1015,436884901942657053),(1016,3416411),(1017,3514715),(1018,1040449725516931207),(1019,396364600662482975),(1023,66196436765371994835517471),(1025,1824024375511933004),(1028,114363101438023),(1031,76171477238698530349047922),(1032,3449191),(1033,86867928424477),(1041,8043748803866770071667),(1042,508942496047685664),(1043,29319698112917294823981078),(1045,1695903),(1046,3416435),(1047,3449203),(1050,307045703955184262902547415072),(1054,8338770595064497520754),(1055,102816619225202),(1056,11806208973589243494429),(1057,930978063257944152151251673116),(1060,8043645194137707954209),(1061,544997684231733304),(1062,4381530368342877992108847482863750),(1063,846820508149126327687409426454),(1064,1139531115805499549),(1065,117659959230615),(1066,4243215057748501389391),(1067,8523382168580378509426),(1070,72544072590571531473723507),(1071,7140032177226632345236223594078240),(1081,4612122903327518466074),(1082,85766269313055),(1086,136355549855849),(1088,563003285641101341),(1095,8486367051903113371681),(1098,86871082803233),(1101,864735114222420015),(1102,1008920128266493985),(1103,702645112874147868),(1107,76170222544830296958304288),(1110,1974396),(1113,86871888109601),(1116,4612194960923368357905),(1120,8043708259925788049435),(1121,824246153520562329),(1130,13651725588179337232434),(1131,69521278376644494559854707),(1132,292764765259038737),(1133,11806461178465904492561),(1134,508960090113040416),(1136,76472638732920062094139546),(1138,846779545021571229),(1139,8302021240799134081227),(1140,36574175444400737622622240),(1144,963870386419859479),(1154,9150593984536695742522),(1160,15053047625036465766440),(1178,65894353303266140340469810),(1181,1035947775424593999),(1182,12987052816778052313120),(1184,9150666047630171045977),(1185,1139513520800653469),(1202,292766964819165209),(1206,6369444173129997105282663248683041),(1209,544997684231667760),(1212,83566574952471),(1215,29319845736440270149992480),(1216,986391134678147211),(1217,8117553800061971415155),(1218,36573216069578322816008223),(1220,562985691509030944),(1221,3357699280767577350162),(1223,11806780964827048632352),(1225,5801383230797183359292692140400662),(1226,3383355),(1227,126457662332999),(1229,968361341596409902),(1231,9150593986187708997784),(1233,53331616178208),(1234,1540347076876484630),(1235,9187464955233519591538),(1236,13872496542763753201752),(1237,8486484160886587252763),(1240,1044962120432017454),(1242,138554371571901),(1243,103366957998188231465033759),(1244,8597218666330316988586),(1245,8043645209524696244251),(1247,8265123235304366096417),(1248,11806425149670160793647),(1249,100615380738099),(1251,9150666051479267770566),(1252,96722588789153246367678496),(1253,990912328974811250),(1256,111225640025575109828288529),(1258,71334740879533037279838348),(1259,8892299034010014236811),(1260,7711148898211076890642),(1262,3547423),(1263,11142297321521979711530),(1264,4575283467173063131176),(1265,74961555222847426533965938),(1266,8855419025868775497821),(1267,15200626076826045120544),(1269,9150593986731289845789),(1270,101167352135703),(1271,11437526317883373985814),(1272,8486322008206566809616),(1275,7600923336367873310753),(1276,1040440377856114857),(1277,1008911880251637793),(1278,36574175444396339576037408),(1279,8080516178031825715357),(1280,1044962120431952007),(1281,34456378341592113233592338),(1282,11437526296992653131814),(1283,69520318997307479908802602),(1284,11806479192865622130736),(1287,963857191877664907),(1289,871582331249567630537861496864),(1290,123709622419609),(1292,1044962122311065775),(1293,130872972157190267312922656),(1294,1139531116141191322),(1295,783662071438106641),(1299,6936818041063652671602),(1300,1117019166458962054),(1301,6752269527285920596103),(1302,8154429267762761384050),(1303,3514721),(1304,2892097),(1305,2072672),(1306,37783396483980339681173563),(1307,113643491678320666228826199),(1309,707150362641645626),(1310,102814874558598),(1311,37783101264017565820608544),(1313,103367400792108542871592982),(1314,87421711769734),(1318,986407080079966322),(1319,9298086840439994327101),(1320,3481903),(1322,13892837510),(1323,238046415151126),(1324,120407194820742),(1325,563003285842837578),(1326,11843354666614263267366),(1327,194069171658822),(1328,127008090284167),(1329,35737886392352),(1330,563003285842886688),(1331,1040432131183337622),(1333,9150593984536427307062),(1334,4169401058206027399200),(1335,3416445),(1336,9150593972441799458873),(1337,96718677764131256539545629),(1339,1139531116678127770),(1340,106115557187752),(1341,11142342353119804121105),(1342,9334894775044209459368),(1343,1013412731167154326),(1344,990912328102273183),(1346,986403780940742794),(1348,100616522227758),(1349,828762948495392906),(1350,105562780868657),(1351,517964540790104090),(1354,12765664862997775466522),(1355,1085494517078237230),(1356,14832607381),(1357,792356585258722879859044245536),(1358,1044962120432017583),(1359,846816880043695580120248672326),(1360,1135012671697158205),(1361,132503030800430),(1362,508960090381549647),(1364,138548934615101),(1365,9150404799263056519191),(1366,1044962122311065646),(1367,116560246309013),(1368,15090724729618744729610),(1369,8265123215508995563547),(1370,132503232192558),(1371,3481969),(1372,1117015867252736089),(1373,1135030266030686301),(1374,11806208971939372072977),(1376,792349332072929274772731658272),(1377,986375740105891990),(1380,62129386946608),(1382,11806479223652350337056),(1383,9150512907648506642489),(1385,842270998531358858),(1386,1135043461982617789),(1387,11437499272096421175334),(1388,13872496542212319518776),(1390,13577312604388260847633),(1391,13892837422),(1392,136352327213111),(1393,828762946816860199),(1394,13651153631026661179442),(1395,76170591763467142023053466),(1398,11807033205447031390240),(1399,79172421165135),(1400,35738154893344),(1401,7084369466306188484638),(1403,31133049957884130555592735),(1405,9298086821201158496334),(1407,1116978479695863836),(1409,12987070831177367224352),(1410,1035946125889749142),(1411,8486470663288824971398),(1413,986406529451376754),(1415,19647258430245742634549270),(1416,1013431426891849943),(1417,37783211921949165929889821),(1421,968389382498336903),(1422,869297543829495962),(1423,1116998273120706712),(1424,1400966),(1426,13872496542762007986201),(1427,8486326530506415587462),(1428,12987016787981905428497),(1429,981886983817388059),(1431,34456525915544702910005271),(1433,8043645186436696907807),(1435,86446239846732509775347738),(1436,1237130),(1437,842273747041992818),(1438,563016481593196636),(1439,66194370657973198062354454),(1440,977398780709625990),(1441,27918860446),(1442,986407080079573106),(1443,124259646742642),(1446,138548934844507),(1447,9298167939323516395550),(1448,120410617782426),(1449,105563585519647),(1451,9150449853955188408377),(1452,9150449837458353037343),(1454,27506161805062804009533446),(1455,127007620407462),(1456,990912328639299788),(1457,96718529974000387191210001),(1458,8855419042361449373723),(1459,508963388580814865),(1460,986391685037965471),(1461,96718677800160054363815961),(1463,1288055334098952214),(1466,100615582834826),(1468,1040449725517127830),(1469,1013413832088191132),(1471,842273747780182166),(1472,986394433816969373),(1474,1139531114798792861),(1475,119854485659731),(1476,100616656593031),(1477,74962256262181963698995232),(1479,87421510402081),(1481,118761685926023),(1483,28724166703),(1484,9298239982621621100591),(1485,8855365002462174257199),(1486,1581152),(1488,13208413754460270772294),(1489,100617193595030),(1491,139101106733120),(1492,277330306866150151540777033775),(1493,299610809352780439751368302624),(1494,8560329705974331457736),(1495,1040455772629491847),(1496,8855220860884947009568),(1497,869297544366366874),(1499,7464233779847732961745848897241160),(1502,63140865400600210088290008187105935388),(1503,986403780672577675),(1504,139101106602048),(1505,508942496047562769),(1507,1950106471098482719),(1509,8486488679886492393677),(1510,124259109585010),(1511,292759816450072593),(1512,1842040971433844776),(1513,26297235985448724523532298),(1514,508942495779250208),(1515,8265123215508995792923),(1518,11678351531),(1520,56826155070416369027842187),(1522,7505115550092362133623752429551632),(1523,104577839343829602439716895),(1524,8855220860884946976800),(1525,8264789916149141086255),(1526,1013410532143874201),(1528,279803768724178326555694850080),(1529,1040455770481967273),(1532,119859249930267),(1533,225331384385924658206408327174),(1537,37783101318056363772248104),(1538,62266763696777452650233873),(1541,103915929870504),(1542,436897547668365329),(1546,106394770266998493036683296),(1548,1666456668710273139),(1549,1121523315976626377),(1551,931043344219167655751412547668),(1552,972895730301067417),(1553,7626800101776549316084055187292256),(1554,9150593972440189042721),(1555,9150449851754554531870),(1556,9150666030035837517881),(1557,4612194978516896579613),(1558,2147737626),(1559,100949475338879192359239703),(1560,534855084556336815274632355976),(1561,96718677800160054364004384),(1562,8855301933380122583070),(1563,544988887064903712),(1564,842273197286178931),(1565,1288079527045750803),(1566,9298140911124588765262),(1567,101716906573991),(1568,7084234337974791905344),(1569,12618036865563303231567),(1570,118207768879242),(1571,127558852821063),(1572,777500097263769101223275757627),(1573,96718677800186443045756969),(1574,986405979695562867),(1575,1845914700889494800027447644577810),(1577,8486322015906839584791),(1579,355810211233259542),(1581,13577366650333038239821),(1582,8855365002463449587776),(1584,8855274878243026100282),(1585,8080637787865074450547),(1587,36574175403863393710907425),(1590,777444480735463047443700367400),(1593,8523233532200489115763),(1594,136903762043084),(1596,74961333740315296645193758),(1597,11806479192865622065184),(1598,36574175444400187866800160),(1599,8080281956762583310425),(1600,8486340044054076768371),(1601,517963990832963606),(1602,828762947421552686),(1603,11806461178467179749408),(1605,846779546565034098),(1606,1121511768487010418),(1608,1044962122311327951),(1609,8486479672687237652682),(1610,8302021239149329752179),(1611,8195034411023809409839277353066528),(1613,479164762186153258074321786725239284277274),(1614,8265073695708465381409),(1615,1695889),(1617,8043645190834743615543),(1619,76473708738656327737770163),(1620,14020088512500852293692),(1621,1842034374364004401),(1622,1288077325875019807),(1624,9150310227519171952656),(1626,127006881923177),(1629,1121520566459342962),(1630,65591752850453705762545680),(1632,1269894),(1634,1040455772629557383),(1638,8265123215508592926751),(1640,8855301933380123099169),(1642,563003285842821152),(1643,8080646800015688802418),(1644,1499200),(1647,13893034119),(1648,1121524412870746278),(1649,10671497350),(1650,299610809242050439560963653672),(1652,103916399558813),(1653,1842004685268148230),(1655,8523377664983972364403),(1656,1747432393037717551),(1657,1824007878944710662),(1658,123709890822301),(1659,11806208973589042167833),(1660,1819489987075645487),(1661,102816485294234),(1662,12322934004626561294353),(1663,827018908129880225243970019415),(1666,916151799441142539984130727986),(1667,8043645194136902647841),(1668,8597025012095827361942),(1671,11437373169657520111647),(1673,3793263735438554786575352534868118),(1674,1040428282691272873),(1678,4611978784841914384401),(1679,1139531116342476954),(1680,76171477238713925323776114),(1683,1695919),(1686,9298023808193931870364),(1687,9298023808193931911324),(1690,1017933926738837618),(1695,8523413684433464967302),(1696,11806208973588706598929),(1697,12322825909438941618199),(1704,15503999111),(1705,13872514559911175979064),(1706,13651396827605965365330),(1709,1974336),(1710,981902930159935638),(1712,7627097171416228316218063256559649),(1713,11437499272096421175318),(1714,139098825392161),(1715,8486511180284925698087),(1716,1040450824827379878),(1717,237499880955974),(1718,1859699),(1721,12617969311018801094687),(1722,8486367044206531452959),(1724,12618090910408166268950),(1727,8855274911783164182555),(1728,94905288935630121780789279),(1729,12765556771658379026443),(1730,1504264404458922058),(1733,986391134678106271),(1734,846779546095444138),(1735,10671415342),(1737,98967926169768),(1738,9297807598024261525520),(1739,986407080079450226),(1740,1099002568590942322),(1741,102815948431406),(1743,986406527370879090),(1744,8523413693231168536710),(1745,986406526230118514),(1747,1017933376915914866),(1749,1302673),(1751,6863013050369096867955),(1752,8264857502583775559738),(1753,74962256293718160435380270),(1754,9298276029012705771609),(1755,8080642291464701821042),(1757,9150593986729276547159),(1758,9150593952648576835612),(1759,9150566928848098377817),(1760,130873304347249111032258592),(1767,986391685037899935),(1770,1040432681274703918),(1773,5111736710019457214804648511569964),(1774,132503030833198),(1775,767579045237236939775961128998),(1780,4464404825654161514513),(1781,67706930267882242980970543),(1783,130872971774374953070362647),(1785,1433745),(1787,1139531114798727325),(1789,104576695600647841765367834),(1790,1013430326775996573),(1791,1013430876934242385),(1792,1121523315976298665),(1793,98410317701146),(1794,8486434619646318420065),(1796,7932937721842857205875),(1797,8043748803868984664179),(1798,968375087236792473),(1802,68010010345069779467100183),(1803,87971601760390),(1804,1302574),(1807,8855364996965891448886),(1810,1085493969067368582),(1812,9298167905236373741599),(1815,837756402579759239),(1820,9298086833846011830353),(1824,9298194954321929101383),(1826,2039872),(1838,1022437525493801114),(1839,846818694760842776950768074774),(1846,842273747646120104),(1848,13872496542763753201720),(1851,990912328102273181),(1852,6899906535768945041562),(1853,6899906541816393212043),(1860,968374537145409674),(1862,12349530247),(1864,12349530250),(1865,1040432681274720431),(1869,968375087236694151),(1870,1040437628540108969),(1872,62476251402708055010567876863376916520),(1874,842274846889312426),(1903,11807051219837286547504),(1904,8486213926217247629345),(1912,1040432681274704047),(1913,9150666051479267631279),(1930,8486515704233438339277),(1936,17833574498879822037737478),(1941,309514329703889416103032922159),(1942,9150404801458388541468),(1943,136353803935833),(1944,9298276030114096889970),(1947,13651113095329869389874),(1950,100063678832697),(1951,76169411027718040785748122),(1953,102816619585650),(1954,19646963250823611354791942),(1955,824256598612434990),(1957,96768433020974),(1958,96768433111086),(1961,13892673582),(1963,6789090952341407989849),(1966,102815813910574),(1973,136343804387383),(1982,8855419025868774957083),(1984,15089999668772650590265),(1985,138542827675707),(1989,2454411750519655415023005472251933),(1990,79169199677487),(2003,76472675437228434505547921),(2016,131945757810735),(2018,131955220553809),(2021,9298275974031285362743),(2024,138553095626845),(2035,931005871798895159290219675704),(2057,9150566947541339070491),(2058,9150422813660022513722),(2060,9298275989428407902297),(2061,9298275991627162722397),(2083,69521167673662056447795350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573637 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd920dac71f0021 0x238c07281771f82 0x1d8c3c2803902ba 0x17a430886050f56) (w 0x60201cc9211ada 0x3962e485cb1622 0x2a844e48d7f1859 0x17a43d581710b9e)) (q (w 0x1ab418a8a6682bb 0x30b477981150b46 0x6d4394815d02be 0x248410080390022) (w 0x5766f988948073 0x24c4151817305e5 0x17a43d58029127e 0x18143c286110ec6))) (q (q (w 0xa340b885750b9e 0x238c486896f12d6 0x8040b8872902ba 0x60649080390022) (w 0x21c20f8c74712e1 0xc84748421d8992 0x238c7c189c10473 0x33642f4815d0f56)) (q (w 0x25ac48680770e3e 0x5c40c080390e52 0x73201cc0110402 0x272a0aec039036a) (w 0x2d4072818191ce 0x1eac41d805a81cb 0x1e3435d838b14de 0x24346b189710f1e)))) (q (q (q (w 0x3247b5896b12de 0xe447c8029127e 0x440ae871f0e52 0xe2c00141b59242) (w 0x24fc4fb8cd110f2 0x7f433440038052 0x101427086450d66 0x153c22187f71ae6)) (q (w 0xaf400184cd0566 0xaec68781e5121a 0x18342cb87e90e86 0x162431684c70c22) (w 0x1c7c7b581950192 0x5c42ba85cf0e52 0xa449f88f9036a 0x804008815d030a))) (q (q (w 0x87431040038072 0x6140b885750b9e 0xc0ae81950022 0x77c29141fd8402) (w 0x191427086690d66 0x7946b483ef1ae6 0x1fa43a182bb1a1e 0x324308860d0b2e)) (q (w 0x3dac00181fd0a9e 0x23e40da87290e3e 0xe40ae8029127e 0x66a001c9210022) (w 0x36bc04c40119e5e 0x264c47e88e30166 0x18443b1817100a6 0x23041738b648073))))) (q (q (q (q (w 0x1a0a0aecc2d02e2 0x24fc61b855701ce 0x6d670480b68337 0x574471819b11f2) (w 0xe6001871d0072 0x5da0aec34512a5 0xe1c00782131e42 0x321c5028363070a)) (q (w 0xb140ae83c70656 0x1d8c2f487ab0072 0xe630687430c22 0xe601c83451291) (w 0x3320aece090131 0x404090811d19ee 0x6d44718c57185a 0x1eac17f80b70016))) (q (q (w 0x1e143088763132a 0x33629789330c0a 0x10fc49e855f176d 0x24320cdc4a711ba) (w 0x4449f40398072 0xc38e80991c16 0x23a2008c8f90072 0x44015c32b0056)) (q (w 0x256438e896f12d6 0x59c0da88e28023 0x8e489890b0046 0x238c0ae8193127d) (w 0x24fa01ccb8b00a6 0x258c0668941007a 0xe40b880231266 0x51c35e85c48047)))) (q (q (q (w 0x11cc25881791352 0x76461b85571c5e 0x238c0da893f18c6 0x1c01c802300ca) (w 0x1fe437d81710132 0x1c7400185e91076 0x23e2008c0110b12 0x8e4b7896b0056)) (q (w 0x57a008c71d0022 0x8c001809900fa 0x464ac871d0022 0x24fa011c5db0e0d) (w 0x444b8402b9c1a 0xccc19a80228073 0xf2c57888450b7a 0x1a041c585e91312))) (q (q (w 0x243401c896f0d76 0x1c1c363896a8047 0x85c4b786bb159a 0x25c41c589890f9e) (w 0x8c2f487ab108a 0x464ac8011121a 0x9644f040238e52 0xcd41ed84db0d22)) (q (w 0x25aa01cc64b0666 0x42029c87d0d22 0x2b92008c9710e3e 0x1014270863715c6) (w 0x24fc06c8c210a92 0x19b433781db1006 0xc845ab8141066a 0x20bc37385fd159a)))))) (q (q (q (q (q (w 0x153c3d5883b1022 0x1bc42f4860d0c96 0x1f635d890b121e 0x1b9415d88030055) (w 0x1d1c34281db18da 0x33612b838b12c6 0x143c15d8ea10055 0x19cc3a389a918da)) (q (w 0x1d2441d88f9019a 0xcac19082170c0a 0x1c3423c8af10666 0x17a4422870704ae) (w 0x26244b786bb0716 0xe2c57883371122 0xc011896f00fa 0x10fa008c9210022))) (q (q (w 0x10fc48140238b1a 0x293453b85a911c2 0x20d42a78905089a 0xae48a89130c0e) (w 0x243c015871f1211 0x242c2f487f90e3a 0xae0088003122a 0x40a03ec72912ad)) (q (w 0x13fc22680cd8ba6 0x381450f84b882bb 0x310c10689390816 0x2ac447f84e10fb2) (w 0x16a423980c90b46 0x5b461b867d167e 0x454303815d127e 0x1fa43b185e90ff2)))) (q (q (q (w 0x5764b486810c22 0x22dc0ae872912bd 0x25bc09081170e3a 0x445fc81150056) (w 0x335c452415d8006 0x22c42b1843f0a9e 0x11343cd8d1f0b52 0x57e2f487f909fe)) (q (w 0x30a20b3c2030639 0x4044718167014e 0x14542f683210666 0x138410684310b8a) (w 0x2cc06480c70b46 0x19f459f85a908e6 0x57c49f8557186e 0x1fe43d581170b12))) (q (q (w 0x18443f487630bd2 0xac4b786050f0a 0xc0088bf9022a 0x14a2053ca3302ba) (w 0x240e189e3008a 0x11346d18b0b0132 0x36d463f887909fe 0x20d412f854f02da)) (q (w 0x1164bb89690c0e 0x24e422f85830805 0x2ec44c81c70876 0x138427e8455127e) (w 0x173c2d185a5089a 0x25a445b804512be 0x18443f4815d014e 0xac08b896f0bd2))))) (q (q (q (q (w 0x454008800317f2 0x11607080b68057 0x29e05980c90261 0x18aa070c71f12ad) (w 0xac61641018642 0x13fc1dc80088057 0x2c39f413180ee 0x2bc20aec0b70116)) (q (w 0xbb417b41018202 0x327c0d1415f816e 0x57c09e872916ca 0x2d9401781a282bf) (w 0x1ca40e3810d0222 0xbe59581710aee 0x59c0058f4511c5 0x364017813d016e))) (q (q (w 0xc8419983371116 0x4744a9898915e2 0xe2c37d81250242 0xc486838b0202) (w 0xa4c5b2402f8056 0x31c09e8f210e52 0x85c3fc853b02ba 0x2b3408e81211312)) (q (w 0x4362f487ab0f9e 0x254c086815f1181 0x40437d8171024a 0xbc49f890d0716) (w 0xbe01580110006 0x16bc532854f01d9 0x1bec01781cc81db 0x18a4690402f8056)))) (q (q (q (w 0x33606688b48203 0x334448833715e1 0x13fc6d1844d01b2 0x92c0ed40cd822a) (w 0x1cf43c482c9078a 0x85c29d80c7000a 0xe2c57883331312 0x24fc08e812105fe)) (q (w 0x1bec08b80cd12de 0xbc00880030716 0xaba002c02b121a 0x31ec16f82170496) (w 0x1e843d587f906d6 0x2c3c192875d0eb6 0x2c1a066c38b02ea 0x123406680b30202))) (q (q (w 0x33627f82ff0df6 0x3360668131126d 0x1e841b582bb01dd 0x406246904681df) (w 0x2c440808181126d 0x5d419080b3168a 0x3bc3d6875d0f9e 0x13fc1c580cd12ba)) (q (w 0xccc05082b8819b 0x186c38787af042e 0xbfc066898915e2 0xb7c15c40cd8716) (w 0x1c3c3d782170182 0x24fc4c48af10c36 0x24341c58005019a 0xac008800305fe))))))) (q (q (q (q (q (q (w 0xc1384005805e 0xbe0028011005e 0xe5c05289ef05c1 0x183457885970e86) (w 0xac017893f0192 0xc48589130022 0x460028b5711d6 0x4401781d5127d)) (q (w 0x23e2008c00511d6 0x17a43d5896f1866 0x1601580050022 0x2482008c75702ed) (w 0x31c35a4005800a 0x21542068c3b1486 0xae30887e90ec6 0x254a017c4350009))) (q (q (w 0x2ef2052c9671486 0x26ac52189070716 0x1e9c052855b0aa6 0x5cc460884f0e3e) (w 0x6640c5893f02e2 0x18443f485e9108a 0x143c4ec40cd8052 0x2a3c61d8855035e)) (q (w 0x259c4a98937081a 0xa43088763127e 0x406001896081df 0x156c086c5530dc5) (w 0x4c63788e71022f 0x253c38f89550d76 0x24fc080802b0e52 0x17a4422883b1042)))) (q (q (q (w 0xbc06680ef0052 0xb0209ec003000a 0x16cc32585fd1896 0x24cc57d893915ca) (w 0x8d438f84eb151e 0x4f4481892b125e 0xbc49f80cd01de 0x20bc2f4883b0f56)) (q (w 0xc00280290c1a 0x9dc31886a6819b 0x132414687a7035e 0x241c48788e30e3e) (w 0x24fc0cf82a110c6 0x4f60b881950052 0x1bc46b0866d0539 0x5761c586bb0e0e))) (q (q (w 0x253c38f864b0f4e 0x404c09e81250e52 0x6640ca893f1356 0x211441d8821005e) (w 0xc30287850bd2 0x33424680050052 0x11542c1842c827b 0x2a3c54a84c90b52)) (q (w 0x5c417c895310ee 0x18443f9893f030a 0x20240d7415f8052 0x35d44a584c9152a) (w 0x73a0b3c029127e 0x218c44184c91926 0x1324649862082eb 0xa40c28171031e))))) (q (q (q (q (w 0x36543258d6082f3 0x10b424e84c919a2 0x1c7c0bc85830e52 0x654014818502e2) (w 0x2a3c54a85a908aa 0x20ec4108029127e 0x5e630887f30bd2 0x1c7c325815d12a9)) (q (w 0x5e44838729129e 0x123409e815f02ce 0x20ec42287f3019a 0x24fc2f486111042) (w 0x6640ca80030052 0x22066c02f000a 0x10ec49f413d80d6 0x156c627415d8052))) (q (q (w 0x5742c58c430896 0x1d8c3f48c3b0b66 0xa449f840d0c22 0x115c4018c1e82bf) (w 0x20ec0ac83f509c6 0x202c30887f30bd2 0x310a0b3c7c51066 0x18ec0ae88030b16)) (q (w 0x1fa43e9880b02ce 0xa449f840d0c22 0x59e298817a82bb 0x212c37e83e109b5) (w 0x156c63341799352 0x16a0c0c029127e 0x1a3202dc3330d8a 0xc4c37283e10dfa)))) (q (q (q (w 0x16c36f855b0caa 0xaec38c85b50b66 0x21143a4838b1b02 0x258c3d588211076) (w 0x26ac2f4860512d2 0x259c4a580e10e52 0xc014893f1216 0xbc00280cd0332)) (q (w 0x10ec2c785128327 0xccc0f441a3881a 0x137413b85790cde 0x230415088e3051a) (w 0x1c7c32587a70346 0x48c08f819f121e 0x65449f8173024a 0x20840c9802f02e2))) (q (q (w 0x1e1430887e90bd2 0x25bc00280290c0a 0x31c0558600833f 0x18443e9878308b2) (w 0x24fc276860d1022 0x57431340ab8052 0x1c7c49c8e411742 0xa449f826f0c96)) (q (w 0x36020aec60d1022 0x57c0d1c38b0eca 0x5c45a18933121e 0x1ca40ae86050e92) (w 0xbc0c9896f033e 0x6d60018005019a 0xa449f81670155 0x1fcc1fa81590ec6)))))) (q (q (q (q (q (w 0x68c48140ab8c22 0x1d240b88b430156 0x67c394815d0c0a 0x334017819312de) (w 0x1b7a055c003000a 0x240c2ad838b00b6 0x16d42d9815f02f2 0x20843d5893f0156)) (q (w 0x5742f488451076 0x334017819f0e52 0xa40c9896f036a 0xba055c003000a) (w 0x1774081415d834e 0x1fdc501415f82ea 0x94402d840b0ab6 0xe2c6258d81146a))) (q (q (w 0x1384276845502be 0x20ec3d5815907ea 0x18443f985e9108a 0x57e37d86050e92) (w 0x12dc34586fd1ac1 0x16d42d981790ab6 0x6440ca893f02be 0x17a441d88210332)) (q (w 0x25ac325848d0052 0x67c39480ab02ba 0x5c4066857512de 0xc0028193005e) (w 0x28d42a985c28157 0x24fc0c08c5b0f06 0x192c2f488210052 0x9dc33781e8819b)))) (q (q (q (w 0x1c4471828d09ba 0x48408e80cd1182 0x6640c5817102e6 0x16c30287851042) (w 0x20ec42289070716 0x1c7c4aa85e90f56 0x170c2878178819b 0x20840c08c5b146a)) (q (w 0x47632585e91076 0x5ec59b80b3164d 0x474495806b00e2 0xe2c066870f0576) (w 0x341c4a7871f12aa 0x2ac48389530e52 0xc01486110ec6 0x140b881990316))) (q (q (w 0x5ea038c193005e 0x26942d140ab8ec6 0xa449f811502e6 0x11544c182b2819b) (w 0x173c300843b093a 0x6144b38b59126e 0x18443e98071127e 0xbc00180050052)) (q (w 0x32431c88f88243 0x1c3c15d80ab0166 0x4841c5840d019a 0x24fc4b38913126e) (w 0x183440886110fd2 0x22bc2e780030052 0x1c401780050316 0x1bc2055c15d0df6))))) (q (q (q (q (w 0x243c7f38181021a 0x17a4422883b1042 0x25aa066c029127e 0x16240cc80cd023a) (w 0x14017818b0e52 0x57435d800300e2 0x300a066c1010156 0x17f4199855b0aa6)) (q (w 0x312c3258e710de2 0x40406689331206 0x20ec3d5893f0d76 0xbc39480290bd2) (w 0x336055815d000a 0x1484266854f0565 0x5cc2d184e109fa 0xa449f8185022a))) (q (q (w 0xa4c50441018b9e 0x30418d8a030642 0xa440598c530192 0x16c080870f0576) (w 0x35d44b1838b1896 0x20ec3d5893f1216 0x18443f485e9108a 0x22bc39480030052)) (q (w 0x2ac0ae80050316 0x5c40178071019a 0x153c2708c4280b7 0x127422a82b30b3e) (w 0x24fc0c286010876 0x18443f487d30052 0x22bc02d89310b9e 0x1c4002802f0316)))) (q (q (q (w 0x73c5e58a1480b7 0x35d477080ab8992 0x62c45785cf0052 0x2ac44c40cd82e2) (w 0x173c014871f10f2 0x325450a40ab915e 0xa417c8877039e 0x26a444941018b9e)) (q (w 0xacc5e5854f142a 0x40435d88710992 0x17a441d81850156 0x21da055c8af0052) (w 0x1ae46244101827a 0x100c24e84fd1ac2 0x160c325838b0566 0x33444318879197a))) (q (q (w 0x20ec4108185031e 0x173c30287490bd2 0x132427782b2821b 0x1c7c78a8101021a) (w 0x16c03b80cd0156 0x5c401788af0e52 0x6540018029030a 0x1c400281910316)) (q (w 0xbe39180059242 0x240a02dc29707d1 0x10cc249407198c2 0x129c01b89768157) (w 0x1a0c0388931024a 0x16e193805a806f 0x1c6c01b8cd512e1 0x2564002802f129a)))))))) (q (q (q (q (q (q (q (w 0x3360768970806f 0x17646bf80111161 0x82a008c1710b52 0x153c3ea854913ba) (w 0x25ac2538a6d0926 0x8143238405024e 0xbc4b541019ada 0x434253868e821b)) (q (w 0xbc324810111c6 0x1f5462384928203 0x25ac253828d0a2e 0x4046b68a1911c6) (w 0x33ac10a4101805e 0x25dc29d82ad018e 0x4347c189c8821b 0x17a43fc87ab0e36))) (q (q (w 0x14080893f185a 0x406498802f121a 0x47627f87230445 0x25c3dc4121800a) (w 0x78c2b8829f0d5a 0x1bd47788e93059e 0x7421441258cc6 0x4963918125153a)) (q (w 0x49e471806512d5 0x4840028723024a 0x10fa092c0370202 0x16a44b584a714be) (w 0x299c1a78a0e827b 0x2d8435680091d26 0x2a74202841f027a 0x19841fe81711432)))) (q (q (q (w 0x143918125024e 0x24c401b81010242 0xf610f803c8203 0x2cc4b584a70081) (w 0xbc30887d30a76 0x1f4c617853a8083 0x4964b181218c22 0x5dc0638ceb0079)) (q (w 0x18443b189a30a76 0x2434020893f024a 0xbe4988101005e 0x16a42a78d970781) (w 0x13fc2fc8827007b 0xbc08e80368083 0xf421f402f800a 0x237201ec4ff11ba))) (q (q (w 0x243c038853b1a86 0x1692038c6110fa6 0x45408684550022 0x1fe409081770ca6) (w 0x18443e987630bd2 0x404017893f00e2 0x24c400280370e46 0x52c4b8401192b2)) (q (w 0x208410d8760805f 0x3f41fd40378bd2 0x344ac40718a1e 0x354207ec72d001b) (w 0x32d418941019ada 0x9c4ac410d83ca 0x4762ec8d64804f 0x4864a580ed12d1))))) (q (q (q (q (w 0x1dfc01d824b0ef5 0x49605f80c507a6 0x3352093c55711b9 0x2d3c377413d8952) (w 0x210c45a414b883a 0x240c80a8c0c82bb 0x22920afc88310c6 0x21ec42d8dbd181a)) (q (w 0x40642e087c682cf 0x238a0b3c10f02ce 0x7e44714175840e 0x64650088e282f3) (w 0x91a041c26d0105 0x90c471419384da 0x67e0fd88e2832b 0x2020d1c2a511c5))) (q (q (w 0x9b469f408184da 0x6d61368c80834f 0x238a0e1cd1511c5 0x89447141c79b1a) (w 0x73e69388e2839b 0x238a0eacea511c5 0x9b45ee41d98cb6 0x7e61f588e283b7)) (q (w 0x238a00bc26d002d 0x380447141fb944e 0x8061368ad283fb 0x238a102c47711c5) (w 0x3a24471420785ba 0x84e4dc88e28417 0x238a10ac26d0489 0x83c47142179516)))) (q (q (q (w 0x86e15388e2841f 0x238a10ec98111c5 0xdc4471422386e6 0x90e1368bb0844b) (w 0x2fa2122cbf311c5 0x80c471424784da 0x9265d788e28407 0x238a0b7c16f11c5)) (q (w 0x3a74471409d813a 0x94670488e28497 0x2a92129c029127d 0x214c0c142578b52) (w 0x43212cc029030a 0x1384359410d880a 0x2f415d86b90a42 0x24fc29285e7164a))) (q (q (w 0x18443f485e91076 0x1bc12340bd9122 0xa6c255874480df 0x243c48188630c96) (w 0xa343bf425f9216 0x9b60598b8e84d3 0x246a138c14b118d 0x9fe4938c5d19aa)) (q (w 0x94c48e823f1245 0x219211fc6110fa6 0x19da147c27b180a 0x155c0b2429391b2) (w 0x41a0b2c8cf118e 0x247448d81078aae 0x49c48b4297924a 0x49e492891d1246)))))) (q (q (q (q (q (w 0x2b5c1c383850431 0x18143ca8af114c6 0xe1c1b44219858a 0x7cc3bb87350e6e) (w 0x30c32b86bf1bbe 0x17b43d087950196 0x2d0c30285970626 0x2342061c2c501fa)) (q (w 0x20b42988ae50e3e 0x94c5a185970186 0x3f445f82ff15e6 0x2912061c8bd058a) (w 0x1b2445440cb9b1e 0xbd41ad8c3e83e7 0x9fc48e429d8222 0x16c19186ca84ff))) (q (q (w 0x1f0a14fcbd5104a 0x3f449040ab8156 0xa8e00288ca8543 0xa9e38d82a581fa) (w 0x2434153802f1241 0xbc15042a781fa 0x3f430f82a6805f 0x24c40cd8960854f)) (q (w 0x1fe44ac896b12de 0x1bec0cdc5e91042 0x45409682d4855f 0x386415342b381fa) (w 0xbc15cc71f054f 0x22e443742bd921a 0x2bbc2fd42c192d2 0x144a688cb00da)))) (q (q (q (w 0xa430887d301fa 0x3f439282a28593 0x9b2167cadf0547 0x3dac4658d630566) (w 0x24843028795000a 0x3f415e82b9121a 0x25845b3887084db 0x1c9413642b39262)) (q (w 0x1c94164426d854e 0x25ac15382cf1262 0x2582136c2bd04da 0xa84136896b04d2) (w 0xc70c8c2684db 0x18b410c82ff01fa 0xa84136890d0e36 0x233a153c0270433))) (q (q (w 0x1c6c13780030186 0x9b431680fd054e 0x86670c82190df6 0xbe10c802f1219) (w 0x30c4664219804e 0x18b407e8003119e 0x1c9410c802f04da 0x2bb2001ce190432)) (q (w 0xbfc017c96b051a 0x25aa061c5e90f56 0xb142f487ab053e 0x30c36d860d105e) (w 0x3f415086fb0c5a 0x30e486800304da 0xa844b581ad12e1 0x140a061c90d0186))))) (q (q (q (q (w 0x17643cd81690a3e 0x30c38f8026835b 0x9b601380c28433 0x1eac07e81cb1dbd) (w 0x243415082190bd2 0xa84486896d04da 0x18143ca87490186 0x28dc61140038006)) (q (w 0x21642b488e88187 0x72e4cd8dab10da 0x24fc63e806d10d9 0x210414d88af0396) (w 0x17a43d5832b078e 0xa9448682a112de 0x1eac01782a08397 0x3f417f81cb0bd2))) (q (q (w 0x1c6c0e5c02712d6 0x24c2136c9710433 0x21c433584870156 0x32ac2dc85bd0d0e) (w 0x1b6c51f8bc304fa 0xe2c30887d31312 0xc578832312d6 0x2434136838b0396)) (q (w 0x25aa001c9590542 0xa8410c890d03e2 0x7c448640038006 0xe01380028157) (w 0xa086c10d0ab9 0xa8c00141cb8e3e 0x866392800283e3 0x68643881a1115d)))) (q (q (q (w 0x1eac76f806d1519 0x3f47b581f10bd2 0x25ac0e582a1121a 0x3b7a001c0030e4a) (w 0x1eac48680fd051a 0xa8400181cb0bd2 0x8641508f6b12d6 0x72e03d80588007)) (q (w 0xb620f8c71d0005 0x17a43d582ff01fa 0xa1c59741f183e2 0x298c183830b072a) (w 0x1e542f487ab07ca 0x1c8c0f842198c0a 0x1ca400141f18006 0xc01381f08007))) (q (q (w 0xcbc08680f28007 0x18443f486050f2a 0x4365e8891081e7 0x25620f8c00311f1) (w 0x2b7c152426d8132 0x3b4268893e84df 0x2404493891b1376 0x1c6c137427d81fa)) (q (w 0x25ac0e28970853f 0x337c02c41c584fa 0x24344ac81c504fb 0x26220e2c1f1053e) (w 0x232a14fc971151a 0xa8c0138adf038a 0x1c8c13741c595be 0x34450d41c5838a))))))) (q (q (q (q (q (q (w 0x1452a88ca84df 0x14465807b01fa 0x326c0d2400581fa 0x1fbc42085b10236) (w 0x184451787590712 0x22d40d2c5e90f56 0xae638d8004854f 0xa8415c80ab0389)) (q (w 0x3f430f40ab92d6 0x1c8c00287250156 0x286c3024005800a 0x7167c68a1a8157) (w 0x1712002c82b0009 0x4449042b98a1e 0x232c0f8800501fa 0xaf600289308023))) (q (q (w 0x2aa162ce190021 0xa3400881f101be 0xb2650d8d6a8023 0x129c14689fd006d) (w 0x193c3ce833a859f 0x2b2431a8037043e 0xb8c4f384a711ba 0xa342f48bd5104a)) (q (w 0x36ac3268a1a806f 0x87e07e860501be 0x4616280110541 0x3f45cb8a2f006d) (w 0x1fd452c40378006 0x8f216ac4ff1b46 0xb1415082bd094e 0xb5606f82d4847b)))) (q (q (q (w 0x8f415e86db006d 0xb14008893f0542 0xf42008c95912d6 0xde03381b914b2) (w 0x240c48589d110c5 0x4211ec0051226 0x270c38742bd8e4a 0x216c1c4811b1082)) (q (w 0xa8c008411b90d6 0xb16036823c8547 0x1c7c03680fd053d 0xa843098ab7058a) (w 0xaf44b580110546 0x20a41378140853f 0x243c489823d04be 0x19340f882a3000a))) (q (q (w 0x2bfa11ec0fd053e 0x97e4128bd50712 0xb02162cdab0545 0x1c7c3098ab70072) (w 0xa7c10f82a28073 0xe467f421f83e2 0x184c4128bd50fa2 0x8f43a380050022)) (q (w 0x25ac10f893f053e 0xe615e82a1058a 0x87e15e8e190549 0x8f65f680470569) (w 0xfc0b585e312e1 0x97c0db82b5008e 0xc8411e81410e8e 0x444128bd50706))))) (q (q (q (q (w 0xa840f88039054a 0x4615e896b043e 0x4201cc0fd0c3e 0xcdc76f416b804e) (w 0xa9210fc96f1122 0x14159825f9b56 0x87a14fc01104a6 0x243210fc5e90f56)) (q (w 0xa8438f83e31f06 0x3864326823d0642 0x23e4152829f02d6 0x8f607e825f0006) (w 0x1c7c07e821f1219 0x3864326823d0542 0x3f4152825f02d6 0x2a2418e416b92d6))) (q (q (w 0x1c9401c421f81aa 0x1c944fd403982d6 0x1c944ad423d81fa 0xd3c127425f8d3a) (w 0xaa414c88c30252 0x23e40c280fd1b56 0x5ac01c87250006 0x1a405b40118022)) (q (w 0xa9439180108073 0x93e394801082d7 0x5aa14cc71d0021 0x32c461429f80da) (w 0x4de12881368197 0x2dc49b84a91961 0x2cfc05981831b1e 0x1fe40968147061e)))) (q (q (q (w 0x2dac44642518bd2 0x24744ae82a392be 0x1eac3fc885f1212 0x30da152c00501fa) (w 0x25bc49888710952 0x4dc15ec93f0567 0xa7c0f88959000a 0x25bc03380b6826f)) (q (w 0x19ac1998024853f 0x236446d850904ee 0x240c431828b0952 0x3f45cb874f000a) (w 0x18143c285e90f56 0x219c1ea88a4804b 0xac4108815e8583 0x6d2108c00501fa))) (q (q (w 0x25644b780b701b6 0x4de0b5813703e2 0x6d64438de910cd 0x50a158ce1902d5) (w 0x50e07e891d04f6 0x5ac0f88c7319c5 0x24f415c42c5826e 0x26246a0866b0dde)) (q (w 0x12a43d587f91346 0x23f443089950516 0x23b447588f511de 0xe002800301fa) (w 0x12a44618c410cd5 0x24944328a590286 0xc00280fd122e 0x2b9471c41438b12)))))) (q (q (q (q (q (w 0x31e432184e10576 0x24fc2a783ed15e2 0x17d40878aa10582 0x1407e80d11586) (w 0x8444ca87f902e2 0x183441786130fa2 0x71606f81c48423 0x12a471c809b10b1)) (q (w 0x71449f8ab9186e 0x143028211036a 0x25bc0a185890006 0xc63980110e3a) (w 0xac4162816b0b12 0x34744af4003826e 0xc484891d10da 0x4407e82c50e3a))) (q (q (w 0x6946de40038562 0x36ac0b5409b9b7e 0x69615389528287 0x4a4461871d0549) (w 0x7c463980110012 0x17a40a1816b026e 0x15a401241378006 0x12a416440259226)) (q (w 0x308408d84050516 0x155c04d893f01a2 0xb042a785e90f56 0x26e00283cf004a) (w 0x4dc1e78025034a 0xc158816b000a 0x2564150814303e2 0x50455e4003849e)))) (q (q (q (w 0x1eac149402590c6 0xa2c137411b8bd2 0xa012c863004a 0x2192001c24f004e) (w 0x245c48e88850e76 0x24e209bc00501fa 0x69649688a51102 0xe00887230005)) (q (w 0x1fbc5788f8b0ac5 0x37c6d141b58712 0x25741518908838b 0x1b412881370423) (w 0x1eac09688c3000a 0x4da036c5e90ff2 0xc8474641379b56 0x57c11c811a849f))) (q (q (w 0x16940c181b30096 0x158c59f85a90166 0x4b40e2893f1186 0x57e0b580050006) (w 0x1fe403681370422 0x2ae449f85e90f56 0x4b44618003038a 0x1b614c816b03e2)) (q (w 0x7c406f84ff1609 0x716001800502d6 0x249a0dac1b5113d 0x846492891d0dda) (w 0x2bc419080731909 0x71449f88af0422 0x5ac0f885e90ff2 0x3f403682991542))))) (q (q (q (q (w 0x128c0da901a80e7 0x50445381a50ac6 0x142fa80371572 0x2bc42f487f9127e) (w 0x22320a0c0fd1542 0x22ac436819d006e 0xa2c0a0895d1212 0x2a8403982a10ec2)) (q (w 0x3f42f487ab0532 0x714036816b03e2 0xce4190811a806f 0xa9406581b1004a) (w 0x36ac2f487ab0c0a 0x5ac15080370532 0x26c4b7402583e2 0x140400e80b680db))) (q (q (w 0x153c2a4854b09c2 0x1fcc002829f079e 0x31e2039c0df0c22 0x2b045eb83891c06) (w 0x9403989091156 0xdc0b880fd0542 0x5ac0f885e90f56 0x2dc03382b2804b)) (q (w 0x7c40b58005127e 0x1ca44ac896f004a 0x25409b40258022 0x2ae40af8958806f) (w 0x4b446182b1006e 0xc38e82d5127e 0x5ac0f88011004a 0x247413d80fe806f)))) (q (q (q (w 0x17d2039c0fd124a 0x2bc43fc832109a6 0x2a8400289590bd2 0x24fc01b807301fa) (w 0x94001871d05aa 0xe0b581f10022 0x246c493813d10c9 0x1407e8917123a)) (q (w 0xde2f482a4800b 0xc8446c811b10c5 0xdc4618129056a 0x1c740a182b1000a) (w 0x940b580030022 0x184036400583e2 0x2bc419082b512b2 0x1c7400280fd1542))) (q (q (w 0x5ac0f88011004a 0x1ca415082b10006 0x4439480270022 0xd7c001c0110e46) (w 0x1b541308714800b 0x2e142ec879b143a 0x4600181330762 0x654012c2f70011)) (q (w 0x11fc65340378006 0x21445c285d90f36 0x1b600181330762 0x1ce37d80370335) (w 0x1cc1ce801100d9 0x3cf402640118e42 0xe742f487ab1242 0x37dc001896f0e42))))))))) (q (q (q (q (q (q (q (q (w 0x354a008c0030022 0x25bc4b8887d15c2 0x1b62f4883b11f2 0x2e040014073801a) (w 0x460088072812b 0x2b72039cc390005 0x21c43b08b290e06 0x17a441087f9151a)) (q (w 0xb34001409b9242 0x3fe16880028197 0xa08dc3a10005 0x4ec00141298752) (w 0x4ce0998002825b 0xa09bc1390005 0xdd40014135826a 0x4be09780028273))) (q (q (w 0xa095c12b0005 0xdf4001413b86f2 0x5061bf8002827b 0xa0a1c37b0005) (w 0xe04001415f8762 0x5c6002823a82d7 0xb1a0cec0050595 0x3d0c00141a5800a)) (q (w 0x7166cd8002836b 0xa0cac1950005 0x90400141f186de 0x8e61d780028423) (w 0x28ea11dc3ad0005 0x1dcc0014241800a 0x9865df800284a3 0xa137ca790005)))) (q (q (q (w 0x146d842939b9e 0x71e0e380028533 0xa14fce6d0005 0x323400142a39cf2) (w 0xa9e41e8002854b 0xa0eac1d50005 0x141cf42b19cf6 0xad651e80028567)) (q (w 0xa15ccce90005 0x203c00141c98392 0xce01980028583 0xa026c04d0005) (w 0x3cfc00141fb83f6 0xb1e4728002858b 0xa14ac2950005 0x39dc00142018402))) (q (q (w 0xb2e59d80028593 0xa166c9ff0005 0x17fc00142d19502 0xb6658e800285ab) (w 0xa16ecbb30005 0x15400142df9916 0xb8e3be800280ab 0xa10ec21d0005)) (q (w 0x199400142238446 0x23e047800285cb 0xa112c2250005 0x2dfc001425d84ba) (w 0xbae5b4800285cf 0xa176c83f0005 0x344c00142ef9a12 0xbd6670800285e7))))) (q (q (q (q (w 0xa169c2d30005 0x250c00142f999f6 0xc3e6c580028607 0xa18ac4e90005) (w 0x3d74001431b88de 0x5be0b780028647 0xa192cdfd0005 0x3d4001432794fe)) (q (w 0x44e089800281eb 0xa04ec09d0005 0x29f4001432d8a7a 0x49600281248007) (w 0x862170c00505c1 0x10242474005800a 0xab445780710592 0x16a438d89710986))) (q (q (w 0x58c46e843f094e 0x232c498896100b6 0x248447c895912d6 0x1f442f487f90f56) (w 0x3400886db0c26 0x218202dc027006e 0x1c647688fb1786 0x24c2012c0770049)) (q (w 0x58e4b888af1856 0x1cc099871b12b2 0x25dc43988b08433 0x864156c92312b6) (w 0x9403981150266 0x44006805b0e36 0x4e46db4011804e 0x6ec0b2405b9a6a)))) (q (q (q (w 0x232a0b2c93f11f2 0x86649f88f90376 0xdc314819500b6 0x3484004432f8022) (w 0x2774188433189fe 0x39c43908ace8623 0x2562199c92f126e 0x1fe441d8333007a)) (q (w 0x366438d86b90bd2 0x59201ec62912d6 0x4401e87210e36 0x2d1c231403d804a) (w 0x366427f83310db2 0x111c1ac416585e2 0x8ec0ad8a4d03c6 0x2a6412a8c750806))) (q (q (w 0x11345a8800701c6 0x13fc09e8db71b46 0x2e4253804084ab 0x22444ac89311196) (w 0x4540968009134e 0xbc40b280f104aa 0x44314896b11f2 0x86401e8025065e)) (q (w 0x337c1364011804e 0x66c6aa896e804b 0x318c542879f09c2 0x18344178099032a) (w 0xf40998162807b 0x2564171896b055e 0x22012c011004a 0x8e4001403d99be)))))) (q (q (q (q (q (w 0xc8457889208007 0x318c1c18045063a 0x106044896f027a 0x2774034817706d9) (w 0x45412780458c0a 0x2640038a890082 0x9f417189590112 0xb92012c011004a)) (q (w 0xc8a020c34d03ee 0x94078c1c50226 0x25c45341138022 0x1e7c7a3800300d2) (w 0x4ec10e80410012 0x44c13e8041059a 0x219a001c011004a 0x13dc45788791856))) (q (q (w 0xf9c190829b042e 0xcb41c1892115e2 0xb344b58089027a 0x10414f808f04fa) (w 0x112020c5e90f56 0x4b400482170642 0x44c0448041022a 0x440128003011e)) (q (w 0x24da001c02712b2 0x155c4678967136e 0x4649f87a314d6 0x964b7898f11f1) (w 0x17a43d5838305ba 0x1d8414740418286 0x1c32022c28105fa 0x25bc643892704f6)))) (q (q (q (w 0x1eac1c181e30236 0x547ab408f8bd2 0x6408781670bbe 0x77c03483c30162) (w 0x1c7402088f9011e 0x1fa400884f90012 0x13842f486110ff2 0x50c4ac8037150a)) (q (w 0x1060ca800302de 0x1aec2e0832b1625 0x25bc4b888af1242 0x23e001872b11f2) (w 0x2562058c39912bd 0x23e001871d011e 0xa089c1771195 0x4cc047419b8e3a))) (q (q (w 0x42020c041011f 0x256400482f7060a 0x34d40ca86b709c2 0x25ba020c6290082) (w 0x104438e82178692 0xc01b8a8509c2 0x10409c82bb032a 0x8e618887ea843b)) (q (w 0x231c4ab8af71259 0x24fc11c801111ea 0xbdc542805b09c2 0x10409c821d0012) (w 0x2472020c1950c52 0x22fa02dc761008a 0x27741f388ed0f52 0x23c039421d8f6a))))) (q (q (q (q (w 0x874302408f8082 0x45449f82810556 0x5ac69a83830446 0x223210ec6290276) (w 0x2ec0088449053a 0x8ac11c869702b6 0x1c4c20185f10e56 0x13f42d4871d0906)) (q (w 0x3a413085a509c2 0x3d4c0fc804b127e 0x8844b783830012 0x3d2c0e3821302f2) (w 0x3fc55a81e31e9a 0x5bc020808f043a 0x257a008c0270006 0x1c8c00840418126))) (q (q (w 0x337c71240118006 0x24e66f8a28811f 0x23e008808f0005 0x2564572854f0461) (w 0x1a415d896f092e 0x17a43fc83230f3e 0x1c74391860d105e 0x318c0ca8a8509c2)) (q (w 0x80c4ac40bb832a 0x1c8c05d896f1e9a 0x6d41538f308177 0x16a0b7c7230e3a) (w 0x364c1c1871d0252 0x2a8c14f816b0286 0x22405d82811bba 0x23c013862902de)))) (q (q (q (w 0xc7a02dc0110006 0x4e41918a890032 0x23e008805b1e96 0x1fe40b38b7505e5) (w 0x15b445540bb8bd2 0x4ea0b3c8c7123a 0x11405d816f8706 0xa7c0cd897102ce)) (q (w 0xa046ee82fd1546 0x224099839d011e 0x4b40048a89007a 0x44001872300b6) (w 0x4624389fa8007 0x387c4798cd511fd 0x11616c88ae807b 0x253202dc1cf055d))) (q (q (w 0x52c01e896f01ae 0x9c0e7800300b6 0x324038405b92b2 0x129c01140718a76) (w 0x18443e985e90ff2 0x23e38d805a8047 0x1524270845b14b5 0x335453284ad0a9e)) (q (w 0x14ec05980c512e2 0x2534091811f091a 0x2534066896b11f2 0x33626f893e8177) (w 0x23c00188cb0176 0x25347e28cd48177 0xc04780bb12e2 0x8fc2438602811f))))))) (q (q (q (q (q (q (w 0x1c9c0cc81d113f6 0x256402d808f1196 0xc8a047c71d00b7 0x13449f80bb8602) (w 0x18143da832b178e 0x3449088f912de 0x281206bc0031196 0x1e2c05f81eb033a)) (q (w 0x22c566853b17a2 0x254c4a58955190e 0x18143ca87b51256 0x24fa0a5c5e90ff2) (w 0x29942a785570722 0xcac026819512e2 0x52c4b786050f6a 0x232c395892111f2))) (q (q (w 0x16c001808f01ae 0x16c3918959039e 0x16e049804d804e 0xaf2047c55701cd) (w 0x27ec05b80390602 0x224001896f0072 0xb8c4ac805b009a 0x121c04d4039809a)) (q (w 0x22438d896b12e2 0x46044801080b7 0xe4008872300b5 0x3052008c959009a) (w 0x25ac38d85e90ff2 0x1c8c01c80110006 0x386401389590072 0x4618d82988007)))) (q (q (q (w 0x1cb4394871f00d9 0x13f42d140398006 0x1734081404d8b92 0x16e001804d09fe) (w 0x2dec69781dd041d 0x1cb402585a50b9e 0x1ac205bc16b05f2 0x1c7c00140d795aa)) (q (w 0x40e396800281cf 0x38520a5c1f101ad 0xc00c853b003a 0x32b20b3c32311f2) (w 0x6ec49f41798ec6 0x232c0b380cc8337 0x17a43d5898e819b 0x4f41c188f90e5a))) (q (q (w 0x336066896f0006 0x3d32089c7630225 0x18420b3c2270442 0x334089c1150226) (w 0x35e06b813a819b 0x15d20cec1151859 0x120423341c78266 0x12520f5c1950296)) (q (w 0x1e8c3f387d1132e 0x11ec4fb86210a9e 0x2dc004846700d2 0x138422a81eb027a) (w 0x173c19282c90e3e 0x94c0c28003009a 0x73c08185750c52 0xc8a026c0cd0072))))) (q (q (q (q (w 0x2b842fb40b780d2 0x1e544658da70576 0xa4081804d0c0a 0x18a406688f904a6) (w 0x3242c040398072 0xe408a88cb009b 0xe6066825311f2 0x25344988a4312c1)) (q (w 0xc3928038819b 0x1c9400140399c32 0x245c67e88648207 0x2d3454741eb923e) (w 0xe466f861c83f3 0xaec10b84108407 0x1c7c542879f09c2 0x16c00181950646))) (q (q (w 0xae4618405b8072 0xc7421581f7088e 0x87c06c8577029e 0x2bc419083371122) (w 0x25bc09e83831242 0xc01482db00b6 0xb0202dc0390112 0x654073832318c6)) (q (w 0x80c02d86290072 0x31340258c62829f 0x16c0a782cb041f 0xc6202dc0390406) (w 0x2ea0a7caf10642 0x2f340a540bb80b6 0xe405d81b505be 0x22ba05dc0e70c52)))) (q (q (q (w 0x53c0fb82b9097a 0xe0c4a680891242 0x25c401586c08297 0x24ec29b80ef094a) (w 0x3342758173018e 0x18443f987e904a6 0x52c066c94d1262 0x52e31482d312d6)) (q (w 0xc8c1298a89029d 0x50c1c1814b1876 0x18443b1894d0006 0x52e01c80891242) (w 0x24ea0a7cbe510d1 0x30ec06641f78956 0x18443b1894d04a6 0x2ec0a588ca819b))) (q (q (w 0x52e101805b01ce 0xaec0048069029d 0x183441781f70296 0x39c05d82d31262) (w 0x25ac1018629032a 0x235a05dc05b0072 0xcdc448821f01b2 0xe0c09e414b8642)) (q (w 0xa40a58af10427 0x224165892112de 0x68c26a829e8297 0x3d345448008842f) (w 0x7dc0a7821709ee 0x52c0b582bb1262 0xb2c306882f01ce 0x25ac101805b0176)))))) (q (q (q (q (q (w 0x1ca400187250072 0x2cc18f405b8006 0xc8c54481c70c36 0x16c09c81150112) (w 0xe205dc0391196 0x16c09c81950416 0xe466f83228297 0xc8c544831e829f)) (q (w 0x53c066861b0166 0xc46580bb0296 0x25ac02d8139022a 0x2205dc0e70072) (w 0xe407380bb0582 0xc39481950c52 0x232c4f6861a8177 0x18143da83e50642))) (q (q (w 0x2ec02d811502de 0x33601c80891242 0x240348a2b031d 0x554094823b03c6) (w 0x4bc0c280390112 0x62c457813b00b6 0x22449080cd1196 0x16a066c0390176)) (q (w 0x3ba09cc8cb033a 0x94c0e38b8711aa 0xaec0e788cb0272 0xc306882f019a) (w 0x16c08a80390112 0x2f3406b400381ce 0xe40738003036a 0x22001c0bb0c52)))) (q (q (q (w 0x40c0014039825a 0x32422540039c32 0x2a7c6dd8a6b09d6 0x16e30887e9127e) (w 0x35b40018d510645 0xa6c05b88708177 0x24844b7832b07c6 0x25ac0a188f90706)) (q (w 0xc8a066c16b01fa 0x35e6b680030492 0x1002073c0f711e9 0x3242cb40f78032) (w 0x23e449088cb028a 0x2dc07b893f0432 0x65407e80bb0012 0x2de06682bb0006))) (q (q (w 0x92c17c805503c5 0x9202ac0b70006 0x2dc02a813d0706 0x22ca012c6050f6a) (w 0xbe40f189210476 0x9402a80b7027a 0x1540ef82d680ab 0x92c1374055819a)) (q (w 0x745a0884c81ef 0x73c0d1802d031e 0x78c0e181cd02ce 0xa407b85750476) (w 0x3fc09e8025030a 0xc06680b700aa 0x1bb2016c72b004b 0x249c451891d0ff2))))) (q (q (q (q (w 0x15665689850eb6 0xc191820518c5 0x35c05bcd6d032a 0x25c45a68ca8819b) (w 0x321c3d68a6f129a 0x23e44b780f79242 0x50c1c180cd0252 0x1c740ec81e3005a)) (q (w 0x71400180251ada 0x33655480f6805b 0x23e4aa808f12bd 0x253207bc71d0049) (w 0x32452b88311e6e 0x25c435d88cb11f2 0x81449f896f0576 0xc6b680b70646))) (q (q (w 0xb606b80f7005a 0x940168729004d 0x1cac02a402d80e6 0x27447c871d0e52) (w 0x24fc0a183831196 0x27600e8a9680ab 0xc8c04e805512dd 0x65401280031b6e)) (q (w 0x275202ac02d006e 0x1974349869500ba 0x13ec191820700d2 0xc09482fb0d66) (w 0xc8a05bc195038a 0x7c05b81e3013a 0x50c0e280250006 0x7e0ca846b005a)))) (q (q (q (w 0x23e44b78bab12b1 0x1a5a05bcabb1242 0x10a41fe8b5f136a 0x197c5518a97013a) (w 0x2dc09481e3033e 0xe0c02a801f127e 0x1c74394872b0286 0xdc0e280250006)) (q (w 0x2404e81fa803f 0xde0ca800303e2 0x1ca401b8027003d 0x321a00fc025005a) (w 0x79449088f914ba 0x25bc11d8f4d0aea 0xe0c0f18ab50576 0x86c09e82f902d6))) (q (q (w 0xc012872b003e 0x25343f88dfa803f 0x23e43d4875d12e2 0x2482012c8af1196) (w 0x204c465818b173a 0x1c7c1ce402d915e 0x156089801e806f 0x232c08a804d04a5)) (q (w 0x7e02a801f11f2 0x36cc11687691ba9 0xc00f8d6d0bd6 0x276176800880ab) (w 0x15600f805505c5 0xcf417780210011 0x7140ca8d6d0c82 0x86001801f0bd6)))))))) (q (q (q (q (q (q (w 0x8946ee81d50a4d 0x1542f580211e9a 0x7c1718003003e 0x861c186a4803f) (w 0x38a02ac0bb00e5 0x23e205bccef10ba 0x3df2018c8cb0062 0x5dc4a68ab30046)) (q (w 0x9c430887631262 0xc2011c01f0e36 0xad402a40318576 0x2dc012893e81af) (w 0x1c6c6b6803901ae 0x15408a8003003e 0x1bbc0768682804b 0x1c9455d897112b2))) (q (q (w 0x232c3d4893f022a 0x45447c86110ec6 0x1540128039056a 0x8f2012c01f0e36) (w 0x50201cc01f090e 0x1e540f282b90062 0xe72018c2530c0a 0xc402ac7250e4e)) (q (w 0x35b412280391b42 0x2ec08080250052 0x152018c003003e 0x4040128031056a) (w 0x1c2012c003003e 0x50c46583830e4e 0xf2018c93f0d5a 0x232c4ac861102f2)))) (q (q (q (w 0xe40188a848073 0x10940348427127e 0x78c0fe80870646 0x1c9438d81c5032a) (w 0xc60018025003e 0x2d0463a8a2d0915 0x198c0e686a90df2 0xae433d81fd010e)) (q (w 0x12c09e871b0476 0x1c9427b808d007e 0xc0b580091ea6 0x100c3568c1a807b) (w 0x31d4001839b0a8e 0x106c65d840280ab 0x28b424580550c7a 0x23c43c940558006))) (q (q (w 0x18fc37a81111196 0x23e42148bad006a 0xaec72e8ae707fa 0x79402a80e90046) (w 0x34bc0ee82671e9a 0x23401e81d30786 0x3d4c27b804b007e 0x1c9c392871b0012)) (q (w 0xc409e816b003e 0x302a011c0250006 0x5d400e8f4d010e 0x7c018813d0046) (w 0xe449f40238006 0xd6478853a8063 0x1c9401381130045 0xc8c17c4023803e))))) (q (q (q (q (w 0x840fd40398046 0x125c038893e8043 0x7461a81910de6 0xe0c01c802100d2) (w 0xc0ef872703f6 0x86012801f0046 0xc410386f314c1 0xbdc38d87250266)) (q (w 0xc00f80211982 0x114422184528063 0x122c2018661083e 0x166c034808d00ba) (w 0xc409f84fd0b3a 0x3304003817505ee 0x19ec15287250042 0x7c38d802303c2))) (q (q (w 0xd4a010c003004a 0x8401681890252 0x1c9c01180ff0d9e 0x1c8c00f80250e4a) (w 0xbd45564021803e 0x17ac07882cb1ada 0x8e0108003003e 0x2400e82f51361)) (q (w 0x17ac00f8023008e 0xe70c80030042 0x1d0c18381510b2d 0xf5c5e0401f8c1a) (w 0x15041de891b1146 0xc1c1815f006e 0x155c06481528043 0x8e49f892511da)))) (q (q (q (w 0x23340ab8c291a1d 0xe0c1de8a06804b 0xb5c0a1402d8466 0xe72016c02d0063) (w 0x47438f82151f4e 0xb601681850052 0xc01680210061 0x1c7c4fd402181fa)) (q (w 0x55c4f88a7b0a82 0x1934309876d14a2 0x8cc07e80210006 0xb607e806c8043) (w 0x4940bb40218042 0x84c1de40318a76 0x8407e80031242 0x1a6c38f80c28043))) (q (q (w 0x7bc325830d03da 0x22fc48f89250192 0x18343a185e91076 0x9a407040378006) (w 0xe647c80030332 0xdc01c82691191 0x9447c82530006 0x23e43068743004b)) (q (w 0x3f4001802104a6 0x277c4b04021805a 0xa343098a510466 0x20941c1813d0006) (w 0x25ac47c80030542 0x8601080fd0152 0xc2016c15f0359 0xc4b086110ec6)))))) (q (q (q (w 0x432018c8cb11f2 0x321c37386e9087a 0xde19587ab1076 0x2b8201cc88f00f9) (w 0x7bc185872b0e46 0x1d0c12988f90192 0xe201ec0030c1a 0xc4010803d0e56)) (q (w 0x8cc17c40219196 0xf40f7876c807b 0x23e4001872b0072 0x248201ec0210062) (w 0xe40f78d0f07c2 0xc306874304a6 0x23e401e872b1196 0x46c09e403d8062))) (q (q (w 0x1b201fc1e103b6 0xc4010803f0152 0x92010c003007a 0x1d0c01087210e36) (w 0x94c47c803d0c1a 0xda010c0030062 0x67401040258d76 0x6a44b540319196)) (w 0xf639080378006 0xf201fc16104ed 0x1ec8cb0e3a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,46),(2,2535583470432526721493883951562784),(6,1835201),(8,8265006123571911639073),(9,571994494771501847447356047391),(11,126455045496879),(15,69519064483546403141206063),(16,1035927980457803891),(17,69955653855569445169972610647514939423),(18,68457777383739874170255079535959932960),(19,1835041),(20,1761313),(21,36574249258400280969076767),(22,76472638728387871808634995),(23,792356587398761429513231786016),(24,1035927980457484320),(25,123707675893917),(26,7896026205551488925727),(27,131954280497183),(28,8892366577006019395617),(30,16979836960),(31,91276297705358455870849047),(32,9298167925029731041341),(33,571994494771501884832362676289),(34,106114281848860),(38,47832447049754),(39,8117481711128026448011),(41,13577920662914648899632),(43,594278926635908749966892212288),(44,14698537094),(45,5030592244737567310704912154279967),(47,10671579281),(49,7626810007714493832351594782195768),(50,508942495175147551),(55,72543186845032344875032608),(57,100066967896179),(59,14698537099),(60,981902929555538035),(63,8486511185785705512993),(64,62871780463806830141816879),(65,927820697337643055),(66,3221610538),(68,1581239),(69,123323420671536547729367072),(71,41875225666755406264108767571530219551),(72,8539508527287539113596986302324758),(73,1117019166459158711),(74,120409476645021),(75,1080987069696835665),(76,9150666050926625734753),(77,7084198311377870004256),(78,12282052722),(82,6937198172229634782358807857717270),(83,8080367521303252688919),(84,136902083854369),(85,6752183906659150979104),(86,1042382087327481035551121268767),(87,13872514559911175979096),(88,9298167872247065714717),(90,127008090284239),(94,7895891077219152756791),(101,12282405043),(102,5111707020011544643286542301192224),(114,8523409192380924551282),(115,6288161063098433647891450694090783),(119,41210733380680143680404701278867021850),(121,8522940745993075220505),(122,767569371211017170000720175135),(124,100948663637102303665315858),(125,105563317993505),(126,193),(131,299616249887948637348582506528),(133,527426234951974958342899630214),(134,309518863618569940569451634728),(135,76169927396920719559032864),(139,63145794036039231885188840001720819769),(144,5111736738432681950130636503375898),(147,614090803299794686204520693792),(148,12685058205),(149,10671595675),(150,14698111115),(151,10537361547),(152,63145956896956129301547624541071269953),(153,14698127515),(154,10671579275),(155,14698143899),(158,12617859226),(161,12617924762),(164,114852565094406978030247963),(166,1040455773435060407),(169,69955653855569445169670854628402978838),(172,50583642456090),(174,931005868699490840600908587036),(177,9298086840442343399456),(178,9298276030116714438770),(181,11946770586),(182,9298276029016866521177),(184,163830185680906),(187,157232310509594),(189,157232243359766),(190,864776900563828769),(191,968375087236636827),(192,4464621016031213133857),(195,864778000343957537),(196,1008911880251703329),(199,864778000075456545),(201,94569476735023),(205,117651435421727),(206,10402136095),(208,85771571175457),(210,1378131176279400466),(211,8523413684433464639535),(213,1008911880117485601),(215,557135886064202096774431907871),(221,47832447057951),(223,9298276019114752237646),(224,1116998272919207993),(228,869295894964707473),(229,14698537119),(232,8486511185786645037089),(237,11544125487),(244,31131758528153741401669642),(245,827013467078185193479372202048),(249,8043483056850111832097),(250,6126015639875505131857889691000838),(252,9297861637919510028314),(256,97866870767663),(262,1540279456911474758),(263,986405979963998323),(264,11611234443),(266,8080637769174517440559),(276,8892312533805926981663),(278,9150666051479267647654),(279,5756032738067560767504),(282,8892258490609593229343),(283,299616249703458678612812840966),(288,86322065752154),(289,8855085709465080946720),(291,8855085709464812511264),(296,10671579270),(297,704545),(299,995357646566129743),(300,819742553691848737),(301,1085484072322023622),(302,100615649935474),(303,9187559518181646008353),(305,83567246057503),(306,9298167925029865488417),(309,100059920670745),(313,11142342363015744405542),(314,166029477404714),(315,166029477404710),(316,166029410254886),(318,14698537143),(319,623994323614131779302869958688),(322,105563317084191),(324,557107777653434323411017146399),(328,2080587798),(329,120409141100703),(330,118208171581593),(331,41210611668883499845170837058562293792),(335,100617327837352),(336,64),(337,824252201572737178),(340,1008911880117420065),(342,623994323614014658219398660122),(344,824258249020907659),(345,4575067278447493840924),(346,10537361542),(347,9150593953745940783137),(348,12684951709),(350,9150548944139557019680),(353,1842007985212497967),(354,9298023803246062305434),(355,103364831731869),(356,120960977551517),(359,34155917976796909860675616),(360,120960977551519),(362,120409141018783),(363,100067639189619),(366,106114818744474),(368,4206132396423546994706),(369,1499250),(370,136901547188390),(371,100617461899414),(373,120409141166239),(385,139098959634589),(388,129664783923621707680833562),(390,1396146124410372118),(391,120408470012063),(393,66527433523256),(394,120409141010571),(402,123709756686493),(403,123705729720470),(415,9298023790048297885727),(416,8855446067260836151329),(421,8043645193034236928064),(432,74962256289190363632361504),(456,14497276042),(462,1008911880251736097),(478,614090802119094909275252056096),(479,995415378376646854),(483,544971292731113504),(484,3210026233040965206047),(494,614090802119094952709451423792),(497,35738154893360),(499,1441187618913386528),(505,123158187483167),(520,63779392602162),(539,36271058496239748420042776),(541,56630687948874),(543,12987016787981905813536),(546,128107534688406),(549,47834259308566),(551,12765664863547799822362),(560,5030631855191235327246594361122848),(564,981899081869263046),(574,436884901674221593),(580,1558296054712647754),(584,183623811194954),(586,183623744045126),(627,1117015867454496920),(632,1585320401323032608),(637,118211795902578),(639,120410953375858),(641,117661972979827),(642,292760367212527647),(651,15975173128199684227103),(662,73752592536779443454320793),(667,1558295504352788506),(669,2147737622),(671,871585955296764236878052032544),(673,562985690770702365),(689,53332488683552),(691,279803768576604373966018437152),(704,30238650351638),(713,871582331471090706600543387680),(715,30790016974870),(735,166037463367727),(739,37480242601796606584487964),(756,413),(758,66528238829624),(762,7140032177226189398194071995605024),(769,8265069192108837552161),(770,432),(774,420),(776,428),(783,123158188507169),(799,1080990919330308294),(806,1080969473349263407),(808,8265069192107898028065),(825,4132561606655254822952),(828,9298275989428407640121),(830,12987052816778924843040),(831,76171219011314642461261996),(844,9150449851753615007760),(864,20771520163811004558456401839370944518),(872,1135043461982617715),(873,1135043461982355571),(887,53332488618016),(888,544999334170386520),(900,563013732679770189),(902,563016481593065532),(921,100615985488010),(926,222652312666118),(929,3449143),(933,123709286916303),(936,225324734113190033643867955206),(944,35738154827808),(945,3514655),(954,3186983),(956,3186987),(960,31133049948876931300982831),(962,3547439),(963,3186995),(970,3547447),(986,3547457),(1001,3514703),(1006,85772108046369),(1007,3318099),(1012,3514711),(1014,74962256293718160435232903),(1017,3514715),(1023,66196436765371994835517471),(1041,8043748803866770071667),(1042,508942496047685664),(1045,1695903),(1047,3449203),(1060,8043645194137707954209),(1066,4243215057748501389391),(1067,8523382168580378509426),(1071,7140032177226632345236223594078240),(1081,4612122903327518466074),(1082,85766269313055),(1101,864735114222420015),(1102,1008920128266493985),(1110,1974396),(1121,824246153520562329),(1131,69521278376644494559854707),(1132,292764765259038737),(1134,508960090113040416),(1178,65894353303266140340469810),(1182,12987052816778052313120),(1202,292766964819165209),(1209,544997684231667760),(1212,83566574952471),(1215,29319845736440270149992480),(1221,3357699280767577350162),(1231,9150593986187708997784),(1233,53331616178208),(1247,8265123235304366096417),(1248,11806425149670160793647),(1251,9150666051479267770566),(1259,8892299034010014236811),(1266,8855419025868775497821),(1269,9150593986731289845789),(1276,1040440377856114857),(1278,36574175444396339576037408),(1282,11437526296992653131814),(1289,871582331249567630537861496864),(1293,130872972157190267312922656),(1300,1117019166458962054),(1303,3514721),(1304,2892097),(1307,113643491678320666228826199),(1313,103367400792108542871592982),(1319,9298086840439994327101),(1322,13892837510),(1329,35737886392352),(1335,3416445),(1336,9150593972441799458873),(1337,96718677764131256539545629),(1346,986403780940742794),(1351,517964540790104090),(1354,12765664862997775466522),(1357,792356585258722879859044245536),(1364,138548934615101),(1365,9150404799263056519191),(1367,116560246309013),(1372,1117015867252736089),(1373,1135030266030686301),(1382,11806479223652350337056),(1388,13872496542212319518776),(1392,136352327213111),(1394,13651153631026661179442),(1400,35738154893344),(1409,12987070831177367224352),(1413,986406529451376754),(1421,968389382498336903),(1423,1116998273120706712),(1424,1400966),(1433,8043645186436696907807),(1436,1237130),(1438,563016481593196636),(1441,27918860446),(1449,105563585519647),(1454,27506161805062804009533446),(1457,96718529974000387191210001),(1463,1288055334098952214),(1468,1040449725517127830),(1476,100616656593031),(1481,118761685926023),(1483,28724166703),(1484,9298239982621621100591),(1485,8855365002462174257199),(1489,100617193595030),(1491,139101106733120),(1492,277330306866150151540777033775),(1502,63140865400600210088290008187105935388),(1511,292759816450072593),(1513,26297235985448724523532298),(1514,508942495779250208),(1520,56826155070416369027842187),(1522,7505115550092362133623752429551632),(1523,104577839343829602439716895),(1525,8264789916149141086255),(1526,1013410532143874201),(1528,279803768724178326555694850080),(1533,225331384385924658206408327174),(1548,1666456668710273139),(1554,9150593972440189042721),(1556,9150666030035837517881),(1558,2147737626),(1563,544988887064903712),(1565,1288079527045750803),(1566,9298140911124588765262),(1568,7084234337974791905344),(1570,118207768879242),(1574,986405979695562867),(1579,355810211233259542),(1582,8855365002463449587776),(1585,8080637787865074450547),(1601,517963990832963606),(1603,11806461178467179749408),(1608,1044962122311327951),(1611,8195034411023809409839277353066528),(1614,8265073695708465381409),(1615,1695889),(1617,8043645190834743615543),(1634,1040455772629557383),(1638,8265123215508592926751),(1642,563003285842821152),(1644,1499200),(1647,13893034119),(1649,10671497350),(1650,299610809242050439560963653672),(1655,8523377664983972364403),(1656,1747432393037717551),(1657,1824007878944710662),(1658,123709890822301),(1660,1819489987075645487),(1666,916151799441142539984130727986),(1671,11437373169657520111647),(1686,9298023808193931870364),(1704,15503999111),(1709,1974336),(1710,981902930159935638),(1715,8486511180284925698087),(1718,1859699),(1721,12617969311018801094687),(1724,12618090910408166268950),(1729,12765556771658379026443),(1730,1504264404458922058),(1743,986406527370879090),(1744,8523413693231168536710),(1749,1302673),(1755,8080642291464701821042),(1760,130873304347249111032258592),(1773,5111736710019457214804648511569964),(1780,4464404825654161514513),(1781,67706930267882242980970543),(1783,130872971774374953070362647),(1791,1013430876934242385),(1803,87971601760390),(1812,9298167905236373741599),(1826,2039872),(1839,846818694760842776950768074774),(1862,12349530247),(1869,968375087236694151),(1941,309514329703889416103032922159),(1942,9150404801458388541468),(1984,15089999668772650590265),(2016,131945757810735),(2021,9298275974031285362743),(2024,138553095626845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573637 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x14ec1508fc1007d 0x11e00186050f0a 0xfc143802512dd 0xc29d85e90c5a) (w 0x25c46ad86050f0a 0xc402387230d02 0x35e2012c8cb007a 0xb0a018c95502da)) (q (w 0x18143da8505159a 0x9601288f8807b 0xfe1a681ff05c9 0x11e3028def18ad) (w 0x11a02acacd0ea1 0x9202ec931051a 0x9402e806999b2 0x176465896b0006))) (q (q (w 0x1dd40fa406d8e46 0xa1c67c8cf10e7a 0xf6c795870c80e3 0x28bc49e8ba90dce) (w 0x2b342f4883b0c22 0x1f635d86050f6a 0x3c043c17104f1 0x33c403887790002)) (q (w 0x25ba000c283013e 0x22b402e400f80da 0x2345668000811b 0x11c3da8785001e) (w 0xbfc3028c57185a 0x1a401280030c5a 0x28405184108003 0x60008930801f)))) (q (q (q (w 0xfe428586731679 0x1e1c0d28ae509e6 0xa1c67c8cf10fbe 0x1ed456685170506) (w 0x7a43bc8086808f 0x1e1428b828319e2 0x14c431786e4810f 0x9e40d28ae50d42)) (q (w 0x48c01d8787008e 0x5dc28b808719e2 0x20ec3c286110ec6 0x2b34306882f0bd2) (w 0x14ec00786050f6a 0x2344b789610d76 0xc036800100d2 0x174340802505fe))) (q (q (w 0x1d847c08a628003 0x1844517808b00fa 0x600088ca801f 0x22bc004812f0279) (w 0xb940f282730466 0x209453983210706 0x25c44b5800317aa 0x18143c287b519be)) (q (w 0x438d80690e46 0x194001403b804a 0x25f2023c06912d6 0x1764ae89531606) (w 0x1412032c08f12f9 0x304063817700e2 0x1e1430887630a76 0x1a630287b5159a))))) (q (q (q (q (w 0x1b649280af124d 0xcdc44c80d919dd 0x20ec37283130d76 0x1c605a854f0bd2) (w 0x1b4038872900b9 0x534648854f0c92 0x35b438e8089016a 0x17a441d8611145e)) (q (w 0x164394829680db 0x18b424680891232 0x1c60368d6d198a 0x24fa032c065128d) (w 0x25bc394806500d2 0xc036807100b2 0x331438e862d05fe 0x11c01d80251ada))) (q (q (w 0x1ca404940598002 0x4012804700b2 0x3132000c8cb0076 0x24746c2802588aa) (w 0xb201dc1150052 0xec0bd402d8266 0x1f4c3b189171246 0x5240bd403b8c22)) (q (w 0x38a4457818d12ba 0xa4011891c808f 0x94c5f38ccc8047 0xa0419081c880b3) (w 0xaec042859717ca 0x45402282dd0466 0x18443b180c902f6 0x1c84129860d105e)))) (q (q (q (w 0x2f4a022c197028e 0x30ec09185530e12 0x252472f86bb0522 0x1144ad895d125a) (w 0x8c390803100b2 0x1d8c47c80c900b6 0x183430887f30fd2 0x2f4a011c02904a6)) (q (w 0x48c4c5844b0942 0x5ec2a984eb1876 0x249449181531236 0x18443b180c9122e) (w 0x12844c540318c1a 0x112c6c1855317a6 0x24e42758c831876 0x1d8c4aa897712fa))) (q (q (w 0xe72022c6110fe6 0xa40c2871f005a 0x3d41f1402d8002 0x16e1ec872e80b3) (w 0x79c042824d0565 0x343c14689c1057e 0x1c7c538895b01ce 0x6641ec88f90df6)) (q (w 0x18143ca87b50316 0x162032c05b04a6 0x253c4a9828d0656 0x18143ca82530006) (w 0x12442d48dfe80b3 0x10cc20786c10912 0x1642758c3b0896 0x1d8c0c2817b022a)))))) (q (q (q (q (q (w 0x153c30887f30fa6 0x94c064860d0122 0x318c108821480d3 0x11a036c133012a) (w 0x2484390806d0e5a 0x23e406480291c8a 0x17a442286110ec6 0x11e001800104a6)) (q (w 0x3914018872d0045 0x94c47c8029008e 0x1ca011c0030002 0x4cc018c0850466) (w 0x97c1468725073a 0xc000802307b2 0x318c0288072808f 0x4cc02d85cf0592))) (q (q (w 0xa40168047115e 0x4011818b07b2 0x41ec80a8808f 0x114034893080a3) (w 0x11c02880650e3e 0x23e406480030046 0x8e316800104a6 0x4345de40479ab6)) (q (w 0x343c2a9855b03ce 0xadc53880ad00c6 0x18b401482650e46 0x23e40c581990d02) (w 0x211439483d904a6 0x17a430687951076 0xf642c4802d0c0a 0xc0118001008e)))) (q (q (q (w 0x3e4239848880a3 0x16e2078bd317f6 0x16c2a98729056d 0x47c091844b0e46) (w 0x13ac64187d30fe6 0x14411486110b02 0x8c02383d9046a 0x412988f90192)) (q (w 0x11e02688f88047 0x8408a800104a6 0x4cc45740238046 0x14cc12b85a4809b) (w 0x31746c2889b08aa 0xec1ce891d0266 0x18443e98923122e 0xc24626403b84a6))) (q (q (w 0xa416282bb15ca 0x183441786110112 0x306418f405184a6 0x4b400482090fda) (w 0x5ec05982e700a2 0x1c9449286bb0292 0x18443b18187115e 0x183441785e9108a)) (q (w 0x4044802d124e 0x10144fc82b880a3 0x115415d84950286 0x249427082c915ca) (w 0x1c9409983250b9e 0x1f4c417803b00a2 0x245c49386110c1a 0x22401680030002))))) (q (q (q (q (w 0x2241f9403b8046 0x18846b6863e80a3 0x12542488405093a 0x5aa032c455030a) (w 0x21420882330576 0x1f4c0328b9b037e 0x173c27082c90c22 0x1444578725064a)) (q (w 0xb401d818b009a 0xc01180890002 0xee66c8022805b 0x2a2026c34f05c9) (w 0x19600080230112 0x2b62034c8750001 0x14dc5ae83210aa6 0x5cc06381e5063a))) (q (q (w 0x30ec0c082770166 0x25f45cc804509d6 0x1fcc3b1895512ee 0x1e142f4883b0c22) (w 0x11612980890c0a 0xaec6d086231a09 0xa4151816b1712 0xaec682406d84a6)) (q (w 0x3543f6831f0c46 0x8cc0f2806d0482 0x254c146808504ee 0x20bc3028785129e) (w 0x1222036c2530c1a 0x103c02d86c10a1e 0x1f4c641844b0866 0x16e27586110fe6)))) (q (q (q (w 0x16cc203828901f1 0x31c29b81590d82 0x30ec6c1805b02e6 0x98c022806d09d6) (w 0x1fcc3e987630c5a 0x1a438f82530c22 0xb401d805100ca 0xee00080230006)) (q (w 0xaec311822d0631 0x13ac49a869f03ca 0x2e6c49581bf04ee 0x18143c280290076) (w 0x1c7c129860d105e 0xb4028808900ca 0xb600080230006 0x4016872900a1))) (q (q (w 0x9421d402d8046 0x7441ce86030266 0x9604482530052 0x4011808916a5) (w 0x147c0278c628077 0xc942e78c4d0a06 0x614012803b0266 0xb401180010052)) (q (w 0x13400b8110804b 0x3094059854f069e 0x26fc0158a4310aa 0x6140e886030312) (w 0x94c30887e90112 0x247c0158924802f 0x2940b980ee8077 0x13612986110fd2))))))) (q (q (q (q (q (q (w 0x5cc06386c10a6d 0xac4b1805b0302 0x360c01d8045009a 0x1c944a684eb1876) (w 0x18443f987630e3e 0x940448253002e 0xc0008023005a 0x24dc09889388057)) (q (w 0x24bc392871f037e 0x5c01589171266 0x17a4410883b108a 0x2240008253004a) (w 0xae001802d0046 0x226c24e81af002d 0x8d420680250452 0x224016802b0072))) (q (q (w 0x412980030046 0x8e1f98000802f 0x271a012cb530001 0x140c1ff8009084a) (w 0x9439283251ada 0x5c03b80010052 0x9f401040238046 0x5c01180250266)) (q (w 0x9601380008047 0x8e011802b8e5a 0x13ac08c85b702b1 0x94c424833f115e) (w 0xb6000871f0046 0x246c02c806b0481 0x35440d340399666 0x13ac22584051ada)))) (q (q (q (w 0x23e406480030072 0x5c392802304a6 0xe6012802d0002 0x1d2c0c7810b0a59) (w 0x33d4059854f0992 0x1064225820d035e 0x1fa400b8185080a 0x412984eb0c22)) (q (w 0x14ac09481688077 0xec67a86d10da6 0x1c9438f81850832 0x11a201dc001002e) (w 0x1164e383fd0982 0x253402282b50075 0xb439280231ada 0xe400b8cdf004a))) (q (q (w 0x11c42e3402b8056 0x2a54219860b0a1e 0x35cc08a844b089e 0x1fa447c80210192) (w 0x13ac01586110fe6 0x2016c00104a6 0x227464e40398152 0x26fc00b86fb005a)) (q (w 0x41ce81470046 0x1bc408b891c805b 0x99403186bb146e 0xe4612864b005a) (w 0x20ec41081d10682 0xac01485e9108a 0x1602016c00104a6 0x23e401080c9022a))))) (q (q (q (q (w 0xe600082530056 0x126a01dc3bf0c41 0x320c0b98a9508aa 0x6bc202803b0a9e) (w 0x18443f981850992 0x10140d7403b84a6 0x1934029849d0102 0xe466f894d0076)) (q (w 0x208400b802d0e4a 0x94c001802b0bd2 0x11a00bc0230002 0x8408a82530112) (w 0x401580170112 0x439480248003 0x6404140019196 0xd2c21f40178306))) (q (q (w 0xc0a00cc917123a 0x8cc04240218366 0x9632680308047 0xe0c011c0230279) (w 0x6600c89228057 0x64a016cce30001 0x80403982d703c2 0x4033802c8063)) (q (w 0x9600180250073 0xae146802b1049 0x2094527843f0081 0x9fc30882ad145e) (w 0x45409b812b1576 0x400180250077 0x3f0450d40258e36 0x15c491404181be)))) (q (q (q (w 0x10630280df0082 0x248c493809b1239 0x50c108829e808b 0x1141f38383027a) (w 0x18143da80610c9a 0x1c6c01f8009008b 0xfe0018001004a 0x36c033864d1b81)) (q (w 0x40018605007e 0x16fc172403f804a 0x1841a6864d008f 0x18143c28009008a) (w 0xc000871b004a 0x24640f58922808b 0x36c033864d1436 0x181402087d3008a))) (q (q (w 0x4001803f0c22 0xc38d803b004a 0x8440ed40258002 0xac490403b80e6) (w 0x208a015c96b0006 0xd2c547403f81ba 0x22a2022c91d1236 0x2a3c41289550732)) (q (w 0x1c6c55d82ad008a 0x454012803f127e 0xac12881370256 0x9601380030002) (w 0x249446e82951881 0x245c491891d0032 0x2f541678a708057 0xfe1b0862d08c2)))))) (q (q (q (q (q (w 0x8a022c96b1242 0xef41c1896b051a 0x8e49080250006 0x253c4f2800b046d) (w 0x11844ad89750012 0x18445178019007e 0x13c44fe89ea8017 0x28bc5ea8a711e5a)) (q (w 0x284c4ad40198c22 0x663088a2f0032 0x29c403384b50d31 0x30a4037404d97aa) (w 0x9444908019009a 0x4d409b812b0016 0x40018023022a 0x8e66c800b804a))) (q (q (w 0x20941c183150011 0x25ac01180010006 0x24ac0838928809b 0x26431682cf126e) (w 0x4001804112b2 0x134011800b004a 0x8e0008a5512d6 0x2484033864d0155)) (q (w 0x4001802301b6 0x1c8c005c0270016 0x9659080728047 0x10600380310005) (w 0x230c2fa4025804a 0x1c74005404d90be 0x14443708436809f 0x1044578810f0dde)))) (q (q (q (w 0x2574386895e80a3 0x11b4075872300a2 0x56c15d85f103ae 0xe0c27084f90b52) (w 0xc542d382d1061e 0x60c030804b0092 0x14bc06f8cd90012 0x2e8c33f4051841e)) (q (w 0x161c1ae8b1f088a 0x41439184e7133e 0xe4427c80cb1d1a 0x2a1463182010306) (w 0x13c028800701b6 0x9400580010006 0x14615e8958809f 0xa2c43b800f10cd))) (q (q (w 0x25643028a1b12e2 0x37c46b8dab0c5a 0x4001802319b2 0x94027871d0d02) (w 0x13449f400f8016 0x1345f5891c809b 0x35b46d081e504ee 0x18143c28611145e)) (q (w 0x3c0118dab1452 0x13c38e80010006 0x142007c00b004a 0x19c00e80790e46) (w 0x94027800f01b6 0x2007c00b0002 0x4f200ec00f14aa 0xec01840238326))))) (q (q (q (q (w 0x3c03d801c8063 0x21cc454400f8002 0x2e4a01dc159003b 0x158c2a7803b09c2) (w 0x1c7455d897112b2 0x4dc095892104a2 0x7e400e403b822a 0x24fc4ac871d12e2)) (q (w 0x45400589210076 0x400781370256 0x2ce40c1400b804e 0x2a007c18500ea) (w 0x7638f800b801a 0xee578822f10f1 0xea026c7250015 0x704490803b91b2))) (q (q (w 0x21a46f48888809f 0xc840234051928a 0x24843028a630f0a 0xac2023c7230c9a) (w 0x9d40db8be10466 0x25c41c18543115e 0x18432689210486 0x21da029c6050f0a)) (q (w 0x150c1458859066e 0x17a441d815d0076 0x1ca402940578cf2 0x2c0128009003a) (w 0x2462012c0030002 0x104012405180a2 0x5c0db803a8083 0x11a029c067000e)))) (q (q (q (w 0x34b4011404780ce 0x3a6c18f871f163e 0x36c00d8327000e 0x248402b8052800f) (w 0x11c00380510e3e 0x10406d807b064e 0x4001802500ce 0x33c01640078016)) (q (w 0x400581bd0306 0x965f680308047 0x1c00180010016 0xb6396800a800f) (w 0x8c0008259000d 0x60c0308733005a 0x40168007030a 0x94016800701f6))) (q (q (w 0x1e000800b0006 0x142011c17d009d 0xec190817f00ae 0x4ac011817d1242) (w 0xc0268039003a 0x2aba011c001000e 0x44408483170afe 0x18143da802e804b)) (q (w 0x23e4066897c805b 0x2a6c01d8f2d0732 0x7ca018c6050f6a 0xc401cc25303f2) (w 0x454490825100ce 0xea018c1370256 0x9449083210072 0x17c04180150036)))))))) (q (q (q (q (q (q (w 0x74026803101a2 0x2c0018023037a 0x4dc0958135022a 0x2c3968001000e) (w 0x2c03d82508017 0x972000c0070002 0x2dbc0bb80b3022a 0x12003c0010006)) (q (w 0x315a002c965072e 0xc47c893112f2 0xb8a005c8cb050a 0x2e00580158002) (w 0x6e0d5812b04b1 0x760148fd117e1 0x4dc585804b1b6d 0x328c66a88988047))) (q (q (w 0xa4253801d0652 0x22341948bd4803b 0x7423e8886804b 0x1c6c47c8023004a) (w 0x2c014896b051a 0x7600080031242 0x22442ac826b0acd 0x6c4b589591262)) (q (w 0x24fc00189210016 0xa4531401d803a 0x25aa011c003051a 0x70400d802597aa) (w 0x24840058003003a 0x257c1948004803b 0xc44688f51ace 0x1c8c00e40058002)))) (q (q (q (w 0xa4c6cf8db68063 0x36ac42f4039826e 0x1062f487f90052 0xe40208dab1bd5) (w 0x438e8af10706 0x7401881c10052 0xa6001800b1242 0x145438082e91bb5)) (q (w 0xc4c33e828308e6 0x298c0028c370bda 0x17a43fc805d15e2 0x2f455540058006) (w 0xe0c17582bb0b2e 0x248449f800115e2 0xa400d80310382 0x43201cc8f90016))) (q (q (w 0x22344438899127a 0x18b402e80f30626 0x298c00287f9050e 0x1a0438e85e915e2) (w 0x6c01c88f90006 0x704014893f1572 0x2484005801d0062 0xa00dc725000b)) (q (w 0x6c490801d805a 0x2c18187dc8053 0xa601481851242 0x27041c180331551) (w 0x25ac00185e90f56 0x14490800b0052 0x14394801b0382 0x2e429d4005802a))))) (q (q (q (q (w 0xb8c45f888511da 0xb8c0e0896b0046 0x10c4ae400b8002 0x439182e30026) (w 0xc19480248027 0x417188f91122 0x2a00dc7231242 0x1400d80e50026)) (q (w 0xa005c9210002 0x2c49f88f90792 0x2e490800105c6 0x357427d87290b0d) (w 0x25ac29d80b316f2 0x400180b517aa 0x6c0e0800b006a 0x2484000800505c6))) (q (q (w 0xb8400f400b9196 0x23e40008003017e 0x2bc414182870a76 0x24840e0800314c6) (w 0x4171801b0016 0x20ac46582851196 0x2e0068005800a 0x16005872d0009)) (q (w 0x2e0f782e11409 0x2e5c01e8a2f0115 0x23d447e88ef11fe 0x232c3918036801b) (w 0x6e38e80368027 0x429d819d014d 0x3394189401f91f2 0x24f44b88acd1752)))) (q (q (q (w 0x17a43fc87ab1346 0xf1c14382830656 0x24e46798c968047 0x5dc011892b187a) (w 0xf1c06285e90f56 0x248429d896f12b2 0x2d0c5cb8a6f0ec6 0x1a0431680130006)) (q (w 0x8e00d801f006e 0x25644a68fd112fd 0x11546228b7909c2 0x153c2b9825b13ae) (w 0x1401180b50842 0x66c00d801f006e 0x1ffc5d3401b91f2 0x2200fc00109fe))) (q (q (w 0x245c03b8c451636 0x13fc002891d003e 0x1c741b040098002 0x6c00180130012) (w 0x2482004c8f90336 0x24fc47c80030792 0x18a4000800902ca 0xba004c0130036)) (q (w 0xc2f487ab0e3a 0x25a200fc0131242 0x1eac4a5812100aa 0x2c00140238bd2) (w 0x255a005c7430002 0x2fc062800b0046 0x321c14182870a76 0x6ec49f896f078e)))))) (q (q (q (q (q (w 0x18342f487ab1242 0x6c0018009003e 0x327c43040098026 0x24476800d179e) (w 0x232c0098003003e 0x1c3b18b968013 0x187c46580030012 0x72004c725000f)) (q (w 0x2449080070e52 0x25ac57089c08017 0x1ca42f489210f56 0x1c47c80090006) (w 0x1d0c2c0811501ea 0x23e412980c90c1a 0x5446589210016 0x40698856800f))) (q (q (w 0x28c45b14009800a 0x1fe429f895e8017 0x3641285e90732 0xa3416a83830ec1) (w 0x6c40b140138006 0x72c00289590026 0x1c38d892112d6 0x58c1c182c68027)) (q (w 0x24844ac8003104a 0x1c41580070e36 0x2aec00688ae802b 0xc00a81b90362) (w 0x1c6c0098921000a 0x6c4163400d800e 0x36006896a8027 0x24fc01681cb024d)))) (q (q (q (w 0xc00680070012 0x1c415802a8013 0x5600685e90ff2 0x19f42c980210695) (w 0x1fe400a893f0aae 0x1c48e89250bd2 0xfa004c009001a 0x1c001896b1056)) (q (w 0x343978009001a 0x6e40338e168013 0xec1cc8fca801b 0x17a43d5800d1536) (w 0xa5445780050006 0x3647c800501a6 0x4c45785f50161 0x1fe46d58a9b0706))) (q (q (w 0x1400185e90f56 0x19c52a4015927e 0x21c4005867c8037 0x72c4ac896f1fa2) (w 0x3449f80150036 0x1c7447c87231242 0x2600380030012 0x2e007807b0021)) (q (w 0xc0a004c0270011 0x1a006c0050362 0x1c6c022400f9b56 0x12d44b940118006) (w 0x247c492892310ca 0xf7200ac64d123a 0x645388699096a 0x440e58015048e))))) (q (q (q (w 0x1c6c006800f0c9a 0x360048003000e 0x460018aa90485 0x44009c0130009) (w 0x1c49082430706 0x36001800f001a 0x193432880970f01 0x23e4005800f00fe)) (q (w 0x1c001800d04a6 0x1a6401d400d8012 0x5638e800c8023 0xe6447f8b6312f9) (w 0x4c008803b1e5a 0x1ed44908a9b0706 0xc00a87230c0a 0x36007800d000e))) (q (q (w 0xaec18687950c09 0x5c059804902d6 0x2c09581ef0306 0x1fc154818511f2) (w 0xc004800f001a 0x743928009800e 0x2e00487291242 0xcc1c18ae107c5)) (q (w 0x36ac32687250342 0x2484001800b11f2 0x2439480070012 0x97409a809c8007) (w 0x4003800301a2 0xfd000a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h55 h59 h61 h71 h73 h95 h117 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573637 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R u1 Z8 1),(R u1 Z8 1)⟩,Z953,(R u98 Z1739 98),(R u63 Z2399 63)⟩,⟨⟨(R u71 Z347 71),Z3923,(R u71 Z347 71),(R u71 Z347 71)⟩,Z1182,(R u98 Z1938 98),Z2859⟩,⟨⟨Z606,Z4050,Z606,Z606⟩,Z1342,(R (R Z2112 u73 73) u97 97),Z3196⟩,⟨(R u71 Z755 71),(R (R Z1499 u95 95) u125 125),Z2265,Z3540⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),Z1789,(R Z2483 u111 111)⟩,⟨⟨(R u1 Z420 1),Z3945,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1212,Z2014,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z632,(R (R Z4074 u53 53) u117 117),Z632,Z632⟩,Z1394,(R u98 Z2154 98),(R u128 (R u127 Z3294 127) 128)⟩,⟨Z791,Z1527,(R Z2324 u111 111),Z3591⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1057,(R u98 Z1826 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z525,Z3969,Z525,Z525⟩,Z1242,Z2042,Z2971⟩,⟨⟨(R Z667 u73 73),Z4120,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1423,Z2200,Z3328⟩,⟨Z813,Z1551,Z2345,Z3639⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3901,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u82 Z1109 82),Z1882,Z2681⟩,⟨⟨Z558,Z4028,Z558,Z558⟩,(R u18 Z1293 18),Z2064,Z3087⟩,⟨⟨Z716,(R (R Z4153 u53 53) u117 117),Z716,Z716⟩,Z1452,Z2236,Z3464⟩,⟨(R u82 Z910 82),Z1623,Z2370,Z3706⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3771,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,Z963,Z1752,Z2446⟩,⟨⟨(R u71 Z352 71),Z3929,(R u71 Z352 71),(R u71 Z352 71)⟩,Z1189,(R u98 Z1949 98),Z2878⟩,⟨⟨Z612,Z4056,Z612,Z612⟩,(R Z1364 u59 59),(R u34 Z2119 34),(R (R Z3200 u61 61) u64 64)⟩,⟨Z779,Z1503,Z2276,Z3559⟩⟩,⟨⟨⟨Z175,Z3832,Z175,Z175⟩,(R u82 Z1009 82),(R Z1794 u97 97),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨(R u1 Z426 1),Z3951,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1216,Z2020,Z2947⟩,⟨⟨Z646,Z4103,Z646,Z646⟩,Z1400,(R u98 Z2161 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z795,Z1532,Z2329,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z1074 u81 81) u117 117),(R u98 Z1836 98),Z2647⟩,⟨⟨Z531,Z3975,Z531,Z531⟩,(R Z1259 u17 17),Z2046,(R Z2990 u50 50)⟩,⟨⟨Z674,Z4124,Z674,Z674⟩,Z1427,(R (R Z2219 u111 111) u123 123),Z3339⟩,⟨Z817,(R u63 Z1562 63),Z2356,Z3661⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3907,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u82 Z1121 82),(R (R Z1903 u97 97) u117 117),(R Z2699 u114 114)⟩,⟨⟨(R Z564 u73 73),Z4032,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u18 Z1306 18),Z2074,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z720,Z4157,Z720,Z720⟩,(R Z1469 u61 61),Z2242,Z3488⟩,⟨Z924,(R Z1631 u64 64),Z2376,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3787,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,(R Z1768 u33 33),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z382 71),(R (R Z3935 u53 53) u117 117),(R u71 Z382 71),(R u71 Z382 71)⟩,Z1196,(R (R Z1982 u7 7) u55 55),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z616,Z4062,Z616,Z616⟩,Z1370,(R u34 Z2131 34),Z3222⟩,⟨Z783,Z1510,(R Z2297 u61 61),Z3575⟩⟩,⟨⟨⟨Z187,Z3841,Z187,Z187⟩,Z1021,(R u34 Z1800 34),Z2610⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3957,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1225,Z2028,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z653,(R (R Z4109 u53 53) u117 117),Z653,Z653⟩,Z1406,Z2174,Z3317⟩,⟨Z804,Z1536,Z2333,Z3617⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3883,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),(R u98 Z1841 98),Z2655⟩,⟨⟨Z544,Z3980,Z544,Z544⟩,Z1268,Z2055,(R Z3012 u114 114)⟩,⟨⟨Z701,Z4130,Z701,Z701⟩,Z1432,Z2224,Z3424⟩,⟨Z826,(R u63 Z1569 63),Z2361,Z3684⟩⟩,⟨⟨⟨(R u71 Z336 71),(R (R Z3913 u53 53) u117 117),(R u71 Z336 71),(R u71 Z336 71)⟩,(R Z1150 u7 7),(R u34 Z1910 34),Z2773⟩,⟨⟨Z590,Z4039,Z590,Z590⟩,(R u82 Z1323 82),Z2083,Z3113⟩,⟨⟨Z724,(R (R Z4161 u53 53) u117 117),Z724,Z724⟩,Z1479,Z2252,Z3495⟩,⟨Z936,(R u128 Z1650 128),Z2381,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3800,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u18 Z983 18),Z1778,(R u128 Z2475 128)⟩,⟨⟨Z391,Z3939,Z391,Z391⟩,Z1201,(R u71 Z1997 71),Z2912⟩,⟨⟨Z622,Z4068,Z622,Z622⟩,(R (R Z1389 u95 95) u123 123),(R u98 Z2145 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z787,Z1516,Z2307,Z3585⟩⟩,⟨⟨⟨Z194,Z3854,Z194,Z194⟩,(R (R Z1046 u17 17) u53 53),(R u34 Z1811 34),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z518,Z3963,Z518,Z518⟩,Z1233,Z2034,Z2965⟩,⟨⟨Z660,Z4113,Z660,Z660⟩,Z1415,(R Z2193 u59 59),Z3323⟩,⟨Z808,Z1546,Z2341,Z3632⟩⟩,⟨⟨⟨Z287,Z3895,Z287,Z287⟩,(R u18 Z1094 18),Z1867,(R Z2670 u50 50)⟩,⟨⟨Z548,Z4022,Z548,Z548⟩,(R (R Z1286 u73 73) u81 81),Z2060,(R Z3017 u114 114)⟩,⟨⟨Z707,(R (R Z4136 u53 53) u117 117),Z707,Z707⟩,Z1440,Z2230,Z3456⟩,⟨(R u18 Z894 18),Z1606,Z2365,Z3696⟩⟩,⟨⟨⟨(R u71 Z343 71),Z3917,(R u71 Z343 71),(R u71 Z343 71)⟩,(R (R Z1155 u7 7) u55 55),(R u34 Z1922 34),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z599,(R (R Z4045 u53 53) u117 117),Z599,Z599⟩,(R u82 Z1331 82),Z2091,(R Z3121 u123 123)⟩,⟨⟨(R Z749 u7 7),Z4165,(R Z749 u7 7),(R Z749 u7 7)⟩,(R (R Z1495 u95 95) u125 125),Z2257,Z3517⟩,⟨Z949,(R u34 Z1723 34),(R u63 Z2392 63),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,Z960,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2401 63)⟩,⟨⟨(R u71 Z349 71),Z3924,(R u71 Z349 71),(R u71 Z349 71)⟩,Z1184,(R u98 Z1942 98),Z2871⟩,⟨⟨Z607,Z4053,Z607,Z607⟩,Z1344,(R (R Z2114 u73 73) u97 97),Z3197⟩,⟨(R (R Z773 u95 95) u111 111),Z1500,Z2267,Z3542⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),Z1790,Z2488⟩,⟨⟨(R u1 Z421 1),Z3946,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1213,Z2016,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z633,Z4075,Z633,Z633⟩,Z1395,(R u98 Z2157 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z792,Z1528,(R (R Z2325 u111 111) u125 125),Z3595⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1063,(R u98 Z1827 98),(R Z2644 u123 123)⟩,⟨⟨Z528,Z3970,Z528,Z528⟩,Z1247,Z2043,Z2977⟩,⟨⟨(R Z669 u73 73),Z4121,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1424,Z2205,Z3333⟩,⟨Z814,Z1552,Z2351,Z3641⟩⟩,⟨⟨⟨(R u71 Z329 71),Z3902,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u82 Z1113 82),Z1887,Z2682⟩,⟨⟨(R Z559 u73 73),(R (R Z4029 u53 53) u117 117),(R Z559 u73 73),(R Z559 u73 73)⟩,(R u18 Z1299 18),Z2065,Z3091⟩,⟨⟨Z717,Z4154,Z717,Z717⟩,Z1453,Z2239,Z3465⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1628 u64 64),Z2371,Z3716⟩⟩⟩,⟨⟨⟨⟨Z88,Z3773,Z88,Z88⟩,(R Z964 u81 81),Z1754,Z2448⟩,⟨⟨Z353,Z3930,Z353,Z353⟩,Z1190,Z1955,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z613,Z4059,Z613,Z613⟩,(R Z1366 u59 59),(R u34 Z2122 34),(R (R Z3201 u61 61) u64 64)⟩,⟨Z780,Z1504,Z2281,Z3561⟩⟩,⟨⟨⟨Z176,Z3833,Z176,Z176⟩,(R u82 Z1010 82),(R Z1795 u97 97),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨Z497,Z3952,Z497,Z497⟩,Z1217,Z2021,Z2948⟩,⟨⟨Z647,Z4104,Z647,Z647⟩,Z1401,(R u98 Z2163 98),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z796,Z1533,Z2330,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u18 Z1077 18),(R u98 Z1837 98),Z2652⟩,⟨⟨Z532,(R (R Z3976 u53 53) u117 117),Z532,Z532⟩,(R Z1260 u17 17),Z2047,(R Z2991 u50 50)⟩,⟨⟨Z675,Z4127,Z675,Z675⟩,Z1428,(R (R Z2221 u111 111) u123 123),Z3341⟩,⟨Z818,(R u63 Z1563 63),Z2357,Z3668⟩⟩,⟨⟨⟨(R u71 Z333 71),Z3908,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1126,(R (R Z1904 u97 97) u117 117),Z2753⟩,⟨⟨Z565,Z4034,Z565,Z565⟩,(R u82 Z1316 82),Z2076,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z721,(R (R Z4158 u53 53) u117 117),Z721,Z721⟩,(R Z1470 u61 61),Z2243,Z3489⟩,⟨Z926,(R u128 Z1645 128),Z2378,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3789,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),(R Z1769 u33 33),(R Z2460 u64 64)⟩,⟨⟨(R u71 Z384 71),Z3936,(R u71 Z384 71),(R u71 Z384 71)⟩,Z1197,(R (R Z1983 u7 7) u55 55),(R u128 Z2896 128)⟩,⟨⟨Z617,Z4063,Z617,Z617⟩,Z1375,(R u34 Z2132 34),Z3223⟩,⟨Z784,Z1512,(R Z2299 u61 61),Z3578⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3847,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1023,(R u34 Z1801 34),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z512,Z3958,Z512,Z512⟩,Z1230,Z2029,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z654,Z4110,Z654,Z654⟩,Z1407,Z2179,Z3318⟩,⟨Z805,Z1538,Z2335,Z3618⟩⟩,⟨⟨⟨Z275,Z3884,Z275,Z275⟩,(R u18 Z1087 18),Z1850,Z2656⟩,⟨⟨Z545,Z4017,Z545,Z545⟩,Z1274,Z2056,(R Z3013 u114 114)⟩,⟨⟨Z702,Z4131,Z702,Z702⟩,Z1436,Z2226,Z3434⟩,⟨Z827,(R u63 Z1571 63),Z2362,Z3686⟩⟩,⟨⟨⟨(R u71 Z340 71),Z3914,(R u71 Z340 71),(R u71 Z340 71)⟩,(R Z1151 u55 55),(R u34 Z1916 34),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z593,Z4040,Z593,Z593⟩,(R u82 Z1325 82),(R Z2086 u33 33),(R u128 Z3114 128)⟩,⟨⟨Z725,Z4162,Z725,Z725⟩,Z1481,Z2253,Z3496⟩,⟨(R Z940 u17 17),(R u128 Z1651 128),(R u63 Z2385 63),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3813,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u18 Z985 18),Z1780,(R u128 Z2477 128)⟩,⟨⟨Z405,Z3940,Z405,Z405⟩,Z1202,(R (R Z2005 u111 111) u119 119),Z2921⟩,⟨⟨Z628,Z4069,Z628,Z628⟩,(R (R Z1390 u95 95) u123 123),(R u98 Z2148 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z788,Z1519,Z2309,Z3586⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3858,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1048 u17 17) u53 53),(R u34 Z1812 34),Z2623⟩,⟨⟨Z519,Z3964,Z519,Z519⟩,Z1235,Z2039,Z2966⟩,⟨⟨Z664,Z4114,Z664,Z664⟩,Z1418,(R Z2195 u59 59),Z3324⟩,⟨Z809,Z1548,Z2342,Z3633⟩⟩,⟨⟨⟨Z288,Z3896,Z288,Z288⟩,(R u82 Z1103 82),(R (R Z1875 u33 33) u53 53),(R Z2671 u50 50)⟩,⟨⟨Z555,Z4023,Z555,Z555⟩,(R (R Z1287 u73 73) u81 81),Z2061,Z3071⟩,⟨⟨Z713,Z4137,Z713,Z713⟩,Z1442,Z2231,Z3460⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1617,Z2367,Z3697⟩⟩,⟨⟨⟨(R u71 Z344 71),Z3918,(R u71 Z344 71),(R u71 Z344 71)⟩,Z1156,(R u98 Z1932 98),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z600,Z4046,Z600,Z600⟩,(R u82 Z1332 82),Z2093,Z3177⟩,⟨⟨(R Z750 u7 7),Z4166,(R Z750 u7 7),(R Z750 u7 7)⟩,(R (R Z1496 u95 95) u125 125),Z2258,Z3524⟩,⟨Z950,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2394 63),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3764,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z961,Z1746,(R u63 Z2402 63)⟩,⟨⟨(R u71 Z350 71),Z3925,(R u71 Z350 71),(R u71 Z350 71)⟩,Z1186,(R u98 Z1944 98),Z2872⟩,⟨⟨Z610,Z4054,Z610,Z610⟩,Z1349,(R (R Z2115 u73 73) u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨Z777,Z1501,Z2269,Z3543⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3830,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1007 82),Z1791,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨(R u1 Z423 1),Z3949,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1214,Z2017,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z634,Z4077,Z634,Z634⟩,Z1398,(R u98 Z2158 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z793,Z1529,(R (R Z2326 u111 111) u125 125),Z3596⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1071 u81 81) u117 117),(R u98 Z1828 98),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z529,Z3971,Z529,Z529⟩,Z1248,Z2044,Z2978⟩,⟨⟨(R Z670 u73 73),Z4122,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1425,Z2211,Z3335⟩,⟨Z815,(R u63 Z1557 63),Z2354,Z3642⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3903,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u82 Z1114 82),Z1893,Z2693⟩,⟨⟨(R Z560 u73 73),Z4030,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u18 Z1302 18),Z2067,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z718,Z4155,Z718,Z718⟩,Z1455,Z2240,Z3467⟩,⟨Z917,(R Z1629 u64 64),Z2374,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z966 u81 81),Z1763,(R Z2456 u64 64)⟩,⟨⟨(R Z377 u7 7),Z3931,(R Z377 u7 7),(R Z377 u7 7)⟩,Z1191,Z1958,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z614,(R (R Z4060 u53 53) u117 117),Z614,Z614⟩,(R Z1367 u59 59),(R u34 Z2125 34),(R u128 Z3215 128)⟩,⟨Z781,Z1507,Z2285,Z3572⟩⟩,⟨⟨⟨Z184,Z3835,Z184,Z184⟩,(R u82 Z1011 82),(R Z1796 u97 97),Z2594⟩,⟨⟨Z498,Z3955,Z498,Z498⟩,Z1218,Z2025,Z2958⟩,⟨⟨Z648,Z4105,Z648,Z648⟩,Z1403,Z2166,(R u128 (R u127 Z3300 127) 128)⟩,⟨Z797,Z1534,Z2331,Z3615⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3881,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1081 18),(R u98 Z1838 98),Z2653⟩,⟨⟨Z536,Z3977,Z536,Z536⟩,Z1262,Z2052,Z2994⟩,⟨⟨Z694,(R (R Z4128 u53 53) u117 117),Z694,Z694⟩,Z1429,(R (R Z2222 u111 111) u123 123),Z3357⟩,⟨Z820,(R u63 Z1566 63),Z2358,Z3670⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3909,(R u71 Z334 71),(R u71 Z334 71)⟩,Z1129,Z1905,Z2767⟩,⟨⟨Z584,Z4035,Z584,Z584⟩,(R u82 Z1319 82),Z2077,(R u128 Z3109 128)⟩,⟨⟨Z722,(R (R Z4159 u53 53) u117 117),Z722,Z722⟩,(R Z1471 u61 61),Z2247,Z3491⟩,⟨Z934,(R u128 Z1647 128),Z2379,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3794,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u18 Z972 18),(R Z1770 u33 33),(R u128 Z2473 128)⟩,⟨⟨(R u71 Z385 71),Z3937,(R u71 Z385 71),(R u71 Z385 71)⟩,Z1199,(R (R Z1984 u7 7) u55 55),(R u128 Z2902 128)⟩,⟨⟨Z618,Z4064,Z618,Z618⟩,Z1381,(R u34 Z2134 34),(R Z3228 u125 125)⟩,⟨Z785,Z1513,(R Z2300 u61 61),Z3579⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3848,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1025,(R u34 Z1802 34),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z513,Z3959,Z513,Z513⟩,Z1231,Z2031,(R Z2962 u123 123)⟩,⟨⟨Z658,Z4111,Z658,Z658⟩,Z1412,Z2185,Z3319⟩,⟨Z806,Z1540,Z2337,Z3619⟩⟩,⟨⟨⟨Z281,Z3885,Z281,Z281⟩,(R u18 Z1088 18),Z1852,Z2664⟩,⟨⟨Z546,Z4018,Z546,Z546⟩,(R (R Z1282 u73 73) u81 81),Z2058,(R Z3015 u114 114)⟩,⟨⟨Z703,Z4132,Z703,Z703⟩,Z1437,Z2228,Z3449⟩,⟨Z828,(R u63 Z1572 63),Z2363,Z3688⟩⟩,⟨⟨⟨(R u71 Z341 71),Z3915,(R u71 Z341 71),(R u71 Z341 71)⟩,(R (R Z1153 u7 7) u55 55),(R u34 Z1917 34),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z594,Z4041,Z594,Z594⟩,(R u82 Z1328 82),(R Z2088 u33 33),(R u128 Z3115 128)⟩,⟨⟨Z747,Z4163,Z747,Z747⟩,Z1490,Z2254,Z3498⟩,⟨(R Z941 u17 17),(R u128 Z1652 128),(R u63 Z2388 63),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3816,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u82 Z997 82),Z1781,(R u128 Z2480 128)⟩,⟨⟨(R u1 Z411 1),Z3943,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1210,Z2011,Z2922⟩,⟨⟨Z630,Z4070,Z630,Z630⟩,(R (R Z1392 u95 95) u123 123),(R u98 Z2151 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z789,Z1520,Z2320,Z3587⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3860,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1051,(R u34 Z1813 34),Z2636⟩,⟨⟨Z522,Z3965,Z522,Z522⟩,Z1236,Z2040,Z2968⟩,⟨⟨(R Z665 u73 73),Z4115,(R Z665 u73 73),(R Z665 u73 73)⟩,Z1420,(R Z2196 u59 59),Z3325⟩,⟨Z810,Z1549,Z2343,Z3635⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3897,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1107 82),(R (R Z1877 u33 33) u53 53),Z2679⟩,⟨⟨Z556,Z4024,Z556,Z556⟩,Z1288,Z2062,Z3085⟩,⟨⟨Z714,Z4139,Z714,Z714⟩,Z1446,Z2233,Z3462⟩,⟨(R u82 Z906 82),Z1618,Z2368,Z3703⟩⟩,⟨⟨⟨(R u71 Z345 71),Z3919,(R u71 Z345 71),(R u71 Z345 71)⟩,(R u71 Z1161 71),(R u98 Z1936 98),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z601,Z4048,Z601,Z601⟩,Z1337,Z2096,Z3194⟩,⟨⟨Z751,Z4167,Z751,Z751⟩,(R (R Z1497 u95 95) u125 125),Z2259,Z3536⟩,⟨Z951,(R u98 Z1735 98),(R u63 Z2396 63),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,Z1751,Z2435⟩,⟨⟨(R u71 Z351 71),Z3928,(R u71 Z351 71),(R u71 Z351 71)⟩,Z1187,(R u98 Z1948 98),Z2875⟩,⟨⟨Z611,Z4055,Z611,Z611⟩,(R Z1363 u59 59),(R (R Z2116 u73 73) u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨Z778,Z1502,Z2275,Z3553⟩⟩,⟨⟨⟨Z172,Z3831,Z172,Z172⟩,(R u82 Z1008 82),Z1792,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨(R u1 Z424 1),Z3950,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1215,Z2019,Z2946⟩,⟨⟨Z643,Z4078,Z643,Z643⟩,Z1399,(R u98 Z2160 98),(R u128 (R u127 Z3297 127) 128)⟩,⟨Z794,Z1530,(R (R Z2328 u111 111) u125 125),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3874,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1072 u81 81) u117 117),(R u98 Z1829 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z530,Z3972,Z530,Z530⟩,(R Z1256 u17 17),Z2045,(R Z2989 u50 50)⟩,⟨⟨Z671,Z4123,Z671,Z671⟩,Z1426,(R (R Z2217 u111 111) u123 123),Z3337⟩,⟨Z816,(R u63 Z1560 63),Z2355,Z3644⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3906,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u82 Z1120 82),(R (R Z1901 u97 97) u117 117),(R Z2697 u114 114)⟩,⟨⟨(R Z562 u73 73),Z4031,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u18 Z1303 18),Z2070,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z719,Z4156,Z719,Z719⟩,Z1464,Z2241,Z3469⟩,⟨Z922,(R Z1630 u64 64),Z2375,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3784,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z967 u81 81),Z1764,(R Z2458 u64 64)⟩,⟨⟨(R Z378 u7 7),Z3934,(R Z378 u7 7),(R Z378 u7 7)⟩,Z1192,(R Z1979 u55 55),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z615,Z4061,Z615,Z615⟩,Z1369,(R u34 Z2128 34),(R u128 Z3219 128)⟩,⟨Z782,Z1509,Z2294,Z3574⟩⟩,⟨⟨⟨Z185,Z3837,Z185,Z185⟩,(R u82 Z1012 82),Z1799,Z2598⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z3956 u53 53) u117 117),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1222,Z2026,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z652,Z4108,Z652,Z652⟩,Z1404,Z2170,(R u128 Z3316 128)⟩,⟨Z803,Z1535,Z2332,Z3616⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3882,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1082 18),(R u98 Z1839 98),Z2654⟩,⟨⟨Z543,Z3979,Z543,Z543⟩,Z1265,Z2053,Z2995⟩,⟨⟨Z695,Z4129,Z695,Z695⟩,Z1430,Z2223,Z3397⟩,⟨Z821,(R u63 Z1568 63),Z2359,Z3680⟩⟩,⟨⟨⟨(R u71 Z335 71),Z3912,(R u71 Z335 71),(R u71 Z335 71)⟩,Z1130,(R u34 Z1906 34),Z2768⟩,⟨⟨Z588,Z4038,Z588,Z588⟩,(R u82 Z1322 82),Z2080,(R u128 Z3110 128)⟩,⟨⟨Z723,(R (R Z4160 u53 53) u117 117),Z723,Z723⟩,Z1478,Z2250,Z3493⟩,⟨Z935,(R u128 Z1648 128),Z2380,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),Z1777,Z2474⟩,⟨⟨(R u71 Z387 71),Z3938,(R u71 Z387 71),(R u71 Z387 71)⟩,Z1200,Z1985,(R Z2908 u119 119)⟩,⟨⟨Z621,Z4067,Z621,Z621⟩,(R Z1388 u95 95),(R u34 Z2135 34),(R u63 Z3246 63)⟩,⟨Z786,Z1515,(R Z2302 u61 61),Z3582⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3849,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1037,(R u34 Z1810 34),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z517,Z3960,Z517,Z517⟩,Z1232,Z2033,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z659,Z4112,Z659,Z659⟩,Z1413,(R Z2191 u59 59),Z3320⟩,⟨Z807,Z1542,Z2339,Z3620⟩⟩,⟨⟨⟨Z282,Z3886,Z282,Z282⟩,(R u18 Z1089 18),Z1854,Z2665⟩,⟨⟨Z547,Z4019,Z547,Z547⟩,(R (R Z1285 u73 73) u81 81),Z2059,(R Z3016 u114 114)⟩,⟨⟨Z704,Z4135,Z704,Z704⟩,Z1439,Z2229,Z3452⟩,⟨Z829,(R u63 Z1573 63),Z2364,Z3691⟩⟩,⟨⟨⟨(R u71 Z342 71),Z3916,(R u71 Z342 71),(R u71 Z342 71)⟩,(R (R Z1154 u7 7) u55 55),(R u34 Z1918 34),Z2795⟩,⟨⟨Z595,Z4044,Z595,Z595⟩,(R u82 Z1329 82),(R Z2089 u33 33),Z3117⟩,⟨⟨(R Z748 u7 7),Z4164,(R Z748 u7 7),(R Z748 u7 7)⟩,(R Z1494 u95 95),Z2256,Z3500⟩,⟨Z948,(R Z1653 u95 95),(R u63 Z2390 63),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),Z1782,(R u128 Z2481 128)⟩,⟨⟨(R u1 Z417 1),Z3944,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1211,Z2013,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z631,Z4073,Z631,Z631⟩,(R (R Z1393 u95 95) u123 123),(R u98 Z2152 98),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z790,Z1525,(R (R Z2323 u111 111) u125 125),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1052,(R u34 Z1814 34),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z524,Z3966,Z524,Z524⟩,Z1239,Z2041,Z2969⟩,⟨⟨(R Z666 u73 73),(R (R Z4119 u53 53) u117 117),(R Z666 u73 73),(R Z666 u73 73)⟩,Z1421,Z2198,Z3327⟩,⟨Z811,Z1550,Z2344,Z3637⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3900,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1108 82),Z1880,Z2680⟩,⟨⟨Z557,Z4025,Z557,Z557⟩,(R u18 Z1290 18),Z2063,Z3086⟩,⟨⟨Z715,Z4140,Z715,Z715⟩,Z1447,Z2235,Z3463⟩,⟨(R u82 Z907 82),Z1620,Z2369,Z3704⟩⟩,⟨⟨⟨(R u71 Z346 71),Z3922,(R u71 Z346 71),(R u71 Z346 71)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z1937 98),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z605,Z4049,Z605,Z605⟩,Z1341,Z2102,Z3195⟩,⟨(R u71 Z752 71),(R Z1498 u125 125),Z2262,Z3538⟩,⟨Z952,(R u98 Z1736 98),(R u63 Z2398 63),Z3761⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
