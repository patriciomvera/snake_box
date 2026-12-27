import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15436914790) (lf 90119) (lf 90119)) (lf 96768768688294) (lf 48934106603545) (lf 3408215)) (node (lf 14161207443) (lf 66524279136281) (lf 13060754226330580041762) (lf 10201096216)) (node (lf 50029859676187) (lf 106115490054304) (lf 843823) (lf 14362632278)) (node (lf 368681) (lf 647243) (lf 3195157) (lf 117660629778496))) (node (node (node (lf 4764917767) (lf 16643981426) (lf 4764917767) (lf 4764917767)) (lf 32439284424723) (lf 119311441666201) (lf 3514795)) (node (lf 1237015) (lf 136902151184565) (lf 57731273252903) (lf 95667980976156)) (node (lf 51129237069845) (lf 1679561) (lf 1666395641519816754) (lf 100067235512366)) (node (lf 88859811084653856798556166) (lf 1728595) (lf 3227941) (lf 15033172035))) (node (node (lf 9597722763) (lf 12148170901) (lf 51133398212635) (lf 3285391)) (node (lf 87421443301511) (lf 1414162721943142426) (lf 132506789404873) (lf 10603487262)) (node (lf 157232243359766) (lf 118211393151111) (lf 2039929) (lf 12214288438)) (node (lf 12416524455) (lf 6241853525) (lf 3506487) (lf 123159127523406))) (node (node (lf 113811198697607) (lf 101717107859607) (lf 105180088500219139439820828) (lf 3219847)) (node (lf 7896026205551422750854) (lf 105565801316508) (lf 1859755) (lf 10604134430)) (node (lf 123705863938201) (lf 13893197963) (lf 1711436585126035516) (lf 548922)) (node (lf 11879686315) (lf 1540279456911474758) (lf 3195205) (lf 14362312790)))) (node (node (node (node (lf 1335431) (lf 1876082) (lf 1335431) (lf 1335431)) (lf 106114751783085) (lf 66526963769429) (lf 3211609)) (node (lf 7748434236364146507923) (lf 66524816023577) (lf 893029) (lf 10201284632)) (node (lf 50029859659795) (lf 581699) (lf 7584194665) (lf 15033720928)) (node (lf 1482915) (lf 13893189774) (lf 3490073) (lf 15369502784))) (node (node (lf 13355835527) (lf 92487031319405306755432466) (lf 136903762026649) (lf 3228003)) (node (lf 30238247673863) (lf 136902151184537) (lf 128108608643239) (lf 10469531676)) (node (lf 121506840682651) (lf 1876173) (lf 68727597867123) (lf 13087653934)) (node (lf 127005875314855) (lf 102157552558725185994768402) (lf 3244331) (lf 15435874371))) (node (node (lf 11476787339) (lf 16443187381) (lf 1558295504352788506) (lf 3506547)) (node (lf 118207768879239) (lf 35738222026781) (lf 136905372803273) (lf 10603675678)) (node (lf 88521357582479) (lf 8486430125394151096454) (lf 1693419988130136120) (lf 113261912113206)) (node (lf 15637881001) (lf 14564368595) (lf 3440955) (lf 131955220676686))) (node (node (lf 927837190347636870) (lf 101167352135830) (lf 123160135106764) (lf 3441021)) (node (lf 10330573028832560988180) (lf 175926223011896) (lf 68727060930637) (lf 12214255651)) (node (lf 1008894837821505688) (lf 7315497035) (lf 3227907) (lf 737338)) (node (lf 12685025453) (lf 1540278906820018198) (lf 3342661) (lf 15435874394)))) (node (node (node (node (lf 1597579) (lf 1876092) (lf 1597579) (lf 1597579)) (lf 132504104607919) (lf 12691900403601495457816) (lf 3490139)) (node (lf 10182981059645553156114) (lf 136901614297269) (lf 1941733) (lf 126454038577176)) (node (lf 50031738707987) (lf 1630403) (lf 16175169768) (lf 16107044899)) (node (lf 1482925) (lf 647245) (lf 3522845) (lf 136352327729216))) (node (node (lf 891803995751956615) (lf 1482805) (lf 136903761928345) (lf 3211625)) (node (lf 47832446984211) (lf 9150418326558640242840) (lf 1044962122311188646) (lf 10469720092)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 68727329415221) (lf 123156980039726)) (node (lf 127005875298439) (lf 963886882651390098) (lf 3457327) (lf 933955))) (node (node (lf 13624500363) (lf 1499191) (lf 68725987057755) (lf 3252619)) (node (lf 118209782145171) (lf 33539064438813) (lf 9150666052578913616040) (lf 113260301500446)) (node (lf 87421510402190) (lf 15638143177) (lf 136905574121656) (lf 12214640694)) (node (lf 32438747488267) (lf 14832836821) (lf 3350935) (lf 14362034262))) (node (node (lf 3422740499) (lf 35737953558581) (lf 193520556802136) (lf 85772107743256)) (node (lf 828750302635278484) (lf 21475369016) (lf 16175177901) (lf 12885426211)) (node (lf 319523) (lf 14832738507) (lf 3449251) (lf 15435874362)) (node (lf 15906349229) (lf 118211661586583) (lf 3162443) (lf 1015898)))) (node (node (node (node (lf 1105927) (lf 15436054630) (lf 1105927) (lf 1105927)) (lf 1080961229026328744) (lf 123709622509769) (lf 3375457)) (node (lf 117108525703317) (lf 101717107875993) (lf 57731273482311) (lf 10201563160)) (node (lf 87421711769739) (lf 1459221260487196738) (lf 16175136944) (lf 16643981347)) (node (lf 1368103) (lf 7584096333) (lf 3490079) (lf 14362001475))) (node (node (lf 2885902347) (lf 7852236853) (lf 9150562459341049888920) (lf 3244397)) (node (lf 47832446984199) (lf 33539064422427) (lf 66528037642343) (lf 131951865233436)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 112434676557187076642734132) (lf 131953073193006)) (node (lf 1384489) (lf 5973385299) (lf 3391797) (lf 1015875))) (node (node (lf 113810124955787) (lf 1396146674501828630) (lf 68725718605853) (lf 3449251)) (node (lf 118209782145159) (lf 68723839311917) (lf 1941707) (lf 10604027934)) (node (lf 106113677910169) (lf 12175202411205714526218) (lf 68727329235005) (lf 12214747190)) (node (lf 783720904639398026) (lf 14832803989) (lf 3506497) (lf 126458199326806))) (node (node (lf 10403094675) (lf 35737953558553) (lf 15101296800) (lf 95667712540696)) (node (lf 972878685320454294) (lf 106115557105825) (lf 925799) (lf 1597603)) (node (lf 1368227) (lf 14832738445) (lf 3383707) (lf 1015866)) (node (lf 97318524510375) (lf 118761685827734) (lf 3293521) (lf 131956428636256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044965) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96768768688270) (lf 66526963769431) (lf 3424599)) (node (lf 12013756563) (lf 35737953542169) (lf 1035953273856082082) (lf 13087473688)) (node (lf 50029725442067) (lf 106115489988768) (lf 647215) (lf 737315)) (node (lf 10773348927599370633250) (lf 647239) (lf 3277077) (lf 12885639232))) (node (node (node (lf 4765048839) (lf 1015922) (lf 4765048839) (lf 4765048839)) (lf 63225878470707) (lf 136903762043033) (lf 3539297)) (node (lf 30238247673875) (lf 136901614280857) (lf 6913024071) (lf 100066027552796)) (node (lf 51131384569877) (lf 1745097) (lf 1666395641519685682) (lf 11677417518)) (node (lf 100617059377319) (lf 63227757764691) (lf 3309861) (lf 15033983072))) (node (node (lf 10403029131) (lf 16443154611) (lf 1558296054712647754) (lf 3359091)) (node (lf 100615985504407) (lf 1548349) (lf 132506789404841) (lf 10940039198)) (node (lf 19193389082) (lf 127007486173319) (lf 66528305946681) (lf 105565330604086)) (node (lf 15637749927) (lf 7852466261) (lf 3522871) (lf 13825253454))) (node (node (lf 113811198828687) (lf 100617327796375) (lf 105181121531399715324264476) (lf 3375485)) (node (lf 1253401) (lf 105565801250972) (lf 1663147) (lf 136350046027806)) (node (lf 123708011454621) (lf 1679437) (lf 3162371) (lf 1597498)) (node (lf 12684992683) (lf 12617969311018801217558) (lf 3227973) (lf 15033172058)))) (node (node (node (node (lf 1597575) (lf 16643981413) (lf 1597575) (lf 1597575)) (lf 132503030849709) (lf 53332287332377) (lf 3359067)) (node (lf 1220629) (lf 66524279021593) (lf 958565) (lf 123155503644696)) (node (lf 32437673615371) (lf 614467) (lf 925805) (lf 1876003)) (node (lf 1417385) (lf 13893157006) (lf 3244315) (lf 126456722931776))) (node (node (lf 11208417415) (lf 100617462112403) (lf 136904298930377) (lf 3309923)) (node (lf 47832447000599) (lf 136901614182553) (lf 128108608413863) (lf 13087506460)) (node (lf 103914386186389) (lf 1876181) (lf 66528306159701) (lf 113261375242286)) (node (lf 100617059360903) (lf 102158438002440724053245970) (lf 3309867) (lf 15436636262))) (node (node (lf 13624270987) (lf 12685058197) (lf 1810525) (lf 3539315)) (node (lf 118209782161559) (lf 68723839311931) (lf 136905372803241) (lf 105563719991326)) (node (lf 87971601793174) (lf 8486466154191170060422) (lf 1693419987324829752) (lf 117659958689846)) (node (lf 1044936280432255142) (lf 14832804051) (lf 3473723) (lf 13825359950))) (node (node (lf 1204243) (lf 101167352037526) (lf 121510263619740) (lf 3506557)) (node (lf 101715094462613) (lf 175926223011896) (lf 68726792233005) (lf 12215148598)) (node (lf 1008911880453079192) (lf 761933) (lf 3293443) (lf 15033172026)) (node (lf 11879686285) (lf 119311441748167) (lf 3162439) (lf 16107044954)))) (node (node (node (node (lf 1335443) (lf 131956831289446) (lf 1335443) (lf 1335443)) (lf 132504104607917) (lf 123709622509781) (lf 3539291)) (node (lf 86321931657363) (lf 106115288719529) (lf 2007269) (lf 131951596797976)) (node (lf 50031738707979) (lf 1663171) (lf 132506990739632) (lf 16107462768)) (node (lf 1876141) (lf 7584096335) (lf 3359007) (lf 12885917760))) (node (node (lf 335897) (lf 3825639475) (lf 9150593986187843240136) (lf 3309929)) (node (lf 30238650327047) (lf 9150449853405433495704) (lf 127558852591782) (lf 123155772080156)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 68727597867093) (lf 11677769774)) (node (lf 6715398561535624495238) (lf 116562394103954) (lf 3162419) (lf 1597554))) (node (node (lf 112711552966797) (lf 31339772796967) (lf 53332555816989) (lf 3375481)) (node (lf 100615985488007) (lf 68723570860077) (lf 1941731) (lf 117658348077086)) (node (lf 88521357631641) (lf 127557845983430) (lf 136905573990584) (lf 15369420854)) (node (lf 10994466657705893576714) (lf 16443449557) (lf 3375425) (lf 123159664394326))) (node (node (lf 5570256915) (lf 31339772813337) (lf 123709890961569) (lf 86871619387416)) (node (lf 972865490711134356) (lf 175926223011896) (lf 15906480301) (lf 12886237248)) (node (lf 352291) (lf 15906480331) (lf 3482023) (lf 16107044922)) (node (lf 1433647) (lf 118761685926086) (lf 3195211) (lf 15033213024)))) (node (node (node (node (lf 319495) (lf 16107061360) (lf 319495) (lf 319495)) (lf 1080969475564863656) (lf 136904298930391) (lf 3408225)) (node (lf 117110136316053) (lf 136901614297257) (lf 57731273482279) (lf 86871887822876)) (node (lf 85772310036618) (lf 1646787) (lf 132506990739632) (lf 16644333688)) (node (lf 30239724216359) (lf 794701) (lf 3522847) (lf 14362894422))) (node (node (lf 5033385995) (lf 93091568025198314593337364) (lf 9150593986187843141784) (lf 3309933)) (node (lf 87421443301523) (lf 1414163272303001642) (lf 66527500754985) (lf 10469916700)) (node (lf 1302559) (lf 113812943986823) (lf 136905641074869) (lf 11677876270)) (node (lf 3825541159) (lf 6241820755) (lf 3359031) (lf 1597564))) (node (node (lf 113811198697611) (lf 1396146674501730326) (lf 68725987057749) (lf 3506553)) (node (lf 6715326495144419672198) (lf 68723839311901) (lf 1941675) (lf 15369224222)) (node (lf 123705863954585) (lf 13893214411) (lf 1711436585663037532) (lf 136351656640566)) (node (lf 4094009387) (lf 9003002018649834406036) (lf 3522881) (lf 131955757547606))) (node (node (lf 12013707411) (lf 66524816023607) (lf 15101264032) (lf 100065759117336)) (node (lf 972878685320454292) (lf 106115288670369) (lf 925775) (lf 13825064995)) (node (lf 1400995) (lf 15906480269) (lf 3211529) (lf 12885450816)) (node (lf 97318524510351) (lf 118211594469526) (lf 3162451) (lf 15033319520))))) (node (node (node (node (node (lf 1138823) (lf 16108003440) (lf 1138823) (lf 1138823)) (lf 96768768655502) (lf 53332287348761) (lf 3490135)) (node (lf 14161240211) (lf 35737953443865) (lf 827491) (lf 113259898847256)) (node (lf 50031738724379) (lf 106115221553312) (lf 1648379043114500142) (lf 1335386)) (node (lf 1384611) (lf 5302214727) (lf 3375385) (lf 123158187999296))) (node (node (node (lf 10134610055) (lf 16644014200) (lf 10134610055) (lf 10134610055)) (lf 92484965266054652776169490) (lf 136904298930389) (lf 3162467)) (node (lf 30238650343447) (lf 106115288604825) (lf 6912794663) (lf 10469457948)) (node (lf 10478164998020038606868) (lf 1876169) (lf 1666395090623021106) (lf 105564793733166)) (node (lf 127005338443943) (lf 63228026200147) (lf 3326245) (lf 1876035))) (node (node (lf 13624254603) (lf 12685090997) (lf 1558296054712647706) (lf 3391859)) (node (lf 118208171548823) (lf 35738222026805) (lf 136904835915977) (lf 95668115193886)) (node (lf 19193389078) (lf 127008023044231) (lf 1693419988130267224) (lf 12214362166)) (node (lf 12416589993) (lf 7852499029) (lf 3359035) (lf 15369617486))) (node (node (lf 783713206178758790) (lf 828762948696850582) (lf 123709890928797) (lf 3391869)) (node (lf 31337759301653) (lf 103915929829532) (lf 129757540335786) (lf 10604216350)) (node (lf 123708011454617) (lf 630859) (lf 3187075) (lf 13825065018)) (node (lf 11611234445) (lf 1540279456911474710) (lf 3260741) (lf 827482)))) (node (node (node (node (lf 1204363) (lf 16644874360) (lf 1204363) (lf 1204363)) (lf 106114751783081) (lf 66526426865689) (lf 3391835)) (node (lf 15944596496403) (lf 106115288719541) (lf 1876195) (lf 10201374744)) (node (lf 50029859659787) (lf 680003) (lf 925801) (lf 15435874339)) (node (lf 1482921) (lf 113813011087502) (lf 3391773) (lf 131954281152576))) (node (node (lf 13355901063) (lf 819754100241744018) (lf 123709622395033) (lf 3342691)) (node (lf 30238650327059) (lf 7084382990303170461848) (lf 127558852821190) (lf 113260167282716)) (node (lf 121508719730837) (lf 1026937276964864194) (lf 66528306159669) (lf 117659421818926)) (node (lf 127005875364007) (lf 118211795902611) (lf 3326251) (lf 16107044931))) (node (node (lf 11476885643) (lf 16443220149) (lf 53332555817045) (lf 3309941)) (node (lf 100615985488019) (lf 33539064504349) (lf 8855486620552901755048) (lf 10603749406)) (node (lf 87971601793166) (lf 14564270279) (lf 136904835801273) (lf 12214550582)) (node (lf 1400875) (lf 16443416787) (lf 3506491) (lf 136353267253326))) (node (node (lf 3422724115) (lf 100617260679318) (lf 1843297) (lf 3539325)) (node (lf 119307817394327) (lf 175926223011896) (lf 13429734148748914294828) (lf 475171)) (node (lf 1008911880453062808) (lf 893005) (lf 3326211) (lf 827450)) (node (lf 15906250925) (lf 119311441748119) (lf 3211591) (lf 933978)))) (node (node (node (node (lf 1597587) (lf 15435972710) (lf 1597587) (lf 1597587)) (lf 132504104607913) (lf 136903762043093) (lf 3244381)) (node (lf 117108257235091) (lf 106115288719513) (lf 1892455) (lf 10201481240)) (node (lf 85231410240267290920763402) (lf 1728707) (lf 132506990739632) (lf 933923)) (node (lf 1876149) (lf 794703) (lf 3408159) (lf 13825065027))) (node (node (lf 145138219417606) (lf 3557187605) (lf 8265118743802991411352) (lf 3342697)) (node (lf 47830836371463) (lf 9150449853405299277976) (lf 127008761233574) (lf 15369207836)) (node (lf 8117414157133615939724) (lf 12027736546106338197510) (lf 68727597867061) (lf 15369355310)) (node (lf 8486285992611741450374) (lf 117661905731730) (lf 3309875) (lf 16643981379))) (node (node (lf 112161729912970) (lf 31339772698647) (lf 68725718605909) (lf 3408249)) (node (lf 118208171532423) (lf 68723570860061) (lf 15906660555) (lf 10603937822)) (node (lf 106113677910173) (lf 1663051) (lf 136904768684216) (lf 126456051843126)) (node (lf 11745468587) (lf 14564368533) (lf 3408193) (lf 14362124374))) (node (node (lf 5570453523) (lf 66524279136309) (lf 15101296856) (lf 10200834072)) (node (lf 7969822190145161576596) (lf 106115557171377) (lf 132507057627309) (lf 1597475)) (node (lf 417827) (lf 13758980237) (lf 3514795) (lf 933946)) (node (lf 3154468903) (lf 972895731106496662) (lf 3244363) (lf 15369764960)))) (node (node (node (node (lf 581639) (lf 136355548954736) (lf 581639) (lf 581639)) (lf 1466419) (lf 123709622509721) (lf 3440993)) (node (lf 954862087250813074) (lf 136901614297241) (lf 7047274567) (lf 10469269532)) (node (lf 86871821664394) (lf 1679555) (lf 64329148424243) (lf 1015843)) (node (lf 56628540153895) (lf 925793) (lf 3178789) (lf 737347))) (node (node (lf 5033517067) (lf 12416622771) (lf 9150593986187708924056) (lf 3342701)) (node (lf 100615582834835) (lf 1414163272303001626) (lf 13282160193960349040680) (lf 136349911810076)) (node (lf 157232243359766) (lf 127008023060679) (lf 136355885383860) (lf 136351119769646)) (node (lf 7046766631) (lf 7852433491) (lf 3408183) (lf 117661569302606))) (node (node (lf 96217938911367) (lf 1396146124410372118) (lf 68725987057741) (lf 3539321)) (node (lf 7895918115861830975622) (lf 106115557138589) (lf 15906463915) (lf 126454441230366)) (node (lf 123708011454623) (lf 113813212455051) (lf 1711436585663037500) (lf 12214829110)) (node (lf 7315234859) (lf 1761367) (lf 3547567) (lf 14362230870))) (node (node (lf 10403111059) (lf 31339772715033) (lf 123709823844512) (lf 10201022488)) (node (lf 1269787) (lf 869298094524989600) (lf 925743) (lf 13825761358)) (node (lf 1466531) (lf 1062970472097464460) (lf 3391755) (lf 13087801408)) (node (lf 97318524477583) (lf 1777753) (lf 3293523) (lf 136354475212896))))) (node (node (node (node (node (lf 1204359) (lf 933989) (lf 1204359) (lf 1204359)) (lf 96218677297294) (lf 66526426882073) (lf 3539287)) (node (lf 14161436819) (lf 66524816023593) (lf 860261) (lf 117657945423896)) (node (lf 32437673615379) (lf 1597507) (lf 1974385) (lf 15033172003)) (node (lf 1417379) (lf 13893189830) (lf 3424537) (lf 12885729344))) (node (node (lf 11208351879) (lf 92487031301390908245950482) (lf 123709622493337) (lf 3195235)) (node (lf 47830836387863) (lf 136902151184553) (lf 128108608643271) (lf 105563585773596)) (node (lf 1279072875734867994) (lf 1745101) (lf 2007157) (lf 11677491246)) (node (lf 100616656707719) (lf 63228026216531) (lf 3309863) (lf 1876163))) (node (node (lf 10403045515) (lf 12416622741) (lf 1558296054712582170) (lf 3424627)) (node (lf 100615582834823) (lf 35738222026797) (lf 136904835915945) (lf 100066161770526)) (node (lf 157232243359766) (lf 7896134315035445444742) (lf 1693419988130267192) (lf 13087719478)) (node (lf 15637815465) (lf 7852433429) (lf 3391803) (lf 126457662455886))) (node (node (lf 927828394254614662) (lf 101167352135846) (lf 123709890863261) (lf 3416479)) (node (lf 48929945346069) (lf 1581121) (lf 1941613) (lf 11678277678)) (node (lf 864779649745649816) (lf 6241755211) (lf 3195139) (lf 14362001466)) (node (lf 15906218155) (lf 1540279456911376406) (lf 3293509) (lf 1876058)))) (node (node (node (node (lf 1335435) (lf 1015909) (lf 1335435) (lf 1335435)) (lf 132503030849705) (lf 66526963769369) (lf 3440987)) (node (lf 29139004497941) (lf 101717107974297) (lf 1908965) (lf 15369175064)) (node (lf 50031738740763) (lf 811075) (lf 132507057856689) (lf 15436374118)) (node (lf 1876137) (lf 6510207053) (lf 3490077) (lf 12885835840))) (node (node (lf 13356032135) (lf 98968060313746) (lf 136904298930329) (lf 3178857)) (node (lf 47830836371475) (lf 9150449853405433594008) (lf 127558852821158) (lf 117658213859356)) (node (lf 6936696433977169445004) (lf 1630279) (lf 68727329415253) (lf 11677679662)) (node (lf 127005338427527) (lf 117661972979906) (lf 3440943) (lf 16107724912))) (node (node (lf 13624369291) (lf 9002857885867424759956) (lf 53332555817037) (lf 3342709)) (node (lf 118208171532435) (lf 68723570860085) (lf 9150634525732254580904) (lf 13087522846)) (node (lf 87971601760398) (lf 15638012103) (lf 136905574121688) (lf 123157516910646)) (node (lf 32438747504683) (lf 14295916693) (lf 3522875) (lf 13825441870))) (node (node (lf 1812127763) (lf 1515577) (lf 6510321753) (lf 3383707)) (node (lf 119309428072601) (lf 21475369020) (lf 16175177933) (lf 1335354)) (node (lf 1335331) (lf 7315628109) (lf 3350935) (lf 1876026)) (node (lf 12684992653) (lf 119311441649815) (lf 3342663) (lf 16643981402)))) (node (node (node (node (lf 873787397950750854) (lf 136354877866086) (lf 873787397950750854) (lf 873787397950750854)) (lf 864788446912544936) (lf 119311441764505) (lf 3318163)) (node (lf 99516339626131) (lf 136902151184567) (lf 7047274595) (lf 136349643374616)) (node (lf 87421711769747) (lf 1859779) (lf 16175169712) (lf 1335410)) (node (lf 1026919682631073954) (lf 925775) (lf 3440927) (lf 13826023502))) (node (node (lf 1138699) (lf 7852171315) (lf 9150593986187843240088) (lf 3178861)) (node (lf 47832447049751) (lf 33539064487979) (lf 1908841) (lf 126454307012636)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 112434528969722038816768052) (lf 126455514972206)) (node (lf 8486322021408760414342) (lf 1744981) (lf 3326259) (lf 16644595832))) (node (node (lf 96217938911371) (lf 1396146674501828646) (lf 68725718605901) (lf 3424633)) (node (lf 118209782210711) (lf 68723839311925) (lf 15906660523) (lf 123155906297886)) (node (lf 123705863954589) (lf 50033081278475) (lf 1121530463204868280) (lf 131953610063926)) (node (lf 11745452171) (lf 16443482325) (lf 3440961) (lf 15369683030))) (node (node (lf 10134659219) (lf 35737953558569) (lf 123709823844512) (lf 10939990040)) (node (lf 972878684850667668) (lf 106115557171361) (lf 1080994217999302828) (lf 1335363)) (node (lf 811043) (lf 15906611405) (lf 3547567) (lf 16643981370)) (node (lf 166029410254886) (lf 118761685926038) (lf 3342667) (lf 126458870415456)))) (node (node (node (node (lf 2617434119) (lf 16107143280) (lf 2617434119) (lf 2617434119)) (lf 32439284441139) (lf 136903762043081) (lf 3490145)) (node (lf 954862087519248530) (lf 106115288703129) (lf 7047274535) (lf 10940022812)) (node (lf 1286173) (lf 1745091) (lf 1666395641519816786) (lf 1335420)) (node (lf 30239724199943) (lf 1513271053890732108) (lf 3195173) (lf 1597530))) (node (node (lf 1197998185629564939) (lf 12685058227) (lf 51133398278171) (lf 3211631)) (node (lf 118207768879251) (lf 1414163272302936090) (lf 136905372803303) (lf 10469998620)) (node (lf 157232243359766) (lf 127008023109831) (lf 134705476960436) (lf 11677958190)) (node (lf 11879653543) (lf 5704933397) (lf 3424567) (lf 13825163342))) (node (node (lf 113810124955783) (lf 101717107957911) (lf 68725987057693) (lf 3187075)) (node (lf 7896026202252887867526) (lf 106115557073053) (lf 1859787) (lf 131951999451166)) (node (lf 106113677893785) (lf 13758980235) (lf 1711436585662906428) (lf 12885426234)) (node (lf 7315365933) (lf 48934106587159) (lf 3178821) (lf 136353804124246))) (node (node (lf 12013723795) (lf 66524279136297) (lf 1859683) (lf 105563317338136)) (node (lf 32437673631771) (lf 106115490054320) (lf 843855) (lf 14362001443)) (node (lf 1859747) (lf 1695823) (lf 3178773) (lf 113262583201856)) (node (lf 96218744414351) (lf 53332287348821) (lf 3359063) (lf 15033401440))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20743fe83930f99 0x13e427d87c6904f 0x204c27e87369053 0x13e428087389057) (w 0x19bc2c9482b9056 0x504417c5d3105b 0x16be32c85ae9063 0x1a42419c0490711)) (q (w 0x19bc2e94835881e 0x20e641782ee906f 0x20743fc840f0d25 0x20f608781409077) (w 0xbc42edc5770bb5 0x205c41a87f6907f 0xbc42ba85d8906b 0x196432b48418b32))) (q (q (w 0x151c422c5d71087 0xe2a424c2f1108f 0x43c3b5484b804a 0x1086210832c909b) (w 0x213e0a2882d0ca5 0x195c428c6590c39 0x12e625c854490a7 0x21563f4810f0ee1)) (q (w 0x51442bc82d0c31 0x216e337865290b3 0x204a2e2c66f0b89 0xe7436f485d873a) (w 0x15c42eb82f090bf 0x175a430c5490cae 0x216c2dd48638cb2 0x2196197838690b7)))) (q (q (q (w 0xe1a433c26f04d1 0x70c2684869867e 0x21b6025838a90d7 0xe22437c5750cb5) (w 0x15dc2cd4871808e 0x43c43ac14310e7 0x20741ce87fc90ef 0x21ee1ce87ea90f3)) (q (w 0x1ae243ec0270715 0xe3243fc7eb08a6 0x2dc41e4881865e 0x221616486b89107) (w 0x1dca443c32f0715 0x222e3b58889873a 0xfe2446c0a104d1 0x43c0a1488f8192))) (q (q (w 0x16ce32f85b29123 0x95a449c0d702a1 0x12ac267489584f6 0xd741c34897869e) (w 0x226e16582ea9133 0x8b244ec0a50289 0x17142e9422d847a 0xbb4450c2bb113f)) (q (w 0x5740a748a38596 0x57c0b08784914b 0x22a60b28478914f 0xc6430a86510bc5) (w 0x6b425748ab88c2 0x22be2118554915b 0x22c6177882f0289 0x186a459c42d08f5))))) (q (q (q (q (w 0x53a45ac6650cce 0x18c3de48b7818a 0x22e60a5814d018a 0x5a45dc0630299) (w 0x3ca45ec79b0e02 0x1d2245fc41d018a 0x198a460c72100c6 0x188430f48c38af2)) (q (w 0x155a462c5d90c3f 0x124c40682a9085e 0x8541824557891e 0x23262b885be918f) (w 0x17522c9c8c30b25 0xbbc465c6650cce 0x233e337860a919b 0x15d42e648d18c32))) (q (q (w 0x171e33385c691a7 0x234c30848d58b2a 0x1e7c382801691a7 0x235e46786628e0b) (w 0x236638f87bb002d 0x1bce3be86f3002d 0x1c2638487a3002d 0x1bbe3b186ef002d)) (q (w 0xb9246dc1170232 0xc0418288dd83d2 0xc642b785e891bf 0x7b418148e18b4a) (w 0x108620b842091c7 0x16c2472c1ad0401 0x56c45f45738ae6 0x1c2402c87c08b63)))) (q (q (q (w 0x1f040318730917f 0x16ee33785ba91cf 0x1522437c86f0a91 0x16ec2e948e9908a) (w 0x1702476c25b11d7 0x166412d88ef8aea 0x23ce32c860291e3 0x23de1f388f58b2e)) (q (w 0x194c2ffc66f0bfd 0x23ee464859691f3 0x1bae3a386eb002d 0x23f614a80c301e1) (w 0xc0a437c86f0c09 0x9ec3ef48ff8412 0x9b2480c7810e96 0x100c3ad4903835a))) (q (q (w 0x1992482c74f0e96 0x15d42cc49078cce 0x242621185528aeb 0x1d3c3c2827b0ff9) (w 0x243602c814c9217 0x80a487c209032d 0x1c040cb491180c6 0x177c18c47018fae)) (q (w 0x204438f81969227 0x245627e881e8e3f 0x245e36f84fb0da1 0x246627e85010979) (w 0x1e3448dc4fb0efd 0x60c2b785a4923b 0x169602b814c8adf 0x243a48fc0bb0295)))))) (q (q (q (q (q (w 0x2314177490f841a 0x5e40be826c9243 0x249602b81509247 0x249e188831507f5) (w 0xbfa494c06302a1 0x171c2de492b8422 0x24be12e82bd125b 0x24c633c80630d09)) (q (w 0x1804499c6670c19 0x4f249bc445126b 0x12fc40f493991f6 0xcfc1c5493b9032) (w 0x16063308580927b 0x207a49fc8730279 0x1f624a0c73f0422 0x12ca4a1c7db097e))) (q (q (w 0x1ce24a2c1a50986 0xe2a4a3c737097e 0x16bc2df494980b6 0x16fe13785528b5f) (w 0x155412681c7032d 0x11e24a5c1e90aa6 0x2536031838906e2 0x99a4a7c2130605)) (q (w 0x252c4a8c17902fa 0xc142a0842f0aae 0x155e14a81650602 0x92c1ec812d013d) (w 0xe1c0258064825b 0xc441a5494b8716 0xc4c1b8832c92a7 0x99a4aac479070e)))) (q (q (q (w 0x23dc0a24957847e 0x1eac27c87ae92b3 0x11dc03b812c92b7 0x243a096c0fb01f2) (w 0x243e4a881ad12ae 0x92c03c812b013d 0x23f4096814b07aa 0xa540b283010186)) (q (w 0x4ae0d684b2813f 0x1b42096c1ad040d 0x1afa47ec6dd09fe 0x1ada4a8c2cb0592) (w 0x1dd24abc7710592 0x1e3a4aec6bb0592 0x1de24afc783074e 0x1cfa4b0c6a505b6))) (q (q (w 0x1dfa4b1c6a105b6 0x259e39289658a06 0x25a618883170969 0x82c28b81e70401) (w 0x25b6420814492d7 0x1b9e3738729002d 0x248e4938923002d 0x25be3de84ff0fb1)) (q (w 0x1bf63cb86fd002d 0x13924b8c20b0a31 0x13ce1ad81d509e6 0x25ce19684f50a21) (w 0x105c4bac3ad07ed 0x6d60bc81b4882f 0x8124bbc243045d 0x1ada4bcc1a3041a))))) (q (q (q (q (w 0x25ee3b886dd01fe 0x25f624784930aa1 0x1cf24bfc3510a31 0x1f8a4c0c72d0806) (w 0x260e35987ff08b2 0xaba4c2c3430715 0xac2157c2b3031a 0xbc2159c18b0322)) (q (w 0x196432349878ba6 0x190a4c4c5c90c8f 0x262e2e9866f8cde 0x144a4c6c4e70a2d) (w 0x72428c498f89ce 0x264e1a0838a9323 0x265606281530295 0xe1a4cbc1c5042d))) (q (q (w 0xbb24ccc3110626 0x26762af899b9196 0x190a4cfc6670b79 0x91417246439186) (w 0x157c2b886689187 0xb41c545718cae 0x268e48386549343 0x2696176889f0579)) (q (w 0x158a2d7c5af04ad 0xc2ce89a78cbe 0x12dc2a349a98306 0x26b620785489357) (w 0x19124d7c5290dc5 0x139c28846458cce 0x4f62ba813c9363 0x1b924d9c5d305dd)))) (q (q (q (w 0x158c00149af935e 0x84428c45638aca 0x26d6017838a8acb 0x9724dbc5290a45) (w 0x152a4dcc2bb125a 0xb2c17749bb90b6 0x26fe466855e937b 0x270613c827b0d2d)) (q (w 0xbfa4e1c89f057d 0x6344e2c21505ca 0x15dc2e749c78316 0x173e14089ac8aef) (w 0x120a4d6c0630711 0x198a241c17f091a 0x17c0a749c98b8a 0x27361cb87f89397))) (q (q (w 0x1f224e7c27b05e1 0x214c2a549d1873a 0x6640e6820693a7 0x275e496825693ab) (w 0x1b2a4ecc39d0d25 0x9ec3db49db84f6 0x88c29249dd8efa 0x134024814c93bf)) (q (w 0x278e4e887c093c3 0x9624f2c337070d 0x9624f3c2ed11d6 0x27ae05289e99272) (w 0x24b415d49ed8502 0x78c0f48202925b 0x27c60df820293df 0xbfa4f9c2230579))))))) (q (q (q (q (q (q (w 0x130428849f58526 0x27e60b6814a93ef 0x206a431c86305d9 0x197c2fd49fb873a) (w 0x197c2f845fb8bbe 0x27f629487ce8be3 0x27fe02f80630dcd 0x72a500c4b70961)) (q (w 0x87413441cb869e 0x281614087909407 0x281e02f802b02a1 0xfdc19b84130659) (w 0xcdc1fc4a0987f6 0xf2c23a4a0b8832 0x282c504832d0792 0x283e1cb878c941b))) (q (q (w 0x28460da81c104d1 0x1a9a509c33f0719 0xbc1fd4a1585aa 0xf441964a178056) (w 0x286e0c8821a9433 0x144428b81c7099d 0x104c20c832c943b 0xa041358742943f)) (q (w 0xd041fd4a2184de 0x28960ab84789447 0x289e1fb80850235 0x1832514c42b0659) (w 0x62c15a499f933e 0x28b650f83f89457 0x14fa517c3cb0659 0x28c62a785550492)))) (q (q (q (w 0x1522519c6670c01 0x28de2948a35880e 0x133251cca1f08e9 0x28ee2a785530392) (w 0xe1a51ec1d7040d 0x7c44714a3f8622 0x2906031838c91c7 0x5a508ca1104d9)) (q (w 0x11ea33bc6830cee 0x9141814a438836 0x198c2b04a45860a 0x269c2ef45798af2) (w 0x26a24d3c3190006 0x5a110c21f0442 0x7141584185830a 0x28c2523c3030602))) (q (q (w 0x11ea524c54f0926 0x292e19083270872 0x29360a6807d1149 0x1aba470c8e10305) (w 0xd2a527c7d1020a 0xd341a341cb8396 0x2486490847094a3 0x1ce2529c059029d)) (q (w 0x10844474a55872e 0x295e2028470911f 0x50452cc85708e1 0x2976053814094b7) (w 0x165252fc22b04d1 0x267c12c4a618cce 0x267e1d38223088a 0x512531c41b07ed))))) (q (q (q (q (w 0xbb2532c25911f6 0x23a41764a6785b6 0x110c2bc860a91d3 0xfc41f783da8af3) (w 0x29a610a851287b7 0xc02535c4bf0a31 0x29843064a6d82be 0x43c223883d14c3)) (q (w 0x10b4213832c94df 0x29ce14482f094e3 0x502514c4251451 0xcfc1fd4a7581fe) (w 0x29e6228844694ef 0x252a4f8c9f1040d 0x21c253dc38b004e 0x23442384a7d809e))) (q (q (w 0x192253fc44511a3 0x2a06308851f0c42 0xd642b685d10bed 0x23bc3024a838006) (w 0x2a161ca873091df 0x11c247dc8fb04b1 0x512301c60310a2 0x2a1e1f2885191ea)) (q (w 0x23de05b88f70281 0x2a260d484c3095d 0x11c22f4c5e90631 0x2a2e33286670c36) (w 0xf9a04dc09b01ed 0xe22332c6651466 0x1640a84a3380b2 0x2a3e4658560951b)))) (q (q (q (w 0x512548c2cb05da 0x18122ccc6210b32 0xf5c23a46058c42 0x2a560ad847a9527) (w 0x1a822e1c5dd0b85 0xb41fb4a9785aa 0xa41c34a9987e6 0xa742a94a9b8712)) (q (w 0x2a7e16a82bc953b 0xc02550c02d0719 0x218c32b4aa382ca 0x11d2431c54b0caf) (w 0x170c12e4aa587fa 0x2a641a483f2954f 0xe1c54d834a9553 0x2aae20d8a3a8697))) (q (q (w 0x6d2556c41b08e9 0x2abe13382690056 0x1cc2558c3970e55 0x502559c739073a) (w 0xddc23a4ab5816e 0x189432f85de956f 0x71413545df8632 0x2aee47983e49573)) (q (w 0x155255ec08104d1 0x2afe26384af0382 0xc62560c1a9095d 0x186423845e38bc6) (w 0x234646884429587 0x12b4257802f068d 0x2b1e1a184b4958b 0x21ae256886b0969)))))) (q (q (q (q (q (w 0xd2a564c4bf0a9d 0xd6c1a54acb86aa 0x1332567c32d159b 0x31c1344ad18386) (w 0x17742cd814495a7 0x2b5608784468b37 0xfcc1fd80cb0879 0x179e2f3831895af)) (q (w 0xbb256cc15d08f5 0x17ec18c4adb8512 0x2b7625b85108bf7 0x182a308c6210c21) (w 0x2dc12c460b906e 0x2b7e16182fe906f 0x11ea570c3fd08f5 0x1512571c47907a2))) (q (q (w 0xcfc1f94ae5896e 0x2ba64e4855e95cf 0x53a575c4bf0a21 0x23a2576c14b008e) (w 0x16540a14aef8512 0x1836306866715e3 0x1a840808af3888a 0x2bde14b855295eb)) (q (w 0x8ba241c3170905 0x5e40d9422f82fa 0xec618a83b08367 0xd1a29fc4930a7d) (w 0xc541d943478622 0x7660bd81d88767 0xed21d7c315075d 0x5e40db43b5862a)))) (q (q (q (w 0x225e2478896836f 0x14f21a4c3110691 0x123c266453d8926 0x134624784d0899b) (w 0x133a27bc49109ed 0x5f411644cf891e 0x25de0be8976845b 0x29424ffc05913fd)) (q (w 0x5cc0e94a518622 0x12f624384bc83a7 0x14e21acc30b06b1 0x122c29b45398916) (w 0x8a60ba82288a6f 0x892113c175044d 0x1224276422582ea 0xea618683a889db))) (q (q (w 0x6821d5c30d0755 0xc2419a41a182e2 0x12060bb8480866b 0x105a48cc4871231) (w 0x15c51e4417817e 0x243e17a890e947b 0x72a510c2891441 0xc2c54141cb8622)) (q (w 0x28264938a089507 0x283257cc32112a9 0x64c4b94a0d924e 0x15ae2b5800292e7) (w 0xa2b6c56d0005 0x15a400145678ace 0xfe2be803e8007 0x60a2b4c59d0305))))) (q (q (q (q (w 0x16840c1457d8b3e 0x60e2d181828b3b 0xc6211dc5b90475 0x179418c459f8bc2) (w 0x141631f85048633 0xfa2c6c6670b19 0x199c11d403f8cce 0x161e32c85868477)) (q (w 0x163a2c4c6210b11 0x17742c8458f8c42 0x168632f86248b23 0x189a2d1c65f0bd5) (w 0x19842f945b98cc2 0x159e33085668bbb 0x167a2bec6610af9 0x1944314459f8cc2))) (q (q (w 0xe32880028bc3 0x178a2cec6510b39 0x190418c45e38ca2 0x179630b85f88633) (w 0x15aa2f5c6170bf9 0x185c2f3456b8c2e 0x16b62e885ac8bcf 0x15b22dbc5d10b6d)) (q (w 0x5e400b456d8ba2 0x6260c4801682f3 0x5a0bfc17f002d 0x5ec00b416f82de) (w 0x5f60be801682f7 0x5a0c3c187002d 0x1b0c00b45d18dee 0x17e638780168be7)))) (q (q (q (w 0x5a2fec717002d 0x1a7c00b46178e26 0x5e38d80168c43 0x65a004c009032d) (w 0x4c0cb400f801e 0x65e37c81968027 0x1206242830f0901 0x5fa312c1c3112d)) (q (w 0x1bd40b7417f862e 0x174618385d082df 0x17ca0cbc7a7032d 0x1eac2fc45f38d9e) (w 0x17f63d985fc8bf3 0x188230bc7af0c2d 0x1edc00b46218d56 0x189e1948af8802f))) (q (q (w 0xbba314c31112e5 0x171c15e463f8bb6 0x1c9414b87208c83 0x19660828a9e8ca3) (w 0x8b232fc0d70e41 0x240be422d84be 0x43c52e4661801e 0x1a7e23384788ccf)) (q (w 0x11e2361c9bd0e49 0xb2417646f58896 0x111408286a08def 0x145a37cc44b08ce) (w 0x294532470f86ee 0x19b42c881268e27 0x238238bc1050abe 0x17ac2da44bb8976)))))))) (q (q (q (q (q (q (q (w 0x157a1d5c2270756 0x17ae2258467152e 0x1c6e00380811421 0x1e9e2a488f907c9) (w 0x2992320c6410b29 0xb642b74897816e 0x23861aa838885b3 0x111a4b9c96305dd)) (q (w 0x1164082856111ae 0x197c3624a9785aa 0x34c066817e8cbf 0x2be61658ada953f) (w 0x158257dc63f0c25 0xe8453b48cd919a 0x2bfe53d84b295fb 0x152a580c56d0c59))) (q (q (w 0x12dc581c2f1108a 0x174c44d4b058a22 0x4c00486e6960f 0x1c08d4b09801e) (w 0x1a840808a5c9617 0x2c360b281630cf2 0x111a306c60d088d 0x8744334b0f95f6)) (q (w 0x144427388cc9623 0x101c55d48cd897e 0x9bc56f4abb8b2e 0x34406c86e695bf) (w 0x2c560df82669627 0x2c5e28f86430ab5 0x111258cc4e70ab5 0x24d41f24b1b91ae)))) (q (q (q (w 0xe9c20380a7088a 0x1e9e05587a6963b 0x2c2258fc26f0601 0x2c8639a82a1054e) (w 0x40452e8a610889 0x5740b286c50cf2 0x26364c685609647 0xb540828b1b0abd)) (q (w 0x1cb41d387231637 0x1cbc23286a10896 0x1cfc39d873d0a52 0x2c963948735065a) (w 0x196411181470cbd 0x157c33688730aee 0x14a439182d5020a 0x2c941fb865f8142))) (q (q (w 0x1a841e583d10896 0x1cec39e872f08ca 0x1ca439a832d0e7e 0x88c1758650964b) (w 0x184c2ed85770cb2 0x1c8c16a8105088a 0x112c1d3865184de 0xe2a593c6a10e7e)) (q (w 0x2ca6025800512a6 0x1cbc2328b270e59 0xf5c59285530e76 0x1ca439a832d07a2) (w 0x196428e8444964f 0x2b9c5584b2b8abe 0x2ac639a87391476 0xbec596c4f10a2d))))) (q (q (q (q (w 0x14742af4b2f9642 0x17542e289070cb2 0x2cbc39282ed0ba6 0x9bc391865105aa) (w 0x112c5938ab108f6 0x1194350873f0796 0x2c942a9873b0e5e 0x1cd419683d107ae)) (q (w 0x2ac623a86518e52 0x26fa592c22313d1 0x26fe294845905b6 0x29c55d4b278e4a) (w 0x1b141d38b0d1577 0x2c360b2867902ba 0x5e2597c0ab07c9 0x8744464b31804e))) (q (q (w 0x19463288478911b 0x15223d3c2810f4d 0x116416d85718ae2 0x149c28f4b338a52) (w 0x2cde2f38632966b 0x2ce620380a7150d 0x17fc36280a707c9 0x13b42f3863a9677)) (q (w 0x2c065808480967b 0x1b9a59fc4a30a3d 0x174c5394b418096 0x22da5a2c82d1687) (w 0x34c0a74b4782b6 0x2d2e4d0814e9693 0x197e39f84590cbd 0x53a58dc4591635)))) (q (q (q (w 0x7a410c4b4d8142 0x52a5a7c3050602 0x2cea5a8c0fd0142 0x1524350865302ae) (w 0xa241d385291666 0x1cbc58687250e7e 0x109c39686790ca2 0xcb455883fd0826)) (q (w 0x1cec39e87290e6a 0x15b42f783348ca3 0x2cce1d083f68bdf 0x154a59dc4f10a25) (w 0x4145954b538a4e 0x10945584b2b88b2 0x1ca439a832d0ca2 0x40422c84448ca3))) (q (q (w 0x1c6e043871a9563 0x2d560b08b390cf1 0x2bd6350845915e9 0x2bd41d0865f07ed) (w 0x2b6458686c50e5a 0x119c35089bf0e4a 0x194423d873f08ea 0x197e39d873d0e5e)) (q (w 0x110a56cc6470c1d 0x1e404e4a819502 0xfea57ac139026a 0x2b742a24b0d8052) (w 0x179a56ec60f1086 0x1204221862b08aa 0x19bc1f0851f070a 0x12542a286530bfe)))))) (q (q (q (q (q (w 0x2b742888a1d096e 0xe9c294836309de 0x15144d185ea95bb 0x1ce428884b70e46) (w 0x11e4294837709f6 0x1cec39e872b0ca2 0x17ae32f873f07fa 0xf82584c7351611)) (q (w 0x2d5e30788f30706 0xe9c5ab83810885 0x2d6606283f696af 0x11c25adc47f0a49) (w 0x2041d94b5d8c3e 0x13b25afc3f907e6 0x2d862ad855f03be 0x12b231cc63909d9))) (q (q (w 0x26c25b1c33d0982 0x26c62a2855b096e 0x14425b2c4810a41 0xbc43924b67869e) (w 0x147c03a83a896d3 0xb7400743a98a42 0x2db6545855e96d7 0x2dbe17688c508e1)) (q (w 0x18ee2f3863b16c1 0x6821d4c5fb0751 0xd3c25745fb8b4e 0x2dc0a24b71896a) (w 0x2dd6164892096e7 0x9a25bbc34507f1 0x2d543624b798106 0x58c23c4b5582ae)))) (q (q (q (w 0x134c1a684ac96f7 0x1ce4260851108f6 0x17ac27f84fb0e6e 0xe9c58d86a116aa) (w 0xdfc39d85290e5e 0x1cfc1ca87310e7a 0x14425aac7230e5a 0x13bc5824b199632)) (q (w 0x287c20e86790512 0x1cd4394847507fa 0x1cf41ca873116aa 0x11ea5bec72514aa) (w 0x2d7a2f5c5eb0832 0x1cda5bfc323067a 0x197c5bf8b8189fe 0x2d541bf85eb08e6))) (q (q (w 0x2df65be83950e62 0x26c648388431361 0x4040a185950b2e 0x1a84362872f08b2) (w 0x14a423c816302ba 0xff439e873f0e76 0xe543988b7d0cbe 0x2e0c23985ea9707)) (q (w 0x1cc45aa837f0cbe 0x58c23545eb872a 0xc8c20c847508f6 0x2df45aa85eb0642) (w 0x17ae52a83950e62 0x16a62ce85a903a5 0xfe232fc0d516ed 0xa5c17f4b5581aa))))) (q (q (q (q (w 0x2e0e45a856096fb 0x12bc256802f0365 0x9ac11e822e970b 0x34c0d88b8784da) (w 0x1b9e06786e69713 0x14425c5ca9907ee 0x13241964b8d89aa 0x107c20a832c971f)) (q (w 0x2e4e02681d89723 0x2b125cac4c50959 0xcb25cbc4ad069a 0xc12214c4310852) (w 0xf5c51844318552 0x2e6e25f8ac91733 0x2e7619184c91461 0x2e445cfc4ef0a21))) (q (q (w 0x2e8e15485549743 0x2c245d2c1c50a31 0x14fa5d3c51109e2 0x120459a4ba9849a) (w 0x2eae14d8554966b 0x78410b4bad898e 0x2ec62258474975f 0xc9c51884bf1701)) (q (w 0x2a1439a8b9d0ca2 0xc9c3284b818bd6 0x2e0452a4bb38646 0x13fc27d89469703) (w 0x2ed61b88aac928f 0x2ede266818d0a7d 0x24825dcc4a904d5 0x43c3624bbb8596)))) (q (q (q (w 0x2ee62a68bb8977b 0x29524a3c9470bd5 0x1ca439a8a29173e 0x251c5c085eb150a) (w 0x251e55f8b848bd7 0x50252ac2cb1199 0x198c58c4a85814a 0xd6c1c34abf88a2)) (q (w 0x21961aa88649633 0x13940f0804903b1 0x120c41584ef0a2e 0x2e061ad88690712) (w 0x2e42595c2d51655 0x1cac39a87291702 0xd541c34bbf8bd6 0xf8443284429783))) (q (q (w 0x2b0c5e1c5ff119e 0xe9c39583fd1587 0x1cec2f58bbf0e5a 0xcb25dfc7310e5e) (w 0xcfc2564bc589de 0xe1c1a6834a978f 0x2f2e1ad88689793 0x8401d806f0bdd)) (q (w 0xf941f08443088a 0x2f3606789748bdf 0xcb444886c513fe 0x1ca41c38389066e) (w 0x2e2c3624bcf8e6a 0x29e4221810f0742 0x1b9e37386c49717 0xd645e8c03d0581))))))) (q (q (q (q (q (q (w 0x244c31d85f10a3a 0x43c537844506ca 0x1b1406789fe97a7 0x1c9c39980a117a6) (w 0x2ef25e9c5eb0e56 0xe841d6844513fe 0x24cc4838bd307ee 0xe245e785950b8e)) (q (w 0xe1c19b832d076e 0x1ca439a85eb0e56 0x1cac434873709f2 0x6ca5dec7230bd6) (w 0xe2c25a80251626 0x2c4e19f84c707f2 0x2c245e9c53b0aa5 0x176c36182131642))) (q (q (w 0x145c1968b8b0c26 0x2c4c4158b9d0996 0xd5426f84d906c2 0x1cd43948723177a) (w 0x1cac5c0873f0e76 0x20b444e46c38bd6 0xd0442583f89627 0x2b9c5d3882a9097)) (q (w 0x1554518853b079a 0x1cac39a86c30a9e 0x1b0e5df87310bd6 0x17c648985f106b1) (w 0x12fc0da4b2186ca 0xec5904b8b8996 0x2f0c221844507fe 0x1c9c3998619119e)))) (q (q (q (w 0x2c5a5d3c3a70e56 0x120428585e30a5e 0x17d42ee85e10a0a 0x11141b2803b06b2) (w 0x177639387330886 0x154c13782a916d1 0x142c2ad85e18a4e 0x2b242dc8b348beb)) (q (w 0x17d424a87390a0a 0x233c2ed86470cc6 0x19e42ee86130c1e 0xe9c2f58ba714ae) (w 0x1cb439d873f092a 0x17763988bbf0d86 0x18ea2fac3a711a1 0xe6c39387330bc2))) (q (q (w 0x198c2fa84050cf2 0x184c46783b70bb6 0xd541ad8443065a 0x1ca439f8b9d0696) (w 0xe9c2f5872b0e6a 0x1cdc27c882b0e76 0x2efc36185dd0e5a 0x101459745dd8e62)) (q (w 0x17762ee872e8bc3 0x21a44258b410715 0x51437345f5867e 0xe841fd80a1004a) (w 0x186443988cf0886 0xd541b084710c46 0x1cac19f88690716 0xcd2361c3fd0bd6))))) (q (q (q (q (w 0x1b9e1f283e10042 0x1cb4399c3a71585 0x1cac39883fd0d86 0xfe239bc73b0bd6) (w 0x2b9c19f85f50102 0x1cb44c087328beb 0x1cc439b85f50e73 0x1cec2f5872b0bba)) (q (w 0x17be1d385ee8e6f 0x1cde41587370e5d 0x17ac39586c30be9 0x2b9455f45f58e5e) (w 0x186c4d8861c8d87 0x14a41fe898188e2 0x26c639e873f0e76 0x295e2ad836d0c75))) (q (q (w 0x2afe191833716bd 0x156c3368873179d 0x2e0450e84e709b2 0x1c8c2f5872b0e6a) (w 0x1cf44d8873f0a52 0x17d44d88abf0e76 0x17d639785eb0e56 0x1ce2361c6530d85)) (q (w 0x1cc439787370bea 0x17ac395873b0bba 0x17d619c83868bbb 0x157a39bca030a41) (w 0x214c23847398a52 0x156c4d1854490a7 0x26c6294850b0a1a 0xc02501c3a71785)))) (q (q (q (w 0x193429b4ac3852e 0xaa4536464d8bce 0x2cbe1b88a18962f 0x8e611c83c30c99) (w 0x156a1e1c3610711 0x144211cc5610472 0x193625f886906e6 0x2b3259aca591121)) (q (w 0x13c0a64acd8642 0x263c2b04b41871a 0x2da60f88302931f 0x29a25d3c1550605) (w 0xdc45174a698986 0x17fc46785ee945f 0x2f1a2f7c4710c32 0x88c4f34bbd897e))) (q (q (w 0x114439749e78596 0x177639885dd0e7e 0x2a6a398c1b1158d 0xd0c2594ac786aa) (w 0xf241d94bbf8362 0x2f5620a83b2979f 0xcfc1fc808115cd 0x21403e8a7697af)) (q (w 0xd4e262835297b3 0x2f6e256835110d5 0x2f7626382ab0aa9 0x6ca5cac3391729) (w 0xcec1c54bdf837e 0x2f861d383e48677 0x1c8a5f1c3a707c1 0x1b145f2c0a714de)))))) (q (q (q (q (q (w 0x14a44744be78e5a 0x2fae1d38a8697d3 0x2e0450f4bed814e 0x1cac2ee8bed0e5a) (w 0xff439487350bd6 0x29c5a2814497df 0x1cbc5f7873a97e3 0x55c0b086c50cf2)) (q (w 0x2fbe2ee847508f2 0x1e9a5f9c0cd0295 0x1c8439d8529074e 0x2f9c4ff811717e6) (w 0xff439f872f0896 0x1cb453886790e7a 0xd541c58a29143e 0x194423d834d070e))) (q (q (w 0x1cac2ee8bef08ce 0x27fe39487350bd6 0x2f9e221893507d1 0xd5419b8be50e59) (w 0x17ac39583890716 0x2f9633c85dd0ca2 0x1c01283b307e9 0xfa21fac3371296)) (q (w 0x24cc479844310ca 0xe9c0a285950b2e 0x2ecc1fa872d014e 0x1cbc2f5872b0bba) (w 0x19e45f2873b0d8a 0x11cc0ab81610d8a 0x119c328872f13fe 0xfd62ee8bef0896)))) (q (q (q (w 0x20aa328c28910c1 0x177420d833f143a 0x1b1639a85eb0e56 0x15dc4998b2b0e45) (w 0x2f8c33186070c02 0x1b1439683a71786 0xc843138377065e 0x11ec23c83fd08d6)) (q (w 0x17ac39585dd1766 0x1a8439f872f08b2 0x2f2c415486187ea 0x27fe2f5872b10cb) (w 0x27fc58c84ef0d89 0x1cac2ee8419143e 0x1b1639487350bd6 0x2f0c39285d312e5))) (q (q (w 0x1b1439683a71646 0x17ac39585dd07fa 0x1a8439f872f08b2 0x1caa362c86107ea) (w 0xfd423585eb1702 0x17745d986c508ea 0x27fe46982be92e7 0x1c8c0e686f9020a)) (q (w 0x1cf451884a709ca 0xd2c1c38ab7164e 0x11d423583710642 0x1ca439a8bb30d8a) (w 0x1c944b185eb0e56 0x116443083a71646 0x1cb4350873f0e5e 0x1cec1fa85dd12e6))))) (q (q (q (q (w 0x17761448b0487eb 0x14422f5c3d70659 0x267a362c32d06ee 0x88c49746f98156) (w 0x1ca625f84ac8e47 0x2ea2395c2a70aa9 0x1cbe2a9830107ae 0x14fa39acb8308e1)) (q (w 0x258e2a8886187a6 0x8624b9c45f16d9 0x53a4cfc18d0322 0x71c2684b238186) (w 0xdd402a4b2786a2 0x2e0e08284449703 0x2ece015808102f1 0x1d3c5e1c3950e91))) (q (q (w 0x2fbe1a083f897cb 0x1d5a5fac39d0e9d 0x11445dd4bf7873a 0x2fe620e83f89777) (w 0x1d3a5fdc3970e91 0x2fd43ab4bfd872a 0x13ec27e88c097eb 0x3006144875a97ff)) (q (w 0xbba601c0c50cf5 0x103c6014c058592 0x300e236875b120a 0x26f2603c2d50ac1) (w 0xa245b74a8f951e 0x20e40a14c09881e 0x41c085856c9817 0xb2c4e189bc981b)))) (q (q (q (w 0x424086856a9387 0x119c232832c981f 0xbb2609c4751823 0x1baa141c2c50506) (w 0x30563a98013001e 0x2ff260bc5290a3d 0x194433d4c198856 0x1d0c1ca874f085a)) (q (w 0x140c39083fd0422 0x1d7460c875b0a52 0x14643ac84fb0eae 0x19461a884fb0eae) (w 0x2f7e01381fd17bd 0x12cc5ef851917ed 0x19443a4838b0eaa 0x14425fbc34d06a2))) (q (q (w 0xd341a8838709b2 0x13e43ab86510e92 0x2fc43a14bf797ee 0x1c8446082110d8e) (w 0x135425887550a02 0xe1c28c851117be 0x2fb43ac4bf18e92 0x2fc43ab8bff0d8e)) (q (w 0x19ec3a5838b0e9a 0x28a421684190eb6 0x19443a48bf70e9e 0x1d1c1908351069a) (w 0x25ca328c3fd0ea6 0x11444c04bf185aa 0x114c53f49818a52 0x2ffe0048c1497ef))))))))) (q (q (q (q (q (q (q (q (w 0x1d543a584bf1741 0x1d4c3a384ff16ae 0x1ccc3a44ba187fa 0x2602399c45116ae) (w 0xe143a44c1587fa 0x233c5018be30886 0xe9c2ad86630bfe 0x55c5f686c69833)) (q (w 0x1d2c60c84590d46 0x29c450f84790cf6 0xf442948c150e9e 0x139c277832d0eba) (w 0x19441fe87530e8e 0x29cc3a14c198eb2 0x11e420e81630cf6 0x114422c874f0d46))) (q (q (w 0xe9431d4a738896 0x18dc2d084810a3e 0x1d1c50f836316c2 0x14a43a887450ea6) (w 0x18dc4c0874e8c6f 0x176c337890714e6 0x151432e86530caa 0x144450e84b7092a)) (q (w 0x1d4c2a08c190a52 0x1d64283865107fa 0x2c643a446378eba 0x106c3a784511742) (w 0x1d1c31b875b1722 0x18de3ae87590ea6 0x1d2231dc7330eb9 0x1d54566873389fe)))) (q (q (q (w 0x1d3c5148b9f097e 0xff43a987470c76 0x18ee31b874b0eb2 0x44c3a483850891) (w 0x18ac5ef856b0716 0x11fc2408071096a 0xf9428f85230042 0x17fc467866f17c6)) (q (w 0x12dc24a85450ca6 0x14a42888517143a 0xe9c31d875b1832 0x1d743a086370e96) (w 0xff437487450ea6 0x18de3a687590ca2 0x1d3c31dc4510bdd 0x21ac20a84250e96))) (q (q (w 0x1d341ad84df065a 0x1d243ac83870eba 0x1d5c27c84fb0eaa 0x1d143a987470c6e) (w 0x18de32883fd0dd2 0x80a4c0c2cb0e71 0xf241d84a738416 0x27c40db820696c3)) (q (w 0x306643b86069743 0x1d6c33d8af90e85 0x11e4212842702c6 0x44c5904af987a2) (w 0x1d3c22884450886 0x1d443a283b715f2 0x1a8c2ed83a706fe 0x241c30385771656))))) (q (q (q (q (w 0xff45f186011266 0x18ea590c637065e 0xff43a586e90e8a 0x55c44886c69837) (w 0x306c3a7846708f2 0x2cac3518b21065a 0x21cc2bb8933120e 0x1d2c5f186070c02)) (q (w 0x1d4c3a38755067e 0x18dc197865107fa 0x1d643a0875d06fe 0x106c50e46018e9a) (w 0x1d2a60dcacd09de 0x306c1968a1f1642 0x1d7432887530e8e 0x12543a687590e82))) (q (q (w 0x306e30084f90eae 0x1d2c5c88c150eb5 0x1d4c3a3832d1642 0x1d5c3ac87410ca2) (w 0x306c3a7860109f2 0x145a590c75d0e9a 0x13bc1c484e503f6 0x1d5c3908b2106b6)) (q (w 0x125427c85010906 0xe9c49b46018c02 0xbc103493797c6 0x256605389589643) (w 0x2ff460acb9f1451 0x1d543a98747097e 0x1d2427d875709fe 0x18045e14bfd8c02)))) (q (q (q (w 0x307626d85169837 0x1d5c60fc4ef0a2d 0x28845f44c2189f6 0x10741f782cb0cf6) (w 0x8443a584ab0e86 0x1d4c6108add173e 0x19441fe87510e8a 0x1c8427f87550c6e)) (q (w 0x1d3c5fe875b0a06 0x1d7427d87571836 0x1d243a687590e82 0x2be435146018c02) (w 0xe9c3038b1b0bb6 0xcb450f874b17c6 0x1d643a685290c02 0x1d4c3a3875d0e82))) (q (q (w 0x18dc197865107fa 0x306c3a78bfd0eb6 0x18de0ab814c8c03 0xf82328c0630715) (w 0x10ea390c449126a 0x2ffa21bc4370646 0xa94182443b8ea6 0xb7414f83009443)) (q (w 0x2be616e830095bb 0x2ff609a80790271 0x28725ffc1c3036d 0x7bc02a4c1b86ee) (w 0x10ea098c1310266 0x50a0f7c29f054a 0x4f42e64c218202 0x1b7c1ce86d6827b)))))) (q (q (q (q (q (w 0x2e665cc854e9847 0x28ea612c2230a41 0xfe2518ca31176e 0x145a51dc3f31766) (w 0x9e43454bb78416 0x23b647682f0984f 0x288c614cbcf07f1 0x3543844c2b8682)) (q (w 0x30be03f817c985b 0x23b2618c4e30711 0xd341a44c3384f2 0x30de1fd83f7186b) (w 0x30e63fc83970f81 0x9aa2b2c4bf0ac9 0x5e41034c3b835a 0xc4c5204c3d82f6))) (q (q (w 0x18c4c94a418622 0x3106108816c987f 0x1c125a0c0591681 0x6ca621c0d5019e) (w 0x311625684b50386 0x33c623cbd90295 0x288c1e483f89893 0x17c5a44a238682)) (q (w 0x312e02f89849693 0x52a4ebc9d70579 0xd442594c4d819e 0x1a1c0678676989f) (w 0x314e19f84b498a3 0x9a262ac33f1889 0x6d40c681c1045e 0x163c0934c57970e)))) (q (q (q (w 0x316e15e8c598b9a 0xe2a62ec2230a45 0x25f44064c5f87de 0x318e111825698c3) (w 0x12342478bc71001 0xfae1f5838a98cb 0x319e18784851351 0x2012634c33f0965)) (q (w 0x123c2488c6b8a22 0xd441a783f898db 0xfdc0148c3498df 0x9c5c34c3587f6) (w 0x12d2639cc5718e3 0x185a63ac0270052 0xfda63bc709073a 0x33445e4c79887a))) (q (q (w 0x3406f4c7b81a6 0x31ec0a84c7d800a 0x99c0698c2e98ff 0x268c2ae4c8184d6) (w 0x320e25f84ae9347 0x15c6294840f0ae1 0x313a642c42f08f5 0xd3c4a94c4f8672)) (q (w 0x28a45498552990f 0xd344a94a93865a 0x40c04681249913 0x40e2648510811b) (w 0xf92645c3970ec9 0x3fc3564c8d816e 0x1ae2647c7650da2 0x32463b986df01fe))))) (q (q (q (q (w 0x324e3c6839d0f09 0x11aa42ec85d0fed 0x4a623a847b0252 0x17f264aca670d35) (w 0x325e404800f0012 0x326610682090011 0x326e10682090cc1 0x3c004817b0401)) (q (w 0x3c0048179032e 0x3c00486ee993b 0x65c64e4c9f8ede 0x328602e814e993b) (w 0x187c3244ca38182 0x8040238b30994b 0xe9c53f4b318406 0x32a61ca8764994f))) (q (q (w 0x327264fc013193d 0x3c2f94c9d8026 0x1b6c00986db0012 0x268e4d185469957) (w 0x2400780130de5 0x1743794cad8f12 0x32c61ca8784995f 0x32ce02b805d0311)) (q (w 0xe9c65ac5291635 0x32be02b8cae996f 0x1e1465cc3950efd 0x2d64077814e9977) (w 0x32fe0ad8478997b 0xd1a429c8530a91 0x20c5f9434796e2 0xe9c58d4cc184da)))) (q (q (q (w 0x7140e082009987 0x331e1e583b0998b 0x81a654cca90ed5 0xe744024cc983aa) (w 0x33361ca87ce9997 0x2072667c3950f95 0x334e3e68cd1872e 0x56c66ac3950ed5)) (q (w 0x336602e815099af 0x1afa4e8c39513a1 0x81a66dc45108a6 0x56c0a74cdd8356) (w 0x33861cb861699bf 0x1de265ec0c31979 0xe4c3564ce388b2 0x103c3384ce58d72))) (q (q (w 0x103c3444ce78d7a 0x31bc2674ce98fde 0x33ae4cd873898df 0x1a92645cc8b0ee5) (w 0x6da676c76b08a6 0x80c100805d0382 0x313608b8c4c99df 0x1ffa678cccf0ff5)) (q (w 0x35c4914cf3999a 0x33de0d5826c99eb 0x27364f189d11399 0xcb267cc45114fd) (w 0x4dc0b64cfb875a 0x33fe034815099fb 0x1a12680c3950f7d 0xe543e64d038726))))))) (q (q (q (q (q (q (w 0x1ac422f87f09a0b 0x27f43e54cdb99b6 0x1c7425d881893fb 0x341e24385290a5a) (w 0x2f82684c39d1039 0xe5c34246038c06 0x4cc1bc80549a17 0xe5c3df4d0d825e)) (q (w 0xe5c3e24d0f8fd6 0xc84191846a9a23 0x260e66d89829a27 0xc1268acd1308f1) (w 0x2a6406d4d17854e 0x6bc1024d1987ee 0x9401582049a37 0x83c1058caa9a3b))) (q (q (w 0x348624184e49a3f 0x15442a9835115a1 0xc8c56885549a47 0x3496691853f07a6) (w 0x2e92693c4bf0a25 0xe543684d298996 0x34b610785189a57 0x49a5d2cba50aa9)) (q (w 0x34c62ea8d2f8b1a 0x1846174d3385da 0x814133826b00b6 0x34de68984749a6b) (w 0xecc5af80070691 0x7241a884d09a73 0x114436a454d8a9a 0x34f626384ae9a77)))) (q (q (q (w 0xcb23d3c4070f4d 0xb8a69fc4ef0982 0x99a170c2e10322 0xe9c5f342e3852e) (w 0x1ddc203867c97cf 0x1d6c203867a9a83 0x35160178a3a9a87 0x15526a3c1f10a2d)) (q (w 0x100c6304d49852e 0x101c3454d4b8fea 0x10143fe4d4d8806 0x1a1a6a7cd4d0d2e) (w 0x19ca6a8c7d3081e 0x3346604d53881e 0x90c043822e9983 0x355e1aa89ac9aab))) (q (q (w 0x35666a78d510fbd 0x356e34284050f79 0x22f26aec24304cd 0x190c2ae4d5f9246) (w 0x1a5420287fa9ac3 0x145c0f88c9c9ac7 0x12602482009acb 0x9ac133807f045d)) (q (w 0x35a66a382e49acf 0x32aa07cc0cb01f1 0x8126b5c2df05ba 0x29c423d40498092) (w 0x8541098caa9adb 0x71c0e182049adf 0x35ce643838a9ae3 0x1e5a6bac2a91545))))) (q (q (q (q (w 0x15546ac4d778726 0x10d42a74d7987fa 0xc94249832b091e 0x17de2d685f69af7) (w 0x93a6beca1f08f5 0x157c045821d0a4e 0x171c4838125057a 0x1526bfc2d50b1a)) (q (w 0x360609981390086 0x2e025d9c3151765 0x123c5684b81808a 0x31ee06b8c7a95a3) (w 0x2b720f7c29503dd 0x35346a84add82be 0x2cbe1898b2e9a9b 0x1982517c315145d))) (q (q (w 0x36467b46618026 0x2e761928b9c99ef 0x319a63fc89318fd 0x124469f417782ee) (w 0x189e193862698cf 0x2e22447c00b111d 0xc2c2f84b89800e 0x348e4be8d228be3)) (q (w 0x341a25dc4870975 0x65c3304d078a56 0x34fe20f8abe8cc3 0x2c3264fc76f193d) (w 0x6ac5c34b0d804a 0x360e16d899c9aa3 0x21be5f1852910dd 0xb7404b81171a19)))) (q (q (q (w 0x4146534d0d801a 0x145854d8588a6 0xbc2558bfe9617 0x36261ca86ac9b0f) (w 0x32726c5c28d05fd 0x2bda6c6c293051a 0x33452f4d8f9452 0x364e27182029b23)) (q (w 0x6d26cac23f04d1 0x365e6b3822f000e 0x12442894d99847e 0xd241fc4d9b891e) (w 0x367e012826a9b3b 0x348a6d0c11717e5 0x1441c44da3835a 0x2cc60268b309b4b))) (q (q (w 0x2dc62578b7109a1 0x1b526d3cbc10891 0x36440094da99986 0x3345bc8bf29b57) (w 0x36be29489729b5b 0x30c0a54db185aa 0x36d60df8d669b67 0x15426dbc15515f1)) (q (w 0x17c19d4db9897e 0x32040d581788677 0x3340698c3c9b77 0x36fe12685509b7b) (w 0x3706030805b0be5 0x9a26e1c0611341 0x1ce26e2c5510486 0x4c61e4dc785aa)))))) (q (q (q (q (q (w 0x65c64c800f1b93 0x17e26e5c209041a 0x82464c800f0026 0x1e2c1468dcd841a) (w 0x4c00b4dcf9002 0x20346e8c009001e 0xd1e1a384b49ba7 0x36f449480cd16f1)) (q (w 0x2de652080631b76 0x2c45e8c7b124d 0x1f8c5f087d298f7 0x1f826ebc7fb1bab) (w 0x27da6ecc7dd0a52 0x55c6584ddb89ce 0x377622887929963 0xac26efc3c901ed))) (q (q (w 0x1f406d4de19322 0x3796161892a9bc7 0x2ac446bc8d70abd 0x105620a8af69bcf) (w 0x72c28b84dd070d 0x27d610a89f48397 0x147a6f4c0cb04d1 0x119c50f4deb874e)) (q (w 0x2b8657085489bdb 0x36326f7c4591639 0x14a44084d8d891a 0x325a6f8c80d1012) (w 0x4c00b88d90a52 0x37c66f88009001e 0x5fa6f9c3970f95 0x1234004800f0026)))) (q (q (q (w 0x37de0d68b709beb 0x3c6fcc01302f1 0x14a440d4dfb832e 0x11643f74dfd903e) (w 0x11643f64dff8d7a 0x14a43ad4e018d76 0x350e6a1874a9c07 0xe2251fca3f1791)) (q (w 0xfbc06e41fb83f6 0x38161ca86d69793 0xfec493834d1431 0x101c5f04a1987ee) (w 0x28061978a009c0f 0x3726cfc0271b3d 0x145a704c41b085e 0x3441344e0b89ea))) (q (q (w 0x383e0d682669c1b 0x1462708c6430e71 0x22d439c4e13842a 0x258c6a44e1588e2) (w 0x155270cc4cb1c2f 0x131c70dc55110c2 0xa9c2a84e1d854e 0x388606b8c3a9c3f)) (q (w 0x1482711c22304b1 0xa846fa4e259ac2 0x37d270fc5511c3e 0x11ea713c2910536) (w 0x232c39c4e2982ae 0x3546284e2b85de 0x34c33b4c5187ba 0x13ec4984e2d819a))))) (q (q (q (q (w 0x4c33b493189fa 0x1a3c004868f001e 0x4c004817a9c5f 0x3c00486fc9c63) (w 0x99a719c7c50026 0x3fc3584e358456 0x38e60a188911c6f 0x144271dc4bf1709)) (q (w 0x38da71ec48f0922 0x366c64e4e37821e 0x2c2658482111c7f 0x39060cc81cd0401) (w 0x390e34387130e95 0x391605b80a50d0d 0x3c00980090e11 0x140058d449c8f))) (q (q (w 0x414087869a9a8b 0x392e08086a49c93 0x19f436480a70ecd 0x19ec053874a9c9b) (w 0x1fd47234e4f9c8a 0x394600485f89c8f 0x394e400800f0026 0x96a72ac013192d)) (q (w 0xe40e94e57816e 0x2ac272cc2bb057a 0x7d412d4e5b94c2 0x165c2e388c9057e) (w 0x13bc2144e5d8b2a 0xe9c62e4e5f95d6 0x148c21f855e98bb 0x171c3228907057a)))) (q (q (q (w 0x14dc2db864e887f 0x321229bc237044e 0x123c2a745b782b6 0x1e6c53844938926) (w 0x10743eb86af08ce 0xb6c22c8de6990b 0xa8c1558e329bcf 0x39860248c808557)) (q (w 0x111a515c1911455 0x393c59249ff93fe 0x5740a64e638e96 0x58c4de87809ccb) (w 0x399e1c3834d08f6 0x1b4c734c82d1121 0x399c0ab87d10ba6 0x11ac1c3834d08f6))) (q (q (w 0xe1c196834d08ea 0x1f4a733c7d70f36 0x116c2f34e6b873a 0xb6616b82d89cdb) (w 0x17a2737c5d31379 0x39b222dc45d08b6 0x31c1354e6d88ba 0x39640c081a09ce3)) (q (w 0x388c1118c63003e 0x682739c5c50b76 0x22443e841a1803e 0x39ae73587da9ceb) (w 0x39de13f82750add 0x50248fc117123d 0x11443e84e798142 0x1f746ec8c249cf7)))))))) (q (q (q (q (q (q (q (w 0x39f60a186d2984b 0x148273fc1d70405 0x31d41a34ca5994a 0x1840d5820498eb) (w 0x14844c482ba9d03 0x117433783a89313 0x26742e9840908a2 0x158a1d4c2ed17d2)) (q (w 0x10bc2a9410b8216 0x34f60d28d3c9d07 0xe222cec59d0c71 0x3fc357463989ba) (w 0x3a1e2ed889a9d0b 0x39ca744c4f1176d 0xe42b585a70b56 0x2ec61fe8bb09ce7))) (q (q (w 0x1f746ec8be9133a 0xb2c73489b29d17 0x17342ba88909cd3 0x43c747c2bd1d1b) (w 0x1b4c1658e918fa2 0x1e043b387dd0446 0x3f44944e938e96 0x171471182bd0142)) (q (w 0x22e274ac2230b76 0x3a5e07e8a4f02a6 0x17343088d5714f1 0x3a663e88e97057a) (w 0xaec037801f1ce5 0x17147118c63057a 0x88c17685d30b76 0x174c74a87bd09fe)))) (q (q (q (w 0x7cc37f879905da 0x3a62739c7dd0596 0x3a563ec896f09fe 0x1f6c27d8e990f79) (w 0x1f442288e95119a 0x1a1c2db87d30596 0x1e04739890104f2 0x3a4c3a587dd0446)) (q (w 0x296441e48cd8ece 0xb7c3804e7388a2 0xb7c15287009d27 0x57c56e8303060a) (w 0x3a660cc82009d2b 0xc0c5228d171d25 0xd941d285f09d37 0x29e4222803d0702))) (q (q (w 0x16542e389330582 0x88c3ea84511122 0x3a3a74ec10f0e96 0x1d9c087874b0446) (w 0x83410487009d1f 0x74a74fce9515ba 0x6644dc4ea18b5a 0x26e61018205039a)) (q (w 0x1f42749c2dd1d25 0x3a3e3ee86d31d1e 0x1f4c13781630601 0x3a7c0878e9d1cc6) (w 0xb0c16a86af0fa2 0x1d9c3ee86d31d1e 0x95c0f18e989cc7 0xc0c182826f1186))))) (q (q (q (q (w 0x398e73188cc9d1f 0x28f209ec13d057d 0xb5408d892f0332 0x53c35780a10176) (w 0x56456e88b91d2e 0x22e63de80630ece 0xac25a84e1040d 0x293445280df005a)) (q (w 0x22e41ce87d302ba 0x13ec3ec87bd00c6 0x8443ed8e6309f2 0x233410682090e02) (w 0x1d9c3a587dd0446 0x664050892e9173 0x3a660ea87009d2f 0xac40f88d2719dd))) (q (q (w 0x3a663ed87011d32 0x376421fc43f0fa1 0x10c474787df0b7a 0x1d9c3ee82231d2a) (w 0x3a62747c3030586 0x1ef427d87db1322 0x394631499180c6 0x3f42c788c9024a)) (q (w 0xaec0a885cd0b92 0x26e40e681990142 0x1ef40318203040a 0x1a1c22f82d5072a) (w 0x5540ac87d30d5e 0x26e2072c22302ba 0x3a3c1618991169a 0x3941818305148a)))) (q (q (q (w 0x1d9c3a587dd0446 0x39645c8e63119a 0x316a2c7c0b30ac5 0x22e616a80ff08be) (w 0x233611f823d1255 0x14624c8c82d0285 0x92c07849b997fe 0x26442e94b4d848a)) (q (w 0x398e0138bfe9323 0x1f62174c83105d1 0x114c5c1483189f2 0xef61de85389d1f) (w 0x146229cc5750285 0x43c4c84e958992 0xf5409c4e9985e2 0x174c2e289f287ab))) (q (q (w 0xc040b286869d3b 0x2a8a74fc26f0502 0x26ec6314aa3853e 0x28824ddc199096e) (w 0xa843804a2182b2 0x39607287e09d47 0x1f6c3ec8e7b14a9 0x251a752c4fd0a02)) (q (w 0x250c60a8aeb09a6 0x13f428087db0fb2 0x251e396879b0fae 0x1024240845d0bbd) (w 0x37645f483a9133a 0x1f843ea87990fba 0xb2c3e9872d0a02 0x1f7c48087670fc2)))))) (q (q (q (q (q (w 0x1cb21d4c78101ca 0x1f4c1d485df9d4a 0x1e043f080e50ece 0x1f7c4808e8a8753) (w 0x11d2480c7e10f02 0x24044a18c151736 0x13f428087db0fb2 0x2406396879b0fae)) (q (w 0x145c4bf83770659 0xb2c48083a886ef 0x1d9c3f080e50f02 0x240649682568753) (w 0x2404496c2230fb9 0x24b453249018e96 0x12bc42189aa925b 0x262415d847f0b92))) (q (q (w 0x1d2c3ee8dd90446 0x1cb428087d90ece 0x24040cc87df01ca 0x10fc2de49018ece) (w 0x1f746ec822318c6 0x24040fa87df0fc2 0x39439687670e96 0x172c2b981f6887f)) (q (w 0x1d2c3ee82230576 0x15ce072872d0ece 0x95415d85990b99 0x10fc3b3857304a6) (w 0x157a129c74b0da6 0x19bc276866308ba 0x376461282231c4a 0x18b431e84810fba)))) (q (q (q (w 0x10fc12981cf1cee 0x1d9c3a586ff0faa 0x140427e87e10fa6 0x94e3ef80e50e5a) (w 0x1a1c72782811259 0x9563ef874b02be 0x151a0fbc5af03ed 0x309433786531232)) (q (w 0x18b431a843f8902 0x140437f87d50ade 0x37643f082cf05a6 0x15cc0cd81f68ae7) (w 0x1d2c3b387dd0446 0x94c3ef80e50e5a 0x1abc12a82c3163e 0x1b4c3f0825305aa))) (q (q (w 0x2c020fbc7670752 0x51c61280ad0166 0x17042de85750c8a 0x26a20a3c6ff0f32) (w 0x318c05680b304fe 0xadc3ee814704ba 0x7dc0fa81d10572 0x1e6412982d3059e)) (q (w 0x1d2c3b386ff0faa 0x1cb428086d30fc2 0x2d920fbc7df01ca 0x36e4322862d0a4e) (w 0x9f413785950ade 0x2c5c3438e43113a 0x1abc16182d3059e 0x1f7411187d31172))))) (q (q (q (q (w 0x1bfc3f0874b0fb2 0x1f741118e910faa 0x13f428087db03ee 0x394396874b0ece) (w 0x95a0fbc6d30752 0x42a129c27f0336 0xff4572410b820e 0x112c27384750a22)) (q (w 0x210c33187390aba 0x95615d85c90b8a 0xce45c68a7b0961 0x119c21c8e670982) (w 0x2b8c23d8479190a 0x1f643f086af02c6 0x1f6c28187bd0a02 0x5da13ec72d09fa))) (q (q (w 0x2cc612827504fe 0x24bc3238c63015a 0x7440e785c9028e 0x3fc12a89f303ea) (w 0x1f7c6ec827d05aa 0x1f6c28086d30fc2 0x1f74111872d09fa 0x163a0a3c74b128e)) (q (w 0x84c59640ad815a 0x1d9c0a381f682ef 0x2fc20a3c3a901ca 0x5540ac86af1ab2) (w 0x216c71141d18fa6 0x1a1c0fbc2810b9e 0x9402c88bd0176 0x9f60a5814d0142)))) (q (q (q (w 0x1ce41698e770ae5 0x3094240862d1cf6 0x2324323866304a6 0x1bfc3ea85c90b8a) (w 0x14043ee82230fc2 0x16ec6ac86c28573 0x1c0463187d1053e 0xc0410a821304de)) (q (w 0xb0416181f50606 0x9f407e82b913e6 0x13f428187db0f7a 0x7443ee82230fa6) (w 0x1d2c3f087df1bb2 0x51c3b380e50e5a 0xa8418041d18752 0x84c749870104fb))) (q (q (w 0x293a15cce9b042a 0x84c751457382aa 0x1f6c3ec8a691b72 0x13f428084e70a4e) (w 0x171433185610abe 0x166627e87da8b1f 0x15ce2b98a4f0572 0x163c2b084e71a4d)) (q (w 0x1f6c3ec87d108a2 0x171427e85010cc6 0x1f743e9857313e6 0x55415c8e6a8ae7) (w 0x7442b982d50d5e 0x394396874b0ece 0x7461d481470fc2 0x119c15cca2908f5))))))) (q (q (q (q (q (q (w 0x12022b9c47908cf 0x16be2b4858f8b42 0x19bc1188253184a 0x19b433187010b86) (w 0xddc39c82150426 0x2b8c23c81cf0896 0x13f43ed847b04aa 0x1e6c37f87d70faa)) (q (w 0x37643f087dd0446 0x1f7c3a5850102ba 0x16ec3298ae08463 0xb0c74f815d18c6) (w 0x10fa12ac7dd1bb2 0x15bc31686351bb2 0x3a7c28082550336 0x8c416182d3059e))) (q (q (w 0x1f8437f87d50fbe 0x1d9c39689470e96 0x3941d4814703a2 0x14841de852481cb) (w 0x15bc2d0864f0902 0x393c36941478ad2 0x8c61e8837683a3 0x3a0a12ac1570ae5)) (q (w 0xb2c4ce43778552 0xb2c2288e2a8753 0x1f743ef87670fa2 0x1c021dec7e10fa6) (w 0x104221fc2910536 0x2e3a208c59f0c12 0x13d628b851909ea 0xbbc2e9882d1ce9)))) (q (q (q (w 0x172e3b387e10596 0x26b2304ce6d0c65 0x28f40d6896f06c2 0x83c21f8dab1b76) (w 0xef43cd87d70416 0x39fc6dd463381ca 0x68c3808dab1966 0x18cc596843f1cc2)) (q (w 0x3941de879b0fae 0x39ac39685cb0da6 0x172e050883c887f 0x99c0248d1d185d) (w 0x1f4a319c1ad1876 0x1f8421f81f30bbe 0xef63c08767077a 0x10fe69182431a49))) (q (q (w 0xaf22efc84f0a95 0x171441e864f911a 0x43c17785d3105a 0x1bfe05e88bc8d87) (w 0x1ef2396c1c91581 0x914133474b8a06 0x584343484f847e 0x112c74584790512)) (q (w 0x241c59587390d5e 0x174c2ea85c5119e 0x1f444de87dd0596 0x1e043b387e1077a) (w 0x176c4de46878fbe 0x20b4737488d8cda 0x224412a86d29203 0x1f5c3e88b2b0d5e))))) (q (q (q (q (w 0x241c46785c50f36 0x174c41687dd0baa 0x1f841de8687137a 0x49a12ac7670f02) (w 0x68c6b343bd88b2 0x1e6e2288b348d0f 0xa5c25f8211155d 0x24b629486be8faf)) (q (w 0x34124a1c27b0d45 0x11443f749478806 0xe9c2914989904a 0x251e4a384708a47) (w 0x26a6184830d07d1 0x2ad24d5c27705e1 0x157a47dc0b711f6 0x7a46934ac188a2))) (q (q (w 0x1841034ae183e2 0x362422f8ccc95cb 0x2ac24a3c947162f 0x14043e34b1f874e) (w 0x40452d4b8d8a06 0x2e3e26384b294b7 0x3402612c4050cfd 0x10d2642c47108a2)) (q (w 0x154c2a883d106a2 0x341622886029a03 0x30064e08c010cf5 0x28164e08a050cfd) (w 0x19ca691cc851999 0x36261ee8e4f0156 0x1f2c22885010bdd 0x1f3c3ca86fb0f7e)))) (q (q (q (w 0x38c2712c3f50a06 0x154a718c197001e 0x23d45f04e438546 0x399e2f683349cc3) (w 0x296a735c32f17c5 0x23d45b94a5b88a6 0x39564048e549cdb 0x1f22737c4cb0a21)) (q (w 0x99a73ac50309fa 0x34ec3724e7b82f2 0x39fe22581369a77 0x3a2e35c82db103d) (w 0x3a4635c81010fd5 0x3a6e12e81f50581 0x3a7e3df81050d59 0x1512751c1a91acd))) (q (q (w 0x1552752c48b090e 0x2dc3a64ea7897e 0xc442564ea98fa2 0x2a9c3034eab862e) (w 0x14003811c954f 0x3abe08787409d5b 0x39ea758c1c31acd 0x130c28c4e7b82fa)) (q (w 0x2c1888c449d67 0x162c08a4eb5862e 0x2f42f940038006 0x9ec201854a822b) (w 0x3ade29d8e428b17 0x374a4a1c9430d79 0x188275cc43b04f6 0x3aee00780090026)))))) (q (q (q (q (q (w 0x3c00480130c2d 0x88c1d385249d7b 0x664050825a9d7f 0x444089856a9d83) (w 0x113422785f08223 0x3b0e1d384450892 0x39aa762c4530d4d 0x397c2aa4ec787fa)) (q (w 0x144a72fc29d097e 0x7847184ec983e2 0x1da471c86d483c3 0x22be15488ae9d97) (w 0x3b2a766c8910da1 0x22443724ecb9842 0x3b2c3524ecf8ef2 0x207a768ce391d97))) (q (q (w 0x3b563e78ed3872e 0x3b5e3e788b90d59 0x1d92742ce850ecd 0x3fc09e4ed79dae) (w 0x171c4648e9a9db3 0x185a74dc5950b2e 0x35ac5364edb89fa 0x1b41df85369dbb)) (q (w 0x19645588b2b0abe 0x171c4998907024a 0xb5461085950b1a 0x3c00487048a6f) (w 0x201475e4edf8026 0x1a1420787cc9d7b 0x1faa771c3951dc3 0x43c3bb4ee59122)))) (q (q (q (w 0x1f9c76f4ee78fde 0x39460078e509dbf 0x11c2774c40f0eed 0x293c15e4ee39dc6) (w 0x103c4124a4f8ece 0x3b2c3644eeb8d32 0x3ba6774867c9d97 0x1af2776c0a714e9)) (q (w 0x117c3e74eef88be 0x11446664ef18d5a 0x10143394ef388e2 0x3b8c2288eea9deb) (w 0x1a6420287e09def 0x3bbe77788249df3 0x9aa77bcef71de5 0x308435f4efb887e))) (q (q (w 0x3bfe14988c69dfb 0x1d2a780c4050d21 0x359a3a5c1f31c4a 0x37642af4f03909e) (w 0x10d2782c7e10fbe 0x149c1e9855b1bb6 0x376e25f8db90aaa 0x4bc09a83d90139)) (q (w 0x9a40d880dc813b 0x10d21eccaaf04ce 0x31843304f078a76 0xb7c16e8ede9e13) (w 0x1d9473987be9e17 0x10d419c8a7a9e1b 0x3524121853b04ce 0xa5c6dc84bf1c2e))))) (q (q (q (q (w 0xcc30484bc9e1f 0x5142cb88430a8a 0x1fb478787ef0a52 0x7cc28385010fd2) (w 0x11b405380e307ba 0x182622887e50f3a 0x114430484fd0fd5 0x182605385031e1a)) (q (w 0x208c788cbed0fe1 0x29c42c84710c12 0x23d441e4609880a 0x205278acbe11e27) (w 0x206438687a90c76 0x341440d463b8fd2 0x1aba78bc81f0fd6 0x84c45c82ff05be))) (q (q (w 0x3c6638087e10ece 0x9ac1fd802f186d 0xbfc0f581369e37 0x21cc7684f1d85be) (w 0x18646914ed18c46 0x33a46424d23905a 0x1fc2642cef70fe2 0x21646424ecf9d9e)) (q (w 0x3c7e25583fa9def 0x1fc2790c0e31ded 0x2df2791c779021e 0x20ea792c2131a8e) (w 0xcfc53d4f27873a 0x1d9c6ac879a9e53 0x3cae23687d10fc2 0x3640bf4f2d81c6)))) (q (q (q (w 0xe1c3de4f2f81a2 0x1f6c6bc83930956 0x18641aa8ddb08e2 0x16544168a6f120e) (w 0x1d9c3e8883d08a2 0x1f3a3dec46d0fc2 0x35241fe85031e1a 0xb746c54ddb897e)) (q (w 0x2d3c10c81691b17 0x376c4e842198322 0x352418b8b909bb7 0x2ef625f8bbd0c9a) (w 0x5e4786c31310d1 0x3cc41b088689e63 0x1ef47068ddb1e63 0x2abc171860901c6))) (q (q (w 0xb8c015829703e6 0x1e6c3e847bd8142 0x5126edc7e10ece 0x3641f7894b1a46) (w 0xff405081f31bb6 0x1fc117824315ee 0x1f423dec6090f7a 0x1f843b38d591ce6)) (q (w 0x3cc477b4d2388da 0x3440f98267155e 0x2843de8d2301b2 0x21a2739c0e30c12) (w 0x3cce6298f3189be 0x18a438f84511dbd 0x252c19b83db099e 0x3a4238808b0896)))))))))) (q (q (q (q (q (q (w 0x165c41685870c32 0x13c450e408b8142 0x103c55f880d1ba2 0x22c0a2462987fa) (w 0x3ccc31480a103e6 0x22e29e80a11e42 0x3ccc29ec1f31055 0xa34130808b1dee)) (q (w 0x348c06c8e7304de 0x1ef4050860901c6 0x18a616f8b6a8117 0xcdc1ed8bc51439) (w 0x11c4225894b0622 0x2dae280883487b7 0x3ccc416861907b6 0x11b40f98f21028a))) (q (q (w 0x36410c80a101c6 0x38c23681f31a46 0x6543de80a10c12 0x8bc13182410486) (w 0x22e045825f00fe 0x8fc6cc84bf1c2d 0x2f5478d425f852e 0xff40178ddb14f6)) (q (w 0x8ac57b8db918ae 0x2df410986610486 0x9ac4be81f304be 0x14fa1edc29704d2) (w 0x3c741fd8d0107ae 0x12ac041807b010e 0x5a470b8f09045e 0x10fc2a08b4f0432)))) (q (q (q (w 0xa5c135826912fa 0x86623681f307b6 0xf6e14b8dc51c2d 0x1ef63b28ecd0f7d) (w 0x321431188730a06 0x30a25eac0e3178b 0x3cac691ca77067e 0x29da6ccc2690456)) (q (w 0x36641178f19010e 0x29ea6ccc269043a 0x2f546cc81b5005e 0x38c304821903e6) (w 0x19825eac08b04d6 0xd3421e832b02ee 0x9b404383fb07ee 0xa34796846d170e))) (q (q (w 0x38c045821917aa 0x288c1d9432b8c12 0x3ca40da8007142e 0x3cb419581f3178a) (w 0x38c304808b0432 0x3cb453b89d08657 0x20943cd87ee9447 0x288c29e4bc58eee)) (q (w 0x8645c3826d010e 0xcac07186090116 0x2f561958e749447 0x31941fc8f3117b5) (w 0x12542cc8bd5067e 0x38c304808b0432 0x20c43ed42198656 0x20c46148a169063))))) (q (q (q (q (w 0x8640da8007005e 0x182404581f31446 0x2dfc435408b8656 0x125419f8c6517b6) (w 0x2e1c0d88d5e8433 0x31cc4da8c568657 0x6347514609970e 0x359c0e18e12942f)) (q (w 0x22c511c18d0526 0xa4c0f98a171056 0x3bec557408b8116 0x285a5eac29712fa) (w 0x63470c4bdb8526 0x12ac4a54d998526 0xcfc1fc4dd18362 0x19840048a109bb7))) (q (q (w 0x65c0048df89c27 0x10541d94df9801e 0x1da220ac0871aaa 0x22c6954e1999da) (w 0x2ef65de8f0e9ce7 0x2ef4751c5010db9 0x1b6c071846d03e6 0x217a739ce730116)) (q (w 0x3aca739ce730116 0x18d448c4ecd842a 0xb3c145856f0c6b 0x157c2a2854905a6) (w 0x186c30e89071086 0x1b643608d3b08e2 0x1b844d7840f0dca 0x22c73986e30d92)))) (q (q (q (w 0xa2e27e86de8117 0x39ce56e82df1d79 0x24009817905c5 0xb7c00781970cc2) (w 0xfbc5284ef795ba 0x1e6c3444a51805a 0x1dcc45c86b89df7 0x9a410e839d103e)) (q (w 0x19f477d86989e1f 0x93456180ed1df7 0x36e46a48e1707b6 0x22c77d4f19897e) (w 0x39f67428e7c9e3b 0x21cc0a280a11e1d 0x57c4c184710c46 0x3c7423681f3169e))) (q (q (w 0x3a1650b808b1e32 0x395416184511c29 0x29b416f8f0b0e3e 0x4043b44f0f95ba) (w 0x260c76884709e33 0x285c2368bc51e1e 0x2f160458efb1d0a 0x3a1656e8f0f1ba5)) (q (w 0xf6c12680ed1585 0x12fc6dc8d491c2e 0x25f477b8a6c9da3 0x297e05e8a5e9def) (w 0x295a77dc4bf1a91 0x11444488595120e 0x14a478ec4091e1f 0x1a6434a86970d12)))))) (w 0x141c34686810cfa 0x1e43 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782645162543749576811622776838),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1116972981198831736),(31,1878041729362509835),(36,96768768655499),(69,7121267458051624263705),(70,85837127803408787347546131),(77,7969952807730373927062),(78,465519862336850895076083253388),(79,1013416031312666777),(86,117570471175457090184601610),(114,14362787926),(124,7969961814929762943129),(129,136905372827849),(133,117570471193471488694116358),(136,122407096840672632358789126),(138,55314186107630342338822174),(148,1013428677642911899),(149,1044962120432017583),(150,1040432130981970062),(152,66498447071048940483936394),(158,2213875024314985824278),(163,503638508511097501600358499547805483597858),(183,80273610948643),(187,16174817453),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(193,14905419600110310195234),(194,873791246241448070),(195,873793445264703622),(196,873797843311214726),(203,107214464712872),(208,10847144907794660253719),(217,819750800968704134),(218,1035923583082487942),(219,1035927981128999046),(229,40047658857130336069927056954476511366),(232,7896026205551489368087),(233,1342097980676988938),(236,95669055742090),(240,1026919682966642856),(247,869296444452053046),(251,299616552599018869327990562838),(253,932356185419800747),(268,9150666051479267893455),(272,16616688732438838669006218255830958086),(274,11289668611578937106450),(275,11289920813158069854226),(276,11289920815357093109778),(278,101716839293074),(279,12081062034),(280,8892357585753643434160),(284,63140865398124028221031242144504447042),(285,126034796609696959604080660),(297,11437526291494759424041),(298,14362869846),(303,616566984466045651706327711912),(318,1121502422705283232),(321,1441187618846318617),(325,131951998918686),(341,9187406391946964574286),(343,1116998273120780440),(345,1116994424628682904),(348,9187505493131147100320),(364,123617277192009961460531234),(368,12886450332),(369,1121502422369714342),(372,2398346976348290105366),(396,1805998431794724930),(405,8523220003258792755286),(410,1468229558850871302),(413,113812943659143),(419,8523413693231168536710),(420,1035941177416278150),(421,8486466158039662133442),(425,1121523315305423046),(428,1486230763086635018),(443,1121530462734917785),(468,4612208486566060318776),(469,282276323961615250046836957202),(471,14363033811),(472,117661972979858),(473,14228807826),(474,14363025554),(478,10478313633852252463130),(481,13892698251),(490,66498926925102680015872140),(492,4340891272430838562644104739750034),(493,1121523863517585558),(501,977399330801049742),(506,1425454),(520,297135835857889432578000699416),(522,9187446938638671601843),(523,118211795427475),(528,8412692696941886718105),(532,9187505488733100589209),(536,1121502421899804825),(539,1117015867454570648),(541,819754099772031030),(543,75264487744119317680513191),(557,15053106169082507141186),(563,75264044999739702894657693),(576,23757373539),(577,1884387),(585,16711983320),(604,13872496542763753201752),(605,2454431560583041301546289728946210),(606,1621357445551800360),(614,1080992019110232232),(615,1117020816129196200),(616,1117024664621220008),(630,1639371844329504812),(633,1017927328997957805),(634,75264524628591470422917293),(635,131957301805228),(642,1765472633426133038),(657,13651113095329869389874),(667,2535598333874538718559335266623514),(668,28789956634),(670,16108011567),(671,16443408564),(678,131957033476281),(683,1121520015226888345),(689,14351864145614343323654),(690,1121528813870129327),(691,14499438098204019736582),(692,14315123789751604543522),(693,14942159955973048975366),(694,15089733908562725388294),(695,15089887040847405711394),(696,309521584070576447955929595929),(697,9187505493130475733149),(698,3514655),(699,3547451),(700,37782916774058281973399612),(702,14499591230488700059682),(704,3219733),(707,3449113),(708,3514649),(709,113643491624268673533354039),(710,3416349),(711,26106183779),(712,3547421),(713,3121439),(716,131955757334575),(717,29058392086),(718,277331515718200797126260490274),(719,1769969634775760962),(720,3187043),(721,3187015),(722,788217906391629963),(724,247603725590029681966163705866),(726,3350827),(727,30831298194872739230449698),(728,1013428124329910420),(729,3186995),(731,136904298455193),(732,3219811),(733,3383607),(735,136905573990457),(737,3547447),(738,3383611),(739,3416379),(741,1288112512663248927),(743,13872496542762679066649),(744,80273610948675),(749,3547457),(750,8892393559566422908953),(751,4464580488581227995158),(752,12618009843415447429145),(753,1787984033285242946),(754,3318097),(755,1824012830304206914),(756,1837523629186318402),(757,9039931538342447481026),(759,19109721485375914416294164928947306530),(760,3689727159996663816202),(761,711649014735487006),(762,127007486197961),(763,2711851),(764,1035908187906162790),(765,14905428604010761609222),(766,80273610948722),(767,3383639),(768,14564114486),(769,34760196396652087829258262),(770,3514711),(772,8486434619646251548818),(773,2842945),(774,414381198463459354),(776,3514715),(779,1080944184179867760),(783,3514721),(784,702641815480746012),(786,136355079839911),(787,1013423729370775712),(788,8412584596254762442891),(793,8523269561548874842287),(794,224307418882088),(795,1013397337870123150),(796,130306020827278),(797,8485961694400605773902),(799,29058670652),(800,1292566082363998234),(801,3121523),(802,3416435),(803,3449203),(806,9187564043225576104141),(807,94907466065759236446699543),(808,113812742463647),(811,207262304403512),(812,11585118278274758623261),(815,1040450275608092807),(816,1026919683100868776),(818,1715919842378825750),(819,10551947485560669724697),(823,3383667),(827,684627416971264024),(835,828762948831142057),(847,123708816752797),(865,55617339620467223978008607),(866,72846340947973834312057026),(883,103375185313602399407587406),(885,819735405792378934),(887,80273610948666),(889,864771402066083904),(890,15100805213),(891,1441187618846343197),(892,2332704912893443004169322554933273),(894,927821796849270862),(895,64684283546847403920375894),(896,963869287847886934),(898,80273610948698),(900,1008886590141939808),(903,132505983885488),(905,252231819058208793),(907,37783211921963459849707549),(909,1035943925054292115),(911,98967590600828),(912,27506309415048039130251290),(913,34758831188952051053969430),(916,1121528813870399686),(917,1121523865061171369),(918,1040455771153162409),(919,9187473962985214902432),(920,1040455772629557383),(921,113261912318006),(922,4612172460519632601148),(923,111832427540413526741770338),(924,14020088512500852293692),(933,963883576465227823),(973,4612122917624927969311),(979,4464634531228745654297),(990,157243988492366),(1003,616566985941803192001534238888),(1043,1117024664017289336),(1044,15436726385),(1045,16108011694),(1046,3383583),(1047,2629919),(1048,131956832125014),(1049,113813010866315),(1050,9150621011629736509529),(1051,11437373169657520209951),(1052,19260776508),(1053,9150666047626010296409),(1054,1288079525166702614),(1055,29058670648),(1056,19260776504),(1057,3449209),(1058,3088705),(1059,1445722008624889912),(1060,544999333566095416),(1061,118761685901447),(1062,1008859099196284955),(1063,103916131229862),(1064,23018594326),(1065,4464634536726975152184),(1066,126450682552347),(1067,2892063),(1068,23689682966),(1069,3088695),(1070,131956832206950),(1071,131951999328286),(1072,16443449524),(1073,4464580488581832212536),(1074,1080982121962119342),(1075,100617260548153),(1076,127008023109834),(1077,74962256293719262832951494),(1078,113813078196363),(1079,309521584070549424160954171448),(1080,113813010735243),(1081,3547423),(1082,29058392090),(1083,238050374803487),(1084,136355549806712),(1085,16106922074),(1086,113812742398087),(1087,1080949679992873053),(1088,113813010628679),(1089,10551947485560669921311),(1090,8855139778499468304443),(1091,13892698183),(1092,16106922042),(1093,16107962426),(1094,209465354231867),(1095,8412683683694915035271),(1096,157236270161951),(1097,968374535870169230),(1098,11437526296992653131814),(1099,391843957598208031),(1100,113813212414091),(1101,1441220604597854264),(1102,157233854013465),(1103,2629947),(1104,1445688469694595114),(1105,4611978784842518511658),(1106,1013416029701980302),(1107,725165861937872960),(1108,123709823656089),(1109,247617025508246573941046919196),(1110,1044962122311065775),(1111,1121523864994062489),(1112,35738154688534),(1113,123708548317337),(1114,3121505),(1115,968361891486441614),(1116,4612122900030191558685),(1117,932341340871843994),(1118,963850593868234838),(1119,67705712620638843091812430),(1120,6715330993791345016878),(1121,103916265373852),(1122,2892097),(1123,1085473625417785504),(1124,3449143),(1125,3121473),(1126,1085473625216540847),(1127,3383643),(1128,3579082731499056414794),(1129,2842939),(1130,2580767),(1131,1562817797959680060),(1132,80273610948732),(1133,716158662817660986),(1134,103915929870492),(1135,869295895233167516),(1136,13892698187),(1137,130305081319584),(1138,1040432131049119914),(1139,8264857495984155508782),(1140,4464634531777360658488),(1141,2629943),(1142,292764765795958806),(1143,2810167),(1144,1292563883072208918),(1145,3449175),(1146,2810143),(1147,3247018808627060531226),(1148,3088727),(1149,3209985700644520189978),(1150,126457662914590),(1151,869298093920985248),(1152,157788307726395),(1153,1040432131183337622),(1154,9150593984536427307062),(1155,3416445),(1156,1121530462063755417),(1157,9150593972441799458873),(1158,932333094467485835),(1159,69823878667341090608521391),(1160,932341891634380959),(1161,1747451636638908482),(1162,16107143215),(1163,131955221053470),(1164,197919139815464),(1165,113262583488576),(1166,131955221332032),(1167,720663362091032723),(1168,436899747295928380),(1169,7932924192900087103622),(1170,788217356300238987),(1171,14430003350),(1172,932341340804694166),(1173,1085473625686343855),(1174,702628070175957020),(1175,18136064257745605194104854),(1176,716155913233113112),(1177,3416411),(1178,2842967),(1179,34760011924706101771681818),(1180,170976138706966),(1181,1121524408642306150),(1182,127008023109774),(1183,238046348001302),(1184,869292043183980590),(1185,9150404801458388541468),(1186,1085494517078286505),(1187,12987624833859279659095),(1188,113812742463627),(1189,932353986195079302),(1190,8301967191003851128991),(1191,1085473625686253728),(1192,85766269542459),(1193,1035945575462789254),(1194,68917073707743966135894176),(1195,1035913683047817277),(1196,396364600662286361),(1197,16108011715),(1198,85769557909565),(1199,105558955417664),(1200,85766269542458),(1201,1121523865128206516),(1202,113262583087151),(1203,113262583988288),(1204,15503745190),(1205,132502896615590),(1206,35737886253078),(1207,126458200178774),(1208,132506721837229),(1209,4612208489316382900253),(1210,972895731307430035),(1211,16443138194),(1212,869295345141883022),(1213,1035914786183626779),(1214,16711983288),(1215,132505715417264),(1216,114852565094406981989965883),(1217,15033663581),(1218,127007485706375),(1219,27649384504),(1220,136347495702621),(1221,3039553),(1222,14020610960294868123708),(1223,114856845238965178563526716),(1224,21542199322),(1225,118211392684167),(1226,968361341596418201),(1227,864792845160399020),(1228,1695939),(1229,209461327659064),(1230,4612208486566060326968),(1231,131953543487662),(1232,113809588076679),(1233,37783396497499936803749944),(1234,2398346977999235465242),(1235,247613398103490317664657686534),(1236,188022327369750),(1237,175926222970921),(1238,113813010899103),(1239,1116979576859156510),(1240,4612231017211802386520),(1241,27649384508),(1242,113810661818503),(1243,13651153631026661179442),(1244,8892366571509669748870),(1245,576930535424586147048366473271),(1246,175930249584699),(1247,4612231017210325770269),(1248,1116976274834137143),(1249,562985691508981786),(1250,72844901903755158689751196),(1251,1085473625417785500),(1252,3121467),(1253,932333094467453063),(1254,16107962574),(1255,175929981149239),(1256,16107815009),(1257,1589837195895308344),(1258,96216797241383),(1259,18136064262251954405949466),(1260,131951596675096),(1261,7084261359569871495198),(1262,1116999922856960055),(1263,13651108582383788974135),(1264,94018982895755),(1265,131956429406286),(1266,118211393175753),(1267,37783174906860530037088278),(1268,2066283061724846440470),(1269,2066283061724846440473),(1270,4464359791307088150553),(1271,103915594293390),(1272,96218677321870),(1273,11585073225236054728730),(1274,1085473625686335657),(1275,132506990731465),(1276,67706930164301651246252182),(1277,16107061345),(1278,113257818792014),(1279,27808651491857247890653210),(1280,1040455769877454919),(1281,124829228345221518832894039),(1282,1116998270905163831),(1283,932336942758183047),(1284,68917073721256414755258518),(1285,1013428127551529110),(1286,8412728725739107090582),(1287,131954280882240),(1288,8486326530506415587462),(1289,1040449725315760270),(1290,7084252354570109820987),(1291,127005942538409),(1292,8412710711340798935190),(1293,1080969475833340072),(1294,9150670557827942875336),(1295,8412728726839155589314),(1296,869291496448450713),(1297,132504104657065),(1298,123709823377565),(1299,7969961799534721024138),(1300,9187505493132019597506),(1301,1116998273120706712),(1302,68917073721253115616313494),(1303,1026942225236975816),(1304,75264487744119319828267208),(1305,113813010768011),(1306,13872496542762007986201),(1307,113643639274792352479641625),(1308,8412728728488423030978),(1309,7969961822627082592394),(1310,96218408804491),(1311,1035947225669820618),(1312,113812541137055),(1313,136904298913952),(1314,106115020226720),(1315,74960522106096258303393944),(1316,136904768684244),(1317,9150598488137598763160),(1318,8301904115868982468750),(1319,11585519134377534521394),(1320,119310837670039),(1321,932333094467453067),(1322,75264524642054433703206971),(1323,940872213068901049325681541186),(1324,157786428899416),(1325,3579078226246335963158),(1326,1288077324264357913),(1327,828762948898070675),(1328,2842911),(1329,1121520016703504534),(1330,252231819058208790),(1331,1441220604597829661),(1332,1085497268072095913),(1333,136905372786864),(1334,869298094524833945),(1335,3394610777814538117142),(1336,8412728726838417309849),(1337,1085463729074946190),(1338,1288061931101593622),(1339,1040449725517127830),(1340,12765709902292852490266),(1341,932353986195153054),(1342,13892804747),(1343,3579082731499056414746),(1344,35063091961364546388115530),(1345,23576857725373137717116934),(1346,1288059732078313497),(1347,396364601467592726),(1348,1085494518957400233),(1349,209463475404888),(1350,932332544376094859),(1351,4612172457769041363003),(1352,4612172457769041354808),(1353,75264044999730357448753336),(1354,123709554942105),(1355,4612172457219889520669),(1356,118761685926023),(1357,13893189767),(1358,1121530462130856089),(1359,1022417731398590602),(1360,932356183674699911),(1361,1013416031648391321),(1362,15101296729),(1363,1544764912113598486),(1364,69521204589670402503540930),(1365,616567892894588977933727752392),(1366,136904298954967),(1367,8486331036855090659496),(1368,12765709898993713274909),(1369,131956429144110),(1370,1288077325875011610),(1371,130307229155533),(1372,824256049930616982),(1373,10588976081698453446681),(1374,950360688727310483),(1375,118761685901513),(1376,14020088509750865256508),(1377,1121502422705299616),(1378,70126220951341723301773506),(1379,13892640843),(1380,1121530463808970968),(1381,8486466158039527866443),(1382,1035945575932600514),(1383,69521647307025671484145858),(1384,1080992019110232231),(1385,828762948696744071),(1386,12765561280205473407007),(1387,614085967264501865862003212471),(1388,3039579),(1389,1441218405574606873),(1390,106115020071065),(1391,106114683740217),(1392,1121528813870096557),(1393,15101239456),(1394,932341341542989959),(1395,1040450275608510671),(1396,1418702609883824188),(1397,136905372827879),(1398,87971601760395),(1399,4464634531777360658457),(1400,27917541402),(1401,414381199000330266),(1402,544757697290793403921059741836),(1403,1121530462130938039),(1404,869295895300276381),(1405,23287308348),(1406,1040449725315334227),(1407,8560329695527896989854),(1408,30831261152755906758393862),(1409,544992735422586936),(1410,8892393559566422908984),(1411,1855551770315939896),(1412,8892199937223676985390),(1413,10470252679),(1414,118211594018951),(1415,3394610777814941007898),(1416,100615380738099),(1417,227052842377241),(1418,828762948696940713),(1419,113260167438429),(1420,13893214406),(1421,4612208486017445355549),(1422,299616249518986732073845473305),(1423,104576695600647841765384221),(1424,896312544523829383),(1425,824246703410585742),(1426,34758794281953104282992662),(1427,1117024664621359281),(1428,8486466158039729242251),(1429,940939013525403965817992208413),(1430,16174678189),(1431,1026942225639629000),(1432,7158129430351393734795),(1433,118761685434451),(1434,3579082731499056226335),(1435,1625854446699905090),(1436,544983389170819097),(1437,132506721845421),(1438,33853944789823832900255788),(1439,13651113095330674655303),(1440,932353985255563403),(1441,226507516026905),(1442,157788039290905),(1443,1013428124329910414),(1444,932345738918355079),(1445,932333094467387527),(1446,851279846114009238),(1447,8855306451275415355552),(1448,87971600752663),(1449,136903694680181),(1450,972895730300870791),(1451,4243165518152600313935),(1452,972895731106177177),(1453,1666456664415027250),(1454,235851754471512),(1455,118761685942470),(1456,119311374639250),(1457,1085494518957662409),(1458,13652184952592550117426),(1459,132506990485703),(1460,1067459226371465376),(1461,9150621011629736402991),(1462,4612208489316651565116),(1463,3579082729848245289016),(1464,9150666051479267508390),(1465,157236001693727),(1466,3579082729848245280797),(1467,1040450275608019079),(1468,7637780809464249835658),(1469,123709823656093),(1470,1121502422705299632),(1471,127008090284233),(1472,13624508557),(1473,12765561280206010277917),(1474,8560329705972183711912),(1475,100616455241874),(1476,127005875232903),(1477,9187564044322335940742),(1478,15436726319),(1479,1121523314097201318),(1480,9187505488733838868674),(1481,95669055742107),(1482,1121523315976560841),(1483,70126220951343373106135234),(1484,1121523865866707160),(1485,9187564043226448634072),(1486,136905372664009),(1487,16175136973),(1488,8486322025257252274310),(1489,1121523865061171353),(1490,1121528813937426601),(1491,869298093987979421),(1492,16443408573),(1493,1121523865061089449),(1494,1121523315305275561),(1495,864788446912536744),(1496,15100256345),(1497,116009685147786),(1498,1121520016703463627),(1499,132506990272685),(1500,75264229494205337832972438),(1501,4612122917624928018491),(1502,338961285132428917009126057287995744305304),(1503,1044962121035997319),(1504,13893156939),(1505,113261912268854),(1506,4685714518916039946943919185846303),(1507,1044962122311327951),(1508,65591568229887283272237190),(1509,127008023109837),(1510,972895731307503763),(1511,14564352146),(1512,11584893080700599877643),(1513,1121515068766748853),(1514,616566683599667823901714743446),(1515,1040450275608486035),(1516,1040449725315375251),(1517,127006546518185),(1518,1121523315305160857),(1519,100067437764751),(1520,12618090910408166268950),(1521,12618090910408166268998),(1522,123159128227894),(1523,34760011924705551143452694),(1524,37783396492985339442855992),(1525,4243161012903637934102),(1526,4243161012903637934105),(1527,972895730904776839),(1528,4612208489316382892061),(1529,824246703410593939),(1530,131956429209654),(1531,3579078226249758515226),(1532,1013428126947156118),(1533,113261912399926),(1534,8117414157133615882380),(1535,1049465169229701254),(1536,1116992773347090489),(1537,74960116147105199498666038),(1538,175926223003677),(1539,14020088505352482938909),(1540,4464548965583463874585),(1541,35738154688538),(1542,123615100291544634567647238),(1543,122407096840658888262115334),(1544,8412728729037172129949),(1545,8412728726288393060509),(1546,75264524646614667106132162),(1547,13651153631026661310546),(1548,188572351553567),(1549,74962293182703810289180872),(1550,16174678187),(1551,16174915760),(1552,157236269932573),(1553,131956429013022),(1554,7084234324780115484736),(1555,8264825944946160115767),(1556,968389931650171026),(1557,968387729405657223),(1558,67707778714526292569571424),(1559,873796744135131270),(1560,13892935822),(1561,292764214899187734),(1562,8486470663288824971407),(1563,8486470663288824971398),(1564,131956429406304),(1565,1040432681274695830),(1566,7158124910807975280774),(1567,968387731083485319),(1568,72846045570359781772984472),(1569,968361341193633882),(1570,8523413684433464967302),(1571,69823399115029624413929619),(1572,8523364149783889698963),(1573,127007485845639),(1574,968361891486474387),(1575,1040450824827379878),(1576,7932816107608877383704),(1577,1040455773166624934),(1578,69823804979453883109982342),(1579,8486326528305781686406),(1580,1418684464183353370),(1581,3394471157979148427290),(1582,111829918476942290041921591),(1583,977399330532155534),(1584,15369437304),(1585,11437499272096421175334),(1586,125908511481958),(1587,8892398124748299206850),(1588,1044962121573064870),(1589,129757943210096),(1590,1876080),(1591,9150634525731381903510),(1592,824241204979949703),(1593,8486326528305781686415),(1594,8523413693231168536719),(1595,1080987065670254726),(1596,614085967264501865862002835606),(1597,7195054434899507363926),(1598,963870386017198219),(1599,6752224487990373728342),(1600,7158165463547197513866),(1601,1121528813870399654),(1602,1585403422101930081),(1603,1049465171377447046),(1604,1035947225669755014),(1605,16107814970),(1606,12617969311018801094687),(1607,927828395126538267),(1608,1080950782457413659),(1609,131956429291584),(1610,96719895442927891903873054),(1611,810742502202163314),(1612,8412584591307564245127),(1613,564559297937638673671957897362),(1614,8412526042313250930856),(1615,98967590600762),(1616,788217906391597191),(1617,788217906391621767),(1618,1589834447854518322),(1619,34760196396652087829258266),(1620,15034073146),(1621,810742502202261534),(1622,864790096045736000),(1623,7084337941660231131200),(1624,7084274891266185617472),(1625,7158151948349799022735),(1626,37783396492986989851140125),(1627,37783396492986990186684445),(1628,113262583357504),(1629,123159128309824),(1630,64987511270063823201181838),(1631,123709823377561),(1632,824250002012627091),(1633,37783212025546253091168285),(1634,101716571013289),(1635,121510397894802),(1636,96218878623886),(1637,16108003425),(1638,13825441889),(1639,13825359969),(1640,136355548954703),(1641,136355549659256),(1642,15033032762),(1643,725166961449361466),(1644,788217356300238983),(1645,10469777501),(1646,824254950485901447),(1647,1013397337601654926),(1648,1080944184179867727),(1649,51133398073373),(1650,1080977170736357404),(1651,9150287705671201398812),(1652,1116976276981891161),(1653,37783396492987538466111544),(1654,1008892084679827514),(1655,69520060742900351029821599),(1656,15034073202),(1657,15034073212),(1658,7932924197847889428614),(1659,968374537145409671),(1660,4612122917624928157722),(1661,68916704768357243050016915),(1662,4543804502870635784723267683778700),(1663,62266099893248066636038278),(1664,75264635291046463315312792),(1665,927825093706129432),(1666,37783175050993312446734358),(1667,569488992394374353920775962668),(1668,136355548954721),(1669,113259899133976),(1670,58337349292467648046801043),(1671,16107815002),(1672,15369617521),(1673,14832705692),(1674,123708548317340),(1675,1121502421899878560),(1676,65289927304997658451706002),(1677,1040428282691043463),(1678,96768768532615),(1679,8892141388779454971934),(1680,129757808771242),(1681,1040449725315334290),(1682,75264487744119317680521383),(1683,1121528814205984944),(1684,136905372410025),(1685,113260301656094),(1686,132506721837225),(1687,1878051626175143962),(1688,1445706061947576346),(1689,3394493676527443746842),(1690,62569069330520607659778214),(1691,123709555286172),(1692,69521204589671502350762184),(1693,86867928915998),(1694,1121523315976298665),(1695,136903627759817),(1696,1116976276444995642),(1697,9150548930945954291766),(1698,118761685573767),(1699,132503836164269),(1700,1121523865061171383),(1701,1031447472318914647),(1702,1008923974476701785),(1703,1117015863091470423),(1704,824254949143756935),(1705,5829855740962542395422),(1706,16443400371),(1707,113811198828619),(1708,1117015867252736089),(1709,7896134288640320413774),(1710,1103483076057931942),(1711,6752183951195412414550),(1712,1670904189016703036),(1713,1008889887065841751),(1714,72846193198358316763701416),(1715,101167352152230),(1716,1085471426126151836),(1717,7121294485151041167390),(1718,8412728719690920362137),(1719,8892199937224012447774),(1720,128104850071694),(1721,8597218683924583137414),(1722,1121520015226929305),(1723,113262784815201),(1724,8560298174177856389209),(1725,1121522216330772632),(1726,8412728725738905682080),(1727,8458230325794783856397525666996250),(1728,66498447197157976790245524),(1729,4612208486566060294173),(1730,34760196392146838867107869),(1731,128106460790951),(1732,6715326495140123959319),(1733,869295345544593565),(1734,68613661539609205741576364),(1735,616567892451844588970341572791),(1736,828762948898119827),(1737,111612242813070),(1738,851281496925184150),(1739,69520023853918002529812648),(1740,1121528811319910569),(1741,16175112368),(1742,69521204589668203077222534),(1743,101167351849095),(1744,824246703410618515),(1745,75264635363083714307678375),(1746,113810930253963),(1747,12766079252987634139162),(1748,391226835626205710920311881757),(1749,68915560944106289157628051),(1750,828762947488833683),(1751,37783396492990288788684829),(1752,37783396492990288788676637),(1753,824246703410593945),(1754,828762948831158441),(1755,869295895300268189),(1756,1121530463808970936),(1757,58639691477383589835980938),(1758,58639654547857848767987850),(1759,1121523863249158325),(1760,7637740263321761865758),(1761,113811198763143),(1762,9187523484988258820246),(1763,114852565094406981989916701),(1764,4624869764775942602002249773301894),(1765,8412584591307564245134),(1766,69521647212432485109850214),(1767,69520060747404500412448832),(1768,70428452320659943097426078),(1769,1116991675178483832),(1770,103371422682229364935557142),(1771,12618581870388051640342),(1772,117655865303126),(1773,1040450275608486038),(1774,864744461010952256),(1775,7859263336086982803604),(1776,74962292980016535538368664),(1777,6715326496793754263686),(1778,1085473625417834557),(1779,37783211917454912755327005),(1780,968375087236792473),(1781,13651113095330339184727),(1782,68917073748281861346967709),(1783,2535600816705940878192147867844633),(1784,1116991675178483829),(1785,13825359985),(1786,124806650757288),(1787,74962256293718160435437736),(1788,1026919682631073959),(1789,8412526040113757872262),(1790,131949516464240),(1791,1116978477884440669),(1792,85770296508509),(1793,9150404784419448447030),(1794,123155906158622),(1795,103367622207080622914215958),(1796,75263934283211826116313222),(1797,132504909906093),(1798,968375087236792467),(1799,1040432681274720431),(1800,13688047119174080364604),(1801,569521333595312034896233693334),(1802,37783396492990289057349692),(1803,9187523489936128270516),(1804,123155772055610),(1805,136904768422068),(1806,1121523313761747113),(1807,9187577554575019221164),(1808,8523364137141049614495),(1809,11437499272096421175318),(1810,927837187260219479),(1811,1121521114201645228),(1812,123709554942109),(1813,4612231017210392879164),(1814,6752224486891466080280),(1815,810742502202212376),(1816,1026919682631098536),(1817,927840490828922958),(1818,828762948898177171),(1819,85765866643483),(1820,157240632238111),(1821,75264524642109965081100456),(1822,1974501),(1823,8892141388229699272872),(1824,96768767647783),(1825,1121530462130839705),(1826,963853886832238615),(1827,1008905284121591904),(1828,711654509138894875),(1829,702611573541429275),(1830,963857191876902935),(1831,963870386016215063),(1832,69521647153881291303305318),(1833,1035926881885814886),(1834,98967590600818),(1835,11437373169657520111647),(1836,94911671369464737698267180),(1837,10588994098295986184221),(1838,710595718614070529746301829142),(1839,75264524642111065398108313),(1840,10588949062300115591190),(1841,1049465169229701263),(1842,1013416029702013070),(1843,1765467134257324038),(1844,562999985562935327),(1845,12618469225971206258775),(1846,188572083085343),(1847,136905372827817),(1848,828762947891437703),(1849,72542670471362901456396400),(1850,16107814959),(1851,123617129618052973334986786),(1852,157240296464410),(1853,7158165463545855164550),(1854,10552501467354009092127),(1855,6936682921528617173085),(1856,932345739992227975),(1857,1121530462734844057),(1858,5030515482177712560850386832597080),(1859,1950127362490720312),(1860,16174669997),(1861,1080949679992610877),(1862,173179188764703),(1863,12765583798204147130397),(1864,1080949679992332315),(1865,7896075762190894997590),(1866,136905372541104),(1867,50478224155869445255217178),(1868,409863304178499615),(1869,86742604520875811462660118),(1870,11843327642267988451354),(1871,927827290380263451),(1872,1841997539315113994),(1873,126454440779806),(1874,206716307021912),(1875,1121528813870317752),(1876,963870381855465495),(1877,15571148995),(1878,10604470407),(1879,819705163584626715),(1880,1049439880529477801),(1881,132506654736553),(1882,127006680727726),(1883,1121515068766724249),(1884,74960116241692341310070841),(1885,8412526040113757782044),(1886,1080962878159519856),(1887,111829881506892948957519927),(1888,1396207703839670327),(1889,7017998479299238172740404845428746),(1890,7084252339178893434944),(1891,12618550336945597931607),(1892,1085495066230128813),(1893,157240767250490),(1894,132506654875817),(1895,19194429564),(1896,75264524642091823273533593),(1897,16107143247),(1898,16107815036),(1899,7600761173241753911327),(1900,2213875024314985848854),(1901,1080944184179867695),(1902,58337459954916592148750366),(1903,98967590600794),(1904,9150512885652569923662),(1905,12987624833859011223644),(1906,1288161442339971103),(1907,136347495161883),(1908,1116976276981882938),(1909,1116976278793887833),(1910,10551929455767118389273),(1911,1116978477548707933),(1912,927827291655610446),(1913,1585380325042380888),(1914,5829855727767865974814),(1915,75262753542986066038071449),(1916,963853891463290969),(1917,9187564043225643098295),(1918,1288115263657173023),(1919,1085473625350676640),(1920,8486186877131357364311),(1921,103916198355110),(1922,14020642506380766003260),(1923,616568194535689516738900566168),(1924,6789212565475876470904),(1925,869298643206905946),(1926,127008023109827),(1927,20771540470982129632384934554462806047),(1928,4575310492621466755097),(1929,1544784703926820886),(1930,34759975017706603835285526),(1931,8854941611871070511126),(1932,31887917817883),(1933,69521167673662056447795350),(1934,170161290386942321403383236749657207431199),(1935,8597223188074167853206),(1936,74962292831351012482867224),(1937,8321753115),(1938,1121528811319910573),(1939,9150666047626010173529),(1940,8523364149784829288606),(1943,1022435325195247754)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x374c20180f91d25 0x57c56e8a6d05be 0x3fc29b40f987fa 0x20943bb86bd0fde) (w 0x1d9c6ec8f0e9e57 0x1f843e887990faa 0x3ca410e8ed69bb3 0x37640658de904d6)) (q (w 0x140c79584090806 0x94479080f91306 0x141c045846d03e6 0x285c5e283fd1df6) (w 0x276604589d91daf 0x3c3e50b8ef701f1 0x3c864cf824d16f9 0x359c2558a7b13a1))) (q (q (w 0x154c6a481f31e42 0x3ca65e28ed707fa 0x21c1d9809b045d 0x16640658de907ee) (w 0x9444c18f2b0806 0x276478783fd08da 0x26e7948bc51dae 0x276604585010d21)) (q (w 0x3b43048e2512dd 0x90c57b83fd0846 0x2b0c1098f0914be 0x3664557825f16fa) (w 0x71c218425f8a82 0x2b7470b815f1dee 0x25f46928d668863 0x2d3c0768af692df)))) (q (q (q (w 0x25bc0c68f2117aa 0x26c0f989d904be 0x85407c8e8484bf 0x57c536830505be) (w 0x20643cd87e881f3 0x315a5e2c5010ee2 0xfdc135802f010e 0x37640658de907f2)) (q (w 0x2f141fe84090806 0x141c07c89831e56 0x276423681f304a2 0x6d207cc09b04be) (w 0x3e429e425f805e 0x365c557409b8136 0x276645c86b681f3 0x22c3398a171db9))) (q (q (w 0x3b441454bc58136 0xafc01e85f097ab 0x29e458d83a50736 0x15dc46786d51c92) (w 0x1ce433686630a06 0xb545ea86e3135e 0x1b845e2869b08be 0x1b9436c808b0ce6)) (q (w 0x26c751809b0d92 0x1a2478e879a8137 0x14a433986810d1a 0x19f4283808b0d2e) (w 0x22c14a86990d2a 0x1a4a5e2c09b052e 0xa545e28bd589fa 0x1ac2045c08b0136))))) (q (q (q (q (w 0x3aea04dca75107a 0x100c4b94bc58d6a 0x205435b87d90a52 0x41409349739032) (w 0x367c08d8c7e9a4b 0x62c4e24c7f800a 0x3c6a58602938b 0x28406b8e7b1d26)) (q (w 0x325c0cb871f08a2 0x8bc16f8f0b04d2 0x5546d08db70602 0x134c3944c9788da) (w 0x35c21a834d13ee 0x12fc6dc83db07a6 0xd8473d44359df6 0x2cac3e84d4b8626))) (q (q (w 0x1d9c3ee86af0fc2 0x5bc2e885ee9b2f 0x352c51987050bfa 0x1c2c3d285ee9467) (w 0x36446d58edf1caa 0x241c6cb8a3302ee 0x186430d8577119e 0x11c43a585030c46)) (q (w 0x2f6c5c484951ab2 0x11b404584351306 0xf2404383b282ef 0x1c2e19f8a7707f2) (w 0x1ab43e78b2b0f7d 0x241c28187650f96 0x186430d8577119e 0x9a43858ee30c46)))) (q (q (q (w 0x325c4c1817701ae 0x22c21a8b8917b6 0x182478d417788da 0x18ea21ac0d7082a) (w 0x365c3a5c5010a06 0x186446786230aee 0x260c238861b120e 0xff421a87a588da)) (q (w 0x36446db897715ee 0x7cc6cc80f9155e 0x3e221ac1770116 0x5546db8305042a) (w 0x11b46ac87a49467 0x6d46c88c7e8f4b 0x35c13583dd01f2 0x10d451989c70f4a))) (q (q (w 0x5de0bb808b03e6 0x10d634984050fb5 0x24323d2c38b13a1 0x10143b3490d8232) (w 0x10143574a338cfa 0x27840ec4c7f8ce2 0xc146da8b4e93c3 0x22c0f981551b6e)) (q (w 0x105478f4c9782ee 0x35c134826b07b6 0x206c2f787ea882b 0x140c27e87ad0e22) (w 0x233c4838d971b23 0x188c30c861b0aee 0x365e236898308e2 0x196452784050d11)))))) (q (q (q (q (q (w 0x1e940a48269043a 0xb542af866d0aee 0x359c2558c7f1466 0x35e42a985271e42) (w 0x10546cb83fd1df2 0x285c5a784950116 0x11b44c181f302ee 0x36442cc4415992e)) (q (w 0x9a43858e748f4b 0x1c2e0bb808b01ae 0x10543858d590f49 0x5dc23684951306) (w 0x5dc0f9882b192e 0x4646cf8e7a82ef 0x35c493814b029e 0x37f45f844159b42))) (q (q (w 0x13f440f87730d72 0x6c4640470b9a12 0x10cc07a47a59cf6 0x8bc120831b063e) (w 0x9a46cf8e7b082a 0x30c0a5814f008e 0x10560ac84311b42 0xc041828b4d11b9)) (q (w 0x10560618159082a 0x5de045846d02ee 0x1f3a218c6191909 0x16449e44338a06) (w 0x84c764830291bb 0x1a45ec8922949f 0x6d46604bf1808e 0x2cac3f74c97800e)))) (q (q (q (w 0x209435e88211af3 0x2cec6f84d918eee 0x36442a58549096e 0x15dc46789071086) (w 0x188c30c861b0c3a 0x11b46ac898308e2 0x55417d8293051a 0x9bc14a82970116)) (q (w 0x2cb40094b3b82ee 0x2cb40074d979b36 0x249c6cb8b8702f2 0xa346cd8b3b01ae) (w 0x2e240bb82fb0526 0x35643854b2d8116 0x233c2184d9788da 0xfe41d08b83067e))) (q (q (w 0x339c7748ce907ee 0x35c4c1870b07fa 0x5542368b2d1b2e 0x5dc14a82970116) (w 0x145c2788e12965b 0x7cc59d80d71b36 0x22c17d8293051a 0x1c2a596c177165a)) (q (w 0x11b40aa8b2d1e4e 0x5dc14b82950116 0x253e16f894e965b 0x38cc1308a5302f1) (w 0x21bc1978503096a 0x9bc6ac87011dbe 0x39540cb8da11712 0x21be6fa871f1ba6))))) (q (q (q (q (w 0x35c19581190295 0x36844a7886f07ba 0xa4c14b8295051a 0x12dc5278df08657) (w 0x210c6c8854b0a92 0x18742bb88cf120e 0x11c431186190c36 0xa342368d591306)) (q (w 0xa5414b8b2d0526 0x53a437c17704de 0x294e06b814b17e2 0x5dc236832b10dd) (w 0x22c5968b8914a6 0x16473a4b3b83e6 0x368476d8119029a 0x356459d870b17e3))) (q (q (w 0x11b40f98b8914a6 0x5dc14b82950116 0x2004728470b965a 0x22c6d0894f0a02) (w 0x1c2c5968293051a 0x53a437c86f02ee 0x2cee06b8c9718e6 0x1c2c59d886f0a79)) (q (w 0xa4c04581f3165a 0x381c76f408b82ee 0x1c2e0318dc082ef 0x38b2437c0c518a1) (w 0x9446c44b2d8186 0x31460088c7a9677 0x2b32639c8011b99 0xa446e24acd863a)))) (q (q (q (w 0x325e0c88d0c98f7 0x1f5a673c18d1c39 0x9146ca47d78996 0x2cf62448b3c9a1b) (w 0x8822cec4890b39 0x64c27a417582ea 0x13d614b8e168443 0x22da21fc97d087d)) (q (w 0x546284d8982b2 0x29360ae8a4c98a3 0x8c264bc155192d 0x36bc46c42319b36) (w 0x36562fe8621002e 0x5ea58bcb1708e1 0x28d26cbc0d3019a 0x1a4c40e87db1bfa))) (q (q (w 0x2c340148c289b33 0x30a60f38e30961b 0x3ac25fbc10517ed 0x31be637818d0526) (w 0x1fe26d5ca030cc5 0x37060458daf89fa 0x1fda6e2c1dd0575 0x22c0ae8dcd8a02)) (q (w 0x1dac66187e29bb3 0x1f4c0aa8e138d66 0x5743ff87fb0a52 0x22c0ae87fd0116) (w 0x57c5f6868a9c2f 0x1f8c1d38b1b0d66 0x1fec29487d30ed6 0x384a70ec08b0ffe))))))) (q (q (q (q (q (q (w 0xb9c70e8d59114e 0x1ffc3fd87fd0a52 0x22c70b87d30dae 0x384e5f687ea914f) (w 0x1a6c4d78da90d91 0x3c4434c4da98dca 0x37bc3484e1d8a52 0x25ec3f488190d6e)) (q (w 0xcbc57f87be9bdf 0x15141f38be1096e 0x5142cb884311e6 0x2c6c34c4aff83e6) (w 0x39343388689074e 0x140c6f78aff014e 0x2bfe6d48e1d0a02 0xe1c53d84df0969))) (q (q (w 0x14043e5881514f7 0x1a544ac832f0a06 0x2bfe0f98aff0dc2 0x350470eccc30d11) (w 0x19c434a86990a52 0x3c1257fcaff080e 0xb542ca8459120e 0x1abc3b38e7d0fa2)) (q (w 0x2bfc3e8c7e10da6 0x24cc4838d9095ff 0x5146c8c5950b8e 0x1b8c34b87df014e) (w 0x229c0b1816515fe 0x342c34947df9c2e 0x1fe43eb8d26914f 0x13f410e84e70fee)))) (q (q (q (w 0x154432c8c070a02 0x233c29385770cc6 0xe9c5c18b1b0c26 0x55435987e31306) (w 0x1dac3fd87ff052e 0x397c5de4aff8116 0x13f43e087f70ff2 0x7cc57f85030a02)) (q (w 0x22c3d1829712fa 0x2bfe04587d30fbe 0x1fa429bc4590a6d 0x1b7440c897b0ee2) (w 0x14042a082510d6e 0x12fc60a8efa977b 0x25f436786df1a17 0x14dc3f54e17852e))) (q (q (w 0x324440f87730d72 0x90c00a83d88a6f 0x12fc77d84f5182a 0x339c70b85371b72) (w 0x9440f984fd177a 0x58c14b897d0a82 0x2bfc0ae87df0aae 0x105614a841487b3)) (q (w 0x2d3a29bcdad0f49 0x22c6e647a5942e 0x1f8c66186b28fbf 0x7a47238db715ff) (w 0x1ffc2948301060a 0x2ef6045876b1dfe 0x233c4838b2b0fc5 0x197432986550aee))))) (q (q (q (q (w 0x9bc1958a350d66 0x105434587df177a 0x1ffc2948dc10ed6 0x22c3fe87d30ff6) (w 0x2b8c21c432b87b2 0x345421cc47b082b 0x2d3c4cf8db4977b 0x37066a087669b6b)) (q (w 0x101c6a08e1d0ce1 0x387627e881c9c2f 0x1faa70bc5291c2d 0x1dcc35c8e259656) (w 0x13f42bb88cf120e 0x152432e86530caa 0x245470e85291c2e 0x2e2404f859917e2))) (q (q (w 0x14f40f987a504de 0x206a2ccc3d90656 0x16662cc8bf189fa 0x1a9270bc1050d7d) (w 0x280a716c76908b2 0x194c71984790896 0x1c042038a350a06 0x38bc6f88dd31dbe)) (q (w 0x9bc14682131caa 0x27c77f83010606 0x39461ec832b0b32 0x3c0bc84b10bf1) (w 0xc9419d8351069a 0x1404719847b0872 0x65c1728da10a06 0x7a404f8eff1bea)))) (q (q (q (w 0x229273ec3d9060a 0x1ab2742c0d31b3e 0x36dc5de4cc39986 0x1664728809f1cfa) (w 0x105273ec32b07b2 0x27c17a847b12fe 0x39441ec832b0b32 0xf5423b409f9cfa)) (q (w 0x3bf43f842f588ca 0x308435d432b8dca 0x1fc21eac6e10fda 0x1b9434c87790cce) (w 0x29c7898e06882b 0x206c34987eb0ee6 0x13f440e86df0fb6 0x7cc6da4599813e))) (q (q (w 0x16641ec8295060a 0x194c2ff81768b33 0x374c71780a7146a 0x35bc72a87011be2) (w 0xc0c137828d0426 0xf6477f809f0602 0x3c4c6eb41778b32 0x1a2c3b580a70fc6)) (q (w 0x199e3e986d71ab2 0x1b4c3708d6b1b51 0xd34004894a9ad7 0x38cc23d8439064a) (w 0x199c5de894f05ba 0x27c04581f302ee 0x140c2cc83d91dfe 0x1dac16e8afe82ef)))))) (q (q (q (q (q (w 0x1fec3ff8e470a52 0xc9677f87fd0fa6 0x112c19786650abd 0x1efa332c47912aa) (w 0x14a433287651986 0xcac73087f08ccb 0x2840ca82c30cca 0x2d3407d842707fa)) (q (w 0xc94172824b1166 0x1f44045830503d2 0xa541ec85030602 0xcae04f859902ee) (w 0x189c5cf8625109d 0xcac3d987cb065a 0x65412580fb084e 0x7a419288b305ca))) (q (q (w 0x22c14a8301060a 0xf642cc850302ee 0x157c6d58ede8657 0x11ec1fe84790896) (w 0x395438f8df11c66 0x19961618add1d26 0xcac23c844b1e55 0x35ac0f483250cca)) (q (w 0x5dc14a8301060a 0x27c2cc8eff0a06 0x27e1ec808b04a2 0x5de0c681c709e9) (w 0xc140bb81f3169d 0xc9604f83d9052e 0x8fc12687d70aa1 0x12fc07c432b852e)))) (q (q (q (w 0x5dc192832b09ea 0x27c14b8ac3060a 0x1fa204fc3d903e6 0xc961f38be10662) (w 0xd1a1ecc9a90f31 0x4143f444f582f2 0x8341fa45998d6e 0x6343438ab28ccb)) (q (w 0xb92333c293013e 0x62c0c6866702c6 0xa4c04f866505fe 0x207427c88168ccb) (w 0x13ec27c863a8ccf 0x1ae46e387728fa3 0x241c3e8881b103e 0x1f5e4c184710c36))) (q (q (w 0x1b7c34980a71e2d 0x35643eb81550fa2 0x13e43fb47d19062 0x2bfe3e889a98ff2) (w 0x330e3b384030ed5 0x20c23ebc7d71061 0x1aca3ebc7d70806 0x1f8c3b58831996e)) (q (w 0x1f5c3ff87d30ff6 0x35ae57f8a6d0faf 0x20a440984ff0f91 0x21e66b588789adf) (w 0x199c43c829515fd 0x2bfe02d89cc90f3 0x37d46cf8e3502fe 0x4b4100820905f6))))) (q (q (q (q (w 0x21e40d68b7109c2 0x21e6332809f1566 0x35ae3ec84070d21 0x194c2ff8be10ed1) (w 0x393420385290972 0x1de43ba87730ee2 0x12e63bb867d0ece 0x205436e8def0fb1)) (q (w 0x241c712476789f2 0x36a62ca85c71266 0x324436f86b914ba 0x206c40f87db0d26) (w 0x371c34c4dab8ece 0x12e26dac6710d2a 0x58c25cc6671b56 0x36ae43c815d02ca))) (q (q (w 0x99c6cf807f01b9 0x4b410082fb1876 0xfd40d68df709c2 0x21e40b2815d1b56) (w 0x391a43cc665013e 0x57c16e82df0fa2 0x3c0a3e8c6670fae 0x2acc3e88dab835a)) (q (w 0x21e417b8665013e 0x6b44b486328ccb 0x57425c83f50fa3 0xbe4332816302ca) (w 0x199604f887905ee 0x327243cc92b07e9 0xa3428b8d9b09e2 0x27d41fa892b0422)))) (q (q (q (w 0x301a4fac09f0cca 0x1d943568ef1120e 0x25cc58b84ff0c36 0x1fdc27f87c0980f) (w 0x37c627f87ce9bdf 0x25ce6f78973180e 0xfd426d820300c6 0x1cd2603c4e7013e)) (q (w 0x1cd63fe88251dde 0x23f2603c4e7180e 0x38963368873028a 0xb0c28b8c0702d1) (w 0x19944fa8d5905f2 0x367c0e58066980f 0x68c4bc82010092 0x55416e82df193a))) (q (q (w 0x36ac17c8d9b180e 0x27d417b809f07ea 0x365438441cb8cca 0x9946cf80bd180f) (w 0x365616182050092 0x301a31cc6390405 0x25cc31c805b14be 0xb0c39a8d950356)) (q (w 0x145c0f882e509ce 0x3b6431046399b56 0x28405e85f30dde 0x12413281cd1b3e) (w 0x9961618201040a 0x22f439ac05b1c49 0x16c6f748bd9e0a 0x1cd42b049738e12)))))))) (q (q (q (q (q (q (q (w 0x25cc2018825002e 0x136c1018983117a 0x6ac07b80a1017a 0x92c31c83fd04ca) (w 0x139c0f882e5119a 0x72c0ac815f0a2e 0xbdc17c83f51b56 0x199404f89f50586)) (q (w 0x133c4bf8d368397 0x271c17cc51904cb 0x8444fa82f71b56 0x19940e5816307ea) (w 0x13e475e41cb813e 0xb9c1468dcf05ef 0x199a31cc209041a 0xa3418046658fae))) (q (q (w 0x37dc2468df5121e 0x199439ac209041a 0x78c47286648faf 0x1f5c522830305ca) (w 0x1f5e27c8c728ccb 0xc0445ec2dd1d7a 0x82410686650c72 0x1f5c73948e58e6a)) (q (w 0x200464e47d795ba 0x3af46fb897389f2 0xc1416f82931b1a 0x19944728a450606) (w 0x19960e5809f1566 0x18c52683c31879 0x18e4742895b1ade 0x199404f83f50e6a)))) (q (q (q (w 0xfd439a84b90396 0xc0445e81cb013e 0x1cd4104820d0c72 0x12e60e5809f07ea) (w 0x35bc31cc05b0785 0x35ba45ec4f90c2e 0x22f42fc8011159e 0x31c23d8427085a)) (q (w 0xb940ca8b4d017a 0x1f5c14a83010412 0xfd439a820d0cca 0x12e414a8301013e) (w 0x384c36f44278396 0x206c3ed869300c6 0x10b66b784f913de 0x3c146a084071b69))) (q (q (w 0x210c27c8d988973 0x11dc22584b90cd2 0x10b6161842d07fa 0x35bc4f780630ecd) (w 0x10b6172842d1026 0x12e614989731d79 0x12e416f842d0ccd 0x291404f83f50cca)) (q (w 0xc1414a826f0606 0x802216c1cb084e 0x10b46fb81ad09c2 0xfd421383050526) (w 0x38fa213c1cb013e 0x3bfc1fa8211148a 0x84c6a38302885b 0x72c213842d0973))))) (q (q (q (q (w 0x68c69a409f813e 0x1ffc20187e08397 0x19962288470884f 0x83410482dd1d79) (w 0x23fa3b3c3050602 0xc7c56b47d785be 0x6fc5a747e18622 0x359c0df80f8917b)) (q (w 0x23fe0b1847a91cb 0x29d24b9c4510fd1 0x57436e897b0c9e 0x193e42e86b70ee2) (w 0x348242ec1cd057d 0x13e43b941fb83f6 0x15dc327497b8ee2 0x11642af866d10e6))) (q (q (w 0x1adc3f4852905aa 0x193e4bd84f9102a 0x7f46b78d4b0711 0x8fc7068aaf19ee) (w 0x3c0c0f481bf05ca 0x27d604f8301060a 0xb543f584590e2d 0x27d43278dfd0d72)) (q (w 0x13e440c464f92f6 0x193c4fac81f0e2f 0x98450487f68c9f 0x116410083a10ae2) (w 0xb540ea84f31636 0x394c34887e90a52 0x205440087710d6e 0x1fe2559c48304de)))) (q (q (q (w 0xe842b882611412 0x13cc58d84590402 0x373c5594ad783aa 0xa4c14a828d05ce) (w 0xb541048ad69567 0x1ae43498ebd0fd6 0x206c4028dfd0ee6 0x20ac6b78ab309f2)) (q (w 0xa54146826f013e 0x27d4241864f0526 0x1a1e0c686868c9f 0x2ace16f820905fd) (w 0x2b5e3f484511361 0x13e440a87f7106a 0x301e0b1815f169b 0x834639c4f91ca5))) (q (q (w 0xc1416f82dd11ca 0x34d63278c070602 0x20ac27c87d71ca5 0x301c69a828d0526) (w 0x1e6c3f54c078c9e 0x57c3fc883b0dbe 0x34d63b9816302aa 0xc143b382dd11c9)) (q (w 0x3b923b3cd350602 0x1b7c2a4865d10e6 0x9bc0b181551076 0x1f5c4154295852a) (w 0xa341498ebd052a 0x301c6fe87730ece 0xa5633389f50c9e 0x864327c4df070d)))))) (q (q (q (q (q (w 0x13f41fa4767867e 0x29d416a86409077 0x1f3c3b286ad1d3e 0x87402d84fb122e) (w 0x99c6cf80a1185e 0x80417d8e211876 0x25a46fb84e1025a 0x2f6c04f883b035a)) (q (w 0x36a40a14641852a 0x1fe40ae8c910dbe 0x1dcc35c83f50116 0x1b7c2ca889091cb) (w 0x4147108d671afe 0x1fac48782fb08b2 0x6b46fb84e10402 0x207c3b986b911ca))) (q (q (w 0x2f6c320881b100a 0xaf2320c295013e 0xa52472c2d501fe 0x294a3d2c6410f4a) (w 0x984516490f9712 0x8642598627062e 0x98624a833f18ca 0x1fe41308d1509a1)) (q (w 0xfd404584fd1cea 0xa5404f87a50526 0x78c46142618c82 0x1cd418283030402) (w 0xa543208261035a 0x134667086fc84c3 0xa541fa87671ce9 0x8343194641813e)))) (q (q (q (w 0x2bfc79747678526 0x1cd417d81631876 0x984270812d0402 0x6b44b487671bee) (w 0x9863208295013e 0x1ffa14ac3fd1665 0xfd2320c73f0116 0x164c39c47359bb2)) (q (w 0x1cfe16a84591122 0x1adc36e87e90ee2 0x37340b18501102a 0x1cd61fa808b0e6a) (w 0x1cd43d2c5011031 0xa3457c473587ea 0x133c5cf846a945b 0x11ec68a841308f2))) (q (q (w 0x27c3ef82611dfe 0x3e23efc3f50e6a 0x394a07cc30105ba 0x3e41468a538a02) (w 0x1cd477f87df129e 0x1cf207cc26107ea 0x3e607c88170a02 0x140c1d08a770f81)) (q (w 0x1acc29487e31636 0x5743b586410ff6 0x22c07c809f01ae 0x21cc2e5473587ea) (w 0x1ce41d0866d14ee 0x1f043f189831636 0x1acc29482d50a06 0x1dac32086d70ff6))))) (q (q (q (q (w 0xeaa2e5c3f50116 0x2ac42af85330a6a 0x23943f68459011a 0x16342e38933120e) (w 0xb5407f81430b2a 0x1a5435d87750dc2 0xcfc53d408d9046 0x190622c8dc68757)) (q (w 0x1ab42ca89070f9e 0xeac3de87bf0eca 0x172c0b2808d0a06 0x27c1ee82510e6a) (w 0x1f02046c3f501f2 0x58c0aa85030756 0x27c1fa808b011a 0x36440a1408d81f2))) (q (q (w 0x1af4371877701fe 0x22c3fe816302ba 0x1902046c08d0e7a 0x1d9435681430b26) (w 0x1f3c3e586d1191e 0x243c28183ab0f7e 0xeae04f80f9011a 0xcfc632841312a9)) (q (w 0x2d8c2818e3308f6 0x253c5168e471bea 0x2f6c24a808b0756 0x27c13080f9011a) (w 0x112c1288f2a8757 0x104e04587fd08f2 0x104c4a78a2d1ba5 0x243c1fa83ab0dc6)))) (q (q (q (w 0x27c07c8bdb011a 0xa4c4e2408d84c2 0x308435240f9831a 0x31bc28c43ab8ed2) (w 0x5a2209c21101ae 0x3274466828d1bd2 0x145c2098d9b09e2 0x27c046821101f2)) (q (w 0x37c440c409f84c2 0x3e417c809e8827 0x27e130808d0422 0x3272149c2930d0d) (w 0x366c04f84f11b16 0x23410882930a2e 0x2da4216409f84c2 0x8440f98517013e))) (q (q (w 0x145a04fc261011a 0x1d9c319828d1852 0x27c0d6820112d2 0x98404682111b36) (w 0x27e58a8aae811b 0x1fe2130c1cd0575 0xa4e40e87db0806 0xc1217cccc30eed)) (q (w 0x38dc36a442d841a 0xc543f045939c92 0xbdc72945cb8636 0x1e2c27c878c85ef) (w 0x336c4a88b6e8c67 0x544491826f022e 0x1cd606b806316f2 0x1cf630b84f90bf1))))))) (q (q (q (q (q (q (w 0x1d9e27c8b4d1031 0x1fac16584511811 0x18cc3b3881f0d26 0x1d9e046846d12f6) (w 0x20523dec0cb1abd 0x1f7e27c881915ae 0x1f862288a8b1581 0x207c6fe82cb0fd6)) (q (w 0x2344bd86330fbe 0x9b40438b868fbf 0x13cc1478012921f 0x105c043832d1bd2) (w 0x18e419b88011abe 0x172c2418d6f09f2 0x243c0d183f908da 0x1d9c06583fd07ee))) (q (q (w 0x2343ef840304aa 0x24a436f49239056 0x185c2228085021e 0x35bc3318639119e) (w 0xb2c3f584511582 0x1e3440f87731bfa 0x32c1fb83a11246 0x1f7c1fe840304aa)) (q (w 0x1d9e3b3808d1056 0x30f23efc4530c05 0x32c37f49239482 0x45606181148dff) (w 0x9524e2c35b06f9 0x28b61fe840307ee 0x1bfe03e86ff0ced 0x19cc774883d19d1)))) (q (q (q (w 0x19da53dc0a10196 0x221c39047bd8f7a 0x2c0a390c38906aa 0x38c15a450d8a1a) (w 0x1ef473d81850312 0x1e0a2e5c3dd0b96 0x2afc19647bd9d8a 0x221e20b80150842)) (q (w 0x29ba3b3c7671a11 0x15c44948e191c2 0x2b5e06689289517 0x1f2a57fc1531b65) (w 0xf246ce43318662 0x20ca581c3b30646 0x14043f4405180a2 0xf9c19888149067))) (q (q (w 0x2244370433197c2 0x29ee06b8a7a962b 0x9543a5c4030e95 0x2c0c61b4b4d87ea) (w 0x35c73486dc9607 0x1e2c3b88c571032 0xfd45a68b698a02 0x4ca5a6c00d011a)) (q (w 0x43c7614b6f82d6 0x2f6e27f87650f96 0x23f45ed83950c75 0x3a9419880a1124a) (w 0x18742ff88cf1086 0x100c31c8ef30c32 0x23f201bc03704aa 0x3b82198cef310b2))))) (q (q (q (q (w 0xcc431dc83509fe 0x18e458180a10196 0x2345a680371516 0x206201bc00d08da) (w 0x13fc3c588599776 0x2d3616587e09517 0x301e40c8bdb8a52 0x14043c58771102a)) (q (w 0x1c6c5164c2187ea 0x308428085f901a2 0xfd401b874b04aa 0x2f6c46c471b811a) (w 0x1d2e37986ef0bfa 0x210c5f1849d0a89 0x11c430c861d0bfe 0x1dd43bc852908a2))) (q (q (w 0x1dfa5edc4030ee2 0x2d363e789fd169a 0x43c33789af0a3d 0x30862388a7f0c32) (w 0x22442ca89331b4d 0x128c6108d3b021e 0x3b3a610c3a7065e 0x21cc30c847108a2)) (q (w 0x30845f186070bfe 0x1d2c27f8b4d15ae 0xdc38d8bdb0806 0x1e2a614c08d04aa) (w 0x2f6c2018c29180e 0x1b82603c08d04aa 0x11c456b862310ee 0x208c27f84510f96)))) (q (q (q (w 0x1d2c5ed8c07102a 0xdc38d82550806 0x9bc39b4c07811a 0x1cde2a28549092e) (w 0x186430e866f1086 0x114429484711853 0x1dc43ba877918df 0x30a42948ece991f)) (q (w 0x34427f8b4d15ae 0x30a6238862310e6 0x30a43c589811031 0x323c238861b120e) (w 0xa1c2a5498181a2 0x14b62968d070ade 0x17a429682c705dd 0x1cdc3dc871d101e))) (q (q (w 0x20b432288430ba6 0x2b5c76785950b2e 0x20643c984ff169a 0x2604226844f08a2) (w 0x14b6068808d191e 0x1cde3c78bbb1045 0x3440468c8f0a5a 0x11b438d80370b96)) (q (w 0x327a296cc07011a 0x2606774828f12e2 0x30a622885290751 0xa3c44384f31959) (w 0x13ce3c4867f0efe 0x3bac14789710e3d 0x9bc20784f31852 0x1e2c614881889e7)))))) (q (q (q (q (q (w 0x120c04684f309fe 0x241c4c744f384de 0xbb472a85d50416 0x1a5422882cb051e) (w 0x234279878f1046 0x2604137840f0ece 0x243c70681a30c4a 0xff451683f9010e)) (q (w 0x301c2e580d10a5a 0x1c6c01b846d011a 0x18e43df40378ece 0x13ce3f4870509fe) (w 0x802296c83307ea 0x72a312c20f0346 0x72e1158661041e 0x72c0448ddf075d))) (q (q (w 0x2f45b689830126 0x2fa413782890d12 0x11b43f885290596 0x1da43f3879f0f06) (w 0x3a2412a84030fda 0xfd429684ff0f7e 0x1fa404687671066 0x14041fa4089806e)) (q (w 0x9a238dc7e90127 0x1e7c5f4826f0396 0x13fc3df80d10fce 0x1da43f882cb0fda) (w 0x13bc50e41cb8f06 0xff46748abf110e 0x13fc74487bf0396 0x234044871b09e6)))) (q (q (q (w 0xdc3f487e70ece 0x226280878a806f 0x32c5b541cb87ea 0x13fc3b2483398ae) (w 0x21c55e48878ee2 0x32c416843092e3 0x1c12218cb0314f6 0xe9c67c474b8e96)) (q (w 0x2f6c5458b4c9303 0x3412a852d0786 0x14b60468037008e 0x3438d8b6907e9) (w 0x13ca38dc52d011a 0x2c0c05080d70662 0x34296871b0c72 0x11b441983f48663))) (q (q (w 0xcc42018255001a 0x18e421844f3811a 0x100c207825509e6 0xcc6046800d0662) (w 0x336c53f83a70e6d 0x1e3c4c087928863 0x308460c83e089e7 0x1b9427f83a7169a)) (q (w 0x13cc5dd88191046 0x3f45ed8431022e 0x219c474443184aa 0x1fc43b485290596) (w 0x10c4279c7830fda 0xcc43a5807d0106 0x1e4a218c037011a 0x14b63c5878f18de))))) (q (q (q (q (w 0x341a38dcbbb191d 0x15242a5844f058e 0x210c2e98b3515b6 0xa3c2cb882d0d32) (w 0x9bc0d180131d9e 0x1cd4134826d0dca 0x1de428083f51d12 0x206440887b91046)) (q (w 0x20c3b3852d0e36 0x21403e8431186e 0xdc04683310e96 0x1d2c041807d09e6) (w 0x10c61988037011a 0x1bfc51680850b95 0x10c4201840f04aa 0xdc236808d0662))) (q (q (w 0xbb458882bc806f 0x46a198c5d90b9a 0x55c0a7443182ae 0x14b60038c2a89e7) (w 0x248a2e5c0071619 0x33ec50446ff80c6 0xfca38dca0b002a 0xad239ac3150622)) (q (w 0x5f473d826d0186 0x1d2e0c4818502f2 0x314a419c0590785 0xcfc5eb8a3b02fe) (w 0x1ab4472876490cf 0x1cb450b49238da2 0x263e4c5851e9303 0x27b250bc0fd13e5)))) (q (q (q (w 0xb544f94a3b8446 0xc4c1ad8a1e94f7 0xc442778a1e9517 0x2a2c4348387143a) (w 0x74255ec4750832 0xd8443341d19676 0x38c255fc84b10d2 0xce41a94adb8426)) (q (w 0x2c3602881d886a7 0x1a12588cbfb0ead 0x3044e54b35880e 0x5e40c28b709677) (w 0x312c0bf8c4b169b 0x2d2e02f8b4a96d3 0x26725b5c2db19d5 0x15542a7826f0a4e))) (q (q (w 0x2d561a08b548a9f 0x6540c782ad12f9 0x2db625f8b96855b 0x185a5cbc15d08ed) (w 0x37c4524bd780b2 0xacc46148a5949a 0x8ea526c3050606 0x2c02047c08f043e)) (q (w 0x39d41fa423b861e 0x281650287429603 0x1fc24d2c21d1349 0x14043b84bdb9c2e) (w 0x301e27d86b897f7 0xa6014802507f1 0x25b260cc10f0889 0x30a60528c2184f2))))))))) (q (q (q (q (q (q (q (q (w 0x298460c4c2b8cfa 0x20b45834c6f907a 0x41416a89fe960f 0x323e1508db693ff) (w 0x345a1c9c3930ed5 0x17544de4c91842a 0x132c2788caa9987 0x1e2a670c5190a2e)) (q (w 0x1fa2675c77f09fe 0x3b7a67cc7bf09fe 0x132c5d54cfb8996 0x341e1ca87fe9757) (w 0x11ea684c27b1135 0x9bc44d4d3582ca 0x34de2af85270aa6 0x2782116c07f0459))) (q (q (w 0xa746f44d4183c6 0x362e0b185729a97 0x10b268bc20d1a2d 0x1f5c6fa842d854a) (w 0x2b526c6c15f15ba 0x23c40a04d919266 0x365672482bc91e3 0x3b2a442c8850f19)) (q (w 0x1de435286c91cb6 0x34745bb4d998ed2 0xc61a2803096ef 0x1dca6cec41d08f5) (w 0x2e3a1c9c7650726 0x6bc25a4b8f834a 0x37b423d4345868a 0xf2c1e88aa89b4f)))) (q (q (q (w 0x2b6e10a8ada9b53 0x36a65548da91a71 0x19624fec9fd0f99 0x2dfa6d5c6411392) (w 0x1ce26dacc111bda 0x18324e4c2bd1392 0x3440bd460d8702 0x26926dbc26d19ee)) (q (w 0x6b461d826d04de 0x26960128cdc84db 0xfd249fc93f0c25 0x132c3954cdd92d6) (w 0x373e1508bd29b8f 0x132c15389631b8d 0x7443634963831a 0x55c35341d19c9e))) (q (q (w 0x377e10883f49bb3 0x2db2497c2d5125d 0x27fa5b6c7290622 0x84c11049ff88b2) (w 0x214642883e89be3 0xfa2709ca2f07e5 0xb543b84e1791ea 0x9c0db4e218d6e)) (q (w 0x38fe4698b829c4b 0xa9e15382a11939 0x80410180271371 0x8047318202804f) (w 0x50441e8e4a9373 0x11d4387846a9c97 0x215e42b889c9c9f 0x208a2e5c0250b95))))) (q (q (q (q (w 0x102c2f44e5188a2 0x2c1e58388909cb7 0x39861488d5d0aa5 0x398e07f89911809) (w 0x25d2739c22b1c19 0xe743fd497581a2 0x2fbe06c8bee9cfb 0x1a1a742c0ff0285)) (q (w 0x35746dc4e89838a 0x3406e4d5d8522 0x1cc4d34e93800a 0x7b453540738776) (w 0x13c469343bb95d6 0xd3c568826a934f 0x108c14e83f90aaa 0x2b4608b85fc869f))) (q (q (w 0x2ec2fe4eb18296 0xa7c72a4ebb8182 0x35240464ec3854a 0x2cc60068b309a93) (w 0x110a762c1590295 0x2f843c14ec988a2 0x3b4602d817c9d97 0x82c5074ed795ca)) (q (w 0x3b7606c86f29db3 0x28d2771c0370f21 0x3b96703852911f2 0x11443c284591bb1) (w 0x3bc60d684b49bb3 0x3bce06a80cf0de5 0x112277bc22311f5 0x39b41f44efd874e)))) (q (q (q (w 0x298653084489cdb 0x3c1625f8c151591 0x2182787c32f12b1 0x246e44f11831a) (w 0x7545394dc9801e 0x2bac5664a739b92 0x225a78bc103065a 0x88c3b948978446)) (q (w 0x23d647a83e49e37 0x1d0a78ec4bf1d55 0xafa78fc67f0156 0x2812793c1df03ba) (w 0x1f43794a059802 0x34e669c83ae9803 0x2b1625f8eab1589 0x3ca60878a611121))) (q (q (w 0x1da2795c3a70889 0x2e1a04dc09b1c96 0x38c2725c00701a6 0x17dc0e94f2d83aa) (w 0x76c01e836706b2 0xb0415e8c190892 0x192c32485770c22 0x9720edc10f0a4a)) (q (w 0x12403343599272 0x11e20d1c9790346 0x5022fbc8b31822 0x9146df48399072) (w 0x80c71282009273 0x389622984469b7f 0x286a798c1af15c9 0x5842fb4a1b831a)))))) (q (q (q (q (q (w 0x144425b88488bef 0x388c2a18c5c9093 0x184c2e180b7191a 0xe9c307864711e6) (w 0xc040e281e09e67 0x4147124f358606 0x3cde11884789c4b 0x2cba79cc39b1225)) (q (w 0x3cee1c4838b069a 0x2ab6556841b1b51 0x11121a9c42b06a5 0x12642924b339666) (w 0x16d42f682250dce 0x43c0868c0f0ace 0xf9405780b5191a 0x122057cbe3074e))) (q (q (w 0x9346d140498436 0x1ddc13d875e816b 0x1b8447b8758844b 0x1d645b986e08933) (w 0x1fac08787728b6b 0x239646a88e48bdb 0xf9c47bc8ef1c45 0x29f44498d72981f)) (q (w 0x18c1488b79000a 0x3cf60318c309127 0x3cf41038d870ca1 0x3cf603184bf1126) (w 0x15440c683510999 0x13bc78b4f3f92de 0x2f065e08a6e9e83 0x3d0e05b893d0fb9)))) (q (q (q (w 0x333a7a2ca6b1041 0x85472a4f4786fe 0xff46ed4f498426 0x18c2da4f4b8142) (w 0x3d3600680648b6b 0x3d3e14c828f1dbd 0x372736c0b71cd9 0x19827a8c41b1d06)) (q (w 0x232c5604f538416 0x3b2c3c048cb85de 0x10d43fc4ecb8f1e 0x3d5e1e683b29eab) (w 0x3a2e3c68e8b05dd 0x2f3e5e78f570aa5 0x1b5a7a8cf510aa5 0xfbc4a94f579a76))) (q (q (w 0x25f414e8d7a9eb3 0x3d6e0ac83049af7 0x3d7657b80ed02d1 0x1f8c77688d51b29) (w 0x1a2c3e986b30dae 0x26643cb47d38ed6 0x3bb678e87ae9b2b 0x10147afc0ab07cd)) (q (w 0x22ec03e814e9ec3 0x370c0a74f6380c6 0x3d9e6c385189ecb 0x18c52086391b79) (w 0x3524644838a9b7b 0x1403188931ed3 0x3dae046829716f2 0x2f260768bc90715))))) (q (q (q (q (w 0x35245188d3f1ae5 0xac0d681fd1792 0x30ec21f4bc9811a 0x23414b826b04d2) (w 0x1f240d688289edb 0x52470489e29053 0x12d4270812d134a 0x29442a88351099a)) (q (w 0x213c73082431586 0xa5c4be820d1936 0x234171807f0f2e 0x133478182fe899b) (w 0x3db404682971052 0x368c126896e899b 0xa5c3e882ff1e06 0x35c7b54829811a))) (q (q (w 0x278e6b98f68934b 0x26944f18e0d1791 0x25bc126853b1586 0x98c0d68da303fa) (w 0x23414b897d0056 0xb4028817a92df 0x3b42028c2070716 0x3cfc4b48051004a)) (q (w 0x359c03f8e610486 0x23414b896f05c6 0x1467b684cd1052 0x133618883130719) (w 0x1544255c4ab0715 0x3522414c08d052e 0x12ae41488610956 0x12ac55781c31c35)))) (q (q (q (w 0x70e131808d052e 0x6d40468f211051 0x70e01581c3031a 0x36bc2ab88691d25) (w 0x2d3c0a480650096 0x20ac01582970352 0x2340e183f50116 0x12ae4728a748387)) (q (w 0x25dc7a88d9f1341 0x2df44cf8d669053 0x21860e1808d052e 0x1fc04682971051) (w 0xa5c78188609053 0xc120e1c1c3011a 0x37441ed4861917a 0x70c1358269087e))) (q (q (w 0x21840ae808d052e 0x23414b81c304d6 0x39d41fa808b1b5e 0x12aa028c05107ea) (w 0xb8c135821d0142 0x2d442741c3852e 0x3d641c540b5969e 0xc021edce4b0292)) (q (w 0x3c22146c28d109e 0xa3614683050426 0xa341ed88291b99 0x36e457b85510992) (w 0xb8c135807f12ee 0x2340458541052e 0x36e4304407f80a2 0xa5c131822b0486))))))) (q (q (q (q (q (q (w 0x3741f7894a84c7 0xa5c0768e7b1066 0x19426c838881db 0x2bac076800d019a) (w 0x27c0158eed1df6 0xa5c283826304d2 0x9346dc8aae80cb 0xa5c0328b7d047e)) (q (w 0xac5708dfa80cb 0x3c2204fc269155e 0x15045be809f1a8e 0x37e204fc29712fa) (w 0xa5c4be809f0426 0x2b0c1958304813f 0x23414b809f00ca 0x19602883f500fe))) (q (q (w 0x1fe0da825f10f9 0x1960288a2300c9 0xc1419582131c65 0x27e14b8eff1586) (w 0x248c10e8d0b155d 0x1b4474285950b8e 0x58c0ae86ad01f2 0x1f3c0468297013e)) (q (w 0x1d943e2879700a2 0x22c3e040ed80ca 0x1961fa806501da 0xaf460c851d1581) (w 0x16542e38933120e 0x22e2288891021e 0x874101814904d1 0x316415f82bd039a)))) (q (q (q (w 0x11440aa86ad1d3e 0x22c36840ed8f7e 0x1f043e587bf01da 0xb0c04f87cf052e) (w 0x1d94108808d16fa 0x363a076c05100ca 0x1e5c6cd824d183e 0x234032821116fa)) (q (w 0x3e46b280ed00a2 0x23404f8b7d02c6 0x14403282111b36 0xa5c046409f81da) (w 0x9a44498f5c81db 0x233449c824d05ba 0x3b43e883051256 0x366c6b2808d0422))) (q (q (w 0x288c10880ed1256 0x13bc6c7826484bf 0x93428b85191b36 0x145c0f880f9193a) (w 0x1f4412f81631b2a 0x27c076892b060a 0x14403282111b36 0x1b84053896c80a3)) (q (w 0x27e2658d2c80cb 0x11c2076c20f1d65 0x17c0a840f98806 0x97e0d3807e83e3) (w 0x297a08ac0c70229 0x445984263851e 0xa360a9891e84cb 0x2872171cf1d1e09))))) (q (q (q (q (w 0x1cd455443db9c7a 0x13264cc834a887f 0x124c5cc46099652 0x20a678e8e5e8f8b) (w 0x23a430c735157d 0xc8460d408f859a 0x21f60cb8dc8859b 0xfda0b9c1730b51)) (q (w 0x144a545a9810e 0x1ce18680729127 0x36a245ec4931461 0x150401b48e58e6a) (w 0x23e139808e806f 0xd3a139c3290599 0x8340d142cd8196 0xca605b88b08347))) (q (q (w 0x214a060c0c119b1 0x276c363434f8806 0x128625083349297 0x25be56e815f1e69) (w 0x11da4cfc28110a5 0x3f415f49a582c6 0x278e08286b293b7 0x31ba511c39500a1)) (q (w 0xe5c0284a31874e 0x297e053868894a3 0x29d610489ef0605 0x3c62554cdff1049) (w 0x37e41334aaf9c6e 0xa5c2a08c611e12 0x288c3fc4ae1811a 0x2d45704a2394a2)))) (q (q (q (w 0x2b0c14b830503d2 0x5dc18240b5811a 0x2d604680b5052e 0x5de028837f1add) (w 0x6b4528c50307e9 0x1dcc40f86df0386 0x57404680510d72 0xe5c0bb80b502c6)) (q (w 0x14205aca2300a2 0x351c57041778a06 0x2d4792808c8387 0x9347ae82689447) (w 0x24ac17288cd15ef 0x5dc1fa8211060a 0x288c05a808d052e 0xb740d18ae09653))) (q (q (w 0x1441bf8d9f1652 0x2d40bb83f51256 0x2ca6511808d052e 0x38c446682dd15ed) (w 0x288c594820312f2 0xc14495854118c2 0x2d40bb83f50422 0x80a4bcc08d052e)) (q (w 0xfd41088a23983a 0x70a57bc0b502ee 0x52413481c3919a 0x25e40aa89c715ee) (w 0xfd4108892b060a 0x23405a829702ee 0x8440e1892a82ef 0x70e0468297016a)))))) (q (q (q (q (q (w 0x70c1348aad01b9 0x68c0338011001a 0x3a5418287d102ba 0x2d4028837f0422) (w 0xa5c6cf81770aae 0xcac57041a3811a 0x2b0c648830503d2 0x70e05a808d052e)) (q (w 0x144195c21114a1 0x58c6b44051816a 0x70c0288b7d047e 0x5de04680b502ee) (w 0x70e02885190169 0x70c5c581a31445 0x99c0158051016a 0x23414b817704d2))) (q (q (w 0x2364e9866480a3 0x2d634480a50e99 0x209434c85cf0eb9 0xa243bb41778ffe) (w 0x57c3eb41a38cfa 0x8fe20788528387 0x1d9214bc5751139 0x155e36887bf021e)) (q (w 0xeaa44ec1d51b7d 0x6fc55c43ab9c72 0x25e6023811c919b 0x19a478c0a511e1) (w 0x1b8a033c007001a 0x8943a049d39296 0x1e3413d881c844b 0x24040a14a238eae)))) (q (q (q (w 0x294622887ce9203 0x4da55cc95112c1 0x1a624bcc04112f2 0x29443df4ac39686) (w 0x2b861078f5294a3 0x2bde3e684ff102d 0x264a594ced7040d 0xb2c5474b3180c2)) (q (w 0x18be2d1862e951f 0x84038803b1505 0x30bc0eb8b289507 0x30ec70781ad017a) (w 0x2d3e08b816c9653 0x17c42cf80011ccd 0x24cc479844907d2 0x16542cb845508ae))) (q (q (w 0x2df6087883d18de 0x1e3c111892f0f25 0x28f43af86a70332 0x194401686f30232) (w 0x3f47b18dbd0e86 0x18c0a780a1029a 0x97447783e89717 0xd4c2f5847491df)) (q (w 0x12fc5cf82e3182a 0x2e6610e89028bd7 0x81a5e4ce3d0bed 0x18c39e802f1862) (w 0x35bc4198d6f010a 0x20ac6b78651005f 0x30c670088229837 0x1b125d1c4291745))))) (q (q (q (q (w 0x14407246c587a2 0x13bc737425584aa 0x326e22d847098c3 0x336633982890dc5) (w 0x9bc1348de901ae 0xcdc43689e49a17 0x22ae1b788aa90db 0x14044f2c1fb07e9)) (q (w 0x11d455b83710e1e 0x106c5664ab78dba 0x316432c4ab7956e 0x88c72482d518b3) (w 0x304c34d86d50d92 0x112c37286e1173a 0x1b1c55b8a2908ea 0x338255bc6cf0db6))) (q (q (w 0x39cc3854d1f9a3e 0x2a4a696c4c90712 0x347c1488d2d06b6 0x24c55b86cf0db6) (w 0x32543654a938dba 0x12fc3628b9a956f 0x174c5018916992b 0xff420d86d305de)) (q (w 0x1b2c16d86d50896 0x1b94608869b00a2 0x1b6c3678c950dc2 0x233c4838b2a9407) (w 0x2adc2e985d50b8a 0x39843648d6704de 0x1a6c27e83f5035a 0x280c36f86e100a2)))) (q (q (q (w 0x1b9460886d5192a 0x1b2a501c6db0d9e 0x1b5455bc051137e 0x1b84372869b0dc6) (w 0x1b6c3678c111406 0x28bc43483ae9407 0x106c57343af8796 0x347e46989f2945f)) (q (w 0x1b2416a8e491706 0x1a6c51786d3074e 0x28be1118daa8da7 0x351e3718d2d8d92) (w 0x1b5422583af0da6 0x1b843638c110d36 0x1b6c36786e51406 0xe9c3d343af922e))) (q (q (w 0xebc64a8d468da7 0x1b5450186c70dc2 0x1b3c608869b0dca 0x29146f043af8db6) (w 0x13e436f4a03860a 0x1b5469686c6992b 0x1b8c608869b0dca 0x2adc37086db0d9e)) (q (w 0x1a6c37286d50dc6 0x1b8436d86cf1822 0xebc54988fc956f 0xa747414a93956e) (w 0x1b745498c94956f 0x325436e43af875e 0x325627f86849527 0x1a92587c105161d)))))))) (q (q (q (q (q (q (q (w 0x38dc3b481011c92 0x24fe49f84449a5b 0x1dfa6a3c95d05dd 0x27ca6a4c6ad0592) (w 0x16542e38e2315be 0x1e0a56fc5971192 0x1d326b2c68904f2 0x13e435b4d699d5e)) (q (w 0x287c5bf4d8f8d72 0x1b8c20386729b37 0xcd42d1857e9b47 0x3a41df82350122) (w 0x2ce42cb80750b0e 0x1c4c00e8407028a 0x199200ec281014a 0x22b4351423587fa))) (q (q (w 0x147c4db847f0446 0xfd419f812a866b 0xefe27c84fd0d6e 0xa2435180510d4d) (w 0x138425a4b398502 0x2f8449a8b829b53 0x2ce43384935874e 0x37266ef8a6a9673)) (q (w 0xcb26e8c3271e81 0x26d45d04de19d2a 0x2c6421049b5840e 0xafa6f4cddb067e) (w 0x30445124ae995d2 0x52c08b86f29bf7 0x380614e8e709bff 0x3826433833f1291)))) (q (q (q (w 0x346a71bc52918b9 0x43c2244d1b80ba 0x397e06981f09c73 0x1bcc0d584e315c9) (w 0x2a6c3794e6f80a2 0x72a54dce6f00a2 0x31c20e5c98500a2 0x1bcc54d81cb004a)) (q (w 0xf2407941cb80a2 0x133c1a8847a81e7 0x201c6f587d486a3 0x133e24584850fca) (w 0x223eac0251341 0x1840d58cc91af6 0x2ae449087d28013 0x3a2400449a19306))) (q (q (w 0x2603081ab040a 0x213c0288d0116dd 0x3ab413382410486 0x241488dbb0356) (w 0x90600280070016 0x101451984ab0ce5 0x26843e98ef918fe 0x9540e582411572)) (q (w 0x284003800b1b76 0xa44133821d04d6 0x380400281ab0012 0x6c403f80098356) (w 0x1a4a0d3ce01034e 0x90636f85ed14ba 0x2c1a121c4bf177d 0x3cbc29647d384de))))) (q (q (q (q (w 0x20ea398c731000a 0x23d241dc7310012 0x1a4c12083a7014e 0x3d5440d87eb0dbe) (w 0x6c472581a71076 0x69e121873104aa 0x9061eb8ab702cd 0x28a457184751826)) (q (w 0x392c0d38b19065a 0xd0c5df84c5091e 0x69e028800b0362 0x3a0c4bb829d15a5) (w 0x20f20d8c007053a 0xd0e44d8243905e 0x202405383fd1e29 0x1a3c36d84930fce))) (q (q (w 0x109456746db8ede 0x398453944258856 0x206c03081ab1756 0x205428084f907ea) (w 0x3bf2215c1a70016 0x2c212842b158e 0x69c2ca893304aa 0x10ae0038d50884b)) (q (w 0x109608784250285 0x2b9421584e31541 0x1fa2398c0610356 0x1b6c0d386dd084a) (w 0xfd428081b104aa 0xfd40d38bfb0e62 0x106c5f741b18e62 0x2d242188e5e884b)))) (q (q (q (w 0x109400380050362 0xa6c03f8b868363 0x6c40048007034e 0x97c135407f8faa) (w 0x240d387d500fe 0x39a43f4407f8362 0x2c645c8425f8dba 0x38f403f8bef0682)) (q (w 0x17c1c5407f8016 0x1fc29e44258682 0x264c004407f834e 0xfd2004c1b100c2) (w 0x3ca03fc00900fe 0x353457740f3879e 0x1e3c58f86a6834f 0xfd40d686b68363))) (q (q (w 0x1aca218c4fd09f2 0x32c61d46db873a 0x12bc0e48b70905f 0x1adc70486ac9077) (w 0x23d635584f909f6 0x174c1ef866f136d 0x34c31043df93ce 0x31c2154977819a)) (q (w 0x14246b083349343 0x13f43508529096e 0x23d254dc4f90d6e 0x1ab435b8ddb0192) (w 0x13f427d84f90d42 0x2bc0014aa1883a 0xcd401d80710042 0x2f845f18233088a)))))) (q (q (q (q (q (w 0x1ac429183a70886 0x233c3378aa10d5e 0x1a842ad86630bfe 0x12dc27e84fb0a12) (w 0x1a742a485451672 0x1112001c5290d52 0x110c5f08be31506 0x1abc3588523074e)) (q (w 0x2a2c43440218d3a 0x11fc28f83a115ce 0x1ab427480210432 0x19bc48384fb0ab6) (w 0x194c32a85ff119e 0x141c35a8d8f0006 0xe35e85290db6 0x1adc27d88610d59))) (q (q (w 0x2ae4353402189f2 0x1a8c33180510abe 0x1a9460c8f33119e 0xff401086af0a52) (w 0x1a6c35880030d7a 0x101c338847b02b6 0x1b6c1fe80210d5e 0x1ac201dc0030d7a)) (q (w 0x84357803b074e 0x802001c00307fa 0x1cc427088f5164e 0x13f43508431077e) (w 0x13ec35685070432 0x1522010c4f90d6e 0x170c3298e231e96 0x88c290864b0cde)))) (q (q (q (w 0x11fc01086a30d4a 0x1af455082191672 0x1adc28384fb0d5a 0x28dc338402189f2) (w 0x9ec41b403b9672 0x56c0b2869b0d4e 0x19bc2e186530076 0x38dc358403b8c96)) (q (w 0xec23c40718d5e 0xee357822300e2 0x148c038c63f0c95 0x9bc423889a815f) (w 0x2a6c057821d1c1e 0x13f43508529074e 0x14435384f90d6e 0x1443538ab90d62))) (q (q (w 0x1abc352803b0d46 0x1b6c001844b0042 0x5a001c6bd0a52 0x5a010c0d5019e) (w 0x226a01dc119022e 0x31476240af918a 0x37e46fa8c828467 0xefe2658ba4866b)) (q (w 0x20f2218c1191519 0x18c49e44cb814a 0xb7416f801289d3 0x1c0168b868c7f) (w 0x19562708da9068e 0x3682350cf010fed 0x101446846af82ae 0x1b6e0ad8db28d6b))))) (q (q (q (q (w 0x23cc09280e707d1 0x1114309860f0b22 0x2c2a073c3a7126e 0x3540a7815102aa) (w 0x1cc60aa8c4c824b 0xfea046c40f0119 0x319c27248378292 0x255459786c5094e)) (q (w 0x2b8c23c847b189e 0x231626a84b0908f 0x2f7c28088471029 0x202423d84791e76) (w 0x152c41048478f66 0x24de0318df291eb 0x2a0e02e80570bf9 0x2052546c5030f95))) (q (q (w 0x9f479a4a9b8a02 0x43c73286e084fb 0xd941cf4aa181fa 0x60c0ba85e5007e) (w 0xadc168819f0336 0x27b472e825b043e 0x20542f588210502 0x13f428088c91036)) (q (w 0x2942ca85970f96 0x1aec1ea8e490a06 0x5740b186950dc2 0x201c3d8871502ca) (w 0x1443ac87b31012 0x211a01fc46d0fda 0x208c11882d510ba 0x206c3e5847b08f2)))) (q (q (q (w 0x16542e384fd0a06 0x1443d986bb07aa 0x5d637087ed021e 0x1f7400ec01d0931) (w 0xff46f688210d2a 0x11ec2f584791792 0x140c40d88150f96 0x1ecc40484fd0a02)) (q (w 0x5d408f86e10eb2 0x1fb402886e1021e 0x17dc34a4175807e 0x27844238f36843f) (w 0x206c3e5847b0972 0x1443d984fd0a06 0x1cec3ba8175007e 0x358c3cd8822807f))) (q (q (w 0x39445e041758ff6 0x5d43ee833f056f 0x1443ac8695014a 0x1fec28088150f96) (w 0x37a405082b682eb 0xade3d98809067e 0xffc11c8f271679 0x29e433280f906ca)) (q (w 0x43c40387b108a2 0x5d415b87dd1046 0x24cc4838619102a 0x20b427e85010b8e) (w 0x1cec37088910b2a 0xfc3fd87ed0eea 0x14ec70f41758f96 0x349c78b82131e92))))))) (q (q (q (w 0x339c25f8e3b09a6 0x8e602887b31012 0x67c250862f0979 0xcc7b0825b011a) (w 0x188c2e180ab0502 0x114407c86190bfe 0x2b7469286ba811b 0x114407c86230b22)) (q (w 0xadc7a48304856f 0xade40d83010586 0x3b0c2a584b7149d 0x1a540ac82b704de) (w 0x3e430e8843011a 0x205411c88210806 0x114427e85011036 0x1d6439d83dd1046))) (w 0x1fec3f6877500a2 0x2363e58175007e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9150287690829002579996),(4,1121510118951084167),(7,1026919682631073931),(9,1026919682631073939),(11,1116972981198831736),(14,16626343048225313771492930977752574396438946201625),(16,9150553421901131235448),(19,8892366571509669814442),(20,118761685377159),(23,72544035629520591403606171),(24,8523364127243230101639),(27,1035928528602734689),(29,9150301219222755262584),(31,123708011561074),(36,72542633514826559015665803),(40,1581239),(50,5829684585482856890393),(51,113260302065807),(56,24897921084),(57,247616118444883903609112182790),(63,136903090692231),(68,126456722620463),(69,37783175050993310567456799),(70,869290393245245518),(71,126034796605192810220724249),(73,1425511),(77,157240632008726),(78,465519862336850895076083253388),(79,136905372328105),(86,117570471175457090184601610),(87,1589839392301080632),(90,819738701105192983),(96,788217356300263559),(114,14362787926),(115,2332704912893443053711115734433817),(118,132506654728361),(121,959382729845317782),(124,1585333595798208599),(129,136905372827849),(133,117570471193471488694116358),(136,122407096840672632358789126),(138,824242854582894622),(146,968380033428209799),(148,1013428677642911899),(149,1044962120432017583),(150,1040432130981970062),(152,66498447071048940483936394),(158,2213875024314985824278),(163,503638508511097501600358499547805483597858),(183,80273610948643),(185,30225064158939170161885194),(186,869290396198256718),(187,113648177637742084650664052),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(193,14905419600110310195234),(194,873791246241448070),(195,873793445264703622),(196,873797843311214726),(203,107214464712872),(208,10847144907794660253719),(209,1116976274834145337),(211,554661820739554943554306932761),(216,856712541380771803414999334943),(217,819750800968704134),(218,1035923583082487942),(219,1035927981128999046),(225,869290946961055897),(229,932345737978658880),(232,963870386419859479),(233,1342097980676988938),(236,95669055742090),(237,2332719768173730046861926101008415),(240,1026919682966642856),(247,869296444452053046),(248,932332544376094855),(251,299616552599018869327990562838),(253,8707899144518214492335),(268,9150666051479267893455),(271,8412728714190878818328),(272,9187564032778806100141),(274,1116998272918437945),(275,11289920813158069854226),(276,11289920815357093109778),(278,12416606359),(279,12081062034),(280,1085489020795371696),(281,968380033428308121),(282,1585386374235431003),(285,3763581666092763922438),(287,4464634536726974890009),(288,5050877131127955068161976922521756),(289,1445705512124669974),(297,11437526291494759424041),(298,1753174),(303,8486213911373840654395),(304,1414224295265525810),(305,100617461899411),(306,96768768565387),(310,571983612963129057768741756954),(313,1117025214175879373),(318,9187505475537887125664),(321,1441187618846318617),(325,131951998918686),(326,87421711753363),(329,9150666047630171045977),(330,118207567044691),(331,235848935399449),(339,75264044855604722401665196),(341,9187406391946964574286),(342,1121522214183026840),(343,1116998273120780440),(345,1116994424628682904),(348,9187505493131147100320),(358,9187559539076192723097),(364,123617277192009961460531234),(368,12886450332),(369,9187577559523090268385),(372,2398346976348290105366),(378,8301994203254759858316),(379,1080990366487117992),(380,1117015867252219962),(396,1805998431794724930),(402,103371643597287042329468950),(404,391848905736118303),(405,132504104607823),(408,129361814882671981649944602),(410,75264524642111064458494120),(413,113812943659143),(417,37782289463144991978414102),(418,1040455773166362759),(419,8523413693231168536710),(420,1035941177416278150),(421,8486466158039662133442),(423,4464634536726975143992),(424,9150634525732052992160),(425,1121523315909451977),(428,2029367048982220718102),(443,1121530462734917785),(457,131956429406266),(468,4612208486566060318776),(469,19194413087),(471,1013431425616298014),(472,117661972979858),(473,14228807826),(474,14363025554),(477,136905372786861),(478,10478313633852252463130),(479,136905372663977),(481,13892698251),(492,188030850195478),(493,1117025214578606280),(495,436943330768375441550184389349291197915186),(501,977399330801049742),(506,1425454),(520,297135835857889432578000699416),(521,15436726396),(522,1288116365048119383),(523,118211795427475),(528,8412692696941886718105),(530,118211392823431),(531,1008923972597653593),(532,9187505488733100589209),(533,100617059221639),(534,869290946692645017),(536,932332544577421451),(537,13825441839),(538,8855401009271242760281),(539,1117015867454570648),(540,9150598488137263218840),(541,819754099772031030),(543,8486475169637500305608),(557,15053106169082507141186),(563,75264044999739702894657693),(576,23757373539),(577,1884387),(585,16711983320),(588,55011954477051661538344986),(597,4611951758295274070038),(604,132504104575136),(605,2454431560583041301546289728946210),(606,1621357445551800360),(612,1035945575932575944),(613,10551947470167238500377),(614,13893132430),(615,24832032869),(616,1080977170065604742),(628,1040449725315539103),(630,1639371844329504812),(633,1013397337870090382),(634,571996610354788225285119623302),(635,131957301805228),(642,1765472633426133038),(646,544997683224911928),(657,13651113095329869389874),(662,118211392749703),(667,69822624248208381634142346),(668,28789956634),(670,16108011567),(671,16443408564),(678,131957033476281),(679,75264192533107112520720444),(683,113260301500443),(689,14351864145614343323654),(690,1121528813870129327),(691,14499438098204019736582),(692,14315123789751604543522),(693,14942159955973048975366),(694,15089733908562725388294),(695,15089887040847405711394),(696,309521584070576447955929595929),(697,9187505493130475733149),(698,3514655),(699,3547451),(700,37782916774058281973399612),(702,14499591230488700059682),(704,3219733),(707,3449113),(708,3514649),(709,113643491624268673533354039),(710,3416349),(711,26106183779),(712,3547421),(713,86871888060443),(716,1035913683047768091),(717,29058392086),(718,33853944681719847509622818),(719,1769969634775760962),(720,3187043),(721,3187015),(722,788217906391629963),(724,972895729025728659),(726,3350827),(727,30831298194872739230449698),(728,1013428124329910420),(729,3186995),(730,86445833874243850792222807),(731,136904298455193),(732,3219811),(733,3383607),(735,136905573990457),(737,3547447),(738,3383611),(739,3416379),(741,14429577351),(743,13872496542762679066649),(744,80273610948675),(749,3547457),(750,8892393559566422908953),(751,4464580488581227995158),(752,12618009843415447429145),(753,1787984033285242946),(755,1824012830304206914),(756,1837523629186318402),(757,75264524642111067478679746),(758,131948911779867),(759,19109721485375914416294164928947306530),(760,3689727159996663816202),(761,711649014735487006),(762,127007486197961),(763,1026944423119003801),(764,1035908187906162790),(765,14905428604010761609222),(766,80273610948722),(767,3383639),(768,14564114486),(769,34760196396652087829258262),(770,3514711),(772,1035945575932559499),(773,2842945),(774,414381198799003674),(776,3514715),(779,1080944184179867760),(783,3514721),(784,702641815480746012),(786,1085468127255675049),(787,1013423729370775712),(788,8412584596254762442891),(793,131956831944768),(794,224307418882088),(795,1013397337870123150),(796,13892968587),(797,74961887327300491655520345),(799,8412584596254762442899),(800,114852565094406981922807837),(801,3121523),(802,3416435),(803,3449203),(806,9187564043225576104141),(807,15235408070),(808,113812742463647),(810,8523359645636050116774),(811,207262304403512),(812,11585118278274758623261),(815,1040450275608092807),(816,1026919683100868776),(818,1585335794821455960),(819,136355549855864),(823,3383667),(827,684627416971264024),(835,101167352111273),(847,123708816752797),(848,8486511163792654278743),(855,1013410532143898771),(858,29319845736439720394178585),(865,55617339620467223978008607),(866,72846340947973834647601346),(873,36574286205931623916429337),(877,1013410532143874201),(883,103375185313602399407587406),(885,819735405792378934),(887,80273610948666),(889,864771402066083904),(890,15100805213),(891,1441187618846343197),(892,2332704912893443004169322554933273),(894,927821796849270862),(895,7637740263871517638790),(896,963869287847886934),(898,80273610948698),(900,1008886590141939808),(901,932341339932188702),(903,132505983885488),(905,252231819058208793),(907,15436054641),(909,68917073721254765286047891),(911,98967590600828),(912,62567150450249943745183770),(913,34758831188952051053969430),(916,1121528813870399686),(917,1121523865061171369),(918,1040455771153162409),(919,9187473962985214902432),(920,968380033428332691),(921,113261912318006),(922,14497276099),(923,7084063187994409631803),(924,14020088512500852293692),(926,1080990364205138054),(927,37783396492986988307406877),(933,614076899472173896322188918918),(947,9150666050926625734753),(973,4612122917624927969311),(978,15436054575),(979,4464634531228745654297),(990,864776896872423488),(994,136904768725208),(1000,1040432681274704047),(1001,6825858307258097033247),(1002,13892771975),(1003,869290946961080477),(1007,34760196392146838866862102),(1008,4612208489316584456252),(1043,1117024664017289336),(1044,9187564043226448322713),(1045,16108011694),(1046,3383583),(1047,8523364137141049614489),(1048,4543646026293627706599692049244219),(1049,13892837515),(1050,9150621011629736509529),(1051,7933045816479311978639),(1052,292766963208503318),(1053,9150666051479267647654),(1054,1288079525166702614),(1055,29058670648),(1056,19260776504),(1057,3449209),(1058,3088705),(1060,8892393559568301957176),(1061,118761685901447),(1062,1008859099196284955),(1063,103916131229862),(1064,391858252255846422),(1065,4464634536726975152184),(1066,126450682552347),(1067,194067493543961),(1068,69516998200531411834249275),(1069,3088695),(1071,131951999328286),(1072,127008090284239),(1073,4464580488581832212536),(1074,1080982121962119342),(1075,69823436044572409723961478),(1076,127008023109834),(1077,74962256293719262832951494),(1078,118211393167499),(1079,968361341193633816),(1080,113813010735243),(1081,3547423),(1082,29058392090),(1083,238050374803487),(1084,1085473625686343726),(1085,16106922074),(1086,8412526041763293757582),(1087,1080949679992873053),(1088,113813010628679),(1089,10551947485560669921311),(1090,8855301932278463569979),(1091,15436726330),(1092,16106922042),(1093,16107962426),(1094,209465354231867),(1095,8412683683694915035271),(1096,157236270161951),(1097,932353986195079307),(1098,11437526296992653131814),(1099,4243142982560129671199),(1100,113813212414091),(1101,1441220604597854264),(1102,8486322025807343886504),(1103,2629947),(1104,1445688469694595114),(1105,4611978784842518511658),(1106,557137702331033461370897154182),(1107,131955221004312),(1108,123709823656089),(1109,269901155251897012058617036828),(1110,1044962122311065775),(1111,1121523864994062489),(1112,35738154688534),(1113,123708548317337),(1114,3121505),(1115,968361891486441614),(1116,4612122900030191558685),(1117,932341340871843994),(1118,9187559539076260069576),(1119,67705712620638843091812430),(1120,6715330993791345016878),(1121,103916265373852),(1122,8744801653059095150758),(1123,1085473625417785504),(1124,3449143),(1125,4612208489316584267836),(1126,100617193595030),(1127,3383643),(1128,3579082731499056414794),(1129,2842939),(1130,2580767),(1131,1562817797959680060),(1132,80273610948732),(1133,716158662817660986),(1134,1040449725315408011),(1135,869295895233167516),(1136,62567150454755190760529942),(1137,130305081319584),(1138,8486497688185728516296),(1139,8264857495984155508782),(1140,4464634531777360658488),(1141,2629943),(1142,292764765795958806),(1143,26297162157928486757777430),(1144,2066283055127776673817),(1145,3449175),(1146,13873068498816313524280),(1147,12654984380961251581974),(1148,3088727),(1149,3209985700644520189978),(1150,126457662914590),(1151,123709555220637),(1152,562985691508891674),(1153,1040432131183337622),(1154,9150593984536427307062),(1155,3416445),(1156,1121530462063755417),(1157,9150593972441799458873),(1158,932333094467510411),(1159,116010759012502),(1160,932341891634380959),(1161,1747451636638908482),(1162,16107143215),(1163,131955221053470),(1164,197919139815464),(1165,113262583488576),(1166,131955221332032),(1167,720663362091032723),(1168,436899747295928380),(1169,94908277609961269970452530),(1170,788217356300238987),(1171,14430003350),(1172,932341340804694166),(1173,1085473625686343855),(1174,702628070175957020),(1175,309502843506551433487194472470),(1176,716155913233113112),(1177,3416411),(1178,284754017687192385712879280150),(1179,788217355561746545),(1180,136904768463029),(1181,1121524408642306150),(1182,127008023109774),(1183,3394610782210705539094),(1184,869292043183980590),(1185,9150404801458388541468),(1186,1085494517078286505),(1187,12987624833859279659095),(1188,113812742463627),(1189,7084369466306188484638),(1190,8301967191003851128991),(1191,1085473624679514269),(1192,85766269542459),(1193,1035945575462789254),(1194,68917073707743966135894176),(1195,1035913683047817277),(1196,396364600662286361),(1197,16108011715),(1198,85769557909565),(1199,105558955417664),(1200,85766269542458),(1201,136905372475561),(1202,113262583087151),(1203,113262583988288),(1204,15503745190),(1205,132502896615590),(1206,35737886253078),(1207,8412584595705207955609),(1208,116010826260627),(1209,1035896640617848925),(1210,972895731307700371),(1211,6752224489090489335836),(1212,544750442628967482334200848523),(1213,16108011578),(1214,16711983288),(1215,132505715417264),(1216,127008761110697),(1217,15033663581),(1218,127007485706375),(1219,27649384504),(1220,136347495702621),(1221,3039553),(1222,14020610960294868123708),(1223,1445719259778662482),(1224,21542199322),(1225,118211392684167),(1226,968361341596418201),(1227,864792845160399020),(1228,1695939),(1229,209461327659064),(1230,4612208486566060326968),(1231,36574286124867380446683161),(1232,100617059246215),(1233,37783396497499936803749944),(1234,1013430876934512797),(1235,1121528813869990061),(1236,131956832206944),(1237,175926222970921),(1238,113813010899103),(1239,1116979576859156510),(1240,4612231017211802386520),(1241,27649384508),(1242,8486434619096563007630),(1243,13651153631026661179442),(1244,8597218666330316988586),(1245,576930535424586147048366473271),(1246,175930249584699),(1247,4612231017210325770269),(1248,1116976274834137143),(1249,562985691508981786),(1250,1062970472231706764),(1251,1085473625417785500),(1252,309521584070553912365539541018),(1253,932333094467453063),(1254,16107962574),(1255,175929981149239),(1256,16107815009),(1257,9150449851754554531870),(1258,96216797241383),(1259,18136064262251954405949466),(1260,569499570790385335911064158239),(1261,1414215499172503594),(1262,1116999922856960055),(1263,13651108582383788974135),(1264,783720904639381663),(1265,8264843959346414444571),(1266,8707899144518214492206),(1267,37783174906860530037088278),(1268,2066283061724846440470),(1269,2066283061724846440473),(1270,4464359791307088150553),(1271,103915594293390),(1272,96218677321870),(1273,11585073225236054728730),(1274,16108011644),(1275,132506990731465),(1276,67706930164301651246252182),(1277,16107061345),(1278,136353267228750),(1279,4612095886679368613917),(1280,1040455769877454919),(1281,74962293016045332288766104),(1282,1116998272919207993),(1283,932336942758183047),(1284,68917073721256414755258518),(1285,1013428127551529110),(1286,8412728725739107090582),(1287,131954280882240),(1288,8486326530506415587462),(1289,1040449725315760270),(1290,7084252354570109820987),(1291,11585253399457786454071),(1292,8412710711340798935190),(1293,131954281717937),(1294,9150670557827942875336),(1295,8412728726839155589314),(1296,869291496448450713),(1297,9150666030035837517881),(1298,123709823377565),(1299,7969961799534721024138),(1300,9187505493132019597506),(1301,1116998273120706712),(1302,7748497284557959864409),(1303,37783396492986988307603485),(1304,34760011924705550136500246),(1305,963853889651286074),(1306,13872496542762007986201),(1307,113643639274792352479641625),(1308,8412728728488423030978),(1309,36574249060222102396944409),(1310,96218408804491),(1311,1035947225669820618),(1312,113812541137055),(1313,136904298913952),(1314,106115020226720),(1315,74960522106096258303393944),(1316,136904768684244),(1317,9150598488137598763160),(1318,74960522079071360662077592),(1319,1085495066498539680),(1320,113256207982670),(1321,1035926881885814831),(1322,75264524642054433703206971),(1323,940872213068901049325681541186),(1324,157786428899416),(1325,3579078226246335963158),(1326,1288077324264357913),(1327,684596627222290455),(1328,1292583126337929242),(1329,1121520016703504534),(1330,252231819058208790),(1331,1441220604597829661),(1332,1085497268072095913),(1333,136905372786864),(1334,869298094524833945),(1335,3394610777814538117142),(1336,8412728726838417309849),(1337,72846193220876314833387662),(1338,869290946961080462),(1339,1040449725517127830),(1340,12765709902292852490266),(1341,94905289043713214034190362),(1342,13892804747),(1343,3579082731499056414746),(1344,35063091961364546388115530),(1345,788217355763310706),(1346,1288059732078313497),(1347,396364601467592726),(1348,1085494518957400233),(1349,8412728726839155613899),(1350,13825359919),(1351,563009333223759931),(1352,4612172457769041354808),(1353,131956831666206),(1354,123709554942105),(1355,4612172457219889520669),(1356,118761685926023),(1357,15435972655),(1358,1121530462130856089),(1359,1022417731398590602),(1360,68009198436109168320929819),(1361,1013416031648391321),(1362,15101296729),(1363,1544764912113598486),(1364,136349911810141),(1365,616567892894588977933727752392),(1366,75264118786712700003614914),(1367,85763987578907),(1368,12765709898993713274909),(1369,869295894897729693),(1370,1288077325875011610),(1371,1121530462734835865),(1372,10469515325),(1373,10588976081698453446681),(1374,74962293173694961699971279),(1375,1040450275608486082),(1376,14020088509750865256508),(1377,1855566617682845761),(1378,75264524642109967228846280),(1380,1121530463808970968),(1381,8486466158039527866443),(1382,126458200187085),(1384,5866771765802547855474),(1386,12765561280205473407007),(1387,7637776301465502171283),(1388,3039579),(1389,8892357570357997478059),(1390,106115020071065),(1391,710635919714376543991970873366),(1392,8892357563211104788655),(1393,15101239456),(1395,1040450275608510671),(1396,37783211921946417352228890),(1397,136905372827879),(1398,87971601760395),(1400,27917541402),(1401,414381199000330266),(1402,544757697290793403921059741836),(1403,136354878570616),(1404,869295895300276381),(1405,23287308348),(1406,1040449725315334227),(1407,824246153520562329),(1408,16107815086),(1409,8486470661086043586694),(1410,8892393559566422908984),(1411,4612095881731566403615),(1412,8892199937223676985390),(1413,10470252679),(1414,113811131826347),(1415,27808651491859996736970781),(1416,131955221250102),(1417,227052842377241),(1418,1288116362497712187),(1419,1585380329001853016),(1420,13893214406),(1421,4612208486017445355549),(1422,299616249518986732073845473305),(1424,896312544523829383),(1425,824246703410585742),(1426,34758794281953104282992662),(1428,571990867219176207610987880582),(1429,940939013525403965817992208413),(1430,824246153117777944),(1431,1026942225639629000),(1432,118211392954503),(1433,104580053358461655569883162),(1434,7600743172038122463310),(1435,1625854446699905090),(1437,932333094467477639),(1438,4132561611054912127020),(1439,13651113095330674655303),(1440,932353985255563403),(1441,226507516026905),(1442,157788039290905),(1443,1013428124329910414),(1445,113810192195719),(1446,614090803558139176332473483398),(1447,67706930173310499835543699),(1448,87971600752663),(1449,136903694680181),(1450,972895730904850567),(1451,4243165518152600313935),(1452,972895731106177177),(1453,1666456664415027250),(1454,235851754471512),(1455,118761685942470),(1456,119311374639250),(1457,1085494518957662409),(1458,13652184952592550117426),(1459,132506990485703),(1460,614090803558053607940425924746),(1461,37783396492987538466078749),(1462,75264524642109967430238414),(1465,157236001693727),(1466,3579082729848245280797),(1467,8523368657782637453447),(1468,7637780809464249835658),(1469,123709823656093),(1470,170158133145881781158546002823991143948310),(1471,127008090284233),(1472,13624508557),(1473,12765561280206010277917),(1474,8560329705972183711912),(1475,100616455241874),(1476,127005875232903),(1477,7637816833862215655488),(1478,15436726319),(1479,1121523314097250473),(1480,9187505488733838868674),(1481,95669055742107),(1482,1121523315976560841),(1483,1013430876934512799),(1484,1040432130981806131),(1485,9187564043226448634072),(1486,136905372664009),(1487,16175136973),(1488,8486322025257252274310),(1489,75264192587193745604616345),(1491,869298093987979421),(1492,16443408573),(1493,1121528812863414441),(1494,1121523315305275561),(1495,864788446912536744),(1496,15100256345),(1497,116009685147786),(1498,1121520016703463627),(1499,132506990272685),(1500,75264229494205337832972438),(1501,4612122917624928018491),(1502,9150598488134578831512),(1505,113261912268854),(1506,810742502202245148),(1507,1044962122311327951),(1508,1085491218274820249),(1509,127008023109837),(1510,972895731307503763),(1511,136903359135890),(1512,11584893080700599877643),(1513,1121515068766748853),(1514,131951596265496),(1515,72543186845076880935141488),(1516,1040449725315375251),(1517,85770228949019),(1518,1121523315305160857),(1520,12618090910408166268950),(1521,12618090910408166268998),(1522,123159128227894),(1523,34760011924705551143452694),(1524,37783396492985339442855992),(1525,4243161012903637934102),(1526,4243161012903637934105),(1527,972895730905047175),(1528,16107061295),(1529,824246703410593939),(1530,131956429209654),(1531,3579078226249758760989),(1532,1013428126947156118),(1533,15435513903),(1534,8117414157133615882380),(1535,1049465169229701254),(1536,7084247865269100265536),(1537,74960116147105199498666038),(1538,175926223003677),(1539,131951864963100),(1540,4464548965583463874585),(1541,35738154688538),(1542,123615100291544634567647238),(1543,284752808613717738307371589654),(1544,8412728729037172129949),(1545,8412728726288393060509),(1546,75264524646614667106132162),(1547,13651153631026661310546),(1548,12765561280206010277919),(1549,1080990368567386267),(1550,16174678187),(1551,16174915760),(1552,292764214429425686),(1553,131956429013022),(1554,7084234324780115484736),(1555,8264825944946160115767),(1556,35737819144217),(1557,684582881380982815),(1558,67707778714526292569571424),(1559,873796744135131270),(1560,10469916765),(1561,292764214899187734),(1562,8486470663288824971407),(1563,8486470663288824971398),(1564,131956429406304),(1565,1040432681274695830),(1566,7158124910807975280774),(1567,968387731083485319),(1568,72846045570359781772984472),(1569,968361341193633882),(1570,8523413684433464967302),(1571,69823399115029624413929619),(1572,8523364149783889698963),(1573,127007485845639),(1574,968361891486474387),(1576,107214665932886),(1577,1040455773166624934),(1578,69823804979453883109982342),(1579,8486326528305781686406),(1580,309512818472773875027528622106),(1581,3394471157979148427290),(1582,111829918476942290041921591),(1583,977399330532155534),(1584,136905372573865),(1585,11437499272096421175334),(1586,125908511481958),(1588,1044962121573064870),(1589,129757943210096),(1590,1876080),(1591,3394610782212584628246),(1593,1035926881885814897),(1594,8523413693231168536719),(1595,1080987065670254726),(1596,614085967264501865862002835606),(1597,1121523862846480534),(1598,963870386017198219),(1599,7895909108658951888924),(1600,7158165463547197513866),(1601,1121528813870399654),(1602,1585403422101930081),(1603,1049465171377447046),(1604,1035947225669755014),(1605,16107814970),(1606,12617969311018801094687),(1607,1121502422235340957),(1608,1121528811319795872),(1609,131956429291584),(1610,113259899052056),(1611,869294244556415123),(1612,8412584591307564245127),(1613,123323420671525002857349186),(1614,8412526042313250930856),(1615,98967590600762),(1616,788217906391597191),(1617,788217906391621767),(1618,1589834447854518322),(1619,34760196396652087829258266),(1620,15034073146),(1621,810742502202261534),(1622,864790096045736000),(1623,7084337941660231131200),(1624,7084274891266185617472),(1625,7158151948349799022735),(1626,37783396492986989851140125),(1627,37783396492986990186684445),(1628,113262583357504),(1629,123159128309824),(1630,64987511270063823201181838),(1631,123709823377561),(1632,824250002012627091),(1633,228706807717947),(1634,101716571013289),(1635,121510397894802),(1636,96218878623886),(1637,16108003425),(1638,13825441889),(1639,13825359969),(1640,136355548954703),(1641,136355549659256),(1642,15033032762),(1643,725166961449361466),(1644,9150296712868308394014),(1645,10469777501),(1646,132502762340398),(1647,1013397337601654926),(1648,9187564015185411948574),(1649,51133398073373),(1650,1080977170736357404),(1651,136904701386921),(1652,1116976276981891161),(1653,126457663193152),(1654,1008892084679827514),(1655,69520060742900351029821599),(1656,15034073202),(1657,15034073212),(1658,7932924197847889428614),(1659,968374537145409671),(1660,15436726362),(1661,9187564044322738634842),(1662,4543804502870635784723267683778700),(1663,62266099893248066636038278),(1665,927825093706129432),(1666,37783175050993312446734358),(1667,15033401423),(1668,11806479223652350386231),(1669,74961333740315296645193758),(1670,103916131229846),(1671,16107815002),(1672,15369617521),(1673,14832705692),(1674,123708548317340),(1675,1121502421832769696),(1676,65289927304997658451706002),(1677,1040428282691182727),(1678,96768768532615),(1679,12802558334100885135386),(1680,129757808771242),(1681,1040449725315334290),(1682,10478165015064549482525),(1683,1121528814205984944),(1684,136905372410025),(1685,113260301656094),(1686,86871887831067),(1687,1878051626175143962),(1688,1445706061947576346),(1689,3394493676527443746842),(1690,123709555220633),(1691,7708108006276379231926934898704443),(1692,8486475167988299972808),(1693,86867928915998),(1694,1121523315976298665),(1695,136903627759817),(1696,851275998561566879),(1697,9150548930945954291766),(1698,118761685573767),(1699,175932330360897),(1700,7600923335263932358715),(1701,1121514516997619865),(1702,1008923974476701785),(1703,1117015863091470423),(1705,5829855740962542395422),(1706,16443400371),(1707,113811198828619),(1708,1117015867252736089),(1709,7896134288640320413774),(1710,9187564043223428407462),(1711,6752183951195412414550),(1713,1008889887065841751),(1714,864774697379110967),(1715,101167352152230),(1716,100059182260251),(1717,8486466127797655748697),(1718,8412728719690920362137),(1719,16108011726),(1720,128104850071694),(1721,8597218683924583137414),(1722,1121520015226929305),(1723,113262784815201),(1724,7708172398804647232075067671666717),(1726,8412728725738905682080),(1727,8458230325794783856397525666996250),(1728,66498447197157976790245524),(1729,4612208486566060294173),(1730,34760196392146838867107869),(1731,128106460790951),(1732,968380033428299918),(1733,9187505493130476003485),(1734,1022423230030520473),(1736,15384998938672229736479),(1737,111612242813070),(1738,1597518),(1739,7158160953350030549130),(1740,86871888248890),(1741,69823878811470573745021122),(1742,123709487841433),(1743,101167351849095),(1744,824246703410618515),(1745,9150296712869919252510),(1746,113810930253963),(1747,68917073748280760425775261),(1749,37783396492986988307562525),(1750,828762947488833683),(1751,131956428505135),(1752,37783396492990288788676637),(1753,824246703410593945),(1754,69823878811473873018044573),(1755,532372856547274895651708911754),(1756,1121530463808970936),(1758,932345739924988055),(1759,8486322025807343861928),(1760,1117010365533331514),(1761,113811198763143),(1762,11585046203638290464813),(1763,1121528812863496361),(1764,1121528813870129198),(1765,8412584591307564245134),(1766,126458870366255),(1767,1121515068766822581),(1768,75264524628592570807197890),(1769,1116991675178483832),(1770,103371422682229364935557142),(1771,12618581870388051640342),(1772,58034379909235001332031552),(1773,1040450275608486038),(1774,864744461010952256),(1775,132504104607790),(1776,75264524628591471094153392),(1777,6715326496793754263686),(1778,1085473625417834557),(1779,37783211917454912755327005),(1782,68917073748281861346967709),(1783,126458871267424),(1784,9187564032778806239405),(1785,13825359985),(1786,124806650757288),(1787,74962256293718160435437736),(1788,1026919682631073959),(1789,8412728717491897098397),(1790,131949516464240),(1791,475417337985142373782020735040),(1793,9150404784419448447030),(1794,123155906158622),(1795,103367622207080622914215958),(1796,69823436044572409724264582),(1797,132504909906093),(1798,968375087236792467),(1799,1040432681274720431),(1800,13688047119174080364604),(1801,68916926151810173216817350),(1802,37783396492990289057349692),(1803,1292580927314640918),(1804,123155772055610),(1805,136904768422068),(1806,136355548954671),(1807,9187577554575019221164),(1808,1035913684591624253),(1809,11437499272096421175318),(1810,12765583798203610259485),(1811,1121521114201645228),(1812,123709554942109),(1813,4612231017210392879164),(1814,85770296336442),(1815,810742502202212376),(1816,1026919682631098536),(1817,927840490828922958),(1818,828762948898177171),(1819,916113412467674390415538610231),(1820,12765556771658043711519),(1821,75264524642109965081100456),(1822,1974501),(1823,11621863147636018077725),(1824,96768767647783),(1825,1121530462130839705),(1826,963853886832238615),(1827,1008905284121591904),(1828,711654509138894875),(1829,100616455315591),(1830,963857191876902935),(1831,8892344072205646561436),(1833,1035926881885814886),(1834,98967590600818),(1835,11437373169657520111647),(1836,94911671369464737698267180),(1837,123314123386405014953541657),(1840,1121515066753458342),(1841,35738087579677),(1842,1013416029702013070),(1843,1765467134257324038),(1844,562999985562935327),(1845,12618469225971206258775),(1846,391858252256043039),(1849,968375087236817043),(1850,16107814959),(1851,123617129618052973334986786),(1852,157240296464410),(1853,7158165463545855164550),(1854,15033319537),(1855,6936682921528617173085),(1856,932345739992227975),(1857,1121530462734844057),(1858,157234122448925),(1859,1950127362490720312),(1860,100617193644201),(1861,1441283835040071792),(1862,173179188764703),(1863,12765583798204147130397),(1864,1080949679992332315),(1865,963857191877664907),(1867,50478224155869445255217178),(1868,409863304178499615),(1869,86742604520875811462660118),(1870,11843327642267988451354),(1871,927827290380263451),(1872,1841997539315113994),(1873,126454440779806),(1874,206716307021912),(1875,1121528813870317752),(1876,963870381855465495),(1877,15571148995),(1880,48362899556348220757033074),(1882,127006680727726),(1883,1121515068766724249),(1884,74960116241692341310070841),(1885,716156463526002802),(1886,1080962878159519856),(1887,111829881506892948957519927),(1888,1396207703839670327),(1889,869296444452053106),(1890,869282149592932502),(1891,12618550336945597931607),(1892,12765709902292852555850),(1893,12618536822296612962326),(1894,132506654875817),(1895,19194429564),(1897,16107143247),(1898,16107815036),(1900,7084346957657390309440),(1901,1080944184179867695),(1902,64986847178252377344000064),(1903,98967590600794),(1904,9150512885652569923662),(1905,74961887183172657987985472),(1906,309521584070549423609117614102),(1907,136347495161883),(1908,1116976276981882938),(1909,1116976278793887833),(1910,136904701403248),(1911,1116978477548707933),(1912,1040455772025577647),(1913,7932964730244871307328),(1914,5829855727767865974814),(1915,34759827313132582266462234),(1916,963853891463290969),(1918,12765664862997775466522),(1923,616568194535689516738900566168),(1925,869298643206905946),(1926,127008023109827),(1927,896264710197075993),(1928,16443449513),(1929,1544784703926820886),(1930,34759975017706603835285526),(1933,1080927140004159539),(1934,136905372786883),(1935,7084369463005371957271),(1937,8321753115),(1939,1414190210337841178),(1940,409872651033993247),(1941,12765664863547799822362),(1942,1026919682832425128),(1943,1022435325195247754),(1944,1040445325121503367),(1946,8412584595705812050080),(1947,8892344072754194415776),(1948,1747451637511389250),(1949,1026942225639661710),(1950,75264524651106718908276895),(1953,69823103674365173534285847),(1954,1085494515601440882),(1955,7651205199),(1958,783713206447235206),(1959,833266547921461338),(1962,8855446079355061403737),(1963,123155906273310),(1965,869295894964723865),(1967,12617969311017995788313),(1968,12618009843414642122777),(1969,932341340871843987),(1970,7637740264422145900679),(1971,1085476923818508455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x315211cc05f0249 0x205419f82390c9e 0x5d404687dd0a02 0x3d1c028873b0f96) (w 0x1f7201fc03f0ff6 0x21843ee408d90ce 0x5d623683fd1ac6 0x36e47538f11042d)) (q (w 0x208453583bb056f 0xfc3c7826f0512 0xb4639d8501102a 0x29ac1dd8997056d) (w 0xf1459b8918856f 0xadc41085490a96 0x1764421861f08e2 0x5d416882f10bae))) (q (q (w 0x1a5440387b10736 0xe7440d803f0f1e 0x1f2c39d8501102a 0xce34a83950066) (w 0x1cec01f82b71535 0x1404430881482eb 0x1cec1fe84070fba 0xb6431a42b78d2a)) (q (w 0x201c38a844b0ac2 0xe7e01f878f0e76 0x12c43ac832f1ebd 0x2af43ee84d31512) (w 0x20242808815073e 0x175448385d30bfe 0x6e4582882309ce 0x152c25b8519037e)))) (q (q (q (w 0x1a5417885d71086 0xadc39d803f0f1e 0x85c01987fb1042 0x2c1425b84f10a32) (w 0x5d441082b70a96 0x1e3c17885d71086 0xce34a82d1007e 0x2fc20baca8d0e75)) (q (w 0xce39d81750066 0x1dd20bacf3708f5 0x13920dcc8231cd2 0x13bc0e384a7175e) (w 0x8c459789550d8a 0x11ec4598ae314e2 0x1b847318774856f 0xfc3c782b702b6))) (q (q (w 0x17dc35d8501102a 0x13f440d85030f96 0x20243d980330e76 0x130c0f58216856f) (w 0x2e7c1ad851706fa 0xadc23a8a7109de 0x140c40d88150f96 0x1ecc40484fd0a02)) (q (w 0xce019803f0e76 0x1fec20186650fd9 0x3246ed42178066 0xfc0dc878e856f) (w 0x3aec75841b98fda 0x1e3c165877485a3 0x2321cfc03f06fb 0x20cc6258821042e))))) (q (q (q (q (w 0xff440a87cb1592 0x1404281881b0a4e 0x1fb427e88cb0cca 0x6e437087fb0f66) (w 0xe7c17785d90c3e 0x1cec01f878f0066 0xadc70440339046 0x1ecc1fe84030fba)) (q (w 0x1844c2403f8066 0x6e608c85a4811b 0xcc0a98ca305a2 0xade6208204842f) (w 0x1b82168c2ef0f1d 0xa0412d439f828a 0x13e40468814878b 0x20521eac0331be6))) (q (q (w 0x28f42fe44a189f2 0xf5601983d501b6 0x37cc5d083611425 0x17f406f8a8303ae) (w 0xcc1ea802b01b6 0x12c6618812687ab 0x74c27685ad0c79 0x16542c684b083a7)) (q (w 0x1aec74282d501fe 0x15263ba86e11046 0x16b616a8d3105dd 0x16b42f2c1050fd9) (w 0x208c3ba86bb1862 0x8147b3838a8b5b 0x1e3c02882110c5f 0x152401980630b5a)))) (q (q (q (w 0x84416845ad9036 0x1fb42858a9685a3 0xcc031838906aa 0x1dd42d688230d76) (w 0x101c7af45ad8a92 0x2cf42f28f268c6b 0x139c57588210a66 0xe446188a8f0abe)) (q (w 0x205440d85c5120e 0x13fc27d85d30baa 0x1ec40ae878f05de 0xb542a485ad0f96) (w 0x33c435d88230eea 0x24843fd43918b5a 0xa242a1869502c2 0x42c05982268a93))) (q (q (w 0x16cc0a288a3020e 0x244c3708f2703ba 0x142c1b68153167a 0x1ec438a8c090d2a) (w 0x174c2e2882d100e 0x43c3f641079136 0x50c327c775044f 0x1fec0ab87158dc2)) (q (w 0x226c2e9882d020e 0x1dd429985350a92 0xcc2083c3911046 0x20e43ba80a10a72) (w 0x1dd411385498eb2 0x54408c8ad0844f 0x333c03180091b7a 0x89c37081570ff6)))))) (q (q (q (q (q (w 0x20841c880330eb2 0x208c2af8561020e 0x41e151824e8013 0x844113c9c30f1d) (w 0x1564238424f8066 0x58c3fd85cf081e 0x3b0c18188210d2a 0x1444958759054e)) (q (w 0xb2c16a878f0d76 0x210c30c82bf0586 0x16542cb882d0b8e 0x289239dc0331012) (w 0x158417287b18896 0xc0c52284e709e2 0x12dc47a480782ba 0x9bc40385131a4e))) (q (q (w 0x1b82403c15d060a 0x93c40388398286 0x13ec27f881b102a 0x210c2e685750f96) (w 0xafc2e286630b92 0x201e0b183908b93 0x20e21eac3d5029d 0x11ea41cc03300c6)) (q (w 0x11e441c88479e76 0x17342ba88071012 0x112c4c6485d857e 0xff440d824f08ee) (w 0x21743e585c909f6 0x201c15f85c50cc6 0x13e400e86e0849f 0x35f41fe80630fba)))) (q (q (q (w 0x1a7c6c0847b108e 0x91c4108df306fe 0x206c72a86950542 0x824108820d1d86) (w 0xb5418183010d76 0x1d64403824f0586 0xcc3d9880900a2 0x93e678801d844e)) (q (w 0x11de41c8f430281 0xcc2e4c21113f5 0x39f242ec01d0ff6 0x269c15848a3803a) (w 0x6440c58ab30386 0xcc12788390e76 0x228c40d885d00a2 0x79c69382b091eb))) (q (q (w 0x1440c88ab30386 0x29140aa86e083cf 0x79c39d8e5508ee 0x23d41028203034a) (w 0x1443ac8033049e 0x79e451881b10ba 0x17344f785751071 0xc0c52282bf05ca)) (q (w 0x79c35d839105aa 0x79e42e8033049e 0xb940c581e31b7d 0xcc1c88303148a) (w 0x62c44e447780a2 0x227602880330317 0x9bc37088f10d29 0x20244958ba712de))))) (q (q (q (q (w 0x228e02887590066 0x57c3708a850d29 0x39540e0830502aa 0x80c0cc88a305ba) (w 0x227439d8839040a 0x1d64019824f08ee 0x27ec0f3885d00a2 0x706113801d0ff6)) (q (w 0x208a0f3c2d10065 0xa2441041c18382 0x103c01f86948407 0x89e250881a807f) (w 0x1e3a127c29d04d1 0x1dd2134c0330b92 0x240a00ec1cd003a 0x30c61d42d1847a))) (q (q (w 0x12861088f5a88ef 0xe2a2e4c15f0859 0x16d4019473b9b0e 0x176c6a382688b6b) (w 0xd543f68e250c26 0x333c08f8033135a 0x26f43058a7884d3 0x325c1ea460b9046)) (q (w 0x8446e581551036 0x1fb4305878f00a2 0x202403189ad06aa 0x9a435d82170066) (w 0x55439b43d5999e 0x22ec2f287ed0d76 0x1dd41ea80fd0066 0x33c3ee8d63199e)))) (q (q (q (w 0x333a305c46d0176 0x3f4019860b1252 0x1aea305c77507aa 0x9a63ba821704d2) (w 0x66451e8dc30bf9 0x1aec0aa878f1866 0x1f2c6de85e50eb2 0x28413486951e8e)) (q (w 0x182c5418151029a 0xcc3ba83d501fa 0x36f4619875884d3 0x8140cc86950142) (w 0xf56019826900c6 0x1dd40e680fd0381 0x1e3a2fec0331222 0x24a445d815507aa))) (q (q (w 0xf5613480330bfa 0xf5435d85e50381 0xcc48881cd0eea 0x16b2134cccf04d2) (w 0x85e6678269042e 0xfc7a242698e2a 0x27ec41187ed0cca 0x333c134882d0c32)) (q (w 0x43c1658548807f 0x1443c787ed0eea 0x208c10b86e104a2 0x7040e6802684d3) (w 0x1b843ba87ed021e 0x205427c881b042e 0x9e1348033007e 0x1e3c41189bd0ee9))))))) (q (q (q (q (q (q (w 0x174c01380330422 0x85c3708143105a 0x193c370402793f6 0x11d2013c027042e) (w 0x9ec58283fd1c26 0x1d64287882109ca 0x3bc4256872903f2 0x1e3c4048b63096a)) (q (w 0x1f7401387fb0422 0x55c1c8403f8066 0x51423c81f98dc2 0xfcc5af80a10796) (w 0x85e01387fb07f2 0x106c34a85dd1041 0x20b410b83fd083a 0x208c3ba89bd0ba6))) (q (q (w 0xfc01387fb09a6 0xcc3ee82110f1e 0x1d644178694807f 0x9bc019827b0512) (w 0x208420d8ea6842f 0x9c3fd826f042e 0xb8c1248ea6842f 0x35c1cf42698836)) (q (w 0xb8e01989030142 0x16c435d8e490961 0x8f417182af0bee 0x1fec3d98809048e) (w 0x16342e9882d004e 0x1fb410b82f10baa 0xabe411878f0596 0xb8461881051afd)))) (q (q (q (w 0x1dd43f688230d76 0xabc58386e11bf6 0x208c3f6877504d2 0xcf410b82f10baa) (w 0x82c3c78e55007e 0x1ecc4048211041e 0x1f7401387fb0066 0x71c0df84b2807f)) (q (w 0x382458c8a1e837f 0x286c0df81e11e62 0x202427d87cb067e 0x9c3fd80330f66) (w 0x6fe01f881b0fba 0x1a7c6cd8c111b01 0x395416e8301048e 0x6fc1048163041a))) (q (q (w 0x1fec01987b31012 0x189a0dfc7dd004e 0x20246be8df3067e 0x1f7401387fb0f66) (w 0x6fc1c8803f1036 0x202460f8a1e807f 0x9c3fd803f0f66 0x9c3fd84750fba)) (q (w 0x71e1c8847a837f 0x6fc1188b7f1822 0x9c3fd87b31012 0x1f2a0dfc03f0fba) (w 0x206c3d984fb1c12 0xfc3ee8b77037e 0x2f2c3e5403f8066 0x206c01f8a1f09f6))))) (q (q (q (q (w 0x1ecc40487dd037e 0x126201fc0270ff6 0x22c408780a104da 0x2c644d6832f0dc2) (w 0xb2c27d87cb06b6 0xfc3f687750066 0x43c24c41bf9046 0x2c644d6832f0dc2)) (q (w 0x37cc3f6803306b6 0x1dd40df878f00a2 0x71a0dfc3fd007e 0x1fec3d988091826) (w 0x6fe0df8321004e 0x1e3c0e3c80708f5 0x43c4168a5c842f 0x26f434a86e10ba6))) (q (q (w 0x1fec1c8816102ae 0x8c64118775004e 0x1ecc4048a2908f6 0x1fb410b80270ff6) (w 0x1fec3d988091452 0x206c0df803f004e 0xabe49b86e0842f 0x71e01381c70ff5)) (q (w 0x2ef2171c3d108f1 0x8241068e5505ba 0x29c401983050602 0x9c3fd87b31012) (w 0x3454171832c873f 0x9c3fd87b31012 0x1b841aa8d9085c7 0x20e403183870b2a)))) (q (q (q (w 0x112c6088847069a 0x1ecc40482e31b02 0x37cc01387fb0066 0x331472a8245048e) (w 0xacc4118033003a 0xf743ba8807073e 0x71c5388217007e 0x1ecc40d81bf1012)) (q (w 0x6fe02880270ff6 0x6fc550810f055d 0x1dd401387fb0066 0x1b820dfc7ed1036) (w 0xcc07e810f1176 0x20b441c8206838f 0xcc0d682ef0ba6 0x81c760814e855f))) (q (q (w 0x16ec44188390dc2 0x273c13d85d3105a 0x71c00e82af0eb2 0x13ec3e587ed0462) (w 0x208c0df878f0596 0xfc01980270ff6 0x206c10b88210eea 0x134c4fb8dfa803b)) (q (w 0x20242da805d068e 0x1b8400e83dd0f66 0x1d643ba87ed1106 0xcc01387fb007e) (w 0x1ecc1c88174837f 0x71e01387fb003a 0x16343f68c311a49 0x1e3c4ae82ef0baa)))))) (q (q (q (q (q (w 0xcc35d81c70422 0x74a0e3c775003a 0x111c0ee803d06d2 0x26f42e988cf151e) (w 0x7cc0e086f503a7 0x1e3c01387fb0a0e 0x6fa0e0c0330422 0x52c54181fd019a)) (q (w 0x3f408786e1029a 0x26f42e9882d0382 0x71c3ba82110f1e 0x1fb4019801d1046) (w 0x743d98174837f 0x760df80270ff6 0x208c3f682431379 0x29c0b1878f0eea))) (q (q (w 0xfc00e81570dc2 0x20240e385f70d2a 0x763d980270ff6 0xc0201fc1651ad9) (w 0x321a0dfc2a11272 0x13741c388071afa 0x145c03089b909de 0x2024108862f0a32)) (q (w 0x1f2c12880330f66 0x206c01387fb09fe 0x70600e881509f2 0x136c28b84e303f5) (w 0x206c27f87cb0066 0x71e00e881509f2 0x2c520fdc73b040d 0x174c41681fb00c6)))) (q (q (q (w 0x145c28881e70fda 0x13fc3e582510066 0x7440a84f91036 0x7f628789b883f7) (w 0x1b84614821f1861 0x2a3c3d9880900c6 0x1fec27f87cb0066 0x139c00e8815004e)) (q (w 0x208c16581c703f6 0x26d43ba81c10f1e 0x1f2c1288033038e 0x70600e881509fe) (w 0x89a0e3c4f91035 0x2b343e541fb803a 0x85e00e881509fe 0x2024514821f8836))) (q (q (w 0x89e01387fb0f66 0x2d0c34a81610721 0x7043ac80510f1e 0x208401387fb08f2) (w 0x29c0fc4231844e 0x210c2a5849d07ce 0x1a5414482f10bae 0x2af43ee821714e2)) (q (w 0x8c42ff84ff0f96 0x11e40fd82271042 0x9c3fd87b31012 0x1443c7801d102a) (w 0x7e61fe81c10eb2 0x1f74031828900c9 0x29c450f88470d2a 0x202427f82730f96))))) (q (q (q (q (w 0x1443c7801d102a 0x1fec23981c10eb2 0x1ecc0fc8033004e 0x87c15c40339042) (w 0x11cc3d988090066 0x71c01387fb03f2 0xdf2019c01d102a 0x208c0e0875900a2)) (q (w 0x1a546f0820280cb 0x1ecc40485f708ca 0x79c387878f05e2 0x7043ac805100ca) (w 0x9c3fd803308ea 0x1fec019847b0722 0x241c00441e7804e 0x112c03281e70baa))) (q (q (w 0x9c3fd847508f6 0x7043ac80510f1e 0x7440a81c70066 0x760238c008013) (w 0x4bc4bc8db502d5 0xa3c42782471d26 0x240c0d687890efa 0x1040288caf1c1e)) (q (w 0x9c76c8cac804f 0x24cc4838b2b0d4e 0x43c0a085950b8e 0x1dfc00487930f06) (w 0x32bc37986cb00b6 0x383c66280a10ebe 0x4b400e81ad0402 0x39fa013c0511206)))) (q (q (q (w 0x6c460c81e903d6 0x165414889330026 0x43c77281410f22 0x257c00487930f06) (w 0xce13780510f12 0x1063c18f131d95 0x1b2c3c080330cfd 0x33406880bd00ee)) (q (w 0x804662801d004e 0x1443af81ad025a 0x7648180a11c1e 0x1e4c3c1837f16f9) (w 0x1e1c3bd865512be 0x1e04050875f092a 0x365c36581ad1b6e 0x240c00e81d70efa))) (q (q (w 0x101c2ef401d80a2 0x1e0425b8e270f22 0x12cc25a86cb0cfe 0x940638cf71992) (w 0x9bc00e802d01a6 0x1444818e0f0142 0xe0c4ac401d835a 0x1443c081cb0efe)) (q (w 0x724787812a804f 0x1441158d67056a 0x196071801d035a 0x1945c38e93004d) (w 0x1443c081ad0276 0x283a013c54101c6 0x33143bf84d70a2a 0x24a439688cd0392)))))))) (q (q (q (q (q (q (q (w 0x1d2c11e8083056a 0x2e2451e8c2f1902 0x1df42a080270d96 0x38c028801d035a) (w 0x1b2c0538040804f 0x1e341cb877f00c6 0x754664820115c2 0x8ac6b3829b195a)) (q (w 0x743af81ad0f12 0x14401387910f02 0x1240e5891a8083 0x6340c88d5d0f1a) (w 0x9c3c88041045e 0x9e028801d035a 0x18c36580a70065 0x2b843c683970efe))) (q (q (w 0x1ec0ea8cc90402 0x359c1178cad0106 0x101c3c88e61175a 0x6b43c4802707fa) (w 0x1443c0801d0ebe 0xce1d381da804f 0x1dfc03186cb0f06 0x20ec096847f072e)) (q (w 0x2b840f0829d0f1a 0x6b43c4822b1ace 0x2400e821d0ebe 0x10602887251d12) (w 0x14a4290859b0c95 0x1e443c9847f00cb 0x2ca43658d5d068e 0xa3c05080c30092)))) (q (q (q (w 0x8bc5c3817d0322 0x6b43be8e890082 0x243c0801d043a 0x1c94013867f1342) (w 0xa64796404180a2 0x1043e88201047a 0x6b43c480270cfe 0x9e0288725003a)) (q (w 0x8bc116854d0b51 0x1060c8820b1ace 0x124025850f09c9 0x104330822b0312) (w 0x1e243be88ad068a 0x3a2400e81ad00a2 0x1943c94041825a 0x30bc0248d5d0f22))) (q (q (w 0x2e1c6cf86cb0142 0x1984115823d1966 0x8740d687890efa 0x1260288009003a) (w 0x8b40438a771235 0x82c6b3822f0f1a 0x10423f80490322 0x14400e81ad025a)) (q (w 0x3b745c340419d12 0x1040eb81e10456 0x6b402887891d12 0x13843964041803a) (w 0x80411e81d50cc2 0x7401380410fa2 0x14439281ad0f12 0x141c27e8633003b))))) (q (q (q (q (w 0x10627d8692804f 0xd6c43484f90d21 0x1a143478683143e 0x1961398abc8093) (w 0x21a403280490d25 0x287c20d868506b6 0x19fa024c68f0d06 0x26f4032c5031bbe)) (q (w 0x151432e85db0cfa 0xff400486990a52 0x12dc024841b0d2e 0x287c2778517173e) (w 0x124020868f0d06 0xb2c22c8b0e8083 0x1ee02084748093 0x58c33f8a050751))) (q (q (w 0x112c3448a2f0ce2 0x1a5c020847508f6 0x19f434c80090cf6 0x4ac29480088257) (w 0x22095c6970d32 0x19fc16586971c56 0x19f434c812b00a2 0x4ae02084750896)) (q (w 0x10403d8b9d11c9 0x140433c407b8256 0x241c595867c831b 0x174c2ea85c5119e) (w 0x140466e41b194ce 0x1446e781b71c5e 0x154c13781b10cfe 0x11d4425869107ae)))) (q (q (q (w 0x59a0d8c041077e 0x2ed40c68211135a 0x240d8832d1c9e 0x2e7460886890ce2) (w 0x4ac03d847508f6 0x104341868f0d22 0xf2c5af407b8d32 0x192095c47507e6)) (q (w 0x63628c8065937e 0x1f4433d8a2f0cf9 0xfd4421854704de 0x139c2ad85030cd2) (w 0x63425b80650a2e 0x245cd86970a52 0xcf460886710d12 0x1a3c23a844b0256))) (q (q (w 0x1ec55f86850d32 0x383a032c6830082 0x3824342407b843a 0x13f427d869107ea) (w 0x14095c68309f2 0x63602080650d26 0x54403289310d25 0x2f520d8c18d10de)) (q (w 0x197c01741c180ca 0xfe41fb80850cee 0x63443781c107ea 0xbe03281b10082) (w 0x1a4434280291309 0x10427c84fb0256 0x34da014c0650d26 0xecc68c40658596)))))) (q (q (q (q (q (w 0x318c72082ba831b 0x6c611185c30aee 0x70608c811702f5 0x71e226844f1225) (w 0x1d5a0e4cc950d21 0x375a0f3c6930156 0xa20f4c68b0156 0x35541fb41f9814a)) (q (w 0x80e56f814083f7 0x10fa10bc3a711dd 0x87e18a831b0836 0x3920fcc1f91c89) (w 0x89e1fe841b17c2 0x1d92115ca2f0f21 0x140c3e787bf1cd2 0x8be1fe83e4845b))) (q (q (w 0x33aa118c3a71bcd 0xb2c15e423d803a 0xb2c0454243821e 0x27f45288852851f) (w 0xace6a986e2855f 0x7ea171c8850ee5 0x24246a580cb0846 0x2d3c0a840cb853a)) (q (w 0x17409241fb829e 0xd1e0aa81b8867b 0x290a1a6ceeb0ffd 0x139c2b0437d82ba) (w 0xe7e13d8b6a8723 0x32ea1d4ccf50dd5 0x8ac35343b389d2 0x241d981570836)))) (q (q (q (w 0x52c3af879307ee 0xece71f86588457 0x88c1d98cb10d4d 0x376411583a10012) (w 0x1dfc3af87930296 0x19943c2422b89d2 0x17343c8861f14c6 0xfdc32c8a2f07fa)) (q (w 0x2404286a70446 0x1e4c3c1822b022e 0xc2115cef30ebe 0x8ac3798caf035e) (w 0x149c2af40319de6 0x9bc331878d1b72 0x275c2e2879109f6 0x376416a8659145e))) (q (q (w 0x4643bf87830d4e 0x249446e814f01fa 0x8ae3af822300ae 0x1e4c35386590f05) (w 0x38243bf43d18ebe 0x1e0c33283fd072a 0x1df41e881570f0a 0x1a9a1e8c0050f26)) (q (w 0x16940dc80fd125e 0x16f430f85c707a2 0x8ac050825d0b82 0x6643af87930446) (w 0xc60048031147a 0x1402b81d71741 0x1e1461f8cb88457 0x1c0a8811b02ae))))) (q (q (q (q (w 0x8ac5d08ef3029e 0x18c67543d18062 0x27fa1e8c03107a2 0x7021eac7831aae) (w 0x24a41ea86a7187e 0x3bcc1e881cd19d6 0x1d7c3c9877d0456 0x46449241c18062)) (q (w 0x15c513814a87a3 0xbc5a3815b083a 0x13a466b8764805f 0x34ca1eac0c5029e) (w 0x1a941ea867d04f2 0x7064c181c11572 0x23b21eac5290b9d 0x24940508a3d0332))) (q (q (w 0x1ddc1348a7288cb 0x1a9427d89bf0ee6 0x1d943bc87690382 0x174c2dd8c630ede) (w 0x81c4f882eb0332 0x13c0268ab91426 0x4423280fd0232 0x388a026c25100ae)) (q (w 0xbba134c5d30b76 0x28f2232c1191572 0x4ac34944738952 0x3141f78a051d4e) (w 0x1192095c26f04a2 0x3f455c81c11d3a 0x4ac0a883d1005e 0x1402684ad04f2)))) (q (q (q (w 0xbe12882e700ae 0xd1433b88dd1a05 0x12fc34980c5019e 0x19dc014802f0d16) (w 0x33c1a28279140a 0xbe06b82e7018a 0x13437789e711b1 0x33c0508345005e)) (q (w 0x100c3f7402f85ce 0x34e421f404d8fc6 0x70604b81368257 0x4d21a2c26f1bc9) (w 0x1af208ecbfd023a 0x7e209ac7fd1d1e 0xe9c55d443f82ca 0x56c502449994ba))) (q (q (w 0x22ac2ae44a982ba 0x50a258c5290e72 0x369c5bd44b3821a 0x2c1c3a044dd82c6) (w 0x1d3423d81570d8e 0x28143a186010eba 0x145630084748a1f 0x143e30088ff0a1d)) (q (w 0x11ea2a4c6011c51 0x13e43ab454d8c02 0x139c547459b8eaa 0x304428781030e82) (w 0x1d0c3ae84750896 0x1d1c3a9816302c2 0x180423d859b0c02 0x16a66da84748b4b))))))) (q (q (q (q (q (q (w 0x304c0b083530a1d 0x18043a3875308f6 0x18042d445ad8b4a 0x16a63a987470b4a) (w 0x2e6c3a68d4317d9 0x19ec2d480e50a2a 0x18043a387530bee 0x1d2427d87570b4a)) (q (w 0x14562d685490d8e 0x25b22d2c10f0e99 0x24043ae45a984de 0x362c2d2c7430b4a) (w 0x152436387470ea6 0x17dc28745498e82 0x1524287c7470ea6 0x16b674e86f68a93))) (q (q (w 0x1fba2d8c9e30fc5 0x195c2a345b5820a 0x16d435e45dd84f6 0x4141648c5a8b6b) (w 0x68412b45df8446 0xa9400741a184b2 0x32438445e5853e 0x182e04686fe8bfb)) (q (w 0x189e302839d1ba9 0x21f2327c0cf1859 0x14a43d346579ae2 0x33cc16a81268cbf) (w 0x2e0c08286130b22 0x1a12093cce5074e 0x27f436945918a06 0x198628187bf0f9a)))) (q (q (q (w 0x189e71186270b81 0x327a334c0ab1c45 0xe0c5f146798546 0x38da1c1c60f11e6) (w 0x100c2f7468f9c22 0x1a7e2288b568d2b 0xe0e1d383830889 0x1aee3b98bf70d71)) (q (w 0x1c561648e9d1809 0x18045f08223154d 0x6bc103472587fa 0x347c747472d80ba) (w 0x1ae43ab82e30e6f 0x20fc303473b8ee6 0x1f023c0c2790eeb 0x92419a47899ab6))) (q (q (w 0x83c1058ea71592 0x187c23881e88493 0xe9c2f041e98c0a 0x1e9e22586028f1f) (w 0xbaa3d9c9890ff9 0xe5c75e42eb84f6 0x1f764cd855c8f97 0x2e723f6c15b1399)) (q (w 0x235a3fdcac516da 0x38b418084450586 0x10b464f8add053e 0x83c69348078ed2) (w 0x41c27d8c9f0ee6 0x3d8c03c80830eca 0x41c23286ee820f 0x1584293877709ce))))) (q (q (q (q (w 0xb8455c855f0e72 0x328c46d8e2d0ebe 0x16dc44541078ef2 0x14a452287770422) (w 0x41c2168807193e 0x184c308866b0bb6 0xe9c46d8e2d088a 0x328c07e87690ef2)) (q (w 0xb0c4f98600820f 0xb8615483010aa6 0x1d6c4128a7b0d79 0xddc55442e185c2) (w 0xff423844659306 0xa7c1bb85530fc6 0x11947958edf0fde 0xb842e686110c3e))) (q (q (w 0x93446f42e1885a 0xaa46e9424d8602 0x10b4170824d053e 0x2f145178ede849b) (w 0xb8614f81ef0e3e 0x11ec4c181271871 0x49e07880a10e4a 0x26b409387230e99)) (q (w 0x46c51e804f0332 0x92c07880a100fa 0xc0425088df0586 0x10b407e824d05c2) (w 0x1bfc27a407d87ea 0x363408c828d032e 0x328c216807d15ba 0x1f612a83f5020e)))) (q (q (q (w 0x3c655c8a150f25 0x192083c4591e55 0x380c2ed81278cc6 0x41c58d8613119e) (w 0x38f4665424d88b2 0x119627c8c6a85c3 0x31ca250c2cb1021 0x123427e83f5115a)) (q (w 0x64c0ca818f091e 0x123c23244f598da 0x13f440244658922 0x25f475c44919c7a) (w 0x64c0c7819504de 0xab421784928e47 0x11942578800855b 0x2d62217c48f091a))) (q (q (w 0x23ac1754493883a 0x243b784a118c6 0x65465687230ea6 0x664156880d0326) (w 0xab60c784f5085e 0x1432250c5bb18c5 0x10aa257c27b0806 0x36429644f581b2)) (q (w 0xab417087f48e47 0xcbc05b8216855b 0x31940cc84ad0e02 0x88c232842f1002) (w 0x12343f3876f0012 0xab40288753091e 0x6540c9818f1956 0x6bc03e88a4831f)))))) (q (q (q (q (q (w 0x1194217880118ca 0x12441fa80631176 0x63c0ae80510326 0x2417087f5055a) (w 0x63e71e88051a22 0x2043858ea307e9 0x65604083b48327 0x17cc025819310d2)) (q (w 0xf0c0c9c081004a 0x1f5406e4115822a 0x152a06ec081022a 0xe2a08ac3e511f2) (w 0x37606e83f10326 0x64e37985a91cf5 0x17e20d7c10f14c1 0x20f210bc50106c2))) (q (q (w 0x12c0c941af835e 0x20418a80a10716 0xfb45f780dd00a2 0x1daa025c195070e) (w 0x21420c9c7e3035e 0x28412a832f0742 0x12e02583f101ba 0x12c04087d501c1)) (q (w 0x37621388248097 0x3c60788ab90ebd 0xab63f584f90fd1 0x1de2170c2111b25) (w 0x1d021e1c7f1035e 0x1bba213c74d035e 0xe1c38283551e52 0x17cc02583f10742)))) (q (q (q (w 0xfc41c58081004a 0xfc4449442f8096 0x10bc4a4804b085e 0x11ea025c04b07e2) (w 0x20406f815b16c2 0x11ec0a4838a885f 0x119602583ed07e2 0x12c23287d5085d)) (q (w 0x2046638474885f 0x2d84025842f01ae 0x12c21780d70102 0x12c06b8254885f) (w 0x31dc419804a88cb 0x12c069842f0102 0x123e1378266891b 0x1246197877507c5))) (q (q (w 0x119420283a10142 0x72c18a8c2f091e 0x12c0698bb3165a 0x12d410b45a98102) (w 0x1bfc1fa8a9f0b52 0x20402580d31766 0x85c2488386842f 0x119420283a10142)) (q (w 0x72c18a8c2f091e 0x12c0698bb3165a 0x11bc52a42178102 0x3be43048d591466) (w 0xec4197832307c6 0xe842e985ff0716 0xf3c67e43e380b2 0xec4663814d008a))))) (q (q (q (q (w 0xb0c02c8a7d0712 0x28402883e305de 0x123423280c3085e 0x20402580d7042e) (w 0x1e0c6ee86b48763 0xe2402883a106aa 0x85c02c83b10cfe 0x119402580c300a2)) (q (w 0x85c1b08708842f 0x10bc02580d30102 0x34c10b88bf0712 0x10bc1bf804b0102) (w 0x2043ea80de842f 0x24c2fc40df842e 0xfb41b088670dfe 0x20418a80df01aa))) (q (q (w 0x3140ca40df8096 0x6e2025c04b01be 0xfc41da40df82a6 0x12e02583870102) (w 0x317c5738da51741 0x12c002805100b6 0x65602583f28103 0x17940f58871025d)) (q (w 0x57c536830301d6 0x85441540eb831e 0xb7c2f2800f060a 0x2040af8add01d6) (w 0x3840258ae701b6 0x3e0c78051000a 0x4bc16f85e501f5 0x114436832d0132)))) (q (q (q (w 0x44007804f06ba 0x1407080db02be 0x1082007c18f00a2 0x4400783ef1132) (w 0x14400280db01c2 0x10744e6400f831e 0x14400280db01c2 0x63c3144045801e)) (q (w 0x57c23d89cc8097 0x1406d800f008a 0x12c536400f80a2 0x12e15288c6808b) (w 0x253c2f2408182be 0x57c0078081008a 0x63c028800501b6 0x63c0e18c9c801f))) (q (q (w 0xbec1bd8516808b 0x382a040c133026e 0x1a7c3a440998426 0x19843a7875d0e9a) (w 0x3866ac83f50b22 0x348456d82a10e5d 0x13bc1b8870f04e6 0xb7413e40eb831e)) (q (w 0xaa457a40fb831e 0x38c416f805305fa 0x63c19380fb15b6 0xb74647811c80a7) (w 0x37c410883f514a6 0x34841ba835f0a2e 0xc741938dc700a6 0xc8450e80eb09de))))))))) (q (q (q (q (q (q (q (q (w 0x145a029c18f09de 0x13941ad8e330656 0x13bc5348e311bea 0x2660298099031e) (w 0x2c645af80e101c9 0x76427284a701c3 0x20409c80431702 0x14457c829f048e)) (q (w 0x2428882dd064e 0x26428b81910422 0x10e27788ff00a6 0x1392040c32701c1) (w 0x4bc04084a71726 0x644028829f048e 0xde41b8830105ba 0x84400485110086))) (q (q (w 0x23fc04c82dd0a2e 0x2922021c4ef00a6 0xc9c0298043097e 0x14e0c7832c8087) (w 0x2552040c18f0841 0x63c5044099831e 0x3ae0c78a0c81c3 0x21aa07dc18f111d)) (q (w 0x63c555411d831e 0x4de0c78a288267 0x4a09cc18f14e1 0x63c5cd4013831e) (w 0x9ce0c78b90842f 0x305213ec18f0851 0x63c60942df831e 0xc560c78c9885fb)))) (q (q (q (w 0x3272190c18f165d 0x63c50c432b831e 0xd760c78466865b 0x38c21afc18f0ae5) (w 0x63c4144371831e 0xde60c7871a86eb 0x2a2a1bdc18f1579 0x63c6f643b1831e)) (q (w 0xf3e0c78c10876b 0x21f21f1c18f14e5 0x63c15343ed831e 0xfbe0c785f6854f) (w 0x362a1f8c18f1e75 0x63c79a43f3831e 0x7860c781e08843 0x2e8a214c18f1bf1))) (q (q (w 0x63c362442f831e 0x119e0c785ea88cb 0x3742246c18f15c1 0x63c4234491831e) (w 0xcd60c783348ae7 0x37ea2c8c18f0c7d 0x63c6da45a9831e 0xae60c782b88bcb)) (q (w 0x137201fc18f007d 0x63c51c44dd831e 0x17de0c786568bd7 0xf120c7c18f0491) (w 0xbbc36542498156 0xc341878c16878b 0x844031862e8c13 0x145c1b980808c53))))) (q (q (q (q (w 0x21821b9cabf10d2 0x18fe326862f84e6 0x8442e48add0089 0x1d84794879c808b) (w 0x277a2e4c30d0616 0x38e2326c30d061e 0x1e8232bc30d0616 0x1aa42258451144a)) (q (w 0x1ee43ce86590886 0x192c32485770c22 0xc3418582230c9a 0x1d842e486cd0012) (w 0xc341858ec88887 0xf6e5b383da8b93 0x21821cbc3970f29 0x18dc354464d8836))) (q (q (w 0x112436680fd020a 0x1126186830b0cae 0x81231bcf290d99 0x8d4032420f841e) (w 0x1ed42df82f08cc3 0xff429385290bb6 0x17244688a810c26 0xc3c18587b908a2)) (q (w 0x1443bd8009061a 0x1e7422187450f42 0x152c1378c3a8b7f 0xff44a484b71e5e) (w 0x314c19f886118d2 0x18243dc45c9835a 0x2432b860f0c8e 0x2a043d886a88c27)))) (q (q (q (w 0x1b343dc8529196a 0xc3c185879d0c26 0x119c3da8009061a 0x184e2df8761060e) (w 0x1e521d8c3b110d1 0x13f428187ad0c26 0x14043d446138e4e 0x2a02309c7270c26)) (q (w 0x112c3dc879d0a52 0xc34187830b06f6 0x1ad62df80090f6a 0xfbc2af82db0d51) (w 0x101c23a86810896 0x181433183e107fa 0x14a430486490cde 0x1e5435a87990f72))) (q (q (w 0xc2427c84ff0f5a 0x1443bd830d060e 0x1ed42df84430e8a 0x330216dc7a90012) (w 0x17435485d102ae 0x112465a86cd00ae 0x110c3a2830d0cae 0x192430886130b7e)) (q (w 0x6b43ce80090c12 0x1ee422187450c26 0xb6e3da82db0ec2 0x195c22480630d99) (w 0x2e62184c6130b7e 0x191c1ec85250142 0xcfc184860f11e6 0xc3c77884fb0f2a)))))) (q (q (q (q (q (w 0x242218745061a 0x18c31b43d98c26 0xc2e309830d0616 0xf64270812d072e) (w 0xe5e30984430e8a 0x12fc6ae8e271c35 0xe5c3d68c8312d6 0x6b43b082db0f3a)) (q (w 0xe5e30984430e8a 0x17442888e0d1ae5 0xf8c1b084d90522 0x1eb404f830b0712) (w 0x191c29284f9043a 0x1e5403f83090c1e 0xc34187830709fe 0x110c3a282db0c26))) (q (q (w 0x241cb87a90ec2 0xd6c02942db8f3a 0x83a183c3110672 0xa6c70d41a5834a) (w 0x21040a1420f898e 0xc2e29d80528613 0x2362186c27905e1 0x7c2187c0d5019e)) (q (w 0xf2c196439781aa 0x30740fe432d88d2 0x1c4a0fec5170a32 0x70c559868904de) (w 0xbfc6738f0a87b3 0x13e43f483d9054e 0x80c2f6810f0b26 0x43c09e43d98446)))) (q (q (q (w 0x199445a855a827b 0x1c67f444388a2 0x11260668117001a 0x1d5c40e8d090ee5) (w 0x202234c81f0f1a 0x138619f84c79632 0x1b722dfc6a10fb1 0x17463fb881913b2)) (q (w 0x359a304c38114f1 0x1404409460f9c6a 0x20b42e98e8a8c27 0x18de36f82e70286) (w 0x22c2323c90307e9 0x207232bc0b70596 0x2944f346819bfa 0x10b42c846a184f2))) (q (q (w 0x191a2c8c15f14da 0x3af2354cd6f1cea 0xa7e2c882a5053e 0x1bda152c7ed0295) (w 0x41439d426984d2 0x54c0ad86b90ff2 0xe9c05d8ec50296 0x16463b987eb0fb6)) (q (w 0xa9605d89290549 0x2c022c8c5910011 0x376c30946b5854a 0x21fa309c3f50176) (w 0x176430f8471132a 0x108c3fc8a2305e2 0x1ad430983fd083a 0x3b143c68591054a))))) (q (q (q (q (w 0xb8c49042a58176 0x164643f878d07fa 0x16446ed82cd0ecd 0x207a166c7f9000e) (w 0xe9c3b985918766 0x1fac127821d0012 0x24845ba89608c27 0x21fc35c878d0526)) (q (w 0xb343ed86130ff2 0x21fc35c80bb1d8a 0xa9436d87f915fe 0xa9615286db139a) (w 0x28b4238861f0661 0xb8c3c6877310fe 0x22166c81d00a2 0x1fac19886111e56))) (q (q (w 0x144171878d0ee6 0x124c3ed80fd022e 0x20c12782cd0ff2 0xa9407e8085022e) (w 0x1fe40ad86f50176 0x3f405d824f059a 0xa9408b80850106 0x21fc65f87f8859b)) (q (w 0x184e15281170896 0x88c3f583a70b21 0x164424987da8b23 0x1ae43b980850012) (w 0xb343ab82a5022e 0xe9c1d945918c26 0x1fac00482230d6b 0x18c41546c58ee6)))) (q (q (q (w 0x177c00446cd9b12 0x1d5c35c87730fd6 0x45c30986cd0f1a 0xb343ed82a517b2) (w 0x1ae4362881e8bbf 0x184c08b85df0eae 0x3d22efc2a5059a 0x3d61fe82930552)) (q (w 0xf7407a83830011 0x3d63e480fd0fd6 0x108c40f8db11039 0x1f6c00483f707fa) (w 0x1e405d815901ea 0x45c35c8773010a 0x16443fc8613054a 0xe0471240798bbe))) (q (q (w 0x3d64f985cd0c22 0x1f2403c82e30012 0x1d5c2c887f90bbe 0x45c3b986b9059a) (w 0x1e63f582a501fa 0x1e32152c665103d 0x1d5c0aa8be10f02 0x24a456b88bb0142)) (q (w 0x45c03c86930fd6 0x17bc228881e859b 0x1c4416683f50a02 0x27441bf87db086a) (w 0xb6c3f580790012 0x1f6c32f881e859b 0xd7c40e43818d26 0x2fcc3ab80150702))))))) (q (q (q (q (q (q (w 0xb343fc811702ae 0x243ed87eb074e 0x3d5435d42cd80f2 0x1fac3ed83a70ff2) (w 0x41c40f438180f2 0x1e3417785d3119e 0x1dcc171810500a2 0x1ae43ed87eb00a2)) (q (w 0x9a21c1c009059a 0x8bc23e459184f2 0x1be42e0844b0c0a 0x2e5a117c3a71c46) (w 0x184411384450896 0xb0c4f985cd0c0a 0x9bc1408301103a 0x16443c6815d045e))) (q (q (w 0x1dcc1d38757020a 0x1e4349838303ce 0xe0435c87eb0fb6 0xe22113c009059a) (w 0x18c432422f86b6 0xb360678379045e 0xa920e0cd0d0381 0x9bc17885d90c3e)) (q (w 0x29dc6ed897107fa 0x1e343f580631056 0x89c06782cd0ff2 0x1e416681fb00a2) (w 0x7ee1138051019e 0x207435c8dab103d 0x2fcc4e68a6302ae 0x87404180870ee6)))) (q (q (q (w 0x243f581fb0d52 0x16b2041c227019e 0x1ae41718279020a 0x1dcc0ae81570f1a) (w 0x2074517881e810f 0x52c35c808514c6 0x1a4c3f58087189a 0x1dcc067800900f2)) (q (w 0x27340418757044e 0x20c186875683f7 0x2d6a152c0790d26 0x20ac53b8c550742) (w 0x45c17189f2859b 0x19bc166892901fa 0x1e3415285d30b8a 0x7ec11380cf000e))) (q (q (w 0x20c3ab80090446 0x187c11a83f6854b 0xecc32c83a10b9a 0x1cc435c887f103e) (w 0x88c04387f9054a 0x2403c86930fd6 0x20c3ab8227019e 0x3d8c623882a80f3)) (q (w 0x33c0fd877300f2 0x15cc23c4079844e 0x21e0fc896c8107 0x58c3c68c210d25) (w 0x220c3b941fb83f2 0x39a436f42278fd6 0x1dcc3f58079046b 0xa9640f80510f1a))))) (q (q (q (q (w 0x89a166c64518b9 0xe9c646860710e6 0x1fac1fe841d0fb6 0xa943ab80790dbe) (w 0x89e0b0847b0012 0xc3623d83b508f1 0xd7440e4381802a 0x1d5c00a881f0cbe)) (q (w 0xe9c1138693054a 0x1fac00483810fb6 0x11f41fe8bec86bb 0x1fac1c087db06ba) (w 0x1b7c11386930012 0x89c0fd435d80f2 0x1b7c1ae82a50eae 0x17b459241fb80f2))) (q (q (w 0x2cac3b942278ee6 0x171c35c87eb103e 0x5042ca89071266 0x1e436f81fb1d22) (w 0xe84558881e8283 0x50c2ca893307ee 0x7ec74886b90fd6 0x2dc3ed841d0142)) (q (w 0x1e436f814103f2 0x1b7c74886368283 0x1d5c03c80510f1a 0x240a0c1fb0282) (w 0xa9616d856a83f7 0x178a1aec2db0ad9 0xb6c18c438185b6 0xe0e16d85e68633)))) (q (q (q (w 0x17a223ec2db1225 0xb6c2cf456b85b6 0x158e16d85628adb 0x17ba2b3c2db0acd) (w 0xb6c606457385b6 0x12ee16d84ba8b23 0x116a2cfc2db1679 0xb6c056445b85b6)) (q (w 0x42e16d810a815b 0x4422d6c2db14ad 0xb6c72d411185b6 0x104616d84108bbf) (w 0x326a2f1c2db1e71 0xb6c0e345e785b6 0x12c616d84b0838f 0xfd216dc2db0d29))) (q (q (w 0x16c30b45e99662 0x9e02880268bdf 0x34b2302c11f155d 0x3400746138276) (w 0x3e2398482801b 0x2ab2239c051148d 0x144452421f843e 0x18de028874a8907)) (q (w 0x7a234ac0511499 0x302c37241e987ba 0x398c35e46a98f26 0x2dc70b8ab48d8b) (w 0x1b6e22f899c8d9b 0xbca37ac1ad1ab9 0x28445846f99322 0x4041d3893e8e03)))))) (q (q (q (q (q (w 0x40635f87f11306 0x176c15082f10f25 0x9bc69486070e3e 0xf4c3f88db917c6) (w 0xcbc1dd83fd0012 0xa863dd833900a6 0x2b241df853b0e3d 0x1eec19c80530542)) (q (w 0x13541c342a18776 0x24ec57582a1095a 0x29aa150c495103e 0x90c34443bf831e) (w 0x9421544ad8d32 0x9ac0e283ec804b 0x1954443426b840a 0x197451b44d580fe))) (q (q (w 0x13540d18777107e 0x9540d5867d0ef2 0x1a2451b841489ab 0x954050883d0fde) (w 0x1b8c51b86e48e1f 0x1c3e12a870f0ce6 0x270c1fe83250aad 0xfb420a86551cc2)) (q (w 0x210c387807f1d12 0x174c2eb882d0bfe 0x13540e68cc905e2 0x364063820504aa) (w 0x81c21580a101a6 0x26f2192c1ab004a 0x195420982cb1142 0x73403f8267043a)))) (q (q (q (w 0x1fbc144868884cf 0x2840e682cb027a 0x1a641448824882b 0x9bc1338cd9082a) (w 0x31c10384d5064a 0x9421580d301b2 0x72c11e40258356 0x1c0028051004a)) (q (w 0x185a012c00903e6 0x26540a981191946 0x2c405182550d26 0x2b42b186df00d6) (w 0x1dcc17182c50ad2 0x1ae17387111006 0xe615d80390579 0x89a06cce9d05dd))) (q (q (w 0x1dca08cc279014a 0xd2113c5ed01b2 0x15ec28081730002 0x51c38888030afa) (w 0x16542e386450582 0x200c13b827b0286 0x4642f682230e22 0x89c16582c7058a)) (q (w 0x3c9c2b040018ee6 0x147453f403585a6 0xc64114810d089e 0x15fc2c185b30ac6) (w 0x6c03683c70122 0x161200dc23701d2 0x173c12d801b1626 0x1c4c14b865b0b82))))) (q (q (q (q (w 0x1a1200dc40f014a 0xcaa036c7cd0502 0x8445014119948a 0x8de5c5877e8453) (w 0x15c02e828d09a1 0x854510423d808a 0x39d44a78add1c66 0x8f611e83f50a06)) (q (w 0x13f427d823707e9 0x3d8c37f42378f1a 0x37fa12dc90d1676 0x3d8c30542679946) (w 0x2dc0a886ce852f 0x38dc3cf41518142 0x13ec77687b711b2 0xb8e37e85bd0c8a))) (q (q (w 0x1c24776861f128d 0x337c27d85cd02a6 0x1b3c34182c1029e 0x54405b80ab01fa) (w 0x664171825d0142 0x133437e8223039a 0xc4425a415182f6 0x240bd817f02a2)) (q (w 0x25a20a8c6ef0dd6 0x9440bd815103fe 0x97442d854482a3 0x249c39a80a107fa) (w 0x3c743db88d90a52 0x6640ff8a1309a2 0x95475584b5096e 0x9441118c4502a2)))) (q (q (q (w 0x1bbc189831102fe 0x28409e415182f6 0x4f66288d5f0be6 0x2bd4591838700d1) (w 0xc4422584590c42 0x3caa034c313063e 0x2720ffc2bf11a6 0x4144bb409d95fe)) (q (w 0x7fc07e814b013a 0x14437982cb00d2 0x55c0d3867680d3 0x14a465a862102a6) (w 0x1a427e8eed0f6e 0xf741d38e690d9e 0x1c1446c82cb027a 0x7640c881e503c6))) (q (q (w 0x14477886f307ea 0x5fc0e681510e8e 0x24377817b0622 0x276050825c80d3) (w 0x65a09ecd9502f5 0x13fc09e4151948a 0x1a02034c0690bf2 0x1d5a0bdc9fd09f6)) (q (w 0x5403441d99e36 0x79661d83f483c7 0x1dfa15fc49b0a41 0xb8e165810f0c1a) (w 0x294420984ff12e5 0x11447698a5085cf 0x21dc32543199a1e 0xb461688c3a864b)))))))) (q (q (q (q (q (q (w 0xcae44a89d50581 0xc221e3c27b0eb9 0x227c175440f9446 0x2b40e3441593e6) (w 0x1c7440785750966 0x66412b444f88a2 0x73417f820104de 0x17344f982c10586)) (q (w 0x14e412bc2230b82 0x3ba44cf867c85ff 0x2b40a2449b8eee 0x2b62ba838f08fa) (w 0x1de223ec5d905e1 0xf1c18444b588a2 0x1e0c087875e878f 0x14e605f85fc89ab))) (q (q (w 0xd422bdc0290d15 0x1194190821510d2 0x11e40ba84190836 0x10642d4435188f6) (w 0x28bc001441988f6 0x1afc00186b88afb 0x1ce432185208007 0x14822bfc6e3135e)) (q (w 0x26da129c2530b5e 0x10822c1c44515b2 0x7140f044219a82 0x21820e2c205040e) (w 0xcdc0ca458587fa 0x129c27241959416 0x13ec0fd84d0894f 0xfe41f583fa83f7)))) (q (q (q (w 0xfee73b854687d7 0x11bc1c5832f181d 0x2ffc39581b688df 0x9622d7c0511a8a) (w 0x2d4c2d645b38b86 0x48409189f28b9f 0x16f42c485c701d2 0x972090ce230b82)) (q (w 0x13fc2df41238446 0x16f610583f48b13 0xa1444d86f708c5 0xe04141856f0c2a) (w 0x20b41b385d30ad6 0x29c0d7883d18de 0x20b416389b28507 0x1c1c3c2883d0506))) (q (q (w 0xa0e36b80a70fe6 0x43c0d783850d99 0xa163f787cd074e 0x76a231cb8f07e9) (w 0x18aa2fec6cd0946 0xb2c5f4460b8706 0x109c376801a8c43 0x454220810f090e)) (q (w 0xe9c30187df0932 0x1d3444b8768822b 0x2bc3324115822a 0x109e05388b0815f) (w 0x19745f08a370fe1 0x2cfc5f144418c0e 0x11441d385290ae6 0x199430c866f0bfe))))) (q (q (q (q (w 0x1da46828778890f 0xe9c2288c6e8c87 0xfd411689668cab 0x36e47838ea6845b) (w 0x82e105818a8cb7 0x1daa32ec0511785 0xcd43e546778c86 0x8240c546819c66)) (q (w 0x27c1fa468380a2 0x1bde42687e28dd7 0x1c3e6fa842918e9 0x37da389c0fd01b1) (w 0x71c49f471b9302 0xe9c087880b038f 0x24140268403016e 0x12bc3f5472584aa))) (q (q (w 0x1cae16588ca8e4f 0x48a397c7330ea9 0x1a7c3bc4123816e 0x9543b4876505f2) (w 0x1f8416586f08d3f 0x1cce2018529090e 0x37437180b70ca9 0x1b7a39dc9050806)) (q (w 0x1b2c37189d30a1a 0x1d2e05b8f148e8b 0x1dda2b3c5671ccd 0x26f2142c0b7050a) (w 0x33b449f47539316 0x1dbe0288bf48ec3 0x121a3b0c6130ec1 0x82c4bd47758806)))) (q (q (q (w 0x7160e28c3a8417 0x11da3bdc4ff0ea9 0x3a944054477853a 0x1e5613683f48f03) (w 0x7160d682d10389 0x27ca3ccc2c90829 0x1e443ad88250596 0x1e863dd83ee8f3b)) (q (w 0x28413647a983f2 0x1eb6309809b04db 0x2840e28067170d 0x1ed63d9860c8f63) (w 0xd0c121826f00f5 0x1ee41e85950b8e 0xfd466a801d1a0e 0xdfc09d87b10a06))) (q (q (w 0xd0e28183f5035a 0x11c425984090159 0x176425a882d0c3e 0x1bb43b689cf0ba6) (w 0x1dac3af87770e82 0x27a4227847c815b 0x11443ae822304f6 0x1052227c10f0c1a)) (q (w 0x1ffc3a7847d8596 0x1832227c10f089e 0x1e143c984b388a2 0x2b408787b5089e) (w 0x6b43d840ad8686 0xdfc09d81a312da 0xfbc4df86a48687 0x25a43bb87790686)))))) (q (q (q (q (w 0x9b403d4343835a 0xaf203dc10f0596 0x1a6410e83ef01e2 0x25a413782891c1e) (w 0xc242ca85c7035a 0x43c03d88251122 0x140c1fa801d0686 0xfbc043426d815a)) (q (w 0x38b41cf40878ec6 0x1de404386a50687 0x1d7c3bb8741044a 0x1e72043c26d015a) (w 0x1a8a1cfc10f1d1a 0x9ec2a4875d0e7e 0x1054583875c889f 0x1ea225ac10f01e2))) (q (q (w 0x88c20a89e90596 0x43c22784b50a92 0xfbc353444f873e 0x28bc39fc67f096b) (w 0x1df43a187931476 0x21c087839f089e 0x1d72043c0ad04da 0x22056c74f0966)) (q (w 0xa245f44087810e 0x9b63f7868919d2 0x113e7a787011875 0x241c258811f0f59) (w 0x174c2ea840d105a 0x9b4144889b11d2 0x14a4165844f0d12 0x1f940d6896b0fe2)))) (q (q (q (w 0x12c2227c7ef0ed2 0x241c302859108b6 0x175405984150782 0x279c16588e9133a) (w 0x9ec3f885291a12 0x1f94381844f0e9a 0x1e0c00487ef0ed2 0x21e28183f5010e)) (q (w 0x952059c3b1157d 0x34243e743b18b0a 0x1dfc3b287cd0e92 0xe1e7358386889f) (w 0x3ca42cb835511e6 0x100c22dc3a71122 0x1616201874a8963 0xb2c03d84150e91))) (q (w 0x155c3e687cf045a 0x181609d877f0eca 0xa1c04083630b39 0x77c42982d70346) (w 0x1dac22184510fc2 0x141c43080b307fa 0xa1e3bb86ed0ec6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,72539792432453599898296351),(1,1117024659453141020),(4,114),(6,869281600038428811),(7,1049463519492432011),(9,98967590600851),(11,1116972981198831736),(13,164713282907300581937537245383196120678425),(14,127005874454574),(16,9150553421901131235448),(18,12282355847),(19,12281847872),(20,123709487775768),(23,4685796232327512740683547532599351),(24,69823399047483876339875895),(25,2332719768173914514302663196524575),(26,114859537981668596111482906),(27,1035928528602734689),(28,1414163272303001611),(29,9150301219222755262584),(31,1013422079365095577),(32,1013429227599626264),(33,8892303533760411074717),(34,1085473624813707417),(36,4612095886679771406365),(37,1085473624411078809),(38,1117015858930720855),(40,1581239),(41,116561924391106),(50,940931153109909574209830920251),(51,113260302065807),(52,94018043199622),(53,326700151378299546211801669983348491108358),(54,9150512885651294593079),(56,24897921084),(57,247616118444883903609112182790),(60,131952066846832),(61,571983612963016482072044199967),(62,314456467798790102408544502037903846563886),(63,136903090692231),(64,977399330331181209),(65,123708950970510),(67,9150670555076612448287),(68,126456722620463),(69,37783175050993310567456799),(70,127007485976711),(71,126034796605192810220724249),(73,1425511),(76,8301989710103177642144),(77,157240632008726),(78,1396198901304148006),(79,136905372328105),(86,67706560923133064484479002),(87,37782510941183410327478328),(89,1040455223410811074),(90,819738701105192983),(96,788217356300263559),(101,136903627563161),(108,4243043903918284660762),(110,1117015867252506713),(111,788217356501590155),(112,8302003222551797006486),(114,14362787926),(115,2332704912893443053711115734433817),(117,1013428127551553686),(118,132506654728361),(120,12886179901),(121,959382729845317782),(122,2332717292293540714572141088186394),(124,1585333595798208599),(125,968386083359498375),(128,67705601841079812714913814),(129,136905372827849),(131,104576695600647841765367834),(133,14351832620417824284678),(136,14942272559708702466054),(138,30242391360424406694464827151937118230),(140,7121235942205115662496),(142,9150666051479267770566),(144,2332707387865794179039422354497558),(145,93695994163116321102151711),(146,968380033428209799),(147,1020159315624173911803374870587),(148,1013428677642911899),(149,8486475169637634523336),(150,1040432130981970062),(152,66498447071048940483936394),(153,75264635363109005894017224),(154,856729468851143229779579912251),(155,1121520016837673154),(156,1013429226861772953),(158,770195809891303502),(160,1080987615492989040),(163,503638508511097501600358499547805483597858),(168,7195099480243374981280),(183,80273610948643),(185,30225064158939170161885194),(186,1085491218274975904),(187,113648177637742084650664052),(188,873790146729820294),(189,136355549659253),(190,873796743799586950),(191,124804368777350),(193,14905419600110310195234),(194,873791246241448070),(195,873793445264703622),(196,873797843311214726),(197,1035927981665935533),(198,65289927314004857706446994),(199,9187564043225642967215),(201,8264573735671049740310),(202,1013428677844263113),(203,107214464712872),(208,767611684168065468537604784168),(209,1116976274834145337),(210,1085494515534733454),(211,554661820739554943554306932761),(215,3357676757270472679446),(216,1072109273214080734491128037431),(217,819750800968704134),(218,1035923583082487942),(219,1035927981128999046),(220,788217906391654539),(223,1121523863517569184),(224,544748932320243194737175191692),(225,869290946961055897),(226,1040432130981806222),(227,960671697210023681998889107478),(228,126457662865432),(229,932345737978658880),(232,963870386419859479),(233,2535578526833910179499284430675994),(236,1080963973845483571),(237,2332719768173730046861926101008415),(240,98967926169768),(241,107213860454534),(242,1040432681274490926),(243,8855256894083166822423),(244,129665558979611727667847223),(247,869296444452053046),(248,932332544376094855),(251,299616552599018869327990562838),(252,1013393482733314071),(253,8855450578555702919247),(254,1085493966248738991),(255,284754017687187867269845041178),(257,477898052143236709364611104790),(261,1035927981598810170),(263,1121523313090658473),(267,1121528813870358744),(268,9150666051479267893455),(271,9187514500331140137160),(272,9187564032778806100141),(274,1116998272918437945),(275,72539792432453600099622943),(276,74962293016045332221657240),(277,1035927981598695563),(278,113262583988255),(279,13893214350),(280,309520072913274905323253260317),(281,968380033428308121),(282,72541378911016574880587835),(283,1080969474423906368),(284,968387732291444871),(285,3763581666092763922438),(286,62266800874029216475324559),(287,4464634536726974890009),(288,5050877131127955068161976922521756),(289,94905288935630121780789279),(292,11437526309087280939033),(294,2408728227775945879062373678455595340235251738),(295,1121496924475826326),(297,33800682143498843958449921802457903283449052364834),(298,1753174),(299,1059735010793124028277760385050),(301,7637740264422146023577),(303,8486213911373840654395),(304,1414224295265525810),(305,100617461899411),(306,96768768565387),(307,3894655971277770160843957770207296),(308,34759015656393339046174742),(309,55314997863460324112515214),(310,614064203278897957975494238268),(313,1121515618656944322),(318,1121515617918664857),(321,37222278495839615553578194296124170265),(322,74961001415160560209027103),(323,41210956502040157662755223724743991354),(325,131951998918686),(326,87421711753363),(327,37783175050993310903001119),(329,9150666047630171045977),(330,118207567044691),(331,8523328103394684690570),(335,594269555984914069065441632368),(336,75264155599130001312448599),(338,1823976541990764550),(339,9187347845152077373612),(341,9187406391946964574286),(342,16108011610),(343,74961001419654264299044920),(345,9150296712870456139806),(347,596754805238559823592804253838),(348,1121520015965175968),(351,111829918476949987696984103),(358,126034796857414182844719159),(360,1040432131384664214),(364,123617277192009961460531234),(365,2454456319082075241665387148460066),(367,9187564043776003088578),(368,1085479123579953294),(369,510089329237018575083804254239),(371,126457662414941),(372,2398346976348290105366),(373,1441218405574606903),(378,8301994203254759858316),(379,1080990366487117992),(380,1117015867252219962),(382,1013428676837523613),(383,477898054357098201989523955738),(387,1040448076048326855),(388,35737886253082),(389,9187582042779671871669),(390,1013428126678778013),(391,968361341193633916),(394,869293696008708231),(396,131955220553821),(400,121510599155912),(402,203965514342431),(404,391848905736118303),(405,52178486814857015110190098567072727066),(406,1008927826995937430),(408,129361814882671981649944602),(410,9187564043223227007144),(413,113812943659143),(414,968380034502090887),(417,386275075653531618463116091421),(418,1085473624812920889),(419,869290946021531787),(420,1035941177416278150),(421,8486466158039662133442),(422,1117015863091757145),(423,4464634536726975143992),(424,72846082635002309433106592),(425,1121523315909451977),(428,2029367048982220718102),(430,1841990940500246534),(431,1121520015293808797),(440,98967590625448),(441,72846303995931193947586713),(442,1121528813870047385),(443,1121530462734917785),(444,8302003220902327795859),(445,9150670551779957727439),(446,1121520016703365279),(448,218259769688140),(449,222657816199244),(451,103370795438887662946811991),(456,1711498158918041660),(457,131956429406266),(459,968387730009702535),(463,614076294640045456563938746399),(468,7932816104309470052406),(469,19194413087),(471,1013431425616298014),(472,127007485272150),(473,37782326473739374294351901),(474,8302030247998388715677),(477,136905372786861),(478,10478313633852252463130),(479,1121528813870317743),(481,558491438736990230),(482,1441257444478517278),(483,6715173355708886540314),(487,1013431425616593053),(488,788217356501565579),(490,113643639274792353150722073),(492,338961118208069118380643366106148582449174),(493,1117025214578606279),(495,436943330768375441550184389349291197915186),(497,8892204440823505682574),(501,968387732626915470),(502,810744151738220686),(503,123708078530713),(504,121510599188622),(505,1121520015294079133),(506,1425454),(509,8296436495377361965758123587502114),(519,614090802119094935114110722074),(520,36271464338121268625244184),(521,15436726396),(522,36574249087246450819522586),(523,118211795427475),(524,8302003213752549499037),(528,7121253956053802156191),(530,118211392823431),(531,391848905735921689),(532,98967590600871),(533,100617059221639),(534,869290946692645017),(535,9187523495984113393817),(536,932332544577421451),(537,13825441839),(538,8855401009271242760281),(539,1117015867454570648),(540,9150598488137263218840),(541,819754099772031030),(543,8301904116411758010391),(544,1069616768191759401598297776150),(548,7600882812768327278739),(551,11807033213144284971086),(557,62566154326069963429208095),(561,1121523314097201198),(562,8892375600152152965314),(563,9187564043226247192770),(564,11807033231835982643312),(567,34396654777853945666835569495631126550),(569,9150454358654194024600),(571,9187518980838338584729),(574,37783396492972694656442394),(576,23757373539),(577,68009973429068588223938694),(579,2535600816706162257166770866077730),(582,1085466478256726191),(583,100617260679225),(584,9187564033879190380738),(585,1013428127752511641),(588,36574249204354882658844697),(589,74959009148776305798889527),(592,15237528551280588808230),(595,8707912668511236317354),(596,9150598470542459920441),(597,4611951758295274070038),(598,94906284942713212645924888),(599,4464621025927757307959),(600,512543750513378812491442118687),(601,4612122917624323760154),(602,8301908637060392550428),(604,132504104575136),(605,299613227610234533879222730786),(606,1621357445551800360),(611,8006855315722572677273),(612,1035945575932575944),(613,10551947470167238500377),(614,13893132430),(615,24832032869),(616,1080977170065604742),(618,105557411487771),(622,1013428126679048349),(624,8523373161384345354393),(628,1040449725315539103),(630,1639371844329504812),(633,1013397337870090382),(634,118209782341767),(635,131957301805228),(642,1765472633426133038),(646,544997683224911928),(647,1117016414861107254),(650,1013409982253522998),(657,13651113095329869389874),(662,118211392749703),(667,69822624248208381634142346),(668,8265109703064537874528),(670,16108011567),(671,16443408564),(676,123707273224246),(678,123707273248822),(679,75264192533107112520720444),(683,113260301500443),(689,1751918947952836614),(690,1121528813870129327),(691,30830486412022809094078470),(692,14315123789751604543522),(693,224307083640908),(694,216060746432588),(695,15089887040847405711394),(696,309521584070576447955929595929),(697,2332729673507802052770283804803106),(698,3514655),(699,3547451),(700,37782916774058281973399612),(701,118207701319704),(702,5030423856781267796783771928715319),(703,5030428808541203500803246392754206),(704,3219733),(705,309521584070553929409513275418),(706,299616249703454172812820275231),(707,3449113),(708,8486511197880870182991),(709,113643491624268673533354039),(710,3416349),(711,26106183779),(712,15089702383366206349318),(713,86871888060443),(716,1035913683047768091),(717,131956831862838),(719,504463087286976556),(720,3187043),(721,3187015),(722,864791187973128223),(724,1013419880341561501),(726,114852565071887335122763860),(727,9187514495383337705639),(728,1008892084880891931),(729,1950089428668399638),(730,1116978477548396571),(731,136904298455193),(732,3219811),(733,3383607),(734,132503030833198),(735,8486511197880870289497),(737,3547447),(738,3383611),(739,3416379),(740,113647550407924927855714425),(741,14429577351),(743,7707932208815982104497488585785428),(744,69521499480840709301821490),(749,3547457),(750,4464634540573453680695),(751,15052993577442018426905),(752,12618009843415447429145),(753,213311967469652),(754,8523409193480436072605),(755,15054128499942016950360),(756,118211392626734),(757,1013430876867494082),(758,131948911779867),(759,72543186917134474973069424),(760,3689727159996663816202),(761,711649014735487006),(762,127007486197961),(763,1049437680969285774),(764,1035908187906162790),(765,14905428604010761609222),(766,1282433060372415482019929133871607917121363994),(767,3383639),(768,14564114486),(769,34760196396652087829258262),(770,614088082552554673909621440543),(772,12765709902292852531226),(773,195170025504844),(774,414381198799003674),(775,101167352037523),(776,3514715),(777,10469236763),(779,1080944184179867760),(783,3514721),(784,37783396492985339442847800),(786,1085468127255675049),(787,4543789624315574992152294804873238),(788,8892262994765956898975),(791,9187518998432672481474),(793,131956831944768),(794,12618117929805699014681),(795,74960558977053760920043654),(796,13892968587),(797,74961887327300491655520345),(799,9187564043225576104130),(800,114852565094406981922807837),(801,4243188034501402378262),(802,3416435),(803,1040432131183132718),(806,1121523315909517519),(807,8265109706363072757856),(808,113812742463647),(810,309519770017737215012013072406),(811,4612077867333056913439),(812,11585118278274758623261),(813,5050916748231932676825507436077208),(814,113262650466358),(815,37783396492984790827851801),(816,63145470000320874737957369572219166779),(818,1585335794821455960),(819,136355549855864),(820,93695994163116321169399833),(823,3383667),(827,8264659307363377299478),(828,9187311809207695777850),(832,9187518993483057954984),(833,126456790638765),(835,101167352111273),(839,2535600816705977789725482202652727),(842,9150454352055782047896),(847,74961665921335608384167994),(848,37783174906860529969782809),(852,864777998195720218),(855,1013410532143898771),(858,309519769833269774274917711901),(861,72541305065485238549545042),(865,55617339620467223978008607),(866,9150287688076867624991),(870,3210102802481504575514),(873,36574286205931623916429337),(877,37783211944467164335374365),(883,103375185313602399407587406),(885,136905372278830),(887,80273610948666),(889,864771402066083904),(890,9187564043223428407471),(891,123151745015835),(892,292766964886265882),(894,927821796849270862),(895,7637740263871517638790),(898,80273610948698),(900,1008886590141939808),(901,932341339932188702),(903,69823362217048873356296335),(905,5719008612545263525943),(906,4243043903368260198426),(907,15436054641),(909,9150666051479267631279),(911,98967590600828),(912,62567150450249943745183770),(913,118211393020039),(914,64472588387811947296432337277281591327),(915,72540013725842235911053367),(916,1121528813870399686),(917,4612208489316584267835),(918,1040427732599824519),(919,126457663111222),(920,968380033428332691),(921,3894532165485191297845280232816699),(922,14497276099),(923,2332717292293651395036583345496090),(924,14020088512500852293692),(925,337597330710339246512679329128780177006651),(926,1080990364205138054),(927,8301908637054419566616),(930,74962256118053584033742878),(933,34759975017706603835482143),(937,203967796092987),(944,67705601692442881123672086),(947,9150666050926625734753),(951,131956429299766),(954,309521584070576447407985901602),(957,126456051654710),(960,206724829847640),(964,8265105228602035347534),(967,103367400765086945107173401),(970,571983612040409045366091399194),(972,36574249087245900795060250),(973,4612122917624927969311),(976,123705595469948),(978,15436054575),(979,66797394721744412639682582),(985,136354475212893),(990,864776896872423488),(994,136904768725208),(1000,1040432681274704047),(1001,6825858307258097033247),(1002,13892771975),(1003,869290946961080477),(1006,4612208495362153349176),(1008,4612208489316584456252),(1021,9187564043226314358990),(1043,1117024664017289336),(1045,16108011694),(1046,3383583),(1048,4543646026293627706599692049244219),(1049,13892837515),(1050,9150621011629736509529),(1051,7933045816479311978639),(1057,3449209),(1058,3088705),(1060,8892393559568301957176),(1061,118761685901447),(1065,4464634536726975152184),(1066,126450682552347),(1067,194067493543961),(1068,69516998200531411834249275),(1071,131951999328286),(1072,127008090284239),(1073,4464580488581832212536),(1076,127008023109834),(1081,3547423),(1082,29058392090),(1084,1085473625686343726),(1085,16106922074),(1088,113813010628679),(1089,10551947485560669921311),(1090,8855301932278463569979),(1091,15436726330),(1092,16106922042),(1093,16107962426),(1094,209465354231867),(1096,157236270161951),(1098,11437526296992653131814),(1101,1441220604597854264),(1107,131955221004312),(1108,123709823656089),(1110,1044962122311065775),(1111,1121523864994062489),(1113,123708548317337),(1115,968361891486441614),(1116,4612122900030191558685),(1117,932341340871843994),(1118,9187559539076260069576),(1119,67705712620638843091812430),(1120,6715330993791345016878),(1121,103916265373852),(1122,8744801653059095150758),(1124,3449143),(1125,4612208489316584267836),(1127,3383643),(1128,3579082731499056414794),(1130,2580767),(1132,80273610948732),(1133,716158662817660986),(1134,1040449725315408011),(1136,62567150454755190760529942),(1137,130305081319584),(1139,8264857495984155508782),(1140,4464634531777360658488),(1145,3449175),(1147,12654984380961251581974),(1149,3209985700644520189978),(1150,126457662914590),(1151,123709555220637),(1154,9150593984536427307062),(1155,3416445),(1156,1121530462063755417),(1157,9150593972441799458873),(1158,932333094467510411),(1159,116010759012502),(1160,932341891634380959),(1162,16107143215),(1163,131955221053470),(1165,113262583488576),(1166,131955221332032),(1167,720663362091032723),(1168,436899747295928380),(1169,94908277609961269970452530),(1170,788217356300238987),(1171,14430003350),(1172,932341340804694166),(1173,1085473625686343855),(1174,702628070175957020),(1177,3416411),(1178,284754017687192385712879280150),(1182,127008023109774),(1183,3394610782210705539094),(1184,869292043183980590),(1185,9150404801458388541468),(1186,1085494517078286505),(1187,12987624833859279659095),(1188,113812742463627),(1189,7084369466306188484638),(1190,8301967191003851128991),(1191,1085473624679514269),(1192,85766269542459),(1193,1035945575462789254),(1195,1035913683047817277),(1197,16108011715),(1199,105558955417664),(1201,136905372475561),(1202,113262583087151),(1204,15503745190),(1206,35737886253078),(1208,116010826260627),(1210,972895731307700371),(1213,16108011578),(1215,132505715417264),(1217,15033663581),(1219,27649384504),(1220,136347495702621),(1221,3039553),(1222,14020610960294868123708),(1223,1445719259778662482),(1225,118211392684167),(1226,968361341596418201),(1227,864792845160399020),(1228,1695939),(1230,4612208486566060326968),(1233,37783396497499936803749944),(1234,1013430876934512797),(1235,1121528813869990061),(1236,131956832206944),(1237,175926222970921),(1238,113813010899103),(1239,1116979576859156510),(1240,4612231017211802386520),(1241,27649384508),(1243,13651153631026661179442),(1244,8597218666330316988586),(1245,576930535424586147048366473271),(1246,175930249584699),(1247,4612231017210325770269),(1248,1116976274834137143),(1249,562985691508981786),(1250,1062970472231706764),(1251,1085473625417785500),(1252,309521584070553912365539541018),(1253,932333094467453063),(1254,16107962574),(1255,175929981149239),(1257,9150449851754554531870),(1261,1414215499172503594),(1262,1116999922856960055),(1264,783720904639381663),(1266,8707899144518214492206),(1267,37783174906860530037088278),(1268,2066283061724846440470),(1269,2066283061724846440473),(1270,4464359791307088150553),(1273,11585073225236054728730),(1274,16108011644),(1275,132506990731465),(1276,67706930164301651246252182),(1278,136353267228750),(1280,1040455769877454919),(1282,1116998272919207993),(1283,932336942758183047),(1288,8486326530506415587462),(1289,1040449725315760270),(1291,11585253399457786454071),(1293,131954281717937),(1299,7969961799534721024138),(1301,1116998273120706712),(1303,37783396492986988307603485),(1304,34760011924705550136500246),(1305,963853889651286074),(1306,13872496542762007986201),(1309,36574249060222102396944409),(1310,96218408804491),(1311,1035947225669820618),(1312,113812541137055),(1313,136904298913952),(1314,106115020226720),(1317,9150598488137598763160),(1319,1085495066498539680),(1320,113256207982670),(1322,75264524642054433703206971),(1324,157786428899416),(1325,3579078226246335963158),(1327,684596627222290455),(1329,1121520016703504534),(1330,252231819058208790),(1333,136905372786864),(1335,3394610777814538117142),(1338,869290946961080462),(1339,1040449725517127830),(1340,12765709902292852490266),(1347,396364601467592726),(1348,1085494518957400233),(1351,563009333223759931),(1352,4612172457769041354808),(1353,131956831666206),(1354,123709554942105),(1355,4612172457219889520669),(1356,118761685926023),(1358,1121530462130856089),(1361,1013416031648391321),(1362,15101296729),(1370,1288077325875011610),(1371,1121530462734835865),(1372,10469515325),(1376,14020088509750865256508),(1377,1855566617682845761),(1380,1121530463808970968),(1381,8486466158039527866443),(1382,126458200187085),(1386,12765561280205473407007),(1390,106115020071065),(1391,710635919714376543991970873366),(1393,15101239456),(1396,37783211921946417352228890),(1397,136905372827879),(1398,87971601760395),(1400,27917541402),(1401,414381199000330266),(1403,136354878570616),(1405,23287308348),(1406,1040449725315334227),(1407,824246153520562329),(1409,8486470661086043586694),(1410,8892393559566422908984),(1411,4612095881731566403615),(1412,8892199937223676985390),(1413,10470252679),(1414,113811131826347),(1416,131955221250102),(1419,1585380329001853016),(1420,13893214406),(1421,4612208486017445355549),(1422,299616249518986732073845473305),(1424,896312544523829383),(1425,824246703410585742),(1428,571990867219176207610987880582),(1429,940939013525403965817992208413),(1432,118211392954503),(1433,104580053358461655569883162),(1434,7600743172038122463310),(1437,932333094467477639),(1440,932353985255563403),(1441,226507516026905),(1442,157788039290905),(1445,113810192195719),(1446,614090803558139176332473483398),(1447,67706930173310499835543699),(1448,87971600752663),(1450,972895730904850567),(1452,972895731106177177),(1454,235851754471512),(1458,13652184952592550117426),(1460,614090803558053607940425924746),(1462,75264524642109967430238414),(1465,157236001693727),(1468,7637780809464249835658),(1469,123709823656093),(1471,127008090284233),(1474,8560329705972183711912),(1475,100616455241874),(1476,127005875232903),(1477,7637816833862215655488),(1478,15436726319),(1482,1121523315976560841),(1483,1013430876934512799),(1486,136905372664009),(1488,8486322025257252274310),(1492,16443408573),(1493,1121528812863414441),(1495,864788446912536744),(1496,15100256345),(1499,132506990272685),(1500,75264229494205337832972438),(1501,4612122917624928018491),(1505,113261912268854),(1507,1044962122311327951),(1508,1085491218274820249),(1509,127008023109837),(1510,972895731307503763),(1511,136903359135890),(1512,11584893080700599877643),(1513,1121515068766748853),(1515,72543186845076880935141488),(1517,85770228949019),(1518,1121523315305160857),(1521,12618090910408166268998),(1522,123159128227894),(1523,34760011924705551143452694),(1524,37783396492985339442855992),(1525,4243161012903637934102),(1526,4243161012903637934105),(1530,131956429209654),(1531,3579078226249758760989),(1532,1013428126947156118),(1533,15435513903),(1537,74960116147105199498666038),(1539,131951864963100),(1541,35738154688538),(1548,12765561280206010277919),(1549,1080990368567386267),(1553,131956429013022),(1554,7084234324780115484736),(1555,8264825944946160115767),(1557,684582881380982815),(1562,8486470663288824971407),(1563,8486470663288824971398),(1564,131956429406304),(1566,7158124910807975280774),(1567,968387731083485319),(1569,968361341193633882),(1570,8523413684433464967302),(1572,8523364149783889698963),(1573,127007485845639),(1574,968361891486474387),(1576,107214665932886),(1577,1040455773166624934),(1578,69823804979453883109982342),(1579,8486326528305781686406),(1580,309512818472773875027528622106),(1582,111829918476942290041921591),(1584,136905372573865),(1585,11437499272096421175334),(1588,1044962121573064870),(1591,3394610782212584628246),(1594,8523413693231168536719),(1596,614085967264501865862002835606),(1597,1121523862846480534),(1598,963870386017198219),(1599,7895909108658951888924),(1600,7158165463547197513866),(1602,1585403422101930081),(1604,1035947225669755014),(1605,16107814970),(1607,1121502422235340957),(1608,1121528811319795872),(1609,131956429291584),(1611,869294244556415123),(1615,98967590600762),(1616,788217906391597191),(1617,788217906391621767),(1618,1589834447854518322),(1619,34760196396652087829258266),(1620,15034073146),(1621,810742502202261534),(1626,37783396492986989851140125),(1627,37783396492986990186684445),(1629,123159128309824),(1630,64987511270063823201181838),(1633,228706807717947),(1636,96218878623886),(1638,13825441889),(1640,136355548954703),(1641,136355549659256),(1644,9150296712868308394014),(1645,10469777501),(1646,132502762340398),(1648,9187564015185411948574),(1649,51133398073373),(1651,136904701386921),(1652,1116976276981891161),(1653,126457663193152),(1655,69520060742900351029821599),(1660,15436726362),(1661,9187564044322738634842),(1668,11806479223652350386231),(1669,74961333740315296645193758),(1671,16107815002),(1673,14832705692),(1675,1121502421832769696),(1677,1040428282691182727),(1678,96768768532615),(1680,129757808771242),(1681,1040449725315334290),(1683,1121528814205984944),(1685,113260301656094),(1687,1878051626175143962),(1690,123709555220633),(1693,86867928915998),(1694,1121523315976298665),(1695,136903627759817),(1697,9150548930945954291766),(1700,7600923335263932358715),(1702,1008923974476701785),(1703,1117015863091470423),(1708,1117015867252736089),(1714,864774697379110967),(1715,101167352152230),(1716,100059182260251),(1717,8486466127797655748697),(1719,16108011726),(1721,8597218683924583137414),(1722,1121520015226929305),(1723,113262784815201),(1724,7708172398804647232075067671666717),(1729,4612208486566060294173),(1730,34760196392146838867107869),(1731,128106460790951),(1738,1597518),(1740,86871888248890),(1742,123709487841433),(1744,824246703410618515),(1745,9150296712869919252510),(1749,37783396492986988307562525),(1750,828762947488833683),(1751,131956428505135),(1752,37783396492990288788676637),(1753,824246703410593945),(1758,932345739924988055),(1759,8486322025807343861928),(1760,1117010365533331514),(1762,11585046203638290464813),(1764,1121528813870129198),(1766,126458870366255),(1767,1121515068766822581),(1772,58034379909235001332031552),(1775,132504104607790),(1777,6715326496793754263686),(1779,37783211917454912755327005),(1783,126458871267424),(1786,124806650757288),(1790,131949516464240),(1793,9150404784419448447030),(1794,123155906158622),(1795,103367622207080622914215958),(1796,69823436044572409724264582),(1799,1040432681274720431),(1802,37783396492990289057349692),(1804,123155772055610),(1806,136355548954671),(1807,9187577554575019221164),(1808,1035913684591624253),(1809,11437499272096421175318),(1814,85770296336442),(1817,927840490828922958),(1821,75264524642109965081100456),(1825,1121530462130839705),(1827,1008905284121591904),(1829,100616455315591),(1830,963857191876902935),(1833,1035926881885814886),(1835,11437373169657520111647),(1836,94911671369464737698267180),(1841,35738087579677),(1842,1013416029702013070),(1844,562999985562935327),(1846,391858252256043039),(1849,968375087236817043),(1850,16107814959),(1851,123617129618052973334986786),(1852,157240296464410),(1853,7158165463545855164550),(1856,932345739992227975),(1857,1121530462734844057),(1859,1950127362490720312),(1867,50478224155869445255217178),(1868,409863304178499615),(1869,86742604520875811462660118),(1871,927827290380263451),(1872,1841997539315113994),(1873,126454440779806),(1875,1121528813870317752),(1876,963870381855465495),(1877,15571148995),(1882,127006680727726),(1883,1121515068766724249),(1887,111829881506892948957519927),(1891,12618550336945597931607),(1894,132506654875817),(1895,19194429564),(1897,16107143247),(1898,16107815036),(1901,1080944184179867695),(1903,98967590600794),(1904,9150512885652569923662),(1905,74961887183172657987985472),(1906,309521584070549423609117614102),(1907,136347495161883),(1909,1116976278793887833),(1910,136904701403248),(1911,1116978477548707933),(1912,1040455772025577647),(1914,5829855727767865974814),(1915,34759827313132582266462234),(1916,963853891463290969),(1918,12765664862997775466522),(1925,869298643206905946),(1926,127008023109827),(1930,34759975017706603835285526),(1934,136905372786883),(1935,7084369463005371957271),(1937,8321753115),(1939,1414190210337841178),(1941,12765664863547799822362),(1950,75264524651106718908276895),(1958,783713206447235206),(1963,123155906273310),(1968,12618009843414642122777),(1969,932341340871843987),(1970,7637740264422145900679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe416bc4510ae5 0xd8e12a86ed0ed6 0x19f40d18e4d1dc9 0x379c352836307de) (w 0x4ec1438255074e 0x1ddc2948763092a 0x21c302875f0ef2 0x1ee03d83f4850f)) (q (w 0x110e3c88e691049 0x20434c8b451d9d 0x4ec73487bb1632 0x1e4a040c861067e) (w 0xff404087850f36 0x3654059408190c2 0x3c435440818102 0x1ffc3dd869907de))) (q (q (w 0x1676087813b1cd2 0x1e4c33f8cb50969 0x12c42ce877d0f0a 0x20412a83a70932) (w 0x18141438443021e 0x131c34c4081810e 0x5e462942878f76 0x12c673487ce8887)) (q (w 0x2225ac0a70cfd 0x3c417440818102 0x131c13642e98c26 0x218419f80b30fc6) (w 0x21142a2459d8f3e 0x14a428884b7137a 0x139c446855c8a23 0x144629482cb0a22)))) (q (q (q (w 0x1fbc2ce8255009a 0x302a302c7690596 0x11ec34481610c26 0x181428883fd080e) (w 0xb2c3f7859d04aa 0x1efc00487f10ed2 0x2060408783010e 0x314c5e383fd1375)) (q (w 0x204645408790c2 0x12c47348ed282c3 0x204687808102c2 0xff443082f882c3) (w 0x1f4450d8d668963 0x9bc59481a28b3b 0xe9c12a46058ec6 0x19bc421851f0b92))) (q (q (w 0x181417885d30bae 0x1c6c23f87790a52 0x1dcc27e83f5004a 0x58404087690eee) (w 0x1816734881e8b93 0xff4201886104a9 0x1672380c50d0d53 0xfd40d68e9904de)) (q (w 0x1724040860509fa 0xc1e1db83068b3b 0x1424707826f0a8d 0x210c290855d043a) (w 0x17542eb866f120e 0xb2c29489bd0ba6 0xfd438d847f0fe2 0x16743f787eb09fa))))) (q (q (q (q (w 0x103a2cec0810b92 0x103e2ce80810bda 0x12c43bb82250a19 0x88c19281468b93) (w 0x51c13b8308828f 0x125406c82c7058a 0x163c3924147821e 0x9541d3874b03b6)) (q (w 0xc963ad82230ffa 0x14322c7c39d1215 0x163c18443b18762 0x58420785c9021e) (w 0x9ec1d843098b3a 0x1fac3f1874d095e 0x58404083090fde 0x7e44f443098b3a))) (q (q (w 0xe7e1cf87768763 0x4241f480230acd 0x2ad405b8e57021a 0x17fc0598255074e) (w 0xbc42e9882d0b76 0x1bb43b1837f092a 0x16741848741044a 0x398c351440f82c2)) (q (w 0xe7c13d85678a2a 0x107411183b0873f 0x159a1d8c8610c02 0xe7c1d882551dee) (w 0x16740b0840f021e 0x3aa4711439f8612 0xbc42e980b30b76 0x1d3413d874d0f3e)))) (q (q (q (w 0xc241cf87690fde 0x21820b0c1610b3a 0x19fc2c2825509c2 0x1e1401387431476) (w 0x1d7c26a87830efa 0x150c16643099236 0x1d2c44188fb0b2a 0x88c0598255059b)) (q (w 0x246c18480270e86 0x1d7c26a87830efa 0x2040b087910f1a 0x17243b940818012) (w 0xc2603085ee82c3 0xfd21cfc1dd0b3d 0x13f43b943b18e36 0x138629485ac881f))) (q (q (w 0x179a2a1cef107e9 0xe3e1c7856b0812 0x2184300827b010d 0x6b43078e7a810f) (w 0x163e07e847c8acf 0xda215c42b07e9 0x3864223459d89ea 0xda2e4c7690c26)) (q (w 0x1f942b445e79326 0xcaa085c10f0216 0x113a195c5bb0b8a 0x176c12a859d0ef6) (w 0x3854336827b0806 0x2e341fa8739133a 0x104c1658af70a52 0x37bc1738569910e)))))) (q (q (q (q (q (w 0x1fba302c0810bdf 0x1ddc41282cb0116 0x95417c84868c1f 0x241c2d642f98dda) (w 0x214c20482f10baa 0x114417c859d044a 0xfd4294876d0a0e 0x10263b487710a02)) (q (w 0x183c1bf80810ef2 0xe9c390471b8c0a 0x18412a80dd0e43 0x3c8c3f880370b3a) (w 0x3c8c28083f5078e 0x181430780811032 0x1404063842a878f 0x95439987e904da))) (q (q (w 0xb2c1bf80370e46 0x174c24f84a08e4b 0x1d3413d8d090bba 0xa3c16585290fd2) (w 0x183c04083c70e4a 0x2ba21e3c71b0c0a 0x1286165852903a6 0x9bc302c2cb0d85)) (q (w 0x1f8c37b847d0e9e 0xf1c3b587fd0ffe 0x1574793859e8c1f 0x174c2ea85c5120e) (w 0x115c22a860f1136 0x141c3f186f70942 0x1ffc16587fd0a52 0xf1c3fb85010ed6)))) (q (q (q (w 0xa3c15643c78102 0x25ec4fa80810943 0xf1c4d483c70102 0xfbc34843c78102) (w 0x7e4711460f8d6e 0x4ec4168ece8d87 0x1c6e3dd83ef1586 0x1c6c3bc8e630d7d)) (q (w 0x183a38dc3c7104a 0x18143f7460f8f56 0x1a5c350875b04de 0x1c9458387ee8e4b) (w 0x1b12392c7770e36 0x1edc3bb872507de 0xdec12a46c5878e 0x210c2ad8a350896))) (q (q (w 0xbc42ea85d7120e 0x68c33e884909ce 0x26fc3b447258a52 0x1dee3b183ef0d4a) (w 0x1c923cdc4e70fb9 0xf1c04088870ef6 0x1442392c71b0d8a 0x1e76225877b954a)) (q (w 0x26f42ea89070abe 0x1c6c39282cb0a52 0x3652362c6c5078e 0xfbc307872589fe) (w 0x26723d4c0e3023e 0x107412a479d8f3a 0x166c30282ac8f5b 0x1ec6333826f04f6))))) (q (q (q (q (w 0x185408780ff08c1 0x14242cf83811e4e 0xdbc2e288430a8e 0xf042e985d70912) (w 0x188444d899d0fba 0x14a44bd82cb0f62 0x11b438d86c50cce 0x1e4c07fc081078e)) (q (w 0xf1e07f84d48703 0x5ca230c8750c95 0x29e42a3803d04fe 0x171c49988430582) (w 0x125c0a185950b2e 0xb3c16984610a42 0x16743a182231392 0x1e1c228873304aa))) (q (q (w 0xfd427f85290ebe 0xf1c3c1878b0a02 0x20407f87910702 0xf3c1da819484ff) (w 0x1a9c1d3825506f6 0x19144838b2b0a3e 0x1d7c3be85c71266 0xe0457887910a52)) (q (w 0x33ac13f878509aa 0x65607f80810c66 0x2b5401a83690b3d 0x19fc225840d0ab6) (w 0x1a9c1fe83ef08ea 0x241c4218b2b0a8a 0x16542cb85c71266 0x125c0a185290efa)))) (q (q (q (w 0x1e441c0875f032a 0x1e1426a878b09f2 0x65607f808104fe 0x1e0a13fc1cd15d1) (w 0x3fe00480ff032a 0x15720cace8107e9 0x1be21bdc48b0912 0xa54332438181e2)) (q (w 0x20b44998619088a 0x50c14ac4510b2a 0x13e44ab41438142 0x13fc35643b5910a) (w 0xf3e280825e878f 0x18601b80610bcd 0x3aa206c45111c1 0x1a62244c38906b6))) (q (q (w 0x265c753448b8f42 0x13bc13983bf877e 0x3c741dd8a6b15d6 0x2db41df8a6a892f) (w 0x16442b543bf8776 0x147e1488e728a13 0x2e722a2cb9d00a5 0xa6c343441f883e)) (q (w 0x149c3cd8d268537 0x2b240c782cb04de 0x63e300875d1d4e 0x249c39a842301b5) (w 0x11ea06dc00b002a 0x23fc04d4591887e 0x42a2cec41b0b22 0x19743a7410b85a6))))))) (q (q (q (q (q (q (w 0x5fc22145e780a2 0xdac1c185fa8887 0xf9c23883a30046 0xb02011ca870f02) (w 0x7d40cf836b0a12 0x232430c812301f2 0x165c41683a30b8e 0x2dc5b98a870b2a)) (q (w 0x8a1b5c4030446 0x23cc30c81230376 0x165c41688431192 0x88c05b8b7314ca) (w 0xe8e59a87cc8047 0x18b41c784811949 0xb4c6e2855c871f 0x165473b85c7120e))) (q (q (w 0x2d921f3c14514ca 0xf9c2ca862d0c8a 0x2dea1f3c223028a 0x121c3ae45098bca) (w 0x1ba43ad89050e9a 0x20722aec46d00a2 0xc922fdc7eb0b0a 0x13f4011804d0806)) (q (w 0x14412a855d0bf6 0x1a4a011c37f08da 0x17b440e8a3b098e 0x86418b833f10c2) (w 0x2fc0648442864b 0x1fc429487ee8193 0xe7419244c78a42 0x14401188610c02)))) (q (q (q (w 0x2962011c889092a 0xc96236809b1306 0x1d32011c0230011 0x1443a0890508b6) (w 0x4522aec25508da 0x100c02286890502 0x80c7738613021e 0x45605b80510422)) (q (w 0x1c0c3f2836b0fdd 0x1cec026436b8e96 0x14408a83f506d6 0x8c2ae846d0276) (w 0x12c45f5411584aa 0x157405b81150ed2 0x3d3208ac46d04aa 0xdae49e8d230a5a))) (q (q (w 0x1fc40fbc52903ed 0xa1a296c7ef0d12 0x27a44c484510502 0xd54296810f14de) (w 0xc9400688690192 0x4ec4cc836b0142 0x180411183fd067e 0xa1e08a805110c2)) (q (w 0x249c1e483730879 0xdce430897f14ee 0x80c022810f0a59 0x8441b980a1064a) (w 0xff4011846d050e 0x14408a88610c02 0x126c00680c8850f 0x2842948451064a))))) (q (q (q (q (w 0xff409d836b0ef2 0x14408a88610c02 0xa1c3b487770ec6 0x19f4140801a864b) (w 0x28452d86a5008a 0x1da4192821106e6 0xa1c3b686ed0eee 0x45443083fd0c02)) (q (w 0x24011846d00a2 0x253c0258e328037 0x94a011c15f15ba 0x9d431182d30b86) (w 0xabc2388e1508c2 0x1f0c52889fd0f9e 0x45611187cd0df6 0x1d9413ace9b0289))) (q (q (w 0xa1e09d85030aae 0x4ec2ab84950229 0xfd428187490eca 0x14a08ac01b00a2) (w 0x1e5c0af804301e6 0x114c57940f387ee 0xfdc1d080f30d5a 0x28408a83fd16fe)) (q (w 0x28ec12a8685050e 0x1efc2ab82230b0a 0x39d43b287490f9a 0x4ec02883f50a06) (w 0x35a405640f38036 0x11b402887490e9a 0x1f244d887ce815b 0x11b441383190c1a)))) (q (q (q (w 0x45600d8d0f021e 0x15f2192c4030509 0x2a6405f86fd001a 0x3b842c183a107ee) (w 0x18343e687c90f9e 0xff419282550632 0x4ec0878223022a 0x322c00d8d0f015a)) (q (w 0x2d429641158036 0x1a143048698864b 0x80c12b80a50c22 0xc960288325021e) (w 0x184c4c18b5d04ad 0x8442368325008a 0xd3408784b2864b 0xd362368ee119d2))) (q (q (w 0xd34022861305fd 0x84400d80ad064a 0x184a192c0f3022a 0x183424d834d808a) (w 0x1d943bc84510a52 0x45419287770ed2 0x2400d80f3015a 0x59458e867a8037)) (q (w 0x11d423d82550896 0x1d3c3a68d6910c2 0x2b602886010eb6 0x1fc4079c52907cd) (w 0x1c0c3f287ef022b 0x31742ac87fe864b 0x171c322847513e6 0x31bc1fe85950896)))))) (q (q (q (q (q (w 0x43c1d3874b1106 0x2b424a80b7064a 0x3429c43258036 0x28ec517868b0d66) (w 0x1f8c37b87fd0ffe 0xc9412a836b0166 0x6c056813b1332 0x19f41f78d98864b)) (q (w 0x1da41d387790cbe 0x1ddc3b580b304aa 0x4ec4cc80ad064a 0x1d72056c0090036) (w 0x95435183a7196a 0x1d3c3a688610a1e 0x14430087410eb6 0x388c2e18440864b))) (q (q (w 0xfbc34484070502 0x88c3f884ab0d62 0xc021e4c79f016e 0xf243f14247848e) (w 0xf0430543018fde 0x12141f3c48106ce 0x1d2c0ed81af18de 0x2dc180843d874e)) (q (w 0x29da220c22306fe 0x28ec1d0868b0a72 0x1f8c37b87fd03b6 0x252418b847f0166) (w 0x110412a833f0432 0x7cc1bf84950446 0x86600d8325015a 0xfbc2258613127d)))) (q (q (q (w 0x197c3bc44619152 0x2dc1d384610cfa 0x1da43b580b304aa 0xc9410c87630eee) (w 0x43c1e442198036 0x2dc1018ee70dee 0x1e7c05987e288c3 0xdcc5fc857a8967)) (q (w 0x43c10180a1014a 0x118412a833f0966 0x864108801b064a 0x2cc12a4325815a) (w 0x58c33e86130932 0x1da43b5817502ca 0x84419287630eee 0x24056801b0432))) (q (q (w 0xc6c188811c815b 0xb34142411d862e 0x1b210cc10f0446 0x1044f48a3b19a2) (w 0x58c4d28d9d03f2 0x7e2020c2230bca 0x3b52166c591083a 0x10400182cd0956)) (q (w 0x43c10c8255023a 0x1445888d0f0446 0x322c056801b1872 0x28bc3594041815a) (w 0xfd434580450ffe 0x1bdc3fe85031476 0x1443e0874f0fc6 0xc6e02080ad0036))))) (q (q (q (q (w 0x14424c8d350cf5 0xfdc4398e78864b 0x32d432083a10cda 0x1a8c19282550eba) (w 0x1d6c3a68d690a2a 0xc9618d80510c02 0x86438187e50229 0x2b424a80b7050a)) (q (w 0xb340794115864a 0x1c0c3f287ef0fe2 0xb3414340f3892a 0x84416682028433) (w 0x3cc087821907ea 0xc94111811504aa 0x3ce02080ad0636 0x1143098e2d127d))) (q (q (w 0x2dc1d386d30cfa 0x14a402887410ed2 0x18f425b83fa822b 0x139c0ef84ed0a26) (w 0x111c2ad855f06d2 0x165c49989071086 0x184c716809b0b2a 0x45412a82cd0a12)) (q (w 0xfd410887790a52 0x1d943a0876b0a06 0x1db437687770ed2 0x10428380f30ec6) (w 0x24056801b00a2 0x2dc32a881e8037 0x2b658c862e8083 0x1dcc0208255067e)))) (q (q (q (w 0x3bb43fc87570fd6 0x402020c3f509fa 0x195477c871f15ba 0x3ce05b887b0e96) (w 0x76a080c60b0901 0x1d2c0c98c6f07ce 0x3cc3f187f3074e 0x95405b83d90412)) (q (w 0x3ce11181f30276 0x3cc19f80db0159 0xdfc24a813b0ede 0x6c028804119ce) (w 0x70c56e8c9e815b 0x19dc1d38a330ec2 0x1d043b48255016e 0x19f2079c76b00a2))) (q (q (w 0xff4211866510ae 0x1dac3bc80f310c2 0x339c05687690e82 0x10600d80510082) (w 0x1d2c056cbb118dd 0x2cc12a80b7074e 0x3bb43ab87eb0ee6 0x6c02883f509fa)) (q (w 0xddc0e840f38082 0x116458d8c6f0a4e 0x14543ae83a70d46 0x45609d80510e9a) (w 0x1fc41f984ab0d61 0x88c05b843d0f3e 0x7cc1bf8495022a 0x104326825501e6)))))))) (q (q (q (q (q (q (q (w 0x338c49f40f38036 0xe9c05b86130d4a 0x1d8c3b4874107e6 0x104326825501e6) (w 0x248a020c01b00a2 0x112c2e387cf134a 0x31bc1fe8595070a 0x1d2c44186cd035e)) (q (w 0x43c09d83a7016e 0x19c0c640f38446 0x6646e78d75040e 0x97434082c3039a) (w 0x232410489f30582 0x16542cb8adf0b8e 0x95420d859d059a 0x43c11189cd01e6))) (q (q (w 0x1445888d0f0276 0x10473a83f519ce 0x1060208c8b0036 0x1d3c3a686550eb9) (w 0xb0408582ba80cf 0x67c0cd87f10a62 0x3afc290817103ea 0x232403382230246)) (q (w 0x16542cb85c70c8a 0x124421781d1028a 0x42e09d805104aa 0x190a08acf1d0c7d) (w 0x10bc3b58a3303a2 0x45412a84910216 0x119c1fa8b8508fe 0x12fc09d80510aca)))) (q (q (q (w 0x6c02089631e3a 0x95445786848217 0x88c14380b7014a 0x14428187650e92) (w 0x10425f810b1b92 0xeca00dc0090036 0x42e1d3804188b2 0x48e3f586b9103e)) (q (w 0xfbc56e842d032d 0x1e7c1f9418d8fae 0x2e820c9c613021e 0xab20cbc38d1642) (w 0x1cf20cdc01b021e 0x2945988693053e 0x70e028859b1ade 0x6ec167856f0bbd))) (q (q (w 0xd6401a84710d26 0x241c30c80bf0116 0xa5418483650b8e 0x27a45378595105a) (w 0x1ae40e1813f081a 0x200c40f84511172 0x1a0c31c839d0e22 0x166c11189a91ade)) (q (w 0x17c205fc2ad00a2 0x171c242836717a2 0xffc0ed81af18de 0x2ad43a583a70b2a) (w 0x88c05f8255016e 0xdfc028859b03e6 0x66c4d482ad1ade 0x6c41580090036))))) (q (q (q (q (w 0x1441a680b4817f 0x24ac04f8f0a816b 0x184c022852d054e 0x6c05a86830422) (w 0x27e00480bf021e 0x2fc05ac21105fd 0x35a204fc009013e 0x2ea20cdc09f00a2)) (q (w 0x154c1fb892b079a 0x1443008211054e 0x38541a288528377 0x1440a1875c8387) (w 0x16b428e82c08287 0x17c42e38907007a 0x29bc1cd8595074a 0x50c228813f18de))) (q (q (w 0x1d3432e837f0eba 0x27c3a880bf0a0e 0x3da0a1c0510336 0x24ac02282e50496) (w 0x14405081d103de 0x50c12a80670276 0x27c34180bf0c02 0x19e00480510036)) (q (w 0x27e1fa850110a9 0x2b74025894f1ca5 0x140434885d102be 0xfd405282230276) (w 0x9d400d8067017e 0x19c1fa8223013e 0x1d52025c0090036 0x50e1fa809f8a02)))) (q (q (q (w 0x14400d80670096 0x1d3a033c6f70097 0x2fc0258051016a 0x12c3fb809300ce) (w 0x25ec025c0090036 0x13843bc40678036 0x11c41b283b90822 0x184c70c85c9088a)) (q (w 0x24cc48386190ed2 0x1db41d58595105a 0x2dc28380090ed6 0x1d04052867d008a) (w 0x14041fa806700a2 0x2d6025801b0ee2 0x14a449582a70eed 0x139c2b0855b0586))) (q (q (w 0x1da43bc84510a2e 0x243b58595120e 0xfd410580670422 0x6c02587710a02) (w 0x12e05a814500a2 0x7e421f8d9d04a9 0x25ea033c04b016e 0x19c2cd40b58036)) (q (w 0x2a8a033c01b00a2 0x171c17b89f30586 0x63404d86130b2a 0x6c0258165085a) (w 0x5964f68666817f 0x43c309879f09b9 0x14ec45e418d8096 0x34fc099841b05ee)))))) (q (q (q (q (q (w 0x6341018165041a 0x2fc111804b0052 0x2d400d868300ce 0x59427c86928053) (w 0x11b42208301021e 0x596111801b0096 0xd9c01e83c10be1 0x6bc63782c1099e)) (q (w 0x1d2c1d385c70c8a 0x64c09f82ad0b2a 0x2fc014825502ca 0xdfc05a804b0446) (w 0x19c00d868303e6 0x20ac00d80510b36 0x129431a40298036 0xf627c86930492))) (q (q (w 0x35ba014c0290011 0x18d2014c0290036 0x1b41d1854b093a 0x19e57b87c70d0a) (w 0x2d6028821103f9 0xa43b880bf8126 0x9fc4dc41658036 0x6ec16a85191c06)) (q (w 0xfd43ae82110d06 0x1d54351844b0a02 0x7e40c684dd0bd6 0x14409d80a103a2) (w 0x365401f81650036 0x66e025802906fe 0x6343f783c904a9 0x1440878d690326)))) (q (q (q (w 0x7d443c418d8096 0xb0412e82c304de 0x64e11189f30d86 0x13743518b2b0eb9) (w 0x6be1bf8d9500a2 0x95423a844b1e55 0x64c3a681af0c02 0x171c49989071192)) (q (w 0x66c09f85950b2e 0x12c1bf8d95007e 0xa40b2818d00a2 0x34841098b0c807f) (w 0x13bc1ad80b50a2e 0xfe014801b007e 0x58c1f982290125 0x24e1bf8d9500a2))) (q (q (w 0x33e201fc03f0011 0x954025801b01e6 0x43c1088202816b 0xb345c68cf907ea) (w 0x1cbc05a804b0036 0xfc00d805102ca 0x1a5200dc0090052 0x2dc3d640298422)) (q (w 0x8ec75f403f83f2 0x134c575404b8172 0x24341468708816b 0x8ac37f40f39676) (w 0x6c61141659ec6 0x10b42b88672831b 0xa9c65582c30dc6 0xc14522830304de))))) (q (q (q (q (w 0x14041fa86830422 0x12042bf41938dba 0x141418185b90586 0x1b940f985650422) (w 0x19ca0cdc4950a0e 0x28400681f70192 0x1b54517869b06d6 0x343ba8254801b)) (q (w 0x1b5436486c106fe 0x10bc77a400d8036 0x12fc12a84910ae6 0x66c00686e3022a) (w 0xdfc1118193092a 0x217c37286d50d82 0x3d5c004801b0d92 0x592006c01b0dae))) (q (q (w 0x14441580631eca 0x23441986fe8193 0x2d0430b41939ec6 0x185a0cdc33f0472) (w 0x10d435c8b3b121a 0x9541d385730766 0x1fac0ec84510336 0x1fe440f87730e22)) (q (w 0x64c1fa84fd00f2 0x32424a837f00a2 0x34740a740c98012 0x14403181650422) (w 0x243439885f88337 0x38842cc8c58835f 0x1fa422887710d6e 0x6be11c81ae8377)))) (q (q (q (w 0x16fc59d828d0bf1 0x24340d782550ae6 0x1c341bf82230376 0x1fa43fb84510ee2) (w 0xfd428088190012 0x4620d7c0c90336 0x18c1088a75034a 0x2d0462484428233)) (q (w 0x10c09841a5867e 0xa340a5843700ee 0x336c48688d9022e 0xdfc06e85730896) (w 0xa820efc7f10e3a 0x125428381df0922 0x5bc3ba41df834a 0x14b20b7c0170e0a))) (q (q (w 0x10c32181310f4e 0x10dc6ac80a100ee 0x5bc08b828d0296 0x10e12a837f121a) (w 0x1fbc0268db10d61 0x1a743ba404d8ed2 0xd8c11183b30d7a 0x10c4c1804d074e)) (q (w 0xcd2021c25506fe 0x387c26989f70616 0x12fc71d8491149e 0x77a03bc05119ce) (w 0x69412a84950086 0x3cc3454043801a 0xe9c517865f0d66 0x1dac3f187ff0ffa))))))) (q (q (q (q (q (q (w 0x69412a80770086 0x3240d781190012 0x360068b4b001a 0x1b1c0cd80510285) (w 0x34028876f0036 0x1244217867a8087 0x15cc4828405097e 0x1ba41bf875d08a2)) (q (w 0x12543b7874d0e9e 0x34300886104aa 0x343ac804300a2 0x10e4e6800d80a2) (w 0x95203bc0d51941 0xa9c18240c996b2 0x492079c6830422 0x6444f041258b96))) (q (q (w 0x6c69541318842 0x64630f8c848287 0x33bc4618c4d00d1 0x84419e83050606) (w 0x2e341fa822b0d06 0x50e6f780510286 0xc0c57b82c30d1d 0xb9c1fa821101e6)) (q (w 0x221c5c6841319f2 0x37bc079c14304aa 0x36c20a1c00d0086 0x28bc3e6419b8806) (w 0x1cc427d80030f9e 0xe7403c41a580f2 0x77e07e8b32835f 0x7be1118ebf098d)))) (q (q (q (w 0x1a6c0e180450565 0x26bc2818a2f07ea 0x1b9436a8f570dc6 0x7de00d86c90da2) (w 0x1141fe8265144d 0x8440e18233018a 0x114429483f50936 0x1d943bc87770a06)) (q (w 0xb544e441f98ed2 0x1cc407e89830d62 0x1fc462187050296 0xb0c07a41fd8fde) (w 0x250407e86bf0606 0x2364281814b0e62 0x2c2207ac7cf061e 0x61c0c486fd0a06))) (q (q (w 0x140c7504185830a 0x24b43568357071e 0x111c01a87810d7a 0x241c42186590582) (w 0x186c30e8577119e 0x3d423886230c32 0xfdc1fe89830446 0x33c0a580fd010a)) (q (w 0x141c0fe81850e62 0x1b415740f58446 0xa2036c7cd1dc2 0x1b428183f5068e) (w 0x7e407a8aed018a 0x50c0fb8495024a 0x346a014c00d0086 0x294416d40f58422))))) (q (q (q (q (w 0x61637d87bf0f9a 0x3b41588045128d 0x9bc16181b10c46 0x8441828a450606) (w 0x1a7c0c2850307ea 0x34028802904aa 0xa60a18043092a 0x12fc52781bf0669)) (q (w 0x1cc412a40ed9922 0xd1c34587090da6 0x140c1fa80f5008a 0x1ff42948a2f0d66) (w 0x1dac3f187c10ffe 0x10c07680290dae 0xa60a1800d0036 0x1441088cef0609))) (q (q (w 0xa601480088087 0x36014800d0bcd 0x1ebc3d189991aed 0x26640064029801a) (w 0x25145228428808b 0x3cc75a89690422 0xc5c02884e509e2 0x1a43d183130622)) (q (w 0x3400a800b0022 0xa600480450052 0x1fbc34482810cd1 0xff44308834808b) (w 0x3be435a868881db 0x3ce66d8c7f080a 0x3d6358869d0ae5 0x1fac16a810518b1)))) (q (q (q (w 0x1dcc0ec86b9103e 0x5540288cdb073a 0x24f20a1c029031a 0x26a427e825511ce) (w 0x1ffc4c183b3074e 0x1fe435982230fc6 0x6340aa81430ed6 0xfd20a1c37f0052)) (q (w 0x50c4e64185935a 0x3d5c0e141438012 0x1b9437189af0566 0x24ac16e8ce0830f) (w 0xa40af8187054e 0xfd434181430422 0x61e00d86dd0a02 0x62634d8a2f0da9))) (q (q (w 0x198c4c6418d8dca 0x36fc0e682bb0b8a 0x63437182a9138e 0x1a6c0b4845f05aa) (w 0x1b240148223030e 0x50c1fa82110dca 0x14400d86dd0a02 0x3d5c42941698012)) (q (w 0x1b8c4d782b30502 0x15ca0c3c6730dc2 0x34ec12a81b1880a 0x140c36881150daa) (w 0x19cc0c3856507ea 0x1b040a1802902be 0x6c0b486e1092a 0x1b840c686e282bf)))))) (q (q (q (q (q (w 0x61e00d86c902be 0x45436a86b504a9 0x15941fa85030da2 0x57c34d845f030e) (w 0x1b940b486e10446 0x57e0a1801b0d92 0x20d4280862907e9 0xa40ac814300a2)) (q (w 0x117c294849a82d3 0x61e3bc86a50eee 0xa042a5849f18c5 0x170c34c8819104a) (w 0x63630e88430c46 0x4f407e80cf1251 0x844115891104ae 0x6340dd850107ea))) (q (q (w 0x61c11180510c3e 0x11c209ec23906fe 0x2f8a09ec13d19b6 0x1340dd81ef0946) (w 0x18640c686490bfe 0x95466d847103d2 0x88c0a18169027a 0x57c0ac8155030e)) (q (w 0xf1c35b404d8052 0x2bdc31d8db1027b 0x5640c3804d0826 0x24014815f02aa) (w 0x19c45958688809b 0x3ce079825482d3 0xfd40dfc063056d 0x1dc42d785010387)))) (q (q (q (w 0xff40aa81591466 0x14040dd881883ef 0x5642d781bf07ea 0x7dc11180f302aa) (w 0x5540ac814307fa 0x3ce026802902be 0x20643b882230375 0x6dc0df83f50a02)) (q (w 0x50c0288963024a 0xa40af815502b2 0x2ac32141f7809a 0x1e3c3f841f98cfa) (w 0x129412e41fd8d32 0x6ec0b480ab1ec2 0x19ac2ff88cf03fa 0x7a430c85c10b9a))) (q (q (w 0x7e41118cdb08e2 0x56407981f704aa 0x3ce014815f02aa 0xe8435683fd17ed) (w 0x52461a84ff07f2 0xfd411182b70376 0x2e34209888719f2 0x258c0928349036e)) (q (w 0x5640a18051083e 0x134014815f02aa 0x16243c441bb81e6 0x173430f8b1703ef) (w 0xb0c6df81cd0576 0x1a0c153892b138e 0x221c1fa82230422 0x14407981bb171a))))) (q (q (q (q (w 0x57c0aa81590286 0x136004804d0052 0x149450983a1106d 0x13a462a847f09be) (w 0x336c23886190cde 0x14419f80ed024a 0x2424a815502b2 0x17046c2804481e7)) (q (w 0x9546ac80f503d2 0x5640c3822301e6 0x336c1bf8009092a 0x57c0148155009a) (w 0x84c32d8334808b 0x134c2fa8d2705f6 0x339c08a8b8509be 0x14402284bf0aca))) (q (q (w 0x50c026802902b2 0xf540b4404582be 0x84412b8bdb0b6a 0x233c483884307ea) (w 0x187430f85030aee 0x1b431186190c36 0x5540ac8ca9190a 0x50c00480450052)) (q (w 0x2d45c2404582be 0x11425f856519ce 0x1160a18051009a 0x3562026c2111221) (w 0xeec19a406d81da 0x3ce51787e281db 0x243ff86b30ed6 0x2c2c50340f58ffa)))) (q (q (q (w 0x6fc15389c7036e 0x14041fa82110d06 0x1fdc0ac805101ea 0x3d600d86d702aa) (w 0x14a463182bf0a8d 0x57e00481258446 0x1ff207ac0f51bdd 0x3ce004876b01e6)) (q (w 0x140c12a81150f81 0x1f8c4c183b3074e 0x1ffc079856507ea 0x1acc07a80090446) (w 0x11436b876b02aa 0xa600d80290286 0x22ea022c01b1525 0xbd2079c1651616))) (q (q (w 0xc5402a805305ba 0x3cc19d89cb1a3a 0x594341822b129a 0x3d6415815d00a2) (w 0x20920a1c029008a 0x35ba0b4c7771af2 0x238c27b41438286 0xc4c18e806909ca)) (q (w 0xc5c0058011002a 0xa4022815d0286 0x39945858482808b 0x4e4049846a80d3) (w 0x11ec5718479159a 0x28bc004409386a2 0x1b5404981630d36 0x1b7436480450052))))))))) (q (q (q (q (q (q (q (q (w 0x50e00d86e30dca 0x23f20c3c21102e9 0x17e20a1c01b0286 0x11ac02f8e53192e) (w 0x2b341f882150126 0x12e44198ae308f2 0x5741a8847b02ea 0x61e0ae81868127)) (q (w 0x24c0c38b8d07e9 0x24e02280290286 0x24c0a1c7250f55 0x6c05f86dc836f) (w 0x6ee24882b8817f 0x61c1fa8a43171a 0x50c05fc0bf02ba 0x1160148045036e))) (q (q (w 0x137433986d304a9 0x26bc36a857d07de 0x1b8c36f86c90dca 0x50e014801b0dc2) (w 0x36ac34983ef0005 0x37f43f5881f0da6 0x13f43b9881d03b2 0x2cc12a819307ea)) (q (w 0x6de004815d00a2 0x6ca0dfc17f1699 0x75c1fa41b383e6 0x7560ea83f483af) (w 0xfd20d5c1ab07e9 0x8041fa405d80ba 0x7a610283f483b3 0xfd20fcc20707e9)))) (q (q (q (w 0x15c1fa41ad835a 0x16e02d83f480af 0x6d2031c06307e9 0x28f41fa41b583e6) (w 0x80e4a283f48403 0x315a102cba107e9 0x7cc508420783e6 0x83661f83f48413)) (q (w 0xfd2108c65107e9 0x7cc6224213987a 0x86652083f4842b 0xfd2114cca307e9) (w 0x1c2c1fa42339992 0x8ee49483f48473 0xfd2125cb7907e9 0x22b41fa412d825a))) (q (q (w 0x9963eb83f484af 0xfd213ac62507e9 0x24941fa427f8c72 0xa1669e83f48503) (w 0xfd2143c1f3175d 0xfb41fa428d87c6 0xa7e48883f4852b 0xfd2153cf3d07e9)) (q (w 0x36f41fa40c18182 0xabe59483f48553 0xfd2158cb8b07e9 0x2341fa42b3891a) (w 0xade70483f4811b 0xfd20dcc1b907e9 0x17dc1fa40df81be 0xb0617083f4857f))))) (q (q (q (q (w 0xfd2166c4e907e9 0x3c1fa402f805e 0xc601883f4801f 0xfd2115c22b07e9) (w 0xcf41fa42db8e5a 0xb8637f83f485bb 0xfd2172c3d107e9 0x7cc224418b8316)) (q (w 0xbde37a83f485eb 0xfd217dc47707e9 0x9ac1fa426784ce 0xbfe5db83f484d7) (w 0xfd2116c1f30459 0x32841fa406b80d6 0xb4616883f48603 0xfd2012c02507e9))) (q (q (w 0x82c1fa4297852e 0x96e12d83f48417 0xfd203bc07707e9 0x7cc09841198232) (w 0x7ce0f98eb48263 0xfd214dc29b07e9 0x1341fa40438086 0x7160e283f4809b)) (q (w 0xfd2181c56707e9 0x65c1fa416582ca 0x18603083f4832f 0xfd2182c4f507e9) (w 0x64c1fa418f831e 0xc2619583f48327 0xfd2079c0f307e9 0x61c1fa43159a2e)))) (q (q (q (w 0x2c00881e2830f 0xc6e4d78c5c83c7 0x323c132870f0529 0x3afc0044295862a) (w 0x361c289431588fe 0x377c160838d09b6 0x140446081c3009a 0x55402887550b36)) (q (w 0x392026c37f02b2 0x125400488610362 0x1ba41bf8601009a 0x1d3422981590cf6) (w 0x340aa86a30e9e 0x14400d86c70e8e 0xa43a78bc30052 0x2184072400d80a2))) (q (q (w 0x1b92014c3fd080a 0x3941d3869b0082 0x50c05986d507e6 0x245c27c82230dba) (w 0x14436486df0012 0x64a026c00d0036 0x25ec3b98c8b09fa 0x50e006804d02ba)) (q (w 0x3d600680f51add 0x80416a81051d2d 0x1064268800315da 0x88c0ae81a505ba) (w 0x5566878ed51cea 0x14411e807d0299 0x11ca03ece7504ca 0x3f4161812f048e)))))) (q (q (q (q (q (w 0x15422584450abe 0x6e403e8a4b08f2 0x1844331800304ca 0xe9c324866f0082) (w 0x343c0aa80e50a46 0x6dc73a8ed502f6 0x3d4006815d00a2 0x1f60a18223009a)) (q (w 0x17402b81fb0d59 0xa541d380690082 0x3b54687837d01ca 0x340ae80510326) (w 0x39408586b880d3 0x207c3f5864d07e6 0x14403484fd1cea 0x3407a85b70012))) (q (q (w 0x50c004822300fa 0x22cc339404d809a 0x39423c86d3075e 0x6c02880b30daa) (w 0x377c0ba4069801a 0x3403486d10a06 0x622034c01b009a 0x26bc022806902c6)) (q (w 0x1b8c364800d0dca 0x11600d86e10036 0xc8404c84ef094d 0x11ec459813908ca) (w 0x2312034cae308f2 0x13042fa89f70672 0x4c40d980690872 0x2cc08c8c4b1d9a)))) (q (q (q (w 0x1f6006815d00a2 0x1a1204cc1870019 0x142401180e50da6 0x1f3c3df8a2f0d5a) (w 0x140c3b287cd13fa 0x144049807d0132 0x240068045009a 0x85c5cb86d08047)) (q (w 0x372423382df0a06 0x13401180bf097e 0x10a011c00d0036 0x78c3d5895b0a02) (w 0x80c13281508087 0x1aac10a811d1bbe 0x243dd879f145e 0xc44005831700a2))) (q (q (w 0x64c26840458f6e 0x10c0228729042a 0x543b186cf02ba 0xc5c00583110022) (w 0x3400d80510046 0x574028854c8047 0x8c028801b0d8e 0x4440c1400d801a)) (q (w 0xb2c7ab899c8037 0x1b2c36489af0dca 0x3407f825113a6 0x3464940238012) (w 0x17fc01e80e48087 0x174c1cb80c10b76 0x94420a82f301fa 0x674035404584f6))))) (q (q (q (q (w 0xc2444a8e230226 0x11416389870b76 0x13e403c873d0032 0x14f4031822304f6) (w 0x3f41da84148033 0x31445b823b02a6 0x12bc28680e5106a 0x8ac03180191026)) (q (w 0x25ec29e89a9055a 0x9ec0118251001a 0x54c12d40198086 0x28407e823a808b) (w 0x35bc00c8008809b 0x281411f40198cce 0x28bc35381530cfe 0x2422882510a52))) (q (q (w 0x8c28082b10f06 0x1d7c3c987850f16 0x1460068ceb001a 0x14ac2a5839b0975) (w 0x194c02281771dd6 0xc2407882c7058a 0xc3c11d80fd082a 0x18c13d8251001a)) (q (w 0x1ae3bc82230e3a 0x2544134804d0829 0x3e2026c27b0d7e 0x1a640c680ab08de) (w 0x39406e804d008a 0x18c13d825100d6 0x14400488190ef2 0x1ae12880230456)))) (q (q (q (w 0x241bf800d0811 0x1f603580510032 0x14a40928ac10fd1 0x19bc48388430012) (w 0x174c2ea85d70b76 0x1f4049cd090596 0x1ae028827b00d6 0x1ac3d2809317f5)) (q (w 0x104c035c05104f6 0x1c3400f807280fb 0x318c01c89b708ba 0x15a423e89e7024a) (w 0x16ec13d800d0446 0x210c2e9866f0b8a 0x1754483837b0bae 0x1f400482cb1a12))) (q (q (w 0x1ae028806b110e 0x81411d81cd13b5 0x34ba03ec20d0c9e 0x11435989830b62) (w 0x127c43140938ed6 0x24c3458d4d0492 0x8ac473807d01ca 0x17146f7850109fe)) (q (w 0xb2c2e985d50b76 0x1dac3fb87ff1a12 0x944028827b00d6 0x1c4c11d40518046) (w 0x2094165800915ee 0x1ddc072822b0042 0x1443c882510046 0x16d401a4021801a))))))) (q (q (q (q (q (q (w 0x353c1b680450b3e 0x1ecc332856107fe 0x1714483861f0fde 0x174c2ea85d915ee) (w 0x209416587fd05e6 0x16d46978cc2806b 0x2bdc02286bd1dde 0x270441282cb0ffa)) (q (w 0x141c0118021006a 0x1443c887770032 0x14440b8501001a 0x19bc421815e8033) (w 0x34242e985d70b76 0x1b2c36e86c90dca 0x94400680ff13a6 0x99c05d86f28043))) (q (q (w 0x7740b940238452 0xfbc78f80e4806b 0x1463be8157061a 0xb40fc84e30719) (w 0x55c27981650056 0x14f46b7806304a2 0x166422c8d2e805b 0x1222035c8190d6e)) (q (w 0x1e4072873d01aa 0x56c03584f9007a 0x16ec2ff82ad01e6 0x2ae417585d30baa) (w 0x35bc1158063005a 0x3429e897b0c66 0x139c1ed403d84a2 0x1e0c1aa86a7152e)))) (q (q (q (w 0x18c1c4821102ae 0x1d7c3c98ceb0562 0x1ce4004406b801a 0x20c0ab8ab91c5a) (w 0x18c17885d5120e 0x1f613d8779110e 0x104c041c0630105 0x2442c086308127)) (q (w 0x14cc29a8075097a 0xf9412c80e9037a 0x2ac1248a350a96 0x19c27f86911ad6) (w 0x1e5a033c25101ca 0xc3403ac7ab09fe 0x210c2c3808300ce 0x174c2eb85bb0bfe))) (q (q (w 0x55c3d480931a12 0x19e13d8507023e 0x1adc3f485990779 0x23c0de80348123) (w 0xe415d87dd0bba 0x9ec111852918c6 0xdec2e985c50b76 0x2417585d5120e)) (q (w 0x57c04840358d22 0x174c33785bb04f6 0x175c42185d50b1a 0x23e033809305d6) (w 0x246209804d0011 0x9ec0af80350d6d 0x210c2e9866f0b76 0x56c04882eb0bae))))) (q (q (q (q (w 0x1f40338ab9011e 0x64010803d00d6 0x112c1c88b04806b 0x55c23d847907fa) (w 0x1dc42cc847c80cf 0x2400685010f16 0x34242ea890700ce 0x1e2c40c827b0596)) (q (w 0xf401a85010ee2 0x860108019001a 0xd63f780490d79 0x20c0c2815706aa) (w 0x64412879115ee 0x3407f86e30eee 0x8440b85010042 0x862cc80d88033))) (q (q (w 0x174c2e282430559 0x18cc11188191136 0x89a01eca93001a 0xf427c881f0596) (w 0x2a4c00686331116 0x13e442a80d8807b 0x1c5c00686330596 0x18cc549803d0002)) (q (w 0x2a3a01ec88b001a 0x206422880678a16 0x285c11d406b89f2 0x279c2e980a10b8a) (w 0x30203ec2cb1136 0x9e434980450236 0x207c03c873d00fa 0x18cc6b782ad00d6)))) (q (q (q (w 0x222c01e822b1352 0xf629e8251001a 0x2062035c00d0c65 0x42e384f90486) (w 0x88c09f89e90b2a 0x22f2000c2ad021e 0x34fc5318133079a 0x28405b803f01ca)) (q (w 0xf41288a930002 0x35bc4bd806b0032 0x33c19383788003 0x2d5469f82e1117a) (w 0x16dc33e403f8836 0x13e4010408384f2 0x207c02086b8811f 0xab407883a7011e))) (q (q (w 0x3401f80e5005a 0x8ac0358019007a 0x25ec111800104a2 0x55c1af40019ade) (w 0x629e8000805b 0xf627e8e690fd5 0xfe37282cb0789 0x3ea000c0010011)) (q (w 0x105c377806b8682 0x16c0eb8196811f 0x5ac097409186c2 0xfdc1228de300aa) (w 0x25c29d83ad0aa6 0x1bac4258c9f0dde 0x19f413c80a505d2 0x9441398053011e)))))) (q (q (q (q (q (w 0x1b24006875f0ec6 0xd6c4f28516811f 0x244047409389de 0x24c128841f0416) (w 0x6400087710a02 0xccc2b185e2811f 0x1bb4264835517ce 0x43408487710eda)) (q (w 0xff41ff893f173a 0x1da433b8451074e 0x1b2404780e5016e 0x4128876b0ef2) (w 0x1ac46c408f8032 0x9e44f54097882e 0x1b9404b8f230d32 0x1bca04bc00d0f26))) (q (q (w 0xa3c2f940998bd2 0x26403587050e12 0x174c093406b882e 0x12b434485c508a2) (w 0x371204cc6a10d16 0xe6c05fc59f0b8a 0x9e41768a910ba6 0x1b5c69d86730596)) (q (w 0x9bc2e740c58d96 0x2942ca89e9120e 0x135433f84510996 0x343c387850f06) (w 0x1ac06282230132 0x9cc02983b7012e 0x141c00680db083e 0x4049808f0446)))) (q (q (q (w 0x1ae12880910032 0x1fc479183a70bf9 0x25e11186e51032 0x2663c286550f05) (w 0x29644188d50485 0x31636580b70131 0x154c2aa853b19f5 0x33e18f868904fa)) (q (w 0x151206ac5bd0315 0x1e7c067c27d019e 0x279c13780a50d12 0x36e11180b70d42) (w 0x187c2e986630cc1 0xe7a074c5cd0b8a 0x3ce2838a8f0736 0xff413e81d10c05))) (q (q (w 0xedc07940f581ca 0xaec07a8b9d00a6 0x1b5c7ab86d501d2 0xb2c06a80db0d9e) (w 0x1ac0728097018a 0xdfc128800d0126 0x23c11180190002 0x1e2c12f881880d7)) (q (w 0x23c03580978a02 0x254c108406b801a 0x2ec170408f9616 0x114047823b0182) (w 0x28cc0558676811f 0x1dac12880e50cfa 0x9e405585b28177 0x3060fe86990c0e))))) (q (q (q (q (w 0x3c435f8bdb0e6d 0x1fc41d380c1008a 0x88c00687930ffe 0x3d6202860281e7) (w 0x1a9c022867f1e3e 0x1f40228c2681f3 0x14a07dc7850d66 0x107c13982e1179a)) (q (w 0x1de2084c219041a 0x2e7404740f381e6 0x42410c80bb04fa 0x9e40678d64811f) (w 0x8643c1807d04de 0x81401581f8819f 0xaec07e81cd0476 0x3e407482cb13e6))) (q (q (w 0x104031825108a2 0x10407d8223074e 0x23c11180cf074e 0x35408480e501e6) (w 0x944006822b0126 0xae03580190002 0x2a3c1b6852f0b3d 0x3a415d81cf1196)) (q (w 0x1fa411182cb08a2 0x1dc43c587f71032 0x141c006802b0a02 0xae00480190002) (w 0x1b2c3c180b71461 0x2dc2ba809a80d7 0x344c4f983af0b9a 0xe043af408f8b26)))) (q (q (q (w 0x298a04dc613001a 0x23c4f480e50142 0x154c137809b0446 0x3c430983d70796) (w 0x2e741d782fd00a6 0x24c09b847504a2 0x4015837f1b2a 0x7c2047c00d0032)) (q (w 0x254a04dc7d51616 0x844689809b0212 0x944048808f005a 0x3654049813708ea) (w 0x4015801906fe 0xf3c3c5408f8012 0x25c5fd40918a02 0x1e2a04bc08f001a))) (q (q (w 0x3c45fd85010042 0x36540068097005a 0x64015808f06fe 0x3467540218012) (w 0x104c07482428057 0x37bc47e8cf905ce 0x6444382230056 0x84654408f8042)) (q (w 0x9e405589e6812f 0x4ac1d68bce81f7 0x3942118b59083e 0x8a448f86fc8213) (w 0xe9c02086ad02a6 0xd72084c2ab0212 0xdb4074856b0072 0x2a4420580a30152)))))))) (q (q (q (q (q (w 0x1a1413c80af13ce 0x9443e186fb0212 0x104c1ca82cb0446 0x37bc6758cf905ce) (w 0x8400c800d012e 0x23c115800101aa 0x2e32047c00904a2 0x87a047c08f0042)) (q (w 0x840154097883e 0x1ab41f786848147 0x12aa057c60f09fe 0x1aac0574109816e) (w 0x1ea467c83a70082 0x25c07280fb0392 0x28c44382230826 0x84000801904a2))) (q (q (w 0x1d7a000c009011e 0x1d1200cc00d02c2 0x8637186d70806 0x21841fe82cd0e89) (w 0x281478f846e811f 0x100c2b987bd008a 0x1bc43c887850f06 0x28e031837f04a2)) (q (w 0xb92086c7270fdd 0x284313411198fa 0xb8403c81170476 0x1145028d590222) (w 0x1f8a046c08d04a2 0x16d438a410d821a 0x1af2088c6a90d7a 0x44435d8bf7095e)))) (q (q (q (w 0x944072810d074e 0x1acc2d88798821b 0x28c046810d0ffa 0x6424a80e50042) (w 0x3412880010102 0x40408251011e 0x54c0114019801a 0x31340df402181be)) (q (w 0x6600c89cc8047 0x245a046c1050829 0x474059800d0102 0x6e4011408f8002) (w 0x8e08e815700ee 0x343c6698a2f1da9 0x23c64580230006 0x64000811d0166))) (q (q (w 0xc6c4c58d088007 0x94407286d50dca 0x20436486cb0dc6 0x8e001800d0002) (w 0x40ab81b9052d 0x1a941a18778811f 0x64645808f0147 0x343af87770046)) (q (w 0x1e0c0908934811f 0x19fc78f86a7080e 0x8dc0ad81570952 0x43612880e50f22) (w 0x2ac0a5815b0d09 0x105413480fd0142 0x44613d8d490d5a 0x6e4114891f09a1))))) (q (q (q (q (w 0xe8c3108ed48227 0x23dc703411999a6 0x13ec34981e70237 0x334c68781130232) (w 0x9440ab81b9052e 0x209403e804c8233 0x23435c404d80fa 0x343c08884fb110a)) (q (w 0x13608c804d19a6 0x1144a180411049 0x9ec3f78cd3074e 0x88c086804d1382) (w 0x340008023011e 0x94400180e50032 0x6602781848007 0x252c35486210dc9))) (q (q (w 0x1b2c36482510dc6 0x8e00680010102 0x174c1e0836f017d 0xb2c31087dd133a) (w 0x141c37289af1a12 0x3962026c2230dc6 0x169c2d581a10302 0x134365404f854a)) (q (w 0x944371894b0d92 0xc00680010102 0x265411488da809b 0x11443b4408d82a6) (w 0x1dac046849b011f 0x394047834e811b 0x8943bb876b011a 0x1a92046c00d04a2)))) (w 0x14a404680f10db6 0x1ddc3af82250ef2 0x23600682510ed6 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1884215),(1,1117024656701186094),(4,114),(6,193),(7,1049463518418526254),(9,98967590600851),(11,1116972981198831736),(12,932332544443113518),(13,2028466283285891480484579008274438),(14,127005874454574),(16,7084265882967150690350),(17,9150517392551940202551),(18,12282028078),(19,12281847872),(20,8523328107238746955801),(21,15436726336),(22,1121520015293800605),(23,4685796232326922408824597243158574),(24,69823399047475073871437870),(25,2332719768173914514302663196524575),(26,74959156763273935297454139),(27,1035928528602734689),(28,1414163272303001611),(29,9150301219222755262584),(30,8855000141072093798431),(31,11806780985168349323294),(32,4612095891077415190557),(33,16107962432),(34,932332544577445934),(36,4612095886679771406365),(37,503637012764459445047401273813714778341386),(38,1116979576724447278),(39,28685426386969918126846365364916352038369035894790),(40,68009161722789749437497367),(41,116561924391106),(43,87420772114478),(45,113809051181102),(46,87420772081710),(48,69521167660138608953401390),(49,113810124955694),(50,940931153109909574209830920251),(51,563012082002829371),(52,596756922703603222292418789529),(53,475416731898626319365630812215),(54,9150593980686123450457),(56,24897921084),(57,247616118444883903609112182790),(58,15436726467),(59,968361891486294062),(60,131952066846832),(61,571983611118188938019704520735),(62,4198852490671563435545028974796846),(63,136903090692231),(64,136354945564703),(65,75263934021951914196279351),(67,4685796232328693435870563699007547),(68,126456722620463),(69,37783175050993310567456799),(70,74961665673587597274177582),(71,68725987057722),(72,8486367051904656564271),(73,1085493967926698030),(75,9187564042676491444430),(76,4543735157976234766932216371208214),(77,113810125062279),(78,1396198901304148006),(79,126456051449903),(81,5755929149778573082679),(82,309512516093767536779031101471),(86,68005435061609756988006422),(87,8486515697085269114904),(89,1040455223410811074),(90,136905372786915),(93,8265105198912738115639),(96,376371252886351691023919800370),(98,4543735167950241839747815539433527),(100,972892978904506454),(101,136903627563161),(103,22747306752546298623711506699680656530311907565614),(106,1085493966248714286),(108,4243043903918284660762),(109,338961284584665178501822279432557220519967),(110,1117015867252506713),(111,716158662683484206),(112,8302003222551797006486),(114,14362787926),(115,2332704912893443053711115734433817),(116,779977484994183502027458879547),(117,1013428127551553686),(118,1121528813870022824),(120,12886179901),(121,554659705377638545235787571246),(122,34760196396652087761641494),(124,2308388495148876867878232318450534194172248092),(125,37783175005943020575449113),(127,16644571167),(128,459422144217645132),(129,136905372827849),(131,104576695600647841765367834),(132,37782141862168605111869469),(133,37783175023969513712795677),(137,72543149956099480908668974),(138,1121528813870309583),(141,2454456315757160154205651422355478),(142,136355549864131),(145,72541305079004283500191794),(148,1013428677642911899),(150,1040432130646196270),(154,856729468851143229779579912251),(155,1121520016837673154),(156,1013429226861772953),(158,126457662898204),(160,1080987615492989040),(163,314441512503055715309927325166844695035935),(180,114860719424555409096990749),(183,5030399101909970663308831400583246),(186,1085491218274975904),(188,873790146729820294),(190,873796743799586950),(191,124804368777350),(194,113813010767918),(199,616566985867966611231621955630),(200,1932180593409458273),(202,932345739991900206),(205,37783396492990288721567773),(209,1116976274834145337),(211,554661820739554943554306932761),(213,100616522227758),(214,127005875298350),(215,131952066846817),(218,1035920284480225327),(220,720663362090917934),(221,75264524615081771924996256),(224,544748932320243194737175191692),(226,1040432129304018990),(227,960671697210023681998889107478),(228,126457662865432),(229,932345737978658880),(233,2535578526833910179499284430675994),(234,11611234350),(235,11476754478),(236,96768433111086),(237,2332719768173730046861926101008415),(239,104580053358464408241274971),(240,98967926169768),(241,1597611),(242,1040432681274490926),(244,96768164479022),(247,111834788417381597654245431),(248,932332544376094855),(249,127006680727599),(251,8486511197884494577753),(252,93469629595694),(253,8855450578555702919247),(255,284754017687187867269845041178),(256,91270136553518),(258,8486322022506594091054),(259,8486326515111373619247),(260,8486326530504804843567),(263,1121523313090658473),(264,113812742332462),(265,7157994304219489812526),(268,113812541005870),(272,9187564032778806100141),(274,1116998272918437945),(276,720663361822449710),(278,113262582947871),(279,13893214350),(280,309520072913274905323253260317),(281,95118897037358),(282,72541378911016574880587835),(284,932325396811464734),(285,932332544376094766),(288,5050877131127955068161976922521756),(293,7637780809463175921710),(294,2408728227775945879062373678455595340235251738),(295,1121496924475826326),(297,33800682143498843958449921802457903283449052364834),(298,1753174),(299,1044962122311065646),(304,1414224295265525810),(305,100617461899411),(309,55314997849946225621712942),(310,614064203278897957975494238268),(313,1121515618656944322),(314,1085468126920122414),(318,1121515617918664857),(319,13892673582),(320,716157013214715950),(321,37222278495839615553578194296124170265),(322,1121523315976249390),(323,864788446711185455),(325,131951998918686),(326,8892204440823035707438),(327,37783175050993310903001119),(329,9150666047630171045977),(333,136901479964718),(335,932341891298746414),(336,75264155599130001312448599),(339,75264524651106718908145710),(340,932345738851180590),(342,16108011610),(343,571990867219176207609511329838),(344,7637816825615810560046),(345,1085466478256726062),(347,69823436044572409723928622),(348,1121520015965175968),(351,1049437680767713326),(358,1040449725315407918),(360,1040432131384459310),(363,2535585957496681918855927258791970),(364,123617277192009961460531234),(365,1040424983082360878),(367,9187564043776003088578),(368,7637668199130117226542),(369,510089329237018575083804254239),(370,716158662482157614),(371,126457662414941),(372,7084252321584223870998),(373,1441218405574606903),(378,7600882804521855770671),(379,9187564043223428407342),(380,41210611658959730244828730998794076218),(381,9187518980837264793646),(382,1013428676837523613),(383,132506990256174),(384,720663361621123118),(385,69822624248208380157542446),(386,118209782013998),(387,1040445327000789077),(389,9187582042779671871669),(390,1013428126678778013),(391,968361341193633916),(394,13651612981694099316791),(396,131955220553821),(404,391848905736118303),(406,1008927826995937430),(408,129361814882671981649944602),(410,9187564043223227007144),(413,113812943659143),(421,8486466158039662133442),(423,4464634536726975143992),(425,1121523315909451977),(440,98967590625448),(442,1121528813870047385),(449,222657816199244),(451,103370795438887662946811991),(457,131956429406266),(468,7932816104309470052406),(471,1013431425616298014),(472,9150666051479267631150),(474,72544035543928551600791611),(477,136905372786861),(479,75264524642109967228846272),(481,558491438736990230),(495,436943330768375441550184389349291197915186),(501,968387732626915470),(503,123708078530713),(519,16106602543),(521,15436726396),(522,36574249087246450819522586),(523,118211795427475),(527,136905372655817),(530,118211392823431),(531,391848905735921689),(533,100615381377070),(536,932332544577421451),(537,13825441839),(541,819754099772031030),(545,69823399115048315239088262),(551,11807033213144284971086),(557,62566154326069963429208095),(561,1121523314097201198),(563,9187564043226247192770),(564,11807033231835982643312),(574,37783396492972694656442394),(576,23757373539),(579,2535600816706162257166770866077730),(581,123705595232280),(583,100617260679225),(584,9187564033879190380738),(585,1013428127752511641),(587,1121528813870309568),(592,594280736703814358844337250335),(596,9150598470542459920441),(600,9150625515233054761018),(602,7084234319280879165463),(606,1621357445551800360),(614,13893132430),(616,1080977170065604742),(633,1013397337870090382),(635,131957301805228),(642,1765472633426133038),(648,72842392862798617900490811),(650,1013409982253522998),(655,1121514516997644435),(667,69822624248208381634142346),(670,16108011567),(671,16443408564),(673,1040455772025577518),(676,123707273224246),(679,75264192533107112520720444),(693,224307083640908),(694,216060746432588),(695,15089887040847405711394),(697,2332729673507802052770283804803106),(700,37782916774058281973399612),(709,113643491624268673533354039),(711,46850487741084089100754999),(717,131956831862838),(719,504463087286976556),(720,3187043),(721,3187015),(722,864791187973128223),(724,1013419880341561501),(730,1116978477548396571),(731,136904298455193),(732,3219811),(733,3383607),(734,132503030833198),(735,8486511197880870289497),(737,3547447),(738,3383611),(749,3547457),(752,12618009843415447429145),(753,213311967469652),(759,74961887327300494340022337),(764,1035908187906162790),(767,3383639),(768,14564114486),(770,55617339773603905295310879),(776,3514715),(779,1080944184179867760),(784,37783396492985339442847800),(791,9187518998432672481474),(793,131956831944768),(795,74960558977053760920043654),(801,4243188034501402378262),(803,1040432131183132718),(806,1121523315909517519),(810,309519770017737215012013072406),(811,4612077867333056913439),(812,11585118278274758623261),(815,37783396492984790827851801),(818,1585335794821455960),(823,3383667),(828,9187311809207695777850),(852,1040445321497026649),(855,1013410532143898771),(873,36574286205931623916429337),(883,103375185313602399407587406),(885,136905372278830),(887,80273610948666),(889,864771402066083904),(894,927821796849270862),(896,69823103579789034422542392),(898,80273610948698),(900,1008886590141939808),(912,62567150558337984136667162),(913,118211393020039),(917,4612208489316584267835),(919,126457663111222),(921,3894532165485191297845280232816699),(924,14020088512500852293692),(927,8301908637054419566616),(937,203967796092987),(947,9150666050926625734753),(957,596755109130037024306250653755),(964,8265105228602035347534),(970,571983612040409045366091399194),(974,40047557224702996404623561875719151672),(978,15436054575),(985,136354475212893),(994,136904768725208),(1001,6825858307258097033247),(1006,4612208495362153349176),(1008,4612208489316584456252),(1021,9187564043226314358990),(1046,3383583),(1048,4543646026293627706599692049244219),(1049,13892837515),(1057,3449209),(1060,8892393559568301957176),(1065,4464634536726975152184),(1068,69516998200531411834249275),(1071,131951999328286),(1072,127008090284239),(1076,127008023109834),(1088,113813010628679),(1091,15436726330),(1092,16106922042),(1093,16107962426),(1096,157236270161951),(1098,11437526296992653131814),(1101,1441220604597854264),(1107,131955221004312),(1119,67705712620638843091812430),(1127,3383643),(1128,3579082731499056414794),(1132,80273610948732),(1134,1040449725315408011),(1140,4464634531777360658488),(1150,126457662914590),(1155,3416445),(1156,1121530462063755417),(1158,932333094467510411),(1159,116010759012502),(1162,16107143215),(1163,131955221053470),(1166,131955221332032),(1167,720663362091032723),(1168,436899747295928380),(1182,127008023109774),(1193,1035945575462789254),(1199,105558955417664),(1202,113262583087151),(1204,15503745190),(1206,35737886253078),(1208,116010826260627),(1210,972895731307700371),(1213,16108011578),(1217,15033663581),(1220,136347495702621),(1223,1445719259778662482),(1226,968361341596418201),(1228,1695939),(1230,4612208486566060326968),(1233,37783396497499936803749944),(1235,1121528813869990061),(1236,131956832206944),(1237,175926222970921),(1239,1116979576859156510),(1241,27649384508),(1243,13651153631026661179442),(1246,175930249584699),(1247,4612231017210325770269),(1248,1116976274834137143),(1249,562985691508981786),(1250,1062970472231706764),(1254,16107962574),(1255,175929981149239),(1262,1116999922856960055),(1267,37783174906860530037088278),(1273,11585073225236054728730),(1274,16108011644),(1276,67706930164301651246252182),(1278,136353267228750),(1280,1040455769877454919),(1282,1116998272919207993),(1293,131954281717937),(1301,1116998273120706712),(1303,37783396492986988307603485),(1305,963853889651286074),(1306,13872496542762007986201),(1311,1035947225669820618),(1320,113256207982670),(1322,75264524642054433703206971),(1327,684596627222290455),(1339,1040449725517127830),(1348,1085494518957400233),(1351,563009333223759931),(1353,131956831666206),(1354,123709554942105),(1358,1121530462130856089),(1371,1121530462734835865),(1381,8486466158039527866443),(1401,414381199000330266),(1403,136354878570616),(1405,23287308348),(1406,1040449725315334227),(1407,824246153520562329),(1409,8486470661086043586694),(1410,8892393559566422908984),(1411,4612095881731566403615),(1413,10470252679),(1416,131955221250102),(1420,13893214406),(1425,824246703410585742),(1429,940939013525403965817992208413),(1441,226507516026905),(1447,67706930173310499835543699),(1448,87971600752663),(1460,614090803558053607940425924746),(1471,127008090284233),(1475,100616455241874),(1476,127005875232903),(1478,15436726319),(1482,1121523315976560841),(1486,136905372664009),(1493,1121528812863414441),(1500,75264229494205337832972438),(1501,4612122917624928018491),(1508,1085491218274820249),(1509,127008023109837),(1510,972895731307503763),(1513,1121515068766748853),(1515,72543186845076880935141488),(1517,85770228949019),(1518,1121523315305160857),(1522,123159128227894),(1524,37783396492985339442855992),(1526,4243161012903637934105),(1530,131956429209654),(1533,15435513903),(1537,74960116147105199498666038),(1539,131951864963100),(1548,12765561280206010277919),(1549,1080990368567386267),(1553,131956429013022),(1554,7084234324780115484736),(1557,684582881380982815),(1563,8486470663288824971398),(1564,131956429406304),(1574,968361891486474387),(1576,107214665932886),(1577,1040455773166624934),(1584,136905372573865),(1585,11437499272096421175334),(1588,1044962121573064870),(1594,8523413693231168536719),(1596,614085967264501865862002835606),(1597,1121523862846480534),(1600,7158165463547197513866),(1604,1035947225669755014),(1605,16107814970),(1615,98967590600762),(1619,34760196396652087829258266),(1621,810742502202261534),(1626,37783396492986989851140125),(1627,37783396492986990186684445),(1629,123159128309824),(1630,64987511270063823201181838),(1638,13825441889),(1644,9150296712868308394014),(1646,132502762340398),(1653,126457663193152),(1660,15436726362),(1668,11806479223652350386231),(1669,74961333740315296645193758),(1671,16107815002),(1673,14832705692),(1680,129757808771242),(1681,1040449725315334290),(1693,86867928915998),(1697,9150548930945954291766),(1700,7600923335263932358715),(1708,1117015867252736089),(1719,16108011726),(1721,8597218683924583137414),(1729,4612208486566060294173),(1738,1597518),(1744,824246703410618515),(1745,9150296712869919252510),(1749,37783396492986988307562525),(1750,828762947488833683),(1751,131956428505135),(1752,37783396492990288788676637),(1753,824246703410593945),(1760,1117010365533331514),(1766,126458870366255),(1772,58034379909235001332031552),(1779,37783211917454912755327005),(1783,126458871267424),(1786,124806650757288),(1790,131949516464240),(1793,9150404784419448447030),(1794,123155906158622),(1802,37783396492990289057349692),(1806,136355548954671),(1809,11437499272096421175318),(1814,85770296336442),(1825,1121530462130839705),(1827,1008905284121591904),(1829,100616455315591),(1830,963857191876902935),(1844,562999985562935327),(1846,391858252256043039),(1850,16107814959),(1853,7158165463545855164550),(1857,1121530462734844057),(1859,1950127362490720312),(1868,409863304178499615),(1871,927827290380263451),(1873,126454440779806),(1875,1121528813870317752),(1877,15571148995),(1883,1121515068766724249),(1887,111829881506892948957519927),(1891,12618550336945597931607),(1895,19194429564),(1898,16107815036),(1901,1080944184179867695),(1903,98967590600794),(1905,74961887183172657987985472),(1906,309521584070549423609117614102),(1918,12765664862997775466522),(1926,127008023109827),(1930,34759975017706603835285526),(1934,136905372786883),(1935,7084369463005371957271),(1963,123155906273310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400952 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x14a41a784510f05 0x944018879301ca 0x2fc0108a04817f 0x392010c79104a2) (w 0x1a9c01887930336 0x9443c887850042 0x134046800d0002 0x31342c788d88043)) (q (w 0x54c06f899500ee 0x1de1668ccc8063 0x342403e81910bb1 0x1de018827b00ee) (w 0xdbc01c8073136d 0x267405485c50cde 0x11f44f385d30fba 0x1ffc68485290596))) (q (q (w 0x1dc34587070fe6 0xc613d82230062 0x37c114891f11b1 0x100c31080c102a6) (w 0x1882039c27b0446 0x1f6684807787be 0xc407280730ffe 0xc613d822304a2)) (q (w 0x5c400f806f009d 0x17146318e230072 0xbac20a85d30b76 0x9ec01880f1003f) (w 0x88c0068001092a 0x86010804d011a 0x61410883070ad9 0xe6c1ca87cd0a0a)))) (q (q (q (w 0x1254010880b0ffa 0x13400185070002 0x14a436987688007 0xc343bc867d01ca) (w 0x134128815707de 0x1d7c05187770006 0x1e0a010c00d0eee 0x1443c9867f1dca)) (q (w 0x46a018ca050f22 0x13e24587f10156 0x13c23e8b5113cd 0x3ec34b405182ae) (w 0x3940188051104a 0x55c1f7830d140a 0x28bc3c1403184a2 0x7a028c6a70f26))) (q (q (w 0x1254078805104f6 0x8401882230002 0x7e006804d0006 0x1714467890702d1) (w 0xb2417985d30baa 0x7c3c880310d7a 0x3402680030042 0xe9c24980e480a3)) (q (w 0x27043f780410742 0x1e4435e882500a2 0x841118031003e 0xc026800d04a2) (w 0xb2c25b89a28007 0x1eec2738eab0a52 0x1df43b187b709ca 0xc5c18981e313ba))))) (q (q (q (q (w 0xe00680010006 0x1645b4401f881e 0x1e473a833f0716 0x3400080810516) (w 0x2802010c00309fa 0xf8418a858b0332 0x17fc3378843112a 0xbc42e985d70b76)) (q (w 0xc613d8223074e 0x841498621103d 0x7c001827b09fa 0x860018e1d0086) (w 0x3400184fd0f19 0x1360598e748087 0x39440f807708d1 0x94413d84fd009a))) (q (q (w 0x88c00680010006 0x38740218021003e 0x19bc129401f8006 0xb4c31186190b86) (w 0x14a43f08665059e 0x1bc424a87930f06 0x259435482230f0e 0x1e443af80030f0a)) (q (w 0x1cfa010c00d0002 0x14a43c18dab0da6 0x259405980e50f26 0x1d7c3c882230042) (w 0xc006800104a2 0x14a404788528043 0x1dac3b284b10ef2 0x10e0068777044a)))) (q (q (q (w 0x20436b80230da1 0x2252011c00d0002 0x16ec2e282bb03ea 0x113c3e785d30596) (w 0x1362818251001a 0x20cc292830f15f9 0x18844e785d30cde 0x218404383fd08fe)) (q (w 0x14613d822304a2 0x1ffc06e80310fe1 0x39403e825101ca 0x94413d804d00a2) (w 0x140c01182230002 0x2eec3f740238006 0x140c3e6886107fa 0x171401c804a8063))) (q (q (w 0x3a1c2e980b10c96 0xb2c111889b13ce 0x15bc2758a8e8073 0x12e315862d0706) (w 0x12c240875303dd 0xffc01c827704e2 0x3943f787b30ae6 0x202c3fe88250062)) (q (w 0x94402180230e32 0x140c0108001092a 0x4e454a40238006 0x197c424867d09de) (w 0x1da41d387790a52 0x1b243b280b301ca 0x34000808104a2 0x7c01180030a06)))))) (q (q (q (q (q (w 0x1052018c02104f6 0x3402780f117b6 0xb2c3ce404384f6 0x2cc07280430a52) (w 0x9ec0188223009a 0x7c001800104a2 0x1af200fc0230042 0x3ec020869707de)) (q (w 0x3943f78825074e 0x1ddc3e682230166 0x842818023003e 0x7e001800104a2) (w 0x8605c819f04b9 0x94400181f3003d 0x73c00d40038002 0x171401082bb057a))) (q (q (w 0x9dc13889b30b76 0xe00180088037 0x2f7200fc3a71cd9 0xc2a010c4631d8e) (w 0xb641774023898a 0x15cc1ff83990ad6 0xc62ed84511356 0x1fc2021c0c50f25)) (q (w 0x1b52019c6e50066 0xb2c12880e50652 0x12c03883148097 0xcc165825101ca) (w 0x88c12880e50086 0x8c2a9404d88fe 0x8464f82a30aaa 0xe9c2f0867d04fa)))) (q (q (q (w 0x1dac3b4862f01ca 0x400182510ec6 0x8e786862e8043 0xc5c18981e309c9) (w 0x840188606809f 0x1dcc3b587790ed2 0x34376876d0ebe 0x8c072837f092a)) (q (w 0x8612880010006 0x1fc405b83a70785 0x9f475b40318dca 0x15e2028c6891dbe) (w 0x29436f8f570a16 0xb2c07d8051074e 0xc00680430062 0xc611184f7009e))) (q (q (w 0x14c018821b053d 0x137c2718285172a 0x8c072804f06aa 0x427b82510006) (w 0x142018c021001a 0x390a028c7f101f6 0x3043ff406f84fa 0x3ec052867280e3)) (q (w 0x14ec028806f00e2 0x2e54272805306e2 0x13c0268043050a 0x8c072837f09ee) (w 0xc0c2822304a2 0x40188021001a 0xc608780d88043 0x247448b831905c6))))) (q (q (q (q (w 0x346878c391daa 0x54c089404d8726 0x3c017828080a3 0x153c0298bcd09a2) (w 0x3a7a007c27316fe 0x3ec4538051180e 0x73416d800f01ca 0x19644f982bb01fa)) (q (w 0x247418c82cb01d2 0x1346878c391daa 0x94400683930446 0x13dc02780010006) (w 0x195c36a400f8042 0xcbc00f40218fe2 0x3940218b190042 0x4128800d1796))) (q (q (w 0x7e0078c231116 0x1fc2010c8690001 0xd6c0c2402f8096 0x1e146ec80f88097) (w 0x3c025801e809b 0x8d43f5400f939a 0x7e27e878d103e 0xe2025c00d081e)) (q (w 0x6e16582230036 0x39449e805f17ad 0x1e440f87eb0036 0x13f438888030f1a) (w 0x346d7804b1112 0xe6000849504a2 0x19e2007c00f1cea 0x2ec13e8ea717ba)))) (q (q (q (w 0x3c78e81150922 0x2952025c0010006 0x120401980db1eae 0x3402185050b72) (w 0x12441bf8507092a 0xc08a80e51e3a 0x88c1288001001e 0x134158404f8096)) (q (w 0x3afc32585db137a 0x10428285b90902 0x13c07980cf074e 0x1254006804b0446) (w 0x3c74248837f0a0e 0x3c001811501ca 0x2952026c2510002 0x2d43fd404f88a2))) (q (q (w 0x3c000800d092e 0xcd2026c04d0006 0x9f47538bdd0546 0x1c43c940519e3a) (w 0x3c7c22880f480bf 0x1be3c287830cfe 0x1a2434686750035 0x14402f806f01f6)) (q (w 0x124402580e50446 0x1254128800d022a 0x4001800f1e3a 0x10cc026401b809a) (w 0x140c3b2404b8036 0x1f045288a5480a3 0x12c4b280510a06 0xc000800d0036))))))) (q (q (q (q (q (q (w 0x82007c04d001e 0xc000862f06b6 0x3e200dc00d0efa 0x39402183a70082) (w 0x1e0c11184510036 0x343af87850f26 0x2c64011401b84a2 0x860018001067e)) (q (w 0x43c05b85a1038d 0xcc37283a70902 0x8e111880f0fe2 0x39411180a5005d) (w 0x8c42f802f84a2 0x6c12880e5092a 0x4010837f1116 0x1ffc01786d68047))) (q (q (w 0x84445801b0046 0x16ec04e823a8047 0x26f406c85d301fa 0x3cc0fc82cb0332) (w 0x84072802300c6 0x75400d888b0446 0xeec01c800f04a2 0x6e00780010006)) (q (w 0x2732010c50b0ac1 0x400183bb0036 0x379c352400f801e 0x19f474183ef0a4e) (w 0x1d8c001826f04f2 0x30aa00dc00d0ebe 0x2dc00d82e907de 0x1de4006875f0ec6)))) (q (q (q (w 0x19340728769074e 0x9440008003001e 0x34041875e8037 0x175448380208047) (w 0x3c4716802305e6 0x1de400d86c9005a 0x343b1875f0ee6 0x40200dc003001e)) (q (w 0xe9c0ed845508ae 0x1e4c3c186cb00d6 0xdfc24a800d0f0e 0xc007864d01ca) (w 0x8611182510002 0x203c3f881470dc9 0x400185410e3a 0x1ac2011c01b0042))) (q (q (w 0x4243cf868907de 0x10434d402f814a 0x1b3c33983a707de 0x8c07d802f0daa) (w 0x3c32680e50042 0x88c12880010006 0x10435340218036 0x8e3c9878312be)) (q (w 0x19c2017cbdb01b1 0x3ec2db86890216 0xb40788023005e 0x6c11180210432) (w 0x3c32680e5001a 0x8612880010006 0x6c010800d003d 0xb427e8122803f))))) (q (q (q (q (w 0x7cc00d8223003e 0x3c32680e50042 0x6e12880010006 0x6c00fcf1d08cd) (w 0x6e00780030002 0x8600d800d1239 0xc2011c01b1915 0x343c76a89170596)) (q (w 0xbe010801b0046 0x2c00881fb0f2d 0x362018c01b001e 0xce16584fb1d3e) (w 0x198c072841b00c9 0x1042e283a70ba6 0xcc35c84590cb2 0x9446878ed5005a))) (q (q (w 0x8401880230446 0x6c001800f005e 0xb7c3e284748037 0xc00084bf1e3a) (w 0x6004800f0036 0xe00680ff135d 0x882007c45f00cd 0x2c2c771401b8b7a)) (q (w 0x166a010c00d0f0a 0x286c13540238002 0xb840d581950466 0x8ec031800d022e) (w 0x2c2c3b389a8805f 0x8c154823b005e 0x3407f8a9304fe 0xce0008bf48063)))) (q (q (q (w 0xaba017c2e5005d 0x9bc66c81e5018e 0x1b2c36b87010073 0x1b1c36f86e30d9e) (w 0xc400680ff0002 0x1d74399874c8083 0x1d6c300886101ca 0x400687410e9e)) (q (w 0xaa40e2404386fe 0x10403180430097 0x27d2018c0090062 0x2a4c4bd86330942) (w 0x5b2020c9a9001a 0xbc13f824b053a 0x18c01182a9029e 0x24018800d0082))) (q (q (w 0x7841488302805f 0xa6c09681e903ae 0x29da020c1ad12d2 0x25b40508e4d121e) (w 0x3445dc404d8d92 0xadc629844318d2 0x1460d6896900fe 0x744b68e9914bd)) (q (w 0x13402882551846 0x16c181826f053a 0x25a400e807f0082 0xc40178033035a) (w 0xa4022867a8067 0x114400785730d46 0x12541bf874d0eba 0x1d043ab874f0dd2)))))) (q (q (q (q (q (w 0x954000800d0e86 0x3e0178033059a 0x18c007807f0081 0x24018802f0066) (w 0xa6154814e801f 0xab44fa87d30c09 0x8c4bd800d0c66 0x8bc070402f9526)) (q (w 0xd5457d8efc8063 0x306c01882550712 0x25ec31982ad076a 0x3c03184f3001a) (w 0x8c154823b01fa 0xa2011c009005e 0x56c591402980c6 0xc62478b06805f))) (q (q (w 0x1d741d381050499 0x95400486010e9a 0x343a180230166 0x152435187470e82) (w 0x263a019c001001e 0x11fc36a803f074e 0x241d880030d92 0x95400e800d01fe)) (q (w 0x6b44b4800f0166 0x297a01fc0230066 0xbf2028c1451122 0x4da02fc1ad12d2) (w 0x7ac0f6805f138a 0x2cac0ea869b03b2 0x1441d786d51956 0x171446789071d9e)))) (q (q (q (w 0xbc42e985d5105a 0x9bc14e8291009a 0x10414d805b0606 0x7401f83530012) (w 0x3c0598255004a 0x8c01981ad12d2 0xfe031804a801f 0x3e0198023001e)) (q (w 0x1d74165808b0e99 0x343a187410d8e 0x8e00480010e9e 0x14ec02489091595) (w 0x1d34689846b0546 0x1d043a180d50876 0x1a8c23a86eb0eba 0x1d1c09b847b02ce))) (q (q (w 0x3436380ff0126 0x40118549001e 0x233c0ef823a8047 0x385407286631806) (w 0xdfc3ad87330e72 0x1d0c3a082cb0c02 0xce2288001001a 0xcc2a782a7057d)) (q (w 0x1804031800f08a2 0x343a187410596 0x138c10240338002 0x1d3c2a483890136) (w 0x1d743a680d50066 0x401180630012 0x63c0074023801e 0x43a0800d0e86))))) (q (q (q (q (w 0x350c28840338046 0x18040218861152a 0x1d6c36380090eba 0x3c011803301fe) (w 0x43a0800d0e86 0x1b9424386d48047 0xdfc03082550806 0x3fc36086e30046)) (q (w 0xfbc6894033801a 0x112c1d7899d19b2 0x1b9400182cb0ef6 0x1b2436780330dae) (w 0x3407f86e30d96 0x2f4c0294033801e 0x2342020c41f04e6 0x1bbc1aa82631466))) (q (q (w 0x95413f8389074e 0x1fc14682910082 0x11443b1829b0126 0x8c3bc800f0ed2) (w 0x9cc4ba80528087 0x98c64f4049883e 0x136446882ff1466 0x1de43b4845106aa)) (q (w 0x28fc5ce834a8097 0x12412a83a70096 0x1da4021805b0dde 0x24c03f87630ed6) (w 0x8c00780330536 0x15541e980528087 0x13646b981030aa2 0xa3414880410712)))) (q (q (q (w 0x106049807f099a 0x5e446c80310e09 0x12411c86f302fa 0x1e7a018c05b00fe) (w 0x1df43dd86cf051e 0x3c00680308097 0x25407b40318046 0x2a7413180bd0a7e)) (q (w 0x1a22026c29d04fa 0xb2c0268051884e 0x17e3c187050fe2 0x114446c804d0d31) (w 0xe9c22d8af3080a 0x17e03f805f021e 0x13433984051775 0x1b2c37286d50472))) (q (q (w 0x12c018825500be 0x10402d8093001a 0x3c01180330536 0x1004141404b8086) (w 0x95434583a717da 0x1c243f18031009a 0x10c02587a30dae 0x16c049807f001a)) (q (w 0x8c019829b0082 0x9040294031801e 0xae45ce847505fa 0x24c0188d95026e) (w 0x3c1bf800d0066 0x105c5a740318046 0x14c11d802905c2 0x18c15483eb066e)))))))) (q (q (q (q (q (q (q (w 0x8ec00c87230432 0xbe43bc40298552 0xce3bb876b0ed2 0x1ff43ff88310fc5) (w 0xdc01a88248087 0x45c1aa80210086 0x6403182e10712 0xcc12a82a90476)) (q (w 0x861bf80230062 0x35644e187210fe1 0x72c0fc8045039a 0x8400381ab1616) (w 0x18c1bf82550066 0xaa411d801901fa 0x31e2010c0230062 0xcdc0428327197a))) (q (q (w 0xfac1d480290496 0x400680210e46 0xaa411d801900c6 0x4a200cc0230062) (w 0x3ac64489530646 0x941c4821106b6 0x8c154823b0032 0x10200cc03100c6)) (q (w 0xc403180190536 0x660048023001e 0xff422584751ead 0x1b941658621133a) (w 0x1b8c36480030072 0x3fc0d68969003a 0xfc0118019001a 0x269a010c0190046)))) (q (q (q (w 0xbdc14d83350b7a 0x8c00c800f0042 0x6629e800f8012 0x3fc010cea3001d) (w 0x404f4023801a 0x340444029801e 0xa243484031801e 0xff42258a95133a)) (q (w 0xb2c29485110ef6 0xdc3fb80091032 0x3c2808771102e 0xc401180290032) (w 0xde5fd800e806b 0xcec00585a91615 0x100c42c87e88073 0xdc28088170fee))) (q (q (w 0x10940e58255001e 0x7c401c8007000a 0x8c01a802901a6 0x34ec1658e14800b) (w 0x1b5c35486e10dca 0x1437186c90d96 0x1a6a003c00d01fe 0x144465a8da31792)) (q (w 0x95436a83a70dca 0x13f436f86cf0166 0x1b8c36486cb0dc2 0x3407f800f000a) (w 0x2eec3ae4007800e 0x1d0400687430e9a 0x43ad80050d52 0x348a011c0010e9e))))) (q (q (q (q (w 0x35c53b826f12e2 0x121c228825510a6 0x1bc43c985290f06 0x1aa4003837f001a) (w 0x1540e04035800a 0xcb40b68a2b056a 0x6a40a58b1901de 0x348c4878971010a)) (q (w 0x218406b8a7711ba 0x1c002800d067e 0x168c2ff86e68073 0xa2417885e30ba6) (w 0x18dc08b8aff0d32 0xe9c22689831066 0x1c7440787f10ae6 0x1c5c4849506fe))) (q (q (w 0x14354803904aa 0x14da01fc023006a 0x9bc3588153121a 0x36c4310873304da) (w 0x954006803f0596 0xdfc00380390066 0x8c01a80050d52 0x540b787ba806b)) (q (w 0x2e241bf80350022 0xe412a8007000a 0x368445f40358046 0x1a2a01fc1531646) (w 0xb2c294803f034e 0xd43c280430ffe 0xcc12a8b89001a 0x8c00280070072)))) (q (q (q (w 0xec57f403586fe 0xfe30883308077 0x30c01d81350b6a 0xe9c165857300da) (w 0x1c643fe88251312 0xcc01a87ef0f22 0x345c4803904aa 0x8c003849506fe)) (q (w 0x1882011c009000a 0x2a54254875d1a86 0x1d0c003860108f6 0x8c0598741001a) (w 0x1d640008747000a 0x9c3c640338002 0x1640174027801a 0xbe0a086170d26))) (q (q (w 0xb2c144840711d1 0x13f440f8dfd005e 0x2cc12a840f004e 0x2e24011800f023a) (w 0xd60198007000a 0x1c1fe8a951b81 0x1a414c81e08073 0x56c131853702ea)) (q (w 0xee419837f1b2a 0x1de401c81a317d1 0xe6011800d0ebe 0x1e4c4af8cb50d4d) (w 0x32dc33840418f06 0x1fc2021c6990d12 0x14442ff84d9070e 0xa242038b43160a)))))) (q (q (q (q (q (w 0x3c401c80410086 0x95431b803b0d5e 0xd46ca80b31066 0x1c1bf800d1712) (w 0x2400280330046 0x16d401f81068067 0x5c06686af0d7a 0x245c487ef1066)) (q (w 0x2cc41282550596 0x343c887770046 0xcc3ad80050f6e 0x3a002c0070002) (w 0x1e000875709fa 0x43a0800d0b49 0x9c011c0010d8e 0xce207800e804f))) (q (q (w 0xcc145803d1229 0x3a013c00f004e 0x3401b80910f4a 0x28cc3214035801e) (w 0xde12a876b1c9a 0xe63c984b50131 0x95401dc5070541 0x14201ec005022a)) (q (w 0xe401e8e690596 0x9541ba8491006e 0x9c4cc8035022a 0x2400680050046) (w 0x1b92010c0210047 0x1b5c01086d5009e 0x3401186c90d96 0xd2010c027000a)))) (q (q (q (w 0x84002899908ce 0x20cc76d4021804e 0x84003800f00fe 0x3c6d781af000a) (w 0x13c3a640238042 0x14007809f0eba 0x43a0800d0e86 0x9e01180010e9e)) (q (w 0x3c00681150111 0x309201ac0050046 0x14043c5857306ea 0x1e0c228803504aa) (w 0xdfc00686f10f26 0x8c0138009001e 0xa1c6904035800a 0xd6c2778c610a2e))) (q (q (w 0x35c62882070092 0x3c00683dd022a 0xde002802100fe 0x11442b9804d0b7d) (w 0x1c342fc87e90922 0x20cc3d285010f56 0x95403f800f06fe 0x9c0108009006e)) (q (w 0xb5a01cc0050046 0x1bb43bc87691466 0x20cc382403d84aa 0x83c1dd8ede8083) (w 0x13c02080cd18f6 0xdd4248803d0076 0xe424a84bf1e3a 0x95403f837f006a))))) (q (q (q (q (w 0x9c0108009006e 0x1aca01ac0050046 0xfa459580a10862 0x17142ff88cf120e) (w 0xcbc4de85d30baa 0x22fc3848361071a 0x391a01cc3a706fe 0x33463d820f0776)) (q (w 0x1f8c6e684bf0072 0xd43b587850ffe 0x34004803704aa 0x1fc0108023001e) (w 0x1fa2011c005004e 0x171440c86b70cb2 0x8242e98501043a 0x9bc0a48bfb05e6))) (q (q (w 0x6d44a98c810716 0x6ec09b8bab173a 0x20cc01b80f10922 0x1fc016800f001a) (w 0x841bf8d950062 0x8c00c80050052 0xd8444080e68033 0x185c082845900b2)) (q (w 0xbc40f87eb0d72 0x3407884fd00f2 0x1c019807f001e 0x8c00c864d04aa) (w 0x1eba003c0050042 0x3c003802d09fa 0x2401080050046 0x6400f8022800f)))) (q (q (q (w 0x2734002c007000a 0x2e1c0d68b02800f 0x3e002830501ae 0x191c02e805702f9) (w 0x34c2154019838a 0x860028d6e803f 0x8e00280011621 0x6e431b80d30601)) (q (w 0x1f3a013c1570d5e 0x245c27d87bf00f6 0x8c00e80051916 0x1ec3f540298042) (w 0xa43b986df103e 0xa60108023003a 0x3c109817f18e9 0x140ab86af0372))) (q (q (w 0x1e52017c1ad1c96 0x1bf46a48e9f019a 0x13ec0128201005e 0x1c002800d1916) (w 0x8c00e81ad0052 0x80430b40078042 0x1c03c801901a6 0x840148023035a)) (q (w 0x1342003c0051cea 0x1c0058011002a 0x11c73d4007800a 0xa746d98b231b5a) (w 0x1b441f78e048017 0x4600680ff000a 0x3407f800511f9 0x3417886ca802b))))))) (q (q (q (q (q (q (w 0x18c40c084bc8033 0x1f7422b856d0b3e 0xb2c39c84550a8e 0x141c37280030daa) (w 0x1b2c36c86c90dc6 0x1c00680ff092a 0x175c48388430012 0x4466c80190baa)) (q (w 0x3407f80150d96 0x1b944df86d48007 0x1a6c36586e30012 0xe00680ff0006) (w 0x1cba008c0050055 0x306200ac0050002 0xe9c08780a1007e 0xb9c12a86550596))) (q (q (w 0x24065841319f2 0x444438def002a 0x8c412a4019800a 0x104c065852719f2) (w 0x2bc00a8009156e 0xc00280190022 0x1465d401181c6 0x22c67c4019801a)) (q (w 0x37bc00484130596 0x660028019110e 0xc0038005012d 0x2b478a40218032) (w 0x240538cf9074e 0x8412a88870392 0x23f400c8011000a 0x33746fa4011800a)))) (q (q (q (w 0x95c17b81ad0536 0x12fc00087410033 0x743a14021800e 0x63a00ec001001a) (w 0x4010801d0032 0x8b400cc007097e 0x440018005001a 0x4428180188043)) (q (w 0x1401086d10006 0x140008be48007 0x342f78cea8023 0x135c28d4021800a) (w 0xacc13a84c31512 0x33416886470026 0x1c66e82010c6e 0x440d680031712))) (q (q (w 0x140c3e040218042 0x1f3c39587be8047 0x2594281876513fa 0x8c0108005001a) (w 0x33aa010c0050042 0x76002800d003a 0xc00080270a29 0x32450240238042)) (q (w 0x32d46c183a1074e 0x1a8c3ae8e0308b2 0x343a086010e9a 0x952013c01d0002) (w 0x360c10e83a71a16 0x14a422c8dab196a 0x221c67c813d0826 0x9bc6c14029800a))))) (q (q (q (q (w 0x1de4181852908b2 0x743b486a50402 0xae0d680031712 0x8742e2826104e9) (w 0xb4432385d30026 0x18dc13780cd05e6 0x337410080f10606 0xac0d68b89001a)) (q (w 0x9c09d801d0052 0x9e00380230006 0x1e5410080cd002d 0xb240828025035a) (w 0x1ddc3ad8af70fde 0x7401180270d7a 0x5e00180050002 0x1a1412a82891469))) (q (q (w 0x210c0ab83ef061a 0x26f44df85d70d5a 0x1f343df89fd0f9e 0x5c4b285030eca) (w 0xc002800d0042 0x2e0a9800a802f 0xeb4009c01b0025 0x35c0078c370a3e)) (q (w 0x7c14d8019000a 0x5c003802d0022 0x7dc490401b8006 0x104c00582cb0036) (w 0x221c00a801f05ce 0x1400c8def003a 0x2e00b8003005a 0x5c001802d0021)))) (q (q (q (w 0x6a463d80ec8023 0x35c1038b87097e 0x6e00282f5000e 0xefa010c0051719) (w 0x3400d8021016a 0x140088017000e 0x8200dc00b0006 0x2c008801b1712)) (q (w 0x6400a400b8006 0x1efc07482bc8023 0x35244c187cf1d3e 0x343b287c10efe) (w 0x93c10e8395000a 0x2c00885b70186 0xbec6f780170006 0x5c00880050b6e))) (q (q (w 0x2144fc40158006 0x3406b800f186e 0x1efa00dc01f000a 0x1e244c18e9f194e) (w 0x6c12a80050eca 0x2c1ca801108da 0x5600a80170006 0x5600a80051bdd)) (q (w 0x106c28f89750025 0x4414d8007001e 0x7fa001c0170006 0x33e422c810503a6) (w 0x4f444382c90826 0x1c2838005003a 0x5400182550016 0x2e34001c0170032)))))) (q (q (w 0xb7c2a7400f800a 0x1efc02784590f82 0x1d943568d490f9e 0x1400689650a06) (w 0x2c001800f097e 0xe0048007002e 0x150a003c00500ea 0x1d1c3cb80070a06)) (w 0x1400183170622 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h55 h59 h95 h117 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4142,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1177 u95 95) u119 119),Z2227,Z3718⟩,⟨(R u65 Z447 65),Z1404,(R Z2511 u53 53),Z3926⟩,⟨Z622,(R (R Z1655 u95 95) u128 128),(R u63 (R u55 Z2824 55) 63),Z3996⟩,⟨(R u18 Z890 18),(R u55 (R u40 Z1961 40) 55),Z3413,Z4068⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4165 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1247,Z2258,Z3763⟩,⟨Z512,Z1433,Z2604,Z3943⟩,⟨Z678,(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),Z4017⟩,⟨Z940,Z2064,Z3491,Z4085⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1322 82),Z2285,Z3823⟩,⟨Z543,(R (R Z1473 u31 31) u61 61),Z2679,Z3961⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1790,Z3071,(R Z4034 u93 93)⟩,⟨(R u82 Z998 82),(R u34 Z2128 34),Z3578,Z4105⟩⟩,⟨⟨Z345,Z1375,Z2351,Z3868⟩,⟨Z564,(R (R Z1549 u93 93) u126 126),(R u125 (R u117 Z2744 117) 125),(R Z3978 u121 121)⟩,⟨Z816,(R u117 Z1894 117),(R (R Z3201 u61 61) u64 64),(R Z4051 u93 93)⟩,⟨(R u82 Z1103 82),(R (R Z2191 u47 47) u59 59),Z3633,(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4148 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1210,Z2235,Z3726⟩,⟨Z455,Z1413,(R u34 (R u18 Z2560 18) 34),(R Z3930 u109 109)⟩,⟨Z631,(R u34 (R u1 Z1663 1) 34),(R u55 Z2860 55),Z4000⟩,⟨(R u82 Z903 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3437,Z4072⟩⟩,⟨⟨(R u65 Z127 65),Z1260,Z2265,Z3769⟩,⟨Z520,Z1439,Z2624,Z3947⟩,⟨Z701,(R u98 Z1740 98),Z2966,Z4021⟩,⟨Z952,Z2086,Z3521,Z4091⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3840⟩,⟨Z547,Z1503,Z2690,(R Z3965 u93 93)⟩,⟨Z755,Z1795,(R (R Z3094 u59 59) u64 64),Z4038⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3593,Z4110⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z1390 u95 95) u123 123),(R (R Z2376 u109 109) u126 126),Z3876⟩,⟨(R Z588 u16 16),(R (R (R Z1627 u16 16) u24 24) u31 31),Z2767,Z3983⟩,⟨(R Z825 u72 72),(R u34 Z1911 34),Z3321,(R (R Z4055 u93 93) u109 109)⟩,⟨(R u82 Z1113 82),(R (R Z2196 u47 47) u59 59),Z3641,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4152 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1217,(R Z2247 u36 36),Z3739⟩,⟨(R Z484 u2 2),Z1424,(R u98 (R u82 Z2586 82) 98),Z3934⟩,⟨Z637,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4009⟩,⟨(R u82 Z910 82),(R u40 (R u8 Z2015 8) 40),Z3458,Z4077⟩⟩,⟨⟨(R Z139 u68 68),Z1288,Z2269,Z3794⟩,⟨Z528,Z1444,(R Z2643 u119 119),(R Z3951 u109 109)⟩,⟨Z719,Z1763,Z2972,Z4025⟩,⟨Z963,(R Z2112 u109 109),Z3540,(R Z4097 u121 121)⟩⟩,⟨⟨(R u65 Z239 65),Z1341,Z2332,Z3854⟩,⟨Z554,Z1508,Z2699,Z3969⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),Z4042⟩,⟨Z1037,(R u98 Z2154 98),Z3613,(R Z4114 u109 109)⟩⟩,⟨⟨(R u1 Z420 1),Z1395,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3918⟩,⟨(R Z612 u68 68),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u117 Z2783 117),Z3987⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z3333,(R Z4059 u93 93)⟩,⟨(R u82 Z1120 82),Z2211,Z3661,(R (R Z4132 u109 109) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4157 u126 126),Z88,Z88⟩,(R Z1231 u72 72),Z2254,Z3758⟩,⟨Z498,Z1428,Z2597,(R Z3939 u126 126)⟩,⟨Z646,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4013⟩,⟨Z917,(R u40 Z2025 40),Z3465,Z4081⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1306 18),Z2273,Z3813⟩,⟨Z532,Z1455,Z2652,Z3957⟩,⟨Z723,Z1778,Z2991,Z4030⟩,⟨Z970,(R u34 Z2119 34),Z3564,(R Z4101 u126 126)⟩⟩,⟨⟨Z341,(R (R Z1364 u31 31) u59 59),Z2339,Z3861⟩,⟨Z558,Z1515,(R u125 (R u117 Z2734 117) 125),Z3973⟩,⟨Z809,(R Z1875 u53 53),Z3196,(R Z4047 u121 121)⟩,⟨(R Z1070 u93 93),(R u98 Z2161 98),Z3618,Z4118⟩⟩,⟨⟨(R u65 Z437 65),Z1400,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3922⟩,⟨(R Z616 u68 68),Z1646,(R u63 (R u55 Z2811 55) 63),Z3992⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1949 98),Z3341,(R (R Z4064 u93 93) u126 126)⟩,⟨Z1156,(R (R Z2221 u111 111) u123 123),Z3694,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4145,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1179 u95 95) u119 119),Z2229,Z3719⟩,⟨(R u65 Z449 65),Z1406,(R Z2538 u121 121),Z3927⟩,⟨Z625,(R (R Z1656 u95 95) u128 128),(R u63 (R u55 Z2826 55) 63),(R Z3997 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u55 (R u40 Z1964 40) 55),Z3417,(R Z4069 u109 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4166 u121 121) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1248,Z2259,Z3764⟩,⟨Z515,Z1436,(R u55 Z2606 55),Z3944⟩,⟨Z690,(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),(R Z4018 u93 93)⟩,⟨Z948,Z2067,Z3495,Z4086⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1323 82),(R (R Z2297 u47 47) u61 61),Z3833⟩,⟨Z544,Z1500,Z2680,Z3962⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z1791,Z3087,Z4035⟩,⟨(R u82 Z1000 82),(R u34 Z2131 34),Z3579,Z4106⟩⟩,⟨⟨Z346,Z1381,Z2355,Z3873⟩,⟨Z565,(R (R Z1550 u93 93) u126 126),(R u125 (R u117 Z2746 117) 125),Z3979⟩,⟨Z819,Z1905,Z3317,(R Z4052 u93 93)⟩,⟨(R u82 Z1107 82),(R Z2192 u47 47),Z3635,(R Z4124 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4149,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1212,Z2236,Z3733⟩,⟨Z459,Z1414,(R u34 (R u18 Z2561 18) 34),Z3931⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),(R u55 (R u40 Z2862 40) 55),Z4002⟩,⟨(R u82 Z906 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3445,Z4073⟩⟩,⟨⟨(R u65 Z128 65),Z1264,Z2266,Z3773⟩,⟨Z522,Z1440,Z2630,Z3948⟩,⟨Z703,(R u98 Z1742 98),Z2968,Z4022⟩,⟨Z960,Z2088,Z3524,Z4092⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),Z2329,Z3841⟩,⟨Z548,Z1504,Z2691,Z3966⟩,⟨(R (R Z773 u95 95) u111 111),Z1796,(R (R Z3096 u59 59) u64 64),Z4039⟩,⟨(R Z1021 u68 68),(R u98 Z2148 98),Z3594,(R Z4111 u121 121)⟩⟩,⟨⟨Z406,(R (R Z1392 u95 95) u123 123),(R (R Z2380 u109 109) u126 126),Z3878⟩,⟨Z594,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2773,Z3984⟩,⟨(R Z828 u72 72),(R u40 (R u34 Z1916 34) 40),Z3325,(R Z4056 u93 93)⟩,⟨(R u82 Z1114 82),Z2198,Z3642,(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4154,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1223,Z2250,Z3741⟩,⟨Z486,Z1425,(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨Z638,(R u98 (R u65 Z1692 65) 98),(R (R Z2907 u119 119) u128 128),Z4010⟩,⟨(R u82 Z912 82),(R u40 Z2019 40),Z3460,(R Z4078 u126 126)⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R u18 Z1290 18),Z2270,Z3799⟩,⟨Z529,Z1445,(R (R Z2645 u119 119) u123 123),Z3952⟩,⟨Z720,Z1766,Z2977,Z4026⟩,⟨Z964,(R (R Z2115 u109 109) u121 121),Z3553,(R Z4098 u121 121)⟩⟩,⟨⟨Z293,Z1343,Z2333,Z3858⟩,⟨Z555,Z1509,(R u125 (R u117 Z2731 117) 125),Z3970⟩,⟨Z804,(R (R Z1850 u68 68) u104 104),(R (R Z3120 u123 123) u128 128),Z4043⟩,⟨(R Z1046 u53 53),(R u98 Z2157 98),Z3614,Z4115⟩⟩,⟨⟨(R u1 Z424 1),Z1397,Z2474,Z3919⟩,⟨(R Z613 u68 68),(R (R (R Z1632 u16 16) u24 24) u64 64),(R u117 Z2789 117),Z3988⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z3335,(R Z4061 u93 93)⟩,⟨Z1129,(R (R Z2217 u111 111) u123 123),Z3663,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4162 u121 121),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R Z1234 u72 72),Z2255,Z3759⟩,⟨Z501,Z1429,Z2598,Z3940⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 Z1730 98),(R (R Z2911 u104 104) u128 128),Z4014⟩,⟨Z922,(R u40 (R u8 Z2026 8) 40),Z3467,Z4082⟩⟩,⟨⟨(R u1 Z212 1),Z1311,Z2274,Z3816⟩,⟨Z539,(R (R Z1469 u31 31) u61 61),Z2656,(R Z3958 u121 121)⟩,⟨Z724,Z1779,Z3007,(R Z4031 u121 121)⟩,⟨(R u18 Z972 18),(R u34 Z2122 34),Z3572,(R Z4102 u126 126)⟩⟩,⟨⟨Z342,(R (R Z1366 u31 31) u59 59),Z2341,Z3863⟩,⟨Z559,Z1516,(R u125 (R u117 Z2735 117) 125),Z3974⟩,⟨Z810,(R u117 Z1881 117),(R (R Z3198 u61 61) u64 64),Z4048⟩,⟨(R u18 Z1081 18),Z2166,Z3619,Z4120⟩⟩,⟨⟨(R u65 Z440 65),Z1401,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3923⟩,⟨(R Z617 u68 68),Z1649,(R u63 (R u55 Z2814 55) 63),Z3993⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1950 98),Z3352,Z4065⟩,⟨Z1158,(R (R Z2222 u111 111) u123 123),Z3697,(R Z4138 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1180 u95 95) u119 119),Z2230,Z3722⟩,⟨(R u65 Z450 65),Z1411,(R u34 (R u18 Z2551 18) 34),Z3928⟩,⟨Z628,(R (R Z1657 u95 95) u128 128),(R u55 (R Z2829 u53 53) 55),(R Z3998 u109 109)⟩,⟨(R u82 Z901 82),(R u55 Z1970 55),Z3432,Z4070⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4167 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1256,Z2261,Z3765⟩,⟨Z518,Z1437,(R u55 Z2613 55),(R Z3945 u93 93)⟩,⟨(R Z694 u16 16),(R u98 Z1737 98),(R (R Z2938 u59 59) u61 61),Z4019⟩,⟨Z950,Z2070,Z3496,Z4088⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),(R (R Z2299 u47 47) u61 61),Z3835⟩,⟨Z545,Z1501,Z2681,Z3963⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z1792,(R (R Z3092 u59 59) u64 64),Z4036⟩,⟨(R u82 Z1007 82),(R u34 Z2134 34),Z3589,Z4107⟩⟩,⟨⟨(R Z347 u72 72),(R Z1388 u95 95),Z2368,Z3874⟩,⟨Z568,(R (R Z1551 u93 93) u126 126),(R (R u117 Z2749 117) u119 119),(R Z3980 u126 126)⟩,⟨Z822,(R u40 (R u34 Z1906 34) 40),Z3318,(R Z4053 u93 93)⟩,⟨(R u82 Z1108 82),(R (R Z2193 u47 47) u59 59),Z3637,(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4150,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1213,Z2239,Z3735⟩,⟨Z460,Z1421,(R u98 (R u82 Z2577 82) 98),Z3932⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),(R u55 (R u40 Z2865 40) 55),Z4005⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3452,Z4075⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u93 93),Z2267,Z3774⟩,⟨Z524,Z1441,(R (R Z2641 u119 119) u123 123),Z3949⟩,⟨Z716,(R u98 (R Z1745 u66 66) 98),Z2969,Z4023⟩,⟨Z961,Z2094,Z3525,Z4095⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),Z2330,Z3848⟩,⟨Z550,Z1506,Z2696,Z3967⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1827 98),Z3117,(R Z4040 u109 109)⟩,⟨Z1023,(R u98 Z2151 98),Z3595,Z4112⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1393 u95 95) u123 123),Z2435,Z3879⟩,⟨Z598,(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2776 u53 53),(R Z3985 u93 93)⟩,⟨(R Z829 u72 72),(R u40 (R u34 Z1917 34) 40),Z3327,(R Z4057 u93 93)⟩,⟨(R u82 Z1115 82),Z2200,Z3644,(R (R Z4130 u109 109) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4155 u121 121),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1226,Z2252,Z3745⟩,⟨Z489,Z1426,Z2594,(R Z3937 u121 121)⟩,⟨Z639,(R u98 (R u65 Z1694 65) 98),(R (R Z2908 u104 104) u119 119),(R Z4011 u121 121)⟩,⟨(R u82 Z914 82),(R u40 (R u8 Z2020 8) 40),Z3462,Z4079⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),(R u18 Z1296 18),Z2271,Z3800⟩,⟨Z530,Z1446,(R (R Z2646 u119 119) u123 123),Z3954⟩,⟨Z721,(R Z1769 u36 36),Z2978,Z4027⟩,⟨Z966,(R (R Z2116 u109 109) u121 121),Z3560,Z4099⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1349,Z2335,Z3859⟩,⟨Z556,Z1510,(R u117 Z2732 117),(R Z3971 u109 109)⟩,⟨Z806,Z1852,(R (R Z3122 u123 123) u128 128),Z4044⟩,⟨(R u117 Z1053 117),(R u98 Z2158 98),Z3615,Z4116⟩⟩,⟨⟨(R u1 Z426 1),Z1398,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3920⟩,⟨Z614,Z1643,Z2795,Z3990⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),Z3337,(R (R Z4062 u93 93) u121 121)⟩,⟨(R u55 Z1142 55),(R Z2218 u111 111),Z3665,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4163,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1235,Z2256,Z3760⟩,⟨(R Z509 u66 66),Z1430,(R u55 Z2600 55),Z3941⟩,⟨(R (R Z670 u93 93) u109 109),(R u98 Z1731 98),Z2922,(R Z4015 u126 126)⟩,⟨Z926,(R u40 (R u8 Z2031 8) 40),Z3488,(R Z4083 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1316 82),Z2275,Z3817⟩,⟨Z541,(R (R Z1470 u31 31) u61 61),(R Z2670 u36 36),Z3959⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1780,(R (R Z3013 u121 121) u126 126),Z4032⟩,⟨(R u18 Z974 18),(R u34 Z2125 34),Z3574,Z4103⟩⟩,⟨⟨Z343,(R (R Z1367 u31 31) u59 59),Z2343,Z3864⟩,⟨Z560,Z1538,(R u117 Z2736 117),Z3975⟩,⟨Z813,Z1882,(R (R Z3199 u61 61) u64 64),(R Z4049 u126 126)⟩,⟨(R u18 Z1083 18),Z2170,Z3620,(R Z4121 u121 121)⟩⟩,⟨⟨(R u65 Z443 65),Z1402,(R (R Z2487 u104 104) u128 128),(R Z3924 u93 93)⟩,⟨Z618,(R Z1653 u95 95),(R u63 (R u55 Z2815 55) 63),Z3994⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1955 u104 104),Z3363,Z4066⟩,⟨Z1161,Z2223,Z3704,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4147 u121 121),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1181 u95 95) u119 119),Z2233,Z3724⟩,⟨(R u65 Z452 65),Z1412,(R u34 (R u18 Z2557 18) 34),Z3929⟩,⟨Z630,Z1659,Z2859,Z3999⟩,⟨(R u82 Z902 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3434,Z4071⟩⟩,⟨⟨(R u65 Z126 65),Z1259,Z2262,Z3767⟩,⟨Z519,Z1438,Z2623,Z3946⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 Z1739 98),Z2965,Z4020⟩,⟨Z951,Z2076,Z3505,Z4090⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1328 82),(R (R Z2300 u47 47) u61 61),Z3837⟩,⟨Z546,Z1502,Z2682,Z3964⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1794,(R (R Z3093 u59 59) u64 64),Z4037⟩,⟨(R u82 Z1009 82),(R u34 Z2137 34),Z3591,Z4108⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z1389 u95 95) u123 123),Z2370,Z3875⟩,⟨Z569,Z1606,Z2753,Z3982⟩,⟨(R Z824 u72 72),(R u34 Z1910 34),Z3319,(R Z4054 u93 93)⟩,⟨(R u82 Z1109 82),(R (R Z2195 u47 47) u59 59),Z3639,(R Z4126 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4151 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1215,Z2242,Z3737⟩,⟨Z471,Z1423,(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),Z2898,Z4006⟩,⟨(R u82 Z909 82),(R u40 Z2013 40),Z3456,(R Z4076 u121 121)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1286 u93 93) u121 121),Z2268,Z3793⟩,⟨Z525,Z1443,(R (R Z2642 u119 119) u123 123),Z3950⟩,⟨Z718,Z1746,Z2971,(R Z4024 u109 109)⟩,⟨Z962,(R (R Z2111 u109 109) u121 121),Z3539,Z4096⟩⟩,⟨⟨(R u65 Z238 65),Z1337,Z2331,Z3849⟩,⟨Z551,Z1507,Z2697,Z3968⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),Z4041⟩,⟨Z1025,(R u98 Z2152 98),Z3596,(R Z4113 u126 126)⟩⟩,⟨⟨(R u1 Z417 1),Z1394,(R u40 Z2446 40),Z3881⟩,⟨Z610,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u117 Z2782 117),(R Z3986 u93 93)⟩,⟨Z830,(R u34 Z1922 34),Z3328,(R Z4058 u93 93)⟩,⟨(R u82 Z1119 82),Z2205,Z3651,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4156,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1229 u72 72),Z2253,Z3756⟩,⟨Z491,Z1427,(R u55 Z2595 55),Z3938⟩,⟨Z645,(R u98 (R u65 Z1695 65) 98),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4012 u121 121)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u8 Z2021 8) 40),Z3463,Z4080⟩⟩,⟨⟨Z194,(R u18 Z1297 18),Z2272,Z3810⟩,⟨Z531,Z1452,Z2647,Z3955⟩,⟨Z722,Z1777,Z2989,Z4028⟩,⟨Z967,Z2117,Z3561,Z4100⟩⟩,⟨⟨Z340,(R (R Z1363 u31 31) u59 59),Z2337,Z3860⟩,⟨Z557,Z1513,(R u117 Z2733 117),Z3972⟩,⟨Z807,Z1867,(R Z3123 u128 128),Z4046⟩,⟨(R u117 Z1065 117),(R u98 Z2160 98),Z3616,Z4117⟩⟩,⟨⟨(R u65 Z434 65),Z1399,(R (R Z2484 u111 111) u128 128),Z3921⟩,⟨(R Z615 u68 68),Z1644,(R Z2805 u126 126),Z3991⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),Z3339,(R Z4063 u93 93)⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R (R Z2219 u111 111) u123 123),Z3670,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4164 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1236,Z2257,Z3762⟩,⟨(R Z510 u66 66),Z1432,(R u55 Z2601 55),Z3942⟩,⟨Z671,(R u98 Z1732 98),(R (R Z2933 u59 59) u61 61),(R Z4016 u126 126)⟩,⟨Z934,(R u40 (R Z2032 u36 36) 40),Z3489,(R Z4084 u109 109)⟩⟩,⟨⟨(R (R Z218 u6 6) u7 7),(R u82 Z1319 82),Z2283,Z3820⟩,⟨Z542,(R (R Z1471 u31 31) u61 61),Z2678,(R Z3960 u126 126)⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z1789,(R (R Z3016 u121 121) u126 126),(R Z4033 u126 126)⟩,⟨(R u82 Z997 82),(R u34 Z2126 34),Z3575,(R Z4104 u109 109)⟩⟩,⟨⟨Z344,Z1370,Z2345,Z3866⟩,⟨Z562,Z1540,(R u125 (R u117 Z2743 117) 125),Z3977⟩,⟨Z815,(R u117 Z1888 117),(R (R Z3200 u61 61) u64 64),(R Z4050 u93 93)⟩,⟨(R u18 Z1094 18),Z2174,Z3632,Z4122⟩⟩,⟨⟨(R u65 Z446 65),Z1403,Z2488,Z3925⟩,⟨Z621,(R (R Z1654 u95 95) u128 128),(R u63 (R u55 Z2823 55) 63),Z3995⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,Z3412,Z4067⟩,⟨Z1167,Z2224,Z3716,(R Z4140 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
