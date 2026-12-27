import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2577759 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8633859947400709554314) (lf 8929278099347788546210) (lf 119858981978166)) (node (lf 113810124955783) (lf 68723570860061) (lf 3293443) (lf 15705309280)) (node (lf 119307280507017) (lf 14832738507) (lf 3539297) (lf 119307280507017)) (node (lf 87971601760398) (lf 123709622509769) (lf 13087506460) (lf 87971601760398))) (node (node (lf 11208351879) (lf 102816485367955) (lf 129758144512170) (lf 15436562490)) (node (lf 10134659219) (lf 680003) (lf 3522847) (lf 16242262130)) (node (lf 50031738707987) (lf 114912858284177) (lf 3539321) (lf 50031738707987)) (node (lf 123705863954585) (lf 120960977617098) (lf 10603749406) (lf 123705863954585))) (node (node (lf 5033287691) (lf 1396146674501828646) (lf 139104664576213) (lf 1917123)) (node (lf 954862087519248530) (lf 1630279) (lf 3391803) (lf 954862087519248530)) (node (lf 120409073868947) (lf 7852433491) (lf 1687696) (lf 120409073868947)) (node (lf 1417379) (lf 139103322218715) (lf 1597603) (lf 1417379))) (node (node (lf 112710479126669) (lf 1531963) (lf 206716307144792) (lf 14362124374)) (node (lf 100615582834823) (lf 8560262142083443769480) (lf 3408215) (lf 100615582834823)) (node (lf 121506572181645) (lf 1540278906820018198) (lf 13087473688) (lf 121506572181645)) (node (lf 12416524455) (lf 53332555800609) (lf 1597614) (lf 12416524455)))) (node (node (node (lf 1597575) (lf 12684992653) (lf 1908965) (lf 15436529718)) (node (lf 114908697059469) (lf 139100906021045) (lf 3514795) (lf 1884261)) (node (lf 6789122479188201341064) (lf 14027432077) (lf 3285391) (lf 6789122479188201341064)) (node (lf 2214846493) (lf 136904298930389) (lf 123155772080156) (lf 2214846493))) (node (node (lf 7305658333200028598407) (lf 3825639445) (lf 1135037413930598604) (lf 138550948364346)) (node (lf 10403111059) (lf 1728707) (lf 3326245) (lf 138554706460786)) (node (lf 102815008792731) (lf 941365585509941392) (lf 3416479) (lf 102815008792731)) (node (lf 123705863938193) (lf 120410617757850) (lf 119857371365406) (lf 123705863938193))) (node (node (lf 11476770955) (lf 1515577) (lf 9150688575524852891828) (lf 16913031292)) (node (lf 47832447000599) (lf 127008023109831) (lf 3350935) (lf 47832447000599)) (node (lf 8043618171440365453450) (lf 16443416787) (lf 1876112) (lf 8043618171440365453450)) (node (lf 1876137) (lf 139103053766861) (lf 15033720928) (lf 1876137))) (node (node (lf 96216999387275) (lf 1414163272302936090) (lf 1121530463204868280) (lf 133055269191766)) (node (lf 118208171532435) (lf 129206509478091) (lf 3359067) (lf 118208171532435)) (node (lf 8117414157133615939724) (lf 14430134423) (lf 123155503644696) (lf 8117414157133615939724)) (node (lf 1400875) (lf 193520556769312) (lf 15033811040) (lf 1400875)))) (node (node (node (lf 1335443) (lf 11745444006) (lf 15504007335) (lf 138550679928886)) (node (lf 7674566190327676371080) (lf 139100905971869) (lf 3424537) (lf 16242221170)) (node (lf 7969822190145161560200) (lf 114912858267791) (lf 3506547) (lf 7969822190145161560200)) (node (lf 6509830175) (lf 136904298930329) (lf 133051376877596) (lf 6509830175))) (node (node (lf 92919001391241) (lf 12685058227) (lf 64329148424243) (lf 14362894422)) (node (lf 14161240211) (lf 1679555) (lf 3326251) (lf 14161240211)) (node (lf 102814874558603) (lf 118211795902611) (lf 10201727000) (lf 102814874558603)) (node (lf 417827) (lf 68725987057755) (lf 15704768542) (lf 417827))) (node (node (lf 13624270987) (lf 66524279136281) (lf 2039991) (lf 1876174)) (node (lf 47832447049751) (lf 8486466154191170060422) (lf 3506497) (lf 47832447049751)) (node (lf 85837127663781805736280076) (lf 14564368533) (lf 16644178040) (lf 85837127663781805736280076)) (node (lf 1026919682631073954) (lf 123709890928797) (lf 1917091) (lf 1026919682631073954))) (node (node (lf 113809185431687) (lf 103366643826858) (lf 1711436585662906428) (lf 15369715802)) (node (lf 7895918115861830975622) (lf 120410416439435) (lf 3539291) (lf 7895918115861830975622)) (node (lf 1288047087694594070) (lf 66526963769431) (lf 133051108442136) (lf 1288047087694594070)) (node (lf 129204361732267) (lf 123709823844512) (lf 16241770610) (lf 129204361732267)))) (node (node (node (lf 4764803079) (lf 96218677297294) (lf 1049465172316979368) (lf 117660227125306)) (node (lf 1204243) (lf 175925887434784) (lf 3359007) (lf 1917158)) (node (lf 50031738724379) (lf 113813011087502) (lf 3375481) (lf 50031738724379)) (node (lf 88521357631641) (lf 1558296054712582170) (lf 10940039198) (lf 88521357631641))) (node (node (lf 900812294652502150) (lf 12685058197) (lf 1666395090623021106) (lf 1876163)) (node (lf 99516071190675) (lf 1745101) (lf 3424567) (lf 99516071190675)) (node (lf 120407194820755) (lf 8929188018558074372242) (lf 1425552) (lf 120407194820755)) (node (lf 1466531) (lf 68725987057693) (lf 1425571) (lf 1466531))) (node (node (lf 7453250302387237781643) (lf 101717107875993) (lf 1892567) (lf 16644685944)) (node (lf 118207768879251) (lf 14564335817) (lf 3342661) (lf 118207768879251)) (node (lf 121506572230805) (lf 48934106587159) (lf 10939990040) (lf 121506572230805)) (node (lf 100617059360903) (lf 139103053717661) (lf 16912769148) (lf 100617059360903))) (node (node (lf 96217938911371) (lf 1548349) (lf 139104597278908) (lf 136354072559706)) (node (lf 84628054252200188107210772) (lf 8634004080183119200394) (lf 3408225) (lf 84628054252200188107210772)) (node (lf 720663361889681550) (lf 66526963769417) (lf 10940022812) (lf 720663361889681550)) (node (lf 129204361715851) (lf 1859683) (lf 12214362166) (lf 129204361715851))))) (node (node (node (node (lf 1138823) (lf 8633913990596238000266) (lf 827491) (lf 123157516910646)) (node (lf 113811198697607) (lf 8389107765) (lf 3326211) (lf 133055940280416)) (node (lf 119309428007063) (lf 15906480331) (lf 3162467) (lf 119309428007063)) (node (lf 87421510402190) (lf 136904298930391) (lf 13825703964) (lf 87421510402190))) (node (node (lf 13355835527) (lf 102816619585683) (lf 129207784521898) (lf 15704997946)) (node (lf 10403094675) (lf 811075) (lf 3178789) (lf 16644915320)) (node (lf 50031738707979) (lf 123709085573265) (lf 3187075) (lf 50031738707979)) (node (lf 123705863954577) (lf 120960977617050) (lf 13087522846) (lf 123705863954577))) (node (node (lf 2885902347) (lf 1396146674501828630) (lf 139104933028053) (lf 16241279043)) (node (lf 1237015) (lf 118211393167559) (lf 3440955) (lf 1237015)) (node (lf 120409073868939) (lf 5973385237) (lf 14362476630) (lf 120409073868939)) (node (lf 1482915) (lf 123709890977949) (lf 1687715) (lf 1482915))) (node (node (lf 918828891648401546) (lf 33539064487963) (lf 206716307144760) (lf 15369683030)) (node (lf 118207768879239) (lf 1663051) (lf 3424599) (lf 118207768879239)) (node (lf 6936696433977169445004) (lf 14564384967) (lf 13825671192) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 193520556802136) (lf 1687726) (lf 15637749927)))) (node (node (node (lf 1204363) (lf 15906349229) (lf 1941733) (lf 15704965174)) (node (lf 114908697059465) (lf 103916399599773) (lf 3547567) (lf 1884389)) (node (lf 7969714099905612644488) (lf 15906611405) (lf 3359091) (lf 7969714099905612644488)) (node (lf 53328528793629) (lf 123709622493337) (lf 15369207836) (lf 53328528793629))) (node (node (lf 84122371432583) (lf 4094074901) (lf 1067481769849749676) (lf 1687619)) (node (lf 12013723795) (lf 1859779) (lf 3162407) (lf 138555109113976)) (node (lf 120407194837147) (lf 1008921229187940496) (lf 3441021) (lf 120407194837147)) (node (lf 123705863905425) (lf 1810525) (lf 123155906297886) (lf 123705863905425))) (node (node (lf 13624254603) (lf 3825655861) (lf 2040051) (lf 14362984534)) (node (lf 30238650327059) (lf 118211393151111) (lf 3375425) (lf 30238650327059)) (node (lf 8043618172539877081226) (lf 14295916693) (lf 1884304) (lf 8043618172539877081226)) (node (lf 1482925) (lf 121510733389981) (lf 1884195) (lf 1482925))) (node (node (lf 113809185431691) (lf 1414162721943142426) (lf 2072701) (lf 136353804124246)) (node (lf 100615985488007) (lf 129207314784459) (lf 3391835) (lf 100615985488007)) (node (lf 8117414155484147122316) (lf 972895731106496662) (lf 15369175064) (lf 8117414155484147122316)) (node (lf 163830118498314) (lf 123709890961617) (lf 1876142) (lf 163830118498314)))) (node (node (node (lf 1597587) (lf 96218677297294) (lf 127008828350631) (lf 12482797626)) (node (lf 936836693155233932) (lf 139100905906333) (lf 3522841) (lf 16643981413)) (node (lf 1269787) (lf 114363102478534) (lf 3539315) (lf 1269787)) (node (lf 2214830105) (lf 9150562459341049888920) (lf 136349911810076) (lf 2214830105))) (node (node (lf 110511187435657) (lf 12685090997) (lf 1666395641519816786) (lf 14630469699)) (node (lf 7748434236364146507923) (lf 1679561) (lf 3309875) (lf 7748434236364146507923)) (node (lf 120407060603019) (lf 120410819158163) (lf 10470162460) (lf 120407060603019)) (node (lf 811043) (lf 53332555816989) (lf 133051511095326) (lf 811043))) (node (node (lf 11476885643) (lf 8120639541) (lf 1990887) (lf 1884366)) (node (lf 47832446984199) (lf 14027399367) (lf 3522881) (lf 47832446984199)) (node (lf 103914654638235) (lf 16443482325) (lf 16912613500) (lf 103914654638235)) (node (lf 1368103) (lf 139103322218701) (lf 16241680498) (lf 1368103))) (node (node (lf 96217938927759) (lf 103366643826842) (lf 208915598639164) (lf 15436824666)) (node (lf 7896026202252887867526) (lf 129206509461643) (lf 3277149) (lf 7896026202252887867526)) (node (lf 1288047087694594062) (lf 53332287348761) (lf 136349643374616) (lf 1288047087694594062)) (node (lf 129205167038635) (lf 123709823778976) (lf 16644423800) (lf 129205167038635)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 1117020815994978472) (lf 119859250413626)) (node (lf 5570207763) (lf 1597507) (lf 3408159) (lf 16242229362)) (node (lf 32437673615379) (lf 123709085573325) (lf 3408249) (lf 32437673615379)) (node (lf 88521357631633) (lf 1558295504352788506) (lf 11678236702) (lf 88521357631633))) (node (node (lf 1006739467) (lf 16443220149) (lf 2007157) (lf 1884227)) (node (lf 99516339658901) (lf 1876173) (lf 3506487) (lf 99516339658901)) (node (lf 102815008776331) (lf 8929206032956583854226) (lf 12214992950) (lf 102815008776331)) (node (lf 1859747) (lf 105181121531399715324264476) (lf 12214255651) (lf 1859747))) (node (node (lf 86321394720907) (lf 136901614280857) (lf 1892535) (lf 16913121404)) (node (lf 87421443301511) (lf 15638077641) (lf 3260747) (lf 87421443301511)) (node (lf 121506572230797) (lf 1540279456911474758) (lf 11678187544) (lf 121506572230797)) (node (lf 127005875364007) (lf 139103053652125) (lf 12215238710) (lf 127005875364007))) (node (node (lf 113810124955787) (lf 4094124085) (lf 139104060407996) (lf 138553095848026)) (node (lf 84628054252200188107210760) (lf 8634058123378647646346) (lf 3440993) (lf 84628054252200188107210760)) (node (lf 720663361889681550) (lf 66526963769369) (lf 11678220316) (lf 720663361889681550)) (node (lf 129205167022219) (lf 1594329250314862626) (lf 13087719478) (lf 129205167022219))))) (node (node (node (node (lf 1204359) (lf 12684992683) (lf 958565) (lf 12214640694)) (node (lf 113811198828687) (lf 8389107741) (lf 3350935) (lf 136354475212896)) (node (lf 119309428007061) (lf 14832771277) (lf 3309923) (lf 119309428007061)) (node (lf 1318945) (lf 123709622509721) (lf 117658213859356) (lf 1318945))) (node (node (lf 11208417415) (lf 133603213598867) (lf 139104127639757) (lf 133053390143546)) (node (lf 12013707411) (lf 1630403) (lf 3227941) (lf 16913350780)) (node (lf 87421711769747) (lf 123709085556881) (lf 3375485) (lf 87421711769747)) (node (lf 88521223381137) (lf 120960977551514) (lf 13825720350) (lf 88521223381137))) (node (node (lf 5033517067) (lf 1396146674501730326) (lf 139104664330421) (lf 16241942642)) (node (lf 30238650343447) (lf 127007486189767) (lf 3506491) (lf 30238650343447)) (node (lf 6862900449933387776138) (lf 14564368595) (lf 14630912090) (lf 6862900449933387776138)) (node (lf 1417385) (lf 139103053766869) (lf 14362001443) (lf 1417385))) (node (node (lf 1171471) (lf 1414163272303001642) (lf 1693419988130136120) (lf 15436791894)) (node (lf 118209782161559) (lf 1486229663507824650) (lf 3490135) (lf 118209782161559)) (node (lf 8117288054694580748428) (lf 14564384919) (lf 117657945423896) (lf 8117288054694580748428)) (node (lf 12416524425) (lf 1585320401323098144) (lf 14362722390) (lf 12416524425)))) (node (node (node (lf 1335435) (lf 15906218125) (lf 2007269) (lf 133053121708086)) (node (lf 114908697043081) (lf 139100906021037) (lf 3383707) (lf 1917029)) (node (lf 7969822190145161576596) (lf 14832738445) (lf 3391859) (lf 7969822190145161576596)) (node (lf 2214846489) (lf 136904298930377) (lf 15436316700) (lf 2214846489))) (node (node (lf 92918464454791) (lf 7852236853) (lf 1135037413527748780) (lf 1687747)) (node (lf 14161207443) (lf 11953940565911115726914) (lf 3244331) (lf 14161207443)) (node (lf 102814874558611) (lf 1728595) (lf 3539325) (lf 102814874558611)) (node (lf 319523) (lf 53332555817045) (lf 15369224222) (lf 319523))) (node (node (lf 10403045515) (lf 3825655833) (lf 2040039) (lf 14631419994)) (node (lf 30238650327047) (lf 127007486173319) (lf 3408193) (lf 30238650327047)) (node (lf 1286173) (lf 14832836821) (lf 1917072) (lf 1286173)) (node (lf 1876141) (lf 139103053766813) (lf 1884323) (lf 1876141))) (node (node (lf 87420906365063) (lf 103916399648939) (lf 208915598835804) (lf 138552827412566)) (node (lf 118208171532423) (lf 120410282221707) (lf 3440987) (lf 118208171532423)) (node (lf 8117414157133615890572) (lf 1777753) (lf 15436283928) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 123709823844560) (lf 1884334) (lf 102816082665643)))) (node (node (node (lf 873787397950750854) (lf 11745443982) (lf 15503777959) (lf 13087752250)) (node (lf 936836693155233928) (lf 851282596235411612) (lf 3490077) (lf 16644874360)) (node (lf 32437673631771) (lf 114363102478478) (lf 3178869) (lf 32437673631771)) (node (lf 6509830173) (lf 1558296054712647754) (lf 138548935098396) (lf 6509830173))) (node (node (lf 110512261243017) (lf 12416622741) (lf 1666395641519816754) (lf 14631329882)) (node (lf 10182981059645284720658) (lf 1745097) (lf 3359031) (lf 10182981059645284720658)) (node (lf 120409073885339) (lf 120410953375891) (lf 10604380190) (lf 120409073885339)) (node (lf 1368227) (lf 68725718605901) (lf 136350046027806) (lf 1368227))) (node (node (lf 13624369291) (lf 8120639513) (lf 1990871) (lf 1917134)) (node (lf 87421443301523) (lf 14564270279) (lf 3547567) (lf 87421443301523)) (node (lf 121506840682651) (lf 14832803989) (lf 85772107743256) (lf 121506840682651)) (node (lf 161630826807302) (lf 123709890863261) (lf 16643981347) (lf 161630826807302))) (node (node (lf 113810124972175) (lf 103366643761306) (lf 139104597410012) (lf 15705260122)) (node (lf 7896026205551422750854) (lf 129207314768011) (lf 3318163) (lf 7896026205551422750854)) (node (lf 1288047087694561294) (lf 66526426882073) (lf 138548666662936) (lf 1288047087694561294)) (node (lf 102816082649227) (lf 123709555343520) (lf 16912859260) (lf 102816082649227)))) (node (node (node (lf 9597689991) (lf 63225878470707) (lf 130307900137643) (lf 123157785346106)) (node (lf 1812127763) (lf 581699) (lf 3440927) (lf 16644882552)) (node (lf 32437673615371) (lf 114912858316945) (lf 3424633) (lf 32437673615371)) (node (lf 123705863954589) (lf 121510733439131) (lf 100066161770526) (lf 123705863954589))) (node (node (lf 1812062219) (lf 16443154581) (lf 68727597867123) (lf 1884355)) (node (lf 117108525703317) (lf 1876181) (lf 3522871) (lf 117108525703317)) (node (lf 120407194820747) (lf 8929206034056095482002) (lf 12483428410) (lf 120407194820747)) (node (lf 160535408967714) (lf 123709890978005) (lf 12215148598) (lf 160535408967714))) (node (node (lf 112710479093899) (lf 136901614182553) (lf 1761463) (lf 119861129461846)) (node (lf 100615985504407) (lf 14027399305) (lf 3342667) (lf 100615985504407)) (node (lf 121508719730843) (lf 1540279456911474710) (lf 100065759117336) (lf 121508719730843)) (node (lf 127005338427527) (lf 9298154428528259072156) (lf 12483674170) (lf 127005338427527))) (node (node (lf 113811198697611) (lf 4094124061) (lf 3162371) (lf 15369764960)) (node (lf 101715094462613) (lf 6241755211) (lf 3490145) (lf 101715094462613)) (node (lf 87971601793174) (lf 123709622509781) (lf 100066027552796) (lf 87971601793174)) (node (lf 6862972516324592599178) (lf 133606435250403) (lf 13825916982) (lf 6862972516324592599178))))) (node (node (node (node (lf 1335431) (lf 15906218155) (lf 1876195) (lf 15369420854)) (node (lf 7600770206283894702214) (lf 103916399665309) (lf 3449251) (lf 138553498501216)) (node (lf 119309428007049) (lf 15906513101) (lf 3342691) (lf 119309428007049)) (node (lf 18144022470681) (lf 119311441666201) (lf 119857237147676) (lf 18144022470681))) (node (node (lf 13355901063) (lf 8929043885775664726162) (lf 139104127639725) (lf 136351925076026)) (node (lf 14161191059) (lf 1663171) (lf 3260709) (lf 136355683172466)) (node (lf 87421711769739) (lf 123709085524113) (lf 3391869) (lf 87421711769739)) (node (lf 123705863938201) (lf 990912328639266970) (lf 117658348077086) (lf 123705863938201))) (node (node (lf 10403029131) (lf 1396146124410372118) (lf 9298276040563618513076) (lf 16644595832)) (node (lf 47830836387863) (lf 118210990497927) (lf 3522875) (lf 47830836387863)) (node (lf 8043492070650799079562) (lf 14832804051) (lf 15033565280) (lf 8043492070650799079562)) (node (lf 1482921) (lf 121510733455517) (lf 14362632278) (lf 1482921))) (node (node (lf 87420906365067) (lf 1414163272303001626) (lf 206716306915384) (lf 15705227350)) (node (lf 100615985488019) (lf 120410416455883) (lf 3539287) (lf 100615985488019)) (node (lf 8117414157133615939732) (lf 118211661586583) (lf 119856968712216) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 193520556802080) (lf 14631157850) (lf 15637881001)))) (node (node (node (lf 1597579) (lf 96218744414351) (lf 15504007367) (lf 136351656640566)) (node (lf 720655664502898824) (lf 139100906021021) (lf 3277077) (lf 1917157)) (node (lf 7969822190145161576584) (lf 114912858300559) (lf 3424627) (lf 7969822190145161576584)) (node (lf 53328528793625) (lf 123709622395033) (lf 15704752156) (lf 53328528793625))) (node (node (lf 110511187370119) (lf 12416622771) (lf 1990771) (lf 14362001475)) (node (lf 12013756563) (lf 1646787) (lf 3309867) (lf 12013756563)) (node (lf 120407060603027) (lf 63228026216531) (lf 3383707) (lf 120407060603027)) (node (lf 352291) (lf 53332555817037) (lf 15436333086) (lf 352291))) (node (node (lf 11476787339) (lf 8120639543) (lf 2040023) (lf 15034073184)) (node (lf 47830836371463) (lf 8486430125394151096454) (lf 3440961) (lf 47830836371463)) (node (lf 85837127663781805736280084) (lf 16443449557) (lf 16241524850) (lf 85837127663781805736280084)) (node (lf 1876149) (lf 139103322218709) (lf 1916963) (lf 1876149))) (node (node (lf 96216999387271) (lf 103916399583387) (lf 208915598835772) (lf 123159932829786)) (node (lf 118209782210711) (lf 129207314800843) (lf 3490139) (lf 118209782210711)) (node (lf 1302559) (lf 53332287348809) (lf 15704719384) (lf 1302559)) (node (lf 96218878664843) (lf 1013430876934635680) (lf 1917102) (lf 96218878664843)))) (node (node (node (lf 1006706695) (lf 11745411214) (lf 1044962122311188646) (lf 13825949754)) (node (lf 936836693155217544) (lf 1135011022429913260) (lf 3522845) (lf 16913309820)) (node (lf 50029859676187) (lf 114363102445710) (lf 3252619) (lf 50029859676187)) (node (lf 6509830169) (lf 1558296054712647706) (lf 10603487262) (lf 6509830169))) (node (node (lf 900812294115631238) (lf 16443187381) (lf 1666395641519685682) (lf 15033983072)) (node (lf 86321931657363) (lf 1876169) (lf 3408183) (lf 86321931657363)) (node (lf 102815008776339) (lf 8043744303020015894674) (lf 1335440) (lf 102815008776339)) (node (lf 1400995) (lf 68725718605853) (lf 138549069316126) (lf 1400995))) (node (node (lf 13624500363) (lf 101717107974297) (lf 1990839) (lf 16242032754)) (node (lf 100615582834835) (lf 13490512009) (lf 3178821) (lf 100615582834835)) (node (lf 86322065875085) (lf 1761367) (lf 86871619387416) (lf 86322065875085)) (node (lf 127005338443943) (lf 139103322218653) (lf 16644333688) (lf 127005338443943))) (node (node (lf 113811198713999) (lf 102816283967642) (lf 139104597409980) (lf 133055537627226)) (node (lf 48932092846101) (lf 8043708269824413548682) (lf 3375457) (lf 48932092846101)) (node (lf 88521357615247) (lf 66526963769429) (lf 86871887822876) (lf 88521357615247)) (node (lf 129205167055019) (lf 1013430876934635680) (lf 102266795671606) (lf 129205167055019)))) (node (node (node (lf 10134610055) (lf 92487031319405306755432466) (lf 129758144512202) (lf 15369453626)) (node (lf 3422773267) (lf 614467) (lf 3490079) (lf 16913318012)) (node (lf 50031738740763) (lf 123709085573321) (lf 3449251) (lf 50031738740763)) (node (lf 88521357598865) (lf 120410684874907) (lf 102265185058846) (lf 88521357598865))) (node (node (lf 2885804043) (lf 1499191) (lf 112434676543674628493180980) (lf 1916995)) (node (lf 954862087250813074) (lf 1026937276964864194) (lf 3359035) (lf 954862087250813074)) (node (lf 120409073901723) (lf 1744981) (lf 1597584) (lf 120409073901723)) (node (lf 1384611) (lf 123709890977997) (lf 1335363) (lf 1384611))) (node (node (lf 95118293082253) (lf 1116994424628740264) (lf 66528305946681) (lf 123159664394326)) (node (lf 118208171548823) (lf 14564270217) (lf 3359063) (lf 118208171548823)) (node (lf 121508719763613) (lf 1540279456911376406) (lf 102264782405656) (lf 121508719763613)) (node (lf 6715398561535624495238) (lf 1843297) (lf 1425475) (lf 6715398561535624495238))) (node (node (lf 96217938911367) (lf 8389107771) (lf 3187075) (lf 15436873824)) (node (lf 101715094462601) (lf 14027432139) (lf 3514795) (lf 101715094462601)) (node (lf 87971601793166) (lf 119311441764505) (lf 102265050841116) (lf 87971601793166)) (node (lf 8633913991695816810658) (lf 8929260084949279064226) (lf 117659958689846) (lf 8633913991695816810658))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17b4356c0770a95 0x1ac616c82be8d5f 0x1ace18c82d30629 0x132c24cc52f0931) (w 0x15b235bc1710d6b 0x47c0b846b986f6 0x1dc18e83148d77 0x134e24584d28d7b)) (q (w 0x1ae634e86b90cfd 0x133c28ec51f0a39 0x1b0608f861c8d7f 0x14e2361c387057d) (w 0x1882362c08300e2 0x13da363c673023e 0x95423246c98932 0x12fe29784be8d97))) (q (q (w 0x1ac2366c2ef0741 0x1b4618b86cf85fe 0x1b4e18e8321057d 0x862250c48b0941) (w 0x7dc2cf46d583ee 0x21410a46d78b36 0x1b6e06d81808db3 0x5ca36ec085042d)) (q (w 0x1b4418c46df823e 0x1b860c885468da3 0x15941d981990b09 0xf9c1b8837b0cba) (w 0x52371c18507d2 0xc5a372c1b9044a 0x68c0c046e78646 0x1bae12782408dd3)))) (q (q (q (w 0x163a376c4bf0995 0x1bbe2c3858305de 0xfc41f983450d9d 0xfd2378c3a50746) (w 0x14a427c46f3871e 0xa3c13944f98a4e 0x1bde06f81808deb 0x5fa37cc0df02f9)) (q (w 0x171c00a46fb810a 0x37c08546fd8c62 0x2142fe46ff870a 0x1c0e24685248e03) (w 0x134427ec4ff09f9 0x121e24384b889a3 0x133225cc6c907cd 0x13a2382c5270a52))) (q (q (w 0x1c1e27b84e98a5e 0x1302384c4890989 0x1c2e24d84c18a52 0x1492384c70909dd) (w 0xf34343470d89d2 0x176432480148e1f 0x172431b80148e23 0x123c28484a68b93)) (q (w 0xafa05ac0b5037a 0xf4c1e7848f863e 0xc4a253c3f107ea 0xefc24747138592) (w 0xf4c18d83f2891f 0x129c1c7838b057e 0xf4c1e782be8e2b 0x1b0e1bf86c28e2f))))) (q (q (q (q (w 0x18d433887150c99 0x1bfe0d086fe8e33 0x51238dc31b057d 0xe8238ec00f0026) (w 0x12d238fc2a70552 0x1afc23244b58a5e 0x1c8625a84ca8d7f 0x11d2391c4890975)) (q (w 0x138a392c40b081a 0x1c9e24e84e38a3e 0x14bc26f472986be 0x1272395c51909bf) (w 0x16f400a472d890e 0x93c33545bd8bf6 0xf2415f472f8bfe 0x17fc1b8860e8793))) (q (q (w 0x137c27b47318c06 0x149e29485268e67 0x1a12244c489093d 0x60a24fc603049e) (w 0x1ec0bf4735810a 0x198c2e381d08e6f 0x135e26b82ac8b8f 0x176634b85d903a1)) (q (w 0x12160de84850951 0x5fa254c0ad0745 0x3540be473980f2 0x84239ec1370e77) (w 0x1e40c1473f83ee 0x99c26084b68e83 0x4e40be4743848e 0x1d1e0ed82168e8b)))) (q (q (q (w 0x13843a4c52909d5 0xfca3a6c3970e97 0x21418d83150602 0x1d4615282d08e9f) (w 0xc4c1538301057d 0x1ca40ba475387e6 0x1d4a394c59b0bca 0xbc41d047558636)) (q (w 0x1d660ed82188eaf 0x1a6c3adc32f0ce5 0x9fc13e85948ebb 0x188413e858c8ebf) (w 0x164413e86248ec3 0x15ec14285f48ec7 0x16e42f080148ecb 0xd540ac80c08b73))) (q (q (w 0x170c00a47678146 0x7d410a45c38c5a 0x17ca3b5c07d0ed3 0x19ba3b6c5e506e2) (w 0x1dbe2c48687076e 0x1dc620583070859 0x143a3b9c2cd062d 0x1dd6261850f8a3e)) (q (w 0x126024804f011d 0x132c297c52f0a15 0x7140e5825e8eef 0xa94154836a8ef3) (w 0x11c438282988ef7 0x12da3bec2850e0b 0x9c23bfc50d0a52 0x1c0c28547818436)))))) (q (q (q (q (q (w 0x79e0f382e08e07 0xb8622c84550d35 0x1e0e33284530cd1 0x8cc139478585c2) (w 0x1bb41334787845e 0x1e2e21e85b48f13 0x10d2286c5290a19 0x1992246c48d0a16)) (q (w 0x16da285c44d089e 0x11f4000478b8f16 0xb4c3a8447d88fe 0x4e4254818288ff) (w 0x1e3621e84368953 0xc523c7c1390b91 0x15ca23fc31908fe 0x176a3c8c24d049e))) (q (q (w 0x122c2634793849e 0x131e21e84708917 0xffa3cac24f0cb1 0x14923cbc1bb080e) (w 0x1542114799897e 0xbbc18c479b80a6 0x13c02884228f3b 0x74c0f482188f3f)) (q (w 0x1e8e0fb82148f43 0x1e9621d827908f1 0x1e9e30184510d09 0x10e23d4c24f0c8d) (w 0xf141e447ab843a 0xdaa3d6c3a10793 0x1ebe00986c301b2 0x85a102c2050429)))) (q (q (q (w 0x87413347b1804a 0x1ed61a9847a8f67 0x1ede15382a90751 0x1ee604280750a71) (w 0x123a3ddc43d0cb5 0x2142dc448f877a 0x20436d47bd8102 0x1b6e16483188103)) (q (w 0xafa3dfc3bf057d 0x21418a47c1869a 0xdf41c082be8f87 0x1f1e0ce83f28f8b) (w 0x1efa3e4c38d057d 0xdd423247cb877a 0x1f3e0fc82188f9b 0xc6238dc31f0e35))) (q (q (w 0x156400a47d1810a 0x6fc00a45598ac2 0x1f4e033817e837f 0x1f561fa830507e1) (w 0x1f5e15982b90726 0x1f661f982d907e1 0x14e23edc34f08e9 0x68439e47dd8346)) (q (w 0x1f7e17783128e7b 0x17d23f0c3c108f1 0x31c0b847e388f2 0x1f9e20987968fcb) (w 0xffa294c5290935 0xbe21ffc45508b2 0xbe61d183a100aa 0xa623f4c2850531))))) (q (q (q (q (w 0x6a419446bf8d7e 0xae415a83ed07e2 0x13ae29484ea8fd7 0x14a61c7838b057d) (w 0xfa23e4c3890f91 0x4540b846c98d92 0x24c00e80388fdb 0x13418a4039812e)) (q (w 0x1c1c1f247ef80aa 0x132426e4707872e 0x1fc600082e50906 0xba43f9c425083d) (w 0x1fde0cf81808feb 0x5e23fcc12b02fd 0x13923fdc067033e 0x6ac29c47238e46))) (q (q (w 0x1cb639682428ffb 0x1c9c0ba47ff82e2 0x5c2401c35d1003 0x16c02c46c98d92) (w 0x17d4147857a900b 0xec43f183b10766 0x6442cd47e38756 0xab626c82ac900f)) (q (w 0x14e226cc06b0a71 0x13fc27248098646 0x12f626a84bc89cb 0x8e18a80230625) (w 0x166a405c28104cd 0x8c168480d80ea 0x1d440342d18626 0x3440b8480f8a72)))) (q (q (q (w 0x1ff63fe83929023 0x17b2404c8090bc5 0xefc1d0481388a6 0x6a429c481585d6) (w 0x206608f8398902f 0xea2277c4ff09dd 0x344121481b8286 0xfcc1a683f4903b)) (q (w 0x20861de86cc903f 0x1f92411c79908e1 0xaac3cb4825830e 0x1f9e15287e68f2f) (w 0xcda0efc1b503bd 0x103422443378552 0x10060dd84008893 0xcea113c1b9044d))) (q (q (w 0x6dc0fe433b8552 0x7fe0db81fe83fb 0x802101c1b70405 0xa9c17b4201836e) (w 0xce6154833885ef 0xb3a19ec2a90679 0x103422342cf854a 0xbee15382fa888f)) (q (w 0x194a215c40b0855 0xa9c36748278d5e 0x106620484188d9f 0x10b2204c4090835) (w 0x102c214441b8816 0x10b603d87bc8853 0x7aa1ffc1bb07fd 0x101421f41eb835e))))))) (q (q (q (q (q (q (w 0xb9614f82e4880b 0x75210fc1b1043d 0x6cc1fd41ad835a 0x75603c87ce8367) (w 0x1fc21fdc3d10fd5 0xacc3aa443f853e 0x120624080008eab 0x6f2000c4830001)) (q (w 0x12940de44838946 0x124628f8490837b 0x124a24ac4ff0929 0x135424b449389aa) (w 0x128e2918502892f 0x6f2252c5230955 0x142426d41bd8a2e 0x120627a84808957))) (q (q (w 0x2258c4c90961 0x6d400a40018992 0x70e0e18014836b 0x520ddc1bb0029) (w 0x6e400a41b7836e 0x7060e080148373 0x52264c5bf0029 0x173400a44d58b32)) (q (w 0x13d62e9801489b7 0x5227fc5790029 0x174400a45038bae 0x5629b80148a13) (w 0x742003c00703a1 0x440e8400d801a 0x7462e081d08023 0x6ce20182a30365)))) (q (q (q (w 0xffa200c4070801 0xaac0dd43ff8556 0xa6e14d84c88377 0x13520e8c63903a1) (w 0x18f426d44038b46 0x135632284f48993 0x140a26dc58109fd 0x190428444f58c8e)) (q (w 0x5629f801489ff 0xc4a281c2bb0ea9 0x46440545098582 0x3400381b88a2f) (w 0x148e3ee859a8a3f 0x1fa229bc27d0531 0x1204259457984aa 0x1194395835c8967))) (q (q (w 0x16fe17382d08b33 0xc5c189805105f5 0x1736105842a8b83 0x464239870d0731) (w 0xa622e8c281076e 0x2fa2e9c27f04aa 0x5940b480a10472 0x6a41f945d782fa)) (q (w 0x802320c3d5064a 0x140a44201809e 0x1ef608b87e48eab 0xd723e7c70d072d) (w 0xdd406383970e96 0x147423147e9865e 0x1e4c3b284710a56 0x10f41e883ab08b6))))) (q (q (q (q (w 0x17d440985f10be6 0x17842f582bf079e 0x3242cc47eb8bda 0x1fc622685ec8b33) (w 0x1f3c23847eb8fd6 0xe5a3e7c2810232 0x11c428b880b8862 0x156c08b87e89053)) (q (w 0x14e40d181ab0b36 0x20ae103841a8fd3 0x156a416c41f0846 0x14b40d584d30af2) (w 0xedc14284710a72 0xd72296c185087a 0x11642f645798192 0xfb2418c5e5105f))) (q (q (w 0x6d2419c7eb1012 0x9442cc40218042 0x20d622d85da8b33 0x17ac15f8809103d) (w 0x32441a48098bc2 0x137c41ac35d0bda 0x11e413c82990996 0x15ec29685f504aa)) (q (w 0xcbc4048185102e 0xe2c1a785e50ab6 0xafc419836d06fa 0x17cc3f585e10bd6) (w 0x1192404c8130be2 0x134c28c82990f4a 0x60240bc4e709be 0x8c2dc483780da)))) (q (q (q (w 0x17ba3f7c39f0fde 0x20cc1a285e30d9a 0x17ac15f88090bce 0x1bda3f5c7eb0bc2) (w 0xedc3e748098342 0x20e6293846e8f9f 0xafc3f583891065 0x20b23f5c5e10bd6)) (q (w 0x464414482d85de 0xedc1cb4829876e 0x8ec2244833822e 0xafa11dc47508f6) (w 0x166a1edc3d907b6 0x1f6a41dc1910302 0x20f611d87db869a 0x16e241fc1b30869))) (q (q (w 0x5f4028806d015a 0x21060bf83a3074a 0xf92421c4f907c9 0xe92268c29909a2) (w 0x16e2422c14305ea 0x8c4113484781aa 0x212e13b82751093 0x21361d280b10671)) (q (w 0xae41df82eb102a 0x107c0f9841a902b 0x28406041f38846 0xafa427c10f0222) (w 0x20aa428c3cb078e 0x20ae20f84230616 0x6f60de84ad03d5 0x12b6095819b1081)))))) (q (q (q (q (q (w 0x1ac2420c21d0bb9 0xe82358c34d060a 0x9fc14c484d909a 0x215609783a290a7) (w 0x89a175c2eb0fe5 0x1fce1388275015e 0x1faa42bc031021d 0xe5242cc2b50572)) (q (w 0xc1415f485b89d2 0x21761418484860b 0x17b2284c2e30a11 0x217e17487138e26) (w 0x5fa414c2811051 0xe52430c0750336 0x137c274835b0a12 0x20ac15c884c8a13))) (q (q (w 0xd143664863905a 0x219e173884c90cb 0x16e2434c20703f9 0x1b322dcc07100d6) (w 0x15e21a4c3530692 0x2ac139435386e6 0x218e17788628af3 0x1182435c8510749)) (q (w 0x109411d486d887a 0xd344324425857e 0x21be162831290cb 0xf8c27d851d10d9) (w 0xe9405887ee90e3 0x90a3f7c2ef0d9a 0x3440ba48738862 0x116c3c985f290eb)))) (q (q (q (w 0x17cc27d851d08ce 0x17a43f8882f0eda 0x49c42348778bda 0x166c0c0817f0102) (w 0x6540c8880f0af6 0xf940c281970ab6 0x20bc3b685e310ee 0x1f02423c5e90fe2)) (q (w 0x30c41d48778602 0x1540bf483b830a 0x34435d48798632 0x896112827690f7) (w 0xe8a43ec2cd0631 0xbbc2f7487f8666 0x119c22d87929103 0x13ec28e844d0be6))) (q (q (w 0x1442441c5e907d2 0x220c2f6488589ca 0x220c3f8876c9107 0x1db62f4883106ae) (w 0x1732418c307057d 0x11d623c8475060e 0xd722e6c2b90855 0x179441d8883865e)) (q (w 0x1f8c420488788b2 0x119441d843b0486 0x176c25e85190f26 0x116c27384df0be6) (w 0x211c1f08887089a 0x178c40785e90eda 0x5ea3c9c5e90eda 0x1e4c2f847e3824a))))) (q (q (q (q (w 0xcbc1ad47938bce 0x204c3c985ec901f 0x1e4c25688068f27 0x17a43b688470756) (w 0x17a43b681950af6 0x204c2f844ad8a72 0x1d241ca832f0bd3 0x166c06381750936)) (q (w 0xb8c2cd818d0bca 0xc5c189806500ea 0xf0c16a855b0bce 0x1fac29487c50756) (w 0x1c6c1fa864107e6 0x17842f585e310b2 0x1afa3b6c4ad0352 0xb242f646bf887a))) (q (q (w 0x201e17485ee8f27 0xc5418b82d50fd6 0x178c25688590e36 0x200a41dc5e10bd6) (w 0x17ba401c0c7065e 0x200c2f287c510be 0x178c25688590e36 0x17a41b685e10bd6)) (q (w 0x156c2f3883b00ca 0x31c16087289077 0xe0c17385e50626 0xdb42f585e10f92) (w 0x39c0be47298b36 0xe543a583609083 0x201e4038314908f 0x178a3b6c76d0a71)))) (q (q (q (w 0x11343eb47938f26 0x17742cd842d0e7a 0x122c3a488291066 0x203c29284e709c2) (w 0x1794168832f0a12 0xc0416083150f26 0xdb41ee82b30a06 0x216438d83f507e6)) (q (w 0x17842f585e3095a 0x15ec2fa85e7076e 0x20ec40645038eda 0x1f241c88539100e) (w 0x1d94238843d0be6 0x179419785090a4a 0x216438d836d105e 0x17842f585e3095a))) (q (q (w 0x15ec2fa85e7076e 0x142628181850eda 0x1db41ee83010e25 0x216438d850907da) (w 0x178c25685e10bd6 0x177638482688b37 0xb44296844d0be5 0xfb41ee83010566)) (q (w 0x17ac42c871b0a12 0x179c28185e30bc2 0x12b42cd857b0bea 0x220418942d18eda) (w 0x140e3f582d50603 0x12b442c871b077e 0xb442f085eb0bc6 0x1943ee87288a13)))))))) (q (q (q (q (q (q (q (w 0xe44173855b062a 0x12b442c871b0f92 0x6142f085eb0bc6 0x216415987fc8a5b) (w 0xfcc2968503095a 0x12b442c871b0a12 0x20bc2f085eb0bc6 0xb0c180450385a2)) (q (w 0x17ac2f188590e36 0x12b41df87eb0bc2 0x1e5c43185ee8a13 0x1c6c1f68509085e) (w 0x178c2f085eb10b2 0x14261688503095a 0x1fac28482c50601 0x1c6c28183ed077e))) (q (q (w 0x178c2f085eb10b2 0xb462f484ad05a2 0x194180c8030a45 0x6142f2855b100e) (w 0x1c6c168871707e6 0x178c2f085eb10b2 0x1f241c18391095a 0x12b42f085eb071a)) (q (w 0x1c5c212450386da 0xfcc0c28300884b 0x17941c7855b06da 0xb5418b80650702) (w 0x178c25688590e36 0x20d2180c5e10bd6 0xeac1ca84ed09c6 0xc4c19782e30602)))) (q (q (q (w 0xe3c16a85e50ab6 0x216438d84250702 0xb442f085eb0bc6 0x17c4281836d095a) (w 0x140e16a85c08603 0xc062f383010bdd 0x17cc41787e90bc9 0xeac1fa85e70fe2)) (q (w 0xfb41eb857b0be2 0x17ac42c871b0602 0xb4425685e30bc2 0x1fbc2f743019026) (w 0x1c6c16883010782 0x12b42f085eb10b2 0xe3438b42d18bc6 0x1f22180c3f507e6))) (q (q (w 0x4641cb438d8636 0x6240bf859c895b 0x1cc2ed4509830a 0x14b616486088a47) (w 0xd0c114809b0169 0xa640a7839701ee 0x13dc269849709d2 0x16f204dc27d0a02)) (q (w 0x95430740b5824a 0x53e0fb827681ef 0x14ea05ac1270169 0xd0e30182298346) (w 0x134224bc1fb04ed 0x2268c37b04aa 0xa62000c11b023a 0xafa08dc2530506))))) (q (q (q (q (w 0x1af208ec3d507a2 0x8c413b425385d2 0x342de428384ea 0x14ea2cdc6070022) (w 0x17ec36885e380ee 0x176c2fe82b50c0e 0xecc38345e785aa 0x166e003859a8bd3)) (q (w 0x18443ed841d0429 0x17ae43286010762 0x17f42ed85e3062d 0x17be03b85da8bc7) (w 0xe9a2f9c06f042d 0x7dc13a43a7825e 0x13dc197885a8beb 0x17ac22c83e30bfe))) (q (q (w 0x219430082e306da 0x14ea2f5c4530c1a 0x1af62fe85e30646 0x17f418785eb0bb5) (w 0xc642f7832a861f 0x17f42f185e7061e 0x182415c86bd0c06 0xafc18e853a861f)) (q (w 0x178c2f386070bf6 0xc3e305830f0bfa 0x86218ec07d0631 0x7e4211830f0826) (w 0xcae03e86090c16 0x176c19582f30c15 0xf8e1d883e28657 0x183c2ae843d0d95)))) (q (q (q (w 0x180c1c6838b0827 0xdb430385fb07c6 0x15721f1c51909ee 0xe2c0c2860f0ba6) (w 0xe261a683f30712 0x47c2ce88610a75 0x180c1d883970226 0x134c19783e30712)) (q (w 0x122c414857d09be 0x13843a4852709ce 0xc3c160836d101e 0xf8e207841e8713) (w 0x1d322e9c2530a75 0x176a2f1c80f065e 0xb8c1f145d38ba6 0x104a1f1c3b1072a))) (q (q (w 0xf8c30187c90a52 0x14642708749065e 0x2194300880f09be 0x184418782c106da) (w 0x179c2e982bf0fb6 0x183430485fb0c0e 0x33c020843e87c7 0x5c40b98099076a)) (q (w 0x6142de85e30736 0x5ac0b682cd0226 0x106c106820b0c12 0x16ec23588330afa) (w 0xcbc1a8834d0656 0x13843a484e70942 0xafc4328601101e 0x17ec30385e70ba6)))))) (q (q (q (q (q (w 0xc3c160860d06da 0xeea0b5c5ff07c6 0x33c27986bb0322 0x114172843f0956) (w 0x178c1cd826905fa 0x53414785f7023e 0x122c250832f0b76 0x203c270874909ce)) (q (w 0x1572067c2790c22 0xecc3018529104a 0x33c2be81170bc6 0x182416685bd0132) (w 0x12840b5861108f2 0xdb42ff880f09ce 0xcfc195830f0582 0x2194300834f069a))) (q (q (w 0x181c2f385d3057e 0xc3c296860d0bf6 0x33e1b1830e8133 0x15f40ce86e30c05) (w 0x9a4089811902fe 0xe24308847904f2 0x8640f481f70bee 0x214226860f082a)) (q (w 0x139c245834f069a 0x17fc40784df09ee 0x180404c859d019e 0x179c2e982bf10ca) (w 0x18341b685fb0c0e 0x176c304830f0582 0x33e22986088133 0x10bc3f340998132)))) (q (q (q (w 0x5ae1a687be829b 0x8361d280b10741 0x2662fe80990c15 0x60a187c085062d) (w 0xbfc17d432b8e02 0xd6a17fc30f0632 0xbda187c39b0e96 0xcfe21184210606)) (q (w 0xfca1adc6070b35 0x1dc10b43638646 0xed60eb82108713 0xeee13a80af04e1) (w 0x5940b3820900c5 0xf8e16282be80c7 0x6e2209c21d0869 0xc12055c0ab003e))) (q (q (w 0xb4c1d483a5068e 0x10560298214860b 0x212a21fc0e90e89 0x7e410a44ab83ea) (w 0x14b60ec821689e7 0x166e0db81b50431 0x16ee15282a70fa1 0x1e3a2e9c07b10f1)) (q (w 0x21a420f45e3827a 0x3a40be45e78846 0x159407485588bd7 0xc6418283148bdf) (w 0x1af609e817e860b 0x90221bc21d086d 0xd1c1d246cb843a 0x3ca368c81b0672))))) (q (q (q (q (w 0xce2371c0030016 0x28c0be4339868e 0x1c4e16287168e03 0x108a394c2d50ea1) (w 0xd72181c4210606 0x77410b474581a2 0x3400384d48e9b 0x1fc0c047658d22)) (q (w 0x4e439d476d81b6 0x6dc0da82108f1f 0x1e4e0e8800d000e 0x854108804d0041) (w 0x1efe09d82748043 0x1e4a3eec3bb0041 0x1f7413a47938022 0xe741a3833a8fbb))) (q (q (w 0x1c00684028fcf 0x1fa62d680110b5a 0x1fae06a81370305 0x1fbe03c807f0385) (w 0x20da3f8c23304e1 0xa343f947fd833e 0xd1e1a383369007 0x42a3dac7b50891)) (q (w 0xc2c215402f805e 0x10aa185c47908ee 0x109c2104807840e 0x1cc00a442783e2) (w 0x1fc2406c07f00f2 0x1ed4223422f845e 0xec41d98594888f 0x17ae09285ea8f6b)))) (q (q (q (w 0x1ed42c383b90cf5 0x1eee3dd86568fe3 0x4ec0bf804f04e9 0xfc43ea83dc809f) (w 0x5fc055827287bb 0x7dc19f404f809e 0xcfe0fb84228157 0xafa3b7c7f10edd)) (q (w 0x1ec23eac325064e 0x4cc1d247b1803e 0x42a409c2f50fe3 0x4d41d1481b8066) (w 0x16661ba8598904b 0xc52414c2ef0629 0x1572417c32300ee 0x102241ac60f06ea))) (q (q (w 0xdd42b4483b85b6 0xdcc342485986e2 0x159242cc8590ae6 0x2164335865f06f6) (w 0x216616e803686f7 0x10e242dc4530b65 0x217e1978883110a 0x1da20f1c1e3042d)) (q (w 0x16ec2e1486980f2 0x12c426e4879836a 0x137637085348963 0xfd2370c3c30de1) (w 0x2ec08846f18f8a 0x5ae1c0816a9103 0x221e06a80db0b79 0xffa200c2ab0801))))))) (q (q (q (q (q (q (w 0x2c43f343ff880e 0x16e603b85b88fcf 0x221a43bc2a710ed 0x4428f488781ba) (w 0x1ff606d87fc8a3f 0xbe20c3c1870f79 0xacc2df42f98e3e 0x108402b82f68b7f)) (q (w 0x74428f42f7883e 0x12ae00584aa8a3f 0xbfa268c19709a1 0x46404d42ff810a) (w 0x1ef6177882e8137 0x602444c3c10419 0xc3aa488b804a 0x223617783048eab))) (q (q (w 0x11fa447c1251081 0xb8c187489180ae 0x5f2187c3150582 0x15c0fe489381ba) (w 0x166a0fec421083e 0x1ba244ac0e701d6 0x1f420146e980e6 0xa0426348978106)) (q (w 0x1084181841a9133 0x106e008859a8607 0x1c006801109e9 0xbcc23f489b8d2a) (w 0x220c32f489d8006 0x10f4336489f8cde 0x1c3423848a18cd2 0xf543e2470d9066)))) (q (q (q (w 0x1a4421e86969067 0x10f43b246978d2a 0x3400884f50e22 0x6d234bc697000e) (w 0xedc33b47118022 0x1540a347658b22 0x21f2451c3bb04ea 0x7dc3ee487d8106)) (q (w 0xa9c15881f2914b 0x111c23b41f38556 0x229e1ba8882888f 0xc2c22385cd0891) (w 0x173638184c6888f 0x90a381c1410041 0x3b42f748a9843a 0x1c27f45ef86ae))) (q (q (w 0x22ae3478011001a 0x6da456c1ed0775 0x161a457c011000e 0x842458c11f022a) (w 0x1592459c1d303d2 0x172245ac0d1018a 0x22de0068011000e 0x3400880070029)) (q (w 0x46408f85769173 0x157406385fe9177 0x63c2a348bd916a 0x22de33e88b6917f) (w 0x3400880070991 0x10c0f548c18d16 0x10da461c26504ce 0x22c01b4437865e))))) (q (q (q (q (w 0x6342d7403785ba 0xedc386408b8ada 0x684379470d850a 0x17762ee83988de7) (w 0x23160bf81270df9 0x230a027c04f02f9 0x1bf2461c4bf043a 0x49439d48c7825a)) (q (w 0x232603b85428e77 0x104e33488a10825 0x5fa465c0710ee5 0x12940d648cd80e6) (w 0x12960348768835b 0x7e43b4c07d0429 0x2346177820c919f 0x85a464c8c90c95))) (q (q (w 0x49c3e948d38106 0x8e17780228fa7 0x1e1246ac07f0df9 0x428348d7885e) (w 0x99c209801b0366 0x12fc29786eb1152 0x11ac2e2862f096a 0x6334821d04fe)) (q (w 0x2284000852508dd 0x9fc235866b0e5e 0x12bc46140018bfe 0xfd2021c0430902) (w 0x113400044138646 0x62d388d70cca 0xfd41f883d10fa9 0x22863208529095f)))) (q (q (q (w 0x1cba461c5430b0a 0x430c48d9889a 0x624461865e8003 0x18c433181850322) (w 0x1992461c18d0aca 0x44c39a48db88a6 0x22a413380c311bb 0x237e10e84b5097e)) (q (w 0x85c3d880a910f1 0xa640c2818102fe 0x21413f88df0996 0x27400d804291c3) (w 0x22a4365826704ca 0xa6426584b5097e 0x18bc46c801b843a 0x10e13f85ff0b8a))) (q (q (w 0x5fc0ea84110f35 0x19a4325808511c2 0x199402188d9030a 0x17fc33388db0cd2) (w 0x27603985428087 0x85401280530df9 0x236e0bf80a9042e 0x27604e88e18302)) (q (w 0x18623f1c0d50fc5 0x85a000c0010086 0xc6c2df404380ca 0xae41df88668b7f) (w 0x74c0618742877f 0xc6e18d85288e87 0x219e14882930b8d 0xfb2471c1d70cc9)))))) (q (q (q (q (q (w 0x236433248e58e36 0x1714317801b11b3 0x85a00dc6690bfe 0x11e443388e31192) (w 0x6e00d86189193 0x141c28c81b30919 0x19ac397848508c6 0x199422685c50cc2)) (q (w 0x18642ff8669043a 0x433684790876 0x186400d827b04f2 0x118e25181b28037) (w 0x6a21ac4350906 0x10ec21a401b91ae 0x186410e8782886b 0x774109448d8bfe))) (q (q (w 0x131427e83e68947 0x197432f811f04ce 0xeac2d383cd07ae 0x1cbe08a878889fb) (w 0x32c066803b08f9 0x120c08a87ed02e6 0x131424a848902a2 0x18bc14c824b04ce)) (q (w 0xeac2ff85c50cc2 0x13f42c2872f022a 0x1c2440c403b8b4e 0x11f401f804104d6) (w 0x5c40b980cb019a 0x19843178483023e 0x13dc1f340418b8a 0x197c25c80408197)))) (q (q (q (w 0x16141e683d70cba 0x17fc01d827d04f6 0x123400d83ab0b4e 0x230c000866d0c32) (w 0x237c325403b8b4e 0x59a020c2990996 0x238c37e8867016e 0x854108807f00f2)) (q (w 0x99c132811303d2 0x10d446440cd8332 0x92c06684c30a1e 0x19b42e286610082) (w 0x1864000803b091a 0x3362ff88d70cd2 0x93446b80410cd1 0x17fc30c80cd0aca))) (q (q (w 0x1db446240418076 0x6142a180730fc6 0x1ba2066c03b0082 0x15940cb865f11b6) (w 0x150c0398185019a 0x150a020c03b0082 0x27401d80cd8336 0x49446a41518076)) (q (w 0x59a125c17d0302 0x1bf412581250142 0x334470807f00f2 0x10602082790076) (w 0xfc41f9838b0fa9 0x150c2b2865f0143 0x6c0c28193032a 0x1042c286310cc6))))) (q (q (q (q (w 0x1bcc37181488037 0x1ba4193817f0152 0x198c38b83c10346 0x6c000866d0c62) (w 0x2382000c03b00e6 0x192c2a18085033e 0x142c33584d10aca 0x42a140418cbe)) (q (w 0xeac020803a8003 0x5442c2827d0036 0x60a880010c32 0xf5438d87c907e9) (w 0xf543e4401b87a2 0x179201dc3f307ea 0x110423c40018002 0x33645e85a68083))) (q (q (w 0x85a0a8c71707e1 0x20e4266424b80e6 0x14c18242658532 0x199221ac4230f3e) (w 0x1f52220c00108b6 0x1f241f843fb87f6 0x2860d580a088fb 0x179212bc2571101)) (q (w 0x61446185a7013a 0x120e0808090813b 0xa62246c2dd0215 0x93c2be4495849e) (w 0x87e259821e8987 0xa7614e82a106c1 0x27e0d8809f043d 0x20420d8c0830e99)))) (q (q (q (w 0x11c210fc0d10e5a 0x20c10c44b38762 0x1e4407b855c89a3 0x22f4064855681ef) (w 0x3445744fd86ae 0x340a3450b83a2 0x93c29d45438022 0x1340a345658aa2)) (q (w 0x142c2a18276828f 0x197406886008a87 0x197e09888c68b8b 0x150a330c05f02d1) (w 0x1840b245438a3e 0xa4e14986608cc7 0xf1e1e380bd02c9 0x2ee05d829102cd))) (q (q (w 0x24212cc25910ad 0x654299429180b6 0x35e06b84028cc3 0xd361a683550215) (w 0x5e606d806d02f1 0x19ae14582870fd1 0x164a396c6b102c9 0x1e542fe44c38986)) (q (w 0x1d3605e81108e5f 0x34003801109b5 0x1e5609387fa8f13 0x10e23cfc1950b05) (w 0x5923f1c21d065e 0x9123f4c2970412 0x12023fdc1d30186 0x1062090c1210246))))))))) (q (q (q (q (q (q (q (q (w 0x62c3f64123838e 0x7f620581fc8317 0x10660c881970aad 0x14c2240c5491171) (w 0x15b20c7c535031e 0x1c9c35d481986e6 0x1c38848579106 0x108a388c00d03a2)) (q (w 0x162c3c44867836e 0x1cde09387368f13 0xda35ec0670d79 0x21444b401d803a) (w 0x17be06f85ee806f 0x1f4a27ec23f09f9 0xac42df47d38336 0x16fe0d288a08563))) (q (q (w 0x142a435c7b710d5 0x4642f44207840e 0xfd440f83928bd3 0x225e3eb83290727) (w 0x1b3e1f986cf1099 0x1f5c1fa85030725 0xa7614e862e8727 0x15ba105c20b0605)) (q (w 0x19ca281c66706ea 0xfca3ebc58d0232 0xdc430e48a18782 0x7cc3ee46198c32) (w 0x1f444e41f383ee 0xfd442c8110913b 0x7c60f88214915f 0x226245cc11504cd)))) (q (q (q (w 0xdc445b4899876e 0x189a44dc5c71136 0x22c42d446198c32 0x1a427948b79176) (w 0xc0e0db83029187 0x1fda462c1970abd 0x210c25947f780e6 0x20ac10648438762)) (q (w 0x117422048c785de 0x4cc43548c986e2 0x23562dd859a90d7 0x13e1478129009d) (w 0x179a06bc0dd01ad 0x35c0be45e785de 0x194a06bc5590806 0x235e1688699119e))) (q (q (w 0x14c005800f0041 0x237e0d2816291b7 0x88e0fb822304ed 0xbbc339811f0d91) (w 0x152c2d7807708fe 0x194c34c80c301ce 0x13a427b83e881cf 0x115c3ae46c98736)) (q (w 0x11fc17186c88ebb 0x19cc08f875d104e 0x1ab418246c98ca6 0x1cd42d786c905de) (w 0x194c31e844101ce 0x1a6411186210d16 0x13ec28e846681cf 0x1174073446787d2))))) (q (q (q (q (w 0x1a6426482231192 0x1c1a073c8d705a2 0x19cc33283710eba 0x16341d9845d0447) (w 0x44c0a0812d0ce6 0x1ab607388d70992 0x163409286c90b5d 0x44c33982230766)) (q (w 0x188407384c91192 0x39e46b86ad0cca 0x194c177882708fd 0x39e22e80e70d32) (w 0x88e0ca81910aed 0xe8a356c1910b49 0x6442d746c9879a 0x1d760c287390e0f))) (q (q (w 0x1d740c8819701ad 0x210438340d7830a 0x39c0c282d101ae 0x654447858c81af) (w 0x35c46d81850992 0x100a06bc2d101ce 0x35c383475d8322 0x39e34e80d781ce)) (q (w 0x219a420c1a50219 0x13423f48678e3e 0x8cc14a488f80aa 0x235e0cb85309193) (w 0x136a470c0750301 0x6740c048e3832a 0x23a60ec88d291cf 0x158a0a9c1530fc1)))) (q (q (q (w 0xa142bf47e1831a 0x7340fe48eb84fe 0x21446a41fd880e 0x136603e84d891ab) (w 0x1b42476c07909e5 0x1c6a368c00b0286 0xe822a4c3230a92 0xa9c18948ef85da)) (q (w 0x4c00a48f1854a 0x4e443f48f3801e 0xbe647782f890ff 0xe0c3e283071079) (w 0x17862dd85e08707 0x1eca3bac7750f65 0x93445448ef8226 0x1b4617886d091eb))) (q (q (w 0x20da066c4fd0199 0x6141fa44fd81da 0x23de1ba8562906f 0xc0a47cc1930a65) (w 0xb1c1b543038382 0xc0e0dd830291f7 0x23ca47ec1a107e1 0x1db429c48f38012)) (q (w 0xc1c20f48ff8ffa 0x23e647c85309203 0xe5a481c1890a65 0x1aec2758905823e) (w 0x15a445f85aa920f 0x1ab4327418f831e 0x22fe0c886808d5b 0x16a2484c18d0ad1)))))) (q (q (q (q (q (w 0x22fc2d8490b8322 0x16a40c48586917f 0x243e0c68554921b 0x151a488c1970add) (w 0x242c33748d791ae 0x243e0c4890e9227 0x245619381ab07e9 0x242488c9110d01)) (q (w 0x6242d5491780ce 0x42a48cc2230b12 0x15da48dc0b701b2 0x247648785570326) (w 0x17ca48fc1890b29 0x78c20445f383ba 0x4c409681ba8813 0x248e0fa81b69243))) (q (q (w 0x249614c82790fb9 0xfd2493c15d04e1 0x193a494c3270346 0x6442da479f8f3e) (w 0x6442ce492b8d0a 0x24242d5492d8c06 0x240c29a49098832 0x1eee3dd86589207)) (q (w 0x1e6644c87990a2d 0x1672275c4eb0731 0x1772066c8bd019a 0x1c9c1b048998232) (w 0x24be38e87b6917b 0xe5a256c7090959 0x108a498c49b0e92 0xb42499c1f71146)))) (q (q (q (w 0x6a42a742138426 0x24de4298624926b 0x5ca49cc1a30a9d 0x66c0be493b822a) (w 0x49426a41298252 0x153c3ca87fd02fa 0x65c2b881950b22 0x1e560c281910b66)) (q (w 0x35406d87d309a9 0x15c42c8854f0f2a 0x6440cb81950b66 0x36c06a84d48f2b) (w 0x5943588110927b 0x42c3588096927f 0x56e0ad80909283 0x1d9e1f887670215))) (q (q (w 0x104a24bc13b092d 0x60449e80470906 0x195c03a832302fe 0x153c3ca8683030a) (w 0xa4603582908907 0x16cc0c485bf0b21 0x1a0c32286910906 0x1352241c54f0f2a)) (q (w 0x2334054893d8f62 0x1e5434181850dd2 0x15c42a7818d0b66 0x4724a1c5f10906) (w 0x245a4a2c3f11252 0xfac16f894300b6 0x64c2c88945023a 0x15c40c685b30a9e))))) (q (q (q (q (w 0x6143ca86830906 0x59248bc6910c8a 0xd444a1805b024e 0x251448b83f30faa) (w 0x64c2d9854f0b22 0x1a0c2418571031a 0x191434881850f2a 0x120e0cd854e86a3)) (q (w 0x1e561b58459059d 0x1f7a1fbc52907ed 0x6e248bc2d905aa 0x1f320dcc4d100fa) (w 0x1cae453843d0e56 0x87a4a1c43d0f99 0x252610e8947822a 0x25a4a5c32f0735))) (q (q (w 0x22141b042098412 0x1dd63ba8436910b 0x3600680070835 0x80c001807d1121) (w 0x44c1cb407d83fe 0x23c438985c083ff 0x8be11787f28407 0xfca12dc25b08d1)) (q (w 0xfc220dc1a30faa 0x5422e0c3d70352 0x42a0a8c1a31252 0x6741f847138182) (w 0xcbc1cb489187ae 0xafc1e4887e929b 0xdd4063835c90ff 0xb9425881ea818f)))) (q (q (q (w 0x24141cd804505fa 0x144424584ef04d6 0x11608f84390a26 0x2520f5c2ef0751) (w 0xf5433142e58056 0xac0c2809685fb 0x12c603080968917 0x1cb2331c7d5012d)) (q (w 0x2dc0b2472d8112 0x3061aa80c0929f 0xb6615a82d90e25 0xf8a389c1a10e29) (w 0x1b4c18a831705ce 0x254616287de87c7 0xe3c48a4953857e 0x25560508717122b))) (q (q (w 0x1c6a492c1f71249 0x255e1f684790886 0x199c12081f70f01 0x24943334781896a) (w 0x236404e86310996 0x19924acc0010bca 0x171c33381f7076a 0x25643c0828d0512)) (q (w 0x236400085e50bfe 0xbbc43e86fc8b8f 0x134237ec1410286 0x202c3be44d183ba) (w 0x134432f8585076e 0x53c08986fd0cba 0x90410d864b0cca 0x249426584b509d2))))))) (q (q (q (q (q (q (w 0x199c04e863103ee 0x1e0c46c85c70cda 0x90600085e50bfe 0x9040e9873f0ccd) (w 0x1e4a000c0010bca 0x10da120c28b050e 0x3443a288a908be 0x143c27184f1097a)) (q (w 0x105a22fc32f09da 0x220a276c4530802 0xfa61b983e90e66 0x13c636e81dd0c11) (w 0xecc0c284e90195 0x114c23f40cb8c02 0xe6419782e30c1a 0xecc1ab80cb072e))) (q (q (w 0x116430440cb8c02 0x4e408980cb0002 0x2a40c080b50afa 0x182c36c81f90b7a) (w 0x6041a1808509e2 0x7e42de80850152 0x32e278860b0db2 0x15741f480cf0c19)) (q (w 0x22340c280c30c02 0x3a400082290c06 0x32c39a817f110e 0x16f404285fb0c0e) (w 0x13c430586d903f2 0x10f43e740cb8bfa 0xc5c16a8876819f 0x62429b4229862a)))) (q (q (q (w 0xd0e35b829885ab 0x21d21abc24f0c4d 0xe6630685b306a2 0xd7c1f4c7231151) (w 0x171e1ba84f18192 0x1796454872110a5 0x3442ffc4590cd1 0xbcc0fc84228c63)) (q (w 0x10d617784348c97 0x206a2bcc0a90af1 0xbbc35941a5834a 0xf5c0d383f28cbb) (w 0x2be05781468cbf 0x42408682df0f81 0x58e0968162828f 0xe2e1c5838f0849))) (q (q (w 0x56a0fdc1fb0f7d 0x6a423e415582aa 0xc020adc11d0c82 0x1082180c4a7071a) (w 0x2a40c0438d83ee 0x1d62212c0850df6 0x3bc44a889d03f2 0x223a23ec0850b76)) (q (w 0xc622ddc0530eb2 0x12ca333c2a5054e 0x99c218c9050862 0x126c26087490a4e) (w 0x12ce1d886df023e 0x200a334c7e10b49 0x201c215866d8396 0x1ade47482d08857))))) (q (q (q (q (w 0x15321f2c37107c9 0xe0c36746dd80e6 0xd3e1f888a1069e 0x81a1c1c5790305) (w 0x1b2448c42078816 0x1b260c886868af3 0xbf2367c3d70f8d 0x1d5c17c42fd8352)) (q (w 0x360e8800c85f3 0x171a0d7c1af0379 0xb7416c41bd84a2 0xb661c8838a83a3) (w 0x10a21c5c04d0b75 0x37c3ca44298856 0x16ee0cd89448857 0x171e19180750629))) (q (q (w 0xe2a21ac00f0869 0xb041b040038006 0x1bf636c82d08717 0x1672399c81706b9) (w 0x1c843754757849e 0x1acc41883148efb 0x1e0608982688d67 0x1e323c1c1190b11)) (q (w 0x16a42da878d865e 0x1e56462861c8f27 0x52a3dfc7e902cd 0x2c043414b8f36) (w 0x1d5c2da4087800a 0xd5e1ab85f68f83 0x246a3e3c24f10a5 0x9e42fa47e18d86)))) (q (q (q (w 0x36405947e98226 0x15fc14286288167 0x230c0e142858ebe 0x6e60dc82188c53) (w 0xce61d283390751 0x81e20f82070845 0x9aa1d4c2f110d5 0xcbc10e839b0e12)) (q (w 0x91c39183608e13 0xcee22a833a848f 0x84a22ac7650d51 0x19842a3421383a6) (w 0x4d609a86e08cc3 0x16ba391c0770b49 0x1c8e391821703ae 0x16923b2c3550221))) (q (q (w 0x29417e82fb105e 0x2c2d6813504e6 0x168c0c2891d025a 0x1b5c1da85ae814b) (w 0x247433585b104c2 0xec193815a85fb 0x100c052890882b7 0xbf42d785f3094a)) (q (w 0x29617e85a3114a 0x104c050891510ed 0x16b42d282fd905e 0x61405289190b46) (w 0x16c42d188a4814b 0x29605287230cd6 0xfea0b1c0b702c5 0x190437887c50646)))))) (q (q (q (q (q (w 0x129610e879887f7 0xb4427481ff029d 0x9c20ffc4c70a4a 0x167c0ff82790dae) (w 0x1fa426341ff865e 0x13bc29282d1072e 0x86c3c985110a5e 0x11642d3832f03fe)) (q (w 0x11342da84a50b3e 0x15dc3e585a90756 0x114c2d9859d023a 0x168c38b85b708b6) (w 0x16620ffc5b10b5a 0xe341684599865e 0x7fe0ff85ae8b4f 0x19ae31e868b0e2d))) (q (q (w 0x15b40c3811709d5 0x16bc339858d0cca 0x8a417182c31252 0x1dc4178915062e) (w 0x17b41e083d70756 0x194c335831f056e 0x6242c541878a96 0x8d408542298b5a)) (q (w 0x2bc1384235821e 0x22ec2bf40af84ea 0x160438b44eb822e 0x624332c3d70b16) (w 0x13ac30d466b83fe 0x1c9c06344eb9162 0x1b5e4988170818f 0x14a2391c27d0b05)))) (q (q (q (w 0x1602393c0990f52 0x1e9421b47938312 0x143628684c10f66 0x155a381c70305a1) (w 0x15f22abc5b506ea 0x9542aa479988b6 0xaac15384228f4b 0x21cc1ae47a983ee)) (q (w 0x10226fc4df096a 0x6542b4404187b2 0x64c2c443d98aaa 0x16aa3f4c3d9032e) (w 0xafa401c603043e 0x108a403c865122e 0x208c13443ff87fe 0x1b96372814e9017))) (q (q (w 0xc7240bc9150f95 0x10f421b481b85e6 0x2fc11c81689047 0xe6a05fc00b00b6) (w 0xd140854169823e 0x15443c685529063 0x82414b478d8a8a 0x219646982d08413)) (q (w 0x21ae42986b50d75 0xb42418c34b1061 0xb42001c3a50006 0x192c1684877863a) (w 0x223e46782d08c97 0x225605680a903d5 0x1d4a44ec07705a1 0x207c48a83f50e52))))) (q (q (q (q (w 0x614002832308b6 0x246422e8229123a 0x62426d47299206 0xc8c03882e48ea7) (w 0x24c025831480e3 0x1ca4038875300d6 0x247448c81850646 0xc34294406b9206)) (q (w 0x160a038c3f50142 0x246448181850826 0x61417e82d085cb 0x240c2c185810b16) (w 0xc362bb8919121e 0x14ca18ac76b05a1 0x1cc2bd47298646 0x22c622c858c8ed7))) (q (q (w 0xeec26682791071 0x136a45dc1f7124a 0x211642281f709a2 0x1612461c8390a35) (w 0x1182462c3711162 0x211446288eb1186 0x1bbc2c6858f041a 0xeac21e857b0b06)) (q (w 0x11ac3b7846b0f6a 0x164a230c5890b26 0x11844388589118a 0x254a230c5930b12) (w 0x10cc19688210e36 0x10bc1df886307f2 0x146c293846c8867 0x11b62c9843d10da)))) (q (q (q (w 0x13a4292828508e1 0x10f4235857f120a 0x22ec089884a88e3 0x160418684c30dae) (w 0x15ec0fb816f085e 0x11c422d857d01a2 0x22c42c2858d0b1e 0x11c62c38593087a)) (q (w 0x146e23087290b05 0x11c43ef82c50f95 0xfb41fa81a10aee 0x163c2c0858b0a36) (w 0xdd42aa858d0b06 0x11841b688b10b0a 0x2542236c46d0b26 0x161c36687cb091e))) (q (q (w 0x1614236832d065e 0x162c2c1858d1162 0x11b62c784610b02 0x1552238c0a10a65) (w 0x207228dc7a51286 0x146c0d08577049e 0x144c29784bd0a32 0x208c21985868a67)) (q (w 0x10f423585810b16 0xc6c28d44338b0a 0x14cc28c83f107e6 0x162c10e84330a5e) (w 0x15fc3cc85850b02 0x10ce2c7858d0b06 0x1552105c20b0841 0x16042c5859908e2)))))))) (q (q (q (q (q (q (q (w 0x11c62be83ab087a 0x161c377820d1089 0x1614219845b08e2 0x160c2c6858f1162) (w 0x118423683ab0af6 0x114c2c644338b26 0xfc2230c4330b22 0xf9a18dc3f30636)) (q (w 0x19fa236c47309f2 0x68c46644719032 0xe56277839489f3 0x110228cc1a30a79) (w 0x6a41fd451b88b2 0x7dc10581f287f7 0x153c03b865683e7 0x179a297c7a30417))) (q (q (w 0x7ec3b14533886a 0x2a449e82790fa6 0x17c403988cd0302 0x8542f841fb8a9e) (w 0x120e24187628af7 0x7dc2fa81770af5 0x7ec13c85f10906 0x5c131809e82ef)) (q (w 0x27e22d869a802f 0x19da0fdc3710bfd 0x17d40f586250d76 0x1d14408832d0226) (w 0x119a131c5f101a2 0x27c30681fb049e 0x1a6c22686a706a2 0xf41158016813f)))) (q (q (q (w 0x204407c80fb0486 0x128424984bd0732 0x183406883510c86 0x640d640178b66) (w 0x101407d82450a2a 0x8b41a08491090e 0x1d141af8465093a 0x5c273852104c6)) (q (w 0xd4413c837504a2 0x5e2d9860d01a2 0x1c540d388a50ec5 0x116c3c280170ae2) (w 0x1134353809f0d06 0x191434886570d36 0x5dc23582790be2 0x660938738802f))) (q (q (w 0xf6350852f0be1 0x1fb207cc2510489 0x183426284890c62 0x85c0f481db04d2) (w 0xa040c285f1042a 0x16442d9869b022a 0x17c410586250d52 0xee40c2846c81f7)) (q (w 0x164414089390d06 0x3ee07d86a90c4a 0x19404281730b65 0x1c9c07b41158be2) (w 0x115422d803b07de 0x1ef419182530756 0x1a842a784730d36 0xa642f886450d22))))) (q (q (q (q (w 0x24d407d403b88d6 0x195a0bbc26101f7 0x132c29281770076 0x11ac13f8269097e) (w 0x17c40f481f70c4a 0x191449289368077 0x5de12783510be2 0xc620d6c37108cd)) (q (w 0x7ee17782cb0106 0x3ee04f80fb0d05 0x27c34187bd0a9d 0x16ca105c6570be2) (w 0x17c4089811f0df6 0x8643fd81808457 0x12d443d81150b66 0x5dc12784cb0932))) (q (q (w 0x8ac01d845b0c1a 0x195c105867701f6 0x27c34183510d52 0x1a9c31287850be2) (w 0x7a436c403b889a 0x12fc43d82690b66 0x93c14c84cb0932 0x18943c285f106a2)) (q (w 0x164207dc45b0c1a 0x46411585b3033a 0x27c34180fb023e 0x5c22686a70c4a) (w 0xc7200bc6570076 0x222426a8435081e 0x19dc32b81b105de 0x17c4348803b002e)))) (q (q (q (w 0x1a8401e809f0d06 0xf0c1f840178d36 0xf622c856c8077 0x156204fc3d707e1) (w 0x1cc0c080a90f62 0x3ee2ad8019119a 0xe5a08ac453002d 0x135a08cc3e106b2)) (q (w 0xf620bbc3ad075e 0x235c2b4841901f6 0x112c00b40fb830a 0x74606d81d08417) (w 0x19e2101c3c10405 0xd84197856706ea 0x31401e421986be 0x8b61e083a28457))) (q (q (w 0x126a121c3c10e3d 0xeac48342458a1a 0x8ac45a42538a1a 0x98e09e87388457) (w 0xa0610a80770aa1 0x5a165c1f70cb2 0xf4c1014225844a 0x16940c482e48407)) (q (w 0x246448181850826 0x168c0ff80a085cb 0xb941c789030452 0x1182172c91d1232) (w 0x1e4c4aa891f0312 0x2474481822905ca 0x3ea114c44b1232 0x634298431d8192)))))) (q (q (q (q (q (w 0x9fc13343418a6a 0x1a44024267823e 0xd6622b801686a3 0x11221afc3fd002d) (w 0x10bc2004399885e 0x89e2178226875b 0x1e5a19ec42f0679 0x10bc11d43b9885e)) (q (w 0xf66217884c8477 0x20f21fec42f1029 0x10bc4314401885e 0x103e21784aa880b) (w 0x1a5a20cc42f0fcd 0x10bc2234435885e 0xefe21783be888f 0x1b42224c42f0fe5))) (q (q (w 0x10bc424444b885e 0x115621787ba88a7 0x10a2117c42f045d 0x10bc4254429885e) (w 0xd3e217834e88af 0x19b216cc42f05b1 0x10bc19c4461885e 0x10602080168673)) (q (w 0x5a217c6e5002d 0x205c05040178452 0xba434582be8453 0xba634c8653040e) (w 0x1fc22c87a30d31 0x235405584fe88e7 0x4dc09d81bb027e 0x115c217413f88e6)))) (q (q (q (w 0x11cc27f81f70f52 0x194a217c23f027e 0x4fc39a848388b2 0x16f2217c42f01d2) (w 0x4fc195449188ba 0x10bc248845d01d2 0x145a09fc86908e6 0x49c3a0432b895a)) (q (w 0x132c25a88a8885f 0x19bc1b8867888e7 0x17a404d83e68923 0x175434285930766) (w 0x3ea04dc6270d26 0xcbc06343b3832e 0x106417040c78fca 0x32c2ed441986d6))) (q (q (w 0x12ae4aa853a8927 0xd161d0834507b1 0xe860ce812b0dc1 0x15f2125c1d70495) (w 0x180c1eb84ad8326 0x180a25ec55d032e 0x17ec30381950956 0x176a26ac4bd0957)) (q (w 0x143605a84d7919a 0x5e406d81590349 0x181c2fd83db0a1a 0x5e4036815482b3) (w 0xcc0ac86b10a1a 0x24b430385fb07b6 0x13542be83d70a76 0x24b20aac185097a))))) (q (q (q (q (w 0x5662fd860712aa 0x1b405a894f0b79 0x23c044c08900ce 0x16c443818087b7) (w 0x148c04a808907b6 0xa4c05d835a8113 0x2240158031016a 0x2260aa818502b2)) (q (w 0x22604484ab0af9 0x2ee04484ad0ab9 0x65c30180990b81 0x22605d80890aba) (w 0x14ea05dc18d0b39 0x1c44a040898112 0x1ac40818105020e 0x41e2fd86070142))) (q (q (w 0x19c047804709ad 0xf74050834d110e 0x181c2fd8229020e 0x167404481930aba) (w 0x180c29d81850312 0x176a023c57d032a 0x11c07f81078fee 0x6242ce81930aba)) (q (w 0x51a023c57d0a76 0x176a07fc2b906aa 0x221c2848053042a 0x28440f80ff003a) (w 0x6140c4859d0bf6 0x11c30381950c06 0x64c2ae853b0062 0x404083401d8afa)))) (q (q (q (w 0x8a40c2801d07ba 0x14ec2fd81950c06 0x16740c9855d0c0e 0x76044857d0312) (w 0x221c2de87010211 0x15740c2806700da 0x6242ce853b0326 0x40600e80470afa)) (q (w 0x51e35887650fa9 0x4040a380710121 0x14ec0508047003a 0x6540c986030aba) (w 0x6142fd86070afa 0x11e0c28094803b 0x2dc2de81791259 0x7402d818502ae))) (q (q (w 0x424443892c80e3 0x7402d818500e2 0x14a43a687d480e3 0x17ec303830900e2) (w 0x23c038c01d030a 0x16f2023c185008e 0x24b4036c06700da 0x742df8047016e)) (q (w 0x16f2048c6070bf6 0x134054801f803e 0x1c4048893f0212 0x740c285fb0c0e) (w 0x2640884071808e 0x16c04b4091830a 0x1c60c2801d00e2 0x1c42de806f0bb5))))))) (q (q (q (q (q (q (w 0x740238091016e 0x1cb41198208808f 0x4a4092817b11be 0x24b2037c1050206) (w 0x181c03780718b7e 0x7404481850bf6 0x181c3314091808e 0x25e15c81850bf6)) (q (w 0x24b4080c06d011d 0x2460c28091012e 0x14a4496806f0201 0x6142fd86070122) (w 0x1be023801d0112 0x18429481071259 0x742fd860700de 0x16f2037c0470206))) (q (q (w 0x42c05b815702f2 0x16c0378185110e 0x17ec3038071003a 0x7c0474071803a) (w 0x2a411982970262 0xf443bc816502da 0x6142fd860702b6 0x23a00fc01d0112)) (q (w 0x7c496888700ce 0x11c07e8071030a 0x11e331892c803f 0x6142fd8607110e) (w 0x176a00fc071003e 0x614047801f00d2 0x1c4047401f80e2 0x1b40234069830a)))) (q (q (q (w 0x1c42fd860700d2 0x7c08580b7017a 0x7e00e806f030a 0x181c2df85231259) (w 0x97a023c01d0bf6 0x17ec2df40698466 0xfda036c607003a 0xcc08e8061011a)) (q (w 0x24b405a817e80df 0x7c015801d030a 0x7e29d806d008e 0x17ec30385bb0a75) (w 0x157404c80bb003a 0x65c301401d803e 0x7600f855d003a 0x26400fc1a9095d))) (q (q (w 0x11e29d86070bf6 0x2036c27f08dd 0xc1c23d407185c2 0xafa044c28f0cbe) (w 0x1582048c3d311e6 0x1da204bc5810326 0x1e0c33740b583de 0x3c3ae86368177)) (q (w 0x4c3f040fd8012 0x139444185448203 0x4160cb889e8207 0xdcc1bd844d0cfd) (w 0x23d425d84e5020a 0x1e9a083c09d063a 0x3ec083837306ea 0x41e1eb83cd013a))))) (q (q (q (q (w 0xe5c08988610c9d 0x2424337832f11ae 0x4140cb84e10e92 0xf3404e80fb020e) (w 0x193a082c3d70756 0x30c0cb88d711c2 0x3ec0c28795020a 0x13a082c3d71212)) (q (w 0x24240c283b30c6e 0xb42027c3d7020a 0x13f42e441058032 0x41e0c281050bd6) (w 0x242407d88d7032e 0x162a027c3d7009e 0x156a084c56b0326 0x254039876b0326))) (q (q (w 0x54416f87d5030a 0x1fa404b891d0212 0xf3c084871711f2 0x13e02780970fd2) (w 0x125c22b820102fd 0x6fa084c13b081e 0x24415786f303a2 0x4461e781850392)) (q (w 0x4ec44982270211 0x13c0c2873d0222 0xb42084c4810cc2 0xa54094c30b03aa) (w 0x3543b3817c828f 0xe640a3811102a3 0x213c08481e104ba 0x724048838f006a)))) (q (q (q (w 0xf3c02781850902 0x1fbc27940358cc2 0xc2c094810983be 0x1a60e181c700d2) (w 0x4a40e181c70211 0x1a445782390616 0x22ba034c1c3038e 0x4260e38237047a)) (q (w 0x37406a82af00d1 0xb7411a80db0212 0x73c048838f0de6 0x13c3308035079e) (w 0x36c084825b030a 0xb6c0c282dd046a 0x73c048838f0de6 0x13c3308035079e))) (q (q (w 0x72c0a881c0806b 0x37600281d080d3 0xb4403c81ef0429 0x1bcc16e80dd00d2) (w 0x73404882af071e 0x13c0c280350396 0xd64818661079e 0xd402789150cd5)) (q (w 0x8b42bc404f9232 0x1b2c3bf87e280d3 0x3762e688228123 0x128a084c13b081d) (w 0x83c1c1411180fe 0x22aa094c1370776 0x42443c81290512 0x4dc14187108253)))))) (q (q (q (q (q (w 0x1ea41c681b50816 0x774208812903ee 0x4a622d810903ae 0x4dc27f41478e7e) (w 0x556269849482a3 0x4a40a386dd042d 0x554273412985a2 0x51e17f82c10432)) (q (w 0x15d41ba84df0f99 0x133c293851d098e 0xeac14c84cb099a 0x61406181470952) (w 0x10940c180f704f2 0x21409b87eb0706 0x2352065c1090196 0x113406581478362))) (q (q (w 0x7ca065c45b0212 0x42604286d50822 0x424065844d0d45 0x1952065c45b0002) (w 0x4a4065821103ee 0x54414188aa8213 0x1e403f841103e6 0x4a4084820f03ae)) (q (w 0x32c3d1865480f3 0xb4403cc12900f2 0x4261db894c8197 0x2302094c3c10e49) (w 0x7340e481cf089a 0x5562d3868e82a3 0x69c0abc6fb0b59 0x162c2b58113023e)))) (q (q (q (w 0x187c25285990e12 0xe3433881e905c6 0x44168421040e 0xb4434784350c0e) (w 0x45422d84590ca2 0x102c15d84070d16 0x7242ec81510d2a 0x187a0acc1cf039a)) (q (w 0xb8c0f488990b4e 0x73c34782070842 0xadc33281c9080e 0x102c206847704f2) (w 0x4a433887250756 0x55c0fe412982b2 0xb8c0f485dd023e 0x73c103842105ee))) (q (q (w 0x9e415d81c9080e 0xeac205840d08ee 0x1a3c338861f0e4a 0xa541e6815d02be) (w 0x103423b81cd039e 0x101c0aa87250816 0xec433841558816 0x194444d840510e2)) (q (w 0xba408a84590d1e 0x18e415e82b7080e 0x7242ec81290cfa 0x54434a81cf039a) (w 0xf0c412412982aa 0x35e47480d682a3 0x1c7a0aac24f0359 0xea0abc71d0786))))) (q (q (q (q (w 0x1d742e4403b8352 0xd64225833c82b3 0x2b435b80f082b7 0x2b401b874681e3) (w 0x3c20aec2d10b5e 0x38426440f186d2 0xd62070c0ad01e2 0x116c07040f1867a)) (q (w 0x12c02a816481c3 0x38402b87688097 0x156070887705a2 0xc141b080651001) (w 0xbc4160832d0552 0x386094839d0882 0xb4c16b829109b9 0x61403583a90786))) (q (q (w 0xbc4001812901c2 0x2b40ae80c302b6 0x2b4078805506ce 0x1322001c05506ce) (w 0x154013800308b6 0x944324003815a 0xc05680f5004b 0x12c48c400386d2)) (q (w 0x1dc00a404b830a 0x1ae46a82d080ab 0x76c03e40e1815a 0x21436c8217016a) (w 0x2142cd847d02b6 0x3bc07580ad0552 0x1bf203ec2d10006 0x3b407040b580ae)))) (q (q (q (w 0x85416840e18006 0xc070807b01d7 0x3ca02bc0e100ae 0x1f402b80ad004a) (w 0xae41738336804b 0x2b4179806a80af 0x1ee001802501b6 0x37c02b80b505f5)) (q (w 0x1ec0568003004a 0x15c178806a80af 0xc056802501b6 0x941548304804b) (w 0xc056842d0252 0x1ee3e882d080af 0x1aa03ec003004a 0x15c09e807d004e))) (q (q (w 0x45202bc003015a 0xcdc15a8751067a 0x9c1b380ad00ae 0xe001802500f6) (w 0x1c52012c129057d 0x4a425340578252 0x2b609486c280fb 0x1eba05ac1290791)) (q (w 0x4a43e240db8252 0x3be09487c881c3 0x1a008c1290021 0x4a442840078252) (w 0x3ce094830481e3 0x1eb207ac1290a3d 0x4a43ea415b8252 0x57e094848e82bb)))))))))) (q (q (q (q (q (w 0x28200dc1290035 0x4a42a140a18252 0x5e6094850a82db 0x20ca0bfc1290f95) (w 0x4a408e41838252 0x36094800c823b 0x106a0d6c1290b75 0x4a443f41c98252)) (q (w 0x73e0948240839b 0x1c4a0e8c1290de1 0x4a44aa41d58252 0x77e094895683b7) (w 0x1b820f0c1290da5 0x4a41a741ef8252 0x806094830083fb 0x1aca103c12905b1))) (q (q (w 0x4a409a42098252 0x83e09483e2826b 0x223210ac12905f9 0x4a41fd42198252) (w 0x8de09488e48467 0x14ca11cc1290635 0x4a4403423d8252 0x8a609482288483)) (q (w 0x3fa101c1290405 0x4a403740ff8252 0x7e094801e80df 0x40212dc1290741) (w 0x4a40b541018252 0x3e606480f88253 0x34416a86b50fd9 0x9e4237416b8312)))) (q (q (q (w 0x7cc26889210bea 0x169421e846b03ee 0x14ac16885af0b62 0x167c295806c84bb) (w 0x15dc21e825d00db 0x112c036425d876e 0xc6436d82cd0806 0x16a4177820d006e)) (q (w 0x16941d5843d04ba 0xde16885af0b62 0x1b631780d10539 0x97615082a30f55) (w 0x5a6150829f02d1 0x5a41cd88dd0b41 0x56a0b4c2a1053e 0x45431d415b8cba))) (q (q (w 0x252a12ec51104ba 0x18cc317806d0e96 0x4dc0a084590b42 0x86c0a78113053e) (w 0x144431d81150872 0x184c31f82a10546 0xa6a148c5df04ba 0x7dc26882910ed2)) (q (w 0x18fc315825d0c26 0x18ca12ec5df0c76 0x44c14d839b0286 0x7dc0a7829189a2) (w 0x18ec31f82a1053e 0xa4e2ef825d09de 0x18fc0fb82910be9 0xa8414f829308a6))))) (w 0x13bc31d85df047e 0x29184ba 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14362787926),(1,14161666199),(3,98967590600839),(6,810744151738220686),(8,98967590600851),(10,80274013634694),(11,86871888511009),(12,788217906391654539),(13,75263934301253165546471581),(14,12214255649),(15,1013428676434567313),(16,873794546387083410),(17,1058466322915647623),(18,116561924391106),(23,65289410570967669760229511),(26,9335047882586253582369),(27,126943040793679837155532830),(28,62871522074282909435568268),(29,1013430327178403985),(30,14429650968),(32,1139527816330846322),(33,11745411087),(34,34760233285631685872205855),(35,123707273224246),(36,770203506942501000),(37,67707963380129261694312481),(39,9335047883686570516513),(42,7637740256724490731654),(43,9335065925025665384601),(49,544755278406032920444406988938),(52,9335038905074752634913),(53,932332543839125638),(54,1540348724801626143),(55,557131656484337686070504300681),(56,12214747222),(60,69823362131477731657113715),(61,113813011087519),(62,9335065929974340403360),(64,932333094467477639),(67,927828394523099279),(68,76472860116363095112392857),(69,126454441639969),(72,284755831075917288663650066470),(75,107212853936161),(76,14564114486),(77,614085966194338458522377404448),(78,14362001441),(79,1139534415279685789),(80,1013430875457790097),(82,6899870500373311791134),(85,71032730812578761746538634),(86,977399330331181209),(87,65893393987035604224016527),(89,64987511238522682488291475),(90,1139532216458084546),(93,8265123215508995792923),(95,4462655047742850250367179798225035),(96,995394484165582994),(99,299616249482075199291347124249),(101,8523359635189951357043),(102,963870386419859479),(103,37783396492986989851140125),(107,8486434619646318420065),(109,7933045819780329840787),(110,2535600816705977789725482202652727),(112,1013429227600052418),(115,1117019163707097185),(117,1392782),(119,1121520016837673154),(120,995415927595483293),(121,8080606260471344087182),(122,98968060395688),(123,136351656902713),(124,11437526309087280939033),(125,123155503128600),(126,1008913529519095841),(127,66801010720483155689808022),(128,64987289796530653948436616),(129,129665337582666690517983254),(130,87971601817739),(131,67707778714529591037001761),(132,104576695600647841765367834),(136,1040427732599824519),(138,1892466),(140,856683826994317094600625569815),(141,1441220608355901472),(142,1013431425616593053),(144,122407096840672632358789126),(145,128108541313205),(148,8302030249098034733250),(154,8302021228152870928541),(159,118210050777247),(163,8523328103394617475210),(165,71032730812567764683939986),(166,124807925784691),(167,1058448728716075162),(168,1013430326775996573),(169,76473561115163589048770715),(170,544988887064698912),(171,8302021228702559617179),(172,8264852994036614610977),(173,626468692350924552582513311886),(174,1013426478418247825),(175,8302030249097497796802),(177,56826413324833400894414988),(180,104579721136924343635828795),(181,3209999211993493659677),(182,65893357062023359596052636),(187,117269494288334069109948482),(188,98967590625448),(191,1013431426891710658),(193,8302030247998388715677),(195,139103657795805),(197,10551974491763392094230),(199,1008893188151312417),(210,65289410557456870878118033),(214,8302007717352109744273),(215,54979071401994),(216,127007485976711),(217,2900067),(218,873790146729820294),(219,873792345753075846),(220,62569069307998211073687698),(221,124804368777350),(222,36574249186331140179812377),(223,873791246241448070),(224,873793445264703622),(225,873797843311214726),(228,8302025741648572702865),(230,76472638683373868250554515),(231,851283145655648413),(232,8302003221452083970208),(234,9335065925025665376409),(237,1139534413803233425),(239,626472923812699173613550977212),(240,954878033860771985),(241,128104850071694),(243,65289669010057027776749704),(245,1058466323049865370),(247,8302021228151058964634),(248,129204361732238),(249,1135036313881764015),(253,8670956121173276352647),(254,626471714886879560632771018867),(255,1013431425616298014),(256,9335174021313199620256),(257,76473192207307015183794383),(258,103915594293390),(259,76473229073769164979773555),(260,8744711567872341065870),(261,2039922),(262,120960977551507),(263,69823546711526053099217038),(265,11409670183),(266,68009715179163952547569809),(268,8670956116774357254286),(271,26296202859679909463449626),(273,86871888371745),(274,842266599142613106),(275,819754100241612915),(276,1013430325701976209),(277,83566574952471),(278,1139534415481421978),(279,6936818046562150465651),(281,1013428126678753425),(282,7969808679346279465096),(283,8302025743848804311234),(284,8302025738899793641625),(285,9335169523761758765171),(286,8670987648569691291822),(288,8670956122272788218050),(289,139103322202307),(290,5821678020403071053908916688052250),(291,26297162157928486757777430),(293,1040427732532715665),(297,4650049758758457268843672161872494016852082710),(299,65288746582760457151651976),(300,65288746528717261354746001),(301,1013430325702025373),(302,28723142711),(305,986384536400289931),(306,563013729122713632),(307,11585118278274758623263),(320,1117006518786801784),(321,102816485294234),(322,138550948626493),(328,7637794299918139547703),(333,80273610948675),(334,188030850195478),(342,15052993570294320398402),(344,8486515704233438339277),(357,1117021912754937976),(359,1035941177416278150),(360,174),(368,1761394),(370,86871887847454),(373,1139539913509396685),(380,1053963273782313099),(385,9298217465724473000070),(389,1139544861848338604),(390,86871887847452),(391,4219253764885110406635521900691482),(394,13893066891),(405,37782326473739374294351901),(412,8080637785666051260531),(413,981902930495561874),(415,1058470170803527855),(416,86871620321313),(417,2213861508018545573910),(418,8117553800061971415155),(419,995415378779332754),(420,1103511116020621519),(422,8154420235271450837128),(424,61057211016662830317445259),(425,12618009843415447429145),(427,1116994974383554617),(428,1499250),(431,129208120270962),(433,1013430876330262673),(445,1117015867252736089),(452,113811198886033),(453,1540340479806816278),(457,5030617005654120920731282910216344),(458,1932094823784398922),(467,8117553796212875042963),(470,15705333875),(473,123155503652897),(474,127005338452137),(476,15436898419),(477,103366643761299),(479,8302021239149329752179),(483,66196547657538609962229900),(492,8117553798412569755763),(498,12987052816778924843040),(500,12654984380961251581974),(510,8670983144970533838963),(511,129207046324394),(512,9335169523761758806131),(513,711649014735487006),(516,1117020814115725454),(519,6899902034917157068915),(521,1013428677307007121),(522,96217670467723),(524,8154433776309922652310),(530,932341340871843987),(531,1139539913509036205),(532,8744810645413869043827),(533,534855084482648927517646463110),(535,788217356501565579),(536,517286689366230118061172669833153459150879),(537,1116978477884399644),(539,111829918476942290041921591),(543,986406526632845459),(544,14362820694),(547,76473708729631534216478835),(548,6936818044912748806259),(554,1135043459364593779),(555,6899902032168378056819),(559,859166961513258265664530341919),(560,9334894774494520754291),(561,3186787),(563,544988887131815968),(566,563003285909766176),(568,1035951069798801495),(569,11843327641718031310870),(570,1139544861848600785),(574,8670902060383414247575),(575,8486466158039661658246),(576,98967590600848),(577,1761486),(578,224856839192610),(579,3449143),(580,3514655),(581,7674534665130150518817),(582,65289705903524282327285908),(584,9150593986729276547159),(585,12215115830),(586,1441218405239021600),(588,3383583),(591,1117015865104793657),(592,3547423),(600,7674768860558251925640),(601,2535585955985303143781221217329166),(602,3383607),(604,157786428899360),(607,3383611),(608,3416379),(609,1116992773615460380),(612,126453636219014),(616,1040445325121503367),(620,13892706443),(621,702641815480746012),(622,123155906691105),(625,3449175),(626,3514711),(628,3383643),(629,8043618172539943247899),(630,1053969871657287846),(631,3514715),(632,284752808613717738307371589657),(634,1116972981198831736),(636,1013406134097363089),(639,128652659474566),(641,1053959970750406745),(647,3449203),(652,1013412181545574458),(653,15503671382),(654,3449209),(659,3416445),(662,100617059156103),(667,1441184320109936669),(676,1013426478418354370),(683,9150296712869919252510),(690,136351656837177),(716,36574286205931623916429337),(732,113809252556943),(737,113259496685702),(738,8043744286519219970071),(739,1013423729169129617),(740,1008886590141939808),(744,562999986166915101),(745,932353985255563403),(747,544757696257681158551681302668),(752,13893132447),(753,8265127720761850642528),(754,37783174879837282938126358),(756,29319808829438023770046493),(757,968361891486474387),(759,968361341193633816),(761,127005338247303),(780,9150593984536695742522),(788,71031550054307812940587142),(800,123708816728209),(805,129207784562827),(814,1058466322848489614),(816,123155772473377),(819,13893132430),(820,113260302106657),(854,123159128031265),(855,15436734607),(858,2629919),(859,13893034119),(860,1117019166458708057),(862,986376289995858059),(863,37783396492985339107278880),(864,8264979067335235330075),(866,13892706439),(867,1035947773545144347),(868,1135030259721445407),(869,11437499272096421175334),(870,1058466873409683663),(871,1139534414742806685),(875,27808651527870649867649046),(876,113811198918815),(879,10551947470165694996494),(881,963870386017198219),(883,1013423728900579470),(884,1013406134097330321),(885,1396182408629731366),(886,2629947),(890,1139513522008596634),(891,968361891486441614),(892,968361891486449817),(893,932341340871843994),(895,8302003194510626160776),(897,986394983572783259),(898,4612208486565724749856),(899,126454441189409),(901,2580767),(902,4612208486017445126173),(903,8265136760946588352608),(908,9335065931070697578586),(911,14765744323),(912,2629943),(913,113260167143483),(917,309521584070549423609117614102),(919,136353267761209),(920,9150593984536427307062),(921,5131994359914411246737366922297366),(922,932341340804694166),(923,932333094467510411),(924,788217906391629963),(925,720663362091032723),(926,1013412731167121555),(929,50478224155869445255217178),(931,127005875363982),(932,3416411),(935,8301967191003851128991),(937,5756041752418271371295),(938,981886983818403975),(939,819742001720664094),(940,1040432130981970062),(941,1035947768780873811),(943,138548934582331),(944,126456320720957),(950,788217906391621767),(952,138554371612844),(953,1040445877024571527),(954,287236849089221411937397956634),(955,3039553),(957,118761685803158),(958,1445722004530806822),(959,3039543),(960,1414215499172503594),(962,933974),(963,102816753819802),(964,810742502202245148),(965,9298275992726473170974),(966,916151800548384049514618216498),(967,986376289995923603),(968,136349642858551),(969,107212852961311),(973,129207784136843),(974,1058466322848465038),(975,123159128014881),(976,96216797241383),(977,129205167054990),(984,11745288327),(985,11585073225236054728730),(987,14698438810),(988,13892837519),(991,623988277582909994478114914452),(992,1116992773749678110),(993,936862535503962271),(995,11806479223651947700256),(999,4612208486017445355549),(1001,87421711687819),(1003,1035947771532107803),(1004,123709823721632),(1005,139104060383445),(1006,873801694353678506),(1007,1058466322915647686),(1009,111829881506892948957519927),(1012,123155772538913),(1016,990912328102027403),(1018,1139539913509298381),(1019,788217356233130129),(1020,986376289995956366),(1022,87421443252359),(1023,16926990841650492131721238),(1025,4543710409148386094868209466605594),(1028,1013428124329910414),(1029,37783211921946417352228890),(1030,96217938935951),(1031,12618090910408166268998),(1032,10551929453568162258970),(1033,1058466873409249419),(1037,1058459725174530187),(1038,11437373169657520209951),(1043,1884303),(1044,1058466322915647630),(1045,1135036313882042570),(1046,9298217483321558556876),(1047,1013423729169260689),(1048,7859263322892843270280),(1050,9150404799260976144438),(1051,123709555343393),(1052,229256563949628),(1053,136355079921832),(1055,1666526483470770226),(1056,65288783368158364753363089),(1057,37783211944481459865616416),(1059,27808651550416138681237526),(1065,1441220604195176480),(1066,990912328638898323),(1067,284753715345052498618726211606),(1068,941344690761965702),(1069,127004197142558),(1070,1842040973782655010),(1071,34760233285634986286137366),(1075,581900130890490747562029564038),(1077,37782289436121743336136726),(1079,1040445877025063113),(1080,4612231017210728644696),(1081,93696068076206599713513494),(1082,10551929453568162258958),(1085,86441553801713007995387935),(1086,1040445326933483655),(1088,65288783476248604570755208),(1089,12618090910408166268950),(1090,1670883296013762582),(1093,752189109372567687),(1095,15772278923),(1096,1139534415279677597),(1098,1058466322848080019),(1099,614086269459036254273870692496),(1102,13892722831),(1104,1139534415481405600),(1105,65893947393870761792094364),(1107,103367622207080622914215958),(1108,11437499272096421175318),(1110,846779546028318867),(1113,11744403495),(1115,981871590654828571),(1116,11584825526706189361181),(1118,1292580927314640918),(1119,128657894129697),(1123,9298217483321558556819),(1124,851282596570955932),(1125,1040445877024596103),(1126,788217906391629969),(1127,129206509232267),(1128,1058466873409659027),(1130,7637740263871517638790),(1133,11745321099),(1137,5756041752418271895585),(1139,1013397337870090382),(1142,129204361617547),(1143,11585253399457786454071),(1144,13960339651),(1147,927825094242934871),(1148,85772108693537),(1149,7969961829224621981831),(1150,1013430876934234265),(1151,87971601784967),(1152,1058470171273437386),(1153,86871888756769),(1156,123155906756641),(1157,981871586695659553),(1158,981871590655082529),(1160,128657894080545),(1161,1008926173902356513),(1162,123708548259985),(1163,1058466323519627465),(1164,123155906789409),(1165,65289927079803932852248712),(1166,86871888822305),(1167,1134992876326101023),(1169,7158178969948368552070),(1171,8154303151577884762267),(1173,1117015863494377505),(1175,986395533261389980),(1177,581900130816564151434351984796),(1181,10551803340134145040398),(1187,215419400557778545337688121373),(1188,284752505349182113926925770781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577759,get4 s2577759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa72149c8cf0bbd 0x5a42d080c301da 0xb343ce8633008a 0x18fc15082a30106) (w 0x5a4149829a82d3 0xa44309821d0c7e 0x13bc272863b0bbe 0xe6c319416984ba)) (q (w 0x30c39a81130272 0xa7c036829d0b42 0x13bc27285df0542 0x18ec0b4845904ba) (w 0x1b631d81150c56 0x22e20b4c20307d9 0x10c0ba420384fa 0x116c31d40438942))) (q (q (w 0xfca036c06d0bf2 0x76c02b80890652 0x8a044c3d70fb2 0x5d641682ef1202) (w 0x5161d2820d0289 0x97648e82330681 0x6342b042919212 0x4c07e42938b46)) (q (w 0xa6e0c685b6852f 0x69c48d81e50219 0x36a0f2c0b7070a 0x1c2c10140db8586) (w 0x11cc29b418b8316 0xa761c7811c8407 0x1bfc21582d706d5 0x934101429f870a)))) (q (q (q (w 0x125435a88748543 0x25403780928547 0x454329406f8646 0x8e614e8238812b) (w 0xfd41f883d10a91 0x8e60d38239053b 0x482156c06d0559 0x1b40bb412180da)) (q (w 0x5de130844080db 0xeca130c16f09d5 0xcec1a342af87be 0x1e609f8078856b) (w 0x1364178800f01e5 0x3cc46d82d081e7 0x240c10a891c81e7 0x204210ac1851232))) (q (q (w 0x182a15bc0d1117a 0x21d215dc5b101a2 0x234443342bd8972 0x83407981bb01e6) (w 0x1a1c0c885b6841b 0xfbc0ae8552857f 0x15d41c2891f023a 0x16dc0c286490536)) (q (w 0x16dc36482b90566 0x64400f86868567 0x15d405685b7123e 0x154c32482b30536) (w 0x7de0fb82d0803f 0xb4214dc7a305a1 0x21cc23241f583ea 0x14b416842b3849e))))) (q (q (q (q (w 0xb0e10b82d08573 0x20c169c45b0ca5 0x832041c1d9042e 0x8e01181d985de) (w 0x235216ac88b11a9 0xb5e39b8081084a 0x3ec0c282d10a82 0xf7c33084dd032e)) (q (w 0x1f8c197888485b3 0x1fda16dc3f906be 0x642e142df81aa 0xb4416f879f0be6) (w 0x65c07d82d9030a 0xb5c168401987be 0x1db4314800c85af 0xb4421281f10496))) (q (q (w 0xf7c0cb80fb030a 0x6416c80750cce 0x105c2268408801b 0x14441f083948033) (w 0x641fc87e310be 0x30c071809d065e 0xa410e890b05c6 0x74190879d0632)) (q (w 0x232c166802b03ba 0xf7c0cb80fb0d6e 0xb44052859f10b6 0x203a00cc00d05b2) (w 0x144427284ef0232 0x52c1fc82db0fc6 0x16404e801d0226 0xb0416487591216)))) (q (q (q (w 0x7e402d80f305e6 0x167c00c84031036 0xb44111885b014a 0x16e40c882d9001a) (w 0x341ef86ad05b2 0xa60c8859e8033 0xb4202cc425028d 0x1543334075919a)) (q (w 0x6dc31682d1036e 0x4660ab87b680ab 0x51e38f83cd125d 0x31612880c50ffd) (w 0x52e37587a104d5 0x1252062c21d0189 0x9aa0abc7b30dda 0x12ec26286eb1166))) (q (q (w 0x7c63a382d0836f 0x7e6071802b0469 0x175a0d8c1b105a1 0x16520c1c37d0306) (w 0x38c01742238866 0xdb4232402f870e 0x9460c281808497 0x3b4128807f05a1)) (q (w 0x2425880e080ff 0xb401c40ed8682 0x1c16381e6805b 0x24030805f004a) (w 0x122c1fa84dc800f 0x242201cc07f030a 0x61401c805f87ea 0x61402f403980fe)))))) (q (q (q (q (q (w 0x584017405f80fe 0xbe00483ef023a 0x43c08580bd000d 0xbc26e802b03f2) (w 0x61401c805f01c6 0xfd448c400780fe 0x1e03f8185000e 0x1872017c7070cfd)) (q (w 0xac25840298052 0xe14056891909ba 0x1c03f8009030a 0x242407680068073) (w 0x1fc01c891d030a 0xe040708061005a 0xe4484891d0682 0x1fc0048185000e))) (q (q (w 0xe1408e83f0800f 0x6141a084dd1206 0x1c16e807f0012 0xb6119891c800f) (w 0x24003802b1212 0x78c168400780fe 0x2412e40399076 0xad447d405f80fe)) (q (w 0x2f41f883c3023a 0x38c0858009000a 0x1c0c2805f070a 0x3b406083f081db) (w 0x38c1c282350216 0x1c002818500be 0x1e22c802e800b 0xe9a002c07f000a)))) (q (q (q (w 0x1fc40ac405f866a 0x17e48c800500be 0x614168804906a1 0xcc48c800502b2) (w 0x3f407884dd1212 0x140ac813300be 0x2b40d240499232 0x4c06c80b701e2)) (q (w 0x242402f83cb0092 0x7a024c4dd1232 0x246419a812f00d2 0x94019808e803f) (w 0x14417680bd00bf 0x5641e6805b0096 0x140c2801f057e 0xa9c26e89191212))) (q (q (w 0xf1c02f401f8092 0x61402d805105da 0xa9c26e89191212 0x3c401981008097) (w 0x8c43df40518796 0xcd4059805102ce 0x6140258159016e 0x137448c8909000a)) (q (w 0x562025c46b054e 0x7c0258133025e 0x7e00289190092 0x5401e83850075) (w 0xee0028403031a 0x614024c38507e1 0xbe2025c01f0786 0x16c0b280bf0696))))) (q (q (q (q (w 0x4cc409804b0682 0x7c0c283c30076 0x240c00782288077 0x1d4c201404b923a) (w 0x7c002803b0096 0x247411489028077 0x2152028c0130097 0xec19a80510786)) (q (w 0xf0c1d1401f803e 0xef40ae88f88077 0x25c0c283f107ea 0x4a40e488f880a3) (w 0xec04b805106fa 0xee0c2817d01be 0x17bc028c7f705a1 0x64c00a803d00b7))) (q (q (w 0xec09e812b09b6 0xee0c2843f000a 0x6fc24085c70b85 0x4f41cf81c30382) (w 0xaa40c2843f000a 0x17bc0be405f8076 0x10fc00284db0326 0x1af447c4069830a)) (q (w 0x7bc0c280690df2 0x61401d82a900be 0x5402d80fa8077 0x10fc00285c9032e) (w 0x16e00f803b030a 0x7c02d81850209 0x19c47185c880b7 0x1fa433080df02f6)))) (q (q (q (w 0x61421f800500b6 0x178a02dc01f0076 0x16c09e812b11c6 0x61400f843f0076) (w 0x37c028401f800a 0x41c01dc7e90cc2 0x17ac40682d080a3 0x16e01d81850302)) (q (w 0x14402d80df055d 0x540c285ea80a3 0x16e0c28105000a 0x74201dc03b00a2) (w 0x1740c14051830a 0xfbc00a8385024e 0x140c283d50bd6 0x17e1c288f880bb))) (q (q (w 0x142034c18507ea 0x14629f806900ba 0x28c1b58311053d 0x5f402681490162) (w 0x17c47c80df1012 0x140c2805100b6 0x97a00fc03b003e 0x434018845d0386)) (q (w 0x10ac1a588310662 0x14191832702ba 0xe143bd8185089e 0x6141c283f501be) (w 0x14637482d0809b 0x1e2202dc83706ca 0x7040df8193035a 0x60202ec0050386))))))) (q (q (q (q (q (q (w 0x1760c2805d01d2 0x17602e807305a1 0x1402e80130b85 0x132201ec323007a) (w 0xf4070801308b2 0x14026805b064a 0x233201dc01f0076 0xb440c28067082a)) (q (w 0x216200fc01f0076 0x61406c891b03ca 0x1a01dc385000a 0x3c11c403d803e) (w 0x240c01d8005002a 0x120c191801f0682 0xe141fa403d807a 0x6141a084dd009b))) (q (q (w 0x1760c4822280b7 0x7c017803d106d 0xb4403b809280bf 0xdfc0128061030a) (w 0xf402d8297070e 0x7c02f83851232 0x2424149802c804b 0xf400f805b004a)) (q (w 0x2424149825c804b 0x13202dc01f005b 0x1ab402d803d030a 0x7e22c8025003e) (w 0x962012c14f05a1 0x2341fa403d81ca 0x8bc170404d870a 0x40412b888100aa)))) (q (q (q (w 0x140c28061009a 0x7c1438007070a 0x11641ff8698809b 0x58c02a81c3054e) (w 0x140c28287009a 0x1e4c2d1404d803e 0xfc4167841880b7 0x61422c87870826)) (q (w 0x434019801f000a 0x70c06c80b9046a 0x140c2804d00b6 0x1d4a019c007070a) (w 0x1541138457124e 0x36407f815c809b 0x97c0ff804d0026 0x113c48a83f107ea))) (q (q (w 0x140c2845d05c2 0xcc0038385003e 0x3641a6815c80b7 0xfd40ff804d0026) (w 0x14170891507e2 0xf40188033003e 0x614003838500b6 0x5401d83f48063)) (q (w 0x6141c280311206 0x160168007000a 0xa4404481db1205 0x3c003801f030a) (w 0x113c111402d800a 0x240c48a81ff0312 0xa441c283f105c2 0x1c002800f030a))))) (q (q (q (q (w 0x103c1684007805a 0xb84003813108ba 0xb42002c005003e 0x4fc1684007814a) (w 0x1600f8005005b 0x5f406a87d309fd 0x49c09284fe803f 0x6542c787fd003e)) (q (w 0xf7c45f89110a9a 0xc0c0401f830a 0x7c2334031810a 0xee0f682d08067) (w 0xb4201ec8830cf1 0x9fc35f404d8596 0x17e1f4888280b7 0x121c27182b306b9))) (q (q (w 0x75c16840618a3a 0x1a619f82d080cf 0xf2039c6c10cdd 0x1b5a01ec4e300c2) (w 0xcbc08f869300da 0x12441b8836f01a2 0x19e2036c1770e62 0x154211407f82aa)) (q (w 0x119a02ac013054e 0x126a044c5b50f82 0x34442b408d84a6 0x24e08e83ee811f) (w 0x33c0ab80470af9 0x9fc3ba404784fe 0x19e4127816a812f 0x55a051c6010b0e)))) (q (q (q (w 0x9fc3d940a584fa 0x55a056c60f0d56 0xb8422040b184fe 0x93c40140b381a2) (w 0x2de3988371043a 0x146a05cc30f062d 0x2b4262848910f6 0x146a056c11f0c1e)) (q (w 0x19642fe80bf82aa 0x1802060c64f08b6 0x33e33c866f017e 0x11041eb81a70091) (w 0x87c39185630cb6 0x8740ab80c50162 0x47c32c85fd0e5e 0x1934060845b0c2e))) (q (q (w 0xb4403b87468093 0x36622c861881ab 0x1872070c3710a35 0x364313835708ce) (w 0x114231806c81b3 0x1a14220832f011e 0x36422c860f043a 0x2fc2a3404588b6)) (q (w 0x2f4420406d8a76 0x17a406181e10afa 0x1cc419788570172 0x127c04c84590882) (w 0x47c124824f01ee 0x119c30140bd8cce 0x116422080b7011e 0x1140368077017a)))))) (q (q (q (q (q (w 0x5bc16880d9023e 0x116c067845b0092 0x3dc11587fe808b 0x47c10e855103b6) (w 0x191c313860f015a 0xeac0d4836280db 0x34415b884704c2 0xb8c1608441065e)) (q (w 0x1dc417831708b2 0x17dc168853d0646 0x23e024845b008a 0x110429d821d043d) (w 0x2b608f856508b2 0x11c41a81db0c21 0xb0419780b9056e 0x1dc22c86e70882))) (q (q (w 0x2b419188f105a2 0x124036808f023e 0x159a023c04508b6 0x6f40d4867b0e32) (w 0x171416080a30bca 0x1dc22c86e70882 0x180412782d10a8a 0x114023861b0cf2)) (q (w 0x1ab2022c04908b6 0x126022804782de 0x76c22a80970cb5 0x47c31686690a82) (w 0x1404e816f0c2e 0x12422d801d0c9a 0x35426e4049808a 0xe2c18c406d82de)))) (q (q (q (w 0xb4417184e500ee 0x117c454839b0976 0x1b400e849f01a2 0x244c26e8073065e) (w 0x2740b780291256 0x12402280050322 0x1b644e806e8053 0x1ce30a853d0abe)) (q (w 0x15c454877f0f19 0x6141a085650a7e 0x7410e8005013a 0xdb41628092811f) (w 0x1dc47880b9062e 0x47c168808f0646 0x74068830d00e6 0x6140b7832f08b6))) (q (q (w 0x140c68189013a 0x1ce0148049008a 0x24342a2806d0acd 0x12401480730c6a) (w 0x5bc0228185031a 0x5542204029822a 0x1261eb8362808b 0xaf2022c2e10089)) (q (w 0x164c078865d00ca 0x116422080d10316 0xb4443e820d0756 0x189c3078685043a) (w 0x182036c2ef0c8e 0x19432e406181a2 0x15f449d85fb016a 0x17dc4388611079a))))) (q (q (q (q (w 0x140427d84a100c2 0x1164220837107ca 0x21f416840618756 0x184047c20d00e7) (w 0x1c3c2c4406185de 0x110406889470bca 0xb4443e820d08b2 0x1874301849f043a)) (q (w 0xbbc22d806d00c2 0x18608a80290182 0x44c0f781a90a81 0x8744a4821f0b06) (w 0x5bc08c85fd0e5e 0x116c22c84410c2e 0x1b608a802900c2 0xe940a2834902a5))) (q (q (w 0x4641e0807d046e 0x21ba03ec0f305de 0x14e2049c17f02be 0x8c106832310fa) (w 0x1b4011c2ef0126 0x5bc01480610232 0xc4a023c04700c3 0x20c2036c2c50642)) (q (w 0x8341ec80030056 0xbbc03680f10d9a 0x140c28029008e 0x137448c82971212) (w 0xe08a816f00c2 0x150433483c30141 0x1840b781190096 0x23a015c0030052)))) (q (q (q (w 0x12c1e1802b05de 0x184001816f0232 0xdc401940038052 0x1104351824f0d02) (w 0xc22d860b08b2 0x7f423a88a08057 0x188a019c3c10486 0x6a42a640478006)) (q (w 0x1a8c12789490b1e 0x116422080470c16 0xc22d80290066 0x1dc107404b8056) (w 0x12e025811480c3 0x23e22d80030c15 0x1a9204bc24f0d45 0x34402380970bca))) (q (q (w 0x12c22c8441011e 0x20e2023c1150006 0x1a9425b843d04fe 0x25c35186231152) (w 0x74002809d01a2 0x11c0c2803308b6 0x7601480030056 0x61411c83630681)) (q (w 0x7600e81148053 0x12240db402b8c42 0x52a019c11f0dbe 0xab2023c4b5097e) (w 0x13dc24283e7075e 0xde40198065008e 0x119c34485cb06ee 0x874127815704f6)))))))) (q (q (q (q (q (q (q (w 0x47c2f680d70c12 0x1a7433f86530ce6 0x2d2019c01d0056 0x1324106833501b6) (w 0x55435c844103f6 0x35c304824f08ce 0xbac34e85ed028e 0x194c17780f30772)) (q (w 0x740b780330cfe 0x11e35b80e68067 0xce00e80330d31 0x13a4293843104cd) (w 0x9fc26584cd097e 0xfc08d81ae8097 0x2c4405804b0c0a 0x10f408f83b10966))) (q (q (w 0x210c339403f84fe 0x117401f86728097 0x9fc02583710882 0xfe00e869d087a) (w 0x231c0ba80f30991 0x188434f803f0ca6 0x19fc019801d0772 0x7434c4033803a)) (q (w 0x7434e40338066 0x12e0ed854a807f 0x182203ec24100f9 0x31c062844108ba) (w 0x15b2047c621023e 0x1f4339808f0096 0x194c1dc816f0fea 0x7434f86990c7a)))) (q (q (q (w 0x76201fc03f0066 0x1744111404b8786 0x20bc03b82e300de 0x19cc2b6854b0356) (w 0x20c46784c9118e 0xee412782550c12 0x17b4329869d08d6 0x9fc13286990c7a)) (q (w 0xfc34e843d0c42 0x1822019c01d0066 0xac403e403f86b2 0x1a74022867e80ef) (w 0x11600e86090066 0x10421d824b046d 0x9e43b0851d08f2 0x3444088343093a))) (q (q (w 0x1140c382e10882 0x18f4304811f049e 0x1a741ac86530ce6 0x1a7c00e80330056) (w 0x55401f4041803a 0xb8422080770cfe 0x5bc0a386530d32 0xcc020801d0d3a)) (q (w 0x21aa01fc01d0d3e 0xd64304824f0166 0xcc00e86730d3a 0x862020c03f0056) (w 0xa8c408811300ca 0x132c24c82e10882 0x1a741ac86090f8e 0x104329863d0d32))))) (q (q (q (q (w 0x74015803f04fe 0x209c037402b8066 0x152c31e858d0116 0x194c0c4818502de) (w 0xac00e81910cfe 0x1962019c44d0057 0xedc195403f91ee 0x63c053848c8083)) (q (w 0x245c03681eb0fbe 0x614078812f058a 0x1a02022c89505de 0xf14106401f803e) (w 0x20a410481fb0ee2 0x5cc40880650882 0x7a413584c50912 0xee410e841f0846))) (q (q (w 0x3c02a406d85de 0x2140ad40558012 0x85a018c2ef0062 0x1be042842505aa) (w 0x1f621288ed11a9 0x1bec02c80530db1 0x4f417a833880a7 0xc1c3e1400b8016)) (q (w 0xbbc11e841f105a 0x1f43aa86fa8107 0xbbc0798144810b 0x1e3c3b683028117) (w 0x24c045408f84c6 0x774168408b85de 0x28610882d08127 0xb42051c20505a1)))) (q (q (q (w 0xed416840ad8712 0x2ce3ee82d08163 0xb42010c02105a1 0x20bc16840ab8156) (w 0x2de39a82d0816b 0xb4205cc7b105a1 0x1ce416840bd915a 0x30649982d0817f)) (q (w 0xb42062c1cf05a1 0x109c16840c78df6 0x35626882d0819f 0xb4206bc47d05a1) (w 0x7cc16840db8372 0x39627c82d081c7 0xb42074c28105a1 0x23b416840ed9246))) (q (q (w 0x3ee08882d081e3 0xb4203cc07905a1 0x10c16840fd885e 0x3fe10a82d08087) (w 0xb42080c74f05a1 0xc4168405980b2 0x1b603682d08063 0xb42037c06f05a1)) (q (w 0x14c168407d80fa 0x18603082d080a7 0xb42042c08505a1 0x1404e408f811e) (w 0x41e3c58436813b 0x91a02ac2ab00a9 0x74c33a82c1065e 0xac2d7410b8186)))))) (q (q (q (q (q (w 0x44c3b08156821b 0x37c37b80b70332 0x55423380010d72 0x8fc310867f0f72) (w 0xaba06fc24f021a 0x61433f807d0102 0x37e08680df0103 0x1a72087c19905ad)) (q (w 0x2da06fc65301be 0x1c2088c0c30226 0x37c33f823f02aa 0x602038c10d0102) (w 0x1a7206fc07d0172 0x55a038c65300e2 0x16543af82030222 0x7a43c04111849e))) (q (q (w 0x5a08cc21901d6 0x61404f83f1009e 0x1f6c20e807a802f 0x239c2a4802701d6) (w 0x1ee402a88910d9e 0x3e2013c19d00fa 0x9a43c281e90426 0x12fc08c87d702ae)) (q (w 0x1d8424a84cb096a 0x7543dc856d004e 0x1c431080550ca6 0x684047404f821a) (w 0x239c05c807c80f7 0x1f632987b9033a 0x23e04281a30a95 0x125426584bf0232)))) (q (q (q (w 0x18f43dc807d050a 0x1c402786210ca6 0xc4042404f821a 0x6143dc80de8063) (w 0x13e329810d009e 0x39405480b909e9 0x1c4078855100a2 0x13e027802b0b6a)) (q (w 0x1b41e681130749 0xee4067805505de 0x1d6c046817080db 0x163403686c70ce6) (w 0x13c227800101a2 0x874068818b047e 0x194c22780010c42 0x13a036c23f009e))) (q (q (w 0x16bc03680718416 0x152a036c02f0cfe 0x1540878031033e 0xd4a018c65300da) (w 0x12ec3ce84e50eb6 0x32427888a90582 0xc42b68471049a 0x13c22780010416)) (q (w 0x1ee4310867f047e 0x194a018c06d0ca6 0x47c122406d8102 0x1dc2d7867310f6) (w 0x194c3108031030e 0x11a203bc23f0002 0x9c46482950246 0x8dc18f844300ee))))) (q (q (q (q (w 0x1fd407783ed03be 0x13c0c38653089e 0xee406780550062 0xd04320891c804f) (w 0x1de00b839101de 0x9c0c282010ca5 0x82c02a8031009e 0xe441494027809e)) (q (w 0x11b200bc077002e 0xc613f86730762 0xbbc0ba882b0419 0x1dc018869e80ef) (w 0xee4013867f0ca6 0x23bc05b40318c42 0x179426580c3097e 0xc2040c27f10a6))) (q (q (w 0xbe018806d005e 0x126c26082670d3d 0x47c10e802702e2 0x113c00040318ce6) (w 0x1dc2d7803101a2 0x13c1dc8027047e 0x23a018c6530c42 0xee4013808300fa)) (q (w 0xc63298031005e 0x61400dc01b0051 0x18f400d80fe80db 0xc40c2804f005e) (w 0x3bc14e401b8ca6 0x17840418101010a 0xc40c2801b0ca6 0xbc1dc8027009e)))) (q (q (q (w 0x1c8440e401b80e2 0xdc404440278532 0x862017c5b50b56 0xbc3dc806b0272) (w 0x15403984590002 0x3f2018c0f305de 0x40c25d404f8dc6 0x49405b80c31152)) (q (w 0x13c02c806b0336 0x408780f706f6 0x19ba027c1b1047e 0x38404d407180fe) (w 0x8fc0008071065e 0x17a40aa859280ef 0x4038832f00ee 0x2ec0524071847e))) (q (q (w 0x13c03886850b12 0x3640188001005e 0x116411f801b0006 0x55432c402f8036) (w 0x8fc01780010c9e 0x6a017c01b08b2 0x1cc025403188b2 0x334399404b85de)) (q (w 0x41eb82390aae 0x1ddc3e3404f8b6a 0xcbc02785b7020e 0x8fc000804b0b52) (w 0x2942bb404f8b6a 0x1694027808b116e 0xc2da87570b3e 0x8fc018802f0036))))))) (q (q (q (q (q (q (w 0x13c28c8052809f 0x14e30b801b005e 0x3240be81a10ac5 0x55c10181130186) (w 0x196412787230b06 0x4011825b00e3 0x1cec2e14023847e 0x1cca039c10511fe)) (q (w 0x16c064865b07ae 0x1cc32c803f0ac6 0x41402c864d065e 0x324150403f833a) (w 0x29202dc5670b0e 0x32405b85550226 0x139445340778186 0x22a410184bb0aaa))) (q (q (w 0x4440ea805b00ee 0x3242b9405b8102 0x1aac2c981d50406 0xfc038808100b6) (w 0x130c02086aa807f 0x1964197810f03aa 0xfc3c8824f0cf2 0x13c029821d0046)) (q (w 0xc4000802f0036 0x1ac2e14023847e 0x2400780130b46 0x8e00d80030046) (w 0x9aa017c04511a1 0x6cc26085050242 0x7a43658091096e 0x34c16180eb03a6)))) (q (q (q (w 0x17c04e889d043a 0x169400c802f0b52 0x137448c85ab06e2 0x16d43ab8023013a) (w 0xc2cb859f047e 0x143c01b40198036 0x16dc083827f01ba 0xf5c014402f8b6a)) (q (w 0x27402585a9005e 0x642d280ff0b4a 0x8c00d80030b3e 0x6644780588007) (w 0xc00c800d0c9d 0x3600d8023030a 0x61400180190c2d 0x142017c01b0046))) (q (q (w 0xdb444b805f0186 0xc644883d70fb2 0xc422a85990ac5 0x1964039825b0c9a) (w 0x170c20e80fa8063 0xfc40e68401068a 0x2c00c83c10fb2 0x64c2b1400b87fa)) (q (w 0x14005822300f6 0x23f2005c1850032 0xd610381db006a 0x39437180a90291) (w 0xde00288f900a2 0x115432d87cf0445 0x19341978037006a 0x196412780310016))))) (q (q (q (q (w 0xc00c800d005e 0x140c2801b047e 0xe02a8023013a 0xe00181150035) (w 0xe001844d0035 0x52005c06d01fd 0x3c00982a7016a 0x122004c00b0012)) (q (w 0xc34c400b8352 0x3e0aa8680801b 0x116400080138d46 0x5611f800d0006) (w 0x163c33a819d0ff1 0x140c06482a100be 0x8fc000824f0ade 0x1ee42f0801503aa))) (q (q (w 0x7435184590b62 0xc3118655001a 0x1a0200ac00d089a 0x16c40158191002e) (w 0x3cc08585d2802f 0x1ee403781810586 0x1954311821d002e 0xc00a8185013a)) (q (w 0x5e11c856e802b 0xc00680330b61 0x20422680968033 0x195435286230032) (w 0x6600a800d0006 0x19542d880090055 0x1d0c1614009803e 0x1ee406381810226)))) (q (q (q (w 0x188c13f821d0012 0x640c286550d4a 0x32001c003002a 0x16aa001c003022a) (w 0xac001859d008e 0x49415c806a8013 0x11fa006c0b70f72 0x563dc82ef0d6e)) (q (w 0x543aa80e70cfd 0xee4325845d001a 0xc24980d7016e 0x124a006c6990012) (w 0x34001800906b2 0x3600184928013 0xac001845b0b39 0x7c400640158012))) (q (q (w 0x2600480150f72 0x1144006c0030c11 0x242268009002b 0x5600a810c8013) (w 0x35c00480510a95 0x2634c8015001a 0xc00480330b39 0x2422d80030926)) (q (w 0xd04005891c8013 0x17f2005c18500ae 0xb4a001c0090006 0x884001c0030012) (w 0x3614480028013 0xa00ac1f70005 0x50400140198286 0x7609d80028037)))))) (q (q (q (q (q (w 0xa011c1310005 0x4b4001402b826e 0xc61388002805f 0xa019c2750005) (w 0xa3c001403584e6 0xfe13b8002806f 0xa01dc03b0005 0x9b4001404183ea)) (q (w 0x11e1468002808b 0xa024c28b0005 0xc54001404b84de 0x14639e8002809f) (w 0xa029c2250005 0x2cc00140558776 0x166055800280af 0xa02dc8a30005))) (q (q (w 0x1c0c001405f817a 0x1b60b6800280d7 0xa037c4490005 0x9400140718182) (w 0x1ce0628002804b 0xa03bc29b0005 0x115c001407b8852 0x1a6034800280fb)) (q (w 0xa03fc4610005 0x4d40014007800e 0x20e05780028103 0xa042c0e30005) (w 0xa0c001404d809a 0x22e07680028113 0xa046c1510005 0x1e4001402d805a)))) (q (q (q (w 0x23e065800280f3 0x162001c6f50005 0x1abc03b40598f36 0x17a048c6530d32) (w 0x111a023c011008e 0xbc0104045808a 0x8e41f583928043 0x140c28029053a)) (q (w 0x8b4199823a800b 0x4c30540298782 0x9404884590002 0x992009c025003e) (w 0x1a8c352824f087a 0x9e403d80290c16 0x24422c8035077e 0x45c1a1401f804a))) (q (q (w 0xc01a858f04f2 0x1cac00b82228007 0xc352843d0e1a 0xaec33a824f065e) (w 0x7c30586a30b62 0x9404884590002 0x20407f40038026 0x1840314017830a)) (q (w 0xf0c0468333014e 0x624186401f8122 0xefc00f802985ca 0x7e0c2809108b2) (w 0x7c002c0050051 0x4c0018041004a 0xc5c01c84168007 0x4e04982cd0d8a))))) (q (q (q (q (w 0x2441d680030116 0x19540488115004a 0x13b2001c03f004a 0x1b143b981c71076) (w 0x22c1138093059a 0x11200fc0150122 0xc00f8009002a 0x141c41f40298076)) (q (w 0x9c021885d0a26 0x93c21e85cf0d1a 0x1a8c2d882bb0d4a 0x5e403380290c16) (w 0x116400f80010012 0xc01d821b0122 0x9e00a8655002a 0x12014c0ad09b9))) (q (q (w 0x5e40338029002e 0xec048801f0012 0x540138655002a 0x1604881150006) (w 0x22404880b1008d 0x1272004c00500fa 0x10440504017807a 0x140048085003f)) (q (w 0xa8c30540098122 0x9e032889d0a6a 0x3a401980eb04f2 0x1404884590002) (w 0x22407a40298012 0xa432a403580fe 0x12448140098012 0x3ac03e8011113a)))) (q (q (q (w 0x1400480330112 0x1e02e80068053 0x1f400880870092 0xa4019808901d6) (w 0x240028003006a 0xe00280910162 0x24c0da804f0129 0x1402980910142)) (q (w 0xedc38240038006 0x16a42db878b0aee 0x1df424a40058f82 0x4007860a8013) (w 0x34400b8810801f 0x15240b4836d0132 0x4007830b088a 0xec08985b108b2))) (q (q (w 0x4c045801b0096 0x2440018015075a 0x19d43a48108801f 0x182c408849b0d4a) (w 0x3c008c2230b62 0x4c045802f0036 0x24422c80010d46 0xc0898015075a)) (q (w 0x3c2238010801f 0x4c045801b005e 0x44c04884590002 0xeb4001804b0076) (w 0x1164048400f802a 0x5400786548023 0x2e0058918801f 0x2c11181890b61))))))))) (q (q (q (q (w 0x244009808b005e 0x3c32a8015075a 0x24408a80150006 0x3e08a80908017) (w 0x6c00c81bb00d1 0xdc037401385de 0xbc01181c30606 0x36c0a68318802b)) (q (w 0xc402a808300b6 0x2c4036401780e2 0x5400b807f001a 0xc04880d50026) (w 0xa8c29d400d8016 0x1403b8065113a 0x9e400680110002 0x3a40098015002e))) (q (q (w 0x2c001809101aa 0x2c0358002800b 0x3400f8058801b 0x244001800b000a) (w 0x3a401380ea800b 0x15c13c84590002 0x1954048800b000a 0x76c0034001800a)) (q (w 0x8448c891d1206 0x3c000800b0006 0x244226809108b6 0xe03c81148003) (w 0x1600080910076 0x1e0e280730065 0x2e3dc80a30065 0x86c05081d30011)))) (q (q (q (w 0x1bc012849304f2 0x19540008005009a 0x14016808f0016 0x23e2004c0910002) (w 0x2fc33081c100a2 0x1c004818500ea 0x1407d802d011e 0x24408a80010122)) (q (w 0x140e58002800b 0x702002c0010122 0x74048803b01f6 0x1400180010056) (w 0x24422680010122 0xa94000c09108b6 0x1615380008007 0xc64003c62d0001))) (w 0x1a001c0050006 0x2001c003113a 0x30a7e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h95 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u120 := (R u56 Z2859 56)
  have u54 := (R u56 (R u55 (R u24 Z2863 24) 55) 56)
  have u52 := (R u56 (R u55 (R u24 Z2866 24) 55) 56)
  have u40 := (R u56 (R u55 (R u24 Z2869 24) 55) 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u56 (R u55 Z2808 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2811 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2814 55) 56) 63)
  have good : Claims4 f s2577759 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1072,Z2539,Z4040⟩,⟨Z344,Z1510,Z3325,(R Z4136 u53 53)⟩,⟨Z600,(R u98 Z1936 98),Z3764,Z600⟩,⟨(R (R Z775 u95 95) u111 111),Z2254,Z3948,(R (R Z775 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z126 65),Z1267,(R (R Z2748 u119 119) u125 125),(R Z4059 u51 51)⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1668 1) 34),Z3467,(R Z4159 u53 53)⟩,⟨Z637,Z2044,Z3864,Z637⟩,⟨Z810,(R (R Z2323 u111 111) u125 125),Z3967,Z810⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1363 u31 31) u59 59),Z2997,(R Z4094 u53 53)⟩,⟨(R Z510 u66 66),Z1746,Z3591,(R Z510 u66 66)⟩,⟨Z663,(R u34 Z2125 34),(R (R Z3906 u8 8) u39 39),Z663⟩,⟨(R u82 Z902 82),Z2358,Z3992,(R u82 Z902 82)⟩⟩,⟨⟨Z288,Z1447,(R (R (R Z3092 u52 52) u59 59) u64 64),Z4116⟩,⟨Z546,Z1850,Z3718,Z546⟩,⟨Z715,(R (R Z2196 u47 47) u59 59),Z3927,Z715⟩,⟨(R u82 Z998 82),Z2448,(R Z4021 u23 23),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1119 82),(R u98 (R u82 Z2583 82) 98),(R Z4044 u51 51)⟩,⟨Z383,Z1533,Z3337,(R Z4141 u51 51)⟩,⟨Z612,(R u98 Z1944 98),Z3823,Z612⟩,⟨(R u32 Z780 32),Z2261,Z3952,(R u32 Z780 32)⟩⟩,⟨⟨Z139,(R u18 Z1302 18),(R Z2800 u120 120),Z4064⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1694 65) 98),Z3496,Z4166⟩,⟨Z647,(R Z2060 u120 120),Z3875,Z647⟩,⟨Z818,(R (R Z2328 u111 111) u125 125),Z3971,Z818⟩⟩,⟨⟨(R u65 Z226 65),Z1394,Z3015,Z4102⟩,⟨Z522,Z1789,Z3613,Z522⟩,⟨Z669,(R u98 Z2151 98),(R Z3911 u8 8),Z669⟩,⟨(R u82 Z909 82),Z2363,Z4000,(R u82 Z909 82)⟩⟩,⟨⟨Z329,(R (R Z1471 u31 31) u61 61),(R Z3123 u128 128),Z4121⟩,⟨Z551,Z1881,Z3733,Z551⟩,⟨Z721,(R u123 Z2212 123),Z3931,Z721⟩,⟨Z1023,(R (R (R Z2460 u40 40) u47 47) u64 64),(R Z4025 u23 23),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1177 u88 88) u95 95) u119 119),(R u123 Z2635 123),Z4049⟩,⟨Z401,Z1545,Z3434,Z4148⟩,⟨Z617,Z1991,Z3840,Z617⟩,⟨(R u32 Z787 32),Z2268,Z3958,(R u32 Z787 32)⟩⟩,⟨⟨Z184,(R u82 Z1319 82),Z2922,Z4082⟩,⟨(R u65 Z450 65),(R u98 Z1731 98),Z3525,(R u65 Z450 65)⟩,⟨Z652,Z2094,(R Z3895 u8 8),Z652⟩,⟨(R u18 (R u1 Z838 1) 18),Z2332,(R Z3976 u53 53),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1404,(R u127 (R u123 Z3051 123) 127),(R Z4107 u39 39)⟩,⟨Z531,Z1796,Z3618,Z531⟩,⟨Z695,(R u98 Z2158 98),(R Z3916 u8 8),Z695⟩,⟨(R u82 (R Z916 u66 66) 82),Z2368,(R Z4008 u53 53),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z333,(R (R Z1495 u95 95) u125 125),(R (R Z3200 u61 61) u64 64),Z4126⟩,⟨Z560,Z1893,Z3741,Z560⟩,⟨(R (R Z747 u31 31) u47 47),Z2229,Z3937,(R (R Z747 u31 31) u47 47)⟩,⟨Z1053,(R (R Z2484 u111 111) u128 128),(R Z4031 u23 23),Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1181 u95 95) u119 119),(R Z2696 u120 120),Z4054⟩,⟨Z406,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3460,(R (R Z4153 u51 51) u53 53)⟩,⟨Z628,(R (R Z2010 u111 111) u119 119),Z3858,Z628⟩,⟨Z804,(R (R Z2300 u47 47) u61 61),Z3962,Z804⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1331 82),(R (R Z2938 u59 59) u61 61),Z4090⟩,⟨Z488,(R u98 Z1739 98),Z3575,Z488⟩,⟨Z657,Z2114,(R (R Z3900 u8 8) u23 23),Z657⟩,⟨(R u82 (R u65 Z864 65) 82),Z2345,(R Z3982 u23 23),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z244,Z1428,(R u127 (R u123 Z3061 123) 127),(R Z4112 u39 39)⟩,⟨Z542,(R u98 Z1836 98),Z3641,Z542⟩,⟨Z704,Z2174,Z3921,Z704⟩,⟨Z960,Z2374,Z4016,Z960⟩⟩,⟨⟨Z340,Z1500,(R (R Z3226 u125 125) u128 128),Z4131⟩,⟨Z588,Z1901,Z3759,Z588⟩,⟨(R Z771 u95 95),Z2240,Z3942,(R Z771 u95 95)⟩,⟨Z1065,Z2488,Z4036,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1074,(R u34 (R u18 Z2551 18) 34),Z4041⟩,⟨Z345,(R u32 Z1513 32),Z3327,Z4138⟩,⟨Z601,(R u98 Z1937 98),Z3765,Z601⟩,⟨(R (R Z776 u95 95) u111 111),Z2255,(R Z3949 u39 39),(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z127 65),Z1273,(R (R Z2752 u119 119) u125 125),(R Z4060 u53 53)⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1669 1) 34),Z3488,(R Z4160 u53 53)⟩,⟨Z638,Z2046,Z3866,Z638⟩,⟨Z812,(R (R Z2325 u111 111) u125 125),Z3968,Z812⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1364 u31 31) u59 59),Z3003,Z4097⟩,⟨Z512,Z1777,Z3593,Z512⟩,⟨Z664,(R u34 Z2132 34),(R Z3907 u8 8),Z664⟩,⟨(R u82 Z903 82),Z2359,(R Z3994 u39 39),(R u82 Z903 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1453,(R (R (R Z3093 u52 52) u59 59) u64 64),Z4117⟩,⟨Z547,Z1852,Z3719,Z547⟩,⟨Z718,(R u123 Z2204 123),(R Z3928 u39 39),Z718⟩,⟨(R u82 Z1000 82),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R Z4022 u23 23) u39 39),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1120 82),(R u98 (R u82 Z2586 82) 98),(R Z4045 u53 53)⟩,⟨Z386,Z1534,Z3339,(R Z4142 u51 51)⟩,⟨Z613,(R u98 Z1948 98),Z3833,Z613⟩,⟨Z781,Z2262,Z3954,Z781⟩⟩,⟨⟨Z172,(R u18 Z1305 18),(R Z2802 u120 120),(R Z4079 u39 39)⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1695 65) 98),Z3498,Z4167⟩,⟨Z648,(R Z2063 u120 120),Z3876,Z648⟩,⟨Z821,Z2329,Z3972,Z821⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1395 32),(R u127 (R u123 Z3045 123) 127),(R Z4103 u39 39)⟩,⟨Z524,Z1790,Z3614,Z524⟩,⟨Z670,(R u98 Z2152 98),(R (R Z3912 u8 8) u51 51),Z670⟩,⟨(R u82 Z910 82),Z2364,(R Z4005 u51 51),(R u82 Z910 82)⟩⟩,⟨⟨Z330,(R (R Z1473 u31 31) u61 61),Z3177,Z4122⟩,⟨Z555,Z1886,Z3735,Z555⟩,⟨Z722,(R Z2218 u111 111),Z3933,Z722⟩,⟨(R (R (R Z1046 u22 22) u23 23) u53 53),Z2472,(R Z4027 u23 23),(R (R (R Z1046 u22 22) u23 23) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1178 u88 88) u119 119),Z2636,Z4051⟩,⟨(R Z403 u88 88),Z1546,Z3439,Z4149⟩,⟨Z618,(R (R Z2005 u111 111) u119 119),Z3841,Z618⟩,⟨(R u32 Z789 32),Z2273,Z3959,(R u32 Z789 32)⟩⟩,⟨⟨Z185,(R u82 Z1325 82),(R (R Z2933 u59 59) u61 61),Z4083⟩,⟨Z455,(R u98 Z1735 98),Z3560,Z455⟩,⟨Z653,Z2097,(R Z3896 u8 8),Z653⟩,⟨(R u18 (R u1 Z840 1) 18),Z2333,Z3978,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1407 32),(R u127 (R u123 Z3055 123) 127),(R (R Z4108 u39 39) u51 51)⟩,⟨Z532,(R u98 Z1826 98),Z3619,Z532⟩,⟨Z700,(R u98 Z2160 98),(R Z3917 u8 8),Z700⟩,⟨Z917,Z2369,Z4012,Z917⟩⟩,⟨⟨Z334,(R (R Z1496 u95 95) u125 125),(R (R (R Z3201 u54 54) u61 61) u64 64),(R Z4127 u51 51)⟩,⟨Z562,Z1894,Z3746,Z562⟩,⟨(R (R Z748 u31 31) u47 47),Z2230,Z3938,(R (R Z748 u31 31) u47 47)⟩,⟨Z1058,(R (R Z2485 u111 111) u128 128),(R Z4032 u23 23),Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R Z2699 u120 120),Z4055⟩,⟨(R u1 Z415 1),Z1659,Z3462,(R Z4155 u51 51)⟩,⟨Z630,Z2039,Z3859,Z630⟩,⟨Z805,(R (R Z2302 u47 47) u61 61),(R Z3963 u23 23),Z805⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1332 82),Z2965,(R Z4091 u51 51)⟩,⟨Z497,(R u98 Z1740 98),Z3578,Z497⟩,⟨Z658,Z2115,(R Z3901 u8 8),Z658⟩,⟨(R u82 (R u65 Z866 65) 82),Z2355,Z3983,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z275,Z1436,(R u127 (R u123 Z3062 123) 127),(R Z4113 u39 39)⟩,⟨Z543,(R u98 Z1837 98),Z3666,Z543⟩,⟨Z706,(R (R Z2191 u47 47) u59 59),(R Z3922 u23 23),Z706⟩,⟨Z961,Z2375,(R Z4017 u23 23),Z961⟩⟩,⟨⟨Z341,(R u32 Z1501 32),(R (R Z3227 u125 125) u128 128),Z4132⟩,⟨Z590,Z1903,Z3760,Z590⟩,⟨(R Z772 u111 111),Z2242,(R Z3943 u23 23),(R Z772 u111 111)⟩,⟨Z1069,(R (R Z2511 u51 51) u53 53),Z4037,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1107 82),(R u34 (R u18 Z2561 18) 34),Z4042⟩,⟨Z346,(R u32 Z1516 32),Z3328,Z4139⟩,⟨Z607,(R u98 Z1942 98),Z3773,Z607⟩,⟨Z777,Z2256,Z3950,Z777⟩⟩,⟨⟨(R u65 Z128 65),Z1280,Z2787,Z4062⟩,⟨(R u65 Z440 65),(R u98 (R u65 Z1689 65) 98),Z3491,(R Z4161 u53 53)⟩,⟨Z645,Z2052,Z3873,Z645⟩,⟨Z814,(R (R Z2326 u111 111) u125 125),(R Z3969 u39 39),Z814⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1366 u31 31) u59 59),Z3010,Z4098⟩,⟨Z518,Z1778,Z3595,Z518⟩,⟨Z665,(R u98 Z2145 98),(R Z3908 u8 8),Z665⟩,⟨(R u82 Z906 82),Z2361,Z3995,(R u82 Z906 82)⟩⟩,⟨⟨Z300,(R (R Z1469 u31 31) u61 61),(R (R Z3094 u59 59) u64 64),(R Z4118 u51 51)⟩,⟨Z548,(R (R Z1875 u39 39) u53 53),Z3722,Z548⟩,⟨Z719,(R u123 Z2206 123),Z3929,Z719⟩,⟨(R u82 Z1010 82),(R (R Z2458 u47 47) u64 64),(R Z4023 u23 23),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1121 82),(R u98 (R u82 Z2587 82) 98),Z4047⟩,⟨Z392,Z1535,Z3341,(R Z4143 u53 53)⟩,⟨Z614,(R u98 Z1949 98),Z3835,Z614⟩,⟨(R u32 Z783 32),Z2266,(R Z3955 u51 51),(R u32 Z783 32)⟩⟩,⟨⟨Z173,(R u18 Z1306 18),(R Z2805 u120 120),(R Z4080 u39 39)⟩,⟨(R u65 Z447 65),(R u34 (R Z1729 u2 2) 34),Z3521,(R u65 Z447 65)⟩,⟨Z650,Z2064,Z3879,Z650⟩,⟨(R u18 (R u1 Z833 1) 18),Z2330,Z3974,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1400 32),(R u127 (R u123 Z3049 123) 127),(R Z4104 u39 39)⟩,⟨Z529,Z1791,Z3615,Z529⟩,⟨Z671,(R u98 Z2154 98),(R (R Z3913 u8 8) u53 53),Z671⟩,⟨(R u82 Z912 82),Z2365,(R Z4006 u51 51),(R u82 Z912 82)⟩⟩,⟨⟨Z331,Z1478,(R (R (R Z3198 u54 54) u61 61) u64 64),Z4123⟩,⟨Z556,Z1887,Z3737,Z556⟩,⟨Z723,Z2223,(R Z3934 u51 51),Z723⟩,⟨Z1051,(R (R Z2482 u111 111) u128 128),(R (R Z4028 u23 23) u51 51),Z1051⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1179 u88 88) u95 95) u119 119),(R u123 Z2640 123),Z4052⟩,⟨(R Z404 u88 88),(R Z1547 u96 96),Z3456,Z4150⟩,⟨Z621,(R (R Z2008 u111 111) u119 119),Z3842,Z621⟩,⟨(R u32 Z793 32),(R (R Z2297 u47 47) u61 61),Z3960,(R u32 Z793 32)⟩⟩,⟨⟨Z187,(R u82 Z1328 82),(R (R Z2934 u59 59) u61 61),Z4084⟩,⟨(R Z483 u2 2),(R u98 Z1736 98),Z3572,(R Z483 u2 2)⟩,⟨Z654,Z2103,(R Z3897 u8 8),Z654⟩,⟨(R u82 (R u65 Z859 65) 82),Z2337,Z3979,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1413 32),(R u127 (R u123 Z3056 123) 127),(R (R Z4109 u39 39) u53 53)⟩,⟨Z539,(R u98 Z1827 98),Z3620,Z539⟩,⟨Z701,(R u98 Z2161 98),Z3918,Z701⟩,⟨(R (R (R Z940 u20 20) u23 23) u51 51),Z2370,Z4013,(R (R (R Z940 u20 20) u23 23) u51 51)⟩⟩,⟨⟨Z335,(R (R Z1497 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R Z4128 u53 53)⟩,⟨Z564,Z1898,Z3756,Z564⟩,⟨(R (R Z749 u31 31) u47 47),Z2233,Z3939,(R (R Z749 u31 31) u47 47)⟩,⟨Z1063,(R (R Z2486 u111 111) u128 128),(R Z4033 u23 23),Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1248,Z2736,Z4056⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1663 1) 34),Z3463,(R Z4156 u51 51)⟩,⟨Z632,Z2041,Z3860,Z632⟩,⟨Z807,Z2309,Z3964,Z807⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1334 82),Z2966,(R Z4092 u51 51)⟩,⟨Z498,(R u98 Z1742 98),Z3579,Z498⟩,⟨Z659,Z2116,(R Z3902 u8 8),Z659⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2356,Z3984,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩⟩,⟨⟨Z282,Z1440,(R u127 (R u123 Z3063 123) 127),Z4114⟩,⟨Z544,(R u98 Z1838 98),Z3670,Z544⟩,⟨Z707,(R (R Z2193 u47 47) u59 59),Z3923,Z707⟩,⟨Z962,Z2380,(R Z4018 u23 23),Z962⟩⟩,⟨⟨Z342,(R u32 Z1503 32),Z3317,Z4134⟩,⟨Z594,(R u34 Z1910 34),Z3762,Z594⟩,⟨(R (R Z773 u95 95) u111 111),Z2250,Z3944,(R (R Z773 u95 95) u111 111)⟩,⟨Z1070,Z2525,(R Z4038 u39 39),Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1109 82),(R u98 (R u82 Z2577 82) 98),Z4043⟩,⟨Z348,Z1532,Z3333,Z4140⟩,⟨Z611,(R u98 Z1943 98),Z3774,Z611⟩,⟨Z778,Z2258,Z3951,Z778⟩⟩,⟨⟨(R u65 Z129 65),Z1285,Z2788,Z4063⟩,⟨(R u65 Z441 65),(R u98 (R u65 Z1692 65) 98),Z3493,Z4165⟩,⟨Z646,Z2055,Z3874,Z646⟩,⟨Z816,(R Z2327 u125 125),Z3970,Z816⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1367 u31 31) u59 59),Z3013,Z4100⟩,⟨Z519,Z1781,Z3596,Z519⟩,⟨Z666,(R u98 Z2148 98),(R Z3909 u8 8),Z666⟩,⟨(R u82 Z907 82),Z2362,Z3996,(R u82 Z907 82)⟩⟩,⟨⟨Z328,(R (R Z1470 u31 31) u61 61),(R (R (R Z3096 u52 52) u59 59) u64 64),(R Z4119 u53 53)⟩,⟨Z550,Z1880,Z3724,Z550⟩,⟨Z720,Z2211,Z3930,Z720⟩,⟨(R u82 Z1011 82),(R (R (R Z2459 u40 40) u47 47) u64 64),(R Z4024 u23 23),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1167,(R u123 Z2634 123),Z4048⟩,⟨(R Z400 u88 88),Z1536,Z3417,(R Z4144 u53 53)⟩,⟨Z616,Z1988,Z3837,Z616⟩,⟨Z784,Z2267,(R Z3956 u53 53),Z784⟩⟩,⟨⟨Z176,(R u82 Z1316 82),Z2912,Z4081⟩,⟨(R u65 Z449 65),(R u98 Z1730 98),Z3524,(R u65 Z449 65)⟩,⟨Z651,Z2076,Z3881,Z651⟩,⟨(R u18 (R u1 Z836 1) 18),Z2331,(R Z3975 u51 51),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1401 32),(R u127 (R u123 Z3050 123) 127),(R Z4105 u39 39)⟩,⟨Z530,Z1795,Z3616,Z530⟩,⟨Z694,(R u98 Z2157 98),(R Z3915 u8 8),Z694⟩,⟨(R u82 Z914 82),Z2367,(R Z4007 u53 53),(R u82 Z914 82)⟩⟩,⟨⟨Z332,Z1481,(R (R (R Z3199 u54 54) u61 61) u64 64),Z4124⟩,⟨Z557,Z1892,Z3739,Z557⟩,⟨Z724,Z2228,(R Z3935 u53 53),Z724⟩,⟨Z1052,(R Z2483 u111 111),(R (R Z4029 u23 23) u53 53),Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z2643 u119 119),(R Z4053 u39 39)⟩,⟨(R Z405 u88 88),(R Z1548 u96 96),Z3458,Z4152⟩,⟨Z622,(R (R Z2009 u111 111) u119 119),Z3854,Z622⟩,⟨(R u32 Z796 32),(R (R Z2299 u47 47) u61 61),Z3961,(R u32 Z796 32)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1329 82),(R (R Z2935 u59 59) u61 61),Z4086⟩,⟨Z486,(R u98 Z1737 98),Z3574,Z486⟩,⟨Z656,Z2112,(R Z3899 u8 8),Z656⟩,⟨(R u82 (R u65 Z862 65) 82),Z2339,Z3980,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1423,(R u127 (R u123 Z3057 123) 127),(R Z4111 u39 39)⟩,⟨Z541,(R u98 Z1829 98),Z3632,Z541⟩,⟨Z702,Z2170,Z3919,Z702⟩,⟨Z950,Z2371,Z4014,Z950⟩⟩,⟨⟨Z336,(R (R Z1499 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),Z4130⟩,⟨Z581,Z1900,Z3758,Z581⟩,⟨Z752,Z2235,Z3940,Z752⟩,⟨Z1064,(R Z2487 u128 128),Z4034,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1260,(R (R Z2747 u119 119) u125 125),Z4058⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1666 1) 34),Z3465,(R Z4157 u51 51)⟩,⟨Z634,Z2042,Z3861,Z634⟩,⟨Z808,Z2320,Z3965,Z808⟩⟩,⟨⟨(R u1 Z206 1),Z1341,Z2990,(R Z4093 u53 53)⟩,⟨(R Z509 u66 66),(R u98 (R Z1745 u66 66) 98),Z3589,(R Z509 u66 66)⟩,⟨Z660,Z2117,(R Z3905 u8 8),Z660⟩,⟨(R u82 Z901 82),Z2357,Z3991,(R u82 Z901 82)⟩⟩,⟨⟨Z287,(R Z1442 u96 96),Z3087,Z4115⟩,⟨Z545,(R u98 Z1840 98),Z3716,Z545⟩,⟨Z713,(R (R Z2195 u47 47) u59 59),Z3924,Z713⟩,⟨Z964,Z2435,(R Z4020 u23 23),Z964⟩⟩,⟨⟨Z343,(R u32 Z1504 32),Z3318,(R Z4135 u51 51)⟩,⟨Z599,(R u98 Z1932 98),Z3763,Z599⟩,⟨(R (R Z774 u95 95) u111 111),Z2253,Z3945,(R (R Z774 u95 95) u111 111)⟩,⟨Z1071,Z2538,Z4039,Z1071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
