import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2573951 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138552827412566) (lf 155655) (lf 155655)) (lf 88521223381137) (lf 15638012103) (lf 134156727894226)) (node (lf 25840603766799) (lf 3020251149) (lf 132505178546321) (lf 3522841)) (node (lf 30238650343447) (lf 7852204085) (lf 136904298930391) (lf 3473761)) (node (lf 102815008776331) (lf 12953542837) (lf 57731273252903) (lf 100066027552796))) (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 160532187676712) (lf 1679437) (lf 139104933028053)) (node (lf 96217938911371) (lf 11879702695) (lf 5973385299) (lf 3162411)) (node (lf 100615582834823) (lf 1396146674501730326) (lf 9150593986187843141784) (lf 3457393)) (node (lf 14832378013) (lf 864793395117523100) (lf 66527500755017) (lf 1294366))) (node (node (lf 110512261177481) (lf 127004935774343) (lf 1504246261309063238) (lf 1121530463204868280)) (node (lf 7674638256168252850316) (lf 106114751783081) (lf 1761367) (lf 3408193)) (node (lf 1253401) (lf 66524279136281) (lf 15101305037) (lf 3342715)) (node (lf 87421510402190) (lf 1745097) (lf 1639378441399271468) (lf 131953610063926))) (node (node (lf 11476787339) (lf 15637749927) (lf 62128917192781) (lf 3195139)) (node (lf 12013723795) (lf 1466419) (lf 66526426882133) (lf 3359055)) (node (lf 17044376608787) (lf 136901614280857) (lf 1585320401323098192) (lf 136349106503696)) (node (lf 53328528777233) (lf 1035945575865450695) (lf 1657386792527724592) (lf 1572928)))) (node (node (node (node (lf 1204363) (lf 133055940280416) (lf 1204363) (lf 1204363)) (lf 123705863938193) (lf 14027399305) (lf 1099011914909499570)) (node (lf 43432789794827) (lf 1450157) (lf 1728595) (lf 3440927)) (node (lf 47830836371475) (lf 12148170901) (lf 136903762043033) (lf 3309923)) (node (lf 12550627467) (lf 12550840477) (lf 15638257891) (lf 123155772080156))) (node (node (lf 11208417415) (lf 12081004712) (lf 14027432139) (lf 1135043461982617780)) (node (lf 113810124955783) (lf 792729753094504590) (lf 7852466261) (lf 3522863)) (node (lf 118208171532435) (lf 828762948696850582) (lf 14161633435) (lf 3277173)) (node (lf 1302559) (lf 35737953509409) (lf 136905372803303) (lf 100067235512366))) (node (node (lf 900812294652502150) (lf 1035927981531660455) (lf 13893198023) (lf 1024059)) (node (lf 1812111379) (lf 132504104607919) (lf 1540279456911376406) (lf 3522881)) (node (lf 119307280507029) (lf 94300641436780481642561560) (lf 14832803997) (lf 85771570872336)) (node (lf 35736342749213) (lf 47834058006599) (lf 139104127393965) (lf 113262180548666))) (node (node (lf 13624500363) (lf 12416524425) (lf 62128917192721) (lf 3293443)) (node (lf 14161436819) (lf 133603213615283) (lf 53332287348761) (lf 3539279)) (node (lf 32437673615371) (lf 136901614182553) (lf 123709890961617) (lf 100065759117336)) (node (lf 53330676293657) (lf 1035945575865442438) (lf 16175177905) (lf 117661569302606)))) (node (node (node (node (lf 1543626759) (lf 131956831289446) (lf 1543626759) (lf 1543626759)) (lf 123708011454617) (lf 8560262142083443769480) (lf 66528306159669)) (node (lf 87420906365067) (lf 1941677) (lf 133605092925651) (lf 3178789)) (node (lf 47832447049751) (lf 16443187381) (lf 136904298930377) (lf 3457383)) (node (lf 10477894764999764770828) (lf 16980074653) (lf 15638257831) (lf 136349911810076))) (node (node (lf 9740205152083657170950) (lf 56628540137479) (lf 14832771277) (lf 1693419988130267192)) (node (lf 7600842271574581174406) (lf 35737416622097) (lf 14832804051) (lf 3359031)) (node (lf 118209782210711) (lf 101167352037526) (lf 14765605018) (lf 3375481)) (node (lf 1288047087694561294) (lf 1441187618644951072) (lf 136905372803273) (lf 131953073193006))) (node (node (lf 5033287691) (lf 3288670247) (lf 1712209) (lf 8389566557)) (node (lf 3422773267) (lf 106114751733905) (lf 118211661586583) (lf 3227973)) (node (lf 119309428072601) (lf 106115288719529) (lf 139103322218709) (lf 102264245534736)) (node (lf 53328528793625) (lf 12027736550504451858438) (lf 1974479) (lf 1523770))) (node (node (lf 95118293082253) (lf 1400875) (lf 114912858284177) (lf 3482023)) (node (lf 86321931657363) (lf 133603213598867) (lf 53332287332377) (lf 3359063)) (node (lf 10671595675) (lf 1531963) (lf 123709823778976) (lf 117657945423896)) (node (lf 106113677910173) (lf 7047028807) (lf 7852679267) (lf 131955220676686)))) (node (node (node (node (lf 4764917767) (lf 1966192) (lf 4764917767) (lf 4764917767)) (lf 8265006124671624773784) (lf 113813212455051) (lf 136905641320661)) (node (lf 96216999387271) (lf 1360113478899417102) (lf 133605092909203) (lf 3326245)) (node (lf 118207768879251) (lf 31339772698647) (lf 9150593986187843240136) (lf 3244397)) (node (lf 10537361557) (lf 16980123821) (lf 15503777959) (lf 113260301500446))) (node (node (lf 92919001325703) (lf 100617059377319) (lf 14832738445) (lf 136905641107641)) (node (lf 97316511015049) (lf 62126769446953) (lf 16443449557) (lf 3522871)) (node (lf 7896026205551489900690) (lf 66524279136309) (lf 53332555767837) (lf 3506553)) (node (lf 720663361889681550) (lf 696393) (lf 1117024664621465768) (lf 117659958689846))) (node (node (lf 10403029131) (lf 7046897705) (lf 62127843434569) (lf 16980484317)) (node (lf 10403094675) (lf 8855301943827497320616) (lf 118761685827734) (lf 3162439)) (node (lf 7969822186296669536392) (lf 136901614297257) (lf 139103322218653) (lf 123154966773776)) (node (lf 18143888220177) (lf 118210990497927) (lf 1695919) (lf 113262583201856))) (node (node (lf 918828892453707914) (lf 102816082649227) (lf 123709085556881) (lf 3457297)) (node (lf 954862087519248530) (lf 1482805) (lf 123709622509781) (lf 3539287)) (node (lf 10537361547) (lf 12550824091) (lf 23757471843) (lf 131951596797976)) (node (lf 123705863954585) (lf 5973286921) (lf 63228563054643) (lf 126458199326806))))) (node (node (node (node (node (lf 141838208024582) (lf 126458870415456) (lf 141838208024582) (lf 141838208024582)) (lf 106113677893785) (lf 13490512009) (lf 134156727894194)) (node (lf 43432789811215) (lf 7315234859) (lf 132506252353681) (lf 3391773)) (node (lf 47830836387863) (lf 11363716797751741530132) (lf 123709622509721) (lf 3490145)) (node (lf 10671579275) (lf 12953542829) (lf 1612345848116297766) (lf 102265050841116))) (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (lf 1417385) (lf 7315497035) (lf 139104933028021)) (node (lf 113810124955787) (lf 96218744414351) (lf 6241820755) (lf 3359023)) (node (lf 118207768879239) (lf 1396146124410372118) (lf 9150593986187708924056) (lf 3482023)) (node (lf 121506572181645) (lf 1135009372759752860) (lf 66527500754985) (lf 131951999451166))) (node (node (lf 110512261243017) (lf 100617059360903) (lf 1504246261309063182) (lf 136904768684216)) (node (lf 7674638256168252850312) (lf 97318524493969) (lf 48934106488855) (lf 3440961)) (node (lf 84628054252200188107210772) (lf 66524816023605) (lf 16980386013) (lf 3416479)) (node (lf 1318945) (lf 1745101) (lf 139104396091597) (lf 136351656640566))) (node (node (lf 13624270987) (lf 12416589993) (lf 53331750395921) (lf 3219847)) (node (lf 14161207443) (lf 11289920815357093109778) (lf 48934106603545) (lf 3440975)) (node (lf 17044376608779) (lf 106115288604825) (lf 1585320401323098144) (lf 138548129792016)) (node (lf 53330676293661) (lf 963883583378350214) (lf 1657386792259289136) (lf 131954281152576)))) (node (node (node (node (lf 9799024774) (lf 136354475212896) (lf 9799024774) (lf 9799024774)) (lf 123708011454621) (lf 15638143177) (lf 133605831098546)) (node (lf 25840603750407) (lf 11879686285) (lf 47834460741651) (lf 3473695)) (node (lf 47832446984211) (lf 16443154611) (lf 136904298930389) (lf 3342691)) (node (lf 6862900449933387776138) (lf 16980074677) (lf 128108608643271) (lf 126454307012636))) (node (node (lf 13355901063) (lf 1368103) (lf 14832738507) (lf 2039929)) (node (lf 113811198828687) (lf 1450033) (lf 7852499029) (lf 3309875)) (node (lf 118209782145171) (lf 101167352135846) (lf 14765670602) (lf 3309941)) (node (lf 17044242358287) (lf 175926222979120) (lf 136904835915977) (lf 105564793733166))) (node (node (lf 900812294652559497) (lf 1035923583082487942) (lf 13893197967) (lf 942139)) (node (lf 3422724115) (lf 106114751766673) (lf 1540278906820018198) (lf 3547567)) (node (lf 101715631349911) (lf 106115288719541) (lf 16980353229) (lf 86871082516496)) (node (lf 53328528793629) (lf 56630687948871) (lf 131957301805228) (lf 117660227125306))) (node (node (lf 7453250302387237781643) (lf 15637881001) (lf 123709085573325) (lf 3326211)) (node (lf 29139004497941) (lf 102816619585683) (lf 66526426882121) (lf 3162451)) (node (lf 87421711769747) (lf 7084382990303170461848) (lf 123709890961569) (lf 102264782405656)) (node (lf 53330676293649) (lf 1646665) (lf 132507057660081) (lf 123159127523406)))) (node (node (node (node (lf 2617368583) (lf 133056342933606) (lf 2617368583) (lf 2617368583)) (lf 123708011454609) (lf 1663051) (lf 66528305913909)) (node (lf 96216999387275) (lf 1433647) (lf 16309199059) (lf 3195173)) (node (lf 47832446984199) (lf 1482901) (lf 123709622395033) (lf 3539303)) (node (lf 10478164982626875818004) (lf 12953493661) (lf 15504007367) (lf 100066161770526))) (node (node (lf 84122371432583) (lf 10846928735012546469894) (lf 15906513101) (lf 1693419988130136120)) (node (lf 82209907429036952849072140) (lf 62126769446959) (lf 16443416787) (lf 3424567)) (node (lf 118209782145159) (lf 100617260679318) (lf 120960373571738) (lf 3424633)) (node (lf 1288046537603203086) (lf 12953526449) (lf 136905372803241) (lf 102266795671606))) (node (node (lf 2885902347) (lf 3825541159) (lf 53331750412365) (lf 139104664527069)) (node (lf 5570256915) (lf 132504104607913) (lf 118761685926086) (lf 3260741)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 123709890928797) (lf 105562780467216)) (node (lf 35736342749201) (lf 118211393167559) (lf 1974447) (lf 131953878499386))) (node (node (lf 112710479126669) (lf 32438747488267) (lf 132506252353743) (lf 3514795)) (node (lf 99516339658901) (lf 837769598330101906) (lf 66526963769417) (lf 3424599)) (node (lf 102814874558611) (lf 3959840795) (lf 123709555343520) (lf 123155503644696)) (node (lf 123705863954589) (lf 4899528713) (lf 7852679251) (lf 136353267253326)))) (node (node (node (node (lf 4765048839) (lf 1982578) (lf 4765048839) (lf 4765048839)) (lf 8265006124671624773776) (lf 13758980235) (lf 136905641320629)) (node (lf 113809185431687) (lf 1360113478899384334) (lf 16309182611) (lf 3211559)) (node (lf 87421443301511) (lf 30239992635415) (lf 8265118743802991411352) (lf 3285391)) (node (lf 121506572230805) (lf 16980123805) (lf 1044962122311188646) (lf 117658348077086))) (node (node (lf 110511187370119) (lf 96218610196615) (lf 8707854109071898132620) (lf 136905574121688)) (node (lf 6493974569610265067656) (lf 62126769446929) (lf 14564368533) (lf 3326265)) (node (lf 7896026202252887867526) (lf 35737953558553) (lf 53332555702301) (lf 3539321)) (node (lf 87971601793174) (lf 696397) (lf 1080992019110232232) (lf 123157516910646))) (node (node (lf 11476770955) (lf 11879653543) (lf 62128917192783) (lf 139104597410012)) (node (lf 12013707411) (lf 8855234388183685070992) (lf 118211594469526) (lf 3211591)) (node (lf 7969822190145161576584) (lf 136901614297241) (lf 9298167940976408625308) (lf 126453501706256)) (node (lf 35736342732825) (lf 127008023109831) (lf 131956832059566) (lf 117660629778496))) (node (node (lf 918828892453732493) (lf 102266259734699) (lf 132505178579089) (lf 3326229)) (node (lf 1237015) (lf 3825639475) (lf 136903762043093) (lf 3318163)) (node (lf 12550643867) (lf 12550758555) (lf 1884387) (lf 136349643374616)) (node (lf 106113677910161) (lf 7047028745) (lf 134706483716307) (lf 1753174))))) (node (node (node (node (node (lf 1138823) (lf 1835104) (lf 1138823) (lf 1138823)) (lf 123705863938201) (lf 14564335817) (lf 134156727763122)) (node (lf 43433863553039) (lf 7315267629) (lf 8855446076609906966728) (lf 3359007)) (node (lf 47832447000599) (lf 12416622771) (lf 136903762043081) (lf 3514795)) (node (lf 12550660251) (lf 12953542813) (lf 1612345848116068390) (lf 105563585773596))) (node (node (lf 11208351879) (lf 1482921) (lf 6241787981) (lf 1117027414004367540)) (node (lf 113811198697611) (lf 11745452199) (lf 7852433491) (lf 3457327)) (node (lf 118209782161559) (lf 101717107957911) (lf 14832787659) (lf 3506545)) (node (lf 14832345237) (lf 1135012671294636188) (lf 66528037642281) (lf 136350046027806))) (node (node (lf 900803498022609030) (lf 127005875364007) (lf 1504246261309030414) (lf 1121530463204868280)) (node (lf 7674638256168252833928) (lf 132503030849705) (lf 1540279456911474758) (lf 3473729)) (node (lf 84628054252200188107210760) (lf 66524816023593) (lf 15101304989) (lf 3383707)) (node (lf 18144022470681) (lf 14228750536) (lf 139104396091565) (lf 138550679928886))) (node (node (lf 11476885643) (lf 11879653513) (lf 62128917192777) (lf 3260675)) (node (lf 12013756563) (lf 102816619602099) (lf 53332287348809) (lf 3457359)) (node (lf 32437673631771) (lf 136902151184553) (lf 1585320401323032608) (lf 85772107743256)) (node (lf 35736342700049) (lf 1035941177416278150) (lf 16175177961) (lf 136352327729216)))) (node (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 106113677861009) (lf 14564270217) (lf 2007157)) (node (lf 43432789794823) (lf 15906250925) (lf 1522279351851835410) (lf 3490079)) (node (lf 30238650327047) (lf 1515701) (lf 123709622493337) (lf 3359079)) (node (lf 15944730714125) (lf 12550774941) (lf 128108608643239) (lf 1277980))) (node (node (lf 13356032135) (lf 30239724216359) (lf 15906480331) (lf 66527500640313)) (node (lf 7600842263877932630150) (lf 35737416622125) (lf 7852433429) (lf 3326259)) (node (lf 100615985488007) (lf 101167352135830) (lf 120960373571738) (lf 3342709)) (node (lf 1288047087694594070) (lf 175926222979104) (lf 136904835915945) (lf 123156980039726))) (node (node (lf 1138699) (lf 1035927981128999046) (lf 13893165199) (lf 207816020082746)) (node (lf 1812127763) (lf 132504104607917) (lf 119311441748119) (lf 3178821)) (node (lf 119307817394327) (lf 101717107974297) (lf 14832738461) (lf 95667175669776)) (node (lf 18144022437905) (lf 47834057990151) (lf 138554371571884) (lf 123157785346106))) (node (node (lf 24740957888523) (lf 15637749897) (lf 114912858316945) (lf 3350935)) (node (lf 46731190542357) (lf 133603213631667) (lf 66526426882073) (lf 3277139)) (node (lf 87421711769739) (lf 9150449853405433594024) (lf 123709823844560) (lf 105563317338136)) (node (lf 88521357631641) (lf 5436416071) (lf 1085497268139327664) (lf 126457662455886)))) (node (node (node (node (lf 4764852231) (lf 136354877866086) (lf 4764852231) (lf 4764852231)) (lf 7084274890716363292816) (lf 181424519471114) (lf 13724936101522781667380)) (node (lf 113809185431691) (lf 26941189316623) (lf 16309215443) (lf 3260709)) (node (lf 87421443301523) (lf 2007221) (lf 136904298930329) (lf 3211625)) (node (lf 10805813403) (lf 16980123829) (lf 15504007335) (lf 102265185058846))) (node (node (lf 92918464454791) (lf 10847144907794660253702) (lf 14027432077) (lf 1693419987324829752)) (node (lf 82209907429036952849072136) (lf 62125695688721) (lf 14295916693) (lf 3473719)) (node (lf 6715326495144419672198) (lf 1515577) (lf 14094516378) (lf 3449251)) (node (lf 88521357615255) (lf 12953526433) (lf 132506789159081) (lf 105565330604086))) (node (node (lf 5033517067) (lf 3825606697) (lf 62127843434573) (lf 16980549869)) (node (lf 5570453523) (lf 132503030800529) (lf 972895731106496662) (lf 3293509)) (node (lf 7969714099905612644488) (lf 136902151184567) (lf 139103322218701) (lf 113259361976336)) (node (lf 53328528793617) (lf 113812943986823) (lf 1892559) (lf 136351925076026))) (node (node (lf 774704907479523466) (lf 1342104577746755594) (lf 123709085573265) (lf 3547567)) (node (lf 117108525703317) (lf 1089971177462849682) (lf 53332287234073) (lf 3473751)) (node (lf 10537361555) (lf 3959775259) (lf 1013430876934635680) (lf 126454038577176)) (node (lf 88521357598865) (lf 7047094345) (lf 7852679219) (lf 138552290541646)))) (node (node (node (node (lf 9597689991) (lf 2031736) (lf 9597689991) (lf 9597689991)) (lf 8265006124671490523280) (lf 13893197963) (lf 139104664576213)) (node (lf 96217938927759) (lf 1360112928808026126) (lf 1089988771796639890) (lf 3309863)) (node (lf 100615985504407) (lf 1396146674501828646) (lf 9150593986187843240088) (lf 3375473)) (node (lf 14832345243) (lf 16980025501) (lf 1908841) (lf 123155906297886))) (node (node (lf 92919001391241) (lf 100616656707719) (lf 1695823) (lf 136905574121656)) (node (lf 7674566190327676371080) (lf 106114751783085) (lf 16443482325) (lf 3350935)) (node (lf 7896026205551489900678) (lf 66524816023607) (lf 68725987057693) (lf 3187075)) (node (lf 87971601793166) (lf 178126521466952) (lf 1117024664621220008) (lf 126456051843126))) (node (node (lf 13624254603) (lf 12416524455) (lf 53331750412305) (lf 3162371)) (node (lf 14161191059) (lf 8855301943827497320592) (lf 1777753) (lf 3195211)) (node (lf 7969822190145161560200) (lf 106115288703129) (lf 1843297) (lf 1179664)) (node (lf 53328528777241) (lf 118211393151111) (lf 1657386792527921232) (lf 123158187999296))) (node (node (lf 1171471) (lf 95669055742090) (lf 132506252353737) (lf 3424537)) (node (lf 17044108140563) (lf 7852171315) (lf 119311441764505) (lf 3375457)) (node (lf 102815008776339) (lf 102816351084699) (lf 1982691) (lf 138548666662936)) (node (lf 123705863954577) (lf 14027399367) (lf 134706483716275) (lf 131955757547606))))) (node (node (node (node (node (lf 1204359) (lf 131956428636256) (lf 1204359) (lf 1204359)) (lf 106113677893777) (lf 15638077641) (lf 1099011914909499570)) (node (lf 25840603750411) (lf 1417387) (lf 8855378520966094717072) (lf 3408159)) (node (lf 30238650327059) (lf 1482931) (lf 119311441666201) (lf 3539297)) (node (lf 12550627475) (lf 16980123835) (lf 1612345298024710182) (lf 113260167282716))) (node (node (lf 13355835527) (lf 1482925) (lf 7315628109) (lf 1135041812513849524)) (node (lf 96217938911367) (lf 11745452175) (lf 6241853525) (lf 3506479)) (node (lf 100615985488019) (lf 100617327796375) (lf 14832787611) (lf 3539313)) (node (lf 8117288054694580748428) (lf 1581121) (lf 13282160193960348811304) (lf 138549069316126))) (node (node (lf 900812294115631238) (lf 127005875298439) (lf 1504245711217672206) (lf 1024115)) (node (lf 1204243) (lf 106114751783057) (lf 1540279456911474710) (lf 3506497)) (node (lf 101715094462613) (lf 66524816023577) (lf 16980353237) (lf 83572547584016)) (node (lf 18144022470673) (lf 1630279) (lf 132507057627309) (lf 105565599039546))) (node (node (lf 13624369291) (lf 15637815465) (lf 53331750363153) (lf 3285391)) (node (lf 14161240211) (lf 133602945179827) (lf 66526963769431) (lf 3490127)) (node (lf 32437673615379) (lf 136902151184537) (lf 1585320401054597152) (lf 86871619387416)) (node (lf 53328528744465) (lf 1035945575462789254) (lf 16175177937) (lf 138551351017536)))) (node (node (node (node (lf 2617319431) (lf 1884262) (lf 2617319431) (lf 2617319431)) (lf 123705863905425) (lf 15638012041) (lf 66528306159701)) (node (lf 43433863667727) (lf 1417357) (lf 14430150867) (lf 3522847)) (node (lf 47830836371463) (lf 12416622741) (lf 136903762026649) (lf 3424615)) (node (lf 51129237069845) (lf 16980074669) (lf 15638257863) (lf 131951865233436))) (node (node (lf 7305658333200028598407) (lf 56628540203047) (lf 13758980237) (lf 1693419988130267224)) (node (lf 7600842271574581174410) (lf 35737416622121) (lf 14564368595) (lf 3424565)) (node (lf 118208171532423) (lf 828762948696850582) (lf 14765670554) (lf 3252619)) (node (lf 1288047087694594062) (lf 175926222913568) (lf 128108608430249) (lf 1425454))) (node (node (lf 1812062219) (lf 1384489) (lf 936862535504150670) (lf 2072701)) (node (lf 5570224147) (lf 132503030833297) (lf 119311441649815) (lf 3195205)) (node (lf 119307280507017) (lf 136901614297269) (lf 16980353181) (lf 100065222246416)) (node (lf 35736342749209) (lf 12027736546106405347334) (lf 1974503) (lf 126456320278586))) (node (node (lf 86321394720907) (lf 8560118009301034123400) (lf 123709085573321) (lf 3449251)) (node (lf 10182981059645284720658) (lf 133602945163411) (lf 66526963769429) (lf 3342675)) (node (lf 102815008792731) (lf 9150449853405299277976) (lf 123709823844512) (lf 113259898847256)) (node (lf 88521357631633) (lf 5973286983) (lf 1990771) (lf 1687630)))) (node (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 8264866511433774596240) (lf 13893214411) (lf 139104933028083)) (node (lf 87420906365063) (lf 1360113478899417126) (lf 14430134419) (lf 3309861)) (node (lf 100615582834835) (lf 1499191) (lf 136903761928345) (lf 3309929)) (node (lf 121506840682651) (lf 12953428125) (lf 127008828350631) (lf 105563719991326))) (node (node (lf 110510650499207) (lf 10847144912192706764806) (lf 15906611405) (lf 136905641238745)) (node (lf 114908697059469) (lf 62126769446957) (lf 14832836821) (lf 3506487)) (node (lf 7895918115861830975622) (lf 35737953558581) (lf 1810525) (lf 3473785)) (node (lf 88521357582479) (lf 106115221553312) (lf 136904835670185) (lf 113261912113206))) (node (node (lf 9597722763) (lf 7046832169) (lf 53331750412361) (lf 16980549853)) (node (lf 10134659219) (lf 132504104607889) (lf 118761685926038) (lf 3342661)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 123709890863261) (lf 117657408552976)) (node (lf 53330676293663) (lf 127008023060679) (lf 1892527) (lf 138550948364346))) (node (node (lf 918828891648401546) (lf 102816082665643) (lf 132506252353741) (lf 3293449)) (node (lf 954862087250813074) (lf 1089973376486105234) (lf 66526963769369) (lf 3490135)) (node (lf 102814874558603) (lf 12550824107) (lf 1859683) (lf 1245208)) (node (lf 106113677910169) (lf 7047159881) (lf 7718199347) (lf 123159664394326)))) (node (node (node (node (lf 10134560903) (lf 2064508) (lf 10134560903) (lf 10134560903)) (lf 434217) (lf 113263389532298) (lf 139104664576181)) (node (lf 113810124972175) (lf 11879702699) (lf 1744981) (lf 3326247)) (node (lf 118208171548823) (lf 1396146674501828630) (lf 9150562459341049888920) (lf 3441009)) (node (lf 10805813389) (lf 16979959965) (lf 66528037642343) (lf 126454441230366))) (node (node (lf 110511187435657) (lf 127005875314855) (lf 44535523106831) (lf 136905573990584)) (node (lf 7674638247921714299016) (lf 97318524526737) (lf 14832803989) (lf 3375425)) (node (lf 7896026205551422750854) (lf 66524279136297) (lf 15101305045) (lf 3219847)) (node (lf 87971601760398) (lf 1679561) (lf 1941613) (lf 1490998))) (node (node (lf 10403045515) (lf 11342766217) (lf 62127843434513) (lf 3187075)) (node (lf 10403111059) (lf 8855301943827497287824) (lf 53332287348821) (lf 3342667)) (node (lf 1269787) (lf 136902151184565) (lf 53332555800657) (lf 131951059927056)) (node (lf 35736342732817) (lf 127008023044231) (lf 1657386792527921200) (lf 126456722931776))) (node (node (lf 17043571204103) (lf 102266125508746) (lf 123709085524113) (lf 3490073)) (node (lf 17044108140551) (lf 3825639445) (lf 123709622509769) (lf 3440993)) (node (lf 10671579283) (lf 102816283967642) (lf 1892455) (lf 86871887822876)) (node (lf 123708011454623) (lf 14564270279) (lf 134706483585203) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb63ac82b50f59 0x209615a82bb0f55 0x20943a682b30ea5 0x209622d84408e9b) (w 0x178a413c4050789 0x20414c48298e9a 0x1c363a2870c9057 0x1afc342c7450d09)) (q (w 0x202a417c1ad105b 0x1afa418c8030b3e 0x13dc3bc48338e8a 0x1b2241ac821100e) (w 0x19cc36346c98cea 0x1cca41bc68d0762 0x20ee36188398e6a 0x1cd438f483d8c62))) (q (q (w 0x19d439d471f8e66 0xf1241fc68f0c66 0x1d1435148418a0e 0x211634287309087) (w 0x211e39987350dfd 0x212e31988498ace 0x18ba426c1d70acd 0x1a1437e484f8b3e)) (q (w 0x1cc2429c1b110a3 0x1ccc31948558e8a 0x1d1437e47338cde 0x2166386873090af) (w 0x1a8a388c6710e21 0x215435846a39066 0x216e19a832c90ab 0x2a42ec4070b79)))) (q (q (q (w 0x10a4413485f80c6 0x218e3a2871c90c3 0x11b623684710789 0x1a3a432c0670015) (w 0x1cbc38c468f8cea 0x17061de85c10da2 0x1a2a368c2b30761 0xcb238cc6a50e46)) (q (w 0x8ac199472f81f6 0x21a609184d890cf 0x1d62414c59f1051 0x178a435c1d703a6) (w 0x1c741d885670c5a 0x2a436c6bf0dfa 0x7f40df486f85e2 0x21ce09881c090e3))) (q (q (w 0x18a243ac33d0639 0x1c7c2ef48778622 0x1afc1d645df8c6a 0x21e618282f28e3f) (w 0x1a5633386950441 0x21ee3ee85430fcd 0x218243ec2110add 0x14bc2b78571095e)) (q (w 0x1424321487f8a62 0x220e30b86049103 0x20b61d7882d0361 0x199e33386d30779) (w 0x15ca369c35d0451 0x9e400548858a26 0x222608f81be910f 0x6f2445c11f0375))))) (q (q (q (q (w 0x284005488d8156 0x22461b18228911f 0x1c0a449c35702a5 0x225e36388958e0a) (w 0xeda44cc7230dc9 0x11f42b9489b85a6 0x227e28b815c913b 0x1a9e35387050dcd)) (q (w 0xb4c373c3950451 0x1aca450c3b70512 0x21442b246b38cde 0x5d40bc800a9147) (w 0x229e33686d6914b 0xf12454c699077a 0x15542a888ab88de 0x22aa456c56f0ae6))) (q (q (w 0x21842b848ab8a82 0x11ac2b848af8ade 0x144c28683c50aaa 0x15441e248b1915a) (w 0xd8c36948b38aaa 0x152c20b85308da7 0x13f627e8840916b 0x1a92420c49509a5)) (q (w 0x1b1414d86a58ce2 0x22e6051800a916f 0x1eae3ec85d90f55 0x22c245dc46b0789) (w 0x143445d48bd8422 0x22fe2b785710a26 0x5fc460c1830015 0x23163a286b09187)))) (q (q (q (w 0x18ca463c8550641 0x231435f48c99076 0x1ada466c3211197 0x1a3419088cf8ce6) (w 0x15c4430852a91a3 0x1cd437948d38a86 0x132446bc68911ab 0x236e3a286f091b3)) (q (w 0x1acc34448dd8e62 0x1a34467832291bf 0x19d633a86a891c3 0x1324354c8d50dc5) (w 0x91419948e3888a 0x239e2a583c491cb 0x1eec3dc84e70f85 0x23ae46d86fc91d3))) (q (q (w 0x18fa339c6730d19 0x99c114468d8a12 0x23be130822891db 0x202a378c8330de1) (w 0x20ce3dd87dd067a 0x6f2478c2c10451 0x8a2479c1810146 0x60400542bd857a)) (q (w 0x23de36683bc91eb 0x19b6110866d0d31 0x60434cc17d0015 0x23ee05081bc91f3) (w 0x5f447ec1150375 0x240630b863e91ff 0x23ba15ec2c10579 0x23be31f86430c36)))))) (q (q (q (q (q (w 0x882481c3810451 0xeba331c6630d26 0x6140e04693912e 0x241e215841e920b) (w 0x604484c0a10381 0x243605581c09217 0x2a487c5d50af5 0x18b42c24911883a)) (q (w 0x244e30b86028c5b 0xeba48ac2eb0015 0x5fc0dd4917916e 0x246e0bf800a9233) (w 0x1bf43a2c7450dc1 0x15b248fc445123b 0x16c445983c508ee 0x248631f86430c42))) (q (q (w 0x1a2a491c6170c75 0x249e22289259132 0x8a2494c2390451 0xc54476492b8732) (w 0x23b6144863f0c86 0x24b61a8834b1255 0x145447648a19142 0x24be1a98211076e)) (q (w 0xc4c25f81a501f1 0xa84183832a9263 0x23640d842a1857a 0x24d606b89309267) (w 0x238e3cd88e30f31 0x161249bc41d0a55 0x20dc0d849398b3e 0x132422287e8906f)))) (q (q (q (w 0x19bc33886f30dca 0x238c0d886890d16 0x12fc0cd80f88cdf 0xc2407c419b81b2) (w 0xa6c38c81b08613 0x1e7c0b2878a8dcb 0xbac19646f38f9e 0x19c4390478b822e)) (q (w 0x24ee15883b091c7 0x14d249ec1ed0375 0x2ac483c52f120e 0x92612e8248927f) (w 0xf124a0c3dd005d 0x2a445c4943891e 0x251e1358410928b 0x23024a4c1290015))) (q (q (w 0x9f24a5c0df025e 0x253e1bf894d850e 0x18ca4a8c0611299 0x12ec07c495389ee) (w 0x207419e87e092ab 0xa6435183ae92af 0x197c32e800292b3 0x4b4093800a8cbb)) (q (w 0xc8442a86348cbf 0x256e258855a90ab 0x257619d833d0ef5 0x14d24afc1850a5d) (w 0x37c005496180d2 0x25961a0863292c7 0x161a4a9c34112a5 0x2a40df4967845e))))) (q (q (q (q (w 0xd040fb877292d3 0x25ae40583171066 0x18d24b6c33d0761 0x218c370496f8b3e) (w 0x19c633886c48dc3 0x218e12d82651281 0x1e5a338c6710e41 0x151c4734721867a)) (q (w 0x6ea4b8c52b11cf 0x232c18f497381c6 0x13524bbc3ad12eb 0x1d6226ac4fd0232) (w 0x14ba4bcc79d0102 0xc5432d497b830e 0x196c18a862492fb 0x12724c0c42d12ff))) (q (q (w 0xc2c17a49838966 0x17ae2f585ca930b 0x1baa4c3c22705e9 0x1b3636686eb8e7a) (w 0x22aa4c4c1ff0375 0x11cc2b648ab8a7e 0x2636053800a9317 0x1ec63d882b10ebd)) (q (w 0x1ec24c7c2930566 0x9c41bf47b18e9a 0x264e1a087e49323 0x135c4cac3ff07c9) (w 0xf4c26c499789b6 0x14d24cdc4ff1333 0x1cd4387499d892a 0x267e17b832c8e1f)))) (q (q (q (w 0x18c24d0c5410789 0xb426d48c7918e 0x12dc1e249a38052 0x94016844e934b) (w 0x26a620b83c4934f 0xf124d5c429083d 0xf124d6c4b9081a 0x136a4d7c4f909fe)) (q (w 0x7cc2b849b187ba 0x26d628883c49367 0x18ec32183110c4d 0x26e629f89a0936f) (w 0x172a4ddc4ed0c65 0x26fe32d89bd8522 0xb7616f822305b9 0xdaa16fc2e106fd))) (q (q (w 0x9ac2dd49c184c6 0x190a4e1c63b0c7e 0x11bc45d49c584ce 0x271e12e824a9177) (w 0x272e19989c9865a 0xbca4e6c30d076d 0x175c2bd49cf860e 0x274e18a862893a3)) (q (w 0x274430149d58cae 0x276623e83c493af 0x180a4edc0910379 0xbb419949dd8aee) (w 0x15cc218856e93bf 0xefc1e1851f13c3 0x2796176837e93c7 0xeda454c8a90441))))))) (q (q (q (q (q (q (w 0x173c2bd49e78512 0x15c4202856e93d3 0x27b625c865a93d7 0x27be23b85e7078a) (w 0xe924f8c5b70c75 0xf124f9c657062a 0xffc1f149f58082 0x27de349856287c7)) (q (w 0x1c924fcc4690acd 0x125426b47258e0a 0x21a627e886893f7 0x14bc4fec4bd0c01) (w 0x7e447f49ff8926 0x280e27485629403 0x9ae31d826b0c7d 0x281626d83ff09ad))) (q (q (w 0x1ea63d480810e9d 0x281e0d688d7098d 0x6b4504c8510ac5 0x282e295815f0a6e) (w 0x283629a842b0a5d 0x283e07283790315 0x182a508c1030359 0x11e42b84a1385da)) (q (w 0xa4432d4a158426 0x14ac033841e942f 0x237c0d84a198a5e 0x17fc3124a1b863e) (w 0x23241d64a1d8616 0x15bc1048486943f 0x28861e183c10ada 0x159a511c4370b99)))) (q (q (q (w 0x289e2648a2591d6 0x28a6289850d0789 0x27624dac50b1369 0x21442b349d988ee) (w 0x20c22e81af1457 0x28be0b281ac945b 0x167c27b88490c69 0x40c27488d89093)) (q (w 0x71c3b24a119422 0xf6c26d4a318e8e 0x28d60fa81be9467 0x180a381c7250e05) (w 0x5c40de472585da 0x159c48e8440946f 0x233e46786f69473 0x6c251dc8df063d))) (q (q (w 0x6b251ec4c711ae 0x23640d64a3f9456 0x92a520c11111b3 0xcd450f4a4384b6) (w 0x291e1ab8330948b 0x1b5c1de4a49847a 0x1ac642b86b08daf 0x215e08281e9144d)) (q (w 0xeb237bc7050ded 0x29363838a4b8d92 0x293e0e0814d0379 0x6f235cc6cb0d71) (w 0xac26b4a5180c6 0xd405f4a5389a6 0x294c1f284d294ab 0x296642881ae94af))))) (q (q (q (q (w 0x15b252dc45b0bc1 0xa41254a5d8a02 0x6b252fc32b065a 0x10cc2b64a618222) (w 0x1bec3954a63886e 0x29961de86150daa 0x299e37f88d5098d 0x18ea534c3510655)) (q (w 0x185c32d4a6b8b52 0x29be13085ba94db 0x18a236ac6d50779 0x29c6300860b0616) (w 0x229e1de88a70d3d 0x1702539c1ff13c1 0x211c3174285850a 0x29d62808a568b83))) (q (q (w 0x159253bc0970015 0xef253cc443123a 0x14aa366c48d0d9a 0x62429a4a7b896e) (w 0x29fe088831e94fb 0xeb2540ca4d0ac5 0x196a541c6351076 0x2a1e30e8a858aa2)) (q (w 0x196a544c0e10375 0xf2c4124a8b9166 0x2a3e1ed84d2951b 0xec2548c347143d) (w 0x249c0d74a938676 0x36c18449278106 0xc261d387b081b7 0x29223d8c4bd13a9)))) (q (q (q (w 0x154c51049d58242 0x15a62b489ee9443 0xa42bc4e910ad 0x19ac00146698cd2) (w 0x198633080028cd7 0x882001c6650005 0x1a5c11046658d22 0xc0e35783028443)) (q (w 0x19321dec6cf0779 0x1d0c341464d8e82 0x19f639a867c8d07 0x19e2181c7350605) (w 0x1c1433f46798e46 0x1a0636586808cff 0x1a82348c73d0db1 0x1cfc36e46978e7a))) (q (q (w 0x198639f86608d43 0xa1dec73f0779 0x1bec33b40038e36 0x19a637d86688cef) (w 0x19ea357c6fb0da9 0x1af434f467b8d7a 0x1ab635e86ac8d3f 0x19aa35dc6bd0d75)) (q (w 0x12cc50e466b8d7a 0x17ae21985ea8d7b 0x15a2150c3b30541 0x754516447d88fa) (w 0x1b2e0e88a108ad3 0x22a2010c0210495 0x4ea2d0c5a10b46 0x39c4a745a38046)))))) (q (q (q (q (q (w 0x1b241d746cf8012 0x1b6633486aa8dab 0x131a36ec41b0a61 0x147a37dc63311ba) (w 0x1ae418f470583f2 0x1c8e25889fc8e37 0x1cd630184b30c15 0x111c39ec925035d)) (q (w 0x1d064de8a848e7f 0x69c06b831301ed 0x8242b840f78376 0x22a62ab84790e87) (w 0x18d246ec06104f9 0x8a241dc3b11076 0x1cf422142cd859a 0x26f6041845f0e7b))) (q (q (w 0xcb24eec2e113b9 0xcaa4f7c2ef024e 0x4cc005458d8b1a 0x2a4fec4db0256) (w 0x25344f24a1187be 0x1254214852a929b 0x281a50ec54114ba 0xf7c26d4a2d8206)) (q (w 0x1bee08286fa9493 0x2a161af83650451 0x1b862ee86e10881 0x1bea54ac105098d) (w 0xb4c11446fb8682 0x40c0e68a3c952f 0x292c37c4a9989da 0x198c38a85a69537)))) (q (q (q (w 0x1c5604b81be8cc7 0xb6a54ec3930451 0xeb216dc3b70512 0x18844df4a9f866a) (w 0x2a8e0af85309543 0x14aa552c6210cb5 0x178a553c4890826 0x136a554c3b10ce2)) (q (w 0x18743004aab804e 0x2abe0f189f6955b 0x1312558c2890451 0x541e84ab391d6) (w 0x2ad608f84d687a3 0x27b2448c891076d 0xeb24f6c97f096e 0xf442204ab783d2))) (q (q (w 0xc0430a43d18886 0x124430043018c6a 0xc043174ab98c3a 0x2aee30f86028603) (w 0x110402880110cd5 0x33c2464011888a 0x1bba55ec4c50992 0x1324067848d0022)) (q (w 0xb9c11440cf898a 0x2afe071800a8ddf 0x2b061ca82d10451 0x111422080510829) (w 0x10be21780bc80a3 0xa12524c1331491 0x167c2ee85e3084e 0x2b0e44b8562850b))))) (q (q (q (q (w 0x9f2562c0db02b1 0x1812563c37f071e 0x299c2b14ac98cae 0x2b2e2bd8a1294cf) (w 0xdfc566c30705e9 0x228e45181ac959f 0x2a568c25d0451 0x1272569c1230232)) (q (w 0xcb256ac53101ce 0x27642b84ad781ca 0x2b6e24484c495b3 0x572367c0e90d9d) (w 0x14c249ac15b126a 0x240738add883e 0x2b4256fca19093a 0xbb41954ad1861a))) (q (q (w 0x57406b80f895c3 0xe3c11440d782b6 0x15342a483c495c7 0xb5e16b83b68a93) (w 0x196a49ac3671269 0xc1417b4ae58b86 0x91c182c3330662 0x13ec1e24ae7825a)) (q (w 0x143c1e24ae98a0a 0xd9c1db4aeb8a2e 0x12dc218882695db 0x2b5656a852a904f) (w 0x190a577c30d0451 0x5d42974af186ce 0x188c1a7863c95e7 0x7440818a2695eb)))) (q (q (q (w 0xf0420389b695ef 0x2be61758332936f 0x8a257dc3150c4d 0xd643214afd86b2) (w 0x56a580c5ad15ff 0x10ac52e4b03807a 0x239c5364b058852 0x171c16785ec960f)) (q (w 0x171e44b8566859f 0x10de21b842d0a55 0x2ba2584c54b14d9 0xf12585c495086e) (w 0x14dc55144318862 0x186c1748604961b 0x2ba45858b08961f 0x2c2e03880ba9613))) (q (q (w 0x2c461e285c314d9 0x2bba589c49311ce 0xbb452f4aef8522 0x2c5e0028134962b) (w 0x2c6604f81ef0379 0x2b5258dc2670b75 0x18844e14b1d882e 0x16a41254b1f8782)) (q (w 0x13a454a4b218b66 0x2a8655083c4952b 0x18ea591c3c31639 0x2a941e24b25880e) (w 0xcd43204aa591ce 0x2c9e08d800a8c83 0x14c2594c7030bc1 0x641e74b2b8a92)))))))) (q (q (q (q (q (q (q (w 0x158a00cc4c7098a 0xb2c5604847908e 0xe643734ac1876e 0x2cbe1068ac0965b) (w 0xae615b82b90cd9 0x2692598c1110361 0x11442b04b338856 0x2cde072852e966b)) (q (w 0x2ce624c812b09ad 0x124459dc6190c01 0x126c0c38534967b 0x2d0624c84d6967f) (w 0x2d0e1df83c30a31 0xdfa5a2c60d0c09 0xde42974b4785e2 0x187424986091693))) (q (q (w 0x2d2e357872a8c13 0x17745a6c7030acd 0x2d462738566969f 0x2bca023c0b9008d) (w 0x37c5194af38936 0x17042b34a3381ce 0xf0c2e1897e8b83 0x2d561b4864296a7)) (q (w 0x1c0c2f14b578b5a 0x6ea381c46913f2 0x150456a4b59824e 0xf125adc9b50a02) (w 0x209c31d4b5d897a 0x14444594b5f8cb6 0x286a5b0c5730ae2 0x11ac4da4b638202)))) (q (q (q (w 0x2d9e0c5852e96cb 0x262a5b4c3650c85 0x12e43134b6b8a86 0x27e25b7c63d16db) (w 0x6fa594c4691652 0x2e416d4b71823a 0x2e60ad81bf04ca 0x13625b9c029157d)) (q (w 0x17c42bc4b7587ba 0x2dde048800a8be3 0x1f0a5bcc53d13ed 0xffc4734b7b868e) (w 0x2dfe32487b296fb 0x2e0627b83471501 0x19aa5c1c6a30531 0xf125c2c16702d2))) (q (q (w 0x8825c3c5570aa6 0x14d2157c2ad055e 0xc1c1bf4b89830a 0x2e3651482149717) (w 0x2e3e25c84af0c01 0x2682475c8eb1099 0x39c29549a1896e 0x40c4994b918a62)) (q (w 0x2e4e0f981bc9267 0x14dc2b14b9582de 0x2ac050841e972f 0x9bc1144b998382) (w 0x2e7607189069737 0x110a5cfc9eb0a3d 0xf042904ba1923a 0x2d2c180451d8a3a))))) (q (q (q (q (w 0x148623a85708603 0xb445a5c363076d 0x2a761cb8a9c9747 0x20ee159859f1075) (w 0x216631a88590b09 0x2e96174861b0c05 0x240a5d3c1fb076d 0x196451149038706)) (q (w 0x69c14780769447 0xb8c324861480ef 0x1aae17e86ab0e56 0x1dfa5d4c05f0015) (w 0x26c2274bab83c2 0x239c2974bad87ba 0x2ec62bd860a975f 0x3845d9c9370015))) (q (q (w 0x2ede0ba800a976b 0x2ee6094817f0381 0xa245ddc3070749 0x2efe193837e977b) (w 0x2a466c8cd0761 0x3840054bc1825e 0x14c425884309787 0xc2c17944318a6a)) (q (w 0x24625e2c60b0c02 0x125c4cb49198252 0x2f2624a860a978f 0x1254300830b0c15) (w 0x2f2c179860a9797 0x9e45674bcd892a 0x233619d88cc979f 0x13625e8c1df075d)))) (q (q (q (w 0x2f4e1ee89b1095e 0x6f25eac1290375 0xf5c1e24bd78306 0x89412e899e97b3) (w 0xb7a4cfc3050496 0xb7e14b832304e2 0x2a4a332c6970cc9 0x1a8c14b46978566)) (q (w 0x26664cc83c48d47 0x2a4e35f88c50639 0x9ac18683b506d5 0x195c57d4bdb8c7e) (w 0x135c013899495f7 0xeb43f0499589b6 0x267c012830497bb 0x267e45a83c4860b))) (q (q (w 0x2f7e0bf80e30381 0x2f860b8854f0a61 0x29f424e84b10a61 0x4ea5f2c41d17c7) (w 0x213a5f3c0050012 0x4b45e14be98c1a 0x12725f5c3310656 0x15ec3014bed8962)) (q (w 0x175424e89f317df 0x14c425881ed03ee 0x2420e8a7d17ce 0x7041bf828704fa) (w 0x8bc4014bf1830a 0x2fd6367800a97e7 0x2fde1e28493175d 0xf9a14bc22b052d)))))) (q (q (q (q (q (w 0xffc1f34bf98802 0x249e22f892697f7 0x2ff6042808f0e95 0x2ff43cc80810ea9) (w 0x2ffe22f85e297fb 0x1eea5a7c45b169d 0x2e842b34bf397e6 0x4442634ba188b6)) (q (w 0x1e5c0ea87529803 0x5943c34c038fba 0x158a602c7c90f32 0x44450d4c078a7a) (w 0x302e22d84429813 0x30363ec808f0f2d 0x6fa607c18506fd 0x23f2608c11b014e))) (q (q (w 0x175c12648fd82fe 0xe0c114424d8552 0x2636050898c9827 0x21da447c88f0379) (w 0x70260ac6030e6a 0x6fa60bc11502fa 0x18ca60ccab502a2 0x2ac1254c1b908e)) (q (w 0x1f6a60ec1bf12d2 0x1c5260fc7df0796 0x24742b34c2183ea 0x308e01d8154923b) (w 0x166a612c0e50665 0xda41144c278afa 0x98c12e82a89853 0x117423487f09857)))) (q (q (q (w 0x30be47c87cc985b 0x1eba60cc11d1831 0x175c4cb4c3184ee 0x5f60be8bd49867) (w 0x4bc5eac0a70381 0x125c49f8bb8986b 0x24fe0c28c350016 0x90c1994bb984f2)) (q (w 0x29de0488a76986f 0x70261cc35f0451 0x30f65e18c3b815a 0xd2e1a8834b0451) (w 0xdfa61fc4f70eed 0x2e3c5384c4185ea 0x31161e587b69887 0xe40ad895502a5))) (q (q (w 0x9940a949558236 0x244b9890684cb 0x311e1b283b692e7 0x312626b8a530269) (w 0x8ec625c0990551 0x11fc1e24c4d8586 0x102c5374c4f88f2 0x190a628c63d0c7e)) (q (w 0x189c25c83c114de 0x3c0184a6f98a2 0x19dc110400f87f2 0x2cc05a8281001e) (w 0xc622d8564801f 0x62a05ac6930acd 0x27642b6428180ce 0x19de24083c487f3))))) (q (q (q (q (w 0x16f2629c17b0a5d 0x1a9c14d45bd8816 0x1bee27686fa8d4f 0x16ea62ac5ab0789) (w 0x1da262bc5d10baa 0xeda62cc7c309da 0x4b400542a18542 0x31761aa864298b7)) (q (w 0x317e27384ed0ee5 0x317c3bd84e91015 0x1fdc27b877098c3 0x318e1a883b68fef) (w 0x30945ac4c658582 0x101c5ae4c25824e 0x190c2b989e10ade 0xf0c2434b5d8c7e))) (q (q (w 0x1fdc3ff4c678782 0x4ac0054c6998c2 0x150420d852c98d7 0x134c2008a5698db) (w 0x2014274877698df 0x38417b4c718ff6 0x2272639c3310656 0x190a63ac3bf1452)) (q (w 0x1d7263bc4d30802 0xf2c5134c7988ba 0x1d2c0f5879c98f7 0x116c3db486b90d6) (w 0x151443f4c7d8f82 0x32064d7857298ff 0x2682641c45b0acd 0xf0c28d4c8589fe)))) (q (q (q (w 0xa342f54c87877e 0x17ae25e8afa851b 0x2e8a435c86b1805 0x317c3fb4afb841a) (w 0xb3e23d82ce8fef 0x3082355c5f50d55 0x4cc61b4ba38236 0x30862828c769807)) (q (w 0x2bda573c00715cd 0x78c5bc4af789d2 0x2556112895496f3 0x18224b9c17f12e5) (w 0x142c5ad46098a8e 0x2bc00280b08a17 0x4e4003813c815f 0x4e62ec8c328163))) (q (q (w 0x255209ec009179d 0x7a45c04955800e 0x1174042844496b7 0xe043144b818796) (w 0x18a43014bcf870e 0x8c5554c338e6a 0x14003818a9557 0x317e29b852e986f)) (q (w 0x9fa63bc9a30551 0x174c3d74c8980d2 0x323601183309917 0x2d6257ec34f15f9) (w 0x7743c24c8f82d6 0x49c56b8b589923 0x324e4c681be95af 0x278c2b889a50ae5))))))) (q (q (q (q (q (q (w 0x325e1e587ee992b 0x32665fb88e70db9 0x180a64dc11d0375 0x90c0054c9d8b2a) (w 0xc5431e4c9f97d6 0x1d6422f87ea9943 0x21c604e88709947 0x329631e830b0659)) (q (w 0x329e407859f1039 0x1ac296843900f5 0x10e606f813480f7 0xcb20b9c1730015) (w 0xbb460a4ca9824a 0x30cc11f857a9957 0x32be2ce859a995b 0x32c658a825b15c1))) (q (q (w 0x8a21a5c3830695 0x12cc3134cb385ca 0x32de62c87b8996b 0x180265cc59f0c61) (w 0x12545294cbb892a 0x58c0b0866a997b 0xdfc1c68cb2997f 0xb2c1688cb29983)) (q (w 0x2b84014832c9987 0x32cc1964cc585da 0x2692663c029047a 0x332626b84db07fe) (w 0x3232635cc0318d5 0x10143214c8d804a 0x145409b4ccb880e 0xb943134ccd8a02)))) (q (q (q (w 0x16b4114462785da 0x2b8e1c58ae2999f 0x2a668c38f1251 0x122462f4cd3991a) (w 0xcc411f8cb298bf 0x11442224cd5865a 0x2dbe5b78c5c99af 0x33a66cc3cb0f31)) (q (w 0x2db432140cf8796 0x8441db4b6d8c7a 0x41442a4cdb86c6 0x18f242ac34109da) (w 0x30e631e8c3906ca 0x267266ec3150e49 0xeaa032c06500d2 0x1afc1d74cdf916e))) (q (q (w 0x1fb411787b699c3 0x339630b863c99c7 0x206c673c64b0fa1 0x16cc672838719d3) (w 0xf2c3654ceb965a 0x2a1467546cb8fde 0x204e325881299d7 0x1dc608881010ee1)) (q (w 0x1d1a675c39919d5 0x33b63c681e103ba 0x1ee2677c4f71039 0x1dc63b887690206) (w 0x7443ac47b98f42 0x2043d04cf1839a 0x1f0c117881499e7 0x2834664852e99eb))))) (q (q (q (q (w 0x102c4204cf7892a 0x10144204cf98802 0x10746374cfb87fa 0x18142c580e10016) (w 0x12f43918cbd1082 0x267467c83c51666 0x12542978a0d19ee 0x33fe047844699fb)) (q (w 0x4441904d018796 0x160c30689dc9a07 0x1acc387863110ea 0x8c0dd49dd9072) (w 0x341e15983ae9a0b 0x73c1d64d098d7e 0xd541954d0b8676 0x2da62d68b689a1b))) (q (q (w 0x343e1588081106d 0x2d72356c6ad0e59 0xf2c407472d8a2a 0x263c3a687e296bb) (w 0x3446117880e931f 0x30a2689c26305b1 0xbb43024c2986c2 0xcec4ba86969a2b)) (q (w 0x345e07084d68d2f 0x111268cc9d104f9 0x7e44424d1b8796 0x34762ec87ae910b) (w 0x1e6a68fc1ff0379 0xd1c55b4d218102 0x348e4ff83c4956f 0x25ea692c1890015)))) (q (q (q (w 0x2740de4d278936 0x34ae0b689da9a53 0x18fa696c5a90c79 0x11d42b94d2f8a2a) (w 0x15bc2a98c4e9a63 0x34ce4548a290ae6 0x2c725ffc2bb17fd 0xaa258ec3c30a82)) (q (w 0xd7c31f4d358456 0x313c2b9435f8c36 0x34e6086865c9a6f 0x34ee48985a90af5) (w 0x28a269ec685035d 0x22ec2b64d3f8866 0xda42d986449a83 0x188462785749a87))) (q (q (w 0x14346274d458a2a 0x2d2a6a3c56f0ae2 0x41c69c4b4b83ee 0x35262a089b49a73) (w 0x22ec6a5c9b50ae5 0x26d22a9c5530aae 0x155e2b885730aae 0x19a26a6c20d0185)) (q (w 0x1d0a6a7c08b010e 0x84c29047438906 0x354e26e856c9aa3 0x15c42b78d3f13d9) (w 0x22cc2b749ed8a86 0x35561b38d2e9a7f 0x355e300849b05e5 0x19da6acc7190531)))))) (q (q (q (q (q (w 0xc2c537467788f6 0x45c005430b98a2 0x33942058b1a9ab7 0x102c31f4b1b9202) (w 0x2bd657a86230b76 0x18526aec2e71575 0x12a631886350952 0x357e183830d0655)) (q (w 0x31ca6b0ca290ad9 0x26d42b74d638472 0x359e07d83309acb 0x297a6a3c20f1a8d) (w 0xb261aa85a90592 0x1e026b4c33d0759 0x139c40e4d6b867a 0x1b6636c82e29adb))) (q (q (w 0x1c7a6b7cc331035 0x35ce43a8d71918a 0x2cc438fc6850e3d 0x35de158896c9aeb) (w 0x1b52429c8530acd 0x61c0054d798562 0x35f619e87be9af7 0x35fe1bf82870749)) (q (w 0xa760d887190539 0x2fa38cc2ed1035 0x34436c4d8188a2 0x360e08887be8db3) (w 0x104c46d8adb0a65 0x2b6e2b38a390dfa 0x28ee0888a3b14c1 0xaba6c2c0811059)))) (q (q (q (w 0x191c40d42af866e 0x259e1e589669b0f 0x29826c4c03d02b1 0x221c3d74d8b8e3e) (w 0x363604787ee910f 0x190a6c7c11112ed 0x115c5134d918b6e 0x36121e4c3c909ca)) (q (w 0x139c2b144578562 0x30b6616875c9b0b 0x20826c9c2bd0f5d 0x15942b1846909ce) (w 0x365e59887be9b2b 0x18fa313c4bd0c4d 0x4144bb4d998bd6 0x102c28d4d9b8676))) (q (q (w 0x367631f863d096e 0x367e3f78ba11031 0x1da64ae8b7b0ed1 0x25764ae89930ed9) (w 0x40c4c9c08f0361 0x368630b881a96f7 0x18fa6d1c0810dc9 0x32fa311c62306c2)) (q (w 0xe3c6674da58116 0xf41b48158999f 0x185c13582289b4f 0x36ae19e8d8e9b53) (w 0x1c9a6d6c2fd0db1 0x235c5984daf8daa 0x116c3f74db19802 0xac404289589b67))))) (q (q (q (q (w 0x36de28b88e69b6b 0x20743ae8d770f7d 0x1d8419e874e9b73 0xacc22d80b49b77) (w 0xeb429b8ac29b7b 0x35d60478d749587 0x36bc52dc2b314b5 0x225c3684daf8566)) (q (w 0x14e436b48978062 0x14dc2b24dbf8a76 0x370e3358dbe9b83 0x1f326e2c0810eb9) (w 0x346a406c80d0c92 0x207a353c22f0d4e 0x36dc4804dc78c92 0x372611f8c729b6f))) (q (q (w 0x256435f83751a79 0xcd41984d3d875e 0x372e14d83b10456 0x2b822d4c5a90c85) (w 0x232c6814dcd847e 0x373e3288a1e9197 0x2a659ccb314bd 0x6246bd478b8f16)) (q (w 0x374e026800a9ba3 0xbb46eacd87103d 0x3766575815c9baf 0xcc26edc0f302a5) (w 0x23c69e4ddd84be 0x2c0e1ab8b029a7b 0x32a2157c2af0759 0x2f26efc34d05ce)))) (q (q (q (w 0x7ac3a44de180de 0x186c31f4de383c6 0x236c067436186c2 0xacc40c461b8e8a) (w 0x379e41381a69bcb 0x1fca3c8cd6b0f21 0x826b5c7b7067a 0x37740ad402184be)) (q (w 0x37a617083229bbb 0x1e126f5c5fd0c79 0x5940d74ded8396 0x33ac40e4def8396) (w 0xd8c1ae892a9be3 0x1e340478dee9be7 0x37be3e887ef0f42 0x2e064078b810eb9))) (q (q (w 0x37d60e581d50e91 0x37de40c82b50eb9 0x1d726fcc3150c05 0x19243e84dfb83c2) (w 0x224654b88909bfb 0x15a254bc11d0661 0x1fec3c684e702ca 0x1fbc40e87a10eba)) (q (w 0x2b1465445698fa2 0x83416b4ac5824a 0x37fe6e387d085af 0x2eae6fa8bab0e95) (w 0x1d52700c1250ff5 0x28ba701c7f1056a 0x104c4de4e058396 0x381e0e38788937b))))))))) (q (q (q (q (q (q (q (q (w 0x38263a881650e91 0x1db2705c14d0661 0x1d9a706c1d703a2 0x1d92707c1d703d2) (w 0x1dfa708c1d10396 0x3846708876703ba 0x28aa5cbc6fd172d 0x1fbc5bd8a2b88b6)) (q (w 0xf2c4084e139032 0x1dbc27b87f29c2b 0x38662cf87029c2f 0x1f2e40086490f95) (w 0xeda000c0010919 0x2dba400c2d1040e 0x89412d826715c2 0x116c41a4e1b86a2))) (q (q (w 0x15742b185651c2e 0x7540f38766906b 0x1d2c0e887469c3b 0xd4444d4e1d9c3a) (w 0x387e6af8c729137 0x214a710c1d10f41 0x203a711cbfd185a 0x285c3734e258baa)) (q (w 0x16dc28d46e78c2e 0x389e6728901171e 0x4dc00480df1299 0x38a61768cc5065a) (w 0x38ae30b8d9d0dcd 0x13a40e885cf1c25 0x38b61e589329c27 0x211a717cb2d1bfd)))) (q (q (q (w 0x8c4ef48478a6e 0x38be4818e2e9c63 0x4da716c08f1c59 0xcb4305823d0936) (w 0x24ca719c35114d2 0x173c3f7808f16ba 0x2d7470985da96bb 0x2d7627481d10526)) (q (w 0x384e2b185370cb5 0x236c45a86fd0b96 0x1af450384c702be 0x24dc5b34e358912) (w 0xe6c71a86010cae 0x15ec71982ef1c4e 0x15745ae85d50ba2 0x13a426081d10282))) (q (q (w 0x38bc1a882230206 0x38a25aecce91bfe 0xd4426081410526 0xe1c6ea8b5d1c5e) (w 0x18dc1674b5d96ba 0x308459e8a57078a 0x1ec41e18a18859f 0xe5c10b82cf0c52)) (q (w 0x32ec24a822913ce 0x157452f82e70f96 0x265a167c5cf0af6 0xe5e19884db005a) (w 0x14dc0d688511069 0x182a4cbc52b02be 0x38be6868b678b2a 0x21026f5c5891bd5))))) (q (q (q (q (w 0x136a719cc5d0b1e 0x38d619885998b32 0x18dc19384cf0b35 0x38bc6f58cbb1c66) (w 0x2d9c1954e2f892a 0x265e4cb853496cf 0x388c10384b70ab5 0x348a711c55d09ba)) (q (w 0x388c42083d70b26 0x265c20d80671432 0xb9c1148bc313ce 0x38d407d8e2f16ce) (w 0x176c3fd84951492 0x23c6024d238526 0x2862711c1b1035a 0x21de43b83c3097a))) (q (q (w 0x7445ae82cf1a45 0x148a167c2930282 0x2c1eb806714f6 0x292467b84db09ae) (w 0x18142bd82ef064a 0x1f2c24a88770c02 0x5042ae82cf06aa 0x12543fd42cf96ba)) (q (w 0xe8c0ca81a10a5e 0x88c11282d3076e 0x2d743fd47cb86a2 0x2ff44008c0490ef) (w 0x1a3c0d881ad011e 0x14bc29b88350e0e 0x38bc4cb8bc300ce 0x292471a8b6701f6)))) (q (q (q (w 0x12541a882930bb6 0x50416787cb10ee 0x2fa167cb5d03a2 0x16402f80490596) (w 0x62c61b8217104e 0x12544ce852b032e 0x2cf462b8c5d1352 0x8a44f382ef1842)) (q (w 0x1265e584951792 0x1c8c42084490a55 0x1220cbc495171e 0x15ec0cb8a7106aa) (w 0x1262ae84950baa 0x85e11182250745 0x12544ce819d0a55 0x29c461082171352))) (q (q (w 0x12542ea857b032e 0xb3c3fd804906a2 0x136a024cb5d0282 0x15ec61941978b2e) (w 0x85e6e281b0833b 0x29a2165c3c30a45 0x15ea167c225195a 0xd5465584498b2a)) (q (w 0x165e176832d13be 0x15ec50984951c51 0x240c1a88a69047e 0x504149804905da) (w 0x283420d8a0a8093 0x1fbc63c85668f97 0xd546528b6e9003 0x1f54324882290ef)))))) (q (q (q (q (q (w 0x282e0478ba09353 0x14c2524c2251b91 0xe0c6594a7b885a 0x1246ea4b3d86aa) (w 0x214e22d88528093 0x1ff43f48c57811e 0x329614985da98f3 0x2862656c3db09b1)) (q (w 0x4ac24a800b0f96 0x158c29b87fb0266 0x3ec71186850dfa 0x32ce24a83968f97) (w 0xd441cd87cb0ff6 0xe1c2e885cf165a 0x7445ae804919d2 0x33ac6778049070e))) (q (q (w 0x38bc19847cb8092 0x33942d685911c56 0x14bc0338bc299df 0x3ec24a8b67132e) (w 0x1bf42b185370266 0x31e41cd8e230d0a 0x157467785d501f6 0x31e611f892a96cf)) (q (w 0x2d9c196833105ce 0x164c55c852296cf 0x348e26b84db07fe 0x7440a0892d16cd) (w 0x2d9e02487cb16ba 0x32ec30b87b11769 0x1fec09984951792 0x1f2c5ae8ca50af6)))) (q (q (q (w 0x148a3e5cb670092 0x148e26b84db07fe 0x32ec24a8ab90c2e 0x31425dac57b0ff6) (w 0x15745da4dc98c2e 0x2d9c0248b5d0282 0x125429147cb8f96 0xd5440e4b5d9572)) (q (w 0x1374480881c96cf 0x1243e584f716ce 0x167c3f647cb99d2 0x2ed6488853096cf) (w 0x1e8402483870f95 0x29644fc40498eee 0x1e343ae81650102 0xb5c3ae47cb8fa2))) (q (q (w 0x11a415a85e294b3 0x192440b4e2f8b3e 0xe6c6ff48178f9e 0x37247058aec9c67) (w 0x382e1a989011636 0x1b9a659c1251965 0x382c2d685ab11ce 0x2074705c35319ca)) (q (w 0x37c66ff80491be2 0x15a63158cb30ad1 0x24765c084e71239 0xb5c2e785d10ad1) (w 0x37c402483531c66 0x15a663c833085af 0x31e61a981251bbe 0x37bc3f784e71455))))) (q (q (q (q (w 0x175463c87fb1032 0x37c46ff80491c66 0x2cbc3e54a2b85ae 0xd4c71984e71032) (w 0xb5c6f88dff0092 0xad438147cb8ff6 0x135c5be8bb2965f 0xbbc24a89b109b6)) (q (w 0x176c3e581251952 0x1241a982931456 0x37d216bc2d71bfe 0x37fc16b81c31582) (w 0x33a402483531c66 0x8fc48142d78f42 0x3754515cae10f97 0x2b0616b804906a6))) (q (q (w 0xedc0a68c5d059d 0x2c54658832d04c2 0x2b0414982ed15c2 0x12616b804906a6) (w 0xe041c18e1b0451 0xe042ca8c329583 0x375258ac2ed15c2 0x12616b83870092)) (q (w 0x334a16bc25b18e5 0x316c0dd81bf02da 0x2445eb4b7d93de 0x2c1238bea9767) (w 0x2fae096871497af 0x33da63ccad719a5 0x28cc0054ca98306 0x3092519c05f015a)))) (q (q (q (w 0x2aaa659c0070496 0x5fc5ac4aab892a 0x32cc18281be99a7 0x17342f64ddf8262) (w 0x23bc28d83bf1996 0xe0c6868cb10b66 0x4c408e8355167a 0x27a42cb8c330e6a)) (q (w 0x165e17685cf0702 0x17363b080850fe5 0x263a59ec0a30381 0x7bc695498f8526) (w 0xb262d982c89a57 0x115a699c2011a65 0x74c687445783a6 0x2dbe1aa8b6e9a1f))) (q (q (w 0x1d026f7c1f1146d 0x10144db47418c3a 0x37fc2cb8dd4936f 0x165e024855d0526) (w 0x2f8a6f8c45d0885 0x6140dd4df580c6 0x1a422785da9c37 0x146c1ff8ccb0016)) (q (w 0x23bc5158c510c32 0xe0c1bf8ae1198a 0x2c540ce4c5185da 0x6dc0da838118a2) (w 0xbb40fb832d13de 0x37fc2cb8dd5076a 0x676149855d0092 0x32342ed82eb1171))))))) (q (q (q (q (q (q (w 0xf0c56e48b9865a 0x3146483849d0962 0xeda71ac4690eb9 0xa4c6ea8a2b1962) (w 0x37fc1a5819d1bfe 0x8a411f88b8833b 0xcb417283310706 0xed40c288730262)) (q (w 0x165c6ff80490526 0x4c46ff8e1b033a 0xe1c0cec049033a 0x22e615a8e188b2f) (w 0x2e22cbc59719d1 0xedc26e8c69023a 0x28ae695800a8173 0x1d7440c88b9101d))) (q (q (w 0x7ec0e188b9903a 0x157402481f718d2 0x1fbc0428d9e9a57 0x122403d84130eba) (w 0x236c3fd84c70016 0x6d409685670dfa 0xcc461680fb036e 0x9ec695823f0baa)) (q (w 0x7c40e182930446 0x31a40ce838703f6 0x1244f7855d03ee 0xed40ce8b2d0b2e) (w 0x1fbc22e891c80f7 0x174440e87fb0eba 0x1240fd81c30b9e 0x15ec713407b80f6)))) (q (q (q (w 0x1ec1aa8cef1c56 0x165c024855d03ee 0x1a8434d407b833a 0xf3411b8273082a) (w 0x111414d82990846 0x169459480850886 0x20643f78b2f056a 0x20743fd87d10eba)) (q (w 0x1c1c37e86750e8a 0x15fc2ea8c2d0ace 0x6741c383171172 0x31a41a980b8846f) (w 0x9ce1688c628173 0xb6c676825b152d 0x33b21e6c39b076e 0x8dc1e683530736))) (q (q (w 0x67403d855d0172 0x8a205cc2930092 0x2e411bc3991136 0x2e60ce807b072a) (w 0xf361cc82730451 0x67403d83950172 0x382c6778b1a8173 0x2e41aa8ceb076e)) (q (w 0x6742ae859700f6 0x4c42bd8b5c80f7 0x165c2ae804903ee 0x15a205cc19d00f6) (w 0x4c405c83b5072a 0x2e60ce807b0092 0x21cc61e844d09b5 0x1c00480e501d2))))) (q (q (q (q (w 0xd54196838705ee 0xbde0fd83950262 0xcc417b8cef1b91 0x7dc05c835519d6) (w 0x4c40ce855d0526 0x2b5a05cc04900f6 0x6fc6ef830506a2 0xf3451942f78262)) (q (w 0xe541c382f715ce 0xbde09881bb037e 0x6ec0df805f18f1 0x2aac00543cd8262) (w 0x4c40dd81bf00be 0x12646918cb28847 0xd4409882f70846 0xf341aa83cd06a6))) (q (q (w 0x1240ce807b0172 0x2014024c2930aba 0x1dda05cc1ff00f7 0x33643cf419d89da) (w 0xbb41678c1285ef 0xf366ea8dff0702 0xf32226c0b90f41 0x165e6748569870e)) (q (w 0x169654c8e091459 0x14bc29582ef0501 0x20470446a18c16 0x22e62768a2d0b4a) (w 0x2c07280df0665 0x30dc033857b0b2a 0x1224297852b0d42 0x20742a187771172)))) (q (q (q (w 0x84c10883870ff6 0x11342cb807b0416 0x11361e680b90386 0x33a445cc3871ba9) (w 0x37fc1aa8e28923b 0x1ec49781ff123a 0x28b2519c293089a 0x10dc298848902be)) (q (w 0x10b43d087770ff6 0x15ac32d82910b96 0x33ac480861709ba 0xd540e1891d1466) (w 0x1ec0ff844d125e 0x113656b8bd6886f 0x24764f184871929 0x14b2519c12d12d1))) (q (q (w 0x7343a44a97895e 0x28c651887669533 0x2a62594ca290ae5 0x2b6254cca31038a) (w 0x18f2286c56f0a1a 0xd5418383150592 0xe5416b83b68593 0x2cb46ea8437070e)) (q (w 0xb5e6ea892d1baa 0x32c25aec45f1a35 0xb5c1d98dff162a 0xd2c6ff43b38526) (w 0xece21b83b3076e 0x27aa0cec19d0ff5 0x278c5c783c50a86 0x15ec2ed88bd115a)))))) (q (q (q (q (q (w 0x17fc46948bd8526 0x27ac1468c671516 0x17542a185710ade 0x29a44028273117a) (w 0xd4416b83b704b6 0x2cb402484370766 0x150c2b842d78766 0xe5411b82d6917b)) (q (w 0x1eba11bc4370766 0x13b43ba42d78bae 0x381c3ce43b38ff2 0x201221bcbab0eb2) (w 0xa1c1144b1589ce 0x30f60e287889757 0xcb419882e51251 0x11a43a34c638706))) (q (q (w 0x33ec2b94c7989ee 0x8946b14cb189fe 0x29261a88a489967 0x1dda66cc4950a55) (w 0x1ec3d74cef838a 0x1a843918a709a47 0xd446594d2b892a 0x358e10988049967)) (q (w 0x367e24a85430d41 0x1242bd80b9100a 0x15a41cd87af046e 0x15c205cc3cd0b2e) (w 0x22b445d84ff1166 0x15ec2ed88051572 0x165c3d782370092 0x1d2a27fc3cd0172)))) (q (q (q (w 0x2a64518877f03b2 0x2c2448960915b 0x6dc09684c70552 0x236c19880fb036a) (w 0x8a437e82c10472 0x70c61685670ff6 0x7dc634880503f6 0x17644f7839903fe)) (q (w 0x165c27f857b1aba 0x24b427f82a1079a 0x192c40441b5879a 0x139c40342a18f9a) (w 0x289a3fec8210ffa 0x20141e5880988b6 0x24a4198492d8fde 0x40c3bb83530732))) (q (q (w 0x1e84407892d01f6 0x15ec6ae81c30ff6 0x2c543fd49619032 0x25864b0881d13df) (w 0x1f42988c890551 0x1694160823902be 0xe642448229140e 0x1ddc2a181030d42)) (q (w 0x70c40e87fb0f42 0x84410583cd1aba 0x17644b0857b0426 0x15a427f81b50b2e) (w 0x67440e45a5879a 0x258410885a51463 0x13fc1e685970bb2 0xb041db41b5836a))))) (q (q (q (q (w 0x258663282288b4b 0x6d41ca84ff0732 0xe544b041b5879a 0x7ec35049618732) (w 0x158c6168537040e 0x225440281c30ace 0x167c306862f0e72 0x207440784951976)) (q (w 0x17640da857b0ad2 0x258440c84ff0b2e 0x2e6a350c3cd09fe 0xe6467c8403057a) (w 0x135c192832707ca 0x12545e48cbd1082 0x15ec2cb85d91aba 0x13741e684ff036a))) (q (q (w 0x367c2cb43e58d42 0xf340da857b0ad2 0x25841f2820b03fe 0x22820dac3cd09fe) (w 0x174c0da83cd0172 0x19c4fe40b9836a 0x367c297852b0b26 0x165c0dac4950a86)) (q (w 0x82c2b487af046e 0x348c1e680b903fe 0x12642cc8c2487cb 0x8dc0da81310846) (w 0x2e41f283870f5e 0xe6c1e685971a46 0x2e605c85d7079a 0x20ea0dac1d513f1)))) (q (q (q (w 0x383c3cb4237868e 0x97c12543cd9c1a 0xf960f3875284bf 0x67e061819f017d) (w 0x30ca211c3470eed 0x13fe176857b19ba 0x15a617689c913bd 0x176a2cbc4ff1ba9)) (q (w 0x165c6ff4599883a 0xbbc24d8bb08b2f 0x22860f78b588d43 0x2c56b89c71849) (w 0x14bc432852a92c3 0x70c08e8c9290cb 0x27260fa88fe938f 0x28d24fecc9b0f41))) (q (q (w 0x5e4595409d813a 0x1c9432b8530946b 0x1c961bf857b00d2 0x1e8254cc0b90fc1) (w 0xbb43924b158396 0x239c238844e8e4b 0x107429a853109a2 0x24c40ac4471812a)) (q (w 0x107445a853109fa 0x2e6e1758ac69657 0x1d1a612c3571b11 0x167c41d8b2f068e) (w 0x1e7c1a38d0e98cb 0x319663287750eb6 0x21b4644c6850361 0x324e159845b011e)))))))) (q (q (q (q (q (q (q (w 0x337640784231075 0x2a6c4ca990f5e 0x2046444d9f9736 0xacc63c874710da) (w 0xe4410e486d89ee 0x267e1e9899e98f3 0x1d92644cc3f1b11 0x32240f181e90722)) (q (w 0x2d2644ca990b2e 0x256205ac0a3185a 0x24546c4c37f04e2 0x7040fa807d016a) (w 0x1ebc159811d1936 0x116c1e58a38816b 0x104c20e87fb0fde 0x1c946efc00917c6))) (q (q (w 0x381e2cb8c89024a 0x1e7c6498be50fd9 0x3ec09287251c0e 0x2a6464480b50f5e) (w 0x13f205ac0090b2e 0x123c2988ac50836 0x2cac4fb83970a6e 0x377c198825f0722)) (q (w 0x1ebc159883b066a 0x322405a85690012 0x2d640785971532 0x27dc29b8bf50a5d) (w 0x1ebc54c82b3016a 0x3422595c189016b 0x2fd60d68be58d0a 0x2d605a8b2b1af5)))) (q (q (q (w 0x2f8c649841d0fd1 0x49408e87250f36 0x176a595c00901f6 0x2b126bdc1c10146) (w 0x239c6efc3570086 0x14c4247854f15c6 0x240348be314fa 0x3774612821a9c0f)) (q (w 0x36c5718c2586ae 0xe443fd84d7091e 0x15a46bd8e0706fe 0x1ebc2ae80b91656) (w 0x13746448a990b2e 0xa5a595c0b509ce 0xd5c35f83291086 0xe3c1388229075e))) (q (q (w 0x2c175837f0716 0xacc2cb8b2b1ab6 0xa5e64487af1532 0xa5c70083791395) (w 0x2d664480b509ce 0x75c0e189fd1911 0x1dfa14bca99016a 0x1dfa4e5c18102ee)) (q (w 0xa5c4e5869902e6 0x2a6405a81e303ae 0x1a8c1d740b59032 0x31a466e87e0852f) (w 0x1ebc2ae80b90262 0x1f6460688528d33 0x13dc597875308e2 0x1f7c3b687970b3e))))) (q (q (q (q (w 0x324c3b746a381f6 0x20ec1a3876708e2 0x385a429c0fb18ca 0x1d9c4368c9308e2) (w 0x1fb2436c0fb09ee 0x214c3cf84711926 0x4dc351886d18ca 0x1ebc2cb80b90d32)) (q (w 0x1d22238c0fb0012 0x14c429b854f155e 0x299a34cc755083a 0x14d429884890a6e) (w 0x214e2ae892c8d47 0x1a8c20e880f09ce 0x11c409287fb09ce 0xebc3ef447181f6))) (q (q (w 0x1c0436488e31052 0x14c429b85650e0e 0x28c031874d185a 0x1d3605c81c10122) (w 0x1fea414cb4d0bc5 0xf1c4ce85631566 0x113c67484890a6e 0x107404a85350a62)) (q (w 0x114422d86990fde 0x167c1598b2f1052 0x21b624a8ce88d33 0x139c3fd89cb89ae) (w 0x1a663d7869909ba 0x1fb24fec53713ed 0x14c4209841d1416 0x204a4fec2b313fa)))) (q (q (q (w 0x139c3fd84d7092a 0x1f3c3cf89fd09ba 0x11c43a687e10d32 0x2d43d785970172) (w 0x326c4ed874688e3 0xf961f2876c8d33 0x1d360e18c9b13b6 0x75c0f486990f41)) (q (w 0x11c40e187e103d6 0x1a8467444718172 0x11c405a800b0d33 0x139c26b87fa88e3) (w 0x7743b646a189ba 0x5b40df8785023a 0x1e5a409c05f0386 0x2fd43b349fd9bda))) (q (q (w 0x14aa533c83b068e 0x6b42448685172e 0x4943fd87a1140e 0x2fa533c0fb14ce) (w 0xcc412fca4304be 0xcd42288a670eba 0x167c41d8b2f1052 0x16403382b302be)) (q (w 0x1ebc3f0805f0306 0x16640784710172 0x272c533c1250eed 0x137427384f70ff6) (w 0x16605a80591397 0x3940738bb119d1 0x16448d8bb70316 0x1d9202cc0b508e2)))))) (q (q (q (q (q (w 0x1dfa05ac16d023a 0x2d40df4aaf82f2 0x1dfa557caaf00be 0x2abc4b0800b02ea) (w 0x70c0f181d703d2 0x2e423887e100b2 0x24b440740599032 0x31a43fd86a3083a)) (q (w 0x70443980fb023a 0x5d602c855d0142 0x37d419881250e8d 0xaac15d82a90126) (w 0x2adc1d683af066a 0x9e41bf82ed0012 0x25862e5897e88e3 0x14c4297841b091e))) (q (q (w 0xc427385370ff6 0x11c436388950ace 0x8e42ec87ef08b6 0xe3c17687e115c6) (w 0x11c605c827906fe 0x24e41158a9f0661 0x1a8c20e892c92ff 0x17c42c14a9f8aba)) (q (w 0xd1434d870b0466 0x213c31a86610cd6 0x1bf437f870d1072 0x10743f745f18b3e) (w 0x158c22d85370a62 0x4242f84aaf8ace 0x2abc0268a9f021e 0xf1c43684da953f)))) (q (q (q (w 0x1fec3bb812512fe 0x167c31a8347153e 0x1c1c3648293062e 0x1bfc41c86fd0e1a) (w 0x1f843d0880f155e 0x2e40ba84711396 0x18120bac0590b2e 0x176449644718922)) (q (w 0x24b66d9856690db 0x1e8408781090be2 0xa4c2ae85d910da 0x265a084c3170ff6) (w 0x125409c80fb024a 0x19c2ec87a119d2 0x5d402c81890306 0x1fec2738108821f))) (q (q (w 0x2e43f08183021e 0x203c02c8175009a 0x43e0958af88213 0x25ec29b8b5b0eed) (w 0x2a0a08bc11701c6 0xbac08b8329066a 0x8a411c87e109ce 0x1a641c5838f0ff6)) (q (w 0xe2c66841178b3e 0x5d634c812b15f2 0x2c0ba8117101d 0x42402c85970172) (w 0x78c0eb877e8213 0x75c3f0411793fa 0x14ba194c7a102eb 0x7a43b245978a9e))))) (q (q (q (q (w 0x271c409816d03c6 0x5cc08b45f18012 0x21b65ac888e82e7 0x70c43685f11235) (w 0x16405c81090652 0x21ca02cc81d1032 0x126c30541098142 0x7b464d45f185de)) (q (w 0xffc201815890db 0x223e60f87d887ff 0x13dc3508a670ff5 0x1c94563497f89ce) (w 0x12043ae499785da 0x27dc15582b10bda 0x14dc57185b50cb2 0x1ebc3f083c512fe))) (q (q (w 0x2e42978a0d0a8e 0x16124bfc0591baa 0x111c15682950b42 0x22643888343075e) (w 0x1be437a8a9b0d92 0x127c56d84c508a6 0x12243fd849d0796 0x1e8422b875c852b)) (q (w 0x133420889f5093f 0x30922c2c0fb09a2 0x3fc6e145a189fa 0x1ddc24f8b5b01fa) (w 0x864060878d0f42 0x17a41f585850b42 0xf1406d85e70bca 0x157414a848f10e6)))) (q (q (q (w 0x1fbc3f085310826 0x16142d087768183 0xf1406d85e70bca 0x13dc3fd848f10e6) (w 0x196c40780c109ce 0x2b8c1c8837f0d7a 0x18c034805d083a 0x1f846cf86cf009a)) (q (w 0x25fc3d7855d0172 0x375402c8b530a62 0x102456287468183 0xcd42f684050902) (w 0x27dc1d682ab0562 0x1c1c364865916b6 0x16d43f085370ac6 0x377c3bb40ff95c6))) (q (q (w 0x2b8c07f84dd09ee 0x367c36788e717c6 0x153c3d780590172 0x3042928dd50a8e) (w 0x1642e98ce912fe 0x3fe27f8dfe8183 0x120412f8d670991 0x18cc19a8b810796)) (q (w 0x1bfc3a288db1072 0x1ebc27385630dfa 0x13dc504425f901e 0x4943d087771c46) (w 0x1fec67b887301f6 0x17420e87ef04be 0x2fdc005860d00c6 0x14d430085370a9e))))))) (q (q (q (q (q (q (w 0x1ebc2bd852f141a 0x1fba02ec9970d32 0x13141e5825f8ba2 0x14dc2b186fd11b6) (w 0x27d420842958a62 0x1af432d44818b6a 0x8a41b78a5f0b8a 0x70408e851d0902)) (q (w 0x22645c08d010f42 0x2b6c26284510dea 0x32643f783e90796 0x1574031841d0836) (w 0x149420987af1aba 0x122424a87fb052a 0x3fc02c80b9101e 0x139c005857b13fe))) (q (q (w 0x1a6402e84950ff6 0x30407f8059132e 0x374402ec0590ba6 0xffc1f340c199d2) (w 0x394073860a81ff 0x122429b852a852b 0x235437e84c50ac6 0x23c0d786890d0a)) (q (w 0x57c03381830f42 0x203c3f783cb0016 0x139c02e80590ba2 0x1e821f4c7af0ff6) (w 0x158c383868f035a 0x332407d8125187e 0x14ac69585370a96 0x284c005806702f2)))) (q (q (q (w 0x57c1f484951186 0x174060857b052a 0x1d1a02ec0590ba6 0x276c060c1eb03d2) (w 0x2c0e1874d023a 0xfa60e18b590376 0x6fc0f181e90169 0x2c0e1805f1026)) (q (w 0x45c0bb8172816b 0x334c05a83e882e7 0x7843a940b58386 0xca21f4cde30f0a) (w 0x17602e80b9016a 0x26d205ac1f3037d 0x32ac6624329882e 0x127e0e7876e87ff))) (q (q (w 0xdfa27fc1831679 0x1874238458584f2 0x16864c189be88e3 0x16d6004818917c5) (w 0x121a2f2c41b0a55 0x60c36e45e9936e 0x4ae0958bc68cb3 0x1b7620d81890a61)) (q (w 0x1d3636882b3116d 0x2862409c49712f5 0x39c5d445e58bca 0x21ce24788ba81cf) (w 0x1dda4bfc417135d 0x10742da49978202 0x271e15d8aa8936f 0x272e23587411175))))) (q (q (q (q (w 0x113a4fec3410eed 0x77c3a34a098a4a 0x1c56097871494cf 0x286254fcbb906fd) (w 0x1d22557c3c30926 0x203a559c1db03ca 0x5f40054ab79076 0x4a60948b4082fb)) (q (w 0x702533ca670ec9 0x46c4b44ac597ce 0x2be6145807895b7 0x2102595cadb0015) (w 0xcec3df4b3d97b2 0x1fbc5ff875c9683 0x2d665c3856e969b 0x29b21fec3fd09a5))) (q (q (w 0x11bc5504b818866 0x56c18780f8972f 0x2acc5334bb182aa 0x2ede4ae87b494cf) (w 0x13624fec9fd0f7d 0x1d225e3c0270046 0x1e825ecc1d30392 0x1e725f1c78d19de)) (q (w 0x2fd670e877319e2 0x1e840bac1751009 0x1f640f58754984b 0x7ac3ae4c3f8fd6) (w 0x322640287e118cb 0x324e3bb81db0f19 0x7143cb4cc98fc2 0x1e32668c7850eda)))) (q (q (q (w 0x334466ec7a10392 0x1d960e7876499a3 0x33be3f081e90eed 0x20ba5e1c12f1785) (w 0x2012417cd0b0202 0x7943ac4c6598ca 0x311a060c0c10ee6 0x16cc57f4cf185a6)) (q (w 0x356e5bb81b89a57 0x162e31d858b0c01 0x311a6b3c20b0aad 0x1d924e2c365138a) (w 0xd8c2d247658392 0x35ee23f85728b4b 0x367e23f820f0ae5 0x2012677ccef1009))) (q (q (w 0x4640aa4117822e 0x116c3d140f181e2 0xacc1d54db38f32 0x3041f287dc9b87) (w 0x35ee1098d7a87cb 0x311a61cc5ad1871 0x344418e4ddd85a2 0x337666e87e0863b)) (q (w 0x245a6efc45f1551 0x8bc3a74de3845e 0x345c6244ded8eb6 0x3806437894e9a2f) (w 0x2772703c1011325 0x8bc3e049dd867a 0x23444c94e099022 0x377e15d8dde91a3)))))) (q (q (q (q (q (w 0x382e04182bb106d 0x383e40788490eed 0x1e4c3e089270e9d 0x2c6e1318b1a9c3b) (w 0x203a635cc6b0665 0xc346d44c97992e 0x38a619d87e09c47 0x132a4e0c9c10bd9)) (q (w 0xf2c2654e2b91ae 0x38e65fe8c089c6f 0x1d5a6cccd990ad9 0xaec41647579a42) (w 0x13d436b4d218106 0x341c16b44f189e2 0x1afc3a2844489eb 0x2c041f1859a9c77))) (q (q (w 0x4cc5ba43e38b5a 0x38f6047844496eb 0x9e40c48bbf0551 0x2046ac81b0977f) (w 0x1400481369ab3 0x5c029866a9c7f 0x6bc14d8299019a 0x23c34288431326)) (q (w 0x50c06481ac802f 0x19d46e540c981fa 0x317405c40cd8d92 0xa6653b80bc81fb) (w 0x66e2b7819b02a9 0x171a421c0951bc1 0x247c2b345c788b6 0x1ab4171491f88b6)))) (q (q (q (w 0x7dc0dd42e38c2a 0x29de15989f68d5b 0x14c2415c2b51055 0x236c2634dcb830a) (w 0x390639884891bc3 0xdfa721c4891a29 0x1db2722c2eb01be 0x61c5ce4e47839a)) (q (w 0x9145b98aca973b 0x6842984acb95c2 0x15b2392c725074a 0x179e257865b0bce) (w 0xe942a185a10bc9 0x183472145a183e6 0x390e11f83e296e7 0x2794196828715a1))) (q (q (w 0x241a724c2ed13be 0x88c1264e4b921a 0x2402126cbbb177a 0xa3c0624e4d9612) (w 0x24945304e4f8512 0x14bc209815f0882 0x4443724e518a56 0x2eaa729c081045e)) (q (w 0x2eae31f830d04d6 0x16d272ac7b90359 0x2eda72bc27d00d2 0x150c56f47698ed2) (w 0x39662aa8b52976f 0x15c272dc1950741 0x2dea72ec1fd189e 0x11e45504e5f839e))))) (q (q (q (q (w 0xf0c5504e6188fe 0x31bc31d4e638782 0x227469f4c6f94d6 0x34fe2148a18913b) (w 0x310600480691881 0x111a13dce5704f5 0x235444c84cb154e 0x2cc408886890d16)) (q (w 0x104c0af873e9caf 0x1f8239fc52b175e 0xeb43ee4e65906e 0x33b406087dc9ccf) (w 0x39a627486a28183 0x7240438d390359 0x20be0e7882e810f 0x34e6459803f01ad))) (q (q (w 0x131a735cd6b0fb1 0x1e1a736c4ed0206 0x39be1c683ad0392 0x39c663a8b870a19) (w 0x224e01c81211125 0x104205bc0b71bcd 0x12fc07c4de78056 0x1afc157882c897f)) (q (w 0x3282157c1b10d0a 0x23745624ca1861a 0x23c5c14e7384fa 0xb7a5c1c2b30da2) (w 0x240216fc6750d72 0x151c7314e7595d6 0x39de07482f49cc7 0x367a73cc4690ac9)))) (q (q (q (w 0x351c4598d9f8a26 0x193665f864c9cf7 0x18fc3108d391a89 0xf1269cc20f0c46) (w 0x84c50a8aaf13d6 0xde453d4d459aa2 0x29ee30b8a6d137e 0x39c212bc2570cc5)) (q (w 0x43465f4663840a 0x17b26a8c1af0362 0x27a46fc4e718cee 0x12bc50c4df985d2) (w 0x39fe4dc856e9cfb 0xa6a740c07d035d 0x139436b4df79bee 0x260420f4e8389be))) (q (q (w 0x150c4838531091e 0x1f0c4b787bc9303 0x116422a86d68f87 0x125c24a82f488b3) (w 0x2a1e54388ba92df 0x122c02880110dbd 0x236c30d84c50776 0xf2c2b386fd0e8a)) (q (w 0x118c23388f68023 0x14ac140852e80a3 0xeee6c882288503 0x2682233c2791595) (w 0x122e6988d471b3e 0x14ba30dce0d0fb9 0xa4451149a18f62 0xd5456083b69447)))))))))) (q (q (q (q (q (q (w 0x2b2e20585ba9583 0x30c062805700f1 0x36461598d3c818b 0x241a217c429085d) (w 0x383600481870d9e 0x1212742ca25098d 0x3740ac44859442 0xda4440849d01c6)) (q (w 0xf041df804315d6 0x48c0ac40dd8b6e 0x3a1e0f989ea9443 0x1a4e15986930061) (w 0x34a2063c0c70cd5 0x2d8a744cba311f2 0x167c5544e8b839e 0x20b418c89169d1b))) (q (q (w 0x3a2e19d8e8a8633 0x54c0ab840d1349 0x3a3e0828696934b 0x36240af8be5035d) (w 0x17cc2634be58566 0x17d42fb86fa9b13 0x1b7c02a84149d23 0x5c67f84551706)) (q (w 0x40419d8320802f 0x20445b893a882b 0x5c71e44558562 0xacc1d886bf0e8a) (w 0x1b5439385e2802f 0x2c3236fc2b308b6 0x38ac59847278826 0x256c29a48b78222)))) (q (q (q (w 0x74c690495b8a62 0x14046978136961b 0x22e617688b89707 0x2362609c2e51825) (w 0x203c3fd87ef0796 0x330c1db4d218f42 0x1e740e7861a9987 0x330c1e6c3cd0ee6)) (q (w 0x367230dc1c317ea 0x12bc31f4cc38c4e 0x1dda71eccb5093a 0x1e8440787fb0d96) (w 0x17442e78c5102be 0x280c29b8b488d97 0x2d260d686850dfa 0x57c29786571b39))) (q (q (w 0x12743fd87771692 0x375c36587a11cc6 0x3ec17582ed0c36 0x4b40998121064a) (w 0xaa230dc805122a 0x14ba365c2bd06ee 0x38f41bc85b71372 0xe0c1c3822916de)) (q (w 0xbac17283250266 0x2d2617689150c36 0x2e1c45482091ac9 0x22ec5b28b1e9acb) (w 0x15b458e89b49cc7 0x2c762ed8e630a86 0x241a667cccf184d 0x398e1e1849d06f2))))) (q (q (q (q (w 0x2c7c1e28ccb1b31 0x2c742ec8e63136a 0xbac1768dd7199e 0xac099832705ca) (w 0x2c7648a83250c36 0xe442f682d50429 0xe3c5b086370452 0x11f445985c315ca)) (q (w 0x375c4908511136a 0x48430d8b49163a 0xc941728915025a 0x186e1118ae288fb) (w 0x6c43428ce10fc1 0x21ac4ec8b609243 0x248258ecceb0386 0xaac16a8b1d1b8a))) (q (q (w 0x11ec2f642d599d6 0x53c4d680450b86 0x1eba022c26f081a 0x12e402282c505aa) (w 0x8a42d98d2b0c7a 0xc9c07d82e50c36 0x1e84192847d000a 0x2ba45758136808b)) (q (w 0xbb40228dd4829f 0xe444f9895e808b 0x16cc31e898319d6 0x4c46eb8ae30446) (w 0xc9417582ed008a 0x6dc36585da808b 0x11419382e51582 0x11f40028c131c86)))) (q (q (q (w 0xe1c09882ed0afa 0xb0c63c8b6c858b 0x26dc16242d584ce 0xb1623e82ed0262) (w 0x16ac4af89b91985 0xf8c5718b6d1c7a 0xc9417282eb0b32 0x4740228005064e)) (q (w 0x4c44db85b50afa 0xb521f1c47d05da 0x2efc14482290b42 0x26dc20d82c507c6) (w 0x6046fa85b5037a 0xbac1768131023a 0x11423e832505ca 0x195c26689f0858b))) (q (q (w 0x14c453e8ae311ce 0x11f40c480631bae 0x53c2f586dc85ab 0x8a413386430c7a) (w 0xbb416a8bbf0512 0x11f400282e505d6 0x1409b8325058a 0x1ebc17582c508fa)) (q (w 0x260c1bc8a0c85ab 0x99c321863d029e 0x49400282eb05da 0x11f41928ae305aa) (w 0xaa21f1c2c51bae 0xbb41bc83e31bea 0xb54092832705d6 0xb563d7847d04f2)))))) (q (q (q (q (w 0x1884321826d01ad 0x70c6688d2f0a2a 0x16d42668a7c87c7 0x17ac31f814f0856) (w 0x2b8c65a447b800a 0x176c0a78b010c7e 0x11ec00286dd0a5e 0xb1416a829306f2)) (q (w 0xbac172847d008a 0x1f7216ac32505da 0x264c62b86851a12 0x15f65c1863e88f7) (w 0x1a3c1d789930f2d 0x249467f45998d92 0x99c05d45a19326 0x5dc660806f04da))) (q (q (w 0x2ee0e1811710d6 0x5de6168ca3100d 0x15f466686270add 0xf8e1f181168b87) (w 0x1419282eb0b85 0x2ea2e1c2c508fa 0x2db42e1886b012a 0x11f419282e505da)) (q (w 0xddc0e182d5058a 0xe441f18ae28177 0xc9416282e50176 0xf8e1c38ac08177) (w 0x2ed205dc1c30176 0xf9a2e1c0050312 0x10d422744cf899e 0xefc20c84cf00d6)))) (q (q (q (w 0x170a035c005029e 0x1754035863f0bd6 0xb1416a837706f2 0xbb4175832508fa) (w 0x263c49087a080d7 0x1f404a80a50f5e 0x11423e80fb00d6 0xb1445c80bb05aa)) (q (w 0xd642d98b6c808b 0xcc466a830a80d7 0xbb4114835900d6 0x24a2035c04505ca) (w 0x214460340a58702 0x96c58d8c728177 0xb565fe86e4858b 0x1e8a172c3591b99))) (w 0x1b2434786d1035a 0x84c16383b685d7 0xc9608284c8858f 0x41989d2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,220453289410566),(7,3033022500816123363345640462213086264139325454),(8,2312449739784081361135499582111767),(11,279798327746270266137998786591),(12,846849518089030855946956030024),(16,126455515504777),(24,12987016787981905813536),(34,1121499123834839191),(35,7379494858986439647366),(36,106115153797167),(40,1747449987371507729),(44,9150666050926625734753),(46,9150620989088540336225),(50,133605092581515),(53,9298280512273448853676),(59,544755278406032920444406988938),(61,123158255820847),(67,7890565457170044954704782051983375),(78,788217356233130129),(82,7121285486199264608423),(87,927837191354318991),(88,963870386419859607),(90,1013397337870090382),(91,537329149327595157081480634511),(92,16644579511),(93,10588994101594923728925),(96,8265006121922442952737),(98,515044718053547161499015979144),(99,224859992965126),(100,708186330525489717430808944659),(102,1072111387911702669827462397966),(103,6937411062853300203674309803769935),(107,534854176828936409132123234440),(109,116560246309013),(110,9187568535829147361433),(115,116008879775878),(120,65289927079803932852248712),(123,544757696257681158551681302668),(126,127557845917879),(127,569517102945257196904988704902),(132,7932924206644854997131),(135,968376736504135827),(139,1008911880251736097),(148,1094493471136538771),(149,8486470661088258187398),(156,968389380350853254),(158,8929066404873044705419),(167,75263639076759851607670918),(185,58035339135439730027274273),(186,123158187483167),(187,1080987069696835665),(190,7932942212797027139718),(203,8523418197380820164758),(205,557138306314228841378277933192),(206,117657945710681),(207,7674638254518985408648),(218,12987016787981636984849),(267,10552186154348875866134),(272,222104838832168),(283,299615645461891771488432029721),(292,1035929631336022183),(294,5111642644108036047927687804731526),(299,33853797224871843798065196),(303,1974350),(306,55617118610871343442477204),(309,136905573990569),(313,869295344739156113),(317,1089988769246183595),(320,8117513250619136376978),(322,7464233779847732961745848897241160),(326,15906513073),(330,133605830647955),(331,2398292928205697630240),(332,62870046294216918973907080),(334,14206428078128464511811598),(336,133055940870240),(343,1000275198816509534727385038862),(348,1842034374364004401),(350,106114953126063),(354,42041886280970012701146392644845707433),(355,1013416031379906705),(356,9187564022332707479729),(357,9150593986187239162008),(358,1085473625149415592),(359,76171477315263022549581993),(362,4178567610927758892747803649630230),(363,1892398),(365,72542670448848202592682128),(366,1080969475564880016),(367,1072112596985051201050039861270),(369,307044495029234019142147137554),(370,9187573050422951600297),(373,8782877617354998479835965832773654),(379,8486430102296889712670),(384,7626493056676983223126425174900808),(385,15532680958410100195348),(386,599232499111764944048062873743),(388,1080959577744744497),(389,623997044361407791257462661287),(396,160949434329386990933461164046),(398,11438017184404234190895),(402,12617969311017995788313),(404,1121520016837697739),(421,106115422953655),(431,1121529912375124149),(432,1121529912375025817),(459,69521167673662056447795350),(473,8486466127797655748697),(477,9187451436740136829100),(478,216059672625224),(484,3579060206902842753046),(486,1008911880251703329),(488,827042477460455760500823244872),(497,1121502422638190752),(498,1008911879848984609),(500,864776900026572833),(508,1085491220020134100),(510,972895731106586825),(511,76171477315281164759916679),(522,11437274089914821238809),(524,12618009843414642122777),(529,83571004416057),(535,7564079388915934544008),(536,114912522731674),(539,1008893188419747873),(540,6715326496793754263686),(548,1859751),(550,8523224525001301680266),(554,19647110815764054913835025),(555,292759816382890001),(556,1837530776011939919),(563,73449143452635238231269527),(566,116562259992721),(568,1139544310817661106),(573,4543735154348461147870203851563030),(576,4888595568657767060404891605606545),(578,594276508710496062912792690845),(581,1013423726350508177),(591,7600743148397011410975),(596,931043344219167655751412285492),(607,995394484165582994),(618,7933045819780329840787),(632,1837521980254421017),(634,1441278881935400992),(638,119311441690777),(639,113810125013131),(645,1121529363223486666),(646,1085491220019675289),(654,1117015867454570648),(656,1013430876330262673),(657,74961665925842512922214550),(676,14832697501),(681,9187491980133442781341),(683,1121520016233332893),(692,73450729886136376067539078),(702,616567892340979451651708567686),(706,842270998598467723),(709,75264635376620353927921863),(710,8597223194669492920498),(715,139102315061402),(716,1072114108290007758317241499670),(720,23879015370789649801011222),(721,7896026202252887867535),(722,869290946692645017),(724,1121528813870317752),(730,1089988771125354635),(734,1117024664621359272),(736,36574286156395326617550880),(737,990905730025537675),(739,11843318655411645177888),(742,9150512881256066572303),(751,36574175493949131160223792),(754,120960373604491),(755,76473561187224485581463763),(756,623997044361407779714067169424),(757,16443654365),(760,133605830877331),(772,1139544311555858619),(785,1139547609419391129),(790,108203325431494843432378406),(800,1121530463204868153),(806,37480906526928132957757446),(812,120960037675147),(814,213856219643910),(815,100615985488010),(816,216055242899462),(817,132506251927705),(818,164380478373928),(819,220457719136328),(820,222652312666118),(821,224851335921670),(822,224853617901608),(823,4340945734233459909459250740641806),(824,3023169),(825,3514655),(826,3547439),(827,132505379938449),(828,3481873),(829,3350805),(830,3449113),(831,3514649),(832,3547417),(833,3416349),(834,3383583),(838,1121530462063755417),(839,3547423),(840,3187015),(841,34155733486838174628306976),(842,220455571390504),(843,279794095952431733781381193750),(844,126456320942227),(847,3350823),(848,945838393240854617),(849,61056435924611024069853206),(850,3481903),(851,255041945181199821217651351566),(852,2810191),(853,1819518576525467666),(854,869282149592932502),(855,222656742391880),(856,2892087),(857,3449143),(860,3547447),(861,3350841),(862,136355885244595),(868,3547457),(870,4206235996809310306322),(871,116011027513491),(872,11806425149669892284448),(873,106115288629401),(874,238048629882912),(875,224306009833544),(876,34456525915544701768908806),(878,120960037904523),(879,34155991763773204698882080),(880,34156139369251542462447686),(882,14508844000472858901004302),(883,9335174031209676677288),(885,3187027),(887,1094475326778867880),(888,2810177),(889,8486340030308973068315),(891,3514711),(893,4464634531228745654297),(897,34155991763778151360233489),(898,614086269569752754112901161119),(902,3383655),(903,3449191),(904,3481959),(906,968361891486376071),(908,102816619585650),(909,1950089428668399638),(911,157784281120800),(912,7084261359569871495198),(913,133605831188693),(914,330792680049553168254503500596961130791051),(915,6241738779),(918,1121520014622720153),(919,101167352135703),(921,1896081971361808440),(922,133605831123122),(926,24181431311140196295327758),(927,5131994386817142767799981299720206),(928,9335147007962980720844),(929,1085491220019650705),(930,3383631),(934,34154552733070276633559054),(939,7895918111459421577231),(946,702645109115854879),(948,1116998272919207993),(952,963870386016215063),(965,6899911046514391203974),(968,9150404801458388541468),(980,6715398548333900587023),(981,105558351282222),(982,8264925050529462878257),(984,16645005533),(988,963870386419859479),(993,931005871429744064899861381174),(997,1040437629345521831),(1019,1008923974476701785),(1022,9150666047630171045977),(1024,12987435648586110140448),(1028,279803768576640410460558196758),(1030,138553499009120),(1033,120960708993171),(1035,138553901662310),(1042,12322934001327489499206),(1043,14832836817),(1044,34155991763778153507848224),(1045,11142342353119804121105),(1046,2398292919958622093326),(1047,292764214429433881),(1048,9150621011627119288416),(1049,9150593972441799458873),(1050,871584749913088801011032358944),(1051,19647110820264355939139598),(1052,3449209),(1053,299615645461891771489036132384),(1054,1445722008624889912),(1055,1292599621294161976),(1056,133605160050886),(1057,62871780292669494613074056),(1058,3088671),(1059,1697978562063826976),(1060,299615645461932312132019552281),(1061,36574286124865180886564896),(1062,12986944725439260139551),(1063,13872496542763753201752),(1065,510065452140446963264997556246),(1066,4464580488031405129753),(1067,29319661219450040407744537),(1068,36573843430029008950460454),(1069,100617260548153),(1070,1117024664621293736),(1071,111610229284998),(1072,119311240405195),(1073,64987400553562886739443847),(1074,120960373112966),(1075,100617260548135),(1076,968386083359498375),(1077,1008911880251637793),(1078,824246153520562329),(1079,1094477525801844870),(1080,1013406134097330321),(1081,1013428127820030159),(1082,11437526296992653131814),(1083,76171514204269011489185942),(1084,837771247731761298),(1085,995401079087431744),(1086,1013430876934512793),(1087,123709823385754),(1088,1121523864993988761),(1089,1139547611231568050),(1090,1013424278857834649),(1091,842267148361449518),(1092,968361891486441614),(1093,968361891486449817),(1094,932341340871843994),(1095,8486466157489234174016),(1096,8892199937223676919961),(1097,6752269527285920596103),(1098,3514721),(1099,279803768724178326555694850080),(1100,3481935),(1101,1085473625350676640),(1102,1139543211977146528),(1103,75263048690878600000471176),(1104,6752224489640446550161),(1105,29319845686869884500394006),(1106,10537361542),(1107,162183602864200),(1108,123708816728209),(1109,123709890896079),(1110,711654513233231905),(1111,1013430876666159264),(1112,1139534414675706009),(1113,139103322218696),(1114,139102114128026),(1115,26297162157928485549760526),(1116,106115422937267),(1117,123709286916303),(1118,139103322112160),(1119,1013430876330262681),(1120,87421577478278),(1121,10671579270),(1122,3383607),(1123,36574286156372784414244886),(1124,1445722008624758840),(1125,11843201539279130247199),(1126,19647073926779507122053142),(1127,2810167),(1128,195611453197918226425913270294),(1129,9335065930524431892640),(1130,3449175),(1131,2810143),(1132,26599578080260235488083990),(1133,3383639),(1134,95669055742095),(1135,2547999),(1136,1292563332980850710),(1137,3481969),(1138,1040432131183337622),(1139,16980353224),(1140,9150593984536427307062),(1141,12654903332112488210463),(1142,136903694680241),(1143,9187573042176412975271),(1144,869293696008708268),(1145,932347937941610635),(1146,842260551895761030),(1147,213310893555784),(1148,102815008776326),(1149,788217906391629963),(1150,87971601784979),(1151,842261101920067731),(1152,1139547611231617208),(1153,12953542824),(1154,102815008735374),(1155,115462546604170),(1156,788217356300238987),(1157,842269348257251467),(1158,932341340804694166),(1159,1859791),(1160,113813077770374),(1161,1139547611231699122),(1162,842273747645841542),(1163,2398292928205429145614),(1164,118208238706835),(1165,87421577412742),(1166,5030631860934444735308793803636880),(1167,34155733468823776454246414),(1169,1139547611231748312),(1171,34155069304946488477171729),(1173,139101174399144),(1174,12987435631543679909920),(1175,1121520015226888345),(1176,14832279698),(1177,26599578080260235488075790),(1178,75263786704774878870053000),(1179,120960373612683),(1180,13208413754460270542886),(1181,11806208971939372072977),(1182,716158662750707862),(1183,968376735967207562),(1184,64987400504012844940984455),(1185,118211661627592),(1186,113810124980367),(1187,65289669010057027776749704),(1188,968361341193633926),(1189,118208171565207),(1190,8965959893570152513674),(1191,842270998531358858),(1192,11678343311),(1193,13872496542762679066649),(1194,55616823422433217888854151),(1195,136352327213111),(1196,2398292928205697581070),(1197,9298167931629888307354),(1198,1116998270905163831),(1199,120960373448863),(1200,626472622208523642654288347308),(1201,85222285721734),(1202,13872496542762075086873),(1203,108202661326189092844003375),(1204,932333094467453063),(1205,74961665682618988334882871),(1206,11806461178466844147744),(1207,968389930576674995),(1208,139102315430088),(1209,113260436381843),(1210,1445686270402904086),(1211,2398328961401299927062),(1212,8264852992934283698191),(1213,120960373448851),(1214,139104060407989),(1215,1013429227600077003),(1216,626472622208456085910695657610),(1217,1103514963975757970),(1218,1103514961828012178),(1219,1089971177395691666),(1220,1013416029702013078),(1221,1085491220020134095),(1222,96217938935951),(1223,1080969473349263407),(1224,102816283836459),(1225,10551893420373096783894),(1226,8486470663288824971407),(1227,83566574952471),(1228,7969961830324536705174),(1229,1013428127551529110),(1230,133605092835482),(1231,9335020891779043483802),(1232,136355885236378),(1233,118211594215559),(1234,66800678634040638034854036),(1235,936862535503896711),(1236,138555109621880),(1237,114912791191690),(1239,123709622509772),(1240,968389382498336903),(1241,1013430876397363357),(1242,136904298930380),(1243,1089988771460898955),(1244,15101305032),(1245,13872496542762007986201),(1246,61357154665405053803905041),(1247,1139544862251253964),(1248,4888645092303967519637040748986520),(1249,9187577558973267247304),(1250,1121515067424448672),(1251,34155991687204313848086545),(1252,842260551761551505),(1253,9335147007962980688079),(1254,106115020226720),(1255,102266796662930),(1256,1859759),(1257,138555110105300),(1258,100616656593031),(1259,134156727500975),(1260,132506252378321),(1261,720663361889640587),(1262,1042418959786412277015595376678),(1263,1094477526070509718),(1264,123709555318944),(1265,9150598488137598763160),(1266,1094477526070542490),(1267,106115221528736),(1268,1974499),(1269,123709823721632),(1270,9335169527060628766873),(1271,123159664599129),(1273,1103503417626951836),(1274,954875282531164297),(1275,3579082729848245190688),(1276,12987016787981636993041),(1277,133605160050838),(1278,100065759666233),(1279,133605831123098),(1280,1013412731167121555),(1281,12986944727638752886809),(1282,118211594494102),(1283,26599578134303431016529942),(1284,8154411254464099434638),(1285,279803768576604378913216659487),(1286,14094540954),(1287,806231205188165770),(1288,1040449724778430602),(1289,1094498968359362743),(1290,1013430876196315281),(1291,139104597278893),(1292,120960373604556),(1293,16926990841650492131688462),(1294,1121529912979284173),(1295,4464634531777360625696),(1296,65289927187888124550250631),(1297,1941725),(1298,1544788004408262688),(1299,29319698144468883111936022),(1300,123709622419609),(1301,716158662213771398),(1302,26599578134303431016529945),(1303,10551803340134145040406),(1304,136353804386393),(1305,932345738918355079),(1306,111064097464459),(1307,87971601817742),(1308,29319698112943136233275424),(1309,26296202859679909463449626),(1310,26599578134303431016497166),(1311,29319698112917294823981078),(1312,26599578080272879938953242),(1313,1035925232752582790),(1314,6825840306605026451488),(1315,824251651682672790),(1316,8929264569304701395113),(1317,238048629948448),(1318,194068164837408),(1319,977368540649824398),(1320,914318695958003851),(1321,118761685926023),(1322,62870636635062723996123271),(1323,8486475169637500305608),(1324,1085473625417654288),(1325,111225344855148633803726895),(1326,1121520017039089872),(1327,8486331036855090659496),(1328,10551929453568162258970),(1329,130307229155533),(1330,37481017459623294560436276),(1331,702645114417717281),(1332,869295345343209638),(1333,1121530463808970968),(1334,1139547611231781084),(1335,623997044361407791257462669479),(1336,9298276039463033012434),(1337,1013428677173059743),(1338,75264118786712700272099528),(1339,34155733486843122430631968),(1340,29319845686895725909377038),(1341,76473745663680668268716211),(1342,115462278439051),(1343,11437373169657520209951),(1344,3579082729848245256224),(1345,4464580488581832179744),(1346,136902151184556),(1347,9335147005763957432527),(1348,806232304901111955),(1349,1139544861982859464),(1350,100949475365906288218857546),(1351,1040450275608510671),(1352,4464634531777360429081),(1353,1445686270402904102),(1354,12618009843415447429145),(1355,990911229328965786),(1356,16644497472),(1357,188570606698528),(1358,12953387165),(1359,7932942222693705703578),(1360,9335174029560409325768),(1361,14765604891),(1362,1139547610761756872),(1363,14764630091),(1364,34155991687204313848217632),(1365,133605092352135),(1366,1139544311555858642),(1367,133605428469966),(1368,12081045672),(1369,702640711069343769),(1370,972895731106177177),(1371,569488992246678782149585657888),(1372,1139544311555875029),(1373,1139544311555596466),(1374,103375628089503363965288518),(1375,116008611299462),(1376,9298280515572252205216),(1377,8153897778126350909472),(1378,64684246680382504472526987),(1379,9334894772295564476554),(1380,1139544311220289714),(1381,1080992019110371496),(1382,133053122240658),(1383,8929066404872709161106),(1384,12416549031),(1385,118207768879242),(1386,1089992070465749194),(1387,828762947488833683),(1388,1085491220020101280),(1389,932333094467477639),(1390,990905181410640010),(1391,8929215041255417430220),(1392,1094477526137757862),(1393,16980074664),(1394,1139544862318362829),(1395,8929264565456209174663),(1396,136903762043084),(1397,136903761952921),(1398,1121502421899804825),(1399,15906316456),(1400,1121523865061171353),(1401,133605428011155),(1402,626472924366146514227314466984),(1403,3579060207452397232153),(1404,918831641232777354),(1405,106114214731921),(1406,136901614297260),(1407,1121523865061089449),(1409,65288746528717261354746001),(1410,1121520016703463627),(1411,1139547611231781064),(1412,1139547611231625431),(1413,53199119357155448965939336),(1414,4169319980765129392145),(1415,1121529911972421813),(1416,76473745663681218024734920),(1417,9335174031211086110920),(1418,86867928424477),(1419,6715326495144419672203),(1420,932332544577454225),(1421,76473745663680668939722921),(1423,9335174029561080512725),(1424,9187564044322335940742),(1425,1089992070465708237),(1426,1121530462131069129),(1427,716156463526068362),(1428,1013424279059169433),(1429,7637672709877576908938),(1430,16980123816),(1431,34155991763778151293124625),(1432,10551929453568162258958),(1433,121510599155912),(1434,1585381974309830744),(1435,120960373383315),(1436,1094493471136735379),(1437,1121529913046376658),(1438,8966158070098450612428),(1439,133604220297363),(1440,100059920670745),(1441,1117015867454570701),(1442,133604757094517),(1443,1094477525197996179),(1445,869291496448450713),(1446,13577731458945889665089),(1447,34156139369260888915304480),(1448,12987052816778589241376),(1449,9335169527061703000269),(1450,1121523865060974745),(1451,1121523315305160857),(1452,1013428676837245085),(1453,544988887400325145),(1454,100949475365900790123339790),(1455,9335174031760506552529),(1457,16926990841650492131713038),(1458,1121520016837714127),(1459,8486430081957669707854),(1460,1121523315305357481),(1461,1139543211977146575),(1463,76171514204269011489185972),(1464,824246703410585742),(1465,1094477526070108243),(1466,972895730905047175),(1467,716152614832693382),(1468,4612122915974116933661),(1469,86441406191725022686732313),(1470,73449032767654550889013386),(1471,102266796220470),(1472,9335174031209676808397),(1474,1842004685268148230),(1475,123709890822301),(1476,115462278439071),(1477,102816485294234),(1478,557138609431271579060576419984),(1479,133605831155925),(1480,14765605011),(1481,1013397337870123150),(1482,1013412731167154318),(1483,626472924366124016022131957964),(1484,7527185909015792271510),(1485,76471457997163262328856714),(1486,927844337710162058),(1487,614086269680446730454357508248),(1488,34155733468823776722681870),(1489,87421443252359),(1490,1121529913046163637),(1491,869295894964723857),(1492,85221950218374),(1493,136905573990571),(1494,7933036814230610911367),(1495,139102315413658),(1496,534854175943384603354314457224),(1497,87971601719435),(1499,76473487328184548854448332),(1500,968376735967305887),(1501,1135012671227527324),(1502,1135012671227568284),(1504,968361341193699466),(1505,968372336846889098),(1506,8966135548799832473746),(1507,118761685377159),(1508,133605831139506),(1509,133605831139509),(1510,8966135551548611543186),(1511,1117027411990945979),(1512,1441187618107924497),(1513,968391031765778567),(1514,788217356300238983),(1515,8523224525001234464906),(1516,702640711069343775),(1517,9187577545775906037912),(1518,175934745804832),(1519,116009148244110),(1520,139101778206877),(1521,86871888822305),(1522,463043376060961994285355622414),(1523,963870386017198219),(1524,13873054991866326212696),(1525,824246703410520199),(1526,1089992620221554834),(1527,134156727926962),(1528,4340948218881719101721666196332686),(1529,8486511180284925698087),(1530,1008893188151312417),(1531,1139544310079357082),(1532,1049465171377447046),(1533,1035947225669755014),(1534,927828394320977935),(1535,13577312602188029632529),(1536,12617969311018801094687),(1537,968374537145409671),(1538,7600896314770914394139),(1539,12987070831177165439005),(1540,26296202859679909463449614),(1541,12322934001327489499150),(1542,7600923336362504347663),(1543,102816283967647),(1544,788217906391621767),(1546,9298276039463032791218),(1547,842260551761551502),(1548,64987511270063823201181838),(1549,36574286124867380446691360),(1550,69520872336584250657857686),(1551,8486466149785069477952),(1552,1121514518809747640),(1553,65289410570967669760229511),(1554,123158188507169),(1555,1089998668676251814),(1556,136901614207129),(1557,833262149740863630),(1558,1080977169931051089),(1559,8264857502583775559738),(1560,102815948431406),(1561,9298276039463032750258),(1562,968370137823658119),(1563,837756402579759239),(1564,9187577554022981533865),(1565,510083890325488161882828259462),(1566,8264843959342521901081),(1567,8265069192107898028065),(1568,73147502307052189104947339),(1569,9298276039463033053394),(1570,7600878270131204579382),(1571,1121502421899878560),(1572,65289927304997658451706002),(1573,6494042137350181625991),(1574,788223404620783751),(1575,123709286916241),(1576,8929188015255713890442),(1577,120960373448861),(1578,1121524415823773900),(1579,279803768576604364068803043350),(1580,9150404799260976144438),(1581,824246153117843594),(1582,1121523865061171383),(1583,10335526995),(1584,1117015863091470423),(1585,7121285486749557317782),(1586,123154966519841),(1587,1080981022584717456),(1588,1117015867252736089),(1589,7932924208295196278922),(1590,1013425378637856907),(1591,75264635367604908268863694),(1592,123159664853081),(1593,8929061902373466046630),(1594,1085491218744606873),(1595,64987511229527029246443655),(1597,255044967790932805512935505942),(1598,8855364996965891448886),(1599,123705796829338),(1600,1013428127618662560),(1601,12987016787981637378080),(1602,123709890961623),(1603,1008925627905581208),(1604,123158188392481),(1605,1974318),(1606,101167351849095),(1607,824246703410618515),(1608,7084252339176946802713),(1609,85772108046369),(1610,74961702814824861019668632),(1611,126457662332999),(1612,1139544309810544779),(1613,824246703410593945),(1614,1099011915244781735),(1615,6789226074074862731402),(1616,16712007861),(1617,8265069165717538734161),(1618,131956832059439),(1619,136354877808745),(1620,1094492917622554763),(1621,76171477315281164759933111),(1622,1040450275608486038),(1623,1040455772025438313),(1624,1094498418939207840),(1625,8929093428670369226921),(1627,9150548930945954291766),(1628,13872496542763753201720),(1629,134156727894231),(1630,133605160050823),(1631,1841989291971141638),(1634,1094477526137757831),(1635,6899911046515666509959),(1636,105563586494497),(1637,136903225057464),(1638,75263934283211826116313222),(1640,864778000343957537),(1641,100616052662419),(1643,1504317179809021966),(1644,133605428486346),(1645,1013416030842986649),(1646,105563720744993),(1647,2398328957552807952398),(1649,8486430115490425069607),(1650,1139547611231748280),(1651,1523827),(1652,1982650),(1653,139104932995265),(1654,702645114417979425),(1655,123158188458017),(1656,1121528811319795872),(1657,86864572850191),(1658,9150620988537844391975),(1659,133605092442262),(1660,133606300901577),(1661,133605092892873),(1662,133606300901530),(1663,12322780866295170981919),(1664,100949106358957323512569887),(1665,11437373169657520111647),(1666,720663361889624199),(1667,1441214007527989280),(1668,1855545173246074912),(1669,1441187618577702937),(1670,1121502422369714342),(1671,2398328957001978265617),(1672,126447528566823),(1673,8855301948225745174700),(1674,1099011913835569335),(1675,65289927304997659861041304),(1676,124806113878154),(1677,12322888959833724805134),(1678,1695790),(1679,1013416029702013070),(1680,569517103203394484604563046422),(1681,123158255820974),(1682,102814740267142),(1683,133605428256915),(1684,788217906391629969),(1686,1121530463808970936),(1687,1121530462734844057),(1688,1013428677307007121),(1689,123705595469969),(1690,792729753094307879),(1691,1013428677642551441),(1692,626472923812681141619432562833),(1693,9335174031211086291122),(1694,23878683279857277890461727),(1695,990907380769865931),(1696,1013430876934668495),(1697,9187577559522083152025),(1698,1094498419274686609),(1699,123709823328401),(1700,136904298963161),(1701,1121520016233693344),(1702,62871263855890825760325768),(1703,1823983689688825871),(1704,123623216840921568749264910),(1705,123709823778905),(1706,1121530462734917785),(1707,73753441132027985081565363),(1708,14508844018487257410486289),(1709,48362899542837422411882630),(1710,1139544311555612853),(1711,12282405030),(1712,1013430876397731993),(1713,106113677795424),(1714,1121520015696437393),(1715,1121520016233603229),(1716,1441218405574565920),(1717,9150512902143969075257),(1718,136345952133207),(1719,9298276030114096889970),(1720,170978420654112),(1721,36572404372303933834838048),(1722,215425445518922518159746662431),(1723,96718529974000387191210001),(1724,1950094375933706257),(1725,1013428676904624273),(1726,100063678832697),(1727,76169411027718040785748122),(1728,6493907013966452818001),(1729,100061396852759),(1730,12987052816778924843040),(1731,1982589),(1732,12618099930801560543254),(1733,26296534905579584641818650),(1734,113252852031503),(1735,26296534905579585849786399),(1736,34155069282443334821085215),(1737,106114953125934),(1738,871584749912597875665628561425),(1739,10552357313124948500494),(1741,3210026233041166532633),(1742,75264635291046463315312792),(1743,123708548259985),(1744,139104933027954),(1745,14508844000472858901004305),(1746,15089648338521276243983),(1747,75263602025642968384438417),(1748,9335174031209408135340),(1749,36573216069575573701394463),(1750,35365286342613526883942406),(1751,34156139337725794375295008),(1752,26599578134316075467399182),(1753,8855364983771751915550),(1754,2914878323463230324753),(1755,9335174031209743712409),(1756,96723215973965195295186976),(1757,9150404794861318774800),(1758,34155733468823776118824992),(1759,1837521980522823709),(1760,1585388571379499040),(1761,1441214007528063023),(1763,2064443),(1764,76473745663680668939780263),(1765,120959836577951),(1767,37783396393906147640672288),(1768,12550627462),(1769,9798991883),(1770,2064626),(1772,75263159371343042257780872),(1773,55617266144289887205113992),(1774,1121502421430042769),(1775,34155991682700714220716049),(1776,1860035030454779926),(1777,31132238179530654429216782),(1778,131945757810735),(1779,70125667467947568205463687),(1780,1396214294466838550),(1781,9187573050425635963059),(1782,8486322008206566809616),(1783,106113543676046),(1784,12322861933837510909966),(1785,139101174440089),(1787,11142914363599129722894),(1788,133606837543093),(1789,79171347030045),(1790,1523837),(1791,2064570),(1792,8965959888621007880326),(1793,8855364976073895190575),(1794,10551974491763392094230),(1795,86441110935733452277014553),(1796,8855473083357954695207),(1797,279798327561762279809043578897),(1798,113262248444051),(1799,569498361717041308289523449888),(1800,711654513232846881),(1801,106394807277596722368020512),(1802,8855473044873370263623),(1803,9150512885652569923662),(1804,299615645461932316529529192465),(1805,102815075917974),(1806,4868228962808583673061341435002906),(1807,1089973376754573478),(1808,86867928424473),(1809,9335174031209408176300),(1810,1695846),(1811,5132066197314019215469570044534936),(1812,105556941922329),(1813,1292580927314640918),(1814,255042247670909137507758366745),(1815,111225640025575111036100625),(1816,8965959893569615552647),(1817,12953534621),(1818,79172421296209),(1819,12618036865013211848726),(1820,34230825868731988208249214549339930655),(1821,1445699466153213966),(1823,963857191877664907),(1824,1697973063901700118),(1826,842273747041968275),(1827,7084234306634415071249),(1828,1094477526070411414),(1829,7748420728314311917706),(1830,1139547611231609016),(1831,936843840987472008),(1832,4462650073916955764476688153706527),(1833,255041944258723001544604901393),(1834,708166386717913395039578611738),(1835,544719914337044784998907109390),(1836,9335169527061703041229),(1837,7084387492802749276315),(1838,1013430876665798801),(1839,86441406191734919298015257),(1840,76473745650161623049576593),(1842,58030505593028832236060686),(1843,11806925119050203201568),(1844,61056435924610470622994454),(1845,9150512907648506642489),(1846,12618117929806504124441),(1847,792343891722214978526160289823),(1848,8892393620597640659089),(1849,529893349359176874090021732504),(1850,9335174031208602861721),(1851,1089987120515678387),(1852,12987016787981905428497),(1853,139103321661585),(1854,990911229328998604),(1855,123709555277984),(1856,1288108110657085466),(1857,1837521980254511180),(1858,29319698144469983294652438),(1859,1013430875927601309),(1860,6899870501473763926161),(1861,2398324455051618361358),(1862,299615645461855742692017176608),(1863,279800745413397015364444094489),(1864,4464630027627306311705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573951,get4 s2573951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f603487250379 0x1fba267c827089d 0x1a64666461b8bb2 0x98407e880503fe) (w 0x17545218a5f076e 0x1ebc02480b906aa 0x1e7207ec3270052 0xc9e40387ad0dca)) (q (w 0xedc70f82890ddd 0x358c686835504e6 0x14c2139c0b90092 0x15f42b58329186e) (w 0x7fc6ff86171202 0x38405c83550416 0x1241aa8e1f100a 0x1ebc07e80b91a1a))) (q (q (w 0x99c6728dfe8c4f 0x189c1db82db1c3e 0x2e41aa80fd04e6 0x17546e440fd8f5e) (w 0x3f4198835519d2 0x1fbc05c8dff06aa 0xb543cc40fd8c36 0x70c3f58e0303fe)) (q (w 0xb560ff8ccc84e7 0x22f207ec5d101f9 0x3f43f7447388e6 0xedc16482cc81fb) (w 0x3f2164c3551136 0x29419542cd870e 0x348c1c1806b014b 0x3f416680b906aa)))) (q (q (q (w 0x318c02280a4859b 0xcc2052c3550706 0xd546868627808a 0xc2c2c888768d97) (w 0x1b2c022838706aa 0x29ba185c0fd0172 0x9cc2ea8381070e 0x1574185832d01f6)) (q (w 0x84c1aa861b0f5e 0x1b2c11582cd07c6 0x253a139c0fd0172 0x140416a8e3f01be) (w 0x33141c1832d11de 0x7fc365827305da 0x2e41aa83e3125e 0x97c07e82cd0c36))) (q (q (w 0x21ac32f896881fb 0x277a139c1c3000a 0x38c2016c02d0056 0xa1c7224025804a) (w 0xc2e24f8798859b 0x38fa24fc4ed143d 0x2f643f046ef80ca 0x26ec3b647ad8f42)) (q (w 0x20e435f83ad0fca 0x284a428c6890d0a 0x391407182cd1a32 0x16542b442cd8012) (w 0xccc724829513a2 0xb361768007059a 0x15a617684490665 0x1d2443bc4e916f1))))) (q (q (q (q (w 0x1d643a987470ec6 0x1d264c7875719e6 0x263c3a489170fc1 0x176c227846d1176) (w 0x1364294818519a2 0xe341ff863906b6 0x1cd4724822b071e 0x9401687af1426)) (q (w 0x180c1888229048e 0xbb4199832d04ba 0xb3412f80fd1a4a 0x3742188c5691c92) (w 0xccc72483110486 0xcd4662431185da 0x1a1435f8e6f1ba2 0x1e1c3cc81c9035a))) (q (q (w 0xe346bf815f0fb2 0x3f4113838f05da 0x1d9c43b879a87ff 0x39943cb877f0f3a) (w 0x20dc3d344d999a2 0x263c3a484d90fce 0x14a4227846d1176 0x3ec01680250266)) (q (w 0x15ec50982ed0e6a 0xcd41ad8d2519a2 0x1ebc2bd8a5f1956 0xb341ff85d90baa) (w 0xe346bf822301f6 0x3f4113838f05da 0xffc0c08c5a87ff 0x89c1c7838d1afe)))) (q (q (q (w 0xffe16682ed01fa 0x357c4eb8c9d0495 0x11f2125c225062a 0x1fba23ec9e500c2) (w 0x11f400544d98baa 0x4b412584d911ea 0xffc16682ed01fa 0x2a23ec25f0622)) (q (w 0x25e22b4c189059a 0x8ac570835900b2 0x1d4a3a4c959052e 0x2fd43a487971ab2) (w 0x113c23688bb131e 0x1d2607d813709a2 0x24c42a6814f02b9 0x170c01087b113e6))) (q (q (w 0x1d241ab872515c2 0x284c30187350452 0x9e42bd87af0bb6 0x9c4005806100d2) (w 0xb3407e856913ca 0x11f412f831107fe 0x2792010c2ed0496 0x1a140d6815f0dde)) (q (w 0xeac3b786bf039e 0x8fc570833506ae 0x8a43cc800b0566 0x17543d787f10fb2) (w 0x3f412580210bae 0xffc07d82cd05da 0x8623e825f0622 0x236c50f8b731cd9)))))) (q (q (q (q (q (w 0xeac3f986bf09da 0x1fa41598359039e 0x1f6411487990ede 0x53e19a80fd0fe2) (w 0x287c37c84c70ffd 0x28b43ed456985d6 0x31a42b487970eda 0x334422783591176)) (q (w 0x18340bd85290452 0x180c39a815f0912 0x17542bd894d1426 0xbb407e87af029e) (w 0xcd4012802d000a 0x127c3f9402d998a 0x1fa43068359039e 0x1eac11487990ede))) (q (q (w 0xb414985d913ae 0x4840998335061a 0xffc23e8021198a 0x3ec12f82ed01fa) (w 0x6b43cb40218622 0x53e34782eb005b 0x1dda175c6d11031 0x7240ed87a11936)) (q (w 0x152c59143ff8386 0x127e41e86d088fb 0x2d4c50c84b315bd 0x15a60c28a9e8967) (w 0x1bbe0348acd158d 0x6146e586cf159e 0x1b3c377472592be 0x362a377c52f0a62)))) (q (q (q (w 0x26bc1fc4735867a 0x2d4c4a18a188e93 0x150c3a4475791ce 0x1dfe273884e8e93) (w 0x14563898704f9 0x1c0c28acf000e 0x1e1e0478be484fb 0xdfa3cdc1871735)) (q (w 0x1b7403489bf0d7a 0x6242a1852f0a62 0x1eae54986d08f4f 0x1f6e47386dd1541) (w 0x239c5d786dd1285 0x175470647e987ae 0x3a0c21385dc8fff 0xcdc32182b90b3a))) (q (q (w 0x361241ec4dd066a 0x31c243bc8050a6e 0x159c40784dd16ae 0x1a1444c86fd1a36) (w 0x20142608b310d16 0x189e313832a9137 0xac440c8e710eb9 0x243cd48f58566)) (q (w 0x1b7457489828f37 0x1e6c00585c30bca 0x984321863d0bd6 0xd643138239198e) (w 0x37541c5838f0452 0x12cc2f3492199d2 0x150c3d38bb70a5e 0x12ce2da841b0312))))) (q (q (q (q (w 0x173c40c85c709e9 0x12cc40284e700ba 0x14490881d0ff6 0xe443c683ff0fde) (w 0x37541c387e10312 0x167436f44b399d2 0x1fa411f8819184e 0xe3c114805d0b9e)) (q (w 0x14490881d0716 0x6241c8878d07fe 0x33a46ea83870fc2 0x3964247874889eb) (w 0x20142a187a70a5e 0x37543f784b309ea 0x33a40c487af1242 0x20142ea805889eb))) (q (q (w 0x179e2a185b58ba2 0x248400284f50b86 0x13d66ea8ce90f36 0x1afc50f88db1b11) (w 0x4cc1d687fb033a 0xcc41a381db01f6 0x2c4ea823d0eee 0x8a41c387e109ea)) (q (w 0xe443c6838b071e 0x1e6c40d8921103a 0x7022e1cdd519d2 0x6143d046df8152) (w 0xe1c3f083ff0392 0x33a46ea83910f1a 0x33a44db84b28e93 0xf042478bae8967)))) (q (q (q (w 0x150c5ad88048f4f 0x1b7c62847e98a6e 0x131c3d080fb030a 0x6744dd85f31cda) (w 0x1ddc40d8ce90ff6 0x25c4c0821c924b 0x8760e086df0376 0x20145a98c0b1031)) (q (w 0x1fbc4c0841f011e 0x2502494c4131baa 0x8743d089290896 0x4cc19983790a62) (w 0x1fa427a800b124a 0x1b0c3a288db1072 0x1ddc0ed83ad0d7e 0xcd41ab826904ba))) (q (q (w 0x1f843d7879b0b86 0xe2c1c78229070e 0x33a46ea83910f1a 0x2d3210ec921103a) (w 0x203c2ec8c4d0b3e 0x1f8460185d706ee 0x874490881d070e 0x37541c5838f0452)) (q (w 0x1e9c4b0444b99d2 0x112c00581890dba 0x1fa41d686c511c6 0x20741c387e1068e) (w 0x8e408787491242 0x33a41c5838f0452 0x8746ea85d31032 0x1ddc0928a46821f))))))) (q (q (q (q (q (q (w 0x8a410e8239021e 0x33a46ea838b071e 0x12cc4ea878a821f 0xe3c1148357021e) (w 0x4966748dd50716 0x61448685d7192d 0x131c73680fb0f42 0x17cc35f88db098a)) (q (w 0x6741a38a1f075a 0x43c3fd81250eee 0x37541c387e10e92 0x206c490881d19d2) (w 0x2c8c5cb410f843a 0x150c2b687ef04be 0x8762eb880e824b 0x137463881250796))) (q (q (w 0x3a4426384cb103a 0x1fec6cd81050bee 0xeb435f88db0282 0x76c08787bf0676) (w 0x1f8440d83910f1a 0x112e6748dd5070e 0x108458284f11009 0x32fc09e8531083e)) (q (w 0x1054417823102be 0x204c4c285690f42 0x8a426e826b0bd6 0x1afc462838b071e) (w 0x43c3df833b075a 0x1f841c8878d03b6 0x17642eb880f070e 0x8c66ea844b19d2)))) (q (q (q (w 0x261462785690429 0x15bc409826b163e 0x20142a18a5d0a02 0x20643f782311906) (w 0x8a42eb85d30bb2 0x22540a0838b071e 0x1efc19d83ad0d8e 0xe443c681db021e)) (q (w 0x33a46ea83870fc2 0xfe440c42318896 0x8d426e859f100a 0x1a6c50f863112a6) (w 0x4c3d386610bea 0x57c0b1816112ee 0x105441781010362 0x204c17a85690f42))) (q (q (w 0x112c118881d0fd2 0xe3c114824f0526 0x1afc46286850716 0xcec1d686c31072) (w 0x1e340ed810f0f7e 0xe1c3f0881b0722 0x2862118cce91baa 0x11d46278479091e)) (q (w 0x15bc2b68725042a 0x1fa40ce84f7100a 0x1f8408782310282 0x37546748391070e) (w 0x120c730444b89ba 0x15bc2b68725042a 0x136440744798a86 0x40411789930967))))) (q (q (q (q (w 0x17ac39287a1082a 0x1374225881d04d6 0x23141c5838f0452 0x1afc34282310f5e) (w 0x43c3df833b075a 0x1e341c387e103b6 0x10566ea8ce90722 0x20bc080818f0285)) (q (w 0x19f429b87250f42 0xcec1d682310d86 0x1f840ed810f0f7e 0x33a41c8878d070e) (w 0x1fba0c7c4151baa 0x1e8420b87fb16f6 0x1c944da85010a16 0x158c402854308f2))) (q (q (w 0x1b1c44a8141031e 0x1afc34282310f5e 0x43c3df833b075a 0x1e341c387e103b6) (w 0x10546ea8ce90722 0x40439287a0831f 0x1fa450f85f512ee 0x8c420a818f103a)) (q (w 0xe1c3f0833b03b6 0x375467483910f1a 0x63e40d810f0f7e 0x372c3678c410015) (w 0x8c60c2827d12be 0x1fbc40c83c7002d 0x203c2ea85cf184e 0x18d4115822f0b3a)))) (q (q (q (w 0x1b0c462883910ea 0x287c1d685f50d7e 0xcf41c8878d0392 0x1f8440d810f0f7e) (w 0x5e6748dd5070e 0x150c40281e31501 0x1e341c387e10a6e 0x9f66ea8ce90722)) (q (w 0x1ebc00b82310f41 0x1efc19e827d0716 0x37541c387e1021e 0x37c4402401799d2) (w 0x1f43ae81f90fde 0x70404e81bb121a 0x1afc4bb874501f6 0x1ddc50f83ad0bea))) (q (q (w 0x104c0c28017031e 0x1efc19e827d1b96 0xe1c3f0881b021e 0x201220acce91baa) (w 0x112e0e181e313da 0x196c53185d30b95 0x64223cc38f0a06 0x32fc33580ef00da)) (q (w 0xfd46df867b0cda 0x11e4402884d0ac6 0x41c08886350ff6 0x1a0c41c8895021a) (w 0x1b0c36387a112ee 0x17d4308860f0d82 0x287c1d684150c1a 0xcf413e80170896)))))) (q (q (q (q (q (w 0x1e341c387e1103a 0xe3c114824f0722 0x1efc6748dd50716 0x206c0c78777021e) (w 0x2c07c8a20802f 0x9b42f587db1026 0x1a342e98b1f0b6e 0xe4428488810bae)) (q (w 0xe2c1c7822906d2 0x1e842448b8880db 0x236c0888413098a 0x116c37e8a271472) (w 0x17643f783cb1906 0x175c2e9880f1032 0x1e340f1810f0f7e 0x1fec1c387e10722))) (q (q (w 0x63c3bb801700da 0x20b2077cdd519d2 0x17b4088808f0556 0x2b5411884290f42) (w 0x2bac28785eb0caa 0xe1c3f086430c7a 0x97c3d7810f0f7e 0xda42d988810ff6)) (q (w 0x37541c5838f0452 0x41e0c7877719d2 0xe443c681e3002e 0x33a46ea83870fc2) (w 0x3694043410d81de 0x11946df88f71aa2 0x225411885670f42 0x14dc29c853b0d0a)))) (q (q (q (w 0x341c4fb86bf0d8e 0x1ebc08688190566 0x1f841c581e301de 0x33a41c8878d070e) (w 0x3be08787bf1baa 0x43615880811bc5 0x10f41e580830cdd 0x1b43fd81250222)) (q (w 0x11443d0810d0f5e 0x1d7440781c303f2 0x34e45ab856f0ada 0x3bc40285430a2a) (w 0x1f841c8801706d2 0xe2c1c78229070e 0x43c3df8ce91baa 0x395a00bc18f0eee))) (q (q (w 0x1d5c63340ef8796 0x11e403686250782 0xe2c21e80ef0ff6 0x1ddc08787bf19d2) (w 0x5c26e856d031e 0x3a32077cdd50a86 0x2a9415d881d067a 0x11ac23788190b96)) (q (w 0x114407787ef16d6 0x1f841c785430ada 0x1efc6748dd5070e 0x1d7400b84dd021e) (w 0x1b5c231856481df 0x1a1444a8d511b7e 0x13bc1d686bf0d8e 0x226a092c33d09e6))))) (q (q (q (q (w 0xaec40c825f08ba 0x1b43fd8111105a 0x3bc4028125103a 0x8a41c387e10eba) (w 0xe443c6838b071e 0x43c3df8dd519d2 0x3be00b818f0eee 0x206415c84611d05)) (q (w 0xae440c41918ba6 0x159444d8dbf04be 0x1bf41d683370322 0x2cc441686850d7e) (w 0x1b43fd84e50222 0xe3c11483870fc2 0x33a41c8878d0716 0x1ddc08787bf1baa))) (q (q (w 0x6464028017031e 0x1fbc40c83d30901 0x114c23083c508a2 0x1b5c3d385650842) (w 0x6bc6a8815f1b7e 0x1afc3638685112a 0x13cc27783ad0ff6 0x64440e833d09ce)) (q (w 0x1e341c387e1100a 0x137408787bf0722 0xe2c1c78229002e 0x375473d8ce91baa) (w 0x8720c8c18f0eee 0x3a0a077c19101de 0xf0c210849d018e 0x239c550845b1ca2)))) (q (q (q (w 0x2d542d985b71032 0x8a403687fb0796 0x1efc6ea838b071e 0x13740c78777021e) (w 0x2240468ce9002e 0xc2036c0ef0c36 0x2062044c45b050a 0x225404480c78ba6)) (q (w 0xeb436286c711c6 0x207419e84f309de 0x1f846c3880f00da 0x5c08787bf070e) (w 0x175c6748dd50c36 0x226041861a80db 0x1b44028e7b0eba 0x63c3bb8dd501de))) (q (q (w 0x70460b8b2680db 0x3a4153837e81df 0x29c055800b120e 0x1e840c2813d01de) (w 0x63c3bb810f00da 0xda469c406d99d2 0x77c22588050eba 0xc0a077c78d03c6)) (q (w 0x2cc007818d0c22 0x1a1433c881d035e 0x1afc36186c516ae 0x256418c831b101e) (w 0x20408683af122e 0x1d743d082b108ae 0x15b473d823108a2 0x1efc127878d0a86)))))))) (q (q (q (q (q (q (q (w 0x3bc03687af021e 0x63c3bb801709ba 0x1f841c5838f0452 0x206c6748391070e) (w 0x204092400f9baa 0x4362e78d108167 0x39e403e881919be 0x1c9408f85370382)) (q (w 0xac405987a1030a 0x1fec03687af0f1a 0x2254007880509ce 0x1efc19e83ad0d8e) (w 0x5c26e80ef021e 0xe3c114818f0eee 0xe1c3f083910716 0x6ea059cce91baa))) (q (q (w 0x4960c2811f03ea 0x3e406d8009158d 0x22d44cf84d4831b 0x6463d38e0d0d9e) (w 0x99c0ac84d10821 0x159422880bf04c6 0x310429b88e714fa 0x2b1c46e86ef00b6)) (q (w 0x6340c882f5159e 0x139c3fd806d0f4e 0x1b1c44a800f100a 0x43c3df833d075a) (w 0xe4400b84dd01de 0x1d7401e83870fc2 0xe2c1c782290166 0x63c3bb8ce91baa)))) (q (q (q (w 0x1e46c08564831b 0x1fbc210853b10c6 0x1f404780fb11ee 0x6bc0d680870016) (w 0x1e340af81870312 0x1b43d7810f0f7e 0x1f8400b84dd01de 0x8a401e8391070e)) (q (w 0x33a46ea838b071e 0x1e840c6818f0eee 0x2254059875d024a 0x1fec35f86c70d0a) (w 0x139c27984ef075a 0x201408787bf067a 0x5c26e80ef001e 0xe3c114818f0eee))) (q (q (w 0xe441c387e10716 0x369a043cdd519d2 0x2c10d80f90246 0x35c3ed82311026) (w 0x2c7c2db826d0bd6 0x43c440868d020e 0x1f84077806d001e 0x2d5c1b48391070e)) (q (w 0xe3c1148087103a 0x1ddc6748dd50716 0x2ce00b84dd031e 0x3e406d818706fd) (w 0x18846a18aa0820f 0x4961e083c30a8e 0x86c02188e70e49 0xda46d3815702b2))))) (q (q (q (q (w 0x1fbc04782ae831b 0x108423e87a10d5e 0x1efc47383c50462 0x1fec26f84e50f5e) (w 0x41c0c680fb100a 0x2074059827b024a 0x3bc036800f010e 0x1ddc00b84dd0fc2)) (q (w 0xe3c114810f031e 0x33a41c383910716 0x379c00541919baa 0x25ec10d841d08da) (w 0x17ac1188ad515be 0x374021864501ae 0x6340c883bf0b6e 0x2cc13d8125020e))) (q (q (w 0x3c043881d06d2 0x1374077806d021e 0x8a40c78777002e 0xe1c3f0838b071e) (w 0x3e6ea8ce90722 0x614053812d0381 0x1a2441c89ba802f 0xc34662824a80db)) (q (w 0x68451b4087801e 0xe9424a81371b96 0x67426340b3801e 0x236c03280dd8ff6) (w 0x1e340ed83ad0d7e 0xd5c3bb80b30722 0x8fc40e8ae1066a 0x3ec143822905ca)))) (q (q (q (w 0x14007837b1c92 0x12243f080690012 0xd64021889e81df 0x6942a481a10166) (w 0x14c44f986570f62 0x3924077857b0c06 0x23740438229001e 0x1a40048005050e)) (q (w 0x14ca059c37b129e 0x284c2bd82e50f62 0x1a400780b31a2a 0xa1c114837b129e) (w 0x15ac56040b3810e 0xb3c40288ef0a62 0xe1c0248a6906a2 0x253c11480690166))) (q (q (w 0x21c007837b050e 0x23c18840b38f5e 0x1a140d681af01f6 0x3c0e483ad0d7e) (w 0x3bc1a587e081df 0x2c3d08cc5066a 0x6240c381850f1a 0x27940af87af02f6)) (q (w 0x3492059c00f0166 0x3c662832d1c8a 0x2ac415440ef86f6 0x2c01282431856) (w 0xdec0778189030e 0x960598087001e 0x236c68a848901b9 0xeb450f86bf0c1a)))))) (q (q (q (q (q (w 0x20743bb81cf033a 0xd5c3d08c6b0fc2 0xcd4568835106b2 0x9e423382290cbe) (w 0x39244f280fb04ee 0x21c00780b3004a 0x236c26387fa804b 0x164456540878d7e)) (q (w 0x24046728ceb04c2 0x2ce05c83551a1a 0x37fc00784491225 0x39044dd40ef804a) (w 0x1654083c60d0c16 0x28c43fd80fb193a 0x2cc3f083470262 0xcb408e87771bfe))) (q (q (w 0x3c19580ef103a 0x41c301410f804a 0x28c41a3810f0af6 0x1fec3bb80ef103a) (w 0xcb407d8131023a 0x37fc05987e10656 0x2aea083c025001e 0x2cc12e836f0892)) (q (w 0x41c012800f1bfe 0x3a1a087c1410c56 0x33bc3c681258ab2 0x1f846ff83ad07fe) (w 0x60c37c86c90282 0x63660d8804826f 0x150c03181bd0386 0x14bc29a860d0a6e)))) (q (q (q (w 0x4dc26384890c0a 0xcd400581831932 0x1fec093812d020e 0x2cc08783330262) (w 0x43e012800f1bfe 0xccc12e830d06dd 0x3c0128dff0166 0x28c40874137820e)) (q (w 0x50409b80fb0262 0x150c2b7410f8c56 0x294c005413783f2 0x27bc65484951672) (w 0x37fc00784dd026e 0x65c2bd418f823a 0x182a0c8cbc9092a 0x180a0cbc00f0892))) (q (q (w 0x1cc4319860d0892 0x63c083833511b6 0x43c3bb811d0666 0x201a0d2c00f004a) (w 0x180c3068c1b0b9e 0x14c43a685370b2a 0x1f403181c303f2 0x230c00581c10376)) (q (w 0xcd412282470f5e 0x8c608e83330456 0x90c1d885d10611 0x2c0e181f50d92) (w 0x18cc27f8c1d0e76 0x180c1e5860d0fde 0x1314118857b101e 0x65c244849b034a))))) (q (q (q (q (w 0xccc0c781910ff6 0x43c3bb8357023a 0x3c6ff80b30fc2 0x43e0838335004a) (w 0x2aca0c7ca031ccd 0x1bf40c781c313b6 0x137404384c711b6 0x4b4491800b0ff6)) (q (w 0x149c2a1854f01f6 0x122424d84950a6e 0x181450b83330b12 0x3bc11487770af6) (w 0xd3c1ad89130c2e 0xcd4087881d06b2 0x3c05987e1020e 0x131a043c0251bfe))) (q (q (w 0x40c0e780b39536 0x185c50f881c81df 0x1224083c6050c1a 0x73c6ff800f01de) (w 0x43e01280870f42 0x43c3fd8495020d 0x37fc00787e1039e 0x943bb80870f42)) (q (w 0xd5405c4107866a 0xf5c47385e4831f 0x21042bd800b07b6 0x2f2424a8b39197a) (w 0x6460128dff001e 0x65e50b85ab11cd 0x185c57e89230af6 0x13740c88a311226)))) (q (q (q (w 0x37fc007818f020e 0x16342bd4107804a 0x3c0c7cce51226 0x69608380251bfe) (w 0x28c4087c347021d 0x1f8440e87770ff6 0x1eba118c1a50172 0x1cec36485d705d6)) (q (w 0x181426e860d0c66 0x2f2424a81910af6 0x1f840e783470462 0x3c0d2881d0172) (w 0x6963bb80870f42 0x43c3fd89e91791 0x43e3bb81a5001e 0x8c626e81911461))) (q (q (w 0x2074118810f1531 0x43c69d8ce4821f 0x37fc0078107034a 0xd6c0c74107804a) (w 0x41c0128dff001e 0x18742498604821f 0x6966f2829a831f 0x8c62bd85950655)) (q (w 0x17ec11fc8bb1431 0xefc28989bf0ada 0x354a125c543001e 0x2f644b88a1f0852) (w 0x2a2c1cf860d0bf6 0x9762a183c50b92 0x97428983f90495 0x92e00785431cf6))))))) (q (q (q (q (q (q (w 0xa0450f80df0d41 0x18342fd839f175e 0x239c1e285c90cb6 0x13740c889ee84bb) (w 0xd5c1a682290496 0x8c419a83530fc2 0x43c40e800f031e 0x37fc04387a1020e)) (q (w 0x2b0c4df4191804a 0x15ec2e781910c1a 0x5d4402825d077e 0xd3411487a10496) (w 0x41c1a987e106ae 0x20740c78231066a 0x946ff8087021e 0x175450c4263801e))) (q (q (w 0x306c29b89bf0bf6 0x5d412e83bf04c6 0xd4c3f0824b100a 0x1e84087881d066a) (w 0x8a42e78191010e 0x8c40838357069a 0x946ff818f0af6 0xf2c49c4191801e)) (q (w 0x176439887ef0e1a 0xcd4115859f0c62 0xcb41998819101e 0x43c40e85d311ca) (w 0x2f243fd86030c1a 0x1152118c00f0322 0x21c3d0833510ce 0x1ebc08780b90fc2)))) (q (q (q (w 0x18b4262424b8462 0x8ac37c871308aa 0xac4125832f0daa 0x1e846ff8e7b0eba) (w 0x122440e8107010e 0x43c05c87e10c16 0x203c1e582310f5e 0x3c0c88bc90ff6)) (q (w 0x1c9c2b1424b804a 0x226437e81af088e 0x1be437a88db0d1e 0x92c40289ef098a) (w 0x122440e880f0796 0x6445e487fb0c16 0x1e84047810f001e 0x92e11887af010e))) (q (q (w 0x320c12ec5cf1031 0x282c12e42638dfa 0x6bc0af85310826 0x9de04782630d0a) (w 0x19d411585cf0349 0x158c19a8707065e 0x27bc13b85371836 0x180c306881d100a)) (q (w 0x1f8400781911792 0x1e84047810f0172 0x92c11887af010e 0x92e42d8632834b) (w 0x13742618cd70ad9 0x1b54374873b0496 0x150c73d875d0562 0x1e846ff808f034a))))) (q (q (q (q (w 0x183440e8107010e 0x6445e487fb0c06 0x43c05c87e1001e 0x3ec11887af004a) (w 0x15b40a8832c84ef 0x9ee2a188bb1162 0x1f843068a450e5d 0x9dc3f7827b13de)) (q (w 0x41c0c7860301f6 0x6445e4881d1bfe 0x9408780b9001e 0x11b40d287ee84ef) (w 0xcd4687875d189e 0x63c04387a1065a 0x2e43f0800f1bfe 0x1ebc13b8025021e))) (q (q (w 0x1374125427d8462 0x1a242a1856d1072 0x1e846ff8993034a 0x1834087881d010e) (w 0x9400781910c06 0x9f411887af04ee 0x236c398824a834b 0x1fbc13d89ef098e)) (q (w 0x63c40e8107034a 0x1224301860d1bfe 0x6445e487fb0c16 0x9dc0878025001e) (w 0x22c40a6856c834b 0x4846ff85b50a86 0x15b40a688bc8463 0x236c131424b8a86)))) (q (q (q (w 0x20144f7805d098e 0x37fc11887ef0496 0x8c609087fb103a 0x1fec40289ef1d09) (w 0x1d74586881884c7 0x22ec62789d90fde 0x694118845104c6 0x1e8405c87e104ee)) (q (w 0x43c40e8107010e 0x945e48dff031e 0x3c0c8860b0912 0x1d740e987e0820f) (w 0x5d20c8cc4f0172 0x64445e41a58172 0x63c08381c3034a 0x37fc04387a1021e))) (q (q (w 0x6ca012c00f004a 0x300408886f90d1e 0x12243ae87fb0106 0x234c62787ef19b2) (w 0x1efc00788bb10c2 0x21fc0af856f09ba 0x3a043cdff0a86 0x43e6ff8107831e)) (q (w 0x2cb40c7c9550015 0x37fc19a833d0fc2 0x8ac65785e28323 0x1ebc0428df7056a) (w 0xf1c1e5880f0bae 0x19d446d88e3098a 0x18cc39d87310e6e 0x5c430685fb0322)))))) (q (q (q (q (q (w 0x1e843fd8a8b0cb2 0x278c21988190eba 0x1fbc66c8b910912 0xf1456c8c4f010e) (w 0x43c45d886111a6 0x943df800f103a 0x15bc26e89eb08a2 0x21e6ff854310fe)) (q (w 0x15bc0438b811369 0x21e6ff800f0a86 0x285c21989e90b95 0x3c489861714da) (w 0x2d2c59641a59bfe 0x7543f087770f42 0x19dc3ae81eb03ce 0xa342198dff137e))) (q (q (w 0x6ce6ff88050caa 0x1ddc06bc36301ad 0x5d40e88b2d0736 0x79e4028dff0386) (w 0x1bec23684891431 0xe6c06b877719da 0x10146ff81c3165a 0x1eba06bc3c50812)) (q (w 0x131c07d809d11ea 0x28641d584890556 0x1cc423686c911b6 0x18cc3bb875d0e76) (w 0x1f8419e81e903d6 0x139c0f387a101ae 0x10242038cfb0ff6 0x1efc00783c5080a)))) (q (q (q (w 0x196c306897d100a 0x2cb41b640d79bfe 0x3ec0aa8157007a 0x18cc39888db098e) (w 0x2f840c180f90322 0x1efc37d87771bfe 0xf45964191903a 0x6443d0817503ce)) (q (w 0x20142738dff0386 0x20743df86fb0eee 0xd8c0c1818e8323 0x1f843d08b2d0736) (w 0x6443ae81eb03aa 0x146424486fb0eee 0x14ac5c885310ff6 0x35c1df842919b2))) (q (q (w 0x6cc4be865b0c1a 0x1efc6ff81c3001e 0x2a06bc81d100a 0x6465d1818f9766) (w 0x940d2810f01ad 0x64206bc1c3010e 0x7743bb81b391fa 0x72c3d081e10eba)) (q (w 0x153c06b41e78386 0x20146ff81e70f1a 0x107a06bc1c3010e 0xa64039806f1632) (w 0xe7c1ce8229007a 0x5d43d0817117c2 0x2bcc2ae81c31c66 0x79c3c6854f001e))))) (q (q (q (q (w 0xe6c3f0403d9bfe 0xf43ae81eb00df 0xf66ff81e70f1a 0xf43bb81e900dd) (w 0x1be6ff81e70f1a 0x35c03788bd1009 0x34a2037c1c31bfe 0x7643d0875d030a)) (q (w 0x8a41b18777038a 0xe0c1c081c30f1a 0x70c47883b7070a 0x253a06bc3830702) (w 0x1e843ae81851766 0xd8c3bb81c503b2 0xe040e1878d0452 0x71603783850706))) (q (q (w 0x6141bf89511a3d 0x7840e388050f42 0x1e3411482d10eba 0x35c0e283b700de) (w 0x70c1c08383070a 0x72c40240d780de 0x72e3d0878d038b 0x78601189730015)) (q (w 0x6ec46e80ab00c2 0x31fc0ba41e7946e 0xe341bf81e70f42 0x35c03781c302f6) (w 0x1ddc0d9875c80df 0x7240ed81df0f42 0x70c3f0806f0f1a 0x313c3d6406f81ae)))) (q (q (q (w 0x5d630b860081af 0x22820f3c3c30e81 0x1c095423182d6 0x98e49b85e48257) (w 0x3a2213bc0091739 0x83c245427b83ea 0xa161e0848484fb 0x20f2146c1d70d25)) (q (w 0x18ac02e42998abe 0xb3e0e98e0a80bb 0xa12172c34f15e9 0x140c65e42858786) (w 0x136c1ef857a85d7 0x1fec07d84951792 0x1bc0078a61035a 0xc0e2848cbc85eb))) (q (q (w 0x137428a8c071009 0x206415982d68613 0xacc68e43118b52 0xf2c3f785d11032) (w 0x203c30584890996 0x44418483110af6 0xcf440e83030ff6 0x1bf41d783ad066a)) (q (w 0x1a2434288d50d7e 0x1efc417877705ea 0x3c3f0881f0f1a 0x5ec0af806f004a) (w 0x37fc0c481870016 0x8443d8856e8613 0x169c62b83ce8623 0x3541918581046a))))))))) (q (q (q (q (q (q (q (w 0x1c5c3768691091a 0x1abc33388f70d3e 0x158c29d84a31b7e 0x12e45e740d587e2) (w 0x138c1a443198622 0x1c2438586af0d76 0xc8c2c182fb0af2 0x17643d7822f1a06)) (q (w 0x203c21083cb0fde 0x186412785ad078a 0x18fc114859d0b6e 0x13741f7835f0c86) (w 0xe9c2f78c010996 0x1a2446a870f0d66 0x18ac088815f05ea 0x26f43ae424f801e))) (q (q (w 0x26d42a08a150a56 0x206426e8c83100a 0x17542e78b690fde 0x182c587857b0452) (w 0x1bc1c1824f0912 0x2c17a86850dfa 0x57c6ff8189030e 0x301a127c309001e)) (q (w 0x2a1218dc80518e2 0x37fc184824f0706 0x12245a289ba849f 0x130400780dd0eee) (w 0xc44402432f903a 0x18cc188c4dd09ce 0x20121a5c81d0c1a 0x300426e84e710fa)))) (q (q (q (w 0x18141a8c4890a4e 0x444007832f0696 0xc4440e432f903a 0x301c18c88048623) (w 0x1ddc1a886050622 0x93c40e832f0682 0x235437e881f0f1a 0xbd434486851072)) (q (w 0x5ec0af806f001e 0xc240c481870016 0x4c6d6424f9bfe 0x13c6818a7f0c66) (w 0xc4620988248027 0x389218cc3d50789 0xdfc1388297045e 0x1bc416808f0fde))) (q (q (w 0x1efc088824f1bfe 0x173c407432f804a 0x23c086829c8697 0xdfc13885d10fde) (w 0x4441278dff00de 0xacc40c80250f7e 0x14d2086c7e1065e 0x2354263832f8912)) (q (w 0x336c0ce43518d12 0x2da440e84e7100a 0x8bc407835109ba 0x44426081b1053a) (w 0x113c02083e686a3 0x1754249846d017e 0xd4404787ef0a6a 0x16c034822905a2))))) (q (q (q (q (w 0xe04138800500c2 0x4341bf894f0706 0x13046ff806f001e 0xa4c01287bf049e) (w 0x8bc1a588188083 0x1a2c352829d1056 0x1043ae80810362 0x1bc01287bf0222)) (q (w 0x1efc1278dff1322 0xaec0634041804a 0x2982063c82d00b7 0x25dc35f86d90d0a) (w 0x2e9440e833d075a 0xdc400785ef05f2 0x224063410d8222 0x1043d7806f0222))) (q (q (w 0x2263f080250f7e 0x1592063c04105ad 0x1bf41d683af0532 0x1bd446d86c911c6) (w 0xf2c2658a270df2 0x30cc3f78819100a 0x17642e98451189e 0xb0c6bf8035033e)) (q (w 0x943df806f044a 0x26424984890fc2 0x3c305849b0016 0x67e6ff837f04f2) (w 0x1e340b187351039 0x8a41c4810d174a 0x126c005800d033e 0x31c2bd880f0c16)))) (q (q (q (w 0x3c3f080890eba 0x9e4143811100de 0x943df824f06fe 0x22602087af1bfe) (w 0x311c163820d0635 0x1bc0078c33150a 0x20c45b40c791e2 0x1bf4063410d8796)) (q (w 0x434265875d11b6 0x12242ec87ef0796 0x3c2bd880f0c16 0x1e3408884c100de) (w 0xe0440f8229070a 0x1efc127837f050e 0x1043d78dff004a 0x1043d785d70112))) (q (q (w 0x3c4e88bc88083 0xdfc034894e8113 0x2246ff800f133a 0x20142808bce8113) (w 0x12e434286fd180e 0x2c65e82f509ba 0x6240bd81870f1a 0x37fc037808902be)) (q (w 0x1fec24a86050f7e 0x207c00780250082 0x20744ae818c8113 0x137427e8ae9135e) (w 0x14bc29b84bd167a 0x1bc0448309141a 0x18345e4857b0f7e 0x1043fd84950c0a)))))) (q (q (q (q (q (w 0x253a020c00f004a 0xdfc0078bb900ca 0x37fc02087a1030a 0x2c00f826e80cb) (w 0x182c0e08bdf0452 0xa9418a86370c72 0x275c4e882a7053e 0xdfc13c800f050e)) (q (w 0x37fc02087a1030a 0xdfc14380251ce6 0x37fc02087a1030a 0x46c5ea408980ca) (w 0x61413c800b018f 0x2374527410d9bfe 0x2bac506849b021a 0x6141bf82870112))) (q (q (w 0x3c6ff80410f42 0x7dc4f98baa8113 0x1a40de853103da 0x224086894f11ba) (w 0x1e840c2837f050e 0x2e62044cdff0082 0x45459f894f141a 0x3c04480090936)) (q (w 0x37fc02087a1030a 0x3c4e8860a8113 0xa1c01280891ce6 0x1e840c2837f00ca) (w 0x1c0a0cfcdff0082 0x31c446688570b02 0x1ddc3f0875d101e 0x30b43f0875d0576)))) (q (q (q (w 0x3ec0de8d7f03de 0x174c40c85d9100a 0x7044e885d7174a 0x3c24d800b014e) (w 0x1efc3fd819f04f2 0x940448e7300de 0x614032837f050e 0x93e6ff80410f42)) (q (w 0x1fbc4078c7118f5 0x93c5428ba7185a 0x20142ec829f0ba6 0x29c0e085d701f6) (w 0x67c13c849b0016 0x1943fd80891ce6 0xdfc143806f004a 0x37fc02087a1030a))) (q (q (w 0x2e546bf424f801e 0x27445d2824f03fe 0x126c00580a7037a 0x2247398279033e) (w 0x6141bf8287001e 0x1946ff80410f42 0x1bc406e4089804a 0x37640e8105075a)) (q (w 0x67e4ae87770fc2 0x7fc4c480ab03c1 0x2ae6ff81851a3e 0x3c4af87b10c09) (w 0x22402087a11bfe 0x2ac086819e83c3 0xdfc3df806f129e 0x37fc02087a1030a))))) (q (q (q (q (w 0x22401280650ff6 0x3c0f0849b0912 0x39cc0fc81bc8157 0x94055827900c2) (w 0x1e840c2837f050e 0x2ae0328dff0082 0x1a40e080fb0d45 0xa1c037894f11ba)) (q (w 0x1043d0818506fe 0x22440e84e71bfe 0x2ac40280650ff6 0x78424989d313ae) (w 0x244a020c00f0112 0x4143df40659a32 0x3c3028489098e 0x236c40e84ed004a))) (q (q (w 0xeb450f86bf0c1a 0x1ddc40e84ed0fc2 0xe1c012876900de 0xe3c00780650082) (w 0x1961bf82790082 0xbf425680cb05c5 0xd044b28143063e 0x1ae434084ed020a)) (q (w 0x22646d87310df2 0x39ca032c18500c9 0x1940c2837f071e 0x1962608041004a) (w 0x1d8467a85cf1b29 0x17543f540ab89ce 0x2ac3ac88031b6a 0x225419084c7045e)))) (q (q (q (w 0x1afc36388c511b6 0x139c351410d875a 0x7863f2887b033f 0x1a8c15880ab052d) (w 0x2254086896b1b76 0x131a055cdb90d8e 0x1afc46d80ab11d2 0x14dc48081e11b72)) (q (w 0x7d40a6814b0912 0x2e2429880fb03f2 0x237403481c1037a 0x9400787af158e) (w 0x194260864f00de 0x9c40208387071e 0x392a034c18506fe 0x31c00581150936))) (q (q (w 0x6141bf806904f2 0x287a032c065001e 0x5c449e4069968a 0x20144f788008157) (w 0x225443f80a9012e 0x153c0f686c70372 0xe9c1d083ad02e2 0x10403782230236)) (q (w 0x943df881d067a 0x20143068e12821b 0x22540fc84dd0c66 0x1b1c0a981591072) (w 0xa441d680f90d86 0x4341b68229073e 0xe9c260804100de 0xcf4087811b000e))))))) (q (q (q (q (q (q (w 0x9403287bf103a 0x20144fc8818821b 0x18cc3068a8b15ca 0x2254361883911ce) (w 0x4dc4f741158d8e 0x16c3d741b989ba 0x172408a8d770762 0xe43ae8229078a)) (q (w 0x1bc086803b0066 0x943df833d021e 0x1304032881d0372 0x4541d6405b8082) (w 0x22f2086cba30eba 0x36f4259411583f2 0x275c3d7424f9076 0x10cc08a8805049e))) (q (q (w 0xf145728819021a 0x1efc19e806f11ce 0x104007861f004a 0x13141e5834a821b) (w 0x1fbc26081b91536 0xefc11385cb0ba2 0x150c5408804844f 0x3c30f865b0a6e)) (q (w 0x9c635786aa849f 0x12240868227049d 0x6e402d861f0c0a 0x3c40e810f067a) (w 0x1efc260804100de 0x1fba02dc065004a 0x2254641810d921e 0x29aa087c6d10d8e)))) (q (q (q (w 0x6e630b8b130a2e 0x1ebc0378dbd0219 0x15ec0dc88190bae 0x10430b86051226) (w 0x145409b410d801e 0x2d5c0cb8228826f 0x43426e86231246 0x185c2bd8137100a)) (q (w 0x104007805b1226 0x13a4087825c80b7 0x1ebc3df87770676 0x3782086c57b0bae) (w 0xeb42b686bf09ba 0x4344028543034a 0x244c30b86050912 0x414020806f001e))) (q (q (w 0x1efc02d87770676 0x287a086c02500ca 0x1224034410f8c1a 0x1bc0078a9b098e) (w 0x1ddc19d810500d3 0x28c440e80250f7e 0x16e260805b021a 0x436273833d0165)) (q (w 0xfb421284ab14c9 0x131431985630ace 0x1b1c46d8839112a 0xeb427386bf0d86) (w 0x19aa09bc00f0bde 0xfb421286d71ba6 0x225426285630ace 0x1afc363861311b6))))) (q (q (q (q (w 0x44c09b83ad143e 0x122424d810d0216 0x139c19e864f001e 0x98c48d852e8217) (w 0x183460d85370227 0x3c273810b0c0a 0xcf402d804100de 0x42e01287bf103a)) (q (w 0x44e02085430225 0x1040fc80870229 0x45406e8776822b 0x42c40281130912) (w 0x1304037881d067a 0x16c03280250f7e 0x1ddc54d8a9481bb 0x14445758335100a))) (q (q (w 0xefc2d5892319ca 0x126c00581831932 0x185c302857b0912 0x3c02d80dd1226) (w 0x943df804100de 0x15ec50b8c3880b7 0x3c48986170dce 0x32c13840dd8082)) (q (w 0x50c18f84ab07ea 0x20741a086fb0c6a 0x159c29b842501ba 0x1ae437e87310ac6) (w 0x2a5437c88db0d02 0x41402d87e100de 0x42e27480250f7e 0x10641f980cb0d99)))) (q (q (q (w 0x236c0a28143063e 0x1cec39886810d72 0x306c31984250946 0x18141a0860d1096) (w 0x1bc00785ef103a 0x13a401287bf020a 0x122444180cb8912 0x42e020800f0216)) (q (w 0x3c1b38db701b9 0x3ec26341138082 0x24c430289a50912 0x3c0fb88fd0cae) (w 0x1bf446d80410a96 0x207427385370ac6 0x1f8408587770226 0x1046f9806f00b6))) (q (q (w 0x16c3f0810b0eee 0x60c5288530822b 0xe6c59689550016 0x10408a83990da6) (w 0x16c3f081f711fa 0x22f2085c10b0eee 0x20140ff8087810e 0x19402d87e10216)) (q (w 0x21c020405b8082 0x1d7470c881880cb 0x2cb415582d105a6 0x167c42a4087876e) (w 0x1ae453f410b845e 0x28b437c808906e6 0x3c2f780cb1802 0x1efc020864f00de)))))) (q (q (q (q (q (w 0x18ac02d87a1004a 0x4546f98776822b 0xcd403288050082 0x65e1b28b2c826f) (w 0x65c40e84e7026d 0x4de03288050082 0x185c06e81131b39 0x1fba089c041001e)) (q (w 0x20643d785d518ae 0x2cb416982c1101e 0x44427383b7010e 0xd0408a40878f42) (w 0x44c043881c822b 0x1efc0328805026e 0x1304020806f004a 0x21e020838700b6))) (q (q (w 0x21a09bc4e71835 0x20411a4197876a 0xc8c317875d0b02 0x1b64306820d0d3a) (w 0xcfc30287770cd2 0x122406580150672 0x13240b181610026 0x29845988a2f1802)) (q (w 0x1a3c35c88db1072 0x158c38386fd0dfe 0x65c089881d09ce 0x150c2a788050f1a) (w 0x1bc00785ef0a6e 0x44404384c10082 0x943df805b0f42 0x29840af852e8197)))) (q (q (q (w 0x96400080d48227 0x14e402886eb0c66 0x300426485630ace 0x1acc46a86fd0c5e) (w 0x44c34486851072 0x834101875d0f1a 0x139c088800f0bde 0x9408a87be8003)) (q (w 0x32c06e881d09ce 0x14e432e8050822b 0x2cc42b1856700fe 0x1be446d868f0dfa) (w 0x281c263816302c2 0x183400040518222 0x1e3402884890c0a 0x1ddc10682030eba))) (q (q (w 0x1bc00784e7022a 0x1e8401287bf010e 0x32c06e881d00b6 0x44c306806c8003) (w 0x1e84037800f0c0a 0x8443bb834100b6 0x20740438001100a 0x943df80cb01ba)) (q (w 0x131c0b2808880a3 0x1e340288489140e 0x84410587771462 0x37440e8001100a) (w 0x1efc3d081110196 0x3c2f78025010e 0x1304020864f00de 0x13b4077400180b6))))) (q (q (q (w 0x22ec16787ee80a3 0x13741fc856d1032 0x1ddc107875d0166 0x20142a1806500a2) (w 0x3c2448493021a 0x1e84088804100de 0x943df833d00b6 0x8fa028c0010fc2)) (q (w 0x150c295856d0852 0x181430e84dd13de 0x3c02084c100a2 0x144302860d143e) (w 0x1f84037800f067a 0x14601287bf0002 0x201440c88b51259 0x1ddc6978d2d1cea))) (q (q (w 0x1bf41d68d0b066a 0x57c37c88db0d92 0x185c0888a07098e 0x2bbc5834065801e) (w 0x2404491826b0b56 0x15ec244806509ba 0x207448986170c0a 0x1efc3d087e100a2)) (w 0x1040378025001e 0x28c00100b6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12953469015),(1,220453289410566),(7,242),(8,2312449739784081361135499582111767),(9,4192962067565624963148821678747610063980158991),(11,842273747377578119),(12,846849518089030855946956030024),(16,133603213631566),(18,1499314),(22,86445280363774218103635990),(24,12987016787981905813536),(30,936850987342897185),(32,2064562),(34,1121499123834839191),(35,7379494858986439647366),(36,106115153797167),(40,12483706967),(44,9150666050926625734753),(45,11946680407),(46,1035928528602734689),(52,53801663481281436312862742),(53,9298280512273448853676),(55,1458209),(59,544755278406032920444406988938),(61,123158255820847),(68,6957173539756478022558477596229657),(78,788217356233130129),(82,1121502422638190767),(85,87421711753366),(87,927837191354318991),(88,963870386419859607),(90,1013397337870090382),(91,537329149327595157081480634511),(92,16644579511),(93,10588994101594923728925),(96,8265006121922442952737),(98,515044718053547161499015979144),(99,788217356300263559),(100,708186330525489717430808944659),(102,1072111387911702669827462397966),(103,6937411062853300203674309803769935),(106,2157985701493418760629517609894028228553257134802367332358),(107,68009899714168029768286241),(109,116560246309013),(115,116008879775878),(120,65289927079803932852248712),(123,544757696257681158551681302668),(126,12953509966),(127,569517102945257196904988704902),(131,16980287666),(132,7932924206644854997131),(133,36574175471421784959868953),(135,9039449580055466278944),(139,1008911880251736097),(146,1139534414273044637),(148,1094493471136538771),(149,1035946125621125267),(155,36574286124867380379582496),(156,968389380350853254),(158,8929066404873044705419),(167,8782877627634299040958023794376726),(185,58035339135439730027274273),(186,1139547611231699154),(187,1080987069696835665),(190,7932942212797027139718),(198,67704310532953211710930976),(199,720663361352769670),(200,720663361822539921),(205,557138306314228841378277933192),(206,117657945710681),(207,61056436032702362929070102),(217,87971601784977),(218,12987016787981636984849),(226,123147517157405),(229,123155906789409),(240,41210550782040609071972513360243851286),(243,1139544312495481045),(267,10552186154348875866134),(270,1433702),(272,222104838832168),(280,824246153520504977),(283,299615645461891771488432029721),(292,1035929631336022183),(293,1139534414742757527),(294,5111642644108036047927687804731526),(299,33853797224871843798065196),(303,1974350),(305,14765670539),(306,55617118610871343442477204),(309,136905573990569),(313,67707483715257492971773985),(315,113262248255635),(317,842269348257276049),(318,123708950913169),(320,8117513250619136376978),(322,8855410050012112601245),(326,34155733486838174628306975),(330,133605830647955),(336,133055940870240),(343,1000275198816509534727385038862),(348,1842034374364004401),(350,106114953126063),(354,42041886280970012701146392644845707433),(356,1121528811319910560),(357,9150593986187239162008),(358,133603213631635),(359,34155069282441684479819793),(362,616562149648228911029689663622),(363,1892398),(365,72542670448848202592682128),(366,1080969475564880016),(367,1072112596985051201050039861270),(370,76473745650164369345388712),(373,1094498418938814599),(378,10552339325116261589018),(379,8486430102296889712670),(384,7626493056676983223126425174900808),(385,1121529912307687559),(386,599232499111764944048062873743),(389,7600770210677578539041),(392,12323339334091253866566),(396,954876934147858567),(398,11438017184404234190895),(402,12617969311017995788313),(403,326708294157513406181957256344753058005006),(404,1121520016837697739),(407,13557252179),(431,1121529912375124149),(432,1121529912375025817),(459,69521167673662056447795350),(473,8486466127797655748697),(477,9187451436740136829100),(478,216059672625224),(484,3579060206902842753046),(486,1008911880251703329),(488,827042477460455760500823244872),(497,1121502422638190752),(498,1008911879848984609),(500,864776900026572833),(508,1085491220020134100),(510,972895731106586825),(524,12618009843414642122777),(529,83571004416057),(535,7564079388915934544008),(536,114912522731674),(539,1008893188419747873),(540,6715326496793754263686),(550,8523224525001301680266),(556,1837530776011939919),(566,116562259992721),(568,1139544310817661106),(569,1139543211977072800),(573,4543735154348461147870203851563030),(591,299616552525263421529146122272),(596,931043344219167655751412285492),(607,995394484165582994),(615,8154438275511772299406),(620,1892430),(638,119311441690777),(639,113810125013131),(646,1085491220019675289),(654,1117015867454570648),(656,1013430876330262673),(657,74961665925842512922214550),(676,14832697501),(681,9187491980133442781341),(683,1121520016233332893),(702,616567892340979451651708567686),(706,842270998598467723),(709,75264635376620353927921863),(715,139102315061402),(716,1072114108290007758317241499670),(720,23879015370789649801011222),(721,7896026202252887867535),(722,869290946692645017),(724,1121528813870317752),(734,1117024664621359272),(736,36574286156395326617550880),(739,11843318655411645177888),(742,9150512881256066572303),(751,36574175493949131160223792),(755,9335169515514548904070),(756,623997044361407779714067169424),(760,133605830877331),(772,1139544311555858619),(781,1433678),(787,1121499123901980838),(800,1121530463204868153),(806,37480906526928132957757446),(815,100615985488010),(816,216055242899462),(817,132506251927705),(818,164380478373928),(820,222652312666118),(824,3023169),(825,3514655),(827,132505379938449),(830,3449113),(831,3514649),(833,3416349),(834,3383583),(839,3547423),(840,3187015),(842,220455571390504),(843,279794095952431733781381193750),(844,126456320942227),(849,61056435924611024069853206),(850,3481903),(851,255041945181199821217651351566),(852,2810191),(853,1819518576525467666),(854,869282149592932502),(855,222656742391880),(856,2892087),(857,3449143),(860,3547447),(861,3350841),(862,136355885244595),(868,3547457),(869,1121502422638190758),(872,11806425149669892284448),(873,106115288629401),(874,238048629882912),(875,224306009833544),(876,34456525915544701768908806),(878,120960037904523),(879,932332544376094855),(880,34156139369251542462447686),(882,14508844000472858901004302),(885,3187027),(889,8486340030308973068315),(891,3514711),(898,614086269569752754112901161119),(903,3449191),(904,3481959),(906,968361891486376071),(908,102816619585650),(909,1950089428668399638),(911,157784281120800),(912,7084261359569871495198),(913,133605831188693),(918,1121520014622720153),(921,1896081971361808440),(926,24181431311140196295327758),(927,5131994386817142767799981299720206),(929,1085491220019650705),(930,3383631),(946,702645109115854879),(948,1116998272919207993),(952,963870386016215063),(959,113643491678320666228826199),(963,463043376061025054576750100511),(968,9150404801458388541468),(980,6715398548333900587023),(981,279794095989347741577211330592),(982,864778000343892001),(984,16645005533),(988,963870386419859479),(993,931005871429744064899861381174),(997,1040437629345521831),(1019,1008923974476701785),(1022,9150666047630171045977),(1023,127006143791251),(1028,279803768576640410460558196758),(1030,138553499009120),(1033,120960708993171),(1035,138553901662310),(1042,12322934001327489499206),(1043,14832836817),(1044,34155991763778153507848224),(1046,2398292919958622093326),(1048,9150621011627119288416),(1049,9150593972441799458873),(1050,871584749913088801011032358944),(1051,19647110820264355939139598),(1052,3449209),(1053,299615645461891771489036132384),(1055,1292599621294161976),(1056,133605160050886),(1057,62871780292669494613074056),(1058,3088671),(1059,1697978562063826976),(1060,299615645461932312132019552281),(1063,13872496542763753201752),(1064,710652543034858720026270564384),(1065,510065452140446963264997556246),(1066,4464580488031405129753),(1068,36573843430029008950460454),(1070,1117024664621293736),(1071,111610229284998),(1074,120960373112966),(1076,968386083359498375),(1077,1008911880251637793),(1078,824246153520562329),(1079,1094477525801844870),(1080,1013406134097330321),(1081,1013428127820030159),(1082,11437526296992653131814),(1083,12987516755712211083296),(1084,837771247731761298),(1085,995401079087431744),(1087,123709823385754),(1089,1139547611231568050),(1090,1013424278857834649),(1091,842267148361449518),(1092,968361891486441614),(1093,968361891486449817),(1094,932341340871843994),(1095,8486466157489234174016),(1096,8892199937223676919961),(1097,6752269527285920596103),(1098,3514721),(1099,279803768724178326555694850080),(1100,3481935),(1102,1139543211977146528),(1105,29319845686869884500394006),(1106,10537361542),(1107,162183602864200),(1108,123708816728209),(1109,123709890896079),(1110,711654513233231905),(1111,1013430876666159264),(1112,1139534414675706009),(1113,139103322218696),(1114,139102114128026),(1115,26297162157928485549760526),(1116,106115422937267),(1117,123709286916303),(1118,139103322112160),(1119,1013430876330262681),(1120,87421577478278),(1121,10671579270),(1122,3383607),(1123,36574286156372784414244886),(1124,1445722008624758840),(1125,11843201539279130247199),(1127,2810167),(1128,195611453197918226425913270294),(1129,9335065930524431892640),(1130,3449175),(1131,2810143),(1132,26599578080260235488083990),(1133,3383639),(1134,95669055742095),(1135,2547999),(1136,1292563332980850710),(1137,3481969),(1139,16980353224),(1140,9150593984536427307062),(1141,12654903332112488210463),(1142,136903694680241),(1143,9187573042176412975271),(1145,932347937941610635),(1147,213310893555784),(1148,102815008776326),(1149,788217906391629963),(1150,87971601784979),(1151,842261101920067731),(1152,1139547611231617208),(1153,12953542824),(1154,102815008735374),(1155,115462546604170),(1156,788217356300238987),(1157,842269348257251467),(1159,1859791),(1160,113813077770374),(1161,1139547611231699122),(1162,842273747645841542),(1163,2398292928205429145614),(1164,118208238706835),(1166,5030631860934444735308793803636880),(1167,34155733468823776454246414),(1169,1139547611231748312),(1171,34155069304946488477171729),(1173,139101174399144),(1176,14832279698),(1177,26599578080260235488075790),(1178,75263786704774878870053000),(1181,11806208971939372072977),(1183,968376735967207562),(1186,113810124980367),(1187,65289669010057027776749704),(1188,968361341193633926),(1189,118208171565207),(1194,55616823422433217888854151),(1195,136352327213111),(1196,2398292928205697581070),(1197,9298167931629888307354),(1199,120960373448863),(1201,85222285721734),(1202,13872496542762075086873),(1203,108202661326189092844003375),(1206,11806461178466844147744),(1207,968389930576674995),(1208,139102315430088),(1209,113260436381843),(1210,1445686270402904086),(1211,2398328961401299927062),(1215,1013429227600077003),(1220,1013416029702013078),(1221,1085491220020134095),(1222,96217938935951),(1223,1080969473349263407),(1225,10551893420373096783894),(1226,8486470663288824971407),(1227,83566574952471),(1228,7969961830324536705174),(1229,1013428127551529110),(1230,133605092835482),(1232,136355885236378),(1233,118211594215559),(1235,936862535503896711),(1236,138555109621880),(1237,114912791191690),(1239,123709622509772),(1240,968389382498336903),(1241,1013430876397363357),(1242,136904298930380),(1244,15101305032),(1247,1139544862251253964),(1248,4888645092303967519637040748986520),(1249,9187577558973267247304),(1250,1121515067424448672),(1251,34155991687204313848086545),(1252,842260551761551505),(1253,9335147007962980688079),(1254,106115020226720),(1255,102266796662930),(1256,1859759),(1257,138555110105300),(1258,100616656593031),(1260,132506252378321),(1262,1042418959786412277015595376678),(1264,123709555318944),(1265,9150598488137598763160),(1267,106115221528736),(1268,1974499),(1269,123709823721632),(1270,9335169527060628766873),(1271,123159664599129),(1274,954875282531164297),(1276,12987016787981636993041),(1277,133605160050838),(1278,100065759666233),(1279,133605831123098),(1280,1013412731167121555),(1281,12986944727638752886809),(1282,118211594494102),(1283,26599578134303431016529942),(1284,8154411254464099434638),(1286,14094540954),(1287,806231205188165770),(1288,1040449724778430602),(1290,1013430876196315281),(1291,139104597278893),(1292,120960373604556),(1293,16926990841650492131688462),(1294,1121529912979284173),(1295,4464634531777360625696),(1297,1941725),(1298,1544788004408262688),(1299,29319698144468883111936022),(1300,123709622419609),(1301,716158662213771398),(1304,136353804386393),(1305,932345738918355079),(1306,111064097464459),(1307,87971601817742),(1308,29319698112943136233275424),(1309,26296202859679909463449626),(1310,26599578134303431016497166),(1311,29319698112917294823981078),(1312,26599578080272879938953242),(1316,8929264569304701395113),(1317,238048629948448),(1318,194068164837408),(1321,118761685926023),(1322,62870636635062723996123271),(1323,8486475169637500305608),(1324,1085473625417654288),(1325,111225344855148633803726895),(1326,1121520017039089872),(1327,8486331036855090659496),(1328,10551929453568162258970),(1330,37481017459623294560436276),(1331,702645114417717281),(1334,1139547611231781084),(1335,623997044361407791257462669479),(1336,9298276039463033012434),(1337,1013428677173059743),(1338,75264118786712700272099528),(1339,34155733486843122430631968),(1340,29319845686895725909377038),(1341,76473745663680668268716211),(1342,115462278439051),(1343,11437373169657520209951),(1344,3579082729848245256224),(1345,4464580488581832179744),(1346,136902151184556),(1347,9335147005763957432527),(1348,806232304901111955),(1350,100949475365906288218857546),(1351,1040450275608510671),(1352,4464634531777360429081),(1354,12618009843415447429145),(1355,990911229328965786),(1357,188570606698528),(1358,12953387165),(1360,9335174029560409325768),(1361,14765604891),(1362,1139547610761756872),(1363,14764630091),(1364,34155991687204313848217632),(1365,133605092352135),(1366,1139544311555858642),(1367,133605428469966),(1370,972895731106177177),(1371,569488992246678782149585657888),(1372,1139544311555875029),(1374,103375628089503363965288518),(1375,116008611299462),(1378,64684246680382504472526987),(1379,9334894772295564476554),(1380,1139544311220289714),(1385,118207768879242),(1386,1089992070465749194),(1387,828762947488833683),(1388,1085491220020101280),(1389,932333094467477639),(1390,990905181410640010),(1393,16980074664),(1394,1139544862318362829),(1395,8929264565456209174663),(1396,136903762043084),(1397,136903761952921),(1398,1121502421899804825),(1400,1121523865061171353),(1401,133605428011155),(1403,3579060207452397232153),(1404,918831641232777354),(1405,106114214731921),(1407,1121523865061089449),(1409,65288746528717261354746001),(1412,1139547611231625431),(1413,53199119357155448965939336),(1416,76473745663681218024734920),(1417,9335174031211086110920),(1418,86867928424477),(1419,6715326495144419672203),(1421,76473745663680668939722921),(1424,9187564044322335940742),(1426,1121530462131069129),(1427,716156463526068362),(1428,1013424279059169433),(1429,7637672709877576908938),(1431,34155991763778151293124625),(1432,10551929453568162258958),(1433,121510599155912),(1434,1585381974309830744),(1435,120960373383315),(1437,1121529913046376658),(1438,8966158070098450612428),(1440,100059920670745),(1441,1117015867454570701),(1443,1094477525197996179),(1445,869291496448450713),(1447,34156139369260888915304480),(1448,12987052816778589241376),(1452,1013428676837245085),(1453,544988887400325145),(1454,100949475365900790123339790),(1455,9335174031760506552529),(1457,16926990841650492131713038),(1458,1121520016837714127),(1459,8486430081957669707854),(1460,1121523315305357481),(1463,76171514204269011489185972),(1464,824246703410585742),(1466,972895730905047175),(1467,716152614832693382),(1469,86441406191725022686732313),(1470,73449032767654550889013386),(1471,102266796220470),(1474,1842004685268148230),(1475,123709890822301),(1476,115462278439071),(1477,102816485294234),(1478,557138609431271579060576419984),(1479,133605831155925),(1480,14765605011),(1481,1013397337870123150),(1487,614086269680446730454357508248),(1488,34155733468823776722681870),(1489,87421443252359),(1490,1121529913046163637),(1492,85221950218374),(1494,7933036814230610911367),(1495,139102315413658),(1496,534854175943384603354314457224),(1497,87971601719435),(1501,1135012671227527324),(1502,1135012671227568284),(1504,968361341193699466),(1505,968372336846889098),(1506,8966135548799832473746),(1507,118761685377159),(1508,133605831139506),(1509,133605831139509),(1510,8966135551548611543186),(1511,1117027411990945979),(1512,1441187618107924497),(1513,968391031765778567),(1515,8523224525001234464906),(1517,9187577545775906037912),(1518,175934745804832),(1519,116009148244110),(1521,86871888822305),(1523,963870386017198219),(1524,13873054991866326212696),(1525,824246703410520199),(1526,1089992620221554834),(1527,134156727926962),(1528,4340948218881719101721666196332686),(1529,8486511180284925698087),(1530,1008893188151312417),(1531,1139544310079357082),(1532,1049465171377447046),(1533,1035947225669755014),(1534,927828394320977935),(1535,13577312602188029632529),(1536,12617969311018801094687),(1538,7600896314770914394139),(1539,12987070831177165439005),(1540,26296202859679909463449614),(1541,12322934001327489499150),(1542,7600923336362504347663),(1543,102816283967647),(1544,788217906391621767),(1546,9298276039463032791218),(1548,64987511270063823201181838),(1551,8486466149785069477952),(1552,1121514518809747640),(1553,65289410570967669760229511),(1554,123158188507169),(1556,136901614207129),(1558,1080977169931051089),(1559,8264857502583775559738),(1560,102815948431406),(1562,968370137823658119),(1563,837756402579759239),(1565,510083890325488161882828259462),(1566,8264843959342521901081),(1567,8265069192107898028065),(1569,9298276039463033053394),(1570,7600878270131204579382),(1571,1121502421899878560),(1572,65289927304997658451706002),(1573,6494042137350181625991),(1575,123709286916241),(1576,8929188015255713890442),(1577,120960373448861),(1578,1121524415823773900),(1580,9150404799260976144438),(1582,1121523865061171383),(1583,10335526995),(1584,1117015863091470423),(1586,123154966519841),(1587,1080981022584717456),(1588,1117015867252736089),(1590,1013425378637856907),(1591,75264635367604908268863694),(1592,123159664853081),(1593,8929061902373466046630),(1594,1085491218744606873),(1595,64987511229527029246443655),(1598,8855364996965891448886),(1599,123705796829338),(1600,1013428127618662560),(1601,12987016787981637378080),(1602,123709890961623),(1603,1008925627905581208),(1604,123158188392481),(1605,1974318),(1606,101167351849095),(1607,824246703410618515),(1608,7084252339176946802713),(1609,85772108046369),(1610,74961702814824861019668632),(1611,126457662332999),(1613,824246703410593945),(1615,6789226074074862731402),(1616,16712007861),(1617,8265069165717538734161),(1618,131956832059439),(1619,136354877808745),(1620,1094492917622554763),(1622,1040450275608486038),(1624,1094498418939207840),(1625,8929093428670369226921),(1627,9150548930945954291766),(1628,13872496542763753201720),(1629,134156727894231),(1630,133605160050823),(1635,6899911046515666509959),(1636,105563586494497),(1637,136903225057464),(1640,864778000343957537),(1641,100616052662419),(1644,133605428486346),(1645,1013416030842986649),(1646,105563720744993),(1649,8486430115490425069607),(1650,1139547611231748280),(1651,1523827),(1653,139104932995265),(1654,702645114417979425),(1655,123158188458017),(1656,1121528811319795872),(1658,9150620988537844391975),(1659,133605092442262),(1660,133606300901577),(1661,133605092892873),(1662,133606300901530),(1663,12322780866295170981919),(1664,100949106358957323512569887),(1665,11437373169657520111647),(1666,720663361889624199),(1667,1441214007527989280),(1668,1855545173246074912),(1670,1121502422369714342),(1671,2398328957001978265617),(1673,8855301948225745174700),(1675,65289927304997659861041304),(1678,1695790),(1679,1013416029702013070),(1680,569517103203394484604563046422),(1681,123158255820974),(1682,102814740267142),(1683,133605428256915),(1684,788217906391629969),(1687,1121530462734844057),(1688,1013428677307007121),(1689,123705595469969),(1690,792729753094307879),(1691,1013428677642551441),(1694,23878683279857277890461727),(1695,990907380769865931),(1696,1013430876934668495),(1698,1094498419274686609),(1699,123709823328401),(1700,136904298963161),(1701,1121520016233693344),(1702,62871263855890825760325768),(1703,1823983689688825871),(1706,1121530462734917785),(1707,73753441132027985081565363),(1708,14508844018487257410486289),(1709,48362899542837422411882630),(1710,1139544311555612853),(1712,1013430876397731993),(1714,1121520015696437393),(1715,1121520016233603229),(1716,1441218405574565920),(1717,9150512902143969075257),(1718,136345952133207),(1719,9298276030114096889970),(1720,170978420654112),(1721,36572404372303933834838048),(1722,215425445518922518159746662431),(1724,1950094375933706257),(1725,1013428676904624273),(1726,100063678832697),(1727,76169411027718040785748122),(1729,100061396852759),(1730,12987052816778924843040),(1733,26296534905579584641818650),(1734,113252852031503),(1735,26296534905579585849786399),(1736,34155069282443334821085215),(1737,106114953125934),(1738,871584749912597875665628561425),(1739,10552357313124948500494),(1741,3210026233041166532633),(1742,75264635291046463315312792),(1743,123708548259985),(1744,139104933027954),(1745,14508844000472858901004305),(1748,9335174031209408135340),(1749,36573216069575573701394463),(1751,34156139337725794375295008),(1752,26599578134316075467399182),(1753,8855364983771751915550),(1754,2914878323463230324753),(1758,34155733468823776118824992),(1760,1585388571379499040),(1761,1441214007528063023),(1763,2064443),(1764,76473745663680668939780263),(1765,120959836577951),(1767,37783396393906147640672288),(1772,75263159371343042257780872),(1773,55617266144289887205113992),(1774,1121502421430042769),(1775,34155991682700714220716049),(1780,1396214294466838550),(1781,9187573050425635963059),(1782,8486322008206566809616),(1783,106113543676046),(1788,133606837543093),(1789,79171347030045),(1790,1523837),(1791,2064570),(1792,8965959888621007880326),(1794,10551974491763392094230),(1795,86441110935733452277014553),(1796,8855473083357954695207),(1798,113262248444051),(1799,569498361717041308289523449888),(1800,711654513232846881),(1802,8855473044873370263623),(1803,9150512885652569923662),(1805,102815075917974),(1806,4868228962808583673061341435002906),(1808,86867928424473),(1809,9335174031209408176300),(1810,1695846),(1811,5132066197314019215469570044534936),(1812,105556941922329),(1813,1292580927314640918),(1814,255042247670909137507758366745),(1815,111225640025575111036100625),(1818,79172421296209),(1819,12618036865013211848726),(1820,34230825868731988208249214549339930655),(1821,1445699466153213966),(1827,7084234306634415071249),(1828,1094477526070411414),(1830,1139547611231609016),(1831,936843840987472008),(1833,255041944258723001544604901393),(1834,708166386717913395039578611738),(1837,7084387492802749276315),(1838,1013430876665798801),(1839,86441406191734919298015257),(1844,61056435924610470622994454),(1845,9150512907648506642489),(1850,9335174031208602861721),(1851,1089987120515678387),(1853,139103321661585),(1854,990911229328998604),(1855,123709555277984),(1856,1288108110657085466),(1857,1837521980254511180),(1859,1013430875927601309),(1861,2398324455051618361358),(1863,279800745413397015364444094489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c30b826b15c5 0x1612032c0510082 0x19440e406d8312 0x2a6c600406589ba) (w 0x1f043c387b680ff 0x30346d8408780fe 0x2b8a043c0870f6a 0x1b245ee40b38b5a)) (q (w 0xda43dc84c70df2 0x2cc672833515c6 0x19440e89130af6 0x1bc012800f0912) (w 0x402d84c10082 0x220c40e406580a2 0x3c02080650167 0xe4057802e80cb))) (q (q (w 0x15b428f8d470496 0x2c21482410b26 0x61c1df852b0452 0x28641c785d70312) (w 0x1ff2065c57b0a5e 0x110c3198c2d1946 0x3ec0a786e90e76 0xe41378155066a)) (q (w 0xe621e8bfd0c56 0x1da42cc873b0c65 0x263c01c87b918c2 0x18ac260821b05ba) (w 0x287c01640398f5e 0x1ee4630876910a2 0x11ea016c62b0982 0x1e5c3da87e30222)))) (q (q (q (w 0x1e1c3ce40dd943e 0x130427387fd0fba 0x1abc15740ef8c56 0x10fc6d987c10fc6) (w 0x158c2b38c830946 0x1be438384c9098e 0xaac07d85990792 0xcd4419826f02b2)) (q (w 0xd401680ef01ba 0x57c2098ae30072 0x98c3d780f90016 0x1ffc5068c530a56) (w 0x27444f485950b12 0x1834000806f004a 0x187c06585190af6 0x108402d8051087a))) (q (q (w 0x1814020861d078a 0x182c032862b0982 0x1c843c9402d801e 0xb41df8a18806b) (w 0x1040078ac9087a 0x4dc6ba87ba805b 0xa342e787c08073 0x1ca425440cb8f76)) (q (w 0xacc41c869504ae 0x1a2417e822d055a 0x2cc460488d1106e 0x193c01c80cb0222) (w 0xe6047857f07d6 0x32e3da811103c1 0x14dc315864f0072 0x29346c240398a86))))) (q (q (q (q (w 0x3be3cb879d01bb 0xb5c2a185370072 0x44471b40398bde 0x22546c287bb1006) (w 0x3e635f86c711b6 0x3bc07c83ad0195 0x3c01c85370c56 0x16c327806f004a)) (q (w 0x149c24480650002 0xb429280410a86 0x10c2ca826e8073 0x195c11486030b5e) (w 0xebc155838b071e 0x1ed426283cb0f7a 0x1bf408886c911b6 0x139c6c286a30e0e))) (q (q (w 0xcd43b48833006a 0x1bc012800f0072 0x18ac028800100b6 0x149c29b848900ca) (w 0xb429280410a86 0x124c020854b078a 0x2cc201cc00f005a 0x1a3c35c87310026)) (q (w 0x131c50386f911b6 0x1a741e582348027 0x19a410f8d030996 0x34436c88c511b6) (w 0x2341d689770d7e 0x264c5988a61009e 0x8d2021c11106e2 0xf142108d75114e)))) (q (q (q (w 0xec400d83cb04a2 0x235435f8d030996 0x10c34486850d66 0x1fc27584e10222) (w 0x403785ef0fc2 0x124c244806500a2 0x387200dc00f005a 0xfe46a384291546)) (q (w 0x13744748c590ada 0x2a6c262408d8982 0x1eba046c62b011a 0x21e2e785d7010e) (w 0xb3c3e040cb887a 0x130c73d85cf0e9e 0x130406588e918b2 0xf2c3de87b50c56))) (q (q (w 0x6c3da83c5011a 0x16c020806f004a 0x122403280510002 0xe4007802d0926) (w 0xf2c04387bc8037 0x16c0378a9b098a 0xb4244843d00a2 0x21e00080250f6a)) (q (w 0x20c1d884c31c75 0x11443e082bb059e 0x39ec2b683f90e9e 0x21c26e88e918b2) (w 0x10403780250f6a 0x19431580010982 0xe4007802d0926 0x298420f8aa2810f)))))) (q (q (q (q (q (w 0x1be43d7868f00da 0x1bc45b84cb011e 0xb4244843d00a2 0x44400d83bf0072) (w 0x35d416b408d810e 0x13043ee87fd1062 0x1eba065c4e70c56 0x166c2eb822b11a2)) (q (w 0x1d6c167881081a3 0x15b423f80d1183e 0x444260859d0196 0x32e1e583c709ba) (w 0x1ebc2eb8043183d 0x18c439d868f1326 0x18342fd808d0196 0x1bc00785ef137e))) (q (q (w 0x14400084c10082 0xe4016848900ca 0x21c088801b077e 0xf2c2e788028037) (w 0x1be43478042811b 0xfe43ee808d0996 0x403785ef0036 0xb4249848900a2)) (q (w 0x21c0888039001e 0x4c03284e709ba 0x3c2f780870222 0x194028837100de) (w 0x16c3d0802d0912 0x1f8401280651afa 0x272c2b640138002 0x22d4514401b9316)))) (q (q (q (w 0x281c044815f0eda 0x1374088864f1802 0x105c5c688d2805b 0x1224302852b0c3a) (w 0x150c1c8801b005a 0x104037800f0bde 0x194028837100b6 0x4c3ec80250f6a)) (q (w 0xcfc06a402d8002 0x1acc37e86330c5e 0x3434486851072 0x57c0058a611482) (w 0x14bc131860d0f0a 0x17bc244860518a6 0x943da811100de 0x144693806509ce))) (q (q (w 0x1f8a01cc00f0002 0x236c37e81b50ba2 0x943da80391802 0x139c3a980130fb2) (w 0x194000802d0fba 0x1224487860a8087 0x21e37e88db1802 0x139c02185371b0a)) (q (w 0x1bc007802d0fba 0x1f6401287b500ca 0x21a016c0010026 0x14dc43d8d8509ce) (w 0x104327806f001e 0x1f6401287b500ca 0x20fa021c0010026 0x6c530876909ba))))) (q (q (q (q (w 0x1f74306815f1cf6 0x122401c86050a5e 0x18ac020806f001e 0x1f6401287b500ca) (w 0x10c01680010026 0xe62ec8ac6805b 0x281c0af8531083a 0x1ed4088804100de)) (q (w 0x1f640288043004a 0xb601680010026 0x1374273801b0fb9 0x3c3ec8043005a) (w 0x4c03280010082 0x14401c8040805b 0x362a01cc531083a 0x23a4419803902be))) (q (q (w 0x10403780250036 0xb431580010982 0x3c03284e709ba 0x2aa42eb8b668073) (w 0x1fc468782bb0f5e 0x2abc22889d90eaa 0x35ac2b68e7b0222 0xe43f5876f0f6e)) (q (w 0x3c26e84ed09ce 0x18ac020806f004a 0xe6016801300ca 0x35ac088806900c9) (w 0x19431580250f6e 0x10e01c802d0026 0x57c319884514c1 0x1224302852f0c1a)))) (q (q (q (w 0x194037800f00fe 0x180a034c039005a 0x1b5439d407f97d2 0x119436b83010572) (w 0x36142b384250a72 0x1bfc41c807e810f 0x15ec3de859f010e 0x193c037800f0bde)) (q (w 0x1441c887910686 0x943e0862b0082 0xe42ea8065067a 0x102043c02d0086) (w 0x17545f74089820e 0x21c50f408d801e 0x234306803900de 0x17440218065005a))) (q (q (w 0xcf403440878086 0x3952034c02d00ca 0x14bc20b815f1452 0x57c74040cb8a56) (w 0x28a420b88b5089e 0x131426383c70ee2 0x2a6c38f80cb0912 0x195421d40cb8982)) (q (w 0x1b741c78075011a 0x1da473d8a29082e 0x6c45d83910196 0x10c04380690f76) (w 0x1bc012800f0072 0x144000805b0082 0xb404480650c56 0x1ef403f87c08073))))))) (q (q (q (q (q (q (w 0x3c2ea85d10af6 0x361437f8839004a 0x943db88e90f76 0x19431584c100de) (w 0xe42a185370026 0x195c30140438082 0xe400785d50af6 0x3743f540518082)) (q (w 0x150c021833d00a2 0x1bc01680390a6e 0xb600980650082 0x6417e85811ae5) (w 0x1cac2448abd0c2a 0x1abc30286910dd6 0x12ac1fa860d11ee 0x159c31a8633084a))) (q (q (w 0x1be4383873b1b0a 0x193c037800f0bde 0x1e5c3c980130082 0x16c000802d006a) (w 0x292c03284e7004a 0x19401680350f2e 0x1bc012805b0002 0x1ebc41d87a28033)) (q (w 0x17543cf85d90ba2 0x1e742a1801b09ba 0x1e5c01a87990032 0x940078013005a) (w 0x402d804100de 0x106c4b1400180ca 0xf5c59e8baf12e2 0x32f442084d70af6)))) (q (q (q (w 0x10423884951792 0x4e00780010ff6 0x284200cc0251af9 0x32a467b84db02fe) (w 0x1374087402d892a 0x1bc24a80130c0a 0x6400780010ff6 0x18142388bce8033)) (q (w 0x3c00087fb092a 0x1da439940398082 0x136c17a81230d12 0x204c2c987970016) (w 0x10432b895f04c6 0x4c26e8bc90af6 0x1fec24a86050c1a 0xe43da800f0002))) (q (q (w 0xe600c80250c56 0x14bc06f8bc10315 0x136c1cd865704c6 0x15ec01c87e10b26) (w 0x6424a8bc90c0a 0x3c00087fb0082 0x1fec24a80b28033 0xe600780410002)) (q (w 0x1bc0c640198032 0x150c29b84dd0072 0x640af80410a5e 0x1254302860d0026) (w 0x27f400780010ff6 0x4c01c8a0d09fa 0x1fec00c815f092a 0x4e00780250002))))) (q (q (q (q (w 0x21fa00cc20b0add 0x26fa012c18503fe 0x11dc73e4039885a 0xb12020c8bd15b2) (w 0x10e11280b906aa 0x2922028c2390f5d 0x2e41aa85ad19ca 0x176a021c04300b7)) (q (w 0x14646827f0552 0x31cc07086170afa 0x3f421e8d0d0662 0x8a402d81ff06aa) (w 0x19605c8399072a 0x5342058e4d0a35 0x24046728b8f0662 0x16c65982390af6))) (q (q (w 0x2e41aa83990452 0x3f421e85da80d3 0x1b2c1cc822900b6 0x175c172406f8172) (w 0x37fa03ac0b9044a 0x189a03fc0b907c6 0x2e41aa8dff0f96 0xcb416682d4810f)) (q (w 0x1ac537826115fe 0xe0c1c08903198e 0x1fc6ff8627010e 0x176a035c0b906aa) (w 0xe541cc82290472 0x1ac1c383b700ca 0x3f421e80b906aa 0x10c172892a80cb)))) (q (q (q (w 0x1ac03283870172 0xe6403a822880cb 0xe6402d822880eb 0x1ac0328395070e) (w 0x1246e482a080cb 0x16c03287af00de 0xe1c1ca83990452 0xe1c03480b906aa)) (q (w 0x2e41aa83b7072a 0x10c03a404980ca 0xe1c0328d230092 0x1260328d228087) (w 0x2e2021c0431bfd 0x10f402185db014a 0x175c024404381fa 0x1ec64540438086))) (q (q (w 0x174c02140498086 0x10c16480b880b7 0x10c6758dfe80cb 0xe8a034c8b90172) (w 0x32845b782d5059a 0x82c0218ceb18ba 0xcac014804900ca 0x2e41aa8069065a)) (q (w 0x1242e98b208093 0xcb419580290086 0xa605c835500d2 0xa4111805b14bd) (w 0xd5402180690b9e 0x18642c540298172 0x384461e87728087 0x1dac1a387d48093)))))) (q (q (q (q (q (w 0x1264178860a80b7 0xc8417d86d880cb 0xd43d240698646 0x1f8c19e8820806b) (w 0xd1c424406b8f82 0x1d625c862880df 0x328a03dc29114d9 0x8da03fc4431816)) (q (w 0x1fc43b787f31c2e 0x7443bb40878fda 0x4a044c7a1100a 0xba4009408d860e) (w 0x2ce1e584c4814b 0xc7205cc0fb12ed 0xcf41d686bf118a 0x34619e89768197))) (q (q (w 0x35643a833d1ae1 0x14d206ec1ef17d5 0x10da06fc53117da 0x107451a40f98726) (w 0xc8c46784ca81fb 0x43670a87f0820f 0x43e3de81110f3d 0x1f9a089cb7f0f89)) (q (w 0x2bac57841158c92 0x1ef40828774826f 0xe820a7c0b3098e 0xc3411483650a9e) (w 0x22542b1880482b3 0x2f7428884dd0d8e 0x393c0604161866a 0xe640b080c18386)))) (q (q (q (w 0x14442068159073e 0x239c29b8517080a 0x2254501880482b3 0x1ddc3f083ad0d8e) (w 0x101c19a85370182 0x8a41cc839f081e 0x150c186861704d6 0x248c4738cf90ff6)) (q (w 0x355a060c00f02b2 0x58600780130af6 0x1e243ee81df0eb1 0xd6c0b0416387d2) (w 0x56449185ab0182 0x3c473830d0c2e 0x339420589008183 0x30600788e70182))) (q (q (w 0x5663be86490ed5 0x61e3f1845b0fb1 0x6fa060c0c11bfd 0x62e0e1811b003a) (w 0x6540cc88930015 0xa43f783a101fa 0xf42ce82f3169e 0x339440c85311722)) (q (w 0x2c44402842d0866 0x143c28a8aeb06d2 0x137453685bf0a2e 0x4c183822904d6) (w 0x37fc30b80c100f6 0x396c45e403d801e 0x10cc71380290a62 0x2a842bd8161085a))))) (q (q (q (q (w 0x339420585b30b5a 0x8a41358b0914da 0x30403d8013060e 0xf40078dff0c2e) (w 0x21e457983a0807b 0x8a401e836506b2 0x3c03d8013060e 0x43a01ecdff0182)) (q (w 0x131c2628c01188a 0x1fea060c4c505ee 0x3f626e84e7197a 0x43e1c3839119a1) (w 0x35920b0c17b18fd 0xa120c6c55708fe 0x26bc23a8c4f0906 0x34ba0cac8a91902))) (q (q (w 0x32dc3e1419786b6 0x1efc4b6881c834b 0x154462a41b58fc2 0x327c3d741b98aaa) (w 0x56c187815483c3 0x1d740e3878c83df 0xb444fa80c4838f 0x80e30b826a818b)) (q (w 0x366a10dc2e10025 0x89e3bb821f85c2 0x57211ac0130f7e 0x73c3f042378812) (w 0x1e8c0e4878e8473 0xa2c05e82dc8393 0x16f442e8572847f 0x92e18587d88483)))) (q (q (q (w 0x2402052c0a5001d 0x76c3c4424f9c46 0x9465c389b283b7 0x1f1a12bcae515b9) (w 0x367c4dc4115822a 0x93e03d824e84b3 0x70c0b18a3710d5 0x24044da8d9c84bb)) (q (w 0x1e8a130c6171cea 0x9be3f1875f03a6 0x9c63a986631c8d 0x73c0e986630e8d) (w 0x341451b427184e2 0x28cc1e6427f82e2 0x3a142c0290386 0xcc2146c43d0042))) (q (q (w 0x113c0158291934e 0x9ce0148272852f 0xa662a98b650add 0xa4614b80230521) (w 0x1fe440a8b511005 0x1dec0e787a4852f 0x2d0c25d8318853b 0x96c4498b03005e)) (q (w 0x484061823f05b2 0xa404d803304fa 0x96e146803c847f 0x21a4236842f1759) (w 0x70c019809b07ba 0x376a13ec12117a6 0xa24585428d869a 0x3d41ea85188543)))))))) (q (q (q (q (q (q (q (w 0x8f44498b03005e 0x45c14682a10452 0x26c019827d1466 0x96c01481c304e6) (w 0x27bc55b423d8242 0x2ab2139c819103a 0x9f65fb83c50a52 0x96c26e8b751461)) (q (w 0xa1454388bc851b 0x177c41d85bf0386 0x37fc3bb8347051a 0x167c01487e10566) (w 0xbb440c825b103a 0xa162e8800f0026 0x175440789d51a3a 0x3c00982e70452))) (q (q (w 0x1ebc1428e24851b 0x8f455442858bb2 0x1042150c4511176 0x9ca01dc3d50076) (w 0xec473801b047a 0x37fc01487e116ea 0x4c17685d90f5e 0x17542dc8285001e)) (q (w 0x96c2e8828d0446 0xa96458823c84e7 0xcd426e81511076 0x2aa40f3823c82a3) (w 0x54413984510542 0x1ebc1598dff066a 0xa1401487e10bb2 0x20742ea880f0b3e)))) (q (q (q (w 0x4c176881904b6 0xa920a8c5d1001e 0x27bc414423d8386 0x3c22889cb100a) (w 0x20643f082b31bfe 0xa4420b827c84e7 0xa45ba82730076 0x16e42bd85d90f5e)) (q (w 0x1754407859f0446 0x174440c825b103a 0xa34142823d02a2 0x3c00982ed1bfe) (w 0x18042928a1684e7 0x1dfc423852e84fb 0x30dc13e860d0d7a 0x1d7411f81f50402))) (q (q (w 0x13f440287fb165e 0x1ebc14884171452 0x2074407859f0bb2 0x5442e8881904b6) (w 0x37fc1468285047a 0x9cc26e801305da 0x5462ea857b001e 0x11444e588291009)) (q (w 0x8f413984dd02a2 0xa142ea880f0b3e 0x20642ec87af0566 0xbb43f08dff103a) (w 0x96c014800f0026 0xacc41441518ba2 0x8fe50b83a0847b 0x4a12dc7f71521))))) (q (q (q (q (w 0x4a139c00f05da 0x544005800f05de 0xb9c35e823e84fb 0x14c40bc80131bfe) (w 0x9cc01e80290a56 0x179c6ff4285883a 0xa14139803d02a2 0x39fa0a8c27d001e)) (q (w 0x2643d742739b3e 0x9f605087ae8133 0x1b42142cc4314a5 0x47c356428d8b8e) (w 0x1d7415d87e08523 0x13ec2488a568543 0xff452b42a58782 0xb44a58a0c855b))) (q (q (w 0x10c26942af892a 0x323a021cae9078a 0x7f469442bb83e6 0xb0e0fc8c9a8583) (w 0x1eec3b988551015 0xb1e303881a858b 0x26d20cac2090329 0x1432164c56f142a)) (q (w 0x1322166cc751372 0x29e2167c3cb09ce 0x14d429784130a6e 0x1bf46e0852a85a3) (w 0x6bc39e86850826 0x23ea168c2d102be 0x13b419242d382da 0xb6610888be85ab)))) (q (q (q (w 0x90e121824500b9 0x14c2122c2111651 0x6e449142dd8a86 0x33ec4dc41b9849e) (w 0xb962ac856e85c7 0xbb631883a90bc5 0x206a17ac9d11975 0x1ba422242f79792)) (q (w 0x1d846ca880a85f3 0x201c2cf82c485f7 0xb164058bf31006 0x1d640888081064d) (w 0x27e217ec7bb17e6 0x1a3c40284e70e0e 0x20743ae80811662 0x14ba180c819007a))) (q (q (w 0xc1c17980e501d2 0xa6a074c0130a86 0x1acc1168d0304aa 0x8b634586a50d12) (w 0x150c23980411139 0x9562a1852e8083 0x17e414dc60b1035 0x2d72179c4890aee)) (q (w 0x60c47d43078106 0x32ec4b789a08613 0xc365558c768617 0x1c009886f001d) (w 0x2d1c40d430f8012 0x9ce2818272862b 0x1e82049c0930f5d 0x73c3a343198222)))))) (q (q (q (q (q (w 0x74c3b3431b8e96 0x206218dc31b03ca 0x125440d431d994e 0xb9e173881a864b) (w 0x206a174c2e91035 0x21bc40d43278c02 0xcb62fe881a8657 0x127219fc4931035)) (q (w 0x126c40d434b8bde 0xd4e24c881a86a3 0x206a1aac5ff1035 0xbc440d436d8c32) (w 0xbbe177881a85e3 0x206a1b7c8ef1035 0x27fc40d437b933a 0xe46538881a8713))) (q (q (w 0x206a1c9ca6d1035 0x287440d41e783ce 0xe8e55c881a8743 0x206a1d4c7231035) (w 0x17bc57343ab9082 0xf26584881a876f 0x206a1ebc5ef15a9 0x182440d43db9626)) (q (w 0xfa6579881a87c7 0x206a1f5cbcd1035 0x2e9440d43ed9796 0x4f62f7813c87df) (w 0x206a182c5ef0609 0x244c40d43f1982a 0xfd665e881a87e7 0x206a1feccbb1035)))) (q (q (q (w 0x33f440d43ff978a 0x103667b881a8817 0x206a207c5ef13d9 0x357440d44119202) (w 0x10b6693881a882b 0x206a217cb7d1035 0x37ac40d44339962 0x10fe2f8881a8877)) (q (w 0x206a223c5ef0bd1 0x2abc40d4295852a 0x112e66c881a8893 0x206a229cb3d1035) (w 0x4a440d445593ba 0x115e700881a8253 0x3142232cb1b1035 0x5d440d44678bde))) (q (q (w 0x11ae491881a82eb 0x206a1afc35f1035 0x351440d446f94f6 0x11ce6fc881a88e3) (w 0x206a010c0211035 0x392440d401b8036 0x3e2f7800e88eb 0x206a181c3031035)) (q (w 0x2cec40d402d805a 0x37e2f780de88ef 0x206a03dc07b1035 0x80c40d44799b52) (w 0x3f607e881a8407 0x206a032c0651035 0x10c40d426184c2 0xbae175881a8087))))) (q (q (q (q (w 0x206a127c24f1035 0x17bc73b447b93f6 0xa16142881a88fb 0x206a152c2a51035) (w 0x2aac40d42af855e 0x6e60dc881a8903 0x206a17ac2f51035 0xc2c40d42e385c6)) (q (w 0xc36186881a8617 0x351a1b0c3611035 0x61461a425984b2 0x15ec1858d6e890b) (w 0xe1c01483810bae 0x23ec0be430b801e 0x15cc22382e282fb 0xb042808a730ade))) (q (q (w 0x12140be444783fe 0x106c2ad895e82fb 0x12141bd83250016 0x7c4152857b00ca) (w 0x111c0be800f0bae 0x17641c385d30616 0x23e20bec48511f2 0xc9448341f1890a)) (q (w 0x93432b82f48617 0x1214192895f0342 0x4f447d80a102fa 0x24fc13c837f0212) (w 0x2c543c640a183e2 0x5f61df82ca8213 0x7c629584af07ad 0x3ec4c482110f71)))) (q (q (q (w 0x29e05387ae8597 0x7e43b442f58016 0x10d407b43d783fe 0x2dc03b40f7878a) (w 0xf0c27c84bb17ce 0x15c45c981bb01ee 0x7cc0b885451d0e 0x112c1928d3e816f)) (q (w 0x111e2448326886b 0x12160f9817118fd 0x82e10582991acd 0x17b214cc0010ff5) (w 0x1adc2ce8895166a 0x1f8419e887510b2 0x139c29b800105c2 0x17142e987af045e))) (q (q (w 0x20143f7880f0796 0x17442e7881d0732 0x122e2a187fb0512 0x27a424587b107f9) (w 0xffc14a852e8917 0x1af419282988923 0xe3c50b89e90922 0x17b214cc48b062e)) (q (w 0xa2455285b116be 0xa6403d8da10a96 0x1f8203dc00f0b8a 0x3e4435428994ce) (w 0x1b4c019815c81f3 0x76e0f481da8533 0x1ddc0ed8c910fb9 0x7a6708879c83b7))))))) (q (q (q (q (q (q (w 0x1032245cdfb0f19 0x38617b829501c2 0x60409e43eb87d6 0x2f9c0fb88fa8923) (w 0x9d2249c90b0302 0x11442ee42758506 0x126629b8030892b 0x126e3d682451159)) (q (w 0x113a24ec0e31289 0xf32254c09508da 0x28242b644ab8ae6 0x12ce2a288be895b) (w 0x22ec25cc00f067d 0x149420b8d608977 0xac05884bb089e 0x544071813f0046))) (q (q (w 0x85e10b87a08987 0x1e843ae81d51009 0xf0c258807689ab 0x14c420b807689bf) (w 0x4dc43c83f080ef 0x101c202815d070a 0x15242a7854d089e 0x137c1a580770a4a)) (q (w 0xe6c4e28d6e80ef 0xd2c1c282db139e 0x38c07a81470292 0x51e4e78012826f) (w 0x3e409b807702f6 0x14058825d086e 0x17442ec84c3003e 0x4fc011802b0af6)))) (q (q (q (w 0x70c0a885d501c6 0x3e625c846c80ef 0x4de0ae82991a25 0x4c4e783851849) (w 0x99c01d415d81c6 0x57457c42678452 0x113c05e80c3082e 0x140e1807701f2)) (q (w 0x4fc011802b003e 0x1de0a884c301c6 0xa2c1e280f304cd 0x2f4061841715f2) (w 0x12d40a4846d089e 0x8c00f802b000a 0x30c145813681e7 0xe140da4137817a))) (q (q (w 0x1be43648013139e 0xaac26e8aeb098e 0x30c09b841715f2 0x3cc07c844f017a) (w 0x2c43fd848901f6 0x8c015801f000a 0x17442ec80e3027e 0x2eea00fc07702a2)) (q (w 0x18fc01d85b90446 0xcfc1aa83c5137e 0x2fa01dc00f0026 0x105c01d40bf851e) (w 0x17542e8844f0a4a 0x5340a5820101f2 0xac058801f041a 0x544071813f0046))))) (q (q (q (q (w 0x8bc15a8da2803f 0x20643df875d101e 0x1ebc061c7a10077 0x17542ec85d101f6) (w 0x7e00f807702a2 0xc9203bc8eb098d 0x7e00f80f3801e 0x2040458ded00d1)) (q (w 0x1342ec87af0f52 0x22ec256404d86e2 0x26e42b840f9891e 0x38c09d81f9110a) (w 0x15cc0db80f8826f 0x12ec00f84cd09a2 0x1b244c781b481f3 0x22bc37c8d1f0386))) (q (q (w 0x131c29285291cba 0x12b426e84af0652 0x176422787af0ba2 0x1fec09b80a90056) (w 0x7c24480fb01f2 0x196a015c1510976 0x4bc48840f98072 0x1f8209bc01f01c6)) (q (w 0x1efc3bb82e10d2e 0x1ebc09fc0131032 0x5442e880fb0bb2 0x13a45128a948293) (w 0x20643df87771c6a 0x7ec2e887fb100a 0x4ec0548529037a 0x54401580e30912)))) (q (q (q (w 0x2a609b801f0292 0x38c054811b1221 0x38c59340a9803e 0x39a43bb4137803e) (w 0x2afc09787fb100a 0x7c01580fb026e 0xb7c38341378152 0x23a42738cf505f6)) (q (w 0x1fec29885370d46 0x201c3d587dc8293 0x5243dd8bf31066 0xb841aa898f0c7e) (w 0x7dc0fa814d0296 0x3ec09d80df17e2 0x7c0de802b01c6 0x17542ec87af0ba2))) (q (q (w 0x4dc00281510152 0x67c40e413781e6 0x3cc3fd8805007a 0x2a401580fb026e) (w 0xae00f80e3128a 0x6140a880e3028d 0xb4a015c02b003e 0x127400f40a983da)) (q (w 0x6f40c2814681e7 0x70c00f80e301e6 0xb1a00fc1510056 0x2bec54e402b8af6) (w 0x3ce15487ae81c7 0x4de1c28029028d 0x32b20a4c0a51bfd 0x4a0aeca8f003e)))))) (q (q (q (q (q (w 0x156c50c419f88de 0x8c406e8a2a836b 0x1f840e7877681bb 0x7ee15f8c4a836f) (w 0x1b7a133cc4f0ad9 0x12dc291428b825e 0x237c598428f89ae 0x1d4c0e687968533)) (q (w 0x30ea0e6c31b0eda 0x5ac00480070462 0x86c18f4127824e 0x25c46ff416b8d66) (w 0xf7c005818900ce 0x103450284db01ca 0x1eba033c013064a 0x237c0d642318142))) (q (q (w 0x361440342bf863e 0x12ca163c5370a86 0x22ec24342db840a 0x2784665836d189e) (w 0x14541b38d550ae6 0x46426b42df8422 0x7a40d480488637 0x7a601489ce8093)) (q (w 0xb2a0b9c8f902e5 0xa424942cb8052 0x1fe21e807e8653 0x14d2062c2230189) (w 0x1eb2111c4ff003e 0x26e2138c86b04e2 0x15ec1f5434b9336 0x4447158a6087bf)))) (q (q (q (w 0xd407787a487e3 0x10164138a9681df 0x11be20e853f0a61 0xb840408ded020d) (w 0x1efc00088b70222 0xd2c3d687fb0f42 0x122400f854509fe 0xf1c2ea85350a62)) (q (w 0x107423788bb089e 0x11be2ec87af02a2 0x1ebc0a885d50185 0x5443df83190bb2) (w 0xc66007837a8187 0x97420e80c30ff6 0x318435140c388de 0x2ec412ec7b9058a))) (q (q (w 0x2fec5fc840308d6 0x14c42a785350962 0x30a162c0df0ff6 0x30e2e8841d0446) (w 0x1e72111cbfb099d 0x18ea17ec7af05fa 0xbec22789c30802 0xbee2b28d8508a2)) (q (w 0x23a427381110f49 0x2fe426284cb0c76 0x1e92200c7fb078e 0x1e8c3a5879f1c5e) (w 0x29840268b3088df 0x11bc0888301009b 0x10c43df84070c76 0x236c4718401089e))))) (q (q (q (q (w 0x1bf4380868f0d72 0x41aa82fb0e0e 0xc943fd822305fa 0x17643d78005001e) (w 0x14c429b84890ba2 0x7c27f81510baa 0x37fa17dc41d0a6a 0x10dc2a78301870a)) (q (w 0x13fc29880c305f6 0xbee20e8535003e 0x1efc34786b90099 0x132c37c87a11bfe) (w 0x1fec06f83c70f72 0xd2c22782450936 0x150c45585450a82 0x122400f84ff05f6))) (q (q (w 0x2429a85310baa 0x1360618151083a 0x88c698884312b5 0x100c1df846d0a62) (w 0x17541bd800507ce 0x3c29a833f0952 0x4fa061c41d009a 0x81c10080df8f72)) (q (w 0x35ec06f413f8386 0x70c09f855b1b3e 0x17642e887af0186 0x13fc298822302a2) (w 0x141f383bf003e 0xcfc25485d506f6 0x1074026800f0a6a 0xeb418f87b48187)))) (q (q (q (w 0x132c37c86c90d72 0x23a453b87c081bf 0x37c08887b50f76 0x36c07f833501de) (w 0xf1c3fd848905c2 0x36e3fd82190002 0xb1406d820d04b9 0x1fec29b8535067e)) (q (w 0x153c2a1837b07ce 0x2ec402440db8a62 0x153c23580db0386 0x2fe420180c30a86) (w 0x88c27f84a907ce 0x14c42ea801f067e 0x1744007837b0a6a 0x10740048005009a))) (q (q (w 0x1262ec87af02a2 0x124051809509a9 0x82c25a8b9e809b 0x73429681a70032) (w 0x25420e84b30a8a 0x70c02480a300ae 0x15041224057809a 0x1eb445682d91156)) (q (w 0x28c04a804d00ae 0x150424d40578092 0x15c2061c5451156 0x134061852d10e6) (w 0x25420e81c300ae 0xea026c0490146 0x107418c403b9b06 0x30e6cb87a080af))))))))) (q (q (q (q (q (q (q (q (w 0xea06dc8b70f7d 0x13402480950ba2 0x1ebc0a880570ff6 0x28c3d085d50bb2) (w 0x240a3403b8092 0xee01d818902a2 0xfaa024c3250a5d 0x18dc193404d80ca)) (q (w 0x1960fc82cc80af 0x1f8c3cb83070ea5 0x397c3b540958fbe 0x672051c7c90f2a) (w 0x37e6ff89ef1cf6 0x213c059860d088d 0x201c699877881df 0x72413781d7039e))) (q (q (w 0x158a07fc7e30f46 0x236c44a84c718be 0x376209fc6bf0d8e 0x116c168419d86d2) (w 0x3ec19141a7811e 0x48c01981ee8393 0x9fc42f85348403 0x246419281711bde)) (q (w 0x33b438a818e840f 0x38840e18919040e 0x81e4028777001e 0x8660e187151185) (w 0x81c10c89491311 0x70c5d981c30e2a 0x662a280188433 0x8643c681d90eb9)))) (q (q (q (w 0xa405b42198eee 0x6610382190032 0x654103421997c6 0x151445642078432) (w 0x86600c820717ea 0x26bc214800f0895 0x2fd410c856f0ae2 0x660e18019040e)) (q (w 0x2e1c20480f1026d 0x3c6281856f0ae6 0x3c409bc1c70f41 0x15ba078c1c30032) (w 0x71e281857305c6 0x70c00c827301e1 0x81e071801881e3 0x1e320e2c0f10389))) (q (q (w 0x1e720e2c1c5040e 0x3c410381c50212 0x308a078c0f109aa 0x18ca084c5070246) (w 0x9920e2c83909ba 0x3641148b4b06c6 0x222402f8b2a81b3 0xe6c4aa42078522)) (q (w 0x81c05686d30452 0x222402f811f01b2 0x3c41ca83990522 0x2a103c1c30032) (w 0xe6460880d981b2 0x222402f811f040e 0x6407883950522 0xe6406c42078386))))) (q (q (q (q (w 0x47c1ca82070e2a 0xa440e1888900be 0x222206cc01901e2 0x164c01542078902) (w 0x136c28480750536 0x2c1a980e50252 0x70c444805f040e 0x3c408f80d90522)) (q (w 0x62c023402b8032 0xc4c0ab81530a0e 0x47c0e18889139a 0x641ae822501e2) (w 0x26343d740198056 0x6600780188057 0x2aa023c5030335 0x6404b8163025e))) (q (q (w 0x11c00c8c8880eb 0x4bc0dd801d012e 0x140c03a40478386 0x4bc0e1804703de) (w 0x7ac4014047803a 0x6fa03ac7df0eb6 0x11e09781c3008e 0x1ddc3f081e50eb9)) (q (w 0x11c00c81c30e2a 0x25e2bd8390808f 0x251a06cc1950399 0x1c41e2822907b2) (w 0x2f1c05e407180e6 0x21aa039c1c30066 0x640e180730ae6 0x640e184ab008e)))) (q (q (q (w 0x70c2554073808e 0x42205ec0470032 0x3962ba8b870346 0x56c0aa80f500e1) (w 0x39443580330402 0x70c03980bd0246 0x45a038c0470032 0x640e180710ae6)) (q (w 0x646124071808e 0x11c038850300e7 0xf3406c8cd080e3 0x1c6023801900e2) (w 0x21ac3d6850316b1 0x11c00c81c3039a 0x3342038c0710812 0x1c401983cd032a))) (q (q (w 0x1e82019c0470032 0x1ddc02380190472 0x140c2a2856e80e3 0x15ba05ec1c300e2) (w 0x7bc0aa80bd097e 0x70c03881230a06 0x11c0398033000e 0x15ba023c00b0067)) (q (w 0x1cc2a281c30a06 0x1c6039801901b2 0x1c6038801919b9 0x1ce2a280b70add) (w 0x15cc29f8c4f0511 0x2de00c81c30ade 0x2dc4d78c6d0015 0x4c403989190066)))))) (q (q (q (q (q (w 0x230c0e181bb023e 0xcc46140738066 0x70c48c8046816f 0x70c4458c92808f) (w 0x7645d98752817b 0x1e14005888b0eee 0x24640198019017a 0x3dc12840bd8386)) (q (w 0x2f444585451d0e 0x70c039848f016e 0x11e023807080e7 0xf92055c11f0155) (w 0x11c05581c31766 0x11e03880730032 0x76c0b1811f1ab5 0x24640198019008e))) (q (q (w 0x230c03880730386 0x134a00cc03300e2 0x75c402401f803e 0x11e14e87e48067) (w 0x70c1c28bb30915 0x6ec08d877680e3 0x1c40c281dd0016 0x70c17883850f1a)) (q (w 0x2a22038c00f0026 0x70c03881e902fe 0x38c3bb40718026 0x72c0ea81d10eba) (w 0x1c62ae80710f42 0x153c039c3e9028d 0x23f413f818e8157 0x33bc63281e30f1a)))) (q (q (q (w 0x157403887e1184a 0x23f40f440718386 0x2bb205bc1f70026 0x2f60fb836711da) (w 0x2ad41488bc701cd 0x207427387fb1112 0x2f626e81f7017a 0x1f4205bc371016d)) (q (w 0x7dc08d80b71c36 0x18c35187fa81b3 0x1ab40de829101f6 0x36447f800b0302) (w 0x1c405b87d1017a 0x20c16840b783ee 0x279c10683250eba 0x8a43f7881908b6))) (q (q (w 0x1c45b4815d0b52 0xd9c1b080b70f42 0x13469240bd8a12 0x15ec181840b07d6) (w 0x14245788029017a 0xe0c44840bd801e 0xb4422e875d041a 0x1ebc2e887ef011e)) (q (w 0x174c19283ed07d6 0x2dc3d0802900e2 0x26c206cc57b001e 0xec19580e38246) (w 0x69c3f740e5864a 0x1c4009832501ca 0x3c05b87a101cf 0x3532078c0d91032))))) (q (q (q (q (w 0x295c156875d007e 0xb4426e807d0106 0x18343f7845b0b82 0xaf419283fd01ca) (w 0x3c43d78013014a 0x207405b87a100e2 0xc7440c857b001e 0x15ec1f580bd01b2)) (q (w 0x51a01fc00f0052 0x3c01480670232 0x39c16b40bd807e 0x173c40c80b70f42) (w 0xfe007803f017a 0x94c1a482ff0325 0x1a0c0888a3b0646 0x298434486b30d0e))) (q (q (w 0x118c52c8818817b 0xc043c640d988c2 0x1ca072c64f0a7a 0x207c00783870052) (w 0x51a039c53701ca 0x131c2448013166e 0x381434488d50a6e 0xe1c3e880730f1a)) (q (w 0x1fec08880e5103e 0x1e8401487bf007e 0x93c40e4073816e 0x207c03984dd09ce) (w 0xfc3fd853701ca 0x1aec7414073801e 0x57c45180bd01b2 0x4c17083550a5e)))) (q (q (q (w 0x1c46ff83850f1a 0x1efc0888141074e 0x1cc05b87a10052 0xd9c007863f049e) (w 0xfc3fd84e7103a 0x122429740d989ba 0x2984263815f01cb 0x1c1c37e868f11b6)) (q (w 0x44403880d90ac6 0xa43df803f0ff6 0x36603980b70f42 0x132410e83cb0c35) (w 0x1c42b186fd11b6 0xa43df811100e6 0xfc3fd80b70f42 0x8bc6f4801281cf))) (q (q (w 0x39c3d78993079e 0x1b6c376848d0772 0x5406986610006 0x298426384c9009e) (w 0x1a3c35c88db1662 0x1c42b187070dfa 0x1efc01f87fb0222 0x3c05b87a10052)) (q (w 0x57c05e400380e6 0xb841aa86bb141a 0x156c21080131d06 0x15746ff83850f1a) (w 0xa43df83a700e2 0x1cc05b87a10282 0xd9c31f84bd0822 0xfc3fd84e7103a))))))) (q (q (q (q (q (q (w 0x36400184dd001e 0x13405081348007 0x3c23d83f507d6 0x31c426e802913a2) (w 0xf200ac0030aba 0x60c4848be70142 0x11ea01fc0030052 0x1401f8135001e)) (q (w 0x2600180090052 0x206464b845b15ed 0x1ddc3f785d30bae 0x24039c7fb0006) (w 0x2601d803f0f42 0x206418f86b11905 0x1c400985d305c2 0xc3bb881d0682))) (q (q (w 0x41401fc0290f7e 0xc3bb87bf0ff6 0xa401d87ef002a 0xfc07d847a8143) (w 0xec3f78015001e 0x19a004c0090142 0x3c01f80a181f6 0x174c40c845b1c1e)) (q (w 0x157440e851d0682 0x1ddc01487bf00e2 0xec3f780150006 0x60c21c403f8012) (w 0x14192837b0272 0xa4574841b001e 0x2601f80090006 0xf419480730f41)))) (q (q (q (w 0x2601d803f0012 0x176440788531031 0x5403885d70ba6 0xc3bb87fb020a) (w 0xaa201fc0290f7e 0x12044d182bd06fa 0xba419285d90616 0x4c007803d0656)) (q (w 0x259201fc009007e 0x22543988d850ca2 0x207c18f86b7118a 0x1c43fd8387020a) (w 0x1efc00187770682 0x1ce00982e10052 0x1764186837d0615 0xcac15e8073064a))) (q (q (w 0x20740048015014a 0x260078013007e 0x18d43f785d10639 0x231437b8731059e) (w 0x1fec082831f0d6e 0xd0400a800907d6 0xc3bb803f103a 0xb8400780290f7e)) (q (w 0x175c407857b0026 0x566ee82288013 0x4143fd896f1361 0x1e3201fc7bf01f6) (w 0x67c40f8c07070a 0x174403885630a6e 0xfc19186b7112a 0x294007803b0656))))) (q (q (q (q (w 0x8bc0018777007a 0x1efc00487af101e 0x4c17080290baa 0x13741fa8c70807f) (w 0xf401d832b007e 0xc2ae8013001e 0x102c1da8642807f 0x2c0c28063037a)) (q (w 0x25bc1fa8c491712 0x4c01484dd18e2 0xf4007830f014a 0x2ba4542864280e7) (w 0x624506840b0706 0xa4009896f001e 0x207a052c03d014a 0x1e341e48e070176))) (q (q (w 0x6140bd83f50f42 0x1c4052830b0656 0x1ebc3bb80290f7e 0x4c01f87ef0012) (w 0xc039803d001e 0x2ec5bd40a58aba 0x5ec05bc7a10f1a 0xc3bb8071030a)) (q (w 0x1c6a05dc0090f5e 0x2a5431f86f9066a 0x107c2448355190e 0x414170855d120e) (w 0x24141c280b6817b 0x1a8c05e806317ce 0xe1c082881f0176 0xf403980a50ff6)))) (q (q (q (w 0x1c42ae8013001e 0xc3bb80290f7e 0xfc3f780090f5e 0x10c1e084528013) (w 0xe6c6e3403f95d2 0xe143e840438f1a 0xc02021c78d0086 0xe540a440738736)) (q (w 0xa540c283fe814b 0x19c20683250af6 0x4043fd87a1001e 0xa43df80fb020a) (w 0x299205bc0030eee 0x3b407583fb084a 0x158c60389650c6a 0x1cc40a181450ace))) (q (q (w 0x1adc462867f112a 0x4c00782e1063e 0x10c05b84f70682 0xc3bb8009103a) (w 0xe03880290f7e 0x259c19182e105e5 0x445134043845e 0xd1c6e78b5a816f)) (q (w 0x2f62a787888177 0x1064069c71b0df1 0xd040b540d985c2 0x3ae19f847681cf) (w 0xf2004c0091009 0x1c440240ed8702 0xc46c287f280e3 0x35a40b586c28063)))))) (q (q (q (q (q (w 0x9c4241857081e3 0x206207ac1c30352 0x175c3d787ef1b22 0x3094084c5cf0fa2) (w 0x10343fd41178352 0x1f842ea81168233 0x15046428452822f 0x16c38f41298a7e)) (q (w 0x4243f040a38146 0x7c40bc89aa8213 0x15142b8856f18fe 0x6644498228825f) (w 0x147c0bc800b073e 0x27ac172839d18fe 0x15141f480190386 0x15142248dff19ba))) (q (q (w 0x45c00781a919ba 0x99a084c1510212 0x3a408b413989ba 0x112a084cdff0212) (w 0x574094811792fe 0x50e0748dfe8283 0x70c16d85210399 0x51e69a87ae828b)) (q (w 0x196c2b685bf0929 0x32e431a860d09ba 0x1b0c362883911c6 0x32520a4c59f075a) (w 0x6541048c4f13d6 0x1e220a9c5591cf6 0x2f20aac2550b2e 0x90c19840bd8a86)))) (q (q (q (w 0x4ce099805c82af 0x103412a87cd07be 0x56e3eb815f064a 0x174006864d0f05) (w 0x2cc3548cfe82f3 0x165c29884890826 0x57c27381790a9e 0x1fec0a887c90796)) (q (w 0x174c3d787cf02b6 0x35e437441798fae 0x83c209875119fe 0x150c02085310146) (w 0x174c3d781790f9a 0xf2c3eb815f0352 0x56c3fd81510f92 0x4243e7800f0faa))) (q (q (w 0x247c0d58a268083 0x3e2051c4e708b6 0x150c298801306aa 0x1f4c05187cd04aa) (w 0x5443e483cb0082 0x1fec3e787d702be 0x42400787d502b6 0x139c09f8d688083)) (q (w 0x3a43e640f98222 0x1ecc3fd87d501f2 0x1f543eb815b0082 0x1060af800f0212) (w 0x4fa074c1330819 0x57c1d789590356 0x153c1aa825681f3 0x143c68013120e))))) (q (q (q (q (w 0x5440b2815f00ba 0x1d0c6da875c82b7 0x2f4402878d0fde 0x174c3d7881d02b6) (w 0x207c0a8837502ca 0x1e3c1e580a282b7 0x5e60d486f3180a 0x2e8422d81ab00ed)) (q (w 0x161c1a2823280ef 0x226438883ad1a02 0x1be437a85790d92 0x19a4059870b0d3a) (w 0x1dc408810d170a 0x1dba03bc16702d2 0xcd41a381570242 0x1ebc15b80f8821b))) (q (q (w 0xd0c1a2810d0442 0x1fb42cf86691506 0x122420980770fe2 0x5e42a785970a62) (w 0x3a407e800d0ff6 0x5a40b2815f00ba 0x108a006c31702ce 0x20144578149040a)) (q (w 0x2f43c6880f1032 0x55405e833f0a62 0x5940af881d001a 0x56c6ff815106ea) (w 0x36020800f0212 0x1de07d81110231 0x1e443c080bd92ee 0x44c19e80bc81d3)))) (q (q (q (w 0x3407480ab1046 0x57c020816506e6 0x11a44e3400d801e 0x1dd473d875a8083) (w 0xf1c39f40ab9006 0x150c0ca8280817b 0x136c29b80bc81d3 0x3f40998563140a)) (q (w 0xa0205ec32500ba 0x2f440285430e86 0x1fbc69e82b10eba 0x6bc34286fd103a) (w 0xc942e987af0352 0x5446c681510256 0x21da07cc5d30f5e 0x1ddc244852b1cf6))) (q (q (w 0x340471680b30826 0x207440787ef01be 0x1bf41d782b10eba 0x1a1446a88990d7e) (w 0x4240d786890d16 0x1fec2e987af02a2 0x174c3d780f91b1a 0x3c00687d102a2)) (q (w 0x150c09c40f98212 0x2f43068805109e 0x203c2bd83fd0746 0x3ba05ec1510fde) (w 0x1d7405e87fb01be 0x235447186fd17fe 0x1a2434586851072 0x1fbc407857b035e)))))))) (q (q (q (q (q (q (w 0x116c2e040bd82a2 0x2012077c05901fa 0xff430680ef01d2 0x1a6440e857b064a) (w 0x3a60a887ef1032 0x39ec402845b0021 0xf2c46c81030eee 0x1d7407487fb01be)) (q (w 0x1fbc18e80bd0106 0x3e440e880f1032 0x3c0a8800d0212 0x2042008cdff0352) (w 0x20e27382cf1906 0xb8419e8a3b0ff5 0x207400987bf07d6 0x42400680110af6))) (q (q (w 0x2662006cdfd001e 0x343f0401189fa 0x1fec27380b2801b 0x153c2cb80490912) (w 0xce019800c817b 0x6a445881450ec9 0x183417640df8386 0x16fc41c871d0cb6)) (q (w 0x110437086e30e8a 0x2ae055881681d3 0xf2c295841301d1 0x11c125833f0b3e) (w 0x39ec0a980ff08a2 0x643fd81c3117a 0x1d746ff8cdd0a8a 0x3c66e854501ea)))) (q (q (q (w 0x75c0d480330156 0x42400681d3039e 0x11c06f8dfe808f 0x6a466e80330a8a) (w 0xf4006c7e1001a 0xf0428284528067 0xfd44324047877e 0x228c51f853709ba)) (q (w 0xf2463740ab864a 0x116206fc3251b42 0x35ec4dc40e98572 0xa40a140ef8ade) (w 0x3be10980ee81eb 0xfe19283a1007d 0x3d4001c0031009 0x3e610882cc81eb))) (q (q (w 0x3be0778d490591 0x3fe2b889eb090d 0x13c117808b00d1 0x13f400f8010809f) (w 0x6c2008c3c507a6 0x1a3c35c81ad009e 0x1a624b831a803f 0x47c50c85371069)) (q (w 0xc942bd802d055e 0xf2c05b402d87d6 0x2a540a7876e8117 0x40e0628228816f) (w 0x1eba084c07d0379 0xa4c056410d8476 0x46613c87ae815b 0x1eba090c2a70f5d))))) (q (q (q (q (w 0xa7c3d7412b8546 0x4e614982488267 0x1eba0a2c9d10f5d 0xa4c182413d827a) (w 0x2be14980ae8293 0x23720a7c8710f5d 0x242c3d741538526 0x55e149845682ab)) (q (w 0x1eba0adc24d0f5d 0x9ec3d741658b4a 0x5a644687ae82cf 0x1eba0bcc2931c19) (w 0x5c3d7406d80da 0x27604e87ae802f 0x1eba063c0c70f5d 0xb043d7417f85a6))) (q (q (w 0x2a605487ae8303 0x1eba0c5c3290f5d 0x7ec3d7418f8922 0x49e14981268327) (w 0x1eba0cac29305f9 0x643fd41998612 0x6ec2d181bc833f 0x40a0d1c0190386)) (q (w 0x2ca081cc4f13c6 0x15840cf80cf0946 0x1d1446d88951906 0x167c31a87310e72) (w 0x33e273808a8167 0x1f243a8859f1bbd 0x4520d4c7cf0fa6 0x7d45f3411581ea)))) (q (q (q (w 0x6b607a87e08357 0x6be07a800d0f41 0x2a82034c50900d1 0xb20d8c8e7116a) (w 0x2f0c0b5803b0dfe 0x339c18b806701f6 0xe4a016c03d0026 0x1b1c2df88950932)) (q (w 0x2a0a0dfcd071b5e 0xc7403883eb13de 0x15ec3f0881d067a 0x72e07a8ce7062e) (w 0x1ddc4fc809d0eb9 0x3c46cd889501f6 0xb8440c83ad0d8e 0xcf401687fb0026))) (q (q (w 0x1362078c0f50fc2 0xb44f780f1051a 0x20643d0833d00e2 0x72c3f0881d100a) (w 0x572006c0f5001a 0xf4006402d8a12 0x3418b8142801b 0x1d740ef878c801b)) (q (w 0x299c092891c81e3 0x1df2092c0190386 0x320aec76303ca 0x8bc06a41cb9916) (w 0x72c06581ac839f 0x32065c01305c2 0x1c440e80cb0b9e 0x3601e83170286)))))) (q (q (q (q (w 0x32e3ae81e50eed 0x5440a1c00d0f7d 0x44e006811282a3 0xca0e5c35b0e59) (w 0x272019c7a101ea 0x5443f7409d823a 0x74e06682f883a3 0x1ddc020809d0eb9)) (q (w 0x207422d806f0b3e 0xcd40a887ef101e 0x164002800703c2 0xb5c0a181ad0066) (w 0xcd41cb4041807a 0x1f6407e83250166 0x1f9407a87df02a2 0x4c40a880f5030e))) (q (q (w 0xa34043406f80b2 0xe5c60c84dd066a 0x4c4192847b0902 0x3c0a1806f00b2) (w 0xf40a880410066 0x44c0df88e880df 0x1edc63e87bd0116 0x54400680f50f6a)) (q (w 0x1bc3fd8041001e 0x1f7c06787e4813b 0x54407a87d9030e 0x2e8c0bb823c819f) (w 0x21c3f684e70b3e 0x2e8c2e640fd8fe6 0x74c04584e718d2 0x116c159812d0796)))) (q (q (q (w 0x44e3648d068117 0x116c04582970e0e 0x3c02c80cf01fa 0x1bc3fd81510082) (w 0x16601e8033013a 0x50c037c13100cd 0x22e02c800f0066 0x2f5c03e81830381)) (q (w 0xbbc3838335019a 0x27bc0008b51051a 0xacc3fd800f103a 0x50c0e8845b0066) (w 0x10402c808b035a 0x4746308dbc80b3 0xcc0a181d100b2 0x1040d6808b0ff6))) (q (q (w 0x1064028819007a 0x2e8c0fa88c31935 0x16c0fc840e80b3 0x1f5432381a90fae) (w 0x6b432581510082 0x4b4461405b835e 0x10402d814f0302 0x16e01e81af0286)) (w 0x15c416183c301ed 0x15140b880ff1d0e 0x8b83e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1458263),(1,1835201),(4,16711942337),(6,1523767),(7,115),(8,968390482010407065),(9,178),(10,9187347842403029745809),(11,842273746303639598),(12,1761313),(13,9335065932173967745138),(15,8782565639842110285384908540207126),(16,102816619053134),(18,1013430875390959775),(20,1581239),(21,87420973473838),(22,1121523315238363289),(24,871584748658291338996532043808),(25,1523870),(26,9150449851754554531870),(28,9335151511563413455051),(29,1695883),(30,2039994),(31,1121523315909517426),(32,131956429242400),(33,7261870192064704909931283600498710),(34,1121499123834839191),(35,1121523315238314098),(36,120960708722802),(38,1017931725500735602),(39,51509897286393485911977136659542229007),(40,100616656707630),(43,9187528011679912312946),(44,100615985504401),(45,8855473085557179269152),(46,1035928528602734689),(50,132506251944089),(51,127008022642802),(52,136903627317395),(53,9150666030035837517881),(54,102816283713582),(55,1040449723704795250),(56,1835041),(57,1581213),(58,8486511185785705512993),(59,693617018469081111),(61,139104395567159),(63,100953570727747032017616910),(65,58492968992901483835211836577024311318),(67,41210936217151951820151936521968410656),(68,123155906756641),(69,72543851139553059004457104),(70,181),(73,79724190720046),(74,6774919088358833793343727323439168),(75,9298276032315267891314),(76,79724190687278),(80,127008022347799),(81,2454451365810391832186183173267483),(82,1581237),(83,87420772081710),(84,716158662683484206),(85,4361079577734545359861725159178262),(86,7600707155339020124207),(87,927828394321764399),(88,963870386419859607),(89,2454453846526764058290300494929976),(90,1013397337870090382),(91,56829162284100301369451494536578220087),(92,5571209475026080645152),(93,37783396411920546149957657),(94,6937210529564770249456190533410895),(95,7674638263315078430856),(96,846820507706706249576388157522),(97,10552357352161302282254),(98,524949448326762066995364200593),(99,716157013416009774),(100,708186330525489717430808944659),(101,83572547919905),(104,4464404830053416042518),(105,1544765462205054998),(106,4464404830053416091680),(107,68009899714168029768286241),(108,443211853725340544760767782934),(109,55009334895268107410202638),(110,100615985537169),(111,9335174030109829611634),(112,124259243548786),(113,968389382498361479),(114,14765211731),(115,1896081967267651606),(116,34155253821952662278930481),(117,136904366006386),(118,16711688373),(119,1121520015226699921),(120,85771571175457),(121,792727004046802990),(122,1581242),(124,132506252222617),(129,337597496863913006610019901086653880664209),(131,26297162157928486757777430),(132,87971601793039),(133,36574175471421784959868953),(134,92919940833326),(135,1139513520666378273),(137,1950120765420855328),(138,16912957504),(139,8302025744398761451634),(140,102815813951534),(144,11476787246),(146,42041865998558898629958606323976773665),(147,7600882804521855770671),(148,1040455223813529714),(149,94019452526638),(151,8301998716749991878771),(153,11879669806),(155,86871888756769),(156,1035929631335964719),(158,6899902023371278147630),(159,97021979058146242017361942),(160,1040455223410810994),(161,1523894),(162,1859630),(163,792727002435403815),(164,569508639874070957905968783407),(167,1013397337400287278),(168,1695930),(169,94569476775983),(170,842260551560159278),(171,6899775913785283199023),(172,138550948593688),(173,5111642644108036025401992146894894),(174,9297843639466133561377),(176,123707608793245),(177,1008911880117420065),(178,869287647553724462),(179,842260551761535022),(180,932333094467485742),(181,231450956193814),(185,7084391982655930638369),(186,1139547610090717298),(187,1080987069696835665),(188,113262248222767),(190,1117015867454496920),(191,720663362090917934),(192,1013397337668722734),(195,8855365002463449587776),(197,7896075761090779242542),(198,1121520013012082833),(199,6899902026120057217070),(200,720663361822539921),(201,6383339152709354840110),(202,39881505382408465625774246879419555872),(203,1121530462734835865),(204,87971601670190),(205,557138306314228841378277933192),(206,75263159303789047847223432),(207,704545),(209,6715330999843625779233),(210,7626800098753644282063944331755574),(211,63472774930821287749353503),(213,64684246689392452439253131),(214,1523776),(215,16644522142),(216,9335174029559536877722),(217,87971601784977),(218,76170591731945243435171996),(219,105563317084191),(220,9335174024612942643314),(226,1896134748255715384),(227,1013428124397019250),(228,1396198901304148006),(229,1121520014555611289),(230,864778000075456545),(231,36573806365385932407169056),(233,30409132963114783496673342188215861262),(237,1008911880117485601),(240,6789226065277897228334),(243,1139542662221308018),(257,1139547609419292786),(261,1121520016166494365),(267,10552249258070979641366),(269,51),(271,6604326227293419864089),(275,6604618973364498128928),(278,86743637538542289527496718),(280,118210050646062),(282,819738700904144928),(283,65289705903537476936605844),(287,76473561092630749182853276),(288,9150666052578712027296),(290,1013424279059439769),(295,1139547609688113266),(298,139103322128538),(300,15100747921),(301,554661820739554943554306703385),(303,1974350),(304,76473745564587181741637746),(305,14765670539),(309,136905573990569),(314,1342132616232787978),(315,113262248255635),(318,87420772114478),(319,87971601817735),(322,76171477238713925323776114),(324,864776900563828769),(325,968387730009702535),(326,279803768576604373966018437152),(327,74961665952865759953879190),(332,11474266657253639839758),(333,124258908258418),(336,105562780868657),(338,9187514494833447780466),(342,8486475169637500330190),(349,1013410532143898771),(351,16926990841650492131721238),(353,1013410532143874201),(355,871586261070430856250487660576),(357,8301998709603233382423),(359,103367622153040725921095702),(362,12618117929805699014681),(363,1892398),(366,139103322063002),(367,9187559536325937012850),(369,1013431426623348850),(371,100617462112370),(373,1013428123927109746),(376,102816350888050),(378,716152614698434606),(379,124259243802738),(385,1121514514984001650),(389,968387179918213234),(391,1532051),(392,12323339334091253866566),(394,842266599142613106),(402,14430134386),(403,134155586912370),(405,842271545871089778),(406,134705409581170),(407,13557252179),(415,14295916658),(424,14161174642),(426,134704335839346),(431,1121515067424546930),(438,136905641074802),(439,9187451427393482580082),(445,118211057238130),(452,124259109388402),(456,9298276030116244635762),(457,1139547610761887858),(459,69521167673662056447795350),(464,1121520016703463538),(465,1139534964968824946),(468,124259646742642),(469,118761685827698),(473,8486466127797655748697),(475,8523233532200489115763),(477,9187451436740136829100),(478,216059672625224),(488,827042477460455760500823244872),(491,9150598470542459920441),(493,9335174030109561127026),(497,1139534964834394226),(498,1008911879848984609),(502,124259243827314),(503,1121520564580032626),(504,26297162157928485549760538),(505,1139547610090455154),(506,118761685311602),(508,1085491220020134100),(510,134155586953330),(514,977398231155163290),(517,128107534303346),(518,118207835979890),(520,1139547609419415666),(522,1139534962821079154),(534,120958829617266),(535,55617339931267281823285362),(537,1013428127148540018),(538,990910129548935282),(541,9187519005028198539378),(543,124257096065138),(548,120960574931058),(549,120960709116018),(550,8523224525001301680266),(554,1042382087290659613793833115686),(562,76473745650164368942637170),(563,7896134289743120777331),(565,1139547610493419634),(568,1013430875390615666),(569,132503701987442),(570,842273745968218226),(572,9335174016363585175666),(573,118761685434482),(574,950359589014364275),(576,118207097659506),(578,15100797085),(591,299616552525263421529146122272),(607,995394484165582994),(657,74961665925842512922214550),(683,1121520016233332893),(720,23879015370789649801011222),(787,1121499123901980838),(800,1121530463204868153),(815,100615985488010),(817,132506251927705),(818,164380478373928),(824,3023169),(825,3514655),(827,132505379938449),(830,3449113),(834,3383583),(839,3547423),(843,279794095952431733781381193750),(849,61056435924611024069853206),(851,255041945181199821217651351566),(853,1819518576525467666),(857,3449143),(860,3547447),(862,136355885244595),(868,3547457),(872,11806425149669892284448),(873,106115288629401),(874,238048629882912),(878,120960037904523),(879,932332544376094855),(882,14508844000472858901004302),(891,3514711),(898,614086269569752754112901161119),(903,3449191),(908,102816619585650),(918,1121520014622720153),(926,24181431311140196295327758),(930,3383631),(948,1116998272919207993),(981,279794095989347741577211330592),(982,864778000343892001),(984,16645005533),(988,963870386419859479),(1028,279803768576640410460558196758),(1030,138553499009120),(1042,12322934001327489499206),(1043,14832836817),(1046,2398292919958622093326),(1048,9150621011627119288416),(1049,9150593972441799458873),(1051,19647110820264355939139598),(1052,3449209),(1066,4464580488031405129753),(1074,120960373112966),(1077,1008911880251637793),(1078,824246153520562329),(1087,123709823385754),(1091,842267148361449518),(1095,8486466157489234174016),(1098,3514721),(1099,279803768724178326555694850080),(1100,3481935),(1105,29319845686869884500394006),(1106,10537361542),(1109,123709890896079),(1110,711654513233231905),(1111,1013430876666159264),(1113,139103322218696),(1114,139102114128026),(1120,87421577478278),(1121,10671579270),(1122,3383607),(1123,36574286156372784414244886),(1124,1445722008624758840),(1125,11843201539279130247199),(1130,3449175),(1131,2810143),(1133,3383639),(1135,2547999),(1136,1292563332980850710),(1137,3481969),(1145,932347937941610635),(1150,87971601784979),(1154,102815008735374),(1155,115462546604170),(1162,842273747645841542),(1163,2398292928205429145614),(1171,34155069304946488477171729),(1176,14832279698),(1177,26599578080260235488075790),(1178,75263786704774878870053000),(1181,11806208971939372072977),(1195,136352327213111),(1199,120960373448863),(1207,968389930576674995),(1209,113260436381843),(1210,1445686270402904086),(1220,1013416029702013078),(1223,1080969473349263407),(1225,10551893420373096783894),(1226,8486470663288824971407),(1227,83566574952471),(1236,138555109621880),(1237,114912791191690),(1240,968389382498336903),(1242,136904298930380),(1244,15101305032),(1247,1139544862251253964),(1248,4888645092303967519637040748986520),(1252,842260551761551505),(1257,138555110105300),(1260,132506252378321),(1264,123709555318944),(1268,1974499),(1280,1013412731167121555),(1286,14094540954),(1287,806231205188165770),(1290,1013430876196315281),(1291,139104597278893),(1292,120960373604556),(1293,16926990841650492131688462),(1297,1941725),(1299,29319698144468883111936022),(1300,123709622419609),(1307,87971601817742),(1308,29319698112943136233275424),(1309,26296202859679909463449626),(1310,26599578134303431016497166),(1312,26599578080272879938953242),(1322,62870636635062723996123271),(1325,111225344855148633803726895),(1326,1121520017039089872),(1328,10551929453568162258970),(1338,75264118786712700272099528),(1342,115462278439051),(1343,11437373169657520209951),(1344,3579082729848245256224),(1350,100949475365906288218857546),(1357,188570606698528),(1363,14764630091),(1364,34155991687204313848217632),(1378,64684246680382504472526987),(1385,118207768879242),(1387,828762947488833683),(1388,1085491220020101280),(1389,932333094467477639),(1393,16980074664),(1394,1139544862318362829),(1396,136903762043084),(1419,6715326495144419672203),(1426,1121530462131069129),(1429,7637672709877576908938),(1432,10551929453568162258958),(1433,121510599155912),(1440,100059920670745),(1453,544988887400325145),(1457,16926990841650492131713038),(1460,1121523315305357481),(1464,824246703410585742),(1467,716152614832693382),(1476,115462278439071),(1477,102816485294234),(1489,87421443252359),(1492,85221950218374),(1497,87971601719435),(1502,1135012671227568284),(1512,1441187618107924497),(1517,9187577545775906037912),(1519,116009148244110),(1523,963870386017198219),(1525,824246703410520199),(1529,8486511180284925698087),(1534,927828394320977935),(1535,13577312602188029632529),(1536,12617969311018801094687),(1540,26296202859679909463449614),(1543,102816283967647),(1548,64987511270063823201181838),(1552,1121514518809747640),(1554,123158188507169),(1556,136901614207129),(1559,8264857502583775559738),(1560,102815948431406),(1567,8265069192107898028065),(1571,1121502421899878560),(1572,65289927304997658451706002),(1575,123709286916241),(1578,1121524415823773900),(1587,1080981022584717456),(1588,1117015867252736089),(1599,123705796829338),(1601,12987016787981637378080),(1605,1974318),(1607,824246703410618515),(1611,126457662332999),(1613,824246703410593945),(1618,131956832059439),(1619,136354877808745),(1636,105563586494497),(1637,136903225057464),(1640,864778000343957537),(1641,100616052662419),(1645,1013416030842986649),(1646,105563720744993),(1649,8486430115490425069607),(1651,1523827),(1656,1121528811319795872),(1658,9150620988537844391975),(1668,1855545173246074912),(1675,65289927304997659861041304),(1678,1695790),(1679,1013416029702013070),(1680,569517103203394484604563046422),(1687,1121530462734844057),(1691,1013428677642551441),(1696,1013430876934668495),(1699,123709823328401),(1701,1121520016233693344),(1703,1823983689688825871),(1708,14508844018487257410486289),(1716,1441218405574565920),(1718,136345952133207),(1727,76169411027718040785748122),(1735,26296534905579585849786399),(1737,106114953125934),(1741,3210026233041166532633),(1744,139104933027954),(1749,36573216069575573701394463),(1753,8855364983771751915550),(1761,1441214007528063023),(1765,120959836577951),(1767,37783396393906147640672288),(1790,1523837),(1791,2064570),(1796,8855473083357954695207),(1812,105556941922329),(1820,34230825868731988208249214549339930655),(1833,255041944258723001544604901393),(1845,9150512907648506642489),(1853,139103321661585),(1861,2398324455051618361358),(1863,279800745413397015364444094489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x230204ec515049d 0x3360a78181025a 0xa845ff867117a1 0x1d743f7878d194e) (w 0x2a067c15101ea 0x3de0f9819904fe 0x3dc06680cf0359 0x16c0a1857b087e)) (q (w 0xf440c80410066 0x2c09680b480b7 0x7cc15d817f0056 0xc941568a5c816b) (w 0x2fac00540cd8a02 0x33e0fe8cd31766 0x16e02d81511949 0x9fc29880630159))) (q (q (w 0x7cc2a28171146e 0x2dc402f844c81ef 0x110a07ec1f90586 0x1c142b640ff8dd2) (w 0x14ac1df8429115e 0x22c11f83551432 0x150c03780cf05ce 0x339c6ff801303ce)) (q (w 0x54402080f5035e 0x10601e805b0286 0x10202dc0f5184a 0x6bc067806f80e2) (w 0x6b2045c00d0f7e 0x343df80b501e2 0x22c0378041035e 0x285a05ac151194a)))) (q (q (q (w 0x144c2cd88b3065a 0xccc6ff819b0482 0x91c013801d0452 0x2b41ab834d076e) (w 0xb0c5b880fd00be 0xb5c0a881c3023a 0x1efc0d780b500de 0x760458041001a)) (q (w 0x6b40928dfd02b9 0x6bc045806f003a 0x34da00ec04102a2 0x14540cb8d47097a) (w 0x3d402d818d19a2 0x1043df801d0386 0x27841e24027801a 0x14541ad8c671996))) (q (q (w 0x21ac3d681cd0aae 0x740e1815101ea 0x9c00680410f7e 0x2dc456b8ba8804f) (w 0x76a02dc35b1936 0x70c5f5805b01ba 0x10bc226814880bf 0xd6c08e8b7103c2)) (q (w 0xf94647886d02da 0x70c07a805f02c6 0x332202fc00d0f7e 0x3d45f5818d00b6) (w 0x17c00687bf0386 0x16e020801d004e 0x70c0e580cb0359 0x1efc00e802700be))))) (q (q (q (q (w 0x7602d800d0082 0x214158845d03a5 0x2c0318404804f 0x15c456c856f04fe) (w 0x15140b88127146e 0xcc00e815103e6 0x16e645801c8083 0x230c020886d07c9)) (q (w 0x3740e180f504fe 0x106019800d0f7e 0x2f202fc0650511 0x201440783471536) (w 0x1f843bb87ef103a 0x21b4673815101ea 0x1be019814302e2 0x207a045c1310819))) (q (q (w 0x26a440681590176 0x22c634806f022a 0x50c0b8886d19ce 0x5f450c406f8066) (w 0xe5c4ca8c19051e 0x50c098847b064a 0x22e67381510066 0x96c29b860d047d)) (q (w 0x1643bb80f516b6 0xf2c09680270eba 0x2014407841500ba 0x27a43f087ef103a) (w 0x50c00e80f51916 0x1bc67381510066 0x9e6ff808b0ff6 0x1b0c1fc860d0389)))) (q (q (q (w 0x105449d8449047e 0x1f8440e83470a86 0x27a43ae87771bfe 0x121406780651916) (w 0x50c673815101ea 0x9e00e80270066 0x9e01385cf0039 0x106013804100b5)) (q (w 0x1040b1805903b5 0x9c3df803301ea 0x33c02f4041801a 0x7407a8041090a) (w 0x3401387bf0066 0x761b8800d807a 0xdfc09e847d120d 0x32013c00d1716))) (q (q (w 0xcac00640338716 0x1060c4800c807b 0x3202cc17b0019 0xdf4006405b830a) (w 0x17e1bc800c80bb 0x32037c16f0019 0x1c64006408b86fe 0x2ee618800c816b)) (q (w 0x3205ec1190019 0xe0c00640cb870e 0x376178800c819f 0x3207ac3770019) (w 0xe3400640fd871e 0x466500800c822b 0x32092c3e30019 0x29f40064127862a)))))) (q (q (q (q (q (w 0x4c61f7800c825b 0x3209ec01d185d 0x2b8c0064143885a 0x53e4e4800c8293) (w 0x320a8c6dd0019 0x35fc006415582aa 0x55e0ab800c82b3 0x320aec95f0019)) (q (w 0x372c006416d84ee 0x59e0b3800c82df 0x320b8c1790019 0x2e24006417988e6) (w 0x86010800c82f7 0x32036c06d0019 0x189c0064017802e 0x116022800c82fb))) (q (q (w 0x320bfc4750019 0x5840064025804a 0x43e087800c82c3 0x320c0c30f0019) (w 0x303c00641839716 0x5ce0b9800c830b 0x9d20c4c8870019 0x8c4006418d803a)) (q (w 0x62e0c5800c832f 0x320c7c18f0019 0x2454006419b91e6 0x36482800c8353) (w 0x7a027c01d009d 0xd4414d401d803a 0xc2a00fc189007a 0x29020d6c2f700ba)))) (q (q (q (w 0x207464b84e70146 0x206440287ef0f42 0x34740d687fb0f7e 0x28e2bd800f017a) (w 0x241c26e835504d5 0x116c088805d144e 0x1fbc3d08013192e 0x8a43df8819100a)) (q (w 0x6b43fd80a30262 0x15ec05d80bd1a3a 0xa1400540a3801e 0xc2a0d6c325009a) (w 0x195c13141af80be 0x15ec19283fd035e 0x6be0098d1d001e 0xf2c5468aa707e1))) (q (q (w 0xc40418537102a 0x39ac46a88990dfa 0x1a24345868500d6 0xc60888a611476) (w 0x36cc01a84e70165 0x1e8c3cc879f0f4a 0x61c4478a38806b 0x1a8c06884130fb2)) (q (w 0x4440af881d09ce 0xb843df80350062 0x1f72018c7fb0026 0x1eec3ce880b1b56) (w 0x1fec00982e10062 0xd601c85308063 0x1bf42b185370726 0x11e426e80c111b6))))) (q (q (q (q (w 0x5d42448da101fa 0x1f40a340398af6 0x137451e81070107 0x11e423281110796) (w 0x1eec3ce88030fd6 0x17c01c80fd0292 0x32c01881750912 0x4c17081af0ff6)) (q (w 0x28c007857b011a 0xea413140319a3a 0xff419281ad0c52 0x100c0ce403987da) (w 0x4540d083ab0452 0x24c40da8ae9078a 0x1245068005026a 0x2ce192830b081a))) (q (q (w 0x1e84080845b0155 0xc0c3bb88050fde 0x2cc0af8041007a 0xbdc1f6803901d6) (w 0x15ec40c87bf009a 0xc60188d1d001e 0x44459880830645 0x1f82026c6b90d1e)) (q (w 0x1b2402682ab075e 0x104c197408385c2 0x1ba437c88250996 0x14aa041c1110106) (w 0x122429b88990622 0x29841f888a30d16 0x444001808302be 0x1e840098c9708b6)))) (q (q (q (w 0x1efc40c88050fde 0x28c68e80310ff6 0x2d4009403180e2 0xc60188083801e) (w 0x1461ac805102f9 0x30a018cc8b0061 0x1fea051c6f90d1e 0x17c00940ab9b1e)) (q (w 0x8a41a7817c816b 0x14602880bb0256 0x9c233812117bd 0x63c02d8d1d120e) (w 0xbd2013c031032e 0x30e07d800d02aa 0x1da405b80fb01a5 0x122405380c7001a))) (q (q (w 0x65c3fd8907007a 0x289a05bc2e100b6 0x4fc0bb8d69111e 0x2f9c40e80fb02ce) (w 0x322c3df80b702aa 0x35b40098d1d0196 0x65c3fd802700b6 0x322c40c40b78062)) (q (w 0x131446d86fd1906 0x1fbc1c88c970912 0x1fec1c48d6d016e 0x9c02d857b032e) (w 0x9e4028d1d0062 0xae0de89730055 0x16c01381c302d2 0x5cc09e40278062))))))) (q (q (q (q (q (q (w 0x9e0418026816f 0x56c0a6814b0821 0x9f40cc8be70152 0xf40c481550316) (w 0x65c009800f0302 0x2022054c031004e 0x1fbc3bb881909d2 0x3464580fb192e)) (q (w 0x347405480a7018e 0xc402d81970ff6 0x32054c071100a 0x14605e80510cbe) (w 0x61402281550351 0x9c054801700a2 0xcfc29740178062 0x95404b40278a7e))) (q (q (w 0xc600b8027064a 0x26fa00fc0bd003d 0x9540a886bd1916 0x41c3df40458a86) (w 0x336c11587b9192e 0x33c6c9822901e6 0x60c01887fb1a3a 0x7c045848905c2)) (q (w 0x14600b800f0af6 0x34435a88990129 0x1da43dc831f0fde 0x1efc0b082050412) (w 0xc43fd805102b6 0x322c170881d1a3a 0x22c093800b008a 0x5c007857b003e)))) (q (q (q (w 0x1e8464b80da80a3 0x1fec244805100fa 0xc9c0078d1d0062 0x22c005804513a6) (w 0x5c013801f024e 0x4a022c00f0af6 0x26ac2b6405181ea 0xd432d40978a62)) (q (w 0x24ca01ac5431916 0x1f43d08c9709da 0x43466d80f30eee 0x1fec0678d930452) (w 0x1f82054c183103a 0x1e843df811101a2 0x207404582e10152 0xc43fd804500a2))) (q (q (w 0xc600b800f1a3a 0x1160208059141d 0x15ca018c0b50061 0x640e1812f01ae) (w 0x22b462780c48153 0x21fc2a0822902ca 0x33c03980a5004e 0x5a062c0170386)) (q (w 0x31466e81c318fe 0xc605a8031001e 0x31607d840d0595 0x31e1928c2114e9) (w 0x14d4483806301e5 0x132c26e848906de 0x13464b86f90992 0xd9417087a10f7e))))) (q (q (q (q (w 0x22c05280cf0452 0x347406280c70ff6 0x33c1148365188e 0x2940288d93014a) (w 0x14600b8031001e 0x11ea062c05f07e5 0x34607d87b90a02 0x14206bc50107e9)) (q (w 0x9b42dd4051816a 0x140406087fa816b 0x31401a40c189ba 0x345a01ac1451b42) (w 0x31c1718d4b0296 0xe84192840d05ee 0x2c9206dc0cd0a02 0x10a4036848706aa))) (q (q (w 0x322c2978531012e 0x18c0ad406d9a3a 0x14d44838005017a 0x564203863b06aa) (w 0x313c03685451372 0x51407581311a3a 0x1e452a406d806a 0x2f400f81330452)) (q (w 0x2fa00fc1450176 0x56c1d28bbd006e 0xf200fc159003e 0x56400f80930132) (w 0x2ec61483ba803f 0x241c2448106806f 0x56c07980050456 0x3a2002cbbd05c2)))) (q (q (q (w 0x111441684a1066e 0x25426484cb1812 0x1437486f900fa 0x1efc64b8111009a) (w 0x2ef417087ef1032 0x7c10a80370f42 0x15142a089b902b2 0x144036856d0ae6)) (q (w 0x1fec01a81311916 0x3c68e814501b6 0xba002c0170062 0xcd4115863d016a) (w 0xb841aa8a7f0646 0x1e8400987bf0016 0x1be405186b900fa 0x5440a184890182))) (q (q (w 0xf8406880b1141a 0x144428a89b51372 0x322c06d87fb000a 0xc400781451a3a) (w 0x249c3ae4005802e 0x1e843f78819192e 0x3342b687fb189e 0x8a40c9875c803f)) (q (w 0x190c19185b70456 0x249c34483350d66 0x325c0888a61057e 0x4c43f788190f7e) (w 0x1fec02e82e11372 0x149c14d803d01ae 0x3474075815f003e 0x1402081451916)))))) (q (q (q (q (q (w 0x1e8400b8031001e 0x14540688d20803f 0x57c00f84dd0a02 0x5c0078d1d000a) (w 0x24d445640058062 0x14fc204847f0152 0x15cc2b788ab1372 0x22b200fc1c302c2)) (q (w 0x26d44dc8cd1142a 0x58400f85110a2a 0x1400b80310386 0x3bc16f88ac803f) (w 0xd60e1816119ba 0x14645801f002e 0x16c01540058062 0xb5408280d2803f))) (q (q (w 0x20743df8c970eee 0x7e41eb801305c2 0x65c3fd8017003e 0x1f02015c0051a3a) (w 0x7e400f4031834a 0x2f6a01bc005002e 0x3407d84c709ba 0xf42448355014e)) (q (w 0x1360cb87fb120e 0x1460cb8be702a9 0x30c35c8e29063d 0x1343df87770df2) (w 0x3c0c0801305c2 0xdc028801f03fe 0x347400b802b000a 0x16041800500b6)))) (q (q (q (w 0x1200bc0410015 0x232c1d6400585ae 0xae14c8322803f 0x1cf200ac0cf0029) (w 0x63201bc05500a6 0x132a026c2830cca 0x3b400a40438086 0x14646483b0802b)) (q (w 0x14e4c988d7059d 0x6f40dd80230159 0x1765bb81bc80ab 0x2b12036cca50009) (w 0x17400581f50122 0x7040d581bc80bb 0xf2c02140798122 0x2c0f688fc8087))) (q (q (w 0x8c04f816307ca 0x70c0cd81bb037a 0x24e06782288123 0x5ac3e0409599e2) (w 0x264c41b86890566 0x1a5a04bc005011e 0x5b458b40998436 0x3a2a04fc40d0616)) (q (w 0x1efc3f7808f0436 0x1e843bb80050fc2 0xb840e440a38106 0x29e02d82f7081a) (w 0x1e40d1800702ad 0x140ed83e500de 0x26d41274007801e 0x3c6d0854315ca))))) (q (q (q (q (w 0x16c19282548153 0x2d629b816e815b 0x200c405883108a9 0x3c00287bb17e6) (w 0xdb432088968177 0x28341e285371666 0xdec02380490816 0x3c002805b064a)) (q (w 0x1f8440288190032 0x6f2023c7ef0146 0x283403181b50342 0xc941bd80490616) (w 0x11c65240bd80b6 0x2d041464047800a 0x20143f7877709d2 0x1f8405180071032))) (q (q (w 0x11e02387fb000a 0x1b6c1e8841302dd 0x109c25383f7077a 0x296c6418aa90a6e) (w 0xacc260845b112e 0x1b1c44a86bf0e8a 0x6436886c511c6 0x2860508098817f)) (q (w 0x6400787730f76 0x2843db40c1800a 0x15fc06080bf0ede 0x1da400287e10146) (w 0x3c40c8019008e 0x29c11780be8143 0x15ec05d80870f7e 0x1afc36188c50142)))) (q (q (q (w 0x3c00c88190da2 0x1da400287e10146 0x41404c4087808e 0x29e3b987bb0143) (w 0xa343b780a10f6d 0x1c6348819014e 0x11c3b480870ff6 0x11e3f080a3000a)) (q (w 0x173c06f82a50179 0x325c06c4087801e 0x1ddc19d81050002 0x1f8404387fb0f7e) (w 0x201405180470b9e 0x19c17080b8810f 0x1efc00c800f0026 0x2863f080870ed2))) (q (q (w 0x25bc1fe87b102b9 0x2842bd8013011a 0x23604380a3001e 0x2050c2270001) (w 0x73c3ba40a7843e 0xb8400280a70ef6 0x1c2e787fb0002 0x1f840238087011a)) (q (w 0x2843f040078146 0x1e00387be808f 0x20643bb82e11d1d 0xfc000c7fb0002) (w 0x5c40d187e1194a 0x3c051805b000a 0x288c4e04087800e 0x16c06680c70816)))))))) (q (q (q (q (q (q (q (w 0x1dda046c1790b9e 0xb8404687fb1b36 0x2764054817902b2 0x68c01387e1010e) (w 0x121402d800502e2 0x1efc003800f0146 0x3c0948048810f 0x1fec0d18046811b)) (q (w 0x14051817100b6 0x3ec04c40478f7e 0x1ddc3df8819081a 0x68c3f0800f008e) (w 0x28c02d800502e2 0x2f9c031800c808f 0xfe428f83bf083e 0x9c056854305ba))) (q (q (w 0x1fea006c00f00b6 0x15ec0068039046a 0x68c04380470b9e 0x28c007805b02e2) (w 0x20c00280070fc2 0x6f41438152800f 0x1f92006c05b030a 0x1ed43f187df0216)) (q (w 0x353c35540278eda 0x131c25288370192 0xecc028879f0eea 0xc7c1908cf5045e) (w 0x236c41c867d0062 0x1afc3618685118a 0x9c3dc82b30da2 0x1a018c7fb0ed2)))) (q (q (q (w 0x36841fe40478baa 0x14600780470af6 0x167c27b873b0c69 0x1f7c3f28101003a) (w 0x1e5c3b687b50fba 0x10f40108769000a 0xc7a043c00f000e 0xc94462852301f6)) (q (w 0x4c35f82e10f7e 0x1da400280870da2 0x3c003843d0042 0x150c08b8d16810f) (w 0x1440438013064a 0x2064023857b0746 0x3c003843d0042 0x652028c0070ba2))) (q (q (w 0xbc26e809b0d46 0x4e41b582690406 0x26fc2a182610a4a 0xf445a81b107aa) (w 0xfcc0ba803b018a 0x1fec00280331b42 0x11c2bd80b10f72 0x3c003843d0042)) (q (w 0x382400f403380a2 0x9c01887a30f82 0x1402380330ed2 0x10f401080510ff6) (w 0x1a00fc00f000e 0x43c00f80278ba2 0x1404c8818803f 0xdb462a40318eee))))) (q (q (q (q (w 0xce007863f0c86 0x112a028c0310f7d 0x120420b844f104e 0x312401e8ae907ba) (w 0x8419280e105ee 0x21e01d800f087a 0x21c3dc80510fc1 0x1c21e80210af6)) (q (w 0x1c2e88047001e 0x21e2bd803880a3 0x840288047003e 0x7e0078007087a) (w 0x1ee43df85d10061 0x10f401087e1003e 0x1e840db800f000e 0xec1458156803f))) (q (q (w 0x4007800500b6 0x1f84003801f000a 0x843df4001804e 0x1c000800f087a) (w 0x60402d81a28003 0x3c003843d0042 0x68a000c001003e 0x1402d800d01ba)) (q (w 0x7e0018000800f 0x24a010c0430009 0x4280835f16d2 0x84c0774027801e) (w 0x12c01788648063 0xd541df85410b1e 0x2da431f80330c86 0xbe0008031001e)))) (q (q (q (w 0xf1c24480570b35 0xbc26e8933147a 0x8ac21d8031015e 0xb845b18323066a) (w 0x1fec05880130302 0x1a24359801f004e 0xa4002808f1326 0x1fbc080800f0002)) (q (w 0xa43d087bf0eee 0x17c17b40278002 0x3c0008029013e 0x84407402f8af6) (w 0x2354387802f0ff6 0x265c4c986890d66 0x1efc3f78027000a 0x9e3d080010052))) (q (q (w 0x1a243bb80e71039 0x1fbc4cb80051326 0x401487bf004e 0xbe2ea80278f42) (w 0x2021c0cb0001 0x1f450d40098012 0x149431f844f066a 0x85a023c2e106aa)) (q (w 0x8bc19186b70ce6 0xb840048031101e 0x1e8400987770202 0x1efc000802f000a) (w 0x21a004c0010052 0x2062018c029001e 0x8bc42a859f0ba2 0x1fec40e8777101e)))))) (q (q (q (q (q (w 0x9c00080050062 0x1efc0048043005e 0x4ea004c0010052 0x347c4dc80230866) (w 0x60402d80251312 0x24014801f03fe 0x224004c001001e 0x242e78034803f)) (q (w 0x252011c00f003e 0x240e1800101da 0x5410588ac804f 0x140118027194a) (w 0x400f80090386 0x22b406780190206 0x7c00481c300e6 0x11c429f80a50002))) (q (q (w 0x240078073115a 0x1a00ac001003e 0x70c0008029001e 0x2a02000c0150012) (w 0x13c53040079b9e 0x3c0028685118a 0x139c00340098222 0x264c46f8020800f)) (q (w 0x44400e87130df2 0x33d200ac00f000a 0x101c023401d867a 0x145c1ed401f88d6) (w 0x403d817508f2 0x12010c00f0262 0x20643f78023834e 0x4007802d064a)))) (q (q (q (w 0x1fbc047882c804f 0xb640c82b30222 0xb2017c9750761 0x9c3fd80050baa) (w 0x7a013c5cf100a 0xf428b89bf07aa 0x401d81b1116a 0x1dc036800f1b42)) (q (w 0x3c1f98175018a 0x10ac2ad401f8af6 0xc940058865025a 0x3c07580010606) (w 0x24684402d8302 0x1fec08880098dca 0x206411782b3005a 0x7c002857b101e))) (q (q (w 0x16843f7401f804e 0x28341e384130022 0x142419283ab06f6 0x15ec07580050002) (w 0xacc0044031801e 0x144078819045e 0x1dc01887fb0013 0x9c007801f00b2)) (q (w 0xf401d80b2803f 0x1a417b802d114a 0x3ac09880010606 0x1fba016c00f0af6) (w 0x1fec2e8880f002a 0x15ec00f8021005a 0x1e843df87e1004e 0xf401d8e6a803f))))) (q (q (q (q (w 0x3ec0918023005e 0x206403383250566 0xb84000800f000a 0xacc4ab802e8043) (w 0x9e088801305c2 0x9c3f8806b012d 0x2012013c111000a 0x863f080130042)) (q (w 0xcf417082b3005d 0xb640e80131032 0x1f8401087fb0222 0x8600f87bf000a) (w 0x82018ce6b1c71 0x23844c940218b9e 0x11e02f80768087 0xb8400780050086))) (q (q (w 0x2b4c4d8800a8097 0x8bc02587d90076 0xc9400080050fbe 0x338c3d5404b801e) (w 0x8e00280231cd6 0x23c021801d1435 0x12432985ec803b 0x57c155859d0cee)) (q (w 0xafc01788c717fa 0x39ac67187f31436 0x18341d18005003a 0x3c17b82e107fa) (w 0x3c17b80470af6 0x20cc24f40438af6 0x206401188311016 0xff430683250086)))) (q (q (q (w 0x38417b804b05c2 0x1400f857b001e 0x38c01e40238042 0xc9417b80230076) (w 0x842bd8001001e 0x338c06a87f28047 0x1400982e1003a 0xb1c072403d8222)) (q (w 0xacc37b88951802 0x28ec01786b702be 0x207419e84e714fe 0x4c1708111000a) (w 0x174440340438ba2 0x20cc00982e10f56 0x1f8401e804317e6 0x8400280230ff6))) (q (q (w 0x1fd2011c7bf003e 0xb402980070ba2 0x2074402880f12ae 0x1efc00287e10222) (w 0x3c01180390ff6 0x1e8400f80210af6 0x6e2003cc250106 0x7e000800f0a2a)) (q (w 0x140c0a084350ad9 0x862a18001001e 0x1b54209845f01fd 0x263c16e874f0f6e) (w 0x2ff402280270f82 0x843fd85d50b9e 0x473d8013000a 0x7e3f08007003e))))))) (q (q (q (q (q (w 0xc946a082ad0ad9 0x86000800f0a06 0x843fd81110055 0x150c092822f0102) (w 0x143da87df0ea6 0x39ec00982e1001e 0x1c00f857b0002 0x4007809c8047)) (q (w 0x28a402f88b4804f 0x44400e80310036 0x39ec00982e1000a 0x843fd80230002) (w 0x7c007857b024a 0x1efc0038543004e 0x14ac214856c8037 0x34bc01983550a82))) (q (q (w 0x173c4c7802f066a 0xfc12c87fb0222 0xb8400080050a2a 0xbac00b401f801e) (w 0x604000800f011a 0x1c00f89570156 0x1f843df801305c2 0x2c02080da802f)) (q (w 0x41d083030022 0x3c2bd80eb0302 0x1fbc2e880088023 0x443fd8111002a) (w 0x5c40787e1000e 0x7412f40098f7e 0x1eac3fd88190222 0x8bc00489570072)))) (q (q (q (w 0x1f8400b857b101e 0x3c002801b0f7e 0x263d0801305c2 0x466e86630069) (w 0x460078009000e 0x1f840b586c31b85 0x1efc00289571032 0x40048cdd0cc6)) (q (w 0x1efc0888011000e 0x20c3d08009033e 0x159420980b4800f 0x44c374870700fe) (w 0x1b7a004c469010a 0x16c01d800b0236 0x2014004875c8017 0x240fa81908013))) (q (q (w 0x1f8440c800b0fde 0x6040038001000a 0xba005c5cf0013 0x230c0dd401181f6) (w 0x560cd8b2a8027 0x4a00bc8c300b9 0x5a009c1f51746 0x5e0008ba3029e)) (q (w 0x5a00dc07902ad 0x2b6c05b40178032 0x2a00ec1c30122 0x2dc02e400b80e2) (w 0x7d40d9401f9746 0x6400f40218002 0x400481c311fa 0x1bc0844019800e))))) (q (q (q (q (w 0x58c61f81770d4e 0x7400c8075131e 0x240e1819f0f7e 0x2c0038001000a) (w 0x230c08f801a8013 0x2e8c00780050026 0x245a009c0070002 0x1d7411780850562)) (q (w 0x1f8440787ef0f7e 0x1744009800b000a 0x12240bd40098012 0x18404582e1020e) (w 0x6f41e580fb00c6 0x8bc61f81bb00aa 0x67c3df801d00de 0x2403a81630386))) (q (q (w 0x4002800b0026 0xb840084009800e 0x343df81bb131e 0x1f84002805b0042) (w 0x24003800103f2 0x7e439685cf066a 0x2e00080070012 0x6ec07d802d0f7d)) (q (w 0x2c0fc800500b6 0x400380090fc2 0x24032806d0b9e 0x46400a8001000e) (w 0x4003800903f2 0x1407b80f08017 0x243f0800b002e 0x4640fc8015000e)))) (q (q (q (w 0x2600380010012 0x2408e805b02fd 0x1e000800f000e 0x1cc00340038006) (w 0x1efc15a8e528013 0x1d743d0880f1032 0x2e0038029000a 0xce401b804d0bc1)) (q (w 0x8b40b58d5911c6 0x117c15a86890d16 0x1d743d08b310222 0x1fbc3df881d1032) (w 0x1fec00285d517fa 0xa41088259038e 0xc00080f905be 0x3e4005800f000e))) (q (q (w 0x84412c81c70ff6 0x1c000800f0006 0x1412c8136800b 0x1600080030012) (w 0x1b4c1228a29046d 0x15044dc84bf019e 0x1cc0528211004a 0xc0028119000e)) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h59 h61 h94 h95 h109 h111 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573951 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4123,(R u1 Z9 1),(R u1 Z9 1)⟩,Z814,(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125)⟩,⟨Z308,(R u18 Z1082 18),Z2056,Z3439⟩,⟨Z518,(R u18 Z1303 18),Z2255,Z3761⟩,⟨Z658,(R u94 Z1527 94),Z2604,Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1905,Z3003⟩,⟨Z340,(R u119 Z1162 119),(R u34 Z2119 34),Z3517⟩,⟨Z546,(R (R Z1366 u31 31) u59 59),Z2274,Z3829⟩,⟨(R u94 Z713 94),(R u94 Z1547 94),Z2655,(R (R Z3976 u53 53) u117 117)⟩⟩,⟨⟨Z186,Z953,(R (R Z1979 u47 47) u55 55),(R Z3121 u123 123)⟩,⟨Z403,Z1213,Z2170,Z3615⟩,⟨Z565,Z1404,(R u109 Z2357 109),Z3872⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1736 98),(R (R Z2778 u50 50) u53 53),Z4046⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1000 82),Z2025,Z3319⟩,⟨(R u65 Z446 65),Z1235,Z2226,Z3680⟩,⟨Z619,Z1436,(R (R Z2456 u47 47) u64 64),Z3916⟩,⟨Z792,(R Z1793 u97 97),(R (R Z2883 u55 55) u64 64),(R (R Z4074 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4138,(R u65 Z28 65),(R u65 Z28 65)⟩,Z818,(R u98 Z1838 98),(R Z2963 u125 125)⟩,⟨Z315,(R u94 (R u82 Z1113 82) 94),Z2064,Z3463⟩,⟨Z525,(R u82 Z1322 82),Z2259,Z3773⟩,⟨(R u109 Z664 109),(R u94 Z1532 94),(R u119 Z2621 119),Z3952⟩⟩,⟨⟨(R u65 Z128 65),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1932 98),(R Z3017 u114 114)⟩,⟨Z344,(R Z1176 u95 95),(R u34 Z2131 34),Z3543⟩,⟨Z551,(R Z1388 u95 95),(R u109 Z2320 109),Z3847⟩,⟨Z724,Z1623,Z2678,Z4017⟩⟩,⟨⟨(R Z191 u66 66),(R Z965 u81 81),(R u119 Z1996 119),(R u63 (R u61 Z3128 61) 63)⟩,⟨(R u1 Z411 1),Z1217,(R (R Z2195 u47 47) u59 59),Z3619⟩,⟨Z595,Z1420,(R u109 Z2362 109),Z3896⟩,⟨Z780,Z1751,Z2799,Z4053⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1010 82),Z2031,Z3325⟩,⟨(R u65 Z452 65),Z1268,Z2230,Z3688⟩,⟨Z632,Z1440,Z2472,Z3923⟩,⟨Z796,(R Z1798 u97 97),(R u119 Z2889 119),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4154,(R u1 Z99 1),(R u1 Z99 1)⟩,Z822,Z1850,Z2969⟩,⟨Z328,(R u94 (R u82 Z1120 82) 94),Z2093,Z3488⟩,⟨Z531,(R u82 Z1329 82),Z2266,Z3789⟩,⟨(R Z692 u30 30),(R u94 Z1536 94),(R u119 Z2627 119),Z3959⟩⟩,⟨⟨(R Z165 u2 2),Z937,(R u98 Z1942 98),(R (R Z3093 u59 59) u64 64)⟩,⟨Z351,Z1190,(R u98 Z2148 98),Z3572⟩,⟨Z557,(R (R Z1392 u95 95) u123 123),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3858⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2690,Z4030⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z971 18),Z2011,(R u61 Z3183 61)⟩,⟨(R u1 Z423 1),Z1225,Z2211,Z3635⟩,⟨Z610,Z1425,Z2367,Z3902⟩,⟨Z784,(R Z1770 u33 33),(R u127 (R u119 Z2840 119) 127),(R (R Z4060 u53 53) u117 117)⟩⟩,⟨⟨Z287,Z1023,Z2044,Z3335⟩,⟨Z486,Z1280,Z2236,Z3716⟩,⟨(R u109 Z648 109),Z1447,(R (R Z2485 u111 111) u128 128),Z3929⟩,⟨Z806,(R u34 Z1802 34),(R u61 Z2917 61),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4158 u53 53) u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,Z826,Z1882,Z2994⟩,⟨Z332,(R (R Z1153 u31 31) u55 55),Z2106,Z3496⟩,⟨Z542,Z1349,Z2270,Z3813⟩,⟨(R u94 Z703 94),(R u94 Z1541 94),(R u119 Z2639 119),Z3969⟩⟩,⟨⟨Z175,Z948,(R u98 Z1949 98),Z3113⟩,⟨Z385,Z1200,(R u98 Z2157 98),Z3579⟩,⟨Z561,Z1398,Z2342,Z3863⟩,⟨(R Z772 u111 111),(R u34 Z1720 34),(R Z2695 u114 114),Z4039⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z985 18),Z2017,(R u94 Z3223 94)⟩,⟨(R u65 Z437 65),Z1230,(R (R Z2221 u111 111) u123 123),Z3642⟩,⟨Z615,Z1429,Z2371,Z3909⟩,⟨Z788,Z1781,(R u127 (R u119 Z2852 119) 127),Z4067⟩⟩,⟨⟨(R Z298 u66 66),Z1063,Z2052,Z3395⟩,⟨(R Z510 u66 66),Z1288,Z2250,Z3724⟩,⟨(R u109 Z653 109),(R u94 Z1479 94),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3936⟩,⟨Z810,(R u34 Z1814 34),Z2932,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4135,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z815,(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125)⟩,⟨Z309,(R u18 Z1083 18),Z2057,Z3452⟩,⟨Z519,(R Z1311 u30 30),Z2256,Z3762⟩,⟨(R u109 Z659 109),(R u94 Z1528 94),(R (R Z2616 u55 55) u59 59),Z3945⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z906 82),(R u34 Z1911 34),Z3004⟩,⟨Z341,Z1167,(R u34 Z2122 34),Z3536⟩,⟨Z547,(R (R Z1367 u31 31) u59 59),Z2275,Z3830⟩,⟨Z715,(R u94 Z1551 94),Z2656,Z3977⟩⟩,⟨⟨Z187,Z960,(R (R Z1982 u47 47) u55 55),(R (R Z3122 u123 123) u128 128)⟩,⟨Z404,Z1214,Z2179,Z3616⟩,⟨Z588,Z1407,(R u109 Z2358 109),Z3875⟩,⟨Z777,(R u98 Z1739 98),Z2793,Z4048⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1007 82),Z2026,Z3320⟩,⟨(R u65 Z447 65),(R Z1260 u17 17),Z2227,Z3683⟩,⟨Z620,Z1437,(R (R Z2458 u47 47) u64 64),Z3917⟩,⟨Z793,(R Z1794 u97 97),(R (R Z2884 u55 55) u64 64),Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4139,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z819,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z317,(R u82 Z1114 82),Z2068,Z3464⟩,⟨Z528,(R u82 Z1323 82),Z2261,Z3774⟩,⟨Z665,(R u94 Z1533 94),Z2623,Z3955⟩⟩,⟨⟨(R u65 Z129 65),Z917,(R u98 Z1936 98),Z3071⟩,⟨Z346,Z1182,(R u34 Z2134 34),Z3560⟩,⟨Z554,(R (R Z1389 u95 95) u123 123),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3848⟩,⟨Z735,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2681,Z4019⟩⟩,⟨⟨(R Z193 u66 66),(R Z966 u81 81),(R u119 Z2000 119),(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u1 Z414 1),Z1222,(R (R Z2196 u47 47) u59 59),Z3620⟩,⟨Z597,Z1421,(R u109 Z2363 109),Z3897⟩,⟨Z781,Z1763,(R (R Z2802 u114 114) u117 117),Z4054⟩⟩,⟨⟨Z244,(R u82 Z1011 82),Z2039,Z3327⟩,⟨Z471,Z1273,Z2231,Z3697⟩,⟨Z645,Z1441,Z2474,Z3924⟩,⟨Z797,Z1799,Z2901,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4155,(R u1 Z100 1),(R u1 Z100 1)⟩,Z823,Z1852,Z2981⟩,⟨Z329,Z1129,(R u109 Z2096 109),Z3489⟩,⟨Z532,(R u94 (R u82 Z1331 82) 94),Z2267,Z3792⟩,⟨(R Z694 u30 30),(R u94 Z1538 94),(R u119 Z2632 119),Z3964⟩⟩,⟨⟨Z172,(R Z938 u17 17),(R u98 Z1943 98),(R (R Z3094 u59 59) u64 64)⟩,⟨Z377,Z1191,(R u98 Z2151 98),Z3575⟩,⟨Z558,(R (R Z1393 u95 95) u123 123),(R (R u109 Z2327 109) u125 125),Z3860⟩,⟨(R (R Z750 u31 31) u47 47),(R u94 Z1643 94),Z2691,Z4034⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z972 18),Z2013,Z3220⟩,⟨(R u1 Z424 1),Z1226,(R (R Z2217 u111 111) u123 123),Z3637⟩,⟨Z612,Z1426,Z2368,Z3903⟩,⟨Z785,Z1777,(R u127 (R u119 Z2841 119) 127),Z4061⟩⟩,⟨⟨Z288,Z1037,Z2045,Z3337⟩,⟨Z497,(R Z1282 u81 81),Z2240,Z3719⟩,⟨Z650,(R u61 Z1466 61),(R (R Z2486 u111 111) u128 128),Z3931⟩,⟨Z807,(R u34 Z1803 34),(R u61 Z2918 61),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4159 u53 53) u117 117),(R u1 Z104 1),(R u1 Z104 1)⟩,Z827,(R u109 Z1887 109),Z2995⟩,⟨Z333,(R (R Z1154 u31 31) u55 55),(R u109 Z2109 109),Z3500⟩,⟨Z543,Z1355,Z2271,Z3823⟩,⟨Z704,(R u94 Z1542 94),(R Z2644 u123 123),Z3970⟩⟩,⟨⟨Z176,Z949,Z1955,(R (R Z3118 u123 123) u128 128)⟩,⟨Z400,Z1202,(R u98 Z2158 98),Z3587⟩,⟨Z562,Z1400,Z2344,Z3864⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1723 34),(R Z2696 u114 114),Z4041⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z997 82),Z2019,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z440 65),Z1231,(R (R Z2222 u111 111) u123 123),Z3644⟩,⟨Z616,Z1430,Z2381,Z3912⟩,⟨Z789,Z1789,(R u119 (R Z2855 u117 117) 119),Z4068⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1071 u81 81) u117 117),Z2053,Z3420⟩,⟨Z512,(R u18 Z1290 18),Z2252,Z3756⟩,⟨(R u109 Z654 109),(R u94 Z1481 94),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3938⟩,⟨Z811,(R u34 Z1815 34),Z2946,(R (R Z4119 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4136 u53 53) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z816,(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z310,(R u18 Z1089 18),Z2058,Z3460⟩,⟨Z522,(R u82 Z1316 82),Z2257,Z3763⟩,⟨(R u109 Z660 109),(R u94 Z1529 94),(R (R Z2619 u55 55) u59 59),Z3946⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z907 82),(R u34 Z1916 34),(R Z3015 u114 114)⟩,⟨Z342,(R u119 Z1168 119),(R u34 Z2125 34),Z3540⟩,⟨Z548,Z1370,(R u109 Z2307 109),Z3831⟩,⟨(R u94 Z716 94),(R u94 Z1552 94),Z2665,Z3979⟩⟩,⟨⟨(R Z189 u66 66),Z961,(R (R Z1983 u47 47) u55 55),(R Z3123 u128 128)⟩,⟨Z405,Z1215,(R (R Z2191 u47 47) u59 59),Z3617⟩,⟨Z590,Z1412,(R u109 Z2359 109),Z3881⟩,⟨Z778,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2794,Z4049⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1008 82),Z2028,Z3323⟩,⟨(R u65 Z449 65),Z1262,Z2228,Z3684⟩,⟨Z621,Z1438,(R (R Z2459 u47 47) u64 64),Z3918⟩,⟨Z794,(R Z1795 u97 97),(R u119 Z2886 119),Z4077⟩⟩⟩,⟨⟨⟨⟨Z88,Z4140,Z88,Z88⟩,Z820,(R u98 Z1840 98),Z2965⟩,⟨Z318,(R u82 Z1115 82),(R (R Z2089 u33 33) u45 45),Z3465⟩,⟨Z529,(R u94 (R u82 Z1325 82) 94),Z2262,Z3784⟩,⟨Z676,(R u94 Z1534 94),Z2624,(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z130 65),Z922,(R u98 Z1937 98),Z3091⟩,⟨Z349,Z1184,(R u34 Z2137 34),Z3561⟩,⟨Z555,(R (R Z1390 u95 95) u123 123),(R (R u109 Z2324 109) u111 111),Z3849⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1629 u30 30) u31 31) u64 64),Z2682,Z4025⟩⟩,⟨⟨Z194,(R Z967 u81 81),(R u119 Z2003 119),(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨(R u1 Z417 1),Z1223,Z2200,Z3632⟩,⟨Z598,Z1423,(R u109 Z2364 109),Z3900⟩,⟨Z782,Z1764,(R (R Z2804 u114 114) u117 117),Z4056⟩⟩,⟨⟨Z255,(R u82 Z1012 82),Z2041,Z3328⟩,⟨Z472,Z1274,Z2233,Z3703⟩,⟨Z646,Z1442,(R (R Z2482 u111 111) u128 128),Z3925⟩,⟨Z804,(R u34 Z1800 34),(R Z2911 u128 128),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4156,(R u1 Z101 1),(R u1 Z101 1)⟩,Z824,(R (R (R Z1877 u33 33) u45 45) u53 53),(R Z2990 u50 50)⟩,⟨Z330,Z1135,(R u109 Z2102 109),Z3493⟩,⟨Z539,(R u94 (R u82 Z1332 82) 94),Z2268,Z3794⟩,⟨(R u94 Z700 94),(R u94 Z1539 94),(R u119 Z2633 119),Z3965⟩⟩,⟨⟨Z173,(R Z940 u17 17),(R u98 Z1944 98),(R (R Z3096 u59 59) u64 64)⟩,⟨Z378,Z1192,(R u98 Z2152 98),Z3577⟩,⟨Z559,Z1394,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3861⟩,⟨Z751,(R u94 Z1644 94),Z2692,Z4035⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z981 18),Z2014,(R u94 Z3221 94)⟩,⟨(R u1 Z426 1),Z1227,(R Z2218 u111 111),Z3639⟩,⟨Z613,Z1427,Z2369,Z3906⟩,⟨Z786,Z1779,(R u127 (R u119 Z2849 119) 127),Z4063⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1048 u17 17) u53 53),Z2046,Z3339⟩,⟨Z498,(R Z1285 u81 81),Z2241,Z3721⟩,⟨(R u109 Z651 109),(R u61 Z1467 61),(R Z2487 u128 128),Z3934⟩,⟨Z808,(R u34 Z1811 34),(R u61 Z2919 61),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4160 u53 53) u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,Z829,(R u109 Z1893 109),Z2997⟩,⟨Z334,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),Z3505⟩,⟨Z544,(R (R Z1363 u31 31) u59 59),Z2272,Z3826⟩,⟨(R u94 Z707 94),(R u94 Z1545 94),Z2647,Z3972⟩⟩,⟨⟨Z184,Z951,Z1958,(R (R Z3119 u123 123) u128 128)⟩,⟨Z401,Z1210,(R u98 Z2160 98),Z3613⟩,⟨Z563,Z1401,Z2345,Z3866⟩,⟨(R (R Z774 u95 95) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2699 u114 114),Z4044⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z998 82),Z2020,Z3317⟩,⟨(R u65 Z441 65),Z1232,Z2223,Z3663⟩,⟨Z617,Z1432,Z2435,(R (R Z3913 u53 53) u117 117)⟩,⟨Z790,Z1790,(R (R Z2880 u55 55) u64 64),Z4070⟩⟩,⟨⟨Z300,(R (R Z1072 u81 81) u117 117),Z2054,Z3434⟩,⟨Z513,(R u18 Z1297 18),Z2253,Z3758⟩,⟨Z656,Z1490,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3939⟩,⟨Z812,(R u98 Z1826 98),Z2947,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4137,(R u65 Z25 65),(R u65 Z25 65)⟩,Z817,(R u98 Z1837 98),(R Z2962 u123 123)⟩,⟨Z314,(R u94 (R u82 Z1107 82) 94),Z2060,Z3462⟩,⟨Z524,(R u94 (R u82 Z1319 82) 94),Z2258,Z3764⟩,⟨(R u109 Z663 109),(R u94 Z1530 94),(R (R Z2620 u55 55) u59 59),Z3949⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z910 82),(R u34 Z1922 34),(R Z3016 u114 114)⟩,⟨Z343,(R u119 Z1171 119),(R u34 Z2128 34),Z3542⟩,⟨Z550,Z1381,(R u109 Z2309 109),Z3832⟩,⟨Z719,Z1606,(R Z2670 u50 50),Z3980⟩⟩,⟨⟨(R Z190 u66 66),Z963,(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3125 61) 63)⟩,⟨Z406,Z1216,(R (R Z2193 u47 47) u59 59),Z3618⟩,⟨Z594,Z1413,(R u109 Z2361 109),Z3895⟩,⟨Z779,Z1746,Z2795,Z4050⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1009 82),Z2029,Z3324⟩,⟨(R u65 Z450 65),Z1265,Z2229,Z3686⟩,⟨Z630,Z1439,(R (R Z2460 u47 47) u64 64),Z3919⟩,⟨Z795,(R Z1796 u97 97),(R u119 Z2888 119),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4153 u53 53) u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,Z821,(R u98 Z1841 98),Z2968⟩,⟨Z320,(R u94 (R u82 Z1119 82) 94),(R u109 Z2091 109),Z3467⟩,⟨Z530,(R u82 Z1328 82),Z2265,Z3787⟩,⟨Z678,(R u94 Z1535 94),(R u119 Z2626 119),Z3957⟩⟩,⟨⟨Z139,Z935,(R u98 Z1938 98),(R (R Z3092 u59 59) u64 64)⟩,⟨Z350,Z1187,(R u98 Z2145 98),Z3566⟩,⟨Z556,(R Z1391 u123 123),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3854⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1630 u30 30) u31 31) u64 64),Z2683,(R (R Z4029 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z205 1),Z970,(R Z2006 u111 111),Z3177⟩,⟨(R u1 Z421 1),Z1224,Z2205,Z3633⟩,⟨Z600,Z1424,(R u109 Z2365 109),Z3901⟩,⟨Z783,(R Z1769 u33 33),(R u127 (R u119 Z2837 119) 127),Z4059⟩⟩,⟨⟨Z275,Z1021,Z2042,Z3333⟩,⟨(R Z483 u2 2),Z1277,Z2235,Z3706⟩,⟨Z647,Z1446,(R (R Z2484 u111 111) u128 128),Z3928⟩,⟨Z805,(R u34 Z1801 34),Z2912,(R (R Z4109 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4157,(R u1 Z102 1),(R u1 Z102 1)⟩,Z825,(R u109 Z1880 109),Z2992⟩,⟨Z331,(R (R Z1151 u31 31) u55 55),(R u109 Z2103 109),Z3495⟩,⟨Z541,Z1341,Z2269,Z3799⟩,⟨Z701,(R u94 Z1540 94),Z2636,Z3966⟩⟩,⟨⟨Z174,(R Z941 u17 17),(R u98 Z1948 98),Z3111⟩,⟨Z383,Z1197,(R u98 Z2154 98),Z3578⟩,⟨Z560,Z1395,Z2329,Z3862⟩,⟨Z755,(R (R Z1657 u95 95) u128 128),Z2693,Z4038⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z983 18),Z2016,(R u94 Z3222 94)⟩,⟨(R u65 Z434 65),Z1228,(R (R Z2219 u111 111) u123 123),Z3641⟩,⟨Z614,Z1428,Z2370,Z3907⟩,⟨Z787,Z1780,(R u127 (R u119 Z2850 119) 127),Z4064⟩⟩,⟨⟨(R Z296 u66 66),Z1051,Z2051,Z3357⟩,⟨(R Z509 u66 66),(R Z1286 u81 81),Z2242,Z3722⟩,⟨Z652,(R u94 Z1478 94),Z2488,(R (R Z3935 u53 53) u117 117)⟩,⟨Z809,(R u34 Z1813 34),(R u61 Z2931 61),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4161 u53 53) u117 117),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z891 18),(R (R Z1901 u97 97) u117 117),Z2998⟩,⟨Z335,(R u119 Z1159 119),Z2117,Z3506⟩,⟨Z545,(R (R Z1364 u31 31) u59 59),Z2273,Z3828⟩,⟨(R u94 Z711 94),(R u94 Z1546 94),Z2652,Z3975⟩⟩,⟨⟨Z185,Z952,Z1965,(R (R Z3120 u123 123) u128 128)⟩,⟨Z402,Z1211,(R u98 Z2161 98),Z3614⟩,⟨Z564,Z1403,(R u109 Z2356 109),Z3868⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1735 98),Z2753,(R (R Z4045 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z999 82),Z2021,Z3318⟩,⟨(R u65 Z443 65),Z1233,Z2224,Z3670⟩,⟨Z618,Z1433,Z2446,Z3914⟩,⟨Z791,Z1792,(R (R Z2881 u55 55) u64 64),Z4073⟩⟩,⟨⟨Z305,(R (R Z1074 u81 81) u117 117),Z2055,Z3437⟩,⟨Z517,(R u18 Z1302 18),Z2254,Z3760⟩,⟨(R u109 Z657 109),(R (R Z1499 u95 95) u125 125),Z2594,Z3940⟩,⟨Z813,(R u98 Z1827 98),Z2948,Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
