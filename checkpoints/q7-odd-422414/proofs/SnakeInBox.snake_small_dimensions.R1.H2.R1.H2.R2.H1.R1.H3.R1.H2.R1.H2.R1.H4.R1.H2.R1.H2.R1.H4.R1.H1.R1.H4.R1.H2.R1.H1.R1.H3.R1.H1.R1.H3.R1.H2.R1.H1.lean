import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138550679928886) (lf 155659) (lf 155659)) (lf 100617059360903) (lf 123709085573321) (lf 2072825)) (node (node (lf 113810124972175) (lf 133056342933606) (lf 113810124972175) (lf 113810124972175)) (lf 7852236853) (lf 9150593986187708924056) (lf 3195205)) (node (lf 84628054252200188107210772) (lf 68723570860061) (lf 8929278099347788546210) (lf 3219847)) (node (lf 18144022454287) (lf 15638012041) (lf 64329148424243) (lf 102265185058846))) (node (node (node (lf 11208351879) (lf 14631329882) (lf 11208351879) (lf 11208351879)) (lf 102816082665643) (lf 133605361361107) (lf 3424519)) (node (lf 114908697043081) (lf 3691405335) (lf 1810525) (lf 3162451)) (node (lf 17044376608779) (lf 1597507) (lf 128108608413863) (lf 1597584)) (node (lf 53328528793629) (lf 129207314800843) (lf 112434676543674628493180980) (lf 12215148598))) (node (node (node (lf 1812062219) (lf 13825253454) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 16443482325) (lf 3490079)) (node (lf 1220629) (lf 8120639513) (lf 139103053766861) (lf 3539297)) (node (lf 120407194837147) (lf 1876169) (lf 1049465172316979368) (lf 10201096216)) (node (lf 123705863938193) (lf 15906480331) (lf 1684412238985478198) (lf 16241279011))) (node (node (node (lf 112709673787531) (lf 15369764960) (lf 112709673787531) (lf 112709673787531)) (lf 63225878437907) (lf 53332287234073) (lf 3359031)) (node (lf 87421443301511) (lf 1414163272302936090) (lf 53332555800609) (lf 3441009)) (node (lf 121506840682651) (lf 1646665) (lf 8389501035) (lf 102265050841116)) (node (lf 1417379) (lf 113813078204559) (lf 136904835801273) (lf 15704899690)))) (node (node (node (node (lf 1597575) (lf 119859250413626) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 123709085524113) (lf 3162371)) (node (node (lf 113811198697611) (lf 136355146301546) (lf 113811198697611) (lf 113811198697611)) (lf 12148170901) (lf 1558296054712647754) (lf 3162439)) (node (lf 101715094462601) (lf 103916399665309) (lf 958565) (lf 3473789)) (node (lf 1288047087694561294) (lf 58829174317131) (lf 134706483716275) (lf 119857371365406))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 129205167038635) (lf 5973385299) (lf 3277077)) (node (lf 936836693155233932) (lf 101717107859607) (lf 53332555816989) (lf 3359067)) (node (lf 50029725442067) (lf 811075) (lf 1044962122311188646) (lf 1876112)) (node (lf 2214830105) (lf 8634058124478226456770) (lf 139104664576213) (lf 1597603))) (node (node (node (lf 10403029131) (lf 133054732320846) (lf 10403029131) (lf 10403029131)) (lf 1062952877763674252) (lf 14564352199) (lf 3227941)) (node (lf 10182981059645553156114) (lf 101717107875993) (lf 123709890863261) (lf 3359079)) (node (lf 102815008776331) (lf 1630279) (lf 1630362445917470794) (lf 123155503644696)) (node (lf 1008894837687255184) (lf 14027432077) (lf 8121131065) (lf 16912449571))) (node (node (node (lf 918828892453707914) (lf 136354475212896) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602945179827) (lf 16711885013) (lf 3391803)) (node (lf 10268893319) (lf 103916399583387) (lf 1585320401054597152) (lf 3539313)) (node (lf 121506572230797) (lf 5973352521) (lf 139104127639757) (lf 119857237147676)) (node (lf 1876137) (lf 114363102445710) (lf 1711436585663037500) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 1008921229322158224) (lf 3260675)) (node (node (lf 113811198828687) (lf 138555109113976) (lf 113811198828687) (lf 113811198828687)) (lf 16443187381) (lf 121510733439179) (lf 3195211)) (node (lf 119309428072601) (lf 139100906021021) (lf 2007269) (lf 10201727000)) (node (lf 720663361889681550) (lf 58829174300683) (lf 134156727763122) (lf 126454441230366))) (node (node (node (lf 110510650499207) (lf 16241279043) (lf 110510650499207) (lf 110510650499207)) (lf 129204361715851) (lf 5973385237) (lf 3522841)) (node (lf 5570207763) (lf 828762948696850582) (lf 68725987057741) (lf 3539291)) (node (lf 50029859659795) (lf 1859779) (lf 8121032807) (lf 16644178040)) (node (lf 88521357631641) (lf 8634058124478159274122) (lf 9298262528114529304756) (lf 14631067738))) (node (node (node (lf 11476787339) (lf 14630559834) (lf 11476787339) (lf 11476787339)) (lf 96218677297294) (lf 14497235142) (lf 3309863)) (node (lf 116560313417877) (lf 136901614182553) (lf 9298167940976811344076) (lf 3391851)) (node (lf 837756402579759242) (lf 13893181639) (lf 130307900334251) (lf 133051108442136)) (node (lf 811043) (lf 8707854109071898132620) (lf 13872496542763149099064) (lf 1425475))) (node (node (node (lf 1216014781350232070) (lf 15705350250) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 1089971177462849698) (lf 15101272217) (lf 3350935)) (node (lf 12282224791) (lf 103366643761306) (lf 15101272273) (lf 3342709)) (node (lf 121508719730837) (lf 14564270279) (lf 1135037413930598572) (lf 126454307012636)) (node (lf 1026919682631073954) (lf 5436465229) (lf 16980549853) (lf 119858981978166)))) (node (node (node (node (lf 9597689991) (lf 138550948364346) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 63228026183699) (lf 3482023)) (node (lf 7600842271574514024582) (lf 1499191) (lf 120960977617098) (lf 3408207)) (node (lf 7969822190145161576584) (lf 1135011022027194524) (lf 6913024071) (lf 1425552)) (node (lf 87421510402190) (lf 129206509478091) (lf 68727329415221) (lf 138549069316126))) (node (node (node (lf 110512261243017) (lf 16912449603) (lf 110512261243017) (lf 110512261243017)) (lf 8633913990596238000266) (lf 16443416787) (lf 3359007)) (node (lf 3422773267) (lf 3825655861) (lf 139103322218715) (lf 3440993)) (node (lf 50031738707987) (lf 1679555) (lf 136904835915977) (lf 10939990040)) (node (lf 123705863954585) (lf 5436448781) (lf 991287) (lf 15435874339))) (node (node (node (lf 13624500363) (lf 133055537627226) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 14094483606) (lf 3162419)) (node (lf 30238650343447) (lf 1531963) (lf 9298154428528259072156) (lf 3244397)) (node (lf 1286173) (lf 13893165191) (lf 129758144512170) (lf 10469269532)) (node (lf 1859747) (lf 1504246261309063182) (lf 136905641107641) (lf 15033811040))) (node (node (node (lf 87420906365063) (lf 16644874360) (lf 87420906365063) (lf 87420906365063)) (lf 7852171315) (lf 123709622493337) (lf 3506497)) (node (lf 31337759301653) (lf 4094124085) (lf 106994141352965631956762658) (lf 3342711)) (node (lf 8117414157133615939724) (lf 15638077641) (lf 1990771) (lf 138548935098396)) (node (lf 96218610196615) (lf 6510223437) (lf 16980353213) (lf 126456051843126))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12482797626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875364007) (lf 114912858284177) (lf 2072801)) (node (node (lf 113811198713999) (lf 136354877866086) (lf 113811198713999) (lf 113811198713999)) (lf 93091568025198314593337364) (lf 1794139) (lf 3227973)) (node (lf 84628054252200188107210760) (lf 8389107765) (lf 827491) (lf 3375485)) (node (lf 17044242358287) (lf 8560262142083443769480) (lf 7718330451) (lf 10603749406))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 96218878664843) (lf 16309248211) (lf 3162383)) (node (lf 720655664502898824) (lf 11437233557518980268054) (lf 53332555817045) (lf 3277139)) (node (lf 32437673631771) (lf 581699) (lf 127008828350631) (lf 13825605710)) (node (lf 2214846489) (lf 120410416439435) (lf 139104933028083) (lf 12482723875))) (node (node (node (lf 5033287691) (lf 15369617486) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 14832803989) (lf 3522847)) (node (lf 15944596496403) (lf 11511308765289750364184) (lf 121510733389981) (lf 3195235)) (node (lf 102814874558603) (lf 1745101) (lf 1117020815994978472) (lf 13087473688)) (node (lf 123705863905425) (lf 13758980237) (lf 2039929) (lf 16241680498))) (node (node (node (lf 112710479093899) (lf 126458870415456) (lf 112710479093899) (lf 112710479093899)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3522871)) (node (lf 100615985504407) (lf 1414162721943142426) (lf 1585320401323098192) (lf 3457393)) (node (lf 86322065875085) (lf 5973286983) (lf 7315742797) (lf 10469531676)) (node (lf 1482915) (lf 114363102478534) (lf 1121530463204868280) (lf 16241770610)))) (node (node (node (node (lf 1335435) (lf 123157785346106) (lf 1335435) (lf 1335435)) (lf 8486285992611741450374) (lf 1008921229322191048) (lf 3187075)) (node (node (lf 96217938911367) (lf 138554169589866) (lf 96217938911367) (lf 96217938911367)) (lf 16443154611) (lf 1558296054712647706) (lf 3211591)) (node (lf 119309428007063) (lf 139100906021045) (lf 1876195) (lf 3506557)) (node (lf 1288046537603203086) (lf 58829979623499) (lf 133605898215603) (lf 123155906297886))) (node (node (node (lf 7305658333200028598407) (lf 15436636262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204227498123) (lf 7852433491) (lf 3211543)) (node (lf 936836693155233928) (lf 100617327796375) (lf 68725718605909) (lf 3391835)) (node (lf 32437539397643) (lf 1630403) (lf 127558852591782) (lf 15436218470)) (node (lf 53328528777241) (lf 8043708269824413548682) (lf 139104664576181) (lf 13825064995))) (node (node (node (lf 11476770955) (lf 136353267253326) (lf 11476770955) (lf 11476770955)) (lf 96218744414351) (lf 14564352151) (lf 3260709)) (node (lf 99516339658901) (lf 136901614297257) (lf 139103322218653) (lf 3211625)) (node (lf 120407194820747) (lf 56630151028807) (lf 1630362445917470762) (lf 15369175064)) (node (lf 319523) (lf 15906611405) (lf 8121032793) (lf 16912769148))) (node (node (node (lf 1171471) (lf 138553498501216) (lf 1171471) (lf 1171471)) (lf 133603213615283) (lf 14564368537) (lf 3506491)) (node (lf 12282175639) (lf 102816351084699) (lf 15101305049) (lf 3178869)) (node (lf 121508719730843) (lf 7047159881) (lf 139104127639725) (lf 123155772080156)) (node (lf 1482925) (lf 113813011087502) (lf 1711436585662906428) (lf 12214362166)))) (node (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 11342766217) (lf 1008921229187940496) (lf 3293443)) (node (lf 6420178585566483398790) (lf 12685058197) (lf 121510733439131) (lf 3244363)) (node (lf 6789122479188201341064) (lf 139100905971869) (lf 1892455) (lf 10470162460)) (node (lf 87971601793174) (lf 99739700883462732043010058) (lf 133605831098546) (lf 128653464518686))) (node (node (node (lf 110511187370119) (lf 16241942642) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 7852433429) (lf 3391773)) (node (lf 1812127763) (lf 101167352037526) (lf 68725987057693) (lf 3318163)) (node (lf 32437673615371) (lf 696393) (lf 7047274569) (lf 16912613500)) (node (lf 88521357631633) (lf 1679437) (lf 9298276040562678857908) (lf 15033172003))) (node (node (node (lf 13624270987) (lf 15369715802) (lf 13624270987) (lf 13624270987)) (lf 11745443982) (lf 14497235094) (lf 3162411)) (node (lf 1237015) (lf 833265998702641304) (lf 8265136760400524181660) (lf 3457387)) (node (lf 981871590655615114) (lf 15503794375) (lf 130307900137643) (lf 136349643374616)) (node (lf 1368227) (lf 1695823) (lf 16712114409) (lf 1597614))) (node (node (node (lf 87420906365067) (lf 16241279077) (lf 87420906365067) (lf 87420906365067)) (lf 1089973376486105250) (lf 16711885001) (lf 3375425)) (node (lf 12282159239) (lf 846779546229620890) (lf 15101272225) (lf 3162487)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 1135037413527748780) (lf 128653330300956)) (node (lf 1368103) (lf 53331750412361) (lf 16980549821) (lf 123157516910646)))) (node (node (node (node (lf 10134560903) (lf 13825065027) (lf 10134560903) (lf 10134560903)) (lf 58827831861259) (lf 12470512450370236071954) (lf 3514795)) (node (lf 79724190736521) (lf 3825655859) (lf 120960977617050) (lf 3457359)) (node (lf 7969822190145161560200) (lf 499769) (lf 13208337187768711561254) (lf 12214992950)) (node (lf 1318945) (lf 113813212455051) (lf 68727597867093) (lf 1425443))) (node (node (node (lf 900812294652502150) (lf 16913031292) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913991695749628042) (lf 14295916693) (lf 3408159)) (node (lf 5570256915) (lf 3825655833) (lf 123709890977949) (lf 3473761)) (node (lf 50031738707979) (lf 1745091) (lf 136904835915945) (lf 11678187544)) (node (lf 123705863954577) (lf 7315628109) (lf 942183) (lf 15436374118))) (node (node (node (lf 7453250302387237781643) (lf 136354072559706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284441139) (lf 1777753) (lf 3277107)) (node (lf 30238650327059) (lf 33539064487963) (lf 9298167940976408625308) (lf 3285391)) (node (lf 51131384569877) (lf 127007486173319) (lf 129758144315562) (lf 10940022812)) (node (lf 434211) (lf 1504246261309030414) (lf 16712016089) (lf 1425509))) (node (node (node (lf 96216999387271) (lf 16912449637) (lf 96216999387271) (lf 96216999387271)) (lf 4094107701) (lf 136903762026649) (lf 3522881)) (node (lf 48932092846103) (lf 4094124061) (lf 133606435250403) (lf 3424633)) (node (lf 8117414155484147122316) (lf 14027399305) (lf 7852679267) (lf 10940039198)) (node (lf 127005338443943) (lf 6510223433) (lf 139104664527069) (lf 128655075131446))))) (node (node (node (node (node (lf 1138823) (lf 13087752250) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 123709085573265) (lf 2040033)) (node (node (lf 96217938911371) (lf 138553901154406) (lf 96217938911371) (lf 96217938911371)) (lf 12416622771) (lf 51133398278171) (lf 3293509)) (node (lf 84122774184073) (lf 8389107741) (lf 860261) (lf 3391869)) (node (lf 1288047087694594070) (lf 1663051) (lf 7718199347) (lf 13087522846))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (lf 129204361732267) (lf 1089990970819895490) (lf 3244303)) (node (lf 7674566190327676371080) (lf 101717107957927) (lf 53332555817037) (lf 3342675)) (node (lf 50029859676187) (lf 614467) (lf 127558852821190) (lf 14630912090)) (node (lf 53328528793625) (lf 129206509461643) (lf 136905641320661) (lf 12483584058))) (node (node (node (lf 2885902347) (lf 126457662455886) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 16443416725) (lf 3178789)) (node (lf 29138736029715) (lf 101717107974297) (lf 139103053766813) (lf 3309923)) (node (lf 120407060603019) (lf 1876173) (lf 1925227) (lf 113259898847256)) (node (lf 1008894837821505688) (lf 14832771277) (lf 8121131113) (lf 16643981347))) (node (node (node (lf 95118293082253) (lf 128657893703776) (lf 95118293082253) (lf 95118293082253)) (lf 92487031319405306755432466) (lf 12691900403601361141784) (lf 3211577)) (node (lf 10671562903) (lf 103916399648939) (lf 1585320401323098144) (lf 3482023)) (node (lf 121506572230805) (lf 7047028807) (lf 8389501005) (lf 13087506460)) (node (lf 1417385) (lf 936862535504150670) (lf 2072701) (lf 16644423800)))) (node (node (node (node (lf 1597579) (lf 12483076154) (lf 1597579) (lf 1597579)) (lf 8486322021408760414342) (lf 941365585509941392) (lf 3195139)) (node (node (lf 113810124955783) (lf 136355683172466) (lf 113810124955783) (lf 113810124955783)) (lf 12685090997) (lf 1558296054712582170) (lf 3342663)) (node (lf 119307280490633) (lf 103916399599773) (lf 1908965) (lf 3539325)) (node (lf 88521357615255) (lf 58829979639883) (lf 134156727894226) (lf 10604027934))) (node (node (node (lf 84122371432583) (lf 15704342595) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 5704933397) (lf 3277079)) (node (lf 936836693155217544) (lf 101167352135846) (lf 68725718605853) (lf 3473755)) (node (lf 50031738724379) (lf 1663171) (lf 127008761233574) (lf 15704653930)) (node (lf 6509830173) (lf 8634004080183119200394) (lf 134706483601589) (lf 13825761358))) (node (node (node (lf 13624254603) (lf 138552290541646) (lf 13624254603) (lf 13624254603)) (lf 96218677297294) (lf 14564253847) (lf 3309861)) (node (lf 117108525703317) (lf 136901614297241) (lf 139103053717661) (lf 3342697)) (node (lf 120409073901723) (lf 56630151012359) (lf 1630362445917274154) (lf 126454038577176)) (node (lf 352291) (lf 14832738445) (lf 8120901689) (lf 12215238710))) (node (node (node (lf 43432789794827) (lf 15435874405) (lf 43432789794827) (lf 43432789794827)) (lf 133603213631667) (lf 15101272265) (lf 3522875)) (node (lf 100615985488007) (lf 103366643826858) (lf 15101305041) (lf 3277173)) (node (lf 121508719763613) (lf 5973286921) (lf 130307900154029) (lf 10469810204)) (node (lf 1876141) (lf 1712209) (lf 1711436585126035516) (lf 13087719478)))) (node (node (node (node (lf 4764852231) (lf 133053390143546) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 1728595) (lf 3326211)) (node (lf 7600770206283894702214) (lf 16443220149) (lf 121510733373595) (lf 3342667)) (node (lf 7969714099905612644488) (lf 139100905906333) (lf 7047274595) (lf 10604380190)) (node (lf 87971601793166) (lf 99740291233316286277107722) (lf 2007157) (lf 133051511095326))) (node (node (node (lf 92919001391241) (lf 16643981379) (lf 92919001391241) (lf 92919001391241)) (lf 6862972516324592599178) (lf 14564368595) (lf 3490077)) (node (lf 3422740499) (lf 100617260679318) (lf 123709890978005) (lf 3375457)) (node (lf 50029859659787) (lf 11953940565911115726914) (lf 8121032777) (lf 85772107743256)) (node (lf 123705863954589) (lf 6241755211) (lf 991347) (lf 15033720928))) (node (node (node (lf 11476885643) (lf 126458467762266) (lf 11476885643) (lf 11476885643)) (lf 11745411214) (lf 118761350283414) (lf 3244331)) (node (lf 17044108140563) (lf 1116994424628740264) (lf 9298167940976811344028) (lf 3506539)) (node (lf 981886983818403978) (lf 13490512007) (lf 129207851638955) (lf 138548666662936)) (node (lf 1400995) (lf 43435743043599) (lf 16712114393) (lf 13825851470))) (node (node (node (lf 96216999387275) (lf 16242221170) (lf 96216999387275) (lf 96216999387275)) (lf 1482805) (lf 14564270233) (lf 3408193)) (node (lf 819742003801809030) (lf 102816283967642) (lf 1013430876934635680) (lf 3211639)) (node (lf 8117288054694580748428) (lf 13490512009) (lf 893009) (lf 133051376877596)) (node (lf 1324087979878400006) (lf 5436465225) (lf 16980484317) (lf 12214640694)))) (node (node (node (node (lf 13355786375) (lf 13826023502) (lf 13355786375) (lf 13355786375)) (lf 1342104577679573002) (lf 14698586323) (lf 3547567)) (node (lf 114908697059469) (lf 3825655847) (lf 120960977551514) (lf 3490127)) (node (lf 1269787) (lf 499745) (lf 128108608643271) (lf 12483428410)) (node (lf 18144022470681) (lf 129207314784459) (lf 68727597867061) (lf 1425571))) (node (node (node (lf 1138699) (lf 119860592590926) (lf 1138699) (lf 1138699)) (lf 12684992683) (lf 14832836821) (lf 3440927)) (node (lf 5570453523) (lf 8120639543) (lf 139103053766869) (lf 3490145)) (node (lf 87421711769739) (lf 1679561) (lf 128108608430249) (lf 100065759117336)) (node (lf 88521223381137) (lf 14027432139) (lf 942135) (lf 15704342563))) (node (node (node (lf 86321394720907) (lf 138553095848026) (lf 86321394720907) (lf 86321394720907)) (lf 32439284424723) (lf 53332287332377) (lf 3309875)) (node (lf 30238650327047) (lf 1414163272303001642) (lf 1843297) (lf 3375473)) (node (lf 85837127663781805736280084) (lf 15503777927) (lf 129207784521898) (lf 11678220316)) (node (lf 160535408967714) (lf 1504245711217672206) (lf 16712016057) (lf 1876142))) (node (node (node (lf 113809185431687) (lf 16913309820) (lf 113809185431687) (lf 113809185431687)) (lf 3825639445) (lf 123709622395033) (lf 3547567)) (node (lf 48932092846101) (lf 8389107771) (lf 8634112179769926238370) (lf 3449251)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 7852679251) (lf 11678236702)) (node (lf 100616656707719) (lf 123709085573325) (lf 139104664395965) (lf 133053121708086))))) (node (node (node (node (node (lf 1335431) (lf 113262180548666) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 123709085556881) (lf 16913465568)) (node (node (lf 113810124955787) (lf 133056611369066) (lf 113810124955787) (lf 113810124955787)) (lf 12685058227) (lf 50033349713947) (lf 3342661)) (node (lf 101715094462613) (lf 11658900734477227950108) (lf 893029) (lf 3416479)) (node (lf 1288047087694594062) (lf 50033081294923) (lf 134706483716307) (lf 113260301500446))) (node (node (node (lf 13355901063) (lf 1876163) (lf 13355901063) (lf 13355901063)) (lf 102815948431499) (lf 1744981) (lf 3424531)) (node (lf 936828446616682632) (lf 101717107957911) (lf 68725987057755) (lf 3211609)) (node (lf 32437539397651) (lf 680003) (lf 127558852821158) (lf 15033565280)) (node (lf 6509830175) (lf 129207314768011) (lf 136905641320629) (lf 1335363))) (node (node (node (lf 9597722763) (lf 128656685744206) (lf 9597722763) (lf 9597722763)) (lf 15906218125) (lf 9003002018649834406036) (lf 3195173)) (node (lf 10182981059645284720658) (lf 136901614297269) (lf 123709890928797) (lf 3342691)) (node (lf 120409073885339) (lf 1026937276964864194) (lf 58830516477995) (lf 119856968712216)) (node (lf 1008894837821472912) (lf 15906513101) (lf 8121131097) (lf 16644333688))) (node (node (node (lf 112710479126669) (lf 133055940280416) (lf 112710479126669) (lf 112710479126669)) (lf 102816619602099) (lf 15101272277) (lf 3359035)) (node (lf 100615582834823) (lf 103916399648923) (lf 1585320401323032608) (lf 3506545)) (node (lf 103914386186381) (lf 4899528713) (lf 13429788191944845590604) (lf 113260167282716)) (node (lf 1482921) (lf 114363102478478) (lf 1711436585663037532) (lf 16912859260)))) (node (node (node (node (lf 106663500660870) (lf 15369453626) (lf 106663500660870) (lf 106663500660870)) (lf 8486322024707295297670) (lf 1008921229322190992) (lf 3227907)) (node (node (lf 113811198697607) (lf 138554706460786) (lf 113811198697607) (lf 113811198697607)) (lf 12416622741) (lf 1558295504352788506) (lf 3162443)) (node (lf 119309428007061) (lf 139100906021037) (lf 1941733) (lf 3383707)) (node (lf 720663361889681550) (lf 50033081278475) (lf 134156727894194) (lf 15369224222))) (node (node (node (lf 92918464454791) (lf 15705071722) (lf 92918464454791) (lf 92918464454791)) (lf 129205167055019) (lf 7852466261) (lf 3424537)) (node (lf 1543675923) (lf 101167352135830) (lf 68725987057749) (lf 3490139)) (node (lf 32437673615379) (lf 1728707) (lf 1908841) (lf 16241524850)) (node (lf 6509830169) (lf 8634058123378647646346) (lf 9150688575524852891828) (lf 14630469667))) (node (node (node (lf 10403045515) (lf 123159932829786) (lf 10403045515) (lf 10403045515)) (lf 11745444006) (lf 14161600663) (lf 3326245)) (node (lf 116560313385109) (lf 136901614280857) (lf 139103053652125) (lf 3359083)) (node (lf 120409073868939) (lf 12027736542807803314182) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 417827) (lf 15906480269) (lf 66528306077785) (lf 12483674170))) (node (node (node (lf 43432789794823) (lf 15436914790) (lf 43432789794823) (lf 43432789794823)) (lf 837769598330101922) (lf 16711950553) (lf 3326269)) (node (lf 10671546503) (lf 103366643826842) (lf 15101304993) (lf 3309941)) (node (lf 121506572181645) (lf 14027399367) (lf 1135037413930598604) (lf 15369207836)) (node (lf 1876149) (lf 53331750412365) (lf 16980549869) (lf 113261912113206)))) (node (node (node (node (lf 79187223900077411688054791) (lf 136351925076026) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637881001) (lf 63228026200147) (lf 3350935)) (node (lf 7600842263877932630150) (lf 9002857885867424759956) (lf 120410684874907) (lf 3359055)) (node (lf 7969822190145161576596) (lf 1135011022429913260) (lf 7047274567) (lf 1335440)) (node (lf 87971601760398) (lf 120410416455883) (lf 68727597867123) (lf 136350046027806))) (node (node (node (lf 110511187435657) (lf 16644595832) (lf 110511187435657) (lf 110511187435657)) (lf 8633859947400709554314) (lf 14832804051) (lf 3522845)) (node (lf 5570224147) (lf 1515577) (lf 123709890977997) (lf 3408225)) (node (lf 50031738740763) (lf 1646787) (lf 13282196222757368004680) (lf 86871619387416)) (node (lf 88521357598865) (lf 6241787981) (lf 991335) (lf 1876131))) (node (node (node (lf 13624369291) (lf 128657491050586) (lf 13624369291) (lf 13624369291)) (lf 96218677297294) (lf 14497136790) (lf 3309867)) (node (lf 17044108140551) (lf 1116994424494424216) (lf 9298167940976811278492) (lf 3539307)) (node (lf 981886983952621706) (lf 15503843527) (lf 129758144512202) (lf 86871887822876)) (node (lf 1466531) (lf 1504246261309063238) (lf 16712114361) (lf 14631157850))) (node (node (node (lf 113809185431691) (lf 16643981413) (lf 113809185431691) (lf 113809185431691)) (lf 3825639475) (lf 16711884953) (lf 3473729)) (node (lf 1253401) (lf 1548349) (lf 1859683) (lf 3252619)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 202317388120144) (lf 136349911810076)) (node (lf 100617059377319) (lf 6510223439) (lf 16980484285) (lf 15369420854)))) (node (node (node (node (lf 10134610055) (lf 14630469699) (lf 10134610055) (lf 10134610055)) (lf 1342130965958639626) (lf 16309199059) (lf 3383707)) (node (lf 114908697059465) (lf 3825655831) (lf 120410617757850) (lf 3539279)) (node (lf 17044376608787) (lf 175925887434784) (lf 128108608643239) (lf 1179715)) (node (lf 2214846493) (lf 120410282221707) (lf 112434528969722038816768052) (lf 12214255651))) (node (node (node (lf 1006739467) (lf 123159127523406) (lf 1006739467) (lf 1006739467)) (lf 11611234445) (lf 16443449557) (lf 3473695)) (node (lf 82814444134824463330082835) (lf 3825639449) (lf 121510733455517) (lf 3514795)) (node (lf 102815008792731) (lf 1745097) (lf 136904835670185) (lf 102264782405656)) (node (lf 123705863938201) (lf 14832738507) (lf 843831) (lf 15704809578))) (node (node (node (lf 95117487743115) (lf 15033213024) (lf 95117487743115) (lf 95117487743115)) (lf 63225878470707) (lf 66526963769417) (lf 3473717)) (node (lf 10256632912558071889926) (lf 1414163272303001626) (lf 53332555800657) (lf 3408241)) (node (lf 85837127663781805736280076) (lf 8486430125394151096454) (lf 1941613) (lf 100066027552796)) (node (lf 1384611) (lf 114912858267791) (lf 16711884985) (lf 15436464230))) (node (node (node (lf 96217938927759) (lf 128658296356966) (lf 96217938927759) (lf 96217938927759)) (lf 7852204085) (lf 136903761928345) (lf 3178821)) (node (lf 84628054144109948558278664) (lf 68723570860085) (lf 8929260084949279064226) (lf 3187075)) (node (lf 1302559) (lf 14564270217) (lf 7852679219) (lf 100066161770526)) (node (lf 127005875314855) (lf 114912858316945) (lf 1139544861982818492) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159a449c42308a1 0xfdc1eb48958a0e 0x2266434884b112f 0x226e3ef80830e55) (w 0xf9a44ec377068d 0x1ffa44fc3eb06de 0x1c3c36448a18b7e 0x228e38786388d93)) (q (w 0x229e0c288a58ce6 0x1d32454c3ff0e31 0x1c3c33948ab88c6 0x22be09b8184915b) (w 0x216c3cb8817034e 0x22ce1ff83e69163 0x16dc43448b58106 0x187433d48b790c6))) (q (q (w 0x220c45588628cf7 0x1bee37e86fa9157 0x149245cc1371015 0x11d41a348bb89f6) (w 0x23c03e8718917b 0x23060d384e8917f 0x230e42a81371021 0x624462c8a30d69)) (q (w 0x22862db88a0918f 0x228444185b90ff1 0x232638786669143 0x1f92465c6011141) (w 0x233e3ef88cd8b6e 0x218a468c5b70fbd 0xe8424c48d38b6e 0x235e15b82ae91ab)))) (q (q (q (w 0x1fea46cc2150a85 0x108c24c48db8b72 0x237e00f83e891bb 0xfa4470c3bd1139) (w 0x239638786dc91c7 0x239e1ff8403068d 0x23a639885b70e55 0x1b62321c61d0c85)) (q (w 0xcd42b386830dee 0x23ae11782568acf 0xbb2476c2010565 0x8bc3c048ef84da) (w 0x16dc40b48f18efa 0x3a422b48f39022 0x23de09b818691eb 0x238c1f548f9834e))) (q (q (w 0x14ac10b82ac91c7 0x69c39348fb83fe 0x23fe102852a91fb 0xfa2480c1d7001d) (w 0x6ec0cb4903880a 0x216427d8854920b 0x1962483c5b50b6e 0x77413186450dfe)) (q (w 0x242607881988cb3 0x107c229843f0b19 0x243614885b29217 0x243e2ce82ff0bd1) (w 0x24461b7837708ad 0x244e12980530ab5 0x19ca48ac28504dd 0x246616e89179192))))) (q (q (q (q (w 0x246e0d382fd063e 0x1ada48ec2030a4d 0xbba48fc7050e0e 0x3940cb49218622) (w 0x249607281929247 0x21400749278efa 0x1f343f687a11253 0x20ec49487e69257)) (q (w 0x187c38149298f96 0x24be35f86bc925b 0x24ce27389318cf2 0x1a7234dc6e50d35) (w 0x2314273469d8d7e 0x1c143838674926b 0x24e60a2800e926f 0x1ad449dc70f0d51))) (q (q (w 0x24fe30d866a927b 0x18ec334c7070cd1 0x24fe49f86ae9283 0x20143d289391011) (w 0x20843d8800e9287 0x250c0a381430f63 0x251649d87029287 0x251e3e5883b001d)) (q (w 0x1ed63da8825001d 0x1e9640287a5001d 0x77431486db0c95 0x185c34340c7818e) (w 0xf8a4a4c64f066a 0xe5c24e494b86ae 0x22f623588bc929b 0xd1a4a7c203049d)))) (q (q (q (w 0x340a8495187fa 0x1ede3db800e92a7 0x12624aac14b001d 0x19824abc32d065e) (w 0x96416f46618e1e 0x212c2dc87ee92b3 0x1fb43d0800e92b7 0x257611182528f43)) (q (w 0xd1a4afc2030569 0x1c1c38249618982 0x186e30d864092c7 0x77433287010c8d) (w 0x199633f83348c83 0x1f2e43e87cb03e1 0x25963bf85b90f2d 0x185e0ee86170c9d))) (q (q (w 0x163a327c0850329 0x25a628589678a22 0x25ae177805505d9 0x6544b6c05105e9) (w 0x2143ea496f8292 0x75c15a4971810e 0x5243d8497383a6 0x8bc1274975829a)) (q (w 0x25e6042819892ef 0x25ee195832f08b1 0x6624bec22f0ab5 0x16e4434497f8122) (w 0x168c2c749818fe6 0x24b649686969307 0x9524c2c4fb0ab1 0x1c3c34b49878406)))))) (q (q (q (q (q (w 0xf6c4c5c6b51313 0x263e38386aa931b 0x3424c8c69b0c7d 0x110e149844302e2) (w 0x14aa4c9c3a30931 0x80c12b49958406 0xbf417d8778932f 0x204417d87709333)) (q (w 0x1dd417d88149337 0x1d7418287e6933b 0xcac198852c933f 0x21dc32082c29343) (w 0x1e743e9800e8587 0x25ec4b9800e8c83 0x20743d6800e92e7 0x268e14480d08f5b))) (q (q (w 0x269628585110b19 0x2244d3c22d04a5 0x82e0e9820a9353 0x20443c881230ee1) (w 0x186630c86e29357 0x3402b855b0a01 0x21ac256884e8dc7 0x9142ad49ad8ed6)) (q (w 0xd0c20949af847a 0x1c3c36749b1867e 0x26d61ad83e89367 0x26de02580510145) (w 0x3944dcc1b10325 0x26f645686ce9377 0xb560f281eb05a9 0x17b24dfc0830e29)))) (q (q (q (w 0x24dc18f49c18ac2 0x27164d987029387 0x3a4e3c2170705 0xa3417749c981de) (w 0x88412949cb850a 0xc7c48b82de939b 0x274637f8608939f 0x274e0ee80030c8a)) (q (w 0x5344ba80790e49 0x182c304800292eb 0x187c367854a8c13 0x1b3e367854c8c17) (w 0x1b3a4eac9630dbd 0x9c1f446cf8c3e 0x276621b84da93af 0x276e15d82bd0ea5))) (q (q (w 0x126a4eec2bd0f99 0x15842f349df829a 0x278e2b0854893c3 0x13fa30ec61d0cd9) (w 0x1c0a27fc1d90a16 0x15c2ae466d9192 0x157c2f449e580aa 0x27a61d083ea93cf)) (q (w 0x27ae02880530ab9 0x95a472c8e50d2d 0x8bc12949ed8432 0x258625e896093df) (w 0x77435086ff0c89 0x27ce37286d293e3 0x95a4fac23d04a5 0x97c16f49f780aa))))) (q (q (q (q (w 0x1b4638386d084bf 0x27e6196832f093d 0x1a8633f86ff0d41 0x27ee04880810e31) (w 0xd1a347c6ff0d1d 0x1164229835108ce 0x27fe1a8845693fb 0x108c24f4a0188da)) (q (w 0x28161ab83ea9407 0xd1a503c351068d 0x1540ca4a09896e 0xa422c4a0b84a6) (w 0x10f41a34a0d804a 0xf144888453141f 0x284e04883e69423 0xd1a50ac05504a5))) (q (q (w 0x116250bc46708da 0x13cc0c94a1986b2 0x28760f282d69437 0x282250fc437068d) (w 0xe9c24f4a21896a 0x254620089509447 0x82a512c09107d5 0x1ce40074a278422)) (q (w 0x1c0c2f647398e86 0x274433f461f8c3e 0x274a33fc3350006 0x16ca4e8c25b04ba) (w 0x3a2fec5fd052a 0x1cc0ca41df83be 0x28ae13682b49453 0x772516c26d05e9)))) (q (q (q (w 0x6ec0ca49499292 0x142c27e4a2f80e6 0x13541a184d689fb 0x135e35f86e689ab) (w 0x1c62518c42308a5 0x22f447a4a338376 0x28d6220858c91eb 0x1c6251bc4210936)) (q (w 0xdc42294a39945e 0x3cc0074a3b88b2 0x28fe1298718947b 0x29060c288c509c9) (w 0x280c24c811d0942 0xefc24d4a438846 0x9b42c94a45893e 0x292629184fe948f))) (q (q (w 0x19fa525c7070c75 0x1632526c387071e 0x25041704a4f89f6 0x126402b83ac94a3) (w 0xc1418f4a538936 0x187e30f86a894ab 0x262c2714a578912 0x1aaa52cc3f707b2)) (q (w 0x123445786ab9496 0x11e41a34a4b826e 0x494246447988fa 0x1b94356447d871a) (w 0x153c24486d38da6 0x88c0f846e5871a 0x296e10281fb001e 0x2976145829505d9))))))) (q (q (q (q (q (q (w 0x61252fc8c509d1 0x18044344a618246 0x10741d54a6390d6 0xea532c32d068e) (w 0x299e05680a90032 0x1232534c35708b1 0x180c18c4a6b894e 0x15c02783e694db)) (q (w 0x29c649e84e494df 0x9b43e74a738916 0x29de0db819694eb 0x135c35e4a798102) (w 0x22ce1cb88b289af 0x163a53dc64d03b9 0xafc2324a7d84da 0x1c143838675063e))) (q (q (w 0x1a9c0ee83030bda 0x1a0435987010c9a 0x15da326c3350d0a 0x65253fc53307f6) (w 0x69c3be8081027e 0x5040ca4a818336 0x2a1621187d69507 0x63a543c5a50a85)) (q (w 0xf5a0c7c073036e 0x2a2e2748a899316 0x1f7c546c5bf0f99 0x2a4652f8184951f) (w 0x1d72549c3f70aed 0x6940d5877d027a 0x2a5e02e805a952b 0x13a254cc2331459)))) (q (q (q (w 0xfdc2744a9b87e6 0x2a7e0398718953b 0x1392550c1a50e75 0x16e43e64aa38d6e) (w 0x2a9e16482b2954b 0x69c3be4aa983fa 0x2ab605387189557 0xcd2557c3f709cd)) (q (w 0xa429346878d0e 0x79454385251563 0x13ec2c685a90ae6 0x7942a04ab38686) (w 0xa9c2f186010ae6 0x1694234859108a6 0x3ac39d4ab58686 0x1f7455a88ce956f))) (q (q (w 0x79c2a085e2919f 0x28a55ac26f122a 0x21c1f54ab98212 0x1ad41f684e69577) (w 0x233c5474abd87ce 0x2afe03b8718919f 0x8cc4804ac1801e 0x2b1633685ec9587)) (q (w 0x53c3e7830105be 0x1d7408e8259001e 0x24e63ce87d31272 0x3a462c8c50309) (w 0x2b1e228835f074a 0x652331c67d0cc5 0x9c2294ac980a6 0xb342f14acb88a2))))) (q (q (q (q (w 0x8c1f14acd8e76 0x7c1f54acf87ce 0xb7a568ca1906b2 0x135c2714ad38602) (w 0xbac11a4ad58aee 0x2b6617687ce95af 0x82256dc8e50aed 0x13ec54385270556)) (q (w 0x2a1c0f28572950f 0x1f74559834308a6 0x16a42c9843f0f3a 0x233e46784fb0b1a) (w 0x2a1e565835f08a1 0x1ac0cd80a90e31 0x2b76040877c9567 0x1e741f38acf1581))) (q (q (w 0x4dc5484ac18fa6 0x3c439d877d034a 0x116422d847701a6 0xaca56fc7cf08a2) (w 0xd7c570c029004e 0xfdc3e982cb15be 0x2b043ef88cd0faa 0x2a3c134826d03e2)) (q (w 0x2b2571c7dd0f3a 0xb2c15687190426 0x14c43f285a703e2 0xfdc27385770336) (w 0x1b7c5468ac10faa 0x179c38287070d6e 0x1e7457185910b2a 0x15b41e383c10abe)))) (q (q (q (w 0x1f9c25387df079e 0x1f4c46783470ad2 0x2b0c11a45318fba 0x941054ae380a2) (w 0x2332572c2ad055e 0x1f64573c7df0c0a 0x15456b45318a62 0x14c424c87d695af)) (q (w 0x233c1a383cb0782 0x9ba298c7dd0fa6 0x149c01481ff1586 0x7c42d9853b0a4a) (w 0x16342c9855d0516 0x15a42b6853109f6 0x1e7446783470782 0xb72298c7d30fba))) (q (q (w 0x864467c2fd158a 0x162c136855d0f9e 0x2b16298855f04b2 0x122c574c93d09cd) (w 0x139a575c137034e 0x1c1c35b80f11556 0x175c2f382af0e0a 0x2b62576c4a70b2a)) (q (w 0x2b3256cc2f705fa 0x15dc22d81af0a5e 0x1adc36f84e309ce 0x2b642f687050e0e) (w 0x2b14576858f0aa2 0x2a3c56087d507ee 0x15a41e387e7094e 0x107c1a346df8abe)))))) (q (q (q (q (q (w 0x1f4c3ee86df0e0b 0xbc43e746df8a62 0x1f7c36f88cc951f 0xf0438246df8fb2) (w 0x1b7c29887dd0fa6 0x1b7e3028531150a 0x2332382c1c30e75 0x245236fc7df0dbe)) (q (w 0x16542c785e3054a 0x1c2c00785e70466 0x149c35f835d0892 0x138c29786bd0a4a) (w 0x129c3ea83f715aa 0xf1c2ae87e71296 0xd1c3eb83c10ad2 0x1f743ce841f0846))) (q (q (w 0x13ec298855f0fa6 0x1445564ac18dbe 0x149c1ae8213001e 0x169c2e981f10a4a) (w 0xdac217864c955b 0x1b9c38585770bce 0x193627386bd0d7e 0x3940cb807915c5)) (q (w 0x6bc3be873b0e32 0x163c326819b034e 0x252c3ea83f7155a 0xf1c2b683cf0aba) (w 0x107c1a383b30782 0x1f6c3ce879b0fa2 0x14c42af87d30fba 0x129c2e186df09f6)))) (q (q (q (w 0x19362118530879f 0xf3c556c6010fcd 0xf3e32687d71582 0xf3e1e786050fb1) (w 0x14ec326c1ff0a4d 0x169c134858e9583 0x157456b849c958b 0xd1c1e083cb0ada)) (q (w 0xcd2566c4fb0842 0x17142f346838d06 0x15dc4ea85e695af 0x2b8e2e585c713ab) (w 0x1f741a385690c0d 0x2bb626e83cf0fa6 0x2bb2577c35b0a59 0x14b2576c531083e))) (q (q (w 0x15da46cc52511b2 0x17242f44af18a5e 0x1c3c3398703063e 0xbf409b82e10cce) (w 0x66c3e781990efa 0x864028823300aa 0xf1c2ae87e709ea 0x3c1e085690796)) (q (w 0x1124227835d068e 0x1f4c3ee879d083e 0x1f6427d85310abe 0x1f7427d88d915da) (w 0x2bb61e786df0fca 0x79c00785431561 0x157424e85b300aa 0xf042b483cb0b1e))))) (q (q (q (q (w 0x1f5c2108347159a 0x1e741e788d915da 0x13ec29887d30fba 0x2a443be43cf8dbe) (w 0x34c078811d152a 0x3c56f84591532 0x1cec22d879d06be 0x1f343e98a8708ee)) (q (w 0xb72298c7df0b7e 0x2f4245456985fa 0x17ac17f82db0cb2 0x15a412c85910b2a) (w 0x1c3c335870b0d52 0x138c35e86b50d7e 0x15e43ed879b094e 0xfb430087e70b7e))) (q (q (w 0x8cc02887cf07ce 0x3c1cc855b0432 0x2b443ef87d30f3a 0x1ad427342db8732) (w 0x1f9c38784a70dbf 0xfb445786010c72 0x1cec3e783e7034a 0x3ac11980510efa)) (q (w 0x1f4c3ce8a3d01e2 0x18e606983990ab6 0x2a3254acaa10ef9 0xb6c22d84530c72) (w 0xac216dc7df079e 0x156a31cc5910bb2 0x225c550c219070a 0x1c3c33586970ad2)))) (q (q (q (w 0x138c35e86b50d7e 0x96455683f7094e 0xd2451587cf0c72 0x14c450680f308b2) (w 0x1f7c1e785bf0f9a 0x2a1c22d87d507ee 0x1f4c1a382db0fa6 0x29bc00742db8fba)) (q (w 0x14c63e9879d15a2 0x11643be80d31485 0x116c3ce835f12aa 0x29522b4c7d3150e) (w 0x283407982b3056e 0x1f7c2df87cd0ad2 0x2a1c23b873b0356 0x1af435f86790fa6))) (q (q (w 0x2a1c1fb845b09c6 0x1d743f385310faa 0x128426183c512c2 0x1f5c522839d0932) (w 0x1f743e9834705b6 0x14451e8a8c85b7 0x25441cc83e70ab6 0x1f642378453150e)) (q (w 0x1f7c1e7879d05b6 0xb6e3ee87d3068e 0x292298c2fd05c1 0x12dc24c4569805a) (w 0x8542a04639873a 0x1af60e087188d2f 0x16424aac4070e31 0xaca51ec5a704d2)))))))) (q (q (q (q (q (q (q (w 0x4dc2464ab18d2e 0x11640758480959b 0x1a1419a4adf88a2 0x2bb627b858c8d0b) (w 0x16342c9828b0b65 0xb040d4831e95e7 0x1f7c16d88cc95eb 0x65c03c800e85b7)) (q (w 0x1d7438c813d1392 0x69c0d689270efa 0x249e3e9879d0336 0x13a2350c6a10669) (w 0x1c3c36f498d931a 0x1f9c33384a7034a 0x181430082e30fb2 0xfb43be873b026e))) (q (q (w 0x2ad41f380f101d6 0x8cc02882190f9e 0x2a1c563800f0ab6 0x1e7423484531596) (w 0x199e12c87d30fba 0x199a357c6bf0d5d 0xb6c2d28591079e 0x1b7e0a7849e8ccf)) (q (w 0x3c2ad8055093d 0x1f5c2348acb158e 0xf3c3e9879d0cce 0x22b435442db85b6) (w 0x1aa652a875c8ccf 0x2a1a223c0cd088d 0x1641d5470f88ce 0x2ada456c5590aae)))) (q (q (q (w 0x23324e4c9dd0582 0x3a16dc7df05b6 0x23363e9879d1596 0x3a4eec35708a1) (w 0x1f743ce88d906ba 0x28340074ab58fa6 0x1f4c55a85d30a4e 0x17aa3cec79d0b1a)) (q (w 0x1643ce4ab58cda 0xb6c4c284fb0aae 0xd241ed42db879e 0x13fe19884fe8f3b) (w 0x13f2524c32b1491 0x75c13944fd83b2 0x8260e9820884e7 0x16ba107c1d3041d))) (q (q (w 0x14442d845af8a22 0x14060ec85008b63 0x1092138c1d704e1 0x75411a4425865e) (w 0x8e60ea8238846b 0xeaa11bc1d5046d 0x74c10643ab865a 0xd7e195835e841b)) (q (w 0x2432137c1d704dd 0x14442d9490d8a22 0x8ee0ea823a8b67 0xeb21d7c32d075d) (w 0xcb41d443ad865a 0xec619683b08753 0x1502470c32d11c1 0x14342a145418a1a))))) (q (q (q (q (w 0x15ce28785728a87 0x15c22b7c50f0add 0x75c48a45718a1e 0x17f622085fc83af) (w 0x168210fc1cd043d 0xc8c1a745a18a12 0xe561928394869f 0x14da1c9c3250725)) (q (w 0x14242cf45378a0a 0x9960e782648b3f 0x7d2131c1cf04c5 0xc9c20d41cb8396) (w 0x8760e6821c83eb 0x2aa220dc1d109f1 0x73c32c44f981ce 0xb0e3e282c28cb3))) (q (q (w 0x296a48ac97b1421 0x7643714a1183aa 0x27f64bd89fc8dc7 0xa526c3251499) (w 0x185400146138c26 0x183630680028c2b 0xa307c60f0005 0x188400b40038c22)) (q (w 0x2fe31380be802f 0x772308c64503b9 0x19240ee46218c8e 0x77632581dc8c4f) (w 0xcd2141c65f0505 0x1bd42e043358d02 0x191e37c85c08c8b 0x18ca2e0c6f30b81)))) (q (q (q (w 0x1bf431746338e0e 0x5e37e80168c5f 0x18d205fc6fd017d 0x19f431846358d7e) (w 0x18de33e86368c63 0x188a324c6ff0d11 0x1bfc32946238dfe 0x170637f85c08c97)) (q (w 0x1a42329c7010d85 0x1c04306465f8e02 0x188638086208c1b 0x183a19ac7010669) (w 0x1bdc313460f8dee 0x19f637b86828c4f 0x772001c6db0005 0x1acc30941dd8db6))) (q (q (w 0x1a0635986848c27 0x1852337c6710cdd 0x74c00746158ce2 0x78e0f1800e83a7) (w 0x3a0ecc1d9001d 0x78400741d583aa 0x19c63d3800e83c3 0x3a341c77b001d)) (q (w 0x1f0c00746858f76 0x1a463ad800e8d13 0x3a359c7c7001d 0x1c5c00746bf8f7e) (w 0x1e00381f0801f 0x7c2005c00b03e1 0xca420d41f18f52 0x209c3db441b8a06)))))) (q (q (q (q (q (w 0x1b0e19884fc8a07 0x17f2280c50b0a01 0xcc40ec45fd8a22 0x19c6190867083b3) (w 0x1a0a0f8c82703e1 0x20ac34246838f0a 0x1a2641986888d0b 0x1aca348c7650d21)) (q (w 0x20bc35f46b3906e 0x3e390800e8d7f 0x236236dc0550dc5 0xeac0ea835b0c0a) (w 0x1b8e02c83470842 0x74a379c35d1201 0x79c2a185270052 0x2364379858f0b66))) (q (q (w 0x1b8c1a186030c0a 0x16416d87dd0fa6 0xf3c27d8557130a 0x4f432046e395ce) (w 0x1bde0968ad28deb 0x17a237cc2a703ad 0x240237ec2df0cda 0x1d7237fc00b000e)) (q (w 0x28cc3be47018d7a 0x1c5e17d831e8e0f 0xc62390c055046d 0x8f411b475b847a) (w 0x19723bdc2f505de 0x1e9e131865d8c26 0x164a3d4c4371469 0x61a3dbc58f0872)))) (q (q (q (w 0x4740ca47bb9322 0x1f0e0c3877c8f7f 0xf8c3e3c053075d 0x1aac2474a3587d2) (w 0x17b44e289e294b7 0x1f5c4cf84f7071a 0x128425a84c70f52 0x1aa2554c7e70ac2)) (q (w 0x13d438c81a30382 0x3ac1f6877d0e76 0x1a743e683d701e2 0x1b5c36a85b90cf6) (w 0x1f8430187e713c6 0x1aa630287e51392 0x1df409b82fd0df9 0x1f3452380f10f9e))) (q (q (w 0x163412c85950b72 0xd2435484f70f6e 0x1f5c1c6845108a6 0x158430287e514a6) (w 0x180c3ea8aa90fce 0x1f843e987dd068e 0xd1c20f84670dc6 0x2772354c7d30fba)) (q (w 0x2b9c354841f08ce 0x1aa63e987dd068e 0x4b42f689450919 0x2362554c301095a) (w 0x107c4ee4ab78692 0x2b4e160831e958f 0x2bb257bc4ad08f9 0x13dc2a44aed882a))))) (q (q (q (q (w 0x10543818af31366 0x13244cf8a570bda 0x17941a187dd0942 0x12b430f847c95f3) (w 0x1c1c2f2875d133e 0x255457c84f50d7a 0x1aa41c686050ac2 0x252a30fc6e30fc2)) (q (w 0x29a2383c3fd077e 0x122c4e48955882a 0x1c0c33d893b14aa 0x12b409285ed0e1a) (w 0x1f942f2875d133e 0x28cc0cd877d0d7a 0x18142b0870709ea 0x2b9c30f87d507fa))) (q (q (w 0x187e37187e10d52 0x1c1e0bc8293019d 0xbdc2f64a3382ea 0xb040d48a5495f3) (w 0x1c3433d84710e76 0x1f9425683050bda 0x252c3ea4afb8c0a 0x29f257ec385071a)) (q (w 0x17a427b87cd0b2a 0x26cc4b189e30b72 0x158418f86730cea 0x90411f83d095ff) (w 0xbb44b582370762 0x120c57f82f704da 0x1b43d342378fc2 0xb7c487801301aa)))) (q (q (q (w 0x23244b18185030e 0xc7c33986751146 0x8dc3e7813705fa 0x1f440d185b90f9a) (w 0xb042b085790f36 0xf4c3f08afd0fca 0x3bc0318640846f 0x13cc1a18a1b1466)) (q (w 0x123a11fc47109d6 0x13dc20a89e30da6 0xd7407788d908b2 0x8fc08e813d0c82) (w 0x13c457e86050fba 0x8fe37187e115ce 0x1b4e17b811d02f1 0x19ec321831f030e))) (q (q (w 0x1ac27b89e30dae 0xd5c1e183e911b2 0x68c11b87d51296 0xb0457e823f0efa) (w 0x2bec3ae84710e76 0x13c427984eb0fca 0x1aa457387dd0c0a 0x1b8c3f085610c3e)) (q (w 0x8fe03380a8846f 0x187e00580070c81 0x9643d3c4150b21 0x8dc30187e6921f) (w 0x286e0358186846f 0x96446b4a339146 0x2b9e368854891af 0x1f3a57dc0f30c81))))))) (q (q (q (q (q (q (w 0xc7c3ae82fd028e 0x5043be4aff94aa 0x2bfc0d481a30eba 0x3ac2294b018582) (w 0x1f34580873b08e2 0x152436b85b90cf6 0x1264579838509ee 0x1f9c2b08423148a)) (q (w 0x1f843ee87e50c06 0x1f5c25b83430dc6 0x8de30286a9046e 0x1f8a354c35d08b1) (w 0x2932371c2370b6a 0xd241eb4a4d8832 0x1b8e37187e49603 0xf5a581c9450915))) (q (q (w 0x15841c685e7125a 0x2c162da87e4925b 0x2b9c34c4b078fc6 0x15841c68a5695cf) (w 0x1b8e30286e29613 0xc040968b030bd5 0x2c2e34d83dc9607 0x23962bb88e507ad)) (q (w 0x1142586c1850ef9 0x9042b94b0f9602 0x155c589c55d1623 0x2c5e0698456962b) (w 0x74a58cc0730c81 0x14c3204b1b8042 0x2c7e03c8196963b 0x1902590c14d0939)))) (q (q (q (w 0x2b2c24c849b00ae 0x1902592c41d1647 0x2c9e24b8a6f159e 0x2c0a594c1b91245) (w 0x15944a44b03895a 0x2cb60a586409657 0x15da597c9630bd1 0x16ec3ef4b318ac2)) (q (w 0x15f455a86f69667 0x126255ac4ad0b0a 0xe8458a4b35870a 0x2cde20a8452962b) (w 0x2ce609284ad0915 0x7d259dc02308b1 0x1a34352834f0666 0x5402080bb0c2a))) (q (q (w 0x2cf644b8489091a 0x296435a89891276 0x1f7430f4b3f89c6 0x1a8635081f48c3f) (w 0x10545a0c38d0911 0x2d1600a834e9687 0x2d1e1fb83d9112e 0x114a5a4c92f09c5)) (q (w 0x133c1a34b4b81ca 0x249c2734b4d899a 0x2d4620a8488969f 0x10542ab83850911) (w 0x2d1a5a9c2db09f6 0xe342db85cb15b6 0x117c2af83cf0fc2 0x2d5633d869e95b7))))) (q (q (q (q (w 0x111e2d4841f088d 0x5434680bb0c29 0x12242468b57808a 0x153452c8b47112e) (w 0x2b543f08535071a 0x1e6c3e8855f079e 0x106c5734b5987ee 0x1a0434586c5168e)) (q (w 0x7fc5534ae7866a 0xf5c3458b44954f 0x137c5a3c33507b2 0x6bc18f4b5b88be) (w 0x249e493873a96bb 0x1d7439d81bd0e31 0x139c27484a908c6 0x10542284b5f8336))) (q (q (w 0x225c2448b618692 0x2d96212845096c7 0x4745b3c4150915 0x249e0d7892696d3) (w 0x13ec5b5c3530a49 0x2dbe19e88ac96db 0x2d4c5b8c38d0fc1 0x115c1a4835307ae)) (q (w 0x1f342bb80eb0abe 0x16dc2dc85cb0fbe 0x1aec4c4893b0c32 0xfdc5a7845b0d6a) (w 0x118c39d8b050fc6 0x2d141eb4b4f8fca 0x225c5ab8b4587b2 0x153452c8489091a)))) (q (q (q (w 0x14bc45d87e1071a 0x2d6456a836106a6 0xfdc3cd87d10abe 0x2dbc5a94b578fbe) (w 0x2d6624187d309f6 0x1f841c68b3d14b1 0x24ec4d98b5716b2 0x16dc35a87df1312)) (q (w 0x1e6c3e883f709c6 0x2c143f187e507a6 0x13ec5794b3d969e 0x7d41998b44969f) (w 0xc30686a30d16 0x13ec2ab46a38176 0xe141c687e116af 0x1f443ed87df16b6))) (q (q (w 0x4525b7c4a3094a 0xe040de861f0196 0x15ac45d87190a7a 0x26245ad838d0fc2) (w 0x2b6c2bb83530dba 0x1d7425387e70abe 0x1cec26f845b0952 0x117c19a868b08c6)) (q (w 0x128c25287d10fb6 0x1b4c2474adb8fbe 0x1c6420a831f00ce 0x1f743e9834708a6) (w 0x118c39d844709c2 0x1f8c25084a70fce 0x111e22d84a90eba 0x111c270c35308ad)))))) (q (q (q (q (q (w 0x2d7c2bb8895071a 0x19ec4c786bb0dba 0x1a7c34c869b1312 0x116c2538adb16de) (w 0x19f436c87e309be 0x12943e887db08be 0x1f3407587df0946 0x16dc2dc85cd0b96)) (q (w 0x2c143f284630e76 0x2db41e74447967a 0x1a2c5a2838d0fc2 0x15dc2978535066a) (w 0x1f7c3e887db0abe 0xcf455b889689bf 0x13ec2ab88ad070a 0x2d145b886d387a6))) (q (q (w 0x1f743e987df09be 0x1a2c1fb84830fca 0x137e3e887db066a 0x1b662d4841f0b19) (w 0x2bc244ac0eb08ad 0x1f844c488bb0dba 0x1f7c3f18ae7168a 0x1f6c19a868b07ee)) (q (w 0x16ac2c74ab78fa2 0x14f430f8adb84d2 0x1f8427d88bb0ad6 0xd841a98ab7071a) (w 0x14f62af87df0fc6 0x1b9c497892709d1 0xe3457385350aee 0x157c29e83cf0fc2)))) (q (q (q (w 0x2c143f187d10fb6 0x129c3f384a3094a 0x1f342db8447167a 0x14f61fb87e50b72) (w 0x1aec4c4861909bd 0xd8449384e90d6a 0x7fc15944df87ee 0xc7c30f82b71392)) (q (w 0x1b9e17b83150626 0x16a44e4c58715bd 0xd2446c86e70bfe 0x1b4c3f0838d1516) (w 0x1b0435a867b1312 0x14f426f892709d2 0x16e43ef87cd07ee 0x1f9c3ae84470b6e))) (q (q (w 0x129425384a30952 0x2c143f18b3d0942 0x1f943ee87d30906 0xed41eb444789ba) (w 0x1e432043b7876e 0x137e0ca849d00a6 0x14f624e81450c81 0xf6c1eb80430729)) (q (w 0x3bc0748a948087 0x3cc35446d38c82 0x126c02b86410dcf 0x1f343f184230932) (w 0x16dc2dc85b50fbe 0x111c3eb84a10fca 0x159e1dd8566952b 0xeee1dd83b50a91))))) (q (q (q (q (w 0x1b3255bc4231645 0x51426d4ae78c2e 0xd4c2284b239406 0x2d6e48f84e4967b) (w 0x24c42724b5f8bd6 0xcfc16d4931863e 0x15da5b6c7dd169e 0x2db43f0856115ae)) (q (w 0x1aec35b861912c6 0x2a542f283f709c6 0x1f8c21185b70fbe 0x111c3eb87e50b6a) (w 0x22ec1be845095af 0x2b7a5b7c2db06a6 0xcf41a183851602 0x2c061e98a530932))) (q (q (w 0x4743e780591459 0x6940c28a611486 0x3c439d877d0c82 0x114422c88bd01a6) (w 0x130426283530eba 0x26245b78b0112c2 0x138c36086b50c86 0x1b9c56b87e707ee)) (q (w 0x1f7c3e687e30846 0x1f4c2db85b90b6a 0x1f5c26e87e50fba 0x2c8a54aca95088e) (w 0xb6c1d3833d067e 0x5145014ad78846 0x1f8c0758a309603 0x1cec2dc85b50f9a)))) (q (q (q (w 0x1f5c54a845b08c6 0xf62223c7e5088e 0x15ca54ac06b070a 0x15741e78241067a) (w 0x149a591c4fb16ae 0x2a2a5b8c52d06e6 0xa542d94b7387ee 0x2d5c1df88ac96eb)) (q (w 0xd7422b4b7789f6 0xbc4143827096f3 0xd245b94b7b85ea 0x2dfe49a818496fb) (w 0x2e062d5826b0b1d 0x8cc5c1c14305e1 0x2e1e2048718970b 0x126c2c8811d12b1))) (q (q (w 0x16742cd8b2a9713 0x2d422cdc5ed0bd6 0x2d465918b6d070a 0x1c143ae899f15e9) (w 0x2e1c11b47058e32 0x2db6114857295eb 0x155a35ec6bd0e09 0x15da382c55d16da)) (q (w 0x2d921f8c3f10aca 0x1c022b2c33f06a6 0x1054078877d1672 0x1f341a9845108ae) (w 0x24ec2db85b90fbe 0x2bd427a86bd0ce6 0x1f9c3f28ab70fae 0x1f64583823708da))))))))) (q (q (q (q (q (q (q (q (w 0xd4c4684701888e 0x8dc23687e51126 0x292c54c87ce95eb 0x2db6591838500ae) (w 0xbdc5c3c26d12d5 0x15845258a570f9e 0x68c5b687e1071a 0x3cc39d877d0c82)) (q (w 0x105406980eb01e2 0x1f341a9845108ae 0x1f5c2db85b90fbe 0x11b43f387e515ea) (w 0x111c3ec8b07046e 0x2cda380c7010942 0xe1424e4af581a6 0x2db613682ac960f))) (q (q (w 0x111c3ec86030e01 0x1c0657a848a888f 0x274a57ac6170de1 0x274e06a80d700da) (w 0xd1a5c5c2b7063d 0x2c625c6c4c3097e 0x5040ca8193003e 0x1df40d6875d0e32)) (q (w 0xf2c5884b8f8336 0x87a588c5570aba 0x2de25c8c6270caa 0xe9c3208b9381de) (w 0x116c3ae8141093a 0x2e5627384e90966 0x2a5624e8a951211 0x81c5cbc5db0a55)))) (q (q (q (w 0x2a54596835d16f2 0x26242de87cd01e2 0x111c3be8b950d6a 0x2e560778456952b) (w 0x1f8c1fb8a951665 0x2c6254ac9270fce 0x2e3429581c9040e 0x115c23985db08ee)) (q (w 0x242403583db0692 0x3c43ee87d30326 0x124c3738b2c9633 0x1f7c3e68b190927) (w 0x1ad44c485bb0b7a 0x1df43f183f709ce 0x1f6454a84a1088e 0x65454f86d2952b))) (q (q (w 0x2a7e0cd877d0326 0x2a563ec8b8f1529 0x199258cc601088d 0x115a347c0430d1e) (w 0x2c6454a4b8f86aa 0x6cc38c4a958fae 0x267c2f64b998326 0x139c35b89631737)) (q (w 0x137a5cec75d0966 0x17b226fc1410366 0x12cc18084e7123e 0x14940148208973f) (w 0xa141394ba18a4e 0x81c5d1c2b50566 0x116c2744ba581da 0x190434d8b790d76))))) (q (q (q (q (w 0xe14035805307b2 0x2cb25d3c49d0332 0x2e9c596c14d174a 0x1f8c2de87cd01e2) (w 0x1f8c1fb8b330fae 0x3c45968192974b 0x1df43f185bd0f9a 0x1f8c5d28b330336)) (q (w 0x2cb63eb877d0fb2 0xd845cf8b8d0eb9 0x19541c88537043a 0x189c4f1854b0d9a) (w 0x179c2cc857b0c2e 0x1f743e985610aee 0x1ad44d9879b0fb6 0x1adc4b186bb0c32))) (q (q (w 0x2a7a1c8c4a109ce 0x16f43e683910926 0x111c2e1851307ee 0x2ccc3f387e10efa) (w 0xd4c23984568927 0x16f43e680f10c4f 0x124c4b08b33088e 0x1f743e98a95165a)) (q (w 0x1f5c3be87d90fc6 0x115c035879c8927 0x10d447046558332 0x11cc23483468f3b) (w 0x15b402a823491c3 0x2daa54ac5570aba 0x3cc5bc4a9f8a72 0x157402a8640965b)))) (q (q (q (w 0x2a7c1a3839d093a 0x19025b5c7dd0fa6 0x157c5cf4ba5874e 0x19040a786db0f9e) (w 0x2e9424e853d0eba 0x16f43e68b2d16d6 0x1f5c3f187dd164a 0x1b6e3ec83f7088e)) (q (w 0x6140c382bf13a5 0x19ec321811d15fe 0xe7439d86c1093a 0x116c47084771182) (w 0x1f4c1fb81a70db6 0x1e6c3e887db0fba 0x1f9c3eb84930fb2 0x11ec1a346db888e))) (q (q (w 0x1b6c599447b88fe 0xf1444e447f8fc6 0x124458746db887a 0x24e45474491870a) (w 0x17b44d78ad905fa 0x157c1e585510ae6 0x154658884a10fce 0xbf416e857f0bd5)) (q (w 0x86432082330f9e 0x2cb424885510ab6 0x26244b185bd0f9a 0x1b0435a86b70c3a) (w 0x1f9c3f181a709ce 0x2622a8c3f70942 0x2a405680510032 0x130c2ad81c50e32)))))) (q (q (q (q (q (w 0x11dc1ce83cb079a 0x1f4c2a886db11c2 0x5fc22383d30fba 0x11fc3f18b330fb2) (w 0x6658c87d70926 0x190204cc2fd063d 0x2e740e2c53d073e 0x2c9454f8347034e)) (q (w 0x15842de87cd165a 0x1f8c3ee87d307ee 0x2a2a23fc4470fce 0x116c1a48449166a) (w 0x1d742598b9a8aa3 0x15442948207038a 0x1f342bb88e10a5e 0x1adc2de861912c6))) (q (q (w 0x1f743e984e90d76 0xfdc22d84470fce 0x1f8c23f8561034e 0x1f9c3f087d30a02) (w 0x1f643eb87e31666 0x11fe58c80190926 0x144c1fb81a70721 0x1f843f184470b86)) (q (w 0x18043f18b330fce 0x1f5c223801908fe 0x111c30284930fb2 0x1844325821c8033) (w 0x11fe29785248723 0x3c42298b690ca9 0x267c5c286408927 0x192e3f385ed05ee)))) (q (q (q (w 0x225a32ac7010309 0x121c380c4510692 0x8cc320489d882a 0x1f3c325855f0ab6) (w 0x22742448385026e 0x2cb4249877d0caa 0x16ec2de87df0f9a 0x190c4c4893b12c6)) (q (w 0x139c36086b50d6e 0x129c3f183f7124e 0x192e3ec80190fce 0x124e4c4893b0925) (w 0x462325cb190c95 0xcfc371489d806a 0x111c302864a9273 0x26be4d989e28c97))) (q (q (w 0x15dc4ea86dd0af6 0x1f8c29783f70ac2 0x6425387e1071a 0x27562ca89e093a7) (w 0x1b442bdc57b0a91 0xd2449688970d32 0xfdc2b087df0a4a 0x1f9c25389d30b76)) (q (w 0xe343e985010fc6 0x1f6400c864b0fc2 0xc4c18a861e925b 0x111c300892c93a7) (w 0x140454f86e2925b 0x111c496864b0fa6 0x2932325c7e31666 0x9ec064492d882e))))) (q (q (q (q (w 0x4940c0810301fe 0x32606980f10efa 0x3fe06980f11619 0x322081c51f0565) (w 0x17ac314866506ce 0x1064001860908b2 0x10420a857d082e 0x29ac2448349002a)) (q (w 0x24ec4b183d707b2 0x1ad435b86311312 0x1f443ed84e30d82 0x16f43e684a70f36) (w 0x2e42064c45b0fc6 0x121c2f582e305fe 0x1e6c3ed857d0b0a 0x2e620c0c38f071a))) (q (q (w 0x4dc3ae877d01e2 0x604245811d025a 0x18743f185bd0f9a 0x258c35a893b0d82) (w 0x6425384e30d6e 0x155a0c0c64b08b6 0x157c15984590a46 0x15f424385e701fe)) (q (w 0xe142de87cd082a 0x7fc133861e84f7 0x8a457d82b3055e 0x157c57c42ff8466) (w 0x47417f855b05e2 0x6bc3e7827b0916 0x1b0432185df0302 0x1adc4b186b51276)))) (q (q (q (w 0x1f841c2845b09c6 0x1f341fb80c9071a 0x11dc39d84a70b7a 0x1f743f188e10766) (w 0x6432584470fa6 0x32620a848e8033 0x2ab2081c5e10205 0x2ccc22387d90032)) (q (w 0x111c325846f0fc6 0xfdc35b84e28033 0x6061e78b53131e 0x16fc3e6844b1561) (w 0x1f7425381810fbe 0xdf416d85e108b6 0x6061be82db150a 0x22ec1b8844905b5))) (q (q (w 0xbfe49d848884f7 0x138c2ab86b5070a 0x177c15783f70b16 0x16fc3e6845b094e) (w 0xb6c2258415079e 0x60413d87df08e6 0xb6c5428019088e 0x606223801908e6)) (q (w 0x1adc1ec8ab309cd 0x263c1e183bd0d36 0xfdc1c288ad0d5a 0x14e459183cf16a6) (w 0x120c1e987d309f6 0xaba13dc7e7094e 0x1f3c1368a9915f6 0x1df432a811d026e))))))) (q (q (q (q (q (q (w 0x1ad4321893b0926 0xfdc49384e70d82 0x60422380190bba 0x16fc3e687e7094e) (w 0x111c00c827b0fbe 0xd9e4e185ea84f7 0xe3e136822905d9 0xece17b82fd0f9e)) (q (w 0x187c39d81af06ce 0x105e15b82cb059a 0x2bec17b8b8b055d 0x1f3c1368a9905de) (w 0x1df432a811d026e 0x121e49d80190926 0x22ec1a983cf16b1 0x121c3e685bf0fbe))) (q (q (w 0x1ad433d86431276 0xf4c49384e70d82 0x129c13d83f70032 0x2a3213dc7e70302) (w 0x2dbc22987df15f6 0x121e55b842315ae 0x1f9c0c0827b0fae 0x111c30080190fb2)) (q (w 0x1f441fb8b3e8303 0x158456a427b8f36 0x15e413d449387ee 0x26bc35a427b8032) (w 0xfdc24984e30a2a 0x116c3f0838d04f6 0x6043ec87e7094e 0x24ec5b1427b9632)))) (q (q (q (w 0x192e35a86299312 0xe341fb892709ce 0x18043f384a70fc2 0x6043ec844704f6) (w 0x167c199853684f7 0x1bb436585130667 0x16340ee862109fa 0x179c2f685950502)) (q (w 0x124c27186b712c6 0x7762bc83f70ac2 0x772249c0d90309 0x1f842e1879b0fb6) (w 0x108c3e9844708b6 0x1f642238aad0032 0x77613d87d70302 0x2a44310c0d308b1))) (q (q (w 0x126c08e845b0aa2 0x5043be81a507ee 0x108c23b849b0e76 0x195649786d48aa3) (w 0x128425985510eb9 0x1f6413d87d703ba 0x18043f384470032 0x51446641dd888e)) (q (w 0x12442f68a03133e 0x1ad435b898912c6 0xfdc2b0892709ce 0x2adc25084230fce) (w 0x15461e283468923 0xbba248c4910fc1 0x124400c46ed84da 0x9ec3eb81dd0c02))))) (q (q (q (q (w 0x663ec84470302 0x16420c0c3f71661 0x185a0eec5a704d6 0x9b4572427b8606) (w 0x22b627d8a9e8923 0x6622386050031 0x1cec1f381a515b9 0x1f4c47084770732)) (q (w 0x6cc0ca44478fba 0x1d744d7c081119b 0x47409b812d0efa 0xe644a58b329387) (w 0x22a43e987dd11c2 0x1f543ee87d311c2 0x1492454c7e30032 0x1f5459989e186ae))) (q (q (w 0x2040ca4a4d8032 0x140452687e2951f 0x1f0a454c7d31152 0x22a23e1c06b13f6) (w 0x237c22b48a98bb6 0x1dc1f548df86b2 0x1f403b8640949b 0x12243698ae8955b)) (q (w 0x2ab41f58385074a 0x10545b284571362 0x120c3ec89dd06ae 0x231c27346d387da) (w 0xfac0d783ed00d6 0xe8c39d877d07c6 0x190406980eb01e2 0x1f341ab8b2d08ae)))) (q (q (q (w 0x1f542dd85bd0fbe 0x2ab438c48c78032 0x2c741f44ab187d6 0x2ace1ab894b11be) (w 0x15844f0861915e1 0x139c3f085010d76 0x1f4c55983ed0da6 0x249c59987d70fb2)) (q (w 0x22a43ec80190faa 0x1b4e3f186010fce 0x2b561a384030e31 0x1f8c3ec88c70da5) (w 0xa5417746d39152 0x1f0e08e87c29153 0xf9a463cb8d0939 0xe942ae8ad780a2))) (q (q (w 0x2b7612c82ae95b3 0x2b6656c88df0c81 0x1f0e1d087c30939 0xe8446a8b270939) (w 0x2bc61be88d895cb 0xfa41d180210c81 0x116257cc3571296 0x1b4c5824aff882a)) (q (w 0xcfc26946d38fc6 0x22b41e78b52961b 0x2c6613b8658961f 0x121c211847305b5) (w 0xabc163841685b7 0x1f3c5c2826d15f6 0x17ac17b82fd133e 0x112c2f144178fce)))))) (q (q (q (q (q (w 0x164415782ad042a 0x2b72243c26d0922 0x270c17e82df01fe 0x1f5424387cf0e32) (w 0x3fe30e86430032 0xb2c18f83b30c3d 0x165407f82b7058e 0x1f7c2df87cd082e)) (q (w 0x1f6416d87d7161e 0x1b0433d86d30fce 0x1adc4b186b51276 0x2dbc5878a848767) (w 0x1f6449383b2890f 0xd410582b28767 0x1f3416680eb0232 0xf9a248c7df0b7e))) (q (q (w 0x237c248461f870a 0x6bc223873b1566 0x13940cd80190faa 0xecc271871907da) (w 0x2bb424443b38fb2 0x1bc4199444793c6 0xa042bb86170d9a 0x111c1cb87d68667)) (q (w 0x252c559838511c2 0x1f4c289833307da 0x15e43cd87db0fba 0x1ad44d9893b0fca) (w 0x16542f686bb0c32 0x158435b89630bce 0x3c44fd81988667 0x29cc08e81370efa)))) (q (q (q (w 0x108c13687d70f9e 0x16342c787cd082a 0xccc3ef84fd0b7e 0x258c2f385950fa6) (w 0x1f543f085610d6e 0x1f3a223c7e70032 0x1c6417e899f1502 0x158435b89630bda)) (q (w 0x643ea84470fce 0x11dc39d44478fc2 0x167a248c1af1566 0x82a366c6810dde) (w 0xacc08c8359006a 0x66c16680eb08ae 0x2a340d7873b08ee 0x643ea84910fbe))) (q (q (w 0x1cec0718a788417 0x1bbe0d381af0efa 0x138c1f6820b0e31 0x1f641d9844709ca) (w 0x2d5a105c7e50da6 0x1b641e783470732 0x13ec3ee87d3115a 0x11dc56383468767)) (q (w 0x1c6439d83ff0806 0x1f743e981af0922 0x1f94300820a879f 0x111e1df8a0e8417) (w 0x124610585c30c0d 0xe8c3be81af1485 0x3ac57d80f10e76 0x2a9406980190faa))))) (q (q (q (q (w 0x1f5c2118a690de3 0xfe41fd89488f9f 0xde41be8ad887f3 0x1f7427d88bb11b2) (w 0x2bec4aa494986ae 0xfa457e80530912 0x16424aac3571296 0x16a40d788af14ea)) (q (w 0x3c456f873b0efa 0x29a41bb80d301d6 0x270e1ab87d913ba 0x105424483851561) (w 0x190c49d89551386 0x1b4c2e186c10d6a 0x1f3400c87d506ae 0x249c27249558b72))) (q (q (w 0x1f843e787d912aa 0x82c2e187d91292 0x643ea86d30922 0x1f82105c20b11a2) (w 0x24ec3f28333090e 0x643ea87e70d6a 0xfb41e784e68667 0x1bbc38c43cf9566)) (q (w 0x1f9419983ce890f 0xcce00c87d508b6 0xc0c1e7caf50b3d 0x10bc07f82b7063e) (w 0x1e6c3ed84170b2a 0x1b0433d87e70af2 0x1f3424386b712c6 0x1f543f287df0b7e)))) (q (q (q (w 0x10bc1e740ff8032 0x15842f685e70502 0x1e6c3ed80ff0fc2 0x1adc4b187e70af2) (w 0x13f44ea858c81ff 0x1f5c16d84230fc2 0x1f9c3f287d301fe 0x1f64369820b0666)) (q (w 0x2a6207fc6b712c6 0xdcc1f14281829e 0xf3e1d283e685b7 0x237c38c8aad0c82) (w 0x105e24384e707da 0x107c217c5a50b19 0xfa41cd8a068923 0x1c643208aad07ce))) (q (q (w 0x121c27383ed11be 0x13f424887dd0fa6 0x1f4c2df87cd082e 0x3fc3ef87e508b6) (w 0x1f6400c87d50666 0x1f94300820b0da6 0x1f341ab889481ff 0x1cec2db85b90fbe)) (q (w 0x1f54199c45b08c6 0x3fc3ec820b0032 0x27742c389e081ff 0x252c3e383e88417) (w 0x15c0ca441786ae 0x1b4e1a88a34890f 0x287a377c28704dd 0x9642c7479b877e)))))))) (q (q (q (q (q (q (q (w 0x15dc26b84e88f8f 0x14b42978af907da 0x15223e7c35713c2 0x190c3e143938726) (w 0x13a41ac86c107d6 0x2b941d083ed0a7a 0x1f5c259875d0942 0x1f543ec80ff094e)) (q (w 0x1f3c3ef47c38032 0x1f8428085bb0ac2 0x643ea87d30f86 0x1f6407f84a70fae) (w 0x2a5458a47c38fc6 0xfac00f8b7909fe 0x127429e814706b2 0x7141a3453d8742))) (q (q (w 0x115c2968379004a 0xd5c4f08b251566 0x14f428085bb0fbe 0x1f743e987c308b6) (w 0x1f5c259875d0942 0x1f6407f87e7094e 0x7163f180190faa 0x1f9450c80f31549)) (q (w 0x264c1cb88e10c82 0x1f4c55b84230932 0x643ea84a10fba 0x1f9c25387d7038a) (w 0x2bba0e2c7d901fe 0x18043f2453d840e 0x10923e1c7e30b6a 0x1f0c0e247cf886a)))) (q (q (q (w 0x1f6e57885248f87 0x252a1d9c3b31291 0x274c2ff83c70782 0x236456f858b11f6) (w 0x18043ee833d0686 0x107c56a47df86ae 0x13a436086431386 0x1f4c3ef841707da)) (q (w 0x12a43ae84a10fba 0x18043ec80ff0fae 0x643ea87c30766 0x272446c47df838a) (w 0xddc1bc820a91f7 0x16a447d833d082e 0xd5c30087dd0fbe 0x1f540e287c30766))) (q (q (w 0x18043f28aa50032 0x643ea8333038a 0x71430087e50fb2 0x71430087e511a2) (w 0xcce1f68a908417 0x3bc00f877d07d2 0xd5c53480d30c82 0x1bc422c43b3823a)) (q (w 0x13f436c848106a2 0x1f941cb88bd0766 0x12644c9849b11aa 0x2adc211845b0c02) (w 0x12843ec87dd0fa6 0x82c0e287c301fe 0x1bd20e2c0190faa 0x1df453c89af01c2))))) (q (q (q (q (w 0x1d740d781a70e76 0x1f640e280ff0952 0x1f5c38c80190faa 0x82c26f8aaa8417) (w 0x1f640e280ff0942 0x1f640e281ad0eba 0x181458240ff8e32 0x11b411b41c581fe)) (q (w 0x2aa105c1c50fc6 0x24e44a8890306ea 0x1f4c3ee80190faa 0x643ea8aad01fe) (w 0x1c6407f86e30382 0x105e49f82e08767 0x2342105c20b01fd 0x17b42b087e116a2))) (q (q (w 0x19cc33a893b12c6 0x136425684f50d7a 0x1f5449c89510fae 0x1f9c3e987dd0032) (w 0x1f8c11b833d0eba 0x267c30287e5038a 0xece10583b301fe 0xecc26fc3511125)) (q (w 0x8dc00c87d50416 0x6607f81c50fc6 0x6600c860301fd 0x122a07fc2190a95) (w 0x13ec46c41c5825a 0x16cc0f585728417 0x940e943b38bde 0x95410284fc8b53)))) (q (q (q (w 0xd6422b44fd845e 0x19061ac83e88bdf 0x1f3235ec2550f99 0x24ac12946e380fe) (w 0x6cc38d46f18f9a 0x94a38cc75f0deb 0xd5c45047c380b2 0x1e8402c86f08fab)) (q (w 0x15845cf875e8fb3 0x1c6c3f487fb135e 0x1bc44d480550462 0x180440087cd0f42) (w 0xf9c1f583ed0faa 0x1f663d080870fb2 0x20043eec4a10bd5 0x1964300849d0afe))) (q (q (w 0x4b409387ff0fe2 0xb8416e82bf0582 0x1d7c39e82fb063e 0x8b40d981b70fd2) (w 0x1643e6871b032a 0x1bc410c805100aa 0x1adc33d861d12c6 0x1fd41fb84e90d82)) (q (w 0x49e3ec87ef0f42 0x1f643efca9d0fdd 0x9f405880c68fc3 0x57424580fd0862) (w 0x19ec31b893b063e 0x2c617d86c10d6a 0x29bc063c3f70fdd 0x49c05884e707da)))))) (q (q (q (q (q (w 0x1d7c3f487f10952 0x47409e81490296 0x2c63d087f50f3e 0x1c6a07ec47108ad) (w 0x1ffa13ec7cd00fe 0x39439e44318582 0x116c1a4898c8fcf 0xbd2468c45308b2)) (q (w 0x180440048fb845e 0x1f9a493c7ff1207 0x15723f3c7ff08c6 0xfac3f7492b89f6) (w 0xeba49cc385071a 0xfa44a4c3eb07fe 0x267e301880092ab 0x270e25484ad0fe6))) (q (q (w 0x943d080550de1 0x1af2378c27d0d7a 0x274e01289c984fa 0x94a4eac3010bd9) (w 0x18743e682e10432 0x1d7c3f482fb023a 0x9f437881970366 0x12cc4934a078e36)) (q (w 0x249e27484e708c6 0xfb41fb86410fdd 0x2c40db873d124e 0x1d7c0cd89050fe6) (w 0x9f437881970366 0x53450386c10e36 0x115c21a88e28c83 0x1f32503ca1906b2)))) (q (q (q (w 0x1af24aac95513de 0x1413e89550052 0x1fec49c848c8d7b 0x94c35a822f1276) (w 0xa41fb87cd124e 0x140aa86bd0fde 0x6dc39e819b023a 0x27240d9875f1386)) (q (w 0x24143f986410fe2 0x1c6c13e86f1032e 0x24143f9819b0162 0x1c6c13e86f1032e) (w 0x190609e87a08163 0x9f405889d30331 0x1bc60dd871a8d7b 0x652493c23305e9))) (q (q (w 0x1bc613e80b10de2 0x2c40ca819b0fb1 0x1bc43f986bd04fa 0x24e60db871a8fb3) (w 0xc7c15f8b2b0bd9 0x1b0435b867b12c6 0x1fd43cf87eb09ce 0x1fcc49c873d0336)) (q (w 0x9f405881950de2 0x24e439e846108ba 0x9f437887f3032a 0xc1438c49398162) (w 0x19ec569873c92ab 0x1f9c3f086c101ca 0x6540cd81990ffe 0x2c437887f304fa))))) (q (q (q (q (w 0x12cc38c47e18d7a 0x6540cd81271272 0xfdc35e827d0162 0x1bc43f987d90fde) (w 0x49a38cc7e11206 0x66c0cc86010fce 0x1af413e80b1032a 0x2002093c6f10fe6)) (q (w 0x65438c812712aa 0x24c2058c27d0162 0x2a093c4630582 0x185213ec30d0612) (w 0x17aa35ec12f0266 0x1bc6181831f04fe 0x184a38cc08304a5 0xd1a3ecc131026a))) (q (q (w 0xc7a3f0c4c9098e 0x22d249cc2f9057e 0xa1c17a48b58732 0x2c3d0495585e2) (w 0x20c38d49c38fee 0x1c4e149c98f9a 0x11fe27b847e9387 0x274e21f84350b19)) (q (w 0xbc250fc07b04a9 0x13ec4e94a43845e 0x29e604483ea94eb 0x2922540c0bd0cb1) (w 0x10f45044a498af2 0x4fc0da81949413 0xebe1de83ae950b 0x1222546c02504a9)))) (q (q (q (w 0x2a962728a95927a 0xeaa555c1490f41 0x2ac62ae85590782 0x270a559c98b07b1) (w 0x85410649c38fee 0x2d5c27d8b12956f 0x9ac2d3858e958f 0x173e2e785e695a7)) (q (w 0x1e8256ac1fb049d 0x4940c34ad994de 0xacc2ef845695bb 0xd6403e83e895cb) (w 0x2bc62d4845695db 0xc6257cc01f1201 0x10dc2a84afb850e 0xdbc2a8c49f093a))) (q (q (w 0x1634145826e95fb 0xebc1f44b058b26 0xfa43ce8456875f 0x2c3e1b8835e8f3b) (w 0x164a589c45908a6 0xa2c2c94b158846 0x164a58ec4230b1a 0x2c8e2118b1d04de)) (q (w 0x952592c23104a5 0x80c1594b278402 0x7540e982569657 0xcac1968a249667) (w 0x8341ab8a24966b 0x954129821100b2 0x1f0c1f34b3f8122 0x14b410a820896a3))))))) (q (q (q (q (q (w 0x6bc3a342098a4a 0x286421a845696a7 0x52c3da4b5986b2 0x2da61be852a96c7) (w 0xf9a5b5c3570a59 0xd1a57ec3eb15fa 0xd5c1044b6f86a6 0x14344f0886e970b)) (q (w 0x1e745344b8b8a16 0xf9a3cec357140a 0xd5c2954b998736 0x2e762a085e29737) (w 0x11642298023161d 0x2e961228572961f 0x2e9e01080230a59 0x2ea619e89110da5))) (q (q (w 0x24025d5c3ed0c3d 0x2eb615982ad01da 0x30e09480c302b9 0x15ca094c5a314f9) (w 0xf042ae4baf83ca 0xfdc39143c18ab2 0x2ece11780189763 0x2ace1fb8ab309d1)) (q (w 0x16325dac3050ed5 0x25d40cb4bb78846 0x1d1c0d287890326 0x4fc0c94bb98336) (w 0x1d543bc81a50f32 0x66c5dc84a70952 0x2ee61fb84e309d2 0x201c3c381230ecd)))) (q (q (q (w 0x2ef625984e49777 0x2e9c5dfc20504a9 0x2f0e1fb83d89783 0xf042ac8ba505e1) (w 0x8743098656974b 0x2c0038688843b 0x22c0cb4bc590ea 0x7540e9824e978f)) (q (w 0x2f260f8800b000e 0x94c127804f1635 0x8845e5c2f11637 0x1e143c78bc9179b) (w 0x1c0058682979f 0x39c15a4bd18f1e 0x1edc48640e78402 0x4440cb490d8b1e))) (q (q (w 0x13ec29641119696 0x2f5627d852697a7 0x93a5ebc28d05d9 0x6dc58f4bd98422) (w 0xce019811497b7 0xbc22b5c56b0ab1 0x3a5eec22113ea 0x2f7e045808500fe)) (q (w 0x9325ebc28517ad 0x12a43bc4be18422 0x6e40cb4be3894e 0x446071811097cb) (w 0x1d1a5f3c42302a9 0x6625f4c85b08c6 0x1b1c20d49f793ee 0xe341eb46c78c2e))))) (q (q (q (q (w 0x2fb61c683d897d7 0xeb624f8a450759 0x2fbe077808b0331 0x8b40a689f903aa) (w 0xd2458586ac97e3 0x3c44b94b0b8912 0x2fd610082b497e7 0x3c4039807912e5)) (q (w 0x24ec35a8aae97ef 0x21725fdc48b17f3 0x2f8e5f187690966 0x5240ca805105e1) (w 0x65457c82ee97fb 0x14c5014af997fa 0x3006108825497ff 0x1e9a558c22f1561))) (q (q (w 0xcfc26c47a78b2a 0x2f8c4d64c03867a 0x30162b08792935b 0x301e2298acb01e9) (w 0x2f44604c1f9143d 0x1e14110822d03aa 0x1ec03a81d29817 0x1e146058253049e)) (q (w 0x303603d824c9817 0x303e2038409068d 0x2404546c01f1519 0x7940f58bce9823) (w 0x51424e4bcf848a 0x1d5c60ac3a71827 0x128425384b30f12 0x156402c8556982f)))) (q (q (q (w 0x103c19e84109833 0x9540288238881f 0x8440f28bd90823 0x307601b81149837) (w 0x1e2260fc05702a1 0xe342464c21871a 0x30960a3849a9847 0x85c613c37d0a85)) (q (w 0x129c3c44c298bc2 0xdf41b888ba9857 0x30be0ff826e985b 0x1df2618c53b0a4d) (w 0x30d62ae8c338462 0x91c122817b0ead 0x1e642af85731552 0x30e62a18ba0986f))) (q (q (w 0x30ee5e882250ef9 0x16461ec35d0d05 0x31061d38c3c987f 0x1e045e7826d1741) (w 0x15645e88543186e 0xf041a387b70f52 0x2ebc27d87850f1e 0x1b642c685ad088a)) (q (w 0x1e241d58057083e 0xf041a983471882 0x1e141c28c3f0ab2 0x30d41ab84fb0f1e) (w 0x222cc3d09f6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(7,9664807046),(11,127242025229758921382625287),(12,174),(25,65289410570967669760229511),(33,827043686533867342118183862342),(76,1441220604195176480),(88,12215115830),(95,127242468005662085500534803),(97,703177750965524787600633831443),(99,927841585306673206),(100,1558361475654434842),(115,824256600088977543),(126,123708346933398),(127,1630397080600928354),(129,75264229494205337832972438),(136,7748465777505060724878),(147,4464548965583128100889),(148,9335174031210079281335),(192,13577366647034503503951),(199,5866758253904959512715),(226,12765561280206010277917),(229,161631833481222),(233,106663836205190),(234,106664104640646),(235,102266998014131),(236,15234842758),(238,1121529911972421813),(239,106663970422918),(240,106664238858374),(241,106664775729286),(248,107214464712872),(250,1522279351851835410),(260,8523413684433464967302),(261,74962366992199753001402566),(262,1035927981128999046),(263,1035927981531652230),(270,19949416039627408573284358),(271,163834346430474),(282,837765199746654346),(283,133605763907758),(284,1053944578930204810),(285,1053944579064422538),(287,7674768860558251925646),(303,11585073225236054728730),(305,11289920813158069854226),(306,11289920815357093109778),(311,102266796671155),(312,133053122248883),(313,133053390684339),(317,1842040973782655010),(318,8412566580756741333131),(320,8966176086144348250251),(321,128150416794022560659816468),(353,9150125523854927757336),(362,136351858475181),(365,1049453076279804105),(383,1860037229746470986),(409,63169953139549035506647062),(410,14499591248083033849922),(423,1468229558448218118),(431,1035941177416278150),(435,4612208486565724749856),(455,8966176069101918019757),(456,3689610052110486093834),(457,7343049349592778218679346689310730),(458,12175328519691929477130),(468,1053962173398221003),(469,981897982156300426),(470,8634062630277010899082),(471,70730204160228680669446282),(472,1053962173398212746),(473,1117027413668823244),(475,1504253408134668358),(477,1630361895557636173),(480,129207784546474),(487,1058460275534053515),(504,1657393389329047629),(508,30226724537062932370325538),(519,123159329751184),(520,8633913992245572624550),(523,1562782060006162458),(525,194621209362531),(530,133055538430163),(535,1121529913046376658),(536,1116992766971658265),(545,14832607381),(546,74962366992199751054901278),(547,8412710712439840768194),(572,8412728726838417309849),(573,9187505488733100589209),(574,104576031414278396255133725),(575,127006881423459),(579,914318695957905547),(584,136905506963669),(585,10551785325735635533849),(618,1135030266232520860),(619,3023201),(623,1094495120471482569),(624,127008090169494),(636,100616656593031),(638,68613698442100154033094791),(639,16242229475),(640,133056612294850),(641,15369060486),(664,1414199006430838810),(667,1621361843598311496),(670,1040455772629557383),(672,128108541313192),(673,136355079848104),(680,68916852333301533960061082),(690,1089998118048170185),(691,307042076882518961542083969090),(692,62870046267194771252543623),(693,1139539913509019818),(695,138554371817676),(696,138554371817644),(697,138554371571884),(701,13355969693751284949066),(717,7707625170971151912696707281289250),(719,13724918087124272185396),(720,13724936101522781667380),(724,106663836311690),(727,1117027414004367540),(728,1135041812513849524),(729,1135043461982617780),(736,1751966233396035638),(743,114852565094403134571905113),(759,118761148563591),(766,136355885326525),(772,14351864145614343323654),(773,1860046026913366058),(774,14499438098204019736582),(775,14647012050793696149510),(776,213311967100962),(777,14942159955973048975366),(778,15089733908562725388294),(779,224856839192610),(780,3481969),(781,3514655),(782,3547451),(783,114363101986891),(784,14094483479),(785,3186959),(787,136904701452438),(788,124829560305550052312080458),(791,3449113),(792,3547417),(793,3416349),(794,3514653),(795,3547421),(796,1058469622188753101),(800,6715331001493094449206),(801,3547423),(802,1765477032278147126),(803,1837534626316075062),(804,3187015),(805,106695673011330614691487818),(806,1044962122311065769),(807,788217906391629963),(809,3219811),(810,2974049),(812,4206308038458818846738),(814,11326598117525976858630),(815,3219787),(816,3383607),(817,3547447),(818,14315123807345938333762),(819,2842945),(820,3416379),(822,3121467),(823,3350845),(824,9262121027),(829,3547457),(830,14647165200672710262850),(831,2028448957264014187361744988487686),(832,14942313105852063088706),(833,86870680715294),(834,126453099315302),(835,15052993570294320398402),(836,133050169081970),(839,454634856505781752285016908601761049657410),(840,85771169087516),(843,1049465172316979367),(845,3481935),(846,3514703),(848,282280555201983913344918634514),(849,3724379633863270596924870019535604986224394246),(852,127007687098503),(853,2842911),(855,3514715),(857,136348703965304),(862,123615100291544634567647238),(863,128652122570858),(865,15705358563),(867,4206317070949995151394),(868,3383655),(870,2434178864865468816033824912195636),(871,1860046026913169450),(872,3416427),(873,8634058125577939419337),(876,139104530219221),(877,1026942225639678146),(879,986403780672577675),(881,819742553087795254),(882,32342381650910976496230442),(883,127007687368839),(886,1094478076094898330),(887,103916332564659),(888,14020966716625668972576),(889,1040440928350134410),(890,819743653539061814),(891,11585118278274758623261),(892,102266997989527),(893,3449209),(894,37783211994004011390222362),(895,8412589094907325808808),(896,12323397934212723630154),(898,9298217483320551882939),(899,544757696257672149703024877708),(903,69521536622056530020729026),(907,1441184320109936669),(908,113811198918801),(912,1053937981860438171),(924,83572145831960),(941,1135011022027186332),(957,8633918497494601515146),(973,8412710709141305884866),(974,1040456872140914830),(976,100064820248630),(978,102263843504186),(979,133602609111123),(980,133605831188693),(982,113258959781966),(984,119856029548634),(986,123154564431968),(987,133605831123122),(989,1508723469435748366),(991,87971601694747),(993,111612175433867),(995,134156727894067),(997,1135006073687965820),(999,133055538471123),(1002,136353335009462),(1004,122407096840658888262115334),(1005,9150625517433354133702),(1006,1711489362825216060),(1007,106393073004354200110809120),(1008,8412728729037172129949),(1011,74960116147105199498666038),(1097,133605361385670),(1098,118760544854169),(1099,1504255607157899334),(1100,100954456531801670307889222),(1101,126457729900646),(1102,65288783422205408773849233),(1103,113813011112078),(1104,16644882614),(1105,3383583),(1106,2629919),(1107,1445673074652561430),(1108,1103484725191131290),(1109,9150621011629736509529),(1110,1121529913650503881),(1111,10551947470165694996502),(1112,708176663915671796788658708502),(1113,986402131606118542),(1114,1058459725644292241),(1115,136354878718048),(1116,8264979067335235330075),(1117,1094503917638443206),(1118,1026940025743884441),(1119,13892706439),(1120,1585320401054597151),(1121,8486484160886587252763),(1122,1589788262728417302),(1123,68916852301775236653883546),(1124,3383611),(1125,16980426934),(1126,716158662750642318),(1127,4612172457768638627882),(1128,63474139989883294159470606),(1129,126458870571104),(1130,1058466873409683663),(1131,100615380738099),(1132,9150625517433353994438),(1133,128655075254378),(1134,133605428519114),(1135,118761216139399),(1136,1121521666105114818),(1137,68916778559838786648817806),(1138,3984965138268276998214),(1139,8412670175645416308881),(1140,16644882576),(1141,1058448728514674830),(1142,828762948495392903),(1143,1094478076094898346),(1144,1058439931279917086),(1145,136354878406714),(1146,8412634140800210641031),(1147,10551947470165694996494),(1148,10551974509357457203214),(1149,1058448728716075162),(1150,123154966257695),(1151,1044962120431952007),(1152,106664641511558),(1153,136901412487222),(1154,1013397337400287374),(1155,1058470721632542810),(1156,100615985512590),(1157,133605831123094),(1158,9298276039463032791218),(1159,134156726722611),(1160,14027399318),(1161,1062978716421144715),(1162,1026942225169916054),(1163,2629947),(1164,1445688469694595114),(1165,37782510797050629058805791),(1166,1044962122311065775),(1167,3121505),(1168,1139513522008596634),(1169,87971601784974),(1170,87971601793177),(1171,1058448728715903115),(1172,1134994526869438588),(1173,1094503917571096746),(1174,2332724719933924086383570313297926),(1175,3514721),(1176,3579082729847909711904),(1177,1445708812874547232),(1178,1292586425543950368),(1179,3121473),(1180,1441184319908610073),(1181,3383643),(1182,2892123),(1183,2842939),(1184,2580767),(1185,707150362641645626),(1186,3121499),(1187,138547727220860),(1188,579421832554398342737652990090),(1189,127007553347786),(1190,990912328437964954),(1191,127005875364010),(1192,8412728724089973891266),(1193,878304192523108507),(1194,102816485294234),(1195,14765744323),(1196,1414228693312036890),(1197,136353267761230),(1198,96218878427275),(1199,1040432131183337622),(1200,9335079443522806939842),(1201,3416445),(1202,136351656951838),(1203,133606032556210),(1204,16309330098),(1205,103366643826827),(1206,842270997189091467),(1207,842270997591875723),(1208,87420772114510),(1209,100615381401734),(1210,842260551895736410),(1211,129205167055014),(1212,788217356300238987),(1213,1597590),(1214,1062978718233223343),(1215,932341340804694166),(1216,136354475720800),(1217,1139547611231699122),(1218,1094504467595583658),(1219,127005875363982),(1220,3383631),(1221,2892111),(1222,29319698112943135964528654),(1223,3416411),(1224,2744607),(1225,990912328639307915),(1226,1044962120432017583),(1227,1040432130981970062),(1228,138548934582331),(1229,1035930179346415677),(1230,1089973374874959933),(1231,123707272953910),(1232,15503745190),(1233,116560246309013),(1234,16309330130),(1235,102816082411659),(1236,113812004266123),(1237,8486340030308973068315),(1238,1135030266030686301),(1239,932332544577454225),(1240,123159598211216),(1241,3383659),(1242,1040445877024571527),(1243,770203506942501000),(1244,716158662750707862),(1245,87421711761561),(1246,2974017),(1247,932341340737495070),(1248,1711436585058926652),(1249,819754099772031030),(1250,3121515),(1251,65289669010057027776749704),(1252,113811668459574),(1253,102816753819802),(1254,102816082665614),(1255,2213875032012842336282),(1256,247607957310063223078268256262),(1257,133605831155925),(1258,14020088505352482938909),(1259,936862532081139847),(1260,9298167940976341516444),(1261,136349642858551),(1262,127008090243279),(1263,990912328639144095),(1264,127558852821199),(1265,1630371791766306890),(1266,129207784136843),(1267,1711498158918238268),(1268,1058466322848465038),(1269,129207784038539),(1270,96218408665131),(1271,129205167054990),(1272,186373932220450),(1273,3481963),(1274,103915594293390),(1275,6457108110757728469131),(1276,14698438810),(1277,13892837519),(1278,8412728722990328021142),(1279,118761148981398),(1280,123708951306390),(1281,133605361270938),(1282,127007486197902),(1283,8412647649397116616839),(1284,68917073748282960992862402),(1285,788217906391531659),(1286,14094229639),(1287,8412710712439907877058),(1288,69823878671839741896646823),(1289,936862535503962271),(1290,96217670467723),(1291,1026944424662892738),(1292,115462613680263),(1293,1288108110657085466),(1294,1116994424494465176),(1295,96218408689799),(1296,8412728729038447247554),(1297,1058466323049431179),(1298,932356186829086879),(1299,1035929630799093894),(1300,720663361889640587),(1301,1094477526070509718),(1302,1094477526070542490),(1303,1013397337668722827),(1304,133605361385622),(1305,1860065263333138458),(1306,8634058125577939419334),(1307,1094498968963555482),(1308,1013405584341549195),(1309,14094508182),(1310,1121529911972389045),(1311,11409686670),(1312,29319845722898681519357974),(1313,1058449279075868826),(1314,120410617782426),(1315,1094498968359362743),(1316,124807925784691),(1317,27808651491856696322809878),(1318,932356186828841099),(1319,1099011915513651410),(1320,1292566082363932698),(1321,70730278001252019864174786),(1322,1441220603993653277),(1323,37782916774058281973399612),(1324,3579082729849184927758),(1325,1292583126337929242),(1326,134702725243050),(1327,1292586425275514912),(1328,10551803340134145040406),(1329,123153624793184),(1330,68916557171886655438127242),(1331,62871522074282909435568268),(1332,127007687565462),(1333,12765709902292852490266),(1334,1013413832088191132),(1335,114363102093451),(1336,1562802403186245664),(1337,29319845736440270149648410),(1338,1094503917571219669),(1339,716156463458951310),(1340,932356186829086859),(1341,222108060123170),(1342,1099011914909311159),(1343,1657384043413250121),(1344,4206308054401871675443),(1345,986376289995956366),(1346,1013412731167154318),(1347,8486475166888452751554),(1348,1589814654229102662),(1349,29319698112943136233275424),(1350,11745288327),(1351,932333094467485841),(1352,29319698112917294823981078),(1353,1657384043480358991),(1354,1589821252104241226),(1355,61057026490673648194666635),(1356,8966176068551893532811),(1357,12986944725439193096224),(1358,1585320401054588960),(1359,136904701657289),(1360,129758143275051),(1361,1873550777474809888),(1362,29319845736440270149992480),(1363,1040432130579177622),(1364,4612172457219889520669),(1365,6899902026121131114550),(1366,113811131605135),(1367,1585320401323024416),(1368,71032730812578761746538634),(1369,3579064710502537232398),(1370,37783175023967314756722717),(1371,1049465169229701254),(1372,55918722804413952234209420),(1373,932356186828955787),(1374,124526997282158517313830944),(1375,113811131588747),(1376,1121523315976364201),(1377,8670843515787550220422),(1378,1121529913046130869),(1379,9298253517067185127626),(1380,914318695958003851),(1381,14497235079),(1382,12765561280205473407007),(1383,114363102478471),(1384,115462614106247),(1385,1121529913046163637),(1386,127005338452137),(1387,936862535503929483),(1388,7674777879852000264246),(1389,1139544311555612853),(1390,10551947455322220896270),(1391,74961665912330613857763511),(1392,109413756493959),(1393,4612231013362102378576),(1394,1121505171148685462),(1395,198468560125986),(1396,1562802403186180128),(1397,29319845736436971480768543),(1398,114363102011527),(1399,1040455772629418119),(1400,972886384183664778),(1401,76171477315282266889027794),(1402,205065629892642),(1403,104576695564619044209549341),(1404,58639839069342331684733079),(1405,1135011021960085660),(1406,68916852324294334302339214),(1407,13288783955),(1408,1094495119531548811),(1409,4612208486017445355549),(1410,1094498968359354550),(1411,120960977158219),(1412,37782879880570134554337340),(1413,60147454136610015368790030),(1414,8265136760399987286172),(1415,1035943376841785487),(1416,1135036313882042570),(1417,1035943376841785478),(1418,133605831172274),(1419,14497136663),(1420,4206308040108220506130),(1421,106664373338267),(1422,133605831172277),(1423,720663361621205127),(1424,990912328102273183),(1425,1094498968963334326),(1426,129204361478283),(1427,100617059156103),(1428,123705729687694),(1429,1040432681274695830),(1430,127008090022023),(1431,1878069771875745852),(1432,1657393389530579024),(1433,873794544507895942),(1434,113812541137055),(1435,14496743507),(1436,12765709898993713274909),(1437,115458788417671),(1438,127008090243273),(1439,62568737280115682445451398),(1440,12765628834750780817487),(1441,12766097217358431739983),(1442,100957333674368742474727496),(1443,55497337877413208415240027529328263234),(1444,1932097572630626384),(1445,118761349963929),(1446,9335079443521531822237),(1447,623996742166823858302160109778),(1448,936862533691752587),(1449,981868288160776225),(1450,2744641),(1451,1094504467595583690),(1452,117111881121927),(1453,1715924790516842528),(1454,1441205211099496473),(1455,37783211944482009621430304),(1456,14496194631),(1457,8265127720761850642528),(1458,1089990971088339142),(1459,1558361475721682970),(1460,1040450824424702118),(1461,127008761307302),(1462,1094477526137757862),(1463,8523422699330777702594),(1464,127008761258150),(1465,3579064710502537543712),(1466,1135043461982617789),(1467,601710194387062244390360170690),(1468,127008089751687),(1469,1089973926376063130),(1470,7342241038884070309920),(1471,29319845686869884500394006),(1472,1139544311555645621),(1473,846779545692643467),(1474,8523413689381267292294),(1475,1094478076094898315),(1476,777500098112323837167787278395),(1477,15369625702),(1478,8412710713539151020189),(1479,118760745910407),(1480,3911160132179350274058),(1481,127008089825415),(1482,118760544657543),(1483,1121523315372507302),(1484,936862535705018507),(1485,127558852665510),(1486,75264635318065311360942248),(1487,37782916796570231252451357),(1488,8560329705972183711912),(1489,1089973376687325334),(1490,9298217483319410770074),(1491,127008760782983),(1492,1053962173465305238),(1493,113808983597131),(1494,7158165463547197513866),(1496,113259362132049),(1497,15772115115),(1498,1008892086827352125),(1499,134156727894235),(1500,7140032168158544756798452247756879),(1501,7600896314770914394139),(1502,12987070831177165439005),(1503,127005338222727),(1504,127008761045127),(1505,1504255607157899278),(1506,1089970077414260850),(1507,788217906391597191),(1508,1026919682832433320),(1509,873801694353678506),(1510,873801694353678509),(1511,8744598960287524306974),(1512,810742502202261534),(1513,1094503917571063974),(1514,1094503917638443174),(1515,102816753819818),(1516,101716571013289),(1517,716156463458951303),(1518,842269349196808334),(1519,11745353871),(1520,833262149740863630),(1521,1135026963334570077),(1522,1013397337601654926),(1523,8966067981609268895882),(1524,9150566928848098377817),(1525,12322906976431257542726),(1526,12322906976431257542670),(1527,96217939001479),(1528,986391134476787871),(1529,100615985381510),(1530,824256600088952967),(1531,100615985438863),(1532,1562802403186171936),(1533,29319845736436971413438490),(1534,846779545021571211),(1535,1094495116310208651),(1536,101716571005070),(1537,1135028616763613340),(1538,1053929182612791326),(1539,972892980448051352),(1540,96218610016391),(1541,6899893027718170812446),(1542,788223404419457159),(1543,8412728724089973784721),(1544,873796745745850506),(1545,990912328102027403),(1546,1058466873409249419),(1547,71030221699555830423855134),(1548,129758144512139),(1549,1053944579802652841),(1550,65289410570967669760229521),(1551,914332989542072475),(1552,8043492043707663343646),(1553,12765628834750780792858),(1554,990912328639144093),(1555,136355079987368),(1556,15638143161),(1557,8043492053604476100638),(1558,1094503917571219657),(1559,8523233530552564129959),(1560,1121523315976249510),(1561,1058439931280580638),(1564,74961924229792541808378024),(1565,8670780456595935707166),(1566,1040440925933879326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ba2d6c0a70e29 0x17741594baf8566 0x27ac129877c986b 0x30de27d8c3d0456) (w 0x86456188cf0f01 0x1e2c2af83c1182e 0x30dc3028c190ae6 0x1e6427d878504b2)) (q (w 0x11143008c3d000a 0x1e141e08b6e888b 0x13ec22287b70f1e 0x2b1a222cc3d1866) (w 0x169c2d58543067a 0x8245e882690b1e 0x1402c82310456 0x22ec27d852d042a))) (q (q (w 0x814341422b888a 0x233e56985ab846a 0x16ae2c7826b0b55 0xa442d482af12c9) (w 0x7ac46785ab0516 0x111427d852d0f0a 0x14b410a8c3b0456 0x8ae22288bb09f6)) (q (w 0x1a0c4f5804d0b59 0xde41c0877d040a 0x14b410a86010a86 0x8ac2ae84451176) (w 0x2f3c137438189f6 0x16ae3be81eb0406 0x150c19f85b30b1e 0x111445d852d042a)))) (q (q (q (w 0xe041e0857303d6 0x16b627d822b0ab2 0x14e41a385ab0f6d 0x1e3c3c285730b5a) (w 0x1564222852d1176 0xe0427d822b0782 0xe061d083e68457 0x1116202808307cd)) (q (w 0xaa2d5c3790a85 0xae04580ed0402 0x10322d6c4630e6d 0x222a206c33f0686) (w 0xdcc543477d871a 0x2144b948cf88a2 0x2b0e078890917de 0xab25e7c051049d))) (q (q (w 0x2245a84c1784e6 0x244e118891296a3 0x1e525e7cbcf04a9 0x16d460cc7910456) (w 0x85412a4c338b6e 0x24240a48972986f 0x6742494c3b81e2 0x30f604289a68927)) (q (w 0xbbc178822d1201 0x128424d89ac987f 0x23f647e87149883 0x46a034c04d00d1) (w 0x11b45044c438196 0x311607087a09413 0x16a2280c3310a01 0x143434b45a9865e))))) (q (q (q (q (w 0x2ab60418aac8d2f 0x1e6a223c32d088d 0x38c622479b865e 0x2f6e0708bda988b) (w 0x1bca5fac0f317e9 0x2447a46f3865e 0x311e4ab8a5291eb 0x1a82579c9a515e5)) (q (w 0x142436646a1864e 0x2cfe0028b3e8d9b 0x8722a8c9f90aa1 0x24503421d839a) (w 0x156402c83aa940f 0x7c437f4c498aae 0x2ad61808ab48dff 0x13f2093c1af024d))) (q (q (w 0x189403844fd8012 0x16cc2c7460f8c1e 0x7c59d46258f6e 0x312e1008ba29677) (w 0x552626c00502a1 0x31460cc8c4f800a 0x2ade0148521156d 0x2aa2629c92f09c9)) (q (w 0x143c6244c55871a 0x316620a8b1298af 0x270262dc35f08ad 0x152a62ec6b712c6) (w 0x2dc42a14c5f8ac2 0x4f40ca4c618a4e 0x282e0428a0a98c7 0x64a632c58b09fd)))) (q (q (q (w 0x2b9c29b4c6781c6 0x31a610081d295cf 0x1fc4824c6b975a 0x15641e08572920b) (w 0x1c00586b298db 0x2cd46354c6f90f2 0x31ce078897a98e3 0x25263ac38d0a9d)) (q (w 0x25612a8bcf003e 0x2ce659c89450bd5 0x243263bc0eb055d 0x132450b4c7984da) (w 0x1c00581d898f7 0x99c37f4c7d8a16 0x7c400581d298ff 0x16c621c85b09903))) (q (q (w 0x320e3bb84ad10b5 0xb6e2a0837905b5 0x157c2b0897d0ff5 0x32161178bca86f3) (w 0xcc419683390e09 0x321e2118aca8e0b 0x12cc62ecc5d155d 0x322e06b86149913)) (q (w 0x2702646c1470939 0xe9c36f4c8f860a 0xbc41868c7e9923 0x941574c9385ea) (w 0xaba64ac26d16da 0x325e01281fd18fe 0x1a0a64cc0f705ad 0xdc45074c9b80f6)))))) (q (q (q (q (q (w 0x283e229845912f6 0x14aa64ecbf50d05 0x32863618c9f86ba 0xaca651c1af14e5) (w 0x27d2652c021003e 0x27d617682f5009e 0x1cda653c203179d 0x329412a4ca981d6)) (q (w 0x80c1564cab8402 0x122c3d385ea995b 0x1e5411587928f4f 0x32c60788b2a995f) (w 0x2f5e5eb8bd918f9 0x280a454c8a914f9 0x1c42659c05500b2 0x3bc39c4cb580e6))) (q (q (w 0x32e600381d4996f 0x210c00580070f59 0x32f609187689977 0x213a65fc18711ee) (w 0x32f2660c83f071a 0xe345254cbd826e 0x331610c824e9987 0x1ed2663c5bf1101)) (q (w 0x3a664c00b000e 0x1d5a665c00b000e 0x1d82666c12d026e 0x21846644ccf824a) (w 0x2c00386849993 0x283c24d4cd190de 0x224a669c423148a 0x224a66ac37306fa)))) (q (q (q (w 0x233a66bc36f06ee 0x164428e89010746 0x11043d48c871126 0x280c66a8347088e) (w 0x108c24d8a4513f2 0x336617c8616919f 0x8cc2ae8c6505e9 0x15aa632c6df029e)) (q (w 0x175c53e456b8452 0x7c0c94cdb98f2 0x68c18f4cdd832a 0x68c3c84cdf8576) (w 0xcec5794ce18e9a 0x2ce2671c331065e 0x164259cc305095a 0x7ac50e4ce584da))) (q (q (w 0x339e20b848c943b 0x5e2123c2470151 0x7e412a4ce98942 0x33ae03b83e683f3) (w 0x1a02676ca0b18d5 0x2be40c94681895e 0x297602a8a5c95f3 0x33be25884af0d0d)) (q (w 0x15723e3c5950f8d 0x117c54d4cf1874e 0x1a0625886809537 0x165e2cb859d0d8d) (w 0x13a22cec20515dd 0x2bbe1fd857706d6 0x33ce2938c3718c1 0x27d22e7c5cf09c5))))) (q (q (q (q (w 0x8c48049f5845a 0x85c61b8bcf055a 0x2474101852d18c2 0x1f603e89b499eb) (w 0x2c9267bc07f0329 0x15d42734cf993d6 0x19e44b1892f0bda 0x1d44d345758cea)) (q (w 0x257603a895c99f7 0x94a2bac575063d 0x33fe1188cfd8112 0x340630a868d069d) (w 0x2b3a632c3a718c9 0x23c12a4d0387da 0x28a609e8a289a0b 0x314a683c3a30b51))) (q (q (w 0x17ac1b3870b0b9a 0x17242e3893086cf 0x4cc304436786ce 0x30c60fd8c309263) (w 0x284a629c05502a1 0x24bc5574a1387da 0xc7c685c6791a13 0x26cc38189c09a1b)) (q (w 0x1e9a687c38d13c6 0x9523d3c963131e 0x3743044d1180d6 0x345603786089a27) (w 0x2bc00983690cfd 0x17ac1dc803f0866 0x61c0c284e509ce 0x24bc381815f02ba)))) (q (q (q (w 0x19ac46486350c36 0xc0409184b305be 0x4dc2538b7e807f 0xda621686a082bf) (w 0x7121dcca330ce5 0x81412844338952 0xc7c14d82de8c6b 0x24c609789308cff)) (q (w 0x1e9a519c0db1a25 0xaba689c4a7026e 0x2564689490d921a 0x1a9c2324d13826e) (w 0x2e458c4d17866a 0xf5a68cc2e105ba 0x1a1c1ca834b07e6 0x34c45746958d2a))) (q (q (w 0xab45e78c109a37 0x1932608c2031656 0xa34156464d842e 0xadc6084d1d850e) (w 0x2a0613b8a809a3f 0x93a690cbdf04a5 0x7dc60b4d23844a 0x2c1e2508b069a4b)) (q (w 0x992621c2c51885 0xc344e142658cba 0x8b45c1465d8612 0xbbc3ad82f49707) (w 0x349e03a82528eb7 0x62694cbcf0d11 0x95400c4d2b8442 0x7ce03581f31a5b))))))) (q (q (q (q (q (q (w 0x2e60e780b904c9 0x2efa132c2530031 0x129c3924bbf811e 0x34c625385ea9a5f) (w 0x622b6c56d0ab5 0x2f7400c4d339636 0x34de1178c0c9a6b 0x95a69cc9970031)) (q (w 0x4945204d3b811e 0x34f629d852a9483 0x10c64ed84310e79 0x32e269fc1f704a9) (w 0x54a65cc1f10016 0x12a45204d418016 0x350e1d3855a9483 0x2aba6a2c1d30559))) (q (q (w 0x135c5494d4789ae 0xe3453544d7955e 0x34be69787329a93 0x5ea615cc2b0f31) (w 0x32e417a4d4b8942 0x190c56e4d4d8dfe 0x20f409687669a9f 0x305e0ff8c169aa3)) (q (w 0x354e3af85b90eed 0x14926aac3030171 0x5e26abc3310656 0x140ab4d5980ca) (w 0x357609b87e89ab7 0x35626afc06702e9 0x3340ba4d59862a 0xc4c0bb4d61897e)))) (q (q (q (w 0x24046a24d638196 0x84e10982b29a8b 0x22726b2c00506bd 0x18ac06f489d8592) (w 0x19a4339867e8c57 0x31da33fc63b1146 0x2926b3c2c504d2 0x6b43894d6980ba)) (q (w 0x1b0c10381d89ad7 0x16fc2de8c189adb 0x1234496848a9833 0x35be2538884925b) (w 0x2f426b8c00d0d09 0x211a6b9c30d0612 0x33408d4d758ac2 0x2c00386909aef))) (q (q (w 0x1e5c2db87909af3 0x63e09e818e9af7 0x1a1a6bec1ad0ecd 0x129c42b4d7f8946) (w 0x90c0ba4d819116 0x84c08c4243862e 0x12a423e42138592 0x36164a285e69b07)) (q (w 0x1c00585bd0d11 0x16f43bf4d879386 0x1fe26c5c7951b13 0x1ff26c6c5bd0b76) (w 0x1ac2663cd8d198e 0x24d456e4d4f9a9e 0x16e43f84d8f8952 0x23dc3cc4d9190b6))))) (q (q (q (q (w 0x16e44484d939032 0x353c57b4d959002 0x365e2dd887e9a9f 0x1dfa6ccc1a114c1) (w 0x16e440b4d9b9832 0x6bc39b4d9d8fd2 0x16fc3a64d9f834e 0x1c3d84da18e7a)) (q (w 0x118c4254da38016 0x214c6d14da58e8a 0x369e23188169b47 0x2d5a665c7291995) (w 0x1cfa6d4c92b0482 0x12cc4264da79b4e 0xfdc6d24dab8ece 0x17b26d2c4e509ce))) (q (q (w 0x28aa6d6c84d1aea 0xa45894daf803e 0x2bca6d8c2b308b2 0xefc02d4db393a6) (w 0x364e6c9885c9b6b 0x115a6dbc52308b1 0xd0c2404db98fb6 0x36f607981d89b77)) (q (w 0x36fe2da85b71101 0x1cc26e0c5bb1119 0x37163978dc38b6a 0x36e61ab8b8b1b71) (w 0x252a526c3a51499 0x16ac4ee85651a0e 0x2e2c4f087db11b2 0x341e630851306ae)))) (q (q (q (w 0x305a6dcc5131b71 0xd2457f4c1783ce 0x36fc6e0888295ff 0x371e28685249b83) (w 0x372642285bb1091 0x74a6e5c35708ad 0x373600581f1000e 0x29063b88a4110a9)) (q (w 0x114c22c83710901 0x238e19688e29b9f 0x2c5a6e8c357140a 0x238c1f54dd386a6) (w 0x45c21d89a291c7 0x268e0758c7708a6 0x375653088af0ed1 0x21ba6bcc76f1af1))) (q (q (w 0x52c0ca4dd78b6e 0xf1c1234dd980e6 0x121a123c5710ade 0x3c40cb448780e6) (w 0x16dc42d456f97ee 0x21c3ce4bf790aa 0x52c4d28cd29bb7 0x16dc4444ddd8846)) (q (w 0x37862c585289bbf 0xea6f1c04f12e5 0xee05180a906f6 0x3c40c98de3032d) (w 0x378e043819886f7 0x32da6f2c091137d 0x14344674cb781ca 0x28a60d98a28919f)))))) (q (q (q (q (q (w 0x3272454c2671151 0x14145734c9d81e2 0xe460e683908a0b 0x159a0e8c1d10b2d) (w 0x27e446345678a0e 0xfe0d0803e8b2f 0x7420e7c1cf13a1 0x6846c741d18a12)) (q (w 0x274607681d4918f 0x2c4a120c2411971 0x25ca573cb0f18a2 0x64c0cb804f194a) (w 0x15844324c5181e2 0x363e0968778994b 0x31b20cec19d14c1 0x4b442a4de7848a))) (q (q (w 0x7dc4bb4de98ee2 0x37b61018c609bd7 0x1c1611787051795 0x37be10189a11821) (w 0x2b7a6f8c5b71109 0x2c5a6f9c32b0676 0x8641704b178692 0x37de11282529beb)) (q (w 0x24ec16f890f0389 0x285c543490f9192 0x34926fcc4230c72 0x8546834d2583ce) (w 0x341e4f08b6b1b72 0x36e6180812305bd 0x25cc0278be71675 0x3c40c98197009e)))) (q (q (q (w 0x30a46f082b497cf 0x2cec5bc820706ba 0x64c09e819712e6 0xd1a628c0f118a2) (w 0x2f3c6de4b3d967a 0x2f9e6288be69bc3 0x346a59bc45b166d 0x1ea45794c518c86)) (q (w 0x1046208824e9a37 0x12a4557893d1845 0x308a6fec12d1bf7 0x30a42954dff825a) (w 0xcdc1978df29c03 0x380e55683e89be7 0x32cc1298b1b17fd 0x381603a8b2497ff))) (q (q (w 0xc62703c1d518d9 0x1cfa704c1e103c6 0x22a43124e0b835e 0x38361368a990d86) (w 0x65a707c4dd0c0d 0x66c0718e1197be 0x38562db86849c27 0x351270bc0eb12e5)) (q (w 0x386667181d918f2 0x34c253bc07f14ed 0x2cca70dc4a716b6 0x2f845b64e1d966a) (w 0x53c0278d4103ee 0x23bc17a830b061e 0x352a6a0c26d045a 0x50c3ab40c18182))))) (q (q (q (q (w 0x38c3414d4b8292 0x388609f86909c3f 0x139430a83fb1afd 0x35fe23180d509d2) (w 0x1ce43418e1f0325 0x388e22d84529c3f 0x64712c0851211 0xbd41368dc09c4f)) (q (w 0xbdc0604e29845a 0x17418f810109ca 0xb0431786730d6a 0x1d3431e88a311d2) (w 0x34c0758a41030a 0x109c07b8dce8183 0x1a9431681f501be 0x4c05b86150006))) (q (q (w 0x105432188af11ee 0x13742728a730d82 0x24e430b4427826e 0xfec3398a418d0e) (w 0xfee0c28a911146 0x14d449c85a10ba1 0x1bac332867b0df6 0x35fc30486c10d72)) (q (w 0xb041fd80d501ae 0xd400543fb826e 0x1740de8d590146 0x1d429ac86f0e56) (w 0xfec3a68d6711d2 0x129425484a30ee2 0x4dc06084270942 0xf42f2829910aa)))) (q (q (q (w 0x20a43dc85b51b7e 0x49a060c5b710da 0x1284262874d1336 0x108c669849b01d6) (w 0x188c30843fb90de 0x2abc17c801300e2 0x1ad418f88af11ee 0x1ac449d867b0c86)) (q (w 0x1caa038c1370916 0x12a43b8853500ea 0x388c20a80710942 0x173445580eb1ace) (w 0x21b41fd88550182 0x23cc2db8d7b0f72 0x38a401e84dd1b7e 0xfee1188cf08183))) (q (q (w 0x647078e270181 0x1540068d328183 0x1ce2060c0c10a6b 0x30470a45a19c2e) (w 0x17460ea82f48183 0x35140ef81e31931 0x188e6f985a18b42 0x1ae60d681a70ead)) (q (w 0x126a375c1a70f0d 0x69c3c846fb898a 0x193c474c5b71157 0x6bc70f4c998336) (w 0x640cd8c99034e 0x6bc39a4c998182 0x23a4709813d035a 0x640608c991c2a)))))))) (q (q (q (q (q (q (q (w 0x32660d3868291d3 0x49a678c0370149 0x23a43f24d7f85f6 0x23a43598e291b7f) (w 0x383e144817a9be7 0x34c36086431161 0x20d43e2842709ca 0x384e3cb885b102e)) (q (w 0xd1c49d839b1579 0x105420f83510916 0x2dfa55ec45308ae 0x2af40698a4b1756) (w 0x20dc43c8e1308b6 0x205c3cb8137007a 0x2b6c6374abd90b6 0x33fc0fb82230d86))) (q (q (w 0x129c4488bcf04a6 0xa640448909157a 0x16ec6e08df31b7e 0x220e474885b1106) (w 0x34c49d8b671625 0xfdc5578b7f0d6a 0x16c1188888957b 0x10542478385071a)) (q (w 0x1cc449d8b1300ba 0x13a454886b501a6 0x11845204e139096 0x2a41b7835e9483) (w 0x1d4c07581bd08ae 0x19cc398805d1482 0x21dc41a87c51146 0x3542324a4188b6)))) (q (q (q (w 0xcd434386a70c2a 0x1bc22b835f06c2 0x290445888f701a6 0x20d43e28e1308b6) (w 0x12941fb803d10ee 0x2af425487770946 0x1e5c441884b026e 0x37cc40b8dbf1c4a)) (q (w 0x1cc2232c8e910b6 0x36fc23286a780ea 0x13143bb446591d2 0x28dc5bf85b30246) (w 0x1b0c1fb8b1d176e 0xe8c1d384a11096 0x334c501849b01a6 0x38943cb84650846))) (q (q (w 0x205c6df88791b82 0x23a435988e91be6 0x13c12987e488cb 0x1196474846500aa) (w 0x220e02a804f04a5 0x119647484650d65 0x1aca458c1490d65 0x1ddc39887971452)) (q (w 0x23a423281ad034e 0xcfc21a8c5a88cb 0x16456b48e9884a 0x23a64748b129483) (w 0x129c56bc2fd06cd 0x109c62886c098b7 0x383470c4c5189ca 0x16dc56b88849b7f))))) (q (q (q (q (w 0x52c5f94ad791e6 0x2b5c6b788549be7 0x6bc3884ad78b6e 0x1ae40a18c989adf) (w 0x384e0d686909c1b 0x1e3a70ac7a909a1 0xbf46894e17834e 0x235c16f4e1f8cd2)) (q (w 0x235e33c866b063e 0x3252714c2011a09 0x109450c4e2b98f2 0x30a41584b5996b2) (w 0x30a65b5858b0a56 0xbd270ec0911c39 0x107c4fe4e2d845a 0x2afa1fec3fd12a2))) (q (q (w 0x1ca44a849fd8112 0xe7c24c4729880a 0x38be21d8114957f 0xf8e195832d07c5) (w 0x38c6197832b08a1 0x351415a80e305ad 0x78c0ef81d31202 0x38d622484989c67)) (q (w 0xf3a3edcdc70fb5 0x7645b543cf810e 0x311a6e3c35715e2 0x5244b64abf957e) (w 0x201a4b6cc3b04da 0x30ee3c387671b72 0x1f4a71bc41d12a1 0x193460b47d3966a)))) (q (q (q (w 0xcb41cb8a16966b 0x1b3e10c86ce982f 0x29a2354c0d30d51 0x20dc1a34e3981a6) (w 0x38ee237846d10f2 0x341c4a583a10a01 0x38f62378e309a0f 0x1ea4579879b1621)) (q (w 0x2c7e0778b1e9c7f 0x29da720c1bb0e61 0x10846234e4381ca 0x6a43894e458686) (w 0x381e0f08e069c8f 0x39260e981df18c1 0x2dba703c1d91c0d 0x1532725c8931c62))) (q (q (w 0x323c40c4e4d8ac2 0x1a22727c7611026 0xcbc5824e518296 0x47416f4e538662) (w 0x395e0a48a2e9cab 0x342511c14b1445 0x34608a8119051e 0x217272cce470e21)) (q (w 0x396e445884d1846 0xea26c7cd8f10b9 0x270442b43a9877e 0x397e15d87109cbb) (w 0x263c72d848b1cb9 0x193c00c4e6192c6 0x1bc428489f09cc7 0x10ae2f5842b03ea)))))) (q (q (q (q (q (w 0x27c6011801f08ad 0x1e4c3ab856118a9 0x10aa62ac7890f0e 0x330c3d84e65817a) (w 0x3cc34186bf0f5a 0x67c3894e6781a6 0x39ae09b848a9cd3 0x39b642585b71089)) (q (w 0x1aae45786ab1cd5 0x2702737c5b710a9 0x27c41af4e7185fa 0x39ce078890908ae) (w 0x2192375c6eb107d 0x68c3a44e75834e 0x1c8c72187449cef 0x6433d831f0576))) (q (q (w 0x1fbc17e8dad0e1a 0x39ee05a86589cf3 0x22bc16f8277053e 0x19ec321861d063e) (w 0x4dc17e8dad0e1a 0x39f63c38841107a 0x2b344a2c9451381 0x2194660878b05fa)) (q (w 0x1abc46b4e7f909e 0x69c3c44e8181a6 0x39d673a87929d07 0x1eb4731c13d1cc5) (w 0x24de49b80989d0b 0x308a333c6671845 0x68c39a4945928a 0x3a260d78da09d0f)))) (q (q (q (w 0x6bc3a28bdb1d09 0x24bc272819b0e46 0x213417e8dad0e16 0x1adc4b18e709d0b) (w 0x3972745c4e51ce3 0x2d243854e8d85fa 0x3a3e74683f71693 0x39f2748c1b30e65)) (q (w 0x10aa73ec84d0dd6 0x22bc73582fd016e 0x258c74587930f7a 0x1adc33d86431276) (w 0x10ae27286c10d6a 0xbf41fb8b491381 0x1374747842b1cea 0x236e46d88888857))) (q (q (w 0x13ec1e587a909b1 0x3644534b4996ee 0x142c62b4e9399be 0x25664ac87a698af) (w 0x3a5619e833f09a1 0x1afa04bc9f1012d 0x6bc514874f17b6 0x35bc3934e978e5a)) (q (w 0x65c0778b329adf 0x65c09e80969d33 0x66c6b780e50326 0x3a6e2df8884812f) (w 0x3a7641f83671095 0x3a7e3c885bf0efd 0x19ec04c861d1a31 0x3a8e741884e9d43))))) (q (q (q (q (w 0x2ddc27d83cb1c29 0x19d446489589c2b 0x2f3c31149598ce6 0x308a752c203165a) (w 0x21944c08cc31d02 0x105c7354e81826e 0x13dc68d4ea7826e 0x3aa62df87f09a37)) (q (w 0x1c8a755c2fd1b59 0x16e43f78be70376 0x3ab616c87871096 0x1c6c757c5b90e61) (w 0x3ac42778be69d63 0x269459e4eb385b2 0x131c2648b6e967b 0x10546a989a508a2))) (q (q (w 0xe342b08b091552 0x2dbe25082fd11b6 0xb6475981bb17cd 0x3ad67568b6f1d67) (w 0xbf458484151679 0x31543c984c70992 0x31562508ead1d6a 0x196422082750b65)) (q (w 0x96405e84150b22 0x187449d82df1cd6 0xbf42dc870d0e06 0x1284420884b1d56) (w 0x762756c1370af2 0x6467a8203179e 0x3ab45b78b2d1d6b 0x313c1af4b6f98aa)))) (q (q (q (w 0x3c422b8c031ce6 0x27c409e8e32989f 0x313c0da81970326 0x1f1c2f54c4f81e2) (w 0x187438182fd05be 0x4dc73586b11276 0x10544508c4f1af6 0x2dbc36187a915e6)) (q (w 0xac23e3c2d90942 0x6415b80d30406 0x67c52a8a6104b2 0xbf465e876905be) (w 0x68c16080988563 0xd4c22b80eb0e8e 0x3acc3c482b10fc2 0x18746c885b710aa))) (q (q (w 0x216c386867b0c86 0x12843e388531d1a 0x66c5f387ee8563 0x212c7368e9d0b72) (w 0xbf416c85791cfa 0x26241a48bea8f8f 0x270420a870308a2 0x236c5b7c3f71612)) (q (w 0x316c3934c559302 0x2f9c0cd81b30e62 0x27c40cb4be785b2 0x3a761af8c5b82c2) (w 0x3c422b8be71ce6 0x2f9e17e84a118aa 0x1e5c2b083f715c5 0x1adc5574ae38f26))))))) (q (q (q (q (q (q (w 0x3ab670f81a718ab 0x2f9c73f842b15c6 0x3a5426a85790f8e 0x172c0c047c78942) (w 0x215c74787090c32 0x213c41e8e8d10b6 0xac625082b10f8e 0x1f1e20a838514ad)) (q (w 0x67c59c85c90131 0x313c3588c330cf6 0x22843b88415038a 0x12846018b49150e) (w 0x2b8e15885b705b2 0x2cf4563855f0f8d 0x22ba3e3c4a116ee 0x114c06980eb19c2))) (q (q (w 0x190c49d848b082a 0x21b42cd870d0e06 0x30cc09b87b91052 0x21bc3f08c4f06c2) (w 0xb6425087c71142 0x16dc57184c70992 0xb0a2cdc2fd0562 0x2640ae86f101f2)) (q (w 0x18dc381819f1baa 0x1ac449d87970c86 0xa644ac81c5189e 0x2a1c450812d082a) (w 0x12846018b490eee 0x166c17e82b105b2 0x19ac30d88ae81f3 0x9643a982df0346)))) (q (q (q (w 0x114c2c880d301d6 0x39ec4574637826e 0x110c0b7824895c7 0x227408a8c4318de) (w 0x1cc43a980eb006e 0x9e4571819b0346 0x864321861d05be 0x10547358ea70d62)) (q (w 0x21dc2bc85950c6e 0x4dc14c88790fc2 0x123231bc4a105fa 0x187449d82e11542) (w 0x18dc2f5870d0e06 0x4dc17e84a10abe 0x22bc0d187528c6f 0x105422980d301d6))) (q (q (w 0x1c0c321893b0916 0x4dc31b85ed0e1a 0x1f1c4508c4f0f2e 0xbf407c84c70992) (w 0xac416c84a10b36 0x22ac2b7872a81f3 0x16dc4318ad70336 0x11922cdc2d91142)) (q (w 0x18de73980f118b6 0x228431b8ead0f2d 0x38542cd88691096 0x128407c84d51d2a) (w 0x80c00c40f98562 0x215471f8b710b37 0x214c4838d910b6e 0x3e615880f910b6))))) (q (q (q (q (w 0x33740ca80511c0d 0x18de30280f88563 0x2d2c35084610e89 0x2f420a84290716) (w 0x15e416f848b091a 0x24943a2438b9082 0x2645ae87c78336 0x39e415d87c6920f)) (q (w 0x20fc4838ac30162 0x64755870d0cf6 0x187449d838b023a 0x3aac742870d0e06) (w 0xb7a1c5c83f108e 0x1adc30e8e611cca 0x2abc48f8aaf0d82 0x1ef44328e970f8f))) (q (q (w 0x241e2bc8959128a 0x278c07884f71609 0x1c0c20a89b308a6 0xb641c689c11612) (w 0x1cb45ef88cc923f 0x47448f8aa18032 0xbf41c5c38b120e 0x69c4ac87c6920f)) (q (w 0x15e43de8793026e 0x6041a4847e8f8f 0x26cc30c8beb0a92 0xfdc38187091312) (w 0x11fe1c689c10ac2 0x241c73f8e7d0f8e 0x18dc26a8e1505fa 0x1fba2a4c5790942)))) (q (q (q (w 0x1fea384c8450b7e 0x308a483c87f0b7e 0x115a48fc5611b0a 0x2b0e0788e731d3a) (w 0x122a56bc1b30e55 0x2b5c158811d082e 0x2c42ad85bf0432 0xf2c20a84a10716)) (q (w 0x2a1c21b84d1077e 0x18dc26a8e951586 0x2a2158c2fd0a92 0x1d140de811702de) (w 0x34c07d872307da 0x139427382b700d6 0x1adc04c88f9115e 0x4dc70f89590c76))) (q (q (w 0x20fc3c386eb05fa 0x2dbc3e3438b8942 0xb3463b44179cfe 0x2abc75086c08f8f) (w 0x1e2c60c87c71b3e 0x162c7538d9b0f1a 0xefc2ad85570432 0x105421b84d10796)) (q (w 0x15e42508417150e 0xe2c74a854901f2 0xbf431b84d50562 0xac63348d1281f3) (w 0x16fc38d438b8c76 0x3940c787b0882f 0x2abc7418b531726 0x3a34385892f0e4a)))))) (q (q (q (q (q (w 0x18dc26a884f1c2a 0x63e07c883d0942 0x34642a4c2190ab5 0x18744b180991d1a) (w 0x1b0435b85bf0cf6 0x1e3617e885109ce 0x115c1af89f10ad1 0x3a0c3928b5301ca)) (q (w 0xf2c1e6878d0336 0x10dc3cd84d1078a 0x214c2bc84a1150e 0xfdc74a818f10aa) (w 0x3e441e8637109e 0x34c0c5879881f3 0x265c15a806b1252 0x36520c7cb2d0406))) (q (q (w 0x9640c785698c0a 0x187410c82df0032 0xe343588ce70c86 0x363c4cc888b1cb6) (w 0x213442e84a11692 0x68c355418f81f2 0x3ac07887550f32 0x105422b856901a6)) (q (w 0x13243f08b3d06a6 0x21f4250818f098e 0x2b320c7c0f910ba 0x1e622b4c1a715d2) (w 0x222c1c685691d22 0x2174435884d07ee 0x64407287548c6f 0x1ccc5578073035e)))) (q (q (q (w 0x4f431b86290d6a 0x15a43cc8b93128e 0x38541fb888b071a 0x12840c784d510d6) (w 0x63e07c885d109a 0x224231bcbf50031 0x63c30288850b6e 0x16fc400478d81f2)) (q (w 0x1e62494c8851586 0xfdc20a892915d6 0x135474a886b150e 0x213442e84a10f1a) (w 0x13ac07cc18f01f2 0x1e364b18e8c831f 0x21e2494c19f1d0d 0x10ac73f4ad79bae))) (q (q (w 0x2b8e2c582b48857 0x188c59d8ba70042 0x2bae0c7860695d3 0x2d6a59cce8f109d) (w 0x20fc3a28eab035e 0x6cc03f87be96a7 0x1efe3938865128a 0x1b0433d82bb16b9)) (q (w 0x11fc3a783f709c6 0x177c65880b10f7e 0x10ac59c82fd0032 0x3854575847716a6) (w 0x135422d85790942 0x2a8a5adc18f01f2 0x2a8e3c386eb1c3e 0x1efe17e87bf0031))))) (q (q (q (q (w 0x66c6b7856f1d11 0x33b40b08aa096df 0x2dbc74589070bbe 0x11dc22d84a10032) (w 0x2d6c5a984d50f7e 0x116c0c78aeb08ee 0x2d4c59c84a101f2 0x11dc0c7845b0942)) (q (w 0x20f23dfc0f915d6 0x1e4a550c83f1546 0x10ac5504aa39682 0x116c2bc84a10f7e) (w 0x2c2215c0f9031e 0x177c11885bf18d6 0x1efe43180190ab6 0x2a8603f8a291d31))) (q (q (w 0x2ce60cd8d6f0032 0x2d0616e829b1a31 0x19ec30e80990a92 0x13945af86c10a12) (w 0x128459c854985fa 0x31aa59cc47708b6 0x2d4e2ad85df0462 0x3c44848161032d)) (q (w 0x15e459c87be96df 0x2d6c575842b09aa 0x63c26883cb077e 0x623dfc0f9087a) (w 0x32ac7034b3996a6 0x26415b80191226 0x68c74989590fe6 0x1e2c3a482fd026e)))) (q (q (q (w 0x13441e584a1109e 0x15224acc477087a 0x128422d83bf0796 0x10ac3df89591b3e) (w 0x13442bc8aeb08ee 0x10ae07c843d031e 0x20f22a4c0350159 0xe344f147bf87ee)) (q (w 0x2d4e754885492b3 0x29c60d38a711599 0xaec080842d03e9 0x185440080d30d4a) (w 0xd2400a890908b2 0x105452c889700d6 0x4dc09c84890f32 0x396c1c6811d0276))) (q (q (w 0x20e43e485791116 0x1b04318885d109a 0x139435a893b1312 0x116c23b8755035e) (w 0x2c9c00c442d8942 0x4dc55e806b0c63 0x217459c87991b26 0x1b043218e95088e)) (q (w 0x16fc40081af09ca 0x11dc3aa82d9109a 0x3854442845b0942 0x13441e58aeb085a) (w 0x3e443e886b087a 0x2c1207cc42b031e 0x1dda0c7c45301e2 0x266c17d842b8b6e))))))))) (q (q (q (q (q (q (q (q (w 0x10b645082d911ae 0x3e255ec48b0d5e 0x1aac3c34acd8c06 0x34c2164aeb907a) (w 0x10b624586ab0d5e 0x23d243fcddf10fd 0x37fc46d48f586aa 0x2ce649d8d911aa6)) (q (w 0x2d6e4c081ad1aa5 0x3c40aa8d6508ad 0x1ac5854be79ce6 0x3c45b7838d08ae) (w 0x2fdc25088a110fe 0x389402a89969617 0x1eb400c897112b6 0x37f44c049719726))) (q (q (w 0x33d260ccd5311b6 0x235a571c20315c6 0x36943b58c4385f6 0x122c49d86af0d6a) (w 0x7240398909023a 0x114c1bd8623082a 0x7265c98c1901e2 0x3064311cae30031)) (q (w 0x25c40e48b4b01ca 0x2d2c07286228393 0xbec09387471b22 0x72442d8769109e) (w 0xdee5c9837a8393 0x7260e4819b16b6 0xcf44b8cbe71141 0x72436186d909a6)))) (q (q (q (w 0x2b3416c80f90942 0x115c078895a8393 0x2f9e4218b4d06a6 0xe34325c64b155d) (w 0x188a627c8db1302 0x2cf42508c4f01e2 0x1d4a311c4cf099a 0x115c07287e70b72)) (q (w 0x1a6c27188970692 0x122431486ad0d6a 0x26041fb838d035e 0x188c0cd837b11b6) (w 0x133459e84150942 0x3642311cbe7099e 0x2d341a9845701e2 0x724566862310a6))) (q (q (w 0x2c2c736462381f2 0x1b0c0c784150392 0x1c20c7c2d90c46 0xf420a84270b9a) (w 0x2cb407587ad08a6 0x39b44ad85b90e8a 0x1e1c37582fb024e 0x206c3d5884b0ece)) (q (w 0x1c62bc883f1082 0x1dac3c582fb1d01 0x22246bf874e8393 0x1ad449d8c230ee6) (w 0x10545fd44279b4a 0x72421380eb08a6 0x1e2a0e4cccd1832 0x109e35c876b033e))))) (q (q (q (q (w 0x1c621381c900e1 0x24bc06988d71b21 0x32f41fb8aaf16fe 0x1da4427878905f6) (w 0x12842138071107a 0x330a038c18f159a 0x21943c58b4d1ba6 0x7262508861107e)) (q (w 0x210c5758dd31699 0x39ac55146238942 0x10540e4862317f2 0x3e426784cd167a) (w 0x225c43141c98942 0x1a6c1a488990b6e 0x308c06986ad08ae 0x21fc09b838d1986))) (q (q (w 0x12840e48e6d1af6 0xd4c44a87488393 0x26043c58b4d0346 0x69c4b244cd90c2) (w 0x2d341a9845701d6 0x13362668e171b3e 0x188e6bd81a7116d 0x2b3407c81c9099a)) (q (w 0x62038c071031e 0x36442db88551d4a 0x1c6566807110b6 0x1abc39b80eb11ad) (w 0x259417d8c23024e 0x33343ab87970f26 0x63e0d38d7a824f 0x2dda0e4c9950031)))) (q (q (q (w 0x34c35544cd8bea 0x2cf41a9841508ae 0x10ac6f4422b8456 0x114c20a8abd025a) (w 0x128426688a101e2 0xd1a215c07101f2 0x143c1e586d90456 0x3e42508b7709f6)) (q (w 0x30c1c383688457 0x18cc245848d02ba 0xc7c33986751276 0x1dc44cd874d0582) (w 0x1f9e16c85b710da 0x18cc0ae80c306d1 0x3754525863b070e 0x10b420a845301a6))) (q (q (w 0x21dc3a9877705f6 0x3ac1b085790fce 0x10b420a8453150e 0x8ac4508d7b1cda) (w 0x1c4250842b199a 0x1c426688d28187 0x30c07c84cb10d2 0xf2c36c84d28187)) (q (w 0x213a0aecb7709f6 0x30e07c80c30c06 0x25c2115c33d1619 0x1c40ae822b05b2) (w 0xda606184dd01f2 0x2fdc666842d1af5 0x8ac543841506d2 0x1c407c84a102ba)))))) (q (q (q (q (q (w 0x163a1b4c0c309ba 0x7bc285851104de 0x3e2215cac3169a 0x3cc5c7442d899a) (w 0x2b5c5a684650c67 0x3e41b4842d1142 0x2dfa061c0c300e2 0x180c45b436987ee)) (q (w 0x10b603880f9099a 0x1ae4266822b12e1 0xb6407c80710186 0x10aa35cc42d09ba) (w 0x2d342878e1716ee 0x59408a87388857 0x115c0c9837506aa 0x66c04b8a29196e))) (q (q (w 0x2f7c4918d6e812f 0x66c0d780971542 0x1ae416c842b09ba 0x3e403880c3085a) (w 0x30c21684cd031e 0x1fca038c0f900e2 0x93c00c40978b7e 0x3e430080708187)) (q (w 0x139459c86b480e3 0x33120c7cb5b12b6 0x644318ce70406 0x16dc660812d05f6) (w 0x21a4432876b1302 0x10ae03884eb0942 0xbec272892f11ad 0x10b66a887671afa)))) (q (q (q (w 0x1ae643f8b4315cd 0x2b8c088808515d1 0x1ad449d86b91656 0x116c53b8bb109c6) (w 0x1ef4628411181d6 0x24ec65f8c2300da 0x1b0435a83270c86 0x33342728a73024e)) (q (w 0xb642bc8111084e 0x63c075842d0532 0x1284215801908b6 0x13ac21e822b0902) (w 0x89437f411180e2 0x39c6b384f90ab6 0x22dc45084650032 0x8ac240811102ba))) (q (q (w 0x134c1df83cb068a 0x1c421e80f909d6 0xacc10080c08223 0xaf43f880eb1656) (w 0x6433d831f056e 0x6b417d84e50d82 0x44442d884f0ed2 0x1284275822b0902)) (q (w 0x306038843d08b6 0x26042db81c910c5 0x2d341be837110d2 0x304265807110c2) (w 0x7342a7411181f2 0x4e4329860d0836 0xc8c00a868b0276 0x26cc44b8b451846))))) (q (q (q (q (w 0x138c35a89891276 0x144c1c683f714b2 0x49e45088db12b6 0x35ea09cc1c91cd9) (w 0x11941c6802b14e2 0x4e400c899510fe 0xdf41bf8371024e 0x15e4250848106c2)) (q (w 0x1f6a093c43d08b6 0x142c4d28ad70892 0x132c0388127117a 0x44407c80c1099e) (w 0x35ec0158018824f 0x1ad420a893b1cd6 0xfdc07984e3141e 0x30b44508e6d08ca))) (q (q (w 0x12041a0837f06e2 0xae21e845b0942 0x22f42878b7715ad 0x1c408881270056) (w 0x3e406084cf0996 0x644ca8d908057 0xdf41b885b710aa 0xac429885b169a)) (q (w 0xae03880f90182 0x241c3848b430b19 0x4b448740718d86 0xac30080f88183) (w 0x19a417d82de8057 0x34c3a1819d0c76 0x1a44718897b08e2 0x3419c833b09a6)))) (q (q (q (w 0x1e1409b82590012 0x134207cc82118e6 0xce419d8ce31c7a 0x115422d8a708223) (w 0xcbc0048c991cce 0x31cc3c2800d0656 0x2084417838d104a 0x17ec2658557103a)) (q (w 0x164c2c680f90222 0xcc4197832d1ca6 0xae25082d90056 0x26cc57984f712b1) (w 0x2c24381841501f3 0x20643b083051c9e 0x354a093c8071026 0x258c6ca88db191e))) (q (q (w 0x4e6218831f0cea 0x6a439c8e570e21 0x352c5178e468277 0x5fc09d87350d22) (w 0x1cdc0d487568277 0x65c03c8e58831f 0x63a09dc13b01de 0xc144a3418f9252)) (q (w 0xbdc57c8bfd1c42 0xdee1bd8b930272 0xdfe6a983051b29 0x29b209cc4a10272) (w 0x25ac10189f51a3a 0x2cb41368e19046e 0xac0938c030272 0x10ae26a84eb0942))))))) (q (q (q (q (q (q (w 0x29f43128a5d1c31 0x4e41368e2b1b7e 0xac093842b0d86 0x4ec0c741398942) (w 0x49c26a84ef0272 0x251209cc4a10056 0x251c35f87ad060a 0x27c408e81491c42)) (q (w 0x6e40728b290326 0x13bc26a41b988e2 0x36544a288da8857 0x4946a9442d92b6) (w 0xdfe1bf8965085a 0x148c486442d8942 0x9b407582b508ae 0x13540dc8471085a))) (q (q (w 0x31e44d1442d8942 0x10ac21686c31142 0xac093813908e2 0x2592093c4a109aa) (w 0x323a09ccd53033e 0x20643b08959138a 0x301a216c8071026 0x6e41bf437b86f6)) (q (w 0x2d2c09d41b986f6 0x339421581b90272 0x119c54384f7085a 0x49c21b84410f52) (w 0x1354601802b0942 0x4e621b870e824f 0x49c5a4802b11e5 0x6e64be82368277)))) (q (q (q (w 0x13641e583bf0276 0x13540938b490272 0x67c3bc41279806 0xc7c68f8d908277) (w 0x19ec26a8c03046e 0x1da41828e5d0e1a 0x64a11bc4a110ba 0x1d1c59480e512ea)) (q (w 0xdee0cf81a90f12 0x10ac1bd82371cdd 0x216c015880909aa 0x6e211bc1270ed2) (w 0x4e426c83cb077e 0x49c40482371692 0x49e26a8c030056 0x25ca09cce9b1001))) (q (q (w 0x49a0dcc0f112da 0x16a093c4d50c0a 0x88437f4237810a 0x2a345bc437b84d6) (w 0xbc41bd82ee86ff 0x28741168bd686f7 0x2db40758c791c32 0x9b41018bf5056a)) (q (w 0x10b61028a1e8857 0x11560a181d51635 0x135610380f31455 0x23bc376805503a9) (w 0x25e04b886289b3 0x1c0c4ac81d10bcd 0x1224356893b13e6 0x2cf20e8c561071a))))) (q (q (q (q (w 0x13e626384c918f6 0x1b7438185cf0301 0x158436a89b3125e 0x346c4ac45cf87ee) (w 0x105427c880b0b9e 0x204c40c881703a2 0x144c250880f100e 0x2e4c32781d889f3)) (q (w 0x27cc4ac45cf827e 0x236c1c684890d5a 0x128427b895b1b2a 0x9f45c145fb882a) (w 0xd4c5b88af103f6 0x21e213ec4eb0fc2 0x365413e887103a2 0x2cf420a85fb12b6))) (q (q (w 0x144c250842b09d6 0x74600c84c9098e 0x181a13ecb8303b1 0xac09384f903a2) (w 0x24bc18e8aae83a3 0x1b1c4f1431d8daa 0xe3423f8303063a 0x204c40688191016)) (q (w 0x13e628987a3100e 0x2e4c2e7816d04f9 0xae409a83908b9f 0x26cc18f81850a96) (w 0x1c34381867b0c86 0x34c13e82f71b5a 0x210427b84531596 0xe464268d75108e)))) (q (q (q (w 0x177429d82971975 0xd7447f81650442 0x152e13e82ef05da 0xbd438182190c15) (w 0x152c17b816b1b5a 0x1e1c1c8858b0b0e 0x211c6ba87ef0dd6 0x13e42e784f7109a)) (q (w 0xe4625085790c0a 0x152e4358d0f10c9 0x17ee3218d110311 0x1e4c557860b8d82) (w 0x46a325c64b071a 0x23f46cf82d1006a 0x5b463e854b0c96 0x148c17b8171061a))) (q (q (w 0x2b2c22880d304fa 0x181425081dd08a6 0x31f22a5c5cf09ee 0x8842ee853b052e) (w 0xbb41ae88ff02ca 0x161c2c5827d05de 0x14ec65081d88b9f 0xbd465c822d1422)) (q (w 0x173c0b58309061a 0xe422e7c50b0b16 0x181427c85cf0a96 0x23fa1c8c4a10af2) (w 0x4fc11b454b86ba 0xb9456a800a846f 0x152c13e81d9061a 0xe442ea85db0b22)))))) (q (q (q (q (q (w 0x13e42e781dd0a16 0x77625085790c0a 0x339410185d716d9 0x181427c85cf03ba) (w 0x34f20eec4a10af2 0x754176427d83f6 0x35321c8cb831202 0xe440b5830d1862)) (q (w 0x2b4c26883451782 0x128427c81dd0f52 0x744302802b0af2 0x50c0ec41d1824e) (w 0x13e61fb83da83bb 0x21aa0e8c1d10031 0x10ac6c845cf994a 0x351a215c8090fae))) (q (q (w 0x14bc09f8a931d06 0x81413e852b06f6 0x192e429839106ba 0x26cc12784f701fd) (w 0x368c38181fb1862 0xbdc184830d1cba 0x1f5c42b85610c96 0x20242158605109e)) (q (w 0x12840e8883d10ba 0x21e207fc1270056 0x3a424041d18b72 0xe4471588a08857) (w 0x49c07f86c311e6 0x29f4450464b8056 0x62329c6c30bfa 0x3fc47986530c96)))) (q (q (q (w 0x4fc5f7464b8056 0x1a2e2df87e88ca7 0x256235ccbdf16dd 0x26244d988970a32) (w 0x1e040d38aaf0d6a 0x128400c868b0d72 0x20644038813071a 0x1ae640886051016)) (q (w 0x192a363c90105e9 0x8b40ea46d98c0a 0x8de11682368e1f 0x194c11b89010ba1) (w 0x1b3c1784237827e 0x247c2f3811d0e06 0x2ee22e8c561071a 0x112c49d80970d6a))) (q (q (w 0x116c361858d00e2 0x1b3e07a8b1280e3 0x11436780110439 0x153420a83270176) (w 0x1c0c17b89b31612 0x165448f85e70ba2 0x4e41c6856100e2 0x22aa008c477120e)) (q (w 0x2fac2bb84e70a2e 0xfdc30c869b0d6a 0x1224356893b0ac2 0x105404b8907071a) (w 0x8dc0088a870272 0x1c241e68e950752 0x1b6436187a909a2 0x3fc325802b0d72))))) (q (q (q (q (w 0x4600c84a1024e 0x13640b5870f05e9 0x64038c26d17ea 0x49c32586b90022) (w 0x3aa2008c0ff0056 0x202442a812700e2 0x1f5c07f802b0022 0x385447940118022)) (q (w 0x23ca05dc02b0022 0x18cc7038cf909f6 0x49c63d87e11b3a 0x2ec0158011101e) (w 0x193c36340bb8032 0x2f2a07fc13f0ca6 0x2ac211bc31f05ee 0x2e0c1768acb0b16))) (q (q (w 0x46a1d4c22f0722 0x1c42c58c070072 0x2e9417a8c7d17ae 0x5ac1848171061a) (w 0xd1c27780ff0752 0x131c2648c57142e 0xe6008822f024e 0x1c61e583bf12f9)) (q (w 0x10dc2208ce51141 0xe470a807109a2 0xe600c80bb0022 0x2ee21b843d150d) (w 0x3fe21b844119c9 0x2042093c6050071 0x385401581718d16 0x621d4c1270022)))) (q (q (q (w 0x13441d4807180e2 0x3a540088e150176 0x36f44b943a9824e 0x162c00c823117ea) (w 0x23b44b944ef950e 0x177c00c82311b7a 0x155c01c83a909de 0x13441df83cb0ab6)) (q (w 0x3a540088e150176 0x18046ce4011824e 0x49e01580110073 0x421d4cbf91b05) (w 0x180c00844cd899a 0x2a940728afe89df 0x116c21e84811516 0x2d6c627838d07ee))) (q (q (w 0x256c6c8898111b6 0x15de277822b0942 0x25922e8c5b910b5 0x260446d8d530752) (w 0x15dc213895b0ba2 0x1dfa1d4c4ef0942 0x24ec23e85778162 0x1fec0d68aaf0d6a)) (q (w 0x1fc43f7875f0fe6 0xea627784a10752 0x2284008860302b9 0x1c4269415d8752) (w 0x21a40d3879680e3 0x1fcc0d3877e8753 0x152c1be837e88fb 0x134e5a680190722)))))))) (q (q (q (q (q (q (q (w 0x1746008831103a2 0xc442e887f709a5 0x2284008815d024e 0x5764be8018824f) (w 0x25f2269c5b90751 0x133c5c185f50756 0x39dc3c543ab8622 0x30843c944cf9b3e)) (q (w 0x9f613e80188ba3 0x49e0088601024d 0x10f41a4841515bd 0x24ec31488970912) (w 0x128455786b51312 0x202c0d68807071a 0x443b086030456 0xac4098809024e))) (q (q (w 0xd4c44a8e0a8457 0x18cc35a846509ce 0x20422f3c3f70c52 0xdf41b885b70392) (w 0x132c5a6880b0bce 0x205c409838d0456 0x12844078809100e 0x8ae09380110056)) (q (w 0x1b0c6de84d512e5 0x17e42f8896b14fa 0x49c008822b04da 0x8ac26688f28457) (w 0x13bc038437d8056 0x49c1be822b01fe 0x1c41d5801880e3 0x1804008822b06fa)))) (q (q (q (w 0x16e43d040118022 0xcbc004800d148e 0x16342d188370662 0xcc419788050222) (w 0x1c52008c02b0022 0x2ec212402b9cd2 0x2232038c011150e 0x1ffa05dc5b90b7a)) (q (w 0x2ec3fe80ff8b6a 0x1f8463d85648223 0x8ae5fa81d4824f 0xad415b8259139d) (w 0x20421bec2031656 0x27e21d5c7710602 0x24fc0e244cd92a6 0x6144578cce838b))) (q (q (w 0x15961cb894a89df 0xffc03b88e11b8d 0x2daa2f3ca051296 0xe84470850115e2) (w 0xd5c4198875072e 0x94612880188be3 0x9429685010aaa 0x142f88b59003e)) (q (w 0xa6466383570176 0x17c6041872e8aab 0x37441cc85010412 0x20cc43a846911c2) (w 0xa6466383570176 0x14c3e143998aaa 0xe9428083570412 0x155441983991b8e))))) (q (q (q (q (w 0x1f8a1ccc299198e 0x331c1cc835714f2 0x27c46e345558532 0x23841ff872e8beb) (w 0x252c05d883310ea 0x17e614c8cc70732 0x28142fc85550be9 0xa6466388330732)) (q (w 0x48408f8d148733 0xae40c281890c22 0xa7c4e7411f853e 0x48c33f8a610542) (w 0x155640a8775133a 0x1cba2fcc1bd0e5d 0xf6a314c795036e 0x17e43ba464b962e))) (q (q (w 0x24bc27384b30bf3 0x1804447819b0cf2 0x2ec302886707ee 0x17e2329c3991092) (w 0x223c0cd865314aa 0x47a2fcc0bb0c02 0x1dd408fc4b3126a 0x21cc2fc872f037a)) (q (w 0x223c0cd87c11062 0x181443383f70c02 0x18a41cc88490176 0x18a653b80188bf3) (w 0x2732329c0e50e5e 0x2641ed881500d6 0x1b0435a867b1312 0xd1c1cf8c128d17)))) (q (q (q (w 0x1dd442c841d0d12 0x139c25084b3094e 0xadc1688d870d16 0xd4c1a4883310ea) (w 0x2ec663801907ee 0x1a2e1cc88490532 0x1a2c2f18ab71a51 0x6422b8b790b62)) (q (w 0x331c23b85e508a6 0x1552345c2990176 0x32c149868912d6 0x1a2c16781170512) (w 0x2ec23b8cc716f2 0xa643298d8b0bf2 0xe646868848822f 0x20540a18c3e8aab))) (q (q (w 0xbdc18282fd0eea 0x1740ba468b9066 0x12cc08f85548d73 0xfdc3e0883110e6) (w 0x221a08fc3991092 0x258c39789c11c0a 0x643458aaf0d6e 0x3a434483991092)) (q (w 0x4140514555822e 0x1cbc02e807502ea 0x12842538859028a 0x1a2c08f87750aaa) (w 0x45c07486890032 0xa643298d8b0bf2 0x47e3028866822f 0x223a08bc0bb022e)))))) (q (q (q (q (q (w 0x2ec08b85558c02 0x362c0d3811e822f 0x2ec14c81170ca6 0x49e25d8126822f) (w 0x1a1a2fcc83310ea 0xed4329c45d08c2 0x337c2748aaf04f6 0x1a6c33986b507b2)) (q (w 0x3640c4863f1146 0xedc32943b587ee 0x337c2748aaf04f6 0x9ee1fb86730d6a) (w 0x2e44e682751b0d 0x61415181cf102a 0x7ec13d88a30cc2 0x331c43a81f304aa))) (q (q (w 0x1ac06c82bb0032 0x367c1da806f00da 0x18144338601111e 0x1f0408b87510176) (w 0xe6442488731062 0xa8a13dc2991b16 0x337c04c81851aaa 0x1a7c33d86430cc6)) (q (w 0x3641ea81f304f6 0xed4037806d0576 0x219c300888f1b3e 0x45c3a880bb0c0a) (w 0x212443988310f82 0x9ee14c8d8b0732 0xc0c0f980b90545 0x198c66f8099030a)))) (q (q (q (w 0xaec06c867b0c86 0x11842588b468173 0x1b042748aaf08ba 0x1bc13d80b90d3e) (w 0x367c1fb83b500da 0x18143008867111e 0x1f0441888731b16 0x212405d85bf0532)) (q (w 0x2e608b87510732 0x1dd409f88cd0e5d 0xaec04c8a55102a 0x7ce05c81170ea2) (w 0x6cc541427b8cf6 0x12cc253877510b2 0x139c13d86c08547 0x1ac05c872f0546))) (q (q (w 0x9ee1cc884907ee 0x9ec44786010175 0x394213dc0bb023e 0xa8e0cb819501de) (w 0xa8c5f881b31339 0x64397807f04a6 0x1d4415d80b9063e 0x52c58342a3822e)) (q (w 0xa646638b930d12 0x13a455780b908b6 0x26241ec8679125e 0xe6442482a30ce6) (w 0x28bc397427b84f6 0x11bc5c986890296 0x331c05d827b10ce 0x47a13dc0b90532))))) (q (q (q (q (w 0x2ea151c84907ee 0x1fc0f943038c0a 0x2abc36080190cf6 0x1cbc300888f094e) (w 0x9ec42c830310ce 0xe6405c82a31092 0x6bc08f40b98176 0x45c3a880bb0172)) (q (w 0xadc60880188173 0x24143f140bb863e 0x47e6538018822f 0x1ff407881170e5d) (w 0x37ac28041178172 0xad450e8c7f0c9a 0x37120f9c2031656 0x80c694427b8c0a))) (q (q (w 0x3ac2388b790032 0x2e43fe86051b82 0xc0e03b83e88547 0x1ff46e082030fc5) (w 0x33a1ccc6050172 0x4740ba81791a3a 0x11540bc43b5830e 0x6417b8815085a)) (q (w 0x228c339831f0132 0x180c033888f076a 0x17e427a8467142e 0x370441988750382) (w 0x45c3ca81a304f6 0x1ff415187510582 0xe64302888d0172 0x288423684e0876b)))) (q (q (q (w 0x62456e80d310b2 0x18146e0883310ea 0x223a1eac1170f2a 0x1e540d18a550c06) (w 0x181444682c1022e 0xf741fa834e88ab 0x1a34424838507b2 0x216430a8d07093a)) (q (w 0x474059812101ae 0x61c0c48add07aa 0x115433988a31312 0x1f0441883b50eea) (w 0x1d440d18dc10a26 0x181408b87950546 0x27c469480188167 0x1ac0598c0f08ce))) (q (q (w 0xe6413d883310ea 0x2cc1cc8d2c8167 0x45e21486a08167 0x139a090c0f30bdd) (w 0x16c213dc3ef094a 0x180415784530516 0xa8e03a872e8517 0xe661db85190775)) (q (w 0x139c1cc86170ca5 0x228c368869b0d6a 0xe661fb863b0c7e 0xf5c1dac5171525) (w 0x1b544d9869d0dba 0x1a1c2b183890a9a 0x6240c2806f0d7a 0x117423083f70732))))))) (q (q (q (q (w 0x15440af88588713 0x227c1f68601111e 0x21d41c488491482 0x219c3e0883110e6) (w 0x15410c88810166 0x21621c4c27500b2 0xfb454881370aa2 0x15443a8a41113e)) (q (w 0x88c5e2838900b2 0x8b440a8231110e 0xa8c5e781f704a6 0x219c6cf80f30d12) (w 0x1e5407587510166 0x1ff460880d301e2 0x15521ccc8330172 0x196c13182dd05fa))) (q (q (w 0x18740c4806f0006 0x2a44360812f0c86 0xe6442483f71182 0x221c5e282750712) (w 0x8b41188223102a 0x2f3c0fb82530432 0xa8c01e87c11062 0x219c6cf80f30d12)) (q (w 0x1e5407587510166 0x2e43fe8c1101e2 0x270213ac0d31066 0x23240bd87030942) (w 0xbf401f82dd0eea 0x221c10c804b00aa 0x180467c8253111e 0x205413982870512)))) (w 0x219c3e0883110e6 0xabc12c84ff0166 0x1ff44198c1104ea 0xfe15189a70172)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(7,9664807046),(8,133605495619790),(11,127242025229758921382625287),(12,174),(21,86871888756769),(25,65289410570967669760229511),(28,139100704653370),(29,50780788066544879878111366),(31,75264561323900889581109279),(33,827043686533867342118183862342),(52,918845935957803149),(56,69521389070625237016051906),(62,1040445877024596103),(74,7600846779573194645648),(75,126458871070816),(76,1441220604195176480),(88,12215115830),(89,16242188402),(92,16241279031),(93,11806956645352944926752),(95,127242468005662085500534803),(96,1022612225890252600466699935773),(97,1392806),(99,927841585306673206),(100,1558361475654434842),(104,65289816399338940839149704),(115,824256600088977543),(124,68626507063708111711061391167881699407),(126,123708346933398),(127,136351656599606),(129,75264229494205337832972438),(136,16644980918),(139,34458075608697675058839570),(143,15503646859),(144,118761148833927),(147,73148535509391543813816477),(148,9335174031210079281335),(156,138553901629564),(157,1134992876326101023),(174,129758144315579),(175,309514329630138465305336471574),(184,126456320933946),(192,13577366647034503503951),(199,86871888822305),(206,10551803339584254976022),(220,1094477526070452358),(226,11621863147636018077725),(228,127558852591799),(229,161631833481222),(231,30225580726326077035724806),(232,16644874295),(233,106663836205190),(234,106664104640646),(235,102266998014131),(236,15234842758),(238,1022419930287661190),(239,106663970422918),(240,106664238858374),(241,106664775729286),(248,107214464712872),(249,5030636814508507029508163267395734),(250,1522279351851835410),(252,96218609991815),(260,8523413684433464967302),(261,74962366992199753001402566),(262,1035927981128999046),(263,1035927981531652230),(265,7969817691493806317718),(270,2435231450148756340742),(271,163834346430474),(277,7158160957199395152010),(282,837765199746654346),(283,96721223748140282277199904),(284,1053944578930204810),(285,1053944579064422538),(287,7674768860558251925646),(288,1067478468093370536),(289,5111711970866114490478215791067284),(291,9298226494914899878030),(296,11409866894),(303,11585073225236054728730),(305,11289920813158069854226),(306,1392782),(311,102266796671155),(312,133053122248883),(313,133053390684339),(314,9187568520983995408498),(317,12986944727088460570656),(318,136904701427881),(320,8966176086144348250251),(321,128150416794022560659816468),(325,75264672265596653234741398),(337,1089967326688796786),(344,1032515439619671655611281924127),(353,9150125523854927757336),(362,136351858475181),(365,1049465170907709608),(383,1860037229746470986),(385,936862535235281035),(398,1634859997224099901),(409,63169953139549035506647062),(410,14499591248083033849922),(423,1468229558448218118),(431,1035941177416278150),(435,4612231007314788188192),(436,29319845682366284873023510),(444,61057653792573688533327926),(445,73450656103665879947215002),(446,571983612963129055019895357466),(447,127008089956487),(448,1058466322915647630),(453,710651029405472784137509625887),(455,8966176069101918019757),(456,7158183480145334214790),(457,7343049349592778218679346689310730),(458,12175328519691929477130),(468,1117015863494377505),(469,8486340029207381065789),(470,8634062630277010899082),(471,70730204160228680669446282),(472,1053962173398212746),(473,1117027413668823244),(474,13577290083641345040455),(476,1445734097615052826),(480,129207784546474),(487,1058460275534192779),(497,13960339651),(504,1657393389329047629),(508,30226724537062932370325538),(509,1058470171944280203),(510,73450656270311162935525526),(518,117112015798416),(519,123159329751184),(520,1053944579131539622),(523,12214992999),(525,194621209362531),(530,133055538430163),(531,123155906789409),(533,74961665934849711505858695),(534,127005338247303),(535,1121529913046376658),(536,136351656902713),(537,12765583798204147130397),(545,14832607381),(546,1013423729169260689),(547,1026942225639629000),(562,1117019163707097185),(572,8412728726838417309849),(573,9187505488733100589209),(574,1008906382692761633),(575,571966081029748775686446374972),(579,914318695957930123),(584,136905506963669),(585,10551785325185745502233),(614,986395533261389980),(615,123155906756641),(617,1117015863493845025),(618,1094501715594895495),(619,3984965147614998290464),(620,8965991421517195829382),(623,1094495120471482569),(624,127008090169494),(631,86445058993852977741291542),(636,1504255607157866510),(638,8375664078813198925959),(639,16242229475),(640,16242262243),(641,15369060486),(642,4427691511731091570722),(664,1414199006430838810),(666,1269899),(667,1621361843598311496),(670,1040455772629557383),(672,128108541313192),(673,136355079848104),(676,7674606730971398152332),(677,127558852403335),(680,8412701700842472407194),(690,1040451924406165709),(691,37480722275694266527842370),(692,29319845736435871566487583),(693,1139539913509134509),(694,1058458625931321514),(695,100616052662417),(696,138554371817644),(697,138554371571884),(698,4612122918172804710432),(699,12214255646),(701,13355969693751284949066),(715,8412701696994047139994),(717,15503646887),(718,1040455772629491847),(719,13724918087124272185396),(720,1116999372497830022),(724,116009685147786),(725,136355079921832),(726,5829855740962542395422),(727,1117027414004367540),(729,1135043461982617780),(736,1751966233396035638),(743,1135035763991093344),(744,8634058098081557733406),(755,616563963442849775532719087750),(760,1089984921022357618),(762,8523368653385798639754),(765,15975668589028874379286),(766,136355885326525),(772,14351864145614343323654),(773,13024189537235346120726),(774,14499438098204019736582),(775,23576488605835282509545478),(776,213311967100962),(777,14942159955973048975366),(778,15089733908562725388294),(779,224856839192610),(780,3481969),(781,3514655),(782,3547451),(783,114363101986891),(784,14094483479),(785,1117019166458757153),(786,9298276039463032750258),(787,136904701452438),(788,87421443293329),(789,14462490561363849658374),(791,3449113),(792,12282085511),(793,118760746180743),(794,1040427732599685255),(795,12282380423),(796,1058469622188753101),(800,6715331001493094449206),(801,3547423),(802,1765477032278147126),(803,1837534626316075062),(804,3187015),(805,12323397862743259406350),(807,788217906391629963),(809,123314123386405014953541657),(810,2974049),(812,4206308038458818846738),(814,6973711533059362496566),(815,3219787),(818,14315123807345938333762),(819,11843291631065303212058),(820,3416379),(822,3121467),(823,3350845),(824,9262121027),(829,3547457),(830,14647165200672710262850),(831,10588701346726209126426),(832,122408351372412926619615298),(833,86870680715294),(834,126453099315302),(835,15052993570294320398402),(836,133050169081970),(839,454634856505781752285016908601761049657410),(840,85771169087516),(842,4549806655356813774617112663118893514687528970),(843,128108541313191),(845,3481935),(846,3514703),(849,3724379633863270596924870019535604986224394246),(851,1116988924453019768),(852,127007686975511),(853,27808651527885493341773846),(855,3514715),(857,136348703965304),(860,66496823744058005491163275),(862,123615100291544634567647238),(863,128652122570858),(865,15705358563),(868,3383655),(870,297140974714950986839901093940),(872,3416427),(873,8634058125577939419337),(877,1026942225639678146),(879,986403780672577675),(881,819742553087795254),(882,32342381650910976496230442),(883,127007687368839),(885,1008919576832491553),(886,1094478076094898330),(887,103916332564659),(888,14020966716625668972576),(889,1040447525755445386),(890,819743653539061814),(891,11585118278274758623261),(892,102266997989527),(893,1139531116342124698),(894,37783211994004011390222362),(895,1026919683100868776),(896,12323397934212723630154),(898,1135036311331627183),(899,544757696257672149703024877708),(900,126457663111246),(903,873801143792525446),(907,1441184320109936669),(908,113811198918801),(912,1053937981860438171),(916,1013426478418354370),(924,83572145831960),(941,9298001285247925452954),(957,8633918497494601515146),(958,9298212923638247186507),(966,126039150752905031951532091),(973,1026942225236975816),(974,1040456872140914830),(976,100064820248630),(978,102263843504186),(979,1032515441575152628765896966170),(980,133605831188693),(982,113258959781966),(984,119856029548634),(986,123154564431968),(987,133605831123122),(989,1508723469435748366),(991,981897974974726225),(993,111612175433867),(995,136901480038553),(997,1135006073687965820),(999,133055538471123),(1001,13893132447),(1002,136353335009462),(1004,122407096840658888262115334),(1005,1117019716349272262),(1006,1711489362825216060),(1007,106393073004354200110809120),(1008,8412728729037172129949),(1087,136355147202666),(1089,11745321099),(1097,133605361385670),(1098,118760544854169),(1099,1504255607157899334),(1101,126457729900646),(1102,65288746528717261354746001),(1104,16644882614),(1105,3383583),(1106,2629919),(1107,1445673074652561430),(1108,8966135536155247419546),(1109,1035914782559707169),(1110,1121529913650503881),(1111,10551947470165694996502),(1112,9150427321111833264248),(1113,986402131606118542),(1114,1058459725644292241),(1115,136354878718048),(1116,8264979067335235330075),(1117,1094503917638443206),(1118,1026940025743884441),(1119,13892706439),(1120,1585320401054597151),(1121,8486484160886587252763),(1122,1589788262728417302),(1123,3579078221848289452046),(1124,3383611),(1125,16980426934),(1127,133606300934298),(1128,63474139989883294159470606),(1129,126458870571104),(1130,1058466873409683663),(1131,129361814882669232803545114),(1132,9150625517433353994438),(1133,136355146809450),(1134,133605428519114),(1135,118761216139399),(1136,1121521666105114818),(1137,8412692695292820635790),(1138,3984965138268276998214),(1139,8412670175645416308881),(1140,8929260079450311278726),(1141,1058448728514674830),(1143,1094478076094898346),(1144,1058439931279917086),(1145,136354878406714),(1146,1026932878716641415),(1147,10551947470165694996494),(1148,10551974509357457203214),(1149,1058448728716075162),(1150,123155906691105),(1151,1044962120431952007),(1152,106664641511558),(1153,136901412487222),(1154,1013406134097330321),(1155,128658296979562),(1156,100615985512590),(1157,133605831123094),(1158,76171477315281164491440278),(1160,14027399318),(1161,129758144094347),(1162,1026942225169916054),(1163,2629947),(1164,1445688469694595114),(1165,37782510797050629058805791),(1166,1044962122311065775),(1168,1139513522008596634),(1169,87971601784974),(1170,87971601793177),(1171,1058448728715903115),(1173,1094503917571096746),(1174,57491443542417847953778846112267059206),(1175,3514721),(1176,117570471193471488694116358),(1177,1445708812874547232),(1179,1715940181464776736),(1180,1441184319908610073),(1181,3383643),(1182,2892123),(1184,2580767),(1185,707150362641645626),(1186,37782879880570134352855066),(1187,138547727220860),(1188,579421832554398342737652990090),(1189,127007553347786),(1190,990912328437964954),(1191,127005875364010),(1192,8412728724089973891266),(1193,878304192523108507),(1194,102816485294234),(1195,14765744323),(1196,13356005718149586182223),(1197,136353267761230),(1198,96218878451851),(1199,1040432131183337622),(1200,9335079443522806939842),(1201,3416445),(1202,136351656951838),(1203,133606032556210),(1204,16309330098),(1205,103366643826827),(1207,842270997591875723),(1209,100615381401734),(1211,129205167055014),(1212,788217356300238987),(1213,1597590),(1215,932341340804694166),(1216,136354475720800),(1217,1139547611231699122),(1218,1094504467595583658),(1219,127005875363982),(1220,3383631),(1221,2892111),(1222,29319698112943135964528654),(1223,3416411),(1224,2744607),(1225,990912328639307915),(1226,1044962120432017583),(1227,1040432130981970062),(1228,138548934582331),(1231,123707272953910),(1232,15503745190),(1233,7969822202790015107225),(1236,113812004266123),(1237,8486340030308973068315),(1238,1135030266030686301),(1239,932332544577454225),(1240,123159598211216),(1241,3383659),(1242,1040445877024571527),(1243,770203506942501000),(1244,716158662750707862),(1245,87421711761561),(1246,2974017),(1247,932341340737495070),(1248,1711436585058926652),(1249,819754099772031030),(1251,65289669010057027776749704),(1252,113811668459574),(1253,102816753819802),(1254,102816082665614),(1255,2213875032012842336282),(1256,7158160953350030549130),(1257,133605831155925),(1258,14020088505352482938909),(1259,936862532081139847),(1260,9298167940976341516444),(1261,136349642858551),(1262,127008090243279),(1263,990912328639144095),(1264,127558852821199),(1265,1630371791766306890),(1266,129207784136843),(1267,1711498158918238268),(1268,1058466322848465038),(1269,129207784038539),(1270,96218408665131),(1271,129205167054990),(1272,14496686215),(1273,3481963),(1274,842270998598623371),(1275,6457108110757728469131),(1276,14698438810),(1277,13892837519),(1278,13892706443),(1279,118761148981398),(1280,123708951306390),(1281,133605361270938),(1282,127007486197902),(1283,1026934524561440903),(1284,8412728729038447386818),(1285,96218006151307),(1286,14094229639),(1287,1026942225169875094),(1289,932356185285451857),(1290,96217670467723),(1291,1026944424662892738),(1292,115462613680263),(1293,1288108110657085466),(1294,136351858401432),(1296,8412728729038447247554),(1297,1058466323049472139),(1298,932356186829086879),(1299,1035929630799093894),(1300,87421711687819),(1301,1094477526070509718),(1302,1094477526070542490),(1304,133605361385622),(1305,117570471175457090184601610),(1306,8634058125577939419334),(1307,1094498968963555482),(1308,1013405584341549195),(1309,14094508182),(1310,1121529911972389045),(1311,11409686670),(1312,114363102224523),(1313,1058449279075868826),(1314,120410617782426),(1315,1094498968359362743),(1316,124807925784691),(1317,27808651491856696322809878),(1318,1058459725174284427),(1319,1099011915513651410),(1320,1292566082363932698),(1321,70730278001252019864174786),(1322,1441220603993653277),(1323,37782916774058281973399612),(1325,1292583126337929242),(1327,1292586425275514912),(1328,10551803340134145040406),(1329,123153624793184),(1330,68916557171886655438127242),(1331,62871522074282909435568268),(1332,127007687565462),(1333,12765709902292852490266),(1335,114363102093451),(1336,29319845736440269612998687),(1338,1094503917571219669),(1339,788217356233130129),(1340,932356186829086859),(1341,222108060123170),(1342,1099011914909311159),(1343,1657384043413250121),(1344,4206308054402073018419),(1346,1013412731167154318),(1347,8486475166888452751554),(1348,1589814654229102662),(1350,11745288327),(1351,932333094467485841),(1352,29319698112917294823981078),(1353,1657384043480358991),(1354,1589821252104241226),(1355,61057026490673648194666635),(1356,8966176068551893532811),(1357,12987052816778052313120),(1358,1585320401054588960),(1359,136904701657289),(1360,7158124918505697681553),(1362,29319845736440270149992480),(1363,1040432130579177622),(1364,4612172457219889520669),(1365,6899902026121131114550),(1366,13892722831),(1367,1585320401323024416),(1368,71032730812578761746538634),(1369,3579064710502537232398),(1370,4612203982417885093917),(1372,55918722804413952234209420),(1373,932356186828955787),(1375,8634067138824709456011),(1376,1121523315976364201),(1378,1121529913046130869),(1379,9298253517067185127626),(1380,914318695958003851),(1381,14497235079),(1383,114363102478471),(1384,115462614106247),(1385,1121529913046163637),(1386,127005338452137),(1387,16644882661),(1388,7674777879852000264246),(1389,1139544311555612853),(1390,10551947455322220896270),(1392,109413756493959),(1394,1121505171148685462),(1398,114363102011527),(1399,13578388964699202461728),(1400,972886384183664778),(1401,9298276039463033012434),(1402,205065629892642),(1403,104576695564619044209549341),(1405,1135011021960085660),(1406,68916852324294334302339214),(1408,1094495119531548811),(1409,4612208486017445355549),(1410,1094498968359354550),(1412,37782879880570134554337340),(1415,1035943376841785487),(1416,1135036313882042570),(1417,1035943376841785478),(1418,133605831172274),(1420,4206308040108220506130),(1421,106664373338267),(1422,133605831172277),(1423,87971601719431),(1424,990912328102273183),(1425,1094498968963334326),(1426,129204361478283),(1427,100617059156103),(1428,123705729687694),(1429,1040432681274695830),(1430,127008090022023),(1431,1878069771875745852),(1432,1657393389530579024),(1433,873794544507895942),(1434,8929264587446643253417),(1435,10067058771),(1437,14094033031),(1439,7637785312514121392267),(1440,94904883147790148037976106),(1442,100957333674368742474727496),(1445,118761349963929),(1446,9335079443521531822237),(1447,623996742166823858302160109778),(1448,114363102257291),(1449,126458468417626),(1450,2744641),(1451,1094504467595583690),(1452,1089990970483851399),(1454,1441205211099496473),(1455,37783211944482009621430304),(1456,14496194631),(1457,8265127720761850642528),(1458,1089990971088339142),(1459,1558361475721682970),(1460,1040450824424702118),(1461,127008761307302),(1462,1094477526137757862),(1464,127008761258150),(1465,3579064710502537543712),(1466,1135043461982617789),(1468,127008089751687),(1469,1089973926376063130),(1470,7342241038884070309920),(1471,29319845686869884500394006),(1472,1139544311555645621),(1473,846779546028187787),(1474,8523413689381267292294),(1475,1094478076094898315),(1476,777500098112323837167787278395),(1477,15369625702),(1478,8412710713539151020189),(1480,3911160132179350274058),(1481,127008089825415),(1482,118760544657543),(1483,1121523315372507302),(1484,936862535705018507),(1485,127558852665510),(1486,75264635318065311360942248),(1487,37782916796570231252451357),(1488,8560329705972183711912),(1489,1089973376687325334),(1490,9298217483319410770074),(1491,127008760782983),(1492,1053962173465305238),(1493,113808983597131),(1494,7158165463547197513866),(1495,6863017556719449718934),(1496,113259362132049),(1497,15772115115),(1498,1008892086827352125),(1499,134156727894235),(1501,7600896314770914394139),(1502,12987070831177165439005),(1503,127007485976711),(1504,127008761045127),(1505,1504255607157899278),(1506,1089970077414260850),(1507,788217906391597191),(1508,1026919682832433320),(1510,873801694353678509),(1511,11745411211),(1512,810742502202261534),(1513,1094503917571063974),(1514,1094503917638443174),(1515,8375664084311025746090),(1516,101716571013289),(1517,87421443252359),(1518,842269349196808334),(1519,11745353871),(1520,833262149740863630),(1521,1135026963334570077),(1522,1013397337601654926),(1524,9150566928848098377817),(1525,12322906976431257542726),(1526,12322906976431257542670),(1527,96217939001479),(1529,100615985381510),(1530,100617260753031),(1531,136354878668890),(1535,1094495118994825355),(1536,101716571005070),(1538,1053929182612791326),(1539,972892980448051352),(1540,96218610016391),(1541,6899893027718170812446),(1542,788223404419457159),(1543,8412728724089973784721),(1544,1040438178900009135),(1545,990912328102027403),(1546,1058466873409249419),(1547,8412728727938801459403),(1548,5030617005350561038981210120347680),(1549,1053944579802652841),(1550,65289410570967669760229521),(1551,914332989542072475),(1553,12765628834750780792858),(1554,990912328639144093),(1555,136355079987368),(1556,4929197527577516931152910415610006),(1557,9298140884736309698590),(1558,1094503917571219657),(1559,8523233530552564129959),(1560,1121523315976298665),(1561,129203220455454),(1562,1121524412602171542),(1563,128104850071694),(1564,74961924229792541808378024),(1565,777488611213829415970521333810),(1566,102816082550923),(1568,9298167934925336166493),(1569,129361814882668681235767322),(1570,716156463526002742),(1571,8634067138824709456076),(1572,8707921672962785788108),(1573,8929061901823173116039),(1574,837756402579759239),(1577,837763549539565723),(1578,1873550777474736160),(1580,1035941174060302419),(1582,37782879903088682245521440),(1583,1630371791766306858),(1584,1117019716348870822),(1585,720663362090942603),(1586,1058472370967634059),(1587,824246703410593945),(1588,873798944769237130),(1589,7158165463547801493642),(1590,1135036313881641130),(1591,1116991675178483832),(1592,7637780809464249835658),(1593,13087727775),(1594,13355924648408021327914),(1596,76171477315281164759933111),(1597,8412728729038312980637),(1598,124806650757288),(1599,8412557571359201657000),(1600,8412526040113757872262),(1601,9150566931049000927325),(1602,1058452577677959343),(1603,133605361385607),(1604,37782879903081534144643101),(1605,1012654900665982928595003260938),(1606,990912328102273181),(1607,1711436585058926621),(1608,1058466323049701515),(1609,68915671624569631903293594),(1610,1094477526137757831),(1611,68915671629080378624761991),(1612,711644616420237345),(1613,6457072074263658315806),(1614,6752310067928769839134),(1615,127558852329607),(1616,1053969871388590215),(1617,29319845736440270149599257),(1619,127005875363979),(1620,824245603361079320),(1621,101167352111239),(1622,1040432681274720431),(1623,1040418382992457758),(1624,1040432681274695839),(1625,133605361016971),(1626,716155913233326104),(1627,87421308977176),(1628,1026919682631098536),(1629,927840490828922958),(1630,981870484633411611),(1632,8265123242997524987979),(1634,11745411115),(1636,1008905284121591904),(1637,98967590600848),(1638,711654509138894875),(1640,1035926881885814886),(1641,1094500068474699926),(1642,133606300934345),(1643,133605361328329),(1644,1842027227270045730),(1645,9298253512116429856951),(1647,1441184869798633497),(1649,138555110088899),(1652,6936696433977169379421),(1653,936862535503716491),(1655,123315045737123898500644930),(1656,62871558931738411075223692),(1657,9150625516330419536014),(1658,9150625516331694743727),(1659,788217906391629969),(1660,129207784300683),(1661,102816082436235),(1662,113811198918795),(1663,129206509232267),(1664,252561531298705554139634548742),(1665,113813010571345),(1666,113811198886023),(1668,1932097572630552608),(1669,1445708812874539040),(1672,11745411087),(1675,297135835857880420980431011864),(1676,777460802746696892727100358698),(1678,103916131229862),(1680,11745443999),(1681,129204361732262),(1682,8929061902373466005673),(1683,96218677125259),(1685,12550774955),(1686,1360014),(1687,1135026962529263709),(1688,14020088509750865256508),(1689,13020512411),(1690,102815948292238),(1691,8670811983992216232071),(1692,127005875323022),(1693,932341341542989959),(1695,100617059377294),(1696,5132051337498636936644635561001099),(1697,1062978719373934731),(1698,873799495061684358),(1700,104576695564622343550132250),(1701,842258351797813276),(1703,309517351944682983435171766286),(1705,136351656935452),(1707,15571148995),(1708,76472675437228434505547921),(1709,981886983952621703),(1710,6863008500583537827867),(1711,66498483964537087903039633),(1712,66196547657538609962229900),(1713,76472675473257231524511897),(1716,62870046285209169762017416),(1717,85771571437601),(1718,1053967119656738954),(1719,123155504037921),(1720,126456924520550),(1721,6973711525362110013470),(1722,1053955570891857998),(1723,65289853400915678606860424),(1724,810742502202245148),(1725,136354878177310),(1728,9298212975316300472413),(1731,8929251052458102587560),(1732,100066162270238),(1733,133053122068510),(1734,15436529779),(1736,136354073067610),(1738,138555109589116),(1739,128658296430698),(1740,10551974491763392094230),(1741,129204831371294),(1742,136351925583930),(1743,86871619936289),(1744,126456052252696),(1746,106394622638973019944091680),(1747,9150422813660022513722),(1748,1094503917571096749),(1749,9298086840441269624910),(1750,114857251076358489888112700),(1751,8965959893569615552647),(1752,8486448143090188738710),(1753,9298276039463033053394),(1754,66800715464475091397607563),(1755,1040456322586566806),(1756,11585118260681968443421),(1757,9150593986187239162008),(1758,124806851911818),(1760,16644980966),(1761,16644178035),(1763,8523368653385798598790),(1764,133056343687246),(1765,127008090218646),(1766,1026919682631073959),(1767,9150593983438795243670),(1768,8523422702080093708430),(1770,86446239585456102966550550),(1772,986376289995858059),(1773,8523422696578978332811),(1774,1094495116645810315),(1776,1022417732472455319),(1777,932332544376094859),(1778,113811198697502),(1779,9298226495469085237418),(1781,1058448729051619497),(1782,9150625516330956480680),(1783,127005942538415),(1784,138553901154425),(1785,986388934379659398),(1786,1414224295265525786),(1787,129204361732238),(1788,4929207435027467398317500259696834),(1789,32342344752912629024137242),(1790,32342344752912630836101149),(1792,1040450824223269030),(1793,114363102445713),(1794,129204361502859),(1795,1135036311733878918),(1796,9298032815391642828934),(1798,6899793937529641377825),(1799,66497856869826268782346380),(1800,96218006151318),(1801,702637417165496353),(1803,125904685375521),(1804,76171477315259724014370950),(1805,37783211944481459865616416),(1806,932341340804563078),(1808,6899798441129537486876),(1809,14094090329),(1810,824254949747802251),(1811,100615985512587),(1812,113811735830663),(1813,76171477315281164759916679),(1814,842270998598467723),(1815,65289853522512868277403784),(1816,1769667),(1817,9150458859503632859270),(1818,990912329109029063),(1819,68917073739271363154796738),(1820,127007687565335),(1821,1013429227398725752),(1824,1117016413451837560),(1825,96217938993297),(1826,8966171583096624423118),(1827,85771570913305),(1828,9150625516331694375046),(1829,73450766964291902237212876),(1830,1630371791766110250),(1833,133603750527158),(1834,1414215499172503602),(1836,85772108693537),(1839,83572547854391),(1840,8458388797232750554108603306311706),(1841,87971601817739),(1845,12765561280206010277919),(1846,136354878570574),(1847,126458467917914),(1848,1589839395119923259),(1850,1053965468711075873),(1860,1035927980054683681),(1862,114856586921469712085499963),(1865,2213857004418918203417),(1866,1135030266232520905),(1871,126456052301854),(1873,1008926173902356513),(1879,16644177975),(1880,16644489360),(1882,1117019714201510022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74a144c9911785 0x9d41598201007e 0xfe05c87fd1066 0x31c40488a1512fd) (w 0x23a46f98e248713 0xfc3ca83890d12 0x304413a82b30402 0xfe05c87fd1066)) (q (w 0xad413ac0f30d11 0x94a1c4c0b90ffa 0x61a151c2230546 0x35430a43998246) (w 0xb1c1398388876f 0x1ff43448201007e 0x88412642738172 0x88c11082728713))) (q (q (w 0x1ff416582c7178a 0x21221ddc03f0172 0x129c557872f0e32 0x2f14151827287ab) (w 0x2e43fe82cb058e 0x51c6494273807e 0x21242f883808547 0x270455783ed110e)) (q (w 0x1dd418284b309ce 0x24bc1ea88590546 0x8dc33a867912c6 0x180444783bb04e6) (w 0xb2c1668751035e 0x20cc43a803f056e 0x2e43fe80b310ce 0xfc4a78dc0807f)))) (q (q (q (w 0x2e8a059c0b90ffa 0x7cc5d142378442 0x80c15988750592 0x2e43fe803f1b82) (w 0x7cc11b8bc483e7 0xacc15a82850166 0x1ff401f8dc10406 0x2f3c13a40b38172)) (q (w 0xfc6e082030166 0xfe3f180b90ffa 0x178a059c98b09cd 0x5a405240b98516) (w 0x7ce0a4892682d3 0x2b211bc0771ad1 0x622139c175021a 0xaec18f42758c86))) (q (q (w 0xe061fb898c8517 0x24021ddc4a70911 0xfaa1eacd3b0112 0x31a415943af875e) (w 0x10a6101852c87eb 0xaba22ac65512b1 0x1ac6964517858a 0x2c0038b328a33)) (q (w 0x158e08e848a8aab 0xb3e16882cf1971 0x16a2d8c38505b5 0xe8c5378a410112) (w 0x17c608e897e8bdf 0xf622fcc91d0031 0x296c47b464d8f76 0x13bc4044655826e))))) (q (q (q (q (w 0x128427344ef9baa 0x198e0d18e928cc3 0x127a344c4ad0f4d 0xb4055468b8742) (w 0x13246af468d80f6 0xb40cd80ac8d43 0x1b3e54680188d8f 0x2b236cc0670159)) (q (w 0x129c2724719981e 0xa5e2d382968e5f 0x9522d3cc191b21 0x12a4246473783f6) (w 0xbbc39082ec891b 0xc341848bc88e43 0x1e9e1c6848e8ea3 0x23ac47d80251201))) (q (q (w 0x1236096848c8f77 0xf9c1f48371088d 0x126460f849a8f7b 0x2f8402782f48f83) (w 0x229c18f47d7845a 0x16a43618a468fc7 0x8b41178b6d0406 0x1ff60cf87768fcf)) (q (w 0xfa1bbc3770825 0x8c42ae44138b76 0x34c0c24815874a 0x20ce0de8c1c9063) (w 0x2a72424c3f7100d 0xfb44da48599b4e 0x5860b0816890cf 0x5a624e89d9093d)))) (q (q (q (w 0x35c2439c2ab179d 0x9b415584131342 0x641538cab1202 0x21d66558018854f) (w 0x324a034c3c300d1 0x21cc15348818286 0x30ac3c542a78032 0x221e70b886090e7)) (q (w 0x26b2446cbb10e4d 0x218a447c14f0286 0x17c01d48998826 0x8bc2ac403b800a) (w 0x227e4e6801880bf 0x272c65c48a780d6 0x1f9c00c48cd8422 0x243e4af801891db))) (q (q (w 0x104248fcdef0031 0xfaa208cbc903ee 0xfa2493c32b065a 0x34c2494c3eb077a) (w 0x1a5a2c0ce6b0b02 0xa9c15949358a42 0xa40138a2a927f 0x25c6100801892db)) (q (w 0x25d6079826d056a 0x1c824bec0211b5d 0x175c2f98a1d04aa 0x1c86136858f19b6) (w 0xb1c64089f503c1 0x25d41368a271cda 0x243c1088843103a 0xbd24bfc26d0552)))))) (q (q (q (q (q (w 0x262e40e826d1a66 0x9b44bf82af11da 0x25ae4b587ac91db 0x32ec3d687d70031) (w 0x25ac146898b047a 0x25d413688ed16da 0x1c8450286c28faf 0x8cc028805901d6)) (q (w 0x13c128472196da 0x1c86136872105ea 0xfac361844f148d 0x22a42888c8091db) (w 0x23b40ff85230b1e 0x8f4028805907d6 0x1c8429a8a2d1532 0x259a390cb8704da))) (q (q (w 0x28b411e88cd18fa 0x22a6146821104da 0x9b42c785f319b5 0x31f44fa8a26919b) (w 0x13c1f588cd0a46 0x84414688a900ae 0x2e1c39082b5055e 0x23b60ec872184da)) (q (w 0x23b4523832f03a5 0x23b6390826d056a 0x7540ec832f148d 0x16a45b6496791de) (w 0x259c6de8a47119a 0x25d43eb872111da 0xad445486ec8e43 0x62376c26d055e)))) (q (q (q (w 0xba458d47d7845a 0xd641cb83ea85d3 0x24fc15648a9811e 0x23b60fb8018919b) (w 0x7f60fe82cb1199 0x303c202841d14a5 0x25ae5e68018927f 0x9024b3cb8712cd)) (q (w 0x36dc36142418a1e 0x21aa4bacb150846 0x119c71d497f834e 0x26360a48e209317) (w 0x1a824c8c5a30b19 0x38c457846a18382 0x264e4c98abe9337 0xea47ac33d11e9))) (q (q (w 0x38c4543403b83ca 0x7c60f88554933b 0x2ffa0e6c1cd1721 0x38c40384555801a) (w 0x26966148a6880e3 0x23d24d3c5c308c9 0xd5c4d243418682 0x11fe253847e91eb)) (q (w 0x9524d2c477190d 0x23c0fc49c58046 0x27664978a9c83f3 0x31f24dcc1411371) (w 0x38b24fac30f0616 0xa240c44a11829e 0x11641ae81d88513 0x6250ac4231bba))))) (q (q (q (q (w 0xd743ed4a1f987a 0x1f5c17a4a279726 0x122408e8ce8945f 0xdcc49a4a53891e) (w 0x24d62b08b9e86e7 0x78252cc6f90b21 0xe2c47c4a5d81e6 0x3643f8438b85fa)) (q (w 0x2f3c4804a6d8e8e 0x5de121817694e7 0x62121c5b90e79 0x2f0400c4a83979e) (w 0x229e4538186950f 0x1e9a545c2250031 0x166c29647a7826e 0x2a8e4a780189533))) (q (q (w 0x318255bcad50031 0x105c3954abd842e 0x2afe4f28156882f 0x62561c04f02ad) (w 0x21721c4c06b0712 0x263c3d3477d8efa 0x186e30d88d6959b 0x2b7e0cd8179084d)) (q (w 0x34b2571cbd90031 0x1e3435b4ae7804a 0xa7c04c478d89ce 0x2bae17e866295d3) (w 0x62578c2fd08fd 0x2bfe0358af9930e 0x61a583c2031bc1 0x2acc3c54a5f94be)))) (q (q (q (w 0xbf470d4ab38f0e 0x2c36253884c9617 0x26643b083051031 0x2c36586883c962f) (w 0x15721eac3d504ad 0x1c9a120c5570482 0x288c5d645579ad6 0x2c061d38b009447)) (q (w 0x156a59cc06b04c9 0x9bc2b98a2318a6 0x150434b81e703ca 0x108422085e30b22) (w 0x2e3427d834702d2 0xe8458883310a16 0x2b3c52081d482d3 0x5a41e583c50ab6))) (q (q (w 0x5a61d08b110662 0x15b22a0c0830e39 0x7642c9456d844a 0x108c56583a71202) (w 0xfcc6774a2391ba 0x17a21f9c4e509d2 0x15ee4b186d10af6 0x10fc6e78dbd1141)) (q (w 0xe7445e88e1142e 0x96458a86c31446 0x2e2402b811d05be 0x20ac43788dd0936) (w 0x2384643443f8846 0xe9c6de89011142 0x4745018cd3148a 0x1644361825905be))))))) (q (q (q (q (q (q (w 0x12842f585950b1a 0x20ac4378423087e 0x73221fc9630cd2 0x2b3e16f82dd008a) (w 0x632c80010399 0x3a7a32cc0f11951 0x7ee6b981f703f6 0x1e14115860512c9)) (q (w 0x7ec1278bcf05ca 0x31d20fdc4cf031e 0x2b4c20942e58432 0x35ec36187911816) (w 0x2d0e67d8682967b 0x362a59ecb3d085a 0x321459e4b4797ea 0x1e520fdc1fb0f0a))) (q (q (w 0x2c242da84150b22 0x108c3ca4b3d895a 0x1e2417483ad0b6a 0xbdc3c28793167a) (w 0x18143cb8cfb0f32 0x2c6c47d42e98f0e 0x1e1417488f1167b 0x1a405442e985b2)) (q (w 0x1014222808300d3 0xa1c14a830b05d2 0x109c3ab8c0b03d6 0x273403442878336) (w 0x1a620284450106 0x1e3c2048a21127d 0x1e5214ac4070f0a 0x26cc1bd89590b06)))) (q (q (q (w 0x251452b8703023a 0x1e241c684ad1382 0x1e641828c05052a 0x1e4c3c3878f0c06) (w 0x2d0a14ac785190a 0x1d5c14382950d1a 0x66c0fd842700d2 0xa1e0f38c0a80d3)) (q (w 0x1e14642406980d2 0x99c1358d8a852b 0x2594167829684cf 0xbb43418b4701ce) (w 0x35cc5c1878f04ce 0x1a406581eb050e 0x326c12340e783f6 0x2f4411080650492))) (q (q (w 0xa540cd8b8301ce 0x39e03482871ae6 0x1804341842d1af5 0x1a40738d731706) (w 0x19b41704069850e 0x379400c40e78bda 0x91e4df801883f7 0x100436d879b13b9)) (q (w 0x35ec1ab8a0507d2 0x7ec3c2878f0c0a 0x392c3028d7a83f7 0x288425b84b508da) (w 0x1e143c781fb0022 0x115c29082b283f7 0x1e5a124c0eb059a 0x7ec3ca42678b6a))))) (q (q (q (q (w 0x1dba143c60504ce 0x45214ac78f033e 0x1c5a14bc119051e 0x33343b042cf8ce6) (w 0x49665e8809024a 0x1d4a174cdeb0031 0xaec3a3430b99be 0x148602983d08803)) (q (w 0x14aa346cd5d0fe1 0x7fe0ff8b6d042e 0x1ddc10bc5b70ee1 0xfa40298dc68f1f) (w 0x423cac8df1296 0x6cc39848f19406 0x11ac22949bf8eee 0x266c5b84b43883e))) (q (q (w 0x2d1e27d8353185a 0xcee19d89010f6d 0x276e3a989db16b9 0x2d2639a81ad0e91) (w 0x2d240d781a90ed5 0x2db65378de296b7 0x23ea5b7c4231675 0x10646804b719202)) (q (w 0x308c24480150082 0x262449d8bed07ae 0xe9453c4041871a 0x14942ed87da96ef) (w 0x29d461683469707 0x1e4070819094eb 0x2e461498178971f 0x123a383c05d0e0d)))) (q (q (q (w 0x38a400c4bad826e 0x2ee621a81149763 0x2f163a981a30f2d 0x36f45bc88f516b1) (w 0x23d629e8207000a 0x229604c88a5115d 0x2ee24ebc01f13ad 0x3cc50c4b598876)) (q (w 0x2f2653c80189773 0x6240ac8150031 0x744b9800b12ba 0x1024203834716b2) (w 0xac44e80fd12f6 0x3ac4d182c508a6 0x63c21384710336 0x16d401f49a3852a))) (q (q (w 0x109c30287fd16b3 0x237c03b89729797 0x1e6c5e5801107ce 0x13d414a802b1442) (w 0x268c075845312f6 0x109c0cd818f08e2 0xa541ba80d0852b 0x11c427a8453086e)) (q (w 0x66c4d180eb01fa 0x1ff214ac18f084e 0x290402d479b8b6a 0x1dc537839b00c2) (w 0xbdc4b58b1680c3 0xd5c3b847fd863e 0x31fc4ae871292d7 0xa9c00c81f707ea)))))) (q (q (q (q (q (w 0xfd646687650ede 0x29bc3b34a41945e 0x2dfc5e5c3ed07ee 0x26347068d4b111e) (w 0x1dac3008a41023a 0xabc01280d30c0a 0x9434888cd07ea 0xfd646683f5055e)) (q (w 0x6410088831a89 0x1a424c6c7650566 0x3b46264a418a6a 0x26361fa898d1482) (w 0x109c0d78c671691 0x1d400c4a418336 0x9945e8c713179b 0x1b0c562841297b3))) (q (q (w 0x96448c44138ee2 0x2c2098cad0176 0x1dbc69f895d0462 0x2f443008b170eca) (w 0x2634302876b1482 0x6410c83f50ec2 0x1a421fac71317b2 0x13ba1fac3f510ea)) (q (w 0x19d431d8099053e 0x1da42de87750562 0xfd43af86050ed6 0x18043bc82fd05b2) (w 0x10b42df87708827 0x1d7c00c87130d22 0x1fc00c44ef87ea 0x2d245ed86909233)))) (q (q (q (w 0x263621381af0aae 0x290a282c36b0a09 0x2e5a520c8fb15f6 0xd742118893141a) (w 0x28345cb8aca95f7 0x162c3bd4b9786ba 0x176c5c188ff1176 0x158426b87668ef7)) (q (w 0x2f4c2978773075e 0x1dec4f8899b0a56 0x1de43b5842702a6 0x180457d89ad06ba) (w 0x2f663488b970c0a 0x1dec39a811d1945 0x2f645c9845b08ee 0x1da44d68b97082a))) (q (q (w 0x1dd43b8835d15f6 0x1dac30085bd0b7e 0x1dee348875f0c0a 0xfdc3898aed0ecd) (w 0x2f6c5a44aed87da 0x2bee2ab8427035e 0x1c4c18185bf12d5 0x13bc1fa875f07da)) (q (w 0x109c54785568607 0x1c4a4b5c6050336 0x143b2876f0bce 0x1d7c2df877109de) (w 0x105417f45e787ea 0x238427389dd0d6a 0xe6c4b58769135a 0x179c1c280570746))))) (q (q (q (q (w 0x1dbc18185bf0ee2 0x18143b586010eca 0xbfe27783f50ebe 0xc0e53586a30911) (w 0x179e1cf88e11125 0x179c3b489ad0605 0xf5c5e18349002a 0x1d943b789891276)) (q (w 0xf43bc87630eb2 0xe143ba876b07ee 0x2f8c2118c40802b 0x109c24385568607) (w 0xc0c55784878336 0x180402b80150d6a 0x1d9c27786050ed6 0x16f43ba85bf05fe))) (q (q (w 0x248a2f3c3f50ebe 0x6bc2ab8b4900e6 0x1dca351c19b084e 0x47402a8c231256) (w 0x1cc6ec81950ed2 0x6461e87609247 0x6dc39a82bb0132 0x1dd430087791246)) (q (w 0x179c2df87710b7a 0x1ad449d86c10cf6 0xfd43af86a3155e 0x1dac17f876709de) (w 0x14d450142ff8c0a 0x6467d87610826 0x16f43ba82ff0eae 0xfd43af86a30bce)))) (q (q (q (w 0x1c4c302876b09de 0x128446e8be285ff 0x16f43ba85e705fe 0x1d7c302876b0c02) (w 0x181424342ff87ea 0x164029826487eb 0x65c0248ab88827 0x155c5a48073032a)) (q (w 0x1dac0cd8427035e 0x1daa243c2ff0c0a 0x1c4a277c6051796 0x26400c876119f6) (w 0xbfc15b86010ef2 0xfb467587128bcf 0x24bc55784e70ece 0x1dac24385e70cf2))) (q (q (w 0x284c3b344878c0a 0x19e44978aaf09ce 0x1cd46bc81af0ffa 0x1d9416682c70596) (w 0xadc302876b0c02 0x22c34846a385fe 0xbfc6bc821104aa 0x121c351877a9247)) (q (w 0xbfc163877a8d47 0xb4c604871292d7 0x342c3fe4a1385fe 0xb2c5d88d790ece) (w 0x18143b586010eca 0x1d9a547c2ff056e 0x24bc55784e71a06 0xb446bc87fd0cf2)))))))) (q (q (q (q (q (q (q (w 0x18043b28a8f1426 0x25ac17f82b70ed6 0x121c3518605084e 0x284e4e087728d47) (w 0x6424386a30d21 0x18142ba876a8d47 0x2c5c17f82b70ef2 0x121c4c686010d46)) (q (w 0x1a42243c6050ed6 0x109c2ab8afb1bb2 0x1dac3008be30336 0x1dd22bac4870c0a) (w 0x1d7c351c25f11ba 0xad4014899a951f 0x96458f818d151e 0x2d7433988c905be))) (q (q (w 0x2c8439a8b170ec2 0xbfc2ef82b717b6 0x2f8c348849d023a 0x1284302876b0c02) (w 0x228c453418d890e 0xb2c00387fd0ce6 0xadc3b2876f058e 0x1a442ba811d05fe)) (q (w 0x12740c681510eae 0x18143b5860117c6 0x5443bd84870942 0x18045f1849d031a) (w 0x121c25086050ed6 0x194c35180de831b 0x2d400186150c5a 0x61416f88c10026)))) (q (q (q (w 0x228c464892f030e 0x1d842f386730cf2 0x53c2778757162e 0x1d643b6803d0296) (w 0x4743bc84b10ec6 0x1dac3008be3093a 0x15d424384a10c0a 0x121c0c68712890f)) (q (w 0x1d9c5d8877a831b 0x9541088d78890f 0x1ac00c896b139a 0xe1417f84870c9a) (w 0x1a440c680570eae 0x1a42277c18d00ae 0x15c27783f7090e 0x121e0c686050ed6))) (q (q (w 0x646bc806b1801 0x19ec32187fd030e 0xbfc15b86010eca 0x1ff41dc8bdc89df) (w 0x1dcc10c8e4c8773 0xee418c8a4105e2 0xadc30087790eca 0x13bc36b818d070a)) (q (w 0x1d5c17f84871396 0x543b343b98032 0x1dec2de85bf0746 0x18140cc82a70ebe) (w 0x560a6818d0c02 0x2f0c3b380810e25 0x1d6c00a838500d6 0x24ec5358769029a))))) (q (q (q (q (w 0x18143b586731312 0x6341c286010ef2 0x179c4918018802b 0x18043b280150ffa) (w 0x561dc82ff056e 0x272c16380570ef5 0x560c682ff002a 0x1dac57d83f50d21)) (q (w 0xc62040c18d0c0a 0x16402982f11a6a 0x4744e5818d0c02 0xa9e17f8081002a) (w 0x1d9c4c483891785 0x1a443fe8bb10ce6 0x1d9416582a51af2 0xe1415b86050ed6))) (q (q (w 0x272c300875b031a 0xbfc0408015023a 0xc0c27342a5854e 0x1a44138830395da) (w 0x18143b58679125e 0x4744e586010eb6 0xa9c17f8081002a 0x302434842a5854a)) (q (w 0x1ff400c8d790e26 0x4744e582a7054a 0x18043b28081002a 0x1dd200ac2ff056e) (w 0x97c24a84971712 0xbfc2eb811d02aa 0x543b08b17031a 0xc0c3b540818c02)))) (q (q (q (w 0xc7c33c892f0c0a 0xadc00a8601162e 0x1dd4348808105fe 0xc7c33988c90b7a) (w 0xadc00a8601162e 0x1dac4c6875f05fe 0x297457240818c0a 0x1d9444b83491336)) (q (w 0x35e40c683850bbe 0x19cc4c482c70596 0x204166873516ba 0xbfc15b86050ed6) (w 0x97e3008015162e 0x1a42152c5bb0ee1 0x20412f87671762 0xe944d68a128103))) (q (q (w 0x2d1212fc7790746 0x19244f181810a2a 0xd8c1d386650ee6 0x2a745f184b1095e) (w 0x1d9c1fb8aaf112e 0x258c30c892f04be 0x19dc33c89891366 0xfd42f386730cea)) (q (w 0xe1400a8b170102 0x18043b58779031a 0x563b1876d0c0a 0x354a040c05904c9) (w 0x26f44ac4181802a 0x13ec14a87730176 0x33d43b4875709ee 0x1dd43b88a031c4a)))))) (q (q (q (q (q (w 0x1ddc3b285b50b6e 0x104c0c08779002a 0x269a0c6c5350032 0x1ddc0c0825f994e) (w 0x180c3b58005002a 0x15c178418d831a 0xa564c2892b0bee 0x1daa0c6c18d0031)) (q (w 0x543bb860304be 0x97e0c0875d000a 0x2e1c153c5b50ee9 0xbdc0c0825f162e) (w 0x60600a8777031a 0x9920c6c9a90031 0x543c7425f80aa 0x2f440c08767140a))) (q (q (w 0x36cc56541818826 0x34b4102875c85ff 0x85c0c08691174e 0x33ca10bc0150eee) (w 0x149a181cba7040a 0x38041594389957a 0x1a446b68b2d06ba 0x354c3b88dbd09f6)) (q (w 0x60400a87770b6e 0xa9c3bb4181842e 0x1dda0c0c181002a 0xbac12b42178b6a) (w 0x22c1008199056a 0xee66f38558854f 0x1aca1fac38514e1 0x534591441381de)))) (q (q (q (w 0xbc2243ccd3142a 0x126c5828bb70bfa 0x15543f244978846 0x228443c84870826) (w 0x16e414c85bd007e 0x149e2408b9289df 0x1566104844f1609 0x16e44f58ba70d65)) (q (w 0x22842de803f09f6 0x6c429345758532 0x5545a386b3036a 0x13ec0cb819913ca) (w 0x104c67c85588a4f 0x2c1420f852701de 0x13ec2ba84ef0b72 0xa642de803f1142))) (q (q (w 0x8cc14a8ba48a4f 0x16e407784131162 0x22842de803f09f6 0x22c214ac5270532) (w 0x149c14a8199144e 0xfc2dc84fb0aea 0xa5614c88a10b7a 0x149e14c8a271141)) (q (w 0x276a2acc13d0d65 0x19ec39881b705f6 0x22241c6848d0d62 0x13bc6c885b9052a) (w 0x199c38b41b78532 0x2ca46ca84311906 0x354c0db89810c06 0x149c45888170ab2))))) (q (q (q (q (w 0x66408e81970336 0x21e4450879d1096 0x36442dc82951112 0x26fa246c29909de) (w 0x199c52a45278b72 0x180c6ca84311906 0x56409681b71302 0x22242778d910a4e)) (q (w 0x66c14c80e5052a 0x6de2dc8817091a 0x2e145a88c370b55 0x6da293c0ef13c2) (w 0x104c293884b143e 0x16e414c88a1091a 0x26040d585a6836f 0x158455445759aa6))) (q (q (w 0x15d43018d950b4f 0x3644444884b071a 0x16e440b82991aa6 0x6dc63181951162) (w 0x39420987530a4e 0x13bc450848d01de 0x6de2dc82950532 0x992246c5b91c81)) (q (w 0x369435a89b305ca 0x104a172c5b91096 0xb943ce8a050102 0x364443c88a10952) (w 0x13dc14a888909de 0x12344c0819b036e 0x16e44df82990b72 0x212c08e8dfa8103)))) (q (q (q (w 0x6c43ce81991aa6 0x364443c88a101ca 0x16e414a888909de 0xa6424689810336) (w 0x180c6ca40818102 0xe3414c89e30363 0x308c64181b085cb 0x15d417286d50d5e)) (q (w 0x15c40b8a051096 0x104c2ac88b10ea6 0x65c08e80ef01ca 0x6dc27b8081032a) (w 0xa642778d911142 0x24642dc82951112 0x2062dc87970e62 0x1c9a0cac5d5149d))) (q (q (w 0x25e400c41b788de 0xb9617e867e852b 0x2d2a209c929068d 0x6ac3c88da108ee) (w 0xa6445085bf0342 0x10fe21f86b68357 0x3a24431448d8756 0x11a420f899c89df)) (q (w 0xbf41454527867e 0x130c24684e28517 0xe7444288dd0942 0x21bc22d88e10c02) (w 0x16fc42283f71056 0x22842118b050d86 0xa642de803f05b2 0x136c5808684891b))))))) (q (q (q (q (q (q (w 0x288c4ce833d0c02 0x2c14361848d190e 0x108c41588a105b2 0x218c2de803f0532) (w 0x29bc342448d8b7e 0xd1c46a868b078a 0x321c58284df0d86 0x138e211882b10de)) (q (w 0xeac0d5843f1779 0x221446e8b8d0ee2 0x11cc4708601072e 0xb6424684e308b6) (w 0x108c415886f1142 0x218c2de803f0532 0x5a446a41ab8b7e 0x28c42c886c30df2))) (q (q (w 0x169430085270922 0xb640d5833f08d2 0xfc14c84231142 0xa6445086050b7a) (w 0x6ae30288a082d3 0x18a439543ab8532 0x218c4558e8901ca 0x10fe2df82990756)) (q (w 0x1bc44e0829b159d 0x16fc43682fd063e 0xa640b48b53094e 0x1adc33d861d12c6) (w 0x129c21f8aaf0d82 0x180444283ab10c6 0x5a42df884516a6 0x13ba21fc2991142)))) (q (q (q (w 0x228423b85bf08de 0xa64465448d8532 0x19d457488ae89c7 0x22ac09b82b105ca) (w 0x2d4c2de803f0f22 0x221417e829902d2 0x378a277c5bf09c6 0x115c1ac8e07027a)) (q (w 0x79c2d885e28ab3 0x105413781d714ae 0x1b0c2b08b050b1e 0x181443184a7120e) (w 0x5a45a982d9087e 0x228417e85bd007e 0x16fc27188850532 0x79c16d85e28aeb))) (q (q (w 0x1caa0ebc26f03ae 0x122c3b8811d135e 0x17b4381893b0182 0x218c2778b53094e) (w 0xfc0b4843f0c0a 0xa6445082fd0b7a 0x16ae2df84e3110a 0x113c70380871251)) (q (w 0x1546f145b181de 0x16c422b83591c0e 0xd1c2d5855f0ab6 0x218c27782db0a7e) (w 0x21bc41584e30c0a 0x107c20a85750b7e 0x228421f81d70b22 0x16f401f829905b2))))) (q (q (q (q (w 0x6b406082ce85b7 0x113c55d8e06859f 0xb3c3b8855901de 0x164416d85e3056e) (w 0x13bc5a984a703ae 0x5a421f860510c6 0x16f401f82d91056 0x221414c88a105fa)) (q (w 0x75e2ba85bf09c6 0xe9434283591729 0x218c277857503ae 0xa64450843f0c0a) (w 0x36445741d78b7e 0x1b0433d828a859f 0x11dc24684e51b42 0x218c25381d708b6))) (q (q (w 0x5a45a988a10c0a 0x16fc27188850532 0x1a140438b9883af 0xb6e47384168517) (w 0x1a141a383cf0da5 0x218c46f84ef0516 0x16fc415886f0756 0x75c2d2843f02d2)) (q (w 0x16f401f82991142 0x16fc415886f05b6 0x22840eb85a5087e 0xa2e2de803f0532) (w 0x11bc2468b0b10c5 0x75c2ca828b08b6 0x5a45a984e3110a 0x5a614c85bf1142)))) (q (q (q (w 0xaec16f812d0e69 0x187418f829b0802 0x13944cc86c10cf6 0x116c30081d7935a) (w 0x5fc040847708de 0x23404381d88517 0x762043c50b1ba2 0x121c52280ef0296)) (q (w 0x383a16dc50b0846 0x16421d5c26f0dde 0x4f41d5844b0baa 0x4407781d900c6) (w 0x142c47082db0516 0x20423480870662 0x16f401f816902fe 0xa521e7c29905b2))) (q (q (w 0xb6c1458295827a 0x204198850b11c2 0xfc14c816902fe 0x152a145c3cf0b7a) (w 0xa2c0ec80190bb6 0xa2e0b4817f0102 0x19ec72f80990e65 0xf3e44684e90d82)) (q (w 0x10065c580911ba1 0x6560ca84491705 0x1afc3d88af1128d 0x75c1e78a290f5a) (w 0x2c8c20081950c02 0x16f401f85bf1782 0x11bc22d816905b2 0x5fc040846908ee)))))) (q (q (q (q (q (w 0x75e00c828b0532 0xa2e03f8a291665 0x2aa43b583cf8e4e 0x3304300886b0b9e) (w 0x213c00c8bc10802 0x16f401f85bf1646 0x2094234816905b2 0x5fc040846f10ca)) (q (w 0x202200c1d70532 0x6de0eb817f036e 0x1dac0db81b31541 0x16e453185611552) (w 0x219423480871982 0x238420082db109e 0xfc0b4882510c2 0x20423781d70b7a))) (q (q (w 0x21e00c829902fe 0xfc04384fb0329 0x5fc04081690b7a 0x13ec67c8e06810f) (w 0xf3c4d641958c02 0xbf4427883f1612 0x6dc1ab8928836f 0x21845318865068e)) (q (w 0xd5c5c58412836f 0x1da4145872483af 0x38c41fb847f126a 0xbf40b480871726) (w 0x8645a08098879f 0x1c34132867b0c3a 0xf3c4208b0d1b5a 0x21c7188b93032a)))) (q (q (q (w 0xfc0b4817f0102 0x1492200c2fd0b7a 0x6642c7844f0ba6 0x604031813d0756) (w 0x21f442e83471bfa 0x10540db8401109a 0x2e4c0ca8605160a 0x2140eb80110b72)) (q (w 0x5fc0408a9f0922 0x2c8c2df80871c62 0xfc14c82d902d2 0x10cc3b941998b7a) (w 0x1cb449d8a0b0366 0x360442b8aaf0d6a 0x6dc0eb8199108e 0x6542df85b9010a))) (q (q (w 0x2c8c54f8e311726 0x204248860502d2 0x21c582841502fe 0xb6414c85bd007e) (w 0x251c1e787ac8333 0x6646e387b50d7e 0x38c45c981950c0a 0x2c8c0bf8081010e)) (q (w 0x16f401f82d902d2 0x29642f141998532 0x11442918bce836f 0x148c22789f68757) (w 0x3a3442e43cf810a 0x19cc33a80c112c6 0x26b400a82fb0e2e 0x12c59f88f102f6))))) (q (q (q (q (w 0xadc211805500b2 0x394169828f051a 0x178c60d83cf08ae 0x76430283ab0b0e) (w 0xb647188b93032a 0x5fc04086010332 0x16f401f829902d2 0x7640428253010e)) (q (w 0x20430081991726 0x56043816902fe 0x76400a851f179d 0x5fc04086010332) (w 0x5604381691726 0x108c59182db0f81 0x3060458254810f 0x6ec67b417b83b2))) (q (q (w 0x66618888ee832b 0x1cc2147c6a70d65 0x94c147c28f00f6 0x19a417082190fca) (w 0x1e9c42d42d38c76 0x2c4c35784150846 0x212c00c8b2711ae 0xb6e03588890f2e)) (q (w 0x1541d5ccfd0fc9 0xff45cc8a16879f 0x21e441b846510d2 0x1006069845300d6) (w 0x232417082190755 0x37c13189390ce6 0x2d4001862d0cb6 0xf414c88350f8a)))) (q (q (q (w 0x123c1fe861e84c7 0x1004232841510d2 0x1abc1e78cd310b6 0x1acc13182df0cd6) (w 0x1ac2bc8879106e 0x1f92131c0d30026 0x34c16d8263164e 0xb4c0c3818500d6)) (q (w 0x21a2131cdc10f2e 0x224430182d388ca 0x1bec57942db85fa 0x1ddc42d8423146e) (w 0xeae08e8123026e 0x98c16d828f164d 0x98e3cb86c30756 0xb6e11783b90e09))) (q (q (w 0x9ca18dc31b1a31 0x2cc1ec4273837a 0x127c24d83850942 0x1ad433084988757) (w 0x61c32688a3070a 0x193a1dcc3ab023a 0x7c47543cf827a 0x25041cc4401804a)) (q (w 0xaf418d44139b72 0xc6e16682ae857b 0xeba20bc28512bd 0x194a219c3eb00b2) (w 0x80c4d343b7876e 0x81469b443f8402 0x12362db8752890f 0x123224cc5b70e99))))))))) (q (q (q (q (q (q (q (q (w 0x1ce2246c74d08de 0xe5c121874511ea 0x285c246894b0736 0x1d144a8846f0ea6) (w 0x90e233874b0e86 0x127e2378b590ea5 0x127c1058449169d 0x11b4237874b0bca)) (q (w 0x1d52246c48d08ce 0x37ba246c48d0c06 0x1cf453380191836 0x1cd438880670b72) (w 0x15843a9873f1552 0x7fa24fc74f071a 0x29f42c88c7d0892 0x13645ba830d0612))) (q (q (w 0xfc39e84d504da 0x1d4c3a185b50b72 0x105407c803e83ff 0x323c58485b50e06) (w 0x1cd207cc4ad060a 0x11b424f80f903fe 0x119c3a58743142e 0x13c4121846f0ea6)) (q (w 0x1d3c301875509e6 0x2dbc69640f9891a 0x108c1cf8739141a 0x1d0c50b8b5911ba) (w 0x13ac23787530e96 0x1d4c24c80f90e8e 0xd5c3ca40f988de 0x90e12c8cac83ff)))) (q (q (q (w 0x65600c81950e21 0x65402a82530e75 0x241439d4195996a 0x6560ca8cb70e22) (w 0x1cf4596811f0e71 0x1d4c2db85b90e9a 0x6207cc0f90c0a 0x109460342538802)) (q (w 0x12665e9803e891b 0x127e25184a50cc9 0xf3c03f8cb7032d 0x1d246cf8b490e76) (w 0xfa03fc19b1ade 0xac401f44e3962a 0x13be06c80f88563 0x288228fc593007d))) (q (q (w 0xb5a292c01119aa 0x268c27a453f81d6 0x66c4b281fb08e2 0x67c0c041fb8c0a) (w 0x7ee213818f03f6 0x61a2acc01f0155 0x6bc03f457595fe 0x23f22d5c4dd0b27)) (q (w 0x81400c45b180d2 0x1c540d187108ba7 0x4dc17e82de8baf 0x17de03a8a968bcf) (w 0xfa0d0c1a11269 0x16b43cb45fd930a 0x108e211803e8b5b 0xfa134c269007d))))) (q (q (q (q (w 0x163c01f426b84d6 0x16362c6803e8b1f 0xfa2c8c591007d 0x15e42d744fb89f6) (w 0x14062bc85008b5f 0xfa2c4c589007d 0x161c01f458b8b16 0x9c62bc82708b0f)) (q (w 0xfa212c5790849 0x107c01f45a38b46 0x1086210803e883f 0xfa136c26d007d) (w 0x242c01f45a58b4a 0x193e501803e8c3f 0xfa27fc57909fd 0x28dc01f465b948e))) (q (q (w 0x199e579803e8cc3 0xfa335ca2b007d 0x2d3c01f467f947a 0x1a9e2bc8b648d47) (w 0xfa369c8bb007d 0x1edc01f46ef8f52 0x1246248803e8df3 0xfa382c8ad007d)) (q (w 0x224c01f471196ae 0x82e105803e8e27 0xfa38bc9d3007d 0x2c8c01f44df89be) (w 0x1cee58e803e8e6b 0xfa3a5c5791745 0x2b1c01f41298252 0x1d5e569803e8e9f)))) (q (q (q (w 0xfa3acc983007d 0x189401f475d98f2 0x1d96643803e8c4b 0xfa3b3cbb7007d) (w 0x29f401f4769992a 0x1db6477803e8ed7 0xfa3b9cce3007d 0x32cc01f4775960a)) (q (w 0xe3e1c7803e8ef7 0xfa3c7ca31007d 0x335c01f47a9919e 0x1ff6669803e8f6f) (w 0xfa422cb81007d 0x2b6c01f487d99aa 0x224e562803e911b 0xfa453c92b007d))) (q (q (w 0x15e46c348ad921a 0x22ee6d4803e9163 0x3722467c5791b81 0x37e401f48ef8af2) (w 0x24166ee803e91eb 0xfa485c5791a49 0x15e447443fd87fa 0x2436715803e91d3)) (q (w 0xfa48cce19007d 0x155401f49239a82 0x24ae2bc8b348aab 0xfa088c5790221) (w 0x135401f40118022 0x2506722803e89ab 0xfa46ec8dd007d 0x136401f496b970e)))))) (q (q (q (q (q (w 0xdee1bd803e89b3 0xfa0dcc1b9007d 0x394c01f49839c96 0x2636516803e930b) (w 0xfa05cc5790171 0x1f9c01f49919322 0x26665ea803e8fcf 0xfa44cc5791131)) (q (w 0x1a2401f47218e42 0x1bb6376803e8d13 0x2dea4b3c967007d 0x15e43e749af8af2) (w 0x25d64ba803e8f9f 0xfa4d2c9a5007d 0x25a401f497d92fa 0x25b64b6803e92d3))) (q (q (w 0xfa217c42f007d 0x23c401f49bd9446 0x26fe580803e91e3 0xfa1c5c38b007d) (w 0x66401f4087810e 0x27365a3803e8333 0xfa4e9ca75007d 0x15e4625426384c6)) (q (w 0x6de0db803e93b7 0xfa19dc33b007d 0x2d0c01f42818502 0xbfe17f803e93ef) (w 0xfa293c527007d 0x2dbc01f4497892e 0x49e2bc81269407 0xfa246c5790919)))) (q (q (q (w 0x7ec01f45258a4a 0x7ee07782a6807f 0x2c6c36182eb0b1d 0x28342ea87cf13de) (w 0x30410280291336 0x2fbc0a68009000a 0x2c40bf80810116 0xd945f540c183f6)) (q (w 0x1ad426b89890082 0x1fec40084e70ac2 0x1e7c3f987ef0fe2 0x1062dd85bd0fd6) (w 0xbb418c85a30101 0x5fc0dc858f1556 0x240438781d9027e 0x52406081e103c6))) (q (q (w 0x32742df8aaa8373 0x38740bf868511d2 0x5240dc8901029a 0x180463041b98182) (w 0x76409f83190372 0x7840e981df03c6 0x240417681490182 0x6e60a480c10e1e)) (q (w 0x348417585bd0a3d 0x2aac0dc832f03b2 0x6e6060814917e6 0x178a0fdc4230759) (w 0x11fc3d842a788b6 0xb6c17b86bf03f6 0x18144a3837b0f6a 0x1a143d686011862))))) (q (q (q (q (w 0x2040ec85031c3a 0x3040bf85bf0b7a 0x2fcc3d041b98372 0x30f406081b906cb) (w 0x6e60e286f68183 0x2d220e2c13d12f1 0x220c67b4195832a 0x6540d48e470d22)) (q (w 0x65607780e50336 0xce471885b91315 0x6bc00787b50516 0x3bc0ca83cf196e) (w 0x6560cd8e110336 0x74a145c61d1be9 0xce65f7897b12f2 0x5e21bdc4150f4d))) (q (q (w 0x150400c415782ae 0x15062c98cc8875b 0x62a2bcc5bd0fd1 0x10b43d0418b80de) (w 0x646c6871b19f6 0x1afe30081108b47 0x1bde3f9846f0221 0x7324bcc6bf1001)) (q (w 0xb7416f89c10256 0x16642bf861d12c6 0x2ef45af86c10d6e 0x116c3fa81ad0966) (w 0x168c3f4875f05f6 0x36ea095c6f712f2 0x11bc3ff41cd867a 0x238407f45a38b6a)))) (q (q (q (w 0x1fdc0bc83c38786 0x1bde09581470fda 0xc2406783c302e9 0x323461284350dee) (w 0x4ac0a387ed0fee 0x2e3423981108787 0x4ac3f687f70786 0xf0c23b80fe8787)) (q (w 0xf0e23b811081ff 0x50c0c286a90f41 0x1c6c0338179023a 0x190c6c6812b0f9e) (w 0x444470872f0d82 0x116c07f87f11002 0x1fdc3f685a30fe6 0x1fcc39e81a50d7e))) (q (q (w 0xde400c44358b46 0x17b42be8aa5070a 0x258c25382f71c36 0x1021bcc72f0d6e) (w 0x252c3f783f702ba 0x10d436d83cb077e 0x363408888e106f2 0x69435f8801094e)) (q (w 0x3fc3f883c30e7a 0x1fcc22d87ed0fee 0x1d7a020c77f0b46 0x6bc3f984cb0352) (w 0x180c3f940ff8e7a 0x33dc3e6415d835a 0x59441941a58c82 0x2d340d28b8f01c2))))))) (q (q (q (q (q (q (w 0x582070c7f70fda 0x1b6c0d28b8f00f2 0x1fb45a6803701c2 0x16dc3fc40798fee) (w 0x1c6c03c847c81c3 0x3fc0ae875f0996 0x180c23e40798336 0x58637180a281ff)) (q (w 0x58402e8c45032d 0x358c4e141658dc6 0xb401a86411ab2 0x1e40cd80ff02ca) (w 0x1e40ae875e80f3 0x2c40d1877e80f3 0x1c6c03c80ff8e7a 0x57653b87cc80f3))) (q (q (w 0x5963af819f0aed 0x11f20d2c19b0155 0x66c0b187a1171e 0x11f21bcc16500ba) (w 0x66c1bc8113188a 0x303a1bcc16500ba 0xf241bc84791aee 0x5940cd87ed0fee)) (q (w 0x303c2788d7686f3 0x6941bc80a2877f 0x1b8c23e41a58336 0x5941df81a506f3) (w 0xf0e3fb87ed0336 0x2b221ac01f0f41 0x5941e184cb80ba 0x1ec3e643c38336)))) (q (q (q (w 0x6960d283c30f42 0x66c3f687f70e31 0x58423e43c38686 0xf0e0cd83c302c3) (w 0x1fdc1e1847902c1 0x11f20b0c19b0fda 0x584033847902ba 0x42c0b287ed0fee)) (q (w 0x2e3c3d0410b834a 0x66c622811502c6 0x5760b2805d0216 0x5bc0b0cc0f09e9) (w 0x66c2ac4163819a 0x45402e8c0f0f42 0x1fdc3f6816502c6 0x2b9c3d043c38336))) (q (q (w 0xf0c26384f5013a 0x57423e8163022a 0x66c3f687f700ba 0x28a04ec10b02ca) (w 0xa3418b8143086a 0x131c16a817502fa 0x59403c819b0c0a 0x311403980a280f3)) (q (w 0x2740cd807908fa 0x11f203cc1a5020e 0x1fdc62281078e32 0x27403c819b0fda) (w 0x1e403a87cc80f3 0x1e604e819b0146 0x5760cd809d0145 0x1fdc0ae86e3020d))))) (q (q (q (q (w 0x454066809d0fda 0x594085819b00f2 0x9cc02787a080f3 0x26c1bc87e109ea) (w 0x66c3f687f7013e 0x1e4016803702ca 0x1e8444187cc8137 0x58204ec079005a)) (q (w 0xdc3f080cd021a 0x28423c84f4820f 0x28601b87e100ce 0x41c050809d02e9) (w 0x66c3f687f70fc2 0x27603c803702ca 0x11f432080e50321 0x1e401681650336))) (q (q (w 0x1e638d809d0136 0x3fa04dc2590b21 0x1974521409d80f2 0x27421880988143) (w 0x1e5420f895081ff 0x444008410788a2 0x43630281108217 0x1fc20aecb2f0ce9)) (q (w 0x58e08e8137129a 0x8fa0b2c4bb0021 0x11e438d87cd0106 0x6fc3f687f709e2) (w 0x8dc2fa88a0834b 0x13d43f080370156 0x69438d81bf080a 0x69630287ed0fee)))) (q (q (q (w 0x119c6e881631435 0x228c08384eb142e 0x3fc33988a10faa 0x2743f687f7034a) (w 0x1fa408680b10efe 0x41e30286031002 0x26cc1708959043d 0x3dc07f86731192)) (q (w 0x195c316841b01be 0x1e7c30980030d8a 0xe09b82fd0fd6 0x1cf423889f702c1) (w 0x16dc085800301aa 0x1b403780d30382 0x120c47b88af0e36 0x1dfc04e87ed0fee))) (q (q (w 0x1ffc3f4810d0162 0xe08387ef0c0a 0x704278823f142d 0x1e8438d806b0eca) (w 0x126c08e8145030e 0x2743f687f70846 0x43425d80b10efe 0x992001c0030fe2)) (q (w 0xaf41df8219013e 0x59423884f50e36 0x26407f82b7037e 0x18ec45186690ce6) (w 0x1fb43fb87f50006 0x18143ff810d013a 0xe4cf87e9020e 0xb6a04fc2db1741)))))) (q (q (q (q (q (w 0x1cdc32e40df89f6 0x10b41c840f78006 0xc38d87ed01ee 0x1d403d87a08007) (w 0x1fe438d87cd0006 0xe30287ff0b6e 0x209207bc22319f9 0x3fe004800d1932)) (q (w 0x1ed2083c37116d1 0x4360cd8e63163e 0x3820b0c19f050d 0x22820b1c7f71306) (w 0x12f4260816313a6 0x58e3ff87ed0fee 0x1fdc3f688e11141 0x139a0d2c423148a))) (q (q (w 0x6fe04e83f71512 0x1fcc25c86050ccd 0x137c1a487ef037e 0x12841c281a50e26) (w 0x126c3278a45068e 0x1b0c21187ed0cc2 0x180c33341a58fee 0x6fe38b842308de)) (q (w 0x120443e85291141 0x1c4c0df87171322 0x53c3d080e9004a 0x108c22c87350936) (w 0x20044628bbc8447 0x1d7c08e877f0446 0x274612849b13be 0x116c211845901a6)))) (q (q (q (w 0x1cd438981bf0fe6 0x1e8464881a48447 0x291447087651306 0x1fdc39a84230fda) (w 0x74053871a847f 0x61c069806b08b2 0x228c3bf809d030a 0x116c27286b5029a)) (q (w 0x1e841e283cd0eca 0x4740a3814f09b6 0x108c04e8667047e 0x1bbc25084dd0e6a) (w 0x1ffc29480e0814f 0x25844c8887d06aa 0x28340df87f3014e 0x1fb40a787a10eca))) (q (q (w 0x29e3fb87350846 0x9c29481630349 0x1fdc3fe87a9141a 0x108c377823f0cce) (w 0x1e843bd849681c3 0x29c377823f01c2 0x3865b987f2814f 0xd6422d81bf0fde)) (q (w 0x53c1a487a10eca 0x237424d8223070a 0x108c04e8735014e 0x20042598368814f) (w 0x27426e84810c02 0x278c4cf41a58efe 0x2740c2863b0da2 0x34c07481a50fe6))))) (q (q (q (q (w 0x1fec361835d08b2 0xd0c1cb839d0fde 0xe1405384f7067a 0x1d9424d811d11ba) (w 0x277c3bf8c250ebe 0xccc4da41a58846 0x126c08e84fb188e 0x1b0c20087cc837f)) (q (w 0x29c04e80d3037e 0x277c3bf845b1406 0x69450b87f30846 0x6fe3b287ed0fee) (w 0x286462388eb0f99 0x283450181a5037e 0x23d407041a58846 0xd541ae87ef0d86))) (q (q (w 0x27422c8a190692 0x29c21187f70fda 0x1d9422d88dd070a 0x23741d087de81c3) (w 0xc3f9876508b6 0x61445186b50f82 0x2740d280ef0efe 0x126c08e80e101a6)) (q (w 0x26d43ef41bf8846 0x2a441f681bf0d86 0xc45187f30d6a 0x3bc3bf87c1030a) (w 0x116c0d280e101a6 0x29c04e8a030eca 0x1e84211849b023a 0x108c46e849b00ae)))) (q (q (q (w 0xb7c2ca809a81c3 0x2743f4830116be 0x34dc361409b9002 0x18841ae871b0f9a) (w 0x7643bf8a0d16fe 0x47404d814f029a 0x2584223875f11e2 0x12840538423171a)) (q (w 0x2a74360861d07ee 0x1fdc0708a090fe6 0x27422d87ef0fda 0x7645068ca08137) (w 0x2c407a414d829e 0x58c0a681fb000a 0x10f4053815909b6 0x11d443e87ed1412))) (q (q (w 0x26c19e8a0f08e6 0x5363fb842301c2 0x1fec64887bb0f99 0xeac1c2806b13c6) (w 0x13140a388010c9e 0x29c27b814d0ebe 0x2a7435a89b307ee 0x1fbc3f68a090fe6)) (q (w 0xcf4507809d08b6 0x26c3fb842301c2 0x228427d87fa829b 0x56627b880113c6) (w 0x13143af819d0aed 0x1b0432180a702b2 0x1fcc54e86b51366 0x116c3f787ed1412)))))))) (q (q (q (q (q (q (w 0x11d439e8473013a 0x26c19e8a0f01a6 0x1fa43fb842301c2 0x52c1b2414d829a) (w 0x4745bf877f01de 0x34c0a6838511e2 0xfdc04d833d141e 0x1fcc2508423013a)) (q (w 0x1fb43fb80e11412 0xe8c0ec409b8fde 0x536501809b014e 0x5343278a6f03b1) (w 0x1b6c05387bd1406 0x26c07087ed0fee 0xfb45bf877e8137 0x4743d08ad90296))) (q (q (w 0x288436187f30d16 0x1fb404e84df13ba 0x128405384230fee 0x1e3c069876501c2) (w 0x2abc3f9414d8136 0x1ad44ea88010972 0x157c31d88a312c6 0x1dfc3af855b14c2)) (q (w 0x52c4df877b0fd2 0x27424a87a11922 0x34c3b280e10942 0x26c0a687ef0f1e) (w 0xe9c0ec41598846 0x1d9405381590c9e 0x342438541598136 0x1fbc250809d0bd6)))) (q (q (q (w 0xc0451087f3029a 0x25844008b8d0ebe 0x1c4c05386c306a6 0x1fb407087f70136) (w 0x6dc1b387fe829b 0x1fa4180814d0b2a 0x1e3c2508423013a 0x1fcc5c6875f0a3a)) (q (w 0xd4c4b088011442 0x26c38980a70d86 0x5643f680e10fee 0x14c12b87cc81c3) (w 0x3843d086df0ef6 0x108c0ac86c30a46 0x26c3898765014e 0x1fb447081108137))) (q (q (w 0x6f438d40a78fee 0x2f0467d87a081c3 0x774050414d8a02 0x8bc16d848715aa) (w 0x71c3008d8d029a 0x29c2d1812b039a 0x10409580e10f9a 0x2860a287a08083)) (q (w 0xb8a070c4a71205 0x39ac6118585043e 0x24ec309865701c2 0x1b0435a80d50c3a) (w 0x1b41fb8a9d1522 0x1ac6e887ef00de 0x1fdc04e87eb0f3e 0x1cf46c681370686))))) (q (q (q (q (w 0x1dfc02087e908ee 0x116c2d187f3014e 0x1c6c0418dd081c3 0x38452f83f70fde) (w 0x27422d81371b1a 0xd0c2d187f30fee 0x1fa43bf87cd014e 0x159406340e18082)) (q (w 0x279c1e8414d87da 0x1fec567839d0afe 0xe1471a41598fea 0x1584280857b1706) (w 0x1c6c03381590a8a 0x1cf4400893905fa 0x187409584c308ee 0x1b0433d86b712c6))) (q (q (w 0x274053814d09d2 0x36342d187f308b6 0x1043f480e10fe2 0x86431a41598c02) (w 0x297c17087a100d6 0x154408e814505fa 0x13a4360861d0fee 0xef43008801013a)) (q (w 0x116c6c6814d02b2 0x1f3419e85a30fe6 0x4ac02087e90efe 0x44407087f1014e) (w 0x3bc37a81968083 0x4ac3e680410116 0x4ac37a8040814f 0x3841e7836481c3)))) (q (q (q (w 0x1f34020812b014e 0x29e06080188083 0x386286850b0bf1 0x386070860515ad) (w 0x3843fb860503a1 0x4ae2388b4a81c3 0x25a20a6c4bb1849 0x2b5a0acc1ef04de)) (q (w 0x56400c891d0c02 0x276a0b1c50d0a16 0x696232819d81e6 0x221c2a08e431995) (w 0x3840f681ef03d2 0x24742dd8cd0837f 0x142c0f785bd0fee 0x71e28681ed03d2))) (q (q (w 0x31220b1c01902c6 0x8c42818e290ece 0x640e3815918da 0xd140f685110a16) (w 0xa9a0e6c1630a1e 0x24bc04c84e5056e 0x2704386870b0cf6 0x1d9c42984a7037e)) (q (w 0x1434288850b15ae 0x1f2c17e80e110c2 0x7b40f781e902c6 0x71c0e68871101e) (w 0x58c48e815882c7 0x64286850b038e 0xc141c8876e82b3 0x210c3e5847f05ee)))))) (q (q (q (q (q (w 0x27845e0860110a6 0x16fc43c886f0ece 0x21c43b587f70b72 0x142c00c805f038e) (w 0x209c287850d0a22 0x21840f681ef03d2 0x255a02fc15901c2 0x1ed2070c9530976)) (q (w 0x23f403b81599932 0x6fe54a84e682c7 0xf920e3c7c314f1 0x93a0e6c07711ce) (w 0xcbc04485a903aa 0x74600c844b0242 0x7a60cd81750055 0x296a0e8c1d107d5))) (q (q (w 0x2cca0f6c8af026e 0x48419781ef8f86 0x87e0e880190896 0x16a40ea824f0125) (w 0x484197821f00a6 0x62049c1d10896 0x484197821f9666 0x88e0498aad0896)) (q (w 0x24c03b82a904a1 0x74411180590446 0x178c23288988447 0x4841288d390d2e) (w 0x100c20f84390896 0xcbc1f4840511ce 0x16404980770446 0x88c6a2805f03a2)))) (q (q (q (w 0x24e197844b0242 0x486027804703d1 0x74642781ed1015 0x1ae20e6c05f0399) (w 0x1c3c00c41bd837a 0x10140e184f483d3 0x8fe02a8d388447 0x3412049c44f0125)) (q (w 0xe140df426f804a 0x9c4eb83eb07da 0x239c7014273803e 0x17c20f844f065e) (w 0x64044800e854f 0x3a15ec0e9054e 0x3a415e83eb074a 0x9ca153c2a7089e))) (q (q (w 0x9bc00c42bd894e 0x9be04982a701ea 0x1e2c3c48c2b04e5 0x139c355880a84e7) (w 0x26c40ff8d8c854f 0x620ffc6a7065e 0x24c0ff42d596ee 0x7fe225844f04de)) (q (w 0x77c0f081e31161 0x24c19780e905c3 0x2062171c05f04de 0x34c0f682bd04a6) (w 0xaf412981d0857b 0x16f43f841d181a6 0x105413981d1057b 0x7c1f5838504de))))) (q (q (q (w 0x113c04982e301ea 0x74613780930d7e 0x29340e882e3099d 0x15720e8c44f03fe) (w 0x7c16a81d503b2 0xcbc0e889e90742 0x2dac6c641d1889e 0x24c137c5a903ff)) (q (w 0x2f240e884230a02 0xe8c1374273889e 0x24c211850104e6 0x7c1d7426f83a2) (w 0xb560498e9e84e7 0xcbc20f88e70e29 0x113c225879500be 0x24c6c4832f05aa))) (q (q (w 0x21740f6881885ab 0x1fc40f687e885c7 0x2e1410743018b7a 0xc02107c0251352) (w 0x15c0de820f084e 0x26c403b83eb070a 0x266c01280f5146a 0xb54049841501a6)) (w 0x10ec1a181d10a02 0x112c22786a7086e 0x74428081ff04de 0x578126)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,34458297019150210945146923),(1,123707273224246),(3,1026919682631073927),(5,1026919682631073931),(7,9664807046),(8,121510666289266),(10,788217349924118560),(11,127242025229758921382625287),(12,174),(21,86871888756769),(25,65289410570967669760229511),(28,139100704653370),(29,6383294109016499798155),(31,86871888511009),(32,119309226369078),(33,827043686533867342118183862342),(43,8265091718353312211059),(47,229),(48,936862535705043083),(52,6899870500373311791134),(56,8486497689285307252936),(60,100065826226209),(62,1040445877024596103),(63,123155503128600),(64,16643448862),(67,571994797150521736083195265138),(73,950373333110866071),(74,7600846779573194645648),(75,126458871070816),(76,1441220604195176480),(77,120408737988662),(78,12214255649),(79,623992812752063723985691918504),(80,8080493645739030790198),(83,1532063),(88,12215115830),(89,1508759207657734176),(92,75264192533139554221342835),(93,11806956645352944926752),(95,127242468005662085500534803),(96,12550791327),(97,1392806),(99,927841585306673206),(100,1558361475654434842),(104,65289816399338940839149704),(111,9298217486068189880434),(112,8302021228702559617179),(115,37782916774041237999403034),(123,113811198943371),(124,15100739608),(126,123708346933398),(127,123158389833761),(129,75264229494205337832972438),(131,127008157278374),(133,1117014218254172342),(134,8264857503684025384993),(136,16644489331),(139,34458075608697675058839570),(143,15503646859),(144,66496749916543816112889889),(146,8043618172539943247899),(147,69823878811473871608455283),(148,9335174021861613166706),(149,123709152288921),(156,138553901629564),(157,1134992876326101023),(166,1013430326775996573),(171,4462669911486872350414054800588938),(172,1008893187211706401),(174,1445724207648178236),(175,309514329630138465305336471574),(176,1013431422796701725),(177,8265073677015761076257),(178,1013431426018943090),(180,15435522103),(184,126456320933946),(187,623988277582909994478114914452),(189,1022413333821907082),(192,1277980),(197,10551893411576601034759),(198,13893066891),(199,86871888822305),(202,96217938190369),(204,9334894775044075135090),(206,837770147750010995),(208,37782879903082083833339933),(210,74961887156151062975373409),(213,15436882102),(216,136354542829692),(219,616567892599378012461369319538),(220,37782326473739374294351901),(222,66496713050082214595928203),(223,29319845736436971480891424),(226,788217356501565579),(227,932353986262057099),(228,127558852591799),(229,161631833481222),(230,64080706301457851414093963),(231,30225580726326077035724806),(232,8670978636972389810327),(233,106663836205190),(234,106664104640646),(235,69823288434587174737920102),(236,15234842758),(238,1022419930287661190),(239,106663970422918),(240,106664238858374),(241,106664775729286),(244,106665178652806),(246,27506087995559712257204246),(247,914337388729319558),(248,8412526041763293757582),(249,1058448728715944075),(250,1522279351851835410),(252,113811198910599),(253,8634062628074497851506),(254,1121499123834757255),(260,8523413684433464967302),(261,74962071826278523992588402),(262,1035927981128999046),(265,7969817691493806317718),(267,136349911769116),(270,2435231450148756340742),(271,106662158483590),(273,8302025743848468324497),(277,7158160957199395152010),(282,837765199746654346),(283,62871780292669494613074056),(284,1053944578930204810),(285,1053944579064422538),(287,1040432129639563403),(288,1058470170803470504),(289,1040432681274695731),(291,113810057846814),(292,9187528014428624052377),(296,11409866894),(297,129205166858375),(303,10403037323),(305,41210814522687379435491578781647724576),(306,1392782),(307,136350045986846),(308,100617462112370),(309,102816485367922),(310,102816619585650),(311,8265127749352642822295),(312,100067639189619),(313,70730204160225928736227463),(314,1950076232918024206),(317,12986944727088460570656),(318,136904701427881),(320,8670956105778502656114),(321,128150416794022560659816468),(323,123709890478110),(324,29319366044502370287796238),(325,1950152650922614810),(327,136351187067000),(330,87421711728779),(331,7969808679346279465096),(337,68916852234211894783967389),(338,126454307119132),(339,58490575534829019647631834137311305750),(344,1032479775902164654429017956383),(350,119858982183002),(353,9150125523854927757336),(359,86441553675610017862246425),(361,9150621011631817146488),(362,950373331433087006),(365,1135036313881764015),(368,8412589096004085661811),(369,5111707018196975146580953457221654),(370,10588994080701988208666),(372,129205167120553),(383,9298276030116109803634),(385,1117019716348928135),(389,96723215838844011999059999),(397,1121496924475826326),(398,1634859997224099901),(410,14499591248083033849922),(412,788221754682327190),(413,1017930623036211314),(416,13490135175),(423,1468229558448218118),(431,1035941177416278150),(435,4612231007314788188192),(441,15637995687),(443,1008925627570028688),(445,104579868404599722252656671),(446,571983612963129055019895357466),(447,127008089956487),(448,3579064710502268796942),(452,1117019716349010086),(453,37783138157505163081015310),(455,8670816494190054449266),(456,7158183480145334214790),(457,7343049349592778218679346689310730),(458,12175328519691929477130),(460,10551803340134145040398),(468,1117015863494377505),(470,113811936895034),(471,8634058125027579117706),(472,1053962173398212746),(473,1117027413668823244),(474,13577290083641345040455),(475,136129065463146919049809389030130734678022),(476,542281209391555010140188172302),(477,12765709902292852555850),(480,129207784546474),(487,788217906391654539),(490,7637825843261500375206),(497,13960339651),(504,1657393389329047629),(505,8276094665860160089353458796740640),(506,61356564428173929672564767),(508,30226724537062932370325538),(509,1058470171944280203),(510,68917073694233166850736242),(518,117112015798416),(519,123159329751184),(520,70730573000523566361731244),(521,37781108803955435071840270),(523,8523229028602338467990),(525,194621209362531),(527,14295916658),(528,120410819158130),(529,14698569842),(530,119860996235379),(531,123155906789409),(532,1040455772025577647),(533,74961665934849711505858695),(534,127005338247303),(535,1121520566325100658),(537,8634058125027579355278),(543,824254950284402785),(545,14832607381),(546,1013423729169260689),(554,13023964324822814253135),(562,1117019163707097185),(573,9187505488733100589209),(575,69820078250701754777329724),(582,65894427117300319712903283),(584,136904366006386),(585,10551785325185745502233),(588,1058472919313989746),(591,117269494288334069109948482),(613,7674566196924947456136),(614,986395533261389980),(615,123155906756641),(617,1117015863493845025),(618,1040434330541809778),(619,3984965147614998290464),(620,7158183480145870897266),(624,127008090169494),(625,124259512238194),(631,1013393482733314071),(636,1504255607157866510),(637,129208120270962),(638,8375664078813198925959),(639,15436898419),(640,15705333875),(642,4427691511732232421410),(651,824258249557745814),(652,1359887),(655,124258908258418),(656,71334740861516985543000203),(658,70428341721281187001417842),(659,1121522765348323442),(664,1414199006430838810),(666,1269899),(667,1621361843598311496),(670,1040455772629557383),(671,9150418327108396056727),(673,136355079848104),(676,7674606730971398152332),(677,127558852403335),(682,120408268431474),(683,123155772473377),(689,1558330689396105298),(690,1040451924406165709),(691,37480722275694266527842370),(692,29319845736435871566487583),(693,1139539913509134509),(694,1058458625931337901),(695,100616052662417),(696,138554371817644),(697,138554371571884),(698,10552578042283247788058),(699,12214255646),(700,102266796138554),(704,517286689366230118061172669833153459150879),(707,134705409843314),(708,134705409581170),(709,124808731189362),(710,134155586912370),(711,134155586650226),(712,134154512908402),(713,123155503652897),(715,8412701696994047139994),(717,15503646887),(718,1040455772629491847),(719,13724918087124272185396),(720,1116999372497830022),(722,136905641074802),(723,4612167953620262150173),(724,116009685147786),(725,10201341985),(726,9150296712870456139806),(727,1117027411990839411),(728,8264983614370068307998),(729,1135043461982617780),(736,1751966233396035638),(743,1135035763991093344),(744,8634058098081557733406),(745,15503515783),(747,86871620321313),(755,11585118278274758623263),(759,8080610766818475344011),(760,932341340804661275),(763,61057211016662830317445259),(764,127558852821175),(765,15975668589028874379286),(766,1062978720179241074),(772,14351864145614343323654),(773,13024189537235346120726),(774,14499438098204019736582),(775,23576488605835282509545478),(776,213311967100962),(777,14942159955973048975366),(778,15089733908562725388294),(779,224856839192610),(780,3481969),(781,86747179741253554395152410),(782,3547451),(783,124259109355634),(785,1117019166458757153),(786,9298276030114096889970),(787,136904701452438),(788,87421443293329),(789,14462490561363849658374),(791,3449113),(792,12282085511),(793,118760746180743),(795,12282380423),(796,1058469622188753101),(801,3547423),(802,1765477032278147126),(803,1837534626316075062),(804,3187015),(805,12323397862743259406350),(806,24181431311140196295327758),(807,120410080493682),(809,123314123386405014953541657),(810,27506087995559712257204238),(812,100615447625752),(813,1017928977057505394),(815,3219787),(817,270246216292581401),(818,14315123807345938333762),(819,9298276030116244635762),(820,3416379),(821,842273746773524594),(822,3121467),(823,3350845),(824,9262121027),(829,3547457),(830,14647165200672710262850),(831,1121511768218574962),(832,122408351372412926619615298),(833,86870680715294),(834,126453099315302),(835,15052993570294320398402),(836,1032495794575179479080858001434),(837,1058466323049865370),(838,8043618185727237677083),(839,454634856505781752285016908601761049657410),(840,85771169087516),(842,4549806655356813774617112663118893514687528970),(845,3481935),(846,3514703),(848,8301958157414907936913),(849,623996741871657937073956601970),(851,981903480251269235),(853,27808651527885493341773846),(855,3514715),(857,136348703965304),(862,123615100291544634567647238),(865,15705358563),(867,7674534665130150518817),(868,3383655),(870,297140974714950986839901093940),(871,1237127),(872,3416427),(873,1058473471284658290),(876,7674768860558251925640),(877,1026942225639678146),(882,32342381650910976496230442),(883,127007687368839),(885,1008919576832491553),(886,842273745968218226),(887,124259646742642),(888,14020966716625668972576),(889,1040447525755445386),(892,124259109585010),(893,1139531116342124698),(894,37783211994004011390222362),(895,1026919683100868776),(896,12323397934212723630154),(898,1121525515335311474),(899,4462655047742850250367179798225035),(900,126457663111246),(903,873801143792525446),(904,1062978720179503218),(905,120411020378226),(912,102816619053134),(916,1013426478418354370),(919,12987070831177367224352),(922,1017933924792713330),(924,83572145831960),(925,124259512262770),(933,837770147146154099),(935,9298217486069330952306),(936,8412566580757211185309),(939,1121520564580032626),(940,1139547610090455154),(941,9298001285247925452954),(942,76171477238698530483658866),(946,120411019862130),(947,134155586986098),(948,842274297670066290),(949,1099002566443196530),(950,846779546565165170),(953,138555109695602),(954,1017928976990388338),(957,120407999996018),(958,9298212975317508284491),(966,4746623626894130250691623292198944),(967,120411019985010),(970,8523368653936427319490),(973,1116978477212639263),(974,1040456872140914830),(976,100064820248630),(978,102263843504186),(979,104576031409769848825667615),(982,113258959781966),(984,119856029548634),(986,123154564431968),(987,120410550640754),(991,981897974974726225),(992,8117553796211801309340),(993,111612175433867),(995,136901480038553),(997,1135006073687965820),(999,119861331779699),(1001,13893132447),(1002,136353335009462),(1003,12550758539),(1004,122407096840658888262115334),(1005,1117019716349272262),(1006,1711489362825216060),(1008,8412728729037172129949),(1009,2213861508018545573910),(1011,56524071293057989585592434),(1022,1026941121899708530),(1034,129207784562827),(1048,1288112508703596570),(1058,1139534963089514610),(1060,927843784329928762),(1068,871584747920597216432744775712),(1075,1040445322906624081),(1081,9298167939323516395550),(1082,12349530247),(1087,136355147202666),(1088,68915671624569631903293579),(1089,11745321099),(1094,1139534962821079154),(1095,9298167922280885215325),(1097,1121520564311597170),(1098,118760544854169),(1099,1504255607157899334),(1100,126458870521952),(1101,126457729900646),(1102,65288746528717261354746001),(1103,12550774926),(1104,16644882614),(1105,3383583),(1106,37782289436121743336136726),(1107,1058472919582457970),(1108,986402131606364295),(1109,1035914782559707169),(1110,76171477238696330990370930),(1111,10551947470165694996502),(1113,986402131606118542),(1114,1058459725644292241),(1115,136354878718048),(1116,8264979067335235330075),(1117,1058472919582482546),(1118,1026940025743884441),(1119,13892706439),(1120,1585320401054597151),(1121,8486484160886587252763),(1123,3579078221848289452046),(1124,3383611),(1125,16980426934),(1126,102816686727334),(1127,16644882547),(1128,63474139989883294159470606),(1129,126458870571104),(1130,1058466873409683663),(1131,129361814882669232803545114),(1132,9150625517433353994438),(1133,136355146809450),(1134,120960977551474),(1135,118761216139399),(1136,1121521666105114818),(1137,8412692695292820635790),(1138,3984965138268276998214),(1139,8412670175645416308881),(1140,8486484171884925599859),(1142,12282306727),(1143,126457662562382),(1144,995408780903792754),(1145,136354878406714),(1146,4766935778193287563822671420997746),(1147,10551947470165694996494),(1148,10551974509357457203214),(1149,1058448728716075162),(1150,123155906691105),(1151,1044962120431952007),(1152,106664641511558),(1154,986375739636015218),(1155,128658296979562),(1156,100615985512590),(1157,6863017558368448749683),(1158,76171477238698530349047922),(1159,127005875388566),(1160,14027399318),(1161,129758144094347),(1162,1026942225169916054),(1163,2629947),(1164,76171477063055942838435954),(1165,37782510797050629058805791),(1166,1044962122311065775),(1167,15503655095),(1168,1139513522008596634),(1169,5132014186905821114195706867966066),(1170,87971601793177),(1171,13893132430),(1172,113813212414094),(1173,8523413677836462268531),(1174,57491443542417847953778846112267059206),(1175,3514721),(1176,117570471193471488694116358),(1177,1445708812874547232),(1178,37782879903082083833348125),(1179,1715940181464776736),(1181,3383643),(1182,2892123),(1183,4746648415922599919727565132546193),(1184,8634067138824910782578),(1185,707150362641645626),(1186,37782879880570134352855066),(1187,138547727220860),(1188,579421832554398342737652990090),(1189,127007553347786),(1191,127005875364010),(1192,8412728724089973891266),(1194,102816485294234),(1195,14765744323),(1196,13356005718149586182223),(1197,136353267761230),(1198,96218878451851),(1199,1040432131183337622),(1200,9335079443522806939842),(1201,3416445),(1202,136351656951838),(1203,846779546564870258),(1205,846779546564911218),(1206,896319142465953906),(1207,842270997591875723),(1208,12282290311),(1209,100615381401734),(1210,8634062612682207576178),(1211,129205167055014),(1213,1597590),(1214,842273745229897842),(1215,1135030259721445407),(1216,136354475720800),(1217,69823878784449526273507442),(1218,107214867447922),(1219,127005875363982),(1220,3383631),(1222,842273747041992818),(1223,3416411),(1224,1139547610090717298),(1225,1053963273782313099),(1226,1044962120432017583),(1227,1040432130981970062),(1228,1058473471284396146),(1229,118760544723082),(1230,1035946675645563080),(1232,15503745190),(1233,941352938038853665),(1234,1121516714007257202),(1235,1035928528602734689),(1237,8486340030308973068315),(1238,1135030266030686301),(1239,842273197286178931),(1241,3383659),(1243,770203506942501000),(1244,986375740105891990),(1245,87421711761561),(1246,8670960626972531114098),(1247,1058466319492538482),(1248,1711436585058926652),(1250,109413152374919),(1251,65289669010057027776749704),(1252,113811668459574),(1253,102816753819802),(1254,1058472919515086962),(1255,2213875032012842336282),(1256,7158160953350030549130),(1257,71032915325061543570718834),(1260,1932097572362117152),(1261,6863013050369096867955),(1262,127008090243279),(1265,1630371791766306890),(1266,129207784136843),(1269,129207784038539),(1270,96218408665131),(1271,129205167054990),(1272,14496686215),(1273,3481963),(1274,1139535512979595432),(1275,117108257243250),(1276,14698438810),(1277,13892837519),(1278,13892706443),(1279,118761148981398),(1280,123708951306390),(1281,120406120915058),(1282,127007486197902),(1283,1026934524561440903),(1284,8412728729038447386818),(1286,14094229639),(1287,1026942225169875094),(1288,986391134678147211),(1291,1026944424662892738),(1294,136351858401432),(1296,8412728729038447247554),(1298,932356186829086879),(1300,87421711687819),(1303,102816283836555),(1305,117570471175457090184601610),(1308,1013405584341549195),(1309,14094508182),(1311,11409686670),(1314,120410617782426),(1316,124807925784691),(1317,27808651491856696322809878),(1320,1292566082363932698),(1321,856711332602670283501880361034),(1327,29319698112917294823981070),(1330,68916557171886655438127242),(1331,62871522074282909435568268),(1332,127007687565462),(1333,12765709902292852490266),(1334,8043600154838469697559),(1335,114363102093451),(1337,873796745745973382),(1340,932356186829086859),(1341,222108060123170),(1343,1657384043413250121),(1344,4206308054402073018419),(1345,1360011),(1346,1013412731167154318),(1347,15503999111),(1349,15772000427),(1350,11745288327),(1352,29319698112917294823981078),(1353,1657384043480358991),(1356,127008761233591),(1357,12987052816778052313120),(1358,1585320401054588960),(1359,136904701657289),(1361,15503646890),(1363,1040432130579177622),(1366,13892722831),(1367,1585320401323024416),(1368,71032730812578761746538634),(1369,554659403109128001300809891854),(1370,4612203982417885093917),(1371,15503540393),(1375,8670987648018525962395),(1376,1121523315976364201),(1377,981886983952621711),(1380,914318695958003851),(1381,14497235079),(1382,126034464707929516676702239),(1384,115462614106247),(1386,127005338452137),(1390,10551947455322220896270),(1391,67707963312575267686416417),(1392,109413756493959),(1393,12416532649),(1394,1121505171148685462),(1396,11806479189566818615319),(1397,4611951761044053114905),(1399,13578388964699202461728),(1402,205065629892642),(1403,104576695564619044209549341),(1404,15503646862),(1406,68916852324294334302339214),(1407,15503646735),(1409,4612208486017445355549),(1411,1040456320774693015),(1412,37782879880570134554337340),(1414,9298140911124588765262),(1415,1035943376841785487),(1416,1135036313882042570),(1417,1035943376841785478),(1419,138550948626493),(1420,4206308040108220506130),(1423,87971601719431),(1426,129204361478283),(1427,100617059156103),(1428,123705729687694),(1429,1040432681274695830),(1430,127008090022023),(1431,1878069771875745852),(1432,1657393389530579024),(1433,873794544507895942),(1435,10067058771),(1436,1392655),(1437,14094033031),(1438,8670843515787483144362),(1449,126458468417626),(1450,2744641),(1453,123155772538913),(1456,14496194631),(1457,8265127720761850642528),(1459,1558361475721682970),(1461,127008761307302),(1462,936862532618076299),(1464,71031550081329411241623686),(1465,3579064710502537543712),(1466,1135043461982617789),(1467,1058459725174530187),(1468,127008089751687),(1470,7342241038884070309920),(1471,29319845686869884500394006),(1473,127008761389254),(1478,8412710713539151020189),(1480,66497598520821549844570252),(1485,127558852665510),(1486,75264635318065311360942248),(1487,37782916796570231252451357),(1488,8560329705972183711912),(1492,1053962173465305238),(1493,113808983597131),(1494,12765556771658043711519),(1495,6863017556719449718934),(1496,13893034119),(1497,15772115115),(1498,1008892086827352125),(1500,115462613950599),(1501,7600896314770914394139),(1503,127007485976711),(1504,127008761045127),(1506,1116979579208007713),(1507,788217906391597191),(1510,9731956875),(1511,11745411211),(1515,8375664084311025746090),(1519,11745353871),(1520,833262149740863630),(1522,1013397337601654926),(1524,9150566928848098377817),(1525,12322906976431257542726),(1526,12322906976431257542670),(1527,96217939001479),(1529,100615985381510),(1530,100617260753031),(1531,136354878668890),(1538,1053929182612791326),(1539,972892980448051352),(1540,96218610016391),(1542,788223404419457159),(1543,8412728724089973784721),(1545,990912328102027403),(1546,1058466873409249419),(1547,8412728727938801459403),(1549,1053944579802652841),(1555,136355079987368),(1559,8523233530552564129959),(1560,1121523315976298665),(1561,129203220455454),(1562,1121524412602171542),(1563,128104850071694),(1564,74961924229792541808378024),(1565,777488611213829415970521333810),(1569,129361814882668681235767322),(1571,8634067138824709456076),(1572,8707921672962785788108),(1578,1873550777474736160),(1580,1035941174060302419),(1582,37782879903088682245521440),(1583,1630371791766306858),(1584,1117019716348870822),(1586,1058472370967634059),(1589,7158165463547801493642),(1591,1116991675178483832),(1593,13087727775),(1594,13355924648408021327914),(1597,8412728729038312980637),(1599,8412557571359201657000),(1604,37782879903081534144643101),(1605,1012654900665982928595003260938),(1611,68915671629080378624761991),(1614,6752310067928769839134),(1615,127558852329607),(1621,101167352111239),(1622,1040432681274720431),(1623,1040418382992457758),(1624,1040432681274695839),(1627,87421308977176),(1628,1026919682631098536),(1632,8265123242997524987979),(1634,11745411115),(1636,1008905284121591904),(1640,1035926881885814886),(1644,1842027227270045730),(1647,1441184869798633497),(1655,123315045737123898500644930),(1656,62871558931738411075223692),(1658,9150625516331694743727),(1660,129207784300683),(1663,129206509232267),(1666,113811198886023),(1672,11745411087),(1675,297135835857880420980431011864),(1676,777460802746696892727100358698),(1678,103916131229862),(1681,129204361732262),(1683,96218677125259),(1685,12550774955),(1686,1360014),(1687,1135026962529263709),(1689,13020512411),(1692,127005875323022),(1695,100617059377294),(1697,1062978719373934731),(1698,873799495061684358),(1700,104576695564622343550132250),(1703,309517351944682983435171766286),(1705,136351656935452),(1707,15571148995),(1709,981886983952621703),(1712,66196547657538609962229900),(1716,62870046285209169762017416),(1718,1053967119656738954),(1722,1053955570891857998),(1725,136354878177310),(1734,15436529779),(1736,136354073067610),(1738,138555109589116),(1739,128658296430698),(1740,10551974491763392094230),(1741,129204831371294),(1742,136351925583930),(1749,9298086840441269624910),(1750,114857251076358489888112700),(1752,8486448143090188738710),(1754,66800715464475091397607563),(1758,124806851911818),(1761,16644178035),(1765,127008090218646),(1766,1026919682631073959),(1772,986376289995858059),(1773,8523422696578978332811),(1782,9150625516330956480680),(1783,127005942538415),(1784,138553901154425),(1785,986388934379659398),(1787,129204361732238),(1790,32342344752912630836101149),(1794,129204361502859),(1795,1135036311733878918),(1796,9298032815391642828934),(1801,702637417165496353),(1806,932341340804563078),(1809,14094090329),(1810,824254949747802251),(1811,100615985512587),(1812,113811735830663),(1815,65289853522512868277403784),(1816,1769667),(1817,9150458859503632859270),(1819,68917073739271363154796738),(1820,127007687565335),(1828,9150625516331694375046),(1834,1414215499172503602),(1836,85772108693537),(1840,8458388797232750554108603306311706),(1841,87971601817739),(1845,12765561280206010277919),(1846,136354878570574),(1847,126458467917914),(1848,1589839395119923259),(1850,1053965468711075873),(1866,1135030266232520905),(1871,126456052301854),(1873,1008926173902356513),(1879,16644177975),(1880,16644489360),(1882,1117019714201510022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fe0b886ab16a5 0x83e00c838514f1 0xa9c35a893b0912 0x1e541f688e70e4a) (w 0xcbc20f841503fe 0x239c69741ff80be 0x2d4c6c887950c02 0x7fc197841f109e)) (q (w 0x9bc16a8057031a 0x34c049844b089e 0x83c0f642a780be 0x129c3008818841f) (w 0xa9c107880b1b3a 0x15c0c681ff082a 0x112c227826f05aa 0xd1a0ffc0d30126))) (q (q (w 0x7341cd804d19e2 0x13602f88e700ee 0x23f203bc16902e1 0x3d40ff819b009a) (w 0x113c049832f000a 0x3a02bc057083e 0x744137844f04e6 0x20c1d741cd80ae)) (q (w 0x9bc02b81cd0032 0x3a02bc44f03a2 0xfa20e6c01f0106 0xcbc0e683af1c6e) (w 0x6402f8057089e 0x7463018e06839b 0xcbc02b81cd003e 0x107c04982e0839b)))) (q (q (q (w 0xcbc02b83e912a2 0x15e02f844f039a 0x16a402b8d050031 0x6404481c680af) (w 0x289202bc44f00ae 0x3bc2278b330f86 0x6402b8091065e 0x24670e801880af)) (q (w 0x238a049c2b70559 0x71e02f844d08d6 0x1fc43f4815f1001 0x7363bf809d0fe6) (w 0x5e20ffc4250021 0x7fa031c0631b6a 0xd1a107c3430986 0x17c45e426f80be))) (q (q (w 0xa9e02f891484e7 0x285a16ac05f12c1 0x17c53242e180be 0xc1602f88d88603) (w 0x1a8a199c05f11c5 0x17c005434580be 0x1e02f80068017 0x1b6a1a3c05f11c1)) (q (w 0x17c5c6436580be 0xdc602f847a86d3 0x281a105c05f0415 0x17c3ce437980be) (w 0xeae02f8afc8737 0x303a1dec05f0dfd 0x17c63f43bf80be 0xf3602f8c968787))))) (q (q (q (q (w 0x1ff21f2c05f141d 0x17c65c43e980be 0x100602f8dda87d7 0x165a201c05f11e9) (w 0x17c1fe443180be 0x10d602f8c1687fb 0x288221cc05f1305 0x17c63d443d80be)) (q (w 0x112e02f87e0888f 0xa8a0f8c05f03e1 0x17c3a842a380be 0x11e602f88e6889b) (w 0x24fa23dc05f1101 0x17c208447d80be 0x120602f8dcc8823 0x1492243c05f13a5))) (q (q (w 0x17c093449580be 0x125e02f8922824f 0x233202fc05f1411 0xf360f582c7079a) (w 0x130e4ee80571b95 0xc945d644dd868e 0xc941dd44df864e 0x34c5bf43bb864e)) (q (w 0x17c43c144f1854e 0xc9c19284df091e 0x142e30288228a07 0xcca237c46f0985) (w 0xb6a286c08f06b2 0x6b4059450f8c02 0x208c3b1889707ee 0xc8c25084b9098a)))) (q (q (q (w 0x120463040b3864a 0x1804422856b15aa 0x37e27d80df045e 0x130c1ab84fb1705) (w 0x225c4f1881b105a 0xeec356869b13e6 0xc9419186011072 0x16e441a85bd0652)) (q (w 0x206a25cc5bf1052 0x37c39a4511912e 0x22cc1a3452589f6 0x206c38f84c30106) (w 0x278c36a869d112e 0x180441c8525105a 0xc9419184b9103e 0x16f414c83290642))) (q (q (w 0x16fc41485b9106a 0x16e441a850b0fa2 0xd4c21e89928973 0x108c3c787131b7a) (w 0xc843028cf509f6 0x19c2285c4b90fd6 0x142c27585299326 0xc843028cf509f6)) (q (w 0x12e43f584230dce 0x16dc41a450b8fa2 0x142c2a0c8290c0a 0x1086210842e8a17) (w 0x2b0433883a70481 0x108c33f86e709f6 0x1d8a217c4b90fd6 0x26fc3c188031b32)))))) (q (q (q (q (q (w 0x19c406980f10502 0x108c28588231626 0x2dca140c4b90fd6 0x269422d8741035e) (w 0x208c19283230eca 0x264441c45518a16 0xa0441686c313c6 0x190c1e984230652)) (q (w 0x225c34c86d10d3e 0xc8c192850b1046 0x180441c42818aa2 0x10bc2a8c82d13c6) (w 0x1a6436883290502 0xc942858823112e 0x2cc29442818646 0x1b4441689e31072))) (q (q (w 0x16dc41486e70d32 0x208c44b8281106a 0xca419183250a16 0x2ce21184b90fd6) (w 0x19c43bd83a7114d 0x16dc41486e70166 0x12e43f58281106a 0xfb427840b38846)) (q (w 0x29bc33842818942 0x37cc3c181a70502 0x23543458ad1023a 0x208c25c87eb0742) (w 0x2cc40d84230a16 0xa042f787d08743 0x1240a28783084e 0x264c327811d1be6)))) (q (q (q (w 0xe845dc86710746 0x1fac21180b31036 0x12628588230972 0x2ce1938325037d) (w 0x1d720dfc4a706cd 0x129c059428197ae 0x208c41c83f70b26 0x1f1c39086050c02)) (q (w 0x1fac1368049103e 0x13ec41640b38972 0x27cc2db89e31052 0x22b408e848f0d5a) (w 0xc9c19483250dda 0x20d425c87eb04da 0x12440f88390166 0x20a4387899686cf))) (q (q (w 0x1c7c2db87d100ea 0xc841b380f30ce2 0x2cc41a84b90fd6 0xc4424b87d086cf) (w 0x3cc07889670ce2 0xc461b384b90fd6 0x13ec4fa896b1ad9 0x19ac13682af0422)) (q (w 0x1204187896a8743 0x81c1d0888d0ce2 0x9b4157821106ce 0x12e43f583110cd6) (w 0x8442db88288423 0x1d8a059c0b3106a 0x4740cd86af1886 0x38940cb8503038a))))) (q (q (q (q (w 0x207c059880301e2 0x12e43f5881b0092 0xca41928550838b 0x137c35689f319fe) (w 0x2cc40181c50f06 0x1f4440d8049103e 0x2ec43e886710112 0x71640d84b90fd6)) (q (w 0xd5c4cb8b770865 0x1fac04485b71052 0x20d440d80490972 0x20a2108c7d1038a) (w 0x16dc07584711b96 0x69c0d188230e82 0x1fac19383250caa 0x200c024881f0972))) (q (q (w 0x71441a881b0166 0x1e0c04686708623 0x84440d806b0622 0xe6c6de87da811b) (w 0x16dc41484c306ae 0x71441a8211011a 0x23625c87eb1036 0x265c41c82190a61)) (q (w 0x1ac430e81370c06 0x1a6c3e888971046 0x12440f84df0d5a 0xc8c04680b31006) (w 0x150425c87eb064a 0x1ab434d88971046 0x207c192832309be 0x23405988030092)))) (q (q (q (w 0x65c0dd871e838b 0x1e0c25c87eb01e2 0x47448441bb838a 0x225c34c898f091e) (w 0xc9c19283231046 0x1e0c0468049103e 0x6ec25c87eb038a 0x19c41e78a388377)) (q (w 0x4740da819301da 0xc9c247812d0ec6 0x1a644c784df0f06 0x2340dd806b07ba) (w 0x12440f83250646 0x12e43f580b31006 0x118c3008834838b 0x26ec3a0859316e6))) (q (q (w 0x71441183bb1072 0x47409687830ec6 0x1a644c7848f09be 0x2340dd806b07ba) (w 0x12440f80b31006 0x12619383250646 0x283401487cf08ad 0x4fc09e874b0ce2)) (q (w 0x1fac07880490282 0x6cc38f408d8972 0x1fac078808d0326 0x3043e8408d8972) (w 0x225c5aa80ba8167 0x206c059880305f6 0x20a419083250646 0x2343b181ad0b76))))))) (q (q (q (q (q (q (w 0x12441184b90fd6 0x2ec42008670811b 0x1242dd8829011a 0x23625c87eb01e2) (w 0x2ce02485bb1051 0x3061ce83010935 0x1a643688cc50a9d 0xc8c1ab881b112e)) (q (w 0x80c4118329064a 0x1242a285010852 0x2cc3e884b90fd6 0x40e6de8102825b) (w 0x1ac04483dd1035 0xc941918231132e 0x2e6a0ddc4b90fd6 0x80c5b584c30206))) (q (q (w 0x16d441a81bb0a22 0x12419283230d3e 0x1f4425c87eb1046 0x40e096882d0166) (w 0x2cc0ddc2031a21 0x71625c87eb0fa2 0xa141658d230779 0x624069895f1656)) (q (w 0x1242da8835038a 0x208c0468783034e 0x1f4425c87eb0406 0x190c096882d0166) (w 0x16d441a408d8206 0x40e4958dec8167 0x23402486050165 0xf340fe83ea8093)))) (q (q (q (w 0x2ce2e98498811b 0x12645c18cf91335 0x2ce05984fb0412 0x4b619f86050415) (w 0x14e415583b30b1d 0x121c096826f08ae 0x126427d85fd0782 0x4b600680b30da6)) (q (w 0x150c0e2c33d0e9d 0x1641208893111a 0x1b4c10a84fb025a 0x266a059c0b30932) (w 0x2cc24c84fb0fb6 0xd4c13740b38c0a 0x2cc19584fb0782 0x1dd2108c41f025b))) (q (q (w 0x31842a182ab013e 0x17f42b981e508a6 0x2cc19583c1090e 0x13ec09686f9067e) (w 0x27e30182110c0a 0x1bcc312835d03c5 0xcac27d8605068a 0x1c4402c86030166)) (q (w 0xd6c0e8412d813e 0x16409683431892 0x2cc19584fb0e22 0xd0c3a7412d813e) (w 0x27c09685530c06 0x79c1348ba08423 0x30bc120430189f6 0xc0627d89990602))))) (q (q (q (q (w 0x150c1c481e7175d 0xc0627d830106e6 0x189445681e71871 0x75467c82330602) (w 0x18141a2844f06ba 0x180c059832b09f6 0x84404f812d0aa6 0x154c30181c48167)) (q (w 0x6204fc09f025a 0x27c059412d8496 0x2ce26d8c46813f 0x4d60368135030d) (w 0x35602480d51915 0x620e2c1fd000d 0x7163b481c50502 0x68c04980d30fc5))) (q (q (w 0xcbc39c81d312e6 0x1a0c48c851f0f8e 0x4fc0a1811d03ba 0xc2418681c504da) (w 0x24e3b6819905ee 0x13d20ccc4bb09e9 0x107413741c5877e 0x5460a8849c83fb)) (q (w 0x84622c8e2316f9 0x15ba119c06b043d 0x10dc1f2424b8366 0x29440c2428189a2) (w 0xc4638386a08603 0xc863c281a30e85 0x209443583911769 0x68c3cc432385ee)))) (q (q (q (w 0xc9e0d7886a864b 0x108c4de863905c1 0x9bc24384e08653 0x176c105433f92f6) (w 0x2de41ae89cd0da6 0x107c229420b800a 0xcfe4bd8487067e 0x25ec0ea82310031)) (q (w 0x13ec19f83c10416 0x2e0c2c58458867f 0xbc21a2cb7906ba 0xd7424c4367861e) (w 0x1f6a105c20b004a 0x346418f439186ae 0x11921d0c67b0c3a 0x26218dc95f0636))) (q (q (w 0x114a1d9c4a71266 0x12430943bb88e2 0xf3e0248614879b 0x19921eec0490cf9) (w 0x12434343e58092 0xcd602483348803 0x1832217c0490c11 0x12436644378092)) (q (w 0x12e6024868e890f 0x1af2268c0490fb1 0x12410e44df8092 0x13860248680843b) (w 0x1a52278c04919dd 0x12451945038092 0x73e02481ce8a17 0x159a288c0491261)))))) (q (q (q (q (q (w 0x12432945298092 0x15060248d168a63 0xfe22a1c0490c1d 0x1241f943f98092) (w 0x127e024849e87e7 0x2632024c049076d 0x56c27240938126 0x228c31786b50202)) (q (w 0x36433184930c7a 0x1da080c1a70576 0x5fc09240778532 0x56e103874a824b) (w 0x27f41d1800d0755 0x109c30282668577 0xaee29a82ba8747 0x1d7c40081a10fe5))) (q (q (w 0x1cd20d0c7fb0fd2 0xb346f743ab9b1a 0x124e0698188876f 0x153e2fd86c11539) (w 0x154643581a70f31 0x22122a9c4230935 0xefc39945598b76 0x11c409d844b09ea)) (q (w 0x66c41d83250eaa 0x25fc1a1833d0f32 0xd544a345678f32 0x15ae41d80cd04de) (w 0x15ac08a801d128d 0x4ec0d3886b01fa 0x1d5413987990336 0x4ee41d8567064a)))) (q (q (q (w 0xb8a192c08f06f1 0x1e6409d841501b2 0x11dc0bd84590eaa 0x2de45e0835d040a) (w 0x1440081391b2a 0x1b0c2c586e68277 0x9542ef89f0840b 0x2f0444285b71122)) (q (w 0x2fd410082050566 0x108c3be813a8acf 0x159c09c835d08b2 0x4ee5468325109a) (w 0x22442b3c9c515c9 0x4e42db80f30402 0x4ee09d820b110a 0x9b415787e70031))) (q (q (w 0x135426c456b8126 0x1f2c114823d0d86 0xb3416282c90c4a 0xfc3aa80930ad6) (w 0x9b40bf883b0346 0xb164f78018847b 0x8aa164c18700d6 0x9b441d894f045a)) (q (w 0x20643ae80190d86 0x641178b3c8457 0x8ac40c826d1076 0x251c4be82c48457) (w 0x1e620f9c26d03e6 0x19cc45181f30592 0x263417b811d063e 0x147a0f9c229071e))))) (q (q (q (q (w 0x27bc361877d0192 0x13c31d885d131e 0x4744a381851422 0x32b406987e7131a) (w 0x641368769055e 0x21743be80c88453 0x257c10089751626 0x19cc069893b0cd6)) (q (w 0xbdc08e831f0fc6 0x8840f982ed131a 0x8ac16382cb0f96 0xb641e98229056e) (w 0x326390801904da 0x25b43b585d908ad 0x1bb40a489471ada 0x7cc06487990cd6))) (q (q (w 0x8ac16582c70f96 0x1d6a0f9c2b705b2 0x259c4a3830d0292 0x1f2c0f9826d01da) (w 0xb6411582c70596 0x28ba0f9c0c90f32 0x7cc3b489470292 0x32613680c90f32)) (q (w 0x9b43b4896f128d 0x32411e87990336 0x1d54542832683e7 0x274402880e30eb6) (w 0x20ec17a86ed1396 0x32411e879904da 0x2f9443540e383e6 0x6b44be80ed0eaa)))) (q (q (q (w 0x5243bc89470352 0x8f43cc80e3027e 0x4f458b40c98192 0x8044bb40e38292) (w 0x4fe0ad809e827b 0x4f40a4c01f13b5 0x6b607e85d682b7 0x33c27981770301)) (q (w 0x115c0088413083e 0x35ec09d845901fa 0x96413481ad11e6 0x56c15a86050c06) (w 0x80409e8d5b027e 0x1ec00f802300d6 0x524501808f0116 0x80412a820112ee))) (q (q (w 0x23e0798378803f 0xb7a09ec01f0031 0x1842022c2dd008a 0x13ec3ba413f885e) (w 0x56e0d387808293 0x6b6032831502f9 0x46a0f9c5bd0139 0x75208dc2d106e2)) (q (w 0x2a643f64229930a 0xcac0ec85bd0457 0x22ec11a422d83aa 0x8b411484290476) (w 0x754196832b03b2 0x8b61958a988453 0xc12117c1d903aa 0x120211ac32b066e)))))))) (q (q (q (q (q (q (q (w 0x355c2968221042a 0xee2104c32b0412 0x158426b421587ee 0x824135851e8443) (w 0x11c407a4209865e 0x82211dc97b1c62 0x7640ea82290b7a 0x20da104c22f0f42)) (q (w 0x16dc2c68e310baa 0x764114c5bb065e 0x3844fc422f8d0a 0x754104822e81c3) (w 0x255c26284cc83ab 0x8be1188d428413 0x2caa11ecbf503a9 0x76c1834255882e))) (q (q (w 0x129429880490cde 0xf920edc0d7094e 0xf641a783870c92 0x139c35a898907b6) (w 0x35c07d831f03b6 0x190c09a88f70312 0x231c230845d0cf6 0x14a454941db87ee)) (q (w 0xcd425386cb0a6e 0x1ba45f6827b09ce 0x11740ed869f0d82 0x24b20edc3f708c2) (w 0x18f213dc4e7127a 0x61205fc0c5017e 0x122062c13501aa 0x10dc31542c981ae)))) (q (q (q (w 0x4d447b88af00de 0xb762de87f285a3 0xa5e074802d052d 0xa1614882850b21) (w 0x1d22148cbbf0031 0x38bc229430581f2 0xb543e040d181a2 0xc1e211871306a6)) (q (w 0x71e1cd81c70985 0xce23a80e90065 0x1892193c39f0861 0xf4219bc1d91202) (w 0x28a1a7c3e107be 0x65a055c0ab0792 0x22c00c43718336 0x3be07783710117))) (q (q (w 0xda21b8c6c30ccd 0x2426784270682 0x3a407e437981de 0x12ec21e818f06aa) (w 0xde6077800906f2 0x175c00486d905c1 0x13d4238818f070f 0xe3e077819b06f2)) (q (w 0xf7e0338b910d41 0xe3c017c02f14cd 0xb840c785d700ce 0x66c27a847108da) (w 0xde61bc80ef0012 0x240cd86d904e5 0x133c47e802d084e 0x271a1c7c0ef06f2))))) (q (q (q (q (w 0x194137800706aa 0x2b4032c00900ce 0xa5c08a8119019a 0x23f4074802d071e) (w 0x66c1bc84cf084e 0xd04225437981de 0x66c36388fd09ea 0x2921c7c0ef0012)) (q (w 0x13d4225803113e2 0x66c1c784cf0bae 0x12521c7c0ef0012 0xc41c188df091a) (w 0x131c225863306aa 0x66c26785d709ea 0xc61bc80ef0012 0x13d4225816f0065))) (q (q (w 0x33403240338012 0xb414b8119022a 0xc4074803311fa 0xc6077819b071e) (w 0xac074802d01a1 0x3bc0cd8031031e 0xce45588628063 0x1b62032c15b1015)) (q (w 0x9cc21388fd005a 0x3bc004819b08e2 0x33c35040d18062 0x133c1c380308233) (w 0x3bc068818f0336 0x11b41708067005e 0x344267818f0bae 0x3bc004819b0062)))) (q (q (q (w 0x175c07e88fc805f 0xc600d801d01de 0x133c1df846708ad 0x7400d8031005a) (w 0x6e01780ef0012 0x6200ecb79119d 0x3cc088402d986e 0x119c565841f003a)) (q (w 0x242eb8605077e 0x34b200ec02f01de 0x3a407e89f10052 0x6200ec01d08e2) (w 0x2ac13740319812 0x45406689f10682 0x109c267801b01d2 0x740cd88fd0012))) (q (q (w 0xc400340d181de 0x43c0d6817d051a 0xf241b284270336 0x2447e860704e6) (w 0x133c0688477005e 0x23f207ec01d01de 0x181c18a80070062 0x109c0cd81130196)) (q (w 0x16dc0194007899e 0x17fc2d785870fb6 0x3f408980cb000e 0x109c00d819b0892) (w 0xf1c1d4836501d2 0x24235860704e6 0x133c0688477005e 0x2aa003c01d01de)))))) (q (q (q (q (q (w 0x6c0cd80071676 0x133c068827311fa 0x1e00480ef003a 0x109c0038c1302b1) (w 0x644db85f68037 0x109c00381590336 0xda447e84cf006e 0x5640a2801b01fe)) (q (w 0x28a00dc427000e 0xe7c6b0826f006e 0x133c0cd805d00a6 0x56419688fd084e) (w 0x5140ac401d800e 0x1c213801b003a 0x384703847c8037 0x11c430184f5080e))) (q (q (w 0x1a0c0d1800f01f2 0x7625d80070336 0x16402983bf147d 0x13d44c9849d083a) (w 0x66c006814508e2 0x6c00e84bb182a 0x1c1c21d8992805f 0xbc2eb805d02ea)) (q (w 0x12ec00e8145182a 0xe8a00dc01b0336 0x6c01f8181033e 0x7625d849a8037) (w 0x3e400e81a90301 0x760cd819301ca 0x3e4017ccb70c51 0x50434881a9001e)))) (q (q (q (w 0x76003801d0296 0x108c0038df303e5 0x32dc0c94031803a 0x66c00386910352) (w 0x24946ec8e5880b3 0x127202cc19b00b2 0x5da055c4bb1592 0x34625d80cf0c06)) (q (w 0x78c06880e51371 0x107401880590156 0x66c003801d065e 0x3c017807e803b) (w 0x7400387b5035e 0x66c731402f8036 0x1ed2017c01b005e 0x3940c880731c26))) (q (q (w 0x1c0178b5b0aae 0xbe00d801d0336 0x52c0a08e1316c5 0x1c00d801d005e) (w 0x155c07286288037 0xbe086801d96b6 0x66c0cb8bdf0031 0xc407285aa8063)) (q (w 0x1c007402f805e 0xbc018c19b1cc6 0x13c0aa401d803a 0x39640728b290326) (w 0x7400d819b0062 0x15bc0ca809c803b 0x7600e80190336 0x27460385bd083d))))) (q (q (q (q (w 0x16d45e2402f803a 0x2672018c01d083e 0xc602a80311a72 0x5d4149803b062d) (w 0x1740cd803102f2 0xbc5e6801d031e 0x63c30184c70c0a 0xb841df8409003a)) (q (w 0x6f2017c407001a 0xefc26380cd1106 0xbe0178019001a 0xbc01f89a303e5) (w 0x18142d0402f803a 0x11c47184031800e 0xcea018c0310642 0x1c11d83bf03b2))) (q (q (w 0xee00e802f0062 0xec00e803103e5 0x1814757402f805e 0x2b3438a4031805e) (w 0x1cb438e8beb0d32 0xd7c20a8425013e 0x244422b84530692 0x1034018809d01d6)) (q (w 0x175c392872308e2 0x7400d8007005e 0x21cc244402f87da 0xe3434c898f0f4e) (w 0xd0c205403197d6 0x39d401dc33f084a 0x1941f685e50062 0xd24375801b1d46)))) (q (q (q (w 0x3ac1b7800706be 0x105400e802f099e 0xc54189800a80b3 0x1a644c78a5300e7) (w 0xec73a8beb071a 0x1642a8815900ba 0x66c20a8449113a 0x3a8c47e842707da)) (q (w 0xd7c1a486eb0036 0x133c075836f000e 0x8fa02cc01d005e 0x2a9c0398adf1586) (w 0xf2407584270036 0x740ac84cf04e6 0x17142f44073800e 0x154417e85611662))) (q (q (w 0x258c36e80730752 0xfb45f586991312 0x1bac00d8ea300ca 0x11dc19582a70692) (w 0x1c1af805908a6 0xbc26780eb06de 0x16d419f4073803a 0x11dc1d480731cea)) (q (w 0x133c075805908a6 0x1c1af801d005e 0x11dc269405986de 0x16f40a44073899e) (w 0xd7c02c809d089e 0x114a03fc36f000e 0x1c1af807f0076 0x16404e807306de))))))) (q (q (q (q (q (q (w 0xee00e802f0036 0x217c3c5818b039d 0xe3417e8a6b05be 0x1fc24289c080ff) (w 0x114c0698159007a 0x190c30e898f12c6 0xc434f8699082a 0x1cc01d8e7517d6)) (q (w 0x1941f6855105fa 0xbc375801b1d46 0x2740038349003a 0x18041d4403b80b2) (w 0x27401d807f8b72 0xee00e802f00b2 0x274003811f02b1 0xea42db803300e6))) (q (q (w 0xbc02cc4cf08ee 0x107c2284073803a 0x39d2068c5bd0157 0x9341c6820d0bfa) (w 0xf1c08e8055091e 0xdc082840b02ea 0x66c03a80a3006a 0x109c02e86eb099e)) (q (w 0x2c24657405591fa 0x97409f40e190e6 0x18740c585e704b6 0x6402a86b10c86) (w 0x69c09b87b310be 0x1fc2a882fd01c2 0x3a8c35381ff00ee 0x225404e86eb0036)))) (q (q (q (w 0x1c0ac803d099e 0x105422b80d300ca 0x74017807308a2 0x225404e80d10076) (w 0xbc267803b00e6 0x3ac4fb402f803a 0xee2df85bb00f2 0x11e413984c30066)) (q (w 0x133c47e80ff07fe 0x1caa019c02f003a 0x1ca423884c30076 0x175c003800f001a) (w 0xcc0178405003a 0xce02b8450805f 0x112c01dca0106a2 0x11c427a8e3100ab))) (q (q (w 0x66c2eb88fd0056 0x112c3cd803e80cb 0x66c27a803b050e 0x74311801d005e) (w 0x2a2039c02f07c6 0x19c0cd80190106 0x3fc23a846b04de 0x11c4213802f00ca)) (q (w 0xc5a039c01d00e6 0x55c53381e703ca 0xcf4264806700c2 0xb8402a84f480f3) (w 0xc840c7860300f2 0x66c0328073099e 0x156017801d0036 0x2b0c0ba83df019d))))) (q (q (q (q (w 0x119c17080670152 0x6c467801109ea 0x175c0c7819b005e 0x7402a84cf0642) (w 0x1ce383817480cb 0x188a03fccf90031 0x41405640cf803a 0x13d2068c05d015b)) (q (w 0x233c00880cf08e2 0x6c0cd805500ca 0x2b0c0544055805e 0x115c0cd80d080cb) (w 0x58c561835f02ea 0x132c01b805d08ee 0x6c213800702b2 0x15430288fd099e))) (q (q (w 0x2a400e819b005e 0x109c003815900ba 0xbc02a860511fa 0x2e72067c01d0336) (w 0xa0401a84410212 0x1c4030823704de 0x1c0ac80cf1d2a 0x3fc47e84270036)) (q (w 0xbc30284cf08ee 0x154300801d0336 0x49c3cd828680ab 0x66c30284f50022) (w 0x130c017801d0036 0x1d2a030c0551c62 0x225416680b906e6 0x16f404e807181d6)))) (q (q (q (w 0x130c00885b50752 0x7403080550036 0xb3412480b8819f 0x1940ba40b981d6) (w 0x17400d802f0336 0x23f4213800702b2 0x346067801d00c2 0x174017819b0159)) (q (w 0x34447e800702b2 0x2b600e8061084e 0x2c12285210151 0x115c1a9826f0a92) (w 0x38c4017819b015a 0x1c0ac805d00aa 0x33406580cf11fa 0x74030842701a2))) (q (q (w 0x2b40328ade815b 0x23f40ac805d019e 0x1c0cd8061084e 0x196017801d0036) (w 0x23f40038bcd02b1 0x2a400e806508e2 0x109c47e815900ba 0x1c0cd806508e2)) (q (w 0x1ca032c02f003a 0x9142b8404f809e 0x16d404f83b107a2 0x2a403c804f02ae) (w 0x2f14233844700ce 0x1814301806105c2 0x133c190818f0bae 0x74017805500ca)))))) (q (q (q (q (q (w 0x35a200dc19b0036 0x56401b87b700a6 0x51c2a9864f06d2 0x109c26780070336) (w 0x7600d80ff11fa 0x62017c00702b1 0x17dc00c404f91f6 0x6c47e802f0286)) (q (w 0xc240b94055884e 0x1f5c01740618196 0xd405140658036 0x1341a8826e806b) (w 0x5cc0318011019a 0xd4005830d02f2 0x184032805500a6 0x74017814300ba))) (q (q (w 0x109c267801b0336 0xbca00ec0ff11fa 0x50c113847b04e2 0x7ac0f2830d02b2) (w 0x74213801b000e 0x7cc075889c805f 0x2c00e88fd00b2 0x133c213814300c2)) (q (w 0x564017819b0036 0x1740ac401d800e 0x1c21388fd003a 0x1c71881e2803b) (w 0x1892017c01d08e2 0x24043028c6f0b6a 0x38c430181e103b2 0xbc00e8471000e)))) (q (q (q (w 0xbc71881de805f 0xbe00e8471000e 0x3e400381a30d05 0xefa003c02f003a) (w 0xbe27a81750876 0x12ec263803b03fd 0xefa017c02f0896 0x340de84f5019a)) (q (w 0x4402889ae806b 0x112c01b803b014a 0x114c075803509da 0x50c02e802f029a) (w 0x1c006801b0336 0x28fa017c01d08e2 0x33409081750096 0x13d420287290bae))) (q (q (w 0xd6006819b0896 0xac10b81610445 0xec01a803f031e 0xd600e8605000e) (w 0xb840c783110bad 0xd4238846709d6 0x1c006801d0336 0x29bc202802a806b)) (q (w 0x7400d80350286 0x3abc04e402b800e 0x18141b78895006b 0xde00e85d708e2) (w 0xd600e86050069 0x2c01a80eb0425 0xf240308179061a 0x13b4206803704de))))) (q (q (q (q (w 0x50c015800d0336 0x175c23880070036 0x49c467400b803a 0x2c0cc84f50022) (w 0x340cd85d708e2 0x1c00e86050056 0x68c0348018800f 0x6c003802f01f2)) (q (w 0x67c1334007803a 0x1814003803f0302 0x1e00d80a7003a 0x1e94005c0150031) (w 0x1c58f8a290f42 0x56053824b0366 0x1403e835b1291 0x7625089928037))) (q (q (w 0x62015c0d311ad 0x19ec18f402f8606 0xde06f8018806b 0x213a025c2550031) (w 0x7542ae404d9172 0x762028c009065a 0x3402840559c0a 0xdf400c40518662)) (q (w 0x202c6a4881280b3 0x18e069837c80c3 0x22942f382b70485 0x18c457863b0cd2) (w 0xcfa031c13705fa 0x18c00c406581a6 0x224219899680cf 0xd5c714842903b2)))) (q (q (q (w 0x1d46de874a80d3 0x80c4d08cf5130e 0x1e66e180738032 0x44203ec06710d5) (w 0x182c42c407980f2 0x162c1c682108113 0x2cac4af88130712 0x22204ec203067e)) (q (w 0x80c04e80d301d6 0x226403880b0032 0x2ec17c86170c8d 0x144c45788a30ce6) (w 0x2bfc326409d8532 0x2222051c137071a 0x27406980a3067e 0x20dc425886907ee))) (q (q (w 0x14a204ec8770f8a 0x128c2e58a930146 0x2abc54e8a9b02be 0x1ad431f861907ee) (w 0x1ed2052c8af1146 0x1b9c4cb80a980ea 0x1e9c63a84150432 0x13dc27d88650e4e)) (q (w 0x29400c882519ea 0x22bc31d898f0da2 0x29ca044c089013a 0x2cac4af8389040a) (w 0x25ec00c8203013b 0x1d448040a5867e 0x34c05240ad840a 0x2b44c340898112))))))))) (q (q (q (q (q (q (q (q (w 0x33d427d8b0712be 0x2243918019103a 0x8c44f5805a8113 0x1acc55f838500ba) (w 0x82c3ba841503da 0x2faa02dc17f09f6 0x16c44487a716c2 0x116c4c7869b1aa6)) (q (w 0x2a4431d863f0952 0x4dc4c088af16fe 0xd8c54e405b9b3a 0x24ec34d86b517d6) (w 0x1a940fa87a70d5a 0x1b428583cf093e 0xe342b4864d0946 0x19406e80db1112))) (q (q (w 0x1ffc398801900b6 0x26041fb88770f8a 0x16e6ce813712b6 0x117c3f18cd90801) (w 0x2a4425184a50b9a 0x45a02ec13716fe 0x1e9c54e8a9b016e 0x18ec451898f0d6a)) (q (w 0xbe434d8282814b 0x2d40578617112e 0x115c16884010692 0x171c2e6846308be) (w 0x17406985b908b6 0xfdc2b484a50946 0x24ec1bd8458815b 0x2a745b986b50692)))) (q (q (q (w 0x15a425280a5015a 0x34c19f87fb071a 0x16e43fa879f00ba 0x256c6ce83f700b6) (w 0x33d202dc0891302 0x2fa42a7405d89f6 0x224075809c8113 0x226410805d0406)) (q (w 0xe2404ec58b11a1 0x261c595895f00d6 0x64101808901a6 0x20f44278d910f7e) (w 0x46202dc07900b6 0x11c423382e107be 0x47409281c109ea 0x278c27b8cf48113))) (q (q (w 0x2240c2863b0da2 0xe3440283ed0e3a 0x180c40c809f1026 0x1a7c28c83d88113) (w 0x4410180890bf6 0x16c04f8813071a 0xb5a008c01900f2 0xe2460d858b0776)) (q (w 0x80c595825512be 0x34c052c0190113 0x16c04f8011015b 0x1d4696401180f2) (w 0x180c09d8733128e 0x1e402d820300c6 0x2132008c0190022 0x22ba03ac2fd0c06))))) (q (q (q (q (w 0x2ec33988a3015a 0x4440e880700ea 0x4603c805b013e 0x2240798bcf0f61) (w 0x4400c809f0406 0x6c2008c07900b6 0x71203ac7ff05ca 0x34c23881c313ee)) (q (w 0x1d416788af0ea6 0x4dc41b87ff0e62 0x180c2d388008113 0x2242dc80030ebe) (w 0x256c0858d9d071a 0x27c00888db1b22 0x62008c07900b6 0xe44261405b80d2))) (q (q (w 0x16c008807909f6 0x261c3f240698022 0x268402e408980d6 0x3d202ec0190406) (w 0x20c00d839b038e 0x5fc758801b8032 0x1f5426187db09f6 0x46034801100f2)) (q (w 0x42034ccf50031 0x80c3a54011800e 0xfbc25884e6813f 0x185c29883f2815b) (w 0xb0c057c0ad057e 0xda460a87a08197 0x1fb422b8b7906a6 0x30540608430819b)))) (q (q (q (w 0x33e08180188183 0x4439a807900b9 0x7f202ec07909f6 0x1e60a2849b064e) (w 0x1aca068c44f0e95 0x2241cc40db8dce 0xbec05d86731146 0x14040674089902e)) (q (w 0x38608880df80ba 0x14f415d81d316d5 0x9cc1f6856481cb 0x108c4c980da81d3) (w 0x2243bb8607098a 0xea441b80e10022 0x29a2044c05d02fe 0xaec21180e51b7a))) (q (q (w 0x1b0414f803481b7 0xc1c22d8a9d1522 0x48c17d89351b2a 0x205c41b817f0eee) (w 0x116201ac3f70ffe 0xcf41ae8acb0856 0x250462389930d66 0x39c444840e58846)) (q (w 0x39425084c5155e 0x22244348817006a 0xea407080111096 0xd6044805d02fe) (w 0x40454880e90ea5 0x130c22d88370246 0x1b0433d830a81cb 0x12841b484e508ea)))))) (q (q (q (q (q (w 0x392074c45b106e 0x3963ff84231c72 0x1acc5488a0310cd 0x116c15d86fb023a) (w 0x108c53480d30986 0x3e6172818481df 0xbf40748553023a 0x29a406980ef1122)) (q (w 0x1ddc3ff84c30846 0x21a4044803501ca 0x3840bf83a9102e 0x76433340358022) (w 0x10e2044c9411326 0x130416a84bd020e 0x108c37381d91326 0x8241018cf501cb))) (q (q (w 0x174008801902fe 0x622074c0e10c0e 0x16e404d40dd81ba 0xd4070801101df) (w 0x8243b9403581d2 0x3f6301803481d3 0x12d425b805f0871 0x108c373808901ff)) (q (w 0xd402e80fd01d2 0x2260bf801101be 0x2240bf80e901b5 0x1e3a044c01101be) (w 0x34c27780df88e2 0x154c08e8075030a 0x3674077809b01fe 0x3840748089006a)))) (q (q (q (w 0x2372008c17f0022 0x1c0084035886a 0x1d60ce89a68023 0x4dc28888510c21) (w 0x1d603a80188113 0x24ec4b185810bcd 0xbf433986751192 0x3f60d2801881c3)) (q (w 0x233a07fc15d063d 0x111c01d41018022 0x44479403b8896 0x41609b8bf68207) (w 0x154a083c0110206 0x4744488777098a 0x1bec4d541098246 0x4742db8423110a))) (q (q (w 0x5fc08381030212 0x269a083c1010022 0x42e1f4810981e6 0x1ac4f8845b14bd) (w 0x11941fb8631021b 0x180c434410f9096 0x6208ac10f0227 0x2ec42324117864a)) (q (w 0x228408a81130233 0x44e08380111122 0x269c1fb810d164d 0x39b400c860310c6) (w 0x2c94119410d8b6e 0x44c008810c822b 0x41e00888a1020e 0x4264d38109022d))))) (q (q (q (q (w 0x16dc084860310c5 0x43613485168213 0x41c08980110211 0x1a92083c0111142) (w 0x992084c1f5079e 0x41c6f8411f8432 0x21a2083c0110226 0x98c00c410f821e)) (q (w 0x264c480411382fe 0x280c59341218a3e 0x179c13b8000824b 0x22bc180863b0cd2) (w 0x609b82fd114a 0x1ac00c801f0229 0x4069861b030e 0x15140088299021e))) (q (q (w 0x41c17e883710ee 0xf4c40b885b026e 0x2d458c410f8202 0x19cc2f38099016b) (w 0x45631d88a30cd2 0xff41f383a51c0d 0x61c035808f05a6 0x212c00080d3022a)) (q (w 0x21dc0808545021e 0x4dc4508299106e 0x41c2f2881710b6 0x4dc737408f8022) (w 0x1ac592410f91e6 0x408a818703a2 0x1dcc2a285b710da 0x215400f82990bca)))) (q (q (q (w 0x23cc00c86070b6e 0x41c047810f0bca 0x234a00fc0110202 0x2282047c2fd037e) (w 0x29ea00fc011003e 0x2cbc31d410f89a2 0xbf445288af0b92 0x1abc1bd8666824f)) (q (w 0x49c06988d70c3e 0x215417e85e50ac2 0x7bc22241278b6e 0x1cac00c8aad1c52) (w 0x215404781271cda 0x21fc08985b71056 0x4408181050d86 0x2284080801f020e))) (q (q (w 0xe9c1b8401f8022 0x23e3bb86b3097e 0x26ac431803b02c9 0x3cc047810b0b6e) (w 0x108c1f4864f0aa6 0x17a201dc11d01d2 0xea047c5090a0e 0x4042f280110246)) (q (w 0x41c081817f003e 0xb7c13b80ca8077 0x18ec45186690d6a 0x21dc17e81850fc6) (w 0x2c3c31840cb8f8a 0x32c06981059626 0x32e211829907a6 0x212c15d8bb90d65))))))) (q (q (q (q (q (q (w 0xca2065c4230196 0x164436185950fba 0x258c16f825909c6 0x36c2085c4230cd2) (w 0xd4425411387a6 0x34c3c7805f0226 0x18ec04c8185056e 0x32c434810b0cea)) (q (w 0x108c17e817f01d2 0x17e5018630806b 0x37c18240cb934e 0x2640c282c101a6) (w 0x218c08586750c76 0x5fc07485b70196 0x40c01d803505fa 0x7c08381010022))) (q (q (w 0x1cba008c0111142 0x263c35a848b166e 0x7e253863b1146 0xd613989ff04dd) (w 0xacc13481f70779 0x2eac525403b855e 0x100a065c4a702be 0x4206fc4231476)) (q (w 0x25404f4011800e 0x4204ac17f0406 0x16f4063409f8c02 0x106413080be81d3) (w 0x12421780c50c2e 0x9ec252849f0802 0x76c22e806d00de 0x8941f540bf88c2)))) (q (q (q (w 0xbf407080ba818b 0x2074403884d161a 0x4063df83f701c3 0x1f6405807d109d) (w 0x185c1db85310e7d 0x14143d1880d07e2 0x40e3d185130b86 0x37bc12782c70189)) (q (w 0x14bc29d8b311026 0x1ac1c040c58406 0x3144ca8349130e 0x258c37880190206) (w 0x1aec35b867b0c32 0x206425384e70d82 0x6ec52f40c59012 0x2fc05c87548207))) (q (q (w 0x21ec3e4810308b6 0x4dc28985c300c6 0x1bc0c440638032 0x2fe09984df01aa) (w 0x14c405f883106f9 0x21443d780b90e8e 0x2304056801908b6 0x19cc33c88a3125e)) (q (w 0x208442e82fd0176 0x20f2031c0c500c6 0x1f4080806301c2 0x2e62de880080c7) (w 0x1ad4229893b16cd 0x16f427380d30082 0x31609b84a702be 0xaf206ac2b90111))))) (q (q (q (q (w 0x3a42bc80b9018a 0x4404f806305ba 0xfdc033884c80c7 0x185a05cc7bf1092) (w 0x1adc33d89630de2 0x129c32384e70d82 0x170c40687a31032 0x31614c85130022)) (q (w 0x1d5443d8461093d 0x3ac0af8a9116fe 0x222a070c13701a6 0x38419f80a300ce) (w 0x213414c85130b82 0x442e180c500ce 0xdac598804280cf 0x191432f833506c6))) (q (q (w 0x230427380ad095e 0x19e44c48619125e 0xbf405d86730cee 0x2084428883d10ba) (w 0x1f405c80671012 0x180428985c30532 0x36b2021c01100c6 0x22bc032829f126e)) (q (w 0x213417e813705ca 0x1efc42483f7161a 0x1bc40874067818e 0x28e03780dc80fb) (w 0x1f4030806516fd 0x190c49d89630146 0x1b0435a86b70cf6 0x201c3f484a709ce)))) (q (q (q (w 0x18640687a31032 0x129c4a2833f0ff5 0x20043f780d305fa 0x1f609b817f039a) (w 0x2b61d9829f02bd 0x9bc1e08231128d 0x20ec27d87050922 0xb8c5b083d68173)) (q (w 0x6409d80b90efa 0x2a4431f845b0d36 0x2e60568137115e 0x115c20a83490061) (w 0x222c3aa847708a6 0x2e4069806501b2 0x2b442680ad02fe 0x1804033806100fa))) (q (q (w 0xf0411887b08063 0x1c14105849104de 0x1b82030c82109f6 0xdb4577806f002e) (w 0xa742a0808906c6 0xbf404c8cdf0572 0x2bbc26f8400802f 0x19dc45186190146)) (q (w 0x5e46080170ce6 0x190c04c80a301a9 0x3e400b86c10cf6 0x15843c684b1095e) (w 0x170c00c806110ae 0x202442887af0022 0x1ec410c8d26802f 0x1c9414f82a11236)))))) (q (q (q (q (q (w 0x29b423b8b790032 0x1fc4008801701a6 0xc441e885d1012 0x44031860100ce) (w 0xb9445740178086 0x26448b85e68063 0x1fcc018829f0542 0x202c427804d10d6)) (q (w 0x443008043002e 0xc62dd8810802f 0x1504021c36106bd 0x1562030c04908ae) (w 0x24bc01540638c02 0xfdc557815f0057 0x18c032c2fd094e 0x18e4778031026e))) (q (q (w 0x22bc3d380d318b1 0x18a033c8a31276 0x2152031c011002e 0x18e00b80630b76) (w 0x1b04321864b0311 0x381a03ec6b51312 0x2260358b27164a 0x2abc300880500fa)) (q (w 0x34c2b6803a8147 0x2b61ec8189070a 0x2c9c38e8e051c0d 0xd1c2ef80ad00d6) (w 0x1ad432189890146 0x20642538aaf0d82 0x6440280110c02 0xed2051c8071092)))) (q (q (q (w 0x1a6c2ad83db0abe 0x193431f83850c32 0x8c459c813711f2 0x20ec442813b1c0e) (w 0x1adc27340ad8c02 0x2b417e84a70562 0x2241c540ad87ee 0x1804056881d109a)) (q (w 0x5c00880a30032 0x145422a408980c6 0x2064253822109ce 0x201c42488130c02) (w 0x257420840a39022 0x105434d8700815b 0x2e645782e30c7e 0x116c05c80d300c1))) (q (q (w 0x21ec03386b5153a 0x1b4037813b0f92 0x15a432684a3094a 0x4dc445877d07ee) (w 0x4dc2e1860100ca 0x179a030c0190146 0x187404c88af016a 0x2704386867b0c86)) (q (w 0x21044268b0d05fa 0xa640308601108e 0x4400b80890146 0x244c3d8406180c6) (w 0x17b415b855f1956 0x1adc33d89630132 0x19617e8aaf0d82 0xb1c01d8e051b79))))) (q (q (q (q (w 0xd2c1ee406783d6 0xe5434d869307b6 0x2260c482890c7e 0x1ac6fb8d3f03e1) (w 0x1c9403380890147 0x1d1a033c54510a2 0x2a745fa831b0592 0x60c468807d0b16)) (q (w 0x21443d7806701a6 0x2fc28140898266 0x1b0435a86431312 0x116c23b8a9d0e8e) (w 0x21443d781330112 0xf46de40898a8a 0xbf40c280670c36 0x12e45fa8042807b))) (q (q (w 0x114c1a4869d0b16 0xf4069845711ae 0xbf42a2885110aa 0x20f403284af0962) (w 0x2a4201ec60110ba 0xf422d8a9d0056 0xbf43df88550112 0x20f403284af0962)) (q (w 0x159a015c60110ba 0x33e43d880f30402 0xae00c88090056 0x2bbc04c827f090d) (w 0x258c30c86730bd2 0x1f431d863f1146 0x146a01ec2fd0312 0x1b741d086c90a8e)))) (q (q (q (w 0x29fc0e588e50dd2 0xf9432885330696 0x4bc0998511079a 0x35c57785408087) (w 0x262401e807d0dba 0xd3427c838108b6 0x2bc3a3403d80de 0x228c30d86b501d6)) (q (w 0x21443d781850fc6 0x2b841af406585fa 0x1d1c2a082cd06c2 0x2a7422d804908ae) (w 0x235c0c3892f00da 0x10c03280d30c36 0x158425884af007a 0x180442e82fd0f1a))) (q (q (w 0x20f440482990b86 0x21543d788510f7e 0x184008802b10ae 0xea015c01700c6) (w 0x37dc69f8cc9058e 0x45447b801900d6 0x1804435800101a6 0xa6400885450b76)) (q (w 0x217c00b88631016 0x179a000c02b109e 0x7b431d86691502 0xee14c88af114a) (w 0x1bc3d380b70211 0x235c47b81350d5e 0x12ac01d80d3022a 0x180443582fd128a)))))))) (q (q (q (q (q (w 0x20fc42f87b30532 0x219444c8cc1109e 0xac405804d0002 0x3632000c0170022) (w 0x3152015c001002e 0x4e417e84a70562 0x2d4c0b886010e12 0x400b80110056)) (q (w 0x600b8001012e 0x1e92015c207193d 0x64101819d179e 0xf621182148077) (w 0xec00c88070376 0x2f3c6a2403b8002 0x80c021c19d0bba 0xee2024c0110032))) (q (q (w 0x26544c380d100d6 0x1241fb80190406 0x2c444ab40498002 0x40248331065a) (w 0x190c2494049813e 0xf6c22d869f08a6 0x34468883f70702 0x140410184290692)) (q (w 0x18e068852c80c3 0x12602480610031 0x1862f5857f1875 0x19640e84a106d2) (w 0x15d408e80c11775 0x228c0bf853900ca 0x19d44b186731192 0x180442682fd0176)))) (q (q (q (w 0xaa42f14067903a 0xd4c31385950a56 0x128403285eb08e6 0x182032c601109a) (w 0x1947038c151b56 0x23244b180670056 0xbf405d86730cea 0x20740bf8601109a)) (q (w 0x12bc2cc83f88057 0x14bc6d685e91662 0x19dc48e89630c32 0x158405d80190cea) (w 0x211c300884d05fa 0x2074420802b0a02 0x400880490f56 0x2bfc10a402b8076))) (q (q (w 0xcc411640498846 0x12640138c3480c3 0x180470382071332 0x2b044498241074e) (w 0xac024402789f6 0x1141c940498002 0x1b1434982790836 0x12bc27083dd090e)) (q (w 0x36b42f48aef0962 0x26cc4b18619125e 0x19d433b86791192 0xbf46ba80bb0ce6) (w 0x211c4208601109a 0xac03080270092 0x442e185130076 0x3fa013c0010906))))) (q (q (q (q (w 0x185c3a68599057e 0xd8423984f100e2 0xb2c485402b80f2 0x1dc4250802a8077) (w 0xbf42b0893518ba 0xfec6cb8601110a 0x13fc008819d0d0a 0x1ee443680010062)) (q (w 0x6401383f70b76 0x20aa015c02711de 0xae013802b0b76 0x128422d87650241) (w 0xc62118b7f1522 0xf6015803d0001 0x95a022c9bf0465 0x7ec271877b0556))) (q (q (w 0x136c07980450d86 0x149c24d83e9148a 0x11603584230c02 0x2c4c06983f70061) (w 0xc6361811d0846 0x1d9407985d91b61 0x28c36187670062 0x108c33f803d008a)) (q (w 0x4013802b0022 0x165408e86fc8063 0x147c2c6849b04b2 0xbf462e882e807b) (w 0x251c0ea855d0942 0xcb440289570412 0xc41988009001a 0x3600c800102fe)))) (q (q (q (w 0x18ec4df89631b59 0x3cc25081890f5a 0x2eec1f4855301a6 0x62018c17f023a) (w 0x3cc3d680498aaa 0xbf401881870c36 0x62018c807109a 0x11640e811d008a)) (q (w 0x12842f5866d05bd 0x147c01e859504b2 0x108c3618d750ece 0x62030c601109a) (w 0xc402280610146 0x19fc300884d05fa 0x3440380110846 0x3600080270056))) (q (q (w 0x67404a80a9130d 0x3444c8019001a 0x4942aa87b4804f 0x400680270032) (w 0x38c423b80f4801b 0xeaa004c00912f6 0x8c40ea402789fe 0x11440358a4904ae)) (q (w 0xae28082151596 0x9bc29c854b00a9 0x1b04091828a8063 0xf2c557875f0ab6) (w 0x1163f784a1041e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8265123243002826063903),(1,123707273224246),(3,33),(4,136902285377694),(5,87415134281760),(6,8265069188811980013599),(7,9664807046),(8,16644522015),(10,10671595665),(11,69823731205987837665345567),(12,174),(13,70730683825116390968508561),(14,1053962723421937757),(15,86745962143575041993080858),(19,1035948323302195315),(21,37721286762953759643160809658686636063),(22,15637749902),(23,136354945843335),(24,5050901892951571923721651343450257),(25,118761148956823),(26,7822351844538921984150),(27,129208119943282),(28,139100704653370),(29,9187316318855106994291),(30,4584369330238999902557572564484155),(31,86871888511009),(32,119309226369078),(33,616564566651286399796246790259),(34,21468269817874623705531436958372437803947230756895),(36,14697980018),(37,127005875413142),(38,8265123232001669980187),(39,129205167079578),(40,1925315),(43,14161666199),(44,69822218266648745949265946),(45,1053969321029132471),(46,1117021915707818015),(47,120408805269618),(49,69823804961427939795452019),(52,1117019716349083831),(57,9150625494340723679347),(58,8486340044050519711841),(59,15436562487),(60,8117553790714780033163),(63,15772434571),(64,16643448862),(67,571994797150521736083195265138),(69,10671480967),(70,9187320822454533054599),(71,208915598712892),(72,113810124914822),(73,842273747042017394),(75,126458871070816),(76,1441220604195176480),(77,120408737988662),(78,4604550207901917882464989379559438),(79,16980066335),(80,8080493645739030790198),(82,614088990169405246393520668786),(83,1532063),(85,118761551609970),(86,70729023460508926274052235),(88,12215115830),(89,5111746643766533032005462230925468),(93,11806956645352944926752),(97,1392806),(99,927841585306673206),(100,1135009922716500082),(101,4198810400709563766922617561538582),(102,581901642010858255907818750006),(103,9150625516331157872755),(109,8523382164184681078898),(111,581901340000777805130544365682),(113,1134994527674785853),(114,5132029055486100066176589645529202),(115,37782916774041237999403034),(119,120408738046066),(123,113811198943371),(126,9150620990741096063073),(127,4612208495361817772064),(130,1035943376842055830),(134,824258247879999602),(136,16644489331),(138,47688589932264868859357303582451032087),(139,13892763783),(140,1117019165318111329),(141,616555801939017619895204610184),(143,1163307),(148,9335174021861613166706),(149,123709152288921),(150,11476983951),(154,10551947481160811274251),(156,138553901629564),(157,9297996778896633069682),(158,129207717257351),(168,66499000662538279307149450),(180,15435522103),(184,126456320933946),(189,1022413333821907082),(192,1277980),(198,13893066891),(206,837770147750010995),(208,5111746643765315411758913308508191),(213,15436882102),(219,616567892599378012461369319538),(220,37782326473739374294351901),(228,127558852591799),(233,106663836205190),(234,11476746374),(235,69823288434587174737920102),(236,15234842758),(238,1022419930287661190),(239,106663970422918),(240,106664238858374),(241,106664775729286),(244,106665178652806),(252,113811198910599),(253,8634062628074497851506),(261,129208119517298),(270,261232419095527430),(271,106662158483590),(276,15168200807),(277,1040455772025675830),(279,1062978719373975691),(282,136354945843395),(284,1053944578930204810),(286,824256600089125002),(291,113810057846814),(293,100615985537169),(296,11409866894),(297,129205166858375),(303,10403037323),(306,1392782),(309,102816485367922),(310,102816619585650),(311,116561924391106),(313,119310703411353),(314,1950076232918024206),(318,136904701427881),(322,115461137539186),(327,136351187067000),(328,15503843463),(330,87421711728779),(337,8080516178031825715357),(338,126454307119132),(344,1032479775902164654429017956383),(349,14698537099),(354,15772115086),(365,1135036313881764015),(372,129205167120553),(383,9298276030116109803634),(384,18136064199188913963876374),(398,1634859997224099901),(401,76170591619336006464700477),(409,977397681265098894),(411,76171477094579490962587762),(412,788221754682327190),(415,129208119640178),(418,1040429930280706162),(419,136903761952962),(423,71334740857013389673750668),(435,1139513521673158810),(436,995415927595483293),(443,1008925627570028688),(447,127008089956487),(452,1117019716349010086),(453,37783138157505163081015310),(469,1035952173807517878),(470,113811936895034),(471,8634058125027579117706),(473,37782510941179011878289440),(478,98968060395688),(481,842273747646120104),(490,7637825843261500375206),(500,120406859235442),(501,98967590625448),(506,61356564428173929672564767),(509,1058470171944280203),(510,8301976199303892484210),(519,123159329751184),(520,8633913996644156039340),(528,1121520566727778418),(529,14698569842),(534,127005338247303),(540,8523382169133691535474),(543,824254950284402785),(545,14832607381),(550,851283145655648413),(562,1117019163707097185),(567,136904701649103),(575,69820078250701754777329724),(584,136904366006386),(587,626454183912765950797248815218),(609,15503917263),(622,1121523314701467842),(625,124259512238194),(637,129208120270962),(638,8375664078813198925959),(639,15436898419),(640,15705333875),(646,977397681264910471),(647,1121525514999652527),(652,1359887),(655,124258908258418),(658,8671010166566150332530),(666,1269899),(671,9150418327108396056727),(673,2877845207782632013830),(677,127558852403335),(681,120960977158258),(689,1558330689396105298),(690,1040451924406165709),(696,138554371817644),(699,12214255646),(708,134705409581170),(709,124808731189362),(711,134155586650226),(712,134154512908402),(717,15503646887),(718,1040455772629491847),(719,13724918087124272185396),(722,136905641074802),(726,9150296712870456139806),(728,8264983614370068307998),(729,1135043461982617780),(743,1135035763991093344),(744,8634058098081557733406),(745,15503515783),(755,11585118278274758623263),(764,127558852821175),(782,3547451),(792,12282085511),(795,12282380423),(801,3547423),(806,24181431311140196295327758),(812,100615447625752),(813,1017928977057505394),(817,270246216292581401),(829,3547457),(833,86870680715294),(834,126453099315302),(836,1032495794575179479080858001434),(838,8043618185727237677083),(855,3514715),(857,136348703965304),(865,15705358563),(871,1237127),(882,32342381650910976496230442),(887,124259646742642),(892,124259109585010),(900,126457663111246),(905,120411020378226),(912,102816619053134),(919,12987070831177367224352),(922,1017933924792713330),(925,124259512262770),(933,837770147146154099),(939,1121520564580032626),(940,1139547610090455154),(946,120411019862130),(947,134155586986098),(949,1099002566443196530),(950,846779546565165170),(967,120411019985010),(976,100064820248630),(978,102263843504186),(986,123154564431968),(1001,13893132447),(1003,12550758539),(1034,129207784562827),(1060,927843784329928762),(1081,9298167939323516395550),(1082,12349530247),(1095,9298167922280885215325),(1097,1121520564311597170),(1100,126458870521952),(1101,126457729900646),(1103,12550774926),(1104,16644882614),(1108,986402131606364295),(1114,1058459725644292241),(1115,136354878718048),(1119,13892706439),(1121,8486484160886587252763),(1125,16980426934),(1126,102816686727334),(1127,16644882547),(1131,129361814882669232803545114),(1133,136355146809450),(1134,120960977551474),(1140,8486484171884925599859),(1142,12282306727),(1143,126457662562382),(1144,995408780903792754),(1147,10551947470165694996494),(1151,1044962120431952007),(1152,106664641511558),(1154,986375739636015218),(1155,128658296979562),(1156,100615985512590),(1158,76171477238698530349047922),(1159,127005875388566),(1164,76171477063055942838435954),(1167,15503655095),(1168,1139513522008596634),(1171,13893132430),(1172,113813212414094),(1175,3514721),(1181,3383643),(1185,707150362641645626),(1189,127007553347786),(1194,102816485294234),(1196,13356005718149586182223),(1197,136353267761230),(1202,136351656951838),(1205,846779546564911218),(1208,12282290311),(1209,100615381401734),(1214,842273745229897842),(1216,136354475720800),(1218,107214867447922),(1220,3383631),(1222,842273747041992818),(1225,1053963273782313099),(1232,15503745190),(1235,1035928528602734689),(1238,1135030266030686301),(1239,842273197286178931),(1241,3383659),(1248,1711436585058926652),(1252,113811668459574),(1255,2213875032012842336282),(1260,1932097572362117152),(1265,1630371791766306890),(1266,129207784136843),(1269,129207784038539),(1270,96218408665131),(1272,14496686215),(1274,1139535512979595432),(1275,117108257243250),(1277,13892837519),(1278,13892706443),(1281,120406120915058),(1282,127007486197902),(1288,986391134678147211),(1294,136351858401432),(1314,120410617782426),(1327,29319698112917294823981070),(1333,12765709902292852490266),(1334,8043600154838469697559),(1345,1360011),(1347,15503999111),(1349,15772000427),(1352,29319698112917294823981078),(1356,127008761233591),(1358,1585320401054588960),(1359,136904701657289),(1361,15503646890),(1366,13892722831),(1367,1585320401323024416),(1368,71032730812578761746538634),(1369,554659403109128001300809891854),(1370,4612203982417885093917),(1371,15503540393),(1381,14497235079),(1390,10551947455322220896270),(1393,12416532649),(1396,11806479189566818615319),(1397,4611951761044053114905),(1402,205065629892642),(1403,104576695564619044209549341),(1404,15503646862),(1409,4612208486017445355549),(1412,37782879880570134554337340),(1415,1035943376841785487),(1417,1035943376841785478),(1419,138550948626493),(1430,127008090022023),(1436,1392655),(1449,126458468417626),(1462,936862532618076299),(1464,71031550081329411241623686),(1466,1135043461982617789),(1471,29319845686869884500394006),(1487,37782916796570231252451357),(1492,1053962173465305238),(1496,13893034119),(1497,15772115115),(1504,127008761045127),(1507,788217906391597191),(1510,9731956875),(1520,833262149740863630),(1526,12322906976431257542670),(1527,96217939001479),(1529,100615985381510),(1538,1053929182612791326),(1542,788223404419457159),(1555,136355079987368),(1560,1121523315976298665),(1561,129203220455454),(1578,1873550777474736160),(1582,37782879903088682245521440),(1583,1630371791766306858),(1586,1058472370967634059),(1589,7158165463547801493642),(1593,13087727775),(1604,37782879903081534144643101),(1614,6752310067928769839134),(1623,1040418382992457758),(1624,1040432681274695839),(1636,1008905284121591904),(1640,1035926881885814886),(1663,129206509232267),(1678,103916131229862),(1685,12550774955),(1686,1360014),(1687,1135026962529263709),(1689,13020512411),(1698,873799495061684358),(1703,309517351944682983435171766286),(1722,1053955570891857998),(1725,136354878177310),(1734,15436529779),(1736,136354073067610),(1738,138555109589116),(1739,128658296430698),(1741,129204831371294),(1742,136351925583930),(1752,8486448143090188738710),(1758,124806851911818),(1785,986388934379659398),(1790,32342344752912630836101149),(1794,129204361502859),(1795,1135036311733878918),(1796,9298032815391642828934),(1811,100615985512587),(1817,9150458859503632859270),(1828,9150625516331694375046),(1834,1414215499172503602),(1840,8458388797232750554108603306311706),(1841,87971601817739),(1845,12765561280206010277919),(1871,126456052301854),(1882,1117019714201510022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576109 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x9403d89ed0601 0x47406680a101a6 0x2e7c2af822e804b 0x1274012875f02a2) (w 0x1074018839d008a 0xbf40bf80090056 0x104063871b1002 0x9628087e90fde)) (q (w 0x1e82015c3fb1c0d 0xac0d0836900f2 0x640128a9f1782 0x2404f8001018e) (w 0x16f40bf8011001a 0x960068001004e 0x250c5bf84a1010d 0x169421c8a45023a))) (q (q (w 0x1c4c069851d036e 0x108c241878f0eca 0x47454840278e6a 0x1cfc015ca4501b2) (w 0x9c22d8477068e 0x26c21189851092 0x291408e8662804f 0x2dfc00e81d88063)) (q (w 0x169421c8a45023a 0x1c4c069851d036e 0x7627d84230f1e 0x11dc1a3802b0ea9) (w 0x108c09d801d08b6 0x1d9400e402b8c02 0x19ec5748a90803b 0x2a7452286c1023a)))) (q (q (q (w 0xac00e845b068e 0x7621183f70032 0xa6c522861d1ca9 0x17a407f84390e1a) (w 0x14740db85950b4a 0xbf4211878f0e26 0xd1c01887448057 0xbf46ba802b08ee)) (q (w 0x13ec013801d109a 0x108c04d87350c02 0x940068001130a 0x15fc0dc401d8022) (w 0x75a013cb03095a 0x249c28984c308d2 0x252c04183768063 0x147a022c4c3140a))) (q (q (w 0x8d202ac0571202 0x29b413a40618662 0x297c27481370d82 0x9cc019803480cb) (w 0x2372019c26f06a2 0xd62b28397078a 0x1b52020c0410985 0x764724406793b2)) (q (w 0x1c647f801880db 0x6203cc0850031 0x13f400c407b916a 0x20e558801880fb) (w 0x62042cbe10031 0x32c400c408798d6 0x25664e80188113 0x6204fccff0031))))) (q (q (q (q (w 0x30c400c40a19c0a 0x2a621680188147 0x62057c37f0031 0x8f400c40b58a96) (w 0x2e62268018816f 0x6205fca110031 0x22a400c40c18822 0x31e0fc8018818b)) (q (w 0x62066c3d50031 0x2dc400c40d182f6 0x35e16d801881ab 0x6206ccbef0031) (w 0x125c00c40dd851e 0x3a621f801881c3 0x62075c3390031 0x3dc00c40f98b3a))) (q (q (w 0x3fe2d8801881ef 0x62080c50f0031 0x303400c41038a4a 0x4261918018820f) (w 0x62085c50d0031 0x2f1c00c410f8276 0x10e02180188227 0x6201dc03b0031)) (q (w 0x67400c4045808a 0x6605680188243 0x34b2013cab5004d 0x27dc01940ad93f6) (w 0xe2c03580ca8067 0x1dc02e80808247 0x202c012878080bb 0x13741968044824b)))) (q (q (q (w 0x205402a833e808b 0x261402ac4fb01f2 0x3e603b85bd0532 0x40a093c01d1015) (w 0x5c14c80770b7a 0x16f42a28caf01f2 0x82c3d2401780ee 0x1dc2de84fb00fe)) (q (w 0x17430280170016 0xd1c2284017800e 0x45c1ac80c500ae 0xe614c803880bb) (w 0xd5c23483ad0665 0x5c46ce81270986 0x24a402240c58532 0x154a022c9fb06ae))) (q (q (w 0x12cc40487610282 0x3e662e847f0942 0x3e458b80150e39 0x3143c08045100e) (w 0xe440c85bd1016 0x5c46ce80171026 0xa646ce86050532 0x440404015800e)) (q (w 0x11623b84c28073 0x1c52040c6010071 0x6c39940c58036 0x1e6400e84dd006a) (w 0x3e614c8009002e 0x34bc4a583f50e49 0x116c035806507da 0x130c01a89290036)))))) (q (q (q (q (q (w 0x7402284dd06ae 0x1dc04085bd002e 0x2c01c82990012 0xd4062401b802a) (w 0x1dc2de801709ba 0x2c01c82990012 0x19c4f1401d802a 0x13dc015838508b6)) (q (w 0x1284439873511ba 0x301400e878718ba 0x3e417e801b195e 0xe404085bd002e) (w 0xa6400a800b00ee 0xd40268aea8037 0x16f402284dd0e92 0x21ac4128039002a))) (q (q (w 0x474575401d8102 0x11dc1a38749148a 0x439a84230056 0x2c0b4878b003a) (w 0x6c41285cf10d6 0x20400a85bd0532 0x2e0038039002e 0x2e00586050071)) (q (w 0x2c3bf81190f15 0x18c404840158022 0x446bd401793f6 0x5e14a80168037) (w 0x765d88465116d 0x74015c00b0161 0x30cc3cb4015802a 0x91c696401d8022)))) (q (q (q (w 0x2c3bf859b006b 0xac01cc011002a 0x5401c89fb15f2 0x2ec42dd8684802b) (w 0x5201ccd8d013e 0xaec10f40458c02 0x1964158bb1009b 0x230c253811f01cd)) (q (w 0xbf42b0806510aa 0x1e4444d8811110a 0x1146cb85bb10c6 0x13201ccd8d0072) (w 0x602026c7d313f6 0x221442a8017004e 0x1342dd80f11022 0x36345d880390c02))) (q (q (w 0xcc39e4017802a 0x1cbc38d80fb00f6 0x34c33a86b70132 0x26c3f881230562) (w 0x1dfc3f987ed002e 0x1fa4022880105fa 0x2f473540278016 0x187449d85430bce)) (q (w 0x1c34381821b0026 0x4544e080e711ee 0x1fc434680cb094e 0x1b0c3fd83ab0ac2) (w 0x1e7c00b83d3004e 0xbf43bf87f30fea 0x2c3f480451002 0x381a009c00b1392))))) (q (q (q (q (w 0x545d88601013e 0x302013c9270026 0x224c493821f01ee 0x5c01386c31762) (w 0x3a00bc013002a 0x5c007c9fd155a 0xac009c0131762 0x242429a8090802f)) (q (w 0x4c00b8bb113f6 0x4c00580408027 0x9e54580c2802f 0x5c5d8800f15f1) (w 0xcf4018400f8026 0x272400587ed09ba 0x5600580150026 0x16c2cd89a101b5))) (q (q (w 0x166c4d0800f00aa 0x3e0038013002a 0x15dc00786050021 0x181400740138016) (w 0x181400d4015919e 0x2db200dc00f002f 0x1f4c078809107fa 0x4c5d880150036)) (q (w 0x4401a4015801e 0x11bc00a80130b36 0x166c0568015001e 0x1c52007c0150026) (w 0x1dfc3c580fd00e6 0x72009c00b0022 0x943f940158c02 0x6e007800b0efe)))) (q (q (q (w 0xf6c1a480430391 0x2be4339806b1312 0x16ec3c8859b0176 0x1e2c3cc83f705fa) (w 0x49400687850f0e 0x6c0098015001e 0x1dfc04d80008027 0x1a0a000c00f0016)) (q (w 0x351200ec05f0092 0xecc15b80a110ea 0xfdc00e87890e2a 0x1e043c3878b0f32) (w 0x4028800f001a 0x1d2009c0150026 0x25200ac797019e 0x48403184531202))) (q (q (w 0x247c54185e10b36 0x16ec3c8859b0bf2 0x1e2c3c28501002a 0x6c0078013001a) (w 0x4007800c802b 0x6438a400d802a 0x2cb432c810d00da 0x1e1422d84630b5a)) (q (w 0x2aca00cc7971af6 0x3942e880190a32 0x35ec074878500d2 0x43c3878b0f2e) (w 0x340078013002a 0x16436140198c0e 0x264c01e811d1b7a 0x21cc17e84230aa6))))))) (q (q (q (q (q (q (w 0x301417e8c5d0942 0x1e4c00c86010f32 0x343c087870f16 0x54000800f0026) (w 0x3c42cd874a8003 0x36000811101fa 0x4e00580b10001 0x48427f807f17e5)) (q (w 0xef200ac0130002 0x166c487804b004e 0x3c4006803b002a 0x1caa00ac0130002) (w 0x21546fe82a50496 0x3c46f980ea8033 0x365c00c88108037 0x1d2c00d88ef0b76))) (q (q (w 0x3c4090800f002a 0x114a00cc0130002 0x2242fc80630bc2 0x407880190b36) (w 0x54280800d0026 0x166c00d88e8801b 0x3c09080f10e96 0x4006800b0fe6)) (q (w 0xb5c11c8084801b 0x22c3184015943a 0x34200dc4650033 0x22457c838900f2) (w 0x41200dc01b0b36 0x158c713401d8846 0x3c45898973082a 0x1ad449d8019004b)))) (q (q (q (w 0x206440484a7155e 0x389a013c00f100e 0x25cc018c07904be 0x20f200cc0f10032) (w 0x1abc4978025155e 0x38c08e89ad11ae 0x3c4b98e27052a 0xadc4e7402581e2)) (q (w 0x21c08e825905fa 0x1406c8637021e 0x743008027004a 0x6c63980f1001e) (w 0x36000800d0026 0x2be4045807912e5 0x400980f1001a 0x22c03c8900801b))) (q (q (w 0x2009caf9121e 0x2c00687f30032 0x3646786050003 0x5200bc0170001) (w 0x2c3c06f8905050a 0x3c4639812b1b62 0x3c005809b0846 0x1814000800d002e)) (q (w 0x3b4089400d8002 0x3e0da8e631c66 0x31cc719815501b1 0x2284639800f0062) (w 0x181400680170002 0x3cc75a400d8002 0x1dfc2da8c33014a 0x44000800b0f2e))))) (q (q (q (q (w 0x3c4009400f801a 0x1814007800d0056 0xcac11540018002 0x2c00680010662) (w 0x269c3da4001800e 0x3616c80008017 0xb1406a80210185 0x34cc0008c651766)) (q (w 0x2007c0011766 0x2ecc000401184d6 0x560a780008027 0x200bc2eb0001) (w 0xbb4000401985ce 0x7617880008037 0x2010c2ef0001 0x9b4000402585ea))) (q (q (w 0xae6958000804f 0x2018c7d70001 0xc340004033861e 0xe60c68000806b) (w 0x201dc65b0001 0x4a4000403d80fa 0x10e3ab80008083 0x2006c00d0439)) (q (w 0xf0c00040458106 0x12e3b580008093 0x2026c76d0001 0x24340004051913e) (w 0x16648c800080ab 0x202dc1dd0001 0x2634000405f92d6 0x13e027800080c7)))) (q (q (q (w 0x2032c2a30001 0xb1400040678172 0x1b6390800080d3 0x2039c0bf0001) (w 0x2334000407593ea 0x1e64d7800080ef 0x203dc88f0001 0xba4000407d92fa)) (q (w 0x20606b800080ff 0x2041c2530001 0x384000408592aa 0x2260f48000810f) (w 0x2045c0a70001 0x404000409181fe 0xde01b8000812b 0x2046c08d0001))) (q (q (w 0x42400040938126 0x26e1b380008133 0x204fc0c90001 0x31c0ea40019242) (w 0x1b0c450804307d6 0xc40158d8d001e 0x138c00b81fa8143 0x3c36180310142)) (q (w 0xbfc19b40179b1a 0x992050c4230e76 0x17448040a5917e 0x1b0c45082bb09c6) (w 0x264a02ecd8d001e 0x108c05085b30dde 0x46a050c73b0ece 0x5b438983bd06ea)))))) (q (q (q (q (q (w 0x2cc1a3826f006a 0x291400280f50886 0x740fd83e90aa6 0x17543b240058846) (w 0x108400280151202 0x138c3b3873b0142 0x5c6c6800f0d86 0x138a002c8cb00ba)) (q (w 0x1436188cf004e 0x23b403b4017801e 0x234044405d8596 0x1400b808d8056) (w 0x1804704801a8143 0x19415d8bb11202 0x18dc34240a780ba 0x2b600280730b76))) (q (q (w 0x26c17b8c891109 0x41c395409b803a 0x26c00a890112e2 0x16ec4778d970ee2) (w 0x19400780ad0092 0x5c05080a700ba 0x94200ac899000a 0xc640f0897100fa)) (q (w 0x104026889300e6 0x2840328015004e 0x3c361801700ba 0x1aca002c007000a) (w 0xa41d7400b8016 0x940528900801f 0x5e08b8088802b 0x61c014c06b00d1)))) (q (q (q (w 0x33445f800e8083 0x112007c01b1202 0x20c02d404593ca 0x7c020404982a6) (w 0x4746cd813916a6 0x5401c80950092 0xe446580050026 0x42c565401f9142)) (q (w 0x124400b81df00ae 0x5e015804307d6 0x115c5d4834f04dd 0x175402b857104ca) (w 0x1be40b58167006a 0x640a9858f0a3e 0x1b0c00b8015001e 0x1401c8d8d003e))) (q (q (w 0x622007c8cb1142 0x27402740158052 0x104069811d0306 0x139c3608643002a) (w 0x4e45a983f7094e 0x3c6c680810e12 0x3200ac0051196 0x29ac2a6806f0262)) (q (w 0x24ec4d9813517da 0x1b0435a86431312 0x15841c684a709ce 0x241c09c8b5307ee) (w 0x3c74f80150e12 0x242006c0051196 0x3604b800d034e 0xf4c02280750c0d))))) (q (q (q (q (w 0x1b4031807f009a 0x340028013119e 0x24c0438b74801f 0x18dc005808900be) (w 0x233c013804b0df2 0x2e006800f0d86 0x2ec416380391a89 0x1cac5568050801f)) (q (w 0x1742dd800f19a2 0xfac1638076801f 0x5602e802b025a 0x3e006800f0015) (w 0x256449d85830911 0x3174557831d0d6a 0x2154442838d094e 0x18042dd88ef1b2e))) (q (q (w 0x13fc04a800f000a 0x3e00388990016 0x1a243c48b39030d 0x2abc36086b70c86) (w 0x60408e82f7135a 0x13c0268093013e 0x9c03680130c02 0x26b47308c54802f)) (q (w 0x134049811d05ee 0xec20a808d00c6 0x1400b86c30eb2 0x3c03683d3004e) (w 0x2b7200bc00d0016 0xbdc344863b1672 0x24c04f8181023a 0x4c300804f009a)))) (q (q (q (w 0x1ec5844019804e 0xac0f0809900c6 0x332404f8637082a 0x219402187590076) (w 0x1e2c42780190d86 0x9c02e8005002e 0x34005800f00da 0x34ca002c08b000e)) (q (w 0x2dd42c7400b8026 0x200457b87ee801b 0x1fc400187fb0ebe 0x36006801a8007) (w 0x27aa007c1ab0009 0x13c031890109fe 0x3c002813d00d2 0x12005c00b0026))) (q (q (w 0x181400240178c06 0xad468e853e800b 0x15402c4019855a 0x1b0c0078017119e) (w 0x6200bc0310016 0x21c31b81d303be 0x233c013804d0126 0x3200cc00f002e)) (q (w 0x6446780270df2 0x5c00586c3001e 0x222002c08b000a 0x1b92005c0050522) (w 0x256c0fd8d910952 0x105427b898111b6 0x17cc0c085910b1e 0xc402786070002)))))))) (q (q (q (q (q (w 0x86400581110042 0x167c3e28af48003 0x17a42dc82b90956 0xc7c001808f1382) (w 0x26cc33d86af0e06 0xe342a686d70daa 0x256c0fd85611b22 0x43018d9511b6)) (q (w 0xbdc027803112ca 0x86400581110042 0xd12000c025000e 0xc408889010d9e) (w 0x1fc2001c001000a 0x256c2dc80ef1a9e 0xe44b28d9511b6 0x30c0c085d303a6))) (q (q (w 0x7401b8033006a 0x44413280dd00d6 0xef2006c0050006 0x44006800f956e) (w 0x1400181110002 0xfc01a800e801b 0x444008801d001a 0x600280010006)) (q (w 0x309a001c0a90e29 0x1d9450180b5005a 0x3608880050112 0xfdc1c685190c99) (w 0x260446d895b1b22 0x47404485d30006 0x180c00580130002 0xf2001c00d000a)))) (q (q (q (w 0x1b5c321818700d6 0x25946ca88db18be 0x4c10c802f09ee 0x14000811d0112) (w 0x469980070006 0x166c1c4891e8003 0x140400980c28007 0x1400080030b36)) (q (w 0xc401380b68007 0x1400080031546 0x140454380048003 0x1e4001c0890026) (w 0x1c0018d32800f 0x1e2e980c28007 0xfac13e835d0111 0x2e00280010056))) (q (q (w 0x178c1a388f107a1 0x28c29d8ae30b12 0x180401a80670ae2 0x103c0238053003a) (w 0x24044fe8605179a 0x360028265004a 0x1144137858b153d 0x3e1a380050156)) (q (w 0x148c1a9849104dd 0x1447883d1001e 0x3418c82450186 0x2f340298047081e) (w 0x1814300890113fa 0x7401280370002 0xc002800b04ca 0x34cc002800b000e))))) (q (q (q (w 0xc40ec40078016 0x40038043010a 0x176c4f8400b8006 0x2c01e802300e2) (w 0x1c0218005010a 0x78a001c0030002 0x176c057400b8a6a 0x1c001800b016a)) (q (w 0x30a001c0050002 0xc2cd8d2d002a 0x604580050002 0xcac00040038662) (w 0x2a640048060800b 0x22c00280030002 0x40018228800b 0x80051056))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h24 h32 h56 h59 h73 h95 h107 h111 h119 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4049,(R u1 Z12 1),(R u1 Z12 1)⟩,Z960,Z2042,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z335,Z4155,Z335,Z335⟩,(R u18 Z1306 18),Z2275,Z3633⟩,⟨Z588,Z1510,Z2539,Z3868⟩,⟨Z726,(R u98 Z1841 98),Z2922,Z3965⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1051,Z2096,Z3343⟩,⟨Z392,(R u59 Z1357 59),Z2329,Z3697⟩,⟨Z620,Z1659,Z2630,(R Z3905 u8 8)⟩,⟨Z781,Z1892,Z2990,Z3984⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4106,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),(R u98 Z2160 98),Z3465⟩,⟨Z459,(R u32 Z1413 32),Z2363,Z3764⟩,⟨Z648,(R u98 Z1737 98),(R Z2696 u120 120),Z3926⟩,⟨Z818,(R u98 Z1937 98),(R u59 (R Z3042 u43 43) 59),Z4011⟩⟩,⟨⟨⟨Z277,Z4134,Z277,Z277⟩,Z1254,Z2241,Z3572⟩,⟨Z543,(R (R Z1471 u31 31) u61 61),Z2448,Z3828⟩,⟨Z701,Z1799,(R u56 Z2755 56),Z3945⟩,⟨(R u82 Z902 82),Z1997,Z3117,(R Z4029 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,Z964,Z2055,Z3317⟩,⟨⟨Z342,Z4160,Z342,Z342⟩,(R u82 Z1322 82),(R (R Z2297 u47 47) u61 61),Z3642⟩,⟨Z599,Z1532,(R u34 (R u18 Z2561 18) 34),Z3877⟩,⟨(R (R Z749 u31 31) u47 47),Z1855,Z2947,Z3971⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4091,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1058,(R u34 Z2119 34),Z3417⟩,⟨(R Z403 u88 88),Z1375,Z2333,Z3733⟩,⟨Z625,(R u34 (R u1 Z1669 1) 34),(R Z2644 u123 123),(R Z3911 u8 8)⟩,⟨(R u32 Z789 32),Z1899,Z2997,Z3992⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4111,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1126 u88 88),(R u107 Z2198 107),Z3491⟩,⟨(R Z484 u2 2),Z1428,Z2370,Z3784⟩,⟨Z658,Z1746,(R (R Z2721 u55 55) u61 61),Z3931⟩,⟨(R Z829 u96 96),(R u98 Z1944 98),(R u59 Z3075 59),Z4015⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4139,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1265,(R u107 Z2252 107),Z3591⟩,⟨(R u107 Z547 107),Z1481,(R (R Z2460 u47 47) u64 64),Z3832⟩,⟨Z706,(R u34 Z1810 34),Z2787,Z3951⟩,⟨(R u82 Z909 82),(R (R Z2009 u111 111) u119 119),(R (R Z3199 u61 61) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,(R u82 Z998 82),(R Z2062 u120 120),Z3323⟩,⟨⟨Z346,Z4167,Z346,Z346⟩,(R u82 Z1329 82),Z2307,Z3663⟩,⟨Z610,Z1536,(R u98 (R u82 Z2587 82) 98),(R Z3895 u8 8)⟩,⟨(R Z772 u111 111),Z1868,(R (R Z2961 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨Z174,Z4097,Z174,Z174⟩,Z1065,(R u34 Z2132 34),Z3439⟩,⟨(R u1 Z415 1),(R Z1391 u123 123),Z2343,Z3741⟩,⟨Z631,(R u98 (R u65 Z1695 65) 98),(R u56 Z2652 56),(R Z3916 u8 8)⟩,⟨Z804,Z1904,Z3016,Z3998⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4125,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1178 u88 88) u119 119),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3505⟩,⟨(R (R Z510 u66 66) u73 73),Z1440,Z2376,Z3803⟩,⟨(R Z665 u73 73),(R u107 Z1777 107),Z2733,Z3937⟩,⟨(R u18 (R u1 Z840 1) 18),Z1955,(R Z3097 u64 64),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),Z4144,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,(R Z1285 u73 73),(R u107 Z2256 107),Z3613⟩,⟨(R u107 Z557 107),(R (R Z1497 u95 95) u125 125),(R u128 Z2478 128),Z3849⟩,⟨Z716,(R u98 Z1827 98),(R Z2801 u120 120),Z3955⟩,⟨(R u82 (R Z916 u66 66) 82),(R u56 Z2014 56),(R u128 Z3215 128),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,Z2083,Z3335⟩,⟨Z352,Z1341,(R (R Z2323 u111 111) u125 125),Z3682⟩,⟨Z616,(R Z1552 u96 96),(R u59 Z2608 59),(R (R Z3900 u8 8) u23 23)⟩,⟨(R (R Z776 u95 95) u111 111),Z1881,Z2972,Z3980⟩⟩,⟨⟨⟨Z187,Z4101,Z187,Z187⟩,Z1074,(R u98 Z2151 98),Z3460⟩,⟨(R u1 Z423 1),(R u32 Z1395 32),Z2358,Z3760⟩,⟨Z637,(R u98 Z1731 98),Z2681,Z3921⟩,⟨Z810,(R u34 Z1918 34),(R u63 (R u59 Z3025 59) 63),Z4005⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4130,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3553⟩,⟨Z518,Z1447,Z2380,Z3813⟩,⟨Z671,(R u107 Z1790 107),(R (R Z2748 u119 119) u125 125),Z3941⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1982 u47 47) u55 55),Z3113,(R Z4025 u23 23)⟩⟩,⟨⟨⟨Z331,Z4150,Z331,Z331⟩,(R u18 Z1297 18),Z2262,Z3618⟩,⟨Z568,(R u32 Z1501 32),Z2512,Z3857⟩,⟨Z721,(R u98 Z1837 98),Z2912,Z3960⟩,⟨Z949,(R u56 Z2025 56),(R u128 Z3219 128),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4051,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z961,Z2044,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z336,Z4156,Z336,Z336⟩,Z1311,Z2276,Z3635⟩,⟨Z590,(R u32 Z1513 32),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨Z735,Z1850,(R u59 Z2926 59),Z3967⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1052,(R u107 Z2102 107),Z3382⟩,⟨(R Z400 u88 88),(R Z1362 u31 31),Z2330,Z3703⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),Z2636,(R Z3906 u8 8)⟩,⟨(R u32 Z783 32),Z1893,Z2992,Z3985⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4107,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),(R u98 Z2161 98),Z3467⟩,⟨Z460,(R Z1418 u20 20),Z2364,Z3767⟩,⟨Z652,(R u98 Z1739 98),(R Z2699 u120 120),Z3927⟩,⟨Z821,(R u98 Z1938 98),Z3071,Z4012⟩⟩,⟨⟨⟨Z282,Z4135,Z282,Z282⟩,Z1259,Z2242,Z3579⟩,⟨Z544,(R (R Z1473 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3829⟩,⟨Z702,(R u34 Z1801 34),(R u56 Z2756 56),Z3947⟩,⟨(R u82 Z903 82),(R (R Z2005 u111 111) u119 119),(R Z3121 u123 123),(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,Z966,(R Z2058 u120 120),Z3318⟩,⟨⟨Z343,Z4161,Z343,Z343⟩,(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3644⟩,⟨Z601,Z1533,(R u98 (R u82 Z2577 82) 98),Z3878⟩,⟨(R (R Z750 u31 31) u47 47),Z1860,Z2958,Z3972⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,Z1059,(R u34 Z2125 34),Z3424⟩,⟨(R Z404 u88 88),Z1381,Z2335,Z3735⟩,⟨Z626,(R u98 (R u65 Z1689 65) 98),(R (R Z2645 u119 119) u123 123),(R Z3912 u8 8)⟩,⟨Z790,Z1900,Z2998,Z3993⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4112,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1167,(R u107 Z2200 107),Z3493⟩,⟨Z497,Z1429,Z2371,Z3794⟩,⟨Z659,Z1752,(R (R Z2722 u55 55) u61 61),Z3933⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),(R u59 Z3079 59),Z4016⟩⟩,⟨⟨⟨Z300,Z4140,Z300,Z300⟩,Z1268,(R u107 Z2253 107),Z3595⟩,⟨(R u107 Z548 107),Z1490,(R u128 Z2473 128),Z3842⟩,⟨Z707,(R u34 Z1813 34),Z2788,Z3952⟩,⟨(R u82 Z910 82),(R (R Z2010 u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z999 82),(R Z2063 u120 120),Z3325⟩,⟨Z347,(R u82 Z1331 82),Z2309,Z3665⟩,⟨Z612,Z1545,Z2594,(R Z3896 u8 8)⟩,⟨(R (R Z773 u95 95) u111 111),Z1874,(R (R Z2964 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨Z176,Z4098,Z176,Z176⟩,Z1069,(R u34 Z2137 34),Z3452⟩,⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),Z2345,Z3756⟩,⟨Z632,(R u34 Z1720 34),(R u56 Z2653 56),(R Z3917 u8 8)⟩,⟨Z805,Z1905,Z3017,Z3999⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4126,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3517⟩,⟨Z512,(R Z1441 u96 96),Z2377,Z3806⟩,⟨(R Z666 u73 73),(R u107 Z1780 107),Z2736,Z3938⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,(R u128 Z3108 128),(R Z4021 u23 23)⟩⟩,⟨⟨⟨Z328,Z4147,Z328,Z328⟩,(R Z1286 u73 73),(R u107 Z2257 107),Z3614⟩,⟨(R u107 Z558 107),(R Z1498 u125 125),(R u128 Z2480 128),Z3850⟩,⟨Z718,(R u98 Z1828 98),(R Z2805 u120 120),Z3956⟩,⟨Z917,Z2016,(R u128 Z3216 128),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4079,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1043,(R Z2088 u43 43),Z3337⟩,⟨Z380,(R u59 Z1345 59),(R (R Z2325 u111 111) u125 125),Z3684⟩,⟨Z617,(R u32 (R u24 Z1617 24) 32),(R Z2617 u55 55),(R Z3901 u8 8)⟩,⟨Z777,Z1882,Z2977,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4102,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1075,(R u98 Z2152 98),Z3462⟩,⟨(R u1 Z424 1),(R u32 Z1400 32),Z2359,Z3761⟩,⟨Z638,(R u98 Z1732 98),Z2682,(R Z3922 u23 23)⟩,⟨Z812,(R u34 Z1922 34),(R u63 (R u59 Z3029 59) 63),Z4006⟩⟩,⟨⟨⟨Z244,Z4131,Z244,Z244⟩,Z1236,Z2223,Z3559⟩,⟨Z524,Z1453,Z2381,Z3823⟩,⟨Z690,Z1791,(R (R Z2750 u119 119) u125 125),Z3942⟩,⟨(R u18 Z887 18),(R (R Z1983 u47 47) u55 55),(R u128 Z3114 128),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z332,Z4151,Z332,Z332⟩,(R u18 Z1299 18),Z2265,Z3619⟩,⟨Z575,(R u32 Z1503 32),Z2525,Z3860⟩,⟨Z722,(R u98 Z1838 98),(R u59 Z2914 59),Z3962⟩,⟨Z950,(R u56 Z2028 56),Z3220,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4052,(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,Z2046,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z340,Z4157,Z340,Z340⟩,(R u82 Z1316 82),Z2283,Z3639⟩,⟨Z593,(R u32 Z1516 32),(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨(R (R Z747 u31 31) u47 47),Z1852,(R u59 Z2928 59),Z3968⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1053,(R Z2115 u73 73),Z3385⟩,⟨Z401,Z1369,Z2331,Z3706⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123),(R Z3908 u8 8)⟩,⟨Z784,Z1894,Z2994,Z3986⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4108,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),(R u98 Z2163 98),Z3488⟩,⟨Z462,Z1423,Z2365,Z3773⟩,⟨Z653,(R u98 Z1740 98),Z2700,Z3928⟩,⟨(R Z826 u96 96),(R u98 Z1942 98),(R u59 Z3073 59),Z4013⟩⟩,⟨⟨⟨Z287,Z4136,Z287,Z287⟩,Z1260,(R Z2247 u43 43),Z3582⟩,⟨(R u107 Z545 107),Z1478,(R (R Z2458 u47 47) u64 64),Z3830⟩,⟨Z704,(R u34 Z1802 34),(R u56 Z2767 56),Z3948⟩,⟨(R u82 Z906 82),(R Z2007 u119 119),Z3177,(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4057,(R u65 Z30 65),(R u65 Z30 65)⟩,Z967,(R Z2060 u120 120),Z3319⟩,⟨⟨Z344,Z4165,Z344,Z344⟩,(R u82 Z1325 82),(R (R Z2300 u47 47) u61 61),Z3651⟩,⟨Z606,Z1534,(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨Z751,Z1866,(R (R Z2959 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,Z1063,(R u34 Z2126 34),Z3427⟩,⟨(R Z405 u88 88),(R (R Z1389 u95 95) u123 123),Z2339,Z3738⟩,⟨Z628,(R u98 (R u65 Z1692 65) 98),(R (R Z2646 u119 119) u123 123),(R Z3913 u8 8)⟩,⟨(R u32 Z793 32),Z1901,Z3001,Z3994⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4113,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1176 u88 88) u95 95),(R u107 Z2205 107),Z3495⟩,⟨Z498,Z1430,Z2374,Z3800⟩,⟨Z660,Z1765,(R (R Z2724 u55 55) u61 61),Z3934⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),(R u59 Z3081 59),(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z315,Z4141,Z315,Z315⟩,Z1274,(R u107 Z2254 107),Z3596⟩,⟨Z555,(R (R Z1495 u95 95) u125 125),(R u128 Z2475 128),Z3847⟩,⟨Z713,(R u34 Z1814 34),Z2789,Z3953⟩,⟨(R u82 Z912 82),Z2011,(R (R Z3201 u61 61) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),Z2064,Z3327⟩,⟨Z348,(R u82 Z1332 82),Z2311,Z3670⟩,⟨Z613,Z1546,(R u59 Z2596 59),(R Z3897 u8 8)⟩,⟨(R (R Z774 u95 95) u111 111),Z1877,Z2965,Z3978⟩⟩,⟨⟨⟨Z184,Z4099,Z184,Z184⟩,Z1070,(R u98 Z2145 98),Z3456⟩,⟨(R u1 Z420 1),(R (R Z1393 u95 95) u123 123),Z2356,Z3758⟩,⟨Z633,(R u34 (R Z1729 u2 2) 34),(R u56 Z2664 56),Z3918⟩,⟨Z807,(R u34 Z1910 34),(R u63 (R u59 Z3019 59) 63),Z4000⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4127,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R u107 Z2220 107) u123 123),Z3521⟩,⟨Z513,(R Z1442 u96 96),Z2378,Z3808⟩,⟨(R Z669 u73 73),(R u107 Z1781 107),Z2745,Z3939⟩,⟨(R u82 (R u65 Z862 65) 82),Z1971,(R u128 Z3109 128),(R Z4022 u23 23)⟩⟩,⟨⟨⟨Z329,Z4148,Z329,Z329⟩,Z1288,(R u107 Z2258 107),Z3615⟩,⟨(R Z559 u73 73),(R (R Z1499 u95 95) u125 125),(R Z2483 u111 111),Z3852⟩,⟨Z719,(R u98 Z1829 98),(R u56 (R u24 Z2875 24) 56),Z3958⟩,⟨(R (R Z938 u20 20) u23 23),(R u56 Z2017 56),(R u128 Z3217 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4080,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1044 u22 22) u23 23),(R u107 Z2091 107),Z3339⟩,⟨Z383,(R u59 Z1350 59),(R (R Z2326 u111 111) u125 125),Z3686⟩,⟨Z618,(R u32 (R u24 Z1620 24) 32),Z2623,(R Z3902 u8 8)⟩,⟨Z778,Z1886,Z2978,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z194,Z4104,Z194,Z194⟩,(R u82 Z1107 82),(R u98 Z2154 98),Z3463⟩,⟨(R u1 Z426 1),(R u32 Z1401 32),Z2361,Z3762⟩,⟨Z646,(R u98 Z1735 98),Z2683,Z3923⟩,⟨Z814,(R u98 Z1932 98),(R u63 (R u59 Z3031 59) 63),Z4007⟩⟩,⟨⟨⟨Z275,Z4132,Z275,Z275⟩,Z1247,Z2236,Z3560⟩,⟨Z529,(R (R Z1469 u31 31) u61 61),Z2435,Z3826⟩,⟨Z694,(R u107 Z1792 107),(R (R Z2752 u119 119) u125 125),(R Z3943 u23 23)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R (R Z1984 u47 47) u55 55),(R u128 Z3115 128),(R Z4027 u23 23)⟩⟩,⟨⟨⟨Z333,Z4152,Z333,Z333⟩,(R u18 Z1302 18),Z2267,Z3620⟩,⟨Z581,(R u32 Z1504 32),Z2537,Z3861⟩,⟨Z723,(R u98 Z1839 98),(R u59 Z2915 59),(R Z3963 u23 23)⟩,⟨Z951,Z2039,Z3222,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4053,(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,Z2052,(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩,⟨⟨Z341,Z4159,Z341,Z341⟩,(R u82 Z1319 82),Z2294,Z3641⟩,⟨Z594,(R Z1525 u22 22),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R (R Z748 u31 31) u47 47),Z1854,Z2946,Z3969⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4090,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1057,Z2117,Z3405⟩,⟨(R Z402 u88 88),Z1370,Z2332,Z3726⟩,⟨Z624,(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123),(R Z3909 u8 8)⟩,⟨(R u32 Z787 32),Z1898,Z2995,Z3991⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4109,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1121 82),Z2166,Z3489⟩,⟨(R Z483 u2 2),Z1424,Z2368,Z3774⟩,⟨Z654,(R u98 (R Z1745 u66 66) 98),Z2719,Z3930⟩,⟨(R Z828 u96 96),(R u98 Z1943 98),(R u59 Z3074 59),Z4014⟩⟩,⟨⟨⟨Z288,Z4138,Z288,Z288⟩,Z1262,(R u107 Z2250 107),Z3589⟩,⟨Z546,Z1479,(R (R Z2459 u47 47) u64 64),Z3831⟩,⟨Z705,(R u34 Z1803 34),(R Z2778 u22 22),Z3949⟩,⟨(R u82 Z907 82),(R (R Z2008 u111 111) u119 119),(R (R Z3198 u61 61) u64 64),(R Z4033 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4058,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,Z969,(R Z2061 u120 120),Z3321⟩,⟨⟨Z345,Z4166,Z345,Z345⟩,(R u82 Z1328 82),(R (R Z2302 u47 47) u61 61),Z3661⟩,⟨Z607,Z1535,(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R Z771 u95 95),Z1867,(R (R Z2960 u123 123) u125 125),Z3974⟩⟩,⟨⟨⟨Z173,Z4094,Z173,Z173⟩,Z1064,(R u34 Z2131 34),Z3434⟩,⟨(R u1 Z408 1),(R (R Z1390 u95 95) u123 123),Z2341,Z3739⟩,⟨Z630,(R u98 (R u65 Z1694 65) 98),Z2647,(R Z3915 u8 8)⟩,⟨(R u32 Z796 32),Z1903,Z3015,Z3997⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4124,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u107 Z2211 107),Z3496⟩,⟨(R (R Z509 u66 66) u73 73),Z1436,Z2375,Z3801⟩,⟨Z664,(R Z1770 u43 43),(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),Z3085,(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z318,Z4142,Z318,Z318⟩,(R Z1282 u73 73),(R u107 Z2255 107),Z3604⟩,⟨(R u107 Z556 107),(R (R Z1496 u95 95) u125 125),(R u128 Z2477 128),Z3848⟩,⟨Z715,(R u98 Z1826 98),(R Z2800 u120 120),Z3954⟩,⟨(R u82 Z914 82),Z2013,(R u128 Z3214 128),Z4038⟩⟩⟩,⟨⟨⟨⟨Z113,Z4063,Z113,Z113⟩,(R u82 Z1011 82),Z2070,Z3328⟩,⟨Z349,Z1337,Z2320,Z3680⟩,⟨Z614,(R Z1548 u96 96),(R u59 Z2602 59),(R Z3899 u8 8)⟩,⟨(R (R Z775 u95 95) u111 111),Z1880,Z2966,Z3979⟩⟩,⟨⟨⟨Z185,Z4100,Z185,Z185⟩,Z1072,(R u98 Z2148 98),Z3458⟩,⟨(R u1 Z421 1),Z1394,Z2357,Z3759⟩,⟨Z634,(R u98 Z1730 98),(R Z2671 u20 20),Z3919⟩,⟨Z808,(R u34 Z1916 34),(R u63 (R u59 Z3023 59) 63),Z4004⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4128,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3524⟩,⟨Z517,(R Z1446 u96 96),Z2379,Z3809⟩,⟨(R Z670 u73 73),(R u107 Z1789 107),(R (R Z2747 u119 119) u125 125),Z3940⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1979 u47 47) u55 55),(R u128 Z3110 128),(R Z4024 u23 23)⟩⟩,⟨⟨⟨Z330,Z4149,Z330,Z330⟩,(R u18 Z1290 18),(R u107 Z2259 107),Z3617⟩,⟨Z565,Z1500,Z2488,Z3854⟩,⟨Z720,(R u98 Z1836 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3959⟩,⟨Z948,(R u56 Z2019 56),(R u128 Z3218 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4083,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1046 u22 22) u23 23),(R u107 Z2093 107),Z3341⟩,⟨Z386,(R u59 Z1351 59),(R (R Z2328 u111 111) u125 125),Z3688⟩,⟨Z619,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2624,(R Z3904 u8 8)⟩,⟨(R u32 Z780 32),Z1887,Z2989,Z3983⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4105,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1108 82),(R u98 Z2157 98),Z3464⟩,⟨Z429,(R u32 Z1406 32),Z2362,Z3763⟩,⟨Z647,(R u98 Z1736 98),Z2693,Z3924⟩,⟨Z816,(R u98 Z1936 98),(R u63 (R u59 Z3036 59) 63),Z4008⟩⟩,⟨⟨⟨Z276,Z4133,Z276,Z276⟩,Z1248,Z2240,Z3568⟩,⟨(R Z536 u43 43),(R (R Z1470 u31 31) u61 61),Z2446,Z3827⟩,⟨Z695,Z1795,Z2753,Z3944⟩,⟨(R u82 Z901 82),Z1991,(R u128 Z3116 128),(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z334,Z4153,Z334,Z334⟩,(R u18 Z1303 18),Z2269,Z3632⟩,⟨Z587,Z1507,Z2538,Z3866⟩,⟨Z724,(R u98 Z1840 98),(R u59 Z2916 59),Z3964⟩,⟨Z952,Z2041,(R Z3228 u125 125),Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
