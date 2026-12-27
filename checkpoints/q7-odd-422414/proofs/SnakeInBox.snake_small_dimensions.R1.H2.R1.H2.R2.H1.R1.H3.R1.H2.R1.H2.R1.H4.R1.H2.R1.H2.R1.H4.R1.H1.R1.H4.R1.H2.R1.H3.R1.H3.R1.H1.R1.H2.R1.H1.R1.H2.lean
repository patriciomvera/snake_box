import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2522334 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3539291) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 53328528793629) (lf 128657893703776) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021037) (lf 133606435250403)) (node (node (lf 112710479126669) (lf 9664503824) (lf 112710479126669) (lf 112710479126669)) (lf 8486285992611741450374) (lf 50033081278475) (lf 9298226494919463764140)) (node (node (lf 14161240211) (lf 11677319203) (lf 14161240211) (lf 14161240211)) (lf 11142049619144025096206) (lf 1089988771796639890) (lf 1990839)) (node (node (lf 50031738724379) (lf 119859250413626) (lf 50031738724379) (lf 50031738724379)) (lf 16443220149) (lf 121510733439179) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 53330676293649) (lf 16913309820) (lf 53330676293649) (lf 53330676293649)) (lf 581699) (lf 15638257891)) (node (node (lf 43433863667727) (lf 10201186328) (lf 43433863667727) (lf 43433863667727)) (lf 11879653513) (lf 14832738507) (lf 7584161873)) (node (node (lf 47830836387863) (lf 1876131) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446957) (lf 16443482325) (lf 1711436585663037532)) (node (node (lf 102815008776339) (lf 15435874368) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558581) (lf 68725718605901) (lf 3391797))) (node (node (node (lf 92919001391241) (lf 3342709) (lf 92919001391241) (lf 92919001391241)) (lf 417827) (lf 56630687899719) (lf 136905372803273)) (node (node (lf 82209907429036952849055752) (lf 102265050841116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 6862972516324592599178) (lf 53331750412365) (lf 1666395090623021106)) (node (node (lf 100615985504407) (lf 11677491246) (lf 100615985504407) (lf 100615985504407)) (lf 32439284441139) (lf 53332287348809) (lf 3195139)) (node (node (lf 103914386186389) (lf 14362001486) (lf 103914386186389) (lf 103914386186389)) (lf 1116994424628740264) (lf 121510733455517) (lf 3473729))) (node (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (lf 1482925) (lf 7047028745) (lf 129758144315562)) (node (node (lf 1543675923) (lf 95668115193886) (lf 1543675923) (lf 1543675923)) (lf 15906218155) (lf 1080987069898653896) (lf 139104933028083)) (node (node (lf 84628054252200188107210760) (lf 12214452278) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8929061900174174208146) (lf 136903762043081) (lf 3211543)) (node (node (lf 1288047087694594070) (lf 128657222615126) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 846779546229620890) (lf 53332555735073) (lf 3440975)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 35736342749201) (lf 138553498501216) (lf 35736342749201) (lf 35736342749201)) (lf 851282596235411612) (lf 860261)) (node (node (lf 918828892453707914) (lf 131951059927056) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046766631) (lf 129207314768011) (lf 925775)) (node (node (lf 29139004497941) (lf 12482723875) (lf 29139004497941) (lf 29139004497941)) (lf 96218744414351) (lf 6241820755) (lf 1117025763931635894)) (node (node (lf 50031738740763) (lf 126456320278586) (lf 50031738740763) (lf 50031738740763)) (lf 31339772796951) (lf 120960977617098) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 88521357598865) (lf 136354877866086) (lf 88521357598865) (lf 88521357598865)) (lf 630857) (lf 15504007367)) (node (node (lf 87420906365063) (lf 15369175064) (lf 87420906365063) (lf 87420906365063)) (lf 15637749897) (lf 15906513101) (lf 132507057660081)) (node (node (lf 47830836371475) (lf 15704809578) (lf 47830836371475) (lf 47830836371475)) (lf 91882494582086001678942224) (lf 1761367) (lf 139104664527069)) (node (node (lf 120409073901723) (lf 16643981376) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023607) (lf 68725987057741) (lf 3506487))) (node (node (node (lf 900812294652502150) (lf 3424633) (lf 900812294652502150) (lf 900812294652502150)) (lf 1466531) (lf 127008023060679) (lf 9150666052578913616040)) (node (node (lf 114910844559503) (lf 117658213859356) (lf 114910844559503) (lf 114910844559503)) (lf 3288703019) (lf 62128917192783) (lf 16309313747)) (node (node (lf 100615985488019) (lf 123156980039726) (lf 100615985488019) (lf 100615985488019)) (lf 63225878470707) (lf 66526426882073) (lf 3326211)) (node (node (lf 121506572181645) (lf 1876046) (lf 121506572181645) (lf 121506572181645)) (lf 32439015923739) (lf 139103322218709) (lf 3178821))) (node (node (node (lf 13624270987) (lf 86871082516496) (lf 13624270987) (lf 13624270987)) (lf 1368103) (lf 15638012103) (lf 68726792233005)) (node (node (lf 5570224147) (lf 10603749406) (lf 5570224147) (lf 5570224147)) (lf 12684992653) (lf 63227757764691) (lf 139104933028021)) (node (node (lf 7969822190145161576596) (lf 12214640694) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094107701) (lf 136903762026649) (lf 3375389)) (node (node (lf 88521357615255) (lf 138552827412566) (lf 88521357615255) (lf 88521357615255)) (lf 35738222026797) (lf 1585320401054597152) (lf 3277139)))) (node (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 35736342732825) (lf 15705350250) (lf 35736342732825) (lf 35736342732825)) (lf 1135011022027194524) (lf 1908965)) (node (node (lf 17043571204103) (lf 85772107743256) (lf 17043571204103) (lf 17043571204103)) (lf 3825541129) (lf 5436448843) (lf 876591)) (node (node (lf 117108525703317) (lf 639011) (lf 117108525703317) (lf 117108525703317)) (lf 96768768655502) (lf 7852433429) (lf 1693419988130267192)) (node (node (lf 87421711769739) (lf 136351925076026) (lf 87421711769739) (lf 87421711769739)) (lf 1396146674501730326) (lf 990912328639266970) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 3309935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123705863938201) (lf 136355146301546) (lf 123705863938201) (lf 123705863938201)) (lf 1876169) (lf 1908841)) (node (node (lf 96217938911367) (lf 133051108442136) (lf 96217938911367) (lf 96217938911367)) (lf 102816082665643) (lf 5436465227) (lf 1085497268139327664)) (node (node (lf 47832447049751) (lf 16241680498) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849705) (lf 1540279456911376406) (lf 139104597410012)) (node (node (lf 8043492070650799079562) (lf 14630469699) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 66524816023605) (lf 68725718491165) (lf 3440955))) (node (node (node (lf 2885787659) (lf 3539321) (lf 2885787659) (lf 2885787659)) (lf 434221) (lf 117661167575174) (lf 59930565173323)) (node (node (lf 114910844559497) (lf 126454307012636) (lf 114910844559497) (lf 114910844559497)) (lf 3288702989) (lf 101553901283135817486237712) (lf 2007157)) (node (node (lf 118209782210711) (lf 128654538260526) (lf 118209782210711) (lf 118209782210711)) (lf 102816619602099) (lf 66526426767385) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 16241279054) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414162721943142426) (lf 139103322218653) (lf 3293509))) (node (node (node (lf 15944059559947) (lf 100065222246416) (lf 15944059559947) (lf 15944059559947)) (lf 100617059377319) (lf 14027399305) (lf 132507057873069)) (node (node (lf 10134659219) (lf 123155906297886) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 63228026183699) (lf 9150688575524852891828)) (node (node (lf 1269787) (lf 131953610063926) (lf 1269787) (lf 1269787)) (lf 12416622771) (lf 136903761928345) (lf 3359007)) (node (node (lf 87971601793174) (lf 128657491050586) (lf 87971601793174) (lf 87971601793174)) (lf 68723570860061) (lf 123709823844560) (lf 3424599)))) (node (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (node (lf 53330676293661) (lf 16242221170) (lf 53330676293661) (lf 53330676293661)) (lf 1441187618913452064) (lf 57731273482279)) (node (node (lf 43433863553039) (lf 100065759117336) (lf 43433863553039) (lf 43433863553039)) (lf 12416524455) (lf 7315628109) (lf 13503521123394619293742)) (node (node (lf 1237015) (lf 14630469667) (lf 1237015) (lf 1237015)) (lf 35737416622097) (lf 14295916693) (lf 136905641238745)) (node (node (lf 120407060603027) (lf 14362001472) (lf 120407060603027) (lf 120407060603027)) (lf 12282388631) (lf 53332555817037) (lf 3244337))) (node (node (node (lf 22541666230281) (lf 3424627) (lf 22541666230281) (lf 22541666230281)) (node (lf 1008894837821505680) (lf 138554572243056) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 125358554317000) (lf 108807456308923179341512744)) (node (node (lf 1187857) (lf 10469269532) (lf 1187857) (lf 1187857)) (lf 102816082649227) (lf 5302214671) (lf 64329148424243)) (node (node (lf 87421443301523) (lf 16912769148) (lf 87421443301523) (lf 87421443301523)) (lf 797232803100295312) (lf 972895731106496662) (lf 1139544861982818492)) (node (node (lf 85837127663781805736280084) (lf 16107044931) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974297) (lf 123709890977997) (lf 3350935))) (node (node (node (lf 5033385995) (lf 3391869) (lf 5033385995) (lf 5033385995)) (lf 1482915) (lf 5973352521) (lf 129207851638955)) (node (node (lf 7674638256168252850316) (lf 136349911810076) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234829) (lf 132506252353737) (lf 68727597867093)) (node (node (lf 1253401) (lf 138550143057966) (lf 1253401) (lf 1253401)) (lf 133603213631667) (lf 119311441764505) (lf 3244303)) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 846779546229620890) (lf 8265136760400524181660) (lf 3457353))) (node (node (node (lf 86321394720907) (lf 9664315408) (lf 86321394720907) (lf 86321394720907)) (lf 127005875364007) (lf 8560262142083443769480) (lf 139104396091565)) (node (node (lf 10403111059) (lf 131951999451166) (lf 10403111059) (lf 10403111059)) (lf 3288719375) (lf 118211795902611) (lf 2040023)) (node (node (lf 32437539397651) (lf 12482773050) (lf 32437539397651) (lf 32437539397651)) (lf 12685090997) (lf 1558296054712647754) (lf 3490079)) (node (node (lf 1318945) (lf 138553095848026) (lf 1318945) (lf 1318945)) (lf 68723839311901) (lf 123709555343520) (lf 3359067))))) (node (node (node (node (node (lf 1138823) (lf 3244381) (lf 1138823) (lf 1138823)) (node (lf 18144022437905) (lf 131956428636256) (lf 18144022437905) (lf 18144022437905)) (lf 139100906021021) (lf 1089997568963535010)) (node (node (lf 112711552966797) (lf 15369109520) (lf 112711552966797) (lf 112711552966797)) (lf 8486322021408760414342) (lf 99740291179273090748661770) (lf 9298240007367613317292)) (node (node (lf 14161436819) (lf 11678277678) (lf 14161436819) (lf 14161436819)) (lf 97318524510375) (lf 1089990970819895442) (lf 1892567)) (node (node (lf 32437673615379) (lf 123157785346106) (lf 32437673615379) (lf 32437673615379)) (lf 16443154581) (lf 121510733439131) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 88521357631641) (lf 128658296356966) (lf 88521357631641) (lf 88521357631641)) (lf 614467) (lf 128108608643239)) (node (node (lf 81605370723237347941498886) (lf 117657945423896) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15637815465) (lf 15906480331) (lf 7584161841)) (node (node (lf 30238247673863) (lf 15435874339) (lf 30238247673863) (lf 30238247673863)) (lf 35737416572945) (lf 14832803989) (lf 1711436585663037500)) (node (node (lf 120407194820755) (lf 15704342592) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813337) (lf 68725718605853) (lf 3359031))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (lf 811043) (lf 56630687948871) (lf 136905372803241)) (node (node (lf 114908697059469) (lf 10469507100) (lf 114908697059469) (lf 114908697059469)) (lf 8633859947400709554314) (lf 44535523155985) (lf 16443662563)) (node (node (lf 118208171548823) (lf 11677581358) (lf 118208171548823) (lf 118208171548823)) (lf 63225610018867) (lf 66526963769431) (lf 3227907)) (node (node (lf 121506572230805) (lf 14630469710) (lf 121506572230805) (lf 121506572230805)) (lf 1116994424628740248) (lf 139103053766861) (lf 3506497))) (node (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (lf 1876141) (lf 99135754527527676485877768) (lf 129207784521898)) (node (node (lf 1812111379) (lf 100066161770526) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 1008921229187940496) (lf 139104664576213)) (node (node (lf 101715094462613) (lf 117659958689846) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 119311441666201) (lf 3277079)) (node (node (lf 1288047087694594062) (lf 131955757547606) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 102816283967642) (lf 1585320401323098192) (lf 3457359)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 53328528793617) (lf 15435874405) (lf 53328528793617) (lf 53328528793617)) (lf 1135011022429913260) (lf 893029)) (node (node (lf 1171471) (lf 133050571571216) (lf 1171471) (lf 1171471)) (lf 3825606697) (lf 119860459298954) (lf 925743)) (node (node (lf 10182981059645553156114) (lf 12483584058) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 96768768688294) (lf 7852433491) (lf 2039929)) (node (node (lf 50031738707987) (lf 128655343566906) (lf 50031738707987) (lf 50031738707987)) (lf 11437233557518980268054) (lf 990912328639266970) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (node (lf 123705863954585) (lf 138553901154406) (lf 123705863954585) (lf 123705863954585)) (lf 11953940565911115726914) (lf 15504007335)) (node (node (lf 96216999387271) (lf 126454038577176) (lf 96216999387271) (lf 96216999387271)) (lf 1400875) (lf 14027432077) (lf 132506789224625)) (node (node (lf 47832446984211) (lf 16107044899) (lf 47832446984211) (lf 47832446984211)) (lf 97318524526737) (lf 48934106587159) (lf 139104664527037)) (node (node (lf 120409073868947) (lf 16912449600) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136297) (lf 53332555702301) (lf 3522871))) (node (node (node (lf 900812294652559497) (lf 3449251) (lf 900812294652559497) (lf 900812294652559497)) (lf 1859747) (lf 118210990497927) (lf 1925227)) (node (node (lf 97316510998665) (lf 119857237147676) (lf 97316510998665) (lf 97316510998665)) (lf 3020251149) (lf 53331750412305) (lf 16309313715)) (node (node (lf 118208171532435) (lf 11677769774) (lf 118208171532435) (lf 118208171532435)) (lf 63225610002451) (lf 66526963769429) (lf 3350935)) (node (node (lf 121508719730837) (lf 15435874382) (lf 121508719730837) (lf 121508719730837)) (lf 1414163272303001642) (lf 123709890928797) (lf 3195205))) (node (node (node (lf 11476885643) (lf 9663963152) (lf 11476885643) (lf 11476885643)) (lf 30239724216359) (lf 13490512009) (lf 110016382146554406048989228)) (node (node (lf 3422773267) (lf 10603839518) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 63228026200147) (lf 139104664330421)) (node (node (lf 7969822186296669536392) (lf 15369420854) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7852204085) (lf 136904298930377) (lf 3391773)) (node (node (lf 88521357615247) (lf 123159932829786) (lf 88521357615247) (lf 88521357615247)) (lf 35738222026781) (lf 123709890961617) (lf 3342675)))) (node (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 53328528777241) (lf 16107044965) (lf 53328528777241) (lf 53328528777241)) (lf 35738222010417) (lf 1941733)) (node (node (lf 43431850270727) (lf 86871619387416) (lf 43431850270727) (lf 43431850270727)) (lf 7046897705) (lf 7315497035) (lf 843855)) (node (node (lf 117110136316053) (lf 1335374) (lf 117110136316053) (lf 117110136316053)) (lf 96218677297294) (lf 14564368595) (lf 1693419988130136120)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 1396146124410372118) (lf 120410617757850) (lf 3326251))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 123705863938193) (lf 138554169589866) (lf 123705863938193) (lf 123705863938193)) (lf 1745101) (lf 66527500755017)) (node (node (lf 711647915559436422) (lf 136349643374616) (lf 711647915559436422) (lf 711647915559436422)) (lf 96218878664843) (lf 5436465223) (lf 132506990543024)) (node (node (lf 47832446984199) (lf 16643981347) (lf 47832446984199) (lf 47832446984199)) (lf 132503030849681) (lf 1540278906820018198) (lf 139104597409980)) (node (node (lf 8043618171440365453450) (lf 15033172035) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 66524816023593) (lf 105180088500219139439820828) (lf 3473723))) (node (node (node (lf 2885804043) (lf 3187075) (lf 2885804043) (lf 2885804043)) (lf 10773348927599370633250) (lf 126457260597382) (lf 7181459531)) (node (node (lf 114910844690577) (lf 128653330300956) (lf 114910844690577) (lf 114910844690577)) (lf 7315267629) (lf 132506252353741) (lf 68727597867123)) (node (node (lf 118209782145159) (lf 131953073193006) (lf 118209782145159) (lf 118209782145159)) (lf 102816485367955) (lf 103972048106303450790821912) (lf 3383707)) (node (node (lf 8117414157133615939732) (lf 16643981390) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648939) (lf 139103053717661) (lf 3342661))) (node (node (node (lf 24740957921293) (lf 102264245534736) (lf 24740957921293) (lf 24740957921293)) (lf 96218610196615) (lf 15638143177) (lf 139104127639757)) (node (node (lf 10403094675) (lf 15369224222) (lf 10403094675) (lf 10403094675)) (lf 26941189349415) (lf 102157552558725185994768402) (lf 9298262528114529304756)) (node (node (lf 17044376608779) (lf 133053121708086) (lf 17044376608779) (lf 17044376608779)) (lf 12685058227) (lf 9150593986187843240136) (lf 3408159)) (node (node (lf 87971601793166) (lf 131956025983066) (lf 87971601793166) (lf 87971601793166)) (lf 68723839311925) (lf 1013430876934635680) (lf 3490135)))) (node (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (node (lf 35736342700049) (lf 16643981413) (lf 35736342700049) (lf 35736342700049)) (lf 1441187618913386528) (lf 7047274567)) (node (node (lf 43432789794827) (lf 102264782405656) (lf 43432789794827) (lf 43432789794827)) (lf 11342766217) (lf 6241755149) (lf 1974385)) (node (node (lf 17044108140563) (lf 14631067738) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446959) (lf 14832836821) (lf 136905641107641)) (node (node (lf 102814874558603) (lf 14630469696) (lf 102814874558603) (lf 102814874558603)) (lf 12282290327) (lf 68725987057755) (lf 3162419))) (node (node (node (lf 40133852274697) (lf 3506547) (lf 40133852274697) (lf 40133852274697)) (node (lf 1008894837687255184) (lf 136355683172466) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1630279) (lf 136905372803303)) (node (node (lf 44533509398543) (lf 10940022812) (lf 44533509398543) (lf 44533509398543)) (lf 129205167055019) (lf 5302181903) (lf 1666395641519816786)) (node (node (lf 100615582834835) (lf 100067235512366) (lf 100615582834835) (lf 100615582834835)) (lf 1080961229026328744) (lf 1777753) (lf 1139544861982818492)) (node (node (lf 85837127663781805736280076) (lf 16241279043) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 101717107875993) (lf 139103322218715) (lf 3375425))) (node (node (node (lf 5033517067) (lf 3416479) (lf 5033517067) (lf 5033517067)) (lf 1417385) (lf 7047094345) (lf 129758144512202)) (node (node (lf 7674638256168252850312) (lf 138548935098396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686315) (lf 123709085524113) (lf 68727597867061)) (node (node (lf 31338296188951) (lf 102266795671606) (lf 31338296188951) (lf 31338296188951)) (lf 133603213598867) (lf 123709622509769) (lf 3457297)) (node (node (lf 1302559) (lf 14362124374) (lf 1302559) (lf 1302559)) (lf 103366643826858) (lf 9298154428528259072156) (lf 3162443))) (node (node (node (lf 112709673787531) (lf 117657408552976) (lf 112709673787531) (lf 112709673787531)) (lf 127005338427527) (lf 1663051) (lf 132507057627309)) (node (node (lf 12013723795) (lf 133051511095326) (lf 12013723795) (lf 12013723795)) (lf 3154468903) (lf 120410819158163) (lf 2039991)) (node (node (lf 50029725442067) (lf 12482797626) (lf 50029725442067) (lf 50029725442067)) (lf 12416622741) (lf 1558296054712647706) (lf 3522847)) (node (node (lf 18144022470681) (lf 15033213024) (lf 18144022470681) (lf 18144022470681)) (lf 103916399665309) (lf 1013430876934635680) (lf 3391835))))) (node (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 35736342749209) (lf 133055940280416) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971869) (lf 1089999767986790562)) (node (node (lf 918820095555379338) (lf 126453501706256) (lf 918820095555379338) (lf 918820095555379338)) (lf 1384489) (lf 129207314784459) (lf 925803)) (node (node (lf 7748434236364146507923) (lf 12214255651) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524510351) (lf 1744981) (lf 1892535)) (node (node (lf 32437673615371) (lf 12483076154) (lf 32437673615371) (lf 32437673615371)) (lf 9002857885867424759956) (lf 121510733373595) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3342697) (lf 10134610055) (lf 10134610055)) (node (lf 88521357631633) (lf 131956831289446) (lf 88521357631633) (lf 88521357631633)) (lf 680003) (lf 15638257863)) (node (node (lf 87420906365067) (lf 119856968712216) (lf 87420906365067) (lf 87420906365067)) (lf 12416524425) (lf 13758980237) (lf 7583965233)) (node (node (lf 47832447000599) (lf 15436374118) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446953) (lf 16443416725) (lf 1711436585662906428)) (node (node (lf 102815008776331) (lf 16107044928) (lf 102815008776331) (lf 102815008776331)) (lf 35737953558569) (lf 68725987057749) (lf 3408183))) (node (node (node (lf 110512261243017) (lf 3375481) (lf 110512261243017) (lf 110512261243017)) (lf 1368227) (lf 47834057990151) (lf 132506789159081)) (node (node (lf 114908697059465) (lf 10469531676) (lf 114908697059465) (lf 114908697059465)) (lf 8633913990596238000266) (lf 53331750412361) (lf 16443662547)) (node (node (lf 100615582834823) (lf 117659421818926) (lf 100615582834823) (lf 100615582834823)) (lf 63225878454323) (lf 53332287348761) (lf 3260675)) (node (node (lf 103914386186381) (lf 15033172046) (lf 103914386186381) (lf 103914386186381)) (lf 1116994424628641944) (lf 121510733389981) (lf 3522881))) (node (node (node (lf 10403045515) (lf 83572547584016) (lf 10403045515) (lf 10403045515)) (lf 1876149) (lf 14027399367) (lf 1941613)) (node (node (lf 1812127763) (lf 102265185058846) (lf 1812127763) (lf 1812127763)) (lf 11879686285) (lf 1080978823225868432) (lf 139104664576181)) (node (node (lf 6789122479188201341064) (lf 119858981978166) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639475) (lf 136904298930389) (lf 3424537)) (node (node (lf 1288047087694561294) (lf 133055269191766) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 1548349) (lf 1585320401323098144) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 53330676293663) (lf 15436914790) (lf 53330676293663) (lf 53330676293663)) (lf 1135011022429913244) (lf 958565)) (node (node (lf 17043571204107) (lf 136349106503696) (lf 17043571204107) (lf 17043571204107)) (lf 3288670217) (lf 128656552321162) (lf 876647)) (node (node (lf 86321931657363) (lf 524323) (lf 86321931657363) (lf 86321931657363)) (lf 792729753094504590) (lf 6241853525) (lf 66528305946681)) (node (node (lf 50031738707979) (lf 131953878499386) (lf 50031738707979) (lf 50031738707979)) (lf 1396146674501828646) (lf 120960977617050) (lf 3424553))) (node (node (node (lf 13355901063) (lf 3211631) (lf 13355901063) (lf 13355901063)) (node (lf 123705863954577) (lf 131957099724906) (lf 123705863954577) (lf 123705863954577)) (lf 1679561) (lf 15503777959)) (node (node (lf 96217938927759) (lf 128653061865496) (lf 96217938927759) (lf 96217938927759)) (lf 58827831894059) (lf 15906611405) (lf 132506990739664)) (node (node (lf 30238650327047) (lf 16107462768) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849709) (lf 1540279456911474758) (lf 139104664395965)) (node (node (lf 120409073868939) (lf 639043) (lf 120409073868939) (lf 120409073868939)) (lf 66524279136281) (lf 68725987057693) (lf 3359035))) (node (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (lf 368675) (lf 127007083520135) (lf 7315742819)) (node (node (lf 114908697043081) (lf 123155772080156) (lf 114908697043081) (lf 114908697043081)) (lf 7315234859) (lf 62127843434513) (lf 16309182643)) (node (node (lf 100615985488007) (lf 15369355310) (lf 100615985488007) (lf 100615985488007)) (lf 92484965266054652776169490) (lf 66526963769417) (lf 3449251)) (node (node (lf 121508719730829) (lf 15704342606) (lf 121508719730829) (lf 121508719730829)) (lf 1414163272303001626) (lf 139103322218701) (lf 3227973))) (node (node (node (lf 13624369291) (lf 10939924496) (lf 13624369291) (lf 13624369291)) (lf 56628540153895) (lf 14564335817) (lf 139104396091627)) (node (node (lf 5570256915) (lf 117658348077086) (lf 5570256915) (lf 5570256915)) (lf 15906218125) (lf 63228026216531) (lf 9298276040563618513108)) (node (node (lf 7969822190145161576584) (lf 126456051843126) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094074901) (lf 123709622395033) (lf 3490077)) (node (node (lf 720663361889681550) (lf 14630559834) (lf 720663361889681550) (lf 720663361889681550)) (lf 68723839311931) (lf 123709890896033) (lf 3359063)))) (node (node (node (node (lf 1543577607) (lf 3228003) (lf 1543577607) (lf 1543577607)) (node (lf 35736342732817) (lf 16108003440) (lf 35736342732817) (lf 35736342732817)) (lf 35738222010401) (lf 2007269)) (node (node (lf 25840603766799) (lf 10939990040) (lf 25840603766799) (lf 25840603766799)) (lf 89464347826477860678582280) (lf 6241787981) (lf 843823)) (node (node (lf 954862087250813074) (lf 14362001443) (lf 954862087250813074) (lf 954862087250813074)) (lf 1450033) (lf 14832804051) (lf 1693419987324829752)) (node (node (lf 120407194837147) (lf 548928) (lf 120407194837147) (lf 120407194837147)) (lf 100617327796375) (lf 1810525) (lf 3359023))) (node (node (node (lf 13745036271623) (lf 3359091) (lf 13745036271623) (lf 13745036271623)) (node (lf 123705863905425) (lf 133057014022256) (lf 123705863905425) (lf 123705863905425)) (lf 1876173) (lf 66527500754985)) (node (node (lf 783705509597364358) (lf 138548666662936) (lf 783705509597364358) (lf 783705509597364358)) (lf 129204361732267) (lf 5436465167) (lf 132506722107568)) (node (node (lf 84022336846697872777953286) (lf 16644333688) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030833297) (lf 14564384979) (lf 139104597278908)) (node (node (lf 8043618172539877081226) (lf 15435874371) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 66524816023577) (lf 105181121517887267174711324) (lf 3506491))) (node (node (node (lf 5033287691) (lf 3219847) (lf 5033287691) (lf 5033287691)) (lf 1384611) (lf 1646665) (lf 130307900334283)) (node (node (lf 6493974569610265067656) (lf 131951865233436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094009357) (lf 123709085556881) (lf 66528306159701)) (node (node (lf 7896026202252887867526) (lf 133052584837166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 133603213615283) (lf 123709622509781) (lf 3178765)) (node (node (lf 8117414157133615939724) (lf 16912449614) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399648923) (lf 139103053652125) (lf 3211591))) (node (node (node (lf 42333143965709) (lf 9664200720) (lf 42333143965709) (lf 42333143965709)) (lf 127005338443943) (lf 14564270217) (lf 139104127639725)) (node (node (lf 12013707411) (lf 126454441230366) (lf 12013707411) (lf 12013707411)) (lf 26941189316623) (lf 102158438020455122562727954) (lf 2040051)) (node (node (lf 32437673631771) (lf 136351656640566) (lf 32437673631771) (lf 32437673631771)) (lf 12148170901) (lf 9150562459341049888920) (lf 3440927)) (node (node (lf 87971601760398) (lf 133055537627226) (lf 87971601760398) (lf 87971601760398)) (lf 35738221912093) (lf 123709823844512) (lf 3539287)))) (node (node (node (node (lf 4764917767) (lf 3178857) (lf 4764917767) (lf 4764917767)) (node (lf 53328528744465) (lf 16644874360) (lf 53328528744465) (lf 53328528744465)) (lf 1441187618644951072) (lf 7047274535)) (node (node (lf 25840603750407) (lf 10201071640) (lf 25840603750407) (lf 25840603750407)) (lf 15637749927) (lf 7315496973) (lf 7584194665)) (node (node (lf 47830433718291) (lf 15033172003) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688721) (lf 16443449557) (lf 1121530463204868280)) (node (node (lf 120407060603019) (lf 15033172032) (lf 120407060603019) (lf 120407060603019)) (lf 828762948696850582) (lf 53332555816989) (lf 3277107))) (node (node (node (lf 84122371432583) (lf 3539315) (lf 84122371432583) (lf 84122371432583)) (node (lf 319523) (lf 138554706460786) (lf 319523) (lf 319523)) (lf 47834058006599) (lf 132506789404873)) (node (node (lf 82209907429036952849072140) (lf 95667980976156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 129204361715851) (lf 12322785372643846045710) (lf 1666395641519816754)) (node (node (lf 118207768879251) (lf 102266258800686) (lf 118207768879251) (lf 118207768879251)) (lf 1080961228892078224) (lf 53332287348821) (lf 3162371)) (node (node (lf 103914654638235) (lf 16643981379) (lf 103914654638235) (lf 103914654638235)) (lf 136901614280857) (lf 123709890977949) (lf 3408193))) (node (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (lf 1482921) (lf 7047159881) (lf 129758144512170)) (node (node (lf 7674638256168252833928) (lf 10603487262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992683) (lf 132505178546321) (lf 112434528969722038816768052)) (node (node (lf 48929945346057) (lf 12214337590) (lf 48929945346057) (lf 48929945346057)) (lf 8929061901273753084066) (lf 136904298930391) (lf 3522833)) (node (node (lf 18144022421519) (lf 15369683030) (lf 18144022421519) (lf 18144022421519)) (lf 103366643826842) (lf 9298167940976408625308) (lf 3342667))) (node (node (node (lf 112710479093899) (lf 119856431841296) (lf 112710479093899) (lf 112710479093899)) (lf 6715398561535624495238) (lf 50033081294923) (lf 9298240007368016167116)) (node (node (lf 14161207443) (lf 136350046027806) (lf 14161207443) (lf 14161207443)) (lf 3154468879) (lf 133605361377491) (lf 1990887)) (node (node (lf 32437539397643) (lf 12482887738) (lf 32437539397643) (lf 32437539397643)) (lf 16443187381) (lf 1558296054712582170) (lf 3178789)) (node (node (lf 18144022470673) (lf 15369764960) (lf 18144022470673) (lf 18144022470673)) (lf 139100906021045) (lf 1859683) (lf 3440987))))) (node (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 53328528793625) (lf 136354475212896) (lf 53328528793625) (lf 53328528793625)) (lf 139100905906333) (lf 827491)) (node (node (lf 918828891648401546) (lf 128652524994576) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288670247) (lf 120410282221707) (lf 925799)) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (lf 97318524477583) (lf 5973385299) (lf 1761463)) (node (node (lf 50029859659787) (lf 15369453626) (lf 50029859659787) (lf 50029859659787)) (lf 1499191) (lf 120410684874907) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 123705863954589) (lf 133056342933606) (lf 123705863954589) (lf 123705863954589)) (lf 811075) (lf 15638257831)) (node (node (lf 96216999387275) (lf 123155503644696) (lf 96216999387275) (lf 96216999387275)) (lf 15637881001) (lf 14832771277) (lf 132507057856689)) (node (node (lf 30238650327059) (lf 15704342563) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446929) (lf 9003002018649834406036) (lf 1711436585126035516)) (node (node (lf 120407194820747) (lf 16241279040) (lf 120407194820747) (lf 120407194820747)) (lf 35737953558553) (lf 53332555767837) (lf 3424567))) (node (node (node (lf 900812294115631238) (lf 3408249) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400995) (lf 98531217785703672605851654) (lf 9150634525732254580904)) (node (node (lf 114909770817679) (lf 10469621788) (lf 114909770817679) (lf 114909770817679)) (lf 1417261) (lf 44535523123217) (lf 134706483716275)) (node (node (lf 118207768879239) (lf 119858445107246) (lf 118207768879239) (lf 118207768879239)) (lf 32439284424723) (lf 66526426882121) (lf 3293443)) (node (node (lf 121508719763613) (lf 827470) (lf 121508719763613) (lf 121508719763613)) (lf 1531963) (lf 139103053766813) (lf 3547567))) (node (node (node (lf 11476787339) (lf 85771570872336) (lf 11476787339) (lf 11476787339)) (lf 1026919682631073954) (lf 14564270279) (lf 68726792478765)) (node (node (lf 3422740499) (lf 10603724830) (lf 3422740499) (lf 3422740499)) (lf 15906250925) (lf 1728595) (lf 139104933028053)) (node (node (lf 7969714099905612644488) (lf 123157516910646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094074931) (lf 123709622493337) (lf 3522841)) (node (node (lf 1288046537603203086) (lf 136353804124246) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 35738222026805) (lf 1585320401323032608) (lf 3162451)))) (node (node (node (node (lf 89070240874630) (lf 3514795) (lf 89070240874630) (lf 89070240874630)) (node (lf 18143888220177) (lf 15704342629) (lf 18143888220177) (lf 18143888220177)) (lf 1135011022429847708) (lf 1876195)) (node (node (lf 43431850270731) (lf 138548129792016) (lf 43431850270731) (lf 43431850270731)) (lf 7046832169) (lf 1679437) (lf 876623)) (node (node (lf 99516339658901) (lf 1335360) (lf 99516339658901) (lf 99516339658901)) (lf 96768768688270) (lf 7852466261) (lf 1693419988130267224)) (node (node (lf 87421711769747) (lf 133053390143546) (lf 87421711769747) (lf 87421711769747)) (lf 1396146674501828630) (lf 120960977551514) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 88521223381137) (lf 133056611369066) (lf 88521223381137) (lf 88521223381137)) (lf 1745097) (lf 1044962122311188646)) (node (node (lf 96217938911371) (lf 131951596797976) (lf 96217938911371) (lf 96217938911371)) (lf 90068884478223274941366282) (lf 15906480269) (lf 132506990739632)) (node (node (lf 47830836371463) (lf 16241279011) (lf 47830836371463) (lf 47830836371463)) (lf 97318524493969) (lf 1540279456911474710) (lf 139104127525053)) (node (node (lf 6862900449933387776138) (lf 14362001475) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 35737953542169) (lf 68725718556701) (lf 3391803))) (node (node (node (lf 1006739467) (lf 3506553) (lf 1006739467) (lf 1006739467)) (lf 368681) (lf 126458200129735) (lf 7315742763)) (node (node (lf 114910844559501) (lf 15369207836) (lf 114910844559501) (lf 114910844559501)) (lf 4094042157) (lf 62128917192721) (lf 133605898215603)) (node (node (lf 118208171532423) (lf 126455514972206) (lf 118208171532423) (lf 118208171532423)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 16107044942) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1414163272302936090) (lf 123709890863261) (lf 3260741))) (node (node (node (lf 13624500363) (lf 95667175669776) (lf 13624500363) (lf 13624500363)) (lf 88859811084653856798556166) (lf 15638077641) (lf 132507057873101)) (node (node (lf 5570453523) (lf 119857371365406) (lf 5570453523) (lf 5570453523)) (lf 8707709976289488486540) (lf 63227757748243) (lf 9298276040563618513076)) (node (node (lf 7969822190145161560200) (lf 128655075131446) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 93091568025198314593337364) (lf 136904298930329) (lf 3522845)) (node (node (lf 720663361889681550) (lf 126458467762266) (lf 720663361889681550) (lf 720663361889681550)) (lf 33539064504349) (lf 123709622460577) (lf 3408215)))) (node (node (node (node (lf 1543626759) (lf 3260771) (lf 1543626759) (lf 1543626759)) (node (lf 53328528777233) (lf 16241279077) (lf 53328528777233) (lf 53328528777233)) (lf 1441187618913452080) (lf 1892455)) (node (node (lf 43432789811215) (lf 95667712540696) (lf 43432789811215) (lf 43432789811215)) (lf 11879653543) (lf 5436448781) (lf 647215)) (node (node (lf 954862087519248530) (lf 14362632278) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416622121) (lf 16443416787) (lf 16712016089)) (node (node (lf 102814874558611) (lf 639040) (lf 102814874558611) (lf 102814874558611)) (lf 12282388647) (lf 53332555817045) (lf 3211569))) (node (node (node (lf 22541129293831) (lf 3391859) (lf 22541129293831) (lf 22541129293831)) (node (lf 725166411895472272) (lf 136355548954736) (lf 725166411895472272) (lf 725166411895472272)) (lf 1876181) (lf 66527500509225)) (node (node (lf 783713206178758790) (lf 86871887822876) (lf 783713206178758790) (lf 783713206178758790)) (lf 129205167038635) (lf 5302214727) (lf 1990771)) (node (node (lf 84023517546404981246148614) (lf 16912449571) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030800529) (lf 14564384967) (lf 139104060407996)) (node (node (lf 1286173) (lf 15704342595) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 123709890978005) (lf 3522875))) (node (node (node (lf 2885902347) (lf 3375485) (lf 2885902347) (lf 2885902347)) (lf 1417379) (lf 5436416071) (lf 130307900137643)) (node (node (lf 7674566190327676371080) (lf 133051376877596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315365933) (lf 132505178579089) (lf 66528306159669)) (node (node (lf 7896026205551422750854) (lf 136351119769646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 102816619585683) (lf 136903762043093) (lf 3211535)) (node (node (lf 8117414155484147122316) (lf 119861129461846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399583387) (lf 9298167940976811344076) (lf 3342663))) (node (node (node (lf 9887797121271134789642) (lf 9664225296) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 100617059360903) (lf 15638012041) (lf 139104396091597)) (node (node (lf 14161191059) (lf 128653464518686) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 120410953392339) (lf 2040039)) (node (node (lf 50029859676187) (lf 138550679928886) (lf 50029859676187) (lf 50029859676187)) (lf 16443154611) (lf 1794139) (lf 3473695)) (node (node (lf 87421510402190) (lf 136354072559706) (lf 87421510402190) (lf 87421510402190)) (lf 68723839311917) (lf 123709823778976) (lf 3293529)))) (node (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 53330676293657) (lf 16912449637) (lf 53330676293657) (lf 53330676293657)) (lf 11806208974138999439392) (lf 6913024071)) (node (node (lf 43432789794823) (lf 10201096216) (lf 43432789794823) (lf 43432789794823)) (lf 12416589993) (lf 14027432139) (lf 7584194609)) (node (node (lf 30238650343447) (lf 15033720928) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605713) (lf 14564368533) (lf 2072701)) (node (node (lf 120409073885339) (lf 1876032) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 68725718605909) (lf 3309875))) (node (node (node (lf 110511187370119) (lf 3309941) (lf 110511187370119) (lf 110511187370119)) (node (lf 352291) (lf 138555109113976) (lf 352291) (lf 352291)) (lf 43435608825863) (lf 132506789404841)) (node (node (lf 82209907429036952849072136) (lf 100066027552796) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 129205167022219) (lf 1712209) (lf 1666395641519685682)) (node (node (lf 87421443301511) (lf 11677466670) (lf 87421443301511) (lf 87421443301511)) (lf 1466419) (lf 66526426882133) (lf 3187075)) (node (node (lf 86322065875085) (lf 16912449603) (lf 86322065875085) (lf 86322065875085)) (lf 136901614182553) (lf 139103053766869) (lf 3440961))) (node (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (lf 1876137) (lf 5973286921) (lf 1062978719843958954)) (node (node (lf 1204243) (lf 10940039198) (lf 1204243) (lf 1204243)) (lf 11611234445) (lf 132506252353681) (lf 112434676557187076642734132)) (node (node (lf 84628054252200188107210772) (lf 12214362166) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8929043885775664726162) (lf 123709622509721) (lf 3195157)) (node (node (lf 17044242358287) (lf 126458199326806) (lf 17044242358287) (lf 17044242358287)) (lf 103366643761306) (lf 1843297) (lf 3359055))) (node (node (node (lf 95118293082253) (lf 123154966773776) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707362447522) (lf 58829979639883) (lf 8855504637150434525356)) (node (node (lf 12013756563) (lf 138549069316126) (lf 12013756563) (lf 12013756563)) (lf 3154436111) (lf 120410953375891) (lf 1990871)) (node (node (lf 50029725442059) (lf 117660227125306) (lf 50029725442059) (lf 50029725442059)) (lf 12685058197) (lf 1558295504352788506) (lf 3195173)) (node (node (lf 35736342749213) (lf 126458870415456) (lf 35736342749213) (lf 35736342749213)) (lf 103916399599773) (lf 106993846205060452603936802) (lf 3490139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc7618e8327127d 0xc74437831b10e9 0x290634489d2863b 0x1a244e54a43946e) (w 0x11b421c4a458d0e 0x2894345894e948f 0x1a1c34a89529493 0x218c3b84a499492)) (q (w 0x784525c7bb0ee3 0x293e525841a949b 0x28dc501854f115d 0x294e0c481e094a3) (w 0x10743e2c7510f89 0x10743a787c294ab 0x212c4244a578ef2 0x1c4452dc7bf14b3))) (q (q (w 0x158c21c4a5d883a 0x1e56431879494bf 0x2124530c84b1015 0x1c4c531c5e91093) (w 0x299e10685e894cb 0x201a534c68711e9 0x218c4224a6b8ee2 0x29be1da871294db)) (q (w 0x201c3d6c8630f59 0x1f44402878294e3 0x1072539c42b04a6 0x1e8a53ac71314b6) (w 0x127c5234a6d94da 0x1dee3a8877a94ef 0x235253cc2bb0625 0x294a53dc9f30b3a)))) (q (q (q (w 0xfac46a4a7d8262 0x238415d88e494ff 0x1a143468a249503 0x2a160c481e29507) (w 0x2a1e106820910fd 0x2a26124835b001d 0x1e6a545c22d03e9 0x94c1a7877d10a6)) (q (w 0x2a360a881f68f37 0x105a547c3a90719 0x1a43304a9187da 0xad41968671061e) (w 0x2a563d687ba9527 0xfb420c8a978796 0x16ec4d54a99841a 0x1ab254dc99b133a))) (q (q (w 0x144c53b4a9d8cda 0x163c2c685f50bee 0x200c42187cc953f 0x196a2d9c5b30856) (w 0x292c0f24aa18cda 0x17e2552c41b1547 0x216c4044aa78ada 0x50c0fa4aa990b2)) (q (w 0x2ab60a181f09557 0x2bc557c917001d 0x157c0a181669563 0x2ad6057800e9567) (w 0x256255bc93b120e 0x203255ac939156a 0x2aee3e18ab9901e 0x20cc3f14abd8bce))))) (q (q (q (q (w 0x2afe26c85f88fc7 0x179a3a6c74d0f4d 0x216c3de47a794d6 0x2b0e20d8ac190b2) (w 0x2b160cc819d001d 0x201c3fcc8630ff1 0x2b263a787b4958f 0x1dcc3d7c85b0f5d)) (q (w 0x2b2656487fe9597 0x2b164858ac51301 0x66c48dc91b001d 0x2b16562819f032e) (w 0x106a566c7f910ad 0x24e40074acf957a 0x243e487800e95a3 0x3a48fc91f001d))) (q (q (w 0x63c0c8890b9216 0x17342e4843895a7 0x297e2ac8a5e95ab 0x2aca56bcabb0835) (w 0x24840074ab38456 0x1e8e43187a29243 0x1eea56cca5b0e25 0x2b761c88adb8f46)) (q (w 0xe4456fc74f0f51 0x18543984ae18ef2 0x212c3f84ae38c26 0x14c4573c77515cb) (w 0x1fb643187ec95d3 0x1d343ba4aeb908a 0x2bbe07c815695db 0xc3a578c907001d)))) (q (q (q (w 0xea44f34af38566 0x10e257ac99912c6 0x150c4ba4af78b86 0x201a57cc96712c6) (w 0x216c42c4afb8fda 0x1de63a7877890b3 0x259c4ce83a9140d 0x1d3c40685e695fb)) (q (w 0x277448b82668e9f 0x2bfe3e4842a922f 0x2c0630986150e65 0x24e6510893904cd) (w 0x2c0e47c868911d5 0x2c1634586950c71 0x2c1e4d28689132d 0x1d2e129874b0f09))) (q (q (w 0x7ca3c2c0fd0b19 0x4e40f84b09815e 0x3c586c1a11617 0x7da483c95b120e) (w 0x68448d4b0f8352 0xc2a588c1a9034a 0x2bc0fb4b138576 0x198258bc1a5162b)) (q (w 0x1ebc3d24b198576 0x197258ec3cd1637 0x68c0f84b1f8c02 0x1f7e43187de9643) (w 0x1fea591c4d915a9 0x2c9e3f78b2590b6 0x21543af4b298af6 0x2cae276857a8ebf)))))) (q (q (q (q (q (w 0x25ac4bb8b2312e1 0x148c0e58116965b 0x1a3c4a841cb86fe 0x23e434288f6965f) (w 0x23d434988ea9663 0x23ac34788f69667 0xfb41f588da966b 0x26241f588d0966f)) (q (w 0x235c1f5898e9673 0x22f41fc89589677 0x234c1fc8a32967b 0x2d0634b8996967f) (w 0x295c0f24b43927e 0x240e481800e968b 0x3cc29181c3022d 0x2d2634989a0968f))) (q (q (w 0x1a4c4ef4b4b932e 0x244c0074b4d9382 0x23340bb89ea9227 0x2d4615c830e969f) (w 0x191a140c2450501 0x2d4e35986af08de 0x2d5634686871459 0x262447a817511a1)) (q (w 0x11b423986b496af 0x25142a1895696b3 0x25243488a0096b7 0x28242d189ea96bb) (w 0xbac3304b5f919a 0x12a43414b6185ba 0x9741e14b638c26 0xc6420e43c3878a)))) (q (q (q (w 0x20e64258838878b 0x19c06a4b658f62 0x218c41a406180c2 0x2d9e33286ae90c7) (w 0x50c5b4c22303e1 0x96c13083c096d7 0x164c250848c96db 0xa6413f4b6f8b1a)) (q (w 0x2dc6560841884ff 0x2b043924b738e4a 0x20dc42d87a496eb 0x2de60c781f096ef) (w 0x1a025bdc2a708f1 0x1bfc51346818c26 0x1bf44f24b7d8e06 0xf725becb7d13be))) (q (q (w 0x211a5bfc37106f2 0x2a541e64b8190b2 0x2e16429873c9707 0x2e1e12980010efa) (w 0x1c4a5c4c6310e21 0x1b4c47e46d58daa 0x20de42d88369717 0x279a5c6c8631089)) (q (w 0x27a44ef86d30dee 0x20d435e4b8f96fa 0x1eec19f87538ea6 0x2e460d1890e906b) (w 0x279a5c9c475008d 0x277a5caca290e06 0x2e565ca86f70df2 0x2e5e51883a91345))))) (q (q (q (q (w 0x27925c5cb8b11fd 0x279a5ccc6f50df2 0x2e665cc8a3b0dfe 0x25cdc33f0739) (w 0x7da39ec73f0e7a 0x1afa39fc1a30f0a 0x2c6c1c94b9d8da6 0x68c48f4b1b8796)) (q (w 0xc4416d82c4973f 0xf9420c4ba18626 0x91412383129747 0x22ca5d0cba1174b) (w 0xf3a5d3c3a70752 0xab44ab4ba9952a 0xea449f42ad9322 0x6a42c64bab9276))) (q (q (w 0x1d463a887b6975b 0x274a3dbc6d30e49 0x265a5d7c9c10df2 0x183c3014bb1974e) (w 0x1eb442b4bb38496 0x1ac0368662976b 0x2ee6332865c976f 0x1abc359846f09c5)) (q (w 0x19c03486629777 0x2efe1d4841c977b 0x19725e0c3eb132d 0xaac1894bc38cda) (w 0xbc1884bc584d2 0x2f2615d830e978f 0x2f2e36883e50e69 0x239a5e6c66d0e61)))) (q (q (q (w 0x1be44b14bcf8752 0xd243604bd18df6 0x1bdc37a860297a7 0x1c04382860297ab) (w 0x2bde2df8af697af 0x1bc25ecc0fd03e1 0x2b6c1c74bdb8a3a 0x6ac2c64bdd8832)) (q (w 0x1cdc1c0873097bf 0xb84173830e97c3 0xb74171830e97c7 0x2f8e5f1873717cb) (w 0xa0a5f3c297061d 0xc3c18982970056 0x2fae1a483cc97d3 0x1ab25f6c5170a01))) (q (q (w 0x19943564bef8c7a 0x2fce290873697e3 0x1f243f3c8530fcd 0x1c4a5fac42b09e6) (w 0x214c3ed4bf78da2 0x2fe636989d48fb7 0x3725fdc6310c5d 0x9a41c84bfd88ea)) (q (w 0x30061d689a897ff 0x10e2601c4fd0b25 0xfc44614c058b72 0x302628d8438980f) (w 0x191a605c2610679 0x303635686b30546 0x303e2aa855b0871 0x17da608c2e30811))))))) (q (q (q (q (q (q (w 0x15ac21c4c13844e 0x305e2db8c04982b 0x1b4c60cc5490e25 0x307636887109837) (w 0x3a60fc2bd0625 0x2e143e44895912a 0x3a3e4c42b0002 0x136421c425584aa)) (q (w 0x308605281f2970b 0x308e2fc84a70be9 0x309621684330aea 0x17d21acc35907c5) (w 0x1cc2613c5f708da 0x6044644c298a3a 0x8b40f94c2b93ae 0x2b5c2f24c2d814a))) (q (q (w 0x170c242858e95af 0x30c61158b0c985f 0x14ba619c5bb0e69 0xb645394c3595ce) (w 0xec41d98511093a 0x6e40dd87250e4e 0x1eec3b488570832 0x164c250858c8ed3)) (q (w 0x30e609081e0986f 0x78a61dc85b0ee5 0xfb410483cd1596 0xe41db8160987b) (w 0x1bfc3818602876f 0x11f424087c88c07 0xfe40bb8768987f 0x2b2c1e7476983fe)))) (q (q (q (w 0x310e17587309883 0x16342c4806d0919 0xe3c57681e4988b 0x31261fc8418988f) (w 0x1392625cad90831 0x10bc2f885f50466 0x137c4384c4d8866 0x313e10f821b12ce)) (q (w 0x1ad2628c1a907b9 0x2bec2f44c538c76 0x30ec3fd4c558a62 0x6242be8a530ff7) (w 0x15b42b384389877 0xc5431886b498af 0x107462dc71518b3 0x159460a4c5d876a))) (q (q (w 0x2e162698b84982b 0x317e1bb838107b5 0x132c0f18a6b0bd1 0x5d40f04c61812e) (w 0x364010804898c7 0x166c2be4c6581ba 0x2f9e5f3831298cf 0x31a62bd8ac70bc9)) (q (w 0x1f72635c2a5008d 0x424187490f72 0x31be339865a98db 0x7ca638c22903e9) (w 0x1a244a94c73832a 0x31de106893e98eb 0x29463cc22903d9 0x2b7e56f87f298f7))))) (q (q (q (q (w 0x253a63ec3dd1279 0x2bb41c74c7f8d26 0x250a641c1e11903 0x24fa642c94f0d26) (w 0x29842f24c878432 0x2b9c0f247f18fe2 0x3440b24a618a5e 0x4c457481e081a3)) (q (w 0x322626285e895d3 0x24fa645c2970501 0x44c0b54c8d843e 0x1f4e3e9842a8227) (w 0x1c9a647c3b5127d 0xfb449f4ac19582 0x1fce40787f29923 0x7cc0fb822b02a9))) (q (q (w 0x20443e28c489927 0x1eae3e387aa992b 0x2034407885f0e4d 0x325e1f883cc901b) (w 0x29ae2f38a6b03c5 0x17c264cc13103c1 0x14ba64dc4ad0952 0x250a64ec80b15ca)) (q (w 0x10aa64fc9530d12 0x201c2f147cd8f9a 0x328e37e8c849943 0x24fa652c6e10e61) (w 0x16e42c44ca79892 0x6242be4ca9890a 0x1f463e8842a9957 0x178c656c8490e1d)))) (q (q (q (w 0x1cdc39985950da2 0x1ffe40787fe995f 0xe3a658c1ad0b25 0x16fc3984cb38262) (w 0x325664a85e4996b 0x197432d806f0915 0x32e652d8418996f 0x32ee37185c90e61)) (q (w 0x32f62fb851b0bf1 0x1c3a65fc6310d5d 0x12fc2f44cc18c62 0x331631d86ac9987) (w 0x78a663c3b51895 0x9241b04cc9812e 0x9f6122827c86c3 0x1bc2376c6150dd9))) (q (q (w 0x185437946f18c2a 0x181612586048de7 0xb021afc24906bd 0x91c16242c1848e) (w 0xb0e12382c2858b 0x1bba141c2450505 0x9241ae46ef8c2a 0x19fe309867e86bb)) (q (w 0x1a0a324c6110c91 0x184c33e46838c26 0x191e30886468cfb 0x2f6a13fc24504fd) (w 0x92c5ea4bdb8c2a 0x2f5e1258bd697ab 0xaba301c24b0c05 0x182431c42af847e)))))) (q (q (q (q (q (w 0x120e21184828c73 0x1b7236fc60d0dbd 0x9041a746dd8c1a 0xd36120834c869f) (w 0x13d2335c60b0cd5 0x109427944f5884a 0x9be11e826e89e7 0x17fa223c421088d)) (q (w 0x182458245ff8486 0x307e0578c1e960b 0x1e6a5d2cba517d1 0x172c626479b8482) (w 0x31362118c6c97d3 0x261fc423187d 0x1d2400047478e8e 0x1d063a080008e93))) (q (q (w 0x23a1c7430001 0x1df412940018e8a 0x1df63bf82528e8b 0x94a3bfc78104a5) (w 0x1e3414a42538f06 0xdbe3d0836e852b 0x10aa3c0c7cb0855 0x1f64231442b8f9e)) (q (w 0x1e0e416869888c7 0x1daa34cc8310d31 0x216c1b7476b90b6 0x1d96425876486df) (w 0x1d6a14ac84b0529 0x20cc231475b9066 0x1db6407876c88c7 0x1d9a3aec7c70eb9)))) (q (q (q (w 0x1f1c3b747678f8e 0x1e3642988128edf 0x1d023c3c8530f0d 0x21543be474190aa) (w 0x1e0642a87808efb 0x20823d0c8431029 0x210c3a147c79086 0x1dfe421877e8e87)) (q (w 0x205a3e5c8430f99 0x20bc00047cd905e 0x10ae417842a8003 0x1d1a3e7c8050fed) (w 0x20143e84747900a 0x1e4e3dc87928fa3 0x3a3a4c7b90e91 0x9640074245848a))) (q (q (w 0x92e125800e84b3 0x3a123c247001d 0x95c00742498492 0x1ee646f800e84af) (w 0x3a3ecc925001d 0x24b400747f79262 0x203e45d800e900b 0x3a409c935001d)) (q (w 0x21b400748159252 0x1e0038266801f 0x99a005c00b04cd 0x109c2ff400d801a) (w 0x183c30242678c0e 0x18161058c608bff 0x14fe2a3853f0fa1 0x325a40bc7af0799))))) (q (q (q (q (w 0x1c12448218302 0xfac20c482d8016 0x20c61da8c48905f 0x29ca419c4ad0d65) (w 0x552319c6330c6a 0xb742084843804a 0xf7416e82c29097 0x2bac297485387c6)) (q (w 0x2eac65348558e26 0x205e40b877290b7 0x1a02436c6771819 0x22ee35686b505ce) (w 0x1d2246fc2eb0cfd 0x24960f2812f0252 0x15f2494c3f70e95 0x1062496c727159a))) (q (q (w 0x106a498c3ed076a 0xdfc08a49359582 0x7c40e881d501e2 0x31b63a4881a98c3) (w 0x173c26a82330bed 0x329e03382c2992f 0x332e20e8a5b0e29 0x1acc35683150c62)) (q (w 0x340038902999b 0xc5449a49038016 0x18ec35686b50cca 0xfb40cf893c926b) (w 0x24f66248419117a 0x81445e819511c1 0x333e1da893d0422 0x3122668cacd0af5)))) (q (q (q (w 0x24fc59e8cd396ea 0x1c1465e8bab03f2 0x1b4c2e588bd0b2a 0x334a66ac5c912b2) (w 0x2152669cb3d042a 0x2eac6694855824a 0x137c4378705127e 0x256436988bd0b2a)) (q (w 0x255c6428c9f19aa 0x253421c85cb0b92 0x3212669cca312aa 0x334e6698c858dee) (w 0x1c9266ac7fb0af5 0x33461f8818119a2 0x15e435d86510e41 0x1ae42bd465190b2))) (q (q (w 0x196a66bc7251042 0x1cd266cc5fd0cca 0xd246414cdb8a2e 0xfe4561872499bb) (w 0x1cd2561c6d30b46 0x8545614cdf8806 0x338e170868299c3 0x8d43e28831112d)) (q (w 0x2b0c392831d10c2 0x1b4c49f85a307f2 0x494297431d83f2 0x339601382449063) (w 0x298242ac3ad10a9 0x339e2a481210406 0x2cba674ccd30be9 0x33ae4ac87310cda)))))))) (q (q (q (q (q (q (q (w 0x24ec676c705129d 0x33c642a869319df 0x33d66758cf38da6 0x251444b84ed1286) (w 0x14ec2aa85670a3a 0x334c4a6843919d2 0x327c651895512ae 0x33de3368cb699d3)) (q (w 0x14cc0978129187d 0x2c94572857f096e 0x5dc0f187730eea 0x21bc47088bd012e) (w 0x225c11a822b0462 0x24044a585490a8e 0x12dc2964cf983f2 0x1dd45928ae50afe))) (q (q (w 0x25c0bb81e30ee6 0x8c443788e1117a 0x33e40fc82350456 0x33f6090852e99f7) (w 0x211420c8bcb0e25 0x2f2e3fa87ed0f8a 0x14b4092844319dd 0x33cc4ac8bcb0a5e)) (q (w 0x33e467d8897076a 0x250c0fc84ed127e 0x1a4c381894e99df 0x19ac3e8882899f3) (w 0x33fe67c894499f7 0x334c4a1850519de 0x253421c8ca312aa 0x340604b81e499df)))) (q (q (q (w 0x340e3be881f0c71 0x2dd2636cc6d04cd 0x1aea5bacc490b46 0x33a2682c52d0c3e) (w 0x7d2674c95719de 0x33b45d54cef8152 0x1eec49e8ced8d26 0x331a683c1f90ee2)) (q (w 0x2cf4684c8970a92 0x332447082270456 0x7e438f86d31a0e 0x33b420c4b3d82e2) (w 0x7e466487710f76 0x3422676c4df10de 0x1b4467688e10456 0x19b439b873107ca))) (q (q (w 0x5c449f8b3d12b2 0x328c4aa858d188a 0x21bc2fa81f91286 0x2cf666985f109be) (w 0x33d2673c09719cd 0x3122676c8970a92 0x24ec5d581311546 0x7e4349894f0e0a)) (q (w 0x25c11888bd127e 0x21bc4a1822b11c2 0x33b44a18ceb09be 0x10e459e84e70a2e) (w 0x250c6518955129a 0x33fc66985f10bea 0x251c4ab8c9f1286 0x80c61c4aa399d2))))) (q (q (q (q (w 0xed456c8cce967b 0x2f344ac86d3127e 0x317256cc58d188a 0x1dd43b88a590f76) (w 0x225c56c8c9e98bb 0x14ec28985670a3a 0x10e467489471546 0x25544ab8cd3129a)) (q (w 0x8ac5554aa39946 0x327e2498c4c9557 0x1c8a667c5a319a1 0x1bdc63f4cd190b2) (w 0x33a6373873099a7 0x1aba551cc851545 0x60466b4c858ce2 0x168c2bd4cd78b46))) (q (q (w 0x134c63a4ceb82ee 0x33fe6118aa299db 0x1acc18a8ac3127d 0x256418e895303f2) (w 0x173c56a84a7117a 0x251c551894d095a 0x1cda18ecca312aa 0x33b45514d078702)) (q (w 0x21bc673889699db 0x1bc2673c2330462 0x33b42f84d098702 0x33fc4ab8943063a) (w 0x33b631886ac863b 0x33fe3fe8a590e1e 0x15e440c859f0fa1 0x1aec25b843d04ce)))) (q (q (q (w 0x21143f688630a5a 0x303431886170e1e 0x192c3378cff0d5a 0x33fe27686d3091e) (w 0x34263988d090e6d 0x2552685c4a10cb5 0x25344814d0d9946 0x343e10c8ad69207)) (q (w 0x1abc356833709c5 0x12cc2f14d118c7e 0x2c9457288090a5a 0x2bec2964d138ffa) (w 0x15e425884b70bc6 0xb241e74d139a26 0x101c68889029a2b 0x18e2688c6eb0866))) (q (q (w 0x13b46894d178526 0x253c38189451a27 0x175421c4d198d26 0x347639b8d1b8ba6) (w 0x240a614c51b1851 0x348619b8d1f866a 0x1062691cc291a11 0xb5c3354d25843e)) (q (w 0x19aa693c7210e4a 0x1c0c6064d29904e 0x1c843188bf09a57 0x1c0c5ad4d2d8e1e) (w 0x3464697c693129e 0x18e42148d269a33 0xda43a588251056 0x1c3c38982d70526)))))) (q (q (q (q (q (w 0x216452c87210e4a 0xda62f188091016 0x1cc439b842f1a21 0x253c4a8866d1a12) (w 0x256445e86930d1e 0x34642ca859b0b3a 0x177c35b868912a6 0x11a423286ac9a23)) (q (w 0x1acc23786ae88d3 0x34c637e8c7e9a33 0x138a686cd111a19 0x10cc35686af1a42) (w 0x1c3c3188d09085e 0x1cdc39886d10702 0xecc1294d1192ae 0x106c20e836307ea))) (q (q (w 0xc5419b893f1206 0x13d21fac9011296 0x13d6296853101d2 0x774470819503dd) (w 0x105620a893e83bb 0x772690c4a30919 0x77608c81f90116 0x1acc437833507e9)) (q (w 0xfd625f84cb0bc2 0x16d41fa8c870bd1 0x252c3e587d11006 0xb8c35743f59282) (w 0xa9423189030c62 0x4640b381690066 0x323444b843d0a62 0xce26285e903f2)))) (q (q (q (w 0x31dc47081950b19 0x22f4401c5e90b6b 0xcc1fa85ab092a 0x213c3e287ed1572) (w 0x145c4288845109a 0x34441c0851d0a4a 0x19b439b87311a12 0x16542ef895712b2)) (q (w 0xce4a38b5b128a 0xfd63878d170e25 0xfb420e83890699 0x21361b38315127e) (w 0xd9c1c48c910699 0xfb449e8c7c86cf 0xcfc1b3893f07ca 0x1784296853109de))) (q (q (w 0x139c2da43678966 0xd9c2dac6bb0bd2 0x216455c86bd0e46 0x213c3e287ed10c6) (w 0xfd44288845108e 0x207c40c879f04ce 0x25044a587810fa2 0x1b4c2d4869b0b2a)) (q (w 0x1a3c33285ad117a 0x1c4c3828baa86cf 0x255c4058a591207 0x139c5ad880316b6) (w 0x200e5ad89450a5a 0x1c8c2f484150e25 0x1fb442c880b108a 0x10f440187ef15ca))))) (q (q (q (q (w 0x16543328367098a 0x25543698b5b128a 0xcc2d688bd12ae 0x1a3c4a889470dfa) (w 0xd9e6868693129e 0x218c20d884d0d79 0x24fc42888450f8a 0x20643cf870f04ce)) (q (w 0x1f44318831509de 0x1ab4359852d0a62 0x12fc25984c50bc2 0x16a434789411296) (w 0x77425e44158da6 0x2ae42da41dd8a62 0x99c422884f10c6 0x1f4440f881907ea))) (q (q (w 0x1a6c4a0894b0f02 0x16d645e86d30d1e 0x255c3698b5b1205 0x2d6c2f4880b14b2) (w 0x138c08880d08bc3 0x56c35686af112e 0x1c3c3898631073e 0x77421c87e114b2)) (q (w 0x7e42c4847b090a 0x14c427381190bc2 0x16d422a843d0a5a 0x16542ef894d082a) (w 0x1b4c2d48b5b128a 0x16b445e895712aa 0x25444a386fd0066 0x3434349894f0d1e)))) (q (q (q (w 0x207c1fa40d186ce 0x2114481415b8f02 0xcc36980d10fda 0x2d6c4ab86fd12aa) (w 0x1a3c4a88693129e 0x1bf468440339a1a 0x14142d289590cda 0x253c34789510066)) (q (w 0x24ea019c5950d26 0x34635f83890e0a 0x13ca019c03318e9 0x77635e86bb01de) (w 0xd9e33784850cb5 0x349a019ccf90065 0x56c413884710b2 0x209a1c4c6d30f96))) (q (q (w 0x211469383f50f8e 0x14b43f787ed10b2 0x1314260838909d2 0x1b4c34786930966) (w 0x1a3c34986d306d2 0x21bc31f8d1e86d3 0x12fc2658a9d0d66 0x1bac4278ab90bc6)) (q (w 0x19b45e68d111a12 0x253c4a8836912b2 0x25044a586930d1e 0x254c2ef89571202) (w 0xcc34489450d6e 0xf9456b893e8713 0x3442974415862a 0x24c047874881a3))))))) (q (q (q (q (q (q (w 0x34403984ef017a 0xd8c14988250e96 0x1b44378871307ea 0x296420a8caf0e66) (w 0x85c3ae87ed10c6 0x21bc40888071016 0xc5425f84dd0bc6 0x18f468c88bd153a)) (q (w 0x16fc57b85c708aa 0x253c4a889590cda 0x2534349868f06d2 0x255c48089411296) (w 0x254c4a28d0d128e 0xe2435b80330d12 0xcc69889548067 0x1aec66c87208067))) (q (q (w 0x2114423886310b2 0xce67c8032811f 0x1c94068caa90bc9 0x106455d85e48527) (w 0xce697803286d3 0xe260d684890b21 0x197220acc9d0bc9 0xfac68744e98d86)) (q (w 0x16d61b9835e8a0b 0x1d761f185e187be 0x2a723cfc7a703c1 0x10723e3c46d08e6) (w 0x66c1ef47cb8f76 0x1402401c2bf0fc3 0x32a4426c58f0202 0x240621985b9090a)))) (q (q (q (w 0x14ec2b68ad9112d 0x10bc4a68b850be2 0x24f60ff841a9207 0x14ec2b68cf3112d) (w 0x255c4a68b850be2 0x10bc0198949128a 0xc7429d8cfe929f 0x25044a5894d09a6)) (q (w 0x2524551894712ae 0x339c470431d8066 0x2e142fb48e1844e 0x253e273894e9297) (w 0x25544a289010639 0x2cbc01989491546 0x255c4a78902863b 0x10b44aa80331292))) (q (q (w 0x1c4c64788969207 0x216a4a7c53b0ada 0x253c2fc81f90e0a 0x218442e87c514b2) (w 0x18f435686650e42 0x16f445e8c7f09b2 0xcc4a489030b2a 0x1bb44ab89550da6)) (q (w 0x216e4ac831d085e 0x14ec2b68cf5112d 0x252426c89570be2 0x225a45ec4ed0066) (w 0x17e429d856d19e2 0x13b445e85db11c2 0x1b4c4a2885b128e 0x1364216895712aa))))) (q (q (q (q (w 0x10bc37680331292 0x14b218ec959063a 0x34c418e485b8886 0x1da62d18768863b) (w 0x17d218ec31d18e9 0x2a8a45ec94b0aaa 0x23862f884d909a6 0x22ea18eccf90639)) (q (w 0x34b2481c42d0c7a 0x34224a7c85914b2 0x17dc55184a90866 0x1f1c55f4953984e) (w 0x1a3c4a88c7512af 0x2b5418e80331292 0x252418e894d12a6 0x19dc68449538066))) (q (q (w 0x31d4219831d12b3 0x2a8e01989491546 0x40456cc48d0b1d 0x2d6e62285010012) (w 0xc7447087c7165d 0x2a8c63a80331292 0x32dc31e8bb291c3 0x31d4551c66d153a)) (q (w 0x16ec2f6868f12a2 0x254c4708ad50b9a 0xcc4a4831d129a 0x3c408b40339946) (w 0xca18ec16d02de 0xc545b3403399a6 0x1f1442c841b0e4e 0x12fc2f388111012)))) (q (q (q (w 0x170421c48e1926a 0x12b467149358b8a 0xaba4a4c65b0cc6 0x23824a6c77f0f1e) (w 0x20342f348e18c76 0x14ca406c5ad07e2 0x10e2094c4ef0252 0x155c21c44ef8c82)) (q (w 0x15a421c45578ac2 0x129c52345618ae2 0x19bc35645698a36 0x2136426858892a3) (w 0x16324a9c3ed0831 0xfb420d4a478332 0x2d9e2428c6e965f 0x2eae33a84010e6d))) (q (q (w 0xd7a637c3fd0e69 0x31d61ed83df01fe 0x1cda379c3810de5 0x31f633a8c77880e) (w 0x2b5a63fcb851539 0x12fc35a4c8787da 0x216e276885a991b 0x23824a8cb8512a1)) (q (w 0x47c0f04c8f87da 0x1c8425f8bf09923 0x166c40388570bc6 0x327603f80d497e3) (w 0x335a651c6790e65 0x10a42234caf87e2 0x3943a48c4d0fae 0x15e42bd801d00b2)))))) (q (q (q (q (q (w 0x29ca214c52f0a5a 0x1df43cb47d7850e 0x1f6c24147978652 0xcd435947db95fe) (w 0x20c62a2883099a7 0x335e57b8ce90871 0x1c7266cc0fb07b9 0x742234ce38da2)) (q (w 0x3422223c52f0a5a 0x10a2673c4390ce6 0x33045f8442989da 0x20244a7880a97e3) (w 0x15ca660c5e5129f 0x33a633687c71852 0x34125f8c84517e1 0x1b4c5f887ed10c6))) (q (q (w 0x1a8c20e4cf189da 0x2aa43924cf38e2a 0x33d642485e49553 0x17623eac7810fa9) (w 0xc943a54cf9885e 0x1ae41c743218642 0x33fe09881e48d73 0x1b72682c3650f35)) (q (w 0x302236ec7d1107e 0x128c356483f8942 0x1f1c61484389a1b 0x29544084d0f8cda) (w 0x10b421985729a23 0x15ce23985729a2f 0xf8a45dcd0d1175 0x1fe42144d0d86b6)))) (q (q (q (w 0x347e2f288070fda 0x1632693c5430bd1 0xd245ee4d2d89f6 0x32b42f44bdd87da) (w 0x34be3f9883a995b 0x9f24acc43312b1 0x12a446f4d31852e 0x19fa46fc7350e62)) (q (w 0x13b42974d338866 0x34de0c781ee9a6b 0x312a69cc4ed0a59 0x13b45304d3b8da6) (w 0x5240f84d3d8242 0x86c1da8a749a7f 0x350e56483ce9a83 0x250a673cad519cd))) (q (q (w 0x15ac56a40338066 0x311a2b5c5f90bee 0x1b943994d45823e 0x352608185009a8f) (w 0x1c826a5c5ad0525 0x5040fa4d4d81a2 0x129625280869a9f 0x9126a8c1810af5)) (q (w 0x25826a9c02b01fa 0x355e4b88d558d12 0x21c26acc68912e1 0x25826adc8bf044a) (w 0x12246aec96f0d1e 0x358634b89609abf 0x17a2643c59b190d 0xae41ef4d119a22))))) (q (q (q (q (w 0x35960c78af09ac7 0x25846b3c6971275 0x32562d68c949ad3 0x35ae1fc85ad15ad) (w 0xf8a6b6c3b512e9 0x1ac1234d6f8576 0x35ce34589709ae3 0xc3a6bac3f10e4d)) (q (w 0x1a4c4b64d778556 0x35926bdc9611af3 0x2b045974d658322 0x35f610d895c9583) (w 0x35fe45f821512b9 0x22fa6c0c2bf07c5 0x360e438859d044a 0xda26c2c68f12dd))) (q (q (w 0x1d226c3c54f076a 0x10626c4c183030a 0x1c926c5c3b107e6 0xdae1f9841906d6) (w 0x36361f68ba9165d 0x363e2e785cb0871 0xebe1f383af0831 0xf8a6c8c1a90b25)) (q (w 0x36561ef8d9386e6 0x2bc26cbc7031af5 0x36664b5800d0016 0xc3c354865d1ab9) (w 0x166c56288be9b37 0x253c1f283f907be 0x2cbc369841b12b6 0x2a7440889770f8a)))) (q (q (q (w 0x1a3c265896f0bd2 0x25741108d9b12c2 0xc3c18a833310e2 0x167c3ea4ac592ce) (w 0x1fb421484470b42 0x25b2214c4ed0ff2 0x1aea223c6930e06 0x2954430459f8da6)) (q (w 0x21c439083b50436 0xc54199866512ba 0x22645ac86ad0da6 0x25ac60a856d12ea) (w 0x25cc34b893b085a 0x25dc349896d0dfa 0x25bc3448971153a 0x1f56239846d0d1e))) (q (q (w 0xccc2f184cb10e1 0x24ec29d8b59129e 0x1b4c3ea89670d2e 0x1a244b88a9d12ee) (w 0x25bc37e897308da 0x11cc349896d0d1e 0x29560cf83de8fab 0x1f546cdc6f712e9)) (q (w 0x25b23eac69312da 0x56a6cec6930dee 0x169411084cb14c6 0x56e34486930b52) (w 0x259c2b68d411131 0xccc4ae887102b6 0x14ec4b4895f062a 0x1f5434b893b08aa))))))))) (q (q (q (q (q (q (q (q (w 0x25dc6ce89750da6 0x11b43448971153a 0x1a3c4b786fd12e6 0x1ad4239869312da) (w 0x11b4239868912e2 0x9c1838d3082b7 0x56e0ad89608fab 0x298e369859b1981)) (q (w 0x3662660c59d18d1 0x342c5e64d31800e 0x343c31d87191766 0x1ab238cca9d0cda) (w 0x344c4b047178e2e 0x259c4b18d998b36 0x1c5c3378c150aae 0x14ec4b5871912ee))) (q (q (w 0x10a22abc9731aba 0x2fc42cd8cf11a26 0x87c4ae44298da6 0x258c52f88990e2f) (w 0x2964387845b0852 0x253c39085e310ba 0x257c4b5859b14c6 0x1b4c29d8969120a)) (q (w 0x15e425b89608853 0x215c3f687f91a72 0x258238cc4ed0e42 0x238c69e894f812e) (w 0x22fc119822710e2 0x258c0fc87190b46 0x315c60785f71132 0x146c369842912ce)))) (q (q (q (w 0x19bc336843912ee 0x56c29d896b0cca 0x10a64b98d5d0c96 0x259c45f8c1311c5) (w 0x16542cd85a3030e 0x11ec3a385790afe 0x99c073865b1032 0x1aec35f801d0bfa)) (q (w 0x257c2768d390a5e 0x257238cc64b120a 0x34ac4b14a6387da 0x1fb43fc88630e32) (w 0x14ec369870f108a 0x1ab431889731aba 0x25d42148c0d0c2e 0x1c660ad896b0aae))) (q (q (w 0x256456a8d2b19d1 0x10a438c89771a1e 0x56c4b5855712ea 0x5c41e744299aba) (w 0x146c28983ed0b1a 0xaac15d843912b6 0x2574310865d06ce 0x1a4c4b6815b12d6)) (q (w 0xc2a2abc6971276 0x162432b87198c4e 0x1c8421c85950a26 0x155c332866f0d4e) (w 0x2144423875110b2 0x14ec4b586d30e1e 0x24ec349896d02b6 0x25622abc6310d2e))))) (q (q (q (q (w 0x8da5f8cd0f15ee 0x1cfc0cc8cbd18ae 0x1f5413d8af1158a 0x357c32a86570c5e) (w 0x146c28985890b1a 0x1ab4199866f0872 0x25b449d85570d6a 0x25cc29d86930d2e)) (q (w 0x25943858bf112ee 0x25ac0ad8d5d0852 0x1a4c4b686f712ea 0xc14330442992c2) (w 0x1f5637e8d7a8aaf 0x166c68f44298852 0x10a62148d56958b 0x315c4b18d3d1131))) (q (q (w 0x2fc629d896b181e 0x2132674c0ab0621 0x25b437e85890a6a 0x111c4b145358d26) (w 0x367e0c4860499e3 0x166c689870312c5 0x25946d0c6fd12e6 0x25ac2b484330a6a)) (q (w 0x25c42698967093e 0x25b429d84290d12 0x1bdc4ac45358d26 0x15a437e853512ee) (w 0x25c4349896d12d6 0x1eda29ac4290d12 0x14ec6d04da387da 0x2f344bb869312da)))) (q (q (q (w 0x10e428e868912e2 0x10a42b4815b0a6a 0xed44ae4da192d6 0x13b40478da58e26) (w 0x25b437e89730da6 0x3324471408f8d26 0x256c3bd81710326 0xf941f6885103a6)) (q (w 0x313c1da8c4b0e26 0x22fc4ae868912e2 0x25cc04786d30b46 0x258c44c88710dfa) (w 0x315c2f784df12ea 0x36844b38565181e 0x2f342c4897712ca 0x25b421485690a76))) (q (q (w 0x147c34489710d26 0x14d421c85130a3a 0x344a047c96b02b6 0xccc2714c4f8b36) (w 0x256c100880c9a27 0x238c0cc81ab117e 0xc3c13d80ad15e2 0x199432a86570c5e)) (q (w 0x36861998d5f0d5e 0x78c0cc8201117d 0x2ac3bd88e315e2 0xc44428808b015a) (w 0x368431886270e1e 0x357c37b89750da6 0x25b42c681710666 0x24ec34489710d26)))))) (q (q (q (q (q (w 0x14ec4b384e30d2e 0x25cc0478513097e 0x25dc349896d0dfa 0x14743448971179a) (w 0x15a40ad85350872 0x18ba6d0c96b0852 0xc4c18886590d56 0x68c578827b0162)) (q (w 0x1dd452c8da49b4f 0x1b4c6d388e3167a 0x258c44c887102e2 0x315c26f858d12ea) (w 0x25dc6d08565181e 0x1bf46af8bcd12e6 0x25b421485690a76 0x24ec34489710d26))) (q (q (w 0x10e4289851d0d2e 0x23c4b5815b0a6a 0x1bf45f88972967b 0x22644388203012e) (w 0x1a4c4b68c5709be 0x2fc64b5868912e2 0x138c6afc333061d 0x25c4214815b17e2)) (q (w 0x24ec15e89650d12 0x2cf424580690d2e 0x344a5f8c08f0a6a 0x238c0f9830f0bde) (w 0x1b415e806917e2 0x14d40478b3d0916 0x1a2434b89711276 0xf7a047c42902b6)))) (q (q (q (w 0x23c4b044298576 0x13b461a8a52811f 0x2cf635583108a6b 0x7da5f8c32d061d) (w 0x2cf261ac1a30272 0x23c6ae4b3d8c4e 0x2f9c1418312811f 0xdcc39a4d13857a)) (q (w 0x3696110895c9b43 0x25d444c893112b9 0x34e42768b289263 0x369e32787229653) (w 0x592602c51b1809 0x1b4c5544da986f2 0x36ae19983109553 0x238a6d6cd9d12c1))) (q (q (w 0xf7c0b881930c0a 0xfe44ad88bf0576 0x1f1420d8b2f07ca 0x132c11085e91022) (w 0xc54199895d10e2 0x14ec54e89770d6a 0x1a244b8868f12de 0x36be4b086971276)) (q (w 0x297c2288029178d 0x1b4c38983b51132 0x23c29d86fd12e6 0x36b44ba869312da) (w 0x24ec199896b02b6 0x258434489710d2e 0x25dc29d8a671092 0x10e428d851d179a))))) (q (q (q (q (w 0x25bc344897112d6 0x138c25f89610d1e 0x36bc4ae85df02b6 0x2b431683109093) (w 0x138c199884911c6 0x25b4047815b1b5e 0x24ec34489710d26 0x18b62ef89610d2e)) (q (w 0x18b2424c3ed1a75 0x1a4c4b6808f0c4a 0x14dc68b462d92c2 0x36b404785df0c5a) (w 0x18b6314865a8a6f 0x238c10481711b19 0x7d4438895d0b1a 0xc54245895b0a26))) (q (q (w 0x127c53b85ef09be 0xb401482ab0576 0x1ab435789770006 0x189469184510cba) (w 0x25ac37e87030c52 0x259c3168dad02b6 0x25c434b893b0a6e 0x25bc349896d0d12)) (q (w 0x20fc04789610d1e 0x23c0ad896b0c5a 0x1a4c4b6868f12de 0x350443845ef92c2) (w 0xc4418a833312ba 0x25cc014802f0da6 0x25dc37e84511132 0x19bc3368c0f18ae)))) (q (q (q (w 0x25d429b89670bde 0x25b44b8893b1b5a 0x1a4c344869712de 0x56c04789610d1e) (w 0x7ca017c53b12d6 0x56e0c9808f844e 0x14de2f28ac70af1 0x17be0d281a115e1)) (q (w 0x198c32e84a30915 0x18a64b58d308c4b 0x18b637b870315f1 0x153c2a28bd112e9) (w 0x75407981d8907f 0xb8c1738736958f 0x2f4614e8282978f 0xf6a698c2750615))) (q (q (w 0x1aca6a0c3df01fe 0xba40434dad85c6 0x78a6d7c1d103a6 0x145c3784db182ee) (w 0x2bdc2c646c58d8a 0x36d61a486bc9b67 0x9226dbc37706bd 0x2d4a6dcc0fb004a)) (q (w 0x1aea6ddc25b065a 0x127c2714b8d971a 0x36fe5d4841a9b7b 0xb8c6e0c3730821) (w 0x2b7656e841c9b87 0x2e826e2c0fb0491 0x52c5904dc780d6 0x372e15c875c9b93))))))) (q (q (q (q (q (q (w 0x373612382450625 0x106a56ec3a715b9 0x2e7a6e7c3eb042a 0x12b43414b9f834e) (w 0x374e0a581f09ba3 0x3756451814b1129 0xe326ebc3490d7d 0x1cb43794dd98692)) (q (w 0x1cb617586828de7 0x376e0d180fd03ed 0x32c428085150b1d 0xc00481549bbb) (w 0x29be2a48a6e9bbf 0x14025c0cb810e45 0x336c6d94de18a2a 0x27e22dfc42f0b7e))) (q (q (w 0xdcc1b04cdb8da6 0x1c40398b869bc7 0x197425186629bcb 0x37a6344897c9bcf) (w 0x26604c80a110d1 0x264475809510f1 0x37ae22780308133 0x21d26f6c1310a5d)) (q (w 0x37be4ce88e70416 0x37c624285b90b1d 0x231a6f9c19303e1 0x37d64be88eb02ea) (w 0x263447c817511a9 0x280c34489c49bef 0x37ee2d685e49bf3 0x37ba6fec6710cb9)))) (q (q (q (w 0x37fe0fc80dd150e 0xf7a700c131188d 0x1cb66f3865d0e5a 0x380e4cb80a111cd) (w 0x1fda702c7470f21 0x381e50c800b000e 0x261c00580071215 0x382e0d483e29c13)) (q (w 0x4fc706c0b103e9 0x38460d18b0a9c1f 0x1c12382450615 0x150c6344e138016) (w 0xc2c0328ce49c2b 0x347044ce5861e 0x385e0d283de9c13 0x384a70ccd4119c9))) (q (q (w 0x38641ef4e13801a 0x140a70dc2b11c33 0x1ee2281c5830a2a 0x3447980070016) (w 0x2e04388458391e6 0x2c006890e9703 0x243a70ec99f000e 0x12a43404e1f8162)) (q (w 0x7da710c6af0d6a 0x962711c1390342 0x387a712c0af0162 0x2c41234e1f815e) (w 0xcb418583110566 0x33d667a87129c4f 0x38a60d081a5121d 0x2662715c1030b25))))) (q (q (q (q (w 0x1892716c9a10886 0xde41ed4e2f97ae 0xa7c14c830a9c63 0x38d61148cee9c67) (w 0x38526e3cdc70625 0x100463a4e1589da 0x2fce5f986f09c6f 0x2e8271cc03f02cd)) (q (w 0x36ea71dc313056a 0x19d432e4e3d8cf2 0xf7a720c2b51c7f 0x38c25f2c2b117ca) (w 0x2fcc3774e3186e2 0x132c26789ce8ddf 0x166c2ce88da899f 0x390e11581f497e7))) (q (q (w 0x1aba722cb850d69 0x63c6e94e478cda 0x374e0d08dd29c93 0x2c405680af001d) (w 0x393605881f69c97 0x13fc5b74e4f829e 0x394e2cd8c689ca3 0x7da72ac1a907bd)) (q (w 0x16b44fc4e57816a 0x22325f9cbf31196 0x2fe44e84e598996 0x7cc03383de97f3) (w 0x36e41ee4e5b834a 0x1b843994db983e6 0x1fc63f88d349cbb 0x36e240ec7871039)))) (q (q (q (w 0x1a46014db99cb6 0x397e256867e9cb7 0x198a730c2bb0c49 0xac53c4e638576) (w 0x41c1c24e6583ea 0x245ec8b6e9ccf 0x10b421785da97b3 0x2d7e5f98b5e9cd3)) (q (w 0x1cd2734ce69184d 0x388272fc7331cbe 0x33a2735c30b0576 0x91c2c18e6d84e6) (w 0x912737c2b10572 0xc3c18580ab014e 0x29c3dc4e6f9cde 0x136c21c4e718156))) (q (q (w 0xac1884e7389aa 0x2bdc2ec4e75804a 0x148468d84a715aa 0xcc13c88f49cef) (w 0x37f273cc6910d1a 0x6742c74e7b856a 0x138a73fc4891cfb 0xa7c3574e818866)) (q (w 0x3a1626485e69d07 0x3a1e18880670589 0x3a2619a83370b05 0x2952745c04302cd) (w 0x2e144814a558806 0x341c5e64903885e 0x39dc39b4d078cda 0x18ec3574e778e66)))))) (q (q (q (q (q (w 0x3a3e34b88ea9d1b 0x6ba748c5431959 0x1c0c4764e9380da 0x3a5e5c285f09d2b) (w 0x10e274cc66d0e65 0x67c2c64e9b89ba 0x3a7e23986489d3b 0x2c0a750c59b11dd)) (q (w 0x152442a4ea38cda 0x19bc31e843890ab 0xec01c8a729d4b 0x1034130840e9d4f) (w 0x346c203873a881b 0x26442a4889a881f 0x25d42a488989d53 0x192623786489d57))) (q (q (w 0x3ab62a18549114d 0x3ab44598545140d 0x27642a788a29d5f 0x10bc21984e49d63) (w 0x68c0d382449d67 0x3abc75889e69d6b 0x16e4243858a9d5f 0x22c42a28a049d6f)) (q (w 0x3aee033830a9d73 0xc4275ec471008d 0x315c55f4ebb9d76 0xa741884ebf885a) (w 0x7ec6484ec18546 0x7dc18483e29923 0x2d42761c14906ae 0xd4c1ee4ec5815e)))) (q (q (q (w 0x3b260d082449d8f 0xf741ef82b91b89 0x1f763c987dc9d97 0x2a1c434822111e1) (w 0x3b3615d8c5e950f 0x1982767c5bd153d 0x17e2768c49f0952 0x43c0b74ed3981e)) (q (w 0xcfc36883849dab 0x1bac21c4ed7820e 0xfac10c8ace9db3 0x30162ad8c04959f) (w 0x3b6e09c813f15e1 0x2f5a5eac60f17a9 0x183c3014bd78c1e 0x1bce29086f28c07))) (q (q (w 0x1292281c1010a05 0x2a1c6f744a580c6 0x18b6382862c950f 0x3b6a6f7cead1d61) (w 0x1b8c65a4ead8282 0x20b6006882c996b 0x38f271ac13f1c69 0x184c7524e3d84c6)) (q (w 0x34ae37c8d2a9d4b 0x1f6a36ec60d0db9 0x76c6ff47db8846 0x16fe21b85be9bff) (w 0x103a6b5c2191ad5 0x68c5ec440f84c6 0x18ce304863297b3 0x372a6ddc2631b75))))) (q (q (q (q (w 0x10b45514dcb8012 0x361e10f8d869547 0x28a758c2e10cfd 0x2eca3acc7430eb2) (w 0x382276dc62b0d96 0x140d74e09930e 0x16542c641af8006 0x2754265888e9dbb)) (q (w 0x219c26588c69dbf 0x3aec17082c49dc3 0x10b43404ee38616 0x3b9e24f848a9dcb) (w 0x183c21a8613196d 0x184430986ae9dd3 0x97438282809dd7 0xe743808de29ddb))) (q (q (w 0x191a6f1c005004a 0x63c69f46479dca 0x3bbe10988c29dcb 0x7ca778c06b19c9) (w 0x2b343db4ef38322 0x145427285f0959b 0x7c277ac42f0866 0x1bc1604ef78282)) (q (w 0x2fa160c65d0cb6 0x5346e640938126 0x13344e24ef98292 0x2b454544cd90fe) (w 0x3bee1f887b69517 0x3bf632e8de70d05 0x204a77fc00d1b99 0x2874003800b001a)))) (q (q (q (w 0x27ac69a89d89e03 0x11fc2bf4f03940a 0x279436989e89e0b 0x3c2615d8e189e0f) (w 0xc2a785c0f90361 0x13ec2c84f0d856a 0x3c3e03280b28b23 0x3c4633c86ef1945)) (q (w 0x2882789c5cf181d 0x288650e8a190da6 0x204c56886d31c0d 0x2884003800b001a) (w 0x2c006824a9443 0x20b278ac60f000e 0x341224f1786a2 0x28e43698a349e33))) (q (q (w 0x23642d189f69e37 0x235c2d189f49e3b 0x3c8636989749e3f 0x3aac4b14f2392e6) (w 0x6ac71583dc9d57 0x3c9613d8bb29c57 0x16602c80710375 0x32c2038c3f911cd)) (q (w 0xffc78b4cb18912 0xf62793c3e307be 0xc4a1ecc3fb06a2 0x1bbc3994f298156) (w 0x3cae2a48d348ddf 0x397c3778d330de1 0x2fee21d8bfa9a67 0x10421ecc19b07b1)))))))) (q (q (q (q (q (q (q (w 0xb9c3774f2d86a2 0xb9c32e4d339a66 0x191c7104f2f9dfa 0x3cc62738edc8c8f) (w 0x1792799c7ed1e55 0x6ac6724aa99552 0x3cde22188ea9e6b 0x3c5279cc349071d)) (q (w 0xf7279dce311c66 0x1bc6014f3d87fa 0x53c6ea4c0380d6 0x3444a4dd58a52) (w 0x22a400388a90016 0x310e62187349e7f 0x2052148c29114e5 0x2844006800b000e))) (q (q (w 0x3d061588d4094e7 0x3d0e0068007048d 0x3400580071225 0x1a445114f459392) (w 0x5d44654f478d2a 0x3d2e0f18a851e93 0x3d227a6c4d70871 0xaac1854f498312)) (q (w 0x47c4514f4f84d2 0x1c48f4f518262 0x21a7a9c00b001a 0x3d560ec81d300be) (w 0xc01382c5061d 0x6040c488b6858b 0x3d660bb88c09eaf 0xa6413f82c50505)))) (q (q (q (w 0x2264090896284ff 0x2c0074f5b9ea2 0x3d4e4fe8f529ebb 0x2c00680070fb1) (w 0x347034f5f941a 0x3d8609883909c0f 0x38fa7b1c1751921 0x940f84e3f856e)) (q (w 0x2b760928adc9ecb 0x3d9e1d382050831 0xf2c1e68057055d 0x12be25786829ed3) (w 0x33aa7b5c6971389 0x14743764f6d8ff6 0x3dbe22e86388ddb 0x25618c80951689))) (q (q (w 0x11a6ebc4ed1bad 0x27327b8c471018a 0xcea7b9c6970d22 0x2b46af4f75853e) (w 0x2a9e1158aa69eef 0x278a6a1cd430af9 0x27027bcc9e10d0a 0x3df64f08f7b8d1e)) (q (w 0x1f42414c8290cd5 0xed46924f7f8b4a 0x24a61f989289f03 0x383c7c1c191155d) (w 0x3e0e7c181f29f0b 0x7c252ac2bb14a9 0x3e1e0c98db99b72 0x3e262d485a50fa5))))) (q (q (q (q (w 0x278c7c5c6891381 0x3e3e24486629f1b 0x3dfa644c54d1911 0x1a5c4e04f7f8b52) (w 0xa1c1374945928a 0x3e4e056815a9f23 0x6c7b4824f04dd 0x1e8c79c83491bb2)) (q (w 0x6c1374f958f5a 0x3e660cb8aae9f2f 0x36d27cdc18f1615 0x7ca6dac9e51e0e) (w 0x1e1c1374f9d815a 0x2c7a7cfc01b0e8a 0xaf41874fa1856a 0x2d460538b509f47))) (q (q (w 0x277a7d2c6011699 0x1a344ef4fa78d2a 0x27827d5c9e11f53 0x6446104fad8d1a) (w 0x3ec637e8b4c9f5f 0x2d327d9c1850e79 0x34a27dacaf50dee 0x137c3594d298efe)) (q (w 0xcc419689169f6f 0x3eee34489e29f73 0x1b027dec4df0d69 0x1eac6ec44f389e6) (w 0x1e2c3c88f949f7f 0x19827cac0570e8e 0x39ca7e0c66f090a 0x3f0e2fc85f50b96)))) (q (q (q (w 0x23247e2cc9718ae 0x8240ff89d910f6 0x228c4ee81f9041a 0x23c6154fc7840a) (w 0x1bd457a4fc982e2 0x39400d8f949f97 0x3ce46ec83cd0796 0x10643dd87a30f5a)) (q (w 0x1bdc57a4f958692 0x9bc40e86389f9b 0xa1c22e801b103b 0x1c443898f391bb2) (w 0x1ef442387a51522 0xaac2fe8bb89f9f 0x21641e58db50e46 0x1a247e787af106e))) (q (q (w 0xbc45ca8b8f1382 0x27941a483ed0e3e 0x3ec45a68fcd0c2e 0x3dec4cc896313c2) (w 0x2ee66f280bc971f 0x8544518f9b1191 0x2bc43d8aaf0436 0x36d60fc80ad0162)) (q (w 0x3ce26f2c1391a6d 0x2e3c4bf4b1d963a 0x228c7c288c8971f 0x7cc07c821b042a) (w 0x36d66da81f903ea 0x3dee34786931f29 0xbc448a89af1382 0xf3c0458d769f0b)))))) (q (q (q (q (q (w 0x22c1884d7783c6 0x3f367bf82529f2b 0xc4415582691635 0x168c4eb4b1b861e) (w 0x3f46056887a9f9f 0x1cf27e9c0971381 0x11643e44fd5825a 0x13c28880e1002e)) (q (w 0x17942f38725092e 0x6ec0dc81e303c2 0x1db43bc8ab910ae 0x16b41e687b50f5a) (w 0x2df2070c3f102ea 0xcc424bc9e30d0e 0x101c48b45118d6e 0x1eb46bb4fd7880a))) (q (q (w 0x18fc7234d778ee2 0x3f6e3368f7c9fb3 0x346a7eecb8f13d2 0x19e47efc7371a32) (w 0x277c33a8fa09fc3 0x278c342868713c2 0x277a7d0c9dd1fc2 0x2784771868d04ea)) (q (w 0x27747ef8fe38cda 0x27843468b7c9fbf 0x245c37287330cda 0x3f5c7f2c6b7065a) (w 0x2d327f3cf8d0a22 0x3e347f186af0c7e 0x1ccc7ee84969fd3 0x3f5c7d089170dca)))) (q (q (q (w 0x27a435b8fe71fd2 0x3f4c43d4497971e 0x28a7e9c8ed0666 0x278c19e86890172) (w 0x28e17882e31fa6 0x1d5c0518fe51f19 0x49c09680530e82 0x1eb463181e3079e)) (q (w 0x144420d87bb0ee2 0xfac4b18915135e 0x23b446481751332 0x125c5c789e9062a) (w 0x35dc3dd40a392fe 0x35de68c8af68eaf 0x10627e9c02717a1 0x5d41f58fcb0eae))) (q (q (w 0x28c4cc897f1192 0x3f5a051c8ed092e 0x1d5e4f484978a22 0xb9c3728511122d) (w 0x125c288c7370e6a 0x3f2e7f48fd6892f 0x1b947f48fa1122d 0x391c7d64fa18e6a)) (q (w 0xa744ef868713c6 0x10c06d4fdd84ea 0x3f9e2ce8d509fcb 0x1d12285c50b0dbd) (w 0xa247cf46df8f0e 0x1c445478f390c3a 0x24544ed89e715ea 0xfa44b189e50692))))) (q (q (q (q (w 0x3de27cfc99907ce 0x2e527bcc32d18fa 0x341c48b4fe98d0e 0x1a3c4f189e10662) (w 0x3de64e08f790d12 0x3f8c7c64feb93d2 0x3f8e39a87311fae 0x3f5c39586430d5d)) (q (w 0x3f847ef89168e57 0x1cae37489dd0e56 0x278c4f0866d1d19 0x3dec344868f15ea) (w 0x24544d789c1169a 0x26645c789e905e2 0x3dee4bf89e512c6 0x1b447cf872b1f19))) (q (q (w 0x1efc3d18a590e6a 0x2e3c4f482f10f76 0x1d4a7cfc3e512fe 0x1c4440d884504ce) (w 0x2bd420e86a30642 0x266448a89db13ce 0x277c37b86870d0a 0x27a47ed89e30d0e)) (q (w 0x258c4f28349171e 0x179a3a9c6d112fe 0x1d4c39b4fdf8b32 0x2e3c4f48f9f0e6a) (w 0x26647bd83e707ca 0x28c5c78feb12fe 0xc8440d82668ea7 0x3dee4f186850d0e)))) (q (q (q (w 0x1eb43dd8fb50831 0x258c4f28349079a 0x266446483eb02ea 0x28c476875312fe) (w 0x3d3e7a783ca8ea7 0x25fc1a480a313c9 0x205c7b140a392c6 0x12443e4481782ea)) (q (w 0x4b402a8f9f8a0e 0x15ec2f285e7024e 0x2ae45298a851956 0xf343da87790ffe) (w 0x275c22a89d90312 0x26bc2e38d1b0ba2 0x23b448a89dd13b6 0x5d45c14fed8b2a))) (q (q (w 0x4b4027873c9707 0x5d463181e3024e 0x1de40dd82d10e8a 0xe841e687b50eda) (w 0x26bc20d8419074a 0x26644b1891513b6 0x23245c181750b2a 0x13e47689631fda)) (q (w 0x49c09680531f3d 0x32ac2bd85e50bce 0x2ae40f081e307a2 0x1f0c3b887ad0ff2) (w 0x32aa5c1c1890f76 0x14c02a83d11592 0x78c093812d0e7a 0x154a7cfc18903c2))))))) (q (q (q (q (q (q (w 0x201c2bd85e509d6 0x3e7c3b98771164a 0x94c3e786f513ca 0x2bd41d483a50e8a) (w 0x258c48a89db135e 0x26640c4845502b2 0x8bc26e8fe48aa7 0xc8c192887b13c6)) (q (w 0x78c7cf808b0e8a 0x62448a89db135e 0x11fc2684325862a 0xc843f282af0646) (w 0x1f4c3c0879104a6 0x16c28384910fa2 0x32ac2bd85e50bce 0x1ebc592880707a2))) (q (q (w 0x107419287730ee2 0x27640c48b830aa6 0x346c2e889d708aa 0xfac1f388c90b8e) (w 0x276c4d7804f07d2 0xbc44b1891513ba 0x13e2ca88ed1332 0x17941f485070fad)) (q (w 0x1074248857b0716 0x1d344038f67075e 0x1dc45c1879f164a 0x294c61d87730eea) (w 0x275c22a89d90312 0x26bc2e38d1b0ba2 0x165448a89dd13b6 0xfac40b405b874e)))) (q (q (q (w 0x228c7ad805b1192 0x25fc0518753009e 0x26645c789e912c6 0x3f2c7d0404f91da) (w 0x1a247ed89e280b7 0x3f1c02740a38e6e 0x1442027c99911da 0x258c1a489e50eae)) (q (w 0xc865c789e912fe 0xc965c7805b13d1 0x25fc4b1834913ca 0x3fac02d43218642) (w 0x74a02dcb8f13d2 0x3f745578fd7021a 0xc3c18580b1015e 0xf341e581710556))) (q (q (w 0x3dec35e438b8446 0x106c7f186d10e56 0x1ec43d688390f76 0x3e1457a83a10716) (w 0x3fac4f4891513b6 0x2e3c4cc804f0642 0x258c02d89e512fe 0x7cc09c8ab08643)) (q (w 0x3e144f2438b83e2 0x2e3c4f484970923 0x258c19088a3074e 0x124224bc97f1332) (w 0x228c1d38497064a 0x26644b1897f0642 0x252c2b285f48643 0x37947078f82864b))))) (q (q (q (q (w 0x2abc13d8b4c8923 0x2c6c08c81ed0322 0x2c7224bcde50622 0x27645458fc90232) (w 0x125c45183a7043e 0x3de402d89e50692 0x36d443d80ad18e6 0x258c4bf832103f2)) (q (w 0x26640278b8f13d2 0x2bc0c78aae80b7 0x88c70784910716 0x27a405189c08643) (w 0x16e02d83e5171e 0x762051c6d11799 0x17dc73980cf0a3e 0x3ed47c240cf8bea))) (q (q (w 0x17dc2b38e728717 0xfac1c544918bea 0x258c4cc805b1192 0x37621c5c97f13ca) (w 0x13461a484979e9e 0x1cd21c5cfb10715 0x12444ec45078dc2 0x84410c887b1146)) (q (w 0x27741c581f91b6a 0x16c464804f1332 0x2a9c6ef81b280b7 0x2a2c26d81f301f2) (w 0x277456a85bb045a 0x2b402d8b8f13d2 0xea45cc438b809e 0x1f143a8841917d6)))) (q (q (q (w 0x30ac10c85e71022 0x12fc56a8af713b2 0x16544ee86b31a32 0x3a144e045119192) (w 0x10643e18ab90aa7 0x3fa22b2c99915ea 0x1bdc7d446e18e16 0x1cae3208a9d13c2)) (q (w 0x12fc395855313c5 0x2ae42f285e71d5e 0x165418a841d0f86 0x276410f89dd1a36) (w 0x154e19088a30ba2 0x1a344088fbf16f9 0x9fc38e472b8bca 0x1cac75786410dee))) (q (q (w 0x19e44f08ee304d2 0x2d6468c87290cda 0x87c4ee8d1b0b2a 0xe9c2a985d113b2) (w 0x16c4b183211146 0x2e3c4f48999009e 0x2702027cf8d12fe 0x2b3c199887b0996)) (q (w 0x23244ec805b0b2a 0xc544cc897f009e 0x278c26489c084ff 0x16544ec8acf04fe) (w 0x25fc02788c900b6 0xa5213fc3151332 0x1d0c01b826d0c6a 0x1a3415740378efe)))))) (q (q (q (q (q (w 0x279c57a80370f1e 0xb2c37e86f513be 0x27941a0834700a2 0x2fac1e783cd0376) (w 0x1ef43df87ad0ed6 0x21ec10a8dcf0f76 0x9fc2dd838b1856 0x24544ed89af062a)) (q (w 0x2e3c4f482f112c6 0x23241f5805b0b2a 0xde4cc897f009e 0x1ad4162862717a1) (w 0x12fc33686791dc6 0x1f0c55c85e70a22 0x8642b2841913c6 0x2e3c4f4896313b2))) (q (q (w 0x23241f5805b0b2a 0xdc4cc897f009e 0x3ec44f2426d95ea 0x10643dd87ad17d6) (w 0xe2c615887b042a 0x258c57a826d0b76 0xfac02d8b8f13d2 0x26644bf804f1192)) (q (w 0x14443368fac84db 0x258c37089e3172a 0xfac02d8b8f13d2 0x9b4385803712fe) (w 0xde02788c91332 0x13e3dd87ad17d5 0x16e408875117d5 0x2512136c7af17d5)))) (q (q (q (w 0x12b421c4037806e 0xe3213fc6b316b2 0x3eca135c3ab04d6 0x49c7ea42958306) (w 0xc862a685e2858b 0x30521a3cc15157d 0xe2e2fb85f90b9e 0xeae3a2878d04cd)) (q (w 0x1b02288ca97082d 0x210413386bd0a16 0x1d143a5878d0a17 0x99c36b86bc8aa7) (w 0x142a2b2c81904a6 0x19b4359450b9036 0x1b8626f85f68c6b 0x3d6c476472b845a))) (q (q (w 0x9fe28d827e8ea7 0x17d23abc53b0be1 0xaac6c6478d95aa 0x2d323cfc311062a) (w 0x19823e7c0370e0a 0x13ba3ebc2db05ce 0x13be35986b50cf6 0x13bc33dc4d71d35)) (q (w 0xcdc19a891689df 0xf2c0758d048fcb 0x3dfc4114817879e 0xdf41bc87329083) (w 0x2c6e1b38cd69563 0x2fba58ec04302d5 0x137435a4b8389ba 0x2e0c68e4b8f8c7a))))) (q (q (q (q (w 0x19b433984e497a3 0x30ee32284389857 0x1242655cc150be9 0xee476a4491846a) (w 0x347603487d69a0b 0x363646b86d311b5 0x36d6518868f13a5 0x2a0e5418b551445)) (q (w 0x2742742c3a90831 0x269274dca2f0d1e 0x1a3c4d14f4f8d12 0xea445f4f79932e) (w 0x3e0e2768b9c9ef7 0x274a7c2c69713a9 0x166c4fb4f9f8d2e 0x25c67f4fa1947e))) (q (q (w 0x3eb6011816a9f53 0x1afa7d9c4cb13a5 0x25c4e94fb589da 0x1f6434688149f7f) (w 0x3f2e34b80329f93 0x21e23f0c2b90fc1 0x21be4378fd58d2e 0x3eca576caed1ec1)) (q (w 0x3f5e2f285e70a86 0x212e1ee884b07c5 0xcc7edc697118d 0x3f8e52581e29fbb) (w 0x3f9621084250a65 0xbd47f4c3110065 0xbd618a808b04d2 0xca7f5cce50065)))) (q (q (q (w 0xc8c20e4fed8616 0x29a27f8c3a51fdf 0xca7f9c8f90dfa 0x320464c4ff58d22) (w 0x166c3924c818262 0x3fe634a8a2a9fef 0x2cca7fdc3f9118d 0x37041f14ffd8dfa)) (q (w 0x17a27ffc2bb07be 0xaec7945001896a 0xbac1718e8c9e53 0x15042628c54a007) (w 0x1a144d25005887a 0x40267fa89a2a00f 0x3f5c2f285431119 0x1a3c34289ce9faf))) (q (q (w 0x23647708d26a017 0x28fc76f8d26a01b 0x3f5e7eb900d0b5a 0x2222806c477008d) (w 0x133e26788790992 0x272a807c4ed19d5 0xcc808c6970d2a 0x40567b98032a027)) (q (w 0x405e34b868b139d 0x405c01950198d66 0x2e9c6b68898a037 0x2e9c600889c9adb) (w 0x407634788ac9803 0x494449501f9142 0x2282810c5291eb6 0x1a3c40a50238d2e)))))))))) (q (q (q (q (q (w 0x3d0e0058f42a04b 0x268a813c8371f69 0x1a2c34889a50cda 0x23e433688f6a053) (w 0x33fa815c68b0d22 0x2864703502d95ce 0x22341d488709c0f 0x191632286b4a05f)) (q (w 0x3482646c6311919 0x1982690c06f0cae 0x1a5c48950318912 0x40d619b8fd8a067) (w 0x1a5480b8f451396 0x23fa81bc6971ee6 0x1940d84ea19d42 0x23540bb89f2a073))) (q (q (w 0x1acc26b85d8a077 0x16ac2d387d2a07b 0x1a5c4be45a78e92 0x2fac5b28dd68b57) (w 0x40fe25f8ccc96cb 0xda62a183a906d1 0x41064e18181118d 0x410e30686090e1d)) (q (w 0x41164eb813112c9 0x411e20e8adb1ec1 0x7527ccc19b1f31 0x140d8504980fe) (w 0x347ae41b18006 0xddc4164f5d800e 0x41262039048a097 0x1704826c11103a1)))) (q (q (q (w 0x43c20281d2a09f 0xab61568a30a0a3 0x20b2829cd891f11 0x18fc35a505587fe) (w 0x4de3b08136a0af 0x1d860cd8197123d 0x416610c822110cd 0xc8282dc13b0f71)) (q (w 0x150c38a4321898a 0x148c0b3505d8752 0x2a40f6505f8a36 0xfec2c141ed827e) (w 0x15a40e8506187fe 0x41961fd8916a0c7 0x274a7bdcf7b11b1 0x3c02833c9610752))) (q (q (w 0x35aa834c6290752 0xe843a5506b8a86 0x1c006880ea0db 0x64463d506f8016) (w 0x1c006880498f7 0x86446350718016 0xd2427686c0a0e7 0x1abc1758e20a0eb)) (q (w 0x28cc2cd89f0a0ef 0x102c17481d0a0f3 0x62c0c68746a0f7 0x63634a893e8317) (w 0x79a49fc6951341 0x4a283ec83d0ef6 0x16643ed8c4d0882 0x13b42bd857f0b2e))))) (q (q (w 0x110610088c28253 0xa8c3edc2db1e85 0x42062448254a0ff 0x420e457821f1349) (w 0x81e10682071139 0x4216106821f1125 0x2642838ca1520e1 0x220c7ae50878a9e)) (q (w 0x422607a81149ebb 0x2362843d0871135 0x16b44ea508b8b5a 0x166c76f508d918e) (w 0x28fa847c5e90bca 0x84c46a508ba116 0x1091915e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(23,14564114486),(25,1425454),(27,117660227911766),(39,11843327642267988451354),(44,703177750375228977241928114187),(45,13023919262985399754778),(48,6494024117452704669832),(56,711637464695160861),(71,1013397337870123150),(73,673463562802440916150167601159),(74,19647110815760756311769105),(76,86871082655759),(81,1139543212648267893),(103,564568668108900894724743995537),(104,1715924790516842528),(112,20771215915279992755492794126762762269),(137,65289853400927223210492040),(148,2121229753846818468416880760213483324064971360622711226374),(155,118477903405421912725274630),(173,1013412731167154318),(197,122407096840672632358789126),(198,11677786176),(215,837756402579759239),(216,981871590655615111),(229,121508719665298),(238,916177787583101432530488442964),(246,5903674260600472608903),(259,83569393541151),(290,91819019944070),(291,94018043199622),(292,98416089710726),(293,124804368777350),(297,14905419600110310195234),(298,92918531571846),(299,95117554827398),(300,99515601338502),(307,194620672491619),(309,11437526291494759424041),(310,15385102504420222361626),(311,10847144907794660253702),(318,819750800968704134),(319,8892357585753643548848),(320,1035923583082487942),(321,1035927981128999046),(328,16617053857906804222971016431100248073),(329,37783211944482009621430304),(330,117570471193471488694116358),(342,9150639005139001606187),(343,10994736874783114616842),(352,8707921672960638042284),(353,1053937981860438154),(354,117570471175457090184601610),(378,3288653839),(398,534854176828936409132123234440),(400,12987052816778924777545),(402,9187564041576979857568),(419,75264524628598617919791264),(422,11289668611578937106450),(423,11289920813158069854226),(428,1094477526070542490),(430,1089973376620331187),(431,1089971177462849682),(432,1089973376486105234),(435,1085496717980950733),(436,299610809352780439751368302624),(437,114859759342597481028821024),(439,126034796609696959604080660),(452,8670960626972128403595),(453,9187505493131415257245),(469,262474119626695491017844785186),(471,11806208973589042167833),(475,693282995252667918627511648273),(481,136351858475160),(482,11806208971939372072977),(492,6899906541816393212043),(506,931039717331005828323848421448),(518,138551150198940),(519,9335151509361906786461),(522,29319845722928921511723030),(532,1058449279075868826),(533,14794739153262386675778),(544,702614872478982175),(547,118209714446390),(561,128452205653182433972502536),(564,132506990485703),(577,12175328513094859710474),(584,1026944424863801489),(587,52178486817342868605389232924977979442),(594,111611974123661),(599,1135039063398908045),(614,1008885488952279121),(615,131951059804241),(616,6369444191570174390306302847287351),(628,1103515515208163498),(631,75264524628591469214933137),(633,7505328435577908255056601729613842),(634,846853145309220565352855535686),(641,133055739748507),(642,29319845722916825340444701),(643,1139547611231649980),(645,8276139231400080858977336694308914),(648,19647258443769736931442730),(666,284753715345052498618726211606),(667,29319845736440270149992480),(671,122408203798455938494070850),(681,4125806661722910743014263376384913609589063714),(683,8707921659765894537359),(688,1121521666105114777),(690,549957784193497929607120731413282958934050),(692,125359158403281),(693,9335174022963675136160),(697,9150634522432981614804),(705,810742502202261534),(712,8117553797862142460051),(719,13651153631026661310546),(723,16617317571321613030285861654378921990),(725,12482723887),(729,2028478672963555933725056765018140),(730,1089975025887764626),(735,1139531116543705242),(752,73146911988722182323912850),(759,6899902026121131114550),(767,16242262243),(769,1859799),(770,3579064710499651502097),(786,1058470171877130378),(788,819754099772031030),(790,127008626122806),(793,2454431560583041301546289728946210),(794,1139543212648169648),(796,13282160193960348811304),(802,1085481872895901865),(803,5111781311226231937892171847663784),(804,1117024664621293736),(808,69293514628534381390676508779802746962),(821,13429734148749316948012),(829,1085492868750647441),(830,1135039063399416012),(831,1080994218401956012),(832,1135037413930401964),(833,1135039063399170220),(844,14905473672996545216558),(860,93696068076206599713513494),(866,136355885244596),(874,13872496542212319518776),(878,297140974714950986839901093940),(879,10884029392041627942946),(880,1085491220019675281),(886,1135043461982863577),(887,9335169527061367193780),(888,1117027414004367540),(889,134706416558269),(907,819708462119526425),(908,1049465718582927530),(917,1085491220019667089),(918,76171182131347188388020378),(926,14351864145614343323654),(927,990912325216264334),(928,14499438098204019736582),(929,14647012050793696149510),(930,14315123789751604543522),(931,14942159955973048975366),(932,15089733908562725388294),(933,15089887040847405711394),(934,3449143),(935,1932097572630560800),(936,3547451),(937,7896026205551489368087),(939,123709823778905),(940,1582191371073917348503010435743750),(941,3481873),(942,8929066404872709161106),(943,3219733),(944,8264983604474263158880),(946,3449113),(947,3547417),(948,560806112327559904653583697038207839625245),(949,3416349),(950,3514653),(951,3547421),(952,3383583),(956,3514655),(957,3547423),(958,14499591230488700059682),(959,14647165183078376472610),(960,14499591248083033849922),(961,14462751815227515977774),(962,990912324880752787),(963,3186983),(966,9335079445721628868768),(969,3350827),(970,3383599),(971,2271877479334687806636249575604240),(973,282280554095039643588122443794),(975,3549845106308138876554520247402522),(976,3252579),(977,3383607),(979,1292586425543950368),(981,3547447),(982,3383611),(983,3416379),(987,14020088512500852293692),(988,711649014735487006),(994,3547457),(995,1139543212648243401),(996,2028448957264014187361744988487686),(997,1855518784363036704),(998,3285347),(999,14362820694),(1000,14942313105852063088706),(1001,15052993570294320398402),(1002,16308944950),(1003,129206173704365),(1004,1035908187906162790),(1005,1026919682966642856),(1006,2711851),(1007,3383631),(1008,846779546028187787),(1009,3481935),(1010,8892294512816187121750),(1011,3187027),(1014,3383639),(1016,284755528881373903497283764246),(1017,3514711),(1019,1089951383434608754),(1020,3383643),(1021,2842911),(1023,3514715),(1025,1058449279075721355),(1026,1080944184179867760),(1030,37782916796570231252451357),(1031,702641815480746012),(1033,1116972981198831736),(1034,1053922586415644778),(1035,52174511276858908223245567086349860904),(1038,277330306866150141094611181574),(1040,11585118278274758623261),(1044,14905473674646081077292),(1046,1026919683100868776),(1047,11806208973589243494429),(1048,12618009843415447429145),(1049,1085489020191482032),(1050,1445753894462185570),(1051,3416435),(1052,3449203),(1055,819708464468508697),(1056,109110167356652005697847362),(1057,7896026202252887867535),(1060,309521584070535900715809177632),(1061,9298001285247925452954),(1062,8929215044004330766538),(1065,8633918497494601515146),(1066,4464634531228745654297),(1068,3416445),(1069,103367400792108542938767439),(1073,3383667),(1078,626472622171585122908373622984),(1079,11678122000),(1098,684627416971264024),(1117,9298244509318241714379),(1118,8892357587952868188320),(1135,9335151511563212128465),(1136,5050916748228279694518374927663136),(1152,8929282601297611768013),(1153,76171219020334487710736585),(1155,450658537199416747288189943862),(1157,837749804301860922),(1159,80273610948672),(1161,80273610948686),(1163,963869287847886934),(1165,981864992377716826),(1167,1008886590141939808),(1168,125903880405126),(1170,8296213655892576140887563882840074),(1172,123617277192009961460531234),(1174,37782916774058281436413978),(1176,792356585258758941641344991264),(1178,1026942225773822109),(1180,1135006073687965820),(1182,11806208974138462429213),(1183,15435563055),(1186,14362722390),(1188,9298240006267967611082),(1189,8892357587952868163744),(1190,2150183021712667094620374800023562),(1191,819684821075894287),(1192,72846451646456524242059469),(1193,11806479192865622130720),(1195,9335137998014946812064),(1196,9335169527061703000269),(1296,76171477310752275358351477),(1312,16643981425),(1313,16644964472),(1314,1884273),(1315,990912328638898323),(1316,16108011694),(1317,2629919),(1318,1445673074652561430),(1319,1292568831210160160),(1320,9150666047626010296409),(1321,10551947470165694996502),(1322,9335110967618539217053),(1323,1292568830941724704),(1324,3449209),(1325,3088705),(1326,36574286156377732283760672),(1327,1026940026482163865),(1328,26599578134303431016497166),(1329,819723855752290358),(1330,36574286124865180886564896),(1331,12986944725439260139551),(1332,126454441320478),(1333,29319845686869884500393998),(1334,3088695),(1335,13872496542762008059929),(1336,2892091),(1337,1053941280395296874),(1338,36574286084320138245832736),(1339,1026940026280878283),(1340,1058448728514674830),(1341,8855419025868775497821),(1342,86441553801713007995387935),(1343,8855139778499468304443),(1344,8670739917045080899614),(1345,16108044518),(1346,10551947470165694996494),(1347,123155906691105),(1348,1094477525801844870),(1349,1013406134097330321),(1350,968374535870169230),(1351,11437526296992653131814),(1352,11806479192865622130736),(1353,1085496714558021771),(1354,2629947),(1355,1445688469694595114),(1356,309514328670813196232205615135),(1357,995363693812990016),(1358,1139543212648366288),(1359,8412728728488691105946),(1360,1139543212648317130),(1361,76473487400253688167137481),(1362,19647258394216945615552526),(1363,1013424278857834649),(1364,309521584070576447957808676896),(1365,1013428124329910414),(1366,968361891486449817),(1367,963850593868234838),(1368,139104060121269),(1369,8302003194510626160776),(1370,76168193357941247314985006),(1371,55011991514685236757053486),(1372,3514721),(1373,2892097),(1374,1445708812874547232),(1375,1085491219751575712),(1376,309517654212968340240143351840),(1377,309521584070549411513952895005),(1378,1393953122411287568156757261497446545846714400),(1379,8117414157133615882380),(1380,2842939),(1381,2580767),(1382,12802603403636021887036),(1383,29319845686888028321480733),(1384,1134987379708313724),(1385,6862904954082770862138),(1386,1139536065151606984),(1387,29319845722916825407553568),(1388,8634067138824306376842),(1389,2629943),(1390,26296534901072137126412313),(1391,2810167),(1392,1292563883072208918),(1393,16980418780),(1394,3449175),(1395,2810143),(1396,26599578080272879938953242),(1397,3088727),(1398,10588822942266880737311),(1399,7896026205551691227270),(1400,819735405792378934),(1401,792729753295634571),(1402,1117010367546572857),(1403,1139536064883155144),(1404,9150593984536427307062),(1405,2892119),(1406,1117015865104793657),(1407,14315123807345938333762),(1408,16980418748),(1409,16107421726),(1410,1621353595046060072),(1411,1966144),(1412,788217906391629963),(1413,720663361889706131),(1414,842261101920067731),(1415,986391133402873998),(1416,842260551895662682),(1417,1058448728581857446),(1418,788217356300238987),(1419,842269348257251467),(1420,1062978718233223343),(1421,5132066196709925290091024949665992),(1422,65289410679054060817121425),(1423,1094504467595583658),(1424,986376289995899027),(1425,9335137994166656278737),(1426,3416411),(1427,2842967),(1428,34760011924706101771681818),(1429,12765664863547799822362),(1430,68010231755555856700014646),(1431,11806479192865622065184),(1432,131957100101662),(1433,15436333086),(1434,15704768542),(1435,1134992872366907451),(1436,8486340029205837258813),(1437,8929061886975671803965),(1438,8892380109248801398926),(1439,9298212941231439749181),(1440,524335),(1441,1425472),(1442,19647110820264355939139598),(1443,121508115734677),(1444,15435685952),(1445,1884224),(1446,15436791894),(1447,8265123215508995563547),(1448,842269899086766219),(1449,74962293209726508034556072),(1450,16108044391),(1451,8486340030308973068315),(1452,132505715417264),(1453,73148646153823890047664332),(1454,128657894260832),(1455,1135030266030686301),(1456,129206173802669),(1457,1135039063399211180),(1458,287236849089221411937397956634),(1459,1139539913509396685),(1460,716158662750707862),(1461,968361341596418201),(1462,136351858475181),(1463,1053962723422060682),(1464,1715907196183052320),(1465,37783211921949166198521888),(1466,309520072027714081350872203293),(1467,3039543),(1468,720663362091008147),(1469,65289669010057027776749704),(1470,7651246166),(1471,102816753819802),(1472,37783396497499936803749944),(1473,1085497268072161425),(1474,1085492869623087313),(1475,2028404384168011861222355525255174),(1476,1693481561117065272),(1477,9298275992726473170974),(1478,1697920838911410258),(1479,1085494517279621265),(1480,8080390061846948790336),(1481,977373487780929670),(1482,8053899350),(1483,1117021357562339383),(1484,8053997654),(1485,828762947891413043),(1486,13651153631026661179442),(1487,8265127720761850642528),(1488,8633913992245169733770),(1489,1441255788969918496),(1490,8486322025257252348046),(1491,1116976274834137143),(1492,1445688469694529562),(1493,1139539913106481325),(1494,990912328639144095),(1495,8053768270),(1496,1116976275706552375),(1497,16242229475),(1498,3121467),(1499,129207784136843),(1500,203543699298603833271004418297796624095009789440016390),(1501,8892393616199057277072),(1502,129207784038539),(1503,11806461178466844147744),(1504,42885047607325),(1505,1139543212648317098),(1506,96216797241383),(1507,139102986313901),(1508,1058448728581857422),(1509,849303339624973870246088081440),(1510,1139544862318485724),(1511,711635265403674654),(1512,626470506366937860168507170961),(1513,13651108582383788974135),(1514,2040035),(1515,1859767),(1516,1053962720066658451),(1517,1117027414004408500),(1518,309519768837001462063827255318),(1519,990912328639144083),(1520,139104060407989),(1521,1139531663749259406),(1522,842269349196808334),(1523,96218677321870),(1524,1080987620124303517),(1525,11585073225236054728730),(1526,1103514963975757970),(1527,1085497268072218825),(1528,1085463729074946190),(1529,1135026963334570077),(1530,2028463815567242959403672777801746),(1531,1693488158186602552),(1532,1135040155125456974),(1533,1040455769877454919),(1534,65591900464948588764602508),(1535,1396207697464320022),(1536,136349642858551),(1537,1094495120404078731),(1538,8412728729038447386839),(1539,702630265642000443),(1540,1026942225639637192),(1541,1080963428250878096),(1542,74962293209726508034818248),(1543,1026944424662982860),(1544,851282596235452572),(1545,1013430876397363357),(1546,1121521666642092236),(1547,1026944424931451080),(1548,13872496542762007986201),(1549,113643639274792352479641625),(1550,1693488158186733624),(1551,1058442130840871051),(1552,720663361889640587),(1553,123709555318944),(1554,9150598488137598763160),(1555,123709823721632),(1556,139104060383445),(1557,9335119983615363580048),(1558,1013397337668722827),(1559,1139539913039519898),(1560,1013412731167121555),(1561,1139544861244612796),(1562,986375739837407374),(1563,120410617782426),(1564,10551929440923711389721),(1565,8892380107599735521449),(1566,309504657042854804172140847118),(1567,2028466290842674116885172300431366),(1568,1292566082363932698),(1569,139104597278893),(1570,1053963273782313164),(1571,16926990841650492131688462),(1572,11806479192865420607517),(1573,36574286084320138514333728),(1574,262466865186225991416331452422),(1575,37783175050993312446734415),(1576,986391685037965471),(1577,1121528813870252208),(1578,29319698144468883111936022),(1579,1026944424662892697),(1580,132505110650929),(1581,113647919311233919278841905),(1582,710650428004830577800832614425),(1583,134702725243050),(1584,544757696257681158551681302668),(1585,10551803340134145040406),(1586,515043509127709532471063355532),(1587,12765709902292852490266),(1588,29319845736440270149648410),(1589,900821639964467334),(1590,262474119589653374185372729350),(1591,1139544860908806325),(1592,716156463458951310),(1593,986376289995956366),(1594,8929070911221921120426),(1595,1139540462862180509),(1596,5866758253904959512718),(1597,5866771764703841624203),(1598,1139539913106366621),(1599,76473450479742294387597524),(1600,26296202859679909463449626),(1601,16926990841650492131721238),(1602,1085496718383251629),(1603,309514329630174497402702397472),(1604,12987052816778052313120),(1605,1035925232752582790),(1606,132502963167313),(1607,5050916748228279694518374927654944),(1608,10551785325185745502233),(1609,557137701925101506208675774598),(1610,37782510927659966457446429),(1611,123708816728209),(1612,10551929453568162258970),(1613,130307229155533),(1614,53199119357155448965939336),(1615,269902967976462551764787347462),(1616,1855536378965327952),(1617,1139544862318100653),(1618,1139547611231781084),(1619,1053937981860438159),(1620,1058469622188753101),(1621,9187505493132220924064),(1622,36574286156395326617550880),(1623,940939013525403965817992208413),(1624,1058466323049701515),(1625,11437373169657520209951),(1626,1139544312226996437),(1627,1062978719844090060),(1628,1697892797673570336),(1629,1139544312227045589),(1630,123709354016928),(1631,132506990280809),(1632,29319808829438021958082586),(1633,1585381974309797920),(1634,1121528814205984976),(1635,36574286084320138514137113),(1636,10551893412126692425745),(1637,36573843362462369216593952),(1638,596758433233301074223644999712),(1639,4612208486017445355549),(1640,1878069771875745852),(1641,1085497266528428177),(1642,1292583676697788442),(1643,76473745632148873740386504),(1644,846779544618852499),(1645,9298140864396686942298),(1646,284744042757759830836367278102),(1647,1139544860908806301),(1648,309521584070549411513952870417),(1649,1121523865061097589),(1650,792729753094414482),(1651,626472622208501129055070486728),(1652,792729752825897095),(1653,12765709898993713274909),(1654,132506990542953),(1655,720663361621205127),(1656,100061330137142),(1657,931027628072796158036596424736),(1658,36574286124867380446691360),(1659,9335137998015014060236),(1660,8265136760399987286172),(1661,2271899778577775247328590166507564),(1662,12617969311018800898073),(1663,10551929453568162258958),(1664,10551893412126692392977),(1665,2271889873848535090615370251567138),(1666,65288746582760457151651976),(1667,1139543212648267957),(1668,9335169527061367455956),(1669,1062978719844114637),(1670,1094477525197996179),(1671,9335137998015148269772),(1672,29319698112935438443741216),(1673,71032878224384719387189382),(1674,11584825526706122367002),(1675,1117015867454570701),(1676,132506990485680),(1677,1139536064882999453),(1678,1058443230822129803),(1679,1282437145588709876344517400990511179273355296),(1680,15906463915),(1681,9335169527061367455961),(1682,11806353092076122865689),(1683,12987052816778589241376),(1684,2271899778577775211286597128749090),(1685,8892393618398818992328),(1686,990912328840200339),(1687,3039575),(1688,1040428282691272873),(1689,626472622208523650349258932401),(1690,12618090910408166268950),(1691,5903674262249538740366),(1692,12618090910408166268998),(1693,309521584070535900715876286496),(1694,284753715345052483775252078606),(1695,824246703410593939),(1696,103366643761299),(1697,27808651491857247890653210),(1698,16926990841650492131713038),(1699,1139544312226742453),(1700,1089988771796639923),(1701,37783211944479808718897181),(1702,37783211994024354570240032),(1703,824246703410585742),(1704,12765561280206010277917),(1705,116009685147786),(1706,12214738998),(1707,16107618358),(1708,131953609793590),(1709,6715340009785081954320),(1710,15704965174),(1711,1085463728873414798),(1712,12214255663),(1713,846779546028163211),(1714,6715331001493094449206),(1715,100067235717174),(1716,12215238710),(1717,4612122915974116933661),(1718,1116992773347090489),(1719,1058448728716075162),(1720,94018647244934),(1721,131953609588783),(1722,14020088505352482938909),(1723,76473450484243694521901232),(1724,126456051654710),(1725,15436529718),(1726,819684821210177553),(1727,819740897712545809),(1728,1058448728715903115),(1729,450658839430619424624453533712),(1730,128655074910262),(1731,4464548965583463874585),(1732,123615100291544634567647238),(1733,11806479223652350337056),(1734,9298248970029465772060),(1735,1026944424931295389),(1736,986403780672577695),(1737,851283146058317978),(1738,102816485294234),(1739,14429896758),(1740,450647957474929413375727951926),(1741,127005807804470),(1742,136901412118582),(1743,29319808829436374502596625),(1744,1139544860908757171),(1745,114852565094406981989965883),(1746,819708462119526417),(1747,14020088509751536091179),(1748,57128423418805974448898184),(1749,1085463728604979342),(1750,1085497266528559277),(1751,544755278406032920444406988938),(1752,10551947455322220896270),(1753,9335079442422691332250),(1754,16644915320),(1755,1103514961828012178),(1756,846779545021571226),(1757,9150670557827942441133),(1758,1008921229120831632),(1759,19647258443765338347929626),(1760,1135011021960085660),(1761,1135011021960126620),(1762,98416425255046),(1763,8633913992245169840270),(1764,986406526632845459),(1765,8929066404873044705419),(1766,788210208669253766),(1767,11806208973588706598929),(1768,1135039063399309484),(1769,968376734960574611),(1770,7932816107608877383704),(1771,111829918476942290041921591),(1772,11437499272096421175334),(1773,986404327542382734),(1774,599229175598864247485581377675),(1775,963870386017198219),(1776,1089992620221554834),(1777,57128607994349596349423751),(1778,5903674262249740066958),(1779,129207784546474),(1780,12483174458),(1781,569517102982069618609310728327),(1782,12617969311018801094687),(1783,1008923974476701785),(1784,1058469622188712090),(1785,842261101920100502),(1786,837756402579128347),(1787,8855274911783164182555),(1788,16107962464),(1789,12987070831177165439005),(1790,1085496717980573866),(1791,67707520536664406315245599),(1792,26296202859679909463449614),(1793,86865713946639),(1794,11031450212346624032774),(1795,1089970077414260850),(1796,837768498281513018),(1797,986391134678106271),(1798,788217906391597191),(1799,788217906391621767),(1800,986376289995923603),(1801,8412526042313250930856),(1802,299616249703458678613349761050),(1803,846779545692659851),(1804,846779546095444138),(1805,846779546095444141),(1806,98967590600768),(1807,788217355763310656),(1808,9298244509318241452204),(1809,842260551761551502),(1810,815247750492995727),(1811,8892118868581690892434),(1812,842260551895662656),(1813,986399381686542483),(1814,1035945567341568064),(1815,8670996655217579475082),(1816,102816753819818),(1817,101716571013289),(1818,87421443252359),(1819,76473487157030168680571050),(1820,65289410570967669760229511),(1821,6862977020473640075402),(1822,9335169526511208620205),(1823,1139539913509134509),(1824,1139539913509036205),(1825,1013397337601654926),(1826,8892375604000980631728),(1827,1139543212648366256),(1828,968361891486474387),(1829,788217355763310608),(1830,788217356300238983),(1831,968370137823658119),(1832,8634062633022300250250),(1833,37782510941183411468107802),(1834,986391685037899935),(1835,52594139911488624389079174),(1836,9150233644883486842959),(1837,8966104026349072146571),(1838,1139547611231781052),(1839,9335151511563211866284),(1840,8670987648018593210506),(1841,1058470170803527855),(1842,71031291772860937777823879),(1843,9002857885867424759829),(1844,9298172442926029996188),(1845,623994626140594960057253593254),(1846,792729753027223687),(1847,463043982848657011876903919646),(1848,6457072074813548388382),(1849,1026944424327389329),(1850,96768768532615),(1851,9335115476167445512380),(1852,824250551633797150),(1853,1085496717980590253),(1854,990912328102027403),(1855,1058466873409249419),(1856,1008923428546740368),(1857,1085497268139139241),(1858,11806461178467179749408),(1859,70729023428980979902275750),(1860,8892141388778314014750),(1861,65289410570967669760229521),(1862,1121528814205984944),(1863,10603585566),(1864,36574286156395326550442016),(1865,7490215850328657715346),(1866,127004196913182),(1867,8892357587952868196564),(1868,1139544862318485692),(1869,16242262130),(1870,990912328639144093),(1871,1117024664621359272),(1872,9298140884736309698590),(1873,1139541013624504350),(1874,8892398125847945208020),(1875,16617053857904990317674203731435069449),(1876,9150422813659485626426),(1877,9150548930945954291766),(1878,716156463526002742),(1879,1117015867252736089),(1880,1080994218401956011),(1881,131955691233424),(1882,986380138286637190),(1883,8302021236950171861131),(1884,8929233021562488823895),(1885,96768768655499),(1886,941344690761965702),(1887,8892357587951592669337),(1888,128104850071694),(1889,56524034363536646295732371),(1890,842269899086880907),(1891,846779546430816403),(1892,6899834472126720589958),(1893,6936818041062713122950),(1894,1103511113872875695),(1895,8412728727934975844506),(1896,129206643695786),(1897,8412728725739174199456),(1898,65288783476248604570755208),(1899,6936804533559882047509),(1900,9335156008563756302517),(1901,15235178663),(1902,120410617364573),(1903,1134986279256858705),(1904,702640713217220636),(1905,8744810635517526139046),(1906,824246703410618515),(1907,119860794843274),(1908,15772459226),(1909,16175112368),(1910,824258249289425030),(1911,702614872478982169),(1912,792729752087707787),(1913,720663362090942603),(1914,8855450584058294853776),(1915,824246703410593945),(1916,6752296548333794738314),(1917,114852565094406981989916701),(1918,9298240006267967209642),(1919,564555066033151200969620537478),(1920,1116991675178483832),(1921,846824135148410040490903928854),(1922,12765628834200420999194),(1923,9298249001915302977622),(1924,1058449279075877039),(1925,8043492070650799120522),(1926,1058442681200779430),(1927,711653962940539014),(1928,76473708765689468830515373),(1929,8412728729038313152669),(1930,124806650757288),(1931,8412557571359201657000),(1932,68915413320611904489603206),(1933,9298249016208954138736),(1934,9150566931049000927325),(1935,8929206002164486258781),(1936,9150404784419448447030),(1937,9150675031733708955702),(1938,1089995916138832007),(1939,68915671624569631903293594),(1940,8670811983992216232071),(1941,103367622207080622914215958),(1942,76169300347255247863120028),(1943,9298240006267967250602),(1944,120406858768467),(1945,124826055505240290765250582),(1946,8080516174183870578843),(1947,711625371812421662),(1948,11437499272096421175318),(1949,8375664084311025746090),(1950,1139513522210095258),(1951,810742502202212376),(1952,846779546028318867),(1953,1026919682631098536),(1954,98967590600782),(1955,15705358383),(1956,981870484633411611),(1957,86446239585456102966550542),(1958,8892357580805304287377),(1959,16106774592),(1960,963853886832238615),(1961,1008905284121591904),(1962,544755279439118145865691332752),(1963,711654509138894875),(1964,6862891406993494630427),(1965,963870386016215063),(1966,810742502202146832),(1967,1035926881885814886),(1968,11437373169657520111647),(1969,10551803352778528759833),(1970,720663361889624199),(1971,11806208974138932191257),(1972,777516413555760094553181634604),(1973,15033172015),(1974,10588994098295986184221),(1975,13282160193960348950568),(1976,941344690694856838),(1977,1916975),(1978,1080965627274182828),(1979,1085463728873529489),(1980,1916992),(1981,9150404801458388541468),(1982,15705227350),(1983,122408351372412926619615298),(1984,11806461196059701379097),(1985,111830250545370408986271794),(1986,16912449583),(1987,846779545021571229),(1988,123315045737123898500644930),(1989,14362222678),(1990,16107880534),(1991,1058470171944239243),(1992,10847144909444330348550),(1993,8301877102517555536017),(1994,96768768655375),(1995,10847144907794660253719),(1996,7896048723000072126550),(1997,720663362091032723),(1998,788217906391629969),(1999,16643981359),(2000,9298276025712023183453),(2001,1058442681200525451),(2002,1094503917302759510),(2003,126458199195695),(2004,86441406191729420733243409),(2005,128658297241686),(2006,65288783413194361027068039),(2007,720663362090967179),(2008,16309207126),(2009,1116958684795772945),(2010,13651113095329869389874),(2011,1085497267669303441),(2012,8892294512816187367510),(2013,131955757334607),(2014,1085495068646047889),(2015,1116958680366063631),(2016,1085496717511073962),(2017,8412728726285708402833),(2018,8412728695499181465745),(2019,963817603619627039),(2020,1053968766440915078),(2021,1425487),(2022,20771215915288153484462606280588328994),(2023,8043744255183340355613),(2024,7895994680903249608720),(2025,1049465169229701263),(2026,9664061456),(2027,871585959133831136440144814112),(2028,9335137998015349260457),(2029,10469367836),(2030,11678220316),(2031,12986944727088527679520),(2032,76473450448192904250106013),(2033,1445673074652561422),(2034,188022327369750),(2035,12765583798204147130397),(2036,96768164479022),(2037,792727003308638254),(2038,96768433111086),(2039,11806208971938969419793),(2040,11806208971389213605905),(2041,133606770196510),(2042,1425515),(2043,14020088509750865256508),(2044,138553901154351),(2045,702630266581557309),(2046,16308748318),(2047,76170997447705630625464474),(2048,12986944725439192760335),(2049,1121528813870096557),(2050,3579060206902842753046),(2051,16107003968),(2052,15704899648),(2053,1966187),(2054,1049431081818857606),(2055,104576695600647841765384221),(2056,1884207),(2057,1884334),(2058,1917102),(2059,1966127),(2060,129756332163119),(2061,1966254),(2062,128653061644312),(2063,15704719384),(2064,6715326495140123959319),(2065,10200932376),(2066,1053922586415644751),(2067,15385107038258567241778),(2068,139104126238767),(2069,1139541008456212510),(2070,12654858277971051143182),(2071,9150404794861318774800),(2072,1062978719373934731),(2073,80273610948655),(2074,9335137998015349203089),(2075,1139509673315147823),(2076,8043492070650799079567),(2077,8855419025868774957083),(2078,4888645089886595612862132163674257),(2079,596758430023418982762189094944),(2080,981870485908709403),(2081,206716307021912),(2082,8043744286519219970071),(2083,215421213946507966182341214239),(2084,76472675437228434505547921),(2085,1103507265045233832),(2086,66498779112442267255906444),(2087,66196547657538609962229900),(2088,76472675473257231524511897),(2089,170157800778040553344717702170278820536326),(2090,68915745429565823547408541),(2091,1085494517749383337),(2092,702640713217089569),(2093,55314186107630342338822174),(2094,113643491624268673533354039),(2095,8154420235271450837128),(2096,6973711525362110013470),(2097,564566249851307184059699069068),(2098,64684505060910222651138134),(2099,1116992768381034553),(2100,74960116241692341310070841),(2101,37783396411919996394274845),(2102,1012665177679264895597375979554),(2103,8412526040113757782044),(2104,1080962878159519856),(2105,702614873418768417),(2106,111829881506892948957519927),(2107,9298244509318241558704),(2108,9298212975316300472413),(2109,5111711970866114490478215791067284),(2110,1670852505929695246),(2111,1049464069583937707),(2112,8670956114573656211590),(2113,1080947480969617441),(2114,711652310518341665),(2115,9150422813660022513722),(2116,954862089062776981),(2117,9298275991627162722397),(2118,1134992874514653262),(2119,106394769933672195751084064),(2120,8855139800492855271457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522334,get4 s2522334 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522334 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a44f38f070e49 0xb0633682c0a127 0x248c4da8ac5144d 0x3522562c9ef1456) (w 0x171c74e83dd0b7e 0x6244fc45bf833e 0x132c4454d499326 0xafc331509593a2)) (q (w 0x2c0038f18a12f 0x426631f8e209e33 0x232a84dc1771301 0x41ba84ecc6314a6) (w 0x2524426506f919e 0x278a4a4c433090a 0x7ca84fc8af0a8a 0x428e05290a1834e))) (q (q (w 0x122852c1a31a7d 0x429e06a80d908e2 0x12ba7b8c0211ee1 0x50c6ea42ed85da) (w 0x37561c39020895f 0x3792481c4311205 0x8947d74de58446 0x254621a89509f5f)) (q (w 0x2d4a6f1c0271bc5 0x9847884b539dd6 0x3bd62898ef49e23 0x33ea761c1a11d85) (w 0x182c6944cfb8c16 0x3f161178fc49a53 0x38204ac2090129 0x98c27740e18402)))) (q (q (q (w 0x13be20185be8403 0x3afa2dfc2631fc1 0x3bac13f44318862 0x80619a820084ff) (w 0x16fa64ac2191929 0xd9c4a445bf880e 0x3a062178e809293 0x3afe0a68149048d)) (q (w 0x140428a843315b1 0x34e44d7451596de 0xf8a56cc4211376 0xb847a14fe18492) (w 0x33060c08cc085c3 0x176421684a71819 0x99439b87330a42 0x1cd44ac8ed8a043))) (q (q (w 0xf2a854c26515ee 0x20dc32850ab859a 0x3cdc47a4651964a 0x1bc475985f09e6f) (w 0x42b62dd8c3317b6 0x247a857c7051491 0x32f42ba50b19f5e 0x309427290b38bf2)) (q (w 0x42de754897ea16b 0x42e64c085a31181 0x3bb61b98eed0739 0x29de2fb8a771099) (w 0x17d485dc5671295 0x17e45fe8c64a17b 0x23440c089ee97fb 0x43062dd85f6a17f))))) (q (q (q (q (w 0x922861c2711625 0x150c4c150c586ae 0x1a4c4e7497f92fe 0x22aa863ca45144a) (w 0x28aa864c9df0a92 0x23da865ca330d1a 0x1a345134e799cf2 0x191c5a950cd945e)) (q (w 0x27fc34989c48c8f 0x434634989d4a19f 0x1c9c39185ad1b19 0x25c3498884a1a7) (w 0x17e475e816ea1ab 0x28242a189e89d7b 0x262c3468988a1af 0x234434688d2a1b3))) (q (q (w 0x27bc34689f0a1b7 0x437e2cd89eea1bb 0x1622042c4ab0109 0x5d41e650e189fa) (w 0x3bea872c3f121c7 0x1a3c4e54efb8b46 0x43468688a2aa1cf 0x3d4a743ce870615)) (q (w 0x43a648b8f010a86 0x28dc4f185431405 0x25fe4bf8990a1d7 0x3aea876ceb503e5) (w 0x339472d50ef84e2 0x3e8a601cc03061e 0x91c77e4e5b814e 0xb7e16f90a6a1e3)))) (q (q (q (w 0x429e103908511cd 0xe72879c21d10e9 0x3b0e1ab81491d86 0x387e70f82211c95) (w 0x226a87ac21f1129 0x34fa87bc979043e 0x387c0fa50f9844a 0x2c3287dc1f90282)) (q (w 0x2b463850fd8452 0x166c0688ff698e3 0x3fde2ce87f081a3 0x91a87fc0ad0475) (w 0x44061ef83dd06ae 0x203a82dc14120b5 0x1052881c1a10326 0x164c2c784e70b2a))) (q (q (w 0x4416879889c882b 0x441e0fc8ef71842 0x4426086822f02c9 0x22543dc905b03e1) (w 0x504109889ca0b7 0x7e40c881f51186 0x1104473510b80ca 0x443638387ce8883)) (q (w 0x504448510f8a86 0xaf47c751118322 0x445611781cea227 0x445e15d835707c5) (w 0x202c3e28a5919e5 0x1a846654cf39022 0x1a8667985e90d4a 0x110410c820d116d)))))) (q (q (q (q (q (w 0x265c10688ea8883 0x332e2e3858c8d4b 0x33ce4d0820d11e9 0x440282dc21f20b5) (w 0x2e4c0b251198806 0x8343dc4b9382d2 0x43ec87a511b921e 0x10c06b50f5921e)) (q (w 0x2a360578a8ca1f7 0x204a88ec5c711b1 0x268a88fc1a1034a 0x167486d51218d1a) (w 0x44961118ef6a247 0xf8a893cf470065 0x2c5c0578313072a 0x2742894d1270572))) (q (q (w 0xe640fb512b8886 0x44a415f8bbd07c6 0x251a894c7011766 0x44a459949478d2a) (w 0xf7c6fe8f2ca253 0x3cb615f8bc307c6 0x3eaa890d1211341 0x436c2ce81771c2a)) (q (w 0x1c045d98f2d219a 0x273434689ca9c2b 0x1fe469c8579096e 0x13b42f288070fda) (w 0x432c20187e09e5b 0x3eac2a18f2d0b36 0x44b63809127219a 0x2c8098331061d)))) (q (q (q (w 0x2ef46fe83d90c26 0x385489682bf0cba 0x1c045d99129218e 0x27bc34989c287b3) (w 0x27321ecc3d91bfb 0x288a70ac68d0d26 0x357a70ace1521ce 0x1c1c1ec50e7814e)) (q (w 0x2dfe5bf8eec87b3 0x347c88c859d11a1 0x277c5138543158a 0x1a5c3488923136a) (w 0xf6401987070d2a 0x191e18186469ddb 0x3f8688b82bb1fc1 0x34e435d861f1445))) (q (q (w 0x20243f688630ca2 0x1b4c27685e5100e 0x3eac86590cd0b36 0x19462a18faa8c3f) (w 0x2374000461f8c3e 0x4d41cf87631d86 0x44041f28f810832 0x5dc0bd801d1f92)) (q (w 0x31a456c8d3902fe 0x1fc427687c50fda 0x433486d8811100e 0x448c1c385e51f56) (w 0x3bb41ec8fe12242 0xf647f0861f2232 0x3bb47f086511dda 0x76380870707b2))))) (q (q (q (q (w 0x4d600e894713dd 0xf6409a8fe121b9 0x44ac513401d803a 0x3fba09acd350a62) (w 0x624094417b8766 0x1a4c4be89d11222 0x2b146cf88848253 0x2ccc09781291312)) (q (w 0x410c09a8119162a 0x202c3f687f914b2 0x1f3c2a1908f100e 0x439c383864b009a) (w 0x404c70a82bd1786 0x4a600e90c71766 0x25f209ac86d0871 0x43ba1ecc9890d26))) (q (q (w 0x1a4c45047638662 0x4a6380812890db 0xb045e182dd1e21 0x2b161f680d0928f) (w 0x367e5158ad98da6 0x242c3fb8ad915a1 0x186c387490b921e 0x1fb452c8d3915b3)) (q (w 0x166c2f288071016 0x26244c789930da6 0x2b144cb4ec38a86 0x2b1634989d517f2) (w 0x743e78ec30a86 0x3bb46cf89a09ddb 0x743e78ec30a86 0x367e34989d0803b)))) (q (q (q (w 0x7600e8eed944e 0x19b432d89590915 0x410e250848a9fdf 0x19b47f7c65b1fde) (w 0x431c0948e15003a 0x2b14515401d9766 0x76383801c8253 0x72562c693132d)) (q (w 0x9c4185401d8e02 0x19c46dd508f8662 0x7600e8dfca1df 0x44665e182dd0581) (w 0x448e03780091bb9 0x37726b1cd632201 0x445c7f091298912 0x4484383818d2257))) (q (q (w 0xc4a0c6c9a1003a 0x1a403783e3072e 0x191a037c0091bba 0xe7c158839d04e2) (w 0xd5c07e8d3b07c6 0x6342c68fc9219a 0x746b183e5218e 0xa4c36990cc8c8f)) (q (w 0x358c1f286470b2a 0x74893806f2196 0x440489183de8c8f 0x448e00491289bbb) (w 0x1aba894c6950fb1 0xe74140829d1916 0x16342c780fd0cae 0x34ec149839f0b2a))))))) (q (q (q (q (q (q (w 0xa061ab83e30da6 0x44a41408695144d 0xf948918ff90066 0x191c89580331bba) (w 0x6360c6801d218e 0x632140c68d1ebd 0x1c1c7d5418d8e0e 0xa760c682938a86)) (q (w 0xcc38385431f4d 0xaec7c7418d831a 0x2ecc14e818d1fc2 0x1cbc6bb418d803a) (w 0x163c4ac848c853b 0xcc43b1829d0c8f 0xa723b1c99f1c3a 0x2b5c18a8c8b9dd6))) (q (q (w 0x191c6bbc3e50b2a 0x1c1c895876300de 0x404c71e8d6307fa 0x1944863801d031a) (w 0x7480987072256 0x19942ca8d4c80df 0x21ca0c6c65b0b1e 0x2b6429646478996)) (q (w 0x1eec3df87ed14b2 0x21e411781688ca3 0x2cbc18a831f16b2 0x11547c4874b0ca2) (w 0x13ec07b87cf0872 0x228448984ff01fa 0x26b484689c91222 0x19462738693138e)))) (q (q (q (w 0x208c1338b8d07e9 0x10e422a8f7f1032 0x282c50687d909f6 0x1a6c2738651136a) (w 0xf641f68aa90da6 0xec41d983b51dba 0xfb45548d3b073e 0x1b4c0c6848907b2)) (q (w 0x2ecc77683670c96 0x1bc8688b4b1c2a 0x1bc88790c7003a 0x19461bb8da0831b) (w 0x431c01989471e8d 0x1d8e0c6806f1766 0x38545e68d070d89 0x74863818d0b1a))) (q (q (w 0x3f2407b8b6e8d8b 0x6e40ba8e79162a 0xe6c7098385020e 0x1ca47718271072e) (w 0xe7c7758af71a32 0xfac2828419062a 0x448486c90db1aee 0x20443b787c50b8e)) (q (w 0x2eea07bc5950bca 0x3afc0fb8305015a 0x231c1f583ce820f 0xf3a0dcc9971bea) (w 0x1a4c4d08b3916ae 0xaac1ec81070372 0x3dc3368bc32226 0x170c2f288110ea2))))) (q (q (q (q (w 0x150c36285950b8e 0x1d8c71e87070f9e 0x177c5d9806f031a 0x265a00ec01d218e) (w 0x1c0400e406f9c5a 0x1c1c30f90dc803b 0x41e485891a81ef 0x6360d581ad1f91)) (q (w 0x6e64d585ad1185 0x432c8908d6b21b5 0x3d1c0198ce5062a 0x9c6004806b033a) (w 0x436c3698b371a95 0x433486590d92242 0x6341388fc90332 0x7407b818d221e))) (q (q (w 0x6362768e5281ef 0x246c3fb8ad1155e 0x289c68f89de84e3 0x1a5c49189b513de) (w 0x434c4fc43858d2a 0x11ec33283e50afa 0xaec331865d1a82 0x1fe442c83850066)) (q (w 0x2fcc2f288071012 0x192c0b88271032e 0x36c2138cbb3176e 0xaec18787710116) (w 0x23b401983150ed2 0x23240d086951586 0x279448a89af13b6 0x2abc7cc899913be)))) (q (q (q (w 0x435c2a1854d13ae 0x2edc2ef870704e2 0x9c600e8bb301ee 0x16b41c2c5431551) (w 0x2b444878aaf07f2 0x6ac40787070fee 0x745db8271033e 0x3da138c0f71766)) (q (w 0xe5e00e8bb3176e 0x6364d3818d1355 0xf3c1d982c90f35 0x1f143a88419079a) (w 0x2aa430686db1022 0xfb42cd80d10bca 0x3b0c0c68129190e 0x37f43e780df02e2))) (q (q (w 0x9c41cb8107070e 0x9c48878707003a 0x1f64349891281a3 0x4a61f88aa8820f) (w 0x269c4d588c30372 0xfe46a5418d92f2 0xe6e34988c6872f 0xe5e1cb850591a2)) (q (w 0x3843a88d150f35 0x23ec4c788110766 0x35ac64a89bb125e 0x1b6c36983f91bf6) (w 0x43441cb860d1b1a 0x37c0d18199031a 0x2ecc5db8171020e 0x3dc13880d1221e)))))) (q (q (q (q (q (w 0x3eaa068c01d070e 0x436c2ce87071e5a 0x3f240cd90dd219a 0x2edc12340e1803a) (w 0x431c07080f79786 0x3860688bb3003a 0x1c1c63484ed1f55 0x437486690db0b3a)) (q (w 0xf5c81086ee831b 0x9c65d9866d1786 0x177c0708197031a 0x34400e8171218e) (w 0x65c13840e18526 0x177c0708bb301ee 0x386068801d218e 0x6ac0d680f71f91))) (q (q (w 0x3445d9801d01c2 0x2edc7f740e1a18e 0x2ecc00e8e150cda 0x102207bd0c701a2) (w 0x91c68387370332 0x2edc32d8dbb0b0a 0x38543368bc3128e 0x2ecc06880e101ee)) (q (w 0x76380801d218e 0x346110821f10c9 0x7e488381411842 0x2ccc1068b4a81c3) (w 0x38482d890e81ef 0x7e40ed8d3f03e2 0x63634a8cf281c3 0x9c600e803301c2)))) (q (q (q (w 0x7d410c821f2221 0xa4e0fc80652216 0x8642824397820e 0x741cb818f127e) (w 0xca138c2710066 0x63600e8271031a 0x33ca138c219101d 0xe5e00e80e1158a)) (q (w 0x3841cb820d1665 0x85c43a40e1803a 0x2b41cbd0591186 0x43d407c818f03ea) (w 0x38407b81f90526 0x267a00ec18d003a 0x3d32070c8f3041a 0x18482780d90086))) (q (q (w 0xccc8738079014e 0x28a434989d280c3 0xe72149c01d031b 0x814450461f86f2) (w 0x1d8e15c83e28d8b 0x1ab23b4c1a31a59 0xf8a485c6110c26 0x13fc5ef43998732)) (q (w 0x303c2548d22922b 0x2dc4391491b8aba 0x1d4e6ea87529587 0x3ce2562d069133d) (w 0xec3e44ad994da 0x2dc610a88648077 0x32a25c6c14f19dd 0x2b8c6738c0f09fa))))) (q (q (q (q (w 0x15244504bf38aaa 0x84410d88669843 0x2dc65b8889098d3 0x321e444821b115d) (w 0x2dca654c25721e1 0x32a2677c3f90da6 0xb940444ca98496 0x3a68ac0d701b6)) (q (w 0x4247534d2d8436 0x26326a5c15f02c2 0x17d26a6c97d0d12 0x6944024d638456) (w 0xd041b74d778342 0x69461641098212 0xdbe34290708683 0x23025b8cc6916e1))) (q (q (w 0x262a6c6c89b0422 0x25726d0c97d0d1e 0x401c4d14dd59802 0x38b681289129bbb) (w 0x394e80586891459 0x39e6519868f13a9 0x2754753c6891471 0x8240ff88669d87)) (q (w 0x231c34788d290cf 0x3b8e3478a109dbb 0x223a796c1890af5 0x1fec7964f4d812e) (w 0x1a944e247fb94a6 0x280410689a28d4b 0x3e3e106899a9e5b 0x27327ccc68f1e59)))) (q (q (q (w 0x88443c49cda016 0x221a7d3c9c5132e 0x394c4e64fab8442 0x3e3e7c788ee939b) (w 0x2802796cf2d11ed 0x7fc4654fc98d1e 0x7ec4734fef91de 0x22420fdc8c3113a)) (q (w 0x87c4564ff9840a 0x89c55f50079346 0x47c52650139b1e 0x10bc2eb4f679ece) (w 0x3eac5005021885a 0x229c10d887e9f57 0x1a3c4e140d181a2 0x3e3c4f5502593e2))) (q (q (w 0x132c3d38cc8a0b7 0x1f5c2538832a0e3 0x1a244e144a18942 0x7fc7fc483393e6) (w 0x432e3448a369ff3 0x434e26d82350bf1 0x265c475820910f1 0x401e8038a00a1b7)) (q (w 0x23c286ec0a501ad 0x11044ce88cd03fe 0x3f267e489c4a1e3 0x2e3a570cae103c1) (w 0x4f40b350f58666 0x19b468c5107821a 0x33e62168cf8a217 0x1022887c3b10e89)))))))) (q (q (q (q (q (q (q (w 0x85443e511184ba 0x448e053911aa243 0x441606891051339 0x265a894c55b15a9) (w 0x29fc4d25073a0e6 0x27243448a1494ff 0x44b66b6841ca257 0x22da897c4c92105)) (q (w 0x7ec7fc88930422 0x3fe67fd89d483f7 0x3fee46d81ff1355 0x44c64638ceb11d5) (w 0x33a284cc25b2131 0x91c6724ce984f6 0x29ca899c19b032e 0xcdc70451358d1e))) (q (q (w 0x65c1255137866a 0x89c7c351398336 0x44f615c8246a277 0x106418a83e51c31) (w 0x45061048cc8a27f 0x450e26d822d0bf1 0x21a28a2c7650f7d 0x10728a3c8b7042a)) (q (w 0x41cc4e2513fa27e 0x235410c8a02a0e7 0x1e863d08826a293 0x209e503820d11f9) (w 0x452e4b3820d11c5 0x2c043368e771819 0x7c487f81f6a29b 0x265c5a288eaa1ff)))) (q (q (q (w 0x219e4339146a29f 0x451e0fc85f909be 0x20825fccbf913a5 0x29aa5dacefb176a) (w 0x179a258c4b90962 0x1dec40381e3096a 0x12c42be88010ff2 0x29ae18780328963)) (q (w 0x1d4e7ad875311c5 0x14ca7adc60f1709 0x3804475515195ce 0x26228a9c9c112c2) (w 0xa0a8aac8d107e2 0x2b246a85157804e 0xc2c7e9830ea2b3 0x270c27691309fa7))) (q (q (w 0x3d62898c9c113aa 0x7427acc1e114a6 0x292c4a9515b80f2 0x3f8c6e7515d950a) (w 0x9fc2fc4fe382ea 0x3f7e2608fdea2bf 0x78a8b0cd1b03b1 0x67c793516382ea)) (q (w 0x4596199888a9e4f 0x3b628480ed0f91 0x28ea3e4c6791b59 0x38c0f048e191c2) (w 0x1fda071c11b02be 0x38d408dc1f1031e 0x1a5c4e84c7b98f6 0x88463d888a9b5b))))) (q (q (q (q (w 0x87c458821911ae 0x31ee0fc820d11f6 0x174c68d867b21f5 0x4fc7d787f6a1f7) (w 0x235c4458c7b0272 0x86411088fb1162 0x1fda63dc20d043e 0x269a8b3c13f0272)) (q (w 0x2bc5f84c7b98f6 0x17d45a38166a2d3 0x36060d28d80968f 0x15b410a90d31115) (w 0x28642e88ad511ae 0x45ae4d38c7b140a 0x28d48b6c68913a1 0x235c6c7843122df))) (q (q (w 0x28140fc8a19042a 0x45c644589a718f6 0xea44b987051819 0x28ec62b84ad0862) (w 0x137c0fc85f90ade 0x31ec502916d146a 0x45ce8b889a71432 0x1efc52c8ced0e29)) (q (w 0x45cc3598315082e 0x315c1fc8a3b095a 0x17e446b853b0ade 0x45b451a84df1f8a) (w 0x28648b58a3d22e2 0x269c63d8a0503f2 0x28be3308a2e99db 0x7628b5c3a912e5)))) (q (q (q (w 0xbb634182ed05d6 0x45ba341c0091de1 0x17d450c8c5709a6 0x31ec5028ced03f2) (w 0x31ec50281f90bee 0x36b44aa4ced99da 0x3e473a87f69de3 0x28140fc8a8b1f3a)) (q (w 0x222c10288fb18f6 0xc5467688b10436 0x9fc8095171934e 0xc6c51a84df0e56) (w 0x286418a917112aa 0x31ec502820511f6 0x84446b821b1116 0xc6e4d38ced1162))) (q (q (w 0x33e2e88405019d 0x28f41f68ba91521 0xcbc1558e07019e 0x39d41d383131c76) (w 0x5c43fb89730056 0x3e7407c8ef9131e 0xcc0568a8b1f26 0x7e450c831b1b5a)) (q (w 0x86c445821111ae 0x33b4458820511f6 0x33e63d8a05134e 0xc6e2fa91431b1d) (w 0x11d4067807921b9 0x235c18d8d8f0bd6 0x23ec10d888b0422 0x269c67688b1040a)))))) (q (q (q (q (q (w 0x28640fc8c7b140a 0x1e40c881d08bd7 0x39cc28f80cf12ab 0x235c18d85eb0bee) (w 0x86c10888fb1116 0x269c67688b1040a 0x28640fc8c7b140a 0x14e43818452819f)) (q (w 0x17ae62b85fa88a7 0x17ee2a48c5d1871 0x1dc44038a67134d 0x89c6f94ba983c2) (w 0x31ee69a899a98bb 0x2dba676c2031139 0xc4a6d6c1ab01fa 0xe5478b830b1a3a))) (q (q (w 0x2bac60c43958572 0x2692575cf2b0da6 0x2f9c0054d1d8666 0x15e26f9c2b917ca) (w 0x1cb277cc7ef164a 0x243a396c65d0ce2 0x79a7c9c14f0296 0x5d464050dda2a2)) (q (w 0x30ec63f51718692 0x45d6276857ea2e7 0xca697cd2f0a65 0x1c77f51778662) (w 0xb7439d4eff8016 0x38c463a473b8cf2 0x45ee1a4898ca2f3 0x25721dec3bd0e39)))) (q (q (q (w 0xf3a8bec89d024a 0x375216bc2d7059a 0x16ec5ad4d6d9ada 0x45fe2e689589bab) (w 0x46061168e730bed 0x460e2e882330be9 0x1e328c2c3490725 0xca8c3c22d2286)) (q (w 0x45c0b3518994f2 0x174411385f4a317 0x1e3655f878ca31b 0x2b528c7c3311dfd) (w 0x1ca62f8872917de 0x16ec56a85ed1545 0x2c6e3368b1aa323 0x80263bc67918ed))) (q (q (w 0x80633c840f0dce 0x1b9e21c8af70ed1 0xdfc12c84fb0a4d 0x260c41788cc8a4f) (w 0x3d644c04769933a 0x3a0c38e4f59a13a 0x19b473b4e838c86 0x196c24f8cb6a13b)) (q (w 0x404473d8942893f 0xcb470d51939c2a 0x2ac4320871c9c37 0x3a0c8218f451636) (w 0x19b432d89c9179a 0x190c1988e469637 0xaf458d86e91e8a 0x250c5ea91931786))))) (q (q (q (q (w 0x250e37b8e152022 0x44fa58dc2051ecd 0x1b48214e838576 0x464e83389969ecf) (w 0xaba67ec54919f9 0x1892241c4830fba 0xaec80d47dd976e 0x465e0ff88c6a32b)) (q (w 0x3c92648c1771921 0x2eca792cf2906aa 0x11ec49651998c56 0x466432e86630cca) (w 0xf8c4f481710b46 0xc1c77f837307fa 0xaec1f289dd052e 0x3f44476492d85c6))) (q (q (w 0x3eea7e8c1ff042a 0x6841f183731f72 0x307c05889c1155e 0x1eec3b88db111da) (w 0xc4c0458fd10836 0xc5415d83e5125a 0x3a0c019492d9332 0x2fd28cdc3c51fa3)) (q (w 0x16bc2d8845d0696 0x34ec38886bd0d76 0x2794783892d2126 0x27a44f389af13b6) (w 0x1ef442c87bb10c6 0xf9420b87bf14b2 0x232410a8fa5062a 0xaec1ed83fb07fa)))) (q (q (q (w 0xccc43d89990bfa 0x321448b434b9f72 0x3ee41858d310c46 0x3e1c476492d8576) (w 0x36a4edc1f91f8e 0x1caa5fac0ab007a 0x276447684df22be 0x7e410f8205190b)) (q (w 0x43f45574f879332 0x23b27d2ce351f5e 0x26643e78fa51f8e 0x32127c3cf871146) (w 0x3e1c464821903fe 0x2aba642c99903f2 0x23b46188e350682 0x1f3c10c81ff13b2))) (q (q (w 0x276c4cc43419332 0x1f3c64287e507f6 0x8441a088a28fcb 0x3e344cc87e51192) (w 0x276411089988683 0x31823f2c34110f6 0x363c85e48ed9d66 0x27047dd89d98862)) (q (w 0x86c10a88a31192 0xd0443d87e51332 0x17921a0c9dd03f2 0xdf41e047e58b36) (w 0x940b3471b8e36 0x228e52b81e290f7 0x418a4edc3ff20c9 0x135c06e4a578186))))))) (q (q (q (q (q (q (w 0x4340e84c858102 0x3e1e01684789d67 0x462a08bc523022d 0xcea7c6c42f08da) (w 0x114219dc25d04c2 0xb9c78444518052 0x455c1854fa585d6 0x40c1af4fb9861e)) (q (w 0x3f1e2b690d29f77 0x2c62831c49115aa 0x1cca339c673090a 0x2f0a832c3fd18be) (w 0x18f472250938576 0x340a869cad50b92 0x11942284d03851e 0x9d482b83110c5e))) (q (q (w 0x424c7be44518c7e 0x455e01b8f8b13c6 0x2e028c5c6171729 0x1a9c70c83e515ea) (w 0x3e2c4f180370c62 0x2f7a8cec6650e16 0x122c6b781010b0a 0x9c5de8373155e)) (q (w 0x1aa45e48b131c32 0xaec32e8de70cc6 0x2edc0cf8e60955f 0xf941fc84291192) (w 0x10743de88590e46 0xd0418a899915ea 0xaec32e86650e16 0x2abc35a519f806e)))) (q (q (q (w 0x467c6988917233a 0xdc73d82bb0cba 0x27a47be8f8b13c6 0x276611889d8922f) (w 0x455c8c58f07122d 0x20d41a54917969a 0xc544cc8af5083a 0x3e2c4f189630682)) (q (w 0x3f3a1a5c0370bfa 0x23246b78b731e6a 0x276c1b9899915ea 0x3c1c1a58e1907ca) (w 0x9744f2834113d2 0x2ecc49686f713ce 0x17fc15d8f8b13c6 0x41921a5c037122e))) (q (q (w 0x24b415d834b0cda 0xdc48b85ff1766 0x297201bcf8b13c6 0x1acc35683150c62) (w 0xde01b89448697 0x2ca3e6c7cd0f39 0xc3c3418ce50342 0xde7d88036906b)) (q (w 0x259c57c85ad1551 0x25cc4bb89751193 0xfec7094917917e 0x13b4782492d87fe) (w 0x25cc4b2896112de 0x3ce43868dd6928b 0x20043d581311bda 0x13b43fe883915ca))))) (q (q (q (q (w 0x14f42a087d28e1b 0x25741108ad68a7b 0x259c87a831510e2 0x16ec57b83e5053a) (w 0x19b45e687330b2a 0x25c44b6893b12de 0x1a2434986970d1e 0x366c4b6496392d6)) (q (w 0x35bc0158dc493b7 0x34d44b249e794f2 0x1eec4bb87ed0b76 0x22fc1f5882f1a76) (w 0x25d4113895d1ada 0xb3c68149e983f2 0x44b41d7871514bb 0x25a44ae8d6d1b0e))) (q (q (w 0x1f144ba8899120a 0x17944058a591022 0x14c44b0843d0d12 0x259c2f288070fda) (w 0x3aac01b81f913d2 0x1bdc38181f312e6 0x2abe30b85950dfa 0xae46e586fd1749)) (q (w 0x1f1418a841e95eb 0x1bf42ff862e883f 0x3c162a285e89b37 0x15142f48afb1a69) (w 0x1aac76086489e0f 0x3612355c6f70c5e 0x2f9c141862b0c4a 0x20ba5f3c9610626)))) (q (q (q (w 0x3b060fc822b1ada 0x25cc4ba8efb12ed 0x1bf437b8ec10f1a 0x1eec42b896d12e2) (w 0x1eb401786930d12 0x6045f382ab079e 0x25844b5895b07d6 0x2f9e4b2895d0012)) (q (w 0x7dc760c9e71b09 0x244b08be70bde 0x256c5578d7897cf 0x7dc5b7811913ce) (w 0x68c39f8c351bb6 0x1cfe4b0800917ce 0xc4c3158bb71b09 0x35ec3818c9300d6))) (q (q (w 0x1cfe39f8af112c2 0x2abe0018ec112c1 0x306c4f48d0712ed 0x25d47558d6d0fb6) (w 0x1bf437b833112e6 0x1a4c344896d12e2 0x8ac44c896112d6 0x373c3df8a59006e)) (q (w 0xc54557895b1742 0x39d44ae88710626 0x8b408c814f0056 0x1cfc00181f303ee) (w 0x256c1f58dbe93d3 0x3612557c171117e 0x8445578ba194f2 0x22644f4896112ba)))))) (q (q (q (q (q (w 0xaac73a8315027e 0x22fc39f802b0626 0x341c2048736955f 0x2f8c34489710cda) (w 0x1e7c1894be38b76 0x2f9e13d8d788f3f 0x36145f189770f3e 0xc4b0895b0366)) (q (w 0x27a40b8873f000a 0x25740fa81f9117e 0x2f9c4b0479f955e 0x258439f879f1742) (w 0x13b4667473f917e 0x1c0c4b98f23006e 0x25b459686fd0dee 0x355434985f50bf2))) (q (q (w 0x7ac45f8961005e 0x6840d1896512b6 0x1cfc05880af15e2 0x27a63698cce8f3f) (w 0x17dc6138c2b1a45 0x25146a885950bea 0x25164b2897309da 0x25cc4a28b271e55)) (q (w 0x25160c0857712ea 0x251427689e912ed 0x1a4c4b686fd12e6 0x25c24a2c97512c2) (w 0x305c0178d55157e 0x25ac4a28965153e 0x36124a2c1f10232 0x25844a2895b1ade)))) (q (q (q (w 0x22646e280ad117e 0x7c40a580371d5a 0x2c40578af10f3e 0x25164b08d9d0e7e) (w 0x25c44b791911799 0x1b444bb8d550d1e 0x3aac6b68c4b1a76 0x1bf437b897312ea)) (q (w 0x7e44b0896b1af2 0x111c4ae83eb0456 0x107c41e444792c2 0x3b6c3608d6d1626) (w 0x13b473085fd17aa 0xc2a20fc33f0aee 0x370c3968aaf9db6 0x25942c685bb0822))) (q (q (w 0xf941a98103083e 0x357415d84291ade 0xdc4ae822b03f2 0x2514223895b1b2e) (w 0x2c4578879f117e 0x35e220fc73f015e 0x107c4b944478dfa 0x404c6ac441f8faa)) (q (w 0x107c4b0896b005e 0x17dc25581d08e7f 0x111c4b9479f9b5e 0x3c439f879e8fab) (w 0x3e740f880b115e2 0x107c11381f31612 0x3cac22189da8e7f 0x17d2221c4ed0a66))))) (q (q (q (q (w 0x2c942bd8595005e 0x25cc27684430fde 0x4640a78037088e 0x383c4b281f51132) (w 0x5c46b281950162 0x107c11389610e7e 0x35b40688e82883f 0x25c415d8f7712ba)) (q (w 0x1a3c34486f712de 0x107c4b0869312da 0x10748028a5c888f 0x87c7c08715075e) (w 0x1bdc4ba895d1ada 0x111c4b6868912b6 0x20fc48289690d26 0x1fd43e2841f12ce))) (q (q (w 0x226422187ed108a 0x132c6ad43af92c2 0x2bec0fc85e91fee 0xf9469244439a6a) (w 0x1b442bc85950e6a 0x1b5460c8977187e 0x22646b6811d1836 0x25d4276890512d2)) (q (w 0x12dc29b411d92ba 0x47411188bf0b3a 0x25b421e84450dee 0x1fe452c885b1a72) (w 0x201c40587c50fda 0x110c27681f91022 0x17942658d82823b 0x4760fc811d0bd2)))) (q (q (q (w 0x474221c62d1af1 0x47620f896712c2 0x110e20f844312c1 0x71c3798963122d) (w 0xf942da81030b1a 0x107c0d484291ade 0x2584347896f03f2 0x25d453187b6888f)) (q (w 0xc54567895c8a6f 0x332c6d988bf2216 0x16342ca853712ee 0x17a4404885912d6) (w 0x19b42ab910a8b6b 0x14dc4bb8c2f0dce 0x21644b585950b02 0x259c2da85e91012))) (q (q (w 0xbc40588ab7083e 0x18b63368d088aaf 0x3c8c29b884107e9 0x13ec2ab862d12ee) (w 0x10f40fb80b1156e 0x139c297852d0232 0xbc44af89690b6a 0x296440488590fda)) (q (w 0x1a3c4b789751016 0x111c4ad868912e2 0x201c349896d0dee 0x259c26581f90bd2) (w 0x25942218961083e 0x14de35b8529023a 0xc4418a8dcf12b9 0x68c45f8af104f6))))))))) (q (q (q (q (q (q (q (q (w 0x14dc0d381eb032a 0x25b437b844712b6 0x17a440887c50d26 0x107c4b389610996) (w 0x25940fc85290d6e 0x258a223c443023a 0xfac48b8c4b0da2 0x14de4ba88bf0d6e)) (q (w 0x372c4f38dad0a29 0x14da2abc1a9161e 0x367429bc95d1ada 0x2b4112855712b6) (w 0x110c22388710452 0x25840fc811d12ca 0x47629486b7083e 0x2bc473a83331ab1))) (q (q (w 0x3e7485181f501f2 0x14da223c961015a 0x1a4c4b686f70a52 0x307a29bc961083e) (w 0x383c55b8af121da 0x2ada379c2f11c22 0x7c42da80b101fa 0x1bcc29b819518e6)) (q (w 0x25b44b789710dee 0xbc4349868f0d12 0x47422388710996 0x14de20f896712c2) (w 0x38447078ab718e5 0x87410b8899117e 0x85e20f896705e2 0x383c55b90a115e1)))) (q (q (q (w 0x14dc41f88991c22 0xbc42238871042e 0x85e08e841f12ce 0x328210ecd6503e1) (w 0x3f9c59487f90966 0x5c46b288bf0b3a 0x3ab40f8444789da 0x258470784471612)) (q (w 0x2594221841f12ce 0x111a29bc11d042e 0x4640fa81f10162 0x25942218537075e) (w 0x107c4b38961042e 0x2f644b24217823a 0x4646e283af1ade 0x7cc58481f1156e))) (q (q (w 0x256c08e82f10bde 0xebc4b2441f842e 0x2c40fa85570232 0x47429486b7083e) (w 0x2c221d7c21712b6 0xebc70789070bde 0x33c408e821712b6 0x1f544b0411d92c2)) (q (w 0x458208ec11d042f 0x2e1a065c0430196 0xa3400982cf06da 0x58420e80e302be) (w 0x136460b401383ca 0xa363368b1881c7 0xdb66b687531689 0x106418f8323221d))))) (q (q (q (q (w 0x156c5f943af8836 0x1624749858c883f 0x111e10689a48887 0x106229bc705218d) (w 0x293420c40138026 0x16d63828a828aaf 0x266a2f7c68f1459 0x13b477c46f39fde)) (q (w 0x168c469473f9a72 0xea44bc47d59466 0x7fc46c483f9322 0x33c67f48419352) (w 0x263242dc97311f6 0x2672483c9f30312 0x12646944207840e 0x360415f85e0922f))) (q (q (w 0x21646d383ca8bc3 0x19e45a949458f5e 0x1134317496384b6 0x276e7b68c90889b) (w 0x34c24f3cacb21c9 0x2b7c79c4a4d8662 0x494531c53114bb 0x250a56fc549156f)) (q (w 0x12ec2984afb9a1e 0x2c6637b8a3a961f 0x4c42994b298752 0x1a1c5e18a34965b) (w 0x1a1e5138bb3219a 0x5aa5c3c0f919b1 0x8bc745403f807e 0x13865f484e09743)))) (q (q (q (w 0x2f6631a82a31539 0x309a5f1c3130065 0xea47564be7844e 0x174411885f697d3) (w 0xc3c14b8a7897e7 0x64c1ef42978576 0x2f5432e4c2b8806 0x30fe5d98e60986b)) (q (w 0x3512648c0ff2071 0x3022649c3a7040a 0x30260b2816908ea 0x339a650c0691dcd) (w 0x385a66cc5670ada 0xaec0194cf1857e 0x4c48a88cfe9a4b 0x9fe2b4827e9a8b))) (q (q (w 0xc2c6aac32d1059 0x81a6adc351211e 0x429c45388f1040a 0x325c1198caa840f) (w 0x31ec4cc4cab9b1e 0x31ee5e18e149333 0x427c5014d839766 0x367660f901a9b0b)) (q (w 0x27f26d3cea111e1 0x133450140e181c2 0xaec32e44cd899e 0x385e3f889f29b9f) (w 0x14ca745c1250a61 0x279c6314e938fda 0x1b1636288ea93cf 0x10644d48c191139)))))) (q (q (q (q (q (w 0x1dd43b88a590f76 0x3aae1eb8f349d43 0x391271bc2611c6d 0x303c74b4c3b9876) (w 0x3b6e0d687f69d83 0x19fa760c5bb1d81 0x3b6a33fceb11c6e 0x10047034eb18356)) (q (w 0x3be62a185e49db7 0x3c8e21784f71b65 0x29da321c6430d69 0x17d4860851d1236) (w 0x39cc27b8c448a3b 0x29de5c381f69237 0xb825c3c5431461 0x332c87842e18c26))) (q (q (w 0x239c0fe88749edb 0x28227bec8671186 0x25427c0c9ab041a 0x69488149518866) (w 0x170e2e189589f17 0x45a24acc18f21f1 0x8944aa42b38566 0x36b60048dac92ab)) (q (w 0x9fa7d2cfa51b9d 0x10dc791427f9dd6 0x242e4858c0c886f 0x2522606cb011ced) (w 0x82c838494996ce 0x4261f781088417 0x25321f7c25f22e5 0x7fc7f1494d847e)))) (q (q (q (w 0x340e3048d029cef 0x3e3256fc3ad15bd 0x15bc66c4f2388e2 0x19f633f867c99b3) (w 0x149a33fc14308a5 0x109407643818702 0xc6e112831a81db 0x1142293c1a51be5)) (q (w 0x10bc27044518662 0x178600485e089c3 0x43ea030c22f00c1 0x18543944df3845e) (w 0x352e1078d4a8e53 0x42200ec70b0039 0x2460141098746 0x107e2ae841e8747))) (q (q (w 0x1382293c0af0a4d 0x67403044e18866 0x1cb615d872c80c3 0xca527ca4f03c5) (w 0x4fc7264c038142 0x3ec60ca8b689f1b 0x33d25e5cbcb0a5d 0xff478a4fcf8a86)) (q (w 0x6b43b14fe38802 0x3fbe7e788f08ec7 0x2a3a5e7cbcf11c5 0xc547ca4adb95b6) (w 0x3b0627b8ec09f2b 0x31127fbc1811199 0x252c26985131a1e 0x23f2269d0c115c6))))) (q (q (q (q (w 0x426a7c1c8ef1f06 0x3d3447f50139e92 0x40e634488d49e9b 0x260a838c6971385) (w 0x2ef414b509ba1ee 0x4286328882ca13f 0x27fa84fd09f1cc1 0x3b9c3304cf399e6)) (q (w 0xad4549832d0d66 0x5ac45050cd8ce2 0x1acc83f86aca1db 0x41fe6f3866f093e) (w 0x264283dd07b03a5 0x25f287bc89b076a 0x43e647589c30312 0x31067a48c411e95))) (q (q (w 0x6d27a5c2b51f71 0x2405941b580ca 0x209c4d450fb800a 0x440e5e788fc904f) (w 0x28da41fc83f12b5 0x443e4b889a50752 0x329283fd07f19ed 0x254a283c50705d6)) (q (w 0xfb458d4ca58752 0x458652f9106a2af 0x4128b4c59b13a9 0xfe44c95173827a) (w 0x270a59bcb371182 0xcc46aa5169a2d2 0x163c6f085929aab 0xc1c31186b49bc3)))) (q (q (q (w 0x2b061f68ac0a317 0xf425c8c1a71721 0x13b41a4857f1592 0x1adc3828bb2a33b) (w 0xfb41a48a3ca33f 0x1aaa8d0c3cf07a2 0x28f232cc6590606 0x4c447a46ab9e3e)) (q (w 0x44bc2f14f1f92da 0x85443f512f8bca 0xe5e1cb88cd133a 0x190a8d1cb3712f1) (w 0x8a40b346438662 0x13147c451a5807a 0x25328d3c5e50bd2 0xf341e580570592))) (q (q (w 0x10e433b8736a353 0xcbc2c151ab9a36 0x100c0fd51ad8656 0xf742929088a35f) (w 0x65c737508983a6 0x7ec2e88cdf2112 0x46b40fc91af040e 0x46be7848b34a113)) (q (w 0x3d41e98e3302c9 0x35bc59a51b181f6 0x46d64799062a367 0x43c48dbc403235d) (w 0x422684491b5235a 0x46ba8d9c1972365 0x46c48d951b5a35a 0x10412d91b50822))))))) (q (q (q (q (q (q (w 0x42240fc91ad1cde 0x2a046988b329cdf 0x16ca844c3c705e2 0x422459a45b38932) (w 0x7ec1fd9061235a 0xe2c26d8caaa113 0x3ca413d8a689957 0xccc0cb87b911f2)) (q (w 0x2cd478484291006 0x2c0a534c1fb2112 0x43c42c182eb1f6e 0x462c7558e60a113) (w 0x2f246b784df0616 0x2cd45818b331502 0xdcc5a883c705e2 0x2d468d790f12112))) (q (q (w 0x39be534825d1cdd 0x39bc5a883331605 0x1ee47928f2e96a3 0x350419991ad07b6) (w 0xbc45408f091006 0x2d448308b35078e 0xac79448039cde 0x350471887b902ca)) (q (w 0x2cc41e382f11502 0x1f8447983330196 0x32e8db810f20c2 0x1ee4055803d1939) (w 0x32c8d685831e82 0x2d4483088030fc2 0x32e0fc8a691cde 0x303c73984df09c1)))) (q (q (q (w 0xd32270cc971da6 0x3ac32982670f9a 0x27a42bd85790d76 0x23f447784ed1f06) (w 0xe1c30b83b11d2a 0x1edc42b88630ff2 0x3ae47383f911fa 0x1a8c4338fbd11f1)) (q (w 0x105c20c8631062a 0x2964075834d8e22 0x1edc430885d0f8a 0x22dc47383f91716) (w 0x23ea075c8fd11fe 0x363c37b80eb1ffa 0x16544798c1715aa 0x1a8e5648bea81d7))) (q (q (w 0x239a3e6c3491769 0x1f146c78b8b069a 0x1edc42e8a5910c2 0x1bdc47e859511f6) (w 0x23cc56a88ff0dfa 0x1f862768854869b 0x1bdc88180710699 0x22dc56a88ff01d6)) (q (w 0x1c659988f31b1e 0x3d6486a811921d9 0x106c3dd877103c6 0x2ccc4338f490bf6) (w 0x21b486440eb87b2 0x7e46b68ccd0a92 0x3ac55389570e02 0x1ccc1f283fd06fe))))) (q (q (q (q (w 0x3c545a58ab10dca 0x43bc5a683150666 0x1bfc31a8477031a 0x343c63f83ef0dea) (w 0x3ba45d98f5b15aa 0x3854019866d19ee 0x17342e485d12022 0x267a075d0c70b76)) (q (w 0xd3647988cf03fe 0x268c4b78bbf1461 0x11de196901487df 0x17ee23d847f145d) (w 0x1b9637b80eb178d 0x59a401c3a912dd 0x27321bdc16d06f6 0x32441ed48678cc2))) (q (q (w 0x1a482148f387be 0x29cc3478f44945f 0x5dc7ab88c094d3 0x2b264cf8ad49503) (w 0x2a067a48a811301 0x782573cae719f9 0x19e45f74b3199aa 0x2ed65e088c696a3)) (q (w 0x2efe4ae820910e1 0x22925e0c3311fb1 0x275c4cd89f714de 0x29be14b803293af) (w 0x2f1e6d88cff117d 0x324647c81ff11a9 0x2eac39b86790b69 0x1c1407545b58802)))) (q (q (q (w 0x19242fc45b58b6a 0x152444946499d3e 0x25446074bab91fa 0x1b163628996992f) (w 0x2b9429884b314cd 0x299e3b888070eea 0x13b469a8b271aa1 0x22348318a06964f)) (q (w 0x84410a82191166 0x8844464c9d943a 0x1ae42974cd5940e 0x2a1a6d8c7ed0f46) (w 0x260a737c1f90bee 0x2334478899d1cee 0x229c10c889c9d2b 0x84446648919122))) (q (q (w 0x3ba62e18d0e9d3f 0x304a792c3050065 0x4e46b84c139b1e 0x31c47ce8f771c1e) (w 0x18d45ec83389ae3 0x3d2637e8b4a9e5f 0x305a544ca891add 0x342c67b4f579f8e)) (q (w 0xfec82a4d0b8cda 0x10a46b782bb149a 0x3d664cf8b4b1686 0x3d6e0f8818f121d) (w 0x403249fc703127d 0x82447c42a98552 0x238a7c1c9a51112 0x27646764bbf977e)))))) (q (q (q (q (q (w 0x2762676c99f10ea 0x81410488651106 0x1b4c6eb488399da 0x350e23f8d4299db) (w 0x1e408a837f03a9 0x3d9463941158012 0x144c0b34c73832a 0x28ac1fc88d09ecb)) (q (w 0x3f1e57190a09f7b 0x1b0435e84ed19b5 0x40363e2919a99b7 0x277c5148d2713fd) (w 0x23ec5d48a0493bf 0x23e41068a0293ff 0x292c5294ba98d16 0x352461c505592a6))) (q (q (w 0x23426a4c8b511fe 0x23d647a8b39127a 0x3d921b0c70106c1 0xd841ce493d8a32) (w 0x2ce66f78cc686c3 0x9dc158832d0615 0x37be34488c6998f 0x302a7b2d039118d)) (q (w 0x1a3c4634c0b84ba 0x41863688fcea073 0x2e72844c703218d 0x2f743dd852b10c6) (w 0xaec7d28efc8a57 0x64405281ee9f4b 0x28c41568d42a143 0x63c4094d439322)))) (q (q (q (w 0x2aec4a950ed8322 0x149c15c8d92a1df 0xc9c4d145279d96 0x8948504ecb910e) (w 0x46b61168f9ca317 0x3ee28d7c22b1ded 0xd404951b18dee 0x78404882948127)) (q (w 0x341c7d051b383ca 0x8cc27051b58b2a 0x22f40718ed289c3 0x3ebc72487f6a36f) (w 0x45146a551b9971a 0x35b42a481251892 0x1bdc3828a3b12e6 0x26ec4978a2716fa))) (q (q (w 0x16c46cf8159142e 0x352e46b8a3d0b5e 0xe44298801f04dd 0x1df43d187ed0f12) (w 0x49462486db0f76 0x25cc6b685491896 0x1bdc3828b7d1476 0x22c40678a17125e)) (q (w 0x1a4c51389a707f2 0x1fda00fca3d05e2 0x2bc3fb426f8342 0x150c6fd47898162) (w 0x45161d68a3a9b3f 0x42f28ddceb90bd1 0x305a85ec431182e 0xd1e19285b9068e))))) (q (q (q (q (w 0x16e65be85431475 0x205a8dec4f513c9 0x19e439b48178826 0x457c2fb51bf8802) (w 0x47060e4816ea2bf 0x3cbe79787c91e21 0x1fda08dd1670235 0x10a40d087891cca)) (q (w 0x6445844e659de2 0x88c707811b2387 0xc54552411b9de2 0xa5c86189a70116) (w 0x35bc3ae83e5072a 0x2408c8a190852 0x269a1cacef10572 0xccc51a50c38836))) (q (q (w 0xac0128a78a38b 0x371407c8d6ea38f 0x472677891c70fee 0x2864293839511f5) (w 0xe568e48ef1238e 0x1945db919914f1 0x33c77891c9072a 0xeb41c843959d36)) (q (w 0x361e6c389a68a4f 0x458a8ccc62b1cf5 0x179a872d0e51596 0x222c11a8a050b5a) (w 0x22c44e884b5012e 0x1de455c91631ec6 0x9e41e789730f6a 0x3bc418783110556)))) (q (q (q (w 0x3bb40ba83f103f2 0x263c51e88d711f6 0x33248b28a349ec7 0x1eec3b889d122da) (w 0x5d41f88ef10836 0x7e47b189a7062a 0x263c46b88fb147a 0x3d8e18a90c29993)) (q (w 0x28f446b83f103f2 0x19ac3c9882aa187 0x14403a864f055e 0x193e0dd87270596) (w 0xabc05c804d0165 0x2744344868f0652 0x1e641648ef105e2 0xd94145877f0f1e))) (q (q (w 0x269c20d84190592 0xaac861830b004e 0x1dc43d787bb079e 0x22c8b190e50ee6) (w 0x24bc47d81751992 0xfc40fc8ef1142e 0x13651e898f11ae 0xe42194c8590c9d)) (q (w 0x19943d58e8d228a 0x28f42f3880d1022 0x14403a848286cb 0x6ec1e7857d0596) (w 0x1463b587af164a 0x153c67d82510db9 0x1c9c26284c10a1e 0x215c2f38dfb0e4a)))))))) (q (q (q (q (q (q (q (w 0x2c62241c5ad100e 0x235c50285ad1b0e 0x22c44e88693144e 0x1dfe1d488168dbb) (w 0x1eb43bf87c31891 0x289c1558c8f1476 0x1a4c4038ab9061e 0x179c18a831f0646)) (q (w 0x269c4459095159e 0x1a2451a86dd0452 0x3bc450b8a050b5a 0x274446b83f103f2) (w 0x18dc2a884628dbb 0x30425d807519f6 0x7c1918039017e 0x1d6c3448ef11376))) (q (q (w 0x22c41da8c490f82 0x30201cca3d134e 0x24c0be81790076 0xc7c16b80730cd2) (w 0x21643ad87270072 0x1ef43e086d90f5a 0xed46248b730f76 0xfc450b89bb125e)) (q (w 0x269c4588a3d131e 0x1a4c37b8a268073 0xc7c191801e8077 0x28ea00fc9a71de2) (w 0x222c0fc80390076 0x3a6c325822b045a 0xe646b89d1009a 0x12ec01dc5491d15)))) (q (q (q (w 0x28ec05e89e512e6 0x1bdc03987030e0a 0x289c45880391a96 0x1d6c3dd87ed0d26) (w 0x222c00f841b0f82 0x269c0fc822b045a 0x263c46b83f1009a 0x46f201cc9d1147a)) (q (w 0x2bfc29d87e70e06 0x16542d785a30be2 0x235c51e8a171376 0x305c0c089f480e7) (w 0x14ec67d85f105ae 0x28ec1da8ccd0db2 0x1c943328cc517de 0x130c25980731582))) (q (q (w 0x216401c84bf098e 0x289c51a87ad0fda 0x1a4c34487bb0f7a 0x269c445801f0836) (w 0x26ec115822d1162 0x192c4e881f91432 0x263c1f8804d1d36 0x46a200fc8d7147a)) (q (w 0x1b6c0bd83a90f36 0xc7c77882f1142e 0x269c567841911c2 0x1f143a888590e4a) (w 0x1a4c4088809144e 0x222c84a80df0bce 0x1a240568789146a 0x7c50286dd0b5a))))) (q (q (q (q (w 0x1344e88e9b0c96 0x263c77888d707e2 0x274200fca3d03f2 0x381201cc11f1a02) (w 0xf3416b82af01ce 0x34c4343404d879e 0x1dc43dd841b062a 0x22c0f588fb03c6)) (q (w 0x102420882bb052e 0x7e4778825d04b6 0x269c0de83e502e2 0x1d61fe8eda80e7) (w 0xde41bf8c5702d5 0x3f040108239046e 0x28d453c8f291c0e 0x471c8b6827b05c6))) (q (q (w 0x6f450c8eb11e6a 0x3bb40398ef10576 0x25c0938c9e8183 0x222c4b9808d0122) (w 0x78c0f0857d0e4e 0x1fe442c83330e0a 0x1eec3de8a350ee2 0x24bc18a841b22da)) (q (w 0x118e4d383e51de2 0x127434f83a51a51 0x3a0c20d836b05a2 0x21643dd81bb0e4e) (w 0x25cc3b987710ed6 0xc2c045827903c6 0x27d435584631792 0x24bc47d8eed0182)))) (q (q (q (w 0xf940b881f90c96 0xaec4d381bd11ae 0x1cc03a8a3d1de2 0x1fdc13d8c3e80e7) (w 0x6840d481a50626 0x3bc415d807303d6 0x30614e8bcc80e7 0x289c3828b2912e5)) (q (w 0x1eec20c89d10d26 0x269c1f683cf0f5a 0xdae8b58a3a85a3 0xdaa231c6351d35) (w 0x19b45138e8d0e0a 0x10644e88e9b0d26 0x1eb43dd8f63134e 0xdae1688a3d079e))) (q (q (w 0x3a6c261d10b2139 0x118e1f28a1908c6 0x13643e1874f1409 0x1c144b98b29083a) (w 0x42746838a270b2a 0x12fc4e88e9b0d26 0x381c4d383151432 0x131e7788331065a)) (q (w 0x289c5f786eb2355 0x3a6c349866d1d32 0x381c2d7ca1913a2 0x18de7788331065a) (w 0x381c59d84c70b5d 0x118c1968331134e 0xf1c778836b07ca 0x27421b5c2d1147a)))))) (q (q (q (q (q (w 0xdcc70344638992 0x3bc415d8d6f1a62 0x4c438289728b5f 0xaec168898e8cd3) (w 0x27fa168cef10556 0x2792334c1db0cd2 0x46c1128eb92372 0x3ae42a78b988d0f)) (q (w 0x1a7e2ef88b10a9f 0x16e630b86f70b71 0x3bc47418953131d 0x1bae1d486dd819e) (w 0x1dfe13b82790039 0x4712261c4c30c69 0x132677890950992 0x16542d68d071479))) (q (q (w 0xcb44d38e07159e 0x13243448a350662 0x3a6c18a8ef113a2 0x101426386368f27) (w 0xcc41968e07019e 0x153c2f444c79de2 0x28f459787c31572 0x1a2451a89a7098e)) (q (w 0x46c45889d10992 0x177c067879311ae 0x64c214454f862a 0x14ec7d6463787f6) (w 0x1e2411d8d6b14f2 0x39941ba8a3d0fee 0x177c1ed8e991a82 0x3b344d38395162e)))) (q (q (q (w 0x18dc46b82bb1c62 0x1e240fa47939de2 0x1d47ff81a100e6 0xccc70386370f26) (w 0xc547788331065a 0x18de74d916f072a 0x153e31b854f131d 0x391a31bd1bb13c9)) (q (w 0x254c4d347938c4e 0x42523ccc0cf0f8a 0x33c2f285e70d0e 0x20c44f246878bbe) (w 0x16343fb84e709fe 0x16542cd89f51cfe 0x22c43fa88110d0e 0xe9c4d346879d36))) (q (q (w 0x1e4c51e86870f32 0x28d474d88b10a9e 0x27443498a270d12 0x2ae434f85e88d0f) (w 0x130a34fc0cf0f86 0x106451e879987ca 0x269c1d3869f0dba 0x1a1c18880ad212a)) (q (w 0x153c0678ef11432 0x1a2451a8e9b1162 0x1c14513468793a2 0x18da34fc9d10d26) (w 0x1fdc056814b212a 0xe441348ebb0622 0x1f0c08c87a31572 0xe9c41790ff0f76))))) (q (q (q (q (w 0x153c2ef80cf1de2 0x25cc34388d71162 0x393231bc9a70d3e 0x153c77886371cea) (w 0x1343b780588c6f 0x1fe4091881118ce 0x20341b285e70f5a 0x27d435583f10906)) (q (w 0x63c0d18a3d11ae 0x9a43c9888b212a 0xaac1858f7719ca 0x25cc31b817106d6) (w 0xbc44dd892f0d3e 0x22c42a780cf1de2 0x1a2451a868f1d36 0x1364e88693144e))) (q (q (w 0x34c441a892d21fd 0x2f2415d80ad0162 0x1344c783951e12 0x274474d8693144e) (w 0x153c2ef8ef11432 0x1661d48c94809b 0x16bc091d1990615 0x3c2415d8a35144e)) (q (w 0x274474d916d0d26 0x3a6a1b2cef10a9e 0xd940d08ce50576 0xca21b2c54f1de2) (w 0x179c40888090ede 0x68c51e86ab07e2 0xaac1858ce50f26 0x1a4c51a8a2706d6)))) (q (q (q (w 0x3a6c4e890950d12 0x1a0c8b38c711116 0x33c77882f102e2 0x13408d88d70a9e) (w 0x7c2194c365131e 0x1e243c98139003e 0x46c778830f0616 0x30bc3368bba8907)) (q (w 0x31c40f889f5003e 0xaf41b591670302 0x28d451384830556 0x3bc44e886890d26) (w 0x235c2a785df019e 0xd944c7804d0236 0x1e0a026ce9b0652 0x118c24a85090f02))) (q (q (w 0x17a477c84570966 0x2b9440385310a5e 0x285c4dd87750ee2 0x2df40678ef105e2) (w 0x1a243578a348237 0x27d420a89d11a42 0x2f24313898f0312 0x7940458311061e)) (q (w 0x25cc098811b1932 0x1c142dc8b7d1476 0x23ec0678ef10dee 0x185c74d864b009a) (w 0x12cc574411b9dda 0x16e45be89730cd2 0x23ec2ef80cf0e0a 0x185c08d8171009a))))))) (q (q (q (q (q (w 0xa4208dc9d11dda 0x143424d82d508be 0x82c30280bd017e 0x26ec49789d1212a) (w 0xd8c199888b142e 0x1d6c19683311c0e 0x1eec20e8f630eee 0x13447d81e30ee2)) (q (w 0xc540678ef1134e 0x25c4e842918236 0x13447d829105ab 0x46c77883331116) (w 0x364c2144291a2de 0x414a194c98f0576 0x17a42f3845f002a 0x2a943ad8ab9017e))) (q (q (w 0x2cbc1f687c10f86 0x5d446b84c7147a 0x33c50b89bb125e 0x269c2648291062a) (w 0x28d4199888b012e 0x23ec08d8ef10d12 0x381c19489d1009a 0x1a2451a8331065a)) (q (w 0x3bc4148817113a2 0x1a9c31740158236 0x5600a8e9a809b 0x3ca208dc70313c9) (w 0x494458429184f6 0x1e8c3c48e43071e 0x107464087bb11f6 0x5c419f89a70752)))) (q (q (q (w 0x10a41ed8d41062a 0x5450280cf1e12 0xca677882bb072a 0x2c5c0fa80b104dd) (w 0x5c40398c9911f6 0x1ce1ca80cf1de2 0x36547038d550245 0x1eec3b880731ade)) (q (w 0x1d451e89a70dd6 0x293451d89730652 0x286415d86f70e0a 0x1ce8b7811b1de2) (w 0x3b3a03ac32d0245 0x10343318ca1044e 0x1e4c31586b510b6 0xc3c18587190116))) (q (q (w 0x1dc4039811b1432 0x28ec1d484190f76 0x28148b78ef10dee 0xf940678973002a) (w 0x7dc47d426f934e 0xc1c1c88f610232 0x341a194cef104d2 0x2864113801f2322)) (q (w 0x20721b2c015140a 0x58438a803508c2 0xe444588549076e 0xd60f8811922ce) (w 0x22c42d8c1f06ca 0xccc44583290626 0x46c30b82f104de 0x1e8c3b880730d36))))) (q (w 0x1efc3b28a590f76 0x1bdc51d83a90832 0x269c1f280cf12e6 0x45bc52680751c0e) (w 0x759de2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,239478555724302879372056982676053456799775627191435274),(10,16241279073),(14,1035928528602734689),(15,9298248986524824862834),(23,14564114486),(25,1425454),(26,1267245034021463926508079330622409191512295036541611863536025995575313),(27,14362787926),(28,708174846689429566686918549521),(29,12618117929805699014681),(31,65289410679054060817121415),(38,72846525428928118129041574),(39,11843327642267988451354),(40,4649849668905177246855952763819621033412083729),(44,37783396411920546150146077),(45,13023919262985399754778),(48,596756015787733446905841197195),(55,126458199072832),(56,1013431425616298014),(57,1090000317943603314),(58,599234011929273454965543878770),(66,941338093692231818),(71,1013397337870123150),(73,673463562802440916150704545799),(74,2398328957001978265617),(76,86871082655759),(81,1139543212648267893),(96,626471413245788026278073835696),(101,6899870500373311791134),(103,16241279009),(104,1008889889078911009),(112,125909115060257),(113,8892357587952935330001),(117,139103657795805),(118,2028471242300489109506482273075206),(123,126454441189409),(131,126453636219014),(132,126034796605192810220724249),(137,65289853400927223210492040),(138,4462655047742850250367179798225035),(139,995394484165582994),(141,133056410042454),(142,100067303481398),(145,72846451641924333956604074),(148,2535600816706162261670368614023197),(154,626472622171585122908642083016),(155,118477903405421912725274630),(173,1013412731167154318),(189,11806461178465904492561),(197,122407096840672632358789126),(198,16644882552),(215,837756402579759239),(216,981871590655615111),(218,8043618172539877081231),(220,1134992874514653248),(229,121508719665298),(238,916177787583101432530488442964),(246,5903674260600472608903),(253,86871888822305),(256,76473745654651475627057297),(259,123155906756641),(261,3579082724898160984081),(267,12214747190),(270,55012028466727876987764790),(290,91819019944070),(291,94018043199622),(292,98416089710726),(293,124804368777350),(297,14905419600110310195234),(298,92918531571846),(299,95117554827398),(300,99515601338502),(307,194620672491619),(309,11437526291494759424041),(310,15385102504420222361626),(312,47153494035810483368894497),(318,819750800968704134),(319,132505983983792),(320,1035926881885814891),(321,1035927981128999046),(326,9335137998013403193519),(328,8671010148973494280327),(329,1117019163707097185),(330,117570471193471488694116358),(331,1058448728514699406),(334,76473450448211049077776560),(340,128102769434758),(342,9150639005139001606187),(343,10994736874783114616842),(345,1085463729074856075),(352,76473450479738993033724076),(353,1053937981860438154),(354,117570471175457090184601610),(360,73148682826583971966746650),(362,1089933784066957327),(363,1414190210337841178),(367,3570132469184064351383507946291334),(368,130304208887976),(374,623994324093756131316914692244),(378,3288653839),(397,8412728726285641293969),(398,534854176828936409132123234440),(400,12987052816778924777545),(402,9187564041576979857568),(413,131953543487662),(416,14362001441),(419,9187564041576979849376),(421,596758433233301089616807788576),(422,125904685858849),(423,11289920813158069854226),(428,1094477526070542490),(430,1089973376620331187),(431,1089971177462849682),(432,56221839838157080735432850),(434,599235825465563318149740486770),(435,1085496717980950733),(436,299610809352780439751368302624),(437,73148903930771389005692954),(438,41210408755645505995344900270057578510),(439,1080962878159519851),(445,7969808679346279465096),(448,544759813944144032382082695302),(450,309521584070576447957741568032),(452,8670960626972128403595),(453,9187505493131415257245),(459,123155772473377),(460,842273747041992855),(461,10469826588),(465,8966104026350548803723),(469,262474119626695491017844785186),(471,7870367244415686452791706793541649),(475,693282995252667918627511648273),(478,9187577554574280925337),(481,136351858475160),(482,11806208971939372072977),(492,15436562490),(503,96723216208173269390852128),(506,931039717331005828323848421448),(518,138551150198940),(519,9335151509361906786461),(527,76473229073770815925461207),(532,1058449279075868826),(533,14794739153262386675778),(536,1085491218744606873),(539,1139531116678127770),(544,86871888371745),(545,66499000698567076326113426),(547,1080925489729904671),(550,8560329705973458714759),(552,8892371099301103132841),(553,7969961829224554872966),(564,132506990485703),(571,132506856071341),(584,1026944424863801489),(587,52178486817342868605389232924977979442),(591,1062978719844090065),(592,1085496717645291693),(594,111611974123661),(599,968361341193633816),(600,29319845736435318991872026),(609,9335137998015148032176),(614,131956428898385),(615,131951059804241),(616,6369444191570174390306302847287351),(617,76473450434699700440080544),(624,1026944424528289937),(628,1103515515208163498),(631,9335142492817742848157),(633,7505328435577908255056601729613842),(634,846853145309220565352855535686),(641,133055739748507),(642,15436316700),(643,1139547611231649965),(645,8276139231400080858977336694308914),(648,19647258443769736931442730),(650,73148646149317537614151818),(654,626471715514104891236194934944),(659,11437526291493953937430),(661,3579439765654531617179110517549393493321203744),(666,284753715345052498618726211606),(667,1966263),(670,123314123386405015691821122),(671,122408203798455938494070850),(681,4125806661722910743014263376384913609589063714),(683,19647258430245742634549270),(688,1121521666105114777),(690,549957784193497929607120731413282958934050),(692,125359158403281),(693,9335174022963675136160),(697,9150634522432981614804),(705,810742502202261534),(712,8117553797862142460051),(719,13651153631026661310546),(723,16617317571321613030285861654378921990),(725,12482723887),(729,2211030263823540322784191168659484),(730,1139534413333717165),(735,1139543208688459933),(737,9335169527061702992077),(752,73148682898672905106964619),(757,68917073743773313178796185),(759,131957099724879),(765,73148719715562470901407819),(767,16242262243),(769,1859799),(770,3579064710499651502097),(783,6973693518111768363158),(786,1058470171877130378),(788,819754099772031030),(790,76473708765689471984959700),(793,2454431560583041301546289728946210),(794,1139543212648169648),(796,13282160193960348811304),(801,1121528812326477993),(802,1085481872895901865),(803,6862837367098044964922),(804,9150666052578712027296),(807,4237528169261099874800303179665015762296455185),(808,139102986346675),(812,4766938248330156740082952647827598),(821,13429734148749316948012),(825,9335110967619747274927),(829,1085492868750647441),(830,73148867591322213893497014),(831,65289927305007554123473030),(832,1135037413930401964),(833,96768768565387),(844,14905473672996545216558),(848,36574175444400737622622240),(849,12802558334100885135386),(850,123155906150433),(853,9298249004116675018845),(860,93696068076206599713513494),(866,86871619780641),(874,13872496542212319518776),(879,10884029392041627942946),(880,1085491220019675281),(882,1139547610023338157),(883,76472970792323388858949779),(886,1135043461982863577),(887,9335169527061367193780),(888,1117027414004367540),(889,981871590655082529),(902,859166961513258265664530341919),(907,819708462119526425),(908,1049465718582927530),(909,1103501218134016168),(916,76473598080715931871019216),(917,1085491220019667089),(918,76170997623352613364146330),(925,9335151512112028033195),(926,14351864145614343323654),(927,34760011924706101771714630),(928,14499438098204019736582),(929,14647012050793696149510),(930,14315123789751604543522),(931,14942159955973048975366),(932,15089733908562725388294),(933,15089887040847405711394),(934,3449143),(935,1932097572630560800),(936,3547451),(937,963870386419859479),(939,123709823778905),(940,1582191371073917348503010435743750),(941,3481873),(942,8929066404872709161106),(943,3219733),(944,8264983604474263158880),(945,986391134678147211),(946,3449113),(947,3547417),(948,96722330548270654896406560),(949,3416349),(950,3514653),(952,3383583),(956,3514655),(957,3547423),(958,14499591230488700059682),(959,824254950284402785),(962,990912324880752787),(963,3186983),(964,8929012349031186292850),(966,9335137994166656237728),(970,3383599),(971,2271877479334687806636249575604240),(972,9335137998015147933757),(975,557139514502165181710097055882),(976,2990435),(977,3383607),(979,1292586425543950368),(981,3547447),(982,3383611),(983,3416379),(987,14020088512500852293692),(988,711649014735487006),(994,3547457),(995,1139543212648243401),(996,1139543210836074669),(997,1855518784363036704),(998,37783396492986988307603485),(999,14362820694),(1000,14942313105852063088706),(1001,15052993570294320398402),(1002,9298212941231439978587),(1003,129206173704365),(1004,1035908187906162790),(1005,1026919682966642856),(1006,1058470171877130395),(1007,3383631),(1008,36574286205931623916429337),(1009,3481935),(1010,12987070831177367224352),(1011,3187027),(1014,3383639),(1016,284755528881373903497283764246),(1017,3514711),(1020,3383643),(1021,27808651527885493341773846),(1023,3514715),(1025,8633895948155819139129),(1026,1080944184179867760),(1030,37782916796570231252451357),(1031,702641815480746012),(1033,1116972981198831736),(1034,1053922586415644778),(1038,277330306866150141094611181574),(1040,11585118278274758623261),(1043,1117015863494377505),(1044,14905473674646081077292),(1046,1026919683100868776),(1047,11806208973589243494429),(1049,16107913306),(1050,56523776109121263360934022),(1051,3416435),(1052,3449203),(1055,1116994974383554617),(1056,1116978477548183583),(1057,7896026202252887867535),(1060,309521584070535900715809177632),(1061,9298001285247925452954),(1062,8929215044004330766538),(1065,8633918497494601515146),(1066,4464634531228745654297),(1068,3416445),(1069,86447125146319662665621518),(1073,3383667),(1075,131957234679978),(1078,10201391128),(1079,11678122000),(1085,65287897906425678936473735),(1089,8892344039765488967711),(1096,1008892088638775320),(1098,684627416971264024),(1105,19647110820264355939172366),(1117,9298244509318241714379),(1118,8892357587952868188320),(1124,337597330710339236539262759284722513477661),(1135,9335151511563212128465),(1142,39881302521167578875452785532247081100),(1145,65893393987035604224016527),(1146,792351145240171667042815451184),(1152,8929282601297611768013),(1153,9298244509318174744777),(1155,8855419042361449373723),(1157,9150670557827942711496),(1159,80273610948672),(1161,80273610948686),(1162,990912328974688403),(1163,277331515939638287204440408098),(1165,4746648415922599919730864003055761),(1167,1008886590141939808),(1168,125903880405126),(1170,8296213655892576140887563882840074),(1172,123617277192009961460531234),(1174,68915745429563624255717533),(1176,792356585258758941641344991264),(1178,1026942225773822109),(1180,1135006073687965820),(1182,7859263322892843270280),(1183,14428930095),(1185,1139547611097399374),(1186,126035128903319903525101618),(1187,626472622208528154501192302766),(1188,8929282601847367581901),(1189,8892357587952868163744),(1190,262473513392659557448776220682),(1191,819684821075894287),(1192,1085496718383653069),(1193,11806479192865622130720),(1194,8117283551094550700171),(1195,9335137998014946812064),(1196,824246153520504977),(1201,9335169526511208628397),(1215,9150593984536695742522),(1228,103371201321300479883870230),(1254,1966314),(1259,113648177610738079072419930),(1260,1085492869622636697),(1261,37782289539703984942719001),(1263,871584749544235018415329902624),(1267,37781108803955435071840278),(1268,37783396492986989851140125),(1296,76171477310752275358351477),(1303,121510666264719),(1312,16643981425),(1313,16644964472),(1314,1884273),(1315,990912328638898323),(1316,16108011694),(1317,2629919),(1318,1085494515534741673),(1319,19647258394216945615585294),(1320,9150666047626010296409),(1321,10551947470165694996502),(1322,9335110967618539217053),(1323,4624926718781908451817054773846159),(1324,3449209),(1325,3088705),(1326,12654984380961251581974),(1327,1026940026482163865),(1328,26599578134303431016497166),(1329,284752808613717738307371589654),(1330,36574286124865180886564896),(1331,710606902247952746125117874198),(1332,128654941454504),(1333,96768432914478),(1334,3088695),(1335,1058448728111824942),(1336,2892091),(1337,1053941280395296874),(1338,36574286084320138245832736),(1339,6936818032266620067982),(1340,1058448728514674830),(1341,8855419025868775497821),(1342,86441553801713007995387935),(1343,1080949679992578107),(1344,8043618172539943247899),(1345,16108044518),(1346,10551947470165694996494),(1347,123155906691105),(1348,73450914353572713774268550),(1349,1013406134097330321),(1350,7932924206644854997131),(1351,11437526296992653131814),(1352,11806479192865622130736),(1353,1085496714558021771),(1354,2629947),(1355,1445688469694595114),(1356,309514328670813196232205615135),(1357,995363693812990016),(1358,1139543212648366288),(1359,8412728728488691105946),(1360,1139543212648317130),(1361,76473487400253688167137481),(1362,19647258394216945615552526),(1363,1013424278857834649),(1364,309521584070576447957808676896),(1365,1013428124329910414),(1366,968361891486449817),(1367,1022415533516382378),(1368,139104060121269),(1369,8302003194510626160776),(1370,76168193357941247314985006),(1371,284752808613717738307371589657),(1372,3514721),(1373,2892097),(1374,1445708812874547232),(1375,1085491219751575712),(1376,37782916774043986778521632),(1377,37783211994006760236449824),(1378,74961850244646867578454073),(1379,8117414157133615882380),(1380,1139534415615557696),(1381,2580767),(1382,12802603403636021887036),(1383,29319845686888028321480733),(1384,1134987379708313724),(1385,6862904954082770862138),(1386,1139536065151606984),(1387,29319845722916825407553568),(1388,13909362977973501091862),(1389,11843354666614263267366),(1390,26296534901072137126412313),(1391,36574249186331140179812377),(1392,16926990787607296603275286),(1393,16980418780),(1394,3449175),(1395,10588976081698453446681),(1397,309521584070549423609117614102),(1398,10588822942266880737311),(1399,7896026205551691227270),(1400,819735405792378934),(1401,792729753295634571),(1402,56523997470041351514079371),(1403,1139536064883155144),(1404,9150593984536427307062),(1405,76473745654670720771915854),(1406,1117015865104793657),(1407,14315123807345938333762),(1408,16980418748),(1409,16107421726),(1410,1621353595046060072),(1411,1966144),(1412,788217906391629963),(1413,720663361889706131),(1414,842261101920067731),(1415,12617969311018599497743),(1416,842260551895662682),(1417,1058448728581857446),(1418,788217356300238987),(1419,842269348257251467),(1421,2398346975798534291481),(1422,65289410679054060817121425),(1423,1094504467595583658),(1424,986376289995899027),(1425,9335137994166656278737),(1426,3416411),(1427,284754017687192385712879280150),(1428,8929264525865870893111),(1429,12765664863547799822362),(1430,12617964804669589348383),(1431,11806479192865622065184),(1432,27808651527870649867649046),(1433,15436333086),(1434,15704768542),(1435,1135009371148263485),(1436,4543789635498434097596882393235481),(1437,8929061886975671803965),(1438,8892380109248801398926),(1439,9298212941231439749181),(1440,524335),(1441,1425472),(1442,19647110820264355939139598),(1443,557138306314228841378277933192),(1444,15435685952),(1445,1884224),(1446,15436791894),(1447,8265123215508995563547),(1448,9335137995814782705837),(1449,9150670557827942449320),(1450,16108044391),(1451,8486340030308973068315),(1452,132505715417264),(1453,73148646153823890047664332),(1454,128657894260832),(1455,1135030266030686301),(1456,129206173802669),(1457,1135039063399211180),(1458,287236849089221411937397956634),(1459,1139539913509396685),(1460,716158662750707862),(1461,968361341596418201),(1462,136351858475181),(1463,1053962723422060682),(1464,702645114417717281),(1465,37783211921949166198521888),(1466,309520072027714081350872203293),(1467,3039543),(1468,720663362091008147),(1469,65289669010057027776749704),(1470,7651246166),(1471,467997858884264306003884032134),(1472,37783396497499936803749944),(1473,1085497268072161425),(1474,1085492869623087313),(1475,9150638961153368858711),(1476,1693481561117065272),(1477,9298275992726473170974),(1478,968361891486376071),(1479,1085494517279621265),(1480,986375739971518528),(1481,455612715245090992391564951686),(1482,8053899350),(1483,1117021357562339383),(1485,828762947891413043),(1486,13651153631026661179442),(1487,8265127720761850642528),(1488,65289410557456870878118033),(1489,1441255788969918496),(1490,8486322025257252348046),(1491,1116976274834137143),(1492,8855446048562896822305),(1493,9150296712869919252510),(1494,990912328639144095),(1495,8053768270),(1496,1116976275706552375),(1497,16242229475),(1498,85767141957691),(1499,129207784136843),(1500,203543699298603833271004418297796624095009789440016390),(1501,8892393616199057277072),(1502,129207784038539),(1503,819742003264143393),(1504,9335137998015349252265),(1505,1139543212648317098),(1506,96216797241383),(1507,708156714351824009264122552334),(1508,1058448728581857422),(1509,42041297796418856933272514776873041942),(1510,1139544862318485724),(1511,819742001720664094),(1512,626470506366937860168507170961),(1513,13651108582383788974135),(1514,2040035),(1515,1859767),(1516,1139543212648169641),(1517,1117027414004408500),(1518,309519768837001462063827255318),(1519,990912328639144083),(1520,139104060407989),(1521,93469629595694),(1522,842269349196808334),(1523,1013430875927601309),(1524,48060446713487482973331513),(1525,11585073225236054728730),(1526,1103514963975757970),(1527,1085497268072218825),(1528,1085463729074946190),(1529,1139534414742790297),(1530,62870636662092568835793031),(1531,1693488158186602552),(1532,1135043461780512846),(1533,1040455769877454919),(1534,557135888315051691075982991500),(1535,1396207697464320022),(1536,136349642858551),(1537,95662813470735),(1538,8412728729038447386839),(1539,702630265642000443),(1540,564567458592767445992035500180),(1541,131953543487632),(1542,1139540462124204220),(1543,1026944424662982860),(1544,851282596235452572),(1545,8412728721890346262685),(1546,1121521666642092236),(1547,1026944424931451080),(1548,13872496542762007986201),(1549,113643639274792352479641625),(1550,1693488158186733624),(1552,684613669787197518),(1553,123709555318944),(1554,9150598488137598763160),(1555,123709823721632),(1556,139104060383445),(1557,1139513521471742109),(1558,1013397337668722827),(1559,1139539913039519898),(1560,1013412731167121555),(1561,1139544861244612796),(1562,136905037275306),(1563,120410617782426),(1564,10551929440923711389721),(1565,72846193360505497414140073),(1566,309504657042854804172140847118),(1568,539789007449265794708884676622),(1569,139104597278893),(1570,1053963273782313164),(1571,16926990841650492131688462),(1572,11806479192865420607517),(1573,36574286084320138514333728),(1574,262466865186225991416331452422),(1575,37783175050993312446734415),(1576,986391685037965471),(1577,1121528813870252208),(1578,29319698144468883111936022),(1579,1026944424662892697),(1580,132505110650929),(1581,113647919311233919278841905),(1582,1013412731167154326),(1583,134702725243050),(1584,544757696257681158551681302668),(1585,10551803340134145040406),(1586,515043509127709532471063355532),(1588,702640711069343769),(1589,900821639964467334),(1590,262474119589653374185372729350),(1591,1139544860908806325),(1592,788217356233130129),(1593,986376289995956359),(1594,8929070911221921120426),(1595,1139543211641249949),(1596,5866758253904959512718),(1597,1139543212312772778),(1598,1139539913106366621),(1599,76473450479742294387597524),(1600,26296202859679909463449626),(1601,16926990841650492131721238),(1602,72845344589573134576918664),(1603,8855121781696299016225),(1604,12987052816778052313120),(1605,9335137990317962666160),(1606,132502963167313),(1608,8855148809891133005857),(1609,2398324455051618361358),(1610,4612122915974116999197),(1611,72846451646456524242100439),(1612,10551929453568162258970),(1613,130307229155533),(1614,9335169459979681013789),(1616,119860794843279),(1617,1139544862318100653),(1618,96718677800160054364004384),(1619,1053937981860438159),(1620,9298240006262598221958),(1621,9187505493128194007185),(1622,36574286156395326617550880),(1623,940939013525403965817992208413),(1624,1058466323049701515),(1625,11437373169657520209951),(1626,1139544312226996437),(1627,1062978719844090060),(1628,1697892797673570336),(1629,1139544312227045589),(1630,123709354016928),(1631,132506990280809),(1632,29319808829438023770046493),(1633,1585381974309797920),(1635,8892172917275381571719),(1637,1139531116342124698),(1638,596758433233301074223644999712),(1639,4612208486017445355549),(1640,1878069771875745852),(1641,1085497266528428177),(1642,9150593946049359388705),(1643,76473745632148873740386504),(1644,76473487373228242582053017),(1645,916151799441142539984130727986),(1646,284744042757759830836367278102),(1647,1139544860908806301),(1648,309521584070549411513952870417),(1649,1121523865061097589),(1650,792729753094414482),(1651,626472622208501129055070486728),(1652,1040428282691068039),(1653,12765709898993713274909),(1654,916113412467674390415538610231),(1655,309521584070553915114117136413),(1656,1058449279075737739),(1657,1035951070201561121),(1658,36574286124867380446691360),(1659,9335137998015014060236),(1660,1008927827197239452),(1661,277331515939597768003812868140),(1662,12618117929806504124441),(1663,10551929453568162258958),(1664,10551893412126692392977),(1665,277330306866150144393750085666),(1666,65288746582760457151651976),(1667,1139543212648267957),(1668,9335169527061367455956),(1669,9335137998015014084826),(1670,1094477525197996179),(1671,9335137998015148269772),(1672,29319698112935438443741216),(1673,71032878224384719387189382),(1674,515044717463179285298995609736),(1675,1117015867454570701),(1676,132506990485680),(1677,1139536064882999453),(1678,797233351043711040),(1679,1282437145588709876344517400990511179273355296),(1681,9335169527061367455961),(1682,129205167022126),(1683,12987052816778589241376),(1684,277331515939561726010775109666),(1685,8892393618398818992328),(1686,44131105699797613446176793),(1687,1670883296013762582),(1688,1040428282691272873),(1689,626472622208523650349258932401),(1690,12618090910408166268950),(1691,5903674262249538740366),(1692,12618090910408166268998),(1693,309521584070535900715876286496),(1694,284753715345052483775252078606),(1695,824246703410593939),(1696,103366643761299),(1697,41210814413745933865844880046157168666),(1698,26297162157928485549760526),(1699,1139544312226742453),(1700,5801393134317497642352485331558432),(1702,16107651130),(1703,824246703410585742),(1704,12765561280206010277917),(1705,116009685147786),(1706,8892357563211104788655),(1707,16107618358),(1708,131953609793590),(1709,596756014607177867081553363110),(1710,15704965174),(1711,1085463728873414798),(1712,12214255663),(1713,1013430876934234265),(1714,6715331001493094449206),(1715,100067235717174),(1716,12215238710),(1717,4612122915974116933661),(1718,136351656902713),(1719,1058448728716075162),(1720,8892118861434395500689),(1721,131953609588783),(1722,14020088505352482938909),(1723,8855279415932480438384),(1724,126456051654710),(1725,15436529718),(1726,819684821210177553),(1727,819740897712545809),(1728,1058448728715944075),(1729,1139543762806816938),(1730,8855446079355061403737),(1732,123615100291544634567647238),(1733,11806479223652350337056),(1734,6862891440529069260833),(1735,1026944424931295389),(1736,986403780672577695),(1738,102816485294234),(1739,14429896758),(1740,450647957474929413375727951926),(1741,1053969871657287846),(1742,1080993114326556811),(1743,106390084357094681826557981),(1744,15704997946),(1745,114852565094406981989965883),(1746,819708462119526417),(1747,9298167939323516395550),(1748,57128423418805974448898184),(1749,1085463728604979342),(1750,1053962721878532243),(1751,544755278406032920444406988938),(1752,1022573837773095336522956595222),(1753,9335079442422691332250),(1754,16644915320),(1755,1103514961828012178),(1756,846779545021571226),(1757,9150670557827942441133),(1758,1008921229120831632),(1759,19647258443765338347929626),(1760,1135011021960085660),(1761,1135011021960126620),(1762,98416425255046),(1763,8633913992245169840270),(1764,986406526632845459),(1765,8929066404873044705419),(1766,788210208669253766),(1767,1062978719843836079),(1768,1135039063399309484),(1769,968376734960574611),(1770,626470808524578760987141374156),(1771,111829918476942290041921591),(1772,11437499272096421175334),(1773,986404327542382734),(1774,16108044352),(1775,963870386017198219),(1776,8929210537655118545042),(1777,6973707030560253272199),(1778,716158662683549838),(1779,129207784546474),(1780,12483174458),(1781,569517102982069618609310728327),(1782,12617969311018801094687),(1783,10469908508),(1784,1058469622188712090),(1785,5132046385739734056614862401945740),(1786,837756402579128347),(1787,8855274911783164182555),(1788,16107962464),(1790,15436824666),(1791,67707520536664406315245599),(1792,26296202859679909463449614),(1793,86865713946639),(1795,1089970077414260850),(1796,837768498281513018),(1797,986391134678106271),(1798,788217906391597191),(1799,788217906391621767),(1800,986376289995923603),(1801,8412526042313250930856),(1802,1917158),(1803,39881261723601134788936035002602487830),(1804,846779546095444138),(1805,1085470876840091821),(1806,98967590600768),(1807,6457076578413041164321),(1808,9298244509318241452204),(1809,842260551761551502),(1810,815247750492995727),(1811,8892118868581690892434),(1812,842260551895662656),(1813,986399381686542483),(1814,128652659474566),(1815,8670996655217579475082),(1816,102816753819818),(1817,101716571013289),(1818,87421443252359),(1819,9335142475223409205418),(1820,65289410570967669760229511),(1821,6862977020473640075402),(1822,9335169526511208620205),(1823,1139539913509134509),(1824,1139539913509036205),(1825,1013397337601654926),(1826,8892375604000980631728),(1827,1139543212648366256),(1828,968361891486474387),(1829,788217355763310608),(1831,968370137823658119),(1832,8634062633022300250250),(1833,16108044367),(1834,986391685037899935),(1835,52594139911488624389079174),(1836,9150233644883486842959),(1837,1058442681200550027),(1838,1139547611231781052),(1839,9335151511563211866284),(1840,8670987648018593210506),(1841,1058470170803527855),(1843,9002857885867424759829),(1844,9298172442926029996188),(1845,623994626140594960057253593254),(1846,792729753027223687),(1847,990906277835178017),(1848,6457072074813548388382),(1849,1026944424327389329),(1850,96768768532615),(1851,19647221500728248306376718),(1852,16913350780),(1853,1085496717980590253),(1854,990912328102027403),(1855,1058466873409249419),(1856,123159598211216),(1857,96722736381154319414001696),(1858,11806461178467179749408),(1859,8633913992795529773222),(1860,8892141388778314014750),(1862,1121528814205984944),(1863,10603585566),(1864,36574286156395326550442016),(1865,1860034480363323414),(1866,554653358480336185025299095566),(1867,8892357587952868196564),(1868,1139544862318485692),(1869,16242262130),(1870,990912328639144093),(1871,8264843959344669401113),(1872,710652541558957048598190555168),(1873,1139541013624504350),(1874,8892398125847945208020),(1875,138554572243023),(1876,9150422813659485626426),(1877,8080525187430506422427),(1878,716156463526002742),(1879,1117015867252736089),(1881,66496823744058005826723980),(1882,986380138286637190),(1883,8302021236950171861131),(1886,4564077006535383658608659358941318),(1887,824252750724522122),(1888,626470506071762928445400178892),(1889,16913399932),(1890,842269899086880907),(1891,846779546430816403),(1892,6899834472126720589958),(1893,1053921485226065969),(1895,8412728727934975844506),(1896,129206643695786),(1897,8412728725739174199456),(1898,65288783476248604570755208),(1899,6936804533559882047509),(1900,9335156008563756302517),(1902,15704752156),(1903,1134986279256858705),(1904,702640713217220636),(1905,15705350223),(1906,824246703410618515),(1907,119860794843274),(1908,626472622208528154501326790873),(1909,16175112368),(1910,16242229362),(1911,702614872478982169),(1912,16241770610),(1913,720663362090942603),(1914,1080987619922960528),(1915,824246703410593945),(1916,12987052816778924843040),(1917,114852565094406981922807837),(1918,9298240006267967209642),(1919,8412526041763293757582),(1920,1116991675178483832),(1921,846824135148410040490903928854),(1922,12986944724889504055321),(1923,284755528844462396549617623062),(1924,1058449279075877039),(1925,8043492070650799120522),(1926,1058442681200779430),(1927,711653962940539014),(1928,9335169527061702738093),(1929,8412728729038313152669),(1930,124806650757288),(1931,8412557571359201657000),(1932,1026919682631073959),(1933,9298249016208954138736),(1934,9150566931049000927325),(1935,8486322015906839584791),(1936,9150404784419448447030),(1937,517519691585273118271856623762),(1938,97318255845422),(1939,68916852234211894783967389),(1941,103367622207080622914215958),(1942,1053965468711075873),(1943,626472622208528154499984244880),(1944,120406858768467),(1945,124826055505240290765250582),(1946,8080516174183870578843),(1947,1035914781552861214),(1948,11437499272096421175318),(1949,8375664084311025746090),(1950,1139513522210095258),(1951,810742502202212376),(1952,846779546028318867),(1953,1026919682631098536),(1954,98967590600782),(1955,15705358383),(1956,1990720),(1957,71032878224385271357874344),(1958,9297870661063897899023),(1959,16106774592),(1960,963853886832238615),(1961,1008905284121591904),(1962,544755279439118145865691332752),(1963,8412728729038446862481),(1964,8892389092255310495808),(1965,48362899556348220757033024),(1966,810742502202146832),(1967,1035926881885814886),(1970,16107405340),(1971,121510666264731),(1972,777516413555760094553181634604),(1973,15033172015),(1974,76472823218374094898806817),(1975,13282160193960348950568),(1976,114910240563337),(1977,1916975),(1978,1080965627274182828),(1979,1085463728873529489),(1980,1916992),(1981,9150404801458388541468),(1982,86871888756769),(1983,122408351372412926619615298),(1984,1135030259721445407),(1985,1080950781652107297),(1986,16912449583),(1987,70125667467947568205463687),(1988,123315045737123898500644930),(1989,842260551895662620),(1990,788217356300263559),(1991,981871586695659553),(1992,10847144909444330348550),(1993,968361341193633856),(1994,96218407903247),(1995,10847144907794660253719),(1996,1053965463408877599),(1997,720663362091032723),(1998,788217906391629969),(1999,16643981359),(2000,9298276025712023183453),(2001,1058442681200525451),(2002,9298240006267967332527),(2003,123154966626337),(2004,86441406191729420733243409),(2005,8634085111984552419361),(2007,87421711687819),(2008,986375740105891990),(2009,1116958684795772945),(2010,13651113095329869389874),(2011,1085497267669303441),(2012,8486322025807343861928),(2013,1089987120515678387),(2014,9298194926832661831741),(2015,1116958680366063631),(2016,1085496717511073962),(2017,8412728726285708402833),(2018,1026944420635943057),(2019,1139531664017686696),(2020,15705309280),(2021,1425487),(2022,20771215915288153484462606280588328994),(2023,36574286124867380379582496),(2024,96722736381093845670412320),(2025,8597218666330316988586),(2026,9664061456),(2027,871585959133831136440144814112),(2028,9335137998015349260457),(2029,10469367836),(2030,11678220316),(2031,12986944727088460570656),(2032,71031291808897980798419078),(2033,1139535512979595432),(2034,188022327369750),(2035,12765583798204147130397),(2036,96768164479022),(2037,792727003308638254),(2038,96768433111086),(2039,4543650976844674457477683794411550),(2040,11806208971389213605905),(2041,133606770196510),(2042,1425515),(2043,8264843959346414444571),(2044,1134992873239355453),(2045,1134992876326101023),(2046,16308748318),(2047,76170997447705630625464474),(2048,12986944725439192760335),(2049,1121528813870096557),(2050,3579060206902842753046),(2051,1053965468308422689),(2052,15704899648),(2053,1966187),(2054,130874890785207119855747089),(2055,104576695600647841765384221),(2056,1884207),(2057,8043618171432042995739),(2058,1917102),(2059,1966127),(2060,129756332163119),(2061,1966254),(2062,128653061644312),(2063,15704719384),(2064,1135030266232520905),(2065,10200932376),(2066,15705260122),(2067,15385107038258567241778),(2068,139104126238767),(2069,1139541008456212510),(2070,12654858277971051143182),(2071,9150404794861318774800),(2072,1062978719373934731),(2073,80273610948655),(2074,9335137998015349203089),(2075,1139509673315147823),(2076,10469859356),(2077,8855419025868774957083),(2078,4888645089886595612862132163674257),(2079,596758430023418982762189094944),(2080,981870485908709403),(2081,121510666264714),(2082,8043744286519219970071),(2083,215421213946507966182341214239),(2084,76472675437228434505547921),(2085,1103507265045233832),(2086,66498779112442267255906444),(2087,66196547657538609962229900),(2088,76472675473257231524511897),(2090,309512515282083774287235506198),(2091,1085494517749383337),(2092,702640713217089569),(2093,1008926173902356513),(2094,113643491624268673533354039),(2095,8154420235271450837128),(2096,74051171000361621890990112),(2097,1139536065151049873),(2098,1139540460647653546),(2099,1116992768381034553),(2100,74960116241692341310070841),(2101,37783396411919996394274845),(2102,1012665177679264895597375979554),(2103,810742502202245148),(2104,14630469679),(2105,123155771932705),(2106,111829881506892948957519927),(2107,9298244509318241558704),(2108,9298212975316300472413),(2109,623988277582909994478114914452),(2110,1670852505929695246),(2111,76473450479740095230066868),(2112,8670956114573656211590),(2113,1080947480969617441),(2114,711652310518341665),(2115,9150422813660022513722),(2116,1966295),(2117,9298275991627162722397),(2118,1134992874514653262),(2119,1085468127255675049),(2120,8855139800492855271457),(2121,9335137998015013806255),(2123,1058470170803527819),(2124,9298244509318174343337),(2125,1008908581313396769),(2126,76473450479740094089068732),(2127,8670987648018593210537),(2128,5903674262249538723979),(2129,986376289995858059),(2130,986388934446801043),(2131,86871619936289),(2132,626472622208528145703354466485),(2133,11585046203638290464813),(2134,5132063721132225703145775495020688),(2135,16107626670),(2136,67705712670180088998838368),(2137,74961702814824861019668632),(2138,614090803336724207551904940176),(2139,9150548933144977547322),(2140,8043618171438351753274),(2141,72846193360509896332935321),(2142,8892357587952800628889),(2143,8486484144393913065499),(2144,1139534415481405600),(2146,842273747645841542),(2147,1966310),(2148,8486466127797655748697),(2149,136355548954703),(2150,1085496717443719341),(2151,15436873824),(2152,16913318012),(2153,76473450461725696653500592),(2154,1035907084434268175),(2155,9298167937122211668057),(2156,128658297012282),(2157,86871082909729),(2158,26297162157915291007500302),(2159,8486484127351483146333),(2160,1094495670428688586),(2161,11584825526706189361181),(2162,37781108803955435071840270),(2163,1085463728873414795),(2164,74961665921321318558793817),(2165,9150666047630171045977),(2166,9150301219222755262584),(2167,13023964301730452537376),(2168,123155906789409),(2169,648571676950536217),(2170,1085494517279613073),(2171,9150422813657874776121),(2172,981886983951990811),(2173,86871284777103),(2174,842260551761551505),(2176,6936818045460759527558),(2177,1116992773749678110),(2178,123155504037921),(2179,65289927079803932852248712),(2180,55616380669045303061651592),(2181,1139543212648112304),(2182,12483747926),(2183,1117024661197946937),(2184,851282595698516124),(2185,1058470171944280203),(2186,56825306493165181198278796),(2187,8670811988390866796691),(2188,76473450479738993235148974),(2189,5829828728713110102049),(2190,9335169515515353694236),(2191,9150427321111833264248),(2192,8043428983966091452445),(2193,433326771706860244160326934561),(2194,824246153520562329),(2195,15705358510),(2196,9335079445721964552407),(2197,1966309),(2198,96723215973969593341706272),(2199,106394327247843223807918159),(2200,856730677555863145197710762062),(2201,6899875013319594303622),(2202,1053941280395296847),(2203,8892168412026620747834),(2204,1022419930287661190),(2205,1013413282802032797),(2206,842269349062525062),(2207,96720965439677298989531168),(2208,10551893430268634284049),(2209,1013428676904345745),(2211,72846082639478968474411041),(2212,8855446047466539458593),(2213,8264961087019841667105),(2214,76473708761182573486997692),(2215,47755447819081320650424334),(2216,1292580927314640918),(2217,529893348768457662137108791310),(2218,8486340029207381065789),(2219,37781330205429360616488985),(2220,11621863147636018077725),(2221,66496823744058005491163275),(2222,309512515282083774287235506190),(2223,1085491219214500000),(2224,564565645203929936007949082760),(2225,10551803340134145040398),(2228,1135026959375114318),(2231,16242311282),(2232,284752505349182113926925770781),(2233,64987511238522682488291475),(2234,12765664862997775466522),(2235,132503030800430),(2236,8929070911222122463402),(2237,8855274888140710928435),(2238,819738700904136727),(2239,9335169527061703041229),(2240,8412728728488221335697),(2241,1139534415279661201),(2242,11437499272096353927190),(2243,9335079445721628532881),(2244,1058448727910498350),(2245,716158662482206859),(2246,1139534415279677597),(2247,72846193157824270782791822),(2248,626470808782878218963889397921),(2249,136351656296505),(2250,131957167448235),(2251,702604427185627167),(2252,8892389116445774422183),(2253,96722736381093845670297617),(2254,284753715308100463677694885914),(2255,15235211379),(2256,777502515926371432365142917146),(2257,1135009371148230714),(2258,65287861012938631364616327),(2259,8276094665860160089353458796740640),(2260,52174349017582079009859655311515041832),(2262,1013406134097363089),(2263,1013410532143874201),(2264,9187298300608306823336),(2265,7890565457472423925014783756255249),(2266,614091105937131996633853861981),(2267,72846193360509346443264160),(2271,1139543211641364653),(2272,547234786147519752868272906376),(2273,788217906391654539),(2275,1058448728514551943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522334 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5868bf8d0f0f19 0x7ac3c4818f081a 0x545028ef11432 0x18ac75a87dc83d7) (w 0x23ec0f5831304f6 0x46c03a81711932 0x10643dd877100e6 0x3bc437b8a3b0752)) (q (w 0xf94067897322de 0xd942044075934e 0x281404781f303d7 0x5c477882b5002a) (w 0x263c06782ab06d6 0x3b3c119888a84df 0x27d44e888d7012e 0x23ec42d818902ea))) (q (q (w 0x1dc408d8a1904de 0x28ec1d484190f76 0x25cc00a8a050dee 0xdac0b889a707ca) (w 0x33c8b780750556 0x7aa137c073131e 0xd400a8a05044e 0x22c42d80ad1116)) (q (w 0xaf41b5817104de 0x1d9403a82ab056a 0x1efc3b887a314b2 0x28ec1d484190f76) (w 0x33c77882f10dee 0x45bc34d811b0c2e 0x269c1f28073131e 0x1aca01ac70512e6)))) (q (q (q (w 0x19c41778fb7010a 0x1d654982b5065a 0x21635786230cb9 0x1e2408c8b210d55) (w 0x216442d83910e4e 0x1eec3de87710f46 0x2143328b290832 0x9a413c808b12e6)) (q (w 0x46c067830b061e 0x235c4c78a3d07e2 0x2864261801f134e 0x3bc401a916f00e6) (w 0x305c13f8abe810b 0x5c40c089f5153e 0x28f400f808505a2 0x45bc0678a190986))) (q (q (w 0x1cc4c78015140a 0x7ca042c8d7006a 0x5c40ba88fb06ca 0x3bc4155830506d6) (w 0x1ca20f5c98f019e 0x45fc6878e990bda 0x286400f86f71a0e 0x2141988e0700e6)) (q (w 0x28148b7803500ea 0x58200fcef1002a 0x17ec2be41618dee 0x1aa44e889f50302) (w 0x17d42fc8595182e 0x545028a19157e 0x57c19f8e6684df 0x22c41e18125071e))))) (q (q (q (q (w 0x1c54318895118ae 0xea4137853b0dda 0x1c1437b89731476 0x1fe43d1898f0236) (w 0x1efc3b28a590f76 0x2cec06783150836 0xcc470381eb134e 0x235c042803500ea)) (q (w 0x28148b7801f02c2 0x1cc50c8ef1002a 0x9fc55f8d8e803f 0x3d5415a812280eb) (w 0x17d4219851f09be 0x286403a894b0bee 0x54502916f1de2 0xe3a042c01f006a))) (q (q (w 0x1d940af8c4b1dae 0x1efc09285490f46 0xf0c6b68a3b0f76 0x1bdc1f68b2f12e6) (w 0xcb44d38e070e0a 0x28f404283150662 0x46c0678ef102c2 0x22c401a8073131e)) (q (w 0x45bc50c801f13b2 0xdb2042c015140a 0x33c38286f705aa 0x28644ec811b0a52) (w 0x222c11388fb22de 0x7c04289a70466 0xe208dc015140a 0xed44b984191496)))) (q (q (q (w 0xfb437b8a3b0e0a 0x46c18a84c3147a 0x8cc47d888b134e 0x27644588085044e) (w 0x1cc4c78035003e 0x28140678a1922de 0x35ba00ace9b002a 0x3f4a00fc171067e)) (q (w 0x5477640358d4e 0xe61018d00802b 0x22ba039c1811185 0x33e45080858d12) (w 0x407a08dc8a9170a 0x1994695412392a2 0x1c3c42388590e42 0x156c29d81230c62))) (q (q (w 0x155408d88a9181e 0x21b4455411b819e 0x1c14896889c8247 0x21443e281f9062a) (w 0x339c45a86d30e1e 0x14ec45e86fd002a 0x18c42ae88b30ab6 0x303c33786b312a2)) (q (w 0x48c4548555170a 0x54369811a83d7 0x165456a88b50dfe 0x22cc454855b03d6) (w 0x407445080850aba 0x1c0c091411b9142 0x1f1c614857483d7 0x1d4424b426f8cda)))))) (q (q (q (q (q (w 0x407a13cc3490f56 0x22a4612878d1a1e 0xb468118896856b 0x225473a8333019d) (w 0x3e7405681f501f2 0x5216ac2d12386 0x63c12342ef8dfa 0x63c44a43298322)) (q (w 0x165c2cc8afe86cb 0x421416a889086d7 0xb560fc80d1114e 0x36e208ac11512a9) (w 0x521b6c1930806 0xbcc1e543918dea 0x52179c3491bb2 0xb5444e43958dfe))) (q (q (w 0xfc64a788708787 0x3c8a206cfbf1119 0x4944b84415827e 0x15244fb445f915e) (w 0x14c429984ed114a 0x229c0928f0288c3 0x117c53d8e1688c7 0x2e141c544839406)) (q (w 0x44a445e438b8b96 0x134c3c644978f1a 0x2b5485d44c78b76 0x7aa264c4310f1a) (w 0x185482544d3823e 0x14a62dd858c8a13 0x153e3598d191819 0x4c40c4907d20e9)))) (q (q (q (w 0x134e2698f508aeb 0x1cc22cbc6c30029 0x69c58444e989d2 0x16be5db84288b33) (w 0x36541ef84011e01 0x3f8c7738bd88b73 0xb4c3cb45fb851a 0x10442d183630e4e)) (q (w 0x106c14585fb147e 0x1dc442c87bb227e 0x27dc86683e50ee6 0x22c79a8f0903c6) (w 0x290451b8d5f0666 0x24cc50d89a91082 0x236415d80b905e2 0x432a31bc17111fa))) (q (q (w 0x6344e98669949a 0xb8c557466f8576 0x36541f183df1e02 0x3c04396866f0576) (w 0x19a415d8d950b72 0x16e615d89d3031a 0x274c50e8d5b2195 0x281c11888d88cd3)) (q (w 0x14ec20d860507f2 0x1dc40b581650f76 0x82464981e31166 0x28dc74c89a9147e) (w 0x36dc8bc83750d12 0x1bf4334897518ea 0xc5419f82bb13a6 0x223447e91c71e12))))) (q (q (q (q (w 0x2c40558021031a 0x3fc7848813060e 0x1940b8808b07aa 0x82452740ff8b72) (w 0x43ec67283151352 0x19be058911e8cd3 0x3cd489986371cc1 0xaec03280ab0666)) (q (w 0x18de52185b90cde 0x22c31b86691119 0x3fc1ed83e502e2 0x16e433788fd0576) (w 0x3b2a2dccdb501ff 0x1f344d446378d0a 0xccc3828c5312ba 0x418c4d58b4b1686))) (q (q (w 0x7e485e899b09be 0x43c40fd8f7d069a 0x3d2400a8b071186 0x7fc6f78c908cd3) (w 0xa9c0b7466f960e 0x19c68cb8996854f 0x1242337c66f1fe5 0x3f72038c43100e2)) (q (w 0x315c25686b30666 0x3ff40ff8491228e 0x19bc26f81fb069a 0x2d0a343cf7d21e2) (w 0x315c25686b30666 0x7e426f84910bf2 0x7ec7be834d0cde 0x33fa1a6c68721e2)))) (q (q (q (w 0x201c3bd87ed161e 0x2d2a256c1311022 0x35bc019466f8e0a 0x49416a917c8d0f) (w 0xdbe1b78a728d3f 0x18c739806d2099 0x25e2355c4d50916 0x81443246698cd2)) (q (w 0x82444946c390d2 0x4372361c6c30436 0xfb41e646dd896e 0x67c24546eb8312) (w 0x3ef473185af1bce 0x14241aa8e991766 0xf6c21483311aaa 0x28341f28e1b1e12))) (q (q (w 0x39bc20d45af8576 0x1bb618a83330d52 0xcfc4b68f1f0725 0x24546b79117169a) (w 0x9a424582451d56 0x2f241858027177a 0x1c9c2ca86ed1e12 0x398c6f390d10cca)) (q (w 0x1f0c5d98d831b9e 0x16bc15d885f0f52 0xcc863868f1446 0x2a221c9c6930d2e) (w 0x379c5de848b1d56 0x2f240138f091cc6 0x22aa376c2bb0616 0x55c13f81cb02d6))))))) (q (q (q (q (q (q (w 0xe8c1c4829b1926 0xcfc3678e1312da 0x34346ca83591512 0x431c0ed8eab1ade) (w 0x9c0458f09141a 0x1bb479d830b1792 0x1a3c3498a230576 0x35ba0e5c6970066)) (q (w 0x1a4c51186ed0d96 0xe2634b80330d1e 0x9741d1c7011f71 0x44cc34185fb0822) (w 0x3c2486381cb0712 0xaec1858bc9004e 0x1a3c3498a230dda 0xe8a0e5c6970066))) (q (q (w 0x288c15d81cb04b6 0x1a5c019868f0d26 0x22120e5c1db0726 0xc54199841b0412) (w 0x1a5c01985af0396 0x1a3c3498a23218e 0x2ecc68541cb8f86 0x19b46838d470b8e)) (q (w 0x2cbc20d90d107ca 0x23d44428f5f0412 0xc541998331065a 0x431c0ed86970066) (w 0xf6434786931446 0xfb426190d08713 0x46a21c9d0c707ca 0xe8e14583490742)))) (q (q (q (w 0x79425d84b518a9 0x486090854514ce 0x9dc00e86fb0319 0x3c322a2c6970066) (w 0x1f141c445af865a 0x277c1ce881106a2 0x22147af84cb0772 0x5142d783330662)) (q (w 0x288c37d8a29003a 0x431c34b80330d1e 0x2d3486781211156 0x1f141d743518d26) (w 0x18144ef82951022 0xf6444283930996 0xc2c18882bb0156 0x742a1801106a2))) (q (q (w 0x248c50686fb1452 0xcc5a68a0b136a 0x1a4c51190cf0d2e 0xa5686785450d1e) (w 0xd4626587a71a01 0x33d21c4cb1f0029 0x522a2cbf922d2 0x1c0400a44fd89fa)) (q (w 0xd561aa80148bf7 0x1bc2300c6010029 0x1adc2ff46838d6e 0x1b1e36380148bff) (w 0x52367c6cf0029 0x1b2c00a46c98d92 0xd7e35b835e8d97 0x1402371c6e30029))))) (q (q (q (q (w 0x1b3400a45018d6e 0x1bb635b87088d9b 0x521aec6b706b9 0x1adc5f6435b86b6) (w 0x1bd635b8bb28de3 0x5237ec6b717b5 0x1adc68446ff9976 0x1c2665a80148e03)) (q (w 0x2132394c6b716b5 0x1adc551476f8d6e 0x1e0635b89008eef 0x372a3c1c6b71a45) (w 0x1adc28147898d6e 0x1e4e35b8f108a07 0x28823cdc6b71e35 0x397400a47a78d6e))) (q (q (w 0x1bbe35b86ee8fbb 0x31d23fbc6b71a65 0x1adc85648098d6e 0x20ae35b90a8902f) (w 0x13ba418c6b71291 0x1adc4a344ef8d6e 0x170e35b85c29083 0x2fe2423d0e10029)) (q (w 0x1adc8bf484d8d6e 0xd661ac801490b7 0x375228ac6b70a29 0x1adc8bc48658d6e) (w 0x21b635b919090d3 0x18b2445c6b71b6d 0x1adc2f0462d8d6e 0x19f635b867c8bc3)))) (q (q (q (w 0x14723aec6b70eb9 0x1adc66c451d8d6e 0x225e35b8e369123 0x52458c6b71bc1) (w 0x1adc8d045078a0e 0x238635b8f2e91af 0x5247acf490029 0x1adc7dd48fb9512)) (q (w 0x24be35b8ee89203 0x118a0b0c6b702c1 0x351c00a44638d6e 0x13a62748014928f) (w 0x151200ac34d0029 0x40bc43a434d8d6e 0x1ade7ab84908a8b 0x2c724a4ca7f1319))) (q (q (w 0x87c87945718ae2 0x180c7308e14929f 0x393c0d480030e06 0x25ce347891292a3) (w 0x92c0d48e611c59 0x263e0d289510342 0x23ea4b9c95112e5 0x25cc40a82bb0eba)) (q (w 0x25ce1c3898f12a2 0x431c73d8bc31b81 0x24540e387030dea 0x269c3018e60934f) (w 0x263c1f18d411ba6 0x1c0c70a460392e6 0x25ca301c60312e7 0x180e1ca86030576)))))) (q (q (q (q (q (w 0x38524b9c3a919dd 0x18ee32589cd0c76 0x265c833884d0e21 0x26ee3838af0934f) (w 0x47438291171c29 0x263c4a886031376 0x2c5c0578af48c07 0x180e4c78603151a)) (q (w 0x2e197832b0015 0x344a195d1591041 0x2c524a8c003015e 0xc54567498f8322) (w 0x1e8c79c49bb8996 0x277e6d089d18f76 0x1cdc39a86771db1 0x150c4fb467784ca))) (q (q (w 0x40e43ea49e593d6 0x87c16a47d58b46 0x27fe5c690b093eb 0x2b9a10ecead0439) (w 0x345a502cc3909da 0x8444ae4a178b9a 0x288683188709433 0x144e2c485130edd)) (q (w 0x1c8a511c22b1ad9 0x16ce36987b70b66 0x12ae21c84ab18c1 0x147c6ef8a571b5d) (w 0x7c425584330aaa 0x16f45f385f7011e 0xc42047c227032a 0x147e13a832f015a)))) (q (q (q (w 0x174450cca19117d 0x289e44c871712ce 0x86410a8a2112cd 0x289c510c95d12d6) (w 0x17446d28966946b 0x2bc251dca35117e 0x28f68508ba1021a 0x29403c8df31ae5)) (q (w 0x3e7449d8a3d1d5a 0x24ee4b58d1b1aca 0x7b409f81c31741 0x70e4b58d1b1276) (w 0x7bc06b80791d59 0x70e01781c29277 0x70c51ed14b12b9 0x22fc2e88a3b10e2))) (q (q (w 0x70e0fc8a27146a 0x289e4b590631479 0x2a46b28eb315e1 0x3562061c0c3014a) (w 0x44451ac9610cf6 0x592520c96b1477 0x101c7568629053e 0x29040ec8955080a)) (q (w 0x7d2520c0c301aa 0x30c52080791d5a 0x1cd414f871a8187 0x71475691a502ca) (w 0x24ec03c8d65037e 0x30e06180db01ae 0x30c05280a90439 0x412482886288187))))) (q (q (q (q (w 0x30c01e80411aca 0x30e0e181f9144e 0x30e0618a21117d 0x70e0618a191131) (w 0x87c4b3802f2305 0x70c061889912ba 0x70e102895c8187 0x46320e2c0c3177d)) (q (w 0x25741108967005e 0x35fc0618871038a 0x3562061c0c310e2 0x258401785f909be) (w 0x259c10a887103f2 0x71645f895d0432 0x87662b91c10be5 0x28f238dc93b1479))) (q (q (w 0x24ee0fc81651d5a 0x87449d81bf0e35 0x25ac06b808100f2 0x3ab210ec1c503f2) (w 0x15a44ae914b12aa 0x7e44b5816f02ca 0x8747e28a3b038a 0x2bc210ec1c512d6)) (q (w 0x2bc238dc0a50152 0xbc0b7493b804a 0x29c6b3495583f2 0x4344b0802515e2) (w 0x87610e81c512aa 0x7e410e802f02d9 0x35c33d8f74843b 0xde4314495581aa)))) (q (q (q (w 0x7b45784a19853e 0x3ab40b3810d037e 0x71403c802f03f2 0x72473985f2837f) (w 0x27646ab41ed8222 0x25740df914b1443 0x3520dfc1c512d6 0x102c14f819b1276)) (q (w 0x76407c83790c52 0x32ac2e58b6d03a2 0x71406181f912d6 0x452c7d78eac83b3) (w 0x58c0df81c503b2 0x286406e41d9843a 0x32ac739911516da 0x3ab4578914b01f2))) (q (q (w 0x58c0e281f912d6 0x8740df895d03b2 0x24ec0538d689277 0xb8c4aa493b804a) (w 0x4fc6b291c3222a 0x35c739914b1d5a 0x25740ec893b01aa 0x7140fc896b02c6)) (q (w 0x35a0b1c1bf043a 0x4440df896b146a 0xbc0fc816302ce 0xa7c06e41d9838a) (w 0x452c6558e730782 0x8744b581d90e36 0x434088837b037e 0xbc0fc816302ce)))))))) (q (q (q (q (q (q (q (w 0x35a20b1c95d038a 0x6fe4ae914b015a 0x6fc6c7802f0be5 0x7140fc896b018a) (w 0xf02062c1630086 0x3f140e241bf86f2 0x3342f541d992d6 0x3360218d8f0102)) (q (w 0x25748a58d6503e5 0x58c01e81c503f2 0x259a062c1d9018a 0x25ac4ae82211442) (w 0x3160628871038a 0x20462b81ed02cd 0x7666be887082c7 0x70e06281c31131))) (q (q (w 0x70c471831b03b1 0x31444c81c512d6 0x1c5c4b341c3805e 0x31606288990386) (w 0xbc0e1c2331f85 0x31449841c592d6 0x172c5c28d5683b3 0x89c4b585f50bf2)) (q (w 0x1e644bb41ed805e 0x35b40ec83150832 0x3144b586f7225a 0x1bdc6b641d992ba) (w 0x25740ec895b2336 0x1a3c4b78d7b018a 0x25c44ec81c510e2 0x1dc43dd896b0d12)))) (q (q (q (w 0x27646cb87531a02 0x71443880c512d6 0x238c4b0868912e2 0xe5401b41c583da) (w 0x8c42af85f483b3 0x2fcc254873683db 0x167476e421d8806 0xb8c14e431ba04a)) (q (w 0x1512254c5070fba 0x3f3c65691930996 0x2bf41a545458a86 0x1ab43188545133a) (w 0x3f3c1d48b428a8b 0xdc7cf8f6b072e 0xcc39986d1072a 0x346419a832d05c6))) (q (q (w 0x171c2ca8679070e 0x17ae1318af70b76 0x258a38bc2ef12c5 0x17ac39b871b85c6) (w 0x3a446da47998cf2 0xe5c42380371f92 0x19ec5c28dbd0c62 0x34643e486af097e)) (q (w 0xb7436887990712 0x1cdc63b8c4305c6 0x1c2413183870bd6 0x19e413184a90cf2) (w 0x137419a86b08953 0xcc34b89428bd7 0x3464356832d0ad2 0x19e41318af70c82))))) (q (q (q (q (w 0xb7437a8c7a8e13 0x19e438487372006 0x1c6c3c947098952 0x105a38dc4a90e12) (w 0xcc15683a905e6 0x1d441e587ab0f8a 0xb7438c42ad8692 0x1c6c17186790d5e)) (q (w 0x1e6625487090f26 0xa741d48c1d1885 0xab47fa88511462 0x10041f282630f32) (w 0xb8c33c86af0c62 0x3de425487090f26 0x1c243c984011b42 0x35b4750429d8952))) (q (q (w 0x1e6634b9072855b 0x1abc14e86210cb9 0x1e4c17182dd0e36 0xa7633c84a90e12) (w 0x36846eb8b771e71 0xdc0b48119204a 0x96c1c382610782 0x211469a89d68953)) (q (w 0x3ce43d487a30fe6 0x12a484d8eaf0d3e 0x12a61c3803703f2 0x1a7e33c84771a31) (w 0x12a2384c40719f1 0x7e4131878d053a 0x1e4c38487008953 0x1c2614e842f0cf2)))) (q (q (q (w 0x103c1cb84d719a5 0x98c13086830872 0x327446c44d78cf2 0x3ddc80a471b9352) (w 0x103c1cb90f1108f 0x135c29185250e76 0x1e3433c84a90e12 0x211a254c1f904c6)) (q (w 0x2b416f44d78e76 0x36ec6b88f7719d2 0x43c419a8f730066 0x19e412d840f072e) (w 0x1b440fc82630f1a 0x1e4a16fc69f0952 0xb8c3c9440f880e 0x285c21c84730d62))) (q (q (w 0x19e413185690a36 0x15a65c285728953 0x135e1cb84d721e1 0x315c7bc8c690569) (w 0x15a421984d709be 0x1ce417186af0f92 0xb7c37e840f0952 0x7e433c826304c2)) (q (w 0x98420086ee856b 0x12a63cc803285bf 0x188c687830d0f1a 0x258c32e8ed11942) (w 0xb745b087c91c8e 0xad43c9840705c6 0xb7c0fc829d04c6 0x3ddc25442b58cf2)))))) (q (q (q (q (q (w 0xb741cb90f109af 0xcb47e54569880e 0x1a7e66a89a88ae7 0x19e42a785731f4d) (w 0x98c2618e148e13 0x40f45e88709066a 0xa741318709066a 0x19e439986e30e6e)) (q (w 0x173421c4709856a 0x255c5a88e148e77 0x1b8c3848b850e76 0x19e413187370e66) (w 0x1aca384c2b503f2 0xb8c38b4847970a 0xad615a87090e2f 0x7e413184970ad1))) (q (q (w 0x15a43c983948ad3 0x197489342b5856a 0xbbc2cb832d0fb6 0x9843c987330a9e) (w 0x15a633c826304b6 0xea42cbcd711685 0x132438d839721e2 0x300420381f904c6)) (q (w 0x260a15ac569056a 0x13264bc88c10432 0xb7420384d7072d 0xc94591856a89af) (w 0x135c878456983f2 0xad413184070ad2 0x130c7468e1489af 0x98c1cb83350ad7)))) (q (q (q (w 0x1c2633c82b509ae 0x19e410086410bd5 0x17ae70780328403 0x7540c8869104ae) (w 0x20c5dd41d5958e 0x31f47d581d505ca 0x80454381f90cf2 0x250c2b9856a8107)) (q (w 0x20e04185d50ac2 0x19e4131821f0786 0x75615a870909ae 0x98c2b5832d1685) (w 0xad433c84d703aa 0x267404180d083ab 0x98c384820103aa 0x15a415a867909ae))) (q (q (w 0x3852041c263056a 0x38520eacc7d0dee 0x19e43ee86f51a16 0x75414e86f7080e) (w 0xcb401941d5881e 0xad623b85be8403 0x1f6c01983892021 0x98415a84c3065a)) (q (w 0x101c0ea826304b6 0xaa40b541d58cf2 0x214438a8db48553 0x20bc1f5804e856b) (w 0x234c4d1898b0302 0xcb47fa42e593e2 0x96c1588fb8880f 0x3d1c70d8032881f))))) (q (q (q (q (w 0x11de4c48e3f0802 0xcb473d840f21b1 0xe1c23b86950066 0x39ec70a44778dea) (w 0x1aba26bc6950066 0xc542a98a290c76 0x106c1d083a50752 0x1eb441c87bb105e)) (q (w 0x282c1f58beb0f62 0x42fc46889a11246 0x19e4163871f09ae 0x1bd414e81d50106) (w 0x266a163c4770692 0x179c4c1407380e6 0x1b44398859521a6 0x1f0c52c8ab90e22))) (q (q (w 0x20fc4bc84190f7e 0x11de35786311322 0x2fac2f38ff713d5 0x1eec3e187ad1572) (w 0x179c0c0805a89af 0x10643b4899b1186 0x6044fb405b89ae 0x1cc7bd83a909af)) (q (w 0x179c408875117d6 0x434c1c3805b15fa 0x1f2425f84770b2a 0xb7c3c983e505c6) (w 0xb1c14e81d50dee 0xe1c13186790106 0xb7e65c871080b7 0x11de8c989d3132e)))) (q (q (q (w 0x1a5c2a9c7190065 0x1abc31882dd08ee 0x1bdc3c983e505c6 0xe1c33c8083058e) (w 0x16e02d8c430da2 0x2362163c3a905bd 0x135e16382df89ae 0x141c13f86931285)) (q (w 0x36d41638f7884ff 0xe2435786310106 0x19e44b1854f05ba 0xe2602d839100b6) (w 0x11dc83885451a85 0x1ab43188033078e 0x165419683350106 0x129c1ca80370942))) (q (q (w 0x14842ec805b0fba 0xb8c39b829d0e66 0xe1c0ea86790712 0x141c26b80728a0f) (w 0x1f7404186ad0c62 0x14842ec84a700b6 0x1cdc0ea829d0e66 0xe2633c838905c6)) (q (w 0x26441718cbf058d 0x20c33c91bf0e6e 0xb1c2038cbe89af 0x28c2203c9911316) (w 0x1ab43188ff5058e 0x14842ec84a71c36 0x19e420384010e66 0x135c0ea8083053a))))))) (q (q (q (q (q (q (w 0x1c5c74c44078712 0x101c25085d90dc6 0x16c0ea829d09ae 0x128480444078712) (w 0x386c39985210bb2 0x101c4bc84010e6e 0xe240ea829d0cf2 0xb8c13f8988880f)) (q (w 0x101c3ee90030802 0x9fe02d86790712 0x9fc36887171945 0x9fe02d839100b6) (w 0x2d4456a438981d6 0x2e1413f838904c6 0x9fc33c86ff04c6 0xb8c423438980b6))) (q (q (w 0x1bfc13183890e6e 0x9fe02d827f0cf2 0x2b545c28bef01d5 0x1cdc399852104c6) (w 0xe2633c827f07ca 0xcb42508ff5172d 0x14842ec84a70d66 0x1cdc14e83890e66)) (q (w 0x9fc1f287dd03aa 0x28c2203c05b0cf2 0xdc5ae8ff51f9e 0x101c2ca8387072a) (w 0x128425386b3065a 0x1b4429083890bb2 0xf9439b87330fba 0x20c0ea805b04fe)))) (q (q (q (w 0x417a02dc679053a 0x20e291816918d6 0x7561c78f970719 0x10144a387771c29) (w 0x1a947cc8b3484ff 0x9fc1c6c66d0713 0x346c2e9867b0b8e 0x2f4213fca8701c2)) (q (w 0x2a1c202827f071a 0x1fc06e427f81c2 0xcdc3224335866a 0x10c13f8335001a) (w 0x3841038d1b0cf6 0x43c42e981f9150e 0x2e3c5a486a484ff 0x3dca1c6c20d150e))) (q (q (w 0x40a455844078f8e 0x3874087840702de 0xe3419983370066 0x81c0218335041a) (w 0xe360fc90f1150e 0x1e40b38147123d 0x1d840da44078392 0x43c1bd81cf028e)) (q (w 0x37cc19b8f53080a 0xcd42e384071bfe 0xe340fc82070086 0x9fc21c8a870cf6) (w 0x6d687885d30baa 0x2ac40ab86a71f0d 0x3d4c682837b1daa 0x10c19a827f066e))))) (q (q (q (q (w 0x247a0abc1f921e2 0x72403c8167004a 0x6d40ab8dff01b6 0xe34103804303f2) (w 0x9fc21c8a870cf6 0x55e87885d30baa 0x1f1c5ac833316b9 0x10e433d838d02ae)) (q (w 0x43c42ea85d3150e 0x2a1c1998ff482af 0x10e45ac87c711ee 0x55c87885d30baa) (w 0x39c443d80b6836b 0x37406d81c900f2 0x3b548158ab0816f 0x2dc1998e890066))) (q (q (w 0x81c33d8043036a 0x10e413f81f9150e 0x43c42e985d502ae 0x43d401940b781c2) (w 0x1a2434b8a0301b7 0x10e406889c5219e 0x1dda0abc9fd133a 0x1a3c84189a30cf6)) (q (w 0x6d64cf89970d12 0x174c2ea89f502ad 0x6d44a741578ba2 0x55c4cf899d0872) (w 0x171c2e985d10786 0x2e3448741578baa 0x3f2a0dace491f5e 0x87c74f41cfa386)))) (q (q (q (w 0x9fc777899c84ff 0x7c5a1427f8786 0x2c941c7857b1ef2 0x1fd43f789790f56) (w 0x45f46b68999164e 0xd04276866f0186 0x450c29d8c15181e 0x2b2454d820f10ea)) (q (w 0x1c7c4cf88c3113a 0x17342ef81fb0b2a 0x7e0ab827f0b76 0x30e4548211119d) (w 0x7ca19ac0ad1fb9 0x17e68a80d700be 0x2b419a821105a1 0x11d473981f900be))) (q (q (w 0x9fc0fd80c3230e 0x7c0618ad516e2 0x55c13f85c90b9a 0x1d7465381f2803f) (w 0x17e0d287891b02 0x1cec553841504a9 0x30e2e481f904be 0x38747ae821520dd)) (q (w 0x3bdc1af805e82af 0x7e461880c3034a 0x17e0ab8397003e 0x1024168cd9d1cbd) (w 0x4e45a381f0866b 0x1a0c19a80c3071b 0xc7402f8299077e 0x1cec2b68431008a)))))) (q (q (q (q (q (w 0x7c0fc815704be 0x3e8a022c3970b92 0xb4402fc27d1c4a 0x97419e81bf1cbe) (w 0x97402f40c384b2 0xdfc72f82d104b2 0x97419e80c31d7a 0xe0c75e405f84b2)) (q (w 0x17a061c25d06fa 0x30c0a081390862 0x2a9c238837b027e 0x1724132873b0ada) (w 0x7e400f8397008a 0xdec09f80c3077a 0x2a9c23781f908e2 0x1724132873b0ada))) (q (q (w 0x11600f8397008a 0x17e130838d04ad 0x2bca061c0050829 0x1b9480b8033015e) (w 0x24791814116da 0x11c418e80c300be 0x1cec2b68aa70862 0x7e4022826104c6)) (q (w 0x3df41cb85c9003e 0x223410a88d8808b 0x30e3978bde80bf 0xfd213ec5291ed9) (w 0x25a47bf8f211046 0x247a168c97512be 0xc7605780b11c3e 0x347a19ac37306b9)))) (q (q (q (w 0x1b4c42a437d935a 0x28fc56f89928707 0x1f821c6c977116a 0x1a5c4e189d3109a) (w 0x260c0928f38877b 0x6943c443f592ce 0x1c13d8e26880f 0x9c44874415800a)) (q (w 0x247c110890e84e3 0x4ac636446f801e 0x20e429990750266 0x1ec424084b70fe6) (w 0x13b41e8919d0f6a 0x1d3c41d44818692 0x263466088d48943 0x3f242a18db489af))) (q (q (w 0x14860568c788a0f 0x148e058827b0625 0x25c44a486a31fcd 0x1fd22a2c98d11aa) (w 0x21fc7e483a7201a 0x44144ce896708c6 0x1eac1fa454f806e 0xe9c23187f50a9e)) (q (w 0x229c01b8967133a 0x12cc69c887c87eb 0x1fb455c85e90996 0x118e20e87bb0f86) (w 0x153e148824b1cc1 0x281a2b4c5fd0c49 0xc2453b456b9f42 0x29a22b6c1a11a82))))) (q (q (q (q (w 0x101c122856d07fa 0x6846ca8f188ae7 0xaec6e782450c26 0x9d413d862b0ae6) (w 0x2f0a2b9c705080e 0x373a2dfc33d1fc6 0x20ca2e4d09f0186 0x1eec43186c109da)) (q (w 0x2c1c1d484170b9b 0x10cc38045d39b22 0x37e22ecc48b145e 0x18963e18ab90bca) (w 0x14ec312841b160d 0x14a42ca823b02d6 0x174c32a85d917be 0xcc415085c90bfa))) (q (q (w 0x7c40fc85bf053e 0xcfc6e280f50206 0x6846a08d6f07ca 0xaec6158315080e) (w 0x398207fc0ff015a 0x3fc124824b1c16 0x2c4c15d8a790a46 0x1c1408e86f7080e)) (q (w 0xcc453440ff8ae6 0xd4c71645bf939a 0x38b22e4c3fd07ba 0x2c489e45d38342) (w 0x189622889cc8bb3 0x3d1231dc5ff14e6 0x172431d868f0c4a 0x101c05885d30bfe)))) (q (q (q (w 0xff42df463b8e0a 0x19062b9831101fe 0x19e6580918f0fed 0x1724399802d0099) (w 0x17fc0fb83dd06ee 0x19dc353844c809b 0x1fe42bd85950e6e 0x107481287bb09da)) (q (w 0x6a42e98f790752 0xc542ff804d02e2 0x101c3208679139a 0x47407f863b0622) (w 0x1c1401b85730dee 0x18bc1998648809b 0xb412e8b7104fe 0x174c7bc8679027e))) (q (q (w 0x7cc0fa819307ae 0x17fc382840703f2 0x36d2016c3110626 0x3fc31d802d009a) (w 0x1c1401b85730dee 0x174c0fb402d8066 0x29a42ff8624809b 0x174c1ee8e2d06a6)) (q (w 0x2bc058830b0576 0x2ad46708e4a81ff 0xdde7148b111f16 0x1bdc1ef8d410b72) (w 0x3fc18a83050162 0x3d644d240ff805a 0xd3423186890b7e 0x3abc6b6858d07ea))))))))) (q (q (q (q (q (q (q (q (w 0x7e41138223038e 0x104448080fb03e2 0xc546ca83e30eba 0x6841bb43f5806e) (w 0x1c1437b85b907ea 0x2c4016830b062a 0x2e221bbc0ff015a 0x273473c8e6b0da6)) (q (w 0x105c1fac7bf14b2 0x1d43cf44078752 0x2dc464380d11dd6 0x7e40f88b0d01e2) (w 0x3441fa8e8481a3 0x3de41d484070c6e 0x1bdc08e85b90bb2 0xaec18283d70e0a))) (q (q (w 0xb407f83e506ee 0x3ffa068c0ad015e 0x3e9441a8eeb125a 0x38846ca836e81ff) (w 0x174a07fc0ff0ba6 0x3fc72a83df1cc2 0x2bc058862b0c4e 0xc1c1848275015a)) (q (w 0xc1e3ea8e7881ff 0x269c388847f1005 0x21743fc8a590af2 0x18c418387b710ae) (w 0x409483b86d309da 0xf947bc89cd1cf2 0xb407f80d08613 0x2dbc1848db481a3)))) (q (q (q (w 0x9ec02683d71aa6 0xc447628bc9061e 0x148c764404d87f6 0xaec53c8d811ffe) (w 0x148c6e640ff9ef2 0xc260d081a507ae 0x40943b18dad0a29 0x1ef442c87b7060e)) (q (w 0x35bc6da8e790836 0xdcc026831501fe 0x7e40fb83e507f6 0x13601b830903e6) (w 0x3c0477f8b391151 0xc4207fce1d0f4e 0xdbe14b82750b7e 0x10440ad822301fe))) (q (q (w 0xc240f981f9009a 0x373c89a404d87ca 0x3d1478a8eff0c26 0x314481240ff86de) (w 0x1af435d833f09da 0x1c4c22e8d028613 0x1f144228417134e 0x1934184883d10c6)) (q (w 0x273434d8f790cce 0x24446da8e790da6 0x38821b7c68f2326 0x18c43e28417062a) (w 0xdde3918b8110c2 0x2734347919306de 0x36d473c86d31ef2 0x27341bb8db486df))))) (q (q (q (q (w 0x358c28343779cf2 0x306c38988ad0a76 0x19aa1facdb50da6 0xc2416982670f42) (w 0x21143e28863082e 0x165424c83f510a2 0x36d436989cd0d36 0xb4c2a38d028613)) (q (w 0x296420b87130e22 0x1edc430885d0f8a 0x249c5cb83770612 0x1a6c369836f12de) (w 0x36d44e68e791ef2 0x912184c3630c2e 0x29e4678856d0a46 0xc2407f436f8576))) (q (q (w 0x3fe026836f006e 0xc2613d856d0489 0x40947e485070fe1 0x7e4111822b16be) (w 0x2c246ef8e550232 0xc2415c8b17034a 0x1c42184c36f006e 0x1fb452c853317f6)) (q (w 0xdde20e87bb0f7e 0x40921facbe91ad9 0xddc27384ed16de 0x7a62ff81f903d2) (w 0xdde59f868f1ff1 0x7cc1fa811903d1 0x1b4c1bb819303ee 0xc546da8e791ef2)))) (q (q (q (w 0xc2418983110572 0x29a20f4c36f006e 0x3fa184c9cd08a2 0xb4068804d03d2) (w 0xcc38286f7005b 0x2cdc60389aa809b 0x272465b8ee281ff 0x7a630984350c1e)) (q (w 0x98c7af86931391 0x2b8a1b7c26504be 0x1bdc1b743f58b76 0x10d634489c8880f) (w 0x2a5a231c70506dd 0x261c1a48a9107da 0x41a432e8dcf0556 0xbbc70e83391422))) (q (q (w 0x118c4b5836f0d1e 0x97c49c84070c1e 0x1ab426f826504c6 0x3bac18a86130c22) (w 0x10d621a8a151392 0xfd621a83f503d1 0x99420485c703d1 0x184c30a873304c6)) (q (w 0x1bdc14041e995c6 0x10d6131826504be 0x277434687031419 0x16541f2896b06d2) (w 0x100c467821915c6 0x27f430986150e66 0x97c0f48e1d07ea 0x10d450e826304ca)))))) (q (q (q (q (q (w 0x10d43828280886b 0xa06131826504be 0x28446e78fcb1391 0x184c30781e90502) (w 0x1e9c5628a6483d3 0x99487482ef0e0a 0x1ab425f825f04c6 0x287430986112256)) (q (w 0xdbc38183f513fa 0x2482140c1e9080e 0x32471a8faf1bca 0x88446788a91eba) (w 0x38740708d6b043e 0x43a43568eeb062a 0x27f430986112256 0x97c0f4893907ea))) (q (q (w 0x1c0c140826504c6 0xca064c36f0dee 0x16f474e40e19b9e 0xea42a186a083d3) (w 0x98e064906284bf 0x742132d11b123d 0x456a031c06300da 0x435c51f406d845e)) (q (w 0x3fe07f91a28503 0x18e0fc806321e1 0x470a1b7c6851029 0x1b4c14043f58446) (w 0x2592140c7110e2a 0xef44b389771b32 0x12143b743bda046 0x32421c44078866)))) (q (q (q (w 0x10e60648ad4886b 0x2bda231c0c914bd 0x324607447f8192 0x15b60648b84890b) (w 0x322b9c0c918ad 0x324003400d8192 0x15ee0648cd6800f 0x22f22dfc0c91a1d)) (q (w 0x32463f45c98192 0x1766064894a8ba7 0x1582307c0c91269 0x32468d45618192) (w 0x184e064882c8c23 0x39ca30ac0c91b65 0x32474b46258192 0x18ee0648e2e8c6f))) (q (q (w 0x384a320c0c91c89 0x32478b46498192 0x124606484908c9b 0x3d0a333c0c91f89) (w 0x32409a466b8192 0x1860648060826b 0x3c4a33cc0c9182d 0x3246c746838192)) (q (w 0x19ee064867a8dc7 0x4272372c0c91dfd 0x3248c347098192 0x1c6606491808e2f) (w 0x3c9a38dc0c90f19 0x324373473b8192 0x1d3e064886c8dcf 0x3b4a3b0c0c913b1))))) (q (q (q (q (w 0x32476747638192 0x1dbe06487da8ed3 0x38a3c6c0c91811 0x32457d40e38192) (w 0x1e7e0648c3a8f27 0x356a3d0c0c91235 0x32428e47a78192 0x1f2606488908a3b)) (q (w 0x325a3eac0c91d81 0x32465547db8192 0x1fc60648d548fbb 0x41fa270c0c909c1) (w 0x32460947f78192 0x20b606490bc9007 0xd1a060c0c90181 0x32449743478192))) (q (q (w 0x211e06491b6906b 0x125a192c0c90649 0x32435b44978192 0xe4e06483928d6f) (w 0x131a038c0c900e1 0x3240b044c78192 0x1d6064807482c3 0x130a355c0c90d55)) (q (w 0x3241c544c38192 0x2e064800a8717 0x23a255c0c90955 0x324066408f8192) (w 0x58e0648162819b 0x45820e1c0c90385 0x32460248558192 0x326064841490db)))) (q (q (q (w 0x32ca20ac1250a4d 0x109c2cf452795fa 0x1a3c4d6459f884a 0x2076144881c90f7) (w 0x74a43ec20d1329 0x25ea448c60f0332 0x1dec1998c631792 0x22c04b87f510ee)) (q (w 0x10840988d451fca 0xccc8af4899884a 0x22a626f8233114f 0x351445ec703135d) (w 0x21dc04b8203119f 0x10843b0889f1152 0x7f446748a9884a 0x7f62128421012e))) (q (q (w 0x5c433c84f70b19 0x226458d89b1135e 0x265444f83f913b6 0x7e411a8ea5137e) (w 0x457c7db86b50c6a 0x21dc26f833321ea 0x109445488c503fa 0x130a0fec87b136e)) (q (w 0x1074742831507ca 0x28c16348998752 0x442c31883e50c22 0x28e33686af0986) (w 0x109e212842717a5 0xccc5e482ef12f6 0x22c04b883710ee 0x4c47f28d450fde))))))) (q (q (q (q (q (q (w 0x26cc43e8703135e 0x26dc212842103fa 0x26b20fec9ad10f6 0x7f60fe89410d2e) (w 0x23144d885951aa1 0x8ac3b0882d1ac6 0x1bdc4de4877884a 0x227c43b89b30a86)) (q (w 0x14b47f2853b024a 0x7f447484250842 0x109c41d87ff0fe6 0x1e0a213c8bd05de) (w 0x26fc33685bf142e 0x14b43f788370b3e 0x26f421284210a76 0x8644d94877935e))) (q (q (w 0x13bc2dd8899118a 0x1cfc3fa89b10f8a 0x109421184210a5a 0x26544d786f7137a) (w 0x109c4bd82ef0e06 0x109e2ca887b136e 0x227c4d9822b02c1 0x2fda0b0c5490a86)) (q (w 0x109c3f68bcd108a 0x26541d481610a5a 0x1bdc4de84250842 0x23a41778703135e) (w 0x58643d89b703fa 0x165441685791361 0x150c4d98d630456 0x227c3f987ff0a5a)))) (q (q (q (w 0x26fc2cf83831076 0x26f44d7887702c2 0x108c21086f70e06 0xbbc43d89b7084a) (w 0x26b20b0c1fd11d2 0x5860b089b50d26 0x7f62dd86cd0b19 0x5844dc86891359)) (q (w 0x16ec3e3863682c3 0xcc41884421885e 0x10962ca85e28847 0x257c34987051369) (w 0x438a0b0c9ad02c2 0x3e540f2442787d6 0x13be3e2877b083a 0x444c7f081ab0489))) (q (q (w 0x1d84272452d84ee 0x309c131821d0bee 0x61c0f1421d8ba2 0xfec763459f8136) (w 0x9d613a84228bc7 0x2212211c67b0d65 0xf6a366c9cb2282 0x1b5c681461f8c3e)) (q (w 0x26aa39fc7150e26 0x18942f947c7841a 0x21ee10289aa90ef 0x300a43ec58517c1) (w 0x22c48987b91b9a 0x29e414b8282913f 0x1946328835e8507 0xa5c5f28d950dc9))))) (q (q (q (q (w 0x161439b42978576 0x7ec27086c29153 0x96c7a548bd840e 0x21d410188e6918b) (w 0x431a467c6c3113a 0x395a474d01122ee 0x63c004800512b2 0x21ec47f48f78292)) (q (w 0x246e108882e90f7 0x26321e2c21b0789 0x26944b88a37194a 0x89469b49219472) (w 0x24be6858d06925b 0x2c0a094c5ad0251 0x1fda498c5e9095a 0x5c414b47f7925e))) (q (q (w 0x24d667f8c990116 0x5a249cc2051349 0x157c1189107054a 0xadc40442a5821a) (w 0x1d1c414493b87fe 0x5c249805505b2 0x15f40dd872701d2 0x1dac42c81e119d6)) (q (w 0x1eec3de87710ff2 0x2c6a02ac1610b46 0x3a647c89a51292 0x1eec64c8e851729) (w 0x109c3da87ad0ef2 0x5c44d289491922 0x66446a81a311f2 0x6ac4c683490c2e)))) (q (q (q (w 0xbbc863449392e2 0x431c38284929053 0x32444d244939052 0x250e6658a389283) (w 0x24841b48ccb1291 0x20443e28971134a 0x1654490ca371df2 0x252e638901a928f)) (q (w 0x1c4a412c8250c71 0x443c389495594da 0x278c09088ae92af 0x2482090ca03041a) (w 0x16342ca90c70dee 0x24860fc822b1406 0x163450185950415 0x25c8728a390a52))) (q (q (w 0x235449088f91bee 0x7e444489cf131a 0xc7c1918fcc8417 0xfb4552900506a2) (w 0x26945018131012e 0x332c11888f91472 0x2e4c0fc820b0446 0x284c49580051112)) (q (w 0x25c44e7898d0926 0x279c46a420b82c2 0x279a117c1f9045e 0x10c44888d51282) (w 0x3d419f822f02ca 0x23e400280091b8a 0x25044a38a02845f 0x332c131858d0ae2)))))) (q (q (q (q (q (w 0x4c41178a390c2a 0x124c1058c7111f2 0x246e280f5067e 0x25c44c68103000a) (w 0xdc41b1825d066a 0x14dc80d882906ba 0x3614897420b93c6 0x246c46a85bd1406)) (q (w 0x163455c87bb0b2a 0xe9c1c787a90f46 0x124c4b8845f134a 0x273c4c68103067e) (w 0x14dc10588af13c6 0x814457420ba112 0x8340f48a02845f 0x7e40f888f91282))) (q (q (w 0x96c8d88a3686a3 0x23542088dc312e6 0x269451c89710b2a 0x1e3409088f886bb) (w 0x24ec0e38f3b01a2 0x3e9437a835d03d2 0x30dc17882970852 0x20a480d89a506a2)) (q (w 0xd5c1a98bdf01ea 0x82c8448b6f139e 0x140048dc50206 0x245b791950926) (w 0x34610584930206 0xda432e8bd5146d 0x10a415d83e50e5e 0x280c4d282192036)))) (q (q (q (w 0x344665852911aa 0xd5c4b88bdf0b2a 0x124c081800916de 0x34684489e30416) (w 0x3d672986970d0d 0x28da090c44711f1 0x8145ee420b8f36 0x3a21a8c3a7023e)) (q (w 0x124c07a40e99bee 0x58a068c0d1139e 0x12942c740cd819a 0x74c0e882e9019a) (w 0x33608682310b7a 0x1dcc3d784271349 0x23e446a894118c6 0x16f43c280cc82c7))) (q (q (w 0x3444c6849302c6 0x222404b8c92819b 0x273c3b48233134a 0x22bc07489710692) (w 0x25c41a48131019a 0x3444c684930a6e 0x3364f188f91052 0x163420384fb0869)) (q (w 0x1bdc87540e98c1e 0x12d44984163a18e 0x4c4533820d03ca 0x12d4816853083a3) (w 0x7444d242e98966 0x278c47c89cf02c6 0x1632066c0cd1406 0x14c427384b3084a))))) (q (q (q (q (w 0x14dc4b841638a5e 0x33684480cd03a3 0x24e0b080931771 0x117c1abc70313c5) (w 0x89c528435da18e 0x106416784550e7e 0x30bc51b912d0dce 0x7e45ee8a390dee)) (q (w 0x273486384931256 0x211406689cf0d26 0x1e8c3dd891b11aa 0x20a40ac835d1e72) (w 0x3444c68971074e 0x3f45ee894286e3 0xdc47ce81f1190e 0x1e8c3dd891b11aa))) (q (q (w 0x5641d3835d1e72 0x3444c688290926 0x25c406690170066 0xdc64e8882e86bb) (w 0x169a203c6f7221d 0x17a42f3817d0a82 0x4cc3d68ab917d6 0x20bc1b887bb0f86)) (q (w 0x278c50184cd080e 0x7e411588d51292 0x38442908fb10e06 0x25c41ae88af0272) (w 0x124c509892b01be 0x431c41480d1131a 0x269406690170066 0x1512066c53702c2)))) (q (q (q (w 0x8ac46a8a030302 0x4e40f883c70446 0x3344f989e309da 0x179c4a584ce81a3) (w 0x23544d28a7b0432 0x280c11581f086bb 0x2da409c80cd06ba 0xbbc512435d8272)) (q (w 0x273a1e3c9cf0d26 0x29ec2bc8407896e 0x2c3461882231406 0x13b40688533131a) (w 0x201c3f687f9078e 0x278c06689f306ba 0x1d2429e8d3881a3 0x15e40bf84b708fa))) (q (q (w 0x1fb43fc84ed1656 0x29ec2f38807078e 0x8ac46a8a03099a 0x273c0f881f90446) (w 0x344099901b18e2 0x284c49580df13c6 0x25c409c80cd13e6 0x34629b908902c2)) (q (w 0x431c4e687c905dd 0x28e4501822b0bea 0x27cc2ca85a314f6 0x3440c788d5019a) (w 0x20e42b486c082ff 0x2cac27682ab0ffa 0x273c4f9892b0902 0xbbc1ab81610692)))))))) (q (q (q (q (q (q (w 0x431c4e6900b0d26 0x35dc4c681710012 0x25c406880cd000a 0x3464e7817f0a6e) (w 0x2acc33f846b0a71 0x8947ce417f8abe 0x3c1c382845e86af 0x431c0198357099a)) (q (w 0x278c2ef88af202e 0x27cc41480d12106 0xf121aec18f019a 0x17446d743c5874e) (w 0x1c2c1c18c251472 0x28da1e3c8af13c6 0x7c407883c70dee 0x34fc4b88009218e))) (q (q (w 0xd74501818f044e 0x278c06689f309da 0x406a078c0d11052 0x280c07883c7a35a) (w 0x406a078c18f06ba 0xd761e380f91516 0x361484885370905 0x278c068835d1406)) (q (w 0xd7607880cd1052 0x83c4d283a706e1 0x28da1e3c9711112 0xf1437b87bb1e66) (w 0x17321e2c0331492 0x3d48cd85fd067e 0x244e789cd1cc2 0x26941e283a7041e)))) (q (q (q (w 0x117c46a83c7131a 0x2224078853712e2 0x22bc41489e306ba 0x3d606689f301a2) (w 0x7441c38125078d 0xd7407a8d77131a 0x144f180f111aa 0x422441480d1115e)) (q (w 0x166c55e895281a3 0x3a145258cfe81e3 0xd7604b89ce81eb 0xf164c6890722ad) (w 0x25c04686531899 0x41d40f391750122 0x27cc495898d120e 0x1e6c4ab40918262))) (q (q (w 0x20dc4228091043a 0x1fbc3f6877b164a 0x123c2768ded0fea 0x15bc2b989e3146e) (w 0x27cc06f853b0abe 0x25c406888f9019a 0x222411888290a6e 0xa5c01940918cce)) (q (w 0x17bc34b90fb01bf 0x65c0f3c9cf01a2 0x3e0c3fd421d8cce 0x20a427686670b2a) (w 0x14dc4b8813113e6 0x34447c821d131a 0x24411885f5019a 0x10b42388762843b))))) (q (q (q (q (w 0x4f488382a5008e 0x199c048821d13c6 0x79a048c0050462 0x1fec598898d02e2) (w 0x14dc4b884d30b2a 0x24445788890406 0x278c27680d111f2 0x3344f988292112)) (q (w 0x14ec1ae8d3c83cf 0x42244f181e70bea 0x3344f988890406 0x23e404888af1052) (w 0x24d401941e781a2 0x23e480b89cd0407 0x24e447c8c39120e 0x14ec69a87f50ef6))) (q (q (w 0x25c406888f909a6 0x20a404888af0a6e 0x79c0e180cd13e6 0x87427089e2843b) (w 0x3e945aa41e783ce 0xf143818a250dea 0x25401980cd0e3e 0x34447c8971074e)) (q (w 0x10a464d867c843b 0x17440cb84030e6e 0x26344838cdc8463 0x15742f186fc852f) (w 0x65c2e8823119be 0xa9410e8a38854b 0x8cc44480950066 0x22bc4d283a7052e)))) (q (q (q (w 0x24426981e703f2 0x23e4414853712e2 0x4a10ec0cd01a2 0x2343e2877b0ece) (w 0x58469a8d3d0fea 0x23e401c89ce8027 0x1bdc541403981a2 0xe43b887bb1d06)) (q (w 0x2540198aeb146e 0x8cc44483a7052e 0x134c0f381f9134a 0x23e4414853712e2) (w 0x22bc06689f301a2 0xe610e89e30122 0xe429d82311471 0xa5c10e89e30026))) (q (q (w 0x22241d380950066 0x79c0fc8233134a 0x25c404888af09a6 0x284c49588290a6e) (w 0x34447c80cd13e6 0x45d420385328027 0x1dcc59289f309da 0x40ec0f0877515ca)) (q (w 0x34447c80cd0026 0x23684489e28073 0x34400989410072 0x4c098808c8027) (w 0x744009c0d111f2 0x4c42ab40399052 0x2364d28971221e 0x1d0a048c1610a7d)))))) (q (q (q (q (w 0x584000409582c2 0x7460b087468003 0x24920f3c1610e91 0x584215421d82c2) (w 0xa5e0b087d08463 0x1f4a152c16115fd 0x58439e435d82c2 0xf1e0b08740878b)) (q (w 0x18ca203c1611b11 0x58467d442582c2 0x10ae0b08f7e884f 0xb12223c1611f11) (w 0x5840c542c582c2 0x11560b0853c8317 0x469a235c1610eb1 0x5848d9447d82c2))) (q (q (w 0xdae0b0836a8903 0x404a0b0c1610b65 0x76c5404483836e 0x124e2ef89f4891f) (w 0xc9220fc86d083d 0x98449d43258716 0x1296720872c8717 0x385225bd1990b5d)) (q (w 0x180c01643098612 0x2a1c4418f7c805b 0x4c48a88c988a43 0x14fe2d68b728a7b) (w 0x268c4c58ca51461 0x25722a0ca3312de 0x1f143d58419071e 0x23fa299c5330fea)))) (q (q (q (w 0x157650485458f8e 0x8243718877111d 0x22d42af89ab1ff6 0x10b447f81f910f6) (w 0x10ce47f8f810866 0x3fec10681c31411 0x22d423188ff1356 0x26aa0e1c43310f6)) (q (w 0x23fc0e1888f0412 0xea435c87128387 0x3b7c1108d108867 0x8ac41645698172) (w 0x15c60558daa8adf 0x15e60018bd71cc1 0x457469d85491149 0x2ccc1ec818d0726))) (q (q (w 0xeec4678b4b21a2 0x1bec12e8361073e 0x275a1ddc7070f9e 0x21743bd8a59150a) (w 0x3104391876110c2 0x6341c985210da6 0x43445a58b3307b2 0x1fdc1dd8b530cca)) (q (w 0x18ec15583050a6e 0xc37a86fb0e0e 0x2ac0458277000a 0x942bc87050162) (w 0x3bb8bf6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,810745251450986635),(6,98967590600851),(7,657604719695413264),(9,8855450546118566215735),(10,86871888511009),(14,1035928528602734689),(15,1139532211961094177),(22,5030609566527761580877169369702446),(23,14564114486),(25,1425454),(26,72846525437937515333279914),(27,14362787926),(28,131956496031856),(29,12618117929805699014681),(31,65289410679054060817121415),(34,9335047882586253582369),(38,69823362131476081516896302),(39,11843327642267988451354),(40,4649849668905177246855952763819621033412083729),(42,3579439764158967585178246059538173872339894287),(44,37783396411920546150146077),(45,139104395567159),(47,9150287701274698194977),(48,72845861093901949281116299),(49,67707963380129261694312481),(54,66496713050082214595928203),(55,126458199072832),(56,72846082387277389140992030),(57,981870484969185307),(58,8892344074952009580701),(65,4482947376886669760739649415938182),(66,131951596527640),(70,5030631847934728502655163365056538),(71,68010158004608361229951128),(72,14942407690241203429452),(73,203543699298621527954084307097896719574600089744842766),(74,1787947744971800582),(76,86871082655759),(81,5132046387853694033956232042569760),(91,9335137991967364071457),(96,76473561187229983072297136),(97,76473302833720013427794067),(98,12214255649),(100,72846303838287613058605191),(101,6899870500373311791134),(102,131956093378672),(103,16107372568),(104,131952066846832),(109,1085494517279367214),(111,1058448727105191982),(112,1062978719843835950),(113,1085491220087267537),(116,581898015048859899945064489075),(117,139103657795805),(118,2028471242300489109506482273075206),(120,309514329630138468605683499040),(122,299607786041985620508739362830),(123,126454441189409),(127,138550948626493),(131,126453636219014),(132,126034796605192810220724249),(137,65289853400927223210492040),(138,4462655047742924050855373231497355),(139,995394484165582994),(141,1013429227599626264),(142,100067303481398),(144,1080950779504500769),(145,15436283928),(148,309521584070576445756839034909),(154,76473708761179823500034248),(155,118477903405421912725274630),(171,6641602578040793202721),(173,1013412731167154318),(176,517249969361716922252418954640481151582236),(177,7140254997666629847310661516386326),(189,11806461178465904492561),(191,557138005189574077444217012358),(197,14942272559708702466054),(198,16644882552),(215,837756402579759239),(216,981871590655615111),(218,7932820615057198161984),(220,1134992874514653248),(223,1116996623853338792),(225,1135025314201567265),(226,123707273224246),(229,15791448857819310727199),(231,720663362090917967),(232,1823976541990764550),(234,767611684168065468537604784168),(236,12214747222),(238,916177787583101432530488442964),(243,1841990940500246534),(244,1013430326775996573),(245,14429650968),(246,1013430876867109017),(253,86871888822305),(254,9335065931621728469106),(256,132503030833198),(257,708172733762614003680923615263),(259,123155906756641),(261,9298276037806449909872),(267,12214747190),(270,1012721393541430119660534218762),(279,8855121764100958593055),(280,1805998431794724936),(290,91819019944070),(291,94018043199622),(292,98416089710726),(293,124804368777350),(297,14905419600110310195234),(298,92918531571846),(299,95117554827398),(300,99515601338502),(303,36574175444400187866800160),(305,139103321661585),(306,8264852994036614610977),(307,194620672491619),(309,11437526291494759424041),(310,15385102504420222361626),(311,76473708761182572614697112),(312,5756041752418271895585),(314,1085494515534733454),(316,1072109273214080734491128037431),(318,9335038905074752634913),(319,123155772538913),(320,7626810007714493832351594782195768),(321,71032878246906568029356166),(326,9335137998013403193519),(328,8671010148973494280327),(329,1117019163707097185),(330,569520125813204011401949216799),(331,1824012830304206920),(334,1139543211574140983),(338,1747451636638908488),(339,70427898747188300177637512),(340,576945347090337350419834077318),(342,710652542665923838552079564832),(343,10994736874783114616842),(345,1085463729074856075),(346,15939103901042480971832),(352,76473450479738993033724076),(353,1053937981860438154),(354,14351814606019314769930),(355,36574286156377732552253472),(360,4192877687674215211631825992392432482469347382),(362,1008889883777048600),(363,1414190210337841178),(367,9150566931048664883227),(368,130304208887976),(370,4746623645332425819207001845456928),(372,217903744039531901117022855190),(374,623994324093756131316914692244),(375,1892466),(377,6369444173129812637842476311650351),(378,3288653839),(387,1135035759427559515),(388,8634094157671681089708),(397,1053962170041901149),(398,8264929562377642434593),(400,12987052816778924777545),(402,1121528813467205789),(404,770202957992124550),(405,37782326473739374294351901),(410,851282596369686643),(413,131953543487662),(416,14362001441),(419,1121528813467689120),(421,596758433233301089616807788576),(422,41875712444584986988392238206501191712),(423,11289920813158069854226),(424,37783174906860529969782809),(426,102816485367922),(427,788217356501598353),(428,842273747041992818),(429,102816350888050),(430,1837523629186318408),(431,819754100241612915),(432,56221839838157080735432850),(434,48060594305462168882036760),(435,1085496717980950733),(436,299610809352780439751368302624),(437,14315123814493904920648),(438,1139513520800653469),(439,1053922586415644785),(440,284745856257174233466464870422),(443,1135035759427330109),(445,7969808679346279465096),(446,156547503123621811077211596800599508926496),(448,544759813944144032382082695302),(449,37783396492984790827851801),(450,309521584070576447957741568032),(452,128657894129697),(453,8670811987840976789619),(454,5111781294601472406989464989786182),(456,2039922),(457,8671005639319170293819),(458,1761394),(459,123155772473377),(460,842273747041992855),(461,10469826588),(465,427413762655321143917864083924467887513646),(469,262474119626695491017844785186),(471,7870367244415686452791706793541649),(475,693282995252667918627511648273),(477,71032693919077969138147463),(478,41875712459469586383053874963440918575),(481,123155503128600),(482,1751918947952836614),(483,1769933346462318598),(492,15436562490),(503,96723216208173269390852128),(504,819734300642762767),(506,788217356501590155),(515,15089702383366206349318),(518,1116971880478400527),(519,8486344547104082747565),(522,11437526309087280939033),(527,9335110970919221928151),(528,9335137998014946959561),(529,1085497266796888209),(530,299613227610234533879222730786),(531,33853944816845430664527916),(532,1058449279075868826),(533,14942425704640249831496),(536,1085491218744606873),(537,7626953570371634206016490975977494),(538,14228750536),(539,1139531116678127770),(540,139103322218696),(544,86871888371745),(545,66499000698567076326113426),(547,15053106169082507141192),(550,8560329705973458714759),(552,8892371099301103132841),(553,7969961829224554872966),(554,15052993577442018517068),(559,8855256894083166822423),(560,846825948315481241548315213846),(561,119311441690777),(564,132506990485703),(565,193132550029904561722414415878),(567,8264798949741574537249),(571,74960115953424575723175968),(574,1010265462141132823407404638240),(575,139103053766856),(576,963203790936997240536834424849),(577,981886975428763675),(578,123709622509772),(583,981886983817388059),(584,123709823328401),(585,83569393803297),(587,1139543211977138336),(591,1062978719844090065),(592,1670888794243072032),(594,8670987630975357657242),(596,123156980531233),(597,4462655062553777987662172801679512),(598,106690950599804599530684447),(599,968361341193633816),(600,29319845736435318991872026),(603,1085496718316134573),(609,1139543212648005808),(611,1139543211977171104),(612,1008908581581832225),(614,131956428898385),(615,131951059804241),(616,6369444191570174390306302847287351),(617,83566574952471),(619,4868238865723254535751849076211744),(624,123709487816849),(628,9335115480016474161266),(631,1072108970650359255324858507286),(633,7505328435577908255056601729613842),(634,846853145309220565352855535686),(638,120410953375858),(640,963886882650996851),(641,121510196109427),(642,15436316700),(643,1117021365481447511),(644,134702188298408),(645,8276139231400080858977336694308914),(648,19647258443769736931442730),(649,8117553800061971415155),(650,70730241085215083955568755),(654,76473598008652290116026483),(655,1040427732532715665),(656,1085454381278830623),(657,1040427732599824519),(659,6288161063098064325695458599387167),(660,1139534415481421978),(661,3579439765654531617179110517549393493321203744),(662,71032730817071915745009831),(665,3691613974217001789843216923885590),(666,284753715345052498618726211606),(667,1966263),(670,26297162157928485549760538),(671,309520072249075010235386822685),(672,792357796619918102712984354848),(674,1134993975838253089),(679,581901641973834159522176966794),(681,1049465718582886446),(683,19647258430245742634549270),(686,1135030262003892257),(688,136903761952921),(690,549957784193497929607120731413282958934050),(692,623959260079304414858322509841),(693,9298276029017134923869),(694,132506252378321),(695,1085491219952558233),(696,1085463728604979335),(697,123709622419609),(698,284755831075917288663582760974),(701,9335174027361318961352),(705,810742502202261534),(712,8117553797862142460051),(715,8892051306889826410560),(716,986384536400289931),(719,10551947481160811274251),(725,12482723887),(727,1085496714558021798),(730,1139534413333717165),(732,1116995523670302840),(735,1139543212648243404),(737,9335169526510470668403),(740,1085491220020125856),(745,9335137998015416770772),(748,1085491220020101280),(752,71031291804385585078034547),(753,842272646657949843),(757,720663361822449710),(765,1499250),(767,15705333875),(768,129208120270962),(769,118210050777247),(770,3579064710499651502097),(775,121510733349021),(776,139103053611165),(777,98968060395688),(778,1139531116342476954),(783,56524034390564292112203926),(786,123709286916241),(788,819754099772031030),(790,76473708761182572816007283),(794,1139543212648169648),(795,1085491220020134100),(796,13282160193960348811304),(800,1085495068646342832),(801,1121528812326477993),(802,1085481872895901865),(803,6862837367098044964922),(804,810744701695393960),(806,842273747646120104),(807,4237528169261099874800303179665015762296455185),(808,9335043393282626437235),(812,4766938248330156740082952647827598),(819,123705595469969),(820,837756402579013665),(821,98967590625448),(823,1499200),(824,85767141728287),(825,9335110967619747274927),(827,9335137989766931775669),(828,123709890977992),(829,132505379938449),(831,65289927305007554123473030),(832,1135037413930401964),(833,1013431426757615773),(835,1058448728715903022),(844,14905473672996545216558),(847,1117015862554853409),(848,36574175444400737622622240),(849,12802558334100885135386),(850,123155906150433),(853,4564086920333080235047883591852177),(859,123709756219537),(865,711652313672458273),(866,86871619780641),(867,134705409581170),(868,15235440754),(869,15235178610),(870,86446682253294318181933082),(871,124808731189362),(874,13872496542212319518776),(878,215426352729881618392866275342),(879,10884029392041627942946),(880,1085491220019675281),(881,123709890822301),(882,810744151738220686),(883,9335038901779036364947),(885,94905288935630121780789279),(886,1117019165787865203),(887,9335169523759611019379),(888,1103499570611110003),(889,981871590655082529),(890,15436898419),(895,1139540463198052466),(896,9335169523761758765171),(900,9335137998013873062076),(902,859166961513258265664530341919),(907,1139534415279677585),(908,1013430876665798801),(909,1139543211977146528),(916,70730278001254219290083443),(917,1085491220019667089),(925,8080516178031825715357),(930,14315123789751604543522),(933,15089887040847405711394),(934,3449143),(935,76473450479738445626613875),(936,3547451),(937,963870386419859479),(939,123709823778905),(941,3481873),(942,6899902032168378056819),(943,3219733),(944,132506251927705),(945,1013428127618662560),(946,3449113),(948,1013430323420307610),(949,3416349),(950,3514653),(951,98967926169768),(952,3383583),(955,76473450479734596463829107),(956,3514655),(957,3547423),(958,14499591230488700059682),(959,824254950284402785),(960,8670983144970533838963),(961,9335169523761758806131),(963,3186983),(964,6899902034917157068915),(969,9335174030111171772494),(970,3383599),(971,2271877479334687806636249575604240),(972,123155771678753),(975,8892344070006086434985),(976,579423948580465090505991618705),(977,3383607),(979,72844680538322124993282214),(981,3547447),(982,3383611),(983,3416379),(987,14020088512500852293692),(988,711649014735487006),(994,3547457),(996,9335110970919087186035),(997,1855518784363036704),(998,37783396492986988307603485),(999,14362820694),(1002,76473450434699150415782092),(1003,129206173704365),(1004,1035908187906162790),(1005,8892389116998886039767),(1006,1121520013012082833),(1007,3383631),(1008,36574286205931623916429337),(1009,3481935),(1010,12987070831177367224352),(1011,3187027),(1014,3383639),(1016,1085466478256726191),(1017,3514711),(1019,1139543212648317146),(1020,3383643),(1023,3514715),(1025,1013424278790725789),(1026,1080944184179867760),(1028,6936818044912748806259),(1030,37782916796570231252451357),(1031,702641815480746012),(1033,1116972981198831736),(1034,1053922586415644778),(1035,5132063720527209363977608889499763),(1038,33853797224871843395330054),(1040,11585118278274758623261),(1042,15053047625036465766440),(1043,1117015863494377505),(1044,1966194),(1045,626472622171535567917967384691),(1047,11806208973589243494429),(1048,8670987648570161209459),(1049,16107913306),(1050,76473708761182572748939379),(1051,3416435),(1052,3449203),(1055,1116994974383554617),(1056,626472622171607639805522198643),(1057,7896026202252887867535),(1059,8892344073855115559072),(1060,309521584070535900715809177632),(1061,9298001285247925452954),(1062,1135043453391888462),(1065,8633918497494601515146),(1066,64987289796530653948436616),(1068,3416445),(1069,9335169526510873321587),(1073,3383667),(1074,626468390340871114055342456947),(1075,131957234679978),(1076,6936818046562150465651),(1078,1013431426891849943),(1079,11678122000),(1086,9335115471219240378523),(1089,8892344039765488967711),(1093,1103481976277581939),(1096,66196068168295132548989075),(1098,684627416971264024),(1099,9334894774494520754291),(1100,792358098593123057195991621664),(1103,711649014735486991),(1105,19647110820264355939172366),(1107,8892344067805116891281),(1108,9335115471219240435867),(1112,8080637785666051260531),(1117,9298244509318241714379),(1118,968360791504330785),(1122,8671005642625155195053),(1124,337597330710339236539262759284722513477661),(1127,86871620321313),(1131,777502511240898437642916806682),(1135,9335151511563212128465),(1136,626472622171607629909111996531),(1140,15436488873),(1142,39881302521167578875452785532247081100),(1145,65893393987035604224016527),(1146,933952),(1147,824254399992012947),(1149,71031291772857637833588850),(1152,950359589014364275),(1153,9298244509318174744777),(1157,9150670557827942711496),(1159,80273610948672),(1161,80273610948686),(1162,990912328974688403),(1163,277331515939638287204440408098),(1167,1008886590141939808),(1172,123617277192009961460531234),(1174,5866771763054372855950),(1175,9335137998015014060213),(1178,708172733763010338040922243103),(1182,7859263322892843270280),(1183,14428930095),(1186,126035128903319903525101618),(1190,262473513392659557448776220682),(1191,79171347030041),(1192,8671005642625087955083),(1193,11806479192865622130720),(1194,1400686012351053880),(1201,9335169526511208628397),(1209,309521584070553915114050027549),(1215,9150593984536695742522),(1223,788217356501565579),(1228,103371201321300479883870230),(1245,438260093752707001742983929873),(1254,1966314),(1259,113648177610738079072419930),(1263,97024930938033243708383254),(1266,9150593986729276547159),(1267,37781108803955435071840278),(1268,37783396492986989851140125),(1279,554662123266328911722218397792),(1282,299616249482075199291347124249),(1297,9150598470542459920441),(1313,16644964472),(1314,1884273),(1315,990912328638898323),(1317,2629919),(1318,1085494515534741673),(1320,9150666047626010296409),(1321,10551947470165694996502),(1322,9335110967618539217053),(1324,3449209),(1325,3088705),(1326,12654984380961251581974),(1328,26599578134303431016497166),(1329,284752808613717738307371589654),(1330,36574286124865180886564896),(1331,710606902247952746125117874198),(1333,96768432914478),(1335,1058448728111824942),(1336,2892091),(1337,1053941280395296874),(1338,36574286084320138245832736),(1339,6936818032266620067982),(1340,1058448728514674830),(1342,86441553801713007995387935),(1343,1080949679992578107),(1345,16108044518),(1346,10551947470165694996494),(1347,123155906691105),(1349,1013406134097330321),(1351,11437526296992653131814),(1352,11806479192865622130736),(1354,2629947),(1355,1445688469694595114),(1356,309514328670813196232205615135),(1357,995363693812990016),(1358,1139543212648366288),(1360,1139543212648317130),(1362,19647258394216945615552526),(1364,309521584070576447957808676896),(1365,1013428124329910414),(1366,968361891486449817),(1371,284752808613717738307371589657),(1372,3514721),(1373,2892097),(1374,1445708812874547232),(1375,1085491219751575712),(1376,37782916774043986778521632),(1377,37783211994006760236449824),(1381,2580767),(1382,12802603403636021887036),(1383,29319845686888028321480733),(1384,1134987379708313724),(1385,6862904954082770862138),(1387,29319845722916825407553568),(1388,13909362977973501091862),(1389,11843354666614263267366),(1390,26296534901072137126412313),(1392,16926990787607296603275286),(1394,3449175),(1397,309521584070549423609117614102),(1398,10588822942266880737311),(1399,7896026205551691227270),(1400,819735405792378934),(1404,9150593984536427307062),(1406,1117015865104793657),(1409,16107421726),(1410,1621353595046060072),(1411,1966144),(1412,788217906391629963),(1413,720663361889706131),(1414,842261101920067731),(1421,2398346975798534291481),(1426,3416411),(1429,12765664863547799822362),(1430,12617964804669589348383),(1431,11806479192865622065184),(1432,27808651527870649867649046),(1433,15436333086),(1434,15704768542),(1435,1135009371148263485),(1436,4543789635498434097596882393235481),(1438,8892380109248801398926),(1439,9298212941231439749181),(1440,524335),(1441,1425472),(1442,19647110820264355939139598),(1443,557138306314228841378277933192),(1445,1884224),(1447,8265123215508995563547),(1449,9150670557827942449320),(1451,8486340030308973068315),(1454,128657894260832),(1455,1135030266030686301),(1456,129206173802669),(1457,1135039063399211180),(1458,287236849089221411937397956634),(1459,1139539913509396685),(1461,968361341596418201),(1462,136351858475181),(1463,1053962723422060682),(1464,702645114417717281),(1465,37783211921949166198521888),(1466,309520072027714081350872203293),(1467,3039543),(1468,720663362091008147),(1469,65289669010057027776749704),(1470,7651246166),(1471,467997858884264306003884032134),(1473,1085497268072161425),(1475,9150638961153368858711),(1477,9298275992726473170974),(1478,968361891486376071),(1480,986375739971518528),(1481,455612715245090992391564951686),(1482,8053899350),(1483,1117021357562339383),(1485,828762947891413043),(1486,13651153631026661179442),(1487,8265127720761850642528),(1488,65289410557456870878118033),(1489,1441255788969918496),(1490,8486322025257252348046),(1491,1116976274834137143),(1492,8855446048562896822305),(1493,9150296712869919252510),(1494,990912328639144095),(1495,8053768270),(1496,1116976275706552375),(1498,85767141957691),(1499,129207784136843),(1501,8892393616199057277072),(1502,129207784038539),(1504,9335137998015349252265),(1505,1139543212648317098),(1506,96216797241383),(1507,708156714351824009264122552334),(1508,1058448728581857422),(1509,42041297796418856933272514776873041942),(1510,1139544862318485724),(1511,819742001720664094),(1514,2040035),(1515,1859767),(1516,1139543212648169641),(1518,309519768837001462063827255318),(1519,990912328639144083),(1520,139104060407989),(1521,93469629595694),(1523,1013430875927601309),(1525,11585073225236054728730),(1527,1085497268072218825),(1528,1085463729074946190),(1530,62870636662092568835793031),(1534,557135888315051691075982991500),(1535,1396207697464320022),(1541,131953543487632),(1544,851282596235452572),(1548,13872496542762007986201),(1549,113643639274792352479641625),(1552,684613669787197518),(1553,123709555318944),(1554,9150598488137598763160),(1555,123709823721632),(1558,1013397337668722827),(1560,1013412731167121555),(1561,1139544861244612796),(1562,136905037275306),(1566,309504657042854804172140847118),(1570,1053963273782313164),(1571,16926990841650492131688462),(1572,11806479192865420607517),(1573,36574286084320138514333728),(1575,37783175050993312446734415),(1580,132505110650929),(1581,113647919311233919278841905),(1582,1013412731167154326),(1583,134702725243050),(1584,544757696257681158551681302668),(1585,10551803340134145040406),(1586,515043509127709532471063355532),(1591,1139544860908806325),(1592,788217356233130129),(1593,986376289995956359),(1595,1139543211641249949),(1600,26296202859679909463449626),(1601,16926990841650492131721238),(1602,72845344589573134576918664),(1604,12987052816778052313120),(1605,9335137990317962666160),(1606,132502963167313),(1608,8855148809891133005857),(1609,2398324455051618361358),(1610,4612122915974116999197),(1612,10551929453568162258970),(1618,96718677800160054364004384),(1620,9298240006262598221958),(1623,940939013525403965817992208413),(1624,1058466323049701515),(1625,11437373169657520209951),(1627,1062978719844090060),(1630,123709354016928),(1633,1585381974309797920),(1635,8892172917275381571719),(1637,1139531116342124698),(1638,596758433233301074223644999712),(1639,4612208486017445355549),(1640,1878069771875745852),(1645,916151799441142539984130727986),(1648,309521584070549411513952870417),(1649,1121523865061097589),(1652,1040428282691068039),(1654,916113412467674390415538610231),(1656,1058449279075737739),(1657,1035951070201561121),(1658,36574286124867380446691360),(1659,9335137998015014060236),(1662,12618117929806504124441),(1663,10551929453568162258958),(1664,10551893412126692392977),(1665,277330306866150144393750085666),(1667,1139543212648267957),(1678,797233351043711040),(1682,129205167022126),(1683,12987052816778589241376),(1684,277331515939561726010775109666),(1686,44131105699797613446176793),(1687,1670883296013762582),(1688,1040428282691272873),(1690,12618090910408166268950),(1692,12618090910408166268998),(1693,309521584070535900715876286496),(1695,824246703410593939),(1696,103366643761299),(1700,5801393134317497642352485331558432),(1702,16107651130),(1703,824246703410585742),(1707,16107618358),(1708,131953609793590),(1710,15704965174),(1711,1085463728873414798),(1712,12214255663),(1713,1013430876934234265),(1717,4612122915974116933661),(1718,136351656902713),(1719,1058448728716075162),(1720,8892118861434395500689),(1722,14020088505352482938909),(1723,8855279415932480438384),(1724,126456051654710),(1725,15436529718),(1728,1058448728715944075),(1733,11806479223652350337056),(1734,6862891440529069260833),(1736,986403780672577695),(1738,102816485294234),(1741,1053969871657287846),(1743,106390084357094681826557981),(1744,15704997946),(1745,114852565094406981989965883),(1747,9298167939323516395550),(1748,57128423418805974448898184),(1749,1085463728604979342),(1750,1053962721878532243),(1752,1022573837773095336522956595222),(1754,16644915320),(1756,846779545021571226),(1759,19647258443765338347929626),(1760,1135011021960085660),(1762,98416425255046),(1763,8633913992245169840270),(1764,986406526632845459),(1766,788210208669253766),(1768,1135039063399309484),(1769,968376734960574611),(1772,11437499272096421175334),(1773,986404327542382734),(1774,16108044352),(1775,963870386017198219),(1777,6973707030560253272199),(1779,129207784546474),(1780,12483174458),(1781,569517102982069618609310728327),(1782,12617969311018801094687),(1784,1058469622188712090),(1786,837756402579128347),(1787,8855274911783164182555),(1788,16107962464),(1790,15436824666),(1792,26296202859679909463449614),(1793,86865713946639),(1796,837768498281513018),(1797,986391134678106271),(1798,788217906391597191),(1799,788217906391621767),(1800,986376289995923603),(1802,1917158),(1804,846779546095444138),(1805,1085470876840091821),(1806,98967590600768),(1809,842260551761551502),(1813,986399381686542483),(1816,102816753819818),(1817,101716571013289),(1818,87421443252359),(1820,65289410570967669760229511),(1821,6862977020473640075402),(1822,9335169526511208620205),(1824,1139539913509036205),(1825,1013397337601654926),(1827,1139543212648366256),(1828,968361891486474387),(1829,788217355763310608),(1832,8634062633022300250250),(1836,9150233644883486842959),(1837,1058442681200550027),(1840,8670987648018593210506),(1844,9298172442926029996188),(1845,623994626140594960057253593254),(1846,792729753027223687),(1850,96768768532615),(1851,19647221500728248306376718),(1852,16913350780),(1853,1085496717980590253),(1854,990912328102027403),(1855,1058466873409249419),(1856,123159598211216),(1857,96722736381154319414001696),(1858,11806461178467179749408),(1859,8633913992795529773222),(1863,10603585566),(1865,1860034480363323414),(1866,554653358480336185025299095566),(1868,1139544862318485692),(1873,1139541013624504350),(1875,138554572243023),(1876,9150422813659485626426),(1877,8080525187430506422427),(1879,1117015867252736089),(1883,8302021236950171861131),(1887,824252750724522122),(1889,16913399932),(1902,15704752156),(1903,1134986279256858705),(1904,702640713217220636),(1906,824246703410618515),(1907,119860794843274),(1913,720663362090942603),(1914,1080987619922960528),(1916,12987052816778924843040),(1917,114852565094406981922807837),(1918,9298240006267967209642),(1920,1116991675178483832),(1922,12986944724889504055321),(1924,1058449279075877039),(1925,8043492070650799120522),(1927,711653962940539014),(1930,124806650757288),(1934,9150566931049000927325),(1938,97318255845422),(1941,103367622207080622914215958),(1942,1053965468711075873),(1944,120406858768467),(1946,8080516174183870578843),(1947,1035914781552861214),(1948,11437499272096421175318),(1949,8375664084311025746090),(1950,1139513522210095258),(1951,810742502202212376),(1952,846779546028318867),(1954,98967590600782),(1958,9297870661063897899023),(1959,16106774592),(1960,963853886832238615),(1961,1008905284121591904),(1965,48362899556348220757033024),(1966,810742502202146832),(1970,16107405340),(1971,121510666264731),(1972,777516413555760094553181634604),(1973,15033172015),(1975,13282160193960348950568),(1976,114910240563337),(1977,1916975),(1979,1085463728873529489),(1980,1916992),(1981,9150404801458388541468),(1982,86871888756769),(1985,1080950781652107297),(1986,16912449583),(1990,788217356300263559),(1991,981871586695659553),(1992,10847144909444330348550),(1993,968361341193633856),(1997,720663362091032723),(1998,788217906391629969),(1999,16643981359),(2002,9298240006267967332527),(2003,123154966626337),(2004,86441406191729420733243409),(2005,8634085111984552419361),(2007,87421711687819),(2008,986375740105891990),(2009,1116958684795772945),(2010,13651113095329869389874),(2012,8486322025807343861928),(2016,1085496717511073962),(2019,1139531664017686696),(2020,15705309280),(2021,1425487),(2023,36574286124867380379582496),(2024,96722736381093845670412320),(2026,9664061456),(2027,871585959133831136440144814112),(2028,9335137998015349260457),(2029,10469367836),(2031,12986944727088460570656),(2033,1139535512979595432),(2036,96768164479022),(2037,792727003308638254),(2038,96768433111086),(2039,4543650976844674457477683794411550),(2040,11806208971389213605905),(2042,1425515),(2044,1134992873239355453),(2047,76170997447705630625464474),(2048,12986944725439192760335),(2051,1053965468308422689),(2055,104576695600647841765384221),(2056,1884207),(2059,1966127),(2060,129756332163119),(2061,1966254),(2063,15704719384),(2064,1135030266232520905),(2066,15705260122),(2067,15385107038258567241778),(2072,1062978719373934731),(2073,80273610948655),(2074,9335137998015349203089),(2075,1139509673315147823),(2076,10469859356),(2079,596758430023418982762189094944),(2080,981870485908709403),(2081,121510666264714),(2082,8043744286519219970071),(2083,215421213946507966182341214239),(2087,66196547657538609962229900),(2090,309512515282083774287235506198),(2091,1085494517749383337),(2092,702640713217089569),(2093,1008926173902356513),(2094,113643491624268673533354039),(2096,74051171000361621890990112),(2098,1139540460647653546),(2099,1116992768381034553),(2101,37783396411919996394274845),(2102,1012665177679264895597375979554),(2103,810742502202245148),(2105,123155771932705),(2106,111829881506892948957519927),(2107,9298244509318241558704),(2108,9298212975316300472413),(2109,623988277582909994478114914452),(2112,8670956114573656211590),(2115,9150422813660022513722),(2116,1966295),(2117,9298275991627162722397),(2118,1134992874514653262),(2119,1085468127255675049),(2121,9335137998015013806255),(2123,1058470170803527819),(2124,9298244509318174343337),(2125,1008908581313396769),(2127,8670987648018593210537),(2129,986376289995858059),(2130,986388934446801043),(2131,86871619936289),(2133,11585046203638290464813),(2135,16107626670),(2137,74961702814824861019668632),(2138,614090803336724207551904940176),(2139,9150548933144977547322),(2140,8043618171438351753274),(2143,8486484144393913065499),(2144,1139534415481405600),(2146,842273747645841542),(2147,1966310),(2148,8486466127797655748697),(2149,136355548954703),(2151,15436873824),(2152,16913318012),(2154,1035907084434268175),(2157,86871082909729),(2159,8486484127351483146333),(2162,37781108803955435071840270),(2163,1085463728873414795),(2166,9150301219222755262584),(2167,13023964301730452537376),(2168,123155906789409),(2170,1085494517279613073),(2171,9150422813657874776121),(2172,981886983951990811),(2173,86871284777103),(2174,842260551761551505),(2176,6936818045460759527558),(2177,1116992773749678110),(2178,123155504037921),(2180,55616380669045303061651592),(2181,1139543212648112304),(2182,12483747926),(2183,1117024661197946937),(2184,851282595698516124),(2185,1058470171944280203),(2188,76473450479738993235148974),(2189,5829828728713110102049),(2190,9335169515515353694236),(2192,8043428983966091452445),(2193,433326771706860244160326934561),(2194,824246153520562329),(2198,96723215973969593341706272),(2200,856730677555863145197710762062),(2203,8892168412026620747834),(2204,1022419930287661190),(2205,1013413282802032797),(2206,842269349062525062),(2211,72846082639478968474411041),(2212,8855446047466539458593),(2214,76473708761182573486997692),(2215,47755447819081320650424334),(2217,529893348768457662137108791310),(2218,8486340029207381065789),(2222,309512515282083774287235506190),(2223,1085491219214500000),(2225,10551803340134145040398),(2228,1135026959375114318),(2232,284752505349182113926925770781),(2233,64987511238522682488291475),(2235,132503030800430),(2237,8855274888140710928435),(2238,819738700904136727),(2242,11437499272096353927190),(2244,1058448727910498350),(2245,716158662482206859),(2246,1139534415279677597),(2249,136351656296505),(2255,15235211379),(2262,1013406134097363089),(2263,1013410532143874201),(2266,614091105937131996633853861981),(2273,788217906391654539),(2275,1058448728514551943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522334 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37d22bccef50a01 0x2e6a2d3cb570d26 0x16ce20c83cd073e 0xf9407f84212299) (w 0x1dc43d787bb0b66 0x2ccc2d381e30ee6 0x2f0c86845cd87b2 0xc161c983ed060a)) (q (w 0x1dc43d787bb0b65 0x378a1c9c1e30ee6 0x2f340eb840b06f2 0x163428086f10a32) (w 0x16f4182839302e2 0x2ccc1ec85210b9a 0x1bd441885af010e 0x14dc5a580030776))) (q (q (w 0x1c1413b86fb0e0e 0x2c42fd8005004a 0x1a043c08b0156 0x331c84787a70c3e) (w 0x467c7d241d784ee 0x17ec71980070b6a 0x2ac01281d71816 0x9dc04382bb0616)) (q (w 0x205c1ea858c860b 0x1c1c7d285790b76 0x1c141ce86fb0dea 0xc2c0eb8c0b060a) (w 0xeec04382bb0bf6 0x9dc00280250156 0xd8414f86e4810f 0x1aa424f41d78622)))) (q (q (q (w 0x11d423380308577 0xc2e2fc90b3060b 0xde61ec8ac121a1 0x18dc2ca83939696) (w 0x10bc65b8665060a 0xc2c0fc8315085a 0xc4438286f50576 0x29e42fd86fb0e0e)) (q (w 0xaee13b80870a6e 0x97415d804b1bd5 0x15c40018e3b03ae 0x1429b87070e0a) (w 0xaee13b808714f2 0x2d2c1ec85a71b7d 0xeee7be80ff060b 0xaac15d87611c86))) (q (q (w 0x1c141888571062a 0x9dc189853714f2 0x38ec0eb892f010e 0x17ec38286f50006) (w 0x21c53c80050a6e 0x16ec68342bb84ee 0x242c23986ac87ab 0x10b62f885130cae)) (q (w 0x12c3b0856f0775 0x10b426c844f0062 0xc4418a83130556 0x1bec382857104ba) (w 0x75c15d83d50e0e 0x29e400280031c76 0x14dc2fd8277010e 0xe741ba803e8063))))) (q (q (q (q (w 0x12e13b83b90ae6 0x161432d86650725 0xc2c11b81f903ee 0x38c33c85bd0096) (w 0x1e041ea80310b2a 0x1bd437d87070576 0x14dc2b885fb0e0a 0x29e471d800503ae)) (q (w 0x21c18883150006 0x214460d403184ee 0x1bec87b899109de 0x9dc472889b1326) (w 0x1c140c6404b8f9e 0x75e2de858c81c7 0x33f46a488db09ce 0x1c1486442bb9836))) (q (q (w 0xfb44508d3b0d26 0x5c407182bb116a 0x1f3c08c81e118c6 0x23f460d88fe8577) (w 0x1bec3e782bb1126 0x1efc3b887ed14b2 0xc54025841d0f76 0x5340a981450622)) (q (w 0x21c53c80310232 0x1c14091404b84ee 0x12c37d80e3076a 0x12e3378031028a) (w 0x19bc5818689045d 0x12c4678dab0d8a 0x21c0188145029a 0x341c372403184ee)))) (q (q (q (w 0x1c1407590c711d2 0xc440018e3b0062 0x17ec13b808714f2 0xf2c02b83cc8063) (w 0x280c33388ae8097 0x32447c1820d040a 0x106a02bc9a511f2 0x3cc42f2404f809e)) (q (w 0x1f0c3f68ab90a5e 0xca40f940878f76 0x2b41878b4b19d2 0x230c4a7821f03f2) (w 0x87c10986891a3a 0x81c10f8997129e 0x2d0a0a9c1590bbe 0x20120a9c153043e))) (q (q (w 0x3a109c9130d12 0x7e41fa8e0f1f36 0x34ba117c397150e 0x17f4300907509da) (w 0xf0c117886e8577 0x3d6a117c5df02a6 0x2d0c1fa830b9c1e 0xc3e1cb8a8703f2)) (q (w 0x4e448783f51685 0x8bc110830f027e 0x177c1e18a87072e 0x165c583422f82a6) (w 0xc4609c8c70861f 0xcc34b8b79118d 0x3732189c1390622 0x244c34b8033015a)))))) (q (q (q (q (q (w 0x1a5c7d788c68727 0xe4c0fc8d710066 0x38d41e181f90626 0x54c1e1830f0432) (w 0xc4e0fc822f0bbe 0xeee8a4868920e5 0xeec70791c30425 0xc4c80b80330622)) (q (w 0xf0c11781f9061e 0x448a187c5df02a6 0x12ec2ba43118156 0x18042fe81310576) (w 0xccc72d911a8577 0xcc11786890242 0xc3c2ef86a50d2e 0xcc090833319d2))) (q (q (w 0x8bc35286970d12 0x2392189c30f0bbe 0x5ba1ddc979041a 0x446a1dfc3bf0ac2) (w 0x3645fa842d80f2 0xc4422090a703f2 0x1642227c5df150e 0x313c7c781990c1e)) (q (w 0xbbc2a183130d4a 0x1c0c7ec83410a8a 0x4441df8827085e 0xcc42208041190a) (w 0x177c0fc90a7150e 0x35bc83d43bf81ee 0x16fc09d8aef01f6 0x4440b791090a36)))) (q (q (q (w 0x16fc1538e468277 0xa9e31f80f682df 0x9744488e6b0815 0x102e217833104b6) (w 0xa64205848b077d 0x2ac05383110276 0x3214088816f04ba 0x2a1c19884410082)) (q (w 0xa9c2ef81f9214e 0x29c13a80f6814f 0x51c21680d4814f 0x156442a81670622) (w 0x1046428111014e 0x2a1c1988441214e 0x113a053c1f90bbe 0x3de2ef8a870cf6))) (q (q (w 0x29c33d86450869 0x429c2208041190a 0x177c0fc8331150e 0x4ee15e9030814f) (w 0x5be42686890415 0x2cd2105d17b12e1 0x186435e42759d46 0x47e08f8c828533)) (q (w 0x45a4868869321bd 0x47e1d6811e854f 0xc465478bc507a1 0x12c208fc349023d) (w 0x431c4f787f7054e 0x3a121dfc6930dea 0xdaa1e8cbeb152a 0x2ae42cf8c89058a))))) (q (q (q (q (w 0x166c49b8a1f0ef2 0x102e7428f7886d7 0xa9425a82c503c9 0x1de455c8fdf0bce) (w 0x10746818710885b 0x110621687c3109e 0x16542cd8d071325 0x10143088676889f)) (q (w 0x11d619b905688cf 0x294c04f83c7026d 0xdea09bc59f150a 0x3da1e3c147007a) (w 0x39244ff40f78666 0x15543418c6089b3 0x146e1668d288a03 0x9ae13583ab0d79))) (q (q (w 0xeae2b181471c71 0x3e9a2a2c55f168d 0x383c01985638d2e 0x15142bac0a903f2) (w 0x7e40a781f10042 0xdec2af85748a8b 0x840a781f90a8a 0x15160a781f903ea)) (q (w 0xcc5a0821b1fa9 0x2e340fa80b103d6 0x53e2a2814f03f2 0x2dc443a820f1185) (w 0xcc34b86a48a8b 0x118c04080d70156 0x2a1c01e90f103f2 0x1c2258b7a8aeb)))) (q (q (q (w 0x1fe040807f086a 0x1be414f87070781 0xf41e3816d01ba 0x2a1a040c14703f2) (w 0x53c0fc80810bf2 0x112e2fc82068103 0x2060a781f90102 0x112e0a781f90895)) (q (w 0x17cc37181c90755 0x59c088807e8393 0x2a1c01e83c702da 0x20422581470392) (w 0x43c203fc14f03f2 0x53c0fc807f0bf2 0x2061dd898280ff 0x53c03f855f0ae9))) (q (q (w 0x72627088ce80ff 0x1fc1d5c1fb040e 0x1b8c2fa407f829e 0x233c5438f7d0abe) (w 0x1fc238814f03f2 0x112e27081fa8777 0x53c1dd803d040e 0x7260e481fa807b)) (q (w 0x1d8484443bb829e 0x17d22bac3bb08e3 0xdec0b38575022e 0x7e41dd81470abe) (w 0x24fa08bc03d000a 0xa7c73680331752 0xf1c38386f90782 0x59c088867b02da))))))) (q (q (q (q (q (q (w 0x81c01e81f9028e 0x53c08b8a8721e2 0x1a2402b403d80fe 0x156433d86a5028f) (w 0x45c1038a87007a 0x162a01ec14f00fe 0x15a03fc4ff0332 0x39f413241178d0a)) (q (w 0x1fe878803d00fe 0x18f4224867b08f1 0x10c34490cf1406 0x53e3528a87040e) (w 0x1a5c09080f70065 0x1a94543814f0d12 0x183c2e284630b82 0x3de878807f040e))) (q (q (w 0x43430784631741 0x1fc2e280f7027a 0x1fe54390f1040e 0x13fc0cc827d0385) (w 0x2c7e540f7a1e2 0x1a9421a804301aa 0x1a4243810f0222 0x9942e3807900c6)) (q (w 0xf40fc80f70aba 0x1fc54390f1040e 0x35c33d81168017 0x413c79684350086) (w 0x1e42448069090e 0x2a1c878820703f2 0x183c021885480c7 0xdcc83d40d58b8a)))) (q (q (q (w 0x13fc8b980d503a6 0x7e40318265021a 0x2a1c8788207007a 0x66413240638e3e) (w 0x1fc0058063033a 0x1e82005c03d21e2 0x17cc26a84df1952 0x3c0f5855f04c6)) (q (w 0x243c3dc8209040a 0x18e2de803d03f2 0x39fc0fc85c91399 0x18e00580630b7a) (w 0x1fe0fd86b71ef9 0x291a031c00b00c6 0x18c27f807f0b7a 0x2dc4583400b8016))) (q (q (w 0x17e42db88470c4a 0x18e0fc85f51846 0x1c6475b8b71121d 0x18c2aa848510da) (w 0x50c0eb8dc9007a 0x4042031c1f903e2 0x31c401980d58e06 0x84400781eb095e)) (q (w 0x6545c8880f042a 0x372401e8063034e 0x1724109406383f2 0x372401e81a70a06) (w 0x3de03184fd03f2 0x203c10884af03e1 0x45e0fc8dc9007a 0x45c55690a316e1))))) (q (q (q (q (w 0x428c43a411783f2 0x243c55681eb041e 0x372401e81171186 0x12ac401411783f2) (w 0x3ec209ec5bd17ce 0x3dc08b813d0286 0x18e0fc806309ee 0x12bc63890330065)) (q (w 0x88410f800f0786 0x372401e891f121e 0x3de005806303f2 0xcc0a1918b0ac5) (w 0x3daa08bc1f92386 0x470c01983c302a6 0x18c07b811703f2 0x9c448f40f78016))) (q (q (w 0xe5c0a181ef014a 0x372401e80f704fe 0x3de005806303f2 0x69c0ca8271173d) (w 0x2c6e4806301ee 0x12a2005c03d03f2 0x9fc0a1839718e2 0x3de0fc84d900c7)) (q (w 0x45e0a184931f25 0xcc33f84f92065 0x10bc01e8c710ab2 0x124c0da413d822e) (w 0x3dc03181f9027a 0x50c0a983c2827b 0x3dc031813d2316 0x364150804881ef)))) (q (q (q (w 0x64408a404981ae 0x4084253804881af 0x35c1ca801f0bae 0x50c08b80a500f2) (w 0x392200fc03d03f2 0xf4819407983f2 0x124c6388fca81af 0xf403c890f1226)) (q (w 0x2c07b801f2316 0x18c0fc84d900c6 0xf403c846e803f 0x1e40e78fa680f3) (w 0x7e03181f9003e 0x406a031c54503d5 0xf410d800f2386 0x1d8a03cc1f91c92))) (q (q (w 0x1f428040d983f2 0x243a03ec55f0322 0x157c08d807d1a5a 0x7e42e78e490be6) (w 0x151408d407d807a 0x3de0fc85f90abe 0x1f607b807d01b1 0x2dac5558f71168d)) (q (w 0x86c0f584af0abe 0x243c007825904aa 0x3e0fc8e49007a 0x3665b585c911d9) (w 0x1b8c55f8079127d 0x1740f5850101b2 0x644779803316d6 0x1f40fc800f2386)))))) (q (q (q (q (q (w 0x404079817e801f 0x2aac0f880650366 0x7e400780630286 0x3e00f800b007a) (w 0x10438382590781 0x146449e84f902d2 0xf426d86250cfe 0x50c2af81f90df2)) (q (w 0x1060fc855f0bf2 0xca02ec1f90bf1 0x52c1c940639eee 0x1cac80b4065807a) (w 0x2d0c1088fda80f3 0x2a2c01980790d06 0x1040f5805d00ca 0x2d8c32f836e8083))) (q (q (w 0x92c1238257100a 0x17638b84df007a 0x7e402e814b03e9 0x52c27c845280bb) (w 0x1a4432f8a7280cb 0x96412b825516c6 0xcc032824b048e 0x189438b805d015a)) (q (w 0x121426d84df007a 0x2c02084d51dce 0x2e92020c00f003e 0x2a2c7ce870300d6) (w 0x406c0fc8707014a 0x7c00784df0082 0x1962af85f880bb 0x156c242807b0091)))) (q (q (q (w 0x29401e80650bf2 0x3c020805d03f2 0x7e225800f803e 0x1b4176806b10cd) (w 0x7e42e581110d56 0x135431284df0016 0x19c2005c01f04c6 0x7e6488b030d12)) (q (w 0x137c007800b0cd2 0x4e00988048017 0xe5400987031489 0x137c0058707018a) (w 0x1a247c1400b807a 0x233c7be87610027 0x2e007800b21b6 0x1a94349870319e5))) (q (q (w 0x2e007800b007b 0x3cb2020c3131ef1 0x3c1d540498d1a 0x1960fc806480bb) (w 0x33ca005c05d0016 0x2c02ec6a50d26 0xca005c703001e 0x1a24352400fa1ce)) (q (w 0x1b6199803280d7 0xe634480390425 0x1e601e81590391 0xf403c806503d5) (w 0x137c0a3899680cb 0x436a032c03d00ca 0x239c44180138026 0x1960328f7d007a))))) (q (q (q (q (w 0x22f42af9147003d 0x22f4238803d00ca 0x35a00fc065007a 0x180c01981f91ba6) (w 0xe5201ec00b003e 0x7c403381510eba 0x374c01e81a503e6 0x2e0fc800b003e)) (q (w 0x2e347248faf0725 0x3ebc40a401f844a 0x205201ec1f10272 0x38d401e8191031e) (w 0x401c7d5821911a6 0x7e42ef89a31e5a 0x19632783ce807b 0x1c0c37b8b8713c1))) (q (q (w 0x14c422b85e880f3 0x1ee2d4844708aa 0x3c1203ec6d31f9d 0xf9474240d79572) (w 0x204436887c50e6a 0xfba06cc5e914ca 0xf43dd884518b6 0x2c1401940f78e16)) (q (w 0x18e2080c2850662 0x262c6ec82890c3a 0x1ad40808a7318de 0x28cc14b805b1046) (w 0x18c422d84bf092a 0x1b542f486d10da6 0x296455c87130e2a 0x1eec3df87c30f46)))) (q (q (q (w 0x1a845168595141e 0x3da080c9a3007a 0x1ea43d18ab91986 0x18f470a40f7807a) (w 0x36433b84bf0d6a 0x268c01e86a1145a 0x128c2c74111862a 0x299425f8ccd0d02)) (q (w 0x2cfc2a086d3033e 0x9840888a3320f2 0xf943508a2d0b2a 0x4041f789a31d0a) (w 0x44601e870b070e 0x9ac170833f07c1 0xcc4318ccd0d2a 0x299470d8845097e))) (q (q (w 0x1b4c1f9819f0e26 0x28cc83c8b3f0a82 0x283c4938a7300b6 0xfbc74282cf07ca) (w 0x28b407b870b0202 0xe1c4d1803d0d42 0x415c70a40f78222 0x1c2c1c383ef062a)) (q (w 0x3645194111807a 0x44425f8a650da6 0x1a84516859501ee 0x3664d1803d0202) (w 0x27da07bc2b10065 0x297469a41019a6a 0x12cc06b87a88223 0x311a06bcab71e72)))))))) (q (q (q (q (q (q (q (w 0x45655b83490976 0x24d208bd0ef0fc9 0x46e0198e831496 0x299c256900103c9) (w 0x2b94219852e827b 0xca0a1ca590e9a 0x190c019414797e2 0x5460e8878a829f)) (q (w 0x3ce40b3c4130745 0x94c1f483ae82d3 0x79409781d1078a 0x20443e2877b02f6) (w 0x18142f48183030a 0x25a41f888710996 0x25e2097c961120a 0x4c44bf897d027a))) (q (q (w 0x349c05d846a82db 0x640c18185083a 0x298c64187bf1016 0x274c8c991530286) (w 0xdc098813d1222 0xba469340198692 0x5dc59840bb895a 0x2b940a18100827b)) (q (w 0x5de57289990203 0x2cba0bdc25f13e5 0x1f143d5875102d2 0x5fe683858282d3) (w 0x46120c7c1970bc5 0x3ea444241918262 0x1a8447c419d92da 0x6d647388fd2206)))) (q (q (q (w 0x103a0e1c1310a69 0x403c45f41c9865a 0x4f20e7c1c512ca 0x25d446c8f1d0262) (w 0x73c25d8b2c827b 0x1dec3f987ff178e 0x1b4c35d883d1076 0x22fa0e7c4ed027a)) (q (w 0x168c85c80910386 0x2b3459541c38b42 0x181c13388190386 0x4f40e7848f01fe) (w 0x71445f413d89da 0x70e1f689e907a2 0x108a0e7c3ed16c9 0x8e45c941d78666))) (q (q (w 0x2be4097897483d7 0x4be3e7895d12b6 0x264447e8c3d1119 0x7ee098821683df) (w 0x2d2a104c6df03a9 0x2bb467f41cb8396 0x22c6d5840c841f 0x31dc5f08f14842f)) (q (w 0x28fc1f68bea8433 0x134a11cc9a912ea 0x1d8445242538ec2 0x266c0ed86f3040a) (w 0x281c2b584b084ab 0x167c2a5842c84cb 0x1dc455c85e50642 0x38243dd87c3089e))))) (q (q (q (q (w 0xcc02d8bc11132 0x262c48489850d2e 0x152c220426b8d1e 0xfcc1fb81870a9a) (w 0x166c5b984b119ea 0x20fc13589930da6 0x24244bc899112b6 0x1a6c30b8983130a)) (q (w 0x16c8da8f00830f 0x36d44ba84b11782 0x9ae34b8033140e 0x864837805b117d) (w 0x12c42ca859d1a0e 0x1c0c3e742198cda 0x8644b382bb04e3 0x1a5c01987f71782))) (q (q (w 0x1e406c42198312 0x3f246ae84b10752 0x1e60c4868f0432 0x2f0470e859517c1) (w 0x3de402d84b10cda 0x9ac03c895d133a 0x61c0c486970066 0xa1c10440798e0a)) (q (w 0x1f0c3d4841d1bb2 0x320c1f483e706d6 0x25dc1a483a907a2 0x12c42cd8937143e) (w 0xf4206cc1890d2e 0x28244b3820987da 0x12c206cc18901b2 0x3644ce89ab0b36)))) (q (q (q (w 0x61c0c4807904ca 0x1b7203cc6170e0a 0x4c4386857f0972 0x13b40c48705018a) (w 0x2c1a08081104e 0x340203cc1db00f2 0x3663dd88730ee2 0x61e683874f0e35)) (q (w 0x16c42d8f150b7e 0x3dba10cc7f71782 0x1df43888713103e 0xd0c18f832314b2) (w 0x34046498b450eea 0x1f3c2708873012e 0x1d8444d84d30fc2 0x99648489850d36))) (q (q (w 0x99446090b912e5 0x20fc10c89930da6 0x25e44c8898b12b6 0x1a5c019868f0c2e) (w 0x25d2132c70500f2 0xc32135cdb50432 0x391c24580690c46 0x18a460882dd16c2)) (q (w 0x7143a78d070e6e 0x216c2df82190e36 0x86633687f71782 0x47c17287611159) (w 0x9ac10c8d5d172e 0x9ae34b80330d1e 0x2a1478e84b90af9 0x22cc3bc87ff0ec2)))))) (q (q (q (q (q (w 0x28fc11c83510f6a 0x9f60c489a912ea 0x13c4430877b026d 0x22fc09e81c31df6) (w 0xea40e2890512ee 0x4de0c4868f076a 0x25dc45f805522b9 0x3fc1e88419120a)) (q (w 0x94c641413d8312 0x4dc09e81c50692 0x9f40c4868f0d36 0x22743b088c2826f) (w 0x25744d5811f0f9a 0x624135827d026e 0x1e430b870504ca 0x148426f88a6826f))) (q (q (w 0x76c03c813703f2 0x1f3a03cc6970066 0xbba09bc98302da 0x1c0c822407980f2) (w 0x22643dd87a31e72 0x58209ec9650752 0x21642418407088e 0x4b41e8845d0a1a)) (q (w 0xb1c6258b730f7a 0x1b4c6528bdd07da 0x25941d4813d13f2 0x26044f689190e0a) (w 0x95482d413d93ee 0x4f4177416d83b6 0x1e44cd902502da 0x274c44c896080f3)))) (q (q (q (w 0x32944ea413d932e 0x265c4be89d312c2 0x70e640827082db 0x43e44b091930692) (w 0x1c1403c81db12fa 0x1d8445a425385de 0x2cbc52d870e84ab 0x1acc35683150c62)) (q (w 0x316438742658da6 0x21743e28a59165e 0x994332872310c2 0x19c2132c6d307da) (w 0x76c36286a50ec2 0x1e603c825304d7 0x25c4887820b0385 0x1a2403c82538312))) (q (q (w 0x258412f827084fb 0x9f44e789d3050b 0x37e403c87051a9a 0x9f603c883300f2) (w 0x1e438282531a99 0x17440f642538d12 0x2ed445089d50f9e 0xf4408f82091902)) (q (w 0x274c4b091930692 0x1c146a6818904a6 0x1e4419827d00f2 0x1e40ed8056823f) (w 0x76c0354057823e 0x2752035c057023e 0x436c131884d039e 0x37a40c486890d8a))))) (q (q (q (q (w 0x20cc005834103b6 0x15c0358705018a 0x1e4583811f00f2 0x16a42f3405785de) (w 0x10dc380406b8982 0x30428b861480f3 0x170c261910b086a 0x322420384468183)) (q (w 0x179c435888103c2 0x27c04b87711572 0x2a943dd87c3096a 0x1c0208fc3ed165e) (w 0x19b447085c71d02 0x206400d81d0839f 0x1aec1e482670602 0x60c2c684e70d7e))) (q (q (w 0x78c5528171030a 0x218c3ca87710c96 0x7720f6c41b0f76 0x1fac03d81dd84ce) (w 0xf3c0ef84071036 0x16940f6809d05fa 0x216455c87250b2a 0x1f0c3d687ed10c6)) (q (w 0x15dc20d87bb0f7a 0x245a04ec3ed0c96 0x1eec39187251b16 0x7b63b9877110b2) (w 0x94e31c842b1045 0x1c144ad8703026d 0x39dc88e8d06826f 0x9f6446840d1e02)))) (q (q (q (w 0x22fc7708abd1131 0xfac39b85950b8e 0x3d7214fc66d07ca 0x132c7708bef08ce) (w 0x1e43e742a1897e 0xa842f38d270b2a 0x1e60f1916302e2 0xea41e881df071d)) (q (w 0x742150c3f10692 0x1a644b082b1825a 0x1e407281851222 0x2ae41508aa503c6) (w 0x1eec3e187710f46 0x192c30b829f0836 0x1e613e866d0d36 0x25c74a85c71a0d))) (q (q (w 0x1e44e2887f1ea6 0x76c1788bc1065a 0x2eec18a81370e0a 0x1e602b85c30cda) (w 0x16544e28acf118d 0x12fc740862d0d2e 0x1e401988e1039e 0x170c3368bbb062a)) (q (w 0x1da03cc13700ae 0x2f403587550596 0x1d6c55c82c50796 0x1f043e181850f5a) (w 0x2cbc0f78aa50f76 0xd242658e7707da 0x25d4446840d147e 0x179a03bc1db1266))))))) (q (q (q (q (q (q (w 0x2ae41ae80bd0936 0x15342a584070eb6 0x15a409687c10f86 0xea44518b45083a) (w 0x24dc50f888f1dbe 0x20640ee40bd92ee 0xa5c12687e9043a 0x182c213823106ba)) (q (w 0x1ac64481850b4a 0x2ae40f187b70e46 0x1f0c3b8886310b2 0x1b4c59787bb0f7a) (w 0x47a05ec0bd07da 0xfc47a6820903be 0x1de0ed8077017a 0x12c05ec1830561))) (q (q (w 0x2f741f686990f5a 0x27543dd83490412 0x274c0b689612326 0x15dc30b80771222) (w 0xb14240407780ae 0xe843da87450ef2 0x47e191831f02ce 0x73e15781d10f21)) (q (w 0x2f7454c821d825a 0x7bc0c28183023e 0x103451f8349063e 0x286c4998975111a) (w 0x2ddc0ea411f83b6 0x9c20f7c78b0aca 0x25dc1a483a91c02 0x2be41d88d3a849b)))) (q (q (q (w 0xfb43828703025e 0x10ac0f7412f826e 0xa3c22e823f0592 0x2a6469d8b730c12) (w 0x4bc1a483a9058e 0x185c12683ed0da6 0x1e434d8077023e 0x4be3258705026e)) (q (w 0xea410481df17b9 0x76c09783f11e9a 0x1e434d8077023e 0x4be3258705026e) (w 0x2f7434c81850179 0x25848c989d50412 0x1dc08f812f1222 0x1c1434d864b0c2e))) (q (q (w 0x58203bc079026e 0x1ef4286845d10b2 0x34ec5b982c7017b 0x1b4c1a48ca521ca) (w 0x259c57e809707da 0x281c4e2887f1412 0xc6404e409793f6 0x244443c884d13aa)) (q (w 0x25c03b8697138e 0x15dc30b813700f2 0x382203bc70500ae 0x11fc68391371fb2) (w 0x1e6336829d1706 0xb1c2a6828f04a5 0x25e3698d3b16e6 0xcc04ecbc11e01))))) (q (q (q (q (w 0x274c4ba8697053a 0x18a43108e40823f 0xcc1998bc11c8e 0x47c1e889610d2e) (w 0x145c1f2858d02e2 0x10d45e68d070e6e 0x170c3368b8308fe 0x131421f84bc823f)) (q (w 0x20640e8842b013e 0x139c23d86c104ce 0x192c2ca858d0b1e 0xb342628426825f) (w 0x1c9456085e70a1e 0xf2c035812f15ae 0x1f7c43188591572 0x5c40c281830f5a))) (q (q (w 0x13c3dd87bd0f86 0xfb41a4864b165e 0xb4c0978726809f 0x1e5c3f1883910ae) (w 0xe843d987b10f5a 0xd24325828b02ce 0x60c0c2817107da 0x2f74164821c825f)) (q (w 0x6140c1812f1532 0x4be02783490c96 0x1fac2d2826709e5 0x49c0f385e71036) (w 0x326404d809f096a 0x2ae441c81e303c2 0x8e43da87b10ef2 0x286c3258577025e)))) (q (q (q (w 0x25d41a48a3f1266 0x772097c9d30d2e 0x8c42a188190fd2 0x32242d282d10856) (w 0x296455c87b700d6 0x1efc3e1886310b2 0x1b4c4b487bb0f7a 0x2be41688ef883bb)) (q (w 0x296464487030f9e 0x1c8c42f885d1572 0x254c145879705a6 0x1b4c0ee8d8b165e) (w 0x25a4482897707da 0x77632585770c2e 0x1eec3d18cb304e1 0xea41a481df883a))) (q (q (w 0x21143818280843b 0xa3c1438dd90f46 0x1a6c1f483e70f2e 0x287c49b83a90172) (w 0xb240e881ee8463 0x3ce41e5801b050e 0x1eec3d187ad151e 0x6140c182311d0a)) (q (w 0xea41a4864b0c2e 0x73a118ca1f126e 0x1ebc0f188d70136 0x37643d487a50ef2) (w 0x49c0968797050e 0xf4464183e907ce 0x24dc50f821d0462 0xd2405c869b0c96)))))) (q (q (q (q (q (w 0x79c223409b8752 0x8fc096854d0c12 0xb1c5b981850306 0x82454c8bdd1a76) (w 0xea404d83ed0da6 0x4bc34b81dd0692 0x1dc05c8137023e 0x185c02b869b0e0a)) (q (w 0x15342d480ec8137 0x2dcc0c2812d173a 0x8245ee88631a76 0x27543dd834907da) (w 0x5b44b09193109a 0x4bc04d89c71222 0x47c05c869b0c2e 0x15c3828077026e))) (q (q (w 0x2dcc0ba80bc8137 0x8246528d3b058e 0x259c57e83ed0da6 0x26c4fd8a071412) (w 0x1c1403b8137023e 0x353403bc0570aee 0x2a3c80b8f908137 0x99c360883d0f56)) (q (w 0x101c0e8881b0f16 0x39fc27388050022 0x60c6fb8ccb0b8e 0x192c0ed8171030a) (w 0x70c008c0cd1256 0x82c4b8910f03be 0x1a2430b90cb00ae 0x2e604d80770e0a)))) (q (q (q (w 0x273c4e987050509 0x25a05cc0770172 0x443c51c804f07da 0x432c4958a1312e2) (w 0x15c30b87050d12 0x2f605c809b00ee 0x11dc3de869d19a1 0x27541f6870502da)) (q (w 0x2e405e89cf109a 0x1dc6fc809b00ee 0x4c45ee407785de 0x2e609881428137) (w 0x1f3c2a181310175 0x26a4382895d0e06 0x1de03b8997133a 0x236451f840d21c9))) (q (q (w 0x19e42de85bb21ea 0x236c0ba83d08177 0x21643db899312ee 0x190418a841b0f7a) (w 0x16f42dd863d01fe 0x2f62ca86790b6e 0x27614e8d070139 0x279c459876111b1)) (q (w 0x2ec04e8a3f06a2 0x3e7c09883490066 0x2763e7899112ea 0x151c2d880ed1d25) (w 0x5cc04f84bb0f76 0x3a142ab8d3b16e6 0x261407f88c101ea 0x264c36981311212))))) (q (q (q (q (w 0x32640b8858c813f 0x2e41c1877509ce 0x27c3b08ea91136 0x1e406c409f9326) (w 0x20fc098809f1132 0x2f43e7897d12b6 0x1dc3828703013a 0x3e4154407980ae)) (q (w 0x110c0d786af16da 0x6f460882370812 0x145c29284df0b1a 0x2f3468387370be2) (w 0x131c33688350c5a 0x3dec04d88da813f 0xc8c0f640bb917e 0x21c40f18e77063e))) (q (q (w 0x17c436984df07e2 0xf44482802f12ee 0x1a6c07f80bb02ea 0x275425d838c8177) (w 0x3d441a48bdd1c02 0x2ec3b081c51ada 0x27405e8079013e 0x1dc32587030f9e)) (q (w 0x1e638281db00ae 0x3fc0ba83d11ab1 0x2f74753409d9eca 0x1a2400881de8177) (w 0x35641d483491902 0x290c38187cf1a9a 0x15c38280790c2e 0x8cc19388788023)))) (q (q (q (w 0x5c43dd8769083a 0x3ce464088c70f46 0x464c098834922e2 0x353400889cf12c2) (w 0x1c1403c87030f9e 0x2ea008c05700ee 0x2740e281310752 0x464c04d89d4813b)) (q (w 0x3534008809d12c2 0x1e452187030f9e 0x4617780770e0a 0x2a6c03cc9e71185) (w 0x26e2ef85770b7a 0x22746b685490229 0x2764ae81311352 0x27c3b080791355))) (q (q (w 0x25741a4809b03b6 0x4c404e8f4f12f2 0x1c144ae87030f9e 0x265c4bc807700ae) (w 0x1572008c2ef0022 0x1de2ca80b71b46 0x341c63b8bc11ea5 0x7bc24c809080f3)) (q (w 0xf2c39187130592 0x1b4c548828f0f6e 0x1e42ae828107da 0x21643dd884500ee) (w 0x1e8c50180330f5e 0x32cc34486970f4a 0x1c140628afd0692 0xd0432586170d4a))))))))) (q (q (q (q (q (q (q (q (w 0x2c87888270102 0x76c10689fb123a 0x148203bc2ef0022 0x2460fc81db0dc2) (w 0x1b1204dc5bd0921 0x814009809b010a 0x76c03f85bd0122 0x4e03b80570022)) (q (w 0x217c3f68ab902c5 0x1ac4332872110ae 0x1045a181990666 0x137438280c50262) (w 0x26ac09086d30c7a 0x165430785c70d12 0x26742a181db150e 0x1de4cb800b0682))) (q (q (w 0x341c63b90351c39 0x3f40218da880ff 0x1634074907b03a6 0x1fc0208199021a) (w 0x2a1c103800b03f2 0x76c3348077133a 0x15c00880131352 0xbbc00989971e9e)) (q (w 0x16f40488b068083 0x440ed80130cd2 0x62008c04100ae 0x35747e48f730a0e) (w 0x368438181db0f9e 0x76c1c487050022 0x115423e40138022 0x440098f788033)))) (q (q (q (w 0x237c860401385de 0x1062dd84c70a3a 0x244021c9030cf1 0x10a020c041139a) (w 0x4400980570b76 0x37d425d85328087 0xea41e880f50262 0x36d46d08d5d0692)) (q (w 0x139c28b8c3307ca 0x1c0c62287290f9e 0x4402b81db0b86 0x1de02180130e0a) (w 0x1ef40ba894511a5 0xd2474283d10da6 0x36d46d08d5d1cf2 0x1c14008807701fe))) (q (q (w 0x1fe4ef841880ef 0x30cc62285170e51 0x39e2042c5c30e06 0xf940428da117ba) (w 0x1d846b684d300fe 0x4c02b8077038a 0x273402187050022 0x447bc82ef0022)) (q (w 0x10c0fc80408087 0x10602b80110026 0x542de80911399 0x4c021804103b6) (w 0x3852009c01100ae 0x10600986f50fee 0x36fc0d783150181 0xa542d3801d176a))))) (q (q (q (q (w 0xaac0ed90cf031a 0x4c37a87071786 0x66473682468087 0x242c665833109c6) (w 0x341c21785170cd6 0x10c2e3862d179a 0x4ec73d8bc30b86 0x4c37a88410cda)) (q (w 0x10400983d91af6 0x1022020c0131c2a 0x19ec2c281af0702 0x18d406084c31776) (w 0xf62021c8350cda 0xa7c18240578026 0xcc4199827d219e 0xe1c0ed8043062a))) (q (q (w 0x4ec020805b16ce 0x19b432d87f71082 0x4c37a8bc30556 0x28c0c6404380ae) (w 0x171c683866b0662 0x21045e187f70086 0x10402d80130dea 0xa92020c0131c2a)) (q (w 0x1eb418840438f0e 0x4c86340778f46 0x5b2020c041010b 0x1f143e787071af2) (w 0x2aa443083a90a86 0x63436987b716e6 0x2461ec90d107da 0x138c087846d007d)))) (q (q (q (w 0x22840a2826506c2 0x423469d839f076a 0x15c43e782950a86 0x743bf8707000a) (w 0xfb48088033219e 0x25a01fc3d921a2 0x248c4b6804f0752 0x25e1f686931416)) (q (w 0xd2430e87a3151d 0x272c4b084770f76 0xd9c01f809702da 0x1b4c1f68091054e) (w 0xf64868818d219e 0x1a6c02080130dea 0xfe0098e15010a 0x22aa020c0130319))) (q (q (w 0x410a042c8d10ec2 0x19b48a687370842 0x6f46654097857a 0x17c42048517093e) (w 0x3ac5e68d070c5a 0x39ec2df871b012e 0x21045e18aa110b6 0xfc00986f50cda)) (q (w 0x26e2b9816a812f 0x25e009809721a1 0x431c04b80131c29 0x258c20440978026) (w 0x10841ea914d1822 0x27e1da8122813b 0x6dc16b818902c1 0x137c22e8237084e)))))) (q (q (q (q (q (w 0x216452c85f10e22 0x182c24c85f50f5a 0x1ef43df85950a1a 0x2dcc561853b0f76) (w 0x76c04f884912a6 0x1b4c325869b0bbe 0x1d5c132409f87da 0xc1411f851a8177)) (q (w 0x216439187250932 0x1b4c34d8b2f0f7a 0x2f61d983b107da 0x14c16489c71299) (w 0x169c0f183cf21aa 0x1dec3a881db2022 0x1c8c11a88610183 0x1acc29d86650bf2))) (q (q (w 0xfb4369864b04ca 0x36618a83b30762 0x34a412082430d79 0x1c8c392849905a6) (w 0x137c060883d10c2 0x1a6c0ed80bd01b2 0x27c1f686d30c96 0x4c01f809700ae)) (q (w 0x2f602083b30762 0x9041a284250d99 0xf3438884df05ae 0x1eb452c80bb0b4e) (w 0x1efc2ca84990ee2 0x2dcc561850d0f76 0x1d8405e884912a6 0x1b4c02b83ed013e)))) (q (q (q (w 0xfc00981db0082 0x431c0098e15012e 0x4c5a5403f8026 0x109a01fc03f0083) (w 0x28c888409788b2 0x19b419984c316a6 0x75c019409f80b6 0x2ae05580328147)) (q (w 0x2ee306860b0e45 0x2f607586ff0c6d 0x3061d48d792325 0x1b443e28ba31d31) (w 0x12fc6938a651022 0x1f3c2a180c1199a 0x3854867866d072a 0x366009803f0bf6))) (q (q (w 0x15b42e984730269 0x2f633686ff017a 0xfc00980d91c2a 0x4344009818d218e) (w 0x5c404340d98026 0x3ae01f8394810f 0x1f3c1b485fb12c1 0xfc15384b101d6)) (q (w 0x36438f818d07da 0x15c0098dfd0312 0x2143b0839a81d7 0x9441a78b1b09a6) (w 0x43c7879d055e 0x39c0298055012a 0x1eb437583cf0482 0x457482a87bb002e))))) (q (q (q (q (w 0x433c2fd80c112a6 0x192c6fe818901d6 0x4c70a818d2022 0x15c06c83ed007e) (w 0x600990c70d36 0x7ec2a180870aad 0x3044a983950f9e 0x6341f690cf0bf6)) (q (w 0xfc02b80d90002 0x33f445040178026 0x8cc2c690d509ce 0x169c3b487610b7a) (w 0x7ec2ab81e502e2 0x1eec3e787710fda 0x17ec0608953072a 0x3641f68013031a))) (q (q (w 0x76c01f800100ae 0x10400990c7002e 0x83400990ce8003 0x1a4c04240178002) (w 0x8140ff90c704d6 0x2d2c0008013002e 0xb6c26140018026 0x4e88c8bc30582)) (q (w 0x5e50580191455 0x663368b671775 0x27da01fcc2113a5 0x10635e89f90da6) (w 0x1392029c5a30655 0x2d7202ac5f7184e 0x280202bcff5007a 0x186c01d403d807a)))) (q (q (q (w 0x22845d8803f0e2a 0x25a043c18d1396 0x179c6ba849d05b2 0x2ae442b81bb0bca) (w 0x1ed43d684eb0eda 0x455485f88210656 0x27bc2cd898911a2 0x69c24488b0812b)) (q (w 0x150c09440978012 0xd2483a804081b3 0x274c8b48ef88083 0x42346ba88c681cf) (w 0xeb406b40eb93aa 0x22d451f89d5024a 0x376414c871081af 0x32a2086c3490da6))) (q (q (w 0x43e2cc8e111c1e 0x264451f8caf13ed 0x1a0c55f86e2822b 0x9dc019411f8b92) (w 0x49e13d80328243 0xca094c2730065 0xbc405a40b18162 0x4b617882c2816b)) (q (w 0xca097c2f10671 0x2bc01941358572 0x2b60568032815f 0xca09bc32f0065) (w 0x2cf401941438606 0x5866e68032828b 0xca0b1c7890065 0x38f4019416b9a62))))))) (q (q (q (q (q (q (w 0x5d670c803282e7 0xca0c1ce330065 0x192401941859cc2 0x69e72580328333) (w 0xca0d7cd5f0065 0x2a2c01941bb9cea 0x70e52a8032837b 0xca0e7cf410065)) (q (w 0x3cd401941d39e76 0x76e178884083af 0xca0eed08f0065 0xbc400941df9612) (w 0x7b61788b7e8027 0xca0f7d1130065 0x396c019406180c2 0x816178885283f7))) (q (q (w 0xca105cce90065 0x1b94019420d9f3a 0x8c62148032843b 0xca11ac4a50065) (w 0x47401942418566 0x9368498032823b 0xca128c4510065 0x3ee401942539e12)) (q (w 0x9c6146803284cb 0xca139c2f10675 0x19cc0194277949a 0x9f6755803284f7) (w 0xca140cbc90065 0x3e3401942858f4e 0x32e0658032850f 0xca145c6590065)))) (q (q (q (w 0x1fc4019428da13e 0xa5625b8032851f 0xca14bcd710065 0x470c019429991f6) (w 0xa867d28032853b 0xca153cfff0065 0x46b401942a9a38e 0xd601a8032855f)) (q (w 0xca148c2910065 0x9e401942b18b72 0xace2d7803284f3 0xca15cd13d0065) (w 0x134401942bb87ea 0xb061848032857b 0xca161c51f0065 0x153c01941c98392))) (q (q (w 0xb264a88032858b 0xca064c0c90065 0x180c01942cb8a46 0xb60168032859f) (w 0xca168c98f0065 0x371c01942d3863a 0xb66743803285af 0xca16dc4ef0065)) (q (w 0xa0c01942e18a5a 0xba646280328507 0xca176c2f111ed 0xbc485742fd86ae) (w 0xc0e18580328603 0xca09dc13b0065 0x383401943058ae2 0xc601880328613))))) (q (q (q (q (w 0xca053c0a70065 0x864019430b9782 0x15e17880568433 0xca04fc09f0065) (w 0x16640194217842e 0x1de03b803285e3 0xca03cc0790065 0x2c1a04033821e)) (q (w 0x7c442181f2821f 0x1802186c00b03f2 0x2cca188c5fd20ea 0x29442f443138002) (w 0x7d41118225099e 0x201c20e83150376 0xa7c86741bb8f76 0x27c3dd87ad0796))) (q (q (w 0x2c5e182ab1132 0x1fdc1c381db0dda 0xd248638b4b0dea 0x58204fc18d07b2) (w 0x40fc69341db85a6 0x2ae4867829f8a86 0x2d2c1d488990f86 0x431c1ca80370cda)) (q (w 0x76a04fc387013e 0xa5c2f590591f36 0x87e0fc821f05aa 0xb2404f8b4b219e) (w 0x6341c38313218e 0xb56868809fa022 0x1534491801b01d9 0x37640258b9d0b52)))) (q (q (q (w 0x8244248bdd021a 0x1e8c1d483490122 0x29643dd88630f5a 0x1ef442c80bb0f7e) (w 0x221218ec3ed194a 0x272a190c4cb003e 0x1f9c27a861b0966 0x16a42d2845b054a)) (q (w 0x3be4693905d022e 0xc741ca80370a86 0x216452c8ab90176 0x1ef43df87c30fda) (w 0xb5465283ed0f76 0x2d2c1ec83a9070e 0x87a04fd0cf013e 0x2d2c80881178592))) (q (q (w 0xe1c18990c7013e 0xa967cd8396813f 0x7e42f58297123e 0x63404f90ce85ab) (w 0x47c3b0826e813f 0x1fda137d18d044e 0x2f413786f5013a 0x2f6189809f218e)) (q (w 0x17ac1818139121d 0xce11580328607 0xda18ec2cd1299 0x89c08f876122fa) (w 0x1462d180508647 0x18e4085875f103d 0xa2436c86db01de 0x14bc21e838f02be)))))) (q (q (q (q (q (w 0x49420a8c190e2a 0x1a4c45590c90076 0x47c1c38037010e 0x1e8c3f68a590eca) (w 0x434465287bb0f7e 0x1a6c0db82270ec2 0x4104028410b8752 0xa5c2b788791bfa)) (q (w 0x231c1ca8037010e 0x192c1c38693021a 0x42fc2d1806480a3 0xa5c2b7888513de) (w 0xc72032c8d10d36 0x2b0c16381090512 0x1b4c6ec804b0796 0x1eb43d183a90692))) (q (q (w 0x1ef442c80bb0f76 0x111440e41099d0a 0xec20a8715087a 0x4241ca8b7d2192) (w 0x272c46880651156 0xea434d864b00a2 0x218c3f687ad0f46 0x1ef442c876b0f76)) (q (w 0x434474287bf14b2 0x21c0ec40518216 0x1961c38693021a 0x3bc049831f1a05) (w 0x12ec1c783b70db6 0x1c54297843d0966 0x432401d81251832 0x2214084839516fa)))) (q (q (q (w 0x248c4e588d11156 0xea434d864b00ca 0x1eec43187ed0f46 0x1d6c3df876514b2) (w 0x1ef442c80bb0f82 0x8ac11690d11d0a 0xf640858b3700a2 0xc4c05e90c71696)) (q (w 0x2282028d011013e 0x21e2032c8c70ec2 0x1d8414b88c7042a 0x1b403a408783f2) (w 0x21e446380758e56 0x21c450821b0422 0x2212043c1f90d26 0x56414b8085042a))) (q (q (w 0x1d4468409383f2 0x22ac10d8211110a 0x2d2c0fc80870126 0x27c1898051218e) (w 0x1af2028c18d2022 0xbf203ac60d0c0e 0x8842f5887315a6 0x260c4bc909b0992)) (q (w 0x8cc3ee408783f2 0x109c3d690aa8127 0x1c8c01a8ce2813f 0x29f456586ea8177) (w 0xf943748e98817b 0xf2c8bb876f01df 0x2f0c2bd82ab2216 0xda084c3670cda))))) (q (q (q (q (w 0x1de4051819d0df2 0x15ec34987b5085e 0xd9c33687930212 0x197416680ba8147) (w 0x12c1e582ab129a 0xbd459740bb8c96 0x1d343dd8cff0322 0x1ed43d887ad0ef2)) (q (w 0x158443080ba8217 0xe1c4e388a102d2 0xd2437a83670c96 0xe841d2839f07da) (w 0x59c02740bb97ba 0x8fc05d86931416 0x1a6c325810b0796 0x4c45ee835107da))) (q (q (w 0x28c86886f9006e 0x2ccc1c386f50692 0x1441ec90cf1696 0x2eba027c05d218e) (w 0x43440c480bd077e 0x2d2c8678b331bfa 0x14438583d90692 0x431c37a804f0fee)) (q (w 0x8a414b404f80ba 0x28e1f28e9880bb 0x45dc3b780ef0835 0x1eb488587bb062a) (w 0x19b45e181090af6 0xc7c7b440bd86ce 0x1994846879106f2 0x4cc32e8fb103a2)))) (q (q (q (w 0x2ec07282ab0232 0x192c5f5804b0796 0xfb41c386f9006e 0x1bd41a480bd21a2) (w 0x5644888b4b00a2 0x2ee863805d10f2 0x1c9c7d8811900f5 0x2eec3a5866501d6)) (q (w 0x3fc418a831f0742 0x1eec42b8b2f12a6 0x1ed43d687f31572 0xd9c02e88790176) (w 0x433c1c386f9006e 0xd2405e90d107da 0x431c0278b4b0dea 0x24444e383d900a2))) (q (q (w 0xe9c0928bdc80f7 0x2ec03d88a08177 0x1bd41a480bd21a2 0x1be401b83d91696) (w 0x1ee1c390c700a2 0x4e44068fb111a1 0xa1c32e87d90cca 0x2fac1e581710556)) (q (w 0xd241c382c90dea 0x5c18f906c81d7 0x1ac59789531fe2 0x1ed43d68ab90f76) (w 0x17444284cb01d6 0x1a4c4918a0b1156 0x43441f680bb00f6 0xd248678b4b017a)))))))) (q (q (q (q (q (w 0xe1c37c803707b2 0x13c37a90c700a2 0x1ae3858bae802f 0x88c2f58f9b1225) (w 0x1ac2768053118e 0x228405d8bae80d7 0x1ae1a4870b00d6 0x88c2f58f9b0fb1)) (q (w 0x3c4190803680f7 0x1ec45583a70176 0x43440358693012a 0xd248678b4b1bfa) (w 0x192c00b87f707b2 0x431c37a869b00a2 0x5e1c3804f0592 0x5c86781171695))) (q (q (w 0xe448638387009e 0x1fda00bd01100a2 0x1a4c032404f817a 0x4c44f34065810a) (w 0x48c032856f1666 0x13b4029806480d7 0xdc05d806b1bfa 0xd2402790d10df2)) (q (w 0x1441c38b4b07b2 0x404437a8017218e 0x1412027c0510722 0xd242768053064a) (w 0x1961ec90d11bfa 0x192035c11903e1 0xd1c08786f50fee 0x431c00b804f03f2)))) (q (q (q (w 0x5e028839100a2 0x23f447885430369 0x27ac0bd89f6809f 0x5c0088b0280a3) (w 0x1ee111830280cb 0x6041e840858576 0x2f63818016812b 0x36c4402828708bd)) (q (w 0x97c5328807019a 0x290c1d485431a4e 0x65417e84cd1bf2 0x441c38b07009e) (w 0x4640fb40eb802e 0xf441b880b102e2 0x33453f88d5100a 0x37e452183a904be))) (q (q (w 0x2c1c027809701d6 0x441c38d4d006e 0x1dc0dd40cd802e 0x3ebc17e839302e2) (w 0x290c1d48df9015a 0x10f4681407781a2 0x107469c905d07d2 0x1f143f68a591d0a)) (q (w 0x2044403880b0dae 0x1dc2668d2714ca 0x150c12f892b139e 0x185c6fc8a430752) (w 0x334028804f0692 0x446a68037160e 0x135a027c387002e 0x37e4521854304be))))) (q (q (q (q (w 0x33402884ed009e 0x2f41c38037160e 0x89c0ca8768809f 0x7c411588a080a3) (w 0xdc40b88119024a 0xea45da88c707a2 0x3a141558a9680ef 0x1a2401c8a7f0596)) (q (w 0x25c0288a4300ee 0xe61a48387006e 0xa742f58f9b0425 0x3b0c2e88bca819b) (w 0xfc4508849024a 0x297479540d19486 0x1a24457845f01d7 0x20cc27680cd01a2))) (q (q (w 0x3461c382271486 0x1a2453f809511a9 0x344521883300ee 0x2541d48a42812b) (w 0x1946a68b070072 0x2f401b804f002e 0xc542884039870e 0x13e5f18fe90556)) (q (w 0xe4032830f1bf1 0x44408c81bc812b 0x1744613853b216a 0x1f8406740bda31a) (w 0x14441980bd02de 0xb2a05eca43019a 0x1e0c28982130cae 0x16ec61385f50dce)))) (w 0x33a066c781012e 0x3347b280330422 0x358a019c1f90016 0x3363e48263008a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(3,98967590600839),(5,1761313),(6,98967590600851),(7,1085460978416574510),(8,1117021915707818015),(9,9335137998015013797935),(10,86871888511009),(11,129208052826167),(12,626470506330021851826008490128),(14,1035928528602734689),(15,118208171581585),(22,614088081851533394453029871662),(23,14564114486),(24,1058469619772219438),(25,2765619114740799540414913441661060394716086305),(26,72846525437937515333238830),(27,14362787926),(28,614090803705532941500238118944),(29,12618117929805699014681),(30,128657893703713),(31,1116976276444995662),(32,7505115550092362003010017387044919),(33,1328616871293452360),(34,9335047882586253582369),(36,1053965468711051297),(37,1414163272303001611),(38,69823362131476081516896302),(39,411039012307689548601446776878),(40,123709756268701),(41,4612095891077415190557),(42,8855450586256713711760),(43,128657893220385),(44,37783396411920546150146077),(45,139104395567159),(46,1085454931639541806),(47,9150287701274698194977),(48,72845861012834956428271662),(49,1085460979356147758),(50,9150666053675606327351),(53,87971601793047),(54,132503030603822),(55,126458199072832),(56,72846082387277389140992030),(57,981870484969185307),(58,203417369485362),(59,306280551799616356739006156722134508298272),(60,5132046387855723477599947126997038),(61,5866771764703035654190),(62,309521584070576447957741535264),(63,4746544395708120701562857948708886),(64,1008908581716049953),(65,4482947376886669760739649415938182),(66,716158662682869806),(67,8264979101967637135393),(70,5030631847934728502655163365056538),(71,68010158004608361229951128),(72,5111781307899803830054944424599584),(73,136904298438801),(74,614090803705704117322767589422),(75,8670956120620299018355),(76,86871082655759),(77,68009604453651418717520008),(78,5132063720829809803322679857987740),(79,68623667182174859123574526721586061362),(81,1139544862318485565),(83,72846451362691256219451425),(85,79724190687278),(86,87420906364974),(87,87420772114478),(88,87420772081710),(90,648596970684858415),(91,9335137991967364071457),(92,1042382087327481035551121268767),(93,309519769648685224554079191065),(94,22655951774342509230245211781274009751234925748270),(96,9150620988537911648313),(97,76473302833720013427794067),(98,12214255649),(100,72846303838283764163731502),(101,6899793932026177134622),(102,626468692572055769845196546081),(106,1761327),(107,343045835007408607208134679693736576213024),(108,309521584070576445207083221021),(109,1085494517279367214),(111,1058448727105191982),(112,1062978719843835950),(113,16644497528),(115,871585959134110333777847369760),(116,581898015048859899945064489075),(117,2454456315757160154205651422355478),(118,2028471242300489109506482273075206),(122,299607786041985620508739362830),(123,102815948431406),(127,138550948626493),(128,8539508527287539113596986302324758),(131,126453636219014),(135,704545),(136,284753715345052498620337020950),(137,65289853400927223210492040),(138,63145348291008883589319002928257589277),(141,4766829272729370187430001906024479),(142,100066228879406),(143,1085491219684130973),(144,100616522227758),(145,15436283928),(147,127004801294382),(148,92919940833326),(150,1053936882281431087),(151,797231703320035375),(154,102815813951534),(155,97318121644078),(157,1062978719373680686),(158,792358098851404558505704276000),(161,97318256042030),(162,8892380109248801128494),(163,1085462629361762350),(167,1121528812326428718),(168,1328580582980009990),(169,6509830169),(171,6641602578040793202721),(173,1013412731167154318),(176,657603620183785518),(177,6899902023371278147630),(179,52174531574135881825906638357912756270),(181,1040428282355720238),(182,96723363845178457974226976),(183,1135043461646295155),(185,9335169526511208603694),(186,846779546095403054),(187,8539508527291191690521321964757014),(191,626470506329994801637519245342),(193,101716235460654),(194,8670987648018592907310),(195,76473450479738445291233395),(197,14942272559708702466054),(198,16644882552),(199,102816485187731),(204,810744701494034478),(211,716152614697680912),(215,1085460978416599086),(216,981871590655615111),(220,1134992874514653248),(222,1013397337400287278),(223,1116996623853338792),(225,9335110967618539069486),(226,123707273224246),(228,8892366574258851520558),(229,1927667096901771295),(231,846779545893888046),(232,1823976541990764550),(233,8375664084310824402990),(234,767611684168065468537604784168),(235,8080516174183534911534),(237,67705712620636094312333345),(238,1085468126920122414),(239,720663361889591342),(243,1841990940500246534),(244,1013430326775996573),(245,37222116261340327874500438414266073222),(246,467997858884264295008499187759),(247,1058470171943985198),(253,1058442679187234862),(254,9335065931621728469106),(256,132503030833198),(257,708172733762614003680923615263),(258,8633918497493259206703),(259,123155906756641),(260,309521584070432314625576140826),(261,1040428280677720110),(262,720663361889640494),(263,26296202859673312393682958),(267,74962292894414048764092431),(268,344406966280501673539279921105297969405998),(270,810742502202130478),(271,596754804648137877254052364321),(279,9664471073),(280,1058449279075696686),(282,8670987630975223283758),(284,777502516148259315945191202842),(288,1085462628623540270),(290,91819019944070),(291,94018043199622),(292,98416089710726),(293,124804368777350),(294,9335137998015013806126),(296,8892371099301103083566),(297,1058449279075876910),(298,9298244504365405536280),(299,95117554827398),(300,99515601338502),(305,139103321661585),(306,8486322025807008301102),(307,194620672491619),(309,132496385908767),(310,15385102504420222361626),(311,76473708761182573151117469),(312,9335137998013403193390),(313,131953543487535),(314,139104127008798),(315,1085494515199189038),(316,1072109271000223747116519317550),(317,9335110967619747274798),(318,8080525187430506258478),(319,123155772538913),(320,1058448728581586990),(321,71032878246906565814698030),(322,72844680538322124657705006),(323,716157013416009774),(325,4766938248330156740082952379154478),(326,8670987648018593161262),(327,1085466478256726062),(328,8671010148971480932398),(329,1117019163707097185),(330,1085496718316118062),(332,71031291678273249297186862),(334,720663362090917934),(335,7140004938915411448747889822990368),(336,9298240006267967332398),(338,67705749572679284097679393),(339,76170997447703980284264494),(340,1058448726903808046),(342,710652542665923838552079564832),(343,1013397337668722734),(344,1116995521522630702),(345,1085496714423746606),(346,15939103901042480971832),(348,842267148361449518),(349,716158662683484206),(350,6369444191567960533318928238567470),(352,8634094157671681065006),(353,1040424433326628910),(354,581901641973834143579191197742),(355,36574286156377732552253472),(356,8671005642624014049326),(357,1040424983082360878),(359,118210050646062),(360,716158662482157614),(361,8264857497636576804897),(362,596754804648205453790531665953),(363,8633913987296629211182),(364,8633913992795328397358),(365,1072106246840982281625681518614),(367,9150566931048664883227),(368,71032730817071915744944174),(370,4746623645332425819207001845456928),(372,8671005642625155178542),(374,824246153520504879),(375,1892466),(376,986376289995808814),(377,6369444173129812637842476311650351),(382,716158662750642222),(384,16107626543),(386,1085458779393286190),(387,1135035759427559515),(388,720663361621123118),(389,9335137998015349202990),(390,6715330999843625779233),(391,10671104033),(392,916146661986501892092209881143),(393,136354878406814),(397,1053962170041901149),(401,72846082486357130966728727),(404,770202957992124550),(410,851282596369686643),(421,596758433233301089616807788576),(422,41875712444584986988392238206501191712),(426,102816485367922),(428,842273747041992818),(429,102816350888050),(431,819754100241612915),(434,48060594305462168882036760),(438,1139513520800653469),(440,284745856257174233466464870422),(443,1135035759427330109),(446,156547503123621811077211596800599508926496),(450,309521584070576447957741568032),(453,8670811987840976789619),(456,2039922),(458,1761394),(459,123155772473377),(460,842273747041992855),(478,41875712459469586383053874963440918575),(488,299616248522722925113529073690),(492,15436562490),(504,819734300642762767),(517,11806970116011398193184),(522,11437526309087280939033),(527,9335110970919221928151),(536,1085491218744606873),(538,14228750536),(540,139103322218696),(550,8560329705973458714759),(560,846825948315481241548315213846),(563,1139543210299138205),(564,132506990485703),(570,1085494517749325969),(574,1010265462141132823407404638240),(575,139103053766856),(587,1139543211977138336),(592,1670888794243072032),(609,1139543212648005808),(611,1139543211977171104),(614,131956428898385),(617,83566574952471),(628,9335115480016474161266),(642,15436316700),(643,1117021365481447511),(644,134702188298408),(645,8276139231400080858977336694308914),(650,70730241085215083955568755),(659,6288161063098064325695458599387167),(660,1139534415481421978),(661,3579439765654531617179110517549393493321203744),(667,1966263),(670,26297162157928485549760538),(671,309520072249075010235386822685),(674,702645114417455129),(681,1049465718582886446),(683,19647258430245742634549270),(688,136903761952921),(694,132506252378321),(695,1085491219952558233),(697,123709622419609),(700,72543851175597248313688179),(725,12482723887),(735,1139543212648243404),(737,9335169526510470668403),(748,1085491220020101280),(752,71031291804385585078034547),(757,720663361822449710),(765,1499250),(767,15705333875),(777,98968060395688),(786,123709286916241),(795,1085491220020134100),(803,6862837367098044964922),(806,842273747646120104),(808,9335043393282626437235),(821,98967590625448),(827,9335137989766931775669),(828,123709890977992),(829,132505379938449),(835,1058448728715903022),(847,1117015862554853409),(849,12802558334100885135386),(850,123155906150433),(865,711652313672458273),(867,134705409581170),(868,15235440754),(869,15235178610),(871,124808731189362),(874,13872496542212319518776),(886,1117019165787865203),(887,9335169523759611019379),(890,15436898419),(896,9335169523761758765171),(900,9335137998013873062076),(909,1139543211977146528),(917,1085491220019667089),(925,8080516178031825715357),(934,3449143),(935,76473450479738445626613875),(936,3547451),(937,963870386419859479),(941,3481873),(942,6899902032168378056819),(944,132506251927705),(952,3383583),(955,76473450479734596463829107),(956,3514655),(957,3547423),(960,8670983144970533838963),(972,123155771678753),(975,8892344070006086434985),(977,3383607),(981,3547447),(982,3383611),(983,3416379),(987,14020088512500852293692),(988,711649014735487006),(994,3547457),(997,1855518784363036704),(998,37783396492986988307603485),(999,14362820694),(1002,76473450434699150415782092),(1003,129206173704365),(1005,8892389116998886039767),(1008,36574286205931623916429337),(1017,3514711),(1019,1139543212648317146),(1020,3383643),(1028,6936818044912748806259),(1031,702641815480746012),(1033,1116972981198831736),(1042,15053047625036465766440),(1044,1966194),(1045,626472622171535567917967384691),(1047,11806208973589243494429),(1048,8670987648570161209459),(1049,16107913306),(1051,3416435),(1055,1116994974383554617),(1060,309521584070535900715809177632),(1061,9298001285247925452954),(1062,1135043453391888462),(1068,3416445),(1069,9335169526510873321587),(1073,3383667),(1074,626468390340871114055342456947),(1076,6936818046562150465651),(1086,9335115471219240378523),(1093,1103481976277581939),(1098,684627416971264024),(1099,9334894774494520754291),(1100,792358098593123057195991621664),(1103,711649014735486991),(1105,19647110820264355939172366),(1108,9335115471219240435867),(1117,9298244509318241714379),(1124,337597330710339236539262759284722513477661),(1127,86871620321313),(1145,65893393987035604224016527),(1146,933952),(1152,950359589014364275),(1153,9298244509318174744777),(1159,80273610948672),(1162,990912328974688403),(1167,1008886590141939808),(1172,123617277192009961460531234),(1174,5866771763054372855950),(1183,14428930095),(1193,11806479192865622130720),(1194,1400686012351053880),(1209,309521584070553915114050027549),(1215,9150593984536695742522),(1245,438260093752707001742983929873),(1254,1966314),(1259,113648177610738079072419930),(1266,9150593986729276547159),(1268,37783396492986989851140125),(1282,299616249482075199291347124249),(1297,9150598470542459920441),(1313,16644964472),(1317,2629919),(1324,3449209),(1328,26599578134303431016497166),(1330,36574286124865180886564896),(1333,96768432914478),(1335,1058448728111824942),(1336,2892091),(1338,36574286084320138245832736),(1339,6936818032266620067982),(1345,16108044518),(1347,123155906691105),(1351,11437526296992653131814),(1352,11806479192865622130736),(1357,995363693812990016),(1358,1139543212648366288),(1360,1139543212648317130),(1372,3514721),(1373,2892097),(1377,37783211994006760236449824),(1383,29319845686888028321480733),(1384,1134987379708313724),(1385,6862904954082770862138),(1388,13909362977973501091862),(1389,11843354666614263267366),(1390,26296534901072137126412313),(1392,16926990787607296603275286),(1397,309521584070549423609117614102),(1400,819735405792378934),(1406,1117015865104793657),(1409,16107421726),(1411,1966144),(1413,720663361889706131),(1414,842261101920067731),(1426,3416411),(1429,12765664863547799822362),(1432,27808651527870649867649046),(1433,15436333086),(1434,15704768542),(1436,4543789635498434097596882393235481),(1440,524335),(1445,1884224),(1447,8265123215508995563547),(1455,1135030266030686301),(1461,968361341596418201),(1463,1053962723422060682),(1464,702645114417717281),(1465,37783211921949166198521888),(1466,309520072027714081350872203293),(1473,1085497268072161425),(1477,9298275992726473170974),(1478,968361891486376071),(1482,8053899350),(1486,13651153631026661179442),(1491,1116976274834137143),(1493,9150296712869919252510),(1494,990912328639144095),(1498,85767141957691),(1499,129207784136843),(1501,8892393616199057277072),(1502,129207784038539),(1505,1139543212648317098),(1509,42041297796418856933272514776873041942),(1511,819742001720664094),(1514,2040035),(1515,1859767),(1516,1139543212648169641),(1518,309519768837001462063827255318),(1519,990912328639144083),(1520,139104060407989),(1521,93469629595694),(1525,11585073225236054728730),(1527,1085497268072218825),(1534,557135888315051691075982991500),(1535,1396207697464320022),(1541,131953543487632),(1549,113643639274792352479641625),(1554,9150598488137598763160),(1558,1013397337668722827),(1560,1013412731167121555),(1562,136905037275306),(1570,1053963273782313164),(1572,11806479192865420607517),(1573,36574286084320138514333728),(1582,1013412731167154326),(1583,134702725243050),(1586,515043509127709532471063355532),(1593,986376289995956359),(1600,26296202859679909463449626),(1605,9335137990317962666160),(1606,132502963167313),(1610,4612122915974116999197),(1612,10551929453568162258970),(1618,96718677800160054364004384),(1620,9298240006262598221958),(1624,1058466323049701515),(1630,123709354016928),(1639,4612208486017445355549),(1645,916151799441142539984130727986),(1648,309521584070549411513952870417),(1654,916113412467674390415538610231),(1656,1058449279075737739),(1657,1035951070201561121),(1659,9335137998015014060236),(1663,10551929453568162258958),(1665,277330306866150144393750085666),(1667,1139543212648267957),(1682,129205167022126),(1683,12987052816778589241376),(1693,309521584070535900715876286496),(1695,824246703410593939),(1696,103366643761299),(1702,16107651130),(1703,824246703410585742),(1707,16107618358),(1710,15704965174),(1712,12214255663),(1713,1013430876934234265),(1717,4612122915974116933661),(1718,136351656902713),(1723,8855279415932480438384),(1725,15436529718),(1728,1058448728715944075),(1734,6862891440529069260833),(1736,986403780672577695),(1738,102816485294234),(1741,1053969871657287846),(1743,106390084357094681826557981),(1744,15704997946),(1747,9298167939323516395550),(1750,1053962721878532243),(1752,1022573837773095336522956595222),(1754,16644915320),(1756,846779545021571226),(1760,1135011021960085660),(1762,98416425255046),(1768,1135039063399309484),(1769,968376734960574611),(1772,11437499272096421175334),(1773,986404327542382734),(1774,16108044352),(1775,963870386017198219),(1779,129207784546474),(1782,12617969311018801094687),(1784,1058469622188712090),(1790,15436824666),(1793,86865713946639),(1796,837768498281513018),(1797,986391134678106271),(1802,1917158),(1806,98967590600768),(1809,842260551761551502),(1813,986399381686542483),(1816,102816753819818),(1818,87421443252359),(1825,1013397337601654926),(1832,8634062633022300250250),(1836,9150233644883486842959),(1844,9298172442926029996188),(1852,16913350780),(1856,123159598211216),(1858,11806461178467179749408),(1863,10603585566),(1868,1139544862318485692),(1879,1117015867252736089),(1887,824252750724522122),(1889,16913399932),(1902,15704752156),(1906,824246703410618515),(1916,12987052816778924843040),(1918,9298240006267967209642),(1920,1116991675178483832),(1925,8043492070650799120522),(1927,711653962940539014),(1930,124806650757288),(1938,97318255845422),(1947,1035914781552861214),(1948,11437499272096421175318),(1950,1139513522210095258),(1951,810742502202212376),(1954,98967590600782),(1970,16107405340),(1971,121510666264731),(1972,777516413555760094553181634604),(1977,1916975),(1980,1916992),(1982,86871888756769),(1986,16912449583),(1997,720663362091032723),(2008,986375740105891990),(2009,1116958684795772945),(2010,13651113095329869389874),(2016,1085496717511073962),(2019,1139531664017686696),(2020,15705309280),(2023,36574286124867380379582496),(2024,96722736381093845670412320),(2027,871585959133831136440144814112),(2033,1139535512979595432),(2036,96768164479022),(2037,792727003308638254),(2038,96768433111086),(2039,4543650976844674457477683794411550),(2044,1134992873239355453),(2056,1884207),(2059,1966127),(2060,129756332163119),(2063,15704719384),(2066,15705260122),(2067,15385107038258567241778),(2074,9335137998015349203089),(2075,1139509673315147823),(2076,10469859356),(2080,981870485908709403),(2081,121510666264714),(2083,215421213946507966182341214239),(2096,74051171000361621890990112),(2098,1139540460647653546),(2099,1116992768381034553),(2101,37783396411919996394274845),(2107,9298244509318241558704),(2112,8670956114573656211590),(2115,9150422813660022513722),(2117,9298275991627162722397),(2123,1058470170803527819),(2124,9298244509318174343337),(2130,986388934446801043),(2137,74961702814824861019668632),(2139,9150548933144977547322),(2146,842273747645841542),(2147,1966310),(2151,15436873824),(2152,16913318012),(2166,9150301219222755262584),(2168,123155906789409),(2173,86871284777103),(2174,842260551761551505),(2176,6936818045460759527558),(2177,1116992773749678110),(2178,123155504037921),(2182,12483747926),(2192,8043428983966091452445),(2194,824246153520562329),(2198,96723215973969593341706272),(2200,856730677555863145197710762062),(2204,1022419930287661190),(2205,1013413282802032797),(2215,47755447819081320650424334),(2223,1085491219214500000),(2235,132503030800430),(2238,819738700904136727),(2244,1058448727910498350),(2246,1139534415279677597),(2249,136351656296505),(2263,1013410532143874201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522334 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc6ef80f90365 0x33e0058b71037a 0x5bc7618ccf1ec9 0x20cc27680cf019a) (w 0x290c1d480bd0066 0x19404a8d4d160e 0x2c0fc8017070e 0xa7a019c039021e)) (q (w 0x19601b80399576 0x23fc33680391131 0xda01cc5431092 0x2f3c01c80958e06) (w 0x23c4473838711fa 0x16c05b817e8073 0x1c4c13c8850816f 0x2dc47f8b8b07da))) (q (q (w 0x2a1c053854300da 0x2f3c4788039021e 0xe6473838711fa 0x16c2e8830b02fd) (w 0x154424c809e814f 0x2b0c5b987bb0a1a 0x2e2c65283ed1092 0x1d8444980a711fe)) (q (w 0xd2447e869b0c96 0x7541278f68813f 0x29e0e8878b0f22 0x1e8c3d68a8f0036) (w 0xf443dd817d02f2 0x22dc1f5882f06e2 0x23f430b864b013e 0x42ca04fc34911ba)))) (q (q (q (w 0x7e436184df01b6 0x1c47be40b78016 0x27c0fc80b70ec2 0x2f3c47288e70072) (w 0x5c008838711fa 0x1c0c03240398066 0x1961c3866d1132 0x88c5b585eb15a5)) (q (w 0x2994265897c80e3 0x7c4398071210e 0xe1c41f89911306 0x25f417e8646803f) (w 0x29942cd8981032a 0x7c01b897f1f9e 0xe1c41f89911306 0x3fc29f88c0803f))) (q (q (w 0x1944c986d3003e 0x260c4c88979107e 0x7e0198017070e 0x10142ca90611d31) (w 0x1c0c70e80371a0e 0x1c61c3805b0616 0x25c79c807b22f9 0x166c428899b0f56)) (q (w 0x1b4c2a18fcf0e26 0x1c438189ab006e 0x2146b64071870e 0x1c64d4838700e2) (w 0xa24025815103a9 0x4ac6ec871507ca 0x1d4452c8e990266 0x202c3688db10f56))))) (q (q (q (q (w 0x17947e78811100e 0xdc68385430b2a 0x16c18587031c3a 0x24341a48617070e) (w 0x6e403e803680f7 0xe1c03d87031356 0x160409c810480f7 0xa1c04b8661121e)) (q (w 0xf2c0b880730556 0xf9419a837f079a 0x11a4792828a80e7 0x11fc5508bc3153a) (w 0x1c3c4cd85fd0c62 0x130c3688fb50d7a 0x218c52c80731d32 0x2044403880b0ea2))) (q (q (w 0x341c2a185950bca 0xc2c3818e1d006e 0x5c1c3805b0cda 0x36401b40738692) (w 0x35b403987031356 0x267403888c300f6 0xcc00b83871352 0x33da038c039003e)) (q (w 0x175443189eb0622 0x1e43dd80370b8e 0xe1c44c870300ca 0x3e6c56840738752) (w 0x35c11182bb0bd6 0x1e61d485431092 0x2824652852b1091 0x1cc381803700f2)))) (q (q (q (w 0x1ce1d48349070e 0x12c099812b014d 0x1e8c3d683eb06e2 0x1eec01b891d119a) (w 0xe1c44c870300ca 0xea41a486170c96 0x6c07280a680f3 0x376479c804b047a)) (q (w 0xf443dd87a30f5a 0x1e407f807b9d0a 0x185c32583a900e6 0x7c1a48033002e) (w 0xc42039c0710072 0x27dc67b84bf0942 0x16542e385d50eee 0x3c045ca8d0708ce))) (q (q (w 0x1e630b805b0616 0x11f405f815d1165 0x79c04584cb0446 0x394027888d03e2) (w 0x6c18a806d02e2 0xaf4025823904d2 0x1eb43ad8ab91bb2 0x1f043e181190f46)) (q (w 0x254c5ee89d30f76 0x286c4998349070e 0x204a00dca3f07da 0xaec2f590ed1616) (w 0x1e400d8ba70446 0x12c0f3850a8037 0x4cc09587ad10c6 0xd2420c83710f76)))))) (q (q (q (q (q (w 0x26ec5dd404f87d6 0x19b450385c313a6 0x1a8c5954079911a 0x17403c89f705be) (w 0x341c2ca804f174e 0xc2c7808b9506c6 0x185c325871f00b6 0x1e646c83eb1266)) (q (w 0xaf42f3806d1cb1 0x1f0c3d187ad1572 0x1f64a989d30f76 0x2b3c2f38a7102cd) (w 0x2e9c02e888d1f66 0x1e451f908b00fa 0x281c00d88d907d6 0x7c03880731436))) (q (q (w 0xe401980170c96 0x7e187899c8037 0x18c106820b0651 0x87c16a910500da) (w 0x7e0fc829d003e 0x1c61cb805d04fd 0xcc00b801b003e 0x1f844c0401b8072)) (q (w 0x226c02880370da6 0x9bc3b0811f1326 0xe40198387044e 0x341a00fc9910036) (w 0x61c70440738e9e 0x16c42d830b0b7e 0x1e600d8033002e 0x14ec6b18703216d)))) (q (q (q (w 0x264c4b98d3b0b2a 0x7c460807901fe 0xe1c4c88979107e 0x1e600d8039002e) (w 0x26ac44e8aeb1335 0x1f66b689a90646 0x9544fc812501d5 0x2f740b8806a810b)) (q (w 0x1ae11380850412 0x1ac51f80bb1165 0x35b4028803700fa 0x89c1378761023e) (w 0x44454d406b870e 0x45f470e85491a0e 0x16c38f8387113a 0x4940398f3e813f))) (q (q (w 0x22643dd87a31e72 0x1c6c1158a23013e 0xc2c38185bf006e 0x177c1c3805b10b6) (w 0x45f456c8c1a80e7 0x266c2b78d6d113a 0x26ac38187cd006e 0x1ea04fc3871186)) (q (w 0x1cc07f809f0752 0xd2400b86170c96 0xe400d807900d6 0x288c02740738066) (w 0x3c0401b871b06c6 0x216c18587030b7e 0x192c1c3871f00b6 0x2e52027c9330c2e))))) (q (q (q (q (w 0x4542b788b3024a 0x1ef43d687f910b2 0x185c20c83710f76 0x1ac46c804f07d6) (w 0x6c03c80731352 0x1ee00b80330072 0x27dc02984ed1729 0x28fc03d8ba70ade)) (q (w 0x1cc4d488d9009e 0x185c03c834900d6 0x6c01c8033002e 0x17410a8872809f) (w 0x25e400f8d8d1182 0x7e02780390066 0x9bc3b0805100f9 0x1ae263821880a7))) (q (q (w 0xb0c03680db18c9 0x2274044854509be 0x15bc1788781052a 0x230c4d587cd1336) (w 0x7e41c389a900a6 0xd92029c10f0016 0x46409281f10612 0x33b44eb4073853a)) (q (w 0xe1c6b680850da6 0x2064222818a80f3 0x90c13389d313ee 0x118402080790472) (w 0x1fcc3d78837108a 0x3ce43d487a50f46 0x1d846b6805100e6 0x223a020c64b070e)))) (q (q (q (w 0x232a03cc8db042a 0xc5420b407ba242 0x10d203ec7c504f2 0x309439580db0b6e) (w 0x2c0fc8b71019e 0x33b403e883c810b 0x17c03c807b0752 0x3fc042856f00ba)) (q (w 0x7c03580530082 0x13c0fc800b021e 0x185c1c380390036 0x405c00dc033002e) (w 0x1d441798a90803f 0xce1f687c50f56 0xf2a01ccb410035 0x1af417d86d10146))) (q (q (w 0x1e8c3d68863151e 0x274c1a488990f76 0x25f401c80130bfa 0x4e00d801f0d2e) (w 0x1eb41e582fb151d 0x27543dd83ed0f46 0xd2434b838702da 0x25f400989d30036)) (q (w 0x4e00d86970072 0x271201cc5ab0035 0x6c34b86a5061e 0x16fc38d40418026) (w 0xcc428404f90b6 0x15bc45089d51836 0x3ed44e140538752 0x27543698033107a))))))) (q (q (q (q (q (q (w 0x23ac5a083a900a6 0x13c34b8349021e 0xe434b89d303f2 0x4400f80130082) (w 0x377a008c01b002e 0x4417740138452 0x1bdc00b4011802e 0x21c04040118022)) (q (w 0x6e00889cc802f 0x7e416982a52209 0x2ffc16b401f815a 0x7c0fa81f30232) (w 0x234a019c1f90022 0x21e201cc887042a 0x85481c40418d1e 0x447bc40418082))) (q (q (w 0x170c3ea8c4480a7 0x24fc01b405f8b76 0x1e60088da080d7 0x1ee00880011669) (w 0xf4203ec0111c29 0xb943478bb52082 0xad46468d268103 0x37643d487ab1572)) (q (w 0x6c02d82d904d2 0x14c1d480790022 0x125402181d4810f 0x1794693828908b6) (w 0xad454780750daa 0x1e8c4318a591572 0x1eec3df87c30f8a 0x141c0438315083a)))) (q (q (q (w 0x3f241d486170692 0x44029807900fa 0x36d403e8387012a 0x1741cb40438022) (w 0xac12281550576 0x7d40f980f905ae 0x10c0fc800b003e 0x6c008838700f6)) (q (w 0xdc03981108057 0x23c24b853b204a 0xe1c3b08227231a 0xdc34780768087) (w 0xe1c2b7870305ca 0x4400d83a90086 0xea4008808080e7 0x22b4092807e8103))) (q (q (w 0x1dc33b868f07ca 0x219401b82c1085e 0x2042dd85c300be 0xe1c1d4804300e6) (w 0x442ff801b00b6 0x1e4015807b00fa 0x17e0088db500a6 0x98c2b380450bb1)) (q (w 0x1c6c1d48043010a 0x17c0fc8db51c2a 0xe1c03c802b00f6 0xae00d80530022) (w 0x10e00882ef1c29 0x447b9402b8056 0xae03e86f70056 0xea45d3805d0d3d))))) (q (q (q (q (w 0x1b48af40338066 0x1d847be404589be 0xce019801a80bf 0x36d2039c9291049) (w 0x1c0c03e40778752 0x12642a380ec80f7 0x1edc4248b9d1586 0x1d411e8db50da6)) (q (w 0x21646ec8beb0096 0x4cc3d187ad10c6 0x254c5ee87bb0f7a 0x1dc1f683490022) (w 0xe1c73c807b006e 0x1e402980110056 0x8bc02e889c8097 0x14e473899d02a6))) (q (q (w 0xae008802b1cf1 0x7cc3d2817104d9 0xfb459a8033003e 0x15c00b80530056) (w 0x6c008804b03f2 0x5e03e82ef0002 0xe200fc04b0085 0x86c456402b8082)) (q (w 0x86c4504033910e 0x1d84019868f10f2 0x6c0228f790056 0x7c0fc8011002e) (w 0x1f437b80111ee6 0x5e0248cf28023 0x6e29b80111aad 0xc2200fc0111af5)))) (q (q (q (w 0x1c14471402b829a 0x618980110002 0x4019c6fb003d 0x1060088d608073) (w 0x10e008870512b9 0x600086f70071 0x2d7c5a58091219d 0x7dc0d187f70073)) (q (w 0x7ec75f8247125a 0x7c09080630dea 0x1b400080ad1fd2 0x7da024ce150036) (w 0x3afc8bb821d10fa 0x2f0c09d80191e4a 0x5cc33687f71542 0x141200cc01b0002))) (q (q (w 0x63486790d101b2 0x1c1c7d887cf07b2 0x247a025c01f0282 0x3b94876801d803a) (w 0xb4411191250bd6 0x7c02580390282 0xfb43698b388073 0xf640c690d10246)) (q (w 0xe400f87071696 0x12400f86f50032 0x668088e150002 0x1c1401cc0110239) (w 0x1c1402080190002 0x1a5c08e40198032 0x2d2a020c01112c2 0x34ec86840438086)))))) (q (q (q (q (q (w 0x2741f583b50a92 0xf6428281230f9e 0x6c2b787071c2a 0x400c804100a2) (w 0x402087050086 0x106000804101c6 0x41a024c7052021 0x89c772802b053a)) (q (w 0x358a025c0190002 0x457c2b685670106 0x14e0a0822b0862 0x440e287050095) (w 0x13b488640198032 0x14143fb90d113d2 0x1bd470a83d91bfa 0x10401c87050036))) (q (q (w 0x25d200cc0190002 0x66008801901c6 0x404434b870512c1 0x225200cc0110032) (w 0x243c0d387610436 0x3b9414e816103b6 0x44062802b0036 0x69a01cc1f90002)) (q (w 0x42944078161042a 0x1060fc802b05e2 0xe400080710035 0x3cc1dc81648097) (w 0x45dc0d98157008e 0x353c02980af0402 0x2dc40a091af0862 0x10c020804b008a)))) (q (q (q (w 0x400d802b0072 0x4400c80c503f2 0x6438280c48003 0x600090110022) (w 0x600086f70065 0xbbc00085fb003d 0x161432840018002 0x30a008c0010eba)) (q (w 0x40088d410206 0x58c4808b6e8023 0x660008d9507c6 0x200dc3530001) (w 0xff4000401f86aa 0xce1fd80008057 0x201cc2b70001 0x34940004041857e))) (q (q (w 0x11e0d680008087 0x2025c1ab0001 0x6a40004053833e 0x18e0d2800080bb) (w 0x2038c19b0001 0x68400040758326 0x1e60cb800080ef 0x203dc3db0001)) (q (w 0xf74000407d87be 0x206201800080ff 0x2041c3e30001 0x4d4000408581ee) (w 0x23e1ad8000810f 0x2048c3d30001 0xffc000409d8802 0x28e1eb8000813f))))) (q (q (q (q (w 0x2053cb0d0001 0x317c00040af9862 0x2ee0ad8000816f 0x205ecbdf0001) (w 0x36e400040bf82c6 0x3160ba80008187 0x2066ce230001 0x462400040cf830a)) (q (w 0x35e6e9800081a3 0x206cce310001 0x32c400040db8c9a 0x396715800081c7) (w 0x2075c1c30001 0x73c00040ed9e7a 0x3c60e9800081df 0x2079c1d70001))) (q (q (w 0x43f400040f783da 0x3fe880800081f3 0x2082d1390001 0x212c0004107a276) (w 0x42e6bb80008213 0x2086c2050001 0xd64000410fa12e 0x45643480008223)) (q (w 0x208bc8090001 0x3604000411f8462 0x4ae3438000824b 0x2099cbad0001) (w 0x36b40004135846a 0x4ee1cc80008273 0x20a0c73b0001 0x3840004151a0ca)))) (q (q (q (w 0x54e126800081c3 0x20aac2530001 0x29bc000415784e2 0x56e7e8800082b3) (w 0x20aec5e10001 0x33c4000415f84f6 0x59e48a800082c7 0x20b4cd910001)) (q (w 0x9f4000416d9fc6 0x5d6140800082e7 0x20bcc2850001 0x1d74000417b94ee) (w 0x5fe44b800082fb 0x2065c0cb0001 0x23cc0004181851a 0x61e14c8000830b))) (q (q (w 0x20c4c2a10001 0xaa4000418b854e 0x64e14880008323 0x20cacd950001) (w 0xdb400041978562 0x67670580008337 0x20cfc2b90001 0xb1400041a18392)) (q (w 0x6960f480008347 0x20d3c2cf0001 0x134000402d805a 0x6a662e8000809b) (w 0x20d5c2e10001 0x63c00041ada18a 0x6ce1418000831f 0x206fc0df0001)))))))) (q (q (q (q (q (q (q (w 0xe2c00041b58406 0x46e08d8000836f 0x163a000c1cb0001 0x19ac24691771916) (w 0x21c021802b0b86 0x6f612e84108377 0x2b0a0e1c0431c29 0x43445a580c10da6)) (q (w 0x1ec1f280c1831a 0x1bd4070866502a6 0x7340e380dc8393 0x17040c540dd8822) (w 0x3fb414d80dd0cf6 0x40c147800d017a 0x47c0be819521f6 0xfe406040bd81be))) (q (q (w 0x14c8688b4b0a0a 0x54c33281c9017a 0x431c0d086f501c2 0x5b45e140c18386) (w 0x257464c88e681bb 0x40e3e2877b0836 0x23c457e811b1339 0x40c4088fd712ce)) (q (w 0x45dc06e8395006e 0x14c0b9831500da 0x1ec04183e502e2 0x38c364810e8237) (w 0x3fac09481872102 0x23c14786131fda 0x684060811b003e 0x228a047c1c3218e)))) (q (q (q (w 0x23c70a40c18752 0x4ac05e8186811f 0x3ac03081af0156 0x81c8788a8700a6) (w 0x18686381a10086 0x4aa00bc08f002e 0x6d2047c043017a 0x1bc79b841b1496)) (q (w 0xbc2b087530a62 0x3643fa871d0a76 0xf942088103016e 0x1412037c043006e) (w 0x43448678b4b1ad6 0x1ec445871d0a76 0x3cc18a806f022a 0x23c0b880530096))) (q (q (w 0x30d40308153006a 0x1be40d080431f82 0x5c863839117aa 0x1bd40d540179c2a) (w 0x10c095811102f2 0x644090839c80c3 0x37420880d904b2 0x3cc10080db00f6)) (q (w 0x50403080470096 0x1452030c04303ba 0x21c0dd848d01ca 0x18470a406f8b86) (w 0x204a00bc017218e 0x2edc067401d803a 0x23c05f80ce811f 0x3c2c0c88104816f))))) (q (q (q (q (w 0x5c404580de81b7 0x4aa06ec1e103ca 0x1bd436584e91ece 0x10c5e1866d02ae) (w 0x2de37a80b681cb 0x1de4403800101cd 0xe5401b81b50ee2 0x2ccc6bd80e5016e)) (q (w 0xe448678017218e 0x61a000c017016e 0x6bc06780ab020a 0x48788a87001e) (w 0x431c00b8043016e 0x2ef406f40019c2a 0x5c37a80cf011e 0x670a80010bf6))) (q (q (w 0x3e006809d01dd 0x400bc1a70dd9 0x2ae05b8e14813b 0xb240c380b101bd) (w 0x27402e8e1501cf 0xea40ad40eb8002 0x1f5c821873881df 0x7c3638f150cea)) (q (w 0x1412087c16d00f6 0x43445a5818d20d6 0x2c40ac810f219e 0x3fac18a808f0496) (w 0xb24073807500ee 0x40d380370086 0x27670a80eb013a 0xa4c0a680b103ed)))) (q (q (q (w 0x4840688e1481d7 0x18c03b801d0162 0x27400090cf01d6 0x3bf4740814e813b) (w 0x7c439781c70bba 0x38407d858d0c26 0x5f40568901026a 0x47c0ca86f51062)) (q (w 0x10c07380df0256 0x402e809d034e 0x2dc07340019c2a 0x27405b8390815b) (w 0x27437d8e150002 0x10c728819e8003 0x374409b879e813b 0x3405985290b6e))) (q (q (w 0x38409a84ff02ce 0x5f40ca80df1bce 0x1bb405f809d0032 0x5f204ec6f50002) (w 0x27604e80050386 0x38e07186c903dd 0x62c0c486cf0349 0x9c7f682e3051e)) (q (w 0x6540fe80e3030e 0x10c06f812b023e 0x38e70a80278002 0x3ae055809d813a) (w 0x22fc4bb83f90835 0xb0207dc95d038a 0x9941ca86cb0302 0x20c86381a1051e)))))) (q (q (q (q (q (w 0x27407581c3032a 0x42040128538813b 0x139419e846502b2 0x107c2f885f501a6) (w 0x198c00081530dda 0x1bd407082e71bce 0x1bb43ed85f081a7 0x34c0c480350d52)) (q (w 0x38407985850b0e 0x12c37a80010cc6 0x2ac0e1809d1c2a 0x34e6058410806b) (w 0xfc2075c0ef11cd 0x23d2087c1e31932 0x3743b887bb225a 0x1e40de40dd89a6))) (q (q (w 0xba40aa8feb04ca 0x15cc11b41158086 0x161435485f10bee 0x3f04029866301c2) (w 0x46e02180f300da 0x86010802301a1 0x35b406e855712b9 0x3cdc01d88928047)) (q (w 0x1d4c01188e311fa 0x84081809b0fea 0x1ec0c8837f07ca 0x3c4365824b1e2a) (w 0x3f0418a91770236 0x5c4023804b01e6 0xdc0d08043013a 0xd400090c7072a)))) (q (q (q (w 0x6c478781b28047 0x1b48bb8f150066 0x394365811500f6 0x431c0d08023011e) (w 0x385401a809d0086 0x9c02980148047 0x9e011800b0dda 0x2ef40674035816e)) (q (w 0x9c06f812b0d96 0x4dc467403b806a 0x27c0788f1502ca 0x2760fc80330382) (w 0x1ec00f828f218d 0x6440108feb013a 0x23c00a810500f2 0x10c01380350076))) (q (q (w 0x17c46740158046 0x385200fc1f9008a 0x440c44015802a 0x10c095866301c2) (w 0x2f2011c6f51506 0x1bd4021812b1786 0x8e0118e150342 0x8c863811b1c29)) (q (w 0xe4405586f50002 0x5e00b8015802a 0x5c00a805d01c5 0x2d2c56e81228047) (w 0xc540688e4304d2 0x92c7f580b10322 0x47407380cf00ee 0xdc00080430592))))) (q (q (q (q (w 0x8c00b8015034e 0x4ac70a40179c2a 0x7c40f980b11b8a 0x5c0fc801503be) (w 0x92c0c883088047 0x18c03b8e15019e 0x5c0fc802300ba 0x446e04017802a)) (q (w 0x4d4095811f00a2 0x198c61a8391015a 0x5c00a800117aa 0x17404740118086) (w 0x5c00a8bd50022 0x1bd45de40119c2a 0x37c0958111035a 0x10c00880010062))) (q (q (w 0x1845eb808e8003 0x38540088001218e 0x4629389668003 0x273200ac6790b19) (w 0x4dc87d40178086 0x37c000800f02d6 0x3e00b817d032a 0xb8c011c62b1fd9)) (q (w 0x5f40ca811f001a 0x400b800f0312 0x3c09b816a801f 0x2fc0be80050166) (w 0x3e00b800101be 0x9e0bf81950c25 0x3e414800f1399 0x230c4ce88071b3d)))) (q (q (q (w 0x33fc07a87711356 0x239c5c582c68063 0x3fa404581970062 0xf9483b86310c4e) (w 0x26740dc8384806b 0x232445f403b9356 0x4262022c97512ee 0x1c0c28a405fa2ee)) (q (w 0x18602180870002 0x85c3fa82db0075 0x35b47578a611bda 0xd40a1806d03d6) (w 0xf9459a80450262 0x19ac1bf8033037e 0xdc042804300be 0x1f142058216806b))) (q (q (w 0x4c431387f514c2 0x14ec01788bb1bda 0x15b433c86370b1e 0x13fc01b80351206) (w 0x184002813909f6 0x45b781bb09ce 0x2cd40438085001e 0x19aa017c04307ca)) (q (w 0x214076870304a2 0x39e418387b6806b 0x3a143de8859204a 0x35746da80ab9ef2) (w 0x1fc1f2802f0066 0x17fc01a805f0cd6 0x214000800f0086 0xd61bb80aa805f))))))) (q (q (q (q (q (q (w 0xd46ae407f9ef2 0x2b631e844c8157 0x32044088ef9169d 0x4c47bc83a905b6) (w 0x119c6ae8db504ea 0x67c09380ad0872 0x3f1c00d87330b2a 0x944037866b0a12)) (q (w 0x3c0008703006e 0xcfc02185ff010a 0x4092037c02f0122 0xea416d883d1f6a) (w 0x3de459a8d5d0262 0x49c19f8e790da6 0x67c38180371b6a 0x17c335801b00c2))) (q (q (w 0xbc0428001001e 0x9aa00dc04300de 0xf454380cb0d1e 0x3c021801b003e) (w 0x9e01380828037 0x4ac0ca82950c25 0x6c000800f04ee 0x2e2c5ba88b6805f)) (q (w 0x239c88188ef11fe 0x17e00d8082807b 0x654147855320ed 0x6c13b802700fa) (w 0x3c017805f0002 0x357401a8db4801f 0xea4107401b9ef2 0x400782ee804f)))) (q (q (q (w 0x1c4445c8d02801f 0xfdc624841d0a8e 0xea405c8e850da6 0x3de473c8a590f76) (w 0x1dd43b88d5d1b6a 0x20ac017cb35021e 0xdc128866b06c6 0x49c38180ad060a)) (q (w 0x185c029804b033e 0x28c04281710002 0x1a6c02185ff001e 0x2cac4f24035802e) (w 0x1dcc3ba8177164a 0x2b202fcc990262 0x1e4233819f024e 0xc6c02f40618002))) (q (q (w 0x17e01b8d5d1f92 0x17c431780b30289 0x9a421d859504c6 0x14f4598901f0a76) (w 0x28143ba810115c2 0x326409883a909da 0x17c6ae8db5204a 0x5c47bc8037010e)) (q (w 0x94433580610362 0x5c04280010e06 0xd400780430bfe 0x202fc043166a) (w 0x141c08040618e06 0x357464c81310eea 0x440c6d38fee80df 0x36d473c86d300de))))) (q (q (q (q (w 0x4094502901e80df 0x2ac01b8761166a 0xdc6da8f7900de 0x5c401a805f00c2) (w 0xd600b8043001e 0x1e4036820b033d 0xd400f90f1150e 0x5e0078001002e)) (q (w 0x39e47e4850700b1 0xd66ae8db51ef2 0x5e000801705dd 0x9646548081022d) (w 0x34a021c07900e2 0x3d4487405985c6 0x1ec38183e5006e 0x227c57887b90492))) (q (q (w 0x12c00b80011026 0x267202fc00f008e 0x349c4b388f101ea 0x149404d406f899a) (w 0x195411b87310e02 0x16ec2bc858900aa 0xdc081881100de 0x45c317870307ca)) (q (w 0xcf460581830546 0x14c0b8817f02be 0x3c07983150096 0x22c01081910326) (w 0x49c5f18029032e 0x15602f8001002e 0x164037cc0b022d 0x3cc02f819300aa)))) (q (q (q (w 0x5c007800100a6 0x4dc787815880ab 0x2b6c077405982d6 0x9a46ab8a43160e) (w 0x61419f80d100bf 0x23c0b6807d80f6 0x5c02c804300aa 0x2c1a02cc001001e)) (q (w 0x1dc43dd80fb1d0a 0x22c0cb831503c6 0x112043cbe31fda 0x21c04581970062) (w 0x2c1a018c03717c6 0x22c0cb8d57004e 0x1a248984027806e 0x5d418a81031002))) (q (q (w 0x2340188269004e 0xf9401e8061006e 0x5c021805502e2 0x10c03e8059001e) (w 0x9e0078055002e 0x2c1a018c08100dd 0xf946ab8b0301ea 0x20cc0b79026807b)) (q (w 0xcfc58181e30ee6 0xdc018803d00f6 0x2f8c04581970e06 0x64c09381b11fd6) (w 0x402a8027000a 0x273400b800f02e2 0x9e73490b2800b 0x2f0c33681511e29)))))) (q (q (q (q (q (w 0xf605981608063 0xec369809b0559 0xf941bf841b1356 0x320201dc7710f76) (w 0x4407d809b1ada 0xec03d833f06ea 0x1d343dd88071fae 0x36408787750ee2)) (q (w 0x23c408986368023 0x16542d6853b1756 0x440c4b983f91896 0x23fc5c588b711ce) (w 0x1c0c01b801111c6 0x1c5f180d9032e 0xf409381910042 0xc5403682010062))) (q (q (w 0x12c0238fc101e6 0x9dc007817100a6 0x460008017000a 0x23a018c17f0061) (w 0x3c00b80110046 0x18ac06840238002 0x23c011806d1e1e 0x14000800f0022)) (q (w 0x43c07588e28047 0x336c41e87c50ef6 0xdc019807b067e 0xacc0cb87031e2a) (w 0x64c09381b117c6 0x23c2fe80310046 0x9dc00781710022 0x460008017000a)))) (q (q (q (w 0x8e062802b0331 0x366c3538151005d 0xd8c5f180370052 0xf400381270e06) (w 0x11c079806d0402 0x5c430b80530096 0x1413b869b001e 0x1e0088001002e)) (q (w 0x36d43b883a90f95 0x3de459a810f1aba 0x1c0c18a806d006e 0x3c0b8817f0046) (w 0x400b800504ee 0x1e403f40238022 0x29ac0cb8d5d1fd6 0x1c0088017001e))) (q (q (w 0x3046ae40298046 0x2f8c7bc808b032e 0x1e4038803d024e 0xc540368b350036) (w 0x4400380230052 0x3c0b88001000a 0x27408b4005802e 0x68c06d80211816)) (q (w 0x1c4021808f1fd6 0x1e000805300f2 0x32c7b281ff160d 0x5c00780071efa) (w 0x2a1a003c9cd000a 0x1e47f54011803e 0x7c00890f100da 0x5c0078005000e))))) (q (q (q (q (w 0x4382800105de 0x1e37b8000800b 0x1600086f70009 0x214007c02d1051) (w 0x2732008c0050002 0x17c7f64017836e 0x45c09582e3067e 0x1400881a7009a)) (q (w 0x377200dc9cd0002 0x95c09580af16e2 0x7c40ef83971b8a 0x5c00d81f9041a) (w 0x4416581a7009a 0x417780050002 0x44130800e8023 0x95a008c0050002))) (q (q (w 0x18c00080850596 0x3c00bc00500ee 0x1bdc00280010022 0xa54026400f8002) (w 0x88c76e4011834e 0x407c05780a7006a 0x39e481286d30fc2 0xdc00880191aba)) (q (w 0x2140a3819702fe 0x32412b81a7009a 0x96c1208017000e 0x69c000804d04c2) (w 0x4177800f000a 0x4044000c0010e0a 0x1c4c22e8072800b 0x1eec4228e850e22)))) (q (q (q (w 0x22a2003c6d30752 0x2f0c3368aa10146 0x3dcc000400f8fee 0x5e74780008023) (w 0x1a5c3b887bb0279 0x4c404a401983ca 0x1400080190037 0xd2a00cc011002e)) (q (w 0x19b474c87090da2 0xac81a8f44803f 0x274c8c98b83003e 0x640508e030132) (w 0x16c00b80050002 0x1437b80110cda 0x200cc001202e 0x3584000401fa02e))) (q (q (w 0x200cc0190043 0xc5c00340239682 0x271c0f2914f0ee2 0x419c4e9801b1222) (w 0x1bdc011869713aa 0x6400286170002 0x4747801f0d36 0x6637b8004800f)) (q (w 0x6e4cb9193208d 0x10542a483ad12a9 0x1c0c00d80368047 0x28400c82ff05f2) (w 0x3a3c0008007000a 0x404438280210002 0x1a5c13540058002 0x160028001003e))))))))) (q (q (q (q (q (q (w 0x5a003c3370d61 0x91c0be4005800a 0x7c401280b4802f 0x37140fb401b83e6) (w 0x7ca010c001016a 0x4e05281f70026 0x5f41af82610259 0x52c0fb4029821a)) (q (w 0x57400080b5002e 0x3e400b402b800a 0x66c1cb827f0026 0x7c40f980250016) (w 0x332009c00503f2 0xb600480f9016a 0x72017c68b0215 0x57400b401d8e0a))) (q (q (w 0x3abc1de4017800a 0x31c5ec4031806e 0x7dc11d866b0212 0xb40ce80f705ba) (w 0x3fc69f814905da 0x1bec000801d035a 0xd65eb87f6803b 0x1400e8707012d)) (q (w 0xbdc011401d803e 0xb442688a114ea 0x2584833801700ca 0x274c38189c10a86) (w 0x40447b980050dee 0x271438280010d2e 0x1a5c00f8b412022 0x89443c40238002)))) (q (q (q (w 0x29d4463831918e6 0xd344ea884d192a 0x274c4b0906700ca 0x150c01187050dee) (w 0x274c5a087031382 0x7c7b980050dee 0x434b89c52022 0x231c2ce837c8047)) (q (w 0x8c02e80751386 0x274c38189c10a86 0x404448889c50dee 0x1a5c3488695000a) (w 0x1c33540238002 0x3a40c784dd0c7a 0x9fc0b480390cae 0x371401680fd033a))) (q (q (w 0x7404b80170036 0x94005801f0002 0x8c0fc81f103e6 0xb40184007800a) (w 0x2c0008013002e 0x7e40f881f3004a 0x1c00286f70046 0x1e00090110e0a)) (q (w 0x15a009c06702f9 0x1e0118001000e 0x400380750f31 0x7ca003c023000a) (w 0x4c014401d8152 0xac11680d68027 0x1c1c0038005002e 0x2d411681f0803f))))) (q (q (q (q (w 0xa66ed80fd0047 0x9745f7827317f9 0x195c044802ba022 0x371404181090072) (w 0x37c4116862503e2 0x5a400a842f0a52 0x7c04b80170052 0xb60028001000e)) (q (w 0x195c12e812f2031 0x20c08485ed0072 0x4cc01680210036 0x5c014852902d2) (w 0x7c04b80070002 0x8c0fb4021800a 0x840d680831d7e 0x14000801f012e))) (q (q (w 0x3b481b4021800e 0x1bdc01340238002 0x8c80b901109be 0x7c46e280830072) (w 0x7c0038001045a 0xa6002815d0042 0xfc4e984ed1795 0x1a5c5a0874f1386)) (q (w 0x404437b8d6d202e 0x46401b80070002 0xfc69d89d2805b 0x2d0480886f72326) (w 0xf940168f850d2e 0x2d400d81f702f6 0x5c0ae80370052 0x8400f80050002)))) (q (q (q (w 0x6b475f8082803f 0x141168c2d03e2 0xd41804029800e 0x91c041402d8002) (w 0x4ec0fb4031835a 0x3704175866100d2 0xc4020812502c6 0x7da016c005005a)) (q (w 0xb40048149016a 0x4010801f0052 0x137c23a4009800a 0x3405a90172022) (w 0x2ec000801702ba 0x140838033013e 0x4ea00fc009000e 0x3b9401880218082))) (q (q (w 0x2411381a9003e 0x26a2004c007000a 0x26ac8be899b15d6 0x3dca00fcd6d113a) (w 0x2004c0010012 0x8b400e402d81aa 0x274c01f8c4a803b 0xf9436886971682)) (q (w 0x19b43a787370e62 0x35b40168037202e 0x74001801b0032 0x400280070012) (w 0x21347fc8c4a8063 0x1a5c5a089d3007e 0x400d82270062 0xdc003801d0006)))))) (q (q (q (q (w 0x2400c8d6d005a 0x1240008f73000a 0x5c00940038002 0x7cc05781f1027e) (w 0x1400391af0456 0xe00180098002 0x2684455821111a1 0x404986f70d2a)) (q (w 0x4e00180070012 0x371404180390045 0x7cc0128007185a 0x1400181f903e2) (w 0x195c26d802a802f 0x164c00a80890822 0x30c0008df100a2 0x30b46e280830072))) (q (q (w 0xa418680fd000e 0x7e40f881f3004a 0x5c00480050006 0x340c78026802b) (w 0x405c26f915f066e 0xe40098017002a 0x40148083061a 0x30b46e280090016)) (q (w 0x7c40f98025000e 0x3dcc002800303f2 0x840ae40098002 0x7cc0128001016a) (w 0x7e4002800903e2 0x1ea001c0110006 0x95c12382590822 0x1dc03a80630492)))) (q (q (q (w 0xba004c0050006 0x41258009001e 0x14001807700c6 0x402790168017) (w 0x14003822d001b 0x309465e85da801f 0x3c80b872b09be 0x1d4000800b171a)) (q (w 0x1c116800300ba 0x1a005c019000a 0x1982006c019001a 0x122c5f086ef0146) (w 0x405c42d866d0e9e 0x1740318001001a 0x1c00c80050006 0x3600f806a800f))) (q (q (w 0x27544e1831919c1 0x3e463887913a6 0x1d402e800d0d2e 0x2c00c80070092) (w 0x3dcc00280030002 0x3c5a0400b8002 0x1c0048e350d2e 0x17403a80010032)) (q (w 0x3dcc002800b0006 0x480882ef0002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  intro h55 h59 h61 h95 h96 h97 h103 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522334 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3741,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z781,Z4136,Z781,Z781⟩,Z1535,Z2525⟩,⟨⟨Z288,Z3910,Z288,Z288⟩,Z966,Z1867,Z2804⟩,⟨⟨(R u65 Z450 65),Z3981,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1150 u31 31),(R Z2114 u97 97),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z628,Z4055,Z628,Z628⟩,(R u82 Z1332 82),Z2307,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z797,Z4152,Z797,Z797⟩,(R u34 (R u1 Z1663 1) 34),(R u123 Z2622 123)⟩,⟨⟨Z320,(R Z3928 u103 103),Z320,Z320⟩,(R u82 Z1008 82),(R u98 Z1936 98),(R u55 Z2865 55)⟩,⟨⟨Z519,Z4004,Z519,Z519⟩,Z1197,(R u98 Z2160 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z656,(R Z4073 u96 96),Z656,Z656⟩,Z1395,Z2337,Z3564⟩⟩,⟨⟨⟨Z184,Z3849,Z184,Z184⟩,(R u18 (R u1 Z838 1) 18),Z1754,Z2690⟩,⟨⟨Z379,Z3945,Z379,Z379⟩,Z1070,Z2013,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z544,Z4020,Z544,Z544⟩,Z1236,Z2228,Z3319⟩,⟨⟨Z703,(R Z4103 u103 103),Z703,Z703⟩,(R Z1442 u96 96),Z2362,Z3617⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z910 82),(R u34 Z1815 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z408 1),Z3963,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1109 82),(R Z2058 u103 103),Z2992⟩,⟨⟨Z590,(R Z4038 u103 103),Z590,Z590⟩,Z1286,Z2257,Z3424⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4119,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R Z1498 u125 125),Z2450,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z785,Z4140,Z785,Z785⟩,(R Z1547 u96 96),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R Z298 u66 66),Z3914,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z974 18),Z1898,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z471,Z3985,Z471,Z471⟩,Z1167,(R u34 Z2122 34),(R u123 Z3068 123)⟩,⟨⟨Z634,Z4059,Z634,Z634⟩,Z1344,(R (R Z2323 u111 111) u125 125),Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z808,Z4156,Z808,Z808⟩,(R u34 Z1719 34),(R u123 Z2634 123)⟩,⟨⟨Z331,Z3933,Z331,Z331⟩,(R u82 Z1012 82),(R u98 Z1943 98),Z2901⟩,⟨⟨Z525,Z4008,Z525,Z525⟩,Z1205,Z2170,Z3220⟩,⟨⟨Z660,(R Z4077 u96 96),Z660,Z660⟩,Z1401,Z2343,Z3578⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3860,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z864 65) 82),Z1780,Z2699⟩,⟨⟨Z389,Z3950,Z389,Z389⟩,(R u18 Z1077 18),Z2019,(R u123 Z2952 123)⟩,⟨⟨Z550,Z4025,Z550,Z550⟩,Z1248,Z2233,Z3327⟩,⟨⟨Z715,(R Z4107 u103 103),Z715,Z715⟩,Z1464,Z2367,Z3632⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3897,(R u65 Z233 65),(R u65 Z233 65)⟩,Z917,(R u98 Z1828 98),Z2773⟩,⟨⟨(R u1 Z421 1),Z3967,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1119 82),Z2067,Z3004⟩,⟨⟨Z614,Z4042,Z614,Z614⟩,(R u18 Z1299 18),Z2265,Z3451⟩,⟨⟨Z751,Z4123,Z751,Z751⟩,Z1502,(R (R Z2460 u47 47) u64 64),Z3703⟩⟩⟩,⟨⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨Z789,Z4144,Z789,Z789⟩,(R Z1552 u96 96),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z305,Z3918,Z305,Z305⟩,(R u18 Z984 18),(R u34 Z1906 34),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z498,(R Z3993 u103 103),Z498,Z498⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2137 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z646,Z4063,Z646,Z646⟩,(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3524⟩⟩,⟨⟨⟨Z139,Z3824,Z139,Z139⟩,⟨Z816,Z4160,Z816,Z816⟩,(R u98 Z1737 98),Z2647⟩,⟨⟨Z343,Z3937,Z343,Z343⟩,Z1051,(R u55 Z1961 55),(R Z2908 u119 119)⟩,⟨⟨Z531,Z4012,Z531,Z531⟩,Z1215,(R (R Z2195 u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z666,Z4083,Z666,Z666⟩,Z1407,Z2349,Z3593⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3864,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z894 18),(R (R Z1794 u97 97) u103 103),Z2706⟩,⟨⟨Z398,Z3955,Z398,Z398⟩,(R u18 Z1088 18),Z2034,Z2965⟩,⟨⟨Z557,Z4029,Z557,Z557⟩,Z1262,Z2243,Z3339⟩,⟨⟨Z719,(R Z4111 u103 103),Z719,Z719⟩,(R (R Z1473 u31 31) u61 61),Z2371,Z3639⟩⟩,⟨⟨⟨Z249,Z3901,Z249,Z249⟩,Z948,(R u98 Z1838 98),Z2783⟩,⟨⟨(R u65 Z434 65),Z3972,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,Z2083,Z3015⟩,⟨⟨Z618,Z4046,Z618,Z618⟩,(R u82 Z1316 82),Z2269,Z3460⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z4128,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,Z1510,(R (R Z2482 u111 111) u128 128),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z793,Z4148,Z793,Z793⟩,(R (R Z1629 u31 31) u64 64),Z2598⟩,⟨⟨Z310,Z3923,Z310,Z310⟩,(R u82 Z998 82),(R u34 Z1922 34),(R u55 Z2829 55)⟩,⟨⟨Z512,Z3997,Z512,Z512⟩,Z1190,(R u98 Z2152 98),Z3111⟩,⟨⟨Z651,(R Z4068 u96 96),Z651,Z651⟩,(R u123 Z1383 123),Z2331,Z3547⟩⟩,⟨⟨⟨Z158,Z3837,Z158,Z158⟩,⟨(R Z827 u96 96),Z4164,(R Z827 u96 96),(R Z827 u96 96)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2670⟩,⟨⟨Z353,Z3941,Z353,Z353⟩,Z1063,(R u55 Z1974 55),Z2922⟩,⟨⟨Z539,Z4016,Z539,Z539⟩,(R Z1229 u96 96),(R Z2218 u111 111),(R Z3228 u125 125)⟩,⟨⟨Z694,Z4095,Z694,Z694⟩,Z1423,Z2357,Z3613⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3874,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z903 82),(R u34 Z1810 34),Z2745⟩,⟨⟨Z403,Z3959,Z403,Z403⟩,(R u18 Z1095 18),Z2054,Z2977⟩,⟨⟨Z565,Z4033,Z565,Z565⟩,Z1274,Z2253,Z3385⟩,⟨⟨Z723,Z4115,Z723,Z723⟩,(R Z1494 u95 95),Z2377,Z3656⟩⟩,⟨⟨⟨Z275,(R Z3906 u103 103),Z275,Z275⟩,Z961,Z1850,Z2794⟩,⟨⟨(R u65 Z443 65),Z3977,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u55 Z1139 55),Z2094,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z624,(R Z4050 u96 96),Z624,Z624⟩,(R u82 Z1325 82),(R (R Z2297 u47 47) u61 61),Z3465⟩,⟨⟨Z777,Z4132,Z777,Z777⟩,Z1516,(R (R Z2486 u111 111) u128 128),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3745,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z782,Z4137,Z782,Z782⟩,Z1536,(R Z2538 u97 97)⟩,⟨⟨Z293,Z3911,Z293,Z293⟩,Z967,Z1875,Z2805⟩,⟨⟨(R u65 Z452 65),Z3982,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1156,(R Z2115 u97 97),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z630,Z4056,Z630,Z630⟩,(R u82 Z1334 82),Z2309,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z804,Z4153,Z804,Z804⟩,(R u34 (R u1 Z1666 1) 34),Z2624⟩,⟨⟨Z323,Z3929,Z323,Z323⟩,(R u82 Z1009 82),(R u98 Z1937 98),(R u55 Z2866 55)⟩,⟨⟨Z520,Z4005,Z520,Z520⟩,Z1199,(R u98 Z2161 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z657,(R Z4074 u96 96),Z657,Z657⟩,Z1397,Z2339,Z3572⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,(R u18 (R u1 Z840 1) 18),Z1763,Z2691⟩,⟨⟨Z383,(R Z3946 u96 96),Z383,Z383⟩,Z1072,Z2015,(R u123 Z2940 123)⟩,⟨⟨Z545,(R Z4022 u103 103),Z545,Z545⟩,Z1239,Z2229,Z3321⟩,⟨⟨Z704,(R Z4104 u103 103),Z704,Z704⟩,(R Z1443 u96 96),Z2363,Z3618⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z912 82),Z1824,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z411 1),Z3964,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1113 82),(R Z2059 u103 103),Z2997⟩,⟨⟨Z594,Z4039,Z594,Z594⟩,Z1288,Z2258,Z3427⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4120,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z786,Z4141,Z786,Z786⟩,(R Z1548 u96 96),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z300,Z3915,Z300,Z300⟩,(R u18 Z981 18),(R (R Z1900 u97 97) u103 103),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R Z484 u2 2),Z3986,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3071⟩,⟨⟨Z637,Z4060,Z637,Z637⟩,(R Z1362 u31 31),(R Z2324 u111 111),Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z810,Z4157,Z810,Z810⟩,(R u34 (R Z1729 u2 2) 34),(R u123 Z2635 123)⟩,⟨⟨Z332,Z3934,Z332,Z332⟩,Z1023,(R u98 Z1944 98),Z2904⟩,⟨⟨Z528,Z4009,Z528,Z528⟩,Z1211,Z2174,Z3221⟩,⟨⟨Z663,(R Z4078 u96 96),Z663,Z663⟩,Z1403,Z2344,Z3579⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3861,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 (R u65 Z866 65) 82),Z1781,Z2700⟩,⟨⟨Z391,Z3951,Z391,Z391⟩,(R u18 Z1082 18),Z2020,(R u123 Z2953 123)⟩,⟨⟨Z551,Z4026,Z551,Z551⟩,Z1251,Z2235,Z3328⟩,⟨⟨Z716,(R Z4108 u103 103),Z716,Z716⟩,(R (R Z1469 u31 31) u61 61),Z2368,Z3633⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3898,(R u65 Z237 65),(R u65 Z237 65)⟩,Z922,(R u98 Z1829 98),Z2776⟩,⟨⟨(R u1 Z423 1),(R Z3969 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1120 82),Z2070,Z3010⟩,⟨⟨Z615,Z4043,Z615,Z615⟩,(R u18 Z1303 18),Z2266,Z3452⟩,⟨⟨Z752,Z4124,Z752,Z752⟩,Z1503,Z2472,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z790,Z4145,Z790,Z790⟩,Z1617,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z307,Z3919,Z307,Z307⟩,(R u18 Z985 18),(R u34 Z1911 34),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z501,(R Z3994 u103 103),Z501,Z501⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z647,Z4064,Z647,Z647⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3525⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z818,Z4161,Z818,Z818⟩,(R u98 Z1739 98),Z2655⟩,⟨⟨(R Z348 u103 103),Z3938,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1052,(R u55 Z1964 55),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z532,Z4013,Z532,Z532⟩,Z1218,(R (R Z2196 u47 47) u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z669,Z4085,Z669,Z669⟩,Z1412,Z2351,Z3594⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3866,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 (R Z900 u2 2) 18),(R (R Z1795 u97 97) u103 103),(R u55 Z2712 55)⟩,⟨⟨Z399,Z3956,Z399,Z399⟩,(R u18 Z1089 18),Z2051,Z2966⟩,⟨⟨Z558,Z4030,Z558,Z558⟩,Z1267,Z2247,Z3341⟩,⟨⟨Z720,(R Z4112 u103 103),Z720,Z720⟩,Z1478,Z2374,Z3641⟩⟩,⟨⟨⟨Z261,Z3902,Z261,Z261⟩,Z949,(R u98 Z1839 98),Z2787⟩,⟨⟨(R u65 Z437 65),Z3974,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1130,Z2086,Z3016⟩,⟨⟨Z620,Z4047,Z620,Z620⟩,(R u82 Z1319 82),Z2270,Z3462⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4129,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1513,(R Z2483 u111 111),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z794,Z4149,Z794,Z794⟩,(R (R Z1630 u31 31) u64 64),(R u55 Z2600 55)⟩,⟨⟨Z315,Z3924,Z315,Z315⟩,(R u82 Z999 82),(R u34 Z1923 34),Z2859⟩,⟨⟨Z513,Z3998,Z513,Z513⟩,Z1191,(R u98 Z2154 98),Z3113⟩,⟨⟨Z652,(R Z4069 u96 96),Z652,Z652⟩,(R u123 Z1387 123),Z2332,Z3553⟩⟩,⟨⟨⟨Z159,Z3840,Z159,Z159⟩,⟨(R Z829 u96 96),Z4165,(R Z829 u96 96),(R Z829 u96 96)⟩,Z1746,Z2678⟩,⟨⟨Z363,Z3942,Z363,Z363⟩,Z1064,(R u55 Z1977 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z541,Z4017,Z541,Z541⟩,(R Z1230 u96 96),Z2223,(R Z3229 u128 128)⟩,⟨⟨Z695,Z4097,Z695,Z695⟩,Z1428,Z2358,Z3614⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3875,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z906 82),(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z404,Z3960,Z404,Z404⟩,(R u82 Z1103 82),Z2055,Z2978⟩,⟨⟨Z571,Z4034,Z571,Z571⟩,Z1280,Z2254,Z3395⟩,⟨⟨Z724,Z4116,Z724,Z724⟩,(R (R Z1495 u95 95) u125 125),Z2380,Z3661⟩⟩,⟨⟨⟨Z277,Z3907,Z277,Z277⟩,Z962,Z1852,Z2795⟩,⟨⟨(R u65 Z446 65),Z3978,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u55 Z1142 55),Z2097,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z625,Z4051,Z625,Z625⟩,(R u82 Z1328 82),(R (R Z2299 u47 47) u61 61),Z3467⟩,⟨⟨Z778,Z4133,Z778,Z778⟩,Z1532,(R Z2487 u128 128),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,Z4138,Z783,Z783⟩,Z1545,(R Z2539 u97 97)⟩,⟨⟨(R Z295 u66 66),Z3912,(R Z295 u66 66),(R Z295 u66 66)⟩,Z970,Z1886,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z455,Z3983,Z455,Z455⟩,Z1158,Z2117,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z632,Z4057,Z632,Z632⟩,Z1337,Z2311,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z805,Z4154,Z805,Z805⟩,(R u34 (R u1 Z1668 1) 34),(R u123 Z2628 123)⟩,⟨⟨Z328,Z3930,Z328,Z328⟩,(R u82 Z1010 82),(R u98 Z1938 98),(R u55 Z2869 55)⟩,⟨⟨Z522,Z4006,Z522,Z522⟩,Z1200,(R u98 Z2163 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z658,(R Z4075 u96 96),Z658,Z658⟩,Z1399,Z2341,Z3574⟩⟩,⟨⟨⟨Z187,Z3858,Z187,Z187⟩,(R u82 (R u65 Z859 65) 82),Z1764,Z2692⟩,⟨⟨Z386,Z3947,Z386,Z386⟩,Z1074,Z2016,(R u123 Z2941 123)⟩,⟨⟨Z546,Z4023,Z546,Z546⟩,Z1242,Z2230,Z3323⟩,⟨⟨Z705,(R Z4105 u103 103),Z705,Z705⟩,(R Z1445 u96 96),Z2364,Z3619⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3895,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z914 82),(R u98 Z1826 98),Z2753⟩,⟨⟨(R u1 Z417 1),Z3965,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1114 82),(R Z2060 u103 103),Z2998⟩,⟨⟨Z612,Z4040,Z612,Z612⟩,(R u18 Z1290 18),Z2261,Z3434⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4121,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1500,(R (R Z2458 u47 47) u64 64),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z787,Z4142,Z787,Z787⟩,(R Z1549 u96 96),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z302,Z3916,Z302,Z302⟩,(R u18 Z982 18),(R (R Z1901 u97 97) u103 103),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z486,(R Z3987 u96 96),Z486,Z486⟩,(R Z1178 u119 119),(R u34 Z2128 34),Z3087⟩,⟨⟨Z638,Z4061,Z638,Z638⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3510⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z812,Z4158,Z812,Z812⟩,(R u98 Z1735 98),(R u123 Z2640 123)⟩,⟨⟨Z334,Z3935,Z334,Z334⟩,Z1038,(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z529,Z4010,Z529,Z529⟩,Z1212,(R (R Z2191 u47 47) u59 59),Z3222⟩,⟨⟨Z664,(R Z4079 u103 103),Z664,Z664⟩,Z1404,Z2345,Z3589⟩⟩,⟨⟨⟨Z194,Z3862,Z194,Z194⟩,(R u18 Z886 18),Z1782,(R u55 Z2701 55)⟩,⟨⟨Z392,Z3952,Z392,Z392⟩,(R u18 Z1083 18),Z2021,(R u123 Z2954 123)⟩,⟨⟨Z555,Z4027,Z555,Z555⟩,Z1256,Z2240,Z3333⟩,⟨⟨Z717,(R Z4109 u103 103),Z717,Z717⟩,(R (R Z1470 u31 31) u61 61),Z2369,Z3635⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3899,(R u65 Z238 65),(R u65 Z238 65)⟩,Z926,(R u98 Z1836 98),Z2781⟩,⟨⟨(R u1 Z424 1),Z3970,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1121 82),Z2076,Z3012⟩,⟨⟨Z616,Z4044,Z616,Z616⟩,(R u18 Z1305 18),Z2267,Z3456⟩,⟨⟨(R Z771 u95 95),Z4125,(R Z771 u95 95),(R Z771 u95 95)⟩,Z1504,Z2476,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3769,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z791,Z4146,Z791,Z791⟩,Z1618,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z308,Z3921,Z308,Z308⟩,Z995,(R u34 Z1916 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R Z509 u66 66),Z3995,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1182,(R u98 Z2148 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z648,(R Z4065 u96 96),Z648,Z648⟩,Z1381,Z2329,Z3536⟩⟩,⟨⟨⟨Z146,Z3833,Z146,Z146⟩,⟨Z821,Z4162,Z821,Z821⟩,(R u98 Z1740 98),Z2656⟩,⟨⟨(R Z349 u103 103),Z3939,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1053,(R u55 Z1968 55),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z533,Z4014,Z533,Z533⟩,Z1224,(R u123 Z2199 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z670,Z4091,Z670,Z670⟩,Z1413,Z2354,Z3595⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3868,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z901 82),Z1799,Z2732⟩,⟨⟨Z400,Z3957,Z400,Z400⟩,(R u18 Z1093 18),Z2052,Z2968⟩,⟨⟨Z562,Z4031,Z562,Z562⟩,Z1268,Z2250,Z3372⟩,⟨⟨Z721,(R Z4113 u103 103),Z721,Z721⟩,Z1479,Z2375,Z3644⟩⟩,⟨⟨⟨Z262,(R Z3903 u96 96),Z262,Z262⟩,Z950,(R u98 Z1840 98),Z2788⟩,⟨⟨(R u65 Z440 65),Z3975,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1135,Z2089,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z621,Z4048,Z621,Z621⟩,(R u82 Z1322 82),Z2273,Z3463⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z4130,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1514,(R (R Z2484 u111 111) u128 128),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3793,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z795,Z4150,Z795,Z795⟩,(R (R Z1631 u31 31) u64 64),(R u55 Z2601 55)⟩,⟨⟨Z317,(R Z3925 u96 96),Z317,Z317⟩,(R u82 Z1000 82),(R u34 Z1924 34),(R u55 Z2860 55)⟩,⟨⟨Z516,Z3999,Z516,Z516⟩,Z1192,(R u98 Z2157 98),(R Z3123 u128 128)⟩,⟨⟨Z653,(R Z4070 u96 96),Z653,Z653⟩,(R Z1388 u95 95),Z2333,Z3559⟩⟩,⟨⟨⟨Z172,Z3841,Z172,Z172⟩,⟨(R u18 (R u1 Z833 1) 18),Z4166,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1751,Z2679⟩,⟨⟨Z377,Z3943,Z377,Z377⟩,Z1065,(R Z1980 u47 47),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z542,Z4018,Z542,Z542⟩,(R Z1234 u96 96),Z2224,Z3317⟩,⟨⟨Z700,Z4099,Z700,Z700⟩,Z1436,Z2359,Z3615⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z907 82),(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z405,Z3961,Z405,Z405⟩,(R u82 Z1107 82),Z2056,Z2989⟩,⟨⟨Z574,(R Z4035 u96 96),Z574,Z574⟩,Z1283,Z2255,Z3399⟩,⟨⟨Z729,Z4117,Z729,Z729⟩,(R (R Z1496 u95 95) u125 125),Z2381,Z3670⟩⟩,⟨⟨⟨Z282,Z3908,Z282,Z282⟩,Z964,Z1854,Z2800⟩,⟨⟨(R u65 Z447 65),Z3979,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u55 Z1145 55),Z2102,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z626,(R Z4053 u103 103),Z626,Z626⟩,(R u82 Z1329 82),(R (R Z2300 u47 47) u61 61),Z3488⟩,⟨⟨Z779,Z4134,Z779,Z779⟩,Z1533,Z2488,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z784,Z4139,Z784,Z784⟩,Z1546,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨(R Z296 u66 66),Z3913,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z971 18),Z1887,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z459,Z3984,Z459,Z459⟩,Z1161,(R u34 Z2119 34),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z633,Z4058,Z633,Z633⟩,Z1341,Z2320,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z807,Z4155,Z807,Z807⟩,(R u34 (R u1 Z1669 1) 34),(R u123 Z2629 123)⟩,⟨⟨Z329,Z3931,Z329,Z329⟩,(R u82 Z1011 82),(R u98 Z1942 98),Z2898⟩,⟨⟨Z524,Z4007,Z524,Z524⟩,Z1202,Z2166,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z659,(R Z4076 u96 96),Z659,Z659⟩,Z1400,Z2342,Z3575⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3859,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R u65 Z862 65) 82),Z1769,Z2697⟩,⟨⟨Z388,(R Z3949 u103 103),Z388,Z388⟩,Z1076,Z2018,Z2947⟩,⟨⟨Z547,Z4024,Z547,Z547⟩,Z1247,Z2231,Z3325⟩,⟨⟨Z713,(R Z4106 u103 103),Z713,Z713⟩,Z1447,Z2365,Z3620⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3896,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),Z2762⟩,⟨⟨(R u1 Z420 1),(R Z3966 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1115 82),Z2064,Z3003⟩,⟨⟨Z613,Z4041,Z613,Z613⟩,(R u18 Z1293 18),Z2262,Z3439⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4122,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1501,(R (R Z2459 u47 47) u64 64),Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3763,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z788,Z4143,Z788,Z788⟩,(R Z1550 u96 96),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z304,Z3917,Z304,Z304⟩,(R u18 Z983 18),Z1905,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z497,(R Z3988 u96 96),Z497,Z497⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z645,Z4062,Z645,Z645⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z814,Z4159,Z814,Z814⟩,(R u98 Z1736 98),(R Z2643 u119 119)⟩,⟨⟨Z340,Z3936,Z340,Z340⟩,Z1046,(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z530,Z4011,Z530,Z530⟩,Z1214,(R (R Z2193 u47 47) u59 59),Z3223⟩,⟨⟨Z665,Z4081,Z665,Z665⟩,Z1406,Z2348,Z3591⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3863,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z890 18),(R (R Z1793 u97 97) u103 103),(R u55 Z2704 55)⟩,⟨⟨Z395,Z3954,Z395,Z395⟩,(R u18 Z1087 18),Z2031,Z2958⟩,⟨⟨Z556,Z4028,Z556,Z556⟩,Z1259,Z2242,Z3337⟩,⟨⟨Z718,(R Z4110 u103 103),Z718,Z718⟩,(R (R Z1471 u31 31) u61 61),Z2370,Z3637⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3900,(R u65 Z239 65),(R u65 Z239 65)⟩,Z940,(R u98 Z1837 98),Z2782⟩,⟨⟨(R u1 Z426 1),Z3971,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1126,Z2080,Z3013⟩,⟨⟨Z617,Z4045,Z617,Z617⟩,Z1311,Z2268,Z3458⟩,⟨⟨(R Z772 u111 111),Z4127,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1506,Z2479,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3771,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z792,Z4147,Z792,Z792⟩,(R (R Z1628 u31 31) u64 64),Z2594⟩,⟨⟨Z309,Z3922,Z309,Z309⟩,(R u82 Z997 82),(R u34 Z1918 34),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R Z510 u66 66),Z3996,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1187,(R u98 Z2151 98),(R u123 Z3105 123)⟩,⟨⟨Z650,(R (R Z4067 u96 96) u103 103),Z650,Z650⟩,(R u123 Z1382 123),Z2330,Z3546⟩⟩,⟨⟨⟨Z147,Z3835,Z147,Z147⟩,⟨(R Z824 u96 96),Z4163,(R Z824 u96 96),(R Z824 u96 96)⟩,(R u98 Z1742 98),Z2667⟩,⟨⟨(R Z352 u103 103),Z3940,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1058,(R u55 Z1970 55),Z2912⟩,⟨⟨Z536,Z4015,Z536,Z536⟩,Z1227,(R u123 Z2204 123),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z671,Z4093,Z671,Z671⟩,Z1414,Z2356,Z3596⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3873,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z902 82),(R u34 Z1800 34),Z2736⟩,⟨⟨Z401,Z3958,Z401,Z401⟩,(R u18 Z1094 18),Z2053,Z2969⟩,⟨⟨Z564,Z4032,Z564,Z564⟩,Z1273,Z2252,Z3384⟩,⟨⟨Z722,Z4114,Z722,Z722⟩,Z1481,Z2376,Z3651⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3904,(R Z272 u2 2),(R Z272 u2 2)⟩,Z960,(R u98 Z1841 98),Z2793⟩,⟨⟨(R u65 Z441 65),Z3976,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u55 Z1136 55),Z2091,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z622,Z4049,Z622,Z622⟩,(R u82 Z1323 82),Z2276,Z3464⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4131,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1515,(R (R Z2485 u111 111) u128 128),Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z796,Z4151,Z796,Z796⟩,(R Z1632 u64 64),(R u55 Z2606 55)⟩,⟨⟨Z318,Z3926,Z318,Z318⟩,(R u82 Z1007 82),(R u98 Z1932 98),(R u55 Z2863 55)⟩,⟨⟨Z518,Z4000,Z518,Z518⟩,Z1196,(R u98 Z2158 98),Z3177⟩,⟨⟨Z654,(R Z4072 u96 96),Z654,Z654⟩,Z1394,Z2335,Z3560⟩⟩,⟨⟨⟨Z176,Z3848,Z176,Z176⟩,⟨(R u18 (R u1 Z836 1) 18),Z4167,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1753,Z2680⟩,⟨⟨Z378,Z3944,Z378,Z378⟩,Z1069,Z2011,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z543,(R Z4019 u96 96),Z543,Z543⟩,Z1235,Z2226,Z3318⟩,⟨⟨Z702,Z4101,Z702,Z702⟩,Z1440,Z2361,Z3616⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3878,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z909 82),(R u34 Z1814 34),(R Z2749 u119 119)⟩,⟨⟨Z406,Z3962,Z406,Z406⟩,(R u82 Z1108 82),Z2057,Z2991⟩,⟨⟨Z588,Z4036,Z588,Z588⟩,Z1285,Z2256,Z3413⟩,⟨⟨Z735,Z4118,Z735,Z735⟩,(R (R Z1497 u95 95) u125 125),Z2435,Z3680⟩⟩,⟨⟨⟨Z287,Z3909,Z287,Z287⟩,Z965,Z1866,Z2802⟩,⟨⟨(R u65 Z449 65),Z3980,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u55 Z1148 55),Z2103,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z627,Z4054,Z627,Z627⟩,(R u82 Z1331 82),(R (R Z2302 u47 47) u61 61),Z3489⟩,⟨⟨Z780,Z4135,Z780,Z780⟩,Z1534,Z2511,Z3739⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
