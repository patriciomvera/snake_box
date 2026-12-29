import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2568800 : Store4 := (node (node (node (node (node (lf 155655) (lf 1433647) (lf 1728595) (lf 3440927)) (node (lf 936845490254872712) (lf 12416622771) (lf 1117012018962530504) (lf 3424599)) (node (lf 7969822190145161560200) (lf 1414163272303001626) (lf 132506789404841) (lf 1245208)) (node (lf 56628540203047) (lf 127008023044231) (lf 134156727894226) (lf 56628540203047))) (node (node (lf 11208417415) (lf 62125695688745) (lf 120410953375891) (lf 3244331)) (node (lf 7748434236364146507923) (lf 1396146674501828646) (lf 120410617757850) (lf 3309923)) (node (lf 102814874558603) (lf 4094124061) (lf 1630361895557480490) (lf 105565330604086)) (node (lf 7046766631) (lf 15638012041) (lf 134706416484532) (lf 7046766631))) (node (node (lf 11476770955) (lf 132504104607913) (lf 14832836821) (lf 3506487)) (node (lf 5838921751) (lf 66524816023607) (lf 194621209395299) (lf 3244397)) (node (lf 8117288054694580748428) (lf 1532079) (lf 130307900154029) (lf 119859653066816)) (node (lf 58827026571307) (lf 128656552321162) (lf 7852630109) (lf 58827026571307))) (node (node (lf 122891) (lf 102816485367955) (lf 118211661586583) (lf 3195205)) (node (lf 101715094462613) (lf 136902151184565) (lf 1044962122311188646) (lf 3219847)) (node (lf 4362346521) (lf 869298094524989600) (lf 1085497268139327664) (lf 1982578)) (node (lf 1053937981860438154) (lf 14832738445) (lf 3195139) (lf 1053937981860438154)))) (node (node (node (lf 1204363) (lf 25841409253391) (lf 50033618214931) (lf 3178785)) (node (lf 5570224147) (lf 12685090997) (lf 51133398278219) (lf 3178841)) (node (lf 6107144219) (lf 12685107371) (lf 136905372803241) (lf 136349643374616)) (node (lf 10847144912192706764806) (lf 5973286983) (lf 2007157) (lf 10847144912192706764806))) (node (node (lf 10268778631) (lf 11216124826914795126824) (lf 981902380739747986) (lf 3440943)) (node (lf 99516339658901) (lf 12416639155) (lf 6241869853) (lf 3457383)) (node (lf 120409073868939) (lf 106115557187757) (lf 1062978719843958954) (lf 126456051843126)) (node (lf 11879653543) (lf 7181279307) (lf 13872528070710125199448) (lf 11879653543))) (node (node (lf 13624270987) (lf 1466419) (lf 14832803989) (lf 3391803)) (node (lf 118207768879251) (lf 66524816023605) (lf 16242262243) (lf 3482023)) (node (lf 8117414157133615890572) (lf 35738222010417) (lf 130307833036972) (lf 131954281152576)) (node (lf 58827026554891) (lf 6241755211) (lf 1711438234930479164) (lf 58827026554891))) (node (node (lf 3154239495) (lf 133603213598867) (lf 118211594469526) (lf 3244363)) (node (lf 119307280507017) (lf 136902151184537) (lf 66528037642343) (lf 3359103)) (node (lf 12953329821) (lf 1745097) (lf 1990771) (lf 136354877866086)) (node (lf 7315234859) (lf 5033746447) (lf 3293443) (lf 7315234859)))) (node (node (node (lf 2617368583) (lf 1360112928808026126) (lf 12470512453668838203410) (lf 3227941)) (node (lf 10403094675) (lf 16443220149) (lf 1558296054712582170) (lf 3490139)) (node (lf 3959644171) (lf 846779546229620890) (lf 1117020816129196200) (lf 119857237147676)) (node (lf 127005875298439) (lf 7047159881) (lf 8121131093) (lf 127005875298439))) (node (node (lf 110512261243017) (lf 11879702697) (lf 6241820755) (lf 3178801)) (node (lf 1237015) (lf 100617327796375) (lf 121510666338508) (lf 3309929)) (node (lf 981886983751221386) (lf 106115557138589) (lf 1941613) (lf 105565599039546)) (node (lf 12416589993) (lf 58829979607051) (lf 136905641238745) (lf 12416589993))) (node (node (lf 7453250302387237781643) (lf 32439284424723) (lf 48934106587159) (lf 3375425)) (node (lf 118209782145171) (lf 94300641436780481642561560) (lf 1612345848116297766) (lf 3539315)) (node (lf 1812127759) (lf 11806492703664571351088) (lf 62129454063665) (lf 1753174)) (node (lf 102815948431499) (lf 14027432139) (lf 1056889) (lf 102815948431499))) (node (node (lf 95667109314694) (lf 1089973376486105234) (lf 12691900403601361141784) (lf 3457359)) (node (lf 119307280490633) (lf 9150418326558640242840) (lf 66527500754985) (lf 3473791)) (node (lf 1482921) (lf 5839069255) (lf 1666395641519816786) (lf 1482921)) (node (lf 12684992683) (lf 183623408467982) (lf 3482023) (lf 12684992683)))) (node (node (node (lf 13355786375) (lf 1450033) (lf 133605361361107) (lf 3162407)) (node (lf 14161207443) (lf 31339772796967) (lf 120960977617098) (lf 3318163)) (node (lf 50031738707979) (lf 35738222026781) (lf 58830516477995) (lf 1425454)) (node (lf 1035927981531652230) (lf 13490512009) (lf 136905641320629) (lf 1035927981531652230))) (node (node (lf 2885902347) (lf 12953460909) (lf 14564368595) (lf 3277107)) (node (lf 5838659603) (lf 35737953558581) (lf 1859683) (lf 3441003)) (node (lf 121508719730843) (lf 1581243) (lf 7584194605) (lf 128655343566906)) (node (lf 15637749897) (lf 129206375243915) (lf 136905574121656) (lf 15637749897))) (node (node (lf 11611119757) (lf 11289920813158069854226) (lf 1540279456911376406) (lf 3506497)) (node (lf 963870385950048390) (lf 101717107875993) (lf 128108608643239) (lf 3375481)) (node (lf 157231907782670) (lf 12953559225) (lf 13577380161131920359472) (lf 136354072559706)) (node (lf 129205167055019) (lf 14832771277) (lf 8658034753) (lf 129205167055019))) (node (node (lf 936836692953890952) (lf 4094074931) (lf 119311441666201) (lf 3342673)) (node (lf 7969714099905612644488) (lf 33539064422427) (lf 13282196222757367775272) (lf 102264782405656)) (node (lf 30239724216359) (lf 56630687883271) (lf 134706483716307) (lf 30239724216359)) (node (lf 12684992653) (lf 1513271052884082760) (lf 3211543) (lf 12684992653))))) (node (node (node (node (lf 141838208024582) (lf 26941189349415) (lf 50033618231379) (lf 3473695)) (node (lf 1204243) (lf 12685058227) (lf 977398781112287384) (lf 3473751)) (node (lf 1269787) (lf 1414163272302936090) (lf 136904835915977) (lf 126454038577176)) (node (lf 56628003266567) (lf 117661167575174) (lf 134156727894194) (lf 56628003266567))) (node (node (lf 13355901063) (lf 62126769446959) (lf 133605092909203) (lf 3309867)) (node (lf 86321931657363) (lf 1396146674501828630) (lf 1810525) (lf 3342691)) (node (lf 120407060603019) (lf 4362575925) (lf 129207851638955) (lf 117659958689846)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 136355885252788) (lf 3825606697))) (node (node (lf 13624254603) (lf 16174686377) (lf 16443449557) (lf 3522871)) (node (lf 47832446984199) (lf 31339772715033) (lf 133606435250403) (lf 3285391)) (node (lf 8117414157133615939732) (lf 1499311) (lf 132507057627309) (lf 1572928)) (node (lf 58827831877675) (lf 128657491845258) (lf 7852630077) (lf 58827831877675))) (node (node (lf 3154239499) (lf 133603213615283) (lf 118761685926086) (lf 3227973)) (node (lf 119307280507029) (lf 136901614280857) (lf 127558852591782) (lf 3375485)) (node (lf 1297071879269613592) (lf 630857) (lf 132506990543024) (lf 2031736)) (node (lf 1417261) (lf 15906480269) (lf 3227907) (lf 1417261)))) (node (node (node (lf 9799024774) (lf 1360113478899417126) (lf 63227757748243) (lf 3277089)) (node (lf 3422773267) (lf 12416622741) (lf 51133398278171) (lf 3293529)) (node (lf 50031738724379) (lf 12550824107) (lf 132506789159081) (lf 100066027552796)) (node (lf 127005875314855) (lf 7047028807) (lf 8121131123) (lf 127005875314855))) (node (node (lf 11342651529) (lf 11216124835161333661736) (lf 1089988771796639890) (lf 3457327)) (node (lf 117108525703317) (lf 101717107957911) (lf 12839352759550854397980) (lf 3539303)) (node (lf 837755303000948874) (lf 106115557187741) (lf 129758144315562) (lf 128655075131446)) (node (lf 12416524455) (lf 7181393995) (lf 13872528070710125199416) (lf 12416524455))) (node (node (lf 11476885643) (lf 32439284441139) (lf 16443416725) (lf 3473723)) (node (lf 100615582834823) (lf 66524816023593) (lf 1892455) (lf 3539313)) (node (lf 2214813719) (lf 35738222010401) (lf 131957301805228) (lf 133053792796736)) (node (lf 58827831861259) (lf 6241787981) (lf 1711438234930348092) (lf 58827831861259))) (node (node (lf 385039) (lf 837769598330101906) (lf 1777753) (lf 3342667)) (node (lf 119309428007063) (lf 136901614182553) (lf 62129454243913) (lf 3383707)) (node (lf 12953329817) (lf 1745101) (lf 64329148555315) (lf 131957099724906)) (node (lf 7315267629) (lf 183623811153990) (lf 3326211) (lf 7315267629)))) (node (node (node (lf 2617434119) (lf 11879702699) (lf 120410953392339) (lf 3260709)) (node (lf 12013707411) (lf 16443154581) (lf 1558295504352788506) (lf 3539291)) (node (lf 6107127819) (lf 1548349) (lf 1117024664621220008) (lf 1277980)) (node (lf 819750800968704134) (lf 14027399367) (lf 8121131061) (lf 819750800968704134))) (node (node (lf 1138699) (lf 132503030849705) (lf 7852433491) (lf 3211569)) (node (lf 3691192343) (lf 12282290327) (lf 121510666338460) (lf 3342697)) (node (lf 1286173) (lf 106115557073053) (lf 7584194667) (lf 119859250413626)) (node (lf 11879653513) (lf 12175328519691929477130) (lf 136905641107641) (lf 11879653513))) (node (node (lf 10537246859) (lf 63225878470707) (lf 47834326425623) (lf 3408193)) (node (lf 118209782145159) (lf 101717107974297) (lf 1612345848116068390) (lf 3309941)) (node (lf 157232310468630) (lf 11806492703664571351072) (lf 13577380161132188991568) (lf 1785946)) (node (lf 129205167038635) (lf 14832738507) (lf 1056881) (lf 129205167038635))) (node (node (lf 11879424137) (lf 1089973376620322962) (lf 136903762043093) (lf 3490127)) (node (lf 119309428007061) (lf 1531963) (lf 66528037642313) (lf 3506559)) (node (lf 1482925) (lf 56630687899719) (lf 1666395641519816754) (lf 1482925)) (node (lf 15906218155) (lf 1712209) (lf 3514795) (lf 15906218155)))) (node (node (node (lf 10134610055) (lf 35737416622125) (lf 120410819158163) (lf 3211559)) (node (lf 12013756563) (lf 31339772796951) (lf 990912328639266970) (lf 3514795)) (node (lf 85232590957988797898440714) (lf 4362575931) (lf 1630362445917470794) (lf 131953073193006)) (node (lf 1384489) (lf 14564335817) (lf 134706483601589) (lf 1384489))) (node (node (lf 5033385995) (lf 132504104607917) (lf 14832804051) (lf 3309875)) (node (lf 47832446984211) (lf 66524279136309) (lf 63229100089443) (lf 3457387)) (node (lf 103914386137229) (lf 1581239) (lf 13429734148749316948012) (lf 131953878499386)) (node (lf 8560118009301034123400) (lf 129207314768011) (lf 136905573990584) (lf 8560118009301034123400))) (node (node (lf 13758603405) (lf 11289920815357093109778) (lf 1540278906820018198) (lf 3522881)) (node (lf 1253401) (lf 136901614297257) (lf 128108608413863) (lf 3424633)) (node (lf 1318945) (lf 12953559217) (lf 132507057856689) (lf 1884262)) (node (lf 129204361715851) (lf 15906513101) (lf 8657969217) (lf 129204361715851))) (node (node (lf 936845489046913160) (lf 7852171315) (lf 136903762043033) (lf 3162451)) (node (lf 7969822190145161576596) (lf 32439015923739) (lf 13282196226605859799080) (lf 105563317338136)) (node (lf 56628003282983) (lf 127008023060679) (lf 134706483716275) (lf 56628003282983)) (node (lf 15906349229) (lf 16174948557) (lf 3244315) (lf 15906349229))))) (node (node (node (node (lf 1138823) (lf 26941189349391) (lf 63227757764691) (lf 3490079)) (node (lf 1812127763) (lf 12148170901) (lf 1117012018828214424) (lf 3490135)) (node (lf 1946378251) (lf 1414162721943142426) (lf 136904835915945) (lf 128653061865496)) (node (lf 56628540137479) (lf 126457260597382) (lf 134156727763122) (lf 56628540137479))) (node (node (lf 13356032135) (lf 62126769446957) (lf 133605361344659) (lf 3359023)) (node (lf 99516071190675) (lf 1396146674501730326) (lf 6241869909) (lf 3359079)) (node (lf 120409073885339) (lf 4362575917) (lf 129758144512202) (lf 119858981978166)) (node (lf 7046832169) (lf 1663051) (lf 2039929) (lf 7046832169))) (node (node (lf 10403045515) (lf 16174817457) (lf 14564368533) (lf 3211577)) (node (lf 84023517546404981246148614) (lf 66524279136297) (lf 15705358563) (lf 3375473)) (node (lf 8117414157133615939724) (lf 105565600006318) (lf 131957302051020) (lf 126456722931776)) (node (lf 32438747488267) (lf 1679437) (lf 7852499005) (lf 32438747488267))) (node (node (lf 3154239495) (lf 133602810945683) (lf 118761685926038) (lf 3293509)) (node (lf 101715631349911) (lf 106115288604825) (lf 127008761233574) (lf 3391869)) (node (lf 10805813401) (lf 178126521466952) (lf 132506722107568) (lf 128658296356966)) (node (lf 3288703019) (lf 8707854109071898132620) (lf 3260675) (lf 3288703019)))) (node (node (node (lf 1105927) (lf 1360113478899417102) (lf 12470404365078758055954) (lf 3178789)) (node (lf 5570256915) (lf 16443187381) (lf 1558296054712647754) (lf 3342681)) (node (lf 3959644179) (lf 12550824091) (lf 136904835670185) (lf 102265050841116)) (node (lf 127004935774343) (lf 5973352521) (lf 7852679253) (lf 127004935774343))) (node (node (lf 13490135177) (lf 11879702701) (lf 1089990970819895442) (lf 3506479)) (node (lf 954862087250813074) (lf 12416639143) (lf 121510733455517) (lf 3178857)) (node (lf 981886983818403986) (lf 103916399665309) (lf 1062978719843958954) (lf 131953610063926)) (node (lf 11342766217) (lf 6107521035) (lf 13872528070710125068344) (lf 11342766217))) (node (node (lf 13624369291) (lf 63225610018867) (lf 9003002018649834406036) (lf 3522875)) (node (lf 118207768879239) (lf 66524816023577) (lf 56631493189671) (lf 3391859)) (node (lf 2214813711) (lf 35738221944865) (lf 1974385) (lf 136352327729216)) (node (lf 10994736874783114616842) (lf 7315529805) (lf 1711438234393477180) (lf 10994736874783114616842))) (node (node (lf 11745222795) (lf 1089973376620331187) (lf 66526426882133) (lf 3359055)) (node (lf 119307817394325) (lf 7084382990303170461848) (lf 62129454243881) (lf 3408255)) (node (lf 160532187676712) (lf 14228750536) (lf 64329148424243) (lf 136355146301546)) (node (lf 7315365933) (lf 183623811153934) (lf 3350935) (lf 7315365933)))) (node (node (node (lf 4764917767) (lf 11745452199) (lf 133605092925651) (lf 3309861)) (node (lf 10403111059) (lf 9002857885867424759956) (lf 121510733439179) (lf 3244381)) (node (lf 6107389979) (lf 35738222026805) (lf 1925227) (lf 126454307012636)) (node (lf 1035923583082487942) (lf 14564270279) (lf 13724918087124272185396) (lf 1035923583082487942))) (node (node (lf 1812062219) (lf 12953460911) (lf 6241853525) (lf 3244337)) (node (lf 5838675991) (lf 828762948696850582) (lf 121510666272924) (lf 3359083)) (node (lf 51131384569883) (lf 864795044787683500) (lf 7315742765) (lf 1523770)) (node (lf 15637815465) (lf 129207314784459) (lf 136904835801273) (lf 15637815465))) (node (node (lf 95118293049483) (lf 63225610002451) (lf 1540279456911474758) (lf 3440961)) (node (lf 819738705199775878) (lf 136901614297269) (lf 1612345298024710182) (lf 3342709)) (node (lf 157232310468622) (lf 11806492703664571285536) (lf 13577380161132188991536) (lf 126458467762266)) (node (lf 129204227498123) (lf 15906480331) (lf 1056833) (lf 129204227498123))) (node (node (lf 14027202697) (lf 1482805) (lf 119311441764505) (lf 3539279)) (node (lf 119309428007049) (lf 33539064487979) (lf 66528037642281) (lf 3539327)) (node (lf 12081004712) (lf 6912925767) (lf 1666395641519685682) (lf 12081004712)) (node (lf 12685025453) (lf 7583965261) (lf 3547567) (lf 12685025453)))) (node (node (node (lf 11208351879) (lf 62125695688749) (lf 133604958691475) (lf 3309863)) (node (lf 14161240211) (lf 31339772698647) (lf 120960977617050) (lf 3162467)) (node (lf 102814874558611) (lf 4094124085) (lf 1630362445917470762) (lf 136351119769646)) (node (lf 3288670247) (lf 15638077641) (lf 136905641074869) (lf 3288670247))) (node (node (lf 5033517067) (lf 16174686381) (lf 16443416787) (lf 3424567)) (node (lf 3691175943) (lf 35737953558569) (lf 194620672491619) (lf 3506539)) (node (lf 121508719730837) (lf 1581231) (lf 132507057873101) (lf 136351925076026)) (node (lf 1400875) (lf 128657491853515) (lf 1121530463204868280) (lf 1400875))) (node (node (lf 1171471) (lf 100617462112403) (lf 119311441748167) (lf 3547567)) (node (lf 31338296188951) (lf 136901614297241) (lf 127558852821190) (lf 3449251)) (node (lf 2214830105) (lf 12953526449) (lf 132506990739664) (lf 1917034)) (node (lf 129205167022219) (lf 14027432077) (lf 3162371) (lf 129205167022219))) (node (node (lf 936845490254889100) (lf 4094107701) (lf 136903762026649) (lf 3293523)) (node (lf 7969822186296669536392) (lf 11584825526706189451290) (lf 136905372803303) (lf 117657945423896)) (node (lf 56628540153895) (lf 118210990497927) (lf 134706483585203) (lf 56628540153895)) (node (lf 15906218125) (lf 16174948553) (lf 3359007) (lf 15906218125))))) (node (node (node (node (lf 1204359) (lf 26941189316623) (lf 63228026216531) (lf 3522847)) (node (lf 3422740499) (lf 16443154611) (lf 1794139) (lf 3539287)) (node (lf 3959660571) (lf 12685107379) (lf 136905372803273) (lf 131951596797976)) (node (lf 10847144907794660253702) (lf 1646665) (lf 133605831098546) (lf 10847144907794660253702))) (node (node (lf 7305658333200028598407) (lf 62126769446953) (lf 1089990970954121427) (lf 3408175)) (node (lf 117108257235091) (lf 1396146124410372118) (lf 6241869901) (lf 3424615)) (node (lf 120409073868947) (lf 4362575901) (lf 129758144512170) (lf 1490998)) (node (lf 7046897705) (lf 6107537483) (lf 66528306077753) (lf 7046897705))) (node (node (lf 11476787339) (lf 8855301943827497320616) (lf 16443482325) (lf 3359035)) (node (lf 100615582834835) (lf 66524279136281) (lf 16242229475) (lf 3457393)) (node (lf 8117414155484147122316) (lf 1581121) (lf 131957302050988) (lf 128655746220096)) (node (lf 58827831894059) (lf 5436448843) (lf 1711438234930479196) (lf 58827831894059))) (node (node (lf 122887) (lf 133602945163411) (lf 118761685827734) (lf 3342661)) (node (lf 101715094462601) (lf 136902151184553) (lf 1908841) (lf 3416479)) (node (lf 106113677893785) (lf 1679561) (lf 1085497268139327664) (lf 131956831289446)) (node (lf 4094009387) (lf 5436432399) (lf 3285391) (lf 4094009387)))) (node (node (node (lf 1543626759) (lf 1360113478899384334) (lf 12470512451469814947858) (lf 3195173)) (node (lf 5570453523) (lf 12685058197) (lf 1558296054712647706) (lf 3391835)) (node (lf 6107127827) (lf 12550758555) (lf 1080992019110232232) (lf 105563585773596)) (node (lf 127005338427527) (lf 7047094345) (lf 7852679221) (lf 127005338427527))) (node (node (lf 13490266249) (lf 132503030849709) (lf 5973385299) (lf 3522863)) (node (lf 954862087519248530) (lf 12282388631) (lf 121510733389981) (lf 3211625)) (node (lf 981886983818403978) (lf 103916399599773) (lf 129207784521898) (lf 136351656640566)) (node (lf 15637749927) (lf 7181262859) (lf 13872528070709319761976) (lf 15637749927))) (node (node (lf 13624500363) (lf 63225878454323) (lf 1761367) (lf 3350935)) (node (lf 118209782161559) (lf 94298575369917379513745432) (lf 1612345848116297798) (lf 3424627)) (node (lf 2214780943) (lf 35737953509409) (lf 62129722695729) (lf 119861129461846)) (node (lf 10994736881380184383498) (lf 7315628109) (lf 3129472) (lf 10994736881380184383498))) (node (node (lf 11745222791) (lf 1089971177462849682) (lf 66526426882121) (lf 3440975)) (node (lf 101715094446217) (lf 9150449853405433594024) (lf 66527500755017) (lf 3441023)) (node (lf 1417385) (lf 1630279) (lf 63228563054643) (lf 136355548954736)) (node (lf 11879686315) (lf 183623811121166) (lf 3449251) (lf 11879686315)))) (node (node (node (lf 11208302727) (lf 792729753094504590) (lf 118211795902611) (lf 3326245)) (node (lf 12013723795) (lf 1499191) (lf 120410684874907) (lf 3342685)) (node (lf 50031738707987) (lf 35738222026797) (lf 59930564976683) (lf 136349911810076)) (node (lf 1035927981128999046) (lf 15638012103) (lf 136905641320661) (lf 1035927981128999046))) (node (node (lf 2885804043) (lf 16174686383) (lf 7852499029) (lf 3162419)) (node (lf 3691175955) (lf 1515577) (lf 121510263619740) (lf 3391851)) (node (lf 103914386186389) (lf 851282596235411612) (lf 7584194637) (lf 126456320278586)) (node (lf 15637881001) (lf 120410282221707) (lf 136905574121688) (lf 15637881001))) (node (node (lf 112710479093899) (lf 11289668611578937106450) (lf 1540279456911474710) (lf 3473729)) (node (lf 963853893275631750) (lf 136902151184567) (lf 128108608643271) (lf 3252619)) (node (lf 157232310435854) (lf 11806492703664302850080) (lf 13577380161132188794928) (lf 131956025983066)) (node (lf 102816082649227) (lf 13758980237) (lf 8658034801) (lf 102816082649227))) (node (node (lf 792721504878035080) (lf 3825639475) (lf 136903762043081) (lf 3211601)) (node (lf 6789122479188201341064) (lf 33539064487963) (lf 13282160193960348811304) (lf 100065759117336)) (node (lf 1368103) (lf 5839052807) (lf 1666395090623021106) (lf 1368103)) (node (lf 15906250925) (lf 7583965257) (lf 3383707) (lf 15906250925)))) (node (node (node (lf 13355835527) (lf 35737416622121) (lf 133605361377491) (lf 3162411)) (node (lf 14161436819) (lf 30239992635415) (lf 120960977551514) (lf 3228003)) (node (lf 120407060603027) (lf 4094124077) (lf 1630362445917274154) (lf 102266795671606)) (node (lf 3825541159) (lf 15638143177) (lf 136355885498580) (lf 3825541159))) (node (node (lf 10403029131) (lf 12953460905) (lf 14295916693) (lf 3473719)) (node (lf 5838659591) (lf 35737953558553) (lf 194621209362531) (lf 3539307)) (node (lf 6936696433977169445004) (lf 1532087) (lf 132507057873069) (lf 117660629778496)) (node (lf 32438747504683) (lf 119860459298954) (lf 136904768684216) (lf 32438747504683))) (node (node (lf 3154239499) (lf 133602945179827) (lf 119311441649815) (lf 3178821)) (node (lf 84122774184073) (lf 106115288703129) (lf 127558852821158) (lf 3187075)) (node (lf 4362346525) (lf 12953526433) (lf 132506990739632) (lf 1966192)) (node (lf 837765199746654346) (lf 15906611405) (lf 3187075) (lf 837765199746654346))) (node (node (lf 936845490254889096) (lf 7852204085) (lf 136903761928345) (lf 3342675)) (node (lf 7969822190145161576584) (lf 1414163272303001642) (lf 132506789404873) (lf 119856968712216)) (node (lf 30239724199943) (lf 127007083520135) (lf 133605898215603) (lf 30239724199943)) (node (lf 8707709976289488486540) (lf 131955422757064) (lf 3408159) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a923b8c39b06d9 0x17f2352c6510dd6 0x1dce32885fd8dd6 0x1a9c3bac6dd0c51) (w 0x1c740c084d50416 0x1d8a3bbc7690e5e 0x19423bcc75b09d2 0x4540a9477b8dd6)) (q (w 0x196e2fa865a8efb 0x18141ab85f30cb1 0x1b6e36e86da8cb3 0x45439a46558caa) (w 0x1e0626184dc8eff 0x16a23c1c47906d9 0x45439b478589d2 0x1ba42e747878eaa))) (q (q (w 0x1bac37445f78bee 0x191e37586468f13 0x1354354c5f10d51 0x1c7411187768f17) (w 0x1e2436c471d8ede 0x18923c4c5cf0eef 0x6bc28946258ef6 0x1e3e1e887708f1b)) (q (w 0xdb23c8c6eb0d89 0x17d4303479387ca 0x1e5e0c0820a8f2b 0x173a3ccc22306ad) (w 0x17d437a479b8de6 0x180a303c6070b9e 0x119a3cec62b0d92 0x4540aa479f819a)))) (q (q (q (w 0x1e8e0e3820c8f43 0x18da3d2c2690015 0x96430686378dbe 0xb0415047a782da) (w 0x1eae18d83508f53 0x119a3d6c28d0b45 0x9aa3d7c3930736 0x191c32847b18502)) (q (w 0x1a5436b86628f67 0x16fa331c4ab06ca 0x1dcc0ab469588f6 0x1b24338477386aa) (w 0x19ce34d86728ce3 0x17bc31e462d8c5a 0x1b9437386528bdf 0x47c091800a8f6b))) (q (q (w 0x1ee637386488f6f 0x17b433347bb8bfe 0x173a3dec61706ca 0x11d43c146ef8dde) (w 0x1efe20f84628f07 0x4b23e0c5f10c55 0x16b2096c12f0012 0x17cc320412f8caa)) (q (w 0x1a02320c605054a 0x1f0e30086818dba 0x1bc23e2c5ef0c01 0x18ae2e7862b0d92) (w 0x17d431747c7841e 0x1b923e4c20f0c5f 0x17cc30247cb8dce 0x181623d85ba8be7))))) (q (q (q (q (w 0x1c9c3a182c10ec5 0x1914370860e8f9b 0x179c31c47cf82da 0x185a2f3c61304b6) (w 0x12722f6c16d0bda 0x76429546178132 0x1f46261852683b3 0x180a3e9c6e70d1d)) (q (w 0x17443b146038ce2 0x1f5e2eb87628fab 0x2ba3bac7750c79 0x2be1478449027a) (w 0x173c1aa877b0dd1 0x112627484d2851f 0x1d7232cc65902ad 0x12bc0a046e98976))) (q (q (w 0x83c3ce81568ef7 0x11d420b84648fb3 0x6a40d785648fb7 0x1bce34d86f28fbb) (w 0x1d7a3efc60702ad 0xe7c2b247d78fae 0x17c436347e18736 0x13429584c88be3)) (q (w 0x1c4c25487528fc7 0x1f9e27f83a28fcb 0x1fa60f881fb0a55 0x1ad23f5c3db0a95) (w 0x71c18146b58dd6 0x5cc17846eb8642 0x1b7436742f182de 0x10402380768d9f)))) (q (q (q (w 0x1fbe298855e8fdb 0x1d523dac7b506a5 0xe8a3f8c7250302 0x1b642d747f3836e) (w 0x8443ba82a08b5f 0x1dd63ba82108feb 0x18343fbc6df0bb9 0x7243fcc16d0006)) (q (w 0x1b9c36647fb8382 0x1ff60e382108d9b 0x1896106862506a9 0x17762ef85dd0005) (w 0x189a2efc58b0ae9 0x192632486278dce 0x1ffe15f82c10e11 0x13522fac5f50c99))) (q (q (w 0x191c371464d8302 0x12c026852e9003 0x11c024852e9007 0x19b63c8866c900b) (w 0x192c35dc6c90d75 0x1e4612983008c97 0xc0a403c1c70a3d 0x1ada325c51f0c96)) (q (w 0x17d417f48098dce 0x189e31386b69017 0x19ea35bc1810541 0x14cc2e6467b8dbe) (w 0x203e163874c901b 0x155a408c41f0941 0x1b7435348138a66 0x1c3e190870e8d4f)))))) (q (q (q (q (q (w 0x144240ac44106d9 0x14462ae8563036a 0x168240bc43b06d9 0x20662db85bf051a) (w 0x206e3a284bb0e8d 0x16dc2dd81b70a1d 0x207e35d851e903b 0xd9400187f70cbd)) (q (w 0x92c12887f88cbf 0x154199813e8fef 0x1ef63de816c9043 0xe0a017c02f06d9) (w 0xdac25a4823872a 0x107c23244b38966 0x1e7e3c1879e896b 0x1274412c4470b01))) (q (q (w 0x6dc2dd48278832 0xe5423248298b6e 0x179c0b6482b88d2 0x12841e9849c8bcf) (w 0x20be37385fe905b 0x1dde2e787770b59 0x1f4c37648318b16 0x20d62e7848d1067)) (q (w 0x20de1d383ad0cbd 0x20e61ce839309c5 0x127424c804d0781 0xa8c3e281568783) (w 0x175419383529077 0x17640978352907b 0x20fe1ef8548825f 0x1136230845f0899)))) (q (q (q (w 0x146a420c2410abd 0x13f42b248438a66 0x1a3e417868e908b 0x20be20484030cbd) (w 0x15942ae81f7107d 0x211e0838152907f 0x16042c382870b45 0x18f436e86ee9093)) (q (w 0x181c0a9463d8546 0x212e02980508dbb 0x1a12426c1a90329 0x1164379c5cf0de6) (w 0x214637685ce909f 0x173c37286e70dd9 0xd92373c5c70dcb 0xa407b46678cce))) (q (q (w 0x214e060884e8ddb 0x1bd2342c69b0d09 0x173c18288558bea 0x21661c2846290af) (w 0x1192321c65d0c85 0xa9a32ec4630046 0x197442c485b8c86 0xb6e16d85be90b3)) (q (w 0x1b24378c6f10b9d 0x1b262a986c78d8e 0x16fa42ec0c102a5 0x217e28284df0356) (w 0x2186282818b09bd 0x218e2cc825f0b05 0xe0a432c15b0101 0x1374433c4df004a))))) (q (q (q (q (w 0x13743c684e490d3 0x21ae27e85b68f1b 0x172a436c1af0a1d 0x454248486f8b12) (w 0x1996332836490e3 0x1602439c3b50931 0x11cc42c48758972 0x21e623e85ba90ef)) (q (w 0x1282348c69b0d21 0x21542e741298252 0x215600283be8d37 0xa8a43dc4e7099d) (w 0x13c1df487d8182 0xc0243fc5270a4a 0x20cc247469b8d36 0xdd41f548338b9e))) (q (q (w 0x220e27e855c9103 0x1e12442c2d70b75 0x3243ed47858bae 0x17a62f480028fb7) (w 0xa2f5c5eb0005 0x178c00145e18bc2 0xe2f280028bc7 0x5b22f2c60d02d9)) (q (w 0x18440b6460d8c1e 0x1846309816c8c1f 0xd920b6c61502d9 0x1bd42e743658cc2) (w 0x184e36f869c8b9f 0x187a30ac6df0c31 0x1b842f046198dbe 0x1836370860c8bc3)))) (q (q (q (w 0x1a7a1b2c6e106c9 0x1b5c2f1461f8dae 0x183e36b860e8bc7 0x1842001c6c30005) (w 0x1a6433e46118d86 0x19f634c868a8cc3 0x19922f4c6990bd1 0x193c2f546658d32)) (q (w 0x193e2ea87aa8bd7 0xfc2345c04b0fc5 0x19c4249845b02a2 0x1bbc37887d30d02) (w 0xeac440469990a2 0xaae15587b08d3b 0x15542e483490b55 0x17dc2f887cb0db2))) (q (q (w 0x65234fc6f110a2 0xc641a94017802e 0x1b0e1ef8562832b 0x155a36bc5f70ca1) (w 0x17a431d46df8d8e 0x1b8621d88248c77 0x1bd62c1843d0b0d 0x15742b281f70a91)) (q (w 0x1f8e19285ec8f57 0x197a412c59710d5 0x2142440c37706e2 0x100443a48878fa6) (w 0x222604f842890eb 0x19fa36bc6d706ad 0x10042c2488b8bd6 0x223e0e187bc911b))))))) (q (q (q (q (q (q (w 0x1b7a41fc4fd107d 0xe0423446df8a66 0x224e32d83529123 0x20da44ac1f30a95) (w 0x22661bb889786e2 0x226e25c85890ae1 0x1abe30686af09ed 0x227629c85370f79)) (q (w 0x2b244fc4fd10d1 0x2b60a481450122 0x20d2450c01f08d1 0x14cc2e348358756) (w 0x118c04c842c8b8f 0x1b0429d48a388ce 0xdec27f84dc914b 0x22a61bd84dc914f))) (q (q (w 0x229a455c36710fd 0xe742af48ad8986 0x198435048af8ac6 0x2122458c4bf081e) (w 0x130c29248b38986 0x22de0678466916b 0x149245cc6a10979 0x5d245dc53d076a)) (q (w 0x33423448bd8662 0xf5e1eb8078917f 0x146a460c0d31121 0xd821e4c3cf0792) (w 0x17b435948c3848a 0x171e2c585c6918b 0x6ea463c1231021 0xe5c26f48c98056)))) (q (q (q (w 0xa442d148cb89ca 0x22d41e9887e919b 0xe0423348cf8986 0x127c04e842a91a3) (w 0x235618d828e91a7 0x115246bc0bf106d 0x89c1a848d986ea 0x164c2c8889d0596)) (q (w 0x152a46dc5cd0b96 0x2376297852503a6 0x237e1fa85370aa5 0x23861b4837b1145) (w 0x238e1b384ff0f55 0x127a472c4010ae9 0x12b41b648e7874a 0xf7c44a48e9895e))) (q (q (w 0x73244ac5250a5e 0x64a310c60f0c42 0x23ae26f84dd004a 0x137c42f85bf055a) (w 0x23b61fd855c855b 0x2e422d48ef8a7a 0x141c1b648f18816 0xdb247ac81911e7)) (q (w 0x77a47bc47708e6 0x149429785410096 0x22a628188a891f3 0x23ee26e839510d1) (w 0x23f623f847d06d9 0x21ac47fc4471031 0xf643b8490189fa 0x141c40c47718882))))) (q (q (q (q (w 0x234c24c490386d2 0x241617485be91a7 0x1272483c31b06a5 0xc6c1aa4909823e) (w 0x243627e82ac9217 0x15c2487c61b030d 0x16ea488c6ef0d9e 0xa442d0491385aa)) (q (w 0x245e01580fe922b 0x1bce379840711b1 0x172a489c5991225 0x10942c347b58f6a) (w 0x238e1cd88e29233 0x126248dc0b302a5 0xdb248ec3df07aa 0x100442c491f87b2))) (q (q (w 0x248e02c80769243 0x22262c088890b05 0x22a2492c4b90a59 0x130c15648a98986) (w 0x249e29e836c855b 0x16ea494c1f303bd 0x1834319492b8b3a 0x10f41b642298452)) (q (w 0x24b6474849e8c67 0x24be2c7824d0ae5 0x172a053c0a70141 0x89c2f649318b16) (w 0x5f42684933844a 0x3040ab417d89e2 0x24d613b87a689e3 0x199633286d30b29)))) (q (q (q (w 0x1602369c3d31029 0x24e620a89378b2e 0x49e21281270941 0x1592156c4fd0559) (w 0xdac240493b8362 0x674487493d86ce 0x15862988560921f 0x205a49fc28304d5)) (q (w 0x18e412b481787a6 0x250e12485769283 0x24224a2c1cb0a41 0x10e42164909884a) (w 0x13741cf878c928f 0x141417585be9293 0x253620384569297 0x20ea097c58b025d))) (q (q (w 0x19cc35e483b8166 0x253e2fa83028d7b 0x25461b683df0ab9 0x24524a9c2e70b7d) (w 0x110c2d04915888e 0x13424abc5b912ab 0x6d428949598972 0x130c3c6495b873e)) (q (w 0x257e3e685aa92bb 0x258601080990015 0x14ba4b1c2cd0e5d 0x4442f549658986) (w 0xc8c1a94967821a 0x9fc2e549698592 0x17924b5c32306a6 0x17a24b6c21b043e)))))) (q (q (q (q (q (w 0x5b24b7c10f0226 0x16024b8c21b043e 0x130c4b9c4430872 0x127c04e849892eb) (w 0x25e619988bc92ef 0x2460a280910291 0x23ec4bdc39f06d9 0x160a4bec4c312ea)) (q (w 0x210a131c2630b32 0xb940ba487590ea 0x4240aa497f85be 0x260e23d87009303) (w 0x20324c2c2bf0f9a 0x200619086eb1002 0x16f247fc8ff0b6d 0x258423349878b12))) (q (q (w 0x110424e498988c6 0x251c233498b86da 0x263e04b800a931b 0x128424f843b123d) (w 0x2646143826a923f 0x17224c9c5870b02 0xe541c249958a6a 0x161a4cbc46908ca)) (q (w 0xa1c2c34999883e 0x1fe24cdc41f0b02 0x9ac2c341e783ce 0x262a4cdc41f1336) (w 0x6bc0c9498b905a 0x3ea0d7c4dd09ca 0x2614393499d8146 0x267e1ef854a930b)))) (q (q (q (w 0x1492324c64905fd 0x147a494c52f1252 0x20ac4c5451f8c4e 0xdec1b6462788ca) (w 0x60c0bd87f89317 0xe94298852a82f7 0x268e36685749343 0xa824d2c62f0415)) (q (w 0xe5c23349a784a6 0xf7c29649a9873e 0x842296c3b5093e 0x7c27246498c92) (w 0xdec23349ab803a 0x10ae21d842a935b 0x137a4d7c1810eb5 0x139c2b249b189fa))) (q (q (w 0xc7417f49b387e6 0x1f8449349b58496 0x26de43d85b6924f 0x25ee3d8897b0b71) (w 0x5bc0d885650a95 0x1e3c1cf85b905da 0x149c29788fd06da 0x25ec18582630672)) (q (w 0x25cc2c18581013e 0x149c1ea852e92f7 0x6bc22e83829373 0x1ea4ddc00503b6) (w 0x13944d582130032 0x5cc0ef800b031e 0x26ec04f830b04d6 0xf6c1f1853d0a1e))))) (q (q (q (q (w 0xc2c135817106ce 0x143a00cc09f1372 0x84c10a856309ca 0xf4444481df08ba) (w 0x6429283b50772 0x1ec40b881730b72 0xd9c4dc830b04d6 0x160c2c0809f12f6)) (q (w 0xdd41f7401992e6 0x18ae315821092f7 0x1c9a4ddc06b0fbd 0x3043b949af935e) (w 0x1d442e983270446 0x1d7c39387130e86 0x26fe02d8080937b 0x19624e0c6b70e31))) (q (q (w 0x14fc29346598166 0x141c181ae9387 0x24e420c8341077e 0x26e44e1881d06da) (w 0x5d43d881d30a5e 0x6441485bb0502 0x24e62c18581013e 0x20402e81651379)) (q (w 0xbb4432871900f6 0x27c3d883410672 0x21962c182810b02 0x26a417680e50101) (w 0x21941ce83a10672 0x7dc49c83a1073a 0x74c4e1852703fa 0x16ec14081750f62)))) (q (q (q (w 0x27c00c85b71052 0x154a00cc5830b02 0x202c2e740e58ba6 0x1eb2405c31b0aa7) (w 0x1522432c5830dea 0x157c2b2893987b6 0x26f646583829353 0x1cfa4e2c4c309c9)) (q (w 0x137a39fc74506ea 0xdbc27249c78986 0x272e21d84289393 0x265a4e6c3ab07d5) (w 0x12ec39449cf8846 0x22362c4888c93a3 0x16e42dd839f10d9 0xda443685be93a7))) (q (q (w 0x21b64e985a10886 0xeec4e9c123093d 0x275e274855493ab 0x137c26e83930fb9) (w 0xb407c47dd8a16 0xdb24edc16b13b3 0x13f42af49dd8dea 0x1e6c33983ec93bf)) (q (w 0x13409549e18756 0x278e1d584908257 0xe124f2c3fd06d9 0x279e21688a3000e) (w 0x1b262e985330d91 0x1e024f4c1c70a39 0x1ea4f5c39f072a 0x97c00c49ed8372)))))))) (q (q (q (q (q (q (q (w 0x6b403d49ef8b06 0x134098407b8352 0x27ce2ea874293e3 0x1e2e25d878b0de1) (w 0x9c216bc2d70b7d 0x27e143857d013e 0xa1e231839710b1 0x160404b82af1321)) (q (w 0x1bd44b9841508ca 0x16e42218926855f 0x26a2493c5bf1352 0x57448d49918a12) (w 0x118c1cb85be9237 0x1e263c4878493eb 0x27de11c823f02e9 0x242a4fcc0a90201))) (q (q (w 0x174c409490b8baa 0x24c62e889309027 0x25a2406c5d31019 0xd1c4c249698ba2) (w 0x27d623b89f4930b 0x2642400c5d31001 0x175c3c4499182de 0x20c62e888308f13)) (q (w 0x25aa3dac5d50f69 0x174434f496b8baa 0x237e2e988de8d3f 0x23522e3c5d70b8d) (w 0x175440548d58baa 0x1bd42d185829017 0x228600d88a093f7 0x219e3c084c310cd)))) (q (q (q (w 0x134a4fec4bb09a1 0xe1423349ff86ea 0x137c46585129403 0x183432282ce9407) (w 0x149402781de859f 0x231427c46458a4e 0x231614885b889f3 0x281629389b90a95)) (q (w 0x14824dec9bd09c9 0x10f42d04a078756 0x282e2c5872e9413 0x1602506c4e90b55) (w 0x107c32e4a0f883e 0x284e092849e9423 0x16ea094c3bb0251 0xe5440a486f90de))) (q (q (w 0x16fa1cac46508d2 0x24c240ac39d0736 0x172a50ac5d10dca 0x1b8c446c48f111a) (w 0x285e3cd85f70d22 0x16e450cc9550b7d 0x287617385051437 0xfc250fc2530545)) (q (w 0x2042510c79b0ce6 0x1c42511c04b009e 0x5543d08711820e 0x71c28f87a2944b) (w 0x289e27e88ea8a3f 0x1d4a325c1c70c95 0x4543884a298756 0x30405986fc8e23))))) (q (q (q (q (w 0x1bdc05a87228dfb 0x2cc38140b58dfa 0x18b41f646fd8302 0x26942e7462d841a) (w 0x189e20f86268e47 0xe7e1cb839f0f7d 0x26961c9839b0f7d 0x1b843df84d7050d)) (q (w 0x20441cf836d0da6 0xe7e20f849d105a 0xfc2369c5d30de1 0x28b61ba8a2b80d6) (w 0x79a517c0c10549 0x28c6107820b006e 0x119248dc1071235 0x88c1aa4a33931e))) (q (q (w 0x28de12882a6946b 0x5b21f1c3e30a95 0x2a51cc19f04fe 0x28f60648a3b819a) (w 0x1417182d501a9 0x27cc3cd4a3f8012 0x290e2e9875e9483 0x1d922cfc4430b3d)) (q (w 0x83c3d1872b0302 0x291e0d88246948b 0x9aa524c53313d1 0x6cc1234a4b8012) (w 0x1b5a0d9c07d00f2 0x7dc03e4a4d8582 0x128c0a24a4f83fa 0x1f8e19187e294a3)))) (q (q (q (w 0x9fc2ca89330da9 0x295635084be94a7 0x172252bc013030d 0x4fa2d3c5550b4e) (w 0x1aec28e4a5980a6 0x297608885dc94b7 0x229252fc4fd0b71 0x139c26f48a58c1e)) (q (w 0x253e4a785ce94c3 0x17223f7c4e70fdd 0xed42954a638dca 0x11ac4124a658a7a) (w 0x161c37a842894cf 0x1f2c3e9888c8853 0x166417085ba911b 0x29ae05e85dc94d3))) (q (q (w 0x1792536c0a301b1 0x1a8c25e4a6f8c2a 0x23962c488e494e3 0x2832222c4450291) (w 0x88c46a4a0d8bae 0x13541c584fa94e7 0xf7c1b644d589a2 0xa9a53ac5630fc2)) (q (w 0xd8253bc21102a2 0x43452e4a7982d2 0x5e453dc5e514bb 0x26d453b831f02fe) (w 0x190c317885705fe 0x29aa53ec5cf0bea 0x5e43fb4a6b816e 0x29fe0df81c502fe)))))) (q (q (q (q (q (w 0x154a540c27b0b95 0x17c2f44553838e 0x6fc1054a8380ca 0x29d62208a74950b) (w 0x26f2543c79d0419 0x7dc2954a898986 0x150c4794a8b83de 0x2792546c5630aca)) (q (w 0x2a3654689e587f6 0x5d2547c1c705fd 0x24d2548c243047a 0x24d618182ff0116) (w 0xad207ec02d01f9 0xff42b24a9382ee 0x11fc2df4a9589fe 0x148254bc2dd0a06))) (q (q (w 0x12ec290c8511012 0x135635984d49533 0x1ac3d04a9b8bda 0x201e1d58806953b) (w 0x157a54fc2d313f1 0xb043854927924e 0x96e31d825a9543 0x46e2f185fb0235)) (q (w 0x17ee0ab879d0421 0x96a31dc5e912e1 0x1040a3425b8116 0x15062a0852a9547) (w 0x1932552c2b912e1 0xae42f24aa786ea 0x15f42bf80189553 0x7ec0fa89de8afb)))) (q (q (q (w 0x2ab60e985409557 0x1bda557c9bb0e31 0x1bea37bc7ff12c6 0x55a407c7ff101e) (w 0x88c147496380d6 0x2ace17185ba9563 0x1f1a363c6c70ab1 0x90c0ba47c78302)) (q (w 0x2ade08a86dc956b 0x16fa55cc2490d35 0x3043924abb89fa 0x43c32f474f8e9e) (w 0x2afe1718174957b 0x1c7a560c0590289 0x16c0a04ac3822a 0xf9404889f0958b))) (q (q (w 0x12b4055814093e3 0x2b2605480f6958f 0x312565c2d9122d 0x2a941a940c58bf2) (w 0x2a9605480fa8bf3 0x2932566c38f0cc9 0xa9a567c5d90446 0x14c03c47758eea)) (q (w 0x2ac62ed8ab095a3 0x7fa4e4c4b91391 0x7fe02c81d30a7e 0x1a6a4f8c9f10289) (w 0x16642dd4ad384a6 0x6044ff4ad585c6 0x2a86550871693ff 0x2b5e23e80ab01f5))))) (q (q (q (q (w 0x2b6612984070aed 0x26a200bc1ad002d 0x50256dc55f03f6 0x17a20fcc33503f2) (w 0xb4208bc1170232 0x16642dc41198f9e 0x1016202865e85a3 0xec608983b10925)) (q (w 0x6d43e7c1ef02e9 0x2b7e0c089fc95bb 0x280a570c23b02e9 0x71c3b54ae38326) (w 0x71c3244ae58e76 0x1d6408a873c8c93 0x55434789e295cf 0x5a411c836095d3))) (q (q (w 0x12842bf889495d7 0x25cc424457f893e 0x2bbe23b850e95db 0x158a575c33315d5) (w 0xf642584af187aa 0x2bd6022807695e7 0x29e23e4c2190f91 0x7742974a798656)) (q (w 0x16be2fb85ae95ef 0x5a40a14af989d2 0x26a628089a895f7 0x5b257ec16f0482) (w 0x117c4114aff843a 0x25e41b040238046 0x1cca411c16708bf 0xb3a084c70d0212)))) (q (q (q (w 0x1c403e42cf834e 0x2c0e27486c69603 0x137a582c5330dcd 0x234a583c18b036a) (w 0x2c261b583b5112a 0x2c2e195816706c1 0x151c2a283db149d 0x7f60fe83e28a8b)) (q (w 0x1e621f1c1711439 0x175c4eb47998bb6 0x7fe11e81fe93af 0x160246dc5db11b5) (w 0xcbc0ff4a1d8986 0x17662ec8a4c83ff 0x2a3236fc5d30dbd 0x22ec5844a4d847a))) (q (q (w 0x228400f898c951b 0x7ce0f98174931b 0x211a584c5330eb9 0x7ec502484782ba) (w 0x25060018940961b 0x1c4a587c2350e31 0x107c24c415d82ba 0xc8408383009623)) (q (w 0x2c5631787a29627 0x1e9c30d80010311 0x1ac108460d8c1a 0x2c662238584962f) (w 0x2c6e051816501ed 0x51a58ec165027d 0x99c48c4147850a 0xda421c8a009233))))))) (q (q (q (q (q (q (w 0x1c62500c997085a 0x139c2b04b1f8686 0x1eb622387ac8ac3 0xbe285802f0745) (w 0x161a3d3c1e50f4d 0x2162590c09b013a 0x12ec5034b238882 0x2c9637084b0940f)) (q (w 0x189a202c40b0809 0x1c4c64b2781a2 0x99c2118586931b 0x2ca61db849884cf) (w 0xf021cbc3970709 0x88c2aa4b299652 0x212440b88949657 0x6043d448178dc2))) (q (q (w 0xdac20c83c0965b 0x1cb459687668783 0x262c3df471b8e36 0x2cbe27e88fa965b) (w 0x13f426f81a91321 0xe4c23141a9944e 0x203e4078720944f 0x119a443c88713c5)) (q (w 0x123a598c01f0036 0x1ac3e34b33822a 0x2cde08a8886966b 0x12c250bcab9142d) (w 0x21aa55cc36706d2 0x45450b4b398b32 0xc6c4f984a31677 0x2cfe10c88d4967b)))) (q (q (q (w 0x1d4a315c1810c55 0x2cdc3a34b3d967a 0x27cc2518b3d0e82 0x130c1ef8b24966f) (w 0x24845994b25919e 0x128c490c8510fa6 0x27cc59ecb251572 0xadc4374b37966e)) (q (w 0x1b0e1ec86c290df 0x2bca59bcb370ea5 0x1d72579c83f104a 0x128c08a8887910e) (w 0x2d0e12286c29683 0x2bcc26286e10962 0x2d1659b8b410faa 0x2d1e1ec83df0a21))) (q (q (w 0x1b0a59ecb3d1689 0x12c40ba83d31516 0x244c16b84470a12 0x1f2436142d7910a) (w 0x60459984b10d26 0x1c64200843b00d6 0xb5c393833d10b2 0x2c9459e87d50eb6)) (q (w 0x2cdc55c84a3168a 0x1a4e5a384b085af 0xb6a16bc2d70ea5 0x9d42d142db8a12) (w 0xc840858a168f93 0x221618d87428217 0x25c15549139676 0x174c2ea87488557))))) (q (q (q (q (w 0x16dc26b8580942f 0x2cde5928b409517 0x128c59b8ab91241 0xb5e3a982d71486) (w 0x244a490cb090ebd 0x244e3a984a313e6 0x2c262e98b430ebd 0x110425887531682)) (q (w 0x201e2998806966f 0x2cde4898b3705ad 0x182c5358163156d 0x12e40be86110bca) (w 0xc7c1d684011092 0x2cec4388b33063a 0x214437787d30d4e 0x1d4c3ad87630e4e))) (q (q (w 0x1f5419d80db068e 0x1f2305c133090a 0x56402e806b161e 0x1c9c059879b0be6) (w 0xf6419d811502d2 0x1d4c584870107c2 0x2cdc592860b08f6 0x11042598ab90962)) (q (w 0xb5e48984a305ae 0x1d4a259c3ab1085 0xdf43cf460b953a 0x1d0c0af87128c23) (w 0x264c04b85868f3f 0x19040a9487188ca 0x244e11b8a948c83 0x2a7605180c901f1)))) (q (q (q (w 0x21d2584c22306a1 0x2c1441a88090b12 0x18aa43ac3ab10a2 0x18ac3904b0580d6) (w 0x1212587c06b0e8a 0x121655c8441107e 0x1cd24d4c16f1351 0x2c6259bc2d70682)) (q (w 0xb5c39a4b198876 0x44c4b5863a9677 0x1f2c328808d017a 0x17dc41a89bb15d2) (w 0x1c9c03585d910a2 0x18ee3ae87430ec6 0x786029805903c1 0x1c644f984a30c75))) (q (q (w 0x18ee59d833f166e 0x11ec25883d90909 0x18ec242caf30882 0x11043e4463b8ea6) (w 0x5fc231858504b6 0x18f4152836f0492 0x1ac0a5811307e2 0x17bc338840113c6)) (q (w 0x1bbc37888350fa6 0x1c9c3e683ab10a2 0x27cc2b484a30eba 0x2cdc31d82d70e32) (w 0x1d4c16b8735067e 0x20d43ae4485890a 0x12c411b86c28c77 0x1b8624284c50dc2)))))) (q (q (q (q (q (w 0x17bc4c282491381 0x100437788590b0e 0x1d0c3ad87270c76 0x1c9a31dc9f3098a) (w 0x18ea3e4c75b166a 0x1b842428ab90946 0x12163a98b3b067e 0x121431dc3391675)) (q (w 0x1b8643a875e890b 0x2ba61c0818f09c9 0x1c04111806b0cb1 0x1d0c393875f130a) (w 0x19663a1870102c2 0x2c2a579c3390e69 0x128c43a4b0b85ca 0x21d639d85d30e72))) (q (q (w 0x12143ae8a170dc1 0xb5c43a83390946 0x2c8a242c753090a 0xf4c0ec46e18876) (w 0x1b8434941d987be 0x1a4e2428b251572 0x17bc31e86fd0541 0x1bf637b87270dde)) (q (w 0x1d14390880f0d6d 0x1ade37785ef0dfa 0x2a0237ec9c10eb5 0x1f2c35b825b0646) (w 0x2a0235bc7d510a2 0x21d601d825b04f2 0x194431e814b0f31 0x21d438d82c10bee)))) (q (q (q (w 0x28f4233836f0e3a 0x2c01d800d0d6e 0x1004211848d091e 0x1f4c38c856910b2) (w 0x1bbc2f788510f96 0x1ade0de87d50e4e 0x2c01d800d04b5 0x1004211848d091e)) (q (w 0x15a42c4827b0b0a 0x1d8c16087770dfa 0x77418586b708d6 0x1c9c40b852b0972) (w 0x17bc42887d30946 0x134235bc7d50dde 0x13a40c081bd124a 0x1d143a68721161e))) (q (q (w 0x1bbc35386b70e92 0xf7c1e987190faa 0x2cec16b86e10962 0x1a4c2428b251572) (w 0xcfc59d8339166e 0x27cc3e442d79676 0x76438c86c30432 0x60439646938962)) (q (w 0x15e440e46b78ece 0x11ec32c46c390b2 0x1c644f985250d86 0xf4c1ef82d70d26) (w 0x1b842588b3b03b2 0x7662428ab9164a 0xb5e3b38b050e59 0x2cea0ecc63b03b1))))) (q (q (q (q (w 0x7663a981d9067e 0x2b82242c61f0d81 0x14242ae44b18482 0x216437089e68c3f) (w 0x13f450c463b83b2 0x14244a9465994be 0x1b06170892a8d27 0x142417389570d25)) (q (w 0xaa43d846c382e2 0x1bf60c087748553 0x116a28fc3ab0a3d 0x6c4c6471b8f86) (w 0x2aec1468a088037 0x14c0a0471d90d6 0x1ec651a8b1e8eeb 0x16fc2dd85070c65))) (q (q (w 0x1f0e03583ee8c67 0x16ec15a833f013d 0x205e1e883fe8f93 0x55a40ec10702a9) (w 0x23432f4875950e 0x67c105465f8862 0x4c0cf81e6924b 0x83c10680850072)) (q (w 0x1e54317815702aa 0xb6446441e784fa 0x211216cc18b0a02 0x277a441c88303ee) (w 0x13e2464c23d0a7e 0x79c1aa492b834e 0xd420f3c65b06ae 0x17a40b682b9062a)))) (q (q (q (w 0x5e40bf81bf038a 0x196c317820f041a 0x5043b8810092a7 0x2636303815892af) (w 0x270607c87710101 0x236a50bc3db0a55 0x173c2fb865b0dc6 0x20246dc5d50636)) (q (w 0x16c50cc14101e2 0x2a1e0b885129503 0x124a55cc6970955 0x19b41f64b058fa6) (w 0x20ce20388328cdb 0x1cea591c4bb0ed9 0x7a41814b2584a6 0x1bdc4074b3583da))) (q (q (w 0xefe00483be8def 0x1772213c9e7084d 0x141c2b2480f806a 0x3fc0108a6c93cf) (w 0xac34a81bb0202 0x142416d824305d6 0x1cdc3e3871e85b7 0x1eec1814a45948a)) (q (w 0x2cde203845a94db 0x2cee29283d110fd 0x2cf62b986cf0ddd 0x2232085c4a90215) (w 0x1a1422d44a98952 0x56422983f0911b 0x268c42844538ce6 0x124c1d88abc9347))))))))) (q (q (q (q (q (q (q (q (w 0xdc43e984a7094a 0x1a64428883506ee 0x5621b8c4070756 0xfa422d43b180d6) (w 0x173a34cc49302b2 0xd0438c48939126 0x1bc014807e957b 0x207e40f86f09683)) (q (w 0x2025a0cb410e31 0x5025a1c05b07f6 0x17e43b94b458146 0x17e60ab85fd0ca2) (w 0x91a3b9c2891189 0xb42123c17102e6 0x23ec42f42d185c2 0x14cc2e98a62918b))) (q (q (w 0x23ee11186d68ba7 0x179a531c0870bcd 0x6943574b4784f2 0x2d26339879a8d5f) (w 0x55240fc3ab103d 0xed45094b4b8c0e 0x2d3e5268174969b 0x1e04261839313b9)) (q (w 0x2d461d5849293bb 0x1fe2372c6e50b99 0xc0c01b800f0386 0x1e6c2f986dd02aa) (w 0x1a7201bc8510f72 0xdd4427469d9692 0x1b9618d86e4909f 0x1272373c58b0dcd)))) (q (q (q (w 0x652095c4990256 0x27cc428419582be 0x1cf416087308933 0x1d5c08a873a96a7) (w 0x22961e788a48eaf 0x215a5aac85b0b9d 0x88c105485784a6 0x116c21784108417)) (q (w 0x10dc2ca4b5788b2 0x1b8c18d86e50b92 0x29ec0aa45958bee 0x2f415c82bd062e) (w 0x1f7c36b828f0f2a 0x2d661a389f30b9e 0x29ac18083150bc9 0x29745544b5b82a2))) (q (q (w 0x1fdc5ad86dd0c7a 0xd1c4f985cf0bea 0x2d760f588a496b7 0x2d7e030806716b5) (w 0xd5c5ac8317057a 0x27cc2fb865106aa 0xf445784b59868e 0x19b6336855695e3)) (q (w 0x185a1ebc3d107ad 0x2cc55b4617812a 0x27660b289d896c3 0x2025b1c11d027d) (w 0x1c6c2784b6582d6 0x1dc453a471b8182 0x2cf625d8b3c94eb 0x1c040b0c1610e85))))) (q (q (q (q (w 0x1ba6374875a96cf 0x2cda409c2231025 0xf4450b4b3786ea 0x23dc47e80d6942f) (w 0x1d7c4908b2a81af 0x10b2595c9f30e86 0x10f64a385bb087a 0x28aa5b4c3b90a55)) (q (w 0x1dd2301c9630c06 0x2dae0ad879f0242 0x1da1cec39d102d 0x181c3d0481782b6) (w 0x297c23e82ec8c0f 0x5cc5268597104a 0xe3c49542ed82de 0xb542cc8a5e88fb))) (q (q (w 0x110c3f0848285ab 0x2a241ca5f1576 0x40c0a047e18136 0x1d1459e874a9257) (w 0x232a3a5c9f30e8e 0x88c572418f831e 0x8fc172836095cb 0x2db60e989c2967b)) (q (w 0x241a59ec16b1679 0x176c51a49078baa 0xb6612182d8946b 0x1b82308c3670c21) (w 0x175c58146e186d2 0xbe1b4802e9607 0x1ec216dc16505b5 0x59454045db8bb6)))) (q (q (q (w 0xd1c4f983548f63 0x175e2eb8af89503 0x1b9a32cc1730cb1 0x175437245d18ba2) (w 0xbe1fe802e8bab 0x2c3a1fec9f3155d 0x11ec50846e593e6 0x211417689388dcf)) (q (w 0x239c1f642ed93be 0x15e62bc846291cf 0x8aa49cc31f1329 0x158a307c60f0c6a) (w 0x40c52845438a86 0xef231ac493091a 0xaac2c243bd87a2 0x26562cb8a8a8557))) (q (q (w 0x5520aec15d0e01 0x21fa247c48f0d1e 0x2b742ae468f8a96 0x26e429e8b3b0ac6) (w 0x1bfc059872494a3 0xb1c059863c8dff 0x2a2e39387010ec6 0x4c4096803f0291)) (q (w 0x4b60fc8142807f 0x28920fcc11516a1 0x77a536c71114da 0x4240aa41df9496) (w 0x9a42c34a25944a 0xe8c3c942698846 0x1e4e02281308747 0x1c9c38080b30db9)))))) (q (q (q (q (q (w 0x1d74490881e9497 0x96a40fca430ea6 0x5143cf4aaf84ee 0x1de44af4add82b6) (w 0x257e3eb875f0ec6 0x1dba57ccb530e3d 0x2c3e39687490582 0x241a5a8c4430b45)) (q (w 0x2dbe3ac8b538582 0x1af628d86bd07d9 0x2a725b8c0c91635 0x26a42624b738f06) (w 0x28606480a09353 0x1c3618d83270e19 0x51201fc03f0285 0x10ac2504b7580b6))) (q (q (w 0x7cc297442b893e 0x3043944b778a4a 0x2dee47e890496f3 0x2546220877112a1) (w 0x231a5bec42f08e1 0x14f430f48c78776 0x27be2cc89ee96ff 0x119424e80950015)) (q (w 0x2c4420f865d0776 0x2e062cb836c812b 0x2de25c1c9ef16ed 0x115622b845506ea) (w 0x17344b581eb0bc9 0xd561aa83530346 0xe4310c1e50c41 0x198a4b5c30105fe)))) (q (q (q (w 0x28c5b14b79879e 0x13f44a8890096c7 0x119426d87c892a3 0x136e06782dd08ce) (w 0x3e23e4c3ab07d9 0x4225c2c0ff0516 0x17cc22941098e22 0x1c460e3894e88a7)) (q (w 0x1c925c3c04907c9 0xddc5ab4ac39586 0x29042298b049713 0x114e03583ab0932) (w 0x273a582c81103b1 0x15a448149cf800e 0x25b454285e49207 0x28da542c2b9057a))) (q (q (w 0xf3428d40bb8176 0x67c26843cd878e 0xf6c42241a7834e 0x130c5904a3793be) (w 0x27ac4c488ca9717 0x28ca4c4c4c306f6 0x25ce20a86f512e6 0x2b82519c8bb14a1)) (q (w 0x20944f24a5195fa 0x1cda41fc83f14ea 0x1caa53ac7390976 0x71c3cb49d193a2) (w 0x13ee35984fa95c3 0x22825c6c623039d 0x13a456f4b8f883e 0x1a6c53f894e9723))))) (q (q (q (q (w 0x25d44f5836c94ff 0x1d74374884292eb 0xc9c38a49eb8ebe 0x16ec225836c9727) (w 0x29cc3af444b902a 0xb4c56448158e6a 0x1976576865c85a7 0xe861d081b90a25)) (q (w 0x2952564cb0d0a4d 0x71c3d187971506 0x2a0c31584be94ab 0x8842f2816d0c26) (w 0x71c5248a55043a 0xe4c2bc88a694ab 0xdb445487ab06da 0x28dc47b882510d6))) (q (q (w 0xaac2dd457989fa 0xaae20a859708ca 0x1eae284893b0b7d 0xda4239841510b1) (w 0x24ee513885886d3 0x51e135893f028d 0x21c623184d710e1 0x161426b809708d1)) (q (w 0x135c13445818b02 0x16042d8846310e2 0x165636a85948b03 0x147440589330ad6) (w 0x1b4c35d8533136a 0xc6c2e985cf0bea 0x165649985948dab 0x241c34d814b0545)))) (q (q (q (w 0x190c32d82b90496 0x12aa438c31b0b9e 0x94c3c88b13022a 0x17d449985950d2e) (w 0x17541e5831b0b9e 0x2b342aa44ab90e2 0x147440586d50ad6 0x1b4c35d85f1136a)) (q (w 0x174c21b85cf0bea 0x14cc2ea83cb0636 0x15ac1c7888e8ad7 0x1b7c2aa82bd0796) (w 0x196c36985f10c9e 0xc6c2e984370b9e 0xfaa2b5c5330baa 0x11621f5c6730a32))) (q (q (w 0x10342f483ef001e 0x15dc4218489011a 0x199c1c5839107d6 0x1aec3cd86850ce6) (w 0x1f5c42886cd0da6 0xc6c2e984370a9a 0x1cf40e585330baa 0x12ec27c41cb8cfe)) (q (w 0x15440e583630792 0x24cc2ea86d30d76 0x15343eb85330b2a 0x89c112816d0e7a) (w 0x72c25586c88397 0x1b542ca82530f22 0x1f5c2e785f50ad6 0xc6c2e984370a9a))))))) (q (q (q (q (q (q (w 0x1cf43b685330baa 0x1cf42a687d710e2 0x129420188348397 0x1b74044849286c7) (w 0xfae3cd8691021e 0x21d2255c1651431 0x1eec40e4551837a 0x1b5617182948d2f)) (q (w 0x102620480b90d31 0x1b7444982f70c79 0x2d5a34cc34713e6 0x4540ac47bb8cfe) (w 0x20762c585d28faf 0x2cca438cb491399 0x21bc48348758946 0x12ec259486f8636))) (q (q (w 0x130c45d897c8967 0x2b4c24589a2911f 0x122e2c58253142a 0xdb249fc9c50ec1) (w 0xbfa4dac8f70556 0x271612989a70406 0x29f24e6c5310ba9 0x94452a4a19838e)) (q (w 0x18bc35d82530496 0x289e2e786f11432 0x12bc25688f71659 0x26664cc876094ab) (w 0x1cd2566c9750129 0x27cc19c875d038e 0x2c3619c89f295db 0x27cc599c33b0e4d)))) (q (q (q (w 0x290c12289f29693 0x2d24035883a972b 0x57441f8afa9077 0x1c040c0883b0eb6) (w 0x1fd404d809304da 0xadc154828105d2 0xce41248aed0676 0x290c4f98b490faa)) (q (w 0x15ec2644093972a 0x1192136c1a914be 0x1d4423d8605013e 0x2c405980c10e02) (w 0x24c136875b0dfa 0x92457682010676 0x2d243ea8a430672 0x1d6a049c06b13e6))) (q (q (w 0x192419b81811556 0x2d243ea831305e6 0x1d6c57e8174813f 0x192404f81810666) (w 0x1ac5a48b0d0e6a 0xa0c189824913e6 0x24e521875d0126 0x13f40d482d10991)) (q (w 0x299c22c409f8676 0x138c41c836f06da 0x29dc182426d82ee 0x192631786430bea) (w 0x1afc4fe87ef0a39 0x1cd412986490d56 0x27cc3b084bb0672 0x2d240c0875d15da))))) (q (q (q (q (w 0x26442cc8b4e8c93 0x1f5404985830dea 0x91432484cb098a 0x9b4517409393e6) (w 0x1ae415b86430d02 0x1d4405a84830d7e 0x14c42bc8b7b0a3a 0x159425c84c9146e)) (q (w 0x6a404f8a510abe 0x27e4f9833b09fa 0x1f5404f80930eb5 0x2d241008aed0eba) (w 0x27e2c387608127 0x27a05ac7f705fd 0x9b620084b90ade 0x26ca049c0931485))) (q (q (w 0x83c4bd89ff0432 0x1a0c31786710d52 0x1d82241c1810d0e 0x130c322456f919e) (w 0xce432245798672 0x5cc53484c70b0f 0xf445c084c68c93 0xd840f887e91386)) (q (w 0x19240ba823b0ac6 0x1a4c10080930b76 0xdb2341cabb13e6 0x14fc29e81750d82) (w 0x27cc34985070d06 0xba44828a430126 0x120c22c468393e6 0x230c4f9448386ea)))) (q (q (q (w 0x277c25884fd0ee6 0x14f403584830eb6 0x290c5a488fd0182 0x1a0c235847b0ea2) (w 0x5ac4f982e90126 0x18cc04f44b193e6 0xadc12482530972 0x60432082a709a2)) (q (w 0x277c2af875b09ce 0x574049823b0a7e 0x180435385ef020e 0xce439a8713108e) (w 0x1c044f98b490166 0x1b0447a46338962 0x25644e1464194d2 0x1bf431f81bd0d52))) (q (q (w 0x1a0e0c08093054e 0x10fc20c835f007d 0x165c2c285bb083a 0x92412987611632) (w 0x1d6c273806b0d06 0x277c2af833306da 0x8ec29f8633115e 0x1a4c049864102ea)) (q (w 0x2d2405983390e6a 0xd7e258870113e6 0x8042658649169d 0x14f41b589f30d26) (w 0x206220ec09306be 0x10743ad82ad09fa 0x24c100835f06d6 0x1aa44ff435f9486)))))) (q (q (q (q (q (w 0x139c0c082a70c7e 0xb8452f85b90eb6 0x1d84361825302ea 0x1c045a480b30e6a) (w 0x23dc3a8853f0962 0xce4521835f0a7a 0x120a20ec9f30126 0x10744ba875b00d6)) (q (w 0x11ac29e88f70ea2 0x2d24059809306be 0x107625887011486 0x22f2241c15b1185) (w 0x10e44b18483149a 0xa9c38982490b0a 0x1aac3ca86431236 0x139c2da850909a2))) (q (q (w 0x2cc19c873506be 0x60425c84b10e02 0xcec00c84c30eb6 0x27cc5218b490126) (w 0x16e41ae855e8873 0x1ac341435d93e6 0x131c3b0858704a6 0x139c27e84390eb6)) (q (w 0x24c100841d06ba 0x2d2405983390e6a 0x12c438089f31486 0x120c2a8852a86bb) (w 0x8641ad878f00d6 0x2cc049855f0aba 0xd6e3808b4913e6 0xd6c29f8245124d)))) (q (q (q (w 0xd742d984430b62 0x27cc258835f1486 0x1ac3eb40938126 0x24e04987d486b7) (w 0x24c1aec33d0e31 0x27843ac409393e6 0x1d821afc0930eda 0x20743a4441d939e)) (q (w 0x2ce40ba44398e8e 0xd3c2d744439106 0x1b1427983f70ab2 0x169a241c0930bee) (w 0xd4416482cb113a 0x12c633389330126 0x2d2a000c0011711 0x2c22279c09300d6))) (q (q (w 0x24c36345518126 0x101c2c589108b4f 0xc6c18045b38126 0xeb424945b5822a) (w 0x43c20443ad8226 0xfb644c83ec8813 0x166e459859b1439 0x68c12982b912d5)) (q (w 0x1906036884a8c67 0x215c129820916a9 0x1f443b046498126 0x1a0e26189ee8ccf) (w 0x9c220fc41f0ec1 0x97c3b042718ad2 0x996132876084bf 0x1d822ccc5990ec1))))) (q (q (q (q (w 0x16143b045838b06 0x130e26187608b0b 0x1d822d0c5690b41 0x15a426446938f4a) (w 0x15ee2bd87608993 0xd421abc09306ad 0x15a413743518126 0x10b62b4842c84df)) (q (w 0x16a22d6c0930b59 0x24c2d545a98126 0x105620a87608b57 0x1d8220cc4190ec1) (w 0x108c3b04425884a 0x155e04985568847 0x15522e6c0930b99 0x24c2e445558126))) (q (q (w 0x172e04985ca8b93 0x1d82139c56904e5 0x24c1a945978b2e 0x1566049855886a7) (w 0x1a2a35cc0930fbd 0x20443b0468b8ad2 0x131e2b484c68d83 0x1d82361c8270ec1)) (q (w 0x24c31e46c79092 0x1bf604988528c7b 0x228a3d2c8b30ec1 0x20943b047d18ad2) (w 0x1f5e45687608fab 0x17da3c0c7810ec1 0x24c3bb45f78126 0x173e04985ce8eef)))) (q (q (q (w 0x2142377c0930ddd 0x24c3cd47df8126 0x1bc604986f08f37 0x1d823f7c0931069) (w 0x24c36e46f58dea 0x1fd62b489008dbb 0x1d82408c8a90ec1 0x22d43b042ad855a)) (q (w 0x20962b488e09033 0x234a3dfc7bf0ec1 0x22243b048278ad2 0x49e0938760906b) (w 0x1d82379c0930de5 0x24243b0483992ba 0x189604986249077 0x1d8241fc99b0ec1))) (q (q (w 0x98c3b040198032 0x211e2b488fe84c7 0x1d82424c5691229 0x24c3c5484b92fa) (w 0x21462b4886c8f17 0x1d82429c0931221 0x27ec3b0486590ca 0x219e433876090db)) (q (w 0x1d82441ca110ec1 0xabc3b04889941e 0xf8e2b483e2855f 0x1d8244cc9930ec1) (w 0x24c34d489d9446 0xe7e1cf87608d37 0x1d82451c9a50ec1 0x24c51046278c4e)))))))) (q (q (q (q (q (q (q (w 0x22b62b489549153 0xa3a2a9c0930aa5 0x218c3b0428f8126 0x10a6214876090c7) (w 0x1d82459c09314f9 0x24c54c48b592ca 0x1c8e04987229187 0x26ea3e3c0930f8d)) (q (w 0x24c4a748cf8126 0x23860498ad291a7 0x16ba2bfc57f0ec1 0x15a454645af8126) (w 0x99e133876091eb 0x2ada47fc9190ec1 0x15a400d49018126 0x24262b48a008037))) (q (q (w 0x1d82488cb270ec1 0x7643b049159642 0x18ae049862a83b3 0x1d821e0c3c10ec1) (w 0x2cb43b049199622 0x1d84049810a9237 0xb5e04982d68217 0x1c722bec57d0ec1)) (q (w 0x15a432c471d8ad2 0x79e04981e68cb3 0x1b5a419c0931065 0x24c4a946d78126) (w 0x254e0498a44929f 0x1d82213c569084d 0x15a4504495594d2 0x656049819492b3)))) (q (q (q (w 0x215a4aec9dd0ec1 0x24c01b48578126 0x25960498b60806f 0x17e24bec9c70ec1) (w 0x24c42745f98126 0x19b6049866c909f 0x1d821b8c09306e1 0x24c29042d185a2)) (q (w 0x1a76049869c8a43 0x1d824c6c0931319 0xbb43b042d585aa 0x167e2b4859e85db) (w 0x10f24c9c5691435 0x15a43a5443d8ad2 0x1d8404984a88e97 0x251e2b489468953))) (q (q (w 0x268a373c6e70ec1 0x24c49c499b8126 0x26564ca87609273 0x10aa49bc9370ec1) (w 0x2543b0442b8ad2 0x268e5828760812b 0x2a2a449c0931125 0x24c30349a58126)) (q (w 0x231e46387608c0f 0x1d824d9c0931495 0x24c1aa426984d2 0x26ee5c1876086ab) (w 0x25424c4c9890ec1 0x24c38845698ad2 0x25460498a7e8e23 0x1d824e1cb8b0ec1))))) (q (q (q (q (w 0x24c443497592ea 0x23ee04988fa910f 0x1d822b5c0930ad5 0x25cc3b042ab8556) (w 0x12d625a876092e7 0x165232ec65d0ec1 0xda43b045958126 0xd8e049836286d3)) (q (w 0x1d822c0c5810ec1 0x24c1f549c7971e 0x273e544876087d7 0x21ba438c09310e1) (w 0x223c3b0486f8126 0x122e049848a911f 0x28624dac9b50ec1 0x24c51349dd8126))) (q (q (w 0x277e52a87608127 0x1d824f0cacd0ec1 0x110c3b045798af2 0x27be56a87608887) (w 0x1d822cdc59b0ec1 0x79454046838d06 0xa6c2f2831705fa 0x17d432d82bd0572)) (q (w 0x3f623f80fc85fb 0x1dea3b0c8150e85 0x162c2d5477b82ca 0x27ee15f889293e7) (w 0x8b6118822d02e9 0x296a118c04b1545 0x5124ffc6f10976 0x1552500c0910262)))) (q (q (q (w 0x1c8223ec55708fa 0x155e3a2874715be 0x562504c2530c79 0x2de42e44a0f80ce) (w 0x1bba508c58b1262 0x1e250cc94d0d02 0xcc44fb4a1b81e2 0x1e44f28a46943b)) (q (w 0x7d419a4a2180ee 0xbbe14482ee9447 0x19b2513c06b1319 0x279a336c5330756) (w 0xc6c44949e7846e 0x291610f8a9a9487 0xb042d5865506a5 0xa8c52b82a08cab))) (q (q (w 0x8f402c8080948f 0x1926324898c9497 0x17940bc8221041d 0x189a528c14f14d6) (w 0x20fc4cc8915012e 0x20fe25c89b6812f 0x12e426784e711d9 0xdcc26748ed8a7a)) (q (w 0x27242bb4373871e 0x120451b836c922b 0x26de16083528903 0x29562e7865b06a1) (w 0x14ea21cc4390e99 0x1aba242c4bd090a 0x2cbc481453b88de 0x1c3438746af913e)))))) (q (q (q (q (q (w 0x20cc2e2899a8e1f 0x1716129840711c2 0x227e40687cb0fbd 0x73a4ffc53313fd) (w 0x29cc58f41e983d2 0x296e10c87c694af 0x5022c3c33d0b0d 0x1e6a021c043009a)) (q (w 0x5943ba404d911a 0x1c3c38687308eeb 0x56c021879e8e1b 0x17dc37185c88e1f) (w 0x8fc45e803e911b 0x2bac03c807707b2 0x484091804500ae 0x2d9245ec78302ce))) (q (q (w 0xcc41998175047e 0x15c45e813f12ae 0x38c07580e90f06 0x1406a816701b2) (w 0xac06a40578676 0x762075c33b000a 0x25e452c48bd885a 0x1406a816701d6)) (q (w 0x20844bf40eb8676 0x3540b380eb0202 0x3ae02b833b000a 0x3845758b3d02e9) (w 0x1406a80eb0152 0xbec2f348218676 0x83c15d808b03ca 0x255e15282a70422)))) (q (q (q (w 0x80c10e80b50e71 0x6ec27385590d92 0xd7c4ab817702fe 0x18bc2fa898d0eae) (w 0x17dc2e785ef0d8a 0x1c9c189819b0dde 0xfba195c33b0656 0x1f443cd836f0ce6)) (q (w 0x2232195c3f30656 0xcac30285891242 0x1fac24f87190a56 0x2d9402e804900da) (w 0x4ec11f87ed00ee 0xc4c1998979027a 0x38406f80ab1042 0x36401980b101d6))) (q (q (w 0xcec00280d502ce 0x289c1ae405780ae 0x15e05880570206 0xdb2075c5090d29) (w 0x24ec0dd84150062 0xc63c1895d0332 0x6641b689d51049 0x4040dd80ab027a)) (q (w 0x14f43c180310056 0xcec4208adb0aca 0x9041b0833d000a 0x402018c16705ca) (w 0x1e0c1b68859087e 0x140428581b91686 0x90419c826b0062 0x59c19d817105ca))))) (q (q (q (q (w 0x4f612288228063 0x8ec02a8af5027d 0x4f407080e712fe 0x59c02b803112f2) (w 0xcec00280d901aa 0x22f202aca3b0063 0x150a02bc36b095e 0xed441340d58476)) (q (w 0x41c4d940e786d6 0x1cd408388e0827b 0x5ac09e87128333 0x4f60ad833b02d2) (w 0x10bc046888b0821 0x19c1ba884f009a 0x23635c86dd006a 0x294a0b4c7cd10f9))) (q (q (w 0x227c449828f086e 0xfb41f741b98ba6 0x8ee14e86d68377 0x906474811f0285) (w 0xc6c48386331215 0xdb422389e08657 0x130c3eb88bb1112 0xd7e35486f08667)) (q (w 0x2372156c88f0559 0xfb6261881907b6 0x152c0b7851310cd 0x5c412f88ea87df) (w 0x62c13544118986 0x130c4be841116ee 0x18408981548823 0x111e4f28562887f)))) (q (q (q (w 0x142638080b30db9 0xdb2285c59d06d9 0x105c0534543876a 0x105e282897c814f) (w 0x26b22acc4c310d9 0x1d8a319c36d12ea 0x15e2364c7cd0b5e 0x2cec364853d01aa)) (q (w 0x139c26188390a7a 0x16c400c40d58f02 0x11a40c8841f01aa 0x11ac4ba8781127e) (w 0x23441c08ae91312 0x1e9206ac4c3000a 0x130c004842312e6 0x9ac54384108af3))) (q (q (w 0x21b40b88ae28d93 0x26e41ea81db0d92 0x226420a863306ce 0x3542bc800b0986) (w 0x18cc20a84648d93 0x2bdc364463392ea 0x130c29e800b07aa 0xf5606a85790c66)) (q (w 0x5d42088b0713d9 0x1046261880510da 0x1ac108879d1449 0x23341498add0462) (w 0x97c501858302ee 0xf5419d841102e2 0x1044d187190a7a 0x7540ee881907b6))))))) (q (q (q (q (q (q (w 0x2c025804f03b6 0x6f41b580d50af2 0x13e26186331372 0x130c430886302e9) (w 0x5d403d84168463 0x1cca03dc4c3100a 0x4240358a6d091e 0x51c3f2879f0e1a)) (q (w 0x1ec4aa85990b06 0x6bc44c845d0802 0x149438c83db0462 0x76c0ea81dd1346) (w 0x2440180410772 0x18cc4dc81bd01aa 0x77a020c04f0986 0x99410a819302de))) (q (q (w 0x99c2c0809f12fa 0x104005842304d2 0x18cc4dc80d5009e 0x1f844cc40418986) (w 0x26e4020889d0c4e 0x10626180d50c66 0x194451a8b0f1125 0x1ac0f3404f8bee)) (q (w 0x88c084c5cf00f7 0x1a403185dc828f 0x13cc01c8a6a80c7 0x9e44b680630422) (w 0xa9415085d9010e 0x1cb435b876f161e 0x1f0437785ef028e 0x13e1a3804f0de2)))) (q (q (q (w 0x13bc26783890b51 0x124c407868880d3 0x76e41b847107e2 0x77e15187c502a5) (w 0x130c3c08461013d 0xe0449f42318082 0x2902010c0d50042 0x24d206ac7c30ce6)) (q (w 0x17d454083530346 0x1acc27b425f8cb6 0x28e40c285e884cb 0x99e060887d054e) (w 0x1ac149c0c10d71 0xe5606483948713 0xbfa1eac4bb0ed5 0x106c1b644118626))) (q (q (w 0x39e474849d01ce 0xa9220bc4230141 0x12da20dc5cf0c86 0x92431e445d8dc2) (w 0xc60048030891f 0x83225bc8bd1395 0x554277ca8105f2 0x173c2f9865b0c5e)) (q (w 0x2d4c3b645799482 0x160639587470e72 0x1272319c255054d 0x9a404b4689883e) (w 0x1b2601483d68d67 0x24b21afc35f13f9 0x15b4151470d8246 0x2512151c2c10b5a))))) (q (q (q (q (w 0xe4180456d875e 0xa6c36e479d85fe 0x130c43247c58d36 0x1f8626188988faf) (w 0x4023f5c8e10e4d 0x5d2407c2eb11fa 0x167643582db0b3a 0xd961b2867707f1)) (q (w 0x22a233bc10302a9 0x190c2e7482186ea 0x209e592872c9047 0x20de51b88f710d5) (w 0x196627e8659124d 0x20e651b88f71575 0x20e641c828d106d 0x26da420c2370e31))) (q (q (w 0x3123c8c7910f66 0x1e843be80670bc2 0x79c2e740c5887e 0x1df605988ce887f) (w 0x2e123d0c2bf0dad 0x1d8a3d9c0cd0052 0x11cc1554865942a 0x269c06e82a68557)) (q (w 0x2c0206ec64304a6 0x23dc45188c71106 0x277c25788e9098a 0xaac05681d9012e) (w 0xc740e28a50815b 0x173c47088570c5e 0xaae19d87270c92 0x1c9c155831f11c1)))) (q (q (q (w 0xbc457542ab8676 0xa042c242f18676 0x7143fc4281851a 0x26bc152428d837e) (w 0x1d4c43a803e863f 0x1a442008423083e 0x1cd4504879b0502 0x130c18f42818516)) (q (w 0xcc414083608517 0x1d8c17882c702ea 0xa0619c87010166 0x28240ba80590159) (w 0x2cc15b82e106b2 0xa0419c87350e02 0xcf40ad845f0676 0x2d2056c33b0e4e))) (q (q (w 0x15b410681eb05ee 0x12e4035851d0762 0xa944d7817f09be 0x18bc32185f50d76) (w 0x1e6c2e786f10be6 0xce439a81c7134a 0x1d7438080b30676 0x6dc0d582e70e32)) (q (w 0x21b205ac19b056e 0x24c124875f1352 0x1d740b8833b134a 0x2644049875e8503) (w 0xb863ae833b0e4e 0xb844d282530501 0x1c9c05a8a790e6a 0x2b419e87190676)))))) (q (q (q (q (q (w 0x190c145886c816b 0x173c163824904a6 0x2cc19d8763134a 0xa2e541816c8503) (w 0x17242a785390f8e 0x249c2dc875f0b12 0x16242e442e189ce 0xb9e2c385830a62)) (q (w 0x1d6c4d782e109a1 0x1a9c17384b90986 0xcec2fb86ef0dc6 0x8c6282823085c3) (w 0x94c128824b05c1 0xb860cd816f0492 0xb9e4d7885b0b9d 0x1041188031131d))) (q (q (w 0xb8417383e30042 0x2cc19e87190502 0x5c419d87270e02 0x1cd40ad83610626) (w 0x8c605a80ad14f2 0x25f4140c9af0835 0x6ac579833b1412 0x2d411882b7036e)) (q (w 0xcec39380b3015a 0x2b619e87190e02 0x2d638c833b0501 0x840d5c0930eb9) (w 0x1d7c39a8a09016a 0x1d7a0dbc2450e32 0x6fc2f241ab8356 0x94c15588b314ba)))) (q (q (q (w 0x2bba118c33b0e4e 0x8c44aa82d10042 0xb1c16187630356 0x2cc3af800d036e) (w 0xce439a817504ea 0x2b4122823f0472 0x1c9c380833d0e32 0x1a0c577400d8676)) (q (w 0x3720dbc95505a2 0x6dc11885cf02fe 0xb1c16187630356 0x1d7c380833b0e4e) (w 0x1cd413a833d0e32 0x8c6035820c81bb 0x15540e386cb0c5e 0x6dc273875d1242))) (q (q (w 0x1cd438c875f05a2 0xa060d58734836f 0x166c0208461127d 0x28240db80b50502) (w 0x1cd4006819301ba 0x8e40ba80b30672 0x2b410c8245047e 0x1c64380833b0e4e)) (q (w 0x130c475400d867a 0x36006815c815b 0x1c643cd86730f85 0x11a4005836f00da) (w 0xf4448f89470036 0x16c03b808107e6 0x2d601584790f06 0x45406eca6b1319))))) (q (q (q (q (w 0x1cd43a98609075a 0x10043cd869102c6 0x17405a8b510b0a 0x1e0c03b83d1123e) (w 0x4ec255847b08f2 0x3dc09b80ff015e 0x2c2c5b8826b00aa 0x8fc59e802b05ca)) (q (w 0x4cc06d834702e2 0x56c19d8727001a 0x16c3d7836c816b 0x3bc070807700fe) (w 0x3861b0803f0156 0x2c0a480f31661 0x2d44bc40f780b2 0xb7c05a8174826f))) (q (q (w 0x340ad813706c2 0x248c47480f68277 0x3de00580290c22 0x23a407787af0101) (w 0xc40918145027e 0x3409d805901ee 0x3be0ad813706c2 0x28c120847913b5)) (q (w 0x3409b80ef0192 0x3d423240ef82b6 0x280458e89c1013a 0x324051817500b2) (w 0x10ec25b40f78012 0x26fa09bc03f08ca 0x4dc3c180f50ee2 0x2b040ba40f5807e)))) (q (q (q (w 0x119425b80e10f26 0x3dc07a80ab01e6 0x3dc02a836105be 0x56c006836105be) (w 0x2d44bc80ef016a 0x33437640558672 0xa542cf81d8816b 0x904048813f0136)) (q (w 0x3ec016807308f6 0x1ce05480c916e2 0x764139859f0529 0x4fc0a4847b0246) (w 0x2c018805301f6 0xb7c05480b500e6 0x3419c89f70676 0x15450e805502b6))) (q (q (w 0x94c21185848063 0xc842d1869b0492 0xcec39387db020e 0x56c11c836105d2) (w 0x15619c8735001a 0x107c09587ad0b09 0x1a6c129810b0ea6 0x41c02a82a90642)) (q (w 0xcec39383390e6a 0x5d411c836105d2 0x340ad8031167a 0x1ce129899a80ab) (w 0x15602a80310e25 0xc402a8339066d 0xca40cc87128123 0xc419d87270122)))))))))) (q (q (q (q (q (q (w 0xcda048c0550626 0x2462070c0550062 0x192c25187e5074a 0x1c4c3ae89211002) (w 0x27d44da40ef8ebe 0x134420f83b50ef2 0x1b4c08586a90ea6 0x199c25c875b135e)) (q (w 0x7ec07787e91592 0x1c641ac80e103e2 0x1d7c39a8107067a 0xc4c018833b0e26) (w 0x38619c809100aa 0xabc23184d710b1 0x158c4f28475082a 0x1540fd855f115e))) (q (q (w 0x38419c82450122 0x15419c8337001a 0x107c3a940558062 0x1f7c47084a90b0a) (w 0x1c9c3898735020e 0xa4414183130676 0xb7c018815b06c2 0x83a006c00d00aa)) (q (w 0x2544317805580d6 0x1cd408383210b9e 0x86419d87270e26 0x3411a87190062) (w 0x297406e400d8672 0x6fc0bc817f0bca 0x18bc106820f038a 0xedc49640318b9e)))) (q (q (q (w 0x1cd458a85ce8123 0xf7403b40dd8eba 0x1314363407f80fe 0x2d9c364878281c3) (w 0x220c006815b1232 0x11e45b340ef938e 0x1e7c44180ef11d2 0x184447440ef801a)) (q (w 0x3ce0068b670f3e 0xf9429889d70eb5 0x7445084e3092e 0xb4c0ba40f5803e) (w 0x1d7c494824312a6 0x1427180f5098e 0x1b1400f801d019a 0x125c1f281f70bee))) (q (q (w 0x1d8c2e7862f1142 0x1c6409280ef08f6 0x1e402e821900de 0x1e0c02d808101e6) (w 0x2d9c014815b0f3e 0x156c4ad40f5801a 0x228424b83e501ea 0x1e4040847b01e6)) (q (w 0x56c3cf878300b6 0x3d60068b670052 0x2d343af881d0eb9 0x288c189800d0f3e) (w 0x2a40fa81750486 0x20407a877b028a 0x11ec3c1876300b6 0x1e7c07980ef02b6))))) (q (q (q (q (w 0x3be0068b670052 0xdb40ba837d0fe5 0x1e2079c05b00b2 0x2ac07980f59662) (w 0x3bc3d980f901fe 0x2d9c3cf80cd0052 0x3d2077c00d02b6 0x345b3815b0052)) (q (w 0x3de0068b6681eb 0x3fc07c80ab01e5 0x3dc06680290f66 0x343cf815b01ea) (w 0x2d4177814881e7 0x90c0ba80a905a6 0x20423d80cd1496 0x1e0c02d815b0052))) (q (q (w 0x2d600680f30f3e 0x1419f8a231401 0x1e40378081048e 0x3d63cf805b02b6) (w 0x151a085c05d0f8d 0x1041e183e503ee 0x3d4393810b0eb6 0x228400d8057016a)) (q (w 0x3340778007000a 0x1bc38c80810432 0x16c0ad802900f2 0x3cc006879f0f06) (w 0x2d9a00dc00d16ce 0x1d7202bc00d0052 0xfcc36f806f8a56 0x1f3c10c83db07ae)))) (q (q (q (w 0x1fc3d980ff0362 0x1d7c598861106da 0x33407c80ab13ca 0x6c3cf8b6700ae) (w 0x2c0a05ac15b001a 0xe0403f875b0432 0x15c1f9815b003e 0x1d7c3c1847b0ec6)) (q (w 0x2d9c05a847513ca 0x2d9a00fc00d0036 0x1d0a077c00d117e 0x175c2d380f3869e) (w 0x11ac1f980f589d2 0x27943af847b0ec6 0x6c5b380b508ea 0x28a435e40f9801a))) (q (q (w 0x7428984e10972 0xcd403f816f00ba 0x1d7405485331446 0x10b409880410282) (w 0x1e7c02b83f302b6 0x1d7c1ee847b0736 0x1d6c002847513ca 0x1c00d877101f2)) (q (w 0x2d43c1801f01de 0x760068b67019a 0x162c42984b91291 0x3e43ad801d1232) (w 0x1dc400f80ef0802 0x27943c7847b0ec6 0x6c5b380b508ea 0x1f243a0401d801a)))))) (q (q (q (w 0x1e6c36f86730446 0x1d74013871900ba 0xe041f6818d0682 0x15c1f980f50eb6) (w 0x1d7c23d876308d6 0x1e3c3b88a1313ca 0x33400d80b508ea 0xcb4197817516ce)) (q (w 0x7e006879f003a 0x7c3ad89471121 0x1c00e8a1301ea 0x11ac066879f07e6) (w 0x1e3c23d87630ee2 0x2d423a89e50ebe 0x76006801b16ce 0xeac3cd86910c69))) (q (w 0x100421683ed0eba 0x3d43ad838108d2 0xfcc0038a130ea6 0x11ec3b1846b019a) (w 0x11d44f2875f0f1e 0xf740ad8771003a 0x2d43cf801b0f06 0xfc00d16ce)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,103375628089504463476408327),(1,220453289410566),(6,14429986849),(11,126455515504777),(12,9187577556224219463794),(13,118211459735585),(14,118210184667169),(15,118210050449441),(16,1058472920454586482),(17,14564253847),(23,8892303533211192443049),(24,2176963527267756400654),(27,264937304471315608136763785234),(31,544759510679549847462585991314),(32,1058472920454709362),(33,8117481711128026448011),(38,47834259308566),(39,74962256289190363632361504),(42,166029477404710),(49,213858165866511),(52,113652235457531251960594505),(55,129755929460842),(57,522480784196984887),(61,1950094376000938016),(70,4206321569051258912790),(72,8080597252170094690443),(73,508965585724825647),(74,8670960626972531286130),(75,8338914727845095194738),(79,124258908258418),(80,64987511238522682488291475),(83,64987621918987124745617555),(86,71032952232041246404968562),(87,121508719665298),(90,118761685311521),(93,11437373171306787553299),(98,708129208706739472801042989074),(106,105558485549103),(107,9187455941986816770182),(110,1053944570607689742),(112,9150639029330808291442),(114,1657386792527921232),(115,581898015048859899945064489075),(117,9187564034427402395801),(119,968389381894234145),(121,105556941873185),(122,58032903962531426745319457),(123,14429650977),(126,9187383873397796814996),(132,35737349513248),(139,1824007880823758854),(140,36270136028414079079350296),(141,27202970889757340920266758),(147,986399381619105906),(148,1058466323049701515),(149,8117553796211801292946),(150,544751652587908354480348020884),(151,36574249190831991095230496),(158,12953329723),(163,62126769430560),(176,12885172249),(180,93700901469985510829514802),(182,222104838832168),(189,31131758528153741401669642),(190,13208413748962376736809),(199,1040455772226838663),(202,1441187618846343197),(211,1612345298024603689),(212,75264524655623515695136942),(213,1080992557389242415),(215,8523413684433464967302),(217,594274090083935937877033205900),(220,36271980955053267146473504),(221,100948663637102303664816142),(229,74962034730069013874352183),(236,121510666362994),(237,3858483556528270033699254185809302377705127942),(239,2066283061724913549334),(240,1053937981793214605),(243,15975173128199684227086),(244,10994750418568285085706),(249,130304208887976),(252,1558304301049856059),(254,16108069005),(255,1085496715363328157),(261,11142342363015744405542),(276,4132304886632685076520),(278,12081045679),(280,166029477404714),(285,2398324453952643661847),(301,34456525915544701768908806),(303,8782565628357388804040473824280608),(305,1121520564580032626),(306,15053047625036465766440),(307,6287836686234260446678971253407754),(308,1017931725836279922),(310,97863179329587),(311,819754100241612915),(312,837768498751094899),(323,1049465171511795922),(325,1918673077040220094479),(326,17833574512392270791196678),(327,35738154827808),(329,47832447057934),(337,7626953570371634206016490975977494),(342,616566986015761324875837718642),(359,31736664204860319722733592),(361,55315034689386229911437448),(362,9187564043223428407410),(363,8855473083357954695210),(364,1085494516071604377),(365,9187564034976151478425),(371,8486321959278500765718),(374,616566985978867821882864173170),(382,8783244019498880289936320820887575),(405,6491148534273734070906387322748960),(409,8892389116448727556210),(424,1441187618913452080),(425,1441187618913452064),(426,117279825469317511861731360),(427,1441187618644951072),(429,1288079525166833686),(430,1581102),(431,517972787999858726),(433,58829979705429),(434,504449343190302792),(436,1121522765482598514),(440,63229099991127),(441,13208332681419567013961),(452,47832447180832),(458,8154429269961918849171),(459,128108541304966),(462,131957033410763),(463,1049459124130234482),(464,136355549880457),(465,39216931939441972540383522010923368584),(470,190221619183627),(472,157233317101590),(478,128657491894475),(479,119860459298963),(480,1053963273782337650),(484,1630361895557636173),(486,1630361895557537869),(490,8855491060922825105507),(491,923349534779752584),(501,50032745381907),(503,5030631864561997070001467347763314),(510,105564793470998),(514,34759827421229969580310534),(516,12766687287315840819219),(520,1414234190802993194),(522,118211795902578),(523,64986330538815023928729714),(524,120410819158130),(526,1035946121862733938),(527,120410953375858),(530,120410684416114),(531,69521278381151396816289907),(532,8338910223695174844530),(533,8080637785666051260531),(534,981901281160478835),(540,74962256307210263055564860),(542,9187460449436949430387),(543,292760367212527630),(545,75264524642104469267742834),(546,66498926925102680015872140),(547,132506990575792),(548,13208413754460270542886),(549,9187451441139525550229),(550,73752592532275843088703636),(553,7084031659498214383642),(554,12618608874393092939858),(558,1035949424760160412),(559,7121271971551621939357),(574,7464223873909382567510261274902572),(576,72846304004942242701181104),(577,4464621020979015458849),(578,33853944816855327812714540),(581,4464630029826665177143),(583,98410049232918),(588,3408064),(600,517290348698303259407778375541522428297268),(601,13355960685452451438683),(602,986407080079573106),(603,995415378645115026),(609,129208120270962),(611,15436898419),(612,15705333875),(618,1010267275345448851108805279782),(621,75264229494199290384801945),(631,6491118808599484406086204083363854),(632,1288077325875019790),(633,3154378778),(636,36271648864101102147436584),(637,15053083657681976754216),(644,83566574960666),(645,1121531011081502901),(648,9150670557827942711496),(655,32644945142686766466457614),(656,58830449360938),(662,8670987648569556943002),(669,2454448892348718348022446475845676),(672,1058458625931321514),(673,1058466323184050376),(674,1080994218401595534),(680,11806425149670160793647),(681,481918149437308975),(682,1657386792527921200),(683,7261682063566002567025611843829807),(684,9150643533478043730034),(688,1085481871217631337),(692,9187564043225978699891),(693,297139765530791377438882824240),(695,8707921675711766282354),(700,58030837683970552075911182),(701,134705409581170),(702,9187537010630480781426),(703,72544220132991775053922418),(704,792356587177400502835592642592),(705,134155586650226),(706,134154512908402),(714,297140067983800868063471370289),(715,136905641074802),(716,136905640812658),(717,9150643533480057020530),(718,616566985868119814990397153433),(720,134704402956403),(723,62129386946608),(724,1693419988130267224),(725,1693419988130267192),(726,1693419988130136120),(727,66527433523256),(729,544998783407841367),(730,1414180315135959090),(738,4243161012352003268634),(739,14020070494803673833564),(740,208914994790460),(741,208914994659388),(742,208914457788476),(743,432),(744,66528171884636),(745,63779258589244),(746,59379802447931),(747,544997684231733304),(748,544971292731113504),(749,11806740428032691372064),(750,213856219643910),(751,1666398390298755122),(752,216055242899462),(753,218254266155014),(754,213308745809960),(755,34456525915544702910005266),(756,222652312666118),(757,224851335921670),(758,224853617901608),(759,3449143),(760,3481969),(761,3514655),(762,3547451),(763,413),(764,1000275199001013012507903836174),(765,1734183115005916004366),(766,3383583),(769,333304858486767638),(770,1121530462063755417),(771,50031738748942),(773,1288149344155197472),(774,282281158557949450902709796903),(775,4132358931477682290728),(777,3187043),(778,3186983),(779,120960977133715),(780,3186987),(783,1121528814205796521),(784,32038452901873012317683722),(786,19647258394225192691040270),(787,986406526230118514),(789,463901001343385614),(790,2951812344557387202574),(791,3547439),(793,11437499269896189689875),(795,3186995),(797,8486497689285307326664),(798,30790016974870),(800,7453272829182474403979),(801,3547447),(802,8707921672960638042284),(803,3383611),(805,32644945066126123295170586),(806,13208332681418425950255),(807,1441187618846343216),(810,36574286156377732552253472),(812,9187564043223495475315),(813,3547457),(814,9150602992287317287026),(815,28110587807869520008265734),(816,3318099),(817,3431499767861029175324),(818,36272091640008665385730100),(819,1062978720179241074),(822,4169446095851635474446),(824,3481935),(825,3514703),(827,157240564908046),(829,3187027),(830,3318105),(832,3449175),(833,1121525515335147634),(834,3514711),(836,990912328974418034),(837,1062974317032202355),(839,8855495625552462184620),(840,3514715),(841,842271545871089778),(842,1121523864993988761),(843,1418666320362446862),(844,2398342472750273396758),(845,32989308665882),(846,481941791085092944),(847,4464634545524142047297),(850,2941249),(851,3449191),(852,3481959),(855,9187564043226314358899),(857,8338914727844826472562),(858,3383659),(859,8855473083357954695207),(860,2147663886),(861,3481963),(864,986406529451376754),(865,1017933926604423282),(870,3416435),(871,3449203),(874,75264635128894884081246356),(875,35737886392352),(877,3449209),(878,2147696662),(879,62129588273200),(880,126458670014677),(882,8486367065094702358570),(883,9187464955233519591538),(884,128658296430691),(885,11585037195888474431514),(887,420),(888,424),(889,517970588104065111),(890,124259109585010),(891,1116998272919207993),(894,48384350666807),(895,981884784526180375),(902,986399382491603083),(903,8117481728719608438817),(904,481918149437284378),(909,3210102802481504583694),(910,9187564043225643245683),(913,26391433527334),(927,1035945574924869696),(933,70730646814484620961644594),(935,981902378725490711),(939,1080983769819512859),(944,1080969476167819296),(952,14832836817),(953,136904768463029),(954,8117274542246364086411),(955,66528238829624),(956,136354877808745),(958,30239724142617),(959,12482994203),(960,1058473471284658290),(961,119311441690777),(962,13872496542763753201752),(963,1035947773545725979),(964,544999334170386520),(965,517972787932479526),(966,9150666051479267770566),(967,119311240405195),(968,299616248522722925113529073690),(969,981886983751221391),(970,3547423),(971,11142297321521979711530),(972,11806425149669892284448),(973,428),(974,1414163272303001611),(975,12886179873),(976,292764215570333721),(977,11142315338119512449038),(978,9150643533480191475826),(979,282266651374322594358569009170),(980,11437526296992653131814),(981,1121528812863619241),(983,118211527385238),(984,544759209186050283942687490201),(986,4280058992004488953888),(987,120407060603014),(988,3416379),(989,1010262439420710375717817466898),(990,3099395317540793450536),(991,986407080079966322),(992,3481903),(993,183623811121199),(994,2213875032562933694490),(995,463901001410535438),(996,1504261105521393678),(997,3416445),(998,136352328237113),(1000,8043753311868605218931),(1001,3416411),(1002,9187564043225643262066),(1003,9150643533478379274354),(1004,1771099121151471960078),(1005,118211795427475),(1006,1085494518957547689),(1007,416),(1008,71032915243979706371031154),(1009,224854490456104),(1011,72846304000435343800713352),(1013,819718358127042586),(1014,792727553399939208),(1015,58830046847058),(1016,8486484158686758821927),(1018,9187564043225978830963),(1019,17833685210871661313736710),(1021,32340684347767820887670790),(1022,11142315338119445266446),(1023,1116976274834137143),(1025,129207784136843),(1026,129207784038539),(1027,13355951674953587712047),(1028,3416427),(1029,35738087735338),(1030,1711429987989159996),(1031,75263159303789047847223432),(1032,9187537021627811831922),(1033,13577312603837364183087),(1034,1080966169512763424),(1035,792711609139134497),(1036,1062978720179503218),(1037,8634112159971199967296),(1038,544998784414605372),(1039,131957100593194),(1040,56630687907854),(1041,311),(1042,8523377665534265466995),(1043,8855274924974552252467),(1044,136905573990569),(1045,118211594494102),(1046,120410617782426),(1047,27506272503542194532073478),(1048,66528171720760),(1049,517964540790104090),(1050,9003029041347177382002),(1051,9187577559523090161840),(1052,9187564043225575891120),(1053,990912325082046578),(1054,1441187618644819997),(1055,108208048433061136637419590),(1056,16174686254),(1057,1630365194696540234),(1058,1121528813870252208),(1059,1121523865396904051),(1060,134705007009907),(1061,8671010165468786425970),(1062,1035925232752582790),(1063,56630755123222),(1064,75264487744095128156168307),(1065,63779392733266),(1066,119860459298951),(1067,517946396431958042),(1068,1035946675981140168),(1070,1288077325875019802),(1071,1121523315976634537),(1072,1121523315976364201),(1073,1121520564311597170),(1074,136347160117308),(1075,8671014676764995158130),(1076,1044962122311319752),(1077,1121530463808970968),(1078,1117016964482875506),(1079,940931153109909556066077073440),(1080,58829979648070),(1081,1058466873409683661),(1083,9187514494833447813320),(1084,1121530461929537689),(1085,1612416766616289350),(1086,1396163716999209010),(1087,1062978719844090060),(1088,3210111812980367835146),(1089,986407080079450226),(1090,12885401659),(1091,128649035210778),(1093,186368428949510),(1094,7785513020),(1095,72846451641947976275509362),(1097,35738154893344),(1098,1080993118353596618),(1099,27506272508045244336586758),(1101,1666466567536140370),(1102,986406527370879090),(1105,986406529921523826),(1106,33853944816850376856010792),(1107,1085494518957662409),(1108,4966629390),(1109,1062978719844090057),(1110,134704738500723),(1112,34458149440711615975153682),(1113,265742617940451370),(1114,1058472919582457970),(1115,972895730301067417),(1116,222108463186019),(1117,1085496717980950733),(1120,1040449725516931207),(1121,517972787932512298),(1122,9187523510829668024489),(1123,8670956121169920614514),(1124,1121528814138876077),(1125,127008761258150),(1127,3154378774),(1129,32989308600346),(1130,35738087718944),(1131,27506272508045244403736594),(1132,1540287703315832914),(1133,4464621023177971605563),(1135,202317723664461),(1136,517946946456313882),(1137,1085496168560664777),(1138,1666466566462398514),(1139,12323415953562860650510),(1140,121510733349021),(1141,8560329705972183711912),(1142,108207753244623559900061766),(1143,132506923630797),(1144,1540294300318351379),(1145,1121528814004502732),(1146,8670987648570161209459),(1147,136903762043084),(1148,71032730754029767500349595),(1149,508942495779250208),(1150,136903761952921),(1151,1017933924591100018),(1152,50031738748950),(1153,1121528812863561843),(1154,1121523865061171353),(1155,1441187618846343200),(1156,69521278376613707965841523),(1157,1441187618846277664),(1158,9187564043226314375342),(1159,14462706747891402465286),(1160,8080642278820318175346),(1161,132506654941359),(1162,111834161457776018038775858),(1163,7969822195093433688214),(1164,990912328974811250),(1165,69823546729544850863652978),(1166,130306826453197),(1167,986403230916870298),(1168,16108044397),(1169,6494033124652764741768),(1170,11142090152090762821673),(1172,8670987639222433071242),(1173,8117288054694178029595),(1174,986399382491603098),(1175,1666395090622799925),(1176,1711434386572542012),(1177,1842034374364004401),(1179,1121520566325100658),(1180,1711431637256331309),(1182,136354006221005),(1183,1058472919313989746),(1184,17531416866987303042629638),(1185,1666430276136091730),(1189,1121523315305160857),(1190,12618090910408166268950),(1191,1072075721242671580855396352014),(1192,2213875031462885253146),(1196,134704335847539),(1199,113648177709826069652488308),(1200,116009685147786),(1201,157233317150742),(1202,409860005374984217),(1203,224854087524358),(1204,1441218405574549536),(1205,6368939076971017257972522568499240),(1206,1747432393037717551),(1207,222657211752454),(1208,1819489987075645487),(1210,1058472920589369458),(1211,120960977551507),(1213,1504258906229702670),(1214,1058473471284396146),(1216,1288079523354746894),(1217,136903762042904),(1218,977399328853729337),(1219,1121523865061097589),(1221,1040449725651321031),(1222,1745010702),(1223,98416425255046),(1225,1121523862913581171),(1226,75264155639667351533183090),(1227,1035946125889290374),(1228,1017933926738837618),(1229,63779392602162),(1230,65288783381671362860073107),(1231,131957301944492),(1232,129204025663563),(1233,995413728706117746),(1234,136351656902706),(1235,11437499272096421175334),(1237,127008760782983),(1239,126456051392551),(1240,1121528813870399654),(1242,9187446934790850691186),(1243,11806461178467179749408),(1244,129207784546474),(1245,9187537018878160076914),(1246,1040455773099180166),(1248,547222696003848361992449523848),(1249,1058472916428152946),(1250,6369444173129812637842476311650351),(1252,127004733890631),(1254,130298302439483),(1255,8671010163816297185394),(1256,8634112154473641828406),(1257,990912328102027403),(1258,1058466873409249419),(1259,13577348635934797389872),(1260,7969898749689559433364),(1262,481917599413059631),(1265,1558304301117038618),(1266,16174973137),(1267,1121528812326690991),(1268,13355929156955920621615),(1269,13356523701934580719690),(1271,1121515066619011186),(1272,39216688545572550453213186462837874828),(1273,1693419988063158328),(1276,65288783476248604570755208),(1277,292766964819165209),(1279,517976086736068650),(1280,544759510679549847462585925770),(1281,9150666051479267508390),(1282,1080993118353195178),(1283,13355960682153648021546),(1284,517946396499173398),(1285,1116992770998689846),(1286,13872496542763753201720),(1287,157231907782663),(1288,940871004106088858559850184732),(1290,66528171753532),(1291,129206643695786),(1292,517963990832963606),(1293,65591900280288358920470668),(1295,11437499272096421175318),(1296,4300346260868479114723735159013512),(1297,864795044787683505),(1299,3154329622),(1300,14630608971),(1301,183623408468015),(1302,1504258906229653551),(1303,1396163716999208998),(1304,6125438744705404038538038238920710),(1305,1085496717980836020),(1307,1121528813870227632),(1310,118207768879242),(1311,1121498024188764299),(1312,3506368),(1313,35738087784480),(1314,487304290122605574295806762269036482232358),(1315,767611684168065468537604784168),(1316,13355951674954057474095),(1318,136905372631213),(1319,1067467472507240590),(1322,35738154893360),(1323,824220858578329632),(1325,797193762584780814),(1326,213858971246598),(1327,1121530463808970936),(1328,127008760971369),(1329,34456525915544702910005271),(1330,1085496717511073962),(1333,213858702778378),(1335,162181455118376),(1336,224307486441571),(1337,508942495980576800),(1338,8634112156672665083962),(1339,767614100285683728870908674075),(1341,2176950012070290743302),(1345,222654258888719),(1346,960732746783178471124440047654),(1351,11585037196439035723823),(1352,16174710961),(1353,828762948696719399),(1354,132506654941360),(1355,1121523314298642585),(1357,7261399777570449922909246547361830),(1358,65289927079803932852248712),(1359,65288746582760457151651976),(1360,9150404801458388541468),(1362,65288783476248604570755222),(1363,13208332681419566800943),(1364,14314966166514163875880),(1365,1121528813870096557),(1366,1058458625931436205),(1367,34456525938062699905761286),(1368,508942496047685664),(1369,1121530462130839705),(1370,132503232192684),(1372,15052962048396000591900),(1373,1121528813870317752),(1374,1531950),(1375,1121498023584923801),(1377,981886985562406939),(1378,8117490718327281238164),(1379,66196547657538609962229900),(1380,1080993118353334442),(1381,7969817691493806317718),(1383,4464621008333423632416),(1384,7674566196924746129544),(1387,75263491412736369298186390),(1388,111829881506892948957519927),(1390,8117432186925086769185),(1392,91277847448039477437923375),(1394,72544183090809514660061227),(1395,1117012566838542363),(1396,1040455773166362759),(1400,132504910127280),(1403,1058470170803527819),(1404,9150449853955188408377),(1407,14905478146905801613352),(1409,544997684231667760),(1415,9150666030035837517881),(1417,172627285393437),(1419,166029410254886),(1421,6789108968389319221384),(1423,1499182),(1425,9150638968851158327395),(1428,1053963273782313099),(1429,13577884630816545112111),(1433,1581110),(1434,1414190210337841178),(1435,12618090917005437362198),(1437,1062978719844090065),(1438,106115489931417),(1439,97311141617696),(1440,7674638256168789663790),(1441,8892253978219376779400),(1442,66496823744058005826723980),(1443,34456636623030742931537938),(1446,8670960626971792859293),(1447,1121528812594954408),(1449,11806461178467112640544),(1451,846853145309220564801958363154),(1452,292766415063482400),(1453,1318502717786347765770225310580742),(1454,33853944816850376856051752),(1455,19647221532260593261871119),(1457,56826413324833400894414988),(1459,12886147105),(1460,1062978718434410635),(1461,8117432186374928293921),(1462,1085496717980688557),(1463,792356586586645258786186911776),(1464,7932928700348475007112),(1465,64987289796530653948436616),(1466,8117490733720645378202),(1467,1058470170803470504),(1470,12691900403601294032920),(1471,9187564045424129581225),(1475,71334740861516985543000203),(1478,14905446625006609326090),(1480,886401642377635721902182293551),(1481,1035913683047817277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568800,get4 s2568800 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568800 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1004393807315f1 0xe0427180ef0322 0x3d42d4875b09ce 0x17dc36c88310b16) (w 0x7400f8a011232 0x27943c783dd0ebe 0x11ec23a87830ec6 0x1e7c05a846b0ee2)) (q (w 0x1400d83f316ce 0x2072002c00d02b6 0x48c3ae81450626 0x1e7c0ad805313aa) (w 0x108408f849a8037 0x744e9800a803b 0x76006879f000a 0x9fc1a780310e31))) (q (q (w 0x6f42e58a090c82 0x202c371814d0296 0xc6c12985f70d36 0x3439a879f0e86) (w 0x1c6200fc0050016 0x1b410c852b01ba 0x2040f781f700ba 0x2b2c3d7817500f2)) (q (w 0x7c39380cf05a6 0x12bc3c184a302b6 0x2d9c474802d00a6 0x2c091801d1346) (w 0x7e006879f000a 0x28c474878313b1 0x74257801f0192 0x76006879f16ce)))) (q (q (q (w 0x1dd40a280a91445 0x1b7c3af401f80a6 0xfcc4f28219004f 0xdb4016807900ee) (w 0x1241db8ac70eba 0x2d9c0ad80530776 0x2dca02bc00d0f3e 0x1ce25788e9005a)) (q (w 0x1cc0a182830259 0x2c05184210142 0x2d9c002815b00ae 0x743db800d0f3e) (w 0x76002800d0f3e 0x282202bc82b06d9 0x10b2039c8e10696 0xdac1ec83dd168a))) (q (q (w 0xd0c06a871880ff 0x286006836f07e6 0x21c43ae848b0081 0xfcc23d80230ec6) (w 0x141c2836f16ce 0x16d2011c00d0726 0x162c2ba86d10bea 0x1194020840104a6)) (q (w 0x1f8418d848a816b 0x2d9c05a80c908c2 0x1c9c00e87530e6a 0x14fc2ce40b5801a) (w 0x3561ed836d07fe 0x27942b480ab0ee9 0x11c06f881681df 0xf6450b8775003e))))) (q (q (q (q (w 0x2cec34580ef07fe 0x1e7c0298b6702b6 0x324230800b0fc2 0x8c05a876301aa) (w 0x1d4c05087270636 0x141c28735003a 0x345b3879f0726 0x1fc04e842c81ab)) (q (w 0x1c741ff836b00ff 0x1d8c06a84650082 0x1e7c5b3815b016a 0x8c1c98005070a) (w 0x1d4c05087270636 0x8e0068735003a 0xfcc01188710eb9 0x8e1b7801d0ea6))) (q (q (w 0x194436286e30961 0x17dc24185930b22 0x1d8c23582c10eee 0xc6c0068b6708f6) (w 0x4543258b1e8143 0x1043ae83ab0a66 0x1d6c05087270ea6 0x11ac18d875f01ea)) (q (w 0x345b3847b0ec6 0xfcc0ad846900fe 0xf1423a89e50f3e 0x1fe0068b670f06) (w 0x1e4c52a8219102d 0xfc0a082c10626 0x33c06480e30e4e 0x740ad807f01d2)))) (q (q (q (w 0x1d8c01187350f3e 0x1e0c1ee877108f6 0x118a03fc00d16ce 0x24ac03940b5882a) (w 0x119c23180b10876 0x35605580b502b6 0x2d9c45b872713ca 0x38e006879f00a6)) (q (w 0x154410c82170e31 0xc4c3c9804b14aa 0x17dc328803f0282 0xc5c0bf87f681df) (w 0x169c1a887190342 0xce0198219045a 0xcc03b806d0689 0x1d7c07780a901be))) (q (q (w 0x14c39a8b6702b6 0x18f42fb86510f3e 0x1d8c16082a502ee 0x173c32187270162) (w 0x28fc4fc403387e6 0x1d7203ac22d00ea 0x85c1d581970cce 0xf6c081804b0926)) (q (w 0xb406f83ff0282 0x1b403a80770056 0x1e7c0298b6702b6 0x1d41ad871880eb) (w 0x1e6c2f986910066 0x38c5b388b70ea6 0x2c439a80050016 0x12dc3e8840108ce)))))) (q (q (q (q (q (w 0x8c006807f08c6 0x89c2f24033803a 0x14c06a803280eb 0x1cd43cf80050016) (w 0x8c03f88b70e4e 0x119a019c00d16ce 0x8c03f80330192 0x343a1800d16ce)) (q (w 0x162c34f87428047 0x2c51e899c8067 0x14c4292887f0772 0x13a450682b70066) (w 0x131c07b800502b6 0x742fb86d90f3e 0x343b1858b0eb6 0x1fe45585108067))) (q (q (w 0x3562c588850b91 0x8c019807f0ebd 0x1b8c06a8531098e 0x1cd400e87630bee) (w 0xd0c3934033801a 0x71c129871900ff 0x1d7425d8a070ae6 0x162c24c86cd1012)) (q (w 0x1912071c00d0ec6 0x1d7c2b38237047a 0x11ac2d4878909ce 0x162c26380230066) (w 0x1b8c06a80e30a62 0x1d6c2fb86d90ec6 0x3439a801d0ea6 0x38e064841c8067)))) (q (q (q (w 0x1d7c2eb80f313ad 0xee41f285310a7a 0x3be3b185f70d8a 0x1e0c07781f90eb9) (w 0x1d6c3cd869108d6 0x7a077c00d00a6 0x3ce04080790f26 0x3d623383850732)) (q (w 0x56c4cb840101de 0x1d4c39a81d90046 0x38c0058053003a 0xcc3cf800501ee) (w 0x1f1c38c40ef801a 0x1e410c822d00ba 0x14c05480df0102 0x1de41f380e481f3))) (q (q (w 0x2634298853d0ebe 0xeac3ae836d07ca 0x1d4c20084150926 0x17dc362879b0d22) (w 0x394074885881cb 0x40c3c98079005a 0x1c9c07c81410086 0x14c07780b1019e)) (q (w 0x140ad875b0016 0x764006879f0046 0x3dc01980e3003a 0xadc50487268067) (w 0x24242df80b1019e 0xb43e88b73072e 0x76431d86e106ce 0x2d9c23d879f000a))))) (q (q (q (q (w 0x1a52021c00d02b6 0x282415b843d050e 0x242405880cf0e4e 0x109a072c47b000a) (w 0x28c3ed899713b2 0x1e7c00280e50192 0x3960068b6708f6 0x11941b6809d1589)) (q (w 0x3be06480a30fb6 0x7401980e50e69 0x288c3c9807c81cb 0x3de029803f0eea) (w 0x56c06780f90e4d 0x2c02980f701ea 0x10c07289ef01c6 0x1cd43cf801d000a))) (q (q (w 0x8c5b3847b0eb6 0xce019800d02b6 0x1ba021c05301e5 0xa240ba81f10fde) (w 0xac200809d027e 0x56c54e846501f6 0x743a980a30192 0x16a42fb86d880df)) (q (w 0x396235856709ce 0x28600680a10e85 0x2843af823701c9 0x1d8c2c583430e4e) (w 0x16a401882ce8143 0xc7418d86d900d6 0x28542fb821903da 0x1c403e88310ba2)))) (q (q (q (w 0x1d8c2c580a10e32 0x764037846b08f6 0xf1402d83df07a6 0x140ad836d0e6a) (w 0x2406d8023003a 0x2762018c4a30fb6 0x10c4458406f88f2 0x202424884930a36)) (q (w 0x14c43cd84990d22 0x1d741e183ab07ca 0x20c00484cb1386 0x352050c7530206) (w 0x3429884990f96 0x3ce03588a881cb 0x3cc38c83430fd5 0x28407283e5074a))) (q (q (w 0x1cd43b1846906de 0x11ec081809d0626 0x16c07781410292 0x113c037836d0062) (w 0x8c00e800d02b6 0x28c01987db0192 0x1faa018c00d0f3e 0x454432884709b6)) (q (w 0x1cd418d84a30ea6 0x1d0c019801d03b2 0x37c232406f801a 0x276055842d0086) (w 0x3ec01f828901ed 0x33c232842d0156 0x1e7c011801d02b6 0x3400280310016))))))) (q (q (q (q (q (q (w 0xc4c47040a180de 0x2740a0803f0206 0x1cd4011801d02b6 0x14018800b00a6) (w 0x1c9c037800d0f3e 0x37c021409d8142 0x28622680b48087 0x151405ac64b1081)) (q (w 0x2841b683e50a62 0xeac148828901f6 0xb40fa875d02ea 0x1e403e88b50056) (w 0x40c3c9804b0626 0x56c0a0870f007e 0x743a987350046 0xc400580530066))) (q (q (w 0x1bc006879f000a 0x56c021403f813a 0xc4005801d0046 0x1e7c01f806f000a) (w 0x6c407f4043801a 0x1f2025c02b0102 0x5d451181fb170e 0x119c1bd836d0096)) (q (w 0xcc011815b0086 0x14018800b00a6 0xfc05580a900de 0x27c2021c00d0f3e) (w 0xb40ba836d03ee 0x1e4c03c807d0056 0x2a4055804315ba 0x2c029806f007e)))) (q (q (q (w 0x14006815b0f3e 0xfe0188023003a 0x2b740a487931435 0x2852021c79f02b6) (w 0x10c25181d9110a 0x1d8c00e87350046 0xc4005805308f6 0x3401f879f000a)) (q (w 0x1be25189308087 0x1f2c037801f0f61 0x7e3cf815b0932 0x1d7429882190a3d) (w 0x76445a83e50f62 0x1b43c98719003e 0x8c02e8049008e 0x743a987350066))) (q (q (w 0x1d8c23a847906da 0xc4005805308f6 0x3401f879f000a 0x151a036c0430626) (w 0xf941d58531016a 0x1dd4387875d0206 0x14c3a981d90082 0xf92037c00d0f3e)) (q (w 0x2763cf80530e1e 0x39404e8139003d 0x3a407881f500de 0xc4c036807900fa) (w 0xdb43b180530086 0x11ec3cf87350016 0xc401f847508f2 0x74002800d02b6))))) (q (q (q (q (w 0x345b380330046 0x228c0248ad0803b 0xe54474800b005a 0x107c34486c1105a) (w 0x2d9c002815b024a 0x7e00e800d0f3e 0x14c011c1d90289 0xc600e815b0242)) (q (w 0x1a4c08e80a3082d 0x2d9c00e80050016 0x1d6a019c00d0f3e 0x1d8c2ac875f1606) (w 0xfcc22589e50432 0x56c03c8a2100ee 0x279407c804a807f 0x14ac45a854b0eb6))) (q (q (w 0x56c3c1803f0092 0x2dac19f872700a6 0xcb40ba802b03b2 0x2d9c00f8031065e) (w 0x774006879f0682 0x20201fc01d0066 0xf6c02e875b14b6 0xee42958051116a)) (q (w 0x56c1a08719007e 0xcfc39381dd00a6 0xcb40ba802b0242 0x7c0198031065e) (w 0x345b3801d0f3e 0xcc00f8031060e 0xc600e800d0f3e 0xc405581d916d5)))) (q (q (q (w 0xcc00e801f16ce 0x1d6a018c00d0f3e 0xdb43e383a306f6 0xf9410c81b50f06) (w 0xcfc393815b0102 0x2ac02e86410e32 0xcb40ba802b16d6 0x1440ec8add065e)) (q (w 0xcc0298121003e 0x345b3801d0f3e 0x19b41118742807f 0x1d7c2a3803f07e6) (w 0x1c64018875d0ea6 0x2b74197805d0c82 0x48400f805103b2 0x1e7c00e803300a6))) (q (q (w 0x90c040403f801a 0x5d4015803f13ca 0x2dac197832d0156 0x2d9c0ad81d915ba) (w 0x14c00e8121003e 0xfe006879f0066 0x10e054832d027d 0xfcc1d5806b0c59)) (q (w 0xac3f680790432 0x75c023871902ea 0x7c3a981bd03a2 0x14c02180310eba) (w 0x2d9c3cf80330242 0x1460ad801d001a 0x1b601583bd00f1 0x1b40ba832f0045)))))) (q (q (q (q (q (w 0x10c028803f0092 0xcc09080530062 0x2d9c00e815b003e 0xc4200fc00d0f3e) (w 0xc619f802384de 0x2d8c005812103a2 0x56c0b98059065e 0x1e7c5b3801d000a)) (q (w 0xc2019c01f001a 0xc60ad801d0086 0x2d0a01fc33f0039 0x26143a140498486) (w 0x1d8c01f846b1062 0x345b3801f08f6 0x2da4298888c807f 0x1462c5881d0eba))) (q (q (w 0x7c02888290ec5 0x2d9c01580490ebe 0x56c3cf803302ea 0x33c5654049801a) (w 0xdac2d0804880a3 0x2ac5b54049803e 0x1e7c5b388490b42 0x203c251886480db)) (q (w 0x2d9c015815b16d6 0x12c07c875a80df 0xdb4393839306f6 0x124028806f0156) (w 0x5d40188313007e 0x10c00f80090066 0x745b3879f0242 0x257a025c00d02b6)))) (q (q (q (w 0x16942c5801b104a 0x6e006875f003e 0x1d8c175850d0b79 0xbc2fb86d90036) (w 0x2ac057836d0096 0x144024806d00de 0x7c0188313007e 0x48402181750012)) (q (w 0x740068b670f3e 0x9a00dc03302b6 0x1e410c824307e6 0x77402387ed0eba) (w 0x10c0ba802b0036 0x2d9c00e815b0242 0x6e019800d0f3e 0xac5b881b11381))) (q (q (w 0x28c021814102ea 0x6c005811d0192 0x2d9c00e800502b6 0x6e019800d0f3e) (w 0xdb40ba8261014d 0x32405189d90056 0x2c3c18b73023a 0xcc00d805300b6)) (q (w 0x340ad8b670f3e 0x4fa002c01d000a 0x88c21f400d8506 0x6fc14c82fe8037) (w 0x253c03185e5150a 0xd3c15e82b90696 0x19a41d9401d8c5e 0x233c1ae401f8bc6))))) (q (q (q (q (w 0xbe0338966804f 0xc601c803b0a41 0x25c2019c253054d 0x68c492403f92de) (w 0x11e11787188087 0x27ea024c4b910f5 0x924136404b8636 0x60455382a700a3)) (q (w 0x1a04151845680c7 0x24da036c6db0bde 0x213c3ad406f8832 0x1f54220844480ef) (w 0x20602c8a4d1556 0x1d4a04ec5e90c39 0x4444c640a18efe 0x61c30d85e100c2))) (q (q (w 0x94c50f82a7058a 0x2a92053c5cf0c86 0x30401940ab85c6 0x17dc328832a8067) (w 0x6e2057c7df0f72 0x2d63af875d0636 0x15aa064c237088d 0x30439340df8b2a)) (q (w 0x3a613f85c881cb 0x28ba077ca6f148d 0x17ac35140f19046 0x2b9410740f38982) (w 0x2d4c39340f58422 0x1d0c39a876301ef 0x3e61a185cf0cb6 0x3542d98b350909)))) (q (q (q (w 0x4540fc8493074e 0x1d4c39a8763080e 0x132c07c80050ea2 0x1f2c3e987b90a9a) (w 0x28427940d58932 0x47606a810b8e32 0x17ac35184bd0b65 0xd6c0fc83ad017e)) (q (w 0x1cd43b184070812 0x132c08e80050ea2 0x1a142f984990fa6 0x1d4c06a87190f36) (w 0x3e607c810a81ab 0xc6c52a890f0549 0x1843a187cd0bc2 0x1c9c060898d141e))) (q (q (w 0x10242e78643022a 0x1a142f984990fa6 0x42e00287510f36 0x47626582010686) (w 0x10a445a89b9077d 0x16d44698249037a 0x130c3a1831b023f 0x47438c84530eba)) (q (w 0x1cd408a84990f72 0x35407c80050ea2 0x7c450040d58ea6 0x47618d879081f3) (w 0x2c406080410ea1 0xa404c80d88243 0x2c7a04cc10101f6 0x45427940d989e6)))))))) (q (q (q (q (q (q (q (w 0x40639a8753163e 0x2d6a092ca6b0bc9 0x181c2ec8061044e 0x1e440ef8317017a) (w 0x1f343b1875f04a6 0x35439a81150e4e 0x1d7a096c7530202 0x2c4549413181aa)) (q (w 0x1c6403583b1041e 0xd3c34d82490686 0x1e5431782b70696 0x29c42bb41378b9e) (w 0x83405f82f50bd6 0x1ac11183b10aa2 0x132c09b83430e32 0x1e54317865b0ea2))) (q (q (w 0x1ca09cc0050b9e 0xeb409c87270182 0x1a44366840903f2 0x1e6c24c87950d0a) (w 0x1d4c05084070b9e 0x4b400287510e6a 0x176a096c7430262 0xc5403a41398636)) (q (w 0x224c36b8a6b062e 0x240403087cd0e4e 0x4c408087350c0e 0xb04521873280eb) (w 0x40403a87590e4a 0x26e442a40758e86 0x5dc0de89cf116a 0x173c317820f041a)))) (q (q (q (w 0x1d7c38c822300d6 0x4c600284c30686 0x2c7a09dc0a90ee9 0x143a8875d08a6) (w 0x35439a8131022a 0x3563a98075025a 0x30439a835b0215 0x173c3ca87510e4e)) (q (w 0x1d406a84cb000a 0x234a03ac7430ea6 0x22942e440d5840a 0xc6c2c58969142a) (w 0x1ac277821f0436 0x1b8c2e7862f0cb6 0x35446a410b8bee 0x1c6408581550636))) (q (q (w 0x1e5439a87630686 0x3562a685150b9e 0x2842096c5e90c45 0x194c21a83910f96) (w 0x42e08584f28263 0x19543da81070261 0x162c08e8b53025e 0x1d8c39387cd0636)) (q (w 0x1d424380d50e6a 0x47652b875e81ab 0xc5c18a822701dd 0x94c56789b716b2) (w 0x474097c7270f9a 0x17dc2e786510c86 0x35439a875f0ec6 0x89c5af40d58996))))) (q (q (q (q (w 0x4765ac86b9044a 0x2fc52e82c912d9 0x233c27985791126 0x1f34449413180d6) (w 0xc6c09887190686 0x35403a83330ea2 0x1c6209fc7630e6a 0x5063af8343028e)) (q (w 0x50439381210239 0x35439a813f0ebe 0x25f4401839e81ab 0x844cc82b1131e) (w 0x1b209fc4c30082 0x5dc58b406d8182 0x35606a874282bb 0x280c1f7816f0c89))) (q (q (w 0x2c1da81911196 0x130c47f813f1252 0x270c3f0413f8686 0x58e26186c30832) (w 0x5be251831b1261 0x13422b846d1101 0x444086849d0802 0x1a142f983b10206)) (q (w 0x93c29d41718f36 0x2cd441883510b56 0x5c40a581370602 0x162c50a85c9079e) (w 0x1b8c2fa816f0636 0x17dc2e786510db2 0x132c2a683430e32 0x1d8c39a875100ea)))) (q (q (q (w 0x236a0b7c0d5000a 0x1e7c25188e9070e 0x40c1fa88e6831b 0x19cc2f983b102e2) (w 0x11442d741718f36 0x12f40c4857709ea 0xd44350861d05ea 0x2e405f81370bd2)) (q (w 0x83c0e281710296 0x1c640358223041a 0x1b3c317818d0686 0x17dc37785cf0ca2) (w 0x132c14b816f0ebe 0x1cd43a880750a2a 0x4de06a80050ec6 0x1c9c3e680c11411))) (q (q (w 0x1cd43a8813702df 0x206209bc0d5000a 0x12b43d28495139a 0x248a0b8c79f0946) (w 0xb6454f81751522 0x63626189ab0052 0xdb44f2837f0fcd 0x223c45d818d02c6)) (q (w 0x1e320c6c0290986 0x1341b78345031e 0x4fc07287e10802 0x275441d800b031a) (w 0x1d440ad807502e2 0x143cf873516ce 0x1d0c09b84c301aa 0x4c04e818881ab)))))) (q (q (q (q (q (w 0x44408687a3033a 0x36403588cf0ffa 0x18bc14b84cb0216 0x15343b18b1f0b9e) (w 0x70c11440138e6a 0x154c40581a30572 0x94c5ac831b120e 0x16042a6873d0e5e)) (q (w 0x4c06a85f70ca2 0x27407b8734813b 0x4e00985f70ca2 0x50204ec1470ebd) (w 0x72c3b740d98026 0x13cc52340f78e5e 0x6742f2861514ba 0x269c18b8315017a))) (q (q (w 0x209c2ec89b70d32 0x17dc328872d161e 0x1cd409786ef0bde 0x1bbc32885ef01ee) (w 0x132c00980d90bee 0x29844f9401381aa 0x3743fe834f02ee 0x13241a1871900d6)) (q (w 0x173c31785f70db2 0x1cd40b7875081b3 0x1d8c3ae80d9000a 0x1d0c06a80130e6a) (w 0x3664ee87188027 0x41c18c87c50329 0x2a07bc5f70ca2 0x1baa085c83b1652)))) (q (q (q (w 0xd0c38c806b0d2e 0x17ea097c713020e 0x20ac27180b102ee 0x1ac0e384ff06f6) (w 0xd0c085871911d2 0x107c460875d025e 0x1cd4009807501aa 0xc6c0988b1e8217)) (q (w 0x1cd43b1810b0ea2 0xf24331410b8282 0x11bc43685cb0972 0x9d413d877708da) (w 0x86c2a982490c1a 0x1ff41a6834f043e 0xd0c38c806b01ba 0x1b8c3a882970996))) (q (q (w 0x142e7862f0bee 0x1d740af84991012 0x354243810b0e6a 0x42e3b180750026) (w 0x1d42098c0bd02ad 0x1f3452141378c4e 0x160a09fc10b0e6a 0x14d42c4851d0972)) (q (w 0x29720b7c1c31272 0x8a42f2895102fe 0xc6c327819d02de 0x17dc37186510a9a) (w 0x92c12484991012 0x17bc51780c10c7a 0x143a887350dde 0x15440c3416f8e4e))))) (q (q (q (q (w 0x179433f86150002 0x295411282271266 0x1e6c34285f70ca2 0x28bc0b7875f0636) (w 0x1bbc31e85ef0496 0x1d7439380c10f9a 0x4fc00287510e6a 0x1d424384cb0216)) (q (w 0x97a000c01301aa 0x43a14013838e 0x1ae401786dc8003 0x1d617d82a6805f) (w 0x5542778a5d12d9 0x4fe44387528217 0x2d720b7c10311a5 0x25a42e585c90596))) (q (q (w 0x162c18d890711aa 0x194437187350ec6 0x5c62a685150bee 0xc6c38c865500fd) (w 0x1d7c40a858b09d2 0x5c439a87630eb6 0x14d428e407f8002 0x10c43de41718386)) (q (w 0x1a449c81a30792 0x20244498a1512d2 0x194436c86e30d4e 0x126418d88d510a6) (w 0x1d6c2c585f70dde 0x1ba43ae87350ec6 0x147203fc00100fe 0x8a20c3c1c303d6)))) (q (q (q (w 0x93c01b418983ca 0xde36e869b010e 0x1a6203fc07f0e85 0x6363e687270182) (w 0x63e41081510119 0x4de05880c1026d 0x184113822516b5 0x222c207419396b2)) (q (w 0x3260648718832b 0x241c46982cb0c41 0x18439a831b11aa 0x19444b4851509e6) (w 0x1d8c05081550bee 0x96a0cbc79b0be6 0x28bc43e8113030a 0x1ccc38f8af910ba))) (q (q (w 0x66603f80010e6e 0xfac24984a50329 0x1a4403083ab13c6 0x1e6c2f98155001e) (w 0x1ce4050800f8dba 0x113c03f81970e66 0x2b0c08a8b6e832b 0x21c0628724832f)) (q (w 0x65c36e869b0f8a 0xc6c48386f701b6 0x1e6c2f9844f032a 0x31608085f70ca2) (w 0x65639e89690331 0x6540cb885d0e4d 0x17cc2f780c50ea2 0x17dc3cd86ef0ca2))))))) (q (q (q (q (q (q (w 0xc9c1aa40c58202 0x127c2ee811b0946 0xe9401d8085017e 0x1944243818f011a) (w 0x63e08185f70dc6 0xfc41e3803b003d 0xeec070401f92f6 0x38638b800b095a)) (q (w 0x38438082cd1125 0x1b0434480cf01a6 0x40c20f89110c4e 0x386046875a819f) (w 0x96440581e502d9 0x2fc00185e90c72 0xb2446a81a301c2 0x121c14b831b1126))) (q (q (w 0x1d8c3a8810d0222 0x418d8107019e 0xe39a80c500fe 0x68c16480870f4d) (w 0x224c36e869b11a6 0xc6c14b876311aa 0xe03f87350006 0x40c4638a3d0c4d)) (q (w 0x3dc3e284c51542 0xc6c4498727012e 0x33c0c68750819f 0x1cd418d88930dee) (w 0x403f80c50006 0x4ac532845c8007 0x107c004889d118e 0xe001874280ff)))) (q (q (q (w 0x2342798b1f01c9 0x26842e640c5890e 0x11bc41740cf8922 0x53c0338061109e) (w 0x143a884931042 0x13423788d681c3 0x1294070848911b2 0x17cc3428409094e)) (q (w 0x1d441ba879b0d22 0x33c09f40e1800a 0xc6c46981bd01c2 0x1a442fb86e30ea6) (w 0xd3c4eb40cf8f36 0x3863c285d70b82 0x1cd400080cf0eb5 0x33e00180a10ec6))) (q (q (w 0x143a8846f0905 0x198c21a80e08257 0x1b1409588df11b6 0x38627485f70db2) (w 0x11bc23683c706c9 0x384427897b1042 0x1e6c33980050ea2 0x121c0af814b029a)) (q (w 0x1012095c7630eb6 0x283c22d806108de 0x4fe1ba8159109e 0xe9428b85290eb9) (w 0x14c409f814f1042 0x162c50a85c9079e 0x1b8c0028751098e 0x1e6c34285f30bee))))) (q (q (q (q (w 0x1eea09fc1bd0eb6 0x116c030808f0bd6 0x1a142f98159141e 0xfe428c837282b3) (w 0x17ac33586790766 0x25ec41083c7007a 0x5640a780bf0172 0x1d441ba80e1027e)) (q (w 0x1e6c339815f000a 0x1a6c3ad86ef0d4e 0x1d8c095831b11a6 0xc06784870e6a) (w 0x1a045ab40018002 0x259c00f867f0cde 0xdd40a5814d021a 0x1d0a001c0050ea2))) (q (q (w 0x14fc0ba40018002 0x28cc4ba887f10be 0x110a01ec6830986 0xb8c2dc40cf8f56) (w 0xad41a240e18b32 0x19c0c9412b8af6 0xaf41138356827f 0x19e03381308297)) (q (w 0x159429e85071369 0x4340bd41318ac6 0x2794098414f8222 0x346068841c82b3) (w 0x5661b4823702b1 0x18453582fd120d 0x173c48086070ca2 0x1d4c05087270bee)))) (q (q (q (w 0x1fd2080c1010e6a 0x23da0c6c56908ee 0x127424f871d076a 0x25642324195831a) (w 0x65e51b883711ee 0x241c10c82b70cb1 0x6662fb86511216 0x26520d0c895093d)) (q (w 0x24fc465836d0832 0xeec4ba800b0322 0x23fc4318b77076a 0x2420d8c4c310c2) (w 0x104c43b40918246 0x6de23b8902836b 0x53e3fe824f029d 0x35c301836f0f7d))) (q (q (w 0x20b41d280b101a6 0x34e20f84a10c4e 0x19440cc81390ebd 0x35e39a80010bee) (w 0x1c64035814f151d 0x1ba401b81710686 0x68c1b688bb0eba 0xc6c46a8907036a)) (q (w 0x17dc32884c7036e 0x173c2fa862f0e6a 0x202408081410eb6 0xde00080d70932) (w 0x42c00f824f151d 0x1ac46784f3017e 0x121c18d83430e32 0x17cc39a85f70ca2)))))) (q (q (q (q (q (w 0x173c2fa862f0ce6 0xdd43cd868511e2 0x35c01b875b0ea2 0x23a41e040378202) (w 0x8644228a9513ca 0x4bc03581c70c4a 0x1d741a187190636 0x9ec58940d78362)) (q (w 0xfdc1fa86650cc6 0x204c38c410b886e 0x20342e4810b0686 0x195c32387cb0be2) (w 0xc6c2ed86510ca6 0x1d7406b875f1242 0x1cd424385a50362 0x864098875c81af))) (q (q (w 0x1944181890b038e 0x17fc2fe89e50f72 0xda4069810302aa 0x1c6418d806b01a2) (w 0x40401b80d70686 0x7a068c7350002 0x2e405f821b0026 0x23446a84f30ce6)) (q (w 0x1d441ba879b0b9e 0x1c64035831b01a2 0x1cd414b84870686 0x40401b80d70eb6) (w 0x202a009c1410002 0x259c0aa401f838e 0x1e6c2f980670326 0x2e6281836c806f)))) (q (q (q (w 0xbb2068c6e70015 0x13f411b891310ce 0x17cc305835c81a7 0xd7206bc7350f36) (w 0x3643ae410b89e6 0x23a43c18873067a 0x100438984651056 0x1d4412985df1626)) (q (w 0x36639a80b10182 0x1b744b1810d014d 0x1b3c2fa806701b2 0x1bbc2e789a50be6) (w 0x1d8c39a82530f36 0x29e06b84cb0676 0x119423384131315 0x189c081810a81b3))) (q (q (w 0x3043a880a701ae 0x1192053c0270162 0xba423d860511ca 0x1d4439a870104a6) (w 0x1b3c05880c10166 0x4be01380a70dde 0x2cc3a889830969 0x29c06b80b10182)) (q (w 0x24844f440a7825e 0x29c35c40d78e6a 0x1c9c19e871900d6 0xe1c1b640a78676) (w 0x4c62cb8878825f 0x4e627f87dd0159 0x25d20a0c78301b1 0x11ec482414f927a))))) (q (q (q (q (w 0x18bc146820c8327 0x10441b041b98b9e 0x15ca0e1c2190406 0x1e8c0dc84bd04fe) (w 0x5e44b386a30386 0x17d415b803302fe 0x4342f786cf0c5e 0x1bbc2e7863d029a)) (q (w 0x56c2658253144e 0x1d4419d87270182 0xd7439a80a7000a 0x1a8c25f80d68373) (w 0x5343fe817f12ce 0x20242e7862f0eba 0x1d440608a270fbe 0x1c640dc84cb000a))) (q (q (w 0x35e19d80a70e4e 0x5dc15382fb0421 0x6841da836d1196 0x17bc0608103029a) (w 0x1d442e7862f0dde 0x258407f41c3800a 0xa9412482b7013e 0x232c0168177054e)) (q (w 0xeec1da884b06da 0x70c1d8402d8986 0x17cc26187190182 0x1c9c00287510f36) (w 0x6e406b80a702c6 0x2841d840d78676 0x3040e1c79b0be6 0x143a8833b0e4e)))) (q (q (q (w 0xcf406b8719014e 0x8ac25f818681af 0x29744b386310d46 0x3743fe819d02fe) (w 0x173c317875d029a 0x17cc1d887df1012 0x30426583470f36 0x143a8833b0e4e)) (q (w 0x35c2a681b9014e 0x130c09c41878e32 0x58c45d836c8273 0x61c09c81c30986) (w 0xcec39380c10e32 0x6e405380050ea2 0x29e39a833d01ae 0x1c6206bc25313b9))) (q (q (w 0x8743fb41878356 0x61c59941ab8442 0x10cc2064187867a 0xd820dcc5770ae6) (w 0x5ac3e382191592 0x54437f81bd056e 0x1fc41538a77134e 0x1c6419d81150f0e)) (q (w 0x173c31786ef0bde 0x5ae12980a7098e 0x6ae17d81ab0f2d 0x70e0818137119d) (w 0x134457384e70325 0xa8453d84c10576 0xbec0df82210d46 0x1bfc31587c712ce))))))))) (q (q (q (q (q (q (q (q (w 0x17bc0a880bd0e9e 0x1fc43c386ef0d4e 0x64e08a833b014e 0x1ae415380650355) (w 0x1e1c3ab87f10326 0x17bc19d81150222 0x29c2e7862f0dde 0x1e0c48b845e8327)) (q (w 0x6f43e3852d0432 0x5ac53b81510e26 0x18bc0c38103020e 0x131c3ad813d0b9e) (w 0x1c0405889a7056e 0x1d4412982e70166 0xcec38c89af0066 0x13cc05386ef0bde))) (q (q (w 0x64a083c33d0e32 0x41c27985150386 0x1c9c19e8719030e 0x1d431541078676) (w 0x1d44060814d0302 0x1c645138075800a 0x1d6c37785ef067a 0x143a880c1014e)) (q (w 0x41e19d81070e4e 0x1d7419e80d70e31 0x3a206bc33b0e4e 0x68c29385e50a62) (w 0x6f417c81bf134e 0x22cc37185ef0f8e 0x17dc377806b14d6 0xcf438c82e7135e)))) (q (q (q (w 0x29c263875b0222 0x35c19d872704a6 0x91459e845e81af 0x269c38982b702ce) (w 0x14242f783130642 0x1c644d786ef0d36 0x41c12980d7067a 0x35e053833b0e4e)) (q (w 0x35c0508137004d 0x42c19d87270206 0x1d440608a26804f 0xcec06bc727000a) (w 0x1c64411807481d3 0x1d6c19d8727067a 0x1c62053c0a7004e 0x9c053833d01d2))) (q (q (w 0x95412687fa804f 0x1ae41538065014f 0xa92074c6ef0bde 0x60403282a7155e) (w 0x17a45c64035806a 0x18ac3e3803903ca 0x41e05b80bd02a2 0x55a013c0270e69)) (q (w 0x1e543218153006a 0x2b6408b88b8806b 0x185c232410b8b8a 0x12f42bb41178842) (w 0x5461198718827b 0x1c620a9c2010689 0x8040384157842a 0x59e109871880e3))))) (q (q (q (q (w 0x23e20b5c20111d5 0x80448641878402 0x6ae10089288327 0x6ca0d7c201035d) (w 0x80432241b38402 0x71610083fc8387 0x5a0e8c2011099 0x8040d440178402)) (q (w 0x75e57487188353 0x1c620ecc20103c1 0x80415641df93ce 0x2b610080ac83c3) (w 0x4e2095c2010255 0x34c38c41398402 0x5660ac871881a7 0x20f5c0050ea1))) (q (q (w 0x30c5184001804e 0xbd40c082a70176 0x21740088a7a83db 0x261a008c4f10066) (w 0x1004269899b09ce 0x2c4233846506de 0x1a9c2e78643054e 0x9c3a141ef8dde)) (q (w 0x1cd428a80af03e3 0x7de013876083eb 0x11ec0f741f983ea 0x1d4c08a85c483df) (w 0x128c56e41fb83d6 0x2b2429881fd0baa 0x23840de81030a4e 0x94c3a1831b1016)))) (q (q (q (w 0x7e426380270e6a 0x1a8c205813c83fb 0x17b42f285dd027b 0x30c3ce85dc8403) (w 0x80e54282a70176 0x19c01780f309a9 0x1f14088811d0ece 0xa6437786a70f2a)) (q (w 0xae44b582510536 0x23540d185cf0bea 0xc6c2fb8651120e 0x7f400085a50a2a) (w 0x9c3b0873503e2 0x19e41f8018805f 0x128c3318873025d 0x165c2e485cb0a6e))) (q (q (w 0xa079c4870b12 0x92434d82a7030a 0x100421780f30b0a 0x1d7c06086fd009a) (w 0x145424387430636 0x173c32185f70dc6 0x1d6c1ba879f0266 0x13ac238400383d6)) (q (w 0x1842f584cf0d1a 0x263450780510806 0x16d420486fd009a 0x1d0c3af80c10142) (w 0x36c1ba80030ea6 0x9c3ad873516ce 0xbc0f581fd0b4a 0x1a142e785f50f2a)))))) (q (q (q (q (q (w 0x1bbc353879b0d22 0xaf40f640038002 0xa3c36b879704fa 0xbe2e786430c5e) (w 0x23f409888f30b7d 0x240c0da836c80a3 0x534410406191ee 0x23840de852f074a)) (q (w 0x94c3a1831b1016 0x7d40f5875b0e6a 0x1cd2079c4c7004e 0x63c062412f83f6) (w 0x31639b81590ea2 0x1fe03f80e301a1 0x25ac3a8829b0119 0x1c0415e82b900fe))) (q (q (w 0x2d64025831b120e 0x121c0f880c50eb6 0x194400180f30a2a 0x42e785f50bee) (w 0x1fe08081f08097 0x165c5a7404b8096 0x11ac03389ef05b6 0x1bbc35382970dfa)) (q (w 0x1e7c3ad8b6706ea 0x9c079804b03d6 0x54a001c0010006 0xc14b804b804e) (w 0xc540ce80ee8007 0x224c36b89a7062e 0x23612985cf0c86 0x190c2fa89c50c9d)))) (q (q (q (w 0xa9a062c31b0cb6 0x802068c0c302fe 0x3142e740ef837e 0x25f40d6816a81e7) (w 0x3520a6c4c30742 0x231206ac003004e 0x2d044de41598a0a 0x7d40ad800516ce)) (q (w 0x55c0b384df073a 0x28142a581c30a4a 0x2a0abc003004e 0x23dc0ca81171006) (w 0x13743578025031a 0x3540ab84fd1362 0x75c00540258006 0x22544bb8803030e))) (q (q (w 0x22ec1da88f50342 0x1282012c003004a 0x215c2bb81030802 0x148c37786cf04a6) (w 0x16ea08bc4b9037a 0x23f42c4894b157e 0x7d41298b670ae6 0x9425c80270e6a)) (q (w 0x35437786cf0006 0x54e14b802702a6 0x9429581170e69 0x1cd208bc153076a) (w 0x1bbc367857704a6 0x12e408b891d0802 0x2aca012c153004a 0x940fd411791fa))))) (q (q (q (q (w 0x1d020a9c1f50e6a 0x1e74077410b8216 0xd2c15c82bd05fe 0x1b3c068810b01e6) (w 0x173c37786430bea 0x7da068c25303d6 0x3be0128153025e 0x23f455d894b157d)) (q (w 0x42e38e846481e7 0x9c3a181990e69 0x3bc06a8003025f 0x132c28a80d081df) (w 0x940a980ef0e6a 0x7e2012c003004e 0x9400180d51192 0x21f40cf8aa881a3))) (q (q (w 0x14540e686190066 0x4f2077c25303d6 0xae415e801d0bda 0x17d436780ef0aa2) (w 0x1a6c01c86510c86 0x202c2fb85cf0dde 0x1cd4129875f0636 0x78c265851503e2)) (q (w 0xc06881eb004a 0x9400180d51192 0x1ae409f875e803b 0xc00e87350242) (w 0x5ba012c0270e86 0xb445a81a1037a 0x140ad84c302c6 0x190c14b8003003a)))) (q (q (q (w 0x47a016c0250b9e 0x17d401687530142 0x4840f8831b0b9e 0x14261802716ce) (w 0x9439a8003003a 0xdb41c980ce804b 0x1e04519859712ea 0x9427e86830032)) (q (w 0xc06a801d0986 0x10c455c4003852e 0x175401b85770752 0x24843af86e913d6) (w 0x121c3ef880901ee 0xc37786cf04a6 0x2bc01387350e86 0x7601387350e86))) (q (q (w 0x1fa012c5b50ea5 0x444039401d803a 0x21f40cf82670232 0x173c32180c10066) (w 0x163c016c25303d6 0x1f7c404858b02e2 0x12ec2bb840b0ae6 0x7ac12986ef0d9e)) (q (w 0x1d6c39a8b6701b6 0xc013801d0eba 0xce1ea8766803b 0x155c570854f13d1) (w 0x1d143a487471036 0xd244d34037852e 0x94c2a9818115c2 0x9c01b873080e7))))))) (q (q (q (q (q (q (w 0x1bbc35385cf0c5e 0x7400187df1012 0x210c1f480f4806f 0x1ce439d81810c9a) (w 0x173c317873714ea 0x1f7c40486ef0d4e 0x1fe01b801d0006 0x740018a730ed5)) (q (w 0x7a050c07f006e 0x80c0f540d184a6 0x284062831b0302 0x1fc12980d10eca) (w 0x190c2fa801d006e 0x7600185cf0c5e 0x474112879d0249 0x17d43af856b0636))) (q (q (w 0xae416082530b9e 0x132c04680af057a 0x7600e873503e2 0x1d743af881d0395) (w 0xde39a831b0006 0x163c2b5834f10f9 0x173c32181eb0ba6 0x16943af82530636)) (q (w 0xc3ae81f1006e 0x1d1a00ec01d0e6a 0x9c39887490126 0x11f201bc003003a) (w 0x1d7203fc533064a 0xc01b801f803e 0x7639a8253003a 0xae419286c508f9)))) (q (q (q (w 0x88c47d8ab10bee 0x7405a4037959e 0x42d280030e6a 0x92c43e408d83e2) (w 0x1d7c49080df0572 0x7ac3ae85cf0c86 0x7439a80010b4a 0x7604681f10006)) (q (w 0x2360e0821b0f2d 0xbc2ee83490f39 0x7bc3a880c30176 0x1cc1538705150a) (w 0x17d4321862f0302 0xafc15b82530b9e 0x1bec23d8464805f 0x21f405880b30ea2))) (q (q (w 0x1032039c253143e 0x259433086dd021a 0x464008816d0166 0x15dc2008073034e) (w 0x206c2c6858f02e2 0x1e543a3874b0e8a 0x202435385cf0c86 0x1b3c12985a50fbe)) (q (w 0x62440540118dde 0x290c15c82bd11aa 0x1cd4129854d0022 0x4001801d004e) (w 0x1b5c1918a448023 0x1a9c2fb865106a6 0xaf454d40738dde 0x23403982b90127))))) (q (q (q (q (w 0x1cc453a87370302 0x742a680270e72 0x1bbc35385cf0c5e 0x170c4f440a18006) (w 0x1d1c3a5881b0aa6 0x2be12987df1012 0x3443b2802f0189 0x169400880a1015e)) (q (w 0xc01385cf0002 0x163c205802c8023 0x5c42b985770b16 0x1d6c5b384bb01b6) (w 0x443ae81eb004e 0x1f7c40486ef0d9e 0x4639a82530006 0xa94191821f14c5))) (q (q (w 0x19441a986d70542 0xb62e786430bee 0x141c24f8af106d9 0x11ac43785bf0946) (w 0x1b0c09b875100ee 0x131414b8101012e 0x864008801d0dc6 0x1f1408182b711aa)) (q (w 0x17dc32889070636 0x7c400087350006 0x244212800a805f 0x77c5a08549123a) (w 0x1bc4f280c9149a 0x21045b3879f02b6 0x1f402d854880ef 0x20842b1805d149e)))) (q (q (q (w 0x1d4c34e83ab07e6 0x1e7c3ad884100ee 0x1d740f5815b098a 0xc008801d004e) (w 0x1c42008c001005e 0x190c3ad831b00ea 0x7c439a80110b9e 0x4601780030eba)) (q (w 0x72017c7e304c9 0x1d60008011025e 0x132403a80050d5d 0x7400080110006) (w 0x1b5c10c82ec80eb 0x4400e8297004e 0x1de00181f10002 0x1204023815102e9))) (q (q (w 0x238c2cb85990d2a 0xafc55d8a5f0df2 0x13f40018077056e 0x7c400e80110002) (w 0x241c0f8404780ea 0x1de02385f70ca2 0x165c1b68b3f146d 0xadc55d8a5f11c6)) (q (w 0x4001804700ee 0x1d40f88011003a 0xc00280d28007 0x4414b802700ea) (w 0xa5c0258001003a 0x4613e807e8007 0x2c7c00ec0030e4d 0x7400981f0808f)))))) (q (q (q (q (q (w 0x74440b4013804e 0xeec250401d802e 0x2cdc02687530802 0x7ac3cd868506ea) (w 0x9c4142800c8097 0x7402580b1056a 0x1e7c0ad8803100a 0x1c9c5b382dd0eb6)) (q (w 0x9c00584c70006 0xe94091842a801b 0x71c50388c30ea6 0x2c029800d0eba) (w 0x1aec39a879f000a 0x36013875b0de2 0xb4c13888510569 0x56c00680cb0052))) (q (q (w 0x9c5b382dd0f3e 0x400180130e4e 0x143c12e8992801b 0x3f400b802b056a) (w 0x3406380a31636 0x9c5b382dd0f3e 0x400180130e4e 0x88c02a400d808e)) (q (w 0x40c2bf8024802f 0x1f7c3dc82490d36 0x1bc43388a2d074a 0x12404f401d8636) (w 0x13423584010b7e 0xdd415a80b1109e 0x7aa012c6f10d52 0x94124801f003a)))) (q (q (q (w 0x340f8801702ee 0xb7437887c1008e 0x9c5b387350eb6 0xc009872703d6) (w 0x12e44a1400d8002 0x4ea00bc9bd056a 0x267c0d98175008a 0x6f45b48a170a82)) (q (w 0x5c0bb818b162e 0xee40488753080e 0x140ad8ad706da 0x1bc43e0804705ba) (w 0x2a5c0f586ef0d9e 0x1d7c00680030e4e 0x1e7c0298b670002 0x24b200ec0270026))) (q (q (w 0x1a2c1ad87530776 0x88c27385550a62 0xacc0f889bd09c6 0x1e7c005801d0162) (w 0x1cd42fb86c5008e 0x2a5c1c1879b0be6 0x1d7c00680030e4e 0x140138b670002)) (q (w 0x39c3a9401d8026 0xad400b809b080e 0x7ac16e879f000a 0x2d9c0018727018e) (w 0x5cc4564017804e 0x285c26c81b30b72 0x5dc58b81bd1372 0x3ec1b6805b002e))))) (q (q (q (q (w 0x31c051807115ae 0x1e7c0ad801d0012 0x1bc43e0804705ba 0x1c9c54b86ef0d9e) (w 0x43af800d0006 0x26009802716ce 0xa415a82d304e1 0x56c00381910196)) (q (w 0x1392003c0030e4e 0x1d7426481c702ba 0x2a5c00383830012 0x3400286f10f82) (w 0xb743af87350f3e 0x4c393802716ce 0x1e02380010006 0x5d42b781d501f1))) (q (q (w 0x1a0c4dc886103e6 0x1c9c0ad81b10986 0x139c59540098006 0x1b1458b817709c6) (w 0x71c35f86b50c5e 0x5e01387350eba 0x1d4c47f80910015 0x5c52488070972)) (q (w 0xc39380050706 0x9c3ae87350f3e 0x17d4182401d8026 0x247c2aa81030d96) (w 0x205c03c83d70432 0x56c43489ab09ce 0x1e7c02d8735000a 0x32c15a82490052)))) (q (q (q (w 0x6440138b6705ba 0x5a00fc0030e4e 0x4ac4f485b909ae 0x2d9c16e87350972) (w 0x1d7429980030e4e 0x5e00980270ebe 0x21a400f85b11069 0x32c01480ff002e)) (q (w 0x71c299801d0322 0xdb402d80090eba 0x11c0038a970262 0x2d9c3cf873505ba) (w 0xc393800502b6 0x4c000875f001a 0x15842674007804e 0x37425d89e90432))) (q (q (w 0x2639a80070eba 0x6ac47e89030e19 0x3600380011176 0x2fc21a838d03b5) (w 0x101c59b86f31066 0x240068753022a 0x25ec1d288f107e6 0x5843ad8a2d06ea)) (q (w 0x16945b3879f0e6a 0x1a443428673098e 0x1aa424c88091482 0x1ac00081eb0de2) (w 0x2602380270026 0x1dcc054805b0291 0x2aec4c9856911fa 0x2d9c3cf82dd152e)))))))) (q (q (q (w 0x4c393815b004e 0x1c00484fd0006 0x23b44dd40098002 0x1c2006c3fb16fe) (w 0x2d0c03e870d0052 0x3741d582190ea6 0x28b41d2800d0eba 0x19c43548b1f00d6)) (q (w 0x7ac3ad83750de2 0x1441fd805b06ce 0x56c3cf8b6705ba 0x240018727004e) (w 0x360008013000e 0xb5404082d902e9 0x243cf8b67001a 0x4009815b0e4e))) (w 0x60038003004e 0x385e6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,186),(1,59),(2,1761313),(7,4206339583999457099802),(8,7464223873909345674026512506363952),(12,9187577556224219463794),(13,508942495175147534),(16,1058472920454586482),(17,465521978768795551508016021619),(22,2312355644552888195237923017506848),(23,33853797224871844670578728),(24,58830448975883),(25,8855491124144945102947),(26,1072090532207288853196399968278),(27,34156139360236095259664416),(30,9187564045425673191538),(31,27505460707176517778759686),(32,1058472920454709362),(33,1360118426701742121),(38,47834259308566),(39,74962256289190363632361504),(40,9187564028380088311922),(43,968390482211733654),(48,75264524637602519377870963),(49,886458763679773548573985464342),(51,7261719206000008070234621592002630),(52,113652235457531251960594505),(54,127243907144467899847548983),(55,1121520566727778418),(57,19940691821694616254342440043199905824),(61,1950094376000938016),(64,75264524642080826546430066),(70,91277847448042775972798509),(73,487304290122605574295806784790333489512486),(74,8670960626972531286130),(76,534854782287988422920432197780),(78,131945757794336),(79,124258908258418),(83,284758549830683712087677796358),(85,75263602079690012673384598),(86,71032952232041246001872943),(92,1121524415823773900),(103,9187564043225643221106),(107,100058712514586),(108,8523382169133892862102),(112,1121523862712033394),(113,1035946122064060530),(114,12214525975),(116,2332742040212813377453618920423446),(117,9187564034427402395801),(120,47832514355238),(121,9187564043224837619865),(131,32040334510305875408936983),(132,35737349513248),(133,75264524642104469737357427),(139,1121530461325533337),(141,27202970889757340920266758),(146,2029376059480614297610),(147,986399381619105906),(148,1058466323049701515),(150,164378196393990),(152,1121513417552896114),(155,986372988440338455),(156,72846451641938078321229871),(160,8523382168583398432918),(163,62126769430560),(165,11806425149669825126432),(166,614090803705735640322612805679),(167,9150643533480527052914),(172,1121523315976618153),(180,93700901469985510829514802),(182,222104838832168),(189,31131758528153741401669642),(190,13208413748962376736809),(201,9187564043226314375215),(203,616566985868115293249096302707),(212,75264524655623515695136815),(215,8523413684433464639535),(219,1121528812796452979),(220,916177787546131378791088799762),(221,100948663637102303664816142),(226,105556270645270),(236,1053936331586117679),(240,616566986015761324875837227055),(243,15975173128199684227086),(244,10994750418568285085706),(245,704545),(255,1085496715363328157),(261,11142342363015744405542),(280,166029477404714),(285,2398324453952643661847),(305,1121520564580032626),(308,1017931725836279922),(325,1918673077040220094479),(329,47832447057934),(363,8855473083357954695210),(365,9187564034976151478425),(371,8486321959278500765718),(374,616566985978867821882864173170),(409,8892389116448727556210),(431,517972787999858726),(433,58829979705429),(440,63229099991127),(452,47832447180832),(472,157233317101590),(486,1630361895557537869),(516,12766687287315840819219),(527,120410953375858),(532,8338910223695174844530),(540,74962256307210263055564860),(548,13208413754460270542886),(553,7084031659498214383642),(554,12618608874393092939858),(583,98410049232918),(588,3408064),(601,13355960685452451438683),(602,986407080079573106),(609,129208120270962),(611,15436898419),(612,15705333875),(618,1010267275345448851108805279782),(632,1288077325875019790),(633,3154378778),(636,36271648864101102147436584),(637,15053083657681976754216),(645,1121531011081502901),(673,1058466323184050376),(682,1657386792527921200),(683,7261682063566002567025611843829807),(684,9150643533478043730034),(702,9187537010630480781426),(715,136905641074802),(717,9150643533480057020530),(725,1693419988130267192),(726,1693419988130136120),(739,14020070494803673833564),(740,208914994790460),(743,432),(748,544971292731113504),(755,34456525915544702910005266),(756,222652312666118),(757,224851335921670),(759,3449143),(761,3514655),(763,413),(764,1000275199001013012507903836174),(775,4132358931477682290728),(777,3187043),(780,3186987),(783,1121528814205796521),(787,986406526230118514),(789,463901001343385614),(791,3547439),(793,11437499269896189689875),(795,3186995),(798,30790016974870),(801,3547447),(806,13208332681418425950255),(813,3547457),(814,9150602992287317287026),(815,28110587807869520008265734),(816,3318099),(824,3481935),(825,3514703),(827,157240564908046),(829,3187027),(830,3318105),(832,3449175),(834,3514711),(839,8855495625552462184620),(840,3514715),(841,842271545871089778),(850,2941249),(851,3449191),(852,3481959),(855,9187564043226314358899),(857,8338914727844826472562),(859,8855473083357954695207),(860,2147663886),(861,3481963),(865,1017933926604423282),(870,3416435),(871,3449203),(874,75264635128894884081246356),(875,35737886392352),(882,8486367065094702358570),(887,420),(888,424),(890,124259109585010),(909,3210102802481504583694),(913,26391433527334),(927,1035945574924869696),(958,30239724142617),(961,119311441690777),(965,517972787932479526),(970,3547423),(971,11142297321521979711530),(972,11806425149669892284448),(973,428),(975,12886179873),(976,292764215570333721),(980,11437526296992653131814),(981,1121528812863619241),(992,3481903),(993,183623811121199),(995,463901001410535438),(996,1504261105521393678),(998,136352328237113),(1001,3416411),(1002,9187564043225643262066),(1003,9150643533478379274354),(1004,1771099121151471960078),(1021,32340684347767820887670790),(1023,1116976274834137143),(1028,3416427),(1032,9187537021627811831922),(1033,13577312603837364183087),(1037,8634112159971199967296),(1039,131957100593194),(1040,56630687907854),(1046,120410617782426),(1048,66528171720760),(1052,9187564043225575891120),(1054,1441187618644819997),(1063,56630755123222),(1075,8671014676764995158130),(1077,1121530463808970968),(1088,3210111812980367835146),(1089,986407080079450226),(1097,35738154893344),(1098,1080993118353596618),(1099,27506272508045244336586758),(1101,1666466567536140370),(1107,1085494518957662409),(1117,1085496717980950733),(1127,3154378774),(1140,121510733349021),(1143,132506923630797),(1144,1540294300318351379),(1149,508942495779250208),(1150,136903761952921),(1153,1121528812863561843),(1162,111834161457776018038775858),(1165,69823546729544850863652978),(1167,986403230916870298),(1168,16108044397),(1175,1666395090622799925),(1184,17531416866987303042629638),(1189,1121523315305160857),(1190,12618090910408166268950),(1196,134704335847539),(1204,1441218405574549536),(1206,1747432393037717551),(1207,222657211752454),(1208,1819489987075645487),(1214,1058473471284396146),(1216,1288079523354746894),(1222,1745010702),(1228,1017933926738837618),(1229,63779392602162),(1239,126456051392551),(1243,11806461178467179749408),(1244,129207784546474),(1245,9187537018878160076914),(1252,127004733890631),(1256,8634112154473641828406),(1266,16174973137),(1271,1121515066619011186),(1273,1693419988063158328),(1276,65288783476248604570755208),(1279,517976086736068650),(1282,1080993118353195178),(1285,1116992770998689846),(1288,940871004106088858559850184732),(1290,66528171753532),(1292,517963990832963606),(1300,14630608971),(1301,183623408468015),(1303,1396163716999208998),(1304,6125438744705404038538038238920710),(1310,118207768879242),(1312,3506368),(1318,136905372631213),(1322,35738154893360),(1330,1085496717511073962),(1333,213858702778378),(1345,222654258888719),(1366,1058458625931436205),(1368,508942496047685664),(1370,132503232192684),(1374,1531950),(1380,1080993118353334442),(1403,1058470170803527819),(1407,14905478146905801613352),(1415,9150666030035837517881),(1425,9150638968851158327395),(1429,13577884630816545112111),(1443,34456636623030742931537938),(1446,8670960626971792859293),(1459,12886147105),(1462,1085496717980688557),(1466,8117490733720645378202),(1470,12691900403601294032920),(1480,886401642377635721902182293551),(1481,1035913683047817277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568800 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2003cabd0001 0x774000400983a6 0x4e3498000801b 0x73a00bc3110001) (w 0xc12b401d8006 0x9619f8000803f 0x2013c30b0001 0xc3c000402b861a)) (q (w 0x11e19c8000808b 0x2024c3090001 0x49c000404b865e 0x156131800080a7) (w 0x202dc1290001 0xc08d4071955a 0x1de0ff800080eb 0x179a03ecaf70001))) (q (q (w 0x2db4000407f8006 0x25e13480008123 0x7a204dc0031281 0x2d3400040a18006) (w 0x60118000815f 0x2d1a011c003020d 0xc01a40b58006 0xe001802c806b)) (q (w 0x21c04489d10aed 0x1974005402d816e 0x15c2043c41f0d66 0x1da2044c9d11416) (w 0x5a439340bb9646 0x30e1b88752817f 0x28ba062c04f0e91 0x8c2063c6b7161e)))) (q (q (q (w 0x1f0416b80c98446 0x11c00386e50de2 0x8c0aa40cb837a 0x1ac3a287210047) (w 0x17cc28a804f038a 0x1ae2068c0071482 0x34e03580238046 0x1d343908b910e8d)) (q (w 0x1bc435480d10e8a 0x11c003804f000e 0x13e0038047018a 0x1d340c0873f0891) (w 0x31c37886a90e8a 0x1f1a062c6ef0bde 0x5a068c22300d6 0x295431e83130492))) (q (q (w 0x30406887690582 0x314111872703d6 0x140f58727018e 0x32c37785ef009e) (w 0x28c2027c047000e 0x6f410480010106 0x14540698744818b 0x322063ca410be6)) (q (w 0x314064c6f10f82 0xc4c15c801b00ca 0x88c55888fb0296 0x1f042fb8651018e) (w 0x51c390401b8de2 0x6e200dc01b018b 0x17ac259824d0cfe 0xb405e80c10ff6))))) (q (q (q (q (w 0x27fc27681c901d2 0x1d1c2ab881b0302 0x32e37886a90e8a 0x2008c0110ec9) (w 0x1e5c51881bd0106 0xae403280110302 0x23ec0a581e70626 0x173c06582231562)) (q (w 0x1f042fb86c50ca2 0x1b3440480c50de2 0x6e2d2801b0932 0x34612682b90541) (w 0x1ca069c51501a5 0xcc3b5808d0126 0x17bc06880d30067 0x1bbc2f987c10d52))) (q (q (w 0x1adc3a48a410de2 0x1c00d872d0ece 0x6e02785a5008e 0x1c8c0218a8315fd) (w 0x60437887c10c56 0x6f456480168087 0x9541268043009f 0x60451782a70492)) (q (w 0x1bbc2f784c70e8a 0x26bc00340438182 0x82c124804e80e7 0x3040218073054e) (w 0x1f0439381eb098e 0x1c37785ef0de2 0xde405340438ebe 0x27fc3c584ed054e)))) (q (q (q (w 0x1d143a385570302 0x1943fd875c809f 0xa9c10782bd04aa 0x1cc51780d10416) (w 0x1c060804f0446 0x1aa43e0872703d6 0x13e37785ef0de2 0x11c00d875f0086)) (q (w 0x19617580ea8037 0x8a039c7030ea2 0x1ac011c79b0be6 0x29e28a80070127) (w 0x16ac068c391005d 0xb044db819b1062 0x1da43a281750b16 0x17dc32886d9014e))) (q (q (w 0x131c00d80910a9a 0x3442d640d3808e 0x194436c89b70b56 0xec51540d18582) (w 0x7206ac17b099a 0x35406ec2110072 0x186431b801f0ae6 0x79c042821b12da)) (q (w 0x1c8428a86b902aa 0x1e6c33985f30b9e 0x1bbc36786f10f82 0x19444b4801f80d6) (w 0x1c843978a0b0bee 0x1c02380d30e52 0x93415d82a081a7 0x17a40be816c81ab)))))) (q (q (q (q (q (w 0x2f40e481c10976 0x1ae43158023005a 0x35436786f10d52 0x1ac37785ef0302) (w 0x1352073c00701bf 0x2f40d281c90bd6 0x1ae43e3862b005a 0x60426886ef0d9e)) (q (w 0x1ac074c6f10d52 0x153407380bb0eda 0x25bc20640bb800e 0x13dc35686b10cf6) (w 0x16ac4cd842f0722 0x5e414e829f1062 0x2f42c585f70db2 0xb140d285aa81cf))) (q (q (w 0x35410782110ff6 0xb405e80d581ce 0x17cc35c84f102aa 0x1f042fb86d90f36) (w 0x1bbc36785ef0de2 0x1da4035858b0eca 0x2ee2a680070176 0x28542e483cf0cbd)) (q (w 0x23e047809b04f2 0x23c0c180150f15 0x17cc35c81550062 0x1b3c2b986e30f36) (w 0x1bc435480690dde 0x1ac034c5f70db2 0x27443978a0b0e56 0x1b3c05d87290112)))) (q (q (q (w 0x6c00380d30dde 0x26e28a8092811f 0x1ae427880b300e5 0x1ac039c79b0be6) (w 0x24400380a702ea 0x29e263801b011e 0x1ac01184bb01d1 0x1c069c5a50a9a)) (q (w 0x514474875481d3 0x25c40b2805912de 0x1b5c18983231726 0xadc17485571126) (w 0x25642db85bb09ce 0x1c0c0db847b08ca 0x2c405e80b30ea2 0x1ae4278815502ea))) (q (q (w 0x1aa43cd85f300e6 0x1ac07480070de2 0x6c04780a7000e 0x6942f584fa80b3) (w 0xd7c10780150716 0x16439340158f16 0x68c0f2860e80b3 0x15343e3862b069e)) (q (w 0xa9c126807380d6 0x1c9c0608181054a 0x1c37785ef03d6 0x6e02c801b0eb6) (w 0x31a02cc1731409 0x26c3b3408f8192 0x131c02c81bd011e 0x16602380070036))))) (q (q (q (q (w 0x23e39680470189 0x32a02cc00700b2 0x1bbc36786bb028e 0x37c3b740a78de2) (w 0xcc3a440c7814e 0x60406385a5014e 0x1bc435487c104ea 0x1e6416080108067)) (q (w 0x1d9c3a282231562 0x1b1432880470066 0x1c02c808f0bee 0x1f0410640118036) (w 0x240c28540338de2 0x1d14084800680b3 0x25bc0dc408f808e 0x13c40aa80b7053e))) (q (q (w 0x19840bf82070d72 0x1bbc367879b0be6 0x2a0c5358632814f 0x17bc053821100be) (w 0x12f437886ef0f82 0x23c4b8896d0c26 0x145400d8275000e 0x45a02fc0470e8a)) (q (w 0x1ae202cc8fd00b2 0x1c0c05987a1040a 0x17c0de89b900b2 0x4400d84c7000e) (w 0x7202cc0470e8a 0x1da200ec039025a 0x11c3a280590bb2 0x87c2fb80d080bf)))) (q (q (q (w 0x1534003858b00be 0x1da402387450022 0x2dc319405980b2 0x1c04d805880bf) (w 0x11c03d872080b3 0x1d4203dc0070b9e 0x1c9445d80611042 0x60c0bd896f0076)) (q (w 0x37439484c7000e 0x145435c8155010a 0x1bc43e0879b0be6 0x86c30c806b000e) (w 0x11c390897112da 0x4400d827500f6 0x7a01dc00700b2 0x282c0038275008e))) (q (q (w 0x164394801b0076 0x7240bc8124803f 0xcc10786b90382 0x1c03586f10f82) (w 0x594055403b84ea 0x1c0c082847b0e2a 0x2c40598a6b0ea2 0x17cc35c84f102aa)) (q (w 0x17c54140598f36 0x25c44b68059040e 0x2ec01d80470e8a 0x17bc008801b04ea) (w 0x7c3b280070dde 0x4406980ba8077 0xee003803b003e 0x7240e0802d02f5))))))) (q (q (q (q (q (q (w 0x1f04019820f0d72 0x16637786cf0de2 0x54390821b02f5 0x153413a85a5008e) (w 0x2245058068802b 0xb401880150e5e 0x1ac35c815500b2 0x1f043cd85f304ea)) (q (w 0x1ca437786cf0de2 0x7c01d872b13a2 0x4600d80070022 0x1bbc2f78073145d) (w 0x9d4003875b0302 0x6c008872703d6 0x440238042802b 0x11c027401b802a))) (q (q (w 0x543af801b0022 0x562c580d08023 0x6e08184f3000d 0x18c22d401f8022) (w 0xee062872c805b 0x1d42021c23b041d 0x11c3a1404f8526 0x10c111875e80b3)) (q (w 0x1c2e786b90c5e 0x25c425e892e80bf 0x162030c96f0d42 0x543b7405f80be) (w 0x17dc0848223043e 0x1d4423d810a80c7 0x1ae437d80b10182 0x20e40cb40698efa)))) (q (q (q (w 0x18bc05880430432 0x13c00385cf0d72 0x1a6003804700d2 0x83c10881e50039) (w 0x30405e80e70c5e 0x13cc0e285cf010a 0x132c00380470e9a 0x17c034854d0a2a)) (q (w 0xa7c2bb401d803e 0x12e40de84010422 0x18bc45d8a65105a 0x1ce37786cf0b9e) (w 0x11ac3ff88310e11 0x1c03980d90282 0x1843ac40738162 0x40c039821f002a))) (q (q (w 0x18bc36781550086 0x1bbc05980bd0be6 0x1ae43cd85cf0bee 0x153428a84cb000e) (w 0x7c00e8069009e 0x23bc079401d80be 0x1ac00e404f80ee 0xae441e401d800e)) (q (w 0xeac535807512da 0x119c1b78a2b075e 0x88c3b5870708f6 0x2cc05b80b10086) (w 0x196c3398059017a 0x17cc278875102aa 0x173c31786b90f36 0x1c0358007003a))))) (q (q (q (q (w 0x28c0ec800080bf 0x5940a181450152 0xc4c25181350e26 0x1d2437d84390b8e) (w 0x11c081874d0e8e 0x132c03185f70dc6 0x17cc0aa86b90166 0x17c03580070f36)) (q (w 0x6003801d003e 0x1d343a3858b01a9 0x18bc2fb86d90c86 0x17e05e80b70b9e) (w 0x1c5c0b288e916e9 0x196c449883d0626 0x1fec10840618b9e 0x502031c2b9053a))) (q (q (w 0x25c44b7875900c2 0x1c2403188930646 0x2cc05b80b10eda 0x17cc0aa8103017a) (w 0x1ae4021821f0f36 0x5400385cf0c5e 0x17dc2658043043e 0x173c31780070d72)) (q (w 0x54023805e802b 0x5540d4854d0996 0x1d4445386b9000e 0x13243cd85f309e2) (w 0x1c00f800100d6 0x226c4354001803a 0x101c4a6846b0326 0x940008726802b)))) (q (q (q (w 0x764b4803e8003 0x954205891511e1 0xe40bb817f00ea 0x1ac1d88033041e) (w 0x1e6c34285f30182 0x1bbc36785cf0c5e 0x57c243801f83d6 0x11c3af87430446)) (q (w 0x155201cc0070002 0x138c31184e70142 0x5dc0bf836f0bd2 0xcc1078113009a) (w 0x1ac1d884070812 0x1a142f980c10ea6 0x173c317879b0d22 0xe40f585f70d8a))) (q (q (w 0x11c3af87430446 0x145400380010e4e 0x121c00f87268073 0x1640af875f0446) (w 0x1d7200fc0070002 0x7c00081eb0186 0x13c264401f8072 0x284201cc4fd0d5e)) (q (w 0x11b42378179005e 0x1f3403689f3145e 0x1e7c5b380390ec6 0x57c2a684cb000a) (w 0x1b8c1a381eb0e4e 0x17dc37786430db2 0x402c84870b9e 0x1a017c007003e)))))) (q (q (q (q (q (w 0xf2c2464015802a 0xddc44088970376 0xe423687628073 0x43c089804d002a) (w 0x19cc34286910d9e 0x1bbc4c684071432 0x1ac01787530f36 0x1c9c0608007003e)) (q (w 0x200ac00103d6 0x44081800701ae 0x5a000c025002a 0xb2008c0090096) (w 0x714003401586ea 0x26ec2818542802f 0x1a00fc159015a 0x274003402f919e))) (q (q (w 0xd42e740398e86 0x15c0228a64807f 0xa021c41f0c4e 0x1c02001c6d70436) (w 0x1c46787270166 0x12fc1e6404b96ce 0x12a026c6a11102 0x1414433404b804a)) (q (w 0x24347817506ce 0x18a004c4c300aa 0x11c025404f857a 0x5600a80068097) (w 0xfe000803f000d 0xccc48d83d31129 0x1bc025847b012a 0x1bc00f80010986)))) (q (q (q (w 0x42618025000e 0x8402d8012803f 0x4261841f1332 0x1b0c01586f48027) (w 0x1d4407280168057 0x4e41b640138026 0x130c01580071176 0x9400940178002)) (q (w 0x12d402d8a3c8027 0x4025847b083e 0x1d7c11187d88057 0x3043a189af00d6) (w 0xac02ac751000e 0xee003803b0026 0x14aa02bc4af015d 0x11fc1ed891f008a))) (q (q (w 0xb202cc04b11fa 0x180434386ab0bde 0x1d1439f84f1006a 0x304000800700d6) (w 0xbac03b817480bf 0x4028c05700a2 0xe345be40578096 0x1c6c22c87c30cfa)) (q (w 0xdd42fc86750d0e 0x1d6c0358327006a 0x30402f80570e26 0x12c06d8001000e) (w 0x27bc01587510b4a 0x9401d804b0002 0x17410640358026 0x3b434380790c5e))))) (q (q (q (q (w 0xf8401486d508aa 0x5d410c85b10802 0x158c2ae882d093e 0x114024800b0c3e) (w 0x1640de800d004e 0xed4532807100a6 0x12c23588fd0a7a 0xac3a880070002)) (q (w 0x1a9441e400d804a 0x4c42cb82b700ce 0x5d2013c0010096 0x9c52689e50f56) (w 0x9e000804b13de 0xdd401380510e15 0x27bc01a87210e52 0xec0158751001a))) (q (q (w 0x4c0258001004a 0x12c51e84b4801b 0x9e000841f00b6 0x1aac3ca806b02a9) (w 0x334234836f0c9a 0x40c043800b0972 0x1d6c0138783105a 0x420f80e300b6)) (q (w 0x4c003800d0096 0x36393801300aa 0x220c06684750085 0x107c071805b0016) (w 0xba013c04b0002 0x9c014c7510182 0x943938013001a 0x2c1dc89ba801b)))) (q (q (q (w 0x8404b894b06da 0x130c025847b1022 0x2e405640138002 0x1c00481591372) (w 0x130c00c85970026 0x401e40098002 0x1c8404987448027 0x9e04987548033)) (q (w 0x5d400d80110e29 0x17cc28a80231302 0x9c03580071482 0xbc05884650afa) (w 0x12c23d806513de 0x3401c80130002 0x1c9c01480070a2a 0x18fc3388a2a801b))) (q (q (w 0x14044be8177054e 0x27c1d281750492 0xdbc230807d0b36 0x25c05881af0016) (w 0x24400380410042 0x1d42005c0010986 0x1c00580118712 0x2e393800d0072)) (q (w 0x1d6c0c080b50f51 0x17bc05b821b043e 0x1bbc01785d91126 0x400387630582) (w 0x145400380190e4e 0x2e012800d0016 0xb2006c1e10025 0x22009c6810d4e)))))))) (q (q (q (q (q (w 0x4003800d003e 0x27e2004c00b000a 0x18f412485590fae 0x56c0258007029a) (w 0x1c9c0f580c10f3e 0x1f340008005029e 0x262006c00b0012 0x1f5c04f8429014a)) (q (w 0x4261804b0ab2 0x1f340068017091e 0x140ad8009029e 0x1c9c0f580c10002) (w 0x17bc00940098016 0x1ac1ba820f0c52 0x304111800703d6 0x1d0c4d7872703d6))) (q (q (w 0x1c00580090eb6 0xb6c4f78174801b 0x213a009c04b0002 0x1d7c03b801308d6) (w 0x7ac060879f001a 0x2c004875b0e4e 0x343e680f0801b 0x1c9c0038009135e)) (q (w 0x26012800b03d6 0x2e49080370ebd 0xbb40b280811569 0x12c00084fd01c2) (w 0x1c0058742801b 0x33a005c4cb0012 0x12c23d87d513ca 0x1c00580110002)))) (q (q (q (w 0xae4145804e8017 0xc05b80bd057a 0x1d6c4d7803f011a 0x1d0c37887c10eba) (w 0x2c00480070002 0x19dc09b40038e4e 0x17cc00081c500d6 0x2e39380071482)) (q (w 0x1d743a9801d001d 0x233c05e87630bb2 0x1c2fb86510e86 0x2400580010006) (w 0x3040e24003889e 0x1c9c00380030ea2 0x543ad4003804a 0xae4045863c8017))) (q (q (w 0x5fc0bc84f900ea 0xcc10781c10392 0x1f04060806b0762 0x7ac52085f30de2) (w 0x2cac1118813071e 0x4cc265800d0ebe 0x1d0c2fb86c50b4a 0x1c9c004875d0f3e)) (q (w 0x2c24380070006 0x1a9c34085ef0182 0xc0f587270dde 0x28ac0e488808017) (w 0x207c1b1840907ea 0x12643e9875d1452 0x1bc433886ef0d02 0x1d4c0f58a410be6))))) (q (q (q (w 0x343af88130ebe 0x1d0c3ae85f70d8a 0x2c00480070f3e 0x20c03f400d8006) (w 0x92413b82bd0852 0x26bc173808d145e 0x2c00684c50eb6 0x1bbc37885ef0f82)) (q (w 0x1d7400280c10e86 0x7ac3938009000e 0x28aa002c0010006 0x1d41d780311392) (w 0x1bc433883b10116 0x28bc0bb817f135e 0x121c3a182c1017e 0x1d8c3cf81330eba))) (q (q (w 0x1bbc2f780c1000a 0x240038a410be6 0x2e00181eb0e4e 0x28ac089896f0099) (w 0x114c1b184090f92 0x7ac000806b1452 0x126440487d30eba 0x1bc433886ef0d02)) (q (w 0x240038a410be6 0x5fc0c080030ea6 0x2c3a182c1145e 0x1c9c00386ef0bde) (w 0xc002876303d6 0x47004a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h48 h55 h59 h61 h62 h72 h79 h95 h97 h103 h112 h126
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2568800 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1129,Z2064,Z3463⟩,⟨(R u72 Z405 72),(R u82 Z1316 82),(R Z2270 u112 112),Z3719⟩,⟨Z617,(R (R Z1470 u31 31) u61 61),Z2680,(R (R Z3931 u48 48) u112 112)⟩,⟨Z935,Z1792,(R (R Z2959 u123 123) u125 125),Z935⟩⟩,⟨⟨(R u65 Z128 65),Z1189,Z2103,Z3521⟩,⟨Z455,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨Z652,(R u62 Z1510 62),(R (R Z2726 u55 55) u61 61),Z4035⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),(R (R Z3016 u114 114) u126 126),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1226,(R u98 Z2154 98),Z3578⟩,⟨(R u15 Z531 15),Z1401,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3813⟩,⟨Z719,(R u127 (R u95 Z1594 95) 127),Z2789,Z4069⟩,⟨Z1027,(R (R Z1901 u97 97) u103 103),(R u62 Z3194 62),Z1027⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1267,Z2211,Z3633⟩,⟨Z594,Z1433,(R Z2644 u123 123),Z3868⟩,⟨(R u15 Z783 15),(R Z1658 u128 128),(R Z2908 u119 119),(R (R Z4138 u48 48) u112 112)⟩,⟨(R Z1072 u81 81),(R u98 Z1949 98),Z3319,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1141,Z2077,Z3469⟩,⟨(R u1 Z421 1),(R u82 Z1325 82),Z2281,Z3725⟩,⟨(R u15 Z622 15),(R u95 Z1475 95),Z2691,Z3938⟩,⟨(R Z941 u17 17),(R u34 Z1801 34),Z2965,(R Z941 u17 17)⟩⟩,⟨⟨(R u72 Z172 72),(R Z1205 u8 8),(R Z2112 u97 97),Z3539⟩,⟨Z497,(R u95 Z1368 95),(R u62 Z2339 62),Z3789⟩,⟨Z664,Z1528,(R Z2749 u119 119),Z4044⟩,⟨(R u82 Z997 82),(R u39 Z1855 39),(R Z3092 u59 59),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1235,(R u98 Z2161 98),Z3591⟩,⟨Z542,Z1407,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830⟩,⟨Z723,Z1617,(R (R Z2804 u114 114) u126 126),Z4075⟩,⟨Z1039,(R u34 Z1910 34),(R u62 (R Z3199 u61 61) 62),Z1039⟩⟩,⟨⟨(R u39 Z319 39),Z1280,(R (R Z2222 u111 111) u123 123),Z3665⟩,⟨Z600,Z1439,Z2652,Z3880⟩,⟨(R u72 Z817 72),(R u98 Z1736 98),Z2912,Z4156⟩,⟨(R u18 Z1083 18),(R u39 Z1971 39),Z3325,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1155 u31 31) u55 55),(R Z2089 u33 33),Z3491⟩,⟨(R u65 Z437 65),(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3739⟩,⟨(R u15 Z632 15),(R Z1498 u125 125),(R Z2697 u114 114),Z3951⟩,⟨Z963,(R u34 Z1813 34),(R u62 Z2977 62),Z963⟩⟩,⟨⟨Z187,(R u72 Z1214 72),(R u34 Z2122 34),Z3545⟩,⟨Z512,Z1381,(R (R Z2376 u112 112) u126 126),Z3799⟩,⟨(R Z670 u79 79),Z1538,Z2753,Z4050⟩,⟨(R u82 Z1007 82),Z1872,Z3111,(R u82 Z1007 82)⟩⟩,⟨⟨Z244,Z1247,Z2174,Z3614⟩,⟨Z554,Z1420,(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨(R u15 Z735 15),(R Z1628 u31 31),Z2878,(R (R Z4115 u48 48) u112 112)⟩,⟨Z1057,(R u98 Z1932 98),(R u63 (R u62 Z3265 62) 63),Z1057⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z1286 u81 81),(R Z2249 u48 48),Z3684⟩,⟨Z606,Z1444,Z2656,Z3884⟩,⟨(R u82 Z907 82),(R u39 Z1751 39),(R (R Z2933 u59 59) u61 61),(R u82 Z907 82)⟩,⟨(R u82 Z1107 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3335,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1182,Z2096,Z3498⟩,⟨(R u65 Z447 65),Z1343,(R (R Z2323 u111 111) u125 125),Z3756⟩,⟨Z638,Z1503,Z2719,(R (R Z4025 u48 48) u112 112)⟩,⟨(R Z969 u81 81),(R u98 Z1829 98),Z2995,(R Z969 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R u72 Z1222 72),(R u98 Z2145 98),Z3559⟩,⟨(R u15 Z525 15),Z1395,Z2488,Z3805⟩,⟨Z707,(R u127 (R u95 Z1583 95) 127),(R u62 Z2768 62),Z4060⟩,⟨(R u82 Z1012 82),Z1888,(R (R Z3119 u123 123) u128 128),(R u82 Z1012 82)⟩⟩,⟨⟨(R u72 Z287 72),(R Z1259 u17 17),(R (R Z2195 u47 47) u59 59),Z3618⟩,⟨(R Z564 u79 79),Z1428,Z2624,Z3858⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u95 Z1633 95),(R Z2884 u55 55),Z4131⟩,⟨Z1064,(R u98 Z1942 98),(R u63 Z3271 63),Z1064⟩⟩,⟨⟨(R u72 Z401 72),(R u18 Z1293 18),Z2258,Z3696⟩,⟨Z613,Z1455,(R Z2671 u50 50),Z3924⟩,⟨Z922,Z1766,Z2946,Z922⟩,⟨(R u82 Z1119 82),(R (R Z2037 u8 8) u48 48),Z3424,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1130,Z2065,Z3464⟩,⟨Z406,(R u82 Z1319 82),(R Z2271 u112 112),Z3721⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),Z2681,Z3934⟩,⟨Z936,(R (R Z1794 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z936⟩⟩,⟨⟨(R u65 Z129 65),Z1191,Z2106,Z3524⟩,⟨Z486,(R (R Z1364 u31 31) u59 59),Z2329,Z3774⟩,⟨Z653,(R u62 Z1513 62),Z2745,Z4039⟩,⟨(R u18 Z981 18),Z1850,(R (R Z3017 u114 114) u126 126),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u72 Z1227 72),(R u98 Z2157 98),Z3579⟩,⟨Z532,Z1402,Z2525,Z3823⟩,⟨Z720,(R u127 (R u95 Z1597 95) 127),Z2795,(R (R Z4070 u48 48) u112 112)⟩,⟨Z1032,(R (R Z1904 u97 97) u103 103),(R u62 Z3195 62),Z1032⟩⟩,⟨⟨(R u39 Z316 39),Z1268,(R (R Z2217 u111 111) u123 123),Z3635⟩,⟨Z595,Z1436,(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨(R (R Z803 u8 8) u48 48),(R u34 Z1719 34),(R (R Z2909 u119 119) u128 128),(R (R Z4139 u48 48) u112 112)⟩,⟨Z1076,(R u98 Z1950 98),Z3321,Z1076⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1151 u31 31) u55 55),Z2080,Z3472⟩,⟨(R u1 Z423 1),(R u82 Z1328 82),Z2283,Z3730⟩,⟨Z628,(R u95 Z1484 95),Z2692,Z3944⟩,⟨Z952,(R u34 Z1802 34),(R u62 Z2966 62),Z952⟩⟩,⟨⟨(R u72 Z184 72),(R Z1208 u8 8),(R Z2114 u97 97),Z3540⟩,⟨Z498,Z1370,(R Z2351 u48 48),Z3792⟩,⟨(R Z665 u79 79),Z1529,(R (R Z2750 u119 119) u125 125),Z4045⟩,⟨(R u82 Z998 82),(R u39 Z1866 39),(R Z3093 u59 59),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1236,(R u98 Z2163 98),Z3594⟩,⟨Z546,Z1412,Z2594,Z3832⟩,⟨(R u15 Z725 15),Z1618,(R (R Z2805 u114 114) u126 126),Z4076⟩,⟨Z1043,(R u34 Z1916 34),(R u62 (R Z3200 u61 61) 62),Z1043⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z1282 u81 81),Z2223,Z3670⟩,⟨Z601,Z1440,Z2653,Z3881⟩,⟨(R u72 Z820 72),(R u98 Z1739 98),Z2921,Z4158⟩,⟨(R u18 Z1089 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3327,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u95 Z1157 95),Z2091,Z3493⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3741⟩,⟨(R u15 Z633 15),Z1500,(R Z2699 u114 114),(R (R Z3952 u48 48) u112 112)⟩,⟨(R Z964 u81 81),(R u98 Z1826 98),(R u62 Z2978 62),(R Z964 u81 81)⟩⟩,⟨⟨Z194,Z1215,(R u34 Z2125 34),Z3546⟩,⟨(R u15 Z518 15),(R u95 Z1384 95),(R (R Z2378 u112 112) u126 126),Z3800⟩,⟨Z671,Z1540,(R u62 Z2755 62),Z4055⟩,⟨(R u82 Z1008 82),(R Z1877 u33 33),Z3113,(R u82 Z1008 82)⟩⟩,⟨⟨(R u72 Z275 72),Z1248,Z2185,Z3615⟩,⟨Z558,Z1423,(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R Z1629 u31 31),(R Z2880 u55 55),(R (R Z4124 u48 48) u112 112)⟩,⟨Z1058,(R u98 Z1936 98),(R u63 (R u62 Z3266 62) 63),Z1058⟩⟩,⟨⟨(R u72 Z391 72),(R Z1287 u81 81),Z2252,Z3686⟩,⟨Z607,Z1447,Z2664,Z3885⟩,⟨(R u82 Z910 82),Z1754,(R (R Z2934 u59 59) u61 61),(R u82 Z910 82)⟩,⟨(R u82 Z1109 82),Z2011,Z3337,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1184,Z2097,Z3500⟩,⟨(R u65 Z449 65),Z1344,(R Z2324 u111 111),Z3763⟩,⟨Z643,(R u62 Z1504 62),(R (R Z2721 u55 55) u61 61),Z4030⟩,⟨Z970,(R u98 Z1836 98),Z3001,Z970⟩⟩,⟨⟨(R u1 Z212 1),Z1223,(R u98 Z2148 98),Z3560⟩,⟨Z528,Z1398,Z2499,Z3806⟩,⟨Z714,(R u127 (R u95 Z1586 95) 127),(R Z2776 u50 50),Z4061⟩,⟨Z1021,Z1898,(R (R Z3120 u123 123) u128 128),Z1021⟩⟩,⟨⟨(R u72 Z288 72),(R Z1260 u17 17),(R (R Z2196 u47 47) u59 59),Z3619⟩,⟨Z565,Z1429,Z2630,Z3860⟩,⟨Z777,(R u95 Z1634 95),Z2898,(R (R Z4135 u48 48) u112 112)⟩,⟨Z1065,(R u98 Z1943 98),(R u63 Z3273 63),Z1065⟩⟩,⟨⟨(R u72 Z402 72),(R u18 Z1297 18),Z2259,Z3697⟩,⟨Z614,Z1464,(R Z2673 u50 50),Z3925⟩,⟨Z924,Z1780,Z2947,Z924⟩,⟨(R u82 Z1120 82),(R u72 Z2053 72),Z3445,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1132,Z2067,Z3465⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),(R Z2275 u112 112),Z3722⟩,⟨(R u15 Z620 15),(R (R Z1473 u31 31) u61 61),Z2682,Z3935⟩,⟨Z937,(R (R Z1795 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z937⟩⟩,⟨⟨(R u65 Z130 65),Z1197,Z2109,Z3536⟩,⟨Z488,(R (R Z1366 u31 31) u59 59),(R u62 Z2335 62),Z3784⟩,⟨Z654,(R u62 Z1515 62),(R (R Z2747 u119 119) u125 125),Z4040⟩,⟨(R u18 Z983 18),Z1852,Z3071,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u72 Z1228 72),(R u98 Z2158 98),Z3582⟩,⟨Z536,Z1403,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3826⟩,⟨Z721,(R u95 (R Z1600 u79 79) 95),(R (R Z2800 u114 114) u126 126),Z4073⟩,⟨Z1037,Z1905,(R u62 Z3196 62),Z1037⟩⟩,⟨⟨(R u15 Z317 15),Z1271,(R (R Z2219 u111 111) u123 123),Z3639⟩,⟨Z597,Z1437,(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨(R u72 Z814 72),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2910 u119 119) u128 128),Z4153⟩,⟨(R u18 Z1077 18),Z1955,Z3323,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1153 u31 31) u55 55),(R Z2086 u33 33),Z3488⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3732⟩,⟨(R u15 Z630 15),(R u95 Z1485 95),Z2693,Z3945⟩,⟨Z953,(R u34 Z1810 34),(R u62 Z2971 62),Z953⟩⟩,⟨⟨(R u72 Z185 72),(R u72 Z1211 72),(R Z2115 u97 97),Z3542⟩,⟨(R Z509 u66 66),(R u95 Z1372 95),Z2362,Z3793⟩,⟨(R Z667 u79 79),Z1532,(R Z2751 u125 125),Z4046⟩,⟨(R u82 Z999 82),(R u39 Z1867 39),(R Z3094 u59 59),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1239,Z2166,Z3596⟩,⟨Z547,Z1413,Z2610,Z3835⟩,⟨(R u15 Z726 15),Z1620,Z2859,Z4077⟩,⟨(R Z1046 u17 17),(R u34 Z1917 34),(R u62 (R Z3201 u61 61) 62),(R Z1046 u17 17)⟩⟩,⟨⟨(R u72 Z329 72),(R Z1283 u81 81),Z2226,Z3680⟩,⟨Z604,Z1441,Z2654,Z3882⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2922,Z4160⟩,⟨(R u18 Z1094 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3328,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u95 Z1166 95),Z2093,Z3495⟩,⟨(R u65 Z443 65),Z1337,Z2307,Z3745⟩,⟨(R u15 Z634 15),Z1501,Z2700,Z3955⟩,⟨(R Z966 u81 81),(R u98 Z1827 98),(R Z2989 u50 50),(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),(R u72 Z1216 72),(R u34 Z2128 34),Z3547⟩,⟨(R u15 Z519 15),(R Z1391 u123 123),(R (R Z2379 u112 112) u126 126),Z3801⟩,⟨Z681,(R Z1548 u126 126),(R u62 Z2762 62),(R (R Z4056 u48 48) u112 112)⟩,⟨(R u82 Z1009 82),Z1886,Z3117,(R u82 Z1009 82)⟩⟩,⟨⟨Z281,Z1251,(R (R Z2191 u47 47) u59 59),Z3616⟩,⟨(R Z559 u79 79),Z1424,(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R Z1630 u31 31),(R Z2881 u55 55),Z4127⟩,⟨Z1059,(R u98 Z1937 98),(R u63 (R u62 Z3268 62) 63),Z1059⟩⟩,⟨⟨(R u72 Z398 72),Z1288,Z2253,Z3688⟩,⟨Z611,Z1452,Z2665,Z3886⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1763 39),(R (R Z2935 u59 59) u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1113 82),(R u39 Z2014 39),Z3339,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1186,Z2100,Z3505⟩,⟨(R u65 Z450 65),Z1349,(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨Z650,(R u62 Z1507 62),(R (R Z2722 u55 55) u61 61),Z4032⟩,⟨(R u18 Z971 18),(R u98 Z1837 98),Z3007,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u72 Z1224 72),(R u98 Z2151 98),Z3575⟩,⟨(R u15 Z529 15),Z1399,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3808⟩,⟨Z716,(R u127 (R u95 Z1588 95) 127),Z2782,Z4063⟩,⟨Z1023,(R (R Z1899 u97 97) u103 103),(R Z3121 u123 123),Z1023⟩⟩,⟨⟨Z300,Z1264,Z2198,Z3620⟩,⟨Z571,Z1430,(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨(R u15 Z778 15),(R u95 Z1637 95),(R (R Z2906 u119 119) u128 128),(R (R Z4136 u48 48) u112 112)⟩,⟨Z1069,(R u98 Z1944 98),Z3317,Z1069⟩⟩,⟨⟨(R u72 Z403 72),(R u18 Z1299 18),Z2265,Z3704⟩,⟨Z615,(R Z1468 u31 31),Z2678,Z3929⟩,⟨Z926,Z1781,Z2948,Z926⟩,⟨(R u82 Z1121 82),(R u72 Z2056 72),Z3460,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1135,Z2076,Z3467⟩,⟨(R u1 Z420 1),(R u82 Z1323 82),Z2276,Z3724⟩,⟨(R u15 Z621 15),(R u95 Z1474 95),Z2690,Z3936⟩,⟨(R Z940 u17 17),Z1799,(R (R Z2964 u123 123) u125 125),(R Z940 u17 17)⟩⟩,⟨⟨Z139,Z1200,(R Z2111 u97 97),Z3538⟩,⟨Z489,(R (R Z1367 u31 31) u59 59),(R u62 Z2337 62),Z3787⟩,⟨Z663,(R u62 Z1516 62),(R (R Z2748 u119 119) u125 125),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u18 Z985 18),(R u39 Z1854 39),Z3086,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1230,(R u98 Z2160 98),Z3589⟩,⟨Z541,Z1404,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3829⟩,⟨Z722,Z1606,(R (R Z2801 u114 114) u126 126),Z4074⟩,⟨Z1038,(R u34 Z1906 34),(R u62 (R Z3198 u61 61) 62),Z1038⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1277,(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨Z599,Z1438,Z2647,Z3875⟩,⟨Z815,(R u98 Z1735 98),(R Z2911 u128 128),Z4154⟩,⟨(R u18 Z1081 18),(R u39 Z1962 39),Z3324,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1154 u31 31) u55 55),(R Z2088 u33 33),Z3489⟩,⟨(R u1 Z426 1),(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3735⟩,⟨(R u15 Z631 15),(R u95 Z1487 95),(R Z2696 u114 114),Z3946⟩,⟨Z962,(R u34 Z1811 34),(R u62 Z2972 62),Z962⟩⟩,⟨⟨(R u72 Z186 72),Z1212,(R u34 Z2119 34),Z3543⟩,⟨(R Z510 u66 66),(R u95 Z1379 95),Z2364,Z3794⟩,⟨(R Z668 u79 79),Z1534,(R (R Z2752 u119 119) u125 125),Z4048⟩,⟨(R u82 Z1000 82),(R u39 Z1868 39),(R Z3096 u59 59),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1242,Z2170,Z3613⟩,⟨Z548,Z1415,(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R u15 Z729 15),Z1623,Z2872,Z4114⟩,⟨(R Z1048 u17 17),(R u34 Z1922 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z1048 u17 17)⟩⟩,⟨⟨(R u72 Z332 72),(R Z1285 u81 81),Z2231,Z3683⟩,⟨Z605,Z1442,Z2655,Z3883⟩,⟨(R u82 Z906 82),Z1746,Z2932,Z4163⟩,⟨(R u82 Z1103 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3333,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1178 u119 119),Z2094,Z3496⟩,⟨(R u65 Z446 65),Z1341,Z2320,Z3749⟩,⟨Z637,Z1502,Z2710,Z3959⟩,⟨(R Z967 u81 81),(R u98 Z1828 98),Z2994,(R Z967 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),(R u72 Z1218 72),(R u34 Z2134 34),Z3553⟩,⟨(R u15 Z524 15),Z1394,(R (R Z2381 u112 112) u126 126),Z3803⟩,⟨Z703,(R Z1551 u126 126),(R u62 Z2767 62),Z4059⟩,⟨(R u82 Z1011 82),Z1887,(R (R Z3118 u123 123) u128 128),(R u82 Z1011 82)⟩⟩,⟨⟨Z282,(R Z1256 u17 17),(R (R Z2193 u47 47) u59 59),Z3617⟩,⟨(R Z560 u79 79),Z1427,Z2623,Z3854⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R Z1631 u31 31),(R Z2883 u55 55),Z4129⟩,⟨Z1063,(R u98 Z1938 98),(R u63 Z3269 63),Z1063⟩⟩,⟨⟨(R u72 Z400 72),(R u18 Z1290 18),Z2257,Z3690⟩,⟨Z612,Z1453,(R Z2670 u50 50),Z3923⟩,⟨Z917,(R u39 Z1764 39),(R (R Z2938 u59 59) u61 61),Z917⟩,⟨(R u82 Z1115 82),(R u39 Z2017 39),Z3341,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1187,Z2102,Z3517⟩,⟨(R u65 Z452 65),Z1355,(R (R Z2326 u111 111) u125 125),Z3769⟩,⟨Z651,(R u62 Z1509 62),(R (R Z2724 u55 55) u61 61),Z4034⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R (R Z3012 u114 114) u126 126),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u72 Z1225 72),(R u98 Z2152 98),Z3577⟩,⟨(R u15 Z530 15),Z1400,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3809⟩,⟨Z718,(R u127 (R u95 Z1592 95) 127),Z2783,Z4068⟩,⟨Z1025,(R (R Z1900 u97 97) u103 103),(R (R Z3122 u123 123) u128 128),Z1025⟩⟩,⟨⟨(R u15 Z314 15),Z1265,Z2205,Z3632⟩,⟨Z593,Z1432,(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R u15 Z780 15),(R u95 Z1638 95),(R (R Z2907 u119 119) u128 128),(R (R Z4137 u48 48) u112 112)⟩,⟨(R Z1070 u81 81),(R u98 Z1948 98),Z3318,(R Z1070 u81 81)⟩⟩,⟨⟨(R u72 Z404 72),(R u18 Z1303 18),Z2269,Z3706⟩,⟨Z616,(R (R Z1469 u31 31) u61 61),Z2679,Z3930⟩,⟨Z934,Z1782,Z2958,Z934⟩,⟨Z1126,(R (R Z2058 u103 103) u112 112),Z3462,Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
