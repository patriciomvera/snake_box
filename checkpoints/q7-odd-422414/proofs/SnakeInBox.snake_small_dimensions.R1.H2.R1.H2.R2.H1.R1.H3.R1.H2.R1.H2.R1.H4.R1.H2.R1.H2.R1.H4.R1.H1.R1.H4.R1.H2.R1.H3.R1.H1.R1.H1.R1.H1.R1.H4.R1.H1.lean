import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1876137) (lf 8855446076609772716176) (lf 3375425)) (node (lf 96217938911367) (lf 132503030833297) (lf 123709622395033) (lf 83572547584016)) (node (lf 7896026205551489900690) (lf 9150418326558640242840) (lf 1612345848116297798) (lf 14631067738)) (node (lf 1288047087694561294) (lf 15638012103) (lf 1103514964915290292) (lf 133055537627226))) (node (node (lf 11208351879) (lf 3825606697) (lf 1744981) (lf 3457359)) (node (lf 7674566190327676371080) (lf 1482805) (lf 68725987057755) (lf 9664692240)) (node (lf 119309428007049) (lf 106115557187741) (lf 136904835670185) (lf 15033811040)) (node (lf 35736342749201) (lf 120410282221707) (lf 1024059) (lf 133056611369066))) (node (node (lf 1812062219) (lf 129205167038635) (lf 1540279456911474710) (lf 3539297)) (node (lf 14161240211) (lf 1396146674501730326) (lf 123709890863261) (lf 10201563160)) (node (lf 102814874558603) (lf 106115490054304) (lf 1974507) (lf 126456051843126)) (node (lf 123705863954589) (lf 14027432077) (lf 3449251) (lf 123705863954589))) (node (node (lf 112710479126669) (lf 11879702699) (lf 48934106505241) (lf 3482023)) (node (lf 87421443301523) (lf 136901614297269) (lf 123709823844512) (lf 102265185058846)) (node (lf 86322065875085) (lf 56630151028807) (lf 1990771) (lf 128655746220096)) (node (lf 123708011454609) (lf 53331750363153) (lf 3227941) (lf 123708011454609)))) (node (node (node (lf 1204363) (lf 1026919682631073954) (lf 50033618214931) (lf 3522881)) (node (lf 44533509398543) (lf 132504104607889) (lf 9150593986187843240088) (lf 11678122000)) (node (lf 1253401) (lf 103916399648923) (lf 128108608643271) (lf 15704809578)) (node (lf 87971601793174) (lf 14027399305) (lf 1693419988130267224) (lf 131956428636256))) (node (node (lf 13356032135) (lf 11879653543) (lf 6241853525) (lf 3359063)) (node (lf 7674638256168252833928) (lf 4094074901) (lf 53332555767837) (lf 11678187544)) (node (lf 7969822190145161576584) (lf 106115557073053) (lf 15906726091) (lf 15704899690)) (node (lf 35736342732825) (lf 981897982156300426) (lf 876635) (lf 16107143280))) (node (node (lf 11476770955) (lf 1417261) (lf 972895731106496662) (lf 3342691)) (node (lf 86321931657363) (lf 101167352037526) (lf 995415378645057692) (lf 100066027552796)) (node (lf 120407194820755) (lf 614467) (lf 1925327) (lf 12214829110)) (node (lf 106113677910161) (lf 1695823) (lf 3244303) (lf 106113677910161))) (node (node (lf 1171471) (lf 792729753094504590) (lf 136903762043093) (lf 3309941)) (node (lf 100615985504407) (lf 101717107875993) (lf 1859683) (lf 119857371365406)) (node (lf 103914386137229) (lf 118211393151111) (lf 134706483585203) (lf 14362001475)) (node (lf 417827) (lf 132506252353743) (lf 3211559) (lf 417827)))) (node (node (node (lf 1105927) (lf 100617059377319) (lf 133605361361107) (lf 3260741)) (node (lf 114908697059469) (lf 92487031319405306755432466) (lf 121510733439179) (lf 113259361976336)) (node (lf 84122774184073) (lf 103366643826842) (lf 62129454243913) (lf 1335420)) (node (lf 1318945) (lf 8560262142083443769480) (lf 136905641238713) (lf 16107044965))) (node (node (lf 92918464454791) (lf 12416589993) (lf 16443416787) (lf 3539287)) (node (lf 3422773267) (lf 16443154611) (lf 68725718556701) (lf 117657945423896)) (node (lf 17044376608779) (lf 1581121) (lf 1062978719843958954) (lf 1425532)) (node (lf 53330676293661) (lf 6241787981) (lf 8389369917) (lf 53330676293661))) (node (node (lf 11476885643) (lf 11611234445) (lf 1777753) (lf 3506535)) (node (lf 954862087519248530) (lf 31339772813337) (lf 53332555800609) (lf 123155772080156)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 1695919) (lf 128655343566906)) (node (lf 106113677893785) (lf 1712209) (lf 3522841) (lf 106113677893785))) (node (node (lf 9961593089371192508422) (lf 62126769446929) (lf 123709622509721) (lf 3449251)) (node (lf 100615985488019) (lf 136902151184565) (lf 827491) (lf 128653464518686)) (node (lf 8117288054694580748428) (lf 1646665) (lf 133605831098546) (lf 131955220676686)) (node (lf 1466531) (lf 132505178579089) (lf 3309875) (lf 1466531)))) (node (node (node (lf 4764852231) (lf 8486285992611741450374) (lf 133605361344659) (lf 3244363)) (node (lf 97316510998665) (lf 133603213631667) (lf 120960977617050) (lf 15369109520)) (node (lf 101715094462601) (lf 35738221977629) (lf 136904835915977) (lf 1425475)) (node (lf 53328528793629) (lf 50033081278475) (lf 136904768684216) (lf 1876092))) (node (node (lf 92919001391241) (lf 15637881001) (lf 16443482325) (lf 3440993)) (node (lf 10403111059) (lf 12685058197) (lf 123709890977949) (lf 128653061865496)) (node (lf 87421711769739) (lf 106115557171361) (lf 68727060930637) (lf 117659958689846)) (node (lf 53330676293649) (lf 15906480331) (lf 3227907) (lf 53330676293649))) (node (node (lf 86321394720907) (lf 12684992653) (lf 53332287348809) (lf 3375473)) (node (lf 47830836387863) (lf 66524279136281) (lf 1585320401054597152) (lf 10469998620)) (node (lf 8043618172539877081226) (lf 1745101) (lf 13577312604388730732592) (lf 119859653066816)) (node (lf 123708011454621) (lf 53331750412305) (lf 3473695) (lf 123708011454621))) (node (node (lf 96216999387271) (lf 97318524493969) (lf 136904298930389) (lf 3219847)) (node (lf 118208171532423) (lf 136902151184537) (lf 1908965) (lf 1425571)) (node (lf 1302559) (lf 5436416009) (lf 112434676543674628493180980) (lf 123159932829786)) (node (lf 1417379) (lf 132506252353681) (lf 3473719) (lf 1417379))))) (node (node (node (node (lf 1138823) (lf 1482925) (lf 1728595) (lf 3408193)) (node (lf 113811198828687) (lf 106114751733905) (lf 136904298930329) (lf 85771570872336)) (node (lf 7896026202252887867526) (lf 9150449853405299277976) (lf 1612345848116068390) (lf 15033720928)) (node (lf 88521357615247) (lf 13490512009) (lf 1117027413064843444) (lf 14630748250))) (node (node (lf 13355835527) (lf 3288670217) (lf 5973385299) (lf 3539279)) (node (lf 7674638247921714299016) (lf 3557187605) (lf 53332555816989) (lf 85772107743256)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 8855486620552901755048) (lf 1425509)) (node (lf 53328528793617) (lf 129207314800843) (lf 942187) (lf 136355146301546))) (node (node (lf 5033287691) (lf 102816082649227) (lf 1540279456911376406) (lf 3162467)) (node (lf 14161436819) (lf 1396146124410372118) (lf 1008927827197329612) (lf 86871887822876)) (node (lf 120407060603019) (lf 106115489988768) (lf 1974503) (lf 128655075131446)) (node (lf 88521357598865) (lf 15906611405) (lf 3482023) (lf 88521357598865))) (node (node (lf 112711552966797) (lf 96218744414351) (lf 66526426882073) (lf 3506545)) (node (lf 100615582834835) (lf 106115288719529) (lf 123709823778976) (lf 105563719991326)) (node (lf 103914386186389) (lf 56630687948871) (lf 7852679267) (lf 131954281152576)) (node (lf 7084274890716363292816) (lf 62128917192721) (lf 3260709) (lf 7084274890716363292816)))) (node (node (node (lf 1335435) (lf 1368103) (lf 102158438020455122562727954) (lf 3547567)) (node (lf 82209907429036952849072136) (lf 8855301943827497320616) (lf 9150562459341049888920) (lf 100065222246416)) (node (lf 84628054144109948558278664) (lf 103916399583387) (lf 15504007335) (lf 16107044899)) (node (lf 87971601793166) (lf 15638143177) (lf 1693419988130267192) (lf 15033401440))) (node (node (lf 7305658333200028598407) (lf 12416524455) (lf 7852466261) (lf 3424599)) (node (lf 1812111379) (lf 93091568025198314593337364) (lf 68725987057741) (lf 100065759117336)) (node (lf 7969822190145161560200) (lf 864795044787683500) (lf 15772442827) (lf 16107552880)) (node (lf 53328528777241) (lf 1053955576194228362) (lf 876603) (lf 16241361010))) (node (node (lf 10403045515) (lf 4094042157) (lf 118761685926038) (lf 3359079)) (node (lf 99516339658901) (lf 100617260679318) (lf 1008927826794610844) (lf 102265050841116)) (node (lf 102815008776331) (lf 680003) (lf 1925295) (lf 105565599039546)) (node (lf 123705863954577) (lf 1504246261309063238) (lf 3293455) (lf 123705863954577))) (node (node (lf 43432789811215) (lf 1450033) (lf 119311441764505) (lf 3252619)) (node (lf 118208171548823) (lf 136901614297257) (lf 106994141370980030466244642) (lf 123155906297886)) (node (lf 121506572181645) (lf 127008023044231) (lf 134156727894226) (lf 15704342595)) (node (lf 811043) (lf 123709085573265) (lf 3227943) (lf 811043)))) (node (node (node (lf 1006706695) (lf 96218610196615) (lf 133605361377491) (lf 3293509)) (node (lf 97316511015049) (lf 102816619602099) (lf 121510733439131) (lf 119856431841296)) (node (lf 101715094462613) (lf 103366643761306) (lf 62129454243881) (lf 12215238710)) (node (lf 18144022470681) (lf 1663051) (lf 136905574121688) (lf 16108003440))) (node (node (lf 110510650499207) (lf 11879653513) (lf 14832836821) (lf 3318163)) (node (lf 5570453523) (lf 12685090997) (lf 68725718491165) (lf 119856968712216)) (node (lf 50029859676187) (lf 1441187618913452064) (lf 1941613) (lf 102266795671606)) (node (lf 35736342700049) (lf 7315628109) (lf 14020088509751603462204) (lf 35736342700049))) (node (node (lf 13624369291) (lf 12685025453) (lf 53332287348821) (lf 3539303)) (node (lf 1237015) (lf 35737953558553) (lf 1585320401323098192) (lf 15369207836)) (node (lf 120409073868939) (lf 1679561) (lf 62129722695761) (lf 131953878499386)) (node (lf 123705863938201) (lf 62127843434573) (lf 3244315) (lf 123705863938201))) (node (node (lf 87420906365067) (lf 106114751783085) (lf 136903762043081) (lf 3506553)) (node (lf 118208171532435) (lf 136901614280857) (lf 860261) (lf 131951999451166)) (node (lf 8117414157133615939732) (lf 7047028807) (lf 2007157) (lf 13825441870)) (node (lf 1859747) (lf 132506252353737) (lf 3424565) (lf 1859747)))) (node (node (node (lf 9597689991) (lf 8486322021408760414342) (lf 981902380739747986) (lf 3342667)) (node (lf 114910844559501) (lf 133603213598867) (lf 120960977551514) (lf 128652524994576)) (node (lf 119309428007063) (lf 68723839311901) (lf 136904835915945) (lf 13825851470)) (node (lf 18144022437905) (lf 99740291233316286277107722) (lf 1024115) (lf 128658296356966))) (node (node (lf 110511187435657) (lf 15637749897) (lf 14832803989) (lf 3473761)) (node (lf 12013723795) (lf 16443220149) (lf 121510733455517) (lf 131951596797976)) (node (lf 102815008792731) (lf 106115288670369) (lf 68727060930605) (lf 119858981978166)) (node (lf 88521357631641) (lf 13758980237) (lf 3293443) (lf 88521357631641))) (node (node (lf 95118293049483) (lf 15906218125) (lf 66526963769431) (lf 3408241)) (node (lf 47832447000599) (lf 66524816023577) (lf 123709890961569) (lf 10940039198)) (node (lf 1286173) (lf 125358554317000) (lf 1657386792527724592) (lf 123158187999296)) (node (lf 106113677861009) (lf 62127843434513) (lf 3522847) (lf 106113677861009))) (node (node (lf 96217938927759) (lf 106114751783057) (lf 123709622493337) (lf 3391869)) (node (lf 118209782210711) (lf 136901614182553) (lf 2007269) (lf 12215148598)) (node (lf 17044242358287) (lf 7047159881) (lf 136905641320661) (lf 15369715802)) (node (lf 1482915) (lf 8855446076609906966728) (lf 3506487) (lf 1482915))))) (node (node (node (node (lf 1204359) (lf 1876141) (lf 50033618231379) (lf 3440961)) (node (lf 1187857) (lf 132504104607913) (lf 136903761928345) (lf 86871082516496)) (node (lf 7896026205551489900678) (lf 1531963) (lf 1612345298024710182) (lf 15435874339)) (node (lf 720663361889681550) (lf 14564335817) (lf 2039929) (lf 15369764960))) (node (node (lf 11208417415) (lf 7046832169) (lf 6241820755) (lf 3277139)) (node (lf 7674638256168252850316) (lf 7852171315) (lf 68725718605853) (lf 86871619387416)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 1925227) (lf 1876142)) (node (lf 53330676293663) (lf 120410416439435) (lf 942171) (lf 15704490090))) (node (node (lf 9597722763) (lf 129205167055019) (lf 1540278906820018198) (lf 3228003)) (node (lf 29139004497941) (lf 101167352135846) (lf 1008927827197329564) (lf 10940022812)) (node (lf 120409073885339) (lf 106115221553312) (lf 1974447) (lf 131953610063926)) (node (lf 106113677910169) (lf 14832738445) (lf 3514795) (lf 106113677910169))) (node (node (lf 918828891648401546) (lf 11745452199) (lf 66526963769369) (lf 3539313)) (node (lf 118207768879251) (lf 106115288719513) (lf 123709555343520) (lf 113260301500446)) (node (lf 103914654638221) (lf 127008023060679) (lf 7852679251) (lf 136352327729216)) (node (lf 8265006124671624773784) (lf 123709085573325) (lf 3309861) (lf 8265006124671624773784)))) (node (node (node (lf 1335443) (lf 10846928731713944436742) (lf 120410953392339) (lf 3178821)) (node (lf 79724190736521) (lf 1466419) (lf 9150593986187843141784) (lf 102264245534736)) (node (lf 84628054252200188107210772) (lf 102816351084699) (lf 1908841) (lf 16107462768)) (node (lf 87971601760398) (lf 14564270217) (lf 1693419988130136120) (lf 15704342629))) (node (node (lf 1122313) (lf 11342766217) (lf 14564368595) (lf 3473751)) (node (lf 3422724115) (lf 12416622771) (lf 53332555702301) (lf 102264782405656)) (node (lf 1269787) (lf 851282596235411612) (lf 15772442795) (lf 16241770610)) (node (lf 35736342732817) (lf 1679437) (lf 745531) (lf 16644014200))) (node (node (lf 11476787339) (lf 11879686315) (lf 118761685827734) (lf 3424615)) (node (lf 117108525703317) (lf 1515577) (lf 1843297) (lf 105563585773596)) (node (lf 120407194820747) (lf 811075) (lf 1892559) (lf 119859250413626)) (node (lf 123708011454623) (lf 1504246261309063182) (lf 3457297) (lf 123708011454623))) (node (node (lf 43432789794827) (lf 62126769446957) (lf 123709622509769) (lf 3375481)) (node (lf 100615582834823) (lf 136901614297241) (lf 133606435250403) (lf 15369224222)) (node (lf 121508719730837) (lf 1035945575865450695) (lf 134156727894194) (lf 1015875)) (node (lf 1368227) (lf 132506252353741) (lf 3326247) (lf 1368227)))) (node (node (node (lf 1543626759) (lf 100617059360903) (lf 120410953375891) (lf 3342661)) (node (lf 114908697059465) (lf 133603213615283) (lf 120960977617098) (lf 123154966773776)) (node (lf 119307280507029) (lf 102816283967642) (lf 108807751456828358694338600) (lf 12483674170)) (node (lf 18144022470673) (lf 50033081294923) (lf 136905574121656) (lf 16644874360))) (node (node (lf 92919001325703) (lf 15637815465) (lf 16443449557) (lf 3375457)) (node (lf 10134659219) (lf 12416622741) (lf 123709890978005) (lf 123155503644696)) (node (lf 85232590957988797898440714) (lf 1441187618913386528) (lf 68727060930667) (lf 105565330604086)) (node (lf 53328528744465) (lf 14027432139) (lf 3162371) (lf 53328528744465))) (node (node (lf 13624500363) (lf 11879686285) (lf 66526426882133) (lf 3309929)) (node (lf 17044108140563) (lf 66524816023607) (lf 1585320401323098144) (lf 128653330300956)) (node (lf 6862900449933387776138) (lf 1745097) (lf 1657386792527921232) (lf 133053390143546)) (node (lf 106113677893777) (lf 62127843434569) (lf 3359007) (lf 106113677893777))) (node (node (lf 96216999387275) (lf 97318524526737) (lf 119311441666201) (lf 3539321)) (node (lf 118209782145171) (lf 106115288604825) (lf 958565) (lf 10604216350)) (node (lf 8117414157133615939724) (lf 4899528713) (lf 68727597867093) (lf 128657222615126)) (node (lf 10773348927599370633250) (lf 123709085524113) (lf 3359031) (lf 10773348927599370633250)))) (node (node (node (lf 13355786375) (lf 3288670247) (lf 1089988771796639890) (lf 3359055)) (node (lf 114910844690577) (lf 6863008549520194945170) (lf 120410617757850) (lf 131951059927056)) (node (lf 101715094446217) (lf 106115557187765) (lf 136905372803273) (lf 14362722390)) (node (lf 35736342749209) (lf 120410416455883) (lf 1024107) (lf 15436054630))) (node (node (lf 110512261177481) (lf 8560118009301034123400) (lf 1761367) (lf 3490145)) (node (lf 14161207443) (lf 1499191) (lf 121510733389981) (lf 133051108442136)) (node (lf 120407194837147) (lf 869298094524989600) (lf 132507057873101) (lf 123157516910646)) (node (lf 88521357631633) (lf 14832771277) (lf 3326211) (lf 88521357631633))) (node (node (lf 112710479093899) (lf 8707709976289488486540) (lf 53332287348761) (lf 3441009)) (node (lf 47830836371475) (lf 106115288719541) (lf 123709890896033) (lf 11678236702)) (node (lf 51129237069845) (lf 1630279) (lf 1657386792259289136) (lf 15369502784)) (node (lf 123705863905425) (lf 53331750395921) (lf 3178789) (lf 123705863905425))) (node (node (lf 96217938911371) (lf 106114751766673) (lf 136903762026649) (lf 3416479)) (node (lf 118209782145159) (lf 7084382990303170461848) (lf 1892455) (lf 12483584058)) (node (lf 1288047087694594070) (lf 14027399367) (lf 136905641320629) (lf 128657491050586)) (node (lf 1417385) (lf 8265082710607389065360) (lf 3522871) (lf 1417385))))) (node (node (node (node (lf 1335431) (lf 1876149) (lf 47834460741651) (lf 3473729)) (node (lf 26940249612303) (lf 132503030800529) (lf 9150593986187843240136) (lf 10939924496)) (node (lf 7896026205551422750854) (lf 103916399648939) (lf 15638257891) (lf 15704342563)) (node (lf 720663361889681550) (lf 15638077641) (lf 66528306077753) (lf 128657893703776))) (node (node (lf 13355901063) (lf 7046897705) (lf 7852433491) (lf 3342675)) (node (lf 7674638256168252850312) (lf 7852204085) (lf 68725987057749) (lf 10939990040)) (node (lf 7969822190145161576596) (lf 106115557138589) (lf 15906726115) (lf 15436464230)) (node (lf 18143888220177) (lf 129207314768011) (lf 942139) (lf 136355548954736))) (node (node (lf 10403029131) (lf 8633859947400709554314) (lf 118761685926086) (lf 3309923)) (node (lf 46732801187861) (lf 101167352135830) (lf 1008927827197264028) (lf 11678220316)) (node (lf 102815008776339) (lf 581699) (lf 1925351) (lf 136351656640566)) (node (lf 123705863954585) (lf 15906480269) (lf 3547567) (lf 123705863954585))) (node (node (lf 918828892453707914) (lf 11745452175) (lf 123709622509781) (lf 3277173)) (node (lf 87421443301511) (lf 136902151184567) (lf 1013430876934635680) (lf 117658348077086)) (node (lf 121508719763613) (lf 118210990497927) (lf 134706483716307) (lf 12885917760)) (node (lf 319523) (lf 123709085573321) (lf 3326245) (lf 319523)))) (node (node (node (lf 89070240874630) (lf 10847144904496058220550) (lf 133605092925651) (lf 3227973)) (node (lf 97316511015053) (lf 30240126951443) (lf 1794139) (lf 105562780467216)) (node (lf 84628054252200188107210760) (lf 103366643826858) (lf 66528037642343) (lf 1015843)) (node (lf 87421510402190) (lf 15638012041) (lf 1693419987324829752) (lf 15705350250))) (node (node (lf 84122371432583) (lf 15637749927) (lf 14832804051) (lf 3490135)) (node (lf 5570224147) (lf 12685058227) (lf 68725987057693) (lf 105563317338136)) (node (lf 17044376608787) (lf 864795044384964764) (lf 129207851638955) (lf 16644423800)) (node (lf 53328528777233) (lf 6241755211) (lf 8389501021) (lf 53328528777233))) (node (node (lf 13624270987) (lf 12684992683) (lf 118211594469526) (lf 3457383)) (node (lf 954862087250813074) (lf 35737953558581) (lf 53332555800657) (lf 119857237147676)) (node (lf 120409073901723) (lf 696397) (lf 1892527) (lf 123157785346106)) (node (lf 88521223381137) (lf 1504246261309030414) (lf 3424537) (lf 88521223381137))) (node (node (lf 9961376916589078724614) (lf 62126769446953) (lf 136904298930391) (lf 3424633)) (node (lf 118207768879239) (lf 106115288703129) (lf 1053968771944571042) (lf 126454441230366)) (node (lf 6936696433977169445004) (lf 1035941177416278150) (lf 134156727763122) (lf 128656685744206)) (node (lf 1400995) (lf 123709085556881) (lf 3277107) (lf 1400995)))) (node (node (node (lf 2617368583) (lf 127005875364007) (lf 133605092909203) (lf 3162443)) (node (lf 114910844559503) (lf 102816619585683) (lf 990912328639266970) (lf 9664503824)) (node (lf 101715631349911) (lf 1548349) (lf 136905372803303) (lf 12886327360)) (node (lf 35736342749213) (lf 58829979639883) (lf 136905573990584) (lf 1015909))) (node (node (lf 110511187370119) (lf 12416524425) (lf 14564368533) (lf 3408225)) (node (lf 10403094675) (lf 16443187381) (lf 123709890977997) (lf 15369175064)) (node (lf 87421711769747) (lf 1441187618644951072) (lf 62129722712109) (lf 113261912113206)) (node (lf 53330676293657) (lf 14832738507) (lf 3187075) (lf 53330676293657))) (node (node (lf 7453250302387237781643) (lf 15906250925) (lf 48934106603545) (lf 3285391)) (node (lf 30238650343447) (lf 31339772715033) (lf 1585320401323032608) (lf 131951865233436)) (node (lf 8043492070650799079562) (lf 1876169) (lf 1657386792527921200) (lf 12483264570)) (node (lf 123705863938193) (lf 62128917192783) (lf 3440927) (lf 123705863938193))) (node (node (lf 87420906365063) (lf 106114751783081) (lf 136903762043033) (lf 3187075)) (node (lf 100615985488007) (lf 136902151184553) (lf 1876195) (lf 1425443)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 68727597867061) (lf 14362312790)) (node (lf 1384611) (lf 132505178546321) (lf 3424567) (lf 1384611)))) (node (node (node (lf 10134610055) (lf 2751782921) (lf 1089990970819895442) (lf 3440975)) (node (lf 6493974569610265067656) (lf 8929043885775664726162) (lf 1810525) (lf 136349106503696)) (node (lf 119309428007061) (lf 106115557187757) (lf 136905372803241) (lf 14631157850)) (node (lf 53328528793625) (lf 129207314784459) (lf 1024091) (lf 131957099724906))) (node (node (lf 900812294115631238) (lf 102816082665643) (lf 1540279456911474758) (lf 3514795)) (node (lf 12013756563) (lf 1396146674501828630) (lf 123709890928797) (lf 136349643374616)) (node (lf 120407060603027) (lf 106115490054320) (lf 130307900154029) (lf 15369420854)) (node (lf 106113677910173) (lf 15906513101) (lf 3350935) (lf 106113677910173))) (node (node (lf 95118293082253) (lf 97318524510375) (lf 66526426882121) (lf 3457393)) (node (lf 47832447049751) (lf 101717107974297) (lf 123709823844560) (lf 100066161770526)) (node (lf 51131384569877) (lf 47834058006599) (lf 132507057856721) (lf 126456722931776)) (node (lf 123708011454617) (lf 62128917192777) (lf 3195173) (lf 123708011454617))) (node (node (lf 113810124955787) (lf 132504104607917) (lf 136904298930377) (lf 3383707)) (node (lf 6715326495144419672198) (lf 9150449853405433594024) (lf 57731273252903) (lf 12886237248)) (node (lf 1288047087694594062) (lf 14564270279) (lf 1117027414004498612) (lf 131956025983066)) (node (lf 1482921) (lf 8855378520966094717072) (lf 3350935) (lf 1482921))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5a3d7c413088d 0xf2a3d8c68904e2 0xe141ad47b387ae 0x1ede3d8855c8f6b) (w 0x17523dcc67f0c95 0x1eee30085d58cfe 0x19fc30047bd82fa 0x18262e386088f7f)) (q (w 0x18143e0c6710cdd 0x1976338865c8f87 0x18e23e2c47506b5 0x1364337c66f0ce2) (w 0x1f2628785888f8f 0x19b23e5c5d50c69 0x19fc31a47cd8cfe 0x1f463dc866c8f9f))) (q (q (w 0x7d430986330bc9 0x170c32747d386a2 0x1f5e11582c68fab 0x19623ecc3b50f69) (w 0x171c2ed47db8cfe 0x176e077844c8b8f 0x1f762d485ab0e99 0x1a523dbc50f0f6d)) (q (w 0x3a3efc1a50342 0x63a3f0c1f10536 0xadc2c147e381f6 0x15543ed864a8fcb) (w 0x67c06b81808fcf 0x1fae156829c8fd3 0x1f623f6c1df09c1 0x126427084e3085a)))) (q (q (q (w 0x11dc2cc47ef8936 0xcd43dd81808fe3 0x1d9c19087568fe7 0x1fde17782088feb) (w 0x13923fcc4830255 0xfa427247fb8902 0x1ff6075818c87d3 0x62a3ffc0eb0311)) (q (w 0x1f400748018106 0x18f2401c7130df6 0x198431048058c7e 0x201e1f984e48c43) (w 0x135a2e0c5c10bed 0x167c3ab45f78f96 0x1c04007474d8e9a 0x2026388800e8e03))) (q (q (w 0x3a37fc6ff001d 0x1bf400747038e06 0x12dc1f3835a8dfb 0x1fde17a87f69017) (w 0xd6a3e2c46b0f89 0x53400743e587ca 0x19fc2fa480d8292 0x1f0e3e1858c901f)) (q (w 0xb04407c80f0c01 0x17162e285fa9023 0x175c2fdc6710c55 0x18a240ac4431027) (w 0x206633688178cfe 0x17042eb481b8886 0x1bee37d800e903b 0x18d240fc2730685))))) (q (q (q (q (w 0x19f433d4821902e 0x8be11782088cf7 0x1fda33ec7bf0c51 0x1efe18f87990e22) (w 0x1c4439882730411 0x9dc39847f78f32 0x18341a847f78fee 0x1e6438882089047)) (q (w 0x7d42df85e68e23 0x179e03e818a8b7f 0x51c412c0e10311 0xcfc126830e904f) (w 0x15f41174829863e 0x7b42cb859909f6 0x20ae27d856c845f 0x53c0c7482d89ee))) (q (q (w 0x7b40f882ca905f 0x52c0a387009063 0x1f40c74833829e 0x63a41bc14b106b) (w 0x5240c448398106 0x20f633f861c9077 0xbe43fc483f8c6a 0x210631085d88ff3)) (q (w 0x9fc1a14843879e 0x10ec0b680d0908b 0x210c0c048478572 0x602424c6dd0e36) (w 0x16b43be484b902a 0x211a3eec7dd0ea2 0x19c430f484d816a 0x21461d28494909f)))) (q (q (q (w 0x214e363831b0e61 0x3a42ac6f9001d 0x13ec2b548319062 0x7b410c485789ee) (w 0xc74149830e8433 0x13e427d85948527 0x38c14b82c690b3 0x216e2e1865e81c7)) (q (w 0x217638e845b0e5d 0x1b443c584a50ef1 0x7f41018300894b 0xe4c201849c90bf) (w 0x218e0dd818890c3 0x21960fe820305fd 0x126424e83b70755 0xe42434c08310cf))) (q (q (w 0xacc196486b8472 0x3e4079800e865b 0xab4159831090db 0x21c633b85b490df) (w 0x17760fa80010bba 0x2439c38d007d 0x1c0a2dac5b70b6a 0x10bc26545b78292)) (q (w 0x21de18b833290eb 0x1afe16982d50d7d 0x187243cc14f0931 0x170c30347db8fb6) (w 0x2f40c445c38cbe 0xccc40782be8cbf 0x21ee0a88498901f 0x185a43ec5730b19)))))) (q (q (q (q (q (w 0x7340c446178cee 0x22060a4880890ff 0xc42405c4b51015 0x137424d487790ee) (w 0x221640b86589107 0xdba3b2c2d90ec9 0x221e227844b06fe 0x1932444c4130939)) (q (w 0x1f5c10c488b8ce2 0x223625b835a8faf 0x113a447c4b70929 0xd6a014c0250052) (w 0x1f3430e48918866 0x224e0a4818e8f9b 0x2256233846d06b5 0x138a44bc369089d))) (q (q (w 0x11fc1ad48998382 0x22760fe83029137 0x160244fc3b70931 0x16062c98599056e) (w 0x1632450c4b51119 0x14342cc48a388c6 0x8e429148a5859a 0x1662453c5930b2e)) (q (w 0xf9c1f24235846a 0xf9e353800e87cb 0x1a9e1a282b30685 0xd4400088710c19) (w 0xa74157834090e3 0x152c27748a98fd6 0xaec2c148ab8a9e 0x16c194816e915b)))) (q (q (q (w 0x112c21784e080b7 0x7de0fb800e915f 0xd0c1a082310601 0x22ce1f9835a9163) (w 0x62a45ac38706b5 0xa6416548b780e6 0x13941de84e09173 0x22f614c83149177)) (q (w 0xd0245fc31f0625 0x1382460c34504a6 0x1252461c4e3070a 0xb4c35448c5885a) (w 0x13dc27748c78e26 0x80401e835a89df 0x13141ac84c6807b 0x131e1f184d8898b))) (q (q (w 0x1c4a464c63f0cc5 0x104c22548cb9172 0x176e3e285da919b 0x1264467c4390ad5) (w 0x12e424c48d18822 0x235622e84d491a7 0x8e62c982390b2d 0x235e227837f0895)) (q (w 0x23660be88130881 0x127c0be87cb09a9 0x104c4448495025a 0x227e44f849c91b7) (w 0x55605f830902a9 0x15c246ec0d902f9 0xfbc27148df8532 0x14c1d548e183c2))))) (q (q (q (q (w 0x602471c499092a 0xcca472c2bf103a 0x1f0c19948e78636 0x13840eb83fe8f87) (w 0x23a61ac835509be 0x134a475c14f0621 0x208426c48ed907e 0x7441a048ef8886)) (q (w 0x1024202887091e3 0x120423d835a880b 0x11e623c889a91e7 0xc3a1f6c3ed1165) (w 0x136244dc2b10576 0xf640bf88b38f96 0x1f1c2c748f580d6 0x2052232c50f08ca))) (q (q (w 0x1f1e46e80d908ba 0x23de34081950d45 0x63247cc7b1066d 0x232431e48fb8386) (w 0x23f614c856c9193 0x23fe28883df0aa9 0x1c7a480c13d0315 0x166c2cf872d0826)) (q (w 0x136441f83ca9207 0x17162e2862e920b 0x207415f462f857e 0x602483c17d103b) (w 0x5f2484c4411026 0x20540be48b39166 0x1b1a485c0df102b 0x13ac280490d8332)))) (q (q (q (w 0x67c354490f8c8e 0x244e2cf87309223 0x1cc230ac61506a1 0x24340be49158b42) (w 0x163a486c12d028a 0x1cac28785010fa2 0x1f3c2fa47d18e4e 0x1f3e3f385008beb)) (q (w 0x15aa2afc55f0b25 0x6dc47745278a4e 0x72c1ff47e781b6 0x245e2a084e109be) (w 0xffa48cc9130e3d 0x150426f84e103ba 0x24760ee84e49237 0x247e320860911cd))) (q (q (w 0x17f2490c1910315 0x9c22545fd8c16 0x152438d4027888e 0x24961b1871a9247) (w 0x246424a84390a4d 0x232426945278a52 0x77c1a049278aaa 0x24ae01880a29253)) (q (w 0xf44496c19109c5 0x19642eb855502fa 0x18a4315867f0ce2 0x9c1b78446925f) (w 0x9ac05286889263 0x21e03480870322 0x137a052c46f114d 0x9410c493388de))))))) (q (q (q (q (q (q (w 0x1f3a10cc2c5058e 0x125438f49358a1a 0xd6c1e183b91226 0x229a1dcc7250a4e) (w 0x221421f45278862 0x248c1eb83630aaa 0x156c04383ce910b 0x18d432c861f09b2)) (q (w 0x18a4315867f0ce2 0x24d2043c3d7087e 0xbec323859909d6 0x15f430982090c66) (w 0x114c45386a906a2 0x21c228845908ba 0x152438d83d706c6 0x1c8c37c86f70e32))) (q (q (w 0x14cc29285610e4a 0x1cac39383b90806 0x24d606f817c810f 0xeb420980870e39) (w 0x14f41e3853f077e 0x244c38f841106b6 0x21e39087250772 0x1cbc42e850f1109)) (q (w 0xd6c29e872b010e 0x1c7c20984110e3a 0x14cc39287211226 0x21e39383b90806) (w 0xd6c1e183bf09bd 0x1b721e3c40f08de 0x168446e8715029e 0x167c38f849b025a)))) (q (q (q (w 0x1aa431586710bae 0x6442288483087e 0xefc39884e309be 0x14a438e84030786) (w 0xd6c23c85268a53 0x152449285288a4f 0x21c1e385270e3a 0xf1e39387250772)) (q (w 0x10c4217855f09bd 0xf1c29e835b08f2 0xf1e04383b90e4a 0x1562294c9030e61) (w 0x1ec431583db0cba 0x77c0ee843f0d12 0x14a438e848b06c6 0x138c26f871b08a2))) (q (q (w 0xee420185330a92 0xf0c1ac872f0a1e 0x77435443bf877e 0x190c33b860c8a53) (w 0xefc043453d86a2 0xefe39383c70e56 0x364099892f087d 0x1aa4363836308c6)) (q (w 0x246c474871b0dba 0x1cac2878549122e 0x1c7c38e872506b6 0x1044207842d085e) (w 0x14cc39283bf06b6 0x1cbc04383b90806 0x21e2a08727078e 0x1102099c50f0a01))))) (q (q (q (q (w 0xd421dcc6390bf6 0x151c04343bf8c1e 0xf1e48886dc810f 0x1be4007886d01ca) (w 0x1b7406988da8a7f 0x1be41b7880d089e 0x1c5a1b7c93108a2 0x35c465455991ce)) (q (w 0x53c36e88db01a6 0xdbc2d080290e2a 0x1aa40d5893108a2 0x1cc42a4893108ee) (w 0xe7c24a84bd0d8e 0xd6c489871f113e 0x1524498436f8e4a 0xdbc390846f0abf))) (q (q (w 0x183601780a086df 0x37c48681990bed 0x168438a814f0dba 0x1b1c2a4871b07ae) (w 0xe7c24a849f097a 0xd6c2cf871f113e 0x1c4c38e872b0e4a 0x190e1cf888e8c1f)) (q (w 0x1c8432ec59f0e3e 0x1c941ad860f0cef 0x243a307c73106de 0x10142dd85110c66) (w 0xe6420480150002 0x1ecc1e7843f0886 0x19fc328861d0c52 0x134c31e86350c7e)))) (q (q (q (w 0xb1a1ccc3d706c6 0x1f1c35482ed01da 0x53c00786dd0332 0x1c540a981510532) (w 0x4b438e86f90b42 0xd8c392835b113e 0x12f436385490e36 0x167c38f839f092a)) (q (w 0xdbc38e872506b6 0x1b721b7c60f0e4e 0xdbc33b440580d6 0xdbe398872506b6) (w 0x1026221882109a5 0xd84288c61306a1 0x13a42f285010c66 0x15dc110856b03ea))) (q (q (w 0x163c2ae85730aea 0x19cc32886630f92 0x134c29d863d0c7e 0x8861eb850f124e) (w 0x128438f839f0929 0x24c42288221093e 0x1c6439085490e36 0xeb439387230dee)) (q (w 0x1cbc395872506b6 0xb6c354436186de 0x15c415885828aef 0x19741b0460f8ad6) (w 0x22ea1b0c72506b6 0x21741104613839a 0x12dc2a487210e36 0x1c7c1cf8495093e)))))) (q (q (q (q (q (w 0x1bdc38c83610b3e 0xd6c1d687270e46 0xdbc397872b0e4a 0xb6c0d483328443) (w 0x886110873086c3 0x13521b7c66f0b11 0x11bc498463d8332 0xf3441f84d68c7f)) (q (w 0x88232ec06b0ca3 0x11a42af42218a82 0x19fc30e87b28ce7 0x134c1cc8635072a) (w 0xf5c22887310942 0x1c6c39588a706c6 0x1bdc38c85490a82 0x14942b087250e46))) (q (q (w 0x1c8438e857b0e4e 0x11e42a088a6872b 0xd643928673072a 0x12521cac2210af6) (w 0x150429588a70866 0x18760a9849c8733 0x1c941ca83990e3d 0xe56110857b0ad6)) (q (w 0xafa1ccc8ed0f65 0x1504395467381be 0x1ecc3e687c88cef 0x1c7442e83630cee) (w 0xe4c1d1871b1262 0x1cbc489871f092a 0x10d42b98727072a 0x162237cc2210872)))) (q (q (q (w 0x143c23180d91036 0x1cac35486dd06c6 0x150448d89170e36 0x1c842af871d0a92) (w 0xe5439783590df2 0x10e421a85730e4e 0x167c38f455f8442 0x15ac29584950df3)) (q (w 0x157c11087310866 0x21741eb84d28f8f 0x125424f84b50e42 0x19fc31a89130e3e) (w 0x143c1b185010c96 0x1c6c498872b0e3a 0x1c9c2a485410a56 0x13a41ca872f0442))) (q (q (w 0x8863e3855f0ad6 0x1caa1cac91f09a9 0x1932099c7270266 0x1cac09987b3109e) (w 0x193619083108abf 0xf5c1cc47c78276 0xe8c24f871b06c6 0xe6624e84990726)) (q (w 0x1eca1d1c0bb0311 0x151c11047cd86c6 0x1cc420886f88443 0x12dc37c480d8442) (w 0x1c94406835b0e62 0xfbc0ef87b69037 0x137c27086a907a2 0x18b421f845108c6))))) (q (q (q (q (w 0x193c33f86610cb2 0x1c741b181330c96 0xd6c40d89190826 0x1c6c3938403101a) (w 0x1c9411084e90a92 0x5f2325c5410e56 0x1b7436380d90326 0x168438a814f028a)) (q (w 0x12dc24d812d0c9f 0x18ac33885d70df2 0x1c743548363087e 0x29429384510906) (w 0x1cc4325872f114e 0x100c39285670a56 0x152438d87270442 0x206421f40a58a82))) (q (q (w 0x159e48a87148a4f 0x210c0bf464b861a 0x53c2b3480d80d6 0x644344880d0dba) (w 0x137c27083d107de 0x4b425b872706c6 0x1cc432786a89037 0x175c3e4872f0906)) (q (w 0x18ac33f86710cda 0x206c228843f0c52 0x4b4325856d0ae6 0xe7c25b85310936) (w 0x104438e835b06c6 0x21c39289190826 0x1c6c39382210806 0x2942a0872b0a92)))) (q (q (q (w 0x2960f984ee810f 0x91a14fc1f1053d 0x7b410d424783de 0x13be27d857e8437) (w 0x1f9214ec1f10539 0x13ec2c1457f89f6 0x148e27c85228b07 0x22aa314c1f10fd5)) (q (w 0x10e4456462b83e6 0x13d627a85788c97 0x14521a4c3490735 0x7a4148439b89e6) (w 0x8360f3820c8523 0x83a205c34b0815 0x7ac275420f83ce 0x13ce0ef87f889d7))) (q (q (w 0x23a228ac1f11151 0x11743f34579897e 0x16ee2dd80008c9f 0x22dec5bd0001) (w 0x177c0fa40018b72 0x177e2f081f48b73 0x7d22f0c5e303e9 0x17cc15541f58bca)) (q (w 0xd4630883508557 0xaaa2e7c6710b9d 0x19842e642ab8ce2 0x174630585d08b9b) (w 0x19122dcc6790b71 0x19ac2f545e38cd6 0x633580008bcb 0xefa2efc66b0bbd)))))))) (q (q (q (q (q (q (q (w 0x195c2f043bf8cd6 0xd4632b83508bc3 0x16ea2e5c6330b95 0x18cc28845bb8c66) (w 0x17ae2ff85ec8a23 0x3a2dec5ff0b79 0x7ec00741ed83da 0x7ce0f9800e83f7)) (q (w 0x3a0f7c1ef001d 0x7e400741f183e2 0x17b636d800e83f3 0x3a2f9c70d001d) (w 0x1c2400745ff8d8a 0x3e343800e8c17 0x822003c0070411 0x34104400b8016))) (q (q (w 0x13c41a684ea801b 0xd3627b862a8413 0x23d2275c4fb0c95 0x115428844f18346) (w 0x149c3e4445588be 0x21e2a3808688bf 0x149e005800703e1 0x91a308c2db066d)) (q (w 0x93c123462b80a2 0x191618a83110c67 0x1cc22f8c5bb0be1 0x1102325c7290b3a) (w 0x192a32bc58d1032 0x10bc4674087810e 0x15b421885708cc3 0x19ae420817e8863)))) (q (q (q (w 0x19c63d888530669 0x156a33cc3290685 0xae4067467f90b6 0x6240b88175016a) (w 0x19262de8648816b 0x13041f781d709c5 0x1b1602682468d0f 0x2c006800710a9)) (q (w 0x19ae33583cc8db7 0x66c384c06b07b6 0x1c6e2ce87288e1b 0x1252114c2290589) (w 0x12dc4998413076a 0x1f9e06c88d88fcb 0xf2a3f5c1951019 0x150439447f986ba))) (q (q (w 0x206e2a387289033 0x1b6a32bc0db0cad 0x208639282f105ee 0xcfa3fcc7f9088d) (w 0x34c2264841859a 0x213e06d84409087 0x195a436c5330aa9 0x144432a465785b2)) (q (w 0x3640cd89088cab 0x151c393488588c6 0x22a603b818c911f 0x1cc2455c14f0935) (w 0x21c456c72d0b36 0x9c05c88549197 0x126402988cf8896 0x1ac44248d9892a))))) (q (q (q (q (w 0x77c0e686a90dba 0x1a4069818c91b7 0xd14135855c91d3 0x19b42c782cd0b0e) (w 0x161e33685890cb2 0x110a476c3170681 0x1252474c3cf11d2 0x184435448f58726)) (q (w 0x7640e987170f62 0x113a308c1d70322 0x1c9436d49098046 0x24361b1888e8db7) (w 0x243e17a82ef0db5 0x13d2276c4ed0c1d 0xa9e2c4858f054e 0xf2c02180150b79))) (q (q (w 0x2bc2054911879e 0x189a48bc43f0886 0x110c057840b1222 0xdc41a840af887e) (w 0x245c20186250442 0x1cb438c8723087e 0xd6c20882208c4f 0x7541a149178e4a)) (q (w 0x247e193800a9237 0xd12492c0ef089d 0x10c1a442898512 0x282497c3cf0796) (w 0x3bc1e349378776 0x23621e3c53f01f2 0x50c265453f8826 0x150405248d99112)))) (q (q (q (w 0x88249dc5431273 0x13b639284ed06aa 0xe9c1a9835511b1 0x222246cc4130442) (w 0x1b42de493d8286 0xd7c2e3861502fe 0x22cc482864101ba 0x12b40cc801109b2)) (q (w 0x1b1c36e88550952 0x4b40a2814f02a2 0x125424c8393074e 0x1bdc38c8723093e) (w 0x1cb42d1881a80db 0xd7e2d1881881bb 0x1f0421f85650f91 0x159631a8639102e))) (q (q (w 0x18b42b187d50265 0x1b4201843f08be 0x1cac1eb856509a6 0x374393836306be) (w 0x1c5442e871d0e5e 0x1cb42d187290b4e 0x376488861a80db 0x192a1afc3b909a9)) (q (w 0xd542c143b98a8e 0x294297889b0442 0x117e14c88df0ade 0x66422f890b0e25) (w 0x5140a786c70dba 0xd8c24c8495025a 0x1b41dc85670e4e 0x1f2222fc71d10ba)))))) (q (q (q (q (q (w 0x1f04057843f084e 0x18d431c883d102e 0x109e1b183d709a6 0x132c27581450621) (w 0xa641a983550ade 0x168439487150442 0x19da2b1c7310b3a 0xee4393849f084e)) (q (w 0x1c7442e848f0ac2 0x1ca438c86f70e5e 0x1cc422f806d0b3a 0x159615d858288bf) (w 0x1b1c36e84af0c79 0x19da2b3c145029e 0x188424d83930f9a 0x159c2ce87290c5a))) (q (q (w 0x18e439885a10e2a 0x117c201843f0bf6 0x1c741dc872706c6 0x167440c445f90ba) (w 0x1cac31ec7310acf 0x1c9c22f849f084e 0x123c03685610772 0x1c7439786f70e32)) (q (w 0x113a036c91910ba 0x2414459835d01a6 0xe4c36386dd0332 0x12540968145029e) (w 0xabc14f43b98932 0x1b72213c3150626 0x21541eb80f91166 0x34c05c83c70e56)))) (q (q (q (w 0x8841bf844f0a82 0x4b422885ab0e52 0xee41eb867688bf 0x192c209853f08a2) (w 0x1254029845f0e2a 0x22b4209853f0932 0x17dc0be405380da 0xd9c3f083148773)) (q (w 0x1aa416c846488bf 0x111c2278475078e 0x22241c9855f06ba 0x183c26584e9028a) (w 0x23641a983550e4e 0x1c4c39482210a8e 0x1c9439885630b3a 0xf5c20984cd0e5e))) (q (q (w 0x1c54456863d0e56 0x24640368053122a 0x126c060841c80a7 0xf1e1f684e280db) (w 0x1c5a1f6c403087d 0x214c1b0455f8ce2 0x6b42af43618d8e 0x157e34486c70e2e)) (q (w 0x1c5c2af83610a51 0x18241b045298c22 0x12042c786a90cea 0x170c3db436188a2) (w 0x158e1e883f50abe 0x1394240857706c1 0x151c393850f0ac6 0x21c39788c30972))))) (q (q (q (q (w 0xfb21b0c7170e56 0x13a4336860f102e 0x143c39287d10b1e 0xfb6397872b0e4e) (w 0x1ca42cf83610e3d 0x1cc42cd872d0b3a 0xd8631e80530e42 0xd04094884d0255)) (q (w 0x53c3f586dc8ac7 0x9041894577825a 0x243c2b145c3863e 0xf3c47484048c23) (w 0x118c2c3883d102e 0x15dc2e186110d52 0xf441fa83890d12 0x12e4363872f09ca))) (q (q (w 0x101602987211186 0xc7414c82290db5 0xd041a288c10e26 0x1cbc1f682cd05b2) (w 0x101422884810d52 0x151c39383630a1e 0x1ca438e872f06c2 0x1c7c2d087150b3a)) (q (w 0x1cb404383550b3e 0x14c39087310b36 0x1552114c63d0e56 0x1f221b0c3d30a72) (w 0xd8422a86270aea 0x143c09982090c8e 0x216c2a3872706c6 0x181c40b87b90f82)))) (q (q (q (w 0x1c8c29486010c0a 0x167c38e872f0e32 0x1cc42cd859d0e52 0x18f439580530e42) (w 0x13b439343ed8452 0x236c424840306c6 0x1a2406c806b07b6 0x77c0f086dd0d52)) (q (w 0x8a40c883ed039a 0x1cb4394863d0e56 0xf2438e859b0b3a 0x1cc402987210e5e) (w 0x137c1f988ca8453 0xfce29f86f887db 0x11b41be8903088d 0x11b439884e5010e))) (q (q (w 0x1c8411488ad010e 0x54c467440580a6 0x111c1b2893888ab 0xd5439284130c1e) (w 0x8a4456808708da 0x1cc437c80530e42 0xd741b2813289db 0x104c307844709d2)) (q (w 0x4ce1aa872f0e4a 0x14a430087b90df2 0x11b420284ed0e56 0x1cc439788ad010e) (w 0x13b602987210452 0xfce043846d07e5 0x175c44585410265 0xd9406980a50302))))))) (q (q (q (q (q (q (w 0x104c30784470896 0x1a2403583f30992 0x7640e681e10dba 0xd5423684050322) (w 0x13b4456808706a6 0x1c8439287310452 0xeac24d405380a6 0x8a614c82c48267)) (q (w 0xd9625e84bb06b5 0x24bc1f9c6171045 0x11641b183af080b 0x10a621483d70f9a) (w 0xe6a25dc2f90ac5 0x1174354439b8caa 0x215407980e10e3a 0x6240c5801f00e6))) (q (q (w 0x11a41ad44ed8d12 0x114c269452988e6 0x11f41ad4575894e 0xbe41a2447d890a) (w 0x10cc1de87b48b0f 0xe4c24887f88c23 0x1b603684948923 0xe6a30bc2f90b31)) (q (w 0x15542ad837b044a 0xdee09f8498844b 0x143428e85550e55 0x67c06c88ee8737) (w 0xd541c385808a3b 0x18f62de861a8b03 0x1c5a276c4ed0db9 0xe04223464b91f2)))) (q (q (q (w 0x15c232ac4130442 0x35c0be46718832 0x1be614c83108ceb 0x104c23982210e35) (w 0x22b42cf871f00a6 0x1b740a783988e4b 0x88424286a90a3a 0x23fc1f9439988a2)) (q (w 0x15d41d785af125e 0x216c31c87cd09a6 0x10fc31685fb0c42 0x168438a83990806) (w 0x1c8438c872307ae 0x14942cf871f08a2 0x14c2a3872706c6 0xe66392871d115a))) (q (q (w 0xebe2be82950add 0x2ba1ccc3990ced 0xe6438d43f38aea 0x51427643998e62) (w 0x186422c83be890b 0x1494486892f0c4e 0xefe2b087190e46 0x24341df84cf0c4d)) (q (w 0x101c06e43bf8ac2 0x205c313892f087e 0x249c31a8539107a 0x1bdc38c84d30812) (w 0x1ba06ec3d70e52 0x172c00b81b9034a 0x2014323850309ae 0x196433182090f72))))) (q (q (q (q (w 0x101429c83610f9e 0x1c8c3e683cf0086 0x114c22c83d70e32 0x822037c36301ba) (w 0x196428083610a7a 0x13b630f883d1116 0x15cc0c888ed0b65 0x201433d859709ae)) (q (w 0x1c5c331865b05f2 0x1014037853906c2 0x114c22e86a909da 0x1c9c1b180dd08b2) (w 0x1c6439183d70a8e 0x1c7428687310ac2 0x1be394871f0caa 0x205c402842907e5))) (q (q (w 0x155432c8663107a 0x1bc39385af06c6 0x1504395854707ae 0x1c8c28686550e3a) (w 0x1c7c2b086f70e32 0x1be398859d0e52 0x22242b8852f08bd 0x88422388cf0fc2)) (q (w 0x14fc20988d9004e 0x101c31e834881bb 0x10fc0218015069e 0x205c3d983cf015e) (w 0x134c2048635107a 0x17c04f401587ae 0x1b6c429803b039e 0xbe417d87170f62)))) (q (q (q (w 0x15f42d9859904d6 0x19ec2ad85930ae6 0x1cc431d863710b6 0x1b740a2818a8443) (w 0x6440d881a50d8e 0x245c11084d68693 0x1a41d685390692 0xf5c39183cf080a)) (q (w 0x185c38b845308b2 0x243400a845d0d52 0x1c7438c86f70ac2 0x1ca42d0871501ba) (w 0x1bc38f87310b3a 0x22b41cc87211226 0x1214363422180a6 0x6440d881b9034a))) (q (q (w 0x884310863b09ae 0x117435486170e2e 0x1bdc38c83d7002a 0x37438e890d0ac2) (w 0x1ca438f85a10e2a 0x244c03787310b3a 0x22b402987210732 0x1cc42ce87290cee)) (q (w 0x101447f888e802b 0x1c64391862110b6 0x1c4a06ec3d70e52 0x16fc16682cf0452) (w 0x141413683330416 0x89410487170a26 0x191c30b85550ab6 0x1444354888b0cb2)))))) (q (q (q (q (q (w 0x134430f883d0c2a 0x189c1df845908ba 0xf5c06e86070c5a 0x161437b87190e46) (w 0x16c42d087150ac2 0x243425584a70b5e 0x5424f853f0e3a 0x1cc42ce87290e3e)) (q (w 0x1c841cc891300de 0x1ca433b88ad00a6 0x1b6a00ac7310b3a 0x14c42b68241055a) (w 0xf2c280839309d2 0x1a22037c83d0f72 0x20840f085c30aee 0x1bc42d886c81bb))) (q (q (w 0x1c5c47386010c0e 0x11fc2cb82cd01ba 0x14c00a88ad010e 0x13a4298406f8322) (w 0x1ee41e585010726 0xc7c19f4221907a 0x86614c8218844b 0x157c47381dd118d)) (q (w 0x157413582250e2e 0x64439886010cb2 0x18242af43498d8e 0xe6c11280a30cca) (w 0x14cc12b825b00d2 0xd2441e8221079e 0x164436d82410432 0x1434398806f0afa)))) (q (q (q (w 0xd8c2728521071e 0x146439386550e3a 0xe1c26f84b90d8e 0x14c456808708fe) (w 0x115c438406f802a 0x140c020812f002e 0x1ee446e81810886 0x88606c85d5102e)) (q (w 0x239c1668219118d 0x1b7435482210c02 0x7840e581dd0e2e 0x1bc1e983db0d12) (w 0x64425c83630d8e 0x195427284df0e3a 0x168438f87290e2a 0xe1c393859f0b3a))) (q (q (w 0x1c8c28685190a42 0x11fc1b886f70e32 0x14c00a88ad010e 0x1154444406f8e62) (w 0x239c300883d0922 0x139406e81910e2e 0x12e41ae837d0d8e 0x11fc209853f0f5e)) (q (w 0xaaa10cc2cd010e 0x8342de80c7051e 0x141428980170bbe 0x178c2f282090a02) (w 0x24bc20286190c36 0x19ec2d985390a76 0x214c47386030c0a 0x12e436380dd0e2e))))) (q (q (q (q (w 0x1c8c27284df0322 0xdc42b086f70e32 0x1c9c16685930ae6 0xf3c02187b90a8e) (w 0x1c74486883d0796 0x1c7c2d087150432 0x21c23f85990b3e 0x16743948053002a)) (q (w 0x10e456806f0e62 0x1b740a788830315 0x10c1fa868900d6 0xf2c1e7839300d2) (w 0x86438e890d107a 0x167c38f85a10e2a 0x54043847f0b32 0x1cc42ce872900a6))) (q (q (w 0x1562021c8ad00de 0x64425c86c701ba 0x31e16684e509be 0x157c2bb85c31041) (w 0x192a06ec6890d8e 0x1384106c19103b2 0x31c1fa80dd0972 0x1c7448680430c02)) (q (w 0x1bc2cc82cd0432 0x14c456808708fe 0x168438a859d0e52 0x54398859f0e3e) (w 0x10409786488087 0x6040be80170412 0xd7406985030a02 0x158420987af0896)))) (q (q (q (w 0x1c744868220818f 0x19ec2d98553018e 0x180430185d50f72 0x1aa438b885311ce) (w 0x7740f086c70dba 0x1a240c884b90396 0xf4c1ed84e509be 0x151c393804307a2)) (q (w 0x167c2ce871f0e52 0x164c2cc8573059a 0x1bdc38c872300de 0x22b4043847f06e2) (w 0x10e3988053002a 0x1cc402185670e55 0x13841fa820c8087 0x1ec433f406f89be))) (q (q (w 0x1bc1fa81d90c0e 0xfb2037c4df09c2 0x1012063c08708fe 0x180425884b3107a) (w 0x1c5403780dd0d8e 0x149448685a10b5e 0x1cc41b887190e46 0xf4429f871d091e)) (q (w 0xe1c2cc82cd07ea 0x31c395891909be 0x21c23f8043093e 0x1c6c02988ad002a) (w 0x213a00ac9230e62 0xe1c2c9404388ba 0x1be33784d480a7 0x21e136826f0b7d))))))))) (q (q (q (q (q (q (q (q (w 0x1c6a063c0df0301 0x224200ac731002a 0x15ec2b540dd876e 0x10640a8849c8413) (w 0x86620b844a841b 0x8861a98359090d 0x15ba120c1bf0685 0xa6c18a42578ae6)) (q (w 0x9b6049803e84b7 0x1362137c41906f5 0x23242ae428f86de 0x622155c3e3098e) (w 0xbdc2cc434981e2 0x9405e81ec869f 0xdbe07c818e86c3 0x1bea1b8c07b0e25))) (q (q (w 0x53c39d437b826e 0xe3e2d0859f0e66 0x1d1a1cac4af0729 0x91418a42db85b6) (w 0xdee09c837a8733 0xd6a1cdc5a10e65 0xc521dbc4c1097e 0x1bea1dfc313055e)) (q (w 0xfb639f800d0016 0xfb21f9c1450625 0x10b42b543ed800e 0x3840c74405886a) (w 0x10cc44644078292 0x10a606c884a8813 0x4ec22ac1c10315 0x121614a830e88bf)))) (q (q (q (w 0x121e24483550919 0x138a1f6c73f07d9 0xbd41a2448987d6 0xd02248c283091b) (w 0x19e2253c32705de 0x9ec38944ab84fa 0x12ce14d83108963 0x1346194832707d9)) (q (w 0x134e0ba80b702ed 0x13a637d87e10ce1 0x13b614a857d0ad9 0x192280c1c90689) (w 0x140e0b8817304b2 0x144617782f507d9 0x7c2289c1af0d85 0x126228cc0bb003e))) (q (q (w 0x224a292c35b0866 0xabc197452f81e6 0xcda299c2530a63 0x2ec0f845399022) (w 0x14f6079883a8a77 0x15c229fc4130ae1 0xac6209856b0562 0x104c158829d0ae1)) (q (w 0x109e1218426853b 0x112c44f837f0a49 0xb4c29c4525889e 0x15060a685b68a73) (w 0xf9a2a9c0f30311 0x62a2acc6b101e6 0x21643ca455f829a 0xacc19c82fc8acf))))) (q (q (q (q (w 0x18ca17ec5970472 0x63a19cc311009a 0x126a2bac149017a 0x15de30e841d085e) (w 0x40e00180090205 0x20322c8c4bf07c9 0xd8c1e745af87b6 0x15761ed855c8b63)) (q (w 0x522d9c2450029 0x37c22045b78a96 0x1b8c0d1868e8b7f 0x12bc26a45c38eb6) (w 0x177e06f88e48b97 0x178e13b8273000d 0x179613b82730a4d 0x632301c14f0629))) (q (q (w 0x2092302c0e70102 0x153c10d46078292 0x90c0f7421b84d2 0x17b230dc3130c33) (w 0x3437680070016 0x10c42bf46278dda 0x20437f46338ada 0x1f404081fa8c6f)) (q (w 0x18de03e863683f7 0x22a2037c06f0b19 0xdc09241c38386 0x18e6040818e806f) (w 0x18ee118822b04d1 0xf8e1ec83e30ee1 0x128625084a30db1 0x221a251c34d0ad9)))) (q (q (q (w 0x154a31ec54f0aa2 0xf040bb4647826e 0x221a324c4c109c6 0x18ec10d464b882e) (w 0x154e0a385528cab 0x20403d807d001d 0x198e07c86388cb7 0x7bc20a88690a5d)) (q (w 0x914121814f0cc6 0x199610a82ca8a5f 0x19be17882f7000d 0x20c2338c0c30629) (w 0x19de07d807300ee 0x128436784af0f05 0x62c02683128943 0x22ec26446798296))) (q (q (w 0x1464188467b89c2 0xd8c39b45198316 0x1a261b187408cff 0x48a28cc6790a31) (w 0x197c43346798466 0xd54264465f8012 0x128425244c986a6 0x132626488c2894b)) (q (w 0x3fa363c2f70689 0x9a236dc44b004e 0x9e410986f780f2 0xfbc1fa835a8e2b) (w 0x167c45086e88e2f 0xd6a38dc6ed0dea 0x152c36e43f787ee 0x51424c46dd8de2)))))) (q (q (q (q (q (w 0x195e23186568e3f 0x1c8637085a10de9 0x125a391c3970f49 0x24c224bc4b70742) (w 0x1ae2392c4470702 0x189a393c78708ba 0x201a394c329064e 0x19d2395c35311e6)) (q (w 0x3430546758326 0xbc43c7866f0016 0xe042cc472f85ee 0xd8c4774795888e) (w 0x127c24c84a48f63 0x1a140dc86ea894b 0x9fc1f647b58fbe 0xa0c1f6427f850a))) (q (q (w 0x12e43f7428584fa 0x1ee644a84e48f6f 0x1bea204c46d0811 0x14423e4c0e101ce) (w 0x1ed42e142e585ca 0x129e0e884a68a23 0x1f222e1c1db0921 0x3429347b581d2)) (q (w 0x70e07381c28a4f 0x1e52332c0fd0cc9 0x215c307479588e6 0x147622e851c8c1f) (w 0x41232fc1490cbd 0x109a080c101000a 0xc742c141058012 0x1e2c0cc86d8884f)))) (q (q (q (w 0x10c42c1856c8f93 0x1f3e00f89088f9b 0x1a823e8c54b0e25 0x1e723eac77307b2) (w 0xb223efc77306c6 0x4dc1a442c9803e 0x1fae0d586cc8693 0x1fe63ce850f0f59)) (q (w 0x201603e81390315 0x143e3cd850f0f45 0xc42403c0b901fd 0xa6431948118172) (w 0x2c00681f28c67 0x7b227bc4f7000e 0x9cc1124819801a 0xa4c12f833e844b))) (q (q (w 0x9dc19f425f863a 0x153c052429385ee 0x2086209856a9037 0x16f2418c413004d) (w 0x126a41dc131025e 0xe9c30e4849828a 0x213614c830e9097 0xa641148025058d)) (q (w 0x15b615b856c909f 0x112c227837f1121 0xb2601082c886ff 0x214e1c383850b31) (w 0x1b9242ac0b90629 0xd8c05746e586c6 0x1bd42ce86dc815f 0x138411985628dbb))))) (q (q (q (q (w 0xd1242cc1df068a 0x222242ec2f503be 0x1562434c05100aa 0xf9a2acc43d01f2) (w 0x1c35b800b001a 0x1c305486d8d6e 0x21c63c7800d0016 0x220e006800703dd)) (q (w 0xb9c17184f70f99 0x222e2a28014910f 0x1ac606f80d70d61 0x2c00680070e05) (w 0x17fc0d7800e911b 0x6bc0d58680911f 0x5cc02380649127 0x36439c406582ee))) (q (q (w 0x1a52358c6b10d56 0x3a39cc19b033e 0x1e1444648ad8016 0x149620985248f0b) (w 0xe061c0838b0f5d 0xe2e1be83850f5d 0x2ec0f883a50e49 0x20c43d7856f0a12)) (q (w 0xd6c06e84390cc2 0x227c29288890702 0xb021c0c4130932 0x7241a1450981be) (w 0x1c9600f81888393 0x2236169819d0665 0xfa463c51b069d 0x164a01fc389012a)))) (q (q (q (w 0xa2a04ac4fb09f2 0x9ec1a1428b8462 0x232614c856e89f7 0x91a465c0bb0895) (w 0xd0a296c34d0a5a 0x71c3fd48cf84fa 0x2276101889c8ff7 0x62246cc1cd0315)) (q (w 0x236e09d85198a32 0x2092472c05902dd 0x106443d4825826e 0x23a603d818a90f7) (w 0x165a45bc139116d 0x12fc38b48ed8906 0x23cc47cc4e509c2 0x9c42ae48ff8d0e))) (q (q (w 0x15c4218841a8abb 0x10c610582688837 0xbc62be82f10b2d 0x5ba481c27b1235) (w 0x23cc270490984aa 0x138c23d8716921b 0xbbc494490f89c2 0x12360e2848c9223)) (q (w 0x11e2489c47909c9 0x245627184e50982 0x1b9a48bc1db014d 0x78424446e78d62) (w 0x246617c88ec8913 0x13d21f8c3f107ed 0xfde2c5858f0856 0xabe15782b30589))))))) (q (q (q (q (q (q (w 0x243a215c47909c1 0x167c3be44f583ba 0x17c4148458b8b3a 0xc54127832e8be3) (w 0x174c09a490f8622 0xd2c22241358002 0x2c42f84347868e 0x207449a41e983d2)) (q (w 0x166c3d0434b81be 0x14842cc45d38b3a 0x1a441eb869c8be3 0x16743c343e387c6) (w 0x20762ce87488d23 0xb6e35f82db0d55 0x1d9635f87650d5d 0x10f435880db0d49))) (q (q (w 0x220e00588829237 0x16962d285a90f41 0xa0614082870a4d 0x1a2a143c2a503d1) (w 0x185234fc69f05aa 0x239a3d0c4ad0952 0x16843c147bb8f76 0x145e28b85989247)) (q (w 0x16943be85a30f01 0x1c00688ac8b4b 0x1ea42d087528f03 0x249e0308170915b) (w 0x282491c5ad1245 0xf14050492980b2 0x6c40dc8682925f 0x24fe2be85969273)))) (q (q (q (w 0x205c057494185e6 0x16743cf40af907a 0x16a43d249438f52 0x4922c5c58b0f06) (w 0x1dfa4a2c4330876 0x14122d4c79f0b52 0xa54188450586c6 0x39c03b81848eff)) (q (w 0x251e3088170830b 0x17fa4a4c0cd0255 0x252e0058007001a 0x2c003800d0be5) (w 0x253e0cc86cc929b 0x1e924a8c24d1105 0x68c34145a38b46 0x76c1a149538332))) (q (q (w 0x255e293841a92ab 0x1d5a4acc5a10ea1 0x1bd24adc5ab0b3a 0x16ac3a147c98f92) (w 0x167437a495d8e66 0x76c144495f8de2 0x254c28986848513 0x1d36491874c8a27)) (q (w 0x248e37085ad0dd1 0x1eaa384c3930e11 0x1d524b0c5a70b42 0x1d564b087570b36) (w 0x233a3abc1950da1 0x67c35748cf863e 0x6dc3524961834a 0x16b43994963834a))))) (q (q (q (q (w 0x13dc4ab47338e76 0x1c3804957801a 0x21b24b2c00d0016 0x68c0cf868104fa) (w 0x67c0cc86a292cf 0x1a940d586c292d3 0x1e4c4a6496992d2 0x1dee3bd89648f27)) (q (w 0x1e0213ec27d0391 0x6d4341494d8d32 0x252a449c8930d46 0x1dda4b2c86d0356) (w 0x1b1a4b5c6c108ba 0x1a924b6c28303aa 0x1a024b7c1a3036a 0x25be4b78685033e))) (q (q (w 0x259443681ab0da5 0x25c62b3852692cb 0x22e24acc95b12b1 0x168c3d54973803e) (w 0x25643d245a38ba6 0x101430745d392b6 0xca419d89088f57 0x7560ea84aa8677)) (q (w 0x247a255c2dd110d 0x1c40c48878652 0x129c3c048198016 0x1a660d189530d32) (w 0xcf23c0c6d31295 0x1dd2484c32103a2 0x1cc2af47278e4e 0x19dc07d818c8abf)))) (q (q (q (w 0x53442b85248cef 0xca442248578826 0xfe00d803e908b 0xe022acc0eb0ab1) (w 0xaf448d438189f2 0x22de0de88b689f3 0x2162408c0bb1021 0x259c4b0485985ea)) (q (w 0x16061ab85809237 0x240247fc1cf11fd 0xd5c395491f837e 0x16061c285808e57) (w 0xe5212fc2dd04bd 0x3c40f743958362 0xd6409940f181ee 0x4ce433841d085e))) (q (q (w 0x1bba1c8c35d0721 0x167434d441d8dca 0x1a4a4a5c6a10dcb 0x16c2349c68d0b5a) (w 0xc7c13e49538c42 0x25660cd868284fb 0x1b6247bc8f70d49 0x1b5a4adc6f50326)) (q (w 0xfca4b3c6f30326 0x23cc27243f38642 0x23dc0c9895892eb 0x138423d83c692b3) (w 0x25de1ed85b0878f 0x12aa1a3c3470ed1 0x118c35c44ab863e 0x9dc00a47698eea)))))) (q (q (q (q (q (w 0x25ee2db85a292f3 0x524bec54b0b45 0x1d5c375497f8a9e 0x8a2289c5130d2a) (w 0xd3431987cd04be 0x174a3abc299002a 0x116c3bb49818a96 0x260400a49838f16)) (q (w 0x1d5e4bd8757130b 0x1aea40fc329103d 0xd74421496792ce 0x25ee14c85a29087) (w 0x11b4264838b09c9 0x190c44a89308993 0x104c24a49878826 0x1c5c44a88ae9313))) (q (q (w 0x69c34248af87de 0x23de4ac88f70d86 0x23ba3a9c5a70ea5 0x262e1b1895987ae) (w 0x1b8a4c6c2770689 0x1a3a4c7c96112c6 0x5940514991836a 0x6e432d4165814e)) (q (w 0x6dc35646378c6e 0x99444d465b8e96 0x128c31987cd0452 0x22e2319c299069a) (w 0x23ea3ebc2990fae 0x73c472489b80f6 0x100c24f835e91cb 0x1aba1afc49d0936)))) (q (q (q (w 0x16b438048fb9322 0x253c37147018dfa 0x16962a585a4929f 0xc524c8c1cf02dd) (w 0x1d624c9c1f103de 0x237a4cac74b0b5a 0x6943614997869a 0x48a4a7c94f0362)) (q (w 0x17b2439c12710e6 0x26524ccc6ff034a 0x1f43f1499b834a 0x1e8c2ce87ac8fc7) (w 0x241d38576933b 0x20d441c83aa8aef 0x2fc06085709073 0x182c2d586fc8183))) (q (q (w 0x6e40db8680933f 0x248e4cd89229343 0x1a3a4cdc1b10bfd 0x24e649c86cd035e) (w 0x12524d1c2430629 0x16041ff49a58742 0xe840a9849a8b03 0x26964d288e2934f)) (q (w 0x146227cc4f90dcd 0x6b434046e7829e 0x22a607c88a89353 0x238a297c52f0629) (w 0x1a0a4d5c3590822 0x1cc24d6c1a90366 0x13ac1a049af8aa2 0x86607982189363))))) (q (q (q (q (w 0x63a4d4c9a90d45 0x15743a249b38206 0x13824dac7370d16 0xdf422349b7838e) (w 0xeae1da83aa888f 0xcb24dcc54f0e61 0xcb61a2834310be 0x1cd24d4c9ad1351)) (q (w 0x7c22649ad8eca 0x65c341444d8046 0x1ac35046838342 0x1ad439c86ea9377) (w 0x1a643c2473992de 0x1e1c0d287608d33 0x26f60d2875892df 0x1ba24dfc1b90d35))) (q (q (w 0x25bc37849bd937a 0x1ba40cb86ce9383 0x1abc0c986e29387 0x67435149c58d9a) (w 0x1d840db86b8938f 0x223406b87bc9393 0xd4c1aa84c28f7b 0x26fe4df87868987)) (q (w 0x268435a81b30d29 0x26f64de87789343 0x229a4e5c3f509c9 0x8d436348a7812a) (w 0x1134306423585ee 0x170c2538710939b 0x65c4e349cf83aa 0xd261a48676938f)))) (q (q (q (w 0x263233bc2770d8d 0xfd448e498d85ea 0x176e1b385da923b 0x1baa4e4c9c90f0d) (w 0x253c3ad86d1032e 0x3240728124929f 0x268447d875a93a3 0x272e0f089ca91f7)) (q (w 0x274e0c884fb0e71 0x1b0a4eac2db066d 0x27144e386a50352 0x20242ce860a938b) (w 0x1b640cb8766938f 0xa5411f852693af 0x19761ec865c93b3 0xc42465c8cb0db5))) (q (q (w 0x13924ecc31313b2 0x6fc46d49db88e2 0x68c32e48db8642 0x242617a89088cbb) (w 0x544eec54b0b15 0x10bc219893093bf 0x1b0c0d68684885f 0x1e6c23286b88867)) (q (w 0x1cf40d286de88cb 0x27861a680148d87 0x278e37c80511099 0x7ba219c6830865) (w 0x3d6165866501ea 0xd3a332c8a113bd 0x13e436f434f8a3e 0x100c22244f98d62)))))))) (q (q (q (q (q (q (q (w 0x1ac640984448d07 0x171c409c06b0301 0x210e42183ce93cb 0x6224f3c89b0029) (w 0x5f24f4c13b037a 0x2ae06a810d0156 0x3560b886110255 0x27ae09286110151)) (q (w 0x229a4f6c09b02ed 0x4e40b848a78a8e 0x20fc1e749ef80b2 0xa9a41fc3d709b2) (w 0x622153c61506ee 0x205c2204377838a 0xa5e14b885493e3 0x219a3edc7db0799))) (q (q (w 0x7f410d48558a96 0x2a2298c5310a66 0x524f9c25304b2 0xbcc44149f58aa2) (w 0x85c00a42f385f6 0xb6e16d89ac93ef 0x26b60e5871709c5 0x4924f2c9e50c45)) (q (w 0x127c26b49f981a2 0x1ef60ce87bc93f7 0x36623180d90881 0xf1a493c4c1124d) (w 0x251a1e3c72b076e 0x18445a40918122 0x34211ec09f047a 0xe144fc443b8876)))) (q (q (q (w 0x1b144d9438586aa 0x30c14f472b848e 0x2476240891c916b 0x152c3ba859d0eed) (w 0xf5c26c471d8e3a 0x26ac461835a928f 0x26ce24481e111c2 0xc3a1e3c1d3078d)) (q (w 0x1cd2315c3110c56 0x228427049b5936a 0x114c22c861493f3 0xf541e9861488a7) (w 0x1054209829e87a7 0xd041188950853f 0xaa42ee43d58686 0x43411180130496))) (q (q (w 0x60408783370156 0xf741f088228157 0x88e17387568303 0x1f9a055c0ab0665) (w 0x237a154c9970806 0x8a410b8361014a 0x1d62122c243048a 0x65c3b043dd9386)) (q (w 0x25843ad43e18daa 0x17761cc801488b3 0x19a3acc4eb0931 0x11605380a9008a) (w 0x24da2adc7db0ab5 0x15e41fd47db876a 0x15e61a985da87f7 0x522edc1c11185))))) (q (q (q (q (w 0x20cc47445a58b4a 0xab41ea47e78386 0xe3444842ad8682 0x5f21c6c123024e) (w 0x2744f647cb8f96 0x35c16982c0813b 0x37c35880c68583 0x126c43a849c9047)) (q (w 0x1bac0ce84589067 0x1af222cc98f0d6a 0x1dca35ec6c10b36 0x1ea436086a10e1a) (w 0x1a1c0eb842a8dd7 0x16dc4bd442b876e 0x21d62d687788e1b 0xf3a448c23f0029))) (q (q (w 0x21bc441493787b6 0x9ec1a2486f8456 0x110a4b0c1e112a3 0x263e22e897b81b6) (w 0x524cbc2110029 0x844b949c3842a 0xa5c12788108043 0x21bc27b882a9023)) (q (w 0x8ac14c88bd049e 0x14b446f422b8566 0x2414b80bd1022 0xb2c11586f8817b) (w 0x1f5a115c299058e 0x8ac060834d0a16 0xa6400280bd0596 0x142e1218014817b)))) (q (q (q (w 0xbac31947d783de 0xc0c296856c8c67 0x53c2974303913a 0x114c1d985548a5b) (w 0xb3c2cc80870a1a 0xb121d9c451059a 0x15443b7452f8e1a 0x52415c06b0adb)) (q (w 0xb7c181489d80f2 0x278c0ff82dd05c2 0xb1a16ec5a3109a 0x18ac16e82df848a) (w 0xb7610185a3109a 0xabc47e89f70149 0xabe2d182dd0576 0xaee3ba87690881))) (q (q (w 0x182c16ec1530b15 0x168c42782c7052e 0xd3406048fd8616 0x94c43849738b46) (w 0x8410a863b04d2 0x23f416e89730c16 0x5415785a30616 0x232420182ba8043)) (q (w 0x1f0c3008573102e 0x1ae40ce87690666 0x1bc407a87610f46 0x21bc17182eb05d2) (w 0x91443880f1059a 0x22f4069823f0486 0xc5c00a80210456 0x86157878f0b46)))))) (q (q (q (q (q (w 0x1da4378819d0551 0x1e8c35c80f10eea 0xba43b088b901ea 0x21c4171821105d6) (w 0x278c157823f05be 0x8437c812d109a 0x5142c540218b46 0x86010801481eb)) (q (w 0x85c14b8811048d 0xd8446f80a503e6 0xb1c28582158b46 0x85e2d1884f0452) (w 0x85410b82dd1179 0x168c4278229058e 0x162c0a98808842b 0xccc2558766842f))) (q (q (w 0x64c46e85d50c02 0x257c36c87770d82 0xb34010859d0b46 0x3dc07a8317042a) (w 0x4b410b80fd01da 0x168c42688bd052e 0x1c4207ac0210b3a 0x224400182470c66)) (q (w 0xb8418140f78b46 0x167411180f703fe 0xc07a82150042 0x7ba010c0ed0b46) (w 0x168c0108243017a 0x1802010c01501ea 0x270c0f640bd93e2 0x22e42c5815302a2)))) (q (q (q (w 0x174c2d180210456 0x3b620188e28043 0x1a3a07ac55f133d 0x10cc36686e3032a) (w 0x18ac27d88f681ef 0x9340a2814f05de 0xd0c188830f07aa 0x21c20f6c1910682)) (q (w 0x8563fb82770b3a 0x1a6c10bc14f11d1 0x1ae40c981a712be 0x64436a887105ea) (w 0xc8418f831d0b16 0x256c10b86a08447 0x1b643df86c1034e 0x8541a282230b3a))) (q (q (w 0xc7c18e858b0322 0x157c32242178642 0x1a84114c14f0447 0x1efc36081a712b6) (w 0x8fe19081910db2 0x69c4af82290d35 0x21c417a86b90326 0x64411f859d0daa)) (q (w 0xc8418f831d0b16 0xce446c42298ba6 0x257c11fc14f062a 0x1a6c0d781950f0e) (w 0x162c36a88710506 0x8fc37a42458ba6 0x1a840d781950f16 0x167436c87110506))))) (q (q (q (q (w 0x85c1148345048a 0x64418e831f0642 0x18aa10bc5d30b16 0x7b41268207042a) (w 0x64410b8343061e 0x88a0f6c5d30b16 0x1b04350814f0fce 0x65c0d481ad0dea)) (q (w 0x7da10bc48f0322 0x20c026801f0cbe 0x88e48081890d8a 0x1e2c36088ff0d41) (w 0x257c0d2819d0342 0xc9418a87110446 0x85c36c81450646 0x174c0c887990ece))) (q (q (w 0x25ba10bc1ed0b16 0x21c4111895f0f6e 0x5141918325062a 0x1e3c2c585d30322) (w 0x88e0f682170b3a 0x70c114c55f0c15 0x257c35c869b0c0e 0x1b540cb81a9035a)) (q (w 0x85c2ce87610446 0x85e0f6858b0322 0x249a111c1bd13dd 0x21444d2423f83ae) (w 0x9360a78576848b 0xe1214bc355085d 0xd541fd42a98712 0xb7626783b2855f)))) (q (q (q (w 0xaba16fc3570af1 0x85c18842af86b2 0x16741f042e38ba6 0x257c171814513ae) (w 0x7b410b858b11d6 0x11c441841ed8ba6 0x113c1b580a4842f 0x1c7406984130a7e)) (q (w 0x7b42d1893502fa 0xba623b883085c7 0xc0e1b189f50edd 0x1e6c2b88403088a) (w 0x1c7406f897f014a 0xccc16a87a305d2 0x175c2ea85fb0c02 0xc6c3de86b905c6))) (q (q (w 0x1d843d286d50e86 0x4b40f680210b46 0x54c0a889c7028a 0x1f7a18dc58b0ba6) (w 0x100c2228339935e 0x17ec2d180a50ae2 0x5444e382e30bae 0x162c09685d302a6)) (q (w 0x16741abc74901be 0xd864bf80210636 0xd5a1c2c59d1371 0xba438e83850042) (w 0x5444e3831b0b3a 0x168c2c585d302a6 0x1144056810c86af 0x1c742f788310522))))))) (q (q (q (q (q (q (w 0xc6410e83610bc2 0x35c15f83370496 0x1b04169888d0582 0x7b42d1856106ae) (w 0x51436c8767060a 0x17042e787970e1e 0xb8c2ea86010bae 0x8418d859d0e92)) (q (w 0x174c0a98151138e 0x21f2056c58b025a 0x104c418856f08a2 0x83e27f820e8583) (w 0xa441fb80b3088a 0x16e42f786670bd2 0x14241a5821d0bc2 0xc64160871d01be))) (q (q (w 0xb5419b83330496 0x17ec30080ad0f5a 0x175c2ea87c10b82 0x1d24387879705c6) (w 0xc6c2ce87670db2 0x7b42d185610042 0x440a2812d060a 0x174c0a98151138e)) (q (w 0x15fc2b140ad8b16 0x12d445083890ade 0x77c27084e50926 0x11444c184630d82) (w 0x1e6421e858b0b46 0x26c4270421d8f5a 0x83c161424b83be 0x17ac312840b0166)))) (q (q (q (w 0x12b421287a106a2 0x109a059c37309aa 0x77c1258341086a 0x1b04059878b041f) (w 0x163411382cd05b2 0x100c2b785730b12 0x1eb410e8441102a 0x123c0f685a30ac2)) (q (w 0x17043e080ad0022 0x17ec1a385d50c6a 0x5444e382e30bae 0x10f406f812d02a6) (w 0x162c2e981450db2 0x23d437540b38f2e 0x11e424184b711c2 0x141c49d854d0b32))) (q (q (w 0x1e640968571014a 0x87605685a30b16 0x1c441f2851b0fbd 0x1144178859909be) (w 0x104424985bf088a 0x37c414821d0806 0x271c17185d70bf6 0x4b42e9815302a2)) (q (w 0x2b405985a30f32 0x2244187421d8b16 0xa463378227863e 0x54c0a889c7043a) (w 0x2cc3cc858b0ba6 0x3143e9421d815a 0x12b4212821f06ea 0x10c46a810f021a))))) (q (q (q (q (w 0x1b044b58249131e 0x10f41a382f90cde 0x10e3cb870f0f32 0x1dcc4a18451128d) (w 0x13dc2a68543118e 0x7b42b883af014a 0xce2062c5a30ba6 0x87e2cc87110a36)) (q (w 0x16fc222845105e2 0x31641480c50806 0x37c0f685090086 0x175c2fd85c10b9e) (w 0x271c17185d50c6a 0x1b64096815302a2 0x168c2c585d3028a 0x8743c580ad0166))) (q (q (w 0x10c16680c48087 0x168c059821d0f16 0x175c2fd80df015a 0x271c17185d50c6a) (w 0x4b42e9815302a2 0xc0c3cd40438b16 0xbc42cc88710a36 0x17ec2df844508a2)) (q (w 0x37c09682e30bae 0x1c2434d40b38b46 0x11e425b88e1092a 0x250c22889470f0e) (w 0x15342a188c70ede 0x15c41d780a509ee 0x7b441480b30806 0x271c17185d50c6a)))) (q (q (q (w 0x4b42e9815302a2 0x10c2ce878f0b16 0x172a059c0ad0b46 0x2ca062c7870e4e) (w 0x5444e380ad0522 0x10c2ce878f02a6 0x1a059c58b0ba6 0x228a10ec2f505de)) (q (w 0xaec35c840304ae 0xb34113821d0493 0x1e3c06f843d0b46 0x9242d142278f46) (w 0x1e1a124c7a3087a 0x92e228845b0496 0x95e3d185730b1a 0x114422d87ed0f0d))) (q (q (w 0xa4620184930b7e 0x168c12482570ade 0x1e8a124c7a301be 0x83c3c3424b8496) (w 0xa442b7824b0b96 0x89c12482d90d72 0x167436a80b30f46 0x1f042fd86350086)) (q (w 0x168c17185d70baa 0x271c0a2812d03da 0x2b42c5815302a2 0x20743a140438ba6) (w 0x15bc3ac8310815b 0x2ce2c585d30b46 0x7a40ad82a1121d 0x2c40208019026a)))))) (q (q (q (q (q (w 0x18042ea8935018e 0xc4418b8333101e 0x37c182876705aa 0x228200cc70f0eda) (w 0x13943df85630712 0x2c60ef831109c2 0x663cc848f0032 0x260c00c80d90d81)) (q (w 0x10f42df844508a2 0xb5443b401981be 0x1b0406cc0b10ece 0x10f4228898308c6) (w 0x1e6406c41358f32 0x1a840ee860c81b3 0xeec1ce87731026 0x269c24d89c7076a))) (q (q (w 0x36424088f31142 0x182420c879901be 0x18c42e380c700d2 0x1eb405984030032) (w 0x168c2b085d30086 0x162c0f68021015a 0xa9400981e881b3 0xb6432b810f0ce6)) (q (w 0xa1a009c04101be 0x1424339858d002e 0x90c39840178082 0x43e2e98011138e) (w 0x16ec2de8669054d 0x1b6409784a9021e 0xb543b3864d062a 0x135426c83b1002e)))) (q (q (q (w 0x4c36080d90f16 0x24d40638041026a 0x17442fe86350cda 0x18c440b86090b8e) (w 0x2cc20184190032 0x7b42d185610f5a 0x10c2e983050b16 0x1c3c3b68021015a)) (q (w 0xa243d440138f2e 0x18540c083df0d42 0x4bc254883b0b6a 0x1c3c3b6864d0db2) (w 0x1eca00bc3b10f2e 0x250c3b980198726 0x15142a8835f0fbe 0x37c2c587310a9e))) (q (q (w 0x84056804303da 0x243c0e987b68167 0x120c47680b10afa 0x162c2e980b30f16) (w 0x1e6401080ad0086 0x2c616685a30026 0x1a842aa80890aad 0x14344a181e10a6e)) (q (w 0x16742cc834f046a 0xe7440987728113 0x12dc470849b0d42 0x1e642c5808908f2) (w 0xde408540898b3a 0x235426c815d0f42 0x16ec0fa80890f16 0x1b64388812f1076))))) (q (q (w 0xb443b387f5063a 0x2c436082d305ae 0x205c42d86210c6a 0x37c18284410c5a) (w 0x4c3cb870f0eda 0x24d406380410b3a 0xc54188824f03da 0x174c01080ad0086)) (w 0x44c5d1059a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,9150639000737599381535),(10,174),(11,144436829146787672593879297770885482564572632743755782),(12,12323339334091253866566),(16,15704973490),(19,118761685926023),(20,118211594215559),(27,65289410570967669760229511),(30,954875282531164297),(31,114910240563337),(33,8633877952447732178975),(34,515044718053547161499015979144),(41,1121530462131069129),(45,58337054090517623562469515),(50,544755279439118145865691332752),(54,8929215044004330766538),(55,36574286124867380446691360),(67,123616834470152191827386402),(68,589416584154439315711510299262303141617670),(72,4624926718781908451817054773846159),(74,16711983320),(78,66498631664601462463430801),(82,15705358563),(85,239478555724302879372056982676053456799775627191435274),(86,15704965174),(87,562165413741641321675455296180960576946210),(90,544757696257681158551681302668),(94,1445703864736694294),(96,133605830647955),(98,7139987604131515336696736665305117),(99,10551929453568162258958),(106,37887237359087562859652910133361606792),(110,1026942225639629000),(113,842274297670213779),(118,8634067138824441004115),(120,824252750724522122),(122,579422133937091328381411270790),(123,864778000343892001),(128,963870386419859607),(129,963870386017198219),(130,8929066404873044705419),(153,599233709255209296722970951818),(170,6973675491067398676618),(178,62871116281940435107168392),(194,5903674260600472608903),(225,87421443252359),(228,869298093987979409),(234,106114483200145),(244,282270278373146871828672757766),(246,15704932385),(247,94018043199622),(248,98416089710726),(249,124804368777350),(251,92918531571846),(252,95117554827398),(253,815247750492995727),(260,1121529913046376658),(262,1094495119531794579),(266,8633945520192078864556),(267,8966131050149953347719),(268,1094493471136538771),(269,55012618834602977764950150),(270,8412584594056007590023),(271,616559428347591128499561881671),(272,1117015867454570701),(273,8117283551094550700171),(274,869297544769167533),(276,579422132977856125801994436714),(277,1094477526070411414),(279,9187573042176412975271),(282,1121515067424448672),(284,136905573990569),(286,2542573546809453783006064981091250675653918856),(287,8301958157414907936913),(288,869298093987979421),(290,1053963273782313099),(291,1053937981860438154),(294,73148683042805687247954059),(301,1094477525197996179),(303,7121285486199667286183),(310,7379494858986439647366),(311,1094495670428213395),(318,869297544030838929),(319,8892199938323725557814),(320,8892357563211104788625),(322,7121262966551994310710),(325,8855301948225745174700),(327,36574286156395326617550880),(329,1121502422705234089),(331,1035949424760234190),(334,73450582456316567458594962),(335,8080642294215360282803),(340,517519691585273118271856623762),(341,34155991763778151360233489),(342,8412584595705744941216),(343,8855410050012112601245),(344,1094498968963571893),(349,846821716927538641056337379350),(356,101167351849095),(365,1116998272919207993),(366,275393038378698599195454542533301889778968575915466786),(367,118210990121095),(370,869296444452053046),(372,9187573043827760636039),(377,9187505471138766872729),(382,75264635255000071962632344),(406,614076597019353569527541760152),(413,58337496888945382551404692),(420,7932924198398517813393),(421,26296202859679909463449626),(422,1859759),(431,542278793642921171429886263318),(434,1026942225773822109),(439,968361341394993287),(440,819742553087795254),(443,869282149592932502),(445,6715331001493094449206),(447,8412710711340798935190),(448,1094502817254269082),(453,1094495120404390089),(454,564567458592767445992035500180),(455,819742553758736438),(456,8560262142083443261511),(458,4612122915974116999197),(460,1058448728716075162),(461,102266796220470),(465,806232304901111955),(469,1053957225595887754),(475,1026944424931295389),(476,29319845686869884500394006),(479,102816485294234),(483,1085492869622636697),(489,123314603015258981840576578),(490,8412584595705812050080),(494,8043645194137707954209),(497,1080977169931051089),(498,1026944424327389391),(499,684627416971264024),(500,1085491219751624864),(502,819754099772031030),(504,1085492868750647441),(505,986394433816969373),(514,133605831155925),(515,986375739837407374),(516,8412728729038447386839),(525,8966135553199758000274),(526,8486430102296889712670),(532,26599578080260235488075790),(533,9187505493130878361745),(536,792729753094307879),(541,995394484165582994),(547,972895731106586825),(550,118761685377159),(553,123314123386405015691821122),(554,1013397337870123150),(556,1008911880251703329),(559,1013412731167154318),(562,38884584207287975284874406033407541280),(572,1121521666642092236),(574,1121521666105114777),(578,1094478076094881962),(579,1117015867454570648),(580,1013430876330533009),(582,869291496448450713),(584,869287647553724561),(587,8302021236950171861131),(592,119857237205085),(593,134156727500975),(594,1008921775722152029),(595,106115020071065),(600,869294795520090166),(601,1094478076094660755),(605,75263786704774878870053000),(609,123160135155913),(610,123160135155868),(611,12987016787981636993041),(612,8966131047949990625436),(616,7121294492848293650486),(617,8117414157133615882380),(628,601707171482019217629267410998),(629,136355885326525),(630,1121529913046163637),(631,136355885498548),(632,3579064710499651502097),(633,9187491964736656015496),(634,1026944424863801489),(635,124806650757288),(636,963870386419859479),(637,869298093920878737),(640,869295894964723857),(641,544755278406032920444406988938),(642,13208332681419566997542),(645,12550758539),(647,9150639029324163661929),(648,1008911880251637793),(649,1008893188419747873),(650,7121280982050149761170),(651,1121528813870317752),(652,846779545021571226),(654,3579060207452397232153),(657,1080992019110232232),(658,8966144560948835467414),(659,1026919683100868776),(660,1121521666105204940),(662,8080642281020952273055),(663,102816686727334),(664,3894690640248700110209203332825222),(665,864795044317896860),(668,19647073926779507122053142),(669,98416425255046),(670,986406526632845459),(671,1094498968963571890),(672,8265127720761850642528),(681,968376734960574611),(684,968361341193633816),(685,34156139261164601313984526),(686,13577312602188029632529),(687,986376289995858059),(689,66801121396443998319747208),(690,136355885252797),(691,15369437304),(694,128654605369422),(698,986404327542382734),(704,75264561576121164908560528),(705,136355885252788),(707,1121502421899804825),(709,1917146),(712,8412728729037776216221),(721,1982698),(722,1982682),(724,131957100593264),(727,34155069304946488477171729),(728,12322888959833724805134),(729,15772115115),(731,235),(735,12617969311018801094687),(736,3449143),(737,106114214731921),(738,2810167),(739,3547423),(741,12987070831177165439005),(742,3481873),(743,3449113),(744,3547417),(745,1917114),(746,3383583),(749,1013430875927601309),(750,129205167079578),(751,26296202859679909463449614),(753,8412584591307564245127),(754,68915892971992665942253714),(755,788217906391629963),(758,711649014735487006),(760,1121515067961442473),(761,1080944184179867760),(762,2892087),(763,1292586425543950368),(765,3449175),(766,3547447),(767,702641815480746012),(769,986391134678106271),(770,788217906391621767),(771,986376289995923603),(772,3547457),(773,1053922586415644778),(775,1117026313418997970),(776,125359158403281),(777,1013428677173059743),(778,15052993570294320398402),(779,1121523865061171353),(780,842269349062525062),(781,6936818041062713081990),(782,986403780672577675),(784,3481935),(787,810742502202261534),(788,837771247731761298),(791,1544765462205054998),(795,58034896418080613427060769),(796,788217356300238983),(798,968389380350853254),(799,75264118786712700272099528),(801,1058469622188753101),(802,8633918497494601515146),(803,968361891486474387),(804,8301958174457740894356),(805,73450730012249808406995078),(806,869297544366366874),(807,29319661219450040407744537),(808,29319845686895725909377038),(810,55919534564749182701256838),(813,7084387477404552478753),(814,3579082724901046706193),(815,8634062628074900676755),(816,133605831188693),(817,968370137823658119),(818,125359426871496),(821,24181431311140196295327758),(823,9187505475537685807239),(824,950362337122140307),(825,11437373169657520209951),(826,10551785325185745502233),(827,1121502421832769696),(828,55617118610871343442477204),(829,8302016736649549185180),(830,2810177),(831,7600878270131204579382),(833,1540347076876484630),(835,123708816728209),(836,8486321976872633163830),(840,128657893859424),(841,119859250855952),(844,4543737650481146651058823999266847),(847,9150404794861318774800),(851,106115020226720),(856,1292580927314640918),(862,16241590296),(863,1116976274834137143),(865,8264961087019841667105),(866,1053937981860438159),(867,1121502421899878560),(877,65289927304997658451706002),(878,1294366),(882,128652525150224),(883,986391685037818015),(891,6494042137350181625991),(893,819735405792378934),(894,837749804301860922),(895,864771402066083904),(896,981886983147176070),(897,1008886590141939808),(902,12550856883),(904,98967590600828),(906,788223404620783751),(907,1026944424327389329),(909,1013431425616298014),(910,1753174),(911,990912328639144093),(912,12483543070),(913,1053910488633172043),(914,720663361889624199),(915,8634085150470546735193),(916,7121294485151041167390),(917,4746613740603850056077746822660248),(919,9187532497135450030186),(921,119859251167286),(924,1008893188151312417),(934,1786042),(937,131953878524016),(938,1982650),(939,16644579511),(940,9150688562879261024410),(946,1116998270905163831),(957,981883686357368922),(959,1094478076094881946),(960,810742502202245148),(962,1008905284121591904),(969,1080962878159519856),(970,1121514518809747640),(981,1117026313419038930),(983,1094495120471548102),(984,255044967790932805512935505942),(985,12322934001327489499206),(986,716156463526002742),(987,8412728727934975844506),(988,8412728725739174199456),(989,10588994084000590200861),(990,2398346975798534291481),(994,1026940026482163865),(995,869297544366383261),(996,1008893188419584033),(997,1589788262728417302),(998,1117026313418735794),(999,118211594018951),(1000,15772074038),(1002,927820696397815889),(1003,102815814008966),(1004,1026940026280878283),(1005,7564079388915934544008),(1006,15705260218),(1007,1035941172315086919),(1008,1094477525801844870),(1009,7932924206644854997131),(1010,9187573047126564462797),(1012,10551974489564368805902),(1013,7084252339176946802713),(1015,8412728728488691105946),(1016,1121523864993988761),(1017,19647258394216945615552526),(1018,851266649557827642),(1020,1117019159747502185),(1021,1013424278857834649),(1022,968361891486441614),(1023,968361891486449817),(1024,932341340871843994),(1025,6715330995444975190070),(1026,788217906391654539),(1027,6715326496793754263686),(1028,80273610948732),(1029,8412728729038447321295),(1030,24181431293125797785845777),(1031,19647258430258388293386262),(1033,10551893412126692392977),(1034,26599578080260235488083990),(1035,3383639),(1036,1026919682631073959),(1037,15705333935),(1039,869290946961080477),(1040,1099011914909573335),(1041,26297162157928485549760526),(1042,720663362091032723),(1043,842261101920067731),(1045,8633864414707056779279),(1046,16309330098),(1047,986391133402873998),(1048,1094495120471548039),(1049,8265127745504016564378),(1050,788217356300238987),(1051,842269348257251467),(1052,70729687633364822512582806),(1053,123615100178952994481725446),(1054,3383631),(1055,34155733468823776454246414),(1056,106115489988665),(1057,100953275899579284265820174),(1058,1085473624679514269),(1059,121508719665298),(1060,990912328102273181),(1061,1058466323049701515),(1065,136903225057464),(1066,8080619773467974385802),(1067,8966104026349407748235),(1068,1013428676367556761),(1069,3481969),(1070,1013416030842986649),(1071,1116994424628682904),(1072,120406858686539),(1073,716158662750707862),(1074,1116998273120780461),(1075,8634062630277010899082),(1076,1094495120404078731),(1077,65289669010057027776749704),(1078,810742502202212376),(1080,1053941280395296874),(1081,455612715245090992391564951686),(1082,123159932829755),(1084,990912328639144095),(1085,1094495670428459155),(1087,1013416029702013078),(1088,8080390061846948790396),(1089,1026919682631098536),(1090,36573216146123571549315086),(1091,8412584596254762442891),(1092,1094495120404332698),(1093,241),(1095,47153494062834282639663137),(1096,12550774955),(1097,702645114417979425),(1098,1026944424662982860),(1099,968389382498336903),(1100,1013430876397363357),(1101,788217356233130129),(1102,9731956871),(1103,120410617782426),(1104,1026944424931451080),(1106,136903694032953),(1107,9187577558973602791624),(1108,968361891486376071),(1109,990912328102273183),(1110,16107651184),(1111,68917073721255861844885649),(1112,74960522106096258303393944),(1113,29319698112917294823981078),(1114,1089987120515678387),(1115,87421711687819),(1117,123709555318944),(1118,1094477526070542490),(1119,869297544030929050),(1120,106115221528736),(1121,123709823721632),(1122,990912329109119178),(1123,1121523315305357481),(1125,65289927304997659861041304),(1126,1094495120471548054),(1127,869297544030847121),(1128,1094498968963555482),(1129,1013430326775750810),(1131,118211594494102),(1132,1013416029702013070),(1133,106115422740637),(1136,1013430876196315281),(1137,8634067138824709456076),(1138,56825306493165181198278795),(1139,11806479192865420607517),(1140,788217906391629969),(1141,986391685037965471),(1143,29319698144468883111936022),(1144,869298094524833945),(1145,1026944424662892697),(1147,711654513233231905),(1148,8412728726285708402833),(1149,1008911879848984609),(1151,1026944420635943057),(1152,986376289995956366),(1153,869298093920854161),(1154,29319698112943136233275424),(1155,16926990841650492131721238),(1156,7121285482350571135129),(1157,26599578080272879938953242),(1158,8412728728487684472985),(1159,7084391996402779259034),(1160,1013416031648391321),(1161,9187505493131415617696),(1162,9187505493131415257245),(1163,62871263855890825760325768),(1164,1121530462734917785),(1165,54408192786748712834834463),(1166,123708548259985),(1167,986394431937814670),(1168,87421510336545),(1169,8043645209531005018145),(1170,968389381894381703),(1172,62870046285209169762017416),(1173,62870636635062723996123271),(1174,123709823778849),(1175,66800826302568819349110920),(1176,8486475169637500305608),(1177,1121520017039089872),(1178,10551929453568162258970),(1179,12322933991431280402446),(1180,864776900026572833),(1182,8966104026352293486731),(1183,1121529912375050421),(1184,1121529912375025817),(1185,16108044400),(1186,8154420235271450837128),(1187,12987016787981637378080),(1188,65289853400915678606860424),(1189,15704653840),(1190,810742502202146832),(1191,1008911880251736097),(1192,869295894897623185),(1193,15680196381248863199246),(1194,869298093987930257),(1195,73450656238788712510881960),(1196,279803768576640410460558196758),(1197,711654511353274393),(1198,128655344189494),(1199,15704768542),(1200,1013416031379906705),(1201,711652310518341665),(1202,54408008319310178454085665),(1203,8855148809893817745441),(1204,711654513232846881),(1205,963853891463290969),(1206,1121502421430018193),(1208,6789212565475876470904),(1210,8412728721890614706329),(1211,100949475365900790123339790),(1212,12953460905),(1213,12617969311017995788313),(1214,1982639),(1215,231),(1216,1523887),(1217,1008923972597653593),(1218,186),(1219,4929207435027467398317500863725768),(1220,1094495670428688586),(1221,279805582297415733729370046486),(1222,869290946692645017),(1224,56825306493165181198278796),(1225,842257802512646278),(1226,119859653853248),(1227,12282306727),(1228,58034269170230913495998497),(1229,47153494035810483368894497),(1230,16644915320),(1232,1008889889078911009),(1233,842270998598467723),(1235,990912328303599755),(1236,702645114417717281),(1237,8966171583096624423118),(1238,8412728728488221335697),(1241,601709589665870997896386060433),(1242,911196412064140109638250856502),(1243,1013430876934234265),(1245,648586521364127759),(1246,8265123235304366096417),(1247,8634085111984552419361),(1248,8634085138376321482785),(1250,864778000343957537),(1251,128652659474566),(1252,8634085138375918829601),(1253,1013428676904624273),(1254,534855084408654759800486330503),(1255,869281050014130300),(1256,65289927079803932852248712),(1257,67706967188404633487999009),(1258,96723215973969593341706272),(1259,864776898683871263),(1260,73450656103665879947215002),(1261,1013428127618302105),(1262,1786031),(1263,218),(1264,227),(1266,12359674331350228451345),(1267,87421443293329),(1268,842260552030011537),(1269,37887480728195765903539943364824760456),(1273,7674696810111240904840),(1274,207),(1276,8412728727938734293152),(1277,1585388571379499040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ec1ad83ad08a5 0x185c36c87110a42 0x1e643b6864d063a 0xc4412787970e1e) (w 0x10f44b58451062a 0x73c11e81648163 0x243c38886a10476 0x16643b9857d1026)) (q (w 0x82c39885510946 0xb3c13581e90586 0x25ac0588767066a 0x37c21e83050ac2) (w 0x10403487990eda 0x93c18b8935018e 0x114416683150622 0x126c1da84de8167))) (q (q (w 0x1c44290835b1142 0x1e2c2cc85970afa 0x17f404484510166 0x1674009879903da) (w 0x162c2d184110806 0x10c18a8311049e 0xb342e98021015a 0xc44127821e8113)) (q (w 0x1114228893f062a 0xb3404486310b7e 0x100c2ce801301be 0x8405680430b46) (w 0x118430a40898ba6 0xd6c36083ad08ae 0x8d43c5852103be 0x1e6422880b10b32)))) (q (q (q (w 0x1fd436c883b0f2e 0xbdc387876d060a 0xc44127831d0e22 0x1c2058c767062a) (w 0x250c3c58947098e 0x1c611d851f09e6 0x1e2c26a801709b1 0x1b0403885990906)) (q (w 0x19cc0f482a3021a 0x205c2e885fd0c6a 0x172405884410c62 0x1c4409782f70002) (w 0x1fd418e86d901a2 0x158404483330ece 0x1c3c3b680df060a 0x31c020859d0026))) (q (q (w 0x106420181ed126a 0xc5c2c585a30822 0x10c18a8311049e 0x171c2e98021015a) (w 0x15443ef40018c12 0x440008631088a 0x106400a8243138e 0x25fc05285710806)) (q (w 0x168c3d280df0b16 0x840568043062a 0x15144a140018ba6 0x24d2009c7f304e2) (w 0x203c30081e90baa 0x1e8c36a82d511ce 0x158415084ed0646 0x1dac06f83050b46))))) (q (q (q (q (w 0x4a00bc3170b3a 0xc5c06f81ed1056 0x8405680430622 0x16743b080150ba6) (w 0xb7426b40138002 0x216c31a8333066a 0x18c431688170c12 0x1e1c1b1844511de)) (q (w 0x1c5c3e6876f1286 0x5942a8854507a2 0x7fc13c890f0062 0x1e3c01080ad03da) (w 0xc5c3b5878d0e0e 0x104420187610622 0x15c420c89c700f2 0xc54121858b0b46))) (q (q (w 0xb543dd40318ba6 0x1b5409887a3126a 0x21c4191801709da 0x10644e380110062) (w 0x25fc052879b0ae2 0x168c3b080130d36 0x167406f858b03da 0x90c188824f0002)) (q (w 0x840568043062a 0x312008c0150ba6 0x1cbc363896103b6 0x16740f685a30f9a) (w 0x1ac4114013842a 0x18d4009401786c6 0x5c222869b102e 0x100c2a8876f06c6)))) (q (q (q (w 0x168c052879b0ae2 0x1b5406f843d03da 0x16743c788830c9a 0xc44127831d0002) (w 0x840568043062a 0x153c00880150ba6 0x206c29f4001802a 0x4600a85a30b16)) (q (w 0xcca000c0010e3a 0x36c3b382d3017a 0x39c31c40138d82 0x53c12189c7002f) (w 0x54018c5d30b16 0x44af814f062a 0x20e2021c5d30b16 0x3841068645113e))) (q (q (w 0x168c02180090832 0x44af858b029e 0x206c2b840438ba6 0x84021872b0b46) (w 0xc5400888eb049e 0x162c000895f029e 0x25ac00940718ba6 0x193c27f82aa8113)) (q (w 0x1a6c3cd87270a72 0x2242ce86b90ec2 0x2ce348878a8163 0x1d8434d82710161) (w 0x2240de859d07c6 0x2cc069818b121e 0x13b42a289430aa2 0x2040c7881b0a9e)))))) (q (q (q (q (q (w 0x90c2d18419138e 0xc5c38e80710806 0x10c39581ed015a 0xc54475824f0042) (w 0x44af814f0022 0x1ec2044c5d30b16 0x2c63b7879b0e4e 0x16744b587df11dd)) (q (w 0x19bc28083e30162 0x154413085450112 0x63c2a780d30166 0x90c20c89c70102) (w 0x1c74021872b00e2 0x93c0f680210022 0x257c0a7831511d6 0x20b42e9858b0002))) (q (q (w 0x117c48740898b46 0x206c2768089039a 0x10644e380810316 0x10c395824300e2) (w 0xc54475824f0b46 0x162c000895f029e 0x10e01080110ba6 0x1b0400984630f59)) (q (w 0xccc33e82ba8027 0x1ae43b087a301b6 0x4e3b280130b3a 0x20c00f865f138d) (w 0x53c46c81cd10fe 0x4a041c5d30b16 0x7b432280830062 0xc5c0a78315015a)))) (q (q (q (w 0x174c000895f11d6 0x10c01080110e3a 0x168c03884190806 0x71c0c540138b16) (w 0x4c121804d0e56 0xc54475824f0042 0x162c000895f029e 0xd7a009c0110ba6)) (q (w 0x1b1402a818f01a6 0x23ac12781ed0c8a 0x44af814f062a 0x267422d85d30b16) (w 0x2cc008871d0086 0x10442b284a30026 0x257c475804300e2 0x168c2e9858b0002))) (q (q (w 0x4609e88628003 0x19ca009c98d0029 0x54c4d140318bfa 0x1560ec84e08087) (w 0x1c60a781cd0fdd 0x8601082990fb9 0x159c4b888190589 0x20e3ab82e70b0a)) (q (w 0x52044c9bb0de9 0x179c00a40b184e6 0x84412f8082817b 0x26142978015044a) (w 0x1d3a041c75705ce 0x74440f40c58cb6 0x105c14d857081a3 0x42e391878281b3))))) (q (q (q (q (w 0x1d143b182d50f4d 0x4be21a8582821f 0x4c6374859f0de9 0x1bfa09ac2d5101d) (w 0x11120adc14d0292 0x1bba0aec2c30b8a 0x1d220b2c74101be 0x6b434a41818736)) (q (w 0x73e49c86d10eb6 0x77636085a10d59 0x6320f4c3a71279 0x6e0c880e70036) (w 0x7b60c8898d0a21 0x7d634685a10d41 0x14ec05c81f30ae1 0x9c1d3844b0932))) (q (q (w 0x1b62106c9890826 0x592107c6cb0b42 0x110421f85bf0cfe 0x1ce20b2c43f083a) (w 0x30c1cc41ed83da 0x87e0a287b68423 0x89648a83f50855 0x89e48e88a109c5)) (q (w 0xfac38b83f9055d 0x8d634387b9112a 0x24dc286802d0721 0x1734310855d0116) (w 0xb613883db10b6 0x22e09482b50249 0xf6141803d0089 0x11639a81a10d15)))) (q (q (q (w 0x192a11ec88913bd 0xa541ea4249800a 0x2125c3110626 0x1aba127c5a3052a) (w 0x95e35186b50362 0x176212fc1a90da1 0x204c1ec806b12a6 0xa261db8898850f)) (q (w 0x2282148c4130f9d 0xc743bf42a1923a 0xa9618e84848547 0x5d2022c0450dbd) (w 0x2402c80cf0572 0x4f43928900819f 0x8601085a4854f 0x5d2155c9f30655))) (q (q (w 0x976031825d0786 0x1b02157c8750e9d 0xb0635982bb8b3e 0x1d7437681970da5) (w 0xb4648e89f8858b 0x17fa16ac59f13ad 0x1eac01342d78abe 0xb8e2d686ce85bb)) (q (w 0xb9e09c8073030d 0x24c2178c0eb06ed 0xc0e1aa8469081e 0xb9a18cc4471261) (w 0xca400642e7837a 0x72c474431b864e 0xc8e0df86468397 0x8d2199c54f0f35))))))) (q (q (q (q (q (q (w 0x238423c423583ae 0x514326433989c2 0xd3e0b5812a868f 0x12641c9849f0ca1) (w 0x27ec24a4351893a 0x19ac2ea83930c6a 0xd461a8812d02fe 0xb1a1aac46312f5)) (q (w 0x25f439642c785da 0xd7e0ef897486af 0x1ae21b0c54b0d51 0xd8636083610b3a) (w 0x22821b9c14f13b9 0x179c35443758716 0xd3441089de86ef 0xe162ce86c086f3))) (q (q (w 0x204a1c8c37513bd 0x6321ccc06b1086 0x1aa4402807b0ab2 0x88c21b80ce8737) (w 0x23a435440cf8272 0x95c15d86b3027a 0x64419889a112c6 0x14fc1ab41398d6a)) (q (w 0xadc141891a84af 0xa0e0c883410686 0xade19e827b0d51 0x6441cd82830d49) (w 0xaee35a81390d5e 0x103c21a826f0db5 0x21b44b6856509de 0x20c15d8329064e)))) (q (q (q (w 0x4e435781910736 0xc9c4b6886c8577 0xaec141832909d6 0x1abc0c8839b0d4a) (w 0x1452141c6b50272 0xdfc2b780bb052a 0x1af404186b70826 0x18a415b42bb897a)) (q (w 0x104c137856f0e3e 0xa0c04182bb0d7a 0x9be09c86af0322 0x6444b6891b0685) (w 0x1a94041826f1162 0x4e435781910736 0xc840ee426f8d6a 0x77609c86af04de))) (q (q (w 0x14f409e837707cd 0x6440ee8739054e 0x22a429e83e683bb 0x7744b488930abe) (w 0x1cda0eec6b50322 0x23ba137c68b00d6 0xd2a141c36307b2 0x15c41ab42b7859a)) (q (w 0xdde03589768577 0x1d621cdc14d0bcd 0x267214fc821053e 0x1f842d1439d8a96) (w 0xe9e00480050002 0xd5a1d6c1d9043d 0x9241ab425b84b6 0xebe2cf83dc8493))))) (q (q (q (q (w 0x271416882d507b9 0x6444a780f7058a 0xb54168813085ab 0x271407b82c50322) (w 0x1c6c27a4131929e 0x4c424080f7058a 0xeba16ac9c5129e 0xb5438b89d7044e)) (q (w 0xb140c8813108f6 0x4c64a789c501ee 0x1dba113c3850d71 0x1e6a162c7730b3a) (w 0xb141b187df0b3a 0x4e609c86ae85ab 0x1a021c2c27b0b0d 0x1a921d7c685033a))) (q (q (w 0x6ce1d781b30342 0x204a1d7c50f0f3d 0xd5a1d8c3d90bee 0xa541ab43b38826) (w 0xf0e2b58356852b 0xd5a1eac56f06ad 0x158420f43dd8fc2 0xf86207835687bf)) (q (w 0xd5a1f1c41106ad 0x105c1ab43f78832 0x102e2b4835687f7 0xd5a14cc29906ad) (w 0xa6c1ab440f8af6 0x8be11783568537 0xd5a208c88906ad 0x183c1ab441391a2)))) (q (q (q (w 0x10663f28356882f 0xd5a20ec66106ad 0x1584036441f8f5e 0x1016202835680db) (w 0xd5a14ec29d06ad 0x13b41ab42b18562 0x4162b08104884b 0xd5a213c4e906ad)) (q (w 0x128c1ab442b8966 0x10ce3e68356885f 0xd5a21ac83106ad 0x21a41ab443d9042) (w 0xe061c08356888f 0xd5a1c5c38b06ad 0x106c1ab44538a4a 0x115e43d83568837))) (q (q (w 0xd5a230c5610ea9 0x13241ab4469930e 0x128e42b8356890b 0xd5a254c5610b01) (w 0x26ac1ab40c18182 0x12b64c483568957 0xd5a259c9d906ad 0x158412642198432)) (q (w 0x131e45e8356849b 0xd5a099c5610265 0x26cc1ab44c992ae 0x8ae1158356899f) (w 0x168a274c5610b49 0xba41ab44ed8ac2 0x826104835685d3 0xd5a106c20d06ad)))))) (q (q (q (q (q (w 0x92c1ab423d847a 0x7a60f483568497 0xd5a06cc0d906ad 0xa941ab42a38546) (w 0x85e10b8356854b 0x22d2277c8cd06ad 0xb741ab44f38ac2 0xc0e181835685bb)) (q (w 0xd5a148c29106ad 0xde41ab437586ea 0xe461c8835686f3 0xd5a14fc29f06ad) (w 0x1a7c34743579282 0xa8615084f489ff 0x186a280c3730cc5 0xa7c2c5442b8856))) (q (q (w 0x10ac2a780a50866 0x152c04185010546 0x141e2a584ec853f 0x154c4e3429f853e) (w 0x12a41c845098bce 0x184c04a84e109ca 0x2560e681cb08de 0x72e2a585010a11)) (q (w 0x7c41d084cb10f1 0x140429684110766 0xc0c05280d90b16 0x72c283854f037e) (w 0x152c2a2829f012a 0x219a04ac3730aa2 0xdcc4c941bf8766 0x19c431e41cb8a02)))) (q (q (q (w 0x72c079818f04ce 0x14c2079c3730a02 0x14041d9887902ce 0x4142f3807d012a) (w 0x90c18983150fc6 0x2564ee837301e6 0x3ce13c82750015 0x566269815902e9)) (q (w 0x63e36a81990de1 0x13b203dc07b0029 0x154438941cb8b6e 0x1b6462806c8487) (w 0xa7e303855f0df5 0x1b7c355868b0386 0xc0e0cc81ab035e 0x13e21b9c5470d11))) (q (q (w 0x12a6069887f03be 0x134e0e681c705b5 0x2d61ad83c10169 0x10dc08180910a05) (w 0x62405a835908ce 0x12e42ed84e308aa 0x1d2221bc1c1027a 0x13440e444558b36)) (q (w 0x6dc36f873512da 0x6442c341c9833e 0x140e48187128a03 0x61c05080590f69) (w 0x14260ea82e48a0f 0x1c4a286c1c306f5 0x22ac39d450f931a 0x146e3a481810b3e))))) (q (q (q (q (w 0x147e0c884e3076a 0x1b7c0ca88e10d15 0x1d2228fc6c90a3e 0xa7c292c73b0b3e) (w 0x1a2c0cc86df0386 0x1cf40d586ab035e 0x167c39d452d8322 0x1b7c0e1829f0a6f)) (q (w 0x6bc0cc86ab0d16 0x64428f873d0356 0x1c4a0e1c6c90e92 0x14b4364429f9136) (w 0x14da28fc73f09ea 0x10b43a4832d10f2 0x1cfc19c84e1135a 0x1aac0d5873d0322))) (q (q (w 0xcb625886c90a3e 0x1aac39e88f3136d 0xcb434581a7035e 0x70e0e186c90e7e) (w 0x1aac39e84f50d15 0x1b7c0c98199032a 0x70e364873f0386 0x64439e83030989)) (q (w 0x14da181c6c90386 0xcb63a4873f0542 0x12dc4ef44c58606 0x14b618181c30a3f) (w 0x10e42ce88a70e85 0x11e41fa871707f2 0x70c3a4873f1226 0x10e60c8852d0606)))) (q (q (q (w 0x228425a83f50079 0x217c18085250a73 0x1cfc1a286a70872 0x131418181c30322) (w 0x2362180c4b10a5a 0xe3e1818749071e 0x1cfc1af84b70a6d 0x1a2c0d386ab0e92)) (q (w 0x1b240e183030602 0x131607388028873 0x123c33d894501c2 0x18441c78859007e) (w 0x69c355873f0872 0x70c18183010d16 0xaa2296c1910d92 0x1cec4508607098a))) (q (q (w 0xfc2b182ef0a5a 0x6441c7830310b2 0x1cfc0e184390c22 0xc0434581a70d56) (w 0xb4429b403f8d92 0x1d240c8873f0c22 0x64c35581950d16 0x64418181c309ca)) (q (w 0xaa601f86df0d92 0x65434589610e25 0xc0c364803f0dbe 0x48414289ea85a3) (w 0xb44177811b023e 0x1a2c15488f3078a 0x1b7c0c981950d56 0x1cfc0e18303007e)))))))) (q (q (q (q (q (q (q (w 0x149201fc6c90322 0x1a2c0d486ab0542 0x1cd40d8873d035a 0xfe39f86c9007e) (w 0x486479834f09cd 0x1ed436184b10e69 0x1cd20c9c1910246 0x58414285070d86)) (q (w 0x16409081930196 0x1cfc05080a700c2 0x1b0a090c03f0322 0xcf437d8735030a) (w 0x6440b481610192 0x1cd20b4c03f00b2 0x48c3da86c3068a 0xfc02c819102d2))) (q (q (w 0x252438b409b8136 0x1cfc1e0809b11e6 0xa1204dc03f0322 0x88c3da4169864e) (w 0x2740b487350d86 0x1cfc09581230c22 0x24820c9c03f0322 0xa1439a86c30a1a)) (q (w 0x27c47f81930196 0x64439f81210136 0x1dc37d4121807e 0x170c268407780e6) (w 0x1dc3618735067a 0x23fc09080970192 0x25e39f8191007e 0x2e40c9c01f0df5)))) (q (q (q (w 0x35409181c38096 0x64439f809b012e 0x23ca04bc121007e 0x5a44c8409b847e) (w 0x35601f81910152 0x23c19e85c30635 0x26c361873501aa 0x1cfc3da86fb0172)) (q (w 0x7c0958097007e 0x23e09081910246 0x12c08381cb0479 0x23c0048073009e) (w 0x4840c88123003e 0x26e03a8712811f 0x1cd406ac8ff0d85 0x1cfc02c80a9050a))) (q (q (w 0x32403b80cb012e 0x644090803f011e 0x1bec03c8712812f 0x48404780c9012e) (w 0x27ac0bb4079807e 0xbbc17a828509a2 0x46c01f81910e7e 0xfc4145408f823e)) (q (w 0xaaa04bc09f0142 0x61c4c880910566 0x47c08d89e9026e 0x64439f80d50123) (w 0x48639a8079007e 0x4de11882b307d9 0x130443280a902ee 0x64439f82250e2e))))) (q (q (q (q (w 0x2720b4c359007e 0x28404b861104a6 0x1b0c44d8077013e 0x1cfc1ac812102d2) (w 0x47c08d803f0322 0x63204ec73500f2 0x23cc361809100ee 0xfc0c8873f013a)) (q (w 0x24639a80790236 0x184479829f0d85 0xfc39f87350122 0x23a048c0790236) (w 0xfc04882e500be 0x61437d408f80f2 0x1ed409280c902c2 0xfc02c808f0322))) (q (q (w 0x17c172873501aa 0x16603c803f0e7e 0x8c40a08193013d 0x2e415983ed0656) (w 0x12fc432817102ee 0xfc0c8873f044a 0x1b0c45b87b48123 0x16401f83310122)) (q (w 0x5ba048c0790226 0xa14268809f0386 0xfc0c882ef05ea 0x4dc054409d8226) (w 0x89438b899110ca 0x1ed437d86c30172 0x44c01f81910e7e 0x16404e87350122)))) (q (q (q (w 0x7e00f809b00f2 0x20144c88253012d 0x1b0c3da80e706f6 0x7c04f80a10e2e) (w 0x44c04e87350122 0x1e401f81910e7e 0x634361401f80b2 0x16439f80a10e2e)) (q (w 0x64400f8125019a 0x2a2048c03f011e 0x89438b82ff0462 0xcc404880770d86) (w 0x22c02c80790e7e 0x7c09280c9019a 0x16601f808f0322 0xbd414284d112a9))) (q (q (w 0x7c04580590e6a 0xfc0c88079011e 0x3ac22989de803f 0x13442cd87350d86) (w 0x16601f87490e7e 0xd6c37d804d04b9 0x1cfc0b780cd0192 0x882026c03f0322)) (q (w 0x49c0b8838d00b2 0x1b0c03b80e10192 0x134268873505fe 0xfc0c8873f0406) (w 0x1cd41b886c2809b 0x32c4c8832700b3 0x13601f804d07da 0x1cd426885090679)))))) (q (q (q (q (q (w 0x644026837b0d86 0xe4017803b007e 0x13600f808d0126 0x24c026850100b1) (w 0xfc39f88ff003e 0x1b0c1bd818a809b 0xfc0c884d10e6a 0x13400f8039005e)) (q (w 0x23943da4039865a 0x6441bd81870222 0x13400f802f007e 0xd944ef404d8072) (w 0x7c01d873f007e 0x474142833c80b3 0x1de01f81910196 0x17c04c82e50679))) (q (q (w 0x1cd403b805902ee 0xcb401c804d0d86 0x7e01f8191003e 0xe61a0850f09a1) (w 0x1cf2026c03f0322 0x90436f81a3121a 0xca40bb825500c6 0x64439f804d05ca)) (q (w 0x13600f868b007e 0x138c23d87d90a35 0x1140dc873d136e 0x64439f804d0e6a) (w 0x156a026c01f0d16 0x1c4a02cc535072e 0x4943da8063900a 0xedc24087fb0712)))) (q (q (q (w 0x1cd402281b90e7a 0x1a2c01f81910e7e 0x1c4a03bc04d003e 0x4ac03cc2e501a2) (w 0xfc0c883ff0712 0x1cfc308801f00ee 0xb92046c04d077a 0xff41c4812b108a)) (q (w 0xfc0c8808d078e 0x1cfc3088077003e 0x1232046c04d077a 0x129c42283ed04fe) (w 0xfa439e81a30dbe 0x1ed2047c03f0322 0x1b7c092891f00fe 0x10040d183890986))) (q (q (w 0xef401f81910e7a 0x1a2c39f8611011e 0xfc39f808d0b22 0x1fe03b804d003e) (w 0x18a046c4c106bd 0x1cf40d186df0322 0x13403b807f011a 0x7c345873f007e)) (q (w 0x1ed400889de811f 0x1cf40d186df011e 0x13403b807f011a 0x7c345803f0e7e) (w 0x1bec30287128023 0x64401f80110192 0x13601f819100c6 0x13840b680790681))))) (q (q (q (q (w 0x68c39e80450322 0x7c345804d0dbe 0xe2031c03f0022 0x1340228063023e) (w 0xfc008801f0322 0x10dc1d4851a8023 0x1cd40ce86df019e 0xfac1f780110d56)) (q (w 0x7e01f873f0322 0x6042cf83ad0e75 0xfc3a4873f003e 0x12e429b401f925a) (w 0xfc3a4801f0073 0x1162a28712803f 0x66c36f84370a6d 0xfc00886ab0d16))) (q (q (w 0x7e00f87490e7e 0x1d240c8803909c1 0x60200fc01f007e 0xa140e488b10642) (w 0x1cd40c881b50d16 0x1aac00f873d036e 0x90200fc03f0022 0x67c39a86df064e)) (q (w 0x44355803f036e 0x12c43454039803e 0x1aac0db8735036a 0xe639e80390022) (w 0x1494026c13d0f6d 0xe401f81910e7e 0x1a2c19385028073 0x1b7c0ce819b0e6a)))) (q (q (q (w 0x44355801f0072 0x75c47c4011807e 0x184438f8524803f 0x1cfc00f8717085a) (w 0x12e429240398302 0xe60eb803909c6 0x1c7400884290dbd 0xfe228871d06e6)) (q (w 0xfc44a839f0959 0x257201fc1cb0e7e 0x72c25c83b30e3e 0x22141a980ec80c7) (w 0x12ac031871d0916 0x1cdc3a386ab007e 0x10dc36f81cb0972 0xe4345873f0a4a))) (q (q (w 0x117c399403f8486 0x1a403586df086e 0xe4345873f007e 0x13201fc2430e6e) (w 0x1f443a1404d8382 0x1cfc026852480c7 0x175441e839880ef 0x1fe25c89de80f3)) (q (w 0x60439f821f0a49 0x23e03c8600811b 0xecc1e684f913c9 0x246424871f0726) (w 0x4401f808f13a9 0x9c40e980770dbe 0xf6c04681d90e6a 0x1143a282430e6e))))))) (q (q (q (q (q (q (w 0x26d201fc0390d16 0x180432c8337114a 0x4401f846f00f2 0x1cd413880770dbe) (w 0x1cdc1ed808d03b2 0x1a2c02287450486 0x164031403f8072 0x44048873b0e92)) (q (w 0x1cd4138818108aa 0xf6c36f826f03b2 0x1143a282430e6e 0x74c03b80390d16) (w 0x13740164059811a 0x1642ec83b709b6 0x9bc01f84f91026 0x1143a282430e6e))) (q (q (w 0x2340ec81d30e6a 0x4439f80390d16 0x92a016c0770dbe 0x6e434940398642) (w 0x1d3a01fc995055e 0x1163a586cb0362 0x16617782f50015 0x3a031c4fb0029)) (q (w 0x5203bc7030346 0x6dc12f407993a6 0x2343f5875a811b 0x6bc3c0408d8272) (w 0x6bc34d408f929a 0x2ec22940918daa 0x24e14e82570182 0x1d1434582810145)))) (q (q (q (w 0x25e39f83d707b2 0x10141d9846f082d 0x1d243e585ca8133 0x21e4364812d0dbe) (w 0x34c008871f0932 0x1cf422883b3089e 0x1cfc049841f0132 0x1bec42580ac8137)) (q (w 0xecc44f8529086a 0x1cfc04982570536 0x28c14281e4813b 0x225c00e826f0142) (w 0x5fc0698069089e 0x175436f801102fa 0x114426a8635029e 0xef41e2843505d2))) (q (q (w 0x5140a984cb084e 0x4420b809d025a 0x1cfc04982b10766 0x1cf420e849f099a) (w 0x54c21384350132 0x105a054c73f0126 0x2a41d9841d013a 0xeec04b8904813b)) (q (w 0x1f641ad87370e7a 0x7422884050132 0xa4421a836706d2 0xe4c0a9835d084e) (w 0x27425684990136 0x4412b82b10126 0x1c4a04bc3b30e7e 0x1c0a04bc097069a))))) (q (q (q (q (w 0x26e03e80810c6e 0x135a04ec27b0029 0x1e2c35087d5035e 0x2e60a581048153) (w 0x48a05dc99b0dfd 0x7142f34035806a 0x33e41b814b0206 0x3560a4814d0df9)) (q (w 0x3862ce85b70f1d 0x1c7a076c0950029 0x38438841118972 0x38610382050402) (w 0x1c0a08dc3210685 0x139422c411d9332 0x4864c187ac823f 0x28a01cc0e10071))) (q (q (w 0x1dc2f640a384b2 0x4de0dd880480ef 0x2a0a0c14313bd 0x5bc19383290026) (w 0x3843e2805d03a2 0x3fc08381150282 0xd1202ec0830006 0x9a400a41078466)) (q (w 0x4640e88106822b 0x41e041800301fe 0x23c40a0c0e1110d 0xc07f8119020e) (w 0x16c02c41078106 0x3fc0e881070256 0x38402e80830006 0x744058833c80b7)))) (q (q (q (w 0x41c4bc800a820f 0x32c08981d1067a 0x20c00180ff00b6 0x744009405b81c2) (w 0x504041800301fe 0x8cc08a405b80b6 0x58c02c812b045a 0x12c0e883290282)) (q (w 0xcf2083c0e100a2 0x44e0e882f512f2 0x86c139805911e1 0x5407080030106) (w 0x12c02881070226 0xc07f805d00b6 0x38411a40518106 0x38429486da80b7))) (q (q (w 0x41e070835a80bb 0x1f12089c0e10fb1 0x3843f7411981c2 0x58607083e48283) (w 0x11e20b1c0e11129 0x384006416981c2 0x2e070800a801b 0x14a2003c0e1000d)) (q (w 0x384308416d81c2 0x5c6070836482df 0x149a0c0c0e108f9 0x3842f2418581c2) (w 0x64e07085e2830f 0x202a0d7c0e10e2d 0x38406e41b981c2 0x706070837e81bb)))))) (q (q (q (q (q (w 0x13d20e1c0e108a5 0x38444141c981c2 0x79607088ae83b3 0x12ca100c0e108d1) (w 0x384450420381c2 0x81e07083b6840b 0x132210dc0e105e5 0x3844d6422181c2)) (q (w 0x8b607086648447 0x133a119c0e10f71 0x3841c6423581c2 0x8fe07087b6847b) (w 0x872038c0e100e1 0x384125421d81c2 0x87e070821e8483 0xa22112c0e10449))) (q (q (w 0x384156424381c2 0x95607083388497 0x244a12cc0e10541 0x3841c8425d81c2) (w 0x9c6070837484bf 0xd7a13dc0e10759 0x384079427f81c2 0x2d607080b481e7)) (q (w 0x14e2140c0e1086d 0x38400f428581c2 0x136070804c803f 0x24a02cc0e100b1) (w 0x384204409381c2 0xa262a5871881c3 0xa243b5859d0ed9 0xa2e26588e28513)))) (q (q (q (w 0xdba14fc2750ded 0x9ec3b342a1829e 0x9ee0bc819d12b6 0x520dec1bd0691) (w 0x66c37142a98cee 0x6ce0d986af0d1e 0x1b6426684a10151 0x1bd409e823e8153)) (q (w 0x6dc0ce86d90f16 0x26120cec1910352 0x1fe42c742ab91b6 0x1e7405787a90cda) (w 0xf441fc82d90842 0x1dcc08384510a8e 0x230c27084e30f5a 0x122447084610ba6))) (q (q (w 0x1a8413d84b9044a 0x1bd40cf819b0f16 0x123c0c8870f0556 0xa240ce87670eee) (w 0x12dc1428710815f 0x1b9c038827d063a 0x69c3c586a1130a 0x2bc36c895b0356)) (q (w 0x1c60c8819d0ece 0x66c3c5805b0d41 0x2be37a895b033e 0x21e411a852b0539) (w 0x69c10286a1095a 0x14f402686d9090a 0x13605783b30322 0x6a436c813d11a5))))) (q (q (q (q (w 0x2bc1d9804d0ece 0xa440398808809b 0x1a843b3891f0646 0x6ac0da81b70db2) (w 0x72c057804d0f16 0x1364ef82bd00e2 0xecc106864302c5 0x1ce1d385d280e3)) (q (w 0xafc14685470001 0x54c2e9419d8b82 0x113c05f836b03e2 0x162c00083b30386) (w 0x6de0698682836b 0x79c0f585050e09 0x7ae22e84d883cf 0x16a2112c1db0709))) (q (q (w 0x54c2f942358b6e 0x544456427b82a2 0x1e2412c869c84fb 0x1bcc4b38199032a) (w 0x67c03742858dae 0x3843d3878905b2 0x1be24f845108e6 0xa140cf84b90f11)) (q (w 0xf742ee429d8de6 0x9f445680050557 0x153c32242ad8012 0xf7415682bb014a) (w 0x9f41fb88ad000a 0x9f442a42ad8012 0x27d400a80c30012 0x9f42ee83a68187)))) (q (q (q (w 0x3940e040c38186 0xab406187528383 0x6bc0b083fe8187 0x139445d8853081e) (w 0x77c24182f91232 0x77e061823482c3 0xf4a055c2890155 0x77c2f9427d8512)) (q (w 0x9ec223831483bf 0x1e4a144c1df046a 0xa5c265811910b2 0x227c07f88bf074a) (w 0x9ec223861d0932 0xa5414d80510766 0x25fc14481df046a 0x70a0efc08301da))) (q (q (w 0x10ac00a428984f6 0x77c1448234852f 0x12b41de892e83bf 0x13c434e81db0fb6) (w 0xa4410b81190f12 0x225c3b8843508a2 0x761d9844f003a 0x1144156c5cb0f51)) (q (w 0x26215ec1df086a 0xaf43c48201014a 0x1aec33a85d50c6a 0x235c227836b003a) (w 0xecc0418745112e 0x250a00ec1df086a 0x10d4236820500e2 0xab43c4420183be))))))))) (q (q (q (q (q (q (q (q (w 0x5f42ea86350402 0xa14228801d01a6 0xc36b8157086a 0x5e409681df000a) (w 0x740a28234803b 0x1bcc0a78234803b 0xa3415f401d803a 0x15cc32083d50bfa)) (q (w 0xa7416c806f09aa 0x1aec37987890f4e 0x127c06e80e100ba 0x114406980ef01f2) (w 0x12740e18499113e 0x7411a83b3086a 0x20c3a281df000a 0x1fa4020817c803b))) (q (q (w 0x18242e385d10156 0x1aec26a86bf0c82 0x3bc24f805d0e8a 0x126444f80d301fa) (w 0xecc38587910386 0x5e421a84510186 0x57c26a4041834a 0x17542e78635021a)) (q (w 0x35c3de86750bae 0xb2a02ec1a505a6 0x1ea2037c29901fa 0x1aec174810f072a) (w 0x4b40a286d700ba 0x1e2400e87630082 0x1bc3a2843508a2 0x1bca020c3b30052)))) (q (q (q (w 0x10614880410542 0x19541bc87f109d5 0x5421583bf01e6 0x1bcc07f865d0d3a) (w 0x127c263877101da 0x111c1c9804f074a 0x17cc24e84990702 0x1e24020827b0512)) (q (w 0x10aa020c0c30766 0x5426380430a62 0x10d42f98447009e 0x30c24e849901c2) (w 0x741d980410222 0x1afc0ce80a480bb 0x384237874500e2 0x85c07e85d70132))) (q (q (w 0x4b413d817d086a 0x743b1819700ba 0xecc02081110dae 0x212c4a1401d81a6) (w 0x7437980f90be6 0x29200ec0c30766 0x264070836b00e2 0x7414484ef089e)) (q (w 0x7611a83b30082 0xec2020c00900a1 0x20c25440518346 0x1be041851480bb) (w 0xf2038c083019d 0x1ac449a403d83fa 0xecc24c409981be 0x30e06c80928157))))) (q (q (q (q (w 0x2024238813f0f91 0x1b0402587cf0896 0x70c0258881015e 0x1f6a067c2910766) (w 0x1a842568809005e 0x1f240d18171027e 0x235c08c84710f16 0xecc06781c309de)) (q (w 0x2bc36086f50322 0x37623888ba819f 0x1b02067c0cf13bd 0x3760c880af01ba) (w 0x1b040d289cf0ecd 0x1e2c0d186a1033e 0x37606e87c90dea 0x9fa079c9cf0f91))) (q (q (w 0x3740c880f303ca 0x69400f878a81e7 0x1bd4079876713ae 0x37405786c10232) (w 0x27441ef8448803f 0x81c25f838906fa 0x1e2c02a827f0972 0x6840d186d90ece)) (q (w 0x46400f86a1032a 0x33c06e80af0d82 0x200fc6f50322 0x15600a82990a96) (w 0xa0a067c0810029 0x36c06ec77712d6 0x179a079c7770d82 0x209c30288090296)))) (q (q (q (w 0x26143ce80f3002a 0x152c08540fd89fa 0x15a086c0150217 0x20cc1e288090c32) (w 0x101c0a788ab002e 0xf2c1c9810d1302 0x540dd8363099a 0x1ddc1ec80f301fa)) (q (w 0x20bc0db887880af 0x18d426b80a9093e 0x187c41e89850bf6 0xf6404283c900ae) (w 0x3f40dd877706c6 0x844252405781e6 0x261431a84d700e6 0x2042d88809107a))) (q (q (w 0x15c034818300fa 0x133407e81bb002a 0x15e079877707b2 0x15c37a80df050d) (w 0x72c11540578eee 0x2034069812d130a 0xd8c1ec86f5050e 0x20602b87490eee)) (q (w 0xb1c16480e303e1 0x484417824d05da 0x136427484ed0d82 0x1ddc41e863503d6) (w 0x42a02ac055099a 0xf2c00a8069105e 0xd8c1ec80550b62 0x20402b87490eee)))))) (q (q (q (q (q (w 0x2160698055930a 0x21406e80e900a9 0x15602b87490102 0x1d8c37183770d1d) (w 0x92c18940578ebe 0x20609d87c70642 0x1b82042c1910d4d 0x1d9a054c74b034a)) (q (w 0x4aa06ec6f5034a 0x241a071c2fb0302 0x1442074c2d901ae 0x22a079c27504e6) (w 0x1e207ec0ef005e 0xc843904079899a 0x67c4b480790217 0x24c02781f280f3))) (q (q (w 0x247c15388db093a 0x14f41d98083027a 0x224c45482d6821b 0x277c0c8853d021a) (w 0x5203cc0790356 0x72c03c410d885e 0x43e4a8801480f3 0xb02088c3051309)) (q (w 0x1e603c84cd03ba 0x54090c54b0165 0x8cc28f84e28257 0x1a840d386d882af) (w 0x2544c0415f8b36 0xc620bec01502f3 0xfbc0d7816307c2 0x153c2a881570b36)))) (q (q (q (w 0x6440be8361015e 0x55e19081f4815f 0xad4324807f00c9 0xd0413b894d00cb) (w 0x207c0cd81570686 0x2bc47b83610322 0x194313415782fa 0x207c1a1834104ee)) (q (w 0x2bc47b81570216 0x1e4090817d0322 0x97c2704065802a 0x1940e5847109ca) (w 0x1d400a40798322 0x644248806480eb 0xc9c1948710815f 0x13dc2cd80928217))) (q (q (w 0x42e19383290216 0x42a090c2250029 0x64403180af0106 0x2740c8811b0e9a) (w 0x189c0cc8784815f 0x644031410b8f02 0x1ba44f080928237 0x233c3e4859b0b3e)) (q (w 0x20c0c882f50216 0x55e057807900ca 0x43e0ab8191021d 0x4aa0abc18f0f0d) (w 0x664107418180f2 0x43e08780af0302 0x43c18f85c30215 0x46c03c80af00ca))))) (q (q (q (q (w 0x192042c09d010a 0x1e40428513094e 0x87401a8006813b 0x7b4439403581de) (w 0x10403b40af8322 0x214289806501ca 0x1a64394404180f2 0x42e289832905ea)) (q (w 0x1e404280af00c9 0x34400640af8082 0x5cc0bb804700ee 0x64405782f50216) (w 0x1e4042851300ca 0x34401a4047813a 0x144c0328191008e 0x5404e8079010a))) (q (q (w 0x50c09f8076806b 0x3bc01b40478a26 0xcec02c403788ea 0x112420a834300ee) (w 0x8f4092810b0706 0x11d401b8041008e 0x1940c88171097a 0x27403c80850a26)) (q (w 0x3cc00a4035806a 0xd601a89de8083 0x1da023c1930029 0xcf202cc0070016) (w 0x64402c83290082 0x144c01a80c9013a 0x1de03c808500ca 0x1dc03281910025)))) (q (q (q (w 0x164068801480ef 0xd4064807705ea 0x21404e851300ca 0xbd433c403580f2) (w 0x3605b800d091a 0x1660f981f10865 0x1dea03bc0cf0ff9 0x7c40fb82570b3e)) (q (w 0x12c00681f31012 0x1dc07582f10ffa 0x360c88065006a 0x86423b812f07a9) (w 0x340fc83fb017e 0x6443fe804b00ee 0x36032803505e2 0x48c23a801b04d9))) (q (q (w 0x1a9c1a082b9024e 0xd407581910ffa 0x3403282ef03fe 0xf0404f400d8396) (w 0x151c0da401b814e 0x12e3028014806b 0x3e406781910319 0x18444e80a080cb)) (q (w 0x1c1b3886a80ef 0x17e030805f020e 0x1442030c1911399 0x340c8806109ca) (w 0x340c8811f00ca 0x64408f406180ca 0xda03cc065001a 0xde273820702d6))))))) (q (q (q (q (q (q (w 0x4a409280cd00bd 0xdc288802f01fa 0x644030807901de 0x253a01bc065001a) (w 0x340c8803709ca 0x2a43a7403780ca 0x1444017807680bf 0x6442388119129e)) (q (w 0xde01b8065001a 0x1864e2805b0365 0x3401b807788b2 0x81c270403780ca) (w 0x6cc28880f708e2 0xe24032800d0322 0x16c4e24079806e 0x3403c802f08b2))) (q (q (w 0x34030402f80ca 0x1fc270405b80ca 0x64402d807988e2 0x1fc21d84e080ff) (w 0x3bc238808b024a 0xbc002819100b6 0x8c40208006800b 0x41c00d80fd0252)) (q (w 0x494066844d05be 0x253c22c802f01de 0x140c8800d0a22 0x9e400a404180ca) (w 0x64409180cb000e 0x16e288894f08b2 0x16c1598231000d 0x644011801b04a6)))) (q (q (q (w 0x10408c80ef005e 0x194002851108b2 0x249422c4007801a 0x6e0068065000a) (w 0x6c23083b30e99 0x248c1574007800e 0x7c2cf89bc8037 0xc00380239092)) (q (w 0x44c0b780ef129e 0x1422c804108d6 0x1e0068065006e 0x44c07780030045) (w 0x253c01b816f08d6 0x19400284590082 0x11842564023801a 0xf04003802302b2))) (q (q (w 0x5bc23581190226 0x1422c894f0082 0x6440018065006e 0x39400f4005801a) (w 0x1e00684590012 0x138200fc0dd0f15 0x57a011c4b90502 0x139425a8271035e)) (q (w 0xbe1b0819109c2 0x88c24b89a90dfd 0xbc233816301c2 0x3ec011853d000a) (w 0x340c8818901d6 0xd842ac89e68047 0x17fc0d681a9001e 0x8c0a6813d02b6))))) (q (q (q (q (w 0x64429e8005001a 0x142d380d4801f 0x622011c00f0766 0x142ff81a90ab2) (w 0x26a2017c1910a7a 0x64401787ff0abe 0x69c2af868e805f 0x1b3437f87ff06c2)) (q (w 0x14f4002800d005e 0x2d4121402f8322 0xbc3ff84b90bb6 0x644007840d0046) (w 0x4f405d8540801f 0xbe04d80148047 0x276a01bc00d00ed 0x39412440418322))) (q (q (w 0x3e007874c80b7 0x1340084065806e 0x23406281bd0b42 0xdc032813911f6) (w 0x128c0114037801a 0x340c8853d0386 0xb8c0224023800a 0x152402d870105ce)) (q (w 0x265415781b1007e 0x3401a80230b16 0x118401b80eb000a 0x12e4106400f801e) (w 0x34098874d0ba6 0x8e01b8471001e 0x1c4e081e90239 0x17c00d85a10b56)))) (q (q (q (w 0x3c23081310046 0x24a2003c005001a 0x47401d838b009e 0x104444f81c102e2) (w 0x6440a283b30156 0x14444a78459000a 0x72c4ef8007001a 0x140848060800b)) (q (w 0x1041b0400f801a 0x8b200dc005001e 0x724002801b07ea 0x6e002800f06c2) (w 0xd8400d807901ed 0x340c88005001e 0x360828014800b 0x1600380ed0009))) (q (q (w 0x644040855f0121 0x62407386b8800f 0x1c0a781ab0c16 0xa6c040858b0daa) (w 0x1e27680010322 0x1f7403781490745 0x1e0008191000e 0x75425385c310e1)) (q (w 0x68c0cf869b0d72 0x133400386f102ae 0x181c15380f4800f 0xa9c114400f8fba) (w 0x1b54007829b0b16 0x27044e489bf0362 0x427680070ec2 0x1ba003c191099a)))))) (q (q (q (q (q (w 0x71400087dd0c0e 0x714025400f860a 0x182c0a580bc8037 0x3c3a8801b104e) (w 0x1ac1a8400f838a 0x1df40ed83b30d36 0x1e7c1eb859f1182 0x27d428b88710ede)) (q (w 0x3c3788007118e 0x11dc17c87a506ae 0x30c0a9860a8037 0x162c17483810126) (w 0x185c041801b014a 0x245a00dc4ed08ee 0x24c418c869b0076 0xd44228806900d6))) (q (q (w 0x15cc3b783d7051e 0x61c1d9843d13ea 0x54000858b049e 0x3c378800701b2) (w 0x1e7c05284ed0f46 0x6e00d888b075e 0x29400d80930b15 0x6e4bf84ed0106)) (q (w 0x21c412382771211 0xc4c0ba82510092 0xd1c1908145052a 0x12bc36a85d303a2) (w 0x1e9424f84ed0b16 0x1a6c028856c8047 0x116c3d18015044a 0xccc1b1856c806f)))) (q (q (q (w 0x135431a88170886 0x1d0c06f8023000e 0x1dd400786f10106 0x8c01b80150036) (w 0x1bc400d877501be 0x3e0418743001e 0x24c061809501fd 0xd3427684ef086a)) (q (w 0x133439384510106 0x5e4081401b801e 0x3c041814d106a 0x3fc27684ee8047) (w 0x2404180030046 0xf5c28e4009801e 0x15142a7879f05aa 0x1dd400786b90ede))) (q (q (w 0x8c3788009006f 0x17d44a3400993ea 0x1514146879f057e 0x1e8c16c80070002) (w 0x20c3a1800f0d72 0x8c06980348047 0x1e7c1eb846509da 0x1e8c24382d90a8a)) (q (w 0x20c3a18007099a 0x1dbc00d800f0d72 0x201a011c00913ea 0xecc208863d029a) (w 0x5b41d084ed0006 0x8c004800f0106 0x1c401b86dc8013 0x264fa8009130a))))) (q (q (q (q (w 0x1e6c3cf898b0edd 0x1c2a785450aa2 0x1ae43ba80db0036 0x3e0418743001e) (w 0xa40c9830d04d1 0xecc2a881bf0522 0x13b44c283dd052a 0x162c004800f0002)) (q (w 0x80c00a4009802a 0x6e1f18208801f 0xeaa004c0090f0d 0x138411f806d0286) (w 0x52011c4b909c6 0x15435040298862 0x20fc0bd88ee806b 0x7c201bc45b07ae))) (q (q (w 0x114421a82bb048a 0xecc1dc88b3093e 0xfe043827c8077 0x78427089cb0409) (w 0x95423f82048083 0x87419e40418082 0x1e0038786808b 0x52024c39b0029)) (q (w 0x1f400a40518426 0x16e133801480ab 0x5202fc2630029 0x98400a406184ca) (w 0x1b60c3801480cb 0x52037c7150029 0x7ec00a40778526 0x1f641b801480f3)))) (q (q (q (w 0x5203fc8e90029 0x200400a40818a62 0x10e02180148107 0x5200bc0170029) (w 0xe7400a4085842a 0x22e09b8014810f 0x52038c0710029 0xa7c00a408d8172)) (q (w 0x224c025888e802b 0x20940e740918322 0x2560d780f68127 0x644017809311f5) (w 0xc64499409380f6 0x7a04dc46f0766 0xd43ce401f8b3a 0x2761f98984806b))) (q (q (w 0xc5400684f310cd 0x2612006c985077e 0x16cc4c2409f863a 0x29e1ee89848143) (w 0x2612054c1531309 0x5144c240af82a2 0x2de0a78984816b 0x261205cc14b1309)) (q (w 0xc244c240bb861a 0x2fe09d8984817b 0x2612062c1471309 0xc4c4c240c9861e) (w 0x33618889848197 0x2612068c3151309 0x22444c240d58532 0x376285898481b3)))))))) (q (q (q (q (q (q (w 0x2612072c31f1309 0xc944c240e7860e 0x3b6185898481d7 0x2612077c1110fe9) (w 0x96c4c240f3917e 0x3de212898481eb 0x261207cc5191309 0x115c4c240fb9096)) (q (w 0x4164d3898481fb 0x261203ec07d1309 0x243c4c2400f801e 0x10e02189848213) (w 0x2612085c52f1309 0x93c4c2410f8e1a 0x44e12089848223 0x261208cc21f1309))) (q (q (w 0xa944c2411b8546 0x47e1558984823b 0x2612091c3bf1309 0x1f5c4c241258c06) (w 0xe601c8984824f 0x2612094c2971309 0x2344c2407180e2 0x4be4178984811b)) (q (w 0xaea00ec01d1309 0x4de09380a707ee 0x4e612b80bb037d 0xb5422d80371215) (w 0x2cc162895f133a 0xde38e80ad1286 0x72c06e89f50272 0x8e209dc5b7014a)))) (q (q (q (w 0x23bc43384510816 0xb541eb80df0176 0x2cc162895f0002 0x3dc0ec80ad1286) (w 0x27d409c871d0276 0x16dc05280d901ba 0xb7402c41398396 0x1661d980c30562)) (q (w 0x912014c0690051 0xecc02c8583083a 0x38a02cc2b1087a 0x59c20f81850706) (w 0xa2c0b6810701d6 0x227c00180ff108e 0x32c0df81c30156 0xf5c01d40e38766))) (q (q (w 0x2cc162895f01ae 0x2a405382e9044e 0x16400d80e3025a 0x25c06182570562) (w 0x72c2db80a5003a 0xb0a00ec9f50272 0x171c06f80c70052 0x16743b040298bfa)) (q (w 0x14cc19a80ef0077 0xd204bc31704d6 0x2cc00481210b3a 0x182404b80288013) (w 0x21842224035851a 0xd431186310f66 0x125201ac0df0196 0x100c24f86210032))))) (q (q (q (q (w 0x24d404c83b90bb2 0x89c0048035025a 0xb541eb80df0a3a 0x2cc162895f0002) (w 0x1c7401b80ad1286 0x16dc09c89f5003a 0x39c02286c08013 0x16744e3804d010a)) (q (w 0x64403981110002 0x3642db80070022 0x1c00f800901ba 0x1f22008c0090b6e) (w 0x7c003809d0b3a 0x242db80070022 0x13b406a8000800f 0x1e2db80070013))) (q (q (w 0x4617589970215 0x257a00cc5b70011 0x18c42e380ad018e 0x1e4458006803b) (w 0x7e07385650219 0xd63c5859f0ef1 0x82003c00713bd 0xb8408540218b6e)) (q (w 0x4406c805f03b2 0x4cc02d85748023 0x2dc4fa8867001a 0x1c0be85b7011a) (w 0x116c043403789d2 0x251c4458942808b 0x100c21f88170c6a 0x114162841705aa)))) (q (q (q (w 0x2940be871d0826 0x1c01b80b70b6e 0xde2db80b313ea 0x7dc0fc809d011d) (w 0xbc03c81ef0e06 0x62c017c65f019e 0x644024808300fe 0x1c05b85b7006e)) (q (w 0x20200cc01913be 0x1c402a81030116 0x29c094812700fa 0x5f400084ed00e6) (w 0xde2db8007016e 0x89c4a1845d12b1 0x222c06982d5058a 0xdc0678017025e))) (q (q (w 0x5f438e89f50b6e 0x277c0958007016e 0x62c2db802e802f 0x2dc024808300fe) (w 0xbe00b8191000e 0x39407b82a90441 0x62c07c80a50126 0x13a40c8817d0b6e)) (q (w 0x640038017005e 0x9400a8964806f 0x2ec053806f0096 0x16dc05280f70836) (w 0x5f4048807b031a 0x5c01784e90322 0x31405c80bf0032 0xbc01a8007006e)))))) (q (q (q (q (q (w 0x44078812e802f 0x43c092401181ba 0x1c00c80210022 0x16dc0064007802e) (w 0x3405084ec801b 0xf8c24c400d93ea 0x3ec08f4011896a 0x3840138417014a)) (q (w 0x1c00883b30156 0x6606e8136802f 0x13e416a815d0159 0x2c08a885d0416) (w 0x1c744fa80f300da 0x100c1468123002e 0x6406880f503e2 0x1c00685b7014a))) (q (q (w 0x17e431080568017 0x13e415f82c5026a 0x4640e981d705b6 0x1c740058081005a) (w 0x21c18b89f5002e 0x64068888b051a 0x3409485b7014a 0x208c056400b800e)) (q (w 0x2c034895f05aa 0x27d400b871d0806 0x15941e1800d0b6e 0x29400380110252) (w 0x2005c00d0b6e 0xeac26f402181ce 0xc431840258936 0xd74222895f015a)))) (q (q (q (w 0x13e416682370056 0x1c7442e833f0202 0xb612c84fe804f 0x18c42fe86730eca) (w 0x37c411844500d6 0x257c16282d5015a 0x3c066828d004e 0x7c02d806500c2)) (q (w 0x5c38e80070022 0x2c00188670806 0x9e00689f50b6e 0x257c16a84630851) (w 0x217408a822700d2 0x3cc023818500a2 0x34409180870e3a 0xc601d8766805f))) (q (q (w 0x257c05680df026a 0x32c1468317005e 0x2c013808701a2 0x27d400b871d0b6e) (w 0x2442005c007001a 0x277a006c047013e 0x24d4137400b8016 0x2ec000401782fe)) (q (w 0x2b2013c00b0b6e 0x55419f895f056e 0x2d40968433051a 0x16438e811d0152) (w 0x16dc052800b004e 0x2c4042402f8396 0x16dc0e5811d005e 0x2f4000402f804e))))) (q (q (q (w 0x16bc0168226806b 0x2b416a80e90696 0x1c744ce82c51286 0x4b401a80c9051a) (w 0x29402c8027005e 0x2c0e589f50b6e 0x222c2db895f000e 0x1392005c5b70b16)) (q (w 0x140c88023012a 0x64400f8112800b 0x23dc0d7803c803f 0x7c06881850026) (w 0x46c0088141096e 0x64408980e50072 0x1a008c0070b16 0x440988191047e))) (w 0x162c00581cb0b6e 0x3447b40118b6e 0x3b4093834300c6 0x3605780b50322))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1917106),(2,38884482961152637931884829365798592545),(3,1884384),(4,1917111),(5,1117019163640184864),(6,68010157896515922791981089),(7,103365368561778),(8,1117019163640184986),(10,779216205164716167),(11,708163968866211079652318109722),(12,1017933923785687154),(13,1121520566727778418),(14,103674022927922947239968782),(16,15705022635),(18,579423948580465091055545696394),(20,1072109273029487190215082901535),(24,15705047104),(31,2292159898610926774228281016590370),(32,9187491979032991629457),(33,14698299531),(36,120407261962379),(41,1121530462131069129),(43,6774919088358833793343727323439168),(46,8301998709603233382423),(50,1450155),(54,869293696142942354),(57,1917075),(58,9731956875),(59,136902151209129),(62,10671538315),(64,475426103545983897422303182982),(68,711647914283884559),(77,616563661100772963575582539890),(81,62871116281949231200190600),(83,98415552807026),(84,14698111115),(86,15704965174),(87,14698111123),(90,14698127515),(91,14698143899),(93,12013887643),(94,12685041819),(96,124255217016946),(101,12617859226),(103,10671480967),(104,11946770586),(108,1417387),(110,1400971),(121,106114483306650),(122,93468824330354),(123,136904365744242),(126,120960977100914),(128,963870386419859607),(129,963870386017198219),(130,120960977576075),(132,864790096448290970),(138,96768433111182),(140,123709756276893),(141,106115020046450),(142,106115020177522),(148,103364428873842),(151,120407194779790),(152,105563720744993),(174,26297162157928486757777430),(176,9187559536325937012850),(178,846820507706706249576388157522),(180,136904298930380),(190,1761439),(194,98968060395688),(215,123709286916241),(220,1013431426891784399),(225,986406526230118514),(229,115),(236,98967590625448),(243,1612415116274950179),(258,123709890977992),(269,1121498023584948377),(275,15704719384),(279,9187451427393482580082),(284,136905573990569),(299,1017933926738837618),(302,1121520016233693344),(303,1013431426623348850),(349,124258908258418),(354,15705161806),(362,1053968770467029063),(382,75264635255000071962632344),(426,12618117929805699014681),(473,120410953375858),(499,684627416971264024),(517,134704335839346),(524,9187491979034468393074),(538,986407080079450226),(605,75263786704774878870053000),(617,9150598470542459920441),(628,1785971),(630,1917043),(631,986407080079573106),(636,963870386419859479),(657,1080992019110232232),(665,864795044317896860),(709,1917146),(727,34155069304946488477171729),(731,235),(736,3449143),(751,26296202859679909463449614),(760,1121515067961442473),(766,3547447),(784,3481935),(791,1544765462205054998),(799,75264118786712700272099528),(815,8634062628074900676755),(825,11437373169657520209951),(867,1121502421899878560),(882,128652525150224),(910,1753174),(970,1121514518809747640),(1017,19647258394216945615552526),(1034,26599578080260235488083990),(1056,106115489988665),(1075,8634062630277010899082),(1093,241),(1102,9731956871),(1103,120410617782426),(1125,65289927304997659861041304),(1136,1013430876196315281),(1147,711654513233231905),(1155,16926990841650492131721238),(1173,62870636635062723996123271),(1178,10551929453568162258970),(1179,12322933991431280402446),(1185,16108044400),(1189,15704653840),(1199,15704768542),(1215,231),(1230,16644915320),(1250,864778000343957537),(1251,128652659474566),(1264,227),(1274,207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x405e806d0685 0x644057800d023a 0x440e585b70016 0x362db858b000e) (w 0x3409880b50b15 0x2e00585b70022 0x3640ec802100ed 0x172006c5b70236)) (q (w 0x18fa008c0d30386 0x452009c3b30f2a 0x8bc24e8867009e 0x110c22284510806) (w 0x2b401482d50c62 0xbdc14685b712be 0x34408d80f3030a 0x27d400880130e3a))) (q (q (w 0x3cc0c282f70d8e 0x1b42c580d10236 0x16dc00680f501a2 0x1c00581cb0236) (w 0x13e423784ee801b 0x11bc21a401181a6 0x1b44208906803f 0x4056828d017a)) (q (w 0x3dc2db812d12be 0x4400689e10182 0x2c0e5888b02c2 0x362db858b000e) (w 0x1c72010c23b0a45 0x8e228846f02ca 0x97c12e81171195 0xecc0e182570026)))) (q (q (q (w 0x4e04d846f0832 0x10c1ff840b00a5 0x126424d8025076a 0x962db89f51116) (w 0x37402780810251 0x102c24e88670006 0x81408483870b26 0x27d40d780250972)) (q (w 0x278400d80f70b6e 0x764033892a804b 0x36406e801900ca 0xcc051401993c2) (w 0x32c040832f0a66 0x29a00cc1090032 0x42400c8075113a 0x86c2f881d88033))) (q (q (w 0x100c0ae402781b2 0x454001820b10ce 0x32c299828d0102 0x108c167803e8007) (w 0x177c1e787f30d2e 0x24dc221844503ce 0x18c4329806900ae 0x37c01480030c46)) (q (w 0xb144a180ad05aa 0x32c2998317051a 0x640f1802712be 0x12e425b82050212) (w 0x3401284df09ca 0x1c7407b85b71116 0x72c4fa89e10026 0xaa001c0070016))))) (q (q (q (q (w 0xb3410585950042 0xa3420586730586 0x257c00080ad138e 0x18c400e85fd00d2) (w 0x41407e84030046 0xdb40088101113e 0x11fc2418169040a 0x222c009871d0006)) (q (w 0x72c4f085b713ea 0x1b92001c0070016 0x18841e780890b5e 0x1764162894305aa) (w 0xf440d7895f002e 0x3604d84df0e3a 0x82c0c280151295 0x17042cc82c30a42))) (q (q (w 0x241c2d785d7059a 0x2b416a80df126a 0x81407b82c51286 0x7c38e80bb051a) (w 0x3424982bb014e 0x27d42db801b025a 0xc05489e11116 0x257c003800b0396)) (q (w 0xb5440a400d8b6e 0x120c008895f0e3a 0x4b4006845108de 0x72c2db89f50006) (w 0x16dc2c5800b000e 0x1425d88f68007 0x12d42db838907ea 0x139427081b9040a)))) (q (q (q (w 0x23da002c1910232 0x5a410289c511c2 0x464002847f0906 0x2c00184e90322) (w 0x58447b4005800e 0x64408c81310082 0x222c00285b70b16 0xe003800b0006)) (q (w 0x62c32f80cf138d 0x18ba002c0b70092 0xb54113835501b6 0x4146899d015a) (w 0x1c00281c709a6 0x16dc4fa817d0e3a 0x33c1f3400b8006 0x34c06d812f00fa))) (q (q (w 0x16dc005858a801b 0x1c0e380048017 0x3a008c5b70006 0x1104228823905fa) (w 0x102c067812f01a6 0x1c7443380a70806 0x40c03e400f82fa 0xb4c018401382fa)) (q (w 0x18c400685fd057e 0xa3400780ad044e 0x73427680730002 0x1c740088013000a) (w 0x1c005800302fa 0x16dc2c589f50b6e 0x405b858a8003 0x16dc00485b70006)))))) (w 0x12fe 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h61 h95 h97 h119 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z909 82),Z2063,Z3614⟩,⟨Z343,Z1224,Z2267,Z3895⟩,⟨Z561,Z1444,(R (R Z2615 u55 55) u59 59),Z3998⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1828 98),(R Z3016 u126 126),Z4130⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z981 18),Z2117,Z3684⟩,⟨Z401,Z1288,Z2332,(R Z3917 u126 126)⟩,⟨Z611,Z1529,Z2693,(R Z4025 u23 23)⟩,⟨Z785,Z1887,(R u63 (R u61 Z3128 61) 63),Z4159⟩⟩,⟨⟨(R u1 Z205 1),Z1058,(R (R Z2193 u47 47) u59 59),Z3764⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),Z2370,(R Z3939 u126 126)⟩,⟨Z652,(R (R Z1655 u95 95) u128 128),(R u127 (R u119 Z2834 119) 127),Z4044⟩,⟨Z807,(R u98 Z1944 98),Z3333,Z807⟩⟩,⟨⟨Z288,(R u119 Z1159 119),Z2232,Z3830⟩,⟨Z539,Z1424,(R (R Z2484 u111 111) u128 128),Z3965⟩,⟨Z702,Z1752,Z2912,Z4074⟩,⟨Z823,Z2029,Z3491,Z823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 (R Z916 u66 66) 82),Z2077,Z3619⟩,⟨Z363,Z1228,Z2272,(R Z3900 u23 23)⟩,⟨Z565,Z1479,Z2623,Z4008⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1838 98),(R (R Z3092 u59 59) u64 64),Z4137⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z997 82),(R u34 Z2128 34),Z3716⟩,⟨Z405,(R u18 Z1305 18),Z2342,(R Z3922 u23 23)⟩,⟨Z616,Z1540,(R u119 Z2729 119),(R Z4029 u23 23)⟩,⟨Z789,(R Z1900 u97 97),(R u63 (R u61 Z3138 61) 63),(R Z4164 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z1076,(R Z2218 u111 111),Z3774⟩,⟨Z486,(R (R Z1392 u95 95) u123 123),(R Z2380 u126 126),Z3944⟩,⟨Z657,(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2846 119) 127),(R Z4049 u126 126)⟩,⟨Z811,Z1958,Z3385,Z811⟩⟩,⟨⟨Z300,(R Z1176 u95 95),Z2252,Z3848⟩,⟨Z544,Z1428,Z2488,Z3971⟩,⟨Z714,Z1790,Z2948,Z4081⟩,⟨(R u18 (R u1 Z838 1) 18),Z2045,Z3500,(R u18 (R u1 Z838 1) 18)⟩⟩⟩,⟨⟨⟨Z88,Z948,Z2096,Z3637⟩,⟨Z383,Z1260,Z2307,Z3906⟩,⟨Z593,(R (R Z1496 u95 95) u125 125),Z2653,(R Z4016 u126 126)⟩,⟨Z777,Z1850,Z3112,Z4145⟩⟩,⟨⟨Z173,(R u82 Z1007 82),(R u98 Z2151 98),Z3724⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),Z2348,Z3929⟩,⟨Z620,Z1606,(R Z2751 u125 125),(R (R Z4033 u23 23) u126 126)⟩,⟨Z793,(R u34 Z1916 34),(R u61 Z3187 61),Z793⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1108 82),Z2223,Z3791⟩,⟨(R Z510 u66 66),Z1397,Z2448,Z3952⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2852 119) 127),Z4060⟩,⟨Z815,Z2011,Z3439,Z815⟩⟩,⟨⟨(R Z323 u23 23),Z1202,Z2256,Z3861⟩,⟨Z550,Z1433,(R u34 (R u18 Z2551 18) 34),Z3976⟩,⟨Z719,Z1799,(R (R Z2964 u123 123) u125 125),Z4110⟩,⟨(R u82 (R u65 Z864 65) 82),Z2053,Z3560,(R u82 (R u65 Z864 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z966,Z2109,Z3665⟩,⟨Z391,Z1274,(R (R Z2325 u111 111) u125 125),Z3911⟩,⟨Z599,Z1512,Z2681,(R Z4020 u23 23)⟩,⟨Z781,Z1867,(R (R Z3122 u123 123) u128 128),(R Z4152 u126 126)⟩⟩,⟨⟨Z184,(R u82 Z1011 82),(R u98 Z2160 98),Z3760⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),Z2359,Z3935⟩,⟨Z646,Z1644,Z2767,Z4039⟩,⟨Z797,(R u98 Z1937 98),Z3321,Z797⟩⟩,⟨⟨Z275,(R u82 Z1119 82),Z2228,Z3826⟩,⟨Z519,Z1404,(R (R Z2460 u47 47) u64 64),(R Z3960 u126 126)⟩,⟨Z670,(R u98 Z1739 98),(R Z2882 u55 55),Z4069⟩,⟨Z819,Z2020,Z3464,Z819⟩⟩,⟨⟨Z332,Z1214,Z2261,Z3868⟩,⟨Z556,Z1439,(R u98 (R u82 Z2583 82) 98),(R Z3982 u23 23)⟩,⟨Z724,(R u34 Z1812 34),Z2990,Z4124⟩,⟨(R u82 Z902 82),Z2057,Z3577,(R u82 Z902 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z910 82),Z2064,Z3615⟩,⟨Z346,Z1225,Z2268,Z3896⟩,⟨Z562,Z1446,(R (R Z2619 u55 55) u59 59),Z4000⟩,⟨Z752,(R u98 Z1829 98),(R Z3017 u126 126),(R Z4132 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z982 18),(R u34 Z2119 34),Z3688⟩,⟨Z402,(R u18 Z1296 18),Z2333,Z3918⟩,⟨Z612,Z1532,Z2696,(R Z4026 u23 23)⟩,⟨Z786,Z1892,(R u63 (R u61 Z3135 61) 63),Z4160⟩⟩,⟨⟨(R u1 Z207 1),Z1063,(R (R Z2195 u47 47) u59 59),Z3765⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),(R Z2376 u126 126),Z3940⟩,⟨Z653,(R (R Z1656 u95 95) u128 128),(R u127 (R u119 Z2837 119) 127),Z4045⟩,⟨Z808,(R u98 Z1948 98),Z3335,Z808⟩⟩,⟨⟨Z293,Z1167,Z2233,Z3831⟩,⟨Z541,Z1425,(R (R Z2485 u111 111) u128 128),Z3966⟩,⟨Z703,Z1763,(R u61 Z2917 61),Z4075⟩,⟨Z824,Z2031,Z3493,Z824⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z917,Z2089,Z3620⟩,⟨Z378,Z1230,Z2273,Z3901⟩,⟨Z587,Z1481,(R u119 Z2633 119),Z4009⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1839 98),(R (R Z3093 u59 59) u64 64),(R Z4140 u126 126)⟩⟩,⟨⟨Z139,(R u82 Z998 82),(R u34 Z2131 34),Z3719⟩,⟨(R u1 Z411 1),Z1311,Z2343,Z3923⟩,⟨Z617,(R Z1548 u126 126),(R u119 Z2738 119),(R Z4030 u23 23)⟩,⟨Z790,(R Z1901 u97 97),(R u63 (R u61 Z3139 61) 63),(R Z4166 u126 126)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1087 18),(R (R Z2219 u111 111) u123 123),Z3784⟩,⟨Z497,(R (R Z1393 u95 95) u123 123),(R Z2381 u126 126),Z3945⟩,⟨Z658,(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2847 119) 127),Z4050⟩,⟨Z812,(R (R Z1979 u47 47) u55 55),Z3388,Z812⟩⟩,⟨⟨Z309,Z1182,Z2253,Z3854⟩,⟨Z545,Z1429,Z2513,Z3972⟩,⟨Z715,Z1792,(R (R Z2959 u123 123) u125 125),Z4093⟩,⟨(R u18 (R u1 Z840 1) 18),Z2046,Z3501,(R u18 (R u1 Z840 1) 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z949,Z2102,Z3639⟩,⟨Z385,Z1262,Z2309,Z3908⟩,⟨Z594,(R (R Z1497 u95 95) u125 125),Z2654,(R Z4017 u23 23)⟩,⟨Z778,Z1852,(R (R Z3118 u123 123) u128 128),Z4146⟩⟩,⟨⟨Z174,(R u82 Z1008 82),(R u98 Z2154 98),Z3756⟩,⟨(R u1 Z426 1),(R u82 Z1325 82),Z2349,Z3930⟩,⟨Z622,(R (R Z1629 u31 31) u64 64),Z2753,Z4034⟩,⟨Z794,(R u34 Z1922 34),(R Z3203 u64 64),Z794⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1113 82),Z2224,Z3792⟩,⟨Z512,Z1400,(R (R Z2456 u47 47) u64 64),Z3954⟩,⟨Z664,(R u98 Z1735 98),Z2871,Z4061⟩,⟨Z816,Z2014,Z3445,Z816⟩⟩,⟨⟨Z328,Z1210,Z2257,Z3863⟩,⟨Z551,Z1436,(R u34 (R u18 Z2557 18) 34),Z3977⟩,⟨Z720,(R u34 Z1802 34),Z2965,(R Z4113 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2054,Z3566,(R u82 (R u65 Z866 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z967,(R Z2112 u97 97),Z3670⟩,⟨Z395,Z1280,(R (R Z2326 u111 111) u125 125),Z3913⟩,⟨Z601,Z1516,Z2682,(R Z4022 u23 23)⟩,⟨Z782,Z1877,(R u63 (R u61 Z3125 61) 63),Z4153⟩⟩,⟨⟨Z185,(R u82 Z1012 82),(R u98 Z2161 98),Z3761⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),Z2362,Z3936⟩,⟨Z647,Z1649,Z2768,Z4040⟩,⟨Z804,(R u98 Z1938 98),Z3325,Z804⟩⟩,⟨⟨Z281,(R u82 Z1121 82),Z2229,Z3827⟩,⟨Z522,Z1413,Z2474,Z3962⟩,⟨Z671,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2883 u55 55) u64 64),Z4070⟩,⟨Z820,Z2021,Z3467,Z820⟩⟩,⟨⟨Z334,Z1216,Z2262,Z3874⟩,⟨Z557,Z1440,(R u98 (R u82 Z2587 82) 98),Z3984⟩,⟨Z735,(R u34 Z1813 34),Z2994,Z4126⟩,⟨(R u82 Z903 82),Z2058,Z3578,(R u82 Z903 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z912 82),Z2065,Z3616⟩,⟨Z353,Z1226,Z2269,Z3897⟩,⟨Z563,Z1447,(R (R Z2620 u55 55) u59 59),Z4005⟩,⟨(R Z771 u95 95),(R u98 Z1836 98),Z3071,Z4134⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z983 18),(R u34 Z2122 34),Z3703⟩,⟨Z403,(R u18 Z1297 18),Z2339,Z3919⟩,⟨Z613,Z1534,Z2700,(R Z4027 u23 23)⟩,⟨Z787,Z1893,(R u63 (R u61 Z3136 61) 63),(R Z4161 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z1064,(R (R Z2196 u47 47) u59 59),Z3769⟩,⟨Z471,(R (R Z1389 u95 95) u123 123),(R Z2378 u126 126),Z3942⟩,⟨Z654,(R (R Z1657 u95 95) u128 128),(R u127 (R u119 Z2841 119) 127),Z4046⟩,⟨Z809,(R u98 Z1949 98),Z3337,Z809⟩⟩,⟨⟨(R Z296 u66 66),(R u119 Z1168 119),Z2242,Z3832⟩,⟨Z542,Z1426,(R (R Z2486 u111 111) u128 128),Z3969⟩,⟨Z711,Z1780,(R u61 Z2918 61),Z4077⟩,⟨Z826,Z2039,Z3495,Z826⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z938 u23 23),Z2091,Z3632⟩,⟨Z380,Z1235,Z2274,Z3902⟩,⟨Z588,Z1490,Z2647,Z4010⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1840 98),(R (R Z3094 u59 59) u64 64),Z4143⟩⟩,⟨⟨Z141,(R u82 Z999 82),(R u98 Z2145 98),Z3721⟩,⟨(R u1 Z414 1),(R u82 Z1316 82),Z2344,Z3924⟩,⟨Z618,(R Z1551 u126 126),(R u119 Z2739 119),(R Z4031 u23 23)⟩,⟨Z791,Z1905,(R u63 (R u61 Z3140 61) 63),(R Z4167 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1103 82),(R (R Z2221 u111 111) u123 123),Z3787⟩,⟨Z498,Z1394,Z2435,Z3946⟩,⟨Z659,(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2849 119) 127),Z4055⟩,⟨Z813,(R (R Z1982 u47 47) u55 55),Z3395,Z813⟩⟩,⟨⟨Z315,Z1197,Z2254,Z3858⟩,⟨Z546,Z1430,Z2525,Z3974⟩,⟨Z716,(R Z1793 u97 97),(R (R Z2960 u123 123) u125 125),(R Z4101 u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2051,Z3506,(R u82 (R u65 Z859 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z960,Z2103,Z3641⟩,⟨Z386,Z1268,(R (R Z2323 u111 111) u125 125),Z3909⟩,⟨Z595,(R (R Z1499 u95 95) u125 125),Z2671,(R Z4018 u23 23)⟩,⟨Z779,Z1854,(R (R Z3119 u123 123) u128 128),Z4150⟩⟩,⟨⟨Z175,(R u82 Z1009 82),(R u98 Z2157 98),Z3758⟩,⟨(R u65 Z434 65),(R u82 Z1328 82),Z2356,Z3931⟩,⟨Z643,(R (R Z1630 u31 31) u64 64),Z2755,Z4035⟩,⟨Z795,(R u98 Z1932 98),Z3317,Z795⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1114 82),Z2226,Z3799⟩,⟨Z513,Z1401,(R (R Z2458 u47 47) u64 64),Z3956⟩,⟨Z665,(R u98 Z1736 98),(R (R Z2880 u55 55) u64 64),Z4062⟩,⟨Z817,Z2017,Z3460,Z817⟩⟩,⟨⟨Z329,Z1211,Z2258,Z3864⟩,⟨Z554,Z1437,(R u34 (R u18 Z2561 18) 34),(R Z3980 u126 126)⟩,⟨Z721,(R u34 Z1803 34),Z2977,Z4119⟩,⟨(R u18 (R Z900 u2 2) 18),Z2055,Z3572,(R u18 (R Z900 u2 2) 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z971 18),(R Z2114 u97 97),Z3680⟩,⟨Z399,Z1282,(R (R Z2328 u111 111) u125 125),Z3914⟩,⟨Z605,Z1527,Z2690,(R Z4023 u23 23)⟩,⟨Z783,Z1880,(R u63 (R u61 Z3126 61) 63),(R Z4157 u126 126)⟩⟩,⟨⟨Z186,Z1021,Z2170,Z3762⟩,⟨(R u65 Z447 65),Z1341,Z2364,Z3937⟩,⟨Z648,(R Z1653 u95 95),Z2782,Z4041⟩,⟨Z805,(R u98 Z1942 98),Z3327,Z805⟩⟩,⟨⟨Z282,Z1126,Z2230,Z3828⟩,⟨Z525,Z1421,Z2476,(R Z3963 u23 23)⟩,⟨Z678,Z1746,(R (R Z2884 u55 55) u64 64),Z4072⟩,⟨Z821,Z2026,Z3488,Z821⟩⟩,⟨⟨Z340,Z1222,Z2265,Z3875⟩,⟨Z558,Z1441,Z2594,Z3986⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1826 98),Z2995,Z4128⟩,⟨(R u82 Z906 82),Z2059,Z3579,(R u82 Z906 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z914 82),Z2068,Z3617⟩,⟨Z361,Z1227,Z2270,Z3899⟩,⟨Z564,Z1478,(R u119 Z2621 119),Z4007⟩,⟨(R Z772 u111 111),(R u98 Z1837 98),Z3086,Z4136⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z985 18),(R u34 Z2125 34),Z3706⟩,⟨Z404,(R u18 Z1303 18),Z2341,Z3921⟩,⟨Z614,Z1538,(R u119 Z2727 119),(R Z4028 u23 23)⟩,⟨Z788,Z1898,(R u63 (R u61 Z3137 61) 63),Z4163⟩⟩,⟨⟨(R u65 Z225 65),Z1072,(R (R Z2217 u111 111) u123 123),Z3773⟩,⟨Z478,(R (R Z1390 u95 95) u123 123),(R Z2379 u126 126),(R Z3943 u23 23)⟩,⟨Z656,(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2843 119) 127),Z4048⟩,⟨Z810,(R u98 Z1950 98),Z3339,Z810⟩⟩,⟨⟨(R Z298 u66 66),(R u119 Z1171 119),Z2250,Z3847⟩,⟨Z543,Z1427,(R Z2487 u128 128),Z3970⟩,⟨Z713,Z1781,Z2946,(R Z4078 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2042,Z3496,(R u18 (R u1 Z833 1) 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z940 u23 23),Z2093,Z3635⟩,⟨Z382,Z1238,Z2276,Z3903⟩,⟨Z590,(R (R Z1495 u95 95) u125 125),Z2652,(R Z4015 u126 126)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1841 98),(R (R Z3096 u59 59) u64 64),Z4144⟩⟩,⟨⟨Z172,(R u82 Z1000 82),(R u98 Z2148 98),Z3722⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),Z2345,Z3925⟩,⟨Z619,(R Z1552 u126 126),Z2745,(R Z4032 u23 23)⟩,⟨Z792,(R u34 Z1910 34),(R u61 Z3185 61),Z792⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1107 82),(R (R Z2222 u111 111) u123 123),Z3789⟩,⟨(R Z509 u66 66),Z1395,Z2446,Z3951⟩,⟨Z660,(R u34 Z1723 34),(R u127 (R u119 Z2850 119) 127),Z4056⟩,⟨Z814,(R (R Z1983 u47 47) u55 55),Z3434,Z814⟩⟩,⟨⟨(R Z321 u23 23),Z1200,Z2255,Z3860⟩,⟨Z547,Z1432,(R Z2537 u97 97),Z3975⟩,⟨Z718,(R Z1795 u97 97),(R (R Z2961 u123 123) u125 125),Z4109⟩,⟨(R u82 (R u65 Z862 65) 82),Z2052,Z3559,(R u82 (R u65 Z862 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z961,Z2106,Z3661⟩,⟨Z389,Z1273,(R Z2324 u111 111),Z3910⟩,⟨Z597,Z1500,Z2678,(R Z4019 u23 23)⟩,⟨Z780,Z1866,(R (R Z3120 u123 123) u128 128),(R Z4151 u126 126)⟩⟩,⟨⟨Z176,(R u82 Z1010 82),(R u98 Z2158 98),Z3759⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),Z2357,Z3933⟩,⟨Z645,(R (R Z1631 u31 31) u64 64),Z2757,Z4038⟩,⟨Z796,(R u98 Z1936 98),Z3318,Z796⟩⟩,⟨⟨Z244,(R u82 Z1115 82),Z2227,Z3823⟩,⟨Z518,Z1402,(R (R Z2459 u47 47) u64 64),Z3957⟩,⟨Z666,(R u98 Z1737 98),(R (R Z2881 u55 55) u64 64),(R Z4064 u126 126)⟩,⟨Z818,Z2019,Z3463,Z818⟩⟩,⟨⟨Z331,Z1213,Z2259,Z3866⟩,⟨Z555,Z1438,(R u98 (R u82 Z2577 82) 98),(R Z3981 u23 23)⟩,⟨Z723,(R u34 Z1811 34),Z2978,(R Z4123 u126 126)⟩,⟨(R u82 Z901 82),Z2056,Z3575,(R u82 Z901 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z973 18),(R Z2115 u97 97),Z3683⟩,⟨Z400,Z1285,Z2329,Z3916⟩,⟨Z607,Z1528,Z2691,(R Z4024 u23 23)⟩,⟨Z784,Z1886,(R u63 (R u61 Z3127 61) 63),Z4158⟩⟩,⟨⟨(R Z190 u66 66),Z1051,(R (R Z2191 u47 47) u59 59),Z3763⟩,⟨(R u65 Z449 65),(R (R Z1364 u31 31) u59 59),Z2368,Z3938⟩,⟨Z651,(R (R Z1654 u95 95) u128 128),Z2789,Z4043⟩,⟨Z806,(R u98 Z1943 98),Z3328,Z806⟩⟩,⟨⟨Z287,Z1156,Z2231,Z3829⟩,⟨Z531,Z1423,(R (R Z2482 u111 111) u128 128),Z3964⟩,⟨Z690,Z1751,Z2897,Z4073⟩,⟨Z822,Z2028,Z3489,Z822⟩⟩,⟨⟨Z341,Z1223,Z2266,Z3881⟩,⟨Z559,Z1442,Z2604,Z3988⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1827 98),(R Z3013 u126 126),Z4129⟩,⟨(R u82 Z907 82),Z2060,Z3613,(R u82 Z907 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
