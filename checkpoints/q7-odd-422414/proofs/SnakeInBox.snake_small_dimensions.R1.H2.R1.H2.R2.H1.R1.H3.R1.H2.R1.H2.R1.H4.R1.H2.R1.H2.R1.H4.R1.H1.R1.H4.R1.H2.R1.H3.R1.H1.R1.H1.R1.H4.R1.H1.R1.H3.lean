import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (lf 155659) (lf 1482805) (lf 68725718605909) (lf 83572547584016)) (node (lf 10182981059645553156114) (lf 103916399665309) (lf 129758144315562) (lf 10604118046)) (node (lf 1288047087694594062) (lf 129206509478091) (lf 3227907) (lf 15704342592)) (node (lf 12416524455) (lf 133055538430163) (lf 3162443) (lf 16241361010))) (node (node (lf 1812062219) (lf 3825655859) (lf 1585320401323032608) (lf 133050571571216)) (node (lf 12282224791) (lf 11953940565911115726914) (lf 1657386792527724592) (lf 12483674170)) (node (lf 53328528793617) (lf 13758980237) (lf 3326229) (lf 13825253454)) (node (lf 102266259734699) (lf 14832803989) (lf 3473755) (lf 102266259734699))) (node (node (lf 11745239183) (lf 35737953542169) (lf 1876195) (lf 10201464856)) (node (lf 50031738724379) (lf 15503794375) (lf 2007157) (lf 12214362166)) (node (lf 88521156264080) (lf 936862535504150670) (lf 3309861) (lf 14630559834)) (node (lf 15906218125) (lf 1777753) (lf 3309929) (lf 15906218125))) (node (node (lf 114910844690577) (lf 103366643826858) (lf 1908841) (lf 10469900316)) (node (lf 1286173) (lf 14564335817) (lf 16443580601) (lf 119859250413626)) (node (lf 100617059377319) (lf 114912858284177) (lf 3326269) (lf 15705350250)) (node (lf 97318323159184) (lf 12765561280206010400794) (lf 3309941) (lf 97318323159184)))) (node (node (node (lf 1237135) (lf 7852204085) (lf 68725987057693) (lf 100065222246416)) (node (lf 1237015) (lf 35738222010417) (lf 68726792478797) (lf 12214255651)) (node (lf 87971601793174) (lf 128656686547147) (lf 3350935) (lf 13825065027)) (node (lf 11879653513) (lf 7852433491) (lf 3359055) (lf 11879653513))) (node (node (lf 5033385995) (lf 101717107957927) (lf 63229100089443) (lf 11678187544)) (node (lf 1253401) (lf 1745101) (lf 7852679251) (lf 14362722390)) (node (lf 53328528777233) (lf 15906611405) (lf 3490077) (lf 133054732320846)) (node (lf 3288703019) (lf 5973401623) (lf 3318163) (lf 3288703019))) (node (node (lf 113811198713999) (lf 12416639129) (lf 1892455) (lf 11678220316)) (node (lf 50029859659787) (lf 15503909063) (lf 16443662517) (lf 12214599734)) (node (lf 368675) (lf 1712209) (lf 3309867) (lf 14630649946)) (node (lf 792729753094504590) (lf 53332287332377) (lf 3457387) (lf 792729753094504590))) (node (node (lf 7674638256168252850312) (lf 1548349) (lf 15638257865) (lf 100066161770526)) (node (lf 85837127663781805736280076) (lf 8560262142083443769480) (lf 1777849) (lf 126456320278586)) (node (lf 127005875314855) (lf 1728595) (lf 3440961) (lf 16242221170)) (node (lf 32439284424723) (lf 121510733439131) (lf 3252619) (lf 32439284424723)))) (node (node (node (lf 1630359) (lf 12416622771) (lf 121510666338508) (lf 113259361976336)) (node (lf 47832447000599) (lf 1441187618913452064) (lf 110016824868412175078228012) (lf 14630469667)) (node (lf 1318945) (lf 6241755211) (lf 3383707) (lf 15435874371)) (node (lf 58827831877675) (lf 7852433429) (lf 3539279) (lf 58827831877675))) (node (node (lf 112710479126669) (lf 101167352135830) (lf 133606435250403) (lf 10201096216)) (node (lf 84628054252200188107210772) (lf 47834058006599) (lf 7718330419) (lf 1876142)) (node (lf 53330676293657) (lf 1695823) (lf 3440927) (lf 14362124374)) (node (lf 7315365933) (lf 12617969311018801217558) (lf 3490145) (lf 7315365933))) (node (node (lf 113811198828687) (lf 1531963) (lf 128108608643271) (lf 10469531676)) (node (lf 102815008792731) (lf 4899528713) (lf 942135) (lf 128655075131446)) (node (lf 1417385) (lf 62127843434569) (lf 3326259) (lf 1876064)) (node (lf 1450033) (lf 119311441764505) (lf 3285391) (lf 1450033))) (node (node (lf 3422740499) (lf 68723839311931) (lf 1630362445917470794) (lf 113260301500446)) (node (lf 121506572181645) (lf 58829979623499) (lf 1711436585663037532) (lf 12483264570)) (node (lf 15503646887) (lf 50033618214931) (lf 3547567) (lf 15435956326)) (node (lf 92487031319405306755432466) (lf 120960977617050) (lf 3219847) (lf 92487031319405306755432466)))) (node (node (node (lf 10268844169) (lf 12685090997) (lf 53332555800657) (lf 15369109520)) (node (lf 118208171548823) (lf 614467) (lf 62129722499121) (lf 917539)) (node (lf 18144022437905) (lf 7315628109) (lf 3522833) (lf 1015875)) (node (lf 102816082665643) (lf 14295916693) (lf 3359063) (lf 102816082665643))) (node (node (lf 43432789811215) (lf 1515577) (lf 827491) (lf 10201333784)) (node (lf 7969822190145161576584) (lf 127007486189767) (lf 134156727894226) (lf 16241770610)) (node (lf 88521357598865) (lf 1504246261309063182) (lf 3178789) (lf 14362214486)) (node (lf 15906218155) (lf 118761685926086) (lf 3195235) (lf 15906218155))) (node (node (lf 82209907429036952849055752) (lf 1414163272302936090) (lf 127558852821190) (lf 10469769244)) (node (lf 102265185861787) (lf 14027399367) (lf 1684408939645157430) (lf 12482773050)) (node (lf 1876141) (lf 62128917192781) (lf 3391803) (lf 16241279072)) (node (lf 62126769446953) (lf 977398781112287384) (lf 3482023) (lf 62126769446953))) (node (node (lf 5570453523) (lf 68723839311925) (lf 130307900334251) (lf 10604027934)) (node (lf 1302559) (lf 99739700883462732043010058) (lf 14020088509751603462204) (lf 14630469696)) (node (lf 7046832169) (lf 133605092925651) (lf 3293509) (lf 133056611369066)) (node (lf 133603213631667) (lf 53332555817045) (lf 3473789) (lf 133603213631667))))) (node (node (node (node (lf 1161964990027153418) (lf 3825639475) (lf 68725718605853) (lf 85771570872336)) (node (lf 99516339658901) (lf 103916399599773) (lf 129207784521898) (lf 133051511095326)) (node (lf 1288047087694561294) (lf 129207314784459) (lf 3260675) (lf 917568)) (node (lf 11342766217) (lf 133055538446547) (lf 3195211) (lf 11342766217))) (node (node (lf 2885804043) (lf 3825655831) (lf 1585320401054597152) (lf 9664692240)) (node (lf 14429708439) (lf 1679561) (lf 1657386792259289136) (lf 1425472)) (node (lf 53330676293663) (lf 14832771277) (lf 3424537) (lf 126457662455886)) (node (lf 128654538801323) (lf 1761367) (lf 3490139) (lf 128654538801323))) (node (node (lf 13892722831) (lf 35737953443865) (lf 1908965) (lf 133051108442136)) (node (lf 32437673615379) (lf 127008023109831) (lf 68727329415221) (lf 113261912113206)) (node (lf 352291) (lf 114363102478478) (lf 3326245) (lf 15369715802)) (node (lf 97318524510351) (lf 53332287348821) (lf 3342697) (lf 97318524510351))) (node (node (lf 6493974569610265067656) (lf 103366643826842) (lf 62129454243913) (lf 133051376877596)) (node (lf 51129237069837) (lf 15638077641) (lf 16443449529) (lf 12483035194)) (node (lf 11745435815) (lf 114912791199888) (lf 3350935) (lf 917605)) (node (lf 1466419) (lf 1558296054712647706) (lf 3342709) (lf 1466419)))) (node (node (node (lf 1368207) (lf 4094074901) (lf 105180088500219139439820828) (lf 102264245534736)) (node (lf 17044108140563) (lf 35738221944865) (lf 68726792478765) (lf 12482723875)) (node (lf 87971601793166) (lf 128657491853515) (lf 3482023) (lf 14362001475)) (node (lf 15637815465) (lf 5704933397) (lf 3408207) (lf 15637815465))) (node (node (lf 5033517067) (lf 101717107957911) (lf 106993846205060452603936802) (lf 100065759117336)) (node (lf 48932092846103) (lf 1876173) (lf 7852679219) (lf 14631157850)) (node (lf 53330676293661) (lf 14832738445) (lf 3522845) (lf 13825441870)) (node (lf 4094009387) (lf 5839151175) (lf 3375457) (lf 4094009387))) (node (node (lf 11745353871) (lf 12416622745) (lf 7047274595) (lf 100066027552796)) (node (lf 50031738740763) (lf 1646665) (lf 1103514964915290292) (lf 12214640694)) (node (lf 434211) (lf 53331750412365) (lf 3326251) (lf 133055537627226)) (node (lf 96768768688270) (lf 53332287234073) (lf 3506539) (lf 96768768688270))) (node (node (lf 7674638256168252833928) (lf 35738222026805) (lf 15638257833) (lf 102265185058846)) (node (lf 121506840682651) (lf 1663051) (lf 15638143161) (lf 128655343566906)) (node (lf 12282355879) (lf 50033618231379) (lf 3473729) (lf 1015909)) (node (lf 63225878470707) (lf 121510733373595) (lf 3342711) (lf 63225878470707)))) (node (node (node (lf 1630375) (lf 12685058227) (lf 121510666338460) (lf 117657408552976)) (node (lf 47832447049751) (lf 1441187618913386528) (lf 130307900154029) (lf 786467)) (node (lf 18144022470681) (lf 7315497035) (lf 3244303) (lf 15704342595)) (node (lf 58827831861259) (lf 14564368595) (lf 3162451) (lf 58827831861259))) (node (node (lf 94568470151309) (lf 828762948696850582) (lf 128658297356515) (lf 113259898847256)) (node (lf 84628054252200188107210760) (lf 56630151028807) (lf 7718199347) (lf 15436464230)) (node (lf 53330676293649) (lf 44535523139599) (lf 3473695) (lf 15369683030)) (node (lf 7315234829) (lf 119311441748167) (lf 3514795) (lf 7315234829))) (node (node (lf 1187857) (lf 33539064422427) (lf 128108608643239) (lf 113260167282716)) (node (lf 120407194837147) (lf 5973352521) (lf 843863) (lf 12214730806)) (node (lf 1482921) (lf 62128917192783) (lf 3359031) (lf 15435874400)) (node (lf 35737416605713) (lf 14564384969) (lf 3375473) (lf 35737416605713))) (node (node (lf 5570224147) (lf 68723570860085) (lf 1630362445917470762) (lf 117658348077086)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 1711436585663037500) (lf 548928)) (node (lf 1384489) (lf 63228026183699) (lf 3178821) (lf 133056342933606)) (node (lf 102816619602099) (lf 120960977551514) (lf 3375485) (lf 102816619602099)))) (node (node (node (lf 900812294652559497) (lf 12416622741) (lf 53332555735073) (lf 126453501706256)) (node (lf 12282175639) (lf 680003) (lf 62129454063665) (lf 16241279011)) (node (lf 35736342749209) (lf 14027432139) (lf 3424531) (lf 117661569302606)) (node (lf 129204361732267) (lf 14832836821) (lf 3211609) (lf 129204361732267))) (node (node (lf 43432789794827) (lf 35737953558581) (lf 860261) (lf 15369175064)) (node (lf 1269787) (lf 13893181639) (lf 134156727894194) (lf 1425532)) (node (lf 88521223381137) (lf 1504246261309030414) (lf 3195173) (lf 133055269191766)) (node (lf 12685025453) (lf 118761685926038) (lf 3309923) (lf 12685025453))) (node (node (lf 114910844559501) (lf 1414162721943142426) (lf 127558852821158) (lf 15369207836)) (node (lf 119857371906203) (lf 14564270279) (lf 2007273) (lf 12482797626)) (node (lf 1876149) (lf 62128917192777) (lf 3473723) (lf 1015904)) (node (lf 62126769446929) (lf 1794139) (lf 3506545) (lf 62126769446929))) (node (node (lf 82814444134824463330082835) (lf 68723839311917) (lf 129207851638955) (lf 15369224222)) (node (lf 18144022454287) (lf 99740291179273090748661770) (lf 3162371) (lf 786496)) (node (lf 7046897705) (lf 133605361361107) (lf 3342661) (lf 15704490090)) (node (lf 102266796671155) (lf 53332555817037) (lf 3506557) (lf 102266796671155))))) (node (node (node (node (lf 1171593) (lf 7852171315) (lf 68725987057749) (lf 86871082516496)) (node (lf 117108525703317) (lf 103916332548268) (lf 1941613) (lf 10604216350)) (node (lf 88521357615255) (lf 129207314800843) (lf 3293443) (lf 16241279040)) (node (lf 15637749927) (lf 1744981) (lf 3244363) (lf 15637749927))) (node (node (lf 5033287691) (lf 3691405335) (lf 12986944727638820388896) (lf 85772107743256)) (node (lf 118209782210711) (lf 1745097) (lf 1990771) (lf 1425475)) (node (lf 53328528777241) (lf 15906513101) (lf 3522841) (lf 128656685744206)) (node (lf 128655344107691) (lf 5973401683) (lf 3539291) (lf 128655344107691))) (node (node (lf 96217938927759) (lf 12416639157) (lf 1941733) (lf 10201563160)) (node (lf 50029859659795) (lf 14430101703) (lf 13724904574675183108148) (lf 117659958689846)) (node (lf 417827) (lf 114363102445710) (lf 3162411) (lf 126458467762266)) (node (lf 792729753094504590) (lf 53332287348809) (lf 3359083) (lf 792729753094504590))) (node (node (lf 7674566190327676371080) (lf 103366643761306) (lf 62129454243881) (lf 10469998620)) (node (lf 51131384569877) (lf 15638143177) (lf 1908953) (lf 12483076154)) (node (lf 127005338443943) (lf 114912791167120) (lf 3375425) (lf 1876080)) (node (lf 32439284441139) (lf 1558296054712582170) (lf 3162487) (lf 32439284441139)))) (node (node (node (lf 1630351) (lf 7852236853) (lf 121510733455517) (lf 9664200720)) (node (lf 30238650343447) (lf 35737953509409) (lf 68727060930637) (lf 524323)) (node (lf 87971601760398) (lf 128657491869899) (lf 3514795) (lf 14630469699)) (node (lf 15637881001) (lf 7852466261) (lf 3457359) (lf 15637881001))) (node (node (lf 15944059559947) (lf 101717107859607) (lf 106994141352965631956762658) (lf 102264782405656)) (node (lf 84626873552489231146975240) (lf 125358554317000) (lf 64329148424243) (lf 1425504)) (node (lf 35736342700049) (lf 15906480269) (lf 3359007) (lf 119861129461846)) (node (lf 4094042157) (lf 5839151127) (lf 3408225) (lf 4094042157))) (node (node (lf 13892837519) (lf 12416524441) (lf 7047274567) (lf 102265050841116)) (node (lf 50031738707987) (lf 5973286983) (lf 942183) (lf 15369420854)) (node (lf 368681) (lf 62127843434573) (lf 3162419) (lf 14630748250)) (node (lf 96768768655502) (lf 12691760790363645214744) (lf 3539307) (lf 96768768655502))) (node (node (lf 1543675923) (lf 35738222026797) (lf 1049465172316979368) (lf 10603724830)) (node (lf 86322065875085) (lf 50033081294923) (lf 134155989614776) (lf 12483166266)) (node (lf 127005875364007) (lf 63228026200147) (lf 3506497) (lf 1876092)) (node (lf 63225878437907) (lf 120410684874907) (lf 3449251) (lf 63225878437907)))) (node (node (node (lf 891803995751956616) (lf 12148170901) (lf 121510666272924) (lf 119856431841296)) (node (lf 10671562903) (lf 1441187618644951072) (lf 130307833233580) (lf 15435874339)) (node (lf 35736342749213) (lf 6241787981) (lf 3457297) (lf 917571)) (node (lf 10994520700901422022666) (lf 14832804051) (lf 3277139) (lf 10994520700901422022666))) (node (node (lf 112161729937549) (lf 101167352037526) (lf 133056343867619) (lf 117657945423896)) (node (lf 7969714099905612644488) (lf 12027736550504451858498) (lf 134706483716307) (lf 15704899690)) (node (lf 88521357631641) (lf 43435743043599) (lf 3490079) (lf 126458199326806)) (node (lf 11879686315) (lf 119311441748119) (lf 3539297) (lf 11879686315))) (node (node (lf 26940249612303) (lf 1414163272303001642) (lf 128108608413863) (lf 117658213859356)) (node (lf 120409073885339) (lf 7047094345) (lf 843831) (lf 133053121708086)) (node (lf 1876137) (lf 53331750412305) (lf 3522871) (lf 15704342624)) (node (lf 62126769446957) (lf 119311441666201) (lf 3408241) (lf 62126769446957))) (node (node (lf 3422773267) (lf 68723570860077) (lf 1630362445917274154) (lf 119857371365406)) (node (lf 8117414157133615939724) (lf 50033081278475) (lf 1711436585662906428) (lf 13825065024)) (node (lf 3825606697) (lf 102158438002440724053245970) (lf 3195205) (lf 15436054630)) (node (lf 133602945179827) (lf 120410617757850) (lf 3391869) (lf 133602945179827)))) (node (node (node (lf 1006739467) (lf 9002857885867424759956) (lf 1585320401323098192) (lf 128652524994576)) (node (lf 14429659287) (lf 811075) (lf 1657386792527921232) (lf 1015843)) (node (lf 53328528793625) (lf 14832738507) (lf 3178773) (lf 119860592590926)) (node (lf 129205167038635) (lf 16443449557) (lf 3359067) (lf 129205167038635))) (node (node (lf 1216014781417381898) (lf 35737953558569) (lf 893029) (lf 126454038577176)) (node (lf 32437673631771) (lf 127008023060679) (lf 134156727763122) (lf 102266795671606)) (node (lf 88521290514584) (lf 1504245711217672206) (lf 3227941) (lf 14362312790)) (node (lf 15906250925) (lf 118761685827734) (lf 3342691) (lf 15906250925))) (node (node (lf 97317584773257) (lf 103916399583387) (lf 127558852591782) (lf 126454307012636)) (node (lf 119859250954395) (lf 15638012103) (lf 2007257) (lf 113262180548666)) (node (lf 125356406571176) (lf 62128917192721) (lf 3506491) (lf 15435874405)) (node (lf 97318524526737) (lf 50033349713947) (lf 3539313) (lf 97318524526737))) (node (node (lf 29138736029715) (lf 68723839311901) (lf 129758144512202) (lf 126454441230366)) (node (lf 17044242358287) (lf 99740291233316286277107722) (lf 3187075) (lf 1876032)) (node (lf 7046766601) (lf 133605361377491) (lf 3162439) (lf 16241279088)) (node (lf 133053122248883) (lf 68725987057755) (lf 3539325) (lf 133053122248883))))) (node (node (node (node (lf 1630345) (lf 4094107701) (lf 68725987057741) (lf 11678122000)) (node (lf 116560313385109) (lf 103915929829532) (lf 68727060930667) (lf 1425443)) (node (lf 720663361889681550) (lf 119860593524939) (lf 3326211) (lf 1015872)) (node (lf 12416589993) (lf 5973385299) (lf 3293515) (lf 12416589993))) (node (node (lf 2885902347) (lf 11437233557518980268054) (lf 1859683) (lf 86871619387416)) (node (lf 14429905047) (lf 1876169) (lf 7852679267) (lf 13825851470)) (node (lf 35736342732817) (lf 14027432077) (lf 3375389) (lf 13825343566)) (node (lf 1417261) (lf 5973401671) (lf 3244381) (lf 1417261))) (node (node (lf 113810124972175) (lf 12416639145) (lf 2007269) (lf 86871887822876)) (node (lf 32437673615371) (lf 15503843527) (lf 16443662549) (lf 119858981978166)) (node (lf 811043) (lf 113813011087502) (lf 3244331) (lf 128657491050586)) (node (lf 96768768688294) (lf 53332287348761) (lf 3391851) (lf 96768768688294))) (node (node (lf 7674638256168252850316) (lf 102816283967642) (lf 13282128667113555558440) (lf 11678236702)) (node (lf 85837127663781805736280084) (lf 15638012041) (lf 1908921) (lf 15369453626)) (node (lf 12282306727) (lf 114912656949392) (lf 3408193) (lf 16241279077)) (node (lf 63225878454323) (lf 1558295504352788506) (lf 3211639) (lf 63225878454323)))) (node (node (node (lf 1368215) (lf 7852171285) (lf 121510733389981) (lf 9664225296)) (node (lf 47830836387863) (lf 1441187618913452080) (lf 68727060930605) (lf 14362001443)) (node (lf 87421510402190) (lf 1679437) (lf 3547567) (lf 786499)) (node (lf 1400875) (lf 7852499029) (lf 3490127) (lf 1400875))) (node (node (lf 24740957921293) (lf 101167352135846) (lf 106994141370980030466244642) (lf 10201071640)) (node (lf 84628054144109948558278664) (lf 1630279) (lf 7718330451) (lf 1425509)) (node (lf 53328528744465) (lf 8707854109071898132620) (lf 3408159) (lf 14362083414)) (node (lf 7315267629) (lf 5839052823) (lf 3473761) (lf 7315267629))) (node (node (lf 13892968591) (lf 833265998702641304) (lf 6913024071) (lf 10469507100)) (node (lf 50031738707979) (lf 7047028807) (lf 942167) (lf 126456051843126)) (node (lf 10773348927599370633250) (lf 53331750412361) (lf 3309875) (lf 827488)) (node (lf 96218677297294) (lf 14564384981) (lf 3244397) (lf 96218677297294))) (node (node (lf 1812111379) (lf 35738222026781) (lf 1925227) (lf 10603749406)) (node (lf 121506572230805) (lf 58829174317131) (lf 68726792364093) (lf 133053390143546)) (node (lf 15503581351) (lf 63228026216531) (lf 3522881) (lf 128658296356966)) (node (lf 92487031301390908245950482) (lf 120960977617098) (lf 3187075) (lf 92487031301390908245950482)))) (node (node (node (lf 40133852274697) (lf 16443154611) (lf 121510263619740) (lf 9664462864)) (node (lf 100615985504407) (lf 581699) (lf 130307430383788) (lf 15704342563)) (node (lf 53328528793629) (lf 5436448781) (lf 3490065) (lf 16241279043)) (node (lf 10994736873683535806474) (lf 16443416787) (lf 3342675) (lf 10994736873683535806474))) (node (node (lf 1171471) (lf 100617260679318) (lf 133056612303075) (lf 119856968712216)) (node (lf 7969822190145161576596) (lf 118211393167559) (lf 133605898215603) (lf 1425520)) (node (lf 88521357631633) (lf 1504246261309063238) (lf 3522847) (lf 128657222615126)) (node (lf 12684992683) (lf 118211661586583) (lf 3162467) (lf 12684992683))) (node (node (lf 82209907429036952849072140) (lf 1414163272303001626) (lf 127008828350631) (lf 119857237147676)) (node (lf 120409073901723) (lf 7047159881) (lf 712759) (lf 12214829110)) (node (lf 1482925) (lf 62127843434513) (lf 3359035) (lf 917600)) (node (lf 35737416572945) (lf 14564384921) (lf 3457393) (lf 35737416572945))) (node (node (lf 5570256915) (lf 68723570860061) (lf 1630361895557480490) (lf 10603986974)) (node (lf 8117414155484147122316) (lf 58829174300683) (lf 1711436585126035516) (lf 14362001472)) (node (lf 3288670217) (lf 120410953392339) (lf 3227973) (lf 15704391786)) (node (lf 133603213615283) (lf 1810525) (lf 3416479) (lf 133603213615283)))) (node (node (node (lf 5033271307) (lf 1499191) (lf 1585320401323098144) (lf 9664593936)) (node (lf 118209782161559) (lf 696393) (lf 1657386792527921200) (lf 12215238710)) (node (lf 35736342749201) (lf 15906480331) (lf 3277077) (lf 13825212494)) (node (lf 129205167055019) (lf 16443482325) (lf 3391835) (lf 129205167055019))) (node (node (lf 10671497359) (lf 35737953558553) (lf 958565) (lf 128653061865496)) (node (lf 50029859676187) (lf 14430052551) (lf 133605831098546) (lf 12214337590)) (node (lf 88521290481808) (lf 114363102478534) (lf 3260709) (lf 14630518874)) (node (lf 15906349229) (lf 118211594469526) (lf 3211625) (lf 15906349229))) (node (node (lf 114910844559497) (lf 102816351084699) (lf 127008761233574) (lf 128653330300956)) (node (lf 119859250970779) (lf 13490512009) (lf 2007225) (lf 117660227125306)) (node (lf 1368103) (lf 114912858316945) (lf 3522875) (lf 15436914790)) (node (lf 97318524493969) (lf 1558296054712647754) (lf 3277173) (lf 97318524493969))) (node (node (lf 10182981059645284720658) (lf 95509714816837451367415836) (lf 129758144512170) (lf 128653464518686)) (node (lf 1288047087694594070) (lf 120410416455883) (lf 3195139) (lf 15435874368)) (node (lf 11879653543) (lf 119861130461395) (lf 3211591) (lf 1015920)) (node (lf 133053390684339) (lf 53332555816989) (lf 3383707) (lf 133053390684339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8a3c1c37d0771 0xcda3c2c60703b6 0xb84156478786a6 0x1e2e04e83bc8f13) (w 0x15943c6c5ff0a59 0x15923c8c0ff0f1f 0x1e3c14947938bfe 0x1e5e06580fe8f2b)) (q (w 0x1243ccc35f0685 0x15be287856e8f37 0x14d414a850d0ad9 0x1e7e06586e28f3b) (w 0xef23d0c43108b1 0x1e961a287a38012 0x108a1eac3d50559 0x1e342d547a78246))) (q (q (w 0x155e2ff85568f53 0x1eae340835d0c09 0x8c23d6c30507dd 0xdf41f747af8472) (w 0x1ece18d87888f63 0x17fc2e947b5868a 0xd7c1b082ac8f6f 0x14de287853686c3)) (q (w 0x12442bb85e90b9d 0x16cc28b44918542 0x173e0cf81ce8a2f 0x8d23dcc1f90461) (w 0x12d423e47bb82d6 0x2ec13247bd87de 0x1f060fc82608f7f 0x108a3e1c0890461)))) (q (q (q (w 0x4023e2c35d025e 0x1f2609187c78196 0x185a3dac7b5068d 0x11723e5c123023e) (w 0x17bc2a647cd82de 0x15360a781ef0a72 0x12e23e7c0a5021d 0xe761bc83bb073a)) (q (w 0x40a147c271051d 0x7ea3e8c11d011a 0x155c2b247d38422 0x194c182865e8fab) (w 0xe4c3d947d78cae 0x169c2f485768f67 0x116a205c40b0542 0x17dc2d645a782da))) (q (q (w 0x26408447d98bea 0x1f7633386a90fb7 0x15b43efc5b30b61 0x16323f1c4210fc3) (w 0x16cc2c7458d8bb2 0x1f963d484208b1f 0x1f9e2fa85f70acd 0x16ac3f4c5ff0b39)) (q (w 0x1fb6286855c8fd7 0x14bc2acc5f70ab1 0x1fb63f685a28fdf 0x15ea3f8c7e90be5) (w 0x1fce2a182a10a12 0xf523fac2c3067d 0x17fc2a943d587a2 0x1fde0f182568aa7))))) (q (q (q (q (w 0x14b22ccc5ff0b31 0x135c35f452d8f6e 0x135c33947f98dee 0x135c36b47fb8cd2) (w 0x1ffe0b682368ffb 0x17d22ccc5990b55 0x143429a48018bee 0x200e399815c8a6b)) (q (w 0x572402c5730541 0x14242a1476d8eda 0x111c25d4509829e 0xa4a403c4410a87) (w 0x67c24048098fc2 0x1bdc26787049017 0x203e26b86c8901b 0x14342d884210e5e))) (q (q (w 0x14363fc82930ada 0x1622408c43108fd 0x20562d588138bfe 0x17dc2cf48178676) (w 0x206e2c685329033 0x73a40ec16d08b9 0x9bc332481f82da 0x9bc377482184e2)) (q (w 0x9f435d48238cc6 0x1e7408148258c92 0x196405f873e904f 0x134c266873a9053) (w 0xb8418d83669057 0x175a170c345068e 0x100c39f482d8a16 0x1712417c6590eb6)))) (q (q (q (w 0xb1c1a248318bfe 0x20d618d830a9067 0x127c41bc7b70b89 0x1e4c2e2483988e6) (w 0xfd418e83089077 0xb1400a483d87e2 0x21063f38290907f 0x98a421c3490689)) (q (w 0x95a422c2110432 0x212614888478faa 0x14e4425c5ef09f5 0x1852426c14f0006) (w 0xa427c0d7007e 0x11d227dc4fd09f6 0x20042ea44fd8b8a 0x13f628884fc8b8b))) (q (q (w 0x692428c0110689 0x1f5412c41a5836a 0x214e06b83f08fab 0x10d2287c50f0abd) (w 0x155c2f944358882 0x2156026810c8abf 0x162242bc305068d 0x216625187b78f6e)) (q (w 0x73a285c50b0ad5 0x4c0e6485b831e 0x217e0cf81ca90bb 0x6260bf8189107d) (w 0x1722285c50b0bad 0x6ec0e545d78bb2 0x5fc0e5483f836e 0x7ae0f5825690c3)))))) (q (q (q (q (q (w 0x164a2e3c5f70b8d 0x16022c9c5730bde 0xbe42b985818bde 0x121c27b48638542) (w 0x219e15b83bc90cb 0xfd2434c00b0689 0x121c250486b86fa 0x21be161834690db)) (q (w 0xefa438c2770c9d 0x21d600788738026 0xd0a43bc39b0559 0xc741f8487980a2) (w 0x21f60ab81e090f7 0xefa3d9c7b30779 0xe54156487f858a 0x220e02883469103))) (q (q (w 0x144628885f309ed 0xa84001884b0ae5 0x7940f4884c9097 0x22160fc823683d3) (w 0x18a2443c1f904cd 0x10ca444c69f047e 0x202420f44338882 0x104c15484149013)) (q (w 0x10561ae84228827 0xeea445c5b30bb5 0xf543c5488d86fa 0x223e1cf84b88f17) (w 0x3fa43dc87b07e9 0x17dc2974891811e 0xbb417a884a9127 0xb8c16c845c912b)))) (q (q (q (w 0xb8e3f7825885b3 0xfba44bc0bd1122 0x9f414843098612 0xf7c288859c9133) (w 0xce440a841c8a23 0x121c238489b86a6 0x227e1d4841e913b 0x1e5c2cfc8930b3d)) (q (w 0x212a449c0cb07ca 0x1682450c37106d6 0x17261ef85c90bb2 0x108a451c2f308ee) (w 0x229e08088a58f52 0x19a454c0bd01fd 0xefa002c06b000a 0xff41f248ab8586))) (q (q (w 0x218643081ce915b 0xf8c457c7eb083d 0x22ce09c810c9163 0x222c2d848b5808e) (w 0x1e6617f87989117 0xf3245bc1f90975 0x17dc2b382910482 0x53c13c84f70bea)) (q (w 0x16a42f885410b36 0x22e615085790aea 0x22ee231835b0939 0xa5245ec0d10215) (w 0x1a8c0ec849f02f6 0x1fca45fc5d30aca 0x22fc20f814f071a 0x16ac35786870d4a))))) (q (q (q (q (w 0x22f23f9c35b06b2 0x4440918667008e 0x1aec3f984f0917b 0x82414847f38be6) (w 0x17cc2b2827909f2 0x22fe069810a89f3 0x1aec21084f90fe5 0x1aaa27cc5ab0d46)) (q (w 0x205419b47f386fa 0x229407f48c18846 0x23161a9849c9187 0x107a463c11d0c51) (w 0x15ec15048c98b5a 0x232e009845a8af7 0x131c25c48cd88b2 0x11b2468c431119f))) (q (q (w 0x8ac276849702a2 0x131c1e784bd0776 0x1a7a236c6b10552 0x235635988d389aa) (w 0x235246bc7e709ed 0x134c354446d88da 0x11b6359846d11b3 0x13da46dc4d30d65)) (q (w 0x1ea407f48dd8abe 0x15562b885548f53 0x237e1dc80110775 0x2386314824909d9) (w 0xcfe1a1800d067d 0x21fc1628009068d 0x239646d86a891c7 0x239e24e888b0839)))) (q (q (q (w 0x11b2474c2610d41 0x19c303446d91a2 0xdc02a811103a2 0x2346023866680ab) (w 0x32c46148eb8c0e 0x18a4333811d11db 0xf041eb8089014a 0x23be35083b9077e)) (q (w 0x4c478c0110469 0xd4c12388ef11e7 0x57419f88d90d4e 0x1ac446a81f503f2) (w 0x8c2477c6b30d6e 0x60c03548f5814e 0x574123822f0f0a 0x128408881d10992))) (q (q (w 0xcfc35383530842 0x17dc2d685d511a6 0x12f426084f10bea 0xc9418f848511de) (w 0x1acc35b832d0926 0x11b415686bb07fa 0x8c20c1c6ad0d62 0x234e117832d801e)) (q (w 0xc7c0c183ef0d55 0x1ac423682ad0652 0x57423588cc8307 0x10c425c84bf042e) (w 0x11b415684930306 0x237412a41838d62 0x1a840c786a304e2 0x78c25b81f90906))))))) (q (q (q (q (q (q (w 0x1082236c183090a 0x48c1f188dd8fd6 0x48c33348ef8196 0xdfc2d680a50842) (w 0x13c411885f50bee 0xff41ed84c109be 0x9c447448f78d46 0x118447048e984d2)) (q (w 0x108424e83c10262 0x17dc2d685d5083a 0x11e447484f70bea 0x11b435188f70976) (w 0x235419f86a706a6 0xaa419286bb07fa 0x11b635b8183090a 0x11e6156837911b1))) (q (q (w 0x1acc0c186b108da 0x484333446d8d5a 0xc7c23c45f58c0e 0x1acc0c186b108da) (w 0x11e604980fe88db 0x11b4355837d11b1 0x15ca236c6b30306 0x15ce15085b70bde)) (q (w 0x11622dbc1870469 0xd4c47384610592 0x1aec3fa83fd0d4e 0xab4355831f064a) (w 0x1214358837906fa 0x17de23684310306 0x120a46ac39706fd 0x238628881b905d6)))) (q (q (q (w 0x1a841548271092e 0x235425d81f906fe 0x1ac41ed83fd0d46 0x135c34f8369090a) (w 0x4411b48f78d52 0x6840b881f908be 0xab418f84930906 0x1aea47cc43106f6)) (q (w 0x1a7c47c86ab11ee 0x1ac42fb86a909ae 0x1adc23684310306 0x5e41c688b88bef) (w 0x128427882d703aa 0x16cc2ed85fb093a 0x43245cc4210b62 0x181c04c88f7807e))) (q (q (w 0x4c409986670c52 0x22e447dc1110246 0x1fd435383530d46 0xab4187831f064a) (w 0x1a1c35286a906f2 0x60c24286b10d5e 0x238245cc3fd08da 0x11ac350815d04e2)) (q (w 0x12ec27681f903ea 0x18a412488d50d46 0xe8c26b83c70d3e 0x1ac41ed83fd1172) (w 0x10c40c18369090a 0x1a7a45cc3c108da 0x23e435488d589ae 0x11b40c186b106fa))))) (q (q (q (q (w 0x17dc45c86ba8307 0x1ab40c186ab0d6e 0x11ac0b4845a8307 0x13240fa84ba88db) (w 0x15de2bb82a08bef 0x117a45cc4611199 0x9c435148e1858e 0xc0447148f984aa)) (q (w 0x231e463866691fb 0x23fe30381330d45 0x8ce25e84e30465 0x1e1c0c782eb0901) (w 0x17fc2ae858911f2 0x10742d885ab0b66 0x78c35d835307fa 0xabc44286a10466))) (q (q (w 0x1a7c43a80a7077e 0x1a9c359818309aa 0xab447e88df0782 0x1a8a119c6b70d62) (w 0x29c11a82391132 0x1acc26a869f10ea 0x237c1eb8629024a 0x10742d885b30ada)) (q (w 0x1a9c46f83530782 0x103c32486bb11c6 0x1aac18183ef07ee 0x1adc35882ad0466) (w 0x6403242338d5a 0x8ce11988e48b13 0x12f22d8c4c109e9 0x13c22ffc4c903ea)))) (q (q (q (w 0x32c1f248e38982 0x15e62bc82a091f3 0x23aa47ec4270971 0x23da475c1230266) (w 0x205421049018146 0x164c15048158672 0x205e40b84228b27 0x168a481c3cf11bd)) (q (w 0x240c47245a38b66 0x1e4c2ce42338466 0x1e4e183847c8b3b 0x2332472c2c30771) (w 0x8cc21884b909b6 0x240e01c81008467 0xa52482c2af0675 0x111c2654907847e))) (q (q (w 0x125e22284968997 0x65a24ac4450929 0xa5c15a41978286 0xbf614c82fc856b) (w 0xbe217dc29905f5 0x10ec23342f98532 0x131621f84c488cf 0x7ba0f8c14503e1)) (q (w 0xa6c1ba41ef828a 0x6560a1819486eb 0x10aa216c1470859 0x51c217442b828e) (w 0x10be0a2854c828f 0x22822a6c2991129 0x141400148958536 0x141e28380028a0b)))))) (q (q (q (q (q (w 0xa27fc4ff0005 0x140c00145018a02 0x1ee28d807a8007 0x53a281c539029d) (w 0x14f40a7451b8a76 0x14ee29f814e8a73 0xa820a7c541029d 0x179c26c42a18aea)) (q (w 0x14fe2f584d88a7b 0x148a26cc5e509b1 0x17b403d45238bda 0x14562ec851480f7) (w 0x1462294c5b30a51 0x15c429245198ae2 0x14ae2b8852a8a4b 0x15122a0c5ef0af9))) (q (q (w 0x17bc26c45458bde 0x15c62f885b889b3 0x13fa2bac5f10b05 0x17c428d44ff8be2) (w 0xa862f882a08a37 0x14e2280c5e90a01 0x17a42bb45398bd2 0xe2e880028aef)) (q (w 0x161a29dc5d10a75 0x16a4282457d8b52 0x15e62d485788a0b 0x152a290c5630a41) (w 0x158c2a8454b8ac6 0x15862b185608aa3 0x10b2283c5630a0d 0xa74215442d853a)))) (q (q (q (w 0x51e14e81468857 0x10aa216c4390859 0x10e40a3442b8872 0x10de2208436828f) (w 0x162a21cc113112d 0x8ac3e945639032 0x95c2af84f28b07 0x98c0db81a28b0f)) (q (w 0x94c23a45a984ce 0x16ce28584a084a7 0xcfa2a7c5050a9d 0xe5444745b985fe) (w 0x12ec1cb84be8ba3 0x179640d81008bb3 0x199a2f3c0bb0215 0x63c47445e98202))) (q (q (w 0x17b613d85088bd7 0x17be3c288250525 0xa4a2f8c2b11095 0x23f23e9c2710a16) (w 0x175c44e488f86d2 0x127421388b8912f 0x204c2e385d3113a 0x8d2450c4870b16)) (q (w 0x141c2de48e982e2 0x9a427b48fd885a 0x16ce2d982929213 0xce2485c3690979) (w 0x114c11745e58bca 0x1ebe0f187ae921b 0x243e239802b05f1 0x192413880d50d41))))) (q (q (q (q (w 0x1532488c8990522 0x158c1ef491386e6 0x121c1798510922b 0x245e2cf83e28a23) (w 0x246624e87b7066d 0x125a48dc0ff0ccd 0x11f4241891d8372 0x248604483bc923f)) (q (w 0x17023e1c1e30f85 0xc141f949238af2 0x249e06b83f2924b 0x13ca494c3ed067d) (w 0x121c24e492b9002 0x24be05d83f2925b 0x247a498c2eb07dd 0xda41dd491f860a))) (q (q (w 0xa5428584a29267 0x2fc20183e2926b 0x24e600683be926f 0x202249dc6b102b9) (w 0x164c1ba493d8256 0xda417983de8b27 0x25063ef841c927f 0xf7a4a1c0990775)) (q (w 0xbac1ef494586d2 0x8cc218836908fa 0x25262b78590928f 0xa8419b857f0569) (w 0x253609882909297 0xf7c15783690771 0xda41f1494f8f0e 0x250c4a9c0bb12a3)))) (q (q (q (w 0x11623eec6670fba 0xa8c3c94955857a 0x256615a833692af 0x251a4adc2c90779) (w 0x255e1ed843112ae 0x23f24aec8fb0d45 0xf7c238802100ee 0x1fa4418833907ca)) (q (w 0xbcc20e85ab1026 0xdd414f895891fb 0xc27f85950afe 0xf941ef802100ee) (w 0x16ac40987e90672 0x10c423e44ff883a 0xc54188833692bf 0xab41bd8232862b))) (q (q (w 0xfc08549618d62 0xcdc01282fc92c7 0x27446340258676 0xdf446f42fd8146) (w 0x259628485c2918f 0x107a4b0c30312c1 0x25a627a89678fb2 0xaf43d082e50771)) (q (w 0xa8c24b496b8466 0x257c24181830372 0xb0422f496d8862 0x10c44b8c17112df) (w 0x25d606a826292e7 0x1e4a49ec26f1279 0x25de218895f063a 0x3fa4bcc089077d)))))))) (q (q (q (q (q (q (q (w 0x2ec3fb497b8fca 0x1a8a4bec3f1097a 0x192435181270bde 0x121c35a45ef8c0e) (w 0x2606246849c92ff 0x2244994983869a 0x261e17583f2930b 0xf8a4c4c1f9045d)) (q (w 0x245c07f4985930a 0x262e28485e2922f 0xab24c6c2390521 0x24724c7c40f081a) (w 0x247623e84830652 0x65a4c8c4cf0d71 0x256a4c9c5390a8e 0x139422e49958146))) (q (q (w 0xb244ad8171132f 0x199c268869f014a 0x266e05183bc9333 0x26644cec4cd0d65) (w 0xbf408449998d72 0x26860b8845c933f 0x26664c889990d51 0x444354899f0ccd)) (q (w 0x942c08804933f 0x248e49184669347 0x258e069813712c5 0x9dc21087d909ed) (w 0xd4c35b49a58812 0x8d410881fe934f 0x263c32449a9846e 0x119c0ca82cb134a)))) (q (q (q (w 0x11cc2e1854705ee 0x129c2848539113a 0x13dc0bc81ad0986 0x121c24e84a109e2) (w 0x20c434386af0d62 0x20042d7882d0b56 0xb2e1fb84210b5a 0x43c1de80371209)) (q (w 0xf4c1e782ac85ef 0x120c24981a08987 0x11a44aa453988fa 0x1a7c053895a920b) (w 0x1aa435c84d112ab 0x11740b888889357 0xfcc2b783b31222 0x1e9c18185b507de))) (q (q (w 0xf0427284c307ae 0x48c26786a91356 0x1ac435b86a306a6 0x1aac4cc86ad0d72) (w 0xf0c20e48898d76 0x22244ce49ab880a 0xc8c3c448898d72 0x48c35147898736)) (q (w 0x13444aa86a8935b 0x124d7c6b9099e 0x17bc412829303a2 0x18a408e86a3027a) (w 0x130c1eb832b081e 0x133c2da86a90ade 0x26bc1e08789083a 0xfdc07c86b90d62))))) (q (q (q (q (w 0x267435686b706a6 0x1aac4cc88890d72 0x17be1388290800b 0x128416b81791245) (w 0x9c41494889893a 0xecc49888c09247 0x11641d9c3c1055e 0x20b4354849d08c2)) (q (w 0xf0421185af099e 0x1adc24389ad06a6 0x1ad421b86b9135e 0x1aac35c899d0d76) (w 0x24c600289990d5a 0x269c4d682cb0d6d 0x1aec35a86b90892 0x1449886b9133a))) (q (q (w 0x164cc86ad0d56 0x248a165c1fd04c1 0x652498c6a30f0a 0x11622a2c5030a8a) (w 0x254c17b499988c2 0x3fa17bc0a50776 0x25543594953930a 0x264435484cd09a2)) (q (w 0x1fa417b49558d72 0x1f4c25142f79026 0x2616418889c8fa7 0x202489c36d1225) (w 0x3ec05980af040e 0x2240528667017e 0x224052891a81f7 0x264622982349237)))) (q (q (q (w 0x147c40282d101f5 0xc27d83bf09ea 0xda4254836d06e6 0x22b41ef82af0042) (w 0x1fa440083370672 0x16ac2d685251026 0x1a94357841d0b6a 0x133c35483fd0d0e)) (q (w 0xf0435c84d10d3e 0x8628085468007 0x13c412d848f032e 0x12a41b984b307ba) (w 0xbd417986870d4a 0x96e138880881f7 0x267c09b86a30f0a 0x192433380a50212))) (q (q (w 0xf8c05d80c10196 0x1aa4268869f01f6 0x16d428786b9099e 0x16b440085ab0fd2) (w 0xf0400283fd083a 0x115c23e40fb92aa 0x246c2428235077e 0xda425483dd09e2)) (q (w 0x134434f84cf0d52 0x7cc49d42d185d6 0x29c11a823102d2 0x1214484436d833a) (w 0x2ec1b6848104ca 0x4c435082d107c6 0x13a435b86a301f6 0x16ac3f485b50a6e)))))) (q (q (q (q (q (w 0xf0420e85ad1002 0xc17986b505d6 0xff4268869f134e 0x130c18783d70c52) (w 0x1ac435c84cf0d52 0x2642001c00512aa 0xc35d400589d6 0xe35c899d0d5a)) (q (w 0xf7a07dc4311199 0x11f42d582eb0fd2 0x8c41a984b7083a 0xf041fe84e90d6e) (w 0xda40c184d50d3e 0x1aa41e98233076a 0x139407d86b309a6 0xf4c11987f30006))) (q (q (w 0x3ec35984d30d52 0x1082168c00309ca 0x16b419c84a300aa 0xc8418d858d105a) (w 0xbac3c985a11032 0x25b40c1894706a6 0xcc421884690d6e 0x118435d83fd07b6)) (q (w 0x8cc16e83b880ab 0x1a840fc88f485bb 0xbdc33389530196 0x16d42d585370fd2) (w 0x1a8c1a988fb0842 0xb4400184e70d6e 0x135434f86bb07fa 0x236400180550d66)))) (q (q (q (w 0x15600180550d66 0x9821eec84109e9 0x1a8422bc1f9033a 0xf74259c26904e2) (w 0x1a8c49d86290262 0xf7611c82470492 0x29c134898d0461 0x32c35081f904c6)) (q (w 0xbdc33389530176 0x255a17bc7e90006 0x1acc3d082bd0306 0x1fa417b869f09aa) (w 0x16d42d5856f0a6e 0xc19888fb0842 0x134c07d86b285ef 0xd4c17b80fb8d52))) (q (q (w 0xff402a86b70d46 0x15635d82d10006 0x25b216ec37d05b9 0x134c359846912c2) (w 0x116a16ec2dd0d52 0x231c07d42f782e2 0xb4402a86ab05ba 0x15600186ad0d76)) (q (w 0x3ee1a9848711cd 0x1a1c35289a709fd 0x16aa168c003094a 0x3ec20e844b130a) (w 0x4c412d42dd86a6 0xb4416e86b689ff 0xf0435a82f30746 0x121c47e42d187fa))))) (q (q (q (q (w 0x134c35b83fd06a6 0x1a9435d82d10d52 0x1ab400184a50d0e 0xb461e080550d6a) (w 0x1fa43c383ab07bd 0xd4c20e85ab1026 0x204c3f4894e85bb 0xd4c47d84210b56)) (q (w 0x1ad417986b70d46 0x1e1a1d5c6bb07fa 0xb741d383a5122a 0xff41d586a90d6e) (w 0xb4435a82f30d76 0x119a168c0550d5a 0x112416ec4c5053e 0x146c21985df0b7e))) (q (q (w 0x8340d684b90a76 0x13c427b81790982 0x16b441688010942 0x121c07d841d0b5e) (w 0x3fa1d5c4a506a6 0xeac35b451b811a 0xf0435a86870d5e 0x147e35d800306fa)) (q (w 0x3ee23080fb0d6d 0x209435081f912e9 0x17ac27b454784e2 0x16b4418880108e6) (w 0xeac20e84b70b56 0x1a8c2138353090e 0x1aec07d88cd0d6e 0xc35a86870d5e)))) (q (q (q (w 0x1aa426986b30782 0x15416886ab0a3e 0x25e446140fb8d5a 0xfc405d83c10766) (w 0x34c333811d134e 0xdf41eb83f10c52 0x147e2b9842c8767 0x121c48c889d0562)) (q (w 0x15ce04d88e88563 0x1f7c2e543d987b2 0xa8c15483d88bd7 0x4c421143d98612) (w 0x12dc0b8822e9083 0x139427488cd07b2 0x1acc26b869f0662 0x19241d986a909a6))) (q (q (w 0x1aac07d83f70812 0xc356805505a2 0xfdc27b40fb8d76 0x1a84175827107de) (w 0x12f421381f9113a 0xc26d86a30972 0x175440085d31062 0x1adc2438353093a)) (q (w 0xf1c42043b388c2 0xf6612486290d46 0x24ba420c90d0975 0x9c427b825707ee) (w 0x21040f181f90d42 0xbac1ec84db0d46 0xdec156830f0562 0x1f7c40089ab0766))))))) (q (q (q (q (q (q (w 0x176c2ea850f1062 0x121c24e85dd0ba6 0x118423486b706a6 0x129435286af0d62) (w 0x98a158c6b30006 0x9c435083b383f2 0x15bc148891104d2 0x18a435185b50262)) (q (w 0xc11c824907b2 0x1e1c15789a087b3 0x1ad41f782eb1142 0xbbc444484186a6) (w 0xe9c409882d0f0e 0xeac2f985f90786 0x1abc42083f709e2 0x135c34f86870d4a))) (q (q (w 0xd4c35484d30d66 0xbbe26086b5090e 0x13b417784b51199 0xac4359835307b2) (w 0x1aa426984d70d3e 0x1ad435d8003118e 0xb4435580fb0d6e 0x24b2001c6ad00aa)) (q (w 0x7dc25e405586a6 0xdfc25c40fb8992 0xb460fc88d28563 0x2342177c4311209) (w 0xc043148343023a 0xeae35884c307ae 0x11c1ecc1370215 0x32c06086670c92)))) (q (q (q (w 0x133c35448418176 0xc043fa899c9113 0x1162450c6b10986 0xbf408648d18586) (w 0x4bc3338607008e 0x267217ec111023a 0xc353888911a2 0xdc02685e891a7)) (q (w 0x13fc1b686a08bd3 0xc9431487850902 0xf5c450830106be 0x1acc34f84370986) (w 0x133426888d30d52 0xc35386b1099e 0x1adc35183c10d72 0x1ab427284e90d76))) (q (q (w 0xdb616287a4864b 0xb0c1de800f08bd 0x118449686b68f0b 0x228647588328f4b) (w 0x17a2192c32512a9 0x78c11848d38176 0xc1446983f291b3 0x1eb449483f291a7)) (q (w 0xb0c43447ad860a 0x7540ec850890d3 0xbbc0c1894691cf 0xbbe101842e8307) (w 0x231c1be83d30465 0x8c412283dc91d7 0x9c435081f9014e 0x23621eec6bb09ea))))) (q (q (q (q (w 0x210413882571236 0x1a9c16886a11262 0x143c29b856f0006 0x12cc49d48418d46) (w 0x8e412282470522 0x1354351869f1082 0x23ac35581830d66 0x16d42b783250d76)) (q (w 0x1fca259c5ab0fd2 0x12ca0c1c96b0306 0x12ce35b86ad12ba 0xf7c1b489730465) (w 0x25b417583050d56 0x134c26b86b30d3e 0x1a9c25986a90467 0x16ac3f483250006))) (q (q (w 0x1fce17583428967 0xc35383ab06d9 0xd743038349083e 0x1adc35684b3083a) (w 0x1acc45086a28757 0x107c1d586a909a6 0x1ab4259841d0692 0xf7a1d5c0030d4e)) (q (w 0xb72259c89d111e 0x6b428485c30bc6 0x83424e84a102f2 0x12cc17f86aa85bb) (w 0x1fd41b682eb0986 0x1ac422482dd0692 0x1fa425286870d5e 0x16bc41685ab1062)))) (q (q (q (w 0x200427884c109ee 0x43a2e1c4870b5a 0x32c33380a5009a 0x1aac35088b10176) (w 0x1a7c1b4837d03f2 0x10cc26a84b90976 0x13c426085c30d66 0x1ad424385ad1002)) (q (w 0xbac0218342911f 0x1a8a259c4b31143 0x181c25986ab0a8e 0xb7434f834906ba) (w 0x223c35484d309ae 0xc35386870d5e 0x16ac41887e9094a 0x13c426085af105a))) (q (q (w 0x16b440084f704d2 0x12ce35d86b5090e 0x9c441288bd0d41 0xb741ae86070d46) (w 0x129434386af0892 0x16b440084f709e2 0x1aec2d7882d090e 0xf5c06587dc8a8f)) (q (w 0x1aac350862907c6 0xda41be81f905fa 0x12e425d86a90d3e 0x1acc21984d309aa) (w 0x130425981110a8e 0x16b43f4880109e2 0x121c00186a70b56 0x18a2259c6bb0d6a)))))) (q (q (q (q (q (w 0xbf617e836d07ae 0x151e2bc85e10989 0xbf600182fd0d4d 0x199c31480971169) (w 0x178635181230262 0x1aa400186a711aa 0xd241ae860705fa 0xeac259841f083a)) (q (w 0xbf635b83250d5a 0x25b21d5c31d10ed 0x60c35a44b3860a 0x60e2d587e90b86) (w 0xb7410683590a8d 0x1ad424384f709e2 0x1a1c35286af0466 0x1adc25280030d4e))) (q (q (w 0x20b42d587e90d76 0xf0c2d688010b5e 0x1adc0c186a9078a 0xc35386bb0892) (w 0xd244ae84208307 0x5c434f423386da 0x10c4163845f09ae 0x170e2f088fe85bb)) (q (w 0x172444e45e18842 0x15e42dd842d1142 0xd241ae83590c0e 0x129435286af0bc2) (w 0x13e413d84f68b93 0x1aec2eb88310bf2 0x243c44e44f98d46 0x16ec2c0842d09f2)))) (q (q (q (w 0x10841ac8579100a 0xe9434f85c90b86 0x129435286af09ae 0x1aa41e183c50892) (w 0xc35383c10466 0xb7435a86bb090e 0x60c11986a90d6e 0x60e00186a70782)) (q (w 0x764119c98b0989 0xa4414a827904f6 0xf741c688410472 0x129434386af0d46) (w 0x20042da856f0d76 0x170c26986a90b5a 0x1a9c35984d50d3e 0x6b411942dd8006))) (q (q (w 0x1284106838d08ca 0x121c27b84f1093a 0x1a1c35782dd0d6a 0x20b435986bb094a) (w 0xb762d688010b5e 0x151c11c820d0521 0x1a94357838d1082 0x135434f856f094a)) (q (w 0x1a8c35984d30d52 0x13c41ee897e88cb 0xb4c1ac86a308ca 0xc35385c305ba) (w 0x16b440085b50d76 0x134c35484d50d3e 0xe342a342dd8d66 0x121c471420d841a))))) (q (q (q (q (w 0xdf435a84330972 0x1aa416e86ab11d6 0x1acc35d86b709a6 0x1ab419282fd0306) (w 0xdb216ec5ad1002 0xdb62e184210692 0x13c21eec379119d 0x1aa2106c4f7041a)) (q (w 0x1354269869f06da 0x60c16e86b30782 0xc9435680030d4e 0x16c4158418385fa) (w 0xbf618e888085bb 0xc9624e888b0845 0x117c23088690692 0x11c21b6c2c311a2))) (q (q (w 0x14dc46942f985f2 0x108c16285b5068e 0xfdc3d683050692 0x1ab40c183fd0d56) (w 0x1aca232c0030d4e 0x10dc266848706da 0xc35384650d6a 0xdb635b86b90d5a)) (q (w 0x256c21a8539123d 0x35416283470012 0x1aca232c30507e6 0x119421b84cd0f0a) (w 0x19241fb836d0782 0x1aec1fe86ab0812 0xc35386ad0306 0xb1c1a3436d8d72)))) (q (q (q (w 0x1ae41b6888888cb 0x22442188c286db 0x199c162887f0012 0xf041f880bb01a6) (w 0x19241fb88c706fa 0xdb400186a70812 0x60c35d83fd0d56 0x12cc46d44f98d5a)) (q (w 0x1aac1b680030d4e 0x1ab40c186bb07fa 0x2382259c4f90d52 0xaec4d0453982e2) (w 0xbfc1bd82ad08d2 0xaee35883f307e2 0x1f7c2f488430845 0x1a9c2e685cb0a6e))) (q (q (w 0x22942f445818006 0xbac19f83470692 0x2ec1638581113a 0x1a7c29c84270576) (w 0xfdc26984d70d66 0x60c35d83fd0d56 0xdb400186a70d5a 0x1ad435b84f90d52)) (q (w 0xb1c22e44b38966 0x20b43d2458182e2 0x5c407f845d0a66 0x34c35a8667058e) (w 0x14e415d84310176 0x135c1d486b30d3e 0x106400186a709a6 0xdb427c86a90966))))))))) (q (q (q (q (q (q (q (q (w 0xff420486ab0c92 0x60c1fb86ad0d76 0xdb61c983808577 0x17d220cc88b0945) (w 0x199a259c043009a 0x4843038963135a 0x12cc08888bf0cce 0x1aac20486490576)) (q (w 0x1ab40c186bb07fa 0x962001c0030d4e 0x78c11741838fda 0x102409489688577) (w 0x13e60c784728967 0xf8a190c3210069 0x5bc21945398182 0x43a2d8c19f039a))) (q (q (w 0x102436b45c38146 0xef22f0c4210b93 0xd742f045e9858a 0x1824364856d0fbe) (w 0x17d614981390da6 0xb1436784d30d89 0x1a7a303c345058e 0x1a1e0e88649839a)) (q (w 0x96a350c3530da5 0x1204368425b87fa 0x108a353c485090e 0x1a7a1d3c33b074e) (w 0x67c36846ad8096 0xf0415788168d5f 0x99a358c3bb077e 0x248c35f46b3833e)))) (q (q (q (w 0xf8c36380d70d7a 0x50235ac0bb06d2 0x1fa435a83bb07ae 0x10842da85ab0ade) (w 0x43408886c90812 0x1b5c32580530d5a 0xdf426686d48d6b 0x1b2420488b10d8e)) (q (w 0xda41de86cf0782 0x73443a801302de 0x1b5c35a81d10d3e 0x43408880bb0c96) (w 0x76c36946b58d5a 0xff43f189228d77 0x1af435d86d70f0b 0x34436486bf0d8e))) (q (q (w 0x43408886b501a6 0x3c0e646b58d5a 0x1eb60e8869f0f4b 0x10c436884871071) (w 0x1f3422f8461084e 0x134c26786cf0daa 0x1b5c35681cf031e 0x44007869f0da6)) (q (w 0x1b0a3eec0a30d8a 0x1fb617582f3068e 0x20961a3835f0615 0xffc3644839868a) (w 0x210e35687ac9083 0x1f72343c6ad0d0d 0x63c0e547dd9086 0x2ec287869f04b2))))) (q (q (q (q (w 0x192c35e826f03a2 0x1f7408686bf026e 0x13da421c6090d5a 0x1b4c36b84990812) (w 0x192c35e826f0d92 0x1f7408686bf026e 0x210c2fe86090d5a 0x192c08886c90bc2)) (q (w 0x1ab43ee810d026e 0x35c42185b50c12 0xef41c987b49087 0x1a7a434c87f058a) (w 0x20e60e8883910be 0x74441c80130c91 0x1fb41f246498d5a 0x16ac0cf87e90da2))) (q (q (w 0xd4c34f85e10396 0x192436180130da6 0x74408880bb01ba 0x1a1c09b864b1082) (w 0x43436488430d8e 0x192630486ad0fba 0xd4c1f187eb0bc1 0xeec36986c306d2)) (q (w 0xf041e386c510d2 0x4e431580bb0d9a 0x192c42081110d92 0x1ab43ee810d026e) (w 0x1abc35347ed8c12 0x13dc353c69f090e 0xbac36986d704fa 0x16b43f4880107ca)))) (q (q (q (w 0x3743f6841f0b56 0x192c05d83db1082 0x182436486bf026e 0x1ab43ee810d0222) (w 0x20e635086c28fdb 0x1f7c2f083490c0e 0x1af413782930ada 0x192c3f686c701ae)) (q (w 0x1b2435f8649026e 0x1f7408681110c12 0xd7436945e18d5a 0x1782324c4210c0f) (w 0x123444a47dd8d6a 0x13dc1f180e9003e 0x1fa4400827d115a 0x16d42d585ad0a56))) (q (q (w 0x7e36586890c92 0x1e1432580d10d79 0x1b5c36981db003e 0x181c3ee86c5078a) (w 0x7e08285e10176 0x74c0eb8205085d 0x9c427f84f504ae 0x22c41b8836f0dae)) (q (w 0x34409a86bd0c56 0x143c2f080bb0d96 0x107c2d688010b6a 0x147403f41d3803e) (w 0xdac259820f09f6 0xb407388b106e2 0x107c2da852b01d2 0x50405486d704fa)))))) (q (q (q (q (q (w 0x1b0436281d30c96 0x178402980bb0d12 0xd5435a401f803e 0x1b3400f88690d86) (w 0x7e08285e10d5a 0x7c016c3fd0dad 0x9bc35d85f4803f 0x34c35e864b0282)) (q (w 0x14c00f86c701ae 0x24f435e401f8bc2 0x1eb445f80d70c96 0x53a029c6ad021a) (w 0x9041218081005e 0x147402c80b3015e 0x153428284fb002e 0xd1c361835505ea))) (q (q (w 0xf941b8836b05d6 0x1fa402986c71162 0x16d42d585190a4a 0x1b2c34486c1083e) (w 0x17843d680890176 0x28c36283c70022 0x7c08680950c56 0xb601680178d5a)) (q (w 0x1b1c45f85c90c95 0x1ab400f8017005a 0x248a00bc6c90d7e 0x4b435f401f91ae) (w 0xb404a862a805b 0x178400b8111021a 0x1abc35e40178d5a 0x73c36b892310da)))) (q (q (q (w 0x16bc2b7882d0d3e 0x76c1ae84150b6a 0x3c35f810b0222 0x1b1404a862b078e) (w 0x1ab400b810f0146 0xd1441c402d8da6 0x5c08780110692 0x9f4286402f8d5a)) (q (w 0x3c34386bf0812 0xb430481370c96 0x28c0858111005e 0x1b5c3568017021e) (w 0x142c43640178d92 0x141a017c293005b 0x13d2029c0c3018e 0x16613c82910412))) (q (q (w 0x1fe13887d51245 0x73a054c0490395 0x2be0b7845f08f6 0x74e06280c90a09) (w 0x75e21087eb07c1 0x99a107c3010f35 0x2662121c2650426 0x1040e642f5884e)) (q (w 0xdae0cf82648603 0x10ba1b7c39306fd 0x6940e7437180f2 0x1f6427941a5839a) (w 0x5c33443e18846 0x12ce3f583de882b 0x1b340ae44ff883e 0x7dc26484ba8a0b))))) (q (q (q (q (w 0x43400683bc8a1b 0x72c00581c68a33 0x14ae05f81008a3b 0xef215cc2b90559) (w 0xd122a6c23509d2 0x178616285c98086 0xfc22fac00f0779 0xb6c43d82ad0736)) (q (w 0xa1a303c3bf0776 0x85c0fd46498426 0xd12343c4bf0972 0x1ecc1a246ad906a) (w 0xb1443f88830d5f 0x1e6e1be84be8d6b 0xdf425c8217097d 0x1eb40fd84be8f5b))) (q (q (w 0xb449147ad86fa 0x5b411a402d83b6 0x14405186b48f67 0x1f5609886368d6b) (w 0xb1443f83930779 0xb96172845c8727 0xab23eec2c308bd 0x222c21242bd857a)) (q (w 0x1abc455442590da 0x1172357c2c310de 0x6fc24b47ed8586 0x2c006845e906b) (w 0x1fce1a487f29083 0x8da421c0a10469 0x120a42fc1cf04be 0x128a18fc47f063e)))) (q (q (q (w 0xd4c192487786ae 0x19b4090860c864b 0x213c08648818df6 0x1f1408e86750212) (w 0x422427c1110c6e 0x199408e868501a2 0x213c1fe83ff0c8a 0xd4c20e84230222)) (q (w 0x2226204841e909f 0x223e36384d70e59 0xc1a44ac3530671 0x97c18f848307da) (w 0x11fc41a8264860f 0x12ec25c8307063e 0x860108194860f 0x57241ac76902b9))) (q (q (w 0x12c08648a18dce 0x66428e48a5812a 0x22d633d815d1157 0x57245ec67b02b9) (w 0x234637e88bf8332 0x1172469c6fd02b9 0x117a16fc2e705be 0x10c422d42e78862)) (q (w 0x61c0c081c691ab 0x4e609c88f691af 0x23660e7819b0349 0x99246dc04b021d) (w 0x1c9a41fc199107e 0x1992471c35506ba 0x73a475c3fd07fe 0x138c25c48f582d6))))))) (q (q (q (q (q (q (w 0x16f421644e38776 0xbcc19b48fb8a12 0x23f61798338866f 0x236a47fc1810399) (w 0x242606b89058146 0x432486c16b046d 0x10243a6490f8146 0x242a475c8eb0cae)) (q (w 0x23ac417490b8982 0x24462138472905f 0x73248ac4870cfd 0xc0248cc84102de) (w 0x1040e2491b82c6 0x24a60ef8163038b 0x22f23d2c0090f49 0x55c45a492f8372))) (q (q (w 0xd9245ac1bd02a2 0x10821b1c3630546 0xbcc1f2436586a6 0x24ee06a83f09263) (w 0x19d249ec19b0ccd 0x11ac22d494787fa 0x24f649e88bc929f 0x254e156830306fd)) (q (w 0xc7c4af846b125d 0xb041568953119a 0x131c218867b0592 0x11ac465492f8992) (w 0x7ea4a9c431117a 0x11542708011046a 0xc7c4a9819d1196 0x1324263867b055a)))) (q (q (q (w 0x19a2270c431097e 0xb0427048cb89ae 0x7d446544e1925e 0x8d2465c4310976) (w 0x12ec0fd892f89ce 0xc1a4a9c431119a 0x232c45e8953033a 0x4c00888cd08d6)) (q (w 0x10c427082c90ce6 0x5bc0d0419d858e 0x10c422f81570a1a 0x117c0c2893d033a) (w 0x6860ce87a10862 0x55c0b688b503f5 0x11a415685d90cce 0x117c3d0867b092e))) (q (q (w 0x68418f847f033a 0xc141a1419d8862 0xc1e02483428343 0x1d62270c2f30ef5) (w 0x8ba333c643078e 0x67434148b583fe 0x732465c67d117b 0x146a0c2c18b030a)) (q (w 0xfc4417451b8226 0x2408448cd87ee 0x4cc33b410b8216 0x12023e5c7cb0c0a) (w 0xed41b7493d831e 0x1f2e3e58880876b 0x2432440c0950271 0xa6c2c9490d814e))))) (q (q (q (q (w 0x151e21f85468b27 0x24e2010c1430041 0x144c01e49398012 0x5ac4d4403d8a02) (w 0x144e00482348a03 0x254e2d6880110c9 0x4224aac48708e5 0x25942334957812e)) (q (w 0x210e0b5884292bb 0x258630b83570e3d 0x8ba4b1c04f10a1 0xc7c24b496583ea) (w 0xbcc1f3449788fe 0x25b604f823092d7 0x5724b9c44102b9 0xe5c265497583e6))) (q (q (w 0x15160d585448997 0xe5e1cc83970439 0xd924bfc37d0971 0x1714436495392a6) (w 0xa0c4ba45c590ca 0x73a4c2c26704ca 0x25d4118498b8082 0x11724c6c00f02ce)) (q (w 0x22c24c8c4330592 0x2c28949998262 0x125c0de847e8a27 0x267e0b6822e933b) (w 0x242e1f1890b09e9 0x269e33484d50cf9 0x26ae341819d0cfd 0x25ca4d6c0a50f65)))) (q (q (q (w 0x5724d7c245048e 0xebc081463b8c76 0x1c7c179873e9363 0x26d617988929367) (w 0x1dca4dbc18f038d 0x23431a49b989aa 0x32c32349bb8126 0x23c36f49bd8182)) (q (w 0x1b124dfc62d0cd6 0x26ee4dd862b011e 0x270608c811d0c2d 0x5724e1c75102b9) (w 0xbac23a49c58ebe 0x181e1be8606938f 0x173a4e4c4df116d 0x272e1be893910ea))) (q (q (w 0x273611f811b0521 0x13ca4cec99d0a39 0x16f42608509091e 0x142621381470976) (w 0x95412b8027032d 0x273e2cf8936832f 0x7bc26285510bc5 0x135c39d41ef840a)) (q (w 0x60c1f2455189a2 0x58e0b181cc93a3 0xd4c38d85b9123d 0x1c6a2dcc7390692) (w 0x15e24e9c47d060a 0x9e42f649d5880a 0x275e0cf899c8bdb 0x19ca4ecc2710dbe)))))) (q (q (q (q (q (w 0x18d40888123114a 0x34408549db8262 0x26061ac898093bb 0xd124efc9d70d51) (w 0x271a42ec04310ba 0x72c1a189c7831e 0x239c2f149e18092 0x19cc4ee865493c7)) (q (w 0x277608881230256 0x127c28589e5852a 0xd2442e871a8a17 0x1b7a42ec49d118a) (w 0x1aa24f2c28f13ca 0xe1416e49e793b6 0xd6c396857907fa 0x16ec25189810b72))) (q (q (w 0x133439d81470896 0x109c398870b04e2 0x1ce439e86f70e5e 0x20b42b388010e6e) (w 0x277c36f42dd8ad6 0x1cdc21382dd070b 0x15e64f3892285bb 0x1bdc16e83850e7a)) (q (w 0xb7621387370e5e 0x1264396802513a5 0xe1627983fd090a 0x239c0cb820509ea) (w 0x16ec2de857d0a96 0x51c225844f1302 0x204c2668801105a 0x15942b3856b0aae)))) (q (q (q (w 0x754397868f0e62 0x1aa44eb86df13b2 0x1cdc37b873905ba 0x16224cc73d084e) (w 0x16342f98981070a 0x65c2ad8557105a 0x152c47382030412 0x51c2dd85bd0afa)) (q (w 0xa44266844b089e 0x275c4ed86df0932 0xb740ea86a913b2 0x109c34787310e6e) (w 0x1ce439e86f70e5e 0x248c20d8864828f 0x21b42f9856504e2 0x77c40142dd8ba6))) (q (q (w 0x1b7a1c2c9e103ba 0x8e44f3892305a2 0x127c2ee856f13ca 0x1cbc26a844b0d8a) (w 0x1ce439e84870dee 0x106e0a384290e76 0x101c20282090a8d 0x121c43284f30522)) (q (w 0x101c202857a8933 0x1c6c1a489e08afb 0x20b402a849d0b73 0x121c2b2856b1062) (w 0x8244f184c49303 0x200421084f3080a 0x12742ed85d50fbe 0x17cc41889e08bb7))))) (q (q (q (q (w 0xd6c1a984990e36 0x1c2c14885db0692 0x276c243868f0e62 0x1aa40ed86131302) (w 0x2724168449983a2 0x126413886df0bb7 0x106c26a844b0d8a 0x109c0a384290e76)) (q (w 0x1ce439e86f70e5e 0x69c0c78496828f 0x27520d3c19704aa 0x66c23f441b880e) (w 0x274e24284299006 0x132428484f302e6 0x14f425d81e50982 0x69c0f184b10e76))) (q (q (w 0x109c34787310e72 0x16f42a585710e6e 0x15942ab81470856 0x5ce35485671002) (w 0x69e22f800d0399 0x7ec0c78157092d 0x79625d81e304aa 0x9c42bc81730dbd)) (q (w 0x8d224bc72f0dbe 0x109c4ef409b8136 0x5ca24bc4970e6e 0x129445a417384e2) (w 0x8ec362853d02da 0x8044ed82910472 0x1cbc39c88e70d52 0x12c639a868f0e62)))) (q (q (q (w 0x277c36f827102e6 0x10ac2de8571092e 0x5ce0a384270e6e 0x1eca215c16f11c1) (w 0x5ec4ae44978f4a 0x2794436849f06b6 0x1426243868f0e62 0x15e61b285b90841)) (q (w 0x1014253835b0a3d 0x2194279886d080e 0x159c2b58801105a 0x1cc438589db0526) (w 0x16e60b98487028e 0x101425382d70a3d 0x21942798423080e 0x260440087df0936))) (q (q (w 0x1cc438585670ada 0x147e0e88487028e 0x826253820911f5 0xd6c24e82d70845) (w 0x15f415084b0916b 0x15e42038405116a 0x17ec418882d0fbe 0x82427985f30bf2)) (q (w 0x764309851f0522 0x16e40e881d503b6 0x1cc4385872f13b6 0x1ce424381470d1e) (w 0x1aa436f827102e6 0x1b1428685508963 0x1c6c30985a7070a 0xd241a9835d08c2)))))))) (q (q (q (q (q (q (q (w 0x20c4416886d093e 0x1cd421385650ad6 0xe163978487028e 0x1cec11e88b70d89) (w 0x1cc426084a70412 0x8260a384270d1e 0x3541f989c704c9 0x13c41fb83fd0e5a)) (q (w 0x175441888010412 0xe144f285090ba6 0x9e413e827b0caa 0x51c39785b904d2) (w 0x12c40b98739090e 0x1704233885c870b 0x1f7c2bc88b50836 0x17e42fd8831105a))) (q (q (w 0xa4410484f30be6 0x121c398870b0a3e 0x7640ea81d102e6 0x76c309872f13ba) (w 0x1ce40a384b1070a 0x25d4273822e82e7 0x11b42d3816d0413 0x16f421684d10d8a)) (q (w 0x9e428e88e70332 0x1cc41c281d102e6 0x1cd4213868f0e66 0x1aa42588739028e) (w 0x23c422f41478e7a 0x51e0a386f682e7 0x169c0b684e702e5 0x8bc0b0880282e7)))) (q (q (q (w 0x78c25d84df0992 0x26740c7819b04aa 0x155c0b987351056 0x276436f82930aca) (w 0x1cbc4ed873d13ae 0x10141a98862870b 0xac253c3fd080e 0x11cc432886d1176)) (q (w 0x20c4400882d113a 0x248c16e85670ad6 0x20aa258c48704e2 0x1cd425886df0bb6) (w 0x276c1c2873702e6 0x1cc4385872f0e7a 0x10a20b9c6f7028e 0x13cc22d848502ca))) (q (q (w 0x79426084db0992 0x200426a85510e6a 0xa4c2b285670aae 0x1b144eb89d90dbe) (w 0xe1639789db0e7a 0x219443688b5094d 0x20b43ef802b0853 0x15b444e84731002)) (q (w 0x248c41885670ad6 0x1cc4385827105ba 0x1cf4243872f028e 0x20b43ef8428894f) (w 0x159c2b5856d1002 0x116a214c4870526 0x8f4285846102de 0xac21482790a8a))))) (q (q (q (q (w 0x1cc4385889d08e6 0x121c4ed81470d1e 0x9ec4ae44b18dbe 0x22d424f823d0476) (w 0x1f7c2e989e50526 0x17342e588310ade 0x1a3c39884490962 0x1cd2258c48713b6)) (q (w 0x1cdc25384b109aa 0x1cbc39e89db070a 0x5ce37b81730d8a 0xe2425480770b25) (w 0xff445683df09ea 0xd4c38d83050e5a 0x1fa4175873106b6 0xe162b388010aca))) (q (q (w 0x1aa2254c0d51249 0x13c2e7417382e6 0x207c23d83428963 0xd241ae86130092) (w 0x1cb425486548977 0x12a61fb83fd0812 0x8dc04080890159 0x79c0f6817b02fa)) (q (w 0x65c23383cd03c6 0x15242e085210b36 0x101420d857d0542 0x123424782d70812) (w 0x1f4c25084230842 0x20b42b4852304e2 0x248c2b687df0ad6 0xd4c25d871a8103)))) (q (q (q (w 0x6f42358208815b 0xbac157880b103a 0x1c6c01b88950676 0x67c25885cf038e) (w 0x276c05680810dbe 0x20ac21a816d0e5e 0x1ccc398870b0e76 0x1aa439b88130aae)) (q (w 0x13b40cd89ae8103 0x1c6c18287bd0902 0xf041fb84051346 0x118c2268485091a) (w 0x108c210872d08c2 0x1c2c3c287d30942 0x15ac41687350e62 0x276c491856d0fbe))) (q (q (w 0x2b639b84310e5e 0xe1438d83070c25 0xd241ac835306ba 0x9c449180ad02fb) (w 0x2b639b872f13b6 0x101425489a30e35 0x118c226848d07fa 0x1c2c25184a10842)) (q (w 0x1f7c0be87370e62 0xa4c2b5856d105a 0x1b7c0cf87c104d2 0x1cd439789db015a) (w 0x1cdc40980810862 0x10c439a40818d52 0xb42056c4d50aa2 0x1b120bec2950472)))))) (q (q (q (q (q (w 0x1cf439b80ad0102 0x20ca040c1730dee 0x276c39741978086 0x79e36f86a9094e) (w 0x40438d803708c9 0x344396867305e6 0x99432a80bb01aa 0x2774214826904fa)) (q (w 0x11cc0c7802b0e5e 0x1c2c44e848705d6 0x11bc21981470e62 0x20c404081e70e7a) (w 0xae0b986f70f1a 0x20625084ef0841 0x184c0cb817d0869 0xd241a9835d0e36))) (q (q (w 0x248c14986df0102 0x1cbc39e86c513ce 0x5cc37b8737015a 0xac2e985ab0aca) (w 0x9e413d85088103 0xb7436f89dd0526 0x174c2b2872f0e7a 0x20423784330892)) (q (w 0xae37b81730056 0x13ca040c3190921 0x79426084c913a6 0x5940b686c50aa2) (w 0x155c128873d034e 0x5ce2b388010aca 0x66c12a89af0575 0x1b140b681c7031e)))) (q (q (q (w 0x15942ab8173015a 0x1aa40e8891882e7 0x2b424b86c482fb 0x5cc148823902fa) (w 0x1cbc4ed873703a2 0x1bdc138802b0d52 0x5ac18041738e7a 0x5f639a84d50d8a)) (q (w 0x76c30981d102e6 0x5ce37b802b0d52 0x2b40e3816b0d89 0x5cc36f89d7033e) (w 0x1cdc01586a903a2 0x5ce0b78300815b 0x20c4239818f0a39 0x121c13882910aca))) (q (q (w 0x51c397873d13b6 0x1bdc01586a903a2 0x13141f04147815a 0x126c2f1829f05ae) (w 0x8ec24c88e712ba 0x1cf4362848709a2 0x11240d3816d0e5e 0x7540e8868f0e62)) (q (w 0xa2405686a903b2 0x5f437b802b051a 0x184c35481d1028e 0x51e37b802b03b6) (w 0x184c35481d102e5 0x10cc37b802b03b6 0x51e056846f028e 0x27243dc800f0601))))) (q (q (q (q (w 0x1cd426a882b0d8a 0x5cc219417d82e6 0x11bc0a386df02fa 0x76c3548613015a) (w 0xae37b802b03a2 0x159a056c3fd0841 0xd2419f41479256 0x5b411c82ba82fb)) (q (w 0x144c0b581cc834f 0xae015873883cb 0x253a063c0c709f5 0xd2443c41e782ca) (w 0x12fc2ec837e8413 0x200440c890a8513 0x2b61ae80ac851b 0xe4403682d31095))) (q (q (w 0x108427a8317003a 0x39c08080ff083e 0x14d43ef85f301d2 0x95c2ae85570a52) (w 0x7613b80bd0812 0x1b606583fd12f5 0x95a14fc3ff0a71 0x31a15dc2910442)) (q (w 0xb5423340c78186 0x6b40d884a1093e 0xb4e4dd86728363 0x1fdc1fe80cb0519) (w 0xbcc47c42d58196 0x6d40de848085bb 0x95403a82ee8603 0x11842d3430784b2)))) (q (q (q (w 0x1e5c3e18256862f 0xa4c2b2878d0aae 0x86411743198196 0x80c1b842138426) (w 0x7c62a781f0867f 0xdc614082830a09 0x98c13381b7050d 0x99e02781cc836f)) (q (w 0x57c1c2c1cd0005 0x7c20afc1d1006e 0x1ea203ac14500ea 0x7c6458841f075a) (w 0x7c41d283a9122d 0xf361fe84f483e3 0x262a1f0c4930901 0x13c0e74429833e))) (q (q (w 0x18441a9861e88c7 0x11ac22e446591c6 0x135c26986ce891b 0x12460ee81ca891f) (w 0x24431344938332 0x732048c3a31376 0xd9224cc1df02c2 0x222c462449b9116)) (q (w 0x10641b244a786ca 0xbcc456441986a6 0x188c1fe86148953 0x12ee4a386848963) (w 0x136e330827d0efd 0x198a0f8c0cb03e1 0x9e403a44ef899e 0x142e06586bc8a13))))))) (q (q (q (q (q (w 0xbea0f8c3fd03e1 0x159415d40298052 0xaee297878d0ab2 0xbee09581330c05) (w 0x147e26a84d11195 0x14861f2891307c5 0x14a639284870e4d 0x195229ac7e106c9)) (q (w 0x1ff439e453989ae 0x1cd426a86c48a8b 0x133c3b9448f891e 0x19522a4c82b0e6a) (w 0x45c32744ef89de 0x15a63f884f08a9f 0x19a22bcc1b502b9 0x1b3a2bec68309a2))) (q (q (w 0x1b522cdc4d1099a 0x14aa2dcc59b1372 0x1a12295c3ff0fca 0x1dba2eac6f10f8e) (w 0x147c33445d9899a 0x190409887028bb7 0x48c08e862e8bc7 0x48c09886268c27)) (q (w 0x18ac26a863c8d1f 0x47408b86248d53 0x189c09286468d8b 0x1d940ae46c58d8a) (w 0x1c6e3a1815c8d9f 0x1cf230cc61902b9 0x189a398c645078e 0x1802090c121025e)))) (q (q (q (w 0x4860908605023a 0x1cb639684d30e89 0x1cd639e84d30ee9 0x13da1b7c36f0bfd) (w 0x22423b9c72b0a52 0xe8404347b98176 0x2212043c0f301ea 0x21cc11a40f58012)) (q (w 0x17562ea874c8743 0x1ca23dec4cd0ee1 0xef23e1c723099a 0xd7443647e18586) (w 0x5a40c5845a8ffb 0x200e32d815c88b7 0x1982415c4cf0ce5 0x1d22425c60306ba))) (q (q (w 0x134c39c485d90ca 0x134c32a48638ee2 0xf1c36f48738cba 0xf1c32a46df8c5a) (w 0x28447b48798c4a 0x22ee052810c9123 0x87c04848cb807e 0x10ee21d895c8123)) (q (w 0x72040c43d0101 0x5340d8401d822e 0x5160a281e88363 0x14aa0f4c4310971) (w 0x6e40ae443d822e 0x14ae24387548373 0x2152047c08f1151 0x44c32c48558142))))) (q (q (q (q (w 0x238615789208227 0x962258c35d0961 0x2f412b48e3831e 0xf0449948f184ee) (w 0x23ee0f2800291ef 0x242e309868f0cd9 0x18b2097c12f0c19 0x22ca489c6d90262)) (q (w 0x4bc31748b3808a 0x153e2a7866c825f 0x153c09581230c8d 0x1bd409186708a9f) (w 0x1bfc091867c922f 0x249618081e09243 0xa2b1c563066d 0x1334382492b8396))) (q (q (w 0x4c430049338dfe 0x174420846018266 0x193c094860c928f 0x48c37e42fb85f6) (w 0x9c416a467b8cf6 0x1ebc12b494f8ab2 0x15762b6855d0522 0x7340e78187117d)) (q (w 0xe4c1c0887e8f5f 0x25760e889b68727 0xb4a27ec18f09f9 0x26445940918122) (w 0x22ce0ed85c485a7 0x11d215ec2bd0f05 0x76c3054981890e 0x267605d82569317)))) (q (q (q (w 0x1b5c36987d30d79 0x24ae0e8892a9347 0x1d322b1c5631261 0x26de3bd872b1262) (w 0xf8c42ec85d0e8d 0x26e64008819136e 0x10fc2ca81750a75 0xdd449180590352)) (q (w 0x165614884f50712 0x16523d1c00d0f45 0x32c1f149c780f2 0x1afc26a86fe93a7) (w 0x27663d187ce93ab 0x48431c89c10ced 0x245e48b871e8243 0x27063aa81230e01))) (q (w 0x158a4edc1230df1 0x4cc30845638196 0x22ca4eec71f0dea 0x1d5430b827112c2) (w 0x459c6fb0eae 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,174),(2,8597223194671707512982),(11,12215115830),(14,2535548817783202240660741470543901),(15,309517654212968340240143351840),(16,2435231450700189941770),(18,827043686533867342118183862342),(20,12175328513094859710491),(21,1753174),(22,309519165923712737481087778833),(23,309519165923712737481155018784),(30,23576488605835282576695306),(41,15089733922307694649371),(42,111225787599529900205940815),(44,114859759342597481028821024),(54,309514329630138465305336471574),(58,34456821090472030252523530),(61,127242468005662085500534803),(63,37781330205425513064038426),(64,307042076882487431396084695084),(67,56826155070416369027842188),(71,86441406101644783734988825),(72,7896026205551489114135),(77,101167352037529),(84,932341891634380945),(86,106390084321065885076029457),(87,8671010157771131052174),(99,14351864159359312584731),(122,1094477526070509711),(125,133604757168309),(133,10738720922),(137,702614320642777113),(144,86871620321313),(151,684626314707599393),(156,87421443293329),(162,247607957310063223078939590666),(163,1445724207648178236),(167,14905419600110310195234),(175,3288653839),(177,96768768680078),(185,127005405601937),(190,13893189713),(193,1562782060006162458),(194,128104850071694),(196,7933032294136094572686),(202,1342104577746755594),(203,127007553347729),(206,1094503917570736158),(208,1058466322915647630),(210,1053944579131490446),(211,1040432130981044275),(216,13578424996245335941165),(219,842272098311438490),(220,1067478468093370536),(226,792729753094504593),(233,14942272563556993196059),(235,240188176272891670371462545434),(242,101167352119471),(243,127008761045161),(244,1099011915513651410),(245,11585073225236054728730),(247,4317051569788667977746),(248,37782510941182860168790047),(260,932356185285451857),(262,63140865383266934065693321275441217602),(263,1058459725644292241),(265,103916131229862),(281,289712427268365146958739079202),(289,102816485294234),(297,109411771653769707727052827),(301,309514329630174497402702397472),(307,113811266068646),(324,1094498968896454834),(326,1032515441575152628765896966170),(327,11806479192865622130736),(335,12765583798204147130397),(336,14499591248083033849922),(344,9003105606939157643476),(346,1468229559387750471),(348,8523422699330979070151),(349,86742825904327642453377050),(350,601708682971479263127449272524),(357,8929070911221921120426),(360,133603213639863),(361,968370137823649937),(362,8458542304514273450104985848602655),(364,127007620407462),(366,104576031414278396255363103),(367,127007083249801),(368,977394931881607310),(369,1292566082363932698),(370,1040450824424702118),(371,1094503917571063974),(375,282280554205729115229634494482),(378,127006881423459),(379,127558852821175),(380,7343049349592778218679346689310730),(381,85771571437601),(382,1026942225236975816),(384,129206173704365),(387,52174511276858908223245567086349860904),(388,8634067138824709456076),(394,1504253408134668358),(395,1040455771018879081),(396,3732416480631746550397719739105311),(399,129207784546474),(400,111611974123661),(402,34156139369260888915304480),(406,101167352135847),(411,12322906976431257542726),(415,282280555164973319511150526504),(432,1026937277300465809),(433,14027440272),(434,12987016787981905813536),(437,1058449279075868826),(438,133055538471123),(439,8966099523852983263413),(440,6973711533059362496566),(442,12470512451469814947858),(450,11812520078),(457,1089990971021189270),(459,7859263338288086687922),(462,1094498968695120022),(464,968389380955103382),(467,871610736541905742518072639502),(469,1026942225639629000),(473,1094478076094898330),(474,119861331779735),(486,14020088509750865256508),(490,1026940026482163865),(492,716158662750642318),(494,133605831139541),(496,1058458625931321514),(517,2028478672963555933725056765018140),(521,14832844956),(522,12214255646),(524,34155991763780352463994912),(525,122408351372412926619615298),(530,2535581007247682056356713288040480),(532,1058448728514674833),(533,127008761307311),(534,194621209362531),(535,282280554095039643588122443794),(537,15705358563),(538,16242229475),(539,16242262243),(540,26296350451642499535708185),(541,31738066224962816010682402),(542,3579078221848289452046),(555,8966176069101918019757),(557,1040455771018895529),(561,113811198918822),(562,113259362132049),(563,1621353597059530792),(566,127008761110697),(572,10551929453568162258970),(582,127006881947814),(583,15436791990),(584,788225053955334286),(585,842269349196734606),(586,15906717868),(587,1040432681274704047),(588,824254950418817166),(589,13614206086488030568480),(595,34156139369260889183739936),(596,104576695564622343550132250),(600,8043428996612623147089),(601,1589821252104241226),(605,981871586695684126),(609,125358889951436),(610,1675403390463148084),(613,134706416476340),(620,1751962934055714870),(621,85769423691837),(624,1053910488633172043),(625,8966135551550222180502),(631,133055269535772),(636,1630397080600928354),(637,1751936541212688394),(638,1860080661596823626),(639,29319845736440270149992480),(640,1089973376687399062),(641,14315123789751604543522),(642,819754099772031030),(643,1842008533760098314),(644,2535583470735090244818513565016074),(645,6863008500583537827867),(646,133605830910133),(647,3547451),(648,309519165923766794971811274812),(649,12349530255),(650,3481873),(651,3514641),(652,972895727750733974),(653,10551785325185745502233),(654,11812593834),(655,129203219914782),(656,7017998479299053705295269300813850),(657,3449113),(658,3547417),(660,1053955570891857998),(661,1053911039865626720),(662,3023135),(666,11843318655411913613344),(667,3547423),(668,117658213605404),(669,14794739135668052885538),(670,1765473732937826358),(671,1837531326975754294),(672,3187015),(673,133606032556210),(674,14362787964),(675,35365286459720864111280180),(676,16242229462),(677,3350827),(678,968382783818088598),(679,86871888371745),(680,16242098231),(681,3383607),(682,3547447),(683,3383611),(684,3416379),(686,1059731987518848873676346228762),(687,3121467),(688,3350845),(689,264946977058590268120166260767),(692,1562817797959811164),(695,3547457),(696,3219811),(697,127005942538393),(698,3219787),(699,14647165200672710262850),(700,1026919682966642856),(701,15052993570294320398402),(702,133053122068510),(704,127558852665527),(705,102266997989527),(707,37783211994004011390222362),(708,7674566194725924225164),(710,3481935),(711,3514703),(713,282280555275775397087943393298),(714,284378989985798848779419333305396402693291713761640466),(716,2892119),(717,15436529779),(718,2842945),(719,2842911),(721,3514715),(723,1044962122311065775),(724,1053945129088696474),(728,8375664079363223412878),(729,34156139261156903793066016),(731,824256049930616982),(732,16242229430),(737,118208171557006),(738,37783101309053563100954672),(739,3416427),(740,114363102445713),(743,1058448728514674830),(744,133605831188693),(746,86446239720618523787264014),(747,3481963),(748,128658296430698),(749,129204831371294),(752,118211460325521),(753,83570400698401),(754,24181431311140196295327758),(755,87971601694747),(756,118761685901462),(757,2974049),(758,123617277192009961460531234),(759,11806479192865622130720),(760,16617114724944771795730637837180223498),(762,118761685827751),(763,133605830877365),(767,133604757135541),(768,684626314707607585),(771,8966144560948835467414),(777,83569393541151),(780,810742502202146832),(797,810742502202212376),(804,103915862720668),(819,1089954680358510679),(829,125904685375521),(835,1094498968359354550),(839,711652310518341665),(848,819708463931842614),(851,61057653792546199937327158),(852,126456052252696),(854,8634058125027915120782),(855,8523422700980246069390),(856,532377691032703401500782886926),(857,1058448728716075162),(858,1026938926433427615),(861,819690869933613073),(866,711654513232846881),(871,98967590600816),(879,7896044216647773003834),(909,981883686357368922),(918,126458468679770),(920,963853891463290969),(922,15436791932),(950,98967590600828),(953,14020579451587936239676),(961,1094495120471548102),(962,309514329630138468605683433504),(963,12322934001327489499206),(964,125359158403281),(965,1026938926232289433),(966,3383583),(967,2629919),(968,1445673074652561430),(969,8707921672962785788108),(970,1292568831210160160),(971,10551947470165694996502),(972,986402131606118542),(973,1094498968963571890),(974,1292568830941724704),(975,837722313356206107),(976,1094503917638443206),(977,14497276047),(978,11812593815),(979,12986944725439260139551),(980,1589788262728417302),(981,711647912471961630),(982,8966135553749580988598),(983,68915671633582329186009230),(984,1094495670428688586),(985,1040432681274695830),(986,8412692695292820635790),(987,3023183),(988,10552235715935009497113),(989,101167352111254),(990,15435980912),(991,103366643761179),(992,1094478076094898346),(993,133056343687246),(994,12987016787981636935697),(995,10551947470165694996494),(996,86441775180659589822799886),(997,10604380193),(998,127558852591791),(999,968374535870169230),(1000,10551974489564368805902),(1001,309519165813032273038830600224),(1002,8043465016613079097377),(1003,7490080713748104462364),(1004,3121505),(1005,968361891486449817),(1006,1040455773166624934),(1007,3514721),(1008,1040450275608486038),(1009,1445708812874547232),(1010,1292586425543950368),(1011,3121473),(1012,3383643),(1013,2892123),(1014,1044962121573064870),(1015,2580767),(1016,3121499),(1017,113808983597131),(1018,1040449725382910154),(1019,1414228693312036890),(1020,14362787904),(1021,117659959279646),(1022,111225787599529899735777297),(1023,1040432131183337622),(1024,3416445),(1025,810742502202245148),(1026,14315123807345938333762),(1027,16309330098),(1028,29319845722916825407553568),(1029,1062978718233223343),(1030,16242098240),(1031,12214599767),(1032,1094504467595583658),(1033,3383631),(1034,29319845686895725909377038),(1035,29319698112943135964528654),(1036,3416411),(1037,2744607),(1038,1044962120432017583),(1039,1040432130981970062),(1040,85766269542459),(1041,8929061886975671803965),(1042,70730204169238078947467406),(1043,19647110820264355939139598),(1044,981870487116439579),(1045,117658348314654),(1046,3481969),(1047,14631010397),(1048,3383659),(1049,127007553347726),(1050,1089970077414260850),(1051,3023211),(1052,927841585306673206),(1053,2974017),(1054,1053962723422486682),(1055,842269349196808334),(1056,15503999119),(1057,101167352111263),(1058,102816753819802),(1059,1445688469694595098),(1060,19647258443769736931311642),(1061,702640713217220636),(1062,247607957051759260403119570954),(1063,7139947978865406967813683114868815),(1064,114363102060686),(1065,990912328639144095),(1066,113811735707807),(1067,1058466322848465038),(1068,1508768004556062768),(1069,96218408665131),(1070,114856586921469712085499964),(1071,56524034363536096271450254),(1072,96218677321870),(1073,15436791920),(1074,14020088508102268911676),(1075,972895730905194646),(1076,1026938926433222798),(1077,1094495120404332698),(1078,13577366650333239574576),(1079,1040449725315760270),(1080,702630265642000443),(1081,126458199769116),(1082,14430126247),(1083,13577312602188029493265),(1084,7895909108658951888924),(1085,120410617782426),(1086,99517681959056),(1087,118211594543254),(1088,10671562897),(1089,932356186829086879),(1090,1094477526070509718),(1091,1094477526070542490),(1092,12987070831177165439005),(1093,3023201),(1094,1094495120471548054),(1095,119861130215514),(1096,100616052662417),(1097,27808651491856696322809878),(1098,12322934001327489499150),(1099,15680295474736128606282),(1100,11806479192865420607517),(1101,34155733486843123370377230),(1102,13356005721448725102666),(1103,12986944727638752886807),(1104,837768498281513018),(1105,32342381650910976496230442),(1106,96218006151321),(1107,29319698112917294823981070),(1108,10551803340134145040406),(1109,102816149790893),(1110,12765709902292852490266),(1111,1562802403186245664),(1112,29319845736440270149648410),(1113,70729761154601247316869179),(1114,111234162421339913628229664),(1115,1099011914909311159),(1116,15503999081),(1117,968374535937319054),(1118,1058472916629209118),(1119,8412557569709665771688),(1120,29319698112943136233275424),(1121,29319698112917294823981078),(1122,13577312604388730871887),(1123,133605361385687),(1124,1873550777474809888),(1125,968374535937319057),(1126,115459191160925),(1127,133605831123154),(1128,6899893027719043416128),(1129,98967590600768),(1130,1094503917638443174),(1131,101716571013289),(1132,837765749569536142),(1133,96217939001494),(1134,1562802403186180128),(1135,14497276114),(1136,118761684787223),(1137,1414224295265525786),(1138,1040450275608510671),(1139,123616834470152191827386402),(1140,127005942538390),(1141,119857237205085),(1142,240187873930747283524966146070),(1143,240188176272891670370858786847),(1144,11585118260681968443421),(1145,13356171447),(1146,100617059385486),(1147,118207567044691),(1148,12765561280205473407007),(1149,12349530288),(1150,12322906976431257542670),(1151,833262699832221838),(1152,118208238706833),(1153,10551893412126692425745),(1154,118209245339802),(1155,11806208971389683367961),(1156,986406528444915871),(1157,86871619936289),(1158,118209782366383),(1159,118208238706830),(1160,1630427866926506026),(1161,837753100084658209),(1162,8633787863964255625246),(1163,113260301500449),(1164,127008761053359),(1165,96768768680081),(1166,129207784677578),(1167,1058470171944542412),(1168,1035914782559707169),(1169,11806479192865622065184),(1170,1058456974986117264),(1171,990912328102273183),(1172,96218677321873),(1173,11409670193),(1174,13577366650333239771216),(1175,128105386918038),(1176,12765628834750780792858),(1177,16242229312),(1178,34155991687204313848217632),(1179,12765709898993713274909),(1180,14430126223),(1181,990912328639144093),(1182,129758144315435),(1183,12766097217358431739983),(1184,1932097572630626384),(1185,972895731106177177),(1186,1558361475721683018),(1187,1094498969097814220),(1188,2744641),(1189,454634191891773956306766173656031850725442),(1190,11806353092076122865689),(1191,1032515439619671655611617468447),(1192,1558361475721682970),(1193,309519165923789313519502458912),(1194,13356005721448725102634),(1195,824246703410593945),(1196,827042477460455760500823244872),(1197,127008090284182),(1198,96218407903275),(1199,1094504467595583690),(1200,927820695659610193),(1201,114363102257303),(1202,1094475876803190950),(1203,1715924790516842528),(1204,37783211944482009621430304),(1205,12765628834200420999194),(1206,968375087236792473),(1207,127008761258150),(1208,127008761258167),(1209,124806650757288),(1210,8412557571359201657000),(1211,73450951463264434129682638),(1212,118211594469399),(1213,29319845686869884500394006),(1214,777500098112323837167787278395),(1215,1099011914909573335),(1216,13356005721448724906026),(1217,13577366650333038239821),(1218,68915671624569631903293594),(1219,120960977158219),(1220,1094477526137757862),(1221,6862837375893064073265),(1222,8412557571909225906343),(1223,1026942225773822109),(1224,1053969871388991654),(1225,262473513392650549699564290058),(1226,127008090284191),(1227,127008157253798),(1228,240188176272918693068134367257),(1229,118761685827743),(1230,1414215499172503602),(1231,1040432681274720431),(1232,127558852591799),(1233,460568704576237018929451892768),(1234,37782916796570231252451357),(1235,126456052301854),(1236,1089973376687325334),(1237,1040418382992457758),(1238,8523364137141049614495),(1239,124806986391724),(1240,10551929462364255281166),(1241,981897975645864011),(1242,264946977058585753522872246294),(1243,104580717454789896468922394),(1244,1032512722968162813316231036954),(1245,963870386016215063),(1246,711654509138894875),(1247,7896044219949998620695),(1248,128649974259743),(1249,98967590600800),(1250,1035926881885814886),(1251,284378989985798848779419333305396402693296112412147744),(1252,1094498966815842487),(1253,8966176086146227331247),(1254,11806208974138932191257),(1255,10588994098295986184221),(1256,27808651491857247890653210),(1257,12765561280206010277919),(1258,15436529728),(1259,129207784399023),(1260,972895729294237850),(1261,981838051120783391),(1262,113259361976353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277e30a81330df1 0x10ba4f0c1330c39 0x80c11189e380e2 0x1e5c12b817503aa) (w 0x14dc28789230522 0x9c43b985fd0ade 0x1c9c38e86f50196 0x21924f2c6710e42)) (q (w 0x19dc13888f90fe2 0x1d5c39f87551366 0x168c2ae49e78df6 0x276c33a49e98112) (w 0x27064e0867e93b7 0x27424f5c7e91261 0xa060c0c104ee 0x26408689d18096))) (q (q (w 0x4c44ea49ed8222 0x1f5437c49ef8d52 0x4c444086328fab 0x17ec3ef841f13ba) (w 0x1cac37a82710ee6 0x1c0c1a9842493bb 0x122c119442584b6 0x5d434c87630712)) (q (w 0x17bc43283cd09ee 0x94a1c4c27100b2 0xe243818865090e 0x24c417983df084a) (w 0x20c43f485b50ade 0x107c2d688010b56 0x1be4138885c8713 0x25064a085fa884b)))) (q (q (q (w 0x27c63a4842506a6 0x2792483c1db120d 0x16524f2c72b122e 0x274c138825900e6) (w 0x1a5c38080cb0f2e 0x1fa440083890cfe 0x16b42b785370a1e 0x165620f85b50b56)) (q (w 0x1a041a9894110c9 0x10724a0c2710246 0x19b41a988f90fd6 0x270417989410e06) (w 0x1a022cac9f10b2a 0x24c216ec74905ba 0x20c43f482f304a6 0x2734046879084a7))) (q (q (w 0xa363fb828c9283 0x270615182a50821 0x18fa4f0c9e10ea9 0x27864f081311102) (w 0x185a4f9c045121d 0x4b63008639025a 0xc1a300c4d50ee9 0x27d62b785ef0a1e)) (q (w 0x25dc2188329128d 0x143c3fb84bc928f 0x10442fe8395073e 0xfdc242832909ee) (w 0x159c2ab828c873f 0x60c4e9428d8aca 0x135436347f78196 0x1bd4138877292ef))))) (q (q (q (q (w 0x204c157833693ef 0x21941b485f30772 0x14624fcc3530a22 0x14664ec80a501d6) (w 0xa4ecc5ad06c9 0xb5c21d49fb82da 0x164c1e5863293fb 0xda41c382f11286)) (q (w 0x95c1f183e500f2 0xbc639084a50746 0xbc405d89050005 0x17f42f9850f0fd2) (w 0x1c7c39289f713ba 0xe341a7854685e3 0x75e179838903ae 0x75c08888a50bc5))) (q (q (w 0x1d5c38a84bd06d2 0x78c10284890982 0x95c27b84f510ca 0x1fa428785f30006) (w 0x75e25289310b4a 0x26e412c89c704ad 0xd942da85ad0a1e 0x27841f2c3650fb2)) (q (w 0x75c34b87770eaa 0x164a0ebc4a5051a 0xf7c210834f869e 0x15942b687e90fbe) (w 0x1640ba82328b27 0xe342c985ef1246 0x122424582f30712 0xd3a244c4f709ea)))) (q (q (q (w 0xf7c21083870696 0x17cc2fd87e90fbe 0xd3e17983890912 0xd3c08887db0bc5) (w 0xe8c3ab86990ec6 0x2942138686870f 0xda441883bb113a 0xe1c43285110be6)) (q (w 0xe1e12884a505e6 0xc30e804b07b1 0x27b431f448983b6 0xd4c24487850262) (w 0x3341c387770eaa 0x75e1d181d70176 0x1c0c38089f90df5 0x27f20ebc2f103ae))) (q (q (w 0x21b420e805502f2 0x94c1a985ab0ba6 0x1c0c38086fb090e 0x9cc13a868d0dea) (w 0x11240eb817984e2 0x143c038825684a7 0x16942978797069e 0xb74065894f0246)) (q (w 0x129434c87630d02 0x9d61d189f90e06 0x32c091828d07c9 0x1a5c3bb87010cfe) (w 0xabc17a42f1894a 0x20b419b847100aa 0x17cc2fc88131062 0xbcc432848706a6)))))) (q (q (q (q (q (w 0x9d613a82f080ab 0x5e412989e713ca 0xe8c2248413128e 0x1b0a129c4a507ee) (w 0x1b4217ac72309aa 0x27521a7c76f09aa 0x15a4498438784e2 0x76c30d43e5890e)) (q (w 0x11c608881370f0a 0x42c05d818307c5 0x1dc437f835308e2 0x120426a818f0ea6) (w 0xda41fb81d7002e 0xe54208831d0652 0x104c28c82f511be 0x94c28c838704a6))) (q (q (w 0x3c4033410b8826 0xd24319813b016e 0xdc04480ab0c22 0x2b4210823903a2) (w 0x248c3e48797083e 0xa3429785ad0bde 0x245c13880cb129e 0x1c7c39386f50ce2)) (q (w 0x9d44f3406787ee 0x9244b640b78746 0x16d40ec89f481e3 0x7541a983650f0a) (w 0xd4c078890b0f0a 0x1a0433c86770a3e 0x63c25b87f70bb6 0xca418e848108fa)))) (q (q (q (w 0x237c1b483950822 0x19c25283f7016e 0x24c205bc4130216 0x1fda0c1c8650fe2) (w 0x237c1b482fd127a 0x32c1cf818305e2 0x1bf4381866d0df6 0x27041fb83a3016e)) (q (w 0x2de209810b00ce 0x1044159830f0a8d 0x17442b183e5071a 0xfdc21987010b2a) (w 0xd4c37f86f3094a 0x19b406586fb0e06 0x3c4309836483af 0x24743f484b70b56))) (q (q (w 0x237c1b482fd13a6 0x1bec26a86bf03ae 0x1bf4381866d0dfe 0x19c05b827104e6) (w 0x94c20989c10216 0xb52033c3f70746 0x3c629780b78ab2 0x1b4a085c9150d01)) (q (w 0x276a0ebc77109aa 0x17ec3ef8365132a 0xfdc39f8947084a 0x94e03387490e3a) (w 0x7640ea893d060d 0x200449185ef084a 0x16b426a856f0a1e 0x1d243a084210b6a))))) (q (q (q (q (w 0x1622139c6f904e2 0x4444ef87d50f46 0xc8c194832b04e6 0x237c1ca82fd0822) (w 0x1d143a184a507ee 0x1cfc1a989c104a6 0x19e03387490e3a 0x94e09188dd11f1)) (q (w 0xbcc12989950d09 0x1d6c4a383530ef6 0x1c1c3a6872b07ee 0xa129c0670efe) (w 0x135436b4273921a 0x1a1213ac7750a32 0xd4c1b4827511de 0xfdc209875b11be))) (q (q (w 0x1dfc383872b0e9a 0x279a033c25300ce 0x4c44b342538b2a 0x1c7c37a863313ee) (w 0xace295875684eb 0x179a16ac9f10e7d 0x1d540c18137008a 0x178a178c7571166)) (q (w 0x253217ec38900aa 0x16d42b78701047e 0x1ddc31f8353083a 0x26b400b82f105fa) (w 0xb540bc800309d2 0x251c1eb827504a6 0x12941fb83a30892 0x5e603384130782)))) (q (q (q (w 0x19c448b894f1191 0x9c4178800285fb 0x232c4f742f18df6 0x210a187c111025a) (w 0xe241a7838789d2 0x12941fb8003061e 0x22ea187c3d70782 0x226c08889ef006e)) (q (w 0x1c0438182f30712 0x104c25282f1061e 0xf041eb817904ea 0x9d416a83f700ce) (w 0x19c1eb83c107ee 0x1c7417e86f484eb 0xe8c13a82530e3e 0x19c1e084a507ee))) (q (q (w 0x1354421801684a7 0x9d63a9800309d2 0xb5608889010259 0x24f412a8221060d) (w 0x17bc27b8175035e 0x10fc2b7850f1002 0x20244b485b50b5a 0xb54178c271083e)) (q (w 0xb561eb83c107ee 0x2943e780eb0219 0xbf61c3800281d7 0x1bfc03384d50d7e) (w 0x94c252827505aa 0x1044194831d02f2 0x23ea13ac0670736 0x17bc16ac1d10472))))))) (q (q (q (q (q (q (w 0x250414686c91246 0x18e413880cb0236 0xfdc39f86fb0cee 0xca4178428d87ae) (w 0xbc61fb83c1063a 0xda435f84e90741 0x1e5c4e984d50112 0xbc437c866d0dfe)) (q (w 0x16d42d585370fd2 0x9d4146890b083e 0xfdc0bc83d704a6 0xe6c20883c1094a) (w 0xd4c3a4417980ce 0xb743bb42538e3a 0xa36179889c84eb 0x23e216ec9770e89))) (q (q (w 0xdd2178c123115e 0x165c11f80b10716 0xefc28386d70112 0x1e1c01b82af0f9e) (w 0x1a141b4877f1136 0x33c06580cd07be 0x1dec4db82f30176 0x1c6434e84a50746)) (q (w 0x16d4292874d0e56 0x107c2d587e91026 0xf041eb86450262 0x23643b640cd87ee) (w 0xda40b585ff0932 0x274c01b86230006 0x1a142ea80cb1206 0x16d429b874d05fa)))) (q (q (q (w 0x4c420f85ab0fd2 0x94439584d50dae 0xf041fb83d70c8a 0x1c1c06689470eea) (w 0x19e0bc80670eb6 0x19da066c2bf0f15 0x153c37d8659022a 0x4b409786fa819f)) (q (w 0x4be26a86c8822b 0x15720bcc9bd04ad 0x24fc25c42bf8fbe 0xbf6219834f05ea) (w 0x22fa187c6010dad 0x1e944ad438783ee 0x9941c382628713 0xe2e0fc890c870f))) (q (q (w 0xe360b880a71109 0x21b2097c12f0ea5 0x1f7c2e983650516 0xa2e1a985cb1062) (w 0x21b401389eb0ba5 0x16f42a588e7032a 0xa2c44e8475085a 0x121c1a9827b04f2)) (q (w 0x1bb437182f300aa 0x1bac37286f10db2 0x656224868b0dba 0x139c235821d12e5) (w 0xb243e680ef0332 0x12d425b826304c2 0x5bc235899081df 0x3bc140828302ba))))) (q (q (q (q (w 0x12940ca88df0882 0xb243e640ef87ee 0x3bc131c4e5032b 0x1c94294847281df) (w 0x594246439f8e56 0xb240b7845e88e3 0x104c03380ef0913 0x19fc146868081df)) (q (w 0x3bc001448b8d0a 0xace159875a81df 0x34446289db0935 0x11c422e838708c2) (w 0x12363a182c902de 0x20c40e3842709f1 0x17cc0e8816503ce 0xa0c42e85c50e36))) (q (q (w 0x121c24682690502 0x1aac3a483530e8e 0x1c743a686e10e7e 0x104c03383f701de) (w 0x1236068890481df 0x3aa24dc4d50d79 0x113c14640eb8096 0x16ac40988310f0e)) (q (w 0x3ac335812306ca 0xfdc36c80030936 0x1bb436e86eb05e6 0x3ae37486e30de2) (w 0x2ec2f984fd04c9 0x121c17983e509e2 0x4bc2d5884e889f 0x12e417e83b50fd2)))) (q (q (q (w 0x1bea17ec3c10866 0x1f2c0d483650526 0x9c0ae89290042 0x11d414d8077031e) (w 0x15bc41887df0a22 0x17cc2fd82690506 0xf94278844f0bfa 0x75c24382fd0982)) (q (w 0xf5c1a7830f05e6 0x248203bc4330a1a 0xcdc24e8421089a 0xd4c416858d0b56) (w 0x75c2d087e9090e 0x4bc1a782f307be 0x1dc46f830f06d2 0x104417a82ab091a))) (q (q (w 0x19c07584330ba2 0xc1fb841301de 0x1dc1c5800280ef 0x3bc033841301d6) (w 0x1d141c5897680ef 0x3bc03380770dc2 0x147203bc0770d56 0xc7440540eb83a2)) (q (w 0xe6c46f40ef8652 0x126c37442fd872a 0x1dc4a380670717 0x19c077800280cf) (w 0x19e03b82fd0822 0x3be46f84b704e5 0x13a400180a70f75 0xca423e806701de)))))) (q (q (q (q (q (w 0x1dc17e8411063a 0x1de0ed882680cf 0x3ac14a40ef8072 0x1b24091866881d7) (w 0x8e40f1884885fb 0xc760b687b3046e 0x19a21cdc00911e9 0x302048c9bb0122)) (q (w 0x9dc37440c18806 0x72400143b58cba 0x19f421c865c8393 0x40a1f2c63d0dd2) (w 0xbfc3fa44118072 0x10dc2fa87dc8873 0x1da417f83050986 0x7440e4444f8586))) (q (q (w 0x11ec230877d126a 0x46c11f8349086e 0x190c1a2845f08ba 0x2400787050afa) (w 0x113c1c980a3013a 0x87c2dc85510586 0x1a0c02886b88727 0x1f142da85370fa2)) (q (w 0x190c1af877d0c42 0xf041eb84c30eb2 0x21bc01b87f50ed2 0x154410f85b90726) (w 0x15441c9886f0f46 0x13d2028c21f0b72 0x88c424435f84fa 0x238419d4393844a)))) (q (q (q (w 0x126e1eb895a889f 0x27410f85b90aa2 0x26542dc449d8aa2 0xf2c2bd44f1843e) (w 0x17b418884f98792 0xce44e6842306ca 0x7642c685650b56 0x40c41385330f1a)) (q (w 0xc4611f8353011a 0xd942f6831509f1 0x15942d589cd0846 0x8040ae431586a6) (w 0x51437780750926 0x1e342a980ff044e 0x57c0e68165062a 0x1da40e881d503b2))) (q (q (w 0x3bc31080030b72 0xec01b808d047e 0x1e04382890b0622 0x127432187590efa) (w 0x1ca43b387170d36 0x51610f857d00a2 0x202c377805309f1 0x21b424283130ef2)) (q (w 0x1a6c38b87670942 0x3fc21185dd05d6 0x15b42b7878d0fbe 0x89a100c2950aca) (w 0x27342f780ff0a12 0x16442b785370aaa 0xcd4100815f028a 0xc11f8353011a))))) (q (q (q (q (w 0x1c1448583110076 0x190c3ac877d0f02 0x1d9c38b869b093a 0x87c2be80510e52) (w 0x57c03a8226828b 0x17bc14a80ff04f2 0x15bc29b8555139a 0x252a03ac23f011a)) (q (w 0xd941e483cb080e 0x1d42c885b50846 0xd4c188803b028a 0x1df43c087051216) (w 0x1c5c3b3857d0eb2 0x135c26a821f0d36 0x127432180510e52 0x34c4c3895880eb))) (q (q (w 0xa84331874b0afe 0xfdc204840707fa 0x108c1b283c90796 0x135438b87670b6a) (w 0x1d424e864309ae 0x516028872906a6 0x76c06883d90c41 0x226414a86ef0cc6)) (q (w 0x1274321823f0bde 0x806382815f80ea 0x1e0401b81450ade 0x8043c041458eb2) (w 0x5142c8856f006e 0x242409b8822828b 0xc3108045121e 0x1d42a88291120e)))) (q (q (q (w 0x12743218705047e 0x15441e084f08403 0x15b43ef842300ea 0x1d62100c7590402) (w 0x202113c72906a6 0xb3c17981b307f2 0x128402b80ad06ca 0x14543ef833b0672)) (q (w 0x15b449a8813105a 0x241c0ed85650ad6 0x1140af4279847e 0xd942da80030ade) (w 0x9e4310878107fa 0x1c14100874b0eb2 0x127432187290e2e 0x5140288075044e))) (q (q (w 0x1c140988758808b 0x1df424e8643008a 0x74424b8002808b 0x14614982910472) (w 0x125a0a2c1dd02e5 0x51441a824703be 0x15ca0a2c0450daa 0x11436a815f8492)) (q (w 0x8061d186670a92 0x1082113c0a70bd1 0x132a13cc34b07f6 0x13b411883bb042e) (w 0x125c0538548842f 0x1b543dd80450daa 0x1eec36a42cf808a 0x11436a80a1008a)))))))) (q (q (q (q (q (q (q (w 0x1d2c1a488ec8623 0x25d442b83410dde 0x117c0da843708f6 0x144c163839b08e2) (w 0x1524100816d045e 0x1b543b480a70e76 0x1a0c09182cf008a 0x2243ac87050622)) (q (w 0xd4c3e987808403 0x11844ba877d0dde 0xe6c40e8471036a 0x15240b6822f0022) (w 0x11436a8769014e 0x1a0c09182cf03a2 0x1ca43ac87050622 0x11436a87bb0402))) (q (q (w 0x80412281448403 0x5162a480450daa 0x209c31081db0ef9 0x23643418037028a) (w 0x8dc04480a70142 0x91c12288350472 0x80412486430262 0x1c143ac80450daa)) (q (w 0xb3e0458506828b 0x80412281ff0289 0x51602286d502d6 0x91c12288350332) (w 0x7fe10080450daa 0x188439481dd0151 0x2a61fe80ad06ca 0x1882188c0d51309)))) (q (q (q (w 0x1de439481a10092 0x21941b2834906ba 0x198c13e84090842 0x1f7c054874b0622) (w 0x3ac2b3856d1002 0x1df43c081ff028a 0x92441a86430262 0x80411c8245048e)) (q (w 0x1b5438287590ed2 0x10ea022c6b9008a 0x1bc07f40a982f6 0x2182037c08b0162) (w 0x14dc081408b833e 0x5ee11f8290828b 0xf7a0ffc353102d 0x1ab41a3420187fa))) (q (q (w 0xc563db833a8627 0x117a19ac26910c9 0x17ac14643d982da 0x132e2cf83e6893b) (w 0xa278c19f0005 0x73c00144fd8a3a 0x14462e780028a13 0x145619c881b1205)) (q (w 0x1b2431c88291281 0xfdc21045198df6 0x14ae08d89408a3f 0x1282075c19f01d5) (w 0x66c248454b83b6 0x153e1d680fe8923 0x107a2a8c0bf0a35 0x2405a455387fa))))) (q (q (q (q (w 0x64035806901da 0x3b63ce810080d7 0x155639b84d70da1 0x15a61c382c708e1) (w 0xae22bec78d0201 0xd841a1834505fe 0x15fe1ae84208573 0x118a2c4c3530845)) (q (w 0x76c3fe459382de 0x68e0d182608b2b 0x15ea2cfc0370201 0x14522dcc3c3078a) (w 0x82c42645158072 0x1bc0588177035a 0xeaa037c0b3052a 0x2ce1a1834505b6))) (q (q (w 0x71c46b81bb0d9d 0x1efc48141778432 0x74414a85650f1a 0x1c9c11c81c702ee) (w 0x12c340811f009e 0x5ac3d780410c3e 0x1c0c3b287bb03e6 0x82e420881e835b)) (q (w 0x91c36781990359 0x5ac11b81f30f76 0x1be0378290835b 0x7ce12282470d9d) (w 0x98210cc7910521 0x8ac0f9819902ee 0x5de16881ad045a 0x6b405384cf0e71)))) (q (q (q (w 0x19320bbc1770efa 0x6b6323865711f2 0x7ce3a480cb0dd9 0xa115c6130df5) (w 0x273c2a8422d8d66 0x17163f788f08b7b 0x209a2eac4cd0089 0xe122f3c23f011a)) (q (w 0x1e5448145eb83a2 0x46c11545ed83b6 0x8ae48586390cee 0xac2fcc4cf0089) (w 0x184605381f90c03 0xa4a0bbc1770d6d 0x19da26dc70309b6 0x19ec3a844bb8976))) (q (q (w 0x11944b087568c27 0x18762ea875288cb 0x5e21a0c3270681 0x19dc39f808f0fde) (w 0x1b8c31c872f0cb2 0x2fc2a78936811f 0x42a0bcc7e90f1a 0x200427b8179033a)) (q (w 0x100c2fc85650ace 0x5e4336867d04fa 0x1fea0cec4d30aca 0x1a222a7c3a300a2) (w 0x13142ef853b00a2 0x13dc0d98391087e 0x3a4073835f00b2 0x2fc0bc85270be6)))))) (q (q (q (q (q (w 0x100c26784d70a9e 0x226413e829302ea 0x6cc1c88232887f 0x39c1af805909ee) (w 0x5e429385f301d2 0x1a5433e875d017e 0x22641498175087e 0x100c26984cf04fa)) (q (w 0x22dc06086d8817f 0x257c218818f05d6 0x121c38140c19022 0x1304060870101cf) (w 0x100c27b84f5090a 0x1b6406d83b28183 0x17cc060826904ee 0x1afc33686ff02f2))) (q (q (w 0x135c070819d017e 0x2fe1ed84d30bf2 0xe641ca80df01ed 0x30621881e90562) (w 0x3860ae819b0005 0x2044218846d0bee 0x17e424280e70e02 0x1bfc37e84d70d7e)) (q (w 0x1bf407040e789a6 0x1afc21885f708da 0x17e426986ff09ae 0x131c4b882ac81c3) (w 0x7040df84570182 0x574070847f063e 0xe8c218846d0bee 0x135c35f83db0bf2)))) (q (q (q (w 0x30626986ff0dfa 0x1f02070c1f10df5 0x9140ae88d10506 0x1bf40b68989048e) (w 0x63c488828881d3 0x17e40fc83a30f82 0x91c0b4898881ef 0x68c14088d282f3)) (q (w 0x14dc3dc862e833b 0x3dc16885cd0492 0x5e40ce82830766 0x38436c81f901d2) (w 0x1bfc07380c10e02 0x135c32786bf0cda 0x2fc1ed84d30bf2 0x3860cc80028183))) (q (q (w 0x39e2fc82830f82 0xf6c07380db036d 0x39e2fc81f902ae 0x3a605d83870005) (w 0xf8c24385850051 0xe94106857707be 0xd941ac835b0786 0x16d42fe8421083e)) (q (w 0x1b2c36084cf0b4a 0x3fa014c3fd09ae 0x1b4c014853701d2 0x19a40ac81510bf2) (w 0x1b2405f864b0506 0x22c207bc4d701ce 0x3dc1d483ad01d2 0x5442fc86c907fa))))) (q (q (q (q (w 0x39c325828302b2 0xcea073c0bf09ae 0x79c0ae40e986ae 0xcd42b440f78a1a) (w 0x7fc2d686c31002 0x26c41d4889f0176 0xa429b81030202 0x123c2fc86c907fa)) (q (w 0x1b4c26b86cd0746 0x17e407b84310da2 0x135c36683a3091e 0xa626b86690006) (w 0x182401c82c70d85 0x59423881cd03be 0x135c1d1848f006e 0x20ec4aa40f78006))) (q (q (w 0x74411c86d3052a 0xdfc0c785b1072e 0x10c4368800304c2 0x7dc28680fb084e) (w 0xdc07b850506e2 0x19a4325848f0052 0x17e41ed84d70746 0x3de0fc82888053)) (q (w 0x3dc4d782d10bf1 0x39c01483a30bf2 0xa606080bf07b6 0x25cc264836f09d9) (w 0x2fe4d7816908a6 0x11ac073c01108b9 0x1b9c4b2815d046a 0x51205fc0bf135e)))) (q (q (q (w 0x127c40f85dd006e 0xc24b81d1036a 0x1ba426b86bd08c2 0x224073866b09a6) (w 0x23a426986e90dda 0x135c35e86ed090e 0x1ba42fc84310dd6 0x8c23940e789a6)) (q (w 0x1494418810300de 0x16d42d5856f0a6e 0x1a2c1fe86df083e 0x1b8c31686e50db6) (w 0x9244df8239090e 0x135c35e80bf01ce 0x17e421886eb07b6 0x134c374866b084e))) (q (q (w 0x1bb41d180c10052 0x135c35e89fb0052 0x8e01484d30dd2 0x1af426982f70dd1) (w 0x210446c406f89ae 0x228400180bf82da 0x17dc037846b0183 0xa435e86e90046)) (q (w 0x8e26985f909ae 0x19f426981f10ea5 0x134c396877509a6 0xd1c18d83448053) (w 0x39e2e288a880df 0x3de4e984ad0799 0x22120a8c6110469 0xa0b2c0130022))))))) (q (q (q (q (q (q (w 0x139c22e416982d6 0x2e00580f482f3 0x14444e481790865 0x5a400582d102ca) (w 0x5964b9854281eb 0x8ba0bcc25d0a39 0x284087415182a2 0x59c1238150833b)) (q (w 0x68e020800282cf 0x6e20d9c04f0005 0x5940ae41b9888a 0x1d6268807482cb) (w 0x179a066c2a30199 0x50c4c941bf8236 0x1ae09d806a8287 0x3ba066c2a70199))) (q (q (w 0xff402a40ef823e 0x4ee1eb88c680ab 0x236a0b1c04f02c5 0x1f7c2c44095812a) (w 0x1dd4073867c8383 0x39c33941e78cba 0x79c26986550e7a 0x7a624389a483cf)) (q (w 0x134c339420d86a6 0xa437442338cfa 0x160c25e425d89a6 0xa8e1e388c08513) (w 0x18e2153c9130dc5 0x1f22089c6c50226 0x1b1a078c27101e2 0xa158c637011a)))) (q (q (q (w 0x1e1433642d18926 0xbde33a866b0d0a 0x16da18fc0cb12d5 0x6640e7417f82fe) (w 0x1d3219ac0370006 0x258428a435989c2 0x19dc38f87570c2e 0x1cfc38f875505e6)) (q (w 0xd7e11185ee86b7 0x18121b7c2710a55 0xdc6336868103b6 0xff439542f785ee) (w 0xe561b786fa8723 0x2084326827d0de1 0xe461c8871c872f 0x120a00fc271003d))) (q (q (w 0x185a0dcc47d0372 0xbec32c86fb024e 0x1c0c1a986f4824f 0xe661a986ec85f7) (w 0x140a1d2c19b07c1 0x5d427b8059035e 0x130a0d7c2930522 0x10cc46383ad8606)) (q (w 0x2ec12b81e30f36 0xdf43af87b107e2 0x21ec26188c68767 0x12f40f182570176) (w 0xecc1fb84f50982 0x20042ac875f06fa 0x9c0d481428767 0x50a1e1c25704aa))))) (q (q (q (q (w 0x962000c42f0002 0x8d20a1c4f70abe 0x27c12483bd08aa 0x2e410d80b4879b) (w 0xb4601b82d08437 0x17b21f0c1a50005 0x47c3044403823e 0x142c363411f8d7e)) (q (w 0x10fe1ab854a885f 0x15a229c86b00cd 0x145c3ef857f01c6 0xf441dd405786ba) (w 0xa3c15340e386f2 0x4ac317428f852a 0x24e2153c6250c72 0x92404d43d186fa))) (q (q (w 0x47e08f86688137 0x5222ac4e508b1 0x115e16381710366 0x24419806f06cd) (w 0xb1c0af801b08ae 0x1bfc2c0846b08d2 0x3d41f0401b89a6 0xb1c0b882e70086)) (q (w 0x203426986ff0036 0x2154115401b8dee 0x32c1f3415f8222 0xf8607a860086cf) (w 0xa22bc4e702a1 0x6344ba426784ce 0x6362218235046e 0x1c6a22cc7bb0005)))) (q (q (q (w 0xf1c48f876d04b6 0x18ec45089730556 0xac00d815d1386 0x7441f081a511b2) (w 0x57c027816b039a 0xe5c404808e88e7 0x134c1f2447d905e 0xd21f2c02b072e)) (q (w 0xf9404383210682 0x4fc42b828501be 0x12642c0884311e6 0x6c239818b030e) (w 0x63c1f081a511b2 0x13c0b581cd08c6 0x18402d80f2806b 0x13c0e681e112c6))) (q (q (w 0x85411a821302a6 0x23640b58245045e 0x694479885701be 0x914421804f02d6) (w 0x189a02dc3e1006a 0x21e41e386df01ce 0xe5c23e808f0e62 0x744015801b00b6)) (q (w 0x224421815f039a 0x215c11781e3046a 0x69401a824511e6 0x26c027816b07c2) (w 0x1e3c3cb403582d6 0x24428405b8bde 0x21e12e802a80c3 0xb8400a805f0689)))))) (q (q (q (q (q (w 0xd411380a7058a 0xd6027816b039a 0x29c43f408f8006 0xc0e888aa8137) (w 0x37e1488295072e 0x1972073c61111d1 0xcb40fc80e70baa 0x28406c40e782a2)) (q (w 0xa9a079c0e708b2 0x444067813112ae 0x3cc289819c827f 0x79c23088d482bf) (w 0x29c0f187d309de 0x8d411781d10112 0xc0b581e5034a 0x23c289865306a6))) (q (q (w 0x1934079813f02be 0x1994330865901ce 0x113432e40e78c9e 0x1f4c00180af815e) (w 0x22543c38037055e 0xfdc1f982eb0fae 0x19643c284210cae 0x1f7c2b288130cc2)) (q (w 0x193c33289230ada 0x11bc07c825101b2 0xbac41781ac81e7 0x194c02183430342) (w 0x3cc1a483531096 0x3e412886610cb2 0x199449185650fd2 0xdf401540f38c9e)))) (q (q (q (w 0x23ac46684d700ea 0x364079865f10ca 0x39c32586610cb2 0x200407c827104a2) (w 0x193c33289230ace 0x5cc26a865c80eb 0x7440ed80030c06 0x192c330807501e7)) (q (w 0x198203ac64f01ce 0x193c073864b01e6 0x21dc15780ae81e7 0x196405687d70f0e) (w 0x20b42b288130cc2 0x248c2b687df0ad6 0xbac32f864f0cca 0x21e4157899a815f))) (q (q (w 0x19642c487870782 0x21e412d413f8cc2 0x4fc32987d70d6a 0xbac05786031102) (w 0x159440986590cb6 0x1994491856d0fbe 0x14e2057c04b0c9e 0x198a09fc65b0d6a)) (q (w 0x21e447584d1118e 0x194c2c483650782 0x248c2b687df027e 0x24940e5413f8cca) (w 0x2ec03f818f10c2 0x2bc09f80951102 0x199433086590cbe 0x194a03fc04b0c9e))))) (q (q (q (q (w 0xd241a98013068a 0x1fc237886d034a 0x94433086590096 0x1994491856b105a) (w 0x191c07980030c9e 0x1d6073864b00ea 0x4c40938881054d 0x196403a807f819e)) (q (w 0x19241b540758c9e 0x21d44cb40958d66 0x2be164837d0f06 0xb2443a899711bd) (w 0x1e8425b85a881e7 0x49e27284550f9a 0xc4c24384a70ca5 0x117417384610cbe))) (q (q (w 0x36c09387a30bea 0x19943308659019e 0x3cc057882f0592 0x189405d8998827f) (w 0x26541e083d7024e 0x20bc0798369027e 0x197416480af0cae 0x134426a802b0cc6)) (q (w 0x192c327865909ae 0x212c2f08652815f 0x3ce330834906a6 0x39c03a80af0c99) (w 0x23ac1be88cc80eb 0x1084104865281cf 0x37c2b687df06ca 0x91c31288030262)))) (q (q (q (w 0x198432c8249048a 0x49e03a82390c9e 0x200c0c0804b0f5d 0x2ba09fc0750cb6) (w 0x9140574127824e 0x180a0c0c07502bf 0x58c48d865301de 0x192c127808d030e)) (q (w 0x1d411c864f0cc2 0x14d406f40ef8c4a 0x91c04788030ca6 0x8e432786610cb2) (w 0x5f4329416380ea 0x15b43ef83650842 0x93440180df02fb 0x198432c816301de))) (q (q (w 0x60403a82390c9e 0xc0938647019e 0x19640be829081df 0xe5c03a82390cc2) (w 0x196403f80ef0c9e 0x1fc32740ef8c9e 0x28c29c41278cb2 0xfc448810d0c96)) (q (w 0x198c3d8802a807f 0x58e32581eb09ae 0x5c400985f510e5 0xfc0828163046e) (w 0x15942ab825703c6 0x18941cb864d129a 0x8e43278881124e 0xfcc05d807509d2))))))))) (q (q (q (q (q (q (q (q (w 0x3bc1fb865911d6 0x1e341688100807f 0x91c0ae80df0aca 0x8e4327865b048a) (w 0x191c09380bb00ea 0x23ac1f9803f01b2 0x2bc07783f70cb2 0x23ac1f9803f01b2)) (q (w 0xfe07783f70cb2 0x63c24084850b65 0x2ec1cb864d04b2 0x3bc1fb88eb07e6) (w 0x197c2b285571096 0xa542b5882d0b2a 0x49c03a823903b6 0xfc30186650c9e))) (q (q (w 0x194a06cc6610cb2 0x240c0578105811e 0x1e3406c89270c8e 0x180c0ed82950aca) (w 0xfcc05d8127007e 0x196407783f711d6 0x1d411c864f0cc2 0x237c1f080ae807f)) (q (w 0x1d427480db07da 0xdc47f40d9807e 0x4040e880031006 0x15bc29b829501be) (w 0x3be03a82390c9e 0x20fc2b280370af9 0x63c4c0416381be 0xa1c04a82650cbe)))) (q (q (q (w 0x193c332866102c6 0x173401f82eb0472 0x1d406c884501de 0x2ba04ac0030c8e) (w 0x2be06b810f0c22 0x1f5c02385950c05 0xbac01b88950ca6 0x195c06b81b7015e)) (q (w 0x204c3f4882d115a 0x198432c85650ad6 0xfc175864f0cca 0x37c09f8002808f) (w 0x1d411c864f008e 0x11e03a815f012a 0x225204ac83f0005 0x15943298813066a))) (q (q (w 0x8a440180df011e 0x193c3308659048e 0x6dc01f82eb0472 0x49c02380bb108a) (w 0x39c21040af80ea 0xac0fe80d981e6 0x19642b687df09ae 0x11c05d8845036e)) (q (w 0x2bc3258075024e 0x200c48d8602815f 0x37c0e881db0006 0x2ec42280af052a) (w 0x193c3308127008e 0x198a023c0750472 0x7ac1f583ed12fa 0x1d426f80bb01ba))))) (q (q (q (q (w 0x19343278397007e 0x36401540af808e 0x15b43ef865909ae 0x193c02383970522) (w 0x198c05780750472 0xa442b2855709a2 0x8e43278047072e 0x196403f864b00ea)) (q (w 0x29c2a6407f8c9e 0x162415788790bea 0xbac27486610f0e 0x15944098131007e) (w 0x18944a6856d0fbe 0x8e432c807f0492 0x193c023839700ea 0x21f201fc07f020a))) (q (q (w 0x211c2f7404782a6 0x5ac42f810e80eb 0xe3c0f7407f8096 0x121c43284f30956) (w 0x200412b80710da6 0x9c42b285670aae 0x36635d8922815f 0x159406c40af815e)) (q (w 0x2be05780ff0f1a 0x2bc15d839301fd 0x122400140af84e2 0x37613882ba81b3) (w 0x1e5c112822300e9 0x250a03ac27101ba 0x49433e86a907ae 0x135c01584d5022e)))) (q (q (q (w 0xecc2d640df843e 0x5ea077c3b501cf 0x3bc20e40f384e2 0x1dd43d883f7081e) (w 0x1d7c1e084c30606 0x75c26a872306a6 0x9441be86870866 0x135c01584d1008a)) (q (w 0x135c01588c7043e 0x13543a984d1008a 0x37c073888881df 0x1ec44c7865d076a) (w 0xf4c26182ff0eea 0x94407788c70782 0x135c015837d0ebe 0x13543a984d1008a))) (q (q (w 0x15bc07986fe81bf 0x4e430d40e78b6a 0x24844f781330132 0x135c01587530dfe) (w 0xf0a04cc4d5043e 0x16443281d90442 0x75c13887850522 0xb741fe84d50eba)) (q (w 0x200437f821f01be 0x16d42d6856f0a1e 0xd4c1fe809906ca 0xb740eb87750ea6) (w 0x87c06f84d50e46 0x13544f787528133 0x87c26b802b07ae 0x159c1af879681df)))))) (q (q (q (q (q (w 0x248406580b701ba 0xb7426880450cfa 0x1bfc138821f01be 0x17a2079c4d50eea) (w 0x13543a980f30146 0x26626b802b0132 0x3bc20f80e70d51 0xff404c83c107ae)) (q (w 0xb7426b802b0ea6 0x13543ba821f01be 0x26413180028133 0x13b206fc4d70056) (w 0x265404c40e78512 0x37e26b802b01be 0x21da077c04b0349 0x28403f40f38f6e))) (q (q (w 0xbac1fb8814820b 0xfba087c3f507e2 0x1e3417585ab0a3e 0x43c05d81010bca) (w 0x3c00485ce821f 0x3c00481a4822f 0x20c125821c824b 0x49e10887fe8107)) (q (w 0x216209cc2cf09f1 0xd5c22e833908c2 0x774175860d001a 0x1bf40c389750602) (w 0x71c0e885cf006e 0x1c0c0b684630dea 0x4fe0b68151033e 0x67c09f839b0ffd)))) (q (q (q (w 0x2434173880c827f 0x57e0b687ff0022 0x15e446981bd1021 0x10c40fa89190316) (w 0x57c0b686fd11aa 0x5b405389a882bf 0x57c406815f027e 0x139c24b413f8d46)) (q (w 0x4fc21b85a70386 0x464208415f8d46 0x5b40af81a48233 0x1e920afc6a3027e) (w 0x6644ba818d08b6 0x169c0b686fd02be 0x57e351813f086e 0x1a8c0af890d1019))) (q (q (w 0x3ce07980e882bf 0x57c09f84370415 0x13c351415f8d46 0x255441b892c82c7) (w 0x109c40e84610e0e 0x71c0c78919001a 0x4fc38086a302da 0x1f2c4d8417b8e06)) (q (w 0x23f437c87830dee 0x174c15785371026 0x13ac43b80f30bba 0x1c0c1ab866d08c2) (w 0x21b438340f38c1a 0xabc07488130ba6 0x1c040e880f3103a 0x1a8c0af804b027e))))) (q (q (q (q (w 0x58c37a870306ae 0x1c0c1ab817b0c1a 0x144c30681630dea 0x61c479881c81d3) (w 0x207c0da81e10316 0x1a8c0b680e9039a 0x3ce01c86f481d3 0x2214050866d0036)) (q (w 0x57c09f8037034a 0x1a8c0b680e90c1a 0x19b416180f28037 0x5fc0c580a5103a) (w 0x3ce0b68037039a 0x3cc46981f51219 0x207c0e681b50036 0x5b430680e9006e))) (q (q (w 0x267a00dc15f0d46 0x77c46981f5048a 0x6c0af86a303ba 0x6e351801b02e6) (w 0x1042074c1170005 0x112079c039089e 0xfec402411785ce 0x27cc314415f87f2)) (q (w 0x224431584d70c6a 0x4b431c81110d1e 0x103426182bc825b 0x2dc0224163881e) (w 0x182401c86c2816f 0x5f625f804482f7 0x5fe065827104ad 0x1120c0c28112e5)))) (q (q (q (w 0x7d4022418b86fa 0x6760fb8044831b 0x1120d0c4c90089 0x12f402241ad8972) (w 0x6de2188044836b 0x1120dec4a5086d 0x12d402241c3896e 0x79625283808397)) (q (w 0x1120f3c3790089 0x12941c141eb86f6 0x7d60fc804483df 0x1120fbc4c70089) (w 0x129421a41f9873a 0x8262ff804483fb 0x112105c5d10089 0x1e0c022421187ba))) (q (q (w 0x8564be80448427 0x26a210ec7ad0089 0x14340224225894a 0x8a62718044844f) (w 0x112125c8c70089 0x22dc022424d92fe 0x96e3e08044849f 0x11207dc0fb0089)) (q (w 0x2234022425d9396 0xa263038044850b 0x1522153c5f70089 0x12943e142bb894a) (w 0xb86252893285a3 0x112033c0670089 0x1ec402242e7871a 0xc861c380448603))))))) (q (q (q (q (q (q (w 0x11215ec2bd0089 0x129410b432d910e 0xb2e25282ca842f 0x187219ac8d50089) (w 0x3d40224341894a 0x5960b2804481eb 0x1121a1c4a506d9 0x2c022413b8276)) (q (w 0xd1640380448017 0x1121abc8cf0089 0x3c4022436b88a6 0xdb6252850081e3) (w 0x112073c0e70089 0xf4402240e381c6 0x1160b1804486f3 0xb720b1c4d30055))) (q (q (w 0x28c03f437b9162 0x166c113816480ff 0x17400a82c90866 0x7e4156405d83c2) (w 0xc34066832f0b36 0x50401981951322 0x77c0c2818906c6 0x97c24a805d02aa)) (q (w 0x73c0e685cf0332 0x123420980a3021a 0x241406b807f0096 0x13541bd875280bb) (w 0xf041b480170222 0x5bc00985f510ea 0x2ec246882f00ba 0x28c086890501ae)))) (q (q (q (w 0x20f2025c04b00fe 0xf04276405d8316 0x50628788e280ff 0x4b20b2c4cd0dd1) (w 0x234c4e1812d8262 0x6661a988c08313 0x10520fcc4cf0055 0x220417e411d823a)) (q (w 0x5c08f425f8d7e 0x78c0da411f84be 0x18ac08e86c884bf 0x204c079411d823e) (w 0x6dc4eb40f38f1a 0xb6e16d82e4823f 0x62c43d86cd0985 0x1ea444442e58496))) (q (q (w 0x192c05d86690dae 0x47449d83f110a6 0xf040c583bf0112 0xbf610e82130d92) (w 0x1c0bd813d00c9 0x22401b83bf10fe 0x19a408e80ff0202 0x107c2d580d70f1a)) (q (w 0xcac125813b0782 0x2ec06a84170646 0x8740c5811d05ca 0x3fa003c20b07ee) (w 0x1c36440658112 0x1b2435088c0800f 0x92c16283c10d86 0xc0417e82eb055e))))) (q (q (q (q (w 0x10ca003c11d000e 0x1b341df82c9075a 0x92c18080070316 0xc0436683ac827b) (w 0x1624369420b8496 0x82c21988330d86 0x1b242d588c30692 0x28c33480ff0f1a)) (q (w 0x92c1e0813d0112 0x2ec003811d06f2 0x97a09ec18b07e2 0x9dc4b482570982) (w 0x82e36b811d0d7a 0x5ec34f84290865 0x47415781ff0592 0x25ec4bc86690d86))) (q (q (w 0x82c06b866910ea 0xeac325836b0176 0xfdc003818b131e 0x16242da850f06a6) (w 0x1b0c366813d0d92 0x1b4c1e9811d0782 0x1e241bc80b2800f 0x92c003813d0d9a)) (q (w 0x2ce11c85ee800f 0x7e434f82630b35 0x82e0c2815c827b 0x97e1cb88710e0d) (w 0x2712131c04b0005 0x56c0aa8159099a 0x110426886cd0b4e 0x7ec1a242778886)))) (q (q (q (w 0x29c1b641fb82b6 0x624169861885cb 0x55446981330c26 0x4ce3a8815902b6) (w 0xd4399824d0f25 0x7ec2d389c509a6 0x11040ad800304ee 0xaac0ac844702aa)) (q (w 0x1fa01ac4450886 0x1f7c2f7841f0472 0x21942fe85fb0ade 0x9343a183fd0266) (w 0x11044e284d30e66 0x1d943a88443088e 0x554469876d04e2 0x1d84373815902b6))) (q (q (w 0x7ea01ac277006a 0x110413b80350b4e 0x1d7a01ac0030886 0x135c26a87330912) (w 0xc13b824f0d9a 0xd601a84470882 0x132a03fc4b30841 0xab2099c7970196)) (q (w 0x1bc0de82d903d6 0x2422f885700c2 0xe5c36c4155806a 0x23c247415984be) (w 0x56e008800f02aa 0x3c0c4c117091d 0x241a382a90616 0x56c0f7837f0022)))))) (q (q (q (q (q (w 0xbac03f415b811e 0x4403083470692 0xd842e440618012 0xd40ad81e7076e) (w 0x7ee04e815a80ff 0xb7418783fd00c1 0x1fc0908369025e 0x56c1db800f022e)) (q (w 0x166a030c08f03f6 0x186030807f811e 0x1843ee847b0a11 0xedc0048347001e) (w 0x2442b406182b6 0x1860ad83b700c2 0x23c00787dd0b35 0x56c030818b037a))) (q (q (w 0x7ee00483128243 0x93e3a681330de1 0x7ea12fc0990715 0x56c0308121076e) (w 0x1b640f4870680c3 0x193c37d87010e06 0x108c2cc83b08243 0x7a626886c882b7)) (q (w 0x1820fdc4d70055 0x222c05642778146 0x55435640ad90da 0x134007808f091e) (w 0x55613b801100c2 0x55418281ef0311 0x23c13b800f0022 0xac26b801682ab)))) (q (q (q (w 0x7be44180028313 0x23c03083b70311 0x186030815503de 0x19a056c35d0159) (w 0x130c46f415583ca 0x103c0aa41e5806a 0xd415641558552 0x9de01a83d483df)) (q (w 0x572154c0350f69 0xd4261415d806a 0xab601a898e8557 0x1aba169c03510d1) (w 0xd44ba42d9806a 0xc1601a898c85fb 0xc82144c0350511 0xd415e430b806a))) (q (q (w 0xc4601a8310857b 0xae2189c0350af1 0xd402242b9806a 0xd601a820a808b) (w 0x55c122830502a1 0x239403087e08417 0xd9a190c2ab060b 0x1a92195c29b0532)) (q (w 0xa64100404b8096 0xb1415442018536 0x13c16942c5809e 0xb0c0db8454809f) (w 0x22743848713060a 0x16842c685d70f0e 0xa6414b87190402 0x1c2c2688715053a))))) (q (q (q (q (w 0xd1626a871109ae 0xd1e0db811f0439 0xc1402487990555 0x1e1c2ca87090c1e) (w 0x172c418858f0ba6 0x1bcc1a38713113a 0xa5c1a2870d0e32 0x1c5410f829d0532)) (q (w 0x1c4426b870b09a2 0xd1638786a509aa 0xd14360808f0e11 0xa7444e8718868f) (w 0x1c3c3c3858b0b8e 0xd5a1b0c2970532 0x25bc0f7835783d6 0xa9c0dc830302e2))) (q (q (w 0xd8438981b708da 0x1c2c2698711068e 0x6e638a83450d82 0xf0431881310331) (w 0xa6414b824b0276 0x1c540dc870f0de6 0x4c404d87088263 0xd1436081b90316)) (q (w 0xd4c09682a28137 0x1bcc14c82970e1e 0x1b02096c6310e2a 0x1c3a098c34501ea) (w 0xcac2d0858d0f0e 0x26c3868299052e 0x1c541a381310db6 0x4d404b81068333)))) (q (q (q (w 0x19443e7870b025a 0x20641f3829f0176 0xa5c38787870b16 0x4c436d829b0532) (w 0x1c541a3809b0e1a 0xd1436081990cde 0x1c3c1008718812f 0xdc19e858b1032)) (q (w 0x26c3868347012e 0x1e8a04bc299052e 0x183c1aa88c10782 0x1f3c0848111026e) (w 0x1b040528299052e 0xd0c1de409b868a 0x34411288750026 0x1b04052809701a6))) (q (q (w 0x26e04d8013868a 0x1f3c04d804d0e11 0x4e1a286c10026 0x25c00984cf0e15) (w 0x133c04b40138e1e 0x1e1c4a480508137 0x12c36d826f0e2a 0x1c2c14c82970e12)) (q (w 0x4ac26687110136 0x1b0437980130ca2 0x23c04b870f068a 0x1c42009c3450d82) (w 0x128a025c097099a 0x171c2e9847712ba 0x1e1c1a9858b1026 0x1c2c16187150e12)))))))) (q (q (q (q (q (q (w 0xa7414c8297099e 0x11841ec816d0e1e 0x25c23781bd0b4e 0x12c35283450d82) (w 0x1fb40538004814b 0x160b687dd060a 0x1438487870e29 0xa5c2c884cf0e16)) (q (w 0x1b0438780970532 0x1602586a5068a 0x1ecc11c80eb0449 0x4c3378123012e) (w 0x1a940b6870f0de6 0x1c4c1a286c10096 0x16002856f014a 0x1404d80a70e15))) (q (q (w 0x572002c3450d82 0xa009c20b02ce 0x324080404b82de 0x1416740978076) (w 0xd4140830a8137 0x6041854035830a 0x3260ee81c4814b 0x572068c0d70b85)) (q (w 0x67c045883f0486 0x35e17180fe8117 0x362075c7ab05ed 0x16441d34107836e) (w 0x4ae00285f08213 0x3fa096c6ad10dd 0xd438180bb0236 0x198422e80030926)))) (q (q (q (w 0xb2408c85510c3e 0x1a0432082e70da6 0x251446f40358e4e 0x11743ab84e507fa) (w 0xd429788190592 0x4b439382f30efe 0x2404e80a3001e 0x1ddc16487490112)) (q (w 0xf5c2f14009820e 0x1dfc1e083fd09fe 0x1ddc3ab874905e6 0xefc1b4895b020e) (w 0xb6201ac2c90012 0x2401a87270366 0xa440ba83068013 0xd62b7850f0526))) (q (q (w 0x4661fe87e30bdd 0x46e37681f306dd 0x141a096c31d0005 0x142bb4131800a) (w 0x606002880482cf 0xa820c2c0050af5 0x1427d4199800a 0x6e60028546833f)) (q (w 0x74a0e2c0050815 0x1402941d3800a 0x86002802080a7 0x720f9c0050835) (w 0x14063401d800a 0x2060028080818f 0x16e2100c00509f1 0x1401e420b800a))))) (q (q (q (q (w 0x57e002815e807b 0x792002c0050271 0x107a09cc18b10f6 0x148c2d580b101ca) (w 0x14ac28d85310f1a 0x2c6091823f011a 0x3960fa80a7046d 0x1984058813b0c81)) (q (w 0x1c0c09c80bb01aa 0x1b4c12583c10eae 0x2c60c5887501ca 0xde405880d10d01) (w 0x34616280028163 0x5dc058800903ad 0x2c610f825e8013 0xaa072c0f90225))) (q (q (w 0x4a402b40298052 0x396072851880af 0x1af436b802d0c11 0x44e36986d10d7e) (w 0x1b4c364857f0c11 0x166c10e848e8253 0x4ee0c583f08273 0x1c1a0f2c4cd0ee9)) (q (w 0x48e342875b0246 0x48c1b4808d049d 0x3bc1df86450d0a 0x256c164816f07ae) (w 0x1e8a077c6d7061e 0x5ac11a81a509d2 0x62c1ac80ee8247 0x48c18782c9077e)))) (q (q (q (w 0x3be092804f0e56 0x3412388d902b9 0x5ac2a6818d046a 0x41c18780a7121a) (w 0x6a417740ef81de 0x9c12b412382ea 0xd4c087402784aa 0x5d624384a6824b)) (q (w 0x6a61fe87e50f8d 0x2a20fac09d0935 0xa542c4820705ae 0x81e2b285ab0526) (w 0x9fa093c1270f65 0x80400285610296 0x6020a5c3fd07f6 0xce415a82ed0a82))) (q (q (w 0x10842d588130676 0xa5414881d50296 0x25c3e381030156 0xf2c1e4856f0a6e) (w 0xad20a5c353087a 0xcec13c81810a82 0xf240a585910b6a 0x12820a5c3530796)) (q (w 0x16442ee83370102 0x2ac3cb827e8103 0x14dc14982950482 0x3fa040c0810ade) (w 0x119c06284a30a5a 0x5240a6809b0262 0x15842df82b50102 0x57c10081990a82)))))) (q (q (q (q (w 0xf241fe83ff07f6 0x52c01d83530796 0x10843f585208103 0x1f403d85308293) (w 0x25c04d80fe80f7 0x1be406586d880fb 0x5360ee87ca8137 0x86e04e80190435)) (q (w 0xa0a6c14d0005 0xc9c0314225838e 0x2294001406380d2 0x2744088810c80d3) (w 0x24843a940a38146 0x90605187ca821b 0x28c12080190455 0x73c0c383128033))) (q (q (w 0x73e00181cd839a 0x572120c91b0005 0x86c05c8187029a 0x1e8c06681ef00c6) (w 0x6404e80b5010a 0x4443e580cf0456 0x28c11583d70146 0x18e0ef80028033)) (q (w 0x85a042c0610771 0x27604f8249079a 0x2092051c1371201 0xa05ac197058e) (w 0x11c400140b98616 0x4de1368292819b 0xc2a045c08b0005 0xa052c0a50506)))) (q (q (q (w 0x47c001414d82c2 0x3e40f88022823f 0x65e4218002830f 0x1eca0efc79f0e7d) (w 0x92424b4217839a 0x1b4410686d28437 0x83636186bd0c96 0x1e3429b85ab0211)) (q (w 0xd5420880390213 0x205a127c4d70c12 0xd5412ac3a9075e 0x97e049860902f6) (w 0x1b0c0bd8255049d 0x49c10b426f89ae 0x85e01b812782da 0x12a437542798112))) (q (q (w 0x22418e427f8dc6 0x16c0d3817e8507 0xa0c3cb852f0ab2 0xaa0d3c0cb04e2) (w 0x24e0498283820e 0x1d6c149c1a70005 0xa66149877a852f 0x229a14dc2930e55)) (q (w 0x49a13cc8c304f2 0x81c2514127814e 0x82c29f420786a6 0x9b4135820711ce) (w 0xfec416856500a2 0x25ec46185330f1a 0x32c10f84490f2e 0x26b86a6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312457168329756901889176383086632),(1,174),(2,2028481147634191950832189986496522),(3,986406528108871734),(4,118210050277488),(5,102816619290738),(9,12550856876),(11,12215115830),(12,1761313),(13,15503646784),(14,309515236545769524621889232925),(15,37782916774043986778521632),(16,261232970529128458),(17,5829734127279257632800),(18,827043686533867342118183862342),(19,1414163272303001611),(20,8486484176283508367392),(21,1753174),(22,309519165923712737481087778833),(23,309519165923712737481155018784),(26,71946777714161043026866710741162213408),(30,2877845207782699163658),(31,1277980),(34,8523391177982414659698),(35,12148154512),(37,1892519),(39,118211392954518),(40,11806956639297712128032),(41,1842004685469507611),(42,571966081251154743316013768764),(43,1062186709440144928164131512334),(44,114859759342597481028821024),(45,309512515282083774287235506198),(46,8634062633025789968498),(48,14161666199),(49,11879653521),(50,1288112508703596570),(51,995415378846400626),(52,10738720921),(53,65289668897444495090720913),(54,309514329630138465305336471574),(55,113813212414094),(58,309512515282083773737479692314),(59,279794095989244148338743451662),(61,710602367484690443780088840211),(62,8296213657101981575848109505986585),(63,15436734579),(64,84565956917524008680713790025952676982629288382816281),(65,9002857884217955819673),(66,972895730905170071),(67,8486484176285388226592),(69,129205166882958),(71,1695927),(72,963870386419859479),(73,8671010108833265868823),(74,102815948292238),(75,10551947481160811274251),(76,15435522103),(77,981886977643372571),(78,8523368657783107035251),(81,118208171581585),(82,68613440133636077340803186),(84,31738066224965565326655522),(86,309519165923789312967666040849),(87,3691708065215589379378009461702673),(88,15436562487),(89,11806749441829015871520),(90,8634116677870652891278),(91,1032479775902164654429017956383),(92,846779545558401138),(95,8523413677836462317741),(96,69823804848836299642437690),(99,1751932692922097691),(100,788225053955506321),(102,15503769769),(103,10604478497),(104,119311441756367),(107,18136064199188913963876374),(108,15503999191),(110,86745039536134485736423450),(111,10670792759),(112,12550774955),(113,968391028141899890),(114,65893172486485231494725663),(115,73753035258635561605455986),(116,15772115095),(117,65893320069440622446247966),(118,19647110820264355939172366),(119,968376186211106930),(120,309519467786282299260091490318),(121,1022603762376443580140264611857),(122,12550856818),(123,517286689366230118061172669833153459150879),(125,115461271756914),(130,102816619552927),(131,129208120172658),(132,86744006617557096286388238),(133,1053929182612791326),(134,126454441230369),(135,542281209391555010140188172302),(137,70729023455985529061294112),(138,10201727009),(139,1058472919313989746),(140,309514329630138468605683499040),(141,539798076791228337436114542617),(142,12214255649),(143,129208119943282),(144,8633913981794037268512),(145,282280554205729115229970063378),(146,542281209981927381692559122446),(147,1040449723704926350),(148,12987327562194717425696),(149,2028456387322359838346022978994186),(150,571983612040409045366091284506),(151,15436529760),(152,224852409729034),(153,27506087995559712257204246),(155,11806208973588706730016),(156,1035952173807517878),(157,990912328974418034),(158,119309226369078),(159,129208119910464),(160,1950152650922614810),(161,37782916774041237999403034),(162,1950076232918024206),(163,1445724207648178236),(164,156546506101200544669018389208894210834458),(165,10322992787783692425337673197114261823945334530062),(166,12282306727),(167,14905419600110310195234),(168,102816686727334),(170,8154429270511809306781),(172,12483526717),(173,240186967199498103152342990870),(174,12081004712),(175,14315123814493904920648),(177,1753191),(178,126456320385082),(179,1787984033285242952),(180,1499303),(185,127005405601937),(186,309519165923820841466545692704),(187,12550856816),(188,851283145722814619),(189,7600878292668978028559),(190,124258908258418),(191,94905288935630121780789279),(192,1747451636638908488),(193,309519165923766794971609792538),(194,1837523629186318408),(195,4612122917624860639263),(196,14362787999),(197,120410953375858),(198,100617462112370),(202,127558852731055),(203,12349530271),(204,1769969634775760968),(206,102816485367922),(207,213857293451274),(208,16443154546),(209,1187983),(210,1053944579131490446),(211,4685689757393031021134186086137887),(212,309514329630138465305336471566),(214,134155586912370),(215,64475265903537215234865257122017591328),(216,13578424996245335941165),(217,1695887),(218,134154512908402),(219,129208120270962),(220,4317051569790144544820),(222,15705333875),(223,2398324453952106733582),(224,15827815375332908326944),(225,124808731189362),(226,247617025508246573941046968348),(228,96768433111182),(229,134705409843314),(230,833264898855452814),(231,101716906524814),(233,1824007879146070043),(235,15436529776),(239,981886979790856219),(242,15436054643),(243,118211795902578),(244,12214755424),(245,120410819158130),(247,14228750536),(248,37782510941182860168790047),(249,14942425704640249831496),(250,15503909017),(251,16443416690),(252,1753203),(253,1753143),(254,15436898419),(255,34155733468823776454246414),(256,15052993577442018426905),(259,560846487465677548217813907633216331989024),(260,115461003321458),(261,15052993577442018517068),(262,4746593934772442385430269997269024),(263,1058459725644292241),(264,124259244089458),(265,986407080079966322),(266,777500097263769101223275757627),(267,1040432130981806095),(268,19647258430245742634549270),(269,1040432131049119897),(270,8338914727845095194738),(274,11812552870),(275,124257364779122),(276,8338896710697739272306),(277,10604445729),(278,129205167079578),(281,126458199785502),(288,11812544657),(289,102816485294234),(293,120411020517490),(294,1099002568590942322),(295,450653699208444753613661921302),(297,981897974974726225),(298,29319661219454985995214862),(301,846779546565165170),(302,8670956121171934175346),(303,4178627032051452552086747426840599),(305,14429937823),(307,13892976806),(309,172871438846673822707324516805284261199070282345865238),(311,510086307623468329112218894367),(313,14429905074),(314,856725237389422652494229135419),(315,119311441690777),(316,4685689757391997989963503994396698),(319,856725236208682401443369926682),(321,129208119345238),(322,986407080079573106),(324,986406526230118514),(325,7362824205291480153206371719323709),(326,109412398870107956041179215),(327,96720928442581621129281584),(329,571983611118188938019704406047),(331,571983610048277781744550412319),(332,4746655830864908091866875542372383),(333,4685746705051435350712282389938207),(339,124257096343666),(340,977397681265098894),(341,14564384972),(342,121510733349021),(344,8043600154838469697559),(345,15704367200),(348,8523382166934332252302),(349,15436791923),(350,69823546729544850863652978),(351,874040981626041832441477595162),(357,6936818044912748806259),(360,126457662562382),(361,118211392749710),(362,12281389105),(365,127008157278374),(366,126458468417626),(367,127007083249801),(368,15435980864),(370,968376186748395635),(376,240188176272918688670088126495),(378,126457663111246),(380,7343049349592778218679346689310730),(381,113256207884352),(382,842273747646120104),(384,990912328974811250),(386,127008090284239),(388,8634067138824709456076),(391,15436529788),(392,8080516178031825715357),(393,98967926169768),(394,1661872248266997774),(395,1040455771018879081),(396,3732416480631746550397719739105311),(398,4685689757393953241241532473016346),(399,104576031409769848825667615),(400,127008023109836),(402,34156139369260888915304480),(406,842273747041992818),(410,1058473471284396146),(415,282280555164973319511150526504),(416,15435980896),(423,128658296979562),(427,124259512524914),(429,579421832443497172223551340570),(431,96718677547955176427749399),(433,14027440272),(434,12987016787981905813536),(440,86871082672158),(442,12470512451469814947858),(444,120410952818802),(450,11812520078),(452,1040450275608232111),(453,126456320933946),(456,981897974974750798),(458,37782473903561930608689177),(460,837722862441324602),(463,13356496664934795034666),(464,968389380955103382),(466,1058458625931337901),(492,1040455772025577647),(513,34155069282443883503108113),(522,12214255646),(524,34155991763780352463994912),(530,114856586921469712085499963),(533,127008761307311),(534,194621209362531),(535,8043618185727237677083),(537,15705358563),(540,8523382168583667310797),(541,31738066224962816010682402),(543,13577312604387052888081),(551,100953275899579284265820174),(555,128105655492774),(556,12349530262),(562,13825605713),(566,127008761110697),(572,10551929453568162258970),(580,127008761372847),(581,109416420462973059682918430),(583,15436791990),(584,1058442131310518414),(586,15906717868),(587,1040432681274704047),(588,824254950418817166),(589,127008022667414),(590,106692315775975040398090319),(600,8043428996612623147089),(605,119857371389982),(620,1751962934055714870),(621,1441237650182111264),(632,15772115115),(638,1441962),(641,14315123789751604543522),(644,11409866894),(647,3547451),(648,129205166981262),(660,1053955570891857998),(661,2398346975798534291481),(667,3547423),(670,1765473732937826358),(671,1837531326975754294),(674,14362787964),(678,968382783818088598),(681,12987070831177367224352),(682,128657223237738),(683,3383611),(684,3416379),(686,1059731987518848873676346228762),(689,264946977058590268120166260767),(695,3547457),(696,3219811),(697,127005942538393),(698,3219787),(707,37783211994004011390222362),(708,12987016787981637378080),(713,127007485976746),(717,15436529779),(718,2842945),(719,1288108110657085466),(721,3514715),(723,1044962122311065775),(728,8375664079363223412878),(729,34156139261156903793066016),(734,37782289539703984942719001),(748,128658296430698),(749,129204831371294),(754,24181431311140196295327758),(757,11141234737),(759,11806479192865622130720),(776,102816619585687),(851,61057653792546199937327158),(856,532377691032703401500782886926),(922,15436791932),(953,14020579451587936239676),(962,309514329630138468605683433504),(966,3383583),(971,10551947470165694996502),(977,14497276047),(979,12986944725439260139551),(990,15435980912),(995,10551947470165694996494),(996,86441775180659589822799886),(998,127558852591791),(1004,3121505),(1007,3514721),(1011,3121473),(1012,3383643),(1017,113808983597131),(1018,1040449725382910154),(1020,14362787904),(1021,117659959279646),(1023,1040432131183337622),(1024,3416445),(1031,12214599767),(1033,3383631),(1036,3416411),(1038,1044962120432017583),(1039,1040432130981970062),(1045,117658348314654),(1046,3481969),(1047,14631010397),(1048,3383659),(1049,127007553347726),(1052,927841585306673206),(1056,15503999119),(1069,96218408665131),(1072,96218677321870),(1073,15436791920),(1074,14020088508102268911676),(1075,972895730905194646),(1078,13577366650333239574576),(1082,14430126247),(1085,120410617782426),(1095,119861130215514),(1096,100616052662417),(1097,27808651491856696322809878),(1099,15680295474736128606282),(1102,13356005721448725102666),(1105,32342381650910976496230442),(1107,29319698112917294823981070),(1110,12765709902292852490266),(1114,111234162421339913628229664),(1116,15503999081),(1118,1058472916629209118),(1121,29319698112917294823981078),(1134,1562802403186180128),(1135,14497276114),(1139,123616834470152191827386402),(1144,11585118260681968443421),(1147,118207567044691),(1158,118209782366383),(1169,11806479192865622065184),(1173,11409670193),(1174,13577366650333239771216),(1175,128105386918038),(1176,12765628834750780792858),(1192,1558361475721682970),(1193,309519165923789313519502458912),(1197,127008090284182),(1209,124806650757288),(1213,29319845686869884500394006),(1217,13577366650333038239821),(1221,6862837375893064073265),(1230,1414215499172503602),(1231,1040432681274720431),(1232,127558852591799),(1233,460568704576237018929451892768),(1235,126456052301854),(1237,1040418382992457758),(1241,981897975645864011),(1242,264946977058585753522872246294),(1249,98967590600800),(1256,1302671),(1257,12765561280206010277919),(1259,129207784399023),(1260,15348200029416728420384),(1265,282280554095039643588122443799),(1268,859185698018648258062359674903),(1277,15503646887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457767 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xbcc2f282170005 0x70c35842178196 0xc02480b484db 0xd2c2038420816b) (w 0x15c2b68294853b 0x15e01c81db01da 0x159409b85d3040d 0x4de06e80fe81db)) (q (w 0x140a024c0490571 0x81e06580c70e82 0x5fa14fc2e50005 0x155c3f4880101ee) (w 0x3de13885650ace 0x7320a3c1470521 0x5ac4868235031a 0xa4600181cd814e))) (q (q (w 0x165a027c04f0005 0x24aa098c3750262 0xde40e642a1831e 0xad601b82908547) (w 0x80c0ea81d90001 0x15642b2817f1246 0x1e5c06b852f0f1a 0x6065827100b6)) (q (w 0x17bc49180710245 0x15642b2817f04b2 0x32c138852f0f1a 0x48e053828880e3) (w 0x154a12cc3790521 0x20642d583e311ee 0xa261fe852f0f1a 0xa4613b886703dd)))) (q (q (q (w 0x8d40c6816102b9 0x1fcc44941618462 0x100a118c3fd00da 0x185c3ad875704e2) (w 0x8d6371871f03be 0x239c1b981ed00f5 0x614002819f00fa 0x52404083fb02be)) (q (w 0xf2c0a583c90076 0x1ee0cd815c800b 0xd4c3bf82930dd9 0x9c407b805080fb) (w 0x20636e872b0722 0x1cfa03ec25300fa 0x18b207bc6e3052e 0x744473821b0402))) (q (q (w 0x1a2c37284a31306 0x52e0ec82948293 0x52416b80a90876 0x14413d868b0892) (w 0x71c122807a8153 0x24b40e886eb092e 0x5b4230846b0946 0x49c01b81fe80f7)) (q (w 0x2a403d881d055e 0x20b440080590006 0x16d42d785ad0ade 0x1bc437683fd0842) (w 0xa4c3bf40a98dc2 0x19120a4c749024f 0x9e41e08005013a 0x11240d3876b0d3a))))) (q (q (q (q (w 0x1600180cb0746 0x80402980650639 0x1d04348809d0c6e 0x1e9c14e80030782) (w 0x15942b6878d0fbe 0x143a6827100a2 0x1c72002c0a90292 0x140fc40658102)) (q (w 0x1607b807d00ca 0x1af2032c4d11071 0x134436b407d89a2 0xeec3f489508103) (w 0x1084044813d0b56 0xff403684d10056 0x81a04ec0cb03e2 0x134436340a98476))) (q (q (w 0x19403e8081013a 0x1b72002c00503d2 0xd4c14d40658732 0x1f61298065024e) (w 0x6dc20c83170005 0xa3402c86eb11ce 0x10b42b788311002 0x15c42da85ab0b5a)) (q (w 0x8c29e853f0842 0x1bc436e86ed07fa 0x112407c86e50d16 0xf2c0af4081843e) (w 0x230c4bd86450ed6 0x32c044809f00da 0x41c10b8298813b 0x87c22484d9013a)))) (q (q (q (w 0x9e4001409d8746 0x274135802b0752 0xa4c395876b0d3a 0x20604081270196) (w 0xb3416b892d0049 0x3fa012c5750332 0xf141d48181018e 0xa7420280250a7a)) (q (w 0x20b43ef87a70842 0x15ac2b6878d1026 0x1d2413880510aca 0x1a443a0871d0e9a) (w 0x3dc03e80810dc2 0x960028449043e 0x88c456859d0bdd 0x3743e487970666))) (q (q (w 0x1f606583530efe 0x88c3b987e70bdd 0x32c06e87970126 0x1f41c8872b04e2) (w 0x1f641c825300ca 0x6ba040c23d0295 0x67c2e0814f0362 0x166062805903a6)) (q (w 0x16413f809312f5 0x20b440080970102 0x16b42b785370fd2 0x10842da85ab0b5e) (w 0x1b7437686bd07fa 0x1124372868b0de2 0xac08386d080b3 0x9c40f883fd0306)))))) (q (q (q (q (q (w 0x32c36b86c30da6 0x464111806c8103 0x24c07780028127 0x16404080930a8a) (w 0x1f64212405980fa 0x2a42f740818842 0x22d402981848127 0x276049856b105a)) (q (w 0x2742da856f0125 0x2042038405026e 0x121c2d981d903aa 0x1d0434881070e8e) (w 0x20637082710e92 0x204044849b0561 0x1643a6888f0d8e 0x16012800500fa))) (q (q (w 0x77c3ad80750d91 0x9400286e30e7e 0x1b404482be800b 0x1ef4012c35306ca) (w 0x32c0f2827107fa 0x16600282d102ca 0x1402c84cd0e89 0x14dc227810280b3)) (q (w 0x1d62d588130b6a 0x1d403ec0370399 0x58203ac6ed06ca 0x40c1758089074a) (w 0xaac274807d0672 0x16ac29b881300ea 0x1bc41fe83650b6a 0x19400180870dda)))) (q (q (q (w 0x3c203ac0f90dba 0xd4c3bf807d80fa 0x2dc2d684208103 0x204077827107fa) (w 0x20403e872a8103 0x7c439a407d8006 0x1d403e80818056 0x127203ac059000a)) (q (w 0xff40ba84210896 0x1bb403286eb0de2 0x26d203ec6e90dba 0x3e43bb827513d2) (w 0x9c41fe80250196 0xc03e80cb01de 0x5fc10189e2804b 0x14dc28785ef0f2e))) (q (q (w 0x17f40ec81d50ade 0x9c42948865003e 0x1c9c390872b0722 0x1f410f80250e4a) (w 0x1403a807d0102 0x12640ae401f80b2 0x342a640258922 0xa4053816b039a)) (q (w 0x7c00186e101f2 0x58200fc00500b2 0x124424c89c3048a 0x1c43e38003006e) (w 0x1d6c11a80010112 0x87c2378757099a 0x1d3c00287530dc6 0xcfa000c01f0e7e))))) (q (q (q (q (w 0x156418c817f03b2 0x4cc29782390322 0x87c3cb805b01ae 0x1cc098405984e2) (w 0x157404b85a3063e 0x100402c808900e2 0x87c3ad82710306 0x1c7c1d1874f0d26)) (q (w 0x1d5c0b189b30e7e 0x77c00087550682 0x1400f86e30ea6 0x4002859a8003) (w 0xff405b89d8803f 0xbd40eb830f04e2 0x1400f82dd0716 0x14000812f0002))) (q (q (w 0x1ec15783148003 0x7e2002c5a707b2 0xa9c060401f853e 0x207202cc1b708da) (w 0x267c3ff84e70022 0x1600281250386 0x5b400280370349 0x19402c86f10dba)) (q (w 0x400f80030dda 0x16601b810e800b 0xcd408b8011125d 0x119402c401182e2) (w 0x2fc0ee881f0386 0x267c0c6815d0626 0x16623584e7092e 0x16440e800d0349)))) (q (q (q (w 0x7c001801102da 0x9c17c40598002 0x16ec2c28205085a 0x10140f981670372) (w 0x1dcc27988b5080e 0x20c4400882d0fbe 0x159c2b5856d0aae 0x9c429480510aca)) (q (w 0x1c9439087270e56 0x1400f801100b2 0x1600083db0892 0x9e002829f0575) (w 0x16646183c10495 0x22402dc2290741 0x2ec012843300b2 0xdc01c860b0246))) (q (q (w 0xac0c58209024a 0x1ba4376806509a6 0x401382a280b3 0x954084810280e7) (w 0x584007822e80eb 0x942488245031a 0x130405d8586804b 0x5f40d683f103c6)) (q (w 0x4ac105815a80f7 0xec06180fd00a6 0x156410182568077 0x864105852f11ce) (w 0x1572029c8c301fe 0x14c04483a90382 0x101c03d83690076 0x254c2d983f7080a))))))) (q (q (q (q (q (q (w 0x94219876f090e 0xe430d873504e2 0x1d7434a8075006e 0xac43184d306a6) (w 0x9c002805900e6 0x58a012c0030002 0x94391803984b2 0x160008005004e)) (q (w 0x6e40e2820511e1 0x961c78351069a 0x744013c1730005 0x10fc30b802510da) (w 0x2004416886509e6 0x15942b3856b0aae 0x1d6c159827100a2 0xf6c00887550eae))) (q (q (w 0x4638f874f0dc6 0x7c00880390ea5 0x3b2002c001000a 0x652008c1db01e6) (w 0x502012c1ef08d2 0x192c24085b5017a 0xfdc0aa832906ca 0x216c06b40518d86)) (q (w 0x256c044800f0082 0xc0c02883f30176 0x9c446f8377004a 0x20e400886090dae) (w 0x1b0c344813d0da6 0x12240de84490d7a 0x134400280010006 0x7f409c400f83f2)))) (q (q (q (w 0x3e0028001001e 0x21ec04680bb1185 0xf041eb82ab0c5a 0x1c0c580650496) (w 0x21ec05d852a8023 0xf5c1558641004b 0x62c3bf82710496 0x15bc1af88c28083)) (q (w 0x162443d85b50176 0x3bc12583c10556 0x62c02083530006 0x21ec287899c8083) (w 0x51c15e85fd0442 0x39c26081f709e6 0x62c142821308a2 0x94319405184e2))) (q (q (w 0x14a402883d70556 0x44020872b04e2 0x62c003821d036e 0x4600780050002) (w 0x96361825f049d 0xc6c029806b0121 0xfc41f783090176 0x74434486cb01f2)) (q (w 0x15bc05984ec8083 0x162419285b508c2 0x72c01d80530752 0x1014203804106d2) (w 0x121c4a985b307ee 0x1b2c0db8555041a 0x1b5c13880250d12 0xac03a86bd0da6))))) (q (q (q (q (w 0x268a012c6c31072 0x5bc19a84610bd6 0xea445c83248083 0x1ec1b4803b00a6) (w 0x16cc1fb8405080e 0x1042aa848712a6 0x1b5c13886890d96 0xc01b86bd0da6)) (q (w 0x1b0c41c802b00ea 0x75415080348077 0x121c2c485b30b6a 0x6dc01285550782) (w 0xac03a80370076 0x1b5c13888390d96 0x135c35e86c30da6 0x1400080110056))) (q (q (w 0x1c2474011801e 0x4f418281f8804b 0x16d41588144806b 0xee45384230196) (w 0x474020c01903f5 0x9dc042829080a7 0xc0202cc1ef056e 0x19621c82ff0646)) (q (w 0xa035c1c10b95 0x218400140738f9a 0x1f6107800280eb 0xa040c5b10005) (w 0xe24001408584ba 0x2460ca8002810f 0xa049c5930005 0x275c001409d82f2)))) (q (q (q (w 0x2a60828002813f 0xa059c42b0005 0x32400140a5814a 0xe0248002817b) (w 0x24c2024c0190055 0x38c02c40bf91ba 0x3c401b823080b3 0x1a609a80688183)) (q (w 0x1832061c0eb0ced 0x1b4118835d0086 0x1bec38387030df2 0x2ce0db80b280db) (w 0x31e36c80110dc5 0x2c426884d70505 0x10c4c581be8193 0xf3c154862d006e))) (q (q (w 0x31c18282c307ae 0x135c01586ed0db2 0xc82063c21f0716 0x134065c2c300de) (w 0x1934069813a809b 0x1541fb84090dc2 0x15bc147405592a6 0x76c21f823f0bba)) (q (w 0x28c034860b0c5a 0x13436e805502b2 0x134437180c70cd6 0x1bb437884870db2) (w 0x135c01580c90dd6 0x136020821f0716 0x1b202ac3d70609 0x154032862f011a)))))) (q (q (q (q (q (w 0x23446140698642 0xf041eb80bb0c5e 0x116022824b0276 0x1be404d83fd017d) (w 0x1bd417d8121008a 0x37c3fc866d00d2 0x134268821f0162 0x1bec38380c90e02)) (q (w 0x11400c87f8808b 0x1dc3114045843e 0x2d411f808d006e 0xb0c322806500de) (w 0x1a1400880550642 0xbac17840698192 0xd7425887f50c2a 0xf0401b803b0692))) (q (q (w 0xc14032806f016a 0x4402a83210586 0x2c402284d10192 0x13410f84d70056) (w 0x19405a80c28077 0x2c426880c90642 0x13406f84d70056 0xf04035889c80db)) (q (w 0xc04213805105d6 0x254c1fb84bb043a 0x26ac085806d0ce2 0x32403482710076) (w 0x37c058804509a2 0x87c26b802b009a 0x1904032811a8077 0x1a0400880550642)))) (q (q (q (w 0x135c015803b0efe 0x13426880b101be 0x77c1ca403b808a 0x154190863900ca) (w 0x1563ad804d09a2 0x18e443d80bb0729 0x62c02883d70556 0x19dc02a8001043a)) (q (w 0x203c01580df0132 0x87c01d82b30eb6 0x114064804d09a2 0x5e00b803b8082) (w 0x2ac03e80590c55 0x16b42f785530252 0xff405b80890ace 0x123c00386c70182))) (q (q (w 0x9c433486c900fe 0xec35f86bd0dae 0x5fc03c89d28083 0x64c28787e9007a) (w 0x50c3e385fd0be6 0xff4057807110ca 0x121c363842f0462 0x10421986d10272)) (q (w 0x1b2c344807f0662 0x9c433486c90da6 0xec35f86bd0dae 0x1e1400386c6807b) (w 0x18240ed835d091e 0x1b2436b803d0086 0xec35f86bd0da6 0x23c00b808f00fe))))) (q (q (q (q (w 0x1c01d8034800f 0x225c2ad4035811e 0xab41f7821505d6 0x109c0f1801d0c96) (w 0x7dc0f58357036a 0x763658689054a 0x1b4c304835d0225 0x74001403d8076)) (q (w 0x32c01581870d8e 0x1b5c138803d0086 0x1b2436986bd0d7e 0x1c01a80b30da2) (w 0x23c01d84150076 0xc047811c8007 0x6415d40038076 0x19a400786c8800f))) (q (q (w 0x3e001803b0d7e 0x76007813f05c1 0xd6002829f1055 0x7600e800f0006) (w 0x1b2400080110049 0xc01d86bf0cd2 0x4fc01c86fe8003 0x6a2008c01d0002)) (q (w 0x4401486f9056a 0x19b437d870705f6 0x400186d9027e 0x9641194011803a) (w 0xb5408c4025917a 0xd4c01286750f0a 0x19c434086770d0a 0x400180050cd6)))) (q (q (q (w 0xb82008c011003a 0xc01a800f0036 0x29c02d400f801e 0x11342b1401d8316) (w 0x7437c83fd02ea 0x10cc38384d30056 0x1c0417d801b0dfe 0x1b6438186f50df6)) (q (w 0x40018011000a 0x4b42194005801e 0x4ec03d80bb014e 0xe1200dc2710316) (w 0x68c00d823313f6 0x18141fb84bb03a2 0x9c401689530b66 0x19fc1a986850216))) (q (q (w 0x19b433886810cee 0xc00880050cd6 0x5c000c00f0002 0x73a002c01f0007) (w 0x27440cb8237031a 0xc00081690142 0x122c33a4001800a 0x1608888908007)) (q (w 0x3e02484d30219 0x8ac12485730002 0x4601d8001023a 0x1408a8249032d) (w 0x4008803b023a 0x27a002c2510003 0x123a008c00103fa 0x460008011010a)))))))) (q (q (q (q (q (q (w 0xcb404e81bb0025 0x4404f81fd04b6 0x2008c00109e2 0xa040004017833a) (w 0x7627880008037 0x200fc0d50001 0x994000402584c2 0xb607080008053)) (q (w 0x201ac0810001 0x140104039844e 0xee28880008043 0x201ec0950001) (w 0x1a9c000404185fa 0x11612d80008087 0x2024c0fb0001 0xb2c000404d8172))) (q (q (w 0x156116800080a3 0x202cc3110001 0x14011405b82ee 0x8e07a8000800b) (w 0x2032c1510001 0x2c00040698c22 0x1ae04f80008017 0x2036c4570001)) (q (w 0x3a4000406f8152 0x1de121800080e3 0x203cc2630001 0x4c000407b823e) (w 0x1f605280008027 0x203fc08b0001 0x1d40ae40018012 0xf603b8009807a)))) (q (q (q (w 0x92a031c0630481 0x44219824d09ba 0x123a03ac48f0b36 0x53403240198032) (w 0xb40094081848e 0xaea042c0750027 0x186a045c07504e6 0x5a405e823900ae)) (q (w 0x1bfc33e865d08b2 0x1a402084cd05a2 0x20402c805b0116 0xd0403a8085011e) (w 0x5a400581c88083 0x11415382870376 0x20404280590082 0x3c03a80110866))) (q (q (w 0x1dc0d980088017 0x3e0d580208013 0xb74144859f05a5 0x2ec2ed848f061e) (w 0x2c00e800900e2 0x18406888de8013 0x10cc2478211009e 0x1fa004c59b0012)) (q (w 0x3fc08180bb006e 0x3f413680548023 0xea010c0890176 0xf8c01b836910ea) (w 0x1fa400880210202 0x10842da85ab0a6e 0xc3c16e835307fa 0x1ac0eb848f05ea))))) (q (q (q (q (w 0x4600580090b36 0x22b423a80c5001d 0x14dc3f48831012e 0x10844a985b50b56) (w 0xd4c24382f307fa 0xbd41a7830f05ba 0x244d3801103ae 0x2609780190016)) (q (w 0x12bc1ef400f811e 0xa2c2d5828d0fd2 0xbcc1fe895306ca 0x17643a287750dfe) (w 0x2c02d84cd05a2 0x240fe806b001e 0x2401180070682 0x1c03c848e800f))) (q (q (w 0x2e03c82ba8013 0x1140ae81bb09f9 0x65c00982450016 0x1e00380090102) (w 0x26080847902f5 0x1b22005c0d903f1 0x1b4436b86c312a6 0x2c003400f8da6)) (q (w 0x1812005c01d037a 0x19dc33f8675015a 0x46340868506e2 0x78402381bb00a1) (w 0x8940d1800d019a 0x1c005804b0a12 0x1514002888e8017 0x135c13786c8800b)))) (q (q (q (w 0xac3fd84650027 0x33416380630592 0x66003802d02ba 0x89406681bb12e5) (w 0xf4025800d1082 0x7600380190052 0x8600c8093000d 0x1194008826f06b5)) (q (w 0x159425184da8023 0x8e299878d105a 0x7c01180090ff5 0x13943d1802b0022) (w 0x68c039846508c2 0x13f428481d1001a 0x2ec00c80210096 0x1c005807b003a))) (q (q (w 0x14015400980a6 0x5402f8046800b 0x6cc133883300c2 0x18ca008c04b058e) (w 0x106438e872b0b7a 0x19c200ac82f01ca 0x544d586751146 0x174230882f001e)) (q (w 0x1ec000809103ea 0x3e01f804d04d2 0x1b4c3648839005d 0x135c2aa85450ff2) (w 0x9a403d800f0056 0x4c015400f809a 0xdc403984e50f46 0xd40138465001a)))))) (q (q (q (q (w 0x63c008800f03a2 0x1c0a9807700fa 0x1241b48039084e 0xe7a007c00b0012) (w 0x14dc41880ff0006 0xd2425185dd0ba6 0x256c018832f0112 0x118423484e503de)) (q (w 0x404881e700ce 0x1c01381d1061a 0x139402380868003 0x63c00280910002) (w 0x5c00d801f004a 0xe42138157092a 0x1ec00780110176 0x2c00380090092))) (q (q (w 0x20e402185b28003 0x135c13e86d30d92 0xe01585450ff2 0xb0416f82db05d1) (w 0xcc19781ef08d2 0xc0e8802706c6 0x62c0f583ed07d2 0x44000803f01b6)) (q (w 0x1254024800f0096 0x2c03d800902ae 0x6c0414001800e 0x68400080cf0456) (w 0x60058009002e 0x73c006806d1341 0x44fd8065048a 0x1e40c44001800e)))) (w 0x806f0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h59 h67 h69 h73 h95 h97 h124 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1288,Z2335,Z3895⟩,⟨(R Z484 u2 2),Z1532,(R (R Z2750 u119 119) u125 125),(R Z3977 u120 120)⟩,⟨(R (R Z748 u31 31) u47 47),Z1881,Z3321,(R Z4074 u96 96)⟩,⟨(R u82 Z998 82),(R (R Z2115 u73 73) u97 97),Z3661,(R Z4166 u126 126)⟩⟩,⟨⟨(R u1 Z205 1),(R u59 Z1345 59),(R (R Z2459 u47 47) u64 64),Z3915⟩,⟨(R u67 Z555 67),(R u34 (R Z1729 u2 2) 34),(R (R Z2883 u55 55) u64 64),(R Z4018 u23 23)⟩,⟨Z786,(R u98 Z1938 98),Z3420,Z4106⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2161 98),Z3738,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R u67 Z332 67),Z1406,(R u98 (R u82 Z2577 82) 98),(R Z3936 u120 120)⟩,⟨Z628,(R u67 Z1782 67),Z2965,Z4036⟩,⟨(R (R Z829 u96 96) u112 112),(R Z2006 u111 111),Z3495,Z4125⟩,⟨(R u82 Z1121 82),Z2223,Z3799,(R u82 Z1121 82)⟩⟩,⟨⟨Z399,(R (R Z1495 u95 95) u125 125),Z2647,(R Z3957 u120 120)⟩,⟨Z671,(R u98 Z1836 98),(R u124 Z3112 124),Z4055⟩,⟨Z948,Z2044,Z3604,Z4144⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2298 u47 47),Z3848,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u18 Z1303 18),Z2345,Z3901⟩,⟨Z512,Z1617,Z2761,Z3983⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1901 u69 69) u97 97),Z3328,Z4079⟩,⟨(R u82 Z1008 82),(R u34 Z2125 34),Z3680,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1369,Z2499,(R Z3922 u23 23)⟩,⟨Z565,(R u98 Z1739 98),(R u59 Z2915 59),(R Z4023 u23 23)⟩,⟨Z792,(R u98 Z1948 98),Z3456,Z4111⟩,⟨(R u18 Z1077 18),(R u59 Z2180 59),Z3756,(R u18 Z1077 18)⟩⟩,⟨⟨Z336,(R u124 Z1430 124),Z2594,(R Z3943 u23 23)⟩,⟨Z633,(R u67 Z1792 67),(R u124 Z2995 124),(R Z4041 u112 112)⟩,⟨(R u18 Z886 18),Z2011,Z3524,(R Z4129 u120 120)⟩,⟨(R Z1178 u119 119),Z2236,Z3806,(R Z1178 u119 119)⟩⟩,⟨⟨Z404,Z1500,(R u124 Z2681 124),Z3964⟩,⟨Z695,Z1850,(R u128 (R u124 Z3116 124) 128),Z4059⟩,⟨Z952,Z2064,Z3616,Z4148⟩,⟨Z1247,Z2309,Z3854,Z1247⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u82 Z1316 82),(R (R Z2376 u112 112) u126 126),Z3906⟩,⟨Z522,(R (R Z1629 u31 31) u64 64),Z2778,Z3997⟩,⟨Z777,(R u34 Z1910 34),Z3341,Z4091⟩,⟨Z1032,(R u34 Z2137 34),Z3688,Z1032⟩⟩,⟨⟨Z288,(R (R Z1390 u95 95) u123 123),Z2525,Z3926⟩,⟨Z588,Z1751,(R u59 Z2927 59),(R Z4027 u23 23)⟩,⟨Z796,Z1958,Z3463,Z4116⟩,⟨(R u18 Z1094 18),(R Z2192 u47 47),Z3762,(R u18 Z1094 18)⟩⟩,⟨⟨Z346,Z1447,Z2623,Z3947⟩,⟨Z647,(R u34 Z1803 34),(R u63 (R u59 Z3031 59) 63),Z4045⟩,⟨(R u82 Z906 82),Z2017,Z3561,(R Z4134 u112 112)⟩,⟨Z1182,Z2253,Z3823,Z1182⟩⟩,⟨⟨(R u1 Z420 1),Z1504,(R (R Z2721 u55 55) u61 61),Z3969⟩,⟨Z715,Z1860,(R (R Z3198 u61 61) u64 64),(R Z4064 u126 126)⟩,⟨(R u67 Z963 67),Z2077,Z3620,(R Z4154 u120 120)⟩,⟨Z1260,(R (R Z2325 u111 111) u125 125),Z3868,Z1260⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u82 Z1325 82),Z2446,Z3911⟩,⟨Z545,(R u34 (R u1 Z1666 1) 34),Z2875,(R Z4009 u120 120)⟩,⟨Z782,(R u34 Z1922 34),Z3399,(R Z4101 u126 126)⟩,⟨Z1051,(R u98 Z2152 98),Z3716,Z1051⟩⟩,⟨⟨Z309,Z1394,(R u34 (R u18 Z2551 18) 34),(R Z3931 u112 112)⟩,⟨Z616,Z1778,(R (R Z2959 u123 123) u125 125),(R Z4031 u23 23)⟩,⟨Z808,(R (R Z1982 u47 47) u55 55),Z3488,(R Z4120 u120 120)⟩,⟨(R u82 Z1109 82),(R (R Z2217 u111 111) u123 123),Z3767,(R u82 Z1109 82)⟩⟩,⟨⟨Z379,(R (R Z1471 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 Z1826 98),(R (R u59 Z3042 59) u60 60),(R Z4050 u96 96)⟩,⟨(R u82 Z912 82),Z2025,Z3591,(R Z4138 u112 112)⟩,⟨Z1200,(R Z2271 u112 112),Z3830,Z1200⟩⟩,⟨⟨(R u1 Z426 1),Z1513,Z2733,Z3973⟩,⟨Z724,Z1874,(R Z3203 u64 64),(R Z4069 u96 96)⟩,⟨(R u18 Z983 18),Z2093,Z3639,Z4159⟩,⟨Z1274,Z2330,Z3877,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u18 Z1290 18),Z2339,Z3896⟩,⟨Z497,Z1534,(R (R Z2752 u119 119) u125 125),Z3978⟩,⟨(R (R Z749 u31 31) u47 47),Z1886,Z3323,(R (R Z4075 u96 96) u120 120)⟩,⟨(R u82 Z999 82),(R (R Z2116 u73 73) u97 97),Z3663,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u59 Z1351 59),(R (R Z2460 u47 47) u64 64),(R Z3917 u126 126)⟩,⟨(R u67 Z556 67),(R u98 Z1735 98),(R (R Z2884 u55 55) u64 64),(R (R Z4019 u23 23) u96 96)⟩,⟨Z787,(R u98 Z1942 98),Z3434,Z4108⟩,⟨(R (R Z1072 u69 69) u81 81),Z2170,Z3739,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u67 Z333 67),Z1411,(R u98 (R u82 Z2583 82) 98),Z3937⟩,⟨Z630,Z1789,Z2972,Z4038⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2008 u111 111) u119 119),Z3496,Z4126⟩,⟨Z1158,Z2224,Z3800,Z1158⟩⟩,⟨⟨Z400,(R (R Z1496 u95 95) u125 125),Z2653,Z3958⟩,⟨Z680,(R u98 Z1837 98),(R u124 Z3113 124),(R Z4056 u112 112)⟩,⟨(R u67 Z949 67),(R (R Z2061 u112 112) u120 120),Z3613,(R Z4145 u120 120)⟩,⟨Z1235,(R (R Z2299 u47 47) u61 61),Z3849,Z1235⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u18 Z1305 18),Z2351,Z3902⟩,⟨Z513,Z1620,Z2762,Z3985⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1903 u69 69) u97 97),Z3335,Z4081⟩,⟨(R u82 Z1009 82),(R u34 Z2126 34),Z3682,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1370,Z2511,Z3923⟩,⟨Z575,(R u98 Z1740 98),(R u59 Z2916 59),(R Z4024 u23 23)⟩,⟨Z793,(R u98 Z1949 98),Z3458,(R Z4113 u126 126)⟩,⟨(R u18 Z1081 18),(R u59 Z2184 59),Z3758,(R u18 Z1081 18)⟩⟩,⟨⟨(R u67 Z343 67),(R u124 Z1436 124),(R u59 Z2596 59),Z3944⟩,⟨Z634,Z1799,(R Z3016 u126 126),Z4042⟩,⟨(R u18 Z887 18),Z2013,Z3525,Z4130⟩,⟨(R (R Z1179 u95 95) u119 119),Z2241,Z3808,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z405,Z1501,(R u124 Z2682 124),Z3965⟩,⟨Z701,Z1852,(R u124 Z3117 124),Z4060⟩,⟨(R u67 Z960 67),Z2065,Z3617,(R Z4151 u126 126)⟩,⟨Z1248,Z2311,Z3857,Z1248⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u82 Z1319 82),(R (R Z2378 u112 112) u126 126),Z3907⟩,⟨Z531,(R (R Z1630 u31 31) u64 64),Z2789,(R Z3999 u112 112)⟩,⟨Z778,(R u34 Z1911 34),Z3385,Z4093⟩,⟨Z1043,(R u98 Z2145 98),Z3697,Z1043⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R Z1391 u123 123),(R (R Z2537 u81 81) u97 97),Z3928⟩,⟨Z590,Z1752,(R u59 Z2928 59),(R Z4028 u23 23)⟩,⟨Z797,Z1962,Z3464,Z4117⟩,⟨(R u18 Z1095 18),Z2198,Z3763,(R u18 Z1095 18)⟩⟩,⟨⟨Z353,Z1455,Z2624,Z3949⟩,⟨Z648,(R u34 Z1810 34),(R u63 (R u59 Z3035 59) 63),(R Z4046 u120 120)⟩,⟨(R u82 Z907 82),Z2019,Z3572,(R Z4135 u112 112)⟩,⟨Z1196,(R u124 Z2257 124),Z3826,Z1196⟩⟩,⟨⟨(R u1 Z421 1),Z1507,(R (R Z2722 u55 55) u61 61),Z3970⟩,⟨Z718,Z1866,(R (R Z3199 u61 61) u64 64),(R Z4065 u96 96)⟩,⟨Z970,Z2083,Z3632,Z4155⟩,⟨Z1262,(R (R Z2326 u111 111) u125 125),Z3873,Z1262⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R u82 Z1328 82),Z2450,Z3912⟩,⟨(R u67 Z546 67),(R u34 (R u1 Z1668 1) 34),Z2878,Z4011⟩,⟨Z783,(R u98 Z1932 98),Z3405,Z4103⟩,⟨Z1053,(R u98 Z2154 98),Z3726,Z1053⟩⟩,⟨⟨Z315,Z1395,(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨Z618,(R u67 Z1779 67),(R (R Z2960 u123 123) u125 125),(R (R Z4033 u23 23) u126 126)⟩,⟨Z814,(R (R Z1983 u47 47) u55 55),Z3489,Z4121⟩,⟨(R u82 Z1113 82),(R (R Z2219 u111 111) u123 123),Z3773,(R u82 Z1113 82)⟩⟩,⟨⟨Z395,(R (R Z1473 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3954⟩,⟨(R (R Z666 u69 69) u73 73),(R u98 Z1827 98),(R u128 (R u124 Z3108 124) 128),Z4051⟩,⟨(R u82 Z914 82),Z2028,Z3594,(R (R Z4140 u112 112) u126 126)⟩,⟨Z1202,Z2276,Z3831,Z1202⟩⟩,⟨⟨Z429,Z1515,Z2745,Z3974⟩,⟨Z726,Z1875,Z3317,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u18 Z985 18),Z2096,Z3641,(R Z4161 u126 126)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2331,Z3878,(R (R Z1282 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u18 Z1297 18),Z2341,Z3897⟩,⟨Z498,(R (R Z1548 u96 96) u126 126),Z2753,(R Z3980 u126 126)⟩,⟨Z751,Z1892,Z3325,(R Z4076 u96 96)⟩,⟨(R u82 Z1000 82),Z2117,Z3665,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u59 Z1357 59),(R Z2461 u64 64),Z3918⟩,⟨Z557,(R u98 Z1736 98),Z2912,(R Z4020 u23 23)⟩,⟨Z790,(R u98 Z1943 98),Z3439,Z4109⟩,⟨(R (R Z1074 u69 69) u81 81),(R u59 Z2173 59),Z3741,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z334,(R u124 Z1424 124),(R u98 (R u82 Z2586 82) 98),(R Z3939 u126 126)⟩,⟨Z631,(R u67 Z1790 67),(R Z2989 u60 60),Z4039⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2009 u111 111) u119 119),Z3517,Z4127⟩,⟨(R Z1176 u95 95),Z2228,Z3801,(R Z1176 u95 95)⟩⟩,⟨⟨Z401,(R (R Z1497 u95 95) u125 125),Z2654,(R Z3960 u126 126)⟩,⟨Z690,(R u98 Z1839 98),(R u128 (R u124 Z3114 124) 128),Z4057⟩,⟨Z950,(R (R Z2062 u112 112) u120 120),Z3614,(R Z4146 u120 120)⟩,⟨Z1236,(R (R Z2300 u47 47) u61 61),Z3850,Z1236⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u18 Z1306 18),Z2362,(R Z3903 u96 96)⟩,⟨Z518,Z1623,Z2767,(R Z3987 u96 96)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1904 u69 69) u97 97),Z3337,Z4083⟩,⟨(R u82 Z1011 82),(R u34 Z2131 34),Z3684,(R u82 Z1011 82)⟩⟩,⟨⟨Z249,Z1375,Z2512,Z3924⟩,⟨Z586,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2922,(R (R Z4025 u23 23) u112 112)⟩,⟨Z794,(R u98 Z1950 98),Z3460,Z4114⟩,⟨(R u18 Z1087 18),(R u59 Z2186 59),Z3759,(R u18 Z1087 18)⟩⟩,⟨⟨(R u67 Z344 67),(R u124 Z1440 124),(R u59 Z2602 59),Z3945⟩,⟨Z637,(R u34 Z1801 34),(R u63 (R u59 Z3029 59) 63),Z4043⟩,⟨(R u18 Z890 18),Z2014,Z3553,(R Z4132 u126 126)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2247 u60 60),Z3809,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z408 1),Z1502,(R Z2696 u120 120),(R Z3966 u96 96)⟩,⟨Z702,Z1854,(R u124 (R Z3121 u123 123) 124),(R Z4061 u120 120)⟩,⟨Z961,Z2070,Z3618,(R Z4152 u126 126)⟩,⟨Z1254,Z2320,Z3861,Z1254⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u82 Z1322 82),(R (R Z2379 u112 112) u126 126),Z3908⟩,⟨(R u67 Z543 67),(R (R Z1631 u31 31) u64 64),(R (R Z2801 u120 120) u126 126),Z4005⟩,⟨Z780,(R u34 Z1916 34),Z3395,(R Z4095 u120 120)⟩,⟨(R Z1044 u23 23),(R u98 Z2148 98),Z3703,(R Z1044 u23 23)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1392 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),Z3929⟩,⟨Z613,(R Z1770 u3 3),Z2946,(R Z4029 u23 23)⟩,⟨Z804,Z1971,Z3465,Z4118⟩,⟨(R u82 Z1103 82),Z2200,Z3764,(R u82 Z1103 82)⟩⟩,⟨⟨Z361,(R (R Z1469 u31 31) u61 61),Z2630,Z3950⟩,⟨Z654,(R u34 Z1811 34),(R u63 (R u59 Z3036 59) 63),Z4047⟩,⟨(R u82 Z909 82),Z2020,Z3579,(R Z4136 u112 112)⟩,⟨Z1197,Z2258,Z3827,Z1197⟩⟩,⟨⟨(R u1 Z423 1),Z1509,(R (R Z2724 u55 55) u61 61),Z3971⟩,⟨Z721,Z1867,(R (R Z3200 u61 61) u64 64),(R Z4067 u96 96)⟩,⟨(R u18 Z981 18),Z2088,Z3633,(R Z4157 u126 126)⟩,⟨Z1265,(R (R Z2328 u111 111) u125 125),Z3874,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1337,(R (R Z2456 u47 47) u64 64),Z3913⟩,⟨(R u67 Z547 67),(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u55 55) u64 64),(R Z4015 u126 126)⟩,⟨Z784,(R u98 Z1936 98),Z3412,Z4104⟩,⟨Z1058,(R u98 Z2157 98),Z3733,Z1058⟩⟩,⟨⟨(R (R Z323 u3 3) u23 23),Z1399,(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨Z621,Z1780,(R (R Z2961 u123 123) u125 125),Z4034⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z1984 u47 47) u55 55),Z3491,(R Z4123 u126 126)⟩,⟨(R u82 Z1115 82),(R (R Z2221 u111 111) u123 123),Z3774,(R u82 Z1115 82)⟩⟩,⟨⟨Z396,Z1481,(R (R Z2645 u119 119) u123 123),Z3955⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1828 98),(R u128 (R u124 Z3109 124) 128),Z4053⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2031,Z3595,Z4141⟩,⟨Z1211,Z2294,Z3832,Z1211⟩⟩,⟨⟨Z462,Z1516,(R (R Z2747 u119 119) u125 125),Z3975⟩,⟨Z735,Z1877,Z3318,(R Z4072 u96 96)⟩,⟨(R u18 Z986 18),Z2102,Z3642,(R Z4162 u120 120)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2332,Z3879,(R (R Z1285 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u18 Z1299 18),Z2343,(R Z3900 u23 23)⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1552 u96 96) u126 126),Z2755,(R Z3981 u23 23)⟩,⟨(R Z771 u95 95),(R (R Z1900 u69 69) u97 97),Z3327,(R (R Z4078 u96 96) u126 126)⟩,⟨(R u82 Z1007 82),(R u34 Z2119 34),Z3668,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1362 u31 31),Z2488,Z3919⟩,⟨(R u67 Z558 67),(R u98 Z1737 98),(R u59 Z2914 59),(R Z4022 u23 23)⟩,⟨Z791,(R u98 Z1944 98),Z3451,(R Z4110 u120 120)⟩,⟨Z1076,(R u59 Z2178 59),Z3745,Z1076⟩⟩,⟨⟨Z335,(R u124 Z1429 124),(R u98 (R u82 Z2587 82) 98),Z3940⟩,⟨Z632,(R u67 Z1791 67),(R u124 Z2994 124),Z4040⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2010 u111 111) u119 119),Z3521,Z4128⟩,⟨(R (R Z1177 u95 95) u119 119),Z2230,Z3803,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z403,(R (R Z1499 u95 95) u125 125),(R Z2671 u60 60),(R Z3963 u23 23)⟩,⟨Z694,(R u98 Z1841 98),(R u128 (R u124 Z3115 124) 128),Z4058⟩,⟨(R u67 Z951 67),(R (R Z2063 u112 112) u120 120),Z3615,Z4147⟩,⟨Z1242,(R (R Z2302 u47 47) u61 61),Z3852,Z1242⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u18 Z1308 18),Z2364,Z3904⟩,⟨Z519,(R (R Z1628 u31 31) u64 64),Z2768,Z3995⟩,⟨(R (R Z776 u95 95) u111 111),Z1905,Z3339,(R Z4085 u112 112)⟩,⟨Z1023,(R u34 Z2134 34),Z3686,Z1023⟩⟩,⟨⟨Z261,(R (R Z1389 u95 95) u123 123),Z2513,(R Z3925 u96 96)⟩,⟨Z587,Z1746,(R u59 Z2926 59),(R Z4026 u23 23)⟩,⟨Z795,Z1955,Z3462,(R Z4115 u112 112)⟩,⟨(R u18 Z1089 18),(R u59 Z2190 59),Z3761,(R u18 Z1089 18)⟩⟩,⟨⟨(R u67 Z345 67),(R Z1441 u96 96),(R u59 Z2608 59),(R Z3946 u96 96)⟩,⟨Z638,(R u34 Z1802 34),(R u63 (R u59 Z3030 59) 63),Z4044⟩,⟨(R u18 (R Z900 u2 2) 18),Z2016,Z3560,(R Z4133 u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u124 Z2252 124),Z3813,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z411 1),Z1503,Z2700,Z3967⟩,⟨Z704,Z1855,Z3197,Z4062⟩,⟨(R u67 Z962 67),Z2076,Z3619,Z4153⟩,⟨Z1259,(R (R Z2323 u111 111) u125 125),Z3866,Z1259⟩⟩⟩,⟨⟨⟨Z159,(R u82 Z1323 82),(R (R Z2381 u112 112) u126 126),(R Z3909 u112 112)⟩,⟨Z544,(R u34 (R u1 Z1663 1) 34),(R (R Z2805 u120 120) u126 126),Z4007⟩,⟨Z781,(R u34 Z1918 34),Z3397,Z4097⟩,⟨(R Z1046 u23 23),(R u98 Z2151 98),Z3706,(R Z1046 u23 23)⟩⟩,⟨⟨Z300,(R (R Z1393 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z3930⟩,⟨Z614,Z1777,Z2958,(R (R Z4030 u23 23) u120 120)⟩,⟨Z805,(R (R Z1979 u47 47) u55 55),Z3467,Z4119⟩,⟨(R u82 Z1107 82),Z2211,Z3765,(R u82 Z1107 82)⟩⟩,⟨⟨Z377,(R (R Z1470 u31 31) u61 61),Z2636,Z3951⟩,⟨Z660,(R u34 Z1813 34),(R u63 (R u59 Z3037 59) 63),(R Z4049 u126 126)⟩,⟨(R u82 Z910 82),Z2021,Z3589,(R (R Z4137 u112 112) u120 120)⟩,⟨Z1199,(R u124 Z2259 124),Z3829,Z1199⟩⟩,⟨⟨(R u1 Z424 1),Z1510,(R (R Z2726 u55 55) u61 61),(R Z3972 u112 112)⟩,⟨Z722,Z1868,(R (R Z3201 u61 61) u64 64),(R Z4068 u96 96)⟩,⟨(R u18 Z982 18),Z2091,Z3635,(R Z4158 u120 120)⟩,⟨Z1268,Z2329,Z3875,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z1341,(R (R Z2458 u47 47) u64 64),(R Z3914 u120 120)⟩,⟨Z548,(R u34 Z1720 34),(R (R Z2881 u55 55) u64 64),(R Z4017 u23 23)⟩,⟨Z785,(R u98 Z1937 98),Z3417,(R Z4105 u112 112)⟩,⟨Z1064,(R u98 Z2160 98),Z3735,Z1064⟩⟩,⟨⟨(R u67 Z331 67),Z1400,(R u34 (R u18 Z2561 18) 34),Z3935⟩,⟨Z622,(R u67 Z1781 67),(R (R Z2964 u123 123) u125 125),(R Z4035 u96 96)⟩,⟨(R (R Z828 u96 96) u112 112),(R (R Z2005 u111 111) u119 119),Z3493,(R Z4124 u112 112)⟩,⟨(R u82 Z1120 82),(R (R Z2222 u111 111) u123 123),Z3794,(R u82 Z1120 82)⟩⟩,⟨⟨Z398,Z1490,(R (R Z2646 u119 119) u123 123),Z3956⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z1829 98),(R u128 (R u124 Z3110 124) 128),Z4054⟩,⟨Z917,Z2041,Z3596,Z4142⟩,⟨Z1214,(R (R Z2297 u47 47) u61 61),Z3847,Z1214⟩⟩,⟨⟨(R Z483 u2 2),Z1525,(R (R Z2748 u119 119) u125 125),Z3976⟩,⟨(R (R Z747 u31 31) u47 47),Z1880,Z3319,(R Z4073 u96 96)⟩,⟨(R u82 Z997 82),(R (R Z2112 u73 73) u97 97),Z3644,(R (R Z4164 u120 120) u126 126)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2333,Z3881,(R (R Z1286 u73 73) u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
