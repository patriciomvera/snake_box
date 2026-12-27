import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2573984 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106114751783081) (lf 123709622493337) (lf 3473785)) (node (lf 14161240211) (lf 136902151184565) (lf 66528037642343) (lf 131955220676686)) (node (lf 85837127663781805736280084) (lf 118211393151111) (lf 16376414418) (lf 85837127663781805736280084)) (node (lf 127004935774343) (lf 1080978823360118984) (lf 3457327) (lf 127004935774343))) (node (node (lf 7305658333200028598407) (lf 1499315) (lf 1558296054108602394) (lf 1884262)) (node (lf 84023517546404981246148614) (lf 12617924762) (lf 1117020816129196200) (lf 84023517546404981246148614)) (node (lf 122606352326807) (lf 15638077641) (lf 1693419988130267192) (lf 122606352326807)) (node (lf 11879653513) (lf 14295916693) (lf 3522881) (lf 11879653513))) (node (node (lf 13624369291) (lf 16443187381) (lf 14967038159) (lf 113260167282716)) (node (lf 118209782145159) (lf 1548445) (lf 16175177933) (lf 118209782145159)) (node (lf 35736342732825) (lf 15906480331) (lf 1949918) (lf 35736342732825)) (node (lf 4094009387) (lf 122610110881943) (lf 3359067) (lf 4094009387))) (node (node (lf 113811198697607) (lf 35737953558581) (lf 1013431976446263456) (lf 105565330604086)) (node (lf 7969822186296669536392) (lf 106115489988768) (lf 16040714415) (lf 7969822186296669536392)) (node (lf 1008911880453079196) (lf 8781650092566125297806) (lf 3391773) (lf 1008911880453079196)) (node (lf 1360113478899384334) (lf 53332287348761) (lf 3211625) (lf 1360113478899384334)))) (node (node (node (lf 9799024774) (lf 864788446912544936) (lf 136904298930329) (lf 3219847)) (node (lf 86321931657363) (lf 136902151184537) (lf 13282160193960348811304) (lf 131955757547606)) (node (lf 121508719730837) (lf 1035941177416278150) (lf 2007157) (lf 121508719730837)) (node (lf 1035923583082487942) (lf 1728595) (lf 3326259) (lf 1035923583082487942))) (node (node (lf 110512261243017) (lf 3825639475) (lf 6510321693) (lf 86871619387416)) (node (lf 87421443301511) (lf 1548349) (lf 15906660555) (lf 87421443301511)) (node (lf 720663361889681550) (lf 15638012041) (lf 136905574121656) (lf 720663361889681550)) (node (lf 15637749897) (lf 16443482325) (lf 3293509) (lf 15637749897))) (node (node (lf 1171471) (lf 1499191) (lf 1843297) (lf 131951865233436)) (node (lf 7896026202252887867526) (lf 12953559197) (lf 16175177933) (lf 7896026202252887867526)) (node (lf 88521357631641) (lf 15906611405) (lf 3293443) (lf 88521357631641)) (node (lf 11879686315) (lf 122609976533143) (lf 3440993) (lf 11879686315))) (node (node (lf 927837191354310790) (lf 66524279136281) (lf 1892579) (lf 126456051843126)) (node (lf 2080612379) (lf 1745097) (lf 1657386792527724592) (lf 2080612379)) (node (lf 1417385) (lf 53331750412365) (lf 3473695) (lf 1417385)) (node (lf 1071953480082866342) (lf 66526963769417) (lf 3375473) (lf 1071953480082866342)))) (node (node (node (lf 11208302727) (lf 1080969475564863656) (lf 9150562459341049888920) (lf 1277980)) (node (lf 954862087519248530) (lf 9150449853405433594008) (lf 136904835915945) (lf 136354475212896)) (node (lf 1302559) (lf 7047094345) (lf 16712114357) (lf 1302559)) (node (lf 3825606697) (lf 14430134419) (lf 3506487) (lf 3825606697))) (node (node (lf 2885804043) (lf 7852236853) (lf 123709890863261) (lf 117657945423896)) (node (lf 118207768879239) (lf 12953559221) (lf 130857723248842) (lf 118207768879239)) (node (lf 999886538786652302) (lf 5302214667) (lf 16443613373) (lf 999886538786652302)) (node (lf 11745468587) (lf 47834326425623) (lf 3440975) (lf 11745468587))) (node (node (lf 43432789794823) (lf 1396146674501730326) (lf 1585320401054597152) (lf 113260301500446)) (node (lf 84628054252200188107210772) (lf 1441187618913452080) (lf 16175194343) (lf 84628054252200188107210772)) (node (lf 123705863954585) (lf 1504246261309063182) (lf 3482023) (lf 123705863954585)) (node (lf 11879686285) (lf 972895731106496662) (lf 3539297) (lf 11879686285))) (node (node (lf 3422773267) (lf 101717107974297) (lf 1612345848116068390) (lf 117660629778496)) (node (lf 87421711769747) (lf 47834058006599) (lf 1085498367919587504) (lf 87421711769747)) (node (lf 1368103) (lf 123709085573325) (lf 3195173) (lf 1368103)) (node (lf 1450033) (lf 119311441764505) (lf 3506545) (lf 1450033)))) (node (node (node (lf 13355835527) (lf 12282405043) (lf 761883) (lf 1572928)) (node (lf 47832447000599) (lf 12685041835) (lf 132506789159081) (lf 47832447000599)) (node (lf 1288046537603203086) (lf 14564270279) (lf 16712114357) (lf 1288046537603203086)) (node (lf 12416524455) (lf 7852433429) (lf 3375425) (lf 12416524455))) (node (node (lf 10403045515) (lf 12148170901) (lf 1008927826794610844) (lf 136349643374616)) (node (lf 118209782145171) (lf 12685058205) (lf 130857051963562) (lf 118209782145171)) (node (lf 53328528793629) (lf 1679437) (lf 16376496316) (lf 53328528793629)) (node (lf 1433771) (lf 1540278906820018198) (lf 3359063) (lf 1433771))) (node (node (lf 113810124955787) (lf 101167352135830) (lf 123710025212065) (lf 131951999451166)) (node (lf 119309428072601) (lf 106115557171361) (lf 1958095) (lf 119309428072601)) (node (lf 123708011454621) (lf 122609573945487) (lf 3211543) (lf 123708011454621)) (node (lf 8707709976289488486540) (lf 53332287348821) (lf 3424615) (lf 8707709976289488486540))) (node (node (lf 10403111059) (lf 101717107875993) (lf 1071984270166999206) (lf 136352327729216)) (node (lf 10671579283) (lf 12027736550504451858438) (lf 16443531475) (lf 10671579283)) (node (lf 96218610196615) (lf 132506252353743) (lf 3162411) (lf 96218610196615)) (node (lf 62126769446957) (lf 136903762043081) (lf 3252619) (lf 62126769446957))))) (node (node (node (node (lf 1138823) (lf 132503030849705) (lf 136903762026649) (lf 3506553)) (node (lf 14161436819) (lf 136901614280857) (lf 62129454243913) (lf 136353267253326)) (node (lf 121506840682651) (lf 127008023044231) (lf 16376414386) (lf 121506840682651)) (node (lf 100617059360903) (lf 1080987069898670284) (lf 3506479) (lf 100617059360903))) (node (node (lf 92919001325703) (lf 12282388627) (lf 1810525) (lf 1966192)) (node (lf 87421443301523) (lf 12617859226) (lf 1117024664621220008) (lf 87421443301523)) (node (lf 122606218076311) (lf 14027399305) (lf 1693419988130136120) (lf 122606218076311)) (node (lf 15637815465) (lf 14832836821) (lf 3547567) (lf 15637815465))) (node (node (lf 13624500363) (lf 12685058197) (lf 14967038111) (lf 117658213859356)) (node (lf 6715326495144419672198) (lf 106115557138589) (lf 16175177901) (lf 6715326495144419672198)) (node (lf 53328528777241) (lf 13758980237) (lf 3162371) (lf 53328528777241)) (node (lf 7315234859) (lf 122609976631495) (lf 3391835) (lf 7315234859))) (node (node (lf 927828394254614662) (lf 35737953558569) (lf 1013430876934635680) (lf 113261912113206)) (node (lf 7969822190145161576584) (lf 106115221553312) (lf 1974385) (lf 7969822190145161576584)) (node (lf 1008911880453079192) (lf 8781650092566125265038) (lf 3359007) (lf 1008911880453079192)) (node (lf 1360112928808026126) (lf 66526426882121) (lf 3342697) (lf 1360112928808026126)))) (node (node (node (lf 2617434119) (lf 1080961229026328744) (lf 136903761928345) (lf 3416479)) (node (lf 99516071190675) (lf 136901614182553) (lf 13282196222757367775272) (lf 136353804124246)) (node (lf 8117414157133615939732) (lf 1035945575462789254) (lf 204517015191604) (lf 8117414157133615939732)) (node (lf 1035927981128999046) (lf 5839167571) (lf 3359031) (lf 1035927981128999046))) (node (node (lf 109962438189190) (lf 4094074931) (lf 15101305045) (lf 100065759117336)) (node (lf 100615985504407) (lf 35738221977629) (lf 15906660523) (lf 100615985504407)) (node (lf 999887088878043286) (lf 8560262142083443769480) (lf 136905573990584) (lf 999887088878043286)) (node (lf 8560118009301034123400) (lf 14832803989) (lf 3342661) (lf 8560118009301034123400))) (node (node (lf 25840603750411) (lf 11437233557518980268054) (lf 1585320401323098192) (lf 136349911810076)) (node (lf 7896026205551489900678) (lf 12684992669) (lf 16175177901) (lf 7896026205551489900678)) (node (lf 106113677910173) (lf 1695823) (lf 3326211) (lf 106113677910173)) (node (lf 12684992683) (lf 999917878962176198) (lf 3473761) (lf 12684992683))) (node (node (lf 3422724115) (lf 66524816023605) (lf 1892455) (lf 131953610063926)) (node (lf 1946378259) (lf 1745101) (lf 1657386792259289136) (lf 1946378259)) (node (lf 1482921) (lf 53331750412361) (lf 3490079) (lf 1482921)) (node (lf 1071953480082866318) (lf 66526963769369) (lf 3441009) (lf 1071953480082866318)))) (node (node (node (lf 13355786375) (lf 1466419) (lf 9150593986187708924056) (lf 1294366)) (node (lf 1237015) (lf 9150418326558640242840) (lf 128108608430249) (lf 131956831289446)) (node (lf 1288047087694594070) (lf 5436416009) (lf 2007253) (lf 1288047087694594070)) (node (lf 7046832169) (lf 117661972979858) (lf 3522871) (lf 7046832169))) (node (node (lf 2885902347) (lf 7852171285) (lf 15101304989) (lf 123155503644696)) (node (lf 118209782161559) (lf 12953559213) (lf 130857723248810) (lf 118209782161559)) (node (lf 1318945) (lf 13893214411) (lf 16443482301) (lf 1318945)) (node (lf 11611234443) (lf 1540279456911474758) (lf 3457359) (lf 11611234443))) (node (node (lf 43433863536647) (lf 1396146124410372118) (lf 12986944727638820388896) (lf 117658348077086)) (node (lf 84628054252200188107210760) (lf 1441187618913452064) (lf 16175194319) (lf 84628054252200188107210760)) (node (lf 123708011454623) (lf 1504246261309030414) (lf 3514795) (lf 123708011454623)) (node (lf 15906250925) (lf 999917878962077846) (lf 3162467) (lf 15906250925))) (node (node (lf 10134659219) (lf 136901614297269) (lf 1612345298024710182) (lf 123158187999296)) (node (lf 10671595675) (lf 56630687948871) (lf 1085498367919390896) (lf 10671595675)) (node (lf 30239724216359) (lf 132505178595533) (lf 3260709) (lf 30239724216359)) (node (lf 35737416622125) (lf 123709622509769) (lf 3539313) (lf 35737416622125)))) (node (node (node (lf 11208417415) (lf 12148170899) (lf 680011) (lf 1687630)) (node (lf 30238650327059) (lf 12685041819) (lf 136904835670185) (lf 30238650327059)) (node (lf 88521357615255) (lf 15638012103) (lf 16443416757) (lf 88521357615255)) (node (lf 11342766217) (lf 14564368595) (lf 3440961) (lf 11342766217))) (node (node (lf 11476787339) (lf 16443154611) (lf 15101321431) (lf 86871887822876)) (node (lf 100615985488007) (lf 1548469) (lf 1941613) (lf 100615985488007)) (node (lf 35736342749209) (lf 7315628109) (lf 16376365244) (lf 35736342749209)) (node (lf 11745452171) (lf 122610110882003) (lf 3424599) (lf 11745452171))) (node (node (lf 113811198697611) (lf 101167352037526) (lf 1013431976714764496) (lf 136350046027806)) (node (lf 6789122479188201341064) (lf 869298094524989600) (lf 1958063) (lf 6789122479188201341064)) (node (lf 123708011454617) (lf 122609439694991) (lf 3375385) (lf 123708011454617)) (node (lf 1433647) (lf 66526426882133) (lf 3457383) (lf 1433647))) (node (node (lf 12013723795) (lf 136901614297257) (lf 1071984270166769830) (lf 117661569302606)) (node (lf 10671579275) (lf 118211393167559) (lf 16443531443) (lf 10671579275)) (node (lf 127005338443943) (lf 132506252353741) (lf 3309867) (lf 127005338443943)) (node (lf 62126769446953) (lf 119311441666201) (lf 3375481) (lf 62126769446953))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 136904298930377) (lf 3539321)) (node (lf 15944596496403) (lf 106115288604825) (lf 66527500755017) (lf 123159664394326)) (node (lf 121506572230805) (lf 1035945575865450695) (lf 16376283314) (lf 121506572230805)) (node (lf 127005338427527) (lf 1080987069898670280) (lf 3522863) (lf 127005338427527))) (node (node (lf 110511187370119) (lf 1466515) (lf 6510321749) (lf 2031736)) (node (lf 100615582834835) (lf 103366039781530) (lf 16040960227) (lf 100615582834835)) (node (lf 122606218076303) (lf 15638143177) (lf 1693419987324829752) (lf 122606218076303)) (node (lf 12416524425) (lf 16443449557) (lf 3178821) (lf 12416524425))) (node (node (lf 112711552966797) (lf 16443220149) (lf 14966972575) (lf 123155772080156)) (node (lf 7895918115861830975622) (lf 12953559221) (lf 1941709) (lf 7895918115861830975622)) (node (lf 53330676293661) (lf 14832771277) (lf 3187075) (lf 53330676293661)) (node (lf 4094042157) (lf 122609976631447) (lf 3318163) (lf 4094042157))) (node (node (lf 927837190347636870) (lf 35737953558553) (lf 1859683) (lf 117659958689846)) (node (lf 7969822190145161560200) (lf 178126521466952) (lf 1657386792527921232) (lf 7969822190145161560200)) (node (lf 1008911880453062808) (lf 8781650092016033906830) (lf 3408159) (lf 1008911880453062808)) (node (lf 97318524510375) (lf 66526426882073) (lf 3244397) (lf 97318524510375)))) (node (node (node (lf 9597689991) (lf 1080969475564880044) (lf 9150593986187843240136) (lf 3383707)) (node (lf 117108525703317) (lf 7084382990303170461848) (lf 132506789404873) (lf 126458870415456)) (node (lf 8117414157133615939724) (lf 1646665) (lf 2040053) (lf 8117414157133615939724)) (node (lf 3288670247) (lf 5839151123) (lf 3424567) (lf 3288670247))) (node (node (lf 1138699) (lf 7852171315) (lf 123709890928797) (lf 105563317338136)) (node (lf 118208171548823) (lf 35738221912093) (lf 16040878251) (lf 118208171548823)) (node (lf 999887088878043278) (lf 1663051) (lf 136904768684216) (lf 999887088878043278)) (node (lf 1400875) (lf 16443416725) (lf 3342663) (lf 1400875))) (node (node (lf 43433863536651) (lf 1396146674501828646) (lf 1585320401323098144) (lf 100066161770526)) (node (lf 7896026205551422750854) (lf 1581121) (lf 15906480301) (lf 7896026205551422750854)) (node (lf 123705863954589) (lf 44535523139655) (lf 3350935) (lf 123705863954589)) (node (lf 15906218155) (lf 8191327264458147414166) (lf 3490145) (lf 15906218155))) (node (node (lf 1812127763) (lf 66524816023577) (lf 1612345848116297798) (lf 136351656640566)) (node (lf 2080595987) (lf 14228750536) (lf 132507057856689) (lf 2080595987)) (node (lf 1482925) (lf 62128917192783) (lf 3522847) (lf 1482925)) (node (lf 1071953480082833550) (lf 123709622509781) (lf 3457393) (lf 1071953480082833550)))) (node (node (node (lf 10134610055) (lf 168228769128466) (lf 761939) (lf 1425454)) (node (lf 30238650343447) (lf 9150449853405433495704) (lf 136905372803273) (lf 136354877866086)) (node (lf 1288047087694594062) (lf 7047159881) (lf 2007221) (lf 1288047087694594062)) (node (lf 7046897705) (lf 6241853525) (lf 3277117) (lf 7046897705))) (node (node (lf 10403029131) (lf 12416622771) (lf 14832803997) (lf 126454038577176)) (node (lf 100615985488019) (lf 12953559197) (lf 130857723052202) (lf 100615985488019)) (node (lf 18144022470681) (lf 13893197963) (lf 15906611389) (lf 18144022470681)) (node (lf 1417387) (lf 1540279456911474710) (lf 3490127) (lf 1417387))) (node (node (lf 43433863667727) (lf 101717107957911) (lf 123710025212121) (lf 123155906297886)) (node (lf 101715631349911) (lf 1441187618913386528) (lf 16175194287) (lf 101715631349911)) (node (lf 106113677893785) (lf 1504245711217672206) (lf 3547567) (lf 106113677893785)) (node (lf 15906349229) (lf 999917328870719638) (lf 3309923) (lf 15906349229))) (node (node (lf 10403094675) (lf 106115288719529) (lf 131407143526567) (lf 126456722931776)) (node (lf 10537361555) (lf 56630151012359) (lf 1085498367650955440) (lf 10537361555)) (node (lf 56628540203047) (lf 123709085573321) (lf 3309861) (lf 56628540203047)) (node (lf 35737416622121) (lf 136904298930391) (lf 3309941) (lf 35737416622121)))) (node (node (node (lf 13355901063) (lf 1482931) (lf 679963) (lf 1753174)) (node (lf 30238650327047) (lf 12013887643) (lf 1117024664621465800) (lf 30238650327047)) (node (lf 122606352326811) (lf 13490512009) (lf 2039929) (lf 122606352326811)) (node (lf 15637749927) (lf 14832804051) (lf 3473729) (lf 15637749927))) (node (node (lf 13624270987) (lf 12685090997) (lf 15101321423) (lf 100066027552796)) (node (lf 118208171532423) (lf 12684992669) (lf 200118431744044) (lf 118208171532423)) (node (lf 53328528793625) (lf 14027432139) (lf 15839494332) (lf 53328528793625)) (node (lf 1400971) (lf 119311441748119) (lf 3490135) (lf 1400971))) (node (node (lf 96217938911367) (lf 100617260679318) (lf 1013431976714764448) (lf 100067235512366)) (node (lf 7969714099905612644488) (lf 106115490054320) (lf 16040911055) (lf 7969714099905612644488)) (node (lf 864779649745649816) (lf 131405532684431) (lf 3424537) (lf 864779649745649816)) (node (lf 1360113478899417126) (lf 53332287348809) (lf 3506535) (lf 1360113478899417126))) (node (node (lf 14161207443) (lf 136901614297241) (lf 1071983720075411622) (lf 123159127523406)) (node (lf 711654513434574986) (lf 127008023060679) (lf 16443400371) (lf 711654513434574986)) (node (lf 100616656707719) (lf 132506252353737) (lf 3359023) (lf 100616656707719)) (node (lf 106114751783085) (lf 136903762043033) (lf 3424633) (lf 106114751783085))))) (node (node (node (node (lf 1204363) (lf 132504104607913) (lf 123709622395033) (lf 3187075)) (node (lf 46731190542357) (lf 136902151184553) (lf 66528037642313) (lf 126458199326806)) (node (lf 121508719763613) (lf 963883583378350214) (lf 15168323762) (lf 121508719763613)) (node (lf 819750800968704134) (lf 1080987069898653896) (lf 3309875) (lf 819750800968704134))) (node (node (lf 110512261111943) (lf 1482805) (lf 6510321741) (lf 85772107743256)) (node (lf 118207768879251) (lf 11946770586) (lf 16040960171) (lf 118207768879251)) (node (lf 122606218043535) (lf 14564270217) (lf 136905574121688) (lf 122606218043535)) (node (lf 15637881001) (lf 14564368533) (lf 3227973) (lf 15637881001))) (node (node (lf 112161729912970) (lf 16443154581) (lf 1008928926440472734) (lf 126454307012636)) (node (lf 7896026205551489900690) (lf 12953559213) (lf 1941677) (lf 7896026205551489900690)) (node (lf 53330676293657) (lf 15906513101) (lf 3195139) (lf 53330676293657)) (node (lf 7315365933) (lf 118211661586583) (lf 3375457) (lf 7315365933))) (node (node (lf 927837191354310794) (lf 66524816023607) (lf 2900067) (lf 123157516910646)) (node (lf 1269787) (lf 1679561) (lf 1657386792527921200) (lf 1269787)) (node (lf 160532187676712) (lf 1712209) (lf 3440927) (lf 160532187676712)) (node (lf 792729753094504590) (lf 66526963769429) (lf 3285391) (lf 792729753094504590)))) (node (node (node (lf 10134560903) (lf 1080969475564880040) (lf 8265118743802991411352) (lf 1245208)) (node (lf 954862087250813074) (lf 9150449853405433594024) (lf 132506789404841) (lf 131956428636256)) (node (lf 8117414157133615890572) (lf 5973286983) (lf 16712114389) (lf 8117414157133615890572)) (node (lf 3825541159) (lf 14430150867) (lf 3473719) (lf 3825541159))) (node (node (lf 1812062219) (lf 4094107701) (lf 15101305037) (lf 113259898847256)) (node (lf 100615582834823) (lf 1423171020843745308) (lf 15235375275) (lf 100615582834823)) (node (lf 999887088878010510) (lf 5302231115) (lf 16443613405) (lf 999887088878010510)) (node (lf 163830185680906) (lf 1761367) (lf 3359055) (lf 163830185680906))) (node (node (lf 25840603750407) (lf 1396146674501828630) (lf 1585320401323032608) (lf 105563719991326)) (node (lf 1253401) (lf 35738222010417) (lf 1974511) (lf 1253401)) (node (lf 106113677910169) (lf 1504246261309063238) (lf 3449251) (lf 106113677910169)) (node (lf 12685025453) (lf 999917878962176150) (lf 3514795) (lf 12685025453))) (node (node (lf 3422740499) (lf 106115288719541) (lf 1612345848116297766) (lf 113262583201856)) (node (lf 2080595979) (lf 1630279) (lf 1085498367919587536) (lf 2080595979)) (node (lf 12081004712) (lf 62128917192781) (lf 3178789) (lf 12081004712)) (node (lf 1071952929991475342) (lf 136903762043093) (lf 3482023) (lf 1071952929991475342)))) (node (node (node (lf 11208351879) (lf 12282405043) (lf 761931) (lf 1490998)) (node (lf 47830836387863) (lf 9150449853405299277976) (lf 136905372803241) (lf 136355548954736)) (node (lf 1288047087694561294) (lf 14027399367) (lf 16712114389) (lf 1288047087694561294)) (node (lf 11879653543) (lf 7852499029) (lf 3350935) (lf 11879653543))) (node (node (lf 11476770955) (lf 12685058227) (lf 14832738461) (lf 131951596797976)) (node (lf 118208171532435) (lf 1581245) (lf 129757540335786) (lf 118208171532435)) (node (lf 35736342749213) (lf 113263389532298) (lf 16376496348) (lf 35736342749213)) (node (lf 11745452171) (lf 1540279456911376406) (lf 3539279) (lf 11745452171))) (node (node (lf 96217938911371) (lf 101167352135846) (lf 123710025212113) (lf 126454441230366)) (node (lf 101715631349909) (lf 1441187618644951072) (lf 1958119) (lf 101715631349909)) (node (lf 123705863938201) (lf 131405666967751) (lf 3383707) (lf 123705863938201)) (node (lf 15906218125) (lf 1777753) (lf 3359079) (lf 15906218125))) (node (node (lf 12013707411) (lf 106115288719513) (lf 1071984270166999238) (lf 131954281152576)) (node (lf 10537361547) (lf 12027664488512367419398) (lf 1085497268139327664) (lf 10537361547)) (node (lf 100617059377319) (lf 132505178595529) (lf 3326245) (lf 100617059377319)) (node (lf 62126769446959) (lf 123709622509721) (lf 3342709) (lf 62126769446959)))) (node (node (node (lf 13356032135) (lf 12282388627) (lf 614427) (lf 1835104)) (node (lf 47832447049751) (lf 12617924778) (lf 1080992019110232232) (lf 47832447049751)) (node (lf 88521357582479) (lf 14564335817) (lf 1693419988130267224) (lf 88521357582479)) (node (lf 12416589993) (lf 16443416787) (lf 3506497) (lf 12416589993))) (node (node (lf 11476885643) (lf 12416622741) (lf 15101321375) (lf 105563585773596)) (node (lf 118209782210711) (lf 1548461) (lf 1974509) (lf 118209782210711)) (node (lf 53330676293663) (lf 14832738507) (lf 1958111) (lf 53330676293663)) (node (lf 3288703019) (lf 122610110881991) (lf 3539287) (lf 3288703019))) (node (node (lf 113810124955783) (lf 1515577) (lf 1013431976714698912) (lf 131953073193006)) (node (lf 7969822190145161576596) (lf 106115490054304) (lf 16040911023) (lf 7969822190145161576596)) (node (lf 1008894837821505688) (lf 8781650092566125297862) (lf 3522841) (lf 1008894837821505688)) (node (lf 1360113478899417102) (lf 66526963769431) (lf 3539303) (lf 1360113478899417102))) (node (node (lf 12013756563) (lf 106115288703129) (lf 1908841) (lf 126457662455886)) (node (lf 1286173) (lf 118210990497927) (lf 15235440819) (lf 1286173)) (node (lf 127005875314855) (lf 1008921229322191048) (lf 3440943) (lf 127005875314855)) (node (lf 132503030849709) (lf 136904298930389) (lf 3449251) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a6630a81f70c31 0xbb234dc36d069d 0x1a64275469d863e 0x175e30685d68d3f) (w 0x18342b146a18b32 0x44c352c5990d47 0x1aa62ff857e8d4f 0x1aae34684810d21)) (q (w 0x1204356c3eb0c69 0x1ac630685988d5f 0x1a5c34783eb0c6d 0x14842a886008d67) (w 0x15542d046018bb6 0x1ad61f5860e8b43 0x1ade2ec85ff0acd 0x1ab634a86ad0d19))) (q (q (w 0x15ac16b85530b3d 0x1aee07382a08d73 0x166c35ec5ff0bf9 0xb5c360c5210d7f) (w 0x1b1635a86248d87 0x1b1e2fe85ff0bd5 0xbb2364c46908ed 0x18342be46cb87f6)) (q (w 0x17f42ff85c88d9b 0x148c367c4510bfb 0x1ec00a80088da3 0x1b5635185c68da7) (w 0x18342fd46d7822e 0x1b6e30685c68db3 0x1b7629186bf05ad 0x96236fc5510bb5)))) (q (q (q (w 0x15f2370c25d0332 0x1b642c546b18d62 0x1806300846e8db3 0x1a72251c19d0945) (w 0x15b234ec363067a 0x17e42f2456d8aaa 0x12f617284bd0b4e 0x7722d3c1b903dd)) (q (w 0x6b415145e582ea 0x15f408a81df01ce 0x17a22b1c5570ac6 0x7dc16b45f98d9a) (w 0x1b9621486488dc7 0x1b9e2c085ef0ad1 0x7bc374c1970315 0x2c41e946eb83d6))) (q (q (w 0x1a7634e83648ddb 0x187a34fc4810d3d 0x89400446ef827e 0x1bce05f81308de3) (w 0xf4a37ac2670499 0x12d237bc317063e 0x45237cc1eb007a 0xaa435d46fb8dce)) (q (w 0x16642b482d3022a 0x15f42c085570aa2 0x4f404a81168aaf 0x72c0e685388afb) (w 0x1bf625f84ee8d77 0x45a37fc50d0a09 0x5ba380c2d50d4a 0x101c230470384fe))))) (q (q (q (q (w 0x1c1e056812e8e0b 0x167c384c5cf0b99 0x16ca386c44f0e17 0x81c17145b38bde) (w 0x1c3e1be84608bdf 0x160c2dac5cf0b69 0x1c4e162816e8e23 0x113a2a7c54f0b19)) (q (w 0x3dc00447158daa 0x170238cc0f50e2f 0x15342d545c18c1a 0xbb238dc57705ca) (w 0x1184217842b06ea 0xdc422f471d88ba 0x101c20082ed085e 0xbb238fc43d0e3a))) (q (q (w 0xb82390c42f0856 0x1c8e163853d03a6 0x1b2a392c2850e05 0x15442c046cb87e2) (w 0x1c9e2ce81e10b03 0x162a394c37105d9 0x1b64128472b8c1a 0x1cbe35f85228e5b)) (q (w 0x944398c72b0b31 0x9442a985908e67 0x17fc2dd47358ad6 0xedc39bc5670b77) (w 0x1cee30685b88e73 0x153c2b3473d8bf6 0x1d062bf81e08e7f 0xb822aac5550b09)))) (q (q (q (w 0x1a2a2c2c2c703fa 0x1d0e338866504ce 0x199c33283df0cd9 0x1d1e39d85c68e8b) (w 0x5ba3a4c5530ad5 0x99c348474b833a 0x5ba3a6c6670ce6 0x164096474f8402)) (q (w 0x7f40b7475181f6 0x7842a985828ea7 0x169417245538ad6 0x59c2a685768ad7) (w 0x15de01c81ee8a9b 0x3e43aac0a30255 0x1d66286852a8eaf 0x1d4a3adc4eb0ced))) (q (q (w 0x14443a547538402 0xa7a3a5c52b0a5a 0xa9a3aec2a1007e 0x1b342e3475f8076) (w 0xb523b1c1e10ec3 0x6dc00447658e16 0x1da607c80088ecf 0x6e40f4476b81f6)) (q (w 0x1dbe0dc84b48edb 0x12ca3b8c03f0011 0x1c9c16a477388d2 0x1dde21e85408eeb) (w 0x171c3bcc60d0b5d 0x1df61be87208ef7 0x149a2e1c60b0b85 0x16cc2b4477f8a1a)))))) (q (q (q (q (q (w 0x1636354858c8f03 0x1aa6163820505c1 0x90c1d581090121 0x1e0e39c81168213) (w 0x11c2084c0730211 0x1ae408b47858902 0x6dc2bb82a28f0f 0x41404845778a7e)) (q (w 0x242082c0750756 0x3a432242398472 0x78437381168f13 0x13c419084a08f17) (w 0x85c14f478d89e6 0x87c12c478f8562 0xc9427a4791814a 0x15442f64793863e))) (q (q (w 0x72c0ea84b48f2b 0xba417583868f2f 0xa540b582908f33 0x5a40b682928523) (w 0x1e6e2fc84e6852b 0x1e7605681490255 0x1e7e0b4816d051d 0xa7a3d0c21f0541)) (q (w 0x114a3d1c1ad0426 0x2dc00444538bfa 0x8f415047a5817a 0x7240b747a7846a) (w 0x1eae0cf816e8f53 0x1eb60f681ef0362 0x15bc3d7c6070a85 0x14823d8c1670002)))) (q (q (q (w 0xfac29147b388fe 0x1ede1d380908f6b 0xb523dcc3270055 0x1ac416a47bb8b32) (w 0x150c00047bd83be 0xc5c18545438a8a 0x2ec05a80088a8b 0x1f0600e83628f7f)) (q (w 0x1f0e12886d90a49 0x15161b2854506c1 0x1f1613282670c71 0x221bbc37705d9) (w 0x9a429147c780f2 0x114c13487b48f93 0x5d4239445387d6 0x1f2e02f812e8f6b))) (q (q (w 0x12e23e6c5510b1d 0xdfa3e7c03f0082 0x1f4627884f30642 0x1f4e01d803d0971) (w 0x12ca3eac4810a49 0x15442ce47d7897e 0x1f6628485368aa3 0x7aa3edc3a90871)) (q (w 0x15442f647dd8372 0x14ea2f6c2d70aa3 0x14da3efc5090552 0x99c32747e1897e) (w 0x1f9602e80088fc7 0x93a3cdc79b03bd 0x1fa616987e78e62 0x1fae36580a70799))))) (q (q (q (q (w 0x7aa3ecc4bb0fb1 0x7aa3f6c1cb039e 0x1f342ed47ef832e 0x2a405180088bb7) (w 0x1fc625d853c8f9b 0x77a246c48d09dd 0x5d412645f98bf2 0x1fd6163816e8fe7)) (q (w 0x14ea3fbc37908b5 0x7dc31147f9856e 0x1ff634c86228ff7 0xc223ffc2690cf1) (w 0x20061ea83cf0632 0xbb22ecc5ff0bb1 0x1cb4290480385f6 0x20161d182ec8e5b))) (q (q (w 0x13bc27981a30941 0xfb41f982ec900f 0x202e18083d49013 0xbb2406c40505d9) (w 0xf94291480f873a 0x83c0b4820c9023 0x83e10982a6841b 0x204e23885db04a1)) (q (w 0x149c29581a7093d 0x205e0d1852c902b 0x1ca240cc1bb03dd 0x17e4274472986ea) (w 0x206e0cc81888bf3 0x207e12e881d84b2 0x20861ba8371101d 0xd5e23083570795)))) (q (q (q (w 0x208e171823d05c1 0x20960b5816d0416 0xb9400087af0b49 0xb7c0cf82928b4b) (w 0xdf417647af85c2 0x209e232850286fb 0x1172414c22104b9 0xbac2088461068a)) (q (w 0x884153482b85ce 0x20be15982a2905b 0xb7a38dc71b02cd 0x1172418c2e3039e) (w 0x14da419c45f063e 0x5d431a4835874a 0x1d963b2844c906f 0x5ba2f8c5cf0be1))) (q (q (w 0x1b2c37648398332 0x20ee1d485008ddb 0x20f601c80170011 0x1d5e21f81510ead) (w 0x149a41fc3e10899 0x14aa24dc49b07f2 0xf3a420c527034e 0x1dca421c3d50632)) (q (w 0x1cdc1da477389ae 0x30400448458226 0x1b5422648478172 0x141a425c1131093) (w 0xcc42d2484d8442 0x1cfc08b432f865e 0x7540b74331849e 0x1cbe39782d2909f))))))) (q (q (q (q (q (q (w 0xedc428c74708a1 0x1eae28887aa90a7 0xbb242ac15505bd 0x2032203c4070802) (w 0xdec1be480d87fe 0x8ec122829e86fb 0x45436a845090af 0xfac36785248dab)) (q (w 0x1fbc0f746cf8902 0xd8242cc4e10fdf 0x12c242dc0410072 0x173242ec333098a) (w 0x88428145f18be2 0x11443bd834e90bf 0x1cfe39f824e8ef7 0x44a430c28702dd))) (q (q (w 0x6f441647398e72 0xdae1b5845090c7 0xf42432c2c905bd 0xad442a48678612) (w 0x16ae2d582e490ab 0x162a434c27502dd 0x1b6e226858b8db6 0x16f2435c367089d)) (q (w 0x6f437845bd8b9e 0x1b1e36384e490db 0xf3a2c9c5a30b25 0xd7a437c3cb003a) (w 0xb7a1b0c3610032 0x3406e487182b6 0xf2a439c0a9025e 0xc2a43ac86f0612)))) (q (q (q (w 0x13a21afc35f06c2 0xfd440a436186da 0x21e61fa845a90ef 0x95c12c801b0311) (w 0x21ee04f81128313 0x116a1afc4d906bd 0x205243ec349068e 0x9ec0b7487f873e)) (q (w 0x16a42e285f49103 0x11b22fac2e50a16 0x67c12d48838902 0x11e400f8306910b) (w 0x128c23e488788ee 0x143429b44a388ee 0x222e0d1849e9113 0x112a24fc19d093d))) (q (q (w 0xb923a3c3b70e8e 0x105c34d42e58b52 0x1a6e20b83508b53 0xe2c197488d889e) (w 0xecc242800b071a 0x16e42368473069e 0x173c30685dd0b5e 0x112c3a385cd0b8e)) (q (w 0x27c127434f85e6 0xe3626788068717 0x12cc2588043066d 0x16be35f82d288db) (w 0x16e6289842b0a6d 0x13aa2e6c20502dd 0x1c8429b45cf86ce 0x183621e87f68bbb))))) (q (q (q (q (w 0xb5a3a3c2ef06a5 0x6c12b47f784ca 0x1dc11c488f84b2 0x1ff616687fc8473) (w 0x202a43cc43b10f1 0x15c40c480b8882 0x1c7621e871c9033 0x21a7c3df069d)) (q (w 0x152c00045498a92 0x62a380008a97 0x59a2a3c56f02cd 0x15cc0b3456f8ae2) (w 0x59e2ba81668ae3 0x15722b0c60b0ac1 0x168c2af455d8bfe 0x15ce30385d28abf))) (q (q (w 0x22bac6070af1 0x18242b740018c12 0x15c62f385708adf 0xb922a4c5c50a91) (w 0x165c2c442e58b8a 0x152e2cb854a8af3 0xb922c4c4db1031 0xc22172c3e307b6)) (q (w 0xd2427943db8032 0x1403e881e87c7 0xa8401f80fc8b2f 0xb542a884e88b47) (w 0x174e103816e8b8b 0x174a2c3c5490b0d 0x3a443d45d3840a 0x17fe26488068bcf)))) (q (q (q (w 0x141a303c39d1075 0x452304c503073e 0x13442a0460b8f02 0x20ee07982a09033) (w 0xe4a448c07d0725 0x1afc29248938106 0x7c423f889585ae 0x209a44bc4f309de)) (q (w 0x2d412c48278426 0xadc29e48998446 0x227604b88449137 0xb4a430c28110c1) (w 0x1c9416f489f8d4a 0x14ea451c7231143 0x2641da48a58582 0x22a625f846c914f))) (q (q (w 0x22ae16987df0a45 0x12262b785e10911 0xb8c16f81cf0415 0x178626c85408adf) (w 0x8f40b748ad887a 0xb5c2a884ea915f 0x20e04185969163 0xf522cbc2450a79)) (q (w 0xcfc25848b38032 0x5ba45bc46d116b 0x152c2d648b98a2a 0x10d421b82ec9177) (w 0x20d61d18834917b 0x13ba45fc27902dd 0x13c2460c31b062e 0xf4a461c4f30642)))))) (q (q (q (q (q (w 0x135c36448c5815a 0x231e23484b08d93 0xe3c28048c989ae 0xbf423d48cb8a26) (w 0x233e28a8502919b 0x1bf2468c07d0011 0x15342f146fd899e 0x234e385844c8bc7)) (q (w 0xc6c23c48d585a6 0xadc15148d788fa 0x231c19f846c91b3 0xbfc17648c788d2) (w 0x230646083ca91b7 0x1bf246ec7150225 0x230446fc31f064a 0x14e2460c4cf097e))) (q (q (w 0x3dc15148e189f2 0x11b2472c1bd11c7 0x1fc12c48e191c2 0x23a61be845e91cf) (w 0xb7c071810901c9 0x23ae0da82a28213 0xfb422e48ed8566 0x1c3a477c43b11d2)) (q (w 0x8f441c48f191be 0x23ce11082569073 0x1cc04848f582e2 0x5ba47bc0e301ca) (w 0x1f7c16948f9857e 0x23ee15d88f88fbf 0x150247ec2ff07a5 0xfbc17648ff89ae)))) (q (q (q (w 0xc6444343f987f2 0x100c176490188ee 0x133c2a049038816 0x203e4078874920b) (w 0x5ba483c4c109dd 0x131417649098516 0x131c15f853c9217 0x243e15d853a921b)) (q (w 0x1e8400449118a32 0x244e10f825c8f43 0x125c278819f0a59 0x5ba48ac4bf099e) (w 0x72410449178a32 0x246e1be86fc9233 0x13d210bc21702dd 0xdf4483491d86ce))) (q (q (w 0x247e420816e920f 0xa82490c0950225 0x87428249238442 0xb0421c49258a22) (w 0x249e28688890a72 0x140a494c4cb0a71 0xb72449c5011126 0x8840c4492b8566)) (q (w 0x15ce2b98546925b 0x145e17485171029 0x229a497c4c70a71 0xc8429348a787c2) (w 0x8ec12282a09263 0x17f62fe844c9267 0x10e2389c2c70e25 0x7ec2a6493585d2))))) (q (q (q (q (w 0x39c08a41f983f2 0x24e604f8116926f 0x24ee1da841d0225 0x24f61c880b9079d) (w 0xd7a1b9c37306ed 0xbb21afc2e70666 0xdde25f88df106a 0x24fe17382eb0819)) (q (w 0x25061b280410259 0x11424a1c225054d 0xa2c29649458be2 0x25262f884ea928f) (w 0xa82462c6cb1189 0x2d4095494b8de2 0x117c2028720929b 0x254198440588c2))) (q (q (w 0x254628a853a929f 0x11ba4a9c4cb10c1 0x13ec25b495588ca 0x256623484a292af) (w 0x4c23a6c74d0a41 0xb0431e495b817a 0x9b4336495d8852 0x25861f5862a92bf)) (q (w 0xf4a4b1c1b9054d 0x12e23a3c7790e8e 0xe6c34e496588d2 0x202c18083d30d3b) (w 0x19763ee865c8603 0x23523eec1bd054d 0x77a405c3eb04da 0xf9c38d49678d62)))) (q (q (q (w 0x200e40183d28e37 0x25a6218842d05d9 0x59e0f981f502cd 0x25ae1d2839b0a01) (w 0x25aa4b6c1b90545 0xe6c1c9496f88d2 0x21640c581ee92e3 0x25ce0bd816e90b3)) (q (w 0x11e23c1c0970f05 0xe6c448497582f6 0x25e610e829e92ef 0x12e42598341066d) (w 0x25f613f82de92f7 0x89415042c38586 0x7dc240889492ff 0x73c0e9853c912b))) (q (q (w 0x260e0bd81e89303 0x2616151807f053d 0x13a24c3c0e90229 0x5c43e149898976) (w 0x262e23b847d08fe 0x1e324c6c5db08e5 0x77a4c7c16903fe 0xcf41bf49918aaa)) (q (w 0x1cce39982d69327 0x1ec24cac1cd02dd 0x99439947b18382 0x250602c89408e67) (w 0x11dc23e819d030d 0x2666355868e932f 0x11f24cdc2fd132d 0x2dc095499d8606)))))))) (q (q (q (q (q (q (q (w 0x267e1a48438816f 0x151a4d0c53b0a72 0x7dc3fb45478aea 0x1ac635881dc8aeb) (w 0xf4a3fbc2051255 0x9324d1c3250636 0x5ba4d2c5990e56 0xb6414644938926)) (q (w 0xb662958841047a 0xa8425384fd0a71 0x6423e49a78546 0xbf41e949a9802e) (w 0x26b600e847c9357 0x26be00180070191 0x1ca24d8c1750d19 0x10b622e8461085a))) (q (q (w 0x4024d9c4cd0a79 0x13ba042c0eb010a 0x131c0b740eb892a 0xcfc14c84b6936b) (w 0x26de26285370a72 0x140c4db83f91125 0x14e24dbc96b0a1a 0x8d40b784c7057e)) (q (w 0x140c4db852b1082 0xd0425c49b78a1a 0x7dc3cd43418966 0x26e602a86128f37) (w 0x26c433349bb8c36 0x26f617987829363 0x18524dfc09f0769 0x1e5427347f38fe6)))) (q (q (q (w 0x270e04f83309383 0x19ba4e2c36d06a1 0x1394273836d03ee 0x19bc02a864e938f) (w 0x7ac41e81e89393 0x1d1e3a385c6907b 0x1f2a3f2c0570fc9 0x3ec15147cb888a)) (q (w 0xa8c4c2883c9397 0x9724e7c1b1139b 0x7a2057c183015e 0x36409749d189aa) (w 0x17f62fe852293a7 0xaa4eac8d7060d 0x11a423e49d7863a 0x19d4179867093b3))) (q (q (w 0x2776234847893b7 0x7a24efc23d053d 0x11ba4f0c19f0332 0xe741c949e38bae) (w 0x110c29d850513cb 0x27a601280dc93cf 0x263a4f5c07f04b9 0x12ca4c7c4cb09aa)) (q (w 0x1fb415149ed898e 0x8d44ef49ef8362 0x67c0cc81e693bf 0x10fc0a8812e83cf) (w 0x130e261878c93e3 0x27ce13c827102dd 0x13d24fac26f02dd 0x12fc27849f786fa))))) (q (q (q (q (w 0x110c07c80b693f3 0x27ee26d897a816f 0x27d24fec7a702dd 0xec15149f584ea) (w 0xa824ffc0fb025a 0x1ea2369c12d0da6 0x143429c4a01833e 0x281617986629407)) (q (w 0x36a369c9ff0da5 0xb7a3dbc0e30f6e 0xaec14f4a078562 0x3e405181289413) (w 0x27ee0dc89fa9417 0x12e22d3c4db0b4d 0x6e44f04a0d8372 0x284614382e2941f))) (q (q (w 0x30a509c43b0725 0x7b2437c3cf10de 0x10e250ac0150036 0xea445e83450e42) (w 0x74c26d89ce942f 0xc9424f4a1983aa 0xe1224fc5290a56 0xdfa1c1c38305ce)) (q (w 0xfc150438585d6 0x286e11d824510ae 0x139a50ec36d089d 0x28860fb8a1f8902) (w 0x1f82511c2b705b9 0x12322cbc4bf0b2e 0x285c29e448d89a2 0x13442504a178a72)))) (q (q (q (w 0x14e2250c4f309ee 0x288a512c5190576 0xb040ae4a27850e 0x28ae1be845a9453) (w 0x28b619283190d91 0x782248c49108f1 0x108c29e47118e22 0x28c626e8540945f)) (q (w 0x28ce33683e50c55 0x28d61ef83e50c65 0x28d431c83e10d21 0x1a141f58630946b) (w 0x28de1f586288d0b 0x28e6100827505c5 0x27ae05a89eb1299 0x1a1651a86850d15))) (q (q (w 0xc6e1e5831b10e9 0x24aa51ac7ed02dd 0xec0f44a3b83fa 0x28fe26d8540947b) (w 0x7b237cc1bb0df1 0x101c3874a3d947a 0xde44dd4a4185ce 0x1bce3b586f29487)) (q (w 0x1502490c1351241 0x1bbc3094a4589be 0x291e0dc88568ddf 0x198a3f8c7f109d1) (w 0x1ca2524c66b06da 0x11821f6c45f07da 0x1543314a4b9012 0x43c01a8046949b)))))) (q (q (q (q (q (w 0xdb422840478216 0xb9c175840e949f 0x25de1de897694a3 0x18623b7c4db0edd) (w 0x55416146ef8dde 0x260e26f89828587 0xd5a4fcc4cf13f1 0x11144a043578882)) (q (w 0x1be626d86f89283 0x231242cc4e110b1 0x5a426148c58886 0x241e26789068987) (w 0x19e033800300d1 0x1a606380050195 0x1bca063c4cf0985 0x135c46340cb8886))) (q (q (w 0x1bce0a3880a8987 0xc02405c4d712b1 0x5445943018882 0x231e14a82dc9167) (w 0xcda4acc2f308e1 0x9cc4404a53867a 0x2d4473894c9103 0x117c4028460816b)) (q (w 0x181c44948e79056 0x21960a58864929b 0x11f2245c5e30915 0xcd42a245e393aa) (w 0x1e407e45458006 0x295607a800893ab 0x96252bc0790541 0x10ec2a04a598166)))) (q (q (q (w 0x2976265853c94b7 0x23ca52fc1cd053d 0xb72496c92d032e 0x796158878f03ca) (w 0x3f22b8c5710b29 0x16564c282a30082 0x27323c7c4810a41 0x27323a9c21d0ea6)) (q (w 0xa7a530c1b909b6 0x8844474a638442 0x5f410b825894cb 0x113432a4a678036) (w 0xf5418c880494d3 0x6d45314a6b879e 0xb7a537c2b314db 0x1e412c4a7182be))) (q (q (w 0x29d626d84b894e7 0x29de2d384db0fa5 0x194253cc17f0bc5 0x11042a04a7b85e6) (w 0x11740d0810894fb 0x1f0a53fc15b05c6 0x1f0e13483e50132 0xa8226ec4dd0eed)) (q (w 0x1c9c16847778576 0x2a0e0d889849503 0x13c427a84c906fd 0x19fc0ba8662950b) (w 0x14a429884f0950f 0x2a2e10382dc9513 0x185c546c1750c41 0x14e42768528951f))))) (q (q (q (q (w 0x814545891705ba 0x14a2276c71305ba 0x13b424b89178a1a 0xa7a4a9c95309db) (w 0x133c3eb4a8b856e 0x13b643084ec8faf 0x280a430c2b70a71 0x13b64a984ed058e)) (q (w 0x18c604f80950c61 0x183a409c1751025 0x25c33249538286 0x18d2318c6310c56) (w 0x187a332c175012a 0x1d840ef4a91827a 0x2a4e0ba878a8ec3 0x1a522a9c553130d))) (q (q (w 0x1b5a54ac66d02ea 0x94254bca1d00aa 0x17b45104a99813e 0x65c0f745ed83ee) (w 0x11bc28488269443 0x153c2ec85210dea 0x87446748278d7a 0x27b60da89ec9537)) (q (w 0xb522edc5db08dd 0x4ec1694a9d83ee 0x295c0044a9f84ca 0x96400d82451436) (w 0x2a8611d824104ae 0x1e2a551c0550cf9 0x15e42fb4aa580aa 0x1fec34c86768af3)))) (q (q (q (w 0x2a9e21884068d33 0x5bc10b81e504ad 0x79616e8a3b0402 0x1412484c2831211) (w 0x1f9c2ba4a3b8442 0x1ec1e747e784ca 0xd4e17983529553 0x156a382c1510e09)) (q (w 0x2a4094455b8d46 0x1b4c0954aab80ba 0x7e60fc85f68da7 0xe4a018c031035d) (w 0xc40f045f78106 0xfa41b5403183ba 0xfa60ca848a86d7 0x12f2245c0f10ea9))) (q (q (w 0x26a42f1433b8676 0x11a40bd8490897b 0xccc25a417b89b6 0x28c07881288923) (w 0x141c30483928147 0x150e04e854281e3 0xaa1b8c371080d 0x123c4fc47558652)) (q (w 0x1c3638682d69353 0x132c29e88c31179 0x113c25d8a2e955b 0x167c3ca870909d2) (w 0x14243d94a2f8b3a 0x36c00887b88f67 0x1ee611e824301be 0x5ba557c4c51205))))))) (q (q (q (q (q (q (w 0x12544fb4ab18b2e 0x23a41ff845c93ef 0x2ace286853a87ff 0x1b3a438c27f10e1) (w 0x111433d4ab586da 0x2ae62638a02956f 0xb7a2a1c09b0a85 0x10c44064abb8502)) (q (w 0x26da55ec45f08c2 0x12c2a44abf88d2 0x144c29d4ac1809e 0x12fc26784f29587) (w 0x2b1e3188652958b 0x77a564c72108b9 0x11a42f14acb8dce 0x7240e984b48bc7))) (q (q (w 0x90411e8538959b 0x9641ce8890959f 0x224610c85150a0a 0x222a568c0a50011) (w 0x222e3ac8917064a 0x245c55983251179 0x8644674ad38eb2 0x2b5624c82ec919f)) (q (w 0x45c0b8809304b5 0x2b6613382d295af 0x18f256dc2670cd5 0x161c10a4add84ce) (w 0x1b5e36b84508b0f 0x78a471c1b711c5 0xa8a373c1170dce 0x7b256fc1d5039a)))) (q (q (q (w 0x125c3354ae180c2 0x1c42c34ae382de 0x27c39f887a80e3 0x1cfe1eb87648b0f) (w 0x2112157c571055d 0xbcc3da4571882a 0x2b960408970908b 0x184227fc4ff136d)) (q (w 0x21ec30b4ae781d2 0x2bae2f3861095d3 0x1134576c3df0c49 0x186c1b6862295df) (w 0x212e074884a95e3 0xa822c5c58b049d 0x1fa2579c1070206 0x103a3f4c2650132))) (q (q (w 0x14a41d18af5864a 0x29343264af78a56 0x1f144af862a949b 0x1f143ff862c92bf) (w 0x18c404c86288f8b 0x15408b47ff875e 0xb040818ab295f3 0x2bf6145875895f7)) (q (w 0x14aa57fc1b502de 0x582580c5190506 0x2bfa57dc44515f6 0x2bfe16082a31602) (w 0x2aca581c50d1125 0xb0457f840b117a 0x2acc4cf8a0295ff 0x12462628490933f))))) (q (q (q (q (w 0x111457d8aff02c1 0x2bfe222861295f7 0x179e2f384291091 0xaba424c50d123d) (w 0x1d74004491f831e 0x165425a4b05911e 0x2c1e29f81b5098e 0x150c2b54b09888a)) (q (w 0x93c20c86da8a87 0x27c1ef82670b0e 0x4cc30b86250ad7 0x2bec30986190426) (w 0xf7c2f346db888a 0x2c2e25f869695f7 0x12d2586c4bf0c45 0x88436d4b0f866a))) (q (q (w 0x3d425580f08db7 0xb0429e82a1053e 0x1c2588c44115e6 0x1af443d8523045a) (w 0x16642cd804b0d46 0x27c0fb86e30f0e 0xab42a64b1384ce 0xb5413182610b56)) (q (w 0xab60fb86e306de 0x1e1c2b5804f1625 0x27c13383df03ee 0x111458881608a9b) (w 0xafc52f456b8db6 0x14fc0de8b0e8b57 0x297e15f8b088db7 0x2a8615d8aa10a71)))) (q (q (q (w 0x212a587c9f304b1 0x108c2fe484b8852 0x2c4629c853d0a12 0x110430e856b0c3d) (w 0x23ae15f88ea8ad7 0x2c4e1d7856b088d 0x8740b78aaf1081 0x2c5e56f8b158a1a)) (q (w 0x5bc19f89031081 0x2224286853f096a 0x28965128a030532 0x6b43b0c761089d) (w 0x2c6629e82a30846 0x289658b88eb1449 0x1e5416a84e90ced 0x11442e885cb0b42))) (q (q (w 0x14a424b8af10d32 0x5bc420828b07ae 0xaa430a84bb0a62 0x1a6416a875a9637) (w 0x125c2d0879515e2 0x14a42e885cb08fe 0x108c1eb80d9089a 0x1434444884902de)) (q (w 0xafc58d86150266 0x289415087770552 0x2c4c08e856b0266 0xafc52e40d98c3e) (w 0x188c34f86208eb7 0x1a6425181dd152a 0x384250801315e2 0xd142aa87950de2)))))) (q (q (q (q (q (w 0x17442e582e7127e 0x13ec57782390872 0x7240d984230752 0xa8429e8539035a) (w 0xafc3cf8adf0546 0x18541d7853f02d2 0x2bbc21486108947 0x1dde2718b0c8d3f)) (q (w 0xb5c2748adb1615 0x17442e585a10f2a 0x1ddc57886990d3e 0x185a3bbc6150976) (w 0x29763128a2584ce 0x1a7c2e885a105ae 0x221a56dc6150d32 0xb9c1a28807091e))) (q (q (w 0x8ec21c816f09f6 0xa8429e85390752 0x297416948078a7e 0x168440382a9110f) (w 0x1ddc56d869f0ba2 0x187c2518619075e 0x111c0a4811d0242 0x3641d7856b0266)) (q (w 0xdb451786e281b3 0x11fc48e44a383ee 0xd860fb83608eef 0x248a403c22104b1) (w 0x9e4138816f057e 0x111c08e8121100e 0x36606c83af0ad6 0x28722f6c5ed0cfd)))) (q (q (q (w 0x2422f8c3610be2 0x287203ac075075a 0x12e21d6c36d1292 0x187225cc59509f6) (w 0x7dc1d648078886 0x252608a8612923b 0x185457886990ec1 0x28be01c80fc8ec3)) (q (w 0x1b8a56dc0e90c91 0x2c2e50e8aef8e16 0x185457886990e19 0xa8c2b689368e1b) (w 0x1d8422781ad0ba2 0xda438d476195e2 0x36430e42ab8556 0x138c5868a028e37))) (q (q (w 0x8bc0e0891e9627 0x184c5898760923f 0x2aca58dc6151376 0xb0458d84230582) (w 0x4cc38d844302c2 0x1ecc29c4b1b8ad6 0x113c1b38b0d0dfa 0x138e27185d10c0a)) (q (w 0x5bc24788cd1509 0x5c40ba8621155a 0xabc113822b0dea 0xb4c0f881f303ea) (w 0x138c2d0859305ae 0x14fc30b862504ce 0x1d8430c82c101fe 0x26ec30986150582))))) (q (q (q (q (w 0x2c32113c615088e 0x14f431282670946 0x1a6a251c6170846 0x128c30c44e38b6e) (w 0x584160861b044e 0x2c6c40386150266 0x166206cc0d90ad6 0x36430f44a38ac6)) (q (w 0x11fc4a3816e81b3 0xb542ce879509d6 0xb5a2b1c36d03ee 0xaac22644a38946) (w 0x7d4169836b089e 0x128c2cc85c703e6 0x45421482670d46 0x19243358adb0d2e))) (q (q (w 0x163437a42ab80aa 0x108c22745b783c6 0x6b40b881e28c0b 0x88453188290aae) (w 0x155c12f8a588aaf 0x26ec2abc0b30442 0x184c16086150886 0x58406c81330886)) (q (w 0x18642b5871b0886 0x15ae2b6898681b3 0x8842ab82bf161d 0x85c58745578166) (w 0x5d438883528d37 0x1c46580816e86a7 0x1a02104c1a30411 0x230c4c9471b958a)))) (q (q (q (w 0x14fc25f84b5158a 0x201e220861a8ec3 0x280a466c2211609 0x2b4c141828b136a) (w 0x153458642838582 0xf7c13382c11622 0x4fc30e86170c4a 0x9c4536816e8a9b)) (q (w 0x23324a3c2c104f2 0x153416089470f22 0x5ba2a6c6150506 0x188c5808a5f122a) (w 0xf741ec8599055a 0x179c35188dd07ae 0x27c57580e90852 0x4fc30a86170c22))) (q (q (w 0x1842156c61d0a9a 0x185c30e862515f6 0x153409f861b055a 0x1d644b88a3a855b) (w 0xf6613e87910a1a 0x24c1108a5f161d 0xf6431283df1096 0x186c09f861d0c22)) (q (w 0x2a62156c54d055a 0x10642b843d98e62 0x1d64201899e87bb 0x1d9412f82a90a9b) (w 0x17442d081f70dc6 0xf6416b4571889a 0x1cec49d43d9827e 0x179e2e885c70ada))))))))) (q (q (q (q (q (q (q (q (w 0xf762f383dd0899 0xa8a2f3ca650011 0x1407e47318366 0xe9c11c48dd8006) (w 0x1cc21d3c0e301b6 0x23943784731857a 0xd2c22349158542 0x14b2156c111055a)) (q (w 0x824277493b892e 0x26ca104c53f09e6 0x8224a3c2cb086e 0x201c156420986ce) (w 0x242415f8ab89327 0x97c3ac49098eb2 0xff409f82a90946 0x5d4050499f80aa))) (q (q (w 0x42d6855905f2 0x1d941aa830f0a96 0x3b420c841f0016 0x1de408a81e101de) (w 0x1c042cc86a30d9a 0x4fc067899f05aa 0x630a8055075e 0x13d456f84970e21)) (q (w 0x7c434c853f09e6 0x249a050c3fd01ce 0x145c0b782e7098e 0x143455f8841102a) (w 0x1e8c0f140cf9602 0x15a42a78581049a 0xaa458940ed8ace 0xc3e1fe875885f3)))) (q (q (q (w 0x45420c886b0141 0x16642cf86a30e12 0xbe4187825f05a6 0xff409f8001019e) (w 0x18544c98055055a 0x289425140018c4a 0x4fc30a80550552 0x1744271844e8143)) (q (w 0x1a4c23f89dc85f3 0x1af40b881750a42 0x3b629f856701da 0x5d434984691339) (w 0x6b400485b702e2 0x45407382a312fe 0x2394118822b01da 0x14fc15580ff055e))) (q (q (w 0xaa402a851d027e 0xbe43bb852081db 0x14fc2b3856d0d7a 0x142458685388557) (w 0x89c308430f8552 0xaac4c381150832 0x147409f8111061e 0xb3c22080ed00aa)) (q (w 0x7c40fb81f303ea 0x185415688070142 0x45a050c6170002 0xb4c2cc86a30a86) (w 0x106422683e7027e 0x4541b5836901de 0x1684351870905f2 0x99c16985990b3e))))) (q (q (q (q (w 0x28430b8055027e 0x18541568001100e 0x2861108b0e8003 0x2076c2c10c21) (w 0x185440380550aae 0x2962000c2ad027e 0x187a0fac2710432 0x11a453c40018002)) (q (w 0xcdc25a42278a7e 0x14fc4a381b5098e 0x12ac14f42ab8882 0x69c0cc8478855b) (w 0x2a443642f98a7e 0x4a40548914861f 0x14fc25e436981e6 0x107e29f897a86d7))) (q (q (w 0x1c34251c1450c21 0x2b7c079854d04be 0x282c4f38b151252 0x280c286844501b2) (w 0xa8225ecab30846 0x280c25e8125162e 0x37225ec0010c26 0x5bc21c80230746)) (q (w 0x14ec2638349020a 0x107c00484fb0a72 0x87409180f301f6 0x111414f82a3130a) (w 0x10e449f80dc8a2f 0x240b7853d0046 0x145428980750956 0x48c14e89e701e2)))) (q (q (q (w 0x1d628b81b5037a 0x1d4150830f0251 0x12f428b8a0b06d2 0x1d606c80010c26) (w 0x14e429d84ab1299 0xdac1ef86868253 0x4a428484fb0a46 0x99c2db817102ea)) (q (w 0x15fc10986bd0c4a 0x12409281df0542 0x111428b81ad00ea 0x406c86150c26) (w 0x77a03ac617097a 0x29b4050430f9376 0x430980ab0143 0x110c309407580ea))) (q (q (w 0x1d6000807506d3 0x25621b5c28b1275 0xf7c29244bd82ea 0x145e25e869504ce) (w 0x2b1425f8321142d 0x7c43fe854393f2 0xdac0b7407580ea 0x152e56e864a86d7)) (q (w 0x155e33182670d05 0xf5c1ef8afd0cb5 0x18ec0a284290eca 0x1566222865302de) (w 0x24240a283d70ae1 0x21122b8c6810c82 0x119432385c70bae 0xdb44db8abf0896)))))) (q (q (q (q (q (w 0xf5c3b281450c92 0x14da2b8c571019e 0x108c067850d155e 0x1cfc2b140cf8ae2) (w 0x18f44ae81450ac7 0x15c6154866b0cc6 0x190c0a284290ac5 0x15c4067867b0d12)) (q (w 0xaa415d82bf0ab2 0xf7c3b240cf8582 0x158e3208683028a 0xf7c168870b0895) (w 0x1924325854b06da 0x1c2450e86968ae3 0xb543b2859f07be 0x158e2b18571028a))) (q (q (w 0x1e5429187d906c1 0xb442cd859d0d7a 0x192c320854b07be 0x158c21186e50852) (w 0x5142148b0a8a97 0x19ec34486430e86 0xaa42ac80cf0a96 0x33e15f82c10576)) (q (w 0x10a43b283d706d5 0xaec15480ed028a 0x1c2434f40ed857e 0x18440a282d50b3e) (w 0x8221b5c2c10552 0x167c384844f097e 0x1d0c214814505a2 0x33c076836b0c86)))) (q (q (q (w 0xb0415480010c2a 0xf7c46a40cf857e 0x125c1458a8881db 0x8260f8816f0a7e) (w 0x155c214814501d9 0x145a076c6410d06 0x185c4fc89a908fe 0x17242eb86bd02de)) (q (w 0x10a4576844d0b8e 0xafc0768611028a 0xb040f88613088a 0x82430e82a90576) (w 0xaec15f80cf0ffa 0x33e03a80010c2a 0x33e067800106d1 0x9e412d819b074d))) (q (q (w 0x184c055816f161e 0x415d82c1057e 0x6067807501b2 0x255203ac1450c81) (w 0x430f40cf88fe 0xa7c27d85388003 0x6000861881b3 0x27b2076c2c10c7d)) (q (w 0x12a406c42098a7e 0x84c12942d1895e 0xd021d3c29f06d7 0x4e431f44a990da) (w 0x152e214863e8a2f 0xa822acc1a30f51 0x173417045638fea 0x174c17045718fea))))) (q (q (q (q (w 0x14e428a85d28b5b 0x10a438a89868b6f 0x174e09c86108b9b 0x140a33dc56d1291) (w 0x184a343c237048a 0xb0c2d645d38ba6 0xac44be45ad856a 0x1c36055825a8d3f)) (q (w 0x1c4628a88910a75 0x96a302c6050a79 0x2cc30e4715832e 0x108c3f886e48e7f) (w 0x1a8c3ca85c7089e 0x55417047438ad2 0x6d43b04777856a 0x5ba3b0ca230e4a))) (q (q (w 0x113234fc14f0d3e 0x3841eb89910ba2 0x3f41738a570056 0x6b415088dd0872) (w 0x146c123823b0266 0x108c30f88571436 0x14f429c82df02de 0x26ec0f882b7097e)) (q (w 0x1d8410382050d3e 0xae000861510aa 0x77c2c187491291 0x814392802a8477) (w 0x1a7a015c0010ec2 0x2b32123c14f1062 0xb7410581b50b2a 0x14fc42a82470e26)))) (q (q (q (w 0x107a123c02b0002 0x3ec28dcacd05a2 0xacc47681b505c2 0x1a7e29f814f0d3e) (w 0x1ddc39281b50a35 0x91c389853f11ca 0x2c1c381451b8002 0x91c34f87130a36)) (q (w 0xadc16f42478002 0x41238285029e 0x1a7e15b80008a37 0x2c640d684bb0bf1) (w 0x4540738adb11b2 0x26ec57886130e86 0xb7c09988550c3e 0x146c34f82dd03e2))) (q (q (w 0x18540158247050a 0xccc3ed402b8002 0x74c566853d0a72 0x91e29f82dd0416) (w 0x14e228dc1550b59 0xadc25f8b091172 0x146e000802b0a36 0x1c9456682d10411)) (q (w 0xadc29f88550eee 0x2c2439282468413 0xac28d82b70412 0x21542a642098002) (w 0x2bb41ee4247856e 0x11142e98617013e 0x1104123861d15fe 0x4104828510aa))))))) (q (q (q (q (q (q (w 0x3f2015c61f0056 0x2332104c2a10eba 0xac13b8791056e 0x2bdc29d40018002) (w 0x18dc0a386768057 0x4fc09e862c848f 0x4fc0a3862885a3 0x25c1f083dc8a37)) (q (w 0x18b41688671012f 0x11240ed80010c9e 0x25c30e43dd8882 0x76c000860f0882) (w 0x183a2a6c6130892 0x29bc0b745ad827a 0xb7c0cf826f0bf3 0xb242a6813305c2))) (q (q (w 0x9bc13a85f88a9b 0x112415b8a710d3f 0x11240ed80010a9a 0x4f409c86268a9b) (w 0x18a40a1863a8e07 0x15341ee41438e06 0x1536179869287bb 0x1c0e31783eb0d05)) (q (w 0x11240ed800114e1 0x1f42389c2b70d3e 0x14fc4a384cb040a 0x15b456b81e08e87) (w 0x2bc430247618aaa 0xb24224874303a6 0x1b16362844c8c0b 0x5bc36284230b2d)))) (q (q (q (w 0x76c000820b09da 0xb742e886050892 0x262435946058592 0xf5c211852d0a7a) (w 0x68c5788451089e 0x17442f98605040e 0xb740f889bb0ec2 0x11240ed80010d3e)) (q (w 0x42d687130592 0x1864309844903b6 0xb1438843dd87ba 0x17e622185f904de) (w 0xb7c16e81210e29 0x4862fc82b704ea 0x18622fcc9530c21 0x184a090c3dd0242))) (q (q (w 0x1544c343dd8b5a 0x1c0c1b686b28b5b 0x1126224844d089e 0xa8a227c2750bdd) (w 0x5441445ef81e6 0x1a7e02a89bc8c0b 0x1b5a388c4ad1099 0x24ba36bc05506da)) (q (w 0xc642094713858e 0x127a18cc3cf07aa 0x65c16e449f8a1a 0x179a0c4c2570312) (w 0x21340b7808304ea 0xfc53784ad119e 0xadc53182210542 0x96c0cb82168e2b))))) (q (q (q (q (w 0x82a3a1ca2304b2 0x22406d476183a6 0x1bee37d81de8eef 0x1de630783e10c39) (w 0x259234cc1db0d31 0x9243ff479189ae 0x1cc607b87308f47 0x28a382c43f0e09)) (q (w 0x1ec52b40a38292 0x151626c854480f7 0x1ee23ecc28514fd 0x1cc415547b982d6) (w 0x1cc617489f68557 0x212a383c4430e0d 0x4e42e647db8272 0xe1617483848273))) (q (q (w 0x15022e6c26f140d 0x21a43a147158e2a 0x1fc61f2860e8e87 0x18923faca7b0cad) (w 0xe0447347f18fe2 0x261438b47ff9056 0x101c2304717905e 0x183c09a8610900f)) (q (w 0x117420088e89057 0x5dc26d876c9097 0x174e2e9861e90d3 0x15ba435c4db0965) (w 0x28fc38a4891832e 0x22e6389816e8e2b 0xbda415c82b0c25 0x80417142f79176)))) (q (q (q (w 0x113c2e685709177 0x15c647f8714889f 0x964150875d0f8d 0x14141d283188e2b) (w 0xe4449e82230172 0xe9613688948633 0x1f1e168851b0c9d 0x27aa40fc221103d)) (q (w 0x244a05ac0b51036 0x15c430c481b903a 0x5dc0f388f2903b 0xaec15f803902de) (w 0x8840db8a63054e 0x2254136860e83cf 0x1ad440e86150c42 0x1b4e07986d28d6b))) (q (q (w 0x1f1c31388cd8582 0x1ad40998145028e 0x1ef235ac81d0ae2 0xa843dec1ad0552) (w 0x2b4440f48cf854e 0x218e35a886311ab 0x44c228836d0ca1 0x16642cf86a30e12)) (q (w 0x298c15482d50a8a 0x207c0fb80930166 0x185407d8039007e 0x218c07386b5103a) (w 0x207a2a2c6b511aa 0x15141ef86b50e7e 0x3ec07b863a8a8b 0x1da452a863a8d6b)))))) (q (q (q (q (q (w 0x51409f88630d6a 0x1516311881d0a8a 0x2bba358c6b105a9 0x251427546b584da) (w 0x145e28b864e8e7f 0x180240ec38f0a09 0x28fc2a2460188ca 0x51409f863a8a8b)) (q (w 0x4fc32841458a2e 0x4fc32b45178cde 0xb043d048638cea 0x15162a286248f43) (w 0x206a184c3170611 0x17fc176481b843e 0x235624c816e8bff 0x11a473c9db0cdd))) (q (q (w 0x204283404782c6 0x24142a2416380fe 0x244e0a3860e91db 0xf4a497c4a30c31) (w 0x13142ee493b803e 0x144c40e493f85ce 0x25161c88506903b 0x7dc39342238446)) (q (w 0x3ec3af47278dc6 0x2b1a065c0cb0442 0x3543ac475f8f46 0x1e8e0ba86f481ab) (w 0x18424a4c3e50c5d 0x1e8c349494d8282 0x2a43e547a38cd6 0xf3617f83cc8f97)))) (q (q (q (w 0x2232fc7a30cbd 0x54c22e49538f96 0x25664b4845c92ab 0xf2a42cc1b710b1) (w 0x8fc0484965862e 0x183a4bdc0dd01c6 0x1f14330494d929a 0x19d4549866092fb)) (q (w 0x18424c4c64f1392 0x2a4432a4991826e 0x19f24c9c3dd0c66 0x4ec31945178a2e) (w 0x193a4cfc673133b 0x4d631f862d026a 0x1a9a4d4c13b0c4d 0x1502353ca9f012a))) (q (q (w 0x244c30f49b58886 0xf8e1a283e29227 0x26f61a283490719 0xf8e19f8acd07c5) (w 0x11224f3c1f105c1 0x19f4328862f027a 0xbd617a832e93d7 0x2a5a197c27d14b1)) (q (w 0x2af24fbc13d012a 0x205c5084a0782b2 0x4dc4d44817850e 0x282e1008a109353) (w 0x5bc45dc2851175 0x1c1418b88c49423 0x1bb617f86ec8e0b 0x19cc32281370ca9))))) (q (q (q (q (w 0x1cd40894145828a 0x22405380dc918b 0x12fc26788c28113 0xd2446584389187) (w 0x17fa50dc4c308d2 0xb9c49a45ff899e 0x19441b68658926b 0x23f606088fc944b)) (q (w 0x2b3a52bc9130c31 0x26dc1468541094a 0x15444e34a5f817e 0x6c4cb49c78dc6) (w 0x11a417e88d707a6 0x230417648d789ae 0x230625f84cf11c2 0x1964470c8830cad))) (q (q (w 0x16dc4614a718cb6 0xe1421c45b7897e 0x16dc45e4a79871a 0xfcc39045b78592) (w 0x1d603a866e87e7 0x29ee49a8a1b1379 0x91a53fc95f05ad 0x112c03a8a8586da)) (q (w 0x50431d4075889a 0x4d609a89a90c52 0x203a0a0c94d0c31 0x18ee21d89bd1012) (w 0x203e414893b103d 0x248249dc1ad0df5 0x192c32d866d01d2 0x261c32849218c72)))) (q (q (q (w 0x32c00449a98c82 0x26f6554886e8197 0x29524a5c8e31295 0x2a265318923007e) (w 0x1e7607984430f39 0x2a4615a814b0da5 0x252a540c95f1501 0x11f24a5c8e314aa)) (q (w 0x61626f8303030a 0x18bc0a388d30ae9 0x19f433786810cc6 0x1bbc4dd823a91a7) (w 0x25457c423b8d32 0x19ac32c863714ab 0x2a7e0aa82929527 0x256a548c4431521))) (q (q (w 0xaa44e6495b81e6 0x1dba554c2d303e2 0x209a556c349067e 0xe8c43a482784ce) (w 0x1544a74aaf873a 0xe741d48a3a9573 0x24083807a957b 0x3cc4ad812d0262)) (q (w 0x1a4c0ba866a820f 0xf8a563c1f712b7 0x209c2f543e3899e 0x2b4624081f709d6) (w 0x1d1a46bca2d11ad 0xdb454b8a1d0126 0x1cd639a8af88e8f 0x166a56bc9bd0a0d)))))))) (q (q (q (q (q (q (q (w 0x2543ed455d8aba 0x2b7e317870315bb 0x1692575ca3d0de1 0x14c026806f07ce) (w 0x1bd41288485089a 0x1cac413870903c2 0x16642cd859f0d9a 0x136133817505ae)) (q (w 0x10bc52288d705d9 0x11a450d88cb0876 0xafc46a891a80a7 0x10ec31d88c10576) (w 0x166a037c42b085e 0x2a1c37183e7904e 0x121633f84810cc6 0x4cc2f585cf08c1))) (q (q (w 0x7dc5438485104e 0x1a0433f83f30902 0x19bc34185570cc6 0x120441345a58876) (w 0x18840ba86250b9f 0x1ff416b859b0c46 0x17ae30a87050f8a 0x16b632385ad0cad)) (q (w 0x1a8c2d681750b9d 0x99c37185990b36 0x2a5402a85528b5b 0x7dc2d6864b0cb6) (w 0x1c8430a85eb0c46 0x28fc30a85a5085e 0x1be029806f0876 0x18622a9c0950e69)))) (q (q (q (w 0x2532037c61700de 0x1c844c886130e0a 0x1be0378619085e 0x1a0c2ab84850d01) (w 0x1a3c34c804c890b 0xce421186970d26 0x5d4413404d890a 0x1a34355859b0b4b)) (q (w 0x16b61338b0b0dc6 0x1214211804d0c4a 0x19ac240891c809b 0x19b42f5c6670cd2) (w 0x185453d8485009a 0x108c5578a3f0872 0x136037893500a6 0xe1625f83850719))) (q (q (w 0x1240f886b91351 0x18ee0dc85a703d2 0x18ec0b885db0de9 0x84c1c286810902) (w 0x10e4303881d08ca 0x194456f8001155a 0x19042ab86630cfe 0x14fc49a867d0d06)) (q (w 0x29ec53c43858886 0xb5a2edc935097e 0xf6c1e846079552 0x93c0b880930b4e) (w 0x181c2cc872b0dea 0x84c31281b904ce 0x10e41ce881d0746 0xf6e29f8935155a))))) (q (q (q (q (w 0x19643598add0c6d 0x1a4231dc6490d1e 0x1f1431d85ad1616 0x108c1ed86150002) (w 0x7c432e43db8886 0x4e41d6804900aa 0x19ac326836d0902 0x19b431e86670cd2)) (q (w 0x110c1c285db07b6 0x14c211804d0a7e 0x128c30f404d80de 0x13630c806f009a) (w 0x41a037c4810759 0x150443689a71166 0x3cc15182a111ca 0x26343d141078582))) (q (q (w 0xa942ea821308ce 0xb40de80f70a92 0x1bb41e9800905de 0x29ac31b839107f6) (w 0x24c04a809d0136 0x1a4c32c81750e6a 0xb621182670b5a 0x7dc50e80550ec5)) (q (w 0x1a5c3488a950cb6 0xe1401685ea870b 0x185446b8485020e 0x10dc21188c1147e) (w 0xb0445e8433086a 0x4fc32d402d809a 0x4fc32643db8d22 0x173c3a044a38cce)))) (q (q (q (w 0x19540ba81f700aa 0x2b422a4c68d0d1e 0x218c512865902ea 0x185446b8549027e) (w 0xf6c25188c1147e 0xb409986d30a2e 0xb0421a8437117a 0x1bba016c04d0866)) (q (w 0x18b21edc1330da6 0x27244fb874707f6 0x230408386770c9e 0xb0421a84370846) (w 0x22f421986730cde 0xb43308a3f0c2a 0x10cc16083db009a 0x15b4549402d809a))) (q (q (w 0x5d42a941078ba2 0x146c4ce865487b7 0x1c2408a8a688947 0x29fc2cc859f0d46) (w 0xcac02483d707f6 0x6841c186ef03de 0x8740b781970346 0xbfc25f81f101ce)) (q (w 0x1dbc4e682a3053e 0x145e16081b91296 0x11a43648a9b0925 0x7c4399449385fa) (w 0x194431788c3012a 0x12163318485150e 0x29fc2cc86cd061d 0x230c25a81f1035a)))))) (q (q (q (q (q (w 0x112228dc53f097e 0xe142a485ad020e 0x199c585866a820f 0x257c242851b020e) (w 0x185400084930946 0x239415583370a2e 0x14fc21984370846 0xb0401688bd0886)) (q (w 0x1eba016c619009a 0x54c382804d904a 0x168c545410785ce 0x13ec4304385856e) (w 0x121625684a51516 0x124e19886650499 0x288c0f88a8d03c1 0x153c2c0849304be))) (q (q (w 0x184c08a85670ad2 0xe1407382130c2e 0x20ac56b8391134e 0x26ec2a08485056e) (w 0x12da249ca3f0c2a 0x82c3b081b50b2a 0x124c0ad87d905c2 0xadc39083f3020e)) (q (w 0x12144828a3f00a6 0x185a083c02d0a82 0x187c3078af108a6 0xadc3d781330c4a) (w 0x53c4504453920a 0xe12229c2b708a6 0x1952249c39109fa 0x1c242268645130e)))) (q (q (q (w 0x26ec0ef85830e92 0x288c16f81f10266 0x21d41eb84130e4a 0x6b40da84530926) (w 0xd2419f8509096e 0x232c49a84391342 0x18542428a9b020e 0xadc2118053147e)) (q (w 0x1c5a083c02d0a82 0x1bb417087250392 0x114e15b815510aa 0x171c28f86c51331) (w 0x2a542b386a30d7a 0x24c30986e715f2 0x140453583d70a12 0x186c4dd81ad137a))) (q (q (w 0x40c46c82a1134e 0x185454d87af0266 0x135c51f8905090a 0x10cc54888bd08a6) (w 0x108c2a08107086e 0x1eba083c02d056e 0x285c1c6445382be 0x1d4c545438d897e)) (q (w 0x121629f82b70372 0x23741c8807b10cd 0x207415083850826 0x12ac4304493856e) (w 0x87422944a389f6 0x24d422182b70926 0x14c24280010876 0x114e083843b005a))))) (q (q (q (q (w 0x2a2c4e6821d0e9d 0x2b3a242c2b70372 0x1ebc249ca9b0956 0xadc5458af305be) (w 0xcac0ce80208a2f 0x14bc28083bb078a 0xe0c03384a308da 0xbfc013810311b2)) (q (w 0x874378816f0f5e 0x10dc221843b0a2e 0xadc47285b7117a 0x14fc22982ab090a) (w 0x1214000802d020e 0x14fc21d84530556 0x222a013c02d020e 0x2374152402d833e))) (q (q (w 0x297c50180c30956 0x13fc20280d505b2 0xc6c19089a30722 0x1c843ac85271082) (w 0x26dc029850d07ea 0xeb433b40d5804e 0x1a6430f85f90eca 0x108c23f83d711a6)) (q (w 0x5d44898774820f 0x1a6433386730d1a 0x17e43b286188557 0x25dc09780490556) (w 0x59434c83d70a0a 0x19d42c987f285b3 0x1d43b285d10cc2 0x4b402482ab0bf2)))) (q (q (q (w 0x59416c82130536 0xf5c15486150d32 0x2414083891704be 0xaa451f86150846) (w 0xafc0b7884107fa 0x24d455789a10576 0x9c28680d500a6 0x133c24b84ee820f)) (q (w 0x18fc2b5864e82cb 0xaac03a87650ba2 0x5140b286991376 0x21041eb83fd020e) (w 0xaec15f834502de 0x268421c82a90a6a 0x185406a8935155e 0x14c2868423147e))) (q (q (w 0xeec37f4075804e 0x12d40b782991082 0x14d415d82bf067e 0x14fc28689a10872) (w 0xafc49440d58876 0x2494420881502de 0x24d406a839d0746 0x143402980750876)) (q (w 0xa0445c4053804e 0xd241fc87591082 0x9c286805310c2 0x12ac4ef816e80a7) (w 0x2b4c24d89b7098e 0x249c16088bd0a1a 0x14c21b84350866 0x23f43b84027804e))))))) (q (q (q (q (q (q (w 0x1c841f9892314c6 0x14e111885f0a66 0x1a0431786b513d5 0x298a03ac66f0d06) (w 0x2a7201fc923007e 0x1a0408980d58d4a 0x227a083c66f0ca2 0x196431b8af904da)) (q (w 0xd3427541658d2e 0x195c53884810842 0x175c3ca8af90cb6 0x16642ce86a30b82) (w 0x5960b281f7153a 0x1084441808705e9 0x170c2ec8101010a 0x2be42b285670ac2))) (q (q (w 0x19dc33a864f0c5a 0x41c0b286790c7e 0x28ec30a81350712 0x39c06580930166) (w 0x23f440782a90a66 0x298c416830d127a 0x1194256872107e6 0x14c52d88ff147e)) (q (w 0x14e01389050846 0x96400b89d30825 0x2fc414881f101e 0xaa438040858442) (w 0xfc0fb8055010f 0x24339868f0caa 0x203c04980c10a8a 0x185418c841300ea)))) (q (q (q (w 0xafc536403f810a 0x7d445f8a5880eb 0x2ab40428145007e 0x14c49a8a1b0872) (w 0x1d455e82210846 0x185201fc027120a 0x39c07981ad0476 0xb0451f892314c6)) (q (w 0x9c482803f0866 0x20a40be881e807f 0x2a840de816f108e 0xd2419f8aad096a) (w 0x1d455e8a1b0872 0x14e21d853f004e 0x2840be8493052d 0x298c0608a651052))) (q (q (w 0xfc02982c11512 0x3043a1403f804e 0x14c5798a890b9a 0x88415b8a6f0ae2) (w 0x96201fc027007e 0x1d4440875912ee 0xfc28682211476 0x26443094027804e)) (q (w 0x85c4ef8258807f 0x278412d405382de 0x14e29f805302ee 0x1932042c5bd076d) (w 0x14b2050c6310ebe 0x12540e985270f56 0x2102059c73101d6 0x1cdc1dc40c18a1e))))) (q (q (q (q (w 0x1c8440680b28197 0x10ac21784cf06fa 0x3ae00b818a8167 0x4060dc859514e9) (w 0x2712083c1710f15 0x2b2c08b41658f02 0xc00380c483eb 0x1b8c2ae80d08447)) (q (w 0x2c0c787b08477 0x7840ef806d0066 0x15b42aa8117022a 0x20c400400b845e) (w 0x2c16a4033800a 0x5ba005c5a105ae 0x41406e406d834e 0x3ec3ee408388ba))) (q (q (w 0x1af42cc88aa831f 0xb52140c5670d46 0x16640f082d7123e 0x1bec2b486a30b02) (w 0xa6e0fb8055022a 0xe5c119836f0be9 0x148c228844d090e 0x167c35e87090a4a)) (q (w 0x9b4371823b0b36 0x142c2bc82148477 0xaae0a7812a842b 0xb662b3854f1531) (w 0xbd60b782171411 0xa9a0c1c1830b4d 0x5ba10fc21f00f2 0xc360db89ef0fde)))) (q (q (q (w 0x248c12c81cb1071 0xc661108829105a 0x962090c1210ce5 0x238c080427184e2) (w 0x40621e843f13f6 0x17fa18dc7191229 0xbac1bd8907091e 0x2b5448d432185ce)) (q (w 0x3b607480ec8693 0xcda11ec23d0a75 0x264330434d867e 0x257c4be436f8c5a) (w 0xe5e04880dc86f7 0x14f21d6c70f1591 0x10cc0ae44219452 0xd463058350886f))) (q (q (w 0x199c31987890d4d 0x11142a044538ce6 0x19ca249c4d3090f 0x11b224ac5f91226) (w 0x14f2251c4b1067a 0x132c3eb83e30396 0x25409d87328397 0x143e4ef852a89d7)) (q (w 0x4ec35345178a32 0x146e21e861a8a33 0x130c215852f1125 0x130e234843b087a) (w 0x243447580410699 0x19ba28fc53f159a 0x3d407845278aae 0x1fb4343897281eb)))))) (q (q (q (q (q (w 0x107c080803d14ee 0x10f429f84690f22 0x29cc2f341018372 0xec41aa45498442) (w 0x141208cc5b50232 0x121211bc245046e 0x20c2122c53f121a 0x212a1aac44702b6)) (q (w 0x21521d8ca4112d2 0xeac0484485850a 0xba418f83968757 0x155e0ad8000872f) (w 0x7dc371805512cd 0x158604083928abb 0x1a1c15085070c12 0x3ac0f44565843a))) (q (q (w 0x7dc27540eb83d6 0x15ae481875889d7 0x22bcc1510e3d 0x74c50145a3887e) (w 0x6e426d86068b5b 0xaec42b85388b6b 0x64e0c984888b6f 0x1b0a1d8c1570761)) (q (w 0x13cc27781f108fe 0x16f625f8ace8913 0x278a2b0c39d0ac1 0xa7a2e0c59908ca) (w 0x1f5433445c38372 0x280416f45cf8cda 0x255c38945d585c2 0xb4433945db898e)))) (q (q (q (w 0x17ae0fb81dc85a3 0x17fe30782690c49 0x154654e855106c1 0x182656281a30df9) (w 0x17520a6c14d1065 0xa8c0a588650f4e 0x17420a5c0f30582 0x1540fb8a1d0016)) (q (w 0x10cc0ab845e8c17 0x6e426d87ee8c63 0x17be16085ee8c77 0x175203fc07f145d) (w 0x2012320c2df046a 0x191606d80df064e 0x233c14f80e71275 0xaa406a81148c8f))) (q (q (w 0x7dc467864701ce 0x191e160883a81ab 0x204a324c1bd1395 0x2543f3464b8902) (w 0x27c06589388cbb 0x1a1e578861e8197 0xc3a352c4db1419 0x4ec168430f8d32)) (q (w 0xb463e386330caa 0x1a9e21782bf1365 0x31235ac0550cad 0x21aa361c0010882) (w 0x223c38a46c58372 0x1bb615b86d38442 0x73429e8af302bd 0x158c2ea811d04ee))))) (q (q (q (q (w 0xacc14f827504de 0x57e376822113ea 0x9be29f8a7d004d 0x9c213bc443156d) (w 0xc441f442718432 0xfa60cc89fc8623 0xf842b1c099076d 0x121e27084868ddb)) (q (w 0xcf61b2833d06c5 0x1872171c89105c5 0x57c2b844e18fe2 0x57c28d857082bf) (w 0x1bee2f0861a8deb 0x1c1600f801d1051 0x1c4200bc0170c09 0x207a302c21f00fa))) (q (q (w 0xc640b184db08ea 0x884002860504ba 0x97603a816e82c7 0x1b8a23ac8f914c5) (w 0x19c01046058d82 0x1b0602a80d480cf 0x13d2387c9a50dc5 0xf7c22644d589aa)) (q (w 0x2e02a800a8e23 0x23ca24bc49709a9 0x64a26ac17d04f6 0x8c41cc850b03f2) (w 0xb4c16b80d1038a 0x8c6371861483f3 0x140201fc03f0c31 0x135c4ee450b8a1a)))) (q (q (q (w 0x122e0a4848a8e2b 0x25d20a6c43f0299 0x1440d471789be 0x1cde50c86c48e63) (w 0x2d2361c43d0d85 0x10ec52540b5800a 0xe5e19183968e83 0x25a2d6c1cf0b59)) (q (w 0xb344e34097827a 0xb3607d830c827b 0x8ea09fc13f0c15 0x136c0f5423b87d6) (w 0x1474476430d8372 0x1b0e22286c28c17 0xca3a1c4cf1151 0x15c16640338172))) (q (q (w 0xe6403582148173 0x1f24068824f045a 0x157c1f2809904d2 0x1cec2fd85bf0b26) (w 0x85624087c280d7 0x1fe4116c5610a09 0x17f2166c2b70542 0x59408b439987be)) (q (w 0x17f63f1864c82cb 0xb4c18a822b0325 0x1af42cc85210a46 0x159c35181f303ee) (w 0x15457c87871386 0x16843ef4193813e 0x293c1b685d10da2 0x1d1e47d853a83e7)))))))))) (q (q (q (q (q (w 0x8ac0e2818d055d 0x1664169818d85ae 0x161c462887b0d46 0x63412741c5813e) (w 0x159c351854f0b32 0x25428c8113118a 0x8ae28487f8831b 0x146616181550ba9)) (q (w 0x41a3a7c15908b9 0x41e12c82570126 0x15c40af84591135 0x8840f281888ea7) (w 0x26b412d4189856e 0x6240bf822708d2 0x1bd41a5816f04ea 0x15c40af843b0a7e))) (q (q (w 0x25420c4c753098e 0x11640c481e5858a 0x1e120afc15f0ae2 0x196c32c86570fea) (w 0x57c22741898ca6 0x28e417188f2844f 0x1734537816f04ea 0x18ea0afc22702be)) (q (w 0x13ba113c9fb0fa6 0x130425184f30ab2 0x42c09a425b8682 0x1f3c15142758266) (w 0x382171c53f083e 0x4c00c801f0f5a 0x2732009c0b107a2 0x6dc29f85770dd2)))) (q (q (q (w 0x107e15a87ae81c3 0x50e09987c70286 0x266a227c53f0951 0x113c0b782ed044e) (w 0x232c220853f13da 0xb044a5444f8442 0x1c5c0d189828947 0x2544c98af88953)) (q (w 0x19ca260c6550c66 0x97c13281f11256 0x153c2c0824b03c2 0x25426085670ad2) (w 0x19f4333863300aa 0x26ec2be424b8caa 0x2541b585910e92 0x11f40b884430882))) (q (q (w 0x183c11086170a7e 0x5c40c0816f0496 0x185429f830308fa 0x88422781850002) (w 0x1104221843b0426 0x16ac29e418586d2 0x6740b7824b857e 0x141c1e1847708fa)) (q (w 0x616137853f030a 0x141a1b5c4d502dd 0x2212112c391044a 0x1c031444f832e) (w 0x1dc4a24477800a 0x3a431e4077811e 0x1c61148070811f 0x2222114c25304a2))))) (q (q (q (q (w 0x1d3223ecab3109e 0x130634786910d56 0x1a5a26ac5fd0cb5 0x1566335867704ce) (w 0x15c632b878f0cb5 0x15f633f878f0d05 0x1b3a12dc25b0e85 0xeec42045ab84da)) (q (w 0x9bc286850b08fa 0x19e432e863888fb 0x17b2285c66d0d2e 0x27244a745cd8aa2) (w 0x197a2f6c6610c5a 0xb4c2e685990e56 0xda4229850b0bda 0x89c000861506f6))) (q (q (w 0x84c220853f04b6 0x61423e885f0a06 0x51415485370976 0x1fe4221853b0582) (w 0x20f2285c43b04de 0xa9c07e80391442 0x10ec11380008b9b 0x15f22f6c53f0882)) (q (w 0x1c2422486e50aba 0xb4c2cd859f0d7a 0x3b41b683508afb 0x15f433789c90cee) (w 0x114c12d84b1065a 0xdec28482a90a62 0x6b425940ed828a 0x1854104853101da)))) (q (q (q (w 0x14fc1c28369044e 0x894220843b0886 0x19da076c18508fa 0x19d433c862d156a) (w 0xa020a2c6730cde 0x454196c6970d66 0x18ba1a8c0550aba 0x5141a88663031a)) (q (w 0x50c4cf418d86f6 0x634113861486a3 0x5a42648046831b 0x19641f581f2808f) (w 0x194432a865b0c52 0x6361bd818d028a 0x6340a183510ca9 0x39c29e80ff008e))) (q (w 0xb0414f81ad0542 0x1abc363878e808f 0x50e31286d10d5a 0x50c34b86b30da1) (w 0x684033414395e2 0xc6c201032e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123160269013145),(5,130869134851607621483626527),(9,4827748340753580092719628842860679),(11,12282093703),(19,14832820430),(21,75264635291042613279785112),(22,1121528264047075497),(24,11143175519600959127590),(25,69521425950597086451187859),(31,105563720744993),(35,12455228950889157982340734963235192682737077882546164457472148),(38,614090802156015483349516943512),(41,8228072111825080369302),(51,510091144433862219463140638855),(52,963870386419859607),(53,12655011417952111296537),(54,128105521250476),(55,299615645461932318730632953888),(56,256733218118647814),(58,1499309),(59,8338896711796915372181),(61,12617703571),(63,806231205188165775),(65,4564091871487704361947860422541448),(66,1932092624492609558),(67,57124143269711187126960142),(68,65289927079803932852248712),(71,819740897712529435),(75,53332152672281),(80,963870386419859479),(81,716158662683549838),(87,824256600088977543),(89,136905372737757),(90,69521425806464304645660819),(91,118208238706835),(92,1071955679106031755),(96,136903694917801),(99,1117025214175510701),(101,26297162157928485549760526),(103,1612416774937829414),(106,53801368229771473083162638),(108,129757607329962),(112,69521462722474849254596742),(117,71939572589096243238879400),(118,40712191747669717884704380854107078808),(120,124259176693906),(122,1017931175476568219),(128,127008694329519),(130,121508115734677),(131,455617249380524399311005671438),(132,66801121396443998319747208),(140,8701861847966236941350088009269262),(144,8265145753304180457519),(148,134154781425835),(154,864778000343957537),(156,436893146400661518),(158,4178456185445957092522482012119072),(159,34155733486838174628306975),(160,105563586494497),(161,337599989490953371474626815483892193493024),(162,41210936217157393979016444960349552672),(165,12953313437),(166,1013430875927601309),(175,1581239),(177,16040517779),(178,279803768244540444497489870862),(179,1819489987075645487),(189,136904701239465),(193,100617059156103),(194,1040455773703561396),(196,7261716728910819203424703360581662),(198,510091145134888039907855614087),(199,11946680459),(201,164715941464694302614419720960129257177119),(226,215421213946507957385778397210),(229,132506319429805),(242,14765531317),(243,12282355851),(250,14508844018487257410486286),(252,3568500367457940497653939008669763439031427094),(260,846774597085003922),(262,131954281685166),(263,11409768499),(266,36574175471421784959795225),(267,100617327837352),(271,100616723685523),(273,963857191877664907),(274,15168364691),(275,1071980969953976489),(276,93693780333133499813937158),(277,14765531253),(278,1098999819476025499),(280,11806699895636045004832),(283,14094409909),(284,116560246309013),(285,299615645240427249915876548630),(286,134155184054453),(290,122610312028335),(291,8855301930079440609313),(293,14765408429),(301,1085498367248285876),(302,12282396840),(311,14967087319),(312,100617461899414),(314,544751652661596248284513599521),(315,122606217510990),(320,86748544669726013273866272),(321,16711393433),(328,1116998273120780440),(330,1116994424628682904),(333,279798327561721747412397293594),(341,8191223650876633850006),(342,130307363143858),(343,274748167525040156),(353,106115020071065),(358,134154781466802),(360,1008911880251703329),(364,10588822942266880737311),(369,1017936125158195370),(370,1824024375511933004),(378,100616858058920),(379,25994783138088232987738118),(380,1040455773703315625),(384,8781618566815152193671),(388,1035942827086372998),(390,11812593806),(391,91282754745906970233266218),(392,36271648864106050285371436),(396,12282183830),(397,12617752710),(400,1117025213840203945),(406,47691084980644489374822169543816183840),(407,1121514516997619865),(408,16926990841650492131688462),(413,490943492311810092),(414,8781650092016235233422),(416,130857051988138),(420,1085491219483164841),(422,121509860958346),(423,299612622962915841421137805391),(425,255041945181199821217651351566),(426,552185942653556839528954839193),(427,72241619729702993593491616),(431,8486502190685374505165),(432,111225344855148633803726895),(437,1121496924610199687),(439,7084369463005371957271),(440,1013429227197423769),(441,132505379938511),(443,16175014092),(445,1116998272919207993),(446,132506252378321),(449,131956429430990),(453,11437373169657520209951),(454,1117025214175707324),(459,517519691585273118271856623762),(460,36574286124867380379582496),(466,299615645461891771488432029721),(467,11437828095892047314966),(469,995394484165582994),(470,1085491220154351776),(472,1085491220153868441),(486,67103352950441143818174599),(492,240186664156269352916145717279),(493,255039526444008785631066185753),(494,86871619936289),(497,132505983885485),(499,97020761604570819439550502),(500,101716369662106),(502,68010268698602847581364384),(505,123709890961623),(508,136903762043084),(511,9187564039927511089312),(514,1121520017173250208),(515,123709622419609),(527,74960522079073559685341336),(528,8707854100272851959960),(534,8302034751047723122845),(539,8302030234250869194904),(548,871584749913088801011032358944),(551,100617193595030),(566,1071986468854546636),(570,100617394929832),(571,113260302065807),(574,1121520566996230324),(578,106114214764697),(579,13892968607),(580,4888650045273050160979254972973088),(581,999886538988003475),(582,1085497268072218825),(584,130855776919722),(585,16174932127),(586,1008911880117485601),(587,9187564030578574876841),(589,1121530462063894697),(591,1121528264047132839),(592,74962293209714411527602344),(593,11745337478),(596,1040455770481967273),(604,74055487948350270343463068),(606,108202698242195238399959087),(608,7626800101776549316084055187292256),(609,127008694329565),(618,9150449851754554531870),(622,15503990991),(624,136353804386393),(625,1945606171684102158),(629,34154552728566677006180377),(630,16712081601),(639,16711835827),(645,9003029044096023298217),(647,1121530462130839722),(651,136903694655658),(652,869298093652418713),(653,15101321294),(655,122609372373165),(659,9150512907648506642489),(673,16174776496),(674,74962256289212361784475745),(675,164380478373928),(676,101167351947402),(677,864776896872423488),(678,8855473044873370263623),(679,3449143),(680,279807093454649707523289243680),(681,195611453197918226425913270297),(682,3547439),(683,1004408831453962393),(684,9150666030035837517881),(685,2351385),(686,279798327561762288056119066655),(687,3547417),(688,121510397894811),(689,12617969311017995788313),(690,15168356533),(693,136902889373849),(694,3547423),(695,8855306451275415355552),(696,931005871429635980159749652510),(697,195166803951656),(698,96718234826095207838384153),(699,1004406082742042763),(700,123708950962329),(704,3481903),(706,106114617548960),(707,26296202859679909463449626),(708,96218408804491),(709,1589801458478759958),(710,2548015),(713,3547447),(714,914334089859023004),(715,16175038645),(720,3547457),(721,122607224742041),(722,127243907094936548807204911),(723,11745411214),(724,12322934001328429064262),(725,299615645461932312132623532057),(726,16711557293),(727,1697892797673570336),(729,3481935),(730,1441248092388524064),(731,15839174826),(732,15839535317),(733,3449175),(734,16174751925),(736,1445780281935847462),(737,12617924783),(738,34156139261156903793066016),(742,589313262355939992504590631058),(743,931005871429744064899861381174),(745,123155906789409),(746,869298094256513184),(747,3383655),(748,3449191),(749,909833239614824618),(750,134156258123976),(752,1818831),(753,8781690628261239111814),(754,11142297321521979711530),(755,101167351873674),(757,11142342363015744405542),(758,1017936125762019481),(759,11409809565),(760,279807093454708262015361998880),(762,526967340991578164),(763,8486466160789045043374),(764,85772108308513),(766,7084369466306188484638),(767,136349642858551),(768,68611004897670781668360230),(770,299616552525263421529146122272),(771,96722847007572817363796000),(772,16174940329),(773,8486502173637977514081),(774,1085491220020134095),(792,1013431975908974745),(797,11745435790),(800,869298094189404320),(802,66800678634040638034854036),(803,11946680477),(804,12617769099),(805,299615645461810701747874029590),(818,69518842685763405895426071),(829,1950145502217715726),(834,1117015867252736089),(835,131956429406289),(844,131954280636463),(845,824253301084332182),(846,71939277598836294445219982),(847,255042247670909137507758366745),(848,2941249),(849,3383583),(850,15168258223),(851,15101173933),(852,132504104575136),(853,9150621011627119288416),(854,9150621011629736509529),(855,69518842983037269615321177),(856,19647258394225192691089440),(857,9150666047626010296409),(858,8486213898727913283599),(859,2941215),(860,1292568830941724704),(861,16375980203),(862,3449209),(863,3088705),(864,53801368292831764477640735),(865,8228180197664971964550),(866,15839543471),(868,15571148998),(869,119311441690777),(870,3383599),(872,36574286124865180886564896),(873,12617973943),(874,29319698112917294823981070),(875,279803768576604364068803043350),(876,3088695),(877,129757339050123),(878,36574286084320138245832736),(879,3481959),(880,100617260703894),(881,11806425149669892284448),(883,14206428078128464511811598),(885,71939572589095693147291782),(886,12618009843414642122777),(887,123158188507169),(888,12013617286),(889,4464548965583463874585),(891,999917328803635350),(892,129754184671371),(893,1818702),(894,16175136976),(895,16711827634),(896,19647258394216945615552526),(897,9150512885652569923662),(898,13356163207),(899,968361891486441614),(900,3514721),(901,2892097),(902,828762947891486873),(903,279794095989347741577211330592),(904,12987052816778924843040),(905,16376144045),(906,15571148966),(908,10537361542),(909,936861984002801742),(910,123709555335328),(911,123708950970521),(912,15101305032),(913,120959232483488),(914,106115288629401),(915,34154552733070276633559054),(916,123709286916303),(917,3383607),(918,36574286156372784414244886),(919,36574286084320138514333728),(920,1035928531287326867),(921,19647073926779507122053142),(922,195611453197918226425913270294),(923,15168037037),(924,26599578080260235488083990),(925,3383639),(926,3088727),(927,34155991763778153507848224),(928,1013428127618662560),(929,132506319438028),(930,9150593984536427307062),(931,16376365224),(932,3514655),(933,1121515066820493479),(935,8302034753247350628509),(936,999912927468445835),(938,128104380047494),(939,123705729687699),(940,16711876792),(941,16175038637),(942,12617924747),(944,1080994214576505000),(946,29319845722916825407553568),(947,96218744242310),(948,87421577412742),(949,10671579270),(950,130853696299174),(951,15839346863),(953,15839584426),(954,19647258394225192422604814),(955,55616491367525793297227912),(956,117657945514073),(957,29319698112943136233275424),(958,132506252452049),(959,16712007896),(961,26599578080260235488075790),(962,13208413754460270542886),(963,19647110820264355939139598),(965,14508844000472858901004302),(966,74962293218737005958398120),(967,13872496542763753201720),(968,15503802538),(969,1085498366644265136),(970,3481969),(971,130855441244333),(972,131956429463761),(973,34156139369243293977493518),(974,118208171581593),(975,1116998273120780461),(976,824245053807476870),(978,118208171532426),(979,12416622746),(980,98967926169768),(982,8781483443984602022030),(983,74960522106096258303393944),(985,1693488165703065656),(986,13208332681418425950255),(987,455616342022563348727372857480),(988,6973684503214724161686),(989,1855518784631472160),(990,57128054056024804384047118),(991,100615985488010),(992,71939277558301695017074823),(993,4464580488031405129753),(997,932333094467477639),(998,87421443301514),(1000,72846562344933164710461616),(1003,16175087786),(1005,436897544447172630),(1008,16376537308),(1010,96217938935951),(1012,26296534923593984359268377),(1013,67103316034431699526033555),(1014,1071960626908471438),(1015,1071952929991499918),(1018,8486430102296889712670),(1019,132504104665261),(1020,16376365249),(1021,131945757810735),(1022,131953072807985),(1023,5030631860934739919246071394730136),(1025,67103352950442243732897942),(1027,8302034746649475285145),(1028,123709622509772),(1029,1117024664487002310),(1030,136904298930380),(1032,13872496542762007986201),(1033,31435871654542306642878486),(1034,9187577558973267247304),(1035,1121515067424448672),(1036,16175128798),(1039,1035928531287326854),(1040,1013431426354913487),(1041,106115020226720),(1043,127243907094936548807204902),(1044,12282282134),(1045,86871888822305),(1046,12282314906),(1047,106114483306650),(1049,1013431976714641568),(1050,15839469781),(1051,8486186851289478258712),(1055,12986944727638752886809),(1056,136905573990569),(1057,999917328870744214),(1058,108202661326189092844003375),(1060,136903694647468),(1062,15168323767),(1064,1544788004408262688),(1065,29319698144468883111936022),(1068,69520872399639042279432326),(1069,8781650092566124912779),(1070,130857052004557),(1071,16376414391),(1074,106115221414045),(1076,100617126535337),(1078,12013887622),(1079,549710667370013839713662861458),(1080,1013416031648391321),(1081,67103352702715123545047175),(1082,69521425955105635693084872),(1083,75264635363109005894017224),(1084,1121520017039089872),(1085,10551929453568162258970),(1086,1067476821644869837),(1087,75264487744112722557165768),(1088,136901614297260),(1091,11807033199941621612576),(1092,16712040668),(1093,1121528264047132849),(1094,106397794988021754976534542),(1098,299615645461891771489036132384),(1099,4888650045273050160963861810184224),(1100,101167351980179),(1101,15839494337),(1102,26599578134303431016529945),(1105,990898033511366809),(1106,16376365213),(1107,12618009843415447429145),(1110,1843407),(1111,103916265373864),(1112,34155991687204313848217632),(1114,1071986468854669517),(1115,1071986468854669518),(1117,869290946692645017),(1118,14832697501),(1122,16926990787607296603275286),(1123,74960522106096258035064984),(1124,15839584458),(1125,15168364757),(1126,122056529404061),(1128,116008611299462),(1132,12953403546),(1133,968390481809039495),(1134,86871888846983),(1135,16175014089),(1136,886434587192676242981432901662),(1139,8486466157489234174016),(1140,8892344075504718610592),(1141,1417370),(1142,9150621010532305518689),(1143,1085491220020125856),(1144,1085491220154228896),(1145,12349530278),(1146,12349530151),(1147,534854176828936409132123234440),(1149,1548456),(1151,1892574),(1152,71939646596776410427867342),(1153,136903761952921),(1154,1974494),(1156,16711876761),(1157,15906537672),(1158,1802413),(1159,16376365237),(1160,16711909557),(1161,123155503390753),(1163,16712007864),(1164,864788446912536744),(1168,86447346507248549999345784),(1169,12617965722),(1170,16711827637),(1171,1121526064621453516),(1174,1035929081647341742),(1175,105563586043937),(1176,1121530462131069129),(1177,16443154586),(1178,123160135016604),(1179,1288114707726852110),(1180,10551929453568162258958),(1183,16376406221),(1184,8781582533071002132619),(1185,11409768595),(1187,13758734493),(1188,7600743172038122463310),(1190,85772108046369),(1193,7637672709877576908938),(1194,8302034753247350628511),(1196,8302034751047253360797),(1197,8855473083357954695207),(1198,851280391641473078),(1199,1116992773347090489),(1200,6715299456500600873014),(1201,11946811546),(1202,8191327264458147504329),(1204,123709890822301),(1205,15168381141),(1206,12617900186),(1207,15503925461),(1208,119311374639250),(1211,14564352151),(1212,12617949354),(1213,534854175943384603354314457224),(1215,12617728147),(1216,14765400237),(1218,12617859219),(1219,1288047087694618638),(1220,38219483530618670629929661365341126678),(1221,4827785482278861670450123736801302),(1223,1117025214175502509),(1225,123155906756641),(1226,130304208887976),(1227,71939609680754869359984774),(1232,1099001468609331356),(1237,8523395679932774949014),(1239,963870386017198219),(1240,8486511180284925698087),(1242,15973671071),(1243,2040034),(1244,86866720579599),(1245,113260301246479),(1247,12617969311018801094687),(1248,1914091971288039472),(1249,26296202859679909463449614),(1252,7600923336362504347663),(1255,1071960077219782829),(1256,1085464278964977830),(1258,711654513434615946),(1259,109412682375302),(1260,130857387475110),(1261,8486466149785069477952),(1264,1071958427885191337),(1266,121510397894802),(1267,106115489857585),(1268,65289410570967669760229511),(1270,15973761197),(1272,1013397337601654926),(1273,101717107900569),(1276,16175136944),(1279,999902482107981963),(1281,16712040636),(1282,7600878270131204579382),(1283,9187491980683265974429),(1285,1121502421832769696),(1287,130854300278953),(1288,7121253956603625078937),(1289,1013432525933666450),(1290,1071953480082710663),(1291,129756399468732),(1294,12987016787981905813536),(1295,13577348635934797389872),(1297,12953518256),(1298,8855364983771751915550),(1299,136902151110825),(1301,8892344075504718643412),(1302,15503925449),(1304,15503966415),(1305,9150404799260976144438),(1306,8781501458383111520398),(1307,5829855740962542395422),(1309,16376283319),(1310,1071953480082833547),(1311,1818799),(1312,8892344075503443116185),(1313,8892344068353730928655),(1315,16443154607),(1316,8855364996965891448886),(1318,7600878300365559554063),(1319,12987016787981637378080),(1320,1008925627905581208),(1321,114912791191690),(1322,86441110935733452277014553),(1323,123158188458017),(1324,968375087236792473),(1326,136351656190009),(1328,12617908399),(1329,12617965738),(1330,12349530247),(1331,828762948294205575),(1342,15973671119),(1344,5030488237821493635886841556418574),(1345,103365838479507),(1346,72542633411202530060918817),(1347,8486430115490425069607),(1349,12953469098),(1350,126447528566823),(1351,126456051392551),(1353,5801363412875189371982506428325920),(1354,9150620988537844391975),(1355,279803768724178316658479456278),(1356,11437373169657520111647),(1357,1851573),(1358,11806425149670160719904),(1359,614076596982460083579682824349),(1361,8265069139324829949967),(1362,23878056036510077672480790),(1363,1013431426757140633),(1365,6457081089160232771719),(1368,132505916506280),(1369,16711909564),(1370,299615645461932311582263738393),(1372,195611453197931742172597706777),(1373,1121502422705283232),(1375,2040039),(1376,1823983689688825871),(1377,14765695164),(1379,72544035498842526474166311),(1382,130855441146029),(1388,11806461178467179749408),(1389,1080949679992332315),(1392,8781582520977380917383),(1393,75264229273503114548084790),(1394,119311374639259),(1395,10469236763),(1396,10552357313124948500506),(1397,8781456420187814543494),(1402,8597191663976556691608),(1403,75264635291046463315312792),(1404,10551893420373096783894),(1407,14966972446),(1409,136904366014676),(1413,279803768724178326555694850080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573984,get4 s2573984 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573984 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ce1c1832b1215 0xb740d381a513f2 0x1d740048047031a 0x1dc07682c10a7a) (w 0x10ec221853f0bda 0x11040c288cb04de 0xf0c1e2847d044a 0x13f4370850b09fa)) (q (w 0xdfa023c3c50a16 0x13c427a84c9062e 0xa444f0800081db 0x14fc29e889b0532) (w 0x35c0098aea831b 0x141c21d853f0002 0x35e0de82e28027 0x4cc00981430c3d))) (q (q (w 0x142423e81850876 0x4e220825f0a02 0x4c00082e10521 0x35c37880190f5a) (w 0x110421d853f01da 0x12ec426850708fa 0x199a009c5010a62 0x184c4dd81430662)) (q (w 0x10ec22181330126 0x12ec12f81850882 0x11f414887af0c2a 0x14fc0588a1504b6) (w 0x142428382130882 0xf442808531109a 0x6611280090026 0xc2bb80010185)))) (q (q (q (w 0x14c400983d10032 0x67c0cc81a7031a 0x894137843b0886 0x2134280850708fa) (w 0x58447b4013808e 0xb0415b81a10033 0x429f8577147a 0x3b6378850681af)) (q (w 0x66c16082b70031 0x2c407680d701c2 0x232c21d84430002 0x4c023884d030a) (w 0xa6429884b28033 0x157434740d78a7e 0x18da070c6550cfa 0x1964340866b1572))) (q (q (w 0x9d40a280e1027a 0x96c17181ad053a 0x11fc06b853d0976 0x7b40d5837b0c2a) (w 0x9bc21d853f1446 0x141c10985010882 0x1dc009818508fa 0x3c00a801b1196)) (q (w 0x11c42680190186 0x832009c443044a 0x3b6220853f04b6 0x14f4076820703e5) (w 0x1104465826f0876 0x64061800f0792 0x4c0d18225109a 0x141c06b8443008e))))) (q (q (q (q (w 0x14fc11380470a02 0x14fc11340138882 0x236c43640198882 0x110446582e3098a) (w 0x141c06b826f0a7a 0x11c00983d10a02 0x141c06b85008027 0x50a023c0130776)) (q (w 0x9d40a280e106f6 0x429e84bb06f6 0x66403340d78c2a 0x21b414e80d705ba) (w 0x14fc3c982e3035a 0x14241df83c10882 0x11c0c2884d0a02 0x110c1dd850704de))) (q (q (w 0x4209832700ee 0x10ec23e88cb0032 0x19c43640778026 0xc9c03b819705c6) (w 0x11c00c80010826 0xeec1e083bf0a0e 0x232c21d84430026 0x5ba009c47d0882)) (q (w 0x4e1378013121a 0x4c13784fb0e8d 0x12d41a183368033 0x92a023c1d7006a) (w 0x660b7801904de 0x19e15985d5053d 0x1de55981d51111 0x302044c6cb0111)))) (q (q (q (w 0x120445840c187de 0x35e32784d50cb6 0x2224060849b1215 0x30600c826f0a1a) (w 0x5c424083e705a5 0x185c312862114ba 0x188c2e281f103d2 0x12ec25582a90c32)) (q (w 0x38623485370a76 0x13ec2558531053d 0xb4c35f878e81db 0x1894310862314ba) (w 0x3b429e86190552 0x14fc06080e10a12 0x1bbc009846904de 0x23ca070c43b0886))) (q (q (w 0x3b60bb8869033e 0x64220868701c2 0x6e44e840e18876 0x4f40ce89f8827b) (w 0x38600c80e10406 0x199c31989b10aa5 0x1694310413d8cfa 0xb4c2cd86170c4a)) (q (w 0x5d404a872c8287 0x198433a862d0cf2 0x193a0b0c37b0286 0xdec16881610286) (w 0xe343f082a90a12 0x9bc4fc847f0932 0x400984690032 0x110c07086150876)))))) (q (q (q (q (q (w 0x6740d388f28287 0x50e00c814313f2 0x5860cf84691259 0x2a5433289610da1) (w 0x26220c2ca810f0e 0x614330862d012a 0x2561bd82d1027a 0x193c32b81751501)) (q (w 0x142415480950c9a 0x58425f87e10a7a 0x11040a181f11376 0x4c234801904de) (w 0x38430a843b0002 0x13ba04ac0c10886 0x50e29f84f30346 0x6404a83670c11))) (q (q (w 0x25655186548033 0x18bc34187030749 0x35a0b0c67f0d02 0x195c512865903ee) (w 0x2540b0805501af 0x616168837b028a 0xa6a06bc0d70ca9 0xdb458581390832)) (q (w 0x6341968a92831b 0x61406b813d02c2 0x1104060837b028a 0x1854009846904de) (w 0x10ec070800105a2 0xc6206bc0190886 0x2be408a809301ce 0x1acc1368281027b)))) (q (q (q (w 0x61602a86370d2e 0x41a0c6c0550319 0x7dc0c6825f0442 0x11040b08055030a) (w 0x48422182d104de 0x88406a41078876 0x1104083868f012a 0x4168801308d2)) (q (w 0x10ec06b81210032 0x30422180e10c2a 0x18a42d5865a820f 0x195432b8a250cb2) (w 0x11a422080c1020e 0x6400082d10026 0x185421d80d70242 0x1a0200cc44301c2))) (q (q (w 0xab2060c65900aa 0x1fe444d82b709f6 0x4e00c801304de 0x4c1378515121d) (w 0x66120823c8027 0x118a06bc2c30ba5 0x386230853f116e 0x2162c882ef0109)) (q (w 0x195a083c54d0d01 0x23da0c2c669013e 0x2a14225418d8052 0x24bc30f419d889a) (w 0x19dc1b6866e833f 0x4cc45d86ee834b 0x7ce101849683af 0x86054805d0041))))) (q (q (q (q (w 0x612103c67b0be5 0xed41d989bf140a 0x1a0a11ec3b30fea 0x13a41b6867f143e) (w 0x19841b7864a8497 0x19e433a867711ce 0x9b432d426f86f6 0x296405f82758c52)) (q (w 0x207a140c25f04b2 0x75c4c9429994ca 0xa6e38f882a83af 0x5bc14ec2c510e1) (w 0x20ac01f85851176 0x9fc16d42ad8866 0x634390427f858a 0x10cc0b58285080e))) (q (q (w 0x5ba0c6c42f0856 0xfc415820b04fe 0xbcc04f88128417 0x18841a9861a84ff) (w 0xfc0af82b38c2e 0x120413f42c39376 0x185c31086230c4a 0xd9c230851b0c26)) (q (w 0xb0a13fc03f02be 0x9c30e827f13ce 0x101c2b7825f0512 0x18540c6820b058e) (w 0x10cc415829b007e 0xa7a105c2ad085e 0x9fe15d821d0252 0x39411c808b0411)))) (q (q (q (w 0x8fc06e429b91ee 0x298c3cf423f81c6 0x16b40e781c911ee 0x1ec10442ad82da) (w 0xa8c03f829e8587 0x4de09b82d680ff 0xa6a18bc03d0699 0x4dc16a825f0552)) (q (w 0x84209bc6a30b32 0x10ac10682ad0c76 0x846219845508b2 0x44a156c137130d) (w 0x5bc11f8093026e 0x26ec30a820303fe 0x3a41088619055a 0x115422c842b087a))) (q (q (w 0x7c4219843f007e 0xa6a09bc4330c22 0x7fe07288f70486 0x4de21f81370c25) (w 0x8fc11c81050541 0x10fc309421181ba 0x132c2de806c8487 0xb5c3fd84f309ea)) (q (w 0x185412f803f0a7e 0x39c18c863c80db 0x4543218093013e 0x16643518987022e) (w 0x18544dd861900da 0xfc22b843b087a 0xfa2036c433087e 0x22bc0ff821113aa))))))) (q (q (q (q (q (q (w 0x7ac0cc81b1036e 0x90c0ff806d03da 0x1164215853f026e 0x1b6219843f08aa) (w 0xec0ff8255054d 0x5406680630072 0x10f4036847712f6 0x116421584330876)) (q (w 0x2612031c43f08aa 0x240b782bf036a 0x18c3908029004a 0xa84120822c80db) (w 0x22c10d807b01be 0x10ec004806d0576 0x1c84012845508b2 0x334322406d80c6))) (q (q (w 0x82411c8217046a 0x33203dc16d0576 0xafc1d5864514c6 0x1c03d816f0366) (w 0x10ac2178459004a 0x1c8421980290876 0x11d2045c43f00c6 0x37e03187210052)) (q (w 0x22c06f877f051d 0x1c03d816f0366 0x10ac219843b00da 0x10fc22a8459085e) (w 0x1c8401283290052 0x84c033402980c6 0x185430b89bb1386 0x42412f87250b0a)))) (q (q (q (w 0x1cd2031c15f0c3a 0x61c12f847b151a 0x27c2c283550c2a 0xc7430d861702de) (w 0x14fc0318329004a 0xa7422a843d087e 0x63421d815f0c3a 0x9639084590052)) (q (w 0xa414e818d02dd 0x74c3b9406388b2 0xb1c10582e10baa 0x10fc01280630d52) (w 0x184c014829d08b2 0x16b43d74025887e 0x57c0b682c705c2 0x205c15b87ae8053))) (q (q (w 0xb32031c15f02de 0xb7c033c2350482 0x940148063058a 0x18e21d845908aa) (w 0x6d428f804703b1 0x10f429f84c711d6 0x1b60b78047857e 0x20a203dc50d1081)) (q (w 0x28ec0bf839300fa 0x82423487308117 0x14bc29980e10586 0x115c219843d087e) (w 0x1b4076845508b2 0x28ec04585f681bf 0x10ac21d80ed01be 0xf9434f408b80da))))) (q (q (q (q (w 0x22e110808a81bf 0xbcc4ed82f103f1 0xf9440887390a4a 0x1852070c6030b3e) (w 0x1a5c33685b50aea 0x167c30e80e10cf2 0x18dc2da823081c3 0x156c07041098c5a)) (q (w 0xc5c25a40e18226 0x25b431d81b90a6a 0x1854371826e826f 0x3840738adb026e) (w 0xdec30e859f0212 0x39c09b861481c3 0x3843a4811315f2 0x146c04580a10986))) (q (q (w 0x90c036807b0c12 0x115c21d843d0a7e 0x10fc031813508aa 0x9fa012c433004a) (w 0x96012843b0a2a 0x50a031c7490231 0x203403d406d86fa 0x3860af86168117)) (q (w 0x22a084c15f083d 0x22e0128889098a 0x46625f85b90691 0x5ba09ac9111091) (w 0x22e01289110116 0x5ba09bcae70225 0x1b20a1c2bb0232 0x5bc0a182eb0992)))) (q (q (q (w 0x1c14183406d8576 0x23cc0d3847a8287 0x15c432c417f82fe 0x20b40dc861515f2) (w 0x166c4ea86a30d7a 0x9e416982230b32 0x6220c3c09304be 0x63635185d715f2)) (q (w 0x2b6c0b382e50e71 0x1a2432c826b020e 0xb4c16a8a9d0d2e 0x5dc30a818d0b32) (w 0x5fc0c3825702e2 0x88437080930286 0x10ec21e843f0a7e 0x50e19c82e70a36))) (q (q (w 0x59e154808b110d 0x1bc40248937054d 0x5e437c830d0372 0x23c08a417f832e) (w 0x63402a808f813e 0x175c0c4817f0c2a 0x5c40b385990d46 0x14240a1861d0a36)) (q (w 0x9415d816f0a6e 0x22c15482c1087e 0x5fe036843d0876 0x15430e808f15f1) (w 0xb4c54e8558811f 0x17f43c78656830f 0x1af4047865b0cb2 0x61c2cc859b0d46)))))) (q (q (q (q (q (w 0x66623b85cc8313 0x169c36281b909f6 0x14fc0bf81890c2a 0x14240a1851b087a) (w 0x5bc15b806d0a6e 0xb0421f80250576 0x5fe21d808b0552 0x1664351808f0c25)) (q (w 0x40430a8187830e 0x142428d814302fe 0x5bc15b806d0a6e 0xaa416080250576) (w 0x50e21f843b0116 0x18e20d841d00c5 0xadc160803f0285 0x131415b8619087e))) (q (q (w 0x6343fe87ba8287 0x5c40cd80e50266 0xe84062827911e6 0x1f44168a1311ba) (w 0x12ac30a809312ee 0x3b43708a3b08d2 0x10f421f822110be 0x23820bfc51b0876)) (q (w 0x24e431e418d8fea 0x63432d419b930e 0x1a8c2eb819b0cb2 0x6342cc8166831b) (w 0x89c31d84650092 0x14fc0c386150202 0x5fc30e851b087a 0x5bc15b806d0a62)))) (q (q (q (w 0xaa4160843f0576 0xb0401f843b0116 0x188a080c43f056e 0x258c30a86130d82) (w 0x59e28d843f11ba 0xb4c2cc86cd061d 0x5fe21f843d04be 0x23cc0b887fd0d61)) (q (w 0x31410f81ad02fe 0x10ec07686e10c2a 0x1240c6417f887e 0xb4c30a85990c76) (w 0x5fc30e837b0312 0x10ec0b3851b087e 0x66431d4167887a 0x23d43ba417f8372))) (q (q (w 0x1ff40c489bb04f2 0x13ec0b3817f0c2a 0xfc236846508d2 0x14fc08085370a12) (w 0xaa4045843b087a 0x9415d816f0582 0x1b428d843f056e 0xadc30c406d8286)) (q (w 0x564084406d80da 0x14540b7808b090a 0x406012806d0a76 0x1882084c4b91515) (w 0x7c40ba82dd05f2 0x185c04f81f50dce 0x1754099861302be 0x26ec08481ad0956))))) (q (q (q (q (w 0x187408082450c2a 0x14f421d843d0a7e 0x1b429d851502de 0x1b82080c43f004a) (w 0x64a084c2210586 0x7dc34b866b02ea 0x16040ef81e3059e 0x18740c3808f0ad2)) (q (w 0xfc30980550212 0x23e28d843f0876 0x19ac0e2841d0195 0x32e17980550ab2) (w 0x7d4240809f0cd9 0x15406581f70f36 0x11e400f831a8197 0x7d423f81850d92))) (q (q (w 0x7e29f81f70f36 0x1a5c2ac81930cd5 0x15407f80cb003e 0x2404031823c803f) (w 0x13a41b3846307ae 0x160c36685bb0bd2 0x1e6c0ef847f0afe 0x7c099862303ee)) (q (w 0x10fc21e853f00aa 0x184c21d861d0a36 0x6e430a808f0956 0x40430c84bf035a) (w 0x142421f851502de 0x1b429e84bb0a76 0x248a00fc0250116 0x23c00f822101ea)))) (q (q (q (w 0x6b40dc84ab0c2a 0x5bc284808b0876 0x40430c853b0a2a 0x94036853d097e) (w 0xa7c27d82e2803f 0x1b429d843d003e 0x13a200fc047004a 0xf94314402583ee)) (q (w 0x57c31f40478cb6 0x18e134826d0c7a 0x189a036c13b0c1d 0x1904151406380c6) (w 0xfc41e7408b8542 0x2b0a047c013071e 0x1bf433b40cb886a 0x3fe26b89d881eb))) (q (q (w 0x3d2080c6f112c5 0x4d207ac47f0902 0x22d43a1410980ee 0x25e209ac4cf097e) (w 0xb4513413b8562 0x2bda0a1c13b02de 0x14342b58759101a 0x5fe0d4875482cf)) (q (w 0x6164b78a2d05d9 0x4860af843d0241 0x187a0c1c0610305 0x1874309860f012e) (w 0x10f40c18001030f 0x22c20c1c5e1088a 0x543e0418984be 0x64e0fb873e831b)))))))) (q (q (q (q (q (q (q (w 0xd2c0c184410df5 0x66622085e08307 0x66e040807d0631 0x3c6110884d01e2) (w 0x1b8404082371469 0x87c1538a630e62 0xcd41ad8009095e 0x3c4234853f0306)) (q (w 0x8841a586fb0026 0x6e43cb829e834f 0x90439886e102de 0x88429f854900f2) (w 0x1c00980f108d2 0x18e404b865a80f3 0x18ca0d9c68b0d22 0x9d413680630fb6))) (q (q (w 0x143434281b30e5e 0x4843d082d10a12 0x24c05282a90c2a 0x1e418c892312c6) (w 0x11140c1815f1476 0x4c0d38221087a 0x66c003834b0df6 0x14e029881e80c7)) (q (w 0x75402981e70d85 0x243ae86db037a 0x4c078846900c6 0x60c1a586fb0442) (w 0xc02d885880a7 0x18e179878480b7 0x1e6371870b149d 0x29622f837108b9)))) (q (q (q (w 0xaaa090c0130a81 0x21e43434183815a 0x259443a419b86ce 0x18cc3e18690834f) (w 0x2aec2ea41b38cce 0x6c00a85a6836b 0x7161f28562836f 0x75621e815b0149)) (q (w 0x150a0ecc27d04b1 0x56c40341e38552 0x7ae26b85e283cf 0x116c515838f034d) (w 0x94a0fcc43b0c1a 0x7842bf854f041e 0xa428b816e83ff 0x6d615b81b5102e))) (q (q (w 0x12fc46f88350821 0x82e15b8a608413 0x7f40b781b90275 0x231a0fec20b0402) (w 0x57c35d81c90a1a 0x1d844634201856e 0xadc0af889b1566 0x16542ed420b82d2)) (q (w 0xa7c014820b0206 0x7f415b8201105e 0x101c1918082841f 0x237406681e70e42) (w 0x1c8c2ea8433130a 0xadc0af815b0116 0x846353801f02da 0x83c27682950fed))))) (q (q (q (q (w 0xe5a107c15f0422 0x3e437887210152 0x1754014829f03ce 0x52c39189ff0116) (w 0x7c353820f02a6 0x1bc2054c16d056e 0x24d4289840d10e6 0x74c082829f0a72)) (q (w 0x27fc04585d50512 0x52c39182df05c2 0x40b682b7029e 0xe2a045c0a903fa) (w 0xf7c30b85230db2 0x142431286130c3e 0x74c14f85390426 0xb842ea825f0512))) (q (q (w 0x5b415b861d05be 0x79e045815f0152 0x83e30985870c2d 0x226c21183990c3d) (w 0x84c14f81cd839a 0x2a415b861d041e 0x97c0f381330116 0x73446c421182be)) (q (w 0x2a430e821101ce 0x73612f81e70266 0x84c41780e7041d 0x73428482cd0d76) (w 0x4cc045815f0c3a 0xa24312825f03ce 0x1894388861e839b 0x57c57486a30b8e)))) (q (q (q (w 0x280c07384230c26 0x7240e9882f1136 0x79c09981cd1446 0x2a415b861d0116) (w 0x10e419f84b68117 0x14e4081851309f6 0x288c3fb81d30416 0x20bc01480a903fa)) (q (w 0xadc0458201053e 0xa4c28687128053 0x22c014816902da 0x12ac0a1402982be) (w 0xadc5018abf136e 0x185a045c4ed0052 0x132054c60f0132 0x854310404d82be))) (q (q (w 0x188c3078625151e 0x187430a861702be 0x40e0af808b03fa 0x159c0d6854f074d) (w 0x50e0ba81170dce 0x17fc1b1808504a1 0x138452189bb09a6 0x18840ba81430092)) (q (w 0x22c15b861d01c2 0x18540998103003e 0x57c0a980a103fa 0x1eba042c1530c26) (w 0x40c04282df0b7a 0x21604582b702be 0x57c16f80670f5d 0xb32033c08b056e)))))) (q (q (q (q (q (w 0x6ca070c515043a 0x26c4346868f0902 0x17fc12841538d22 0x18dc04c866a8367) (w 0x57c054861c839b 0x79e042861e8153 0x6ca0c3c085030d 0xbcc1db85bf0b26)) (q (w 0x124c34141b382ea 0x108c115420184d2 0x124c341844d0a46 0x164439587090bf6) (w 0x5d40d9820104a2 0x1a1408186150266 0x7f430e80850116 0x19c0c381e70152))) (q (q (w 0x57c30b860f0c42 0x21600f88fe80cf 0x288c0cb81a30e29 0x5bc47f846905f2) (w 0x19e033802901c2 0x1c9416f85570a81 0x19c0fe82b70052 0x1a1c4dd82b28153)) (q (w 0x187430a84d709b2 0x57c054814f03e2 0xb7c0ad8a2303fa 0x19c15b80290e4a) (w 0x782014c0a9099e 0x153c0b98a990322 0x19e2b485810ace 0x7c1d683f311dd)))) (q (q (q (w 0x38607488c48153 0x5a43fb8a9f0d51 0x3a6276815f02da 0x40e1c484650a0d) (w 0x222a0b9c0271111 0x41464187957e 0x74c26689cf02ce 0x5bc47d87470a72)) (q (w 0x7c009808b0a7e 0x59e489862c8117 0x18ba036c06d0c25 0x6462d182770132) (w 0x18620d9ca370cb5 0x70c2f241e794ba 0x80600f845c83fb 0x1baa105c4db1369))) (q (q (w 0x136c00180570376 0x13a418884e680af 0x5641f6874e8377 0x10c41ba8740841f) (w 0x83e0ac820f12d2 0x1ebc29e84c5080d 0x7c0ac82c90e9e 0xd1c29e41598866)) (q (w 0x84600f82c10c62 0x1f4410ac7a90bdd 0x67c3778947088a 0x5b429f801f0d52) (w 0x85e09984cb02d2 0x150c0b4816d0429 0x4cc354819f0dde 0x13dc1928460842b))))) (q (q (q (q (w 0x10bc176421b8942 0x14e4289821511e2 0x85c09984cb0a7a 0x16e41be821a842b) (w 0x67c09984cb02d2 0x85416582c7039e 0x7c0cf4215842e 0x67a10bc2cb09da)) (q (w 0x86e10a82cb09da 0x4cc1ff877d0809 0x85e10a82170436 0x85c10dc4cb1405) (w 0xb2c10d4215842a 0x294c02082a4842f 0x1864133848906e6 0x1f5c27d8625099e))) (q (q (w 0x133c2a18acd0f52 0x85c10a816902da 0xb2c29c85090196 0x1282020c0e90996) (w 0xa4c0ad8935142e 0x5a40b6853d0fee 0x1aa410284ed0996 0x32e0208249058e)) (q (w 0x1482074c24903cd 0x149c341866f0b5e 0x85e1f18438840b 0xafc29e85390752) (w 0x1da10dc0410996 0x133c24440b38166 0x3d4300421f84ce 0x186207ac4cf13da)))) (q (q (q (w 0xafc29c8509043e 0x32c10d85b906fa 0x1bf210fc4cb042a 0x175c26789ed019e) (w 0x2a5407482d30b32 0x185410f86790d2a 0x1c841be848d131e 0x1d6c05984cb0b72)) (q (w 0x92410a80cb0436 0x19d40ba80f48167 0x263c30a85090cf2 0xea41be8721091a) (w 0xaa4501853d0a72 0x33e06584cb0166 0x2a5416b85c10fad 0x7c43d4847f0d2a))) (q (q (w 0x133c06386fd0912 0x33c265816902da 0x263c30a8509042a 0xea41be8721091a) (w 0xaa4501853d0a72 0x79c12484cb0166 0xaa450180cb0492 0xea410b84cb0166)) (q (w 0x2cc154853d0a72 0x9a020c4cb0082 0x1672059c0130bc2 0x32e54e81f71382) (w 0xaba067c4450c99 0x64c0e38195045e 0xdb41b086e3153a 0x172c3ca85d10b42))))))) (q (q (q (q (q (q (w 0x8c06d40e9949e 0x3d61b384e48047 0xb820c9c4231439 0x1cf42924195856a) (w 0x1b430c41c7876a 0x4cc0ab8136842b 0x17cc2b680930402 0x12ec2ee413789d2)) (q (w 0x185209bc623026e 0x4dc0f8869915c2 0x6341b381d50036 0x33426c8613087a) (w 0x27941c982e9073e 0x14c034807d12e2 0x6340db8000826f 0x1a426c8137070e))) (q (q (w 0xbac1748053019a 0x1f82034c07d0726 0x27940348393073e 0x1e62034c19900fa) (w 0x208423041378fc2 0x1a20dbc15b03aa 0x6ac3a341d5890e 0x3c40a8291093a)) (q (w 0x54406484dd0036 0x8341cf837500fa 0x11141cd839d12aa 0xe3c1bc81d500d2) (w 0x11143a8400f8e52 0xe6c007871c8357 0xf1c4a0400f8e52 0x5444b8846083ab)))) (q (q (q (w 0xd8a106c07d0192 0xef41e38461023e 0x3c26c818d041a 0x3e0298069088a) (w 0x25dc1c982e910fd 0xd9c428411f80fa 0x324342818d076a 0x1f41c480930c3a)) (q (w 0x14c0078069088a 0x1aac13481c6841b 0x199c319868f0d22 0x24c40a820d0d0a) (w 0x1a7430e800f0712 0x1f4064805f003a 0x24140298069088a 0xe4c07f82e9073e))) (q (q (w 0x6c034844509b2 0x1f402980c9003a 0x32419a87a48193 0xcd43e640c980d2) (w 0xc2a064c0690192 0x741c982e91462 0x1a4222807d078e 0x71e26c8364803b)) (q (w 0x32400e844500b2 0x17c0e3420d80d2 0x1a4222820d11a2 0x4da00ec01d0192) (w 0x27940078393073e 0x63403e8069017a 0x326034844511a2 0x4cc02981d5135d))))) (q (q (q (q (w 0x4de03480c9003a 0x1e620c6c1331281 0xba40c6830b1032 0x3c222807d0726) (w 0x4dc05680c90006 0x4b2007c01d00d2 0x32402c800f10b6 0x740998069088a)) (q (w 0x1464151400f89b2 0x664066401d856a 0xa8a02cc15f0006 0x334013810d006e) (w 0xc061805902aa 0xe07b82b502be 0x5b41398a6711e5 0x1660f881e2806f))) (q (q (w 0x1a613382d715b2 0x2a6c4f684a902dd 0x1f623484df0372 0xe0201bc03706d5) (w 0x1c7c108845f0762 0x326219801f1066 0x111a066c0ef0229 0x1ae408a40ef8026)) (q (w 0x169c31d818a81ef 0x45635a8a86821b 0x94c54c802f00e1 0x15b42c9887b1272) (w 0x4de29f8a0e80e3 0x17e20aac53f0ed9 0x20aa0c5c61f056a 0xb7c0c5843f056a)))) (q (q (q (w 0x8520c5c133050e 0x62c52b818b087e 0x7b43f286ee8317 0x1cc00f853f0002) (w 0x6a40d180e501c6 0x5a440b874b0a5a 0x1ce0c5828b0266 0x1dda071c1d70001)) (q (w 0x409987e5024e 0x28c0bc876681cb 0x49e29f81ed0fde 0x174072817f122d) (w 0x38c145819f024e 0x102409980011416 0x113a093c18b00e6 0x8400441798156))) (q (q (w 0x5e40bd8057060a 0x6840cf80e50146 0x38c2228127032e 0x102c20480011416) (w 0x4cc0c5828b00e6 0x49408040738026 0x102c1828021021a 0x68c0bc85890a5a)) (q (w 0xa2c00981970342 0x86000817b088a 0x17409289430011 0x15c186805d8372) (w 0x86000802102f6 0x401081770e19 0x18ec00040218516 0x7cc24f815480af)))))) (q (q (q (q (q (w 0x3bc145805706b2 0x86000817b0042 0x5ec01082030059 0x288a010c01f0002) (w 0x15e2768287030e 0x28e009896b1605 0x19842a5858b107d 0x38e339862d06de)) (q (w 0x1cac12687e9106d 0x1132072c2d30b32 0x1c24072866712ba 0x229407182d30b3e) (w 0x9ec4f0861d0c2a 0x15c039853f04be 0x2944286818507ae 0x12ac0098021003e))) (q (q (w 0x2acc15480a3106a 0xe6c37f82130746 0x1fa457140e380f6 0x5a40b580cb0c6e) (w 0x88430e861908fe 0xaa425d805700e6 0x1bfc10983a31566 0x127c0f48615122e)) (q (w 0x614016853f01c6 0x8400f8a5106ee 0x28c41a84ab0026 0x1c6a071c07b0736) (w 0x163c22286df108a 0x73404b82510cb2 0x1a3c349895b0cd6 0x84c37f40e58c6e)))) (q (q (q (w 0x1cac1da824f0712 0x21140c8410d8e76 0x28404c84450c6a 0x76c009861d021a) (w 0x33c33141278bae 0x199c3158361012e 0x16642ce8795024e 0x187449384bb0dc6)) (q (w 0x69422840cf8026 0x43432785c7088a 0x18b41b78661012e 0x119407280cf0ce6) (w 0x1852067c0130c3a 0x97c13d80cf026e 0x103c18f8325122e 0xddc0c2802d01c6))) (q (q (w 0x1ec1eb8a510146 0x7c01080730026 0x63c2f3402180ae 0x17d2016c8990442) (w 0x89a02bc427084a 0x1cdc0b7863b06b6 0x4c2b2853f0d4a 0x1c543d9850280e7)) (q (w 0x944109817108d2 0x28e2a786bd049e 0x4c17681851355 0x38e2348224819f) (w 0x202c24781cb1561 0x38c00483030d92 0x10c199833f02e6 0xb9c26283411192))))) (q (q (q (q (w 0x135c23488cb019e 0x14142b080188087 0x6628a821904b2 0x1852067c1350b2d) (w 0xf8422840e38416 0x33e067825a81cb 0x3fa086c4d90921 0xfdc37741278606)) (q (w 0x10c00d8126826b 0x29655380a48037 0x10b2093c1630a81 0x93a052c157014a) (w 0x25fa09bc5930426 0x1c001415581f2 0x1e21f89548007 0x83a0abc01f0759))) (q (q (w 0x9c4f241698876 0x5de0af87ae82e7 0x712094c0130251 0xa8a0bcc637020e) (w 0x21a0bdc1c9039e 0x52c2fc40878126 0x1320a5c61f07ba 0x76c28e8133056e)) (q (w 0x136099814b0152 0x52c31283f50369 0x136071804d0266 0x2a62f2858d04a1) (w 0x264c4158169004d 0x7940ac40e3809a 0x11741fa815f02b3 0x134415899301c6)))) (q (q (q (w 0x22026c1330026 0xd5c53e40038006 0xfdc22e8027036e 0x4cc02680e38026) (w 0xe053800282d3 0x29e026816901ad 0x2c4392802302dd 0x174c001804c8047)) (q (w 0x7440ca400382d2 0x68416d40d78046 0x1faa06dc28501b6 0x5bc022808913ae) (w 0xc004808101b6 0x42c087803501ae 0x174c02681330026 0x174c15a80a702d2))) (q (q (w 0x2c44f4403582d2 0xc741e9404587f6 0x13445e801307f6 0xc01a81690ba6) (w 0x3741fd88bc8113 0xc04485d3006a 0xe099804d02d2 0xd409980451179)) (q (w 0x13400181690ba6 0x7408287228007 0x174c053848502de 0x134001813302d2) (w 0x241c883d48007 0x1c1c00987cb06ba 0x1c1c01c801d815a 0x4c00181210306))))))))) (q (q (q (q (q (q (q (q (w 0xd60138133009a 0x242022c1331421 0x14011872510ca 0x8c00e80648047) (w 0xd439181e5008a 0xe4056808f0242 0xc0c181330e0e 0x20a001c04d0026)) (q (w 0x67a00ec01307ee 0x74011c0030f3a 0x4c05e812b001a 0xfdc011401d8266) (w 0x2f4099801d047e 0x4c05e812f001a 0x3cc0a0400d8266 0xc09980130256))) (q (q (w 0x1bba006c00d017a 0x1184377401d8006 0x3400181330026 0x3400182148047) (w 0x340018134806b 0x3400182150046 0xfc1fb89588047 0x4cc00982150dde)) (q (w 0x8c191800d0006 0x25a40b983cc8073 0x4c046872908ba 0x2c406e8023000a) (w 0xe4099803507ee 0x8c1d5845c8047 0x2c41fb823f01ba 0x140998013006a)))) (q (q (q (w 0xc00686ef0072 0x36001819e800b 0x8e009884305d9 0xf2a01ac0030c31) (w 0x32401f4039801e 0x74001813300da 0x1e44547401d806a 0x124105861503fe)) (q (w 0x2fc30b8093025a 0x7409980130256 0x4b434c803d0076 0x4cc001801301f6) (w 0x2400e820b0c2a 0x7409980b7000a 0xd401388ee806b 0x6ac00440358266))) (q (q (w 0x4cc00e80b7006a 0x360068005800a 0x14006879d14ad 0x942001c003003a) (w 0x1314444400584ca 0xd9c38480e4801b 0xd6009861c803b 0xee139899514c5)) (q (w 0x22c3d385611249 0x4c47d85390076 0x187c00987788077 0x1e9c499852a807b) (w 0x6e4523850e808b 0x94c1098102809b 0xf2032c175108a 0x742cf403d803e))))) (q (q (q (q (w 0x14fc25f8069112e 0x6600c8296803b 0x1dea029c05301dd 0x1a61b3834f082e) (w 0xb418c86e10031 0x8840af818f0f7e 0x262a00cc0530026 0x11a4067402d88d2)) (q (w 0xb629f802c80db 0x2044119831300ad 0x17ec06880d3089a 0x16fc39d855f0b8e) (w 0x15e04c86ed10a6 0x4c30e80970c25 0x185403c866a8107 0x198c29f8073019e))) (q (q (w 0x12fc03488968113 0x19a41798ab50cd6 0x198c044846508d2 0x1a6009861d0a7e) (w 0x168409486070c29 0x174415485090476 0x20fc379839902f2 0x741778415005a)) (q (w 0x2640358057114e 0x4c30e853f00d2 0x20c2228625007a 0x193a00ec01912be) (w 0x4c30e80970052 0xa433c4069803a 0x22601486608107 0xbbc016802911cd)))) (q (q (q (w 0x22404c826900ae 0x1a422280130c3a 0xf400c801d0106 0xb4200ec61f0026) (w 0x16a40ce40578052 0x16c401482ef048e 0x28c01680cf0b92 0x15c222853f08d2)) (q (w 0x185c312809904d2 0x7401e80190c3a 0x4dc2df402d8026 0x239c24a86ed0c8e) (w 0x1a60a380990052 0xa4034802d0cdd 0x18941348057088a 0x4c00c861d0c2e))) (q (q (w 0x7c30f801d028e 0x44402940198c1e 0x2bd4294401d803e 0x39c02287a70736) (w 0x4c4928389113a 0x7c00c8511007a 0xafc015402d806a 0x5bc00c80130a1a)) (q (w 0x8400e802d051a 0x13200ec01f0032 0x874492896315ca 0x7c223402d8026) (w 0xec57b40358026 0x4c28680770077 0xec488403d8032 0x8400c85110026)))))) (q (q (q (q (q (w 0xee01a843f0032 0x5bc01a843f0079 0x2bfc00c80210076 0x7610a8019803a) (w 0x7400c843f14ad 0x4e00980288033 0x1fb200cc60f0032 0x200ec79706b6)) (q (w 0x22a01ac01900fa 0x16a01dc0210a1a 0x20400780fd0d36 0x87452389630a0a) (w 0x3e00c816b02da 0x6c429f801d14c5 0x73c54180fc803b 0x7402d80eb02f6))) (q (q (w 0x3c29f816f0362 0x2042988504801f 0x2408086f10ede 0x18ec030835b00fe) (w 0x3c076805b0372 0xd400c800101de 0x7bc3dc829e807b 0x6e40928123023a)) (q (w 0x6429f821d12c6 0x2bc3b4882c808b 0x1eda026c0190442 0x47437581ef0022) (w 0x5ec07c81250246 0x6c4026828f01d6 0x11405c801902de 0x17431d40118a7e)))) (q (q (q (w 0x114008853f0172 0x640008035007a 0x400780ee8023 0x13401d400f8032) (w 0x5bc0d8800f0172 0x14fc0088021005a 0x3e01a80190002 0x4610e82b90b85)) (q (w 0x6c400782bd01b1 0x74c03980190002 0x14fc077801d01d6 0x3c008816f0362) (w 0x4600c8001006a 0x18ec03087190201 0x3bc00880ed00b6 0x640008035001e))) (q (q (w 0x128c55580188023 0x3c008814901e6 0x600980190002 0x19fc34184810409) (w 0x4616c8938801f 0x1b2000c01f0001 0x451f401389a2 0x7600089048033)) (q (w 0x166a00fc00111fd 0x27408b40218146 0x116c25d80f4805b 0x149428483d70a6e) (w 0x167435e87950f1e 0x424082d30b36 0xee1908118806b 0x150201ec6cb1005))))) (q (q (q (q (w 0x7ec16b40458002 0x144016404d84c6 0x341fc8108805b 0xf2c1c880c280a3) (w 0x1a0a029c00107a6 0x26c17b40579292 0x8a202dc09f013a 0xbe0178175009e)) (q (w 0x1b2c01c80010079 0xe600082ed05f6 0xf626c885d1196 0x164c089802f022d) (w 0x10cc0ac404f8ada 0x42f0405d82be 0x1a600083d480c3 0x1bda036c00108b5))) (q (q (w 0x409740738002 0x1f6000813080ef 0x4b203fc0010255 0x447440818002) (w 0x226000835e8107 0x21ba045c00110f9 0x4515408d8002 0x25e0008a408123)) (q (w 0x182a04ec0010ffd 0x42a240a78002 0x2c600080b4815f 0xca05ac00111d9) (w 0x424540338002 0x2e60008a06816f 0xcf2067c0010df5 0x40d340d18002)))) (q (q (q (w 0x35e00088cc81a7 0x29206cc001024d 0x9c00340018002 0x124040400787ea) (w 0x36e0ed8996814b 0x207a00cc0190c29 0x76c05840dd83b6 0x3960ed89188163)) (q (w 0xa62019c1db0065 0xc30e40eb83b6 0x3be0f882b281db 0xe205bc0b70011) (w 0xaa401a4039811e 0x1460138050806b 0x22604483450019 0x2222047c4bb0375))) (q (q (w 0x167c25d87090326 0x17c207aca9d0aa2 0x2acc50184230976 0x196432880f50552) (w 0x53207ac64f0caa 0x4cc4a6809d0866 0x2f4180409d8006 0x484014405f80be)) (q (w 0x3ee15f82f4817b 0x1e0a07ec06b0389 0xb4293410187ca 0x27c2c98a9900e2) (w 0x1c64988876805b 0x5ba081c2670021 0x452082c4bf0b6e 0x7dc2f581df0bca))))))) (q (q (q (q (q (q (w 0x7042a380308217 0x43e54780188063 0x2a72032c0650771 0x7dc02685eb0062) (w 0x1e1c02c82d28063 0x1662bd81ae809b 0x2d60af80b50ce5 0xdbc0d283e110a5)) (q (w 0xebc33988e70c5a 0x2a1c002862e8227 0x67c05b8a56800b 0x6ac03f8081002a) (w 0x2a3c12840158266 0x97c154802a80ff 0x26ec34c87870e02 0x6416880f50a1a))) (q (q (w 0x14430e80a10226 0x372015c2d1157e 0x3640288037018a 0xde00c801f00ea) (w 0x249425585610549 0x23ec1468539043a 0x14343ac807b0212 0x29441bb407b936e)) (q (w 0xdc028807b0056 0x20649f880c8057 0xdc028807b0056 0xbf406d402b8a1a) (w 0xde00c84d708d2 0x1e5405bc24b0981 0x1b8c2cd859d0d7a 0xbb401b814503ee)))) (q (q (q (w 0x142428984bb098a 0xdec00c853b0a7a 0x89406140c58c46 0x1aaa061c4690086) (w 0x32e0fb80cb0496 0x130430286af0db9 0x32c25d85370a12 0x32e15482c11242)) (q (w 0x1a8c0fb8027018a 0x1e542cd86bd0b32 0x30c0a286e30b3a 0xb44015837b0c46) (w 0x12ec05b40c38032 0x32c29d853d0a12 0x1af42cc86a303ee 0x1b8c2ce87950b36))) (q (q (w 0x64168837b028a 0xac061801b004e 0x293408b40b78c46 0xedc2df856d005a) (w 0x7ac06d817105de 0x6426b84690c26 0x256c008402d8c3a 0x1e432c80c10cd6)) (q (w 0xdec0a2815302c2 0x1494341401185a2 0x1cec2b685fb15f2 0x11fc17783b70b7e) (w 0x5bc0c0871501fe 0x184c0168a9b13da 0x1a1400884d708d2 0x6405b861d0142))))) (q (q (q (q (w 0x46168802b06f6 0x132016c4cf0241 0x2be402a86a30b32 0x196c03586ec809b) (w 0x18a432a864d0fea 0x1ac026861a80d7 0x187405080130c32 0x641688011005a)) (q (w 0x19d2008c02b06f6 0x193c330866f07b6 0x1b418480528027 0x295454384ea805b) (w 0x173c49f85090ae2 0x1a8c04283d71012 0x1b8c2cd86bd0b32 0x1082026c0190006))) (q (q (w 0x8041b380250976 0x16743ca804d00da 0x183c00980270dc6 0xdec00880850006) (w 0x14f2012c0190056 0x188c25f803b11f6 0x440158027004a 0x4e009862c804b)) (q (w 0x15439a8ac70f0d 0x13602380571466 0x1cac52680550009 0x1b8c0fb85990f0e) (w 0x19ac4ad8102800b 0x1600280c10d2e 0x196432b88950cb5 0xdec009804d000a)))) (q (q (q (w 0x55c21b8090800b 0x1425f82090b72 0x9430e80a1042a 0xac00c8011010a) (w 0x51412f8a64800b 0x6cc03c4011816a 0x39c41640138caa 0x1542ae80f7035a)) (q (w 0x640fb80cf0026 0x1b4c02a80868027 0x9612f827501d6 0x33c00c81f70026) (w 0x4616880110c46 0x142410088a502b9 0x4e292852107ae 0x154067813d0031))) (q (q (w 0x4a026c0cf0032 0x13432b865b0902 0x16642cd86a30d7a 0x9410a80190dc6) (w 0x188c059861903ee 0x4410a8019019e 0xac002801d003e 0x272408086708023)) (q (w 0x193c31688e70cf2 0x1a2406f86928027 0x15406a86970c6e 0x9600c80cf0442) (w 0x11c32d82751129 0x9432c86570ca6 0x7c10a80110026 0x640158005003a)))))) (q (q (q (q (q (w 0x1e540478772800b 0x15a40d681c1045e 0x15457c81f50e02 0x4600c81f708d6) (w 0x7dc34b80a30cd5 0x15457c87870ace 0x8437140138032 0x4c34086630d06)) (q (w 0x4e30980190c32 0x1b8c0f0825f11e9 0x16042cc801903ee 0x13402a85690d46) (w 0x3aa010c0cf0032 0x1d400f88810f7e 0x96110818f0032 0xa8415380490f79))) (q (q (w 0x10e2015c01900fa 0x294441a88890bde 0x26dc03d84a5095a 0x51c0b34047808a) (w 0x14028804680a7 0xcec0fe866c808f 0x1ab41ca83150d5e 0xdb403c824b1162)) (q (w 0x166436681f70892 0x167c384859d0f2a 0x1aac41340578dc6 0x199c4d8868d0d22) (w 0x15c0b0406b8032 0x1b8c2cd801f00d6 0x186400c86230006 0x1a5a03cc04706f6)))) (q (q (q (w 0x18dc03ec10701fa 0x54c0b080570cd6 0x7c0a980530032 0x11c1bd80790c3a) (w 0x11e00e80190c32 0x6b4029ca8f0bd5 0x63c25d8a53096e 0x1e5427f84f909d2)) (q (w 0x167403880d30d9a 0x7dc43c819b0b32 0xfd431180270aea 0x7400f86190c1e) (w 0x15e0028019008e 0x1c6286808100f5 0x1c202bc04700ae 0x185c02380570006))) (q (q (w 0xa7c01a862080af 0x1c3c0d686250426 0x1b340fb810f03ba 0x188c00c86e30b32) (w 0x186400e8027010a 0xd602b837b008e 0x1f40fb8a8f0e65 0x12f2038c0190132)) (q (w 0x18d424086e30d42 0x1c431786390c6e 0x3943c640718032 0xec0208079820a) (w 0x1ee2678019097e 0x21401a861d00e2 0x15c1bd80470c32 0x186404e8004806b))))) (q (q (q (q (w 0xd4042807b008e 0xd630b8057008e 0xbd436681ad0bd5 0x1b8c0b8817d0b32) (w 0xcc31180091052 0x44400c80bf0502 0x7c03a8221031e 0x5f407d4025804a)) (q (w 0x2ec256882914c6 0x63c012800901e2 0x1402281630442 0x1da012c0350c32) (w 0x2c400487bf002e 0x88400c818f003e 0xd400e80250266 0x1a32002c061000a))) (q (q (w 0x26ec34386d50286 0x8c1eb80930c26 0x261407384fd011a 0x129c28988d91516) (w 0x9c44d87f9098a 0xa400e82b70032 0x140af80bd09ae 0x5e002815f0c2e)) (q (w 0x202446c88dd0059 0x9c44d84c5094e 0x135c028815f00ba 0x5c0028029017a) (w 0x1364028401780c2 0x8e0028029008a 0xbfc08d84fd00d1 0xbb446c8a8b0012)))) (q (q (q (w 0x1314253851302ee 0x14f432487f903ca 0x2f415b80b302aa 0x5c0118025800a) (w 0x1a00bc0050052 0x1e002802900c2 0x1400380250051 0x8e4c98016800f)) (q (w 0x2e40ca836701dd 0x7c456882b1376 0x5c07681330032 0x8e002802302be) (w 0x7c40d6825f0151 0xac4411813b05be 0x5d400180a10266 0x140af80170c2e))) (q (q (w 0x20ac00b40258032 0x5dc0128620805b 0x4cc00f802d056a 0x8e0118005002e) (w 0x1c002814b002d 0x1e48480058046 0x25434781f70f15 0x5e32a86731362)) (q (w 0x1a4c49c86b70f69 0x8e32c80c1020e 0x119c0df82610ae5 0x19c3738aa50e6a) (w 0x256c011809f1272 0x196433b80c10d02 0x153c03240238032 0x13c2b385bf0bbe)))))))) (q (q (q (q (q (q (w 0x19bc33a88e71272 0x9604f80191392 0x21ea016c3df1129 0x1a8c395802f805e) (w 0x5a019c09f0032 0x9404f81f70eca 0x185c30e80190046 0x3d42118a030552)) (q (w 0x240c044800d098a 0x6400383d707fa 0xba00bc01f000a 0x15fc2c1854f0e92) (w 0x1664018809f0032 0xf643c582610066 0x2a5c20b8164804b 0xbe00c80430126))) (q (q (w 0x187404f83df0dad 0x644e4866f005e 0x19e403086610c26 0xbe00b86730cee) (w 0x2417681bd0681 0x6c11288cb006e 0x4200dc4d708d2 0x27c009852704ce)) (q (w 0x6c30e80610c26 0x292409c80e88023 0x199c3318a4d0e8a 0xbc30980190022) (w 0x4600b801b00c2 0x19ac2ac809f0025 0x18400d861d0022 0x1a0a008c613002e)))) (q (q (q (w 0x942009ca95154a 0x166402a872b150e 0x4c13386e30f0e 0x1cac03f401383ee) (w 0x189413386e30b32 0x138c09f401b8032 0x1a0c02a836d0016 0x4fa005c1f70d22)) (q (w 0x1c9c07b8a870832 0x2b0402c402f83ee 0x92c0e1802f0096 0x1b3403587950216) (w 0x1b8c2cc859b0b3a 0x640fb800b04ce 0x16c02480cc8017 0x11bc177848301a2))) (q (q (w 0x160c2ec874908e6 0x1a5454a85e50afe 0x1b34029402f8696 0xbc13386e30b32) (w 0xe4232810d035a 0x26c00584d9007a 0x5c002801b0126 0x6430c81f70022)) (q (w 0x2a5401286908017 0x27c00c81f70d2a 0x1a3420c87108037 0x1a8c019870910f6) (w 0x1b8c3c385990b3e 0x187404f801b04ce 0x7dc00b80110016 0x2e30b80190c32))))) (q (q (q (q (w 0x1b8c0ba848107cd 0x193426a86570cb6 0x4400b800b0c9e 0x1bfa005c6230032) (w 0x764197801f023e 0x2232008c221000a 0xd2c0108673034a 0x16cc067801900aa)) (q (w 0x13435185c70ad2 0x27cc53280a6802f 0x6e00286970d1e 0x2bc240818914c9) (w 0x195c32d8a2503ee 0x6c00b864f0caa 0xd2c03a8011003e 0x7400c800b019e))) (q (q (w 0x1420480068017 0x1e200bc00b0023 0x6426784bf0076 0x4c011401b810a) (w 0x6a010c09f0032 0x1b0400740238082 0x285c28484fd0552 0x1cc1c0808b127e)) (q (w 0x188c06980130126 0xfdc01381f900da 0x3e00280850032 0x3c30e80230041) (w 0x186400b800b010a 0x384308400f8c2e 0x187404f8a8f03ce 0x1400c80010332)))) (q (q (q (w 0x2c00b800f010a 0x1862000c6130c2e 0x20a415480930e02 0x7840d6817114c6) (w 0x1342b48581061e 0x1a6406789b90696 0x400e86130032 0x2e14180048003)) (q (w 0x12007c6ef0001 0xfc099800f0192 0x6ac4a940018002 0x543e5876a801f) (w 0x1d9430f40138266 0x108c15486990c32 0x240c201800d1342 0x64005800707ae))) (q (q (w 0x19fa003c50d000a 0x12042148709143a 0x1b8c45886110b3e 0x10a4037400b84ce) (w 0x2c331863d0cd2 0x1e74311861f0c4a 0x1a1c34c8001000a 0x3600c801f0c32)) (q (w 0x1cfc240800b0cd1 0x1a1c34c862507be 0x3430e861f0c32 0x2e00f8019000e) (w 0x36002814901ad 0x4006800b0c45 0x2407c802a8017 0xe408681bd10da)))))) (q (w 0x136400280ad00be 0x18940f3802c8013 0x2430e861f0c42 0x6400386990c32) (w 0x188c000800b003e 0xf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1573022),(1,1761313),(2,152),(3,1080987068757622816),(7,932333094467477650),(8,2040033),(9,8265073695708532645921),(12,46),(13,1117025213840097452),(14,241),(15,231),(19,14832820430),(20,1753281),(48,207),(49,108203325476538537428508710),(65,1085491220020101280),(66,1892577),(75,1085491218744606873),(82,87971601793039),(89,1810647),(94,1949889),(99,1117025214175510701),(113,1013428126611669145),(118,704545),(171,132506252411040),(207,123158188490785),(243,136352328237113),(256,123709823844512),(259,1661915126066003982),(302,12282396840),(312,100617461899414),(425,255041945181199821217651351566),(682,3547439),(700,123708950962329),(805,299615645461810701747874029590),(835,131956429406289),(844,131954280636463),(848,2941249),(881,11806425149669892284448),(912,15101305032),(914,106115288629401),(939,123705729687699),(1101,15839494337),(1105,990898033511366809),(1132,12953403546),(1158,1802413),(1216,14765400237),(1245,113260301246479),(1272,1013397337601654926),(1297,12953518256),(1351,126456051392551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573984 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x1a1c1a980f30149 0x188434c819f0c36 0x4cc07686170026 0x40028019000e) (w 0x802003c01d003e 0x2600283f70166 0x1b8c17986a108e1 0x2a3c30d86210902)) (q (w 0x64312862303ce 0x187400f86190022 0x142bc81510012 0x31a004c001000e) (w 0x25c00d87211302 0x440a8801f0012 0x260008007000a 0x55c39084010105))) (q (q (w 0x214003400b812e 0x186c0318620801b 0x27c2009c623151e 0x192c0f080930092) (w 0x4c17985df0aaa 0x188c547861b0c42 0x99c00280ed0d32 0x185c00c800d0c32)) (q (w 0x400380110c4a 0x1c0a8800b0012 0x54400780050002 0x400280070eae) (w 0x9c413c825c800f 0x1c11080ab04b2 0x12000c0050002 0x1e00082b71146)))) (q (q (w 0x39c0f8820709d1 0x129c39288d91446 0x2cc44d890d0976 0x2f400e86870c46) (w 0x644dd80290006 0x1a001c0050002 0x14001814f004e 0xe03080010052)) (q (w 0xc0ad80e30051 0x1000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h8 h59 h61 h72 h95 h109 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u45 := (R (R (R Z3908 u8 8) u72 72) u109 109)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u53 := (R u63 (R u61 (R u45 Z3138 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have u93 := (R (R (R Z3902 u8 8) u29 29) u72 72)
  have u117 := (R (R (R Z3913 u8 8) u53 53) u72 72)
  have u121 := (R (R (R Z3915 u8 8) u57 57) u72 72)
  have u126 := (R (R (R Z3917 u8 8) u62 62) u72 72)
  have good : Claims4 f s2573984 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1213,Z2262,Z3862⟩,⟨(R u65 Z450 65),Z1433,Z2652,Z4110⟩,⟨Z694,Z1790,(R (R (R u121 Z2959 121) u123 123) u125 125),Z694⟩,⟨Z953,(R Z2060 u72 72),Z3540,Z953⟩⟩,⟨⟨Z139,(R u121 (R u93 Z1274 93) 121),(R (R u45 Z2298 45) u47 47),(R (R Z3912 u8 8) u72 72)⟩,⟨Z536,(R (R (R u93 Z1496 93) u95 95) u125 125),(R Z2697 u114 114),Z536⟩,⟨Z757,(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),Z757⟩,⟨(R u82 Z1008 82),(R u98 Z2152 98),Z3619,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1329 82),(R u127 Z2425 127),Z3949⟩,⟨Z558,(R u126 (R u93 Z1536 93) 126),(R u117 Z2782 117),Z558⟩,⟨Z789,(R u98 Z1937 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z789⟩,⟨(R u18 Z1081 18),Z2203,Z3733,(R u18 Z1081 18)⟩⟩,⟨⟨Z345,Z1395,(R Z2486 u128 128),Z4035⟩,⟨Z615,(R (R Z1656 u95 95) u128 128),(R u127 Z2852 127),Z615⟩,⟨(R Z827 u72 72),Z2008,Z3452,(R Z827 u72 72)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2230,Z3794,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1229 u72 72),Z2268,Z3868⟩,⟨Z486,Z1439,(R Z2670 u50 50),Z4120⟩,⟨Z716,(R Z1795 u97 97),Z2965,Z716⟩,⟨(R Z966 u81 81),Z2064,Z3561,(R Z966 u81 81)⟩⟩,⟨⟨Z187,(R u18 Z1290 18),(R u45 Z2333 45),Z3919⟩,⟨Z543,Z1500,(R u117 Z2732 117),Z543⟩,⟨(R Z771 u95 95),(R u98 Z1841 98),(R (R Z3119 u123 123) u128 128),(R Z771 u95 95)⟩,⟨(R u82 Z1012 82),(R u98 Z2160 98),Z3639,(R u82 Z1012 82)⟩⟩,⟨⟨Z300,Z1341,Z2435,Z3957⟩,⟨Z562,(R u126 Z1542 126),(R u126 Z2793 126),Z562⟩,⟨Z804,(R u98 Z1948 98),Z3325,Z804⟩,⟨(R u82 Z1103 82),Z2214,Z3760,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z351 u72 72),Z1404,(R u121 (R u117 Z2525 117) 121),Z4044⟩,⟨(R u45 Z622 45),(R u98 Z1736 98),(R (R Z2883 u55 55) u64 64),(R u45 Z622 45)⟩,⟨(R u82 Z906 82),Z2013,Z3464,(R u82 Z906 82)⟩,⟨(R Z1177 u95 95),Z2240,Z3826,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1234 u72 72),Z2273,(R (R Z3896 u8 8) u72 72)⟩,⟨(R Z510 u66 66),Z1443,Z2682,Z4139⟩,⟨Z724,(R u34 Z1811 34),(R u121 Z2995 121),Z724⟩,⟨(R u18 Z981 18),(R u121 Z2106 121),Z3578,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1306 18),Z2370,Z3929⟩,⟨Z547,(R u93 Z1527 93),(R (R u117 Z2747 117) u125 125),Z547⟩,⟨(R Z776 u95 95),(R u45 Z1867 45),(R u126 Z3221 126),(R Z776 u95 95)⟩,⟨(R u93 Z1051 93),Z2185,Z3683,(R u93 Z1051 93)⟩⟩,⟨⟨Z318,(R (R Z1366 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3969⟩,⟨Z588,(R (R Z1628 u31 31) u64 64),(R u127 Z2837 127),Z588⟩,⟨Z810,(R (R Z1982 u47 47) u55 55),Z3335,Z810⟩,⟨(R u82 Z1114 82),(R Z2220 u123 123),Z3764,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1423,(R (R Z2619 u55 55) u59 59),Z4068⟩,⟨Z645,Z1751,(R Z2907 u128 128),Z645⟩,⟨Z917,Z2039,Z3489,Z917⟩,⟨Z1182,Z2253,Z3831,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u121 Z1265 121),(R u61 (R u45 Z2286 45) 61),(R (R Z3903 u8 8) u72 72)⟩,⟨Z522,(R u93 Z1478 93),Z2692,Z522⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1827 98),(R u126 Z3004 126),(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z998 82),(R u34 Z2137 34),Z3614,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1322 82),(R Z2377 u109 109),Z3938⟩,⟨Z554,(R u93 Z1532 93),(R (R u117 Z2752 117) u125 125),Z554⟩,⟨Z781,Z1905,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z781⟩,⟨(R u117 (R u93 Z1064 93) 117),(R (R Z2196 u47 47) u59 59),Z3716,(R u117 (R u93 Z1064 93) 117)⟩⟩,⟨⟨Z341,(R (R Z1390 u95 95) u123 123),Z2465,Z3977⟩,⟨Z610,Z1644,(R u127 (R u117 Z2846 117) 127),Z610⟩,⟨Z819,Z1993,Z3424,Z819⟩,⟨Z1126,Z2224,Z3787,Z1126⟩⟩,⟨⟨(R u65 Z443 65),Z1428,(R Z2642 u123 123),Z4077⟩,⟨(R u93 Z656 93),(R Z1770 u33 33),(R u121 Z2946 121),(R u93 Z656 93)⟩,⟨Z949,Z2045,Z3517,Z949⟩,⟨Z1197,Z2257,Z3854,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1215,Z2265,Z3863⟩,⟨(R u65 Z452 65),Z1436,Z2653,Z4112⟩,⟨Z701,Z1792,(R (R (R u121 Z2960 121) u123 123) u125 125),Z701⟩,⟨Z960,(R Z2061 u72 72),Z3542,Z960⟩⟩,⟨⟨Z175,(R u121 Z1277 121),Z2329,(R (R Z3914 u8 8) u72 72)⟩,⟨Z539,(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z2699 u114 114),Z539⟩,⟨Z763,(R u98 Z1838 98),(R (R Z3094 u59 59) u64 64),Z763⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3620,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1331 82),(R u127 Z2427 127),Z3950⟩,⟨Z559,Z1538,(R u117 Z2783 117),Z559⟩,⟨Z790,(R u98 Z1938 98),Z3317,Z790⟩,⟨(R u18 Z1083 18),Z2207,Z3735,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z348 u72 72),Z1399,(R Z2487 u128 128),Z4038⟩,⟨Z616,(R (R Z1657 u95 95) u128 128),Z2859,Z616⟩,⟨(R Z828 u72 72),Z2009,Z3460,(R Z828 u72 72)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2231,Z3800,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1231 u72 72),Z2269,Z3875⟩,⟨Z488,Z1440,(R Z2671 u50 50),Z4122⟩,⟨Z720,(R Z1796 u97 97),(R (R (R Z2990 u50 50) u57 57) u62 62),Z720⟩,⟨(R Z967 u81 81),(R u45 Z2065 45),Z3572,(R Z967 u81 81)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u18 Z1293 18),(R u126 Z2367 126),Z3923⟩,⟨Z544,Z1512,(R u117 Z2733 117),Z544⟩,⟨(R Z773 u95 95),Z1850,(R (R Z3120 u123 123) u128 128),(R Z773 u95 95)⟩,⟨Z1021,(R u98 Z2161 98),Z3641,Z1021⟩⟩,⟨⟨Z314,(R Z1362 u31 31),(R (R Z2456 u47 47) u64 64),Z3959⟩,⟨Z563,(R u126 Z1546 126),(R u126 Z2794 126),Z563⟩,⟨Z806,Z1958,Z3327,Z806⟩,⟨(R u82 Z1107 82),(R Z2217 u123 123),Z3761,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z414 1),Z1407,Z2594,Z4046⟩,⟨(R u45 Z625 45),(R u98 Z1739 98),(R (R Z2884 u55 55) u64 64),(R u45 Z625 45)⟩,⟨(R u82 Z907 82),Z2016,Z3465,(R u82 Z907 82)⟩,⟨(R Z1179 u95 95),Z2242,Z3828,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1235,Z2275,(R (R Z3897 u8 8) u72 72)⟩,⟨Z512,Z1444,Z2683,Z4154⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1812 34),(R u126 (R u121 Z2997 121) 126),(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z983 18),(R (R Z2112 u97 97) u109 109),Z3579,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1308 18),(R u126 Z2371 126),Z3931⟩,⟨Z548,(R u93 Z1528 93),(R (R u117 Z2748 117) u125 125),Z548⟩,⟨Z777,(R u117 Z1881 117),(R u126 Z3222 126),Z777⟩,⟨(R u93 Z1057 93),(R (R Z2191 u47 47) u59 59),Z3684,(R u93 Z1057 93)⟩⟩,⟨⟨Z319,(R (R Z1367 u31 31) u59 59),(R Z2461 u64 64),Z3970⟩,⟨Z590,(R (R Z1629 u31 31) u64 64),(R u127 Z2840 127),Z590⟩,⟨Z813,(R (R Z1983 u47 47) u55 55),Z3337,Z813⟩,⟨(R u82 Z1115 82),(R Z2221 u123 123),Z3765,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1424,(R (R Z2620 u55 55) u59 59),Z4070⟩,⟨(R u93 Z647 93),Z1763,(R Z2909 u128 128),(R u93 Z647 93)⟩,⟨Z922,Z2040,Z3493,Z922⟩,⟨Z1184,Z2254,Z3832,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u93 Z1267 93),(R u61 (R u45 Z2293 45) 61),(R (R Z3906 u8 8) u72 72)⟩,⟨Z524,(R u93 Z1479 93),Z2693,Z524⟩,⟨Z751,(R u98 Z1828 98),(R u126 Z3010 126),Z751⟩,⟨(R u82 Z999 82),(R u98 Z2145 98),Z3616,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),(R u127 Z2414 127),Z3940⟩,⟨Z555,(R u126 (R u93 Z1533 93) 126),Z2753,Z555⟩,⟨Z783,(R u34 Z1922 34),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z783⟩,⟨(R u117 Z1065 117),Z2197,Z3719,(R u117 Z1065 117)⟩⟩,⟨⟨Z342,(R (R Z1392 u95 95) u123 123),(R Z2482 u128 128),Z3979⟩,⟨Z612,(R Z1653 u95 95),(R u127 (R u117 Z2847 117) 127),Z612⟩,⟨Z822,Z1999,Z3432,Z822⟩,⟨Z1129,Z2226,Z3789,Z1129⟩⟩,⟨⟨(R u65 Z446 65),Z1429,(R Z2645 u123 123),Z4103⟩,⟨(R u93 Z658 93),Z1777,(R u121 Z2947 121),(R u93 Z658 93)⟩,⟨Z950,Z2051,Z3524,Z950⟩,⟨Z1200,Z2258,Z3858,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,Z2266,Z3864⟩,⟨Z460,Z1437,Z2655,Z4115⟩,⟨Z704,(R Z1793 u97 97),(R (R (R u121 Z2961 121) u123 123) u125 125),Z704⟩,⟨Z962,(R Z2062 u72 72),Z3543,Z962⟩⟩,⟨⟨Z176,(R u121 (R u93 Z1280 93) 121),(R u45 Z2330 45),(R (R Z3916 u8 8) u72 72)⟩,⟨Z541,(R (R u93 Z1498 93) u125 125),(R u117 Z2727 117),Z541⟩,⟨Z765,(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),Z765⟩,⟨(R u82 Z1010 82),(R u98 Z2157 98),Z3632,(R u82 Z1010 82)⟩⟩,⟨⟨Z293,(R u82 Z1332 82),(R u127 Z2428 127),Z3952⟩,⟨Z560,(R u126 Z1539 126),(R u126 (R u117 Z2787 117) 126),Z560⟩,⟨Z793,(R u98 Z1942 98),Z3318,Z793⟩,⟨(R u18 Z1087 18),Z2209,Z3756,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z349 u72 72),Z1400,Z2488,Z4039⟩,⟨Z617,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2880 u55 55) u64 64),Z617⟩,⟨(R Z829 u72 72),Z2010,Z3462,(R Z829 u72 72)⟩,⟨Z1156,Z2233,Z3813,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1232 u72 72),Z2270,Z3881⟩,⟨Z498,Z1441,Z2679,Z4135⟩,⟨Z721,Z1799,(R u126 (R u121 Z2992 121) 126),Z721⟩,⟨(R u18 Z971 18),(R u45 Z2077 45),Z3575,(R u18 Z971 18)⟩⟩,⟨⟨Z194,(R u18 Z1297 18),Z2368,Z3925⟩,⟨Z545,Z1514,(R u117 Z2739 117),Z545⟩,⟨(R Z774 u95 95),Z1852,(R (R Z3122 u123 123) u128 128),(R Z774 u95 95)⟩,⟨Z1023,(R u98 Z2163 98),Z3651,Z1023⟩⟩,⟨⟨Z316,(R (R Z1363 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3964⟩,⟨Z564,Z1606,(R u126 Z2799 126),Z564⟩,⟨Z807,Z1959,Z3328,Z807⟩,⟨(R u82 Z1109 82),Z2218,Z3762,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1413,(R (R Z2615 u55 55) u59 59),Z4048⟩,⟨(R u45 Z631 45),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2898,(R u45 Z631 45)⟩,⟨(R u82 Z910 82),Z2019,Z3467,(R u82 Z910 82)⟩,⟨(R Z1180 u95 95),Z2250,Z3829,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1260 u17 17) u29 29) u57 57),(R u61 (R u45 Z2282 45) 61),(R (R Z3900 u8 8) u72 72)⟩,⟨Z518,Z1445,Z2690,Z4156⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1813 34),(R u126 (R u121 Z2998 121) 126),(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z985 18),(R u34 Z2128 34),Z3602,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1316 82),(R u126 Z2374 126),Z3934⟩,⟨Z550,(R u93 Z1529 93),(R (R u117 Z2750 117) u125 125),Z550⟩,⟨Z778,(R u117 Z1894 117),(R u126 Z3223 126),Z778⟩,⟨(R u117 (R u93 Z1058 93) 117),(R (R Z2193 u47 47) u59 59),Z3686,(R u117 (R u93 Z1058 93) 117)⟩⟩,⟨⟨Z320,Z1370,Z2462,Z3972⟩,⟨Z597,(R (R Z1630 u31 31) u64 64),(R u127 Z2841 127),Z597⟩,⟨Z815,(R (R Z1984 u47 47) u55 55),Z3339,Z815⟩,⟨(R u82 Z1120 82),(R Z2222 u123 123),Z3773,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1425,Z2633,Z4073⟩,⟨(R u93 Z650 93),Z1765,(R Z2910 u128 128),(R u93 Z650 93)⟩,⟨Z935,Z2042,Z3495,Z935⟩,⟨Z1187,Z2255,Z3848,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u121 (R u93 Z1268 93) 121),(R u61 (R u45 Z2295 45) 61),(R (R Z3907 u8 8) u72 72)⟩,⟨Z529,(R u93 Z1490 93),(R Z2694 u114 114),Z529⟩,⟨Z754,(R u98 Z1829 98),Z3071,Z754⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3617,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1325 82),(R u127 Z2416 127),Z3944⟩,⟨Z556,(R u93 Z1534 93),(R (R (R Z2778 u50 50) u53 53) u62 62),Z556⟩,⟨Z784,(R u98 Z1932 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z784⟩,⟨(R u117 (R u93 Z1069 93) 117),Z2200,Z3722,(R u117 (R u93 Z1069 93) 117)⟩⟩,⟨⟨Z343,(R (R Z1393 u95 95) u123 123),(R Z2484 u128 128),Z4017⟩,⟨Z613,(R (R Z1654 u95 95) u128 128),(R u127 Z2849 127),Z613⟩,⟨(R Z824 u72 72),Z2003,Z3434,(R Z824 u72 72)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2228,Z3791,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z447 65),Z1430,(R Z2646 u123 123),Z4105⟩,⟨(R Z666 u109 109),Z1780,(R u121 Z2948 121),(R Z666 u109 109)⟩,⟨Z951,Z2054,Z3536,Z951⟩,⟨Z1210,Z2259,Z3860,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1226,Z2267,Z3866⟩,⟨Z472,Z1438,Z2664,Z4118⟩,⟨Z713,(R Z1794 u97 97),(R (R (R u121 Z2964 121) u123 123) u125 125),Z713⟩,⟨(R Z964 u81 81),(R Z2063 u72 72),Z3560,(R Z964 u81 81)⟩⟩,⟨⟨Z177,Z1288,(R u45 Z2331 45),Z3918⟩,⟨Z542,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u117 Z2730 117),Z542⟩,⟨Z768,(R u98 Z1840 98),(R (R Z3118 u123 123) u128 128),Z768⟩,⟨(R u82 Z1011 82),(R u98 Z2158 98),Z3635,(R u82 Z1011 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u82 Z1334 82),(R Z2430 u109 109),Z3955⟩,⟨Z561,(R u126 Z1541 126),(R u126 (R u117 Z2788 117) 126),Z561⟩,⟨Z796,(R u98 Z1943 98),Z3319,Z796⟩,⟨(R u18 Z1094 18),Z2211,Z3758,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z350 u72 72),Z1401,(R (R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53) u57 57),Z4041⟩,⟨Z618,(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64),Z618⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2011,Z3463,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1176 u95 95),Z2235,Z3823,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1233 u72 72),Z2271,(R (R Z3895 u8 8) u72 72)⟩,⟨(R Z509 u66 66),Z1442,Z2680,Z4137⟩,⟨Z723,(R u34 Z1801 34),(R u121 Z2994 121),Z723⟩,⟨(R u18 Z972 18),(R u121 Z2093 121),Z3577,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1299 18),(R u126 Z2369 126),Z3928⟩,⟨Z546,(R (R Z1525 u29 29) u62 62),(R u117 Z2745 117),Z546⟩,⟨(R Z775 u95 95),(R u45 Z1854 45),(R u126 Z3220 126),(R Z775 u95 95)⟩,⟨(R (R (R Z1048 u17 17) u29 29) u53 53),Z2170,Z3680,(R (R (R Z1048 u17 17) u29 29) u53 53)⟩⟩,⟨⟨Z317,(R (R Z1364 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3966⟩,⟨Z565,Z1617,(R u127 (R u117 Z2834 117) 127),Z565⟩,⟨Z809,(R (R Z1979 u47 47) u55 55),Z3333,Z809⟩,⟨(R u82 Z1113 82),(R Z2219 u123 123),Z3763,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1421,(R (R Z2616 u55 55) u59 59),Z4067⟩,⟨(R u45 Z633 45),Z1746,(R Z2906 u128 128),(R u45 Z633 45)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2025,Z3488,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1181 u95 95),Z2252,Z3830,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u93 Z1262 93),(R u61 (R u45 Z2284 45) 61),(R (R Z3901 u8 8) u72 72)⟩,⟨Z519,Z1446,Z2691,Z4163⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1826 98),(R u126 Z3003 126),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3613,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1319 82),(R u126 Z2375 126),Z3936⟩,⟨Z551,(R u126 (R u93 Z1530 93) 126),(R (R u117 Z2751 117) u125 125),Z551⟩,⟨Z780,(R (R Z1900 u97 97) u109 109),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z780⟩,⟨(R u93 Z1063 93),(R (R Z2195 u47 47) u59 59),Z3688,(R u93 Z1063 93)⟩⟩,⟨⟨Z340,(R (R Z1389 u95 95) u123 123),Z2463,Z3975⟩,⟨Z603,(R (R Z1631 u31 31) u64 64),(R u127 (R u117 Z2843 117) 127),Z603⟩,⟨Z816,Z1990,Z3341,Z816⟩,⟨(R u82 Z1121 82),Z2223,Z3784,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1426,(R Z2641 u123 123),Z4075⟩,⟨(R u93 Z652 93),(R Z1768 u33 33),(R Z2911 u128 128),(R u93 Z652 93)⟩,⟨Z948,Z2043,Z3496,Z948⟩,⟨Z1191,Z2256,Z3849,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u93 Z1273 93),(R u61 (R u45 Z2296 45) 61),(R (R Z3909 u8 8) u72 72)⟩,⟨Z531,(R (R (R u93 Z1495 93) u95 95) u125 125),(R Z2696 u114 114),Z531⟩,⟨Z755,(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),Z755⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3618,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1328 82),(R u127 Z2418 127),Z3946⟩,⟨Z557,(R u126 (R u93 Z1535 93) 126),(R u126 (R u117 Z2781 117) 126),Z557⟩,⟨Z787,(R u98 Z1936 98),(R u127 Z3260 127),Z787⟩,⟨(R u18 Z1077 18),Z2201,Z3724,(R u18 Z1077 18)⟩⟩,⟨⟨Z344,Z1394,(R Z2485 u128 128),Z4030⟩,⟨Z614,(R (R Z1655 u95 95) u128 128),(R u127 Z2850 127),Z614⟩,⟨(R Z825 u72 72),Z2005,Z3439,(R Z825 u72 72)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2229,Z3792,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z449 65),Z1432,Z2647,Z4108⟩,⟨Z671,Z1781,(R u121 Z2958 121),Z671⟩,⟨Z952,(R Z2059 u72 72),Z3539,Z952⟩,⟨Z1212,Z2261,Z3861,Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
