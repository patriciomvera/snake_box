import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (lf 90119) (lf 1433647) (lf 14832836821) (lf 3482023)) (node (lf 7674638247921714299016) (lf 136902151184565) (lf 51133398294557) (lf 3457359)) (node (lf 102815008792731) (lf 1630279) (lf 136905372803303) (lf 117657945423896)) (node (lf 1417385) (lf 14832738445) (lf 134706483716275) (lf 136352327729216))) (node (node (lf 11208417415) (lf 62125695688721) (lf 118761685827734) (lf 3490079)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 123709890928797) (lf 3473761)) (node (lf 8043618172539944263826) (lf 5973352521) (lf 15906726059) (lf 131951865233436)) (node (lf 3825541159) (lf 62128917192781) (lf 139104933028053) (lf 131956025983066))) (node (node (lf 11476787339) (lf 8855234388183685070992) (lf 136904298930391) (lf 3457327)) (node (lf 118208171548823) (lf 68723839311925) (lf 193520556769360) (lf 3457393)) (node (lf 157232243359758) (lf 50033081278475) (lf 139104396091597) (lf 113261375242286)) (node (lf 58827026571307) (lf 132506252353737) (lf 8121032761) (lf 58827026571307))) (node (node (lf 43433863667727) (lf 12416622771) (lf 1558296054712647706) (lf 3506497)) (node (lf 119309428007049) (lf 139100905906333) (lf 7047274535) (lf 3383707)) (node (lf 10537345169) (lf 1053955576194228362) (lf 1974385) (lf 113262180548666)) (node (lf 3288703019) (lf 133605092909203) (lf 139104664527069) (lf 3288703019)))) (node (node (node (lf 1204359) (lf 1360113478899384334) (lf 1761367) (lf 3457297)) (node (lf 3422740499) (lf 136902151184537) (lf 68725987057741) (lf 3162451)) (node (lf 102814874558603) (lf 127008023060679) (lf 136905372803241) (lf 131951596797976)) (node (lf 1368103) (lf 1504246261309063238) (lf 134156727894194) (lf 123159127523406))) (node (node (lf 1122313) (lf 106114751783085) (lf 66526963769431) (lf 3227941)) (node (lf 954862087250813074) (lf 103366643761306) (lf 139103053717661) (lf 3342691)) (node (lf 51129237069837) (lf 14564270279) (lf 15772442795) (lf 105563719991326)) (node (lf 7046897705) (lf 62128917192721) (lf 1135043461982617780) (lf 128657893703776))) (node (node (lf 13624500363) (lf 1466419) (lf 136903762043033) (lf 3309875)) (node (lf 711652314142883974) (lf 95509714816837451367415836) (lf 15101305041) (lf 3309941)) (node (lf 10671546511) (lf 12175328519691929477130) (lf 1080994218401956012) (lf 1572928)) (node (lf 10994520702001000833034) (lf 8855378520966094717072) (lf 136905641238745) (lf 10994520702001000833034))) (node (node (lf 96216999387271) (lf 16443187381) (lf 121510733439131) (lf 3195205)) (node (lf 17044376608779) (lf 175926223011896) (lf 15638257891) (lf 1179664)) (node (lf 15100780689) (lf 5436448843) (lf 1657386792527724592) (lf 128655343566906)) (node (lf 7315365933) (lf 1089988771796639890) (lf 139104597410012) (lf 7315365933)))) (node (node (node (lf 2617368583) (lf 11745452175) (lf 5839151127) (lf 3375385)) (node (lf 5570453523) (lf 1531963) (lf 139103322218715) (lf 3359067)) (node (lf 120407194820755) (lf 127008023044231) (lf 1925227) (lf 1277980)) (node (lf 96218610196615) (lf 936862535504150670) (lf 68727597867123) (lf 136353267253326))) (node (node (lf 900812294652502150) (lf 106114751766673) (lf 66526963769417) (lf 3162407)) (node (lf 17044108140563) (lf 35738222026805) (lf 9298167940976811344028) (lf 3391851)) (node (lf 12684861595) (lf 15638077641) (lf 68727060930667) (lf 123155906297886)) (node (lf 12416589993) (lf 114912858316945) (lf 942183) (lf 128658296356966))) (node (node (lf 1171471) (lf 102266662445202) (lf 136904298930329) (lf 3391803)) (node (lf 31337759301653) (lf 139101174472891) (lf 194621209362531) (lf 3187075)) (node (lf 12953313437) (lf 120410282221707) (lf 1974447) (lf 1835104)) (node (lf 129205167038635) (lf 63228026216531) (lf 136905574121656) (lf 129205167038635))) (node (node (lf 113810124955787) (lf 1515577) (lf 120960977617050) (lf 3211591)) (node (lf 50029725442067) (lf 12953559217) (lf 15504007335) (lf 119856431841296)) (node (lf 15101075609) (lf 14027432139) (lf 1085497268139327664) (lf 138550948364346)) (node (lf 11611234445) (lf 7852433491) (lf 1139544861982818492) (lf 11611234445)))) (node (node (node (lf 10134560903) (lf 35737416622121) (lf 119311441649815) (lf 3522845)) (node (lf 14161207443) (lf 1414163272302936090) (lf 139103053766861) (lf 3539291)) (node (lf 120409073868947) (lf 1646665) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 126455112851590) (lf 44535523123217) (lf 136905641320661) (lf 131955757547606))) (node (node (lf 5033385995) (lf 132504104607913) (lf 123709622509781) (lf 3244331)) (node (lf 47830836371463) (lf 68723570860085) (lf 1843297) (lf 3244397)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 13429734148749316948012) (lf 136350046027806)) (node (lf 15637881001) (lf 132506252353743) (lf 2039929) (lf 136355146301546))) (node (node (lf 25840603750411) (lf 4094107701) (lf 1794139) (lf 3350935)) (node (lf 12416393367) (lf 139100906021021) (lf 16242262243) (lf 3416479)) (node (lf 15100797081) (lf 129206509461643) (lf 1892559) (lf 1982578)) (node (lf 837765199746654346) (lf 133605092925651) (lf 1711436585663037532) (lf 837765199746654346))) (node (node (lf 7600842263877932630150) (lf 66524816023593) (lf 53332555817045) (lf 3244363)) (node (lf 50029859659787) (lf 1679561) (lf 62129454243913) (lf 133050571571216)) (node (lf 1008911880117485712) (lf 14832771277) (lf 64329148424243) (lf 123158187999296)) (node (lf 12684992653) (lf 7852433429) (lf 3285391) (lf 12684992653))))) (node (node (node (node (lf 155655) (lf 26941189349391) (lf 16443449557) (lf 3514795)) (node (lf 1543675923) (lf 136901614280857) (lf 51133398229021) (lf 3490127)) (node (lf 120407194837147) (lf 56630687948871) (lf 136904835915977) (lf 119856968712216)) (node (lf 1482921) (lf 15906480269) (lf 134706483585203) (lf 138551351017536))) (node (node (lf 13355901063) (lf 62126769446957) (lf 118211594469526) (lf 3522847)) (node (lf 15944596496403) (lf 102816351084699) (lf 139103322218701) (lf 3490145)) (node (lf 8043618172539944263818) (lf 7047094345) (lf 130307900334251) (lf 138548935098396)) (node (lf 7046766631) (lf 62127843418129) (lf 139104933028021) (lf 136354072559706))) (node (node (lf 13624270987) (lf 8855301943827497320592) (lf 123709622509721) (lf 3506479)) (node (lf 118207768879239) (lf 35738221912093) (lf 1585320401323098192) (lf 3482023)) (node (lf 157232243326990) (lf 58829979607051) (lf 139104396091565) (lf 123156980039726)) (node (lf 58827831894059) (lf 123709085524113) (lf 8120901689) (lf 58827831894059))) (node (node (lf 87420906365067) (lf 12685058227) (lf 1558296054712582170) (lf 3522881)) (node (lf 7969822186296669536392) (lf 9298023808193998979228) (lf 6913024039) (lf 85771570872336)) (node (lf 12953297049) (lf 1053962173263995018) (lf 62129722499121) (lf 119859250413626)) (node (lf 4094009387) (lf 133605361344659) (lf 139104664527037) (lf 4094009387)))) (node (node (node (lf 1204363) (lf 1360112928808026126) (lf 5973401683) (lf 3490065)) (node (lf 5570224147) (lf 136901614182553) (lf 68725987057693) (lf 3277139)) (node (lf 120407060603019) (lf 118210990497927) (lf 136904835670185) (lf 136349643374616)) (node (lf 56628003282983) (lf 1504246261309063182) (lf 134156727763122) (lf 126457662455886))) (node (node (lf 92918464454791) (lf 97318524526737) (lf 53332287348761) (lf 3260709)) (node (lf 954862087519248530) (lf 846779546229620890) (lf 139103053652125) (lf 3309929)) (node (lf 51131384569869) (lf 15638012103) (lf 15772246187) (lf 113260301500446)) (node (lf 7046766601) (lf 101553310987325458780586000) (lf 991347) (lf 131956428636256))) (node (node (lf 7453250302387237781643) (lf 1378164161628233746) (lf 136904298930389) (lf 3473717)) (node (lf 963857191877664914) (lf 106115557187765) (lf 15101272273) (lf 3342709)) (node (lf 87421510402190) (lf 120410416455883) (lf 1974507) (lf 1687630)) (node (lf 10994736881380184383498) (lf 8855446076609906966672) (lf 136905641107641) (lf 10994736881380184383498))) (node (node (lf 113809185431687) (lf 12685058197) (lf 121510733373595) (lf 3227973)) (node (lf 32437673631771) (lf 175926223011888) (lf 128108608643271) (lf 102264245534736)) (node (lf 15101075613) (lf 6241755211) (lf 1657386792259289136) (lf 131953878499386)) (node (lf 7315234829) (lf 1089990970819895442) (lf 139104597409980) (lf 7315234829)))) (node (node (node (lf 4764852231) (lf 792729753094504590) (lf 5839052823) (lf 3522841)) (node (lf 12013707411) (lf 33539064422427) (lf 123709890977949) (lf 3391835)) (node (lf 102815008776331) (lf 1035945575865450695) (lf 59930564976683) (lf 102265050841116)) (node (lf 127004935774343) (lf 1712209) (lf 68727597867061) (lf 138552290541646))) (node (node (lf 900812294652559497) (lf 132504104607917) (lf 53332287234073) (lf 3211559)) (node (lf 17044108140551) (lf 35738222026797) (lf 9298167940976811278492) (lf 3457387)) (node (lf 14832345243) (lf 15638143177) (lf 68726792478797) (lf 126454441230366)) (node (lf 11879653513) (lf 123709085573321) (lf 942167) (lf 131956831289446))) (node (node (lf 25840603766799) (lf 133052988022930) (lf 136903761928345) (lf 3506491)) (node (lf 48932092846103) (lf 139100906021045) (lf 133606435250403) (lf 3219847)) (node (lf 15100797085) (lf 129206375243915) (lf 1925351) (lf 1884262)) (node (lf 102816082649227) (lf 63228026183699) (lf 136905573990584) (lf 102816082649227))) (node (node (lf 96217938911367) (lf 35737953542169) (lf 120960977551514) (lf 3293511)) (node (lf 32437539397643) (lf 12953526449) (lf 1044962122311188646) (lf 123154966773776)) (node (lf 15101075601) (lf 14832738507) (lf 1990771) (lf 113262583201856)) (node (lf 15906218155) (lf 6241853525) (lf 3162371) (lf 15906218155)))) (node (node (node (lf 13355786375) (lf 62125695688745) (lf 118211661586583) (lf 3359007)) (node (lf 12013756563) (lf 1414162721943142426) (lf 121510733389981) (lf 3318163)) (node (lf 120409073868939) (lf 5436416071) (lf 1630361895557480490) (lf 123155772080156)) (node (lf 126455515504774) (lf 62128917192783) (lf 136905641320629) (lf 136353804124246))) (node (node (lf 9597722763) (lf 132503030800529) (lf 136903762043093) (lf 3309867)) (node (lf 10256777027746147745798) (lf 68723570860077) (lf 1585320401323098192) (lf 3309933)) (node (lf 1302559) (lf 1663051) (lf 139104127639757) (lf 138549069316126)) (node (lf 15637749897) (lf 132506252353741) (lf 8121131097) (lf 138554169589866))) (node (node (lf 43432789794827) (lf 7852204085) (lf 51133398212635) (lf 3375425)) (node (lf 14563877015) (lf 139101174472885) (lf 1892455) (lf 3473789)) (node (lf 12953313425) (lf 129207314768011) (lf 1892527) (lf 2031736)) (node (lf 1053944579064430763) (lf 133605361361107) (lf 1711436585663037500) (lf 1053944579064430763))) (node (node (lf 7600842271574581174410) (lf 66524816023577) (lf 53332555817037) (lf 3342667)) (node (lf 50031738740763) (lf 1745097) (lf 62129454243881) (lf 138548129792016)) (node (lf 434217) (lf 15906513101) (lf 7718330451) (lf 126456722931776)) (node (lf 15906349229) (lf 14564368595) (lf 3293443) (lf 15906349229))))) (node (node (node (node (lf 141838208024582) (lf 1360113478899417126) (lf 14564368533) (lf 3547567)) (node (lf 5570207763) (lf 106115288604825) (lf 68725718605853) (lf 3539279)) (node (lf 102814874558611) (lf 12027736550504451858438) (lf 136904835915945) (lf 123155503644696)) (node (lf 1482925) (lf 8707854109071898132620) (lf 133605898215603) (lf 117661569302606))) (node (node (lf 13356032135) (lf 62126769446953) (lf 1777753) (lf 3178789)) (node (lf 29139004497941) (lf 103366643826858) (lf 123709890863261) (lf 3514795)) (node (lf 1286173) (lf 7047159881) (lf 130307900137643) (lf 1294366)) (node (lf 3825606697) (lf 62128917192777) (lf 1117027414004367540) (lf 138553095848026))) (node (node (lf 11476885643) (lf 8855301943827497287824) (lf 136903762043081) (lf 3522863)) (node (lf 118208171532435) (lf 68723839311917) (lf 123709890961617) (lf 3506545)) (node (lf 10671579287) (lf 12175256455500821782538) (lf 139104127393965) (lf 131953073193006)) (node (lf 58827026554891) (lf 8855446076609906966728) (lf 66528306077785) (lf 58827026554891))) (node (node (lf 113809185431691) (lf 16443154611) (lf 1558295504352788506) (lf 3547567)) (node (lf 1269787) (lf 1581121) (lf 56631493189671) (lf 86871082516496)) (node (lf 15100780697) (lf 1053962173398212746) (lf 1657386792527921232) (lf 123157785346106)) (node (lf 4094042157) (lf 1089990970954121427) (lf 139104664395965) (lf 4094042157)))) (node (node (node (lf 9799024774) (lf 11879702699) (lf 5973401671) (lf 3522833)) (node (lf 3422773267) (lf 864792845361676440) (lf 123709890978005) (lf 3342675)) (node (lf 120409073885339) (lf 127008023109831) (lf 1080992019110232232) (lf 138548666662936)) (node (lf 56628003266567) (lf 1504246261309030414) (lf 133605831098546) (lf 128656685744206))) (node (node (lf 110511187435657) (lf 106114751783081) (lf 66526426882073) (lf 3309861)) (node (lf 954862087519273109) (lf 102816283967642) (lf 9298167940976811344076) (lf 3342697)) (node (lf 10478164998020038606868) (lf 13490512009) (lf 1062978719843958954) (lf 117658348077086)) (node (lf 12416524455) (lf 123709085573325) (lf 991335) (lf 136354475212896))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 136903762026649) (lf 3211577)) (node (lf 963853893275631750) (lf 106115557187757) (lf 123709823844560) (lf 3252619)) (node (lf 10671595673) (lf 113813212455051) (lf 1974503) (lf 1753174)) (node (lf 102816082665643) (lf 8855446076609906933904) (lf 136904835801273) (lf 102816082665643))) (node (node (lf 96217938927759) (lf 16443220149) (lf 120410684874907) (lf 3293509)) (node (lf 50029859676187) (lf 175926222979120) (lf 15638257863) (lf 105562780467216)) (node (lf 12953264273) (lf 7315529805) (lf 16175145169) (lf 133053390143546)) (node (lf 11879686315) (lf 5973385299) (lf 139104597278908) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 119311441748167) (lf 3375389)) (node (lf 10403111059) (lf 1414163272303001642) (lf 139103053766869) (lf 3473755)) (node (lf 120407194820747) (lf 1035941177416278150) (lf 1630362445917470794) (lf 105563585773596)) (node (lf 95668787273862) (lf 53331750412365) (lf 13724918087124272185396) (lf 123159664394326))) (node (node (lf 1812062219) (lf 132503030833297) (lf 66526963769369) (lf 3309863)) (node (lf 47830836387863) (lf 35738222026781) (lf 9298154428528259072156) (lf 3506539)) (node (lf 12684861589) (lf 14564270217) (lf 68726792478765) (lf 128653464518686)) (node (lf 15637815465) (lf 132505178595529) (lf 843863) (lf 138553901154406))) (node (node (lf 43432789811215) (lf 4094074931) (lf 8265118743802991411352) (lf 3522875)) (node (lf 10330573028832560988180) (lf 103916399599773) (lf 15705358563) (lf 3375485)) (node (lf 10671562897) (lf 129207314800843) (lf 1925327) (lf 1917034)) (node (lf 129205167055019) (lf 12470512451469814947858) (lf 1121530463204868280) (lf 129205167055019))) (node (node (lf 113810124955783) (lf 66524816023605) (lf 120410617757850) (lf 3342663)) (node (lf 50031738724379) (lf 106115490054320) (lf 1908841) (lf 128652524994576)) (node (lf 1008893188419813520) (lf 15906480331) (lf 7852679267) (lf 117660629778496)) (node (lf 12685025453) (lf 7852466261) (lf 3187075) (lf 12685025453)))) (node (node (node (lf 10134610055) (lf 35737416622097) (lf 118761685926086) (lf 3408159)) (node (lf 14161240211) (lf 103916399648939) (lf 139103053766813) (lf 3375457)) (node (lf 6862900449933387776138) (lf 5973286983) (lf 15906726115) (lf 126454307012636)) (node (lf 1384489) (lf 53331750412305) (lf 139104664576213) (lf 123159932829786))) (node (node (lf 13624254603) (lf 7084346957107568115856) (lf 119311441764505) (lf 3359023)) (node (lf 118207768879251) (lf 68723570860061) (lf 193520556802136) (lf 3375473)) (node (lf 17044242358287) (lf 58829979623499) (lf 139104127639725) (lf 1425454)) (node (lf 8560118009301034123400) (lf 123709085556881) (lf 8121131065) (lf 136355548954736))) (node (node (lf 25840603750407) (lf 7852236853) (lf 1558296054712647754) (lf 3408193)) (node (lf 14563877013) (lf 139101174472877) (lf 7047274595) (lf 3506557)) (node (lf 15100797073) (lf 1053962173398221003) (lf 1695919) (lf 2064508)) (node (lf 1053937981860438154) (lf 133605361377491) (lf 1711436585662906428) (lf 1053937981860438154))) (node (node (lf 10035389090457605750796) (lf 11511308765289616048152) (lf 68725987057755) (lf 3359055)) (node (lf 50031738707987) (lf 1745101) (lf 66528037642281) (lf 1245208)) (node (lf 434221) (lf 14027432077) (lf 7718330419) (lf 128655746220096)) (node (lf 15906218125) (lf 14832804051) (lf 3326211) (lf 15906218125))))) (node (node (node (node (lf 1138823) (lf 1360113478899417102) (lf 16443482325) (lf 3383707)) (node (lf 1812127763) (lf 136902151184553) (lf 68725987057749) (lf 3342673)) (node (lf 120407060603027) (lf 118211393167559) (lf 136905372803273) (lf 128653061865496)) (node (lf 12081004712) (lf 1695823) (lf 134156727894226) (lf 119860592590926))) (node (node (lf 7305658333200028598407) (lf 62126769446929) (lf 53332287348821) (lf 3195173)) (node (lf 954848893111279762) (lf 103366643826842) (lf 139103322218653) (lf 3539297)) (node (lf 33537051025421) (lf 14027399367) (lf 15772442827) (lf 102265185058846)) (node (lf 7046832169) (lf 62127843385361) (lf 1135041812513849524) (lf 126458870415456))) (node (node (lf 13624369291) (lf 8855301943827363070096) (lf 119311441666201) (lf 3162419)) (node (lf 118208171532423) (lf 68723839311901) (lf 15101305049) (lf 3539313)) (node (lf 10671579279) (lf 12175328513094859710474) (lf 1135039063399415980) (lf 1523770)) (node (lf 58827831861259) (lf 8265082710607389065360) (lf 66527500640313) (lf 58827831861259))) (node (node (lf 87420906365063) (lf 12685090997) (lf 121510733439179) (lf 3178821)) (node (lf 17044376608787) (lf 1441187618913452080) (lf 6912794663) (lf 95667175669776)) (node (lf 12953297041) (lf 1679437) (lf 1657386792527921200) (lf 126456320278586)) (node (lf 7315267629) (lf 981902380739747986) (lf 139104127525053) (lf 7315267629)))) (node (node (node (lf 1105927) (lf 11745452199) (lf 5973401623) (lf 3211543)) (node (lf 5570256915) (lf 1116994424494424216) (lf 123709890977997) (lf 3211609)) (node (lf 102815008776339) (lf 118211393151111) (lf 1117020816129196200) (lf 86871887822876)) (node (lf 1324114368224616454) (lf 1504245711217672206) (lf 2007157) (lf 131955220676686))) (node (node (lf 900803498022609030) (lf 97318524493969) (lf 53332287332377) (lf 3326245)) (node (lf 1237015) (lf 1548349) (lf 8265136760400524181660) (lf 3359083)) (node (lf 10478164998020038606860) (lf 14564335817) (lf 1941613) (lf 119857371365406)) (node (lf 15637749927) (lf 132505178595533) (lf 991319) (lf 138553498501216))) (node (node (lf 774704907479523466) (lf 133603213598867) (lf 136904298930377) (lf 3359035)) (node (lf 1253401) (lf 106115557187741) (lf 1859683) (lf 3342711)) (node (lf 10671595665) (lf 129207314784459) (lf 1974479) (lf 1785946)) (node (lf 102815948431499) (lf 1728595) (lf 136905574121688) (lf 102815948431499))) (node (node (lf 96217938911371) (lf 9002857885867424759956) (lf 120960977617098) (lf 3342661)) (node (lf 32437539397651) (lf 12953559225) (lf 15504007367) (lf 113259361976336)) (node (lf 15100747921) (lf 7315628109) (lf 16175145137) (lf 136351925076026)) (node (lf 12684992683) (lf 6241820755) (lf 139104060407996) (lf 12684992683)))) (node (node (node (lf 4764917767) (lf 35737416622125) (lf 119311441748119) (lf 3490077)) (node (lf 12013723795) (lf 1414163272303001626) (lf 121510733455517) (lf 3490139)) (node (lf 120409073901723) (lf 1035945575462789254) (lf 1630362445917470762) (lf 113260167282716)) (node (lf 126455515512999) (lf 53331750412361) (lf 139104933028083) (lf 128657222615126))) (node (node (lf 2885902347) (lf 106114751733905) (lf 103972048106303450790821912) (lf 3326247)) (node (lf 47830836371475) (lf 68723839311931) (lf 9298167940976408625308) (lf 3539307)) (node (lf 14832607389) (lf 15638012041) (lf 68727060930605) (lf 131951999451166)) (node (lf 12416524425) (lf 114912858284177) (lf 1684412238985478230) (lf 131957099724906))) (node (node (lf 43433863553039) (lf 7852171315) (lf 9150593986187708924056) (lf 3277117)) (node (lf 10330573028832560988168) (lf 139100906021037) (lf 16242229475) (lf 3391869)) (node (lf 12953313433) (lf 120410416439435) (lf 1925295) (lf 1966192)) (node (lf 129205167022219) (lf 120410953392339) (lf 136904768684216) (lf 129205167022219))) (node (node (lf 113811198828687) (lf 35737953443865) (lf 1810525) (lf 3162443)) (node (lf 50029859659795) (lf 178126521466952) (lf 66528037642343) (lf 131951059927056)) (node (lf 1008911880251736216) (lf 13758980237) (lf 7852679219) (lf 119859653066816)) (node (lf 15906250925) (lf 7852499029) (lf 3195139) (lf 15906250925)))) (node (node (node (lf 13355835527) (lf 62126769446959) (lf 118761685926038) (lf 3473695)) (node (lf 14161436819) (lf 103916399648923) (lf 139103322218709) (lf 3408225)) (node (lf 8043492070650799079562) (lf 7047028807) (lf 15906726091) (lf 128653330300956)) (node (lf 3288670247) (lf 62127843434513) (lf 139104664576181) (lf 128657491050586))) (node (node (lf 10403045515) (lf 8855301943827497320616) (lf 123709622509769) (lf 3408175)) (node (lf 87421443301511) (lf 35738221977629) (lf 193520556802128) (lf 3408241)) (node (lf 157232243359766) (lf 58829979639883) (lf 130307900154029) (lf 105564793733166)) (node (lf 1400875) (lf 132505178579089) (lf 8121032793) (lf 138554572243056))) (node (node (lf 43432789794823) (lf 93091568025198314593337364) (lf 12765561280206010400794) (lf 3473729)) (node (lf 14563877001) (lf 139101174472861) (lf 7047274567) (lf 3539325)) (node (lf 15101075615) (lf 981897982156300426) (lf 1080992568866095278) (lf 105565599039546)) (node (lf 1417261) (lf 120410953375891) (lf 1711436585126035516) (lf 1417261))) (node (node (lf 10035389090457605750792) (lf 106115288703129) (lf 53332555816989) (lf 3408207)) (node (lf 50031738707979) (lf 14228750536) (lf 13282196222757367775272) (lf 113259898847256)) (node (lf 160532187676712) (lf 15906611405) (lf 134706483716307) (lf 131954281152576)) (node (lf 8707709976289488486540) (lf 16443416787) (lf 3350935) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0a3e0c3dd0839 0x1cfa3a1c6f30442 0x1bb239fc221044e 0x1b9e39f86e7043e) (w 0x1e4439fc39b0711 0xbfa3dec7bd0f5a 0x14c10347c3865e 0x186e370861a8f8b)) (q (w 0x1b8432d47c78cb6 0x1f2e3e382ea8f93 0x1982331c6050cc5 0x188631082ed0c06) (w 0x115a3e6c0e5054d 0x111c17f47cf865e 0x1f46370863c888f 0x1a723e9c01d0019))) (q (q (w 0x1f5e0a187d58c36 0x18f2327c6e10c9d 0xdc43e1463d8f92 0x1f6e37086bc8fb3) (w 0xec61d883b705fd 0x182a1dbc6050c45 0x6fc154460b8d4a 0x1f763e886bc8c47)) (q (w 0x187a3efc21f05d9 0x13023f0c6410d86 0x30c21047e38752 0x1f9e07d81408fcb) (w 0x1d343f4c5af0eb5 0x1fb62d687528fd7 0x70c10347ef8eb6 0x13042e3856a8fe3)))) (q (q (q (w 0x196c34e86bd05da 0x1fce127800c8b8f 0x92c31286d10c8d 0xadc173464782fe) (w 0xc9c19784208feb 0x1fe63f081408fef 0x9423e6c2af0f99 0x7cc2f547fb84c2)) (q (w 0x193c32d47fd83de 0x17e4315817e8fff 0x18ae22485d68bf3 0x200617587c70285) (w 0x3213fc27f030d 0x1b6434f480383a6 0x1a9435148058dae 0x12fc404c661100f))) (q (q (w 0x1a0636186809017 0x1a0e32186a50d05 0x12fa406c2db030d 0x1b6432e480f8faa) (w 0x42400648118dae 0x1b843484813820a 0x194a40bc69d102b 0x1b6432846038c06)) (q (w 0x1a5a40cc61d0ca3 0x205436a46038c06 0x207640582ea9037 0x207e251849f05fd) (w 0x111a13fc28504fd 0x18043204285887a 0x111e32f8209087b 0x486091800b0241))))) (q (q (q (q (w 0x32091c3ad05fd 0x92414b4641822a 0x191630286449043 0xbfa411c4510fd5) (w 0x10a43ad48258932 0x1b5a413c7510e9a 0x11242e946d78db2 0x20ae0d781869053)) (q (w 0x5fc32686d30c4d 0x20b611481868c9b 0x208a417c1130019 0x17fc31748238886) (w 0x165c2e945ff82fe 0x20b6116882c8c5f 0x174c2eb859b1055 0x189e313817e9057))) (q (q (w 0xa92418c2d1054d 0x32419c2a7008a 0xbaa41ac113021e 0x1bc0a548379012) (w 0x193413e48398226 0x19362cb858884fb 0x1a7441dc6e10cf9 0x20fe36c8692907b)) (q (w 0x207c17f83bb0999 0x174c2eb85a10a0e 0x210e2cb85ce9083 0xe34422c6810c3d) (w 0x21261ab846e908f 0x212e15b82b50e45 0x50a426c6210285 0x1b02427c2090fc2)))) (q (q (q (w 0x12143ce48518c02 0x1aba429c71b0f5e 0x70c14c46e18dc2 0x6141474855857a) (w 0x87417648578302 0x111e22382ec90b3 0xa94154809b04a5 0x1f763ee856690b7)) (q (w 0x145c2b387db0d5d 0x11d41b9836090bb 0x1de03b885f88e2 0x65a11ec1b10479) (w 0x20441744197835a 0x218e1eb82fe90c3 0x31c432c0c50019 0x1906063864090cf))) (q (q (w 0xa9c15681ef03b9 0x189436885f290d3 0x714435c17f000a 0x70c105486d8382) (w 0x81c31e82ea90df 0x17d42f9800490e3 0x17d635785188be7 0x17d2357c6d70d7d)) (q (w 0x1ffc14c45f58c0e 0x1d1a439c2e90fff 0x45c23848758386 0x21e6157862290ef) (w 0x321dac3b505fd 0x181432a487b812a 0x195632786d48c0b 0x15ac33ec7db0cf9)))))) (q (q (q (q (q (w 0x1b04300865e8fb7 0x1b0624a88248c03 0x1f74103482588de 0x21f623482a88fbb) (w 0x1aca43fc11908e1 0x70c28c48818d86 0x1ac636c86b09107 0x17ba1f4c3ff07d1)) (q (w 0xab2442c2af0a5e 0x1b443444887822e 0x1b4433b46898cce 0xd1617b83450cce) (w 0x17b2333c3b90999 0x8542b4467785a2 0x1d1410e86f69113 0x222e100821f0e8b))) (q (q (w 0x177a3a2c6e70e89 0xc1c210488d8a62 0xf7423a488f887e 0x224e29885689123) (w 0xbfa44ac30705fd 0xaf438a4897891e 0x8401284229133 0x227620082fe9137)) (q (w 0x91a44fc095083d 0xcd417f4247830a 0x10fc17f43358806 0xc3c21148a18872) (w 0x229622782fe9147 0x229e154826304a5 0x154c26b48a9855a 0x22b61fe82fe9157)))) (q (q (q (w 0x173c2eb82690b4d 0x22c62468896915f 0x90e12281810485 0x91627a858f0b9d) (w 0x22ce13884f50bad 0x143245ac2610519 0x22de2e785d30372 0x22e636d88810a31)) (q (w 0x22ee2f681fb0a91 0xecc09148bd8bd2 0x181c36a85de8247 0x22fe2ab84d48c0f) (w 0x9b42d448c18ab6 0x23042c448c38bca 0x231e1e082fe918b 0xaa21e1c3c305fd))) (q (q (w 0x8743a048c9859a 0x1d063a2854f0dde 0x12ca41bc8370979 0x1b12258c4b105fa) (w 0xf7420f44b38d4a 0x12641a784729197 0x1f9614287e4919b 0x11c4467c4070b0d)) (q (w 0x11142e748d187b6 0x6e42e948d38a16 0xca420f48d58b9e 0x14c37448d78846) (w 0xde41c0808091b3 0x11d41b9847091b7 0x237e05a813e91bb 0x107a36cc6d90c39))))) (q (q (q (q (w 0x11c1b048e18882 0x61a471c47108de 0xb1c17448e583f6 0x9942c185a491cf) (w 0x1174303869091d3 0xe2c41e84ba8c0f 0x14c428a48eb8736 0x23be07d813e91db)) (q (w 0x1a4a478c40f0979 0x118c47786938db2 0x112c45246d981f6 0xeee1dd88c6914b) (w 0x231e19f80ed08c5 0x1ace35986c30d29 0x23ce19f851b08ba 0x23d6132826d0549))) (q (q (w 0x4fa47bc7d50981 0x11f423148f981d6 0x23f640b84bc91f7 0x12cc35148ff88c2) (w 0x13f411285668967 0x1a8e41e838889fb 0x23dc09f49018982 0x24161cd85649207)) (q (w 0x12f2483c3970981 0x19bc17b49098d3e 0x242e40885de8cdf 0x4fa486c1d70fe5) (w 0x198c47347d58faa 0x107a488c6a7121f 0xa5a489c41d0046 0xc5420e4915857a)))) (q (q (q (w 0xe6c2b449179226 0x246e22088b69233 0x12fa48ec4410999 0x19ac17b491f902e) (w 0x159435785d88cd7 0x248e14e82509243 0x173a492c5010b9d 0x165c2f4492787fe)) (q (w 0x24ae07d829a9253 0x11ba496c1b50a19 0x1432497c34f091e 0x3ec2314931835e) (w 0x19b633682f69267 0x16a249ac34f08dd 0x16a62c3858d04ca 0x245a364c6c90b29))) (q (q (w 0x19c00649378882 0xe2c41e84be9273 0xbda49ec0551277 0x11342e946898d12) (w 0x1a5e3528696927f 0x1a424a0c11b08e9 0x61412846918f92 0x10e448b41d983b2)) (q (w 0x244648884bc8f93 0x61a4a1c49f0bd1 0xbd211ac23b046a 0x207c2f441b98372) (w 0x2516181873e8477 0x324a3c2a304a1 0xc3420e4949812e 0x253602a81409297))))))) (q (q (q (q (q (q (w 0x211e02a88470281 0x1d124a7c04706bd 0x101c461474585ca 0xb9617287409187) (w 0x122fdc5fb0009 0x17dc00245fd8bfa 0x17de312817e800b 0x5fa312c62902fd)) (q (w 0x192c12f417f8c5a 0xbde33482f684bf 0x18222dbc6cf0b6d 0x1a9430b46098d86) (w 0x1836332860c8c2f 0x1862309c6650c25 0x1b4431846198cca 0x1636980048c53))) (q (q (w 0xbda313c6d30c4d 0x1b3431242f78da6 0x18b6366866a8c4b 0x17ea318c69b0ce5) (w 0x1a6c33645fb8d36 0x18de32c86368c97 0x23a22fec6590bf9 0xdcc266465987fe)) (q (w 0x19a641f867e8ccb 0xba2335c0f51229 0x11408f466d856a 0x2744344673854e) (w 0x1f34230469b8016 0xa4c28c46a58bba 0x1b0e30085688527 0x61a366c6930281)))) (q (q (q (w 0x1b4611986cf8472 0x502369c3fd119d 0x1f361c78741908a 0xa9a45dc8bb1285) (w 0xb142ff48cf8202 0x177c40d846291d3 0x245615e848501ea 0x231a4a1c5991249)) (q (w 0x21442b44951890a 0x255604c83e692a7 0x16324abc09f07cd 0x1b0c1754959899e) (w 0x256e35785da8d87 0x9244aec3cf0b15 0x1d063a0838a92bf 0x25624b0c055073e))) (q (q (w 0x17ba4acc249079e 0xdc4237496385a2 0x2596247891d07ba 0x1182225c44b1285) (w 0x20442ee49439036 0x14c419f860692cf 0x25ae143818692d3 0x1a4c230496d8502)) (q (w 0x250e4a185dc92df 0xe3a4b8c2bd01ea 0x15e423049738d02 0x22222bcc5dd0cd6) (w 0xb642f648898a5e 0x25de057842092eb 0x25e603380630019 0x1aea355c64b0d55))))) (q (q (q (q (w 0x25c235dc5390c96 0x14c42b24971890a 0x15b62b6892692f7 0x22f2493c267030d) (w 0x394239497d8b42 0x107a4c0c33b12ff 0x3d42bc4983879e 0x18042b54579890a)) (q (w 0x9142b5498585da 0x262604a80c8930f 0x262e076848508c1 0xf524c6c01f0845) (w 0xe5c1ca86898d12 0x264619f845c931f 0x4c1824993879e 0x265e40384ba932b))) (q (q (w 0x266625484ab05fd 0x10724cdc5310bb1 0x1cfc22e8301079e 0x107404c83ea933b) (w 0x1ae429c499f8842 0x1ae606084208a73 0x26561c589950711 0x26862ce83d90b0d)) (q (w 0xd824d1c59f0b11 0x264006436186ea 0xc440618422934b 0x1ab62ff86ac934f) (w 0x12f24d4c3090839 0x26b62ee89ab900a 0x26be17488090979 0x61a085c10b1121)))) (q (q (q (w 0x99412849b184ca 0xab416b81dc9367 0x26de16882a8936b 0x10824dcc10d054d) (w 0x203c09f49bb8622 0x26fe08482a8937b 0x2f400649c183ae 0x27c34d49c38186)) (q (w 0xb340e882a88d37 0xbec193899e938b 0xbec184899e938f 0x272e19d84729393) (w 0x324e6c2d7030d 0x25bc09f49cf818e 0x274616989cc92df 0xbfa365c5ff0d95))) (q (q (w 0x26ea24bc49b092e 0x20142ef49d3818e 0x275624582bd097e 0xbfa4ebc5410bd1) (w 0xbfa4ecc4450876 0x22ba4edc453089a 0xde43e149dd880e 0xadc17447c38802)) (q (w 0x41e083847093bf 0x6524f0c2b705d5 0x10842798021035a 0xc244f1c5d7032b) (w 0x14f416b85ee93cb 0x168c16985ec93cf 0x17bc150852c93d3 0x22ac1a788cd0a76)))))) (q (q (q (q (q (w 0x19ee2fe867a9157 0x21442ec82450ac9 0x91634f86d70d42 0x20da466c26d0b4d) (w 0x21842ee49eb856e 0x27b61f1858c90c3 0x26724f7c6c11251 0x13524cec83b102a)) (q (w 0xdd423749f18a9a 0x126449449f386fe 0x27de057842293eb 0x27e61ee89f313b1) (w 0x25ea4fdc37905fd 0x9342c5497b8736 0x27e44fa49fd8b36 0x19ec1a449f593b2))) (q (q (w 0x17ac16c84ae8693 0x24a233dc5971252 0xf6c36082ff0a82 0x161c4ab858893f3) (w 0x27fe16682f492af 0x15e2500c0070191 0x168445b4579857a 0xffc17f4a0385f6)) (q (w 0x281e29e85ea940b 0x173a4bec97d05fd 0x9c42ea4a098662 0x282e25985688bab) (w 0x17c2506c49708e5 0xb7440646598cb2 0x283e17d84ae901b 0x88e11182250bfd)))) (q (q (q (w 0xbd427a82150acd 0x192c36442258ba2 0x28461b9889c8d93 0x1b222cac6cb0b29) (w 0x161a12ec25d07ea 0x284e1ec86cb8b32 0x9762ef825d0bb1 0x28561f1811908e9)) (q (w 0x1fea1d7c3af0769 0x93c15643b5812e 0x22b61b988ac942f 0x130250cc2490b11) (w 0x28762b28a1b8966 0xfaa083c3e3020d 0xa2c2eb43e387f6 0xf841284a1f8a0a))) (q (q (w 0x288e17e85489443 0x1f8c512c4b30ad5 0xa1435c4a278752 0x28a61ab800c8d73) (w 0xa62515c7f3054d 0xc1c20e4a2d8c06 0x168c2e94a2f87ba 0x61c2d185d09463)) (q (w 0x28ce119823912da 0x254251ac59f0bd9 0x150c4b64a378d9a 0xeb61d688a48a87) (w 0x17aa51cc2870bad 0xec0274a3b83ee 0x28f616581868077 0x1f8a51fc4030b4d))))) (q (q (q (q (w 0x61a505c3a91416 0x1182118c2370462 0x1604296423781ea 0x290e01089a49483) (w 0x1d62522c0c70295 0xf743ac4a478b0e 0x1d7416c87109493 0x27aa525c47d08fe)) (q (w 0x122c48849eb88fa 0x29362c587589223 0x1d52527c2c70e21 0x9ec3ad4a518a62) (w 0x295606086fc94a7 0x202e23e880b13c1 0x1d6c413843514a9 0xb1c3ae4a558972))) (q (q (w 0x29660eb82ac94af 0x1d3a52dc6011125 0x96c2ee4a5d867e 0x17da12dc2c105d2) (w 0x278252fc2170432 0x1082530c2b70ffe 0x3e42fd4895912a 0x205c22f4a6381ee)) (q (w 0x128417f445f897e 0x8640bf4a65894a 0x98c1564a67842e 0x295c3884a698552) (w 0xaa252bc4a50946 0xfec2c34a6b821a 0xb641544a6d8806 0x29c610e880a94df)))) (q (q (q (w 0x1d62539c3fb07cd 0x100444b4a7594da 0x11cc04e846e912f 0x25561fd895494ef) (w 0x29e625e881708b9 0xe2a53dc24d0549 0x93c1534a7d907a 0x6be0d7819894ff)) (q (w 0x27b600687f313d9 0x2a06126859b0b11 0x28f22e2c5c50bb1 0x26c1524a3d859a) (w 0x154c3aa4a838552 0x2a1e2ac874a950b 0xca544c0ed0281 0x2232070c0e1036e))) (q (q (w 0x195615e88550caa 0x1ae187806b0721 0x10824eec9dd0b9d 0xf1a521c41d1486) (w 0x4440a54a8b86e2 0x1ffc1754111818a 0x2a3e13182e2951b 0xff44fd4a9183ea)) (q (w 0x161a4fdc47508e6 0xc524d9c58d1366 0x108c20f8a938652 0x2a5e1ee858c952b) (w 0xf742c382650b19 0x2a6e0f1886a9533 0xf7454c82510b19 0x2a7e0e988a8953b)))))))) (q (q (q (q (q (q (q (w 0x296e1138a5b13c1 0xaa415682cb04a5 0x2a8e28685d09543 0x21aa552c30905fd) (w 0x130a0c6c18d0316 0x12ba261c8930966 0x21ae2f685eb06fe 0x1d52553c589053e)) (q (w 0x256c2b34aa98386 0x175c2e984f50b1e 0x2aae31e820492b7 0x1082556c23313fd) (w 0xa32557c3330656 0x174c46a826705de 0x107c00f8a929563 0xba43a44a938846))) (q (q (w 0x11cc1bf852c9567 0x87c4384ab5869e 0x2ae610e89e0956f 0x2aee081849d08e5) (w 0x4b24dac9b5054d 0x14b2051c0f10146 0x17ac1b982631246 0x14b2078c53b0bd2)) (q (w 0x17a42f58467053a 0x179e2f3887c9247 0x179c2f6829f08e5 0x1fec491851f0a42) (w 0x276419989570ba2 0x161c04f80f105fe 0x3c653685970b12 0x61c29e82d70bd5)))) (q (q (q (w 0x174c46a87fb04c2 0x16242c3809f01e2 0x87c3ee40f18b2e 0x1dd42da877a8a3f) (w 0x184372451f8a3e 0x14c37745e780ae 0x5da2f3c5e70e56 0x1344ab84410892)) (q (w 0x29b446d808108e6 0x1cc23eec0510bce 0x1ebc3ce871b1316 0x20fc35e856b0736) (w 0x87c103863f0fa2 0x1d2243ec74b0e92 0x1a9c3228207043e 0xe1423b8751097a))) (q (q (w 0x1104448887d009a 0xb1c55b404d884a 0x1c6e3d7871b0ef2 0x1dec491c3030719) (w 0x87c2b187750ee6 0x1a74322883b040e 0x147c38d84bd0d4e 0x11cc23b848f0936)) (q (w 0x10941e7804d12ae 0x6ec0da87dd09ea 0x29b419982ff0a1a 0xe6c377404d8b0e) (w 0x9a28fc56b0752 0x114422080cb0626 0xc4e1cf856a8197 0x147c06587890de6))))) (q (q (q (q (w 0x1b9c10387d10d7a 0x162404f804d00f6 0x1cf43ee893109ea 0xbfc28681bb036a) (w 0x1d5c2c38a6d0666 0x11cc2478454809b 0xbfc0638955017e 0x126c38d407b8666)) (q (w 0x1d42065c473091e 0x147c06589570882 0x1b9c10387d10d7a 0xccc17f84f50eae) (w 0x1ec0a5806700a2 0x13439e858714da 0xbd429585550a42 0x75c151890d053a))) (q (q (w 0x173407881bf03aa 0x14340c18251036a 0x16242c3809f0666 0x1ee1cd8a1c809b) (w 0x32e3a587570ea2 0x29f4260449b8a5e 0x14ae3a885218736 0x9c028874b0eae)) (q (w 0x14b419d8353001a 0x110420b84150936 0x13d42128ab512ae 0x27c28681bb1262) (w 0xccc17f85550b12 0x14aa1a9c58714da 0x32c297852d0676 0x1094028874b0eae)))) (q (q (q (w 0x44c4e081768197 0x10540658027001a 0x255c2208449082e 0x60c128829f14da) (w 0x32e2c48587013e 0x1d3424dc5b50ea5 0x32c38dc3dd0a57 0x24c427a85550b0e)) (q (w 0xd4c14f82f50376 0x162404f818304a2 0x1342e6850d036a 0x11ca026c5870666) (w 0x161a065c34f091e 0x74429643538e36 0x115414581870a7e 0xbfc13082f9069e))) (q (q (w 0x130229fc09f0ff6 0x27144b545cd8736 0x1f7c3a4471b84c2 0x205423080e50e36) (w 0x1734353869d0cc6 0x1cf43a8875d08fa 0x9c43a5874f0eae 0x15542ab87758ff6)) (q (w 0x17441a989570882 0x27c1e780f1009a 0x29b421285890b0e 0xd4e24584bc809b) (w 0x27ec2968183128d 0x17441a7837b0a1a 0xcbc04f853f078a 0x11415181d88a7f)))))) (q (q (q (q (q (w 0x1f641bd84730a5a 0xf7429f84c5114a 0x29b42c48587013e 0x154c02685570aaa) (w 0x1104212877483b3 0x19c43e8756898b 0x6d401382f500a2 0x13142e884f51262)) (q (w 0x61c05481390056 0x243414e82a303a2 0x27c1e780f11502 0x105c22485570b12) (w 0xde41e68587082a 0xdc429681bf06fa 0x255c22083c506f6 0xcbc2aa8a6d03b2))) (q (q (w 0x2a8a054c553009a 0x76612887fb0306 0x155c0ec80a90e79 0x27c2a9804d065e) (w 0x1362a585890b0e 0x1dfc3bc86e70a3d 0x2a43a2884c8153 0x7660a1861f10a2)) (q (w 0x131639e85e70e4a 0xa2404085e703b1 0x9c400680c9007e 0x1d4229fc73d015e) (w 0x21443a58757120a 0x2042f381410c3e 0x39439e853f003a 0x4cc25a453f8e4a)))) (q (q (q (w 0x44c4e74775899a 0x7ec15487750a7e 0x131229fc7fb0a5e 0xa34040891d0182) (w 0xb541668043096a 0x14fc29681ff06be 0x155c27a827101e2 0xcdc17d82f90aaa)) (q (w 0x2abc05783dd0662 0x7442a58553116e 0x174c13081870ff6 0x16242c3809f11aa) (w 0xaa20ffc04d0b9e 0x7dc0fa852d129e 0xf41af44c583a2 0x13140ff81fd0a5a))) (q (q (w 0x22dc17c855507ba 0x1fec0e8854b0aa6 0x23542e98261030e 0x1342c48587013e) (w 0x14b423682a883ff 0x7e60e881fd03f2 0x25141cd86e70fb5 0x1cdc399872b0e62)) (q (w 0x2042f381d90e5a 0x2aca0ecc0af003a 0x25143a5435f8cc6 0xe6c1c544c58d0a) (w 0x1e14262878a8a7f 0x13161af86850a7e 0x1e3c3d98303071d 0x1a1426287990fb7))))) (q (q (q (q (w 0x9c028875106be 0x243c36341d983b2 0x147c3c987170ee6 0xd7e3ed86e70a7e) (w 0x198c35e82e90151 0x1e12054c6851076 0x2a41af87990a7e 0xc0c054838e86bf)) (q (w 0xd7c3d387890f2a 0x2fc013805100ce 0xb540fa873d03b2 0x1334006828d055e) (w 0x119c1ad871b0552 0x13d4138833b08da 0x1fec130818703a2 0x1cb2054c197013e))) (q (q (w 0x20ec0a0838d0606 0x241436386bd076e 0x1d2c3a887570736 0x2042f341978ea6) (w 0x133439e819700a2 0xaa40728469022e 0x14b429781fb03ee 0x7fc4ab81f90152)) (q (w 0xbec19583370662 0x155c2aa8553116e 0x13d40c381d10a96 0x23542e787fb04c2) (w 0x27c078804d0ba6 0x1ca2026c5890b0e 0x18ea054c77300c2 0x6620cbc1c90bf6)))) (q (q (q (w 0xaa20ccc2130ab6 0xff41f541c98226 0x19f41c541d188d2 0x17ac20385a483b3) (w 0x7340c341f98bde 0xd7e13382a483ff 0x1522236c3fd07cd 0x17ac0ee837f0aa2)) (q (w 0x772262c7fd0bda 0x17bc0f985490aa2 0x131626282fd080e 0x1d2a130c26106bd) (w 0x6b4109435f8aba 0xea43c741ad8362 0x11fc391451f873a 0x10d4381463b88fa))) (q (q (w 0x1114070467d8f46 0x161a070c421004e 0x2a5238dc41f0b96 0xe2a396c55b0aba) (w 0x1aa426847859076 0xcfc1c447db8bfe 0x21f619f838a8fbb 0x52a486c3e11529)) (q (w 0x442487c0c700e6 0x243c00683df00ee 0x1de0ea81d3022e 0x117418089730d29) (w 0x2196432814a8223 0xaa24a2c09f0559 0x7c0a54947822e 0x25ae4a4814a929f))))))) (q (q (q (q (q (q (w 0x25264a480790295 0x1e924a7c0c7129d 0x25ce31d87190916 0x1d5a4e0c54b13e1) (w 0x13bc48b49f18a96 0x165c2f54a1d883a 0x2a8e2a9875294fb 0x982559c0570dd1)) (q (w 0xdfc2a44ab5841a 0x2ade2c687588a93 0x12d24aec58f12b9 0x214a55ec2f905f6) (w 0x93c3ac485392e6 0x17ac2a485ec957f 0x2b062a887568a93 0x2b0e20f89130191))) (q (q (w 0x8bc0c880690425 0x8be1de83c280d3 0x12ba1dec1f3030d 0x26641bc881f0d82) (w 0xccc49843c3880e 0xf32498c5d10ba6 0xfaa1e5c3cb05f2 0xe6c25f43cd8b2e)) (q (w 0x29ae16c8a6a958b 0x17ba563c2d105e9 0x4721e1c5eb0786 0x1534287411d808e) (w 0xb4c2f5450f8ae2 0xa1c5634ac98b46 0x2b361dd84cc9597 0x11c2567c33f08c5)))) (q (q (q (w 0x2418a4ad1821a 0x29ca569c3eb133e 0x5ec1254ad593b2 0x17ec31a8649031e) (w 0xa5414c8011011a 0x1f443278205040e 0x2360e182e70cb6 0x193c10380350531)) (q (w 0x23432d817b8fa2 0x5ea046c1c305ce 0x70c28b417b8386 0x18d604f82508497) (w 0xbfa324c4d301e1 0x10b43824ad78a06 0x10ac3d644298852 0x1c02214c4290e16))) (q (q (w 0xf22216c795086a 0x1e6a380c2fb05fa 0x245a214c429085a 0x175a216c41d0656) (w 0x1d2a382c41d0656 0x1d2a385c7570736 0xad440e479580c2 0x207621f88968f37)) (q (w 0x225e17c82fd08a9 0x7424aac41712a9 0xcbc4e341d1813a 0x1c162228704938f) (w 0x22aa54fc00b153d 0x15c1c648ab8932 0x27fa56cc303073a 0x744c64adb90ae))))) (q (q (q (q (w 0x2b761638860931b 0x1cf256fc26d0ba1 0x155c39e4ae18ab6 0x2b9642b82f495c7) (w 0x1d42573c15b0dd1 0x57c574c6e90752 0x201c25e4aeb82b6 0x2bbe19f891495db)) (q (w 0x1a7c578c6d71119 0x2bd6298851695e7 0x1b9257bc3cf0b19 0xe6c1cf873102e6) (w 0xff41e484cc95f3 0x13fa1e4c2fb05fa 0xe7c3c446ad8d5a 0xcfc28d4afb8de6))) (q (q (w 0x2bfe40d85dc95fb 0x2541534b019316 0x2c1624889629607 0x15c2359c6b30a35) (w 0x12944504b078996 0x8a611489fe9613 0x195a4ffc3ff0b4d 0x8b417a46578bf2)) (q (w 0x2c360c38b0b850e 0x2a0c1548047023d 0x2c462c18ac2961f 0x244a589c3dd0b0d) (w 0x39c2fe4b1587ba 0x2bcc56240e781d2 0x201c562835e81d3 0x17f21afc88d0dba)))) (q (q (q (w 0x4342394af38166 0x1a7c2458af0962f 0x2c661ad894095e3 0x1abe44686af1125) (w 0x107c21183291139 0x2c6e27a8312913b 0x15240fc8a230b49 0x11ae2358b0e83f3)) (q (w 0x1696198832f0bad 0x224a511c2210dc9 0x25742ee4b1d8d7a 0x28fc2eb495d88c2) (w 0xa1e14385050ba2 0x28fc2d383ff1225 0x11402488908b4f 0x2c7e14685d2947f))) (q (q (w 0x1c62590c69b0b15 0x5043f38b2381d6 0xbd42b78a32964b 0x6f2519c80d0adf) (w 0x66e004802f0336 0xa5c0e180eb0e3d 0x2c9430e8651052a 0x1db42d88766964f)) (q (w 0x2841248b271653 0x1c9409085e707ca 0x55c22480db01ba 0x1cf417f83bf0336) (w 0x1f642a885a514ee 0x16842a68571075e 0x175c2f285e30b2e 0xb7c16882af0ba2)))))) (q (q (q (q (q (w 0x8e42b785090a96 0x165c2e840db9466 0x1ea456c87968243 0x82c0e186f50f62) (w 0x2c9430f843d0d02 0x1c94090874b1652 0x179c224854b0a9a 0x62416885510e7a)) (q (w 0x5d42eb80df037a 0x142411c856f05be 0xfa441240df9466 0x2a2c2eb844901be) (w 0x17442f185710b4a 0x14240ba812101b6 0x15bc16f8a330472 0xcfc3ce40df8a9e))) (q (q (w 0x52454a419b8f12 0x108a1d7c0070096 0xebc00680c7129e 0x1db21d7c9fb07d6) (w 0xfa632882990b62 0x82c3b6c4e70719 0xfa61f4863f0cfe 0xfa402b85b10df1)) (q (w 0x1d2c3aa88750ea6 0x11541be83af01ca 0x175c0ed873d078e 0x15441c985a51516) (w 0x178c2d0854d0ae2 0x37c0ab854f0ba2 0x152c16e82d1055e 0x48406d82390ade)))) (q (q (q (w 0xbfa06dca330a12 0x16842b885a5077e 0x142411c856f0bc6 0x142406d85d11466) (w 0x3ec59140db9466 0x175c2f18b0681bf 0x8e428480db0ba2 0x150c06dc56f1466)) (q (w 0x8e619f86d883b7 0x17aa1bec2d10549 0x25b406d43af85a2 0xefe2a8873c81b7) (w 0x1d341e3c5b30eb1 0x150e2d8875287d3 0x29f42a6856f8eb2 0x36e0ed80db05ba))) (q (q (w 0x1c3a0edcaa90e8d 0x1c4a2d2c0f501f6 0x2d43a646d981da 0x1e5e39286f98dfa) (w 0x21d63aa887d0e95 0x253e10387e10fcd 0x27ee10386830715 0x11c2519c053129d)) (q (w 0x29de1ee88dd113a 0x2a2e19583330f81 0xcbe193832f0f81 0x25c00683570859) (w 0x2c543e0858b09d6 0xbfc50884070da6 0x237453b88911516 0x1f5a554c3dd08e2))))) (q (q (q (q (w 0x107a3ebcac500c2 0x9344d1487b90f6 0x2b6610f82ea9347 0x68e27081a309fd) (w 0x213a27fc5051471 0x1a4c4c54a3980c2 0x874029884c960f 0x222c373877e9647)) (q (w 0x1fd648587f49117 0x2c0211fc1b1047d 0x107a485c2c7090a 0x28b42314b01812e) (w 0x184630d8610945b 0x3ec594c0530281 0x28ce0e18a329657 0x23a229bc5370bed))) (q (q (w 0x121c33748e98582 0x163c50c4b2d8912 0x241e21889069433 0x16462c885930fb5) (w 0x63a2c9c1a90d59 0x1f6e10282070022 0xe942b283250981 0x17162e284ba965f)) (q (w 0x1224243839b0689 0x22344498b2f08fa 0x198436b8851100e 0x14c4175865d0cbe) (w 0x2cbe082800c868b 0x1f6e2fb86290fb5 0xc12598c47d097d 0x2bb2599c5fd0cea)))) (q (q (q (w 0x177443086dd0b86 0x16f42dd89ae966b 0x260428d45bd966a 0x260632786e10532) (w 0xc4a29cc6250a71 0x144c23149af844e 0x163c4a144638bbe 0x20fc4ae4943879e)) (q (w 0x1a74562495d8dae 0x166c14085d2966b 0x2cc61d48b30966f 0x2ce607d847d1379) (w 0x133259dc693118d 0x11fc11b4b3d8246 0x2d062cb85ec967f 0x17ea5a1c5e10b9d))) (q (q (w 0x13ca2fdc05d00b2 0x81a5a2c55309b2 0xb6c12847e18fc2 0x11f407d895c968f) (w 0x24ca5a4c0fb1042 0x1a3c21b4b4b867e 0xd1428c443785ee 0x1b840e1853102f6)) (q (w 0xadc10f82eb0cb6 0xd160e1829482f7 0x1b240be82570d76 0x177c2ee836d07ea) (w 0x1974190864f0dae 0xbac40589eb0cb6 0x17aa0bec47d056e 0x24b212bc26904ce))))))))) (q (q (q (q (q (q (q (q (w 0x1a3e31781210666 0x4845a083331331 0xe6c2b546bb8c5e 0x1843f346c990a2) (w 0x220e19f8882925b 0x26fa5a6c1f505c5 0x1fcc3ac49bf83a6 0xab40f782e2969f)) (q (w 0x257430e41ef854e 0x2d4e10e86e896a3 0x23fc25e84110fa9 0x102c207896e96ab) (w 0x195c1644b5596aa 0x195e23e85dc8593 0x1c5a5abc0531001 0x16140264b59858e))) (q (q (w 0x142c2eb4b5b8b06 0xcfc3aa4b5d85fe 0x2d5e10e8b5696bf 0x2d863a985010ead) (w 0x147c377839b0ded 0x1bde12687588a3f 0x11525b1c05d14c5 0x174c2e884010666)) (q (w 0x1e563ca872496cb 0x50a529ca530df9 0x2d605a8b6780c2 0x61a5b4c59712ad) (w 0x183a5b5c59711aa 0x5fa05dc0bb000a 0xbac13c82750586 0x77213cc21f0fbe)))) (q (q (q (w 0x21c2161c2a51066 0x187a307c21d00ae 0x14941b0483392a6 0x87c48c43618092) (w 0x14942598ac48a4b 0x2b1425989049233 0x2dbe10f80a896db 0x2dc61cd8a251589)) (q (w 0x2dce37d847d0de1 0x2dd639082c70f7d 0x1e825bbc03f023d 0x1f7a5bcc72101da) (w 0x299a5bdcac51012 0x2cec5444b7d8c96 0x2e061db8a8896ff 0x29c25aac0fb16a9))) (q (q (w 0x29c6374875d073a 0x2e0e3c380f50e2d 0x82a5c2c5010bad 0x2408f4b87837e) (w 0x1f7c5ba4b89800e 0xb1413e4b8b85d2 0x2bb4321427d84b2 0x2e3607d874695db)) (q (w 0x29f21a3c039068d 0x174a170c53d05c2 0xa9a5c7c2830b36 0x14c43c74b91849a) (w 0x14142e84b938f1a 0x16b43994b958516 0x11f43cf4b978e72 0x27c3fd4b998f76))))) (q (q (q (q (w 0xa9a5cdc5870b12 0x70c4954b9d813a 0x2e7e23f88c69257 0x1ace0e186b31265) (w 0x1a625d0c81b0bb1 0x2e7e5cf8b819702 0x3b44b04ba380c2 0x2cac37a4ba5867e)) (q (w 0x1bba5d3c7690e6a 0x2a22595c72b1656 0x15225d4c47f101e 0x1cda5d5c18505b6) (w 0x9b42c44a239446 0x1dac0e187b684db 0x1d744498754975b 0x2e044a84baf90a2))) (q (q (w 0x1e3c11086ee9703 0x2ece0c481bc9763 0x2a225dacba70f3d 0x2ede391879300c2) (w 0x2ee63c98b930bbd 0x18bc536850b08a9 0x16b43b744558242 0xbf422b450b8ece)) (q (w 0x2eee32a871694db 0x2cae3b08b2b0f0d 0x1eea5dec0610a41 0x11ca5dfc7710386) (w 0xe743c24bc186ea 0xc3421047858d3a 0x13bc4d08456861b 0x2f0e20f84230652)))) (q (q (q (w 0x161a51dca3b0a91 0x2f162cb862f12aa 0x115a16ec2dd140d 0x281e20f84230652) (w 0x9025e3c30912ed 0x1db41044bc983ee 0x1b1c35e86451076 0xc4e11083130edb)) (q (w 0x1c62513c221144d 0x81a5e5c8f911de 0x1e623fcc2210ff2 0x1e82384c7090856) (w 0x16b43dc4799911a 0x2f3e038814a979b 0x2c0a445c2011115 0x60c1434b03812e))) (q (q (w 0x22ee24f88ba850f 0x2c821e4c3fb0791 0x11ac1544b21849e 0x22ee2ce88ba88d7) (w 0xce23fac2b70fe9 0x147426a4bd18602 0x2f560f681dc97a7 0x248a5ebc5310f51)) (q (w 0x3d43914bd98d02 0x2f760298a8897b7 0x1cec37d87a50e46 0x2f861cf892297bf) (w 0x25da5f1c0f50ca9 0x20544c54be58602 0xa5c4af823697cf 0x245a4afc64f102a)))))) (q (q (q (q (q (w 0x24be1ee892f1142 0xa5a5f4c3dd08dd 0xbfa5f5c2bd01d6 0x10944c149a99352) (w 0x19d41cc83049307 0x1c4c5ee86ea8733 0x1b4c2d446758ec6 0x18cc001818e97bb)) (q (w 0x9540cf86270c8e 0x24ac14c820b03ca 0x194421e81c30fe2 0xe07d861d0c3e) (w 0x24aa0cfc81f0bdd 0x205c56742558492 0x191e07a847f158a 0x1c9a495c0f5159d))) (q (q (w 0xc49646758cea 0xcfc4fd400380c2 0x1b94511872f073e 0x288e2f387370e56) (w 0x2dbe1028b6f0415 0x2fb623e89ab0cad 0x5e25f7c39b0fb9 0x14bc2f8406d80da)) (q (w 0x10453781788be3 0xbaa537c14b00c6 0x198c3ef4aab9556 0x2fce50d856a97e3) (w 0x2fcc35385c117e1 0x1f7a5f8c21f0982 0x16fc2e1856b0c02 0x13941c74bf5843e)))) (q (q (q (w 0x17042b544e58416 0x12742384bf785da 0x2fee193831497f3 0x11f42dec2b70b79) (w 0x1dec2de87b497fb 0x1632285c50b0b5a 0x2d9a2dec09b013a 0xadc5a4477b815e)) (q (w 0xa7c17a47b58ca2 0x3006124834497ff 0x300e17c853b0475 0x11ba602c5991235) (w 0x46c2394c0786a2 0xf7c43f4c0986a2 0x301e60388e290ff 0x11c2605c34b1141))) (q (q (w 0x6fc2fa487b90f6 0x3643178abc8beb 0xe7c52d4c0d82ca 0x1d2c3aa86e90e8e) (w 0x1aba607c7570eba 0x119c2664c11844e 0x304e163888c88cf 0x1f0260ac88d0ead)) (q (w 0x22d42c44c17954a 0x1d1a60cc5d311aa 0x306e3aa871110aa 0x156460ec55509a9) (w 0x1ba44d78756983f 0x304c3b84c218e96 0x308e38987690ed6 0x1d543888c130ead))))) (q (q (q (q (w 0x309632e86d70eba 0x309e2cb8ab11681 0x303a193c3270839 0xb1c6084c0f82ba) (w 0x1ba452d87469853 0x30ae15b86ae94b7 0x132616c15f0e91 0x1d40a5404d8b06)) (q (w 0x1d72617c0c700eb 0x19543ab4c31857a 0x30ce3ae87550e22 0x1eec3c98acf0f49) (w 0x2f6e5ed87a4986b 0x1e7a1aec37306b9 0x30d423087998f32 0x17e261ac6d7107e))) (q (q (w 0x96c0f0868b034a 0x17741f883d513c2 0x7421045f985d2 0x24b43c6401f803e) (w 0x196c0e1861b0f3e 0x2bba345c2eb14c2 0x1dcc3c18aef8a62 0x1dfc38a87770efa)) (q (w 0x1c3c5778736986f 0x2bbe397872b0e6a 0x17e261ccba50df5 0xa6461a82970122) (w 0x1d2c02a86e8986b 0x30f607d84609877 0x1e2e3c885ad0f15 0x23bc61fc6931879)))) (q (q (q (w 0xe7c0ec88929883 0x198c4f087489887 0x311619f845d0d32 0x1df437a839d1015) (w 0x1fc2622cc450f52 0x117434c86451566 0x311e3aa874f067e 0x1bcc15b8afb1821)) (q (w 0x30463bc87ab0f52 0xadc499881b1119 0x1e743d4819b0e62 0x30520cdc7790f56) (w 0x305656788150daa 0x28b2624ca65186d 0x28b2625c33f0b4a 0xcfc626c0f5057a))) (q (q (w 0x1dfc1cd84c2989f 0x14d42ca44c393d6 0x195c2ef81a507e2 0x27ae15b825b13be) (w 0x1dfc44685310525 0xcfc22e84c313d6 0x20543538663159e 0x1a7c36b869d0dc2)) (q (w 0xadc3cc44c3897a 0x265c36e47998eee 0x265e3d087990736 0x1ddc3be8b4b0e51) (w 0x1a74331881513c2 0x1ca24f5c4bd0d4e 0xcfc261893317fa 0x314625e869d102a))))))) (q (q (q (q (q (q (w 0xadc14c808b0bf1 0x1df407d88ef187a 0x205436b8c510e6a 0x1a7c33183b70c0a) (w 0x265c25e86a70d3a 0x314602b89fa8bf3 0x2d2e3d08b4b0e6d 0x205419f8293159d)) (q (w 0x206c4a842938dc2 0x1dc43b487131846 0x313430786e29037 0x254615b833f0386) (w 0x1bd411b86911571 0x313a348c9510e3e 0x1a443be87150386 0x70c15b860e8d23))) (q (q (w 0x25463cf87770de2 0x57448b83cf0d22 0x1cf43a584770a9a 0x28b2348cabd0aa2) (w 0x2f6c5df833f1096 0x1a443dd87a50f06 0x154439e874b08ee 0x152c0af81530522)) (q (w 0x2ae60e18c4a8d23 0x2c9c496824916a1 0x169455c873500c2 0x11dc3a583bf056e) (w 0x2c92593c7490d22 0x37c03088551032 0x2c9e593874e96a3 0x2ed449688550e1d)))) (q (q (q (w 0x118434c83b70c0a 0x15340b98917079e 0x2af43a582910b4a 0x2c9c2a8873d08ee) (w 0x2d4438c48558d22 0x1cf442a872f0f3e 0x2156348874b0aa2 0x1eec4258ab9077d)) (q (w 0x5cc5ef4ab988ee 0x2ae43c185510e7a 0x2f6c5678699076e 0x1d2c42a87bb0f4a) (w 0x21562a5869108ee 0x3ec0e182e514c1 0x1e1c395878d0ee6 0x1b92172c73d0f26))) (q (q (w 0xadc516860f01f6 0x24ca530c1c3067e 0x298439487e70d26 0x8743454a61867e) (w 0x1df437a80fb056e 0x25442f38a610e6a 0x1bec10e894e8d17 0x1e9439d8783177e)) (q (w 0x5a42f382e50d16 0x11dc2a8873d02d6 0x20844ae42e58522 0x1a442a582e48d17) (w 0x2ff40be42e590aa 0xbe417d84ac82fb 0x20865a98c448d23 0x1e7c37881c30c1d))))) (q (q (q (q (w 0x153448b83cf1042 0x1a442588477029e 0x154439e874b05ca 0x183c3744821856e) (w 0x146c4ac845c90ab 0x193c19f81c3068a 0x1ea24a8c6e1102a 0x278432d895102fa)) (q (w 0x12fa0bec2b70ae6 0x1e161ce80570f0a 0x5442a588210e91 0x20863ae82e50962) (w 0x1c924acc693159d 0x193c34548219042 0x2532345c65b0cba 0x2f72530c39d101e))) (q (q (w 0x30fc4964ab9899e 0x245c39e83cf164f 0x1a4423b874b0aa2 0xb9617288210a9a) (w 0x1d3a410c1670dd1 0xadc5dc42e585ca 0x12945524b518ee6 0xf3c388841d0942)) (q (w 0xcfc2988969122a 0x1d243ab82b70eaa 0x2d4e172874b08ee 0x286614b8a190bb9) (w 0x2d4e3a78b530fdd 0x20ec5dcc3010fb9 0x22341e786d5083a 0x1d5c3aa839b12d2)))) (q (q (q (w 0xadc23b8bbf8ea2 0x25ea5edc7490e96 0x265c36d88510b7e 0x1e843cc87a30f3e) (w 0x2d4c5ed879d0f0e 0x1c423ccc2e508ee 0x1d2c19f891502d6 0xb943aa87570a62)) (q (w 0x171435647998f32 0x15944498325034e 0x1a7435e86d50976 0xe6c26d85310526) (w 0x1d5c3aa82b90576 0x1d2c5df87510fde 0x1d3c17284770f32 0x1e6615b8748834f))) (q (q (w 0x2b123d1c5530fdd 0x1e8c0d34b538d3e 0x129456b85ce834f 0x9c44ef4bbf8942) (w 0x1de459886ec97b7 0x2eec3c64bdf8efe 0x2eb46274bbb8f1e 0x2eb614887b70e42)) (q (w 0x2eb45fec21f13c1 0x2eee15b868b1776 0x308e44689510da9 0x3d45c1871f0e42) (w 0x154c62482b71776 0x278a5ddc477157a 0x26a428183090afe 0x12842528bbf14ca)))))) (q (q (q (q (q (w 0xb942ad873d1776 0x2b3c3aa49e3834e 0x175c2ad81949777 0x26a428183090afe) (w 0x1b6a0cacbbf14ca 0x14c42ee87a90d92 0x175c4ad858f09ea 0x87c17382710ba6)) (q (w 0x1fd4138895a85cf 0x2e4c3c78773043e 0x1fd65ed85d28d93 0x1b544adc5dd0b1e) (w 0x1cf43db89510cb6 0xe6c4c34bbf8ab6 0x1b5c42887a90bba 0x196c32e865f12a2))) (q (q (w 0x1cf45df821f05ce 0x308c3be42e78ab6 0x1cf436482e70efe 0xc9435642e78ab6) (w 0x224c25d85650436 0xa4c1cd869d0d7a 0x1dfc3be87790a62 0xadc15c82bb0ee6)) (q (w 0x16e42ad873d05ce 0x181461a421b89b6 0x201456286a70d3e 0xe5c3444293958a) (w 0x2054403845d097e 0x165215dc65b0cc2 0x277c4f0825b034a 0xcfc26183f50576)))) (q (q (q (w 0x177c2ee85330a6a 0x12fc1f6898e8577 0x1b7440a880708ba 0xcfc26182bb0daa) (w 0x181404482968577 0x1a6430e88ef0576 0x1cdc5a580fb0f6a 0x1a2c14942bb8ae6)) (q (w 0x1edc3be873501f6 0x154c10d42938ae6 0x69c172847713c6 0xa446078c368437) (w 0x1c52173c2e502a6 0x2054445823713c2 0x1b7c36a873d0cc6 0x163c2ee815d0aae))) (q (q (w 0x2af449b88b7079e 0x69c10d82e508ee 0xb9e3cc815305ce 0xf3c2c78aff1879) (w 0x2af45778937116e 0x92457b43f588ee 0x181440a8297187a 0x1cac36f86d501f6)) (q (w 0x1b5450c453396a2 0x14d634c88150c0a 0x159639b8b4b01f6 0x107c38283b50b19) (w 0x15964b48564876b 0x1cd407d85351879 0x14cc1da83cf0aca 0x11dc26a83f514ca))))) (q (q (q (q (w 0x69c10d82e50522 0x2bc47743b585ce 0x205461e83cf083e 0x177436f86d5076e) (w 0x1a2c3fa83f58b1e 0x11dc3b9872b01f6 0x22da299c2e7034e 0x2af42d289371286)) (q (w 0x26bc372453588ee 0x214407d81690e6e 0x1fd427a865f0d16 0x9c443045658b9e) (w 0x2ff439e46c98e0a 0xf3c61e87370aae 0x1b5433188150d92 0x15942c785dd0dbe))) (q (q (w 0x31022b2ca6508ee 0x2abc21680af079e 0x1b241fa85ce8d93 0x14d453285650e52) (w 0xb9423b83b50a66 0xb9e17381a70436 0xed62988ba1159d 0x2782173c79905cd)) (q (w 0x53c5ef814f0e8a 0x117419f87550aae 0x1b743318815100e 0x163c2ee86df0daa) (w 0xb9445b83cf08ee 0x1a443a58917034e 0x1e6410d82e70962 0x1bbc0b086fe87eb)))) (q (q (q (w 0x23bc25e8b3101a6 0x1a2c30e869f13be 0x1cac15b80fb0f6a 0x11dc3c4878f0ee6) (w 0xe6c1228ac481a7 0x66c14982bb0a62 0x15aa149c5b90812 0x1cf45b7821f09c2)) (q (w 0x1cc42ab81bf0736 0x30f429687330e6e 0x245c23b83cf0afe 0xdcc322881510a2) (w 0x1b7c36a86db06fe 0x163c20385dd095a 0x12c406982930d22 0x69c10d82e707ea))) (q (q (w 0x69c45b847705ca 0xb9417386910436 0x57c069c7990e92 0x86c0a884b08437) (w 0x19445a4421b81a6 0x173c27585868527 0x181412a85888577 0x2b3c3598699099e)) (q (w 0x1c943aa80fb067e 0xed43ab42558e96 0xb9e392875501f6 0x1cf412a858f0e96) (w 0xb942a984770ab6 0xa0451042558436 0xfd62e985870b12 0x1c42299c0610e79)))))))) (q (q (q (q (q (q (q (w 0x95410d8535057a 0x34c0b582e5034e 0x147c1228b3081a7 0x1e243c78b930dde) (w 0x2e4c5d08c3c848b 0x1c92173c2e70e56 0x155c39e874b164e 0x163c48b83cf05ce)) (q (w 0x298437442e7916e 0x14d60b380fb0ea2 0x954069869105cd 0x69c17284770436) (w 0x69e15d841c81a7 0x1d3a10dc3fd080e 0x24ca069c75d01a6 0x2f8c3aa4255923e))) (q (q (w 0x1cf42a68bad0e22 0x154c3a5874f0ab6 0x110458487ef08ee 0x87c61542e581a6) (w 0x1d443a487550736 0xb9e2ad873d0eae 0xb9a0cdc5f90335 0x154c23b874b0a9a)) (q (w 0x1ed448442e785ca 0x1e043d687390acb 0x1e244d58b508bf3 0x1ace5eb87aa8d17) (w 0x3042364c9970f39 0x159439546db829e 0x10040a684568acb 0x1ce62d687a68dcb)))) (q (q (q (w 0x17e439c82910a15 0x1d3c21284770dca 0xb9406986910962 0x1814600450b85ce) (w 0x163c353873d0b12 0xadc4d684bd0aa2 0x1dcc3c6868b0bf3 0x180c1a2468b8f12)) (q (w 0x16241e7824908ba 0x1b542ee858f0b0e 0x1ea415b833f12a2 0x1a7425e46e58ef2) (w 0x1bd23a2c9510e73 0x1d140be821d029e 0x13543728561056e 0x1a2c2a8873d0e92))) (q (q (w 0x130c3aa417d89aa 0x10942b984770b72 0x1a2c258817d0db6 0xb9428582e709aa) (w 0x5f623b80d3084a 0x1e743cf85f90d91 0x11dc345817d0eee 0x135406982e5084a)) (q (w 0x15943b9417d85ce 0x1cd2261c7890f0e 0x24b41e785619322 0x15442e4873d0b0e) (w 0x8541db88150ae2 0x12f44f586a70d3a 0x11dc21284c30ea2 0x5f4261819b0e9e))))) (q (q (q (q (w 0x15cc23b840909aa 0x12b41bf8379084a 0x142c17382e50802 0x87c571417d81a6) (w 0x177c0d281e70a72 0x198c36b89df04b6 0x12f441b86a70d3e 0x109423b82b70a22)) (q (w 0x5f41b387510e92 0x34c20082e5095a 0x5f62a687ee81a7 0x11dc3a585350e49) (w 0xb9425881510e9e 0xcfc47640d381a6 0x34e069875c8337 0x21ca0f3c8fd1265))) (q (q (w 0x1e3415a827b0386 0x1e445c187170dfe 0x156c3c5427b8ee6 0x311a13dc27b0e7a) (w 0x156c1e7873d1116 0x57413d87ef1352 0x128c23b817d02b2 0x9ee06984a7093e)) (q (w 0xb963c38c410e55 0x1d3c3aa82390e49 0xf3c21080af05ca 0x1ec2173c9a90612) (w 0xb9c3f744c3979a 0x127c251847704f6 0x1f9213dc0d3103e 0x24ac3aa42e78616)))) (q (q (q (w 0x142e40a874f0e22 0x1c443aa86470ea1 0xad451645358eae 0x14d43a5453981ea) (w 0x5f413d85358e9e 0x2b144ce869c8acb 0x1d5c3aa8751067e 0xc0452a84208bf3)) (q (w 0x1a7434084bb0e7e 0xcfc22e899d0d2a 0x1d5c3aa87510736 0x12a44d483cf08ee) (w 0x9ec3a7874b0956 0x1fbc069856502fa 0x26cc04b858c8d17 0x26a426a86c9883e))) (q (q (w 0xb945e389988db7 0x30f42b042e588ee 0xf3c2fc82e48ac3 0x34c25584a91352) (w 0x1cfc3d942e588ee 0xc043de85ad0f4e 0x2bc34a84210d02 0x3ec19f8239159e)) (q (w 0xb943c58b970986 0x1a2c13d823988ee 0x9ee3a7817d0aca 0x283a172c4a70ea1) (w 0x1e8c13d44c385f2 0x13546068c1884f7 0x173c40f8503155e 0x1fec2c445658b2e)))))) (q (q (q (q (q (w 0x13ac06c84208d17 0x99c14687fb0c9a 0x69c1f083fd10d6 0x165c2e7862f11aa) (w 0xa44069827b0aca 0x16241f087fa8dcb 0x1b9426a89170dff 0x159426185970c5e)) (q (w 0x1b9614880d304f6 0x140c26a86ff0859 0x18bc14886e51332 0x34c13d85970b9e) (w 0xa3428e82568dcb 0x2abc606825781e2 0x23542e7881f0a3b 0x22da37fc62f0b2e))) (q (q (w 0x165c37f84c30a96 0x1ae412b46ff8aa6 0x2bc620872484af 0xcac55782570e9e) (w 0xf3c37f84ab1332 0x11dc3728553085a 0x165c2e788d50c5e 0x2cd212bc0d304f6)) (q (w 0x2d1c435427b902a 0xf842c489a1103e 0xa442a684d50b0e 0xa6a35cc0d304ae) (w 0xedc3028bb50386 0xa442d284610d32 0x2c9440c829a8dcb 0x1e7c39781c301be)))) (q (q (q (w 0x57c0b985e70dca 0x9241e786b90986 0x153426a85890b0e 0x95c23b85510e7a) (w 0x1b962fc874a8d73 0x94237fc4770e9e 0x1d1620f858b017a 0x34c35c881f0dfd)) (q (w 0x1e060e188f28dff 0x1e2e3a5874f0eaa 0x13544628a210b0d 0x25c064478d8ab6) (w 0x107c489858b0e8a 0x1624267878a8b17 0x162c1e783e104a2 0x2eac148878d0e7a))) (q (q (w 0x1ae437f84c302be 0x162e12b80d308ee 0x162c25381510471 0x1d3c069825702fa) (w 0x143c0dc85708473 0xf0e1e181b98da2 0xf0c287c15f0985 0x8e42cf88c30bc2)) (q (w 0xf0a2c5c25701a6 0x8e42cf88c30bc2 0x1cca1e1c25701a6 0x70c19f878109ca) (w 0x1a045d38b2b0282 0x1a6434a8645076e 0x179c14885a508c2 0x135436483cf0e9e))))) (q (q (q (q (w 0xf0c261854d02e6 0x154439e84770b16 0x14d21e1c29104ae 0x139606983c3103e) (w 0xe2a287c2570a1e 0x220c03082070ac6 0xcfc2ad873d0386 0x1fbc3a587250eae)) (q (w 0x191434088810eaa 0x169423086990d2a 0xa4436d83cf0e9e 0xf0c28784e505f2) (w 0x34c11c859d08ee 0x156c299853e8787 0x1fbc3928757067e 0x1a5434087510eaa))) (q (q (w 0x5f43a5874f0ac2 0x11dc36d83cf02a2 0x129c2ce829104ae 0x8e406983c30956) (w 0x2e8c39242398f46 0x1d443aa87110e96 0xff420e43c38e9e 0xdfc28184eb05fe)) (q (w 0x203416e8a7d09aa 0x23541fa8281030e 0x8e42cb862f0b9e 0x8e6069829104ae) (w 0x1a7212bc43f103d 0xfd63a584bd0a16 0x34c11c82570ea1 0x8e4212847707ea)))) (q (q (q (w 0x34c17283f58f46 0x3fc07e800485cb 0x265456780130ce2 0x1a7441d88150e7e) (w 0xcfc1cd88eb0976 0x1d543a5875709b6 0x102422b83190fde 0xa14200842508ee)) (q (w 0x12ac253817d0472 0x1e8c17280d307ea 0x294c17640fd8e9e 0x161c1318a2081ff) (w 0x264c2c342e58c9a 0xfd626a87550e96 0x1ce438880f512bd 0x165c22084250ea2))) (q (q (w 0x1004435874f055e 0x110423b80d30b2e 0x11144cc823901fa 0x34e069823901fa) (w 0x1d2207ec0ed0e21 0x3094174423994ae 0x11dc11c874914a6 0x1cec59d8bb68473)) (q (w 0x10fe3c987230f76 0x5f425882390969 0x13965ac87928473 0x1d2c3ae8c150ea9) (w 0x1d2452b872501fa 0x12c40ac84b108ee 0x3f60be8239096a 0xff436984391439))))))) (q (q (q (q (q (q (w 0x3f62588abd01fa 0x1f2211cc0d30e8d 0xe7c4c244eb87fa 0x1d3c3d180fc8a17) (w 0x10742778bdc81fb 0x1c945d286e88a1f 0x1d543ab87110e96 0x5f4258815f02e6)) (q (w 0x1c4207ec74f01fa 0x1e8c07e45339512 0x163c34585d281fb 0x117440a86d50bba) (w 0x1c4c3af833f058e 0x1d8c3b087690ee2 0xcfc559838e8a6b 0xc04340874b0eaa))) (q (q (w 0x51423084210d2a 0x30642c181ef01ca 0x15440ac815d0e7a 0x135454083cf0882) (w 0x2d9c5f2838e8ac3 0x1a6434a83b70d02 0x1d54030833f08ba 0x11042b087250e96)) (q (w 0x154439e8937079e 0xf3c1f085350e9e 0x11042a684d5126e 0x12c407e847701a6) (w 0x2c1c33a4535957a 0x1d8c3b887130e4e 0x1c5c4c5872a8ac3 0x1c7c4c587348ac7)))) (q (q (q (w 0x158e22e8563067e 0x1a641db85330e49 0x179c3a7843f0ac6 0x15440af81730e7a) (w 0x153449b83cf0a6a 0x3f42588abd08ee 0x1d7c40d87268a67 0xe7c61445358ec2)) (q (w 0x1d7c3b586eb0b17 0x1d843b487710e26 0x1dcc27288608bc3 0xcfc1cf8c5089cb) (w 0x1df43bf86ed0ceb 0x19d4371468b9116 0x218456e8b750e3e 0x12c0df84e50d16))) (q (q (w 0x175c2c6894904e2 0x13b42778149028a 0x69c20e841f0b1e 0x173a025c88b13a6) (w 0x163c37a87b71636 0x214422e85dd067e 0x197432f88150dae 0x139616382eb0cb6)) (q (w 0x1dfc345887912d1 0x222c272877d106a 0x12c3a583cf0e22 0x5742f0875d13a6) (w 0x310a025c55b0882 0x1c7c39086e3067e 0xb1c56c875689cb 0xf3c2c781a689db))))) (q (q (q (q (w 0x205436b85630bba 0xb1c276865b0cba 0x2a45c044ed8e22 0x13b438a877d0e52) (w 0x1cf4025843f0e96 0xd7406984770ab6 0x86c25a83810a66 0x12e25880fd0882)) (q (w 0x1cf4054c81115b1 0x1e842ad82c71826 0x1e9438c87770f3e 0x12e29984770096) (w 0x86e2ec8a510ead 0x118440a86d50eba 0x5742f081ef01ca 0x6660c0819886bb))) (q (q (w 0x11415282e303ea 0x7bc5c4811f007e 0x22dc2c7835d0a6a 0x157c49b83cf0882) (w 0x110445b85830b36 0x2b7201fc93707c2 0x1c0c397813f01a2 0x162c378816f02ba)) (q (w 0x18640f780e5025a 0x304c16386df076e 0x1c643bb879f0f42 0xfc3c387a50ec6) (w 0x24dc2c7859b0b06 0x34c23b804b116e 0x12c407e8441157a 0x2e94375403f8a66)))) (q (q (q (w 0x1da4389876b0e4e 0x2de451b40458ec2 0x285a025c7b70e6e 0x3945118ac3037e) (w 0x158c56788c7079e 0x2a2457c838a81a3 0x1a6434a83b70d02 0x179c025833f01a2)) (q (w 0x10741e7856281a3 0x211c30e8301107e 0x1cd41cf80ed0282 0x179c02580d10dea) (w 0x1b8c11084e48097 0x1d2c2f3804b0e42 0x1f2022c43f008a 0xedc3068141024e))) (q (q (w 0x8842b486af0d8e 0x1cbc3788531073e 0x1e9438c879f0f42 0x1cf42f380450f0e) (w 0x5c40b984410ab6 0x205436a821a808b 0x1cea068c5630097 0x1c8c3dd87bf1872)) (q (w 0xf3c3a780d10f26 0x11445b89370b1e 0x14cc01f815f02e6 0x110455e80d308ee) (w 0x152c01fc4b101fa 0x1c441638854808b 0x5743ae874b0e92 0x2b62068c4b10e7a)))))) (q (q (q (q (q (w 0x242c163873712ce 0x75c08f81ee824f 0x1d7c093877083eb 0x3440fa87630e26) (w 0x1cf40df80d308ee 0xedc544872481a3 0x1d3c38885dd0dbe 0x3b43fc41278bce)) (q (w 0x1e94391873b0df6 0xa9c1578757024e 0x179c2b081d7023e 0x1cf4068815f02e6) (w 0x15fc2968557037e 0x22dc2c7859b0b06 0x22b425a837f008a 0x24dc27583cf07c2))) (q (q (w 0x3f4220803f0aa6 0x34c23b8abd0962 0x11612681fe807f 0x2b0a068c39d1279) (w 0x26fc51540fd9602 0x49e06189ba823f 0x1161548045054d 0x21a20fac9590281)) (q (w 0xf3c08841ff8fe6 0xa9a088c41f0842 0x4dc0b28a7f1622 0x54c28387750b9e) (w 0x12942208a650776 0xa9c15786568437 0x245c60c85830b1e 0x205421286d50eba)))) (q (q (q (w 0x1d5419f845d14f2 0x1ba21aec4d50ea2 0x1d5419f843f8f0a 0x17242b882350ea2) (w 0xd741e789170b0e 0x1cf43a584d51502 0xde4348855108ee 0x1b4c10d84ad06fe)) (q (w 0x4040a6854d09aa 0xd760be8239007e 0x109408883b70ef5 0x117453c80610d32) (w 0x8d437444e58e4a 0x245c2c385c90ae2 0xcfc3c284e5079e 0x1d2c3a884d50eaa))) (q (q (w 0x2a0423b84e58e7a 0x12b41bf83790d22 0xfc0be82390436 0xd742a684d50da6) (w 0x2b6a1aec74f0aa2 0x54427242338466 0xde43488a8108ee 0x1d1c10d84ad06fe)) (q (w 0x15442a684d50da6 0xd7401f817d01a6 0x13f42c8421b8e9e 0x220436a819b0bb2) (w 0xb1434a881510a2 0x14c419f896908ba 0x129458489a886bb 0x17144bd44e58942))))) (q (q (q (q (w 0x1b8440386bd0daa 0x13ae1cd85310d6a 0x1d942758ab90335 0x1dbc1ae83cf09ca) (w 0x1da43b8875f0ed6 0xd7626d84770ec2 0x1d24103863d01fd 0xaa444585e7037e)) (q (w 0x4cc0a9816502d2 0x13962ad873d026e 0x47e4df8b2f023d 0x6fc275c8f30ea9) (w 0x13f609982a689db 0xd742878585026e 0x143e069803f0436 0x1d543ab833f0a41))) (q (q (w 0x1d2c3a8872500c2 0x10942008457029a 0x1a442ad873d0a1e 0xfc10d835d09ca) (w 0x2d7c53c450f81a6 0x1b94212874b0ea2 0x143c36985a9079e 0x34c23b835d09ca)) (q (w 0x6521aec21b007e 0x65625084a50882 0x66c35a88071589 0x1da43b8876b0eca) (w 0x13bc20e44a18ec2 0x1b8457e875489cb 0x6fc3a884bd0d3a 0x133c00681090552)))) (w 0x41453f450f884a 0x65423b874b0a1e 0x20b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,282282671486287056044932063263),(2,216055242899462),(15,118761685377159),(29,774704907479539853),(31,76171292748756839694975132),(34,8965964399368870363290),(37,12803121379716247748700),(38,9187573052624592330931),(52,788223404620783751),(53,7933036814230610911367),(54,67706930236360894685839503),(58,932332544376094855),(59,8080642281020750913695),(61,4169450606599229603919),(70,2312459644814704246859858249646127),(81,85837127803408787347546131),(84,1715933584797696047),(90,10551929466763308425241),(93,3172948079714691530758),(101,1058469622188712090),(104,3579082724901046706193),(105,8966113035201688485947),(109,139104932995265),(111,981870484633411611),(112,5050852365374812762992500056113287),(115,1841989291971141638),(116,37783101309056312685486140),(120,1139547611231772898),(126,7969961829223145652376),(127,1441288230401482800),(130,186346119905660761180466775367008890569263018046177371),(131,1094495670428213395),(133,8966104026352293486731),(136,534855082268526168386226962446),(142,7490215850328657715346),(143,8965964399368870273158),(144,1139547611231748280),(145,123709286916303),(147,1040450275608043655),(189,37783101309056310873382959),(190,2031857),(191,222104838832168),(198,31131758528153741401669642),(202,75264598429085712781074589),(203,17531121683048928624328710),(204,6494042138999717478534),(205,109412398870107956041179215),(207,1139540463197946044),(209,1621361843598065703),(211,75264635376620353927962834),(214,833262149740863630),(215,128108541042822),(220,614091105973980459235259416756),(228,846779545692659851),(232,133055739748507),(236,1661872248267030542),(237,128655343083563),(243,29319845736440269612998687),(247,76169411027718040785748122),(250,32342160285471891861487630),(252,626472622208523650349258932396),(255,73450877460084016599351430),(269,623995230935757854622996947150),(273,1842034374364004401),(274,911199133549191299056666550380),(276,869297544769167533),(279,123709286916241),(280,106114953126033),(281,9150670534185556746392),(282,132503232192657),(283,12765561280206010277917),(284,8966113035201688486074),(285,1139544861982859464),(286,7084382987553988771984),(287,8855301948225745174700),(289,1080969475564880016),(290,338961119039766766767393919116076919775310),(291,8855301946026721869968),(293,13355929156955920621615),(298,29319845736435871566487583),(299,1139534415615697111),(301,14020966716625669070901),(302,7707625170669437038695704552898632),(303,128150416794022560659816468),(304,102816753819818),(310,1094498966950027442),(316,122113314242282402439618589),(317,1562811199614845007),(318,37783359374302366711218200),(319,106115288629401),(322,119311441690777),(323,9298280542513239957673),(329,1032515439619671655611281924127),(349,75264635376620353927921863),(353,8633923006042299809964),(356,37478951172067865624117276),(366,1139544861915488429),(368,9335174031210683146397),(370,626472924513779036704038428858),(371,968386083560824967),(379,216059672625224),(390,1040450275608486038),(393,279805884750195533073965260814),(403,972895731106586825),(407,1094495120404390089),(410,134704738697353),(418,11585037196439035723823),(419,12175328513094859710491),(420,32039854976035745423245318),(425,1585335794821431325),(430,343045836853380263012503618826270454317147),(431,52895116803124042056564796),(432,130305953980587),(446,1139516821147631786),(460,1010189902838475293044974428166),(470,1121520016837714127),(471,1139544861982597307),(472,116562259992721),(474,309520072839559989372977274906),(475,3547423),(477,132506252378321),(478,130304208887976),(479,1974318),(481,70730425570698807668342831),(483,1982551),(484,8855450582408893153424),(485,1080987069898670224),(486,76473745672675772358877330),(497,1089990971155439762),(500,1982678),(506,856728260626651231203160195163),(532,1117015867252736089),(534,8597218685024632193230),(539,36271058496239748084465688),(542,3481903),(543,5313099192975042887727),(547,2398328957552807952398),(549,9187573055923462873301),(554,5132066197314019215469570044534936),(559,29319845736436971480891418),(561,7708172341677700124820318760296474),(563,8302021240249109840075),(565,66800641758581733673123996),(566,995415378779332754),(587,121510733349021),(589,1884247),(592,41875550224953372229724339406983880762),(600,1135030266232520860),(601,3023201),(609,1008927827197239452),(610,9335106460720444039306),(626,1040456322989613266),(629,70725776423675452793151530),(630,70728469675332362511728719),(638,995398884292706461),(639,1121523315305357481),(645,34155991682700714220847121),(654,189339823422387248353802923820079142084077892287275176),(655,1080977169931051089),(658,111225344855148633803726895),(661,1884374),(667,14315236413281755627560),(668,27808651491859996669722653),(671,12322934001327489499150),(673,1884275),(676,9335151511563211866284),(690,42041886288398863301690979102842609856),(694,9187564034979104710865),(695,1982694),(700,940939013525403965817992208413),(713,36271648864101102483046444),(714,36272091640008663774887976),(722,711654509138894875),(723,9298262528113656627335),(724,9298276039463033012434),(731,1837534626316075094),(734,133605830647955),(739,124523824041332732282282032),(742,1585329197751664719),(746,1121530463204868153),(755,927828394320977935),(760,1139544860908814445),(761,213856219643910),(762,1860080661596823626),(763,213308745809960),(764,594281949282544228503365836879),(765,1823983689688825871),(766,224851335921670),(767,224853617901608),(768,3023169),(769,2842939),(770,3547451),(771,37782916774058281973399612),(772,3481873),(773,3514641),(775,2914878330610391531537),(776,2351385),(777,3547417),(779,3514653),(781,3383583),(784,157784281120816),(785,103366643630123),(786,218256548134952),(787,216057524879400),(788,3186983),(789,1121523864993988761),(790,218258695880776),(791,1139547611231617208),(792,3318087),(794,116010960453811),(795,3350823),(797,1134992874514653275),(800,8080642265626245783698),(802,3547439),(803,34156102444244244965580829),(804,1139547611231772903),(805,222656742391880),(806,1139547611231699122),(807,3383611),(808,3416379),(810,309519165923766777377276010522),(811,14020088509750865256508),(812,76473708738656327737770163),(817,3547457),(818,1013428677374484683),(819,1085491220020134095),(820,2842959),(821,11585118278274758623261),(822,1441187618846343197),(823,224306009833544),(825,539798683541831705747122258066),(827,1139544860908855483),(829,5132066197314388150353245138157755),(830,9150566928848098377817),(832,3481935),(833,2744623),(836,34457559077345613054541842),(837,4868357718848538873382422930907178),(839,76473745663680668939780273),(840,1135030266232520905),(841,2842911),(843,3514715),(845,1053958323832209555),(849,1589814654229102662),(850,7708172360418669915138071471022162),(853,198467486580808),(854,36271648864101102147436584),(855,37783101309053563100954672),(856,3416427),(857,8855491120847081283680),(861,9335174031207529119901),(864,139103053766856),(865,4169450593402942357552),(869,1121529913046376658),(870,190767348006926),(871,1085473625149415596),(873,133605831188693),(875,3416445),(876,6862891406993494630427),(880,3383659),(883,864786795631353905),(891,102816485367922),(892,117657944973335),(896,1080981022584717456),(898,1121514518809747640),(900,8855401009271242760281),(901,131955220553809),(909,75264598406562216347639958),(918,968389380350853254),(924,226505905635416),(927,12322934001327489499206),(928,2951834876848101343246),(929,8264925050529462878257),(950,111527207249060129654824974),(962,3579082724901046837265),(970,113260301246479),(971,117658348617751),(973,29319845686888028321480733),(977,2031851),(992,1094495120471548102),(993,14832836817),(994,11142049619144025038865),(995,2629919),(997,157784281153584),(998,2914918868503522131982),(999,9150593986187708997784),(1000,3383599),(1001,83022926962826),(1002,194065882890262),(1003,34155733486838173420216342),(1004,119311240405195),(1005,747746613255447441372409577512),(1006,12322906976431257542726),(1007,1441214007528063023),(1008,1292559484488859662),(1009,1585329197751664657),(1010,968386083359498375),(1011,1288079525166702606),(1012,2031703),(1013,2031830),(1014,1884281),(1015,2031846),(1016,11142315338119512449038),(1017,1094477525801844870),(1019,118211527385238),(1021,102266997989522),(1022,139104596893867),(1023,1445688469694529562),(1024,2398346971950243561486),(1025,842269349062525062),(1026,3121505),(1027,3514721),(1028,2892097),(1029,37782510941179012280967216),(1031,157786428899408),(1032,3121473),(1033,102814874558598),(1034,3383643),(1035,2892123),(1036,2580767),(1038,1013431426891849943),(1039,139103322218696),(1040,12953296912),(1041,15101272217),(1042,1139531116342493384),(1043,136354475982937),(1044,1121530462063755417),(1045,9187573042176412975271),(1046,106114953126063),(1047,842260551895761030),(1048,1139516821147631770),(1049,1292595222710714416),(1050,102815008776326),(1051,3579082729848245289008),(1052,842269348257251467),(1053,3383631),(1054,2892111),(1055,3416411),(1056,9335174030110500782264),(1057,1139547611231748312),(1058,2744607),(1059,2951834874649078087697),(1060,990912328639307915),(1061,1134992872366907451),(1062,2398328957551734079502),(1063,1771099121151404851214),(1064,3481969),(1065,1135030266030686301),(1067,136351858401432),(1068,1441187618644942865),(1069,1089974476467503274),(1070,34156139382775536758947882),(1071,8634062630277010899082),(1072,4612208486566060326968),(1073,986406530055766216),(1074,7932816108707785031814),(1075,118208171532426),(1076,8633918497494601515146),(1077,76473561110659443088392348),(1078,32340684347767820887670790),(1079,11142315338119445266446),(1080,2398346971951317467150),(1082,12323478996806590398478),(1083,990912328639144095),(1085,66499000725604620498452614),(1086,12322906976431257542670),(1087,990912328974688403),(1088,3481963),(1090,139102985756733),(1091,986391134678106271),(1092,1657454966879428688),(1093,1080969473349263407),(1094,14020088508102268911676),(1095,1013428127551529110),(1096,1094495120404332698),(1097,13577366650333239574576),(1098,7969961830324536705174),(1099,1008925627905581208),(1100,7084252354570109820987),(1101,118211594215559),(1102,995413729243398294),(1103,972895731106144403),(1104,123709622509772),(1105,968389382498336903),(1106,136904298930380),(1107,8929066403223441719442),(1108,1089973925570625682),(1109,9335142501614171562171),(1111,9298280542513307254996),(1112,123709890977992),(1113,136903694032953),(1114,864792845294567576),(1115,9187577558973267247304),(1116,1715930838837313578),(1117,76473524289237686672859340),(1118,9335151511563212128460),(1119,15436898479),(1120,1859759),(1121,136355885326525),(1122,134156727500975),(1124,869297544030929050),(1125,1094495120471548054),(1126,1135041812513849533),(1127,846779546229530781),(1128,1094498968963555482),(1129,1121530462063894697),(1130,136905573990569),(1131,118211594494102),(1132,79167991570447),(1133,8154384215269987958920),(1134,120410617782426),(1135,1288077324264357913),(1136,1121520016703504534),(1137,8634067138824709456076),(1138,130304812941480),(1139,1441220604597829661),(1140,1842040971433844776),(1142,13356005721448725102666),(1143,1288079525166702614),(1144,1585320401323089943),(1146,134702725243050),(1147,157786428866640),(1148,1288061931101593622),(1149,12765709902292852490266),(1151,3579082731499056414746),(1152,3579064711052628934726),(1153,3579064711049407315990),(1154,13577312604388730871887),(1155,1585333595798102089),(1157,37783211917454912755327005),(1158,73450730012249808406995078),(1159,968370137823658119),(1160,4612122915974116999197),(1161,118761685926023),(1162,4612172457219889520669),(1163,8486475169637500305608),(1164,34156139337732942140547119),(1165,75264635363109005894017224),(1166,1121520017039089872),(1167,190771777732688),(1168,37783212016548400826384464),(1169,12322888959833724805134),(1170,1121530463808970968),(1171,103916265373864),(1172,1139547611231781084),(1174,10551947481162623344671),(1175,601709891971112877298493800648),(1176,9187577558973266985127),(1177,12765561280205473407007),(1178,1058466873409683661),(1179,75264118786712700272099528),(1180,716152614832693386),(1181,3579082725451138416654),(1183,1121530461929537689),(1184,986403780672577675),(1186,950362337122140307),(1187,986391685037899935),(1189,1040450275608510671),(1190,1288072926217846801),(1191,27505239328232134907518990),(1193,1914091971287842864),(1194,119861331779735),(1195,9003105606939157643476),(1197,7708108006276379231926934898704443),(1198,1032515441575152628765896966170),(1200,4169319985712931749905),(1201,1139540462862344379),(1202,9187573047126564462797),(1204,309519165923766794971811274812),(1205,6604650535400697315462),(1206,136902151184556),(1207,3394610782210705539094),(1208,4612208486017445355549),(1209,1135026963334570077),(1210,1139544860908806301),(1211,118761685827607),(1212,87420973490319),(1214,76473745650166570851860680),(1215,120960977551387),(1216,1022604971449958754996294475818),(1217,118207567044691),(1218,4169432579004432842800),(1220,711653963477475462),(1221,12765709898993713274909),(1222,118211594018951),(1226,827042477460455760500823244872),(1228,139103053611165),(1229,14020088509751939129436),(1231,8929206035155875692742),(1232,1139544311555875029),(1233,1139544311555645621),(1234,116008611299462),(1235,1040449725516685447),(1236,8523368657785053659340),(1238,4612208489316651565116),(1239,13577312602188029632529),(1240,134702188298408),(1241,1094498968359354514),(1242,76473192009122789901680778),(1243,1139516821147566234),(1244,986391685037965469),(1245,1040450275608019079),(1246,3579082725447916797974),(1248,1974499),(1249,118207768879242),(1250,1058452027854921882),(1251,1089990971021205705),(1252,8929264583050610270409),(1253,120960977158219),(1254,1139514622124392616),(1255,968361341193699466),(1256,139100906021032),(1257,1040450275608092807),(1258,4612172460518827057181),(1259,1139544862318362829),(1260,136903762043084),(1261,136903761952921),(1262,9298280542513307295960),(1263,1441220604597854264),(1264,1441220604597854256),(1266,616564265785070719723181252782),(1267,1139539913106481325),(1268,1139547609687875765),(1270,8966135553747701547142),(1271,9335174031210750632136),(1272,1925232),(1273,130306826453197),(1274,9335174031209609765079),(1275,118211594469399),(1276,76473745663681217957617864),(1277,24181431311148993462222862),(1278,1121529911972421813),(1279,1135041812513841332),(1280,711652314142883979),(1281,9335174029561080512725),(1282,134704336044232),(1283,74961665925842512922214550),(1284,1121530462131069129),(1285,4169450602750334599185),(1286,986399382491603098),(1288,121510599155912),(1289,1121529913046393045),(1290,1094495119531794579),(1291,1094477525197996179),(1293,202866405605456),(1295,1121523315305160857),(1298,1589832797848731696),(1299,4169432588351825109009),(1300,986402131471908998),(1303,8966104026902922125513),(1304,1139547609419415733),(1305,32342123247851515010080785),(1306,1139544311153000629),(1308,2914801762269296582678),(1309,9335151511563211866289),(1310,106115557187752),(1311,1094495120404078731),(1312,74055672631994578025996458),(1313,972895730300936330),(1314,968361341394993287),(1315,134155586912370),(1316,120410953375858),(1317,851283140420542555),(1318,134154512908402),(1319,85770296107069),(1321,136349642924089),(1324,1058448728715903115),(1325,56220363837385567984287809),(1326,119853948723275),(1327,1747432393037717551),(1329,1824007878944710662),(1330,123709890822301),(1331,1819489987075645487),(1332,102816485294234),(1333,1139531114798727325),(1334,9150593986187239162008),(1335,5132004284896811607564590490239115),(1336,623965304708416006500263616559),(1337,981904030141407378),(1338,124259378307186),(1339,1094495120403939478),(1340,3579082731499056414794),(1341,1094478076094881962),(1342,1139547611231781052),(1343,1094478076094660755),(1344,1121529913046163637),(1345,103366643761299),(1346,1892458),(1347,1892430),(1348,1288079523287638030),(1349,1094502817254269129),(1350,2398346977998698528794),(1351,9298023808193931870364),(1352,9298023808193931911324),(1353,8486470663288824971407),(1354,8486470663288824971398),(1355,1094498968963571890),(1356,1094498968963571893),(1357,18438037404183536125165574),(1358,8966135553749580988562),(1359,1089973925906169995),(1360,8929093429219252453522),(1361,1925222),(1362,1040449725651321031),(1363,42041784876348427154792627861454028955),(1364,1094502817254269082),(1365,2398346971951317467174),(1366,1085473625619234989),(1367,128107534688406),(1368,1121530462130905240),(1370,842274847292006575),(1371,124258908258418),(1373,1139531115805270173),(1375,102816350888050),(1376,1433712),(1377,7969961829221736317074),(1378,1585329197751697487),(1379,1139516821147680944),(1380,1139547610761617589),(1381,9335174003719671251113),(1382,1085491220020134100),(1383,12765628834750780792858),(1384,990912328639144093),(1385,4908912642396202648349303235002568),(1386,9187460452737296728210),(1387,1121524415823773900),(1388,1441214007528095791),(1389,9150454358104169881752),(1390,4612208486566060294173),(1391,1121523863249158325),(1392,1892398),(1393,1925166),(1394,9150454358653925695640),(1395,12953313296),(1396,123154966913105),(1397,106113543315537),(1398,166582521921624),(1400,106692315775975040330727453),(1401,15089576277628300705802),(1402,13356005721448725102634),(1405,8265069165717538734161),(1406,13355924648408021327914),(1409,103366643605651),(1410,9335115474518849102011),(1412,1013431426757615773),(1413,1121502422705234089),(1414,9187347846801613250732),(1415,65893947393870761792094364),(1417,1099011914909573335),(1418,1094495120471548039),(1419,990912328102273181),(1420,1058466323049701515),(1422,15200680128819680116784),(1423,75264635255001721095913624),(1424,9003105611335123452051),(1425,2398328957001978265617),(1428,1288055334031802385),(1430,1837537373954220104),(1432,12987070839973862924305),(1433,30830781564451929039388678),(1435,1121529912375124149),(1436,37782510941179011878084630),(1438,1013430876934668495),(1439,12765583798204147130397),(1440,1139547611231649980),(1441,9335174027911947329752),(1442,1089998668676251814),(1446,9298023808193999020188),(1447,842271545871089778),(1449,1873559573903409231),(1450,3579082731498989117471),(1451,2398346971400487747601),(1453,1121529913650340019),(1454,9187451442788792991913),(1456,136904834941030),(1457,14942272553111431372815),(1458,75264635291046463315312792),(1459,1288072927291629590),(1460,76473745663672971553325268),(1461,9335174031209408135340),(1462,4169450606599229636687),(1463,747778050492341194612722188326),(1464,4169432588352093806640),(1465,9298140877039728304144),(1467,8043492070650799079567),(1469,34155733486838174628380719),(1470,25390246441301327309316143),(1471,32342160285471891861512206),(1472,37782879876059934434238478),(1474,1121528813870317752),(1475,1360181098864492558),(1476,981871590655615111),(1477,96723363809133160428929071),(1478,102260688543771),(1479,1121529912375025817),(1480,1094478076094881946),(1481,8855491110951476633678),(1482,1121530463137374361),(1484,9298212975316300472413),(1485,1099011914909302969),(1486,950362888019001491),(1487,32342344752912628957028366),(1490,34156102417216046910119953),(1492,3579078221848289452046),(1493,9335151511563211907253),(1495,15680867498409660645424),(1496,8855364976073895190575),(1497,8560118009301033877543),(1500,12323321316393806856271),(1501,12766200791903456845850),(1502,34155733468823776722804767),(1504,1067474072664383642),(1505,5132063721434125112150308842307734),(1506,76473745663672971553079447),(1508,8855504605810728960144),(1509,10552519480646496935958),(1511,932332544376094859),(1512,8560262142083443261511),(1513,15906685155),(1514,1053939631262097546),(1516,15680196381248863199246),(1520,100949475365900790123339790),(1522,118761684787223),(1523,15237573604870793191453),(1524,1094495670428688586),(1525,11585118260681968443421),(1526,4612208489316584456252),(1527,100949475383920686996774982),(1528,36574175444400738629328943),(1529,4169432588351825379376),(1530,4464621021529241034799),(1531,111232981865750740874043440),(1532,1139531116342124698),(1533,1035942827086372998),(1535,7121285486749288890523),(1537,1139544861915750605),(1538,616567590663134072626495529160),(1539,8634067138824709456011),(1540,990912328303599755),(1541,8302021240799134081227),(1542,5050921698178590426483416756330647),(1545,114852565058373786924490781),(1547,73450766923757856256327884),(1548,75264635376617605148704920),(1549,94909310753730187271462938),(1550,15436898511),(1551,1859791),(1552,13577884615420161097793),(1555,9335174031209676865688),(1558,15100796992),(1559,968387730009702535),(1560,138542559223837),(1561,623994323982787374919075618842),(1565,113259361591311),(1568,3394610782212584628246),(1574,37782326473734976247775261),(1576,24181431311148993462222865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cec39a819b0e6d 0x1a741db86e116ce 0x1d2c3a884bd0d4e 0x108c05780c70e7a) (w 0x139421281050622 0x6542ad84cf0942 0x34c10d803f06ba 0x13ac3a5410588ee)) (q (w 0x133c40982ab037e 0x174c0c2828c8337 0x4cc15581dd11aa 0x139600389bb0186) (w 0x1eba275c4bd0f51 0xcfc28a84bd0d66 0x2054440869d09d6 0x13ae07284610d2a))) (q (q (w 0x1d2c27584ed0555 0x15fc0cd84e5084a 0x128408283cf0b0a 0xd740ca855b099e) (w 0x11dc069821b007e 0x1a7441d8874820b 0xfc09b81048337 0x12862988918820b)) (q (w 0x1d7c3b587650e7a 0x13963b087690ee2 0x3142054c0a91119 0x1eac379833f15f6) (w 0x9c45d944eb8f52 0x198c32282ed040a 0x13ac28f84bf0d4e 0x73c34581870a0a)))) (q (q (q (w 0x222c01787f3037e 0x53c15382a90486 0xbe39e8101029a 0x2b0c121c5831831) (w 0x1fcc0e78187143e 0x204c53f82a70552 0x87c5b844ed9502 0x2a0401784ec8a1f)) (q (w 0x11dc0ca84e50e96 0x4cc12182a689db 0x13b448989bb0186 0x4dc23b819509ca) (w 0x13b640981fe8487 0x2b6412c81e90fb5 0x148610f8b7b1232 0x14842798bb90ef9))) (q (q (w 0x1d5c1cd8b6f0312 0x1a7433186451076 0x14143a884bd0d4e 0x6fc0e78187033a) (w 0x136c27688130552 0x109439e874b1502 0xbe540874b005e 0x1d4425e88171775)) (q (w 0x626212874b01ca 0x1442758aed040d 0xaa4445814b037e 0x21d20cec14f018e) (w 0x1d5c1cd872500c2 0x1d4425e869d1076 0x1cf43a58189033a 0x10940ca8477005e))))) (q (q (q (q (w 0x4142728243026e 0xd740ca86910ab6 0x86c01f80d308ee 0x10fc3a8402f8e9e) (w 0x59c3aa874b067e 0x11dc0b5855b0e7a 0xbe3a7803f005e 0xb3c58581330089)) (q (w 0x2ec42128a0a820b 0x2e4c3c786ef048a 0x13aa0c4c7890f26 0x12fa0cac7ab0e86) (w 0x6220cec5e70336 0x6fc0ca418982ce 0xb3c09981670552 0x59c28f819c832b))) (q (q (w 0x11dc0c4819508ee 0x41608281510e7a 0x29120c4c02f0fdd 0x40448741958202) (w 0x90e09b811e833b 0x1182122c7f30559 0x160c15380e50096 0x1f941e78c190b1e)) (q (w 0x135408f830b1226 0x29942528477026e 0x1d1c2af875d0882 0x86c017818901a6) (w 0x12e01f816b007e 0x47e48b8583116d 0xaa2121c19d0485 0x176407286d50bea)))) (q (q (q (w 0xd76298833f076a 0x20543a8869d0b99 0x2a521fac42507ea 0xbac3bc443f8192) (w 0x3c0cb81e1158a 0x6fc01b8a17087e 0x25a428c83cf011e 0xabc33186e1100e)) (q (w 0x39436f86d50dba 0x163c1da85d906ba 0xcfc3ab853107ea 0x11243aa875d0402) (w 0x117413d8756811f 0xf3c3a88755067e 0x1a44121808f122e 0x34c3a3804b0e96))) (q (q (w 0xfc10d802f0312 0x86c017855f08ee 0x34c3a3804b020a 0x1d3c0c4821b007e) (w 0x245a025c7a3005f 0x1d42047c3fd0802 0x1d2c3ab80d3958a 0x14a40268ac2820b)) (q (w 0x5941548a7f054e 0x54c22081370266 0xfc017804b0472 0x20fc36b86a4809b) (w 0x62434f81048313 0x47c1e7858f0eba 0x2c0a082c917116e 0x6540a5800d026e)))))) (q (q (q (q (q (w 0x4dc15441898202 0x201c06941958202 0x62402882070c86 0x87c0ca81bf03ae) (w 0x1d5c3a4873d08ee 0x96c13b85368313 0x1b5c2f98b7b1232 0x2c41a087490cc6)) (q (w 0x2ef4353869f0166 0x1c9437e84bd0fae 0x6243a8875d0eae 0x41421284490e96) (w 0xfc2a5873d08ee 0x154c11c85570096 0x416017804d0d22 0xb3c2a5811f09f9))) (q (q (w 0x139c5c382a8823f 0x20ec0a0838d01ca 0x1a743a98645076e 0x1c9425d80610d4e) (w 0x1d2c3ab87510736 0x1cf408f8425059e 0x155c11c81510a96 0x12c01f8477020a)) (q (w 0x13401785530d22 0x27f446a8b1e805f 0x2dc201fc3fd080e 0x1d3a025cb7b1166) (w 0x56407f402f805e 0x1345b38724809b 0x117434c8663076e 0x26a421083cf015e)))) (q (q (q (w 0x207c12b821f0612 0x1d543a48757067e 0x11dc2ad873d0e9e 0x1d2c017849f0946) (w 0x3f42c6404d82fa 0x13602687ee820b 0x21445fb821f15c1 0x2b1435386a10cc6)) (q (w 0x1d242a687570736 0x11dc3a5875b0ea2 0x1ba2026c7ef009a 0x5640ae8a530a16) (w 0x30840b780fe823f 0x187c30d88510cb6 0x47c39280611512 0x1d243ab84f7043e))) (q (q (w 0x1d3c3ad87110ea6 0x152c2ab873d0e96 0x143a08fc04d0aa6 0x1d443a9875709ee) (w 0x1cf42a5874b0eb6 0x1342a984770aae 0x47e3a4811f009b 0xbc08f84a70099)) (q (w 0x2e24006404d8e92 0x160c1be82a703a6 0x1fba08fc2d107c2 0x28ec56d41898ab6) (w 0x1d3a0cac2d10a92 0x6542ce84570bf2 0x55c2a684770e96 0xbc11c804d103e))))) (q (q (q (q (w 0xde41bf81b883c3 0x23c2af89a3095e 0xbc168881f09aa 0x6e40f083c28373) (w 0x13440f81890e7a 0xa9a0dcc02f0472 0x65406485831712 0xf840af817105a2)) (q (w 0xc242a689a90842 0x78617c88a105f6 0x86e168867306f9 0x1c443aa8b7f0e49) (w 0x1cf42f3874b0e9e 0x90e0af81730aa2 0x5c40ca811f0209 0x13540af82430abe))) (q (q (w 0xbe426188a103c2 0x13411c84770372 0x13ca082c7a3005e 0x3f406483331136) (w 0xa9c2c085831786 0xb440ca813314fe 0x58c2a68309094e 0x4143f7899902a2)) (q (w 0x1e8c017804d0472 0x34619f80d0809b 0x52a082c4410ac9 0x6c4347406d80da) (w 0x25540368176823f 0x161c55388b70892 0x15442ad84d51342 0x41426185970472)))) (q (q (q (w 0x5e2036c02f009a 0x52c537800d00ce 0x161c5538c1912aa 0x165c2a689c1011e) (w 0xbc02682390986 0xfe200803e8373 0x8fc0db89790101 0x78627481870242)) (q (w 0x25540a58a6f1271 0x2ac40f08587154e 0x21ac16b82d302f2 0x2c840dc855f0b2e) (w 0xe041bc859700da 0x41411c803f095e 0x4140bb802f009a 0x21aa01fc02f009a))) (q (q (w 0x8e4047806d939a 0x130c017804d0b2e 0x69c1fe806c8373 0x18bc46a82830372) (w 0x8e4082803f0892 0xfe017804d0b2e 0x18bc2e788d50a39 0xfc2cb8441103e)) (q (w 0x1dfa036c02f009a 0x222c3a8883716e2 0x912082c4250e96 0x236c031814700ce) (w 0x13d40dd81050373 0x20dc3a4410588ee 0x1cf40f0c88b0ea2 0x6dc0dc8425055e))))))) (q (q (q (q (q (q (w 0x47c29481050242 0x155c39e84770a96 0x61c46a84af055e 0x23c43582d305ae) (w 0x8e403685530986 0xbc2cb803f01e2 0x23542248177009a 0x21ac16982d7030e)) (q (w 0x8e403684c3011e 0x13401f85530b2e 0x324557403f805e 0x1b60af881f1712) (w 0x21ac45b83fd034d 0x26dc541806d0986 0x23541408289077a 0xdfc4ec862f0b9e))) (q (q (w 0xfc06d82d1075e 0xbc02685970472 0x306406c8aae807f 0x173c28186bb09aa) (w 0x1b62cb82d913b2 0x14f42918261030d 0x1aec469806d01e2 0xb644cc85970956)) (q (w 0xef409989b680db 0x1aec469806d0502 0x129c16c867b1332 0x165c01f84ab0952) (w 0xbe0178239009a 0xbc48b808f15a5 0x1362d5875a807f 0x1b65328b091391)))) (q (q (q (w 0x9a01fc8b1007d 0x54c38a40278066 0x23e2428c4c8067 0x127c24889c112ad) (w 0x141c40f41058b2e 0x165c08284410b9e 0x1c7415e8766820b 0x6e63018236834f)) (q (w 0x8de09f88ef0db1 0x177211cc0550285 0xedc11c423f858e 0x9165f2838c8487) (w 0x24945c2826913fd 0x154113880084af 0x1b6249806c84d3 0xa0e21784330cdd))) (q (q (w 0xd0619f81c313f5 0x1a221aec6830719 0x15a21dec3ed0816 0x1a7435e84bf06de) (w 0x141c50243c38742 0xe321f6c5d70ba6 0x211429f43f580c2 0x10fe557850c880f)) (q (w 0x50a252c0eb0281 0x12be02984a98fc2 0x12ee5b3839b11ed 0xdc00a81a11535) (w 0x5041048207010e 0x9641db86450286 0x5401b85fc89cb 0x5041048207010e))))) (q (q (q (q (w 0x18430d87d116ce 0xde5fa8bf0802b 0x198c17684e505d5 0x13ae0898a5889cb) (w 0x13b6260883d0719 0xabc2f844fd8736 0x198c42882eb0a4a 0x87c26086a70d42)) (q (w 0xb1c56c450b8736 0x147611087c48a1f 0x1192290c11708e5 0x217a294c67f107e) (w 0xca296c1190132 0xce23e8779090a 0x6665478a910331 0x14ce5e289f50c5d))) (q (q (w 0x119229ac33f0f71 0x15b426645378d26 0x153448b803f159a 0x28cc39845618a9e) (w 0x216a2b1c6f30f52 0x294c3a4426184c2 0x90e12186848acb 0x24942b6c42d0b9d)) (q (w 0xf9656983e48aff 0x80c39e45858b42 0x15c65a185708407 0x1a0426683930715) (w 0x5040fa861f08ee 0x206414c458b867e 0x2f2c11b87628b23 0x166e23b84be846f)))) (q (q (q (w 0x4fa2d0c2270ad1 0x11f425e45c58822 0x17c616782a88bc3 0xbd2133c26715bd) (w 0x11f456245f58502 0x180e1d484be8bf3 0x15241328b0d03f1 0x168c2a441f9839a)) (q (w 0x2741f345a3830a 0xb0a306c3fd08d2 0x6142a589c104da 0x30843a4424d849a) (w 0x119619f846484db 0x21409f861101a9 0x2132042c3d50116 0x11c2308c5650f2e))) (q (q (w 0xb7208ec46f023a 0xfa30cc53d1482 0x15ba01fc91d0882 0x75c453456f87ba) (w 0x87c10244eb89d6 0x18f61588222840b 0x502300c6010a49 0x19ce02983a91066)) (q (w 0x217a0ecc1d90ad1 0x19d600581190d36 0x2dda300c60115b1 0xb64467467b8136) (w 0x7260eb81c88d07 0x25320ebc061071d 0x195a344c2270f96 0x224a32bc2eb1022)))))) (q (q (q (q (q (w 0x7c40ee468b843e 0xeb450141f18102 0x1c243d543ad8246 0x1a461ff83ea8d1f) (w 0x75a349c3e30ba6 0x1eaa34dcb67108a 0xe3228fc51f15f6 0x11f4068440d881a)) (q (w 0x3b42e2898a81a3 0x1c942e2c8150c36 0xfe42ca46a58cb6 0x8fc12d85df03d6) (w 0x185436a812f025a 0x16cc39280ed0b8a 0xbac0d284850b5e 0x1a943a488e7058e))) (q (q (w 0x4be23e8b54825b 0x6961138ac10e79 0xd1a0f5c54d0ead 0x117423085310cf2) (w 0x109c205825d0c5a 0x12f456283a1074a 0x1a6435386df097e 0x8fe23e85af0b66)) (q (w 0x11439e87d7150d 0x8fc1db813f01ca 0x6041e3854d0eae 0xb54204852b0e4a) (w 0x1d4423e812d0e22 0x1cf410c84e4868f 0x17cc022825b0bee 0x39409e86630dae)))) (q (q (q (w 0x23fc353869f0072 0x2e420888f114f2 0x11f41a380b7081e 0x6041e387490ea2) (w 0x1c4416a872503be 0xe7c1c64045825a 0x96e0b286f8816f 0xfe620483478e4a)) (q (w 0x102e543806115c1 0xc8e2b383230b25 0x40e585310d16 0x18943198639031e) (w 0x213c16081a10c4e 0x87c3ef8ad90952 0x186c32d861f10a2 0x102c57080018286))) (q (q (w 0x1142a6875707f2 0x77c39287110a56 0x4b42d785b50812 0x156c29540458e92) (w 0x14aa1fcc4090397 0x1046204840b8a9a 0x1d440e0825b0001 0x139435b823f15ea)) (q (w 0x1d542088757043e 0x16d41e384cf09a6 0x102429585af0e4a 0x10464118a1e84b7) (w 0x1e5c00082c51001 0x139411f87510822 0x1d6c39285b5043e 0x7ac204852b0b5e))))) (q (q (q (q (w 0x1cf412d8a81030e 0x16bc3ad83c707f2 0x2a1a000c4090a56 0x14ac1fc873d00c2) (w 0x1c9438880010812 0x1d1c3a4812d008a 0x11650b87588003 0x1b02096c55d0e79)) (q (w 0xb644dc423f8a06 0xf1e2cb858684b7 0x22ea126c5510499 0x212460343f985fa) (w 0xb9e17c82e68823 0x3012213c00b0a59 0x1144606452d85f6 0x13ae00584ea8b0f))) (q (q (w 0x1612189c39f0625 0x88433945858b92 0x7560ea81f88b2b 0x16120fcc0570625) (w 0x1f2c0a043138b2e 0x2c522c2c053043a 0x87425745af8892 0x171628284d48b6b)) (q (w 0xbfc2f6837f14f9 0x165c282850313a2 0x17ce2ac88e28bbf 0x1d5a203c4070285) (w 0x269c00645f78b9a 0x120c240864a8c2b 0x120e16d8a348903 0xe6c312c53113a9)))) (q (q (q (w 0xaee2cc82ba8c4f 0x1d5a316c6cd08c1 0x18e63a5875517de 0x119213dc27b08c1) (w 0x93c2c6464b81f6 0x1f443f8424f87c2 0x19ce02183648b1b 0x19e65a088e51251)) (q (w 0x1a962f7888905e9 0x24a2190c3210779 0x502359cb4103f6 0xf3c4c546b591ee) (w 0x1c4c16387708d6f 0xd6c08546b99096 0x1aee45285d68217 0xf74489835b10f5))) (q (q (w 0x198c56c435b97d2 0xe5c59646c98d4e 0x17ba1cbc4bd0982 0x1b364cc82ff0a82) (w 0x1c443748ba50ea9 0x127c56b46d18eae 0x29f43ac449f8946 0x1b6e2a988748db3)) (q (w 0x1d5c374805717c1 0xa45e846dd8ea6 0x26bc03f80b709ea 0xe7c42886090d02) (w 0x16943894029844e 0x1fe06f876301da 0x1d3a06fc59711a9 0xe7c2d045a5971a)))))))) (q (q (q (q (q (q (q (w 0x1826448802e8b43 0x1172371c0091219 0xdb428a46e5879e 0x4a403e436d86d2) (w 0xea430588070c06 0x18bc06f89268253 0x1ffc33646eb9682 0x2e6c2e946ed856a)) (q (w 0x1bc64d687508ddf 0xaa4234813310d5 0x19341fe809f0ff6 0x1d643598597078e) (w 0x7cc25c8bd310ae 0x2f6430f41fb83f6 0x1bd611c839d00aa 0xd2237cc3dd1319))) (q (q (w 0x1baa1a4c03906d2 0xb2c5c843698d66 0x1bfe1658a7a8df7 0x1bfc0c3811f1595) (w 0xf441e98b32823f 0x2b3c22e8013006a 0x20ec40a887d0712 0x14c2724013867e)) (q (w 0x2f540f84035843a 0xe2610f8bf283e3 0x17320c1c183048d 0x86a123c7df1012) (w 0xaa21e8c2d1173a 0x11c44d98b131186 0x247428f43d387ba 0x68c10443dd8726)))) (q (q (q (w 0x15aa0d1c2210ad6 0x68e11081a3064a 0xf0437fc3d9122d 0x1bfa1e0c4410776) (w 0x245a37fc2fb0876 0x165c1724327864e 0x19cc01d838485cb 0xb961728b408077)) (q (w 0x276417f82bb0839 0x19ce51284be8577 0x2c5a257c221095d 0x198c2874709893a) (w 0xcec23b893a8e27 0x11ba38ac47508e2 0x186c19d869d0b36 0x1c5407281410e82))) (q (q (w 0x166e03a800c88df 0x1c5e5f588190949 0x17ba38cc49108e5 0xf64193471d853e) (w 0x199e33384cd159a 0x127e1b4849f1085 0xba38fc2b712b5 0x1c862ae88c11626)) (q (w 0x1c8e02a82450471 0x2dac37782dd09a9 0x1bbe59b849f0b2e 0x1d62393c0f10eb1) (w 0xa4c3ac4729952e 0x18342c186768527 0x1cbe10688f48e57 0x1ff40f6859715c9))))) (q (q (q (q (w 0x165c3f541ed85a2 0xf1c24f84d48e63 0xf9c2638731032a 0x7b41688a8307f2) (w 0x2f24572473187d2 0x60416889631682 0xfa40b987310e67 0x11ac30c47318396)) (q (w 0x1ccc24881330e62 0x7b446482a502e6 0x72e1f481cb05a2 0x5c40e580db0465) (w 0xa243f541cb82be 0x7dc53e87ea8467 0xb4411981f7958e 0x7dc1f4423387d2))) (q (q (w 0x13c401341f785a2 0x514261800d09de 0x56c4a38113028e 0x23240998a830302) (w 0xe4c4de8724804f 0x2e2433d80310102 0x7f423b82f30986 0x4cc0ba879714fa)) (q (w 0x165c16e84d5004e 0xa3c5a0872b078e 0x23240728181030a 0x7b415281f70396) (w 0xc616883e90466 0x1c3c05281ab0d59 0x1d5c06a80d7120a 0xedc309885111be)))) (q (q (q (w 0x1bf43a586a70d42 0xc642e78425097a 0x125436085590bbe 0x11dc2dc81df0062) (w 0x1e5c26d8a7d0a5e 0xb7426a80270266 0x2d0439583c70b2e 0x6040c2828f01b6)) (q (w 0x9c40e588c901ca 0x8cc0f682a503ee 0x1d443a682d107d2 0x148c08f40278396) (w 0x29f42a4864901e2 0x36c01382d10b2e 0xa04137402787d2 0x9e01387ea8063))) (q (q (w 0x52a052c5550e95 0x57c39240d59526 0x3ac2c884a481af 0xb4416140f180a6) (w 0x86c1e8889e8227 0x168a08fc0271062 0x167c5d5414585b6 0x72e01789288357)) (q (w 0x28c20efcb0d0e79 0x27c44341ed93b2 0x1b8c3ac409f90be 0x7f661d887483ef) (w 0x2b24013853b03d9 0x1d620a2c281028a 0x134c3ac41ed8b12 0x8ce2b984d88437)))))) (q (q (q (q (q (w 0x94a137c5810eb1 0x15cc1f542538ae6 0xa3e2cb87588503 0x1d6216dc59d0eb1) (w 0xf6c3ac42dd87b2 0xf661f0875887a3 0x1d621edc5830eb1 0x20ac3ac43e18b32)) (q (w 0xfae448875887d3 0x22ba235c57309ad 0x23443ac44d38ae6 0x13662d4875889af) (w 0x1d62278c9290eb1 0x25943ac43f987f2 0x160e2b9899e8b03 0x1d62225c44b0eb1))) (q (q (w 0x1b4c3ac45899342 0x166650987588b2f 0x1d622cec5731391 0x27d43ac459f8f82) (w 0x177e2b988aa8b53 0x1d62309c573138d 0x255c3ac461993f2 0x1ab650a87588cf7)) (q (w 0x1d62369ca2f0eb1 0x2a743ac4107820e 0x1c3e54c87588dc7 0x2a82395ca810eb1) (w 0x15cc54f47318ae6 0x1cd655387588e67 0x1d6239bc5731199 0x15cc4ee473b93da)))) (q (q (q (w 0x1c6e38d87588e8b 0x1d620e8c57303a1 0x19343ac476194fe 0x1d8e46287588c9b) (w 0x1d623b2cb150eb1 0x15cc2d347679626 0xa1e2b982868b4f 0x1d62090c1210eb1)) (q (w 0x28fc3ac476993fa 0x1dbe4f787588ed7 0x1d623b8caa90eb1 0x29dc3ac432f865e) (w 0x1dd64d187588ee7 0x1d623bbcb210eb1 0x2d043ac47799516 0x18be31787588ef7))) (q (q (w 0x1d623bec95d0eb1 0x15cc42d46498c92 0x1e0649787588eff 0x1d6222ac4550eb1) (w 0x161c3ac452d8a5a 0x16f62de87588b0f 0x1d62017c02f0eb1 0xb843ac478797d2)) (q (w 0x1e2660b875885c3 0x1d623c5cc270eb1 0x7fc3ac478d96b6 0x95e2b9825683ff) (w 0x9823c7c5731689 0x15cc1f242618ae6 0x1e465b4875887cb 0x1d621e3c3c70eb1))))) (q (q (q (q (w 0x14cc3ac47939086 0x41608287588a67 0x1d623cccb370eb1 0x15cc0ea424d849a) (w 0x13ae2b984ea83ab 0x22a2349c5730d25 0x15cc1f1479d8ae6 0x16be2d7875887c7)) (q (w 0x1d62348c5730d21 0x1acc3ac46cb8d96 0x1bae37587588d67 0x1d623cfcb6b0eb1) (w 0x18243ac435b86b6 0x120e24187588c13 0x1d6233cc6790eb1 0x42c3ac40df81be))) (q (q (w 0x93e12787588217 0x1d62172c2e50eb1 0xaec3ac46fb8df6 0xf061e087588577) (w 0x1d621b4c3690eb1 0x1bfc3ac47a19196 0xf4e1e987588dff 0x1b237cc6f90eb1)) (q (w 0x199c3ac406d8ae6 0x127e24f87588ae7 0x1d62333c7210eb1 0x6ac3ac46ef8dde) (w 0x72e0e587588357 0x23fa390cb8f0eb1 0xa923acc74f10a6 0x1cd41ed818705ae)))) (q (q (q (w 0xb7410788c10eea 0x3940ce87510eb2 0xf8c1e784250322 0x243c08b80091136) (w 0x64600380251486 0x644107c4410fdd 0x156c00380251486 0x6462ad820e804b)) (q (w 0xbc0c8878b0fdd 0x154400483c90502 0x243c08b855d0ab6 0x1fba0c8c15d02b2) (w 0x31c2ad819111c2 0x60c5a6877e8323 0xf2414041838426 0x132c1c288a0841f))) (q (q (w 0x151c1078913098e 0x240c181cd009e 0x15741b28551033a 0x5740128557000e) (w 0x45c0c8807302be 0x14a43ee4183921e 0x1d3c3aa874b067e 0x175c27a826c8323)) (q (w 0xc040c8420f84e2 0xf3c1e4c4210323 0x1fbc470844107ba 0x3940ae8183005e) (w 0x15742ad8551018e 0x60e48781170aae 0x3940bc84490791 0x27645ae43c98a3e))))))) (q (q (q (q (q (q (w 0x1cac1c284cb830e 0x1a4c02785470b32 0x154446080090452 0x155c003855d06ca) (w 0x13c0c880e0809f 0x3940ce84b10792 0x45c2ab8073018e 0x147c1e58025121e)) (q (w 0xf3c0c1855d0aa2 0x61c0e68212809f 0xb440a28b0b105a 0x280c1e688b681c3) (w 0x3840bc844905ce 0x243c08b819d0012 0x942ad855100e6 0xbd2027c04f0306))) (q (q (w 0x172c2d387370e5e 0x154401280e10876 0x10fc2e840e180e6 0x156c2a8822d05e6) (w 0xa840188b0c8323 0x64410981cd0546 0x10ec05380c701c2 0x1cc01280090892)) (q (w 0x2ffa018c19d121e 0x1cac55b871b105a 0x244c22481790062 0x31c0ce890f009e) (w 0xc60c481831182 0x13e2e48313083d 0x1a440de85cb1225 0x242a4864d009e)))) (q (q (q (w 0x1d8c2c783b4809f 0x1d5c3aa874b0eba 0x154442985430e9e 0x29e2ae855b0aae) (w 0x108c015830b009d 0x19342d18691030e 0x73415080a70a92 0x23040728009041a)) (q (w 0x15742ad85570aa2 0x10fc13381868057 0x84c15280690456 0x243c08b819d0056) (w 0x60c012855b0aa2 0x31c018818900e6 0x61c55a85d08057 0x1a4115843f1362))) (q (q (w 0x243c01582a30426 0xc4012855b0aa2 0x960c48073018e 0x20c40e981d5169d) (w 0x154401289b705a2 0x1d8440182a88057 0x1cc4399809e8063 0x1f72027c55700ee)) (q (w 0x2db441d8013063e 0x1d7425f85310d3a 0x1d2c3a787570eaa 0x214c2ab85b10ea2) (w 0x56c28f8151009e 0x13e2a8802b02be 0x341a884b710ed 0x1a601283eb1492))))) (q (q (q (q (w 0xfa42c784250de1 0xec40182131262 0xbbc17885470996 0x9401882af059a) (w 0x1d7401786fb0796 0x1354127806910a6 0x13c2ad81510dfe 0x15440c4815f02b6)) (q (w 0xae2ae802b0aae 0xc60878025105d 0x292442f402b8056 0x4d413580ac8077) (w 0x107c05080dd080a 0x8444a2872c809f 0x1d841ec804e80d3 0x1a2027c0c5157e))) (q (q (w 0xc4062814b004a 0x199a034c025001a 0x21dc09b81990bca 0x1bc01580251492) (w 0x74c15482ad0e66 0xca039c03100d2 0x1d5c35785310d86 0x8543aa875d0e9e)) (q (w 0x10945f687508067 0x1d3c49885d70b1e 0x84c0d787ef0eba 0x147c0c381ad0066) (w 0xb542ae855b0aa2 0xac0cc814f02a6 0xab40398a6900de 0x155c0e982a9055e)))) (q (q (q (w 0x96012803100d2 0x61c0d685330fdd 0x29a4399855b1182 0x9416b883900de) (w 0xc403481d30552 0xaf42318298804b 0x19aa015c0f5090a 0xf3c32540318372)) (q (w 0x1a619185688067 0x982037c39b1201 0x15d41128af5037e 0xabc3a480738b1e) (w 0x14c44468c131336 0x15343ab85530eaa 0x1a74370875d0a86 0x1a7c36b86a110a2))) (q (q (w 0x109423b8711097a 0x2bf203bc4410ea2 0x15ec2ad8b710406 0xcfc0098a79063e) (w 0x20ec3aa863910ea 0x150c25e869d0dc2 0x1d2c1cd84250b62 0x15642a980138eae)) (q (w 0x12643a785430a9a 0x2764220875100ee 0x150a03bc04d08ee 0x15342a1409f8ab6) (w 0x29e2a282c28143 0x17ba056c2d112c6 0x27a443f8253014e 0x150a053c9d90bbe)))))) (q (q (q (q (q (w 0x3863a580dd8ab2 0x15042f187570a16 0xc440c9878e826b 0x4d42f485c90a86) (w 0x1d2405382d7030e 0x177c129800d015a 0x1cf4212887f1812 0x27644f484410ea2)) (q (w 0x1d2456c81ea814f 0x1a9c33182af05a2 0x156400940ad897a 0x2b42f7853b0a82) (w 0x29c3a7847f0a86 0x27c39e8077084a 0x1c44220875113b2 0x14c4039899a8027))) (q (q (w 0x143c3a485530eaa 0x150a039c5430e7a 0xa1c51e407783d6 0x1dc28780730e92) (w 0x198c37088510dae 0x1a9c34e86a10d3e 0x1d7424583530a86 0x109422087510026)) (q (w 0x13404f873d0e22 0x1ce220804c8027 0x92a053c2f914d9 0x2b63708981110a) (w 0xabc0728bc10bdd 0x2b42be82950536 0x1734353869d0c0a 0x1cf42ac81db0e96)))) (q (q (q (w 0x1d1c21286c10ab6 0xd4a056c7550a86 0x2b43ae82bd15e2 0x1d440098747084a) (w 0x11144ec871100e6 0x2a1a056c755009a 0x1d5c056874f0c8e 0x4c3a387550a9a)) (q (w 0x150c38880730ea2 0x1ce2a985428027 0x5bc37440138026 0x4d60b88796815b) (w 0x1d320c1c2c71859 0x4e00981898b66 0x16ac3ad84410311 0x2d421588f68323))) (q (q (w 0x10e42a583c4816b 0xdc447182ff06b6 0x64e3c3832f1492 0x7620ccc3410ea9) (w 0x1c820cec531067e 0x92452641ad88a2 0x6e61e78a46835f 0x6f63a4856513bd)) (q (w 0x2b820e9c5590fdd 0x15940a987251646 0x1fbc0b486e90e92 0x1fac211816b015e) (w 0x21d41cc838e83ab 0x196c0598685002a 0x87442c8b23006a 0x1d5419f855b0e7a))))) (q (q (q (q (w 0x1d242b285530e96 0x5a43748c3b02d6 0x1fbc3f481d30dfa 0x29243a7875b0b5a) (w 0x563f5819103aa 0x540eac1530e49 0x159415782e8802b 0x6fc2f841d98e92)) (q (w 0x134401a851b0e92 0x17f42ad86a90e7a 0x21c07c80b30e8e 0x1f3411c87e701ca) (w 0xedc35881530e4a 0x1ba41c786850cfe 0x16b40c886fd02d2 0x543f783010eb6))) (q (q (w 0x80e0e9874b067e 0x320eac05503a9 0x1d3c083820d8822 0x2c240c887550406) (w 0x5418881d5082a 0x74c3a587eb0fde 0x1fbc2a981690dd2 0x1fac026802e802b)) (q (w 0x7561808582820f 0x2612101c1690dd1 0x173c113827109ea 0x2cf41ff87570ba6) (w 0x24741c9894b0a9a 0x186c41d87228423 0x13d4280826c8427 0xbb442c81a4844b)))) (q (q (q (w 0x1af411285d704e2 0x8443a582130cb6 0x1ba40b583930e92 0x1d340b4806d123a) (w 0x54c392804d0b66 0x176a036c5430322 0x278415b865d0dae 0x163c147875d0a62)) (q (w 0x1d3c4bb88ee834b 0x2cf45328493060e 0x196c220852d0c36 0x1c9411389e10a56) (w 0x5a4374806d02a6 0x247429542258eae 0x8943ae84a7075a 0x1d1c2ac816b0e92))) (q (q (w 0xabc3cb8268844b 0x129c3bd8165123a 0xe2c24989ca8453 0x39407d883b0e9e) (w 0xadc4f086890cb6 0x89c1cf81530e4a 0x8a41bd88a48457 0x1d74253836909e2)) (q (w 0x1b40a987250456 0x1d22114c1690dd2 0x5a461d822902d6 0x8943a581530e4a) (w 0x102c112c7470eae 0x8ae249802e8453 0x8ac566844b0ae5 0x1b4114822b8882))))))))) (q (q (q (q (q (q (q (q (w 0x896112854f044a 0x5a461d422983a6 0x54c39287e7045b 0x80a124c2290e8e) (w 0x292423880e5129a 0x124c0a987250e9a 0x8b4392420380da 0x50a116c22902a6)) (q (w 0x80c204822d068e 0x54c39282490e9e 0x6f2101c2290e96 0x80c30d865b02ca) (w 0x6f60b58747044a 0x27c2101c2250fd1 0x1d5432d80ff044e 0x3ec3f3858b0c36))) (q (q (w 0x5426681930e9e 0x30ec374874b0e8e 0x54c392822902d2 0x1b4253816b0e92) (w 0x1d3411281bd0eba 0x41a0dec1650406 0x196a112c1d30926 0xe4c42c82298426)) (q (w 0x15cc2ad84cd0e7a 0x15943a582250fd6 0x54c39281d3002a 0x1d240b486e900da) (w 0x102a112c16502d6 0x153c03682250456 0x8ae2ac852a844b 0x1104108852d1679)))) (q (q (q (w 0x5ac3a486e90456 0x5a403681d3044a 0x25dc31185b48423 0x4cc2ac852b060e) (w 0x84453284c7026e 0x5a437481530e4a 0x157439e816b0e92 0x1e5c1214133837a)) (q (w 0x2b4419d8a490716 0x8a43084211962e 0x25d4147801501fe 0x89c0b2806d037a) (w 0x1c9461d816b0e92 0x4cc3a5839f02a6 0x5a437482250eae 0x5411480fe845b))) (q (q (w 0x89c0b281530e4a 0x1d2c1cf816b0e92 0x1ba411287570266 0x83c176401582d2) (w 0x1104109865b0d7a 0x89c0a98725002a 0x1d2c1cf816b0e92 0x1ba411287570266)) (q (w 0x43ae401582d2 0x1b4108874f045a 0x30ec0b581bd0522 0x4cc3a5839f0e4a) (w 0x5a437482250eae 0x5940a980150e9a 0x131c2648028837b 0x8e40de861f14ca))))) (q (q (q (q (w 0x1d2c61d80150f2e 0x1d2411287570266 0x5a4374816b02ca 0x14aa00ac1530e4a) (w 0x1faa014c7ef0882 0xba099c8a51142 0x25c3b941698aaa 0x25e37187290b7a)) (q (w 0x292446e89d90fdd 0x1ba411a8080837b 0x83e1cd839d0eae 0x84610786a3097d) (w 0x57c0c188610e91 0x1aec13880d91586 0x1244388875d09b2 0xf41088751002a))) (q (q (w 0xc04196874b0086 0x1d942cf86d3001a 0x11dc19d832f037a 0x11c41f588dd05fe) (w 0x1c3c524877109ae 0x1ca455f87670b1e 0x2372021c4d5012e 0x136424789f30e3a)) (q (w 0x1ca452484411142 0x13cc3f6418394ea 0xf1c3ad84570ef2 0x842cf818314ea) (w 0x11c408d873b0186 0x865248423012e 0x843ae87d506a5 0x21dc38880e50e4a)))) (q (q (q (w 0x108c0578ad108e2 0x60c3a884251492 0x10a010c0970b3e 0x1d943c4800d1632) (w 0x29243b988dd13b2 0x6f604b8729157e 0x30ec040823102ed 0x14421188a30036)) (q (w 0x1c9409f8141015e 0x12f434e81170c36 0xe043b285af084a 0x46c25b873b06f2) (w 0x13640de80e5021a 0x12e404b870f1492 0x4fa0bbc59708ee 0x1a9c44e83b7015e))) (q (q (w 0x1d440bb84bd0932 0x1c943b284250306 0x292408d81170e76 0x10a0bbc477012e) (w 0x226c01184f30f46 0x165c0de87730ee2 0x1dac1e940439492 0x2afc0de8043001a)) (q (w 0x10e2cb80970e52 0x10e02180e502ed 0x1d441bb820f1201 0x60c3ec82ff0e96) (w 0xc3c00d842514ea 0x1cec37c87650616 0x8419d811b0602 0x25c021878708e2)))))) (q (q (q (q (q (w 0x26f200dca490e1e 0x1d743ab848b0736 0x12e422b84f10a9a 0x23b40f540218e4a) (w 0x258c0ec85ee8087 0x1ac432d80430eba 0x110409f861d0c36 0x2bc06180210ea2)) (q (w 0x1d5426a83110846 0x27cc1a5834f0e96 0x6c26782f905fa 0x11c407287870676) (w 0x1c9456887110eca 0x17ca010ca4910ee 0x12ec4f840438436 0xd542ab874b0e7a))) (q (q (w 0x6c057804309aa 0x21dc39284250f0e 0x8445087511492 0x1e543e640438eca) (w 0x1d2c47185570e7a 0x10c21188a30602 0xcec43b87250042 0x292423880e50f0e)) (q (w 0x24041cd89f08043 0x1d2c26a87810ea2 0x228c180830b0622 0xcec00d8a490846) (w 0x10e3b284250f0e 0xd543a585cd13e1 0x1d443b284250f0e 0x1a74004811d002a)))) (q (q (q (w 0x31c392813f0c36 0x39402180af0042 0x17da0bbca4908e2 0x13542ac874b0a9a) (w 0x186c3a8869d02ee 0x1c9408e813f002a 0x8402180af018e 0x6c0048765084a)) (q (w 0x86524847101ca 0xbfc1a584ef0629 0x1e8452683290806 0x3404a809b0846) (w 0x1e1c23880470042 0x6ba010c01b1492 0xaf44d682970b1e 0x1cf2021c75d0e8e))) (q (q (w 0x13f43ca8311117e 0x26f44fb874b0602 0x46c08b800d0e4a 0x182407280430d5a) (w 0x125c3608a110e22 0xe6c23b801b1492 0x1d442e686a70c0a 0x10943a58021103a)) (q (w 0x230425d873c8087 0x1cf204dc1170e4a 0x18c42ad874904f2 0xcec3b58995136e) (w 0x136c04d83eb0076 0x49425b87a309aa 0xe6c200801b0812 0x1a7441d86a70cc6))))) (q (q (q (q (w 0x1d2c40e87510b9a 0x11143ad8319084a 0x10c17c889d015e 0x1d5204dca490042) (w 0xfac19d88ed0f46 0x1c4424e810d0eba 0x1b8400d84cf0136 0x20743a885cd0d3a)) (q (w 0x111401084250e96 0x70c570409b8086 0x1e8c3aa84d50a36 0x1a74370801b099e) (w 0x1d2c40e87510b9a 0x840218445084a 0x26e3ab809b0e8e 0x2544de86410e49))) (q (q (w 0x26c19d860901ca 0x10c17c889d015e 0x11dc52487570736 0x1d2c010881d0ea2) (w 0x6c60f801b1382 0x29244a58c1c8087 0x1ba204dc0430036 0x1a040b780b7816e)) (q (w 0x23e43eb861f0ea2 0x1c443928ac30f2a 0x2c6408581150e8e 0x149c3048095001a) (w 0x13bc3ab873d09aa 0x26c3a589c11182 0x167c3d08301015e 0x8423b80430eca)))) (q (q (q (w 0x14aa00dca490036 0x10e00d80218aa6 0x16cc02689d90e99 0x26e1cd81ea812b) (w 0x7a40d482590591 0x14943ef8ad90712 0x214435386630736 0x1ad2085c5cd0d42)) (q (w 0x2834392879501ca 0x1b243a441159576 0x1d5c15782df0b9a 0x12ac1ba854d0bde) (w 0x47404d8114823b 0x10942a180dd0e96 0xbe40c887510026 0x4563ae873d012a))) (q (q (w 0xe7402b819b0981 0x1cf42a185590e96 0x201c3f189f0823b 0x1d2410e82eb0cc2) (w 0x14ec2f782af05be 0x1d7439e811d0956 0x1d441cd8076823b 0x1c920bbc0e10322)) (q (w 0x3743a5892d029e 0x5dc26086a7076e 0x4543a7811d0dd2 0x6443a884250e8e) (w 0x45604a80130e7a 0x1a843a488510d49 0xa441cd85cd0216 0x25d42e580e10eba))))))) (q (q (q (q (q (q (w 0xbe417e86cd0eae 0x4940c887510e7a 0x12ac08a82d9084a 0x13404a875d0026) (w 0x8844108748812b 0x1d5442888930d16 0xe6c2e680730d42 0x109403b80dd0e96)) (q (w 0x1cf40c887510026 0x1d2a009c09f012a 0xe6c54340778136 0x157461d40958eae) (w 0x1ae444c87828137 0x198c36a871e813f 0x205436b802a81c3 0x42e23b8ac48057))) (q (q (w 0xe4208ac47d0941 0x14da08ec0650762 0x1d7a092c8ef01f6 0x12fa04fc09f0d72) (w 0x1d5a0bbc6f316e6 0x60e0a1861f12a6 0x66e11580dd1491 0x6a63a781250e8d)) (q (w 0x14c43a883a90305 0xda411080530eba 0x1fbc3ab87550e7a 0x5842ac86e90aba) (w 0x1c942aa8417015e 0x1c064822b0a9e 0x180a0c1c0dd0132 0x214c30d87510d3a)))) (q (q (q (w 0x1d5c02983690286 0x157439e86e90fde 0xf6c45e8a90835f 0x6f402382ac837b) (w 0x2c3c016808102da 0xd34024803d05fe 0xb61d88065023a 0x60c0168559035d)) (q (w 0x15540cd8417015e 0x37416e854f0e4a 0x1c064822b0836 0x2d5c374402d8132) (w 0x1cf415782cf0e92 0xe442ae80490552 0x1e4c0e9403d8212 0xde417f84ad0662))) (q (q (w 0x1d4201ec2dd007a 0x19637487570c06 0x1440a1861b0d3a 0x11dc2a78161007a) (w 0x1fbc14788b6807b 0xf425884c30ab2 0x66c20b80af005a 0x106c06e854f0e4a)) (q (w 0x26400380c90456 0xf64b7874e805b 0xf3c3a38c410e9d 0x1d3a0c1c4770213) (w 0x1d0c2b141af8336 0xda43f741bd8f56 0x6f423e85590eba 0x4720dec55d0e7a))))) (q (q (q (q (w 0x1d1c09281bd0676 0xb742a783cf035e 0x37401681830212 0x106c2aa819b0e4a) (w 0xb6057822b082e 0x42623b83690eb9 0x10bc0d1847b0d55 0x1f8c1d486030866)) (q (w 0x1a742a787570ea2 0x187c30d8851087a 0x1d3c37480530286 0x157439e86fd0fda) (w 0x264057800d0186 0xb42ac87250336 0x4c45c441258456 0x6a41ed82ad054a))) (q (q (w 0xbe41e787ef116e 0x15740f8833b06c6 0x6400e854f00d6 0x15540cd8417015e) (w 0xec401685590e4a 0x8ac06e82dd024a 0x660168099001a 0xf5c09184670721)) (q (w 0xe443328362803b 0x1ae06e82dc805b 0x1f4c00e802d0246 0x8ac20d84170132) (w 0xb0a016c5550032 0xf40c0807f05c6 0x18bc1ed87250a1a 0x66c1408587035a)))) (q (q (q (w 0x11dc1fe88290bae 0x15542a7816501b2 0xf3c0578559099a 0xb400380c902e2) (w 0x8ac20b80190132 0x364349403d83a6 0xf409183d705ba 0x32400c822b03a6)) (q (w 0x157404c802d000e 0x156445b87ee8033 0xfec1ff83b90766 0x22d4299402d8246) (w 0x12d40e9864d01be 0x7426a828106e6 0x5242ac83fd0722 0x106c266815f02a6))) (q (q (w 0x6404c80c1082e 0x762aa822b005a 0x31c4d2402d8ea2 0x12cc598403d8032) (w 0x13c43ae41259126 0x15a444984770a5e 0x1a8440a885108ba 0x4c62a187ef0d3a)) (q (w 0x4c425f8b310211 0x1fbc37486e70752 0xaa404f41098a86 0x1d742988607055e) (w 0x53c26183690c76 0x4242a1874f0fde 0x150c16e82ff0aba 0x15643aa874f0eae)))))) (q (q (q (q (q (w 0xd64023834d0092 0xf3c20b803d06ae 0xb419d801d0032 0x28a2016c22b0a9e) (w 0xf600c80c70132 0x159c28a84dd034d 0xabc42888810552 0x14c422e86070d2a)) (q (w 0xda4110875d10a6 0x1d3c3ab86e90e7a 0x56c3aa855d0fde 0x544261855902a2) (w 0x11c1a6804905fe 0xf3c2c1854f001a 0x31c19d801d0132 0xb401e841b082e))) (q (q (w 0x8ac035822b0032 0xb41ac8866805b 0x14aa016c0190456 0x156418b403d8ade) (w 0x2640cd83e705f6 0xeba011c0230836 0x1cac3cf828d03f6 0x1fec147862f01be)) (q (w 0x4943ae862f0c9a 0x47437482210ea2 0x14ac3ab80c105ba 0x13543aa874f0fde) (w 0x153c1c885550726 0x255400e809900e2 0x8c2ae873d0336 0x762ac8019005a)))) (q (q (q (w 0x744d280c70455 0x49200cc0dd0032 0x1ba43ae801d8752 0x1d443ab87550e9e) (w 0x1d1c59c875c8047 0xb639287510e9e 0x18aa023c281005d 0x64186406b8a12)) (q (w 0x26622080719296 0x276204fc49512f9 0x426147836913ae 0x238a08ec02f1239) (w 0x3e40a04125896e 0x2c4579405b80b6 0x4c6117891c81f3 0x2cca084c02f0211))) (q (q (w 0x21c00b831f0072 0x2ef425d84fd0d6a 0xba200bc39b00c2 0x50201cc13f0f8e) (w 0x164409f41498c42 0x11542e2812082a7 0x60e53a879082cb 0x11f42f088050bb1)) (q (w 0x50c5b1813e8337 0x10d4513873c8347 0x103426041a789ee 0x10ac26041a98d0a) (w 0x1eac34784bc835b 0x6f605e841e835f 0x11b203fc13b00fd 0xee41e04047808e))))) (q (q (q (q (w 0x1d7452d875683b3 0x11d20f4c7490eaa 0x7ee1ab8559007a 0x14aa107cb290dd1) (w 0x135404bc543012e 0x7ec08d85550423 0x292423841fb8ab2 0x87402b82068437)) (q (w 0x137c1ae8208844b 0x89e3b6856b09c2 0x17820dcc58f0371 0x37c21f42298506) (w 0xe6c237422d8f26 0x11f440787e68463 0x9641928592846b 0x1a7417582ed0b9a))) (q (q (w 0x17c05d42438cb6 0x2ee02d87e711de 0x92621083e30845 0xfd2125c8d705fd) (w 0x11241b44261908a 0x9a600c841c84cf 0x7da135c88f060e 0x14ec27840bd817a)) (q (w 0x9e606188a283ef 0x276415d82fb0f11 0x7360e6873c8503 0x8fe1b4823f0f25) (w 0x1b2a14ac2b305d5 0x54388429787a2 0xa8e36b8c128543 0x1c443aa86270ead)))) (q (q (q (w 0x1dba152c74b0e8e 0xaa622989db0a76 0x186c1db869d0351 0xe7411c80550353) (w 0x104c27640558dd2 0x30ec02a8239881e 0x18cc0c740558e96 0x1c43a64005800a)) (q (w 0xe6c121856a8567 0xe431e866e8487 0x11ec2e184310b8e 0x26f4481861b08f2) (w 0xef215dc0fb11de 0x192c2e689070116 0x187430d883f0d3a 0xac4340825e8587))) (q (q (w 0x22404182230e7e 0x261405d866f0602 0x170c21a84310842 0x2bc21285bf0b76) (w 0x95423d84790576 0xcc21140838736 0x1bc34e8301102a 0x11ec16180830b9a)) (q (w 0x154c3aa833f04aa 0xe6c3ad82bb015e 0x1d2c3f587e90e8e 0x1340f5874f0ea2) (w 0xe40b78a528067 0x21201cc2b501f6 0x1a34325893307de 0x196c0e385fd102a)))))))) (q (q (q (q (q (q (w 0x1bb405880b3084a 0x159437e84cd0cda 0xcfc1fc816f045e 0x1be00a871101f6) (w 0x1bc3ae85311229 0x5437487110072 0x1d1c19f80fb12c2 0x1d3c3a587e9020e)) (q (w 0x7ac01985530eaa 0x1d242ac804d0a9a 0xe5424484be8067 0x1be14183968073) (w 0x20e01c82730bfe 0xa54042c6bd0485 0x6c3f540898cb6 0x123c40e87888177))) (q (q (w 0x13405d4107891a 0x1e1a019c033038f 0x88e03881071816 0x22f2117c47f0a71) (w 0x11943a5424386ea 0x1fba12ac74f0eaa 0x1f1c56c40338066 0x248c1a4838e84bf)) (q (w 0x260c2f042958172 0x186c41f869d08c2 0x2252158c47d0c3a 0x169442342bb850a) (w 0x1d42161c6e90e96 0x6643a342c980ee 0x154c3a580610e9e 0x1d5c2ad873d043e)))) (q (q (q (w 0x99a0ccc54d0592 0x9140a14267805e 0x1a7441d86a7076e 0x7dc4ec8368848b) (w 0x60e0c183688593 0x2d4a166c1990a85 0x1d7415b847d0526 0xbc164874b0eae)) (q (w 0x152c3a787470a56 0xa4e0cc8033059a 0x1a6440a842501c1 0xcfc23e88fb03ce) (w 0x3ec3aa874b0eba 0x135401782e50e8e 0x11dc0c1875c81c3 0x3843a6812f16aa))) (q (q (w 0xb343a784d50e8e 0x1d440cc80330526 0x3ee22289e481c3 0x1e22097c5a9047d) (w 0x60e17c82fb088a 0x50a0ccc5910281 0x15fa0d4c2390352 0x79e524828f0b52)) (q (w 0x292414785a90ad9 0x175c1f6842c8473 0xade23580968527 0x222166c0e10a9a) (w 0x1cf410f80610b1a 0x1d5c2a987550ab6 0x136c01985b90e96 0x38415b82cd0e8e))))) (q (q (q (q (w 0xadc00d80e0856f 0x6a43ca8ae0859b 0x1d2c385874d059f 0xb36166854d0276) (w 0x2b8216ac01b0a55 0x1d1c3aa80038006 0xb762a9874f0e96 0x71e0e384db009a)) (q (w 0x25c424285770061 0x207c1ee82c28063 0xc43ae817301b6 0x107c21083cf0602) (w 0x1b4388874f0322 0xc63a385b30e9a 0x2474161870103a9 0x5cc06d881f07ba))) (q (q (w 0x20fc36b85790eba 0x2bc11b861d0ca2 0x16cc3a6859d0062 0x6443a787470e22) (w 0x322018c1c700da 0x756210841d07b2 0xc626d803105b9 0x8de52485810501)) (q (w 0x194407585531835 0x4ec3ca84a50c3a 0x12ba140c7470e22 0x1ba43ab81db0f2e) (w 0x5cc06d864908a2 0x80c140875d093e 0x156c39e82370e9a 0xc601881c70276)))) (q (q (q (w 0xe4c3a085131509 0x17742ed8477123a 0x1c5c15e857702a6 0x54e036871101d6) (w 0x1cf428e855303b5 0x10f406d855b0eae 0x5cc374894d0c3e 0x1d1c036871101d6)) (q (w 0xc041ee838c8407 0x107c210847704ae 0x54c2bb80af0bba 0x80c3ae8717057a) (w 0x1b5c34085b30e9a 0x30ec4a6861d0c3e 0x1c440b980eb0dd2 0x1b40c8874b0e8e))) (q (q (w 0xa018c1c70062 0x1d2c3a78a8509b6 0x9ec3ab40038e8e 0x4c3ae825708fa) (w 0x19a431c406d879e 0x24b2075c74f04aa 0x3ac2ab873d04c2 0xc0403680db0e16)) (q (w 0x1d3c20f8421079e 0x7f2036c0130e96 0x1b6a075c55702ce 0x1c44075873d00c2) (w 0x1a0403b89bd08fe 0x1b405788ef0c3e 0x1d1c02685b30e9a 0x1d443a7874b0b4a)))))) (q (q (q (q (q (w 0x272a001c0310006 0xc0418481d70d82 0x10841eb8aa480db 0x59c38840eb883e) (w 0x11dc4bf814082a7 0x91434284bf076e 0x156c39e879507ea 0xc041ef800d06a2)) (q (w 0x26ec0758421083e 0x64603b874b0276 0x4c00180af0312 0x3220e3c0310ea2) (w 0x19c40678305001e 0x107417b843707be 0xe2c180831d06d6 0x130434083f307ea))) (q (q (w 0x2d9c122861f097e 0x6442ad873d0f2a 0xc26d813b0812 0x1dc2dc80130e96) (w 0x71c0188751009a 0x1dc167400f8312 0x1d2c007801b0e9a 0x4ec01880030ea2)) (q (w 0xf8449f40038ab2 0xc60018542801f 0x20820c8c0030421 0x11f42988c330b2a) (w 0x1d4439e87550eba 0x1d5c0c885a50e9e 0x19341ec8250838f 0x1fbc29581fd878e)))) (q (q (q (w 0xc26a81c70356 0x59c04d41c78062 0xac43f382bd0e22 0x1d742d280030a56) (w 0x6443a781c70ea2 0x71c3a8847d06be 0x1d543ae81910e9e 0x9742f0409b8eae)) (q (w 0xe941d086d70d3a 0xb40b3c61d0c36 0x14c404d80af027e 0x1d5409d875d08fa) (w 0x16943a787570ea2 0x1fb43a985b10322 0x6ac0fe402d8006 0x16c43f7852b005a))) (q (q (w 0xb600184d50ea6 0xb243ae409b8aae 0x1c2c3ca802f046a 0x15543f7874f0276) (w 0x1d44018873d0086 0x14ac016809b0006 0x26e2a8802d8006 0x16920e3c54f0f29)) (q (w 0x7f600184d5012e 0x21bc04883430319 0x20fc21e829b11f6 0x187c0f282b90ca2) (w 0x253c31681990c3a 0x1d7423e81c70fce 0x1fbc04b80db0e9e 0x1cf40e1875303fa))))) (w 0x4ec26a87550136 0xb42a5802d0006 0x16c7470ea2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7084261361771176714298),(1,127006546542623),(2,3763315956463528132614),(7,1121513417552896114),(9,1777779),(10,1843357),(11,2292172283452076152651163330011167),(12,14161666199),(13,14698602610),(14,37783101309056312618123281),(15,118761685377159),(16,1925334),(17,76171182126842491329183792),(18,118210050777247),(19,139102583791803),(20,15436882137),(21,1032566825940000646801157218333),(22,123158255845407),(23,995415378846400626),(24,106115355271199),(25,136352328269855),(26,1950094375933698065),(27,4464621025927287545903),(28,1585335794821357645),(29,70730241089747271422132338),(30,15436832979),(31,75264118786712700137881800),(33,15772377202),(34,842266599142613106),(35,8154442781860782784658),(37,5050854815561970706679796620197935),(38,2031731),(39,7932942212246935855218),(42,7600707130046829690911),(45,1288079526508879883),(50,1585399025263312988),(52,7464223873909382567510261274902572),(53,9187564034427402395801),(54,55500400845644456337817044060641550367),(55,123323420671523352381849625),(56,127008090284239),(57,1925235),(58,932332544376094855),(59,127007418228817),(61,4169450606599229603919),(63,981886983817388059),(65,7139717694814575338281875643105305),(66,8356649896469834682729153180336172),(68,8356649896469834682729153180426288),(70,2312459644814704246859858249646127),(71,4612095886679368613917),(74,131956898275409),(76,1121523315909517519),(79,626472924366164547869290889416),(80,1974387),(81,85837127803408787347546131),(82,1925198),(83,1117015867454496920),(84,37783101309053562094321711),(86,15100747792),(90,29319661219454987001913369),(91,12323073621712030973966),(93,16644792434),(94,8486470661086244921458),(101,1058469622188712090),(104,37782879903088132489469969),(105,1585390221720780879),(106,69521167673662054769836182),(107,15101075486),(109,139104932995265),(110,1695859),(111,1139547609419292786),(112,67707889606682459985420319),(115,1841989291971141638),(116,37783101309056312685486140),(117,8523382169133892862102),(120,18136064221712409658892305),(124,1841989291702673418),(125,75264192600716640523985070),(126,7969961829223145652376),(127,1441288230401482800),(130,9335174030110500823154),(131,8523409193480704680050),(132,76473745654661374050680946),(133,1585388572453380175),(136,534855082268526168386226962446),(137,76473192036149335736828076),(138,309519165923789312969746685999),(142,75263934287746765650772082),(143,626463554305434153775871017116),(144,1139547610493157490),(145,123709286916303),(146,5111746643766533032005462230925468),(147,1040450275608043655),(148,1062186709440144928164131512334),(150,1695790),(151,9335174024612539981938),(152,9187491979584224264337),(153,15101272268),(154,1013427576855838743),(162,9335174029558597247157),(164,2398328957551734112270),(169,12953198620),(178,5132066194593862289307869608345714),(179,47688589947124381383027957351840440401),(180,1058467423098429554),(187,106394770294026689950908432),(189,37783101309056310873382959),(190,2031857),(191,222104838832168),(193,9187519000632232583282),(196,1753203),(200,1053962722281472031),(201,8117553798962124275826),(202,626472622282310626644432740504),(203,17531121683048928624328710),(205,4612208495364301086808),(206,309519165923762285324668370958),(207,1139540463197946044),(209,14943150779229098205206),(210,616568190476937387328619896880),(211,52592737774265596062670865),(212,3579060207453001211918),(213,9335133493863415980146),(214,1585320400987488281),(215,106394327572166722435547228),(220,124252666609747),(222,972895731106128019),(228,1058449279075737739),(229,76473745632143375913828466),(230,102815948431406),(232,121510196109427),(233,2031823),(234,65289927250941268380926066),(235,12322780866295170981919),(236,75264524637605817912795250),(237,128655343083563),(239,9187347846801613226030),(240,594278925787079244419613294639),(243,76473745654661923806494834),(244,76171182126824896995655760),(245,1892464),(246,134155586650226),(247,76169411027718040785748122),(248,579418808948415062281202778248),(250,32342160285471891861487630),(251,9335174026811630264434),(252,4169432591649756012561),(253,14698537099),(255,70729060313450380912541810),(258,11142342363015744405542),(262,8634067138824708964486),(263,1288108661419532314),(264,128658297282746),(265,124829560836968210466332689),(269,990912328974418034),(273,8523409192380924551282),(274,11142189240628413808657),(275,34155954793723862473629710),(276,123323420671523353187155993),(277,1753295),(278,626472924366146531821647741042),(279,29319808766378283138105373),(280,66196436765371994835509262),(281,15705333875),(283,9187519003931036016754),(284,76473745605122327905419378),(285,1139544861982859464),(286,7084382987553988771984),(287,9335174024612539990130),(289,76473561182727483963441355),(290,106695673542748772845740046),(291,34155733468823776118898735),(292,8043748798918967836787),(293,968390482211733654),(294,132503701987442),(295,1017931725836279922),(297,98968060182643),(298,12766200861180406939674),(301,1139531114798792861),(302,7707625170669437038695704552898632),(303,1292595219824869423),(307,76473745551076932749303922),(308,972895730905170071),(309,1013428677844263113),(310,13577884615423382650984),(311,134705409581170),(316,968389382498361479),(318,37783359374302366711218200),(319,106115288629401),(321,1837521980254421017),(322,119311441690777),(323,9298280536463375671411),(327,139104933027954),(329,616566985831226327944771764408),(330,3724368744993824620565539639617852106329964558),(331,1121520566727778418),(336,1843228),(337,126035128889809106790522909),(338,72544183180948034842239073),(340,76473745627640326176055410),(344,86748360332910008484978714),(345,127008090218582),(347,554659404363947973620892442655),(349,7933054828629254676630),(356,9335174026811630346354),(358,571996005596667457995060813855),(362,15436832882),(365,139104664330354),(368,9335174026808475754610),(370,76473745587108479151587442),(379,216059672625224),(400,4206258514807782735890),(403,8486475169637500330190),(410,134704738697353),(418,11585037196439035723823),(425,1585335794821431325),(429,8670960626972531286130),(432,130305953980587),(436,1139547609688113266),(438,1630361895557537869),(446,1139516821147631786),(475,3547423),(477,132506252378321),(479,1974318),(481,1855545175393804336),(483,1139547610090717298),(485,1080987069898670224),(492,118211661160562),(493,134704335839346),(494,75264487699076176057335889),(496,136905641074802),(498,569518312498392242719450267763),(501,986406529451376754),(508,9335133493865563725938),(515,34155733428288628411514894),(517,1974486),(520,1053963273782313099),(531,8634062628076712550547),(532,1117015867252736089),(534,8597218685024632193230),(547,2398328957552807952398),(549,9187564043226247241842),(559,29319845736436971480891418),(561,7708172341677700124820318760296474),(566,995415378779332754),(576,1824008982483238941),(577,1139531664957284466),(589,1884247),(591,9335174024612942643314),(594,1288061931101593614),(596,1771099123350428106766),(610,9335106460720444039306),(617,9298280537014675341427),(626,15975173128199684218894),(629,8670811975195317854323),(632,1139547610761887858),(638,4169401058206027399182),(639,1121523315305357481),(647,11806479219254303776797),(655,1080987069696835665),(656,990912328102273183),(658,111225344855148633803726895),(661,1884374),(662,75264487744117670493724786),(666,9150638968849547518027),(671,12322934001327489499150),(673,1884275),(676,9335151511563211866284),(688,9187564039927108395208),(690,136352327991353),(696,626472924403049029917168238768),(697,72846267147486191104483442),(703,75264635367604908268863694),(704,9187491979034468393074),(705,8043753311868605218931),(706,2398346971400487780369),(708,1139534964968824946),(709,557138303620693416452764680206),(716,1121520566459342962),(717,7637668203528969142410),(719,986407080079966322),(720,13577312604387052888081),(721,9335174029561348718773),(722,119859249930267),(727,9187464955233519591538),(731,1837534626316075094),(734,124255217016946),(742,1585329197751664719),(746,1121530463204868153),(755,927828394320977935),(762,1121502422705283248),(764,12987070839973862924367),(765,1823983689688825871),(768,34156139337725794375401519),(770,3547451),(772,8154429267762761384050),(773,3514641),(774,121510397894811),(775,2914878330610391531537),(777,981902930294153331),(778,8523364151432687272074),(779,3514653),(780,76473745654661923538010226),(781,3383583),(786,37783101309056311880015901),(788,3186983),(789,1121523864993988761),(791,1139547609419415666),(794,116010960453811),(795,3350823),(802,3547439),(803,34156102444244244965580829),(804,1139547610694869106),(806,1139547610090455154),(807,3383611),(808,3416379),(810,309519165923766777377276010522),(811,37783211944481458322112560),(812,76473708738656327737770163),(817,3547457),(823,224306009833544),(825,4169432588352093814832),(826,8634062628076712738963),(827,1139544860908855483),(828,9335174018562608398450),(829,9003029041347177382002),(830,9150566928848098377817),(833,1139513522008613021),(837,111225787599529898595065903),(843,3514715),(845,2914918868504595914774),(856,3416427),(857,1139547609687761010),(859,12766097227253968789533),(864,139103053766856),(865,4169450593402942357552),(871,1085473625149415596),(872,72544182955744959367077919),(875,3416445),(876,1139547610761625714),(878,100954161410884001644273711),(880,3383659),(882,1558361475721683018),(885,9335174018565024350322),(887,76473745582602679024566386),(890,31133418915283601272782865),(891,102816485367922),(892,986406525491798130),(893,869297544567668850),(895,9187514494833447780466),(896,1080981022584717456),(898,1121514518809747640),(900,1139531115805499549),(901,131955220553809),(905,15975443379912662442013),(906,66196436950019579625201678),(908,1139534415481356442),(912,1121515066619011186),(915,1139547610694828146),(916,1017933926738837618),(917,1121520564580032626),(924,226505905635416),(928,2951834876848101343246),(929,8264925050529462878257),(930,9298280537015010918515),(946,986407080079450226),(947,1099002568590942322),(948,1121511768487010418),(949,986406527370879090),(952,1049459124130234482),(953,986406526230118514),(955,9003065053099081228402),(957,1139547609687883890),(958,1032495794575179479632694444058),(959,846779546363838579),(962,3579082724901046837265),(963,990912328974811250),(966,1121525513992953970),(969,1139547610493419634),(970,113260301246479),(971,117658348617751),(972,1121515067424546930),(973,29319845686888028321480733),(974,842266599142604915),(975,9335174016363585175666),(976,986407080079573106),(977,2031851),(993,14832836817),(998,2914918868503522131982),(999,9150593986187708997784),(1000,3383599),(1003,34155733486838173420216342),(1007,1441214007528063023),(1013,2031830),(1015,2031846),(1016,11142315338119512449038),(1019,118211527385238),(1024,2398346971950243561486),(1027,3514721),(1029,37782510941179012280967216),(1034,3383643),(1039,139103322218696),(1040,12953296912),(1041,15101272217),(1042,1139531116342493384),(1043,136354475982937),(1044,1121530462063755417),(1048,1139516821147631770),(1050,102815008776326),(1051,3579082729848245289008),(1053,3383631),(1054,2892111),(1055,3416411),(1056,9335174030110500782264),(1062,2398328957551734079502),(1063,1771099121151404851214),(1064,3481969),(1065,1135030266030686301),(1070,34156139382775536758947882),(1073,986406530055766216),(1074,7932816108707785031814),(1075,118208171532426),(1076,8633918497494601515146),(1077,76473561110659443088392348),(1078,32340684347767820887670790),(1080,2398346971951317467150),(1086,12322906976431257542670),(1093,1080969473349263407),(1095,1013428127551529110),(1097,13577366650333239574576),(1099,1008925627905581208),(1101,118211594215559),(1104,123709622509772),(1106,136904298930380),(1112,123709890977992),(1116,1715930838837313578),(1118,9335151511563212128460),(1120,1859759),(1124,869297544030929050),(1130,136905573990569),(1131,118211594494102),(1132,79167991570447),(1134,120410617782426),(1136,1121520016703504534),(1137,8634067138824709456076),(1139,1441220604597829661),(1140,1842040971433844776),(1142,13356005721448725102666),(1143,1288079525166702614),(1149,12765709902292852490266),(1151,3579082731499056414746),(1157,37783211917454912755327005),(1160,4612122915974116999197),(1164,34156139337732942140547119),(1165,75264635363109005894017224),(1166,1121520017039089872),(1167,190771777732688),(1168,37783212016548400826384464),(1174,10551947481162623344671),(1178,1058466873409683661),(1179,75264118786712700272099528),(1184,986403780672577675),(1187,986391685037899935),(1193,1914091971287842864),(1200,4169319985712931749905),(1201,1139540462862344379),(1205,6604650535400697315462),(1206,136902151184556),(1209,1135026963334570077),(1210,1139544860908806301),(1214,76473745650166570851860680),(1216,1022604971449958754996294475818),(1218,4169432579004432842800),(1220,711653963477475462),(1226,827042477460455760500823244872),(1228,139103053611165),(1235,1040449725516685447),(1242,76473192009122789901680778),(1243,1139516821147566234),(1245,1040450275608019079),(1246,3579082725447916797974),(1248,1974499),(1249,118207768879242),(1250,1058452027854921882),(1255,968361341193699466),(1256,139100906021032),(1257,1040450275608092807),(1259,1139544862318362829),(1260,136903762043084),(1261,136903761952921),(1267,1139539913106481325),(1272,1925232),(1273,130306826453197),(1280,711652314142883979),(1283,74961665925842512922214550),(1284,1121530462131069129),(1286,986399382491603098),(1288,121510599155912),(1293,202866405605456),(1308,2914801762269296582678),(1316,120410953375858),(1317,851283140420542555),(1319,85770296107069),(1321,136349642924089),(1326,119853948723275),(1327,1747432393037717551),(1329,1824007878944710662),(1331,1819489987075645487),(1333,1139531114798727325),(1336,623965304708416006500263616559),(1337,981904030141407378),(1340,3579082731499056414794),(1346,1892458),(1347,1892430),(1348,1288079523287638030),(1350,2398346977998698528794),(1361,1925222),(1365,2398346971951317467174),(1366,1085473625619234989),(1371,124258908258418),(1375,102816350888050),(1377,7969961829221736317074),(1378,1585329197751697487),(1379,1139516821147680944),(1382,1085491220020134100),(1383,12765628834750780792858),(1386,9187460452737296728210),(1388,1441214007528095791),(1390,4612208486566060294173),(1392,1892398),(1393,1925166),(1395,12953313296),(1396,123154966913105),(1397,106113543315537),(1410,9335115474518849102011),(1413,1121502422705234089),(1419,990912328102273181),(1420,1058466323049701515),(1422,15200680128819680116784),(1439,12765583798204147130397),(1447,842271545871089778),(1451,2398346971400487747601),(1456,136904834941030),(1458,75264635291046463315312792),(1459,1288072927291629590),(1469,34155733486838174628380719),(1470,25390246441301327309316143),(1471,32342160285471891861512206),(1472,37782879876059934434238478),(1476,981871590655615111),(1477,96723363809133160428929071),(1482,1121530463137374361),(1484,9298212975316300472413),(1487,32342344752912628957028366),(1492,3579078221848289452046),(1493,9335151511563211907253),(1495,15680867498409660645424),(1511,932332544376094859),(1523,15237573604870793191453),(1526,4612208489316584456252),(1532,1139531116342124698),(1533,1035942827086372998),(1537,1139544861915750605),(1540,990912328303599755),(1545,114852565058373786924490781),(1559,968387730009702535),(1560,138542559223837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1c14282690575 0x1adc3ae409185fe 0x187437788e1107e 0x1cf449687ef0052) (w 0x4d401680030aae 0x543a787110e96 0x4ec05780310086 0x25e2aa8747005a)) (q (w 0x1df2021c0310085 0x187415e84850f1a 0x23bc3ae8711064e 0x542d2802f099a) (w 0x14ac014874f0dde 0x25c02180310fde 0x1d1c01680030aaa 0x10e0ec811c8063))) (q (q (w 0x64204bc0150059 0x1954096409b8062 0x1bbc388875d090a 0x1d1c3aa80290e9e) (w 0xb42a187ef0eae 0x25c03f80310006 0x1b443a5407f8136 0x5cc09ac74f023b)) (q (w 0x25c03f8031005a 0x36c618407f8136 0x1ba40ed87ef01e2 0x154439e87470e22) (w 0x25c03f80310006 0x842001c02d02e6 0x88400e402d8ab2 0x1fe1ef81bc8063)))) (q (q (q (w 0x15c04bc4e10411 0x84204dc1f90442 0x18d41e340f18a9a 0x13bc2cf413b8c9a) (w 0x6460e183be831b 0x77203cc20100f1 0x8042af41998402 0x71e10087428387)) (q (w 0x8f20eec2010481 0x230439e41e58402 0x80e10089b483fb 0x1dda104cb0b0e79) (w 0x80443442358402 0x7fe10081fe847b 0x7c2120c2010ce9 0x80408941f18402))) (q (q (w 0x96012873c8227 0x3ea0d3c201034d 0x6ac09d40fb8402 0x27c40d38aa28357) (w 0x1ba457181570dfa 0x1d44001872502b6 0x1d5c1108226834f 0x1d6c2a980db0ea6)) (q (w 0x1d2c1ce8057034e 0x1ba43a88ae30aaa 0x1d54001872502b6 0x154c04d8752834f) (w 0x1914571854b0eae 0x1d2c1ce84bf0d4e 0x69c3ae848b0aaa 0x1ba40a887110ea2))))) (q (q (q (q (w 0x1d54001872502b6 0x80602b8226834f 0xb60d385110059 0x1fbc2a180db0355) (w 0x15640d3851109aa 0x1c4457586248357 0xc8425f425182a2 0x201c0518b3f06a6)) (q (w 0xcf432986170d2e 0x150c0c8808f0532 0x122c15e81570dfa 0x1d5c0a8871101ea) (w 0x1d440d3875d04a2 0x23e3a380030e4a 0x28e212842b0565 0x1a7434f86050055))) (q (q (w 0x23c05183530d4e 0x6ac3ae802d0e9e 0x54438887510e8e 0xc39281570dfa) (w 0x1444108402b834e 0x4ac14c402d834e 0x201c094807d158a 0x18fc32186510c16)) (q (w 0x15c3ab82210fe2 0xb4570854d03b6 0x14443a381510e22 0xac3a5839d034e) (w 0xc392815b0dd2 0x247c567402d8ea2 0xb43a780f508fe 0x69c015874b073a)))) (q (q (q (w 0x5440ad87110dd2 0xc3a387250ea2 0x1e7a001c00301ae 0xba015c2e10e42) (w 0x7da016c2c90472 0xae01589db0956 0x159a03ec1031419 0xc3a4408f843e)) (q (w 0x27e17d809e8147 0x168a03fc44900fd 0x35e326813b04c6 0x14bc403810b09e1) (w 0x3d656c86010cc2 0x1b6423b852f1231 0x3d607a82af0ef6 0x15c1cf85130715))) (q (q (w 0x1c2081c2250b42 0x79c084410b8892 0x4a622088408213 0xce00180330e49) (w 0x27a095c0190459 0xea40f4409f85fa 0x4ee3ab80030dd2 0x81427084e310b9)) (q (w 0x97425e4191843e 0xe8440386d7034f 0x19cc36286bf074a 0x22c23041ab8ace) (w 0x17ec30d88150346 0x69a02ec05d14c6 0x22e34e86d50786 0x69e539846d06d1)))))) (q (q (q (q (q (w 0x246a0f3c2af10e1 0xf1c33d8019111e 0x81614783f909aa 0x1d540bd80d70eb9) (w 0x1d243a387510eae 0x150c0e9812d0006 0x153c2ac855509aa 0xa4135891a81af)) (q (w 0x1d5410f81a50a56 0xc3a487470eae 0x74c2a180d7025a 0x6220d2c54f0aaa) (w 0x74c06b81a50132 0x68400880048133 0x2aac04680ef01e6 0x76c3aa8a8d10e2))) (q (q (w 0x1c442a9821f056a 0x1d243a38757002a 0x69426d812d0006 0x692002c09901ae) (w 0x1d42002c0050a9a 0xc3a48725056e 0xb3416a4011800a 0x1d24392875101c2)) (q (w 0x4600880050006 0x1ea046c50301f5 0x53c1524017802e 0x44002875d0276) (w 0x266570854280f7 0xd1423b857d1301 0x191c15a879b0e9e 0x894374814f0e22)))) (q (q (q (w 0x193c03981db0eaa 0x1d1c2d880890fa2 0xdc10f874b0022 0x1d2400280990e16) (w 0x463a887570006 0xb92044cae10fdd 0x6c017802d09aa 0x1ec5708099800a)) (q (w 0x1ee008808915c6 0x1ee03d8ae10a55 0x1fbc40580f50eb9 0x1c2c00d821f0e9e) (w 0xc3a487470e96 0x14ac03d8011000a 0x1c2c01b875a8113 0x1ec051800501af))) (q (q (w 0x1d740bd8a8481df 0x143a3874b01ea 0x1ec05180890022 0x463a8875701de) (w 0x4c203dc45106d1 0x842044c52d005e 0xf740f440ef95c6 0x14ac01780990112)) (q (w 0x14008800315c6 0x2663f780ef0a86 0xb52077c7f70629 0x1ba2079c7530b62) (w 0x1fbc04d852b0112 0x196c3e885b101e6 0x1d4c38882b515b2 0x1d1c3ab80150e96))))) (q (q (q (q (w 0x1400880030e92 0xc9c48e40998132 0x26207dc4411492 0x97c252413195c2) (w 0x1c943ca8711056a 0xc3a48747002a 0x1d5c0088131000a 0x183a098c01102ba)) (q (w 0x1ba438881db056a 0x1d243a380150e96 0x2b8409dc0050006 0x26400881310aa6) (w 0x1d4415b82d48023 0x28c002800301c2 0xb5401785728133 0x143a985b10a56))) (q (q (w 0x161405640a38022 0x11040518098815b 0x1c9429580990066 0x2662a680108067) (w 0xca01cc03900dd 0xefc00840338132 0x266050801080df 0x3c2051c17d0021)) (q (w 0x42070c0110a96 0x53c53840f18a96 0x26401980110212 0x1d1c00187490146) (w 0x1d3c3a880050e96 0x44205806f01c2 0x8bc0ed83be8133 0x1d3c0788755067e)))) (q (q (q (w 0x1d4404c871101c2 0x1d1c00187490022 0x14aa001c0050e96 0x161dd844b03b2) (w 0x3c4037815d0275 0xf1a001c0330006 0xa440014011834e 0x2fe41b086588067)) (q (w 0xb64384825b093a 0x77a037c003021a 0x266001814505a2 0xa051c6f70005) (w 0xb4c00140e18596 0x4365a7800281e3 0xa08dc11b0005 0x45c00141198232))) (q (q (w 0x4c614f8002822f 0xa080c1010005 0xaac001410f821e 0x51615380028277) (w 0xa0bdc2d90005 0x734001417d855a 0x69616880028343 0xa0e6cabf0005)) (q (w 0x73c00141d3853a 0x76616b8002839f 0xa0edc8350005 0x271400141df9192) (w 0x8464f3800283d3 0xa112ca4b0005 0x258c0014045808a 0x8e64a08002845f))))))) (q (q (q (q (q (q (w 0xa128c72b0005 0x80c0014257936e 0x65e01981968407 0xa12dc9470005) (w 0x29ac001425d958e 0x98658c800284bf 0xa131c7690005 0x8d4001426986fa)) (q (w 0x9ae4e88002846b 0xa13dcaad0005 0x65400142819812 0x7be0f78002832b) (w 0xa11ec23d0005 0x2c5c00141ff83fe 0xa663bf80028523 0xa14dc6770005))) (q (q (w 0x1484001429d884e 0x9061208002853f 0xa126c24d0005 0xcc00042a589d6) (w 0xce0e480028003 0xa0e4c79d0005 0x93c00142a78d06 0xaae4ba8002849f)) (q (w 0xa156c6fb0005 0x2c1400142b39062 0x9e0138002856b 0xa08fc11f0005) (w 0x13c00141138226 0xe0128002809f 0x9619d84770521 0xa3c32681d30a91)))) (q (q (q (w 0x20941ba85ee856f 0x92e46b824b0d82 0x262121c24308e5 0x29e204cc2570342) (w 0x1d543a7833f044a 0x1acc37584250e96 0xf3c0d3802f0ef6 0x150c32683c7039a)) (q (w 0x1fbc0968ae309aa 0x78c0cb41a781e6 0x23ec28c805f01ee 0x2054370805b10fa) (w 0x1a9c34e83b71076 0xcfc23e84bf01d2 0x1d743a7839b0a62 0x2b8c3ab874b0eaa))) (q (q (w 0x3cc0d3812d0e4a 0x14aa02dc3bf0ea2 0x16e02d80038006 0x17e1df81a1056d) (w 0x7ba074c2430bd1 0x5408e40f3802a 0xb1c17540f78e9e 0x1d2400a87110eba)) (q (w 0x65e4b086e8823b 0x176a0d3c9f311c5 0x1d3c298833f1172 0x1d5c3a587550eba) (w 0x2adc0f6858f007a 0x61c10482af03a6 0x4b415681bf0342 0x6860fe8ae3077e))))) (q (q (q (q (w 0x74e5248705126d 0xa446a83db1585 0x5f40ef81870a56 0x2640b881a1008a) (w 0x1fbc2a183bf055a 0x11043d0409980b6 0x1d920d0c0af0f2e 0xf456141e38882)) (q (w 0x16f40b8852b0052 0x150c04c805b03fa 0x262407781d4807b 0xbc48e816b1712) (w 0x5c401e852b0052 0x1fbc04c8543025a 0x6ec286403d80b6 0x184c1f283268133))) (q (q (w 0x3bc1ff891a81df 0x3be2208613064e 0xbec3a2832b0b05 0x1104077803f123a) (w 0x74c06c80fc807f 0x110452487730e52 0x7f4096852b01b3 0x3be02d87ef0a86)) (q (w 0x14aa07dc0fb0a55 0x11a455b810d03c6 0x150c0fe812d01f6 0x3bc08d805b0fde) (w 0xda4022804681df 0xefc02f83c707f2 0x1160fe8ae3025a 0x3ca023ca091235)))) (q (q (q (w 0x2474193804707b6 0xefc01e852b005e 0x1140fe8251025a 0x16c3f7854301de) (w 0x22419f8196807b 0x14ac3a587550e9e 0xf439280e50eae 0x4b457180ef0052)) (q (w 0x16c3f78543077e 0x1164738710807b 0x32001c0030079 0x2b84001403d8236) (w 0x11e09a87248007 0x3202dc47d0e71 0x43a7405f8232 0x1543a840018eba))) (q (q (w 0x43a640558e4a 0x1ae145806a8003 0x61408982651755 0x38607085f481df) (w 0xc040368a5d03ad 0x25f2036c0030842 0x39412a800d0502 0x1b41e7809d03a2)) (q (w 0x1d5400989bb083e 0xc119808d0e96 0x67a036c6990d0a 0x21403487510a5e) (w 0x186c0e082af04b2 0x50c254884d1002 0x1394363806d015e 0x2342d584db043e)))))) (q (q (q (q (q (w 0x16cc3a680030466 0x1d543ab874b009a 0x1d3c5bf871080d3 0xbfc23b84991332) (w 0x73c0f984c5045e 0x3bc27f81870532 0x2340348749034a 0x1d2c2d9804d0e9a)) (q (w 0x1d5400982330006 0x1c942a180a10ab2 0x1a42ac879480d3 0x150c2a985430006) (w 0x1b6436820a80d3 0xcec23b82910e21 0x1a1429f8ac50916 0x11dc14040858d4e))) (q (q (w 0x3ac122800d097e 0x16cc3a683df1376 0x2141db8b67015e 0x1d2c009870b0462) (w 0x1b0a042c7570006 0x2c7204ec21f058e 0x5cc37482210426 0x24741c9809d0e92)) (q (w 0x1343a6808d1162 0x1d4400a87110b66 0xc3a58013010a 0x1d543ab85310466) (w 0x27612285f8810b 0x1c4400a87510e16 0x1d3c2d98b810e9a 0x1d740098757010a)))) (q (q (q (w 0x15342a987550e96 0x1c942a180030f2a 0x1a62a1855900d2 0xba2037c06f04bd) (w 0x218a042c275057e 0x3ae45884110502 0xba2078c0f10b45 0x85c10c808311d2)) (q (w 0x3ce32d869d0072 0x3e40c781c50415 0x1b207dc0b30c6e 0x86452f8629031e) (w 0x9cc16082e880db 0xe4353866300da 0x21c059821901f6 0x3cc30d814116ce))) (q (q (w 0xe607987d100c2 0x44441d842500b5 0x16e030833f03ae 0x1b604383030529) (w 0x1d3c10f847f0095 0x1d2c3a887490e22 0x12e3ab80030026 0xbfa043c3110491)) (q (w 0x27c360800d0502 0x23402580030482 0x1d342a980030466 0x2412982028097) (w 0x3c4001804b000e 0x31c124404b8aa6 0x45c08781db0622 0x25f41c185ee813f))))) (q (q (q (q (w 0x266412980930272 0x27c02582a702f6 0x8cc001874d011a 0x150c034855301e2) (w 0xc03c896a8097 0x3ee0df81e68127 0x2a2025c5b30095 0x4662458113858e)) (q (w 0x1c443ae87570eaa 0x53c2a987510e92 0x4b602580690006 0x72412981850331) (w 0x1e44324135847a 0x1a415281398006 0x4e609c806882f7 0x23400e807d0e9d))) (q (q (w 0x1d743ab86e90eaa 0x52c06081790ea2 0x222c0e480490082 0x1a409c800b0466) (w 0x154c09680030096 0x7400989d2803b 0x24c11e401380d2 0x4c0c4401d8006)) (q (w 0x27c2a140138a86 0x4c025c5b30e9a 0x4e2a1855900d2 0x13203ec2470e95) (w 0x6fc12d40138026 0x191456c8207055e 0x28400940938cc6 0x43c08b80868027)))) (q (q (q (w 0x1040e44087818e 0x1a40ad817a8083 0xaca04fc0130312 0x61a077c0ef04a6) (w 0xa1c070c1dd01c2 0x77c070410f839e 0x4e40268287021e 0x27c00180ef02b6)) (q (w 0x150c2a6801300d2 0x52c0ad8078813f 0xc04f800b018a 0x4e0c4801300d2) (w 0x2400380730269 0x76c003c0130006 0x21c2a1400980d2 0x6240048069000e))) (q (q (w 0x10409a400781ba 0x1a40ae817a8013 0x5740034013800e 0x4c0c4404180d2) (w 0xabc30740138aaa 0x5143a4874b0dd2 0x6fc00180f104a6 0x15c456640738392)) (q (w 0xbec309850703ca 0x110403985610252 0x1c034815d0006 0x73c0248719009a) (w 0x1c009800d0392 0x70c04680ea80e7 0x1c1198003026a 0x134c380891c80f3)))))))) (q (q (q (q (q (q (q (w 0x44a043c4410e8a 0x1d745b0808d890a 0x1d24388874f0eaa 0x1e401f84db010e) (w 0x4c05080070006 0x5402680730082 0x222c08e403f800e 0x334004814a80e7)) (q (w 0xc0098069007e 0x2c020801c8013 0x37400980690012 0x134220801e8013) (w 0x1c03480c70296 0x1a004c1890012 0x26004806902b2 0x24003815f00d1))) (q (q (w 0x40a003c0690096 0x263e8883b10a2 0x2e3a880f50ead 0x1c3a480030e96) (w 0x148c306813a8027 0xa342f580a304c6 0x18bc06f836904d6 0x4a00ec727051e)) (q (w 0x300c45240138a96 0x1924016801d0026 0x6a009c007051e 0x4c3d1401f800e) (w 0x13345fd81d48027 0x87c3ca884c807f 0x1d4c38582268083 0x1d5c10f80610ea2)))) (q (q (q (w 0x1d24392874b0006 0x1362a5804b8aa6 0x1163ae80150089 0x106001804113e1) (w 0xf3c3888be70cb5 0x238400a80450e9e 0x14ac02080af0342 0x4c00387ef0eba)) (q (w 0x1c942a9804d0e92 0x1c441e7890a8083 0x1d3c00a858f085a 0xa40e985d30bae) (w 0x9c4009875d0a56 0x1d240208a53000e 0x4e392804d0aa6 0xc00381090015))) (q (q (w 0x5945b286788017 0x35c3a84029851e 0x1063ab80030016 0x1d2a022c007025d) (w 0x6a2020c54d0082 0x1e543a5875100ee 0x1d2400180410e9a 0x1c2c0ce874e8083)) (q (w 0x1d543ae87510036 0x1840038757043e 0x2802026c54d0006 0x1a63b9803b053a) (w 0x1d24009804d0e95 0x704041404d8082 0x2134254869d04ee 0x1d440a180390c36))))) (q (q (q (q (w 0x1d543ca874b0dfa 0x10402687970eba 0x1d24001801309b6 0x1fbc005874a8073) (w 0x28e2005c0390e92 0x1a6c30d84e701e6 0xf3c53c404196ce 0x44418084250846)) (q (w 0xcfc02080af00b6 0x6c3a9874f08fa 0x1d543ae87510dfa 0x1d2c003800300c2) (w 0xe43a480130016 0x2e39280390a56 0x1d6c07f808514cd 0xc6c220865b0902))) (q (q (w 0x1f342c581f50c36 0xcfc0768a890e82 0x6c00a874f0e22 0xc00380610eaa) (w 0x2c00987490e96 0x1d5c1578ad88027 0x4cc251854d0ef6 0xe60038003093e)) (q (w 0xe43ae850f03d5 0x50c388861b0cb6 0x1d243f58795002a 0x4c3a687970936) (w 0x2e392800b0006 0x4144eb88a506d1 0x273a009c007051e 0x2924027877304c2)))) (q (q (q (w 0x17e43a74039822e 0x198440387510eba 0x219c01982af15b2 0x5f402880fa8067) (w 0x1e34001814b028a 0x1d243ab821f01aa 0x1c00585530006 0x1a9c38987108083)) (q (w 0x214c3a8875d158a 0xc01980410202 0x154c01687570e92 0x1d2c003800b0072) (w 0x7fa010c7a30042 0x2040a3806300ce 0xf7409081b70362 0xe0c1bd86c30a0a))) (q (q (w 0x1acc45e82af030e 0x72c017852f0bda 0x87c14780f1008a 0xce00180070eae) (w 0x28441f085d516f5 0x1dc446e82ff08ee 0x29241f581830436 0x1060038003022e)) (q (w 0x201c0a7810302ed 0x25cc3e8883b10a2 0x196c32f86611732 0x1361cd87df16f6) (w 0x16dc29888e90c01 0xc13b87550eba 0x13e00387570812 0x1c3438381150e05)))))) (q (q (q (q (q (w 0xc020804d009e 0xcc26d87570b72 0x2c3a480210ea2 0x4dc12d40338e96) (w 0xec46e8049024a 0x45c52483eb0436 0xc01981c28077 0x34c0d740338042)) (q (w 0x11dc330874b100e 0x225c15788bd05d2 0xa340c080df0a92 0xa3c078802904e2) (w 0x8401980070e92 0x6b45d786a08053 0x1d2c37e839b043e 0x1d3401487570ea2))) (q (q (w 0x8400187490066 0x19f401b85348053 0x19c44ca833b053e 0xdbc1f9832505ee) (w 0x14942e6898508ee 0x87c204839b16f6 0x1984403865b1076 0x1d2c3ef865f10a2)) (q (w 0x1d2400584db0ea2 0xa42b280210006 0x8400181c30eae 0x1d5c03e87508043) (w 0xa42b280210852 0x15fa010c7490006 0x10942c788150dca 0x239c4888add0cb6)))) (q (q (q (w 0x2df432b402988fa 0x174c149858f06ce 0xce212842f0866 0xcc53c81b917d9) (w 0xb1c014827104e6 0x1e14374814f0e22 0x1d743a7833f08fa 0x270400187550dfa)) (q (w 0x4242a686ff0076 0x1d443a580070a96 0x842a687490a56 0x153401040298016) (w 0x1d2a010c0290fde 0x1cc32d883b0dba 0xe4452874d003a 0xc08b815d0196))) (q (q (w 0x1c2a580210aa6 0xf74100401d8016 0xc044802f0dd2 0x1d4c3ab874b000e) (w 0x743ab821f0a56 0x1d2400185530a96 0x3a200ec7a30042 0xa6003828f0922)) (q (w 0xa4363868b0eb9 0x45c3ab8093073e 0x1ba402b821d0eaa 0x102c001874b02ba) (w 0x843a480070036 0x86a014c00b003a 0x1faa019c007020e 0xa6003801b0052))))) (q (q (q (q (w 0xabc374839f0d85 0x8ec3bd815d0a5e 0xa3c24f844f103e 0xc3ab821f000e) (w 0xec046875c8077 0x5438887570e9e 0x1d240e1874b0eaa 0x840148003003a)) (q (w 0x1c021403b8016 0xec2a6852b0083 0x1ba2014c0290042 0x1d2c32d865f0012) (w 0x1d5c0ae87df0eaa 0x843a4800b0006 0x260148565003a 0x242a680290fdd))) (q (q (w 0x22005c5550013 0xaac388401d8ab2 0x21aa010c47708fe 0x20dc157877b1332) (w 0x87c3a8874f0042 0x8b421284450e92 0xf1c3b38019040a 0x1d5c0018009051e)) (q (w 0x2c00e84d50b12 0x153c00e87ef000e 0x7429540298012 0x286c34540298052) (w 0xe443e187868077 0x276418786f90696 0x93c3948ac3021a 0x10e0fd80071492)))) (q (q (q (w 0x2400584d50a56 0xf0c1144049803a 0x139430d88e90d4e 0x13610f81431002) (w 0x23b4160845b0151 0x70426e84fb02fe 0x4fc0d18191011e 0x186c3e886e110a2)) (q (w 0x13e298865b0cbe 0x6ac02e84f90115 0x1d440bf847d009a 0x47413b8273058a) (w 0x1c02782ed05d6 0x1362988003043e 0xb041d5848708c5 0x1a1c3378053027a))) (q (q (w 0x3e41b6844710da 0x13e426e84e109f6 0x644449808f038a 0x205437086d710a2) (w 0x196c32e865f0fa2 0x2cc298821f05da 0x1374047404f8162 0x1f4435886bd0a2e)) (q (w 0x9cc43681910c7e 0x2cc058804f04ee 0x1d3c2988753009a 0xe1c3aa875d0dfa) (w 0x2c39280030012 0x16e401487490eae 0x242a78049003a 0x12600e87ee8053))))))) (q (q (q (q (q (q (w 0x7ec2cd40298052 0x2f3c2cd404d822e 0x1d4401088ff01ca 0x814116874f084a) (w 0xf3c00c804d0022 0xc14783c7046a 0x86003854f09aa 0x7ec0ff8c2f0a55)) (q (w 0x2c0038003022e 0x1360048029003a 0x11f40a78a4f0151 0x843ae87510046) (w 0x1343a7800b0eaa 0xa42a78757043e 0xc3a4801d0012 0x197423b82a2809b))) (q (q (w 0x48c08e891d0e22 0x166410f804d002a 0x14ac3ae87570eaa 0x13542a787490042) (w 0x1c00480030016 0x26024801d0052 0x9c2a9802d0fdd 0xba005c009000e)) (q (w 0x76003877b008a 0x7c4279826f04d1 0xccc06486f91136 0x115c3e78419066a) (w 0x2b0c0ba8a07014e 0x9040378a490236 0x65416d800300d2 0x153401381a5003a)))) (q (q (q (w 0x5a010c0070012 0x1bf43ad8751086a 0x8bc29787250e96 0x1d5c00e8021005e) (w 0x69400184db0a9a 0x240138409000e 0x36c3f7401d8016 0x24001801d0386)) (q (w 0x12440d3401d8016 0x8601382b51492 0x9c08f83db01f9 0x15340b980468053) (w 0x1c004802102d6 0xa42a088a0805b 0x8bc016829b0386 0x740b58021005e))) (q (q (w 0x1c00180270016 0x149c127400b8012 0xd6c56189890c12 0x1c52487a10eca) (w 0x1c441108820803b 0x1d3c3858ba9044e 0x1d2c3a9801b0ea2 0xc2a987250f2a)) (q (w 0x1c004854b0eae 0x1ba2010c5530a56 0x13d43a5875303f2 0x2e240f4896d0bae) (w 0xbc044816b007e 0xc2a98441003a 0x242a587570042 0x14ac2a987ef000e))))) (q (q (q (q (w 0x2743a7401d8aa6 0x1d3400b801b084a 0x1c001839b016a 0x8841cf8952802f) (w 0x5cc5b386e90c3e 0x1c445c0874f0342 0x14c400b8751002a 0x1bf43ae87550eae)) (q (w 0x153439287950e96 0xc00e800b09b6 0xbd2010c0070012 0x4c42e5827b0d9e) (w 0x292439487671586 0x104127824d00d2 0xc00380090386 0x54c374402989aa))) (q (q (w 0x1d3a016c0d11702 0x14aa016c02d05aa 0x1d5401687510052 0x2c3ca874b0eba) (w 0xc00380090042 0x1d3a010c725003a 0x543888b810176 0x1d5c29880170ea2)) (q (w 0x1d2c37e875d0eaa 0xc00e800b0f2a 0x1c2a684db0042 0x2e01087ef0e4a) (w 0x2b5411640178ab2 0x10c1e3837f0032 0x153c0d2877b0db2 0x9c2aa84d5049e)))) (q (q (q (w 0x2c3f780070012 0x1adc3a74019802e 0x93c02184411586 0x543888725000e) (w 0x860768152803b 0x11f409f81671379 0xe8419e845e8053 0x1a34217828307aa)) (q (w 0x23fc1f883d4805b 0x3e4346802d0336 0x2c4158814100b2 0x1ba40108029015e) (w 0x1c001803108fa 0x8624d852b0a62 0x3b40b983b7041d 0x5400e87110d32))) (q (q (w 0x10c3a780210ea2 0x1d743aa87570a56 0x155426a87250dfa 0x2400185b90a9e) (w 0x1fbc00c80170016 0x1d9c435400b802e 0x5e2cc81a5051e 0x1d2c19f878515cd)) (q (w 0xc2a985590eaa 0x1d4400d874f08fe 0x6600381510e22 0x1d4c001809b15cd) (w 0x1d2c56286a70c8a 0x11fc2a587570aaa 0x544388801b0e9e 0x76004800b000e)))))) (q (q (q (q (q (w 0x863a5833f0f09 0x1ba401887570a9e 0xc00b875d02b6 0x1d4400d874f08fe) (w 0x1fbc00381510e22 0x6400e875509aa 0x5e00487510016 0x1c2c2b4822115cd)) (q (w 0x1d5c3aa85590a62 0x1d74001854d0aa6 0x1a84428852b0ea2 0x1d74215848b097a) (w 0x1d4400b80270e9a 0x2c0a887110dfa 0x24005815f0012 0x9ac29e86d88013))) (q (q (w 0x1c39080df0f3e 0x1c154800b8012 0x9844e140178012 0x242248a490f42) (w 0xcdc04c4019800e 0x244e187a0803b 0xa60038a4904c2 0xedc41d806d0281)) (q (w 0x24d2016c6a70d3a 0x292401482850932 0x12a014c009000e 0x62c13e40318aaa) (w 0xc4278801109a 0xc201fc009019e 0x1b405240318a96 0xb1c01f86850b0a)))) (q (q (q (w 0x2364388821d006a 0x1d7400a87530dd2 0x16e428880030e92 0x240b784590aa6) (w 0x643a68031002e 0x3b416380ac807f 0x1d3c3ae80150e22 0x114401f800b0e92)) (q (w 0xc601880090006 0x1c00483d90379 0x1c9401887a2807f 0x24003802a8063) (w 0x2e5424c86788057 0x3c411f828f13b6 0x101a020c009000e 0x9603087d7004a))) (q (q (w 0x83411c8373096d 0x292403f8729021a 0x1c14b80090b5e 0x1c440128a868087) (w 0xea012c0030232 0x1d74012840f012a 0xc3aa87570082 0x1534003801b0e9a)) (q (w 0x141c3c940258e92 0x1c1e3861908a6 0x94295403b8012 0xc400387510036) (w 0x112409582668037 0x19341e381cd0022 0x1ba2012c009000e 0x243a580d102c2))))) (q (q (q (q (w 0x3d454340458e9e 0x1260018757000e 0x2464000810b0e95 0x1243ae847d0a62) (w 0x1d3c3a480090eae 0x153400180310eaa 0x1f4402e80968093 0x13e427d808b02fe)) (q (w 0x2a40d582c1058a 0x87c3ae847d0a62 0x16e40038757004a 0x12e3a980030e9e) (w 0x734008854f04cd 0x13600480070c9a 0x1d2c0228b9f0e21 0x153c3a780030f2a))) (q (q (w 0x1354025804d0eba 0x1d243a887550092 0x6e39280310036 0x1d6c3ab8095006d) (w 0x6c3a480378ea2 0x6c3f7854d0006 0x1c228849e8037 0x64c26640458012)) (q (w 0x2400384430446 0x1c03d40498922 0x46c06c404b8012 0x11402487ea809b) (w 0x1c413640498036 0x208c3f585c10a9a 0xd407686c70292 0x1c443ad874f043a)))) (q (q (q (w 0x1243a486e911b2 0x240b78003008a 0x92022c01b002a 0x1fbc009804b0922) (w 0x6c018804509aa 0xfdc33740138e4a 0x39c2ed83a70746 0x2e4298868b1826)) (q (w 0x1b7c5ab85850eae 0xd4163854d0d8e 0x1d5437487110eba 0x5bc3a68749002a) (w 0x4c0188003046e 0xd600d8009000e 0x11600d816f0011 0xbc48e800501ed))) (q (q (w 0x2401880070216 0x401a80450036 0xca000c013006a 0x110c093803f007a) (w 0x400d87eb0012 0x1d2c5c082a0800b 0x179c3aa874f0eba 0xc2218071008a)) (q (w 0x4c00d80310012 0x600087eb000a 0x1ca4048804d0219 0xa5c00485810b5e) (w 0x135400d852b000e 0x2a22002c0310002 0x474388865b0c36 0x1d3c029821d002a))))))))) (q (q (q (q (q (q (w 0x1143a480050dd2 0x1fbc00180130036 0x1d2000c7250002 0x276c3c94005817e) (w 0x4436c84e906fe 0x61c13386b303b2 0x3c45ca82350ab2 0x240018041051e)) (q (w 0x4643884013800e 0x7fa00ac7550eba 0x1d42002c1fb000a 0x5343a48003002a) (w 0x42a980130012 0xdc00140138eae 0x12009c7490026 0x240038003022e))) (q (q (w 0x4e2a68012800b 0x11dc157815503c1 0x276c22681f710d6 0xac00b800b084a) (w 0xa3c00080090006 0x14012400b800e 0xc00584d50386 0x2002c0130002)) (q (w 0x1fba005c00902aa 0x143f740158026 0x9c431540058026 0x1a9c27a86631716) (w 0x53400184bf0ce6 0x214c3a880090002 0x4004814d0072 0x14005888b000e)))) (q (q (q (w 0x147c29587490006 0x15543ab80130016 0x10c0114015802a 0x14ac26a8009029a) (w 0x5400280130002 0x1fbc001800b1116 0xec00840058026 0x152c0024011800e)) (q (w 0xa3c11a8010802b 0x4600380030212 0x1ba43aa80210e9d 0x11243d088530ea2) (w 0x2c00480c1029a 0x135400880070006 0x400280150026 0x4c3f780130a56))) (q (q (w 0x40ac80050a9e 0x1dac12b40018012 0x401380070236 0x9045248615000b) (w 0x1c2a980090006 0x11a005c001004e 0x15342a9800b02c6 0x2e000800902da)) (q (w 0x1af441d80b70e95 0x85419c85690602 0xbfc12e81b50366 0x14ec13f8187050a) (w 0x84424182db0a5e 0xa40b4829b045e 0x152c28f83cb0eae 0xc2f38027000e))))) (q (q (q (q (w 0x46004800102da 0x1ca412580c30219 0x6940048a49000a 0x401380070b12) (w 0x70c08487ee800b 0x9c001800b0022 0x240ab8001000e 0x943f7400b8002)) (q (w 0x156426a80050a9e 0x10a002c00b0aaa 0x1c0b18449031a 0x2e00280010012) (w 0x46004816d0001 0x2c3a6851f00a9 0x2e2a680110aa6 0x46c3a887150e95))) (q (q (w 0x2452489a7001a 0xc2f385530482 0x1c2a680110a3e 0x192005c00b0fd6) (w 0x1c4437a848b005a 0x1c943a586e90ea6 0x643ae874d0ea2 0x400481630a96)) (q (w 0x179c0058459000a 0x3628880030022 0x1d4c413830309f9 0x342f3874b0eae) (w 0x4400f874d0ea2 0x362a5800b0006 0x240b180430a55 0x3400584d5000a)))) (q (q (q (w 0x2e00587ef0002 0x1a742b584bf038d 0x50c30f861b10a2 0x13d400e80e3015e) (w 0x1d5c31587990156 0x147c0018449017a 0x24144800f02c6 0x1c9429580070002)) (q (w 0x4004816310a6 0xc2f3800b000a 0x152c2a980110fde 0x17e441e887c801b) (w 0x1d443ae874b0e9e 0x1d5400580050eae 0x147c00185e7001a 0x1ac295400b8022))) (q (q (w 0xa24128827b030e 0x2c2a684d50012 0x1fbc00680070002 0x240ab800b0a9a) (w 0x362ac800b8002 0x1c001805f03fd 0x1c524855504f2 0x2c11581fb0012)) (q (w 0x163c57489208007 0x20a43ae853109ea 0x4400287570c56 0x15543aa80090512) (w 0x156429580010016 0x1400188530016 0xc00687ee8007 0xe004800102c6)))))) (w 0x5c4001854f0015 0x90002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h59 h61 h80 h91 h95 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1129,(R u98 Z2154 98),Z3335⟩,⟨Z402,Z1433,Z2336,Z3684⟩,⟨Z647,Z1746,Z2678,Z3929⟩,⟨(R u82 Z906 82),(R u98 Z1949 98),Z2947,Z4077⟩⟩,⟨⟨(R u65 Z128 65),Z1192,(R (R Z2221 u111 111) u123 123),Z3465⟩,⟨Z455,Z1481,Z2368,Z3761⟩,⟨Z667,(R u34 Z1810 34),(R u119 Z2730 119),Z3957⟩,⟨(R u18 Z972 18),Z2025,Z3003,Z4129⟩⟩,⟨⟨(R u65 Z232 65),Z1231,Z2255,Z3540⟩,⟨Z545,Z1513,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3829⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1867,Z2793,Z4022⟩,⟨Z1027,Z2054,(R u59 Z3080 59),Z1027⟩⟩,⟨⟨Z320,(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨Z611,Z1546,(R u59 Z2603 59),Z3881⟩,⟨(R u80 Z814 80),(R Z1901 u97 97),Z2859,Z4053⟩,⟨(R u18 Z1077 18),Z2106,Z3220,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1154 u31 31) u55 55),Z2170,Z3395⟩,⟨(R u1 Z420 1),Z1439,Z2343,Z3697⟩,⟨Z652,Z1780,Z2691,Z3936⟩,⟨Z917,(R (R Z1979 u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z4105⟩⟩,⟨⟨Z141,Z1210,Z2229,Z3491⟩,⟨(R Z509 u66 66),(R (R Z1497 u95 95) u125 125),Z2374,Z3774⟩,⟨Z680,(R u98 Z1827 98),(R u119 Z2739 119),Z3966⟩,⟨(R u18 Z985 18),Z2031,(R Z3017 u114 114),Z4136⟩⟩,⟨⟨(R u65 Z239 65),Z1235,Z2259,Z3560⟩,⟨(R Z559 u91 91),Z1525,(R u80 Z2476 80),Z3848⟩,⟨(R u80 Z755 80),(R Z1877 u33 33),(R Z2802 u114 114),(R (R Z4035 u27 27) u91 91)⟩,⟨(R Z1044 u17 17),Z2060,Z3111,(R Z1044 u17 17)⟩⟩,⟨⟨Z332,(R u82 Z1329 82),Z2309,Z3633⟩,⟨Z620,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u119 Z2621 119),(R (R Z3901 u27 27) u91 91)⟩,⟨(R u80 Z818 80),(R u34 Z1906 34),(R (R Z2883 u55 55) u64 64),Z4060⟩,⟨(R u18 Z1094 18),(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u119 Z1171 119),(R u59 Z2186 59),Z3432⟩,⟨(R u1 Z426 1),Z1447,Z2358,Z3733⟩,⟨Z657,Z1792,Z2700,(R (R Z3944 u27 27) u91 91)⟩,⟨Z949,(R Z2006 u111 111),Z2966,Z4112⟩⟩,⟨⟨(R Z191 u66 66),Z1222,Z2240,Z3498⟩,⟨Z513,Z1501,Z2378,Z3803⟩,⟨(R u80 Z700 80),(R u98 Z1837 98),Z2755,Z3972⟩,⟨(R u82 Z1007 82),Z2041,(R u63 (R u59 Z3029 59) 63),Z4153⟩⟩,⟨⟨Z300,(R (R Z1282 u81 81) u91 91),Z2268,Z3591⟩,⟨Z568,Z1530,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3866⟩,⟨(R u80 Z806 80),Z1887,(R u127 (R u119 Z2841 119) 127),(R (R Z4041 u27 27) u91 91)⟩,⟨Z1058,Z2076,(R (R Z3119 u123 123) u128 128),Z1058⟩⟩,⟨⟨Z341,Z1394,(R (R Z2325 u111 111) u125 125),Z3644⟩,⟨Z625,(R u80 Z1646 80),(R u119 Z2633 119),Z3908⟩,⟨(R u80 Z822 80),(R u98 Z1932 98),(R Z2911 u128 128),Z4064⟩,⟨(R u82 Z1108 82),(R u34 Z2125 34),(R Z3228 u125 125),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1187,Z2205,Z3458⟩,⟨(R u65 Z447 65),(R (R Z1471 u31 31) u61 61),Z2363,Z3741⟩,⟨Z663,Z1799,(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨(R (R Z967 u81 81) u91 91),Z2018,Z2994,Z4120⟩⟩,⟨⟨(R u1 Z212 1),Z1226,Z2250,Z3521⟩,⟨Z530,Z1507,Z2435,Z3813⟩,⟨Z722,Z1850,(R Z2776 u50 50),Z3979⟩,⟨(R u82 Z1011 82),Z2045,Z3071,Z4160⟩⟩,⟨⟨Z314,(R u18 Z1299 18),Z2276,Z3613⟩,⟨(R u80 Z597 80),Z1536,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3875⟩,⟨(R u80 Z810 80),Z1894,(R u127 (R u119 Z2849 119) 127),(R (R Z4047 u27 27) u91 91)⟩,⟨(R Z1070 u81 81),Z2093,(R (R Z3198 u61 61) u64 64),(R Z1070 u81 81)⟩⟩,⟨⟨Z349,Z1412,Z2330,Z3665⟩,⟨Z633,(R u98 Z1735 98),Z2653,Z3915⟩,⟨(R u80 Z829 80),(R u98 Z1942 98),Z2922,Z4070⟩,⟨(R u82 Z1119 82),(R u34 Z2137 34),Z3324,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1132,(R u98 Z2157 98),Z3337⟩,⟨(R u1 Z408 1),Z1436,Z2338,Z3686⟩,⟨Z648,Z1763,Z2681,Z3930⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),Z2948,Z4078⟩⟩,⟨⟨(R u65 Z129 65),Z1197,(R (R Z2222 u111 111) u123 123),Z3467⟩,⟨Z460,Z1490,Z2369,Z3762⟩,⟨Z668,(R u34 Z1811 34),Z2733,Z3960⟩,⟨(R u18 Z974 18),Z2027,Z3004,Z4131⟩⟩,⟨⟨(R u65 Z233 65),Z1232,Z2256,Z3542⟩,⟨Z547,Z1514,(R (R Z2461 u16 16) u64 64),Z3830⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1872,Z2794,Z4025⟩,⟨Z1038,Z2055,(R u59 Z3081 59),Z1038⟩⟩,⟨⟨Z328,(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨Z615,Z1552,(R u59 Z2609 59),Z3896⟩,⟨(R u80 Z815 80),(R Z1903 u97 97),Z2875,Z4055⟩,⟨(R u18 Z1081 18),Z2109,Z3221,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1155 u31 31) u55 55),(R u59 Z2173 59),Z3397⟩,⟨(R u1 Z421 1),Z1440,Z2345,Z3703⟩,⟨Z653,Z1781,Z2693,Z3938⟩,⟨Z924,(R (R Z1982 u47 47) u55 55),(R (R Z2961 u123 123) u125 125),Z4108⟩⟩,⟨⟨Z173,Z1211,Z2230,Z3493⟩,⟨(R Z510 u66 66),(R Z1498 u125 125),Z2375,Z3799⟩,⟨Z691,(R u98 Z1828 98),(R u119 Z2742 119),Z3969⟩,⟨(R u18 Z986 18),Z2033,(R u63 (R u59 Z3019 59) 63),Z4137⟩⟩,⟨⟨Z244,(R (R Z1259 u17 17) u27 27),Z2261,Z3568⟩,⟨(R Z561 u91 91),Z1527,(R u80 Z2479 80),Z3849⟩,⟨(R (R Z776 u95 95) u111 111),Z1880,(R u127 (R u119 Z2834 119) 127),(R (R Z4038 u27 27) u91 91)⟩,⟨(R Z1048 u17 17),Z2061,Z3113,(R Z1048 u17 17)⟩⟩,⟨⟨Z333,(R u82 Z1331 82),Z2311,Z3635⟩,⟨Z621,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2623,Z3902⟩,⟨(R u80 Z819 80),(R u34 Z1910 34),(R (R Z2884 u55 55) u64 64),Z4061⟩,⟨(R u18 Z1095 18),(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128),(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1176 u95 95),(R u59 Z2190 59),Z3439⟩,⟨(R u65 Z440 65),Z1455,Z2359,Z3735⟩,⟨Z658,(R Z1793 u97 97),Z2710,Z3945⟩,⟨Z953,Z2011,Z2978,Z4113⟩⟩,⟨⟨(R Z193 u66 66),Z1223,Z2241,Z3500⟩,⟨Z517,Z1502,Z2379,Z3806⟩,⟨(R u80 Z701 80),(R u98 Z1839 98),Z2761,Z3975⟩,⟨(R u82 Z1008 82),Z2042,(R u63 (R u59 Z3030 59) 63),Z4154⟩⟩,⟨⟨Z308,(R (R Z1285 u81 81) u91 91),Z2269,Z3595⟩,⟨Z575,Z1533,Z2525,Z3868⟩,⟨(R u80 Z807 80),Z1888,(R u127 (R u119 Z2843 119) 127),(R (R Z4044 u27 27) u91 91)⟩,⟨Z1063,Z2083,(R (R Z3120 u123 123) u128 128),Z1063⟩⟩,⟨⟨Z343,Z1406,(R (R Z2326 u111 111) u125 125),Z3649⟩,⟨Z626,(R u80 Z1649 80),(R Z2644 u123 123),Z3909⟩,⟨(R u80 Z823 80),(R u98 Z1936 98),Z2912,Z4067⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),Z3317,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1189,Z2211,Z3460⟩,⟨(R u65 Z449 65),(R (R Z1473 u31 31) u61 61),Z2364,Z3756⟩,⟨Z664,(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z3952⟩,⟨(R (R Z969 u81 81) u91 91),Z2019,Z2995,Z4122⟩⟩,⟨⟨(R u65 Z221 65),Z1227,Z2252,Z3524⟩,⟨(R Z536 u27 27),Z1509,(R (R Z2456 u47 47) u64 64),Z3816⟩,⟨Z724,Z1852,Z2787,Z3980⟩,⟨(R u82 Z1012 82),Z2051,(R u59 Z3074 59),Z4161⟩⟩,⟨⟨Z315,(R u18 Z1303 18),Z2285,Z3614⟩,⟨(R u80 Z598 80),Z1539,Z2594,Z3877⟩,⟨(R u80 Z811 80),Z1898,(R u127 (R u119 Z2850 119) 127),(R (R Z4048 u27 27) u91 91)⟩,⟨(R Z1071 u81 81),Z2096,(R (R Z3199 u61 61) u64 64),(R Z1071 u81 81)⟩⟩,⟨⟨Z350,Z1413,Z2331,Z3670⟩,⟨Z634,(R u98 Z1736 98),Z2654,Z3917⟩,⟨(R u18 Z891 18),(R u98 Z1943 98),(R u59 Z2926 59),Z4073⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),Z3325,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),Z3339⟩,⟨(R u1 Z415 1),Z1437,Z2339,Z3688⟩,⟨Z650,(R Z1770 u33 33),Z2682,Z3931⟩,⟨(R u82 Z910 82),Z1955,Z2958,Z4103⟩⟩,⟨⟨(R u65 Z130 65),Z1200,Z2223,Z3488⟩,⟨Z471,(R (R Z1495 u95 95) u125 125),Z2370,Z3763⟩,⟨Z671,(R u34 Z1813 34),Z2736,(R (R Z3964 u27 27) u91 91)⟩,⟨(R u18 Z981 18),Z2028,(R Z3015 u114 114),Z4132⟩⟩,⟨⟨(R u65 Z237 65),Z1233,Z2257,Z3543⟩,⟨Z551,Z1515,Z2472,Z3831⟩,⟨(R u80 Z751 80),(R Z1874 u33 33),Z2799,Z4030⟩,⟨Z1039,Z2058,Z3085,Z1039⟩⟩,⟨⟨Z330,(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨Z618,Z1606,Z2610,Z3897⟩,⟨(R u80 Z816 80),(R Z1904 u97 97),(R (R Z2880 u55 55) u64 64),Z4056⟩,⟨(R u18 Z1087 18),(R Z2111 u97 97),Z3222,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u119 Z1159 119),(R u59 Z2178 59),Z3399⟩,⟨(R u1 Z423 1),(R Z1441 u91 91),Z2356,Z3706⟩,⟨Z654,Z1789,(R Z2696 u114 114),Z3939⟩,⟨Z936,(R (R Z1983 u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z4109⟩⟩,⟨⟨Z185,Z1213,Z2233,Z3495⟩,⟨(R Z511 u66 66),(R (R Z1499 u95 95) u125 125),Z2376,Z3800⟩,⟨(R Z694 u16 16),(R u98 Z1829 98),(R Z2751 u125 125),Z3970⟩,⟨(R u82 Z998 82),Z2039,(R u63 (R u59 Z3023 59) 63),Z4139⟩⟩,⟨⟨Z288,Z1268,Z2265,Z3582⟩,⟨(R Z562 u91 91),Z1528,(R (R Z2482 u111 111) u128 128),Z3854⟩,⟨(R u80 Z804 80),Z1882,(R u127 (R u119 Z2837 119) 127),(R (R Z4039 u27 27) u91 91)⟩,⟨Z1051,Z2062,Z3117,Z1051⟩⟩,⟨⟨Z334,(R u82 Z1332 82),Z2320,Z3639⟩,⟨Z622,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u119 Z2626 119),Z3903⟩,⟨(R u80 Z820 80),(R u34 Z1917 34),(R u119 Z2891 119),Z4062⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),(R (R Z3226 u125 125) u128 128),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,Z2198,Z3451⟩,⟨(R u65 Z443 65),(R (R Z1469 u31 31) u61 61),Z2361,Z3738⟩,⟨Z659,(R Z1795 u97 97),(R (R Z2721 u55 55) u61 61),Z3946⟩,⟨(R (R Z964 u81 81) u91 91),Z2013,(R Z2989 u50 50),Z4115⟩⟩,⟨⟨(R u1 Z205 1),Z1224,Z2242,Z3505⟩,⟨Z519,Z1503,Z2380,Z3808⟩,⟨(R u80 Z709 80),(R u98 Z1840 98),Z2762,Z3976⟩,⟨(R u82 Z1009 82),Z2043,(R u63 (R u59 Z3035 59) 63),Z4157⟩⟩,⟨⟨Z309,(R u18 Z1293 18),Z2271,Z3596⟩,⟨(R Z588 u16 16),Z1534,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3873⟩,⟨(R u80 Z808 80),Z1892,(R u127 (R u119 Z2846 119) 127),(R (R Z4045 u27 27) u91 91)⟩,⟨Z1064,(R Z2088 u33 33),(R Z3121 u123 123),Z1064⟩⟩,⟨⟨Z344,Z1407,(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨Z628,(R (R Z1654 u95 95) u128 128),Z2647,Z3913⟩,⟨(R u80 Z825 80),(R u98 Z1937 98),(R u59 Z2914 59),Z4068⟩,⟨(R u82 Z1113 82),(R u34 Z2131 34),Z3318,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1190,(R (R Z2217 u111 111) u123 123),Z3462⟩,⟨(R u65 Z450 65),Z1478,Z2365,Z3758⟩,⟨Z665,(R u34 Z1801 34),(R u119 Z2727 119),Z3955⟩,⟨Z970,Z2020,Z2997,Z4124⟩⟩,⟨⟨(R u65 Z227 65),Z1229,Z2253,Z3536⟩,⟨Z542,Z1510,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3826⟩,⟨Z735,Z1860,Z2788,(R (R Z4017 u27 27) u91 91)⟩,⟨Z1021,Z2052,(R u59 Z3075 59),Z4163⟩⟩,⟨⟨Z317,(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3615⟩,⟨(R u80 Z604 80),Z1541,(R u59 Z2596 59),Z3878⟩,⟨(R u80 Z812 80),(R Z1899 u97 97),(R u127 (R u119 Z2852 119) 127),(R (R Z4049 u27 27) u91 91)⟩,⟨(R Z1072 u81 81),Z2102,(R (R Z3200 u61 61) u64 64),(R Z1072 u81 81)⟩⟩,⟨⟨(R Z377 u16 16),(R Z1418 u27 27),Z2332,Z3680⟩,⟨Z637,(R u98 Z1739 98),Z2665,(R (R Z3923 u27 27) u91 91)⟩,⟨(R u18 Z894 18),(R u98 Z1944 98),(R u59 Z2927 59),Z4074⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),Z3327,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3341⟩,⟨(R u1 Z417 1),Z1438,Z2341,Z3696⟩,⟨Z651,Z1777,Z2690,Z3935⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1958,(R (R Z2959 u123 123) u125 125),Z4104⟩⟩,⟨⟨Z139,Z1202,Z2224,Z3489⟩,⟨(R Z507 u66 66),(R (R Z1496 u95 95) u125 125),Z2371,Z3764⟩,⟨Z679,(R u98 Z1826 98),(R u119 Z2738 119),Z3965⟩,⟨(R u18 Z983 18),Z2030,(R Z3016 u114 114),Z4135⟩⟩,⟨⟨(R u65 Z238 65),Z1234,Z2258,Z3553⟩,⟨Z556,Z1516,(R u80 Z2474 80),Z3832⟩,⟨(R u80 Z752 80),(R Z1875 u33 33),(R Z2801 u114 114),(R (R Z4034 u27 27) u91 91)⟩,⟨Z1043,Z2059,Z3091,Z1043⟩⟩,⟨⟨Z331,(R u82 Z1325 82),Z2307,Z3632⟩,⟨Z619,(R (R Z1628 u31 31) u64 64),(R u59 Z2614 59),Z3900⟩,⟨(R u80 Z817 80),Z1905,(R (R Z2881 u55 55) u64 64),Z4059⟩,⟨(R u18 Z1089 18),(R Z2112 u97 97),Z3223,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨Z88,(R u119 Z1168 119),(R u59 Z2180 59),Z3424⟩,⟨(R u1 Z424 1),(R Z1444 u91 91),Z2357,Z3726⟩,⟨Z656,Z1790,(R Z2697 u114 114),Z3940⟩,⟨(R (R Z941 u17 17) u27 27),(R (R Z1984 u47 47) u55 55),Z2965,Z4110⟩⟩,⟨⟨(R Z189 u66 66),Z1214,Z2236,Z3496⟩,⟨Z512,Z1500,Z2377,Z3801⟩,⟨(R Z695 u16 16),(R u98 Z1836 98),Z2753,Z3971⟩,⟨(R u82 Z1000 82),Z2040,(R u63 (R u59 Z3024 59) 63),Z4140⟩⟩,⟨⟨(R Z294 u66 66),Z1280,Z2266,Z3589⟩,⟨Z565,Z1529,Z2488,Z3857⟩,⟨(R u80 Z805 80),Z1886,(R u127 (R u119 Z2840 119) 127),(R (R Z4040 u27 27) u91 91)⟩,⟨Z1057,Z2064,(R (R Z3118 u123 123) u128 128),Z1057⟩⟩,⟨⟨Z340,Z1337,(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨Z624,(R u80 Z1644 80),(R u119 Z2632 119),Z3906⟩,⟨(R u80 Z821 80),(R u34 Z1922 34),(R u119 Z2892 119),Z4063⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1184,Z2200,Z3456⟩,⟨(R u65 Z446 65),(R (R Z1470 u31 31) u61 61),Z2362,Z3739⟩,⟨Z660,(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),Z3949⟩,⟨(R (R Z965 u81 81) u91 91),Z2016,Z2992,Z4119⟩⟩,⟨⟨(R u1 Z211 1),Z1225,Z2247,Z3506⟩,⟨Z525,Z1504,Z2381,Z3809⟩,⟨(R u80 Z713 80),(R u98 Z1841 98),Z2768,Z3977⟩,⟨(R u82 Z1010 82),Z2044,(R u59 (R Z3042 u27 27) 59),Z4158⟩⟩,⟨⟨Z310,(R u18 Z1297 18),Z2275,Z3602⟩,⟨(R Z590 u16 16),Z1535,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3874⟩,⟨(R u80 Z809 80),Z1893,(R u127 (R u119 Z2847 119) 127),(R (R Z4046 u27 27) u91 91)⟩,⟨Z1069,Z2091,(R (R Z3122 u123 123) u128 128),Z1069⟩⟩,⟨⟨Z346,Z1411,Z2329,Z3661⟩,⟨Z631,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2652,Z3914⟩,⟨(R u80 Z826 80),(R u98 Z1938 98),(R u59 Z2916 59),Z4069⟩,⟨(R u82 Z1115 82),(R u34 Z2134 34),Z3319,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1191,(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨(R u65 Z452 65),Z1479,Z2367,Z3759⟩,⟨Z666,(R u34 Z1802 34),(R u119 Z2729 119),Z3956⟩,⟨(R u18 Z971 18),Z2021,Z2998,Z4128⟩⟩,⟨⟨(R u65 Z231 65),Z1230,Z2254,Z3538⟩,⟨Z543,Z1512,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3827⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1866,Z2789,Z4019⟩,⟨Z1023,Z2053,(R u59 Z3079 59),Z4164⟩⟩,⟨⟨Z318,Z1311,(R Z2298 u47 47),Z3617⟩,⟨(R u80 Z609 80),Z1542,(R u59 Z2602 59),Z3879⟩,⟨(R u80 Z813 80),(R Z1900 u97 97),(R u119 Z2855 119),Z4050⟩,⟨Z1076,Z2103,(R (R Z3201 u61 61) u64 64),Z1076⟩⟩,⟨⟨(R Z378 u16 16),Z1432,Z2333,Z3682⟩,⟨Z638,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2671 u50 50),Z3928⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1948 98),Z2946,Z4075⟩,⟨Z1126,(R u98 Z2151 98),Z3328,Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
