import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2577892 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (lf 1368103) (lf 1646787) (lf 66527500755017)) (node (node (lf 43432789811215) (lf 123155906297886) (lf 43432789811215) (lf 43432789811215)) (lf 3288719399) (lf 15906611405) (lf 1666395090623021106)) (node (node (lf 117110136316053) (lf 138550679928886) (lf 117110136316053) (lf 117110136316053)) (lf 7852204085) (lf 6241820693) (lf 16980484317)) (node (node (lf 8043618171440365453450) (lf 138553095848026) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 32439015923739) (lf 68725718605853) (lf 3547567))) (node (node (node (lf 9597689991) (lf 85772107743256) (lf 9597689991) (lf 9597689991)) (lf 8486285992611741450374) (lf 13893165191) (lf 7315742763)) (node (node (lf 96217938911367) (lf 1335363) (lf 96217938911367) (lf 96217938911367)) (lf 62125695688721) (lf 114363102445710) (lf 68727597867093)) (node (node (lf 12282175639) (lf 13087801408) (lf 12282175639) (lf 12282175639)) (lf 1396146674501828646) (lf 14161600663) (lf 3211529)) (node (node (lf 10671546511) (lf 16643981413) (lf 10671546511) (lf 10671546511)) (lf 33539064438813) (lf 139103322218701) (lf 3391835))) (node (node (node (lf 1138699) (lf 131951596797976) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 14027399305) (lf 1135037413527748780)) (node (node (lf 114910844559497) (lf 16643981347) (lf 114910844559497) (lf 114910844559497)) (lf 132504104607917) (lf 132505178595529) (lf 9298276040562678857908)) (node (node (lf 14563877013) (lf 15033983072) (lf 14563877013) (lf 14563877013)) (lf 35737953558553) (lf 15101272265) (lf 3490079)) (node (node (lf 12953297041) (lf 138554706460786) (lf 12953297041) (lf 12953297041)) (lf 106115557073053) (lf 123709890961617) (lf 3309929))) (node (node (node (lf 13624369291) (lf 10469810204) (lf 13624369291) (lf 13624369291)) (lf 7315267629) (lf 927853687049044106) (lf 132507057856721)) (node (node (lf 14161207443) (lf 136351119769646) (lf 14161207443) (lf 14161207443)) (lf 92487031319405306755432466) (lf 63228026200147) (lf 2072795)) (node (node (lf 120407194837147) (lf 123159127523406) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 1558296054712647706) (lf 3408183)) (node (lf 1368227) (lf 1441187618913452080) (lf 2007269) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 102264245534736) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 1745097) (lf 136905372803303)) (node (node (lf 43433863667727) (lf 131951999451166) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510375) (lf 1695823) (lf 134706483716307)) (node (node (lf 954862087519248530) (lf 113262180548666) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170901) (lf 16443416787) (lf 1139544861982818492)) (node (node (lf 12684861595) (lf 131956428636256) (lf 12684861595) (lf 12684861595)) (lf 1414162721943142426) (lf 53332555702301) (lf 3260741))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (lf 3825541159) (lf 1646665) (lf 7181262891)) (node (node (lf 6420178585566483398790) (lf 14631067738) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446929) (lf 53331750412361) (lf 112434676557187076642734132)) (node (node (lf 100615985488007) (lf 15369502784) (lf 100615985488007) (lf 100615985488007)) (lf 101717107957927) (lf 14497136790) (lf 3277077)) (node (node (lf 10671595665) (lf 131956831289446) (lf 10671595665) (lf 10671595665)) (lf 68723839311901) (lf 139103053652125) (lf 3244381))) (node (node (node (lf 2885804043) (lf 86871887822876) (lf 2885804043) (lf 2885804043)) (lf 58827831894059) (lf 8560262142083443769480) (lf 925743)) (node (node (lf 1543675923) (lf 102266258800686) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 132505178595473) (lf 1693419988130136120)) (node (node (lf 7969822186296669536392) (lf 15436636262) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542169) (lf 14564270233) (lf 3227941)) (node (lf 15100747921) (lf 139100905906333) (lf 123709823844560) (lf 3309933))) (node (node (node (lf 42333143965709) (lf 133051376877596) (lf 42333143965709) (lf 42333143965709)) (lf 12684992683) (lf 7315497035) (lf 132506990739664)) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816485367955) (lf 14698586323) (lf 1794235)) (node (node (lf 120407060603019) (lf 13825294414) (lf 120407060603019) (lf 120407060603019)) (lf 136902151184553) (lf 14832853203) (lf 3359035)) (node (lf 434221) (lf 12953526449) (lf 6913024039) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 119856431841296) (lf 1597579) (lf 1597579)) (lf 100616656707719) (lf 1876181) (lf 136904835915945)) (node (node (lf 96216999387271) (lf 11677319203) (lf 96216999387271) (lf 96216999387271)) (lf 792729753094504590) (lf 12322785372643846045710) (lf 16309182643)) (node (node (lf 17044108140551) (lf 15369453626) (lf 17044108140551) (lf 17044108140551)) (lf 16443187381) (lf 14564368533) (lf 3227907)) (node (node (lf 1302559) (lf 15435874405) (lf 1302559) (lf 1302559)) (lf 12550758555) (lf 123709890978005) (lf 3162443))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 7047028745) (lf 68727060930637)) (node (node (lf 7600842271574581174406) (lf 15435874339) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 132503030849709) (lf 53331750395921) (lf 139104933028053)) (node (node (lf 6715326495144419672198) (lf 133053792796736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167352135846) (lf 53332287332377) (lf 3522841)) (node (node (lf 12953313433) (lf 16107044970) (lf 12953313433) (lf 12953313433)) (lf 106115557187757) (lf 9298167940976811278492) (lf 3440993))) (node (node (node (lf 5033517067) (lf 100066027552796) (lf 5033517067) (lf 5033517067)) (lf 96218878664843) (lf 58829979639883) (lf 843855)) (node (node (lf 5570224147) (lf 113261375242286) (lf 5570224147) (lf 5570224147)) (lf 8855301943827363070096) (lf 132506252353737) (lf 136905641107641)) (node (node (lf 50029725442067) (lf 16107724912) (lf 50029725442067) (lf 50029725442067)) (lf 106115288719541) (lf 136904298930377) (lf 3162407)) (node (lf 1008893188419813520) (lf 9298010295745849426076) (lf 1089996469384528034) (lf 3482023))) (node (node (node (lf 95118293049483) (lf 95668115193886) (lf 95118293049483) (lf 95118293049483)) (lf 11879686285) (lf 7315496973) (lf 132506722107568)) (node (node (lf 10182981059645553156114) (lf 123157516910646) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 6863008549520194945170) (lf 16309248211) (lf 1711436585663037532)) (node (node (lf 120407194820747) (lf 138552290541646) (lf 120407194820747) (lf 120407194820747)) (lf 9150449853405433594024) (lf 14698504347) (lf 3522875)) (node (lf 1482915) (lf 680003) (lf 128108608413863) (lf 3375485)))) (node (node (node (node (lf 1006706695) (lf 131951059927056) (lf 1006706695) (lf 1006706695)) (lf 127005338427527) (lf 127007486189767) (lf 9150634525732254580904)) (node (node (lf 113811198713999) (lf 12483584058) (lf 113811198713999) (lf 113811198713999)) (lf 96218677297294) (lf 113813078204559) (lf 68727597867123)) (node (node (lf 100615582834835) (lf 133053390143546) (lf 100615582834835) (lf 100615582834835)) (lf 9002857885867424759956) (lf 9003002018649834406036) (lf 3350935)) (node (node (lf 157232243326990) (lf 16107044965) (lf 157232243326990) (lf 157232243326990)) (lf 35738222026797) (lf 121510733455517) (lf 3162451))) (node (node (node (lf 40134926016521) (lf 10201374744) (lf 40134926016521) (lf 40134926016521)) (lf 15637815465) (lf 15638012103) (lf 139104396091565)) (node (node (lf 114908697059465) (lf 16107044899) (lf 114908697059465) (lf 114908697059465)) (lf 106114751783057) (lf 123709085573325) (lf 9298276040563618513108)) (node (node (lf 10330573028832560971784) (lf 13826023502) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 100617260679318) (lf 12691900403601361141784) (lf 3359007)) (node (node (lf 15101075615) (lf 133057014022256) (lf 15101075615) (lf 15101075615)) (lf 139100906021045) (lf 1585320401323098192) (lf 3162467))) (node (node (node (lf 10403045515) (lf 13087506460) (lf 10403045515) (lf 10403045515)) (lf 837764100167843978) (lf 120410416455883) (lf 1974385)) (node (node (lf 12013707411) (lf 126455514972206) (lf 12013707411) (lf 12013707411)) (lf 32439284424723) (lf 8265082710607389065360) (lf 136905573990584)) (node (node (lf 50029859659787) (lf 16644595832) (lf 50029859659787) (lf 50029859659787)) (lf 106115288719513) (lf 1794139) (lf 3162419)) (node (lf 319523) (lf 1441187618913452080) (lf 958565) (lf 3539315))) (node (node (node (lf 1171471) (lf 10603749406) (lf 1171471) (lf 1171471)) (lf 8707709976289488486540) (lf 13758980237) (lf 63228563054643)) (node (node (lf 117108525670547) (lf 12214681654) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 1744981) (lf 14020088509751603462204)) (node (node (lf 6862900449933387776138) (lf 14630600794) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 9150449853405299277976) (lf 53332555817037) (lf 3408193)) (node (lf 1482925) (lf 1728707) (lf 1044962122311188646) (lf 3506557))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871082516496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724216359) (lf 1679555) (lf 66527500754985)) (node (node (lf 43433863553039) (lf 15369224222) (lf 43433863553039) (lf 43433863553039)) (lf 3288719375) (lf 14832738445) (lf 16443662563)) (node (node (lf 117110136348821) (lf 105565599039546) (lf 117110136348821) (lf 117110136348821)) (lf 7852171285) (lf 7852433429) (lf 16980484285)) (node (node (lf 8043618172539877081226) (lf 15369764960) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1414163272303001642) (lf 68725987057749) (lf 3178821))) (node (node (node (lf 11208302727) (lf 86871619387416) (lf 11208302727) (lf 11208302727)) (lf 8486322021408760414342) (lf 127007486173319) (lf 59930565173323)) (node (node (lf 113810124955783) (lf 1597603) (lf 113810124955783) (lf 113810124955783)) (lf 35737416605713) (lf 113813011087502) (lf 68727597867061)) (node (node (lf 100615985488019) (lf 113262583201856) (lf 100615985488019) (lf 100615985488019)) (lf 1396146674501828630) (lf 14497235142) (lf 3244301)) (node (node (lf 87421577519247) (lf 16644874360) (lf 87421577519247) (lf 87421577519247)) (lf 68723570860061) (lf 123709890863261) (lf 3440987))) (node (node (node (lf 1006739467) (lf 133051108442136) (lf 1006739467) (lf 1006739467)) (lf 32438747504683) (lf 15638143177) (lf 925803)) (node (node (lf 14027202705) (lf 16644333688) (lf 14027202705) (lf 14027202705)) (lf 132503030833297) (lf 114912858284177) (lf 2039929)) (node (node (lf 119309428007061) (lf 1597541) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023607) (lf 16711950553) (lf 3522847)) (node (node (lf 15100780689) (lf 138555109113976) (lf 15100780689) (lf 15100780689)) (lf 139101174472877) (lf 15101305049) (lf 3359083))) (node (node (node (lf 13624500363) (lf 126454307012636) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 981896882577490058) (lf 132507057856689)) (node (node (lf 12013756563) (lf 138550143057966) (lf 12013756563) (lf 12013756563)) (lf 102816619602099) (lf 63228026183699) (lf 2072763)) (node (node (lf 102814874558611) (lf 13825253454) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 1558296054712582170) (lf 3424567)) (node (lf 1400995) (lf 106115557171377) (lf 1892455) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 105562780467216) (lf 1597575) (lf 1597575)) (lf 100617059377319) (lf 1876169) (lf 132506789404873)) (node (node (lf 81605370723237347941498886) (lf 133051511095326) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524510351) (lf 5436465227) (lf 134706483585203)) (node (node (lf 954862087519273109) (lf 119859250413626) (lf 954862087519273109) (lf 954862087519273109)) (lf 16443154611) (lf 14295916693) (lf 3162371)) (node (node (lf 12684861589) (lf 133055940280416) (lf 12684861589) (lf 12684861589)) (lf 12685107379) (lf 68725987057693) (lf 3293509))) (node (node (node (lf 13355835527) (lf 102264782405656) (lf 13355835527) (lf 13355835527)) (lf 7046766631) (lf 5973352521) (lf 13355929156955920744490)) (node (node (lf 7600770206283894702214) (lf 15033720928) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 91882494582086001678942224) (lf 62128917192783) (lf 139104933028083)) (node (node (lf 10671546503) (lf 126456722931776) (lf 10671546503) (lf 10671546503)) (lf 101717107957911) (lf 14094483606) (lf 3375385)) (node (node (lf 12953313437) (lf 133056342933606) (lf 12953313437) (lf 12953313437)) (lf 68723570745373) (lf 9298167940976811344076) (lf 3318163))) (node (node (node (lf 5033287691) (lf 10469269532) (lf 5033287691) (lf 5033287691)) (lf 58827831861259) (lf 1663051) (lf 876647)) (node (node (lf 1812111379) (lf 105564793733166) (lf 1812111379) (lf 1812111379)) (lf 132504104607889) (lf 132506252353741) (lf 1693419987324829752)) (node (node (lf 1269787) (lf 868419) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 16711884953) (lf 3260709)) (node (lf 15101075609) (lf 7084401006900703232156) (lf 1859683) (lf 3342701))) (node (node (node (lf 9887797121270329483274) (lf 136349911810076) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11611234445) (lf 6241787981) (lf 132506990739632)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 102816619585683) (lf 16309199059) (lf 138554707230906)) (node (node (lf 102815008776339) (lf 131955220676686) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184537) (lf 121510733439131) (lf 3391803)) (node (lf 10773348927599370633250) (lf 106115490054320) (lf 13208337187768711561254) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 123154966773776) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 1026937276964864194) (lf 136905372803273)) (node (node (lf 113809185431687) (lf 11678277678) (lf 113809185431687) (lf 113809185431687)) (lf 96768768688294) (lf 114912858300615) (lf 133605898215603)) (node (node (lf 30238650343447) (lf 126456320278586) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 16443482325) (lf 3260675)) (node (node (lf 17044242358287) (lf 15436914790) (lf 17044242358287) (lf 17044242358287)) (lf 846779546229620890) (lf 123709890977997) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 113259898847256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524455) (lf 99135754527527676485877768) (lf 68727060930605)) (node (node (lf 1187857) (lf 15436374118) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 53331750363153) (lf 139104933028021)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (lf 101167352135830) (lf 66526963769417) (lf 3391773)) (node (node (lf 15100797081) (lf 16241279082) (lf 15100797081) (lf 15100797081)) (lf 106115557187741) (lf 9298154428528259072156) (lf 3490145))) (node (node (node (lf 9597722763) (lf 102265050841116) (lf 9597722763) (lf 9597722763)) (lf 102816082649227) (lf 50033081278475) (lf 843823)) (node (node (lf 3422773267) (lf 119858445107246) (lf 3422773267) (lf 3422773267)) (lf 1466419) (lf 123709085524113) (lf 136904835801273)) (node (node (lf 50031738724379) (lf 16241279043) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974297) (lf 136904298930329) (lf 3244331)) (node (lf 1008911880251736208) (lf 1581121) (lf 827491) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 100066161770526) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 14027432139) (lf 1085497268139327664)) (node (node (lf 86321931657363) (lf 12214640694) (lf 86321931657363) (lf 86321931657363)) (lf 8929043885775664726162) (lf 14698569875) (lf 1711436585663037500)) (node (node (lf 120409073901723) (lf 123159932829786) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405433594008) (lf 990912328639266970) (lf 3244349)) (node (lf 1417385) (lf 811075) (lf 127008828350631) (lf 3391869)))) (node (node (node (node (lf 2617319431) (lf 133050571571216) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 15503794375) (lf 9150666052578913616040)) (node (node (lf 96217938911371) (lf 12885426211) (lf 96217938911371) (lf 96217938911371)) (lf 1450033) (lf 114363102478534) (lf 66528306159701)) (node (node (lf 10268893331) (lf 136351925076026) (lf 10268893331) (lf 10268893331)) (lf 1499191) (lf 14564352199) (lf 3449251)) (node (node (lf 1288046537603203086) (lf 16108003440) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 35738222026781) (lf 121510733389981) (lf 3277139))) (node (node (node (lf 9740205152083120300038) (lf 15369175064) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12416524425) (lf 13490512009) (lf 132507057627309)) (node (node (lf 11879456911) (lf 16107462768) (lf 11879456911) (lf 11879456911)) (lf 132504104607919) (lf 132505178595533) (lf 9298276040563618513076)) (node (node (lf 10268893321) (lf 14630469699) (lf 10268893321) (lf 10268893321)) (lf 1515577) (lf 15101272277) (lf 3408159)) (node (node (lf 10537345169) (lf 136355548954736) (lf 10537345169) (lf 10537345169)) (lf 103916399599773) (lf 193520556802136) (lf 3342691))) (node (node (node (lf 11476787339) (lf 113260167282716) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 113813212455051) (lf 7584161873)) (node (node (lf 14161191059) (lf 11677810734) (lf 14161191059) (lf 14161191059)) (lf 63225878470707) (lf 8855378520966094717072) (lf 136904768684216)) (node (node (lf 50031738740763) (lf 16912449603) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184567) (lf 51133398278219) (lf 3277107)) (node (lf 352291) (lf 175926223011896) (lf 1876195) (lf 3309941))) (node (node (node (lf 17043571204107) (lf 13087522846) (lf 17043571204107) (lf 17043571204107)) (lf 1433647) (lf 14832771277) (lf 1666395641519816786)) (node (node (lf 117110136283283) (lf 131953610063926) (lf 117110136283283) (lf 117110136283283)) (lf 3825639475) (lf 7852433491) (lf 16980549869)) (node (node (lf 8043492070650799079562) (lf 131956025983066) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1531963) (lf 68725987057755) (lf 3440961)) (node (lf 1876141) (lf 1859779) (lf 127558852591782) (lf 3539325))))) (node (node (node (node (node (lf 1138823) (lf 95667175669776) (lf 1138823) (lf 1138823)) (lf 56628540153895) (lf 1745091) (lf 66527500509225)) (node (node (lf 43432789794827) (lf 126454441230366) (lf 43432789794827) (lf 43432789794827)) (lf 3154468879) (lf 15906480269) (lf 16443662547)) (node (node (lf 954848893111279762) (lf 12482797626) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416622771) (lf 14564368595) (lf 139104664527037)) (node (node (lf 10478164998020038606868) (lf 126458870415456) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1414163272303001626) (lf 53332555767837) (lf 3195205))) (node (node (node (lf 13355786375) (lf 10939990040) (lf 13355786375) (lf 13355786375)) (lf 8486322024707295297670) (lf 15503777927) (lf 59930564976683)) (node (node (lf 113811198697607) (lf 13825064995) (lf 113811198697607) (lf 113811198697607)) (lf 35737416572945) (lf 1712209) (lf 112434528969722038816768052)) (node (node (lf 10671546515) (lf 119859653066816) (lf 10671546515) (lf 10671546515)) (lf 1396146674501730326) (lf 118761350283414) (lf 3244303)) (node (node (lf 87421510402190) (lf 16913309820) (lf 87421510402190) (lf 87421510402190)) (lf 68723839311925) (lf 139103322218653) (lf 3490139))) (node (node (node (lf 2885787659) (lf 136349643374616) (lf 2885787659) (lf 2885787659)) (lf 58827831877675) (lf 14564270217) (lf 925799)) (node (node (lf 7674638247921714299016) (lf 16912769148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 132506252353743) (lf 1693419988130267224)) (node (node (lf 12416393353) (lf 1876163) (lf 12416393353) (lf 12416393353)) (lf 66524279136297) (lf 15101272217) (lf 3178789)) (node (lf 15101075613) (lf 139101174472861) (lf 15101305041) (lf 3244397))) (node (node (node (lf 7453250302387237781643) (lf 10469851164) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234829) (lf 1679437) (lf 132507057660081)) (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (lf 100617462112403) (lf 12470404363979179180050) (lf 1990875)) (node (node (lf 120407060603027) (lf 15369617486) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 1558295504352788506) (lf 3506487)) (node (lf 1466531) (lf 12953559225) (lf 7047274595) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 9664225296) (lf 1204363) (lf 1204363)) (lf 96218610196615) (lf 1745101) (lf 132506789404841)) (node (node (lf 96216999387275) (lf 136350046027806) (lf 96216999387275) (lf 96216999387275)) (lf 97318524477583) (lf 5436465167) (lf 16309313747)) (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 14832836821) (lf 3187075)) (node (node (lf 12684861581) (lf 136354475212896) (lf 12684861581) (lf 12684861581)) (lf 12685107371) (lf 68725718491165) (lf 3342661))) (node (node (node (lf 11208417415) (lf 105563317338136) (lf 11208417415) (lf 11208417415)) (lf 3825606697) (lf 7047094345) (lf 1941613)) (node (node (lf 7600842263877932630150) (lf 1335397) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 106114751783085) (lf 53331750412305) (lf 136905641320661)) (node (node (lf 12282224791) (lf 12885770304) (lf 12282224791) (lf 12282224791)) (lf 101717107859607) (lf 1777753) (lf 3424537)) (node (node (lf 15100797085) (lf 136354877866086) (lf 15100797085) (lf 15100797085)) (lf 95509714830349899516968988) (lf 8265136760400524181660) (lf 3375457))) (node (node (node (lf 2885902347) (lf 10940022812) (lf 2885902347) (lf 2885902347)) (lf 90068884478223274941366282) (lf 50033081294923) (lf 876623)) (node (node (lf 3422724115) (lf 11677491246) (lf 3422724115) (lf 3422724115)) (lf 7084346957107568115856) (lf 123709085556881) (lf 136905641238745)) (node (node (lf 32437673631771) (lf 1597546) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023593) (lf 136904298930389) (lf 3309861)) (node (lf 15101075601) (lf 9298023808194401697948) (lf 106993846205060452603936802) (lf 3162479))) (node (node (node (lf 95117487743115) (lf 138548935098396) (lf 95117487743115) (lf 95117487743115)) (lf 15906218155) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 15944596496403) (lf 113261912113206) (lf 15944596496403) (lf 15944596496403)) (lf 133603213631667) (lf 14295916691) (lf 2072701)) (node (node (lf 120407194820755) (lf 133054732320846) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 14832853195) (lf 3440955)) (node (lf 1384611) (lf 1597507) (lf 128108608643271) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 126453501706256) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 1630279) (lf 136905372803241)) (node (node (lf 96217938927759) (lf 12215148598) (lf 96217938927759) (lf 96217938927759)) (lf 96768768688270) (lf 114912858300559) (lf 1099011914909499570)) (node (node (lf 30238650327059) (lf 12483117114) (lf 30238650327059) (lf 30238650327059)) (lf 16443220149) (lf 14832803989) (lf 3293443)) (node (node (lf 157232243359766) (lf 868453) (lf 157232243359766) (lf 157232243359766)) (lf 1548349) (lf 139103322218715) (lf 3457359))) (node (node (node (lf 13745036271623) (lf 119856968712216) (lf 13745036271623) (lf 13745036271623)) (lf 15637749927) (lf 14027399367) (lf 110016382146554406048989228)) (node (node (lf 44533509398543) (lf 868387) (lf 44533509398543) (lf 44533509398543)) (lf 97318524493969) (lf 62128917192721) (lf 136905641074869)) (node (node (lf 10330573028832560988180) (lf 138551351017536) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 828762948696850582) (lf 53332287234073) (lf 3490077)) (node (node (lf 12953313425) (lf 16643981418) (lf 12953313425) (lf 12953313425)) (lf 139101174472891) (lf 9298167940976408625308) (lf 3514795))) (node (node (node (lf 11476770955) (lf 105563585773596) (lf 11476770955) (lf 11476770955)) (lf 837765199746654370) (lf 58829979607051) (lf 647215)) (node (node (lf 5570453523) (lf 123156980039726) (lf 5570453523) (lf 5570453523)) (lf 32439284441139) (lf 132505178546321) (lf 136905574121688)) (node (node (lf 32437673615379) (lf 16241942642) (lf 32437673615379) (lf 32437673615379)) (lf 136901614297269) (lf 136903761928345) (lf 3326251)) (node (lf 1008911880251703440) (lf 35738222010417) (lf 860261) (lf 3391859))) (node (node (node (lf 918828891648401546) (lf 102265185058846) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906349229) (lf 14832738507) (lf 1990771)) (node (node (lf 99516071190675) (lf 15369420854) (lf 99516071190675) (lf 99516071190675)) (lf 8929061900174174208146) (lf 16309182611) (lf 1711436585662906428)) (node (node (lf 120409073868947) (lf 15369715802) (lf 120409073868947) (lf 120409073868947)) (lf 9150418326558640242840) (lf 1810525) (lf 3350935)) (node (lf 1482921) (lf 1630403) (lf 127558852821190) (lf 3416479)))) (node (node (node (node (lf 1543626759) (lf 136349106503696) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 13490512007) (lf 7315742819)) (node (node (lf 113810124955787) (lf 12886237248) (lf 113810124955787) (lf 113810124955787)) (lf 35737416622097) (lf 936862535504150670) (lf 66528306159669)) (node (node (lf 10671562903) (lf 138550948364346) (lf 10671562903) (lf 10671562903)) (lf 31339772796951) (lf 14564352151) (lf 3514795)) (node (node (lf 10671579287) (lf 16241279077) (lf 10671579287) (lf 10671579287)) (lf 68723839311931) (lf 139103322218709) (lf 3211609))) (node (node (node (lf 900812294115631238) (lf 126454038577176) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637881001) (lf 14564335817) (lf 1135039063399366828)) (node (node (lf 14026940559) (lf 16241279011) (lf 14026940559) (lf 14026940559)) (lf 132503030849681) (lf 114912858316945) (lf 9150688575524852891828)) (node (node (lf 12416393367) (lf 14631329882) (lf 12416393367) (lf 12416393367)) (lf 35737953558581) (lf 16711885013) (lf 3440927)) (node (node (lf 12953297049) (lf 138554572243056) (lf 12953297049) (lf 12953297049)) (lf 106115557138589) (lf 193520556802128) (lf 3359079))) (node (node (node (lf 13624270987) (lf 119857237147676) (lf 13624270987) (lf 13624270987)) (lf 3020251149) (lf 120410416439435) (lf 7584161841)) (node (node (lf 10403111059) (lf 131953073193006) (lf 10403111059) (lf 10403111059)) (lf 63225610002451) (lf 8855446076609772716176) (lf 1121530463204868280)) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297257) (lf 51133398212635) (lf 3309875)) (node (lf 417827) (lf 175926223011888) (lf 1908965) (lf 3342709))) (node (node (node (lf 17043571204103) (lf 113260301500446) (lf 17043571204103) (lf 17043571204103)) (lf 3288719403) (lf 15906513101) (lf 1666395641519816754)) (node (node (lf 99516339658901) (lf 133053121708086) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 7852466261) (lf 16980549853)) (node (node (lf 8043618172539944263826) (lf 133055537627226) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 33539064487979) (lf 53332555816989) (lf 3506497)) (node (lf 1876149) (lf 598083) (lf 127008761233574) (lf 3383707))))) (node (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 30239724199943) (lf 1679561) (lf 108807456308923179341512744)) (node (node (lf 25840603750407) (lf 10604068894) (lf 25840603750407) (lf 25840603750407)) (lf 3154436111) (lf 8707854109071898132620) (lf 16443662515)) (node (node (lf 954862087250813074) (lf 13087752250) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058227) (lf 14832804051) (lf 139104664395965)) (node (node (lf 10478164998020038606860) (lf 15033253984) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1414163272302936090) (lf 68725987057741) (lf 3227973))) (node (node (node (lf 10134610055) (lf 95667712540696) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 8486430125394151096454) (lf 7181459499)) (node (node (lf 113811198828687) (lf 13825761358) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446953) (lf 53331750412365) (lf 112434676543674628493180980)) (node (node (lf 12282159251) (lf 123158187999296) (lf 12282159251) (lf 12282159251)) (lf 1396146124410372118) (lf 14497235094) (lf 3178773)) (node (node (lf 10671595673) (lf 15435907174) (lf 10671595673) (lf 10671595673)) (lf 68723839311917) (lf 139103053717661) (lf 3539291))) (node (node (node (lf 1812062219) (lf 138548666662936) (lf 1812062219) (lf 1812062219)) (lf 32438747488267) (lf 15638012041) (lf 925775)) (node (node (lf 1204243) (lf 100067235512366) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 123709085573265) (lf 1693419988130267192)) (node (node (lf 14564139161) (lf 15435874371) (lf 14564139161) (lf 14564139161)) (lf 66524279136281) (lf 16711885001) (lf 3195173)) (node (lf 12953264273) (lf 139100905971869) (lf 15101272273) (lf 3260781))) (node (node (node (lf 1155085) (lf 131951865233436) (lf 1155085) (lf 1155085)) (lf 11879686315) (lf 5436448843) (lf 132506789224625)) (node (node (lf 14161436819) (lf 105565330604086) (lf 14161436819) (lf 14161436819)) (lf 133602945179827) (lf 12470512450370236071954) (lf 1990843)) (node (node (lf 102814874558603) (lf 126457662455886) (lf 102814874558603) (lf 102814874558603)) (lf 106115288604825) (lf 121510733439179) (lf 3522871)) (node (lf 1859747) (lf 12953559217) (lf 7047274535) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 113259361976336) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 1876173) (lf 136904835915977)) (node (node (lf 113809185431691) (lf 138549069316126) (lf 113809185431691) (lf 113809185431691)) (lf 96218744414351) (lf 5302214671) (lf 16309313715)) (node (node (lf 17044108140563) (lf 12483076154) (lf 17044108140563) (lf 17044108140563)) (lf 12416622741) (lf 16443449557) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 138553498501216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12550824107) (lf 105181121517887267174711324) (lf 3424585))) (node (node (node (lf 13355901063) (lf 10201096216) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 5436416009) (lf 68727060930667)) (node (node (lf 7600842271574581174410) (lf 1876131) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 97318524526737) (lf 62127843434513) (lf 136905641320629)) (node (node (lf 12282159239) (lf 131954281152576) (lf 12282159239) (lf 12282159239)) (lf 100617327796375) (lf 66526963769429) (lf 3490073)) (node (node (lf 10671562897) (lf 138553901154406) (lf 10671562897) (lf 10671562897)) (lf 106115557187765) (lf 9298167940976811344028) (lf 3408225))) (node (node (node (lf 5033385995) (lf 95667980976156) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 58829979623499) (lf 876591)) (node (node (lf 3422740499) (lf 13087653934) (lf 3422740499) (lf 3422740499)) (lf 8855234388183685070992) (lf 132505178579089) (lf 136905641238713)) (node (node (lf 50029859676187) (lf 16107044931) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023577) (lf 136903762026649) (lf 3326245)) (node (lf 864778000343957648) (lf 9298023808194401632412) (lf 1035953273856082082) (lf 3285391))) (node (node (node (lf 112709673787531) (lf 10940039198) (lf 112709673787531) (lf 112709673787531)) (lf 12685025453) (lf 5436448781) (lf 132506990543024)) (node (node (lf 46731190542357) (lf 119858981978166) (lf 46731190542357) (lf 46731190542357)) (lf 133602945163411) (lf 133604958691475) (lf 68727329235005)) (node (node (lf 102815008776331) (lf 136353267253326) (lf 102815008776331) (lf 102815008776331)) (lf 7084382990303170461848) (lf 14698569931) (lf 3506491)) (node (lf 1417379) (lf 614467) (lf 128108608643239) (lf 3219847)))) (node (node (node (node (lf 873787397950750854) (lf 9664544784) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005875364007) (lf 13893181639) (lf 8855486620552901755048)) (node (node (lf 113810124972175) (lf 12482723875) (lf 113810124972175) (lf 113810124972175)) (lf 96768768655502) (lf 114912858267791) (lf 2007157)) (node (node (lf 30238650327047) (lf 131953878499386) (lf 30238650327047) (lf 30238650327047)) (lf 16443154581) (lf 16443416725) (lf 3326211)) (node (node (lf 157232243359758) (lf 1876074) (lf 157232243359758) (lf 157232243359758)) (lf 35738222026805) (lf 123709890977949) (lf 3244369))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (lf 12416589993) (lf 14564270279) (lf 139104396091597)) (node (node (lf 44533509398541) (lf 1335402) (lf 44533509398541) (lf 44533509398541)) (lf 132503030849705) (lf 101553901283135817486237712) (lf 139104664330421)) (node (node (lf 10330573028832560988168) (lf 13825065027) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 101167352037526) (lf 66526963769369) (lf 3522845)) (node (node (lf 15100797073) (lf 16912449642) (lf 15100797073) (lf 15100797073)) (lf 103916399665309) (lf 1843297) (lf 3539297))) (node (node (node (lf 13624254603) (lf 10469531676) (lf 13624254603) (lf 13624254603)) (lf 783720904639398026) (lf 99740291179273090748661770) (lf 13503521123394619293742)) (node (node (lf 10134659219) (lf 15369355310) (lf 10134659219) (lf 10134659219)) (lf 63225878454323) (lf 132506252353681) (lf 136905574121656)) (node (node (lf 32437673615371) (lf 16643981379) (lf 32437673615371) (lf 32437673615371)) (lf 106115288719529) (lf 9150593986187708924056) (lf 3244337)) (node (lf 1008911880117485712) (lf 1441187618913452080) (lf 893029) (lf 3424627))) (node (node (node (lf 918828892453732493) (lf 105563719991326) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218125) (lf 15906480331) (lf 64329148424243)) (node (node (lf 99516339626131) (lf 126456051843126) (lf 99516339626131) (lf 99516339626131)) (lf 8929061901273685835922) (lf 8929206032956583854226) (lf 1711436585126035516)) (node (node (lf 120409073868939) (lf 126458467762266) (lf 120409073868939) (lf 120409073868939)) (lf 9150449853405433495704) (lf 53332555817045) (lf 3375425)) (node (lf 1876137) (lf 1663171) (lf 127558852821158) (lf 3441021)))) (node (node (node (node (lf 2617368583) (lf 138548129792016) (lf 2617368583) (lf 2617368583)) (lf 8486322024707362447522) (lf 15503843527) (lf 7315742795)) (node (node (lf 113811198697611) (lf 548899) (lf 113811198697611) (lf 113811198697611)) (lf 62126769446959) (lf 114363102478478) (lf 68727329415253)) (node (node (lf 10268893319) (lf 12885450816) (lf 10268893319) (lf 10268893319)) (lf 31339772698647) (lf 14564253847) (lf 3547567)) (node (node (lf 10671579279) (lf 16242221170) (lf 10671579279) (lf 10671579279)) (lf 33539064504349) (lf 123709890928797) (lf 3359067))) (node (node (node (lf 900812294652502150) (lf 10201415704) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749897) (lf 15638077641) (lf 1080994217999302828)) (node (node (lf 14026940553) (lf 16241680498) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 123709085573321) (lf 9298262528114529304756)) (node (node (lf 14563877015) (lf 15033172035) (lf 14563877015) (lf 14563877015)) (lf 35737953558569) (lf 14564368537) (lf 3473695)) (node (node (lf 15100780697) (lf 136355683172466) (lf 15100780697) (lf 15100780697)) (lf 139101174472885) (lf 193520556769360) (lf 3211625))) (node (node (node (lf 11476885643) (lf 123155772080156) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 981897982156300482) (lf 7583965233)) (node (node (lf 12013723795) (lf 133052584837166) (lf 12013723795) (lf 12013723795)) (lf 92487031301390908245950482) (lf 1728595) (lf 2072819)) (node (node (lf 87421711769739) (lf 119860592590926) (lf 87421711769739) (lf 87421711769739)) (lf 136901614297241) (lf 1558296054712647754) (lf 3359031)) (node (lf 811043) (lf 175926222979120) (lf 1941733) (lf 3252619))) (node (node (node (lf 25840603766799) (lf 119857371365406) (lf 25840603766799) (lf 25840603766799)) (lf 26941189316623) (lf 14027432077) (lf 1666395641519685682)) (node (node (lf 117108525703317) (lf 136351656640566) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 7852499029) (lf 16980549821)) (node (node (lf 8043618172539944263818) (lf 136354072559706) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 33539064422427) (lf 68725718605909) (lf 3522881)) (node (lf 1026919682631073954) (lf 11953940565911115726914) (lf 1908841) (lf 83572547584016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa8615082a91195 0xa84402829f1015 0x191432389668543 0x271e21e8412938b) (w 0x27262518435093d 0x272e4d4864911b1 0x272c322865311b9 0x1ef63fe87bc9397)) (q (w 0x1ddc39cc7fd0e71 0x20f24e7c195139b 0x14dc42049d18a6e 0x6524e9c9bb1312) (w 0x1c7c3bf49d582b6 0x26124ebc3df0eff 0x1df24e8c9ad13a2 0x27663a083df0e3a))) (q (q (w 0x1dec4edc7e70fc9 0x277e1ef86c713bb 0x104a4f0c43d0aad 0x1f9c3d845498a92) (w 0x27962df89e38fca 0x56c48949e78d92 0x1ce43d649e992ee 0x1f824f6c19913d7)) (q (w 0x1ff43b449ef8ffa 0x1d324f8c7ad0ed3 0xffc0f5878b0f56 0x27ce11983328e9b) (w 0xcca4f7c9ef0ebd 0x8d430d49f58676 0x27e601384a093ef 0x12844fdc473138d)))) (q (q (q (w 0x12f4261841293fb 0x1d0e38f874293ff 0x219a500c29f07bd 0x219a501c97b0afa) (w 0x4341994a058736 0x190c32589a8940f 0x282e0ad81969413 0x20524fec9fd0945)) (q (w 0x107c4bb4a0d883e 0x1d663f68758941f 0x28460f582df0e8a 0xc82509c12d0349) (w 0x17c430c4a158686 0x116c24d4a178872 0xe741ec4a198976 0x287618886c09437))) (q (q (w 0x287e338847d0cd5 0x288621a843d0a51 0x109c511c4bb0825 0x44c0cc4a25886a) (w 0x28a618282f0944f 0xe0c515c7690eed 0x28be1ce83db145b 0x1b6a518c2170bed)) (q (w 0x27340cc4a338a96 0x1fd43d74a3587ba 0x1e7429c4a378fe6 0x29c47645398e1e) (w 0x1ed43d9470f918e 0x16f43d9c77d0f3b 0x1e563e887949473 0x16f23b1c71b0ec5))))) (q (q (q (q (w 0x1fd43bc47d193d6 0x28f61ee8a3b8fe6 0x1eb43cfc7fd0f3d 0x290638e876e947f) (w 0x1cec3b5c7f50ed5 0x290652087a49487 0x22a649e88a9002d 0xf72522c79f0fe1)) (q (w 0x257400b4a479472 0x227400b4a49918a 0x250400b489d9242 0x226400b48ab9156) (w 0x107c24d4899920e 0x16842ce84129497 0x152629f8548949b 0x293e15d82170525))) (q (q (w 0x5f2528c7b307b9 0x104a0bec17f001a 0x540bc417f8972 0x22bc00b41798022) (w 0x1ff43af48af8826 0x294e4f783248ebf 0x1dda52ac9dd0d91 0x29661928a578ebe)) (q (w 0xc9452dc71d0ec9 0x1d8c39e4a5d8e82 0x1d0452d832694bf 0x23ac44a801694b7) (w 0x29861288294912b 0x1fca531c2170671 0x1c743a047f38fea 0x1d062a586d88e3b)))) (q (q (q (w 0x2632532c23503fd 0x299e47889270686 0xffa534c0a70529 0x23140ff4a6b8f06) (w 0x1c643a748c5934a 0x1aac36c471983d6 0x17843578a648e9f 0x26960f086d90db6)) (q (w 0xce2532c4f30a4d 0x692536c1e103ca 0x29c60b78a6f8136 0x29ce1fa83f90a55) (w 0xfaa53ac0a70349 0x1dac3b04a778576 0x29ee3fa87a094f3 0x1b5253ec41f0941))) (q (q (w 0x14e43c24a7f8d56 0x174054453987fe 0x2542540c4a10936 0x192541c9490c8a) (w 0x2a1623a859302fa 0x2344543c64d11b5 0x222432188869513 0x2a3610b85fa9517)) (q (w 0x221a547c2170531 0x21b2548c87d0c9a 0x218a549c39d0736 0x246254ac9130736) (w 0x26da54bc8690736 0x248a54cc8650752 0x17f254dc8cb0caa 0x66254ec3f507f6)))))) (q (q (q (q (q (w 0x233c00b4a9f93b2 0x29b400b48939126 0x229c00b4a6d94e6 0xc2408448a79272) (w 0x217c0a789728213 0x2a8612982948613 0x28943384aa3813e 0x2a9e2768526954b)) (q (w 0x7841104aa98a7e 0x19ac21f86188443 0x19144d84aab8cde 0x1a1c17a4aad8c96) (w 0xacc14b4aaf8616 0x178436b4ab18416 0xbac1994ab38bba 0x10f42218670956b))) (q (q (w 0x10f423984dc956f 0x237255cc4a10946 0x236a55dc9b10c9e 0x2aee55d86490c86) (w 0x235455ec64f130d 0x263c2c08972957f 0x182c2244ac190be 0x103426e44498982)) (q (w 0x1a643644ac38812 0x1f0e3fe87c2958b 0xe1a563c4230941 0xdca564c3a30492) (w 0xdd21b9c37703ea 0x1f5a1bbc1f303f2 0x1ff43e947d78fce 0x19ac23e86408fa7)))) (q (q (q (w 0x1ff60fb823d0ce2 0xb32565c4210941 0x8cc10f4acd846e 0xfd41fc8524843f) (w 0x2b3e51d83da8a4b 0x1fda568c4e90825 0x1c6e3f286f50e36 0x1f8a3f2c5df0c81)) (q (w 0x1b1c3788ad38fe6 0x2b5e515838495ab 0x1fb43854ad987b6 0x7ac001874515b7) (w 0x1a6e34d86c895bb 0x223256fc5370d91 0x1fd43ea4ae18d32 0x2b8e3e987e08fab))) (q (q (w 0x24b2572c29b0cdd 0x223a573c9b50686 0x1c2c0014ae195c2 0xbc250470b8e1a) (w 0x19fe34c867e8e1b 0x2ba619289ef0d95 0x2112575c26704b1 0xf6a576c3410686)) (q (w 0x28ac1c34aef9456 0x2bce1e883ea95e3 0x7cc0fa8af5858e 0x246c12488e095ef) (w 0x2bee1a088e495f3 0x1dc257ec4c10825 0xe8c42e471f8e3e 0x2b7e1a38ade8ee3))))) (q (q (q (q (w 0x20da57fc7690fe1 0xc6c53383470362 0xf7c4934a67931a 0x2c0e1a183de9603) (w 0xa62582c9e30d95 0x2c261008b078482 0x21da585ca790641 0xd0c4ac4b0d8686)) (q (w 0x143c35e4b0f9242 0xf6c52b83229623 0x9a413782949627 0x2c5e1188294962b) (w 0xfaa58cc2db0709 0x199431f4b1b86ae 0x2c7e3058668963b 0x1e0c3ccc7ed0f31))) (q (q (w 0x1e463f687909643 0x1722591c69912e1 0x29c4494b25898a 0xa7440c4b278146) (w 0x9ec14f8b2991ba 0x2ca61508b289657 0xcca596c62f0ded 0xd1c4994b2f85a6)) (q (w 0x28c01681a49663 0x105c29d84129667 0x14a259ac52b0a4e 0x88259bc541082e) (w 0x107c25149f393e6 0x2cee2c984129673 0x1b1a59ec3a310a9 0xc42954a5394a6)))) (q (q (q (w 0x14342094b3f805a 0x11ec51085271683 0x2d16053849e9687 0x14a25a3c4170935) (w 0xb425a4c02d0062 0x8e430c4b4b83f2 0x104a5a6c6690cde 0x149c5a7c53b0a82)) (q (w 0x2d4e210852a96a3 0x104a5aac4c50cdd 0x18b457245518aa2 0x2d5e0f9837895cb) (w 0x1afa5acc5070825 0x2d6e36a86db0622 0x185a2c8c5911675 0x2cee36a86d9047a))) (q (q (w 0xb4411b82390db5 0x2d7614b829904a2 0x5fa5afc6970d8d 0x29c251417f897e) (w 0x2d8e262849a96c3 0x5a5b2c9f30671 0x1e0a412c831104a 0x1e0e1ff800315b6)) (q (w 0x3bc0768037006a 0x2b7201ac135026e 0x1b0201bc2d505b2 0x5a077c707062a) (w 0x134420941ed83da 0x1b542f08b5a85b3 0x2b6e176833889a3 0x173a5b3c33b0661))))))) (q (q (q (q (q (q (w 0x29442dd45cf8bb6 0x16bc20685b094a3 0x16c603084a28b5f 0x1b625b4c4f10a4d) (w 0x16ea5b5c6d5047a 0x2dbe0ca8b6d93d6 0x1cea5b8c2e50665 0x290c0cb4b738fea)) (q (w 0x1e0a5bac39d070a 0x17ea226c44d08a6 0x149a229c43f086a 0x297c0cc4b778a86) (w 0xea41ed4b798646 0x295652a83da96f7 0x1b12320c4810c81 0xb1c3354b7d8d2e))) (q (q (w 0x9421d803e96ff 0x182433840258476 0x10ee5b987a08477 0x1e860ad856313aa) (w 0xa6c5b9c5ff0ce1 0xf7c5c1c6cb1703 0x15342a84b85869e 0xb6626582d88aa3)) (q (w 0x2e1e228814f0ac5 0x19c433482730c81 0x5c12881fe9713 0x104a5c5c219041e) (w 0x2e3655b866b0c76 0x65c5c7c9eb0b7d 0x2e4e04084ad1723 0x14aa5cac14d0329)))) (q (q (q (w 0x15ec2b14b97883e 0x2c5e58b82989733 0x2e6e25080291501 0x2e760308059093d) (w 0x2e7e2b08a3f0b75 0x17da5c7cb8f0329 0x16fa5d0c2130c1a 0x14dc2dd44a98952)) (q (w 0x1e363c683fe9747 0x1bda5d2c09d0349 0x12942de4ba79476 0x1b525d4c49f0f5a) (w 0x1dfc5bd4bab8cc2 0x1e043b34bad8f6e 0x148c01785268ecf 0x2ec6252849a975f))) (q (q (w 0x2ece24f802b0935 0xfaa5dac0270945 0x109c2914bb7858e 0x27ac0cb4bb9975e) (w 0x1b6a5ddc5bd13d7 0x150c2e44bbd86ba 0x2f0629685c8977f 0x2f0e42781ad10e1)) (q (w 0x8825e2c52d0a4d 0x2f1e1988333005a 0x17225e4ca3f0b79 0x17225e5c48108fa) (w 0x1eac3ed4bcd9756 0x1a9e1ff86a70f16 0xcc25e7c237066d 0x3841994bd186ae))))) (q (q (q (q (w 0x17dc11986da97a7 0x84c2fb4bd58c22 0x1e1e3c383fe97af 0x17f25ecc64711a1) (w 0x27dc2fe4bdb8846 0x182436a49f78bea 0x2f7e0ad838897bb 0x158a5f0c2350c2d)) (q (w 0x4842ab4be382b6 0xffa5f2c5230a56 0x150c5dc478b8f16 0x2c8659083fe97cf) (w 0x1e925f4c54f0db1 0x2eb42dd47a58f6a 0x2fae4ee83da975b 0x16fa5f6c39507d5))) (q (q (w 0x107c2914bef894a 0x2fce304866897e3 0x1b625fac081032d 0x3640844bf786b6) (w 0x173e0f385ce8213 0x87217ac1e505e9 0x784112421d83c2 0x1ae62f086b8844b)) (q (w 0x1afa35ec5e10d79 0x79c2e846bf8bc2 0xbce0f282f28ba3 0x95227bc3f909ed) (w 0x78c12c425583c6 0x95e0f1825684b3 0xbda111c1e10445 0x177450b42f783ca)))) (q (q (q (w 0x109e1fa8426942f 0xbc235dc5e10d75 0x178450e42f183ca 0x1b062f086c0943b) (w 0x18fa231c3f708c5 0xfdc230463f8bbe 0x117e1fb845e88c3 0x185a4fdc3f713f5)) (q (w 0x177430d46178bba 0x18f62ef863c8c37 0x28a230cc5dd0c31 0x7945574a2983ca) (w 0x2ca61e98b28955f 0x87a593c09d164d 0x1784588421f83c2 0x2bae0f18aea9623))) (q (q (w 0x932077c51301dd 0x1754303424d83b6 0x115e1f784568c0f 0x1a92354c5d90d51) (w 0x77417046a58bb2 0xb7e0ee82de85c3 0x139231ac5d70c69 0xfc427344e587e2)) (q (w 0x7660ec820889cf 0x2aa2104c1df0b99 0x106422445cd8236 0x2aa62ef8b1c8893) (w 0x2842512c3f51449 0x29cc5a14a1183ba 0x2d0e0f18b8a963b 0x2cd2542c5a31509)))))) (q (q (q (q (q (w 0xfbc2264b3594e6 0x2a961fa8aa4889b 0xa5aec09b16b9 0x1c5c00147158e2a) (w 0x1c4638880028e2f 0x7aa001c7130005 0x1d1c0f547138e8a 0x1d1e3a481ea8e8b)) (q (w 0xffa0f5c74b03d5 0x1e241ff47498f0a 0x10ce3c7843287ff 0x1cca32bc7cd0cad) (w 0x1f9c39647338fea 0x10ce3f384328e5b 0x1cd2397c7b50e5d 0x1e0439847358f6a))) (q (q (w 0x1cde3c087368e63 0x1d423a5c7ed0f71 0x1fb432b47518fda 0x1d163f787448caf) (w 0x1c423a4c7ef0e91 0x1f7c3a347118fbe 0x1e063ef87868e8f 0xa3c2c7cf0f8d)) (q (w 0x1f3c0f540038f9e 0xffe3e783fe83d7 0x1e2a38ac7ab0e29 0x1dd43aa47878f56) (w 0x1c5e3ba87168eab 0x5a0f0c1e1002d 0x79c00b41f183e2 0x78e0f1801683cf)))) (q (q (q (w 0x5a0f2c1e5002d 0x228400b41ef83de 0x1e2645680168eeb 0x5a3c5c86f002d) (w 0x22fc00b478f9166 0x1ed645d80168f57 0x5a3dcc84d002d 0x22dc00b47c79186)) (q (w 0x2600481fe802f 0x7fa007c00f03fd 0x228c0ff40138026 0x174c1f9820883ff) (w 0x173e1fd85ce8413 0x285a2e8c5db0ba1 0x178407747cd846a 0x79e1fd81e681df))) (q (q (w 0x1e223bac3ed0ee9 0x25140ff47899286 0x1f3e23e8aa883ff 0x1e3a3c5c87b0f15) (w 0x25543d5478f9292 0x1ed64a887b48f57 0x1f1a3dcc8590f71 0x253400b47c792b2)) (q (w 0x1f7e2418a84802f 0x9cc0f986190ce1 0x1fb65a687e78fca 0x23623f7c32b1451) (w 0x213646d87f58c96 0x79242cc0290671 0xf6a437c00f0012 0x120433748a18736))))) (q (q (q (q (w 0x1d32456c3e91147 0x2d92459c6010c06 0xcca45bc00701c2 0x189437c48bb8a3a) (w 0x29ec3f983870ac6 0x10ec0cb46f98ed6 0x1d7638a875c917f 0x21c2461c6371699)) (q (w 0x1742314943832e 0x285e250849b128b 0x19a433882730fc9 0x2a162878bf09453) (w 0x2aa6275853b17e1 0x54c37b8a450ac5 0x2f725c5c3a30b02 0x2aa45444bf98d5a))) (q (q (w 0x233c46b8413109a 0x2fee2c08b869553 0x23425fecba707b9 0x2ffe22584511496) (w 0x30061ef89dd0d95 0x19bc334829b0bfe 0x30161228a109807 0x3c00980091125)) (q (w 0x30263a18198980f 0x302e2ff82010bf5 0x2aea606c0070301 0x236a607caa90996) (w 0x304e4268c1197fe 0xe1a60acaa908f6 0x1e9c60bc71f0c42 0x236c60a8b8b0ac6)))) (q (q (q (w 0x213c1d181530aea 0x238c37388c90b46 0x304a60acaa90dbe 0xfa45974c13981e) (w 0x1c7c463866f070a 0x1e9c086811311ba 0x158c3d0862d0c5e 0x56c2c083a31716)) (q (w 0x6e40e28871109e 0xc03e81969833 0x6b43cd880510e2 0x35442784e70386) (w 0x1594125857f0b02 0x23341c383850ac6 0x54c5e140039122 0x1da43cf800302b6))) (q (q (w 0xd3c1ed87770e72 0x209c60c88cb073a 0x303c2e48c130a8a 0x236c33a88e1182a) (w 0x1b9c46486df11c6 0xbbc09183328007 0x20163048b888aff 0x2ff2448c2d313e9)) (q (w 0x19a4338862d0536 0x18bc5c54bc38c12 0x168c402884f11ba 0x2efc47188db11ae) (w 0x23240018c0f1822 0x2aa442686df0dce 0x2aa619d8bec8007 0x2fb6093812f1125)))))))) (q (q (q (q (q (q (q (w 0xe00186e511a5 0x14aa5fec2310661 0x15345fc4c0f884a 0xd8c1b48c069823) (w 0x18b43374c1391ae 0x2f6260ac29b0dee 0x23744e58bd997e2 0x235c20985070a1a)) (q (w 0x7cc30c4c19919e 0x13145a68a290c82 0x1674283850d1772 0x306446788d70826) (w 0x19ec31186f09833 0x2a22311c7f30abe 0x141c2868c1917e2 0x306646788d70826))) (q (q (w 0x306e3fd877f07c1 0x235c46e8bd91675 0x2f6633b86f491bb 0x141c46e8bdd1099) (w 0x104c28685131832 0x1bd246ec8cf11ae 0x1a642c083a9147a 0x30660868528947b)) (q (w 0x281a60ec02903c1 0x1c6c3644a0785a6 0x18d43c387c88e37 0x181a131c263183f) (w 0x224a3a2c7450f7e 0xf40a447bf80ba 0x276c3bb8b849843 0x2aea611c73d0e72)))) (q (q (q (w 0x237646e8a89164a 0x18c631986310e99 0x235c209853b11b9 0x137c2934633919e) (w 0x23760ad8bf48e9b 0xcec544c6970db1 0x2a261ad8a88984b 0x309e36c850917e1)) (q (w 0x1582614c35b0db5 0x22da615c14f0b02 0xac29548b781ce 0x1b142ff8668985b) (w 0x11cc2af87a313b6 0x235c6034c2f8896 0x2c8659084e6980f 0x104a618c11d0a4d))) (q (q (w 0xf6a619c5a70b52 0xe541e288cb069e 0x143c29f8709104e 0x148c07084f6986b) (w 0x1f1431a4c378a52 0x30e630585f48f8b 0x22fc2b14c3b8836 0x48410e4c3d829e)) (q (w 0x310620d85f4987f 0x310e21c84350cd1 0x3116337843f0cd5 0x19c2623c29b07bd) (w 0x11dc2304c498596 0x1e043d4858e9897 0x1ea60978c0e8b1f 0x1bd4607ca370b75))))) (q (q (q (q (w 0xf6c3d985ba989b 0x4260848148989f 0x31462fe84390bed 0x1b02629c39b14a1) (w 0x10942944c55862a 0x316618382f298af 0x224a62dc7d10329 0xcca62ec11f0236)) (q (w 0x18b43394c5f81c6 0xd3415383d898c3 0x1bd435186a10c62 0x10d461b42a78dee) (w 0x106c61b46318812 0x182c5144c638812 0xbb41984c65880e 0x31a62a0800298cf))) (q (q (w 0x16662cd85990825 0x1bd419d86970dad 0x1ebc3bf87f307b6 0x2f0c25285bd0f6e) (w 0x1d1c3a9824c8b37 0x31ae0958c569787 0x166a636c12b0a51 0xd6c1f5459b8c12)) (q (w 0x309661286f498df 0x31c62de8a370ded 0x872639c58b0746 0x31d62fb85f50062) (w 0xce419b830505e9 0x31e6094821b18ef 0x31ee20d85470a51 0x27ea63ec52d0db1)))) (q (q (q (w 0x184c20949fb8a0a 0x151c29e841298ff 0x320e30785f49903 0x104a620c60f1881) (w 0x2d6a2aac5550a9e 0x32163048bdd0a26 0x271e286847b138d 0x321e204861316b5)) (q (w 0xf6a644c36b0db5 0x17c419b4c8b873a 0x323e1ce83dc991b 0x324635983550dad) (w 0x324e204843f16b5 0x49c64ac2eb0671 0x32661aa86d8992f 0x18ca64dc3150d7d))) (q (q (w 0x1afa64ec409081a 0x301a64fc61703ea 0x14aa650c3c70792 0xe745284c8d991a) (w 0x32960ad88709947 0x1bd264cc6af1931 0x2f5463a4ca7959e 0x32ae1ce859a9953)) (q (w 0x652656c43d18c9 0xec41f54caf8226 0x32ce1768bc69963 0x23620c9c1930ac1) (w 0x236c3258abb0c12 0x32de20f85f4996b 0x250a65cc64b11b2 0xe224a1c079164e)))))) (q (q (q (q (q (w 0x2c9c6524cbb80a2 0x2c9e26f84ed0ac2 0x14a2652c6b50db1 0x2cea4fcc42113f2) (w 0x32e265ec4090d62 0x32e646d85d1196a 0x224a65fc5090825 0x32e2660c093011e)) (q (w 0x32e654388d1119e 0x330e30a86090441 0x32a636d835f1951 0x292c4fc87bf0941) (w 0x38429447bf883e 0x1efe5f8841f0f7e 0x33162048417186d 0x209a663c05b093d))) (q (q (w 0x14b429b852918ba 0x1b2c32e83de9993 0x2cbe597867c8cbb 0x1e8c4ed89f50d95) (w 0x2f9426f80e70abe 0x224c10e840d17da 0x110c02e802908c6 0x292c2508bff0a5a)) (q (w 0x236c65c88e10f7e 0x107c2fe82350bfe 0x234446785d1196e 0x7423d1c8d3150e) (w 0x271c2a48c35025a 0x235c4678bf1172e 0x1b8c4648b2713eb 0xa410e8a8711a2)))) (q (q (q (w 0x137c4fa821c964f 0x112c231855f000a 0x1a644718b270946 0x1dfc3cf89db0d8a) (w 0x16e43db87ad0f62 0x17fc46f88e111aa 0x129446985fd046a 0x12ec20984c90cc2)) (q (w 0x10fc65c841f13ee 0x23442e88cb70f46 0x1e8e46788d7150e 0x14a44138005187d) (w 0x27d629685371992 0x13a4593c127172d 0xa42098893043a 0x1284221845908ba))) (q (q (w 0x235c46787bf1496 0x238a5f6c235083e 0x276c36286990dc2 0x2fb425285b90f62) (w 0x17fc11a89f50f46 0x235420f8cb70bfa 0x174446f8cb911c2 0x1e8e54388d1119e)) (q (w 0x16ea5ffc6990de9 0x1e8c42649e393c6 0x30d620485ac8f47 0x87261fc2fb1421) (w 0x1f6c3524cc98052 0x302c36546a58f0e 0x302e21c849a8fb7 0x332e27a81270a4d))))) (q (q (q (q (w 0x2b6e17689f315b5 0x292c666c4770cd1 0x2134667c4bb0c12 0x234446b88cf1902) (w 0x12ec57e4cd1950e 0x33466688aba95fb 0x2f745f88689196d 0x184c5144cd38c12)) (q (w 0x2d1a66ac4130982 0x13d42934b478982 0x1e8c669884c99af 0x334454388d11576) (w 0x8dc3384cd391c2 0x224c01485fc99b3 0x31745cb84f50d1a 0x233c20f89fd1432))) (q (q (w 0x155c3fa840d11ae 0x234455d8407081a 0x236c66986c3150e 0x25142504a198f46) (w 0x21344a2c41f1496 0x23443d186e51432 0x1f6c1924a19950e 0x21c409688c7068e)) (q (w 0x107c5cb810d13aa 0x1b9446488d3109a 0x276c54388d10dce 0x209c27587430ece) (w 0x152420987b70f62 0x129425d84c10b72 0x235446b88cf1432 0x2a1c4688abb0f46)))) (q (q (q (w 0x1bda2dcc52d19a6 0x13ac57e47db98c2 0x235c4678bf10f7e 0x286620b8a169193) (w 0x2a1c46888c91099 0x1f9e23b87e69193 0x28a262ec30705e1 0x1f9c5a64ccd999a)) (q (w 0x334e22584a28fcf 0x28a266dc60d16fd 0x101c3728a170872 0x10ec0cd4cdd8982) (w 0x232266fc15b0ac6 0x16e655d87a30b72 0x33523d1c47516b1 0x182465b48c98976))) (q (q (w 0x338624c857296b3 0x12944f24ce38a56 0x17f42ff8bed0d8a 0x192c46c841f196e) (w 0x236c65c88e10d32 0x238c2bd88d30ba2 0x237c46788d50b72 0x27d24f2ca8711a2)) (q (w 0x107c65b85fd0c1a 0x32e447087f513eb 0x236c54388d113ca 0x233c46a85d11576) (w 0x12ec2608ad093cb 0x2d644fa88e095a3 0xe7416d8b1293eb 0x234c37289e497db))))))) (q (q (q (q (q (q (w 0x23542dc88e30af6 0x32e610d8bda93cb 0x339610d84230bf5 0x2e5c673c50509ed) (w 0x128402e8893004e 0x1efe20f8a4b0f7e 0x107c29480e117e1 0x33ae11885fa99d3)) (q (w 0x63c10e80db17c9 0x1efc23c8029081a 0x8d452584a1128a 0x233c2e885f50bfa) (w 0x14245424ced883e 0x12ec33084130e12 0x30ec11a8ca119da 0x17442fe85f516b2))) (q (q (w 0x15d446b88cf1576 0x234c2be884f13ca 0x234420f88d50b72 0x3745cb45b9950e) (w 0x11cc2314a8581ca 0x250c25180611943 0x12942df87b70e86 0x16e40a58a850f7e)) (q (w 0x2a1c46888d5083e 0xcb436c45b9909a 0x8d4016821d0f7f 0x30dc294850913ee) (w 0x318c2fe85f513ea 0x14b446b841f17e2 0x16e446d85d10fea 0x235454388d1119e)))) (q (q (q (w 0x17d422189f68b73 0x18441b686da8feb 0x235620c8c8286db 0x27924a1c2310439) (w 0x104a2dcc5b90dc2 0x1b7c2dc49f588fa 0x11dc52545b993ca 0x320e2ff8cb693cb)) (q (w 0x237a676c1c30b71 0x1a6452a4c6998d2 0x300c4f288d894ab 0xd3c46d8abb0c96) (w 0x5fc2a18b4f11c2 0x2a1c46885b9193a 0x209c29688cf11ae 0x17240e281bf1196))) (q (q (w 0x23442dc8c9d02fe 0x236646788d7150e 0x6b420b89f91501 0x23642d186330b86) (w 0x23442dc8c9d02fe 0x33b446788d7150e 0x101c2e889f68b87 0x2a1c46889cb083e)) (q (w 0x2e5a46cc8cf11ae 0x137c05d8b9b0342 0x1744617866f0bfa 0x128424d84770fce) (w 0x236c20f884c91b7 0x2d3c470869911b2 0x32740bf85430a82 0x235c54388d10b72))))) (q (q (q (q (w 0x234c2c08675119e 0x14b42e1884f11c6 0x11d452589ca909f 0x213c2e485c30b66) (w 0x233c46b8c9d02fe 0x234e54388d10b72 0x234c3348cb51699 0x11d45e584071496)) (q (w 0x213c2e485c30b66 0x233c46b8c9d02fe 0x213e2dc8a8711a2 0x2132469ca41070d) (w 0x5fc5a784591496 0x2a1c46885b9193a 0x213642788cf11ae 0x105c24d85670a45))) (q (q (w 0x2a1c4688c9d02fe 0x164c31988cf11ae 0x21342e485938b72 0x233c46b8c9d02fe) (w 0x16e44278a8711a2 0x16cc2a085c8909b 0x2a1c4688c9d02fe 0x101c2e188cf11ae)) (q (w 0x16e442688df0006 0x16e44268c688b87 0x17242c985c2909b 0x235c64e817f109a) (w 0x16e454388d1119e 0x170e1a78c028b27 0x2ec5cd81b91196 0x107c41384a10bfa)))) (q (q (q (w 0x5fc337852d0a8a 0x2d3446788d7193a 0x5fc31986370ba2 0x164c46788d7193a) (w 0x238454388d10b72 0x10dc50b463399a2 0x5fc55d8633080e 0x2a1c46885b9193a)) (q (w 0x2932319c8cf11ae 0x5fc31985c9198a 0x234446788d7193a 0x18ce2c985b9150e) (w 0x18cc00184071431 0x233c46b8c9d02fe 0x1b842dc8a8711a2 0x1acc36c45938b26))) (q (q (w 0x18ce31b8c808b73 0x1b5a413c1130f41 0xb1c6098c070d66 0x44c5bc484d8582) (w 0x22fe45f8bfa909f 0x19a2467c7670649 0x17f246bc4130902 0x18242fa48d99736)) (q (w 0x238625c855091b7 0x1b6a4f2c6e516b5 0x1b343344a4186d2 0x304e28786be950f) (w 0xc5436b4c2f8dae 0x31362c58c4c98d3 0x158223cc47900e9 0x3840f04c9d82a6)))))) (q (q (q (q (q (w 0x10842944cd1805a 0x33be32688ec99db 0x15ec6514cf191f2 0x33ce2a285289947) (w 0x29425d6c58b1759 0x23fa67ac3a90b16 0x28e46474cf7869e 0xea44804cf98af6)) (q (w 0x128c25e846299f7 0x33fe1d186f699fb 0x1084294850513f9 0x2e9c6474d0196a6) (w 0xf861a783e09a07 0x313e29b834f189d 0x34161a583a507b5 0xe941ed83010de9))) (q (q (w 0xe745788c8e8603 0x168c2cf8412874b 0x314a684c5c91a0f 0xd241ed4c538afa) (w 0x3c44a4349872e 0x2142685c8f50026 0x1a6433d4cfb99f6 0x17d436f85d08cf7)) (q (w 0x23e432588f711d6 0x250a686c4370886 0x28a24a1c029051a 0x10f422184071a1a) (w 0x343647c864311f6 0x17ea687c64b11f1 0x190c47d86711286 0x128447c864b11ee)))) (q (q (q (w 0x344647c864d11da 0x63c42883a31899 0x239434c827704ea 0x1ba42b889010fca) (w 0x285c28685110dc2 0x250c33784770826 0x343429688f50bfa 0x193447684a10936)) (q (w 0x23ec688860911fe 0x23e432588f70c86 0x23c447585d111fa 0x345615d82929a27) (w 0x250c3378477169d 0x23ac2e88d130bfa 0x23dc32188fb11ea 0x23b4250849b0c96))) (q (q (w 0x285a689c8f90c9a 0xe9268bc40d0dca 0xa6c601834d180a 0x23940ad8b750cde) (w 0xbe436f86e71202 0xac415d8d0b11ce 0x116423b88ef0cde 0x344c33a8d170826)) (q (w 0x3444304860d11fe 0x2944398895018e 0x128402e80790e1e 0x23cc47a88eb0936) (w 0x193c4638d0d0a5a 0x192c47b864311f6 0x23ce47c864d11da 0xa5a602c0091a15))))) (q (q (q (q (w 0x56c5c940918122 0x342e1ce8bfe9727 0x2e5a688c2bd0529 0x18c2314d13821a) (w 0x1e433384a3052a 0x23942e88a0b0bea 0x231c47586e30dbe 0x12ec32588f70c9e)) (q (w 0x16fc3db87430ab2 0x23ec26288f10a5a 0x23e432688ed0c86 0x1b1268bc8f3094a) (w 0x182447f8d198d32 0x23f42e885f50bfe 0x23dc32188fb11d6 0x334a68dc8f90c96))) (q (q (w 0x23945058be300f2 0x19344768d1b0dce 0x199c14b4cd391f2 0xa5268fc5ef1a3b) (w 0x15ec6694d218562 0x1ec44ed8d171202 0x1edc3a187ad0f3e 0x131447884a50b7e)) (q (w 0x23b4479864311f6 0x334e29688f90c9a 0x23fc3bf839507c1 0x320447387b7031e) (w 0xaec2df882903ae 0x69414a813f0536 0x118c030806300ae 0x334c439870f16c2)))) (q (q (q (w 0x271c252852d0ab2 0x23c4264864f118e 0x12ec2098511098a 0x1934476864311f6) (w 0x23d468688f311f2 0x1b8448043e191d6 0x1ec44ed86e51a36 0x1314478852d0b7e)) (q (w 0x23b41f088ef094a 0x23e432188fb0c9a 0x27c25143e191e6 0x334e20f88f691e7) (w 0x343658b82230531 0x334a2e5c5cb0c55 0x1bca315c8f90c96 0x2bac14c4cd38c42))) (q (q (w 0x18ac1f04d17852e 0x18ae10785f687c3 0x12821f0c3e119e1 0x28fc2af4d1b814e) (w 0x301647a8c04947f 0xa4a691c2350445 0x54c5644d25841e 0x34a60a781969a4f)) (q (w 0xe8c5648aff1659 0x108404984a095ff 0x271c02c85729a57 0x34b622e849b0946) (w 0x2d6e5ad8c9f1675 0x14a264fc30b05e5 0x2ba2697c52319a2 0x17d42fe85ff0402))))))))) (q (q (q (q (q (q (q (q (w 0x7cc1588aaa95d3 0x126c5a38a229a63 0x34ce23984d89447 0x14a252cca5907bd) (w 0x37c0f24d3599ce 0x88c0f982589a6f 0x343402f8d171a1a 0x328665084a09a73)) (q (w 0xd4c0a44d3b96c2 0x17c68b41018202 0x27ec2944d3d8532 0x2d4c5b089fb8942) (w 0x10dc2134d3f8842 0x350e29585271a83 0x85c19b4d4589e6 0x352623d85729a8f))) (q (q (w 0x352e0f181e10531 0x35361fa83f716c1 0x34fe053812b1a7d 0x2d826a7c2bb03ad) (w 0x8cc0318223083e 0x35460538297052a 0x127c20f80631a19 0xd0452c4d538942)) (q (w 0x4ac09288a894b3 0x17f411a821c9aab 0x180c56e421d8bea 0x35661cd83dc9aaf) (w 0x10845a985050a51 0x2c2e58583849ab7 0x17f26aec4430bf5 0x107c10e4d5f883e)))) (q (q (q (w 0x8cc17a83329ac3 0x358e63b822103ea 0x268a6b2cd350a55 0xb6c1904d679566) (w 0x35ae65b89929ad3 0x2e5a6b6c5db0bba 0x27ee20f8b3913f6 0x146e282851b13f9)) (q (w 0x17ea6b7c2c11961 0x10e42944d71883e 0x1c8c0354d738886 0x1c1c64d406b8e22) (w 0x9b413b80648e0f 0x149c0158d408e47 0xa463b4d418a56 0xac2fe4d759ac6))) (q (q (w 0x1a643634d778052 0x19fa6bdc9db1af3 0x155c2934d7d85a6 0x101c5108a189aff) (w 0xcc40948d369b03 0x2b4c3794d83866e 0x28a421c84a095a7 0x18242fb4d858982)) (q (w 0x7cc1188af29b0f 0xcc4094822103ea 0x14dc38d4af38666 0x12945b9471b8d32) (w 0x36260518ac696e7 0x29326aec4191ab9 0x3b40c244198832 0x184c33440ed82a2))))) (q (q (q (q (w 0x20c044880282a3 0x21f403f880e8107 0xea442f40838106 0x21f40a6885a9b17) (w 0x5344334d8d9212 0x16ea6c7c9171112 0x243d54d918b16 0x226c9c99f001e)) (q (w 0x21ba6cac2b3055a 0x22626cbc2b3055a 0x3666488800f0012 0x240f181e10525) (w 0x30726cdc1ff001e 0x307614a829300b2 0xbca6ccc0131b31 0x366a6cec3930dce))) (q (q (w 0x141c27b4d9b8026 0x3c3c5456b8ad6 0x220c00988830012 0x160460d8b2c9b3f) (w 0x2b4c3634da18752 0x3c009889c95a7 0x30726d1c9290012 0x28444e4da58562)) (q (w 0x19c423e87e49b4f 0xe341494da98cd6 0x369e04d8da69b57 0xa5c12880a103c5) (w 0x1b226d6c2b10526 0x8cc14949e393c6 0x18e46984daf846e 0x12b425a896a9b63)))) (q (q (q (w 0x15ec2be886c9b67 0x36de28285569b6b 0x36e643585371041 0x36ee4bf85371069) (w 0x19c26decd730c31 0x306c5ff4dbf85b2 0x37062b986ea9837 0x125c295446188c2)) (q (w 0x24342be88529b87 0x4ac05081a49b8b 0x372634c89e29b8f 0xce26e5c12d14d9) (w 0x1b4c65b4dcd842a 0x13b42094dcf99d2 0x374e01581a49ba3 0x34dc6eac0ad0349))) (q (q (w 0x374e0958dd29baf 0x101c20684f71afd 0x21742c589809aff 0x2c8c4b64db59b6a) (w 0x16b628685ac9647 0x36726b2c6e71ac9 0xa626ecc39301be 0x10242d94ddb8722)) (q (w 0x36d45604ddd880e 0x149c5d781309583 0x378610c82969bbf 0x17442fb4de39aee) (w 0x134c2094de58dce 0xb414b44cd899a 0x379e69b84d3804e 0x37a615b82b11b3d)))))) (q (q (q (q (q (w 0x192c2c982171109 0x110c5f04deb8c9e 0x1b6a6f6c6d70db2 0x1afc287840917c2) (w 0x103426c4def9bda 0x37ce14483309be3 0x36bc14b805b04b1 0x37d611b823303e6)) (q (w 0x31926fbc3b507d5 0x3196204840105b2 0xa4a6fcc6090cd5 0x192c4434dfb8bde) (w 0xb642e44dfd910a 0x220c43d86329bff 0x17dc32588849c03 0x1b6c44385d10466))) (q (q (w 0x2dac355861510f6 0x380e3588b6a8d57 0x2f365268bcd0e11 0x367c3598bdd1bf9) (w 0x18246fe46ab8d56 0x381e18686d69c0b 0x220c4e38e010cd1 0x380670286ab10f6)) (q (w 0x21c4704c64f110d 0x19aa705cde910e3 0x220c43d8e0b0c66 0x1c22705ce050d56) (w 0x18cc703c6b31c0e 0x1aac7028e011c16 0x158a319c88310f6 0x135420946ab88a2)))) (q (q (q (w 0x275e14d89d69c03 0x109a702c50902fd 0x382e27b8c37000e 0x8f4706c4430c35) (w 0x18442fb4e0f8da6 0x384e32488889c23 0x127a70ac0610305 0xf3a70bc4c70132)) (q (w 0x2ee21e6c3cd03f2 0x3114304866f15fa 0x21ec35686851516 0x1b3413782751106) (w 0x38661ad8cb0879f 0x386e61983c90e11 0x186a70ec35b0661 0x9d45554e1f887e))) (q (q (w 0x39c17a4e2183f6 0xa52345c30b0d16 0x388e21f86170cce 0x136e204840d09b5) (w 0x38960b6817103c1 0xccc713c68b0a4d 0xcc2714c35b17ee 0x49c3c54e2b8616)) (q (w 0x148c21c8bb89c5b 0x38c600781e09c5f 0x38ce15683c307d5 0xbd271ac05b0525) (w 0x38de19b833101be 0xa5a6a9c09f1aa5 0x135c0414e359c6a 0xe2c1984e39898a))))) (q (q (q (q (w 0x8d414b4e3b9c6e 0x4946a54e3d8472 0x36162038d849c7f 0x390620384631391) (w 0x1b6a721c6151b51 0x2ad2722c5230872 0x26c5504ab58246 0x39263aa87929c8f)) (q (w 0x392e16c84cd059d 0x3ac16986970631 0x1fcc0c283850dea 0x39361d187330ed6) (w 0x1742523c39b148d 0x9cc3e745d187f6 0x33461fc8cd08f9f 0x15aa383c5130e0d))) (q (q (w 0x15c23c456b81ca 0x19062ef864088f3 0x33025f0c5dd17c1 0xfe43d14cc18132) (w 0x21be009886e8f47 0x37326d8c1fb1b61 0x10f43184dcd825e 0x321e2058c868c63)) (q (w 0x2c82722c5471c89 0x104465e4b2187e2 0x31e60038c78997b 0x3542352c5d90d49) (w 0x146a94d51800a 0x146e1fc851a9aa7 0x386a6f6cab31bd9 0x7cc7214e1b83f6)))) (q (q (q (w 0x2e360fd8b8c9c87 0x3402696c0111a59 0x17544594d018016 0x2bc00280b09167) (w 0x2c60ff886e815f 0x3592437c5471989 0x1b844f24d658dd2 0x34c60fd8d3093cb)) (q (w 0x34ea426c2bb1099 0xaa46d04d3b814e 0x18fe136863e9b43 0x22e38887250115) (w 0x30b2388c9111b31 0x85463b4725804e 0x30360028c0c985b 0x348a6ccc37707d5))) (q (q (w 0xfaa727c0310be2 0x366c728c351077e 0x25c4256881e9ca7 0x2004256885a9cab) (w 0x396613682589caf 0x38d472c4e5b80c6 0xd441f54e5d8526 0xd5c1a88d9a9cbf)) (q (w 0x398e20387e49cc3 0x2272732c4511715 0x2dc2733c011002a 0xd446034e698246) (w 0x1c1104e6b86ae 0xc1c71d8e6d85ea 0x17742ef866a9cdf 0x39ce21385289ce3))))))) (q (q (q (q (q (q (w 0x2aaa73ac5bf1101 0xcda73bc2170416 0x398c30c4e79804e 0x39ee10b8dec9cc7) (w 0x48c73ec2ef0671 0x7ba6d3cda71cff 0xb9c1778da304a2 0x7fc0f04e679cce)) (q (w 0x39ec19b4e81801e 0x3a1602f8c1c9d07 0x186e2fb8c510c35 0x4a743c12703c5) (w 0x17442fa4e699cd2 0x3a2e30486d69d13 0x3a366c1821503c1 0x3a3e09181291a95))) (q (q (w 0x12be40984af12c1 0x3a46052809f0f15 0xcc2749c0a50e19 0xc2c1994e9585ca) (w 0x150c6144e978dae 0x3a6e09088229d33 0x3c74ec0131a95 0xab415981ff1b2a)) (q (w 0x3c00987c69b2b 0x317a74fc9a30012 0x3a347478a750246 0x351a62fcd4d014e) (w 0x4b45394ea1825a 0x3a9604d8a129d47 0x5ea753c5090a4d 0x374098417b81ba)))) (q (q (q (w 0x3aae1ca8a769d53 0x3ab626484c503a1 0x3abe14b87cd0941 0x3ac61d883af1b35) (w 0x2c6a759c2c11c31 0x4841994b1b858e 0x3ade26f8e2e9d6b 0x319e659823118cd)) (q (w 0x32ce15c80ab1b29 0x24007801303cd 0xb8c0584eb98bb6 0x3af600981e09d77) (w 0x32c275fc1ff001e 0x142435f4ec1855a 0x26f434c89b89d87 0x21ac2c0897e9d8b))) (q (q (w 0x21a42c0897c9d8f 0x3b2e1058eb09d93 0x3b3628585090631 0x302a767c459169d) (w 0x34ba605c617087e 0xc42504ed19c9e 0xedc17183929da7 0xecc0b183929dab)) (q (w 0x3b6609383329daf 0xb41088ebb0665 0x3b6e28f85fc8423 0x14ac53984371681) (w 0x37347164b418a4e 0x39e60148e789c5b 0x3b7617682e30d7d 0x3b5276fc2150531))))) (q (q (q (q (w 0x13dc7224ee182ce 0xbac76c4ee396b6 0xe4c06e83329dcb 0x398c6d44ee785d6) (w 0x3ba610b83309cc7 0xccc19b82131d75 0x16ec51b8bfe9dd7 0x3bb66178c28946f)) (q (w 0x18346fe4eef8c2a 0x18b42528c709de3 0xb1c778866b0ce2 0xebc6cf83951516) (w 0x223c440858b0762 0xed61d98849076a 0x1b6a638c1751839 0x3bce36b8ef19826))) (q (q (w 0x1b5a77ac3690c22 0xb6c1914ef786d2 0x3bdc1b18eb89df3 0x29c7574ef78dae) (w 0x3c00480169d5f 0x78a77dc9970026 0x229a77ec0130012 0x2594009800f0012)) (q (w 0x3c0632780169dff 0x193c4d348939126 0x3c162c98f038ca6 0x282c783c14d10b9) (w 0x18247824f09832e 0x31d2785ca770dae 0x193c6034f0d8c12 0x3c2c3598efb0582)))) (q (q (q (w 0xfac1608bb714ee 0x193c68a8c06976f 0x240f081e31df6 0x1b0c6b38013001e) (w 0x2edc1df83c303fe 0x1b5c3828b7e9a2b 0x1c1668a8bb70c2a 0x2ede4b0845112e5)) (q (w 0x1c1268ac15b1e0d 0xfd42914f0787ca 0x1b4c5e68f0b87f2 0x3c3e2ee86cf0c26) (w 0x3c1c78783e90cd5 0xfa46df4f078e0a 0x18dc2a886d50d62 0x3c1c31c81ff0bbe))) (q (q (w 0x3c3e382836306d2 0x1b3c30983e51799 0x18dc0ff85511e1e 0xd8c78385df0c72) (w 0x1e3a5e6c70506d2 0x4c00486090c96 0x18e477d85df001e 0x3c1e382836906c6)) (q (w 0xa4a787c4510f41 0x78c0f08c07109a 0x4c0ff800f0012 0xda41b185df0c72) (w 0x3bec3278f070e0a 0x1c141b483630c72 0x3c1e329878e909b 0x24788c6531325)))))) (q (q (q (q (q (w 0x1c141b483631e0e 0x3c4c788800e9e27 0x3c4e382836306d2 0xd8c7898f110025) (w 0x9ec786870506d2 0xd8c1b48eb906b6 0x39c46cd4f118e0a 0xd8c7888c070576)) (q (w 0x742788c70506d2 0xa5c05e84d9014e 0x1c00a82231c36 0x3c561118e349e27) (w 0x3c667858f1783de 0x3c6e10082410525 0x2c2098507175d 0x11ec62281fb1e32))) (q (q (w 0x164c23d8f130cde 0x1b3c30486d30e12 0xd6c3358c450cde 0x2f34382836906d6) (w 0x213478883c30582 0x2ebe3048f028e0b 0x213478882c10cd6 0x193c77d47058e0a)) (q (w 0xb041888c07109b 0x2dfc33587090576 0x174463a8f02979b 0xd444264c078b26) (w 0x22a2603c593180e 0x243dc88ab0afa 0x25e2788c00f0026 0x244554f138c9e)))) (q (q (q (w 0x301a78cc00f0026 0x3c0a78ec2370576 0x164c60382330bee 0x56c6574c078ba2) (w 0x23b465b88f69e3f 0x35a447c864d0c96 0x3c862df87b70ece 0x192c4848cb71225)) (q (w 0xcec79089150c9a 0x25b465b89aa9e43 0x3c844d9864d0c96 0x32dc41e4f218ba2) (w 0x20fc326864b1066 0x2742791c5d10a6e 0x1934325896f196e 0x17447908f23136a))) (q (q (w 0x19344b04f218402 0x96414a4f23996e 0x88a792c0050052 0x3c844c38f251e46) (w 0x37d472e8d9b06c2 0x177c2e88c071cc2 0x54c0ad8848980f 0x35a452f8cae9e43)) (q (w 0x24244b68f239e42 0x2a44326883311da 0x3ca6326895e9e4f 0x53c4294f279e4e) (w 0x25e479188869e57 0x26cc48a883f11f2 0x17442fb82011e4e 0x3c941114f238676))))) (q (q (q (q (w 0x3c1210fc233043e 0x1314791821f1cba 0xd444268e6a843f 0x87c7308357109b) (w 0x301c0e581b9038a 0x18e478e8671094a 0x1b8c3828bcd0bbe 0x19aa10fc6df0dc2)) (q (w 0x301e1f18bcd8e06 0x2132730c9831e31 0x19ac16082bb16fe 0x2136603821f0e02) (w 0x3c00980090f1d 0x31d47824e6b9326 0x2dfc33582bb109a 0x1744603821f0e02))) (q (q (w 0x2f341f5421f8dbe 0x4c6c9421f843e 0x3c0c65b8968909b 0x1b7c2e886550c9e) (w 0x87e10f82bb0b26 0x24525bfc12d0665 0x193c4d94bcd8c9e 0x364e32789b4980f)) (q (w 0x60a78cc4c90ce1 0x32ba78ec011002a 0x143c50e4f23829a 0x3cb614f83dc9e4f) (w 0xf6a797c10d1681 0x47c0f14f318682 0x18445204f338236 0xd941aa81309e6b)))) (q (q (q (w 0x2a7a79bc00d000a 0x31f279cc29d00fe 0x2e401e4c7d8d2e 0x177436a40b98882) (w 0xa844974f3b8bc2 0x286c49642a19656 0x2e9c50d4f3d936e 0x19543278968974f)) (q (w 0x391c55a8e8c9e7f 0x3a3604a8d10956b 0x158a5abc1f916ad 0x3c409c48d391a6) (w 0x56c03f81968273 0x1f263e486349e83 0x3d0e2c385830f19 0x38da254c5330951))) (q (q (w 0x8645ed4f458cea 0x3d1e086819497b7 0x2a82049c093158d 0x27c14a4aa1811a) (w 0x3d2622e8cd0958f 0x1c2a7a5c45d093d 0x154c36c4f4d82ae 0x38461078e109e9f)) (q (w 0xf723e2c7470f89 0x36a2572c6f715ca 0x19ba7a8cdf904da 0x18942b14f5389ae) (w 0x304416c46258dee 0x3d5603c82969823 0x8ea7abc2010525 0x290c0cd4f59898a)))))))) (q (q (q (q (q (q (q (w 0x1abc1b186d89eb7 0x3d7e08b870a9ebb 0x1e0a7b0c29b07b9 0x140c064801d0856) (w 0x16f437a846f0086 0x6140cb81950b76 0x1c743ce87f1030e 0xe143b787690e6a)) (q (w 0x10e1d1814d0b16 0x3260ad857b18b5 0x11be183830514ed 0x110622384410ce1) (w 0x348a7b1c43b170d 0x5fc2e44f658052 0x3da62be8c9c9ecf 0x36fa354c4fb0d51))) (q (q (w 0x1da458c4f6b8c26 0x1d0c5fa4f6d8eee 0x2adc24084129edf 0x1d0c5054f718cde) (w 0x3dd61658f189ee7 0x3d7a7a6c1551e99 0x80c01b4f5f822a 0xde1218247040e)) (q (w 0x2bf2101c57b0de9 0x1aa434042078d62 0x1f7410482478cfa 0x1c4c38c874b0d53) (w 0x1aa63dd86a89eef 0x19c23ddc50d1ee1 0x18ec63f4f71898a 0x380263fc66f0ce2)))) (q (q (q (w 0x3de663f8e01899e 0x307c7bdc2490705 0x13f435281e905fa 0x1fcc37b86f508da) (w 0x1ddc3bc842b0ed2 0xe741ee8cf91946 0x34c61f41e98af6 0x379a27ec3870706)) (q (w 0x85c6a383311c6a 0x37b41858dee9bcf 0x275450383849efb 0xf743bb87390ed2) (w 0x9641494a0782b6 0x8f45eb4f7f9c6a 0xc1c186833097af 0x3e0e0448a0a9f03))) (q (q (w 0x3d027c2c20b1c6d 0x1aa7c3c57b16da 0x444238804504ca 0x61c1c386f7021e) (w 0x1cdc38f87f3172a 0xe8c3db87af0e86 0xaec5e3406b829a 0x269a088c35b0c12)) (q (w 0x25b27c4ca09155a 0x21427c5c9b30c9a 0x1d741704f8d8686 0x3e3e4f685be8ebb) (w 0xa5a7c8c6ef0b75 0x27340cb4f93814a 0x3e5e14b85929f2b 0xa6c03c820104fe))))) (q (q (q (q (w 0x774069875c84ff 0x1d7630a867081a7 0xf7a7ccc0a51bc1 0x27c58b4f9b854a) (w 0x3e7e02a818e9f3b 0x37e27d0c3a910b5 0xa627d1c27504de 0x190c4bd4fa5814a)) (q (w 0x1934321896a9f4f 0x23dc30488fa9f53 0x111e223803c9f57 0x36cc40784ab1031) (w 0x195432989669b67 0x2dbe0a78b6e9f5b 0x257a7d7c6110bf5 0x16ec2df857b095a))) (q (q (w 0x93c15782949f63 0x2bb467b88289f67 0x2bb4598882c9053 0x2cc6326883e95db) (w 0x3c77e4cf79066 0x15f45b74efd83fe 0x21364cf884c96df 0x3ed632a864912d5)) (q (w 0x3ede40e8343100d 0xcc2625c0631895 0x3cfc2c94fb983c2 0x207c2bd88109f77) (w 0x3efe23d84d89f7b 0x26f27e0c6550b25 0x25ea7e1c8670752 0x34a27e2c867029e)))) (q (q (q (w 0x16143c64f639ec6 0x1d0c69445858b12 0xe1c13e83dc8b13 0x1cec39c876b0eee) (w 0x257c0a9885a84fb 0x3f261098e369f8f 0x282c14182850749 0x9f61ce815b04fa)) (q (w 0xa0e2ec85d50d89 0x98a142c6090db5 0x98e37886f508da 0x3f2e1fd83f50be9) (w 0x21a27e6c57b1491 0x3aec5e34fcf8afa 0x1400381829fa3 0x9e61ca82789fa7))) (q (q (w 0x38da7eac6b10db1 0x7947dc4fd7846a 0x2be657c89b49f73 0x3f661a982e71d69) (w 0x1b62623c777188d 0x11444324edd9dba 0x79a7eec85b1fb7 0x1b627efc5cf0436)) (q (w 0x1e3a7f0c3650d5e 0x25aa7f1c011002a 0x21aa7f2c9690c5e 0xd0c4b74f8d9f1a) (w 0xd0c74f4fe791da 0x4c3da4fe9980a 0x36a27f5c00f0012 0x25e27f6c66b04ea)))))) (q (q (q (q (q (w 0x3a2a7f7c9b70af6 0x194c4654ff18d5e 0x193c4964ff39256 0x3fde35786d69feb) (w 0x21525efc24917bd 0x18dc5f94ff98afa 0x3ff613a866a9ff7 0x3bf27ffc647125d)) (q (w 0x5340cb500184ce 0x40162c487a6a007 0x26dc4d887051369 0x21f47a0880ea00f) (w 0x21fc0448f08a013 0x34a2805c90b12be 0x25fa806c57d0fa2 0x26d44e1886b1a4e))) (q (q (w 0x34a4805500f9236 0x245c12489b0a023 0x2474505888ea027 0x40168028bfaa02b) (w 0x42609081091d69 0x405e0fa81f9059d 0x4066484808910e9 0x3c24808d01110a5)) (q (w 0x40767da8592a037 0x208a80fc2c107d5 0x20cc41a882b1f06 0x3c00488a8a043) (w 0xb2c0e850238026 0x266c7f5502587d6 0x20cc29b896e9fd7 0x25d64ba9022a04f)))) (q (q (q (w 0x3e0c811c5371235 0x40866dd90272042 0x12b440e85370ffd 0x1ffe2dd85bd204e) (w 0x270a814c3550b71 0x4042815c8470a6e 0x20aa808c8752032 0x15ec72a5019a046)) (q (w 0x1aa72ac5bf0b76 0x3e0c42d8971114a 0x40aa035c7b70e86 0x395672a87ff0af6) (w 0x19ba811c65510b5 0x224694502d9d5a 0x274a817c86d12e2 0x16ec2de90270956))) (q (q (w 0x3e0471b44ab8b6e 0x25c47f286f6a063 0x15ec5b689d4a067 0x40de6b380b0a06b) (w 0x40e61e083bd12e9 0x40d6484903512bd 0x3e3e0418db31f1d 0x350a81dc50f0a4d)) (q (w 0x40f619b852b0062 0xf441f582c503a1 0x185a162c1f303ea 0xd6c5fb86d70a8e) (w 0x40444ea900aa07f 0x2b0425587b70e86 0x64c80550418b6e 0x1eb43a1879f2036))))) (q (q (q (q (w 0x2b0482084ab0f6e 0x39546dd41938b6e 0x65c39c87ad0b7e 0x52c0e080831b66) (w 0x112c3d05041831e 0x26046dd8fb0a087 0x36ee3ff8e551f7a 0x1dac3d68ba3201d)) (q (w 0x16dc560873b0e72 0x402c0ad8b9e9747 0x2b045d190212022 0x2e7a7d8c1330b6e) (w 0x3a7c2bd815b0a6e 0x25d64ba88c50e22 0x36ea7ded0151301 0x40d24f6c08313da))) (q (q (w 0x1954807c971204e 0x2fda80ac333021a 0x408634286911176 0x40d636b85ef0d29) (w 0x411629186cd0be9 0x411428f85f11851 0xccc70e90350d06 0xcbc76d5035a042)) (q (w 0x41162f8852a9db7 0x2fdc36b8edb1919 0x408481a868f0d0e 0x3b6e0999014991b) (w 0x7040448ba30331 0x43480ac9ed201e 0x3ff41f550358266 0x1c48204ffd8582)))) (q (q (q (w 0x1fc03550418782 0xfc480d90112016 0x64c5d184ab2037 0x2c47fe90411582) (w 0x155c20885110a1a 0x149c536841b0be2 0x1ea481a83370a56 0x3b6c17382ef0d22)) (q (w 0x1b9409985b7191a 0xcb429085fc8327 0x14a42f88a1e8957 0x30ec16085570826) (w 0xce47da8edb83f6 0x13ac34689750956 0x4cc2db83f909be 0x64c1ad83510dca))) (q (q (w 0x405609990148957 0x155c287c50f0d29 0x14ac293841b0be6 0x4cc2db84ab0672) (w 0x64c1ad9015021a 0x27ac6dd44ab8dca 0x63c0e0814b0106 0x16ea4f5c3c100e2)) (q (w 0x2b045d18fb12036 0x144428680b113d6 0x155c2ee8a6d0a5a 0x31442fb87a90a4e) (w 0xbbc34786910652 0xd6c80a810d0956 0x4cc2db819306a2 0x1ac48341938dca))))))) (q (q (q (q (q (q (w 0x2cc7bc83ed127a 0xf0456081d10b76 0xb04296853d07d6 0x1a1c81b8bf7207e) (w 0xd6c5598bc705ce 0x4cc2db827b0d86 0x40f2255c1930dca 0x2f1c3489015021a)) (q (w 0x12ac0c986e504f6 0xfa455b8fb493d7 0x2d2459f84eb0aae 0x16dc13d833916ca) (w 0x405408681930266 0x406e37284ab13d6 0x404480583f100d5 0x63c3a18ac11f62))) (q (q (w 0x2cc13b82750f6e 0x129426c8aab0b7e 0x3ed42db87ed0582 0x1034288850d0162) (w 0x14b47e985570822 0x14ac2938d43083a 0x4054086901b0d22 0x64c25589eb06a2)) (q (w 0x1ae37281330b6e 0x323416281c113d9 0x16dc1098337021a 0x1a2c36b419386ae) (w 0xccc19b903d046a 0x12ae1638e42883b 0x109c291852d1f1e 0x43409790211c8a)))) (q (q (q (w 0x16dc16281c1083a 0xb1220ec19306ae 0x1a4481e468b8382 0x1a2c4f6810d0666) (w 0x1ac1ab8193083a 0x1ae37281330b6e 0x35429885351641 0x1eb45ef85610b76)) (q (w 0x1ce4233876b14f6 0x27543d080c90e76 0x205a0c9c15b0af6 0x1fc408880917be) (w 0xf0413a902c883b 0x1a1c81f82c118de 0x32345e382e70162 0xc624f5c27b1566))) (q (q (w 0xfec3418afd0206 0xef41f58667196e 0x199c75c8cb68d07 0x32438849ed8582) (w 0xfac1e09039118a 0x1a0e252868313da 0x128c40890431011 0x2e8c0cc807900fe)) (q (w 0x2fc2388c5b71582 0x2b0c65b89e10d1a 0x35b438886831c3e 0xcc42f1841f1736) (w 0x4cc2db827b178e 0x3c0a341c06b0dca 0x27b6197868f1abe 0x4cc03589eb0d06))))) (q (q (q (q (w 0x11dc3374683821a 0x2e8e4a28a4b13d7 0x3a025efc4c90596 0x2f7c55d4e81877a) (w 0x1a0c4f6827b178e 0x2e5a341c6e500d6 0x1a445a949ed8d22 0xccc19b89ed0442)) (q (w 0x402e3fa85289f63 0x1ac13d86831f61 0x3ec60a5818e8d07 0x12941e08071171e) (w 0x2a0438885110a1a 0x383c6ae8bdf0aae 0x79c75c8bf10a5a 0x107c6af85fb0d1a))) (q (q (w 0xd4409985b704f6 0x4bc341832d06b6 0x1b94035810d024e 0x25d40fd8afc80e3) (w 0x1c461fc84df09d6 0x3c0a4bac47b0b55 0x2e6c19c407180e2 0x27b420f8bdf0e22)) (q (w 0x1c445cd49ed972e 0xce45b28b530842 0x1c7c20e81968e23 0x1c8c3db814b0e86) (w 0x125c2498aab0b7e 0x2c451482c1094a 0x29b42ab8411081a 0x14ac2938b530a5a)))) (q (q (q (w 0x1c4416982ef0d22 0x33744f68dbd1eea 0x1ac09985b704f6 0x1a0c1a8835b00e2) (w 0x9ec55d40718dca 0x942228528883b 0x1b40624025807e 0x965368025011e)) (q (w 0x2aea036c0710839 0x22a2038c27b0956 0x5c44c8a490326 0x32440f41938f12) (w 0x66403f88111012 0x14b42df87b70e86 0x1f9c25284930a46 0x2a042968bee8957))) (q (q (w 0x15ec48546838a46 0x1c467f78f7b123a 0x1c442dd86f72055 0x1a0c24b866f0c5a) (w 0x1ce43b587f30f5a 0x19403c81990e76 0x2f4416986910956 0x6340c482350c1a)) (q (w 0x33741f58da9072a 0x1a2c16281f7058e 0x7cc12a85b706ae 0x56c404418984f6) (w 0x6640ca807f1022 0x64c0c4841c831b 0x434097812700e2 0x1b403586e50cea)))))) (q (q (q (q (q (w 0x36a420e406b8266 0x1ac19b82350462 0x1ae036835703e6 0x79a036c40d0aad) (w 0x1aa038c127025e 0xef472f406b8dce 0x6260fc82cf03a2 0x182446d851f1851)) (q (w 0x40b41e08e808327 0x2a04333866107d6 0x49c20f8cb71ada 0x1ac2e8813304f6) (w 0x126a162c5e3005a 0x17c413a87e508b2 0xb2c7ba866f07d6 0x1bac79f82c50992))) (q (q (w 0xcc45e3841d00d6 0x17446af44ab84f6 0x1a2e79f8f030d07 0x12ae255832d00d6) (w 0x2742388c6431369 0x5a42b947238ca6 0x1ac197868a93db 0x39c29544ab8956)) (q (w 0x62477682f50be2 0xcdc1998ab31efa 0x3a5c776468b86b6 0x30c2434bd186b6) (w 0x7e4183863d18de 0x320417a8a6d00de 0x14a4073856f0ad2 0xd6c1998a730a56)))) (q (q (q (w 0x1a2c10d85f10dd6 0xcdc5e88baf1efa 0x9ec1ad8ab30666 0x39c5cb406f8b6e) (w 0x292c3338cb6890f 0x15be10d8a6d08ba 0x15bc1108d751a01 0x7f418382e51cbe)) (q (w 0x8822b7c5d104f6 0xbd400384f3172e 0xcdc13d86eb0ade 0x1ac2558f3f0666) (w 0x14a42828afc8d17 0x2e5c20f8d6d1736 0x11825d7ca730bc6 0x15ca230c5d11abe))) (q (q (w 0x36f433886eb0926 0x2c416084611a86 0x155c2868411081a 0x39c2958527086e) (w 0xce4003800d01c6 0x17c4338446198ee 0x9ec5d78f3e9abb 0x2e5c27980249d03)) (q (w 0x193c79f8efb0992 0x86c3758e810596 0x16dc099835108c2 0x12ac037868b1e06) (w 0x402a012c13300d6 0x2aea037c41f1ada 0x292a012c27b004a 0x387c5f88c631e92))))) (q (q (q (q (w 0x35b465b87f513ee 0x12ae30d85e3083e 0x358a037c5e300dd 0x1a2e63b8d751da6) (w 0x36a24fbc1f51f91 0x7cc0fa8e37046a 0x941ab82c700d6 0x1ac13d89f71396)) (q (w 0xb12012c02506ae 0x2ebc19b42c5865a 0x2f7c1628bae9d03 0x17443748f3f1abe) (w 0xb16012806b04f6 0xd6c5598eb31fa1 0xb161628f029da7 0x22442d814f12bd))) (q (q (w 0x1edc3a18199032a 0x7043748ac10b76 0x3d262db810d1f1e 0xcdc2f882eb1ac9) (w 0x3dd61ad8bd10666 0x41c23d847f1f61 0x2b0c26e83b3171e 0x6245cd81d1094a)) (q (w 0x309c20941898b6e 0x128c25e83f71902 0x1d0c0cc80790942 0x70456085bb0f6e) (w 0x107c6af81270312 0x4347a488d50dd2 0xd6c55985d11eea 0x3ed20c4c5b704f6)))) (q (q (q (w 0x17742fa44bd858a 0x3d262e884aa984f 0x12f47a485d100dd 0x9403581330312) (w 0x9ec4e54189858a 0x38ea0c4c2c50312 0xb1c1f581f50426 0x7d47774f7586ae)) (q (w 0x8d471d4eef86ae 0xecc0e88f3f1e32 0x7d42db82c707d6 0x940c4841d06ae) (w 0x30da0c4c13300d6 0x1ba420f8bf10a12 0x14a278cc35b0db2 0x3c647a48f7b883e))) (q (q (w 0x14b4012806b097a 0xb144e582c50312 0x3bbc391402584f6 0x1ac09985b71eea) (w 0x26ea035c0250312 0x272c2968f350c92 0x62429b802500d6 0xf0c80f402584f6)) (q (w 0x15d45be870880d7 0x1ce44ed87ad0b76 0x704331818d0e7a 0x1b842db902507d6) (w 0x3af20c4c21f0bfe 0x63600781ff0012 0x364c0c483bf1c76 0x17747ba870500d6)))))))))) (q (q (q (q (q (w 0x357c79f4189843e 0x17440868189065a 0x2f7c5d741898dbe 0x1b840c48f3f1abe) (w 0x62636f85d104f6 0xc2c3848663043d 0x3c0a162c3bf1cbe 0x1b8c09980250312)) (q (w 0x1c146c94189804a 0x9601281890a6e 0x149c29584370aad 0x2f1c11883ea8313) (w 0xfdc4fe44bd8662 0x27f620f8b390e47 0x242a012c0250839 0x3a9c35e4b7d9b8a))) (q (q (w 0xd6c6464baf9622 0x37163068da8991b 0x285a71dc1f3058e 0x947044ea788ee) (w 0x3af634b8708804b 0x128a78cceef1da5 0x147c5e847238e46 0x3cd646d86091852)) (q (w 0x2dc27a4c64f107d 0x182461441198232 0x3ad4348852696e3 0x947a44f8f8242) (w 0x2acc6f78e36804b 0x2f1c7368e369bdf 0x2e544ea885c9cdb 0xcc40978d369f63)))) (q (q (q (w 0x71c0908e809f93 0xd6413d8abb1e7e 0x8e42fb4025804a 0x947814e818426) (w 0x3f462858148804b 0x1a4405884110311 0x402e096833305ce 0xcdc7fe86912089)) (q (w 0x3234096900b0666 0x404601285b71c76 0x40f429e8a731191 0x1a443378bf7025a) (w 0xb0463782750d0e 0xb9c3618ab3206e 0x404413d81ab15e6 0x60450948c9804a))) (q (q (w 0x13c411080051cf2 0x15fc096903d066e 0x18647fe900a8aff 0x9ec464857f19ba) (w 0x9480881ab0b6e 0x23260f98af48aff 0x6ac57982e70afe 0x15fe012827b2022)) (q (w 0x3ee2579c5d11e69 0xbd257ac3f708ba 0x3dd45cb856f09e6 0x4b419983371e7e) (w 0x3c0c2bf80250dd6 0x15fe596897a8adf 0x15be13d856f1575 0x33767dc821b1b05))))) (q (q (q (q (w 0x15be01281b10add 0x35da6c1c1ab0049 0x4b40124f358d1e 0x6242f9850ea017) (w 0x13d466583390a56 0xd642db8a6d05de 0x143e805856f06b6 0x88419c82ef14d9)) (q (w 0x15bc1ab827b0a1e 0x19544b84221a016 0x1ebc3f9902319fe 0x17bc2068eda8a1f) (w 0x19bc622866b09b2 0x4046560850f0c5a 0x62280ac09d13f5 0x311434884d9081a))) (q (q (w 0x404431683390cde 0xfa41ad83590a1e 0x2f34808c6e51582 0x1b9456080110b76) (w 0xd5c0078d830b6e 0xfa4738901506a2 0x9480582210ade 0x36ec8089018a037)) (q (w 0x39c400790152036 0xd4401285b70dca 0xd646c1835706b6 0x44805856f07d2) (w 0x278429442218442 0x10741108f02a017 0xce434887a88443 0x9411081290436)))) (q (q (w 0x6943728180a023 0x406e00380050146 0x2f344f08c610a1d 0x374c294852b09d6) (w 0x36f456081811b76 0x142db901b0dca 0x4a480889cb000e 0x9413d83e90442)) (w 0x15bc1ab835b06b2 0x88601281b51b06 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1094498417932353582),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948714),(18,869295344000442415),(26,3122240455364105195389349438561857214248787978),(27,2028404386284037923464322595741730),(33,2535548817783202240660741470543901),(53,1139543209829400749),(54,9150593986187239162008),(55,9150666051479267827862),(56,124806851911818),(65,927828394320977935),(69,1582191371073917348503010435743750),(72,792729752825897095),(73,1040445877024596103),(87,927837191354318991),(88,1026919683100868776),(92,941344690694856838),(100,37782510941179011878084630),(105,282270278373146871828672757766),(118,85837127803408787347546131),(119,136355885326525),(128,65289853396423623583121544),(132,65289816507440175504367752),(136,616566985941803192001534238888),(140,828762948898070675),(156,46528578015425499835378630977015398408),(168,1121528814205796553),(188,878304192523108507),(189,8043492070650799120522),(190,981886983952629915),(191,8412728724089973891266),(196,9150593983438795243670),(198,1026919682631073959),(201,75264524642109965819371671),(236,10847144907794660253702),(240,873790146729820294),(241,873792345753075846),(242,873796743799586950),(243,124804368777350),(244,1393959929388056814236432653625227009948254255),(245,14794739135668052885538),(246,873791246241448070),(247,873793445264703622),(248,873797843311214726),(255,107214464712872),(257,14020088509750865256508),(259,626472924550663518751311913154),(260,194620672491619),(264,68915671629080378624761991),(270,8523413684433464967302),(271,139104396050625),(272,76171292622638455794180143),(273,1035927981128999046),(274,1035927981531652230),(285,1121528813870252208),(291,921139219441970303187357696050),(294,10994736874783114616842),(298,102266259734699),(299,95669055742090),(300,102266125508746),(305,517249969260297448407461202620828797698114),(316,8707655931444491026493),(318,4612095881731566329887),(319,3288653839),(321,206716307021912),(322,1121528813870317752),(336,8855301942176215605295),(339,4237577169922119083631047376055497164277121058),(354,76473450412166856480039091),(364,8892357587952331268290),(367,11289920813158069854226),(368,11289920815357093109778),(376,837769598330101906),(377,1089971177462849682),(378,1089973376486105234),(379,1089973376620322962),(384,14020966716625669070901),(388,8265123215508995563547),(420,1441187618846318617),(438,1121523315305160857),(441,1116998273120780440),(443,1116994424628682904),(466,4611978784841981575194),(474,8265010643666361106462),(486,1135012671898730652),(487,616568195236737835388193980446),(496,14564114486),(511,14794739153262386675778),(524,626467483757213892971438072002),(526,1966127),(531,1035941177416278150),(537,127243279833567804797796360),(541,2842911),(544,132504641470601),(547,1049431081818857606),(548,8892371093803075444872),(550,2028466290842674116885172300431366),(553,127007620407462),(555,12175328513094859710474),(559,119860593524939),(560,23021416409799717475556692062506376039882967679126),(561,119860459298954),(567,1085473625216540847),(572,111611974123661),(579,1040445325389774995),(596,1585333595798102089),(597,614091408353112912568249548951),(599,8265069165717538734161),(606,69520355917831526730317998),(614,8412728724089973784721),(616,9298280542513307254996),(617,96768768532615),(621,1080981022584717456),(626,1522266157712302098),(627,1522279351851835410),(635,1089990970819895442),(638,52174511276858908223245567086349860904),(653,1026940026213752974),(658,14497112214),(668,297135835857880420980431011864),(676,1026940025743884441),(680,9187505493132019597506),(682,9187505488733100589209),(693,133055739748507),(695,76169447916704787935797295),(703,940906973449409311594649436220),(706,123314123386407213708361757),(708,1950108668511100942),(711,2515266406971510306941989988876316),(712,8412728729038447247554),(713,1425454),(716,8412710713539151020189),(717,616566985867709923647262564412),(726,8265136760400859725980),(727,1135030266232520860),(728,932353984919879819),(732,1139547609419415733),(737,72846488431799447537066009),(741,13356465085861937627178),(742,14295441555),(743,1884387),(744,1982691),(771,13282160193960348811304),(779,1080992019110232232),(780,1117020816129196200),(781,9150666051479267508390),(785,69293514628534381390676508779802746962),(786,7708172341677700124820318760296474),(789,1044962122311000233),(792,133055538405577),(793,9335174030106943537182),(794,13429734148749316948012),(798,138554573168812),(799,131957301805227),(800,138554371711148),(811,14352071350785258668078),(814,113650833504979999760326712),(829,13651153631026661310546),(831,13651153631026661179442),(833,133056410804390),(837,4908912639373555927299068930474130),(845,13872496542212319518776),(850,297140974714950986839901093940),(851,2515308503280075497729613917339700),(852,8276139231400080858977336694308914),(853,12765628834750780792858),(860,1135043461982863572),(861,1135043461982863540),(862,1117027414004367540),(863,1135041812513849524),(864,1135043461982617780),(892,8458074324795364698291946002014234),(898,139104932995265),(899,134706416558269),(901,14351864145614343323654),(902,936862532081139847),(903,6715330993791345016878),(904,16643981425),(905,14315123789751604543522),(906,14942159955973048975366),(907,15089733908562725388294),(908,15089887040847405711394),(909,309521584070576447955929595929),(910,3514655),(911,3547451),(913,8412692695292820635790),(914,14094033031),(918,3449113),(919,3514649),(920,3547417),(921,3416349),(922,3514653),(923,3547421),(924,3383583),(928,136905573728409),(929,3547423),(930,2271889873848535090615370251567138),(931,14647165183078376472610),(932,14499591248083033849922),(933,3187043),(934,14496743507),(935,1139547611231617208),(936,3186983),(938,3350827),(940,3186995),(942,1121528812326486185),(943,3383607),(945,3449143),(947,3547447),(948,3383611),(949,3416379),(952,8043483046404751335483),(954,80273610948675),(959,3547457),(960,14647165200672710262850),(961,2028448957264014187361744988487686),(962,3285357),(963,14942313105852063088706),(964,80273610948709),(965,711649014735487006),(966,15052993570294320398402),(967,1035908187906162790),(968,3187019),(970,3481935),(972,3187027),(974,3514721),(975,3383643),(976,3394610777814538117142),(977,1026942225236975816),(978,3514715),(980,127007687368839),(981,1089951383434608754),(985,2892097),(986,1080944184179867760),(988,702641815480746012),(989,72846193342493847952310448),(990,3383655),(991,9187577545775973195927),(993,3383659),(994,2271899778577775211286597128749090),(995,1116972981198831736),(996,14905473674646081077292),(998,136355079839911),(999,15906513073),(1000,157786428899408),(1001,3383667),(1002,3416435),(1003,3449203),(1005,940907276197746886020248076348),(1007,557139818393957665187208216715),(1010,138554371571884),(1011,623996742093014362358575358152),(1014,623996742093014362358575366344),(1015,837771247530205330),(1017,3416445),(1018,74962256293719262833090758),(1022,9298244482376448442537),(1023,106394622638973023098249308),(1026,76171514199764864455123152),(1042,684627416971264024),(1043,27808651491856697866313753),(1044,1116992773347090489),(1062,1089970077414260850),(1063,2066283061724846432270),(1068,824256598411174023),(1079,1121529362753642697),(1080,11678236702),(1096,100615380738099),(1097,95667310641286),(1098,819735405792378934),(1100,837749804301860922),(1102,864771402066083904),(1104,1441187618846343197),(1105,1085489020191482032),(1107,927821796849270862),(1108,981864992377716826),(1109,1008886590141939808),(1110,8892326053408620945593),(1111,64080595611984007657504902),(1113,2454431560583041301546289728946210),(1115,1035943925054292115),(1117,977397129965658290),(1119,309517351944682982885281710094),(1121,626472622171585122908373622984),(1122,1135006073687965820),(1124,623994624701744423106663227548),(1127,1950089428668301334),(1129,27808651491857247890653210),(1130,1121523315976560841),(1131,596757225045801650684908077250),(1132,571996610133431802201134842000),(1133,1121528813870399686),(1134,10551947481162623213585),(1136,75264044999737504878420162),(1145,932356186829086859),(1185,100067437764751),(1186,1040451374650351820),(1210,9298167940976811344081),(1234,9187573042176412975271),(1250,15436726385),(1251,1026942225639678146),(1252,113813011112078),(1253,16108011694),(1254,2629919),(1255,176473696845846),(1256,9150621011629736509529),(1257,9150666047626010296409),(1258,1288079525166702614),(1259,238056146214968),(1260,157784281120816),(1261,3449209),(1262,3088705),(1263,4464634540573453647920),(1265,4464634536726975152184),(1266,9187523509179930837204),(1267,4464634536726706651192),(1268,8486484160886587252763),(1269,1085481873164558512),(1270,8117553796212875042955),(1271,3088695),(1272,2892091),(1273,69519986937908557633470598),(1274,8744783628215627874498),(1275,8929264565456276480169),(1276,118761216139399),(1277,1040456872140914830),(1278,8523422702080093708430),(1279,8412670175645416308881),(1280,1441214007528063023),(1281,8855419025868775497821),(1282,8855139778499468304443),(1283,455617246170867498827846647839),(1284,16108011627),(1285,1288079525166702606),(1286,932354533937168400),(1287,981898531575742554),(1288,282280554095039643588122443794),(1289,100615985512590),(1290,11437526296992653131814),(1291,981899081869263046),(1292,981899081869263049),(1293,11806479192865622130736),(1294,1135043461982617785),(1295,132506722082992),(1296,14027399318),(1297,72846193301955953345216706),(1298,72846267160992591470190726),(1299,1288059732078305294),(1300,1135039612819472588),(1301,2629947),(1302,1445688469694595114),(1303,4611978784842518511658),(1304,1044962122311065775),(1305,136904768422041),(1306,2398346971950243561486),(1307,37783396492990289057349692),(1308,176478126571600),(1309,3121473),(1310,37783396492986988710199325),(1311,1589821252104241226),(1312,1121523865061171369),(1313,2580767),(1314,3121499),(1315,29319845686888028321480733),(1316,1134987379708313724),(1317,127007553347786),(1318,9335079445721964413122),(1319,8892371081157080899754),(1320,3579082729848245289008),(1321,36574286156372784414244886),(1322,37783396492985339442855992),(1323,2629943),(1324,2398324453952576495638),(1325,1292563332980850710),(1326,1292563883072208918),(1327,2547999),(1328,792729753295634571),(1329,1040432131183337622),(1330,120411019985043),(1331,9150593954294085918775),(1332,932341891634380959),(1333,14315123807345938333762),(1334,824241204979908742),(1335,788217356300238987),(1336,842269348257251467),(1337,1597590),(1338,932341340804694166),(1339,1085473625686343855),(1340,2580791),(1341,3416411),(1342,127007553347726),(1343,1139547611231748312),(1344,62871780463815627174445190),(1345,16108011715),(1346,127007485812883),(1347,9187582063123053093072),(1348,1121515067424563317),(1349,16107421726),(1350,1044962120432017583),(1351,1040432130981970062),(1352,13825720350),(1353,1134992872366907451),(1354,8486340029205837258813),(1355,8929061886975671803965),(1356,1134992875118403645),(1357,113262583988288),(1358,15503745190),(1359,2398328957551734079502),(1360,842269899086766219),(1361,932347939015483531),(1362,596757225119620152176533700742),(1363,118761551216787),(1364,106114683740217),(1365,74962293209726508034556072),(1366,1966183),(1367,134702658117778),(1368,869295345141883022),(1369,16711983288),(1370,58639802162356030908260511),(1371,132505715417264),(1372,72543814295617704243101838),(1373,1966254),(1374,15033172015),(1375,15033811040),(1376,1135030266030686301),(1377,1080987070167130256),(1378,13872514559911175847992),(1379,932341891634380939),(1380,94905289007684416478355482),(1381,114363101986951),(1382,7084382987553988771984),(1383,209461327659064),(1384,72846193333483350229901506),(1385,37783396497499936803749944),(1386,37783396497499936804012088),(1387,1445688469694595098),(1388,2398346977999235465242),(1389,73450729886136376067539078),(1390,2028404384168011861222355525255174),(1391,13872496542762679066649),(1392,9298275992726473170974),(1393,3088755),(1394,940931152814725640233459130428),(1395,1116998267818156087),(1396,571996609764109550677930729494),(1397,102266461053066),(1398,1116998270905163831),(1399,173177443942456),(1400,1445688469694529562),(1401,76171514204273961841729719),(1402,66196326490279354777616518),(1403,76171218835662161023672476),(1404,1116994973847191595),(1405,6863008486290155315225),(1406,8892357580805304344770),(1407,309519165923766777377276010522),(1408,11806925119050203201584),(1409,1441218405574565936),(1410,1589837195895308344),(1411,96218408665131),(1412,96216797241383),(1413,18136064262251954405949466),(1414,7084261359569871495198),(1415,1116999922856960055),(1416,1117027414004408500),(1417,2398346976349900914710),(1418,103915594293390),(1419,96218677321870),(1420,11585073225236054728730),(1421,1085473625686335657),(1422,1026942225169916054),(1423,1085497268072218825),(1424,34458075586179676921987090),(1425,9298248997517256466510),(1426,1085491220020134095),(1427,1040446976536535187),(1428,1080959577744744497),(1429,1080943079768596527),(1430,14020088508102268911676),(1431,111832427540413526741770338),(1432,10201194520),(1433,932336942758183047),(1434,8412728722990328021142),(1435,123708951306390),(1436,127007486197902),(1437,75264635363109006095352008),(1438,7084252354570109820987),(1439,14094229639),(1440,1026942225169875094),(1441,571997214079711165617330774162),(1442,936862535503962271),(1443,132505044336841),(1444,14496882823),(1445,8855301946026721869968),(1446,74962293209726508034818248),(1447,1026944424662892738),(1448,8412728722990126612630),(1449,115462613680263),(1450,1085497267669557424),(1451,1116998273120706712),(1452,1121528813870399695),(1453,5111783787408652626005325860470984),(1454,5050914267817201515230301978230923),(1455,1693488158186733624),(1456,932356186829086879),(1457,1085491219147604166),(1458,8486326530506415587462),(1459,100617260679225),(1460,133605361385622),(1461,136905573990569),(1462,157786428899416),(1463,3579078226246335963158),(1464,9187564043225643098295),(1465,132502963167313),(1466,37781330205426611837419534),(1467,136904298872982),(1468,2066283061724846407694),(1469,1441220604597829661),(1470,8265123232005697019962),(1471,101167352135839),(1472,132505110650929),(1473,113647919311233919278841905),(1474,931027632500442595834974445593),(1475,104576031414278396255133725),(1476,9298244508218461757648),(1477,4612172457219889520669),(1478,72846340898429289400500397),(1479,3579064711049407315990),(1480,3579064711049407315982),(1481,29319808829436374502596625),(1482,1288061931101593622),(1483,127007687565462),(1484,12765709902292852490266),(1485,62871780463815627778539664),(1486,114363102093451),(1487,3579082731499056414746),(1488,1085494518957400233),(1489,8892371094902654230704),(1490,932332544376094859),(1491,309517654212968340240143417392),(1492,15201049472919740883036),(1493,9187577559523492823249),(1494,4612122915974116999197),(1495,1117027414004105366),(1496,113813011087441),(1497,114363102478471),(1498,932356186828890247),(1499,8265123242997524987979),(1500,8486475166888452751554),(1501,3579082725447916797966),(1502,1121523865061089449),(1503,136904298954960),(1504,123709823778905),(1505,2150183021712667094620374800023562),(1506,14094090329),(1507,8486331036855090659496),(1508,190771777732688),(1509,130307229155533),(1511,824256049930616982),(1512,76171514204269011489185942),(1513,950360688727310483),(1514,1121523315976634537),(1515,1040455771153162409),(1516,114852565067372739238002739),(1517,1040455772629491847),(1518,1121530463808970968),(1519,8892371094902587007121),(1520,1080992019110232231),(1521,12765561280205473407007),(1522,74961665912330613857763511),(1523,75264118786709951224545474),(1524,1121530461929537689),(1525,207262304403512),(1526,37783174906860530037088278),(1527,193528073035864),(1528,127008090243279),(1529,1121528814205984976),(1530,1288072926217846801),(1531,1121530462130938039),(1532,9187573055923462799573),(1533,104576695564619044209549341),(1534,828762948696940713),(1535,14020088512500852293692),(1536,4464580488581832179760),(1537,72846488431799447537066040),(1538,819754099772031030),(1539,16241279023),(1540,238046347968526),(1541,8855486620551492485288),(1542,981886983818403975),(1543,209463475404888),(1544,616567590700032066023480500418),(1545,1135041812513890484),(1546,114856845130850747745271857),(1547,15975371319019754184730),(1548,14497136663),(1549,309521584070553915114385768496),(1550,7158129430352400441490),(1551,2271899778577775247328590166507564),(1552,4381495706021261461097490666356870),(1553,86749319824808420141703193),(1554,114857140314784724117061689),(1555,127008962789574),(1556,1121523865061171383),(1557,12765709898993713274909),(1558,73146875099735434166681735),(1559,76171514204269013099806900),(1560,118761349963929),(1561,9335079443521531822237),(1562,8265136760399987286172),(1563,1089990971088339142),(1564,1085494518957547718),(1565,132506655146185),(1566,3394610777812659052558),(1567,282280554205729115229634494482),(1568,136904701657289),(1569,132506990485703),(1570,132506990485680),(1571,226511274123320),(1572,1085495067505336465),(1573,130305953980587),(1574,4612208489316382900253),(1575,4464548965583463874585),(1576,127008761258150),(1577,29319808829428677921341469),(1578,1135043461982617789),(1579,127008089751687),(1580,1089975025887764626),(1581,3579082725447916797974),(1582,851282596369686674),(1583,7637780809464249835658),(1585,1089998118048170185),(1586,9298244507668705976521),(1587,73450729886136926427553966),(1588,1121523863249158325),(1589,127008089825415),(1590,118760544657543),(1591,1121502422705299632),(1592,66195846802871445708161179),(1593,4612172460518827057181),(1594,8560329705972183711912),(1595,8929061901822569136274),(1596,8929264565456209174663),(1597,136904701452438),(1598,136901546647641),(1599,616566985757421333402327842989),(1600,1121521666105114818),(1601,127008761307241),(1602,623997044361412295409798979800),(1603,9298280542513911234761),(1604,1121523865061171353),(1605,1441220604597854264),(1606,1121529913381757111),(1607,1441220604597854256),(1608,1139547610493149365),(1609,76171514204266814009647305),(1610,842273746773524627),(1611,102816619479187),(1612,1121529912375042229),(1613,1135041812513849533),(1614,12765561280206010277917),(1615,1103514961828012178),(1616,8043712772873949134986),(1617,37782510941183410327478320),(1618,1121515068766748853),(1619,4612208486566060326968),(1620,75264192600716640590872729),(1621,616566985867709923647262564411),(1622,1135039612752437449),(1623,1288059732078313497),(1624,869297544769175725),(1625,4624899479266078854838976766886022),(1626,136904835448878),(1627,127558852821199),(1628,1040455772629557383),(1629,11584893080700599877643),(1630,9335174029561080512725),(1631,9039931532844889342146),(1632,932325396946477102),(1633,9187564044322335940742),(1634,1089990971088298185),(1635,936862535503929483),(1636,819750800968704143),(1637,133605159788691),(1638,1135039612819472587),(1639,1121528813870244045),(1640,116009685147786),(1641,14020088509751536091179),(1642,623997044324460250020454170818),(1643,133605159518355),(1644,1085495067505270953),(1645,1085497268072095913),(1646,69822624248208381566926986),(1647,27808651491856696255627278),(1648,66499000698578623949652111),(1649,66499000698578620929720463),(1650,1044962121035997319),(1651,1089990971155439762),(1652,127008090218643),(1653,1044962120431968425),(1654,118761148563591),(1655,113261912350774),(1656,13825916982),(1657,123708346933398),(1658,4612122915974116933661),(1659,13825671192),(1660,37782510941179012280967216),(1661,9297978754048064987190),(1662,65894168840374084862853258),(1663,14020088505352482938909),(1664,1026934524561440903),(1665,37782916774043986845720624),(1666,1441220608355999797),(1667,8412728729037172129949),(1668,68917073725758914401157277),(1669,114852565094406981989965883),(1670,8486322025257252274310),(1671,12214657078),(1672,1085463728873414798),(1673,127007687565335),(1674,981870484633411611),(1675,837765749099577482),(1676,13872514559911175979096),(1677,936862535235526815),(1678,8892380097151891718286),(1679,72846377854976078946623630),(1680,1085463729074946190),(1681,1049465169229701254),(1682,1040428282691272873),(1683,94905289007702009469853725),(1684,1288079523287638030),(1685,114363102011527),(1686,68916852369334729495330955),(1687,972886384183664778),(1688,9150670557827942441133),(1689,8265082710607321956496),(1690,8929206032405955264658),(1691,873796744135131270),(1692,69520097636387947350704262),(1693,8043712770123626700938),(1694,837765749099683982),(1695,1026934526239301767),(1696,1035943376841785487),(1697,1035943376841785478),(1698,8486488675484553076870),(1699,1040432681274695830),(1700,8080619775119255486618),(1701,7158124910807975280774),(1702,113812541137055),(1703,72846045570359781437407376),(1704,62568737280116233275170955),(1705,936862534161784971),(1706,981872140075745370),(1707,164714113796514690470278985388312387207174),(1708,1441187618846277661),(1709,117111881121927),(1710,8892371089404491858087),(1711,127008761307302),(1712,8523413689381267292294),(1713,599232499111764944048062873734),(1714,108864201736338),(1715,15369437304),(1716,11437499272096421175334),(1717,1044961022799634534),(1718,15369625702),(1719,1085473625619234989),(1720,127558852665510),(1721,15638012054),(1722,599232499111764944048062873743),(1723,127008760782983),(1724,13872514559911175979064),(1725,15532721526545035624504),(1726,13651396827605965365330),(1727,614091407762758543865824854162),(1728,119860660609174),(1730,1135039611141693582),(1731,1121528813870399654),(1732,1040445877024710791),(1733,8264843975289668640829),(1734,7600896314770914394139),(1735,8855274911783164182555),(1736,1585335794821431325),(1737,16643981359),(1738,8412584591307564245134),(1739,564559297937638673671957897362),(1740,74960522106096258035064984),(1741,8412526042313250930856),(1742,56826413423925238221193362),(1743,810742502202261534),(1744,309519165923762277076787503121),(1745,864790096045736000),(1746,72844938756707061037490322),(1747,601696894284332867983982583872),(1748,1135039612819210412),(1749,851283145722814630),(1750,72844938756707060769087634),(1751,101716571013289),(1752,9335169526511208620205),(1753,1080977169931051089),(1754,1135026963334570077),(1755,9150593986187641815192),(1756,9150287705671201398812),(1757,871585959134110393705593700449),(1758,1117020816128934038),(1759,72846340947976033335263408),(1760,76171255850760693729411226),(1761,945870834605670543),(1762,9298244507665215881385),(1763,96217939001479),(1764,37783396492990289057349688),(1765,824246152782233734),(1766,100617260753031),(1767,9187519004479986278547),(1768,8412665669296540106899),(1769,109412078534791),(1770,510083890325488161882828259462),(1771,4178656753193337445729113929236614),(1772,56826413423925238221193367),(1773,842269348727054478),(1774,1135028616763613340),(1775,7969939295830436675730),(1776,1040428282691043463),(1777,1040455770549117063),(1778,1044962120163614886),(1779,8523269561548874842287),(1780,8892141388779454971934),(1781,824250551633797150),(1782,9187577558973266985127),(1783,5111783787408652625982233968566452),(1784,8265100726655300206736),(1785,6789226075725338370219),(1786,102266997956777),(1787,1139516821147680944),(1788,1121528814205984944),(1789,8597223194668955984042),(1790,15436333086),(1791,72846193360509896266252482),(1792,8892357580805304238225),(1793,1139547609419653289),(1794,74055119180119577168830658),(1795,9335174027362191507637),(1796,10603585566),(1797,599232500292505204447992463560),(1798,1117024664621359272),(1799,131957033476281),(1800,1121523315976298665),(1801,131951998918686),(1802,8043694749126906568850),(1803,1013423729169260689),(1804,9187347846252058771629),(1805,76473561164692741804105885),(1806,1121502422369714342),(1807,1117024664621293736),(1808,74962293182682366792278184),(1809,70428415436174596618125454),(1810,8080547694432385982598),(1811,1103500668445286550),(1812,9187451432342224560278),(1813,1103483076057931942),(1814,55314924076476331686182942),(1815,8597218685024296616130),(1816,564559297457987292910505312390),(1817,1139516820946280621),(1818,96768768655499),(1819,8929061902373466046630),(1820,8892344068353730928655),(1821,1135039612752240809),(1822,128104850071694),(1823,58639359327890676726710406),(1824,981898531710288010),(1825,1135044011469701289),(1826,136903292166328),(1827,842269899086880907),(1828,2711851),(1829,4624946526731039330177480918401192),(1830,8458230325794783856397525666996250),(1831,128106460790951),(1832,1139516820879220912),(1833,626466575771387920914379538600),(1834,871585959134056320822714048603),(1835,7600761199081552486428),(1836,130304611541130),(1837,130305752514731),(1838,1067455378080784550),(1839,869298094457921712),(1840,1008905284121591904),(1841,623996742093045888653330841768),(1842,37782916841612276182507549),(1843,4929100957977402469016370397888576),(1844,68915560944106289157628051),(1845,1035926881885814886),(1846,599232499111769452597506064552),(1847,4908912633630383511871285630451880),(1848,16175112368),(1849,8486475164689026433158),(1850,12987516721075380158494),(1851,614091105974070521880817033383),(1852,101167351849095),(1853,75264635363083714307678375),(1854,1094475325906272403),(1855,1094475325906346131),(1856,1040455771018895529),(1857,75264635363083714307678358),(1858,7158129430351393734795),(1859,7158160953349493571718),(1860,133056478109894),(1861,1121530463808970936),(1862,1085463728873529489),(1863,58639654547857848767987850),(1864,7637740263321761865758),(1865,936862533691826311),(1866,828762948898177171),(1867,9187523484988258820246),(1868,1121523865665151159),(1869,824245603361079320),(1870,4624869764775942602002249773301894),(1871,1116991675178483832),(1872,1040432681274695839),(1873,13087727775),(1874,824254949747802251),(1875,8744738590020196720838),(1876,6715326496793754263686),(1877,1085473625417834557),(1878,8892272009660182266008),(1879,74961997935707891241967775),(1880,68915893012529460567990440),(1881,9187564022332975931565),(1882,101167352135833),(1883,8597218685024028082259),(1884,124806650757288),(1885,8412557571359201657000),(1886,1139540462862303349),(1887,8412526040113757872262),(1888,869297544769167533),(1889,1135041812513841332),(1890,9298249016208954138736),(1891,9150566931049000927325),(1892,8929206002164486258781),(1893,564558995558641344821335548071),(1894,7859263338288086687922),(1895,68917073739274661555429570),(1896,8597155622533006155914),(1897,616566985831122729758635704488),(1898,6899906541816393212058),(1899,7121285483450149871763),(1900,101167352135827),(1901,2765620475205551811750296693039130943102845078),(1902,623997043402050974995499638963),(1903,824254950485901447),(1904,6899906541816393212043),(1905,343046002986612181501834285455429326012562),(1906,102816686727315),(1907,6936818046012461760659),(1908,1040432681274720431),(1909,69823878640316744065187990),(1910,623997044361371742119478616244),(1911,76171514204273959291510953),(1912,76171514217785310546690228),(1913,9298280542513306992820),(1914,76171514204268461733347497),(1915,9187577554575019221164),(1916,11437499272096421175318),(1917,98967590600810),(1918,1026919682631098536),(1919,927840490828922958),(1920,80273610948655),(1921,1884207),(1922,1884334),(1923,1035908187906162735),(1924,10552519480646496935950),(1925,1769667),(1926,75264524642109965081100456),(1927,32342160285471893740576790),(1928,564568365803622983227350941789),(1929,14630469679),(1930,69519950035413760782459014),(1931,4665434584587745759659155688407174),(1932,5111783787408689519474229879693486),(1933,96768767647783),(1934,981891933634019483),(1935,10551947470167238500377),(1936,711654509138894875),(1937,10551803352778528759833),(1938,6862981525173181931655),(1939,1135043461982658745),(1940,119860592730202),(1941,6862891406993494630427),(1942,1441214007528095791),(1943,1026942225169874967),(1944,1441187618913443865),(1945,873792346222944394),(1946,1094501715057696903),(1947,9187311814154826997899),(1948,2398328957001978265617),(1949,16711983320),(1950,96723363592932890121797680),(1951,1687599),(1952,10551947470166701629457),(1953,123315045737123898500644930),(1954,6863017558368784269427),(1955,157240296464410),(1956,10200932376),(1957,986402681496125579),(1958,117570471193471488694116358),(1959,1121530462734844057),(1960,76171514199765414411894955),(1961,1085497267669303441),(1962,96768768655375),(1963,96768768688167),(1964,9187564043226247192752),(1965,1418650926796947470),(1966,1121529912375124149),(1967,117570471175457090184601610),(1968,175933739245628),(1969,32342160285471891861512206),(1970,1049465169229701263),(1971,68917073743777711762563266),(1972,12765583798204147130397),(1973,616566985757479882396976824496),(1974,11843327642267988451354),(1975,1950102071441309713),(1976,1085495068646301872),(1977,1950108670390165518),(1978,8929309626192165789865),(1979,4125806661722910743014263376384913609589063714),(1980,616566985757421325704538464401),(1981,127008090218646),(1982,5111783787408652626005323712716967),(1983,837766299459616934),(1984,103916131229862),(1985,10551947481162623344671),(1986,73146875104243433854066857),(1987,309514329630174494103362068497),(1988,1966310),(1989,16242032754),(1990,9150404801458388541468),(1991,1094493469056360601),(1992,12987070842172886155325),(1993,932341891634348167),(1994,176473696845838),(1995,96768164479022),(1996,1040445325188653191),(1997,1441187618644893713),(1998,932341341543014539),(1999,66497856824778177679360139),(2000,7600761188634916823101),(2001,1121528813870096557),(2002,932341341542989959),(2003,131956025942106),(2004,16107815019),(2005,9187527987483609186358),(2006,15436726319),(2007,1121523314097201318),(2008,10552519480646496935958),(2009,842269349196734606),(2010,16107814959),(2011,9150404794861318774800),(2012,7158165463545855164550),(2013,1687726),(2014,86447494243346119557873678),(2015,8265136755452319170704),(2016,1425487),(2017,9298239962829606625341),(2018,8855419025868774957083),(2019,8043708243427744768027),(2020,7158165463547197448330),(2021,15571148995),(2022,76167713706561583562072155),(2023,8928926755895965884507),(2024,65289853522526062416937096),(2025,981886983952621703),(2026,1139547609419653304),(2027,73148609107194111763841193),(2028,133602945179801),(2029,702611574951075868),(2030,927827291252809756),(2031,1022417731935420554),(2032,1121529912375025817),(2033,126456924520550),(2034,1080977168656080974),(2035,9150512902143969075257),(2036,74960116241692341310070841),(2037,1080962878159519856),(2038,1135039612819316912),(2039,1135026959979126877),(2040,9187573055923462537397),(2041,126456723521600),(2042,12885426223),(2043,1121529913448792245),(2044,7084252339178893434944),(2045,9335174030110903369933),(2046,1085495066498629805),(2047,131954280882240),(2048,1026919682966642856),(2049,1288061931101593614),(2050,37782879876059934434238478),(2051,869262905857409130),(2052,708163967980767366316370124847),(2053,74961665912330063967355030),(2054,3579078221848289452046),(2055,41875712444610679281744410470527524886),(2057,1080966172666880043),(2058,8523422696578978332811),(2059,1080963428250927248),(2060,9150422813660022513722),(2062,16107815086),(2067,9150512885652569923662),(2068,1139547609419407541),(2069,9298275989428407902297),(2070,72846488427326089177825432),(2071,708177872398634426966338822175),(2072,8929075414271926919334),(2073,114857251103380087652335676),(2075,6789212565475876470904),(2077,134704470311062),(2082,1049465720864563350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577892,get4 s2577892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e5c2b9805d0159 0x143e20684e91682 0x62476d84f31c61 0x118471281a50a1e) (w 0x4b45398c790ba2 0x27864ed86ca8a1f 0x9ec738850f0dd5 0xd6c1ac83510b6e)) (q (w 0x8842b783e906ae 0x886781841d004a 0x88611081b50049 0x622287caf31e31) (w 0x3bac175841109ee 0x15be3748d6f0666 0x26d44d98ac5136d 0x16ec3d889db0c9e))) (q (q (w 0x14a420f8f3e958b 0x15bc19d8ac50a5a 0x6ac3748ac1025a 0x9437381b10a1e) (w 0x88613d85b70442 0x3a42010c0210171 0x9ec15040b9814e 0x143e79d89e48543)) (q (w 0x3a5a2b7c40b18c9 0x7d477a49e586aa 0x2bce0968e2c958b 0x3bba088c6150221) (w 0x39c45554bcd8e0a 0x31862058c929557 0x1f1260fc5d7183d 0x10247b547c58bae)))) (q (q (q (w 0xde0ee803698cb 0x31fa552ce711549 0x7ec7bc4c7f83f6 0x35be1ad8eec9927) (w 0x3df26c1c1f31e2d 0x10f46304e2d9566 0x2e9e1ce8ba698c3 0x1eea632c40118c9)) (q (w 0xb0c64947bb9ce2 0x37c62048df09927 0x78a110c2211e05 0x3372718c1290246) (w 0x88420e4cdd801e 0x1c940158d348443 0x3a461368efc9a6b 0x337274bc6390cdd))) (q (q (w 0x397a66ec1ff1cd2 0x2d0276dc3bf202e 0x2e5c6eb4b418ad6 0xbd400680e301ce) (w 0x7d41ab8fd69baf 0x16b42944eed9b7a 0x337416287cd1afe 0xccc03583371cd2)) (q (w 0x1b840d881ab025a 0x87c2ee86df1eea 0x14a46db852a858b 0xd446eb83390f9a) (w 0x87c63c8d73058a 0x10743718f030dbe 0x4b411085b704f6 0x940d881b51d46))))) (q (q (q (q (w 0x8c437f8c6e858b 0x1c6eb8ded1cda 0xccc75186e305ea 0x3b6c096835b066e) (w 0xb1436f81b50e0a 0x96012822104f6 0x88653d87d50c45 0x1b9443a8d2710fd)) (q (w 0x54c43642c58dce 0x242c2c088528b5b 0x33761758ed68c47 0x35fe1d883af1d3d) (w 0x375e1d883af1099 0x37b60fa82391add 0x25da734c15315fd 0x79276bc86302a6))) (q (q (w 0x85c30d4edb85d6 0x26a4328896a9ddf 0x2a746f349a9938a 0x67c1c94ef5842e) (w 0x9b414982950652 0xd445558e711b36 0x3c5e58d8a770576 0xd6478cca770b25)) (q (w 0x37ae6f588869ed7 0x26ae4d9864b1355 0x3de64db864b135d 0x2582731ce631555) (w 0xf27bec9850ca2 0x1f3433844418882 0x2ac2318ead16c6 0x1ba431d839300b2)))) (q (q (q (w 0xa5473b82150652 0x397c6cd824f0526 0x72c0e28b1b14ee 0xaec73881cd0372) (w 0x2d8c2b68dfe9faf 0x1f342008409156e 0x39c475686710fda 0x1fb625a88168adb)) (q (w 0x29dc57b8e211cc5 0x8d47bf4e218576 0x405e6d48e632023 0x406e48a864b1225) (w 0x407e431864b10c9 0x40864bb864b12f1 0x36b67188e7d1b59 0xa5c2698f350671))) (q (q (w 0x39d2718c2bb042e 0x1fa43a1879d0332 0xf0480b4e758fd6 0x164c15d8a771c42) (w 0x1fc40b4e7d8dce 0xfd42028be49e6b 0xa4c1968a6ca047 0x217a812caa3014a)) (q (w 0x9041c34db99b72 0x7d47c25035852a 0xf0415683ea9f0b 0x26f432389708783) (w 0x1bc11a84aaa073 0x379a037ccb71abe 0x3bbc54e83571d02 0x3e242e88abb042e)))))) (q (q (q (q (q (w 0x40f60a683848957 0x1604734503f8746 0x21d4443884910fe 0x1a3c159861a9cd3) (w 0x85c54e83311bce 0x39a67348888a083 0x379a821c6491311 0x1c2823c3570566)) (q (w 0x410419c83e91c6a 0x411c77784ab0d1e 0x3e2455d8217153a 0x238c012898e8957) (w 0x18ec50c861891c7 0x40b43388e630dd2 0x194c4c250419d5a 0x3d067a08812a093))) (q (q (w 0x1e471c8a7d0105 0x412e20f8b629c73 0x9455e504d8896 0x41460dc904f8b26) (w 0x2362829c4e91b7d 0x174479f841f098a 0x2366828904f039a 0x41462c984ab1e0a)) (q (w 0x232282ac05b1671 0x34a2464c1f506ae 0x242c429880900fe 0x416628f8338a0af) (w 0x1e945cb84df1939 0x349c469876f176e 0x2b0412483a302a6 0x238c42f898712e6)))) (q (q (q (w 0x4b40dc81ab121a 0x3d0282dc593004a 0x1dbc5db871d17be 0x9241d18d2711a6) (w 0x261c4b98ac10612 0x2434471888110be 0x238e82d8593004a 0x112c228904b2011)) (q (w 0x16043b788d30e3a 0x9241d182c51e42 0x2124447888710fe 0x413448442c590ea) (w 0x1cec53d8bfb0ac6 0x214c48a9057029e 0x188e48e890b0c46 0xb7c31a87850eb5))) (q (q (w 0x1bd412184710606 0x61c0c280ed0dee 0xe8c81f8581070e 0x3b64db8865107e) (w 0x2b2442e42438c9e 0x3454121898112f2 0x1cec399876b0fe6 0x38e416286231e12)) (q (w 0xc6c47181cb039a 0x416c2c986750cb2 0x90c0e28abc8487 0x1b9c3728593004a) (w 0x90e25590511e0a 0x2ad41ab8eb11e2d 0xb1615d8e711d46 0xd647b5838b0665))))) (q (q (q (q (w 0x26455842df8242 0xc0e16282bb2082 0x11c6325864d12cd 0x11c44b48651134d) (w 0xb7c0e8830308e3 0x12ac12182c504f6 0xe2c105833085bf 0xe4a181c3e51d62)) (q (w 0xca481280ab02ce 0xa4c14a8cdd042a 0x2aac16f8e910382 0x2c6c53b8fd71cbe) (w 0xb1415d8e710606 0x3962162c4ab0486 0x29d4053829500be 0x19c450f8a2109b2))) (q (q (w 0x4b40dc81b51dda 0x2f433842df8576 0xcb414a81d11dda 0x388472e826d06b2) (w 0x232455582df202e 0x12ac12182c50576 0x3bb48298d428607 0x854196856d14e6)) (q (w 0x405c7108e5d0c76 0x2aac16f8e710dd6 0xc0c0e582bb1192 0xb7e16284ab0486) (w 0x104c26c84e91b85 0x29cc77686711442 0x18ec72e8295065a 0x405c69883c104da)))) (q (q (q (w 0xc0e15d8e710dd6 0xc0a2b6c3571f09 0xb1416f81c50382 0x1a52162c4ab0486) (w 0x288420984eb2076 0xca45398dbd0ce2 0x34c431d8e5d065a 0x39f42e7901706ae)) (q (w 0x39c413d82c50dce 0xb1625582430576 0x2ac09681b908c1 0xb7e2e88d5f1aee) (w 0x2ac181c4f5164d 0xb7c7188dad03c6 0x3a44127866f017a 0x379c1a883591b36))) (q (q (w 0x2a7414b8e35208e 0x39c416282170526 0x90e25582430576 0x2a425142c58dc6) (w 0x2c1fa801107ee 0xca65fe8bc685bf 0x21fa1abc2410705 0x366a230cf211a2a)) (q (w 0x39c472886df0ada 0x3e2478282bb1b62 0x2362162c243058a 0xb1425585930dbe) (w 0x37c40c4456d8486 0x2ac19c81b901ce 0xd6405e8497024e 0x38dc74b802b03de))))))) (q (q (q (q (q (q (w 0x2a742fe8e35052e 0xaec10b8e511b36 0x3dd42e885dd0ada 0x12ac36f86e3043e) (w 0x3bf2121c243058a 0xfe481142c5849e 0x82c71a43598802 0x15b61778ed88957)) (q (w 0x2d92311c12714c9 0x29b23adc2eb024e 0x303c10147858242 0x39c63b48c98af6) (w 0x27cc64a48d98672 0x35346a548e385d6 0x288604a81d693e7 0x2092532c6751ac5))) (q (q (w 0x372a55ac0dd0242 0x1e144124b1b82da 0x1dfc4ed865c8f0b 0x300232ec7b70f62) (w 0x19742df865f0cb6 0x7c409983788cb7 0xd643c28fb903da 0x197e7fc89248cbb)) (q (w 0x355a593c71f2069 0x158c365801d0096 0x1e7c4ed8a0b13aa 0x1ec41cc83970e86) (w 0x16ec62787b70f5a 0x17aa5fdc34f02b6 0x10541c485650cf2 0x127c25082410896)))) (q (q (q (w 0xa6c13f84a5052a 0x1ef43ce83df0b7e 0x1fa43bf871f0f3e 0x1e436587eb0fc2) (w 0x1a74398813884ff 0x12dc2df89e70f6e 0x1ca438b807b0076 0xffc3c687970e42)) (q (w 0x180c30087810e92 0x282c4ea801d04fe 0x15dc2bc834f02b6 0x332c662403b97f6) (w 0x173400a85490826 0x1e7c22d8ba88273 0x13ac20b85610826 0x9fe293852909be))) (q (q (w 0xde225bc12314e9 0x3a4105830f0286 0x13d42b68ccb0672 0x3c9a0a1c12705de) (w 0x39ca2f5c6950dbe 0x180627b84090a0a 0x4b404e8adb1a82 0x37f40068a131d4a)) (q (w 0x7740ef86808c07 0x24ac325892c83bf 0x1b8c51e89b68cf3 0x19444b48aa30536) (w 0x34440e9469d8c96 0x269c3268967013e 0x26ac80f86790d3a 0x16dc1218f0504a6))))) (q (q (q (q (w 0x180e30181911f12 0x344234ec063198d 0x192c77d4721811a 0x3e74158800e8e93) (w 0x19444cb89691546 0x39aa3c0c2530c96 0x259c5518f9d0562 0x3b843c089a70c9a)) (q (w 0x180c7c48f0504a6 0x194c4bb46038dce 0x180e30190208f03 0x16dc121875b0cb9) (w 0x192c00b47978c06 0x372256dc78f0f7b 0x2ea67bc89ab0af6 0x2ff61ef829b1549))) (q (q (w 0x2654131c94b04c5 0x15ec34c82210b7a 0x1fcc3ce8f791356 0x19e45fe87790efa) (w 0x149c29484df09da 0x2ea4296852f0a66 0x3b9419d81270cb2 0x32541058dbd0dc6)) (q (w 0x90c3cb865d024e 0x1b9c3018f890b6e 0x18046a14221a042 0x180e1a68f9a8c03) (w 0x276c3bb84a51709 0x56c39e8739171e 0x221c41f879793aa 0x22143cb883c97fb)))) (q (q (q (w 0x4340908bfd0c96 0x169c0c747978cf2 0x407c7bc83c70206 0x104c6298ca3001e) (w 0x15c22d829b0562 0x4434e849f052a 0x3fbc68545a7813e 0x152441f4bfd936e)) (q (w 0x137c271852717f6 0x265445a815b173e 0xa52271c94b132e 0x63c38480550f9e) (w 0x15f480f8103078e 0x1adc2718bfb8aea 0x1fcc5fe8db1001e 0x12ec57e85bf0f5e))) (q (q (w 0x192c4cb85a7094a 0x2ff66c0809f0022 0xe742bd86990df1 0x149c2a481d48df3) (w 0x56c2db8b9f09be 0x3c35b8bfb1326 0x1ebc37c8f791b62 0x132425d8afd0b7e)) (q (w 0x264c4d385a7094a 0x82c6f5815b17fa 0x180463b809f1b02 0x3a9400680110f2e) (w 0x88480d8f051f12 0x169e4d582430cf2 0x52437cc353001d 0x1c8414a803d0562)))))) (q (q (q (q (q (w 0x13241a98c2097f7 0x2fec128869d1dfa 0x31dc27b850b0416 0x2ff604f8d81178a) (w 0x265c41f89690242 0x14b4006864b0ca2 0x2ff44b34c018a6e 0x269c4e8864d0242)) (q (w 0x169c2968c011326 0x3c14110800d0b6e 0x230c20945a79f12 0x76c3108bc29187) (w 0xa0c1a6826109fa 0x276c1ed86f71a0a 0xe743bf871f0fe6 0x1edc3d787b11946))) (q (q (w 0x13f62bd85bb0cf2 0x2ff613d80411ef2 0x33164e8864b107d 0x56c13fc09f04fd) (w 0x19344c9888512ce 0x25a2663c0110c96 0x221c328815b04fe 0x48466389a7132e)) (q (w 0x442db857b198a 0x3de429b852d1d4a 0x90c18d901b17fa 0x88478286df0cea) (w 0xadc255427f8b4e 0x1a641ce88c88957 0x11dc5a645a79ef2 0x285c24d8407081e)))) (q (q (q (w 0x2ec62258bb09193 0x1b242f2833b165d 0x1ec43e989db0d8a 0x15ec34c85bb0f5a) (w 0x17964898919123a 0x90c2f285a70cf1 0x230a2d3c9ab024e 0x2c22f2c40d0976)) (q (w 0x125c0748b1705ca 0xec29580f91846 0x15f441f84ed203e 0x179427181390826) (w 0x25a425b8d81110e 0x22d44ca89971296 0xd6432c864b0ca2 0x36c409380c70b6e))) (q (q (w 0x3e1201dc2430cf2 0x3a41728e6b1bea 0x104c27685270a22 0x19344b38d810bca) (w 0x26ac01d8993134e 0x169c6d882592036 0x49c1ac8f890442 0x16dc782827f0cba)) (q (w 0xe74653403b8486 0x3de433c857b0d32 0x1f6a07cc33b0486 0x21343bc82b10fe6) (w 0x15ec1ce835307b6 0x267c4e08843144a 0x3e2412180f91262 0x49c29685290a6e))))) (q (q (q (q (w 0x1d2473540f98676 0x36c4662835309c7 0x82c3e6901b01f2 0x13b407388d91db2) (w 0x14b429b8bc50a52 0x90c32e81270076 0x3c1413f82210b6e 0x50c32e403b9f12)) (q (w 0x90c13f8f050076 0xc1c384403b8b6e 0xa4a07cc2f50616 0x40820a1c2b70416) (w 0x28dc7bc403b8076 0x1ba401d42219356 0x169e0738bd284ff 0x27c1fc8ad1093d))) (q (q (w 0x19444cb89690e93 0x1d244b347db8c96 0x1f6c4c989a70c9a 0x15cc1fc85a71f72) (w 0x9dc13a818e8e93 0x46477d82779a62 0x20fc4b48af501e6 0x4a512c64b0ca2)) (q (w 0x2bd4079811904ee 0x269c41e864d12ce 0x3e143a48a251326 0x162c19d834f203e) (w 0xe741108a550aea 0x3c1433c901b1356 0x90c7c4803b04fe 0x35f475a41199ef2)))) (q (q (q (w 0x3c3bb83530fa6 0xa6c158840b191e 0x18c22e8295084e 0x1be2110c4ab00ba) (w 0x2a942b487490562 0x13a411087db1326 0x2f146de852909be 0x26ac7bc8cc50242)) (q (w 0x188c32e84ab2036 0x19e408c852d0a6e 0x3e242db82431e0a 0x358a08cc27f0076) (w 0x1b8408c4221916e 0xee01d86e50076 0x22ca08cc3a9203d 0x1b141d584e1089e))) (q (q (w 0x2ffc5cf856305f2 0x24b46d188550d32 0x24ac4988925126a 0x1eb43cf891f1136) (w 0x1ec44ed87af0fe6 0x3de213bcdb50b76 0x1dfc13b83dd0232 0x36d414d85bb0f6e)) (q (w 0x59c2558c1d1b4a 0x90c008800d00be 0x3e24782803b0296 0xcec5d490208233) (w 0x90c08c865d1dca 0x28f441641198b6e 0x20d481588431b72 0x307414d85270242)))))))) (q (q (q (q (q (q (q (w 0x44006805f02ce 0x3c1401d85b70486 0x9de08c85370a5a 0xec13b8ab50a4d) (w 0x9de08c85370a5a 0x26ac7bc8a3d203d 0xa5414d86792042 0x1e1402c805f02ce)) (q (w 0x46429b827701ca 0x1bac782803b0486 0x5d40bb8ada8233 0x9fe2528b9c84ef) (w 0x3de433c8cf5203d 0x3c0c2c98c1d0536 0x44006805f02d2 0x1a645498c4c8757))) (q (q (w 0x3de480d8679203e 0xeac56d81651356 0x1c840e9427784ee 0x5c40b48f030b26) (w 0x2b6c12185b700be 0x46413b852d0c46 0x46601d8f890486 0x28da0b4c25b1421)) (q (w 0x27c41c342778746 0x113e37181188757 0x164c629829b1839 0x4084781901b203e) (w 0x604008805f0cf2 0x15a6227803b0486 0x90c2b4815f0cb9 0x25a22b4c03b0b6e)))) (q (q (q (w 0x2d02311c64b0ca2 0xccc17a80f903fa 0x1edc3bf83df0676 0x12ec3e787970b7e) (w 0xa6c2388b9d094a 0x406c33c8593183a 0x60c02f90211e06 0xec12185691e3a)) (q (w 0xbd62278f890232 0x10442858bfb03ad 0x13dc10589c90e42 0x18402c805f02be) (w 0x2f1463b86011ac6 0x14b42db812d0cba 0x39ac07e8bfa8ad3 0x36c42558c011326))) (q (q (w 0x33142c989c90242 0x16402f8f0308e2 0x15a40be8e150306 0x90c17a852d0a6e) (w 0x46401d8f890b6e 0x34440eb40fd889e 0x36c4053814704b2 0x3b646a18b650a4e)) (q (w 0x39406e80e3001a 0x4647c485b702ba 0x90c227803b01fa 0xaf409c81d485eb) (w 0x300c33885df0c6e 0x15a64eb87b68273 0x129424b85bf052a 0x96419d87cd0272))))) (q (q (q (q (w 0x164c6d88ed90672 0x14ac6a18f030cf2 0x3740728bc505ea 0x90c07e800d01c6) (w 0x46401d8f890b6e 0x5c458d40fd889e 0x3f437081188273 0x406a08cc6e701fb)) (q (w 0x1048108f7909fa 0x23147ec902a82e3 0x11c413f8cf885eb 0xbd4810901b0cf2) (w 0xa546d2829b02e2 0x197402c805f0956 0xd6433a803b0636 0x3c1436f827b0b6e))) (q (q (w 0x90c08c8f8901fa 0x5c62f58ed88233 0x46407180e51996 0x1b942e780fd0076) (w 0x11642b9403b81fa 0x3f626484a081c7 0x26b408cc64b1369 0xe1217ac03b04ff)) (q (w 0x1df43b783db1122 0x113e12483a486b3 0x345a27ecaf11ab1 0xb122f5c215014a) (w 0xb1614b8299046e 0x1c6ad84f716a5 0x1be60038d348cbb 0x1a4c2fd8e0f0669)))) (q (q (q (w 0x29c4f945fb9abe 0x38746ee8be08e93 0x12823c2c1c51852 0x2984007479780ba) (w 0x41c0c747db9b2a 0x546e88b349123 0x80471a489b966e 0xfd41fb849a9167)) (q (w 0xa6c14a8b28918b 0x14ec2a088c293af 0x1f9c2ee8ccc9187 0x13142a188c28fcf) (w 0x27ce0c781ce9187 0x19a2084c35f0211 0x3512512c5dd0bbe 0x10e42134a37824e))) (q (q (w 0x24242c08cfe94c3 0x1fd2552c95f10b6 0x79c6af47f5984e 0x2ad620f8ce91a5e) (w 0xce2552cfe51549 0x149c29486910be2 0x2c6e274817e95a3 0x27da597c4eb17e1)) (q (w 0x52c58c49f797ae 0x2cde1fb8ece966b 0x104a5a0c13d0261 0x150c2a089a312b2) (w 0x2ea62a18f0a96a7 0x2f4e52584751289 0x23e25ebc4171499 0x231a5fdc8fb0c86)))))) (q (q (q (q (q (w 0x335a463c8f90c9e 0x1a646534bfd824a 0x159c2e44c018752 0x309e1d48b2c8acf) (w 0x1b5419d8697194d 0x10846364c4d8db6 0x245c613891c98a7 0x390a613c853122a)) (q (w 0x18242fb8c6d8462 0x8046b44cc59e1a 0x2fe42758be6998f 0xdbc36d4cd78a86) (w 0x2f745ea86090d6a 0x34165d5870899bb 0x342e28385130d29 0x349e0b5816f0f69))) (q (q (w 0x128a69ac2531a19 0x25442094d4188c6 0x28c0d24d459336 0x3eea6adc12b1aaf) (w 0xc6c5c48e4f0532 0x36967d389789afb 0xf7c3bb879f0ac2 0x15d45768d7d13ae)) (q (w 0x393c14c88c693af 0x14a436f8b8915a2 0x2fec547901c918f 0x137c29489d7118e) (w 0x149c28385b3081e 0x1934491440f8dbe 0x103c4ebc92d118f 0x1e7c2b08f12881f)))) (q (q (q (w 0x3f0c1eb4d7d8eee 0x24ba1ebcd7d1402 0x2154496893515fe 0x164c15083d71206) (w 0xcec5688e4f16ba 0x103c5ee86d90daa 0x604002805f084e 0x14a426f84f50d0a)) (q (w 0x67c0ce8ddd0a4e 0x6b40d981b70372 0x52c37386df0aea 0x9241ce88d28303) (w 0x204440f880908a2 0x164c14e880f102e 0x23e20cec29b052a 0x193448a43d78c9e))) (q (q (w 0x239a408c909081f 0xaec7dd4a0195da 0x35f6321892e95db 0x2bfc47d4dad925a) (w 0x2bfe48088f910a2 0x26dc4b886ab1301 0x6062e281809b6b 0x54c2c9819d089d)) (q (w 0x352c44e80171492 0x355444c81e30f72 0x113e0d081250256 0x3556453864d002d) (w 0x14a40d284f50056 0x1b9c36f844f0a4e 0x6042ba81b70372 0x904578444f835a))))) (q (q (q (q (w 0x19bc032829b07be 0x17145e5848308ea 0x2b5c1ef4af19526 0x342c71a82d30536) (w 0x141c29185ed0f9a 0x38f430c8af10b66 0x17145128b891bba 0x3eec2f6c6df1526)) (q (w 0x260256bc6e71022 0xb4c1ab45ad8b5a 0x11d41abc31900ca 0x342d981050906) (w 0x117c03b8356820b 0x3c082840d0a2a 0x117a03bce3d0562 0x99c032410588ea))) (q (q (w 0x8e403b82cd04e2 0x1fcc37b862d0cde 0x1a5c3bb87790ed2 0x2a4c2d68ca707b6) (w 0x28945c481050aea 0x17144148ad71022 0xdcc37386df079a 0xd5e32389b080ef)) (q (w 0x1fcc81983cd9f52 0x15d454983db0ef2 0x214c6d0891688bf 0x242c48a8809123a) (w 0x20a403b845f0907 0x1b7c09681a113ae 0x6e40d981b70dce 0x117e79f800280ef)))) (q (q (q (w 0x1b7c6ee807714de 0x1456402847080ef 0x1dc79d85c50dbe 0xb42404c181089e) (w 0x19414a8b1704e2 0x2b5e577838684e3 0x3f6a2bfc57f12f1 0x1fcc2bf855f02a6)) (q (w 0xf6c3bb87790f3e 0x3f1c2d6852309be 0x1abc36a8ad70be2 0x2694119836f0446) (w 0x2d74138824104a2 0x61a138ca93000a 0x194432806780ce 0x2a4c56b82410492))) (q (q (w 0x21945968866934b 0x26942d6857f02a6 0xf643bc87330fe6 0x2a4c13880031652) (w 0xe0db8483036e 0x20fc138c6431081 0x2fec00183410907 0x41437385751012)) (q (w 0x6e40d986df1bba 0xe0c0844f00ee 0x90439b806700c9 0x114435588d30f4e) (w 0x248c49a81530746 0x240c4928855125a 0x1b9c36f85750006 0x6e42278181020a))))))) (q (q (q (q (q (q (w 0xc04d845e8007 0xe22786df1bba 0x1a142138ad10da9 0xc09685270a52) (w 0x113c002818100ee 0x15fa001c6df1bba 0x29ec6da80678ac2 0x6b400140778fe6)) (q (w 0x17f45e58b4c8007 0x148c283868d0b66 0x41651286df1bba 0x2f2c5a68c571aa9) (w 0x149c27a85070b66 0x60651286df1bba 0x2ec227ce5d0cdd 0xbc7dd8d170156))) (q (q (w 0x1b9c00181050302 0x1b7c5128b891da2 0x1b7c51285150b8a 0x191c43341058b8a) (w 0x1cec3f98e4d154a 0x40e45458fb11a2a 0x342c0778a1d0d82 0x149c0868d370d2a)) (q (w 0x78421384f50be6 0x15d468b8d2f1692 0x1b9c00186df1bba 0x3be0828abb020a) (w 0x7aa0c0c3cd1211 0x96c2ec879b045a 0x13ec2738c8f0602 0x36d40f5c3db0dea)))) (q (q (q (w 0xe141c380d503ba 0x29ec3f980770eee 0x3c2439d87390ed6 0x19d45498a911a2a) (w 0x77636f86e70302 0x117e01580270a51 0x7744eb81cd0156 0x15d40c080ef00f2)) (q (w 0x3be08280030dce 0x1ce44bc8f8312d1 0xf741d287770492 0x404c1a08ad689cf) (w 0x2cac14f81c91082 0x39a468a8aff09ce 0x31347688d170b26 0x19344b8429f9526))) (q (q (w 0xa7e14f84e7936e 0x24d42bfc62f1cc9 0x2154492892d1246 0x1aac43245f3925e) (w 0xe1c1d1885b10ba 0x3ec439d876b14f6 0x15fc44446ab9a2a 0x21fc43e88871092)) (q (w 0x43412086aa8aff 0x13d41f48527052a 0x2d2476881e10db6 0x15fc55d86e71a2e) (w 0x1b7c14f85f32072 0x3540f5429f8dce 0xe1c03b838503b6 0x1ddc3f9876b1526))))) (q (q (q (q (w 0x3c2406ac73b0e72 0x3ef20f5c57f1a2a 0x1b062d68db50876 0x2ac0e685f303d6) (w 0x19d414f807908be 0x3bc0c086e70dbe 0x1b9c0018575020a 0x323c120819c81df)) (q (w 0x1ce43b58777070e 0x2fd47db41058e76 0x20c2c985ed1fce 0x5f42ba81051e12) (w 0x2a4c5488d150dce 0x1f7c2d9417d8dbe 0x2b5c283819d8482 0x5f40e488291bbe))) (q (q (w 0x1b7c5498a911a2a 0x9520bec00d0dce 0x1f7c33782670576 0x377c28385b31796) (w 0xa7e00685c50396 0xa7c4eb817d09cd 0x2b920bec6e70dbe 0x1cec39c87f30eee)) (q (w 0x1b7c5498a911e12 0xaec7278e34853f 0x73409880af0a52 0x2be00680050396) (w 0x2bc4eb829f0d81 0x1b9c2ba817d00f2 0x171436f8a251712 0x14a45a086d8815f)))) (q (q (q (w 0x20145dc84270d0a 0x20420beca250dbe 0x1b7c6ee817d015e 0x1437380030b8a) (w 0x3eda057c0ef001a 0x1de41ed8fe70102 0x43429384df00ee 0x2a4c68a81051f62)) (q (w 0x137c03b8778853f 0x7244148ddf07b6 0x1b7c54981dd053e 0xa7e2bf8d150dce) (w 0x29ec03b85610ee1 0x1e943f8806680ef 0x19e1c3876f0ed2 0xe8c42d80811001))) (q (q (w 0x1dc39d8f0900ce 0x141c2d987df0482 0x72c0e68ddf09be 0x1b7c2ba829f13ae) (w 0x15fc68a800d0dce 0x1dc26f8dde853f 0x3c244eb873b0396 0x345414f807903ba)) (q (w 0x3436f85750afe 0x19a0eec6df09ce 0x14a426f8e4f160e 0x3ec42c9810d0a4e) (w 0x15fc68a81050106 0x67403341059526 0x377c033c4df0a0e 0x7ac62681050392)))))) (q (q (q (q (q (w 0x1b7c33a85751526 0x34540ee800d0dce 0x20c2c941058afe 0x1cec1f48f091c6a) (w 0x1dc36c86d51c9e 0x4c426f86850a52 0x1b7c0e581cd1bbe 0x15fc68a800d000a)) (q (w 0x7ac03c810480ef 0x19d42ba80770be6 0x1b7c81c81dd0dbe 0x1b9c07780af0302) (w 0x1f3419c40778006 0x2be29385290d22 0x5c4538f0f1151 0x3be086812f0f16))) (q (q (w 0x1a44082cb490671 0x332c077852714da 0x924076897881df 0x73a076cd150b26) (w 0x12ac3908619149e 0x1ccc3b587f301da 0x3ec4355873b0482 0x2bc08681211522)) (q (w 0x3bc18d86df0cea 0x4840e740ed8cb2 0x1a142948c9317ee 0x18545dc8427001e) (w 0x1466b88051932 0x171436f8a251712 0x25c478789808303 0x3b4086888f136e)))) (q (q (q (w 0x28945c48181015e 0x3bc2e286df1bba 0x3b62ba800300ee 0x3ec408680670a4d) (w 0x2a4c0f5807901aa 0x1b9c36f86750aea 0x1e12033c57f1a2a 0x90c6468bf70d0e)) (q (w 0x3bc36f80670be6 0x298c21340678aea 0x149c29485930d22 0x1e843a1810d205e) (w 0x16b46da84510f4e 0x223c4db89711302 0x3bc00280ed00ce 0x1b7c6ee80030aea))) (q (q (w 0x3d1c057406780ee 0x41206ac6e710ea 0x2ee444c8691025e 0x2e2406a88050302) (w 0x244466585c50dbe 0x2a2412140d58dce 0x309c31789030de2 0x1d0c3f880d5122e)) (q (w 0x53c5c387a70f3e 0x242448a891d10a6 0x1dc03388751216 0x377400186e70aea) (w 0x3ea44b440678dbe 0x19344324077879a 0x11c2076c85b01ab 0x17145128d070ade))))) (q (q (q (q (w 0x60603386df020b 0x20cc1548341174d 0x3f944b5880f1246 0x70c2ba83cd11da) (w 0x60403381c5037e 0x6760ad85608303 0x60636f818109cd 0x20420eec64d1211)) (q (w 0x6720c0c6e70302 0x265a0f5c9d50876 0x9266848d450c86 0x20cc154834f174d) (w 0x25ac407896f1246 0xe74153429f9fca 0x265449689b51362 0x11443f98777116a))) (q (q (w 0x1e8439d873907e2 0x2cb2153c9d503d6 0x205c40c880b073a 0x1e7c3a187f117ea) (w 0x149c26f819d0f4e 0x36940ad82a7021a 0xcec503429f853e 0x248c1ce82a9174e)) (q (w 0x3f944b5895f101e 0x205c1548f3c854f 0x11443bb892d1362 0xcec4ea87a10e72) (w 0xfa62938e45021a 0x7ac36a810d1ae5 0x1b7c1f484df0d0a 0x10a414f82a71b4a)))) (q (q (q (w 0x6fc0e18a8b0492 0x167c2ba85c5038a 0x19c08281810b46 0x1b7c27386df0006) (w 0x3bfa001c6e71022 0x14c415886a505f2 0x7a465185930a6a 0xcec3378ca70536)) (q (w 0x1b64232847b0902 0x38bc28386850b56 0x25bc6268cab0c2a 0x248c419839d189e) (w 0x25844b1893712be 0xc36f86750aea 0xe7462740678cb2 0x24b44da883f020b))) (q (q (w 0x7a63268181930e 0x24b440b84ad19f1 0x7a2124c64d130e 0x19c2ba8a250a2a) (w 0xc2d781ab034e 0x37c44ba429f8dbe 0x16bc0d4829f054f 0x286a14fc6df0006)) (q (w 0xe743bb87f1182a 0x109e32689b687d3 0xa7e36f829f09cd 0x2b5c3cf862917c5) (w 0x56c4b48fe707d2 0x15d428a839d12be 0xd7c0574429944a 0x248a28ac1211f1e))))))))) (q (q (q (q (q (q (q (q (w 0xfa2214c87d0852 0x56c1a18bf50e72 0x23e449689b5102e 0x25e21f4c64d110e) (w 0xfa61f4857f8c9a 0x164c14d82490f01 0x117c2408d170cde 0x5f42d580051692)) (q (w 0x184c71784f50a0e 0x145421483e9100a 0x1b9c2ba8a251712 0xc14f81d50dbe) (w 0x7ac4028eb68493 0x7ae4af8575201e 0x23b43428bf70485 0x7ac08681130a4e))) (q (q (w 0x1b9c4b0887d1066 0x28945c4829f0006 0x209c44041eb8dbe 0x23c44c38837176e) (w 0x221c46e881687d3 0x1ffc3db87430c9a 0x1b621f4c57f07d2 0x141c34285ab115a)) (q (w 0x2e2400188051c5e 0xfa22cfc6df144a 0x6f40f5859f0486 0xa7c2d785750492) (w 0x7ae36f8003054e 0x21dc44681051045 0x7ac27342499102 0x194c4d341eb8dbe)))) (q (q (q (w 0x96468885930c9a 0x5f4649800508be 0x184c71784f50a0e 0x15d40dd81e9100a) (w 0x10a40f585af0dce 0x28945c48003053e 0x3244af417d8dbe 0x3244c341e992c2)) (q (w 0x2a440f4857f1e1e 0x16ac2838527021a 0x15d40be84a508f6 0x5f600186df053e) (w 0x367c0f4c5071925 0x201430a8c991c5e 0x2e2428a85750492 0x20d2124c6df144a))) (q (q (w 0x25cc4bf8925020a 0x2bc0c0810d1e1e 0x7a400740af8a2a 0x201430a8c991c5e) (w 0x15d40778067015e 0x1b7c5128b890a2a 0xa7c0f5817d0492 0x193403340af8006)) (q (w 0x2ee40908bdd0302 0x16ac28385130a4e 0x5f4057847b09aa 0x7ac00186df0aea) (w 0x16ac15e88a280cf 0x16f42838593094a 0x1d0c3d685271f06 0x1e843d3879f021a))))) (q (q (q (q (w 0x25c44c0845117c6 0x19c4c7888f136e 0x15d414f81eb0382 0xe36f80030b5e) (w 0x261a033c6431311 0xc03b40af8c86 0x3be32785928007 0xe37380031021)) (q (w 0x1de43cf87f30c49 0x3f1c56b8c8b0eee 0x25bc4198d07069e 0x150c2a28541073a) (w 0x25c44b2895f1246 0x4162ba896112d2 0x5f636f80030c9a 0x26d441f84810b85))) (q (q (w 0x17042a18545169e 0x14b44c38997125a 0x4120bec00302fa 0x5f436f8003079a) (w 0x5f63268986820b 0x6060a983a311a5 0x2bb43dd41e988a2 0x92600185c103d7)) (q (w 0x1b7c12481ab0b5d 0x41214fc077020a 0x3dbc3d342498492 0x7045f1815b1026) (w 0x25844c38bb71102 0x15d412485af12e6 0x1dc14f81050dbe 0x257c6518922820b)))) (q (q (q (w 0xa6c36f852d12e2 0xa7e326892c8493 0x16ec3db877f191e 0x924213852d0aea) (w 0x16ac23d87bb0536 0x414001850d0b6e 0x303c81942498dbe 0xf344b88923073a)) (q (w 0xc29685750492 0x7aa124c6df020a 0x4142db85ab08f6 0x924001850d0dbe) (w 0xe373881100ee 0x2532082c34715d1 0xc0f5c9390c9a 0x3cc408989ce8007))) (q (q (w 0xa9e79489788493 0x2ef21e6c47b1145 0x37c3f743e98c2a 0x10a61af8eb4884f) (w 0x2f8a228cf3b1675 0x5f44b0447b9792 0x7dc2ee8c7482fb 0xaf414b44d58bb6)) (q (w 0x145652e81948a27 0xe122bfc4071869 0x2814497459f9e42 0x16b641483de8b57) (w 0x16ce48a8643122d 0x22fa2e0cfa112e1 0x170e4d888891f8a 0x2422f6c1f31b89)))))) (q (q (q (q (q (w 0x193477d40918432 0x18be1078fae8be7 0x109621282190bf9 0x78a348c1bd06e9) (w 0x14345dc46a584a6 0x3d8c49646ab8a0e 0xa6c52c46c190aa 0x1dc651081a48e6f)) (q (w 0xc5dc86ab1c15 0x1e06591896e8d57 0x25bc3c2c64d1369 0x123c2458bba8f37) (w 0x65c24685bc891f 0x1e9c3cf87430f5a 0x3a1a247c48f0ac6 0x2b623efc3391b9a))) (q (q (w 0x351c19c833b05a6 0x18e477847ef842e 0x20066fc8e8b0c12 0x158a404c0271dbd) (w 0x1644355480f94f6 0x209e1008e5c8d57 0x2902451c2950b25 0xd8c65248ad8c2a)) (q (w 0xda461788ac917f 0x22b638281f50c2a 0x40da46ec1ad10a9 0x22ec34a491185ce) (w 0x25d615d85929177 0x234a0c0c5810301 0x39bc5e348d382a6 0x150c36c49a59da6)))) (q (q (q (w 0x28860148222940b 0x2c92520c5910b91 0x131446285430b22 0x2ac14b4a4f98ca) (w 0x15ca544c2231c6a 0x29ec2b04aa589d2 0xd8c6cd4ad18e76 0x3d9414a436986d2)) (q (w 0x27547954ad78526 0x1fc0cc4ad9832a 0x2bb622c8a4a95cb 0x1f6a37cc0270df1) (w 0xcec7a747db917e 0x2bbe22f8ab4917f 0x2f7414283111d85 0xdbe188836e95e3))) (q (q (w 0x2bfe3048c6d1bc9 0x322a583c4cb1ff5 0x164a591ca0b139a 0xf6c19d829b1bce) (w 0x1b62595c3dd1e5a 0x17f259dc3551c56 0x3e546ac4b418ba2 0x23c2504b5d829a)) (q (w 0x2ede1728ed8970f 0x33b2553c127154d 0x184c65f4bbb825e 0x3b0a5e4c6db0db2) (w 0x2f2e19985270616 0x3e12607c0631671 0xaf440d4c15846e 0xd547158e8a984f))))) (q (q (q (q (w 0x14040658782985f 0x14062798b968197 0x8ea3c1c6b117b9 0x350a61acbf304e6) (w 0x27ea45bc007116e 0xd844264c4d80f2 0x30a4121436786ce 0x31b604d8d209853)) (q (w 0x3a12646c34311f9 0x111401f4c93801a 0x11162bd855e807f 0x3eca42cc85916c9) (w 0x27c0f24cbf811a 0x128a676cfa519af 0x160446e4cf99942 0x17f246ec57b124e))) (q (q (w 0x376c0d24d59842e 0x368606184dc9ae7 0x36d609581251139 0x164a6dcc6331119) (w 0x10ec2b24dbd856e 0x3c0048e9c8877 0x37166a985929b87 0x372614686df1681)) (q (w 0x374631c82690e11 0x10664628419142d 0x19266cc61519b1 0x11745ce869d013e) (w 0x1c243668a1e80cb 0x379e3048fca9bbb 0x2c2a500c8291401 0x178416c4e0f85b6)))) (q (q (q (w 0x17445ea4e1597e6 0x282a710c61514fe 0x3852715c15b0876 0x234270acbdd0f06) (w 0x18e46fc82b11e7e 0x2f743598e211dfe 0x18dc46a88ae91a3 0x3ae4009800f0012)) (q (w 0x234457e8c3517e6 0x3f2c71085e10d66 0x22be5ee87830c12 0x4c007800915b5) (w 0x18e466c86b311a3 0x289433486db0daa 0x289431c88d097e7 0x234266ccbf30c2a))) (q (q (w 0x23465f98615144a 0x19bc46882b11e09 0x113c78248d199b2 0x185411186e30cc6) (w 0x234435986d906aa 0x1e468b4cd997e6 0x1ddc39c8f091aa6 0x406c33c8cb507be)) (q (w 0x345a65ac6331e06 0x32d47828d53014e 0x19bc384829b1866 0x18544fc822319b2) (w 0x1b841aa833b03f2 0x234435986d9061a 0x1b8c5128bf30c26 0x2fce521838691a3))))))) (q (q (q (q (q (q (w 0x234265ac09d1e95 0x261a468c8c5115e 0x16f466cc9850c96 0x19e2717c77d0f3a) (w 0x12947178e3187b6 0xe5445788d1098a 0x39361e484e29c73 0x2bf2728c6e30795)) (q (w 0x393472881fb1faa 0x234471c833b1e16 0x228442f4e39915e 0x407a728c927121a) (w 0x406c71886790736 0x1b8c36c8e2f0676 0x12940fd8afd0d62 0x38be2718f0b098a))) (q (q (w 0x2bf461986b11a09 0x38bc79d8e318982 0x22bc4688f0b1c72 0x7dc7018afc9c5f) (w 0x7de4688f0b1c5e 0x1b62701cad91215 0x380a717c6b3061a 0x1d0c3718e039f62)) (q (w 0x38e625285bd0f6e 0x243272cc10d1639 0xc24124839b0dc6 0x249c42f88f1106e) (w 0xd941aa8e591c72 0x1b8468286d90a0e 0x18cc57e8e2f1c62 0x7dc0fc81fd0d66)))) (q (q (q (w 0x7de4688f0b098a 0x922103c5e1040d 0x249c47888370612 0x1b5456b8f048bc3) (w 0x3934788826904de 0x1314370830d16d6 0x3c2c1038d050db2 0x34845b24e2f8aea)) (q (w 0x43403c82d31776 0x1da47d88f09070a 0x197a5b2cd150e72 0x2d92718ce5107b6) (w 0x21fa5b2c269072a 0x2d9442488810afa 0xf245be8e310eee 0xfa437086e309c6))) (q (q (w 0xcec1ca84c51c5e 0x81c68286d9061a 0x7dc79d85751e16 0x33e20fbc8d1115e) (w 0x348c72784e3800a 0x81c36a8667052e 0x3c0c2c980a71a9a 0x386c0eb4b658dc2)) (q (w 0x3502717cd9b1a0b 0x35066618031000a 0x38c6003812918ed 0x358a71ccaa71b95) (w 0x38c471c800d025a 0x2c26b1c6d51a82 0x358c09688591a0a 0x13142648afd1c5e))))) (q (q (q (q (w 0x1b8437184bb0982 0x2eac1f48f3b0dbe 0xd7c1aa86d50cce 0x21667858b650db2) (w 0x7dc42c8f0b040d 0x11c4103c8af11a2 0x3f9c4914859915e 0x115c724824c915f)) (q (w 0x82c71a80aa91a3 0x53c6574b659562 0x3416264866e9757 0x16ea6b1c6671bf5) (w 0x18343384dfb8af6 0x31a61868c689c5f 0x1b6a718c3631fed 0xa4a1b7c6d506de))) (q (q (w 0xbca510c2951442 0x15f42b14e3981ce 0x393610c8fa49c93 0xa5a117c22f0e89) (w 0x1d160538d3b0f9a 0x19a414d85ff13bd 0x304c14249df8cde 0x250c2504c139d16)) (q (w 0x1bdc30f85629ca3 0x39965828d909cb3 0x366a1b0c36114ed 0x126a734c3bb076e) (w 0x1f845c24e6f88ea 0x2d3c5924b858eee 0x13f61cd84fc9ce7 0x392273ec12514e9)))) (q (q (q (w 0x12cc5354e4982a6 0x3f142b144b18962 0x29ec2ba859512f6 0x150c35544b38e76) (w 0x18941c34e85977e 0x1d363a685609d0f 0x1ed274bc2171f11 0xcda74ec16302ce)) (q (w 0x9bc7f54ea39d2e 0x3ad618682931b5e 0x94c14c809f00ed 0x29403b4eb79d2e) (w 0x3a8c1718e97058a 0x3adc17587b51336 0x38d2751ce970672 0x1f7c6d74eb7846e))) (q (q (w 0xcb44a88feb1d6e 0xb426d7cea30656 0x94c71a8299011a 0x94c02c83929d6f) (w 0x25440138c9703e2 0xc34751832b065a 0x3ade0fa8eb6992f 0x325c75b87df0531)) (q (w 0xcb44a88daf06a2 0xf6a1a8cea30656 0x1640bd49cf939e 0x20241c981a31d3a) (w 0x266c37482c51d6a 0x7e4751832b065a 0x3e220d1c351049e 0x19344b542c5951e)))))) (q (q (q (q (q (w 0x3b9c3da82c5013e 0x26c475188090346 0xd4674b8330858b 0xb160d182c50716) (w 0x3f22404cee50f69 0x3a8c0d1895104a6 0x8544044c97858a 0xb140d18253192e)) (q (w 0x49c09787b48347 0x26dc2c08864858b 0x246c1a189029013 0x36be0a78864992f) (w 0x3a764bd815b122d 0x2ce433380630529 0x26c0968d53196e 0x1fcc66983829d47))) (q (q (w 0x18e45554eb58ed6 0x290c81f4eb783e6 0x3b4616d8f231d9f 0x3d6a769c2b71a49) (w 0x388a76fd03f029a 0x284c0538b9d00be 0x7d4053835518be 0x1a746918d1c9dc3)) (q (w 0x35ca68ec0a7000a 0x348c0f18259024a 0x3bb668e80a71a9a 0x3a4c7278d7304b1) (w 0x118a749c0a71a36 0x393c59984a30ae2 0x3a4c25d8667052e 0x34760538d1d1dda)))) (q (q (q (w 0xa647118e4f1a35 0x29c3048ee11a3a 0x2c0268ec1f903ea 0x1d7c3ce87770b7e) (w 0x10f426e4b018eca 0x7d422186169c47 0x316a749cdef0dae 0x2ec60ad87a11762)) (q (w 0xa12626c10d1899 0xd0c42189bf0aaa 0x25544cf833b0682 0x3bc608689fa9ddb) (w 0x8046af4f11933e 0xc841be83da9e27 0x26ca113c227045a 0xa642c9437d8c86))) (q (q (w 0xd040898a9e9e2f 0x3c9e1a0884e9e3b 0x3e223ddc9c70f75 0xb8c1958ef30c2a) (w 0x384617685d11c22 0x3ca604f8c1300ed 0x185c20484431db9 0x3b7617182ed1de6)) (q (w 0x2acc0584f2b8656 0x3ca479582930562 0xcac17182ed1c22 0x2c2708c253065e) (w 0x50c1498f298562 0x192c4a64f2b85c6 0x2a747f14f2d8f1e 0xbac0f2832f0f7a))))) (q (q (q (q (w 0x170e2e1897a8f7b 0x28ee1ee8a3b0405 0x23860bf88e11979 0x3caa3dec12f0f79) (w 0x304c7824cbd84a6 0x32f417682e30dc6 0xcbc3de832b1566 0x12842e38ab89827)) (q (w 0x3cee28484f6997b 0x2a3c14882391db9 0xb8c1768ef31c22 0x94c609832f0656) (w 0x3cec36c432b8f7a 0x15347ea47bd99ce 0x362e6c589268a9b 0x12be6d984af1311))) (q (q (w 0x304c371832b1575 0xd7430a8ef28657 0xcdc7758e2c9827 0xbb4058835d1826) (w 0x264a171c32b05c6 0x2242e142ed8c8a 0x25ac4de88671112 0x7ec6088c348113)) (q (w 0x30461aa8ff08b87 0xb9c35788bb1931 0x1b3445d4c1386aa 0x32666f389509177) (w 0xfaa708cb971a19 0xa54758824f06d2 0x3d0672786709dd7 0x3d1e64980c31739)))) (q (q (q (w 0x2d6a7a5c51f1979 0xa3415c8f4b10de 0x3aea5adc243042e 0xcdc1998ec10416) (w 0x38cc3438e2c9e9f 0x351c105830b206e 0x1b0c19b83331d06 0x21f2716c24306b6)) (q (w 0xa4403c81a11dbe 0xa4608682d3065e 0x4b43728fb110f9 0x1a5c37987fb0e86) (w 0x3f941488e1d1cf6 0x25c442d839504d2 0xf0477a83eb1bde 0xd6c0fc82ad1c66))) (q (q (w 0x2424716810d0486 0x25ac10b89c48523 0x110c5a08616938b 0x2cec185851f0dae) (w 0x1b0c1598d971222 0x37c49c835b1566 0x257a741c2431c3a 0x25846d980c90dca)) (q (w 0x7040d581c510fa 0x1b7c484897107a2 0x3a0c1f58f812062 0x90c1ad8291138a) (w 0x3dfa148ce2d021a 0x7824e2cd9b0416 0x4840e88ed91752 0x27c197824306b6)))))))) (q (q (q (q (q (q (w 0x2c541498a690132 0x304c4e283c104d2 0x134c77a8ab30b9e 0x2ea6121835b07d6) (w 0x39ec37f83151bdd 0x3bd41f58ba92062 0x302a37fc24306b6 0x3d2c6148b5b15ea)) (q (w 0xa346f786b51db2 0xb419782171cf6 0xae4121835b1566 0x107c65e4af58566) (w 0x2d6c0138cd696b7 0x2cec1858e93153a 0x2bd470e8e3701be 0xae615c824306b6))) (q (q (w 0x32442218d5f0c2d 0x90c1ad8e371676 0x1acc6ca46178ba2 0xae430b8e7b051a) (w 0xacc121835b1566 0xa343578d948573 0xae44888e1d1cf6 0xa4437f82b3055a)) (q (w 0xd6c55986c31c5a 0xfdc25142918486 0x11cc25042b987ea 0x38145f844738946) (w 0x410c2a18a051496 0x684054801100ba 0x185e016835b1566 0x281237fcecf1729)))) (q (q (q (w 0x37c121835b155e 0x90c2a18e2895eb 0xa461488aba96b7 0xcdc169810d0dfd) (w 0x2f825d4c35b1c3a 0x3d747188e1d0886 0x150c59d4c0b85ce 0x3a2c57a90489853)) (q (w 0x387419b80df155e 0xa44121802506b6 0x3a2c333868a95eb 0xb94173830b13ca) (w 0x2a02345c35b065e 0x2acc57e812d0a3e 0x2dc474586b506b6 0xccc194802d1932))) (q (q (w 0xd6c32c82cb0d16 0xc547458bc68597 0xd6c1658c6f060e 0xb47d18ebe8597) (w 0x3502345c333178e 0x19bc73c86e50976 0x3e8c13a8cc3134a 0x31bc34590371ffa)) (q (w 0x1a2e1ad8ab30d86 0x2acc34582c10319 0x2bd412182cb06b6 0x90a165c2910b26) (w 0xa4416582c71c86 0x1a2e38282428597 0xa42165c2910596 0x2b244b4468b8d16))))) (q (q (q (q (w 0x20c801873b0ed6 0x6e442d887d1b1a 0x1a2c4b881cd038a 0x20e16589090b26) (w 0xb2c041802512c1 0x19dc10140838b26 0x29ec3f98385033a 0x282c0ad873b0ed6)) (q (w 0x43462d419d8af6 0x3bd431189668597 0x20c15d824306b6 0xd6c121468b8522) (w 0x26967198e5292cf 0x3ab40e880990941 0x3b845fb813f0a3e 0x31a418a83bd0666))) (q (q (w 0x259c77a8a7708de 0x1ee2564c2430576 0x21ec2b988a9201a 0xfe400a894102f2) (w 0x5e62a785550b6a 0x250449e810d1761 0x1a1c57e8333120e 0x1bac56083cf0d5a)) (q (w 0x307406e8148879f 0x1c1c2b984050a2e 0xf3c3728ec30d7e 0x125424b817917ee) (w 0x40b422084a50976 0x26404f80a50cde 0x2c5413a8a6900f2 0x366c1e08ffd04d2)))) (q (q (q (w 0x39c44d282431592 0x5e615d896714ee 0x5e40fa81f31389 0x27120bcc2bb1ce2) (w 0xf3e15d8e7103ea 0x293c5fb88bb0dd5 0x11bc18a85cf1cc6 0x9d41e789a51b36)) (q (w 0x5e42628f710cde 0x1a2c4b38a771dea 0xa4404182bb1ce2 0x3b720bcc6e30107) (w 0x31bc25e8c671bda 0x8d46b7429186b6 0xe2c1d78e610662 0x1b9c121835b0762))) (q (q (w 0x2ec0618a7c879f 0x16c40f042cf859e 0x185c77383930be2 0x7e415f82671ade) (w 0xcc4199821b059e 0x31bc6f6829106b6 0xcdc3de9044857f 0xafc19582eb17a2)) (q (w 0x1b9c37483cf0522 0x164c012894112c2 0x20c0bc824306b6 0x3b041718350804b) (w 0x90c1ad8ab3004a 0x3b8a012c08302f2 0xa243748ee70a86 0x397c60586b30d6a)))))) (q (q (q (q (q (w 0x85410b8ebf075e 0xcac198820b1cf6 0xd6c5598ec11e9e 0xafe2f88be082f3) (w 0x148c722832b0662 0x1ef436d8bf71796 0x1b8c1ad8ee50a86 0x20c01282430dd2)) (q (w 0xb3e1958336804b 0x92195c35b1c3a 0x20a012c0830dce 0x17440c943518dce) (w 0xebc72f8a770652 0xccc1a88bcd1d7e 0xcac75982e30422 0x20c1ad8ab30e0a))) (q (q (w 0x288a012c243004a 0x13ac041cafd0f2e 0xcc20c9c41f17e2 0x32041034211859e) (w 0x177c74842078912 0xd465c38a80859f 0x21621e7c53b16a5 0x102c63244058e0a)) (q (w 0x1106003875a8817 0x324a24ac007146d 0x94463644bd8022 0x153e0058f2c8a2f) (w 0x34ba2d8cde70b85 0x1c47145b59e16 0x7a62c081e88b87 0x385230bc6e315fd)))) (q (q (q (w 0x39c43dd46879bce 0x1afe5128b888d17 0x2ee2383ca251699 0x152c084475b9e16) (w 0x1eee0ff8dc28213 0x149a45dc1db1785 0xfe45e448e381ce 0x8be2ea822e927b)) (q (w 0xd424b3c0111e8d 0x18dc6ee4351800a 0x17ee2fd8b96934b 0x153a355cf0b0d55) (w 0x1b0c01d454f8022 0x185e6f386168077 0x238a400c1f91001 0x100c2f248e381be))) (q (q (w 0x22de09388b68bcb 0x2d922fdc41f0bf5 0x440c942b38566 0x28de3048da88327) (w 0x21ca527ca690b25 0xa6c7aa4a7d961a 0x144fe85b49593 0x35846af8d77083e)) (q (w 0x27244fa849e95eb 0x1a26344852293eb 0x19ba57fc15310bd 0x634198463b8c76) (w 0xd6c3618d67206e 0x10e415f4b0d8486 0xafc3708c36857f 0x1b6c814874f1c6e))))) (q (q (q (w 0x90c1ad854d0a86 0x8d42a18bbc857f 0x2d0628f8b40969b 0x2d4e01284891351) (w 0x2ea45b2c2171f81 0x219c48b89bd1112 0x7140dc8243004a 0x191c0124b8996a6)) (q (w 0x3f040124b899712 0x2e245b282109753 0x2ec6012824306b6 0x386463783af1619) (w 0x5e41484bb98486 0x5e65d88b890486 0x5e41f38b4d1771 0x90c1ad8b890422))) (q (q (w 0x5e2148c6e302f3 0x920bcc291057e 0x39e468b42918caa 0x351c1958a9d1a6e) (w 0x90c1ad82171dd2 0x413a15fcba916a6 0x2d0459d417982f2 0x411c1568d971222)) (w 0x387419b81791dea 0x90c1ad86c31ace 0x2d4c15f800d0022 0x5e60128b5316ca)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,133605495619790),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948714),(16,114910240563337),(18,12953509966),(26,3122240455364105195389349438561857214248787978),(27,247607957310063223079140941863),(29,1035928528602734689),(31,977373488317800582),(33,2535548817783202240660741470543901),(50,8080610766818475344011),(51,131956428595296),(53,1139543209829400749),(54,9150593986187239162008),(55,9150675063626660593871),(56,124806851911818),(59,1966286),(65,72846193301955953076748427),(68,623994323392716780832132300847),(69,1582191371073917348503010435743750),(72,1040428282691068039),(73,1040445877024596103),(87,15033311328),(88,1026919683100868776),(92,932341339932188702),(100,37782510941179011878084630),(101,16617236399593237087901235419493253126),(105,282270278373146871828672757766),(106,10469629980),(113,8117553796213210980506),(118,13825703964),(119,1425515),(124,76473487377727441545355410),(126,1085481322938507406),(128,65289853396423623583121544),(130,571996609764109550677863374870),(132,9187433412444143427720),(136,75264524651099022461124785),(140,16643981415),(156,986388934379659398),(161,1085468127255675049),(168,1121528814205796553),(180,2312442299146564760276648040136722),(184,614091710067995922969189040275),(188,16107708599),(189,8043492070650799120522),(190,15034073184),(191,8412728724089973891266),(192,4612095886679368613917),(196,9150593983438795243670),(198,1026919682631073959),(201,73451135912689123112640651),(206,309519770017737200168606097422),(209,1080966727188471920),(236,10847144907794660253702),(238,113262180786234),(239,203417369329699),(240,873790146729820294),(241,873792345753075846),(242,873796743799586950),(243,124804368777350),(244,37782879876059936313393181),(245,1687747),(246,873791246241448070),(247,873793445264703622),(248,873797843311214726),(251,626472924402976964624937893966),(255,107214464712872),(257,14020088509750865256508),(259,626472924403031007821271941312),(260,194620672491619),(264,1121499123901980838),(270,8523413684433464967302),(271,139104396050625),(272,599232500034115663481835536518),(273,1035927981128999046),(274,1035927981531652230),(275,792375319292005981896594251817),(279,277330306866150144393750085666),(285,1121528813870252208),(289,16644579511),(291,921139219441970303187357696050),(292,2398346975798534291481),(294,10994736874783114616842),(298,102266259734699),(299,95669055742090),(300,102266125508746),(305,63140865388219903370051416335550390344),(312,131951596757016),(315,309521584070576447957808668701),(316,8707655931444491026493),(318,4612095881731566329887),(319,16644882552),(321,206716307021912),(322,1121528813870317752),(328,12953509935),(335,12885549120),(336,1080969473349263407),(339,14631419994),(345,510089633608669632947941408902),(348,13893132430),(354,1080964526017429616),(357,5571353610007043366938),(359,130304208887976),(364,8892357587952331268290),(367,932352336927637648),(368,11289920815357093109778),(369,76171514141193877023252652),(374,15436914801),(376,837769598330101906),(377,1089971177462849682),(378,1117019163707097185),(379,1089973376620322962),(384,14020966716625669070901),(385,1094501716937072787),(388,8265123215508995563547),(404,8486331036855090684078),(420,1441187618846318617),(424,7674777888649368551563),(427,16106995791),(428,129361814882671981649944602),(432,8892199941622327533721),(435,8929093428119875035250),(436,75264044855604722401665196),(438,1121523315305160857),(439,75264192533143952200892568),(441,1116998273120780440),(443,1116994424628682904),(446,16241279089),(466,4611978784841981575194),(469,1589803657770385434),(474,8265010643666361106462),(480,869295894897729693),(486,132505983885488),(487,123709622419576),(491,12214255663),(496,14564114486),(500,1121528812863414441),(511,14794739153262386675778),(514,1139547611097399374),(517,1121528813467541680),(519,12482895930),(524,5132021626939096211228068603879628),(526,1966127),(530,127008761045127),(531,102266997989527),(532,136901480038553),(537,127243279833567804797796360),(541,1292583126337929242),(544,1035930730914758803),(546,12765709902292852555850),(547,1049431081818857606),(548,8892371093803075444872),(550,2028466290842674116885172300431366),(551,8892267494516890919078),(552,9187577558973267247304),(553,127007620407462),(555,12175328513094859710474),(559,14496686215),(560,981871590654828571),(561,119860459298954),(567,1085473625216540847),(568,1884366),(569,113813212414094),(572,111611974123661),(573,29319845736435871566487583),(577,16107372568),(579,1040445325389774995),(583,3579082731498452017178),(586,1035948324644380819),(596,1585333595798102089),(597,1085468127255666827),(599,1080987069696835665),(600,117269494288329120636485649),(601,5821678026451759021184166929186847),(603,7637776301465502171283),(606,96768768565387),(614,8412728724089973784721),(616,9298280542513307254996),(617,96768768532615),(618,127008962429102),(621,1080981022584717456),(625,981898531508961415),(626,1522266157712302098),(627,16913121404),(635,1089990970819895442),(638,2398342468351354445850),(640,1040451924338589843),(647,1121523865262686420),(649,1085463728604979342),(650,2066283055127776673814),(651,1085463729074856075),(653,1026940026213752974),(658,14497112214),(668,297135835857880420980431011864),(676,1026940025743884441),(678,1139547610023633080),(679,15436636306),(680,9187505493132019597506),(682,9187505488733100589209),(691,8302021240249109840075),(692,194075681103928),(693,133055739748507),(694,133603012305043),(695,1135039612752502985),(703,1008927827197239452),(706,123314123386407213708361757),(708,1950108668511100942),(711,2515266406971510306941989988876316),(712,8412728729038447247554),(713,1425454),(716,8412710713539151020189),(717,616566985867709923647262564412),(719,94906506713487256108621874),(723,116010826260627),(725,8855301932278463569979),(726,11807033199947460124720),(727,1135030266232520860),(728,9187573055923462873261),(729,16107651130),(730,118760544723082),(732,1139547609419415733),(736,9298086840439994327101),(737,8486344547653704138899),(741,13356465085861937627178),(742,14295441555),(743,1884387),(744,1982691),(752,4543799551110257259754182165364767),(754,626472622171585122908306514120),(757,7637789816663504404615),(758,1135039612752101545),(761,98967590600783),(765,601711403165244848336144744598),(768,73148498570856949995421830),(769,1441218405574451217),(771,13282160193960348811304),(779,1121528813870080169),(780,1117020816129196200),(781,9150666051479267508390),(785,1687655),(786,7708172341677700124820318760296474),(789,1044962122311000233),(791,1121523314097250473),(792,133055538405577),(793,9335174030106943537182),(794,13429734148749316948012),(797,1085481873164337325),(798,138554573168812),(799,131957301805227),(800,138554371711148),(811,14352071350785258668078),(813,4464621025927824416824),(814,1089990970483851399),(815,8043645193034236928064),(828,15436611648),(829,13651153631026661310546),(831,13651153631026661179442),(833,133056410804390),(835,76473745654671270729228504),(836,1103515514604028102),(837,1085489020795371696),(840,74960522092585459421347997),(845,13872496542212319518776),(846,114363102224523),(850,7158178969948368552070),(851,2515308503280075497729613917339700),(852,8276139231400080858977336694308914),(853,69521647356570215791575240),(860,1135043461982863572),(861,1135043461982863540),(862,1117027414004367540),(863,1135039612819579088),(864,475416126587161776662729973774),(892,133055537864839),(895,4611951758295274070038),(898,139104932995265),(899,9150670557827942711496),(901,14351864145614343323654),(902,936862532081139847),(903,6715330993791345016878),(904,16643981425),(905,14315123789751604543522),(906,14942159955973048975366),(907,15089733908562725388294),(908,15089887040847405711394),(909,309521584070576447955929595929),(910,3514655),(911,3547451),(912,1085463728873414795),(913,8412692695292820635790),(914,14094033031),(918,3449113),(919,3514649),(920,3547417),(921,3416349),(922,3514653),(923,6530440166308080459798),(924,3383583),(928,136905573728409),(929,3547423),(930,614088687458253926528391045258),(931,14647165183078376472610),(932,7637740263871517638790),(933,3187043),(934,12766119758996068589594),(935,1139547611231617208),(936,3186983),(938,3350827),(940,3186995),(941,1035946675645563080),(942,1121528812326486185),(943,3383607),(945,3449143),(947,3547447),(948,3383611),(949,3416379),(952,554655172496268449266531500182),(954,80273610948675),(959,3547457),(960,9298276038911934242894),(961,9335174030110903435477),(962,16643981391),(963,14942313105852063088706),(964,80273610948709),(965,711649014735487006),(966,15052993570294320398402),(967,1035908187906162790),(968,3187019),(970,3481935),(971,936862535571259531),(972,3187027),(973,16644685944),(974,3514721),(975,3383643),(976,3394610777814538117142),(977,1026942225236975816),(978,3514715),(980,127007687368839),(981,1089951383434608754),(985,2892097),(986,1080944184179867760),(988,702641815480746012),(989,8412526041763293757582),(990,9187568539678109270162),(991,9187577545775973195927),(993,3383659),(994,277331515939561726010775109666),(995,1116972981198831736),(996,14905473674646081077292),(998,136355079839911),(999,15906513073),(1000,157786428899408),(1001,3383667),(1002,3416435),(1003,3449203),(1005,5050884557257033510424541899374731),(1007,58639654561377445085495434),(1010,138554371571884),(1011,76171477306276165937881288),(1014,648580475862655057),(1015,571983612963129057768741756954),(1017,3416445),(1018,9150666051479267909830),(1022,9298244482376448442537),(1023,106394622638973023098249308),(1024,75264561580636857687212205),(1026,76171514199764864455123152),(1028,1134992875118633051),(1031,1878051628255887386),(1032,13825949754),(1042,684627416971264024),(1043,1067455378080784423),(1044,1116992773347090489),(1062,1089970077414260850),(1063,2066283061724846432270),(1068,9335174030109896605774),(1079,1121529362753642697),(1080,11678236702),(1096,4462655056206179551408873255616652),(1097,95667310641286),(1098,819735405792378934),(1100,837749804301860922),(1101,8412728721340858810515),(1102,864771402066083904),(1104,1441187618846343197),(1105,96768432914478),(1107,927821796849270862),(1108,981864992377716826),(1109,1008886590141939808),(1110,1121529364297031849),(1111,9150512907648506642489),(1113,96768768434215),(1115,1035941176275222675),(1117,262473513392659557448776220682),(1119,1121530462734590009),(1121,626470506145563418837789565122),(1122,13960339651),(1123,113262583439424),(1124,74962293182698311858643142),(1127,1950089428668301334),(1128,262466865186225998015146319882),(1129,27808651491857247890653213),(1130,1121523315976560841),(1131,596757225045801650684908077250),(1132,8929174493463661822102),(1133,1121528813870399686),(1134,7084265865370938335296),(1136,5132066196407472442731635341385922),(1137,14496981139),(1145,932356186829086859),(1182,75264524628593670587252920),(1185,100067437764751),(1186,1040451374650351820),(1203,932341340536184971),(1210,132504104607790),(1234,626472924402994984521878175920),(1236,16108011726),(1237,16242229362),(1250,68915634731086982579347628),(1251,1026942225639678146),(1252,113813011112078),(1253,16108011694),(1254,2629919),(1255,2398346976348290105366),(1256,9150621011629736509529),(1257,9150666047626010296409),(1258,1288079525166702614),(1259,13825998912),(1260,157784281120816),(1261,3449209),(1262,3088705),(1263,72846488431799449416114232),(1264,1896081970556502072),(1265,4464634536726975152184),(1266,1121523862846480534),(1267,4464634536726706651192),(1268,8486484160886587252763),(1269,1085481873164558512),(1270,8117553796212875042955),(1271,3088695),(1272,2892091),(1273,4462605538603796465946735408185484),(1274,71637267482341324170477710),(1275,8929264587446643253417),(1276,118761216139399),(1277,1040456872140914830),(1278,8523422702080093708430),(1279,8412670175645416308881),(1280,1116998272919207993),(1281,8855419025868775497821),(1282,136905574064312),(1283,455617246170867498827846647839),(1284,16108011627),(1285,1288079525166702606),(1286,932354533937168400),(1287,981898531575742554),(1288,282280554095039643588122443794),(1289,100615985512590),(1290,11437526296992653131814),(1291,981899081869263046),(1292,981899081869263049),(1293,11806479192865622130736),(1294,1135043461982617785),(1295,132506722082992),(1296,8486322025807343861928),(1297,72846193301955953345216706),(1298,16175112400),(1299,1288059732078305294),(1300,1135039612819472588),(1301,2629947),(1302,1445688469694595114),(1303,4611978784842518511658),(1304,1044962122311065775),(1305,136904768422041),(1306,2398346971950243561486),(1307,9298280541963484004524),(1308,176478126571600),(1309,37783211944481458322112560),(1310,37783396492986988710199325),(1311,1589821252104241226),(1312,68917073739274111866699970),(1313,2580767),(1314,3121499),(1315,29319845686888028321480733),(1316,1134987379708313724),(1317,127007553347786),(1318,9335079445721964413122),(1319,932341891298746414),(1320,3579082729848245289008),(1321,36574286156372784414244886),(1322,37783396492985339442855992),(1323,2629943),(1324,2398324453952576495638),(1325,1292563332980850710),(1326,1292563883072208918),(1327,2547999),(1328,1049465170840576134),(1329,1040432131183337622),(1330,569508639874179046496250413171),(1331,9150593954294085918775),(1332,932341891634380959),(1333,14315123807345938333762),(1334,824241204979908742),(1335,788217356300238987),(1336,842269348257251467),(1337,1597590),(1338,932341340804694166),(1339,1085473625686343855),(1340,2580791),(1341,3416411),(1342,7084369466306188484638),(1343,1139547611231748312),(1344,62871780463815627174445190),(1345,16108011715),(1346,127007485812883),(1347,9187582063123053093072),(1348,4665464295148688608783003817214086),(1349,16107421726),(1350,1044962120432017583),(1351,1040432130981970062),(1352,13825720350),(1353,1134992872366907451),(1354,8486340029205837258813),(1355,8929061886975671803965),(1356,1134992875118403645),(1357,113262583988288),(1358,15503745190),(1359,2398328957551734079502),(1360,842269899086766219),(1361,932347939015483531),(1362,990912328840593562),(1363,118761551487123),(1364,106114683740217),(1365,9150670557827942449320),(1366,1966183),(1367,134702658117778),(1368,869295345141883022),(1369,16711983288),(1370,8523368653385798598790),(1371,132505715417264),(1372,72543814295617704243101838),(1373,1966254),(1374,15033172015),(1375,15033811040),(1376,1135030266030686301),(1377,1080987070167130256),(1378,9298280542513239957673),(1379,932341891634380939),(1380,96218407903247),(1381,114363101986951),(1382,7084382987553988771984),(1383,209461327659064),(1384,1292583676697788442),(1385,37783396497499936803749944),(1386,37783396497499936804012088),(1387,8597218666330316988586),(1388,10552375365460568563734),(1389,126453636219014),(1390,2028404384168011861222355525255174),(1391,13872496542762679066649),(1392,9298275992726473170974),(1393,3088755),(1394,1288055334031769617),(1395,1116998267818156087),(1396,571996609764109550677930729494),(1397,102266461053066),(1398,1040451924406165709),(1399,8523368653385798639754),(1400,76171514204273961841918163),(1401,6752310067928769839134),(1402,69823878815972524306120878),(1403,76171218835662161023672476),(1404,1116994973847191595),(1405,6863008486290155315225),(1406,8892357580805304344770),(1407,8264843959346414444571),(1408,94002247481121952548454448),(1409,1441218405574565936),(1410,1589837195895308344),(1411,9335174030110903509197),(1412,96216797241383),(1413,18136064262251954405949466),(1414,869295345477451944),(1415,1116999922856960055),(1416,1117027414004408500),(1417,2398346976349900914710),(1418,103915594293390),(1419,96218677321870),(1420,11585073225236054728730),(1421,68917073739271363154796738),(1422,1026942225169916054),(1423,1085497268072218825),(1424,34458075586179676921987090),(1425,37782289463144991978414094),(1426,1085491220020134095),(1427,130872714015405558066536474),(1428,1080959577744744497),(1429,96722588838731328396992572),(1430,14020088508102268911676),(1431,1094501717541298383),(1432,10201194520),(1433,932336942758183047),(1434,11585253399457786454071),(1435,8412728727938801459403),(1436,127007486197902),(1437,1121515066753458342),(1438,7084252354570109820987),(1439,14094229639),(1441,571997214079711165617330774162),(1442,936862535503962271),(1443,132505044336841),(1444,14496882823),(1445,8855301946026721869968),(1447,1026944424662892738),(1448,8412728722990126612630),(1450,1085497267669557424),(1451,1116998273120706712),(1452,1121528813870399695),(1453,1013416031514189974),(1454,2398342468350616248334),(1455,1693488158186733624),(1456,932356186829086879),(1457,1085491219147604166),(1459,100617260679225),(1460,133605361385622),(1461,136905573990569),(1462,157786428899416),(1463,3579078226246335963158),(1464,9187564043225643098295),(1465,132502963167313),(1466,37781330205426611837419534),(1467,136904298872982),(1468,2066283061724846407694),(1469,1441220604597829661),(1470,8265123232005697019962),(1471,101167352135839),(1472,132505110650929),(1473,113647919311233919278841905),(1474,124528251687765581851271193),(1475,936862535235281035),(1477,4612172457219889520669),(1478,72846340898429289400500397),(1479,3579064711049407315990),(1480,3579064711049407315982),(1481,29319808829436374502596625),(1482,1288061931101593622),(1483,127007687565462),(1484,12765709902292852490266),(1485,62871780463815627778539664),(1486,114363102093451),(1487,3579082731499056414746),(1488,1085494518957400233),(1489,8892371094902654230704),(1490,932332544376094859),(1491,37782916774043986778587184),(1492,12953510062),(1493,10551947467966604615705),(1494,4612122915974116999197),(1495,1117027414004105366),(1497,114363102478471),(1498,932356186828890247),(1499,101167352160403),(1501,118761148833927),(1502,1121523865061089449),(1503,136904298954960),(1504,123709823778905),(1506,14094090329),(1507,8486331036855090659496),(1511,824256049930616982),(1513,1040453024588890319),(1514,1121523315976634537),(1515,76472970819354332942098626),(1516,114852565067372739238002739),(1517,1040455772629491847),(1518,1121530463808970968),(1519,8892371094902587007121),(1521,12765561280205473407007),(1522,74961665912330613857763511),(1523,75264118786709951224545474),(1524,1121530461929537689),(1525,207262304403512),(1526,37783174906860530037088278),(1527,193528073035864),(1528,127008090243279),(1529,1292566082363932698),(1530,1288072926217846801),(1531,1121530462130938039),(1532,9187573055923462799573),(1533,16107618358),(1534,133605159592083),(1535,14020088512500852293692),(1536,37783396492987538466078749),(1537,72846488431799447537066040),(1538,819754099772031030),(1539,16241279023),(1540,238046347968526),(1542,981886983818403975),(1543,1040445324852838539),(1544,9187573055923462529205),(1545,1121529913046130869),(1546,8929061901823307538601),(1547,15975371319019754184730),(1548,14497136663),(1549,309521584070553915114385768496),(1550,7158129430352400441490),(1551,277331515939597768003812868140),(1552,4381495706021261461097490666356870),(1553,86749319824808420141703193),(1554,114857140314784724117061689),(1555,8929309596504143314960),(1556,1121520014555783334),(1557,12765709898993713274909),(1558,73146875099735434166681735),(1559,9187564043223428407462),(1560,118761349963929),(1561,9335079443521531822237),(1562,1121528813870252205),(1563,1089990971088339142),(1564,1085494518957547718),(1565,132506655146185),(1566,3394610777812659052558),(1567,282280554205729115229634494482),(1568,136904701657289),(1569,132506990485703),(1570,132506990485680),(1571,226511274123320),(1572,1085495067505336465),(1573,130305953980587),(1574,1040456872139874319),(1575,4464548965583463874585),(1576,127008761258150),(1577,118761148637319),(1578,1135043461982617789),(1579,127008089751687),(1580,1089975025887764626),(1581,3579082725447916797974),(1582,851282596369686674),(1583,7637780809464249835658),(1584,1135044011537080521),(1585,1089998118048170185),(1588,136904768463029),(1589,127008089825415),(1591,1121502422705299632),(1592,66195846802871445708161179),(1593,4612172460518827057181),(1594,8560329705972183711912),(1595,8929061901822569136274),(1596,8929264565456209174663),(1597,136904701452438),(1598,136901546647641),(1599,75264524556531677361733805),(1600,1121521666105114818),(1601,127008761307241),(1602,623997044361412295409798979800),(1603,9298280542513911234761),(1604,1121523865061171353),(1605,1441220604597854264),(1606,8929043853335708835897),(1607,1441220604597854256),(1608,1139547610493149365),(1610,842273746773524627),(1611,9150449853946866901047),(1612,136904701403248),(1613,1135041812513849533),(1614,12765561280206010277917),(1615,1103514961828012178),(1616,8043712772873949134986),(1617,37782510941183410327478320),(1618,1121515068766748853),(1619,4612208486566060326968),(1620,75264192600716640590872729),(1621,616566985867709923647262564411),(1622,1135039612752437449),(1623,1288059732078313497),(1624,869297544769175725),(1625,4624899479266078854838976766886022),(1626,986402681496264843),(1627,127558852821199),(1628,1040455772629557383),(1629,11584893080700599877643),(1631,842269349196734603),(1632,932325396946477102),(1634,76171514199764864320585902),(1635,11437733490063571353655),(1636,819750800968704143),(1637,133605159788691),(1638,1135039612819472587),(1639,1121528813870244045),(1640,116009685147786),(1641,14020088509751536091179),(1642,623997044324460250020454170818),(1644,15436873824),(1645,1085497268072095913),(1646,5050916748232006472816148891484312),(1647,27808651491856696255627278),(1648,66499000698578623949652111),(1649,66499000698578620929720463),(1650,1044962121035997319),(1651,1089990971155439762),(1652,127008090218643),(1653,1044962120431968425),(1654,512565815771121345115649622159),(1655,113261912350774),(1656,13825916982),(1657,123708346933398),(1658,4612122915974116933661),(1659,13825671192),(1660,981898531508961418),(1661,9297978754048064987190),(1662,65894168840374084862853258),(1663,14020088505352482938909),(1664,1026934524561440903),(1665,37782916774043986845720624),(1666,1085497266461343889),(1667,8412728729037172129949),(1668,68917073725758914401157277),(1669,1094498969097773234),(1670,8486322025257252274310),(1671,12214657078),(1672,1085463728873414798),(1673,127007687565335),(1674,981870484633411611),(1675,837765749099577482),(1676,13872514559911175979096),(1677,936862535235526815),(1678,75264524651106718908276895),(1679,72846377854976078946623630),(1680,1085463729074946190),(1681,1049465169229701254),(1682,1040428282691272873),(1683,8855279415932480438384),(1684,1288079523287638030),(1685,114363102011527),(1686,68916852369334729495330955),(1688,9150670557827942441133),(1689,8265082710607321956496),(1690,69520134529876093897367686),(1691,873796744135131270),(1692,69520097636387947350704262),(1693,8043712770123626700938),(1694,837765749099683982),(1695,1026934526239301767),(1697,1035943376841785478),(1698,1080980472493310064),(1699,1040432681274695830),(1700,8080619775119255486618),(1701,7158124910807975280774),(1702,113812541137055),(1703,72846045570359781437407376),(1704,62568737280116233275170955),(1705,936862534161784971),(1706,113259496685702),(1707,932332544376094855),(1708,1040455772025577647),(1709,113810125045895),(1710,8892371089404491858087),(1711,127008761307302),(1712,8523413689381267292294),(1713,72846377854976078946623658),(1714,108864201736338),(1715,15369437304),(1716,11437499272096421175334),(1717,1044961022799634534),(1718,15369625702),(1720,127558852665510),(1721,6899870504772298784910),(1722,599232499111764944048062873743),(1723,127008760782983),(1724,13872514559911175979064),(1725,15532721526545035624504),(1726,131954281111616),(1727,9150454359204419666040),(1728,119860660609174),(1729,569511057688933808552142848134),(1730,1135039611141693582),(1731,1121528813870399654),(1732,1040445877024710791),(1733,8265006121920630620221),(1734,7600896314770914394139),(1735,8855274911783164182555),(1736,1585335794821431325),(1737,16643981359),(1740,74960522106096258035064984),(1741,8412526042313250930856),(1742,56826413423925238221193362),(1743,810742502202261534),(1744,8855446076609772716209),(1745,864790096045736000),(1746,16107913306),(1747,601696894284332867983982583872),(1748,1135039612819210412),(1749,851283145722814630),(1750,16107700288),(1751,702619822093230107),(1752,9335169526511208620205),(1754,864778549764112448),(1755,9150593986187641815192),(1756,9335137963375833579550),(1757,871585959134110393705593700449),(1758,132503030800430),(1759,72846340947976033335263408),(1760,76171255850760693729411226),(1762,936862534161489966),(1763,96217939001479),(1764,9335092941674486554767),(1765,824246152782233734),(1766,100617260753031),(1767,9187519004479986278547),(1768,9335151512112028033195),(1769,109412078534791),(1770,510083890325488161882828259462),(1771,8929093430319905046642),(1772,56826413423925238221193367),(1773,842269348727054478),(1775,7969939295830436675730),(1776,1040428282691043463),(1777,1040455770549117063),(1778,1044962120163614886),(1779,136905372786883),(1780,8892141388779454971934),(1781,100616522416158),(1784,1008923428546789520),(1785,6789226075725338370219),(1786,102266997956777),(1787,1139516821147680944),(1788,1121528814205984944),(1789,1585335794821455960),(1790,15436333086),(1791,72846193360509896266252482),(1792,8892357580805304238225),(1793,10552519497145680912406),(1795,9335174027362191507637),(1796,10603585566),(1797,599232500292505204447992463560),(1798,1117024664621359272),(1799,34758831188952601950732314),(1800,519997385126427838751045697670),(1801,131951998918686),(1803,1013423729169260689),(1805,76473561164692741804105885),(1807,1117024664621293736),(1808,9335174030110903435433),(1809,8855446081008154804368),(1810,8080547694432385982598),(1811,1103500668445286550),(1813,3357676757270472679438),(1815,1085494517749383337),(1818,96768768655499),(1820,1089987120515678387),(1821,1135039612752240809),(1822,128104850071694),(1823,58639359327890676726710406),(1824,981898531710288010),(1825,1135044011469701289),(1827,842269899086880907),(1828,12765583798203610259485),(1829,4624946526731039330177480918401192),(1830,1040445325121503367),(1831,128106460790951),(1832,7674777888649905578151),(1834,871585959134056320822714048603),(1835,7600761199081552486428),(1836,940939006552453628518105317402),(1837,130305752514731),(1838,1067455378080784550),(1840,1008905284121591904),(1841,76171477306276163790143656),(1842,37783396443450692887576605),(1843,4929100957977402469016370397888576),(1844,68915745429563624255717533),(1845,1035926881885814886),(1846,599232499111769452597506064552),(1847,995409880751382726),(1848,16175112368),(1849,72846193360509895662207170),(1850,113949523351640946600230926),(1851,614091105974070521880817033383),(1852,101167351849095),(1854,932341340804694163),(1855,1094475325906346131),(1856,1040455771018895529),(1858,616563661211475939968058720450),(1859,63145348290970494991996903881989120026),(1860,133056478109894),(1861,1121530463808970936),(1862,1085463728873529489),(1863,58639654547857848767987850),(1866,828762948898177171),(1867,131953677688999),(1868,1121523865665151159),(1869,824245603361079320),(1870,8855419042361449373723),(1871,1116991675178483832),(1872,1040432681274695839),(1873,596756922740496699993739157643),(1874,824254949747802251),(1875,8744738590020196720838),(1876,6715326496793754263686),(1877,1085473625417834557),(1878,8892272009660182266008),(1879,74961997935707891241967775),(1880,68915893012529460567990440),(1881,9187564022332975931565),(1882,126035128903319903525101618),(1883,9335169526511208628397),(1884,124806650757288),(1885,8412557571359201657000),(1886,1139540462862303349),(1888,869297544769167533),(1889,1135041812513841332),(1890,9298249016208954138736),(1891,9150566931049000927325),(1892,8929206002164486258781),(1893,564558995558641344821335548071),(1894,7859263338288086687922),(1896,37783174879836731571675161),(1897,1085494515534741673),(1898,6899906541816393212058),(1899,8486484144393913065499),(1900,101167352135827),(1901,7158178974346951868550),(1906,102816686727315),(1908,1040432681274720431),(1909,616563055457122893113695993998),(1910,599235825318070393513273925687),(1911,74962256293718160435437736),(1912,1040456872140849175),(1913,9298280542513306992820),(1914,1040432681274704047),(1915,9187577554575019221164),(1916,11437499272096421175318),(1917,98967590600810),(1918,1026919682631098536),(1919,927840490828922958),(1920,80273610948655),(1921,1884207),(1922,1884334),(1923,1035908187906162735),(1924,10552519480646496935950),(1925,1769667),(1926,75264524642109965081100456),(1927,32342160285471893740576790),(1928,8929264576998329434135),(1929,127008761307175),(1930,69519950035413760782459014),(1931,93469629595694),(1932,1085473625686343726),(1933,96768767647783),(1934,2398324453952106733582),(1935,10551947470167238500377),(1936,711654509138894875),(1937,10551803352778528759833),(1938,6862981525173181931655),(1939,2398324455051618361358),(1940,72846193157825370428661928),(1941,596756014607177867081553363110),(1943,1026942225169874967),(1944,1441187618913443865),(1945,873792346222944394),(1946,648576623611994127),(1947,9187311814154826997899),(1948,2398328957001978265617),(1949,1103514964244193426),(1950,96723363592932890121797680),(1951,1687599),(1952,8892267501664119160999),(1953,123315045737123898500644930),(1954,6863017558368784269427),(1956,10200932376),(1958,117570471193471488694116358),(1960,76171514199765414411894955),(1961,1085497267669303441),(1963,96768768688167),(1964,9187564043226247192752),(1966,1121529912375124149),(1967,117570471175457090184601610),(1968,175933739245628),(1971,68917073743777711762563266),(1972,12765583798204147130397),(1974,11843327642267988451354),(1976,1085495068646301872),(1977,1950108670390165518),(1979,4125806661722910743014263376384913609589063714),(1980,16913318012),(1981,127008090218646),(1982,126458871267424),(1983,837766299459616934),(1984,103916131229862),(1986,8929061902373466005673),(1987,309514329630174494103362068497),(1988,1966310),(1989,16242032754),(1990,9150404801458388541468),(1992,12987070842172886155325),(1993,932341891634348167),(1995,96768164479022),(1996,1040445325188653191),(1999,66497856824778177679360139),(2001,1121528813870096557),(2002,932341341542989959),(2005,9187527987483609186358),(2006,15436726319),(2010,16107814959),(2011,9150404794861318774800),(2012,7158165463545855164550),(2013,1687726),(2015,8265136755452319170704),(2018,8855419025868774957083),(2019,8043708243427744768027),(2022,76167713706561583562072155),(2023,8928926755895965884507),(2024,65289853522526062416937096),(2025,981886983952621703),(2028,133602945179801),(2030,927827291252809756),(2031,1022417731935420554),(2032,1121529912375025817),(2035,9150512902143969075257),(2036,74960116241692341310070841),(2038,1135039612819316912),(2039,1135026959979126877),(2041,126456723521600),(2042,12885426223),(2047,131954280882240),(2048,1026919682966642856),(2049,1288061931101593614),(2050,37782879876059934434238478),(2051,869262905857409130),(2053,74961665912330063967355030),(2054,3579078221848289452046),(2056,8597020504648110669993),(2058,8523422696578978332811),(2060,9150422813660022513722),(2061,15436562490),(2063,15436316700),(2064,15436824666),(2067,9150512885652569923662),(2070,72846488427326089177825432),(2078,11584825526706189361181),(2079,11585118260681968443421),(2081,131956428505135),(2090,1040445326933450891),(2092,977390532828741798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x359c15d8ecb14ed 0xd6c10881790d86 0x28da15fcba90486 0x147c744432b9f46) (w 0xca40888b711822 0x2c34121835b0666 0x4460bc82c1058e 0x3bd401284891ef9)) (q (w 0xa442c981790576 0x3702194c24306b6 0x24460f085a705de 0x846f8810903a1) (w 0x2c5413a866f017a 0x9424481f30782 0xa442c982bb14ee 0x860bc824306b6))) (q (q (w 0x3b645248d910f71 0x2bcc0cc87390f5a 0x5e414885930e0a 0x43473c80790652) (w 0x234121835b0666 0x2fdc296813f03a2 0xf4423783150666 0xa442c98a770e0a)) (q (w 0x5e4121835b057e 0xacc58641098042 0x39e408481c1077a 0x164c53b80250912) (w 0x90c1ad81790522 0x133c06241098042 0x96400880551902 0x2fdc09f803f03a2)))) (q (q (q (w 0x11bc1de83150666 0xa5455882151dfa 0x359c0108109052e 0x164c15d8a770d86) (w 0xd6c0bc82bf0522 0x11bc5bf40218486 0x359c14a8b151dfa 0x6ac57b8a770d86)) (q (w 0xa442c982bb0042 0x90c1ad8705057e 0xf34488403f82f2 0x311469984d90806) (w 0x11bc58682750cde 0x67c04d8333066e 0x2bdc01f8e790342 0x29dc01081b50356))) (q (q (w 0xafc14885930576 0x1c141ad80250912 0x24f2010c24302f2 0x150c7428be70996) (w 0x3bd40dc80ab0022 0x122415d81cd0816 0x5e43618d67004a 0x90c1ad8e790042)) (q (w 0x5e415d8110807f 0x90c1978c28818b 0x8416382c1161a 0x2d6a084c0c502f2) (w 0xb04062810905c6 0xd6c38286c31ace 0x3160bc80210486 0x9a40bc803f1a41))))) (q (q (q (q (w 0xfe12180c518de 0x1b0c6b38eb305c5 0x90c0bc870506b6 0x150c3558bbe8213) (w 0x122433986130223 0xd6c01286c31ace 0x71408483d104ea 0x3146378705060e)) (q (w 0x9612181790042 0x942e38aaf17ed 0xd6c57b8e6d05de 0x71408483d1007e) (w 0x90c6378705060e 0x3e8c0bc8021018a 0x1c14183810907a2 0x31bc01081c502f2))) (q (q (w 0x82012c243018a 0x2812084c2431d32 0x42430a8b0d062a 0x314637802102f2) (w 0x2f1a010c24306b6 0xcac01081f3007e 0x1c140628c6f004a 0x86121835b02f2)) (q (w 0x96097812703dd 0x249c491865f0d81 0x19346d7403f924a 0x123a062c2a7091e) (w 0x2c146fd4109829e 0x1ce039818e82f3 0x67e0a481c70079 0x90e31582391a49)))) (q (q (q (w 0x21f44af815b1211 0x34545f98f088523 0xafe1188bce8567 0x2aa0c1c0590305) (w 0x2232171c007001a 0x325c472430794fa 0x24bc1a189ba8653 0x10d426c432f91f6)) (q (w 0xcde1a18c8a8667 0x3a21adc57b12e1 0xea448e43d18236 0x63a205ca9310a6) (w 0x257a0c1c0530306 0xadc794435b86b6 0x185667682988997 0x1a7232fc39d1a05))) (q (q (w 0x28044674673898a 0x64c2de8c810f6e 0x24942e882010af6 0x18c22e8ea30532) (w 0x49459c88e7113a 0x248408e812b1426 0x29d408680a71252 0x190c49784bb0b26)) (q (w 0x16f20c9c4a50cf2 0xb4c53143ab8756 0x1b0676489c08d57 0x233e28689c711ad) (w 0x22ea3aec2b70eb9 0xe0c02688d784b6 0xd3c446404d870a 0x4b474d49119046)))))) (q (q (q (q (q (w 0x2bf43cb8b46946f 0x10a40e74797882e 0x2abe1d18e8694fb 0x34242ba88491e42) (w 0x2ac643d88830b92 0x21d2520c5431481 0x1c0435f4ab19562 0x1b4434a4af38cd2)) (q (w 0x5c466582ef0ada 0xbbc27a83030b9e 0x2dec42441719996 0x2ef46cf456d90ee) (w 0x304430485b1119e 0x1b4643d88831516 0x2c1630488cf1909 0x1de43f98b2d110d))) (q (q (w 0x1b4458288891656 0x8443b83a90aea 0x29344478d071092 0x15b2368c88310f6) (w 0x2c3643b8823069e 0x200c2c9829d1479 0x21dc09081c91a8e 0x223443f833b0042)) (q (w 0x1fec3bf8b0d07b6 0x8443b83a917fe 0x2c36446888f1092 0x3bd477482e71bd1) (w 0x221c545833b01de 0x341c3688b0d1116 0x220c43d8591149a 0x234c43a4b2b8aea)))) (q (q (q (w 0x1bdc30f86210dce 0x2cac2b687790fe6 0x1b44586888b110e 0x15d401088770752) (w 0x2934447859110fe 0x220c43d8d071092 0x1e7c3f98ab08adb 0x1b9c29686d18ed2)) (q (w 0xf6460187770ef2 0x21fc24083cd0536 0xea454584c50b22 0x341c526888f1092) (w 0x1de2240c88310f6 0x2dec37387770da2 0xc1c24084130a1a 0x21fc2628805111a))) (q (q (w 0x29344478d071092 0x15b444383d31516 0x2a44441887b0b22 0x113c7278a168903) (w 0x193c2c982bb079a 0x2a4426286bf1522 0x21ec52685910dce 0x21dc443856d1106)) (q (w 0x292a240ca8b0902 0x143628387a302fe 0x1b4615d8f711521 0x195443e850d17e1) (w 0x21dc2ff86d10b26 0x1b241ed86c70a5a 0x276c3fd877f15c2 0x15d44458bff0fee))))) (q (q (q (q (w 0x2a2c2408b05111a 0x220c43d8a4d111e 0xd1c0e588228a1b 0x1b464468873060e) (w 0x2b52402c2bb10e1 0x19c433785ff0c5a 0x21dc2e2880510e3 0x2b84368850d0752)) (q (w 0x222c5458b05111a 0x223c2ba856d0902 0x21ec6838849149a 0x191444444819106) (w 0x12062408dfc8a1b 0x35122b6c50d1109 0x16842ce8a4d05da 0x28945eb42ed9506))) (q (q (w 0xbb22e2c3f5098a 0x11c42e289a9082e 0x218c61e88848b8b 0x131450b46d192ee) (w 0x17142ca85a108e2 0x22242598d28900b 0x1b44322886712f6 0x346c2ca85a50aea)) (q (w 0x1e424d844b1396 0x171417684bf0942 0x2932176c8051352 0x70c1e544b39e16) (w 0xf8c18686e305a2 0xf2e11c86cf0e12 0x392c16881b91965 0x3c0ff84cd02fe)))) (q (q (q (w 0x2efc11c85dd0012 0x12cc1e585b90a9a 0x2630786090bba 0x24b447c8b031369) (w 0x136c5f88f8883ff 0x1c242e480c30a12 0x1da139c26f04e6 0x17240fd827302fe)) (q (w 0xac42628fba84e7 0x9ce78585c904e6 0x30dc526841b05d9 0x16740fd86df1e16) (w 0x277a139c2730b2a 0x3c8442943cb8686 0x345448583e3829e 0x136e56881948967))) (q (q (w 0x153642d839b1245 0x2c62163c2c71c5d 0x1cec3b58ef91552 0x205a2cec73d0ec6) (w 0x189c12345a58c9a 0x1f743b983ad0686 0x91411487190e8e 0xe2477c832705fe)) (q (w 0x1dac3ea87630b3e 0x2184701873b0e7a 0x12cc42e86ed1096 0xb6c43288490dc2) (w 0x8a642986df10d2 0x1d34123c52d1bf5 0x1b7c4368ac110be 0x1cec53d86e510ba))))))) (q (q (q (q (q (q (w 0x22fa17fc7390f5a 0x149c6458f8d0d0a 0xbfc0e5854510aa 0x1b9c42986df10da) (w 0x334a1d6c7390eee 0x3e341c387410d2e 0x21b442a839d1916 0x1dac25988650dbe)) (q (w 0x1ce43bb873b0fe6 0x1b9c42986e51e12 0x12946e2459f9092 0x3c3c62d864f10b6) (w 0x167c0e58ac110be 0x47c090813d0f72 0x217436f810d0236 0x2124259885310ca))) (q (q (w 0xd622cfc6e50dce 0xeb40e58855073a 0x1b7c436859f05fe 0x1b94784871d0966) (w 0x21a442486e710a6 0x128402e8ab485ff 0xa1acc9f91496 0x6d472b43ad8dca)) (q (w 0x25d411d459f8356 0x171633a8c868b73 0x1a166fc847d0475 0x1b46275853f0a4d) (w 0xa64686803109c5 0x10bc06544e3814e 0x46c08f889c8ee7 0x20165ce8ba48fbb)))) (q (q (q (w 0x3fcc54d85d11ac1 0x6942ac86750df2 0x212c53a89d69097 0x218605285929097) (w 0x361c6fc82311e19 0x8fe11f84468463 0x1f7a223c0a11bc1 0x39dc14b486385de)) (q (w 0x21ee0ad856490db 0x220e41f864b1079 0x22fe40c807f1111 0x1742469c60919c9) (w 0x1972541ccb90dca 0x140388c570bf6 0x234c5418cb90436 0x322c4e689d48437))) (q (q (w 0x234e0038c2c8bf7 0x1c324e6c5431775 0x9f44bb470d804e 0x28c0ea4a83910a) (w 0x4bc6808d2b0a96 0x27340108a251776 0x16fc19d8568944b 0x24a44c18ab31ce2)) (q (w 0x2c5dd852d1902 0x12ec25289cd0042 0xa6c13c4569944a 0x128213cc3df07b6) (w 0x108455c80330182 0x85414b8bbb025e 0x272c2b489cd014a 0x2322019c21b0ad2))))) (q (q (q (q (w 0x142f540c195fa 0x1404f8d34842b 0x146918e348437 0x288413482591b52) (w 0x15a653b82bb1c86 0x216a2f5c1f51695 0x8f430d49838c9a 0x190c432461b8bee)) (q (w 0x167e2cf89e69397 0x387a3d9c7b31915 0x35846a98e3d1d46 0x26124e6c12b196e) (w 0xaa44964a258a86 0x1a2461d4aa9902e 0x29fc5148413086a 0x1a146408bf917ba))) (q (q (w 0x10d63048de71ce2 0x1a260c68eb91b0d 0x32dc6af86671ca1 0xb46804a29883e) (w 0x29fe6af8d611992 0xa558c4730825 0x271c5974ab397a6 0xe0018ab315fa)) (q (w 0x149c36c84270d29 0x173c66a84eb0d5a 0x109e2448c81080a 0x1a52559c125172d) (w 0x13d455942f185e2 0x27f4051809d03ce 0x19243da4ab38bb6 0x107c6b68ab095a3)))) (q (q (q (w 0x2b565f884eb1563 0x2c0e47f88291835 0x2c166b980311ac9 0x30321f3c3e71d61) (w 0x2c3609581a50356 0x2cae1348fa315ad 0x692597c6090ad1 0x125c1994b41821a)) (q (w 0x2f437385d10bea 0x7cc1278d211442 0x19ac3388da908fa 0x1646ce43338042) (w 0x6c401480ab05c6 0x93c1d882931a42 0x366a02cc02103f2 0x2d2e73883e706c2))) (q (q (w 0x1645a58e3b08e1 0x4f40a38f7a80b3 0x841278ec115ae 0x261a5a6c6ed0666) (w 0x158c252861f0b7a 0x407c316814f0cde 0x29ec3f987ad0dee 0x1bb4560873b0e72)) (q (w 0x34a480f4b538ab2 0x1e41ca83b516a6 0x38ec11e8e3d14ee 0x6f402c8b4d1696) (w 0x16637683330362 0xed63c58f991521 0x250408985370209 0xfd4475883112b2)))))) (q (q (q (q (q (w 0x58c1c88c1d076a 0xed637385d102ce 0x25820bcc53702f1 0x1a643268a531e26) (w 0x20dc4c6898b0226 0x2d362e8898711e2 0x276c3cd8d791f15 0x2d4e3768e550f62)) (q (w 0x1a644f1852d19d1 0x2d6e2bd81791086 0x357c20f828f19f1 0x15645a68b5316cb) (w 0x5e44114b4d8ba2 0x94c5a68881111a 0x11bc37383b50726 0x8f41bb83751cc6))) (q (q (w 0x7441d98a770676 0x16419985ff0042 0x1b9c5a943b38dda 0x38ec1f38a770676) (w 0x1d140be84710dda 0x17fc73883b31c8e 0x16437685590666 0x29dc127836880b3)) (q (w 0x390c30483e71442 0xccc738802100b2 0x35ec4c540598dda 0xc2465786e70e7a) (w 0x22044788837131a 0x2d6c32690268613 0x20fc41088251cca 0x33a43cd43b382f2)))) (q (q (q (w 0x1f1c0898b6f0a5a 0x211447f886b111a 0x24437383090766 0x39c401083691cc6) (w 0x2a840da81c10bfe 0x8f419d8059038e 0xc2637685590666 0x93c1bb860915ad)) (q (w 0x1640e380210612 0x11c2184c6ed0666 0xf9c71d8e3d0132 0xccc02c830914ee) (w 0x38d202cce710dda 0x9a412c8e63046a 0x403442d430995ae 0x1564548817d018a))) (q (q (w 0x402a062cac70a2e 0x6c43a281a11be2 0x2b0403c80bd018a 0x12941498e4f0ab2) (w 0x2c5413482750cde 0x29dc7f680210782 0x403443a40c58dda 0x305c4434333921a)) (q (w 0x16f48068c730f6e 0x1cec314880e8767 0x261c159ca0b0566 0xccc79083b31102) (w 0x744375867505fe 0x19bc25280bd018a 0x2c5413a8ac100f2 0x29dc1ca85590782))))) (q (q (q (q (w 0xaca062c6ed00b2 0x18c47942b38ab2 0xa5c14a8e4f04b2 0x261c0be82b300f2) (w 0x1bb456083951102 0xeca159cf210ab2 0x904432829500f2 0x1e7c3f983870c4a)) (q (w 0x1edc3d687af0e3e 0xe5479082b30b7a 0xbfe2ac86ed1582 0xf8c62d8c4d1211) (w 0x214c43a81090666 0x1bb456082ff121a 0x4340cf41098ab2 0x37ec56c882b0a5a))) (q (q (w 0x243442988751756 0x221a0cfc02111ca 0xa5403c8a0b0c52 0xacc1c38b990482) (w 0x1e7c3ce819f1e42 0x1fc43fc87430e3e 0x3c9431686f70ff6 0x424252844f0cde)) (q (w 0x2b04189860b072a 0x39c40628d9b077a 0x1647f683091c76 0x15643768a770042) (w 0x36ec2528eae8213 0x27345d2419f8b7a 0x29c3a28d1f097a 0x54c06a8fc68567)))) (q (q (q (w 0x1a544d942ff8ab2 0x189426f86771ac6 0xe141c385610482 0x18b433782b305fe) (w 0x1e7c3f986f50dee 0x1edc3d687af0e3e 0x15643768ac1033e 0xace1598eae833f)) (q (w 0x20ac17fc3471cc9 0x239448d88532032 0x6c4159817d033e 0xef418a8109036a) (w 0x38ec0628d9b08de 0x39c401085590612 0x3fb42ff839500b2 0x3c52062c6ed14ee))) (q (q (w 0x2cac5108259000a 0x3fb40628e430c12 0x16401086ed14ee 0x4263048470818b) (w 0x88c14784d31a02 0x182456b80591bea 0x67e0628e710042 0x136408383cd031d)) (q (w 0x3e4c7e981d11be2 0x41e05e80070142 0x109c1fc801505e1 0x1bb405584bb0dd6) (w 0x39c402c80210ab2 0x2f42e780c506c6 0x684530852885e3 0x345c08382f1014e)))))))) (q (q (q (q (q (q (q (w 0x9b4135866f033e 0xd8c56b8b2b04a2 0xdac1b486d30d9e 0x842ac86090c26) (w 0x31606280591ce2 0x60c0c780550529 0x1e6a083c00d097a 0x2be4120819f94d2)) (q (w 0xaec32189ba85e3 0x223457c89b505e2 0xf7452b832685e3 0xa6453a8201021a) (w 0x29c3cd43098f36 0x23fc54789ac8667 0x26d419983090c96 0x24cc0cf888d0536))) (q (q (w 0x2be4120888d05e2 0x246c1bf83810296 0xa4c10b89ac833f 0x1f47a642f18c96) (w 0x1f1a03ec199032a 0x1e47884309813e 0x1ce41b1c195032e 0xf74323877712da)) (q (w 0x5ac3d5437f9262 0xece21187aa8703 0x237a1dac347137d 0x14dc32d43e3980e) (w 0xa5c2898d4e884f 0x2a3c51489b88d9f 0xf8c4d586430ff3 0x2b1c04f89b30ba2)))) (q (q (q (w 0x203e7c583e304a6 0x210a410c3dd1261 0x166c4df8c4f0236 0x27044be89310af6) (w 0x1b8c37483951bae 0x34dc76980dd0726 0x190c72689b90f56 0xf8c4aa8f8b1356)) (q (w 0xaec02c48df9366 0x29861448da880b3 0x3e2c4d586e916c9 0x203c1f188df0ba2) (w 0x17e433389b891bf 0x3e2c4d586430e1a 0xb401789b30ba2 0x3332269c3e309a6))) (q (q (w 0x2d1414c85f98be2 0x127a550c0a71a76 0xa6467c85f98bf2 0x18b436086f695b3) (w 0xa6c3f9866f1cd2 0x1e40cc8a350e76 0x24c4550888b15b2 0x90c4dc8dd7098a)) (q (w 0x27047c589ab0c86 0xe4c37186e9072a 0x262c08683e3133e 0x34dc4d985d111be) (w 0x203c3d580dd12aa 0x3e2c5b289aa8d83 0xf8c360880f0ba2 0x400a360c4d30dd2))))) (q (q (q (q (w 0x16f2407d03f1486 0x206c0e4898b0b16 0x210c4b6848d0102 0x2e548018f231e22) (w 0x23f43b7871d0f3a 0xa5c1208217070e 0x5341d183e3052a 0x2704434888b1356)) (q (w 0x309c4dc448d9232 0x3c444b6837f17ea 0xf743bb8739172a 0x5341d183e307a6) (w 0xdf44dc437f8536 0x24c4521c2bb11bf 0x12344d5837f1543 0x21a444589c107c6))) (q (q (w 0xf74550437f9232 0x21a41d183e30536 0x1d543e5448d9382 0x188431ac24d0c6a) (w 0x1bdc12e804500d2 0x44c01a4755830e 0x26fc421852d068e 0x3d640e58b250496)) (q (w 0x162c4c589b31356 0x26e43aa85750b1a 0x22f404c881b06fa 0x1ccc13d899d12a6) (w 0x123439e872d0fe6 0x1dac1c387390eee 0x400c1d1814d0e76 0x1e401088fd07c6)))) (q (q (q (w 0x222c7c589c110d2 0x2cc02080aa806b 0x191c32682ab049a 0x96c1f1827b12da) (w 0xd0c30489be8167 0x26e45088f711356 0x74c3d582a9018e 0x2cc04c809f1036)) (q (w 0x8b43a387530eae 0xf741ed825b05f6 0xa4c01480351262 0x1ddc1c38241091a) (w 0x203c39d87390ed6 0x5341bf80792006 0xf8c4ce88bd1116 0x270448c88690746))) (q (q (w 0x26ac2fc84a08053 0x27042c5898b098a 0xd61f180a710d2 0x1de439987f30ea9) (w 0x90414a829b07ba 0x2d544c540b384f6 0x1bdc05b862d0b7a 0x1cd43ce87f1030e)) (q (w 0x13f43b787690536 0xf8c1d180b3070e 0x396c68240b39372 0x344415e84c9093e) (w 0x75a05bc3e3014e 0x3aba126c3d3023a 0x1cdc2628f710c12 0x23f412681b31086)))))) (q (q (q (q (q (w 0x29d408689ab042e 0x2dc40d80b30296 0x24644348201006a 0xf8c01480a71382) (w 0x162c52340b39372 0x19cc34e898b094a 0xa5c14c829b1a2e 0x21a44e089190166)) (q (w 0x26e401483e3014e 0x37e41da83248167 0x31cc3db862d0ece 0x128205bc9c10b7a) (w 0x3bc405b424d9aba 0x23f44cf824d094a 0xaec14b82010042 0x52c59940b787c6))) (q (q (w 0x1c7c33583871a46 0x16f463987b70c5a 0x3d0425042ab8746 0xd405b82ab094a) (w 0xa5c4c588430482 0xaec0dc81b1052a 0x246405989310042 0xf8c05388691382)) (q (w 0x2082014c9b90052 0x234201ac29b0576 0x158c12e804500d2 0x1dac53d8187070e) (w 0xdf401440458e66 0x3e42034cf8b0053 0x7144c58adf0a6e 0xda41b389bf1086)))) (q (q (q (w 0x21a40108a7711fa 0xe541ce83a31262 0x1dac4ed87ad070e 0x267c39d873d0e72) (w 0x71403440b387c6 0x29c0cb888a816f 0x2da12ec3e300f2 0x2b7205bc6ed06f6)) (q (w 0xa8c00e807b021e 0x206c0cb81950692 0x6fc0e1888b1086 0x254c45e8069035a) (w 0x26fa087c37b133a 0x23f477683430d0a 0x8b408742ab9dea 0x1da438e877707b6))) (q (q (w 0xe941ce83870ede 0x2de37680b71262 0x1452087ca4307c5 0xdd40898df9104e) (w 0xf040de833b1086 0x222c05981f903e6 0x3e2c1bd80a704ba 0x43c01088fd07c6)) (q (w 0xdd217dc37d1372 0xf040de826d1bf2 0x222a1a4c02103f2 0xd2405983630356) (w 0xbec14b8295041e 0x26e408783e31f16 0x1bb41bd806906fa 0x32344df40699356))))) (q (q (q (q (w 0x9b44d58df9042e 0x12ec77640b387c6 0x85c02a806511fa 0x1961f189ab04b2) (w 0x119c130861f0f89 0x15ec18085bd0dee 0x43e1ed822d1732 0x2cc087806512f9)) (q (w 0xa5c14a88df0cb2 0x1ddc3f8825d07b6 0x1da438e87a50f3a 0xe7414d83870ede) (w 0x3e2c0348931074a 0xf8c45e80b71316 0xaac4d5406586f6 0x1a61f183db0676))) (q (q (w 0x14dc421811d13f5 0x222c12684a50b7e 0x26ac12e8363052e 0x1c741f1899f1f16) (w 0x1c144df80b38f3a 0xf8a034c0691262 0x93414b4035806a 0x3e2c4d5825d098a)) (q (w 0xd4034898b07c6 0x1dbc3b4871d0eee 0xd603289c1070e 0x26ac26286e11745) (w 0xd8c44540699f16 0x3e2c4d585f11a36 0x2de1f18671089e 0x26ac7cc8c0f1569)))) (q (q (q (w 0xf8c4aa825d052a 0x16fc7c5810f8a5a 0x1a44c580b7094a 0xc92034c71d0f3a) (w 0x85c47e8eed1de2 0x97425d82970402 0x267c05b8f8b1356 0x69c08340b787c6)) (q (w 0x210c07f8ab50dc2 0x14b420289bf0a6e 0x3e644c58c330b7e 0x193426284c115fa) (w 0x12944d98f8b1356 0x41e1f18955133e 0x26ac31b85f1142d 0x19c422786e11f16))) (q (q (w 0x1ce43d681070cde 0x2a5c0348765016e 0x2512034c39507c6 0x1b847c589ab0c6e) (w 0x3f3c2de40b78cde 0x13144c584a5020e 0x320c365425d9f16 0x174453b833b021e)) (q (w 0x262c05987e91356 0x1c144df8f8b098a 0x1b844be40b387c6 0x2cc39c87ad04ba) (w 0xe540348931016e 0x30cc35b870880d3 0x19947c584c115fa 0xac44268955133e))))))) (q (q (q (q (q (q (w 0x23f2059c3e3056e 0xc2c77489bf0796 0x26ac34b83110d66 0x26aa05bc3e30e12) (w 0x267c05b8c33163e 0x213415d893112aa 0x2de1f182b70562 0x198c2e88cb71355)) (q (w 0x2a5c0598f8b016e 0xe5403482bb1262 0x27041bd83e3006a 0x7cc808403580ca) (w 0x1a601a88de80cb 0x33e2059c30514c5 0x3d4205bc4a300c6 0x85c64a410f8c12))) (q (q (w 0xa5c72784a084bb 0x2ad423b85488557 0xbee7278d230936 0xf8c7cc85010f55) (w 0x190c05387f88603 0x17444d98f8b1356 0x1a4120834987c6 0x5ac1d98cf880d3)) (q (w 0x26ac0538a7502e6 0xf8c3608a711f16 0x174475187aa86c7 0x26cc32189b91356) (w 0x52c7c58a7509a6 0xf8c1b1891900d2 0x34575834880d3 0xa2034c36300d2)))) (q (q (q (w 0xa60a9897d0dc2 0x29a4120837b006a 0x29d21a4c86907c6 0xf8c3608e470702) (w 0xaae155867086cf 0x322c1ca89c1020e 0x1d7c3ce877707b6 0x24c41a083250eca)) (q (w 0xd240a58b410356 0x23f41b38919006a 0x190c7cc82171372 0xa5c10089b31356) (w 0xf8c53480a70482 0x41e7c5884300d2 0x29a44dc82410069 0xf8c4d98f8b0c86))) (q (q (w 0xa41b1891900d2 0x21a41b189191f16 0x303a014c107034e 0x4ec2244069813e) (w 0x9ac0c78599027e 0x1eac12c80f304d2 0x56c434897d00d2 0x1b0448c8035029a)) (q (w 0xa44458955133e 0xf8c7c589ab1f32 0x9044d986431372 0x17445b283e2806b) (w 0xd418089ab1f16 0x27ea083cf8b1356 0x267c01a8107013e 0xd64d58f8b07c6))))) (q (q (q (q (w 0x26ac7c5806907c5 0x23f4086810480d3 0x356429689bf0602 0x107c55a8b5916ca) (w 0x255401a884300d2 0x3e2c4d58f990ba2 0x26cc32189b907c6 0xfac382832a806b)) (q (w 0xd041a38931137e 0x1cf43b183250676 0xa44458113144e 0x267c2e68afc8053) (w 0xbec337406992aa 0x85c7cc8955133e 0xa4421806907c6 0xa5403c820111fa))) (q (q (w 0x85c7cc8ac70f56 0x26e44d583e30526 0x32dc7c589b30c86 0xd42e88f8b1356) (w 0x3e6454287aa8053 0x26ac1f18029097a 0xa346af40299f16 0x12c42df403593f6)) (q (w 0x1df4528879d0b06 0x28a2034cc8f073a 0x190c4dc841f1ab2 0x17444d98f8b1356) (w 0x2c8a014c3e30052 0x8e467541078102 0x9cc3e780088277 0x1bc6e485430942)))) (q (q (q (w 0x262e8841f196e 0x18d2135c5431c19 0x158c12f805108d2 0x323c3bb879f0cbe) (w 0xbee3318ad684bf 0xc0620386370e0d 0xa4c6f1823d1ccd 0xd2610b80211dea)) (q (w 0x275c1b1c2171abd 0xd9e01088cb0ba2 0x29404f81711139 0xdee1b380211196) (w 0x24940c1900510a9 0x1b7c37283ad126a 0x1b9c0078f81061e 0xb8c0558e350562))) (q (q (w 0x9c491892910ee 0x846d3437d8042 0x132c347834886ff 0x8f41be8a63060a) (w 0xdfc1bd892d1252 0x84465821706ce 0x60c6ff803e8693 0x14841d686e50a32)) (q (w 0xc441878a630a3e 0x1b9c00782e71f02 0x2ac2558e350562 0x24841a48a8d0056) (w 0xdfc17188771252 0xdec465821706ce 0xb9c265402b8042 0xac01fcee91dea)))))) (q (q (q (q (q (w 0x841b388cb1252 0x841bd89231ffe 0x191c20f89228057 0x24bc1688239151a) (w 0xac14b8a8f04ce 0x60e01088cb042e 0x8450983ad13e5 0x3e0402f8055181e)) (q (w 0x24a401f8353061e 0x99c0c182b71b46 0x85c0158297151e 0x1f7c01088cb06ce) (w 0x60c15b8da305ce 0xac547829704ce 0xd9c46582171242 0x204491402b8042))) (q (q (w 0x4b45468877083e 0xa5c01082bf0472 0x21da0c1c21700f2 0x303c09689230102) (w 0x368c1738a630fbe 0x2a3c14b82670306 0x2484405802b00f2 0xd9c01088cb042e)) (q (w 0x18c59c88c68057 0x24b4038808d151e 0xd5410b861b14c6 0x368c1b382e71dd2) (w 0x232c15e82af056a 0x2272046c02b0042 0xa4c71a809110c6 0x85c1b3802b011a)))) (q (q (q (w 0xae01089211196 0x164a046c6471081 0x357c3278091851a 0x20c455885d1107e) (w 0x17440378ba30bc6 0x11642a185410cea 0x14ec0bf88831496 0x20ec4188b4f1066)) (q (w 0x209410a80ee8307 0x20cc41f86e70606 0x20b45008c0284cf 0x164c4208ba30576) (w 0xa4133864f0c86 0x116c22c84770306 0x14b441f88831496 0x5fc2a18845169e))) (q (q (w 0x14ec41d88311066 0x99e37280288307 0x3d82157c3951d79 0x18b43d3866f0efe) (w 0x16045c581530ac6 0x2cc40c142b5873a 0x3fb46cc8da8857f 0x1e5a1a4c0210576)) (q (w 0x173c685437b8812 0xdfe20f835886fb 0x220c67b8381898a 0x3ba21d2c831057e) (w 0x145c6ef43ad85a6 0xc441968c750d12 0xa145ee8d8717aa 0x120a1d9c5270c12))))) (q (q (q (q (w 0x33a422043a5874a 0x2b622f8a6d015a 0xed61ce8c251915 0xe0a1e5c6471065) (w 0x1d9c38f8d691e36 0x15e453543e385b6 0xe9441b448d8aee 0x201c04088ec8983)) (q (w 0x2074040896e89a7 0x21f45c8896089fb 0x10662ca84188a2f 0x1caa2a0c1c510c9) (w 0x1b9c014458d8ebe 0x17e631b87088b2b 0x20aa31ac1130749 0x131424f465f8226))) (q (q (w 0xfdc5b189388ccb 0x1b7c014468f87ea 0x7cc348806a8d6f 0x1a46382802103f2) (w 0x3022cec59d0329 0x30630c84090872 0x9ec21cc4d514fd 0x1b062a1875a89ab)) (q (w 0xb5e1cf82d70709 0x107c3e3806111e5 0x2a144d6439f950a 0x39341cf46df8232) (w 0x19dc30f855e873f 0x1e7c3f986f50dee 0xedc3bb87791d8e 0x2c5414d8fe907ba)))) (q (q (q (w 0x35fc4998395052a 0x66444646e592fe 0xa237ac079014e 0x26d437486e70dca) (w 0x270c3af8327064a 0x3a7c1ee83b90eee 0xa6458a829b0402 0x35fc4998395052a)) (q (w 0x2f6461543b991fe 0x1ba44e1897f1d8e 0x21ac10083270dc6 0xa6c0148e690526) (w 0x29ec3f987630dce 0x223439d873d146a 0xee403c80a70dea 0x24cc1ca89a311fe))) (q (q (w 0xbc44da43b99afe 0x29c4468a350536 0x2a3c13f46e580f2 0x24cc1dc86e50e6f) (w 0xe4a1dcc3951afe 0x2943e386df05d6 0x1b961dc8737013e 0x26ec19382b11ead)) (q (w 0x1bd439e86430ec6 0xba406f8e9f1c22 0x26d437288ff01ce 0xee61dc839305a6) (w 0x86c3218a291375 0x1b941dc87c7158e 0xee637385d1136a 0x3e9437ac03119f1))))))))) (q (q (q (q (q (q (q (q (w 0xee40028737814a 0x393413f43b98dd2 0x1b94146839f1a1a 0x25641dc86df183a) (w 0x3e941848298873f 0xc261dc86df073e 0xadc4ac8de51f11 0x3e2211cc2930472)) (q (w 0x8d4371839f9b52 0x2c5c11c820f051a 0x2bf45d1423983e6 0x44c42280350b9a) (w 0x190c4dd8309021a 0x268c1c58ee911fe 0x26d4374823912b2 0x4644d686e70ba2))) (q (q (w 0xe4c69b8486806b 0x256408c89ad006a 0xd636f800d000e 0xdc41568b971441) (w 0x34dc07382e91d3e 0x34003895905d6 0xdc413782f08233 0xe4c6bf830d1d3e)) (q (w 0x1b7c11c80350232 0x4341844035936a 0xd444680a7034a 0x1f1a01ac6df0472) (w 0x192c4d641198e6e 0x12843338e1e855b 0xab420f82eb8bea 0x174408c809f158e)))) (q (q (q (w 0xd437486e7136a 0x4663cd80358472 0x8e608a87170d51 0xa3c4da8d5f0559) (w 0x1b9c2e8879b006a 0xbc62d08418855b 0xc2653d87f31cb1 0x25c44af827d1211)) (q (w 0x1e459143b98caa 0x56c1ce83848833 0xb6c19e804c870b 0x16644f6404d845a) (w 0xd6c4f1448788ba 0x29e41c446a98f02 0x13c627880288dbf 0xa2173c2e70051))) (q (q (w 0x1a5401446af8d5e 0x1ae633a86b88d2b 0x174235ec6750d79 0x1a4c01445d18cea) (w 0x1a3634680288d27 0x13da179c67505e5 0x13ac01444f78cea 0x13be277802889d7)) (q (w 0x1baa27ac4f50051 0x19d417b46e58cea 0x1aee33a86ba85ef 0xa2356c6ad0051) (w 0x19d458842ef85de 0x134633a84d08dcf 0x318a375c675186d 0x19d463c47378cea))))) (q (q (q (q (w 0x1d4e33a8c608e8f 0x21ba318c6750c61 0x19d463b47578cea 0x1eae33a8c9a8f2f) (w 0x15aa3e2c6751ae9 0x19d4762456b8cea 0x1f2e33a8ac48f8f 0xa23a7c74f0051)) (q (w 0x19d403747f99fb2 0x201e33a8bae80df 0x88240dc6751f09 0x19d437c42218cea) (w 0x208633a88d88df3 0x180232ec6750cb9 0x19d407c46018cea 0x209e33a89f681f3))) (q (q (w 0xa2418c67518b1 0x19d43c0483b97fa 0x210e33a88ac8f03 0x2002426c67515e1) (w 0x19d460a48018cea 0x21a633a8e0a90c7 0x327a437cf5d0051 0x19d4761487d8cea)) (q (w 0x22b660880289117 0x1ef245ec6751de5 0x16c401447bd8cea 0x232e33a8ce68b63) (w 0x3cea341c6750d05 0x304c01448d18cea 0xc0e181802891b3 0xa20b8c1710051)))) (q (q (q (w 0x2acc01440038006 0x234e33a88d291bf 0xa247ecad50051 0x1b44014491996d2) (w 0x24c633a8e388da3 0xa221ac4350051 0x19d400449539cfe 0xd9e33a83668013)) (q (w 0xa201fc03f0051 0x3f84014437d86fa 0x19d633a86a88053 0x245a354cfb71015) (w 0x152c71345ab8b56 0xd7c3a084290242 0x10a605389fa86bf 0x1c1415d832b14ed))) (q (q (w 0x202e0508b0c8657 0x28409580071609 0x1044766818c92ab 0x8d46d5441189ee) (w 0xaec7388eb11fda 0x1ff60f987fc92db 0x3bac3a980a709b1 0x19c4335834908fa)) (q (w 0x6c40da81b91ce2 0xaec4b68a770ffa 0xda41278ad68ea7 0xaec73880210c12) (w 0xa9c02c84e692fb 0x1d4c4be86e90e8a 0x6e44b68a770b2a 0x1d1637182bb1c8e)))))) (q (q (q (q (q (w 0x29c53a821b1c7d 0x3e223a9c9551a9a 0x1bc03b496d8e8a 0x16542e8896d12fb) (w 0x1d1403b496d8e8a 0x2ac455c87da9317 0x1f2c20f8d4b1ada 0x17440da85e31882)) (q (w 0x16543a981b9024a 0x262c6a680a714ea 0x25543a286e312da 0x1d246aa47458042) (w 0x5ac4aa816f0ea7 0x229a3a2c7450f97 0x25543a947db8c9a 0x262e3ce85be92db))) (q (q (w 0x14440c583130215 0x3a629380e90282 0xd042a18a550231 0x14b4496883f03ae) (w 0x4641a18a548217 0x24b4296810b0a96 0x393c33580768217 0x9d4149810b0b6a)) (q (w 0x29d418d8efb04de 0x1f2c09281a5012a 0xe544db87450b2a 0x3002085c6e3071a) (w 0x9ac0eb41198686 0x3a2c36b87410db2 0x42c1868119136a 0x69404a880910ca)))) (q (q (q (w 0x1d1449686e912f2 0x3a427687ab136e 0x1b8c3e581250716 0xe342ca85d10486) (w 0xedc1dd8efa81d3 0x16542e8824301d2 0x49453a8471071a 0x11c2074c7cb12da)) (q (w 0x42e3e5812514ea 0xe4c26c80e716a1 0x250c1478a1f0ce2 0x25453a80151bca) (w 0x30ec3e58125034a 0x261a0a0c5950ba2 0x2a640d381ad1b76 0x1fa43bf879d07b6))) (q (q (w 0xd0c34c86c70fd6 0x1d1449680950666 0x5042ff8609136e 0x265c074810b00ee) (w 0xc6c37485950dc6 0x25b40928a75034a 0x42403b40e98f96 0x3f9c3c086c68213)) (q (w 0x212c492410b9246 0x5f20c5c5950dd2 0x17040d381ad1b76 0x1fa43bf879d07b6) (w 0xd0c326810b0fd6 0x29d42ff81090666 0x165437481a5012a 0xc6c092818b0dc6))))) (q (q (q (q (w 0x3fb204ac7450f96 0x11c42fb81411286 0x49453a81a500ee 0x16542e886e30f96) (w 0xc6c0928a7512ca 0x3a432680950f96 0x372c44a409592da 0x9ec326870e81d3)) (q (w 0x49447c87cb034a 0x42c12e84708217 0x254074812514ea 0xd204ac7cb12aa) (w 0x20cc420869916b2 0x211c32686431476 0x296441f8837106a 0x280438d410b8ba2))) (q (q (w 0x24ba0a0c82d1266 0x1fcc59689d716b2 0x35f20c5c92d0ec2 0x2c540c683151d16) (w 0xc94169833b0726 0x23740a0818b064e 0x24b44928935124e 0x474086810b1252)) (q (w 0x2c5c4aa8d0d14e2 0x1d1437185950ba2 0xa6c37487cb1d4a 0x94c14c82011c8e) (w 0x23ea085c0950136 0x2c0c3f9859b165a 0x23c41ee857b0ef2 0x239c47c88ef1202)))) (q (q (q (w 0x1654538811d0216 0x2554129809b1a1a 0x1f2c75287450dc6 0x254723829b0dd2) (w 0x2cb47d5836e8217 0x1de447f87f30a86 0x21441ee8a3d0b02 0x239c47c88ef1202)) (q (w 0x393c3de85228283 0x150c192836f0676 0x62e10085d10316 0x23740c589cd13ad) (w 0x50452c8925126a 0x3408581ad074a 0x2c5c538811d021a 0x1d1437185950ba2))) (q (q (w 0x178c723829b0dd2 0x25543e58ea51a1a 0x26c12982990402 0x29644eb410b812a) (w 0x50467d88e68283 0x6b41d285eb1d46 0x29c408e810d036e 0x1b8c2e889551a1a)) (q (w 0x804723829b0e8a 0x36742ca809b0532 0x42c1ca800d1d4a 0x5063e5809504a6) (w 0x6a42f58ea319dd 0x23e448083a910a2 0x1b8c538874511ce 0x255404d8d0d1c8e))))))) (q (q (q (q (q (q (w 0xe546ce85950ba2 0x343e58ea50216 0x9c20c5c09504a6 0x29642d6883f1d16) (w 0x275c0c98d5284d7 0x9ac4968935124e 0x62c193875f0eee 0xb4c43e83050282)) (q (w 0x42c1ca83931b3a 0x343414c829b0402 0x4742ca86e31c8e 0x26c5388ea5021a) (w 0x1f2c04a800d04a6 0x42e13d89550e8a 0x5060a98581155d 0x13140308193124d))) (q (q (w 0x36b44eb8d531672 0x26c496893504f6 0x36d421489d68317 0x29ba0c5c9290316) (w 0x6cc1d2419382be 0xa6c59387b684d7 0x1532138ca510b76 0x2c2c1cd80d581aa)) (q (w 0x32644ac427585b6 0xfec49c81050c8e 0x41446d886a8627 0x1adc34585d1031e) (w 0x352c02a807709ce 0x147c09a80eb0626 0xa540d28dc70a5a 0x236c1b984108667)))) (q (q (q (w 0x40c06a44118a46 0xdcc37d84130632 0x393c1d9866b143e 0x39c45a184110a42) (w 0x1adc17b87370ba2 0x352c128807709ce 0x22841ca83331e16 0x1ddc14a83db1916)) (q (w 0x1d943af829b0e5e 0x6945a0832514b2 0x371c1a081330216 0xc4a06ac20f0402) (w 0x29cc785810d0a5a 0x35404d81e107ea 0x29bc0f040d59b8e 0x29a2099cdc714e6))) (q (q (w 0x29c59c874900c6 0x296414d80d505ef 0x371c1008133021a 0x246c34c89de81ab) (w 0x424333866317da 0x38d42fb807709ce 0x20ac34c8ade8627 0x139c0878c8b1236)) (q (w 0xa540d6817d00ee 0xf7c1ed829b0816 0xc943af87770fc2 0xc4e04d83130402) (w 0xa6c26e8a590749 0x117431880c30402 0x357c23982f71d46 0xc4c20f8b391a36))))) (q (q (q (q (w 0x42c537810d023a 0xc4e04d800d000a 0x1ddc3af8d691021 0xa641ed82010667) (w 0x18402f840b1672 0x26c085831302be 0xcce19983de8627 0x1b8440880d519ed)) (q (w 0xa6c25e8a6f023a 0xc6c006810b0666 0x137206ac2010626 0x117431880c30012) (w 0x346c23982f71d46 0x35b420f8b39202a 0x26c00680050bc6 0x1ddc3af8ef88013))) (q (q (w 0x29bc08683df1022 0x38d414c829b00be 0x42c189800901aa 0xd0404640c38136) (w 0xd044198a6f023a 0x4741e985d10186 0xa14241408d94de 0xc6c08e851f1402)) (q (w 0x28cc3cd40d58676 0x17c03b872103ae 0x3540d2819304d6 0x32dc19d83430682) (w 0xf4c04d80c30bea 0x209400483ca81ab 0x9ae08e8125084a 0xe0c1ee864311ad)))) (q (q (q (w 0x1d843af876b0eee 0x357c02f808c8627 0xc4c19382010532 0x21041358847073a) (w 0x26c06a82db0c12 0x209441588390082 0xd0419e833f1402 0x494086842504f6)) (q (w 0x42c09683d3023a 0x2340618752811b 0x2361e98125084a 0x40c18b85f90825) (w 0x17c7cf40c39866 0x9ae6408bdc81ab 0x354a189cb3919dd 0x193414b88ed0f9e))) (q (q (w 0x140fa83130446 0x348c6d441f591f2 0x1401082bb1c6a 0xc5e434875a8627) (w 0x29bc752808d11f1 0x45c11c43338ba2 0x2d0c1938a1505f2 0x2fd440b85130402)) (q (w 0x1db438e87630fae 0xb6c03b83890ede 0x11c42f182410bbe 0x25344b488b51296) (w 0x1bb402d8041001a 0x1b8c48a826d04aa 0x198c59d8eee8473 0xa5c3cb851f059e)))))) (q (q (q (q (q (w 0x85c5188d59104e 0x95402d800d0ba2 0x8e447c43b384da 0xccc443815b0766) (w 0x9b412a805f08e2 0x16f211cc6e3122a 0x15f4256838913e2 0x21944c385a502a6)) (q (w 0x25e40d581b9036a 0x38d419d8cc68667 0x1db415d8a770ec6 0x221c0ad838900ee) (w 0x24b447c82db0666 0x245413d82390056 0x904371870304aa 0x25e44b4847104da))) (q (q (w 0xcce1298fba8473 0x1f7a11cc2390dca 0x73402c43cb842e 0x166e07b818e8823) (w 0x24b41a18ad31532 0x78c04a80ab0822 0xb3c6f182970d32 0x17fc3068663136a)) (q (w 0x174431685f71b0e 0x19041c6839112f2 0x1f9424289b70c7a 0xe3c1e588f90dc6) (w 0x8e4136825704b2 0x24b204ac471129a 0x1b1c19d834314ee 0x202437887f713b6)))) (q (q (q (w 0x26d42ff86990b36 0x7840878da9059e 0x254144820f0432 0x26dc24283cb11f2) (w 0xe3c32087e50c7a 0x95c3718391071a 0x18b44bc823904b2 0x2564a6847104da)) (q (w 0x35a41c1833b1d55 0x19fc3ec87670e3e 0x43c10089b50473 0x26dc12082bb1c6a) (w 0x152c426441185b6 0x19fc798879b107e 0x1db43b487d70eee 0x1044496839d0706))) (q (q (w 0xecc26f88f905b6 0x18f44db805f0ae6 0x96412a89150c82 0x90404a86e90dc2) (w 0x2562388c4b04da 0x10466c38289021d 0x1696569839d1021 0xf4c2f5c64d115d)) (q (w 0x19fe53085f68bf3 0x1e6c34c85f90b49 0xb6c11c45a589ce 0x19343cd89d711da) (w 0x8042d284e71022 0x19fc2ff86631c6a 0x15cc1d984df0822 0x18b437286410c7a))))) (q (q (q (q (w 0x11c42e88c4b0482 0x9b412a805f012a 0xe243268fc68473 0xb6c6b487610ed6) (w 0xcec18780d503ea 0x254625824114ee 0x1b84136825500b6 0x231c11c87010e06)) (q (w 0x177c1008b4303ba 0xac0068011012a 0x9b412a827b08e2 0x397433185f683eb) (w 0x40e081818e8767 0x23b47f38fc704e9 0x30a13ac3d30c9a 0x77413a818f1876))) (q (q (w 0x15402f809503ea 0x8e438087030dc2 0xecc5a182170402 0x9b412a85df0ba2) (w 0x9ac00684710022 0x4423885df0c6e 0xccc03b82390df6 0x22bc2e08ad28187)) (q (w 0x19343cd89d70d32 0x104404a862d09ce 0x166c2ff838f0796 0x100c3318de303c6) (w 0x95c33f860d059e 0x121431e84710ba2 0xe3437186410fca 0x9b406182590722)))) (q (q (q (w 0x216c2c0887083bb 0x1934153879b0d32 0x7741f5833b09ce 0x104423e86e9012a) (w 0x198c6f181e30b36 0x19fc30682cf0806 0x18f423885d104ae 0x1b8c32087e5090a)) (q (w 0x30c12c8391071a 0x7a442a409584da 0x2022061c92d1246 0x1bda0eec5811306) (w 0x30c20581dd159e 0x190418780d51022 0x1adc6fa82cf061a 0x1654136825904aa))) (q (q (w 0x30e3168241012a 0x7a664e8fdd0abd 0x1e7c3f88cff01d9 0x17bc34a84df03d2) (w 0xd841a481dd1c6a 0x204406183130576 0x103450e863d0c5a 0xc3c06a83050fca)) (q (w 0xc3412c86b70c82 0x9b412a8df5059e 0x1adc27380950b2a 0x25413382a7012a) (w 0x398c1738df28187 0x177c255803f059e 0x18f42ca825504b2 0xa9a06ac26d0d6e)))))))) (q (q (q (q (q (w 0x8e604a81f584ce 0xe541ce8a7713ad 0x17240be857b0dee 0x204427386cb0a5a) (w 0x190412a862d0bfe 0x1f9423e85950c7a 0x254061826d0d6e 0x9ae3f887e10472)) (q (w 0x19344b88a1b1245 0xaec13ac8111e7a 0x1ddc1358da90536 0x1adc31e859504aa) (w 0xe1a135c09504da 0x275c1ce8ba70aba 0x275a173c29b0576 0x20cc1ca839d06c2))) (q (q (w 0x2a441488113070e 0x2d0c192810d14de 0x3400882410402 0x172a199c81100be) (w 0xccc72e83b305ce 0x90431685df0c9a 0x9b431e825504b2 0x139c2ca881104ce)) (q (w 0x221a173c0950d6e 0x20240ad8987035a 0xe745d383870af6 0x18b414d82bb13ae) (w 0x9b431e82550482 0x1adc27385951022 0xd844964333812a 0xe1c41f8395073a)))) (q (q (q (w 0x29bc548815b0226 0x8045a18325021a 0x139c17383331c6a 0x1da43e18cf11022) (w 0x9042ef826b0ebe 0x34008863d04aa 0x1adc136825900be 0x25406180d50b2a)) (q (w 0x22ba061c4710472 0x29140f44239853e 0x1a540ee84df0dee 0x17bc40884e7077a) (w 0x317462a8e35059e 0xc4c15d82c70ce2 0xd0c11c8a77072a 0x18f412a862d19e2))) (q (q (w 0x11f42068259001a 0x165435b826d0fca 0x254061833b01aa 0x1e6c04a8267054e) (w 0x22b42e788d88187 0x1f0c173833281ab 0x9d43bb875f0ed2 0x3a2c77b829b0676)) (q (w 0x1abc2088609021e 0x1d7416780d519e2 0x30c3f2847d04aa 0x165435b826d0c7a) (w 0x99c1538471012a 0x1fcc37b4095812a 0x34a433c873b0752 0x3de480f8dfd00b2))))) (q (q (q (w 0x2efc167859b1582 0x1214320862d0eba 0xe341c881e300f2 0x127c5d99021014e) (w 0x1a7412c86e904ae 0x1f9420184770976 0x23e2061c09504da 0x4641d4873b0612)) (q (w 0x19e42c0814f1a52 0x4667bc901f1bfa 0xf840898c230331 0x60c2968dfd0cf2) (w 0x35c07985270312 0xfac08c818f01b6 0x30c06082ad047a 0x190424487df2042))) (q (q (w 0x1e42ef840d090a 0x100c5d981e3051e 0xe342ca86e90722 0x36a40538259071e) (w 0x95c23b849f0516 0x2543f284bb0d3a 0x16542e88b6504da 0x1a7412c82570dd2)) (w 0x25413687e50976 0x187 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,72846304054485687295557746),(4,626467483683345826591318040691),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948714),(16,1581239),(18,873798944634888330),(20,1121515066619011186),(21,127005874454574),(25,136903090692231),(26,9150517408498885935224),(27,247607957310063223079140941863),(29,1035928528602734689),(31,72846304054465343981478002),(33,2535548817783202240660741470543901),(34,567608602161276519391595796364699631829009),(38,427413762655321143917864083924467887513646),(44,72846045642423973819949147),(50,1049440979571302569),(51,131956428595296),(52,64470093344386203849763575853694189585),(53,1139543209829400749),(54,9150593986187239162008),(55,9150666051479267827827),(56,124806851911818),(57,66497856833785376934101137),(59,1966286),(62,963203791195364248658964037649),(65,72846193301955953076748427),(68,623994323392716780832132300847),(69,1582191371073917348503010435743750),(70,571996608915730494711707213879),(72,97317987409966),(73,1040445877024596103),(74,15906488491),(86,534846621005643302456234467466),(87,15033311328),(88,1026919683100868776),(89,8523229028602338467990),(91,981898531509198990),(92,932341339932188702),(96,5030634339232965340198051218210984),(97,138554640277675),(98,5050916748836395492044035104677979),(100,37782510941179011878084630),(101,16617236399593237087901235419493253126),(105,282270278373146871828672757766),(106,1121528810648805490),(113,8117553796213210980506),(116,716152614362857526),(118,13825703964),(119,1425515),(124,76473265944722270825103475),(126,1085481322938507406),(128,65289853396423623583121544),(129,66498779238556251163148428),(130,571996609764109550677863374870),(131,309512515798619631599745228817),(132,16712016078),(133,12550791327),(135,9298280541963484004523),(136,75264118800228996578132168),(153,6457112614357624340626),(156,986388934379659398),(157,127006882013353),(160,940939013525403961419945697309),(161,1085468127255675049),(168,1121528814205796553),(180,2312442299146564760276648040136722),(184,113811735601266),(188,37783396443450693088903193),(189,8043492070650799120522),(190,15034073184),(191,8412728724089973891266),(192,4612095886679368613917),(193,1013429223371161624),(197,76170849896274887577952320),(198,1026919682631073959),(201,788217356501565579),(206,309519770017737200168606097422),(207,9150422796064212107291),(209,1080966727188471920),(236,10847144907794660253702),(238,9298086840443148673115),(239,203417369329699),(240,873790146729820294),(241,873792345753075846),(242,873796743799586950),(243,124804368777350),(245,1687747),(246,873791246241448070),(247,873793445264703622),(248,873797843311214726),(250,13825359962),(251,626472924402976964624937893966),(255,11807033205447031865392),(257,14020088509750865256508),(259,626472924403031007821271941312),(260,194620672491619),(264,1121499123901980838),(266,932347389729431687),(269,8486434621845811880075),(270,8523413684433464967302),(271,139104396050625),(272,569516195771272647961903939699),(273,1035927981128999046),(274,1035927981531652230),(275,792375319292005981896594251817),(276,76471420991075221976088598),(279,277330306866150144393750085666),(280,75264524664630714949877934),(285,1121528813870252208),(287,128102769434758),(289,1040455770481967273),(291,1585386374235431003),(292,2398346975798534291481),(294,72846303964405995347959950),(298,102266259734699),(299,95669055742090),(300,102266125508746),(302,8523238035801190350995),(303,170159794802573447013674270624883453288474),(305,63140865388219903370051416335550390344),(307,1794162),(312,3549773284930045095105665733976090),(313,1139534415279825069),(315,309521584070576447957808668701),(316,96722773211589328304087096),(318,4612095881731566329887),(319,16644882552),(321,206716307021912),(322,1121528813870317752),(328,8043708259925788049435),(336,1080969473349263407),(339,14631419994),(341,72845455409661261185933454),(342,1116995523670302840),(343,1139540462861721661),(345,41210956506996753929372904421682700447),(346,596749967690269139898234003485),(348,13893132430),(351,123709621993496),(354,1080964526017429616),(357,5571353610007043366938),(359,130304208887976),(363,11585073224685896048666),(364,8892357587952331268290),(367,932352336927637648),(368,11289920815357093109778),(369,927828394523099279),(373,614088083290492036487918715022),(374,139103657795805),(375,100617327632498),(376,76473081513331774044373199),(377,819754100241612915),(378,1117019163707097185),(379,69823103827521102949793926),(381,72846525437937515333279914),(383,309521583664748076134960439321),(384,9335169526511208890573),(385,1040445325658185842),(387,9150449851754554531870),(388,126035128862779262621941786),(393,76171219002299194923122827),(395,69521278381151396480745587),(404,9150449853955188408377),(405,9187564043224099520687),(407,9150666030035837517881),(411,11806479223652350386231),(420,76171477306277264442646680),(424,7674777888649368551563),(427,16106995791),(428,8523368653936427319490),(429,9298140911124588765262),(431,136901681406105),(432,8892199941622327533721),(433,1040455772629557423),(435,1040432126954569774),(436,75264044855604722401665196),(438,1121523315305160857),(439,75264192533143952200892568),(441,1116998273120780440),(443,1116994424628682904),(445,8892357578055988297867),(446,1035949424625729650),(447,1040450275138724034),(448,8892371098751481798850),(450,94905288935630121780789279),(463,1135034664882667692),(466,15100739608),(469,29319845686885279542362138),(470,1040432681274695731),(473,72846525428928117323718822),(474,940931153109909574209830920251),(476,76170370343981557553160223),(480,869295894897729693),(486,132505983885488),(487,123709622419576),(488,7748434236364347834515),(491,12214255663),(496,14564114486),(497,1072109273214080734491128037431),(499,8412584596256037658792),(500,1121528812863414441),(511,14794739153262386675778),(514,1139547611097399374),(517,1135009371148263485),(519,12482895930),(520,76171514199764864320528555),(524,43223710147104724562149407),(526,1966127),(530,127008761045127),(531,4464621025926280839193),(532,8523422696580052148374),(537,127243279833567804797796360),(538,1121528813869990002),(540,8523413689381267292328),(541,1292583126337929242),(544,1035930730914758803),(546,12765709902292852555850),(547,1040428282691182727),(548,8892371093803075444872),(550,2028466290842674116885172300431366),(551,8892267494516890919078),(552,9187577558973267247304),(553,127007620407462),(555,12175328513094859710474),(559,14496686215),(560,981871590654828571),(561,119860459298954),(567,1085473625216540847),(568,1884366),(569,113813212414094),(572,111611974123661),(573,29319845736435871566487583),(576,1013431425616298014),(577,16107372568),(579,564566854351322172346376364171),(582,117269494288334069109948482),(583,3579082731498452017178),(586,1035948324644380819),(596,1585333595798102089),(597,1085468127255666827),(599,1080987069696835665),(600,117269494288329120636485649),(601,8043618172539943247899),(603,7637776301465502171283),(606,96768768565387),(608,10201333784),(613,8892357563211104788655),(614,8412728724089973784721),(616,9298280537014675341427),(617,7600878292668978028559),(618,8523413689381267243055),(621,3394610782210705539094),(625,69521278340602505079373983),(626,1522266157712302098),(627,16913121404),(629,14295916658),(631,117112149532786),(632,14698569842),(634,14161174642),(635,981901281160478835),(638,9150512881256066441231),(640,1040451924338589843),(646,131951999377438),(647,1121523865262686420),(649,1085463728604979342),(650,2066283055127776673814),(651,554659403109128004602431750158),(653,1026940026213752974),(658,14497112214),(668,297135835857880420980431011864),(672,123708011003932),(676,1026940025743884441),(678,7600923335263932358715),(679,15436636306),(680,9187505493132019597506),(682,9187505488733100589209),(691,8302021240249109840075),(692,5111783787106052069563916271141039),(693,121510196109427),(694,131956831666206),(695,1135039612752502985),(703,1008927827197239452),(706,123314123386407213708361757),(708,1950108668511100942),(710,2547993),(711,2515266406971510306941989988876316),(712,8412728729038447247554),(713,1425454),(714,1532018),(716,8412710713539151020189),(717,66497856869814173953056908),(718,477898052143236709364611104790),(719,4178654271266674228337481227894812),(723,116010826260627),(725,8855301948774091194429),(726,11807033199947460124720),(727,1135030266232520860),(728,9187564043226246914162),(729,16107651130),(730,118760544723082),(732,9187564043225106227246),(736,9298086840439994327101),(737,8486344547653704138899),(738,9298280541962477576307),(742,14295441555),(743,1884387),(744,1859699),(752,4543799551110257259754182165364767),(754,626472622171585122908306514120),(757,9150512907648506880057),(758,1135039612752101545),(761,98967590600783),(765,37782289463144991978414102),(768,69521278336081311319507059),(769,1441218405574451217),(771,13282160193960348811304),(778,62569069307998211073687698),(779,1121528813870080169),(780,1117020816129196200),(781,9150666051479267647654),(785,1687655),(786,7708172341677700124820318760296474),(789,1044962122311000233),(791,1121523314097250473),(792,119860794826867),(793,9335174030106943537182),(794,1013393482733314071),(797,1085481873164337325),(798,138554573168812),(799,131957301805227),(811,14352071350785258668078),(813,4464621025927824416824),(814,981898528287678579),(815,6862873374452841963543),(818,1085491219147604110),(825,1085491219147350155),(826,41875712444610676883501047702744580152),(828,15436611648),(829,13651153631026661310546),(833,127007485902963),(834,1121528813870227632),(835,76473745654671270729228504),(836,75264524642111064458494120),(837,1085489020795371696),(838,15235440754),(839,132506252238926),(840,1139543209829310621),(841,124808731189362),(842,1099002567986659442),(845,13872496542212319518776),(846,114363102224523),(850,7158178969948368552070),(851,2515308503280075497729613917339700),(852,9150449851753615007760),(853,1040432130981806131),(854,136905641074802),(859,2072690),(860,1135043461982617715),(861,1135043461982355571),(862,1117027411990839411),(863,1135039612819579088),(864,9187514500330804592840),(871,72846045561347634380341390),(872,117108257243250),(879,1400651923061030938),(882,138553096355955),(883,1117027412326383731),(885,981903480251269235),(890,8043712753078981705863),(892,119856365101171),(895,4611951758295274070038),(898,139104932995265),(899,9150670557827942711496),(901,14351864145614343323654),(902,114363102060679),(904,16643981425),(905,14315123789751604543522),(906,14942159955973048975366),(907,15089733908562725388294),(908,15089887040847405711394),(910,3514655),(911,3547451),(912,1085463728873414795),(913,8412692695292820635790),(914,14094033031),(918,3449113),(919,3514649),(920,3547417),(921,3416349),(922,3514653),(924,3383583),(928,136905573728409),(929,3547423),(930,106115422871711),(931,8523233532200489115763),(932,7637740263871517638790),(933,3187043),(934,12766119758996068589594),(935,1139547609419415666),(936,3186983),(938,517276387849255355810583884236451918069777),(939,1121516167875862643),(940,3186995),(942,1121528812326477993),(943,3383607),(945,3449143),(947,3547447),(948,3383611),(949,3416379),(952,554655172496268449266531500182),(953,136128400686889749762659555718424179056646),(954,80273610948675),(959,3547457),(961,9335174030110903435477),(962,16643981391),(963,14942313105852063088706),(964,80273610948709),(965,711649014735487006),(966,15052993570294320398402),(967,1035908187906162790),(968,3187019),(970,3481935),(971,6863013045421294633075),(972,3187027),(973,16644685944),(974,3514721),(975,3383643),(976,3394610777814538117142),(977,1026942225236975816),(978,3514715),(980,127007687368839),(985,1589839392301080632),(986,1080944184179867760),(988,702641815480746012),(989,8412526041763293757582),(990,9187460449436949430387),(991,9187577545775973195927),(994,569508639874179046496250486899),(995,9298239943588489093232),(996,14905473674646081077292),(998,136355079839911),(999,15906513073),(1000,157786428899408),(1001,3383667),(1002,3416435),(1005,927821796849270891),(1006,864775251229229120),(1007,58639654561377445085495434),(1011,76171477306276165937881288),(1014,648580475862655057),(1015,571983612963129057768741756954),(1017,3416445),(1018,9150666051479267909830),(1020,100617461899378),(1022,1135039609665093801),(1023,106394622638973023098249308),(1024,75264524642086874934255731),(1026,936862532618076299),(1027,1117027409843110003),(1028,1134992875118633051),(1029,8043649713131773747335),(1031,4611951758295274070030),(1032,13825949754),(1037,6863017558368448749683),(1040,7785363769252576936051),(1043,8523413677836462268531),(1044,1116992773347090489),(1048,851280397144834163),(1053,118757927313522),(1057,1121528811319795827),(1062,76171514199764863649734771),(1063,2066283061724846432270),(1068,9335174030109896605774),(1072,113809051148334),(1073,6863013051470286495859),(1078,614091105974070521880817033358),(1079,1121515067424546930),(1085,12765556771658043711519),(1089,15436283928),(1093,1135041810433212531),(1096,4462655056206179551408873255616652),(1097,95667310641286),(1100,837749804301860922),(1101,8412728721340858810515),(1102,864771402066083904),(1104,1441187618846343197),(1105,96768432914478),(1107,927821796849270862),(1108,981864992377716826),(1109,1008886590141939808),(1111,9150512907648506642489),(1113,96768768434215),(1115,1035941176275222675),(1117,262473513392659557448776220682),(1118,9298280537012527595635),(1119,8855148803294063091727),(1121,626470506145563418837789565122),(1122,13960339651),(1124,74962293182698311858643142),(1125,981904029939548275),(1127,72846340947973834647601346),(1128,1103501769634365555),(1129,6863013050369096867955),(1130,1121523315976560841),(1135,69823841881951980240494706),(1136,5132066196407472442731635341385922),(1137,14496981139),(1145,932356186829086859),(1150,571993587781957750082216280166),(1160,9150296712868308394014),(1164,120411019985010),(1176,950359589014364275),(1182,75264524628593670587252920),(1186,1040451374650351820),(1193,824250001945419890),(1203,932341340536184971),(1210,132504104607790),(1214,1117024664487215219),(1221,235851754438736),(1234,626472924402994984521878175920),(1236,16108011726),(1250,68915634731086982579347628),(1251,1026942225639678146),(1252,113813011112078),(1253,10469908508),(1254,5030609578315710690841539330031755),(1255,2398346976348290105366),(1256,9150621011629736509529),(1257,9150666047626010296409),(1258,1288079525166702614),(1259,13825998912),(1260,157784281120816),(1261,3449209),(1262,3088705),(1263,72846488431799449416114232),(1264,1896081970556502072),(1265,4464634536726975152184),(1266,1121523862846480534),(1267,4464634536726706651192),(1268,8486484160886587252763),(1269,1085481873164558512),(1271,3088695),(1272,2892091),(1274,71637267482341324170477710),(1276,118761216139399),(1277,1040456872140914830),(1278,8523422702080093708430),(1279,8412670175645416308881),(1280,1116998272919207993),(1281,8855419025868775497821),(1282,136905574064312),(1283,455617246170867498827846647839),(1284,16108011627),(1285,1288079525166702606),(1286,932354533937168400),(1287,981898531575742554),(1289,100615985512590),(1290,11437526296992653131814),(1291,981899081869263046),(1292,981899081869263049),(1296,8486322025807343861928),(1297,72846193301955953345216706),(1298,1121522765615906912),(1299,1288059732078305294),(1300,8892371099300633428145),(1301,2629947),(1302,1445688469694595114),(1303,4611978784842518511658),(1304,1044962122311065775),(1305,136904768422041),(1307,100615447625752),(1308,176478126571600),(1311,1589821252104241226),(1312,75264044999738604322881730),(1315,29319845686888028321480733),(1316,1134987379708313724),(1317,127007553347786),(1318,9335079445721964413122),(1319,932341891298746414),(1320,3579082729848245289008),(1321,36574286156372784414244886),(1322,37783396492985339442855992),(1323,2629943),(1324,2398324453952576495638),(1325,1292563332980850710),(1326,1292563883072208918),(1327,2547999),(1329,1040432131183337622),(1330,569508639874179046496250413171),(1331,9150593954294085918775),(1332,932341891634380959),(1333,14315123807345938333762),(1334,824241204979908742),(1337,1597590),(1338,932341340804694166),(1339,1085473625686343855),(1341,3416411),(1342,75262716644991569541431440),(1344,62871780463815627174445190),(1345,569518310358178057068713828399),(1346,127007485812883),(1347,9187582063123053093072),(1348,4665464295148688608783003817214086),(1349,16107421726),(1351,1040432130981970062),(1352,13825720350),(1353,1134992872366907451),(1354,8486340029205837258813),(1356,1134992875118403645),(1357,113262583988288),(1358,15503745190),(1359,2398328957551734079502),(1361,932347939015483531),(1362,990912328840593562),(1363,118761551487123),(1364,864770300876505137),(1365,9150670557827942449320),(1366,1966183),(1368,69823288434587174737920102),(1370,8523368653385798598790),(1371,132505715417264),(1372,72543814295617704243101838),(1373,1966254),(1374,15033172015),(1375,15033811040),(1376,1135030266030686301),(1377,1080987070167130256),(1379,932341891634380939),(1380,96218407903247),(1381,114363101986951),(1382,7084382987553988771984),(1384,1080944184179867695),(1387,8597218666330316988586),(1389,126453636219014),(1391,13872496542762679066649),(1392,9298275992726473170974),(1393,3088755),(1394,1288055334031769617),(1395,1116998267818156087),(1396,571996609764109550677930729494),(1398,1040451924406165709),(1399,8523368653385798639754),(1401,132506722214096),(1402,69823878815972524306120878),(1403,76171218835662161023672476),(1405,6863008486290155315225),(1406,8892357580805304344770),(1407,8264843959346414444571),(1408,94002247481121952548454448),(1411,9335174030110903509197),(1412,96216797241383),(1415,1116999922856960055),(1417,2398346976349900914710),(1418,103915594293390),(1420,11585073225236054728730),(1421,68917073739271363154796738),(1422,1026942225169916054),(1424,34458075586179676921987090),(1425,37782289463144991978414094),(1426,1085491220020134095),(1428,1080959577744744497),(1429,616566985941785177053134708909),(1431,5111783787106162750028358528450735),(1432,10201194520),(1433,932336942758183047),(1434,11585253399457786454071),(1435,8412728727938801459403),(1436,127007486197902),(1438,7084252354570109820987),(1439,14094229639),(1440,87421510336535),(1441,571997214079711165617330774162),(1442,936862535503962271),(1443,132505044336841),(1444,14496882823),(1445,596745436506224711679658492057),(1447,1026944424662892738),(1451,1116998273120706712),(1452,1121528813870399695),(1454,2398342468350616248334),(1455,1693488158186733624),(1456,932356186829086879),(1457,1085491219147604166),(1459,100617260679225),(1461,136905573990569),(1462,157786428899416),(1463,3579078226246335963158),(1465,132502963167313),(1466,37781330205426611837419534),(1467,136904298872982),(1468,2066283061724846407694),(1470,8265123232005697019962),(1472,132505110650929),(1473,113647919311233919278841905),(1474,124528251687765581851271193),(1475,936862535235281035),(1477,4612172457219889520669),(1478,72846340898429289400500397),(1479,3579064711049407315990),(1480,3579064711049407315982),(1481,29319808829436374502596625),(1483,127007687565462),(1484,12765709902292852490266),(1485,62871780463815627778539664),(1487,3579082731499056414746),(1488,1085494518957400233),(1489,8892371094902654230704),(1490,932332544376094859),(1493,10551947467966604615705),(1494,4612122915974116999197),(1498,932356186828890247),(1499,101167352160403),(1501,118761148833927),(1503,136904298954960),(1504,123709823778905),(1506,14094090329),(1513,1040453024588890319),(1517,1040455772629491847),(1518,1121530463808970968),(1519,8892371094902587007121),(1521,12765561280205473407007),(1522,74961665912330613857763511),(1524,1121530461929537689),(1525,207262304403512),(1526,37783174906860530037088278),(1527,193528073035864),(1528,127008090243279),(1529,1292566082363932698),(1533,16107618358),(1535,14020088512500852293692),(1537,72846488431799447537066040),(1538,819754099772031030),(1540,238046347968526),(1542,981886983818403975),(1548,14497136663),(1550,7158129430352400441490),(1551,277331515939597768003812868140),(1552,4381495706021261461097490666356870),(1553,86749319824808420141703193),(1557,12765709898993713274909),(1559,9187564043223428407462),(1560,118761349963929),(1561,9335079443521531822237),(1562,1121528813870252205),(1564,1085494518957547718),(1565,132506655146185),(1567,282280554205729115229634494482),(1569,132506990485703),(1570,132506990485680),(1571,226511274123320),(1572,1085495067505336465),(1576,127008761258150),(1577,118761148637319),(1579,127008089751687),(1581,3579082725447916797974),(1583,7637780809464249835658),(1588,136904768463029),(1589,127008089825415),(1592,66195846802871445708161179),(1593,4612172460518827057181),(1597,136904701452438),(1598,136901546647641),(1599,75264524556531677361733805),(1600,1121521666105114818),(1604,1121523865061171353),(1605,1441220604597854264),(1607,1441220604597854256),(1608,1139547610493149365),(1610,842273746773524627),(1612,136904701403248),(1616,8043712772873949134986),(1617,37782510941183410327478320),(1618,1121515068766748853),(1619,4612208486566060326968),(1620,75264192600716640590872729),(1621,616566985867709923647262564411),(1622,1135039612752437449),(1624,869297544769175725),(1626,986402681496264843),(1627,127558852821199),(1628,1040455772629557383),(1629,11584893080700599877643),(1631,842269349196734603),(1632,932325396946477102),(1634,76171514199764864320585902),(1638,1135039612819472587),(1639,1121528813870244045),(1640,116009685147786),(1644,15436873824),(1645,1085497268072095913),(1646,5050916748232006472816148891484312),(1647,27808651491856696255627278),(1648,66499000698578623949652111),(1649,66499000698578620929720463),(1655,113261912350774),(1656,13825916982),(1657,123708346933398),(1658,4612122915974116933661),(1659,13825671192),(1660,981898531508961418),(1662,65894168840374084862853258),(1664,1026934524561440903),(1666,1085497266461343889),(1667,8412728729037172129949),(1668,68917073725758914401157277),(1670,8486322025257252274310),(1671,12214657078),(1672,1085463728873414798),(1673,127007687565335),(1675,837765749099577482),(1676,13872514559911175979096),(1677,936862535235526815),(1678,75264524651106718908276895),(1680,1085463729074946190),(1681,1049465169229701254),(1683,8855279415932480438384),(1686,68916852369334729495330955),(1688,9150670557827942441133),(1689,8265082710607321956496),(1691,873796744135131270),(1692,69520097636387947350704262),(1693,8043712770123626700938),(1694,837765749099683982),(1695,1026934526239301767),(1697,1035943376841785478),(1699,1040432681274695830),(1700,8080619775119255486618),(1701,7158124910807975280774),(1702,113812541137055),(1704,62568737280116233275170955),(1705,936862534161784971),(1707,932332544376094855),(1708,1040455772025577647),(1709,113810125045895),(1710,8892371089404491858087),(1711,127008761307302),(1712,8523413689381267292294),(1714,108864201736338),(1716,11437499272096421175334),(1717,1044961022799634534),(1720,127558852665510),(1723,127008760782983),(1728,119860660609174),(1729,569511057688933808552142848134),(1730,1135039611141693582),(1731,1121528813870399654),(1732,1040445877024710791),(1733,8265006121920630620221),(1734,7600896314770914394139),(1735,8855274911783164182555),(1736,1585335794821431325),(1737,16643981359),(1741,8412526042313250930856),(1744,8855446076609772716209),(1746,16107913306),(1748,1135039612819210412),(1750,16107700288),(1752,9335169526511208620205),(1755,9150593986187641815192),(1756,9335137963375833579550),(1758,132503030800430),(1759,72846340947976033335263408),(1762,936862534161489966),(1765,824246152782233734),(1766,100617260753031),(1767,9187519004479986278547),(1768,9335151512112028033195),(1769,109412078534791),(1770,510083890325488161882828259462),(1772,56826413423925238221193367),(1773,842269348727054478),(1775,7969939295830436675730),(1777,1040455770549117063),(1778,1044962120163614886),(1779,136905372786883),(1781,100616522416158),(1784,1008923428546789520),(1786,102266997956777),(1787,1139516821147680944),(1788,1121528814205984944),(1789,1585335794821455960),(1790,15436333086),(1791,72846193360509896266252482),(1792,8892357580805304238225),(1793,10552519497145680912406),(1795,9335174027362191507637),(1796,10603585566),(1799,34758831188952601950732314),(1801,131951998918686),(1803,1013423729169260689),(1805,76473561164692741804105885),(1808,9335174030110903435433),(1809,8855446081008154804368),(1810,8080547694432385982598),(1813,3357676757270472679438),(1815,1085494517749383337),(1818,96768768655499),(1821,1135039612752240809),(1824,981898531710288010),(1825,1135044011469701289),(1828,12765583798203610259485),(1831,128106460790951),(1837,130305752514731),(1838,1067455378080784550),(1840,1008905284121591904),(1842,37783396443450692887576605),(1844,68915745429563624255717533),(1845,1035926881885814886),(1847,995409880751382726),(1848,16175112368),(1849,72846193360509895662207170),(1850,113949523351640946600230926),(1854,932341340804694163),(1856,1040455771018895529),(1861,1121530463808970936),(1862,1085463728873529489),(1863,58639654547857848767987850),(1866,828762948898177171),(1867,131953677688999),(1870,8855419042361449373723),(1872,1040432681274695839),(1875,8744738590020196720838),(1876,6715326496793754263686),(1878,8892272009660182266008),(1879,74961997935707891241967775),(1880,68915893012529460567990440),(1882,126035128903319903525101618),(1883,9335169526511208628397),(1885,8412557571359201657000),(1888,869297544769167533),(1896,37783174879836731571675161),(1897,1085494515534741673),(1898,6899906541816393212058),(1899,8486484144393913065499),(1900,101167352135827),(1901,7158178974346951868550),(1906,102816686727315),(1908,1040432681274720431),(1911,74962256293718160435437736),(1914,1040432681274704047),(1916,11437499272096421175318),(1917,98967590600810),(1918,1026919682631098536),(1919,927840490828922958),(1920,80273610948655),(1921,1884207),(1922,1884334),(1923,1035908187906162735),(1925,1769667),(1926,75264524642109965081100456),(1929,127008761307175),(1931,93469629595694),(1932,1085473625686343726),(1933,96768767647783),(1934,2398324453952106733582),(1935,10551947470167238500377),(1937,10551803352778528759833),(1938,6862981525173181931655),(1939,2398324455051618361358),(1941,596756014607177867081553363110),(1943,1026942225169874967),(1945,873792346222944394),(1946,648576623611994127),(1947,9187311814154826997899),(1948,2398328957001978265617),(1951,1687599),(1953,123315045737123898500644930),(1954,6863017558368784269427),(1956,10200932376),(1958,117570471193471488694116358),(1961,1085497267669303441),(1964,9187564043226247192752),(1967,117570471175457090184601610),(1971,68917073743777711762563266),(1972,12765583798204147130397),(1974,11843327642267988451354),(1976,1085495068646301872),(1977,1950108670390165518),(1979,4125806661722910743014263376384913609589063714),(1980,16913318012),(1981,127008090218646),(1983,837766299459616934),(1987,309514329630174494103362068497),(1988,1966310),(1993,932341891634348167),(1995,96768164479022),(1996,1040445325188653191),(2001,1121528813870096557),(2006,15436726319),(2010,16107814959),(2012,7158165463545855164550),(2013,1687726),(2015,8265136755452319170704),(2018,8855419025868774957083),(2019,8043708243427744768027),(2022,76167713706561583562072155),(2024,65289853522526062416937096),(2031,1022417731935420554),(2038,1135039612819316912),(2039,1135026959979126877),(2042,12885426223),(2048,1026919682966642856),(2049,1288061931101593614),(2051,869262905857409130),(2054,3579078221848289452046),(2058,8523422696578978332811),(2061,15436562490),(2063,15436316700),(2064,15436824666),(2067,9150512885652569923662),(2070,72846488427326089177825432),(2078,11584825526706189361181),(2081,131956428505135),(2090,1040445326933450891),(2092,977390532828741798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96404a8e5b20a9 0x35e13680c30dc6 0x54c1cd857d0755 0x19e466c901f2036) (w 0x4662c6813481e7 0x261c41f83250a6e 0xc920c4c9b511f2 0x23dc41e89d10232)) (q (w 0x280408681890c96 0x144428580ff0a4e 0x40c0c789c501d6 0x25e43258a0e8233) (w 0x35c103811901e6 0x1f3c10f8e350402 0x128c4fa84a50cc2 0x15402d869d0ce6))) (q (q (w 0x95472d801100be 0x1c0c380863704b2 0x177c06186e30dc2 0x15604a826d0482) (w 0x11f4371869d04b1 0x25402a863f0c7a 0x296c0cd405584da 0x30e0e58634812b)) (q (w 0x369206bc6e31efd 0x208429340f38dc2 0x3e246af80768233 0x1b20cdc6b70ba2) (w 0xaec662406d880e 0x1c220f4c7050d0a 0x154c0144239950e 0x165c25f8a188053)))) (q (q (q (w 0x23ac47a8d070b46 0xf845928bfa84ab 0xb8c098425584aa 0x9b668788f684d7) (w 0x1bca12ac25519e1 0x3b213ac7790fe6 0x3eea076c2a70afa 0x542a7429f8562)) (q (w 0x5464c854e858f 0x1c22199c65905cf 0xf24221843d15e6 0x7e437386391c36) (w 0x2e3457e829e8757 0x1ac40fd86cd0472 0x8e631c87090666 0xa7e2448631062d))) (q (q (w 0x7cc6fc82b11e19 0xa7c0a883168667 0x8e420284890666 0xc6c38486b10ba2) (w 0x1b841e486390d6e 0x1014244847082a3 0x8e437e8bdc8473 0xb9c4e3423982a2)) (q (w 0x30d41638c80853f 0x5442d48239053e 0x2ba20a8c1fb0cb2 0x2c3c38482c71e5e) (w 0xfe41fa840312b2 0x7e429683ab0dce 0x1a442e8863903f6 0x30e211cc1510792))))) (q (q (q (q (w 0x3c2c61942e79886 0x1744173823903f6 0x23454843ab8c72 0x1c7479f89d50b26) (w 0x275c1a18ef90eca 0x20440868bf10ba2 0x149c5f882a717e2 0x8e434886e30dc2)) (q (w 0x5440fc86bd0a12 0x18e41e483ab0e12 0xf2c5f8879a8797 0xeac38486bd0a12) (w 0x5441e4863903f2 0x36c478242398472 0x54635b81510472 0x1af420983cd0e11))) (q (q (w 0x18e462281fb03f2 0x149429387090a0e 0xdd40a3813d100e 0xf0c16086b700d6) (w 0x7cc0fc831b0e0a 0x3f44293406b8c72 0xeae3bb88a08473 0xc8c114875f13ae)) (q (w 0x8a635b82db0dc6 0x29cc70085490471 0x133c4088229021a 0xb0c682866f017e) (w 0x54431c81fb03a6 0x8e205fc6e300d6 0x204211ccc57047e 0xb6411c810d0452)))) (q (q (q (w 0x3adc337866b0702 0x15141398f531e16 0x54431c81fb017e 0xc6c0fc83710dc6) (w 0x52205fc06b03e6 0x8e427b80db047e 0x8a608e8c3118d6 0x8fe3f586cb0f35)) (q (w 0x1dfc1f182791535 0x12ec1ca8811047e 0x15243848dd108fe 0x17fc114852d0d16) (w 0x7ec75b866f0cd6 0xdc437186e10c72 0x201c03581f30636 0x47453986b703f2))) (q (q (w 0x1c1c5e98f3e8453 0x308213cc57f138e 0x13dc06d856b1ba6 0x9e461885290a0e) (w 0x9bc2c987090afe 0x201c53982290562 0x2fc0d981af023a 0x544370863903f6)) (q (w 0xc6c0fc83710d6e 0x293205fc06b03e6 0x3cfc1738b2505be 0x174431c81fb1e06) (w 0x2520d7c5930d6e 0x2040f7810d1166 0xb6445785cd0472 0x19bc3358de30702)))))) (q (q (q (q (q (w 0x151413981af1d6e 0x6cc354830708c2 0x1b8431c81fb0392 0x7e41b885d102a2) (w 0xca416d8b0f03e6 0xc6c03586e3017e 0x2d0c14b40958d6e 0x19542e685931a22)) (q (w 0x19bc45780bd1c02 0x74c1618d051d6e 0x6be31c81fb03f2 0x7ec69884290bd5) (w 0x6bc077811d0c72 0xc6c04a8b0f02a2 0x25603580bf15ce 0x228205fc2b31d59))) (q (q (w 0x216c2a68fc71eda 0x19ac05f881113ae 0x3bc1588d310cde 0x54437086390c9a) (w 0x25450086b70dc6 0x3db205fc06b0636 0x24540a988a10736 0x6be4bc8865125a)) (q (w 0xc6c04a8a01017e 0x1b8c03581510dc2 0xac407740958d6e 0x7be1288ac6817f) (w 0x155434582691349 0x164c20282b11442 0xd0441f8f030ca2 0x253449681af134e)))) (q (q (q (w 0x54437081fb03e6 0x25419986e300d6 0xc6c31c86b70ba2 0x1b3414f870882a3) (w 0x1964595864d080a 0x54418d809503f6 0x3bc31c866b0cde 0x2560a880bf02a2)) (q (w 0x2fe0f9824f1441 0x1b1a0a8caff12e5 0x8e61a1822997d6 0x9be31b84bb0cdd) (w 0x11c44a489931902 0x9ce4d3864d080a 0x34fc0538d391681 0xc6c4c98113110a))) (q (q (w 0x9e477c86b684f3 0x244c4d380ef08e2 0xe54503897684f3 0x1c24442829f8dc2) (w 0x32441aa86631a3a 0x1b8c489827911ee 0x1d7c3ce85bb0aea 0x14b41ef87770efa)) (q (w 0xa6c238864d080a 0xac415b8e6b0d66 0x3bc382892b04e6 0xa7c3844279934e) (w 0x261454a8a50853f 0xa7c2ba82ed1866 0x347437188851226 0x23dc64886630c26))))) (q (q (q (q (w 0x25244c9833b0682 0x11c432684050a5a 0xadc73586b30536 0x1c1449582730562) (w 0x9ce4d380ef1f12 0x101413982791449 0x9ce4d38f890c9a 0x1014139854b1079)) (q (w 0x9ce4d3864d1f12 0x22a444c8a0b0171 0x47c455427980f2 0x164c3278996823f) (w 0xace2ff8d70853f 0x12ba199c223089d 0x1a221b8c4a50476 0xac41428bdd0622))) (q (q (w 0x38841b74381856e 0xadc2f98efe8787 0xd0c1ed42b780ee 0xf2e20686b88793) (w 0xf3634c85ff0d8d 0x17020eec1dd09cd 0x24d21e9ca990c9a 0x8ea1f1c40b167a)) (q (w 0x16e403b443d8576 0x265a23ecf3f0f36 0x32dc4b244858c96 0x35ac15b44af9326) (w 0x7ec0fe85dd090a 0xea0fdce710bb6 0x4bc46941fd842a 0x191432384ae890b)))) (q (q (q (w 0x176c14f81fb1336 0x19cc54541fb8bba 0x37fa14fc0b9151e 0x14340fd837b0902) (w 0xfe40bf837f110a 0x38428e8bbb0f16 0xa7c2c944af83f6 0x2c94444856d0c92)) (q (w 0x2eec3c584af0a0e 0x1a0a14fc0e10a3a 0x109a257c4510f7e 0x2224257888d1222) (w 0x844408a3710ee 0x102427585090242 0x16f2204c51d053e 0xa7c0ea4427947e))) (q (q (w 0x2e1a14fc1210042 0x1e2c290829f0992 0x1024070851d1776 0x20e0fd8082853f) (w 0x2eec3c5829f1516 0xfe429080e10a3a 0x330455a8f06853f 0x3841fc84a3011e)) (q (w 0xa4a204c51d1776 0x78c0f6802505a2 0x3841fc809f19a2 0x2aec28e8bbb0042) (w 0x7ec1fc8a230812 0x7b601081d4804b 0xcec1a78a051375 0xe945b1892f153e))))))) (q (q (q (q (q (q (w 0x84086864903da 0xa7c20485930242 0x23cc012850900f2 0xa845b181d4804b) (w 0x844798593004a 0x2a7a012c4090242 0x3ee4149833b0536 0x33440f1889d0152)) (q (w 0x43403c802503db 0x2eec01080e107f2 0x128c14f84090a3a 0xb460ad843a804b) (w 0x178c341845311f9 0x2aec26281d48813 0x484250802104f6 0xb4616889d48877))) (q (q (w 0x24f425fc2f519b1 0x2a3c1968f89098a 0x164c6a580630532 0xfe425084730876) (w 0x38428e8bbb004a 0x1740f6443b83f6 0xfe4086843b00f2 0x2eec14f802101c2)) (q (w 0x330202ec0250a3a 0x192416241ed9e06 0x12846a584c90b26 0x38428e8bbb07f2) (w 0x3841fc8ab503da 0x7b602e851d1776 0x142422882f52085 0x132426184090b26)))) (q (q (q (w 0x128414c84c713fe 0xcb428e8bbb07f2 0x7ec0f6805d011e 0x9601281ed00c6) (w 0x14747c484af00dd 0x130c27585d10a12 0xfe425089ff0992 0x3ee40fd805d011e)) (q (w 0xfe428e8bbb004a 0xb44486402581c2 0x3bc79a405d92e6 0x148401241ed8b26) (w 0x221c5728816804b 0xf8c2058902853f 0x1742598c5a85eb 0xa741a08a9e80bb))) (q (q (w 0x240440f893500fe 0x357c7c4407f908e 0x13c42e8829d99a2 0xfe429084e91446) (w 0x23cc55d432d83f6 0x14841fc8a23065a 0xa72196c1fb09d2 0x13c42e8832d08ba)) (q (w 0x2bf43868ada853b 0x13a407083f9053a 0xcb422e8cd11abe 0xa760fd84f10ba2) (w 0x2ac2196c0b70531 0x178c6688aef08a6 0xfe4290851d06b2 0x13ac57e8a8a87c7))))) (q (q (q (q (w 0x37f4290851d06b2 0x2b1a1acc1fb07f2 0x2e405b8a8b1452 0x357c2da802d1ac2) (w 0x3846fe83590ba2 0xa74290851d004a 0x27c05b8ac686b3 0x10262e88d611452)) (q (w 0x102e80d82d12041 0x89404f80b71a19 0x3692204c5b50812 0x17602e8b7d05a2) (w 0x1d02112cd610449 0x32fc037800f1e6e 0xb4112821b041e 0x112c0dd805d03f6))) (q (q (w 0x1024561808f0946 0xb40988a17094a 0x9426f810d0b6a 0x174407088d106b2) (w 0x147429086eb081a 0x27c196402d853a 0x357c14e85211e0a 0x2b6a02ec5d1005a)) (q (w 0x17440168d5f176a 0x1484375840d08c6 0xa74070805d0a3a 0x16ca02ec595005b) (w 0x23cc2258da505a2 0x13ac1fc808309be 0xa74086805d1576 0xb4275808306b2)))) (q (q (q (w 0x33e202ec3f90a42 0xa742908adb004e 0x17401684eb07c6 0x2bbc56d402d81c2) (w 0x147407083f9004e 0x33e458d84a080bb 0xb429083f900ba 0x159c24e405d83f6)) (q (w 0x7ec1fc84e902fe 0xcbc79c892e844b 0x131470986491032 0x4341a88593098e) (w 0x1409881cb0a42 0xb4070802500ba 0x1742908350853b 0x13ac09e87bc865b))) (q (q (w 0xa74196817f09d2 0x14098802d07f2 0x7ec070802500ba 0x2a2c10d840a853b) (w 0x174409e874100de 0x5fc26284eb0a12 0x23cc11284a10896 0x14098829d013e)) (q (w 0x1474290802d00ba 0x137c1fc810d004a 0x1b92012c1fb01c2 0x18c2e88d0d0012) (w 0x14842748d4b16c2 0x5fc070812b0216 0x7ec01280a707f2 0x7ec1fc817f09d6)))))) (q (q (q (q (q (w 0x242628aba8013 0x14840d084a08013 0x940968009004a 0xb609680248013) (w 0xbda02ec64b1309 0x32dc6b0843f1b42 0x11741f18ada844b 0x9409580e109d2)) (q (w 0x2bf41128f88853b 0xfe40d084730942 0x4ac016800901c2 0x1a340fd8521004a) (w 0xa7428e85210dd6 0x273430482248343 0x3841fc837f196e 0x1474095802d0012))) (q (q (w 0x3c12004c025013a 0x27403180091a1a 0x103427584630ba2 0x4ac016829d0342) (w 0x9c10e4009804a 0x79a016c02d0946 0xb42518027013a 0x242908b6101c2)) (q (w 0x3847834027804a 0x242908b610b26 0x128a013c027004a 0x940048521013a) (w 0x2409580268013 0x14fc3914009804a 0x26ba012c1fb0a3e 0x26144bb89130192)))) (q (q (q (w 0x173c34a4027910a 0x3860fd8d08805b 0x6860fd8c811bbd 0x104a112c2c10c75) (w 0x7ec526429d83f6 0xcb60fd85488583 0x5fa1acc1fb1639 0x7ec5a7417f83f6)) (q (w 0x10260fd8b4287c7 0x1c8a16cc1fb05b1 0x7ec2a8440b83f6 0x4e0fd80128827) (w 0x3202007c1fb001d 0x7ec4e3443b83f6 0x11460fd8598887f 0x34fa229c1fb0aa9))) (q (q (w 0x7ec619449d83f6 0x12ce0fd8d2c895f 0x27ea261c1fb1a01 0x7ec05844c783f6) (w 0x133e0fd851a8163 0x2bf2266c1fb0999 0x7ec3d144f183f6 0x14360fd8dbe8a17)) (q (w 0x3aea288c1fb1b35 0x7ec758451b83f6 0x14960fd8efc8a3b 0x27f22a4c1fb2029) (w 0x7ec511454f83f6 0x15560fd88c28aa3 0x226a2aec1fb0bc9 0x7ec59b456783f6))))) (q (q (q (q (w 0x15fe0fd85908adb 0x38022c6c1fb1a0d 0x7ec3dd459183f6 0xda60fd83688b33) (w 0x40022d1c1fb1cd1 0x7ec4e245a583f6 0x6360fd818c8b53 0x23822dcc1fb1e55)) (q (w 0x7ec57a45cb83f6 0x4460fd81108bb7 0x2902103c1fb040d 0x7ec46745dd83f6) (w 0x132e0fd84ca8bbf 0x1a22001c1fb0005 0x7ec7b345e583f6 0xf9e0fd83e68bd7))) (q (q (w 0x3022f7c1fb10d9 0x7ec01f40c183f6 0x121e0fd8486807f 0xdea178c1fb05e1) (w 0x7ec214437b83f6 0x17ce0fd8e728853 0x2afa0fdc1fb0701 0x5044b943818576)) (q (w 0x26140878a688bf3 0x1ac1bb864b02fa 0x2afc01088f1130e 0x29a46a882588c63) (w 0x6c4318817d0c77 0x18c61c08abf0042 0x2afc31eca6902f9 0x43c111463f8702)))) (q (q (q (w 0x190601087051c86 0xe1c16d826702a1 0xc943b0876b0706 0x2d04100864114ce) (w 0x1425e8e3500b6 0x23c431f824104b2 0x243455f81ab0042 0xe0431883eb072a)) (q (w 0x544134863c82a3 0xe0455f863107d6 0x1d144c3806702a3 0xe061008d7084d3) (w 0x1e41008a5d0331 0x1740878d210526 0xda41b588370226 0x8447889870676))) (q (q (w 0x1c1415d82691102 0x3fb41f38b2e8c63 0x1c14721863114ee 0x17e2318c2bb0042) (w 0x1dac53d87f304ce 0x203c80182db0e76 0x243442f85f980f2 0x3b041e08b15131e)) (q (w 0x84478898700d6 0x1ae53b82691102 0x5f22fcc5f90529 0x96402d80631672) (w 0x24341de885f0bf2 0x263c71d83e71cc2 0x9a444088f1130e 0x336453b80210576)))))))) (q (q (q (q (q (q (q (w 0x83c72e405b80d6 0xefc6fb8e6119b6 0x29dc66c806b00b6 0x1b844b9405b8576) (w 0x3dfc100851502b6 0x39841b088370226 0x9a4440890d1bea 0x16c1f2833b0576)) (q (w 0x1b8c01088f1012a 0x164374897280d7 0x25ca1dec06b131e 0x294c0ad869904ce) (w 0x80441b81130a2a 0x39847bf85ff06c2 0x9a444088f11b52 0xcec318898d0042))) (q (q (w 0x1ac3fe898f07ca 0xef4486805b0576 0x51c7bd817c80d7 0x18c40358377027a) (w 0x261c02e805b0042 0x1764c3806700b7 0x11ac09a8773026d 0x11841d1804480cf)) (q (w 0x19ea022c5810282 0x3ba035c3f107e6 0x193449b426984f6 0x72c56086f086ef) (w 0xd240de86e90c5a 0xcec36385ff0cd6 0x147453b87e10fe2 0x1ac46687d30576)))) (q (q (q (w 0x256c71d82690d32 0x9a636185950dc6 0xaec02c8f5906ed 0x17443748f0d1276) (w 0x256c71d831b0b2a 0x9a613489570e0a 0x292c33784770659 0x247bd437f86fe)) (q (w 0x4144ab43bd97e2 0x99c22c85d10876 0x20bc754893b0ae6 0x434004813f05a2) (w 0xc6c1f883ed07de 0x21e41de852d083e 0x1dd4280893a827f 0x131c03c809f1c56))) (q (q (w 0xfc41f78879027e 0x10a409282f6827f 0xf962ff8e6485ef 0xfb41de868b027d) (w 0xaec7cc890505ee 0x4fe13480ef06ee 0xef2134c52d0779 0x118666783f38876)) (q (w 0xd0c0358ae30d95 0x2d6429685ff12ae 0x1b8c4ad83bd196e 0x17441bb813f123e) (w 0x38ac49d406b8b2a 0x12ec2398aed00f2 0xfc41f683ef065a 0x255a2fcc3bd083e))))) (q (q (q (q (w 0x10d411789db0d96 0xb6c14d82a30e7a 0x3c74513880d05aa 0x227c03c80991e4e) (w 0x3bc2f1865907fa 0x20bc1a083bd0a5a 0xddc03589050bf2 0x75216ac13f123e)) (q (w 0x107c16a84a10992 0x1ac48285f90322 0x2d8a16ac13f06ee 0xb4449d82d50ada) (w 0xfbc2fc882f0226 0x107c035890507e2 0x2962035c377077a 0x35c441782d18402))) (q (q (w 0xa6c333810d023a 0x127417b84291a36 0x3bc20f806b10f2 0x1ae1bb813f123e) (w 0x4fe1f883ef10f5 0x1112035c06b1295 0xd6216ac3f107de 0x17fc5af42cb8596)) (q (w 0x251c325894a86b3 0xef2035c06b06ef 0x108420543fd8a86 0x2942614445814a) (w 0x253c321894a8adb 0x252a035c06b0bf3 0x1294165463181de 0x19344a542cb8aea)))) (q (q (q (w 0xfc41f784268c7b 0x15ec35b895a87df 0xb6449f83ef87de 0x1294133893b07da) (w 0x99c1f7893a87db 0xfc631e893687df 0xfc2178c2f10b91 0x6b443c43f1877a)) (q (w 0x50409f893f10ae 0x1da43cf87f305aa 0xa6c1ec87770ef2 0x85c01f844f0676) (w 0x1654482839d0c62 0x1ac4748021123e 0x252c133893b12b6 0xfbc29d893e807f))) (q (q (w 0xfc1f684a507e2 0x91c1da403f8d6e 0x17e401f8376827f 0x91e1cd903c807f) (w 0xb560868079098d 0xf661de843f1495 0x24da1f6c27b0c61 0xfc2e8864d1abe)) (q (w 0xddc1f688cd042e 0x66201fc06b11d2 0x1dfc3a183df1592 0xfe01f894a80d7) (w 0x107c1de853b0815 0xfb620d829c86ef 0x22f21f7c5d10b29 0x65a1f8c61106ba)))))) (q (q (q (q (q (w 0x494524440b93b2 0x13342e444278256 0x13365f98194887f 0x328c1ef8afb1055) (w 0x14ee6fd87b70efe 0x1a9a2fcc97d1f11 0x184601f85790aee 0x110e1de8443196d)) (q (w 0x3752318c1270a01 0x57400680070352 0x15ec5cf41238246 0x131a31ec927124a) (w 0x1adc4de463f821a 0x8ec6f884d08cc3 0x9de2c5827689a3 0x652339ce951e89))) (q (q (w 0x388a33dc32314be 0x126c291808f07c6 0x328459c467f8946 0x1a4620f87f48d13) (w 0x1a561de854b00dd 0x12c13287150f91 0x1bdc068801d08d2 0x6546158563030e)) (q (w 0x1ce43cf87330fe6 0xfc2c087770ef2 0x3465318592803b 0x61e03b85011f11) (w 0x99649785ab0491 0x222476886e11379 0x61a234c91710ce 0x1144670418781ba)))) (q (q (q (w 0x3564777860f1a2e 0x544138a31042e 0x39f22d5c5d1001a 0x2fb2307cabb030e) (w 0x10ea34ec3410226 0x2ad4037845101c6 0x540038f890886 0x61c27985d1001a)) (q (w 0x1a547c440e384ce 0x38c23488410ba2 0x273a071c2670c1e 0x43406f83310676) (w 0x363c7c487ef042e 0x61c55d84b71112 0x156407989bd073a 0x38c47d8021125e))) (q (q (w 0x16ac7c440df922e 0x2aec07188fb01be 0x1ba4133818709e6 0x26a47da80d081bf) (w 0x3ce06f807681c7 0x34ea0c3c21712a5 0x3cc0068077083e 0x322a198cabb1f12)) (q (w 0x26c2221c57b1472 0xd0445044698282 0x1adc23489bc896f 0x13d42a2852688d3) (w 0x5c44b545598236 0x2224079897b020e 0x165448b86610662 0x70c40c81c5125e))))) (q (q (q (q (w 0xe7412441078676 0x16542d5c9171d3a 0x183e47d86b7137a 0xcc444480f3020e) (w 0x71449781bf1082 0x24bc30782ef1db2 0x3cc0df81c51082 0x1b94083c3311112)) (q (w 0x2aea307c6ed01e6 0x102a307c60f0346 0x22242c98b29117e 0x37d45bb83788d4f) (w 0x1a9c53180e705ca 0x3a74010892f0676 0xb1407983311112 0xddc7da42e5801a))) (q (q (w 0xb946a385930152 0x341628331000e 0x183c4de86e31f12 0x3e22172c1bf0386) (w 0x19344b5860f877a 0xb6c33d46a79362 0x1abe48b8e9d0d53 0x1a9c1f785430bf1)) (q (w 0x71449783410d5e 0x23ec0df86351082 0xcc4444810705ca 0x172c4d4410781e6) (w 0x172e55a807685cb 0x1c2a18bbf05ca 0x22ea172c00d002a 0xe241d0862900a2)))) (q (q (q (w 0xb6c16b8b19068a 0x219c4cc89170d5e 0x3f140ca873b0ed6 0x15d417289bb0dc6) (w 0x29ec4bd84db0aca 0x41c7e281950e76 0x9ec198888901e6 0xcbc0e5884080a3)) (q (w 0x1b0c37186af068e 0xcc444480f30636 0xbb420d82c085af 0x26ec2a182e50a46) (w 0x5402884df05ae 0x1c2a185ca80a3 0x26c216bc00d002a 0xb5c7c442e58c3e))) (q (q (w 0xb9437887c71376 0x1444de85810ac6 0x1fcc53d886712f6 0x41c7e281950e76) (w 0x2aec198888901e6 0x1dc55a8f8880a3 0x5400686350a8a 0x1c198888900a2)) (q (w 0x2246e7806e80a3 0x3b942c984410ba2 0x22619880f30346 0x23ec04480f30dc9) (w 0x3e22044c10700a2 0x17440d1c0770d22 0x159c07142d78a86 0xb1429380e70b42))))))) (q (q (q (q (q (q (w 0x22402888fb001a 0xb5c553843f0113 0xb5e02888fb002a 0x840838331039d) (w 0xb5e16b805111f6 0x2242f580e701c5 0xb5c2a285cd0a4e 0x5402888fb058a)) (q (w 0x2262ac8051801a 0x1dac2ca8469122d 0x2eac39d87f314f6 0x21044bd802111f6) (w 0x23ec2ca826481c7 0x1dc7c483031f8a 0x219c044884101c6 0x3cc1988889020e))) (q (q (w 0x298c55d405180a2 0x22617781271f12 0x37ec17e842d0c21 0x1eb436486cb0b76) (w 0x19ec39e873913b6 0x1982071c195171e 0x25ec02889890af6 0x119422b410781e6)) (q (w 0x1c5c1968a090f26 0x12c2938b971082 0x158c0868113022e 0x1e7c4b58195032e) (w 0x1edc3d6848f0e86 0x22e406380150b76 0x2624198888912f6 0x41c01f80f300a2)))) (q (q (q (w 0x41e04484f511f6 0x274c093c11b0a4d 0x13d402881070a5a 0x29ec2338562820f) (w 0x136c62d873b1642 0x14c429a857b032a 0x46c35b8841137a 0x31c2968527021a)) (q (w 0xcc4444897b1332 0x3cc27a80511312 0x1eb46fd866084cb 0xb1608981950e72) (w 0xb14420854b024d 0x23ec27a810704ca 0x2224079897b0112 0x14602889890662))) (q (q (w 0x163a044c03f0e2d 0xfc1ff40f3807e 0x99601f8786820f 0x1e32162c03f14d5) (w 0xfc38542d7807e 0xd1601f8c1e85cb 0x10a1d0c03f1e85 0xfc7af4043807e)) (q (w 0x10fe01f8f4c87ff 0x161201bc03f006d 0xfc0694469807e 0x32e01f80ca81a7) (w 0x12c226dc03f0a71 0xfc04544b1807e 0x1f601f807c8117 0x1232034c03f00d1))))) (q (q (q (q (w 0xfc033448d807e 0x1ed404f8aba807f 0x19e2638b9709ea 0x216227ac09f0f69) (w 0x42c40545318042 0x81e38282068a6b 0x62a29ccf251efd 0x842b4418b8636)) (q (w 0xef44658b968ab3 0x20c28284b28ac7 0x20e008841f077a 0x12ce041809f1e09) (w 0x15cc6f5814d0595 0xa6c25e8e351426 0x164c66c858b148e 0x19e47818f79203e))) (q (q (w 0x13c427484872036 0x44332849f094a 0x11740418b470042 0x219a041c6e90966) (w 0x1924497891716ba 0x27c2c982a11c26 0x20c03c808f013a 0x2ce47c442a18042)) (q (w 0xa86041845d0542 0x121c0048e971041 0x1174008809f1392 0xb2e150808304ce) (w 0x121c20384170cfd 0x882259c45d0022 0x99c00284b30012 0x174434a81d48013)))) (q (q (q (w 0x23c04e850502fe 0x2ce41de8a4b0966 0x4415082cb0012 0x20c133802108ba) (w 0x88a004c6e10dd2 0x17c686408383e6 0x27c22e8b39000a 0x291c66c405f8012)) (q (w 0x15d480d8679203e 0xc4c27484870ae6 0x127c25289c909e2 0x343412886e10436) (w 0x2ce4004801100be 0xa6c04f800508ba 0x27c22e8b391f12 0x15fc552817e811f))) (q (q (w 0x27c24f89c90022 0x393c1cf409d88ba 0x94404e808f1c6a 0x1402f86e11a1a) (w 0x27c22e8b3911e6 0x393c6d4405f8012 0xcdc4da408f9c6a 0x26dc47c892d122a)) (q (w 0x17446b08f02813b 0x17c2c98009000a 0x1ff457b400984ce 0x94617282c48443) (w 0xa86191869b05ba 0xb2e2e786930f51 0x30ba16ec4df1c55 0x7ec268439f842e)))))) (q (q (q (q (q (w 0x96c61f445d8c12 0xaf4227422d845a 0x28b4647425b842e 0x4be09784c2890f) (w 0xe241cb83991175 0x65c39d876b1632 0x295c1ef44b385b6 0x130e7b683dc897b)) (q (w 0x13461a081130d5d 0x22ea2b2c5d10d29 0x1a5403b40498092 0x134442085d11f12) (w 0x15a603d83fe89a3 0x10bc00c85790195 0x4dc09a85bb0b7e 0x11c3b2872f0f3a))) (q (q (w 0x44c42783230cf6 0x640ac803e808f 0x65451385bb0b7e 0x1cbc38e879d026e) (w 0x19dc5cf40198226 0x41c17081590af2 0x1c9c394875905ca 0x6c066850301e2)) (q (w 0xbf409b81350862 0x10b415080d28197 0x16fc0ac801f0af2 0x1edc0ca8a270b76) (w 0x32c39587310e72 0x2b7c365832505fa 0x11c00c87e90eca 0x20ca00cc5370226)))) (q (q (q (w 0x1c4a065c96f068e 0x1a3c4a840cd85ca 0xfd46ac889281a7 0x34a083c1e703c6) (w 0x1f6a069c6430c9a 0x17f400b828f0572 0x78c1fa81e7043a 0x1f445054107820e)) (q (w 0x41c56d41358af6 0x9640418d16820f 0x3be437488108107 0x1b2434c84e682b3) (w 0x107c0ac875f0fc2 0x17443708347020a 0x1a6465b84e6820b 0x1f8436586c90bfe))) (q (q (w 0x167a0acc5d10ebe 0x1a64408805b04ee 0x1dc273810b0372 0x14040f0405b9522) (w 0x29cc02d805f1abe 0x1094082810d0226 0x16e37083470ba2 0x1f7c6e68015020d)) (q (w 0x1a1421d8bdc80bf 0x18244008da8820b 0x1a1421d8284820f 0x44c33d41e39bce) (w 0x379c1888104843b 0xd1c10e41e383c6 0x2ce0598d46843b 0xa8650a8b090711))))) (q (q (q (q (w 0x1e427e84d305b6 0x1ce43af8769032e 0xb843bb83de85c3 0x102a170c923115e) (w 0x169419d8a8f00f2 0x85c431829b1e8a 0xbf616d821c85cb 0xc4658c8a2b0791)) (q (w 0x1dbc50a8f1b0711 0x1b7c6b4442f8eca 0xa5c14a82010482 0x10bc38e819700f2) (w 0xb6c4b788af1246 0x14cc128443191da 0x16f4233804b09c2 0x65c5f18f690b76))) (q (q (w 0x15f438e87a50f3a 0xcec100832084a3 0xe5412083eb0526 0x1d943b78b190712) (w 0x2d2c0e9446785b6 0xb261648e2e83a7 0x47a269cef50b25 0x15ec5ff411f8236)) (q (w 0xe061c0832489c3 0xf3e20183cf1e15 0xef227ec9cb10cd 0x14aa012c4c7004a) (w 0x164a281c5291196 0x8dc2d245859a2e 0x15ca14cc2970532 0xc820b2c4f302ca)))) (q (q (q (w 0x3a342c943218676 0xb6356802c8ae7 0x2642c9458f89d6 0x168639085928b3f) (w 0x28022d2c2bd0b25 0x33f22e5c34f0056 0x24e00280930846 0x108e0a98755070d)) (q (w 0x152c64483bd0211 0x16542ac85928b9b 0x1d3c2e68f031f12 0x164a2e6c36b0a96) (w 0x32c40e945cf80b2 0x71c15d81bd0ab2 0x3e242c988430e0a 0xdac08483bd1e06))) (q (q (w 0x17340e9c54b1912 0x25e22e6c1b10b6e 0x1b8c37489b700b2 0x1b84128897880b3) (w 0x16744db8117022a 0x534021825188ce 0x219402c891505b6 0x17e62c982bb037a)) (q (w 0x265445a8f031f12 0x221c01088f90b6e 0x18462e689b50362 0xef479f85f900ed) (w 0x16dc4ca88b50c22 0x6c4443802111f2 0x9422fcc5cd136a 0x6f4432814d04ee))))))))) (q (q (q (q (q (q (q (q (w 0x23e44ca88b50576 0x26d40d888870042 0x9462fc852d0b9a 0x19862c985db1e7d) (w 0x14fc2e8802104a2 0x191c4b442518bf2 0x19de2e889b10d2a 0x94448a80590cc1)) (q (w 0x174401085b70cee 0x94630885f90a7e 0x88451080551555 0x164c15d8595037a) (w 0x9442e680211e06 0x269c55682510d6e 0x17e608d81e68b9b 0x2644db87ed0269))) (q (q (w 0x1dc01286b700f2 0x6c444389b11576 0x26da09ac5cd04a2 0xaec35b85931f0e) (w 0xcb440b84bb1746 0x221c1de8bdf0a5a 0x253412889790362 0x6f407645cd8b9a)) (q (w 0x4d42e68969091e 0x221c133897902b6 0x165448a82510362 0x494293413584a2) (w 0x117c68b412589e6 0x422128c0051692 0x13a428780170012 0x70422e41099bbe)))) (q (q (q (w 0xaaa22fc07708e2 0x59415d84990926 0x105c1de84511f12 0x424279852308be) (w 0x22d4443804310ca 0x1b844db894d132a 0x23e4133891505b6 0x26d437482510042)) (q (w 0x16dc09a883f0a6e 0x88c36740438a5a 0x26c415d822108ba 0x26c4b481b50c8e) (w 0x49400b80090356 0x1b8437482510086 0x14b429b89b504ce 0x4d441f80210b6e))) (q (q (w 0x1c1422e82668087 0x6d432389b108e2 0x42600489690b6e 0xaec4268d83011d) (w 0x14a432389b10e0a 0x25a44a68ddf1232 0x1408481310012 0x42609a800d0042)) (q (w 0x38d41a4805b1a45 0x8415d86e104ce 0x20fc47c8357000a 0x244b48043026a) (w 0x424092c021136a 0x7a46c183128213 0x191c4d887050576 0x253421d82670ba2))))) (q (q (q (q (w 0x25a400680050042 0x1609281090012 0x3522084c2bb1f11 0x2bb422c84f3150a) (w 0x3e245ed83f3002e 0x25344d8864712d2 0x49613385d1000a 0x13a404184970a45)) (q (w 0x19bc36984f104a2 0x156451080550cd6 0x1ba4370802116b2 0x99c42182bb0ba2) (w 0x136405e829484a3 0x11f461d81e90822 0xaec361802108e2 0x1b842e8812504a2))) (q (q (w 0x142db894d04ce 0x26c43708348800b 0x1409a89a70c8a 0x7a65138886824b) (w 0x12941558eaf00f2 0x1fa43a1879d0b7e 0x4942ff86cb0fd6 0x42432289b108e2)) (q (w 0x20fc4da8347134e 0x1401088f9026a 0x10c133805b0086 0x4d441f8005136a) (w 0x5e2002c02111f2 0x8f406040438bfe 0x1c143388a770bc6 0x12c44d886570576)))) (q (q (q (w 0xf140e08817096a 0x25344ca8fef0aee 0x25a4002897904f6 0x29c0f44125894a) (w 0x20fc01088f900f2 0x27ac7c441e9826a 0x127c20f84630212 0x1edc3a181e90942)) (q (w 0x12946a981250b76 0x4964b480050042 0xd2411983c514ed 0x107c72786410446) (w 0xa5c14a80b70842 0x2ae2119c0210576 0x3e241de841f0382 0x1edc3a181e90466))) (q (q (w 0x4d42db81250b7e 0xd22092c969000a 0x190469184670d6e 0x4247c48d0d052e) (w 0x54c724844b1672 0x221c29a810b122a 0x1d0c3cf8bab03d2 0x16ec3db87ad0f3a)) (q (w 0x25a409288650afa 0x4d441f802111f2 0xbfa084c00512f2 0x26dc1a489b50bfe) (w 0x1e7423386b7086a 0x219407681530b76 0x4d441f802111f2 0x16448a82bb12f2)))))) (q (q (q (q (q (w 0x191c4d8848908e2 0x4962db80050212 0x221c0e08b93102d 0x16448a81250356) (w 0x16dc08486471362 0x2882084c00512f2 0x10d4437866b059e 0x16480386e5018a)) (q (w 0x196415d87051c86 0x1664da89790042 0x4d441f853700ee 0x16dc00281090a5a) (w 0x14b429b80590c1e 0x4d441f85b70212 0x1adc7f74005800a 0x16ec2df84a515da))) (q (q (w 0x44c0cc87390f5a 0x1e42e888df110e 0x14b429e84730bb6 0x25341de841f07e6) (w 0x4d441f802111f2 0x142c98f03000a 0x13cc210801680b3 0x31600485270a52)) (q (w 0x142c980591e7d 0x56c16d80e280b3 0x221c0898019008e 0xd1c4ca88b50356) (w 0x26d429b802111f2 0x219409a883f00b2 0x11ac37780f2808f 0x1b2c2dd84ff085a)))) (q (q (q (w 0x13344ed87ad15be 0x65401b873d0e72 0xd1c5c7867b0a2a 0xa7a01bc1130a6e) (w 0x2b7c3f587430382 0x1644da80050b26 0x8447c88870226 0x622079c135107e)) (q (w 0x10fc39380f1050e 0x164c2db88b5010e 0x1644da8347000a 0x20fc01088f90226) (w 0xfa043c155026a 0xc942df85bb0036 0x1cb43b187ad026e 0x14dc1a3873d0e72))) (q (q (w 0x1a8c35080868037 0x66443289b701e6 0x11c01b81570036 0x1644da80050b26) (w 0x221c08988b5132a 0x4d441f802111f2 0xde02389790dc2 0x25e401b86e91229)) (q (w 0xde43281ab008e 0x3dec5cb8d811b6d 0x164c2db8f031e7e 0x4d40868059000a) (w 0x14146568556807f 0x3cfc7bd8b970dc2 0xfc2c98abb1e06 0x43402c80050b6e))))) (q (q (q (q (w 0x99c4bc403f826a 0x21e01b857d008f 0xc9436582010565 0x1edc3d8876713b6) (w 0x21c2dd8f031e7e 0x14dc1a380050b26 0x20fc02c89b5007e 0x21e01088f9026a)) (q (w 0x1edc3b38f130649 0x164c2dd8f031e7e 0xfc29b8347000a 0x4d441f8059136a) (w 0x21c2e8802111f2 0x25e437089b6800b 0xdc002857d0b16 0x1f845c181fe800b))) (q (q (w 0xde36180050eee 0x35a411585e70c0d 0x9943e086e3122a 0x1a64216846b136e) (w 0x1b24365869b0b7e 0x1df43af89db0f3a 0x196c4ca87770ef6 0x164a01fc005125a)) (q (w 0xa6c10082811cba 0x1e745f78036810f 0x164a01bc7650ebe 0x35a4100828101ae) (w 0x196c4d880370536 0x7e418d8005125a 0x3c4371891481e3 0x3fbc374809c81e3)))) (q (q (q (w 0xfc0ff80f101e7 0x3c600286c30636 0xfc77d809501e5 0x24b432d89b10d86) (w 0x3c6078831b000a 0x164c06b800501e5 0x19c471782351e06 0x1b0c18d81ff0536)) (q (w 0x2452079c1f3000a 0x1c2437180871ad2 0x279c34b8699136e 0xdc07880f3094a) (w 0x7fc32d89b10aea 0xf241ca86c30636 0xde002892d007e 0x178c1768b250c45))) (q (q (w 0x260467a8972807f 0x164a043c85d124a 0x93c2c940f18562 0x426317859281e7) (w 0x37ea092c39d14a9 0x276c14141358f66 0x27540ad873d01c6 0x17fc4f0873c81c7)) (q (w 0x164c1dc8a9a826f 0x16602c89868313 0x164a0e0cd210b25 0xf5402641e98eba) (w 0x7ce4138eee809b 0x17fc36589ef1ad1 0x2fe15880be83ff 0x26da115c2991a8d))))))) (q (q (q (q (q (q (w 0x163211ec9bd0c86 0x2cc115424f8c26 0x48408c422b842e 0xe7458c41198a5a) (w 0x94649988ff1386 0x1b1a132c10d0fdd 0x4843554281855e 0x14dc2ad883f0d02)) (q (w 0x12b45c980810922 0x1cec3ea86550b26 0x1d2c104873f0f2a 0x1ce43d684a9058a) (w 0x15e44ca857713aa 0x19342f1815b091e 0x96c05e85128103 0x20845e24209842e))) (q (q (w 0x205c5c98081021a 0x1e6c2fe84150412 0x85c24485d102fa 0x193432a8593122a) (w 0xe1419d83ac8103 0x275439d876b0bf6 0x5f47f7848e8413 0x137c0428e2a84b7)) (q (w 0x1134246852707fe 0x45408b852d0a66 0x15dc33d8037021a 0x33c424782db0686) (w 0x12240be88b5132a 0x1e144eb815b0c9a 0x206040840f0912 0x273a042c39d0621)))) (q (q (q (w 0x3a5407c42818502 0x3e610b8ee91e8a 0xa0603587eb0501 0x2cc1ca88070e11) (w 0xcec140810d0fde 0xecc2ff82c101f2 0x17443cd8a3118a2 0x82207cc217153a)) (q (w 0x8260ad839d04ca 0x24540ad80f90dc9 0x164c326848906ce 0x20fa132c0810caa) (w 0x2b9c17e81af037e 0x1934244879b19e2 0x204132840f02b6 0x204410484e68103))) (q (q (w 0x9962c9802b0d6e 0x96a140c0810d6d 0xa0412dc64d0912 0x2192140c40f02b6) (w 0x2c8c31a801d037e 0x139c04e839d0bf6 0x33c4573815b0d6e 0xa044eb8811116a)) (q (w 0x1934244865904ca 0x122415380810caa 0x20616a89d4803b 0x107c5d180bb05d5) (w 0x2ec5cd409d8992 0xddc6af841f1746 0xcdc4b84265898a 0x248c484896f11da))))) (q (q (q (q (w 0x46608c90268503 0x20cc17281210165 0x282c2528c230cde 0xa0e48481910a2e) (w 0x199c4ea8c231065 0x8ac2f7810d0242 0x242408c828300f2 0xecc10b896112de)) (q (w 0x3cfc2c982171462 0x64414889230ba2 0x3e47dd4283803a 0x248c48482910506) (w 0x3ba07cc01d0322 0x174448a828386c6 0x129404e8a80850f 0x107c0ad81911722))) (q (q (w 0x7b204ec3bd0a5a 0x27407ec07901fa 0x2e8420f8d59157e 0x3e42e882871972) (w 0x9942e88362813b 0x64407c809d0ba2 0x92c11380cc813b 0x1dac3b187770712)) (q (w 0x102c39d873d0e72 0x19ec08b81151416 0xa6c15e82e0819b 0xa4479f85930862) (w 0x3e600e81911212 0x44c25d832d1055 0x28a42968ae91746 0x246c48383bd083e)))) (q (q (q (w 0x3e419481ed91ca 0x2112113c5d1013a 0x25645c7832d0226 0x10ba125c52d131a) (w 0xcb441b882d1316 0x4345c7429f8a5a 0xbf414f8a731282 0x131425d84390496)) (q (w 0x2e8c30682db094a 0x28a465b852d07c2 0x89c0ad85d1077a 0x23b204ec09d01f2) (w 0x6241ce82090622 0x2424148896f12e2 0xa1c07cc1911246 0x164a0c4c01d013a))) (q (q (w 0x26dc104c27d0412 0x6242e88283125a 0x62600e809d01f2 0x3e419485d103d9) (w 0x7b60c4801d013a 0x1dbc38e80811415 0x2852040c15b04a2 0x1faa0acc34302b2)) (q (w 0x9436280791ee6 0x56449a882d0d32 0x357c65b82010bfe 0xf842e882db05fa) (w 0x56c04083bd0a5a 0x27407c818903da 0x7846af409d803a 0x5667378a1681f3)))))) (q (q (q (q (q (w 0x62646284c905bd 0x25c20f6c09d0d6d 0x2582104c9230412 0xc2442d835b037e) (w 0x1e7c3f989690282 0x1ddc3bc88330ed2 0x82447682810492 0x24241488971073a)) (q (w 0x7b400e81911246 0x27c05b8a8e8413 0x3bc10a8899044f 0x82448a841f0606) (w 0x89c0f3424b813a 0x2f92113c2151ab2 0x1034225807905ba 0x251452584a1080e))) (q (q (w 0x2e3c55e4251883e 0x13c42758b97021a 0x14b40ad8251094a 0xb2c19a4251877a) (w 0xb34054807116ae 0xd447ef813b0176 0xddc13285451746 0xc0c20f83bd098a)) (q (w 0xc0c113859304a2 0x2741048191083e 0x35640c440718496 0x1c409dc3fb07ea) (w 0x19b2038c2090322 0x17fc278855108ee 0x1b2c29f832d0536 0x1dfc4ed882b07be)))) (q (q (q (w 0x2eb43db87b10032 0x225c487852d1bf6 0x2d8c23b8c028497 0x92c48684c50be6) (w 0x246c48e88e50652 0x2f8a125c52d1206 0x29ec08d811f1f9a 0x282c26f873b172e)) (q (w 0x112c03c80a51c56 0x292c250806d08b6 0x47e20f83bd128a 0x4345c785fb131d) (w 0xcb42758a01172e 0x47c25284bb09e2 0x9460ad83bd0a5a 0x1e4500829b0815))) (q (q (w 0x13141bb85451746 0x9460ad83bd04a2 0x137c2528d1318b5 0x249c31e811f0af6) (w 0x24d40ad83bd0a5a 0x333409b8f1e823f 0x15145b184c11402 0x24cc08f85b7098a)) (q (w 0x14b4125825111ce 0x2741de841f0006 0x47e038820903da 0x2c9423b852d1805) (w 0x13140ac8b63142e 0x2e5c39285f8826f 0x1e42ed8e2b09be 0x1284206806d0896))))) (q (q (q (q (w 0x6444a28a4b06a2 0x249a036c41f077a 0x43403f85fb0192 0xcb42758a01172e) (w 0x129426484bb09e2 0x1b61de859300da 0x1a3405d87250151 0xddc1328ba306a2)) (q (w 0xc125806d098a 0x7b404e83bd083e 0x1c40c8811f0412 0x257458784188007) (w 0x248448382b911d6 0x7b410480710006 0x25e46ac80ee8007 0x1b12036c41f0ba2))) (q (q (w 0xa6c2ff8c8f13ba 0x1c634c866f0cd2 0x276c6478b810d89 0x1bcc3fd87f70efe) (w 0x1a641ce80710c5a 0x1fe077897880e3 0x27620f8303044d 0x7403f895f00da)) (q (w 0x8040ff406d8006 0xef46af8cb70a5a 0x257c054c5d100ff 0x24944bf8343003a) (w 0xc485806d11de 0xe741348a548177 0x2ee05d86b68193 0x128423b828d0cd9)))) (q (q (q (w 0x35c425289451496 0x25cc2ff80ef0b7e 0x14b409b86cb12f2 0x276c3ce83bd083e) (w 0x260419b877b0efa 0x1b447783430176 0x257c485892512fe 0x7ca001c01d0006)) (q (w 0x134447d401d8ba2 0xc03b406d8006 0x47e00185b28177 0x196a00ec01d1575) (w 0x7b6409815984d2 0x1b400ec0030039 0xca432d890c80db 0x27520ffc2691236))) (q (q (w 0x1f643a18a0b0ad2 0x82616d87131eee 0xcfc33d82d50815 0x130c1cc83970412) (w 0xb6c0ad85e30552 0x89e388806c8413 0xd0c125c3e10779 0x1ce431f89d484a3)) (q (w 0xf7c205877700f2 0x56c12881ed0552 0x9441441ed83fe 0xf8408686a884a3) (w 0x26412883bd098e 0x7fc0ad822703da 0x2ec03686490b26 0xd0c0ac41ed803a)))))))) (q (q (q (q (q (q (w 0x25fc4bd897311de 0x7405d800303da 0x2684321820883db 0x7fe47f891b1182) (w 0x2804104c6350cf5 0x1bb40ff881d0392 0x23fc040815b05b6 0xd0c5fd40819236)) (q (w 0x822040c0810393 0xef41f0854505b6 0x1b408f815b0102 0x7b400e80bb0006) (w 0xc6d680031b4a 0x1b61158592803b 0x2aea040c6910779 0x2ec00e8003013a))) (q (q (w 0x1a24006813083db 0x26404984c7004a 0x43405280668127 0x14b404980e31572) (w 0x26ec0c883bd083e 0x10742c988fb1312 0x2ec00e8003065e 0x2ba033c11f03da)) (q (w 0xef429681c90cb6 0x2ec00180670e22 0x29427a406783da 0x10742c9837701c7) (w 0x2ec00e800300a2 0x76033811f02b6 0x164c32180931551 0x72403c86490816)))) (q (q (q (w 0x56c0c8841f06ee 0x47c033801d0e22 0x36940f680bb0006 0xe0018dad0006) (w 0x7625385870b79 0x1c74033c3ff00f9 0x13419e876f0e26 0xe8205dc2a50546)) (q (w 0x45c29985d50112 0x329c0ab815503b6 0x28bc5f68a550472 0xe7434c8085810a) (w 0x5562998468823f 0xa0e4cd590b25 0x148441041db8dc2 0x160c130834483db))) (q (q (w 0x2ffc379801d0952 0x1dfc3f9879d191e 0xe743f587e30fd2 0x48441f401d8d32) (w 0x1b1c19d834f1a8e 0x28c42ff864d003a 0x3ad200ec6990ba2 0xcec3f18ee905a6)) (q (w 0x25a408c81250d8a 0x139c1ce8699003a 0x28c410b86e10bfe 0x1964408879b0ba2) (w 0x7679f859300ee 0xd0c370811f09cd 0x204400e8cf105b6 0x275c001879b02fa))))) (q (q (q (q (w 0x357c31881e0803b 0x4ec08cccb90012 0x4ee1a1807e823f 0x3ee20ffc3bd07c2) (w 0x64408f42098ce6 0x2aea113c5d1023f 0x7ce2e8822703e6 0x1b845008bed1385)) (q (w 0x784280810d0236 0x25640048d5f084a 0x246c4da80ef11fe 0xc00e81f30ba2) (w 0xcb432f8ae8844f 0x2bb448383bd083e 0x1a644f384a50457 0x239419486e1123a))) (q (q (w 0x7cc2e8890d04d2 0x7fc1138003003a 0x740f985d1044e 0x37c3da41f38006) (w 0x174408c40df8c86 0x280211cc921044f 0x2403f85010fba 0x2f6c44e88e71266)) (q (w 0x174411c825181de 0x240c001801d0012 0xa00ec1f3125a 0xb6200ec01d04ce) (w 0x1724785852709d2 0x8a2090c5450242 0x1a6409083a50b96 0x139c2ff857f073a)))) (q (q (q (w 0x1b845188a9d18a2 0x204479f8593042e 0x7400180770f36 0xc13389d70ba2) (w 0x174408f80028243 0x4842e880810242 0x2192040c00304ce 0x1a643bc814d1d6a)) (q (w 0x139c16d83c90622 0xbd43cd881119e2 0x139a08fc08103b6 0x18d4370881117da) (w 0x47c12a81bf1402 0x99c040801d0006 0x8aa08fc9d70006 0x13142e8891b0652))) (q (q (w 0x15fc59283e10a5a 0x1a3c00181db0ade 0x20400e811f0912 0x280431a8b128243) (w 0x48416d82f50a8a 0x15bc2bf8b2507c2 0x1224347800303b6 0x7ce040801d023e)) (q (w 0x1d7c4e18b85108d 0x280431a832317da 0x48416d81f3037e 0x15fc592852d07c2) (w 0xc262868f0ade 0x76c08f8489003a 0xd0c388401d8102 0x740374121865e)))))) (q (w 0xc133811f0ba2 0x242e88250803b 0x24b44818003023e 0xc1338081003a) (w 0x7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1117019714067316767),(2,12952879201),(4,14698537099),(7,98967590600843),(9,98967590600851),(11,80273610948714),(12,164713282907300581937537245383196120678425),(13,47688508767963225130042070982740590602),(16,1581239),(18,127007485796494),(19,5111736740246181738352931024535574),(20,1121520014421336178),(21,127005874454574),(22,9187514493733734596722),(25,136903090692231),(26,9150517408498885935224),(27,299616250035522591037837475895),(29,1035928528602734689),(31,1139543211977146471),(33,70424541223559464147681305),(34,312071160099040055815785258366232608341501504794107921),(35,7651278938),(36,262473513392659557448776220687),(38,52174531574135881825906638357912756270),(40,1080944732324888602),(42,1941675),(44,136904231624810),(45,4685778894517870566322659622576153),(46,123158255755360),(47,6752310067930112245898),(50,1049440979571302569),(51,963203790937091817228520792074),(52,7869884441453394024628792597020689),(53,130872677081342682534764566),(54,1040432129304018990),(55,9150666051479267827827),(56,596749967690404270428587040827),(57,66497856833785376934101137),(59,1966286),(62,117578587760863920896786449),(63,571996610096150958848310968375),(65,569508639837290073493062369414),(66,1393961290849892336728013644362018945598111775),(67,623989487689375270816709279792),(68,1841990940500246534),(69,193132550029904561722414415878),(70,571996608915730494711707213879),(71,623994624923087333194286334091),(72,97317987409966),(73,571994192244858543602694078609),(74,139104395567159),(78,69823509795508361933217906),(84,69823103579790131383959607),(86,534846621005643302456234467466),(87,15033311328),(88,98968060395688),(89,1040432131384664214),(91,981898531509198990),(92,932341339932188702),(93,10505725093935134790259932359499017140886546030602),(95,8892366574258851537069),(96,614091105863399083881348481192),(97,1013416022721683479),(98,986407079542702186),(100,571990864673241761271767326776),(101,9150512885651294593079),(102,80076041099541893366844659886790242649859148422004750),(104,1040432131183132718),(105,15101091947),(106,1121528810648805490),(107,1139507474493440166),(111,8855423557507694510187),(112,8302007725051442905245),(113,8855369496720516964464),(116,716152614362857526),(118,981897978934206557),(119,1425515),(120,132503030833198),(121,102815948431406),(124,69823804943417936849223814),(126,8892262997514197917711),(128,65289853396423623583121544),(129,66498779238556251163148428),(130,9187577559523089989808),(131,76171514199764861501964403),(132,1121523314097201198),(133,12550791327),(135,9298280541963484004523),(136,9187514500330670375112),(140,8523413695980014944439),(144,74962256118053577792364599),(145,7600882812768327278739),(146,37783396492985339442847800),(147,118761349914771),(151,113811735560327),(153,6457112614357624340626),(154,37782510941183410327478328),(155,596755109056619385512457150520),(156,986388934379659398),(157,571996610096150958848713646135),(159,63145470000320874737957369572219166779),(160,940939013525403961419945697309),(161,1085468127255675049),(168,8892339555959890501728),(170,123314898163171308824371229),(172,69823103579789034422542392),(178,990912328102027411),(180,2312442299146564760276648040136722),(184,113811735601266),(188,37783396443450693088903193),(189,8043492070650799120522),(190,15034073184),(191,1013426478418354370),(192,4612095886679368613917),(193,1013429223371161624),(195,8523220017003560591474),(196,1085481322737418398),(197,76170849896271038212735031),(198,98967590600871),(201,788217356501565579),(205,16980508838),(206,309519770017737200168606097422),(207,9150422796064212107291),(208,616557615696794525398805446802),(209,136355549823193),(215,539799892430658722247259652151),(224,1085462629361762350),(228,1040455772025577518),(233,9187487461137364230259),(236,10847144907794660253702),(238,1135020366264770651),(239,203417369329699),(240,873790146729820294),(241,1121528813870031024),(242,873796743799586950),(243,124804368777350),(244,1121528812326428718),(245,1687747),(246,7785422317698141175923),(247,932341891634405515),(248,873797843311214726),(250,13825359962),(251,626472924402976964624937893966),(253,9187564043225642967215),(254,69520872417657841049870433),(255,571996610096425681727873622075),(257,14020088509750865256508),(259,9335174030109292724418),(260,480376957082565696043135058035),(264,1121499123901980838),(266,932347389729431687),(269,8486434621845811880075),(270,4464359791307088150553),(271,139104396050625),(272,76171218835662160486801564),(273,1035927981128999046),(274,1085481873164476589),(275,8523382164184681078899),(278,282280554205729115229970063378),(279,277330306866150144393750085666),(280,75264524664630714949877934),(281,596752993030543627253041004686),(285,1121528813870252208),(286,16913399932),(287,15939103885649318182968),(289,1040455770481967273),(291,11584848044704326213661),(292,2398346975798534291481),(293,127007486033974),(294,72846303964405995347959950),(295,75264524651116617197437085),(298,123707273224246),(299,95669055742090),(300,102266125508746),(301,76170591758901411733299226),(302,8523238035801190350995),(303,170159794802573447013674270624883453288474),(305,63140865388219903370051416335550390344),(307,1794162),(308,15503843417),(309,510086308140224896344259682438),(310,15436529718),(311,1139543210769096880),(312,3549773284930045095105665733976090),(313,139104932905062),(314,1445724207648178236),(315,37783396492990288788676637),(316,5801308951070280309111458366570630),(319,16644882552),(322,1121528813870317752),(332,833264898855452814),(334,116561924391106),(336,52178486814857015110190098567072727066),(339,14631419994),(341,72845455409661261185933454),(342,1116995523670302840),(346,596749967690269139898234003485),(347,927840491164524716),(348,13893132430),(351,123709621993496),(354,1747451636638908488),(355,1884355),(356,1085494517749325969),(360,6161505284834560516118),(363,1837523629186318408),(364,1085491219483205826),(369,927828394523099279),(371,1085497268072366281),(374,139103657795805),(375,100617327632498),(376,9335092956520511045839),(377,819754100241612915),(379,8523328103945447137414),(381,72846525437937515333279914),(382,36574249060222102396944409),(384,9335169526511208890573),(387,9150449851754554531870),(388,126035128862779262621941786),(392,36574249087246450819522586),(395,69521278381151396480745587),(400,1396217593001820198),(404,9150449853955188408377),(405,9187564043224099520687),(406,119310703411353),(408,131952066846832),(409,4888630229769129475605779145097350),(411,11806479223652350386231),(420,76171477306277264442646680),(428,1693488165703065656),(431,136901681406105),(432,8892199941622327533721),(436,9187347845152077373612),(438,1121523315305160857),(439,75264192533143952200892568),(440,75264155675692297979297873),(441,1116998273120780440),(443,127008694198414),(445,1085481323140235403),(446,1035949424625729650),(447,72846303964405996555993241),(448,93700311349829279406284822),(450,94905288935630121780789279),(463,9187564043223428407471),(469,1855518784564428829),(473,72846525428928117323718822),(474,940931153109909574209830920251),(478,15503917263),(480,869295894897729693),(481,5132066196709777698117437411999896),(484,1441218405574606903),(485,1135043461982560371),(486,13873000950870357991480),(487,15101091960),(488,7748434236364347834515),(489,1135020366264541245),(491,12214255663),(492,1040453023850643650),(496,14564114486),(497,123709622419650),(498,70424541223559463946354717),(499,869298644482121896),(500,1121528812863414441),(502,1040448075846967490),(503,1859771),(504,76171514154702476680700019),(505,1121523314701467842),(510,136904701649103),(511,14351814606019314769930),(514,1139547611097399374),(516,69822624230189585816412306),(517,2398328957551734112270),(520,76171514199764864320528555),(521,1121520016837673154),(526,1966127),(529,4237569029563800524493243868552254913255809041),(530,127008761045127),(531,1134994527406342268),(532,1040445325121413270),(535,8681307118151712408278467210526746),(537,127243279833567804797796360),(538,1121528813869990002),(540,8523413689381267292328),(541,136903761952962),(542,9187564043225106227375),(543,14351832620417824284678),(544,1035930730914758803),(545,37782510941179012280967224),(546,977397681264910471),(547,1040428282691182727),(548,8892371093803075444872),(551,8892267494516890919078),(552,995415927595483293),(553,1121515617918664857),(555,12175328513094859710474),(558,41875732783973081929155758403452272755),(560,1121528813870244034),(561,119860459298954),(563,1059735010793124028277760385050),(567,1085473625216540847),(568,1884366),(569,113813212414094),(572,111611974123661),(573,29319845736435871566487583),(576,1013431425616298014),(577,16107372568),(578,837770147750010995),(579,37781330209935160542363690),(582,14315123814493904920648),(586,1035948324644380819),(590,113811198828679),(597,1085468127255666827),(599,1139532215182966941),(601,1282437145255753758576047104361166080951042058),(603,11806208973589176360985),(606,170978420654128),(607,1117019166458962054),(608,10201333784),(609,34759015660898587941142554),(611,127007485771918),(613,1085466478256726191),(614,2213875024314985824278),(615,119311173279886),(617,1040432681274703918),(618,8523413689381267243055),(621,36271464338120168576712728),(624,114852565094406982325723196),(625,69521278340602505079373983),(626,1522266157712302098),(627,16913121404),(631,117112149532786),(632,1085484072456282306),(635,981901281160478835),(638,16107405340),(640,1040451924338589843),(641,981893580485443699),(645,121510196502728),(646,8892375602350840627376),(648,810744701695393960),(653,842273747646120104),(654,7121294495597609738408),(658,98967590625448),(664,9335174030109896532046),(668,837766299459616903),(669,3772978842397303845547785587269680),(672,123708011003932),(676,1040445324047597707),(678,7600923335263932358715),(679,1040450825162973326),(682,76473450457220447221702850),(684,623997044324469246772938997935),(686,76473708761179823164465352),(689,8523377660582100615283),(690,1080990918054715507),(691,1013423729303273619),(693,121510196109427),(694,113811198754951),(695,1135039612752502985),(697,1085460979356147758),(703,1013431426891710658),(706,837760799686606894),(708,1950108668511100942),(710,1013431425616593053),(711,1121522765348094066),(712,1085484072456175761),(713,1425454),(714,1532018),(716,810744151738220686),(717,66497856869814173953056908),(718,477898052143236709364611104790),(719,113809185431598),(720,1085460978416574510),(721,6973711529761297465501),(722,132503030603822),(723,116010826260627),(724,6863013053119621095596),(725,4868318102953192130084776423186457),(726,11807033199947460124720),(727,1135030266232520860),(728,9187564043226246914162),(729,16107651130),(730,118760544723082),(732,72844680538322124993282214),(736,9298086840439994327101),(737,8486344547653704138899),(738,9298280541962477576307),(743,72846045642423970464227374),(744,1859699),(750,9187491979033998590146),(751,8892375600152152965314),(752,4543799551110257259754182165364767),(754,9187564043223227007144),(757,8302025743848804311234),(758,1135039612752101545),(765,37782289463144991978414102),(768,69521278336081311319507059),(769,1441218405574451217),(778,62569069307998211073687698),(779,1121528813870080169),(780,1117020816129196200),(781,9150666051479267647654),(786,7708172341677700124820318760296474),(789,1044962122311000233),(793,9335174030106943537182),(794,1013393482733314071),(797,512563398140874573238345498783),(800,75264524470945690712072326),(814,981898528287678579),(818,1085491219147604110),(826,41875712444610676883501047702744580152),(828,15436611648),(829,2066283061724846440470),(833,127007485902963),(834,1121528813870227632),(835,76473745654671270729228504),(837,1085489020795371696),(839,132506252238926),(842,8855477611153214087283),(846,37783174906860529969782809),(850,7158178969948368552070),(854,136905641074802),(859,2072690),(861,1135043461982355571),(863,1135039612819579088),(864,9187514500330804592840),(871,72846045561347634380341390),(872,117108257243250),(882,138553096355955),(890,8043712753078981705863),(892,119856365101171),(895,4611951758295274070038),(898,139104932995265),(902,114363102060679),(904,16643981425),(905,14315123789751604543522),(908,15089887040847405711394),(910,3514655),(911,3547451),(921,3416349),(922,3514653),(924,3383583),(928,136905573728409),(929,3547423),(931,8523233532200489115763),(932,7637740263871517638790),(934,12766119758996068589594),(936,3186983),(938,517276387849255355810583884236451918069777),(939,1121516167875862643),(943,3383607),(945,3449143),(947,3547447),(948,3383611),(949,3416379),(952,554655172496268449266531500182),(959,3547457),(961,9335174030110903435477),(964,80273610948709),(967,1035908187906162790),(968,3187019),(971,6863013045421294633075),(972,3187027),(973,16644685944),(974,3514721),(975,3383643),(976,3394610777814538117142),(986,1080944184179867760),(988,702641815480746012),(994,569508639874179046496250486899),(998,136355079839911),(1001,3383667),(1002,3416435),(1011,76171477306276165937881288),(1017,3416445),(1020,100617461899378),(1023,106394622638973023098249308),(1026,936862532618076299),(1028,1134992875118633051),(1032,13825949754),(1037,6863017558368448749683),(1048,851280397144834163),(1053,118757927313522),(1062,76171514199764863649734771),(1072,113809051148334),(1089,15436283928),(1093,1135041810433212531),(1096,4462655056206179551408873255616652),(1100,837749804301860922),(1102,864771402066083904),(1105,96768432914478),(1107,927821796849270862),(1108,981864992377716826),(1109,1008886590141939808),(1115,1035941176275222675),(1122,13960339651),(1124,74962293182698311858643142),(1125,981904029939548275),(1129,6863013050369096867955),(1130,1121523315976560841),(1137,14496981139),(1176,950359589014364275),(1203,932341340536184971),(1210,132504104607790),(1256,9150621011629736509529),(1258,1288079525166702614),(1259,13825998912),(1261,3449209),(1263,72846488431799449416114232),(1265,4464634536726975152184),(1266,1121523862846480534),(1267,4464634536726706651192),(1268,8486484160886587252763),(1272,2892091),(1276,118761216139399),(1280,1116998272919207993),(1281,8855419025868775497821),(1284,16108011627),(1285,1288079525166702606),(1286,932354533937168400),(1289,100615985512590),(1290,11437526296992653131814),(1296,8486322025807343861928),(1299,1288059732078305294),(1300,8892371099300633428145),(1303,4611978784842518511658),(1304,1044962122311065775),(1305,136904768422041),(1315,29319845686888028321480733),(1316,1134987379708313724),(1317,127007553347786),(1319,932341891298746414),(1320,3579082729848245289008),(1327,2547999),(1330,569508639874179046496250413171),(1332,932341891634380959),(1334,824241204979908742),(1337,1597590),(1338,932341340804694166),(1339,1085473625686343855),(1341,3416411),(1342,75262716644991569541431440),(1345,569518310358178057068713828399),(1346,127007485812883),(1348,4665464295148688608783003817214086),(1349,16107421726),(1351,1040432130981970062),(1352,13825720350),(1353,1134992872366907451),(1359,2398328957551734079502),(1361,932347939015483531),(1363,118761551487123),(1368,69823288434587174737920102),(1371,132505715417264),(1372,72543814295617704243101838),(1373,1966254),(1374,15033172015),(1375,15033811040),(1376,1135030266030686301),(1381,114363101986951),(1382,7084382987553988771984),(1384,1080944184179867695),(1387,8597218666330316988586),(1389,126453636219014),(1392,9298275992726473170974),(1395,1116998267818156087),(1396,571996609764109550677930729494),(1401,132506722214096),(1408,94002247481121952548454448),(1411,9335174030110903509197),(1420,11585073225236054728730),(1425,37782289463144991978414094),(1426,1085491220020134095),(1432,10201194520),(1433,932336942758183047),(1434,11585253399457786454071),(1436,127007486197902),(1439,14094229639),(1442,936862535503962271),(1443,132505044336841),(1451,1116998273120706712),(1456,932356186829086879),(1457,1085491219147604166),(1459,100617260679225),(1461,136905573990569),(1462,157786428899416),(1463,3579078226246335963158),(1465,132502963167313),(1466,37781330205426611837419534),(1467,136904298872982),(1468,2066283061724846407694),(1477,4612172457219889520669),(1483,127007687565462),(1484,12765709902292852490266),(1488,1085494518957400233),(1489,8892371094902654230704),(1490,932332544376094859),(1494,4612122915974116999197),(1499,101167352160403),(1503,136904298954960),(1504,123709823778905),(1517,1040455772629491847),(1518,1121530463808970968),(1524,1121530461929537689),(1526,37783174906860530037088278),(1527,193528073035864),(1533,16107618358),(1535,14020088512500852293692),(1537,72846488431799447537066040),(1538,819754099772031030),(1540,238046347968526),(1542,981886983818403975),(1548,14497136663),(1550,7158129430352400441490),(1560,118761349963929),(1562,1121528813870252205),(1565,132506655146185),(1571,226511274123320),(1572,1085495067505336465),(1577,118761148637319),(1579,127008089751687),(1583,7637780809464249835658),(1588,136904768463029),(1592,66195846802871445708161179),(1593,4612172460518827057181),(1597,136904701452438),(1598,136901546647641),(1599,75264524556531677361733805),(1605,1441220604597854264),(1607,1441220604597854256),(1608,1139547610493149365),(1610,842273746773524627),(1612,136904701403248),(1618,1121515068766748853),(1620,75264192600716640590872729),(1621,616566985867709923647262564411),(1626,986402681496264843),(1627,127558852821199),(1629,11584893080700599877643),(1634,76171514199764864320585902),(1638,1135039612819472587),(1644,15436873824),(1646,5050916748232006472816148891484312),(1647,27808651491856696255627278),(1649,66499000698578620929720463),(1655,113261912350774),(1656,13825916982),(1657,123708346933398),(1659,13825671192),(1660,981898531508961418),(1666,1085497266461343889),(1670,8486322025257252274310),(1672,1085463728873414798),(1676,13872514559911175979096),(1677,936862535235526815),(1680,1085463729074946190),(1681,1049465169229701254),(1683,8855279415932480438384),(1689,8265082710607321956496),(1691,873796744135131270),(1692,69520097636387947350704262),(1694,837765749099683982),(1697,1035943376841785478),(1701,7158124910807975280774),(1702,113812541137055),(1707,932332544376094855),(1709,113810125045895),(1710,8892371089404491858087),(1711,127008761307302),(1712,8523413689381267292294),(1714,108864201736338),(1716,11437499272096421175334),(1723,127008760782983),(1728,119860660609174),(1730,1135039611141693582),(1731,1121528813870399654),(1732,1040445877024710791),(1733,8265006121920630620221),(1734,7600896314770914394139),(1736,1585335794821431325),(1737,16643981359),(1746,16107913306),(1748,1135039612819210412),(1750,16107700288),(1752,9335169526511208620205),(1756,9335137963375833579550),(1758,132503030800430),(1762,936862534161489966),(1765,824246152782233734),(1767,9187519004479986278547),(1769,109412078534791),(1772,56826413423925238221193367),(1773,842269348727054478),(1777,1040455770549117063),(1778,1044962120163614886),(1779,136905372786883),(1784,1008923428546789520),(1788,1121528814205984944),(1789,1585335794821455960),(1790,15436333086),(1793,10552519497145680912406),(1795,9335174027362191507637),(1796,10603585566),(1799,34758831188952601950732314),(1803,1013423729169260689),(1808,9335174030110903435433),(1809,8855446081008154804368),(1810,8080547694432385982598),(1821,1135039612752240809),(1824,981898531710288010),(1825,1135044011469701289),(1831,128106460790951),(1845,1035926881885814886),(1850,113949523351640946600230926),(1856,1040455771018895529),(1861,1121530463808970936),(1863,58639654547857848767987850),(1872,1040432681274695839),(1875,8744738590020196720838),(1888,869297544769167533),(1897,1085494515534741673),(1898,6899906541816393212058),(1899,8486484144393913065499),(1901,7158178974346951868550),(1906,102816686727315),(1908,1040432681274720431),(1911,74962256293718160435437736),(1916,11437499272096421175318),(1917,98967590600810),(1920,80273610948655),(1921,1884207),(1922,1884334),(1925,1769667),(1926,75264524642109965081100456),(1931,93469629595694),(1932,1085473625686343726),(1935,10551947470167238500377),(1937,10551803352778528759833),(1939,2398324455051618361358),(1945,873792346222944394),(1951,1687599),(1956,10200932376),(1976,1085495068646301872),(1980,16913318012),(1983,837766299459616934),(1988,1966310),(1993,932341891634348167),(1995,96768164479022),(2001,1121528813870096557),(2006,15436726319),(2013,1687726),(2015,8265136755452319170704),(2019,8043708243427744768027),(2039,1135026959979126877),(2042,12885426223),(2049,1288061931101593614),(2054,3579078221848289452046),(2061,15436562490),(2063,15436316700),(2064,15436824666),(2067,9150512885652569923662),(2070,72846488427326089177825432),(2092,977390532828741798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577892 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c200ec8d30b25 0xc80d40818006 0x76e001827e823f 0xee01d82151e09) (w 0x9b4040800303b6 0x10ba0f9c00319b2 0x282c205871d0536 0x8a60ad834300f2)) (q (w 0x1c6403d82a50815 0x14cc24682d707fe 0x11ec40b8579006e 0x8a424f84a50992) (w 0x2d1c2ae829d09f2 0xe5c16d83430cf6 0x22d44ca83110732 0x12201bc15b129a))) (q (q (w 0x1da450a8389040a 0x3fc0c740498ebe 0x118c14e805700c2 0x390202bc55d095e) (w 0x8a402bc05706f6 0xb6c4a6883f006e 0x56c188839505fa 0x1814219877a806f)) (q (w 0x1c4c29980390c06 0x283403d83ff091a 0x1294264841508f6 0x15c03c849f0946) (w 0x22c44a480cd00f2 0xdc325883d1322 0x19ec17e8f030b26 0xe5c1ca82db0686)))) (q (q (q (w 0xc441cd901f0732 0x12ca01bd02102b6 0x1cec152876b1976 0x56c16d8a0b0816) (w 0xffc30187128073 0xe4024804b0eee 0x8a424f84c9102e 0xb6c4ca88b5134e)) (q (w 0xe641cb85930686 0xe6225815b0622 0x1c4c04587770c05 0xe241ff80cd0ed2) (w 0x18a422a89911162 0x45401b80390c96 0x19ec1cb8399022e 0x4084781815b0622))) (q (q (w 0x122400181db0686 0x47c0f982db0102 0xde370800319b2 0xe63af87690541) (w 0xde00180371f11 0x3de2024c52d0e99 0x164a01bc003006e 0xec238404b83fa)) (q (w 0xb6c1a180848077 0x76c34c803b04da 0xc80d8037073a 0x155201bc00319b2) (w 0xbb42448b250d1e 0x3de401b800308e2 0x15e0018f890006 0x186316827507b5))))) (q (q (q (q (w 0x407a038cbc100e1 0x12842cb80792006 0x113c03287cd0182 0x1dfc3a18c8f0536) (w 0x15d435f8bff0ff6 0x1314462859300e2 0x406c1ce84711e06 0x1bb401b800303b6)) (q (w 0xde0018f8900ae 0x16f42dd842b04c5 0xc01b867880af 0x1962b68592806f) (w 0x8b2042c2150b25 0xe1c6458c8f019e 0x1ce43b58777070a 0x22e0ad839d0e76))) (q (q (w 0x1992066c71d032d 0x112c70b40cf8fce 0x13146c280ce81ff 0x17642eb86f2819f) (w 0x7ce01b86b683b7 0x3de20fec2bd1a09 0x2a0a0f9c00303e6 0x43402442058ca6)) (q (w 0x1ddc2fd81350f3e 0xec13683370686 0x408466c815b0af6 0x47c0f9800304fe) (w 0x76c0b48c8e8077 0x1fcc3bb8385070e 0xd0c1a580c70ed6 0x2b6c39d8739069a)))) (q (q (q (w 0x27c0528a0b1646 0x4084067815b00f2 0xdc040803b04fe 0x8142c9839d0dda) (w 0x644001811f03e6 0xdc13380031f12 0x3c32001c0030cf2 0xb242f282bd1922)) (q (w 0xde3048c350476 0xdc2c8853d0f05 0x174451840379bce 0x1261aa8bb68077) (w 0x149a040c0550cdd 0x1a14082843b1116 0x31e2a385c4814b 0xda082c35d1035))) (q (q (w 0x18e460240378ba2 0x7ec1b783651bf2 0x18241f08e21050a 0x1860308df8823f) (w 0x7ec1ce833b0d2e 0xf84480828517ba 0x3c2c2a5813082d3 0x7ce005801514e6)) (q (w 0x216a102c6970e81 0x164a10ac9690282 0x13a41f6422980ba 0x3e2115c5270a52) (w 0x14f455840f983ce 0x8b615c85e3077a 0x302211cc6ad17d1 0x2afa11dc7b700f2)))))) (q (q (q (q (q (w 0x29cc07c425180ba 0x17207cc0090a02 0x1e41bb824d17de 0x14b438e879d0332) (w 0x346448e424d877a 0x1d9419382db1236 0x3e4086824d0fd2 0x8d421c84250dc2)) (q (w 0x32dc51482010bfe 0x14b42e881a31abe 0x99c01083bd07c2 0x8aa0d1c07701f3) (w 0x6f442d424d865a 0x20cc370897104ee 0x84476896f0226 0x98e07c8fba84c3))) (q (q (w 0x167441981bd1b19 0x98413182bb00b6 0x23b40d1819104ce 0x98607c896f0042) (w 0xb5c45380410111 0x315c293846509e6 0x43408a8117049a 0x106452893912c6)) (q (w 0xaec0de8d8d0b39 0x14cc297804104c6 0x25bc130852d204e 0x3e4133802111da) (w 0x12020c1a30322 0x10448441a38c9a 0x3632020c0f90346 0x72c26082fd038a)))) (q (q (q (w 0x84476896f12c2 0x3e40c882670082 0x18d437f85408347 0x17427382db0396) (w 0x19542c986e119e2 0x10401081a30c9a 0x3e440880f904ce 0x292c04c8e228083)) (q (w 0x1ba07cc3bd1672 0x2b045b641a38ba2 0x38a126c5b71c06 0x56c3218ab900a2) (w 0x2aec6d280050126 0x64401083bd083e 0x16cc0d185b70082 0x1d9c19083ea8127))) (q (q (w 0x16fc0c687b7077e 0x80425286e5012a 0x28a46af82351746 0xf8429685d1196e) (w 0x155a071c021077a 0x29cc28284f106fe 0x9861de8ab7172e 0x24c02082db01c5)) (q (w 0x38e01083bd07c2 0x62131c0ef0009 0x214c0de882b068e 0xaec130810d16de) (w 0x225c48d890b04c6 0x14b41f080e3121e 0x16dc0208021077a 0x8ec11940198126))))) (q (q (q (q (w 0x93425281bd0b7e 0x1adc130810d1746 0xef429682630576 0x16dc02080930032) (w 0x33c2049cfbb0033 0x6403b40e38042 0x8ee1df83608467 0xbf411a818d1066)) (q (w 0x193404a821f01ae 0x1e6c00286e502b6 0x6407182bb054e 0x204404982330082) (w 0x32c02140938032 0x14a2021c3491066 0x14b425282971aba 0x16ec2de8079021a))) (q (q (w 0x1cec3d78197032a 0x6f442d83a30612 0x56c326857b0086 0x1e6c408800509ce) (w 0x1adc03b82bb054e 0x24c79f859301c6 0x92a00cc0410032 0x72c7a440438042)) (q (w 0x25e416d815b043a 0x164c55f8915136a 0x64020804301de 0x30c2258cde8127) (w 0x71452580fd1012 0x25e426286b7083e 0x23e455d8abf122a 0x10400c80ef0126)))) (q (q (q (w 0x13145d140938042 0x13020cac97301af 0x434089826119e6 0x107c0ca815b0b3a) (w 0xaec02080190086 0x2432021c0930346 0x68c15d804301ae 0x10e04980190082)) (q (w 0x5043d080ff102d 0x64427e80450b02 0x1dac6d2827b0912 0x3c8c39d87f314f6) (w 0x151427e86350306 0xef402e823d038a 0x2fec04986b70912 0x10c01080410032))) (q (q (w 0x3a9c5b140438b66 0x3dc4227866f0be2 0x10c15d805d098a 0x10e00c80410126) (w 0x38a02ec01904a1 0x72c26040938086 0x56c00c879b05fa 0x10c02e8093054e)) (q (w 0x17602188110082 0x1fcc53d876b0429 0xe1c3aa88168127 0x193443283a3039a) (w 0x1ccc3b587f30126 0x77406189d50e76 0x56c35b84e7038a 0xa9c4088cf11e7e))))))) (q (q (q (q (q (q (w 0x17403b865904a2 0x8402080190086 0x1645ed80de8033 0x2400c8abb0ba2) (w 0x72c31a86fe8083 0x8f416d81c509fa 0x10437085b317f6 0x66a020c0770042)) (q (w 0x1cf43b183270402 0x159442081131e3e 0x2fec372864305b6 0x1046d280590b66) (w 0x641fe80190042 0x379c230404180ee 0x17600c80410087 0x2f413540c39f76))) (q (q (w 0x3484212843b0456 0xda42e88685021e 0xcac15d843d06d6 0x1c140c880210186) (w 0x17400c80411bce 0x6402087050dca 0x190c02887b48083 0x153c02c8445013e)) (q (w 0x56c1de83fd0a7a 0x99c55d8da50b66 0x14603b80410032 0x10d202cc0190086) (w 0x14402c8fbb0576 0x261a00cc0190082 0x647c44005800a 0x19f427d84e48083)))) (q (q (q (w 0x156413f40518d02 0x6645bc801b0676 0x44c00c88b11322 0xf040d083748037) (w 0x1c10684e903f2 0x20c25d84f104b2 0x1e41558295052e 0xaec0c886e10036)) (q (w 0x25240ab82db0042 0x56c81084710012 0x53480f81bd107a 0x104002864b0032) (w 0x16fc0aa85bc8037 0x129404489ad203e 0xaac03d81d3037a 0x26444588815107a))) (q (q (w 0x65c03c864b08e2 0x45c089871d0f3a 0x6c2ce8467022a 0x10415d80050322) (w 0x8413680190042 0x13c4199401b8032 0x15b40de86d10442 0x434089883d0d6e)) (q (w 0x644a482bb0042 0x19c402a82fa80b3 0x99c01384a50cde 0x192c23880590d6e) (w 0x1400c81910042 0x9b400d80410576 0xaaa00dc0190042 0x11c4013c4c90132))))) (q (q (q (q (w 0x6401082bb0036 0x6e00280ef0082 0x6e00d801919b1 0x6e00d80192035) (w 0x3dc4155828f15ad 0x6401082bb089e 0x25c200dc01b098a 0x3c1202cc95f0126)) (q (w 0x11c402080190036 0x5456d40198032 0x409c06586748037 0xaec223404192de) (w 0x226279812680bb 0x24e00c81511101 0x274202cc0591211 0x8b204cc52d077a))) (q (q (w 0x6454540c38eae 0x37e5a2859281af 0x1ba071cbdb0f69 0xcc407180090186) (w 0x2aec5048643014e 0x1dc06b80050ba2 0x1ebc1348d908187 0x54c11e83a30612)) (q (w 0x369450186b709fa 0x2a2c2d982670356 0x64504864300ee 0x30e12880050186) (w 0xbda071c0a70d9d 0x646fe40ff8576 0x45615d8a68821f 0x241ca8ed71c1d)))) (q (q (q (w 0xd1c041820114ee 0x38c31d8539022a 0x406c41e82bb014e 0x8432580ef04fe) (w 0x43c0d581b1000a 0x1adc0618705012a 0x8846c28618824f 0x50615d80a70692)) (q (w 0xc4606857116c1 0x4540a086411666 0x49c07782bb01c6 0x30c08781b10356) (w 0x1ada071c471000a 0x208c1a38a910152 0x36e443a80e3037a 0x2a606180950032))) (q (q (w 0x83c0c6823b03a1 0x2a4415d8f7f004e 0x6401080a901de 0x30c04a80e3000a) (w 0x8fc5b985be8153 0x35a43b287670f3a 0xcec31d8811204e 0x83c0c683bf14ee)) (q (w 0x3bc15d8f7f0402 0x2a40d886b70c9a 0x25407180050042 0x21fa054c0c30e0a) (w 0x1c7c3cf87f3008a 0x1edc3d687af04ce 0x12244248d9104ee 0x99a022c88d0c9e)))))) (q (q (q (q (q (w 0x17fc0bc887f00b6 0x6f44118349068e 0x223c4468269008a 0x200c43a80e30152) (w 0x3bc06182bb004e 0x10c00c8021000a 0x6454880c301c6 0x3bc02e80fe808b)) (q (w 0x38c0618045000a 0x1e6c06583e480b7 0x17627390270692 0x37e41b8862d18e5) (w 0x2044273885b00ba 0x193407782bb00b6 0x1140d881b50356 0x30c00280e30152))) (q (q (w 0x1afa022c0c30126 0x150c2ee85c90c26 0x82c2c9405b898a 0x24e10c859280bb) (w 0x164a050c0a10b25 0x9ec12b40a98526 0x32e12985928187 0x164a071c2170b25)) (q (w 0xa3c2c9409b8136 0x27e04f859281df 0x164a053c0a70b25 0x83c2c940ff8516) (w 0x4561448592821f 0x2b32093caa30b25 0x10242c9414184f6 0x54613d8ca8829b)))) (q (q (q (w 0x29920a9cd0d0b25 0x12742c9415584f6 0x60e6a5859282f3 0x1f120c8cd390b25) (w 0x9ec6b0419584f6 0x66e6a68592832f 0x164a0d0cdb10b25 0x30742c941ab9bb6)) (q (w 0x6d628885928363 0x164a0e2cec10b25 0x29d42c940b98172 0x74e7478592839b) (w 0x164a105cc5f0b25 0x346c2c9420d9a22 0x8565478592841f 0x164a10bc51d0b25))) (q (q (w 0x14e42c942199d42 0x87e13d8f0c843b 0x164a110cc710b25 0x3bbc2c9422b88de) (w 0x8ee13d84408467 0x170a0a1c1430b25 0x12ac2c9423f84f6 0x94613d8cc4849b)) (q (w 0x164a129c7710b25 0x10942c94257889e 0x17e02f859284c7 0x164a132cad70b25) (w 0x9ec45b426b9512 0x9f62cc859284eb 0x164a140c3690b25 0xd842c942838b46))))) (q (q (q (q (w 0xa265108592850f 0x164a145ced30b25 0x259c2c9428d8c56 0xa462d48592851f) (w 0x164a149cee90b25 0x18542c942958b72 0xa7e2658592852f 0x8c2121c2430b25)) (q (w 0xf9c2c9423184f6 0xa966f185928543 0x164a154c4e30b25 0x3e4c2c9421b8436) (w 0x97612e8592855f 0x164a156c2ad0b25 0xaac2c94035806a 0x2b613d80ac8557))) (q (q (w 0x164a158c6a50b25 0x9c42c941338266 0x7ee0fd859284e3 0x164a159c4290b25) (w 0x2fc2c9408d811a 0xade15b8592817f 0x164a0f7c1ef0b25 0xecc2c9427984f2)) (q (w 0xaf620885928577 0x164a0c5c18b0b25 0x42c2c942c18e92 0x64e0c985928217) (w 0x164a164cd3d0b25 0xbdc2c942cb9efe 0x1ae0358592859b 0x164a091c27b0245)))) (q (q (q (w 0x23c2c94187830e 0xb3e22e8592811f 0x164a16ac39f0b25 0x20c2c942998532) (w 0x2ce05985928107 0x62201dc03b0b25 0x9c2c9418984f6 0x4160828592804f)) (q (w 0x164a07ec27b01f9 0x2742c940f981f2 0x9ee2428592813b 0x164a08fc11f0b25) (w 0x7f42c9416982d2 0xe601c859283fb 0x23e216bc6130539 0x9b216ec021008a))) (q (q (w 0x8402283e1077a 0xb7c67782dc85bf 0x1da022c021008a 0xb7e7c482dd8346) (w 0x35e02281b901ad 0x2d8c592847707c5 0x95c3058e4f0902 0x13144ba866f0ce2)) (q (w 0x37f44438a910c9e 0x35c02280190042 0x253200cc0450372 0x11400c80d381a6) (w 0x4340a581cc8033 0x9c201ccef90072 0x20ec5498ac10a5a 0xb040a5815d02da)))))))) (q (q (q (q (q (q (q (w 0x29c2138179039a 0x17642e9867c808b 0x1da459a81cc81af 0x322c5f68777021a) (w 0x1fc409f4257873a 0x1dbc3b4879d0eee 0x8e416b86da827f 0x1694013423988a6)) (q (w 0x1c346068d56804f 0x73c127836e85af 0x16f44f8804c839f 0x5b40e6424f948e) (w 0xfcc1fb80f882db 0xb862bd8caa81f3 0xa141b683650bc9 0x149a172cde708a6))) (q (q (w 0xbae2a5811d109a 0x222176c4f315b5 0x12dc43240898a96 0x646d642f5907e) (w 0x2a2c793848285ef 0x1a541168079014e 0xb7c2e8807711aa 0x3e2417b85b305b6)) (q (w 0x11cc07c42df883a 0x242a07cc0a7083e 0xb7c35b42fb8a76 0xbfe2a583bc85fb) (w 0x2be3888159015d 0x9a413381351b49 0x48405789bd1312 0x16cc16f831b05ee)))) (q (q (q (w 0x2be7c4801905fa 0x1da090c18b10ed 0xbf411e40af815e 0x44c2fd8da482b3) (w 0x20fc13388870682 0x190c03b82ff01f2 0xbdc05785b305be 0x2ba11ec1591f12)) (q (w 0xbf603b8f8905fe 0xbf442082670b55 0x8f40ac82f705be 0x56407c888882b3) (w 0x3e240578077047a 0x29c1bb40af883a 0x3e24545807701f3 0x56605780190006))) (q (q (w 0x2bc03b83fd1f11 0x732057c41d02b2 0x920acc0a70592 0x280403f423d814e) (w 0xc6c33c89d7047a 0xc43b89331206 0x193c35b85d10032 0xaca03fc019125a)) (q (w 0x406c408823d811a 0x1fc00c800310ea 0x7fc6fe42c98ba2 0xc18d888d1522) (w 0xb242e8807f0032 0x348c02a866a83ff 0xc6c52782cb043a 0xe210ec0af012a))))) (q (q (q (q (w 0x29c1a182db0ebe 0xf7c14d821c8073 0x11c41a180390eee 0x7fc164807f04fe) (w 0x4ee2e8813a843b 0x19342a68fc70621 0x1b840d382df835e 0x19ba17bc3430032)) (q (w 0x166c03a863708fe 0x6a425781f102ba 0x19342a642fd8326 0xf6c1ca82fd05ea) (w 0x35a40da875f0eee 0x641658201021e 0x2bc61d8263012a 0x43e2e8808d14e6))) (q (q (w 0x17dc1e383590e11 0x8042ba80ed0576 0x276c3ce8a150ffe 0x1ddc3bd877d0ebe) (w 0xa6c2d282b70b5a 0x5f417b86e1021e 0x25418d83430276 0xb6c2e8807f015e)) (q (w 0x3b610e81ff0592 0x3b4087c23d0f35 0x7fc2e8807f043a 0xe41d5901e81db) (w 0x9fc2388343035a 0xe462382aa843b 0xd0c18d84c5014e 0xd0c00c82de8073)))) (q (q (q (w 0x2bc01c81ad0dc2 0x1fc16480ed03fe 0x174403f821d021e 0x1adc0ff80ed0592) (w 0x26d409d86b68073 0x3c0c3278f3f122a 0x388201cc03900fe 0x8c410f86370876)) (q (w 0x3b62a5883e80ff 0x4082089cef90226 0xf7c05a8a0b0dc2 0x1c743ce87770b7e) (w 0x19e408987650ebe 0x9c40b901b0032 0x10142968f0308e2 0x9cc32586b70ca2))) (q (q (w 0x2d618d80af0072 0x3be4100810d02b1 0xa6c15541139ad2 0x1ddc2df83df094a) (w 0x44c3b2875f0f3a 0x25405a8633014e 0x406c78180190cf2 0x1944202852d08e2)) (q (w 0x2bc01c82730d6e 0xd0407640b58636 0x19443258405016a 0x6433c827319b2) (w 0x10ea05ac039015e 0x10dc2ef8e070c6e 0xa342f286b317ba 0xc6c2e8807f0bea)))))) (q (q (q (q (q (w 0x182432c8c99012a 0x2d435b80af0072 0x9cc2a1803e80ff 0xfe03f8039015e) (w 0x2c1c20982e50785 0x1fc01f8c990c12 0x25432c831b0032 0xa2201cc039015e)) (q (w 0xd0c12b403f9c86 0x3de4001827f1bfa 0x3c0c00c86790072 0x3c5a03fc4712036) (w 0x24176845119c6 0x31c03282010296 0x407c810824103e6 0xe145178d691632))) (q (q (w 0x37f43af8769048e 0x2fb412b8777021a 0x3c0c057831b1916 0xe47bc839d08e2) (w 0x406c16d80190cf2 0x14b4062406580fe 0x40841938069021a 0x56c39c875f00ce)) (q (w 0x323c261877702ae 0x265416d839d08e2 0x1ec0664095916a 0x13405d876f02ae) (w 0x19f463e8068809b 0x17a439c87d300ce 0x130c04a877702ae 0x269c40b804d191e)))) (q (q (q (w 0xe747818995116a 0x1bca026c33b05b6 0x1da43f88067840a 0xb6c30e86270706) (w 0x1f540ce805080d3 0x76439d8001003e 0x1c4c3a8879900fa 0x91415184868003)) (q (w 0xc7c000401f873a 0x1ec5ba400185b6 0x14608b83ff087e 0x1441938a5f00f9) (w 0x1a400f87130002 0x22c44c8883d102a 0xe74781804d0c96 0xd0419e833b05b6))) (q (q (w 0x32d48104001867e 0x333472782b50b0a 0x129406f820f0896 0x69c80f858b049e) (w 0x29c1a08995107e 0x9c03280011bfa 0x406c03f80af0636 0xe47bc80190cf2)) (q (w 0x56200fc4711e06 0x3ac0c2404d823a 0x14b43b781490e6a 0x6441388b190046) (w 0x29c18d81cd0296 0x407c2c5811d009a 0x7c325883d034e 0xcec1a080011bfa))))) (q (q (q (q (w 0xe7403f802700ca 0x19e4781901b08e2 0xc6c00c8f7919b2 0xfa000c039015e) (w 0x15d41da401f8536 0x1ddc3f88543177e 0x20a011c3850ed2 0x37c15482d700c6)) (q (w 0x8c6fe81ad014e 0xc6c03f805b2042 0x19e406980391ef2 0x406c16d8f030032) (w 0x2bc0008471098a 0xfe0788c7e8003 0x1360f480810511 0x12ec337862d00cd))) (q (q (w 0x413340518472 0x37140bc8ada80cb 0x110c29684a51076 0x403290211bf6) (w 0x29c0678cd90686 0xcdc3be879d015e 0x11c478180031bfa 0x19e401c8f790636)) (q (w 0x19e13f901b0032 0xe1c120801f04bd 0x40847f7813f02b6 0x3de41ce865900ca) (w 0x6433c901b0072 0x2bc781831b00ce 0x322c18e89d4803f 0x4fc3bc873b070a)))) (q (q (q (w 0x40844f4857b0612 0xe7400f864b00ca 0x19e480d80391ef2 0x31fa00fc0670032) (w 0x1962e480f106fa 0x20fc01485531df6 0x194735406983d2 0x192c41e80290aa6)) (q (w 0x8c12482d300d2 0x16c0f4902102b6 0x7c66c80d3098a 0x3de41ce84711e06) (w 0x6433c901b0072 0x7e0008067015e 0x20c2c784f11b89 0x52c16981cd005e))) (q (q (w 0x3de41ce83870706 0x6433c901b0072 0xaa405b82410336 0x99c23880a70636) (w 0x403380af1e06 0xa6c02888828047 0x322c647833b0682 0x8c3b487770fe2)) (q (w 0x2bc00f8dfd0336 0xe742388f030002 0x19e480d80391ef2 0x484000c0670032) (w 0x7e01c80190006 0x78c66e813d0149 0x3264083850d0a86 0x62a011c6090cb2))))))) (q (q (q (q (q (q (w 0xe449688770c9e 0xa600c80030002 0x204443a864f0479 0x640018001122a) (w 0x223a017c0290ba2 0x1462e884e7047a 0x8040cf83cd0bed 0x276c6b48b190706)) (q (w 0x1ddc3bd875f0ed2 0x6400180011916 0x16e1ce82db0ba2 0x16c1838343021d) (w 0x6400180010636 0x401c80510ba2 0xbc01480190006 0x26d457380c880a3))) (q (q (w 0x1443278f3f136e 0xe400c8029005e 0x99c17d40298002 0xc6c0bc82cd0536) (w 0x69c01c891d0002 0x9a45d688531022 0x2474194890d10ea 0x401c831b1022)) (q (w 0x7c01480190006 0x211c1688f16805f 0x94031810d0536 0xacc0bc82cd1672) (w 0x223c053898f008a 0xc000803909ce 0xbc00f80290032 0x4d4133887e808b)))) (q (q (q (w 0xc1c4408a9104d2 0x6400180010636 0x7c01780450052 0x199c580838080b7) (w 0x14b414d8a01094a 0xb34012810d041e 0xacc20f83bd02f2 0x115a012c31b014e)) (q (w 0x157c027861f0916 0xb1426f87910ac2 0x14bc299846d1862 0x37ec22186f70a5a) (w 0x76c13382a70af6 0x2cc4813404f873a 0x7d2031c79b0a6e 0x1e740278063026a))) (q (q (w 0x1de43be879f0fe6 0x1e6c1a183370eee 0x11402d802502fa 0x2bc00c801f005e) (w 0x11a00fc0010052 0x26dc5738269026a 0x3cfc55e892d122a 0x6401c801f0c9e)) (q (w 0x21d200fc0010052 0xc000881101f2 0x4da012c01f0032 0x2a44014c267083e) (w 0xc6c183888d10ee 0x6400180af0002 0x602017c051003e 0x21542258b8b0c42))))) (q (q (q (q (w 0x249405381ad0cca 0x6449689d7126a 0x139a022c039015e 0x7c000803901f2) (w 0x7c07c8000809f 0x2194211881680b7 0x6b402c81dd0c9a 0xe7401c8659036e)) (q (w 0x2bc13382a7008a 0x1de43b487f30e66 0x16c3cd83370eee 0xbc1338045009e) (w 0x9600f8051004a 0x34c0d7857f00e1 0x24b405780010ade 0xe44db89150032))) (q (q (w 0x2b9c26281ad0052 0x3cfc4968887136a 0x6400180250c9e 0x7e0578001003e) (w 0x9600080af0086 0xa62a581bb059d 0xb3c3dc814d0b41 0x152c044802906ca)) (q (w 0x361c0498cf71466 0x196464c85d10d3a 0x2bc000801f0c12 0x275c548803909ce) (w 0x162c13388110032 0x20441708cab054e 0x9427389d702fa 0x401c80af0032)))) (q (q (q (w 0x34cc6664029803e 0x15cc129813302ca 0x389420d808d05d6 0x361c2fa82bd0126) (w 0xa9c2ba82670ba2 0x5f440882e11956 0xa401284e713ae 0x196464c80390032)) (q (w 0x2bc000801f0c12 0xb842e880468053 0x9444968915136e 0x64014864f157a) (w 0x2bc00f80390636 0x7ec01140298002 0x7ea011c5d10a86 0x8c2d88da90a86))) (q (q (w 0x182401480251e7e 0x2bc01c8001003e 0x2202000c0190636 0x4439888d0096) (w 0x92a00fc0190006 0x5b40c140258002 0x66c053800903a6 0xa42017c6e50053)) (q (w 0x947c4403983de 0x11e0718682808b 0x8b2025cf89008a 0x272027c3f3080e) (w 0x114025805184ce 0x2d9c59140459f12 0x292444e81e503c2 0x5c445480b91132)))))) (q (q (q (q (q (w 0x1adc0428019079e 0x27c03c82670d86 0x166000826c8097 0x329414e4025804a) (w 0xa7202dc0c70876 0x196063843b154e 0x19e00c80031bf9 0x9f422d804914d9)) (q (w 0x11cc01f849f0a3e 0x114103853d0976 0x81c0224069810a 0x1b4c104407180ce) (w 0x9bc25d86690122 0x1a404f80710c6e 0x7dc0128105010a 0x122403380450032))) (q (q (w 0x21456d4071858e 0x9403886e50012 0xfc024801280f7 0x1ec032840d0976) (w 0x1140338071020a 0x24042801b004a 0x2601280710dca 0xf40eb832d0201)) (q (w 0x4b4509828f02be 0x6e0cd829d014e 0xd4c0ae820d03ad 0x6c10582c104b2) (w 0x36040ac805d031a 0x11400c812d1426 0x15740428029014e 0x1140d0812d1b02)))) (q (q (q (w 0x2c9200dc0850052 0x30428f86690e02 0xc04231824d100a 0x6c2628665041e) (w 0x9402280850052 0x6e004819b014e 0x9400d8085005d 0x1a4202401b8012)) (q (w 0xcc08280290dca 0x24053819b0036 0x2601280450912 0x7c06781710171) (w 0x2435b80190006 0xe200dc025008a 0x114126800f01e2 0xae40b88182803f))) (q (q (w 0x1fcc31284cc8053 0xe740ad857b14f6 0x2924454873b0116 0x1e2444c88ab113a) (w 0x6400b80b904f2 0xb200bc6b70002 0x7a4009402d89de 0xbbc01684f1007e)) (q (w 0x5a016c0d5002a 0x7c014802d0096 0x6c019826701aa 0x5e01280450012) (w 0x1fe40c9828f03ad 0x7c053812d1426 0x6404280cf0052 0x6e05380450d6e))))) (q (q (q (q (w 0xb416080d5003d 0x2400b801b0066 0x11c004c025008a 0x940048051004a) (w 0x2200bcf030013 0x6e00c80031c12 0x7e00480191fe9 0xd3c43281a7107d)) (q (w 0x24544db812504ee 0x9a4370801f0c9e 0x364c00d80170012 0x68c00b40298012) (w 0x199c19d8c02805b 0x158c13086630b4e 0x107c0968cb70a56 0xb4134801b0ba2))) (q (q (w 0xa400b8025003e 0x2455e80091b26 0x131c0518a6c8053 0xbe09681710a92) (w 0x6c00b80250052 0xe600083d68053 0x5c244868f044d 0x1160148025005a)) (q (w 0x107c15f834f026d 0x1b940d982f1008f 0xb4262801f008a 0xbc00b80290036) (w 0x364c00d8017004a 0x1074004401b8012 0x6c02180168013 0x14c42e240098012)))) (q (q (q (w 0x131424485430bba 0x6e0968b96802f 0x6c2e88dcf0b4d 0x116c24f401b805e) (w 0x960048076803f 0x4b424a81390265 0x4b43cb80e30c02 0x792014c00904f6)) (q (w 0x1b406880a10136 0x72016c187025a 0xc43cb401d8252 0x4b413a85030c02) (w 0x24548402f8012 0x11c2001c0190006 0x2440840458012 0x6401588e68097))) (q (q (w 0xec08f40518002 0x9430480010032 0x19c01d816880cf 0x1824000804b00a2) (w 0x2479f803b804a 0x1792025c003008a 0x7ec6de83e105aa 0x10d4012800101e2)) (q (w 0x240258f3f004a 0x1792001c0450006 0x104c1f486870c72 0x12e3048c91160e) (w 0x146004800119e1 0x149c059814706f1 0x17f4096821903da 0x14407185d11742))))))))) (q (q (q (q (q (q (q (w 0x9402280030032 0x19c0048f3e80cf 0x19c01d804480cf 0x54201cc03900d3) (w 0x41f086090ba2 0x3efc448406d804a 0x179461a8fa31be2 0x84c0d289e500a6)) (q (w 0x1e5c0af860918f6 0x6a40968dcb02aa 0x69c0048123004a 0xc01c8067035a) (w 0x584017405380d2 0x1d1c0948195034a 0x1a401c812300a6 0x162017c0030012))) (q (q (w 0x19c1af80398076 0x350c072825280a7 0x2400c812d0052 0x19c0178039003a) (w 0xfa00ec0530006 0x124553801305b2 0x41401280290a86 0x7403380030072)) (q (w 0x3eb400ec0670076 0x18448040298012 0x1b41b78e21046e 0xa145ee833b0d2e) (w 0x23941f088510736 0x1824000801911ce 0x640eb4039804a 0x2ddc2a1884c8033)))) (q (q (q (w 0xb0c2f2403b8096 0x279401b80a507e2 0xe40128609025a 0x19c017801d0052) (w 0xec00c40378006 0xe4096835f006e 0xbc01280670006 0x1140168029003a)) (q (w 0x2479f800300a2 0x72432889488007 0x447583f507f6 0x195400180091272) (w 0x600180091272 0x1ba400040038b2a 0x6617480008013 0x200ec3af0001))) (q (q (w 0x5dc0004025876e 0xb60ba80008053 0x2017c1730001 0x59c000403782de) (w 0xee1c880008073 0x2022c16b0001 0x1b8c000404b82c6 0x14e1c9800080a3)) (q (w 0x202cc38d0001 0x32c000406181e6 0x1a61d8800080cf 0x2036c38f0001) (w 0xeec00040718716 0x1f6093800080f7 0x203fc1ab0001 0x376400040839aca))))) (q (q (q (q (w 0x22664a8000810b 0x2045cde50001 0x146c000408d838a 0x26e76a8000812b) (w 0x204ec2170001 0x88400040a187de 0x2be11d8000814f 0x2059cee50001)) (q (w 0x349c00040b5847e 0x2ee30b80008173 0x2062c2830001 0xa5400040c78422) (w 0x32e15080008193 0x2066c5cf0001 0x97400040d58436 0x3ae156800081bf))) (q (q (w 0x201ac0350001 0xac400040ad815a 0x2fe05f800081db 0x2079c10b0001) (w 0x218409740019db6 0xd7402e80c681f3 0x3b4024852480bb 0x218437a82ae8203)) (q (w 0x16d44658b3e820b 0x1c37c8f970062 0x41e34c80028063 0x26641f864b0131) (w 0x13c2085c42115b5 0x149c4ef80ed09da 0x1a6479980550cba 0x36a2087c27f1ef2)))) (q (q (q (w 0x277a089c0bf04ca 0x1bc42de862d094a 0x1de43be87f30f3a 0x43c089829b07be) (w 0x278c29685370132 0x1a642bd86790686 0x9fc8108f79019a 0x240288f8901aa)) (q (w 0x3c6204cc00304da 0x25d47218281013a 0x3360258052813b 0x125c3db8c1900d5) (w 0x88c2528f970b7a 0x3547218105009a 0x15ec05f809d0cf2 0x42a035d0211ef2))) (q (q (w 0x53c80f80250b36 0x11e45cc84750296 0x33e424f844b08c6 0x42e810852501fe) (w 0x289c4fc807902a5 0x14b413686c309b6 0x1bdc0ed869f08da 0x12942bd80030406)) (q (w 0x238c066410f8856 0x407c066c9f915b6 0x43c08bc3950752 0x1e742de84a50216) (w 0x1df439c879f0fe6 0x36f41ef87770ef2 0x9c06a806b0536 0x15ec05f809d0cf2)))))) (q (q (q (q (q (w 0x47629690211ef2 0xc6480680c5203d 0x3e5c35a80fb00f2 0x88c00c84a509e2) (w 0x4140da804d15b6 0x408406a80bf1c86 0x199c35a86dc818b 0x36f4292810b09e2)) (q (w 0x1b6c33380cc81f7 0xe541d4901f01f6 0x1eb43bf879f07ba 0x2fc01380d50f6e) (w 0x166c56d40cd8536 0xea480f842100fe 0x1dfc23a83dd072a 0x127c3d3846308f2))) (q (q (w 0x3fc08a810b19f2 0x1fe14d80d50a4a 0x1de439c87f3021d 0x1fc08b83dd0eee) (w 0x36f406685bd094a 0x47419d80c50536 0x19e401380d50a5a 0x3de42bd80bf013a)) (q (w 0x1b4c035407fa042 0x2fc6d480c50676 0x3342a581d480d7 0x1ac14d83df0676) (w 0x1fc6fd87b70efe 0x37f48108f790cf2 0x2fc0138099013a 0x336400480511f12)))) (q (q (q (w 0x3e425f406b88e2 0x12c0f8407f80d6 0x1fc23840998072 0x7f402a88a280ff) (w 0xfa062c5a50b3e 0x3bec01fc40d0976 0x14402e804900ca 0x16c25d801e819b)) (q (w 0x3c5c0e0818d06aa 0x7e04f805100ba 0x33402dcadb01da 0xd54063409f8066) (w 0x17403080ef0a4a 0x1fc04f8f88819b 0xcc02d409f80d6 0x19401f8e6a80b7))) (q (q (w 0x174325805b0092 0x1fc04f8f8900a2 0x3cc001847100d6 0x17ac285849e807f) (w 0x12627684cf02fe 0x131406780ff0101 0x16e028803f1f12 0x20c4179830507d5)) (q (w 0x16e02d847080cb 0x1ae02889750225 0x37f433c8635153d 0x2c941f085451402) (w 0x33c06086bf00f2 0xa6c6de8471098a 0x3e2403580510226 0x16e004803f00b6))))) (q (q (q (q (w 0x272035c8611595 0x3e2405f807f8e0a 0x1241e8408180b6 0x1494076806d01ea) (w 0xc340a4404981fe 0x238c00980db00a6 0x1b6293850709ee 0x124036811b15b5)) (q (w 0x2dda024c0d5007e 0x134024856b02f6 0x1ac0e780e1007a 0x2042a18757177e) (w 0x9c06a80bf0012 0x16c01f84c503d2 0x19c018403d9f12 0x2dac333826504d6))) (q (q (w 0xc5c26b85090daa 0x150c2e281110d82 0x247c48051007a 0x3cc001805b007e) (w 0x14407780ce8063 0x19c000803f00be 0x416201ec03101f2 0x2bcc0678b250122)) (q (w 0x19c4078809500a2 0x232401e81430182 0xfc26280310012 0x3e40308100807b) (w 0x29f2024c03100ba 0x1d5c00f80e10002 0x131407c80210a86 0xfc00b8049018a)))) (q (q (q (w 0x3e2401e80310006 0x1bc000c0f308e2 0x3b200bc0030ba2 0x5c03b401f84c6) (w 0x74034818c802f 0x1ec012818c8063 0xfe4988b96807b 0x118c03a83d90205)) (q (w 0x9c81684bb09e2 0x2403380610002 0x1934020402780aa 0x135c114800519e2) (w 0x3efc23f818e8083 0x16d2024c1d109b2 0x3e5c2f880490b8e 0x3b4013804105c6))) (q (q (w 0x2402a866f054a 0xfac143860b061e 0x25d429280cb1b52 0x5c00080511c76) (w 0x9e2e8806700c2 0x107c6af80ef016d 0x10600085d10012 0x2ffa024cdbd0bd9)) (q (w 0x1fcc15384e703ba 0x1364eb83c90ef2 0x5f415384e109cd 0x275c1e487790fe6) (w 0xc641e5807480b7 0x6fc2c683730b36 0x33c2034c0f70386 0x1ae3cd805b80b6))))))) (q (q (q (q (q (q (w 0xf7c36381df045d 0x1dfc3e989db09be 0x1edc3d687b107a2 0x279c29985bd00c6) (w 0x12940be82a70af6 0x178c34c83a713be 0x12429282f90cb2 0x98c076806100a2)) (q (w 0xd0c27385d10002 0xb9c03489d700d6 0x3dc033805900aa 0x3b403080490a4a) (w 0x1744028800904c6 0x9c0208001002e 0x1560208cf10f36 0x275c02cc3d30099))) (q (q (w 0x144004805500c7 0x33c43cd80270082 0x6400f40278082 0x9c02880490a4a) (w 0x174403080170002 0x4345008ae8803f 0x131425d8261065a 0x2e8c29683e10062)) (q (w 0x107c1de8d5f1452 0x42e8828b006a 0x3c0558f16804f 0x1ec01e80250386) (w 0x3c0268cf0801f 0x4131839500b6 0x32c013879b0ba2 0x14c00480010516)))) (q (q (q (w 0x3e00f801700a2 0x112427882250539 0x51c2d782e30a32 0x5140e581bd038e) (w 0x36405886bb06ea 0x228c1f5800901ce 0x25d403280cb0456 0x400b828b00a2)) (q (w 0x34dc1304027803e 0x28a45d1807d098a 0x1ca018c00104c6 0x70429380ab0d16) (w 0xa7c042800d01b2 0xa2c17989310162 0x4345bc400d8002 0x228c04780790106))) (q (q (w 0x14bc30e8056806b 0x278c06b867d0de2 0x1a643e987f30f3a 0x1ddc3bc877d0af6) (w 0xf7c0be82a709ce 0x19641a180350536 0x275a01ec9d719e2 0xd4191829b097a)) (q (w 0x6fc12a8a010c6a 0xd401e879a806b 0x7e400c81f11522 0x1c41698051001a) (w 0x9c004803104c6 0x17440078001003e 0x1643cd400d802e 0x3400fc9d719e2))))) (q (q (q (q (w 0x242e880510062 0xc00b800f004e 0x14aa007c03b001b 0x200bc0dd01ca) (w 0x2ac0c1402785ba 0x454281b08063 0x9c514800d001e 0xc201ac5d10002)) (q (w 0x29c2d2803184c6 0x9c006802d0052 0xd42e88001001e 0x18c05e8c488053) (w 0x228c05480170be2 0x33c400081b10096 0x228c0d880eb05c6 0xd4013800f001a))) (q (q (w 0xc2007c0510052 0x169400f804b0072 0xa4028800f12ea 0x401385d1006a) (w 0x134a006c003001a 0x38c119861b1d02 0x3e000800d0142 0x17445d0809500bd)) (q (w 0x3c071806100ce 0x277a00bc001001a 0x17dc57086670cc6 0x43419d80a1153e) (w 0x3ac14d80d10526 0x85405480c900f2 0x144071802b002e 0xc000800d001e)))) (q (q (q (w 0x3e0208076801b 0x5e2b186950261 0x7e00480010142 0x1ec0298085007d) (w 0x3420f81090026 0x9e00f800f0002 0x369427e85890f6d 0x362c2f040298b76)) (q (w 0x2345458029131e 0x373c560852d00f2 0xff41de804f05fe 0x1744000800d00a2) (w 0x9c2e882430026 0x7c004800f0002 0x2a2c01485e08027 0x13c17f8ac100f2))) (q (q (w 0x4006805107fa 0xc3418a86d90a5a 0x14c1ca8025003a 0x3400f80130032) (w 0x4e03b8009001e 0x17440048a85002d 0x4e03b80130002 0x24c78b80a11aed)) (q (w 0xc000800f0026 0x21406e81b0801f 0x17947d180f1014a 0xc2e882bd0176) (w 0x3a2a009c00100a2 0x170200bc30b060a 0x5f45288a9104b6 0x8c4eb80871582)))))) (q (q (q (q (q (w 0x14c0a580990086 0xa6c0fd852d002e 0x7e46348da900fe 0x22c15e80930026) (w 0xc30485d10012 0x40068051001e 0xce414b8076801f 0x2a2c54f810d01be)) (q (w 0xa6c03c833b0056 0xd5414c80cd0152 0x4071800d018e 0x3c42f24013801e) (w 0xa6406680a90026 0x38c02e80c706aa 0x3cc000800d001e 0x2006cf030003))) (q (q (w 0x8d426a400f9e7e 0x1744009cd5f196e 0x36006800f0002 0x10c00bc41d0001) (w 0x660008f03001e 0x43455e8cf3008d 0x1d0c3ce81991bf6 0x14b436287eb0fd2)) (q (w 0x1a644bc85ff01fa 0x46465b841f077a 0x3c0c4da892d136e 0x3401080510ba2) (w 0x43278019001e 0x5e0008e09002e 0x2ba00cc12b0cb9 0x4b45d28dcb0036)))) (q (q (q (w 0x2e200dc0330002 0x374c281401d8c92 0x1e00480070256 0x42e881971e05) (w 0x30c04d401f801e 0x51c5ab837903ae 0x22405980af0426 0x2e9404b80e9015a)) (q (w 0x400d812d1426 0x3c00b801f0636 0x7e00780171ab6 0x79c0f08d5f0f1d) (w 0x8600b8045006e 0x8400b802f0031 0x3c0008653003e 0x1e0038016803f))) (q (q (w 0x7c000864f0009 0x2d5c0a08ba2800b 0x2d405984b900de 0x6c5d28a6d0ace) (w 0x6dc2e88001025a 0x340048017000a 0x5c0d98007001e 0x6e400b4007800a)) (q (w 0x3c02003c007000a 0x314a004c045006e 0x3c00080090a86 0x2600b8007000a) (w 0x401780190039 0x360078017000e 0x13140518d89019d 0x14000800d1e02))))) (q (q (q (w 0x5c0038045006e 0xc0048051001e 0x2001c00b0003 0xfe400040058802) (w 0x261fa8000800f 0x2005c0110001 0xfdc000400d802a 0x462018000801f)) (q (w 0x200ac1eb0001 0x3456880150312 0x252200bc00b0006 0x5c6e580130ca6) (w 0x2840018001002a 0x3cc009c00b001a 0x242518014802f 0x2424d4019801e))) (q (q (w 0x62004c00f002a 0x4c2cf400f80f2 0x22009c019002a 0x41c3624019894a) (w 0x4344ac895d1cea 0x379c028852d0bfe 0x2b6c1de8cb7172e 0x5c00c801509ba)) (q (w 0x1c0048001001e 0x34001800b0142 0xe00280110026 0x180d30001) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h55 h80 h95 h107 h111 h117 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577892 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3896,(R u1 Z9 1),(R u1 Z9 1)⟩,Z917,(R u98 Z1730 98),Z2655⟩,⟨⟨Z309,Z3972,Z309,Z309⟩,(R u55 Z1136 55),(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z501,Z4049,Z501,Z501⟩,(R u18 Z1303 18),(R u34 Z2135 34),(R u125 Z3211 125)⟩,⟨⟨Z669,Z4132,Z669,Z669⟩,Z1464,Z2339,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3918,(R u65 Z115 65),(R u65 Z115 65)⟩,Z966,(R u107 Z1790 107),(R u55 Z2704 55)⟩,⟨⟨Z343,Z3991,Z343,Z343⟩,Z1192,(R (R Z2009 u111 111) u119 119),Z2977⟩,⟨⟨(R u107 Z548 107),Z4066,(R u107 Z548 107),(R u107 Z548 107)⟩,(R (R Z1363 u31 31) u59 59),(R u107 Z2211 107),Z3352⟩,⟨⟨(R u80 Z755 80),Z4149,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1508,Z2369,Z3735⟩⟩,⟨⟨⟨Z194,Z3936,Z194,Z194⟩,Z1023,(R u98 Z1838 98),(R Z2804 u117 117)⟩,⟨⟨Z398,Z4013,Z398,Z398⟩,Z1223,Z2043,Z3017⟩,⟨⟨(R u80 Z604 80),Z4086,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1400,(R u107 Z2254 107),Z3465⟩,⟨⟨(R u80 Z817 80),Z4166,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1540,Z2472,Z3799⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3953,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1089 18),(R Z1901 u117 117),Z2897⟩,⟨⟨(R u65 Z447 65),Z4032,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1260,Z2070,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z648,Z4105,Z648,Z648⟩,Z1432,(R (R Z2299 u47 47) u61 61),Z3574⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1632 u16 16) u64 64),(R u98 (R u82 Z2587 82) 98),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u98 Z1736 98),Z2678⟩,⟨⟨Z320,Z3977,Z320,Z320⟩,Z1156,Z1958,Z2946⟩,⟨⟨(R Z510 u66 66),Z4053,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1322 82),(R u98 Z2151 98),(R Z3229 u128 128)⟩,⟨⟨(R u80 Z700 80),Z4137,(R u80 Z700 80),(R u80 Z700 80)⟩,(R (R Z1473 u31 31) u61 61),Z2344,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z972 18),Z1799,(R u55 Z2716 55)⟩,⟨⟨Z347,Z3998,Z347,Z347⟩,Z1202,Z2016,Z2991⟩,⟨⟨Z555,Z4072,Z555,Z555⟩,Z1369,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3417⟩,⟨⟨(R u80 Z805 80),Z4154,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1516,Z2375,Z3745⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3940,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1038,Z1850,(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u1 Z408 1),Z4018,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,Z2047,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z615,Z4092,Z615,Z615⟩,Z1406,(R u107 Z2258 107),Z3491⟩,⟨(R u80 Z821 80),Z1546,(R (R Z2482 u111 111) u128 128),Z3816⟩⟩,⟨⟨⟨Z262,Z3958,Z262,Z262⟩,(R u82 Z1107 82),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,Z1267,(R u107 Z2091 107),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z653,(R Z4109 u117 117),Z653,Z653⟩,Z1438,(R u125 Z2308 125),Z3589⟩,⟨(R u18 Z894 18),(R u80 Z1649 80),(R u55 Z2607 55),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3908,(R u65 Z30 65),(R u65 Z30 65)⟩,Z951,(R u98 Z1742 98),Z2682⟩,⟨⟨Z332,Z3981,Z332,Z332⟩,(R Z1176 u95 95),(R Z1980 u47 47),(R u125 Z2957 125)⟩,⟨⟨Z517,Z4058,Z517,Z517⟩,(R u82 Z1329 82),(R u98 Z2158 98),Z3321⟩,⟨⟨Z724,Z4141,Z724,Z724⟩,(R u125 Z1493 125),Z2356,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3927,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),(R u34 Z1815 34),Z2767⟩,⟨⟨Z351,Z4005,Z351,Z351⟩,Z1212,Z2026,Z3003⟩,⟨⟨Z559,Z4076,Z559,Z559⟩,(R (R Z1389 u95 95) u123 123),Z2236,Z3439⟩,⟨⟨(R u80 Z809 80),(R Z4158 u117 117),(R u80 Z809 80),(R u80 Z809 80)⟩,Z1528,Z2379,Z3760⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3944,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1052,Z1866,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u1 Z421 1),Z4022,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1234,Z2054,Z3113⟩,⟨⟨Z625,Z4096,Z625,Z625⟩,Z1421,Z2266,Z3498⟩,⟨(R u80 Z825 80),Z1551,(R Z2539 u117 117),Z3830⟩⟩,⟨⟨⟨Z281,Z3963,Z281,Z281⟩,(R u82 Z1114 82),(R u34 Z1924 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4041,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1282,(R u107 Z2102 107),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z659,Z4113,Z659,Z659⟩,Z1442,(R u125 Z2322 125),Z3596⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1668 1) 34),Z2630,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3914,(R u1 Z89 1),(R u1 Z89 1)⟩,Z962,Z1778,Z2697⟩,⟨⟨Z336,Z3986,Z336,Z336⟩,(R (R Z1181 u95 95) u119 119),Z1997,Z2966⟩,⟨⟨Z541,Z4062,Z541,Z541⟩,Z1337,Z2166,Z3328⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4145,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1502,Z2362,Z3697⟩⟩,⟨⟨⟨Z160,Z3932,Z160,Z160⟩,(R u82 Z1009 82),(R u98 Z1828 98),Z2794⟩,⟨⟨Z386,Z4009,Z386,Z386⟩,Z1216,Z2039,Z3012⟩,⟨⟨(R Z591 u16 16),Z4080,(R Z591 u16 16),(R Z591 u16 16)⟩,(R (R Z1393 u95 95) u123 123),(R Z2247 u43 43),Z3460⟩,⟨⟨(R u80 Z813 80),Z4162,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1533,(R (R Z2456 u47 47) u64 64),Z3765⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3948,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1074 u117 117),Z1880,Z2859⟩,⟨⟨(R u65 Z440 65),Z4028,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1247,Z2059,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z633,Z4100,Z633,Z633⟩,Z1426,Z2276,Z3553⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3841⟩⟩,⟨⟨⟨Z300,Z3967,Z300,Z300⟩,Z1126,(R u98 Z1938 98),Z2932⟩,⟨⟨Z492,(R Z4045 u117 117),Z492,Z492⟩,Z1288,Z2117,(R Z3202 u61 61)⟩,⟨⟨Z665,(R Z4128 u117 117),Z665,Z665⟩,Z1446,Z2331,Z3615⟩,⟨(R u82 Z910 82),(R u98 (R u65 Z1694 65) 98),(R Z2643 u119 119),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3897,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z922,(R u98 Z1731 98),Z2656⟩,⟨⟨Z310,Z3974,Z310,Z310⟩,(R u55 Z1139 55),(R u98 Z1949 98),(R u125 Z2943 125)⟩,⟨⟨Z504,Z4050,Z504,Z504⟩,(R u18 Z1308 18),(R u34 Z2137 34),(R u125 Z3212 125)⟩,⟨⟨Z670,Z4134,Z670,Z670⟩,(R (R Z1469 u31 31) u61 61),Z2341,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3919,(R u65 Z117 65),(R u65 Z117 65)⟩,Z967,Z1791,Z2706⟩,⟨⟨Z344,Z3992,Z344,Z344⟩,Z1196,(R (R Z2010 u111 111) u119 119),Z2978⟩,⟨⟨Z550,Z4067,Z550,Z550⟩,(R (R Z1364 u31 31) u59 59),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3375⟩,⟨⟨Z761,Z4150,Z761,Z761⟩,Z1510,Z2370,Z3737⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3937,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1025,(R u98 Z1839 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u80 Z399 80),Z4014,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1224,Z2044,Z3071⟩,⟨⟨Z607,Z4089,Z607,Z607⟩,Z1401,(R u107 Z2255 107),Z3467⟩,⟨⟨(R u80 Z818 80),Z4167,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1541,(R u80 Z2474 80),Z3801⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3955,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),(R Z1903 u117 117),Z2898⟩,⟨⟨(R u65 Z449 65),Z4033,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1262,Z2083,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z650,Z4106,Z650,Z650⟩,Z1433,(R (R Z2300 u47 47) u61 61),Z3575⟩,⟨(R u82 (R u65 Z862 65) 82),Z1643,Z2594,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3903,(R u65 Z27 65),(R u65 Z27 65)⟩,Z948,(R u98 Z1737 98),Z2679⟩,⟨⟨Z323,Z3978,Z323,Z323⟩,Z1158,(R u55 Z1961 55),Z2948⟩,⟨⟨(R Z511 u66 66),Z4055,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1323 82),(R u98 Z2152 98),Z3317⟩,⟨⟨(R u80 Z709 80),Z4138,(R u80 Z709 80),(R u80 Z709 80)⟩,(R u125 Z1480 125),Z2345,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3924,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z974 18),(R u34 Z1810 34),(R Z2725 u61 61)⟩,⟨⟨Z348,Z4000,Z348,Z348⟩,Z1205,Z2019,Z2992⟩,⟨⟨(R u107 Z556 107),Z4073,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1370,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3432⟩,⟨⟨(R u80 Z806 80),Z4155,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1520,Z2376,Z3756⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3941,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1043,Z1852,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u1 Z411 1),Z4019,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1228,Z2051,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z618,(R Z4093 u117 117),Z618,Z618⟩,Z1407,(R u107 Z2259 107),Z3493⟩,⟨(R u80 Z822 80),Z1547,Z2488,Z3817⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3959,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1108 82),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,Z1273,(R u107 Z2093 107),(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z656,Z4110,Z656,Z656⟩,Z1439,Z2309,Z3591⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1654 u95 95) u128 128),(R Z2618 u59 59),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3909,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u98 (R Z1745 u66 66) 98),Z2690⟩,⟨⟨Z333,Z3982,Z333,Z333⟩,(R (R Z1177 u95 95) u119 119),Z1985,Z2958⟩,⟨⟨Z518,Z4059,Z518,Z518⟩,(R u82 Z1331 82),(R u98 Z2160 98),Z3323⟩,⟨⟨Z735,Z4142,Z735,Z735⟩,(R Z1494 u95 95),Z2357,Z3670⟩⟩,⟨⟨⟨Z139,Z3928,Z139,Z139⟩,(R u82 Z998 82),Z1824,Z2768⟩,⟨⟨Z353,Z4006,Z353,Z353⟩,Z1213,Z2029,Z3004⟩,⟨⟨Z565,Z4077,Z565,Z565⟩,(R (R Z1390 u95 95) u123 123),Z2240,Z3452⟩,⟨⟨(R u80 Z810 80),(R Z4159 u117 117),(R u80 Z810 80),(R u80 Z810 80)⟩,Z1529,Z2380,Z3762⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3945,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1063,Z1867,(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u1 Z423 1),Z4024,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1235,Z2055,Z3117⟩,⟨⟨Z628,Z4097,Z628,Z628⟩,Z1423,Z2268,Z3521⟩,⟨(R u80 Z827 80),Z1606,(R u34 (R u18 Z2551 18) 34),Z3833⟩⟩,⟨⟨⟨Z287,Z3964,Z287,Z287⟩,(R u82 Z1115 82),(R u98 Z1932 98),(R Z2911 u128 128)⟩,⟨⟨Z486,Z4042,Z486,Z486⟩,Z1285,(R u107 Z2103 107),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z660,Z4124,Z660,Z660⟩,Z1443,(R Z2324 u111 111),Z3601⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1669 1) 34),Z2636,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3915,(R u1 Z91 1),(R u1 Z91 1)⟩,Z963,(R u107 Z1780 107),Z2699⟩,⟨⟨Z340,Z3987,Z340,Z340⟩,Z1182,(R (R Z2005 u111 111) u119 119),Z2968⟩,⟨⟨(R u107 Z542 107),Z4063,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1341,(R u107 Z2198 107),Z3333⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4146,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1503,Z2364,Z3703⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3933,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1010 82),(R u98 Z1829 98),Z2795⟩,⟨⟨(R u80 Z387 80),Z4010,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1217,Z2040,Z3013⟩,⟨⟨(R u80 Z596 80),Z4083,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1394,(R u107 Z2250 107),Z3462⟩,⟨⟨(R u80 Z814 80),Z4163,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1534,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3774⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3949,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),Z1882,(R u55 Z2865 55)⟩,⟨⟨(R u65 Z441 65),(R Z4029 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1248,Z2060,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z634,Z4101,Z634,Z634⟩,Z1427,Z2281,Z3559⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3848⟩⟩,⟨⟨⟨Z302,Z3968,Z302,Z302⟩,Z1129,(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z495,Z4046,Z495,Z495⟩,(R u18 Z1290 18),(R u34 Z2125 34),(R u125 Z3208 125)⟩,⟨⟨Z666,Z4129,Z666,Z666⟩,Z1447,Z2332,Z3616⟩,⟨(R u82 Z912 82),(R u98 (R u65 Z1695 65) 98),(R (R Z2645 u119 119) u123 123),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3900,(R u65 Z24 65),(R u65 Z24 65)⟩,Z926,(R u98 Z1732 98),Z2667⟩,⟨⟨Z315,Z3975,Z315,Z315⟩,(R u55 Z1145 55),(R u98 Z1950 98),(R u125 Z2944 125)⟩,⟨⟨(R Z507 u66 66),Z4051,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1316 82),(R u98 Z2145 98),Z3221⟩,⟨⟨(R Z694 u16 16),Z4135,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1470 u31 31) u61 61),Z2342,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3921,(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,(R u107 Z1792 107),Z2710⟩,⟨⟨Z345,Z3993,Z345,Z345⟩,Z1199,Z2011,Z2989⟩,⟨⟨(R u107 Z551 107),Z4069,(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R Z1366 u31 31) u59 59),(R (R u107 Z2218 107) u111 111),Z3385⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4152,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1513,Z2371,Z3739⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3938,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1032,(R u98 Z1840 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z402,Z4016,Z402,Z402⟩,Z1225,Z2045,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u80 Z608 80),Z4090,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1403,(R u107 Z2256 107),Z3488⟩,⟨(R u80 Z819 80),Z1542,(R u80 Z2476 80),Z3813⟩⟩,⟨⟨⟨Z244,(R Z3956 u117 117),Z244,Z244⟩,(R u18 Z1095 18),Z1905,Z2901⟩,⟨⟨(R u65 Z450 65),Z4034,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1264,(R Z2086 u43 43),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z651,Z4107,Z651,Z651⟩,Z1436,(R (R Z2302 u47 47) u61 61),Z3578⟩,⟨(R u82 (R u65 Z864 65) 82),(R u80 Z1644 80),(R u55 Z2595 55),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3904,(R u65 Z28 65),(R u65 Z28 65)⟩,Z949,(R u98 Z1739 98),Z2680⟩,⟨⟨Z329,Z3979,Z329,Z329⟩,Z1161,(R u55 Z1968 55),(R u125 Z2955 125)⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,(R u82 Z1325 82),(R u98 Z2154 98),Z3318⟩,⟨⟨(R u80 Z711 80),Z4139,(R u80 Z711 80),(R u80 Z711 80)⟩,(R u125 Z1482 125),Z2349,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3925,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z981 18),(R u34 Z1811 34),Z2753⟩,⟨⟨Z349,Z4003,Z349,Z349⟩,Z1210,Z2020,Z2994⟩,⟨⟨(R u107 Z557 107),(R Z4074 u117 117),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1375,Z2223,Z3434⟩,⟨⟨(R u80 Z807 80),Z4156,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1526,Z2377,Z3758⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3942,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1046,Z1854,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u1 Z414 1),Z4020,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1229,Z2052,Z3111⟩,⟨⟨Z621,(R Z4094 u117 117),Z621,Z621⟩,Z1412,Z2261,Z3495⟩,⟨(R u80 Z823 80),Z1549,Z2511,Z3818⟩⟩,⟨⟨⟨Z276,Z3960,Z276,Z276⟩,(R u82 Z1109 82),(R u34 Z1917 34),(R Z2908 u119 119)⟩,⟨⟨Z460,Z4038,Z460,Z460⟩,Z1274,(R u107 Z2094 107),Z3177⟩,⟨⟨Z657,Z4111,Z657,Z657⟩,Z1440,(R u125 Z2310 125),Z3593⟩,⟨(R u82 Z901 82),Z1659,Z2623,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3912,(R u65 Z32 65),(R u65 Z32 65)⟩,Z960,Z1746,Z2691⟩,⟨⟨Z334,Z3984,Z334,Z334⟩,(R (R Z1179 u95 95) u119 119),Z1988,(R Z2962 u123 123)⟩,⟨⟨Z524,(R Z4060 u117 117),Z524,Z524⟩,(R u82 Z1332 82),(R u98 Z2161 98),Z3325⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z4143 u117 117),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1500,Z2358,Z3684⟩⟩,⟨⟨⟨Z146,Z3930,Z146,Z146⟩,(R u82 Z1000 82),(R u98 Z1826 98),Z2776⟩,⟨⟨Z363,(R Z4007 u117 117),Z363,Z363⟩,Z1214,Z2031,Z3007⟩,⟨⟨(R Z588 u16 16),Z4078,(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1391 u123 123),Z2241,Z3456⟩,⟨⟨(R u80 Z811 80),(R Z4160 u117 117),(R u80 Z811 80),(R u80 Z811 80)⟩,Z1530,Z2381,Z3763⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3946,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1071 u117 117),Z1872,(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R u1 Z426 1),Z4025,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1236,Z2056,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z630,Z4098,Z630,Z630⟩,Z1424,Z2269,Z3525⟩,⟨(R u80 Z828 80),Z1617,(R u34 (R u18 Z2557 18) 34),Z3835⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3965,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1120 82),(R u98 Z1936 98),Z2912⟩,⟨⟨Z488,Z4043,Z488,Z488⟩,Z1286,(R u107 Z2106 107),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z663,Z4126,Z663,Z663⟩,Z1444,Z2329,Z3613⟩,⟨(R u82 Z907 82),(R u98 (R u65 Z1689 65) 98),(R (R Z2641 u119 119) u123 123),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3916,(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,(R u107 Z1781 107),(R u55 Z2701 55)⟩,⟨⟨Z341,Z3988,Z341,Z341⟩,Z1190,(R Z2007 u119 119),Z2969⟩,⟨⟨(R u107 Z545 107),Z4064,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1344,(R u107 Z2200 107),Z3337⟩,⟨⟨(R u80 Z751 80),Z4147,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1504,Z2367,Z3726⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3934,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1011 82),(R u98 Z1836 98),(R Z2801 u117 117)⟩,⟨⟨(R u80 Z388 80),Z4011,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1218,Z2041,Z3015⟩,⟨⟨(R u80 Z597 80),Z4084,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1395,(R u107 Z2252 107),Z3463⟩,⟨⟨(R u80 Z815 80),Z4164,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1538,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3784⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3951,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1082 18),Z1893,(R u55 Z2866 55)⟩,⟨⟨(R u65 Z443 65),Z4030,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1251,Z2063,(R Z3123 u128 128)⟩,⟨⟨Z645,Z4102,Z645,Z645⟩,Z1429,Z2285,Z3560⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3849⟩⟩,⟨⟨⟨Z305,Z3969,Z305,Z305⟩,(R u55 Z1133 55),(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z497,Z4047,Z497,Z497⟩,(R u18 Z1297 18),(R u34 Z2131 34),(R u125 Z3209 125)⟩,⟨⟨Z667,Z4130,Z667,Z667⟩,Z1452,Z2333,Z3618⟩,⟨(R u82 Z914 82),(R u34 Z1714 34),(R (R Z2646 u119 119) u123 123),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,(R u98 Z1735 98),Z2670⟩,⟨⟨Z317,(R Z3976 u117 117),Z317,Z317⟩,(R u55 Z1148 55),Z1955,(R u125 Z2945 125)⟩,⟨⟨(R Z509 u66 66),Z4052,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1319 82),(R u98 Z2148 98),Z3222⟩,⟨⟨(R Z695 u16 16),(R Z4136 u117 117),(R Z695 u16 16),(R Z695 u16 16)⟩,(R (R Z1471 u31 31) u61 61),Z2343,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3922,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),Z1795,(R u55 Z2713 55)⟩,⟨⟨Z346,Z3994,Z346,Z346⟩,Z1200,Z2013,Z2990⟩,⟨⟨(R u107 Z554 107),Z4070,(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R Z1367 u31 31) u59 59),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3412⟩,⟨⟨(R u80 Z804 80),(R Z4153 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,Z1515,Z2374,Z3741⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3939,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1037,(R u98 Z1841 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z406,Z4017,Z406,Z406⟩,Z1226,Z2046,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u80 Z610 80),Z4091,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1404,(R u107 Z2257 107),Z3489⟩,⟨(R u80 Z820 80),Z1545,(R u80 Z2479 80),Z3814⟩⟩,⟨⟨⟨Z247,Z3957,Z247,Z247⟩,(R u82 Z1103 82),(R u34 Z1906 34),Z2904⟩,⟨⟨(R u65 Z452 65),Z4035,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1265,(R Z2088 u43 43),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z652,Z4108,Z652,Z652⟩,Z1437,Z2307,Z3579⟩,⟨(R u82 (R u65 Z866 65) 82),(R u80 Z1646 80),(R u55 Z2601 55),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3906,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,(R u98 Z1740 98),Z2681⟩,⟨⟨Z330,Z3980,Z330,Z330⟩,Z1167,(R u55 Z1974 55),(R u125 Z2956 125)⟩,⟨⟨Z513,Z4057,Z513,Z513⟩,(R u82 Z1328 82),(R u98 Z2157 98),Z3320⟩,⟨⟨Z722,Z4140,Z722,Z722⟩,(R u125 Z1491 125),Z2354,Z3654⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3926,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R u34 Z1812 34),Z2755⟩,⟨⟨Z350,Z4004,Z350,Z350⟩,Z1211,Z2021,Z2995⟩,⟨⟨(R u107 Z558 107),Z4075,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1381,Z2235,Z3437⟩,⟨⟨(R u80 Z808 80),Z4157,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1527,Z2378,Z3759⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3943,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1051,Z1860,(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u1 Z420 1),Z4021,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1231,Z2053,Z3112⟩,⟨⟨Z622,Z4095,Z622,Z622⟩,Z1413,Z2265,Z3496⟩,⟨(R u80 Z824 80),Z1550,(R Z2537 u117 117),Z3823⟩⟩,⟨⟨⟨Z277,Z3962,Z277,Z277⟩,(R u82 Z1113 82),(R u34 Z1918 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z472,Z4040,Z472,Z472⟩,Z1277,Z2100,Z3196⟩,⟨⟨Z658,Z4112,Z658,Z658⟩,Z1441,(R u125 Z2319 125),Z3595⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1666 1) 34),Z2624,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3913 u117 117),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z961,(R u107 Z1777 107),Z2696⟩,⟨⟨Z335,Z3985,Z335,Z335⟩,(R (R Z1180 u95 95) u119 119),Z1991,Z2965⟩,⟨⟨Z529,Z4061,Z529,Z529⟩,(R u82 Z1334 82),(R u98 Z2163 98),Z3327⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z4144 u117 117),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1501,Z2359,Z3691⟩⟩,⟨⟨⟨Z159,Z3931,Z159,Z159⟩,(R u82 Z1007 82),(R u98 Z1827 98),Z2793⟩,⟨⟨Z369,(R Z4008 u117 117),Z369,Z369⟩,Z1215,Z2034,Z3010⟩,⟨⟨(R Z590 u16 16),Z4079,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1392 u95 95) u123 123),Z2242,Z3458⟩,⟨⟨(R u80 Z812 80),(R Z4161 u117 117),(R u80 Z812 80),(R u80 Z812 80)⟩,Z1532,Z2435,Z3764⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3947,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1072 u117 117),Z1875,(R u55 Z2829 55)⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1242,Z2057,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z632,Z4099,Z632,Z632⟩,Z1425,Z2275,Z3547⟩,⟨(R u80 Z829 80),(R (R Z1627 u16 16) u31 31),(R u34 (R u18 Z2560 18) 34),Z3837⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3966,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1121 82),(R u98 Z1937 98),Z2922⟩,⟨⟨Z491,Z4044,Z491,Z491⟩,Z1287,Z2115,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z664,Z4127,Z664,Z664⟩,Z1445,Z2330,Z3614⟩,⟨(R u82 Z909 82),(R u98 (R u65 Z1692 65) 98),(R (R Z2642 u119 119) u123 123),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3917,(R u1 Z100 1),(R u1 Z100 1)⟩,Z965,(R u107 Z1789 107),(R u55 Z2703 55)⟩,⟨⟨Z342,Z3989,Z342,Z342⟩,Z1191,(R (R Z2008 u111 111) u119 119),Z2971⟩,⟨⟨(R u107 Z547 107),Z4065,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1349,(R u107 Z2205 107),Z3339⟩,⟨⟨(R u80 Z752 80),Z4148,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1506,Z2368,Z3733⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3935 u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1012 82),(R u98 Z1837 98),(R Z2802 u117 117)⟩,⟨⟨(R u80 Z397 80),Z4012,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1222,Z2042,Z3016⟩,⟨⟨(R u80 Z598 80),Z4085,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1399,(R u107 Z2253 107),Z3464⟩,⟨⟨(R u80 Z816 80),Z4165,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1539,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3794⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3952,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),(R Z1899 u117 117),(R u55 Z2869 55)⟩,⟨⟨(R u65 Z446 65),Z4031,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1259,Z2064,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z646,Z4104,Z646,Z646⟩,Z1430,(R (R Z2297 u47 47) u61 61),Z3572⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3854⟩⟩,⟨⟨⟨Z308,Z3971,Z308,Z308⟩,Z1135,(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z498,Z4048,Z498,Z498⟩,(R u18 Z1299 18),(R u34 Z2134 34),(R u125 Z3210 125)⟩,⟨⟨Z668,Z4131,Z668,Z668⟩,Z1455,Z2335,Z3619⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R Z1729 u2 2) 34),Z2647,Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
