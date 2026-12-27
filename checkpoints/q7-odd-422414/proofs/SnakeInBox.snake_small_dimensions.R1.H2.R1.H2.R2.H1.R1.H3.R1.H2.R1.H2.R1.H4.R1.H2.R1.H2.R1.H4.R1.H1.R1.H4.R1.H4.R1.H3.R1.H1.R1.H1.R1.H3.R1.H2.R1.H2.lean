import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 1466419) (lf 119311441666201) (lf 128652524994576)) (node (lf 12147990677) (lf 67624059232283) (lf 893029) (lf 102266258800686)) (node (lf 18144022421519) (lf 126457663258823) (lf 4501537042520553046066) (lf 13825253454)) (node (lf 3825541159) (lf 62127843434513) (lf 3187075) (lf 3825541159))) (node (node (lf 112711552868493) (lf 7852171315) (lf 121510733373595) (lf 126454038577176)) (node (lf 118209782161559) (lf 35738222026805) (lf 127558852591782) (lf 12214362166)) (node (lf 35736342749213) (lf 15638143177) (lf 8121147507) (lf 14630518874)) (node (lf 102816082665643) (lf 14430150867) (lf 3326247) (lf 102816082665643))) (node (node (lf 113810124972175) (lf 4353710855362368126998) (lf 14832853197) (lf 126454307012636)) (node (lf 7969822190145161576584) (lf 4228341815) (lf 129207851638955) (lf 12483035194)) (node (lf 53330676293649) (lf 1679437) (lf 545000433883217976) (lf 15705350250)) (node (lf 15906250925) (lf 14832836821) (lf 3244369) (lf 15906250925))) (node (node (lf 7674638256168252850312) (lf 35737953558553) (lf 53332555800657) (lf 15369224222)) (node (lf 14698143899) (lf 1745097) (lf 7449960527) (lf 15704342592)) (node (lf 1876141) (lf 61028197523471) (lf 16443613405) (lf 16241328242)) (node (lf 1450033) (lf 972895731106496662) (lf 3219847) (lf 1450033)))) (node (node (node (lf 4764852231) (lf 102816619602099) (lf 1794139) (lf 85772107743256)) (node (lf 1237015) (lf 4501284810151336165402) (lf 1941733) (lf 117659421818926)) (node (lf 3468267126078467915790) (lf 5973286983) (lf 134706483585203) (lf 13825343566)) (node (lf 11342766217) (lf 53331750363153) (lf 3326211) (lf 11342766217))) (node (node (lf 17043571204107) (lf 12685058227) (lf 120960977617050) (lf 10201530392)) (node (lf 118209782210711) (lf 35738221912093) (lf 66527500755017) (lf 12214599734)) (node (lf 53328528793625) (lf 1663051) (lf 7986896999) (lf 128657491050586)) (node (lf 102266259734699) (lf 133605361377491) (lf 3309875) (lf 102266259734699))) (node (node (lf 113260302041231) (lf 101717107957911) (lf 14832738461) (lf 10469965852)) (node (lf 32437673631771) (lf 4228309023) (lf 129207784521898) (lf 128655343566906)) (node (lf 88521223381137) (lf 14027432139) (lf 8255332443) (lf 16242221170)) (node (lf 61026184060967) (lf 9003002018649834406036) (lf 3162467) (lf 61026184060967))) (node (node (lf 1466517) (lf 66524816023605) (lf 436900846807679008) (lf 133051511095326)) (node (lf 51131384569883) (lf 1876181) (lf 7449731119) (lf 13825065027)) (node (lf 56628540203047) (lf 4058707078016750108686) (lf 1007735) (lf 56628540203047)) (node (lf 35737416622097) (lf 1777753) (lf 86871082516496) (lf 35737416622097)))) (node (node (node (lf 110511187435657) (lf 133603213615283) (lf 67626206978075) (lf 102264782405656)) (node (lf 30238650327047) (lf 103916399583387) (lf 4353927054535982596166) (lf 15369355310)) (node (lf 87421577519247) (lf 7047028745) (lf 134156727763122) (lf 14362083414)) (node (lf 15637815465) (lf 114912858284177) (lf 3293461) (lf 15637815465))) (node (node (lf 25840603750411) (lf 16443187381) (lf 53332555817045) (lf 102265050841116)) (node (lf 101715631349909) (lf 12685107373) (lf 1925227) (lf 12214730806)) (node (lf 35736342732825) (lf 120410416455883) (lf 7986798647) (lf 827488)) (node (lf 7315234859) (lf 1744981) (lf 3227973) (lf 7315234859))) (node (node (lf 44532435656719) (lf 101167352135830) (lf 6510338127) (lf 102265185058846)) (node (lf 50031738740763) (lf 292768064666468384) (lf 15906726093) (lf 548928)) (node (lf 352291) (lf 15906513101) (lf 8255135803) (lf 15435956326)) (node (lf 4058562945784431820814) (lf 65426915254295) (lf 3244397) (lf 4058562945784431820814))) (node (node (lf 1728663) (lf 101717107875993) (lf 106994141352965631956762658) (lf 524323)) (node (lf 121506572181645) (lf 98530627489893313900199942) (lf 508967238281003088) (lf 15435874371)) (node (lf 100617059377319) (lf 114363102478478) (lf 974959) (lf 100617059377319)) (node (lf 62126769446957) (lf 66526963769431) (lf 9664200720) (lf 62126769446957)))) (node (node (node (lf 2885804043) (lf 16308953267) (lf 4501428942933745811482) (lf 117657945423896)) (node (lf 12282175639) (lf 103366643826842) (lf 127008828350631) (lf 133052584837166)) (node (lf 87971601760398) (lf 13490512009) (lf 13724918087123332661300) (lf 128657222615126)) (node (lf 1400875) (lf 63228026216531) (lf 3260709) (lf 1400875))) (node (node (lf 43432789794823) (lf 65424767508519) (lf 53332555702301) (lf 117658213859356)) (node (lf 6789122479188201341064) (lf 4362592315) (lf 4501501008774590709802) (lf 12482797626)) (node (lf 53330676293661) (lf 119860593524939) (lf 66528440164409) (lf 917600)) (node (lf 12684992683) (lf 7852433429) (lf 3162439) (lf 12684992683))) (node (node (lf 114910844690577) (lf 1515577) (lf 6376087583) (lf 117658348077086)) (node (lf 12550643867) (lf 680003) (lf 7584211047) (lf 786496)) (node (lf 1417385) (lf 1695823) (lf 2007229) (lf 133056611369066)) (node (lf 96768768688294) (lf 4353854987594686316566) (lf 3342709) (lf 96768768688294))) (node (node (lf 945853788618670228) (lf 101716906541208) (lf 133056343867619) (lf 917539)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 1990771) (lf 983107)) (node (lf 100067236446375) (lf 62127843434573) (lf 909375) (lf 100067236446375)) (node (lf 97318524526737) (lf 66526963769429) (lf 119856431841296) (lf 97318524526737))))) (node (node (node (node (lf 2617319431) (lf 63225878470707) (lf 119311374647496) (lf 9664593936)) (node (lf 99516339658901) (lf 2287666513556575436826) (lf 958565) (lf 11677466670)) (node (lf 3468267126628559306774) (lf 126458200129735) (lf 4501537041969656250418) (lf 15369617486)) (node (lf 3825606697) (lf 62128917192781) (lf 3227907) (lf 3825606697))) (node (node (lf 112161729937549) (lf 7852204085) (lf 120410684874907) (lf 128653061865496)) (node (lf 12282224791) (lf 35738222026797) (lf 127008761233574) (lf 113261912113206)) (node (lf 53328528793629) (lf 14564270217) (lf 8121147495) (lf 14630559834)) (node (lf 129204361732267) (lf 133605361361107) (lf 3162411) (lf 129204361732267))) (node (node (lf 113811198713999) (lf 4353710855362368028694) (lf 121510733389981) (lf 128653330300956)) (node (lf 7969822190145161560200) (lf 4228341807) (lf 129758144512202) (lf 12483076154)) (node (lf 88521357631641) (lf 6241755211) (lf 545000433077911608) (lf 917605)) (node (lf 15906349229) (lf 16443449557) (lf 3342675) (lf 15906349229))) (node (node (lf 7674638256168252833928) (lf 66524816023607) (lf 436900847076180048) (lf 126454441230366)) (node (lf 120409073901723) (lf 1876169) (lf 7449960495) (lf 917568)) (node (lf 1876149) (lf 4058707078566841499718) (lf 16443482301) (lf 1876149)) (node (lf 35737416622125) (lf 118761685926038) (lf 3244411) (lf 35737416622125)))) (node (node (node (lf 4764917767) (lf 12282405043) (lf 67626206978131) (lf 86871619387416)) (node (lf 30238650343447) (lf 4501284809600976371738) (lf 2007269) (lf 119858445107246)) (node (lf 88521357615255) (lf 5973352521) (lf 133605898215603) (lf 133054732320846)) (node (lf 15637749927) (lf 62128917192721) (lf 3350935) (lf 15637749927))) (node (node (lf 25840603766799) (lf 16443154611) (lf 120960977551514) (lf 86871887822876)) (node (lf 1253401) (lf 103916399665309) (lf 62129453998121) (lf 15369420854)) (node (lf 35736342749201) (lf 58829979639883) (lf 7986896983) (lf 14630649946)) (node (lf 128654538801323) (lf 14698602707) (lf 3350935) (lf 128654538801323))) (node (node (lf 113261375783055) (lf 101717107859607) (lf 995415378645057692) (lf 10603487262)) (node (lf 50029859676187) (lf 4228243487) (lf 1941613) (lf 12483166266)) (node (lf 88521290514576) (lf 14832738507) (lf 8255332411) (lf 983141)) (node (lf 61026184060943) (lf 1761367) (lf 3228003) (lf 61026184060943))) (node (node (lf 1728661) (lf 66524816023593) (lf 1859683) (lf 10604183582)) (node (lf 121506840682651) (lf 125358554317000) (lf 110620845065368920025317422) (lf 14362001475)) (node (lf 88858040197222780681601030) (lf 114912858300615) (lf 1007727) (lf 88858040197222780681601030)) (node (lf 62126769446959) (lf 53332287348821) (lf 95667175669776) (lf 62126769446959)))) (node (node (node (lf 109962438246537) (lf 16308936883) (lf 67626072629275) (lf 10201071640)) (node (lf 47830836371463) (lf 102816351084699) (lf 4353927054535982596134) (lf 126455514972206)) (node (lf 720663361889681550) (lf 14027399367) (lf 133605831098546) (lf 14362124374)) (node (lf 12416524425) (lf 114912791199944) (lf 3178789) (lf 12416524425))) (node (node (lf 43432789794827) (lf 12685058197) (lf 53332555817037) (lf 10469507100)) (node (lf 119307817394325) (lf 12685107357) (lf 67627280851019) (lf 133053121708086)) (node (lf 53328528777241) (lf 129206509478091) (lf 7986667575) (lf 1876064)) (node (lf 7315267629) (lf 7852433491) (lf 3260741) (lf 7315267629))) (node (node (lf 97316511015053) (lf 828762948696850582) (lf 6510338079) (lf 10603724830)) (node (lf 10671595675) (lf 292768064398032928) (lf 15906726061) (lf 13825065024)) (node (lf 417827) (lf 14027432077) (lf 13946292525157864652858) (lf 133056342933606)) (node (lf 4058562945234340462606) (lf 4353854988144777773126) (lf 3244399) (lf 4058562945234340462606))) (node (node (lf 1466523) (lf 101717040857256) (lf 106994141370980030466244642) (lf 13825064995)) (node (lf 6936696433977169445004) (lf 98531217785703672605851654) (lf 508967238281003056) (lf 15704342595)) (node (lf 127005338443943) (lf 114363102445710) (lf 974943) (lf 127005338443943)) (node (lf 35737416572945) (lf 53332287348761) (lf 9664225296) (lf 35737416572945)))) (node (node (node (lf 5033287691) (lf 16308986035) (lf 4501428942383386017818) (lf 119856968712216)) (node (lf 14429659287) (lf 103366643761306) (lf 127558852821190) (lf 11677925422)) (node (lf 87421510402190) (lf 14564335817) (lf 16443662549) (lf 14362214486)) (node (lf 32438747504683) (lf 12470512451469814947906) (lf 3326245) (lf 32438747504683))) (node (node (lf 43433863536647) (lf 65424767508503) (lf 12839352759550854397980) (lf 119857237147676)) (node (lf 7969714099905612644488) (lf 4362592311) (lf 130307900334283) (lf 113262180548666)) (node (lf 35736342700049) (lf 128656686547147) (lf 66527500640313) (lf 16241279072)) (node (lf 11611234445) (lf 14564368595) (lf 3211591) (lf 11611234445))) (node (node (lf 7674566190327676371080) (lf 35737953558581) (lf 6376054863) (lf 119857371365406)) (node (lf 14698127515) (lf 811075) (lf 7584211023) (lf 827456)) (node (lf 1482921) (lf 61028331806795) (lf 1941725) (lf 15704457322)) (node (lf 96768768688270) (lf 119311441748167) (lf 3252619) (lf 96768768688270))) (node (node (lf 1243039680132513813) (lf 1531963) (lf 133056612303075) (lf 16241279011)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 67627817787475) (lf 117661569302606)) (node (lf 126455515512999) (lf 53331750412361) (lf 778303) (lf 126455515512999)) (node (lf 97318524493969) (lf 66526963769417) (lf 9664462864) (lf 97318524493969))))) (node (node (node (node (lf 1543626759) (lf 11289920813158069854242) (lf 119311374549144) (lf 133050571571216)) (node (lf 117108525703317) (lf 4501284810151336230954) (lf 1876195) (lf 11677491246)) (node (lf 3468267126628559306766) (lf 126458200178887) (lf 134706483716307) (lf 126457662455886)) (node (lf 11879653543) (lf 53331750395921) (lf 3285391) (lf 11879653543))) (node (node (lf 112161730035853) (lf 7852236853) (lf 120960977617098) (lf 10201464856)) (node (lf 14429708439) (lf 35738222026781) (lf 1908841) (lf 117659958689846)) (node (lf 18144022437905) (lf 15638012041) (lf 8121147479) (lf 15369715802)) (node (lf 129205167038635) (lf 14698586323) (lf 3162419) (lf 129205167038635))) (node (node (lf 113811198828687) (lf 4353710854812276670486) (lf 14832853149) (lf 10469900316)) (node (lf 1269787) (lf 4228341791) (lf 129758144512170) (lf 15369453626)) (node (lf 88521357631633) (lf 6241787981) (lf 544999333566283832) (lf 1876080)) (node (lf 1433647) (lf 14564368533) (lf 3244381) (lf 1433647))) (node (node (lf 1237141) (lf 66524279136297) (lf 436900847076180000) (lf 128653464518686)) (node (lf 14698373275) (lf 1745101) (lf 7449927759) (lf 16241279040)) (node (lf 125356406571176) (lf 4058707078566841499662) (lf 15906611389) (lf 125356406571176)) (node (lf 62125695688749) (lf 118761685827734) (lf 83572547584016) (lf 62125695688749)))) (node (node (node (lf 4765048839) (lf 133602945179827) (lf 67626206978123) (lf 95667712540696)) (node (lf 47830836387863) (lf 103916399648939) (lf 1892455) (lf 11677728814)) (node (lf 88521357615247) (lf 7047094345) (lf 134156727894226) (lf 13825409102)) (node (lf 12416589993) (lf 101553901283135817486237712) (lf 3178773) (lf 12416589993))) (node (node (lf 43432789811215) (lf 12685090997) (lf 120410617757850) (lf 95667980976156)) (node (lf 3246879176145877778452) (lf 12685107381) (lf 128108608430249) (lf 126456051843126)) (node (lf 53328528793617) (lf 99740291179273090748661770) (lf 7986896951) (lf 133055537627226)) (node (lf 128655344107691) (lf 16309215443) (lf 3178821) (lf 128655344107691))) (node (node (lf 113261375897743) (lf 828762948696850582) (lf 6510338139) (lf 95668115193886)) (node (lf 50031738724379) (lf 292768064666533936) (lf 62129722712109) (lf 133053390143546)) (node (lf 88521156264080) (lf 15906480331) (lf 8255266907) (lf 1876088)) (node (lf 4058562945784431853606) (lf 65426915254355) (lf 3309923) (lf 4058562945784431853606))) (node (node (lf 1269911) (lf 66524816023577) (lf 63229100089443) (lf 12214255651)) (node (lf 103914386186389) (lf 1630279) (lf 62129856913489) (lf 14630469699)) (node (lf 88859811084653856798556166) (lf 113813078204559) (lf 1007711) (lf 88859811084653856798556166)) (node (lf 62125695688721) (lf 66526426882133) (lf 100065222246416) (lf 62125695688721)))) (node (node (node (lf 109962438312073) (lf 12550856883) (lf 4501428942933745877066) (lf 10201096216)) (node (lf 47832447049751) (lf 846779546229620890) (lf 4353927054535982366758) (lf 128654538260526)) (node (lf 87971601793174) (lf 14564270279) (lf 2007157) (lf 15369683030)) (node (lf 15637881001) (lf 114912656949392) (lf 3195173) (lf 15637881001))) (node (node (lf 43433863536651) (lf 16443154581) (lf 53332555816989) (lf 10469531676)) (node (lf 119309428007061) (lf 12685058205) (lf 4501501009324950700074) (lf 12214796342)) (node (lf 35736342732817) (lf 129207314784459) (lf 113038991888536552793096246) (lf 15435874400)) (node (lf 7315365933) (lf 6241853525) (lf 3293509) (lf 7315365933))) (node (node (lf 97317584773263) (lf 101167352037526) (lf 6376087639) (lf 10603749406)) (node (lf 102815008792731) (lf 581699) (lf 1067481769849749676) (lf 14362001472)) (node (lf 811043) (lf 15906611405) (lf 2007277) (lf 15436021862)) (node (lf 97318524510375) (lf 4353854988144777773078) (lf 3285391) (lf 97318524510375))) (node (node (lf 1728667) (lf 101717040857240) (lf 133606435250403) (lf 14362001443)) (node (lf 8117288054694580748428) (lf 98531217821732469624815622) (lf 508967238280806448) (lf 917571)) (node (lf 127005875314855) (lf 113813011087502) (lf 974911) (lf 127005875314855)) (node (lf 62126769446953) (lf 66526426882121) (lf 113259361976336) (lf 62126769446953)))) (node (node (node (lf 95118293082253) (lf 1089973376620331187) (lf 121510733439179) (lf 10201333784)) (node (lf 100615985504407) (lf 102816283967642) (lf 127558852821158) (lf 102266795671606)) (node (lf 1318945) (lf 15638077641) (lf 16443662517) (lf 133055269191766)) (node (lf 58827831894059) (lf 120410953392339) (lf 3162407) (lf 58827831894059))) (node (node (lf 43433863667727) (lf 65424633159703) (lf 14832853205) (lf 10469769244)) (node (lf 7969822190145161576596) (lf 4362592303) (lf 130307900334251) (lf 117660227125306)) (node (lf 53328528744465) (lf 128657491853515) (lf 545000433883349080) (lf 983136)) (node (lf 15906218155) (lf 14832804051) (lf 3162443) (lf 15906218155))) (node (node (lf 7674638247921714299016) (lf 66524279136309) (lf 6376054815) (lf 10603986974)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 7584210991) (lf 1876032)) (node (lf 1876137) (lf 61028331806791) (lf 1941693) (lf 16241279088)) (node (lf 96768768655502) (lf 119311441649815) (lf 3342711) (lf 96768768655502))) (node (node (lf 10537345173) (lf 67624059232307) (lf 827491) (lf 983075)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 67627817787443) (lf 119860592590926)) (node (lf 126456052383911) (lf 62128917192783) (lf 549504033107984446) (lf 126456052383911)) (node (lf 97318457409704) (lf 66526963769369) (lf 15369109520) (lf 97318457409704))))) (node (node (node (node (lf 2617368583) (lf 11289920815357093109794) (lf 119311240331416) (lf 9664659472)) (node (lf 954862087519273109) (lf 4501284810151336230938) (lf 1908965) (lf 113261375242286)) (node (lf 3468267126628559273998) (lf 1646665) (lf 134706483716275) (lf 128656685744206)) (node (lf 12416524455) (lf 62128917192777) (lf 3293443) (lf 12416524455))) (node (node (lf 1171471) (lf 12416622771) (lf 990912328639266970) (lf 133051108442136)) (node (lf 14429905047) (lf 35738221977629) (lf 66528037642343) (lf 119858981978166)) (node (lf 35736342749209) (lf 8560262142083443769480) (lf 8121147447) (lf 126458467762266)) (node (lf 129205167055019) (lf 16309199059) (lf 3277107) (lf 129205167055019))) (node (node (lf 95668115996815) (lf 101717107957927) (lf 14832803997) (lf 133051376877596)) (node (lf 17044376608779) (lf 4228309039) (lf 129758144315562) (lf 126456320278586)) (node (lf 88521357598865) (lf 7315628109) (lf 8255332459) (lf 16241279077)) (node (lf 26941189316623) (lf 16443482325) (lf 3318163) (lf 26941189316623))) (node (node (lf 1269909) (lf 66524279136281) (lf 436900847076114464) (lf 10604118046)) (node (lf 1286173) (lf 1876173) (lf 7449927727) (lf 983104)) (node (lf 1368103) (lf 4058707078566841466894) (lf 134156258083004) (lf 1368103)) (node (lf 35737416622121) (lf 118211594469526) (lf 85771570872336) (lf 35737416622121)))) (node (node (node (lf 92919001391241) (lf 12550840499) (lf 51133398212635) (lf 100065759117336)) (node (lf 47832447000599) (lf 103916399648923) (lf 57731273252903) (lf 11677769774)) (node (lf 88521357582479) (lf 7047159881) (lf 134156727894194) (lf 119861129461846)) (node (lf 11879653513) (lf 114912858316945) (lf 3277077) (lf 11879653513))) (node (node (lf 43433863553039) (lf 12416622741) (lf 1810525) (lf 100066027552796)) (node (lf 3246879176145877778440) (lf 103916399599773) (lf 128108407095464) (lf 128655075131446)) (node (lf 53330676293663) (lf 99740291233316286277107722) (lf 7986798679) (lf 14630715482)) (node (lf 4094009387) (lf 16309248211) (lf 3195205) (lf 4094009387))) (node (node (lf 1187857) (lf 101167352135846) (lf 6510338135) (lf 100066161770526)) (node (lf 50029859659787) (lf 292768064666533920) (lf 13429720636300764741676) (lf 12483231802)) (node (lf 319523) (lf 14832771277) (lf 8255266875) (lf 128658296356966)) (node (lf 4058562945784431853582) (lf 48934106488855) (lf 3342691) (lf 4058562945784431853582))) (node (node (lf 1466519) (lf 101717107974297) (lf 106993846205060452603936802) (lf 12482723875)) (node (lf 103914654638229) (lf 56630687948871) (lf 62129856716849) (lf 786499)) (node (lf 88859811120682653817520134) (lf 114363102478534) (lf 1007679) (lf 88859811120682653817520134)) (node (lf 35737416605713) (lf 53332287348809) (lf 102264245534736) (lf 35737416605713)))) (node (node (node (lf 1812062219) (lf 133603213631667) (lf 4501428942933745877018) (lf 113259898847256)) (node (lf 10671562903) (lf 103366643826858) (lf 4353927053985891008550) (lf 11677859886)) (node (lf 87971601793166) (lf 15638012103) (lf 13724904574675183108148) (lf 126458199326806)) (node (lf 15637749897) (lf 1728595) (lf 3227941) (lf 15637749897))) (node (node (lf 25840603750407) (lf 1499191) (lf 53332555767837) (lf 113260167282716)) (node (lf 119309428072601) (lf 12684992669) (lf 4501501009324950503466) (lf 12482773050)) (node (lf 53328528777233) (lf 129207314800843) (lf 66528440295513) (lf 15704342624)) (node (lf 11879686315) (lf 7852499029) (lf 3342661) (lf 11879686315))) (node (node (lf 114910844559501) (lf 100617260679318) (lf 6376087631) (lf 113260301500446)) (node (lf 120407194837147) (lf 614467) (lf 7584211051) (lf 14630469696)) (node (lf 10773348927599370633250) (lf 8707854109071898132620) (lf 2007261) (lf 15704391786)) (node (lf 96218744414351) (lf 4353854988144777674774) (lf 3309941) (lf 96218744414351))) (node (node (lf 1728691) (lf 101717040758936) (lf 128658297356515) (lf 14630469667)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 508967238012370992) (lf 16241279043)) (node (lf 127005875364007) (lf 1712209) (lf 909407) (lf 127005875364007)) (node (lf 62126769446929) (lf 66526426882073) (lf 117657408552976) (lf 62126769446929)))) (node (node (node (lf 112710479126669) (lf 3825639475) (lf 121510733439131) (lf 15369175064)) (node (lf 118208171548823) (lf 1548349) (lf 1044962122311188646) (lf 12214337590)) (node (lf 18144022470681) (lf 14027399305) (lf 1103514964915290292) (lf 14362280022)) (node (lf 90068884532266470469812234) (lf 133605092925651) (lf 3211559) (lf 90068884532266470469812234))) (node (node (lf 96217938927759) (lf 4353710855362368127014) (lf 121510733455517) (lf 15369207836)) (node (lf 7969822186296669536392) (lf 4362592287) (lf 130307900137643) (lf 119859250413626)) (node (lf 53330676293657) (lf 128657491869899) (lf 545000433883349048) (lf 15436914790)) (node (lf 12685025453) (lf 16443416787) (lf 3342667) (lf 12685025453))) (node (node (lf 7674638256168252850316) (lf 35737953558569) (lf 6375989279) (lf 10604027934)) (node (lf 12550660251) (lf 1679561) (lf 7449960551) (lf 15435874368)) (node (lf 1482925) (lf 61028331806735) (lf 1810621) (lf 983152)) (node (lf 96218677297294) (lf 118761685926086) (lf 3187075) (lf 96218677297294))) (node (node (lf 14295441557) (lf 67624059232299) (lf 860261) (lf 100067235512366)) (node (lf 1302559) (lf 117661570236615) (lf 64329148424243) (lf 13825212494)) (node (lf 1384489) (lf 53331750412305) (lf 3162371) (lf 1384489)) (node (lf 97318323159184) (lf 119311441764505) (lf 126453501706256) (lf 97318323159184))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a323b1c3a907bd 0x1a0a3b2c5fb03da 0x17c23b3c1ed03ee 0x1d9e3b385eb03d6) (w 0xdf426d845106c5 0x136426d87048ed3 0x1db618d82ea8ed7 0x1dbe1ba83730666)) (q (w 0x1dc61ba831306e1 0xbdc3b9c3ad07bd 0x1dde19982eb0eeb 0x141424882ed07bd) (w 0x1b543bb84c308d6 0x146c2aa848b0dc2 0x1dee29184908ef3 0x1a4a3bec76709ed))) (q (q (w 0x1a5a3bfc75109ba 0x1dfe3bf84d909ce 0x1d5435a85310921 0x1e0e0f482d28f03) (w 0x180c29d82bb025e 0x1ce435886670d2e 0x4bc16947858ebe 0x129c35686630576)) (q (w 0x5a424b47878a76 0x1ad434d85310f13 0x1e1c39a478b8eaa 0x1e143b3878b094e) (w 0x1e1e04d83e28f0b 0xbac19984c30a0a 0x1554245851b05ee 0xe3c3c2478d87d2)))) (q (q (q (w 0xa640d481bb06ae 0x1e163bf80a500da 0x1e3e39a84a70e79 0x40a3c8c3fd0c41) (w 0x4bc15f879381a2 0x1cbc33586cf089a 0x1ce41fe86248f2b 0x29c3c247978ebe)) (q (w 0xccc261846b098e 0xdc41bb877c8f0b 0x1df63bf8797008e 0x6a43ccc06d0531) (w 0x1df41c783570042 0xccc26380a50f0a 0x1df61c783708043 0x1dec39e47858086))) (q (q (w 0x1dec310479b8e6a 0x1e063cd878107fa 0x1e463aa87910e69 0x1e043c784a70f29) (w 0x69c053879109b2 0x1e343cb80a50042 0x141c1f184250112 0x131c261846b0a0a)) (q (w 0xbf417b82eb0666 0x155c2aa848b05da 0x861f4851b0ab2 0x14fa3c0c0c50531) (w 0x1e6e291878d84c6 0x861f480210ee5 0x101a3cec0d10d81 0x11d424d479f8636))))) (q (q (q (q (w 0x1ce4252878f0f43 0x1dce19087728f47 0x18742a2c26d0a89 0x1e8c39e80210a2a) (w 0x1e9604d83e68f47 0x1ddc3d3c40105d5 0x1e9428284c30666 0x1dde28d85550916)) (q (w 0x1ea625385230a79 0x1eae15e82bb0cfd 0x15023d6c26d05a5 0x1ac429187af84c6) (w 0x4bc22984688f63 0x129c0fb84f68f67 0x182c25385448f6b 0x1bc28945458cc6))) (q (q (w 0x1ee61d683e70f6f 0x41a3ddc5510af9 0x4bc22987bd857e 0x199c2a2866a8f7f) (w 0x149c2a045458f7e 0x9c05285448f7f 0xf7c1f3876f0112 0x1e8c3dc84750a0a)) (q (w 0x146c28a848b0eee 0x98c3df45458042 0x1d441c585fe8edf 0xaec29887ba8f47) (w 0x1cbc35a86cf089a 0x1d7a3dcc4d90f52 0x1ee628a87b90f62 0x1dbe3aa876f0d59)))) (q (q (q (w 0x109417e85150f72 0xbdc17583330aae 0x1dfc3c547b98916 0x1e2c3d487b08f17) (w 0x14543dc81a70ede 0x11ac26382fd05da 0xbdc17583330986 0x9423b7c5550916)) (q (w 0x68c0bd478b830e 0x95c128818702ca 0xbf43b780a70f63 0xbac1998555098e) (w 0x1cd23b7c48b05ee 0x1dbc39c873d0f52 0xccc26185050a0e 0x151417e82f705d6))) (q (q (w 0x155428a848b0042 0x1eea010c51d0a36 0x86c35286bd0576 0x8640bc45458432) (w 0x126c0c581650346 0x74a3b7c2f90946 0x9c34487b989ba 0xc740b283730346)) (q (w 0x128c24d81670316 0x13642be47bf85f2 0x1c5a3e1c5230f83 0xae42a887c30f7e) (w 0x142403a82990d7a 0x1c6c38f851d0ab2 0xccc17584c50332 0x1c3c226848b0a36)))))) (q (q (q (q (q (w 0x8438884c3066e 0x98c11f47bf8aaa 0x13642a247c58576 0x144c3b787170a46) (w 0x1c3c175844d0f7e 0x130c26283370666 0x1c7c28e851b0916 0x1554010871b0e22)) (q (w 0x1efe0b384928a8b 0x148c29f8259049e 0x1f1e23584d9094e 0x1a923e4c3370849) (w 0x1c5c253879b0f8e 0x1c6c2a284750a0e 0x8628a80210e3e 0x12ba2a2c25904a1))) (q (q (w 0x284357479b8316 0xff413183e30c46 0x129c3d4853f07d2 0xea421247c78a46) (w 0x1f361a4876c8f97 0x1bc1f347cf86e6 0xbf43e3874e8fa3 0x1d5c28a85130fa2)) (q (w 0x8438c87370eb6 0x1f1e0108719075a 0x101c21482df0679 0xf9c1ef809b00da) (w 0x27c3d986648fa3 0xdbc1bb831b080e 0xf7c1f383e90fa2 0x1f1c23b850505fa)))) (q (q (q (w 0x122c01087370e32 0x11a2010c51b0aae 0xe4417547c78282 0x86412847d1871e) (w 0x1aba3eac0990fa7 0x1f5e12c82630fa6 0x864289849904ad 0x1f6e03985128fb3)) (q (w 0x1aba3e3c38b0f8d 0x98c3eb86230132 0x149428a854104da 0x8439b875b07e2) (w 0x1f7617683d28faf 0x17423d7c7af0d61 0xb7426785b10bb6 0x17460d381de899f))) (q (q (w 0x9423efc1690399 0xddc23447e1842e 0x109428284c28fc7 0x155c2aa83370fcb) (w 0x1fa60f582d28fcf 0x1fae39584350c89 0x1ee23f6c5250a7d 0x1d7c367869b0572)) (q (w 0x5e412882590fda 0xdcc14c81a3004e 0x59c038807502ca 0x144c252818b063a) (w 0xbe43b7849b0946 0x11d4261833305d6 0x146c2ac85150916 0x1dbe0cc85550a3a))))) (q (q (q (q (w 0x1ec23dcc0d3022d 0x1ab43f6c0990432 0x150413682630c42 0x1d5439a852507e2) (w 0x1dbc28e85150916 0x1fc628a87a88fdf 0x1fc435887ed0c49 0x122c1f8826d04c6)) (q (w 0x1fb63f7876f0a3a 0x1b405182990f29 0x1fce10c87b10112 0x1fd6397844f0f75) (w 0x69c34d81eb0fbd 0x14bc0cc87f50d9e 0x1fcc35a875f09b2 0x156424587ed0fe7))) (q (q (w 0x1fbc3b787e70a3a 0x4bc04a87928fdb 0xa9432247f5889e 0x46403681168fef) (w 0x1fee1f885408ff3 0x145424587ed0fe6 0x1dbc3f3851d0ab2 0xa623f6c7ef0a5e)) (q (w 0x1ff610d87f381be 0x1ffe26c852f0f75 0x1e34354480188aa 0x86c14c806d0f62) (w 0x1e3c39088010d82 0x122c3f687390e7a 0x1f9c28e85590a2a 0x1e363f7852f0ede)))) (q (q (q (w 0x1fb632681a70ca1 0x1a7410c80a30f61 0xae415d87ed0ffa 0x1dbc3c682bd057e) (w 0x1dbe28e85590916 0x1ea23c6c39106e5 0x1b1c36786cb07e2 0x25c12847b18d82)) (q (w 0x9b413186210d5a 0xfc43d4854104b2 0x1ffc39747ed8a4a 0x14543f687ef8eaa) (w 0x15023f6c44f0572 0x28c3ffc25104b2 0x1d7c29283f10f5e 0x1eea3d7c5150fda))) (q (q (w 0x1c8429284d908aa 0x1fb639c873d0e6a 0x14543d882b90f5e 0x9423d7c559052e) (w 0x188435688018132 0x150412c826d04c6 0x200e29283f10f52 0x201624b816704ad)) (q (w 0x113c15c88030fdd 0x1ac404487fe8fdf 0x113c15c87f50206 0x34409783f10a4a) (w 0x1fbc3af872b0cce 0x1ebc3d882b90fda 0x131423a8507052e 0x842ac85150ede))))))) (q (q (q (q (q (q (w 0x863eb87e70aaa 0x1b8c28a87a90dbd 0x8436c86e707e2 0x126c252853c8a0f) (w 0x14941f8850705f2 0xbac37386d90a2a 0x1b842aa84c30666 0x141e245851b0042)) (q (w 0x1dbe1c5813d08d1 0x184c36f83fd0f51 0xbdc3b987770936 0xccc17585070daa) (w 0x155428a848b0986 0x1b8437386e30a36 0x1a0a283c0210db2 0xfc43bc47738586))) (q (q (w 0x129c29187f107d2 0x141c23a86df09b2 0x1b6437086e30dce 0xb2432940218042) (w 0x153c35f45078d3e 0xaec34e47778a9a 0x149438b47798572 0x137c3a847af8a46)) (q (w 0x113c38747b189ae 0x14bc38f47d7889a 0x10a23f3c7af0eaa 0x115439047ed81c2) (w 0x4123f7c7d70e22 0x1fd609787f181a2 0xae434080450ca1 0x1a223ffc2bd057e)))) (q (q (q (w 0x1ad2401c69b0a4a 0x1a92403c5250a66 0x2026403871f0a4e 0x1ab23e7c7cf06e9) (w 0x1d52405c5230a4e 0x202e40586b50a62 0x5d42508195049d 0x1134229865a901b)) (q (w 0x1c8422c865c901f 0x6740e74811901e 0x4bc09585fa9027 0xaf415c8680902b) (w 0x20661f88468902f 0x206e35e86c10d9e 0x186421a81430c71 0x119c1f883fd0e1e))) (q (q (w 0x1c9a40ec11d08d2 0x169240fc70f05fa 0x2a408d45a58bbe 0x208e0f581cc9043) (w 0x2096189831b07c9 0x148c413c4a70a85 0x4a404581069053 0x5dc24e482b8592)) (q (w 0x20be15f82d0905b 0xa62418c2b30d6d 0x27c08c48338566 0x1a2404f8114906b) (w 0x11408b48378c9a 0x19fc02286a29073 0x20f615c82d09077 0x194241fc4550cb5))))) (q (q (q (q (w 0x36c35f48418582 0x162c2db484381b2 0xdba422c59b05ba 0xcc4215484785fa) (w 0xffc3d348498882 0x1a2c02286fc8f4f 0x114422d87109097 0x1bfc022868c909b)) (q (w 0x1b6422786d4909f 0x1bec022868890a3 0x1a32427c84f089e 0x1a8a429c689089e) (w 0x194a42ac70d0a4e 0x1a7a42bc2b9058a 0x1c7a42cc6d50a66 0x216e36a86a504c6))) (q (q (w 0xbaa42ec17704ad 0xfc435a485f8882 0x1cf2430c6a90d4a 0x1aa4431c6d904c6) (w 0x1c44292873c90cb 0x81c2c285a690cf 0x1c540b245858b32 0x169e2d682dc8b33)) (q (w 0x16b635e85250d9d 0x21a632c85250cd5 0x21ae32785270cd5 0x21b633384db0cad) (w 0x21be37184db0da5 0x162e0ab858b0b35 0x166e14d8073052d 0xaec32748718342)))) (q (q (q (w 0x21d604b811490e7 0x21e635b887781be 0x21ee22e844f0cb9 0x121443ec48b0a1d) (w 0x2206071811a90ff 0x220e360844f0d79 0x1b5a442c3ab07c5 0x69c0ec48878756)) (q (w 0x222e16386829113 0x2236369869f008a 0x223415e82bb1075 0x223e0d384c6911b) (w 0x224636c82bb0d51 0x1b92449c0450235 0x1b9a44ac6e70a42 0x1cf244bc69f0a4e))) (q (q (w 0x1b9244cc6a90a4e 0x131244dc6d50a56 0x38408a489d88ea 0x228623a8512913f) (w 0x1ca2451c2f706e5 0x22963bb86c90aa2 0x229e32682c50d01 0x229c16582c30ca1)) (q (w 0x20fe41f8658914f 0x20fc22e84590e1d 0x199c26b8664907f 0x22ae0bb84a09153) (w 0x1c9a456c17703bd 0x1902457c7530732 0x1b32458c6c7054a 0x1b4a459c647054a)))))) (q (q (q (q (q (w 0x22de34188b589d2 0x22e632982bd0c99 0x22e415f82cb0d05 0x1c4422986589173) (w 0x114c331487b90f6 0x11b433248bb8e6a 0x11b439b48bd8cd2 0x22fe45e84530e76)) (q (w 0x230633084530e65 0x230e242848b0a19 0xf8a462c2cb03a1 0x23261ff88c78742) (w 0x232e26f84d90ead 0x1b1c33180c90c81 0x233e10a8250919b 0xd241ca48d18132))) (q (q (w 0x234e1b983750636 0x23563ab84e30d2d 0x235426e84d70d29 0x1a241f8869a91ab) (w 0x6e40e184c691af 0x9dc0ad827491b3 0x9de2bd878284eb 0xa1a46dc3f70a81)) (q (w 0x129c27848dd8406 0x23860a1811491bf 0x57c13948e3813e 0x9dc2fc48e582b2) (w 0x1bf436b884b0082 0x1c9a473c451089a 0x1502474c6a702d2 0x80414b48eb87fa)))) (q (q (q (w 0x23be069811491db 0xa62478c37706e5 0x912479c227045a 0x6740e948f58406) (w 0x1bfc22b872091ef 0xc8e191801291f3 0x15fe2c0857f0001 0x13d22c0c3130605)) (q (w 0x99c47548fb8716 0x23f6133824291d7 0x16061ba858106e1 0xb4247fc1b70359) (w 0x804120490183c2 0x241614f82ce9207 0x18a2483c1670485 0x1a6a484c26104c6))) (q (q (w 0x1a0a485c6cf033a 0x1a8a486c67f04c6 0x10a2487c6a908a2 0x114437e491181c6) (w 0x150247cc8f9089a 0x80c145491384ce 0x74a48ac57b0ada 0x98430c491782d2)) (q (w 0x121423c491990a2 0x1bfc22786fa88f3 0x21343f783371237 0x247e13182d2923b) (w 0x248622884530cad 0x248437f845f0cb9 0x248e40883371243 0x24960b3819903bd))))) (q (q (q (q (w 0x15ec493c2a5059d 0x24ae0d381da9253 0x8fa496c1eb09e9 0xe2c27b492f8406) (w 0x114c30e4931894e 0x98c32949338c16 0x1aa4229864e926b 0x24e62b284c2926f)) (q (w 0x217a49dc2030a05 0x24f6212885f887a 0x246a49fc0e10859 0xeac216491b909a) (w 0x15dc48b494181ca 0x1c408a49438af6 0x251e0458240928b 0x26c1f0494984ce))) (q (q (w 0x114c32643e18f4e 0x394214494b8d1a 0x253e17b885e929b 0x254639b84530cc9) (w 0x1cec360819d1229 0x6e40df81da92a7 0x255e0c281da92ab 0x8fa4acc577092d)) (q (w 0xa7c168495b8402 0x257e020814c92bb 0x37c35f844d0d81 0x1134393496181c2) (w 0x177c2de49638e6a 0x2596070872e8b7b 0x150a4b3c3370859 0x241414c4969894a)))) (q (q (q (w 0x1a5c0f4860292d7 0x25be0e281eb12db 0x14fa4b6c76712d9 0x99c37349718a2a) (w 0x8bc1e2808692e7 0xbdc1f2497580f2 0x25e6118827892ef 0x5ea4bdc3a90859)) (q (w 0xbf41ba478b8f16 0x25fe1e082ea92fb 0x26061a7882507c6 0xf8a443c44d110d) (w 0xd2c3f64983862a 0x261e070811a930b 0x262636b844d0db1 0x38432984530db1))) (q (q (w 0x114436c49899312 0x46c329498b8da6 0x26264c486d908a6 0x214436c888707cd) (w 0x9e24c4c98906da 0xd2c214498d82b2 0x26264c4898a931f 0x10b24c5c2990d6d)) (q (w 0x114c32980e1110e 0x1b6422686d71312 0x294329488790a2 0x221e44386d908a6) (w 0x13ca4c4c1690925 0x15dc27b4991894e 0x214644388509327 0x5ea443c04506e9)))))))) (q (q (q (q (q (q (q (w 0x1e2c12b4995830e 0x266608a8073132f 0x14542a0499b8146 0x26224cfc511133b) (w 0x85c12b4989894e 0x268e10b829c9343 0x1a2a422c84502ad 0x11da4d2c68908aa)) (q (w 0x11443464477890a 0xe2c23449a78d0e 0x26ae1d483e29353 0x26b622083350855) (w 0xe8c21483c70a19 0x26c6152883c935f 0xdba4d9c56f059d 0xfcc23249b5866e))) (q (q (w 0x260c1f349b78ada 0x26e601585ec9307 0x16140ab49bb8cfe 0x1d741d4872a8b0b) (w 0x40a4dec54b0aa2 0x263c21649bf8ada 0x23ae29388ea931f 0x270622e808d0205)) (q (w 0x11e24e1c2170a25 0x82c12849c58932 0x2726290857c938f 0x147a4e5c33b0849) (w 0xa62284c22b0a12 0x145429e49cd81c6 0x136c1be8364939f 0x64c18c801493a3)))) (q (q (q (w 0x274e16281028327 0x34420c49d581a2 0x276619584b893af 0x40a4edc02d0209) (w 0x150a4eec2c50192 0x1fe24efc4a707fa 0xe7419c49e1828a 0xbf41f349e385d6)) (q (w 0x279e010851093cb 0x16fa4abc95703bd 0x419685890b56 0x27a61368542865b) (w 0x148c2be49eb8c1a 0x27be26884c293db 0x27a434149f18666 0x4624f4c4a70a46))) (q (q (w 0x27d602089f3828e 0x1f1e34187c70bd5 0x143a4fbc09713e9 0x35408b49f9842e) (w 0x474097864d0082 0x27f606b811693f7 0x14424ffc37d09e1 0x23c1eb4a018402)) (q (w 0x240e48185109407 0x1a02500c5151401 0xb43de4a058532 0x282604a83d6940f) (w 0x40a505c43508c9 0x11a2506c2c9012a 0xdfc2344a0f86f6 0x284e21784649423))))) (q (q (q (q (w 0x18b250ac18502f5 0x4a43064a178246 0x286e17783d69433 0x10d450ec2b30c59) (w 0x288606289c0943f 0x11922dbc5b705b9 0x129c3bd4a17942e 0x1a4c34b877f1447)) (q (w 0x251e1648946944b 0xf9c513c2ed1449 0x1434235851100de 0x237a514c69b0a36) (w 0x1a4c46fc6970efe 0xdbc34d84cb06ee 0x27fa514ca290606 0x1a5c515c4e5094e))) (q (q (w 0x28b6346869b0996 0x1a02517c11d0229 0x129c2484a318f76 0x28a451686868923) (w 0x11ac5124a298d26 0x28ce28d850c945b 0x1cc2144a358976 0x28a651a8a28946f)) (q (w 0x118a51ac13f08c9 0x4e42324a3986ee 0x28f609782ce9477 0x150a51fc3f71225) (w 0x11d45194a4184ce 0xf7a514ca291487 0x1043264a458602 0xc0c1b74a478bd6)))) (q (q (q (w 0x292e26882ea9493 0x13d2514c6911452 0x34420b4a4d86fa 0x2946097864c949f) (w 0x118a529c18d04a9 0x1c41284a5586fa 0x29660ba849c94af 0x126a2d8c5b105b9)) (q (w 0x1e6c2514a5b85fe 0x1a44525479b8936 0x1932514ca29074e 0x4fc2344a5d8206) (w 0x26c50c864c94bf 0x3441454a19814a 0x298e045810294c3 0x101a532c77f0af9))) (q (q (w 0x299e1ef83e70142 0x11a2dac5b505b9 0xdd4203838f013e 0xbb41ef83e706de) (w 0xccc261846b0ef6 0x1a6c34882eb1452 0x11ac4e7850c94d3 0x1a5c34984a70a46)) (q (w 0x289417687a4939f 0x29141f48407139e 0x1a6c253877f14d2 0xb3a3d2c6930d2e) (w 0xcd449e4a698262 0x29241c787c694d7 0x273c5124a498666 0x235c524868705de)))))) (q (q (q (q (q (w 0x1a2434d86970d26 0x1a343488a6b134a 0x1e9634882eb0f4a 0x291a0d9c1b3099d) (w 0x18b24d2c12f0282 0x4e441b864d01a6 0x273e1e5811d025e 0x3440658a1d0d01)) (q (w 0x27ee4fd862c943b 0x10624ebc55113ad 0x2892523c551019a 0x2141e44a2585de) (w 0x29b62a882869493 0x29be40b82170f55 0x1a4a538c12f08c9 0x29c43464a73944a))) (q (q (w 0x9b44ef4a718d06 0x29c432689f70c1a 0x1a343e386830a46 0x1832538c6930d2e) (w 0xf24316808513d2 0x1a1c538842f086a 0x1a5c34688d714e6 0x1e94349850d08d6)) (q (w 0x130a4f4c6890d36 0x28b65168a758672 0x27a63d2851b13d1 0x19343408a1d14d9) (w 0x1a1c53889f7143e 0xa7c3e38a7314de 0x1a5c34684050d06 0x144423582010ace)))) (q (q (q (w 0xfa41e183c10a1a 0x1e94514868913d2 0x289c1ef44058d36 0x1434235869b080a) (w 0x27aa3e3c7a50a36 0x129c3e383e90f4e 0x1a4420286970d06 0x1a6c29187a505ca)) (q (w 0x4e423444058d26 0x1a1c076837d0c5a 0x10a43e485670d06 0x28a434b843d0792) (w 0x1014345868d11ae 0x3b63d2851b0f4a 0x1f242358a250d0d 0x3b41e183c10a1a))) (q (q (w 0x1a6c3d286930d12 0x2912076c4050d16 0xf0451b43c98f92 0x101434580ed148a) (w 0x1f223e3c5110f4a 0x1a2c3d287c7087a 0xf1c1e447c7880a 0x1a2c07687c70786)) (q (w 0x24fa076c7a5080a 0x113434583c9866e 0x3b44d3868d1296 0x1016091810281db) (w 0x4523d2c4c106e9 0xbf41ef47c780de 0x27a652180ec934f 0x1e6c4f5c2ed0ed1))))) (q (q (q (q (w 0xccc34386970d22 0x1a4434689e905d6 0x3b423a84c30652 0x9b416740ed9452) (w 0x27de176836693d3 0x5250fc26105a5 0x122c28f40158312 0x135624484d48a3f)) (q (w 0x1422257c487095d 0x120c28b45098916 0xbd616a82f48a2f 0x67a197c2d7065d) (w 0x120c28c415182a2 0x81e0a98206833f 0x5aa102c1530409 0xb641cd416b829e))) (q (q (w 0x5be0a7816e8737 0xbca0b6c14f02d9 0xb5417842f385aa 0x11c60aa847085e3) (w 0x11ca237c15508dd 0x114c415415582aa 0x1466427887a88e7 0x2752415c09b1191)) (q (w 0x114c3fa484f88b2 0x232629889588feb 0x2072196c2d70659 0x21e428347d78fae) (w 0x203e473880e903b 0x90243cc2c91291 0x113c1eb48e78592 0x256622884689293)))) (q (q (q (w 0x40a4eac45f13b5 0x113420b49db88a6 0x28262998a08944b 0x15f2501c3f31405) (w 0x161c0004a278a66 0x16262c480008b0f 0x55a000c5830001 0x16540ab45838b26)) (q (w 0x55e2cb81568b27 0xb722cac5af05b9 0x174c27542dd8b66 0x14d62ee853489d7) (w 0x17222a9c5e30aa5 0x177c2dc45978bbe 0x16762ef859c8b5f 0x164a2d1c5df0b45))) (q (q (w 0x17842ca45938bc2 0x16ce2ed85ca8b2b 0x55a000c5db0001 0x176c2d841578bb6) (w 0xb762ea82dc8b63 0x161a2c8c5c70b21 0x171c2da45878b8e 0x16862d585a08b6b)) (q (w 0x11c22c4c5ab0b11 0xb6c237447185b6 0x55616d815488df 0x11ba238c47d08e1) (w 0x11f40aa446f88fa 0x11ee242847a82ab 0x146223ec3bf0a11 0x149c3e24509909a))))))) (q (q (q (q (q (q (w 0x16ae22e8a0c8a33 0x27422dcc2c50fe9 0x11644eb45c788a2 0x172e09689d48b93) (w 0x277a2e9c45d1411 0x14cc50145d58a46 0x1776441881a8bb7 0xfb61fa83ed0b69)) (q (w 0x15f21fac2ed06dd 0x15342be45df89be 0x178e19584148bc3 0x6aa3e2c071132d) (w 0x1fd614e82990372 0x161c2d4481b80ea 0x274604783d4909b 0x144a4ebc0cb0b55))) (q (q (w 0x239a4efc50f077e 0x13842f04a03812a 0x283646a857c9413 0x28a646a85e10d29) (w 0x1622521c0d50531 0x15f2049c1070126 0x59c2504a6d8a4e 0x29c6136854094df)) (q (w 0x2702539c38106c9 0x28c12849c1824e 0x151253cc21914ef 0x2540834a7b8402) (w 0x29fe2a7857c94fb 0x15f2540c0cd082d 0x132c2784a838a92 0x2a1e26d857c950b)))) (q (q (q (w 0xf92544c79b0d25 0x15244e44a8b8112 0x2a3613688269393 0x15f2547c39707a5) (w 0xbbc5444a918a8e 0xb4a544c69105da 0x135c2be4a9384b2 0x2a5e0368428952b)) (q (w 0x152c2be4a9987c6 0x138419583629537 0x2a7e09d82d2953b 0x41a550ca870d2d) (w 0x3142144aa3811a 0x2a9e06285aa954b 0xb42554c39707c5 0x1dc3e24aab854a))) (q (q (w 0x14842a48a868f8b 0x2abe3488164955b 0xbd2558ca550d2d 0x2ab434d42f58012) (w 0x2ace04f83e2955b 0x2ad6223844905d5 0x292255bc46b0a05 0xbd2524c51b073e)) (q (w 0x16541b283630b76 0x183217ac3fb08c2 0x1c41ef4595939e 0x165255cc3e50b77) (w 0x2ab434b4595827e 0x119c4e78682955b 0x183446b869706fa 0xf924e7c69b07fa))))) (q (q (q (q (w 0x9bc1284abb813e 0x273e4e78a54957b 0x1a5a2cac5950d05 0x11d426149cf939e) (w 0xca41958695157f 0x1a14347869305ea 0xbd61f884310866 0x1a5c17a84611509)) (q (w 0x15c429185370d32 0x273c556869b1542 0x150c111851685eb 0x146c1cf850c8447) (w 0x88e111853c939f 0x1282542c0a107c9 0x14742874aad85f6 0x11a2561c20d1583))) (q (q (w 0x2b1634b837d0b2a 0x299a563c11d08d1 0x2b144014ac98a0a 0xbd617a8ac59542) (w 0xd8c00d80050b11 0xd3419d4acb86ce 0x2b3e4a28428959b 0x10ea568c1390d05)) (q (w 0xcba21dc5b10b8a 0x17161b383630036 0x13c427b83470365 0xea454c41b3894e) (w 0x2b4e1768a8e9533 0xf7a56ac2fb07bd 0x3b417d87a10642 0x1a6405089aa95af)))) (q (q (q (w 0x2a8429385210cfe 0xfa446b83fd0c1a 0x1a6c17a868b158a 0x1934091846885eb) (w 0x10a406e80e30c5a 0x29bc28c4aa1885e 0x15042a184fd094a 0x118a486c67f121a)) (q (w 0xdf42a586811542 0x6e45574a6f8d2e 0xa6414e880d045a 0x2b1603a807711a2) (w 0x2b1434185691219 0x1a642a586810d36 0x15a453783970fba 0xbd434c868911ae))) (q (q (w 0x1f7452f860c8fbb 0x235c34b837d0d06 0x118c5478aa08fbb 0x1a4c177869706fa) (w 0x235c34485690fba 0xbd434c854b0d02 0x2436115851e8fbb 0x144a52fc21b0a25)) (q (w 0xebc23a8a6f946e 0xc5c24e4aa18fba 0x155c2864ac58946 0x27fc34b4ad988ea) (w 0x2afc3d084cb094a 0x2a8456c841d15a6 0x1a2417a85690ad6 0x11a2550c7dd11ae)))))) (q (q (q (q (q (w 0x48c34b8ad386fa 0x374071862d0c9a 0x1a542a786810852 0xa7415881aa95b3) (w 0x2a8446b8ad895b7 0x1f763ee83af05ea 0x2a8628885630531 0x2ac256cc259059d)) (q (w 0x235c3ee8add885e 0xca43b486968fbb 0x1f7434982ef084a 0x37414c4adf8d12) (w 0x235c56e8ade95c3 0x1f7434982ef151e 0x235c34482f50ad2 0x14342aa8a748fbb))) (q (q (w 0x2b7e07682df08ea 0xbbc1e9840b08c5 0x1a5c1be8adf0d26 0x152434c856906b2) (w 0x2b7e345854d0d2a 0x143a571c56907a5 0x29d42aa8ae580ee 0xd6423a8a8905be)) (q (w 0x153434a85490d32 0x1a2c56f839715c6 0xbd434488d70fba 0x2a2417786929513) (w 0xbd456f839715c6 0x1f763ee88d70d12 0x11d455f834b14e9 0x2b7e1d5894c9513)))) (q (q (q (w 0xbd434c854b0d02 0x1b41f34ae38fba 0x153c34a80ed062a 0x25641be869695cf) (w 0x38c316864d0246 0xfa4573868101ba 0x2b8c1d48a990852 0x1012571c7dd05ea)) (q (w 0x22404f864d0192 0xfa41fe83e30c1a 0x18b434b837d08c6 0x152c34c83a9088a) (w 0x1a441f04405885e 0x10b4194876895cf 0x183457382ed01ca 0x2ac634b8ab107fa))) (q (q (w 0x119c08e8123106d 0x107c56e83fd0c1a 0x18b434b837d1562 0x10bc1e58441088a) (w 0x1f7457184050d02 0x1752202c69b05ea 0x10c40d9483784ce 0x132c5164ab188c6)) (q (w 0xfa41ef82ed1456 0x1a4c34b837d1562 0x3b456b82df060e 0x1a2c1ac86850d1e) (w 0x1f741d686990d2a 0x1a642a6869b0ad6 0xbd4202868b0a92 0x1474108850e85eb))))) (q (q (q (q (w 0xc1e03e80788423 0x942202c0750855 0x1dc40d47dd80e6 0x28b617d8ab89037) (w 0x1a32558c3290855 0xcec21542f585ea 0x93a4e5c9cb00ea 0x9642a14add842e)) (q (w 0x2b9e195836495c7 0x10fe221843f05d5 0x169a221c37d08cd 0x2b3a2dec5c50b7a) (w 0x12722e2c0d7028a 0x9c4fb4acf82f2 0x1f32574c11b07ca 0x2a942d547cd8776))) (q (q (w 0x1db2575c397154b 0x10923b6c3c1069e 0x36c2144aed880a 0x27be19a89ee95df) (w 0x95a578c02500b9 0x3c0604af3842a 0xad415b8aae95eb 0x2240548a5c95ef)) (q (w 0x2be61d7851294bb 0xbaa57dc08913b5 0x85c14c4afd869e 0x2b96572850c95ff) (w 0x2c060aa85970b05 0x45a1fac32907e9 0x1052581c041028a 0x126a1fac3d307ea)))) (q (q (q (w 0x286408c441585fa 0x4f432685eb0082 0xf4a50cc11d0252 0xeec3e44b058732) (w 0x183450c8464960f 0x2c261988aec9433 0x6a2585c33305d5 0xefc3e44b0d837a)) (q (w 0xfcc4e843c7878e 0x177e2a385de93a3 0x31c0494b0f8d2a 0x15245324093820a) (w 0x2c4e21f842a9623 0x211c19987a71431 0xfa417a86870d22 0xf4c00582f29433))) (q (q (w 0xe641fa400b87aa 0xbf403883e485e7 0x1dfc4e443f5934e 0x2c5e17b8ab8962b) (w 0xfd2583c3c1160d 0x286617a86871432 0x183258cc47d0acd 0xfa41fe83e50136)) (q (w 0xbf450c837708c6 0x1a6c34682f50d0e 0x1a2c34d8b151433 0xeac3e44b1b8d32) (w 0x6f44a081a8963b 0x11e419b84c30992 0xbd43438b1b1432 0x14842a482f29433))))))))) (q (q (q (q (q (q (q (q (w 0x1932179c2f50d0e 0x2bb4020843f142e 0x1a44231838b0bd6 0x285e17a868706e2) (w 0x101619b84050f91 0xdbc17c8a170d2d 0x1a64179868b066e 0x28e434482f50d0e)) (q (w 0x394547842c85e7 0x14841b781a905da 0x13240de86890d32 0x237a50bc3370986) (w 0x130c2658a1706ee 0x11e458a868b066e 0x286446b82f30d26 0x1a6434682f50d0e))) (q (q (w 0x148450642f38d36 0x1e246fc6950a8e 0xdac212407f80fe 0xbcc46f869a942f) (w 0xb8422542f38d32 0x7c40fa858a91bf 0x28e619483709433 0x1a0a076c2f701d9)) (q (w 0xd2c4bf4a5194a2 0x2c56536867e951f 0x119256bc3ad15ad 0x2b922cac68d0b2a) (w 0x2c6e25884750042 0x200c51482f50d0e 0x18b42228aee963f 0x1041d7864d0246)))) (q (q (q (w 0xe8c51b85109643 0x217c175851b1647 0xdcc1b882f90662 0xddc1c585eb1642) (w 0x2c7c345846508c6 0xbd434386910b2a 0x165617986970d1a 0x27ee341813913f5)) (q (w 0x118c1c585eb1462 0x1dfc17a868708ca 0x28c634b86930a46 0x1a0419b8a7f0d29) (w 0x17ac59089fb06e2 0x119423183770716 0x1dfc34b82f50d0e 0x28c434586930a46))) (q (q (w 0xbcc346869b0b2a 0x27ee55484168b2b 0x28c61d680a707c5 0x10b2076c0ed07bd) (w 0x2a12554c3af01ca 0x149c349867f05fa 0x2b5c5144a858a46 0x2a1417e87630d16)) (q (w 0xfa446b83fd0c1a 0x1df258fc2f50d0e 0xeb4076477d8666 0xbc2076c2f50d0e) (w 0x15f2178c493001a 0x2a161fe860d150a 0xbd434383e911ae 0x2a6258fcb1f0efe))))) (q (q (q (q (w 0x253e3488763129e 0x253c345854d163d 0x1a6c46b80ed0d2a 0xbd4343859507d2) (w 0xdba076c2f30d1a 0x141420a42f38666 0xeb41f14505934e 0x253e19e88468b2b)) (q (w 0x2c7e16f82e50805 0x1442590c095109d 0x86c14e4b258a2a 0x2ca61008502964f) (w 0x31450e80d11409 0xf9c1b68426940b 0x3b42178404943b 0x2bba595c2f50d0e))) (q (q (w 0x148434d4b2d875e 0x8545024b2f8d32 0x1fc423986810cfe 0x1c44d34473820a) (w 0x1e9c239860c940b 0x10419980270c9a 0x17ac42383f506e6 0x1a4423489a906ee)) (q (w 0x1a1c34482fd0d2e 0x2834346868b05ea 0x1a2c59786990a92 0x1d403689e488e7) (w 0x1a642398b109663 0xfd2239c68b165e 0xfec0d94b1187d2 0x2c4453241b388c2)))) (q (q (q (w 0x1a2c59786990a92 0x1a2423982f50d0e 0x126c190879a88e7 0x169c2d7800a965f) (w 0x14ac17a86850d1e 0xe1c2344b338732 0x123421884331666 0x1a6434584730d2e)) (q (w 0x1524532868d01da 0x1a2c34c84730a56 0x1a3423983cb11ae 0x3b42178b1c88e7) (w 0x5e2532c2f50d0e 0x10a44f280c514ba 0x1054251818b0756 0x10bc17e8a6508f6))) (q (q (w 0xbd4343847301da 0x11ce595847294bb 0x31408280e10c99 0x14ac5064a65804e) (w 0x1a542a38a5d0d12 0x2c3a506c69908e6 0x2834349852908e6 0xd4417544738d32)) (q (w 0x16d42eb8222941b 0x29763f1894e8447 0x6ca178c2f10ef5 0xd3442341b38bc2) (w 0x203457b856706a2 0xb943cd8a670a16 0x297417e869105be 0x1a2c21a862d085e)))))) (q (q (q (q (q (w 0x11cc56b868d01da 0x1e6a2f0c2f50d0e 0xc74282477b9592 0x1dec16f894f0636) (w 0xbf434885e10a36 0xbd4343847315ae 0x153446a869b162a 0x1a2c2398ad70d2a)) (q (w 0x14141f48a848a0b 0x2b5c34a88d50a9a 0x11cc34682f50d0e 0x28a2282c69b0d16) (w 0x1a1c28288031636 0x1416345847305ea 0x178623483870445 0x178429184310365))) (q (q (w 0x1a4c3bf8523094e 0x10c434d86970a0a 0x1a14347868b0866 0x11cc27c80ed0d1a) (w 0x2cc423b87da8367 0x10bc1d484290f92 0x1a1c0d9847301da 0x2994214450585ea)) (q (w 0xbac17c8373075e 0x3b421786911612 0xbd434381b308e6 0x1a3e28d87e30bc3) (w 0x3b42178b230bc1 0x1a343f181b308e6 0x235c239868d0d1e 0x29ba282c5050d1a)))) (q (q (q (w 0x10bc5958477075e 0x14140d9847301da 0x11ce1cc83d48367 0x44a282c7a71575) (w 0x50434145e181a6 0x278432645eb8bd6 0x18b434189a5025e 0x1a340d980ed086a)) (q (w 0x6cc2f582f50d0e 0x294217ac68d0d16 0xbd4568862d0b8a 0x1a34076842f0366) (w 0x3b60d9868d0bd6 0xa620d9c7e70af9 0x28c08a42f58436 0x17ae17b87628b8b))) (q (q (w 0x13da347c4350831 0x27408c469386fa 0x1dee23584928d2b 0x1e6a3f1c0410231) (w 0x113c232480388ea 0x193c04b860e901b 0x10a246bc12f027e 0xdf4358494f9426)) (q (w 0x183c1f989a588d2 0x243c05280970d4a 0x278646b80410d46 0x17b2514c54d0d5d) (w 0x284c2154a519352 0x202417e880a94bb 0xe5c559886094cb 0x105e06683e9082e))))) (q (q (q (q (w 0x18bc32788d711dd 0x235e08e8139025e 0x50c533c0d310e9 0x2a160cc81ce94df) (w 0x2aee19b83af0859 0xf2c43089a90d61 0x2b2635488d7089e 0x116c15e88070af9)) (q (w 0x37c353869d0aa2 0xfcc2344ad181c2 0xdf408a81470c1e 0x1ac422d88d713c2) (w 0x17b402086a315a2 0x1ac24f0c6a91592 0x27864f08ac989ba 0x1ac2568c8d708d1))) (q (q (w 0xe2c5684ad789b6 0x218422d86b10d52 0xfc2f6883b0796 0x1aa24f0c9e10cfe) (w 0x137441d4ad19352 0x278434f4af789b6 0x2bde57b86b093c3 0x4dc08a80d30c5d)) (q (w 0xdb42164b0f823a 0x1ad258ac3ab07ce 0x243c5694b1b84da 0xc5442f490f8d46) (w 0xeac50e83e307ce 0x26a422686a701c2 0x235c48780410bda 0x29435586b10d3e)))) (q (q (q (w 0x15f2487c9e10d4a 0xfd43568529111a 0x71457b804b06b2 0xeac3538549089a) (w 0xfa41f183ad0d66 0x243c4f086a5014a 0x2bde1fe86b4943b 0x45450e81470c1e)) (q (w 0x243c1f483e300ea 0x1aa44f086a5014a 0x287621a8466921f 0x11441f183e908d1) (w 0x2c8e0d3829c963b 0x11a2595c4511439 0x18bc537860f15ee 0x2c741d586a71656))) (q (q (w 0x20ec228837f161e 0x19fc052803f0bda 0x1aa44f086a5121e 0x278621a86a8921f) (w 0xfa41f983e30d49 0x1a9c22689e11476 0x1a7c35480e100ea 0x51431781470c1e)) (q (w 0x17b4487806d0232 0x113407086a695ef 0x154420b8464961f 0x534353869d13c2) (w 0x34c07080df0c5e 0x105e5878af7009e 0x1fe2406c3f31019 0x105e354890f082e))))))) (q (q (q (q (q (q (w 0x34c31781350d3d 0x1a9220bcaf7082e 0x11a24f0c44f014a 0x252257bc3f3089e) (w 0x183c35283f314ca 0x46c0448097014a 0xdcc17686a9082e 0x2b1c08b4b0f921e)) (q (w 0xddc354890f082e 0xfcc3524ac7961e 0x2c3e04b80a50c1e 0x243c20b811b158e) (w 0x278408d4ac78d52 0x2786354890f082e 0x4744d24ac7958e 0x2b1c35189e1022e))) (q (q (w 0x105c08d86a9161e 0x24040ed49a5921e 0x2b1e0f582d093c3 0x2c3e0f181e70b05) (w 0x2a6a595c4351475 0xccc3c24b338a52 0xa6c114829c8f0b 0x2cde3558164966b)) (q (w 0x162a59cc37f0bd9 0x37414d4b3b84d6 0x10c46b8a50967b 0x137433f87cf0d3e) (w 0x15dc1f486ab0d62 0x2b5c351831505c2 0xeb44f248d78d52 0x1abc26b86b094a3)))) (q (q (q (w 0xf0c1dd850c967f 0x15dc1f48ad09683 0x4b43544ad18d62 0x2b464d2864f15a2) (w 0x17b40218ac90cfd 0x1a8a564c37315a2 0x2b265648ad195ae 0x2b5e2bc80d10b95)) (q (w 0xa6a3d9c7b30d3d 0x11d45a04b43834e 0xfa43d986a8968b 0x26943278ac906ee) (w 0x38404b811a8f67 0x2c1658286b29593 0x2d1e4ab817d03bd 0x100a5a4c4f91389))) (q (q (w 0xfa446b8b05168a 0x136435682fd0d4a 0x15c43d982ed0d62 0x2c1c2014b058aee) (w 0x100e46b8b050d4e 0x1ecc20183db14d5 0x2c143538b0705d6 0x77a201c6ab11ae)) (q (w 0x2cfa3d9c1dd11fe 0x5cc24e44038806 0x23fe4d2864e91af 0xdca201c40315a1) (w 0xd2419e4a6b808a 0x13141a68338960b 0x36407b4b4b8992 0x19c07e4b4d8566))))) (q (q (q (q (w 0x15d42a04b4f81f2 0x2d4e0b981d896a3 0x2ce25aaca850539 0x20ee33f883b007e) (w 0x1062239c52b08e5 0x11640824b398656 0x175c28b4b578196 0x1b42164b598442)) (q (w 0xcc442f8aec96b7 0x1b41f382f71182 0x204443d89210756 0x252c0b381de96bb) (w 0x24544a988c90332 0x14441b6873b117e 0x2c1c1e18aed12a2 0x1b045ae82eb0782))) (q (q (w 0x1cc07280c51182 0xbb459888bb07c6 0xeac03683e705ee 0x24dc43d89211022) (w 0x5a43d9894a92a7 0xbb41b688c902ce 0x248443d806d07ce 0x254423688110846)) (q (w 0x1942464c27b1246 0x108c21088c9129a 0x23aa210c4531022 0x1084334850d0a2a) (w 0x108c491848d08ee 0xcc43d389330cd6 0x230443d88111242 0x2cc4331442188a6)))) (q (q (q (w 0x114c490887b0842 0xf9c4c08a168843 0xbac1ce8b5b1193 0x230443d89211022) (w 0xf7c3b68a9692a3 0x2484464895106d6 0x21ec46082eb073a 0x24841c783911022)) (q (w 0x109e03684269193 0x24f225ac19d0969 0x23041d5836f05ee 0x21ec46489211022) (w 0x254642f84289193 0xbac50bc3c10851 0x2d6e053887a952f 0x21444a5813f0fd1))) (q (q (w 0x24dc13387cf0086 0x1004499866b16b6 0x23042bd83df07ce 0xbdc17086670cba) (w 0x24da4a5c87b1242 0xeac4a54b5d96b6 0x2d724a5c81110f6 0x21ec1ef83e70842)) (q (w 0x273c45f849096bb 0x15cc2bb848d08ee 0xbf43314b5f90f6 0x2d74176866b16be) (w 0xbac42f839d0852 0x197443d88c11296 0x204446483311246 0x2042464c6671242)))))) (q (q (q (q (q (w 0xdbc213c76d084e 0x26d43b683de9297 0x1b41f14b5d8f92 0x1094214842116bf) (w 0x1ed2210c81110f6 0x199c33588510716 0x23242f4865d0aee 0x2d862ab85109193)) (q (w 0xc8420a847b00de 0x2d6c49b842110be 0x23044f289a716ba 0x232433182fd0cba) (w 0xeac408887b1242 0x128a210c81110f6 0x240c23d48c9920e 0x24cc39e82671192))) (q (q (w 0x15cc2bd83ff0786 0x2d6c49b808916ba 0x108422982fd134e 0x21ec4f288c11022) (w 0x244c39e49039242 0xfa42b985110a2a 0x24cc0378b5b126e 0x108422989a70136)) (q (w 0x241e490887b13ca 0xbac1988427108d 0x241c23d849b0642 0x27944d38b5d1206) (w 0x248443d88c105fa 0x252c1f344279022 0x2304490887b07be 0x25342af82989207)))) (q (q (q (w 0x90410186c1120f 0x15ec39d806d00de 0x1cf413380890ae6 0x24cc1f38b5b126e) (w 0x248448183310f4e 0x230443d83df1022 0x11dc3db842108a6 0x21ec4608b5d07ce)) (q (w 0x240e21388111242 0x2304489c3311279 0x21ec490890305ee 0x2d7c4bd49339022) (w 0xbac4088923160e 0x248448182f71266 0xf8a49bc8c110f6 0x2d044ef894b80de))) (q (q (w 0x24cc175893708ee 0x240c17b84271182 0xf8a499c87b1242 0x24de0378073142e) (w 0x240c17b88c110bd 0x285e43d88111242 0x20162b985771009 0x254a5adc19d0971)) (q (w 0x285c214806d100a 0x114c1768811126e 0x22ec49988bf0842 0x108643d8903084e) (w 0x248c5838b5f0859 0x248443d88110842 0x109e17688048843 0xbdc210891305d5))))) (q (q (q (q (w 0x204449088c11206 0x21ec40883ab10f6 0x23e41d5893e8843 0x10840e28509008a) (w 0xc544c28a96900b 0x38405283e307ce 0x23e40e285090756 0x20143998421008a)) (q (w 0x20460528986900b 0x7740f089b110a1 0x204448d487b823a 0x22ee210880511f2) (w 0x15ec45fc261059d 0x240e13082409183 0x187408e88c110a1 0x1b04071811b012e))) (q (q (w 0x2692489c421100a 0x38c08d89130146 0x244e21086c1100a 0x27c35488c10c39) (w 0x230608e84210152 0x2304490c9610235 0x214440289130fde 0x248421048c18842)) (q (w 0x244e2108805014a 0x46c490c06f0531 0x244c3f780e31247 0x201421088c1053e) (w 0x258408b48c18d82 0x230640288c10842 0x10b421583bd15f9 0x1cea499c3131227)))) (q (q (q (w 0xb844a848f591ea 0x24de03680710e66 0x5f44a9c1590359 0x10a24c2c7b3168e) (w 0x126c23d8a1796c2 0xdcc49b82eb063a 0x1b4038806f0e66 0x29448e89850662)) (q (w 0x22ec460827b0146 0x23d218ec421100a 0xbe424c82eb135e 0x1ecc0b38985063a) (w 0x15cc2bd891d0662 0x1aa405280890e66 0x230413d806d0146 0x10b440284211176))) (q (q (w 0x10844c3806d00e2 0xeb43ed431d900a 0x1fbc210811b08ee 0xf9a3edc805063a) (w 0x11b40398075084e 0x258c4c287db0e76 0x46c460827b1662 0xc743f787370842)) (q (w 0xdca213c8051176 0x23d644387db960a 0x187439c8a8d0e79 0xf8c1f480b710a2) (w 0x1d44b18b4704a2 0x22ec2b98b3100e6 0x46408d831d0fde 0xf9249bc8050842)))))))) (q (q (q (q (q (q (q (w 0x1ce23e6c3730f9a 0x1cf42b98851151a 0x261e1f4882b0c3a 0x21440fb878f1325) (w 0xbac39c87850bf6 0x258c2138377130e 0xf9c17b83e31662 0x108408d873300ea)) (q (w 0xc743f788bb100a 0x5402e814c930f 0xdc419987a7004a 0xf9c1f182f7130e) (w 0x34c03a81d50346 0x109c08c811b126e 0x201445d831d0fde 0x18f200ac4210e66))) (q (q (w 0x46400a80d310f6 0x230440284210236 0x108418e87ef014a 0x1764088420802b) (w 0x29444f431d91f2 0x246c47c8421084f 0xf8c18a8300900b 0xea428948bb87ce)) (q (w 0x114402e86fa9183 0x17647c8015089e 0xf9c1f1831512a1 0x43408783ab126f) (w 0x1bec381842100ba 0x23e400a844f08a2 0x384210405d900a 0x2a5a4c9c8f9130f)))) (q (q (q (w 0x5dc12a4a97931e 0x2c16051811a95fb 0x2d76210805d008a 0x11ec4c282f91191) (w 0x10a42af83370532 0x15ec48c8951085a 0x2d7435280890ae6 0x25c038806f0e2a)) (q (w 0x108402e80450236 0x91248cc015089e 0x155c2144b5d82ce 0x1c450b891896c3) (w 0x174022811b00de 0x17402288110842 0x246621080e10842 0x186c5b1ca8d0e55))) (q (q (w 0x94405b885112ca 0x258c0398573168e 0x1d41f183e91662 0x2464227870f0232) (w 0x11408d8015089a 0x2bc24b1c42100ba 0x9e40a682e502be 0x5c405b8193080e)) (q (w 0x2454396419384a2 0x26142608513122b 0x6640ea81930d4e 0x31408c887b12c6) (w 0x2cc403980df0d7e 0xbdc1b580d30c76 0x46c03a83e307ce 0x1c3c210805d008a))))) (q (q (q (q (w 0x54227844d1232 0x15cc5b188508327 0xfa40c98887103e 0x11408d807507c6) (w 0x113c387842100ba 0x246400a844d0c36 0x1afc062891483ab 0x261425889e701be)) (q (w 0xbf406f80450d4e 0xdae03a8073110e 0x94405b81d512c9 0xf8c4b1819906d6) (w 0x46c08c807300ea 0x10840c9870f008a 0x542268919089e 0x246438780a500ba))) (q (q (w 0x108400a844f089a 0x2945988114802b 0x1763f788f90842 0x126c251818b02f1) (w 0x2acc03a811282f3 0x17e430d8041013e 0x1cba0c9c141027e 0x29408c41d584c6)) (q (w 0x1f8a407c80f06d7 0x5040c985f907ba 0x4fc30d4193901e 0x203e04f880f103f) (w 0x203c08a807507cd 0x23e421081d50326 0x26620c9c7210fde 0x1fbc00a84210152)))) (q (q (q (w 0x64c428405d80ba 0x26c202ec05d0d4e 0x18f40f48193826a 0x1044b080d30bf6) (w 0x10840528119022a 0x113434687ef11f2 0x176428801500ba 0xc1a0eac07d0179)) (q (w 0xca425c480f875a 0x3842e2842090f7 0x2a7a443c05d0842 0x45404b861d04c2) (w 0x7a444386a90af6 0x1a3421080410bf6 0x221e2108117002a 0x221e443898700b9))) (q (q (w 0x264c48ac0a50229 0x221e21088871236 0x24662648b0d0985 0x1862443c8870db1) (w 0x4442e24963814a 0x1e0c2fb41118842 0x4fc13080a50a12 0x221c227857b10a2)) (q (w 0x201408889a50082 0x25c4b141118842 0x1084443844f0222 0x142642d82d28223) (w 0xcdc402c8130e31 0x108444f805c910f 0xbb424b41118222 0xdd44998370913f)))))) (q (q (q (q (q (w 0x258e17d82ea9267 0x108408880e1022d 0xbf40bc405d80ba 0x1a340f586d88223) (w 0x21944944985802a 0x265c08e863d10a2 0x174210810b002a 0x1cbc1318928930f)) (q (w 0x113402e811d10a2 0x261c226863b0d4e 0x25840698073132e 0x42c00a80e11662) (w 0x13ca085c05d0842 0x168c2c14929894a 0x25860f58a1e8b47 0x17e21cac34f0729))) (q (q (w 0x1a2a4c3c5fb089a 0x10824c9c68d089a 0x15ec4b04999814a 0x10844cc811a943f) (w 0x105439f410b8216 0x264a20ac485090e 0x1f344f24993802a 0x1f3a3e6c2fd12fa)) (q (w 0x1caa1ddc3bb07b6 0x1cba4ccc739089a 0x218e1318863089a 0x124a54fc1690929) (w 0xbf42504af188da 0x1c0c2288732961b 0xc8418b83e496c7 0x4742bd8aaa96cb)))) (q (q (q (w 0x42c18e4b6780ba 0x43c1d588ba8217 0x23e4085805d0842 0xf8c17d8a96863b) (w 0x2da61d58a9787ce 0x73a5b5c2fb07c9 0x2da418e4b6d83d6 0x43c08688f916c6)) (q (w 0xc7602e84210216 0x9da47cca85098d 0x264c02e811d10c6 0x42c18e8041130e) (w 0x9643f448638842 0x2664431890f04aa 0x15ec4288b151326 0x174087810d023a))) (q (q (w 0x218e210810b063a 0x261c4c981ed1331 0xc74210810b0082 0x9c2bb857b03a2) (w 0x42c4c9886302ce 0x434087831d162a 0x42e02e84210216 0xc76085801510a5)) (q (w 0x214e07080710235 0x218e2bb857b110d 0x221e06b84450855 0x218c44381930c71) (w 0x246c210888310a2 0x7b4227810b0fde 0x28c2844863863a 0x17408e857b10a2))))) (q (q (q (q (w 0x38c08d831d03da 0x218c08587ef0842 0x9dc4284863889e 0x10b403b825104b2) (w 0x85435e4277823a 0x73c0b3819d04ae 0x9dc19b871903a2 0x4340f685770af6)) (q (w 0xdb42514277821e 0x2c9c03b847b085a 0x5a40cc8717053a 0x15ec0e881cf02ce) (w 0x243e0f6844f0aee 0x2474216807716a9 0x4342bb857b121e 0x218c0f682770d4a))) (q (q (w 0x17448d87ef063a 0x243e085844f0842 0xe5c1d7893b0e39 0x247448c842d08d6) (w 0x1fbc00a856d0ae6 0x220c402810b1106 0x43413b86a5121e 0x15dc2bd81ed10c6)) (q (w 0x1fbc48d805d0842 0x436227831d0216 0x7b618e81eb16cd 0x9de48d891d1265) (w 0x46c50f80a30d49 0x18e40f686bd01c6 0x51c0a288510c32 0x108408685f70082)))) (q (q (q (w 0x1fbc48d805d023a 0x436227831d0216 0x4742bd895d1241 0x17442880e30236) (w 0x1fbc210810d004e 0x7ac42841ed8216 0x35c4d88638900b 0x7b444187ef023a)) (q (w 0x17418e844f100a 0x218e428810b0842 0x9de08582770fdd 0x214402e811d1079) (w 0x2c144b086a4921f 0xa9431c81430c32 0x220c4288863121e 0x434013880503da))) (q (q (w 0x474210857b089e 0x43618e810b00ba 0x15ec169826d0e79 0x4344c2805d023a) (w 0xa9431e81430c3a 0x2144086805d0842 0x4344c2883c83db 0x21440f6805d023a)) (q (w 0x7b6037824e80bb 0x9dc0d5480584aa 0x6640dc81cf004e 0x15ec10a8299053a) (w 0x1ccc18e80150aee 0x1084071810d130a 0x42c3f7805d1106 0x250c0bc873490a3))))))) (q (q (q (q (q (q (w 0x10b419b836d08f6 0xa6c10d80770332 0x38c18e80150532 0x1aa43f7805d1106) (w 0x108448d802710a2 0x10a2428c10d0216 0x220c07180770abe 0x42c21087ef00ba)) (q (w 0x15ec0138b5510a2 0x4344c2831d0aee 0x174441842101c6 0x2b6a18ec10b0fde) (w 0x9dc00a806f01c6 0xc7408d810d0e66 0x108402e888301c6 0x46c490810b0fde))) (q (q (w 0x17444180e3063a 0x5608587ef0842 0x42c38d844f0e71 0x5a439a4015802a) (w 0x42e038851080bb 0x43617583a312a1 0x23f213bc0270235 0x7a4168431d811e)) (q (w 0x15162a282ce8843 0x15de262834d0991 0x1a7a3f7c2ef06cd 0x41a428c7ab1116) (w 0x1743544863807a 0x220e0f588c480bb 0x222e04a853307a9 0x1b64329812d0be1)))) (q (q (q (w 0x243e29989d091fb 0x191248dc4db13fd 0x247636586670192 0x250e369803d0ca5) (w 0x26162bd856f0d1d 0x193a4c3c0e30539 0x38443a48419082 0x264e1cc8a2490eb)) (q (w 0x266616482c50d39 0x21024c2c32b1309 0x21c40b249999332 0xafc43949d18cc2) (w 0xac40b245078a0e 0x9c413788b913a2 0x198428388570ca2 0x27fe330816490e7))) (q (q (w 0x1b7450fc1a102c9 0x9bc138859b16ab 0x141c42b86b71172 0x5925b1c873057e) (w 0xac45b14b678dba 0xafc5b388570d6e 0x141c137827110e6 0x5f60be81d890e7)) (q (w 0x25c5b1c0df0235 0x2acc05b811896df 0x1b64066898496e3 0x5ea4c2c1430c66) (w 0x8b44c54b73808a 0x1a7c13982c1044e 0xa740dc82989317 0x89c123827296eb))))) (q (q (q (q (w 0xb0c35b4b77830e 0x2de60bb868301be 0xb045bdc0df0d6d 0x119a5bccb790d3e) (w 0xdfc5734b7d86fe 0x2dfe2bd857915cf 0xbfa3b9c7730d6d 0x37c08a4b81958a)) (q (w 0x2e165bf86d69707 0x2e1e12b80730b89 0x2e2636f82ef0da9 0x1a7a5c5c4750939) (w 0x1adc5b382c104de 0x69c0d1818d171b 0x1dea5c7c1df03ba 0x70437184c5094e))) (q (q (w 0x69c0d18b8c8383 0x2e461168296971b 0xb0435b8b7704e6 0x2e3c0c38b8d0d3e) (w 0x1b9c0e086de96ef 0x2ddc137817716ce 0x59c0c38b8d03b6 0x7062bc8575171e)) (q (w 0x1b4c2bd857914e5 0x131c3718a738652 0x9c45b38b8d09a6 0x17c4022802704de) (w 0x70643981c1007e 0x2dde0c6818703b1 0x166c11682b116ce 0x1a7c16086b7034e)))) (q (q (q (w 0xca434741c18382 0x1b5c31984c70db2 0xa6c06280e301aa 0x2d9c0d284d30562) (w 0xb0c13782710d6e 0x15bc0e0868310a2 0x1fca0e0c8730af6 0x2d9c1588873042a)) (q (w 0x2bc2347c26f04e2 0x2bc625385790aea 0x2bc437289710a1d 0x5dc36f8477094e) (w 0x9642ba825702ce 0x21cc04e81c10dc2 0x1b8c16186830dce 0x29cc21686d692e3))) (q (q (w 0xfc36985f1130a 0x1ecc08a8027008a 0x25c4123807300ee 0x2740e086e10dc6) (w 0x1adc161868310e6 0x15bc4c942c38d1e 0x7740c68b548d1f 0xac42cd497183be)) (q (w 0x61c5b38b55130b 0x2b9c2f8499392e2 0x15e4013803f111a 0x29ce36c88510af6) (w 0x25c4139c18704e5 0x56c06f898a92e3 0x21cc36b8a7312e2 0x1adc42881c10dc2)))))) (q (q (q (q (w 0x25c6161869f0582 0xdfc1d588190da9 0x2c436c828d00f2 0x17c40ec86e7023a) (w 0x6340c3881d012e 0x264c5b3803f111a 0x21442bd822d0562 0x1adc439897101c6)) (q (w 0x2c6161869f0582 0x10b44c780450675 0x89c03b8993103b 0x25c407180b10532) (w 0x214434f82c10d6e 0x2c60e088730586 0x1aec1bf88190d79 0x1142f786c11566))) (q (q (w 0x46c08e8147016e 0x1b3c439857b022a 0x1dc05888170572 0x206a05bc257042a) (w 0x2aba0e0c29d034a 0x2c415e881716ea 0x2dc123827104de 0xa740eb8b6e8587)) (q (w 0x25c626984c49033 0x1ed4365498b8346 0x1b1c367857906fe 0x1ffc08d47b58572) (w 0x264e08d88728fff 0xfc2f787b50d81 0x20643ff86bb1326 0x2dc12382c302ee)))) (q (w 0x2de05882b910e6 0xb0e0d089550535 0x28723dac43516f9 0xaf4439883b0af6) (w 0x3ffc0b10576 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231586822),(5,6612357715470792692375182931247176),(10,95),(16,134706483552362),(46,1035927976296177703),(63,7859258829188887683222),(73,67958688046428083658456201333865422862),(88,101715093749823),(91,6826119550677007122495),(118,95663820357678),(133,134156727500951),(134,8966144560948097646746),(136,8523413693780991590574),(168,10994736881380184383498),(170,194621209395299),(171,14647165183078376472610),(181,10846928735012546469894),(182,10847144907794660253702),(183,10847144912192706764806),(188,1040455772025569454),(190,8486322025807343861928),(201,292766414593564689),(207,1675405039931916340),(217,8486466111304243068990),(224,7785368270103962296474),(234,7969822190145430036630),(246,101167352037527),(258,1378164161762459699),(259,1378164162030895155),(264,133605830910133),(273,20106967042861848192901968291642802242),(313,101717040857255),(314,12416630936),(315,87421510402063),(353,842269349196808334),(366,14794739153262386675778),(376,54168495291984462241727274477375045704),(377,1058460275534569670),(378,133603280773274),(387,7748434238013682426006),(398,36574359866791184122036249),(401,119308287082633),(406,32039412254177977467748358),(407,12175328519691929477130),(437,118208238706830),(458,121510062260368),(461,1522279351986061395),(477,8412692696942356586638),(483,1103511116020621519),(484,1058466323049865375),(496,8412683686993852940441),(502,122408203798455938494070850),(506,127008090284239),(513,119309226336310),(514,129207382008015),(522,125908511481958),(523,100066229706806),(528,2398355985747641892881),(531,120410952958111),(541,247616118703174372530829410332),(543,1026942225773822109),(545,4169401061505434771488),(567,194620672491619),(568,194621209362531),(569,4243174525351855054870),(571,15705358563),(572,16242229475),(573,16242262243),(574,16443400371),(584,36574359983911165934452806),(599,15638003880),(602,36876296268389996135145519),(615,269902968788159846498022473772),(618,130307833036972),(629,119687788712478638835613742),(642,8412683683694915084441),(643,12215107647),(644,64684246351570797366476832),(651,1675403390463148084),(652,544971292731129894),(655,134706416484532),(666,123314861355260900778098742),(674,55314923963835207737901088),(681,14610375311811408511034),(699,129207784546474),(703,1751936541212622854),(704,1035945575932575886),(705,14315123789751604543522),(706,282280554242613596177798856738),(707,1823994135250550790),(708,1842008533760032774),(709,15089887040847405711394),(712,3318037),(713,14499591230488700059682),(714,133605160050838),(715,3187043),(716,963869287847886934),(717,12617998506),(718,3186983),(720,3350823),(721,11031603344631304355874),(722,3186995),(723,14315123807345938333762),(725,391843406298734618),(726,117660227395642),(727,3187015),(728,14647165200672710262850),(729,3252579),(730,14942313105852063088706),(731,15052993570294320398402),(732,3579078213603831308302),(733,118761685827735),(734,1226685282260015467361762109561884892551757890),(738,100616052662426),(739,508960089509019662),(740,414381198463688735),(741,3579024168757156331537),(744,1058448728514674830),(745,396364600662482975),(746,4464621029226963206169),(749,3579091736498079719449),(750,963872580207853600),(751,4353949574183386857534),(752,720663362091008142),(753,36876185524866912287866959),(757,8966104026902922125513),(839,34760196396652087761952794),(841,4169459613798484271152),(842,824246703410585742),(945,1094495120471548102),(946,783705507583754289),(947,95667176218673),(948,508960089509019718),(949,126457662546031),(950,125359158403281),(951,4169401061505165893649),(952,113813011112078),(953,102266258849855),(954,1094493471136932041),(955,119859250684011),(956,102266795728959),(957,8375353294700285845542),(958,1058459725644046478),(959,15436464239),(960,103366643826715),(961,2398355983548618637329),(962,1058459725644292241),(963,118761685926041),(964,35667370426252419142180911),(965,8486326530506415726742),(966,932355637073027214),(967,126451421356128),(968,126454038577241),(969,28413114347620815381717014),(970,65893320069427428306984982),(971,10201464921),(972,103366643826839),(973,1040456873416392902),(974,837722313356206107),(975,119311240405144),(976,1094503917638443206),(977,1035907085978312785),(978,8670992145571644792974),(979,1026940026482163865),(980,544999334170386520),(981,100067235602495),(982,4464404833901572522009),(983,126458199482487),(984,15435948139),(985,1053944579131490446),(986,29319919523411613830062097),(987,133605831098519),(988,87971601817742),(989,4353927049037618855995),(990,3468280637427441385486),(991,6161744005855139651682),(992,4501537040870480265278),(993,4501550551669362376766),(994,126457998663854),(995,98417029406874),(996,1058466873409683663),(997,1094495670428688586),(998,8523422700980246069390),(999,8412692695292820635790),(1000,1026937277300465809),(1001,133603012305046),(1002,133603012305049),(1003,65894353100627797011603536),(1004,8966158066798841749654),(1005,8634058125027915120782),(1006,101167351947414),(1007,33249260347934903160397866),(1008,1094477526137757846),(1009,932333094467453073),(1010,74055672631994579234283722),(1011,15436791927),(1012,4169256928722756689952),(1013,981870488190722141),(1014,120960977617055),(1015,33249260492067685570043918),(1016,28413114347620815381717006),(1017,103366643826847),(1018,1053945129088696474),(1019,702623118883528763),(1020,10738720910),(1021,4464643554371925893176),(1022,133603280773279),(1023,3752696433096547712814147495526429),(1024,101167352135833),(1025,8966176092744169619654),(1026,12349530278),(1027,12214788183),(1028,14362787959),(1029,15436529783),(1030,436899747228549145),(1031,73450176443267473141342358),(1032,120410952949902),(1033,33249407921889691860066318),(1034,79169199546399),(1035,102266258858047),(1037,128657021952174),(1038,70730241067212231190724751),(1039,8043465016613079097377),(1040,968374535870169230),(1041,34156212980577554080808998),(1042,118211527385238),(1043,4464643552723061112888),(1044,544997684231733304),(1045,14430150809),(1046,1044962122311065775),(1047,292766964349403167),(1048,103914385440826),(1049,102816283861146),(1050,968361891486441614),(1051,4464621029226963197977),(1052,932341340871843994),(1053,55011991501149145550733358),(1054,292766965087731744),(1055,119861130018911),(1056,837769596852756510),(1057,86322065391674),(1058,2028448957264014187371642338213922),(1059,1040449725382910154),(1060,120410416455834),(1061,8043496567099238236206),(1062,1382641371768242182),(1063,409860003831472150),(1064,12215238719),(1065,120410684514446),(1066,113261912449102),(1067,10603716667),(1068,117659958960192),(1069,117659958689849),(1070,1040432131183337622),(1071,125359158419656),(1072,117659958714422),(1073,28412671625756449282711574),(1074,12214599737),(1075,14362271840),(1076,117658348347422),(1077,100066162303006),(1078,113260301770782),(1079,13825335360),(1080,103366643802285),(1081,101715430023231),(1082,120407261962393),(1083,102815075917977),(1084,4464643520833666670617),(1085,7489927593560938135594),(1086,133606032556210),(1087,16309330098),(1088,986391133402873998),(1089,34156212980569307139530766),(1090,120411020517526),(1091,120410080534685),(1092,1058448728581857446),(1093,3468384250458863493151),(1094,819742552953045055),(1095,1062978718233223343),(1096,12214599743),(1097,932341340804694166),(1098,16241320000),(1099,12214788160),(1100,12214788192),(1101,133055269232704),(1102,1094504467595583658),(1103,7342335626572483805222),(1104,1094503917571162290),(1105,968388282987126926),(1106,128657491705979),(1107,102266259619903),(1108,128653464559646),(1109,1044962120432017583),(1110,1040432130981970062),(1111,8929260079443331440723),(1112,8486340029205837258813),(1113,8929061886975671803965),(1114,113257147269167),(1115,113261375512640),(1116,11678236735),(1117,1035946125889749142),(1118,8929278060856559296542),(1119,2398355985748178763801),(1120,1094498968963571890),(1121,16309330130),(1122,4058499894839288782862),(1123,118761685950614),(1124,571996609764096025585397456918),(1125,15704383591),(1126,8486340030308973068315),(1127,102816686727318),(1128,102816686727321),(1129,977394931881607310),(1130,15704899695),(1131,1044962122311000233),(1132,129206173802669),(1133,4464643554371254550553),(1134,36876480528639309231087642),(1135,995415378108162204),(1136,716158662750707862),(1137,968361341596418201),(1138,12416630957),(1139,4353683833214512390166),(1140,8486484158686758821927),(1141,544999333096251417),(1142,103366643761203),(1143,87971601817750),(1144,113812742193233),(1145,102816753819802),(1146,70730204160225930347012238),(1147,33249407921889691792883726),(1148,584378730387581885042152300558),(1149,4169459615997507272721),(1150,86871082795041),(1151,12214255646),(1152,797172872333721632),(1153,35665710034614559717924886),(1154,851216067862134816),(1155,986403779665871002),(1156,83567246254135),(1157,837765196256469035),(1158,134706416484531),(1159,3579091736498885025817),(1160,990912328639144095),(1161,8412701700842472407194),(1162,118208238706842),(1163,33249260347934903093248014),(1164,1058470170803519662),(1165,508966138500882511),(1166,837756402579406875),(1167,4464404833902042415136),(1168,103366643630231),(1169,846779544954421390),(1170,96216797241383),(1171,2398355985198490058781),(1172,1049400842967154736),(1173,1058448728581857422),(1174,4169459615996366561327),(1175,35667554709024130099240998),(1176,36574175502955781263065105),(1177,8412701699742960402574),(1178,711635265403674654),(1179,8412701704141543784598),(1180,1058470172078719165),(1181,36876591447815424003498039),(1182,1026941125658230984),(1183,120410617757855),(1184,120410953302203),(1185,927828388952268815),(1186,116009215451290),(1187,4353683833214512390169),(1188,4353868498943659786262),(1189,118761685926067),(1190,120960977617083),(1191,66196436950019580564799520),(1192,1026941125658214554),(1193,128655344099497),(1194,103915594293390),(1195,96218677321870),(1196,436897547735916576),(1197,6604465837232668205094),(1198,851216067862069280),(1199,7637677213477405655183),(1200,34154552760096273048272921),(1201,8523422700980582056135),(1202,87421577265242),(1203,1058466323049865370),(1204,1049405241550372920),(1205,56523849801464235422056480),(1206,95667175825457),(1207,79169199677487),(1208,129207784284330),(1209,35188197744665),(1210,537329452481481841116341010582),(1211,972895730905194646),(1212,134702590918808),(1213,1094495120404332698),(1214,1040449725315760270),(1215,1026942225639637192),(1216,8412710711340798976150),(1217,118211594494102),(1218,12550774954),(1219,986391134678106271),(1220,299617156988200271335037263919),(1221,129207784300717),(1222,101716906582168),(1223,120410617782426),(1224,4464621033075992485936),(1226,126456253759655),(1227,1035928531555958934),(1228,102266796490815),(1229,1035928531287408799),(1230,1103448437078818872),(1231,73449991975806942420074552),(1232,1094477526070509718),(1233,1094477526070542490),(1234,12215115830),(1235,1040450275608510671),(1236,4169401061505165950993),(1237,1094495120471548054),(1238,129207314784410),(1239,1094498968963555482),(1240,292766414593589277),(1241,553978492321464352),(1242,1058466322915647686),(1243,4538335941879778246681),(1244,6715263390866586460175),(1245,6715398548333900587023),(1246,968389926616694843),(1247,4538178282903713300502),(1248,3210026236888182112281),(1249,1094498968359362743),(1250,133056142303399),(1251,101167352160406),(1252,4464630040274307604542),(1253,1053963273782280396),(1254,986391685037965471),(1255,133605831139541),(1256,56826413414915290053197854),(1257,3468253615829677195286),(1258,2914864804417272758289),(1259,3357699264821437128733),(1260,36876296263881448235851818),(1261,3578947591070816616470),(1262,3468253615829677219862),(1263,133605831123122),(1264,52896777140671973016698912),(1265,68916704768358342830153928),(1266,1040449725517127830),(1267,1094490172064940138),(1268,4464404833902377828377),(1269,896278454763905098),(1270,4501550550020094935102),(1271,129207784661197),(1272,129207784562893),(1273,716156463458951310),(1274,932332544308986001),(1275,7342299588977828159502),(1276,1099011914909311159),(1277,534855082268661278025188073498),(1278,986376289995956366),(1279,810742502202261534),(1280,133604756594739),(1281,4353823445353052389407),(1282,1040450275608486039),(1283,28412671639259001760432145),(1284,4353913538238736883774),(1285,3579091738698310746141),(1286,1067478470241165512),(1287,3579091737048439660576),(1288,3579091737048439324689),(1289,995348850271780896),(1290,126455716888743),(1291,1094495120068591770),(1292,123616834470152191827386402),(1293,35667112131297494145032214),(1295,8412557569709665771688),(1296,5718882510104550432793),(1297,4464621033075656900678),(1298,4501442453732627988506),(1299,4501501001627026833463),(1300,1053942376617959478),(1301,4464621031976145264719),(1302,127008090284233),(1303,87421510402081),(1304,133605160050871),(1305,133605831123154),(1306,3579091739248066830361),(1307,120960977617075),(1308,114363101986891),(1309,3579091739248066830365),(1310,3578961118364319547423),(1311,4464643554371254542361),(1312,4464643547774251884569),(1313,846779546229530781),(1314,8486475169637500305608),(1315,3468402267055859392541),(1316,73450361081876885873598617),(1317,1067482319605629128),(1318,4169459615997507526704),(1319,36875705900513246224801823),(1320,1094501717474140310),(1321,824256049930616982),(1322,4169401061505434845263),(1323,116010826260658),(1324,1044962122311065769),(1325,8560329705974331457736),(1326,66196141802114401211973664),(1327,133605831098555),(1328,36875595084923220812709919),(1329,28412044404924499362005017),(1330,113812809629815),(1331,87971601817753),(1332,2398355985748245848089),(1333,936862535235526815),(1334,4501550550019490693175),(1335,10671595673),(1336,4464643554371321733145),(1338,8707921672962785788108),(1339,101167352135839),(1340,133603012305055),(1341,100615380738099),(1342,28412966773666026682048526),(1343,4353927056184645763131),(1344,36875705900513246224801821),(1345,4353949575832050294846),(1346,6309281903255759478798),(1347,4501537040869876162622),(1348,73450951463264434129682638),(1349,118761685827607),(1350,36574359983907316636852249),(1351,1026942225639629000),(1352,4353949575832922734654),(1353,833201669352587296),(1354,4501537040870748700734),(1355,69823878784448976383066262),(1356,1094495670428696791),(1357,4353949575832050057275),(1358,3948026620171965292614),(1359,35667370430758767548620847),(1360,8966113030801762697370),(1361,28412966773653382231171086),(1362,66499000698512643587309599),(1363,698105774689484831),(1364,133605361270971),(1365,2398355985197953187869),(1366,1044962121573015718),(1367,810743601982406702),(1368,120960977158219),(1369,972895731106177177),(1370,125359158263965),(1371,8375371313497579864114),(1372,14497276102),(1373,1094503916765831322),(1374,824258249557745814),(1375,1094504467595583690),(1376,133605830860978),(1377,133605830877365),(1378,127008761258150),(1379,4169256928723025125408),(1380,120407194804366),(1381,8295777903114884582873340615868439),(1382,130307833053387),(1383,8560329705972183711912),(1384,113261912383542),(1385,4169401061505166336032),(1386,1040450275608510665),(1387,33551270572527260010799121),(1388,833201669352685600),(1389,8633927509641927180442),(1390,1094477526137757862),(1391,120960977658043),(1392,986391685037965469),(1393,833232459436720216),(1394,16376553698),(1396,4381532836666137127547448691654735),(1397,66499000144567690397483039),(1398,14765744330),(1399,120960977617053),(1401,102816619479190),(1402,65288783422205408773849233),(1403,436896997979717657),(1404,133605831172274),(1405,5571353593511147724826),(1406,1040432681274695830),(1407,1094478076094898330),(1408,282282369181081190045405478946),(1409,932332544577454225),(1410,100615985512590),(1411,1058466323519676623),(1412,120960977592525),(1413,8670996651920655474888),(1414,1044962121573064870),(1415,117269494144196338226946082),(1416,127008023109721),(1417,8412701696994047139994),(1418,8080642292014457733263),(1419,118761685901513),(1420,1062970472500002995),(1421,819690870134980633),(1422,64987511112390551941013536),(1423,14564376781),(1424,3357699267022003896351),(1425,1058448728716075162),(1426,133604757094517),(1427,133603213525146),(1428,6604483882421463040082),(1429,3579091738698311016477),(1430,133605428519069),(1431,1040456873416532166),(1432,127008023109787),(1433,4243246589543365197883),(1434,102816485294234),(1435,819754099772031030),(1436,36876185524866912287842330),(1437,1012671525831125987457279295522),(1438,986391685037899933),(1439,128655075172406),(1440,133605831155925),(1441,1058449279075868826),(1442,1094503917571219669),(1443,1035927981598785678),(1444,124807925784691),(1445,1058470171877425322),(1446,990894733097410708),(1447,990895282853224588),(1448,544999332492337208),(1449,1040428282691272873),(1450,6899893027719043416128),(1451,3357586662186302021646),(1452,1819518578539003955),(1453,36876296263881447094837295),(1454,6161743979463571816470),(1455,118761685926043),(1456,134704872964250),(1457,102815008735374),(1458,128107534688406),(1459,98967590600768),(1460,8523422703179806228630),(1461,1040450275608436886),(1462,34156212980577554080808974),(1463,102815008759950),(1464,64987511270050628658970766),(1465,8486434611399444652175),(1467,101716571013289),(1468,8523147950613160525887),(1469,87421576806458),(1470,3579091739247462580241),(1471,32342344752912631104413710),(1472,8523413693231168807078),(1473,102815075917974),(1474,539774199473124661045256921102),(1475,824250002012627094),(1476,1035945567341568064),(1477,1094503917638443174),(1480,842274847292014762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cdc3568195093d 0x6840eb82ef08f6 0xeac14e86a5034e 0xca42168aa900ee) (w 0x15e41b3836505da 0x1a9c47980270af6 0x223441d862f0ffe 0x45408d811d0286)) (q (w 0x1a743d582bd10e6 0x2c415c82bb016e 0x2c415d80b70d52 0x2e4205bc873012e) (w 0x105c439449f844e 0x105e05882bb016e 0x1eae1bf838b0e11 0x17ba3ffc0df0d81))) (q (q (w 0x1b3c36586c71262 0xa5c40cc2b90af2 0x7e412381770ffe 0x76c0ef895503c2) (w 0x105c05b80b10572 0x5043da483b90e6 0x17bc35d86310d7e 0x15ec06f80d301c2)) (q (w 0x1ffc022803f0572 0x2dc05882b91076 0x37c40b47b590e6 0x1ed405880b710e6) (w 0x20ee04e8b708f6b 0x37c498c6c502c9 0x1a3e21a868e92ab 0x2c415c87b512a9)))) (q (q (q (w 0x105c138826f016e 0xfc459547b590e6 0x1af4367857b0ffe 0x38435f80d30c62) (w 0x2c415c80b710e6 0x255605b887301be 0x1d412b81d71075 0x255406f881700e6)) (q (w 0x2dc20b809d0f6a 0x265a058c8730162 0x2a4039825716f2 0x1b9c2ea86e2816f) (w 0x105e30986df0db2 0x95c12c80b702ee 0x2de05480b100e6 0x1b1c3678a8d0d95))) (q (q (w 0xae440b861102ee 0x95c0588575016e 0x1d41f183e900e6 0x5dc02540b78152) (w 0x27945b947b59176 0x18c450586be9077 0x19241fe860890e7 0x1cbc1fe861a92ab)) (q (w 0x1dce40b87729327 0x284250ec0b10299 0xfa45744a118af6 0x17bc360837f1422) (w 0x4742bd85790d76 0x2084022803f022a 0x2ba2539c0a9016e 0x2a42bd857906fe))))) (q (q (q (q (w 0xfc2f886d30db2 0x2a3615c8821008a 0xae4410803f0be1 0x1b4a573c0b714e6) (w 0x4541f4811d1422 0xae441080450152 0x2dc5468ae70db2 0x2de3b98a730572)) (q (w 0x1a7a539c5d50d95 0x1de63bc86b70582 0x22ea546c0d31229 0x2dc3bc4ae7875a) (w 0x1de606f8116816f 0xa7248ac0df1229 0x85412b8af183ae 0x25d64ba83e296e3))) (q (q (w 0xcea5b9c57b1415 0x17c219dc42d131e 0x2dc45bac5ed0576 0x37c052811b007e) (w 0x20744084b71816e 0x20760d380e30756 0x2e3637082bb0d5d 0x28765b8804f1439)) (q (w 0x2e125c7c0a50235 0x224444689a50576 0x75c5798b8d004e 0x287406a8b8f021e) (w 0x2dc40e81a716e2 0x2bca087c0b7122a 0x2dc402782750f6a 0x2dc06f811b008a)))) (q (q (q (w 0xa72027c0b1014a 0x37c027827580ee 0x2aba027c0b7021e 0x1ed2087cb67057a) (w 0x46c0c3883b028a 0x245410a8af312ea 0x43a3dac0a901be 0x214410a81c111e6)) (q (w 0x2a406f8af3030e 0x2dc02788510f6a 0x12c08d404f8162 0x1a8a0e0c06f016f) (w 0x2c945a847b585de 0x25d615682969077 0x2d2a50ec9a50a0d 0xaec59b4aaf834e))) (q (q (w 0xaec3194b2596ce 0x69c2644b4b8c5e 0x1a9c15d86d696a3 0x25164a2833a96e3) (w 0x25145b88b7f1121 0x37c14e81a7171a 0x2dd44468045004e 0x1f1c4288779007e)) (q (w 0x13da3bcc50701be 0x6b45bb47c789ba 0x7ac4c8494582b2 0x4405d4b7189ce) (w 0x2cf61598b3c96eb 0x196a2b6c56d08d1 0x2a025c2c6690a92 0x5451a4a818aa2)))))) (q (q (q (q (q (w 0x10a25c7c3f3171b 0xc842574b9181ba 0x27943314b93832a 0x2e56333886d09b2) (w 0x2e5e19083150f41 0x2e6619984d1157d 0x2e6e33384dd0af9 0x5640d184af159d)) (q (w 0xbac1d38a32973b 0x11d433082f91732 0x195c22b87ba874f 0x2a5c32d4a33874e) (w 0x2b1417f8b951466 0x19844ff81a902e6 0x28ce32883a708ea 0x68c56783171739))) (q (q (w 0x21ac4208a3302b2 0x84c10c807300de 0x256218bc47500ee 0x86c18b484187e2) (w 0xb7c1d78a74862f 0xc5c28983ad05fe 0xc5e1d38475097e 0xce2519c3af0671)) (q (w 0x14342898561146e 0x15dc26283a71466 0x273a18bc475062e 0x2afc3308a4b08ea) (w 0xce61d382ff062e 0x1ac05f8a3f0c15 0x246410d851300e2 0x61c0ba81730c9e)))) (q (q (q (w 0x2afc0de851d13fe 0x2b9428a84750992 0xc64562865910d2 0xc5c19c831505f6) (w 0x2b9218bc4750cd6 0xe9e23a83398a3a 0x1932519c21902f1 0x21a441f88a71736)) (q (w 0xebc32d8551075a 0x19440d18a330a26 0x62c1d389ff034a 0xc5c3d084750946) (w 0x19360e28178874f 0x84c41fc4d313fd 0xc5c3d084a30316 0x229e23a83a7098a))) (q (q (w 0x229c287851d107d 0x128c0c583a7098a 0xc5e23a83170f42 0x2f21d3c33706e1) (w 0xfdc308483f8162 0x26944cc48a78d9e 0x18724ccc2c104f6 0x1cf2519c3f107ee)) (q (w 0x28de519862907e6 0x28fe38883fd0c31 0x1c7a525c0a3170d 0x2a0251fca37147e) (w 0xfcc39d4b87886a 0x11dc2894b958c4e 0x1b641fe86e69733 0x20fa5cdc2b90c26))))) (q (q (q (q (w 0xfc4373483f80d2 0xb7c18c85050daa 0x1b6403480bf0026 0x5c441f81470dba) (w 0x269404e825504a2 0x1dcc05882b907d2 0x194c13d82c11736 0x19a2009c2b9058a)) (q (w 0x148433182c1862e 0x62c0ee45058a46 0xcf43b8483f8322 0x47c531433d85be) (w 0x2e6e05188ce94c7 0x2e7e35282bb0da9 0x20542f481410cb9 0x1ac41be86a2902b))) (q (q (w 0x26ec1c786a29743 0x1a8a4ddc67f007a 0x138c2be4ba3807a 0x204e2718812974b) (w 0x2e9e152813905a1 0x23f2446c88d0a0d 0x13f45ac4815902a 0x222e22e888a91fb)) (q (w 0x29225acc45508e5 0x11643f84a4987fe 0x1fc622e8a7c88b3 0x26fa25ac54f0969) (w 0x113c2ed49bf8ade 0x258615d89608bb7 0x106a53ec2bd16d9 0xaf40e7445588aa)))) (q (q (q (w 0x2a8e22e8aa29753 0x1fa25d5c45b07a5 0x149c4644bad857a 0x2ebe22684649193) (w 0x243a524c4471491 0xb1422c490f889e 0x116616487f0858b 0x12d2221c4510885)) (q (w 0x113459544b589c6 0x2ec62288ad29657 0x2a1a4ecc4e113b1 0x115c5044a8788a2) (w 0x2ece09f89e89413 0x177a47ac04511e9 0x14ac54845df8a52 0x288e26c8a229523))) (q (q (w 0x5aa5dac3371265 0xdfc31b400d801a 0x1dc45d416b8bce 0x9425dbc04f04a2) (w 0xc041f24bb98452 0x1fbe3f786d49777 0x95a5dec0d30b89 0x25225dfc0a30432)) (q (w 0xcf41814bc18112 0x1b7a19ec8f50607 0x9445bc8259104e 0x1b9c009857504ae) (w 0x266442b86e300e6 0xca422a40138572 0x9325e1c37116f3 0x4cc3194ae395c6))))))) (q (q (q (q (q (q (w 0x26640518012978b 0x28c4cc401390ae 0x4c08d8bc790ae 0x27dc4554bc990ae) (w 0x2c41138279032a 0x15ec2bc825504ae 0x17c41c080271332 0x224c3698bc9007e)) (q (w 0x1b8c42b8013178e 0x27de13d87730572 0x15e436f8bb70fdd 0x1b4c1c089990af6) (w 0xae413d87731126 0x5dc4fb47ef90ae 0x9c01f85f10fde 0x1dcc0098bc71792))) (q (q (w 0xae413d88570dc6 0x2b1425740139332 0x284430342b9893a 0x15ec2ba8a1a8fdf) (w 0x28c3ee85c48af7 0x266601f87f890af 0x27408a49f78c06 0x2ede0d484c49437)) (q (w 0x2f1e2fd83810dfd 0x1d825e4c39908a9 0x1cd25e5c753094e 0x175436c4bcd9352) (w 0x2f463a68164979f 0x1f725c0cb810945 0x1f7605188930146 0x9425e6cbcd0bfd)))) (q (q (q (w 0x2841284bd3809e 0x2f5e242816497ab 0x166a5ecc20902c9 0x3742154bdb834e) (w 0x2f7e09c846697bb 0xa525f0c217052d 0x6fc10a8af300da 0x93a5f1c1a103b2)) (q (w 0x236c3354be5842a 0x1c432c85110a2a 0x15d410b89a1014e 0x96400986510a0e) (w 0x196a5f3c0b10c16 0x19641fb8b59120e 0x29c038806d0112 0x2c4305821515e6))) (q (q (w 0x4c32885070cd2 0x199a5f4c66b17ce 0x9642ba8543094e 0x20b43314beb8cd6) (w 0x13e423d850717d6 0x22e40098651034e 0x9642ba896897db 0x8c428749698cd6)) (q (w 0x5c40bb89ff08ee 0x69c283821717ce 0x4c32888b90342 0x25a64b48bec97cf) (w 0x25a41f4889f07c9 0x5dc1258663117a 0x69c2bc857502ce 0x13e445c80130ca2))))) (q (q (q (q (w 0x2faa44fcbe90a0e 0x5dc331866b07ee 0x182c45c850717d2 0x227e44f86590162) (w 0xf8c1f3831512fd 0x227e44f8668917b 0x227a4b4c3f716b1 0x194414b889f97ce)) (q (w 0x2f8c5ec497f8026 0x4c32888b90cc2 0x8b415889fe97c7 0x25fc1238be297cf) (w 0x25fe009865117ce 0x6340c3889f03b1 0x227e283897f1172 0x9444bfc06d0539))) (q (q (w 0x227c0098651042a 0x85414b4be38a0e 0xa4c036825097cf 0x141c44f80130ca2) (w 0x85414c4be997c6 0x4c328850717d7 0xab44ff4be997d2 0x227c146824f02e2)) (q (w 0x2f8c45c81a10a0e 0xa36009865117d2 0x93a44fc0a704a1 0x5d45ec4be382ee) (w 0x198a5f4c25104aa 0xbbc32b4bed89b2 0x2fc60548afc97df 0x2fce24f8b7717ad)))) (q (q (q (w 0x12740ca81ed17d1 0xab414c4bf582ea 0x4c3bc861097ef 0x2fee3a0816497f3) (w 0x1a8a5fec70302c9 0xa225ffc70502d2 0x138c3a74c018026 0x4c3404c0389ce)) (q (w 0x32431d4c0581da 0x30260098812980f 0x12da605c02b1189 0x12de2a7819d09c6) (w 0x2372144c54f0511 0x34460348dd8a96 0x303619585c8980f 0x303e2a585470d91))) (q (q (w 0x304604a808b0c31 0x12560b485310929 0x304e101852d0481 0x24ba60ac08907c5) (w 0x24ba60bc0130a5a 0x344315492f8026 0x2343524c19819a 0x17ea608cc110c1e)) (q (w 0x59260dc1250252 0x1cfc0b24c1d8e66 0x1ad40b48754983f 0x308e00a857c9843) (w 0xda249bc3a9126d 0x2541214c2588be 0xa1e0098286984f 0xfb42e681550921)))))) (q (q (q (q (q (w 0x1cf42b487310dde 0x1c44177836306f2 0x54194856b0dfe 0x1cec2a780210e72) (w 0x1ce439e87a90a96 0x15a429e43798a2a 0x123439c878f0e7a 0x10a45af83e90a2a)) (q (w 0x155c3f283790752 0x1c842a5873b0aaa 0xde62a787370aa2 0x1ccc039806f126d) (w 0x154439083a90a22 0xfb61bc854b0e76 0xcdc37f82ef0921 0x154439085690ad6))) (q (q (w 0x11ac39c854f0e6e 0xde42a5873b0a1a 0xfb639e83ed0e22 0x18f40cc82a50505) (w 0x156c22280c5098e 0x15bc1f68425085a 0x153c39b85510e42 0x1cec28882010db2)) (q (w 0x1cec1d783790a96 0xa0e2a887210a96 0xde6141821b0d81 0xb321f6c0751645) (w 0xfb4212c68d03d6 0xde4287851108ee 0x1ce436c856f091a 0x1b042ac829f10ca)))) (q (q (q (w 0x69c21243798506 0x11e42a38737098a 0xa7c2ae83790e76 0xa0c360856f091a) (w 0xde643287390db2 0x15bc0cc895b052d 0x219414186c10ad2 0x734354816906f2)) (q (w 0x15ac2b781eb02d2 0xfb635487390db2 0x1c8439d80e505e9 0x2f6c39b854d0a8e) (w 0x1b041bc83ed0d1a 0xebc4e143798506 0x151c23b87210e76 0x30721f6c4b10a9a))) (q (q (w 0xac412b8251030e 0x2c8c2cd806d055a 0x8541f68737034e 0x10960d2897087db) (w 0x18722e6c1990399 0x1cc612c826d11a2 0x28c5d681270cb9 0x234412887e58c3a)) (q (w 0x123439c83ed0d1a 0x1b641bc8731042a 0x256e14186c10e7a 0x265457980990fc9) (w 0xfb4346873112b6 0x1cf436c873906f2 0xa0e14186c1091a 0xebc14e84c11385))))) (q (q (q (q (w 0x2f821bcc0e51552 0x5a418e43ed834a 0x173c0aa84928e63 0x256e09382ce8fcb) (w 0x42c128497184c2 0x1bc0854b5f8432 0x30a601e86fe8217 0x30ae274803d1189)) (q (w 0xa32616c2bf0519 0x3241434c2f8596 0x25bc3b386e29863 0x13a427187068ecf) (w 0x30ce0c681fc92df 0x17c02d818f03f9 0x17e10b851080b7 0xd9a0fec0771295))) (q (q (w 0x26324a5c2ef09ca 0x154420c498d82be 0xa8413482cc986b 0x59c15c4c378aea) (w 0x6640d481cd02b2 0x15c42ba8475113a 0x28fc2344c39838a 0x30f63888c3b802a)) (q (w 0x1b5261fc0270589 0x19625b8c71b16e2 0x1962620c12f1336 0xb4408e812f10ae) (w 0x1c44166825910b6 0x19644cc85f690af 0x310e08e812f0282 0x2c062a582a31601)))) (q (q (q (w 0x311658088d10d79 0x9a45808bdb0d79 0x308c62182d304d6 0x1c4c3888857053e) (w 0x1c6424687e70cea 0x2c0638f871b09b2 0x216c08e8c410e21 0x2c0424682cd05a2)) (q (w 0x311e49081149883 0x234430c4c4981aa 0x312e12c885b04da 0x136424687e71845) (w 0x1043fc4c4d8e36 0x17dc3e3837d0df6 0x47409781410cb2 0x1c6c253871105a6))) (q (q (w 0x1fe658086890e3e 0x9b41348c450c31 0x1fe412c826b10b6 0x19d43898c4d1882) (w 0x15742cd47f98e3e 0x31060d384c51603 0x9a4622c2a1059d 0x152c0aa85cf0b16)) (q (w 0x1c446218c410d7a 0x7c40fa8689189a 0x19d438987f903d6 0x1c6c38c871f08d6) (w 0x313624681b28ff3 0x1a223fcc7f90da9 0x1b5415e8c419882 0x1c643fc80130d7a)))))))) (q (q (q (q (q (q (q (w 0x28642ec47f988d6 0x14fc1fc82250a2e 0x3132112c2cf0a86 0x14fe00a87f909be) (w 0x4e432c8c490c71 0xb4c14f811d025e 0x1c44e14c4f859a 0x314612c885b0fc2)) (q (w 0x314e387821b15f1 0x14fc2a7854d0d7a 0x1fe4236871d08d6 0x315662786bc8a7f) (w 0x4bc62bc8770cb1 0x2ecc1678619023a 0x316e2ac87fc98b3 0x1af46168b9f13f2))) (q (q (w 0x1c7429f86d50026 0x11b623587f908da 0x2bf200cc01902a1 0x14fe0bb815183da) (w 0x660e6801903a1 0x1a923fcc3fb141d 0x66c0e64a0f977a 0x4bc62b861898bb)) (q (w 0x18e262bc11d027e 0x4bc09c8659141e 0xae44a981d8941f 0x283e08e8a0e92a7) (w 0x5dc15c815917e9 0x73c003816e98bf 0x83c14c4007839a 0x6444a9416f81b2)))) (q (q (q (w 0x202441681770572 0x1af440d89c292a7 0xae40ca815098c3 0x11ac631c82d02ee) (w 0xb4a632c46d0e2e 0x319e42d87111886 0x311450c4c6998ca 0x1c4c23785cf18d2)) (q (w 0x310c38d846d0cea 0x2866632885b0e22 0x5450c84d714fd 0x162a50cc6bd0e36) (w 0x98c13580070336 0x19d438982cd04d2 0x13740f586bd0e3e 0x168438d8a190d12))) (q (q (w 0x66e236846f0b9e 0x308c0b3827f0399 0xa842c5817f0572 0x11bc2e7819b0546) (w 0x1c5c23586750e26 0x13740f586bd08da 0x29fc38d8a190d12 0x1af450c868909ba)) (q (w 0x1c420cdc71b002a 0x1c7c625819b189e 0x7ac620426b8336 0x1c6c235871904d6) (w 0x314c38e426b8336 0x542be85470a9a 0x1c6c1358a1989ae 0x2cea0cdc46b0336))))) (q (q (q (q (w 0xb443f482a30542 0x19d438986bd03d6 0x1c6c4048c650d12 0x11b429084710b9e) (w 0x1c7c0cd8527141e 0x3144169426b8e22 0x1a240f58a0f04d6 0x149c2908c650e3a)) (q (w 0x1c6c38f819b1012 0xae20cdc46b0e22 0x162a135c49d107e 0x1b5212ec26504ba) (w 0x654402419b8336 0x1a22132c49d0572 0x1b545cf82bd18be 0x11b438b846b0e2a))) (q (q (w 0x66e0cd80130d7a 0x1bea236c0d51605 0x154438783370d26 0x131426181a70d7a) (w 0x1c4425384d90996 0x313438f84a709e6 0x318c38b84d9002a 0x1c746288c4e88e3)) (q (w 0x1c642a785470d7a 0x543888c4d08e2 0x1b54631871709b2 0x1c5a238c6d518ce) (w 0x1da413287c7091e 0x73437d816706fa 0x130c0cc8329066e 0x1662247c4dd098a)))) (q (q (q (w 0x13ce106826502ea 0x15545b8850f0e2e 0x1c7424784cb09a6 0x1c442a8854b0e1e) (w 0x1f144e145cf8e3e 0x15240b3871d04ca 0x123c0cc870f039a 0x1af438884dd098a)) (q (w 0x1c5a132c6890b9e 0x5640b381690572 0x13140cc81a9039a 0x215c36a41598d12) (w 0x1a4e0818658891f 0x13d41be84050df5 0x1524387871109ba 0x156c2aa89f90e3a))) (q (q (w 0x173c35e82650996 0x2b1417542658d12 0x59c0b483a30e2e 0x1c3c38e85190a1a) (w 0x152c13e84d10aaa 0x1c5435e81590aa2 0x216c627871f0d12 0x15f424782650d4a)) (q (w 0x11c434484dd0daa 0x143a0acc711002a 0x30e4269855509e6 0x148438e87e71012) (w 0x2fd42cc42658e3e 0x8444fc855907da 0x148438e82650e2a 0x1c640ac88090fce)))))) (q (q (q (q (q (w 0x56638f84710d12 0x40c0b380891341 0x3140cc8659039a 0x156414c82970ffa) (w 0x1af438e89f9042e 0x99600a854f0a8e 0x5fc2c1859d000d 0x73426681670572)) (q (w 0x13740ce84b5186e 0x148438e8c610a46 0x283c132857d0fce 0x66c33a8713046e) (w 0x1c4400a868909ba 0x3152132c4b10e3e 0x1c5a1d1c7110a9e 0xe8c2be448f9312))) (q (q (w 0x1b54132885b1012 0x54238868909ba 0x1b4591415982b2 0x542132c21515e6) (w 0x95a0a8c2d304b2 0x310c0a843a38132 0x136438b81770e22 0x9960bb826482a3)) (q (w 0xddc1be89b50df5 0x124417684f708e3 0x1c7423a8717094e 0x66c2a8854b0e1e) (w 0x59c5f98adc896b 0x129c5f084930562 0x69c132871708f2 0x1c7c2be84b50d7a)))) (q (q (q (w 0x66c0a880150e22 0xb320a8c6890e32 0x319c34444b5853e 0x54636a815902a2) (w 0x1f22247c475091d 0x2714579807110be 0xdf423886fb05f2 0x2342266c4790e2a)) (q (w 0x30f416984f384b2 0x152435e870f099a 0x283c38c871d0a96 0x1f1a266c711046e) (w 0x1c442a8870f08e2 0x9645d6447185da 0x59c23886bd15ba 0x1c5c25384910926))) (q (q (w 0x8dc50784cd08ea 0x1c7c38887190336 0x11c626e80150afa 0x1c4438e854b18a9) (w 0x11c4352885b091e 0x137400a871f0afa 0x56436a819b02a2 0x11d438e41518e32)) (q (w 0x11c638f87e70a42 0x5460ac871902a2 0x2b720f6c17703d9 0x11dc23d81771526) (w 0x1c4436a8c5702b2 0x30f42798c4e891f 0x1af4266c71118ae 0x9c1b944f38a9e))))) (q (q (q (q (w 0x173e0b3849903a2 0x1fd406280e30d25 0x1bec2e789a10112 0x1a24279837706fa) (w 0x11dc23d8217091e 0x153438781590962 0x15f42a786bd18ae 0x1b540a884d7002a)) (q (w 0xebc4a6448f8e22 0x315c247850889e7 0x1c442be854f0d7a 0x54426b86d5002a) (w 0xb4c29c8468891f 0x1c4438f8527141e 0x10c3d945098ae6 0xdf437d853982ee))) (q (q (w 0x28e22b9c38b0bee 0x67440984b9004e 0xdf437d85730d12 0x14241bb87111012) (w 0x135c258819b0d7a 0x133440444b98ad2 0xdc40cc887a899b 0x14260bb804303be)) (q (w 0x173c4d0806d0fe9 0x1bec2fb85090d12 0x13341bb837d0716 0x12e43888809042e) (w 0x11ec23b848f0ad2 0x66c0a884b109ae 0x1e920a8c1590daa 0xce438e41598932)))) (q (q (q (w 0x1af42cc8159125e 0x69c0d186a510b6 0x76c0b3817702e6 0x1c5c37d804303ba) (w 0x1a240f084d909b6 0x5440fb85f703d6 0x45a0acc7190daa 0x342494339807e)) (q (w 0x160c2ce84a70922 0x564611400d84d2 0xd1e1a384ce84d3 0x18e4247c4451659) (w 0x1c3c38e82cf054a 0x9a442d85510a96 0x1a243888c4318c6 0x9a60a886d503d6))) (q (q (w 0x124600a81591665 0x7c400684a70449 0x892006c1f503d6 0x129c248800d04c6) (w 0x1c4c134800d8e2e 0x56438f819b0cea 0x7ac34487111886 0x1c720f8c6d502a2)) (q (w 0x7c400684751536 0x1c640cd86750e26 0x310c00a81590e3e 0x5440f586890e22) (w 0x216c62c400d8daa 0xac4156859902e2 0x69c2cd81d9053e 0x1c7c388800d0d7a))))))) (q (q (q (q (q (q (w 0x5440f5868903c2 0x318a006c7190daa 0x3440487e708e2 0x5440f586890e32) (w 0x5454a800d8daa 0x66e26b8c2282b3 0x1af20f8c00d0a9e 0x89600681f11432)) (q (w 0xebc0728aa109e5 0x5642a6870f0436 0x89423d81f10d7a 0x1a220acc00d0962) (w 0x1b540a881eb12a6 0x9ec0ac800d0962 0x26320f8c1590fce 0x20140d682190746))) (q (q (w 0x11dc404817703b2 0x78413d81f108f6 0x1b540a881eb0d12 0x6b60ac800d0962) (w 0x7c64048c630fcd 0x42c03685590531 0x86c404817715e6 0x1af40f8847b08ee)) (q (w 0x342588159035a 0x1b540a881eb0d12 0x75c5b1400d8e36 0x566051825702a3) (w 0x1af40ac80df0539 0x1a246168b9f0026 0x85400686d5057a 0x3400986bd173e)))) (q (q (q (w 0x566260842c801b 0x15f20d6c013059d 0xccc26341f18026 0x9a619a84c6844b) (w 0x17821d1c0c51125 0x2442bf4471812e 0x124e00987ba8923 0x23720cfc3b3033d)) (q (w 0x153c38c43b38026 0x1dc41ca83708973 0x13362a781f0872b 0x24ba267c54b0e39) (w 0xa120e4c1c90ae2 0xfec23142858026 0x15ce0098ba48a13 0x140a2cec03d03a5))) (q (q (w 0x17642378501033e 0x67e2c1858b0b2e 0x196212ec25d0fc9 0x11d45c0446f9822) (w 0x162e044884e8a03 0x1c722e7c0131665 0x65452c45d98a42 0x1a4e23a8ac28ceb)) (q (w 0x1732389c29f105d 0x129c3e345cd82ce 0x1f9621784428f4b 0x93a3fec0130f81) (w 0xb12409c229045a 0x86457c482f807a 0x215e0b88804907f 0x2ea42dc02f1751))))) (q (q (q (q (w 0x232c3a7431f863e 0x98c167487b8f62 0x24be131862e91bb 0x254e292852b0ec1) (w 0x1462426c84d040d 0x7a448f49c58402 0x28660448b58941f 0x28e616a82d907b1)) (q (w 0x2fb2426c1531099 0xc5e4548667062e 0x296623283d10205 0x280a53fc4430d61) (w 0x2a561008a938a66 0x41a54dc03d08b1 0x2b0e32980ed1286 0x116257cc4d70e55))) (q (q (w 0x135c3844b33804e 0xdf43014b3b89c2 0x1d7a3d5c7ab0bea 0x119c232838b07e2) (w 0x14cc29786ac96e3 0x2e960fc81da973f 0x193a5f6cbb10d61 0x2ec43694ba39746)) (q (w 0x242458d860e97eb 0x24244b986129637 0x3044047860a92e7 0xaf43064c398796) (w 0x5c40ee4c3d8c26 0x13441124c4183f6 0x15242a68758844b 0x2c2e58584c29887)))) (q (q (q (w 0x311615882ad1839 0x2eba501c2631405 0x98c3f44c4b886a 0x296652c857c989b) (w 0x1cda627c8c30e91 0x2a1414b4c518a9a 0x314e01381d2950b 0x315638385470e15)) (q (w 0x1ac262bc74902c9 0x116434f4c5988b2 0x7ac5264c5f9286 0x31863d58468949b) (w 0x319637e854d0e0d 0x1c2242dc1e910b5 0x17b2633c4e909ba 0x15b2634c60704c6))) (q (q (w 0x16ac358456d86fa 0x317e62f865298d7 0x1d72566c4bf1599 0x151c3a04c6d8a8e) (w 0x31c6504866498df 0x31ce32280cb0e55 0x16da63ac2a7059d 0x296263bc439086e)) (q (w 0x2a7a52cc0d10aa2 0x26c431b4a9f85de 0x31ee0ba880498f3 0x18ea63ec02b0589) (w 0x11fc29e4aab9556 0x149c32444838906 0xb1436b4c7f8c5e 0x320e09785aa9903)))))) (q (q (q (q (q (w 0x321638780950d4d 0x26fa5d4c1991751 0xb4a4dfc4650822 0xb4a643c12f057e) (w 0x151c3964c898396 0x3e2621cc430e52 0x11d446a40f9803a 0x34434e4c8b8efe)) (q (w 0x323e00f80f4991b 0x3e2648c54b0e15 0xad407b40f9856e 0x242c3ad4c938106) (w 0x8e611c8c2a9217 0x1c2a64acc211855 0x9c457a4c978a42 0x9bc1068bd495eb))) (q (q (w 0x280e2928a029933 0x1cf264dcaa70531 0x27b439a4c9d94da 0x32862a38668993f) (w 0x179e09c81410bcd 0x17664a985d90e3d 0x150a1bdc37b0a11 0x1caa284c26307e2)) (q (w 0x27fa651c7570a9a 0x1922652c2af0556 0x98c386492f925e 0x98c5e84ca78d46) (w 0x14c43524b37966e 0x110a352cb9f0e2e 0xad44984ca9886a 0xaf41684cab856e)))) (q (q (q (w 0x19ac2918662995b 0x32c609c8636995f 0x2112659c3990a05 0x211633c87430dea) (w 0x2c2a65ac18902f5 0x15f2585c2eb09a2 0x2d6436b4cb7912e 0x32ee09186329973)) (q (w 0x18ca530c19d14c1 0x152c35b4cbd886a 0x33060db8164997f 0x330e334852d0c9d) (w 0x331629685290d59 0x331e498854f17f5 0x303c366854f0eb1 0x1c742a387189993))) (q (q (w 0x3336405857c9997 0x333e35d854f0e0d 0x334617783f11291 0x334e367819d0eb5) (w 0x335639785270d4d 0x335e367854f0eb5 0x3366332854f0ca1 0x336e3ad854d0e5d)) (q (w 0x337634e854f0d5d 0x337e365819d0ead 0x338635d803d0ca1 0x2772671c54b0cd1) (w 0x154432d4ce58246 0x29b43864ce78ca2 0x149c3674ce98d46 0x14943864ceb8d3a))))) (q (q (q (q (w 0x33be2d5865c99db 0x33c6312813f0dc5 0x33ce2a485510d99 0x33d609781290c25) (w 0x33cc35f854b0e59 0x4bc09f860a99ef 0x186c2a8861099f3 0x33f6293875e99f7)) (q (w 0x15243134cff8d62 0x154434e4d018c36 0xfcc4df4d038d4e 0x2d9a4dfc08d0afa) (w 0x2343144d05856a 0x1d140b24d078a4a 0x342e17787509a13 0x1c32686c03d1545))) (q (q (w 0x1992687c61707fa 0x153459c4ca19942 0x344639281649673 0x592689c3fd0d9d) (w 0x129c36f4d158bfa 0x344e68986109a2f 0x1caa68cc5250b31 0xdf43cb4d1b8886)) (q (w 0x347623284671a1e 0x4b6096813d0c15 0x4b42f481290bc9 0x17a667686fa825b) (w 0x1bee39785250e1d 0x1c3e32485250c71 0x33b638d85250ebd 0x347e31281330c89)))) (q (q (q (w 0x1b8a690c0d50535 0x210c2154d238886 0xcdc48c4d25866e 0x1d5c2a786ca9a4f) (w 0x34360948d0c9a53 0x1d3a695c0c513b5 0xf9a696c6c70a9e 0x2cbc1f24d2f8932)) (q (w 0xbf420a850b1a63 0x1b3a699c48d13ca 0x101a69ac6c70a46 0x148c3a942e585ca) (w 0x14a43b04d378a42 0xbf420a8d309a73 0x10545978a049a63 0x34c2502c48d05fa))) (q (q (w 0x34e43aa4d31891a 0x121c24d4d399a6e 0x34ee69c857c8937 0x1c3269ec5210ebd) (w 0x14a43a84c97992e 0x350617e83e49a7f 0x1bf225cc4b90d79 0x1b2a6a1c6bb0aa2)) (q (w 0xc5420349bd937a 0x1b1a6a2c3e307ce 0x2a2a539c6cf14e6 0x27b43314a8b85f6) (w 0x352606586be9a8f 0x18ea4e3c099138d 0x1caa6a5c9dd109e 0x592541c75d1506))))))))) (q (q (q (q (q (q (q (q (w 0x148c39f4d4d8c7e 0x18941f9871a9a9f 0x1d44297871a9aa3 0x18441f986bc9aa7) (w 0x29ce53986109aab 0x17126abc5230eb5 0x2a45e94d5981c2 0x1d9e0e2876697a7)) (q (w 0x30e20b7c2ab02dd 0xacc6554c39846e 0xa2e009828a9957 0x252a144c0130511) (w 0x115c54e445b88b6 0x2a762268b869297 0x3392238c14308e1 0x15344ec445388a6))) (q (q (w 0x1e66037879893b3 0x309a531c2c914c5 0x149446d4b878a66 0x25c615d897091b7) (w 0xde23fcc4510ff1 0xaf43c143798436 0x142629385088f07 0xc725dcc22d1771)) (q (w 0x153c2b9431d8a4e 0xd1e24083468ae7 0x283a526c4e91499 0x139454f4a0f857a) (w 0x309e1638c4c953f 0x73a530c54d14c1 0xaec48f4c4d89d2 0x117e22f886299cb)))) (q (q (q (w 0x11ca227c44f16e1 0x148c2a14473889a 0x24e22e809290c7 0x2722111c4830445) (w 0x11d4286444d889a 0x2dc61648b8688bb 0x26425c3c0131825 0x11441bd499189b2)) (q (w 0x114622b8b3886f7 0x298222bc52f153d 0x4c5d34a618026 0x28f615f8a3c953f) (w 0x2d5a59cc2cb08bd 0x6f40b24b578246 0x17dc2928606837b 0x2e9e68c8bd08bef))) (q (q (w 0x198a609c2830e69 0x152c2f74bef97de 0x18426adc6051a33 0x357e3138d5d8a96) (w 0x3586311854f0c21 0x358e2f785510bf1 0x1912453c8a70d79 0x116a6b2c667023e)) (q (w 0x1c42894d678702 0x28e651c86ea9ad3 0x35ae38c83f70c45 0x1b02444c1711111) (w 0x4c36585ef1352 0x1af41f886c09adb 0x1d4427287088d7b 0x35be2be876b8ed6))))) (q (q (q (q (w 0x1bfa6b8c3f116b1 0x2f4a6b9c73509ca 0x1f0c39a4d75842a 0x28165028d309aef) (w 0x1c1256acad505d5 0x15443934d3189c2 0x13643634d798d8e 0x136439a4d7b8d96)) (q (w 0xfc460e4d7d8e72 0x19426bfc59917a2 0x152c62b4ce399c6 0x152c39d49319262) (w 0x1dbc2ff4d818d82 0x1dbe26c86210e6a 0x2f326c1c54b0d95 0xfc439c4bcd89b2))) (q (q (w 0x1b3a6c2c75f0e36 0x36263b08d878a96 0x36241f884cf0d79 0x1af436744cf9b02) (w 0x335c2a78d6a8d7b 0x9642ea4d6b914e 0x36362a787369b17 0x24dc3974d8f8d82)) (q (w 0x1cd4291873c9b23 0x114606684509b27 0x227a6cac02f1899 0x11ac3df4d97842a) (w 0x1d7c26c87549b33 0x367610c889e9b37 0x367e3c884d90f2d 0x29c28883c31a89)))) (q (q (q (w 0x36861d68a310432 0x6ca6d1c0a71109 0x2eb26d2c75509b2 0x33e43294da784da) (w 0x284c4a64da999ea 0x36b609e85f09b57 0x17126d5c0711b55 0x36be08e8da901be)) (q (w 0x36c635b813f0c21 0x36ce10b878b1341 0x17126dac26d0ba9 0xc0c1b94db7828a) (w 0x29c4cb4db98086 0x2e6c1464dbb842a 0x36f605886e3057e 0x264468899515e5))) (q (q (w 0x37060a388769b7f 0x21da6e1c95d0531 0xfc4f94dc5823a 0x17bc0fb881893e7) (w 0x95a40cc09d13e6 0x284c3e44dc780ee 0x8543c58af29b93 0x22e46e5c0a30f17)) (q (w 0x5c46c5824e9b9b 0x1b45fb829d16aa 0x9644314dcf80de 0x373c10a8dd184a2) (w 0x9326e7c613094e 0x2d526c5c1711b16 0x18ca5aac29d17ee 0x39406c86d70d1e)))))) (q (q (q (q (q (w 0x1b7a6e9cb55018a 0x5c46e94dcf9b9e 0x8546cb824d0daa 0x373e6e780b10132) (w 0x184c6e9c0b111a1 0x373e3728dcf07fa 0xacc6eac03f0299 0x37c14c811b022a)) (q (w 0x2e6a6ebc2150146 0xafc1468dd70162 0x36be6e28dae9bb3 0x37163cc85590215) (w 0x9e403a851d00bd 0x37143f08d8b16aa 0x85c6ec86df0c26 0x1f8405888008fc3))) (q (q (w 0x37346ec8dcf042e 0x18441368a728fc3 0x27cc6b64a738026 0xa343b98a73013a) (w 0x4c3f086b7057e 0x4c40c8d1294e7 0x18c240cc2bf051a 0x36c409c8a1b01a6)) (q (w 0xa3440c8a73023a 0x1f843b986b7057e 0x36f46eb47738026 0xaf415f8697051a) (w 0x1dcc3f0c6e30d96 0x153436b47738026 0x1b4c4b386d69033 0x1fd436a8d0d137e)))) (q (q (q (w 0x854053806d00e2 0x1b7c29180a30ca6 0x29ce076877f0c26 0x37c686c0410235) (w 0xcdc49c8aec9adb 0x1b5c07287f50532 0x1b4c6b68653137e 0x8546dd86d515a6)) (q (w 0x17c45398db308f2 0x1b7c291877f1352 0x311a539c61307fa 0x18cc6b6c0df0566) (w 0x29cc08e81331b52 0xacc5f54a738c26 0x1dcc6df8a729b17 0x7ac10a8dc294e7))) (q (q (w 0x36f63b980ed14e6 0x369c30d844d0c4d 0x36f403680e51b66 0x29cc3b980ed0efe) (w 0x36a46b68608889b 0x113408e8139027e 0x2ea414e444d94e6 0x2f9c2e6824e9b7b)) (q (w 0x2eb412c81eb042a 0x3b40f5895d01da 0x93e3b98a730efe 0x173638585490df9) (w 0x18aa4aecc6f0e91 0x4742268a1b1b16 0x29cc127812f0272 0x37c06c862a889b))))) (q (q (q (q (w 0x93c09c812f089a 0x36fc312424f94e6 0x1dcc5f5829f1766 0x2a0a226c24f0dc6) (w 0x113403680e51b66 0x1d4429187730efe 0x33ec4f6424f849e 0x1f1a226cbad04da)) (q (w 0x14de0f5857d0a6e 0x184a539cc910d75 0x2844424a839b5a 0xff40068613110b) (w 0x1b925f3c3e907e2 0x152c3708c6f9576 0x2f9c5fa89ed0a9e 0x148c35b87bb0dae))) (q (q (w 0x3e468280f697cf 0x1b740078011156a 0x7415b80f297eb 0x2e4137827102ca) (w 0x48c319807d17ea 0x36a440a86530132 0x1b7c5f3811d0b8a 0x93c3bf87730dba)) (q (w 0xfc4518800c97cf 0x51c50d4bf587d2 0x2fd44d4844d1ac6 0x356a226c9ed19ee) (w 0x51c30b4c9194f2 0x45408d8c910082 0x964136837d0146 0x7ac5d689a90f8e)))) (q (q (q (w 0xeac5594c91894e 0xff45fa800d1abe 0x113464883e907e2 0x52405c444d93da) (w 0x15445554c9180fa 0x94c65a8c9110e6 0x358c67d82190132 0x2aec6b0487399ee)) (q (w 0x3322555c6171abe 0x1f4e3e984791a4e 0x285419380b300c1 0x1e4008817b0316) (w 0xebc0868253060a 0x1c2c4d689370432 0x17d42a7854b0e0e 0x1f4c02686bb0e06))) (q (q (w 0xdf44398aab0132 0x1f1c12c826d06ee 0x129c0f58bad1352 0x136076844d13da) (w 0x346d18a3119ed 0x27b402683e907e2 0x368410c880e809b 0x1eec3d78d37014e)) (q (w 0x28c2086c7270d8e 0x2cac3d78d3707d2 0x1c9c08686410afa 0x10a41d78d3a821b) (w 0x2214006417b9426 0x5ec1f483f10f22 0x2fd4509410d821a 0x1c9c3a983af0852))))))) (q (q (q (q (q (q (w 0x1b1c08685510a96 0x2f9c127877f009a 0xad40b2404d8ee6 0x4455a80f901ee) (w 0x339a086c07d001e 0x123c671417b8b8a 0x351c0bdc5c502f6 0x4e409785c50c56)) (q (w 0x1dfc5f3804d023a 0x32026c24f0ee6 0x62e1f483f107c6 0x265a129ccbb0ca5) (w 0x136026807300da 0x285a182cc790d75 0x113610c8327875e 0x15442a5872b0eba))) (q (q (w 0x203e36589ed0fa7 0x21ce07080d30fd5 0x36c32282a50a89 0x27b42a8872b110b) (w 0x1dfc407807300da 0x93c36586e30ee6 0x199a127c04d0ea2 0x4e40978645177a)) (q (w 0x1b8c127880f823a 0x36d467d404d809a 0x284e1cf8510849f 0x1e250ac0a715e5) (w 0x28c46ce8da1016a 0x15f469b8219075a 0x285e3b981b3014e 0x69c555c2150539)))) (q (q (q (w 0xcdc3c987269577 0x1dbc33180430b02 0x21ec04480990146 0x279a3b7c4d90ed6) (w 0xe5c45787938432 0x16025f3c76b0f62 0x9c2dc4b7996f2 0x1c9c0688be716f2)) (q (w 0x2f325f3c4d90ed6 0x2f9c19b89330086 0x343b788930cc6 0x136439f86df0ed6) (w 0x1dbe43d8abb1af6 0x13be23484ef05a5 0x11e40fe89f10f4d 0x9b46ce82510c42))) (q (q (w 0x1dbc05384ef04b2 0x1cfc36f876b10f6 0x2c5c585462189b2 0x1dbe518882b08f2) (w 0xfa41f88d9f001a 0x1dac26c873f0c42 0x1343b98a1710f6 0x143c2aa84c48c43)) (q (w 0x2c2e0b88164942f 0x27e4038848b15e6 0x151c3724bcd9386 0x36ac5714be78dc2) (w 0x5940b883f1042a 0x2f346218ccb12ba 0x2fac5fb84770562 0x2b8e2b482151576))))) (q (q (q (q (w 0x2fd635b85510dad 0x2fd46e88099049d 0xfc42538cf70432 0x152c22686e4849f) (w 0x20fc6644c798d6e 0x1dc4a74cb588ee 0x356c1c584f0929f 0x160426180430996)) (q (w 0x13c623c856b066e 0x29ca65dc54b0d75 0xc9c278c4f11762 0xfc41278cb5129e) (w 0x93e2538ae3001a 0x5c40b28bcd12b9 0x2bcc5fb84770562 0x29c10a8abb17d6))) (q (q (w 0xeb44f388ba864f 0x29c67b87770432 0x10b419b88ba929f 0xc9c4a783ab196a) (w 0x2f343a9494f814e 0x11dc3a782b10a8e 0x85455d8beb17ee 0x152c226875294e7)) (q (w 0x93c53986c71af2 0x93e0268621129e 0x11da226ccbd0dad 0x279a310c9e70962) (w 0x36e44578a738962 0x1e8c382804316f2 0x1c9c2348ad306ee 0x1b40c58073018a)))) (q (q (q (w 0x1f0c38b824f00ea 0x1daa3d1c773009a 0x22be2be887b1b92 0x1b40c587e70f46) (w 0x1e8e3b9824f00ea 0x144a277c4ef0af9 0x13bc69b86218c42 0x1e8c44f88bb04b2)) (q (w 0x1d40c587c30dbe 0x93c3b9807300da 0x5c45bb824c8f47 0xab4158848902ca) (w 0x310c0d3859b098a 0x15642cd4ad388f2 0x270c02f8477034e 0x1b403980e515a6))) (q (q (w 0x36642894ad380ea 0x13c467b4ae384ae 0x156c26144f19992 0x13c445d83370f92) (w 0x2b8c23c8cf71992 0x62c2b4856b094e 0x36c458854489e3 0x2b4c27886df1af2)) (q (w 0x1e8c039806d00ea 0x93e0268773049e 0x94c09c812f0c55 0x1b4c097865684a7) (w 0x1e8e222842889e3 0x32d636f812f0cc5 0xc8c05c47c38f86 0x1dcc3e04323817a)))))) (q (q (q (q (q (w 0x2ef43204cbd8a46 0x47465e86df0272 0x3641294cbd849e 0x1dcc65e87c29a0b) (w 0x129c57147c3849e 0x384571ccf71af2 0x1714039806d00ea 0x15a42b5811d1b5e)) (q (w 0x4bc63c8bf4997b 0x94c08e8d8b02f6 0x31e60978bf482f7 0x1b403a80db15c5) (w 0x94c0bd8d0500e6 0x1f0c2b58569197a 0x224c6b7417b849e 0x148c02687730146))) (q (q (w 0x31823e1c17b0ea2 0x361408d8893007e 0x1343e1894f0146 0x62c23247c382f6) (w 0x21ce036807510e6 0x253e36585510e55 0x1f0e0bd88730f85 0x5c431280990499)) (q (w 0x28f4684825904da 0x85414f82ad0562 0x199c371804d17d6 0xe34234424d82f6) (w 0x16dc2e085890052 0x1443184a90b62 0x10cc13685b9109e 0x1b8c31284650862)))) (q (q (q (w 0x13943a186f50cf2 0x1d72254c6cb0e56 0x1ec41cb83990f26 0x30fc5bc47938ed6) (w 0x3443b5871b0f26 0x1e9c58b82ea8f27 0xeb44f348639056 0x218c4f884790432)) (q (w 0x1d1439584a90f26 0x1b2c3e186670ea2 0x21ec3b587b102f6 0x12a419b8a5c8953) (w 0x9344f6887b0ed6 0x1dcc0bd87510f86 0x1e5c3b78d84849b 0x21ec3b5824d07d2))) (q (q (w 0x1d443a2877313da 0x2f34636424d82f6 0xab415884770eae 0x1b2a3b7cbeb1576) (w 0x134126876f0fa6 0xf8c6c2424d82f6 0x1fac232476f87d2 0x15f23c9c0d901ca)) (q (w 0x1d43b787930952 0x1d44291824d00da 0x1dbc457817b0ee6 0x148c3b9806d00ea) (w 0x12a6126817b0ea2 0x1cac039806d1109 0x12a456986cb0aa2 0x1b8c0268773049a))))) (q (q (q (q (w 0x5ec371880f02f6 0x1a6c15e87c0809b 0x8644cb417b8dce 0x5ec3f38d39014e) (w 0x5ee02687550ebe 0x28fc386803f0fdd 0x28c05888930236 0xafc3358d751736)) (q (w 0x23cc0d08b0a849b 0x29c6cb8b271342 0x9342be87e71a72 0x1d5426c86e70e9a) (w 0x9360bd804d0ebe 0x1b3c0098da50ebd 0x9e2254c04d049a 0x1e40b8822f016a))) (q (q (w 0xeb46ce8a3104ae 0x12a469d80a70432 0x5ec12686cf0026 0x1343af875509b2) (w 0x192451f8a0a816b 0x1b3c55d8d8b1b7e 0x5ee3978cdb0aa2 0x1a6a126c3370b01)) (q (w 0xab45e644a9958e 0x11dc3ad85470ec2 0xa740dc84a91576 0x15bc5f58215053e) (w 0x1343af86e7016a 0xcdc221870c8953 0xebc214842d085e 0x5ec2548cd71b12)))) (q (q (q (w 0x5ee05a804d0ebe 0x3642193c3271b75 0xc9c3678d890aa2 0x1d3405a817b014e) (w 0x4c6d240b5809a 0x32640b2417b8d9e 0x368402f855910e2 0x15f45798d3902e2)) (q (w 0x19ac15f81b31b76 0x1364373874d01be 0x1d4036875f0eaa 0x34e20d9c0b5009a) (w 0x5ec45d87fd0c42 0x1b403987550ebe 0x6cc36780b500ea 0x2b4c6df417b809a))) (q (q (w 0x136438f89bf0c52 0x15a42b7875f0eaa 0x1cbc05a80df0cd6 0x36ea0d9c04d02f6) (w 0x2d40bd81b315a6 0x1b9a0d9c0b501ca 0x36c32482a50a8a 0x1544397807300da)) (q (w 0x5ec2b781b30d9e 0x2d602686e7016a 0x4bc3248bbd0cd5 0x1b9c05a811d0272) (w 0x50c50d404d809a 0x1b7c26f86e0816b 0x6ce14f8bea82f7 0x295a193c0d113f5)))))))) (q (q (q (q (q (q (q (w 0x52405e44a980ee 0xc5418c80be817b 0xc661528c00817f 0x1d3a2becb890da5) (w 0x151c31346219a62 0x151c3a7476f8c46 0x139438347738ea6 0x144a310c62109be)) (q (w 0x17923c9c07300ea 0x2d9a2f2c141027e 0x31e467347c3825e 0x18cc09b85f08fa7) (w 0x4bc36e41378bce 0x29c49b45e78cc2 0xb3c53d82868fdf 0xcdc48989b48ffb))) (q (q (w 0x218e0938616901f 0x7740ef818d143d 0x2216071882090e7 0x144a28dc51b1425) (w 0x244e10c88af875a 0x394505c2150fe9 0x126e24d8b2e9427 0x2e1a50fc089170d)) (q (w 0x30e42374a3d8116 0x295e0718c4688df 0x27ca53dc81d0539 0x2942ca4ad3813e) (w 0x1fb61d787ec8b2b 0xb4a571c11d1759 0x258c3b14b0b9636 0x2c5e0b38c1692c7)))) (q (q (q (w 0x130a597c74505d5 0x1aba5bcc4850912 0x545364b898a4e 0x25ce4b9869e94db) (w 0x2e6e59d84db0ead 0x352a5e6cce50d9d 0x31c432b4c01802a 0x545274c398cb6)) (q (w 0x1c342918704949f 0x186c4c98b8c98c3 0x2a45dd4b8d8dae 0x31b600a8cb69777) (w 0x1972638cc9d0d51 0x4b6096861d1836 0x1b82278c4f10dfd 0x1b5a60dc737025e))) (q (q (w 0x5042fa4c79825e 0x1b5a64cc6ff0da6 0x196a64ec5f90282 0x306c3324c7998f2) (w 0x196c090863a996f 0x184c08f8652997b 0x49c304411f8c66 0x291e00a8a4699cb)) (q (w 0x188a40fc81f0dad 0x1192698c6e1027e 0x2e243ad4d37802a 0x36c404f88ee9713) (w 0x4bc2214d3b823a 0x232613388c89a8f 0x17ea5bec01516f9 0x17962f2861d0276))))) (q (q (q (q (w 0x352e36984e10dc1 0x7c26adcc790e41 0x139436f4d6f802a 0x303439b4d918da6) (w 0x36762988c229b33 0x1b7a56ac8c315a9 0x1c1a6cfc6e70a46 0x30e259dcb3b1736)) (q (w 0x14c43584da5949e 0x542334dab8ea2 0x33960908ce49b5b 0x1d426cccd990cb9) (w 0x28d430b4daf8a46 0x178c3324a358da6 0x208407581188bc7 0xdf439540eb8152))) (q (q (w 0x22940f84db58dfa 0x36ee00a8db984f6 0x36fe37e884f0cad 0x30126abcd570e9d) (w 0x370e00a827b105e 0x226444b813918fd 0x5742438ace9b93 0x34c439b4dcd890a)) (q (w 0x1146228863c9a63 0x33fc63f8ca91131 0x33fc22188989953 0x185c05083269b9f) (w 0xa940f88bb310aa 0x1b4c38686370cae 0x7c600a80130dfe 0x27ea193c0151a39)))) (q (q (q (w 0x366400a83270142 0x306413d88a51952 0x1972193cb3b1b76 0x94c36c863d0242) (w 0x229419381f093f7 0x7c64fd8b3b04f6 0x7c437e8d1b0e41 0x7c62ca842f13f6)) (q (w 0x355a193c7b707c5 0xc9a3dbccaf181a 0x4c6d24c0d872e 0x36e2654c27b114a) (w 0x2ad268ec0151676 0x2a2e3818dbf1516 0x178e00a8a4f0bc5 0x229456a83971516))) (q (q (w 0x10bc224844704f6 0x293c3db8c60949f 0x178a3dbc42f1a3a 0x11242178ad5072e) (w 0x30346544447888e 0x367c0978d928bc7 0x111c23b85e3195e 0x229421787b709e2)) (q (w 0x7c60f8859504f6 0x1c843958c790885 0x10bc2ca81f10dfa 0x111e56c8afc83e3) (w 0x1d7a081c0150205 0x26c05d45e39b5e 0x156c54447b780fa 0x124e00a8492949f)))))) (q (q (q (q (q (w 0x4c5278d73193d 0x154400a873d03e2 0xd544e7844a9517 0x6b256aca8908ea) (w 0x2a2c39041ad854a 0x237e16f88de9517 0x3c44728c3300c5 0x5402640f18182)) (q (w 0x154468d8d42809b 0x1dac026880b1846 0x9ec009842f149e 0x199a472ca8b03e2) (w 0x1d3256cc65706fa 0x544e94c0d9a9e 0x54540863c93a7 0x1b5c09c863a9503))) (q (q (w 0x2eec40584931867 0x94c52788df0ed6 0x2eee54581f111ca 0x327e55a85950bcd) (w 0x1dac2a8804d1999 0x7c40098a8b149e 0x3c405d4ca9802a 0x444cc804d104a)) (q (w 0x207c64e8c79013e 0x2eec64f8a4f1952 0x239408e81f11516 0x7c622886fe81e3) (w 0x11462f28a830db1 0x1192412ccb10da5 0x1192472c0151b92 0x4c5044a4f93f6)))) (q (q (q (w 0x1d02541c7370dfe 0x2e32545c7031412 0x2e3639287210f4e 0x7c621781f10e6d) (w 0x2a1c37181390c89 0x2eee00a8465104a 0x327600a882508c9 0x327e3708b2b0c85)) (q (w 0x30d23fbc7f70dc5 0x34dc08e8a1b018a 0x327c52780150656 0x7c45dd88e5193a) (w 0x101c1f48013085e 0x154407883c111be 0x280414341f1802a 0x33415283970f52))) (q (q (w 0x18f439c8a810e6a 0x1ea62a8873d0db2 0x178e2f18a5518c1 0x7c456a87a91776) (w 0xfa4009842f0aa2 0x18ea0f8c01501e2 0x7c436b87211476 0x5407883e9085e)) (q (w 0x3ac0138c4c83e3 0x49c41740eb8dfe 0x7ac0ce80eb0cba 0x148c39a88ab180a) (w 0x4c39b8a831132 0x1cf430e86ff04f6 0x2e5c6bb40eb802a 0x1e9c190831501d6))))) (q (q (q (q (w 0x1cf436c8739156a 0x112407880130e66 0x3ae00a855103e2 0xc866788a871469) (w 0xfa454584650f4e 0x295467f47a9802a 0x10bc6d0801510aa 0xf6c24d48e587d2)) (q (w 0x1e9c24288c3181a 0x4c21787a911ca 0x15440f8844901e2 0xc8423247a981d6) (w 0x1d12190c01507d2 0xc843d38703150e 0x101c5cb85e28643 0x541e083e9085e))) (q (q (w 0x12245448c0c880f 0x1ea419084070f4e 0x4c217855101d6 0x2e340f8844901e2) (w 0x3c421781f10892 0x182c098862a81d7 0x2b1a078c11f19ca 0x54638411f857a)) (q (w 0x41600a810483e3 0x2bfa190c21b0fe9 0x34ec328440781b2 0x112635b86c1025e) (w 0x31322f1c0d511c5 0x36417a47a98332 0x185c09f89609187 0x1bfc36987090d46)))) (q (q (q (w 0x280606c829891cb 0x166a51ac0c50209 0x29561678a4f853e 0xd561aa834b111d) (w 0xef61de83c11489 0xf063a881690d61 0x1124522c4430d95 0x298e00a8a628893)) (q (w 0x4e435d842f1489 0x291607586c10c62 0x1ada540c3bd0895 0x1122522c0eb148a) (w 0x3ac36086bb085e 0x282437040eb948a 0x5450344498dae 0x2cec6328ce8940f))) (q (q (w 0x110c39b4a45802a 0x2a0e2178a090eae 0x190c544c1390e6d 0x2f7a504ca831412) (w 0x18ec395872106fa 0x112400a842f1412 0x11246e48dce8893 0x1b82224c42f148a)) (q (w 0x1b4a504c6430272 0x10bc4d282bb1a46 0x1de408e85071122 0x1c22224c0eb0892) (w 0x2a0e6538a45975a 0xdec15383f91089 0x78c00a82cf08ca 0x1ce4131891f03ce))))))) (q (q (q (q (q (q (w 0xd04217875f0c8a 0x110c39e41e39506 0x2a0c21781e3184e 0x78c53f86a883c7) (w 0x209437f41e39506 0x191409c873886f7 0x78e21781e288cb 0x78c08e891513f5)) (q (w 0xef4225835501da 0x3ac2248ad511be 0x262437141e3802a 0x78c36f86e70d3e) (w 0xd5426180ed08d6 0xef43b5844b0696 0x2b5440580eb0ab6 0x78e00a88df0892))) (q (q (w 0x78c42883551501 0x3ac2248ad511be 0xd2e613873883c7 0x4bc33543558e7a) (w 0x4bc32743bd8e7a 0xacc46144498d52 0x78e0f180eb104b 0x2116311854d0c35)) (q (w 0x46a46fca290d4d 0x195a4c4c1151baa 0x28a600a86d30f7a 0x3ac2ab83ad00bd) (w 0x14b43b040eb83c6 0x148435a41e38a4e 0x119a53fc1e30d66 0x5420c801506b6)))) (q (q (q (w 0x1066053825686b7 0xf4a083c015020d 0x5423443d3802a 0x42600a810888cf) (w 0xf5a231c01508c5 0x541ec43d7802a 0xf5600a83d487b3 0xd9220dc0150835)) (q (w 0x541b34365802a 0xd8e00a836286cf 0x1ef21b4c01506d1 0x544d44469802a) (w 0x26a600a89dc8f7b 0x2b2a4eec015144d 0x544e44a27802a 0x2a0600a8ae89393))) (q (q (w 0x173a2dec0150b79 0x5407645cf802a 0x2e00a800a81db 0x2a422efc0150bbd) (w 0x542664a8b802a 0x28ee00a8a3a899b 0x15ca548c0151809 0x5452c4573802a)) (q (w 0x2b0e00a8ac294b3 0x27b24dfc015137d 0x543e049ed802a 0x28e600a8a388f83) (w 0x13ba127c015049d 0x5429b44ef802a 0x1eee00a87ba8a6f 0x106a00ac01514b9))))) (q (q (q (q (w 0x63462b4a5d818a 0x2b2e0648104958f 0x11be608846f0c9d 0x3b256ac08f07ad) (w 0xbbc1ec4ae983ba 0x2e36194836487b3 0x11a25efc02708b5 0x8e45d64c058116)) (q (w 0xa7c08f423983d6 0x2acc03a8114981b 0x15d41694ab3813e 0x96429f80ec9823) (w 0x31360138106986b 0x30d608f8c35059d 0x11ea630c02708d1 0x7e40ec8b810346))) (q (q (w 0x4ee09d878298e3 0x231a64ec11d05a1 0x7ac37248c7814e 0x32a65d8870a993f) (w 0xd9a0eac14903a9 0x2242344cb1807a 0x339603580fa999b 0x11a242bc18d10ad)) (q (w 0x33a605086691b52 0x1cec57e8bf10112 0x22b401385d90dca 0x2fc60f186b31a72) (w 0x1acc04480a919d1 0x33a6372873b03c6 0x7e4302814105a5 0x95c0c6822718ae)))) (q (q (q (w 0x7845f8825919d2 0x15d445681d9004e 0x5dc2ec86e50e76 0x2fc60f186b31a72) (w 0x3ea563c1b7158d 0xdf458e4ce9956a 0x371c17e870b0eba 0x176439d81951156)) (q (w 0x1acc69c817704aa 0x2b1467448ab83c6 0x22cc23d806900e6 0x315c0d081a30376) (w 0x1d24167829f1156 0x9645f886e50aea 0x5dc12a8257044e 0x6ee0f186b31a72))) (q (q (w 0x504334803f0c09 0x2b1c0ee81bb025e 0x1cec12a8257044e 0x1acc69c81770dca) (w 0x17640538bf103c6 0x119a0ddc1e30d66 0x254c38e48ab86ee 0x22ce0f186b3014e)) (q (w 0x22ea563c3ab13c9 0x9643c147c58f8a 0x15d429b846697e3 0x3042674c5690ae2) (w 0xbcc3d3862704da 0x281417e8d4108f6 0x17641bb837d0e16 0x1cec3a4876108ce)))))) (q (q (q (q (w 0x1d7464f88b30dca 0x1c2a64fc1bb0d32 0x14dc2ec837d1a82 0x1cec2b485710aea) (w 0x22cc0dd86990dca 0x1d8464f83e90eba 0x34c05a41bb9a72 0x19a431386470a6f)) (q (w 0x6ec097813f0272 0x78c359873b0dca 0x78e1bb84628377 0x191a459c4dd1845) (w 0x4bc334813911de 0x6ec61148ef823a 0x346e2748c22993f 0x19a4313809711dd))) (q (q (w 0x189a477c12f027e 0x23bc3724d1d812e 0x2ec3b6806291df 0x348e02b80fc80c7) (w 0x1cea69dc4db1845 0x24342b348ef91de 0x134c28f8566921b 0x308a6a7c2b702be)) (q (w 0x369c3134d57857a 0x1044778119028e 0x35dc6d38d1c9aef 0x23bc654869911de) (w 0x51c5594ca98ec2 0xfc41fe871d0c4e 0x2ace3b08ca907d2 0x1cea654c03d1849)))) (q (q (w 0x23e43ac4d1d86fa 0x132c16583290966 0x13d416581bb1846 0x1812259c4db06ca) (w 0x119c385838b0082 0x46c477875d1762 0x33da27ac71d014a 0x7ac03b8c231b7a)) (q (w 0x13d41f4875d07c6 0x1c74052811b004e 0x13d637282bd0376 0x1c7247cc1eb0eb9) (w 0xfa41f88d7787ea 0x366626e8d569b27 0xc6e18d83151369 0x26fe26e8c2f137d))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787965338231586822),(3,5963300801112129927959924936359976),(5,807172572689278726433099333704),(6,1753174),(9,516155),(10,8080583716078418067488),(12,6044430440735662447284741625708582),(16,134706483552362),(38,15436537953),(39,118209916428351),(45,62870562861605474578579596),(46,1035927976296177703),(47,1099011913835569335),(49,37887480728195765903539943364824760456),(63,7859258829188887683222),(73,8295720949409932432608761187901454),(88,12416393279),(90,824246153520562329),(91,7600842272125008134288),(94,65288783368158364753363089),(95,7416487435122425118868),(117,1094496220117393614),(118,11677450286),(120,86871888822305),(124,8117346603139205382289),(129,279240771163602966),(130,279240771163602958),(131,279240771163570190),(132,279240221072211982),(133,16376553623),(134,68914675383287264176119945),(135,810743601982406719),(136,8523413693780991590574),(143,508942496047685664),(150,86871620321313),(155,85771571437601),(157,292764765258981393),(168,6899870507521614798998),(170,194621209395299),(171,14647165183078376472610),(172,8670992152169519866010),(181,7600761199081552486428),(182,10847144907794660253702),(183,12550840477),(188,1040455772025569454),(189,128658296397888),(190,8486322025807343861928),(197,945838393240854617),(201,292766414593564689),(205,549504033309417534),(207,1360508812254935739502189928356846109486022690),(214,292766415130460189),(217,102816619380797),(221,16241320050),(222,1067478468093370536),(224,7600864798369817772176),(228,34760712756848120325087279),(234,7969822188495894134929),(241,114905475416152),(246,1040432681274695831),(248,819722209773486142),(254,14497276083),(258,1378164161762459699),(259,1378164162030895155),(264,133605830910133),(273,2454463750349346649189708462620738),(274,129206509478058),(284,294663884419202946561789394975),(294,8671005662968670707854),(295,8486326499166240120864),(297,86871888371745),(302,11053922031468704976763639736124109587891098009634),(306,1058472918575931567),(308,1062978719374221482),(309,1040455770481934478),(313,101717040857255),(314,116011027480730),(315,87421510402063),(321,8255234144),(322,549472143847866410),(323,549472143847866394),(324,481918149437243418),(325,549471593488007194),(326,10603716638),(348,127008760987814),(352,1058472916629209118),(353,842269349196808334),(354,409860003831472142),(366,14794739153262386675778),(370,119310770569368),(376,54168495291984462241727274477375045704),(377,1058460275534569670),(378,133603280773274),(385,70730646931632093518160014),(386,62266542601553249636319264),(387,7748434238013682426006),(395,133601266884638),(396,4501298320399321505818),(397,1058466323519627465),(398,4464503913093844484121),(399,65289705903524282327285908),(400,1094503364862263450),(401,55616786528941771532173456),(403,1094498968762245330),(406,32039412254177977467748358),(407,12175328519691929477130),(412,788217906391629969),(413,1053962723422486682),(414,579425459663930110099156361358),(419,32947139713123221101887532),(421,4464544447139758333984),(426,432381302046842912),(429,302090920856209824533436432410),(433,495439944778072134),(434,495439944778072078),(435,495439944778039310),(436,495439394686681102),(437,118208238706830),(444,1094503916765667511),(445,113260167282721),(458,995409330659524750),(461,1522279351986061395),(465,932341340804661275),(467,1058466322915647630),(473,517946946456313882),(477,8412692696942356586638),(478,86869472190497),(480,1035927977369919527),(483,1103511116020621519),(484,1058466323049865375),(489,531473140380483654),(490,531473140380483606),(491,531473140380385302),(492,4353895519991332724758),(496,8412683686993852940441),(502,8966176069101918019757),(506,127008090284239),(513,119309226336310),(514,129207382008015),(515,1094478076094898333),(522,125908511481958),(523,126454038265912),(524,118209782366374),(525,549489187821797402),(528,2398355985747641892881),(530,129207784399021),(531,120410952958111),(541,247616118703174372530829410332),(543,1026942225773822109),(545,508960090381475872),(547,571983612963129057768875982880),(548,819741997962543137),(550,981870487184056384),(551,436899747228549137),(552,10201727009),(553,436881601528569878),(554,4501415429385480650778),(555,3837386685927263756335),(556,391843406298734606),(557,463918595744325646),(558,1099011915513651410),(559,2914864812663677116438),(561,53332488683600),(562,85769423691809),(563,53332220182560),(564,292751570045681678),(566,932347937874485393),(567,963870386419859479),(568,87421711753358),(569,4243188036150737166358),(571,15705358563),(572,16242229475),(573,16242262243),(574,16443400371),(577,66528373153880),(583,16309248157),(584,117570471175457090184601610),(585,64878568759355),(586,4058752127206894788655),(589,127008761389254),(591,102816753819818),(596,14161477815),(599,15638003880),(601,4908625408567767548273741520953358),(602,851216067862134832),(603,486447588594638895),(604,1053959973032124502),(614,64878568890427),(615,1089988770051088473),(618,130307833036972),(629,119687788712478638835613742),(631,2474746159650508610282520186388512),(632,113260301500449),(633,133605428519099),(634,4908882914001316108722140235874351),(640,8966176092743230144678),(642,1058432781971808286),(643,12215107647),(644,4464580493531110973495),(651,1675403390463148084),(652,544971292731129894),(653,133605092925618),(655,134706416484532),(666,123314861355260900778098742),(667,100615985537177),(668,70730683775565250262589585),(671,127005942538415),(674,55314923963835207737901088),(681,14610375311811408511034),(694,4538408002222662737952),(697,64878367170607),(699,129207784546474),(701,3800425643785434161174),(702,1035945575864393792),(703,1751936541212622854),(704,1035945575932575886),(705,14315123789751604543522),(706,282280554242613596177798856738),(707,1823994135250550790),(708,1842008533760032774),(709,680093575471693855),(712,3318037),(713,14499591230488700059682),(714,133605160050847),(715,3187043),(716,963869287847886934),(717,12617998506),(718,33248374904214966652682271),(720,3350823),(721,11031603344631304355874),(722,3186995),(723,14315123807345938333762),(725,391843406298734618),(726,117660227395642),(727,3187015),(728,14647165200672710262850),(729,3252579),(730,14942313105852063088706),(731,15052993570294320398402),(732,3579078213603831308302),(733,118761685827735),(734,149741855744620889021833260342896732192834),(738,100616052662426),(739,508960089509019662),(740,414381198463688735),(741,3579024168757156331537),(742,1089990970416521294),(743,63229301415995),(744,1058448728514674830),(745,396364600662482975),(746,4464621029226963206169),(748,16242098295),(749,436896997308817433),(750,963872580207853600),(751,63229100089406),(752,720663362091008142),(753,968376734893449369),(754,83572547919905),(755,125904685375521),(756,117661569572942),(757,8966104026902922125513),(763,117657408823312),(784,128658297176175),(806,1040455772025569327),(826,1040455771153162409),(839,34760196392146287500435482),(841,1094503917570941109),(842,824246703410585742),(850,126458199982199),(862,117660227149882),(893,119861129699418),(903,117658214129692),(905,851216066922414111),(920,299617156619161784526542594073),(945,1094495120471548102),(946,783705507583754289),(947,9664077871),(948,508960089509019718),(949,15436726383),(950,125359158403281),(951,1089999762885664792),(952,113813011112078),(953,1089999768120156262),(954,1094493471136932041),(955,119859250684011),(956,102816552321087),(957,8375353294700285845542),(958,1058459725644046478),(959,15436464239),(960,103366643826715),(961,292764765259038737),(962,1058459725644292241),(963,118761685926041),(964,35667370426252419142180911),(965,1035930730914758806),(966,932355637073027214),(967,126451421356128),(968,126454038577241),(969,16309305499),(970,65893320069427428306984982),(971,10201464921),(972,12617998487),(973,1040456873416392902),(974,837722313356206107),(975,119311240405144),(976,1094503917638443206),(977,120410617389210),(978,4464621029225822289967),(979,1026940026482163865),(980,6309142291667310993422),(981,113259362132049),(982,4464404833901572522009),(983,126458199482487),(984,15435948139),(985,1053944579131490446),(986,7600878270131204579382),(987,7969961801733878521992),(988,87971601817742),(989,531485235276660795),(990,508960090112655377),(991,6161744005855139651682),(992,549504033309384766),(993,6641602578036832870431),(994,8486470661088258408598),(995,508963937866612783),(996,1058466873409683663),(997,1094495670428688586),(998,8523422700980246069390),(999,8412692695292820635790),(1000,1026937277300465809),(1001,8043618172537729196065),(1002,133603012305049),(1003,65894353100627797011603536),(1004,8966158066798841749654),(1005,8634058125027915120782),(1006,932346290217803935),(1007,33249260347934903160397866),(1008,100612830650426),(1009,932333094467453073),(1010,995357646566055968),(1011,15436791927),(1012,4169256928722756689952),(1013,981870488190722141),(1014,133605428519071),(1015,8966144560948835704986),(1016,3210012722241076453390),(1017,103366643826847),(1018,1053945129088696474),(1019,85769423659067),(1020,544988886527975456),(1021,4464643554371925893176),(1022,3712052376354677155896754998345754),(1023,87421577068602),(1024,101167352135833),(1025,8966176092744169619654),(1026,12349530278),(1027,12214788183),(1028,14362787959),(1029,15436529783),(1030,436899747228549145),(1031,71032804604059206840533146),(1032,120410952949902),(1033,103916131229862),(1034,10604380193),(1035,102266258858047),(1036,119855022694464),(1037,128657021952174),(1038,8080642281020750913695),(1039,981868288160776225),(1040,968374535870169230),(1041,34156212980577554080808998),(1042,16308986013),(1043,4464643552723061112888),(1044,544997684231733304),(1045,14430150809),(1046,1044962122311065775),(1047,3357663238224448061471),(1048,103914385440826),(1049,102816283861146),(1050,968361891486441614),(1051,4464621029226963197977),(1052,932341340871843994),(1053,73449991975806940406603832),(1054,292766965087731744),(1055,133605831172279),(1056,4464548962835691593760),(1057,86322065391674),(1058,1053962169773678616),(1059,1040449725382910154),(1060,120410416455834),(1061,8043496567099238236206),(1062,34456821090472030252384262),(1063,409860003831472150),(1064,12215238719),(1065,120410684514446),(1066,113261912449102),(1067,100617193644201),(1068,117659958960192),(1069,4058639516323945988113),(1070,1040432131183337622),(1071,125359158419656),(1072,117659958714422),(1073,7600743148397011410975),(1074,12214599737),(1075,14362271840),(1076,117658348347422),(1077,100066162303006),(1078,113260301770782),(1079,13825335360),(1080,103366643802285),(1081,68915671633582329186009230),(1082,120407261962393),(1083,102815075917977),(1084,4464643520833666670617),(1085,15705358447),(1086,133606032556210),(1087,16309330098),(1088,986391133402873998),(1089,34156212980569307139530766),(1090,8080642281021287686286),(1091,120410080534685),(1092,8670811988390934077609),(1093,396364601467789343),(1094,100065155334207),(1095,1062978718233223343),(1096,12214599743),(1097,932341340804694166),(1098,16241320000),(1099,12214788160),(1100,12214788192),(1101,133055269232704),(1102,1094504467595583658),(1103,118209849516210),(1104,1094503917571162290),(1105,968388282987126926),(1106,128657491705979),(1107,963872585039945786),(1108,128653464559646),(1109,114905475383328),(1110,1040432130981970062),(1111,133605831139506),(1112,8486340029205837258813),(1113,549504033309048879),(1114,113257147269167),(1115,113261375512640),(1116,11678236735),(1117,1035946125889749142),(1118,8412710711340798935190),(1119,2398355985748178763801),(1120,1094498968963571890),(1121,133603280773277),(1122,4058499894839288782862),(1123,118761685950647),(1124,571996609764109536384212213782),(1125,15704383591),(1126,8486340030308973068315),(1127,102816686727318),(1128,102816686727321),(1129,977394931881607310),(1130,15704899695),(1131,1044962122311000233),(1132,129206173802669),(1133,544999332425170969),(1134,4464404833902378016800),(1135,1053962171786944566),(1136,716158662750707862),(1137,968361341596418201),(1138,927841588997636143),(1139,4353683833214512390166),(1140,8486484158686758821927),(1141,544999333096251417),(1142,103366643761203),(1143,16241279009),(1144,113812742193233),(1145,102816753819802),(1146,8634058125027579388063),(1147,33249407921889691792883726),(1148,1089933786348920879),(1149,4169459615997507272721),(1150,1819521877275213875),(1151,12214255646),(1152,797172872333721632),(1153,35665710034614559717924886),(1154,851216067862134816),(1155,986403779665871002),(1156,83567246254135),(1157,1053944579064004651),(1158,8929287102147990094003),(1159,436896998114123801),(1160,990912328639144095),(1161,133605831139511),(1162,118210050654367),(1163,33249260347934903093248014),(1164,1058470170803519662),(1165,508966138500882511),(1166,837756402579406875),(1167,4464404833902042415136),(1168,103366643630231),(1169,846779544954421390),(1170,96216797241383),(1171,2398355985198490058781),(1172,1049400842967154736),(1173,1058448728581857422),(1174,4169459615996366561327),(1175,819740898450939932),(1176,8929061900173704495227),(1177,8412701699742960402574),(1178,711635265403674654),(1179,8966144560948835467414),(1180,1058470172078719165),(1181,36876591447815424003498039),(1182,1026941125658230984),(1183,120410617757855),(1184,120410953302203),(1185,927828388952268815),(1186,1053944579802652841),(1187,4353683833214512390169),(1188,4353868498943659786262),(1189,481935193277063238),(1190,120960977617083),(1191,119859250684016),(1192,1026941125658214554),(1193,16241320023),(1194,702645111263797276),(1195,96218677321870),(1196,436897547735916576),(1197,2398355985748245864473),(1198,133056612311163),(1199,7637677213477405655183),(1200,4169256924873861890073),(1201,601708682971479263127449272524),(1202,87421577265242),(1203,1058466323049865370),(1204,4464630029828476837910),(1205,56523849801464235422056480),(1206,95667175825457),(1207,128656685785135),(1208,292766964819157017),(1209,100065759199289),(1210,102816485359786),(1211,972895730905194646),(1212,134702590918808),(1213,1094495120404332698),(1214,1040449725315760270),(1215,102816283967639),(1216,8412710711340798976150),(1217,118211594494102),(1218,12550774954),(1219,986391134678106271),(1220,6457076583911337951382),(1221,129207784300717),(1222,12416557208),(1223,120410617782426),(1224,544997684567400496),(1225,981868288160776281),(1226,126456253759655),(1227,1035928531555958934),(1228,96218006151313),(1229,1035928531287408799),(1230,1103448437078818872),(1231,73449991975806942420074552),(1232,1094477526070509718),(1233,1094477526070542490),(1234,12215115830),(1235,1040450275608510671),(1236,265729972281516054),(1237,1094495120471548054),(1238,129207314784410),(1239,1094498968963555482),(1240,292766414593589277),(1241,553978492321464352),(1242,1058466322915647686),(1243,4538335941879778246681),(1244,6715263390866586460175),(1245,63173938059685388611739663),(1246,968389930844643440),(1247,26254646520889088074281072524267872281),(1248,3210026236888182112281),(1249,1094498968359362743),(1250,806210858115325990),(1251,101167352160409),(1252,544998784213147710),(1253,1053963273782280396),(1254,986391685037965471),(1255,133605831139541),(1256,56826413414915290053197854),(1257,265729972281491478),(1258,2914864804417272758289),(1259,3357699264821437128733),(1260,481939042305957930),(1261,3578947591070816616470),(1262,549499633517707319),(1263,133605831123122),(1264,52896777140671973016698912),(1265,68916704768358342830153928),(1266,1040449725517127830),(1267,1094490172064940138),(1268,4464404833902377828377),(1269,896278454763905098),(1270,549505682375499838),(1271,129207784661197),(1272,129207784562893),(1273,788217356233130129),(1274,932332544308986001),(1275,788217906391285776),(1276,1099011914909311159),(1277,10604478497),(1278,986376289995956366),(1279,810742502202261534),(1280,103366643826845),(1281,4464503914743112024095),(1282,127008761372879),(1283,2914878315216154837009),(1284,1053928081825996833),(1285,1053945129424240794),(1286,1067478470241165512),(1287,4464404830053214715921),(1288,3579064710501799034897),(1289,1053962721878794414),(1290,118210050842790),(1291,1094503917235355818),(1292,680106771759169623),(1293,824246703410593945),(1294,12214329398),(1295,680106769611423799),(1296,5718882510104550432793),(1297,544997684231815238),(1298,4501442453732627988506),(1299,1012668200547315341821214998551),(1300,7600770169992560951310),(1301,4464621031976145264719),(1302,127008090284233),(1303,87421510402081),(1304,133605160050871),(1305,83571004612695),(1306,698092029250625550),(1307,10201276503),(1308,117655663566870),(1309,436899747295928349),(1310,4243016880121228550169),(1311,14362542169),(1312,4464643547774251884569),(1313,846779546229530781),(1314,7600409874877156548640),(1315,414381198463688733),(1316,1094492921246490777),(1317,100616455323807),(1318,4169450602749730758703),(1319,12550750269),(1320,1094501717474140310),(1321,824256049930616982),(1322,6899847931242314399776),(1323,986391685037818015),(1324,2231305244577956660812670629576735),(1325,8560329705974331457736),(1326,698125018559299658),(1327,133605831098555),(1328,3948013091778883608607),(1329,247715023881977881),(1330,113812809629815),(1331,87971601817753),(1332,2398355985748245848089),(1333,936862535235526815),(1334,549505682375163959),(1335,10671595673),(1336,4464643554371321733145),(1337,1094503916161851570),(1338,8707921672962785788108),(1339,101167352135839),(1340,133603012305055),(1341,66196621566123641020866714),(1342,4169459592354651783182),(1343,16241836151),(1344,534855082600846817327569305679),(1345,7600878256385832640544),(1346,465521978620906287563681423374),(1347,4501537040870077489214),(1348,1053900591283314717),(1349,517974437468495934),(1350,118208238706845),(1351,1026942225639629000),(1352,12483674158),(1353,391843957598208031),(1354,806192165813674015),(1355,69823878784448976383066262),(1356,1094495670428696791),(1357,3210089283435748392991),(1358,436899197137412125),(1359,436884901942657053),(1360,8966113030801762697370),(1361,3210012709596625575950),(1362,66499000698512643587309599),(1363,698105774689484831),(1364,133605361270971),(1365,102816619511962),(1366,1044962121573015718),(1367,8670987648019868377263),(1368,120960977158219),(1369,599215573153994989485628858433),(1370,125359158263965),(1371,8375371313497579864114),(1372,14497276102),(1373,1058448729051619482),(1374,824258249557745814),(1375,1094504467595583690),(1376,133605830860978),(1377,62266099888694983078969366),(1378,127008761258150),(1379,1040451924875927702),(1380,120407194804366),(1381,2287661995112265916430),(1382,130305953980587),(1383,8560329705972183711912),(1384,113261912383542),(1385,968370137823649937),(1386,4353827965996116664345),(1387,33551270572527260010799121),(1388,927828391167139870),(1389,8633927509641927180442),(1390,1094477526137757862),(1391,120960977658043),(1392,986391685037965469),(1393,725141666776154159),(1394,16376553698),(1395,1094501167718318230),(1396,792724803412279342),(1397,66499000144567690397483039),(1398,14765744330),(1399,120960977617053),(1400,6899884020519520125071),(1401,102816619479190),(1402,65288746528717261354746001),(1403,436896997979717657),(1404,119854217388122),(1405,5571353593511147724826),(1406,1040432681274695830),(1407,1094478076094898330),(1408,15906332842),(1409,932332544577454225),(1410,100615985512590),(1411,1058466323519676623),(1412,120960977592525),(1413,6715299425711926149152),(1414,1044962121573064870),(1415,117269494144196338226946082),(1416,127008023109721),(1417,8412701696994047139994),(1418,8080642292014457733263),(1419,752164363649351735),(1420,1062970472500002995),(1421,100065759207481),(1422,64987511112390551941013536),(1423,14564376781),(1424,3357699267022003896351),(1425,1058448728716075162),(1426,819754099772031039),(1427,133603213525146),(1428,6604483882421463040082),(1429,436899197540114461),(1430,133605428519069),(1431,116561924391024),(1432,127008023109787),(1433,644062579161038879),(1434,102816485294234),(1435,6715425585332478287929),(1436,355810211233259542),(1437,15705161839),(1438,120409073991837),(1439,128655075172406),(1440,133605831155925),(1441,1058449279075868826),(1442,1094503917571219669),(1443,1035927981598785678),(1444,124807925784691),(1445,100066027626524),(1446,990894733097410708),(1447,990895282853224588),(1448,1058470170803527855),(1449,1040428282691272873),(1450,6899884020519587233856),(1451,3579078211952684802062),(1452,517963990832963606),(1453,36876296263881447094837295),(1454,6161743979463571816470),(1455,134156727550135),(1456,134704872964250),(1457,102815008735374),(1458,128107534688406),(1459,98967590600768),(1460,8523422703179806228630),(1461,1040450275608436886),(1462,34156212980577554080808974),(1463,102815008759950),(1464,391843957598109727),(1465,3579078226248483471389),(1466,65289410570967669760229521),(1467,101716571013289),(1468,15772459210),(1469,87421576806458),(1470,436899746691678225),(1471,32342344752912631104413710),(1472,1040455773099507878),(1473,102815075917974),(1474,1089990967195295774),(1475,517946396499173398),(1476,128655075237994),(1477,1094503917638443174),(1478,914291202865094670),(1479,436899747228819481),(1480,990912328639144093),(1481,15638143161),(1482,1089954680358510679),(1483,1094503917571219657),(1484,1094503367748239538),(1485,128656685785167),(1486,71032915316044996990574763),(1487,126456051982423),(1488,927841585306673206),(1489,7600878300365559554063),(1490,788225053955334286),(1491,963869287847886967),(1492,6309281904905026920462),(1493,4353827965996922167366),(1494,508942495779250208),(1495,436899747497443360),(1496,508960090113040416),(1497,4464548950739855573017),(1498,8670996655768945770638),(1499,8707921672960638042284),(1500,103916131229846),(1501,510078448794078675869901717566),(1502,100616052662429),(1503,133602945056927),(1504,5571448188348534546502),(1505,515045623493308057539496787994),(1506,702614872478982169),(1507,927820695659610193),(1508,4501523517975896342554),(1509,1089997561312190569),(1510,6862481561285260869664),(1511,4464621029224748613657),(1512,98967590600824),(1513,968374537145278527),(1514,968375087236792473),(1515,124806650757288),(1516,8412557571359201657000),(1517,129205234262191),(1518,990912328102273181),(1519,644071377401937999),(1520,1094478076094898346),(1521,1040432681274720431),(1522,102816686727334),(1523,133056611442752),(1524,69823878640316744065187990),(1525,103366643867802),(1526,6715051740377945391136),(1527,8486430102296889712670),(1528,833201668345823249),(1529,8375664084311025746090),(1530,119859250683968),(1531,102816485359770),(1532,819743103312715800),(1533,1053941280395296874),(1534,927840490828922958),(1535,8486430115490425069607),(1536,8043483010116975058966),(1537,128658296397871),(1538,2398324445156013711374),(1539,981870484633411611),(1540,481917598943272974),(1541,4058499894839288782865),(1542,851242456342454304),(1543,128655343706227),(1544,535964093543481376),(1545,15436046432),(1546,118761685925911),(1547,517946396499173414),(1548,711654509138894875),(1549,128649974259743),(1550,98967590600800),(1551,1035926881885814886),(1552,1035927977906790439),(1553,67078129041470),(1554,4058639521273291726862),(1555,4464621008333423632416),(1556,927794302950825999),(1557,355810761995763743),(1558,10603733055),(1560,4501275802401721540637),(1561,981870487184031777),(1562,69822218100018308717183008),(1563,4464648029931456340016),(1564,70730204155700336661086238),(1565,963853889651212320),(1566,95667712679960),(1567,644064778452729887),(1568,824254950418817166),(1569,133056612221051),(1570,103916399558752),(1571,846779545021571226),(1572,846779545021571229),(1573,436899197539844125),(1574,644048833722179606),(1575,15369650290),(1576,128651115626587),(1577,5276264235127957438502),(1578,1089999766509543502),(1579,1089970077414260850),(1580,6715119293819445829646),(1581,134706483388575),(1582,33247747701406211737231398),(1583,62266395036612806949855264),(1584,644050482989621270),(1585,127008761110703),(1586,1053962173397557326),(1587,13825335343),(1588,819734301381173264),(1589,6715119293819445829658),(1590,819722209773223998),(1591,8670956116771672571968),(1592,599232802376341099175820443793),(1593,981870488190181403),(1594,2398355983549021290525),(1595,123314123386407213708361757),(1596,981871586695659553),(1597,127005942538409),(1598,3357573159633824243729),(1599,100066028085276),(1600,8043068678951256973326),(1601,3579060199205053390874),(1602,8043744286519219970071),(1603,436884901741330463),(1604,33550089850289508216733711),(1605,133605897912431),(1606,6863008500583537827867),(1607,66498483964537087903039633),(1608,6789108968389319205000),(1609,8117382631936224346265),(1610,69519949783159397037760543),(1611,133054732361806),(1612,113259361976353),(1613,56826413405859704702500895),(1614,725115278295793712),(1615,1089938187684266046),(1616,1089999763288317982),(1617,128657491189872),(1618,6973711525362110013470),(1619,927841584031473721),(1620,4058639521273291857951),(1621,103915124400186),(1622,292766964349526048),(1623,126454441369630),(1624,4058644027621698297887),(1625,36876591447815424607707186),(1626,1035914782559707169),(1627,128653464518689),(1628,8043298378478862729238),(1629,927843786075037774),(1630,8043492070646436339745),(1631,102262836715584),(1632,1026919682966642856),(1633,1089971175985963038),(1634,126456051982451),(1635,8633913994994351669371),(1636,133056611958907),(1637,1089999767046414422),(1638,680079280008585230),(1639,1053955574985613390),(1640,36574359938868021761269782),(1641,1053944575439527979),(1642,119858982215770),(1643,128655343706232),(1644,1053944577990287390),(1645,128657491189880),(1646,1053944579600900150),(1647,1053944574902657067),(1648,7600896314764337471503),(1649,1089973375009251358),(1650,8117517755318208249996),(1651,981886983952359454),(1652,299617459219596615550576746528),(1653,102266796171322),(1654,14362271856),(1655,5829603520688892936218),(1656,83570400698401),(1657,133053390217307),(1658,83569393541151),(1659,133055538217083),(1660,711652310518341665),(1661,981886983549706264),(1662,7986872375),(1663,12214788208),(1664,1089990966792642584),(1665,981886985562972214),(1666,842260002139545633),(1667,684612570140893207),(1668,98967590600816),(1669,1035889492785487943),(1670,932332544376094865),(1671,927825092632322126),(1672,981883686357368922),(1673,837753100084912186),(1674,810742502202146832),(1675,1035894442332856384),(1676,837748703783444496),(1677,549504031027347503),(1678,1089933789570408527),(1679,702645112270495777),(1680,846779545692659869),(1681,544756790596415182150296567953),(1682,71032509456154024601141306),(1683,8670987648569691291822),(1684,128655343706224),(1685,5718927546100824137750),(1686,1053968769125146726),(1687,8523418197380820164758),(1688,128653061865505),(1689,8966158069548157657238),(1690,126456320417850),(1691,53332488683552),(1692,16242229367),(1693,549504033309188158),(1694,7986897008),(1695,126451824091248),(1696,1040450275608486038),(1697,981897980947685454),(1698,968390482211307670),(1699,4169401060405050613791),(1700,8043618117555973234715),(1701,128656685785152),(1702,810742502202245148),(1703,8929282598548362600605),(1704,963853890657984601),(1705,126458199466096),(1706,7896044216647773003834),(1707,549504033107746863),(1708,120408805474463),(1709,119857371365409),(1710,837753101829955608),(1711,1089973374606598168),(1712,1053944577587634200),(1713,981886983012835344),(1714,711654510547968025),(1715,4169428079254035374094),(1716,133605830836375),(1717,8634040099081110380633),(1718,102815075917981),(1719,67078129041467),(1720,4464630033127280664598),(1721,126457662529632),(1722,968376736504078399),(1723,8929264581950493835350),(1724,1035947773545898086),(1725,126456320352314),(1726,15435948128),(1727,963869287847886937),(1728,133053390217312),(1729,102262836715632),(1730,14362214489),(1731,102262836756595),(1732,133053390217336),(1733,102816619405466),(1734,128651115626555),(1735,128655343706208),(1736,126457662529600),(1737,73148535414758769852948569),(1738,2914864813214439653393),(1739,118210050850999),(1740,549504033309073455),(1741,15436021871),(1742,549499634591449143),(1743,15436013632),(1745,120411020517559),(1747,4464621008332886638617),(1748,86871619936289),(1749,126456051982448),(1750,53332488618016),(1752,837753100084658209),(1753,8966153550553756844182),(1754,981897974974726225),(1755,824246153520562321),(1758,463043377573797680209449050126),(1760,102815008759953),(1761,6419876808651683659807),(1762,16308986007),(1763,116010759012502),(1765,1035930730914758815),(1766,127008962429102),(1769,102816619372607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25d25f2c17117c9 0x25d63a48c5717b2 0x257e08d895f0229 0x4c35b80df1125) (w 0x30be1fb86e697b3 0x17c26d0c8f304f1 0x8544bf4b7f96fe 0x3696092861292ff)) (q (w 0x22e21bac7db06e9 0x4c35b850717ca 0x4c5aa86b697cb 0x1bc03688b917ca) (w 0x2f9602686d896ab 0x4c35b8b55119d 0x5dc5f24b558a0e 0x141c12b85071172))) (q (q (w 0x141c00986b7042a 0x42c28a88da9173 0x22412c89690dca 0x1b5437380b10c26) (w 0x22e4124824b0832 0x1b92283cb550a0e 0x157c4a648db92d2 0x1c43cc85070dae)) (q (w 0x141e00986b71172 0x1b6245cc1a7168d 0x10bc08e8613101a 0x1de404b8071129a) (w 0x141c00986b70146 0x236c41d86e6901b 0x184c373897307ee 0x1c404b880d0dae)))) (q (q (q (w 0x22428380a300de 0x20ee1f98bb0901b 0x5d45dc81b9021d 0x26844d18aff02ee) (w 0x25a60ba8af291b7 0x1b745f488f316ce 0x1adc406850701c6 0x6e45554b558026)) (q (w 0x1adc0718b5517d6 0x2d565f285070026 0x47436c83f11421 0x223401f85f1022a) (w 0x38c08d8b5510a2 0x141c40680130d6e 0x1b8a508c6d70dce 0x2e0c35b43818702))) (q (q (w 0x1f5c5aac5070026 0x20341e585070db2 0xe061c08a110812 0x2d52251c1770945) (w 0x312c31947d7901a 0x51c0a286d91466 0x1f5c5088507023a 0x1f5c1c085f08faf)) (q (w 0x141c4068bd88703 0x5d40588da08faf 0x13410a8af304a2 0x1f5c42886d901be) (w 0x4c35b83810da6 0xe06373880d0a0e 0x1f5e013803f16fd 0x2036283801316f5))))) (q (q (q (q (w 0x141c1c08d750da9 0xcea508c0130d6e 0x2942834b559126 0x17525bdc3810daa) (w 0x1ada5bfc6e712e6 0x1bc283801316c6 0xdfe1bf8b1c9707 0x223401f80770be2)) (q (w 0x1b5448a811d1706 0x4c35b85070702 0x2844428806f0db2 0x2dee5bd811a9423) (w 0x28445e9888d101a 0x203628383810daa 0x1b8440687d70db1 0x214453d86d71646))) (q (q (w 0xe0436a8a1117a6 0x2dec00986b70a0e 0x1adc28380df0a0e 0x152461143818026) (w 0x1f5e195841a8a0f 0x2a4a406c3771295 0x3394214488d8406 0x23c34f4a1181b6)) (q (w 0x2c6c4b94a7b8c26 0x2a4e15283b292e7 0x308a5bdc82d01d9 0x30b41c04b838a8e) (w 0x214642880ec97b3 0xd26261834914e9 0x29d6009854b1845 0x2952625c5e91845)))) (q (q (q (w 0x329c3694ce5834e 0x2cec23a876a9b43 0x2e960d18ba49b5f 0x308a6dccbd91845) (w 0x10bc69b4dbb9012 0x372601381049b7f 0x30426e7c07d01e9 0xe2c6d64c118476)) (q (w 0x29560d08a549ba3 0x26ca6eac1a50b35 0x11bc2344dd7853e 0x41401385d09bb3) (w 0x37762718c229bb7 0xa5a6efc04106e5 0x139c6114de18356 0x1f7e27387de9bc7))) (q (q (w 0x1de600987790d39 0x379637285490dad 0x291a6f3c06f1645 0x4744ac4a47886a) (w 0xe141c485a692b3 0xdcc18a8a8e870b 0x30243ab4a8f86e2 0x37ae08286669bd3)) (q (w 0x3fc6168121124d 0x5dc0268738985b 0x37be43d8c229bdb 0x7645bb81bf1a11) (w 0x37b45794df1845a 0x9bc1388d089bdb 0x37d60518dec9be7 0x2243a28c4d10e5)))))) (q (q (q (q (q (w 0x37d4333812717b2 0x37b412586e30c4a 0x28844794df59be6 0x1c6c3338bd9024e) (w 0x37d437184190146 0x18946f682490496 0x37c414b4a219be6 0x92c1248a210342)) (q (w 0x11dc4e142499bda 0x69c56e817700e2 0x9246f6897f1443 0x37c45c1875c9be3) (w 0x7b443d4b838eae 0x9266f682491706 0x2e0e6f681a712fd 0x14ac5c18bd90491))) (q (q (w 0x1d746f680a70e36 0x9266f680a31be2 0x1ada5c1ccbd0dad 0x308a65ec6cf04c6) (w 0x10b26f6cbd91152 0x4843244df180e6 0x14946114df58dce 0x1cac06886ca9bef)) (q (w 0x1b9461387609bf3 0x33d436c4dfb8d66 0x2f64051889099eb 0x152439d48919846) (w 0x1564214810b0e42 0x2244038806d0abe 0x1bc03686c10532 0x37f62968d6e9123)))) (q (q (q (w 0x1d4a56ac3f715a9 0xbc26ffc4d91b26 0x5546c987531796 0x16bc2cb83f10376) (w 0x1d1c37b83f90b4e 0x1c2c6ff83830616 0x34da178c76106fa 0x1f3438e430b87e2)) (q (w 0x165e45980ec87f3 0x1d24044809507f1 0x37fe2b581ce87f3 0xf46ff827f1079) (w 0x37fe164828c84ff 0x41213fc1eb04fd 0x4c13f4e018026 0xeac22c871c84ff))) (q (q (w 0x39440d833a9c07 0x381e1f88bb09c0b 0x2f72704c4cf1761 0x11145764bdd888a) (w 0xeac3d14e0b99ee 0x119a706ccf701b6 0x1d7468e873b099e 0x382c19b870b11de)) (q (w 0x347667b8e0d1992 0x29c25bac14916e9 0x210a538cd5f1a26 0x210c4d64e0b99e6) (w 0x12942844e0d85d6 0x382c1d287a29c1f 0x383468e854b19ee 0x1b1467b8cc919e6))))) (q (q (q (q (w 0x382a706cd1d0a96 0x3822705cd1d0a96 0x1b2c6c0812f0756 0xcdc35d87a31062) (w 0x33242228e0b0856 0x382668e854b19ee 0x357c6c08bb31b11 0x20c47048ce314de)) (q (w 0x34742a5856f053e 0x8c0a48a709063 0x36242b480fb01ee 0x1adc28f82351086) (w 0x20c42b38d810a2a 0xb7c68e854b19e6 0x332470682e11a9e 0x1dc207dccf7088a))) (q (q (w 0x5240114831866e 0x1e8c0358a1101ee 0x33cc42182df088a 0x111470682e11a9e) (w 0x34742a58cc919ee 0x15b2011c0fb0aba 0x1aea07dc54b1a26 0x1adc09780fb1a4a)) (q (w 0x111467980231b02 0x152c66486cb19ee 0x4fc5d840239a3a 0x1adc6af8d1301f7) (w 0x1aec3658a6f1b02 0x8c6718887066e 0x34742a58cf71992 0x2d0c52680ec8047)))) (q (q (q (w 0x132c06a82b30ade 0x379425f8bdc8adb 0x152439544bf97ce 0x221c621856d0eba) (w 0xa6c25f8359159a 0x15b601180d50566 0x15ac2fc88fb0e55 0xa6c25f896d0996)) (q (w 0x3541598c431686 0x50c5ca84f4897f 0x18143ae8c470f7a 0x2c0c25f854911de) (w 0x310c5a180ed0b9a 0x354159856b0ade 0x2e4225fc56d0046 0xa6425f844500ee))) (q (q (w 0x12fe01182b301aa 0x2e4448683bf0acd 0x2c2a1dfc2b3088a 0x37944b6856f042a) (w 0x311c08e81450286 0x12fc1df8c431686 0x8c15980d50532 0x315c2a48d10877f)) (q (w 0x10362068364897f 0x12ca27ac5650b35 0x6142e844b3807a 0x166a2b6c1a703b6) (w 0x15bc5ab86470566 0x310c0d3873b0e5a 0x2714359484399ee 0xab44ba82970ec2))))))) (q (q (q (q (q (q (w 0x59c0d3856d02be 0x310c42180270ba2 0x26140b248fb99ee 0x210c013856d11f6) (w 0x33dc62181a70e92 0x23ee0d389849087 0x11e414f890116a5 0x181455781410b36)) (q (w 0x15bc2b6803f008a 0x33dc62181a70e76 0x33dc47d84be921b 0xab42cd48fb9886) (w 0x210c334890d11f6 0x210e6218cf7034e 0x191c47dc4351ba1 0x19a43028141077e))) (q (q (w 0x210c559873a877f 0x19a439d872d077e 0xacc69043bf8eba 0x4bc2b782d0921b) (w 0x3b447c8cf7149e 0x1cec1df856f1086 0xbc6178875c92eb 0x16dc01880370b11)) (q (w 0x19ec2b58431039e 0x23e439687470dee 0xefc2b7884301da 0xe1c1c189750332) (w 0xbc469b873b0eba 0xefc0978c430962 0x35dc5e542f18e76 0x119c27b83e907e2)))) (q (q (q (w 0x15ac25987610b9a 0x15bc42180ed11f2 0x1d7439d83bf025e 0x18ea178cde505e2) (w 0x4ac09a865b121a 0x356c06f8338877f 0xbc42a483bf0bf2 0x47467b8c43034e)) (q (w 0x11e455743bf9bca 0x69c0fd804316a6 0x2c0444745cd8ada 0x310c0d385c70652) (w 0x1524390872b19ee 0x166a33dc02705e2 0x19ec4258b850e26 0xefc6f281a7038a))) (q (q (w 0x33dc62182f10a92 0xab415884be877f 0x85435344bf99ee 0x12fc14b82010a32) (w 0xefc2b685d102ce 0x33dc6218de5034e 0xefe17885490e5e 0x2f6c2fc85cd097d)) (q (w 0x379439583bf03ee 0x310c178854919ee 0x3b46ad8bac877f 0x15246f2856f077e) (w 0x47c39545cd85e2 0x1c4e10a8cf68cf7 0x1cac39782630b99 0x1c4c3538de50b9b))))) (q (q (q (q (w 0x1cba396c2f10a92 0x1a9c6f2856f11ba 0x1cc0378a2f0e26 0x166c14f82f10a92) (w 0x2db2389ccf70e5a 0x9c2b780ed0ad6 0xefc38981991bca 0x1c4e17885490e56)) (q (w 0x1cb617885491ab5 0x33dc2b5856f1509 0x37940f58713004e 0x30342b783bf01da) (w 0x15bc1df80ed0e5a 0xbc42a4872b1bca 0x1d1e06c80f28e5b 0x15ac2b78a351b79))) (q (q (w 0x7a46de484383d6 0x15ac06f8dc10bf2 0xbc42a4856f01da 0x1c4c6f28027077e) (w 0x1c822fcccf70e5a 0xacc521481f903e 0x1fcc14f867a9097 0x1c4c39685f9103e)) (q (w 0xbc42a48cf71bca 0x17e62b783bf01da 0xb4233dc1eb0e55 0x379433d829f103e) (w 0x15242b783bf01da 0x327408c471385e2 0x3b433d8713012e 0xa7c2fc856f077e)))) (q (q (q (w 0x19ee6f282f10a92 0x1c4e138826f1a21 0x1cb667b85f916dd 0x28c3f982930235) (w 0x166c67b867b0bf2 0x25822fcccf70cf6 0x3b43958de5103e 0x1cb4680856f077e)) (q (w 0xbc42a485f90d4e 0x19ee08e81188bf3 0x348a24ac4a70929 0x17e42e6472d80b2) (w 0xbc42a486a71bca 0x49c2b787ac8b9b 0x375438947ad83d6 0x310c4b488d1097e))) (q (q (w 0x33dc2e682f10a92 0x152439085cd009a 0x12fe2e6809905e2 0x3b425f87ad1a01) (w 0x17e45c2856f077e 0x1524397872b1bca 0x82412842f185e2 0xfa45d8420984de)) (q (w 0x7840f58ae8877f 0x222c27d8540897f 0x41a27dc56907e2 0xbc461145cd8596) (w 0x1c4e3bf8c228bf3 0x19743d6c12719e9 0x308a3f9cda90c3a 0x32e436a481f92a6)))))) (q (q (q (q (q (w 0x378c07648f98dca 0x284615e838092eb 0x354439c4a439846 0x293e26e8a42949b) (w 0x1ce22f3c5e70e65 0x1ce23d5c7ab178e 0x1a3c3164a7189ba 0x2a160d384c48d1f)) (q (w 0x1caa559c5211845 0x148c3e04ae988e6 0x2d5e3b58c229603 0x5925b6c5510e41) (w 0x4225c2c18711e6 0x4625c8c0ff1bfe 0x20e6022883900da 0x1a3a5cac2bb0701))) (q (q (w 0x4c34080c501aa 0x37c340468f8d12 0x4c3408beb0026 0x257e051895e978f) (w 0x2c404e8be90099 0xac4159869112be 0x1a3a4afc0130d02 0x38c147868b17a6)) (q (w 0x4c3408bc712be 0x1a1e34686990d0e 0x1a0405188db0f15 0x1a0406f86870026) (w 0x2e54146867f0026 0xa32343ca110d03 0xa32345cb95134a 0x224a347c68b0146)))) (q (q (q (w 0x2c43ee478b81a6 0x11408c878b029a 0x1a1c146868b0d1e 0x2dcc5e98d548d1f) (w 0x1ffc31886bf00e6 0x4740098b6301c2 0x27cc02288930232 0x28c0228119028a)) (q (w 0x1a2c343828d0d1e 0x4c06f86ba8d1f 0xa3408d868f051a 0x1aec57886868f17) (w 0x85412b868f0026 0x1a3c35d878b01be 0x28c345828d0026 0x2f62343c28d0d16))) (q (q (w 0x308c343c68701fe 0xa1e48e82868d17 0xf9a347c29f1765 0x1e2e17e83ad014e) (w 0x42c5af8b8504ad 0x2bfc4d181b9042e 0x119a3eec05f00ea 0x257e00688db87e2)) (q (w 0x206a578c04d0dfd 0x21744fc805f08ea 0x312a02fc24b042e 0x206c63287d907ce) (w 0x217407684dd1c0a 0x2d8e3848687042e 0x6941f681c31139 0x17c118816516c6))))) (q (q (q (q (w 0x1c0c125818715e2 0x25fc0dc879880bf 0x1f5443186568387 0x3b40f582d10146) (w 0x1a1c14f897f1442 0x17c12886d30e12 0x17c1288799042e 0x256c32b405f842e)) (q (w 0xa7c36986870146 0x2ff413886170f32 0x1e64116897f0372 0x17c4d08add04b2) (w 0x218e5eb887c80bf 0x85c4d181b9170a 0x143a116c22d030e 0x256e10b887d8ab2))) (q (q (w 0x2bc624285590fb9 0x322c24c8c5306e9 0x3940cc80ed1b66 0x2bfc5f0887107da) (w 0x1f741188bd715e2 0x9440c38167090a 0x2bfa1f6c21704ae 0xfb45b1c95b0f26)) (q (w 0x1e64578895a87db 0x17e343805f07da 0x94412b822d15fd 0x286c311422d842e) (w 0x47409081310cca 0x247e2b7891e87db 0x1d845e585090505 0xa0e3b9875d17ce)))) (q (q (q (w 0x284a4adc03d1085 0x37ec6218cc9038a 0x1dca578c8ef0eba 0x31543cd8bab05de) (w 0x15a416f884905fe 0x10a41cb895d08f6 0x332c39d83f101ca 0x1d846218cc915be)) (q (w 0x13414186b28ee7 0x2dce0b98ac49093 0x1cec3b982eb1092 0xa645fb82b118ae) (w 0x2b7c03b83a51996 0x3944ae847b0852 0x15bc57880ed1886 0x2dcc14147739992))) (q (q (w 0x1dc62b88bd1996 0x2fac14c86b3041e 0x11ec2af892110e2 0x15bc57880ed01ca) (w 0x257442f84411992 0x1dba141c7731886 0x38c650476f93d2 0x2f9c62183ed0242)) (q (w 0xa0c2a382b30c86 0xe744a843ed9992 0x9c446842e185c2 0xa0c2a382b117f6) (w 0xfb43b78cc9055a 0x1d6c5f3829f0ade 0x24421f6c2830a8e 0x2a24167476f9036)))))))) (q (q (q (q (q (q (q (w 0xa7c2b7875b04c6 0x3324159864317ce 0xa0c2a383ed0d5e 0x1dce2b788dc87db) (w 0x98c6508c1b1759 0x332462186af0ede 0x2f9c2b780ed0eb6 0x284c14185470eae)) (q (w 0x13523b7ccc91886 0x68423e8567069a 0xa6c14c84290856 0x11f6631804c869b) (w 0x310c3b780e50699 0x22f21a6c3ed1992 0x13ec00687990756 0x11041f68cc912ba))) (q (q (w 0x98c39b8c43069a 0xa0c2a3875b0d5e 0x1e645aa44d597ce 0x3284071829900ee) (w 0xfb46648c4309aa 0x151c39b847b08fa 0x284c66443ed8506 0x1aba23ec3ed1886)) (q (w 0xfb4076847d184e 0xd3422286430272 0x1d5c5f38c430ade 0xa0c2a387370eb6) (w 0xd3651082508507 0x1f721f6c9c10cc9 0x2f846f0834d0462 0xab40af87410506)))) (q (q (q (w 0x9c4534862282bf 0x21f223ec56f04b2 0x11f456e817508ee 0xacc3708bfb0c86) (w 0xa7c0af82830562 0x28c1f6871888fb 0x1b844d084190c46 0xd345fd817104e2)) (q (w 0x2f840af856f0342 0xa0c23e8aff018a 0x15ac2ce805e82bf 0x1e644d081670332) (w 0x15bc0af80ed17c2 0x19920afc28308fa 0x11f457f815f01be 0x70c0d5415f8506))) (q (q (w 0x270c23b817712fe 0x2b74128828300e2 0x12240de41ab8506 0x70e6e28282837b) (w 0x16721a6c86302c9 0x1b621f6c56b0ade 0x394116447d8ff6 0x344226ac2830386)) (q (w 0x127e5f0849f0562 0x15bc07683ed00bd 0x127c0cc865b02ce 0x70c0d589a1030e) (w 0x13540af854d0506 0xd3423b8ac087db 0x26840c381a102ee 0xfb40d582830386))))) (q (q (q (q (w 0x26840c384d5093e 0x57c2a681ab0386 0x70c11680df0506 0x153c370415f8506) (w 0xe5c4cf41ab8d6e 0x14421a6c3d50387 0x363435e43ed875e 0x11da24fc00d07e2)) (q (w 0x135646083a91a5e 0xa0c28880e116c1 0x22941d7815f114a 0xf5227dc15f0506) (w 0x167604685478ad2 0x144428a854119ad 0xa0c2b4859d072e 0x13ee0af84fb19b2))) (q (q (w 0x13ea2ceca310505 0x358425c8d6b04da 0x12e60af81ab19ae 0x13ee28883e91339) (w 0x9b425c83a90b3a 0xa0c2b48cd70356 0x12e60af8d61114a 0x12e2311c7a313f5)) (q (w 0x153c36044b99002 0x1c660d58c1b025e 0x335c1f4859d093d 0x15a42a0459d82be) (w 0x335c25c82590edf 0xfb225cc59d02be 0xa0c45284b90a2a 0x1fb466c415f82be)))) (q (q (q (w 0xfb645282830e32 0x12e6318854f0c85 0x4cc6b088751149 0x167608e812319b2) (w 0x167425c844507d9 0x2b821f6cd8f114a 0x157c279459d8566 0x16744fd80e30532)) (q (w 0x282238cc3ed0506 0x1c823eecc330a9a 0x153465b47ed98a2 0x1fb43ee884b18f2) (w 0x2e6a1f6c71907da 0x1a04076471986b2 0x1eb605587ac8d03 0x36da3f6c26f138d))) (q (q (w 0x13a4658480181a6 0x1f7e16387de9037 0x32a215fc2bf1381 0x4c565484989d2) (w 0x21f60938c0490c7 0xb8215ec2bd1045 0x15ec34342e185d2 0x208e16581ce8af7)) (q (w 0x40a48bc4e7122d 0x14ac28349218592 0x267629583d692bb 0x296219ec0450679) (w 0xb2422f49c18026 0xa361468c388593 0x2b0a22fc0ff137d 0x4c3fe49bf8702)))))) (q (q (q (q (q (w 0x111e00984468ffb 0x245a15ec4dd0579 0x4ac5034917858e 0x1f1605387c49387) (w 0x31b222fc12908bd 0x158c21449c78702 0x28fc1ea49e98532 0x14441cb83cb0ad2)) (q (w 0x22414c82830ab2 0x20643704a078236 0xfb42b782cf1033 0xa640af8973053e) (w 0x28241d7833a9413 0x37c1418a07008a 0xfdc133834c940f 0x23c141856919b6))) (q (q (w 0xd36422815f11be 0x21160718adb1399 0x2d521a6ca07069a 0x38c4228097075e) (w 0x20621a6c34d0506 0x15bc14c829f11ba 0x336c0af88df07da 0x1d3a1a6c0df069a)) (q (w 0x35c470474f8a9a 0x151e1f88546908b 0x281e379854f0d71 0x267c45283af0505) (w 0x98c141856907e2 0x57c1a68cdd19ae 0xd340d5834d1b1e 0xe5c2a38d8e869b)))) (q (q (q (w 0x33741a68cd9012a 0xf2c24f454782be 0x151c28885150a82 0x6ac141856904c6) (w 0x127e66b815f19ba 0x151e15882ad17ad 0x282614183af19b5 0xa0a509c88b0d3d)) (q (w 0x34dc39e4a2189e6 0x336c1f68a21085e 0x13cc66d4a2187d2 0x144424f85570506) (w 0x1972504c2831412 0xfb45d84a598ff6 0x98c3588a0907e2 0x28240af8a6990ca))) (q (q (w 0xfc45d886e29513 0x57c43283ed1512 0x24d43274a899412 0x7ec63081dc926b) (w 0x17ec52a8bd702e6 0x2542b783f11386 0x15bc54d80ed0a82 0x21842a049c38ad2)) (q (w 0xf2c2b4847d1386 0x57c2b48a8914b2 0x144c23b851507da 0x127c50485110a3a) (w 0x1aa223ec283069a 0xfc436c49c38616 0x2542b483d514b3 0x16ac062896a9513))))) (q (q (q (q (w 0x127c1f68a890ade 0x25ae23e83971412 0x2184544cbed0d51 0xfb40af896b0796) (w 0x199c5d8865c92d7 0x2a6c1f8865c9537 0x28241a683ed12d6 0x57c5048a6912d7)) (q (w 0x1b641f8888a94d3 0x25ac49a8a690d3e 0xd340af847d072e 0xfb4575447d9412) (w 0x1b624b5c15f0d3e 0x28241f6842f0616 0x57c509496b92d6 0x25ae5048a5912d6))) (q (q (w 0xa0c2b481c31115 0xa0c279849e8387 0xfb40af89c29427 0x270e509842f1412) (w 0x25ac4e182630385 0x107455041c39412 0x16ac01380c50ee2 0x127c1f6828308b2)) (q (w 0xfc4399885f1386 0x70e5098a090386 0x10bc0e1830b0dfd 0x11f450483ed1426) (w 0x175c63a85168387 0xedc18685b50876 0x119c2a18541068a 0x13e42b4856f0616)))) (q (q (q (w 0x194c20483ed0506 0x70c49a865f0caa 0x28241f8815f069a 0x70e1a681c30cba) (w 0xc36332854d0cb5 0x190c1a2c2b31935 0x237c24f83ed13ae 0xd340e1830d02be)) (q (w 0x31d42c243b78a9a 0x9ec13187230cee 0x239c2b7828309f2 0x10ee04a82630ad2) (w 0x3b452a8bf702c9 0xfb42b7817f03ce 0x282440c8263093e 0xedc392815f11be))) (q (q (w 0xaa4167417f8386 0x5fc21d447d8ade 0x16ac062847d123e 0x237c131849f07da) (w 0xc34504881902be 0x5fe0e183b7069a 0xfb40bf83450c75 0x237c1a6830d093e)) (q (w 0x5fe0e183b702be 0x5b42468477115d 0x16142cf823f038e 0x13e42b4856f0b26) (w 0x5b6141817f001a 0x3b465184d503b9 0x9c0b681f503ce 0x40c08280890122))))))) (q (q (q (q (q (q (w 0xb4c15382a903c2 0x341f6856f059e 0x15a4241828302fe 0xfb42b7892682db) (w 0x237c1d4899e8387 0x342b481c302da 0x5b6141815f02fe 0x11dc17d806d12a1)) (q (w 0xea4460876307c6 0xa0c0bf800d10fe 0x15bc60a81028387 0xfa40bf800d07da) (w 0x5fc00683ad02da 0x1464336416d8506 0x57c0b68153029e 0x100442f8ade829f))) (q (q (w 0x98c66e88df0386 0x5fc006887f12e6 0x24da0a9c28302be 0x13ec0e1416d81c2) (w 0x5fc00685690752 0x14420e3c1530506 0x3445283ad18b6 0x71c186828302fe)) (q (w 0x18ea0a7c153029e 0x28020f3c6430a9a 0x71c0f388a50566 0x71e40c814f829e) (w 0x79e0e380e50531 0x14440f3856315bd 0xa0c0bf800d0752 0x53e0a781ab038e)))) (q (q (q (w 0x71e66b8a210385 0xdc20a7c14f19b6 0x53a0f3c771141a 0xb3a11fc8a50f02) (w 0xa7c40c8cdb02a6 0x54e1f6856f047e 0x70c1f4876f038d 0x54c1d485110a2a)) (q (w 0x8fe141817f001a 0x27a466e82671ac1 0x263c28887a7047e 0x54c1d481c3038e) (w 0x3443f814f018a 0x53e141815f02fe 0x17320a9c0cd0c79 0x85c45241c38112))) (q (q (w 0x301c6a4415f82be 0xbe0178d66838f 0x1b0211fc4670db1 0x9b436743459b62) (w 0x6445a9434d8c22 0x34435d43b791ae 0x1f5a1f6c6570dfa 0x344c5d8443b81a2)) (q (w 0x120e1d68a5e88fb 0x2ce224fc18514a5 0xef437344fb8116 0x145e49a866a877b) (w 0x1d7a2b1ccbd0d39 0x1ac42c2c6e304c6 0x167e3cb85408b27 0x1c3439e8bb10ebd))))) (q (q (q (q (w 0x173604d8c908b6b 0xb4a2ebc7a70f6d 0x1dbe3298bd90a2e 0x5c4444818d15b9) (w 0x1e063cb84668ee3 0x1dba3dbcc290cb9 0x258430b476f83d6 0xf438447d78d46)) (q (w 0x13943aa48898cce 0x15343a048af8e1a 0x1d3c474491f8e4a 0x3124186474f82d2) (w 0x229408e87dd025e 0x22943ee82b31032 0x1f7610d814e861b 0x336a474c2f1114a))) (q (q (w 0x237a493cca3184e 0xbc40a782170e9e 0x6f4264474f914a 0x80442e41bd8986) (w 0x11ac23c850312d7 0x136436f499f89f2 0x342c38449c38dc6 0x1ab404a866293af)) (q (w 0x1a742a586b293d3 0x5740b089309403 0x152c372493182c6 0x15443624a098d6e) (w 0xfa451d4a0d8e4a 0x1b6409a85fa9427 0x1b4a09ac1370c7a 0x1b2a09bc6e306fa)))) (q (q (q (w 0xb5c2de4a2186fa 0xd122dec3630686 0x2fd467d813f16da 0x222c3da89e89477) (w 0xf4c5f783d507a6 0x27a63d584668f6b 0x294e36785510e5d 0x19aa4fec14313f9)) (q (w 0x2a452ac60b04da 0x296612c825117aa 0x297e0fc81fb13fd 0x1db403080430519) (w 0x2d3405d8cc3088a 0x1f43cc88251b16 0xacc5ed866101b2 0x1fcc0078a5f13f6))) (q (q (w 0x1d1a146c15b023a 0xa0c559474780fa 0x32940b789d094d3 0x2e620b7c28d13f6) (w 0xa3610c83ad0f16 0x1b224e8c4d90e7d 0x2ea54dc6cb09ae 0x18c205dc0c1045e)) (q (w 0x301c35f80cb1832 0x254e4a985f8845f 0x2a8631b82a50da5 0x3d2559c8b71845) (w 0x1a9a561c07300d2 0x200c2be4acb991a 0x4843224adb85da 0x9b43194ae18cce)))))) (q (q (q (q (q (w 0x2bc609c873c95d7 0x2d3639e81410c0d 0x2d5669c8ae70fcd 0x2dce32481450c0d) (w 0x160a575caeb0c11 0x96c12f8b0f18ba 0x1a2e1ac868a961f 0x2172187c30f068d)) (q (w 0x1e4a1a3c21900da 0x17643f38b9988ea 0xe7c1ff83e29737 0xdf44ac80b89767) (w 0x65c5c988991a8a 0x8ac0348bd111ae 0x144c0d483e907ba 0xeb45ce832708ba))) (q (q (w 0x200c38684831226 0x11d43a682df0666 0x8ae3af889d157e 0xc9e17d8b971571) (w 0x182430e81390c25 0x2566098863c9007 0xbaa55cccef0d51 0x251a583cb070636)) (q (w 0x1b8c2768c2309fa 0xff41c088eb0a86 0x184c3d683fd08ce 0x13f64b9869f0dce) (w 0x14b42a4838112e9 0x2aca3d6c6df0d3e 0x9d44f249758702 0x14b42a487ad12ea)))) (q (q (q (w 0xdfc36c42758d3e 0x1b4c08e829d00ee 0x1eb66a58c2286ff 0x224c01f837f0be1) (w 0x9d608d811504ea 0xe0444981a70f59 0x8fa1bfc52d0a92 0x11ec260884706ee)) (q (w 0x25d41fa811107d2 0xdfc07689170dbe 0x1a7c29682750332 0x9c2a484f90702) (w 0x8fe08a811d0236 0x74a13ac1a51709 0x3b413a86e109c6 0x365c50a816703ae))) (q (q (w 0x9c36e83810332 0x2bca0e9c11b047e 0x9d414e437f8152 0xdfc6cb821504eb) (w 0x2074505437f8dba 0xdfc55581d30dae 0x74e054822d0dca 0xdfe36983af0791)) (q (w 0xca41e4c5c70dc5 0x9c07083af085a 0x1b8a1bfc37f0db2 0x86c591454989b6) (w 0x207643186b68f5b 0xca41e4c3c90db1 0xebc4b3842d0da6 0x27ec40e4917804e))))) (q (q (q (q (w 0x3943198653004e 0xdfe1bf848f122e 0x123e0b484e7092d 0x20761c089c90dad) (w 0x1b8c301812b0ccd 0x2d145cb82ea922f 0x282e46d86e692eb 0xa0a559c8db0da9)) (q (w 0x24ac5a2c14f0436 0x2f1e068841a972f 0x159a5e5cda5020d 0xd6402f4bd58042) (w 0x2f9e1f883d297af 0x199a5f7c1c50e25 0x1cd2015c6030056 0x1c5e38b875511b6))) (q (q (w 0x18720afc15f05e1 0xb9c0124bfb9b4e 0x2bdc38d402582c2 0x3ca602c62517fb) (w 0x246202bc05900ae 0x7ac3e340598666 0x12c42698bd4980f 0x5740b08cc697ab)) (q (w 0x2db65b686c0981b 0x305617889f91419 0x25fc14880710859 0x2f5c14182f1066e) (w 0x394555497f8f32 0x25a64b484789557 0x2fac5dc81651272 0x2aac0d28b790856)))) (q (q (q (w 0xa0c178833712fe 0x2f5c17880e517ae 0x133c0f189b492ff 0xc6c02683f505f2) (w 0x2bb4217885f1b02 0xa0c1788931066e 0x29cc0a741e392fe 0x29ce0f18219075e)) (q (w 0x21745bcc04d16d9 0x2f525ebc97f0432 0x265c23a850f0aae 0x59c15e4557829e) (w 0x6a40dc855697ab 0x25fc10c8a7317ae 0x158426341a983c6 0xebc19b87c90a22))) (q (q (w 0x78e0d48219029e 0x11d42abc97f16f1 0x285c0f18219029e 0x78e0d48219029e) (w 0x131c2adc55b15d9 0x78c14182f1066e 0x1bc6b441a98352 0xbc40af855708ea)) (q (w 0x1b44b341e38352 0x6a40f184c780e2 0xa0c10c814e8353 0x308a0d4c1a903c7) (w 0x319c521455791aa 0x25fe17685da8ac3 0x36720cdc19b0c85 0x33a46ab4a1789b2))))))))) (q (q (q (q (q (q (q (q (w 0xebc5b0850c94e7 0x2d2c6114b618f26 0x12a44974bd798fe 0x1fec31e4c1984b2) (w 0xeb438786390c92 0x306403b850f0a2a 0x13bc32246398c66 0x30662ac82f48ff7)) (q (w 0x135c26d80210c6d 0x8642868bd70c8a 0x144c10d86310aa2 0x14365b0863b0c72) (w 0x18e624e81950571 0xc961928197095d 0x2b9a3eec7dd0971 0x14444f385590f32))) (q (q (w 0x18225ebc3ad0436 0x1924573809b106e 0x154431d4c1b8c82 0x42c03989371602) (w 0x18c460d802113ce 0x1343178b9517ae 0x1914324863f075a 0x143423b84b10c82)) (q (w 0x306e253850897af 0x96457587d5125d 0x2f5c0064c298c92 0x150c31e864907e2) (w 0x2f5e324848d094e 0x2f5c32084750fb9 0x11d40cd47dd8a1a 0x19020cdc7dd0a1a)))) (q (q (q (w 0x18cc614819b17ae 0x37c051822c8337 0x4c3188b4b17b2 0xeb43ec83e68a1b) (w 0x1c3c32080a70fb3 0x14340cd852318fe 0x2f620cdc6450c92 0x18da286cb4b17a6)) (q (w 0x136426d864107ea 0x191c290850d1846 0x66c1d582f10c92 0x26c0c581fd0c8a) (w 0x19241f88955001a 0x2bca0fec63d07d2 0x233c4c680df170a 0x2d2c5ec80a30a1b))) (q (q (w 0x1f7600986310c7e 0x1f7405888d11695 0xa723eec0130c62 0x37c6a682150342) (w 0x28c10488cf04e2 0x2bcc13a87f48413 0x82406f821511a2 0x18fc28680a30c7e)) (q (w 0x13431e42098146 0x28c039885d04eb 0x18f45d886448a1b 0x224c08a8637023a) (w 0x143605181fd0a1a 0x192429088b30c89 0x191c318854b0fba 0x5ac23348cf8336))))) (q (q (q (q (w 0x233e467862c82d7 0x1912104c2090a1a 0x272431d450d89ba 0x47409f860910ea) (w 0x18f428686450fd2 0x1f740cd86470c92 0x14363198209125e 0x18b408e89990269)) (q (w 0x1140b546098a1a 0x46a0b5c1fd007e 0x152c31880e31bce 0x66c32382f10506) (w 0x18f4304816b0ff6 0x19240cd86470a42 0x82449787dd03fa 0x5ae286862d0c66))) (q (q (w 0x152c104c4ef0c79 0x66c32385210c62 0x14363ee81fd0c92 0x66c32385210411) (w 0x7f63ee81fd0c92 0x14340fe8ce50505 0x18cc32287dd0336 0x26457e82748337)) (q (w 0x66c12c8aeb125e 0x233a0cdc6330c92 0x964575892f11a2 0x7f60cd86330c92) (w 0x7f43ee87e90c89 0x27ec319819b0c5a 0x2940b6416b82d6 0x3429681bb0e9a)))) (q (q (q (w 0x1f320b6c5270a66 0x1554115419b8082 0x273c17583ad08ba 0x34293874d064e) (w 0x14b40dd84750a66 0x291a0fec2371016 0x149c0fe875b0656 0x226411b816d19aa)) (q (w 0x37c36780d318fe 0x343e6870d0236 0x149c3a6880b0a66 0x14cc00680a5046e) (w 0x8ae0528a508413 0xeb41f382ed06d1 0xcac0138571014a 0x202c104822b0e1a))) (q (q (w 0x14cc006852d0376 0x335429381fd0eb6 0x19ac0b6c23702da 0x66414541fd8a4e) (w 0x9d661f83728413 0x202a193c42f08c5 0x5141b54463846e 0x54414e436b807e)) (q (w 0x187418e873c82a3 0xacc5f0450d8d52 0x1826026873c8aab 0x95a316c2d10dc9) (w 0x1a6435981710146 0x1b945ec8a110576 0xa740dc8bf702ca 0x4c36687490532)))))) (q (q (q (q (q (w 0xaec10a86b28c67 0x18cc00986cd0dca 0x1b3406f8bd88577 0x327c15dc2bb0026) (w 0xa0c4b382f08c67 0xa0c6ee87588c77 0x1d723eec2bb0376 0x6a461147e99166)) (q (w 0x1a645d6875c8ff7 0x1d82459c6e511de 0x1b9431388b304da 0x1cec1be84b284db) (w 0x12ce34c86e503d6 0x189e141840505e1 0x22ce0728e030c75 0x380401383f908a5))) (q (q (w 0x1b3469380c908f2 0xbc414188ef0e76 0x12cc38581a90d66 0x1d240728bb487f3) (w 0x12cc385828305e2 0x9c45948cf87f2 0x6a435983f9119e 0xbc447784b30e16)) (q (w 0xbc4222862687f3 0x10bc55885c68967 0x12cc385803d1a8e 0xfe4323802301ba) (w 0x1a64372873b05e2 0xaec0dd84dd1846 0x2e3421643f98d32 0x1d72313ca350967)))) (q (q (q (w 0xbc43f443f987f2 0x9b40a388748fd3 0x1812136c3f90cd2 0x1d721fcc26d0842) (w 0x6ec34c82f11b32 0x1a6415d83f90dca 0xc3a1fcc6e511de 0x24b43e383b5036a)) (q (w 0x13740f48dd10f7a 0x1bdc258875d0716 0x18141fc88ef0e76 0x1f7434c86e504da) (w 0x6ec34c87e90d32 0x364c23341b58576 0x1d8426d870b11de 0x7a63ae84d90ea6))) (q (q (w 0x1c741d883f10445 0xdcc17c82fd05d6 0x13b430280430f0a 0xddc1c583870706) (w 0x6ec3a486f703d2 0x1d4c3b084db0e16 0x1cec0da875d09b2 0x7a60728b428377)) (q (w 0x9b63ac84d70eb9 0x2172187cc4d172d 0x14fc02643b1844e 0x6b412c82630d66) (w 0x191c3b088ef036a 0x1b9431986cd0046 0xa0c03b8966876b 0x1dc25943f985e2))))) (q (q (q (q (w 0x2c8c1fc870b06fa 0xed449580e5004e 0x6d4319828305e2 0xaec31644218eba) (w 0xa7c21081e111de 0xbc414181b503d2 0x6ec0dac3b50c66 0x119a0dac1b504da)) (q (w 0x61425041bb86be 0x6d439d41858322 0x7a60df8bf2836b 0xa5a0e9c0df03a5) (w 0x5dc0ec8be303d2 0x4942638c8083d3 0x9c0fc85f10092 0x3c408341258ca6))) (q (q (w 0x124029805501e6 0x14441fb88f912ce 0x2d9c11888130dce 0x194c36a8613024a) (w 0x1c4053809900ca 0x2ddc013806d0146 0x5dc1c088ad03b2 0x2245f182650d6e)) (q (w 0x5645c0405390ba 0x1c40bb841912ce 0x14e42e805300da 0x23e202acc2f0da9) (w 0x22402980551142 0x184c03881770832 0x29d2029c85d0132 0x3c60da805589b6)))) (q (q (q (w 0x1b5a092c4db1add 0x3c436989671966 0x2014371863908d6 0x1adc0bb807300ee) (w 0x28240da80530402 0x226c36a868304ca 0x56610c805281e3 0x1b4c44a85491add)) (q (w 0x3c40378dc713ca 0x1adc02981591412 0x14e341817704ca 0x318a078c1770c71) (w 0x566341805308f6 0x217404480991795 0xe0402286530432 0x122118c1590d06))) (q (q (w 0x1a0c0bb8159177e 0x1b9a118c5f10462 0x6340f642659bee 0x22b40db81ff093e) (w 0x1a0c0bb823103ba 0x21cc03688f2836f 0x1b743d98add1342 0x6dc0ac8053004e)) (q (w 0x21720dbc68302ee 0x2d9c0ac820d014e 0x6dc34181f903f6 0x7b46fb86d483db) (w 0x135c106814f0dce 0x7e40fd86e316ce 0x14c37086830702 0x1b520f6c1b702b2))))))) (q (q (q (q (q (q (w 0x8640a7841904ca 0x7b40ee80431a96 0x5dc0298159036e 0x290a029c3810d06) (w 0x25e428841b78a4a 0x137402989c283db 0x99653481b48463 0x1332136c52d1845)) (q (w 0x34c58142bb89ae 0x266430684e90c2e 0x10c421985a686bf 0x4746b68a3a876b) (w 0x1066401861d19f2 0x183c54689dd0c31 0x33e408e8bbd17f2 0x200c204841906be))) (q (q (w 0x4742f2861d19f2 0xbac17b8dde86bf 0x1c43d144198fa2 0xd7c30d80d7022a) (w 0x187467c8803023a 0x127e46081b48843 0xb6303802d0e19 0x3652250c7bd0bd9)) (q (w 0x17ec39c86ff0eca 0x259c0e044cd81da 0x13b602e850c8383 0x23e312808f0d61) (w 0x6d2286c73915d2 0x1ea426245138a26 0xa160cc82848b4f 0x37222f2c5ab0019)))) (q (q (q (w 0x181633583590d0e 0x76c0f082d10dcd 0xa7c1ac86870c0a 0x37d406f80c50b36) (w 0x76e06c80df0cd6 0x181617888a1029d 0x9c02281070cd5 0x2782306c3590d0e)) (q (w 0x1b9c14f83590d0e 0x85414a46198c1a 0x77a30dc61903b6 0xd64343860d16ba) (w 0xa54100861b0d6a 0x183230cc1db0c32 0x11433586e70256 0x4ae4ab80430c0e))) (q (q (w 0x136414e83f91845 0x2c9c1ac86870eaa 0x1c7a306c1db0ebe 0xa7404a807713ca) (w 0x2243068afd0d6a 0x1143358b770256 0x1c7a095c95703b6 0x37d44f28619012a)) (q (w 0x6fc157866b02fa 0x1dc5e886b51126 0xa7459a821500de 0x4ae09581db0b36) (w 0x4ac0becb2714fd 0x34e40bb8a14837f 0x4ac0df89a30bb2 0x29c5aa412b83b6))))) (q (q (q (q (w 0x17620dfc80b0fce 0x5dc1a381db942a 0x1442306c12b037e 0xeb4039859b0ab2) (w 0x18363068a7f1012 0x5dc0ed417d82fa 0x4ac0df817d1346 0x4ac4578c230c1a)) (q (w 0x2540fd830e82fb 0x15b433580490e3e 0x1cf44888adf0272 0x15943248bd10dce) (w 0xa0c2628b3d130a 0x11e4095817d05e2 0x1ad41078077164e 0x1ad45ca859b042a))) (q (q (w 0x6d20bec29d042a 0x2b9c0da41bf964e 0x1e4c60c850e83b7 0x62c69b430f8436) (w 0x12bc0ca80c28acb 0x22457e44af864a 0x186659180ec8c1b 0x297a30dc4210c25)) (q (w 0x7e60fc81fb0f86 0x41c1b0c3611291 0x15c42bc808d07e6 0x18b644e81b4811b) (w 0x6d21d4c3a90369 0x84c0da420d841a 0x147628e81b48427 0x6d2287c50f0369)))) (q (q (q (w 0x11d40da45118a22 0x147e27c851e88eb 0x11ea10dc21b0369 0x142c0da447b89f2) (w 0x8601081b48a17 0x6d21cfc39f0369 0xeb40da43af875e 0x85e10b81b4875b)) (q (w 0x6d210ec4f90439 0x13e444a42198432 0x191e4bd81b48c67 0x6d223cc4f908f1) (w 0x26840da4669935e 0x1ace4f381b48d33 0x6d2366c9cf0369 0x29240da46e58f42))) (q (q (w 0x1c2e53c81b48def 0x6d238ec9df0369 0x1d8c0da471f957e 0x1d2657281b48e77) (w 0x6d23a9ca310369 0x2d040da47599552 0x1d863ba81b48ebb 0x6d22f5c5eb0369)) (q (w 0xbd40da4763965a 0x1d964fc81b485eb 0x6d23bacbe10369 0x2d7c0da47a19582) (w 0x1f0e4d581b48f53 0x6d23eec9370369 0xde40da42118422 0x42e08581b486f3)))))) (q (q (q (q (q (w 0x6d2349c6930369 0x1f540da44f389e6 0xc5e18b81b48fab 0x17623f4cc8b0369) (w 0x13e469c45d989f2 0x21ce69981b49007 0x6d244ac4f9192d 0x13e46c0445d88ba)) (q (w 0x227648981b49137 0x6d241fc83f0369 0x13e4671451b8a36 0x1fbe3f781b4915f) (w 0x6d2267c4f9099d 0x13e453f47938f26 0x3ae07581b49167 0x6d2460c8c30369))) (q (q (w 0x101c0da47cb8f96 0x230e4b181b4880f 0x6d22cac5950369 0x13e463843218642) (w 0x228645081b4919f 0x6d2477cb8b0369 0x13e440f48f995fe 0x17e02f81b4903f)) (q (w 0x6d2116c22d0369 0x13e417844d589aa 0xa0e27c828285e3 0x6d243fc87f0369) (w 0x20940da478b8f16 0x244654c81b4904b 0x8a489c4f91401 0x13e44a9402389f2)))) (q (q (q (w 0xa3614681b49257 0x6d2241c4830369 0x13e4498492d9b66 0x24de56d81b49263) (w 0x6d23b8c7710369 0x2e640da45558aaa 0x1f663ec81b492a7 0x6d24aac9750369)) (q (w 0xdfc0da422b8456 0x258e27c896886ff 0x6d23d6c7ad0369 0xd1c0da49699766) (w 0x18ee27c863a868f 0x17e24bacb630369 0x2d840da45f989f2 0x25ee5df81b492f3))) (q (q (w 0x5621fcc4f907f1 0x14040da415989f2 0x7b60f681b48a03 0x6d2132c4f904c9) (w 0x36bc0da430f861e 0x13e663485f0836b 0x2636681826314a5 0x308a4ccc7f70d95)) (q (w 0x274417549a198ce 0x1dac0de8333165e 0x34c09a41bd90f6 0x26ae02287cc9347) (w 0x308a4d7cb951845 0xea419d49cf8506 0x364454b86d693a3 0x2b7a11fc6dd047e))))) (q (q (q (q (w 0x24040ec46dd8abe 0x1b7455783e71692 0x224c5ca89af047e 0x166c14f8915023a) (w 0x37c11b829d00ee 0x224c59d423f814a 0x8fc61180a501be 0x2cec4d7423f972a)) (q (w 0x69c06f80a51126 0x2cc0a6423f847e 0xeb403c80ef07c6 0x245411f821b05ea) (w 0x37c052811b007e 0x3bc1198086847f 0xf8c03c80b3078a 0x2ce5ca88dc810f))) (q (q (w 0x86c17a83ad010d 0x8fa043c0a5122a 0xa52077c0ff03fa 0x2bcc12c81d7120a) (w 0x365c0e98d75042a 0x245408d811d134a 0x3be06f80ef014a 0x1eb45a186dd05e1)) (q (w 0x3be07780df168a 0x308a119c0e116d1 0xfc439742959166 0x138c07643c58e42) (w 0x2a7432445798af2 0xc2a36ec6cf0e7a 0x2be43944901886a 0x23c601388f08e53)))) (q (q (q (w 0xd7a482c04f17b1 0x2d9c60e835f827e 0x277e5d886ba935f 0x36fa4f0c26d0d61) (w 0x27e635489e787d2 0x27e447fc12311fd 0x1aa24fcc62f0d52 0x2b7c3534a019a6e)) (q (w 0x18bc1f48d37086a 0x1aa431788ff13f2 0x244c4598d6e91ff 0x100c14a49f98d3a) (w 0x244c50aca1d1413 0xb7c17248ff91fe 0x2c2458389ce85cb 0x1aac3588bb10d46))) (q (q (w 0x14ac50e840307d2 0x1a9c21788ff001a 0x183a4e7c62f086a 0x48c099864f10ea) (w 0x1a9c4e78133823a 0x34da4e7c62f086a 0x273c31783e90266 0x4cc4ae86a68267)) (q (w 0x23fc0068a1d0806 0x1ac07b41338d52 0x3743d182b3088a 0x23fe099802305e2) (w 0x1de647f87791411 0x11264d284490d3d 0x3247fc0730a21 0x2bc432449cf88b2)))))))) (q (q (q (q (q (q (q (w 0x2d343734a098dce 0x2db40a08d62943b 0x4e43604a3197ea 0x2a4a523c6b70c62) (w 0x54c3904a49819a 0x29462268dac82a7 0x256252fc2c71845 0x2f1436c4959827e)) (q (w 0x3b24acc61b12b2 0x4e43204a699342 0x1f72320c7350dbe 0x29e624f879300de) (w 0x1ecc33f4a7f8d56 0x135461280271746 0xbac19883350d46 0xbb418a84030786))) (q (q (w 0x193c1f387c30a22 0x13cc070806d00e6 0x1aac3e584290652 0x112450043158752) (w 0xcc618a842f07d2 0xea44d384c708ed 0x135619887c314fe 0x1f2e198806d0f85)) (q (w 0x1a744d484450c5d 0x112459c867f0f5a 0x13543518089062a 0x1f0c3e580a50c9e) (w 0xbec42f44d58662 0xcc439d8a7f08ee 0xc5626a83150d56 0x16fc19783430885)))) (q (q (q (w 0x1da41b38a270036 0x102422486a10cda 0x1ac41be84db0962 0x1124544401b8d52) (w 0x6c18a800d079e 0xa0c58382f08037 0xcbc5f686a2865f 0x1aac22483e9142a)) (q (w 0x5243bc432f8d52 0x17b419782e50266 0xfa435884670716 0x872099c6a90892) (w 0x121c52d42298452 0x34ec365432f85c6 0x28fc5ac43318d76 0x112454486a28687))) (q (q (w 0x2a7432243cf90c2 0x3ec34044d58d96 0x1a6c1fb868d01fe 0x30f434b86890d06) (w 0x2fa207dc0ed0162 0x214434880fb0146 0x11ec06f8aba81f7 0x1145c045bf98c6)) (q (w 0x2fcc05f466d84d6 0x151c0c2898905fe 0x2434022806f00d2 0x17445918b4303b2) (w 0x37c336847b034e 0x157454240bf81f6 0x6160d3859b0a8e 0x2cdc684813909dd))))) (q (q (q (q (w 0x5ac6228d7f16ce 0x2e54486859b166a 0x342217fc0df134a 0x311408e8b6709de) (w 0x45c51f8973055a 0xbfc0eb8b6f1246 0xa0c4d28b9501be 0x14ac05f8173030a)) (q (w 0x2fe07d85bf001a 0x1d1207dc3c90da5 0x374c30f835f1076 0x35d42cc87330d0e) (w 0x58c0b080130d8a 0x187a0c2c72502ba 0x272c6e9842f171e 0xd641738733030a))) (q (q (w 0x2a146ba85990d0e 0x121400986c50912 0x2f640b1815d02c2 0x5745b38b25021e) (w 0x1cfa087c16102c6 0x121460a4185905a 0xcdc26141d78916 0x9217fc489090a)) (q (w 0x19840a3805b1ada 0x176c013803d0c3e 0xbc177845b1a2a 0x3b411b8dcd183e) (w 0x43c2448485150a 0xdf417182e70726 0x1d1439982ff0e06 0x5740b181610b32)))) (q (q (q (w 0x12145428dca804b 0x206c4ff402f8912 0xbc0b0816302ba 0x2a140768c1f05de) (w 0x1c0c0878489090a 0x58c0b0859905fe 0x94355832f02ba 0xbfc381837d090a)) (q (w 0x1982012c7450e66 0x169c013803d110a 0x121454280ed03d6 0x5745b3810f0912) (w 0xbfc381816102c6 0x13140cc87de805f 0xbc3558dcd183e 0x2a1407681eb004a))) (q (q (w 0x5745b38489090a 0x1d14087816102c6 0x24c41d78c4e804b 0x14643a64025804a) (w 0x8040768c1f02d2 0x21fc54286ab1b9a 0x941788a0d03ae 0x5745b38489090a)) (q (w 0x96087816102c6 0x32ac31f813911b9 0x153c399810f053e 0x2d9c3a686ab0e82) (w 0xa0c0b18c0d0eca 0x58424280250916 0x107c17a402f82ba 0x3034627802f0ace)))))) (q (q (q (q (q (w 0x58c012891f0506 0x313a012c4890916 0x3b2017c87f00ee 0x2dea02dc10f0ae6) (w 0x12140b181bd09ba 0x121c174815d05c6 0x12720dec745021e 0x2c043a641d797aa)) (q (w 0x12140b1882d183e 0x43c243816102ba 0x13ba171c745004a 0xce217fc26307e2) (w 0x179c31f8d1501ae 0x2d9c08e81390282 0x1ccc0b0816302ba 0xb8c17f86aa865f))) (q (q (w 0x5840b1815d16ce 0x1d140128733021e 0xbc3a68521065e 0x105426d8702865f) (w 0x940878a171846 0xb8c355835f8e8a 0x148419787150793 0xd7a197c02f0e9a)) (q (w 0x173c60f435f8a5a 0xd7c35581bd105a 0x57424281630e2a 0xbc362848702c2) (w 0x2d9c17f874c837b 0x43c0b0816302ba 0x14ac3a280250e66 0x345401f847086bf)))) (q (q (q (w 0x5042f389af0c7e 0xb8c355835f0272 0x5840b1815d16ce 0xcbc392802f0e66) (w 0x14a402d41bd837a 0x16c0eb873e80b7 0x5745b38487090a 0x6743a2816102c6)) (q (w 0x2edc3a0810f01da 0x5842448485037a 0x1aaa017c02f0d8a 0x12142968529030a) (w 0x14843a6405b890e 0xbc24584850eca 0x14c46e6873e830b 0x1d320c2c1850d56))) (q (q (w 0x16c3b286ab0a4e 0xbc2458485030a 0x1d142cb83c900b7 0x616012810f00b6) (w 0x1aac076882d049d 0x1d3409c82ff1b32 0x12142b382b30c7e 0x2d9c24484870916)) (q (w 0x1d140128733021e 0x6142cc805b005e 0x6f60ae816302c2 0x58c6bf41d7885e) (w 0x6160c2816102ba 0x75c399824f9a6e 0x4fc43a861e85c7 0x2d9c171811d0bce))))) (q (q (q (q (w 0x1ccc0b0816302ba 0x43c543870285c7 0x16c3a280250e66 0xb9c22581bc804b) (w 0x93a02dc2e305d2 0x43e0eb87330bce 0x17f40a08185175d 0x9402d810f08da)) (q (w 0xbc0eb82e30e4a 0x5740b18b670e66 0x6a4345402582c2 0x16e09786e2805f) (w 0x1b62087c96d05a1 0x1364393415d9416 0x1e5437341618e56 0x616010850e82c7))) (q (q (w 0x941ee83ff0f9d 0x1a9c249869c837b 0x93e0118c2283af 0x1e9a171c02505d5) (w 0x944c042e7804a 0xbae012885e85d3 0x278a197c02507c1 0x943cd435f804a)) (q (w 0x59601281648793 0x10fa1eec0250ed9 0x9455a43e1804a 0x107e01287cc882b) (w 0x24f221fc0251265 0x944a8444b804a 0x11c60128a9688db 0x22f21ddc0250775)))) (q (q (q (w 0x943ee4485804a 0x12260128b12890f 0x203a245c0250fdd 0x94461449d804a) (w 0x18e0128062898b 0x33022cbc025151d 0x943e84599804a 0x16fe0128b848b4f)) (q (w 0x2ed20f3c02503cd 0x9449b45d1804a 0x17f601289548bcf 0x2c1a0cdc0250335) (w 0x944d5461f804a 0x8ce01282328c7f 0x175a086c0250219 0x9420c45d7804a))) (q (q (w 0x960128a788833 0x1cdc26b8d8f1845 0x1b02330c6c10026 0x1ce233fcd8f1ade) (w 0x8f461146618cc2 0x1a0629086f8847b 0x8f4350822d1b32 0x1b4423486d10112)) (q (w 0xb2c51a423d8596 0x263c17384c48d07 0x1bc430a83ab05c2 0x11640b4887d0dd6) (w 0x153410b86ed0d42 0x8f4368814f0506 0x1ae40e884b10d06 0x7142bc82cb1812))))))) (q (q (q (q (w 0x1bac04a8a38847b 0x2a442bc8b5a8597 0x12c450382db05ae 0x212432a42e18d72) (w 0x1baa262c2d705aa 0xb2c32a454d97ce 0xf8406d80f68d07 0xb6c2a5893a8d13)) (q (w 0xb5c5e3468b85b2 0xb54424469185b2 0x2f9a34bc6e905ae 0x1a42355c2d905aa) (w 0x2bec17446918aa2 0x1c0e34886ec8d8b 0x195238ac6910ca9 0xb5c348841b0746))) (q (q (w 0xb5424743a385b2 0x21cc2a6441b85b6 0xb5c16a87690dd2 0x123e37c86f505b2) (w 0x1bba2a6ca230df1 0x8041208089091e 0x1be436882c704c6 0x123e0a782830ad2)) (q (w 0xb5424787890de1 0x15a437a84dd05b6 0x23b428c448f8962 0x1c9609786ee8d23) (w 0xb1c26e848f1845 0x149c37c448f8dea 0x297a247c48f0e67 0x1cee29686f509ba)))) (q (q (q (w 0x7ac163872505a5 0x2b8c52b47258dea 0x98c37a87250caa 0x12d437c873b05e2) (w 0x7ac16386f904c6 0x106c37844b58dea 0x1a1425a86d08837 0xb6c16a8a22896b)) (q (w 0x24a447747258dea 0x1a4437a84dd02ce 0x7ac0cc862d0996 0x1bcc39286f10dea) (w 0x17ca348c29f0d0a 0x13dc1bb805100c2 0xae425283250322 0x73c0b3802711de))) (q (q (w 0x13741638691039a 0x1bc423a86f503d6 0x1bcc34286f90e4a 0x7ac16382cd023a) (w 0x1a1437c82630dea 0xb1c37c826305a6 0x123c37a86d103d6 0x1da2028c4b50d0a)) (q (w 0x1bba030c2d705aa 0x1eec37641cf8ed2 0x11d420d42b989ba 0x1a1416382b9004a) (w 0xb8437986b90dea 0x1ccc34580510e66 0x28c0510d72 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787965338231586822),(3,5963300801112129927959924936359976),(5,807172572689278726433099333704),(6,1753174),(9,516155),(10,8080583716078418067488),(12,6044430440735662447284741625708582),(13,71032472395981558443851799),(16,134704066871402),(17,102265118482547),(18,124259512541298),(21,711647913478316047),(22,927820696128839695),(23,113811735363694),(38,15436537953),(39,118209916428351),(40,118209177477175),(41,127005874454574),(42,531487985532264507),(43,63173310847859545213141137),(44,8670987641972487307438),(45,61579160985631),(46,1035927976296177703),(47,102816619053134),(48,62128917176387),(49,4482848325663525781442146834940040),(63,7859258829188887683222),(67,968376734893424754),(70,33551270554512859689377817),(71,819738702582046743),(73,8295720949409932432608761187901454),(88,12416393279),(89,544971293066715168),(90,824246153520562329),(91,7600842272125008134288),(93,7969808679346279465096),(94,65288783368158364753363089),(95,69823362131476081516896302),(117,995415378846400626),(118,11677450286),(119,118210050777247),(120,1040455771153162415),(124,8117346603139205382289),(125,113254664241166),(129,279240771163602966),(130,279240771163602958),(131,279240771163570190),(132,279240221072211982),(133,16375799922),(134,5903665253401217867913),(135,6420115491735554457632),(136,8523413693780991590574),(143,508942496047685664),(146,549504033309188155),(149,932347938948333688),(150,86871620321313),(153,119309226369078),(154,10470162465),(155,113256207884352),(157,292764765258981393),(167,15704932475),(168,56523849896095909200216214),(169,981870487116668955),(170,194621209395299),(171,14647165183078376472610),(172,1040432126954569774),(174,47834125041696),(175,128657491681403),(176,126458467835994),(177,8043618172537527869462),(178,12081004712),(181,1277980),(182,10671284279),(183,6899870500373311791134),(188,1040455772025569454),(189,128658296397888),(190,8486344543255389225080),(191,128654806835287),(194,1017927327185518698),(197,945838393240854617),(201,292766414593564689),(205,8523364149783822516369),(207,1360508812254935739502189928356846109486022690),(212,13893034107),(213,128655343706176),(214,292766415130460189),(217,102816619380797),(218,124808395112559),(219,549505682375368751),(221,4095614081911188881423),(222,8006855315719552426126),(223,102815746965618),(224,581898014901191381109397733520),(225,680069384403935246),(227,8043618171432042995739),(228,34760712756848120325087279),(231,508950193568792643),(233,968376736504078400),(234,7969822188495894134929),(235,8043618185731533291574),(237,1035946125620854898),(241,15704973435),(243,1067469673812541582),(244,69823841746828046554751146),(246,7748465774756885626994),(248,819722209773486142),(252,54408192818277211983061025),(254,7986405406),(258,1378164161762459699),(259,1378164162030895155),(260,770182610449481754),(262,100617462112370),(264,124257364779122),(265,12148170866),(267,102816619585650),(268,12282388594),(269,12550824050),(270,837769598330101875),(273,2454463750349346649189708462620738),(274,129206509478058),(276,851282596369686643),(277,1040449725315407986),(278,842273745968218226),(279,8043618172539943247899),(280,100612898152512),(281,1040451924875534486),(284,294663884419202946561789394975),(286,279806790116250537957490155534),(287,64986662674787239665254455),(292,102816619552880),(294,8671005662968670707854),(295,6862895925440354828350),(297,86871888371745),(302,11053922031468704976763639736124109587891098009634),(306,1053908840976597054),(308,1062978719374221482),(309,1040455770481934478),(310,549502383840280631),(313,101717040857255),(314,62871780463769990797197343),(315,87421510402063),(319,304567404733485990960005644319),(321,15704481907),(322,770182610516664370),(323,460561452939969891843472580658),(324,481918149437243418),(325,549471593488007194),(326,1053960524197716082),(330,819722210109145150),(349,64878770217019),(350,508942495175229478),(351,391848903789723673),(352,1058472916629209118),(353,842269349196808334),(354,409860003831472142),(356,2914833287466285522966),(357,963835195940069407),(366,14794739153262386675778),(369,14228750536),(370,14564303000),(371,119311441690777),(372,995413729243439254),(373,14832853192),(376,14630740083),(377,1058460275534569670),(378,103366643630194),(383,20273181399470013918718412642582978592),(385,70730646931632093518160014),(386,62266542601553249636319264),(387,7748434238013682426006),(389,544988887400505376),(390,1053962167827308577),(391,15168135282),(394,986406528108871734),(395,86869069914142),(396,4501298320399321505818),(397,1058466323519627465),(398,4464503913093844484121),(399,65289705903524282327285908),(400,1053945128820097138),(401,55616786528941771532173456),(402,1908873),(403,121502545150032),(406,32039412254177977467748358),(407,968389382297403545),(408,7600896294977154826298),(412,788217906391629969),(413,1053962723422486682),(414,70730646931632093517963423),(417,7895891073919074623510),(418,102264782405665),(419,1040432130981847154),(420,8707921672962785812686),(421,4464544447139758333984),(422,837753097937174585),(426,432381302046842912),(429,302090920856209824533436432410),(431,7933050324479871901896),(432,292187400541908765736710619151),(433,495439944778072134),(434,495439944778072078),(435,495439944778039310),(436,495439394686681102),(437,968370137823682705),(442,1053962173465280654),(444,1058466321506164850),(445,113260167282721),(447,1058466318552809536),(448,524351),(450,117269494288329120636485649),(458,995409330659524750),(461,1522279351986061395),(463,118211795902578),(465,62568368201089878556434491),(467,1058466322915647630),(468,120410953375858),(470,14430134386),(471,14698569842),(472,8523229028602338467990),(473,517946946456313882),(474,117269494288334069109948482),(475,1040455770481967273),(477,977399330801049742),(478,10604183585),(479,977343248056573984),(480,1035927977369919527),(482,119852807954519),(483,1103511116020621519),(484,127008761249990),(487,117661570089014),(489,531473140380483654),(490,531473140380483606),(491,531473140380385302),(492,4353895519991332724758),(494,14832836817),(496,121510733349021),(502,8043708259925788049435),(506,127008090284239),(508,932343539492151411),(513,119309226336310),(514,129207382008015),(515,846779546565058674),(518,37178527655730861717446670),(522,14832697501),(523,126454038265912),(524,7933054828629254725777),(527,1040449725315334286),(528,83567246057496),(530,129207784399021),(531,120410952958111),(541,36876185511350615042121759),(543,986402131404865678),(545,508960090381475872),(547,571983612963129057768741756960),(548,12214255649),(549,120410617757896),(550,981870487184056384),(551,436899747228549137),(552,10201727009),(553,436881601528569878),(554,4501415429385480650778),(555,3837386685927263756335),(556,391843406298734606),(557,463918595744325646),(558,1099007517198532722),(559,292188005004832083848032673817),(561,15436013623),(562,85769423691809),(563,53332220182560),(564,292751570045681678),(566,120410617741466),(567,963870386419859479),(568,8523382168583801094294),(569,4243188036150737166358),(570,129208120270962),(571,15705358563),(572,15436898419),(573,15705333875),(574,56220658931238753836417056),(577,124259243876466),(578,995413729243398294),(579,986406526230118514),(580,986399382491603098),(581,986406528176308338),(584,117570471175457090184601610),(585,64878568759355),(586,36574175502955779451183151),(589,127008761389254),(590,8670956116774760267930),(591,1017933926738837618),(592,55011437963718945912832032),(593,1040455772025577647),(596,14161477815),(599,8597155625830064529556),(601,66196436950026726450782222),(603,486447588594638895),(604,1053944577856069660),(607,6124958605745427300401),(610,86866720743471),(611,129207314800791),(614,7600842263874777890858),(615,963872583094001753),(618,6862891418540984459346),(629,119687788712478638835613742),(630,69519949927283933579821103),(631,2474746159650508610282520186388512),(632,113260301500449),(633,120960977428594),(634,130306960482474),(636,100065222270992),(637,2914833287466285522969),(638,55011733134152019611222047),(640,8671010163818981802098),(642,1058432781971808286),(643,531487985331036222),(644,4464580493531110973495),(645,124808731189362),(646,65893172468450493094101079),(647,134155586650226),(648,134154512908402),(649,124258908258418),(651,100066161795102),(652,544971292731129894),(653,118211795632242),(654,16443154546),(655,134704402956403),(666,123314861355260900778098742),(667,100615985537177),(668,70730683775565250262589585),(671,127005942538415),(674,55314923963835207737901088),(675,124807254859944),(676,7449731136),(678,508963389318938691),(681,14610375311811408511034),(682,842273747042017394),(683,1053937978504560702),(685,15906595018),(688,113257885909039),(689,102266795671609),(690,7748308117429081047072),(694,1058448728514699406),(697,64878367170607),(699,129207784546474),(700,11677851755),(701,463919145969770518),(702,1035945575864393792),(703,1751936541212622854),(704,1035945575932575886),(705,14315123789751604543522),(706,7516659767),(707,1823994135250550790),(708,1842008533760032774),(709,680093575471693855),(712,3318037),(713,12214730809),(714,118761685508210),(715,995414828620832910),(716,98967926169768),(717,12617998506),(718,120409074057373),(719,5608355198841587105848),(720,3350823),(721,11031603344631304355874),(722,3186995),(723,116562259992721),(725,391843406298734618),(726,117660227395642),(727,3187015),(728,14647165200672710262850),(729,3252579),(730,113257751445536),(731,15052993570294320398402),(732,3579078213603831308302),(733,118761685827735),(734,18279035125076699032666660217813532742),(735,842274846687944858),(738,100616052662426),(739,508960089509019662),(740,414381198463688735),(741,3579024168757156331537),(742,7932928700348474990728),(743,63229301415995),(744,1058466322848104590),(745,396364600662482975),(746,4464621029226963206169),(747,7933018773990558343304),(748,14362271859),(749,436896997308817433),(750,963872580207853600),(751,63229100089406),(752,720663362091008142),(753,968376734893449369),(754,963800558974787610),(755,71032288036674493754171456),(756,117661569572942),(757,8080646800015688802418),(763,117657408823312),(764,981849597671227454),(766,1058472920589369458),(770,1040451374784331899),(772,15436537976),(774,1040432681274695703),(780,8670811985640677687342),(781,10200817688),(783,1058466323519627468),(784,128658297176175),(785,986403777719517217),(787,4442367671264627556832459066957838),(790,1062978720179241074),(793,7986896960),(796,127008761127078),(797,945869731537051763),(799,8523364149784896331926),(800,126454307012641),(803,986406529451376754),(806,1040455772025569327),(816,128655343665248),(820,1017933926604423282),(822,8523413693229088161951),(826,1040455771153162409),(829,87421241901089),(831,1053944575305826400),(832,7986896963),(833,963857189595275319),(835,639039),(836,8080574727575089422484),(837,531487982445092919),(839,6973414248747798872089),(841,1058472918307479666),(842,824246703410585742),(843,113254194339871),(844,842273746773524594),(850,126458199982199),(853,545000432608141379),(857,945869733147590762),(862,117660227149882),(866,4482944900100228582884642285412378),(870,124259244089458),(878,837755300651688018),(882,1058473471284658290),(891,968391028410359922),(893,119861129699418),(897,119851264204831),(901,101167351980146),(903,117658214129692),(905,1035923579995078718),(906,86867526049851),(907,1035945568885145632),(908,15704383567),(910,124259109585010),(911,1062978720179503218),(916,128657491091546),(918,66498631664601462463430801),(920,299617156619161784526542594073),(921,7986503735),(931,6936818032816577257612),(932,16376414322),(935,8634112174265387573287),(937,118761685704818),(940,120410080764018),(942,124259378307186),(944,972895730905194610),(945,120960977182834),(947,9664077871),(948,508960089509019718),(949,15436726383),(951,55011954472535414842589214),(952,8670811988390866919538),(953,4538444013425616412704),(954,846779546565165170),(955,119859250684011),(957,8375353294700285845542),(958,1058459725644046478),(959,15436464239),(960,684608722521686048),(961,292764765259038737),(962,1058459725644292241),(963,118761685926041),(965,1040449725315604594),(966,932355637073027214),(967,126451421356128),(968,126454038577241),(969,15167873138),(971,10201464921),(972,12617998487),(974,837722313356206107),(975,119311240405144),(976,124256962101362),(977,120410617389210),(978,4464621029225822289967),(980,134152768118898),(981,13825605713),(982,1058448728514576498),(983,126458199482487),(984,15435948139),(985,1053944579131490446),(986,569514684466311556304588169298),(987,927828391099752463),(988,87971601817742),(989,531485235276660795),(990,508960090112655377),(991,6161744005855139651682),(992,549504033309384766),(993,986407080079573106),(994,1035946125621125294),(995,508963937866612783),(996,1058466873409683663),(1001,8043618172537729196065),(1002,101167351930994),(1003,510086307918688286936800813088),(1004,1040449723704721522),(1005,8634058125027915120782),(1007,463901001410535466),(1008,100612830650426),(1009,932333094467453073),(1010,995357646566055968),(1011,15436791927),(1012,124806247628911),(1013,981870488190722141),(1014,12282405017),(1016,3210012722241076453390),(1017,10604445729),(1018,1053945129088696474),(1019,85769423659067),(1020,544988886527975456),(1021,932345736099381310),(1022,453131393597983050157349142554),(1023,87421577068602),(1024,100615985537169),(1025,15436013683),(1026,12349530278),(1027,12214788183),(1028,14362787959),(1029,15436529783),(1030,941311152100073542),(1032,120410952949902),(1033,103916131229862),(1034,10604380193),(1035,102266258858047),(1036,128657491189824),(1038,981851246938669120),(1039,549502383840485438),(1040,968374535870169230),(1041,4058499894839557218318),(1042,12550643826),(1043,4464643552723061112888),(1044,544997684231733304),(1045,14430150809),(1047,3357663238224448061471),(1048,1058466322848489614),(1049,102816283861146),(1050,968361891486441614),(1051,4464621029226963197977),(1052,113811198836895),(1054,292766965087731744),(1055,124259512279154),(1056,4464548962835691593760),(1057,3793251339715486174726322009661454),(1058,986375740105891990),(1059,1040449725382910154),(1061,102816283877533),(1062,34456821090472030252384262),(1063,409860003831472150),(1065,120410684514446),(1066,113261912449102),(1067,100617193644201),(1068,117659958960192),(1069,4058639516323945988113),(1070,1040432131183337622),(1072,117659958714422),(1073,265729972281516046),(1074,12214599737),(1075,14362271840),(1076,117658348347422),(1077,100066162303006),(1078,113260301770782),(1079,13825335360),(1080,103366643802285),(1082,120407261962393),(1083,102815075917977),(1084,4464643520833666670617),(1085,15705358447),(1086,292764214429425678),(1088,986391133402873998),(1089,34156212980569307139530766),(1091,120410080534685),(1092,927828392173494287),(1093,396364601467789343),(1094,4243142982560129671199),(1095,1062978718233223343),(1096,680108422301745210),(1097,932341340804694166),(1098,113257684557902),(1099,12214788160),(1100,12214788192),(1101,102262836715616),(1102,124259243843698),(1103,118209849516210),(1104,1058472920119394418),(1105,968388282987126926),(1106,128657491705979),(1107,963872585039945786),(1108,128653464559646),(1109,114905475383328),(1110,1040432130981970062),(1111,837756400364838942),(1112,8486340029205837258813),(1113,12214788211),(1114,113257147269167),(1115,113261375512640),(1116,8671005645374336917646),(1117,1035946125889749142),(1119,2398355985748178763801),(1120,103366643654770),(1122,4058499894839288782862),(1123,118761685950647),(1124,571996609764109536384212213782),(1125,15704383591),(1126,8486340030308973068315),(1127,571992983282041853086264336499),(1128,102816686727321),(1129,977394931881607310),(1130,15704899695),(1131,1044962122311000233),(1132,129206173802669),(1133,544988887064903712),(1134,4464404833902378016800),(1135,1053962171786944566),(1136,716158662750707862),(1137,968361341596418201),(1138,927841588997636143),(1139,4353683833214512390166),(1140,15705260155),(1141,544999333096251417),(1143,1058473471284396146),(1144,113812741693455),(1145,102816753819802),(1146,8634058125027579388063),(1147,33249407921889691792883726),(1148,846779546565034098),(1149,4169401059852140388369),(1150,1819521877275213875),(1151,134154512719986),(1152,4464548965035184226333),(1153,35665710034614559717924886),(1154,14429921343),(1155,986403779665871002),(1156,83567246254135),(1157,1053944579064004651),(1159,436896998114123801),(1160,990912329042026610),(1161,837769594504372278),(1162,118210050654367),(1163,86871083188257),(1164,1058470170803519662),(1165,508966138500882511),(1166,837756402579406875),(1168,247715573772009494),(1170,96216797241383),(1171,70730203781850436070662176),(1173,981847948068053054),(1174,8486344547653704138866),(1175,819740898450939932),(1178,819742001720664094),(1180,1058470172078719165),(1183,120410617757855),(1184,120410953302203),(1185,927828388952268815),(1186,1053944579802652841),(1187,4353683833214512390169),(1188,4353868498943659786262),(1189,481935193277063238),(1190,120960977617083),(1191,119859250684016),(1193,129208119681138),(1195,96218677321870),(1196,10470228001),(1197,3793251339715486237786613404139551),(1198,517974436394754110),(1199,963836847220981792),(1200,4169256924873861890073),(1201,8375664083211111284851),(1202,87421577265242),(1203,1058466323049865370),(1204,968391028141899890),(1205,1040432130981806131),(1206,95667175825457),(1207,128656685785135),(1208,292766964819157017),(1209,12215058489),(1210,124257364795506),(1211,972895730905194646),(1212,15168397426),(1213,100616455315570),(1214,1040449725315760270),(1215,896269657999597593),(1217,118211594494102),(1218,12550774954),(1219,986391134678106271),(1221,129207784300717),(1222,8043618185731868467257),(1223,120410617782426),(1224,544997684567400496),(1225,981868288160776281),(1226,126456253759655),(1227,1035928531555958934),(1228,102265051283517),(1229,1035928531287408799),(1230,517962341498273814),(1231,562080092648846046909522927698),(1232,927808601366970415),(1233,87421577461793),(1234,12215115830),(1236,265729972281516054),(1238,129207314784410),(1240,292766414593589277),(1241,553978492321464352),(1242,1058466322915647686),(1243,4538335941879778246681),(1244,6715263390866586460175),(1245,63173938059685388611739663),(1246,968389930844643440),(1247,7600842271569211555862),(1248,272376128488520100196657659935),(1249,15435948096),(1250,806210858115325990),(1251,100063746310208),(1252,544998784213147710),(1254,986391685037965471),(1255,963800558974787598),(1256,8634062633025789968498),(1257,265729972281491478),(1258,2914864804417272758289),(1259,1035941171509780551),(1260,481939042305957930),(1261,3578947591070816616470),(1262,549499633517707319),(1263,62266542407908912563437600),(1264,6715164345214251679806),(1266,1040449725517127830),(1267,121510598287392),(1268,927820694585802784),(1269,896278454763905098),(1270,549505682375499838),(1271,129207784661197),(1272,129207784562893),(1273,788217356233130129),(1274,932332544308986001),(1275,788217906391285776),(1276,837769593967460406),(1277,10604478497),(1278,986375740105891982),(1281,4464503914743112024095),(1282,127008761372879),(1283,128655343706179),(1284,10469965857),(1287,4464404830053214715921),(1288,516143),(1289,977334451627892765),(1292,680106771759169623),(1293,824246703410593945),(1294,9664659489),(1295,680106769611423799),(1296,837722862441324602),(1298,4501442453732627988506),(1300,7600770169992560951310),(1301,4464621031976145264719),(1302,127008090284233),(1303,87421510402081),(1304,981886983012835361),(1305,83571004612695),(1307,10201276503),(1309,981886983549706273),(1310,4243016880121228550169),(1311,14362542169),(1312,4464643547774251884569),(1313,67078129041455),(1314,7600409874877156548640),(1315,102265050841121),(1316,4243161000257375363101),(1317,100616455323807),(1318,117657945636953),(1319,67078129066031),(1320,8043483031010917482528),(1321,119859250684024),(1322,711652308370792478),(1324,7932924208287813410846),(1326,698125018559299658),(1328,3948013091778883608607),(1329,247715023881977881),(1330,113812809629815),(1331,87971601817753),(1332,927837188938186814),(1333,936862535235526815),(1334,549505682375163959),(1335,10671595673),(1336,7449870383),(1337,2474753587291223978450729214271520),(1338,64878904459323),(1339,101167352135839),(1341,819738700904136727),(1342,4169459592354651783182),(1344,534855082600846817327569305679),(1345,7600878256385832640544),(1346,1062978719843836079),(1349,517974437468495934),(1350,118208238706845),(1353,4243043903368260198426),(1354,806192165813674015),(1357,128655343607866),(1358,436899197137412125),(1359,436884901942657053),(1360,927827290380279867),(1361,3210012709596625575950),(1362,66499000698512643587309599),(1363,698105774689484831),(1365,120409074098346),(1366,1044962121573015718),(1367,8670987648019868377263),(1369,7895751452434283102240),(1371,8375371313497579864114),(1372,6715326464353798193178),(1373,1058448729051619482),(1374,824258249557745814),(1377,990890335050899596),(1378,127008761258150),(1379,1040451924875927702),(1380,120407194804366),(1381,8043618185727237677083),(1382,130305953980587),(1383,8560329705972183711912),(1384,113261912383542),(1385,968370137823649937),(1386,4464643538427195088921),(1387,33551270572527260010799121),(1388,927828391167139870),(1391,120960977658043),(1392,711654510548230177),(1398,14765744330),(1399,120960977617053),(1401,102816619479190),(1402,65288746528717261354746001),(1403,436896997979717657),(1406,1040432681274695830),(1408,549505682576826430),(1409,932332544577454225),(1410,100615985512590),(1413,6715299425711926149152),(1414,1044962121573064870),(1415,528136512374640449199211136474513553014818),(1416,127008023109721),(1418,8080642292014457733263),(1419,752164363649351735),(1420,1062970472500002995),(1421,100065759207481),(1422,64987511112390551941013536),(1423,14564376781),(1424,3357699267022003896351),(1425,1058448728716075162),(1428,6604483882421463040082),(1429,436899197540114461),(1432,127008023109787),(1433,644062579161038879),(1434,102816485294234),(1436,355810211233259542),(1437,15705161839),(1438,120409073991837),(1439,128655075172406),(1441,1058449279075868826),(1442,15705006203),(1443,1035927981598785678),(1447,990895282853224588),(1448,1058470170803527855),(1449,1040428282691272873),(1451,1035941172181123134),(1452,517963990832963606),(1454,6161743979463571816470),(1458,128107534688406),(1459,98967590600768),(1461,1040450275608436886),(1462,119859250684000),(1463,102815008759950),(1464,391843957598109727),(1465,725166959234351120),(1466,65289410557456870878118033),(1467,101716571013289),(1468,1035947773546389627),(1470,436899746691678225),(1471,55011733111627424404602905),(1472,1040455773099507878),(1473,981871590655082529),(1475,517946396499173398),(1476,128655075237994),(1480,247715023680618510),(1481,15638143161),(1482,516151),(1485,129206978830455),(1486,71032915316044996990574763),(1487,126456051982423),(1488,927841585306673206),(1489,7600878300365559554063),(1490,1058442131310518414),(1491,963869287847886967),(1492,6309281904905026920462),(1493,4353827965996922167366),(1494,508942495779250208),(1495,436899747497443360),(1496,508960090113040416),(1499,8707921672960638042284),(1500,103916131229846),(1501,510078448794078675869901717566),(1502,100616052662429),(1504,5571448188348534546502),(1505,515045623493308057539496787994),(1508,4501523517975896342554),(1510,6862481561285260869664),(1511,4464621029224748613657),(1516,1294399),(1517,129205234262191),(1518,120410080764061),(1519,644071377401937999),(1522,15436537920),(1525,103366643867802),(1527,1035894992423862319),(1528,833201668345823249),(1530,119859250683968),(1531,102816485359770),(1533,45943645766381285163786272),(1534,7895710920037636505625),(1535,8486430115490425069607),(1536,8043483010116975058966),(1537,128658296397871),(1538,7895891072270209777696),(1539,508963937866752047),(1540,481917598943272974),(1541,4058499894839288782865),(1543,128655343706227),(1544,4390617853758443618327),(1545,15436046432),(1547,517946396499173414),(1549,36574175471427284665638967),(1550,98967590600800),(1552,1035927977906790439),(1553,67078129041470),(1555,4464621008333423632416),(1557,355810761995763743),(1558,292766415130451997),(1560,4501275802401721540637),(1562,69822218100018308717183008),(1563,4464648029931456340016),(1565,963853889651212320),(1566,95667712679960),(1567,644064778452729887),(1568,824254950418817166),(1580,6715119293819445829646),(1583,62266395036612806949855264),(1584,644050482989621270),(1585,127008761110703),(1587,13825335343),(1589,6715119293819445829658),(1591,8670956116771672571968),(1593,981870488190181403),(1595,123314123386407213708361757),(1597,127005942538409),(1598,3357573159633824243729),(1601,3579060199205053390874),(1602,8043744286519219970071),(1603,436884901741330463),(1604,33550089850289508216733711),(1607,66498483964537087903039633),(1609,8117382631936224346265),(1610,69519949783159397037760543),(1612,113259361976353),(1617,128657491189872),(1619,927841584031473721),(1622,292766964349526048),(1623,126454441369630),(1626,1035914782559707169),(1627,128653464518689),(1629,927843786075037774),(1631,102262836715584),(1634,126456051982451),(1638,680079280008585230),(1639,1053955574985613390),(1640,36574359938868021761269782),(1641,1053944575439527979),(1642,119858982215770),(1643,128655343706232),(1644,1053944577990287390),(1645,128657491189880),(1646,1053944579600900150),(1647,1053944574902657067),(1648,7600896314764337471503),(1650,71031291772808704465240096),(1651,981886983952359454),(1652,299617459219596615550576746528),(1653,102266796171322),(1654,14362271856),(1656,83570400698401),(1661,981886983549706264),(1662,7986872375),(1663,12214788208),(1665,981886985562972214),(1666,842260002139545633),(1667,684612570140893207),(1668,98967590600816),(1670,932332544376094865),(1671,927825092632322126),(1672,981883686357368922),(1673,837753100084912186),(1675,1035894442332856384),(1676,837748703783444496),(1677,549504031027347503),(1679,702645112270495777),(1683,8670987648569691291822),(1684,128655343706224),(1685,5718927546100824137750),(1686,1053968769125146726),(1688,128653061865505),(1690,126456320417850),(1691,53332488683552),(1693,549504033309188158),(1694,7986897008),(1695,126451824091248),(1696,1040450275608486038),(1697,981897980947685454),(1698,968390482211307670),(1699,4169401060405050613791),(1701,128656685785152),(1704,963853890657984601),(1705,126458199466096),(1707,549504033107746863),(1708,120408805474463),(1709,119857371365409),(1710,837753101829955608),(1713,981886983012835344),(1714,711654510547968025),(1719,67078129041467),(1720,4464630033127280664598),(1721,126457662529632),(1722,968376736504078399),(1724,1035947773545898086),(1725,126456320352314),(1726,15435948128),(1729,102262836715632),(1730,14362214489),(1731,102262836756595),(1735,128655343706208),(1739,118210050850999),(1740,549504033309073455),(1741,15436021871),(1743,15436013632),(1744,113261912113209),(1745,120411020517559),(1747,4464621008332886638617),(1749,126456051982448),(1750,53332488618016),(1754,981897974974726225),(1756,86869606842478),(1757,963870384003596350),(1759,121502545149984),(1760,102815008759953),(1761,6419876808651683659807),(1763,116010759012502),(1764,644048833722179610),(1767,8117288054694580789388),(1768,508960090381090833),(1769,102816619372607),(1771,851247953900666912),(1772,529893348768790933456128565262),(1773,581888342203303770540000665626),(1774,549504032906395695),(1780,8633580662093150281742),(1781,5829675564537491963918),(1782,1053929182411538462),(1783,1053968764830138430),(1784,120410617757875),(1785,833266547921461360),(1787,549505682375368766),(1788,981886980864598043),(1790,549502383840256055),(1795,4464621025927757422624),(1799,8596727727235715833911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb541e983f10ddd 0xae6375853305b2 0x349a028c0510df2 0x11d408842c788ea) (w 0x112c18d85ea859b 0x1532170c3a9066e 0x1bc437a82db05aa 0x123e3e086f08837)) (q (w 0x73e16b82d5039d 0x153637484b58dea 0xcdc44784f50809 0x1ae40d384b50dd2) (w 0x1442a5828305e2 0x10941db816489eb 0xede23a81a70422 0x1be437680250571))) (q (q (w 0x11d41db86b90aa2 0x86c0a742b980a2 0x106c27a82b9140e 0x13d628a810a8573) (w 0x224c038806f1141 0x1bc1d186ec8bd7 0xeb416543a392ce 0xb2c1d185128597)) (q (w 0x254c15c85eb0caa 0x136c374805108ea 0x1bd426b86f30836 0x2e5415c8c230d16) (w 0x37c59886828597 0x80459184db0dd2 0xb6c20d83b70a06 0x308c26b86f305b2)))) (q (q (q (w 0x1ae437a8b950572 0x92028c0510596 0x1ccc02842b988ea 0xb6416a83d280a3) (w 0x1a84030805e8597 0x1a821d1c6ef00a2 0x20fa1e9c0510ff6 0x135c37985eb88ea)) (q (w 0x123c02886a107a6 0x4c03086e90352 0x14435083a30d72 0x149437c40618dde) (w 0x18637586f500c2 0x4bc3628dc9074d 0x259c06280e10caa 0xea437786d10f92))) (q (q (w 0x12d4374868700c2 0x18425a86e9051a 0x1aaa030c0510d42 0x17c35043a38a4a) (w 0x1bba1e9c4b500a2 0xe8e37586f90746 0xf4c35c80610e05 0x8643c58996891f)) (q (w 0x123c32a80a9008a 0xe8c37480510d42 0xb5c52e8820891f 0x154402886a105b2) (w 0x18437683d30d72 0x1bb438a848f0746 0x73c1e986b900c2 0x1a0461140618dea))))) (q (q (q (q (w 0xe8e26e86f4839f 0x374c30a43d38d0a 0x1a8400986b907e6 0x35d43758bab00a2) (w 0x4c2ba86870d72 0x14435082d905aa 0x18429582ca87e7 0x123e3b486f48597)) (q (w 0x18416c82db0a05 0xb2c1f886f8896b 0x6a424786e88597 0x14435082d705aa) (w 0xb5434084b485ab 0xb5603086ef0402 0x27345fb82b102c9 0x152c17886b901c6))) (q (q (w 0x95c0c381cf00c2 0x1bac05482d504a2 0x1a8403083f30596 0x2172165c6ef00a2) (w 0x14435083d30146 0x136437a42d58596 0xb5437843d38596 0x1aac37c42d587a6)) (q (w 0xb521e9c5710dd6 0xb2c2b585711652 0xb2e03082d905b6 0x36e216ac2a51861) (w 0xb2c38a43f38596 0x14ac56386ea891f 0x1bb420d806107e6 0x34ac4b343f3891e)))) (q (q (q (w 0x2f641f9808900e2 0x1b441658655025e 0xe8c24786ed0dde 0xd7c21443f38d72) (w 0xfcc34b435f866a 0x13121f9c2cb0caa 0xf74423448f8596 0x23642df43dd87ea)) (q (w 0x259c5f58af30952 0x39419b80510d42 0x12d61f9848f0dd2 0x23cc31a82b702c9) (w 0x2cc421a8beb02ea 0x34dc5798215113e 0x195409783f507d2 0x106c37786d10596))) (q (q (w 0xade37680510d42 0x115415980c517d5 0xb5c37c89010c6a 0xb2c32a812f05b2) (w 0x1a8437686ef0da2 0x1ba415b86eb00a2 0xade1f984b5091e 0xb5e02880a70d41)) (q (w 0x1bac29583a31845 0xb2c5ec806105ae 0x18215bc2b705af 0x7ac11e43a3903e) (w 0x1b441658655025e 0x107c01386f50dde 0x1baa11ec41b0de6 0x2f6416b823d0746)))))) (q (q (q (q (q (w 0xadc37985790596 0xb2c32a8697038a 0xb6416d8b28847b 0xf4a15bc57100c2) (w 0x1bbc15b885d014e 0x8f434280510d42 0x73c030423d8836 0x18611e82cb17b2)) (q (w 0x1a8403081a90a99 0x2244b5405180a2 0x73e0728aba80c3 0xb8a11ec2190e39) (w 0x33c08242b78666 0x92436542cb8066 0xb660bb8dda85af 0xb6e17881cf0505))) (q (q (w 0xb6c1d1c04d1135 0xfa46d184ce85b7 0x32ec16b889b1762 0xa0c17882db05b2) (w 0x41216cc1a90a96 0x6a42a580ff19c2 0xb2216cc2d901da 0x29c23842c9824e)) (q (w 0xf4e3e282db8756 0x22ea1f9c1291a6d 0x9da20dc3ab0466 0x121213bc2f101c2) (w 0xbc457684410756 0x107620e84848883 0xeac22ac18b1761 0x226c6c18d871976)))) (q (q (q (w 0xbc413b802313f6 0xa0c1788441066e 0xcd420e8ade84ef 0x250413b828305e2) (w 0x1e6213bc2f104ee 0x9dc1788adf0abe 0x226c1fe83f28883 0x10a43288d5d085e)) (q (w 0xeac03680a50136 0x11042a582f11b0e 0x1344134427784ee 0x592134c28305e2) (w 0x69c2b682c3166a 0x12f436682e28587 0xeb41f143f389a2 0x123e19b86468883))) (q (q (w 0x1cd203fc3a100fd 0x136c26c86ff13ca 0xbc414a44b58e72 0x131601e8ccc897b) (w 0x322a6c1411ba1 0x15b617682fd0ba6 0x2da2dfc0a7158d 0x2de05180d31002)) (q (w 0xf41b484130211 0x4c40d641098ad6 0x53c039848686d3 0x27bc2fe441391d2) (w 0x2daa2f9c4750f86 0x2e230ac2e30bfa 0x47446b81971726 0x2e745d88bb702ca))))) (q (q (q (q (w 0x350c1098069129e 0x120c44e851316da 0xb941f482df075a 0x1c7c19985770882) (w 0x1b3430a85f309a2 0x592209c41308ea 0x17ce5ce8bb702e6 0x226436084b51add)) (q (w 0x119c21a8db4896b 0xb7c5ce46359a6e 0x14f629e85b48c8f 0x33fc2dacbb110a9) (w 0x2e408e84b50a7a 0x191c0b28197032a 0x14542f988ef094a 0x144c22e821300d2))) (q (q (w 0xfa41d68483113a 0x1c7c199844105ca 0x185416f857709a2 0x65620984750d9a) (w 0x14401d80350afd 0x1dfc4058a42806b 0x22ac39c403b838a 0xbf41f482e705e6)) (q (w 0x254312800d1a82 0x41c35880890116 0x71461188d51912 0x17820cbcbef0b26) (w 0x104469b4213828a 0x129604a8b5885e7 0x15ea25ac0130fc1 0x46229ec00d114e)))) (q (q (q (w 0x13436045778146 0x2c411382788af7 0x1b3c1a688268bc3 0xd361c085750026) (w 0x2e54009857b0d39 0x20142f0885c8af7 0x15ec0bb8bd90146 0x205c5ca80130d3a)) (q (w 0x251440245e18702 0x205c5ca869d02e2 0x17ce00985e10702 0xe6442e8df10d7d) (w 0x11d4051800d0982 0x201433a890516ee 0x17840b88bd90be6 0x4c34e8381102e))) (q (q (w 0x2a429e45f3972a 0x2f6412a8089013a 0x2e5434e85e102e2 0x1b1c0098381102e) (w 0x12d229ec01304ab 0x9c448288a7069a 0x17842f986c70a7a 0x14f65ca80130d3a)) (q (w 0x1a742f0817112f5 0x205c5ec8b950026 0x267c33645f38702 0x17cc051834d0d8e) (w 0x15bc1388905114e 0x17840b88bd90aea 0x1a7425a8381102e 0x1a720b8cb950026))))))) (q (q (q (q (q (q (w 0x205c5ca80130a7e 0x4c0b882550702 0x31ec2bd42558a7a 0x178412a839702e2) (w 0x4e5ca80130d3a 0x5c65ec8a77042a 0x9565ec80df0025 0x2f640b8804f0019)) (q (w 0x2f640518af2809f 0x2ec434642718026 0x12d408e8a110d0e 0xd3612a8bd9022a) (w 0x13c1a683f70d35 0x28c0b880b1187a 0x2f62027ca1117b2 0x9c4125824702a2))) (q (q (w 0x13c12a801302e2 0x4e5ec8b95134a 0x308a027c51d08b9 0x5466a580b18026) (w 0x236a0b8c6210161 0x31416142478f56 0x92e22c85ab004e 0x90212ac9b70c49)) (q (w 0x2d9455642418026 0x53c10b8d2884e3 0x9244cb434d8506 0xd340538195042e) (w 0x12ec3478566842f 0xb9c3ae83c30c4a 0x112c39c833505c6 0x1d7c3e1898305d6)))) (q (q (q (w 0x1b8c10b894f137a 0x85e009834d014e 0x360c12480e507a5 0x85e0d4821705e2) (w 0x199c4fd846901f5 0xca420e8089014a 0x2b7c4d687a30c76 0x9dc17880e51282)) (q (w 0x1aca07dc2f10756 0x3ec1d683818962 0x3b416486e28787 0x26c3338b230c4a) (w 0x76c04480a500da 0x144c23a83c30e12 0x85c35880fb075a 0x328c178821b0026))) (q (q (w 0xa7c4b886e281f7 0xf0e67f8c228593 0x34da1e9c7db12f9 0x4c1e143f78fd6) (w 0x3ec07684e90787 0x4c6f5441d8026 0x12d642e80ec88bb 0x12ee59d8ac710f5)) (q (w 0x199c6b2808b13a5 0x16ac38d451d8d96 0x199c16a86e28a7b 0x360c06d864501c2) (w 0x1ac407286cb0406 0x319c563853c8adf 0x2b84333806d018a 0x15d606d80e10dc6))))) (q (q (q (q (w 0x35bc616823b0205 0x15d41d98953029e 0x1b2c3338073018a 0x2b8407289990c8a) (w 0x4c06d80e10dc6 0x1d5c66f82888477 0x266436580c512a6 0x4c07680db01ca)) (q (w 0x218c0e5883c8513 0x31416c8d3d0162 0x266432286cb0cce 0x3843718ae101ca) (w 0x4c11d86b101b6 0x72e00980ed0512 0x1b8c12882591859 0x1b2c333807300da))) (q (q (w 0x36c070864501ca 0x4c6c18c228477 0xcdc10484c88513 0x360c062887b0ed6) (w 0x1ac407286cb0406 0x360c61184790476 0x4c11d8dab01ca 0x1f241a783a68413)) (q (w 0x1f0c0ed84770c3e 0x1d4039806d093e 0x199c06280270a7a 0x82411d86b101c2) (w 0x38433380c5020a 0x38406d89fb0026 0x2174635871a8413 0x3144a988d50976)))) (q (q (q (w 0x384333807300da 0x21742b7423b8412 0x72c104807300da 0x1ce211dc23b0412) (w 0x48e32286670246 0x15bc4a9814f0785 0x1cc03681cb10ba 0x36c091823b0412)) (q (w 0x122c67641cb81c2 0xb6c38d42098396 0x72c35882090a56 0x34fc245420999fa) (w 0x8240e58d531b56 0x8ee12487f48413 0x1d7c133859f0ebd 0x1bc28885150c4a))) (q (q (w 0x72c10484870136 0x48c4d442db875e 0xc2c3af45158c8a 0x15d6217830a8adf) (w 0x1c6c1d781cb0852 0x1ac416d87390ebe 0xebc0e587a308ca 0x361469b42db8dc6)) (q (w 0x167e21787390af7 0xb6c0e5848b0852 0x4bc39c448b875e 0x4746ac86670bc3) (w 0xb6e16d86e30916 0x234245c013103d 0x1ce4097871b0c4a 0x1b2c4cc8286811b)))))) (q (q (q (q (q (w 0x17ce0098b56850f 0x8040e587a3050d 0xa1e16d8d8300ee 0x2e040f084c103b1) (w 0x12cc3b58a9f02ee 0x1eac025842d0676 0x51c32280270e72 0xa1c6ac80b50236)) (q (w 0x1dc03781cb0dc6 0x15ba0f0c7090d96 0x47439c8429085e 0x1912143c1cb0646) (w 0xc8e08e81491352 0x2e400886890a29 0x199c03780690646 0xa1c4f98667012a))) (q (q (w 0x1b2c03b806f00d2 0x89c0ad82290d62 0x78453482db043a 0x1c6c16d8d830412) (w 0x240c371415b8026 0x80410486b1011e 0x4c0ad86250e36 0x13045bb827883c3)) (q (w 0x2bf40bb842d1702 0x308c38487190ed6 0x1dc03782090396 0x82c0ad82db1b06) (w 0x824534801303c2 0x56e00982db1b06 0x1dc03784710ed5 0x8240e5815b1846)))) (q (q (q (w 0x56e00982db1b06 0x1bc10484bb1845 0x56c4b382db1b06 0x78600980770396) (w 0x1b2a078c0f115f9 0x15ba105c7570ae6 0x10bc39c86e3025e 0x224c38d86670852)) (q (w 0x1bc104820b01da 0x1dc0e5815b12ce 0x155a0adc01303c2 0x260c2cf41e18026) (w 0xcba105c46d0c46 0x82c4a6421d85ee 0x56c03781cb1126 0x259c1fc81e100ee))) (q (q (w 0x72c03b82db0412 0x2534037848483c3 0x56c0e58077131e 0x199c44487f0844f) (w 0x51c52642298026 0x8a45dd81c1022a 0x10bc037820901da 0xcec10a86b1129a)) (q (w 0x4e438d81cb00ee 0x4c32286e30e72 0x7042af8b428383 0x78419d894d0f46) (w 0x89c0ad81cb00ee 0x4540a382548383 0x1ce409c842f0416 0x180c3d186450dc6))))) (q (q (q (q (w 0x1ce4371813916fa 0x1c6c0e087a30c8a 0x10bc0f08709044e 0x1bc03b815b129a) (w 0x222462c41c18396 0x72c483420b8cce 0x5d412b42278382 0x1d7c46e86b1009a)) (q (w 0x4c14f80710382 0x2fdc0d28d090e72 0x1b8c0e0829d0532 0x89e5a281cb044e) (w 0x89c2ce84650dc5 0x13a430c42278382 0x199a12ac0130e32 0x3614445427980b6))) (q (q (w 0x349a143c71b072e 0xb6c6c18209156e 0x85411d4323872e 0x1d4443d85ce865f) (w 0x1b2c16d81cb12ce 0x5dc1b687b28677 0xcbc19d85570946 0x11ec216863b0412)) (q (w 0x4c16d81cb12ce 0x8242b987568677 0xdb600980ed0d96 0x72c1b6832312cd) (w 0xc8e16d86cb0406 0x1eca1b6c91708b1 0x177c3a8442d96ba 0x11ec3ab807101e2)))) (q (q (q (w 0x9c16d81cb0ba2 0xa1c35840f18026 0x224c33383ab01e2 0xa1a078c1cb00e2) (w 0x1c444986670756 0x21746f742878396 0x17440a782870d62 0x1c40e580770412)) (q (w 0x1ec461142878026 0x218c322446d8026 0x11b43ab8405088a 0x6a442e82d7122e) (w 0x224c33380770412 0x10c07880710396 0xdb435842d7850e 0x3c4143804305ae))) (q (q (w 0x1c40e588930cce 0x155a078c3ab0e36 0x11c2e88287829e 0x3c403b82090396) (w 0x3c408742d78026 0x1dc16b89cd053e 0x17421b6c6e30026 0x1dc143846d9666)) (q (w 0x10444042878026 0x34244b189388947 0xcdc55584050372 0x72c11d8beb1772) (w 0x6e603b807105b6 0xa1c11dc2790e71 0x8240e584a30cce 0x3c41d5871b00e2)))))))) (q (q (q (q (q (q (q (w 0xdb20dcc1b90d62 0x72c0dc82d7145e 0x72c51741b980e2 0x6e40788322850f) (w 0x9c429802a85af 0xc8e00980f101da 0xdb60098de901d9 0x1ac41438bf104a1)) (q (w 0xdb42e882d7008e 0x1c40e586e30ece 0x1b2c07880ed00ee 0x4c19186030372) (w 0xb5e1048556850f 0xb6c0dc8d8301e2 0x247422e43238026 0x11e417c84890246))) (q (q (w 0x349c4da80270082 0x169c19183370ba2 0xe9407881b9050e 0xb5a078c2db0396) (w 0x3c44b382db0c76 0x10b20dcc0130396 0x82444980450112 0x6e40e580f112ce)) (q (w 0x4c16d86cb0406 0x1b2c2c28b868373 0x28f2143c2db0112 0x1e403e862504c2) (w 0x1b2c16d86e3050e 0x3c40ad81b90cce 0x21ec05840798396 0xb5e48e851c850f)))) (q (q (q (w 0x18ec1438a050a79 0x48c48e896708f6 0x8240dc866700f2 0x1e616d81cb01e2) (w 0x1e435880f10675 0x20e43d1812280f3 0xb3c07881cb023a 0x1212091c0130dc6)) (q (w 0x164c09141b98136 0x259c1978299053e 0x78403c81cb01e2 0x3c431d89670aae) (w 0x4c10482db0396 0x9541138c2280f3 0x1e438482090396 0xa22078c1c10026))) (q (q (w 0x48e16d80f10412 0x7863b58c670969 0x199c384808d0dc5 0x4bc0dd8106811b) (w 0x36143718013012a 0x1ce438d86670e12 0x7820ddc0790246 0x217402641e18026)) (q (w 0x2640f08c22844f 0x82404681bb0d62 0xb6c0788d8300f2 0xb5a0ddc0130382) (w 0x29c31286b10f46 0x10a44c784710372 0x6ec1d581230ed6 0x6e607880790396))))) (q (q (q (q (w 0x22404782330e35 0x1e4091876b0372 0xb6c0558261170e 0x6ee35880f10d96) (w 0x47432285930359 0x189404b8875108a 0x6e407886cb0376 0x56c0f041bb8dc6)) (q (w 0x1e409180f10146 0x48e0dd80f18372 0x1ce430187eb089d 0x21dc6e0811d0286) (w 0x224c087415b8246 0x43e00981390f56 0x3b408980411341 0x36b408789f3028e))) (q (q (w 0x14cc37187eb0272 0x19144cc894f0d62 0x25c09187390026 0x12c5b7410f82b6) (w 0x319c611894f1b82 0x56e00980ed0246 0x1c6c04b88e1021d 0x51c0208112821f)) (q (w 0x1eac3f58dac8377 0x454471811d0e72 0x25c091889313e6 0x56e0ad810f821e) (w 0x1ce42c981410f05 0x5b40ad81bb0c06 0x1b8c358810f01da 0x1b8a087c013012e)))) (q (q (q (w 0x48c3f586451426 0x56c6a0804c82b7 0x1fac2bd415b8e72 0x25c0ad81230e72) (w 0x43c05a85c5023a 0x56c3d58dac82b7 0x4740a387390fd6 0x48c08785c5016a)) (q (w 0x1fac09c8564821f 0x1ce43af86e30c8a 0x48c087807501a6 0x277438d410f812e) (w 0x7060bb897a82b7 0x25220e5c0a50329 0x23c39c871b1aa2 0x23d417682fd0e36))) (q (q (w 0x15c408781231676 0x4f44fb42098382 0x72c39c8c05023a 0x4f608786250412) (w 0x72c104c5db0e35 0x18943848b3b06ba 0x4f40e086b1021e 0xbb417e820884ab)) (q (w 0x43c312825514d6 0x4f41bb81c10d62 0x266445f413d8e72 0x1ac445c80130dc6) (w 0x21ec3b580450c4a 0x13042894209823a 0x1c403780a50b02 0x2d1c10480d31126)))))) (q (q (q (q (q (w 0x20e40228739009a 0x43c09e876b10f6 0x1ac4130813a827b 0x612104c01301da) (w 0x1b8c30182090432 0x1fa42bc8625028a 0x4f408780ed18ce 0x354408e83f70026)) (q (w 0x235439c810f0396 0x616091813d0efe 0x8263f58d1f1a6d 0x1714358897f02f1) (w 0x72c39c871b030a 0x1dfc46a87e912a6 0x4f60878625027a 0x2bda0bcc1450671))) (q (q (w 0x319c07681790f56 0x616009871b0c4a 0x48c3958a191125 0x16bc005425581a6) (w 0x2bdc0288389070a 0x3b42738baf0862 0x18943a1860304aa 0x1c6c6a883990ae2)) (q (w 0x34c678818506b2 0x48c395810f027a 0x243c358400b8026 0x43c312800b1002) (w 0x1cac09e871b0732 0x782005c7390246 0x22406f82151a1a 0x293423984d50a1a)))) (q (q (q (w 0x1c6c1cc810f0e72 0x2c091872b027a 0x37c0a685c4830b 0x1ce452684d50a1a) (w 0x48c395871b0732 0x4f40058185021e 0x107c199887a8017 0x96409d414d86e2)) (q (w 0x1dfc4f284a90277 0x104022860301da 0x294371810f0c4a 0x1320c2c0130016) (w 0x29439c8185083e 0x27a439c41858016 0xf8c01f811d07d2 0x1cc03b88210b8a))) (q (q (w 0x61463381e101da 0x616009800b014a 0x3140f0c9990765 0x29409e8a8d022a) (w 0x15ac2b8823f0d96 0x3b40c286b10016 0x78212ac01318ce 0x1b2c3958645019a)) (q (w 0xdac3d5878083c3 0x1ce412a811d03c2 0x48c63380ed047e 0x4f42b8856b021e) (w 0x4c0c286b10016 0x514449896c83c3 0xda4169864501a6 0x4740f0800b014a))))) (q (q (q (q (w 0x18940c286b104c2 0x2ada11fc013021e 0x1dfc4f28111072e 0x1b8a12ac5710ad6) (w 0x1e7c423423f847e 0xe8403b829d0982 0x23541fa89e50222 0x43c06f80ef0efe)) (q (w 0x7840c2800b014a 0x8fc41c82548513 0x78414486cb0406 0x2c05281850d62) (w 0x15444f0800b827a 0x4f600981230e56 0x2c31f8d3f0161 0x616091872b0aa2))) (q (q (w 0x4c0058d3f1845 0x12a409d860283c3 0x3b40f089e50336 0x189409e86e3030a) (w 0x48c3958551021e 0xe04146413b8026 0x308a09ec3ad0432 0xeb44f2813d1b56)) (q (w 0x1cac2a8800b0276 0x308a09dc0130246 0x48c39585510016 0x4ec67681858026) (w 0x1ce452682088277 0x2940ad86b08337 0x1544005813b0146 0x4ee00981230e56)))) (q (q (q (w 0x56e00987bb0e55 0x76a0c2c16d0309 0x2c720f0c0a30382 0x34fc0bb82099b8e) (w 0x28c38480b703c2 0x1ce408e81850d62 0x2ff409d81450f56 0x4740a287390f56)) (q (w 0x2ef409d810f0c4a 0x2c61181850d62 0x4c091872b0aa2 0x266409887fc8277) (w 0x43c31280a30dc6 0x1914066855104f6 0x336091872b0276 0x334358816d02b5))) (q (q (w 0x21a066c00b0246 0x2c61180df0a5a 0x334365812301f6 0x37c0d941318026) (w 0x96416780cd0d96 0x4c43588d9703a6 0x3343658915023a 0x212c3f541318026)) (q (w 0x48c10a8cf11a6e 0x293439c80cd0d96 0x66a09dc10f0262 0x23c5ac821b1096) (w 0x4c438d8a4d0276 0x1b2c08781230e56 0x4c39840cd819a 0x4c65ba82e2821f))))))) (q (q (q (q (q (q (w 0x24aa09dc01313b9 0xac082415b8026 0xae009866701da 0x9020c2c0130e25) (w 0x14b4365819b8406 0x4bc10c85448367 0x1ce406686670dc6 0x1c220f0c0130132)) (q (w 0x48c395878b105e 0x33433386e3025e 0x1fa44e0423f8e72 0x2d3c079842f0f26) (w 0x1cac0158149003a 0x199c371812f0246 0x1b2c03e8739019a 0x37cc0f0829f080e))) (q (q (w 0x86438d82270faa 0x3b212ac0990e72 0x954113804d047e 0x86439c84070d96) (w 0x4c0f0829f0132 0x1fa46768c22844f 0x1d43c986050fb2 0x2bcc1168249132a)) (q (w 0x784113899911a2 0x4c10c81230132 0x29c28d8d4483c3 0x89e0f08219075a) (w 0x189411382bf0e35 0x33433386e303c2 0x1ac464186e283c3 0x199c11fc71b044f)))) (q (q (q (w 0x9560f08739019a 0xe32081c0130205 0x12442e082cb0052 0x4c21883b50b62) (w 0x328c611428980a2 0x1c24301814d0efa 0xddc14487f90712 0x1cac3a1867908ce)) (q (w 0x4c01383410112 0x2241f182e7020a 0x40c0458625075a 0x48c39c875f19fe) (w 0x78435880cd0cce 0x253a0a6c01304aa 0x34dc39c40fb81f6 0x334333805b029a))) (q (q (w 0x1e1c3cb405b8e72 0x9541d6805b07d2 0x53600981d080b7 0xb4a0e6c0130399) (w 0x4c16841d18026 0x41e009810683c3 0x90a082c0130209 0x4c16742438026)) (q (w 0x916009824484ab 0x276a144c0130b95 0x14400042bf8026 0xb3e02885868003) (w 0xb72168c0510b11 0x1442db42d380a2 0xb6e028857e85af 0x272216ec01313a9))))) (q (q (q (q (w 0x4c07643238026 0x88e028822281db 0x2a2a197c0131545 0x4c18e43338026) (w 0x660098018863b 0x1242003c013000d 0x14463b433b80a2 0xd76028884c8683)) (q (w 0x24e02880130125 0x2c021b4c01313d9 0x4c277436b8026 0xe060098b0a86db) (w 0x25721c2c0131191 0x4c61a43898026 0xe860098df6871b 0x33921d2c0130a0d))) (q (q (w 0x4c3e043f78026 0x10b60098a6c880f 0x2c3a0f8c01303e1 0x4c6ee444f8026) (w 0x11c600984be88bb 0x189a239c0130bf1 0x4c69d44858026 0x128e00984cc8923)) (q (w 0xed2254c0131a35 0x4c276405180a2 0x9960098264876b 0xbfa14ac0130529) (w 0x4c19842ff8026 0x93e009824e8663 0x36ea136c01304d9 0x4c47b44b58026)))) (q (q (q (w 0xb2e00982ca8977 0x12f216cc01305b1 0x4c08444bd8026 0x12fe0098bee8213) (w 0x612009c013032d 0x2cec05841859b56 0x13360668666832f 0x902276c0890205)) (q (w 0x178c33344ef8402 0x1b8c2328cf1025e 0x209432245078e72 0x141c39c81230c6a) (w 0x2792220c44107d2 0x20946394507875a 0x3b4077866700b6 0x33fc07d8507097e))) (q (q (w 0x48c220835900be 0x120c3d684768883 0x3ec0c2844100da 0x14361ac805f0246) (w 0x3ec08887e90785 0x14341ac805f0246 0x189416487988223 0x3bc04d86670d62)) (q (w 0x11041ac805f0222 0x1dac1db8b3a8223 0x48c07d83c28593 0x10721dbc1110592) (w 0xedc08887090246 0x22240938106876f 0x2a407686250cce 0x4441db82490142)))))) (q (q (q (q (q (w 0x44637184410112 0x8ba073c0e7038d 0x29c3ec412781fe 0x8be06f8d04838f) (w 0x912124c52515a9 0x148c66843b78a66 0x43e291810e8787 0x1ed220ec4d90929)) (q (w 0x136c1b34441973e 0xbfe29282fe86cf 0x13f224ac5210161 0x3bc05f44fd9166) (w 0x14564358dec8a1b 0x2c228dc4e10161 0x215c0ff451d8a5e 0x122e245800c83ff))) (q (q (w 0x2cfa297c8030161 0x2c229ec0b10b56 0x25459f454589ae 0x135c32145579152) (w 0x15be14180b08acb 0xaec34e45739806 0x35ba15dc6af0d62 0x10a22bdc65119b2)) (q (w 0x314082457f8752 0x161e06581028b0b 0x4122c4c0c5057d 0x1f9c058459f804e) (w 0x28c09e81da8b5f 0x16c643680b0827b 0x2c2272c4e50161 0x6ca2dbc52d1196)))) (q (q (q (w 0x322e0c2610116 0x16ac2e5c089083e 0x1d420d9cdf90366 0x28140cb45b78b6e) (w 0x360c23d852d0b6e 0x16de6fc85ab001a 0x33c21984ff1449 0xb6c16988fd040e)) (q (w 0x16342c785910b4a 0xc4400183b900f6 0x88409480af015a 0x251c47585430486) (w 0x17d2001c3fd0116 0x152203dc03f008a 0x20e436940ad827e 0x1fcc09f811d015a))) (q (q (w 0x2ac3f940ad8156 0x256402087b8815f 0x4fc055811d116e 0x2ac22880ad015e) (w 0x205408e8a668157 0x2b6055861b026a 0x2be076809713e5 0x2ac30d80ad18ce)) (q (w 0x2b626e80cc8157 0x2ac08e883901da 0x33e04b82128157 0x4a635b812f0ca1) (w 0x94c0fc82b50e59 0x84e1be8484840f 0x187a110c0951ae1 0x8ca129c3f505ca))))) (q (q (q (q (w 0x136c3954233814a 0xb742fd42b58dfa 0xb761d88afc85a7 0xa2e28c89250515) (w 0x142172c20310f1 0x14fc07643118676 0xe601c81068763 0xee636b80d10d6d)) (q (w 0x2418482db00a1 0xb2c207836306ca 0xb2e24a873c8013 0x1122184c08505c5) (w 0x14b453a43638766 0x125652780ec881f 0x2c227fc1fd0161 0x1741214549829e))) (q (q (w 0x163e47480b08b1b 0x1f0a2c8c0890485 0x137453a45a58136 0x177e60980b08bb7) (w 0x6f620f81bd07e9 0xb8a2f1c42d0891 0xeb447f42fb85f6 0x181669a80b08bf3)) (q (w 0x1b7c2ff81410e69 0x18563d980ec8bff 0x1b0230cccb50e69 0x6342cc41298252) (w 0x2db22ccc1dd03be 0x36c311461f8fa6 0x109c313c9fb0756 0x4e43244635823a)))) (q (q (q (w 0x3b425485210c66 0x1041bd809f13e6 0x144a323c959026a 0x2c232aca4b0932) (w 0xf9c32a844902da 0xdec274864703b6 0x27cc076811d0082 0x1cc4ac809f026a)) (q (w 0x27c08e811900ea 0x27c33d464792b2 0x195444c8d6e8ceb 0x1d403981db07ce) (w 0x19542908d6e8cab 0x1041bd84e90e7a 0x291c08e86470cea 0x27c09a89f301da))) (q (q (w 0x5b46b7464792b2 0x27cc076837b09d2 0x11244ac809f026a 0x4743238a1b0376) (w 0x256404f8135148e 0x19420b6c11d151a 0x373a0ddc6310242 0xb8a1a7c34f06a6)) (q (w 0x27ec08e834f118e 0x5b418980750fe6 0x20346ad437b87b6 0x5b417684f10c6a) (w 0x1264561825687b7 0x136c19144998692 0xf6c24c8cb68c8f 0xba4173835306a2))))))))) (q (q (q (q (q (q (q (q (w 0x474050837b07c6 0x5b431a89fb0fe6 0xd3a174c3130602 0x149c1de434f80ea) (w 0xdee26d823a86a7 0x32dc1a48475049e 0xbb422483531296 0xc046ad84f106ee)) (q (w 0x18d40b689fb0626 0xc041a883928603 0xf9a174c31305d2 0xb9c4fd811d069e) (w 0x2842f143018fe6 0x1fcc1de82e90602 0x5b4278837b02da 0xc4e1cf83de8603))) (q (q (w 0xba4180809b07c9 0x25a2174c16d0fe6 0x14c429484490142 0xc0420382788603) (w 0xd263f983f50c32 0xd241a7c4070e71 0xb9c1fa86190602 0x1fcc40a838f0b4e)) (q (w 0xb8a174c2e902da 0x3b2180c7851056 0xda41de43498086 0x32da1a8c16d0c32) (w 0x139c26f80ed0602 0x5b430c881506a2 0xb7c00885d68603 0x205408e89fb0602)))) (q (q (q (w 0x460b687f302da 0x13920edc09b03b5 0x13c41de86190a46 0x323a008c16d0022) (w 0x20ac1f182e300ea 0x2dd216fc09b00fa 0xd1c2f143018802 0xd5c26584b701da)) (q (w 0x32dc19f84e10656 0xcfe2788d5b12a6 0xd8a1a8c4e90645 0xcfc1a880ed10ba) (w 0x4a46ad83bd09e2 0x3140398b31053e 0x105400f80f501fa 0x18d408e830105c6))) (q (q (w 0x20ac04d82e902da 0x5b440a807d0022 0x3b2008c16d13f6 0x124427841f983f2) (w 0x5b400887f285d3 0x8c222857e8023 0x1fcc51d895901ae 0x474213416d8022)) (q (w 0x1043be84188603 0xc044748a3103b6 0x27c00889690826 0x152c523416d82da) (w 0x5b6008816d0046 0x8c2a581bb197d 0x5b4313861e8377 0xaac07940118022))))) (q (q (q (q (w 0xabc3a340838106 0x1fcc008811d003a 0x18a00ec81513f6 0x59400785cd031a) (w 0x26c03e808301ea 0x1fcc008811d01b2 0x18e00e881513f6 0xb8c0b2820f00fd)) (q (w 0x26c03e8b75001e 0x7c17385d701b2 0x27ec40a801d00c6 0x76008811d0fe6) (w 0x4400e811d1229 0x760a28a8c8023 0x2c2031c2610485 0xeec1f3407f97ea))) (q (q (w 0x299c321408387ca 0x1b8465b8d310272 0x30fc0de40f3823a 0xdcc176899c81eb) (w 0x53a09cc37708c2 0xa0c136414589de 0x60c0c081cc82db 0x60e5d680ec8303)) (q (w 0x3b20c6c1a101d9 0x10bc4db41a18496 0x1b6427e8652839b 0x98643380b08497) (w 0xaae23a897f0709 0xc5a157cbad0ebd 0xfdc0764227844e 0x5160a280b08603)))) (q (q (q (w 0x3b219fca95029d 0x99c0a242c38586 0x99e0ad800c828b 0x32ea1a8cb5101d9) (w 0x1e7439043539762 0xd8e013858486af 0xd862b88361020d 0x36141f884d70eb5)) (q (w 0x218459083c486f7 0xbfc3954385801a 0x145c1b686668727 0x35ec058439f8ca6) (w 0xf1639480b08777 0xf6e35884d90d59 0x1cbc32484351381 0x14942b888670d9e))) (q (q (w 0x2a6c05843df801a 0x1066152838c87ef 0x1cd2213c5650c89 0x166457e434f869e) (w 0x11864e180b0886b 0x86404c80db060d 0x6c3514307875e 0xc2c386401b812a)) (q (w 0xf4423344998886 0x5dc16e843487a3 0xc8e19186ce85bb 0x111a21ac0110915) (w 0x371c0c544478112 0x62a25bc0890317 0x167c16e44df8142 0x111c42744e58112)))))) (q (q (q (q (q (w 0x2540ca800c888f 0x14a608184fd8112 0x2c44006453181a2 0x1c3426f8d0e8acb) (w 0x162e2c582dc89bf 0xafc173808b0c51 0x22415f45cd8e7a 0x189e1f88ab88bc7)) (q (w 0x9d22e5c0270b95 0x1494249427585fa 0x1b3c32386ca8c6b 0x41232ac6bf0d76) (w 0x2b5c301402d805a 0xb429080b109b6 0x139415f402d81a2 0x19d66338a7289cb))) (q (q (w 0xfc4281806107a9 0x139407640618732 0xb4384870d0cea 0x1bfa016c7ab01a2) (w 0xb6068802d05a6 0x822169c0a705b9 0x2c42ec8177014e 0xb4a104c4db06fa)) (q (w 0x37cc30643d5987e 0x233c6c2808d06c2 0x34f405883d5001a 0x370c07f81770412) (w 0x9640538afc811b 0x5dc44a84df06da 0xd84030800c86c3 0x1c343848c6308d6)))) (q (q (q (w 0x1c2444a8495112a 0x14842484061811a 0x1bfc39e8739011b 0x62a016c02d00c2) (w 0x3b400680a102ee 0x2ec433a88db1326 0x1cbc395872106fa 0x195401682f10dfa)) (q (w 0x22cc198402d85e2 0x62e19d858280c3 0x49645981250ebd 0xb7e0a48a2d05bd) (w 0x159c07e82350a3d 0xb9c1ff84d1003e 0xa24301814905be 0x34058835b085e))) (q (q (w 0x16ac312829f0fee 0x1ac42e083b30b6e 0x191c17880d11166 0xc4200fc2f1024a) (w 0x17d4082854d0052 0xfec516841505be 0x185c550800d07d2 0xecc17f836d0482)) (q (w 0x1a8c6d0820305ca 0x1c2438086730e1a 0x18406888b3003e 0x1ce200fc2f1005a) (w 0xbc400f86ff0922 0x2c200fc02d1166 0x22cc00f8029856a 0x1af200fc2f1005a))))) (q (q (q (q (w 0x14fa016c3e907ea 0xb41b6806184b2 0x1b0419184dd01da 0x1afc36785210d96) (w 0x234a07ec01f05e2 0x10c16941258b3e 0xa26053841e846b 0x14842ec872f187e)) (q (w 0x181a169c0fd003e 0x7440fb84710086 0x3b40bb880504b2 0xb7e3af849309ba) (w 0x7cc0ab82a1088d 0x201412c81d103de 0x318c23d84b109d6 0xd6424681c502ee))) (q (q (w 0x180c01587430cf2 0x162a015c0d101fe 0xcb45e441578086 0x2ebc01880370866) (w 0xa240068d85058a 0x55c0768579187e 0x1ce433c84930056 0xae17880d106b2)) (q (w 0xfc40abc3f50019 0x17ec0f7c36d07d2 0x18603081d103ee 0x2245ac80991465) (w 0x10c11a82dd001a 0x11cc26e80ed00c2 0x7c17882df0056 0x11ca015c2d301fa)))) (q (q (q (w 0x12dc1b6406185a6 0x9c402825908d2 0x68c0ff41f385e2 0x1cac0f988ad03ba) (w 0x31402b41a382ee 0x30041b888130102 0x2242608d110206 0x22b462081dd174a)) (q (w 0x318c0d1804305ba 0x137439480ed02ee 0x1cbc395872100c2 0x3f400f82d30056) (w 0x164c61f81b28057 0xac00f86b10d96 0x158c1b686c080c3 0xfd41f484930103))) (q (q (w 0x22cc00f82f104ce 0x20207ec0610056 0x80c0cf4081805a 0x9042e58104833f) (w 0xa840cf825f0b56 0x12340fb81e10546 0x12920cfc20301a2 0x68e35a800d070a)) (q (w 0x1df40d185cd07e9 0x1d6c0cf86070086 0x135c3a5867d0d6a 0x34407e84dd01da) (w 0xac45980610102 0x257a0cfc2f1003e 0x13e4099838b07ea 0xdb20d1c26310ca))))))) (q (q (q (q (q (q (w 0x17ec17f81b38aca 0x7dc0e841e18bda 0x22cc0d181e103e7 0x18bc04280bc8347) (w 0x2f0c54e80890b4e 0x34430839916b2 0x2c6c4328133037a 0x216068825904c6)) (q (w 0x107c09980890335 0xdb435440bd87ea 0x2f40068627094a 0x67c0d18043010a) (w 0x1374076808101a2 0xbc407f806101fa 0x18601588b3003e 0x1a9c17f82630365))) (q (q (w 0x184397872b0e42 0xac459801f05e2 0xba2015c5e1003f 0x442ec82f101fe) (w 0x1662015c02b003e 0x5dc021853f04de 0x1fcc21a84dd01da 0x4bc39c80ff102a)) (q (w 0x1124432888c80c3 0xbc407f812900c2 0x7c008812f001a 0x1244369401f8056) (w 0x124a030c2f10057 0x9c0de40858462 0x3f62cf81bc817b 0xb943098221001a)))) (q (q (q (w 0x1b5c36c80850d3e 0x18603086b70772 0xbc40ac82311485 0x21600f86330dc6) (w 0x440068d710db1 0x340428449012a 0x18cc37180610022 0x7e00f86d70dce)) (q (w 0x7c030cdf900b5 0x2c40da8c62810b 0x11520acc4a901da 0x2bf442e86390a16) (w 0x11f20cdc1770d9e 0x19d4076819b0142 0x1b3c36085ad06fa 0xb720cdc5690d76))) (q (q (w 0x20bc1b280ed004e 0xb74076419f8656 0x6541e8800c8347 0x213c044819f0eb6) (w 0x15c4386873d06fa 0x6ce427819a833f 0x20bc076821910b9 0x6ce0cd81b30112)) (q (w 0x30dc10282cf0b51 0x3b40f5803114c2 0x2240ca870705ba 0xb144278027000a) (w 0x149400681b30ce6 0x66e11b819b033e 0x10ea0cfc84f19d5 0xcc16885c30736))))) (q (q (q (q (w 0xcac2e483650862 0x67c27e80910eb6 0x15a42b8867d0d6a 0x215444c837d100e) (w 0x27ac1f2409199d6 0x2ec4427808907d2 0x2240ca86af0656 0x33ac0488527109e)) (q (w 0x66c44c88551012 0x66e23a8c628123 0xb720cfc9931761 0x2860cf80a118c2) (w 0x217431c850b1639 0x5dc050808915fa 0x33546da867501da 0x1bf439787210df6))) (q (q (w 0x351a048c5690122 0x66c0768ce1081a 0x1b041be8159114a 0x124c26d809101fe) (w 0x3b2050c09109b6 0x137459d81598336 0x2440508d430162 0x229413f81588143)) (q (w 0x28437e86bf0052 0x245d840298122 0x229427e81030886 0x1a74360837d0922) (w 0x136c00f86c30cde 0x28626d84928013 0x24426d84930011 0x2600f80850052)))) (q (q (q (w 0x2cea0cfc4930d75 0xfb4351819f0a52 0xa404880ff0012 0x40a004c01f010a) (w 0x13f40cfc0b30502 0x1cbc35380b1114a 0xa400482b50d7e 0x26042801f0122)) (q (w 0xafc01380890105 0x33b439c82fd058a 0x16b2014c6cb1bf2 0x2bd45d340858f16) (w 0x10bc0a4869301f2 0x2e6c2fe89c11a0e 0x6543be800d07be 0x31f404480270c0e))) (q (q (w 0x66c07681630b72 0x2404285710e7a 0x32048c0ff003e 0x11d40488525140a) (w 0x301a048c009003e 0x1442c183870956 0x20f416d82a30542 0x3b44e081eb0062)) (q (w 0x1420f82dd001a 0x58c2dc8089004e 0x15c43a5867d0e7a 0x7c0048029010a) (w 0x9c1e9400581fe 0x149400682fd058a 0x7c0428091000a 0x1e2c37d40058012)))))) (q (q (q (q (q (w 0x16004801f000a 0xa60d4819b0929 0x2bf2028c1a907ed 0xdec1b6825909da) (w 0x1e2c26b800d0e6e 0x34424a81a90162 0x7c030802900a2 0x14600280090352)) (q (w 0x7c1e280290e55 0x14400280090352 0xa602183d2800b 0x1ad2028ca650249) (w 0xddc1c78ce90b9a 0x14401480ed04ea 0xfd45328cff1132 0x11d466a80d11012))) (q (q (w 0x33ac53283f50936 0x14004801f1012 0x14617981028053 0x1b04016808109fa) (w 0x14004869d0d96 0x1ac2016c01f0052 0xb400f80050a62 0x21604d819480c3)) (q (w 0x7c00285310d69 0x7543174091805a 0x213c04484a11656 0x21443084930806) (w 0x9641318b1b10ca 0x18401680050052 0xdb2042c01f0122 0x14a4048c6a910c2)))) (q (q (q (w 0x281404280d10aa2 0x7c23a802d00c2 0xb601480050012 0xb4452802907ed) (w 0x213c044850680c3 0x2400f8739047e 0x21603080d1000a 0x1d6c092c4d70925)) (q (w 0x3d607a8b1a82c7 0x3d41b685450e6d 0x124a07ac3f507d2 0x1cda0d9c263167e) (w 0x6cc04882ff024a 0x2140b180f5001a 0x229401480050012 0xbfa016c061005a))) (q (q (w 0x2814030c00d033e 0x1afc23a84fd0e42 0xf12042c72f0e56 0xb43538085114a) (w 0x7c00480050052 0x1b5c4178052800b 0x1b4c26d89c70d6e 0x2600286e317ea)) (q (w 0x9c20f85e30db1 0x18d40064029858a 0xee436b82310052 0x1437186e70d6e) (w 0x7c29840098012 0x2434f86b70dae 0x4943704029800a 0x1b8c00488970052))))) (q (q (q (q (w 0x1600286d70d6e 0x2600280ff0251 0x13c439c88670921 0xa6097801101fe) (w 0xa2016c1770f65 0x356c00280090aa2 0x12ba004c00501fe 0x11d44778ac50612)) (q (w 0x134c31640298bfa 0x5d415e81650332 0x1252042c69302ce 0x440cd873910ce) (w 0x6a4002812f003e 0x151465b40918012 0x4439c886701eb 0x6a4002812f01fe))) (q (q (w 0x2dc2048c0910012 0x3b43c2802902ce 0x1ce443280b109ba 0x4743f9861f102a) (w 0x4bc00f80ff13f6 0x24422488090012 0x260028011001a 0x4bc07f80f50e71)) (q (w 0x2445280111012 0xaa004c0050122 0x1b9c29286e317ea 0x14008800d0012) (w 0x26403e81308053 0x66c02c85fd047a 0x20543f9847513f6 0x9c3c683c88057)))) (q (q (q (w 0x112404a8b910ada 0x205436c83f10056 0xee400f80ff08ea 0x4400680090dce) (w 0x184a00fc029000a 0x151437040298492 0x1b8c292801f0057 0x340048bf50dce)) (q (w 0x1222002c0050022 0x234367400986be 0x16636586bb003f 0x18c4046c0e90885) (w 0xe3436582d90046 0x1b2c35d86c100b2 0xcec019810480b3 0x7d42c1808d057e))) (q (q (w 0x2cc0e882a9054e 0x7c0118631011b 0x1b0c02c869d0ac6 0x1aec36086cf0cde) (w 0xeac214401f8d96 0xf410480ec80b3 0x176402c80c5020a 0xa94324844514ea)) (q (w 0xe343af84db0a96 0x48c00240598ebe 0x1484074c4910123 0x7c2a5800500b2) (w 0x16445980e880b3 0x201202cc01f0a96 0x137c00640e984b2 0xdb207ac70d07e2)))))))) (q (q (q (q (q (q (w 0x1c240bb80f501d2 0x36c00440e9912a 0x22431b8271088a 0x305c5c382d502ce) (w 0xbfc00682030a96 0x3b407486a31b42 0x1c2438688950bb6 0x7c2a5800500b2)) (q (w 0x16663180ec8013 0x1bfc26d852114e9 0x7c00487390e7a 0x7e35e84668013) (w 0x1b04365837d0572 0x16aa07ac009000a 0x12092c0b30502 0x1d8a098c0090bd6))) (q (q (w 0x67e3248163888a 0x6ce35a85ab0192 0x6cc1f88bb10121 0x1423a8025001a) (w 0x24607a80090262 0x293c4338ccd0329 0x66c076803d04fe 0x494006419b8e72)) (q (w 0x226435480250922 0x24439e87390336 0x2423a800501ea 0x9427e80608123) (w 0x1bfc38481310d46 0x11d404886bb0e1a 0x259a004c0050012 0x5dc42e8dc700e6)))) (q (q (q (w 0xd8c24e4061898e 0xfd417e82890802 0x18424a407384a6 0x143af80730bb2) (w 0x3c2048c0090352 0x24429081a9149e 0x14004806101da 0x56553801480c3)) (q (w 0x11b2048c88d0019 0x254229864901b6 0x1cf457683dd001a 0x3d619b86cf0d6a) (w 0xf74098c30b0019 0x66e2028337085e 0x219457683dd0121 0x3d40cd86c10d52))) (q (q (w 0x14004833700c2 0xebc4a9896680c3 0x26002800900c2 0x5600683f10029) (w 0x136c65f86330161 0x18600486d30dc6 0xae4048c15d0019 0x2436c8137000a)) (q (w 0x36fc202406180c2 0x66e00680f587e2 0x18436c86e700e6 0x3f2039c009000a) (w 0xbf4200849d018a 0x1a7c125801507ea 0x1b6437380ff00e6 0x1403083370012))))) (q (q (q (q (w 0xdfc4a9843e802b 0x240308337002a 0x254c3344009800a 0x494058401588ea) (w 0x1ce24886e280c3 0x219c09480550e71 0x3fc278812f0022 0xe441b740558012)) (q (w 0xf8457640fd85f2 0x154092c33701fa 0x2440a89fb000a 0x11144fd405581fe) (w 0x3fc4fd80050ec6 0x15602a81b38012 0x3429280730da5 0x6ec02a86e70022))) (q (q (w 0x14092800901fe 0x3fc004881513f6 0x12643af40098366 0x106436740558616) (w 0x242c01e8a7c80e7 0x994076870d0ebe 0x496004847b18c6 0x6ce23f84811235)) (q (w 0x2414181250529 0x542092c0091676 0x2414181250c66 0x16fc199800c824b) (w 0xa54004875b000a 0x2413280090506 0x20436541b5824a 0x11ec63188d48103)))) (q (q (q (w 0x75644686ae837b 0x7863ad84d70ebd 0x98c0ea84d700f1 0x281454d800d03c2) (w 0x11ec0da81bd167e 0x49600281250012 0x1b8437184d704c9 0x49600481250dce)) (q (w 0x67a0dac3a915dd 0x494002875f00e6 0x1692039c0ff077a 0xa944b88629077e) (w 0x202435a86cf0c92 0x67c3f281b4833f 0x1244386873d1012 0x494002870d0ebe))) (q (q (w 0x2466b80ff077a 0x16242bf419f80e6 0xea44f2808913ce 0x2c440481b587ea) (w 0x1cf4039819f03c2 0x2407f83bd19ae 0x3b2039c005024a 0x333c058402d805a)) (q (w 0x333c5d8834c833f 0x3429283f10162 0x4940048b3b038e 0x71c13041bd80e6) (w 0x2459d81bd1b1e 0x138433f41bd824a 0x32dc278812f10ce 0x2407f81bd0022)))))) (q (q (q (q (q (w 0x7560d68642837b 0x104c10080890481 0x344a0ffc42d029e 0x17745d883e90b4a) (w 0x1435d86cb06fa 0x98c0ff4205824a 0xf3a0ffc3150a4e 0x7fc006880900c2)) (q (w 0x1cc0928005040a 0x1860048b3b037a 0x2cec0308d8f03e1 0x146a030c1bd0012) (w 0x32dc27888090a9e 0x6f403080110252 0x32030c00901fe 0x6a400285bf0742))) (q (q (w 0x8412c87a8837b 0xfc407884d706da 0x3429281a9037a 0x1409280610b7e) (w 0x151439c41bd80e6 0x240de873703e3 0x16fc00685250352 0x6f6039800500c2)) (q (w 0x6f43f9830713f5 0x6f6002812501fe 0x7fe40485270629 0xfa44f284f50a81) (w 0xaea102c3f50752 0x4940de81ff0012 0x2c2104c073000a 0x1e2110c263067e)))) (q (q (q (w 0x824110856b05fe 0x18400481b5001a 0x49403981bd03fe 0x7fc0048661000a) (w 0x140928073037a 0x4bc2a781f080c3 0x7fc0308129196e 0x4940048073037a)) (q (w 0x32030c0ff000a 0x4dc0ae84850752 0x138c36c8005024a 0x250c36980090dc2) (w 0x1ce030805301fe 0x44094c1b70019 0x138c0d586e700e6 0x2403086e100a6))) (q (q (w 0x1cc2df812880e7 0x1b9c002805309c6 0x18400486e10356 0x240d5815080e7) (w 0x4a60308073112e 0xf9c04d89730409 0x225c09482fd0752 0x1409286e700e6)) (q (w 0x15d4552412980c2 0x494094800d075e 0x1cc34f86d90dce 0x2c2002c00500c2) (w 0x225c00481258356 0x9e2039c06100e6 0x1b64002807309ae 0x2407f80610dc2))))) (q (q (w 0x186527875e800b 0xeea039c0050a5d 0xbc400281299006 0x1ce178807282a3) (w 0x80c16280270515 0x1dfc178804d07b6 0x366c6be816101a2 0x1ce002815100e6)) (q (w 0x200c0a8cd870161 0x1a742b1808c82bb 0x2c401186310746 0x1b0c0ae88030d76) (w 0x23600286cb0cde 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,218255339896838),(1,1349355714405606949383286932245319886013956121),(2,15503671327),(3,727941992323222015751049527336),(4,129208119935007),(5,10671226991),(6,1753174),(8,1761313),(9,4198909435006787090463625127919647),(10,1058472920723660914),(12,737845512785097024938428432422),(13,581898014753630906328421752855),(14,118208171581585),(15,7896044186410062135328),(16,134704066871402),(17,102265118482547),(18,124259512541298),(20,5608355181796069474359),(21,1053909390933762112),(22,8634116660276856209454),(23,113811735363694),(26,1751943688910815247),(28,355801964828868615),(29,126456052006959),(38,15436537953),(39,1058472920119418994),(40,37178048031376093525303318),(41,127005874454574),(42,927794855726997536),(43,63173310847859545213141137),(44,127008761110574),(45,7651328026),(46,1035927976296177703),(47,102816619053134),(48,67078263324719),(49,4353724365610353369110),(57,8043618148894336352287),(60,14698537072),(61,788217355561451536),(63,981886981267898432),(64,4685749181841565791792740272914464),(65,968387732626915470),(66,581901640682471968832641048623),(67,968376734893424754),(70,4178636926807534303297102988705823),(71,819738702582046743),(72,117653113405472),(73,123615874942204640172941326),(80,531486884544241723),(85,87418624286753),(86,10671218735),(87,87421443252270),(88,8188248174),(89,544971293066715168),(90,824246153520562329),(91,927842140230508701),(93,7969808679346279465096),(94,1040449725315358735),(95,69823362131476081516896302),(102,1302640),(103,716158662683533454),(115,981886975428763675),(116,38385637007806747458785603912659902496),(117,995415378846400626),(118,1425454),(119,118210050777247),(120,14698340464),(121,128649974784033),(122,71032472508575398627041312),(124,8117346603139205382289),(125,119861196841072),(126,1040445326933696657),(129,17594266632214),(130,17594266632206),(131,17594266599438),(132,37177826616394118884220950),(133,16375799922),(134,5903665253401217867913),(135,4464575984431777832985),(136,118210050277488),(143,508942496047685664),(145,1794160),(146,1053944575305826368),(147,981886983817388059),(148,1035930177064820794),(149,932347938948333688),(150,86871620321313),(152,963836847221080096),(153,119309226369078),(154,10470162465),(155,113256207884352),(156,512550097373931790394121134102),(157,67077591982135),(158,1035946124077424754),(162,70726625091006877292240918),(166,495422350444249102),(167,15704932475),(168,837735509308366958),(169,981870487116668955),(170,194621209395299),(171,127008090218582),(172,1058472918306930734),(173,119854485848151),(175,128657491681403),(176,126458467835994),(177,14698127474),(178,12081004712),(181,1277980),(182,128650578870327),(183,6899870500373311791134),(184,1053968770467315830),(188,788217356501598353),(189,128658296397888),(190,8486344543255389225080),(191,128654806835287),(192,495427298246606889),(193,783688461931970592),(194,1035927981531283568),(197,2028377149487147582856308617043978),(198,102815948431406),(201,292766414593564689),(202,1058472920454709362),(203,128656685875318),(205,71032472540147876629323808),(207,8634004070281809608782),(208,71031291376486438624559135),(209,1040432129304018990),(212,13893034107),(213,128655343706176),(214,292766415130460189),(217,62129185759311),(218,571994494771501847447356047391),(220,14698135664),(221,837756400364838945),(223,102815746965618),(224,1040432130981879922),(225,680069384403935246),(227,127008022913138),(228,34760712756848120325087279),(229,1058472920454783090),(230,8154014876665941065753),(231,1058466321506164911),(232,35737886392352),(233,968376736504078400),(234,70727916309024102689472544),(235,8043618185731533291574),(237,1035946125620879474),(240,15704457327),(241,15704973435),(243,1067469673812541582),(244,69823841746828046554751146),(246,7748465774756885626994),(247,38385657139171345671491877038555856928),(249,508942495779127313),(252,54408192741708868270538785),(254,7986405406),(255,986388382073413746),(259,4462647625241213372246557157236769),(261,62266395036626552388706336),(262,100617462112370),(264,124257364779122),(265,4442367672172428807261992662589454),(267,118209781915760),(268,12282388594),(269,12550824050),(270,7933045821430000328857),(273,299617157025066729637415583816),(274,129206509478058),(275,450657931076115310909130989594),(276,62265509385731685428355104),(277,1040449725315407986),(278,842273745968218226),(279,102814739865633),(280,100612898152512),(281,127008291610783),(284,294663884419202946561789394975),(285,10604118049),(288,531455546046693398),(289,531455546046595094),(290,531454995955236886),(291,7600707143241640370208),(292,544983388365709337),(293,819742003801514048),(294,8671005662968670707854),(295,837755850273480814),(298,35738154893344),(302,11053922031468704976763639736124109587891098009634),(306,128650981564526),(308,112711351361651),(309,1040455770481934478),(310,67077927714871),(313,101717040857255),(315,118205755318287),(316,86868935581729),(321,15704481907),(322,770182610516664370),(323,128658296488054),(324,1040449725315604622),(325,3549773292486901275267282929860634),(326,1053960524197716082),(330,100063746351214),(341,4766938221730504733202942062174230),(343,540467693170843680),(346,119860592762970),(347,1058462474557808840),(350,508942495175229478),(351,436866758121570326),(352,1058472916629209118),(353,1058448727105191982),(355,71032915284523648158122098),(356,927844339320504431),(357,67077927714912),(358,71032915266509249380204658),(360,224852409663494),(363,1837523629186318408),(368,1058466323385409650),(369,14228750536),(371,119311441690777),(373,14832853192),(376,14630740083),(378,103366643630194),(381,1040449725651321031),(383,302093943761077187263253110816),(384,8670811923511693918240),(385,70730646931632093518160014),(386,62266542601553249636319264),(389,544988887400505376),(390,1053962167827308577),(391,15168135282),(393,972895731307823218),(394,986406528108871734),(395,86869069914142),(396,4501298320399321505818),(397,1058466323519627465),(398,544983387358937113),(399,65289705903524282327285908),(400,1053945128820097138),(402,1908873),(403,121502545150032),(407,391830761847857166),(408,927843786007953466),(412,788217906391629969),(414,70730646931632093517963423),(416,15052993577442286829597),(417,7895891073919074623510),(418,102264782405665),(419,1040432130981847154),(420,113809185431598),(421,4464544447139758333984),(423,126452025442400),(424,1058470170803527726),(425,510087515774605771733677572128),(426,432381302046842912),(427,981886979790856219),(430,4206118886174890213382),(435,508950743660150798),(436,67078330368103),(437,67078330392679),(438,302093037066712476841127903264),(442,1053962173465280654),(444,1058466321506164850),(447,1058466318552809536),(448,819738699427610656),(452,63229301317719),(457,4421867387539234902272207936217120),(458,995409330659524750),(463,450657931371290229989062213662),(464,67078330368087),(466,64878904459355),(467,1058466322915647630),(468,120410953375858),(470,14430134386),(471,14698569842),(472,127005942538286),(473,517946946456313882),(474,8486322012607902048303),(475,391843407506751510),(478,10604183585),(479,977343248056573984),(480,1035927977369919527),(481,4464575989931483717654),(483,1103511116020621519),(491,531473140380385302),(492,4353895519991332724758),(493,126456051916854),(494,1040453024387555530),(496,121510733349021),(505,8744815155061682692210),(506,127008090284239),(507,1053944575574327354),(508,932343539492151411),(514,129207382008015),(515,67078129066087),(519,63229301055543),(521,1040449721489907826),(522,14832697501),(523,126454038265912),(525,986406529719853206),(526,4464621029225151258671),(528,83567246057496),(530,129207784399021),(531,128653330341916),(544,69520835506141545387188306),(545,508960090381475872),(548,12214255649),(549,120410617757896),(550,981870487184056384),(551,64469789108232476598198605441363394594),(552,10201727009),(555,3837386685927263756335),(556,391843406298734606),(557,463918595744325646),(558,67078129016879),(559,292188005004832083848032673817),(560,126452025442368),(561,15436013623),(562,85769423691809),(563,53332220182560),(564,292751570045681678),(566,581898014790398278840720031775),(567,963870386419859479),(569,119854687215726),(570,129208120270962),(571,15705358563),(572,15436898419),(573,15705333875),(577,124259243876466),(579,986406526230118514),(581,117655932395630),(583,8670956121173276180594),(591,1017933926738837618),(593,927837190414401578),(601,66196436950026726450782222),(602,117659958984814),(604,1053944577856069660),(605,4058765613814977445902),(606,119858982183022),(607,126452025442351),(610,5571272530368129138719),(611,129207314800791),(614,917534),(615,963872583094001753),(618,6862891418540984459346),(631,806209208243904534),(632,113260301500449),(633,120960977428594),(636,100065222270992),(637,2914833287466285522969),(639,67077591719966),(640,8671010163818981802098),(642,1058432781971808286),(643,1040449725315334258),(644,4464580493531110973495),(646,69822365953252905672663086),(647,134155586650226),(648,134154512908402),(649,124258908258418),(650,1053942378967023646),(651,100066161795102),(652,544971292731129894),(654,67077592113239),(663,126452025417838),(666,123314861355260900778098742),(667,100615985537177),(668,70730683775565250262589585),(670,579410949011887460852303126554),(674,67078129066091),(675,124807254859944),(676,128654806794350),(678,508960090381361169),(681,14610375311811408511034),(682,842273747042017394),(683,8633895968497119977495),(685,15906595018),(688,113257885909039),(689,102266795671609),(694,8523328116583991533599),(695,128650780237934),(697,1053968764561678383),(699,100616052662414),(701,8633913982896099409950),(702,1035945575864393792),(703,990912328974418034),(704,1035945575932575886),(706,85214298890254),(707,409845160357371926),(710,569507428549931369830744973334),(711,128657491148910),(712,680108418677530662),(713,12214730809),(714,118761685508210),(715,995414828620832910),(717,12617998506),(718,120409074057373),(720,3350823),(721,11031603344631304355874),(723,116562259992721),(725,391843406298734618),(726,117660227395642),(727,126458199490670),(728,927828392845164574),(729,3252579),(730,62266394860986717348495392),(733,118761685827735),(734,18279035125076699032666660217813532742),(738,100616052662426),(739,508960089509019662),(743,63229301415995),(744,1058466322848104590),(745,396364600662482975),(746,4464621029226963206169),(747,7933018773990558343304),(748,14362271859),(749,531487985532100655),(751,126451756941408),(754,963800558974787610),(755,71032288036674493754171456),(756,117661569572942),(761,126457662619766),(763,117657408823312),(764,134154848264306),(766,1058472920589369458),(767,126453501706273),(770,1035930177064779834),(772,15436537976),(778,1053944578527313966),(780,126454441230369),(781,10200817688),(783,981886983952359457),(784,128658297176175),(785,986403777719517217),(793,7986896960),(796,127008761127078),(797,945869731537051763),(799,8523364149784896331926),(800,126454307012641),(806,1040455772025569327),(822,8523413693229088161951),(826,4178478472296005184516548727267360),(842,824246703410585742),(844,842273746773524594),(850,126458199982199),(857,945869733147590762),(862,117660227149882),(870,124259244089458),(878,837755300651688018),(882,1058473471284658290),(891,968391028410359922),(893,119861129699418),(901,101167351980146),(903,117658214129692),(907,1035945568885145632),(916,128657491091546),(932,16376414322),(935,8634112174265387573287),(937,118761685704818),(940,120410080764018),(944,972895730905194610),(947,9664077871),(949,15436726383),(951,55011954472535414842589214),(952,8670811988390866919538),(953,4538444013425616412704),(954,846779546565165170),(955,119859250684011),(957,8375353294700285845542),(958,1058459725644046478),(959,15436464239),(962,1058459725644292241),(965,1040449725315604594),(967,126451421356128),(968,126454038577241),(971,10201464921),(976,124256962101362),(977,120410617389210),(978,4464621029225822289967),(981,13825605713),(982,1058448728514576498),(983,126458199482487),(984,15435948139),(987,927828391099752463),(990,508960090112655377),(991,6161744005855139651682),(993,986407080079573106),(995,508963937866612783),(1003,510086307918688286936800813088),(1007,463901001410535466),(1009,932333094467453073),(1011,15436791927),(1013,981870488190722141),(1014,12282405017),(1017,10604445729),(1018,1053945129088696474),(1019,85769423659067),(1020,544988886527975456),(1023,87421577068602),(1024,100615985537169),(1025,15436013683),(1028,14362787959),(1029,15436529783),(1032,120410952949902),(1034,10604380193),(1036,128657491189824),(1038,981851246938669120),(1041,4058499894839557218318),(1042,12550643826),(1043,4464643552723061112888),(1044,544997684231733304),(1045,14430150809),(1048,1058466322848489614),(1049,102816283861146),(1050,968361891486441614),(1051,4464621029226963197977),(1052,113811198836895),(1055,124259512279154),(1056,4464548962835691593760),(1057,3793251339715486174726322009661454),(1058,986375740105891990),(1065,120410684514446),(1066,113261912449102),(1068,117659958960192),(1069,4058639516323945988113),(1072,117659958714422),(1074,12214599737),(1075,14362271840),(1076,117658348347422),(1078,113260301770782),(1079,13825335360),(1080,103366643802285),(1082,120407261962393),(1083,102815075917977),(1085,15705358447),(1086,292764214429425678),(1089,34156212980569307139530766),(1091,120410080534685),(1092,927828392173494287),(1093,396364601467789343),(1096,680108422301745210),(1097,932341340804694166),(1098,113257684557902),(1099,12214788160),(1100,12214788192),(1101,102262836715616),(1105,968388282987126926),(1106,128657491705979),(1108,128653464559646),(1111,837756400364838942),(1112,8486340029205837258813),(1113,12214788211),(1114,113257147269167),(1116,8671005645374336917646),(1117,1035946125889749142),(1120,103366643654770),(1122,4058499894839288782862),(1126,8486340030308973068315),(1128,102816686727321),(1130,15704899695),(1131,1044962122311000233),(1133,544988887064903712),(1135,1053962171786944566),(1138,927841588997636143),(1139,4353683833214512390166),(1140,15705260155),(1143,1058473471284396146),(1144,113812741693455),(1145,102816753819802),(1148,846779546565034098),(1149,4169401059852140388369),(1156,83567246254135),(1160,990912329042026610),(1161,837769594504372278),(1164,1058470170803519662),(1165,508966138500882511),(1168,247715573772009494),(1171,70730203781850436070662176),(1174,8486344547653704138866),(1175,819740898450939932),(1178,819742001720664094),(1183,120410617757855),(1185,927828388952268815),(1190,120960977617083),(1191,119859250684016),(1193,129208119681138),(1195,96218677321870),(1196,10470228001),(1197,3793251339715486237786613404139551),(1200,4169256924873861890073),(1202,87421577265242),(1203,1058466323049865370),(1204,968391028141899890),(1207,128656685785135),(1209,12215058489),(1210,124257364795506),(1211,972895730905194646),(1212,15168397426),(1213,100616455315570),(1217,118211594494102),(1218,12550774954),(1219,986391134678106271),(1221,129207784300717),(1222,8043618185731868467257),(1224,544997684567400496),(1225,981868288160776281),(1229,1035928531287408799),(1233,87421577461793),(1234,12215115830),(1238,129207314784410),(1240,292766414593589277),(1241,553978492321464352),(1242,1058466322915647686),(1244,6715263390866586460175),(1245,63173938059685388611739663),(1247,7600842271569211555862),(1249,15435948096),(1250,806210858115325990),(1251,100063746310208),(1255,963800558974787598),(1256,8634062633025789968498),(1259,1035941171509780551),(1260,481939042305957930),(1263,62266542407908912563437600),(1266,1040449725517127830),(1271,129207784661197),(1272,129207784562893),(1273,788217356233130129),(1274,932332544308986001),(1276,837769593967460406),(1277,10604478497),(1278,986375740105891982),(1281,4464503914743112024095),(1282,127008761372879),(1284,10469965857),(1287,4464404830053214715921),(1293,824246703410593945),(1294,9664659489),(1295,680106769611423799),(1296,837722862441324602),(1300,7600770169992560951310),(1301,4464621031976145264719),(1304,981886983012835361),(1307,10201276503),(1311,14362542169),(1312,4464643547774251884569),(1313,67078129041455),(1314,7600409874877156548640),(1315,102265050841121),(1316,4243161000257375363101),(1317,100616455323807),(1319,67078129066031),(1320,8043483031010917482528),(1321,119859250684024),(1322,711652308370792478),(1324,7932924208287813410846),(1329,247715023881977881),(1331,87971601817753),(1335,10671595673),(1336,7449870383),(1337,2474753587291223978450729214271520),(1338,64878904459323),(1341,819738700904136727),(1344,534855082600846817327569305679),(1345,7600878256385832640544),(1346,1062978719843836079),(1350,118208238706845),(1353,4243043903368260198426),(1357,128655343607866),(1358,436899197137412125),(1359,436884901942657053),(1363,698105774689484831),(1367,8670987648019868377263),(1369,7895751452434283102240),(1374,824258249557745814),(1378,127008761258150),(1380,120407194804366),(1381,8043618185727237677083),(1382,130305953980587),(1383,8560329705972183711912),(1384,113261912383542),(1385,968370137823649937),(1388,927828391167139870),(1398,14765744330),(1401,102816619479190),(1403,436896997979717657),(1409,932332544577454225),(1410,100615985512590),(1414,1044962121573064870),(1418,8080642292014457733263),(1419,752164363649351735),(1420,1062970472500002995),(1423,14564376781),(1425,1058448728716075162),(1429,436899197540114461),(1432,127008023109787),(1434,102816485294234),(1436,355810211233259542),(1437,15705161839),(1438,120409073991837),(1439,128655075172406),(1441,1058449279075868826),(1442,15705006203),(1443,1035927981598785678),(1449,1040428282691272873),(1452,517963990832963606),(1459,98967590600768),(1462,119859250684000),(1463,102815008759950),(1465,725166959234351120),(1467,101716571013289),(1468,1035947773546389627),(1471,55011733111627424404602905),(1473,981871590655082529),(1476,128655075237994),(1488,927841585306673206),(1489,7600878300365559554063),(1490,1058442131310518414),(1492,6309281904905026920462),(1494,508942495779250208),(1495,436899747497443360),(1496,508960090113040416),(1502,100616052662429),(1504,5571448188348534546502),(1505,515045623493308057539496787994),(1510,6862481561285260869664),(1511,4464621029224748613657),(1517,129205234262191),(1518,120410080764061),(1519,644071377401937999),(1522,15436537920),(1525,103366643867802),(1530,119859250683968),(1531,102816485359770),(1533,45943645766381285163786272),(1535,8486430115490425069607),(1537,128658296397871),(1539,508963937866752047),(1540,481917598943272974),(1541,4058499894839288782865),(1543,128655343706227),(1544,4390617853758443618327),(1545,15436046432),(1549,36574175471427284665638967),(1550,98967590600800),(1552,1035927977906790439),(1555,4464621008333423632416),(1557,355810761995763743),(1565,963853889651212320),(1568,824254950418817166),(1583,62266395036612806949855264),(1587,13825335343),(1591,8670956116771672571968),(1602,8043744286519219970071),(1603,436884901741330463),(1607,66498483964537087903039633),(1609,8117382631936224346265),(1610,69519949783159397037760543),(1612,113259361976353),(1619,927841584031473721),(1622,292766964349526048),(1623,126454441369630),(1629,927843786075037774),(1631,102262836715584),(1634,126456051982451),(1638,680079280008585230),(1641,1053944575439527979),(1642,119858982215770),(1643,128655343706232),(1644,1053944577990287390),(1645,128657491189880),(1646,1053944579600900150),(1651,981886983952359454),(1652,299617459219596615550576746528),(1653,102266796171322),(1656,83570400698401),(1661,981886983549706264),(1663,12214788208),(1665,981886985562972214),(1666,842260002139545633),(1671,927825092632322126),(1673,837753100084912186),(1675,1035894442332856384),(1676,837748703783444496),(1683,8670987648569691291822),(1684,128655343706224),(1686,1053968769125146726),(1690,126456320417850),(1694,7986897008),(1697,981897980947685454),(1698,968390482211307670),(1699,4169401060405050613791),(1707,549504033107746863),(1709,119857371365409),(1710,837753101829955608),(1713,981886983012835344),(1719,67078129041467),(1721,126457662529632),(1724,1035947773545898086),(1725,126456320352314),(1726,15435948128),(1730,14362214489),(1731,102262836756595),(1735,128655343706208),(1739,118210050850999),(1740,549504033309073455),(1741,15436021871),(1743,15436013632),(1744,113261912113209),(1747,4464621008332886638617),(1760,102815008759953),(1763,116010759012502),(1771,851247953900666912),(1772,529893348768790933456128565262),(1788,981886980864598043),(1790,549502383840256055),(1795,4464621025927757422624),(1799,8596727727235715833911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c021854d0bdd 0x130c576842f087a 0x1b2c0468d27066e 0x29d4002807308f2) (w 0x1b02046c0051006 0x14401808d14ea 0xeac10e82ea811b 0xbfc3c8800d15da)) (q (w 0x98c03c84d906da 0x15ac401804d07b6 0xcdc23c89ef1b36 0x1cc0468d7d0ed6) (w 0x21ec2b74073800a 0x14401807300f3 0x2366cd80b080e7 0x1cc0028cbf0a5d))) (q (q (w 0x57400289c282bb 0x14302407380e6 0x1cbc1b4872682bb 0x6de002815d01a2) (w 0x1924222857f0b5d 0x23320dec0c9018a 0x1ebc29183a90f46 0x5740de80b1018a)) (q (w 0x1cc00280ff036e 0x6a46a386ba836f 0x10542008760837b 0x323c2eb40eb81d6) (w 0x3e40b2800f00fa 0x358c0a480eb1926 0x158c001854d0c22 0x31403981bd0d3a)))) (q (q (q (w 0x19bc36180e70ad2 0x49c35f84111bf2 0x294c09881b714a6 0x1b040db86bf0822) (w 0x140268356801f 0x39c0598aca81cf 0x6dc007828114a6 0x1aec01c8000801f)) (q (w 0x11dc258848f0aa6 0x22431880c7004a 0x10241d484870f46 0x1b02000c66f018a) (w 0x6a435d86cb1c0e 0x3c3678001001a 0xe60028073036e 0x1b2c25385090d81))) (q (q (w 0x400680390d3a 0x1cc00286cf0d8e 0x304a000c1b7001e 0x31e0028039809a) (w 0x24bc4d940e7836e 0x2541ec870c81d7 0x335c35a833701f3 0x236a093c5690eaa)) (q (w 0xfc422041319742 0xcdc05986ae8293 0x1dcc35441498292 0xe5c00681270292) (w 0x11143d1842b0afe 0x32414080e701d6 0x6dc00780010a9e 0x1cc00280ff018a))))) (q (q (q (q (w 0x18440ed85e48003 0x1b2c01c869d106e 0x3e60986c70d9e 0x1b0c3088a630005) (w 0xb8a001c6cf0cde 0x10c41585a71146 0x358c0c188a50f0a 0xc2f2804383e6)) (q (w 0x3c360869d0d7e 0x34d401c85630d96 0x140ae80730002 0x3e40580b08007) (w 0x1cd201cc0050c12 0x140588523009a 0xe6002800f0072 0x902064c20d1579))) (q (q (w 0xa8415181f50316 0x15a405981d104fa 0x253c2a887230cee 0x4145298d430066) (w 0x145bc8d03131a 0xce00080030072 0x15a402189930a85 0x294c253898d0aa2)) (q (w 0x32145bc8d791826 0x2de4019894f0206 0x1400180390aa2 0xcd422540038002) (w 0x10e06380388067 0x110c1f4842f1221 0xcc17340c79762 0x1d7c063873c8067)))) (q (q (q (w 0x40c04488ba81cf 0x40a075c3590752 0x3ac006801b8036 0x10c000800506b2) (w 0x1792075c0730006 0x49e35a870d05c2 0x1f0c4c180330c2d 0xb8408180890116)) (q (w 0x6a019c3a9062a 0x3d4354401b80e6 0x6c08180950293 0x3ac0938033001a) (w 0x1cc00180430002 0x337401285e48037 0xe4021801b08ee 0x1cc00280010006))) (q (q (w 0xe17b82b68003 0x6e00080051af5 0x22c2019c04d1af9 0x159a021c7f709b2) (w 0x2d1c17b83f3082a 0x41404480270106 0xa7c02180210206 0x1ec43bf876b04aa)) (q (w 0xf6c13180d110f6 0x3417f82268107 0x15ac07f8d7d0106 0x141ed80731b36) (w 0x58400d80d10002 0x6e00280010066 0xb8400680f51af9 0x46cd876b10f6)))))) (q (q (q (q (q (w 0x6039801b000a 0x6e173897705c5 0x46cf8bf508c1 0x31c0064033800a) (w 0x1b4c371813711b6 0x1b6401986e700e6 0x17e42c040838002 0xdfc2e88337078e)) (q (w 0x169c1ca840481a3 0xdfc19b83a701a2 0x1400080730106 0x5ec09240338066) (w 0x140008d9f0066 0x1400885ae8003 0xce00080ff0c3e 0x40978c130071))) (q (q (w 0x140978d7d000a 0xf0c36f40738002 0x4041b340838da6 0x15f437181370106) (w 0x1b9c36c80050da6 0x4008800d00e6 0x3442d383a68107 0xe40dd81ab06fe)) (q (w 0x3fc40a80330106 0x270c0398001000a 0x742000c00500e6 0x288435d403383ea) (w 0xce12f80328073 0x1ce5d28c4102c9 0x10a2041c51d0019 0xe7417d40d192a6)))) (q (q (q (w 0x119a075c3e307ca 0x15b4080c10711e2 0x49607a82828207 0x49e37f84db0e71) (w 0x17f20aec2e701d5 0x1bc2894161963e 0x36145ac417b80e2 0x4b4035831e8307)) (q (w 0xc6c07e8967136a 0x4741f080db05f2 0x1c32035c4c7066e 0x1cda06dc75f09b6) (w 0x137409d40f381e6 0x90c10f835c8277 0x5c0b48037048a 0x62e1df83e4802f))) (q (q (w 0xbdc17385bb0035 0x27c4366801b85c6 0x6ee41c877e836f 0x55e099852b02ad) (w 0x110c17781b30b79 0x6ce1f783eb06fa 0x16c20dec2490c39 0xfd43c841e783fa)) (q (w 0x290436741f187d2 0x7c451f41f58c22 0x69e0d380ec83e3 0x11a025c1c50095) (w 0x7640764047838a 0x7760ee80ec83b3 0x3b20efc1df01d9 0x7143bf417782ee))))) (q (q (q (q (w 0xfe01f80ec840b 0x3b2022c04501d9 0x7ec076417382e6 0x8260e288d483f7) (w 0x2b3a106c95701d9 0x71448c421d838a 0x8865a980ec843f 0x3b2113cb7701d9)) (q (w 0x224c0764235955e 0x8fe0e289ba847b 0x3b2120c33d01d9 0x7144df424390e2) (w 0x97e0e2899a84a7 0x1fd2130c1c51a4d 0x7141904267838a 0x9d619c80ec84e3))) (q (q (w 0x3b213fcbdb01d9 0x2c8c07642819686 0xa8e4c580ec8543 0x3b2153ca8501d9) (w 0x235c07642a995a6 0xae64f980ec856f 0x24b20b7c16f01d9 0x1dc407642bb838a)) (q (w 0xb3e3d680ec858b 0x128a169c34701d9 0x7a407642d5838a 0x5f60be80ec83d3) (w 0x3b2095c12b01d9 0x9ac07642d98cda 0xb6e31f80ec84d7 0x3b2077c0ef01d9)))) (q (q (q (w 0x71416642dd8a1a 0x73e0e780ec859b 0x2da16fc8b901d9 0x70407640b7838a) (w 0x5e60bc80ec8383 0x3b20c2c1c50309 0x20e407642c98592 0x81e10380ec85cb)) (q (w 0xb1a03dc07b01d9 0x1cc07641c5838a 0x3a607480ec80e7 0x3b2163c53901d9) (w 0x4400640ed8516 0xba63bd82608517 0x452179c11d05c9 0x25e217bc0e11782))) (q (q (w 0x59c1db42f988ea 0x173c32842fb8112 0x1424006430789b2 0xa94222862a8613) (w 0xa2c32c80b31222 0x339c41383e907e2 0x118c3338307080e 0x198c335865d0ca2)) (q (w 0x8dc00085170ca6 0xcdc2ad84c2860f 0x270c2e7431188f2 0x4a218dc6b70dbe) (w 0x1364005412985e2 0xeca18fc4630162 0x8f40a180c50086 0x343c8809f106a))))))) (q (q (q (q (q (q (w 0xc7c3a882ff06da 0x2c41028d7d008a 0xbc418384630252 0xdac365404384c6) (w 0x6ec53a41298d8e 0xc6c021811d0252 0xc1c18882f108c6 0x4a60a182e48087)) (q (w 0xc4417880430119 0x29d435b404388c6 0x6ee3b58463011b 0x34640a380e104e9) (w 0x20dc5d681f31aba 0x101c1788023148e 0x118c36086c70d96 0x118c53a81bb04c6))) (q (q (w 0x544021876b060e 0x8e23180430ed6 0x7d2021c2e10335 0xc2436082a91a26) (w 0x1b0423181f30bde 0x129c11b85630d6e 0xbcc18386c70d9e 0x2eb435b4147860e)) (q (w 0xa2a0a8c2370ac6 0x129c0a381510a12 0x1b1c36586cf0d6e 0x10c5fa41478d82) (w 0xdfc2c041518162 0x440588bf5066e 0x1b9c36c89c302a2 0x320a8c02308c6)))) (q (q (q (w 0xdb417f83e90b2a 0x17e411e419b84c6 0x6ee25880a50042 0x3d46bc8c1b0e55) (w 0x2c42a881bb001a 0x5440a3802308c6 0x7d623185df060e 0x15ac6be819b0015)) (q (w 0x544011846303ea 0x2e18382f3060e 0x253a0cdc463097d 0x8c0cd8c270086) (w 0x5441a5800b02a2 0x20a432040438016 0x35e20cdc337110e 0x66e131819b1052))) (q (q (w 0x253c2328337110d 0x118c1f884bf0336 0xba45b6419b8516 0x1ce402e878f0162) (w 0x814021819b0e6a 0xc1c23182370016 0x6ec126400b82a2 0x118c058804514a6)) (q (w 0x2c6cd83070046 0x19241528cac8087 0x293c5298337110e 0x10820cdc75f03d6) (w 0x282409f8041019e 0x1cf4021819b143a 0x118c0a381510016 0xdfc564400b860e))))) (q (q (q (q (w 0x20dc058861317ea 0x118c36f86d90dc6 0x204418440438ed6 0x3841d784b2828f) (w 0x9c01f807b0f56 0x98c25381f3028e 0x8c063871680f7 0x1ec005870506fa)) (q (w 0x2c01180430ed6 0xae46b1407b860e 0x175467d81f3012e 0x118c058807b1af2) (w 0x2c02182630ed6 0x1c42021c3070046 0x10c2ef407b837a 0x334005876b08c6))) (q (q (w 0xbdc5fa4043860e 0x1b642be83f10162 0xa2c008811d0ed6 0x21d415c8a30828f) (w 0x4fc21085f3012e 0xae44d14151823a 0xbbc03d8097022a 0x51c0a887350dfe)) (q (w 0x10c08e80110516 0x10e183800b08c6 0x9c56480c71875 0xdf44b283af0966) (w 0x294c3af873d0e1a 0x2c3b580b10aa2 0x1b3c23183070046 0x6cc006407b8086)))) (q (q (q (w 0x27f45294147818e 0x4fc058803f0842 0x1cf403d8a1d1412 0xc1c23180430dce) (w 0x2aca021c00b0ed6 0x1b4c0588bf5018e 0x118c36c86e3026e 0x2eb4021407b8ed6)) (q (w 0x1ec1318307019a 0x107203dc00b0046 0x31e36f86e30afa 0x5463b584631485) (w 0x66e32081631af1 0x5440cd8c1b0199 0x4414580c7060e 0x8c005804300f6))) (q (q (w 0x1bfc3c78456818f 0xa2c06387350e72 0x1ee021800b00f6 0x294c2a881471761) (w 0x1dac25882370076 0x1d7c3aa870d0d9e 0x108401380ce818f 0x2874504813f08b6)) (q (w 0x1d541be80c70516 0x1b9c39e870d0ebe 0xc1c005804300f6 0x28c4058400b8046) (w 0x10e4b4801a8047 0x174203dc0c501d9 0x299c09a40c781c2 0x3b60d68644819f)))))) (q (q (q (q (q (w 0x253a014c57d0051 0x13643334147975a 0x34c0bc41518cc6 0x1adc52381410bde) (w 0x2a9c00641418d82 0x16ac062846c8337 0x11406382f0835b 0x2435b86510102)) (q (w 0x19741f8839e8103 0x11406341b38cd6 0x2bb41ee800d0366 0xe7c32e40c7866e) (w 0x6ec05282da8377 0x2bda0ddc3f507d2 0x4a43098a7b0272 0x1b5c1f88baf089a))) (q (q (w 0x11411b86e70db2 0x6f61c9872e8273 0x25cc0698a1f0479 0x1c820fac2370252) (w 0xbfc32441bd837a 0x6f41cc84d5153a 0x2a4a126c00d0a96 0x7d4126863d02a6)) (q (w 0x31c00681b30272 0x240fe80810a96 0x152c0dd82370016 0x240fe82370102) (w 0x73421440818016 0x8cc4298d5d001a 0x346401f80e1015e 0xcc417881d103ee)))) (q (q (q (w 0x1adc2b186cb0ca2 0x79a057c0090d82 0x31e2a5800b0012 0x1b8c36980a10dad) (w 0x4e60a18a8c8143 0x20411b8a75015d 0x50e005800903fa 0x49c68784db0f2d)) (q (w 0x743d5813908ce 0x29240b5401d824e 0x2840a182b5003a 0x20405780c70466) (w 0x8dc005800903fa 0x1b8c70386d2803b 0x36a050c6e70db2 0x1eac0a1812711b6))) (q (q (w 0x152c0d980d702f2 0x7f40408237015e 0x3b2063c00b0012 0x49c06d826305fe) (w 0x3405080c70286 0x20411b80af0a96 0x31e005800903fa 0x36c01f807b02f1)) (q (w 0x50c09380db048e 0x3405081b30406 0x7f404080af0a96 0x1ee11b800b0012) (w 0x49c06d82ff09a9 0x6f41cc807b0286 0x152c00680a1018e 0x240fe8081015e))))) (q (q (q (q (w 0x7600e82370016 0x77a035c06b0809 0x1ee1018b17050a 0x43402b85970175) (w 0x81a02bc07d1926 0x3145e18391082a 0xa2c08e81f900ae 0x77202bc07d0692)) (q (w 0x1ec14f8057162e 0xa2c1cc83490112 0x21b4035865b16b2 0x27ec32e83f10162) (w 0xa2c0fe88150fe6 0x8dc3358935003a 0x2c00488af0ca2 0x103c055812680af))) (q (q (w 0x47402b82e50282 0x22bc527401d803a 0x1b2a02bc1fd0cce 0x1ae36786b7184e) (w 0x176c371407b803a 0x2c004801d03fa 0x7246fe408180f6 0x74131854b03a2)) (q (w 0x7f4030808100f6 0x152c00e800b0012 0x1374127406180f6 0x240fe86cb148e) (w 0x1ee030801d0016 0x29d4040c0ab14e1 0x7402b81fd00f6 0x76030800b0012)))) (q (q (q (w 0x59402780770f41 0x11d415182d902e6 0x2c00482c10396 0x15e035804f803a) (w 0x28423a826100fd 0x13c0e5800d03fa 0x2c00e80090582 0xf5c176864c80c3)) (q (w 0x95203dc08900d7 0x59c058851904fa 0x544f782e3158a 0x74004847503fa) (w 0x18413180570016 0x15c0a380b080af 0x13c0fe806104c6 0xb0202bc00b0012))) (q (q (w 0x13a030c009015a 0x532055c6e7055e 0x2b140b3844f006a 0x544f78da105c6) (w 0x2ac0588a53038a 0x19f43a5875f03d6 0x7f402b86cf0dce 0x13c23a80610012)) (q (w 0x5611b800b003a 0x87c03884230225 0x4dc193847501a2 0x2416081c506fe) (w 0x74005804f023a 0x5414586d907e2 0x23bc0c4821c806b 0x1fa02bc475064a)))))))) (q (q (q (q (q (q (q (w 0x240fe86e7006a 0x74005804f00c2 0x1fe0c38164806b 0x2ae06080bb04e5) (w 0x23ba03dc23700f6 0xfc430d807b1c1e 0xa2c08e8475027e 0x2aa03dc23700ae)) (q (w 0x240fe81670b22 0x13c02b8015023a 0x2be11b800b003a 0x18e405dc0970181) (w 0x47400482c1015e 0x13c23a8057002a 0x2be11b800b003a 0x2564058816316d9))) (q (q (w 0x7f4131807b015e 0x58402780610012 0x7400580150022 0x96405d4061806a) (w 0x1cf409f861b015e 0xb040b0803500c2 0x54008811d0012 0x2c00e804f00ae)) (q (w 0x38411e4009846e 0x24607826c8017 0x303c2968286802b 0xac371401d8012) (w 0x24607852d0057 0x135c17f8736806b 0x78460780cd009f 0x281400680051152)))) (q (q (q (w 0x740048b3b08f6 0x1142002c015006a 0xfc00ec11d019e 0xfe00088a8806b) (w 0x11408c82fb0c29 0x2cec54d8203007e 0x1408e828b002a 0x135c37040058012)) (q (w 0x4a413c40158dc6 0x135c39c846519e2 0xfe00a8b3b01e6 0x186222807d01ed) (w 0x1403dc2090161 0x16004852d181e 0xc2203ec00907ed 0x34b423b84a7004a))) (q (q (w 0x335c36586b7000a 0x2be00486c90eee 0x53c002806f0825 0x1bc00540bb8012) (w 0x1af44ef80010ca2 0x53c3bb80af0176 0x2436486c100fa 0x1f611b8ceb0d96)) (q (w 0x1b2c03e81eb1799 0x58c186407d8d6e 0x1b0452380b10012 0x14cc0048a9b000a) (w 0x13fa03ec07d0516 0x2be004887b0002 0xa9425c80d702f1 0x2eb40f9860104aa))))) (q (q (q (q (w 0x229466c826301e6 0x6ac66b8d290a9e 0x403e8009015e 0x7f4004802a815f) (w 0x7bc39b40bb8002 0x2cec0f084d704c6 0x7f400480bb0162 0x1332057c0af0002)) (q (w 0x1512057c0af0002 0x2bc079800103fa 0x2be00084cd0012 0x1f42a7816303a9) (w 0x240d58263114a 0x335c2a780f3000a 0x1603e8009015e 0x173a004c45d0eb5))) (q (q (w 0x4331865102a2 0x6a4026834e80fb 0x200c002807d134a 0x2be401828680fb) (w 0x198c33581a906d1 0x4002864f062e 0x148c6b7407d80fa 0x1b0439a873d1afa)) (q (w 0x1f44d281a9009a 0xda439e407d800a 0x9641d840bb8e6a 0x22bc28280c183de) (w 0x199c33586530cba 0x1f400080050c9e 0x33e00289a4818f 0x11406780a30345)))) (q (q (q (w 0xa52063c07d018e 0x11ec02c80d1967e 0x1f400280c7181e 0x5644d282c0818f) (w 0x1e2c43480c081db 0x336433586530cba 0x31c076864f0cce 0x306002800100fa)) (q (w 0x304022802d019e 0x403e80c701da 0x28c005402d800a 0xd243f680728017) (w 0x15da060c8150fe6 0x47406080c7806a 0x306002802d0892 0x33e145852b005d))) (q (q (w 0x33c41f830306e9 0xbcc23b88150692 0x112400880c110f6 0xec2060c005005a) (w 0x1fcc1a4807304de 0x1ce08e80c7102a 0x112403982c71029 0xd430a40c7800a)) (q (w 0x3040bb8073018e 0xb6002802d0892 0x199a039cbfb0e71 0x193c0d485051b32) (w 0x19ac3298005005a 0xa3443440c18002 0x6a433580b10a42 0x30433284e30c9e)))))) (q (q (q (q (q (w 0x306002802d0002 0x1434f89131b31 0x31c0e281d6818f 0x31e01684dd000a) (w 0x31c0ab82cd1011 0x1f401680050d62 0xb405680b0818f 0x33e06381a90182)) (q (w 0x12c423a80210e91 0x181a076c07d0043 0xfd402083e90f7a 0x14842ec873d0512) (w 0x31c07680cf1a7a 0x302063c0c100fa 0x992067c005134a 0x24063802d0412))) (q (q (w 0x33c0d480c7005a 0x2450285d88013 0x2603e80c708f6 0x6a4063807b0059) (w 0x64c2fb40ed819e 0x3de42289f50e1e 0xebc4bd817503d9 0x28c07b82190e16)) (q (w 0x1b7207bc6e7051a 0x12341e681f10a6e 0x1d7c0f580f70df6 0x34292802d0dce) (w 0x2414680ed0b5a 0x1f406080c7019e 0x2c0c3de85f6821b 0x434595870f01a6)))) (q (q (q (w 0x1d7c0f580f70df6 0xb437385ad10ce 0x24146800d0a4a 0x3b403e80c1019e) (w 0x14dc5234009818e 0xb60028449068a 0x4d44ac809d0fc5 0x112408e8bbd023a)) (q (w 0x2600280c10012 0xbac41880fd008d 0x1b7a023c33715da 0x1414058407d8b9e) (w 0x4335886d115e 0xb0402640c18012 0x14000864f0cba 0x432740c18182))) (q (q (w 0x432940c7800a 0x3b633a866a819f 0x132029c05300f9 0x432e847b00b2) (w 0xdf407680c70182 0x432b86670cba 0x240608c0f019e 0x2c40e38cae80fb)) (q (w 0xdf433588db001a 0x2cec32b866719b2 0x1f4063865d0012 0x14a03ec0010182) (w 0x1adc371869f0462 0x2b444fc4053800a 0x3a2060c009000a 0x33417883e91762))))) (q (q (q (q (w 0x5dc6e3823307c6 0x31e004804d0152 0x1f402980c10916 0x33c2678352819f) (w 0x14c06080c70012 0x136c07440c780fa 0x24063856b0ed6 0x1f406680c100a6)) (q (w 0x144d2807c80a7 0x31e04e82b88183 0x14c093889b0595 0x319c04640538012) (w 0x14a046c00900a6 0x14ec3e340cf949e 0x32ec01c8bad1762 0x7ac0678d870a96))) (q (q (w 0xe60048053011a 0x2405b8a9f0c91 0x1f406080530d9e 0xe4290863303d6) (w 0x24182403980a6 0x2de1df8a80811b 0x1f2067c04d0181 0x18f201cc039019a)) (q (w 0x319c16540e99362 0x14c01c889b0012 0x3040e0807c8073 0x30601c80cf00a7) (w 0x1a7c5d883e90ea5 0x3b600480050da6 0xc5435a8d0314e5 0x2463380051742)))) (q (q (q (w 0x1eac400808c81ef 0x24633870d14e6 0x3dc054841303d6 0xe403e80c101da) (w 0x6045d6408d819e 0x14d466985a1000e 0x2341be856114e6 0x3dc0548413032a)) (q (w 0x1f400280ed03d6 0x240608c670072 0x1e1e580cf091a 0x23600481370122) (w 0x24635188611761 0x3b60038009000a 0x140207bc009033d 0x3dc042c009010a))) (q (q (w 0x2463380390bd2 0x3dc1be801e81ef 0x33c003808d01da 0x31418c401f8182) (w 0x9c08c811b16e6 0x334c3ad8c0910b6 0x3f61be81eb11b6 0xbe407e88db19ad)) (q (w 0x3401c800918ce 0x3b407b837d00fa 0x3040678007011a 0x229407e410d803e) (w 0xe400f810d010a 0x1f4006800918ce 0x1c04680ed01ee 0x2ec200fc0c1019e))))))) (q (q (q (q (q (q (w 0x3dc00f809d146e 0x34067807d01da 0x334060808d000e 0x20c39a400780fa) (w 0x1c00481271826 0x1c354807d027a 0x14a00fc039000a 0x3a2029c01f0072)) (q (w 0x1cdc0ce82d51002 0x1ce40f580a9032a 0x1c6c7807a8107 0x21436c407b80a6) (w 0x1ec00286a90e72 0x7c029808310ce 0x1435486c10db2 0x2403e8039000e))) (q (q (w 0x7e026865c800f 0x400380050892 0x21b453a82c08073 0x21a42bd80090ca2) (w 0x443680070022 0x2db201cc0390012 0x97c13a80bb01c2 0x112401c811d009a)) (q (w 0x243b58005000e 0x1eac5ef869480a7 0x2464c84510bfe 0x1c224828b023a) (w 0x14e01c8053000a 0x9d403dc0d312b1 0xb203ec11d018e 0x14ac0048c6714ea)))) (q (q (q (w 0x3ca041c0070516 0x59c04189530976 0x286c34a80271496 0xb403e8c6712b2) (w 0x14c08e88010012 0x1400384490072 0x14e0ba8164805b 0x2d429280d70045)) (q (w 0x4d42288a1d09b6 0x112414580091932 0xb401c8005000e 0x9ec000c001099a) (w 0x345c48d86d2800b 0xcdc37186e70db2 0x11e415384c90996 0x1efa003c001034e))) (q (q (w 0x16cc25381df02aa 0x1b8c37386df06fe 0x69c25884090aa6 0x3c00280011016) (w 0xc02003cbe5000e 0x8e0008009994e 0xc02016c2770209 0x44fd8a2b10ca)) (q (w 0xe4072817c8073 0x132419b81230046 0x2cf44fd82a70996 0x400381a708f2) (w 0xe613183008047 0x27ec01186ad0eaa 0x400381a7167a 0x419b87588047))))) (q (q (q (q (w 0x26000800900fb 0x44433381a10e35 0xc52041c0010d62 0x3201cc0010072) (w 0xe61be80391082 0x19ac07381a10019 0x404180390d6a 0x2cf44fd80091826)) (q (w 0x3c0118007034e 0x1e00081cf0002 0xcdc1a8847900f9 0x1dac00340098002) (w 0xb3c00040078012 0x8e66280788013 0x11143d18acd1631 0x3741598bdd0b3a))) (q (q (w 0x83c00040398002 0x21615680008107 0x2046c1a50001 0x86c00040b5834e) (w 0x30607280008177 0x2063c0dd0001 0xa4c00040cf81c6 0x35e147800081a7)) (q (w 0x206ac0d50001 0x36400040dd81be 0x37e14b800081b3 0x2070c29b0001) (w 0xacc00040e38532 0x39e14e800081cb 0x2074c18d0001 0xac400040ed842a)))) (q (q (q (w 0x3de148800081e7 0x207ec8770001 0x1a64000410d91a2 0x4664a680008227) (w 0x1ffa091c1bf0001 0x166c0004127800a 0x4d65b780008253 0x209cc2350001)) (q (w 0x2bcc000413d967a 0x50e47980008283 0x620a3c7750001 0x2fdc0004019800a) (w 0x5461218000829b 0x20a9c2110001 0x13cc000415586f2 0x5666cb800082af))) (q (q (w 0x20b3cdc10001 0x2fac00041799a0a 0x606460800082fb 0x20c6c2670001) (w 0x9fc000419384e2 0x6761408000832b 0x22420cfc2a10001 0xa9c00041a1800a)) (q (w 0x69647c80008347 0x20d3c3010001 0x1674000405f80be 0x6ee2a380008357) (w 0x20dec4250001 0x210c00041bf845a 0x71e4ad8000838b 0x20e4c9850001)))))) (q (q (q (q (q (w 0x120c000416f82de 0x73615d80008397 0x20e7c2c50001 0x2d1400041d192ea) (w 0x74e0e9800083ab 0x20ebc30f0001 0x2cd400041dd83d2 0x4ae095800083bf)) (q (w 0x20f3c9870001 0x209400041e9845e 0x7be17a800083db 0x2043c0870001) (w 0xb7400040ef81de 0x2fe05f800083e3 0x20f9c5550001 0xb0c00041f585be))) (q (q (w 0x446088800083ef 0x20fcc2c90001 0x1400b40019066 0x5e1068164800b) (w 0xa1a011c0070045 0x2ec0a742039016 0x1a94106c0b1040f 0x1c23b887b004a)) (q (w 0x78c05740238046 0x86424f85ae815f 0x78c23b887b015e 0x1d52003c0070046) (w 0x21841f8866b01f2 0x8e405800d0882 0x2be0ce855d0345 0x202c23940f988f2)))) (q (q (q (w 0x3e600380f910f6 0x68e05a88e90405 0x68a0f6c1ed13f5 0x3e409181a3800e) (w 0x80e13181a681f3 0x4ac00783db1386 0x83e40581a3050e 0x7d206fc0bb01bd)) (q (w 0x8460628105004e 0x84428b81a70ca5 0x35c0a741a781f2 0x83c17881a701be) (w 0x5e40d180f9000e 0x69c2c740d781f2 0x35c3b5880b000e 0xbbc2e9816e81f3))) (q (q (w 0x1864278881507e2 0x3e4224828b077a 0x304c00740d781ae 0x196a007c0d71afa) (w 0x11e409c40d78712 0x1c846be83a481f3 0x3c401804d000e 0xd640dd813882df)) (q (w 0x5bc02f81cf028e 0x1e0078007016a 0x74209cc15f0161 0x3c003847702de) (w 0x5940798150800f 0x2be06780ae801f 0x2bc14187e7050d 0x2be003847901de))))) (q (q (q (q (w 0x11607c804503e9 0x1c07780af0482 0x11417887e702e2 0x11600380ef015e) (w 0x8f2057c0ef0481 0x33c004847702f6 0x16ba07cc007008a 0x2407780f90c42)) (q (w 0x81c0228007019e 0x1c02280cf0012 0x51e07785ae81f3 0x11400380dd0011) (w 0x1c07c80af0013 0x2bc3108146815f 0x7ba057c0070012 0x336c13180dd1bae))) (q (q (w 0x114057881911be 0x26003800901f2 0xd408b81e9024d 0x260038009023a) (w 0x2c026876b0bbd 0x2400380ef0fce 0x22404e83428017 0x1c843888127047a)) (q (w 0x3bc1ac805f009a 0x49c076819e806b 0xd40268d730272 0x1c07787e70016) (w 0x6240ec40078012 0xa43734009831e 0xa645985488017 0x13c00a4035833e)))) (q (q (q (w 0x53c01a8b3f03c2 0x11ec0038a05001a 0x6ac4fd4045833e 0x60a022c1b9008a) (w 0x155c3948015009e 0x53c01a8b3f03c2 0x67c23d8a05001a 0xd401f8294806b)) (q (w 0x67c003814f008a 0x42c38426806b 0x6cc05885570e52 0x55c1d6800d1012) (w 0x53c2ac855f0a22 0x60f680e3033e 0x201fc0b30029 0x2cec0144001806a))) (q (q (w 0x1522014c19f0002 0xd6000819f1676 0x21544e889d919a9 0x11ac01a88091712) (w 0x38c0cf85590a1e 0x39c0cc80010052 0xa5422c8b3e8003 0x22cc13581b3004e)) (q (w 0x11ec502800d0506 0x20c0b28173016a 0x65c00380e90002 0xa605a82831166) (w 0xd2401ac0b90259 0xadc1358639064a 0x20c037816502e6 0x11ec074800700d2))))))))) (q (q (q (q (q (q (q (q (w 0xa40cb811d016a 0x405a88b30506 0x92a014c0010176 0x6cc0a580b91bb2) (w 0x2794022c00d1166 0x240fd804907f2 0x3940078221044e 0x6740fb8027000e)) (q (w 0x1bc03481df00ee 0x2cfa007c0010052 0xa7c01fc0b1007e 0x22cc014812b01c2) (w 0x592024c00f0506 0x65a027c1c903be 0x22cc00782830092 0x126014804e801f))) (q (q (w 0x7ec034806f0069 0x12411082270012 0x4003800f023a 0x601481230052) (w 0x14f2007c08911cd 0x11ec502800d1166 0x34c0a780c50a2a 0xa60038001016a)) (q (w 0x65a01ac8a901ad 0x4069814f0052 0xe22014c8b3016a 0xd40908b83002a) (w 0x2d406080d902d6 0x5600080290516 0x16c40485450d65 0x53c0628b3100ea)))) (q (q (q (w 0x5405a800101a6 0x16d444c4029800e 0x1d41f183e9032e 0x34c0a7811100da) (w 0x5401480b50002 0x4069814f096a 0x5401481f9016a 0xd60fc80b08053)) (q (w 0x54014818113f5 0x11200ac00101ee 0xd24113800900ce 0x21400b8165004e) (w 0x72406c80c105e2 0x2c3400a800100da 0x5940b982210322 0x1c0ca81c9010a))) (q (q (w 0x3040004009802a 0x36c101886e802f 0xbc445980b115a2 0xfa004c009002e) (w 0xa7c09582831166 0x65c00a80090252 0x2645980090506 0x2400080d913f5)) (q (w 0x1d42ac85108013 0x2400a80bb01be 0x3b40ee40018002 0x2602c847b016a) (w 0x42a00ac0070002 0x5dc08981a50ab2 0x1c000801505a6 0x42c11e80348003))))) (q (q (q (q (w 0x7c40f781d50ab2 0x202400380b501d2 0x2fa00ac00101de 0x1c00a80ef0392) (w 0x37400a81230002 0x1c00480158002 0x1c00080150382 0x8a003c4bf0003)) (q (w 0x10a419b83970756 0x15742af8c130986 0x26662800708f2 0x304a00ac03b0001) (w 0x22ec006801500aa 0x188c4b38119085e 0x24071807700de 0x5662f800c8013))) (q (q (w 0x4102800908e5 0x33140034009998a 0x33140048078800f 0x5e61380008013) (w 0x5c6108c2b0e19 0x6bc2d18018802f 0x8e07280608033 0x199c014c76f0ca5)) (q (w 0xb40cd8008806b 0xb60048007018a 0xcc15e8019023d 0x199c5d6825b03d6) (w 0x198c27381690ca6 0x4016864b0cbe 0x3d435a40198962 0x9dc5d1800d0d52)))) (q (q (q (w 0x193c00382f1020a 0x2406280010032 0x1e0008cc50ae6 0x26000820902d9) (w 0x26004828301a1 0x200cc4dd04d9 0x26b40ae402d806a 0xee2b080008067)) (q (w 0xfe0ae85851359 0x22c5d682f10c4a 0x11608380010112 0x26b413480d3038d) (w 0x70c0ae404985e2 0x1142c989090092 0x14b401d82f10002 0x3140448032808b))) (q (q (w 0x21f40828a290c2e 0xb401d82f1008a 0x273c00380090a5a 0xfc3094033805a) (w 0xbc408380890116 0x4633802d04da 0x273c00380090066 0x2a0c4a14033805a)) (q (w 0x40168033007a 0x1374023881c8067 0x2437380010dc6 0x4a01dc033000e) (w 0x402382f10032 0xb429680070012 0x3aa009c03b0066 0x2ce40004019999a)))))) (q (q (q (q (q (w 0xbc402480188067 0x664598001149e 0x6400681310d51 0x1ad434f81330d62) (w 0x193c0008ba30d46 0x6600980070012 0x4527814905e1 0x3435a88b30012)) (q (w 0x4cc003801907ea 0x1e00986b10026 0x2600683ab0425 0x3b40e286d30db2) (w 0x319c006821704ee 0x3b40e340138002 0x45d883f10dce 0xee07681c48033))) (q (q (w 0x4f201fc0010da6 0xb4416b40398072 0x236c21c8437070e 0xfc018803700aa) (w 0x6438086730e1a 0x6601c816b0002 0x643db803b0db1 0x6600380130002)) (q (w 0x1543fc80930681 0x1d7c38486790e86 0x4c00c88890e72 0x1c01c816b0002) (w 0x401e80088027 0x319c00980b08013 0x2439e40138002 0x14842958d3d112a)))) (q (q (q (w 0x260008c670026 0x18cc5d6825902b1 0x417885610027 0x2c200cc009000e) (w 0x319c00c80319a7a 0x122c00482f10002 0x4633800905e2 0x5d404681648013)) (q (w 0x94412b80e70286 0x9640868a548033 0x243298667175a 0x1cf2004c001000e) (w 0xbc004403780e6 0x4c2ec402f800e 0x1c000802f1a7a 0x3b459880188027))) (q (q (w 0x1c1048009014e 0x260098001040a 0x1fac06c80e502f9 0x1cac39c8d85175e) (w 0x1374003800901e2 0x8a003c0010026 0x4744fd87f3018e 0x56c1454009800e)) (q (w 0x4527823a8027 0xbc4003828b0a56 0x12c08b40078012 0x8e5d481e68013) (w 0xbe29580cf08e5 0xe603b80270045 0xca40d085c711c9 0x3340b38071127e))))) (q (q (q (q (w 0xa2c29580010012 0x47408a8117004e 0x1142004c013000e 0xa2a009c041012e) (w 0x29420d402f805e 0x7ac1c0403b800e 0x59c0258134807f 0x33401f80a0808b)) (q (w 0x11e0008007008a 0x11c006803b08e5 0x2c54408403b9166 0x22cc2398007014a) (w 0x49405840478076 0x11c006803b1166 0x22cc23986d90dce 0x1265278184808f))) (q (q (w 0xa0c31d80390ba1 0x7ac52180070002 0x22cc0038001019a 0xec459804708e6) (w 0xe406784bc8073 0x3cc0294039800e 0x5f40518141029a 0xe45f2800701da)) (q (w 0x8c0138b048077 0x8e003800101da 0x401181eb0199 0xdf405b4023800e) (w 0x2c429088950e7a 0x11e003848b0152 0x8e01c80230075 0x8c17880470071)))) (q (q (q (w 0x8e01182f10062 0x2a423d80ed0031 0x2c440185d9140a 0xe400380230352) (w 0x4056800701ba 0xbc0044019800e 0x1712004c0070032 0x4c0044023823a)) (q (w 0xbc08a81170046 0x20400c811d000e 0x1e00380010032 0x265ff80630c2d) (w 0x47408b80410039 0x6623a81ca8027 0x6400ecbad082d 0x1fcc4b980070222))) (q (q (w 0x11d4035402f8002 0x202400680070002 0x105c5d6820a8063 0x28fc01887f312e6) (w 0x4017800d08de 0x1a7c27d86d2805f 0x75a018c6130ca6 0x201cc00708ea)) (q (w 0x13140e6403b975a 0x17c000803b14aa 0xcbc38d403b800e 0x44433388890c4a) (w 0x43f98be50076 0x3140df403b800e 0x459c81050112 0xea020c00700be))))))) (q (q (q (q (q (q (w 0x102017c02f0072 0x1c02f8001007a 0xf612980008077 0x401e80331489) (w 0x201ec0070582 0x2eb408840318062 0xc63f980308083 0x104c100800f0629)) (q (w 0x25cc058814f11d2 0x3e003800112de 0x185c35189610e11 0xbc007846f0066) (w 0x3e01887f30002 0x226435a8ba119d1 0x1c08880010472 0x1c00081110fae))) (q (q (w 0x14cc5d18106808f 0x3c023800d08de 0x3e01887f30002 0x2246a283a90b1d) (w 0x11dc366896f0066 0x4003802f001e 0x274447440478fe6 0x22c49080c50162)) (q (w 0x1c02386170d46 0x1fcc000802f12de 0xca023c00f1016 0x24351403388de) (w 0x11c23786a50066 0xc43f98001001e 0x193c4b086668013 0x1fcc01880090c16)))) (q (q (q (w 0x78c0cb40098002 0x22007c02f0012 0x199a017c7f30076 0x8640008a59175a) (w 0x194c3f980070012 0x3c0178869005e 0x1b4c5d881108013 0x1b6437383fd0022)) (q (w 0x64a007c0070c26 0x1c000895901aa 0x2c15580a1005f 0x3c0068a7b0dce) (w 0x184c00480070db2 0x96420b400b8d3e 0x74423a80a304a2 0x1c00582190012))) (q (q (w 0x74c1d086d4801f 0x24373800f03c6 0x2e0058001116a 0x2ea2007c0cf010d) (w 0x408d80e7004e 0xce09f861a8063 0x2c00380110081 0x1d7a020c9730002)) (q (w 0x1ac431289d70492 0xed40198001175a 0x25cc00580010072 0x1d7a019c041001a) (w 0x1ac4312808f028a 0x34404802f175a 0x319c01989730082 0xbe00580090002))))) (q (q (q (q (w 0xda019cbad0c49 0x2c0008039009a 0x3740c6400b805e 0xbc10c80090002) (w 0x8a005c00b000e 0x24005895901aa 0x2dfc36c4009805e 0x17c16686130dbe)) (q (w 0x24000800706b2 0x17c0008111007e 0x2e003800906b2 0xe1b8800306e5) (w 0x216422f81ad0dad 0x184c34f86e30db2 0x17c00680010ca6 0x8e003800906b2))) (q (q (w 0x18943af83c10639 0x345d6802f8d62 0x860038020806f 0x40118973006d) (w 0x84003835900be 0x1b9a005c00b0012 0x184c34f86df021e 0x8e0068973175a)) (q (w 0x1a7c36c808b0201 0xd6402f86530c26 0x2eb41fa83e905fa 0x17c4b980010222) (w 0xde003800906b2 0x17c4b9801d0001 0xdc003800906b2 0x83200ec0070222)))) (q (q (q (w 0x40c36c4037800e 0xd6402f86530d3e 0x355c277817e807f 0x1ad2020c0010412) (w 0x430786b11b4e 0x3451f803f0082 0x20244b9800b08de 0x241ac805f003a)) (q (w 0x8c017400b800e 0x7400680010016 0x1c004835900be 0x1c012400b8fe6) (w 0x7fc0da873c803b 0x1c1ac805f1012 0x2401081d48047 0x269407f81fd0162))) (q (q (w 0x2c003835900be 0x401082090012 0x33c63740258012 0x33c0c9402f800e) (w 0x1b8a01fc0070002 0xd6402f8973179e 0x1b7c3738613000e 0x3ea020c009004a)) (q (w 0x2c000800f175a 0x1c1ac805f12e6 0x1d7a007c0090082 0x25cc5d68751021e) (w 0x3400080250082 0x241ac805f001e 0x25cc0008033000e 0x1c004835900be)))))) (q (q (q (q (q (w 0x202c00080490082 0x241ac805f004a 0x17c00589a5000e 0x3e003800906b2) (w 0x4a012c00700f9 0x24005800f00f6 0x461082448013 0x804122400b9016)) (q (w 0xf459c8da0801f 0x220c39c40138002 0x197436c805d0f6e 0x540004033840a) (w 0x1061148000802b 0x321c6d082631929 0x4019801503d6 0x400285aa802b))) (q (q (w 0x2314002c095000e 0x11e00382f88067 0x126004800703b5 0x5600680150081) (w 0x1ab45d18ba108b5 0xd2020c6a90d46 0x1240068041002a 0x1c03e8001008e)) (q (w 0x6200ac00702aa 0x2540094019800e 0x3401080070582 0x24435440138032) (w 0x4e00c80210026 0x1ac42c980950079 0x8400c800d0026 0x62a009c0070582)))) (q (q (q (w 0xd9c17681070112 0x664a186d3026e 0x2400c877b036d 0x1c36f8169094e) (w 0xc2a00cc001040a 0x341f8888b0816 0x1b9c36b80b10032 0x81400a869f0db2)) (q (w 0x66009880b0002 0x6a00bc1eb002d 0x1df417682e70626 0x23143038027092e) (w 0x43aa8c211816 0x309c003880b0012 0x2400b81b708d6 0x814003800103d6))) (q (q (w 0x5e00080190026 0x202c3aa8c210065 0x34613800103d6 0x640098205002e) (w 0x2e8427b40178002 0x32c15f403383d6 0x1c00d86f70c5e 0x2184028401b8012)) (q (w 0x9c4dc877d0036 0x6e354800108d2 0xa01ac8230001 0x66401a8027047e) (w 0x44b48043044a 0xe0448009000e 0xe0c18584310445 0x344308c07070e))))) (q (q (q (q (w 0x129c019801b0006 0x1a9c35686b51486 0x640f580170d52 0x41028015000e) (w 0x401480131016 0x3400284588007 0x199c08886b10ea2 0x4c001880b000e)) (q (w 0xe401d801e8007 0x58c4fd40038006 0x1b92002c0070006 0x42417685e7095a) (w 0x2d9c0028d5b0276 0x6f40a984f10476 0x4400084750042 0xc1458095000e))) (q (q (w 0x139c003825c800b 0x14cc00081690a86 0x26440d887de8027 0xfc4253801303ca) (w 0x1b6400286190002 0xa2c25886710db6 0x16001823b077a 0x30a009c0070a01)) (q (w 0x4c0c380ab00ca 0x15c0de8153183a 0x423a802102c2 0xc008811d0012) (w 0x4bc131858d000e 0x11242998095000a 0x400183bd0516 0x197460d8662800b)))) (q (q (q (w 0x8ec00286530582 0xa2c2248007077a 0x26400440058006 0x944064807e8023) (w 0x7cc04680110226 0x1400480070432 0x2001c00313f6 0x304423440059aae)) (q (w 0x82444b80368023 0x8e442a40138002 0x7540028cff0046 0x4e00082090026) (w 0x82444b88190161 0x4200ac0030002 0x8e40f58855017a 0x249c002880919fe))) (q (q (w 0x8240048013002a 0xda002c0030002 0x4104800703fe 0x4600286b50006) (w 0x24003809b0a0d 0x237c5398ba1096a 0x1aa435a86b10022 0x410480050d3e)) (q (w 0x11dc00e40058006 0x53a008c003000a 0x1b7c0158169001e 0x2a007c0950002) (w 0x280c0a78201012a 0x300c058814f0402 0x34007880b0002 0x1440580030022)))))))) (q (q (q (q (w 0xda400181d48017 0x300c00586b50d5a 0x2e00280030002 0xc0008c030b1d) (w 0xb400580051016 0x29ca005c03b000b 0x13a4335866715b2 0x4003805f06b2)) (q (w 0x78c00586530cba 0x1c0f68003000a 0x1601c81d48007 0x401c8209138e) (w 0x1ad45d086748017 0x8ac52781fd1132 0x3fc00380010222 0x2c25a80050006))) (q (q (w 0x401c8209000a 0x2e08e80fc800b 0x160018009000a 0x3e00181670011) (w 0x192439788fb0c0d 0x402280088023 0x29bc00440138006 0xbc1c58a50802b)) (q (w 0xc36c86e30be2 0x2ec06e8030802f 0x660048007013e 0x2eb2008c8db0021) (w 0x46008838b09f2 0x3400883550d51 0x5400b8019004a 0x4102800f0ece)))) (q (q (w 0x360018013000a 0x1ac43018a0f0ebd 0x4c0078017001a 0x3600180150002) (w 0x1b8c2f8838b0f49 0x1d9c36c86df0dce 0x1d3c4e288de8023 0x4425f814f19b6)) (q (w 0x202c006800f007e 0x2c00280010006 0x6fa000c0030012 0xc000809d01ba) (w 0x9000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h67 h69 h73 h95 h126 h128 h136
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1235,Z2258,Z3913⟩,⟨(R u73 Z491 73),Z1457,(R u34 (R u18 Z2560 18) 34),Z4018⟩,⟨Z729,(R (R Z1795 u67 67) u97 97),(R Z2934 u185 185),Z4106⟩,⟨(R u18 Z972 18),Z2021,Z3318,(R u18 Z972 18)⟩⟩,⟨⟨Z289,(R u18 Z1297 18),Z2311,Z3934⟩,⟨Z548,Z1501,(R (R Z2645 u119 119) u123 123),Z4036⟩,⟨Z780,(R u98 Z1839 98),(R u63 Z3019 63),(R Z4124 u112 112)⟩,⟨Z1051,(R u73 Z2094 73),Z3506,Z1051⟩⟩,⟨⟨Z335,(R Z1364 u155 155),(R u126 Z2363 126),Z3955⟩,⟨Z616,(R u63 Z1566 63),Z2745,(R Z4056 u112 112)⟩,⟨Z797,Z1905,(R (R Z3094 u64 64) u188 188),Z4144⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),Z3691,(R u82 Z1115 82)⟩⟩,⟨⟨Z404,Z1400,Z2446,Z3974⟩,⟨(R u73 Z657 73),(R u98 Z1736 98),(R u63 Z2820 63),(R Z4074 u96 96)⟩,⟨(R u82 Z912 82),Z1977,(R u126 Z3220 126),(R Z4165 u124 124)⟩,⟨Z1182,(R Z2218 u111 111),Z3868,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1262,Z2276,Z3918⟩,⟨Z512,(R Z1471 u157 157),(R u98 (R u82 Z2586 82) 98),Z4023⟩,⟨(R Z750 u143 143),(R u34 Z1801 34),Z2948,(R Z4110 u120 120)⟩,⟨(R u82 Z999 82),Z2029,Z3327,(R u82 Z999 82)⟩⟩,⟨⟨Z302,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),(R Z3938 u124 124)⟩,⟨Z557,Z1514,Z2655,(R Z4041 u112 112)⟩,⟨Z784,Z1852,(R u63 Z3029 63),Z4128⟩,⟨(R (R Z1070 u69 69) u81 81),Z2102,Z3560,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1370,(R u126 Z2375 126),(R Z3959 u124 124)⟩,⟨Z621,(R u63 Z1572 63),(R (R Z2752 u119 119) u125 125),Z4060⟩,⟨Z814,(R u98 Z1932 98),(R u63 Z3136 63),Z4148⟩,⟨Z1136,Z2166,Z3765,Z1136⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1407,(R (R Z2460 u64 64) u176 176),Z3978⟩,⟨Z681,(R u98 Z1742 98),(R u63 Z2826 63),Z4079⟩,⟨Z935,(R Z1984 u167 167),(R u63 Z3237 63),Z935⟩,⟨Z1190,Z2223,Z3897,Z1190⟩⟩⟩,⟨⟨⟨Z185,Z1268,Z2286,Z3924⟩,⟨Z529,Z1481,(R Z2615 u179 179),Z4027⟩,⟨Z761,(R u34 Z1815 34),(R (R Z2961 u123 123) u125 125),(R Z4115 u112 112)⟩,⟨(R u82 Z1009 82),Z2044,Z3418,(R u82 Z1009 82)⟩⟩,⟨⟨Z314,(R u82 Z1329 82),Z2330,Z3945⟩,⟨Z603,(R u126 Z1535 126),Z2700,(R Z4046 u120 120)⟩,⟨Z789,Z1880,(R u63 Z3036 63),(R Z4133 u112 112)⟩,⟨(R u18 Z1083 18),Z2117,Z3635,(R u18 Z1083 18)⟩⟩,⟨⟨Z362,(R (R Z1390 u95 95) u123 123),(R u63 Z2390 63),Z3965⟩,⟨Z634,(R (R Z1630 u64 64) u160 160),(R u126 Z2787 126),(R Z4065 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R u63 Z3140 63),(R Z4154 u120 120)⟩,⟨(R Z1154 u151 151),Z2180,Z3813,(R Z1154 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1428,Z2512,(R Z3987 u96 96)⟩,⟨Z715,Z1768,(R (R Z2880 u64 64) u184 184),Z4091⟩,⟨Z948,(R (R Z2008 u111 111) u119 119),(R u63 Z3241 63),Z948⟩,⟨Z1197,Z2229,(R Z3903 u96 96),Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u73 Z1277 73),(R Z2300 u173 173),Z3929⟩,⟨(R u73 Z541 73),(R (R Z1496 u95 95) u125 125),Z2636,Z4031⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1829 98),(R Z2991 u62 62),Z4119⟩,⟨Z1023,Z2076,Z3493,Z1023⟩⟩,⟨⟨Z318,Z1350,Z2344,Z3950⟩,⟨Z612,(R u63 Z1557 63),(R Z2726 u181 181),Z4051⟩,⟨Z793,(R (R Z1900 u69 69) u97 97),Z3081,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u82 Z1107 82),(R u34 Z2137 34),Z3642,(R u82 Z1107 82)⟩⟩,⟨⟨Z399,Z1394,(R u63 Z2398 63),Z3970⟩,⟨(R u73 Z650 73),(R u34 (R u1 Z1668 1) 34),(R u63 Z2811 63),(R (R Z4070 u96 96) u112 112)⟩,⟨(R u82 Z906 82),Z1958,(R u128 (R u126 Z3216 126) 128),Z4159⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2196 u171 171),Z3849,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1446 u96 96) u124 124),(R (R Z2538 u81 81) u97 97),(R Z4009 u120 120)⟩,⟨Z721,Z1778,Z2912,(R Z4099 u124 124)⟩,⟨(R (R Z964 u67 67) u81 81),Z2014,(R u63 Z3245 63),(R (R Z964 u67 67) u81 81)⟩,⟨Z1211,Z2235,Z3908,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1248,(R (R Z2270 u112 112) u124 124),(R Z3914 u120 120)⟩,⟨Z497,(R Z1468 u157 157),(R u34 (R u18 Z2561 18) 34),(R Z4019 u96 96)⟩,⟨(R Z747 u143 143),(R (R Z1796 u67 67) u97 97),(R Z2938 u185 185),Z4107⟩,⟨(R u18 Z981 18),Z2025,Z3321,(R u18 Z981 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1303 18),Z2320,Z3935⟩,⟨(R u73 Z550 73),Z1502,(R (R Z2646 u119 119) u123 123),Z4038⟩,⟨Z781,(R u98 Z1840 98),(R u63 Z3023 63),Z4125⟩,⟨Z1053,Z2096,Z3517,Z1053⟩⟩,⟨⟨Z336,(R Z1366 u155 155),Z2364,Z3956⟩,⟨Z617,(R u63 Z1568 63),(R (R Z2747 u119 119) u125 125),Z4057⟩,⟨Z804,(R u34 Z1910 34),(R (R Z3096 u64 64) u188 188),(R Z4145 u120 120)⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3706,(R u82 Z1120 82)⟩⟩,⟨⟨Z405,Z1401,(R (R Z2456 u64 64) u176 176),Z3975⟩,⟨Z660,(R u98 Z1737 98),(R u63 Z2821 63),(R (R Z4075 u96 96) u120 120)⟩,⟨(R u82 Z914 82),(R Z1979 u167 167),(R u126 Z3222 126),(R u82 Z914 82)⟩,⟨Z1184,(R (R Z2219 u111 111) u123 123),Z3869,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u73 Z1264 73),Z2282,Z3919⟩,⟨Z518,(R Z1473 u157 157),(R u98 (R u82 Z2587 82) 98),Z4024⟩,⟨Z751,(R u34 Z1810 34),Z2958,Z4111⟩,⟨(R u82 Z1000 82),Z2031,Z3328,(R u82 Z1000 82)⟩⟩,⟨⟨Z308,(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3940⟩,⟨Z565,Z1532,Z2666,Z4043⟩,⟨Z785,Z1866,(R u63 Z3030 63),(R Z4129 u120 120)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u73 Z2103 73),Z3613,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1375,(R Z2377 u112 112),Z3961⟩,⟨Z622,(R u63 Z1573 63),Z2753,(R Z4061 u120 120)⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1936 98),(R u63 Z3137 63),(R Z4149 u124 124)⟩,⟨Z1139,Z2170,Z3769,Z1139⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1412,Z2488,(R Z3979 u124 124)⟩,⟨Z701,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2829,Z4081⟩,⟨Z938,Z1985,(R u63 Z3238 63),Z938⟩,⟨Z1191,Z2224,Z3900,Z1191⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u73 Z1271 73),Z2296,(R Z3925 u96 96)⟩,⟨Z530,Z1490,(R Z2616 u179 179),Z4028⟩,⟨(R Z772 u111 111),(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z4116⟩,⟨(R u82 Z1010 82),(R (R Z2058 u112 112) u120 120),Z3488,(R u82 Z1010 82)⟩⟩,⟨⟨Z315,(R u82 Z1331 82),Z2331,(R Z3946 u96 96)⟩,⟨Z604,(R u126 Z1536 126),Z2708,Z4047⟩,⟨Z790,Z1881,(R u63 Z3037 63),(R Z4134 u112 112)⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3637,(R u18 Z1089 18)⟩⟩,⟨⟨Z382,(R Z1391 u123 123),(R u63 Z2392 63),(R Z3966 u96 96)⟩,⟨(R u73 Z645 73),(R (R Z1631 u64 64) u160 160),(R u126 Z2788 126),(R Z4067 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1944 98),(R Z3149 u62 62),Z4155⟩,⟨(R Z1155 u151 151),(R Z2191 u171 171),Z3821,(R Z1155 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1442 u96 96) u124 124),Z2513,Z3993⟩,⟨Z718,Z1769,(R (R Z2881 u64 64) u184 184),Z4093⟩,⟨Z950,(R (R Z2009 u111 111) u119 119),(R u63 Z3242 63),Z950⟩,⟨Z1199,Z2230,Z3904,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u73 Z1280 73),(R Z2302 u173 173),Z3930⟩,⟨(R u73 Z542 73),(R (R Z1497 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),(R Z4032 u124 124)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1836 98),(R u126 Z2997 126),(R Z4120 u120 120)⟩,⟨Z1025,(R Z2088 u9 9),Z3496,Z1025⟩⟩,⟨⟨Z319,Z1351,(R Z2354 u62 62),Z3951⟩,⟨Z613,(R u63 Z1560 63),Z2732,Z4053⟩,⟨Z794,(R (R Z1901 u69 69) u97 97),Z3091,(R Z4138 u112 112)⟩,⟨(R u82 Z1108 82),(R u98 Z2145 98),Z3644,(R u82 Z1108 82)⟩⟩,⟨⟨Z401,Z1395,(R u63 Z2399 63),Z3971⟩,⟨(R u73 Z651 73),(R u34 (R u1 Z1669 1) 34),(R u63 Z2814 63),(R Z4071 u96 96)⟩,⟨(R u82 Z907 82),Z1961,(R u128 (R u126 Z3217 126) 128),(R Z4160 u124 124)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2198,Z3854,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z1447,(R (R Z2539 u81 81) u97 97),Z4011⟩,⟨Z722,Z1780,Z2918,Z4103⟩,⟨(R (R Z966 u67 67) u81 81),Z2016,(R u63 Z3246 63),(R (R Z966 u67 67) u81 81)⟩,⟨Z1214,Z2240,(R Z3909 u112 112),Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1259 u9 9),(R (R Z2274 u112 112) u124 124),Z3915⟩,⟨Z498,(R Z1469 u157 157),(R u98 (R u82 Z2577 82) 98),Z4020⟩,⟨(R Z748 u143 143),(R (R Z1798 u67 67) u97 97),Z2946,Z4108⟩,⟨(R u82 Z997 82),Z2026,Z3324,(R u82 Z997 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),(R Z3936 u120 120)⟩,⟨(R u73 Z551 73),Z1503,Z2647,Z4039⟩,⟨Z782,(R u98 Z1841 98),(R u63 Z3024 63),Z4126⟩,⟨Z1058,(R u73 Z2097 73),Z3553,Z1058⟩⟩,⟨⟨Z346,(R Z1367 u155 155),(R u126 Z2365 126),(R Z3957 u120 120)⟩,⟨Z618,(R u63 Z1569 63),(R (R Z2748 u119 119) u125 125),Z4058⟩,⟨Z805,(R u34 Z1916 34),(R (R Z3097 u64 64) u188 188),(R Z4146 u120 120)⟩,⟨Z1129,(R u98 Z2158 98),Z3745,Z1129⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1403,(R (R Z2458 u64 64) u176 176),Z3976⟩,⟨(R u73 Z663 73),(R u98 Z1739 98),(R u63 Z2823 63),(R Z4076 u96 96)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1982 u167 167),(R u126 Z3223 126),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1186,(R (R Z2221 u111 111) u123 123),Z3895,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1265,Z2284,Z3922⟩,⟨Z519,Z1478,Z2594,(R Z4025 u112 112)⟩,⟨Z752,(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125),(R Z4112 u124 124)⟩,⟨(R u82 Z1007 82),Z2034,Z3412,(R u82 Z1007 82)⟩⟩,⟨⟨Z309,(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3943⟩,⟨(R Z588 u140 140),(R u126 Z1533 126),Z2683,Z4044⟩,⟨Z786,Z1875,(R u63 Z3031 63),Z4130⟩,⟨(R (R Z1074 u69 69) u81 81),(R u73 Z2106 73),Z3632,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z1388 u95 95),(R u63 Z2385 63),Z3963⟩,⟨Z628,(R (R Z1628 u64 64) u160 160),Z2757,Z4062⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1937 98),(R u63 Z3138 63),(R Z4150 u124 124)⟩,⟨(R Z1151 u151 151),Z2173,Z3773,(R Z1151 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1413,Z2499,Z3983⟩,⟨Z703,Z1746,Z2865,Z4083⟩,⟨Z940,Z1997,(R u63 Z3239 63),Z940⟩,⟨Z1192,Z2226,Z3901,Z1192⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u73 Z1273 73),(R Z2297 u173 173),Z3926⟩,⟨Z531,(R Z1494 u95 95),(R Z2619 u179 179),Z4029⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1827 98),Z2965,Z4117⟩,⟨(R u82 Z1011 82),(R (R Z2063 u112 112) u120 120),Z3489,(R u82 Z1011 82)⟩⟩,⟨⟨Z316,(R u82 Z1334 82),Z2333,Z3947⟩,⟨Z607,(R u126 Z1545 126),(R Z2722 u181 181),(R Z4048 u124 124)⟩,⟨Z791,Z1886,Z3042,(R Z4135 u112 112)⟩,⟨(R u18 Z1094 18),(R u34 Z2128 34),Z3639,(R u18 Z1094 18)⟩⟩,⟨⟨Z387,(R (R Z1392 u95 95) u123 123),(R u63 Z2394 63),Z3967⟩,⟨Z647,(R u34 (R u1 Z1663 1) 34),(R Z2802 u120 120),(R Z4068 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),(R u128 (R u126 Z3214 126) 128),(R Z4156 u124 124)⟩,⟨Z1156,(R Z2193 u171 171),Z3823,Z1156⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1443 u96 96) u124 124),Z2525,Z3995⟩,⟨Z719,Z1770,(R (R Z2883 u64 64) u184 184),(R Z4095 u120 120)⟩,⟨Z952,(R (R Z2010 u111 111) u119 119),(R u63 Z3243 63),Z952⟩,⟨Z1200,Z2231,Z3906,Z1200⟩⟩⟩,⟨⟨⟨Z287,(R Z1283 u81 81),Z2307,(R Z3931 u112 112)⟩,⟨Z544,(R (R Z1499 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z4034⟩,⟨Z777,(R u98 Z1837 98),(R u126 Z2998 126),Z4121⟩,⟨Z1038,Z2091,Z3498,Z1038⟩⟩,⟨⟨Z320,Z1361,(R u126 Z2361 126),(R Z3952 u112 112)⟩,⟨Z614,(R u63 Z1562 63),Z2733,Z4054⟩,⟨Z795,(R (R Z1903 u69 69) u97 97),(R (R Z3092 u64 64) u188 188),(R (R Z4139 u112 112) u124 124)⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3661,(R u82 Z1109 82)⟩⟩,⟨⟨Z402,Z1398,(R u63 Z2401 63),(R Z3972 u112 112)⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),(R u63 Z2815 63),(R Z4072 u96 96)⟩,⟨(R u82 Z909 82),Z1964,(R u128 (R u126 Z3218 126) 128),(R Z4162 u120 120)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2205,Z3857,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z486 73),Z1454,(R u34 (R u18 Z2551 18) 34),(R Z4013 u124 124)⟩,⟨Z723,Z1789,Z2919,Z4104⟩,⟨(R (R Z967 u67 67) u81 81),Z2019,(R (R (R u63 Z3247 63) u64 64) u191 191),(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2242,Z3911,(R (R Z1230 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z1260 u9 9),(R (R Z2275 u112 112) u124 124),(R Z3916 u124 124)⟩,⟨(R Z511 u66 66),(R Z1470 u157 157),(R u98 (R u82 Z2583 82) 98),Z4022⟩,⟨(R Z749 u143 143),Z1799,Z2947,Z4109⟩,⟨(R u82 Z998 82),Z2028,Z3325,(R u82 Z998 82)⟩⟩,⟨⟨Z300,(R u82 Z1316 82),(R Z2324 u111 111),Z3937⟩,⟨(R u73 Z554 73),Z1512,Z2652,Z4040⟩,⟨Z783,Z1850,(R u63 Z3025 63),Z4127⟩,⟨Z1064,(R u73 Z2100 73),Z3559,Z1064⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1369,(R u126 Z2374 126),Z3958⟩,⟨Z620,(R u63 Z1571 63),(R (R Z2750 u119 119) u125 125),Z4059⟩,⟨Z808,(R u34 Z1922 34),(R u63 Z3135 63),Z4147⟩,⟨Z1135,(R u98 Z2160 98),Z3756,Z1135⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1404,(R (R Z2459 u64 64) u176 176),(R Z3977 u120 120)⟩,⟨Z671,(R u98 Z1740 98),(R u63 Z2824 63),(R (R Z4077 u96 96) u124 124)⟩,⟨Z917,(R Z1983 u167 167),(R u126 (R Z3228 u125 125) 126),Z917⟩,⟨Z1187,(R (R Z2222 u111 111) u123 123),Z3896,Z1187⟩⟩⟩,⟨⟨⟨Z184,(R u73 Z1267 73),Z2285,Z3923⟩,⟨Z522,Z1479,Z2604,Z4026⟩,⟨Z755,(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125),Z4114⟩,⟨(R u82 Z1008 82),Z2041,Z3417,(R u82 Z1008 82)⟩⟩,⟨⟨Z310,(R u82 Z1328 82),Z2329,Z3944⟩,⟨(R Z590 u140 140),Z1534,(R (R Z2699 u120 120) u124 124),Z4045⟩,⟨Z787,Z1877,(R u63 Z3035 63),(R Z4131 u124 124)⟩,⟨(R u18 Z1081 18),(R u73 Z2109 73),Z3633,(R u18 Z1081 18)⟩⟩,⟨⟨Z353,(R (R Z1389 u95 95) u123 123),(R u63 Z2388 63),Z3964⟩,⟨Z633,(R (R Z1629 u64 64) u160 160),(R Z2778 u62 62),(R Z4063 u124 124)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),(R u63 Z3139 63),Z4153⟩,⟨(R Z1153 u151 151),Z2179,Z3774,(R Z1153 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1423,Z2511,Z3985⟩,⟨Z709,Z1763,Z2869,(R Z4085 u112 112)⟩,⟨Z941,(R (R Z2005 u111 111) u119 119),(R u63 Z3240 63),Z941⟩,⟨Z1196,Z2228,Z3902,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1274,(R Z2299 u173 173),Z3928⟩,⟨(R u73 Z539 73),(R (R Z1495 u95 95) u125 125),(R Z2620 u179 179),(R Z4030 u120 120)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1828 98),(R Z2990 u62 62),Z4118⟩,⟨(R u82 Z1012 82),Z2064,Z3491,(R u82 Z1012 82)⟩⟩,⟨⟨Z317,Z1341,Z2342,Z3949⟩,⟨Z610,(R u126 Z1546 126),(R Z2724 u181 181),(R Z4050 u96 96)⟩,⟨Z792,Z1892,Z3079,(R Z4136 u112 112)⟩,⟨(R u82 Z1103 82),(R u34 Z2134 34),Z3641,(R u82 Z1103 82)⟩⟩,⟨⟨Z395,(R (R Z1393 u95 95) u123 123),(R u63 Z2396 63),Z3969⟩,⟨Z648,(R u34 (R u1 Z1666 1) 34),(R u63 Z2808 63),(R Z4069 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1955,(R u128 (R u126 Z3215 126) 128),(R Z4158 u120 120)⟩,⟨Z1167,(R Z2195 u171 171),Z3848,Z1167⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z1445 u96 96) u124 124),(R (R Z2537 u81 81) u97 97),Z3997⟩,⟨Z720,Z1777,(R (R Z2884 u64 64) u184 184),Z4097⟩,⟨Z961,Z2011,(R u63 Z3244 63),Z961⟩,⟨Z1202,Z2233,Z3907,Z1202⟩⟩⟩,⟨⟨⟨Z288,(R u18 Z1290 18),Z2309,Z3933⟩,⟨Z545,Z1500,(R Z2643 u119 119),(R Z4035 u96 96)⟩,⟨Z778,(R u98 Z1838 98),(R Z3015 u124 124),(R Z4122 u124 124)⟩,⟨Z1048,Z2093,Z3500,Z1048⟩⟩,⟨⟨Z334,(R Z1363 u155 155),Z2362,Z3954⟩,⟨Z615,(R u63 Z1563 63),Z2736,Z4055⟩,⟨Z796,(R (R Z1904 u69 69) u97 97),(R (R Z3093 u64 64) u188 188),Z4142⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),Z3670,(R u82 Z1113 82)⟩⟩,⟨⟨Z403,Z1399,(R u63 Z2402 63),Z3973⟩,⟨(R u73 Z656 73),(R u98 Z1735 98),(R u63 Z2817 63),(R Z4073 u96 96)⟩,⟨(R u82 Z910 82),Z1968,(R u128 (R u126 Z3219 126) 128),(R (R Z4163 u120 120) u124 124)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3866,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z489 73),Z1456,(R u34 (R u18 Z2557 18) 34),Z4017⟩,⟨Z724,(R (R Z1794 u67 67) u97 97),Z2922,(R Z4105 u112 112)⟩,⟨Z970,Z2020,Z3317,Z970⟩,⟨(R (R Z1234 u96 96) u120 120),Z2253,Z3912,(R (R Z1234 u96 96) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
