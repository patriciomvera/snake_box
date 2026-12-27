import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1171593) (lf 5973352521) (lf 9664593936) (lf 1171593)) (node (lf 8117414157133615939724) (lf 14832836821) (lf 15369453626) (lf 8117414157133615939724)) (node (lf 128655344107691) (lf 106994141352965631956762658) (lf 128655344107691) (lf 128655344107691)) (node (lf 66524816023605) (lf 134156727894194) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 112161730035853) (lf 128656686547147) (lf 133051108442136) (lf 112161730035853)) (node (lf 1319069) (lf 118761685926038) (lf 1015872) (lf 1319069)) (node (lf 4058562945784431820814) (lf 127008828350631) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 102816351084699) (lf 8389615675) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 7674638256168252850312) (lf 4058707078016750108686) (lf 133051376877596) (lf 7674638256168252850312)) (node (lf 1876149) (lf 4501428942933745811482) (lf 14362214486) (lf 1876149)) (node (lf 97318323159184) (lf 130307900137643) (lf 97318323159184) (lf 97318323159184)) (node (lf 4362592315) (lf 909407) (lf 4362592315) (lf 4362592315))) (node (node (lf 119309428072601) (lf 941365585509941392) (lf 11677958190) (lf 119309428072601)) (node (lf 12416589993) (lf 14832738461) (lf 1876092) (lf 12416589993)) (node (lf 16443220149) (lf 7449960495) (lf 16443220149) (lf 16443220149)) (node (lf 1745101) (lf 3162467) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1237135) (lf 14564335817) (lf 85772107743256) (lf 1237135)) (node (lf 10403111055) (lf 16443416725) (lf 133053390143546) (lf 10403111055)) (node (lf 12684992683) (lf 133056343867619) (lf 12684992683) (lf 12684992683)) (node (lf 101717107875993) (lf 2007157) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 11745239183) (lf 14832738507) (lf 95667980976156) (lf 11745239183)) (node (lf 10805813401) (lf 66526426882073) (lf 15369617486) (lf 10805813401)) (node (lf 96768768688270) (lf 127558852591782) (lf 96768768688270) (lf 96768768688270)) (node (lf 102816283967642) (lf 8255266907) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 47832447000599) (lf 936862535504150670) (lf 100067235512366) (lf 47832447000599)) (node (lf 10846928735012546469922) (lf 121510733373595) (lf 15369715802) (lf 10846928735012546469922)) (node (lf 133602945179827) (lf 129758144315562) (lf 133602945179827) (lf 133602945179827)) (node (lf 4228341807) (lf 3350935) (lf 4228341807) (lf 4228341807))) (node (node (lf 7969822186296669536392) (lf 133605092925651) (lf 117659958689846) (lf 7969822186296669536392)) (node (lf 15637881001) (lf 6376054863) (lf 15436021862) (lf 15637881001)) (node (lf 279253966913945622) (lf 62129722695729) (lf 279253966913945622) (lf 279253966913945622)) (node (lf 1630279) (lf 83572547584016) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1630359) (lf 15638012041) (lf 10201071640) (lf 1630359)) (node (lf 10335993998) (lf 423386749323591750) (lf 14362001472) (lf 10335993998)) (node (lf 11879686285) (lf 1908965) (lf 11879686285) (lf 11879686285)) (node (lf 101717040758936) (lf 134705476960436) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 113811198713999) (lf 15906513101) (lf 113260167282716) (lf 113811198713999)) (node (lf 352291) (lf 14564384921) (lf 133054732320846) (lf 352291)) (node (lf 35737416622097) (lf 128108407095464) (lf 35737416622097) (lf 35737416622097)) (node (lf 68723570860085) (lf 68727732019261) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 12282175639) (lf 1712209) (lf 117659421818926) (lf 12282175639)) (node (lf 12282355879) (lf 120960977551514) (lf 133055537627226) (lf 12282355879)) (node (lf 133053122248883) (lf 130307900154029) (lf 133053122248883) (lf 133053122248883)) (node (lf 292768064666468384) (lf 3326245) (lf 292768064666468384) (lf 292768064666468384))) (node (node (lf 12550643867) (lf 133055269994707) (lf 12214730806) (lf 12550643867)) (node (lf 90068884478223274941366282) (lf 1810593) (lf 15704457322) (lf 90068884478223274941366282)) (node (lf 101167352135846) (lf 508967238012370992) (lf 101167352135846) (lf 101167352135846)) (node (lf 13893181639) (lf 102264245534736) (lf 13893181639) (lf 13893181639)))) (node (node (node (lf 900812294652559497) (lf 129206509478091) (lf 15369175064) (lf 900812294652559497)) (node (lf 35736342732817) (lf 119311441748167) (lf 15704342592) (lf 35736342732817)) (node (lf 1433647) (lf 495453140528414790) (lf 1433647) (lf 1433647)) (node (lf 4501284810151336230954) (lf 66527433523256) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 13892968591) (lf 52232238784583) (lf 15369207836) (lf 13892968591)) (node (lf 1482921) (lf 977398781112287384) (lf 14362124374) (lf 1482921)) (node (lf 62126769446953) (lf 4501501009324950700074) (lf 62126769446953) (lf 62126769446953)) (node (lf 68723839311901) (lf 563017030879117372) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 1761431) (lf 14027448521) (lf 128654538260526) (lf 1761431)) (node (lf 1384489) (lf 14832853205) (lf 15705350250) (lf 1384489)) (node (lf 12148170901) (lf 7584211023) (lf 12148170901) (lf 12148170901)) (node (lf 11953940565911115726914) (lf 3350935) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 119859250954395) (lf 14564368595) (lf 12482773050) (lf 119859250954395)) (node (lf 129205167038635) (lf 120960776274080) (lf 1015920) (lf 129205167038635)) (node (lf 1515577) (lf 549502933931802674) (lf 1515577) (lf 1515577)) (node (lf 127008023109831) (lf 119856431841296) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 1237129) (lf 7047094345) (lf 133050571571216) (lf 1237129)) (node (lf 8117414157133615890572) (lf 16443449557) (lf 126456320278586) (lf 8117414157133615890572)) (node (lf 128655344124075) (lf 106994141370980030466244642) (lf 128655344124075) (lf 128655344124075)) (node (lf 66524816023593) (lf 134156727763122) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 1171471) (lf 128657491853515) (lf 10201530392) (lf 1171471)) (node (lf 10805780625) (lf 118761685827734) (lf 14362001475) (lf 10805780625)) (node (lf 97318524510375) (lf 127558852821190) (lf 97318524510375) (lf 97318524510375)) (node (lf 103366643826858) (lf 8255332459) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 117108525703317) (lf 114912858300615) (lf 10469965852) (lf 117108525703317)) (node (lf 125356406571176) (lf 4501428942383386017818) (lf 133055269191766) (lf 125356406571176)) (node (lf 1466419) (lf 129207851638955) (lf 1466419) (lf 1466419)) (node (lf 4362592311) (lf 909375) (lf 4362592311) (lf 4362592311))) (node (node (lf 119309428007049) (lf 1728595) (lf 102266795671606) (lf 119309428007049)) (node (lf 11879653513) (lf 995415378645057692) (lf 128658296356966) (lf 11879653513)) (node (lf 16443154581) (lf 7449927759) (lf 16443154581) (lf 16443154581)) (node (lf 1876173) (lf 3342691) (lf 1876173) (lf 1876173)))) (node (node (node (lf 1368207) (lf 15638077641) (lf 95667712540696) (lf 1368207)) (node (lf 10738679958) (lf 1761367) (lf 12483231802) (lf 10738679958)) (node (lf 11611234445) (lf 133056612303075) (lf 11611234445) (lf 11611234445)) (node (lf 833265998702641304) (lf 68727597867123) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 13892722831) (lf 15906480331) (lf 100066027552796) (lf 13892722831)) (node (lf 10805813393) (lf 14564384981) (lf 126457662455886) (lf 10805813393)) (node (lf 96768768655502) (lf 127008761233574) (lf 96768768655502) (lf 96768768655502)) (node (lf 1548349) (lf 8255266875) (lf 1548349) (lf 1548349))) (node (node (lf 1253527) (lf 114363102478478) (lf 102266258800686) (lf 1253527)) (node (lf 100617059377319) (lf 120410684874907) (lf 126458467762266) (lf 100617059377319)) (node (lf 133603213615283) (lf 129207784521898) (lf 133603213615283) (lf 133603213615283)) (node (lf 4228309039) (lf 3178789) (lf 4228309039) (lf 4228309039))) (node (node (lf 7969822190145161576584) (lf 133605361361107) (lf 119858981978166) (lf 7969822190145161576584)) (node (lf 15637749897) (lf 1810649) (lf 15436054630) (lf 15637749897)) (node (lf 279253966913847318) (lf 508967238281003088) (lf 279253966913847318) (lf 279253966913847318)) (node (lf 56630687948871) (lf 85771570872336) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1630375) (lf 1663051) (lf 113259898847256) (lf 1630375)) (node (lf 1318945) (lf 423386749323591702) (lf 14630469696) (lf 1318945)) (node (lf 15906250925) (lf 1941733) (lf 15906250925) (lf 15906250925)) (node (lf 101716906541208) (lf 66528238960728) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 1433743) (lf 14027432077) (lf 117658213859356) (lf 1433743)) (node (lf 811043) (lf 119311441666201) (lf 13825409102) (lf 811043)) (node (lf 62126769446959) (lf 1925227) (lf 62126769446959) (lf 62126769446959)) (node (lf 68723570860061) (lf 563017031416119388) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 14429659287) (lf 62127843434513) (lf 119858445107246) (lf 14429659287)) (node (lf 127005875364007) (lf 120410617757850) (lf 14630715482) (lf 127005875364007)) (node (lf 133053390684339) (lf 130307430383788) (lf 133053390684339) (lf 133053390684339)) (node (lf 292768064398032928) (lf 3162407) (lf 292768064398032928) (lf 292768064398032928))) (node (node (lf 14698127515) (lf 133055538430163) (lf 133053121708086) (lf 14698127515)) (node (lf 90068884532266470469812234) (lf 1777873) (lf 15704490090) (lf 90068884532266470469812234)) (node (lf 101167352135830) (lf 1990771) (lf 101167352135830) (lf 101167352135830)) (node (lf 127008023060679) (lf 9664200720) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 2885804043) (lf 129207314784459) (lf 126454038577176) (lf 2885804043)) (node (lf 35736342700049) (lf 119311441748119) (lf 917568) (lf 35736342700049)) (node (lf 61026184060967) (lf 495453140528414758) (lf 61026184060967) (lf 61026184060967)) (node (lf 4501284810151336230938) (lf 8389615731) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 114910844690577) (lf 4058707078566841499718) (lf 126454307012636) (lf 114910844690577)) (node (lf 1876137) (lf 1794139) (lf 15369683030) (lf 1876137)) (node (lf 62126769446929) (lf 4501501008774590709802) (lf 62126769446929) (lf 62126769446929)) (node (lf 103916399599773) (lf 1007727) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 14429905047) (lf 14027448465) (lf 11677859886) (lf 14429905047)) (node (lf 11879653543) (lf 14832853197) (lf 1876080) (lf 11879653543)) (node (lf 16443154611) (lf 7584210991) (lf 16443154611) (lf 16443154611)) (node (lf 1679561) (lf 3178821) (lf 1679561) (lf 1679561))) (node (node (lf 1286173) (lf 14832804051) (lf 113262180548666) (lf 1286173)) (node (lf 129205167055019) (lf 1859683) (lf 16241328242) (lf 129205167055019)) (node (lf 35737953558553) (lf 549502383035138098) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430101703) (lf 15369109520) (lf 14430101703) (lf 14430101703))))) (node (node (node (node (lf 1368201) (lf 14027399367) (lf 9664659472) (lf 1368201)) (node (lf 10805797015) (lf 16443482325) (lf 128655343566906) (lf 10805797015)) (node (lf 1417261) (lf 133606435250403) (lf 1417261) (lf 1417261)) (node (lf 66524816023577) (lf 1099011914909499570) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 43433863553039) (lf 6241787981) (lf 10201563160) (lf 43433863553039)) (node (lf 1319065) (lf 118211594469526) (lf 117661569302606) (lf 1319065)) (node (lf 792729753094504590) (lf 127558852821158) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 103366643826842) (lf 8255332443) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 116560313417877) (lf 114912858300559) (lf 10469998620) (lf 116560313417877)) (node (lf 1368103) (lf 121510733439179) (lf 14362280022) (lf 1368103)) (node (lf 63225878470707) (lf 129758144512202) (lf 63225878470707) (lf 63225878470707)) (node (lf 4362592303) (lf 778303) (lf 4362592303) (lf 4362592303))) (node (node (lf 7969714099905612644488) (lf 63228026216531) (lf 12214337590) (lf 7969714099905612644488)) (node (lf 15637815465) (lf 6376087639) (lf 15435956326) (lf 15637815465)) (node (lf 1499191) (lf 7449927727) (lf 1499191) (lf 1499191)) (node (lf 1876181) (lf 3252619) (lf 1876181) (lf 1876181)))) (node (node (node (lf 1630351) (lf 15638143177) (lf 100065759117336) (lf 1630351)) (node (lf 10738679950) (lf 52232775721031) (lf 12483264570) (lf 10738679950)) (node (lf 15906218155) (lf 827491) (lf 15906218155) (lf 15906218155)) (node (lf 101717040857256) (lf 68727597867093) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 11745239183) (lf 13758980237) (lf 102265050841116) (lf 11745239183)) (node (lf 10805780625) (lf 119311441764505) (lf 128656685744206) (lf 10805780625)) (node (lf 96218677297294) (lf 1908841) (lf 96218677297294) (lf 96218677297294)) (node (lf 35738222026781) (lf 8255135803) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 12282175639) (lf 114363102445710) (lf 11677466670) (lf 12282175639)) (node (lf 12282306727) (lf 120960977617098) (lf 128657491050586) (lf 12282306727)) (node (lf 133603213631667) (lf 1941613) (lf 133603213631667) (lf 133603213631667)) (node (lf 292768064666533936) (lf 3227941) (lf 292768064666533936) (lf 292768064666533936))) (node (node (lf 1269787) (lf 133605361377491) (lf 15369420854) (lf 1269787)) (node (lf 1400875) (lf 1810641) (lf 15704391786) (lf 1400875)) (node (lf 101717107957927) (lf 508967238281003056) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211393167559) (lf 95667175669776) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 891803995751956616) (lf 58829979639883) (lf 117657945423896) (lf 891803995751956616)) (node (lf 18143888220177) (lf 423386749323493398) (lf 1876032) (lf 18143888220177)) (node (lf 12684992653) (lf 2007269) (lf 12684992653) (lf 12684992653)) (node (lf 1531963) (lf 66528238960696) (lf 1531963) (lf 1531963))) (node (node (lf 1695887) (lf 15906611405) (lf 119857237147676) (lf 1695887)) (node (lf 10773348927599370633250) (lf 14564368537) (lf 13825441870) (lf 10773348927599370633250)) (node (lf 62125695688721) (lf 67627280850987) (lf 62125695688721) (lf 62125695688721)) (node (lf 68723839311925) (lf 563017031416119356) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 118209782161559) (lf 14027448525) (lf 15369355310) (lf 118209782161559)) (node (lf 15503581351) (lf 1810525) (lf 14630748250) (lf 15503581351)) (node (lf 12416622771) (lf 7584211051) (lf 12416622771) (lf 12416622771)) (node (lf 292766964886405152) (lf 3244331) (lf 292766964886405152) (lf 292766964886405152))) (node (node (lf 120409073885339) (lf 133055538446547) (lf 12214796342) (lf 120409073885339)) (node (lf 102816082665643) (lf 1777825) (lf 16241279088) (lf 102816082665643)) (node (lf 101167352037526) (lf 549502933931933778) (lf 101167352037526) (lf 101167352037526)) (node (lf 14430052551) (lf 113259361976336) (lf 14430052551) (lf 14430052551)))) (node (node (node (lf 2885902347) (lf 129207314800843) (lf 128653061865496) (lf 2885902347)) (node (lf 10805813401) (lf 119311441649815) (lf 16241279040) (lf 10805813401)) (node (lf 4058562945784431853606) (lf 495453140528185382) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 4501284810151336165402) (lf 8389615723) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 6493974569610265067656) (lf 4058707078566841499662) (lf 128653330300956) (lf 6493974569610265067656)) (node (lf 1482925) (lf 4501428942933745877066) (lf 126458199326806) (lf 1482925)) (node (lf 97318524526737) (lf 130307900334283) (lf 97318524526737) (lf 97318524526737)) (node (lf 103916332548268) (lf 1007711) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 14429905047) (lf 14027432081) (lf 133052584837166) (lf 14429905047)) (node (lf 12416524455) (lf 14832853149) (lf 16242221170) (lf 12416524455)) (node (lf 12685090997) (lf 7449960551) (lf 12685090997) (lf 12685090997)) (node (lf 1745097) (lf 3293509) (lf 1745097) (lf 1745097))) (node (node (lf 8117288054694580748428) (lf 16443416787) (lf 117660227125306) (lf 8117288054694580748428)) (node (lf 102266259734699) (lf 63229100089443) (lf 16241361010) (lf 102266259734699)) (node (lf 66524816023607) (lf 133605898215603) (lf 66524816023607) (lf 66524816023607)) (node (lf 15503843527) (lf 126453501706256) (lf 15503843527) (lf 15503843527))))) (node (node (node (node (lf 1630345) (lf 14564270279) (lf 9664692240) (lf 1630345)) (node (lf 10805797007) (lf 14832803989) (lf 12483166266) (lf 10805797007)) (node (lf 11879686315) (lf 128658297356515) (lf 11879686315) (lf 11879686315)) (node (lf 101717107974297) (lf 133605831098546) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1187983) (lf 14027432139) (lf 10469269532) (lf 1187983)) (node (lf 1319057) (lf 1777753) (lf 119860592590926) (lf 1319057)) (node (lf 96768768688294) (lf 1044962122311188646) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643761306) (lf 8255332411) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1237015) (lf 114363102478534) (lf 14362001443) (lf 1237015)) (node (lf 56628540203047) (lf 121510733439131) (lf 14362312790) (lf 56628540203047)) (node (lf 102816619602099) (lf 129758144512170) (lf 102816619602099) (lf 102816619602099)) (node (lf 4228341815) (lf 67077592039486) (lf 4228341815) (lf 4228341815))) (node (node (lf 7969822190145161576596) (lf 120410953392339) (lf 113261912113206) (lf 7969822190145161576596)) (node (lf 12416524425) (lf 6376087631) (lf 133056342933606) (lf 12416524425)) (node (lf 279253966913945638) (lf 7449731119) (lf 279253966913945638) (lf 279253966913945638)) (node (lf 125358554317000) (lf 3187075) (lf 125358554317000) (lf 125358554317000)))) (node (node (node (lf 1368215) (lf 14564270217) (lf 102264782405656) (lf 1368215)) (node (lf 10738647182) (lf 52232641470487) (lf 13825065024) (lf 10738647182)) (node (lf 12685025453) (lf 1876195) (lf 12685025453) (lf 12685025453)) (node (lf 101717040857240) (lf 68727597867061) (lf 101717040857240) (lf 101717040857240))) (node (node (lf 13892722831) (lf 14832771277) (lf 10469507100) (lf 13892722831)) (node (lf 319523) (lf 14564384969) (lf 13825343566) (lf 319523)) (node (lf 1450033) (lf 66528037642343) (lf 1450033) (lf 1450033)) (node (lf 68723839311931) (lf 68727732084797) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 14429659287) (lf 113813011087502) (lf 113261375242286) (lf 14429659287)) (node (lf 127005875314855) (lf 120960977617050) (lf 14630649946) (lf 127005875314855)) (node (lf 102266796671155) (lf 68727060930667) (lf 102266796671155) (lf 102266796671155)) (node (lf 292768064666533920) (lf 3309861) (lf 292768064666533920) (lf 292768064666533920))) (node (node (lf 50031738724379) (lf 119861130461395) (lf 128655075131446) (lf 50031738724379)) (node (lf 58827831894059) (lf 14832771233) (lf 133056611369066) (lf 58827831894059)) (node (lf 828762948696850582) (lf 508967238280806448) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 127007486189767) (lf 100065222246416) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 110511187435657) (lf 120410416455883) (lf 119856968712216) (lf 110511187435657)) (node (lf 35736342732825) (lf 423386199232135190) (lf 15435874368) (lf 35736342732825)) (node (lf 15906349229) (lf 1892455) (lf 15906349229) (lf 15906349229)) (node (lf 67624059232299) (lf 66528238829624) (lf 67624059232299) (lf 67624059232299))) (node (node (lf 13892968591) (lf 1695823) (lf 10469810204) (lf 13892968591)) (node (lf 1417385) (lf 14564270233) (lf 119861129461846) (lf 1417385)) (node (lf 62126769446957) (lf 4501501009324950700106) (lf 62126769446957) (lf 62126769446957)) (node (lf 68723839311917) (lf 563017031415988284) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 1499287) (lf 114912858316945) (lf 126455514972206) (lf 1499287)) (node (lf 15503646887) (lf 68725718605853) (lf 15436914790) (lf 15503646887)) (node (lf 12685058227) (lf 7584211047) (lf 12685058227) (lf 12685058227)) (node (lf 811075) (lf 3326251) (lf 811075) (lf 811075))) (node (node (lf 14698373275) (lf 7852499029) (lf 12214829110) (lf 14698373275)) (node (lf 129204361732267) (lf 1712289) (lf 983152) (lf 129204361732267)) (node (lf 100617260679318) (lf 549502933931933746) (lf 100617260679318) (lf 100617260679318)) (node (lf 15503794375) (lf 117657408552976) (lf 15503794375) (lf 15503794375)))) (node (node (node (lf 112161729937549) (lf 119860593524939) (lf 10201464856) (lf 112161729937549)) (node (lf 10805813393) (lf 118761685926086) (lf 983104) (lf 10805813393)) (node (lf 4058562945784431853582) (lf 495452590436827174) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 103916399648923) (lf 8389615707) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 7674566190327676371080) (lf 4058707078566841466894) (lf 10469900316) (lf 7674566190327676371080)) (node (lf 1876141) (lf 4501428942933745877018) (lf 128657222615126) (lf 1876141)) (node (lf 97318524493969) (lf 130307900334251) (lf 97318524493969) (lf 97318524493969)) (node (lf 103915929829532) (lf 1007679) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 1253401) (lf 14027399313) (lf 11677925422) (lf 1253401)) (node (lf 15637749927) (lf 14832803997) (lf 1876088) (lf 15637749927)) (node (lf 16443187381) (lf 7449960527) (lf 16443187381) (lf 16443187381)) (node (lf 1876169) (lf 3318163) (lf 1876169) (lf 1876169))) (node (node (lf 8117414157133615939732) (lf 14295916693) (lf 119859250413626) (lf 8117414157133615939732)) (node (lf 128654538801323) (lf 106993846205060452603936802) (lf 1015928) (lf 128654538801323)) (node (lf 66524279136281) (lf 134156727894226) (lf 66524279136281) (lf 66524279136281)) (node (lf 15503909063) (lf 128652524994576) (lf 15503909063) (lf 15503909063))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1132280c26d053d 0xfca281c1350276 0x140e28183ed0266 0x14161ab83590955) (w 0xa8a283c20903cd 0x140c1b8405380a6 0x13941ad84568a13 0xd5c1b2845a8a17)) (q (w 0x4c40e9450b8a16 0x143e063831e8a1b 0x69212bc2570495 0x4ec0e9451180da) (w 0x145618283228a27 0x93428bc0090545 0xace15981e68a33 0x112228dc32f0725))) (q (q (w 0x74a28ec1c50386 0x4ec1b8451f830a 0x148e1ab83c68a43 0xcc2292c21d0599) (w 0x9b4166452781be 0x14ae11385068a53 0x7a4148452d849a 0x14c607d812c8a5f)) (q (w 0x3440ba453381a2 0x74a29bc0510a6b 0x6b421f45398266 0x14f60e4844c8a77) (w 0x14fe0e081c308c5 0x15061aa835d09c9 0x1422296c52d049d 0x3bc08f4509865e)))) (q (q (q (w 0x7140e0844a8a87 0x151e06a83288a8b 0x23a2a4c25b0499 0x16c048454b814e) (w 0xa84141837e8a9b 0x6bc0e6454f84d2 0x57e0af83908aa3 0xed22a9c1330239)) (q (w 0xc720d8c38f0362 0xcbc1cc4555865e 0x14460d585108aaf 0x14aa2acc1af039d) (w 0x34c192452b84f2 0x1576027808e8ab7 0x22c026804f08d1 0x158601c808c8abf))) (q (q (w 0x12322b1c1c103a1 0x79a2b2c47f073e 0x7e4123456784b2 0x159e16d85668ad3) (w 0x129a156c2ad0565 0x12da159c4530072 0x79a2b5c2e705d2 0x1254247856d84aa)) (q (w 0x11a4172846a8adf 0x11a40be84c48ae3 0x34c0bb45738922 0x15de25d80c28aeb) (w 0xf422bcc4e10185 0xe021e4c0b50792 0x1dc04843d1862a 0x15f60e5844c8af7))))) (q (q (q (q (w 0x2422bfc0fb0691 0xc141a345818072 0x16160fc824c8b07 0x4b22c3c0d30651) (w 0x6b4222458981a6 0xe6c1e3458b835e 0x127c197849a8b1b 0x10a40dc84608b1f)) (q (w 0x164e1b3848e8b23 0x5640224595889a 0xc3c18a837e82b3 0xd741ab84ec8b2f) (w 0x13b41b0845a8b33 0xd6c1aa84588b37 0x45c1a4459b8b36 0xe2c1cb41178212))) (q (q (w 0x167e0fe824c8b3b 0x63a2d0c1b9039d 0x14320c7c1910172 0xcbc1b54191878a) (w 0x27404545a3869e 0x11ac06384ca8b4b 0xece1a783b28b4f 0x168a2d4c14506ed)) (q (w 0x5740d245a38782 0x1dc04645ab82aa 0xde414781688b5b 0x47a147c3c5077a) (w 0xd3c1dc45af8262 0x16ce008824c8b63 0x5aa2dac38b06f1 0x5ec0b545b782fe)))) (q (q (q (w 0x16ee08381008b73 0x5aa2acc3c50ab1 0x5f4211416b818a 0x5f422645bd82f6) (w 0x1dc16745bf8892 0x170e0bf83968b83 0x23a184c30f0611 0x87412745c5806a)) (q (w 0xa3e1c5828e8b8f 0x4aa2e4c17d03a5 0x6b40e745cb8026 0x59a2e7c3c50b9b) (w 0x31c0904167828a 0x42408781288ba3 0x175613582cc8ba7 0x159a2ebc38b0969))) (q (q (w 0xf14289456785b2 0x176601c844c8a27 0x176e22d81310801 0x176a2eec2a90731) (w 0x176a2efc1190266 0xd412745db8a06 0x124417485e1891e 0x1796281836e8bc7)) (q (w 0xbc2ec85030241 0xf141e080230072 0x126c24882e9091e 0x17a617b824c8bcf) (w 0x17ae0078013011e 0xba424780c50bce 0x5fc24f45e78922 0x17be00780908bdb)))))) (q (q (q (q (q (w 0xa8c2f8c2f5011d 0x17d600780130be7 0xdba2f3c5e70016 0xbd404545f7869e) (w 0x17ee0fc824e8bf3 0x15be24782590add 0x79a2fec2db05a1 0xb6c16645ff85b6)) (q (w 0x180e19783948c03 0x181600780130549 0x92a303c28103cd 0xd424746098072) (w 0x183617b808e8c17 0x502307c0130545 0x14ac1514611817a 0x184e15284908a57))) (q (q (w 0x185615582af03cd 0x5e40bf817508c9 0x18660fd82a48c2f 0x186e04781fb0bd1) (w 0x1dc24982e50922 0x23c05080788c3b 0x185c2ab84968c3f 0x93420881fd0552)) (q (w 0xbdc052849f0936 0x179c04786190922 0x187630e861f0596 0x23c17a82cb0541) (w 0xb9c17484930922 0x1876048861d091e 0x2dc0c94621806a 0xa8c16585f88c47)))) (q (q (q (w 0x12441738493054a 0x1886310848f05d2 0xb3a312c59d0941 0x3431046278452) (w 0x185c312461d8c3a 0xa9c1588411093e 0x179c136849d0546 0x182c1274621854a)) (q (w 0x187431085e28c4b 0x123c30e86248bc7 0x178e2f1849305ce 0x92a310c27b03cd) (w 0x178c30e8625801a 0x18ae30e82cc8c53 0x10441c586170729 0x163c052849f0942))) (q (q (w 0xa6413682f9093a 0x7fc24b85e70c56 0xba424885e30926 0x17fa315c629091e) (w 0x7d4315862d85b2 0x18a424782e90922 0x18a624985e3092a 0x92a315c2f10115)) (q (w 0x18a4173848f0c16 0x34306461d8c3a 0x1642f1c5e30c3a 0x18a6063831a8c3b) (w 0xa7a317c2f10119 0xbdc04646318486 0x18d6197836c8c67 0xcda31bc3c106e1))))) (q (q (q (q (w 0x168c24b832b05f6 0x126c24f84a1069e 0xf041de824d04a2 0x87424c82130bce) (w 0x4404482e9091e 0x187424882e50926 0x18cc12645e78bc6 0x4430585e70c67)) (q (w 0x187424882e9091e 0x442f045e78bc6 0x187424882e90bce 0xd3c1b545e18bc6) (w 0x15b612c856c8bc7 0x13222f3c039049d 0x18a230ec4a905ce 0xb9c2694629865e))) (q (q (w 0xf0431446398966 0x11ac17384668c77 0x104c17384168c7b 0x19060a681768c7f) (w 0x15ac25382e50949 0x191619783708c87 0x191e25d82e90951 0xfd2324c14d0351)) (q (w 0x1142325c3f705d2 0x12ba326c44f05d2 0x74a327c4c105d2 0xb942654651878a) (w 0xb942294653897a 0xb9420b465588a2 0xb942674657882a 0xc3c18346598982)))) (q (q (q (w 0x196e13682a0860f 0xdfa029c2ad00a5 0x9ac16782ad850a 0x197e0d685628cbb) (w 0x15b4330c21d048d 0x115c0f5844f0cc7 0x19960f48455060a 0x199e09781290bb5)) (q (w 0xe1a313c62705a5 0xc841844669829a 0x19ae13282be8643 0x692336c2210599) (w 0x14741e3466f80ee 0xb4c1a181a88ce3 0xd3c19b467380ee 0x79a19bc39d06aa))) (q (q (w 0xcea33ac2b7056a 0x5840d1433b842a 0x7e4152467782b6 0x189631282468cf3) (w 0xf1a33dc1850731 0x19ec226467d8a16 0x95e10b82568cff 0x114a340c14d0701)) (q (w 0xe6c1cf845d04da 0xf1c1cf84608d07 0x1a1e0f582948d0b 0x1a26066818902e9) (w 0xc92345c3a1078d 0x1a3e191868d8026 0xd4c348c0b70662 0x1a560f083050d27))))))) (q (q (q (q (q (q (w 0xc6234bc51b08b5 0x116c2858699865e 0x15602a840a8d37 0xf1a34dc69b08ad) (w 0xbec34d469d873e 0xbec18c469f86fe 0xd4c197810d0696 0xd8c0f0845508b6)) (q (w 0xd8c34c46a1889e 0x1a5e34b84568d47 0xf1c352c5450899 0x1bc0cd46a7829a) (w 0x24c047406f8366 0xa7c00882a08d53 0x1154356c6150d57 0x19c422646af83c2))) (q (q (w 0x116c284845e8d63 0x1ace312825104b6 0x1acc22781eb0d41 0x115c357845108be) (w 0x1a9c35846a18a16 0x1abe1cf850b0d4f 0xa0c35584610caa 0x1a8419e837f070e)) (q (w 0xb6416646a188a6 0x16fc1ca46b18d42 0x112c2a2868a8d67 0x113419786b3029a) (w 0x117c230864d08b6 0xe2414183630d56 0x8741bf8387089e 0x115c35086b1067a)))) (q (q (q (w 0x170e15485c2867b 0xdaa345c0110121 0x5fc1cc46a184a2 0x1ace0d080fc8d63) (w 0xcf622a86950679 0x4c34ac01102e9 0x112c33b83908d6b 0x115422483c7038e)) (q (w 0xb9c35784608d6f 0x8ac1188625089e 0x1ae619e845503ce 0x1aee0b8800f02e5) (w 0xe1c19f815f0d6e 0x113c17386b90706 0x142c118822b0c4a 0xcf40f38461073e))) (q (q (w 0xb34229433f88aa 0x79c11a822b067e 0xe4219fc455067a 0x1ade1bf838702b6) (w 0xcf419f86b9860a 0x7ac148433d88aa 0x1ac63588448867f 0xa9c158867f0815)) (q (w 0x1af6056840a8cff 0x53402d860f02ed 0x142c1e386710d4a 0x113c173867f089a) (w 0x9b434184530c4a 0x19c622b845b065e 0x7641f083e707b5 0xfb4129836a87b7))))) (q (q (q (q (w 0xaa417c840b015a 0x113c326833f054e 0x118433884510c4a 0xd3411582350462) (w 0xcbc285833d04c6 0x2b622b845f08b6 0xaf416b80a10851 0x9a432a86250426)) (q (w 0x11841cf82f904c6 0x9e413d826b08a6 0x1154056833d03ce 0xcfe10982bc8463) (w 0xbec214834b05ae 0xaa420586a30152 0x8c422781eb0522 0x11841a9839f021a))) (q (q (w 0x1954228845b05f2 0x9ec135845304d2 0x2b422a81e704f2 0xcf4131845708be) (w 0x116c285832f0d42 0x2b622b845f069a 0x5da118c0e102e9 0x33c19242918022)) (q (w 0xd2c35982d08ce3 0x79c115823506a2 0x1a3a1a8c30504d6 0x7f4195467f865a) (w 0xc8c293832a8d07 0xaec137833c8a4f 0x1154182852703fe 0x78434946a1815a)))) (q (q (q (w 0x2b422a83050d42 0x2e4198868c8d27 0x9ac1a883810722 0x1154293869308a6) (w 0x2b60568305067a 0x15b419ec2190c49 0x1802346c1e706a3 0xf740ec46018436)) (q (w 0xf760c2840a83b3 0x1a4e17d869b08bd 0x1ac2350c4550d6e 0x1a840f482a500b6) (w 0x115c22d845f065e 0x1aac15382b10816 0x113c0f583188d43 0x117c197850b0d1a))) (q (q (w 0x1adc17d845708b6 0x1a86350845108aa 0x614351c097039d 0x1ac6013808e8d4b) (w 0xaa41c946b380b2 0x1afe15586aa8727 0x25c2e746c18c9a 0x15140a6851c8d87)) (q (w 0x232363c3c70d8b 0x1c4364c08b0012 0x1b3602b808e8d97 0x12c2e246cf806a) (w 0xe0a369c09d0da3 0xd1236ac4610d5e 0x2c04746d7843e 0x1474052804d02ee)))))) (q (q (q (q (q (w 0x1b641c9840a8db3 0x113419786af078e 0x115c22f845b0a16 0x1b54230839f0712) (w 0x16c28e439388a2 0x1b5635f86a08d5f 0x1a6c0f480590549 0x1b541c946db88be)) (q (w 0x16fc0c280548727 0xa0c3554055889a 0x113c0f5869e8dab 0x1a7e22b82d90a4a) (w 0xe4c229845f0d42 0xd8c11d46dd88a2 0x29c1f646df88ae 0x1b7c128825305f2))) (q (q (w 0x1b7e22b81eb08b6 0x113a370c0770a89 0xb3429282130dbe 0x114c35086dd050a) (w 0x1a7a36ec4510726 0x1a8422886dd0506 0xe4e1c9845308be 0x1b541bf82fb0db6)) (q (w 0x14921c9c6a10726 0x1b5632a869f85b2 0x1a841c986c10d7e 0x68434880fc8727) (w 0x149c0fe821f059e 0xe1c1bf81e1050a 0xd1422a86b708aa 0x2b41c98583060a)))) (q (q (q (w 0xe4e0fc829e850b 0x74a348c6c50899 0xaa433d46a182f6 0x113419786d90816) (w 0x1a4433dc45f08b6 0x195433e469188ae 0x1a442308453073e 0xc540af469188a2)) (q (w 0xe4618a839082bf 0xd4a198c3110661 0x2c407843538626 0x6c61d081b081e3) (w 0x322058c0b101e5 0x2cc18040af815e 0x3ce05982fe8193 0x1a22059c0b30605))) (q (q (w 0x7042a842ff80a2 0xc0e0c286168603 0x2d2284c3570a11 0xf3405a43cb8796) (w 0x2d61e780b4879b 0xf4a1e7c3e707c1 0xf941e643d387ce 0x7661ef81d8879b)) (q (w 0x3221ebc3d907ad 0x75c07940c983ae 0x2ce0eb80b281e7 0x3ca064c30d0191) (w 0xc3405940f3861a 0x75e187830a8167 0x79c134826b0d21 0x1142185c455050a))))) (q (q (q (q (w 0xc3622686c50cf6 0x5dc009800b0be5 0x147418686af07b3 0xc3622b844d0d8a) (w 0xb9c22782550679 0x94412e8508867b 0x142c186868487bf 0xcf6229830b067a)) (q (w 0x199410d86930689 0x9b410d8451068a 0x78414280ad067a 0x7f4293430b8616) (w 0xcf60f3826b043e 0x149c1f0c1ff04dd 0x115419e81e10436 0x2b41828345050a))) (q (q (w 0x294205430b8616 0x153c02a8394867b 0x1b1419783c70caa 0x113422d845f0712) (w 0xd74183838706fe 0xea422a81e708ae 0x156185845908a6 0x9f432a86a70701)) (q (w 0x114c1d4805504d2 0x116422b835d060e 0x15622a81e70616 0x1cc225858b0335) (w 0xe7422686c500ee 0xe1c036814308c2 0x79c02a826b0cba 0xc2c22c830708aa)))) (q (q (q (w 0xf96005817680ab 0x3fa1f3c3a9078d 0x153e0d481a50212 0x14461db8511057d) (w 0x9322a8c1af0ac5 0x113c12a803503f6 0xc341e382e70caa 0x115c1ae84530752)) (q (w 0xc3602a830b08b2 0x1b84362854f0a89 0x185e10b86248be7 0x17cc30b864d078d) (w 0x117c1ce826d07be 0x113423086b708b6 0x115402a81e1061a 0x116422b835d060e))) (q (q (w 0x9ec15640558616 0xe0413e8386855b 0xc362cd83c684fb 0x116a1efc223048d) (w 0x116232ec459066e 0x114a1f3c59b07ce 0x193417382690cda 0x16441dc467b889e)) (q (w 0xd3c1ce82d505be 0xcdc230468588c2 0x9f2344c45b08b2 0x1a2417d86918d8e) (w 0x11841ce859b089a 0x19b4229821508b2 0x113422d844f0d0a 0xc2c22c845503ce)))))))) (q (q (q (q (q (q (q (w 0x116c17d83368d13 0x854348833788b2 0xe742cd826b08a6 0x1164226844f08c2) (w 0x11540f386890616 0x94412d85e48d13 0x84c0fe824e8bcb 0x1b1413e8035066e)) (q (w 0x74219bc461089a 0xf1a348c5030b22 0x79c02a8689066e 0x11841ce859b08aa) (w 0x19ea19bc30b08b2 0x93233dc4590d0a 0x15401a81fd0bca 0x1164230834f0b36))) (q (q (w 0xcdc33d845b0616 0x79c185844d08b6 0x44047433788aa 0x161601a85848bcb) (w 0x19ee20585030a3d 0xcc2342c0d702e9 0x35c0bb468981d2 0x1a4e28e826f0d5e)) (q (w 0xe4405e80ff0ced 0x151436286930706 0x78402a830b089a 0xf9a33bc2bb066e) (w 0xe0a1f3c6770616 0x6141cb467784c6 0x1a9e109823c8d27 0xf1c18585f30899)))) (q (q (q (w 0xe742cd83e708a6 0xc2e185845908c2 0x10a40d780750895 0x10a21f3c5a1039e) (w 0x6141f3809700e6 0x17ce1ce830c87cf 0x161235fc2270599 0x1954173844f04aa)) (q (w 0x9b4326458588a6 0xb6c1138255059a 0x1b1e30b864c8d83 0x16436cc1ff0549) (w 0x161436086c704da 0x15602a83370616 0xc2e2268591076d 0xc2a19bc04d00cd))) (q (q (w 0xe9416f846105aa 0x11741c582d908a6 0x15422a81e708c2 0xd641b5430b88be) (w 0x16160dc83b686d7 0xe2c360c3a505ae 0x15c04546c788be 0x151428e80710db7)) (q (w 0x1b1c21483c7089a 0x116c1d2844f06b2 0x15422e8461089a 0xe2c360844c8d8f) (w 0x23236ec45f0d83 0x151436fc071006a 0x10c03f46e3889a 0x7440c281ab0816))))) (q (q (q (q (w 0x1c422546e583a6 0x1b960e886e5035e 0xc040bc83370b7d 0x102c02186df0896) (w 0x118422686e50136 0x1b8c17c825b07da 0x96c28186dd0852 0x11540f382f90d8e)) (q (w 0x1174230845b0616 0xcf2021c45f00aa 0x29c28181d5030a 0x10c04980a10b22) (w 0x10e22d845f089a 0xcde054867b0899 0xd2c19ec10d06a5 0xf1a363c3450cf7))) (q (q (w 0x1b7e22786dd86b2 0xf1a371c1850b39 0x1b8c23046e5874a 0x102c153845f089a) (w 0x11540f38043056a 0x155a021c05508ba 0x1b8436d46e3830a 0x75236dc44d0a3a)) (q (w 0x140c0c280a10b22 0x2942058093089a 0x1b6e22d86db014e 0x117a370c38b0a35) (w 0x1b6e02184530db6 0x11841cd86df08b5 0x149c17e84568dbf 0x90c22c81d70cba)))) (q (q (q (w 0xb3429282130cbb 0x74a373c45d08aa 0x4412746e982f2 0xd4376c60d0dd7) (w 0x87432e46ef8596 0x197622e84550426 0x1b9c32e86ef05a1 0x117436d84610dbe)) (q (w 0x114c18582f900aa 0x99c355465d8086 0x1b9e36e845a8dbf 0x1bc602a845d0736) (w 0x1bce1cd85250619 0xc3237ac2cb0c49 0x1bcc37a82d1043a 0x197417b86f1089e))) (q (q (w 0x117418584610736 0x1b6c021845300aa 0x1bc61d383c68cbb 0xb3c22683e708c1) (w 0x197413c82b50816 0x79c02184530db6 0x10e22f830b08aa 0x23a1f3c0a50ab9)) (q (w 0x197601a855d80b2 0x197405086c10851 0x1954173844f08c2 0x614289465588a6) (w 0x16441a783b48cbb 0xb3c36a807308b2 0x1934230844d077a 0xbe4377808c8d83)))))) (q (q (q (q (q (w 0x1bd434546d5806a 0xd436a82f7049a 0x116c326838b0d82 0x117432a86df08c2) (w 0x1b062d9808e8cab 0x193401a82f305ea 0x15402186550556 0x117c185845503ce)) (q (w 0xd7c10a823a8087 0x61404d81d28477 0x195610e86c68617 0xcde0558093066d) (w 0x30a363c00d0549 0x13c15046d588aa 0x1b7e13182bc8db7 0xa7a377c0ed0b05))) (q (q (w 0xc141a2429f84e6 0x1bde0fb85148de7 0x1b6237cc0270119 0x9b435546fb80ba) (w 0x1ae40ee82848dfb 0xe2c1d9428588aa 0xb4401186a68dff 0xd4a353c0770122)) (q (w 0xd2c056810d03b6 0xcaa056c3050de6 0x7dc344470183ee 0x7de195832502ea) (w 0x1a9a344c1ff0545 0x55c0a846a78776 0x79a0a8c1a9034e 0x60c18041f583ea)))) (q (q (q (w 0xda41ca47038272 0xa1410986de86d3 0x1a442264285815a 0x10a42c886a48d23) (w 0x113404c86908d4b 0x1af2348c3ed0852 0x1af622686910d4a 0xdbc28a834f08b1)) (q (w 0x814284850308ae 0x154128825f0416 0x1af619b86bc8a13 0x115405682c50d71) (w 0xf741538398815b 0x82c17c42c5856e 0x142417c43dd841a 0x1bdc22b832f058a))) (q (q (w 0x1541dd845f07ba 0xe7422c844d08b6 0x1b9c230839b08ba 0x16fc028806a858b) (w 0x9c02043dd82f2 0x5c1ee81cd025e 0x15435286910816 0xb742c882ed05d6)) (q (w 0x117c1628017889a 0xe6c22e839f08a6 0xb1622d84610dce 0xb1422d86bd08bd) (w 0xf7635e82f8858b 0x5c2284c22105a1 0x1cc36445bf829a 0xd2c11a833c8d23))))) (q (q (q (q (w 0x164344433d868a 0x1b7e02c82a28d7b 0x5dc0ba815502a5 0x1b9e02b80d702a7) (w 0x141a37bc05d0d11 0x10a283c281045e 0x1a3a382c1dd03c2 0xd3c1b54707860a)) (q (w 0xf6e1ed80c886d7 0x5c2342c0510d09 0x8bc0f3470981ae 0x1c360a681a48e17) (w 0x1aea387c26f06fd 0xf3c1e54711829a 0x27c04643cf8166 0x7e41914713805e))) (q (q (w 0x43608680fc8e2b 0xa7a28cc1fb0a31 0x189214fc1dd03da 0x1bd41684717843a) (w 0xf22292c21d0a4a 0x24237ac1370272 0x17cc22c4719806a 0x1c6e0f8824c8be7)) (q (w 0x91a38ec299048d 0x1340b9471f8432 0x188611486208e43 0xe7c1e382850a15) (w 0x50c1bd428588c2 0x1c9606b86828e47 0x1c9e06b81fd0651 0x1ca60fe80350499)))) (q (q (q (w 0x149a395c27904e5 0xa4a396c323041a 0x994297472f84ca 0xa1614283de8a5f) (w 0x117410c859b0dc9 0x92c10380550086 0x113c382856d0a92 0x114c0158455058a)) (q (w 0x1154382856d05f2 0x1cc6162844f0156 0x152412b82070085 0x15b417c87310056) (w 0x113c05584550e0a 0x7bc33e40ab858a 0xb14227854904af 0xb14227802b073e))) (q (q (w 0xb7422982e10086 0x91a055c4610156 0x8642cd433f867e 0x15b430a858d0ad2) (w 0x1154162844f0e0a 0x91c10c81d68cfb 0xdcc29781db0a4e 0x19d4349840a8a5f)) (q (w 0x1a5c33e84510a5e 0x113c382856d054e 0xe2c2268455058a 0x15b419f452f88be) (w 0x1154162844f0e0a 0x142c0f78453073e 0xa7c22882650d3a 0xbe416a82e10086))))))) (q (q (q (q (q (q (w 0x1c142b683730a5e 0x114c22a82c5089e 0xadc185840a853f 0xa1219fc05508be) (w 0xcfc17c82d503b6 0xfb422685db08a6 0x118414f845d00aa 0x1154382856d0156)) (q (w 0x15412b82c5089e 0xb14227829f08ba 0xcdc2308453073e 0x17ca055c45f08b6) (w 0x15b405582dd0a4a 0x1154162844f0e0a 0xb5c1db40ab88c2 0x16441cd842908a6))) (q (q (w 0x117c1c580ab089a 0x7bc184425788c2 0xb6c123833d0086 0x95c1868525043a) (w 0x1c142b683730736 0x118422a82c5089e 0xbec332869a8087 0x102a056c0ad0caa)) (q (w 0x15405582b70d4a 0x117c226804308ba 0x15b417183dc83df 0x1154162844f0e0a) (w 0x10c22e805503b6 0x7bc055845f08b6 0x7b60f685008157 0x1c142b680ad0a49)))) (q (q (q (w 0x114422f81db08aa 0x1540f780ab03da 0xb14227804308ba 0xbc400b40ab861a) (w 0xe7c22c84530a4a 0x116c22f80ab073a 0x1c142b6804308ba 0x118422a82c5089e)) (q (w 0x10e10982c0802f 0xc6a055c04d011d 0x39419840ad85f6 0x8b400f41ed841a) (w 0x8b6182852683df 0x3ec09580d5060d 0x95e02c8090848f 0x23a142c3a908dd))) (q (q (w 0xd24237429f8096 0x11aa162c34d069e 0xe841cf846300ee 0xc3615882a285c7) (w 0x11a419bc2e90db9 0x34233851d061a 0x12c04780350066 0x1a9a19fc47108ca)) (q (w 0x118c235808b05e2 0x1b741d0839f05c6 0x11dc238851d04a6 0x119c17483ef08ca) (w 0x2401a8033004e 0x1166019844887bb 0xfba292c18508e9 0xcfc013840d0616))))) (q (q (q (q (w 0x11d423b808705c6 0x11942388133038a 0x342fc82a2867f 0x11a419f852f8012) (w 0x3ec0d4433f87ba 0xcfe19f845887bb 0xcda22cc00f0255 0x152423b846705c6)) (q (w 0x442388469067e 0x119a19bc3ef00b2 0x17ce1098215049e 0xb042fcc2d708ed) (w 0x10ac235846f0be6 0x4b4038807701f6 0xf14232851d0a7e 0x3c0088337077e))) (q (q (w 0x14b219bc06d067e 0x18640fd82a304f2 0xfbc19b854a8be7 0x1c42314337867e) (w 0x17da332c5510856 0x1642f945f786aa 0x1dc2a884628cfb 0xcdc238813b08ee)) (q (w 0x4ec0e8469388ca 0x10c16246978372 0xee41a7846f01f6 0x6e403c86970a3a) (w 0xb8c036807b0bf2 0x119419b847108ee 0x11dc332869308d6 0x119419b84710276)))) (q (q (q (w 0x18f433e857080f7 0xcfc236869300f6 0xb1604d846480f7 0x23c162804b0819) (w 0xcfc19b807b0126 0x61409d81d480f7 0x11c41f7842b0372 0x29c050847708ea)) (q (w 0x24c048804b081a 0x119419f807b011a 0xb8e1ce85b0858b 0x79a19bc13303a1) (w 0x6a2170c2e105be 0xca219fc1a702ae 0x9e41bf43b98016 0xa409542838506))) (q (q (w 0x16c607d81a68ae3 0x4b22fcc27904dd 0x2322ddc12b0b76 0x19f603886658142) (w 0x88a349c0390499 0x8ac10f4697844e 0x30a34dc34b068e 0xc1433d46a588da)) (q (w 0x34151467b8de6 0x2c09346a7811e 0x45400f46dd8252 0x73a00fc07d00fe) (w 0x39c00c407d878a 0x3bc19c406380c6 0x79c14082ce80ff 0x45600782a281cf)))))) (q (q (q (q (q (w 0xdc20b5c16b0655 0x642140c329065a 0x1c8c0bb419182f6 0x1c8e0bd81ce8de7) (w 0x55c0df4731878a 0x1cce0d6873082af 0x1c2a39ac72b0545 0x81416982d104f6)) (q (w 0xdfc0ad814e8e17 0x1a5c1264737870e 0x93239cc5e70d2f 0x56c1c3452b8a56) (w 0x39a0adc26d06fe 0x4ec2a840e78c4e 0x1cf606981748e77 0x73a39fc0570121))) (q (q (w 0x11f23a0c3c50b7a 0x1d0e0d581af034a 0x16e23a2c3c50d41 0x25c39945b9878a) (w 0x197e04c865e8e67 0x9e415147478262 0x144a3a4c1fb0c32 0x26c328474b8136)) (q (w 0xf140e846518262 0x1d3e02c808a8e9b 0x4361a5810d0689 0x92a3a8c1f90655) (w 0xc7a385c24f0e16 0x4cc350475385f6 0xc4438a84d68eab 0x14ac33c4757861e)))) (q (q (q (w 0xc72295c1f90bf6 0x94090431d818e 0x19e600581528bf7 0x2c3acc00d0655) (w 0x1d76099811e8eb7 0xa3a3afc0110655 0x15c0ba4761828a 0x1d9613d82708ec7)) (q (w 0x17841fc81910cad 0xb9404980a7014a 0x1d1604d87448323 0x190c3a286d1082d) (w 0xa7a3a2c19105ca 0x1242dc4767805e 0x1d141fc87670cae 0x6460c882e50c86))) (q (q (w 0x6460c881330cb1 0x124a2dbc0490b6d 0x190a0c8c2e50322 0x9441e0828103fa) (w 0xb9412d83f9026a 0x31c32986430cb2 0x190c3948191018a 0x6460c880c70ca6)) (q (w 0x17aa140c13103a1 0x6442358763006a 0xfe20c8c2e50c86 0xe2c26a45b98a1a) (w 0x1b3c32145eb89a2 0x190c368818e8ca7 0x1782329c6530322 0x194c04980a70b72))))) (q (q (q (q (w 0xb941e2819102f2 0x16e604c873a8323 0x195a329c17d0601 0x4ec26983c50616) (w 0xb9412d83f90bc2 0x23c02586430cb2 0x6442b582e50566 0xb94159808f0b66)) (q (w 0x64632181910ad6 0xb941e285a109a9 0xc2e1e285a08567 0x6840bb456b82f6) (w 0x134a367c12d0cb3 0x24c17282b3030a 0x178417280a1086a 0x6460c880a50cae))) (q (q (w 0xdda159c3c50a3d 0x8ac1a5451f85fa 0x94c290422b868e 0x94c1b8452186b2) (w 0x14742be84648e8b 0x15f610d85fc8a3b 0x87a2fec0710115 0x684115834b0596)) (q (w 0xd2e26e80c2843f 0x23a3b3c4810185 0x1dae02587698066 0x1db61e283bf0581) (w 0x9ca3b7c26506f1 0x17da163c2c704f6 0xb5c171477184a6 0x3d406147738372)))) (q (q (q (w 0x1dde24a80c28eeb 0x57a3bcc05102ed 0x12740afc38104fa 0x1df6019812a8ef7) (w 0xcc3bfc0a5053d 0xe2c28f47818a3a 0xcc048451f893a 0x11e4320851e8f07)) (q (w 0x127228fc44d0392 0xde61df864106f2 0x147e1df80330a3d 0x124436d8061011d) (w 0x1274249826304ca 0x134320807706f2 0x1e16052808e80c3 0x127c3bc81430a3e))) (q (q (w 0x147e24b8781009a 0xe2c24e816d02bd 0x6340aa815e8ef3 0xc1c1c5849d0ef2) (w 0x1de628f80dd0666 0xc7e1e181eb063d 0x18123c3c3bf06e9 0xc7c248878704c6)) (q (w 0x1dec062849705fa 0x1de428f878102da 0x171218fc333060e 0x13418f848f014a) (w 0x63218fc49f0f02 0x147e06e815502da 0x1de606b80d50a39 0x14f423c477b863e))))))))) (q (q (q (q (q (q (q (q (w 0x19040eb87588f03 0xc7e18f877b0666 0xc7c3acc0330a39 0xcc226431f88f2) (w 0x1d6218fc31f0392 0x29414f831f009a 0x5dc0a18060853f 0x190424e838b0122)) (q (w 0x127c22681c908f2 0x10c08b40618a3a 0x10bc16b83c5077e 0x1b403b80710926) (w 0x1840b681a90346 0x6240c3877701f2 0x147422681c908f2 0x184a021c29f0932))) (q (q (w 0x124c006826304ca 0x190424e807706f2 0x22a030c1770286 0xe2c0308117814a) (w 0x2c24f8641093a 0x72423c851d0086 0xc141954043889a 0x125c0f5849080c3)) (q (w 0x726182832482db 0x1ddc0e3818708c9 0x3dc070831f88f2 0xde6096812b01f6) (w 0x126c1a3832f0159 0xf0c0c387770226 0x374062829f0932 0x10c0918779092e)))) (q (q (q (w 0x5740d184788c27 0x184c232818d038e 0x127c06e80430246 0x3dc18f418d8a3e) (w 0x634094431f81f6 0x12641bc80dd063e 0x10c0198043053e 0x5740d140438096)) (q (w 0x38406e8126831b 0x28e05186b0853f 0x128218fc0330259 0x3dc2dd40438086) (w 0x174c0d340f7825a 0x12c08b437981ea 0x6360aa818c822f 0x10c0e1807b022d))) (q (q (w 0x38406e812480f7 0x174e068812c824b 0x1182309c03300f6 0x11403282a70b3a) (w 0x117422f81790e0a 0x21c000800b0c82 0x1ec026818700cb 0x71408b854500e2)) (q (w 0x1343c286130086 0xcc2e9461380f6 0x13401987848ef7 0x1e123c3c1c50daa) (w 0x3d4032807b009a 0x1e1c02681c500e2 0x1ec0c381890c26 0x1df2032c043022e))))) (q (q (q (q (w 0x1942a2878981a2 0x61c0c48787020e 0x10e309804300f6 0x1961e283bf057d) (w 0x5da03dc5450f01 0x64c068818782aa 0x1ea0c4c04300f6 0x184e07080dd0efa)) (q (w 0x11920c4c05b0312 0x1df629f8479038e 0x3261e483e30191 0x15720c4c1890ef9) (w 0x4c39a477d8066 0x34436747818c0a 0xb4c31382208f0f 0x1e3602c87828f17))) (q (q (w 0x1e3e24c81c308dd 0x126c1b5c25306d5 0x3440bb47918942 0x214021818f0f27) (w 0x63e0c4878d0342 0xa8c00a820f00c5 0x63e0c7877c80c7 0xcc092818d0315)) (q (w 0x1dec0218189031e 0x21c0d3418b831e 0x1ddc0e286d4831f 0x3740c681928dab) (w 0x6fa3bdc0430312 0x5540508193016e 0x22c28e804302ee 0x62402d8177033e)))) (q (q (q (w 0x1b1a0cfc18b0a3a 0x63a0dfc00d0e6a 0x63e0c4877b033e 0x63c0458077037d) (w 0x147402d877b0c82 0x12620c7c1890316 0x123c10f858f0f22 0x1c140e283f3092e)) (q (w 0x7ec0bb807704e6 0x16c32081ff0612 0xbd4150419f8a3a 0x15340538063033e) (w 0x16c0c4818f011e 0x18e3bd818b0a3a 0x15340d0860502ed 0x63e02d82a5001a))) (q (q (w 0x18520cfc0430325 0x2dc05d80ff0afa 0x5dc1398155033e 0xa8c00582790c82) (w 0x63c02d8091001a 0x6240c5851d00c6 0x63c0d083d8831f 0x62428e805b00c6)) (q (w 0x175c25840638316 0x101c1c584028313 0x63e15383968317 0x82032c26500c9) (w 0x67e01e80410466 0x23210fc3c306e1 0x147403882798066 0x9e613c851c87b3)))))) (q (q (q (q (q (w 0x1a922c7c0fb0d35 0x10ba2ebc7770386 0x1db2302c42b0386 0x128234dc21500da) (w 0x123c34d870585ae 0xccc04780110e72 0xb140e180770926 0x3c047469b8a3a)) (q (w 0x1a6c3c785310e6b 0xf6428e80330c0a 0xe2433b427984f2 0x19de06a812a87b3) (w 0x97c0f3469b8eb6 0x2422c425d84ba 0x11661ad837084bf 0x1db605b8101053d))) (q (q (w 0x1dee1b281330c69 0xcc23bec075059d 0xdb2106c0e9041a 0x874125478f826a) (w 0x96c018824a8f23 0x122c154840e8f2b 0x11d4154840c8f2f 0x1e6e10583308f33)) (q (w 0x520e3c1c70589 0x1e76019805701a2 0x1e7e047800b02e9 0x1e8607280df0255) (w 0x1e8e23481c30921 0x150a3d2c361078d 0xa2c0c8454386c2 0x17e614d85f88323)))) (q (q (q (w 0x28a397c2e50e5d 0x1743c940a38096 0x1be1cf806e8f4f 0x1fa3a2c3590e89) (w 0x165c35b407f8756 0x1bfe1d186fe8d6f 0x1d723aac1c30ea9 0x24363475d838a)) (q (w 0xb0e17282c28d8f 0x1a82172c2e50579 0xd542f146a18386 0x1ea60e285388bc7) (w 0x1ce203fc36100fd 0xb2411147398072 0x9f41c883808f57 0x1e5610e87948f5b))) (q (q (w 0x1c2a3d7c3570d31 0x344095470b843a 0x6543c4807a8f63 0xc4c36b4789838e) (w 0x13aa3d9c30f03c6 0xcc23dac4b503d6 0x5d23dbc3250e02 0xf1434347b98012)) (q (w 0x13ac19784fe8d0f 0x1ef607e83468f77 0x87e3c4812f043d 0x1d8a29ec1c10a79) (w 0x8742dd47bf81a2 0x1604050807901a2 0xe43048057011e 0x6541f98253091e))))) (q (q (q (q (w 0x94429e81c70382 0xb405386cc8f83 0x1f0629e81c70f82 0x152a161c2650585) (w 0xdc2d947c3805a 0xd1c11583528f8b 0x139c19784fa8f8f 0x138c19784f08f93)) (q (w 0x87e3e0821e8f97 0x5be068805702dd 0x127a3e6c4df0185 0x191424b47cf8382) (w 0x71c0e083c30e7a 0x1f0429e8789025e 0x34c24b46458f9e 0x87c0aa832f02ee))) (q (q (w 0x191402180e10326 0x14f43c481c70382 0xe2c263421f8f9e 0x15c10f453d8986) (w 0x7060e0849b038e 0x57a0e3c06302e5 0xaa4343421f829a 0x1e261a7836c8c8b)) (q (w 0x137c26e838b09c1 0x30a3e7c0c30f83 0x51c06147d1861e 0x13e41c584f48fa7) (w 0x1f5e01b812a8fab 0x1b723ccc79908d1 0x9b41bf47d981f6 0x69c0dd87d28fb7)))) (q (q (q (w 0xa409641a98352 0x1f7e0a681a28fbb 0x3c06687d302e5 0x1f8e00683288fc3) (w 0x181a3f2c0370259 0x181e15082a5040e 0x1ee2397c2a90e5d 0x7c412447b98016)) (q (w 0x1d1609a87448493 0xd1a3f3c34d06d9 0x16723f4c7c70226 0x34c0b847eb8552) (w 0x5d406787d28fdb 0xf641db47ef82e6 0x16c39e43d9857e 0x1fce1cd83768fe3))) (q (q (w 0x1fd60c6829f0fa1 0xcac07480110fdd 0x1e3a3fbc0cf064a 0x195a3c7c32f069e) (w 0x159c283827b0726 0x141e39484190ada 0x108c20f83c10f1d 0xe4017840b07d2)) (q (w 0x18bc20e84250836 0x189428382c9043a 0xbac28c86568593 0x1cd409542c98592) (w 0x4bc09a840b0072 0xfa4211832f0c6e 0x94412d82ef083e 0xb26283841b0592))))))) (q (q (q (q (q (q (w 0x106416d82d903e9 0x104c17484150c7e 0xb6c30a86df0592 0xba420a84190c7e) (w 0x30a164c2c90826 0x7040ce45078952 0xd941b084e28c5f 0x150e0e085428c6f)) (q (w 0x59a32bc14502d1 0x135c06141678382 0x189c30382ce8e6b 0x824280460784da) (w 0x3e43ef4209840a 0x1fe606385b68f1f 0xf241f180b30635 0x1ff63f081748ff7))) (q (q (w 0x6640cd801d01e1 0x140c24d401d8382 0xd8425640f18bbe 0xd3c03f45df86ce) (w 0x7ac1b1823e80ff 0x188e05e86228fff 0xe5235dc15f0d75 0xf8c1e48801871e)) (q (w 0xe52059c3730166 0x111c25c80b30a7a 0x1aea059c4c7098a 0xe3c1e746bb829a) (w 0x1f6423e43cf8716 0x1efa401c4c70742 0xebc1ca48058086 0x1fa436e43af839a)))) (q (q (q (w 0x6bc23e880781f6 0x11f407d87e89013 0x1e12401c3a11006 0x61420a804d0f72) (w 0x13140e681790ae6 0x74c04986ca9017 0x6e421981af08fa 0x1ac1158674901b)) (q (w 0x5d43fe800501f2 0x61420a80a900a2 0x10cc40681790ae6 0x131c0d781b908fa) (w 0x12fc17d84bb1016 0x5e43df40a9898a 0x2cc3fec5730ceb 0x4dc09c813308a2))) (q (q (w 0x2a426084c5065e 0x2ce40184c68153 0x14f2054c0a90921 0x1242401c3890d02) (w 0x11f44038451038a 0xbec25f80a90382 0x66c036855e8153 0x24c1c483810286)) (q (w 0x66e0d78551076a 0x157e16a82a705f1 0x155a405c22505c5 0x2d440581d90402) (w 0x12e4251838f071a 0x11f40d78395088e 0x172c12640b5865e 0xb42d641d98056))))) (q (q (q (q (w 0xf1c0ec8643014e 0xe741ae8251016a 0x1ff4263832f0bc6 0x4ec09b813907ee) (w 0xcbc1ae836d025e 0x2d6263834f098a 0x131405a877b08a1 0x124405484c7069e)) (q (w 0x1dc13740b58982 0x5843d641d9834a 0x534334827d03b2 0x70423e87a30d02) (w 0xbf426180b503b3 0x2c2054c2fb0152 0x14420a401b8036 0x15cc0c2873d0163))) (q (q (w 0x2a425e830102f2 0x1f1a05ac47d098a 0xf2408280fd81fa 0x2d418087030302) (w 0xbec22384b908fa 0x2a407983e3097e 0x1fba05ac4c50982 0x10541e4810500a2)) (q (w 0x60c2b981850302 0x111c25d84b902f2 0x2a407983e3097a 0x6c0904201898a) (w 0x3643db80c5023a 0x7340da81b70792 0x201c228835b0402 0x111c25c80b5032a)))) (q (q (q (w 0xf5c25f84bd05f6 0x130405480f307c6 0x3b405e87c68037 0xe040a18199029e) (w 0x2f63428414816b 0x1304403813308a1 0x6c41b484c081b3 0x4dc37a83cf0302)) (q (w 0x111c25c84c10e06 0x3cc1f1801b098a 0x36423e40f38152 0x6c25f82fb01e6) (w 0x9dc1c583da8037 0xed41b68203044a 0xd541a785f705c6 0xe3c06440d9873a))) (q (q (w 0x4dc09c83b50716 0xdb2064c39d069e 0xbec1aa834f0cfe 0x48606a868281e7) (w 0x2a425c84a301b1 0x36600d84c5035e 0x130406c80c90989 0x6c05484470972)) (q (w 0xed206cc47d035e 0xbec0e685731006 0xd3c06c84c5073a 0x2dc3fb41958036) (w 0x6520d8c0d30f6e 0x111c25c84c10192 0x32600d84c50152 0x13020cac25f0e79)))))) (q (q (q (q (q (w 0x2a400d84bd01e6 0x3ce016867c8037 0x4cc09d845107ee 0x3640dc84330982) (w 0x65200dc0c90036 0x34c3db80e501d2 0x6c26340c98ab6 0xc943d087b68037)) (q (w 0x6d634a832a81b3 0x114200dc01b0921 0x12443d181c50362 0x2a425e82fb0976) (w 0x6e00d81c108fa 0x5da054c0710e25 0xc6c0a180c500ae 0xd1c076801b0332))) (q (q (w 0x32425e832f06ae 0x11f40598809098a 0xcbc1ab87e7100e 0x2ce26280c9097a) (w 0xd5c0598789097d 0x131406484bd065e 0x14f2059c4c70922 0x2d623e8389016a)) (q (w 0x69a0ccc8090399 0x10cc19c80ed00e2 0x7340d8c1ab0372 0xd3c0dbc30108fa) (w 0x66425f839d06aa 0x2cc2b984c70036 0x2c40ba40b38922 0x3140e68179030a)))) (q (q (q (w 0xd1c076811d0333 0x476262835b069a 0x10541da819b0a79 0x5941d081cd030a) (w 0x1c8208ec11d098a 0x130c1cd83770286 0x47423e88030d76 0x7340bc8185082a)) (q (w 0x47626284510036 0x1c40cdc0a10d91 0x11f4101c4330403 0x4740d782258372) (w 0x89208ec0b30922 0x4742b981cd0602 0xed208ec491097e 0x200c0d8834f073a))) (q (q (w 0x131400d807f08fa 0x12441ad839d069e 0x1fe08e80b308a2 0x124400d8573036d) (w 0xe74059845106b6 0x131c03f811d069e 0x2ce31484bc80ff 0x73208ec0370a61)) (q (w 0x50c0b881b182f2 0x13140b8c53d06ee 0xeec00d84c7035e 0x130c1ab84bd01a6) (w 0xc14069811d08fa 0xd5c1ac84bd094a 0x5c42614225897e 0xe8400d830501a6))))) (q (q (q (q (w 0x12920b8c4c7035e 0x7a412882390d26 0x12f4197869906e2 0xe841e381710473) (w 0x5c626384c50036 0x190c13181430ce5 0x14f408e837506ee 0x6c18280d30986)) (q (w 0x19040448530823b 0x53418d83dd018a 0x47425e8309065e 0x476262801b078e) (w 0x1b7408787f50e21 0x4741cd84c30fbe 0x131c0b8847d01f6 0x47622884bf044a))) (q (q (w 0x5141bb853d0989 0x5c626183bb0036 0x68c112c1ab0399 0x68e29e83770286) (w 0x11f407d84c50ae6 0x11a4248801b02e2 0x12f418284c30776 0x114425f807f06ae)) (q (w 0x5c6248807f023a 0xe84261853d0b51 0x15cc1804277898e 0x10ca19cc4c70922) (w 0x68c261436980ea 0x6e410141a38036 0x68c18282388407 0x131407d801b078e)))) (q (q (q (w 0x12f419783ae8347 0x68c1cd84c3060a 0xce423e84c50ae6 0x5c403f8491098e) (w 0x1fc2488451023a 0x2c40b9411d897e 0x734058c179030a 0x130c29e83770286)) (q (w 0x131c0d784c50036 0xcbc0cc831a82e3 0x6bc0b88305097a 0xd6c26284c70036) (w 0x7340bc870882e3 0xc2429e83770286 0x80c262801b0986 0x16fa0ccc4c708fa))) (q (q (w 0xcbc18d80c50362 0x80c0cc8305097a 0x6c262817108fa 0x1d0a0b8c4c706b6) (w 0x1c420ccc1b906d2 0x5340cc81cd02f2 0xe8426184b708fa 0x131c0b8839b073e)) (q (w 0x11f410181cc82e3 0x1314263801b04ee 0x66418280b28333 0xd6c00d84c50ae6) (w 0x124403f817108d2 0x6da059c4bf023a 0xe741a783550036 0x15cc0c280bc823b)))))))) (q (q (q (q (q (q (q (w 0x1244262811d02f2 0x1fc0598333060e 0xc433b407f898e 0xd5c1ac84bd094a) (w 0x114409d83f7025e 0xc6248807f0266 0x131400d827708d1 0x2f61ca84c48167)) (q (w 0x32425e832f0cea 0x4cc228853d0166 0x47624884c500fe 0x24c036802d0119) (w 0x6741a686ee82e3 0x73c05a8171076a 0x11f40d783a108a2 0xe8405a4171898e))) (q (q (w 0x2d6263847d035e 0x1144064857302e1 0x1fc09d83f70266 0x11f408e8491098a) (w 0x2be057831a82e3 0xf340a183d50039 0xe841c4838f0702 0xf4c19780ae803b)) (q (w 0x6660c080af8796 0x12e40b2801d017a 0x4e409b801b088e 0x12440d7807f0266) (w 0xcbc018811d098e 0x2d41ca401d898a 0x12f4197801d0ae6 0x11f426284bf02e2)))) (q (q (q (w 0x34c2b8401d8922 0x131401880ae816b 0x1fc09b81330272 0x12e4223801b0922) (w 0x664262832f1002 0x12e40b280b5097a 0x4dc097801b088e 0xfdc09984510272)) (q (w 0xc4262807f0276 0x15c2057c4c70922 0x6c05ac31b018a 0x4cc228812f065e) (w 0xc1425e813b07ee 0x2bc00e84bf0166 0x1fc262803108fa 0xb4094401d8922))) (q (q (w 0x1144097801d01f6 0x1fc09d83f70266 0x114200ec4bf0922 0x4bc24881330d36) (w 0xcbc05a402d80fe 0x4bc00d802d097a 0x4ec1fb813308a2 0x741aa849100fe)) (q (w 0x3542b8402d898a 0x4bc01683070063 0x4ec1fb813308a2 0x74199849100fe) (w 0xb601b87b0803b 0x1e8a00ec01d0981 0x190203fc01d0162 0x70423e805701a2))))) (q (q (q (q (w 0x740e284510f46 0x1e8c0198588815f 0x11440e0847d01f6 0x201a058c01d038a) (w 0x11f405780b10612 0x740e284510382 0x2c602b8640815f 0x11f40ec830701a6)) (q (w 0x71422887a30382 0x2c32040b3803a 0x50c03f8602816b 0x14f406487f3097a) (w 0x131405984c303ae 0x1e8c22880af0982 0x124400e801b038a 0x76019873e8037))) (q (q (w 0x131a03fc0430c45 0x7040e7401b8036 0xf1a059c1af015f 0x9f413740bd8382) (w 0x95430b411d870e 0x4e609d8562826f 0x15420b8c35906dd 0x46c0b341998266)) (q (w 0x59e0e087a48237 0xd220cec2510bed 0x1bc20d1c1070226 0x3a433841b18382) (w 0x7660c28558836f 0x80e220838b0889 0x8e62a0859909c5 0x133213bc17d039d)))) (q (q (q (w 0x10aa13ec39d073e 0xe6c268433982fa 0x4c609885c88693 0xf621a6c7cf072d) (w 0x80c1cb4369873e 0xdbe2d0844286db 0xd221b8c0370ced 0xe6c2774349873e)) (q (w 0x6e42184375873a 0xe360f5850e870f 0x12ba1c7c0fb0fb9 0x13f21d7c35f06aa) (w 0xd261a484d5074a 0xf261b383650955 0x10321e5c39d08ed 0x10421e6c5bd0a4a))) (q (q (w 0x102a1e7c5bd0bda 0x4aa1e9c411038a 0x17421eac13f0196 0x5f429c43d786ca) (w 0x129c1d484ac87b3 0xd9c1ad84ae87b7 0x10fc0dc84f887c7 0xc760f5831c87ef)) (q (w 0x1352223c3bb0edd 0xe7c23b44a38742 0x73c29c83f6894b 0x13e41d08486896f) (w 0x128e1d684a28973 0xc1a25dc1c5078d 0xe7427644bd81ae 0xea427944bf89f2)))))) (q (q (q (q (q (w 0x133a13ec27d09aa 0x133a287c4ed0752 0x110a292c4f9073e 0x5f43e643398672) (w 0x7140e845398d4a 0x150608380c28a7b 0x12b21d1c3a309e5 0x134a2a8c47b0756)) (q (w 0x132a2b8c4f10752 0x12122b9c4e30752 0xe7424645998742 0x128c2b245a98756) (w 0x1d9c1d085788947 0xe9c1d084fc8acb 0x12341cd84888b7f 0xe7c1fc45bf8b7e))) (q (q (w 0x172e1cf84ca8b93 0x12222e4c5c9080d 0x13421d2c3a5075a 0xe961d2847f074e) (w 0x13922e8c4db0185 0x88c12445e383d6 0x16662d485988493 0x121a2f6c21d0219)) (q (w 0x190230bc4ed0756 0xe8c27e46298012 0x1664279437586ea 0xeac27143a38b52) (w 0x1cb415145a98906 0x932334c1f90eae 0x3c3db46718f36 0xc5e18b86688ce7)))) (q (q (q (w 0xa8a191c3110645 0x7e4296466983f2 0x19de183821e8ceb 0x394192467f8f1e) (w 0xe6c2bc4683819e 0x1a6621c80c28d2b 0x1ac2352c0d70ec5 0xdf419346b180ae)) (q (w 0x1bbe13686c6864f 0x8a43d546f180f2 0x71e02d81c68453 0x1ba078c11901e1) (w 0xba43ff406f8382 0x8ee173823a8deb 0xe32286c1c50a19 0xeac0b3438d86c6))) (q (q (w 0x4c60e2813082cf 0xc721ebc1cb07ad 0x72c1ec431d86c6 0x47e1b3811e8397) (w 0x18d21ecc1c10cad 0x784284463586ae 0x9c63c5827104f6 0x1532284c0770d91)) (q (w 0x1dc3c046578f72 0x16c3cf470380b6 0x120c0f5847a8e13 0x4d609a87708e27) (w 0x11f2390c34f0c69 0x94c37a447d8f2e 0x1eec1c587c88deb 0x13941b184ae8e87))))) (q (q (q (q (w 0xe2c21244e58a0a 0x1d9e1cd84fe8a0b 0x1cd23b7c0630f7d 0x17443e78395065e) (w 0x9b430086ac8ba3 0xc5c06f86728d5b 0x5da18bc7150ea2 0x12aa106c20d064e)) (q (w 0x18c384432786be 0x13dc1ab84e88ce7 0x1c260c287a889d3 0x1dc624d81c508b5) (w 0x124a3c0c3a90925 0x133a3c4c479075a 0x17323c5c487075a 0x5b424745cd82f2))) (q (q (w 0xc9e19384e28f1f 0x1c4e3da83a10e25 0xc9c1ae83630959 0x1e7e1d084b4864f) (w 0x1ac23d1c3a10941 0x28404747a5814e 0x10c432f847a8f57 0x193c2f082e90276)) (q (w 0x1cc3d2864b0036 0x1ee42e684308f77 0x22c04880930142 0x6c174847b0f76) (w 0x173602b83c50bc2 0xcc0bc850d0c99 0x24404985e10f72 0x15c2e680770116)))) (q (q (q (w 0x14322e6c7a50c96 0xbdc3c847bb830a 0x158e2c585628f8f 0x6b422182b30811) (w 0xacc207474d8e9a 0x199c3a687c98916 0x24403b85e10f0a 0x24c3d287c70206)) (q (w 0x24403b85c50142 0x40e02b85cd006a 0x4ac07b80e10281 0x1dc3d280d10f7e) (w 0x40c02b80350122 0xacc21241038b9a 0x197c22145cd89fe 0x1d1c204465f880a))) (q (q (w 0x1f2432f82b307d2 0x117c159840a8cbf 0xc22159c5db0cbe 0x8742e3810d03fa) (w 0xf0414683188cbf 0xc661a7877a851b 0x56c3ed82ab0721 0x146a0adc1030dfa)) (q (w 0xe4626b84db0f82 0x1aac151826703e9 0x3843ba43c18c2a 0x17c2333c12b025a) (w 0x17c6081805d0cf2 0x14be03b852f0121 0x14bc0a985f10c1d 0x56c081805d02a7))))))) (q (q (q (q (q (q (w 0x173c222415b860e 0x75c19545f1891a 0x35c37d81ff04da 0xf020adc10302b6) (w 0x183e13686010b2e 0x14823a3c56d0c49 0x183c0a9474d865e 0x40e081805d02b6)) (q (w 0x54e08181910035 0x1aac151826903e9 0x1aec30f415b8c2a 0x40c01a81f58a9a) (w 0x1532307c15300ba 0x54c02e81030c3e 0x1aee2ab84ce8c3f 0x1aec1738557095d))) (q (q (w 0x132c17384aa8d77 0x2c18186ba8957 0xc34151863f054e 0x54c02e81f5001a) (w 0x40c2558639060e 0x18620fac3070c1e 0x187a307c74904e6 0x19e60a9805d0cf2)) (q (w 0x18fc049830303a5 0x15343c2808f0e06 0x1743078639078a 0x17842ed810302a6) (w 0x30a181c6790f4a 0x188c0a381a1024a 0x187c18187bf0f4e 0x7d40df854d0f0a)))) (q (q (q (w 0x4960a9805d0206 0xd430786810c3d 0xc1c09283150c3a 0x4960a9805d0206) (w 0x12ba0fac1e106a1 0x1c22181c4cf05ce 0x1e14047863f0126 0x178431c815300ba)) (q (w 0x188c07e43518206 0x19040bb830d06fa 0x1ee4005800d0d8e 0xc0c0ed805506a2) (w 0x54c02e815b03ea 0x190430f40fd8206 0x17407e80d10066 0x187a07ec12502a6))) (q (q (w 0xc4c34087bd0066 0x3f41878315017e 0x176c37440fd824a 0x1784049858f0ec6) (w 0x23c3d2861f0e06 0xc2430781bf0a9a 0x40c1e2812501fa 0xfe207ec15300ba)) (q (w 0xb9c2f5412585ce 0x83435241bf8312 0x9cc0ff80d700ba 0x1bec08186f70556) (w 0x1ada07ec15301fa 0xb32081c2ab0bf2 0x1bfc26f41538c62 0x136c26e84d909c2))))) (q (q (q (q (w 0x83637084dc83eb 0x13821a8c3bd0769 0xed626d84d90b46 0xfe626282e90965) (w 0x10c2262c093039d 0xb9c23f45a38b42 0xb9c25a45eb88f6 0xc8c39644d589aa)) (q (w 0x49609283f48647 0x17e621882e70869 0x6fc1db461f8b42 0xbe4049807c8c63) (w 0x5f41c581af031e 0x19e635f866c831f 0xb32352c2170c29 0x4ec32946bb8e3a))) (q (q (w 0x1b1e10c86148d7f 0x1b8615784df03cd 0xab435b86210679 0xcf61578518855b) (w 0x24c1e283f7039d 0x13da374c5e10142 0x13c4202845f026a 0x123237bc4b309fe)) (q (w 0x1bee2c581b90a12 0x25c37fc09907d1 0x10b2384c6fb00fa 0x164297809b0e76) (w 0x10fc22283eb0812 0x189a297c2b10e12 0x14bc039808b0536 0xa6419183908537)))) (q (q (q (w 0xa9c14d86150cda 0x25c03e429b83ae 0xa6e359829a80fb 0x1acc04780330ded) (w 0x1bc42ae439180b2 0x165c073807700e6 0x39e1c8829b04da 0x1640ff83b9011d)) (q (w 0x17843a581248537 0xe4618182b10c7e 0xee61e281b90d45 0xf3c07386b30721) (w 0x3f416282f50bc2 0x76421640e78562 0x73a0ecc4450812 0xac41e281d90df6))) (q (q (w 0x26c20441d98bc2 0x15f4039870907d6 0x1dc03981d90d66 0x7662f082b10afa) (w 0xc5405f87db0699 0x1854060830f0176 0x17841e682a703b2 0x76617a80fd0562)) (q (w 0x1cc24586c30885 0x1b84211857d00ee 0x3f42f083cd03b2 0x39e07382ab0562) (w 0x12aa0ecc17f0771 0xe642ab832d0536 0xac431f817f054e 0xc0c31c80fd0c7a)))))) (q (q (q (q (q (w 0x1332073c0e705ea 0xee42fc429b85ce 0x39e17580e685cf 0xb1214dc29b0959) (w 0x1784175c0fd02fa 0xe46049830a869b 0xe441dcc74b080d 0xd421c8c0a70dd2)) (q (w 0x10841a781b90716 0xe4420e8425083e 0x1d2c2044391814a 0xb3a297c43f07d6) (w 0x9b432d8627810a 0x294053852f0722 0xd342f082f90142 0x1f041db439181ce))) (q (q (w 0x10e43ed86a38372 0x79c187831509c2 0xb5416d82d905ba 0xe462f083bd0722) (w 0x19c17c82870bfd 0x5e41e6804f014a 0x19e26f85e101fa 0xbe404980a106dd)) (q (w 0x19c31685e1078a 0xe44033c4df09fe 0x189c150428781ce 0x24c1a6830a8543) (w 0xdbe07385e105f2 0x63c2be80770859 0xdbc21c844103ce 0x28407e82c50bc2)))) (q (q (q (w 0xa1c17c82a104ce 0x173c246418f81ce 0x11140f3857d00ee 0xd342f0818f09c2) (w 0xa8413380a10126 0x9b4073828705f2 0x63e07382f90542 0xef427086a30871)) (q (w 0xb7437e81e70bc2 0x63c16a82db05b2 0x19e073806701ce 0xbe404980a10c3d) (w 0x3f431e817d078a 0x39c26a85e10c72 0xb8c181418f80ce 0x17e40dc82d50536))) (q (q (w 0x13542f0818f05c2 0x1b22143c0670c3a 0x8d42bf829b80f2 0x188431d81e700aa) (w 0xc1435584ab04d2 0xbc4156830305f6 0x39c31c80fd0c7a 0x19c30e818f05c2)) (q (w 0xb1c04540e7850e 0x18c211ac04f0db6 0xb842fc81b901ce 0x18e426a818f05aa) (w 0xef42f080670c3a 0x784135866c80cf 0x24c05085a281cf 0x63e0be82e9078a))))) (q (q (w 0x192c32680990f51 0xa1e15c80a30ed6 0x104c03b873308f5 0xa1c13582b5059e) (w 0xba432186470c5a 0x1a44218428782fa 0xba40c782f9050e 0x6c162864f0bc2)) (w 0x190c323862d01fa 0x18f80ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(11,95663820357678),(13,1753174),(14,12282355866),(15,66498447071048940483936400),(22,113811735838895),(24,127005405601937),(33,12416393279),(41,1026938926232289433),(42,133604085973038),(48,1094503917571063974),(49,14429921343),(50,4243165518152533008410),(51,968388282920009823),(55,562999985160208413),(61,12483674175),(62,3505174140969701056537),(63,12416557119),(81,1253521),(84,113812004118673),(85,100616052613262),(86,1022377595532795942),(87,292766965087797280),(88,133603213631654),(89,562985691509096480),(90,1094477526070378639),(94,67077592039483),(100,127008761110703),(108,1040455770481934478),(115,8966171583096624423118),(120,9664077871),(121,102816082534545),(123,837765749569536142),(126,1499231),(129,8966135553199959629975),(134,1058470170803519662),(138,118761685827751),(139,1261721),(141,34760712756848120325087279),(142,1094498968896454834),(143,2914864813214439653390),(144,127008761307311),(146,981897978128883728),(152,4464404830053214715921),(154,4612194984014454841361),(155,14698537165),(156,4169256927623446265873),(168,1089973926376063130),(169,66499000725604620499034319),(171,103915862720668),(172,116560246309013),(173,1094500068206674070),(175,133605830893746),(179,58830180802607),(181,69823804902812966394978326),(182,1035945567341568064),(183,101167352135855),(184,508966136890122288),(195,833266548525547670),(196,1089984367642452046),(197,1089950282781990928),(198,102816753819818),(199,73449918314974868327571551),(200,14630510679),(202,1040432681274704047),(204,4612194960923368480800),(205,1286298),(206,941321049181347888),(207,53199082463666751791022216),(209,129206173704365),(212,68915671624569631903293594),(216,63229301342267),(218,1040455771086053542),(219,1040455771153162409),(223,8929206029652008542303),(224,516155),(227,118209782366271),(228,1094503917638443174),(229,4464621008333423632416),(235,16242262243),(236,37783396402900701840384025),(246,15638143153),(247,111611974123661),(250,133056612311132),(251,1040455771018805398),(256,1532061),(257,1089956879851757596),(260,1094495120404390089),(262,73148461258487305503301720),(271,1094498966815842487),(274,851216067862134832),(276,128657693171867),(277,129207784546474),(278,8966176092744169619654),(280,824256049930616982),(282,8929219545954757378201),(284,15705358447),(285,481935193277063238),(291,8375664079363223412878),(292,70730204164734479723208846),(299,14429667470),(302,125358554357905),(303,11812593815),(312,8929278094399113904282),(315,4464404833902378016800),(316,102816552321087),(318,15705260155),(320,2398355985747641892881),(321,133605831155925),(322,1053942376617959478),(326,3837386691975651729495),(327,309521584070567438007627341874),(328,109413689344166),(333,119859250987164),(335,101716571013289),(345,460566288643383475943527424032),(353,4501523517975896342554),(354,1490998),(356,121506236194840),(368,125359158263965),(370,4501419935184466886730),(371,539804122564083106440481800217),(373,66526829355065),(383,12282306713),(384,562985691509096496),(385,119860592771167),(387,15705358563),(388,16242229475),(389,4612113896129874362397),(390,118210788794518),(395,127008761372879),(396,37783396483988588098756655),(398,3837386685927263756335),(399,11745444006),(400,133056142303399),(401,127008761389254),(403,128658297176175),(408,15638003880),(411,4169256928723025125408),(412,819740898450939932),(413,36876296263881448235851818),(414,118211460325577),(415,102816485294234),(420,16242131067),(421,1089970077414260850),(422,8120950841),(424,563013732344258620),(425,15906472108),(436,601692660903777071975251804186),(437,4612194984016132825105),(438,8928926759743652298780),(440,127007485984943),(442,16242262139),(444,842269349196808334),(451,7600761188634916823101),(454,3800470679781707800623),(455,1058448728514674833),(457,1040450275608510671),(465,15704998011),(466,133055538217083),(471,13825335403),(473,4612235521361185693788),(474,8634107617338104471632),(476,43525904807615919315943449),(480,1026941125993791638),(484,126457662529583),(485,100063813394486),(486,100065759207481),(487,10201014327),(488,133606032556210),(489,95667712679960),(490,824254950418817166),(491,463901001410535438),(492,517946396499173398),(493,1053962173397557326),(494,1058448728716075162),(495,8634058125577939419334),(496,1040451374918820039),(497,13825335343),(498,100617260548239),(499,14429659278),(507,85769423691837),(508,117661569581151),(547,4280162600086766542898),(556,508963937866612783),(574,963872585039945786),(593,14631256187),(594,100063813263414),(597,1035947774887903327),(603,5755676919061778128928),(604,12483256432),(605,549499633987493935),(606,128658095661223),(607,15704481904),(610,725115278295793720),(618,119860592869471),(626,15436726383),(628,15436021871),(640,1094495120471548102),(641,95667176218673),(642,684613671666475032),(643,927840490828922958),(644,14698373280),(645,15436464239),(646,292764765259038737),(647,128657491189872),(648,3793251340320281355636386915115090),(649,4169392038360845123601),(650,1094503917638443206),(651,118761685827727),(652,118761685909711),(653,544999334170386520),(654,12215238719),(655,12416606375),(656,508963937799643153),(657,549501283859152958),(658,14630740080),(659,1040456873416392902),(660,1094495670428688586),(661,8523422700980246069390),(662,8412692695292820635790),(663,47153715423739523023437852),(664,1058448728514674830),(665,1058448729051619470),(666,101167352111254),(667,101167352111257),(668,6715425585332478287929),(669,702623118883528763),(670,292766964349526048),(671,102266795728959),(672,1026919682966642856),(673,481917598943272974),(674,102266258858047),(675,127558852591791),(676,113812742217870),(677,10067517582),(678,118209782169742),(679,1053945129088696474),(680,1053955574985613390),(681,34156212980577554080808998),(682,4464621033075656671270),(683,544997684231733304),(684,4612113896130075885600),(685,1044962122311065775),(686,14429716622),(687,114359947468889),(688,113811198836890),(689,702597279957516320),(690,837768498281513083),(691,1026942225773895887),(692,1040449725382910154),(693,37782437037095381020942361),(694,125358554357967),(695,116562258935872),(696,128657491189880),(697,1053968771272630374),(698,1040432131183337622),(699,963869287847886934),(700,98967590600828),(701,120409073827982),(704,113811198787734),(705,1094504467595583658),(706,4612235521359776063517),(707,1044962120432017583),(708,1040432130981970062),(709,85766269542459),(710,563013182722654270),(711,8670987648019868377263),(712,783712101432008750),(713,113257147269167),(714,113261375512640),(715,16309330130),(716,128655343722619),(717,15704899695),(718,563016481593032760),(719,127007553347726),(720,4611978786491785805853),(722,86321998798998),(723,8486484158686758821927),(724,1053968769125146726),(725,102816753819802),(726,120409073909902),(727,33247858395380902785064974),(728,1058449279075868826),(729,114363102060686),(730,4612235524110098776114),(731,4464503913093844484121),(732,4612194960923368333329),(733,1053944579131490446),(734,83567246254135),(735,16241868923),(736,120960977617083),(737,544999332425162777),(738,13892845718),(739,1058466322848465038),(740,119856432111632),(741,1035947769452257382),(742,5608368696992662421536),(744,73148498399701473665425464),(745,100617059385486),(746,1094495670428672202),(747,819754099772031039),(748,113809050566702),(749,95667175825457),(750,544992735355404313),(751,128656685785135),(752,778304),(753,1035889492785487943),(754,13355974798),(755,113813011087535),(756,113812742348942),(757,981897980947456058),(758,8670987648569691291822),(759,11208441998),(760,56220806554729838962737184),(761,1026938926433222798),(762,14429773966),(763,563012083009585200),(765,33248374904215516744040465),(766,102815075901590),(768,129207314825421),(769,544999334170386488),(770,100066027626524),(771,8966144560948835467414),(772,114363102478511),(773,9597206592),(774,14026981518),(775,1089990971021189270),(776,99517681959056),(777,102266997907519),(778,125358889951436),(779,128655343706224),(780,118211594543254),(781,118211392749710),(785,12416557208),(786,13960339658),(788,1094477526070509711),(789,14832320662),(790,125359158419656),(791,549472143847800858),(793,113812742291598),(794,544997684567400496),(795,128658296397871),(796,119860592836703),(797,36574175471427834958241839),(798,981897980679020598),(799,981897978665754648),(800,1094477526070509718),(801,119861130412127),(802,36573806464478319221088278),(803,125908444364895),(804,1094477526070542490),(805,963883579619401744),(807,117661569515615),(808,3505174138770073788433),(809,4612230989720387510320),(810,1058470171944542412),(811,118209849516186),(812,6899906536318566621334),(813,1094495120471548054),(814,36574175435380891769315345),(815,73148683042801838890270862),(816,1058466322915647686),(817,8670996655769281749190),(818,10537353358),(819,68915671633582329186009230),(820,1040450275608486038),(821,36876480672772091640733722),(823,120409141239986),(824,1049452525919731854),(825,118209782218815),(826,69823878775441777262977166),(827,8966171588592034848951),(828,8634067138824709480654),(829,1094503917571113162),(830,12550643854),(831,73450729890642175456633005),(832,1099011914909311159),(833,1040455771018895529),(834,127005942538393),(835,3800425643785434161174),(836,127008090284182),(837,13355925646),(838,1058471270986408136),(839,15571149026),(840,14698152093),(841,114363102445743),(842,810742502201974899),(843,8634058125027915120782),(844,810742502202245148),(845,127008761053359),(846,563010432869818430),(847,1058466323251216591),(848,292764215570333721),(850,8412701705241391390923),(851,118761685516438),(852,10067492897),(854,1094503917369909463),(855,968369587530244159),(856,12282232977),(857,14429716625),(858,13356171447),(859,133605831114962),(860,8966176092744169717970),(861,66499000730108219992170698),(862,15503917271),(863,37783396483965495401701393),(864,114363102134414),(866,1094473127419191359),(867,8670996654669971448011),(868,1310874),(869,12550668445),(870,12282232974),(871,56524034363536096271450254),(872,13892845721),(873,13892821145),(874,810743601982406719),(875,8707921672962785788108),(876,127008023134358),(878,11812593834),(879,14497276102),(881,4464621029226359300121),(882,517974436596113470),(883,133056410632375),(885,113813010702478),(886,114912858292366),(887,133605361377423),(889,55314481242008778347135058),(890,4169428079254035374094),(892,10738679953),(893,8080394565991432429597),(894,133605361385687),(895,5608458752490387775512),(896,127008761258150),(897,8929192508411927126171),(898,51133398122525),(899,133606435258599),(901,8670996655768945770638),(902,1094478076094898330),(903,9003105606939157643476),(904,133603213639863),(905,8486430117692468551751),(906,1044962122311327951),(907,129207314809039),(908,13892796566),(909,114363102470286),(911,1058460275534569670),(912,4612231016111888195632),(913,2398355985748178763801),(914,127008761307319),(915,127558852665527),(916,15503851727),(917,133055538471123),(919,4464630029828476837910),(920,3505174140969633972249),(922,1035926881885814886),(923,1094498968359354550),(924,1053962173465280687),(926,1040432681274695830),(927,12282183822),(928,5608238076110458773536),(929,8929260026118024339561),(930,508963937799495697),(931,125358554341578),(932,118211795869846),(933,4169392038360845066257),(934,4464621029225755320337),(935,14429716634),(936,1040455773166624934),(937,1022377595465416742),(938,4169256924873861890073),(939,125908511481958),(940,12214984767),(941,15503999119),(942,4169459592354651783182),(943,127008760971415),(944,309521584070567438007828676663),(945,12349530278),(946,133055739773139),(947,8255373427),(948,11745362070),(949,11745362073),(950,1053944579802652841),(951,118209782341695),(952,11677859903),(953,4612194984015260295197),(954,8412557569709665771688),(955,98967590600768),(956,15503515711),(958,990912328639144093),(959,1253518),(960,119855022694464),(961,11745312918),(962,10268885134),(963,6899906538516851638414),(964,119859250683968),(965,119859250684016),(966,14429839514),(967,1035945575864393792),(968,1058466322915647630),(969,100617260753046),(970,1058466322848276625),(971,837753099548024890),(972,963870386016690230),(973,15638077608),(974,108863933505672),(975,113257952690235),(976,128104850071694),(977,8254914619),(978,1499281),(979,118209782366383),(980,508942495779250208),(981,10537320590),(982,133605830852786),(983,544997684231815238),(984,100617126535310),(985,129207985979598),(986,1035941172315086919),(987,127008760987814),(988,12349530255),(989,4464404825654161514513),(990,8707921672960638042284),(991,12349530287),(993,11745280145),(994,114363102257303),(997,1053968764226060393),(1000,124806650757288),(1001,8412557571359201657000),(1002,133049028092016),(1003,113811266068646),(1004,129205167063215),(1005,1099011914909573335),(1007,1094478076094898346),(1008,8412557571909225906343),(1009,127558852329615),(1010,113811198918822),(1012,129207784317098),(1013,4612231017210057261081),(1014,1040432681274720431),(1015,69823878640316744065187990),(1016,1040449723772100783),(1020,36573806464468972835561497),(1021,155187038351082922581329110474368536068130),(1026,100617059246143),(1027,129207784399023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1e00d82e90969 0x63e03383f9031e 0x1b22150c2a90825 0x1dc0d281ab098a) (w 0x1d84147847b0286 0xba40be84b1096a 0x63c00d82c50bc2 0xf14033864307f2)) (q (w 0x26c1f5406781fa 0xf342d0418f812e 0x3f41e28093014a 0x1342156c5e1051f) (w 0xe2c3ea84ef0ee6 0x180c21d42038406 0x80c1db81b907ee 0x7ec34942b5877a))) (q (q (w 0xfec32e85e08573 0x24c05280a70832 0x13ac3b9843a858f 0xb5c15a42db8996) (w 0x10fc27c84cf056b 0x80e101839485c7 0xcbc10183b90849 0x80e2f082e305b6)) (q (w 0x10f427982b50999 0x13da101c5e10406 0x13fc27884430ee6 0xbd428c42b589a6) (w 0x40c2e242db80ce 0x19c28c8729060e 0x5f4101410385b6 0x80e07e82c50bc2)))) (q (q (q (w 0x8a604682290495 0x8a401782030569 0x178417c82e1046a 0x75c033831705b6) (w 0x1bfc20442038206 0xe643a187d4846b 0x26c20f42b5872e 0xa7429642e18802)) (q (w 0xad214ec2ab011e 0xb141e781d7062e 0x194422f42b581fa 0xbc15a8423080a) (w 0xac415c83cf053a 0x19c0818203054e 0xb6c2f080fd058a 0x146414c85968207))) (q (q (w 0x7d42af820c8407 0x1d5c26d83df0406 0x40c0f184df09c2 0xfaa081c06705b6) (w 0xef40c584070b0a 0xaac36387468317 0x40e03381030a32 0x137c3ab855709b5)) (q (w 0xa9c15883cf0206 0x19c07e82c50a32 0x7d628c80668207 0x14e43ed87150ba1) (w 0xc5405f831109be 0x3f4060830f0176 0x7d435286ba8407 0x40c2f082030c5a))))) (q (q (q (q (w 0x21c125410380ce 0x16ec15941f585a2 0x44009809100ee 0x7d410e8035049a) (w 0x24c05080a5014e 0x6c0c8862d0bc2 0x1b02101c0670206 0x80e0338203006a)) (q (w 0x93214ec72900cd 0x165c16580350d16 0x83417e828c8567 0x189419782b309ba) (w 0x195426c829d09ae 0x78c26f84e109b6 0x6c0c88203061e 0x1b7a033c0670206))) (q (q (w 0x19c32182af03e6 0x76c02c815a8207 0x6fc1ca415b83be 0x40c255832f02b6) (w 0x190c31c834d0606 0xcf400d410380ce 0x40e081819100ce 0x10120adc0930f51)) (q (w 0x1641e0418b8316 0x19c08181df03b6 0x10cc1748430837f 0xa1c050828f03e7) (w 0x104a101c5e1037e 0x82106c2e90e96 0x1cc01f80410222 0x83432586c9004e)))) (q (q (q (w 0x193c15b820f02fa 0xfe0be830a8043 0xfc04c80a30c95 0xb140be807d0592) (w 0x3f416e81f30df6 0x6fc143820307f2 0x84162403f8206 0x3f401f82f90036)) (q (w 0xfe4081806703b6 0x12c2010c203037e 0x178201fc4c305d2 0xa3c29740218042) (w 0x24c32e83f68083 0x6e41f585e10142 0x1f62f080a70142 0x101c27c813b0b99))) (q (q (w 0x24c03e87308223 0x1f607e82c50bc2 0xc640f886930815 0x1f420e841f0836) (w 0x7d410e80a50bc2 0x19c08182f10e52 0x24c088407d8042 0x4462f080a7014a)) (q (w 0x1f4202851309ed 0xf3405380930222 0x1f607e80a50bc2 0x74a088c1b906a1) (w 0xd411441bf879a 0x40c38b807d0042 0xd429641038042 0x77c0ee82f9040e)))))) (q (q (q (q (q (w 0x40c03e802100ce 0x11a417484668043 0xba420a406781fa 0x7ec36f407d8826) (w 0x7c61de85848207 0x1d2a0fac2ed0041 0x494101c5e1079e 0x18f405280a70c7e)) (q (w 0x1acc321420781fa 0x18f40bf874b024a 0x81c31c85e101fa 0x341f342078606) (w 0x18fc027c04f061a 0x492103c643040e 0x5fc3a5420d8d66 0x144a107c0fd0c7a))) (q (q (w 0x17e07e805f079a 0x8412a86150205 0xed43ab4229840e 0x81c128822909be) (w 0x26c02f42298042 0x644114801a80bf 0x4ec0ce80208453 0x284147843e833b)) (q (w 0x9b43168678851b 0x82611480210412 0xb5416e81f1087d 0xa3e02c86a683e3) (w 0x6ac1fb80730101 0x97411982e1039e 0xa3c15882ab0c2a 0x13dc0be87d503e2)))) (q (q (q (w 0x8407e83c508e2 0x136c14682290412 0x102040c5e109f2 0x29405080fd079a) (w 0x1d2c2104041814e 0x1d2c21141f18806 0x3f41e6859d080a 0x62a146c1f10467)) (q (w 0x14c16483cd0e96 0xb74316825d040a 0x3f416a822f05b2 0x82404082290042) (w 0x5f402781f08317 0xa7607e847309f6 0x4ec3a58653081d 0x1b2403983ea8563))) (q (q (w 0xd3c1c582b10222 0x13e02780fd058a 0x11bc1ff86bf0909 0xbac114804f01fa) (w 0xb441138220809f 0x110a088c2290042 0x13c202848b0b72 0xa74088807700e6)) (q (w 0x62c33c826704ba 0x82402082290042 0x1d02020c5e10102 0x101c04c86fb00a6) (w 0x18b412e8445040a 0xbbc11782d905ba 0x3f423b82290042 0x26412e8406809f))))) (q (q (q (q (w 0x99c03984450be2 0x8a401086790222 0x13c07e847702fa 0x442029c04109fe) (w 0x8a4027805300ee 0x1aca020c5e10082 0x78c130804f814e 0x106010804103be)) (q (w 0x54a029c5670041 0x9540f3861504ce 0x8a4029802104b2 0xe42ae40538082) (w 0xbf4163863b08aa 0x1f6c1a5871509ae 0x137c23684d909b6 0x2ec18a80bf0622))) (q (q (w 0x10402980c1061e 0x79a020c22901fa 0x1d8423d405389b6 0x9742dc864a8103) (w 0x5f43b0803f01ce 0x191c03382290042 0xba423d85e10082 0x1dc039801b03e6)) (q (w 0xfe40fa82290222 0x10414380410c9e 0x107c2b585e081cf 0x24c05080a5087e) (w 0x44627c80fd08e2 0x1543f2800f0b89 0x8412c80ed01de 0x121c21f81b30c5e)))) (q (q (q (w 0xb3c036807700e6 0x44427683bd04d6 0x95412c805309f2 0x84073822903ea) (w 0x11c40be85e080a7 0x16b4243405581fa 0x14c27a80550ec2 0x8a427c8111006a)) (q (w 0x11c427b80410982 0xa32029c0e701fa 0x14c01080e704b6 0x6741f4405582fa) (w 0x63c2ac83f08223 0xb3c03981110e96 0x446010825b04d6 0x79c1fd874b0831))) (q (q (w 0x96412d82550222 0x17c20e41118042 0x96c0be811107fe 0x8a407380530042) (w 0x1d2c206411183ea 0x17841e6811107de 0x84073825b01fa 0x9143bf411180a6)) (q (w 0x842b6826b059a 0xfec0ce85e082a7 0x8a4088815309b2 0x84073825b03ea) (w 0x80c211411180a6 0x137c20281530317 0x8a407e811108ea 0x84073825b03ea))))))) (q (q (q (q (q (q (w 0x1d840f8411180a6 0x96c02a83cd0f2e 0x6c029802101ce 0x8ca02ac0fd0082) (w 0xf3402a81f10f32 0x96c02080fd0bc2 0x444029802101ce 0x15605286d08083)) (q (w 0x14a020c04101ce 0x101407e84750316 0x84073825b0082 0x14a020c0e700aa) (w 0x8412d840700be 0x10942f0804101ce 0x10607380550082 0xb4412282430c65))) (q (q (w 0x7d4114804100ee 0x202020c02101ce 0xfe401f82e902fe 0xfe03382870036) (w 0x14e31c820f0bc1 0x18f40bf82e709a9 0x26c09c405f81fa 0x1acc181863f024a)) (q (w 0x13540d7805f0142 0x17ac31f86390c86 0x185437e405f8bc2 0x14a4136821b0b2e) (w 0x76403340818082 0x1cc0cd406787f2 0x7cc03385e081cf 0x17c040828701ce)))) (q (q (q (w 0x7d4040807d03ea 0xbdc147405f80be 0xfc033c02105e6 0x19c03e403f80be) (w 0x14c106403f807e 0x18fc32182f70606 0xab40f940538042 0x19c14385090142)) (q (w 0x40a01fc03f00a6 0xfc029c02105e6 0x1f6135869e80bf 0x64432a830f0d1a) (w 0x954020805f0036 0x17e010803f04b2 0x6a040c0590e31 0x14e01f819100a6))) (q (q (w 0xc2401a81fd0b8d 0x10402f80530caa 0x86010803f04aa 0xfe18783130689) (w 0x1cc0f980990ac5 0x1dac281864b0116 0x8405280a30096 0x6c174847b0bc2)) (q (w 0x10610380670c9e 0x10403b804b0115 0x1b4401080a5040e 0x8d2010c021014a) (w 0x841e34041831e 0x17e1e7846480a7 0x19e1d7835909d9 0x145a077c0ef023d))))) (q (q (q (q (w 0x8405e40fd801a 0x40e0bf816a817b 0x1262088c0930d91 0x125a092c48f06be) (w 0x12b209cc48f06c6 0xafa0a9c3af00ce 0xc44347416b8042 0x6b4057417f861e)) (q (w 0x62e29d849a815f 0x16404780270081 0x6461c384b4831f 0xcda0cdc0b5011d) (w 0x31c1f7419d838a 0x52c3ba41b387fa 0x77e13e805283b3 0x6960d381d90349))) (q (q (w 0xaf20ecc0210975 0x3b408f41f18042 0x7d60ff854683e7 0x1442101c12f0db9) (w 0x3c42fd42058042 0x80c0e9420787e6 0x10741d484168407 0x836142846a8413)) (q (w 0xb020c4c1890965 0x8414a420f8042 0x8a601082968443 0x8f2117c0210525) (w 0x8411f42338042 0x8f60108240846b 0x1b9211fc0210b19 0x840d842418042)))) (q (q (q (w 0x5e01080168363 0x59a121c0210d39 0x841b441678042 0x9760108522848b) (w 0x174a010c0210cd5 0x4a400b42618012 0x8be024822e84cf 0x882142c0a1085d)) (q (w 0x4ac00b42878092 0xa3e1098232851b 0x5a149c0b30911 0x73c0bc812f032a) (w 0x14320cac1d1033a 0x1d40d442958136 0x6a61ad805280eb 0xa5e258836700a5))) (q (q (w 0xa5a14ec35500a5 0x1dac0e0845d0da2 0x1c40398489074a 0x100c04c84410222) (w 0xa5e24e80930146 0x13f418082010911 0x1224079845c8403 0x1f0a079c1c1038a)) (q (w 0x4bc099801704be 0x13ec27a81850402 0x100c04b844101e6 0x127414b84210136) (w 0x806063855481e7 0x17f214bc3bf05c9 0x1bd424d42ad8142 0xace38887028563)))))) (q (q (q (q (q (w 0xade03182b58ec6 0x12740a687530239 0xf0c248878f00ca 0xaca032c4970926) (w 0x23c2f4806500c6 0x31400587790026 0x19603b806d00ae 0x93a159c2650451)) (q (w 0x94c11a42b98d2e 0x91616b8244846b 0x7c2142c2d70509 0x126410a83bf04ca) (w 0xa5e10a829683e3 0xbec09680ed0675 0x3c24c83c3077e 0xefc1d9849a857b))) (q (q (w 0x70423c8279050a 0xa5c131837f0712 0x70423c8279050a 0xa140f8849d057a) (w 0x70423c82790eb2 0x1ce424784930932 0x7c6250851d0022 0x11e413c82f70f89)) (q (w 0xa2c138851d0382 0x11e40f88279010a 0x9ac2e040858382 0x70423c82ef0ade) (w 0x9e428e82370f8a 0x2140e0847903e2 0x94c2fb84a0810b 0x147412f812f0936)))) (q (q (q (w 0x123c05383f30932 0x70423c8279010a 0x2140078530810b 0x70423c851d0eb2) (w 0x94c119408580ae 0x33c07487e283e3 0x12543f785ab0eee 0x11e404280770122)) (q (w 0x1fc3dc40cf8382 0x11e403b8091019e 0xfca03fc0850382 0x8c013860b0562) (w 0x11e403b80850122 0x1d6403f84970382 0x11e424980770122 0x81203fc0850382))) (q (q (w 0xa141c585b50286 0x1fc13283bf0942 0x10ba067c1c108f2 0x1b4038816b0e0a) (w 0x11e41df80cf0116 0x1fc13280850382 0x5ae069832a819f 0x3540fe85310e71)) (q (w 0xa1425042058072 0x33e067849e84e3 0x70423c80b50a39 0x1e841088018816b) (w 0x8c06a8329002a 0xf0c11d823303d2 0x94c03f8215010a 0x12432284970936))))) (q (q (q (q (w 0x29c1f984650a3a 0x6624f80a50822 0x64c0c680d101fd 0x19040b9862301ba) (w 0x640e08479029a 0x661998085014a 0x70423c819b04f1 0x16ac138806481ff)) (q (w 0x19040b980dd0326 0x70423c807f029a 0x19604280ff014a 0x163c182816d0441) (w 0x194232851d0092 0x6420884990552 0x21414580ff014a 0x70423c807f0576))) (q (q (w 0x33c24e849f046e 0x1f940d0811c8033 0xa2c15c83070026 0x33c24e80ff010e) (w 0x64247851d040a 0x11e4042807f0576 0x4c2f440658382 0x1474032853100ff)) (q (w 0x6424780ff010e 0x11e404280cf093a 0x1fc32040658382 0x11e4043806500ff) (w 0x6424780ff0382 0x19604280cf093a 0x1942c080b50121 0x33c24e8019091e)))) (q (q (q (w 0x17cc2474019810a 0x642488059092a 0xbd41514065810e 0x21600c849100b2) (w 0x124c24d82530475 0x19405383f300ee 0x4c298849903d2 0x18c15a851d010e)) (q (w 0x12440e08479010a 0x19cc13c40658032 0x1940318656810b 0x11e400c8491010a) (w 0x1d6404840878382 0x214032808700b2 0x70423c80190922 0x1963dc80908033))) (q (q (w 0x21e208804908c9 0xfca02fc3cd00bd 0x147400b40b583e2 0x3fe2e584ea819f) (w 0x14a0cdc0fb0405 0x80e1aa81f1873a 0x14a102c0d50fc9 0x1dc385421586be)) (q (w 0xe841cf84790926 0x83c2494221892a 0x12841108213043a 0x8ce376824a8443) (w 0xb5c110806d0e7d 0x1284119821d0926 0x15c3d54221885e 0xd8c02942218442)))))))) (q (q (q (q (q (q (q (w 0x8ee2a184ec8467 0x199a125c23900a5 0x14d40a380d10066 0x1d6c2c4427189b6) (w 0x3441388176850b 0xaa4143427180ae 0x4a406d8530850f 0x4bc3ec412981f6)) (q (w 0x4bc099828c8517 0xa5e1a48052851b 0x1082158c50b00a5 0x14a15ac4250736) (w 0x7ac15942bd86ea 0xafe0e280188567 0xb0627c81330941 0xd1a163c093096d))) (q (q (w 0xe8427542c981f6 0x139402942cd8906 0xb6e0a6811c85ab 0xb8e06e85ab0185) (w 0x1cfa172c1c30031 0x1c6c34642e7806a 0x1fc04742e98ada 0x183c010845080ff)) (q (w 0x117423082d7077e 0xd4038842900fe 0x1b403b845300ae 0x1fe0e0844b0892) (w 0x1fc38c80570891 0xb1203fc2e5089e 0xafc03f42eb85ca 0x1604036820e80ff)))) (q (q (q (w 0x182410983bf00ae 0x34432c87e4841f 0x3442dd42ed8b02 0xbb602b803905da) (w 0xbb43c8853308fd 0x83c176c0390382 0xe402b860c841f 0x504070816e85df)) (q (w 0x4ac2dd80f50342 0x15c2c080d10fca 0xbbc107416f8072 0xbb2107c07f05d6) (w 0x83c16b80570c1a 0x83e03f803905d6 0x5ba176c05705d5 0x284216816f8a66))) (q (q (w 0x70410782ed011e 0x83e03f82eb0072 0x704246803902dd 0x5be03f82eb041e) (w 0x406080821d00f1 0x4b408081a10f25 0x182401c858101a2 0x23c04f813d0076)) (q (w 0x5bc3d880570072 0xee175807f0072 0xbac0e0878708f5 0xcc048803b00fe) (w 0xee175805700fe 0x89c126407f80a6 0x24c358409f849e 0x4c00886408203))))) (q (q (q (q (w 0x83e33b871082df 0x6ec2e282c70441 0xd0c3ef818d0fa2 0x5c066871102f2) (w 0x5340bb800b01a2 0x35c127820f043e 0x53402b81770016 0x18a20ddc16f0e22)) (q (w 0x3b42a9420f8016 0x89433f418d831a 0x5e401d818d0a0e 0x12bc388848f0266) (w 0x34400b80cd018a 0x6ec05880d709ca 0x1f441e8418d8076 0x534324810905c6))) (q (q (w 0x5dc386815d01ba 0x7206ec14d02e6 0x15c06e401d80ee 0x37403b827c8213) (w 0x5761d1837500ae 0x6ee23c83ab0931 0x87e1f883ab07fd 0xe8c13e80930a11)) (q (w 0x19e11b80668443 0x1552112c3590469 0x1a1c01d422786ae 0x63e049818e846b) (w 0x12da077c1c101dd 0x6410341c5838a 0x93600c8052840f 0x11ba103c367040d)))) (q (q (q (w 0x1c8c25042c78796 0x12c3c142e3884a 0xbb61d1827d00ee 0xb8c1ce81cf0931) (w 0x13fa171c3bf079e 0x153a177c4f1073a 0xbc61d1827d00ee 0x6ac17882ed05c5)) (q (w 0xe8c13e82c70cde 0x1262171c22102ba 0x1cc2d242ed8f02 0x39401b867085e3) (w 0xbce0fe854706e2 0x10d217cc26d0db1 0x45217ec43d0752 0x1d443ad81f90cea))) (q (q (w 0xc06012840083f3 0x122a181c0250de9 0x8c2185c40f030a 0xb8c029423181b6) (w 0xc662518052862f 0x162c21681b90919 0x31c25285a68667 0x1d94169433781fe)) (q (w 0x159c2ea42d385a2 0xcee330821d0ada 0xc241bd81430ae9 0x125a19ec37305f6) (w 0x14c21a2c49b06ae 0x178c25743478026 0x13241d684808697 0x10941d0840e869b)))))) (q (q (q (q (q (w 0xd463cf847a869f 0x30405d80bf0ac9 0xfc41d0840686d3 0x10b41d0844486df) (w 0xdee1b1841286e3 0x125a18ec32f0639 0xdfe3c4849b04ba 0x10b21c3c185085d)) (q (w 0xe260e080630e22 0x8521c3c3870811 0x8dc03f4215873a 0xdd40a582e28717) (w 0x4b400982b88723 0x6411f43958072 0x182c00b83670942 0x12742a680190066))) (q (q (w 0x8f21cbc05b01ba 0x24315416d82da 0x34195816c847b 0x84c01985950016) (w 0x8dc011823d05a2 0xe34232416d8c16 0xcc00b8497041e 0x93211ec60b0032)) (q (w 0xc1411e84790f46 0xcc2ca816d05f6 0x9320b6c491006a 0xcc11ec2370b2a) (w 0x1e8c23c424d8c16 0x5b6377816c85a3 0x9340b6807705a1 0x8c07883d682db)))) (q (q (q (w 0x5c0058061092e 0x3401380330032 0x190400c837e849b 0x184004824d08ca) (w 0x5b4126c00b001a 0xdfe12d80f082db 0xb9a1c6c0370a65 0x11c39742e780ee)) (q (w 0x107c27a84cf09ee 0x3a417f84590fde 0x9443cd80f1016e 0x6c3948311065a) (w 0x1c940eb838d002e 0x8dc0c6803b0e4e 0x82c124425185ce 0xec15841db83b6))) (q (q (w 0x82e11b818d0692 0xb9c04f8223071a 0x9443dc86b5049e 0xae40a38290813f) (w 0xdc068838d0cce 0x9262868406828f 0xec148c1190561 0x2ec0a0438d846e)) (q (w 0x1f940a3812b01ea 0x5a0a3c03701a2 0xec04f8147071a 0xb9c11b818d0692) (w 0x3a43e9409f84a2 0x51e188817502ee 0x27a128c1750c46 0xb9c105438d84b6))))) (q (q (q (q (w 0x82c1c6859e8417 0xcc2105c09f0056 0x1c9c12541db83b6 0xe3c1ea815d03b6) (w 0x8dc01d820b01a2 0xae04f802b05ce 0xa9204fc0090b65 0x198c13941db8e56)) (q (w 0x7ec30c8749031a 0x82e11b802b00ba 0x1f40ae803505d1 0x57410585bf0946) (w 0xd24340834c80fb 0xc3c18a803f043a 0x109201fc15d00fa 0x97203ec417073e))) (q (q (w 0x7ac113420b873e 0xf740ab85b0843b 0x10f407d820482af 0xd641aa80170862) (w 0x99a113c43b06b6 0x89a125c12f0266 0x2e4308422786ae 0x6ac0d3833284cf)) (q (w 0x10c4179843a834f 0x9ce1c486048357 0x1a640b381050ff5 0xd5c1978149002e) (w 0x5cc06280d10382 0xbfc0ba842d0876 0xce4388868500a2 0x5e41c381810306)))) (q (q (q (w 0xdcc2218427086e 0x3c3af4105887e 0xf4085819e82cf 0x4bc09d824b07d6) (w 0x140e781cd0126 0xf621f81050016 0x4cc1f580290851 0xf40e6828d0276)) (q (w 0xb6a014c105087e 0xe242168429003a 0xf60e082bf0c0a 0x3663ad80d501b1) (w 0xa3429887210879 0xa2c31a41058886 0x14c1ce83b1087a 0x10ec222843f0886))) (q (q (w 0x10fc199822701b2 0x18d2085c03d0052 0xa422280530762 0x42c00b813306b6) (w 0xa6221843f007a 0x1eda099c0d703ed 0x57a074c32501d2 0xe02074c0e90a3e)) (q (w 0x1a4022815902c6 0x1a2421985b70812 0x4c293832303ba 0x110c21c80c5000a) (w 0x4cc074842b007a 0x116014843b02ce 0xaa4204815b00d5 0xcb42198399054e))))))) (q (q (q (q (q (q (w 0xcac192800703fe 0x4cc19c80e9008a 0x5c014843b02ce 0x10fc221803d0216) (w 0xf612e843a8053 0xcc2014c029085d 0x10d2022c21101d6 0xa9421d826d0416)) (q (w 0x1c00280030652 0x9cc222843f008a 0x1524071814080d3 0x10c408280f70256) (w 0x1ebc06381eb0852 0x421586050636 0xcbc1ab8445085e 0x1402283290876))) (q (q (w 0x6221843f000e 0x190421683710179 0xca421d83570002 0xa417d843f008a) (w 0x1400380690866 0xc1401e40018006 0xe014829d087a 0x9b428086010c29)) (q (w 0xcec21881eb0036 0xc1421d843903d2 0xc1421d87af0052 0xe741cf843d086a) (w 0xa417d84430006 0x5bc3ce4003888a 0x10b430282bf0852 0x10fc00180010382)))) (q (q (q (w 0xe11f84448003 0x10e434485f305a9 0x89c216400581fa 0x10ac19c83d900a6) (w 0x10fc002804700ba 0x1600084410736 0x181403186b50dbd 0x16222842f000a)) (q (w 0xe00080030881 0x1e15f88050851 0x89c02940298c0a 0x1104222839b087e) (w 0xaa420480290002 0x110c15380050866 0xd5c1ac81aa807b 0x10b40cc84290006))) (q (q (w 0xaa42048029007a 0x111421f80050866 0x161538443085e 0x10ec21882f30851) (w 0x10fc1ab835906b6 0x6c0c7842e807b 0x1422184090552 0xf601e800280d3)) (q (w 0x10b4034800704f1 0x14049803d0382 0x3443678090800b 0xf602b80078066) (w 0x110c000838706d9 0xdb2014c029000a 0x1a600284430002 0x5e41c385370671))))) (q (q (q (q (w 0x1a6217844300d2 0x1a1421d83650005 0x110c0bc83870672 0x1a4214842f0052) (w 0x14221800106da 0x4400386e68003 0x5240c9400382d6 0x15d432080430eda)) (q (w 0x34c0eb80570e7a 0x12240198530800b 0x7040698005060a 0x2c403d400585d6) (w 0xafc002845d01ae 0x71c16d400585d6 0xafc03d845d029a 0x1a603187f08053))) (q (q (w 0xa2035c1550a81 0xaec17580050192 0xc940088250800b 0xdcc001807b0656) (w 0xe06b8043000a 0xe00180d70369 0x5d419081db0545 0x1bca014c06300b6)) (q (w 0x99417d839f01ae 0xdcc001802908a2 0x15c00282bf0576 0x6c132833c8053) (w 0xa40348057073e 0x70c16280050006 0x28413c40038032 0x15c156807a800b)))) (q (q (q (w 0x1a601986cc8053 0x8c403540b18142 0x14fa035c7bf02ee 0x1e0a058c0190162) (w 0x38e02b80b100e2 0x1607180050161 0x640e1803d0589 0x4ec18581d48163)) (q (w 0x70405380a507e2 0x6400283330126 0x48c03540058162 0x2c4002848680d7) (w 0x1b8c24340058382 0x14339848b08fa 0xc24180190a7e 0x1605881c1081e))) (q (q (w 0x2c400288050a7d 0x19406740058032 0xacc2284065857e 0x115c01d80470d5e) (w 0xc00282bf0032 0xfb4112845a8163 0x18c22881eb004e 0x2c404880650046)) (q (w 0xafc00184570076 0x42422e4003800a 0xc03d82bf019e 0x1b141224003800a) (w 0x642c8842908ba 0xafc002800300da 0x8415b845080cb 0xb5c001806d00ca)))))) (q (q (q (q (q (w 0xafc067839f0852 0x33a001c00500f6 0xc15f80050052 0x1606a831e8007) (w 0x201c184802181f6 0x117401e84728053 0x122424e82bf0386 0x1ea427a40658382)) (q (w 0x1ee24e80f308ba 0x108403d818509f5 0x2c6051807b893a 0x1224220809d0d95) (w 0x1ec24e81af0372 0x2c4140840280f7 0x1274079845d00ca 0x14c203dc4fd00f6))) (q (q (w 0x15d204ec00f0012 0x66c14940b182aa 0x5f4079807b00ca 0x39406d8328819f) (w 0x19410184ee81b7 0x652071c4f509fa 0x11ca074c0f300ca 0x12740d780e9019e)) (q (w 0x13d427d848909fa 0x33c014807a819f 0x97427a402981c6 0xdd440385be819f) (w 0x1ee014830900f6 0xa42738065019d 0x84c05a402980f6 0x3843e981a3027a)))) (q (q (q (w 0x49c2988023092a 0x34c3f2848f06b2 0x14c43dc80fb0936 0x9842ba406581a6) (w 0x127a032c0fb00ca 0x1044248832d0bba 0x4402887a70652 0x34c2ba87ed02f2)) (q (w 0x113403286e680a3 0x1ddc089858280cb 0x52434d80e50a82 0x34c24a81c9060a) (w 0x146226806500a2 0x16ec02881d70eb5 0x196226805101a6 0x1f4c0a3868304bd))) (q (q (w 0x34c24a806501ea 0x113402881d70ab6 0x194008857480cb 0x113402881d702d6) (w 0x1440eb828480cb 0x2f2032c44d00ca 0x190403dc4790376 0x176402881250012)) (q (w 0x2d622680d300ca 0x39407086b50b0d 0x4ac2c481070282 0x2d622680d3016a) (w 0x1ddc1aa8149062d 0x6409e813f0936 0x1940288499089a 0x113405a8031016a))))) (q (q (q (q (w 0x104c1ac841e8063 0x196282851a80a3 0x2d620b82430849 0x185438f82990c02) (w 0x33e209803b0832 0xd7401d81f10849 0x1fa071c41b083a 0x38c2b4821704fa)) (q (w 0x185420982ab0ada 0xd5420f407f8832 0x33a03fc41d00fe 0x15a420d841f06ae) (w 0x104c2b6807f0432 0x1fe15584190c2a 0x19621180650051 0x105c21280030169))) (q (q (w 0xa9c03286ad016b 0x106c03f83630832 0x8fc0144065883e 0x33e03f841f06b2) (w 0x33c11682990d71 0x19415582af0832 0xbd40424065884a 0x194042c1c1081e)) (q (w 0x1fc10a841c80cb 0x1960328425010a 0xf4a03fc1c30821 0x1fe03f840d0ede) (w 0x14a042c05b000d 0x104a067c07f069e 0xd6420d801705e6 0x107c067835706b6)))) (q (q (q (w 0x2742f940cf80fe 0x107400b841301fa 0x10641aa835b06b2 0xad437e807c81c7) (w 0x33c071805281cb 0x194072841f00fe 0x186030802880cb 0x106a03fc0930d65)) (q (w 0x12423840cf86f6 0xe7421240e3883e 0xe7425640e5883a 0xe7427140e9896a) (w 0x3a607481eb0f6a 0xa2075c301095d 0x9b401440f38b06 0x4160a5802881fb))) (q (q (w 0xa2083c3830051 0xc140144109870a 0x44e1b981d68217 0xa2091c37d0051) (w 0x9ac014412584d2 0x4f61b982748267 0xc2209fc14d0051 0x1adc014414786e6)) (q (w 0x52e32080288293 0xa20a6c6b90051 0xdcc37341598a2a 0x57e387802882b7) (w 0xa20b1c22d0051 0x19ec014416b8506 0x5de3d6802882df 0xa20c0c7070051))))))))) (q (q (q (q (q (q (q (q (w 0xdcc3ea41838fb6 0x6563408028830b 0xa20cdc7370051 0x181c014419f8cb6) (w 0x47608e80288347 0xa20d5c3730b7d 0xdcc30741af8d5a 0x6e61b9865e836b)) (q (w 0x6220d2c1a50051 0x634014418986e6 0x37606e8028831b 0xaf20a8c37302a1) (w 0xdcc1a441bb86e6 0x71e1b983748387 0xa20e4c3730569 0xdcc16941cd841e))) (q (q (w 0x75e1b9829683ab 0xa20edc2f90051 0x934014416d82da 0xa6377802883e3) (w 0x17d20fbc18b090d 0x7ec39c420b8066 0x7ec0a9805283f7 0xb94105853104fa)) (q (w 0xcc3c68077058a 0xd8400b4085810a 0xc22941fb8786 0x201a105c461002e) (w 0x25c104420f8216 0x85605784308423 0x110a10bc3a70351 0xbb210cc4050132)))) (q (q (q (w 0x752113c1c303e2 0x70c03b8397051e 0xd9c011814b047a 0xcc226800b0012) (w 0x182c01383f304a6 0x640f9815083ab 0xcd40b841f380ee 0x7cc0b68499023e)) (q (w 0x3c40118019044e 0xfcc1298033089a 0x64029860b004e 0x182c019844d06ce) (w 0x16dc208411f83aa 0x121a0b8c49f08ca 0x3ec08941d586b2 0x14a089c2050242))) (q (q (w 0x44c0a981c705d6 0xc27040218042 0x7424040038992 0x2ec2eb86d50382) (w 0xe00180bf0182 0xd5c26d401d80a6 0x44c0bf84d68227 0x484120815e8243)) (q (w 0xc0f28315061e 0xd7c26c415f8992 0x44c3ab84a90f66 0x15e41cf800300a6) (w 0x132406080bf0176 0xb743be411382be 0x60418e873482bf 0x5c26d86550952))))) (q (q (q (q (w 0x15dc23682c909be 0xe740c1819509b2 0x48400e869506d2 0xc5418781130af2) (w 0x2ec189831103c6 0xe00180bf0182 0x74200ec05d0369 0x9ec00f40bb8bb6)) (q (w 0xd5c265401f83c2 0x166c1c540bf899e 0x158416586ea8183 0xe402c813d05ee) (w 0x3ec0a781768227 0x179c15c82670686 0x3c00887d7025a 0x44c099825b0072))) (q (q (w 0xac2089c0030ada 0x224127822300c2 0x95412d829b003e 0x8dc01d811304fe) (w 0xc2b681330946 0x8a200fc2f7001e 0x98c023801f03d2 0xc2b681250036)) (q (w 0xec2cd81de803f 0x5c2044c133046e 0x172419b80950d42 0x4285805300fa) (w 0xd4008867d02c6 0xbdc16280890da2 0x494099801b003e 0x15b41bf825b04b2)))) (q (q (q (w 0x8dc01d8113002e 0x1dc09e40018006 0xbdc00086c900b2 0x1640dc813c803f) (w 0x7c0d580c1006a 0x15c04f81130002 0x7e0d580528003 0x79a044c3910745)) (q (w 0xc2b640c18006 0x486001814c8227 0x58a061c0030185 0xc29541258006) (w 0x53600187e0827b 0x6ba0b1c0030345 0xc0d241718006 0x1d6001807482ef))) (q (q (w 0x7e20bfc0030a81 0xc17441818006 0x656001870a8307 0x19a2001c00300d5) (w 0x602035c3930002 0x1ae085806b02d6 0x5ae04e80370c35 0x4540ee826f0241)) (q (w 0x1840858323024a 0x2dc00987b6822b 0x3cc009c10b06a6 0x3ce08581150456) (w 0x49608a83e10241 0x4940f081fd0dad 0x5ba08ac1150216 0x3cc08a834103c2)))))) (q (q (q (q (q (w 0x9c424340f3824a 0x70c03b81aa822b 0x3e607c814c824b 0x12840d382c10a79) (w 0x5e402e817501f2 0x6ac09281c70736 0x5340668074829b 0x5e402e817501f2)) (q (w 0x1d60d581c70386 0x9c04982490941 0x1534045809300ea 0x9e092839b00b6) (w 0x49c14f810f0281 0x174068838f0a6a 0x9c00b80fb0b62 0x6ac0e383bf024a))) (q (q (w 0x9c0a881aa804f 0x9e0e181ab00ee 0x101a02ec07704ad 0x22c05384a10b5e) (w 0x5c03b80ed0776 0xe6c0d5802701f6 0x8c1df81c3038e 0x6ac03b80590122)) (q (w 0x11400a40278386 0xde419f80c2802b 0xa1a022c0fb0252 0x25c25040758f6a) (w 0x1c43a740cd888a 0x33606684a30126 0x13fc0668075098d 0x25c348844480eb)))) (q (q (q (w 0x1d2066c4a10126 0x26c22285c90152 0x70c07984a1012e 0x1d6066827d0946) (w 0x9f204bc0f304f9 0x3f407940a983b6 0x762066c1ff054a 0x1dc2076c1190a16)) (q (w 0x8d207cc1c1022a 0x118a08ac01b08fa 0x151417281c100d2 0x5540c940698032) (w 0x1d3424541258086 0xfc424180190076 0x118c07c8069014e 0x15d201dc2e50382))) (q (q (w 0x34c02b8763024a 0xb940e084630076 0x1d8a01dc0190a8a 0xb9423180cb0eda) (w 0x70401d80190a8a 0x6dc0ad810a80d3 0xec06580690ec6 0x70423180190a8a)) (q (w 0x16c08a406985ca 0x32c0ba8047009a 0x151417284630076 0x70424181c10032) (w 0x6601d80690c26 0x15c3dc820b0af6 0xee02b8535057e 0x1e02b80070031))))) (q (q (q (q (w 0x6403b82bf0416 0xec031801a808f 0x117c3f5846080b7 0xec02183d302f2) (w 0xafc023801901ba 0xb14003805700b6 0x66119800785ca 0xc9c01dc00700a5)) (q (w 0x11e00382428087 0x5a202dc00703ad 0x7fc0304063800e 0x14a034c0cd001e) (w 0x1c034852500ce 0xdc0fd803a80a7 0x16402984af027a 0x14e292806909da))) (q (q (w 0x19e285816b09c9 0x13da034c00705a9 0x8e401d40cb830a 0x4560bd829481f3) (w 0xea092c0070ff1 0x1c13b41298a4a 0x50600382b0827b 0x73a0a6c00703a5)) (q (w 0x1c00b4151800e 0x55600385b6802f 0x6fa0b4c00704b9 0x1c081416b800e) (w 0x5be00382028207 0x6a20bdc0070375 0x1c18c4181800e 0x7e003801e8327)))) (q (q (q (w 0x85a05dc0070175 0x1c14841a3800e 0xa6014805c800f 0x176014852501f1) (w 0x149406680670075 0x14c02e40678052 0xae202ec0670052 0x240298141013a)) (q (w 0x17401485250022 0x139410781528013 0xa6014812880a7 0xa202ec00900a6) (w 0x12bc02e801706ce 0xd5c10040098012 0x17631b803a8053 0xea033c39d0075))) (q (q (w 0x1dac00b41298746 0x6962ef803a8283 0x30a0d3c4e50325 0x61c095817501c2) (w 0x14c40ba80d101ee 0x5d602b80d10066 0x32a0c3c10b0335 0x133a065c18906b2)) (q (w 0x1cf20c4c4a706b2 0xbcc00b40b18162 0x6a61f1803a8337 0x6be2008095087d) (w 0xea0b4c16907f9 0x16418641b5804e 0x33405441b7801a 0x24c0db808e8153))))))) (q (q (q (q (q (q (w 0x6a400b40cd80b2 0x1643548033006a 0x63c08f81ae836f 0x23c045807100ca) (w 0x33402c80930d66 0x11e407784988117 0x63e07880230c16 0xfc41fa80ef07fd)) (q (w 0x5c078818f0136 0x23c011803300ca 0x16404986b30b8a 0x2a2077c08b019a) (w 0x9e02c81b7004e 0x5c01a83c90369 0x10ba054c0270066 0x25602083f3012a))) (q (q (w 0x16404980a9011d 0x26c0b482e08153 0x9c04780ef03e2 0x2a404584a300ca) (w 0x24c066807f00b2 0xaac183814880ff 0x1fc0cf80fd02e2 0x9e02c80270152)) (q (w 0x5fa03fc5bb002d 0x22e095812d01c2 0xe601c8001011d 0x5a024c04900c5) (w 0x36400b406381ea 0x11602280168153 0x128424b839f0031 0xea00cc493091e)))) (q (q (q (w 0x22c39e40cd812e 0x3661a2803a8117 0x22e06980b10115 0x5a058c10b0e49) (w 0x4ec0a640d382ea 0x22e045801681c3 0x1042064c10b0191 0x60424340ef850e)) (q (w 0x4c05b87bc81eb 0x86c06b80610f6e 0x4e064810b021a 0x13da05bc133030d) (w 0x66425a40c98302 0x4ee11c817a81fb 0x5a0a4c4e90075 0xe8427f402d805a))) (q (q (w 0x3f425741698916 0x5d615084b281fb 0x7a0bdc1d508f5 0xd64259401f87c6) (w 0x1d6c047417f89ee 0xa1a0c3c10b02ce 0x185c01d418f83d6 0x1e603c85608333)) (q (w 0x123423d836b07e1 0x3ee07d8016833f 0x5a068c0d1002d 0x35400b4037806e) (w 0xce019801681ab 0x5a093c127002d 0x4b400b412b8256 0x6be08c850a825b))))) (q (q (q (q (w 0x5a0dac1190b35 0x46408641b7848e 0x6e639c8016821b 0x5a0ddc6dd002d) (w 0x160400b40f781ee 0x70612f8016837f 0x5a0e3c693002d 0x1e5400b41cf8f86)) (q (w 0x74e3f2801683a3 0x5a0eac1190bd9 0x7d400b417782ee 0x7662d8801683af) (w 0x5a0edc3dd002d 0xe5400b41dd868e 0xe001801683bf 0x5a0f0c807002d))) (q (q (w 0xf400b415782ae 0x27604e8016807b 0x5a05dc1190175 0x21400b4005800a) (w 0x860108016810b 0x5a029c053002d 0xe400b41198ed2 0x5e03c80168073)) (q (w 0x752013c0270035 0x2bc2214079815a 0x62e0c5813c815b 0x1112023c0470925) (w 0x652057c17d015e 0x4f2039c03700e6 0x2940a0413d8666 0x3be3c780ee83c7)))) (q (q (q (w 0xb0c04182890211 0x7bc1a181bd029e 0x152416f82670426 0x6c09680f7049e) (w 0x3c00881830382 0xe405f806d00b2 0x28403986650f56 0x6bc272803702ca)) (q (w 0xec1a2813d001f 0x744070836e8073 0x6a036c2d10946 0x1b41a8818f02e2) (w 0x6ac25c81e3069e 0x1b6168817d0946 0x1b416881cb0971 0x10201cc039059a))) (q (q (w 0x1a4036c07303a2 0x36401c80930282 0x5c007803a80e7 0x1cc03480390126) (w 0x1b40c78350801f 0x128c1688141069e 0x9c049800f059a 0xbc2a5400f8072)) (q (w 0xbe003800e802f 0xa2034c0790945 0x31c19780690e26 0x6bc01782cd0972) (w 0x3e0078039004e 0x3e00781690292 0x4aa014c0330119 0x35401981d703da)))))) (q (q (q (q (q (w 0x5ea017c00f0d7a 0x6ac007803b0336 0xd640cd848e8073 0x852034c49b0362) (w 0xd640c5406d82fa 0x66c073817f00da 0x5d4117841280db 0x107c071872e80e7)) (q (w 0x9940a0807306b2 0x2840cd817f0312 0x2ba039c1b102ca 0x1ce03980ad0166) (w 0x1b4c19c806f09fd 0x16f40be84d302fe 0x1a40d8806d00e6 0x6c0078039028a))) (q (q (w 0xe2017c165005e 0x170c02840398362 0xe40bf81410196 0x9c049800f0336) (w 0x264203402f805e 0x72c2434039888a 0x146017848b08f2 0x14401781a30935)) (q (w 0x53408d80bc80d3 0x144017817d074e 0xe9c01780c900d2 0x3d4017405180a2) (w 0x133c17d81d480d3 0xf8c0c2844706ee 0x1a40a281b106b6 0x144013802f0356)))) (q (q (q (w 0x122c0d184f680a3 0x2a2017c02f00a2 0x17bc38040518216 0xb2c10d875b0182) (w 0x3cc05b8121021a 0x594007810b00a2 0xe8c07c400f805e 0x3c094402f801e)) (q (w 0xdc06a807e80d3 0xbc007806902a6 0xbc0da8128805f 0x26421e400f801e) (w 0x26c212402f87fe 0x5041704069880e 0xc0e9406d8126 0xb1402b80d1005a))) (q (q (w 0x3c1624003801e 0x1be01986cc805b 0xb401f80070005 0xb201fc0b10007) (w 0xb401f800302b6 0x7f401a8014807f 0x1c9402b84bd0e4e 0xe001803f005a)) (q (w 0x126c24c816f0941 0xfe019808a802b 0x1d341f8407380ae 0xc245847b0906) (w 0x1394069807a80f3 0x15c0e7407b8006 0x1214197819e80ff 0x34c03f80030916))))) (q (q (q (q (w 0x1f2c2904083805a 0xec1d5821f0aa2 0xc27280830006 0xb4069807f00f6) (w 0x1ec2d4803a80f7 0xb4069800309ca 0x11c4069819880f7 0xc272800f00f6)) (q (w 0x1be050806e80ff 0xfca041c003034d 0x127c19787a50e8a 0xc24d848f092e) (w 0x1e603c84868117 0x1e9403c800301f9 0x26e03f802d0116 0x6b41f580250eb9))) (q (q (w 0x139401d819d032e 0x1e404d807f0006 0xb43d280e70116 0x7dc05d402580fe) (w 0x22c3d280e7004a 0xea012c02d00fe 0x9404140798f16 0x94039802c804b)) (q (w 0x3ca039c0030352 0x6ac1d180250026 0x1282009c02d00e6 0x123c1f98499026a) (w 0x40416240258006 0xb12016c00f0026 0x892039c00f0116 0xec1b783510e26)))) (q (q (q (w 0x9c00180ab0046 0x8e00782c50126 0x8c02080e70325 0xb4009800309ca) (w 0xfa011c07b00e6 0xc40378041009a 0x3403081288063 0x24c055815b01ae)) (q (w 0x8c018800307c6 0xb4009800f058a 0xc4001801e807f 0x4c00782c50046) (w 0x39c079401f805a 0x104404a802500df 0x166401d40258026 0x94020806900de))) (q (q (w 0xc41f1803f003e 0xb140018023005a 0x1e200fc00f0026 0x13404c843f05e2) (w 0x139401682e10802 0x4c16280030936 0x18411d4023801e 0x2ac0ad80d7001a)) (q (w 0x1b417080eb01e2 0x126c24380230202 0xb140498003003e 0x1042001c00f0026) (w 0xa006c041012a 0x3ec001400f820a 0x7e03b80028027 0xa011c1a10005)))))))) (q (q (q (q (q (q (w 0x4fc001402580e2 0xc60318002805b 0xa01fc14b0005 0x5dc0014041836e) (w 0x1a6365800280c7 0xa036c1d90005 0x1424001406f83b6 0x1ce0c6800280e3)) (q (w 0xa03bc0dd0005 0x7740014079839a 0x1fe0f0800280f7 0xa041c1570005) (w 0xac001403d807a 0x22e04e80028057 0xa04ac15f0005 0x840014085810a))) (q (q (w 0x26e15680028043 0xa04ec11f0005 0x11400140ab8af6 0x260048002808b) (w 0xea001c0530005 0x17940dc405382ba 0x24c01440ad806e 0x134c1cf84fe815f)) (q (w 0x2ce011811c8163 0xdc047808b0159 0x11400881b8815b 0xa205bc037037e) (w 0x1c6c0604029803e 0x4cc16740bb8226 0xdc05d40bd85b2 0x25205dc0bd026e)))) (q (q (q (w 0x43c041807f0246 0x1bc036800b024e 0x4ea005c013008a 0x1fa40dd40458026) (w 0x116022813b028e 0xbbc074828701c9 0xb1401480a50076 0x7c05d800b064e)) (q (w 0x2e02280850036 0xdc03d82f7038d 0xc1c05981de8053 0x21405680b70052) (w 0x33a014c00b008a 0x6201bc1390d42 0xdc01d807d0d42 0xcc045812f0f0a))) (q (q (w 0x2c00982c50376 0xa402140138052 0x78c10440198026 0x15cc1ed820d031e) (w 0x21400d80190ae2 0x2e00980290016 0x2a009c0ef093d 0x22c08c4019815e)) (q (w 0x7c05680430053 0xde00580930032 0xda021c21105f9 0x6400f802904fa) (w 0x34c005c00b0126 0x8e4029800a8033 0xc01d400b8032 0x36a00cc2e30007))))) (q (q (q (q (w 0x2a404880410022 0x2c01880c30066 0x6fa008c00b000a 0x58408380030002) (w 0x14400780630112 0x2c00880b90042 0x66c01180188003 0x40108051000a)) (q (w 0x1c000c03d0016 0x160c084708007 0x16a003c19102a1 0x27424d400b87c6) (w 0x4600e802a801f 0x101a00cc0a70df1 0xe6c0e48477022a 0x7601d839b0942))) (q (q (w 0x741b380070b25 0x6400086c90142 0xbdc04f400780be 0x1c01a8719011a) (w 0x12843dd8406800f 0x6a41cd87670392 0x1c02b87190032 0x1e08881170002)) (q (w 0x1c000801f0015 0x760bc81c48017 0xec1ad816b0935 0x96c04f80168043) (w 0x7c0e18020802f 0x5c0788025001a 0x1c00f80010022 0x1e00580550016)))) (q (q (q (w 0x22005c7a90011 0x1640b140098eaa 0x13c103400d803e 0x340798497018e) (w 0x2aa006c0070002 0x3cc085816d02ce 0x1c006801b0026 0x3600a8465091e)) (q (w 0x23c06280a7040d 0x402b803f07ca 0x34003802d091e 0xd2c14384f6801b) (w 0x14943aa807c8023 0x34078816a8027 0x5600f80190002 0x34003800b0001))) (q (q (w 0x1ea4008400b80be 0x1ea420f40118002 0x2c00d80010022 0x34003801501e6) (w 0x24c038400b80be 0x129c0c784d28023 0x9c03a80ff073e 0x2d400083c90076)) (q (w 0x4407980010792 0x2e16280070016 0x177c01d804901c9 0x540a182e2802b) (w 0x2c00d805f034a 0xb1c0d240158002 0x56000800b002a 0x5403280090589)))))) (q (q (q (q (q (w 0x4088800d000e 0x1d541044009803e 0x562ef803b0a1e 0x400a820d0009) (w 0x16004800b001a 0x3403480430075 0x24000800b0bbe 0x72002c0050126)) (q (w 0x403b8173004a 0x340028007005a 0x23a004c00500ae 0x24c003805700f2) (w 0x127a002c0050012 0x10442328497024a 0x2e0b681948013 0x3601d839d0931))) (q (q (w 0x6c04381fd0205 0x1cc162810b00d6 0x10440038005046e 0x36250800d093e) (w 0x56403080df0f35 0x56003872903fa 0x5e0728755097d 0xb1400a800d0002)) (q (w 0x1c002823700e6 0x400a81b50076 0x7c005400d800a 0xd40ca400b800e) (w 0x4c0004019803e 0x1c11b8073058a 0x6bc01d80050032 0xb1a009c00d0002)))) (q (q (q (w 0x7c0404017802e 0x2400d803b04fa 0x1c002823700e6 0x4006849706ca) (w 0xd9400580468013 0x125c00484a10002 0x4c004c005001a 0x1cc00b80008017)) (q (w 0x240038005046e 0x2c02e40098016 0x26000800d0012 0x1c0048011012d) (w 0x400a81b50076 0xcdc0aa400b800a 0x400c80b100fa 0x8dc03982c5004e))) (q (q (w 0x2c0028009000e 0xa002c0090442 0x61a001c0050016 0x72c25f4005800e) (w 0x28c001400985de 0x172409880b08017 0x3e007877e801b 0x1600180a50009)) (q (w 0x4600180a500e1 0x2c008800d0589 0x4001800f01da 0x24163400d800a) (w 0x3c0068001034a 0xc05286d10006 0xfd410e83fc8013 0x10c2006c4010366))))) (q (q (w 0x26421f843b0606 0xba006c00d004e 0x334073803900ce 0x2400380050016) (w 0xc007800107c6 0x9c0068218800b 0x34025809a801b 0x2c0028003001e)) (q (w 0x29436880010012 0x1e43c240018006 0xc0038001009a 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h59 h67 h79 h95 h112 h126 h128 h136
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u34 Z1810 34),(R Z3914 u120 120),(R u67 (R u65 Z115 65) 67)⟩,⟨Z721,(R u98 Z2154 98),Z4058,Z721⟩,⟨(R (R Z1074 u69 69) u81 81),Z2512,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1407,(R (R Z2960 u123 123) u125 125),Z1407,Z1407⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1901 u69 69) u97 97),Z3937,(R (R Z298 u66 66) u69 69)⟩,⟨(R u112 (R u79 Z807 79) 112),(R (R Z2219 u111 111) u123 123),(R (R Z4078 u96 96) u126 126),(R u112 (R u79 Z807 79) 112)⟩,⟨(R Z1154 u151 151),Z2636,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1490,(R u63 Z3128 63),Z1490,Z1490⟩⟩,⟨⟨Z404,(R Z1984 u167 167),Z3958,Z404⟩,⟨(R u82 Z914 82),(R Z2300 u173 173),(R Z4120 u120 120),(R u82 Z914 82)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2736,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u63 Z1557 63),(R u63 Z3244 63),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z610,(R Z2060 u120 120),(R Z4033 u126 126),Z610⟩,⟨(R u82 Z1007 82),(R u112 Z2370 112),(R Z4152 u126 126),(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R u63 Z2821 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1739 98),Z3765,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u98 Z1836 98),Z3918,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u79 Z761 79),(R u98 Z2163 98),Z4062,(R u79 Z761 79)⟩,⟨(R u82 Z1107 82),(R (R Z2538 u81 81) u97 97),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1428,Z2965,Z1428,Z1428⟩⟩,⟨⟨(R u67 Z332 67),(R u98 Z1936 98),Z3943,(R u67 Z332 67)⟩,⟨(R u112 Z816 112),Z2233,Z4107,(R u112 Z816 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3138 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z522,(R Z2006 u111 111),Z4017,Z522⟩,⟨(R Z938 u3 3),Z2311,Z4126,(R Z938 u3 3)⟩,⟨Z1265,(R (R Z2750 u119 119) u125 125),Z1265,Z1265⟩,⟨(R u63 Z1568 63),Z3328,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z615,Z2093,Z4039,Z615⟩,⟨(R u82 Z1011 82),(R u63 Z2399 63),(R Z4156 u124 124),(R u82 Z1011 82)⟩,⟨(R (R Z1364 u59 59) u155 155),Z2872,(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩,⟨Z1746,Z3895,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u98 Z1841 98),(R Z3925 u96 96),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2191 u59 59) u171 171),(R Z4068 u96 96),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),(R u98 (R u82 Z2583 82) 98),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z3017 u124 124) u126 126),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩⟩,⟨⟨Z336,(R u98 Z1943 98),Z3949,Z336⟩,⟨(R u18 (R u1 Z836 1) 18),(R u112 Z2256 112),Z4111,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1190,(R (R Z2699 u120 120) u124 124),Z1190,Z1190⟩,⟨Z1507,Z3186,Z1507,Z1507⟩⟩,⟨⟨(R u67 Z546 67),Z2011,Z4023,(R u67 Z546 67)⟩,⟨(R u67 Z960 67),(R (R Z2326 u111 111) u125 125),Z4130,(R u67 Z960 67)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2789,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R (R Z1630 u64 64) u160 160),Z3496,(R (R Z1630 u64 64) u160 160),(R (R Z1630 u64 64) u160 160)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z2114 u73 73) u97 97),(R Z4046 u120 120),(R u79 Z647 79)⟩,⟨Z1046,(R u128 (R u112 Z2477 112) 128),(R Z4160 u124 124),Z1046⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2884 u64 64) u184 184),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u67 Z1779 67),Z3902,(R u67 Z1779 67),(R u67 Z1779 67)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z1881,Z3933,(R Z193 u66 66)⟩,⟨Z791,Z2198,(R Z4074 u96 96),Z791⟩,⟨Z1129,(R (R Z2615 u59 59) u179 179),Z1129,Z1129⟩,⟨(R Z1469 u157 157),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨(R u79 Z346 79),Z1963,Z3954,(R u79 Z346 79)⟩,⟨(R u82 Z907 82),(R Z2273 u124 124),Z4116,(R u82 Z907 82)⟩,⟨Z1200,(R Z2722 u181 181),Z1200,Z1200⟩,⟨Z1516,(R (R Z3201 u64 64) u190 190),Z1516,Z1516⟩⟩,⟨⟨(R u79 (R u67 Z556 67) 79),(R u112 Z2042 112),Z4029,(R u79 (R u67 Z556 67) 79)⟩,⟨Z970,(R u112 Z2356 112),Z4144,Z970⟩,⟨(R u82 Z1322 82),(R u63 Z2814 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3613,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u98 Z2145 98),(R Z4050 u96 96),(R (R Z669 u69 69) u73 73)⟩,⟨Z1058,(R u112 (R Z2483 u111 111) 112),(R (R Z4164 u120 120) u126 126),Z1058⟩,⟨Z1394,(R (R Z2935 u59 59) u185 185),Z1394,Z1394⟩,⟨Z1789,Z3908,Z1789,Z1789⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u34 Z1811 34),Z3915,(R u67 (R u65 Z116 65) 67)⟩,⟨Z723,(R u98 Z2157 98),Z4059,Z723⟩,⟨(R (R Z1075 u69 69) u81 81),Z2513,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z1412,(R (R Z2961 u123 123) u125 125),Z1412,Z1412⟩⟩,⟨⟨Z300,(R (R Z1903 u69 69) u97 97),(R Z3938 u124 124),Z300⟩,⟨(R u79 Z808 79),(R (R Z2221 u111 111) u123 123),Z4081,(R u79 Z808 79)⟩,⟨Z1156,(R (R Z2641 u119 119) u123 123),Z1156,Z1156⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3135 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z498,Z1985,(R Z3959 u124 124),Z498⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z2302 u173 173),Z4121,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1235,Z2745,Z1235,Z1235⟩,⟨(R u63 Z1560 63),(R u63 Z3245 63),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z611,Z2064,Z4034,Z611⟩,⟨(R u82 Z1008 82),(R Z2380 u126 126),Z4153,(R u82 Z1008 82)⟩,⟨(R u82 Z1334 82),(R u63 Z2823 63),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u98 Z1740 98),Z3774,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u98 Z1837 98),Z3922,(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2170,(R Z4063 u124 124),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u82 Z1108 82),(R (R Z2539 u81 81) u97 97),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1441 u96 96),Z2966,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R u67 Z333 67),(R u98 Z1937 98),Z3944,(R u67 Z333 67)⟩,⟨(R u112 Z818 112),(R u112 Z2250 112),Z4108,(R u112 Z818 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1500,(R u63 Z3139 63),Z1500,Z1500⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),(R (R Z2008 u111 111) u119 119),Z4018,(R u79 (R u67 Z543 67) 79)⟩,⟨Z948,Z2320,Z4127,Z948⟩,⟨Z1268,(R (R Z2752 u119 119) u125 125),Z1268,Z1268⟩,⟨(R u63 Z1571 63),Z3488,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z616,Z2096,Z4040,Z616⟩,⟨(R u82 Z1012 82),(R u128 (R u112 Z2473 112) 128),(R Z4157 u126 126),(R u82 Z1012 82)⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2880 u64 64) u184 184),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩,⟨Z1763,Z3896,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1852,Z3928,(R u67 (R u65 Z130 65) 67)⟩,⟨Z777,(R (R Z2193 u59 59) u171 171),(R Z4069 u96 96),Z777⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2586 82) 98),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),(R u98 Z1944 98),Z3950,(R u79 (R u67 Z343 67) 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2258,(R Z4112 u124 124),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1191,Z2700,Z1191,Z1191⟩,⟨Z1510,(R (R Z3198 u64 64) u190 190),Z1510,Z1510⟩⟩,⟨⟨(R u67 Z547 67),Z2021,Z4024,(R u67 Z547 67)⟩,⟨Z961,(R (R Z2328 u111 111) u125 125),(R Z4131 u124 124),Z961⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2805 u120 120) u126 126),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R (R Z1631 u64 64) u160 160),Z3498,(R (R Z1631 u64 64) u160 160),(R (R Z1631 u64 64) u160 160)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z2115 u73 73) u97 97),Z4047,(R u79 Z648 79)⟩,⟨Z1048,(R u128 (R u112 Z2478 112) 128),(R Z4161 u126 126),Z1048⟩,⟨(R (R Z1390 u95 95) u123 123),Z2912,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1780,(R Z3903 u96 96),Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1886,Z3934,(R u1 Z206 1)⟩,⟨Z794,Z2200,(R (R Z4075 u96 96) u120 120),Z794⟩,⟨Z1136,(R (R Z2616 u59 59) u179 179),Z1136,Z1136⟩,⟨(R Z1470 u157 157),(R u63 Z3125 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z399,(R Z1979 u167 167),Z3955,Z399⟩,⟨(R u82 Z909 82),Z2276,Z4117,(R u82 Z909 82)⟩,⟨Z1202,(R Z2726 u181 181),Z1202,Z1202⟩,⟨Z1534,(R u63 Z3238 63),Z1534,Z1534⟩⟩,⟨⟨(R u79 Z557 79),(R u112 Z2046 112),(R Z4030 u120 120),(R u79 Z557 79)⟩,⟨(R u82 Z997 82),(R u112 Z2357 112),(R Z4146 u120 120),(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),(R u63 Z2815 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1735 98),Z3632,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z671,(R u98 Z2148 98),Z4053,Z671⟩,⟨Z1064,Z2488,(R Z4165 u124 124),Z1064⟩,⟨Z1400,(R (R Z2938 u59 59) u185 185),Z1400,Z1400⟩,⟨(R u67 Z1790 67),Z3911,(R u67 Z1790 67),(R u67 Z1790 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u98 Z1826 98),(R Z3916 u124 124),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u79 Z751 79),(R u98 Z2160 98),Z4060,(R u79 Z751 79)⟩,⟨Z1076,Z2525,Z1076,Z1076⟩,⟨Z1413,(R Z2963 u125 125),Z1413,Z1413⟩⟩,⟨⟨Z310,(R u34 Z1916 34),(R Z3939 u126 126),Z310⟩,⟨(R u112 (R u79 Z810 79) 112),(R (R Z2222 u111 111) u123 123),Z4103,(R u112 (R u79 Z810 79) 112)⟩,⟨(R Z1176 u95 95),(R (R Z2642 u119 119) u123 123),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3136 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1988,(R Z3960 u126 126),(R (R Z510 u66 66) u73 73)⟩,⟨Z917,Z2307,(R Z4122 u124 124),Z917⟩,⟨Z1248,(R (R Z2747 u119 119) u125 125),Z1248,Z1248⟩,⟨(R u63 Z1562 63),(R u63 Z3246 63),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z613,Z2076,(R Z4035 u96 96),Z613⟩,⟨(R u82 Z1009 82),(R u63 Z2394 63),(R Z4154 u120 120),(R u82 Z1009 82)⟩,⟨Z1341,(R u63 Z2824 63),Z1341,Z1341⟩,⟨(R u98 Z1742 98),Z3854,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u98 Z1839 98),Z3923,(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2175,(R Z4064 u126 126),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R u34 (R u18 Z2551 18) 34),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1442 u96 96) u124 124),Z2977,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1938 98),Z3945,(R u79 Z334 79)⟩,⟨(R u112 Z821 112),Z2253,Z4109,(R u112 Z821 112)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2647,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1503,(R u63 Z3140 63),Z1503,Z1503⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z2009 u111 111) u119 119),(R Z4019 u96 96),(R u79 Z544 79)⟩,⟨(R u67 Z951 67),(R (R Z2323 u111 111) u125 125),Z4128,(R u67 Z951 67)⟩,⟨Z1274,Z2753,Z1274,Z1274⟩,⟨(R (R Z1628 u64 64) u160 160),Z3491,(R (R Z1628 u64 64) u160 160),(R (R Z1628 u64 64) u160 160)⟩⟩,⟨⟨Z618,Z2102,Z4043,Z618⟩,⟨Z1023,(R u128 (R u112 Z2475 112) 128),(R Z4158 u120 120),Z1023⟩,⟨Z1369,(R (R Z2881 u64 64) u184 184),Z1369,Z1369⟩,⟨Z1777,Z3900,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1866,Z3929,(R u67 Z139 67)⟩,⟨Z788,(R (R Z2195 u59 59) u171 171),(R Z4072 u96 96),Z788⟩,⟨(R u82 Z1119 82),(R u98 (R u82 Z2587 82) 98),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1447,(R (R (R Z3093 u59 59) u64 64) u188 188),Z1447,Z1447⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),(R u98 Z1948 98),Z3951,(R u79 (R u67 Z344 67) 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2262 112),(R Z4113 u126 126),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1192,Z2709,Z1192,Z1192⟩,⟨Z1513,(R (R Z3199 u64 64) u190 190),Z1513,Z1513⟩⟩,⟨⟨Z548,(R u112 Z2039 112),Z4027,Z548⟩,⟨(R u67 Z962 67),Z2329,(R Z4132 u126 126),(R u67 Z962 67)⟩,⟨(R u82 Z1316 82),(R u63 Z2808 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1632 u64 64) u160 160),Z3521,(R (R Z1632 u64 64) u160 160),(R (R Z1632 u64 64) u160 160)⟩⟩,⟨⟨Z654,(R (R Z2116 u73 73) u97 97),(R Z4048 u124 124),Z654⟩,⟨Z1051,(R u128 (R u112 Z2480 112) 128),(R Z4162 u120 120),Z1051⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2933 u59 59) u185 185),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u67 Z1781 67),Z3906,(R u67 Z1781 67),(R u67 Z1781 67)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1892,Z3935,(R u1 Z211 1)⟩,⟨(R u79 Z804 79),Z2205,(R Z4076 u96 96),(R u79 Z804 79)⟩,⟨(R Z1151 u151 151),(R (R Z2619 u59 59) u179 179),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R Z1471 u157 157),(R u63 Z3126 63),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨Z400,(R Z1982 u167 167),Z3956,Z400⟩,⟨(R u82 Z910 82),(R Z2297 u173 173),Z4118,(R u82 Z910 82)⟩,⟨Z1211,Z2732,Z1211,Z1211⟩,⟨(R (R Z1548 u96 96) u126 126),(R u63 Z3239 63),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩⟩,⟨⟨(R u67 Z558 67),(R u112 Z2052 112),Z4031,(R u67 Z558 67)⟩,⟨(R u82 Z998 82),(R u112 Z2359 112),Z4148,(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),(R u63 Z2817 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1736 98),Z3639,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z719,(R u98 Z2151 98),Z4054,Z719⟩,⟨(R (R Z1070 u69 69) u81 81),Z2499,(R Z4166 u126 126),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1401,Z2958,Z1401,Z1401⟩,⟨(R u67 Z1791 67),Z3912,(R u67 Z1791 67),(R u67 Z1791 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u98 Z1827 98),(R Z3917 u126 126),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u79 Z752 79),(R u98 Z2161 98),(R Z4061 u120 120),(R u79 Z752 79)⟩,⟨(R u82 Z1103 82),(R (R Z2537 u81 81) u97 97),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1423,(R (R Z2964 u123 123) u125 125),Z1423,Z1423⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),(R u98 Z1932 98),Z3941,(R u79 (R u67 Z331 67) 79)⟩,⟨(R u112 (R u79 Z812 79) 112),Z2223,Z4104,(R u112 (R u79 Z812 79) 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2644 u123 123),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3137 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z512,(R (R Z2005 u111 111) u119 119),Z3995,Z512⟩,⟨Z935,Z2309,(R Z4123 u126 126),Z935⟩,⟨Z1262,(R (R Z2748 u119 119) u125 125),Z1262,Z1262⟩,⟨(R u63 Z1566 63),(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z614,Z2091,Z4038,Z614⟩,⟨(R u82 Z1010 82),(R u63 Z2396 63),Z4155,(R u82 Z1010 82)⟩,⟨(R (R Z1363 u59 59) u155 155),(R u63 Z2826 63),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3866,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u98 Z1840 98),Z3924,(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2183,(R Z4067 u96 96),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2577 82) 98),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1443 u96 96) u124 124),Z2978,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1942 98),(R Z3946 u96 96),(R u79 Z335 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 Z2254 112),(R Z4110 u120 120),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,Z2652,Z1182,Z1182⟩,⟨Z1504,Z3184,Z1504,Z1504⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z2010 u111 111) u119 119),Z4022,(R u79 Z545 79)⟩,⟨Z952,(R (R Z2325 u111 111) u125 125),(R Z4129 u120 120),Z952⟩,⟨(R (R Z1282 u73 73) u81 81),Z2755,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R (R Z1629 u64 64) u160 160),Z3495,(R (R Z1629 u64 64) u160 160),(R (R Z1629 u64 64) u160 160)⟩⟩,⟨⟨Z628,(R (R Z2112 u73 73) u97 97),Z4045,Z628⟩,⟨Z1038,(R u112 Z2476 112),Z4159,Z1038⟩,⟨(R Z1388 u95 95),(R (R Z2883 u64 64) u184 184),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1778,Z3901,Z1778,Z1778⟩⟩⟩,⟨⟨⟨Z185,Z1880,Z3930,Z185⟩,⟨Z789,(R (R Z2196 u59 59) u171 171),(R Z4073 u96 96),Z789⟩,⟨(R u82 Z1120 82),Z2594,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1456,(R (R (R Z3094 u59 59) u64 64) u188 188),Z1456,Z1456⟩⟩,⟨⟨(R u67 Z345 67),Z1958,Z3953,(R u67 Z345 67)⟩,⟨(R u82 Z906 82),(R u112 Z2267 112),Z4114,(R u82 Z906 82)⟩,⟨Z1197,(R Z2721 u181 181),Z1197,Z1197⟩,⟨Z1515,(R (R Z3200 u64 64) u190 190),Z1515,Z1515⟩⟩,⟨⟨(R u79 (R u67 Z555 67) 79),Z2041,Z4028,(R u79 (R u67 Z555 67) 79)⟩,⟨(R u67 Z963 67),Z2339,Z4142,(R u67 Z963 67)⟩,⟨(R u82 Z1319 82),(R u63 Z2811 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3525,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u79 Z660 79),(R u34 Z2134 34),(R Z4049 u126 126),(R u79 Z660 79)⟩,⟨Z1053,(R u128 (R u112 Z2481 112) 128),(R (R Z4163 u120 120) u124 124),Z1053⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2934 u59 59) u185 185),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u67 Z1782 67),Z3907,(R u67 Z1782 67),(R u67 Z1782 67)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1900 u69 69) u97 97),(R Z3936 u120 120),(R (R Z296 u66 66) u69 69)⟩,⟨(R u79 Z805 79),(R (R Z2217 u111 111) u123 123),(R (R Z4077 u96 96) u124 124),(R u79 Z805 79)⟩,⟨(R Z1153 u151 151),(R (R Z2620 u59 59) u179 179),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1479,(R u63 Z3127 63),Z1479,Z1479⟩⟩,⟨⟨Z401,(R Z1983 u167 167),(R Z3957 u120 120),Z401⟩,⟨(R u82 Z912 82),(R Z2299 u173 173),Z4119,(R u82 Z912 82)⟩,⟨Z1214,Z2733,Z1214,Z1214⟩,⟨(R (R Z1552 u96 96) u126 126),(R u63 Z3240 63),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩⟩,⟨⟨Z565,(R u112 Z2055 112),(R Z4032 u124 124),Z565⟩,⟨(R u82 Z1000 82),(R u112 Z2368 112),(R Z4150 u124 124),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R u63 Z2820 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1737 98),Z3756,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z720,(R u98 Z2152 98),Z4055,Z720⟩,⟨(R (R Z1072 u69 69) u81 81),Z2511,(R (R Z4167 u124 124) u126 126),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1404,(R (R Z2959 u123 123) u125 125),Z1404,Z1404⟩,⟨(R u67 Z1792 67),Z3913,(R u67 Z1792 67),(R u67 Z1792 67)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
