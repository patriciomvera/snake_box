import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 12685025441) (lf 3326245) (lf 1161964990027087878)) (node (lf 120409073901723) (lf 925793) (lf 3539307) (lf 120409073901723)) (node (lf 90067113590792198824411146) (lf 68725987057741) (lf 10603986974) (lf 90067113590792198824411146)) (node (lf 11437260579666835947558) (lf 1941613) (lf 128657222615126) (lf 11437260579666835947558))) (node (node (lf 1466523) (lf 1630279) (lf 3359035) (lf 1466523)) (node (lf 88521357615255) (lf 16443416787) (lf 3219847) (lf 88521357615255)) (node (lf 11879686285) (lf 6375989279) (lf 100067235512366) (lf 11879686285)) (node (lf 66524279136281) (lf 133605898215603) (lf 15435874400) (lf 66524279136281))) (node (node (lf 12282175639) (lf 50033081278475) (lf 3490127) (lf 12282175639)) (node (lf 10773348927599370633250) (lf 118761685827734) (lf 102264782405656) (lf 10773348927599370633250)) (node (lf 96218677297294) (lf 1908965) (lf 12214796342) (lf 96218677297294)) (node (lf 11584834534455804051498) (lf 1693419988130267192) (lf 15435956326) (lf 11584834534455804051498))) (node (node (lf 1269787) (lf 13758980237) (lf 3162467) (lf 1269787)) (node (lf 126456052433063) (lf 12765570287955625000986) (lf 102265050841116) (lf 126456052433063)) (node (lf 133603213631667) (lf 66527500754985) (lf 983107) (lf 133603213631667)) (node (lf 68723570860061) (lf 3350935) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 5033385995) (lf 1515697) (lf 3408175) (lf 5033385995)) (node (lf 1279072875734867994) (lf 133605092925651) (lf 3441009) (lf 1279072875734867994)) (node (lf 129205167055019) (lf 121510733455517) (lf 10604118046) (lf 129205167055019)) (node (lf 101717107957927) (lf 68727060930605) (lf 14362312790) (lf 101717107957927))) (node (node (lf 10537345173) (lf 118211393167559) (lf 3522875) (lf 10537345173)) (node (lf 87971601793166) (lf 16443482325) (lf 3441021) (lf 87971601793166)) (node (lf 1360121175480811558) (lf 106993846205060452603936802) (lf 11677728814) (lf 1360121175480811558)) (node (lf 12416639157) (lf 1099011914909499570) (lf 983136) (lf 12416639157))) (node (node (lf 118209782161559) (lf 129206509478091) (lf 3424599) (lf 118209782161559)) (node (lf 125356406571176) (lf 66526963769431) (lf 119856968712216) (lf 125356406571176)) (node (lf 1466419) (lf 1612345848116297798) (lf 119859250413626) (lf 1466419)) (node (lf 103916399648939) (lf 1711436585663037532) (lf 15704391786) (lf 103916399648939))) (node (node (lf 32437539397643) (lf 113813078204559) (lf 3408231) (lf 32437539397643)) (node (lf 11879653543) (lf 121510733373595) (lf 15369207836) (lf 11879653543)) (node (lf 12685058227) (lf 128108407095464) (lf 15369617486) (lf 12685058227)) (node (lf 12685107373) (lf 3514795) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 13825720463) (lf 581699) (lf 3162419) (lf 13825720463)) (node (lf 8117414157133615939724) (lf 14698602707) (lf 3391859) (lf 8117414157133615939724)) (node (lf 1417261) (lf 6510338135) (lf 12214255651) (lf 1417261)) (node (lf 828762948696850582) (lf 7584194665) (lf 126458467762266) (lf 828762948696850582))) (node (node (lf 17044108140551) (lf 126457663258823) (lf 3195205) (lf 17044108140551)) (node (lf 10805829789) (lf 52232775720983) (lf 3408255) (lf 10805829789)) (node (lf 1360121175480811558) (lf 128658297356515) (lf 113261912113206) (lf 1360121175480811558)) (node (lf 101717107875993) (lf 66528306159669) (lf 917605) (lf 101717107875993))) (node (node (lf 118209782210711) (lf 128657491853515) (lf 3490139) (lf 118209782210711)) (node (lf 56628540203047) (lf 66526426865689) (lf 126454038577176) (lf 56628540203047)) (node (lf 11289668611578937106466) (lf 128108608643271) (lf 126456320278586) (lf 11289668611578937106466)) (node (lf 103366643761306) (lf 778303) (lf 16241279088) (lf 103366643761306))) (node (node (lf 50031738740763) (lf 6510207053) (lf 3539303) (lf 50031738740763)) (node (lf 15637881001) (lf 120410617757850) (lf 10469965852) (lf 15637881001)) (node (lf 12685058197) (lf 1630362445917470762) (lf 133054732320846) (lf 12685058197)) (node (lf 4228341815) (lf 3490077) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 1466517) (lf 1459221260487196738) (lf 3473719) (lf 1466517)) (node (lf 10551960982613777399830) (lf 6241820755) (lf 3375481) (lf 10551960982613777399830)) (node (lf 12684992683) (lf 6376087631) (lf 15704342563) (lf 12684992683)) (node (lf 100617260679318) (lf 1666395641519816786) (lf 14630715482) (lf 100617260679318))) (node (node (lf 30238650327047) (lf 15638143177) (lf 3342663) (lf 30238650327047)) (node (lf 352291) (lf 12617996333166656798742) (lf 3539327) (lf 352291)) (node (lf 96218744414351) (lf 860261) (lf 15369420854) (lf 96218744414351)) (node (lf 33539064487979) (lf 112434528969722038816768052) (lf 983141) (lf 33539064487979))) (node (node (lf 119307817394325) (lf 761933) (lf 3440993) (lf 119307817394325)) (node (lf 127005875364007) (lf 119311240331416) (lf 10201530392) (lf 127005875364007)) (node (lf 12550840499) (lf 127558852591782) (lf 12483231802) (lf 12550840499)) (node (lf 33539064504349) (lf 3195139) (lf 1015928) (lf 33539064504349))) (node (node (lf 14698127515) (lf 925775) (lf 3359083) (lf 14698127515)) (node (lf 58827831877675) (lf 53332555816989) (lf 102265185058846) (lf 58827831877675)) (node (lf 34638441930803) (lf 129758144512202) (lf 14362083414) (lf 34638441930803)) (node (lf 4228309023) (lf 3490079) (lf 4228309023) (lf 4228309023))))) (node (node (node (node (lf 4764917767) (lf 1548465) (lf 3162411) (lf 4764917767)) (node (lf 14698373275) (lf 1728595) (lf 3309933) (lf 14698373275)) (node (lf 102816082665643) (lf 68725987057693) (lf 15369224222) (lf 102816082665643)) (node (lf 11437260579666835947542) (lf 68727060930667) (lf 14362214486) (lf 11437260579666835947542))) (node (node (lf 1728667) (lf 56630687948871) (lf 3391803) (lf 1728667)) (node (lf 88521357615247) (lf 14832836821) (lf 3375485) (lf 88521357615247)) (node (lf 15906250925) (lf 1585320401457348696) (lf 102266258800686) (lf 15906250925)) (node (lf 66524279119897) (lf 134156727894226) (lf 15704342624) (lf 66524279119897))) (node (node (lf 14429659287) (lf 99739700883462732043010058) (lf 3162451) (lf 14429659287)) (node (lf 1417385) (lf 118211594469526) (lf 10201096216) (lf 1417385)) (node (lf 11879702701) (lf 1941733) (lf 12214829110) (lf 11879702701)) (node (lf 11584834534455804051482) (lf 1693419988130136120) (lf 133056342933606) (lf 11584834534455804051482))) (node (node (lf 17044376608779) (lf 15906611405) (lf 3309923) (lf 17044376608779)) (node (lf 1384489) (lf 12765570287955624935450) (lf 113260167282716) (lf 1384489)) (node (lf 16308953267) (lf 66528037642281) (lf 117661569302606) (lf 16308953267)) (node (lf 68723570810909) (lf 3416479) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 13691617421) (lf 1515681) (lf 3440943) (lf 13691617421)) (node (lf 103914654638229) (lf 133605361361107) (lf 3457393) (lf 103914654638229)) (node (lf 102266259734699) (lf 121510733389981) (lf 133051511095326) (lf 102266259734699)) (node (lf 101717107957911) (lf 110016382146554406048989228) (lf 14630518874) (lf 101717107957911))) (node (node (lf 99516339658901) (lf 127007486189767) (lf 3350935) (lf 99516339658901)) (node (lf 87971601760398) (lf 14832803989) (lf 3506557) (lf 87971601760398)) (node (lf 1360121175480811558) (lf 106994141352965631956762658) (lf 11677859886) (lf 1360121175480811558)) (node (lf 101717107974297) (lf 133605831098546) (lf 1015904) (lf 101717107974297))) (node (node (lf 12282224791) (lf 129207314800843) (lf 3490135) (lf 12282224791)) (node (lf 1368103) (lf 53332287348761) (lf 10201333784) (lf 1368103)) (node (lf 32439284441139) (lf 1612345848116297766) (lf 12483035194) (lf 32439284441139)) (node (lf 103916399583387) (lf 1711436585663037500) (lf 133056611369066) (lf 103916399583387))) (node (node (lf 50031738724379) (lf 13893189830) (lf 3424615) (lf 50031738724379)) (node (lf 12416524455) (lf 120960977617098) (lf 126454307012636) (lf 12416524455)) (node (lf 16443154611) (lf 1925227) (lf 126457662455886) (lf 16443154611)) (node (lf 12685107357) (lf 3547567) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 13825851535) (lf 614467) (lf 3359031) (lf 13825851535)) (node (lf 8117414157133615890572) (lf 16309215443) (lf 3424627) (lf 8117414157133615890572)) (node (lf 7315234859) (lf 6510338127) (lf 12482723875) (lf 7315234859)) (node (lf 101167352135846) (lf 202317723697256) (lf 128657491050586) (lf 101167352135846))) (node (node (lf 30238650343447) (lf 126458200129735) (lf 3293509) (lf 30238650343447)) (node (lf 10805829785) (lf 52232641470487) (lf 3441023) (lf 10805829785)) (node (lf 97318524510375) (lf 133056343867619) (lf 117659958689846) (lf 97318524510375)) (node (lf 12416622745) (lf 68727329415253) (lf 1876080) (lf 12416622745))) (node (node (lf 1253401) (lf 1679437) (lf 3318163) (lf 1253401)) (node (lf 100617059377319) (lf 66526963769369) (lf 128653061865496) (lf 100617059377319)) (node (lf 102816619602099) (lf 127008828350631) (lf 128655343566906) (lf 102816619602099)) (node (lf 846779546229620890) (lf 25636356158) (lf 983152) (lf 846779546229620890))) (node (node (lf 10671595675) (lf 7583948877) (lf 3178857) (lf 10671595675)) (node (lf 1400875) (lf 1810525) (lf 10469998620) (lf 1400875)) (node (lf 16443220149) (lf 1630362445917274154) (lf 13825409102) (lf 16443220149)) (node (lf 4228341807) (lf 3359007) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 1269911) (lf 1679561) (lf 3506487) (lf 1269911)) (node (lf 1288081174635470874) (lf 7852433491) (lf 3424633) (lf 1288081174635470874)) (node (lf 11611234445) (lf 6376087583) (lf 917539) (lf 11611234445)) (node (lf 1515577) (lf 1666395641519816754) (lf 14630748250) (lf 1515577))) (node (node (lf 47830836371463) (lf 1663051) (lf 3162443) (lf 47830836371463)) (node (lf 417827) (lf 12617996332616565440534) (lf 86871619387416) (lf 417827)) (node (lf 96768768688294) (lf 893029) (lf 126456051843126) (lf 96768768688294)) (node (lf 33539064487963) (lf 134705476960436) (lf 1876088) (lf 33539064487963))) (node (node (lf 119309428072601) (lf 893005) (lf 3490145) (lf 119309428072601)) (node (lf 100067236446375) (lf 51133398212635) (lf 10201563160) (lf 100067236446375)) (node (lf 133603213615283) (lf 127008761233574) (lf 12483264570) (lf 133603213615283)) (node (lf 68723570860085) (lf 3260675) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 120409073885339) (lf 7584096333) (lf 3391851) (lf 120409073885339)) (node (lf 32438747488267) (lf 68725718605909) (lf 113260301500446) (lf 32438747488267)) (node (lf 31339772796951) (lf 129758144512170) (lf 14362124374) (lf 31339772796951)) (node (lf 4228243487) (lf 3522847) (lf 4228243487) (lf 4228243487))))) (node (node (node (node (lf 4765048839) (lf 1548449) (lf 3309867) (lf 4765048839)) (node (lf 51129237069845) (lf 63228026216531) (lf 3285391) (lf 51129237069845)) (node (lf 129204361732267) (lf 68725718556701) (lf 126454441230366) (lf 129204361732267)) (node (lf 11437260579666835849238) (lf 68726792478765) (lf 133055269191766) (lf 11437260579666835849238))) (node (node (lf 1728691) (lf 12027664488512300269574) (lf 3473723) (lf 1728691)) (node (lf 88521357582479) (lf 16443449557) (lf 3391869) (lf 88521357582479)) (node (lf 15906349229) (lf 1859683) (lf 117659421818926) (lf 15906349229)) (node (lf 66524279021593) (lf 134156727894194) (lf 917600) (lf 66524279021593))) (node (node (lf 100615985504407) (lf 99740291179273090748661770) (lf 3277139) (lf 100615985504407)) (node (lf 1482921) (lf 1777753) (lf 113259898847256) (lf 1482921)) (node (lf 11879702697) (lf 2007269) (lf 113262180548666) (lf 11879702697)) (node (lf 11584834534455803985946) (lf 1693419987324829752) (lf 15436021862) (lf 11584834534455803985946))) (node (node (lf 32437673631771) (lf 1695823) (lf 3342691) (lf 32437673631771)) (node (lf 3825541159) (lf 12765570287405265141786) (lf 119857237147676) (lf 3825541159)) (node (lf 16308986035) (lf 13282160193960349040680) (lf 119860592590926) (lf 16308986035)) (node (lf 68723570745373) (lf 3449251) (lf 68723570745373) (lf 68723570745373)))) (node (node (node (lf 113811198828687) (lf 1450145) (lf 3457327) (lf 113811198828687)) (node (lf 6936696433977169445004) (lf 14698586323) (lf 3482023) (lf 6936696433977169445004)) (node (lf 128654538801323) (lf 121510263619740) (lf 10604183582) (lf 128654538801323)) (node (lf 101717107859607) (lf 130307900154029) (lf 14630559834) (lf 101717107859607))) (node (node (lf 954862087519273109) (lf 127008023060679) (lf 3547567) (lf 954862087519273109)) (node (lf 87421510402190) (lf 1761367) (lf 3359103) (lf 87421510402190)) (node (lf 166030416928810) (lf 106994141370980030466244642) (lf 11677958190) (lf 166030416928810)) (node (lf 12416639145) (lf 2007157) (lf 15436914790) (lf 12416639145))) (node (node (lf 14429708439) (lf 119860593524939) (lf 3359067) (lf 14429708439)) (node (lf 30239724216359) (lf 66526426882073) (lf 10201374744) (lf 30239724216359)) (node (lf 63225878454323) (lf 1612345848116068390) (lf 12483076154) (lf 63225878454323)) (node (lf 103366643826858) (lf 1711436585662906428) (lf 15704457322) (lf 103366643826858))) (node (node (lf 32437673615371) (lf 13893189774) (lf 3457383) (lf 32437673615371)) (node (lf 15637749927) (lf 120960977617050) (lf 10469900316) (lf 15637749927)) (node (lf 12685090997) (lf 59930564976683) (lf 128656685744206) (lf 12685090997)) (node (lf 12685058205) (lf 3383707) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 1237141) (lf 680003) (lf 3408183) (lf 1237141)) (node (lf 1302559) (lf 16309248211) (lf 3539315) (lf 1302559)) (node (lf 7315365933) (lf 6510338079) (lf 14630469667) (lf 7315365933)) (node (lf 101167352135830) (lf 1990771) (lf 14630649946) (lf 101167352135830))) (node (node (lf 47830836387863) (lf 14564270279) (lf 3342661) (lf 47830836387863)) (node (lf 10805813401) (lf 12617996333166656897094) (lf 3473791) (lf 10805813401)) (node (lf 97318524510351) (lf 133056612303075) (lf 119858981978166) (lf 97318524510351)) (node (lf 12416524441) (lf 68727597867093) (lf 16241279077) (lf 12416524441))) (node (node (lf 5973155865) (lf 630859) (lf 3375457) (lf 5973155865)) (node (lf 127005338443943) (lf 119311441764505) (lf 10201464856) (lf 127005338443943)) (node (lf 12282405043) (lf 127558852821190) (lf 12483166266) (lf 12282405043)) (node (lf 102816283967642) (lf 3162371) (lf 1015920) (lf 102816283967642))) (node (node (lf 102815008792731) (lf 7584096335) (lf 3309929) (lf 102815008792731)) (node (lf 32438747504683) (lf 53332555817045) (lf 95668115193886) (lf 32438747504683)) (node (lf 9002857885867424759956) (lf 1630361895557480490) (lf 13825441870) (lf 9002857885867424759956)) (node (lf 4228341791) (lf 3440927) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 1466519) (lf 1745101) (lf 3522871) (lf 1466519)) (node (lf 1288081174635470870) (lf 7852466261) (lf 3449251) (lf 1288081174635470870)) (node (lf 15906218155) (lf 6376054863) (lf 983075) (lf 15906218155)) (node (lf 66524279136309) (lf 1666395641519685682) (lf 827488) (lf 66524279136309))) (node (node (lf 47832447049751) (lf 50033081294923) (lf 3342667) (lf 47832447049751)) (node (lf 811043) (lf 118761685926086) (lf 10200834072) (lf 811043)) (node (lf 96768768688270) (lf 958565) (lf 128655075131446) (lf 96768768688270)) (node (lf 33539064422427) (lf 66527500640313) (lf 1876092) (lf 33539064422427))) (node (node (lf 828750302635278484) (lf 14832738507) (lf 3514795) (lf 828750302635278484)) (node (lf 126455515512999) (lf 50033349713947) (lf 86871887822876) (lf 126455515512999)) (node (lf 16308936883) (lf 1908841) (lf 786499) (lf 16308936883)) (node (lf 33539064438813) (lf 3293443) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 12550660251) (lf 794701) (lf 3441003) (lf 12550660251)) (node (lf 58827831894059) (lf 68725718605853) (lf 117658348077086) (lf 58827831894059)) (node (lf 31339772698647) (lf 129758144315562) (lf 15369683030) (lf 31339772698647)) (node (lf 12685090977) (lf 3178789) (lf 12685090977) (lf 12685090977))))) (node (node (node (node (lf 2885902347) (lf 12416589985) (lf 3359023) (lf 2885902347)) (node (lf 51131384569883) (lf 12470404365078758056002) (lf 3375473) (lf 51131384569883)) (node (lf 129205167038635) (lf 68725718491165) (lf 128653464518686) (lf 129205167038635)) (node (lf 11437260579116744491030) (lf 68727060930637) (lf 14362280022) (lf 11437260579116744491030))) (node (node (lf 945853788618670228) (lf 12027736546106338197510) (lf 3506491) (lf 945853788618670228)) (node (lf 87971601793174) (lf 14564368533) (lf 3416479) (lf 87971601793174)) (node (lf 1433647) (lf 63229100089443) (lf 119858445107246) (lf 1433647)) (node (lf 11511025036863824265240) (lf 134156727763122) (lf 16241279072) (lf 11511025036863824265240))) (node (node (lf 118208171548823) (lf 120410416455883) (lf 3342675) (lf 118208171548823)) (node (lf 1482925) (lf 53332287348821) (lf 117657945423896) (lf 1482925)) (node (lf 97318457409704) (lf 1892455) (lf 117660227125306) (lf 97318457409704)) (node (lf 11584834533905444192282) (lf 68727329366077) (lf 15436054630) (lf 11584834533905444192282))) (node (node (lf 50029859676187) (lf 1504253957890457670) (lf 3359079) (lf 50029859676187)) (node (lf 7046897705) (lf 121510733439179) (lf 10469769244) (lf 7046897705)) (node (lf 7852236853) (lf 13282196226605860028456) (lf 13825212494) (lf 7852236853)) (node (lf 12685107381) (lf 3482023) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 11678236815) (lf 103366442483872) (lf 3522863) (lf 11678236815)) (node (lf 8117414157133615939732) (lf 133605361377491) (lf 3359091) (lf 8117414157133615939732)) (node (lf 128655344107691) (lf 6510338139) (lf 10604216350) (lf 128655344107691)) (node (lf 100617327796375) (lf 130307430383788) (lf 15369715802) (lf 100617327796375))) (node (node (lf 1237015) (lf 127008023109831) (lf 3178821) (lf 1237015)) (node (lf 88521357631641) (lf 52232775721043) (lf 3383707) (lf 88521357631641)) (node (lf 166030416928806) (lf 133606435250403) (lf 102266795671606) (lf 166030416928806)) (node (lf 12416639129) (lf 68727597867123) (lf 15705350250) (lf 12416639129))) (node (node (lf 14429905047) (lf 128656686547147) (lf 3391835) (lf 14429905047)) (node (lf 30239724199943) (lf 66526963769429) (lf 15369175064) (lf 30239724199943)) (node (lf 63225878470707) (lf 1612345298024710182) (lf 15369453626) (lf 63225878470707)) (node (lf 103366643826842) (lf 1711436585126035516) (lf 15704490090) (lf 103366643826842))) (node (node (lf 50029859659787) (lf 13893157006) (lf 3506535) (lf 50029859659787)) (node (lf 12416589993) (lf 120960977551514) (lf 133051376877596) (lf 12416589993)) (node (lf 16443187381) (lf 1630362445917470794) (lf 13825343566) (lf 16443187381)) (node (lf 12684992669) (lf 3522841) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 1269909) (lf 811075) (lf 3424567) (lf 1269909)) (node (lf 1288063580369010710) (lf 5973385299) (lf 3309941) (lf 1288063580369010710)) (node (lf 11879686315) (lf 6376087639) (lf 786467) (lf 11879686315)) (node (lf 101167352037526) (lf 64329148424243) (lf 133055537627226) (lf 101167352037526))) (node (node (lf 47832447000599) (lf 15638012103) (lf 3211591) (lf 47832447000599)) (node (lf 319523) (lf 12617996333166656897046) (lf 3506559) (lf 319523)) (node (lf 97318524477583) (lf 827491) (lf 12214599734) (lf 97318524477583)) (node (lf 1531963) (lf 68727597867061) (lf 16242221170) (lf 1531963))) (node (node (lf 10330573028832560988180) (lf 7315497035) (lf 3408225) (lf 10330573028832560988180)) (node (lf 127005875314855) (lf 119311441666201) (lf 133051108442136) (lf 127005875314855)) (node (lf 133602945179827) (lf 127558852821158) (lf 133053390143546) (lf 133602945179827)) (node (lf 1548349) (lf 3187075) (lf 16241328242) (lf 1548349))) (node (node (lf 12550643867) (lf 794703) (lf 3342697) (lf 12550643867)) (node (lf 58827026571307) (lf 68725987057755) (lf 100066161770526) (lf 58827026571307)) (node (lf 1499191) (lf 129207851638955) (lf 119861129461846) (lf 1499191)) (node (lf 4228309039) (lf 3473695) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 1728663) (lf 125358554317000) (lf 3309881) (lf 1728663)) (node (lf 10551960982613777399830) (lf 14564368595) (lf 3187075) (lf 10551960982613777399830)) (node (lf 12685025453) (lf 6376054815) (lf 1015843) (lf 12685025453)) (node (lf 66524279136297) (lf 1666395090623021106) (lf 1876064) (lf 66524279136297))) (node (node (lf 10671562903) (lf 58829979639883) (lf 3457359) (lf 10671562903)) (node (lf 434221) (lf 118761685926038) (lf 100065759117336) (lf 434221)) (node (lf 96768768655502) (lf 1876195) (lf 12214730806) (lf 96768768655502)) (node (lf 32439015923739) (lf 1693419988130267224) (lf 128658296356966) (lf 32439015923739))) (node (node (lf 972878684850667668) (lf 15906480331) (lf 3539297) (lf 972878684850667668)) (node (lf 126456052383911) (lf 12765570287955625001034) (lf 100066027552796) (lf 126456052383911)) (node (lf 12550856883) (lf 66528037642343) (lf 917571) (lf 12550856883)) (node (lf 68723570860077) (lf 3326211) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 14698143899) (lf 925773) (lf 3457387) (lf 14698143899)) (node (lf 58827026554891) (lf 68725987057749) (lf 119857371365406) (lf 58827026554891)) (node (lf 30239992635415) (lf 129207784521898) (lf 126458199326806) (lf 30239992635415)) (node (lf 1548473) (lf 3309861) (lf 1548473) (lf 1548473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ca2edc28f0579 0x17762e985a904ea 0x177e11482930579 0xfca233c4af08cd) (w 0x127420543f3895e 0x10c15f45e188d6 0x16841af85a88bc7 0x179e16984d08bcb)) (q (w 0x174c2d282d309a9 0x17142f385a08bd3 0x17ae24e849a8bcf 0x122624d849d0911) (w 0xb0a2f6c0710a95 0xb5c10f45ef8526 0x101e257840685af 0x126e24d849d08b1))) (q (q (w 0x15422f8c35f077d 0xeaa2f9c59100e2 0xfcc22a45f5803a 0x12de25b83d287e7) (w 0x2742fbc3f907d2 0xfb425683d28bf3 0x12622fec4990bf7 0x12bc25645ff895e)) (q (w 0x1262256c3d308aa 0x17c41a4860188ce 0x12bc210460386be 0x181614085c08843) (w 0x11b2303c2810a11 0x182e1a7860987ce 0x104a306c5fd0be1 0x92c17544138bfe)))) (q (q (q (w 0x183e2fe83c08bff 0xda2308c22f04d5 0x58c0ca461381da 0xa042e446158082) (w 0xfee1f583fa8c2f 0x4aa30cc1090281 0x5840ca461b81a2 0x187e14085948c3b)) (q (w 0x18862ca82f909d9 0x188e206848d07ed 0x1896055801b0151 0x152c313c2810aa9) (w 0x17f62fe83c28c53 0x15da315c1f30261 0xbb2316c30f0622 0xc5c2c5462f80fe))) (q (q (w 0x26a316c62d0af2 0xc5427f463180e2 0xc6c2804633861e 0x1042319c6330b16) (w 0xa941d14411893e 0xeea31ac289057e 0x76c1e5416f82de 0xd8c1c94637876e)) (q (w 0x122624483928c73 0xd5a31dc20b0155 0x129c22b463d81b2 0x34054463f894a) (w 0x116e22e845a8c83 0x110221fc48d087d 0xf9420b444188ba 0x105e0f884f887cb))))) (q (q (q (q (w 0x1154226c4af0899 0x191625384228c87 0x100410c83e10869 0x12ce25983d28c8f) (w 0x103216bc2d505ad 0xc742bc464987ce 0xfc053431d8626 0x128a326c0b30c97)) (q (w 0x342944407880e 0x34292464f8ace 0x194632783110ac6 0x149629283110a51) (w 0x194e2cf830f0b1d 0x19562d5830f0b35 0x112232bc4130309 0xfd61fa8449893a))) (q (q (w 0x103432cc48d0969 0x196e097840d87a6 0x4bc207c3eb081d 0x197e25384a48cbb) (w 0x3221f4c3e907f1 0x10bc10c457d8afa 0x198e2de80c88cc3 0xf8606083e10801)) (q (w 0x10060e880210399 0x1f432546658206 0xc7c18885008ccf 0x152c18885468cd3) (w 0x19b614882be8cd7 0x652337c00d0159 0x19ce05386718042 0x29a33ac6450829)))) (q (q (q (w 0xcbc1bd4677809a 0x19ee03f80a68cf3 0xfda227c4a7089d 0x3c13743f7887e) (w 0x13d40fa8522887f 0x7ec0f984f88cfb 0xd7c1a644f98cfa 0x15e418a84fc8cfb)) (q (w 0xc5428246698cd2 0xc9c283467f8b42 0xc9c2d146818a16 0x1a0e34083150b4e) (w 0x1a1628183150b3d 0x1a1e27380670b15 0x1a2619f83450745 0x7ec09786230139))) (q (q (w 0x34c0a2813e8d17 0x79c0a981cc8d1b 0x1a460af81948d1f 0xf9c24546938082) (w 0x16ac17e858a8917 0x4941be469589ce 0x12bc23c46978232 0x71234dc4990d33)) (q (w 0xbc234ec1e101fa 0x124a34fc23b0506 0x12bc2474493893a 0xf12350c487095f) (w 0xa042c146a38932 0x1a9e21084988d4b 0x162a354c0b1014d 0xf52355c5670632)))))) (q (q (q (q (q (w 0xb4c1e146ad893e 0x1ac625384908d5f 0x10541e182b10305 0x12441f683e30932) (w 0xf0a158c3d1091e 0xacc15781830826 0xabe1e882b1073a 0xd3a158c0fd0261)) (q (w 0xfa404b42b38196 0xf5c1ea8000812f 0xfb423c837087ab 0xf8e1d683ca87af) (w 0xf121f6c3af0739 0x43a23cc1850826 0x129c204448f822e 0x1592359c4230923))) (q (q (w 0x1aae355830f0626 0x1ad61e8814f038d 0x1aba1f5c3eb0851 0xcfc19944298342) (w 0x108621084a28667 0xf9c20c46af8386 0x1abe35783cc87cf 0x1cc34a84e703c2)) (q (w 0xf4403e854b029e 0x1ade03086330b56 0x16a40d080b30995 0x1aee13c85a48d73) (w 0x158a157c3af055d 0x92c35ec5670622 0x15ba35fc31d0c5a 0xd7c1e246c18502)))) (q (q (q (w 0xc4c18a84fa8d87 0x159c19085008d8b 0x18cc12586c58d8a 0x1b2614084d48d8f) (w 0x1b2e25d83150995 0x1b3629b831509ed 0x159a367c07f05e1 0xc7435e46d18d82)) (q (w 0x20c14882f08d7b 0x186e1e8861a8da7 0x1b56178801f014d 0x1b5e294831509e9) (w 0x141a36cc08305d9 0x11fa36dc5a3062a 0x1096212847f891a 0x152c07e86b506ea))) (q (q (w 0x47c09e448d8b4e 0x3a409e46dd8232 0x6041f3846c8dbf 0x7121f3c3d1069e) (w 0x11ea212c373084a 0x8ac13746e1894e 0x1b961f581c08dc7 0x152a23dc49108f5)) (q (w 0x1f4248c549061e 0xa042e846e780fe 0x168418785908dd3 0x168c18785928dd7) (w 0x110e24f84428ddb 0x15d221dc49f0875 0x1fc2cc46ef875e 0x1bce12582f08de3))))) (q (q (q (q (w 0xbba37ac383079d 0x1be617586f78046 0xb0c15f82350461 0x1bee14782f08463) (w 0x652235c49d08d5 0xd3224ec0dd01d6 0xa8c10f45e18bc2 0x1bfe006826c8dfb)) (q (w 0x2b2380c01b057d 0x1c16026870380fe 0xd2a317c25d0c5d 0x29a383c6c30c02) (w 0xf0a384c2bf0046 0x19d40c1470b859a 0x1c3623f83728ceb 0xe0c0968407079d))) (q (q (w 0x662203c3d101fa 0x1c3e010849d893a 0xf4435a814f0ce9 0x4356842e8ceb) (w 0x5cc1dd442f8432 0x1c460b081988d5b 0x1b0a323c6470181 0xcfc19846a78d4e)) (q (w 0x1c4e14782be8663 0xa2c17682a90745 0x1c56125826a8517 0x976178825d05d9) (w 0x1c5e18f80350131 0xcca38cc1610755 0x5540ca471b86a6 0x1c7e1d785fc8e3b)))) (q (q (q (w 0x12c2390c4ad0645 0xf4c16f844f889e 0x10ba16fc30f05ee 0xdba11ec23d0482) (w 0x7d404c442f8706 0x8bc161472380e2 0x1b7e36f81408e4b 0x190e17086430645)) (q (w 0x27e22e83f9013d 0x1c8a1fcc4350431 0x115c19144358bee 0xf4a391c4a5094e) (w 0xc0c39047278962 0x1cae17b87208e53 0x129625284a70961 0x1cb61e484b187a6))) (q (q (w 0x1482397c4a30795 0x13c15f452183f2 0xf4c32c846c8e63 0x19660b183a688db) (w 0xf4a399c01d057d 0x117422544b5896a 0x71c1f584b88897 0x8417641c787a6)) (q (w 0x1076216841c8e6b 0x1cde1e981830972 0x12261af84890be1 0x12961e984a50795) (w 0x64a39cc1e10385 0xa04294473b81ba 0xf404c452b8a56 0x116422482b68133))))))) (q (q (q (q (q (q (w 0x1cfe0d681928e7b 0xe361c6810b06fd 0x184e1aa861306b5 0x108e21184a70e4d) (w 0x10cc10c44a7838a 0xeac0b583ba8867 0x1174228416b8746 0x1d0601e818288a3)) (q (w 0x29a291c1f10a45 0x108c0e147438096 0x13d629084f48847 0x113e1e9844f05c1) (w 0xaf2290c1eb039d 0x32c1a54745845e 0x5be1a2816e8e8f 0xda21ddc3450775))) (q (q (w 0xd0c1c743698682 0x1ab615486ac871f 0x9121b2c33906c9 0x84c12142458426) (w 0xd9e19c83668487 0x5421dcc33d0771 0xcec1c541518176 0x85610a82868717)) (q (w 0x89a080c0b90201 0x84411242278422 0xa1e05e832a844b 0xcb2194c0bd0651) (w 0x1944334432b817a 0x2660fc8098865b 0x1caa109c2130479 0xc3c321423d861e)))) (q (q (q (w 0xf761ee80008c87 0x21efc3df0001 0xf6c00043d987b2 0xf6e1fe80c08003) (w 0x862060c3ff0181 0x12e41e942198862 0xfc622e83f087a7 0x11821f7c42d07dd)) (q (w 0x127c20143fd893e 0xf6625083d887ff 0x210cc4a10431 0x114c1ee4001890a) (w 0x100e229843287bb 0xa1a1efc42b07bd 0x85c1944287842e 0x85e10b832a8653))) (q (q (w 0xca2143c337050d 0xcdc10b4329866e 0xcae19f8334842f 0xcb219ac3450d59) (w 0xc7c04c431d863a 0xcb60f9869c8133 0x12721a2c06b0e71 0x464086442b803e)) (q (w 0x8c08cc1d5039e 0x10c601a809c885b 0x10ce1d282a10755 0x114e13383f70135) (w 0x43222ec25104d5 0x12da230c1d503d2 0xa0c1d3409f813e 0x127e21081c4890b))))) (q (q (q (q (w 0x12860b1804b0329 0x12e6117804d0bdd 0xb82234c65f08d1 0xe5c170444d889a) (w 0xe3a328c3cd068a 0xde41bf869d823a 0x1cae01b82b68d5b 0x4541c584030905)) (q (w 0x17c434d842e822b 0x12921c5c3af064e 0xe1c32344838706 0x92c35643878712) (w 0xbf40358650894b 0x19c17e82e08ca3 0x10ae012842a8d37 0xaf2356c3830791))) (q (q (w 0x5aa39cc2c1003e 0x8841604749865e 0x1c8e39183cc8e97 0x1ab2357c14f0d5d) (w 0x6402f46ad875e 0x1d3e1d683a48e9b 0x1d461ad823706ad 0xc8a3a9c03d0139)) (q (w 0x5cc1dd473d8e7a 0x1d56181832282e7 0x1ce2216c0250859 0x5840c94739845a) (w 0x1d3e192874e8eaf 0xc2e1858309043d 0xde41bf82630d39 0xe361c683788d3b)))) (q (q (q (w 0x17e23acc07905d9 0xffc080475b805e 0x124c1cc43ff87b6 0x57c0cc475d8966) (w 0x98c12f82ea8ebf 0x1d8e0b0873a8ec3 0x19423b2c24904d5 0x1a7437c465183c2)) (q (w 0x1da611783548ecf 0x18423b5c29f0bfd 0x4740854611848e 0xaa415085fe823b) (w 0x1cae165872a8543 0xbba3b3c24b0ecd 0xc113476d8616 0xb02001c2b7056a))) (q (q (w 0x89e3a2822f003e 0x17fa3b5c2a30ed5 0xf3237bc24b0dee 0x13c392463f8c7e) (w 0x1dc61d783cc8edf 0x10da24dc49b0645 0x125c1dc42198432 0xd741ac43b98806)) (q (w 0x12dc22882e2892f 0x59c14e83b88ee7 0xee6149873082cf 0x59e1e781670791) (w 0x1cc614a808305e1 0x11723bac293057d 0x75222ec21b0452 0xbcc37b477782ca)))))) (q (q (q (q (q (w 0x1dee14a87588ef3 0x1df6011801b0e49 0x1dfe1aa82390c25 0xad23c0c285056d) (w 0x5940e74783850a 0x64a3c3c0770f0b 0xc0c39147898292 0xe6c0bc81508e47)) (q (w 0xf6c23284110652 0x78c0f0836307c2 0x2e130800a82a3 0xefc2f881e502a1) (w 0xebc1e686ad0786 0x115c32f8455095e 0x14da0a8c4590bd6 0x8f42a141798502))) (q (q (w 0x14c413b853683cb 0x5e60bc853e84c3 0xa44161826905e1 0x115e08481d48823) (w 0xf3a22cc2d30479 0xd8c1c344af83c2 0x1e3603683de8f17 0x7523c7c06f07b9)) (q (w 0x3223c8c1d102d2 0x1ec0e847938a72 0xa9414f83a28f2b 0x1d963b2821e8f2f) (w 0x1e6636f80df0281 0x123e09f848f0281 0x9ba31fc3af0c7d 0x56c0e6479b801a)))) (q (q (q (w 0xdec12f824c8f3b 0x18041a6424d86fe 0x5c0494601878a 0x35409d40178122) (w 0x6cc0da87928127 0x19c18d809a8f27 0xeb430185a48f3f 0x16a41d583a7064a)) (q (w 0x169c1d786ae8c07 0xbcc2d581e10c06 0xb5c12385a90df2 0x84030868507a2) (w 0xb0c110877d0cfe 0x6c15f82c50d8a 0x1e427386690522 0x180e31980830a96))) (q (q (w 0xf440e18097084d 0xf34079849e812f 0x127e19883ad06fa 0x53c2d383ab074e) (w 0xbcc2d581e1012e 0xf4412387610df2 0xa443be802100c2 0x139c28086690d8a)) (q (w 0x18cc041854b00f2 0x1b5c0658140812f 0x12340a783e701e6 0x9a42d386830cea) (w 0x1b6c1d381a10476 0x1dac15285a90df2 0xcc04b821f0546 0x14042a586030d96))))) (q (q (q (q (w 0x8404180610d0a 0x8843be867f057e 0xa4400d82c30452 0x1b3433486c50c66) (w 0x14241408500812f 0xcb421086f487cf 0x32c097432d83c2 0x19d602786688c07)) (q (w 0x128c0cc84670565 0xafc00d82f08567 0x1e8613586c48d5f 0xd6c1ae80cb08f1) (w 0x741d3447986aa 0x16a40d084790656 0xf4416a82a50d96 0x1b34162802f0e2a))) (q (q (w 0xc5411787450cea 0x19a4392863307ce 0x32c32b44798d8a 0x16a41ac81a10786) (w 0x91c1d6821f0472 0xbc1e886fb074e 0x1df433a86cd058a 0x11e402186cb003a)) (q (w 0xf9c18a822f0e8a 0x19a439286850c66 0x184410f46578d8a 0x195c19583550472) (w 0x8bc3a2871508f2 0x18cc36286690d0a 0x126436185a488f3 0x16ac1c585a48c23)))) (q (q (q (w 0x1b6c23c867f0b4e 0x16a411d82c50e2a 0xaf431986c50f42 0x17d41f383150cd2) (w 0x19a438a82c30662 0xe2e23c86330d8a 0xeac1d381e1093d 0x139c04180210a96)) (q (w 0x1842d582f30616 0x91c12e876105d6 0xf9c18a868507a2 0x1b141c5822908f2) (w 0x1bea24fc6330cd2 0x18cc363876b0e02 0xe2c114849f043e 0x17d634286690d8a))) (q (q (w 0x195e3cb87330865 0x127c10f85f50662 0xe2c11484790d0a 0xbb224fc6690d8a) (w 0x8415f85f58546 0x1e6436b46c3803a 0x1b6c2a58065091a 0xf9c18a867f0d06)) (q (w 0x73a246c1d50d9a 0x1ad2365c13f0406 0x1b5c365854b00ca 0x11ac1a780cb01a2) (w 0xdd4240847d07d6 0x8ec134848d01e6 0x6c33a82f10d9a 0xa8c18482bf09ce)))))))) (q (q (q (q (q (q (q (w 0xf9c18a85a70442 0x19fc24f86830db6 0x1b141c586c308f2 0x1842151c6690c66) (w 0x66c065834f08ce 0xb142d481950332 0xbb400d8097057e 0x88431986c30546)) (q (w 0x127c34183e7062a 0x19a41c584790cfe 0x1b1c3b586ae8547 0x1b1433486330546) (w 0x91c34e85fe8547 0x169415986f48613 0x8404b854b03c2 0xc2c273801b0106))) (q (q (w 0x88417882eb05e6 0xc2434186db0b56 0x8a4151821f048e 0xc5434286690716) (w 0x1b14319833307ce 0xa4423c867f093e 0x11c204bc6690c66 0x103c09842a38cba)) (q (w 0xc2613c864e8567 0xa443674315824e 0x49c18e800d0d56 0x17d410f438b812e) (w 0xb0c11a862f08e3 0xa4403f804d057e 0x343558127063a 0xc761c5859f012e)))) (q (q (q (w 0x25c35587050d79 0x13404b438b863a 0x25c37380ac88f3 0x123600e81ce88fb) (w 0x127e04b86e70151 0xc7423e84790c59 0x2b4102848c88fb 0x127c23e80810beb)) (q (w 0x11f618e80970a96 0x1e6406f80c3021d 0x9bc1c5410f891e 0xf8c0ba449f863a) (w 0x50c27380c903c2 0x4f40588201040e 0x16941c1837301e6 0x106420a847f0cbe))) (q (q (w 0x16ac2d3814f030e 0x8ac1a9821f0516 0x32c08780d5093e 0x1afc12385a3091e) (w 0xbc2cf83d10476 0x14dc00a801d009a 0x6dc00d80a90096 0xc7404b838b08fa)) (q (w 0x1c0c1c580970dfe 0xb62100c31d012e 0x9b4128821d843a 0x8c0ca82bf00b6) (w 0x8bc114810f0042 0x11f40db838b04de 0x2ac05682010c5a 0x65202dc31d012e))))) (q (q (q (q (w 0x843cc8229840e 0x804316838b0efa 0x25c09e80ab015a 0xebc35b43e3863a) (w 0x18ec0ca86550a6e 0xddc1d585a90b4e 0xf8c010802304da 0xe2c100805b015a)) (q (w 0xf2a02dc097063a 0x7842d5431d870a 0x18b4026805a870b 0x25a02dc0970402) (w 0x19ea100c6ab0e0a 0x1aac04b838b809a 0xa4411843e38d7a 0x106613c8566882b))) (q (q (w 0xa3c1d5447d8b4a 0x16c18986c0893f 0x97411a84708bff 0x11c2308c2c3057e) (w 0x3640cb447184ba 0x18ce02580ac8c5f 0x1c1402d83110d49 0x197604b85ff001a)) (q (w 0x843cc82290279 0xc442bb80ab0efa 0x2b402d830f0cba 0x8a604b85ff001a) (w 0x1ad2334c63b0329 0x165c2ca81a10d4e 0xb5c1d584c90de2 0x14d4087824906ee)))) (q (q (q (w 0x18411480f30cd2 0x1bac010807d0a92 0x8c15f82c50efa 0x17fc00680ad0b1e) (w 0xc3c32e8577012e 0xeea087c05b0622 0x43c37f4229854a 0x15dc02680970bfe)) (q (w 0xc3c32e80970622 0x1df4053405b80b6 0x18b43558097009a 0xd6c07680da821f) (w 0x1c3c05340ed86aa 0x18b402d809700a2 0x187c2c54249821e 0x4bc11085e08b1f))) (q (q (w 0x13405380230586 0x14a4068862d07a2 0x14dc2d285e500b6 0x163c18786eb0492) (w 0x1fc087c097021e 0x1acc0e04249812e 0x3b42d0458f825a 0xdfc08e83788bc3)) (q (w 0x25c03f86d4823b 0xde61f1810f0496 0xe0c096847b06e5 0x8ec2a580fd0b4a) (w 0x14a41e882f10232 0x741bc85a300b6 0x16ac03f80a7003e 0x25a087c097021e)))))) (q (q (q (q (q (w 0x1a92124c249014e 0x25c0878311009a 0xde6117835a821f 0x3b2087c10f0491) (w 0x11a41e64249845e 0xe9c19283ad069e 0xebc2d443e38756 0x7841f185a70d6e)) (q (w 0x284161822105fa 0x3442c5810f012e 0x14dc2d5805b0a52 0x16c24e86eb09ce) (w 0x11a608780970142 0x70c21383f10111 0xf8c2cb814f0113 0xf4432a830303c2))) (q (q (w 0xc3c29380d100c2 0xc3c272853500b6 0x1274161822108d2 0x1cc01080230dd6) (w 0x16c03f877d0dce 0xf8e08780970142 0xdf21f8c14f0739 0x11e405644698702)) (q (w 0x8921f1c09707c6 0xe72108c2110432 0xc3c26442198d62 0xc3c293439d8996) (w 0x53c0c044798a52 0xd043b485ac88f7 0xc3c29a4341867e 0x16c23c45278a6e)))) (q (q (q (w 0x1694187859488f3 0x169c18785968a53 0x166418785a88bff 0x19561178358861f) (w 0xc4e2b483130b3d 0x8de11c82370581 0x13b2100c3e30401 0xf442c7423983c2)) (q (w 0xdd434f839e87c7 0x186c20486e10d62 0x1a741774569864e 0x186e092838e8b1f) (w 0x43c04b80a50829 0x1d2a20ac6ab0402 0xebc1e0465d858a 0xafc11684708cd3))) (q (q (w 0x1054148822d8586 0x29405186ab0626 0xc4e08780970402 0x104220ac2930655) (w 0xc4c08780a50146 0xf12238c0970402 0xd7c0d0834d0cba 0x2cc1ce8529061e)) (q (w 0x11ac2f5810f014a 0x34404b812f0816 0x11c410083d108f2 0xb0c134811c861f) (w 0x57c0b180250666 0x1bac1878179093a 0xc4c08780a500b6 0xe761008471012e))))) (q (q (q (q (w 0xd6414f82370ec9 0xe741178725044e 0xc4c0878097014a 0x8de23882010ca6) (w 0x8bc392841506b5 0x5e41058196853f 0x8dc14f86eb061e 0xc4c08780a508e2)) (q (w 0x73a11bc0970402 0x53c248829f840a 0x5dc0768325073e 0xa0c11780a300b6) (w 0x1c9414985ff004a 0x43c04b80a50626 0x32c09784090d62 0x8041e88479046e))) (q (q (w 0xd661058194861f 0x1c94012830f0a4e 0x804189810f014a 0x474376430f812e) (w 0x1bac065834f064e 0x58c2ff833302be 0x9416182690442 0x16c18780e1093a)) (q (w 0x43c04b80a5046e 0x11e415182010626 0x104411b80cb07a2 0x80405180a50626) (w 0x1492070c10f012e 0x2b2100c0e100b6 0xd6211bc07f003e 0x9b2151c2f1004a)))) (q (q (q (w 0xc3e07086bd0d7e 0x25c058838509cd 0x1af2189c281021e 0xbba1c2c0e104da) (w 0xe14051840705e6 0x384316810f012e 0x1bd21cec3130402 0x128c02b81c5010a)) (q (w 0x120434c83ef07d6 0xe0c1ce823b06e6 0xc4c10083d101fa 0x43c04b86b9006e) (w 0xa042bc85a9059a 0x53c157405781c2 0x17940688706810b 0x804192832f0b42))) (q (q (w 0x43c04b86b90b52 0xe3425242af8502 0x1afc04285a7055e 0x1ae416680570b46) (w 0x139c26585ab0b52 0x16c04b80b10166 0x15e431686bd021e 0x14dc0db80e10502)) (q (w 0x29415140578502 0x384316810f0146 0x168c35f8385012e 0x80407080fd010b) (w 0xd62051c28100ae 0x18cc04b810f014a 0x102432281c500c2 0xf441f1812d0292))))))) (q (q (q (q (q (q (w 0x25c02b83130402 0x32c3c440578146 0x103c1f5812b0382 0x29600e81928147) (w 0x940ca412b832e 0x204176801f0547 0x18b402b866b012e 0x1bd404242af81c2)) (q (w 0x102432f82f30b56 0x384157812b0c06 0x2161e882010502 0x75c157c15f039d) (w 0x19ac04b8081010a 0x216070862d00ae 0x2140af81fd039d 0x19ac04b8081021e))) (q (q (w 0x216070862d00ae 0x168c19585690bc1 0x169c178824b04d2 0x5240b2802501e6) (w 0x80402d81cf03a2 0x18b402b866b0102 0x25c35e80850a6e 0x43c102828101c2)) (q (w 0x740408460810b 0x214056830f00b6 0x25c02b866b0102 0x2b424680e10c5a) (w 0x15c3358081010a 0x15e070862d012e 0x3842c183110b49 0x3442d0405780ae)))) (q (q (q (w 0x21600f83a680b7 0x7c40a581db0381 0x3861c183ca812f 0xe6a056c07d0159) (w 0x97c1bf410f864e 0x9dc2d2414b86f6 0x7ec0fb84f683b7 0x16e02d853683fb)) (q (w 0x1554284806509d9 0x13ec13a85008403 0x18142d0430f8a12 0xdec30d81d08627) (w 0x1b941e943598296 0x4041ee8404870b 0xe3620b84f68203 0x148a1cec07f0c95))) (q (q (w 0xa1432143e383ee 0x7e40fa852e87df 0x7f60fe84f4880b 0x189400682750a89) (w 0x199c2a5855507c6 0xe321f1c17903e2 0x1994064438d880a 0x19943c944058a06)) (q (w 0x7f41c6840503f2 0x6d40ff820b07c6 0x3220fec1af0366 0x10cc0b743e38a06) (w 0x37c09d4405874a 0x101e24d83c281bf 0x2ac204c00d01b9 0x104601282f08817))))) (q (q (q (q (w 0x10560cc80210e85 0x3be07780eb0275 0x74220bc2770ae9 0x1b02230c1030dba) (w 0xa04276447184ee 0xbdc17c84f288f3 0x124603e854a8903 0x127424dc77d0025)) (q (w 0x14401081990272 0x7cc3138490894b 0x129431d44f58a56 0x81c05544a580a2) (w 0x13d4252813d00a2 0x8c406c8012894b 0x4c39284088027 0x840cc84a501d6))) (q (q (w 0x1652009c0510046 0x152a075c56504ea 0x1aea204c54504ee 0x11c432744a584ee) (w 0x82c05344a5894a 0x7c40bc80510026 0xa1a27ac6270027 0x19da143c3e108ca)) (q (w 0x13d42a5450380e6 0xa4c11840138026 0x148e03e867689eb 0x93e178825d049d) (w 0x149636884710d75 0x4e009820b0a45 0x149e29581f702f1 0x166a294c2770ae5)))) (q (q (q (w 0x120624084e50606 0x174a2b4c6ef0ae1 0xebc2e545718502 0x17861e884068b97) (w 0x3222ffc3270a75 0x4d40a181450f22 0xf9c0fc8178826b 0x936084824c8c0b)) (q (w 0x12121bfc10906fd 0x1f40544485875a 0x186e24086948153 0x2a400681270949) (w 0x141a054c6050a4e 0xd7c1c944a58706 0x189611f82e28a4f 0x12d2316c0fd06e1))) (q (q (w 0x1dca305c3270c16 0x5e2319c1f300d6 0xb34265463b83e2 0xb2c2d446538592) (w 0x131a335c65309b2 0x105233ac57905a6 0x19d42c344158096 0xb2c2b146778cd6)) (q (w 0xa8c15f4563898a 0x19ee00986768547 0x1402151c0510545 0x19fe25d850d05a6) (w 0xb1433d82a30ced 0xa8e31d81f50cfe 0x5e4022874d0329 0x7c415181fd058a)))))) (q (q (q (q (q (w 0x9b2022c1f507ce 0x3220f8c21b04a2 0x7f619f833101aa 0x94617982ed0c35) (w 0x1e02151c6530ce9 0xc6c34d4653862e 0xc6e18d86308ceb 0x5aa18fc31f0ea5)) (q (w 0x2e4080416b8d12 0xe1e19d83868203 0x28a318c3390f15 0xc4439540a383e6) (w 0xc6e0fa831a8cf7 0xc7a18bc3170f05 0xeec1d2431f83f2 0xbcc176467f8866))) (q (q (w 0x11403583ee8d07 0x1a16193834a87df 0x138a136c24b04d9 0x6a4064469584ee) (w 0x1c7234fc1ad0d37 0xf4439146a78096 0x1aae039874287a3 0x1abe3cd81f10465)) (q (w 0x19c21f7c2f907dd 0x1d441b446b38026 0x58c195436986ae 0xda419f869f020a) (w 0x18ec0cb8199035a 0xe0c28746b58276 0x1a6624c869906e2 0x1141d383ad0786)))) (q (q (q (w 0x141c0fa850d0a12 0xda408283250656 0x66c0d681a907c6 0x740c9804b003e) (w 0x7d409d80f30d6a 0x1a7c09543c38c76 0x4ec19f8331020a 0x66400f83aa87c7)) (q (w 0x18ec1e183e302c6 0xd7c34c83c487c7 0x143428286810a0e 0x66c02281f50a12) (w 0x7cc1408308878b 0x76e0ed856e8613 0x4141e2800d0612 0x4ec079813f0786))) (q (q (w 0xa042cf430987c6 0xc2434f83c38b66 0xc2631d812b0c76 0xf162b582750b41) (w 0x3221f1c1f507cd 0xd7c2ec46818d4e 0x12c33946998b8e 0x159c11185788ce7)) (q (w 0x76c1af86010502 0x4c0cd80cb008a 0x364069840b0bba 0x18ec1848673031a) (w 0xf140ed46a787c6 0x19cc0c6840b0d4e 0xc2406c80d307c6 0xc5c2c543c58c76))))) (q (q (q (q (w 0x19bc359807f0af2 0x1284025844b0b4e 0x18041a6819b08de 0x9e42b3879b0442) (w 0x1142d485e50b42 0x18ec18480d90196 0x1a7c25040458502 0x7c41f781050ba2)) (q (w 0x1fc11985830b2a 0x4f4025866f0d66 0x1694238800d0f36 0x36402285b309da) (w 0xf14058863b0612 0x7cc29581f507ce 0x7c6085837a808b 0x42e33c81170215))) (q (q (w 0x13e4104820d0ce5 0x8ce022863b036e 0x12c05582070d01 0x50c0a2864f0b3e) (w 0x11431d81f304f2 0xa0428082810466 0x7843b841f383ea 0xdec0a5838e840f)) (q (w 0x170c1af85d68297 0x50c0a280c88613 0xe3e2dd80c8862f 0x12c337804b0ce1) (w 0x162c3298578878b 0xebc2c443e38b4e 0x6a41e243ef8b0a 0x8cc0f985b3062e)))) (q (q (q (w 0x7cc0ed863b008a 0x1160fa81f30a12 0x3220edc2d30bc1 0x73a0f9c1e903ce) (w 0x43434741f58036 0x1240ca40c7818e 0xc5e0b084048467 0x1d5c33f80d70661)) (q (w 0xa141cc43c582c2 0x1d8c07487568817 0x13e619f869e88df 0x16ec2db83af0b79) (w 0x3222ebc0c90b0b 0x54c064433f867e 0x17541d785d082a7 0xe6c35083928bc3))) (q (q (w 0x1502300c32706be 0xd7c1e0463b875e 0x20c20881ce8c9f 0x194e08484008823) (w 0x732338c06307bd 0x8d437e468182c2 0xfe2347c2bf0586 0x6c0ea427384e6)) (q (w 0x1a861c186008d3f 0x1a9e0a5812306f5 0x1a0a359c04f0329 0x12c43b846838506) (w 0xb8424283cc8d6b 0x12dc2fd84510946 0x18fe31f8322890b 0x60a35bc1450125))))))))) (q (q (q (q (q (q (q (q (w 0x133c06446bb829e 0x1af62d780c8899f 0x6b435fc33f0cfd 0x11407e84248d83) (w 0xf401984c6884b 0x11ee022847a898f 0x131c25f80350a65 0x4b4311831a898f)) (q (w 0x167c0644533808a 0x1b0e2d680c88c47 0x14ca159c2b307a5 0xa3c308453381fa) (w 0x114e19084528c23 0x612362c0450969 0x11421146c7807a 0x1b2e08386808847))) (q (q (w 0x1b360ff81a90d82 0x652367c2a502dd 0x21236ac163010a 0xa141f84085803a) (w 0x1b5e0fd83e687e3 0x4ea36dc3830c59 0x1cca36ec1cd0312 0x32c1b446e5804a)) (q (w 0x1bae1fd831a8dcf 0x100a376c2810af1 0x123405346ef85fe 0x52c0928400891b) (w 0x1c62378c10906f6 0xfe237ec61d003e 0x18ba380c30105fe 0x18be06c80a5814a)))) (q (q (q (w 0x1bba37ec3170df9 0x3c405243018602 0x29631e80d906d2 0x65a31ec6ed0b05) (w 0x1cc32546ed803a 0x1bbe14a86d88c97 0x1262236c46d0695 0x11fc1b843d787ae)) (q (w 0x1c1e10284008e07 0x1b12387c06d07a9 0xc6a38cc3830e06 0x1bfa213c42707d2) (w 0xdb417147238476 0xe41ea42e3879e 0x194181808886db 0x17e2044c04503c2))) (q (q (w 0x19dc2fe472b808a 0x7741ed45fd80ae 0x476125811c83bb 0x4b21b3c3670695) (w 0x3340c04733808a 0x3f4399419f833e 0x18b43a783ca8e67 0x33438783da8c5b)) (q (w 0x25c09881df019e 0xfac20781c70382 0xe1204bc04507a6 0x18aa1c2c04501fa) (w 0xff4194462b81fa 0x34432d43fd87b6 0xca41d8839a8cb7 0x13f2060c4630182))))) (q (q (q (q (w 0x180c0cb43b1898e 0x1d2e04e802f0e1f 0x4aa3a7c327073d 0xbc0cb475181a6) (w 0x4c6098809d0196 0x13be27783af09e5 0xc7a279c2c90a51 0xbdc2cc452987d2)) (q (w 0xfec18f47538bb2 0x1d8e1f480988ec3 0xc8a3b2c2810ba9 0xbdc1e644f389e6) (w 0x1dce3b0845e8ed3 0x1a5634a8303082d 0xb242e944f389e6 0x180a3c0c3230502))) (q (q (w 0xbc25a81970c92 0x1e0e13a85c88c07 0xab426380370975 0x1e2e1f4879e8f13) (w 0x3221fac3f5063d 0xbdc2ca47938b6e 0x19c2ca47978baa 0x180c2fc406789da)) (q (w 0x1e6616383f88c07 0x4aa3cdc1490845 0xce41df479f81ae 0xf429a4339867a) (w 0x96c08a45778aee 0x14ba08ac3c9079a 0x24122425b80e2 0xf2613a8554848b)))) (q (q (q (w 0x15ba0adc15b039d 0x15121e6c56d0706 0x157c32343c98792 0x6122a2c51b0b62) (w 0x1a122b6c0cb005e 0x193c2ac468581a2 0x17223d0c5510aaa 0x8ca3d1c55501fa)) (q (w 0x322119c0490e9a 0x16cc06443438686 0x155418d85948e9b 0x166403885588637) (w 0x136c16985d88f4b 0x175418184ec8f4f 0x1e5e14087968f53 0x1eae26d82cb0b11))) (q (q (w 0x15d23d6c2cb09a1 0x6241b443cd879a 0x1ec638f87928f5f 0x14542ca81510b2d) (w 0x5462cc84e50b36 0x17ac3968391077d 0x1b5c2fc43918966 0xcbc37e44e5806a)) (q (w 0xbc41d0869c8b2f 0x63c24f43a185de 0xcbc1b487490c6a 0x1cea0c7c28f0d12) (w 0x5ba34ec0dd0dda 0x63c34e86590542 0x7424f416f851e 0x5ae198816b0c6a)))))) (q (q (q (q (q (w 0x5be147816f0ede 0x5ac36a82a10775 0x5bc06281ad0ede 0x49c23886a5051e) (w 0x1e5c191416b89ca 0x156c038859a82df 0xa8614085e8831f 0x1dfc16043bb80a6)) (q (w 0x12b41dd816e8c6b 0x1d6a0b5c16b0dae 0x6a4360416f8dae 0x198c3d8838e8777) (w 0xc6e140831a895b 0x1c7c2e845f78bee 0xd0431a46598baa 0xa0432c4635845e))) (q (q (w 0x13aa34ec19b0ae2 0x184a275c4ef0be2 0x8bc1a0877f0e72 0x8bc21f4341868e) (w 0x139431e812708e2 0x13be1a38634887f 0x17dc21587350939 0x5bc36b872105e6)) (q (w 0xafa24ec127087e 0x1274162842b8856 0x49c31e816f087e 0x19642e9416f89ca) (w 0x1276027863c887f 0x7fc13583770801 0x8bc277832b0d22 0x1394238849d0c7a)))) (q (q (q (w 0x65a1bbc16f02d6 0xddc34e875b01ba 0x5ae0b586d7024e 0x5ac0d6875b0d21) (w 0x10aa0b5c16f0dae 0x49c1bb86770eb6 0x5ac16280530dae 0x5ae2fd86a280a7)) (q (w 0xafc161823505b1 0xb661af816a82df 0x1dba1bbc7af0809 0x14c303442b851e) (w 0x1b2c198831680a7 0x139602986c8893b 0xaca2fbc2810e99 0x65c06582810f46))) (q (q (w 0x22427646138eb6 0xa04044c5d50aaa 0x18d63ad81950292 0x1392309c6d70c25) (w 0xc9437346598c2a 0xace07e87190566 0x128c37081490c59 0x18b62fd8727070a)) (q (w 0x18dc0a683830181 0xc0420f81a7017e 0x128c35883bf06c6 0x17ec39383910932) (w 0x135c26c83af0e3e 0x130c26084db09aa 0xc6a0a6c4cd097a 0x12dc1f484710e2a))))) (q (q (q (q (w 0x45c09586a70e36 0x1e7c1078127028e 0xd0c0f8412b816a 0x7b40f781a7867e) (w 0x49c3cf812b03e3 0x14c1a38659029a 0x1c72095c1770dae 0x1b5c31a40418082)) (q (w 0x5a095c12b0603 0x51c390812105e6 0x1e7c10781270dae 0xd1c32c814d016a) (w 0x5e0bb86d700a6 0x1d342eb84830cc5 0x75c0f681ef0d7a 0x1964095879f002e))) (q (q (w 0x1a9200bc3010dae 0x15c436482c90466 0x5e0298017058a 0x83c0a381170d4d) (w 0x3cc098412b83e2 0x2d409580c30296 0xfa419984e50602 0x1b5c1e9840f096e)) (q (w 0x5e09380170cb2 0x4c639d8157034d 0x43a00bc0170c25 0x43e2e885c90bc2) (w 0x3820a6c3830b95 0x170c2df80e1875e 0x181a0d3c5c10b8e 0x6bc3644017802e)))) (q (q (q (w 0x15aa00bc053002e 0xe0c396405384ea 0x13940d786928467 0x13a40644017802e) (w 0x1c8414087a88603 0xc6c164863c8637 0x7ac05a820e867f 0x107e02286268687)) (q (w 0x120e26a82cb0b05 0x11c225ec6f50b29 0xb2c2a3426f84de 0x1ca423c44c38982) (w 0xa86150831a899b 0x139600b80b10d55 0x1832150c41f0542 0x2cc33944e9875e))) (q (q (w 0xa8600b82a10ad7 0xa821bbc32f06ed 0x11418d45bf8416 0x6bc27286770c4e) (w 0x126c05544e58542 0x139424dc051014e 0x13962df8017024e 0x139406ec0dd0829)) (q (w 0x6b400b81270b7e 0x175c0ed42a18542 0x192a0edc4cf071e 0x5dc3c440af815e) (w 0x70e02281c289cb 0x7020e2c0450389 0x1141a241c1808a 0x16fe02285fa868b))))))) (q (q (q (q (q (q (w 0xffa2e1c01d03e9 0x58436643ff8172 0x17460fb865a8b97 0x17e20e3c045038d) (w 0x11425343218642 0x184e1888780894f 0xf1231ac0450ca1 0xc4427940c5818a)) (q (w 0x5462c681508623 0x1aea1e2c1f90d8d 0x7dc0cf44f3808a 0x192e0fc8740833f) (w 0xc8218cc3190c49 0x28414f432183f6 0x2861058161032a 0xa7e1508205055d))) (q (q (w 0x18962e9810f0b81 0xa1437446518502 0xc6c19181510c86 0x184059863d0cee) (w 0xa7c040861b0142 0x28600b80b10542 0xa8400b807d0e85 0x45c08640a18142)) (q (w 0xa7e040874282a3 0x190e03a81eb0919 0x7ac053818b039d 0x144348465980ea) (w 0xa8400b865b8416 0x28415085230142 0xe0c2d14017802e 0xefc31883ca8143)))) (q (q (q (w 0x68c2f5865f060a 0x1c7c25987270d6a 0xa861d7804503c2 0x152c025820b0d21) (w 0x19ac2d585a70542 0x2cc26585170af2 0x2c4273855d0b52 0x12e00b85a5002e)) (q (w 0x12c150c20b0941 0xc1632487328097 0x132a318c1af0e95 0x18c41e983fb0862) (w 0x12d41e9864907f6 0x10c62bc8501002e 0x12e00b804b0dae 0x152a318c07b0a41))) (q (q (w 0x65404d816100ca 0x17e425b802f07d2 0x1a7616684da8cd7 0x1402351c1630755) (w 0x1aae36b86a58c06 0x11322b5c1af0ad5 0x1c2c246849900c2 0x1136339819b03fe)) (q (w 0x132c22686430c35 0x16a42d583af0096 0x5c2bc858b050a 0x11340d78672889b) (w 0x5c02585a7053e 0x17f40cd8672889b 0x16a42d385ab075e 0x11342a580450096))))) (q (q (q (q (w 0x162a226c56b002e 0x1c7c34c456b8c6a 0xb342be457982d6 0xe3a256c4ad099e) (w 0x1e522fec1e903ce 0x5c355463583d6 0x1b5c00b84308c87 0x12b41c74431889a)) (q (w 0x1cfa226c19b0352 0x83c07484ad82c6 0x1aee218804b035a 0x9fe1b1827f0c8d) (w 0x18e431b8337050d 0x432323c3830db6 0x82408b846f0b2e 0x7ec24883e6822f))) (q (q (w 0xe0c1b886e10e4e 0xc5c2e583250b46 0x73c0798117041e 0x49c0db81610d02) (w 0x168208bc0170b56 0x16a41c182b30a4e 0x1694362848b008a 0x42c0b1873a83f7)) (q (w 0x7ec2d181470246 0x16ac2a581270412 0x168a085c0170862 0x17941af83770c8e) (w 0x1a6c33b811102d6 0x42c107819b035e 0x17ec245847f0946 0x45c2a580450d8a)))) (q (q (q (w 0x167c28b85ab0b4a 0xe5402580170b52 0x5aa025c6bb0862 0x188a085c2a30bca) (w 0x7fc0f481e7018a 0x152c022862c818b 0x75c2d18383018a 0x11b2062c0170b56)) (q (w 0x32c2d085e5064a 0x1d5c2cb86fd0dae 0x12b208bc0170942 0x16842f2834b0196) (w 0x3cc0a58325065e 0x169436286090146 0x1141e981d70186 0x169406281170a96))) (q (q (w 0x5c218804b03fe 0x19e4092814a8247 0x92c20c4125865e 0x1a5c1a2858b028f) (w 0x49439d81310292 0x75c09380a301e6 0x1c9c32285a507a6 0x139c2a580450b56)) (q (w 0x31408b812303e2 0x5c09381ff0b4a 0x134a025c04b0862 0x169a051c581059a) (w 0x76c22640c58dd2 0x16b208bc19b0c46 0x16f42db85b30d42 0x16bc0a481530b0a)))))) (q (q (q (q (q (w 0xc0c3b2412382a6 0x4c606c8368824b 0x1c820edc0450c51 0x13a42d041f18f2e) (w 0x7ee2d585a70b4a 0xebc1c182cd0911 0xe0c19383d68567 0x5ac2bc8308862f)) (q (w 0x15fc16684d08613 0x1554159855087af 0x13042a3855b0aae 0x19438b42b38aa6) (w 0xe0c1f7850f09b6 0xfbe02285270c1a 0x69e2e381e1034d 0x18341f7814d0b9d))) (q (q (w 0x11427581a70a4e 0xe0c34e8588829b 0x53405183d70a4e 0x80438b85088147) (w 0xfa4051858309aa 0x12dc24384990946 0x28e15980450bf6 0x5360228065013d)) (q (w 0xc0c16483d10721 0x15f42eb86630e9a 0x79c0f486230602 0xf420d3c1d703d6) (w 0x152c27082c9075e 0x69c2a3855b0aae 0x52a0d3c1d7008a 0x1b0a100c1e90212)))) (q (q (q (w 0xf2c25485eb0be2 0x1d342678383059a 0x1af42be85d70cc6 0x28c0eb81e703d2) (w 0x17f40a685588147 0x13c426c850d006a 0x10fa051c0a30b0e 0x19ac280414d8612)) (q (w 0x16ac16485888567 0xc260f6874c8603 0x52423387470325 0x3842d14391890e) (w 0x3862d385a50b56 0x161a580050421 0x183a009c0130dad 0x16a42d583af0bca))) (q (q (w 0x19fa108c5a70b4a 0xf460b08331018e 0x175c1e0835f0d85 0xe4429343d78e9a) (w 0xc9c1af83830c02 0x15542a98551075e 0xe46022855b0aae 0xfbe2d3856b09cd)) (q (w 0x68c16883870725 0x2c435241a5834a 0x78c1f04387802e 0x128c1fc863901c2) (w 0x17ec1688307090e 0xebc38f81110466 0x145c26586230706 0x139c2d3859d0aba))))) (q (q (q (q (w 0x12c407041e38b46 0x16ac273854b03c2 0xb4614782ea81c3 0x1094179861b0476) (w 0x7840328383065a 0x139c2a585010b46 0x78403281c285d7 0x16ac17585a48387)) (q (w 0xd4c36783a885d7 0x10541dc81630586 0x302183c0510526 0x3d40df836307ba) (w 0x4b404d83c101f6 0x1ac40cd80310e66 0x17e420783fb0932 0xf4c2fd87270c06))) (q (q (w 0x10ac2c54031875e 0x3062d184190a66 0x145c26580310b4d 0x14ac2a5859d0aba) (w 0x3d618386728063 0x3ee29680170b55 0x1a8a0dfc2fd040d 0x34c0c94207851e)) (q (w 0xcb60d68750860f 0x16921d4c0f30381 0xf862e985830592 0x65c11080cb0cf9) (w 0x12602481af0582 0x196c20ac04b0a55 0x6960d284ca8833 0x1aca212c20b0c85)))) (q (q (q (w 0x1094295442b82be 0x4c10844198832 0x1240d240138336 0xb14235848b0093) (w 0x8440fd84b3096a 0x179400986730dae 0x16842d4855d0a2e 0x14ac0d2c0170b4a)) (q (w 0x109620a841901f6 0x73a083c1070801 0x78c1ab80770312 0x188c1ae81070656) (w 0x6bc0d681ff0782 0x17ac321819b0352 0xebc29186d70966 0x5c2d285a70b52))) (q (q (w 0x109420a841901f6 0x172c35941078a56 0x1054083816107a2 0x1c441a985ee8313) (w 0x165c063867f009e 0x41c0b084150312 0x38408e847c818f 0x4c0d2838707de)) (q (w 0x12dc228804b0666 0x1c9c32f83d307d6 0x5c2a580450b52 0x4e07d80c70a56) (w 0x152c02280510e1d 0x82c355852b002e 0x5c2a586c50c92 0x19243a540e18a56)))))))) (q (q (q (q (q (q (q (w 0x11425b83e90d8a 0xc2083c0170a96 0x41c0d7854b008a 0xd1c070849b0a02) (w 0x16942d4804b0026 0x3ec063852b002e 0x139c15082b28027 0x114009820b070e)) (q (w 0x31c29580170a96 0x19cc0d680dc8063 0x386321852a81bb 0x66c16c82c50771) (w 0x168401880dd01c2 0x1142d285a90096 0x31c29580170a96 0x109c0e140dd8026))) (q (q (w 0x162c02781950292 0xbac273832f040e 0x152c06085a481c3 0x3ec070854a8183) (w 0x4c01880f50a02 0x14ac00b804b01ba 0x30429540e1818e 0x65c06b812a81f7)) (q (w 0x38407d832f009e 0x4c01880f50a02 0x14ac00b804b01ba 0xddc06040d7818e) (w 0x3d428080d7035a 0x12c00980dd0062 0x4e063852b002e 0x81400bc5c30d21)))) (q (q (q (w 0x199408b40318416 0x6bc0d4829f0c36 0xc433981ff035a 0xc433986590026) (w 0x54c09185ba8097 0x28c0af83068183 0x1a9c10740a38b86 0x28a063c2010212)) (q (w 0xc4063804b0d26 0x12e34880130666 0x3040c981330399 0x7ac1078143028a) (w 0xc419980c70096 0xc5c1eb40318026 0x1d3435e86c30cc6 0x3cc0818793071e))) (q (q (w 0x6b40ff86530dba 0x12e0cd81a90412 0x1afa018c0130062 0x34c0fa81e703d2) (w 0x28e0b0861d0eae 0x28c0ff849d0775 0x10ac01840a382c2 0x12a018c0130146)) (q (w 0xc600980310146 0x7fc27c81030db9 0xc4052862f0412 0xe442ac40318026) (w 0x1ac4328404b808a 0x9ba051c04b0e4e 0x1bb2052c2b90442 0x52405186a70266))))) (q (q (q (q (w 0x12c2fc40a38666 0xbc1f381330296 0x19cc05181950326 0x50c10680310666) (w 0x55c2fb404b8026 0x292051c1450286 0x76c01784b70896 0x28c0c98137032a)) (q (w 0xb2400980310096 0x1aca052c5710c7a 0x4c02580a50146 0xa043b3810e8097) (w 0xb2423881f10626 0x15c439386b10666 0x1512051c63d03b6 0xd8417f81a30222))) (q (q (w 0x2d42ea84d50e9a 0xc4c140834d04b2 0x8840a687210636 0x65c16182c50196) (w 0x7401281550dca 0x114259846b065a 0x83c0a480a30c52 0x15c401880130096)) (q (w 0x2c42fc85088147 0x15c40ed833f0502 0xf9c3958628814b 0x12c10780a500a2) (w 0x12e0ca802f0062 0x12e02581630146 0x153c0f781ed0191 0xc22028c045034e)))) (q (q (q (w 0x14419f828103de 0x12c0188571065a 0x1dec2ca40518026 0x1334390823d05e6) (w 0xc40ed82810baa 0x144051c63d0592 0x7bc06440518ae2 0x1acc0a481690112)) (q (w 0x19cc14085b30a12 0xcb4025820500a2 0x1aca025c0130062 0x104064405182c6) (w 0xe0c2d1837b020a 0x7ec33b83930702 0x17942cf832d0666 0x152c02285fb090e))) (q (q (w 0x1062d485a50b56 0x18541d686770c19 0x11400980410daa 0x152c2d485a10b4a) (w 0x122020c04b0062 0x15740fd8211058a 0x17ec24385e50a2e 0x169402284b308d6)) (q (w 0xc42a585a90b42 0x12c02080510b56 0x532020c0130c5e 0x19dc0cd8627008a) (w 0x28c0208031035e 0x135c1af86688093 0x179c3d385e90932 0x107c0a685fb05a6)))))) (q (q (q (q (q (w 0x1040d7819b0062 0xe9c152816e8097 0xa4c1dc8163009e 0x6bc024804b00a3) (w 0x101a024c5710082 0x21404683ad04a2 0x19dc00f801b002a 0x66c0b180510332)) (q (w 0x46c0ff81af0416 0x4ec27c81050656 0x124098820901b2 0x12e02081ad0026) (w 0x174c2ac87190b99 0x3cc082804b0bb2 0x4c409d832509f2 0xc4009804901b2))) (q (q (w 0x12602081ad0412 0x66c10880510215 0x16a42d28041035e 0xc4024854b008a) (w 0x41438c85a28097 0x4c409d832501e6 0x152c311804b01b2 0x6b402485ab0b4a)) (q (w 0xc402081a90412 0x1d424640138026 0xa0c179873c8063 0x18f2020c2f105de) (w 0x12616282c9057e 0xe7a025c04f0ebd 0x1d3a027c0bb017a 0x8c1d54051850a)))) (q (q (q (w 0x97c37c40758042 0x22614886d8810b 0xec2051c28307d9 0x104c27940a589ca) (w 0x30602687748177 0x17e2063c4bd0b25 0x9d42ea40d780ae 0x37620b85aa81b3)) (q (w 0x15c022879b0909 0x1422070c1e100d6 0x9d42d540f5894a 0x28605085a481f7) (w 0xc8a082c0570e41 0x1034096410780ae 0x138c33a84fa8217 0x15c085852a821f))) (q (q (w 0x4460b281188217 0x15c2d085d10a6d 0x7ac0588030822f 0x99c11f87828063) (w 0x2842d5412380ae 0x4e02b80128143 0x14fa07dc0fb0ae9 0x113a095c5c101a2)) (q (w 0x15a42b9413180ae 0x6fc2108344826f 0x53602b84068297 0xad204ec0570139) (w 0x15c04d415580ae 0x55e02b82e08137 0xaea0b0c0570571 0x15c15b416380ae))))) (q (q (q (q (w 0x5be02b82e482d3 0x1a2a0c4c05704cd 0x15c38f419780ae 0x69602b87368347) (w 0xf4a0d3c0570bf5 0x15c25941af80ae 0x76e02b8726837f 0x12d20f1c057096d)) (q (w 0x15c0e341f180ae 0x27e02b809e838f 0xa0fac0570b7d 0x15c319400380ae) (w 0x7fe02b860a83f7 0x1cb2100c0570eb9 0x15c35a420780ae 0x82e02b84228413))) (q (q (w 0xb8a106c0570e31 0x15c1c2421180ae 0x25e02b809684bf 0x129a133c0570ba1) (w 0x15c16c426f80ae 0x8ce02b8232853f 0x5aa150c0570ea9 0x15c394416b80ae)) (q (w 0xad602b863e8567 0x10215bc0570869 0x1e2c0f1404180ae 0xae622881e280af) (w 0x13da15dc44b02c1 0x1bd2052c4c7014a 0x19404d42d985e6 0xb8e148872485c3)))) (q (q (q (w 0x71a172c65f03b5 0x2cc05341c781fa 0xbfe11a871485d7 0xb62183c15f0d3d) (w 0xebc38542d983ae 0x4c614281308613 0x622189c3f502c5 0x55a18bc09d07ee)) (q (w 0xd40b44157850a 0xbf4070431b859a 0x78c1f4809a81c3 0x86610c81da8647) (w 0x41a196c70d03e1 0x7ac0e8433f85ee 0x40c0f48400868b 0xd8623f81f0869b))) (q (q (w 0xdde1c181a70e5d 0xcb2115c22b0e29 0xe4338432d847e 0x5ba1c2c09b013a) (w 0x14f40b7c285047e 0x142a1c3c5350a62 0x13ec27f850702de 0xe3e04e84f682df)) (q (w 0x90a032c0650645 0xaec0f1424384aa 0xaee1d7820684ab 0x6521c8c27d0cc1) (w 0x16cc0a9874d02da 0xabc0a9c1e901a6 0x54c08181cd0042 0x1d340d4869082a7))))))) (q (q (q (q (q (q (w 0x1d320a9c0d302a6 0x5b409d80ef023e 0x54e0a9875e823f 0x5b60d481ad0e99) (w 0x5b4081811f0399 0x47e0a9818d0316 0x3220a9c30702a5 0x40c2d981e70d1a)) (q (w 0x4e40c9416d82a6 0x54c08f81c902da 0xdd200bc11f002e 0x1c42aa411f86c2) (w 0xbb42c541538b2a 0x62e18281f082db 0x6ba0c6c7010209 0x7e41f341938dd6))) (q (q (w 0x20c216824e832b 0x4f407486188353 0xf418940e98212 0x4143418168827b) (w 0x16920d6c1bf0892 0x4241bd41cd8906 0xb8602282e0855f 0x170a0b0c03702c1)) (q (w 0x2b40bb80a9040a 0x6c05540a9801a 0x18a2056c00d0c82 0x1b441f380450152) (w 0x2a40fb852a8153 0x1812054c01302f2 0x2a404a81778026 0x2a60cb8500812b)))) (q (q (q (w 0x2520cbc2c9020d 0x98c04241f784ee 0x98e13c8094810b 0x1aba13cc045056d) (w 0x7e41c242b7801a 0x196022806483f3 0x18f2182c10906b1 0x1dcc08343078132)) (q (w 0xa0c09e43138592 0xc4e1798312827b 0xc720a6c1a10299 0xb4c15a41df83be) (w 0x1ac273431d8606 0xdd634a810486c3 0x140428784590a19 0x14d21bdc4bb09fe))) (q (q (w 0xeaa1c2c4c90066 0xcb21d5c29302ca 0x162c2b385a30142 0xe36009838c8763) (w 0xee62b282f70ae9 0x13421ddc22302a9 0xeec0b4853b006e 0xf461f9809a8777)) (q (w 0x52a1e9c701020d 0xae418c414b829e 0x96e12d85348573 0xd2a002c0050691) (w 0x1d2072c0e701ca 0xb5415f40e7865e 0xa2432b42d58512 0x154c19385508513))))) (q (q (q (q (w 0xd262ff853c8633 0xbfe3b582ff043d 0x6ba1a5c16508ad 0xf5e0658187083a) (w 0x1e720adc1e702b5 0x102c2bd43ef83ce 0xcf419b858d0b6a 0xfd600d86f287e7)) (q (w 0x11e427343f7803e 0xd5c0788368880f 0x11e02382ea81e3 0x1fc344804d0459) (w 0x74161422d851e 0xd461d183a706a2 0x118c1d983290401 0x90411f83dd0426))) (q (q (w 0x84e3d685a08403 0x169211fc0b10a05 0xa82120c26303ee 0x18404f42638592) (w 0x149c1b182868543 0x6840c242878726 0x586166816086af 0x742055c56d0155)) (q (w 0x8ec07982ef05b2 0xb361c1842f06e2 0x134216cc3af06ed 0x784105436384ce) (w 0x25e07e80968767 0x16a207ec49f0189 0xdc29f43dd8c26 0xdc1f1440b89aa)))) (q (q (q (w 0xf405443e38996 0x4aa054c53700b6 0xc7c31e412b8502 0x104e1258524881b) (w 0x1434132809500ad 0x166403b84f100fa 0x18419144158106 0x3404e850c882f)) (q (w 0x74204ec265012a 0x4ea0e8c4150bfa 0x1b7c2dd8415026a 0x16a43a98104826b) (w 0x17c16282d704ba 0xf4019858709b2 0x9413280950b76 0xfa404e405f8032))) (q (q (w 0x7402f81870836 0x99404a81d50292 0x32c006850d01de 0x34c2a086df082a) (w 0x5ca02fc1d1026a 0x17c118409d854a 0x9400e80510b0e 0x124c3bb80c50b8a)) (q (w 0x1662069c149037e 0x942e680d3049e 0xf3c2ec40d380be 0x88c2c3808905e6) (w 0xabc11d83810312 0x128c069837f049a 0x15cc0f181a70882 0x1ddc199805f0b8a)))))) (q (q (q (q (q (w 0x754120840103ae 0x42402f85dc8113 0x3be0fb85a881a7 0x31209ac00d0bb9) (w 0x13d406241d18eee 0xe9c04e85c283ef 0x59414982bd0586 0x17641bb85d2813b)) (q (w 0x8c61d681d70b9a 0xe9421981730f09 0xe9a0b9c16500ea 0x15041108231027a) (w 0x1e1209ec5870026 0x161c01e813d0542 0x4c2a081650a1a 0x8bc19883aa827b))) (q (q (w 0x4d407780d3027a 0xf406b413d8bba 0x14340098541045f 0x3bc09e809d0b0e) (w 0x6ac064409d826a 0x13640af81910362 0x16ec01e80350a82 0x7e42784035805e)) (q (w 0xa6c013802907f2 0x5fc1cf839b0506 0x16e42b08221069e 0xcc26c802f0a3a) (w 0x12c2a0841504d6 0xfa40df849308d6 0xdc412b823b03c6 0xc9c08f81f108fe)))) (q (q (q (w 0xde42e280ef018a 0x143408180350b0e 0x2741958139026a 0x17c07980d30b9a) (w 0xb7404d404b8bba 0x941cf82f10b32 0xfa411d804b0292 0x6fc0f1811f0926)) (q (w 0x10541bc85c5064e 0x3bc2e680350b0e 0x40c07981350a1a 0x3142ee805f0272) (w 0xd6069809d0656 0x35a025c26906b5 0x3bc09a850d006a 0x27614780c4806b))) (q (q (w 0x312069c15d0189 0xe8c06240ef874a 0x4e61d380c4826b 0x31209ec32f0189) (w 0xe54195415d82ca 0x64614a80c482cb 0x3120d5c2930189 0xe5419941b18df6)) (q (w 0x95e14580c48463 0x312145c7490189 0x1cc4062428f8bb6 0xa562ef80c48527) (w 0x312150c7850189 0x19fc06242af880a 0xcae1ca85e085af 0x312197c7130189))))) (q (q (q (q (w 0x1bbc06243338c22 0xde61d080c4869f 0x3121c0c3950c49 0x1e1c062407580ea) (w 0xb4616880c48743 0x312060c0c10189 0x44406240e181c2 0x4de1ca81368223)) (q (w 0x3120b7c39502dd 0x56c06243a38756 0xe961f780c482b7 0x312116c22d0189) (w 0xd4406240e781ce 0xe9e25c80c486a3 0x3121d5c39507e5 0xa24062434b8696))) (q (q (w 0xb5616a80c48513 0x3121cac39507c5 0xecc2d540c582e6 0x1494026866e82e7) (w 0x90417e82b88767 0xece03e83b28573 0xa9c04581710059 0x6ac15f802700b2)) (q (w 0x134291815d0542 0x78410881c4805b 0x132a02cc06b05fa 0xc9c381406b84ea) (w 0x7fc2a8408b83e2 0x1140c541718aa6 0x8461798104838b 0x71a0d2c14f0349)))) (q (q (q (w 0x3cc08f41c7829e 0x86e10d821c854f 0xcca10ec3610b15 0x1d607e8075003a) (w 0x114c29840fd8a72 0x8d4152821f048e 0xb0c19781390442 0x6c01084f7071a)) (q (w 0x8ec030834f00fe 0x27429c82d105da 0xbc026838e846b 0x117c1fd82e90666) (w 0xb1429c8537020e 0x99404a823505e6 0x1fc27b424784c2 0x91c0d880610136))) (q (q (w 0x14dc083845f07f6 0x25411a82f3058a 0xcc211ac26104ca 0x3f404e874507ea) (w 0xcba07ec235065e 0xc5a123c2350036 0x8ec02684f702ee 0xa3c11082470362)) (q (w 0x14c411a832f005e 0x9040f240fd81fa 0x6404741778a6e 0x9041d84019839e) (w 0x132c18485a883cb 0x91e2b18566846b 0x112c22d81070729 0xa963a985a8851f)))))))))) (q (q (q (w 0x34056807d0be9 0x1bd2168c52b0a4a 0xe0c04542e585ca 0xc0618085d885d3) (w 0x87a184c12b00b5 0xf0c145421f8786 0x3261e180c88517 0x7ca185c3c30615)) (q (w 0xf0c34741f38786 0xcce1e1833286c3 0xbfa1c6c3c30ed9 0xf0c03a42ff8786) (w 0xf540ec81dc80eb 0x71c0a7806904be 0xd5a034c0cd019e 0x2ac24740cf806e))) (q (q (w 0x152c02281bf07ca 0x1242022c0130a6e 0xc542d240ab836e 0x11f2022c0ab008a) (w 0x162a022c0450c82 0xecc2a580590e0a 0x1c8c1b94059801a 0x614065814101e6)) (q (w 0x1b8402c863d006e 0x11441f283eb0946 0x6fc0d781a703b6 0x14dc2d580a103c6) (w 0x132c05884e70026 0x25400680450166 0x11629285a304ca 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(1,103375185313602399407587406),(2,7261360160768999016161786257326156),(5,13624508557),(9,183),(11,102816619552880),(12,8117414171977224265882),(22,968376734893424754),(24,12550660253),(26,102816082419832),(32,66196141802114400809312278),(34,1053938530743222328),(35,118208171557017),(36,945838393240854617),(37,8523413689382676512911),(39,203417369329699),(40,111829881547431942942285874),(41,1035941171577012321),(43,50031940067357),(45,1035927976296177703),(47,932347938948333688),(50,3959676957),(51,981870488190181403),(52,19109822904843713711790809726998298653),(53,83570467659800),(58,124259512541298),(66,15906595021),(68,8486344543255389225080),(69,4243237584543737692202),(73,1040428282691272873),(75,20771357899574858552920570202153041951),(76,1288077325875011610),(77,157234323775514),(78,120410953375858),(79,34086941048854),(80,15704367200),(81,13651540942794041221170),(82,963870386419859479),(84,69519949954305531343921183),(86,113811198836895),(87,10671595673),(93,13909362977973501091862),(96,118761685508210),(98,15168135282),(99,114856586921469712085499964),(100,12081004712),(103,93696215524046854884212761),(105,12148170866),(107,4161003542),(108,8322293839),(110,1687676),(111,8486322025807343861928),(112,563012631691485213),(114,1612345298024603689),(115,129208119681138),(116,1058448728514699406),(117,119860592648282),(118,1040455772025569454),(119,134155586650226),(120,127008761127078),(122,1053929182612791326),(125,13825441905),(126,986406528108871734),(128,19949416053143706691256326),(130,53332488683582),(131,193520556802136),(133,11677450282),(135,856716772695067061192363753550),(136,1053945128820097138),(138,7707625169460437423101979533148226),(139,126456051793967),(140,1053945129088696474),(142,8670987648569691291822),(143,481939041164967978),(145,12323478936883206676550),(146,6510321693),(149,1035927976363286567),(152,4243165518152533000218),(154,134155586912370),(155,113257550340174),(156,134154512908402),(158,129208120270962),(163,1058466322579333216),(165,37783396492986988307603485),(166,36574286124867380446683161),(168,128654740144299),(169,981886980864598043),(170,1540279456911474758),(171,12765664863547799822362),(173,102816485163122),(174,12550824050),(176,12618117929805699014681),(177,1540278906820018198),(178,15705333875),(179,63140865398124028221031242144504447042),(180,1540279456911474710),(181,544992735422562360),(182,990907377077977178),(183,7018293144695921463842028973703194),(184,579425458482892557694504747046),(185,432378003176267802),(187,100061665755190),(188,1490998),(196,183623744045126),(197,58828033318959),(198,123315045737123898165051454),(199,981886981669904411),(200,14698569842),(201,50031940296735),(202,10603716663),(203,1585333595798208599),(207,11437526291494759424041),(209,4612231017210124419128),(210,4243030392569445408790),(211,3383358),(212,1053962723153895598),(213,14430134386),(214,66194370657973198062600214),(215,3539006),(216,986406529451376754),(223,3440702),(224,1414163272303001642),(225,11585118260681968443421),(226,7181131823),(230,117657945636953),(232,102815746965618),(237,3407934),(239,14020088509751536082989),(241,3506238),(242,1053962173397336106),(248,3473470),(249,12685107368),(250,3383355),(251,1035946125620854898),(252,123623216890473809235402781),(253,3394610777814538248221),(254,8634098642579275219111),(255,4243233078742872473638),(256,1393953121746632990587091135090555787132813318),(259,563013732344234046),(260,4612231017210392854588),(261,32989308665882),(262,4612194984015730008106),(264,121502545150014),(265,1035911484024758359),(266,1522266157846528083),(267,194621209395299),(268,522480784197009458),(269,14564303000),(270,981870487116668955),(271,14228750536),(274,1468220762757849094),(275,127008090284239),(276,16443449524),(277,1058472920723611849),(278,1040451924875534450),(279,47832917008415),(280,15436898419),(281,4612208498113751253054),(282,113644635416986731909144632),(283,120410684514446),(284,702630268863225915),(286,563003285842886718),(287,14429708445),(288,63),(289,1486237360290619402),(290,12175328513094859710491),(291,963883580156223566),(292,8523413693780991590574),(294,8670987648019868377263),(295,1053962723422486682),(296,115459191160925),(298,396364600662540310),(299,1017933926604423282),(301,8043618185727237677083),(302,120410617782426),(303,481918149437308975),(304,13825916982),(305,12987070844371909402653),(307,6912663599),(310,129207314800782),(311,32989308600346),(313,15053052125886106165314),(316,50031738740758),(319,2454451368228723109277158426902562),(323,61146942259952657102114372654803025954),(324,124259244089458),(325,1058472920253874290),(327,8701693526506834715218835959111735),(329,120410080764018),(330,972895730905194610),(335,4464621029226359275576),(336,103366643630194),(337,117657945710681),(338,14630715485),(339,770174366729715774),(343,124257230536818),(344,11142315339769518088230),(345,563003285641347101),(346,37783396492990289057349692),(347,70730646931632093517963423),(348,4612167953620597448730),(349,4612231017211466842174),(358,7708211984171665776226566818062434),(360,12550660142),(362,968391028141899890),(363,124256894992498),(364,37783396492999086156791868),(367,4612122917624525439038),(368,157234122448925),(369,1040451924875927702),(370,4612194984015327379516),(372,37783175123059703584112682),(373,87421510426774),(383,1058466323519627468),(384,14362312793),(386,1058470169796796570),(387,1288147144863375386),(388,126456051392551),(389,121510733349021),(391,13825720350),(392,1585380329001853015),(393,8154005869466686513183),(395,2914918868505602547734),(396,8634112156672665083962),(397,12618117929806504124441),(398,37783396492990286909382681),(399,157236001693727),(400,43433863667734),(401,4161003546),(404,194620672491619),(405,66528306159728),(406,3984978655114472964138),(407,986407080079573106),(408,15705358563),(409,986406526230118514),(410,16443482301),(412,206716307021912),(415,1585335794821455960),(416,127008761372879),(417,842274297200484505),(418,102815746990234),(420,8634112154473641828406),(421,1058448728514576498),(422,12550791341),(423,120960977428594),(424,9003060573691461648498),(428,1058470169796755610),(432,995413729243398294),(433,1035911480870297624),(434,1621357445551800360),(435,891425031574052344718489354278),(436,127008760987814),(438,117570471175457090184601610),(442,927827291655569470),(443,4612208498113751007292),(444,8670956114024571551858),(445,981871590386417694),(447,1058470170803527855),(448,13651644583309428523058),(450,8043600154838469697559),(451,7018293144695921571928420030791706),(453,120410952958111),(454,986399382491603098),(456,1747451637511389250),(462,120407261962393),(464,103366643654770),(465,124259243876466),(466,102816485294194),(467,1040449725315407986),(468,1414224295265525810),(469,1666451723256750181),(473,118210050777247),(476,981897974974750798),(477,846820506821127387566534443087),(482,11437373169657520111647),(484,113262180704314),(486,128656685768782),(488,194067963306010),(489,123323420671525002857349186),(490,1751936541212622854),(491,752135226322731030),(492,1769950939722104838),(493,14315123789751604543522),(494,193522100306007),(495,1842008533760032774),(496,14362214489),(498,3449143),(499,1294366),(500,3514655),(501,3547451),(502,13651153631026661179442),(504,111829918476942290041921591),(507,129207314800791),(508,1837523629186318402),(509,3547423),(510,262474119626695491017844785186),(511,247605539200129040543652315146),(512,12617998506),(513,1824012830304206914),(515,1277980),(516,13825949754),(517,819738702582046743),(518,157244524519455),(519,3547439),(520,120410080772283),(521,15772377291),(523,10402381855),(526,3547447),(532,13872496542762679066649),(534,128657021952174),(541,3187019),(544,3514703),(545,3187027),(548,3449175),(549,3514711),(552,3514715),(555,1058448728716075162),(557,3514721),(558,1053962174002225353),(560,842269349196808334),(564,129206173646957),(565,3449191),(573,11437499272096421175334),(575,3481963),(576,119857237205085),(583,1053944579131490446),(585,3449203),(587,127006881923177),(599,14020088505352482938909),(609,7896044216647773003834),(611,963870386016215063),(631,1040455773166624918),(641,118208238706845),(656,102816283861146),(657,118210050654367),(658,206),(659,1657391190910009447),(660,235851083079711),(661,1425454),(699,8043744286519219970071),(711,1058470171944501402),(737,12617998487),(750,1687672),(753,118761685926041),(755,126454038577241),(756,10201464921),(757,3449209),(758,837722313356206107),(761,8486484160886587252763),(771,10603995166),(772,3481959),(779,15704342625),(781,14631010397),(783,14630527066),(784,981870488190722141),(785,98967590600800),(787,12483043386),(789,1360145915297783846),(792,120409074057373),(794,120409073991837),(795,14020088512500382261301),(797,819723859510845494),(798,1753174),(800,932341340871843994),(804,3481903),(805,11437373169657520209951),(806,10671571097),(807,13872496542763753201720),(809,129205234262191),(810,1044962121573064870),(814,118207567044679),(815,3416445),(816,1747451636638908482),(819,102815075917977),(822,120411020517526),(823,932341340804694166),(824,123615100178952994481725446),(827,14362542169),(829,12618009843415447429145),(830,13208413754460270542886),(834,108203104088588605979025455),(835,981870487116439579),(844,126452159619177),(852,87421711761558),(854,114852565094406983399596124),(859,127005338452137),(860,725166957623975991),(873,120410953302203),(876,120960977617083),(880,3416427),(881,127007486189710),(888,129207784399023),(889,1058466323049865370),(891,129207382008015),(895,113813010899103),(896,15053106169082507141186),(899,12550750369),(900,972895727750733974),(906,129207314800838),(914,1040449725517127830),(921,166033436925999),(934,98967590600816),(940,120960977617053),(944,238050106335263),(945,1932092072588992538),(946,1015905),(948,14020088509750865256508),(952,14020088512500852293692),(956,129207314800733),(958,127008023109787),(966,123615100291544634567647238),(967,122407096840658888262115334),(968,102816485294234),(971,14630527069),(972,123314123386405015691821122),(976,13872987473606244515896),(977,1053944574902657067),(978,981886981401468955),(981,963853891463290969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x11400986b90a6d 0x1140568524808b 0x132c01980d6808b 0x140429b81950366) (w 0x4d202cc013008a 0x1684012864f075a 0xdc419280f1055e 0x16a42d2813b01e6)) (q (w 0xb5a04ac1430336 0x2ae0798371064a 0xb5c1a981ab0585 0x52401780ab01be) (w 0xf140c081850c7a 0x66c28080950196 0xf942f580a10286 0x188c0ed86e1037e))) (q (q (w 0x14dc022819500b2 0x152a04ac5a30026 0xda41a680cb08f6 0x5941d7864f0b42) (w 0x6fc2f583e5012a 0x65402c86230b56 0x4c2d28537008a 0x35a02cc19b0b52)) (q (w 0x14042658033032a 0x11404ac0130a6e 0x83202cc059036a 0x77c1bb81b9050e) (w 0x18dc24380ef075a 0xe4a055c1a70946 0x3e41bb83b504fe 0x2ac19283710372)))) (q (q (q (w 0x121c2ce855d0a2e 0x16a431b81db0dc2 0x6540d384a30b56 0x4c2a580a10a6e) (w 0x2ae2d180450b4a 0x8cc179801b011d 0xac0ba805d075a 0x5140a182030c46)) (q (w 0x14dc0ca85a50b56 0x24c198402b8026 0x70416b862301e6 0x83c0eb81ed03de) (w 0x2ac0e184e70056 0x6bc1f585ab0a02 0x152c04a8537032a 0x168c022801300b2))) (q (q (w 0xbcc038816c8057 0xb9410580250042 0x860a4854b03ae 0x5140a180d30c45) (w 0x14040158021041e 0x168c2d280590b56 0x4c29b8045032a 0xdc419283688043)) (q (w 0x16841d280f30266 0x5140a185270c46 0xb32015c5a90b4a 0xb5c30d83250106) (w 0x75c0f381eb05ca 0x840ae802b041e 0x128c24380a10b56 0x1640ed86e1034e))))) (q (q (q (q (w 0x4c29b8045032a 0x952010c5a30b4a 0x18f41e2803d077a 0xda41a082210196) (w 0x16841ae852506aa 0x83c0a285270726 0x840b282d903ae 0x6fc0d383e5090e)) (q (w 0x16a402c85ab0142 0x14dc0ca85a30b4a 0x8602285010026 0x16ac07982e90189) (w 0x65419885a10e0e 0x8402280130a6e 0xc1a015c5a30b4a 0x162c0f282db09de))) (q (q (w 0x170c06284110576 0xdc41b983250476 0x78c0ed83e90dc2 0x16a42d580a101e6) (w 0x14dc0ca82050e0e 0x8402285010026 0x139a015c02b0b46 0xcc26580b505c2)) (q (w 0x14dc0f183e901ae 0x14dc0ca854b0026 0x8401585010026 0x65c2804021808a) (w 0x11619a81388057 0x1662ae82810abd 0x3a423087910191 0x92c0d8405d8212)))) (q (q (q (w 0x25611e8764811f 0x2ae08282f901d5 0x4f40d582890515 0xe4072818281a7) (w 0xdbc089810107fe 0xc9c1cb82dd023e 0x11ac1f281db0dc2 0x37e02c806f037e)) (q (w 0x15fa072c241045d 0x78415a40e98426 0xc9c15340ef8606 0x3c612082a10802) (w 0xab420581cd0081 0x99c2e040418b4a 0x904096852a81f3 0x1fc20b85088227))) (q (q (w 0x5c08c412d8482 0x174c0a685a4802f 0x1422099c2f3058a 0x15bc1108241062e) (w 0x87c0998295057a 0x135409c83ad0552 0xbc0268043003a 0xbc411d825d0666)) (q (w 0x4ce0c8812d05da 0xbb209ac3130a11 0x16940c8812d0422 0x90429f813307c2) (w 0xd8417641338026 0x94096801d04ba 0x506009853e8273 0x78428486a909d9)))))) (q (q (q (q (q (w 0x146c12f85d5012e 0x1642e485550b62 0x169409a85d2812f 0x4c29f82ed0b06) (w 0x14fc04b852b0cde 0x1bcc00e81490026 0x4e4012812d0a4a 0x75c10485d2812f)) (q (w 0x9042ea810d0802 0x4cc0b28368826b 0x7a406d80f10b82 0x172409981350186) (w 0x4fa061c12d0de6 0x12e0a280d50096 0x8ec02580f10b81 0x7e423b404b8b92))) (q (q (w 0x8241f4860906ce 0x170419381e303e2 0x4ec04984ed0196 0x12c0eb81c903d6) (w 0x14243a680e3028a 0x1754061866f069a 0x1b64179801d0a36 0xbc411d815f0a7e)) (q (w 0x5942e4809702b2 0x4cc012812d0de6 0x58a025c24100b2 0x24e12081ff02fe) (w 0x49c16885290a11 0x552061c53f0b06 0xa0c135822107c2 0x112c2c1812d05e2)))) (q (q (q (w 0x7c337842c81b7 0x30c025811881c7 0x30e09680db0496 0xdf40f083eb0751) (w 0x13b404285d5092a 0xc941c6821f073e 0x4cc2aa811d0456 0x4b4173828d0506)) (q (w 0x36e0c585c8810b 0x4cc2aa814f010a 0x3b2078c2410a56 0x9a409986f302ca) (w 0x5a076c12d05e2 0xac42aa801782be 0x9a4076835b0196 0x5942e482f10a56))) (q (q (w 0x4b437981f10c92 0x1752076c2410266 0x3b4371830b0472 0x3b62aa812d05da) (w 0x8ec1b983c70ba9 0xa0c078821905de 0x97c0f8847f01da 0x53c09685c90f46)) (q (w 0x90429581330aaa 0x1bdc04286f281db 0x15540a7812d01da 0x90406b40858266) (w 0x4c072853e81af 0x7c096866f0a12 0x10b2076c2910b06 0x3e076800f04da))))) (q (q (q (q (w 0x92c00982eb0081 0x7c096800f01c6 0x3e2007c2910b06 0x3c076852b010a) (w 0x90406d852a8083 0x6641a98714810b 0x47402082310a7e 0x3b4012801f010a)) (q (w 0x3e099800f0aaa 0x14ac3d182410215 0x7e096800f0de6 0x3401783d7091d) (w 0x4b400786f30cde 0x4cc2aa814f003e 0x694099401f8482 0xa426a80330aaa))) (q (q (w 0x4b40078097004e 0x106120801f0a12 0x104042c1a10ba5 0x4b4013802909aa) (w 0x1352014c097001e 0x75c1044041810a 0x48400540858482 0xbcc042808d041e)) (q (w 0x2d417882ed0ba6 0x1754099819b0082 0xa400a812d001e 0x4cc014802f034a) (w 0x1552005c2410aaa 0x142400584ed00ca 0x18c2005c141003e 0xc3200ac00b0096)))) (q (q (q (w 0x3c36c801504ba 0x174a00fc00b025a 0x174a014c4d5063a 0x4cc06184ab0ee2) (w 0x1b6417986f3002e 0x73c2ea81d7001e 0x5e005812d0096 0x9c00b80430051)) (q (w 0x175400f82ab0b4a 0x13b402581cf03ae 0x3c36c8133002a 0x44a005c00b025a) (w 0x56079800f824e 0x69a005c00b0a49 0xbf42ea40178482 0x1cc276800b0b2a))) (q (q (w 0x11a4257401f8c9a 0x3cc3d184a30476 0x165413781a703f6 0x15540f0800b00c2) (w 0x2b42ea852b0482 0x1cc276807d0166 0x4c200fc01f0c9a 0xf8405540278482)) (q (w 0x9042d284ed055a 0x88422081228053 0x7dc16180e703c6 0x15bc00580230b2a) (w 0x3bc2e940418482 0x10415f82c50baa 0x8c01f80290b06 0x13b4005807d0aaa))))))) (q (q (q (q (q (q (w 0x7c2d2864d00e6 0x17a43108106803f 0x7c0d38455047e 0xa6120800b0b4a) (w 0x2c2ca823d0ba9 0x7c01481cd0b4a 0x344067401f8482 0xf404f40298482)) (q (w 0x4c29f82410b06 0x41a01fc01f0a12 0x169400f850907a2 0xbdc2ea40418482) (w 0x169400585950082 0xb142f185e88083 0xfe01f81ab0082 0x4a2020c241025d))) (q (q (w 0x90404d404b8482 0x1ce120818480cb 0x412042c241030d 0x90416f408d8482) (w 0x26e12081a2812f 0x6ba061c2410479 0x9040df40db8482 0x3b612081da81c7)) (q (w 0x7c2077c24103c5 0x16400040f18482 0x3e602c83de8003 0x1982082c0590805) (w 0x1641fc410b80b2 0x48602c83d48227 0x27a091c05907b1 0x1640b3409f8482)))) (q (q (q (w 0x4b602c878e8253 0x402097c0590f19 0x164338410180b2 0x4ce12082068263) (w 0x1c0209ac2410411 0x1641b6413980b2 0x45602c81148277 0x8ca0a0c241053d)) (q (w 0x9040b541438482 0x55612082b2829b 0x15a0afc2410575 0x1643cc40578482) (w 0x59e02c827282c7 0x47a0b5c0590721 0x904196411f8482 0x5d612081ac82db))) (q (q (w 0x8620c0c24106e9 0x9040c941838482 0x61e120837a830b 0x8020c5c05907a5) (w 0x6320c9c0590482 0xc8a0c6c0590482 0x90416c41958482 0x68e12082e88333)) (q (w 0x5c2045c2410115 0x16403441718482 0x1a612080ce80b3 0x2aa04ac2410129) (w 0x90406f40ab8482 0x19e2908066819f 0x57400d800b007e 0xcca06fc01f0a12))))) (q (q (q (q (w 0x18403341a58106 0x37c0d2815d007e 0x18842f4808c80cf 0x142401880470b4a) (w 0x11e06f81a500ce 0xfe0238061007d 0x172023c02f01ad 0xab4147405d80fa)) (q (w 0x37e399852a80cf 0x1402054c0a90a01 0x99c28241a5863e 0x27417641a789ee) (w 0x486090810a835b 0x6be0a0865d0cf9 0x3e06d840f001d 0x1920d8c41d01b5))) (q (q (w 0x86c17f41b380c2 0xcc06b41b5844e 0xa4403c86f2836f 0x4d417e840680f3) (w 0x52e0a584068373 0x1ca0dfc123086d 0x34606881af005e 0x67e0cf83fd0735)) (q (w 0x6be2d181c50a95 0x47a0e0c2c5044d 0x14aa003c0070012 0x40c2954009869a) (w 0x70e1bf852a8207 0x12a0e3c5ed0b15 0xe1a05bc0b9016e 0xf404f40998132)))) (q (q (q (w 0x9d40cb85728393 0x59e07c8166839b 0x44a0ecc3390b71 0x70431e41db859e) (w 0x77609d83da8383 0x18f20efc0610329 0x39c12b40e581ca 0x7342e940e7827a)) (q (w 0xb3c0c541cd832e 0x6b20c5c2710226 0x23404f82f300c2 0x2741628725005e) (w 0xccc31e409d844e 0x27c030817483c3 0x18f401e81e38592 0x7a60c2853483cf))) (q (q (w 0xbdc06182cf0229 0xbb208ac0170946 0xf2c17981bb0146 0x28e03083af02be) (w 0x6ee141831b0c79 0x786017803d03c1 0xcca0f6c779032d 0x4bc0324047808e)) (q (w 0x1464106851e83df 0x3aa05cc0b9017a 0x8429540bd867e 0x166c0f7818a81d7) (w 0x6142cc85150b1a 0x3bc1f4801708aa 0x4c0f4852e830b 0xe7c19283408317)))))) (q (q (q (q (q (w 0xbc3928283029e 0x4820f4c0e30926 0x7a42a4806f05ea 0x38c249804f0072) (w 0x23412c87250506 0x3bc1f48065038e 0x18f411382c5005e 0x12640ec8525007a)) (q (w 0x18f411382c5002e 0x18f41718525007a 0x35c292802f007a 0x4860098178809f) (w 0xa0c001404f809e 0x18409782ed0872 0x65c179806504ca 0x115428883470592))) (q (q (w 0x3bc22583e9002e 0x14940c580130a6e 0xec00985410a5e 0x6ac39240038c7a) (w 0x149401780030077 0x78c29b4003809e 0x150431e809f04b6 0x3f413c8534813f)) (q (w 0x14bc0278003013e 0xe31e831f0026 0xe00183e901dd 0x27e06584970299) (w 0x13c06b802f0075 0x10a2001c5250006 0x166c1d781a10176 0xee1c285990992)))) (q (q (q (w 0x714027c6170b45 0xa0401040bb8a56 0x62e009853f0176 0x171c1c180a30b89) (w 0x124c00b84a30006 0xa6c10a40a381c6 0xc9c0e2c39f0736 0xe409784470146)) (q (w 0x1c40718493007a 0xe0406b80b9029e 0xc0718493029e 0x28c03a80e48147) (w 0xc0c5804f0662 0x6f412183728147 0x10f409c80c704ea 0x3b437080170946))) (q (q (w 0x35a05cc3830b1a 0x2e409780c78072 0x28c0a9818f0a2a 0x84027807100da) (w 0xfa4032818b0176 0x92c029406d81de 0x170403082310b1e 0x79c04780528147)) (q (w 0xc009853b0b8a 0x17cc2e080610146 0x1b400185a10006 0x184209858e80a7) (w 0x23e03680030462 0x10c1418049077d 0xec1af83ed075e 0x7d424c80530f4a))))) (q (q (q (q (w 0x53c00980e30926 0x1c4047818f02a6 0xec2bb80d68077 0xee0098071011e) (w 0x96c2c7824b04c1 0xc00982310076 0x39201dc06100da 0xb3c0024043808e)) (q (w 0x4bc232818d042e 0x1454071846b030a 0xd7c13d80710b1a 0x140b1818c800b) (w 0x1e9413d80c7025e 0x54c0c785150b1a 0x1c4030836b0086 0x16036803b00a6))) (q (q (w 0x3f431e81ed04c1 0x1154002825b0a82 0x1b4009803b002e 0x1840a3858e800b) (w 0x103201dc2310b4a 0x3bc1f4803b008e 0x4c0028537038e 0x654030806d0006)) (q (w 0xee1128170800b 0xb7405f8101023d 0xe6c1cf81c5019e 0x1024132803b02fe) (w 0x40918445086e 0x144c2a6803d0072 0x38c249852f0aa2 0x35c2a98319000e)))) (q (q (q (w 0x49c00280030026 0x30c0ed85588003 0x15242a5854d0ab6 0x117410f8253000a) (w 0xb5403780f90792 0x78431e84c10a92 0xbc01e80390066 0x4c2a5852f0a26)) (q (w 0x35c0008061000a 0x607783e900ca 0xf401c81bf0449 0xc1338550800f) (w 0x429580130a5e 0x1c33e4001800a 0x1382003c0e308d6 0x18c01dc54900f2))) (q (q (w 0x9942ac800700de 0x155400185510a26 0x4c297803d0c7a 0x142048001000a) (w 0x1e07783e900ca 0x144c098806f0075 0x42c089813b00ca 0x1e840a0829d04f6)) (q (w 0x1544289854d0ab2 0x5c24c85550a96 0xe400180ef07d2 0x5f4000803d0c7a) (w 0x4c002852f000e 0x606b80050812 0x702001c0590c55 0x3bc22d808d032e)))))))) (q (q (q (q (q (q (q (w 0x1fc1fb80a6800b 0x130c0ba863c800f 0x29c017839d0716 0xebc08a403b80fe) (w 0x10a405784c88087 0x166c00283af0902 0x1600b84990b32 0x254023c28107c1)) (q (w 0x1ccc01d40498c3e 0x2b429580db081e 0x43038007009e 0x13c05680de8077) (w 0xec280854b000e 0xee06d840f0002 0xb14042802f0e11 0x14ac30f80950256))) (q (q (w 0x36c20e8013015a 0x189c0a780010c0e 0x89c162809480a7 0x43038053000a) (w 0x14e16280c0800b 0x181c002861f012a 0x1601d80490002 0x52c1f885030c79)) (q (w 0x152c0008501075e 0x125c2d040498b52 0x32c0a0814d0442 0x132c03481a102c2) (w 0x140c057863d0546 0x169402480e109ce 0x152c2c585ab0b52 0x124c01d80050a02)))) (q (q (q (w 0x36c071844b083a 0xf9a002c00101de 0x140bc403b8002 0x362002c5250026) (w 0xee415282c9017a 0xa0400f4049839a 0x36c2078002803f 0x16637f811c8007)) (q (w 0x16200fc01f0075 0x89c2f340598496 0x19dc04d4063858a 0x8c40da85a90d72) (w 0x16605985ab00b2 0x53c02c821d02e5 0x2c400f854b09ce 0x14aa02cc0050076))) (q (q (w 0x145c27380210006 0x2c400f859d0a96 0x1402c804f0076 0x13419740038a4a) (w 0xb1433b80e10b16 0x152c2d085ab0282 0x2c427380b30b4a 0x428086b90b52)) (q (w 0xa0c01b81688077 0x8b4145863d0cee 0x384225858b01ce 0x152c01d85ab01de) (w 0x2c427380b30996 0x1400f80010a02 0x6bc29540018006 0x6000801f0042))))) (q (q (q (q (w 0x41c17986f70c35 0x91a001c0ef08b6 0x1312002c18104ee 0x19da00fc67b0776) (w 0x424295402180c6 0x16609f852a8077 0x14aa031c1270219 0x34295406d828a)) (q (w 0x1be06a852a801b 0x922038c1270859 0x9342954079824e 0x216337852a80ff) (w 0x14aa047c2b70a55 0x49c08c409583fa 0x2b609381108147 0x14aa058c6530a55))) (q (q (w 0xc1429540b988ae 0x2f6320852a8177 0x54205fc1270351 0x17429540c1824e) (w 0x31e1a5852a80bb 0x14aa065c6f10a55 0xd429540898112 0x17e02f852a806b)) (q (w 0x14aa067c3b30a55 0x409040d58d6e 0x27e110809e8003 0x36619e83370735) (w 0x58206fc2670b8d 0x10740d08069013e 0x1a6077844b01b6 0xa4a04fc2c90119)))) (q (q (q (w 0x8c4070c0010496 0x1494000824b0386 0x17140d185d881cf 0x28404540f98ba6) (w 0xa04005408b8b42 0x40631a80008143 0x28607380a101d5 0x2045c08b0b45)) (q (w 0xec00040e782b2 0x41e0ae80008077 0x2041c0830001 0x204000407b80f6) (w 0x1f603e80008103 0x2084c1eb0001 0x74c000407780ee 0x4360e780008217))) (q (q (w 0x2088c1d50001 0x72c00041038206 0x45633380008227 0x2038c0710001) (w 0x74400041198db2 0x47e2008000823b 0x2090c3590001 0x148c000407f80fe)) (q (w 0x49e0f980008247 0x2095c4110001 0xd0c000412f869e 0x4e61d080008263) (w 0x2018c0310001 0x2b400040a38146 0x2c60588000815b 0x205cc0b90001)))))) (q (q (q (q (q (w 0xd1400040bb8176 0x4fe29080008277 0x205fc0bf0001 0xe8c00040098012) (w 0x17602e80008283 0x20a2c15b0001 0x31c0004147874a 0x32e0658000818f)) (q (w 0x20a5c6310001 0x22400040c5818a 0x5363c880008113 0x201ac0350001) (w 0x64000405f80be 0x53e15080008033 0x2016c02d0001 0xb4400040cf819e))) (q (q (w 0x54e369800082a3 0x137a000c03f0001 0xfe2a0854304c6 0xe620acc2810115) (w 0x56e1a485430c76 0x101c3b880570b35 0x75c1f381090902 0x56202bc0170946)) (q (w 0x4340a4838101e6 0x8c406580e30926 0x28402780f900ae 0x8c406580f30116) (w 0x5240eb810a80af 0xcac1c085d50ed2 0x32c07582810b2a 0x5c25180890462)))) (q (q (q (w 0x28402b80e30926 0x18f418f803e80af 0x53c08483e70282 0xfec02b803b0662) (w 0x3ac00b845501b6 0x15e02b811d0076 0x226079803b03c9 0x15c03081950c0d)) (q (w 0x15c0ef85008117 0x8c403f40578116 0xcf419d813280ff 0x15e00980568117) (w 0x19da050c0810175 0xbc04081750166 0x20431e8085017a 0x7a042c057019e))) (q (q (w 0x56c18882c9015e 0x11242498455006a 0x38c00b8283046e 0x20431e8085049e) (w 0x15c11880cf0142 0x15c11880a101d6 0x1fc006805c803f 0x33c00f808f001b)) (q (w 0x12431e405d80ae 0x126067801708aa 0x88c02882850125 0x16842c585a30ace) (w 0x112424980490a6e 0x3431e805d01c6 0x3602b80cf003e 0x3402b807d018d))))) (q (q (q (q (w 0xcc400680c4803f 0x5b2006c013003e 0x143c27d84ff01ea 0x66429f401f8a0e) (w 0x1262a0853d0a86 0xfa40eb83e7063e 0x341a0863d01de 0x14608680b902ca)) (q (w 0x11609781910089 0x19540d5822906a1 0x27c31e4057844e 0xd4022861b00ae) (w 0x4fc101809500b2 0x43405c80eb028a 0x40c028800d018a 0xf9a01ac1110a4a))) (q (q (w 0x341a0863d063e 0xec07783e902ca 0xa141768534808b 0x1ab41f682f30506) (w 0x150429f853d0a86 0x38c02284a30926 0x18f401a8149002e 0xec0b2800d0682)) (q (w 0x1b40088058808b 0x11407380c900de 0x41c00680350206 0x240644011806a) (w 0x3406a814d0013 0x35409340118022 0xfe01f8536806b 0x11628681c90a81)))) (q (q (q (w 0x13fc28782fd004d 0x20c2038195004f 0x341a0863d00ee 0x44030803b02ca) (w 0x15e041801080a3 0xafc16280ab0111 0x6c03b8023080e 0x6e02b80510022)) (q (w 0x6c31e809902dd 0x3bc1f4845100ae 0xec008806100a2 0x3ac30d809e8037) (w 0x20c3be863d008a 0x4408980610272 0x6e006801b0076 0xec0798195003d))) (q (q (w 0x6c00880610106 0x3401a80b08037 0xbf40af401f8036 0x14f42a185350706) (w 0x101c01381c90a7e 0x17c1a0863d00ee 0x6c0088061001a 0x8e02b801f02ca)) (q (w 0x3bc1f481b30021 0xae403b84dc804f 0x141c27f84fb0a1e 0x7c02b8023004e) (w 0x22008c01100c2 0x4400680d5028e 0x260a880130036 0x3c432483090095))))))) (q (q (q (q (q (q (w 0x52006c00901e6 0x482008c0f10c92 0x164a00ac00d0462 0x171200dc1990372) (w 0x1a64342401f84ce 0x462011c5c70b9e 0x8c00d813505e6 0x5240248381003e)) (q (w 0x47c08881d700e2 0x3c4304800d0276 0x2400a80e30926 0x5606f8542801b) (w 0x11d4221812d0429 0x60c14b836508e6 0x5f40bf809b0782 0xebc00b8499019a))) (q (q (w 0x41200dc0410072 0x57c231829904b2 0x67c1cd83890652 0x3641f283af07da) (w 0x77200fc0e30926 0x35c07b80ff019a 0x3c4324800f0082 0xfa40d9800c8047)) (q (w 0x3600481a701de 0x7a013c0790011 0x3ec04d819d02f6 0xb142ee800b003f) (w 0x103c01780b70cda 0xdac1a380db01ae 0x2e00680e50012 0x16ac2c5859d0325)))) (q (q (q (w 0x3bc220818904ea 0xd606d840f016e 0xfb40878149027d 0xd42ba85650ae6) (w 0xb0415f82210506 0x38c24980ef08a2 0xb1400f85dc806b 0xe4017836b006a)) (q (w 0x18420780b701ae 0x7e06d83fb00ca 0x16542ea80430b49 0x18f400f85b10ba6) (w 0xd1c00580d7007a 0xc3c006800906d6 0x7e05f80088017 0x1ab407f82fb02cd))) (q (q (w 0x16a40f2859d0b16 0x128c13a801f009e 0x36c20780b7002e 0x7e00480d70072) (w 0x37400f801b0ba5 0x36c20780b7068e 0xfa4032831f01ae 0x6200dc00901de)) (q (w 0x21c0eb84e3016a 0x13140af83cb05e6 0x15d41e681370ae6 0x19401980610036) (w 0x128c07783e901ae 0xc3c005800d002e 0xe7c0bf80408017 0x9c39283250506))))) (q (q (q (q (w 0x124c017803d0c7a 0x36c07180d7081e 0xf9c006800b0012 0xcfc2ec400b82f2) (w 0x2a006c5a90b32 0x74051400b8026 0x9408640198012 0x54a00dc725040a)) (q (w 0x44090401d8496 0x134091801b0462 0x4600585250012 0x36c20783090081) (w 0x440b280790037 0x4629280130012 0x46008807d0015 0x92c00382050255))) (q (q (w 0xc0338536800f 0x84001c61b01de 0x1c009863d068e 0x193400880310a4a) (w 0x91404b401f8016 0x5ac14281570876 0xb2c163827d0992 0xeac07784510f56)) (q (w 0x1ca012c0e30926 0x16c265803700aa 0xc20e80250a6e 0xdac31e826501b6) (w 0x1c326801f0c36 0x149400980110012 0x16aa001c00b0062 0xfc04686b9046a)))) (q (q (q (w 0x4c31e83470042 0x3a413384be800f 0x4c31e808d0596 0x29c1288007022e) (w 0x115400c803100e2 0xc00480170932 0x193429280110026 0xe005807d0016)) (q (w 0x1e001813d0189 0xd8a005c07b0359 0xbcc00540118066 0x6600180d28017) (w 0x35a00fc0810059 0xc07040118022 0x9e0d88028804b 0x403580330641))) (q (q (w 0xc82014c0090006 0x4c0048029014a 0xa40db84c48053 0xa6187801304c2) (w 0x35c264809d098d 0x6dc26d84cb067e 0x84009801708aa 0xb60018029068e)) (q (w 0x23427e800b09b9 0x14040c3806902aa 0xb425d850d0a1e 0xc01483470042) (w 0x18f405281748017 0x14d426f80fd00f6 0x14dc2a1817702aa 0xc1a380210016)))))) (q (q (q (q (q (w 0x1642005c0290026 0x171c01085a10186 0x2c00880088043 0x13f406880008023) (w 0x9c0d083e508d6 0x12ec282850d01c6 0x2c00180090022 0x1d6407e81ba8017)) (q (w 0x30c17984df0a6a 0x1124169808d02aa 0x15042a1853701c6 0xc00584f7097e) (w 0x14c046400b8026 0x342008c0030016 0xa626585a90342 0x6429280210022))) (q (q (w 0x407183e508d6 0xc4004801f0c36 0x16a2008c00b0006 0x6626585a1004e) (w 0x9400580310009 0x1430d808c800b 0x18f433b80070032 0x2c01880090022)) (q (w 0xc1408000800b 0x2c1d385248023 0x44014401f8006 0x149400080750042) (w 0xf94001801f0662 0x2400280e308d6 0x8604080ac803f 0x132a012c0030012)))) (q (q (q (w 0x186c006819700d2 0x5c22a8031004a 0x19dc31e80050016 0x8430d400d803e) (w 0x19dc0068019011a 0x24002801f0c7a 0x5e4001800b0062 0x22c09440058026)) (q (w 0xc04164827b0706 0x18f4027808d07c2 0xc00380ed0cbe 0x2404180ac8017) (w 0x137a006c01d0006 0x5e00984dd0ec2 0x4c00483030029 0x101c092800a802b))) (q (q (w 0xfc0d28525001a 0x18f407783e908b6 0x66292800d0026 0x1d9400a826307b9) (w 0x3bc06d845b002e 0x3431e80190152 0x5629280130012 0x16a401183b70285)) (q (w 0x167428b85370b56 0x4c00082810a02 0x1c02780090c36 0x1d8a000c003002a) (w 0x3bc28085370d0e 0x4c000863d0016 0x22000c0150c36 0x600980010036))))) (q (q (q (w 0x5e41ee864b0055 0x10740cd809105e6 0x36c098811b08b6 0x24060806301de) (w 0x1ec08080b50212 0x4c292800d0c7a 0x40a58149000a 0x1c1258378800f)) (q (w 0x1494001814b00f6 0x11c04640038002 0x4ea003c7970022 0xfa4079806500c2) (w 0x1c28080ef001e 0x600180010012 0x1400080b30229 0x0))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h55 h59 h61 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u96 Z1646 96),Z3496,(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨Z660,(R u40 (R u8 Z2031 8) 40),Z3809,Z660⟩,⟨Z1044,Z2343,(R Z3972 u112 112),Z1044⟩,⟨(R Z1363 u59 59),Z2753,Z4119,(R Z1363 u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1746,Z3589,(R u73 (R u65 Z449 65) 73)⟩,⟨Z751,(R u98 Z2151 98),Z3868,Z751⟩,⟨(R u82 Z1114 82),(R u63 Z2402 63),Z4017,(R u82 Z1114 82)⟩,⟨Z1404,Z2958,(R Z4135 u112 112),Z1404⟩⟩,⟨⟨(R u73 Z541 73),Z1867,Z3686,(R u73 Z541 73)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2221 u111 111) u123 123),Z3924,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R Z4048 u124 124),(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1469 u61 61),(R (R Z3093 u59 59) u64 64),(R Z4154 u120 120),(R Z1469 u61 61)⟩⟩,⟨⟨Z618,(R u98 Z1938 98),Z3765,Z618⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2299 u61 61),Z3945,(R (R Z969 u67 67) u81 81)⟩,⟨Z1274,Z2656,(R Z4099 u124 124),Z1274⟩,⟨Z1510,Z3328,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u128 (R u96 Z1650 96) 128),Z3538,(R u1 Z212 1)⟩,⟨(R (R Z695 u6 6) u16 16),Z2093,Z3828,(R (R Z695 u6 6) u16 16)⟩,⟨Z1064,Z2362,(R Z3977 u120 120),Z1064⟩,⟨Z1369,Z2768,(R Z4123 u126 126),Z1369⟩⟩,⟨⟨(R u73 Z486 73),Z1777,Z3596,(R u73 Z486 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2160 98),Z3876,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1150 u7 7) u24 24),Z2511,(R Z4025 u112 112),(R (R Z1150 u7 7) u24 24)⟩,⟨(R u96 Z1421 96),(R Z2962 u123 123),(R (R Z4139 u112 112) u124 124),(R u96 Z1421 96)⟩⟩,⟨⟨Z548,Z1881,Z3719,Z548⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2229,Z3930,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1235,(R (R Z2615 u55 55) u59 59),Z4055,Z1235⟩,⟨Z1478,(R (R Z3198 u61 61) u64 64),(R Z4158 u120 120),Z1478⟩⟩,⟨⟨Z626,Z1997,Z3786,Z626⟩,⟨(R u82 Z997 82),Z2311,Z3954,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R (R Z2699 u120 120) u124 124),Z4107,(R u82 Z1319 82)⟩,⟨(R u96 Z1528 96),Z3337,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R u34 (R u1 Z1663 1) 34),Z3553,(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨Z721,(R u73 Z2103 73),Z3835,Z721⟩,⟨Z1076,(R u63 Z2388 63),Z3983,Z1076⟩,⟨(R Z1388 u95 95),(R u40 Z2871 40),Z4127,(R Z1388 u95 95)⟩⟩,⟨⟨Z517,(R (R Z1795 u67 67) u97 97),Z3633,Z517⟩,⟨(R u96 Z806 96),Z2177,Z3882,(R u96 Z806 96)⟩,⟨(R (R Z1155 u7 7) u55 55),(R (R Z2537 u81 81) u97 97),Z4038,(R (R Z1155 u7 7) u55 55)⟩,⟨Z1428,Z2969,(R Z4145 u120 120),Z1428⟩⟩,⟨⟨Z557,(R (R Z1903 u69 69) u97 97),Z3739,Z557⟩,⟨Z935,Z2239,Z3934,Z935⟩,⟨(R Z1256 u9 9),Z2623,Z4059,(R Z1256 u9 9)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3246 63),(R Z4162 u120 120),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z634,(R u40 Z2013 40),Z3792,Z634⟩,⟨(R u82 Z1011 82),(R (R Z2328 u111 111) u125 125),(R Z3959 u124 124),(R u82 Z1011 82)⟩,⟨(R u82 Z1331 82),(R (R Z2722 u55 55) u61 61),Z4111,(R u82 Z1331 82)⟩,⟨(R u63 Z1566 63),Z3456,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3577,(R u73 (R u65 Z440 65) 73)⟩,⟨(R Z747 u16 16),(R u34 Z2122 34),Z3858,(R Z747 u16 16)⟩,⟨(R u82 Z1107 82),(R u63 Z2396 63),Z4007,(R u82 Z1107 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),(R Z4131 u124 124),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z529,(R u98 Z1839 98),Z3651,Z529⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2195 u59 59),Z3886,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1167,(R u34 (R u18 Z2557 18) 34),Z4043,Z1167⟩,⟨Z1452,Z2989,(R Z4149 u124 124),Z1452⟩⟩,⟨⟨Z604,(R u40 (R u34 Z1916 34) 40),Z3760,Z604⟩,⟨Z961,(R (R Z2275 u112 112) u124 124),(R Z3938 u124 124),Z961⟩,⟨(R u73 Z1267 73),(R (R Z2645 u119 119) u123 123),(R Z4063 u124 124),(R u73 Z1267 73)⟩,⟨Z1506,Z3319,(R (R Z4167 u124 124) u126 126),Z1506⟩⟩,⟨⟨(R u73 Z651 73),(R u40 (R u8 Z2021 8) 40),Z3801,(R u73 Z651 73)⟩,⟨Z1032,Z2333,Z3965,Z1032⟩,⟨Z1342,(R (R Z2747 u119 119) u125 125),(R Z4115 u112 112),Z1342⟩,⟨(R u63 Z1572 63),Z3465,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R u128 (R u96 Z1647 96) 128),Z3517,(R u1 Z103 1)⟩,⟨(R u73 Z663 73),Z2064,Z3816,(R u73 Z663 73)⟩,⟨Z1051,Z2345,Z3974,Z1051⟩,⟨(R Z1364 u59 59),Z2755,(R Z4120 u120 120),(R Z1364 u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1763,Z3591,(R u73 (R u65 Z450 65) 73)⟩,⟨Z752,(R u98 Z2154 98),Z3873,Z752⟩,⟨(R u82 Z1115 82),(R (R Z2458 u16 16) u64 64),Z4018,(R u82 Z1115 82)⟩,⟨Z1410,(R (R Z2959 u123 123) u125 125),(R Z4136 u112 112),Z1410⟩⟩,⟨⟨(R u73 Z542 73),Z1874,Z3697,(R u73 Z542 73)⟩,⟨(R u82 Z906 82),(R (R Z2222 u111 111) u123 123),Z3926,(R u82 Z906 82)⟩,⟨(R u96 Z1210 96),(R u98 (R u82 Z2586 82) 98),(R Z4049 u126 126),(R u96 Z1210 96)⟩,⟨(R Z1470 u61 61),(R (R Z3094 u59 59) u64 64),Z4155,(R Z1470 u61 61)⟩⟩,⟨⟨Z620,(R u98 Z1948 98),Z3773,Z620⟩,⟨Z970,(R Z2300 u61 61),Z3949,Z970⟩,⟨(R u73 Z1277 73),Z2665,Z4103,(R u73 Z1277 73)⟩,⟨Z1519,Z3331,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R u128 (R u96 Z1651 96) 128),Z3539,(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z709,Z2096,Z3829,Z709⟩,⟨(R (R Z1070 u69 69) u81 81),Z2364,Z3978,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1370,Z2776,(R Z4124 u112 112),Z1370⟩⟩,⟨⟨Z497,Z1778,Z3613,Z497⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2161 98),Z3878,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1151 u24 24) u55 55),Z2512,(R Z4030 u120 120),(R (R Z1151 u24 24) u55 55)⟩,⟨Z1423,(R (R Z2964 u123 123) u125 125),(R (R Z4140 u112 112) u126 126),Z1423⟩⟩,⟨⟨(R u73 Z550 73),Z1892,Z3722,(R u73 Z550 73)⟩,⟨Z917,Z2230,(R Z3931 u112 112),Z917⟩,⟨Z1236,(R (R Z2616 u55 55) u59 59),(R Z4056 u112 112),Z1236⟩,⟨Z1481,(R (R Z3199 u61 61) u64 64),Z4159,Z1481⟩⟩,⟨⟨Z628,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3787,Z628⟩,⟨(R u82 Z998 82),(R (R Z2323 u111 111) u125 125),Z3955,(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),Z2700,Z4108,(R u82 Z1323 82)⟩,⟨(R u96 Z1529 96),Z3339,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R u34 (R u1 Z1666 1) 34),Z3572,(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨Z723,(R u73 Z2106 73),Z3837,Z723⟩,⟨(R u18 Z1083 18),(R u63 Z2390 63),Z3985,(R u18 Z1083 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4128,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z518,(R (R Z1796 u67 67) u97 97),Z3639,Z518⟩,⟨(R u96 Z809 96),Z2183,Z3883,(R u96 Z809 96)⟩,⟨Z1156,(R (R Z2538 u81 81) u97 97),Z4039,Z1156⟩,⟨(R u96 Z1432 96),Z2971,(R Z4146 u120 120),(R u96 Z1432 96)⟩⟩,⟨⟨Z565,Z1905,Z3756,Z565⟩,⟨Z948,Z2242,Z3935,Z948⟩,⟨Z1262,Z2636,Z4060,Z1262⟩,⟨(R Z1498 u125 125),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R (R Z4163 u120 120) u124 124),(R Z1498 u125 125)⟩⟩,⟨⟨(R u73 Z645 73),(R u40 Z2014 40),Z3793,(R u73 Z645 73)⟩,⟨Z1023,Z2329,(R Z3960 u126 126),Z1023⟩,⟨(R u82 Z1332 82),(R (R Z2724 u55 55) u61 61),(R Z4112 u124 124),(R u82 Z1332 82)⟩,⟨(R u63 Z1568 63),Z3460,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),(R u98 Z1735 98),Z3578,(R u73 (R u65 Z443 65) 73)⟩,⟨(R (R Z748 u7 7) u16 16),(R u34 Z2125 34),Z3860,(R (R Z748 u7 7) u16 16)⟩,⟨(R u82 Z1108 82),(R u63 Z2398 63),(R Z4009 u120 120),(R u82 Z1108 82)⟩,⟨Z1394,(R (R Z2934 u59 59) u61 61),(R Z4132 u126 126),Z1394⟩⟩,⟨⟨Z530,Z1852,Z3661,Z530⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2196 u59 59),Z3919,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),Z4044,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1453,(R (R Z3017 u124 124) u126 126),(R Z4150 u124 124),Z1453⟩⟩,⟨⟨Z610,(R u40 (R u34 Z1917 34) 40),Z3762,Z610⟩,⟨(R (R Z964 u67 67) u81 81),Z2285,(R Z3939 u126 126),(R (R Z964 u67 67) u81 81)⟩,⟨Z1268,(R (R Z2646 u119 119) u123 123),(R Z4064 u126 126),Z1268⟩,⟨Z1507,Z3323,Z1507,Z1507⟩⟩,⟨⟨Z654,(R u40 Z2025 40),Z3803,Z654⟩,⟨Z1037,Z2335,Z3969,Z1037⟩,⟨Z1344,(R (R Z2748 u119 119) u125 125),Z4116,Z1344⟩,⟨(R u63 Z1573 63),Z3467,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R u128 (R u96 Z1648 96) 128),Z3524,(R u1 Z104 1)⟩,⟨Z678,Z2076,Z3823,Z678⟩,⟨Z1053,Z2348,Z3975,Z1053⟩,⟨(R Z1366 u59 59),Z2762,Z4121,(R Z1366 u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z1768 u36 36),Z3594,(R u73 (R u65 Z452 65) 73)⟩,⟨Z755,(R u98 Z2157 98),Z3874,Z755⟩,⟨(R u82 Z1120 82),Z2488,Z4023,(R u82 Z1120 82)⟩,⟨Z1414,(R (R Z2960 u123 123) u125 125),(R (R Z4137 u112 112) u120 120),Z1414⟩⟩,⟨⟨Z544,Z1875,Z3703,Z544⟩,⟨(R u82 Z907 82),Z2223,Z3928,(R u82 Z907 82)⟩,⟨(R u96 Z1213 96),(R u98 (R u82 Z2587 82) 98),Z4053,(R u96 Z1213 96)⟩,⟨(R Z1471 u61 61),(R (R Z3096 u59 59) u64 64),(R Z4156 u124 124),(R Z1471 u61 61)⟩⟩,⟨⟨Z621,Z1958,Z3774,Z621⟩,⟨(R u18 Z972 18),(R Z2302 u61 61),Z3951,(R u18 Z972 18)⟩,⟨(R u73 Z1280 73),(R Z2670 u36 36),Z4104,(R u73 Z1280 73)⟩,⟨Z1520,Z3333,Z1520,Z1520⟩⟩⟩,⟨⟨⟨Z346,(R u128 (R u96 Z1652 96) 128),Z3540,Z346⟩,⟨Z718,(R u73 Z2097 73),Z3830,Z718⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2381 u112 112) u126 126),(R Z3979 u124 124),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1375,Z2789,Z4125,Z1375⟩⟩,⟨⟨(R Z511 u66 66),Z1780,Z3620,(R Z511 u66 66)⟩,⟨(R (R Z776 u95 95) u111 111),Z2170,Z3880,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),Z2513,(R Z4033 u126 126),(R (R (R Z1153 u7 7) u24 24) u55 55)⟩,⟨(R u96 Z1425 96),Z2965,Z4142,(R u96 Z1425 96)⟩⟩,⟨⟨(R u73 Z551 73),(R (R Z1900 u69 69) u97 97),Z3733,(R u73 Z551 73)⟩,⟨Z922,Z2233,Z3932,Z922⟩,⟨Z1242,(R (R Z2619 u55 55) u59 59),Z4057,Z1242⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3200 u61 61) u64 64),(R Z4160 u124 124),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z632,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3789,Z632⟩,⟨(R u82 Z1000 82),(R (R Z2325 u111 111) u125 125),(R Z3957 u120 120),(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),Z2710,Z4109,(R u82 Z1325 82)⟩,⟨(R u96 Z1538 96),Z3341,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),(R u34 (R u1 Z1668 1) 34),Z3574,(R u73 (R u65 Z434 65) 73)⟩,⟨Z724,(R u73 Z2109 73),Z3841,Z724⟩,⟨(R u18 Z1094 18),(R u63 Z2392 63),Z3997,(R u18 Z1094 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2912,(R Z4129 u120 120),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z519,(R u98 Z1827 98),Z3641,Z519⟩,⟨(R u96 Z815 96),(R Z2191 u59 59),Z3884,(R u96 Z815 96)⟩,⟨Z1158,(R (R Z2539 u81 81) u97 97),Z4040,Z1158⟩,⟨(R u96 Z1437 96),Z2977,Z4147,(R u96 Z1437 96)⟩⟩,⟨⟨(R u4 Z585 4),(R u40 (R u34 Z1906 34) 40),Z3758,(R u4 Z585 4)⟩,⟨Z950,Z2253,(R Z3936 u120 120),Z950⟩,⟨(R u73 Z1264 73),(R (R Z2641 u119 119) u123 123),(R Z4061 u120 120),(R u73 Z1264 73)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3317,(R (R Z4164 u120 120) u126 126),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z647,(R u40 Z2019 40),Z3799,Z647⟩,⟨Z1025,Z2330,Z3963,Z1025⟩,⟨Z1337,(R (R Z2726 u55 55) u61 61),(R Z4113 u126 126),Z1337⟩,⟨(R u63 Z1569 63),Z3463,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),(R u98 Z1739 98),Z3579,(R u73 (R u65 Z446 65) 73)⟩,⟨(R (R Z749 u7 7) u16 16),(R u34 Z2131 34),Z3861,(R (R Z749 u7 7) u16 16)⟩,⟨(R u82 Z1109 82),(R u63 Z2399 63),(R Z4013 u124 124),(R u82 Z1109 82)⟩,⟨Z1398,(R (R Z2935 u59 59) u61 61),(R Z4133 u112 112),Z1398⟩⟩,⟨⟨Z531,Z1854,Z3670,Z531⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2217 u111 111) u123 123),Z3920,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),Z4045,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1455,Z3091,(R Z4152 u126 126),Z1455⟩⟩,⟨⟨(R Z612 u68 68),(R u98 Z1936 98),Z3763,(R Z612 u68 68)⟩,⟨(R (R Z966 u67 67) u81 81),Z2294,Z3940,(R (R Z966 u67 67) u81 81)⟩,⟨(R u73 Z1271 73),Z2647,(R Z4085 u112 112),(R u73 Z1271 73)⟩,⟨Z1508,Z3325,Z1508,Z1508⟩⟩,⟨⟨(R u73 Z656 73),(R u40 (R u8 Z2026 8) 40),Z3805,(R u73 Z656 73)⟩,⟨Z1038,Z2339,Z3970,Z1038⟩,⟨Z1349,(R (R Z2750 u119 119) u125 125),Z4117,Z1349⟩,⟨(R u96 Z1644 96),Z3488,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),(R u96 Z1649 96),Z3536,(R u1 Z211 1)⟩,⟨Z681,(R Z2086 u9 9),Z3826,Z681⟩,⟨Z1058,Z2349,Z3976,Z1058⟩,⟨(R Z1367 u59 59),Z2767,(R Z4122 u124 124),(R Z1367 u59 59)⟩⟩,⟨⟨(R u73 Z455 73),(R Z1769 u36 36),Z3595,(R u73 Z455 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2158 98),Z3875,(R (R Z773 u95 95) u111 111)⟩,⟨Z1129,Z2499,Z4024,Z1129⟩,⟨(R Z1415 u32 32),(R (R Z2961 u123 123) u125 125),(R Z4138 u112 112),(R Z1415 u32 32)⟩⟩,⟨⟨Z545,Z1880,Z3706,Z545⟩,⟨(R u82 Z910 82),Z2224,Z3929,(R u82 Z910 82)⟩,⟨(R (R Z1231 u72 72) u120 120),Z2594,Z4054,(R (R Z1231 u72 72) u120 120)⟩,⟨(R Z1473 u61 61),Z3195,(R Z4157 u126 126),(R Z1473 u61 61)⟩⟩,⟨⟨Z622,(R (R Z1984 u7 7) u55 55),Z3784,Z622⟩,⟨(R u18 Z985 18),Z2307,(R Z3952 u112 112),(R u18 Z985 18)⟩,⟨(R u18 Z1306 18),(R Z2673 u36 36),(R Z4105 u112 112),(R u18 Z1306 18)⟩,⟨(R u96 Z1527 96),Z3335,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R u96 (R Z1653 u95 95) 96),Z3543,(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z720,Z2102,Z3833,Z720⟩,⟨(R (R Z1074 u69 69) u81 81),(R u63 Z2385 63),(R Z3980 u126 126),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1381,(R (R Z2805 u120 120) u126 126),Z4126,Z1381⟩⟩,⟨⟨Z512,Z1789,Z3632,Z512⟩,⟨Z804,Z2171,Z3881,Z804⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),Z2525,Z4034,(R (R (R Z1154 u7 7) u24 24) u55 55)⟩,⟨(R u96 Z1426 96),Z2966,Z4144,(R u96 Z1426 96)⟩⟩,⟨⟨(R u73 Z554 73),(R (R Z1901 u69 69) u97 97),Z3735,(R u73 Z554 73)⟩,⟨Z934,Z2235,Z3933,Z934⟩,⟨Z1248,(R (R Z2620 u55 55) u59 59),Z4058,Z1248⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3201 u61 61) u64 64),(R Z4161 u126 126),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z633,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3791,Z633⟩,⟨(R u82 Z1007 82),(R (R Z2326 u111 111) u125 125),Z3958,(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),(R (R Z2721 u55 55) u61 61),(R Z4110 u120 120),(R u82 Z1329 82)⟩,⟨(R u96 Z1540 96),Z3439,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),(R u34 (R u1 Z1669 1) 34),Z3575,(R u73 (R u65 Z437 65) 73)⟩,⟨(R (R Z745 u7 7) u16 16),(R u34 Z2119 34),Z3848,(R (R Z745 u7 7) u16 16)⟩,⟨(R u82 Z1103 82),(R u63 Z2394 63),(R Z3999 u112 112),(R u82 Z1103 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2922,Z4130,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z522,(R u98 Z1828 98),Z3644,Z522⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2193 u59 59),Z3885,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1161,(R u34 (R u18 Z2551 18) 34),(R Z4041 u112 112),Z1161⟩,⟨Z1447,Z2978,Z4148,Z1447⟩⟩,⟨⟨(R Z588 u16 16),(R u34 Z1911 34),Z3759,(R Z588 u16 16)⟩,⟨Z952,Z2258,Z3937,Z952⟩,⟨Z1265,(R (R Z2642 u119 119) u123 123),Z4062,Z1265⟩,⟨Z1500,Z3318,(R Z4165 u124 124),Z1500⟩⟩,⟨⟨(R u73 Z650 73),(R u40 (R u8 Z2020 8) 40),Z3800,(R u73 Z650 73)⟩,⟨Z1027,Z2332,Z3964,Z1027⟩,⟨Z1341,Z2745,Z4114,Z1341⟩,⟨(R u63 Z1571 63),Z3464,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3586,(R u73 (R u65 Z447 65) 73)⟩,⟨(R Z750 u7 7),(R u98 Z2145 98),Z3866,(R Z750 u7 7)⟩,⟨(R u82 Z1113 82),(R u63 Z2401 63),(R Z4015 u126 126),(R u82 Z1113 82)⟩,⟨Z1403,(R (R Z2938 u59 59) u61 61),(R Z4134 u112 112),Z1403⟩⟩,⟨⟨(R u73 Z539 73),Z1866,Z3684,(R u73 Z539 73)⟩,⟨(R u18 Z894 18),(R (R Z2219 u111 111) u123 123),Z3923,(R u18 Z894 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),(R Z4046 u120 120),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1464,(R (R Z3092 u59 59) u64 64),Z4153,Z1464⟩⟩,⟨⟨(R Z615 u68 68),(R u98 Z1937 98),Z3764,(R Z615 u68 68)⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2297 u61 61),Z3944,(R (R Z967 u67 67) u81 81)⟩,⟨(R u73 Z1273 73),Z2652,(R Z4095 u120 120),(R u73 Z1273 73)⟩,⟨Z1509,Z3327,Z1509,Z1509⟩⟩,⟨⟨(R u73 Z657 73),(R u40 (R u8 Z2027 8) 40),Z3806,(R u73 Z657 73)⟩,⟨Z1039,Z2341,Z3971,Z1039⟩,⟨Z1355,(R (R Z2752 u119 119) u125 125),Z4118,Z1355⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3495,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
