import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15435874390) (lf 548871) (lf 548871)) (lf 4094042157) (lf 16443416787) (lf 3309885)) (node (lf 792721505079361672) (lf 8929043885775664726162) (lf 8634112179769926238370) (lf 3506547)) (node (lf 3959676955) (lf 1548349) (lf 876591) (lf 102265050841116)) (node (lf 1384611) (lf 1679561) (lf 139104597410012) (lf 11677728814))) (node (node (node (lf 4764803079) (lf 16241279077) (lf 4764803079) (lf 4764803079)) (lf 3288719399) (lf 66526963769431) (lf 3293511)) (node (lf 14161436819) (lf 12685058197) (lf 6913024039) (lf 3416479)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 134706483585203) (lf 12214255646)) (node (lf 100617059377319) (lf 7047159881) (lf 3178761) (lf 126456051843126))) (node (node (lf 92919001391241) (lf 11879702701) (lf 136354006106264) (lf 3391835)) (node (lf 30238650327047) (lf 12282282134) (lf 16712016041) (lf 9664462864)) (node (lf 35736342749209) (lf 9298023808194401697948) (lf 139104664576213) (lf 12214255651)) (node (lf 3825606697) (lf 7315529805) (lf 3522847) (lf 138550948364346))) (node (node (lf 112710479126669) (lf 63225878470707) (lf 68725987057741) (lf 3178857)) (node (lf 88520954929289) (lf 94300641405253634983526424) (lf 15839617194) (lf 10201096216)) (node (lf 106113677861009) (lf 106115489988768) (lf 1693419988130136120) (lf 15435874339)) (node (lf 102816082665643) (lf 133604958691475) (lf 3277107) (lf 827459)))) (node (node (node (node (lf 1138823) (lf 16912449622) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 16443482325) (lf 3440961)) (node (lf 1812127763) (lf 3825639475) (lf 860261) (lf 3342709)) (node (lf 85772310036618) (lf 68723839311931) (lf 1933544) (lf 10469687324)) (node (lf 1482921) (lf 1876173) (lf 1139544861982818492) (lf 128654538260526))) (node (node (node (lf 1122439) (lf 16912449637) (lf 1122439) (lf 1122439)) (lf 11879702699) (lf 66526426882073) (lf 3211601)) (node (lf 86321931657363) (lf 1499191) (lf 15571149026) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 133605831098546) (lf 1597470)) (node (lf 127004935774343) (lf 15638012041) (lf 3178773) (lf 138550679928886))) (node (node (lf 1812045835) (lf 12953460911) (lf 190221686292506) (lf 3244381)) (node (lf 100615582834823) (lf 35737953558569) (lf 1925227) (lf 128652524994576)) (node (lf 53330676293663) (lf 1581121) (lf 139104933028021) (lf 12885426211)) (node (lf 7046766601) (lf 15906611405) (lf 3260709) (lf 12885688384))) (node (node (lf 1187979) (lf 102816619602099) (lf 139103053652125) (lf 3391851)) (node (lf 972865490711134356) (lf 1414163272303001642) (lf 16980484331) (lf 10201374744)) (node (lf 319523) (lf 614467) (lf 16712106216) (lf 16241279011)) (node (lf 129204227498123) (lf 5973385299) (lf 3408183) (lf 15436636262)))) (node (node (node (node (lf 1204363) (lf 15704342624) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 1540279456911474710) (lf 3178821)) (node (lf 10134659219) (lf 4094107701) (lf 1908965) (lf 3424633)) (node (lf 85837127663781805736280076) (lf 68723839311925) (lf 1990771) (lf 126454307012636)) (node (lf 1876149) (lf 56630687883271) (lf 3293443) (lf 102266795671606))) (node (node (node (lf 1368199) (lf 136354877866086) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 53332287234073) (lf 3359063)) (node (lf 1237015) (lf 11437233557518980268054) (lf 1908841) (lf 10939924496)) (node (lf 157232310509590) (lf 106115557138589) (lf 68727597867093) (lf 1875998)) (node (lf 127005875298439) (lf 7181262859) (lf 3424537) (lf 12482953274))) (node (node (lf 10403029131) (lf 11879686289) (lf 6510321749) (lf 3440993)) (node (lf 100065692762246) (lf 66524279136297) (lf 59930565173323) (lf 85772107743256)) (node (lf 53328528777233) (lf 1441187618913452080) (lf 9298276040563618513076) (lf 1335363)) (node (lf 15637815465) (lf 53331750363153) (lf 3309863) (lf 128655746220096))) (node (node (lf 1433735) (lf 133603213615283) (lf 138553297830044) (lf 3162479)) (node (lf 1269787) (lf 103916399648939) (lf 139104127639725) (lf 133051108442136)) (node (lf 1368227) (lf 1859779) (lf 68727329235005) (lf 16912449571)) (node (lf 129205167022219) (lf 6241853525) (lf 3211577) (lf 16241942642)))) (node (node (node (node (lf 1597587) (lf 15435874405) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 53332287348821) (lf 3293509)) (node (lf 12013723795) (lf 7852171285) (lf 7047274595) (lf 3187075)) (node (lf 121506840682651) (lf 68723570810909) (lf 1666395641519685682) (lf 138548935098396)) (node (lf 56628540203047) (lf 5973286983) (lf 3482023) (lf 12214517814))) (node (node (node (lf 40133852274697) (lf 138554169589866) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605713) (lf 136903761928345) (lf 3490135)) (node (lf 47830433718279) (lf 1396146124410372118) (lf 15638257833) (lf 105562780467216)) (node (lf 18144022470673) (lf 139101174472861) (lf 112434676557187076642734132) (lf 16643981342)) (node (lf 1384489) (lf 6241755211) (lf 3408159) (lf 126456320278586))) (node (node (lf 11476885643) (lf 12953460881) (lf 8389369941) (lf 3162467)) (node (lf 84628054252200188107210760) (lf 35737953443865) (lf 13355929156955920744490) (lf 95667712540696)) (node (lf 53330676293649) (lf 106115557105825) (lf 2039929) (lf 786467)) (node (lf 32438747504683) (lf 7718215763) (lf 3457327) (lf 704579))) (node (node (lf 10035389090458612408332) (lf 133602945163411) (lf 1585320401054597152) (lf 3482023)) (node (lf 32437673615379) (lf 103366643826858) (lf 15906480301) (lf 10469269532)) (node (lf 434217) (lf 630857) (lf 1711436585126035516) (lf 105564793733166)) (node (lf 8633913991695749628042) (lf 6241820693) (lf 3473723) (lf 16913031292))))) (node (node (node (node (node (lf 155659) (lf 15704342614) (lf 155659) (lf 155659)) (lf 3288702989) (lf 14832836821) (lf 3350935)) (node (lf 1204243) (lf 8929061900174174208146) (lf 8929260084949279064226) (lf 3539315)) (node (lf 3959644171) (lf 35738222026805) (lf 843823) (lf 105563585773596)) (node (lf 1417379) (lf 1745097) (lf 139104597409980) (lf 11677769774))) (node (node (node (lf 2617434119) (lf 16242221170) (lf 2617434119) (lf 2617434119)) (lf 3154468903) (lf 53332287348761) (lf 3342663)) (node (lf 1220629) (lf 16443220149) (lf 6912794663) (lf 3506557)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 134156727894226) (lf 12482723870)) (node (lf 127005338443943) (lf 5973286921) (lf 3293449) (lf 128655075131446))) (node (node (lf 110511187435657) (lf 106114751783081) (lf 6241804315) (lf 3440987)) (node (lf 47830836371463) (lf 100617260679318) (lf 15638012073) (lf 9664503824)) (node (lf 53328528793625) (lf 9298023808194401632412) (lf 139104664576181) (lf 12215148598)) (node (lf 7046832169) (lf 5436448781) (lf 3178789) (lf 12885450816))) (node (node (lf 918828891648401546) (lf 92484965266054652776169490) (lf 68725987057693) (lf 3211625)) (node (lf 119307817394327) (lf 1531963) (lf 15772434602) (lf 13087473688)) (node (lf 88521156264080) (lf 12953452704) (lf 1693419987324829752) (lf 15436374118)) (node (lf 129204361732267) (lf 116562394103954) (lf 3309875) (lf 1597541)))) (node (node (node (node (lf 1204359) (lf 827488) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 16443416725) (lf 3506497)) (node (lf 3422740499) (lf 4094074931) (lf 893029) (lf 3252619)) (node (lf 102264984453258) (lf 68723570860085) (lf 15839592624) (lf 10469769244)) (node (lf 1876137) (lf 1876181) (lf 3162371) (lf 133052584837166))) (node (node (node (lf 10134560903) (lf 16913309820) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 66526963769429) (lf 3244369)) (node (lf 99516339658901) (lf 31339772796967) (lf 127558852821158) (lf 85771570872336)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 2007157) (lf 704542)) (node (lf 100617059360903) (lf 127557845983368) (lf 3277077) (lf 105565599039546))) (node (node (lf 5033385995) (lf 11879702673) (lf 190221686226970) (lf 3318163)) (node (lf 83573018345606) (lf 35737953558553) (lf 7315742819) (lf 133050571571216)) (node (lf 35736342732825) (lf 35738222010417) (lf 136905641074869) (lf 12886237248)) (node (lf 11879653543) (lf 14832738445) (lf 3309861) (lf 12885729344))) (node (node (lf 1187975) (lf 100617462112403) (lf 138553297895628) (lf 3244397)) (node (lf 972861642219094152) (lf 1414163272303001626) (lf 15906726093) (lf 15369175064)) (node (lf 352291) (lf 680003) (lf 16712106200) (lf 16241680498)) (node (lf 102816082649227) (lf 6241820755) (lf 3424567) (lf 15704342595)))) (node (node (node (node (lf 1335435) (lf 16241279072) (lf 1335435) (lf 1335435)) (lf 12685025453) (lf 1540279456911376406) (lf 3195205)) (node (lf 10403094675) (lf 3825639445) (lf 1941733) (lf 3449251)) (node (lf 85837127663781805736230924) (lf 35738221912093) (lf 64329148424243) (lf 128653330300956)) (node (lf 1026919682631073954) (lf 12027736542807803314182) (lf 3326211) (lf 105565330604086))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 35737416622125) (lf 66526963769369) (lf 3408215)) (node (lf 47830433718291) (lf 1396146674501828646) (lf 13282128667113555558440) (lf 95667175669776)) (node (lf 157232243359766) (lf 139101174472885) (lf 68727597867061) (lf 15435874334)) (node (lf 6715398561535624495238) (lf 12175328511995280900106) (lf 3522841) (lf 12483035194))) (node (node (lf 11476770955) (lf 106114751733905) (lf 6510321741) (lf 3490145)) (node (lf 1253401) (lf 66524279136281) (lf 59930564976683) (lf 10200793112)) (node (lf 53330676293661) (lf 1441187618913452064) (lf 9150688575524852891828) (lf 1597603)) (node (lf 15637749897) (lf 1513254010118275088) (lf 3309867) (lf 133053792796736))) (node (node (lf 95667176423558) (lf 133602810945683) (lf 1585320401323098192) (lf 3211631)) (node (lf 32437673631771) (lf 103916399648923) (lf 130307900154029) (lf 136349643374616)) (node (lf 1400995) (lf 598083) (lf 1711436585663037532) (lf 16912769148)) (node (lf 6862972516324592599178) (lf 7852466261) (lf 3359035) (lf 16643981379)))) (node (node (node (node (lf 873787397950750854) (lf 15436914790) (lf 873787397950750854) (lf 873787397950750854)) (lf 8707709976289488486540) (lf 66526426882133) (lf 3342661)) (node (lf 14161207443) (lf 12685058227) (lf 7047274567) (lf 3219847)) (node (lf 121506572230797) (lf 68723570745373) (lf 1666395090623021106) (lf 286750)) (node (lf 88858040197222780681601030) (lf 5973352521) (lf 3514795) (lf 12214599734))) (node (node (node (lf 9740205152083657170950) (lf 136355683172466) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35737416572945) (lf 136354006204616) (lf 3539287)) (node (lf 47832447000599) (lf 100617327796375) (lf 136904835915977) (lf 9664225296)) (node (lf 35736342749213) (lf 139100905971869) (lf 139104933028083) (lf 16912449566)) (node (lf 3288670247) (lf 7315497035) (lf 3440927) (lf 128655343566906))) (node (node (lf 86321394720907) (lf 7084346957107568115856) (lf 8389369933) (lf 3195235)) (node (lf 84628054252200188107194376) (lf 66524816023593) (lf 130307900334251) (lf 100065759117336)) (node (lf 88521223381137) (lf 106115489988768) (lf 66528305946681) (lf 1335392)) (node (lf 32438747488267) (lf 7718232147) (lf 3506479) (lf 1597526))) (node (node (lf 10035389090458612408328) (lf 133603213598867) (lf 1859683) (lf 3359091)) (node (lf 2080595987) (lf 103366643826842) (lf 139104127393965) (lf 10940022812)) (node (lf 434221) (lf 11953940565911115726914) (lf 139104664527037) (lf 11677491246)) (node (lf 1417261) (lf 7852433429) (lf 3506491) (lf 786518))))) (node (node (node (node (node (lf 548875) (lf 16241279062) (lf 548875) (lf 548875)) (lf 7315267629) (lf 16443449557) (lf 3375425)) (node (lf 1543675923) (lf 8929061901273685835922) (lf 8929278099347788546210) (lf 3178869)) (node (lf 102814874558611) (lf 35738222026797) (lf 201217742258222) (lf 10469531676)) (node (lf 1482915) (lf 1876169) (lf 139104597278908) (lf 15369355310))) (node (node (node (lf 4764917767) (lf 16643981413) (lf 4764917767) (lf 4764917767)) (lf 1360113478899417126) (lf 66526426882121) (lf 3162443)) (node (lf 10182981059645284720658) (lf 16443154581) (lf 13208337187768711561254) (lf 3539325)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 134156727894194) (lf 12885426206)) (node (lf 100616656707719) (lf 7047028745) (lf 3375377) (lf 133053121708086))) (node (node (lf 900812294115631238) (lf 11879702697) (lf 6241738779) (lf 3490139)) (node (lf 47832447049751) (lf 35737953558581) (lf 136904835670185) (lf 15369109520)) (node (lf 35736342749201) (lf 9298010295745849426076) (lf 134706483601589) (lf 12482723875)) (node (lf 3825541129) (lf 7315628109) (lf 3195173) (lf 13087801408))) (node (node (lf 918828892453707914) (lf 92487031301390908245950482) (lf 105181121531399715324264476) (lf 3309929)) (node (lf 119307817394325) (lf 33539064487979) (lf 1941613) (lf 10201251864)) (node (lf 105563922071696) (lf 1597507) (lf 136905641238745) (lf 15704342563)) (node (lf 102815948431499) (lf 133055068520594) (lf 3326259) (lf 1876163)))) (node (node (node (node (lf 1335431) (lf 1876064) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 48934106587159) (lf 3522881)) (node (lf 3422773267) (lf 3557187605) (lf 958565) (lf 3375481)) (node (lf 1286173) (lf 68723570860077) (lf 1933488) (lf 10469810204)) (node (lf 1482925) (lf 1026937276964864194) (lf 3187075) (lf 136351119769646))) (node (node (node (lf 11208302727) (lf 128658296356966) (lf 11208302727) (lf 11208302727)) (lf 11745452199) (lf 53332287332377) (lf 3293521)) (node (lf 117108525703317) (lf 31339772796951) (lf 15571148966) (lf 9663922192)) (node (lf 1288047087694594070) (lf 139100906021037) (lf 68727597867123) (lf 786462)) (node (lf 127005875364007) (lf 7181279307) (lf 3326229) (lf 12482797626))) (node (node (lf 5033517067) (lf 106114751766673) (lf 190221015138330) (lf 3375457)) (node (lf 100065759912082) (lf 66524816023607) (lf 7315742795) (lf 136349106503696)) (node (lf 53328528777241) (lf 35738221944865) (lf 139104664330421) (lf 548899)) (node (lf 11342766217) (lf 15906480269) (lf 3326245) (lf 15369502784))) (node (node (lf 1433745) (lf 133602945179827) (lf 121510263619740) (lf 3309933)) (node (lf 972865490711134344) (lf 1414163272302936090) (lf 15906726061) (lf 126454038577176)) (node (lf 417827) (lf 811075) (lf 16712007896) (lf 16643981347)) (node (lf 129205167055019) (lf 7852433491) (lf 3506487) (lf 15705071722)))) (node (node (node (node (lf 1597579) (lf 16643981408) (lf 1597579) (lf 1597579)) (lf 15906250925) (lf 1540278906820018198) (lf 3227973)) (node (lf 12013707411) (lf 7852204085) (lf 2007269) (lf 3506553)) (node (lf 88521223397525) (lf 68723839311917) (lf 1666395641519816786) (lf 133051376877596)) (node (lf 1368103) (lf 1646665) (lf 3350935) (lf 12214362166))) (node (node (node (lf 1122313) (lf 133056611369066) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 103972048106303450790821912) (lf 3424599)) (node (lf 30238650343447) (lf 1396146674501828630) (lf 16712016103) (lf 100065222246416)) (node (lf 1318945) (lf 106115557073053) (lf 112434528969722038816768052) (lf 15704342558)) (node (lf 8486285992611741450374) (lf 1679437) (lf 3391773) (lf 12483076154))) (node (node (lf 1269899) (lf 12953460905) (lf 8389402717) (lf 3514795)) (node (lf 48932092846103) (lf 35737953542169) (lf 7181459531) (lf 10200834072)) (node (lf 53328528744465) (lf 1441187618913386528) (lf 9298262528114529304756) (lf 704547)) (node (lf 1044931881915957384) (lf 1728595) (lf 3326251) (lf 136352327729216))) (node (node (lf 1187857) (lf 102816619585683) (lf 1585320401323098144) (lf 3285391)) (node (lf 2080612379) (lf 103916399583387) (lf 16980484301) (lf 138548666662936)) (node (lf 1466531) (lf 630851) (lf 1711436585663037500) (lf 100067235512366)) (node (lf 8633859947400709554314) (lf 5973385237) (lf 3391803) (lf 16644595832)))) (node (node (node (node (lf 1105927) (lf 15704342629) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 48934106603545) (lf 3162439)) (node (lf 12013756563) (lf 12148170901) (lf 7047274535) (lf 3375485)) (node (lf 121506840682645) (lf 95509714816837451367415836) (lf 134706483716307) (lf 1335326)) (node (lf 88859811084653856798556166) (lf 7047094345) (lf 3547567) (lf 12214640694))) (node (node (node (lf 84122371432583) (lf 138554706460786) (lf 84122371432583) (lf 84122371432583)) (lf 106114751783085) (lf 119311240331416) (lf 3293529)) (node (lf 30238650327059) (lf 12282380454) (lf 136904835915945) (lf 13087408144)) (node (lf 53328528793629) (lf 139100905906333) (lf 136905641320661) (lf 11677319203)) (node (lf 3825541159) (lf 5167996941) (lf 3473695) (lf 133053390143546))) (node (node (lf 112710479093899) (lf 1466419) (lf 8389369885) (lf 3342691)) (node (lf 88520954929301) (lf 66524816023577) (lf 15839617250) (lf 102264782405656)) (node (lf 106113677893785) (lf 12953551024) (lf 1693419988130267224) (lf 1335397)) (node (lf 58827831894059) (lf 5839151123) (lf 3522863) (lf 786499))) (node (node (lf 11879456905) (lf 6863008549520194945170) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 32437673615371) (lf 103366643761306) (lf 9298226494919463764140) (lf 95667980976156)) (node (lf 827437) (lf 1679555) (lf 139104664395965) (lf 13087653934)) (node (lf 3288703019) (lf 14564368595) (lf 3522875) (lf 827478))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981398) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009357) (lf 14564368533) (lf 3408193)) (node (lf 3422724115) (lf 1482805) (lf 827491) (lf 3309941)) (node (lf 102814874558603) (lf 35738222026781) (lf 15906709681) (lf 13087506460)) (node (lf 1417385) (lf 1745101) (lf 139104060407996) (lf 126455514972206))) (node (node (node (lf 4765048839) (lf 16644874360) (lf 4765048839) (lf 4765048839)) (lf 97318524510375) (lf 48934106505241) (lf 3342667)) (node (lf 10182981059645553156114) (lf 1098981675319574676) (lf 128108608643239) (lf 3383707)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 134156727763122) (lf 548894)) (node (lf 127005875314855) (lf 15638143177) (lf 3457297) (lf 136351656640566))) (node (node (lf 1138699) (lf 106114751783057) (lf 190221686292554) (lf 3539291)) (node (lf 100615582834835) (lf 66524279136309) (lf 9150634525732254580904) (lf 126453501706256)) (node (lf 53328528793617) (lf 9298023808193998979228) (lf 139104933028053) (lf 12483584058)) (node (lf 7046897705) (lf 6241755149) (lf 3227941) (lf 12885606464))) (node (node (lf 11745239179) (lf 92487031319405306755432466) (lf 139103053717661) (lf 3342697)) (node (lf 720660063086346376) (lf 33539064487963) (lf 13429720636300764741676) (lf 10201333784)) (node (lf 1335331) (lf 581699) (lf 136905574121688) (lf 15704809578)) (node (lf 129205167038635) (lf 1744981) (lf 3359031) (lf 15435874371)))) (node (node (node (node (lf 1597575) (lf 15435874400) (lf 1597575) (lf 1597575)) (lf 11611234445) (lf 1540279456911474758) (lf 3547567)) (node (lf 5570453523) (lf 7852171315) (lf 1876195) (lf 3408249)) (node (lf 85837127663781805736280084) (lf 68723570860061) (lf 1900720) (lf 15369207836)) (node (lf 1876141) (lf 56630687899719) (lf 3260675) (lf 138550143057966))) (node (node (node (lf 1237127) (lf 133056342933606) (lf 1237127) (lf 1237127)) (lf 96768768688294) (lf 66526963769417) (lf 3162451)) (node (lf 954862087519248530) (lf 31339772698647) (lf 15503999142) (lf 9663963152)) (node (lf 157232310509594) (lf 139100906021021) (lf 68727329415221) (lf 827422)) (node (lf 127005338427527) (lf 5167996939) (lf 3375385) (lf 13087752250))) (node (node (lf 1155211) (lf 12953460909) (lf 1810525) (lf 3408225)) (node (lf 100065759912070) (lf 31339772715033) (lf 7315742763) (lf 138548129792016)) (node (lf 35736342732817) (lf 35737953509409) (lf 9298276040563618513108) (lf 1597475)) (node (lf 15637749927) (lf 53331750395921) (lf 3162407) (lf 126456722931776))) (node (node (lf 1433739) (lf 102816485367955) (lf 138553297895580) (lf 3342701)) (node (lf 972865490711117960) (lf 1414162721943142426) (lf 139104127639757) (lf 128653061865496)) (node (lf 811043) (lf 1728707) (lf 2072701) (lf 16644333688)) (node (lf 129204361715851) (lf 5704933397) (lf 3522871) (lf 16241279043)))) (node (node (node (node (lf 1335443) (lf 16912449632) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 1777753) (lf 3260741)) (node (lf 10403111059) (lf 7852236853) (lf 1892455) (lf 3539321)) (node (lf 103914654638235) (lf 68723839311901) (lf 1666395641519816754) (lf 136349911810076)) (node (lf 30239724199943) (lf 5436416071) (lf 3449251) (lf 13087719478))) (node (node (node (lf 22541666230281) (lf 136355146301546) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622097) (lf 136903762026649) (lf 3473751)) (node (lf 47830836387863) (lf 1396146674501730326) (lf 15638257865) (lf 102264245534736)) (node (lf 18144022470681) (lf 139101174472877) (lf 112434676543674628493180980) (lf 16241279006)) (node (lf 8486322021408760414342) (lf 5436448843) (lf 3359007) (lf 15369453626))) (node (node (lf 1400971) (lf 11879653521) (lf 6510321693) (lf 3539297)) (node (lf 84628054252200188107210772) (lf 66524816023605) (lf 7181262891) (lf 10939990040)) (node (lf 53330676293657) (lf 1441187618644951072) (lf 9298276040562678857908) (lf 1335382)) (node (lf 1400875) (lf 5839167571) (lf 3440943) (lf 138551351017536))) (node (node (lf 10035244966473436856328) (lf 133603213631667) (lf 1585320401323032608) (lf 3309935)) (node (lf 3959660571) (lf 102816351084699) (lf 16980484269) (lf 10469228572)) (node (lf 1859747) (lf 696387) (lf 1711436585662906428) (lf 102266258800686)) (node (lf 8633913990596238000266) (lf 7852499029) (lf 3440955) (lf 16912449603)))) (node (node (node (node (lf 2617319431) (lf 15705350250) (lf 2617319431) (lf 2617319431)) (lf 3288719403) (lf 53332287348809) (lf 3211591)) (node (lf 14161240211) (lf 16443154611) (lf 6913024071) (lf 3391869)) (node (lf 121508719763613) (lf 106115557187765) (lf 134706483716275) (lf 11677319198)) (node (lf 88859811120682653817520134) (lf 5436416009) (lf 3383707) (lf 15369420854))) (node (node (node (lf 92919001325703) (lf 138555109113976) (lf 92919001325703) (lf 92919001325703)) (lf 97318524526737) (lf 136354006204568) (lf 3359067)) (node (lf 47830836371475) (lf 12282380438) (lf 16712016073) (lf 9664380944)) (node (lf 18144022437905) (lf 9298023808194401697964) (lf 136905641320629) (lf 11678277678)) (node (lf 7046766631) (lf 6241787981) (lf 3490079) (lf 136351925076026))) (node (node (lf 95118293082253) (lf 32439284424723) (lf 68725987057749) (lf 3457383)) (node (lf 119307280507029) (lf 66524279021593) (lf 129758144512170) (lf 105563317338136)) (node (lf 106113677893777) (lf 12953551008) (lf 1693419988130267192) (lf 1876131)) (node (lf 90068884478223274941366282) (lf 102158438002440724053245970) (lf 3162419) (lf 1597536))) (node (node (lf 11879587985) (lf 8929061901273753084066) (lf 133606435250403) (lf 3424627)) (node (lf 2080595979) (lf 102816283967642) (lf 876647) (lf 100066027552796)) (node (lf 10773348927599370633250) (lf 1745091) (lf 139104127525053) (lf 11677646894)) (node (lf 4094009387) (lf 14832804051) (lf 3277117) (lf 1876054))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1814420c6a70b6d 0x175a422c12d1087 0x40409645d78d26 0x1ce43df8149108f) (w 0x212e02b80729093 0x182a306c59d0c19 0x21362df83570b36 0x1a42427c0f105f5)) (q (w 0x214e30488518d26 0x215e1ab88558abe 0x12a242cc1010f65 0x1a4c328485b88fe) (w 0x11e2348c69110bb 0x2104326485f8292 0x1a32431c13110c3 0x1a9c32648658d4e))) (q (q (w 0x17ce35385f290cf 0x179a32fc5990cbd 0x16742e0486590ca 0x21ae13b82be90d3) (w 0x21b606481ab0581 0x21be2ec86790b79 0x524438c0c5108d 0x1c7c0f6872290e7)) (q (w 0x21de06382be90eb 0x137243cc0b1057d 0x404097487b86e2 0x1b0243fc14910fb) (w 0x6a440c149028a 0x177a441c17504f6 0x9942e185df8d32 0xb34159488582fe)))) (q (q (q (w 0x22261848350910f 0x14ce299830b0ae9 0x4c2427c301109d 0x160a445c143016a) (w 0x1812446c20d0422 0x2246174888f8be6 0x1422449c5bb0261 0x6b4255489589d2)) (q (w 0x226627484dc912f 0xd5444dc8430261 0x1a7c350864e913b 0x228619782fa913f) (w 0x228e3ed87570035 0x194a452c59f0d39 0x22a630588a78caa 0x9541b148ab88ee))) (q (q (w 0x165e2cb85ea915b 0x218423b48af856e 0x1a7c35086069163 0x414083801a9167) (w 0x18fe353863e916b 0x166c2fd48b78c9a 0x17d635085f49173 0x22e432248bb8b72)) (q (w 0x1ecc19788169173 0x22fe31f869c917b 0x23063b987f90035 0x1d2e3e2874b0035) (w 0x1d6e3ad87df0035 0x1d1e3d787470035 0xd7c1b182130689 0xdec2ca861a9187))))) (q (q (q (q (w 0x16642ec48c58b9a 0x17663af801a8b33 0x1a9c2f3475f871a 0x23264298560918f) (w 0x17b2465c25d05d5 0x16fc15b88cd8b36 0x124c24a8580919f 0x234e349863491a3)) (q (w 0x235e20988d58b76 0x1a3446cc6a70c61 0x23762cb85ba91b7 0x6a46fc09701a1) (w 0x17723a1c7970e86 0x8f41b045dd8b3a 0x1e64166880691c3 0x6b416148e38f8e))) (q (q (w 0x1e6421087a691cb 0x236432648e78f36 0x23ae350869e91d3 0x20522cdc59b0b7d) (w 0x23b63cd87c9059a 0x1dfc18f82430325 0x84c3d887ff0eae 0x1e3c11e819291df)) (q (w 0x1e3a478c82b0ee6 0x64a478c8f10486 0xdea3abc7ff0eae 0x12542c148f38c22) (w 0x1dcc0c948f58926 0x140c25947739056 0x5fc2ca85cc91ef 0xdec149861b0b2b)))) (q (q (q (w 0x27402a801a8b9b 0x23e60f082fd05f2 0x15aa47dc6310825 0x82c17c48fd8a76) (w 0xbe247fc32106ba 0xd52480c2fb00b2 0x7ac3ad49039152 0x7b411749058f02)) (q (w 0x24260f684e0920f 0x17a2485c24906b9 0x14ec292490d8bea 0x244623f84de921f) (w 0x18cc489c6a10c81 0x245e23f8528922b 0x112248cc4b51065 0x9243c7491b87b6))) (q (q (w 0x247e25a8800923b 0x24860d184b90959 0x248e2f586931125 0xd822ebc5d70bd5) (w 0x249619b85eb849e 0x4c2493c29b0579 0x1c7c3bf892991ae 0x24b60d684ac9257)) (q (w 0x1c62497c3db105d 0x1c42498c309060e 0x1ef2499c7b9060e 0x6a49ac715060e) (w 0x12ba49bc72900de 0x844117493986e2 0x4c249dc2410a1a 0x15417e484d909a)))))) (q (q (q (q (q (w 0x1df400d493d83d6 0xa74057493f8e7e 0x250e07a870a9283 0x251624784950a45) (w 0x143a0dac1710369 0x3cc3884947839e 0x9a417c49498e66 0x12542b4494b863e)) (q (w 0x9d415f494d8922 0xe9c287494f818e 0x1dfc210878c92a3 0x1e04280881092a7) (w 0x1c2c22e881692ab 0xeae25b83aa92af 0x2566106821709c1 0x1eca4adc1dd05d9))) (q (q (w 0x8dc1ab495d85f6 0x19fe349867e92bf 0x1a9c33d49618bee 0x2596459835292c7) (w 0x259e33e86a10bd1 0x19ea4b4c25d05f1 0x124c27e48a5914a 0x25b6475868e92d7)) (q (w 0xaca4b7c60506a5 0x1a642c545d78bae 0x5fc00385c312e3 0x25d6258855e92e7) (w 0x1ce24bbc4330ac1 0xc0417d49798a5a 0x19f6350867c92f7 0x9742cf867b0a2d)))) (q (q (q (w 0xb343e8459f8c0a 0x25e439d467b906e 0x16342c5800692f3 0xadc43285628b17) (w 0x181418083528b1b 0xb34379497d85f6 0x223c176497f8596 0x9541a2835c911f)) (q (w 0x1de24c0c1870312 0x1e424c1c775059a 0x16742fe49858596 0x17f627285788b3b) (w 0x120a4bbc2d312ed 0x15ca241c177091e 0x15c271498788c6 0x262e16683569313))) (q (q (w 0x137a4c6c6910ac5 0xc042c2498f89d2 0x13a42c049918a56 0x265616687249327) (w 0x265e3e282cd0fe9 0x2666227852b0b09 0x1602486c90d05d1 0xbaa4cdc5870546)) (q (w 0x1a84334499d84c2 0x267e29585828cd3 0x14224d0c4b70a11 0x10242c349a389ca) (w 0x18be34c862e934b 0x1a6431249a78c22 0x26a625885628c4b 0xc942c249ab8a1e))))) (q (q (q (q (w 0x26be16987d4935b 0x142428681d1098d 0x26ce21485609363 0x15b24dac25d05fd) (w 0x1b5c00d49b783a2 0x25c430846d78dc6 0x155a4b8c37b000e 0x6a2bec57d0546)) (q (w 0x9dc17f41818302 0x2316462817e9373 0x1c224ddc4050b01 0x123c24049bd81ee) (w 0x240e48184748903 0x11be237838708e1 0x1e3a238c4090a45 0x218423a49bf8b0a))) (q (q (w 0x4b24e1c12d1383 0x9dc29449c5816e 0x272613582be938f 0x4ba4e5c6a10b71) (w 0x5144e6c2eb1176 0xb7c06c49cf8612 0x22ec17649d1806e 0x275649182b493a7)) (q (w 0xd4a4ebc31706a5 0xf2427e48c99192 0x276612a850a89fb 0x11e24edc4b50a1d) (w 0xd7a4eec41311d2 0x272c32049df82ba 0x40422588470c83 0xf741eb89709397)))) (q (q (q (w 0x8c4258850e93c3 0x27961ab856313c7 0x85427e49e785ba 0xbe24f4c50f0a12) (w 0x11e24f5c29f0546 0x3cc09649ed90c2 0x2dc21188d693df 0x115422549f1938a)) (q (w 0x112445b847493e7 0x145432a868093eb 0x180c31349f78c8a 0x27e600383b30b26) (w 0x64a4fdc2770a49 0x27fe2a289fd89da 0x9f2500c47f09c5 0x148c29481f10a8a))) (q (q (w 0x4439f847f1402 0x281612c83629407 0x233615a88cd0c71 0xad2503c2fb0eed) (w 0x282609688dd91ba 0x11d2505c4e90f1d 0xae231ac63510ba 0x217632a85ed0946)) (q (w 0x282a506c0c50ca6 0x2834505c47508aa 0x10dc36c81431256 0x149c12e856b082e) (w 0x3143c087870a7a 0x4c2507c77f0e3e 0x284e2088a1191aa 0x1dda50ac3cf13c2))))))) (q (q (q (q (q (q (w 0x14a442384db05fe 0x2834307825d0b82 0x1acc50a84790cae 0x24ac1c7839100d2) (w 0x11c3c1873d0ef6 0x1c7c06287810f0e 0x1a435945c18efe 0x283c4a985c1028e)) (q (w 0x280c3ba87810e3e 0x27b64f6812c8b83 0x4b22e0c0550b81 0x280e06288d791ae) (w 0x12aa507c1f11371 0x28660d38a178972 0x148c0f485450326 0x1e1439f847f1402))) (q (q (w 0xe3c1c88a149437 0x27c44f686b3071f 0x1b6405b80690286 0x14f42b58417086e) (w 0x11c3c1873d0ef6 0xe463c0871f0f0e 0x99418681df05dd 0x17ec35185330af2)) (q (w 0x115423a86530caa 0x174c2f184e90f1e 0x2fc00385910c96 0x132439e877b0186) (w 0x27b2299c10109ca 0x1acc299892b071e 0x1e0c39e877b00d2 0x4043c08787008e)))) (q (q (q (w 0x94c1b1438f8e3e 0x1acc50287788a67 0x174e09a81470292 0xe443c68953071e) (w 0x144438f87810202 0x283c3bb877f0552 0xe460e581b4871f 0x1542e08a1b071d)) (q (w 0x27c442e85be871f 0x1c7c0808143138a 0x2ec3c0878704ba 0x149c2b584370db2) (w 0x1dfc29e852308fe 0x14f429388830eee 0xbfa2dfc77d071e 0x1706441852909b6))) (q (q (w 0x16dc353864d1415 0x254c2e985b7908e 0x1dfc38f8781018a 0x1df42e087770ca7) (w 0x1a8432784748b83 0x15cc37e869f027a 0x1ddc4a98455116a 0x1cfc329871f0f02)) (q (w 0x15043c784e50efa 0x170404e85270a56 0x1cfc3be838f0036 0x8440f945bf8b7e) (w 0x170629484e31106 0x12c415e83910a1d 0x1a7c350868f0aba 0x1e344a984550ae6))))) (q (q (q (q (w 0x14f42a0878f0f02 0x1dd413c85270a56 0x13942e0847f0b7e 0x1cfc3be838f0036) (w 0x1c7c2db8776871f 0x16de19786fc8723 0x16fe22a84570f1e 0x193450686a711f5)) (q (w 0x11542df89be8b83 0x1dd42e084750b7f 0x2dc0a1839104ee 0x1b643c3825d0e3e) (w 0x105c21b84030f02 0x14f4293877f0ad6 0x64c0d282bc90bb 0x149c17c854512b2))) (q (q (w 0x1cfc4e3827709b6 0x2c407448b58f0a 0x4d40a184130db2 0x18cc2ae84750936) (w 0x1a7c350868f0c9e 0x102c3c784550ae6 0x102e29584050a82 0x27f434fc1a50581)) (q (w 0x1e1439f83910162 0x102c293826d0ba6 0x1c7c3c384e5116a 0x16fe22785be8723) (w 0x170606285c108e9 0x1bf445ac32313bd 0x52409e86d90ef2 0x9742df85c10286)))) (q (q (q (w 0x194c3bb840b0a4e 0x1e044a983910eea 0x1e1c272877f0e3e 0x186c1bd43918f1a) (w 0x16fe19c89de8817 0xe461c7885d0721 0x6a60c981a9142d 0x15140d4818713fd)) (q (w 0xe3c1c8847f0a46 0x179a0d4c7850e7e 0xe3e15a847510ce 0xe3a1c8c8b30af1) (w 0x1dd43bc89830292 0x186e32a86388bcf 0x275a31cc1f11105 0x17ba329c6570c1a))) (q (q (w 0xc3c17545ef8c1e 0x219e09a836290bb 0x4ba459c4170ad9 0x105c23a48fb90c2) (w 0x6a4275838c9257 0x6d20d4c7850efa 0x260e15e82bf0066 0x18424dfc0c50259)) (q (w 0x18461bd86590d32 0x15aa4fec86b0ee9 0x192c34349ff8a56 0x282e1bd85370c32) (w 0x283632888d30821 0xe3420083fd0ad5 0x6a43c2877d09d6 0x2c406289fc942b)))))) (q (q (q (q (q (w 0x1ddc35386310822 0x27d423a81010c9a 0x174c22a8a1512a6 0x1e3c1ea871f0f02) (w 0x6a60d4877f09d2 0x15b2318c09b057d 0x9b429246a7897a 0x18541bd4a158a7e)) (q (w 0x285e25a85668c2b 0x138250dc53b0b01 0x193423b4a1d83ae 0x28862958576943f) (w 0x288e29f826d0a4d 0x28962b5852b0ae5 0x289e2b9852b0ad1 0xdea514c1010895))) (q (q (w 0xa7c2ab46198c32 0x1dd2515c5230a52 0x13040c94a2d8582 0x160c14d89590a12) (w 0x15aa517c53b0a4e 0x9742e08a31882e 0x14fc51185270eea 0x130410581930ba6)) (q (w 0x1c7c27085090a1a 0x1e3c22a87870efe 0x1cfc3c281a9145e 0x16dc3bb473f8f02) (w 0x26c22dbc10101ea 0x1cfe3c281a90e7e 0x1de24d3c9a706f5 0x19543224a2f86aa)))) (q (q (q (w 0x195642387768c8b 0x28ce270820b0a19 0xad251ac4030ad5 0x194c23a4a37818a) (w 0x11542c0878e8ca7 0xc041ae4a39889e 0x28f607884489477 0x142a51fc32305f5)) (q (w 0x8340f94a418962 0x12c42ae4a4385e2 0x291e25a8508948b 0x1cfc524c47f09b9) (w 0x3c417f473f8352 0xafc01982bc9497 0x120e1b88482949b 0x12024a0c0951281))) (q (q (w 0x5d4141448182ee 0x6ce0b881b28507 0xf8a2a7c4950a9d 0x12542a943e386de) (w 0x155624a85548aa7 0xa02242c1770909 0x5cc0f9428182ea 0x7de0b981f683e7)) (q (w 0xf920fac17303e9 0x5c40db43e586de 0xa160ba8284836f 0x9fa2a8c4950aa1) (w 0x5d413e427f82ea 0x155e24a855684fb 0x131a0fcc17303f1 0x10242be44c78922))))) (q (q (q (q (w 0x290e0ba8a428afb 0x12ca0efc16b03bd 0x123429b44b38912 0xece1b483b28a6f) (w 0x14d229cc48d0a71 0x5b41334535891a 0x9960b6826484cf 0x66a131c16d04c5)) (q (w 0x122c273419b82d2 0xf7e1b583de89cf 0x6720cfc169033d 0xd9c1c9419d82d2) (w 0x11f60b7847c8727 0x1a7a47bc48911ed 0x5b4442469f8192 0x27e61b489f8910b))) (q (q (w 0x278249bc71d126d 0x60c47c49e186d6 0x293e09f884691f3 0x1a2c8c591000d) (w 0x163c00345938b26 0x163e2e1817e800f 0x5fa2e1c5c502fd 0x17240bf45c58b8e)) (q (w 0x5fe2e5817e8b8f 0xdea2e4c61306f5 0x19cc282437b8c2e 0x184e33b85048b97) (w 0x16d2282c6710a09 0x1a4c2d845b58d42 0x169e33c85a68b63 0x19622d9c60f0b65)))) (q (q (q (w 0x1a6430e460f8d32 0x173e34c85ce8c2f 0x196a282c6990a09 0x1a6c2e1461d8d36) (w 0x172634d85c88b87 0x18522e2c68b0b89 0x19d400346158d16 0x171e33a85c6800f)) (q (w 0x168a1bdc67506f5 0x192c31045a38c96 0x18b6325862c8c43 0x164231ec64b0c79) (w 0x192c30c45918c96 0x16b630185ac8c33 0x17922eac6030ba9 0x180c2c945e58c06))) (q (q (w 0x5c60b8801a8b27 0x6a0c2c1850035 0x59c00d417782ee 0x5ce0b9801a82cf) (w 0x6a0bac1750035 0x1d4400d41838306 0x192e3ae801a8c07 0x6a32cc71d0035)) (q (w 0x1dac00d465b8ec6 0x19ce37d801a8ce3 0x6a33ac76f0035 0x1ac400d46778ece) (w 0x3600681928037 0x64a009c0130325 0x1d4c0c94017802e 0x121c1b6847c8327)))))))) (q (q (q (q (q (q (q (w 0x17663f285d888fb 0x1212240c3710901 0x12542be4485891e 0x5de1b881768afb) (w 0x180a0b3c74f02cd 0x1f8c325460386ca 0x64e3f281928c97 0x196a32cc7290cb1)) (q (w 0x1fc4338465b8fd2 0x19ce38386728ce3 0x19da33ac7f50ce9 0x1af400d46778fda) (w 0x19e60a189f08037 0x1a2e212841b0c31 0x2172349c5f505d5 0x340ba469981ee))) (q (q (w 0x4044e2469b8026 0x1ac618383528d43 0x7d235ec3c90a19 0x190409746fb80b2) (w 0x158446d84108e0f 0x1a2e345817e8e3b 0x158a349c6930b71 0x3d44df474f90a2)) (q (w 0x1d4e37e871f0ea3 0x14a2238c3ff08e1 0x25aa200c5250802 0x1d76284850f042a) (w 0x4c406180bf0b25 0x1d9e18a85948ec7 0xf8a3b5c39106a9 0x2841f1476f8136)))) (q (q (q (w 0xd5c42985628fc7 0x143428482310962 0x5c006893e90bb 0xf5429349f18026) (w 0x294e07a89c494a3 0xafa4f4c4b513d1 0x8c43b54a5584ba 0x12d4284850f09ca)) (q (w 0x295e19285868ed7 0x112252cc0c51099 0x104252dc573117e 0x10a405b8449122a) (w 0x2ec38e4a5d87b6 0x297e32084488e3b 0x29862bc84e50a19 0x111c28a84d10ae5))) (q (q (w 0x144c22444d191d6 0x1432531c5770d32 0xcbc2c24a6589da 0x29a605d841094cf) (w 0x21e2535c03102e1 0xb4c38e4a6d84ba 0x29be30c86648e3b 0x10a405b813f1425)) (q (w 0xd4c4c8856094e3 0x18ec46c860d0d1a 0x139c30c866c94e7 0x12ca53bc20914eb) (w 0x14522e1c5c30cc6 0x279a53cc40f093e 0x16ec42088510c0a 0x93c190836094f7))))) (q (q (q (q (w 0x29fe078812c94fb 0x298a540c4ed0a15 0x1122531c45d01ee 0x18c2541c0f508ba) (w 0xa8c2c346318142 0x2a1e1518552950b 0x161a544c4b10a11 0x27c2543c581150e)) (q (w 0x12e428449f18f0a 0x150c19e89f11517 0x113c27a8a390b0e 0x240a51cc4570dfa) (w 0x269c1ef4a8d82a6 0x2a3e23f89b0934f 0x12ca548c1950955 0x11a41c64a93838e))) (q (q (w 0x2a5e2c38a9588ce 0x139a4ddc4031375 0x2a662b985770412 0x268a335c66b09cd) (w 0x15742b98a9b8962 0x2a7e14f82fa953b 0x1122550c61108f9 0x11f428b4aa387aa)) (q (w 0x2a9e19c8778954b 0x143a554c31502fd 0x11fc5154aab84b2 0x158c14a8536955b) (w 0x150c2924aaf8aba 0x2ace0d382c09563 0x2a4e2ae8a930ac1 0x2a4a156c2ad04c5)))) (q (q (q (w 0xd5255ac5c90cc6 0x2ade18a8575040a 0x2ae62bb889f08e9 0x2aee1a988a908e9) (w 0x2a6630c866d1531 0x2af617f832d03e9 0x2a32506ca0d08e9 0x173c0cd4a8d860e)) (q (w 0x2afe14d82808337 0x4b2560c2ff05fa 0xe9c44a4ac39162 0x2b1e12e82b4958b) (w 0x9dc3ba82d30569 0x41c17e4ac984ba 0x15da566c1f11597 0x12dc3ae4acf8602))) (q (q (w 0x214454e4ad18702 0x11f428a4a9d91d6 0x2b5613b82bc95a7 0x3b40778091015d) (w 0x2b5e52f812c8123 0x137256cc4f50b01 0x12fc1c64adb89d6 0x2b7e25d84a895bb)) (q (w 0x2b8621c84370719 0x15b2571c29f0aa9 0x12fc2b64ae5896a 0x2ba6184835295cf) (w 0x15a2575c30906a9 0xcb42c34aed8a92 0xca42c24aef89e2 0x2741404af18a92)))))) (q (q (q (q (q (w 0x2bd617c8af385fa 0x15aa57bc2750585 0x9a417d4af98a96 0xcf42c34afb864e) (w 0x15b257fc4f115fb 0xcf44f84b018982 0xc244814b038676 0x2c1e29f856a960b)) (q (w 0xbe2584c9650aed 0x1daa585c27703ce 0x2c0c37e4b0d8612 0x2c3e22784570b0a) (w 0xbea588c0b50259 0x9c42934b1384ee 0x268c2b94b158a7e 0x160a4d1c4550d3a))) (q (q (w 0x1f8c2924b1789ee 0xc841ae47e38a46 0x2c6e13b89829633 0x1e1a531c30f14c5) (w 0x2c763c484ff096a 0xe4a58fc4f515c1 0x164c4fc862306f2 0x1124012804b0112)) (q (w 0xde6208840f088e 0x2312311c21103e5 0x1a449f4b218376 0x18941d94b2380d6) (w 0x120c26e462591e6 0x130425a81b4964b 0x2ca62a3838c964f 0x1dec3c189ff1531)))) (q (q (q (w 0x13b4128850c9533 0x2a641e08a249657 0x29a254cc4c908ee 0xa8c17d4a698846) (w 0x1d4a597c29f165b 0x941c9475393be 0xde2598c411081e 0x29144d1437987b6)) (q (w 0x193c54e86509347 0x10ea54ec475148b 0x2cce2748ac51376 0x29e24d1c68d1345) (w 0x14b44d188d912c6 0x18745694b3587b6 0x2cd44d185cb12c6 0x2c922e5c3db0a5a))) (q (q (w 0x58c1b1461d892e 0x2cd6296857695a7 0x187a348c69108e9 0x3c4097461f8b92) (w 0x2ce60628130966f 0x2364264861d06f1 0x2a9c37e461d8c7e 0x6a60d48a489677)) (q (w 0xd7a442c2891109 0x1a1c29a4b3d82be 0x21a44234b3f8c32 0xa5c1f98b3e9683) (w 0x2b3a14bc5790ae6 0x12fc3ae4acf8a56 0x270443e4b43871a 0x2b144dd838c968b))))) (q (q (q (q (w 0xe1c21d4b4789d2 0xa8c1af4b498702 0x2d3625c89d89697 0x11fc5a7c4b70951) (w 0x236431f837896a3 0x11221bcc4750c9a 0x17841314b538e0e 0x31429780070a36)) (q (w 0x13942b98025093e 0x1874475840f0822 0x193432788d912c6 0xde407d80ff0202) (w 0x13241ed89f508ea 0x13742728a24800f 0x27e2131c64f11d6 0x2fc07f852f876e))) (q (q (w 0x4c409784470186 0x2a622f0c8410c7e 0x98c23b85e10d3a 0x107c20c8ae50906) (w 0x1dec39e8007082e 0x1e2c3bf83db0992 0x98e3c0871f0f1e 0x13fc58e84a90f0d)) (q (w 0x12d425445e18f12 0x2a6627f8786944b 0x12142f04b55944a 0x1452131c77d04c6) (w 0x18fc4b1844709aa 0x254c29689a30b96 0x1e3c3c082630f1a 0x174c3bf878b07b6)))) (q (q (q (w 0x4c2131c71f0f02 0x2d440d445cb90d2 0x14242728a268353 0x23ac39f84bf0bc3) (w 0x27f43bb49a38c9e 0x104408080b1018a 0x268c1ea89fd93ea 0x1e3c23a864d11b2)) (q (w 0x289e23f8a249347 0x14745a8cadb0719 0x12fc39f856b0a7a 0x1df44d184170ada) (w 0x17843c749a38f0a 0x2c7423a864f11d6 0x1dfc38f82631346 0x2b943c345e18f02))) (q (q (w 0x178420b878909fe 0x98c38f877f1346 0x21f43bb45e18f02 0x9742e0877504ee) (w 0xf54522852b0a4e 0x6a43c3865710d2 0x193446c89fd08ea 0xc8c3a941a988ea)) (q (w 0x9dc3ba80c50bce 0x40407a87770dfa 0x2b3c29345c184ba 0x2dc56445e785f6) (w 0x1ddc2f385c10db2 0xf5409780f10202 0x23ac32b85ef10d2 0x25ea2f3c4750c9e))))))) (q (q (q (q (q (q (w 0x1ddc3ba857904ee 0x3c408080c5099a 0x179c4fa8411088e 0x18fc47581a90f12) (w 0x11d4326864f11b2 0x1e042f0878d12a6 0x98c3c7871f0efe 0x98e09a835e8353)) (q (w 0x6a22f0c1490ef2 0x6a638f87810ba6 0x174e23a861d0c99 0x2b6c2f3cb290ad5) (w 0x225425a84bf0906 0x105c4a987850efa 0x1cf43bd84e90ba6 0x146a2e9c77f0f16))) (q (q (w 0x111c17d84d504ba 0x40431f89630eee 0x27d432680f10b6e 0x1864343461d88ea) (w 0x18745aa89528e7b 0xf6c2e98789090a 0x1c7c3bf877d0f16 0x187647e89528ba7)) (q (w 0xf8c39f4753882e 0xafc56289bb04f2 0x4b43ba80b10ad6 0x14ec2c185b7137e) (w 0x11b23c3c4e90efe 0x14ac4c985831606 0x225425884c30aba 0x268e27483810706)))) (q (q (q (w 0x1e344d18a8f09b9 0x194443488510f0e 0x1c7c3c284750cae 0x6a43c085d309d2) (w 0x1e040d485d30ea6 0x14ec58e85688ea7 0x2dc56486548f0f 0x9dc17787768cab)) (q (w 0x26fc225877509ae 0x97432a86d90b82 0x16dc0808a068b83 0x21e43ba465581e2) (w 0x170432a89bf025a 0x21a42f7859d0c7e 0x254c23a86570c9a 0x1d4c3c487870f1a))) (q (q (w 0x1c7c3bf87810ba6 0x2cec2f045c18352 0x6a42e08149027a 0x2ad20d4c7810e3e) (w 0x1a3423c855d073a 0x11543c745c18c9a 0x12b22e9c1a90f02 0xce451746558396)) (q (w 0x186c34046d98602 0x1dde29585188ea7 0x142c30682310db1 0x2c0c28a84b90d06) (w 0x264c23d85870a56 0x1bf4227889909d2 0xf6c3c081a908ae 0x1e1e2e9878b0efe))))) (q (q (q (q (w 0x174c3c384831131 0xe1c27a8a868f0f 0x153427b89f08f1f 0x2c0c587838d0b0e) (w 0x1e143be84b9096e 0x254e22b86fd089e 0x113c512878f0952 0x12143c081a90ba6)) (q (w 0x1e2454c877d0f0e 0x72c0d947878f0e 0x1cfc26188949347 0x264c2c3851d1606) (w 0x1bf4227889909d2 0x6a42e9878708ae 0x2c4516473f8f02 0x16dc0e5812d137e))) (q (q (w 0x16de2278585161e 0x16dc2a1865513e1 0x254c284850f09ee 0x1e322dbc71f0efe) (w 0x1614295853b0b82 0x181428782310db2 0x28e44a985b71082 0x113c3bd8783092e)) (q (w 0x114422985d30f0e 0x1e040d484570dfa 0x16de39f87891532 0x1e043c3861d0ba5) (w 0x10422dbc5b7082e 0x2a9c2f045c187b6 0x103a2f0c71f0292 0x178437e461d87b6)))) (q (q (q (w 0x1e040d485b708ae 0x14b446441a98ba6 0x174e44182fa8b6f 0x2dc2f0c3db1425) (w 0x111c48a84148cab 0x1bf645c82ec8db3 0x15aa39fc0b70261 0x15242c247838a92)) (q (w 0x1e26283835c8f0f 0x16123c6c0b513a9 0x150c2c149538a86 0x16042b285089377) (w 0x297c4df49fd89ea 0x10142aa4a0787b6 0x15a2517c569145b 0x54455c4a398546))) (q (q (w 0x11fc2924a4588c6 0x2a3e07b8448950f 0xbf254cc9ff0aed 0xcbc37f4aa783e2) (w 0x2ad622a84570f52 0x1382562c4551609 0x8c44814ac983de 0xf0c1fa85cc959f)) (q (w 0x44408781c10406 0x1736231865287eb 0x240a329c5270f49 0x1e9a581c31708c6) (w 0x7b417f4b0585ba 0x2c7602c8172961f 0x22ae22a88ab15d5 0x194a59dc30f0af1)))))) (q (q (q (q (q (w 0x2aea329c52b0a5a 0x164a5aac43305ba 0xd4a07cc0f901fa 0x15da5abc2d70622) (w 0xa561888353052a 0x2d6611982350b1d 0x223e184888f15d5 0x2d6e07d80ff0b21)) (q (w 0xd4a546c4571519 0x5fa16ac30305aa 0xbfa5aec233046a 0x1d0a5afc2fd0536) (w 0x2d863cf80170026 0x1dd43d0822b0959 0x1e8c4a8850109fe 0x11543d483a7112a))) (q (q (w 0xc411589a296c7 0x1e84256850f1347 0xbf25b3c3a716cb 0x1e4443481ed166e) (w 0x11d418083090cae 0x9243c981491206 0x1ea428787210462 0x140c3d18775112a)) (q (w 0x105c5b18b6709fe 0x2d925b1c79b074e 0x12d45b2c7a309fe 0x1e8c27f87a11692) (w 0x9cc49d8b609693 0x2d943a184b9094e 0x149c291807100de 0x13fc3d085010eea)))) (q (q (q (w 0x115454e42738f46 0x115c4fa493b8a5a 0x1e4437f8101153b 0x16145b083290676) (w 0x51c49d87a909ee 0x1b44d186b50a1a 0x12d425c81af0f4e 0x12141ed84a9095e)) (q (w 0x10141fe82730f4a 0x1e645a4838d0806 0x1dd43d087210f36 0x1e5c3d1850109fe) (w 0x9ce5b184170f3e 0x1e4a49dc00d16c1 0x51c0a486b5140a 0x1e640038b49826a))) (q (q (w 0x1e543cd84550e42 0x1e9413984170e82 0x2ccc25a8b24800f 0x1c3d4889509d2) (w 0xff4291400784e6 0x2d143c84b61880a 0x149c3d4888308aa 0xe1c20283fd168e)) (q (w 0x2d9620b879f0f2e 0x13ac286822909c1 0x1c45b2838d16cf 0x1c843cd8b4900de) (w 0x1e5c3d085030eea 0x1c1398b630f3e 0x11fc5b08b508eeb 0x1e7c3cb80070eea))))) (q (q (q (q (w 0xbf2003c27316c6 0x120c271427383da 0x2d2623f8b608eeb 0x16125a8c3fd07c5) (w 0x11542394b638536 0x24a605b892888e7 0x12aa5b2c4550ae5 0x113c23a4b698346)) (q (w 0x11d445b844696d7 0x113448a840e916f 0x2dbe13882f896db 0x10fe21f83830881) (w 0x24ea220c73d155d 0x9ec17d473d8f3e 0x2dc6198835e9277 0x2dce09380930255))) (q (q (w 0x14925bac1cf036d 0x8ba5bbc2710a7e 0x27417c4b798346 0x84c2864b7b85fa) (w 0x2dfe326847496fb 0x4ba5c0c4b50959 0xc041aa4b8381ea 0x2e1e0a886f6970b)) (q (w 0xa025c4c2610a2d 0x6542c64b8b853e 0x2e3625484af0962 0x2645c7c02f02e9) (w 0x2e4e120850c9723 0x5d25cac29b068d 0xa7c13e4b978132 0x157a5ccc5290a46)))) (q (q (q (w 0x7ac5604b9b90a2 0x2e760d682c09583 0x12a425781cf0365 0x138c31184dc973f) (w 0x2e861e4846c8c47 0x209a5d1c2610a31 0x9841594ba5929a 0xdb42438972974f)) (q (w 0x2ea61278b18890f 0x2eae30288c70565 0xbea5d6c031095d 0x25b42ba4abd957a) (w 0x2ebe293881292db 0x23125d8c4b50955 0x12fc2844bb3862a 0x2ede29d87e2976b))) (q (q (w 0x2ee629d856b16c2 0x10425ddcb610fc5 0x51c35c4bbd818a 0x137a5dfc7c90e4a) (w 0x3144ea4bc189da 0x2eee5dd856a9787 0x1f4a5e2c1530ded 0x19c25e3c6cb048e)) (q (w 0x2f264118013001a 0x2f2e121823d0d35 0x1edc009800d0e8d 0x5cc0b8822e979b) (w 0x2f3e0c98013001a 0x325e8c7310025 0x2f4432c4bd38e62 0x2dec32c4bd197a6))))))))) (q (q (q (q (q (q (q (q (w 0xbf4117803100aa 0x8bc02a8a6a97a7 0x2f561ed89f494d7 0x5ca5e6c0171799) (w 0x2dec5354bd78326 0x2f3e00b8bce97b3 0x7845eccbd905f9 0x1ca43988bcf17b7)) (q (w 0x1cc400b8bd097bb 0x160c204855297a3 0x157a5f0c58717bf 0x5c3a5496d92da) (w 0x2f8e3e6800d0026 0x15825f2c24114d5 0x83417d46918d22 0x11fc2574be785fe))) (q (q (w 0x2fae23f84aa97d3 0xcb42788bdf15dd 0x2f7e1968af495df 0x154a5f6c3ff07c5) (w 0x13dc5c949a5934a 0x2fc627884de97df 0x26942a84bf383c6 0x115422b87188aa3)) (q (w 0x1ecc22b8700934b 0x2fde22b86fe97eb 0x1ea25fcc4e90a15 0x14ec2c14bfb88aa) (w 0x18d631a85c097fb 0xd7a5ffc8eb0bf9 0xf2c0314c01863e 0x138a601c121024a)))) (q (q (q (w 0x14ac5284c0583da 0x301e29387d294a3 0x149a4abc9a512ad 0xd42604c93b013e) (w 0x2e4415e4bab9756 0x9045e84c0b8582 0x140c38f4c0d848a 0x303e0d881ab0e66)) (q (w 0x13fc0d481ad0e65 0x78c5e04c118a02 0x27ac02c82fa9827 0x196260ac29f0546) (w 0x7da60bc06900d6 0x95c5e84c1980ae 0x22c1564c1b84a2 0xc941ae408b8512))) (q (q (w 0x13a454289928513 0x2a1625a850a855b 0x30762a483290b05 0x1bdc0868a3508d9) (w 0x1ca428784bf152a 0x2bc41e485490e62 0x141c5764a35983a 0x15a251acc1d146a)) (q (w 0x25441c64c1f8982 0x1c7a610c7290e62 0x1cd46108c0d0a02 0x151c28484e909ea) (w 0x143a610c4c1183e 0x9541444c23848a 0x1304610856c984b 0x28d651a8c2197a2))))) (q (q (q (q (w 0x2f42613c4e90b05 0x1cd2614cb010f06 0x15944c98c2b89fe 0x1432616c4b50e66) (w 0x1c945468c2f8462 0xe3427a85830666 0x30b454a84030dee 0x12fc2b28bd10e5a)) (q (w 0x1c8c39887290982 0x15966148417146a 0x15962b28aed1841 0x161251ac4b50e65) (w 0x115423a4a8d8676 0x30a61d3885a9843 0xe3238ec4290e39 0x30c62758c2d896e))) (q (q (w 0x2e7c5e8826d0802 0x240f781e91492 0x12bc0e787310e52 0x7ca619c85b08fe) (w 0x2841388659035e 0x30c261ac5230a4a 0x8445e88c350a8a 0x12bc0e787310e52)) (q (w 0x2924619885b08fe 0x30d622785869867 0x30ce23f8c3309c5 0x105c210856d0e71) (w 0xd040c68342986f 0xd0e1ed86d88683 0x1b6a36cc32105f9 0x2e9261cc7a70852)))) (q (q (q (w 0x1b9a61dc80d0842 0x205261ec4210852 0x30fe61e86f30846 0x31063fd84330dc9) (w 0xa0a621c24306c5 0x28614f85210142 0x148661f8c41100d 0x15d2622c29f0579)) (q (w 0x108c40948a5914a 0xcdc1ae4c478de2 0x15c1174c49847a 0x313611e8bd09897) (w 0xb0415e80990505 0x314610b850c989f 0x314e19a833117a1 0x14462ac3cd00c5))) (q (q (w 0x146092812b0b0e 0x315e12a824f17a1 0x1ccc62ccc330e6d 0x17043a9851a98b7) (w 0x1304287475387b6 0x2c4609b8b1098bb 0x317e20b856d0a41 0x159a630c8e708e9)) (q (w 0x12541c58491087a 0x17543134385870a 0x189e191835e8bab 0x220435681590e59) (w 0x22062a5838c82b3 0xa9a631c0ab01dd 0x15dc051825d0a56 0x17d4475810f05d6)))))) (q (q (q (q (q (w 0xe32051c30f0b6a 0x2b846314c658a9a 0xe041c3843c98c7 0x12161b8848498cf) (w 0x2c8a27ec49309f9 0x5645df4b2380da 0x30f661e8c40977f 0x294a34dc0170d35)) (q (w 0x5bc2434a53826e 0x121e0c68aee82df 0x28aa577c4931861 0xdac4d34945928a) (w 0x28ae2468b3e934f 0x2c0a312c3690c49 0x6446314b0382a6 0x33400580ce967f))) (q (q (w 0x33e0c9869a819b 0x2b0234dc27b1811 0x55c5aa4ac18022 0x205c09e871896ab) (w 0x2f363db8bcc9813 0x30c620085570a49 0x27c2620c3171611 0x14342488217179e)) (q (w 0x229c23a4c638a1e 0x31ae199835c98d3 0x8bc625821103ed 0x31be1c0896a98db) (w 0x31c6141800b0369 0x31ce24884930a15 0xb0263ac2171725 0x31bc2634c77805e)))) (q (q (q (w 0x31be02c8a6a898f 0x24da238c4710fc5 0x9ac15e4c7980e2 0x15a414f82be98f7) (w 0x4c00b867498fb 0x32064138c7f801a 0x204c641c5c10ff5 0x321e27284e0990b)) (q (w 0x2014644c52d1011 0x14241e6875c9917 0x2f4e0f68bd2991b 0x422647c4f70a19) (w 0x31b42864c91812e 0x2a0c45f85769927 0x325601780ca917f 0x58a032c3cd00c9))) (q (q (w 0x41417d4c9780da 0x87418f8c629933 0xc8418f8bce98c7 0x327604b82fa9937) (w 0x252c64fc6fb05f5 0x32a650c31f031a 0x295a651c2bd0066 0x9541ae4ca589d2)) (q (w 0x32a626d850a994f 0x2e6a655c4e90a19 0x13dc2c34b9b8a56 0x30c40d38480995b) (w 0x2c5a657c27715aa 0xbe2658c4f70aa2 0x5c0bb4cb38422 0x32d6247800d0026))))) (q (q (q (q (w 0x5c265bc269019d 0x8f458c4cb9802e 0x17fe2e385fe9977 0x1e9465ec52d0f4d) (w 0x3306121835c997f 0x2f62661c0b70b81 0x27c2944cc583da 0x332602a82fe998f)) (q (w 0x1962665c48309bd 0xbf2666c94f10da 0xbf2667ccb70656 0x333c17f4cd18602) (w 0x32da669c1a1199f 0xbe266ac24d04a6 0x57c1b04cd784ee 0x336e04b82fe99b3))) (q (q (w 0xcc15f4cdd857e 0xafa66fc27715aa 0xcc0d28ce1996e 0x338e18082f8834b) (w 0x12ba672c4290b81 0x422673c485044e 0xc463b4ce980aa 0x9dc134855499d7)) (q (w 0x33be606822e99db 0x1cb266ec27519b9 0x131c2874cf188c6 0x33ce0d682bc898f) (w 0xafc16081a7196d 0x1124528857699eb 0x11d444f8b3494a3 0x28be517856c99ef)))) (q (q (q (w 0x12e42874cf98982 0x33ba67ec25519f7 0x13fc38f873503da 0x73c25c87330a06) (w 0xc7c5e882550a1e 0x30cc39a4cef8642 0x12f45174cff8e6e 0x10a405d858c9a03)) (q (w 0x98415a458d85a6 0x229645285169a07 0x27ea682c32905f5 0x5c36b4d07965a) (w 0x1bac00686eb0026 0xe8c20c88c49a13 0x11dc1e38207038a 0x1ec1aa835710be))) (q (q (w 0x169c302864d00f2 0x19da03dc5bd1082 0x207c00b8013001a 0xe8e0d082c0838b) (w 0x5ca1e3c1e116f5 0x15a240fc017001a 0x34362c18d0b8a0e 0x343e28185011059)) (q (w 0x27c2686cd0d06b9 0x263c0e2824f0a02 0x5c009800d02e6 0x12542a48cb50326) (w 0x93c653890b1a1a 0x9241174d0d86ba 0x263c0e2850113e2 0x340b88cb502e6))))))) (q (q (q (q (q (q (w 0x15645d280170026 0x343419983370326 0x15a42bd89d89a23 0x34366888d0d0982) (w 0x143a688c53b0ad1 0xbe2689c4c104aa 0xc942c14d15864a 0x34660db8c4a9a2f)) (q (w 0x346e372878d0f31 0x347606280b50dc9 0x347e33984570eb5 0x4c00b800d0eb5) (w 0x3dc08086f69a43 0x349607a87009a47 0x1ec2693c031036d 0x34a636e8723016e))) (q (q (w 0x347436d80b70f31 0x4fc0a186c09a3b 0x34b6009801a9a57 0x196a690c80d1a41) (w 0x206c0098017001a 0x34c6199835e9a5f 0x42a699c0171791 0xd5269ac0150032)) (q (w 0x1f243608bbf046e 0x34e606282b69a6f 0x2fc269dc0f31621 0x5041a94bf183ce) (w 0x6941604d3d8596 0xe3454a878e9a7f 0x13823c7c7df101a 0x129c26e4d4189d2)))) (q (q (q (w 0x260c15e84e90a12 0x350e4aa8189053e 0x139426f84a70a11 0xc24176857503ae) (w 0x1cb40808d43102e 0x260c15e852b12aa 0x1a8c2fd8189053e 0x5c26a1c7b30f92)) (q (w 0xcc1518c15193a 0xce14f82bd057e 0x32126a1c7df1a86 0x351629f84b51166) (w 0x112422683b90c49 0x32141ed84250836 0x106e3fd880b1026 0x150c2a2876f1559))) (q (q (w 0x76c6a288150836 0x234c4aa8501044a 0x211c2dc85bb1226 0x4d4118872d0202) (w 0x176c6a1835f06ba 0x260c3c082a3101a 0x2c415e81950312 0xcc3d9829f057e)) (q (w 0x404099441b8fbe 0xa7c15f80b10e5a 0xcc3d9841b0b36 0x11ec4fb441b8fbe) (w 0xe344a18adb0892 0xab44d0844f0f1e 0x2554281880f09d2 0x1cb43c087df101a))))) (q (q (q (q (w 0x15343fd881307b6 0x109629585430a92 0x4b42edc6411505 0x277c09a870b1286) (w 0xc5c45f478f86be 0x27de40b870b12ae 0x191c6a1c8690265 0x3bc202854e9a8b)) (q (w 0x237c030802b167e 0x4d45df81250256 0x351e06682a50546 0x11f41ccc3990c21) (w 0x234c28a8c85082a 0x16ec28185010cfa 0x116c6a3812d0b72 0x3514224844f08b2))) (q (q (w 0x2c43ef880b0fba 0xf6c3e489f7102e 0x14ac39687fb1026 0x3c4080895c88b3) (w 0x88c15b46118e5a 0x16ec2fa859705da 0x184235495d8b72 0x1c2a6a3c1250242)) (q (w 0x4d45df8d470276 0x1ecc184895d137e 0x1f2440b872d05f6 0x352e281880e9a93) (w 0x27ac0fa8d4d955a 0x237c1f180090216 0x15144768d49012e 0x63440684590a7e)))) (q (q (q (w 0x106c3cd8781054a 0x184421287fb0162 0x255222cc29f0546 0x204c29f85451a9a) (w 0x11643c783d507b6 0x1fec0668425102e 0xa8c40680b10e5a 0x30b2066c41b0f02)) (q (w 0x203c23f84a915b6 0x1f7c40689550a06 0xe62212c5450f02 0x321420a847d07e2) (w 0x19f446983b90a2a 0x16ec6a28449089a 0x3144df83db0b72 0x184428185010ff6))) (q (q (w 0x202c3ee84251026 0x1e6c3c0829f0a56 0xa8c1af81350836 0x13ac57043998e5a) (w 0x12d422cc56d148e 0xb2c47686e7185b 0x106c3cd87df101a 0x203c4aa83990f92)) (q (w 0x32126a4c7810a06 0x145420b86810c36 0x289425a847b0ada 0x35363fd881307b6) (w 0x1b046a7c2371099 0x1b9c074813502b6 0x20542a7871d080a 0x113c15689f71a9a)))))) (q (q (q (q (q (w 0x204c1ed8d450892 0x106c3cd82a50a56 0x25541cc87c9019a 0xa8c3088503101e) (w 0x1e043fd872d053e 0x1cb2066c4251a92 0x1e6c06687fb018a 0xf6c5d140cd8836)) (q (w 0x140c48587808733 0x109648589548837 0x15da308c8950a9d 0x23ac17585190886) (w 0x1a224fbc5f50cfa 0xa3c13285350bca 0x2e8e2958a308bcb 0x159a6a2c57708ea))) (q (q (w 0x22222b3c4950922 0x4413e43918722 0xdfc4a24a439486 0x22fa4a2c37106de) (w 0x149a45fc31708ba 0x9341b04d4984ee 0x1bf637e844a9a9b 0x4ba6a8c89b06a5)) (q (w 0x35563028d539082 0x21a40974d5786a6 0x23ee47d84749ab3 0x1d9a6adc45f0c31) (w 0x214c1a847678622 0x117c2054d5d8ac6 0x11846ad445f88c2 0x6c406482c09ab7)))) (q (q (q (w 0x35862888c4e9abf 0x12ba6b1c1af095d 0x9bc17d4d65835a 0xb4416385949acf) (w 0xb460f58cc8858f 0x1d5a664c1051145 0x2e226b4c32d0652 0x3a25c4c8051916)) (q (w 0x173c0ce4d6b8192 0x173e011858f033b 0xd361a6834f12d9 0x228a1a7c45508ed) (w 0x2584174496d80de 0x81453a49618a2e 0x15e41f483b70736 0x1a74224847708ea))) (q (q (w 0x17ec2f98645114e 0x40444782ed0dfa 0x1bf60a4830908aa 0x223e2f9810105d9) (w 0x25ba6b6c4b50ad1 0x1f1c0a488e3111e 0x1ff43ec86fc92df 0x4c26b7c7c703ae)) (q (w 0x17cc17680f90182 0x10bc302845f1082 0x238c46483531612 0x1d543fe87d9100e) (w 0x1f1c0a483090f32 0x19ae2e2866a9ae3 0x35be3958d6f0ff5 0x1f1c0eb830912dd))))) (q (q (q (q (w 0x35ce48f850e92df 0x35b44b74d75892e 0x1324240872b0ff6 0x25be3d88d6f0a4a) (w 0x1d5a6bbc4ff1001 0x35ee1228d798482 0x35c429f8d771aea 0x1cac3fd852b03ae)) (q (w 0x25be4b787b11ade 0x2e2464584cb0ae9 0x1f1c184856f100e 0x89c2554d718f32) (w 0x13fc400891f1aea 0x17cc33f869d1ae2 0x121413082e90bee 0x35bc264896f100a))) (q (q (w 0x1f1c184879903ae 0x11542bc496f8f62 0x23ac27084e51adf 0xc240a483530c0e) (w 0x238c3958d718ff6 0x13ac2704d7d8f8e 0x15b429e8adc9aff 0x1b946bf8ae10ad6)) (q (w 0x1f6c3ff8d710596 0x360627687569ae3 0x35f44018d710e55 0x35c640187c70f32) (w 0x8c23e80f90cb9 0x221c68182eb1712 0x1f6446385f312c6 0x984184856f0eaa)))) (q (q (q (w 0xf1453a4023900a 0x15d410283f10742 0x22242b0855f166a 0x8c302868d0d3a) (w 0x1f6440388e31916 0x1f1c184856f0ffa 0x1daa011c799100a 0x40417540f988aa)) (q (w 0x52407c43a18be6 0x125c01187fb0612 0x1cac40187c70eea 0x133c44743f19ae2) (w 0x23ac1848d6f0612 0xc240a483530c0e 0x1fea267c7fb0f8e 0x133c30248898292))) (q (q (w 0x1f1c444830906a6 0x13e41228756899f 0x14f45a18a470a1e 0x238c6b6891f0a7e) (w 0x1ffc27f8801099e 0x1cac264856f0fb6 0xe8430244cf87e2 0x98418483530743)) (q (w 0x238c07c87fa911f 0x1f1c1848889111e 0x133c6bb8799100a 0x1cac3d8896f07e2) (w 0x14a420083e287e3 0x133e0ca82b887c7 0x134e2bc84d30895 0x223e2868bff0b71)))))))) (q (q (q (q (q (q (q (w 0x293a4b7c39b134d 0xa5a5a1c4551382 0x10b41e788eb14ea 0x2b0c2dc8c3d0862) (w 0x1b9468e8a4f1686 0xd840af815d0d7e 0x13fc3fd824908aa 0x4043fe87d91002)) (q (w 0xedc1f4896e8863 0x27cc224847508ee 0x210404189130c9a 0x1c443e88a30b72) (w 0x115408087fd00de 0x1cac28887fb12df 0x244c5284a4f8f62 0xcd43ab4a5191d6))) (q (q (w 0x35be19889de97ff 0x8ba6b8c15d06c5 0x4044e64d7d832a 0xf641cd86249b07) (w 0x11dc02684d7076e 0xbbc4f9844908ea 0x21042fa89130c9a 0x1ff422a887d0b72)) (q (w 0x1fec080879904c2 0x1d5a6c2c8050f62 0x35c46b78243047a 0x36166c2872a9ae3) (w 0x36125ffc33117fd 0x35c43724a4f949e 0x361e09e81430e12 0x362617688bb0265)))) (q (q (q (w 0x1cac5278d870ff5 0xe841aa43f187e2 0xfc412e8d828743 0x293e3d887c70612) (w 0x1cac52788890f8d 0x362e060858a949f 0x363618780f31399 0x184a6c7cd871b05)) (q (w 0x23ac14b8619099a 0xe6c2168c3d092e 0x10c42dc8ac3076e 0x21f422a89cb1686) (w 0x8743fe87d90202 0x35c468e86e51b0e 0x91c66c44318e56 0xc0418684310d7e))) (q (q (w 0x361c6c687091b1e 0x276a218c5110e56 0x9742184cd98492 0x361452787b107e2) (w 0x1fec3958a4f1b0e 0x10c614d890a87e3 0x293e19d833d0ead 0x354a6b8c4b917f1)) (q (w 0x36163028d538202 0x150c6c3c0ab054d 0x20026bccd791b1f 0x200c63684ff0346) (w 0x364e2868d9189d2 0x365e6478d958eae 0x143a6c7cd8f0ead 0x293c6bc4d998986))))) (q (q (q (q (w 0x323c6c74d79848a 0x20246bc8d93149e 0x15fc2864d7987e2 0x363e25b850e8aff) (w 0xc1c6aacd5506a9 0x1cac11887b101e6 0x366e3e38d790e12 0x2dd26cec06d02c9)) (q (w 0x32ac2404d9f8062 0x238c688890f096a 0x1f1c07983071aae 0x1ec46bc8d9b0e12) (w 0x243e39583f11012 0x355e3028841108d 0x1e6411882cb06ae 0xc046a84d798e56))) (q (q (w 0x10b44d34d518f8e 0x112415a847504be 0xedc48985970c9a 0x2b0c2dc85bb1082) (w 0xe5408088471396 0x150c2c2844f152a 0x1ff46c98c8f0eae 0x14443d887db0ffe)) (q (w 0xfc440487fb1aa2 0x1f1c37282cb1a3a 0x1cac68e8d790f32 0x1ec43e3890f0dca) (w 0xadc0eb8d7c84bf 0x16ec2fa859705da 0x3cc58882cb0b72 0x35e412f8709060e)))) (q (q (q (w 0x1ec448786e51a3a 0x97e39587c70f32 0x10b634681c30abd 0x243e52789530ead) (w 0x1f1a4d3c457151d 0x1e6440282610742 0x14e21d0c72b0462 0x1614404453987da)) (q (w 0x6fc2e74d518602 0x157c4438d03093a 0x1d543fe880711c6 0xc143cc880504c2) (w 0x12aa0dfc7c70606 0x6542508801123e 0x3f409745cf88f6 0xb2405e80c102de))) (q (q (w 0x6fc2e78ba70572 0x21446a8852b0a2e 0x182442088c712c6 0x1e6440282610c0a) (w 0x3f63e38303060a 0x238c2c285491af5 0x202410e80fd06ae 0x1cac3e383010462)) (q (w 0x364452740fd8742 0x365a0b7c5850b02 0xd4c471816f0a92 0x20243d88d530c0a) (w 0x20020b7c7c707e2 0x153427f838d1b1e 0x13d427487571006 0x13dc3ed87ff1b22)))))) (q (q (q (q (q (w 0x16142c383f11012 0x5bc18083f11012 0xe86570856c837f 0x221e27a85cf8982) (w 0xfc43d880fd037d 0x15aa0dfc25f0e56 0x1f6c3ff8581163e 0x201413089cc949f)) (q (w 0x1c2418380f30f32 0x6fc4e6c7b10f8e 0x243a0dfc25f0e56 0x1c2407e8241048a) (w 0x18142f982eb01e6 0x1f1c404823106aa 0x14ec52740fd8e56 0x17cc302835311c6))) (q (q (w 0x1c244e680f305d6 0x20243d880fd02de 0x97439587c707e2 0x3cc09740fd837e) (w 0x16240ad8c5482df 0x63414f81250252 0x9fc008809d012a 0x86462a427f850a)) (q (w 0x254092812902b6 0x2845cc8011013a 0x9fc2c285870a3e 0x3f418083070e12) (w 0xfc440487b1037e 0x97c40240a18f8e 0x1e643d8825d04c2 0x347416589d481fb)))) (q (q (q (w 0x1f1c37287990e56 0x1caa050c0fd0142 0x166c0b741bf9b06 0xf6421a416f8bf6) (w 0x244c326844908ea 0x201443e85b91082 0x10e40bf863d11fa 0x1ff447182cd0592)) (q (w 0xe5406987990eaa 0xf4a10cc7c70202 0x17240bf86290476 0x11dc1f483b70c32) (w 0x1934514844908ea 0x21f42dc88411226 0x4046c2821906ae 0x1c2454a83950ff6))) (q (q (w 0x6fc18283070606 0x1d543ff87fd0fb2 0x113c39587c70fb6 0xc141f48b20837f) (w 0xedc22482b108ea 0x193469e82d506ae 0x361456189130b2e 0x272c2dc85bb1082)) (q (w 0xe543fd8101108e 0x1ffc3fe87d9152a 0xb2c22787db0eaa 0x3cc3498d3a8433) (w 0x347410c8709060e 0x3f405081bf0dca 0xfc440487990f62 0x1cac444872b0f8e))))) (q (q (q (q (w 0x14ec2c240a18f8e 0x6fe19c835c81fb 0x365210cc35d0141 0x86440483370666) (w 0x2861f880a10492 0x1bf210cc3370ead 0x97e23f84e303ae 0x140c40188010046)) (q (w 0x1f1c3fe87d90a02 0x200422a8b0c8047 0x1394523427f8a06 0x20046b6852b0aea) (w 0x14ac20b8a16850b 0x52413f80228563 0x20243e3877f0ff6 0x8e05087b10e56))) (q (q (w 0x116213fc4eb148d 0x125c3ed87ff123e 0x3cc0b782ec872b 0x347449182b687b3) (w 0x4d41ec870902ba 0x243415943f18f32 0x14945a58c308567 0x984402843588fe)) (q (w 0x1e641f882b304ba 0x140c40085011006 0x34745a186be87e3 0x5740af86e50a42) (w 0x4d41ec870908b3 0x15e231ec7fb1012 0x1394023859308be 0x2924311842f017a)))) (q (q (q (w 0x165c34e8563056a 0xba42fb85f310a2 0x10d4255825d0962 0x1d543fe87d908fe) (w 0x202401187b10f32 0x140c40085011006 0x164e40380a10efe 0x12ac444c85112e9)) (q (w 0xba423d85f7121b 0x2014645826112c2 0x1ec43cc863d0b26 0x140c40087fb0046) (w 0x164e40380a10efe 0x164a487c42f11ed 0x1e641f88195032e 0x2843bf80230f62))) (q (q (w 0x2e9c4fb85e887e3 0x28044028c8b04c2 0x75c11188071012 0x200c3d8879907e2) (w 0x1dfc28188010a02 0xf6438443f18142 0x8921ecc13502ba 0x164e17485f90b32)) (q (w 0x200c3d8843504ba 0x1dfc28188010a02 0x201413085928bd3 0x8c3d887990bd2) (w 0x36222c9c0a10efe 0x164c15785e98202 0x1b9401187b107b2 0x201c39583f105a6))))))) (q (q (q (q (q (q (w 0x11842bb42af8f32 0x22944b184e70d3a 0x20146458b8904c2 0x1974337847d1402) (w 0xabc0eb81d9058e 0x1e643aa87fd07e2 0x20243fd872b0f62 0x140c40085011006)) (q (w 0x76640380a10efe 0x1fec404813508b1 0xb1e2eb8224855f 0xb1c1f8c195095d) (w 0x140c400847f0f32 0xb1e12e85011006 0x1a342b0890f0abd 0x199c23e8b8912c6))) (q (q (w 0x1d543fe85950cba 0xc2c18685030a02 0x12a222ccc8b1012 0x118623f8a490a0e) (w 0x1c24157830106bd 0x1cac40481d9061e 0x1c220ecc7b10046 0xabc31e8593861e)) (q (w 0xc041ad45d79012 0x175c21a825d0566 0x200c01187b10f32 0x1dfc28188010a02) (w 0x164c1ec45d78142 0x2802157c809055e 0x10d41ad829b1486 0x175c16986e5055e)))) (q (q (q (w 0x200c01187990f62 0x1dfc28188010a02 0x11621adc8070142 0x2e9c15988c7085a) (w 0x9846458221043e 0xabc1b143d9900a 0xd6c1ec82d30dca 0x764118821f0442)) (q (w 0x8c3d88799100e 0x2843bf87fb0e56 0x20141308d8283b3 0x1404401880110b6) (w 0x2aac35f81470f32 0xabe3bf8503123e 0x19f432e852b1549 0xb3c2dc85951ada))) (q (q (w 0x277c3728d1b1116 0x1c24180830d0616 0x2aac35f81471b1a 0x216c40282610ff6) (w 0x20243cc88031002 0x247c15787fd0eaa 0x1ec4280850303b2 0x1cac01180a10efe)) (q (w 0x2f46c540238ff6 0xabe1278a6483b3 0xb3e2c7860f08f9 0x284185c5030efd) (w 0xd6e2748a48861b 0x2843bf85011006 0x87c15943d98046 0x201413082b39756))))) (q (q (q (q (w 0x1dfc3cc87b107b2 0xf64400442d8142 0x88c4488350886b 0x201413084598442) (w 0x1e643d8842d086a 0x238c40080a10efe 0x35ca216c30d0f8e 0x13a452345938462)) (q (w 0x146a2fcc8010baf 0x1a2423e85170a72 0xb142c785950c1e 0x17e440145398592) (w 0x2843bf85f98a02 0x11fc5dc463d8046 0xc3431e842c8cbb 0x1dfc2818434885b))) (q (q (w 0x12dc30844358142 0x161c2c18467152a 0x1ffc280880309d2 0x200421a863d8fb6) (w 0x8c050877f0a06 0x10b418387090602 0x200a216c7c70f62 0x140c2fc44358a02)) (q (w 0x2843bf842d0bf3 0xce431e442d8046 0x86619982188ccf 0x26f409a816f1339) (w 0x1c2410c835f0e56 0x20142748b4d0cce 0x1ec428083d91006 0x8c050877f0f32)))) (q (q (q (w 0x268454a416f885a 0x140c0b788008433 0x10b20b7c0a10efe 0x5bc011842d9a1a) (w 0x35fc02b81f282df 0x15440c6866788da 0x13a42c385830812 0x14041ec863d1006)) (q (w 0xc0401180a10efe 0x15042c240a182de 0xc34050880082df 0x1caa011c023085a) (w 0x40452840a19a3a 0x97c400430d88aa 0x1f6428085031006 0x25bc3d8425f8ffa))) (q (q (w 0x1fec39581490a22 0x1dfc12f87b087b3 0x20243fd872b07b2 0x2cd46ac86a484bf) (w 0x52418484550202 0x201c40287b10ff6 0xa601480ea87b3 0x202412f83d90e55)) (q (w 0x404465830c84bf 0x82c10a84e087b3 0x143c27c8adc885b 0x774174466f8a1a) (w 0x28ac0bd828f14ea 0x15e42bb83c107e6 0x181c1cd85f311d6 0xd544558ac50c0a)))))) (q (q (q (q (q (w 0x29820bdc4550612 0x224630383f391d6 0x229612b82510ead 0xbb4174808d1109) (w 0x1a94643857885d3 0x40437e8d5903ae 0x1fec3fe87d908aa 0x1ec440484c90612)) (q (w 0x23ac27f8284910b 0xc2411883550c0e 0xa1612f87b11012 0x200c14284ff1ae5) (w 0x97e395825f110a 0x2e42142c0b11139 0x6b45ce82bd1896 0x22ae43e872a910b))) (q (q (w 0x1caa12fc25f0f8d 0x1f1c12f88cb8292 0x29b4175425f8ff6 0x181442085f3108e) (w 0x365a487c10106aa 0x160c2a18757048a 0x1ec448784e90602 0x243c3d849238046)) (q (w 0x89c4c749618046 0xa7c67982bd0906 0x248c4b083010b06 0x8c412082450eae) (w 0x248e01184e90a1a 0x1d5c1368485095d 0x221415e8241048a 0x200c27f8801035a)))) (q (q (q (w 0x1cac01187db1246 0xafc1ff876e9247 0x1dbe13685430a4e 0x6844b0cc4b1815) (w 0x97c49187c692df 0x25d606388a29247 0x2a52491c9230efd 0x23f468880fd074e)) (q (w 0x1d5c1098cb0939b 0x8c136898293ab 0x13a410e8b250312 0x22524fbc92304be) (w 0x97c3ab8a2983a2 0x27dc12f8cab085a 0x11fc1368ab093ef 0x17cc50e82ec9487))) (q (q (w 0x1c2418383550c0a 0x1f6c3ff8a95137a 0x13a43e382311342 0x97c3d882ad1956) (w 0x293e25c8894937b 0x26f4655835b13aa 0x161a4dec25f13ee 0x26f421a49d596d6)) (q (w 0x8c465549bd9246 0x2986281880093ef 0x248c12f85f91379 0x26f64d08a969247) (w 0x2a5e25d84390ad9 0x1f1c3fd88cb1245 0x2a960d08c4e9247 0x2d12558c0ab067d))))) (q (q (q (q (w 0x94c5ff4add88aa 0x2c36491835f06c6 0x2c7e25a82491305 0x2c8638a852d0e31) (w 0x1bfa592c2371205 0x2ce43c94b43859a 0x195c4348b4b8e4a 0x2e4622a883e9713)) (q (w 0x193a5d5c02d01d5 0x2ee623a83f387e6 0x5fc13781b90e79 0xc0418a82fb078e) (w 0x3fc06185911772 0x1d0c09781310106 0x1e743a087950e42 0x195c3068b5710d2))) (q (q (w 0x32340944bb988ea 0xc0425880a917a6 0x2ce41a9856318f2 0x1c40378bb9059a) (w 0x214432b88690c1a 0x21a45a584750ca2 0x25f25a5c4750cae 0x2ce45e1884104ba)) (q (w 0x11545a5497d859a 0x2ee616689aa9697 0x1f5c3d4897d0e75 0x1934610497d9696) (w 0x2f4e59c8b4b9082 0x20fc3d38c0b8e72 0x23045e98742990f 0x41c082807118f2)))) (q (q (q (w 0x4a24becc8712fa 0x15e418083c718aa 0x19d4054850d09ca 0x3156037807108aa) (w 0xb14164823902fd 0x1ea63cc35306aa 0xc5418885950476 0x11dc22f8d5b18f2)) (q (w 0x2ce4420864d0c0a 0x31540828674991b 0x16e4475806f00e2 0x239c41f87391672) (w 0x59409a897d0842 0x12e4138873c92fb 0xbec0f387a50a1e 0x1e8c1bc87a105fa))) (q (q (w 0x2c9428085030602 0x1d043ca879308aa 0x182c4538c2098ab 0x262e11b898a9a37) (w 0x346c4c58bd30e49 0x115407888fa9a77 0x34ec3908c551aa3 0x29661668a5898ab)) (q (w 0x1ea439d8d53846e 0x31566438c550fae 0xf3c16282c91765 0x314646884d113a) (w 0x20fc39c82371767 0x1fcc412876d0faa 0x108420f841911ce 0x4d44be81a918aa)))))))))) (q (w 0x35661ed851892fb 0x1cf413887a5197e 0xbec105825d048a 0x1934180896305fa) (w 0x8c422a84751206 0x35463c987211aa2 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14564114486),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,12483739734),(20,972861642219094151),(25,1103488573884522677),(40,626464157735231702525732356240),(50,1067447680156934282),(61,26216800788927012968970154280951686093392832618513),(69,1378133375638200343),(72,65289816489413132611166344),(80,100065759379479),(81,8458230324886023307713366859161626),(102,134702322532448),(103,1026919683100868776),(124,75264155229776004036132896),(126,1139547611231649980),(172,9664208929),(179,80273610948643),(183,1139544311153205436),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(189,170161124192848317612814753845656523497504),(191,14905419600110310195234),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(201,107214464712872),(205,14351810109017361276934),(206,14352026281799475060742),(207,10847144912192706764806),(210,8412557571358731853959),(212,1425454),(217,819750800968704134),(218,1035923583082487942),(219,1035927981128999046),(223,139101174366365),(226,1053941280395296874),(236,117570471175457090184601610),(239,10994736874783114616842),(249,837765199746654346),(250,1053937981860438154),(251,1053944578930204810),(252,1053944579064422538),(268,76473265994284959289327773),(303,138551351525462),(305,12953550881),(306,11289920813158069854226),(307,11289920815357093109778),(313,1058449279075868826),(318,837769598330101906),(319,136904970133709),(320,1089971177462849682),(321,1089973376486105234),(322,5571209477224633991199),(324,139101174456496),(330,114859759342597481028821024),(331,517249969341432039186687935647780430217282),(342,139103993299125),(343,15772164269),(344,136904700764249),(345,160950341171361687691292172326),(355,601693871821808997973944033322),(359,262474119626695491017844785186),(360,102816284008587),(362,11806208973589042167833),(372,52174511276858908223245567086349860904),(389,11677786198),(390,1032515441575152631512595652639),(416,1135012671898730652),(417,4243165515952637394966),(422,309521584107519482296655028257),(423,1585335794821365792),(429,139104530292967),(444,19109802627395240609997669900025610272),(445,14794739153262386675778),(450,16711983256),(455,240188176162094098593387642902),(456,309517654212968340240143417392),(457,1468229558448218118),(458,1121525515334918230),(460,13651113095329600725047),(464,9187523509178924023961),(465,100617059377302),(469,127008090169480),(473,1486246156249423882),(483,846779546028318867),(492,1032536902406527520762688397343),(495,12470512451469814947858),(497,133605830836370),(498,16242073746),(504,15503999015),(505,1589867433874391100),(506,212523165492200682788326650029407069528578917757329434),(512,133605831123122),(517,15052993570294320398402),(525,106115489390688),(530,128655814000736),(534,15772033197),(536,106115020251311),(538,15704178735),(543,16644776088),(544,511805285337479959051515661745160391819330),(556,19647258443769736931434535),(559,123315045737123898500644930),(560,133606435250353),(567,16913244316),(568,134156727894237),(569,1585335794821431376),(574,194620672491619),(576,15705358563),(577,16242229475),(578,16242262243),(579,9335169527061300076717),(601,1621353597059530792),(611,623996741945458425264772317352),(615,1396207697397170198),(616,8458680984928513353354066013159506),(617,940939006552453628516024803354),(627,1639370194860736556),(638,1135037413930541228),(642,213862125977646),(656,16644243545),(663,32039522930116279035576326),(665,106114214789265),(666,13724918087124272185396),(667,13724936101522781667380),(668,33798608172834084806772845579824859166915435003938),(679,1135043461982863572),(680,9150688575525389566132),(681,1117027414004367540),(682,1135041812513849524),(683,1135043461982617780),(690,139104932429854),(691,16711983320),(702,136355885326525),(703,139103053521072),(709,14351864145614343323654),(710,4464580488031405129753),(711,14315123789751604543522),(712,14942159955973048975366),(713,136896043466801),(714,15089887040847405711394),(715,3449143),(716,3481903),(717,3514655),(718,3547451),(719,1445753894462185570),(721,3318025),(723,3481873),(726,3350805),(728,3449113),(729,3547417),(730,3416349),(731,309521584070535900715876286496),(735,139101174210713),(736,1540294300385599510),(737,259998239548003133278107533346),(738,14647165183078376472610),(739,14794739135668052885538),(740,14499591248083033849922),(741,238046415151126),(742,37782510927659966457446429),(743,9187505481585603715225),(745,73449401725068866288173190),(746,2711851),(747,139104932946151),(748,125903880405126),(749,1292601818035249181),(750,3547439),(751,3186995),(752,4243147501551309021206),(754,36272091640008663909163026),(755,76473745596113478644990146),(756,270248416054075414),(757,106115489964192),(759,3547447),(761,3383611),(762,3416379),(764,139104931725359),(766,1711498158918041660),(767,11695686131284848214050),(769,80273610948675),(774,3547457),(775,3187043),(776,9150688575525322817748),(777,222108463185966),(778,14647165200672710262850),(779,3187015),(780,14942313105852063088706),(781,3514711),(782,1540294300385599558),(783,12064621030353373036610),(784,3318087),(785,1058470169729679498),(786,32040223946946570214768650),(787,106115422748829),(790,3318097),(791,3187027),(792,14161469587),(794,34760196396650438494257174),(796,73450914385104509913620614),(798,626472622208483092661764014127),(799,3383643),(800,2842911),(802,3514715),(805,80273610948709),(809,63475320946320323218677814),(810,4243147501551309021209),(812,80273610948638),(813,1035908187906162790),(814,1139547611231772903),(815,3481959),(819,71032546318105430898081948),(820,3416427),(821,269902968788123804504984715298),(823,9187505485983650283693),(824,1089951383434608754),(825,702641815480746012),(826,1116972981198831736),(827,1053922586415644778),(828,3579060201952221806617),(829,9150639008432972570679),(830,3416435),(831,3449203),(837,20106601897586841678289148997976522786),(840,36574286124867380446691360),(841,1292566082363998234),(844,1414199006430904349),(845,1099011912359174291),(847,100616656593031),(848,10551929455767185514521),(851,136904701575337),(856,11806208973589243494429),(862,14832738480),(875,684627416971264024),(876,869297544030929050),(893,1053937981860438171),(894,2535563673971511759601027539877919),(899,190767415156762),(910,4464634531228745654297),(926,819754099772031030),(927,1288077324331507737),(929,819735405792378934),(931,837749804301860922),(933,864771402066083904),(935,1896081970556502072),(936,10551929453568162258973),(937,4243192538101029683222),(939,98967590600790),(941,80273610948704),(942,138554170474700),(943,64080595611984007657504902),(945,1012721393541574235948188950538),(947,123617277192009961460531234),(949,75264155229773255257063456),(951,1139544311220068533),(953,1135006073687965820),(954,133056679428266),(955,1666466560019677234),(961,139104932790453),(963,1139547609687883957),(964,130307765838012),(966,2066283061724913590297),(967,477901680322945362972878561302),(1009,134156727894228),(1039,68915929865476964667949194),(1056,3383583),(1057,2629919),(1058,1445673074652561430),(1059,1288061931168718870),(1060,86447346525242053827764246),(1061,95668988412038),(1062,2398328957551801262102),(1063,102816283074587),(1064,3449209),(1065,3088705),(1066,1445722008624889912),(1067,36574286156377732283760672),(1068,102261024088091),(1069,133606435258599),(1070,8707408186728694349856),(1071,12986944725439260139551),(1072,2892063),(1073,194065950040086),(1074,3088695),(1075,12953452577),(1076,3547423),(1077,133603213631638),(1078,100617059246215),(1079,2482463),(1080,10551929455768729026591),(1081,86441775162645191313514527),(1082,1058439924568932382),(1083,100617260572819),(1084,12282380311),(1085,15839617219),(1086,157234122457119),(1087,1288082824104468511),(1088,75264672202539662455619765),(1089,8965991420966902775942),(1090,1040438178832842927),(1091,76473745636652471689748633),(1092,1896143544348737592),(1093,1288082823433150489),(1094,139104596893867),(1095,1292629858467938364),(1096,1445752245798535228),(1097,230899589570582),(1098,16980467944),(1099,1044962122311065775),(1100,16980467938),(1101,176473763995670),(1102,2398346971950310744086),(1103,3121505),(1104,1139513522008596634),(1105,80273610948694),(1106,98967925956694),(1107,3514721),(1108,2892097),(1109,157235934617632),(1110,12953395360),(1111,1896046233139855382),(1112,1292586425543950368),(1113,16712007769),(1114,106115422724249),(1115,3579082729849386254368),(1116,2842939),(1117,2580767),(1118,851266649558089786),(1119,4612208481068501950493),(1120,1134987379708313724),(1121,9298028310144358809756),(1122,2028448957264014187371642338213922),(1123,3383607),(1124,36574286084320138514333728),(1125,53332085841953),(1126,1544765462205054998),(1127,1292563883072208918),(1128,16980418780),(1129,3449175),(1130,2810143),(1131,26599578080260235488083990),(1132,3383639),(1133,3088727),(1134,1292563883072307222),(1135,100065961238662),(1136,869298093920985248),(1137,1116998272918667321),(1138,1040432131183337622),(1139,136351656386614),(1140,2892119),(1141,3416445),(1142,1116998272918749241),(1143,7121294490094010843182),(1144,9298028306845622304814),(1145,14315123807345938333762),(1146,16980418748),(1147,1621353595046060072),(1148,7158183480145334345862),(1149,3579082729846030458906),(1150,139104933011672),(1151,106115422896301),(1152,103366643826827),(1153,29319845722916825407553568),(1154,6899852479376994861102),(1155,1058448728581857446),(1156,129758144192687),(1157,12953551023),(1158,127247965928106557822631992),(1159,55310754594347283441254431),(1160,1094504467595583658),(1161,3416411),(1162,2842967),(1163,1094503917571162290),(1164,1135044010932404326),(1165,1558308699163516954),(1166,1135013220848730158),(1167,136904834859094),(1168,15503581353),(1169,12886425686),(1170,139101174341792),(1171,103916131229862),(1172,3247018808625517027353),(1173,1585386372356341792),(1174,127558852468911),(1175,1089997560506671187),(1176,1134992872366907451),(1177,8486340029205837258813),(1178,8929061886975671803965),(1179,96217066422302),(1180,15503745190),(1181,1094478076094660755),(1182,103366643802251),(1183,783706608773414958),(1184,116560246309013),(1185,85768349671451),(1186,138555110088899),(1187,11812544679),(1188,1035913683047768091),(1189,869297544702107818),(1190,2040037),(1191,102816619372691),(1192,14564270256),(1193,1139544311153000629),(1194,15704899680),(1195,16912711773),(1196,15772131501),(1197,11585037196439035699226),(1198,710595718614070529746301829142),(1199,11806208971939372072977),(1200,873798944836411558),(1201,3383667),(1202,1715907196183052320),(1203,3039543),(1204,103366643761203),(1205,1135037413930401964),(1206,96217066422358),(1207,873798944836411561),(1208,2028448957264014187361744988487686),(1209,2028404384168011861222355525255174),(1210,6752197464743073595478),(1211,13872496542762679066649),(1212,1135043453391888414),(1213,102816283836477),(1214,23021416379846726914563531628905463329342203027473),(1215,1116976274834137143),(1216,1135013221453078684),(1217,1035928531555958952),(1218,6863008486290155315225),(1219,14020088509751603503133),(1220,15772434571),(1221,96718529974000387191210001),(1222,1589837195895308344),(1223,139103993348266),(1224,139102985822269),(1225,139104597401820),(1226,864757652734271518),(1227,1116999922856960055),(1228,139100838338653),(1229,139104060407989),(1230,11585073225236054728730),(1231,139104060145781),(1232,15839584457),(1233,12215263399),(1234,138548934877277),(1235,1558298802887548957),(1236,1693481561116835896),(1237,1693450225035444280),(1238,1139544860908855483),(1239,9150449786876590481433),(1240,1117022465396867272),(1241,13872496542762007986201),(1242,102815746965555),(1243,136903694622889),(1244,1094477526070542490),(1245,1139544312226742453),(1246,76473265994284957477339293),(1247,10551929453568162258970),(1248,1292586425544015904),(1249,29319845722898681519357974),(1250,10551929440923711389721),(1251,1094498968359362743),(1252,100617461874835),(1253,3394534208372723671062),(1254,76473745663674069454127261),(1255,37781330205426611837419537),(1256,693282995252667918627511648273),(1257,1292566082363932698),(1258,106394807241541537069989920),(1259,11806479192865420607517),(1260,129757942915241),(1261,16711999664),(1262,29319698144468883111936022),(1263,106115489833113),(1264,247614305056154502556540813318),(1265,860209),(1266,113650833504966254321401888),(1267,113650833504966254321205273),(1268,9298280538115193733341),(1269,134702725243050),(1270,29319698112917294823981078),(1271,10551803340134145040406),(1272,810743601982406702),(1273,1558314197057093658),(1274,3579082729849385910298),(1275,16980467761),(1276,32039338462675541940060166),(1277,1099011914909311159),(1278,1139547609688121549),(1279,16711876725),(1280,133606435250346),(1281,26599578080272879938953242),(1282,12953321617),(1283,34760011906673557629034522),(1284,16926990841650492131721238),(1285,2515308503280075497729613917339700),(1286,29319845722928921511723030),(1287,8966176068551893532811),(1288,188568391901206),(1289,3247018815222586794006),(1290,1121529913046130869),(1291,136905574113496),(1292,127008761110697),(1293,1139547611231781084),(1294,15839617067),(1295,1855536378965262368),(1296,1711502556964552764),(1297,1121529911972389045),(1298,16711999714),(1299,136905507037415),(1300,139103992946857),(1301,297140974714950986839901093940),(1302,1135041812513890484),(1303,1135044011537268916),(1304,16712106073),(1305,15839617197),(1306,136904834859038),(1307,11437373169657520209951),(1308,136904768463029),(1309,12953452605),(1310,190225914232914),(1311,869297544366366874),(1312,15839133801),(1313,9335147005214604058805),(1314,37783211944479808718872593),(1315,16712040679),(1316,133606502392039),(1317,102816283967515),(1318,12282380423),(1319,139103993389225),(1320,126039482614154373628395546),(1321,1288077324264382489),(1322,12282150963),(1323,1139540462862344379),(1324,36573216069575573567176735),(1325,4612208495363965468698),(1326,36574249208858482286215193),(1327,157786093273114),(1328,15435743279),(1329,114860719424487788795879453),(1330,15772025005),(1331,1139544860908806301),(1332,12618009843415447429145),(1333,7158129430352400441490),(1334,12281339927),(1335,13318999627365622546498),(1336,4464503924087350042641),(1337,849303339624973870246088081440),(1338,269902968788159846498022473772),(1339,269902968788159846498022473789),(1340,916178996508921049908308009042),(1341,10588976082247068418073),(1342,106115422855328),(1343,1288114707726852118),(1344,129208186962093),(1345,1558314196050108445),(1346,136905037242544),(1347,1099011915513651378),(1348,1933417),(1349,15839584425),(1350,1139544860908757149),(1351,1558296054108479517),(1352,127558852821031),(1353,113652309244507546731610184),(1354,9335079443521531822237),(1355,136904701452441),(1356,14020647011082119643196),(1357,893033),(1358,3579064712148986077210),(1359,1103485275349622938),(1360,262474119626695508612178575426),(1361,190229672329242),(1362,8929061901823508865193),(1363,1058449279075696779),(1364,1000293334364091801536485982242),(1365,15570837649),(1366,623996742166823858302160109778),(1367,931043344219167655751412547668),(1368,623979815212880184710983262357),(1369,127005875314838),(1370,6973711533054597242934),(1371,114859759342610675168288800),(1372,37783211944482009621430304),(1373,29319845722916825407619104),(1374,76473192009122789901680778),(1375,1089975025887764626),(1376,8929066404873044705419),(1377,29319845686869884500394006),(1378,37782510927659966658904096),(1379,1396214294534086678),(1380,129758144094347),(1381,846779545692643467),(1382,1058449279075721355),(1383,53498546600677189226037280),(1384,138554170466505),(1385,869291495575978128),(1386,133603213631654),(1387,3394570222326268510230),(1388,139104597278925),(1389,15772434637),(1390,4612122915973714149407),(1391,136904701657289),(1392,9187505488733100589209),(1393,1135041812513849523),(1394,16711999704),(1395,16711876809),(1396,11806479192865622130720),(1397,11806479192865622065184),(1398,139104932921525),(1399,8744815164959368052930),(1400,1139547609687875765),(1401,73146948904729977818603690),(1402,8929070911221921120426),(1403,842273746773524627),(1404,136903694917813),(1405,842273747780214938),(1406,1139540462862180509),(1407,1139539913106366621),(1408,16711876777),(1409,4612122915974116933661),(1410,9150404751430072582169),(1411,136905506881717),(1412,37783211921949166198521888),(1413,8966176069101918019757),(1414,837757502158413910),(1415,1058448728716075162),(1416,10551785325185745502233),(1417,1094478076094898330),(1418,1121529911972421813),(1419,139104597016749),(1420,106115422879917),(1421,8966153550553756844200),(1422,873792346357121158),(1423,75264229323044360119787688),(1424,9298248970029465772060),(1425,9799082030),(1426,240188176162134633738611720209),(1427,1121524411998199942),(1428,76473745672681269380055234),(1429,15772000401),(1430,1103484725191131290),(1431,134702725243034),(1432,103375185313602399407587400),(1433,139104865837273),(1434,14020088512500852293692),(1435,157240564908063),(1436,1288077325875019807),(1437,14020088505352482938909),(1438,106115489833105),(1439,616555801939071663091001532552),(1440,1950091076392181782),(1441,6715317470896962609180),(1442,3579082729847842406431),(1443,9335110972568355045570),(1444,1094503917571219669),(1445,1292601819042349088),(1446,129757875806377),(1447,15503999177),(1448,14564352146),(1449,414376247842562074),(1450,4464548965583463874585),(1451,11806479223652350337056),(1452,117269494144196338226946082),(1453,14942159955973921529862),(1454,122105197422654854925770786),(1455,102816485294234),(1456,133605831155925),(1457,1139544860908757171),(1458,1711436585663037537),(1459,15772262575),(1460,1044962122311000233),(1461,1585388571379564576),(1462,3247018815225405685786),(1463,1094478076094881962),(1464,106115020095645),(1465,8117414157133615882380),(1466,1049465169229701254),(1467,1121529913046163637),(1468,1040428282691272873),(1469,103366643761299),(1470,15839240365),(1471,1855536378965327904),(1472,16711999654),(1473,157232310509597),(1474,1441255788969852960),(1475,702614870398582801),(1476,13024266107228795699232),(1477,1103514961828012178),(1478,69823804556050088738611222),(1479,873796744135196810),(1480,1135043453593067613),(1481,15839125677),(1482,9298023808193931870364),(1483,873796744135131270),(1484,8966135548799832473746),(1485,1896150141418405944),(1486,127005875363990),(1487,1040455770951762054),(1488,130306960687260),(1489,16711065689),(1490,1876088),(1491,11437499272096421175334),(1492,12953542829),(1493,7969745625103004237959),(1494,15503999111),(1495,1098993769745629280),(1496,136904701657254),(1497,93545240256115679259052763934626025971156250525949969),(1498,16712040649),(1499,1139547611231699156),(1500,13872744243490359615543),(1501,136905574211810),(1502,12617969311018801094687),(1503,12886081569),(1504,129207784284330),(1505,3209985700644520198175),(1506,702614872546091038),(1507,8929021365024385925136),(1508,8929034874177625145458),(1509,564559297937638673671957897362),(1510,837768498281513018),(1511,8412526042313250930856),(1512,98967590600734),(1513,37782510927672061018243103),(1514,34760196396650438494257178),(1515,54408008332827574003646598),(1516,7158183480145401471146),(1517,7158183480145401471149),(1518,56826413414915840278855710),(1519,76473487157030168680571050),(1520,9335169527061367193780),(1521,864790096045736000),(1522,7158124925653261443218),(1523,102816283992218),(1524,133606435250342),(1525,1094503917638443174),(1526,14832787602),(1527,16979976365),(1528,1139539913509134509),(1529,1139539913509036205),(1530,102265051127866),(1531,819740900598718518),(1532,139103993397424),(1533,1135007168165814326),(1534,1139547611231781052),(1535,869298643206905942),(1536,106115422920864),(1537,465517444485211665817465389194),(1538,129207784399023),(1539,9002956969457071571008),(1540,1134992876326101023),(1541,614056042845067048750173052960),(1542,98967926202398),(1543,100616522227742),(1544,100616521998366),(1545,129207784300717),(1546,134702725243019),(1547,9799082014),(1548,128655344107691),(1549,98967925956638),(1550,1139547610761617589),(1551,16712106153),(1552,1585335794821431328),(1553,15570690217),(1554,139101174456489),(1555,139104597401788),(1556,1094503917571219657),(1557,15704317982),(1558,9187537021628684189849),(1559,1933361),(1560,9298276039463032750258),(1561,133606435250206),(1562,139104060145757),(1563,1044888445837303838),(1564,9150404799260976144438),(1565,15368659031),(1566,10201538649),(1567,136349643120727),(1568,37783211921949165929889821),(1569,106114617516192),(1570,134702456807590),(1571,1089954680358510679),(1572,139101174358189),(1573,96768768655499),(1574,7121253957703338098718),(1575,1089973376687440038),(1576,12685017261),(1577,869298643206905886),(1578,2810231487028109246886490597031092092278145041),(1579,106114953125918),(1580,129208119345182),(1581,129200267509790),(1582,16711549097),(1583,15570501721),(1584,106394622530856391981580320),(1585,7121294495597609738408),(1586,76473598022154291630325941),(1587,14564303000),(1588,1932097572630626336),(1589,139101174407344),(1590,8744810635517526139046),(1591,7158129430351393734795),(1592,599232499111751435999570624679),(1593,1876144),(1594,12685009069),(1595,12282282119),(1596,8194885791725961331992153062375441),(1597,100617462005907),(1598,1121523862846480534),(1599,9150611980242568675448),(1600,1116991675178483832),(1601,1540294300922478614),(1602,1540364119910842390),(1603,623996739915803093675771879456),(1604,1134973634403524694),(1605,1135040155125456982),(1606,11419096710951620922172700932881846857446438723601),(1607,16979984557),(1608,85772310077578),(1609,1053944579198673062),(1610,10201784466),(1611,96218073235608),(1612,846779546229514387),(1613,68915893012529460567990440),(1614,846779546229465235),(1615,70729097265498520043225259),(1616,70729281732942006387622062),(1617,824256598545457298),(1618,1139539913106530491),(1619,12953551017),(1620,1058473471016042667),(1621,16980467888),(1622,139102986404013),(1623,623996742166819330510256767145),(1624,9335169527058145902765),(1625,1067456478330634413),(1626,124806650757288),(1627,8412557571359201657000),(1628,564559297457987292910505246854),(1629,106115422871725),(1630,9150404784419448447030),(1631,9150675031733708955702),(1632,106115489980585),(1633,12618090908758831259673),(1634,8670843516337842946223),(1635,1094498966211616915),(1636,6899789433930282745942),(1637,1090000867968204970),(1638,6899906538516717322270),(1639,68915671624569631903293594),(1640,102815746965565),(1641,564557181948496943650100715674),(1642,68915893003520062491336849),(1643,1094478076094898346),(1644,136904701386927),(1645,842270998262898835),(1646,102816619511955),(1647,133603213631623),(1648,8412557571358731862166),(1649,102816283967549),(1650,12618117945200002408470),(1651,8929278100993700389035),(1652,10470252690),(1653,1499271),(1654,9298262511619103187123),(1655,106115557187614),(1656,68725718106141),(1657,127005875388591),(1658,8523422685585472848022),(1659,309521584070576447957808676896),(1660,1135044011536842921),(1661,15503589545),(1662,15503728809),(1663,127001244287006),(1664,9298280542513239851177),(1665,11437499272096421175318),(1666,1139513522210095258),(1667,73450582312183786861117594),(1668,810742502202212376),(1669,136905574162609),(1670,16980582593),(1671,15705358383),(1672,139104933011688),(1673,16711688361),(1674,1139516821147631786),(1675,1139544861982597307),(1676,69519950035413760782459014),(1677,1445724206372945952),(1678,100065758928919),(1679,702641815480746077),(1680,98967590600800),(1681,10469466139),(1682,837755296490446875),(1683,126456052383911),(1684,102264782405655),(1685,79167052046361),(1686,564555065922452710034360025104),(1687,1035926881885814886),(1688,139101174407328),(1689,8929251051358054056050),(1690,13087752347),(1691,11806780977473848311855),(1692,11437373169657520111647),(1693,31904007499649246613700844516400168977),(1694,11806208974138932191257),(1695,8412557571358731714695),(1696,16980467882),(1697,238046348001302),(1698,940940824516056648283975024672),(1699,623985859804967667872587481233),(1700,1099011913835569335),(1701,15435825199),(1702,869298093786661009),(1703,19647110815760756311769105),(1704,2765553772549988788594311094406226174791827488),(1705,299607786041963098112555999249),(1706,2398346971950310744090),(1707,1445687918126686230),(1708,1666395641519726642),(1710,36573843362462369485094960),(1711,127005875183751),(1712,837770148085809267),(1713,127008761045127),(1714,127008761110703),(1715,846779546430816403),(1716,1139514622124294230),(1717,7969817686545534189703),(1718,16712106215),(1719,106115020071065),(1720,1139539913844588713),(1722,136904701247574),(1723,15435915350),(1725,98967926202454),(1727,15772262570),(1728,1067482316384043094),(1731,9002857884217955819673),(1732,2213875024314985824278),(1734,4611951758295341195293),(1740,13490323625),(1742,105564861636764),(1743,128108541165735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x346e1668d1b06ad 0x11d26adc8691671 0x346c22a8b899712 0x1cea68dc2311aa2) (w 0x29663eb87a914b2 0x3fc07d80c312e5 0xd5c097813105b6 0xc54188860d10d2)) (q (w 0x115423a8b250cae 0x1e543c9872112e7 0x6a469d879d0e82 0x321c1188a591a36) (w 0x20fc5d98738964b 0x1fcc412876d0faa 0x108420f841911ce 0x4d44be8231164a))) (q (q (w 0x333c0f08cb692fb 0xb041d181ab0bb2 0x4c407880b1057e 0x2d2c2ecc94f025e) (w 0x6541124b4b80de 0xbf416081d71a37 0x4c418080f10162 0x17744348355025e)) (q (w 0x195c6104d518c1a 0x6a411b8d739aa2 0x1bc6664d799696 0x1cd41bc8c5a9afb) (w 0x6a462dc5010a06 0x1c6c39384551afa 0x9dc3e94d799af2 0x140428182bf06f2)))) (q (q (q (w 0x2d2c09881a90162 0x195c43487c30e92 0x35e4392845508ea 0x35e611b8d509697) (w 0x360e00781ab12c1 0x7ac0838cd31895 0x20ac6c188c119a7 0x2cc424f851a9b0b)) (q (w 0xf6c2e0861d0116 0x23cc22086170bbe 0x143c258856308a2 0x11d423c83d1077e) (w 0x18ec32b86830d2e 0x36140d482371aa2 0x20a43eb883f0e76 0x253c1718b4b0fee))) (q (q (w 0x2b2e0f58aca8117 0x176656585d91999 0xe8c5a5c0b10261 0x84c1aa8be30e4a) (w 0x21a42ec8301064e 0x8c461086570c1a 0xc0414283a28bb3 0x7ac0838acb199e)) (q (w 0x1f5c415873b050b 0x253c43685d91182 0x332c68745d98462 0x96c0d8820b042a) (w 0x337c064869f0582 0xb6c5544ccb8352 0x96c1058cce9553 0x6a41188d72999b))))) (q (q (q (q (w 0x36161bc8c589ae7 0x1c9c38d845518b5 0x17640d48d7318b7 0x2c42e04d738116) (w 0x72c56a82c1107a 0x332c4608107199a 0x20ac39d8d510c76 0x6a4118894f1ae6)) (q (w 0x21e2665c08b0bb2 0x21a43e9813104ee 0x1404281865706f2 0x1f0c3a4845508ea) (w 0x6a466587d70e4a 0x333a045c08b0bb2 0x19d40d081eb020e 0x17663fa8d8312c2))) (q (q (w 0x1124280804b0c49 0x139414b83db088e 0x115423b83cf0a1a 0x20943f98419083e) (w 0x1a9432b86470842 0x6a411b8d511997 0x108439c8c3b0bb2 0x21b414286748bb3)) (q (w 0x28f26b9c231129e 0x1a7c41d8ccd07b6 0xa541704a3d99be 0x21040dc860506ae) (w 0x11c0838763199a 0x102c2f88a3d0cea 0x115423b83cf0b92 0x1fcc4a782a901a6)))) (q (q (q (w 0x195c323876d104a 0x6a41188d510d4a 0x17640dcc7d51ae6 0x1f5441f873905c3) (w 0x108420f84191876 0x5944be894f0116 0x15c423a45d9826a 0x1814326856106a6)) (q (w 0x17c62dd884110a2 0xb342f88b390d59 0x1ae436781350d6a 0x334c00d47638842) (w 0xf8a4bec6c51b06 0xde4365827708fe 0x140428186c90d8e 0x28f635786bb08aa))) (q (q (w 0x25f64be86b38d66 0x1b1443682850035 0x25f43598231129e 0x1ae409a86ad02ca) (w 0x10843b18285929e 0x17662ec86cf0d9a 0x181430c829502fd 0xf3c11c823b11d6)) (q (w 0x32345d985b91082 0x20943f984551672 0x1b32359c76d0473 0x5c416147638ec6) (w 0x64c00b800d0026 0x83c09442c3996e 0xd1a5d9c32b199e 0x323617d82ff041a)))))) (q (q (q (q (q (w 0x2104428860513c9 0x3d4666c12d0b76 0x1c6439d82cd018a 0x356c32b4cd38f52) (w 0x1b42ec4d5b88ea 0xf0e1e188c49ae7 0x362e30288411671 0x118c6ad4d8f93ae)) (q (w 0x1c0c3c984211b23 0x364e39287d70faa 0x2c0c23a823107e5 0x108437f8463062e) (w 0x3142f8813087e7 0xfce21083f3059a 0x1c8437b82cd0b99 0x1084669842107e6))) (q (q (w 0x18641e0857887e7 0x275c5aec2c516ba 0x1814326835508ee 0x2ce42dc884111d6) (w 0xc5c6c8841f0832 0x1c5c3d3873908c6 0x1fcc412876d107e 0x364c6b981a907e6)) (q (w 0x334e2ec815b026a 0x19c26b9c0670ce5 0x19c26c8cad51896 0x364e646827700ce) (w 0xa8c24089fb0ce1 0xbfc17d81ed03d6 0x35f26c9cd9304d2 0x36440d68d93166e)))) (q (q (q (w 0x193c43488eb166a 0x2c0c23a82310cae 0x253c6b98463062e 0x19c4604d7390da) (w 0x21b44a784211ae6 0x35f60588a7e9ae7 0x21b46b980670ce9 0x15c17e4d73929e)) (q (w 0x61c34f83470ce6 0x129c2874d918312 0x2c6c6468d071b27 0x2cd438a827715aa) (w 0x15cc26587129637 0x1c5459081e70a2e 0xbec12e8277196e 0x23ac58d830105fa))) (q (q (w 0x11d4326864f12c6 0x253c6c889570e1e 0x3c44ab88fa9637 0x195a590c42111f7) (w 0x255c21084751aa2 0x1bdc5908b1b0462 0x2c6e2108d730352 0x19c2590cb4b057d)) (q (w 0x61c34f8347154e 0x13b40f384e0954f 0x20d45538cb71697 0x253c13b82691046) (w 0x19640f88734954f 0xafc17f8b210192 0x316a553c94f154e 0x140455380f1025e))))) (q (q (q (q (w 0x193c43488eb166a 0x118c18b84750cae 0x10846b981a91636 0x10441ea8d48954f) (w 0xafc64680b10066 0xbf258dc277128a 0x364610b8d078422 0x7c417e8959068d)) (q (w 0x6c40f387749b2b 0x32434f82c1196e 0x140441c8d951182 0x236458d8b2104d2) (w 0x11d432b864d10d2 0x1cec41581a9129e 0x2a9c2108d7312ae 0x1084553873b11f6))) (q (q (w 0x32402b817091f7 0x253c15e82bf05fe 0x140c4184aa78fea 0x2c6e06482c10362) (w 0x19d46ca8501106d 0x253c55382691636 0x56c47d8d730352 0x29442dc4aa7826a)) (q (w 0x9dc15f80b1025a 0x1c1c5414b1b81e2 0x2c6c41d870787b6 0x118c18b8aa701e2) (w 0x23ec41f87170e72 0x301a553c15b026a 0xc042088b3507aa 0x323417d80b10546)))) (q (q (q (w 0xb3a58dc7d7057e 0xc6426581c70932 0x158428b855d0636 0x1f4c2968b35130e) (w 0x1d243e5825d04ee 0x193c475864d12c6 0x118c23a865110a2 0xafc6be8b1a859f)) (q (w 0x236432b8869059e 0x11d432788eb0c9a 0x1f5c38184630842 0x334c55387250faa) (w 0xb3e2ec815b026a 0x20e22eccb390dfd 0x362c1a949878a02 0x1cb2553c2fb0602))) (q (q (w 0x2a9c3964b1b9786 0x6a2553cb1b04ba 0x18144c58b1b80e2 0x4144df875b1082) (w 0x23b455380f1020e 0x1f2439688150f36 0x69c0f88d0e954f 0x253c15e875b120a)) (q (w 0xc9c1958d210d3e 0x3562590c2ff05f6 0xe7c01d4c0792c6 0x1644024807700f2) (w 0x4bc09880c3017e 0x21b448240498b46 0xd2c024817e80f3 0x1a7459a8049862a))))))) (q (q (q (q (q (q (w 0x202c0698c070b4a 0x14b412e87dd0eb2 0xb5c59082771026 0x301c34645a385b6) (w 0xd542728c2e99a7 0x1a7430287c90aea 0x301c2d280491ae7 0x1f743ac880b01a6)) (q (w 0x9dc409852d04ba 0xb5c360872d1642 0x35f640a87c905b6 0x225c23e84c912a9) (w 0x12642c7880f0c1e 0x35cc28b831508f6 0x35f42dc88410cfa 0x157416b82db0962))) (q (q (w 0x1d644058cd30ac2 0x9dc409852d04ba 0x11f640a87c91642 0xd541e282050d15) (w 0x18145ab869d0aea 0xb6c2d18049078b 0x1f743ac880b01a6 0x301c3028b570b4a)) (q (w 0x97413b88130a5a 0x1e417e40499642 0xd4c4af83010352 0x97460386050092) (w 0x9dc409852d04ea 0x19f46ac40499642 0x11f402480798b72 0x97413b88130a5a)))) (q (q (q (w 0x1b0440a81351642 0x1a0a24cc7c90e5a 0xf6c11b85191aa2 0x97440987810a5a) (w 0x32415f8cdf10da 0x126408381050eb6 0x1f2409a872d154e 0xb3c3608817102a)) (q (w 0x23b46c7449982ca 0x1f24385872d0f36 0x7c44aa45a3902e 0x3240c281eb0b4b) (w 0x1f7c64682ff057e 0x29042ae460f929e 0xb6c11884e5078a 0x275c1aa85770aea))) (q (q (w 0x301c302868d0d3a 0x97413b88130a5a 0x1d64405860f078b 0x1f2438583170fba) (w 0x2944409460f902e 0x23ac4ab8b350d17 0xafc058812d0b72 0xf14669c0f1102e)) (q (w 0xc5c3ee87591016 0xf1630788170e16 0x12640ad872d0b46 0x4d416787c9102a) (w 0x126659c8006859f 0x130439e460f8ad6 0x11d420b856d1672 0x14ac2bb86a3114e))))) (q (q (q (q (w 0x3512307c4550c1e 0x210432685b911d6 0xd9c1b584149a8b 0x183c22a8d449ae7) (w 0xc04193832b0c1f 0x8dc44e4d7d85f6 0x36565128d0e9b1f 0x15ac2aa8d978a3e)) (q (w 0x6a409480e5015a 0xbf40f081e7041e 0x4d46be860f0656 0x227406280068c1f) (w 0x14c03183cd185e 0xa7c17e81290ad6 0x183c0c683270156 0x4d4167815b1afa))) (q (q (w 0x210420b8b7e8c1f 0x11545bfcb391602 0xb3c4a68135019e 0x15ac20b8bd29b37) (w 0x4d46cd8da1853e 0x365c1404d9b859e 0x4a407280a90ad6 0x7840f3820f0352)) (q (w 0xb3c6be8d9b031a 0x183c18082fd026a 0x365e0038b00841f 0x79c0d485010f45) (w 0x15ac14f80cf03c2 0xbf41078d97000e 0x4d46be860f0602 0x6a2107c2cf129a)))) (q (q (q (w 0x183e118823714d6 0x107c20c83cf0815 0x2f2465a83e29afb 0x112420b83db1602) (w 0x414078845508ea 0x6a45428d0e9b37 0x784108820b03ce 0x16e448982f91b36)) (q (w 0x3c44df88410c9a 0x88411781a89b37 0x3aa6d1c1950462 0x15ca01fc03f005e) (w 0x117c20584770782 0x231222fc41f0832 0x106451585730916 0x11d423b83b7083e))) (q (q (w 0xd5418a845513e6 0x5a40de82c51b46 0xa0415c82b50a22 0x15646cd825d05ee) (w 0x16e44758913020a 0x210432686050b2e 0x26fc2dd88d31ae6 0x36826cdc0c501e2)) (q (w 0x8ec1ab4da1826a 0x133453a423b8592 0x107c20c848b1b4b 0x11d423b8573076e) (w 0x2ade55b845513e6 0x4546d082a70a56 0x16e44758913022e 0x35cc420864d0c0a)))))) (q (q (q (q (q (w 0x3c44df85bb11a6 0x4d46cd80c5026a 0xf5c6d24d9b822e 0x23ac4f984490ae6) (w 0x16e41e783d11226 0x368622a812d1586 0x4b46d083151a89 0x2c40144da188aa)) (q (w 0x1c2b5852b1b42 0x1e743ca86b50e86 0x41c08281151b36 0x56c09a820f01e2) (w 0x140c0d4420f859e 0x2f443998be51b37 0x2f9639484c1096a 0x316c0d48c0d0a1d))) (q (q (w 0x1cd25f2cbe5186e 0x36a60d48da78a02 0x2c6a6d5c1e103ce 0x2f44580841718b6) (w 0x2f965f28dad9b56 0x15ac1ed841713e9 0x36be138829f0e6e 0x8ec2bb876708bd)) (q (w 0x18fc306864d0d3a 0xf6c4fa84490c8e 0xa9c295853f0e6e 0x196422a8be51b5e) (w 0x41c0828115022e 0x1c9c38d813501e2 0x1c840ad86ad0e5e 0x36be28081a897cb)))) (q (q (q (w 0x196431c8acb1b51 0x18e639482fd1b5a 0x130461b8acf0a1d 0x18e4180832b17a2) (w 0x307a31cc4550502 0x18c5e883870aaa 0x2b3e17e81291b56 0x105c61b81d301d5)) (q (w 0x8c44a3822e9b53 0x36a462d89030352 0xc0419582f117a2 0x2a404c827b159e) (w 0x18e622a86390022 0x1154481823118b9 0xc045e88b01082e 0x18e417f82fb1b56))) (q (q (w 0x1cd427f8a348c73 0x15a420b8c5b10ea 0xbf417d829f0ad6 0xb8c5f28639064e) (w 0x83c0ad82cf026a 0x31446e89be841f 0xf6c5158ab68c73 0x19342248d73052a)) (q (w 0x244c47588d30c0a 0x16e42dd8841079e 0x107c06289bf1586 0xc7246ec4550832) (w 0x187c1c945ff8bfe 0xf4422884a30c3f 0x27b423a8413076a 0x33a55bc41715c2))))) (q (q (q (q (w 0x2adc2b5829f007e 0x17fc0fd801d001e 0xae430782c506aa 0xb8c12e82f70c72) (w 0x1dc441588290fee 0x234c2cb800f018a 0x181411d864d0b76 0x1ea407889bf1082)) (q (w 0x79c4c381a8807f 0x178c133460f83c2 0x11441ee82c50c32 0xed469c82b907a2) (w 0x17044f68475177a 0x2c0420b8ae1156e 0x1fdc171860f001a 0x3c062882b1052))) (q (q (w 0x16ec4698597003a 0x178e4df88410c9a 0x114c24f84d51541 0x145420a841f0832) (w 0xf6c2e08449089a 0xa9c295853f107a 0x1fdc01f82f90bc6 0x19f448980c51052)) (q (w 0x26fc2dd88d30b72 0x45c46087a901e2 0x4d40838105022a 0x1cec0ad86cf021a) (w 0xae46d18354807f 0x16ec42085970c0a 0x2a861808b390bc7 0x2b3e12e80c505fa)))) (q (q (q (w 0x11d40138443156d 0x193415c8bbd0826 0x16ec420859711a6 0x2ce4013c417018a) (w 0x4a4029806306fa 0x183c0678b0101ca 0x20ac41487f7026a 0x97439d815b0d9e)) (q (w 0x1cec09a8acf05e2 0xae42508918956f 0x2ef43a9863b0bde 0x15ac2b483db082e) (w 0x2adc138829f107a 0x128639d80c504ba 0xf5c1cb83cf0c31 0x2ef42098c7908f2))) (q (q (w 0x210446986050c9a 0x1d4e59c80c50b76 0x1d4c55bc4171601 0xc04193832b0ee6) (w 0x1fdc09a84a105f6 0x56c36787711052 0x83c01f87a90e76 0x28ac6d0403f859e)) (q (w 0x103420f83cf1042 0x11dc1b483d707b6 0xc444f9844908ea 0x21046a289130c9a) (w 0x83e22a85590b72 0xc4659b827701e2 0x32420b8bab0581 0x4d4188801b050a)))))))) (q (q (q (q (q (q (q (w 0x14ac6d04311929e 0x15ac00d86030c96 0xafc05880e30192 0x3c408381150622) (w 0xc464a7815b026a 0x6a40f381b11a1d 0x21b400682c1199e 0x6a2250c0c90d3e)) (q (w 0x32da3a9c23700de 0x39416081cf1766 0x25342b5856901c6 0x1a7c5d9800c81cb) (w 0xbf402981289457 0x2b3e2608cb680a7 0x5d45d5c0530656 0xdfc056856d1456))) (q (q (w 0x9a40728ced145a 0x2f964a7894d04ee 0x15b40e7801317ad 0xc9c19580e30192) (w 0xbfc17d82bf057a 0x253c4a6831117ca 0xb02188c03f059e 0x41c32c80c9181e)) (q (w 0x13045e84bd7929e 0x28ac32c80530656 0x33b451680ad0ada 0x253413b826901ca) (w 0x73c2b64be5929e 0xcac0718bd1181f 0xbec15f82bd064e 0xfc1888bd717ca)))) (q (q (q (w 0x140c4194311859e 0xb040d481b117af 0x41c46080c910da 0x2eac4604be5929e) (w 0x28b4056856d1456 0x9dc13480e519da 0x1dca5d5c94f129a 0xc9c19580e3181e)) (q (w 0x2eac17d82bf057a 0xb3c01f831117ca 0xc4606286fe807f 0x422279c4f309c1) (w 0x21a44df4bab813a 0x105c23a8657000e 0x2eae02a8baa981f 0x14f43374c79807e))) (q (q (w 0x27d26d0c94d0a4e 0x1e941ed88bf1746 0x2e8e6a289bf0dfe 0x36845a8851d0ad5) (w 0x2e8c08483e3002a 0x27c6d0451d81e2 0x255c5d1851d0032 0xc041a3821301e2)) (q (w 0x82c337451d85f2 0x303c0754da1929a 0x25346d080170082 0x303e293853d0032) (w 0xc5c37f8a070e29 0x24c6078a079746 0x255c084809f012e 0x3172607c05901e2))))) (q (q (q (q (w 0x303c28e4da184ae 0x303e04f8b508a3b 0xc042b58ba3162a 0x2e8e07882f913d6) (w 0x42404f8b15140d 0x3c44ab8ba300b2 0xb3c09a8c790a3a 0xf4a28ec03f02ca)) (q (w 0xedc314c5c90c52 0x281e41487f70896 0x7ec14981c10785 0x43c1aa83530222) (w 0x281a1e1c301068e 0x20f25d1c07501e2 0x10645d1491b9236 0x255c5618475083e))) (q (q (w 0x19342dc8913018a 0x3c43d489bf1082 0x31e648c856c9747 0xd1c6d1c2130cdd) (w 0x14745d14da985f2 0x147601f8165026a 0x1ccc281806d0351 0x33c418b8ba38ed6)) (q (w 0x59428e873b0dee 0x147601f82cf026a 0xc54245859508bd 0x16e44758d450ae6) (w 0x11d420b856b0a56 0x2ce2678c8410c9a 0x36c61808dad9a8a 0x7ac3394db385fa)))) (q (q (q (w 0x7846d787129b6b 0x2dfc0674db783ce 0x9c46d98db7129a 0xf5420b8a0c9b67) (w 0x283629f8b150ad6 0x3145068db31919 0x36b618b8dac9b67 0x1c426d9c9571b66)) (q (w 0x1d9a6dcc5030ed6 0xad42bb845f0592 0x258c2f788a70d3a 0x117e28c86830d02) (w 0x117c12e8b2d1919 0x18d420b856b0a56 0x1c3437c871507b6 0x36cc0628dad0e0a))) (q (q (w 0x23645de445f92ae 0x147409a845e965b 0x31a26d6c2cf007e 0x15dc45f86a3081a) (w 0x4b4003856b0a56 0x118c18b8d4501ea 0x4d46d6840d8dfe 0x2912634c03f059e)) (q (w 0x15a42b6852b082e 0x140c3b58732948b 0xc5c5d181649b5b 0x5ca5d1c1350dee) (w 0x2b842b54db380d6 0xfc5d182ce9b77 0x118c37b4ba398d2 0xfc6348ba31b7b)))))) (q (q (q (q (q (w 0x1dcc55b84749747 0x1d44420860f0c9a 0x9c4489891a8c1f 0x3d43a8860f0b72) (w 0x183e18082fd05f6 0x11d41f7841f140d 0x244c326810f0892 0x2b0c2dc88410b6a)) (q (w 0x246e06280f50ea2 0x281e10b82131509 0x59403a860f1235 0x255c39d8719026a) (w 0xfc28e8ba30f52 0x19fc3bb451d859e 0x112420b86430ad6 0x33a2307c3db13ea))) (q (q (w 0x21b46da4777929e 0x2adc1bc491b929e 0x36dc2818501196e 0x1c5437c8705129a) (w 0xbec48d81a904ee 0x246e180831705fa 0x2c1a55bc94f1645 0x9dc64682bf01c6)) (q (w 0x246c6dc8ab69647 0x351409a8b829747 0x15aa634c13512ae 0xbec15f82a301c6) (w 0x31a46d64c8d991a 0x5944ab8135156e 0x255c0b2891b1746 0x24623bbc777026a)))) (q (q (q (w 0x6a420b856d0a06 0x4241ed806713ea 0x253c13b883d01e2 0x32402c88c09237) (w 0x2ade4a782bf05f2 0xf0a48dc9571235 0x11dc23a83e7083e 0x18143268da912ae)) (q (w 0x21044f580150b6a 0x4b42b588c10b72 0x2c407180c905ea 0x253409a82bf156e) (w 0x1dc441487f7129e 0x1ddc39d80f10e32 0x1ddc09a81651236 0xf0e07a860e85eb))) (q (q (w 0x1cec4ab825d0e32 0x2c8c41e8c8d026a 0xfc28e877705ea 0x140c4f8403f859e) (w 0x1f3c0e8842d1212 0x291c28685090fa2 0x1f4c27284cd162a 0xf441ea83db052e)) (q (w 0x2b0c2248475076e 0x244c475864d0896 0x4b42dc884108aa 0x1f0c3e5855901e2) (w 0x340f387d085eb 0x1c40d48b7f0a02 0x1d2a1f3c7930f9a 0xbd417e83e700ae))))) (q (q (q (q (w 0x1e4c0628a0d0d72 0x15e3c98db104f6 0x26407581d30089 0xa041c180ad0016) (w 0x15ac2b6829f0aaa 0x15c3e98635082e 0x1e4c39280c50fae 0x1e4a02bc7d708aa)) (q (w 0xcac5f1845516fe 0xbd402b82fb064e 0x1c9435c8793018a 0x15e09a815b0fae) (w 0xedc0de841f1189 0x11d418d831907ae 0x3514541844b0572 0x210448985970c9a))) (q (q (w 0x2b0c31c85b90b76 0x31423180f50ea2 0x1d243e5813504ba 0x6f63eb87030f86) (w 0xa5c52882091b49 0xedc20f87d305eb 0x112c23a83d707b6 0x244c475864d1506)) (q (w 0x1d4456185b91082 0x118c3e187cb01ea 0x156409a81bd018a 0x15c39287d70e06) (w 0x15e01f82cf0f26 0x6f60788a5f166d 0x1d2c2bb830100a5 0x2b44b18a2b0d3a)))) (q (q (q (w 0x3942958ced0a32 0x9a43e983db037a 0x1f3409a825d04ee 0x2f8a029c94f0fae) (w 0x73c0838c151766 0x3242b6856b0e96 0xafc15e80e301ba 0x14a06ec94f0f9a)) (q (w 0x1c9406e87d708aa 0xfc02b82cf02ca 0x9dc1e187d280a7 0x118c392813504ba) (w 0x3763eb815b0e06 0x4b402c8ce31a89 0x2c406480f10e96 0x4d406e82bf191a))) (q (q (w 0x1c0c2318725129e 0x15c02987d702b6 0x15ca01fc2cf007e 0x14d41d783b10cd6) (w 0xf741eb83db0b16 0x14e2c784490896 0x25542818be9101d 0x356440940578f02)) (q (w 0x14c2b8807100ae 0xc5415c8689032a 0x19f447585970ece 0xb142f1801d1226) (w 0x1d6c2dc85bb0592 0x41417b812d0c72 0x1d6440580f1020e 0x97439680c50fba))))))) (q (q (q (q (q (q (w 0x15c2cb84ce80a7 0x15e0628b390b76 0x22741808acd12a9 0x15a06ec75300de) (w 0x9ec06e875b00e2 0x37612e80c5026a 0x14640dec52b1ad9 0x16e4281867d101e)) (q (w 0x1c43ad42f79672 0x3145508b7a8633 0xebe523880e8637 0x204403184ff079a) (w 0xbc40f081ed0252 0x1e6c18c80a90636 0xbdc0d48ac104ba 0x4d406e881307b6))) (q (q (w 0x9743cd872d0d82 0x1e6c2ac813500a6 0x203c0ca8b8080a7 0x37611b8503044a) (w 0x203c25a81af0959 0x6a40f6881109fe 0x16f40eb859901ba 0x45c096875b05f2)) (q (w 0x4d40788107020a 0x203c25a8c2281bb 0x7b408bc81109fe 0xcac6908d8f0352) (w 0xbfc17d8301064e 0x14c396813501ba 0xb3c3968165018a 0x1b043cd88170f92)))) (q (q (q (w 0x28846b64053807e 0x16e428188eb101e 0x1c2c40b89570ea2 0x6be1ed881281bb) (w 0x16e44898a511506 0x15e4266881085ef 0x244c47581ed0896 0x250c3a885b90bc6)) (q (w 0x205c385831712ae 0xc5c06e81a9018a 0x37609a88170e16 0x255c4a182f70ea1) (w 0x97417bc70b102e 0x1c2c18b813501ba 0x14c0ad872d102e 0xfc3e482cf0f36))) (q (q (w 0x14ac6b6880e80a7 0x204c1ed85190a06 0x376341825d04ee 0xafc08380c90eb5) (w 0x37218cc94f1642 0x258218dc2371aa2 0x3940d08a2d136e 0x1d6c4828107199e)) (q (w 0x9a418d81a910da 0x4d4396831904ee 0xfc3ef880d0f92 0x59402982cf129e) (w 0x2e0a072c03f0d82 0x37606e83b190d2 0x6a443680670eb5 0x15da1f3c94f01ba))))) (q (q (q (q (w 0x16e429588eb12ae 0x38c078812d0ad6 0xf9c15f8c8d0162 0x1c2c18b872d026a) (w 0xf9e40b87c902b6 0x14c167803f01ca 0x2c046a28498807f 0x1b6417e80cf0602)) (q (w 0x365a029c271129a 0x82c072c0cf16fe 0xb3e4a682f106ba 0x4c2029c27100a6) (w 0x126617e83011a8a 0x35b420b8635105d 0x1264167829f0ad6 0x1e92167c1a90a06))) (q (q (w 0xb3c06286ff0786 0x14e12e8bab00a6 0xb3e41c8a271065 0x126641e85010a06) (w 0x255c02987190786 0x422029c1a904ba 0xbce04e82f3127a 0xc041ae822905f9)) (q (w 0x4d41798b391a8a 0x133e58080ce85e7 0xbcc003856b053e 0xbce65d894d02ba) (w 0x9c44788c5d019d 0x97438c83c3107a 0x8744ab82f3129a 0x4d40ae80531976)))) (q (q (q (w 0xbce178822e80a7 0x105c2b5829f18ad 0xde439b43c386ba 0x15c648581a88a3b) (w 0x33bc1e185e398b6 0x14e09a80530e76 0xf0e21089c10ea1 0x9c4307c3db1075)) (q (w 0x30ec38b8c7f1506 0x244c32684750842 0x9543a9c5b91082 0x11d44348ccb049e) (w 0x1b3441f88410c9a 0x210432684750842 0x2e0a3bbc9571672 0x1bfc478c47510c2))) (q (q (w 0x6a43bb891b91ce 0x654179477792ae 0x165c12182b906ba 0x31412e85bb0ea6) (w 0x4d459c47539976 0x28362108474927b 0x21043a9864d107e 0x57409a8957127a)) (q (w 0x4d44ab87771236 0x1d4e029816102ba 0x33bc39c84210bc5 0x14c3a985e38e76) (w 0x2c0394053826a 0xbe402c81090ea7 0x24f66a2830105f6 0x140c20b856d1232)))))) (q (q (q (q (q (w 0x2ce4420864d08ea 0x24f45c14a218352 0x288437f87a9127b 0x8a41ae4a2192ae) (w 0x28ae6a2830105f2 0x326a550c1351672 0x2474485850f0982 0x8742ac8ba51542)) (q (w 0x1ea45158b829543 0x57409a8aa10dfe 0x5840298a2112ae 0x1e82510c13502ba) (w 0xea40224a2b896a 0x25c04981d101d6 0x42420b8c370016 0xd7402c857118b6))) (q (q (w 0x1cec67782fb05f2 0x5840ae81351442 0x245c41d457180a6 0x1c5c54183d507b6) (w 0x108441b8831107e 0x193423a85010a06 0x2ce42dc88411226 0x28860d489571236)) (q (w 0x27cc1ed82f51075 0x1b3407a8a83079e 0x107c20c88250e2e 0x35cc23b84750842) (w 0x244c47588d30c9a 0xbd62dc85bb1082 0x2a8609a80c51672 0x82426683bb0cd5)))) (q (q (q (w 0x15cc2bb8291038e 0x27cc32985610aba 0x18fc475885107aa 0x1934327865113ea) (w 0x1bfc3d3847501ea 0x2a843ce874111ce 0x1ea20e3c957026a 0x71c41f87190786)) (q (w 0x15c42f1813512ae 0x5840ae813500a6 0x15b45d48ace80a7 0x120c17884e2838f) (w 0x11d420b81c68777 0x25340e343c3929a 0x2c6410586d8838f 0x15a40e78cb70ae3))) (q (q (w 0x71c0718a2d0582 0xf0c32b8869166e 0x253409a827704d2 0xf0e60a8012838f) (w 0x5c417d831f0325 0x15ac0e783c30212 0x23fc07180c90ada 0x253c0ae82bf057a)) (q (w 0x255c0e385e3929a 0x71e01f805302ba 0x1c5c41d80f50e0d 0x2762329c4750842) (w 0x73c1ae83010bfa 0xb042b88cb70396 0x4c409780b101e2 0x195c327886911d6))))) (q (q (q (q (w 0x2f522b8c2770ca6 0xf6c54145fd81ea 0x193438788230c7e 0x9dc4ab86530ae2) (w 0x1c644ab85fc8ae3 0x15c441f8421107a 0xbd4096457184ee 0xbd6210871701ea)) (q (w 0x5c45078caf1969 0x17f615e894507c6 0xbd4329c86308e9 0x255c17ac2bf0162) (w 0x3d44e1466b8ae2 0x19ac38c883f0842 0x15c415f80b112ae 0x5840ae8135038e))) (q (q (w 0x315a0e3c03f00a6 0x32458e466b84d2 0x19ac15f82fb05f2 0x71c677872906ba) (w 0x14e01f8053129e 0x684660824305e5 0x71e65d894d196e 0x32ec58c842d12a9)) (q (w 0x8bc1788cc085e7 0xbcc69080571796 0x65412e87df101a 0xf6c409827b04e2) (w 0x244c2cb8a830572 0x205c3a885b90b76 0x1cb43cd80c50e16 0x245c409405784ba)))) (q (q (q (w 0x106c1ea83db101e 0xbdc18084250f1e 0x3482179c0c5102e 0x11fc5bb84ab097a) (w 0x1cb4179879a8837 0xfc0ae805300ae 0x3743c04057826a 0x1e45c140dd838e)) (q (w 0x97406e88150a5a 0x1cb413b8813102e 0x15ac0e783c280f3 0x169417f40dd8ada) (w 0x34840d0830119a6 0x3243ad8901063e 0xaf447f894f057e 0x3243ad80dd102a))) (q (q (w 0xafc15e88ff01c6 0x1cb402b894f00f2 0x574029880d0e16 0x35b201fc135007e) (w 0x12146ca8d0f0a3e 0x79c0d480539b2a 0x9c4072405783c2 0x1a02bc057129a)) (q (w 0x2b8a03cc4171ab6 0x15c03c856b0812 0x46417e8135089e 0x15e01f8165023e) (w 0x106447386b30fa9 0x6a462a8421083e 0xa206ec20b03c2 0x1e40f58883005e))))))))) (q (q (q (q (q (q (q (q (w 0xbf408e844f0352 0x59401f811f0232 0xa602b8945026a 0xae423f84b91521) (w 0x209c63f8831106e 0xb3428185010b2e 0xa459c8bc30b76 0xbf402b80dd04ba)) (q (w 0x59401f811f0232 0xa60628271026a 0xa43ea84211711 0x15c01f844f026a) (w 0x7ac03888828053 0x239c5928c550352 0xbf409a89450052 0xfc0b2811f0232))) (q (q (w 0xf3c4b8402980ae 0x107c20c86b281bb 0x4d45e182cd190e 0x1f4c210863481cb) (w 0x314072811d8faa 0x39601f844f026a 0x145c2b984cb0f45 0x6a44b188eb03da)) (q (w 0x11d462a864d0c9e 0x1e944738cbf164a 0x113c09a802901ca 0x47c08c82fd04ba) (w 0xa602b803f02ca 0x31421082cd071d 0xa43eb87a9107e 0xfc227825d00ae)))) (q (q (q (w 0xa602b8763026a 0xa402bc15b08dd 0xa7c6064029807e 0x13fc3998d6d150a) (w 0x6a443a873509fa 0x71e61b8c5a81cb 0x140c179c733096a 0x1cec1718dab01ca)) (q (w 0x59408f811905fa 0x15e01f8057026a 0x8c45dc40e58052 0x1944306885106ae) (w 0x108416684750cae 0x1c9439080e50e72 0xfc22781350052 0x47c08c82fa8053))) (q (q (w 0xa41c7c46f01cb 0x10246764029807e 0x14046bc87d08787 0x261c23a865712fa) (w 0x82c0f081e70352 0x38c16081cf196e 0x2e942b58569082e 0x9d422781350ab2)) (q (w 0xbf40ad80290786 0x109601f8119023e 0x1b3227ec4210115 0x107c20c8c3b05c2) (w 0x22c14242e18842 0x22e0ad8029026a 0x22c21082e10fa9 0xa1609a802902b6))))) (q (q (q (q (w 0xb8636784fd107d 0x56c0148135050a 0x11bc0148275084a 0xa1601f838f007e) (w 0x22c37b405780ae 0x193c4758b35062e 0x15c39c842108ea 0x113c09a82770e6e)) (q (w 0xa14392873b0052 0xa601f838f007e 0xa402bc15d08dd 0x79c4aa4029807e) (w 0x100c571408b83c2 0x203c20d8ae51ada 0xae40ca819912aa 0x1e0459c85bb0b2e))) (q (q (w 0x35b2142c0c504ba 0x13fc690880f053e 0xa140f68811022e 0x47c08c82fd0116) (w 0xfc014872d026a 0x45c237803e822f 0x6a40d58904822f 0x46418d82c105fa)) (q (w 0x59436080e3023e 0x9d41e183e70ad6 0x1cb409a81170f36 0x45e01f80290f92) (w 0x168c553815b0d81 0x2042142c029026a 0x1284265875b159a 0x16e42b9867d0a2e)))) (q (q (q (w 0x11f460380490d3a 0x14b43e4872d101a 0x56c08c86c1102a 0x11bc2278135023e) (w 0x9dc13a82691026 0x205c12e8117050a 0xfc1c7803f0052 0x10f2014c03f00ae)) (q (w 0x15ac2b48403074e 0x12622a8634807f 0x15e00781b31271 0x45e4bf8b050db5) (w 0x47e4bf89af0dbd 0xa1668e80bb0da5 0x33b218dc1e71781 0x12d46b6856d080a))) (q (q (w 0xf0e02487d2871f 0xf9e0c98013103d 0x46457880fd0501 0x365220dc32f020a) (w 0x79c29d8425890a 0x11f60d4846f911a 0x14ec41a44cb899e 0x422267c88d03ce)) (q (w 0x106c0b284fd80d2 0x132a20dc029013a 0x13bc03144cb8f06 0x4405481f50252) (w 0x3f42c382810422 0x23d426582fc80c7 0x2640754129865e 0x23f42a382811282)))))) (q (q (q (q (q (w 0x132e3c180410ad6 0xdc400c8bb70501 0x7d2031c063152a 0x2a5400a85a589d2) (w 0x18c0c68af1183a 0xbf40948439086e 0x18e197815b11ea 0x4a63c184cb019d)) (q (w 0x10e607e8ba117f9 0x132e5788ba11839 0x23d40d4846f0251 0x6a40f384248cd7) (w 0x1ace6d080ce884b 0x10dc21c84250996 0xa447a82fd0cd6 0x4a62b38128884b))) (q (q (w 0xcb4194894d0d65 0xa40318165084a 0x115c4e040638836 0x3c46f441b8ea2) (w 0x13140e9838d01d6 0x3c42541d38ada 0xf9c27781d315c2 0x454108854703ea)) (q (w 0x23d457885870b0a 0x39417d82f91202 0x3aa08ac32f02b6 0x11bc1f341d38082) (w 0x42404b809303a6 0x6a417d82f91202 0x105c0e9c5670f06 0x5c0098108884b)))) (q (q (q (w 0x1e0c265cda108df 0x3aa335c32d0ace 0x2400880d1015e 0x15ec24184dd03ea) (w 0x1042b586a70a8e 0x23f433582ff07ce 0x159c3c18425065a 0xde43d24425882e)) (q (w 0x21a44df87410f2a 0x120c23a84970cae 0x13bc2c384dd089e 0x13be23e81f50992) (w 0x3144df88d50b81 0x10e4277879b1026 0xbe40e9843715c2 0x42400c80f111ea))) (q (q (w 0x15920e9c2fb1202 0x74e17c81d308fa 0xca419684cb05fd 0x36841f34439929a) (w 0x2534194832d0872 0x4540b2842503a6 0x18e09a802900c6 0x2a54007801500e5)) (q (w 0xcbc27b8bb50b0e 0x25345678073929a 0x28d208ac56d02b6 0x72c28741d38a06) (w 0xb040398cb7039e 0x56c4a6811501c6 0x15b2039c0630052 0x13d42c3411583a6))))) (q (q (q (q (w 0x8440e781928873 0x2bc42c381730ada 0x39417c890101c6 0x1cc15f82bd149a) (w 0x18c4a78029065e 0x79c27884e080e7 0x132e1288c8e88fb 0xa44a68da1196e)) (q (w 0x13be031807302ca 0x13c6480832d0025 0xbfc55e81e70325 0x73c278810902e2) (w 0x293407187830ada 0x1cc27782bf057a 0xa4031894d129e 0x2a5421c838c80c7))) (q (q (w 0xcb41948d2080e7 0x28b428f84a88873 0x247c6b6856d053e 0x6a428184ef9002) (w 0x2e0a278c1a90bf2 0xc5c3fd84571a8a 0x21045c1466b8e12 0x13c603184f08d67)) (q (w 0x16f425685991a35 0xbe407881d7025e 0x20043b5830105f6 0x1afc11b8503123e) (w 0x1154395813502b6 0x1f1c3fd81350cd6 0x18c0d488090e56 0x17e40d444f189e2)))) (q (q (q (w 0x18e03184f10cd7 0x20c4278c2cd1785 0x1c1e1ad86c88db3 0x265c41b84e91379) (w 0x1c1c11b884d059a 0x31428185010db2 0x1c1e2748c348db3 0x1b2c36484210c6a)) (q (w 0x267c28c47638d9a 0x20ec33e84e907b6 0x4c416685b9106e 0x1b643b18237109a) (w 0xcbc47a80c50a02 0xa7c5248be08a33 0x1e843d184e90b06 0x146419785030a02))) (q (q (w 0x1b6612e81a9026a 0xf5c1e783d10c3d 0x104c23c81970332 0x234c32682b90822) (w 0x2ce42dd88410b2e 0x1ae43c98421018a 0x1b643e587c30faa 0x187e12e81a9026a)) (q (w 0x1b662b0899908e9 0x18243058851114e 0x1084166898b0ec7 0x1c9439087390d5a) (w 0x4d40ad832f0c3e 0x187e0d480630052 0xf6c40fca491075 0x115c07a884b8892))))))) (q (q (q (q (q (q (w 0x1c5c418891309d2 0x2ce416685b9106e 0x97428185011786 0xb5c189817e90eb) (w 0x23c20bfc35505b6 0x241647386ff08ae 0x108420d487590ea 0x1f543818793122f)) (q (w 0x21444f2487590ea 0x11d432b86510c1a 0x1bdc21082cd08ae 0x21d439287210e72) (w 0x18c0d481350c3e 0x13a441b461f8052 0x1b224bec50110eb 0xdac598497f89d2))) (q (q (w 0x198433186170b92 0x14ac2ae8a930912 0x114c22883d10b0a 0x1a5c23a885f089e) (w 0x25fc6bc863b0cae 0x198621085030a02 0xcbc5f081a912fa 0x140427487d0930f)) (q (w 0x140427487349333 0x2f844cc8987133f 0x6a409a815b065e 0x26be22b8378930f) (w 0x20d438987eb0eca 0x21d421084e91387 0x20c45458c7e93b3 0x13844e149e5904e)))) (q (q (q (w 0xcb417889e50842 0x140c28089d917c2 0x6a409a826904ee 0x187c13b8269130e) (w 0x169230fc0630052 0x161c17c89010422 0x21722d2c0e5065e 0x244c4254987859a)) (q (w 0x2ce422b80f50b72 0x1c5c43a8831106e 0x194a425c7a70e72 0x106c3894a3588ae) (w 0x13a4542c4210f46 0x1cd2545c501133e 0x261c3d04a85950a 0x1e944d786fe930f))) (q (q (w 0xb3452487410f2a 0x2a2c542885d130e 0x140c280884b0842 0x292408e49878352) (w 0x1f3c3e880c508ae 0x1c9438187931332 0x6a42818501130e 0x18c09a85a5023b)) (q (w 0x32ca2d2c61f0052 0x7c427049af865a 0x1986330899e89c3 0xcbc2c3899912fa) (w 0x6a409a815b01ca 0x2a2e4be81a8950b 0x2a4619480330b05 0x14044f2847d106d))))) (q (q (q (q (w 0x1fd45458a910a06 0x21e40964a8b8352 0x3d423a865710d2 0x2a9e3898aa188ae) (w 0x6a4280899f09d2 0x14045534ab78842 0x31c3394aa78352 0x138455082bf0192)) (q (w 0x113c3484aa1954e 0x2a9e2c185870a56 0x32aa550c4211541 0x2af628087351836) (w 0x2adc55087291522 0x5940d481351516 0x18c30f85a5150a 0x8841ab45a58052))) (q (q (w 0x165c302861f9a72 0x1c2c3a885bb1082 0x3146a786c102b6 0x1f2409a879b11da) (w 0x2a2e2748954950b 0x2a8613b826917c2 0x15bc17188bd0632 0x348412b8caa917b)) (q (w 0x2a4455bc95508fa 0x22f40b28acf9516 0x16943ef872d150a 0x169603181a90052) (w 0x3fc215842f01b9 0x229c097847508ee 0x182c06080bd1082 0x3764c58d4f0c0a)))) (q (q (q (w 0x294444882711149 0x275c58486071916 0x56c38480f5062e 0x1e6447180dd0d7e) (w 0x1d543fe87d9026a 0x202422a88070f8e 0x322c23f89fa917b 0xc5453a4ae38a56)) (q (w 0x200c57185770ae6 0x1f6428185011002 0x10bc1e788090ffa 0x1a9423a84770856) (w 0x202422a8d790cae 0x15dc1d886a4960b 0x1404400880315c6 0x56c38483170a06))) (q (q (w 0x115445e8b050d7e 0x201c3e381351012 0x3fc21789708763 0x2144295812f0ac2) (w 0x30405e85851082 0x1824227845308a2 0x3746a7832f0c0a 0x4d435f81651316)) (q (w 0x1fec3aa87fd0fb2 0x160a05ec72b0f8e 0xd5c19486091736 0x32ac2588231114a) (w 0x140440184e9112a 0x1e6447180bd0183 0xec440387c7026a 0x18c2d287fb0e56)))))) (q (q (q (q (q (w 0x9dc07240bd8352 0x200c274863d0b0e 0xcbc28185011002 0x1fec39583b102ca) (w 0x2f40d480630b4a 0x32ac54888a481cb 0x1f6c280880309d2 0xec405e80e5117b)) (q (w 0x18c2d287fb0e56 0x84457940638352 0x327c17c40bd831a 0xec64118d3281cb) (w 0x169665a83e709bd 0x32b24b8c32d1a0d 0x5c415e4ae3865a 0x2c66006801315e7))) (q (q (w 0x2c764a680c91a7d 0x33c13b897117c1 0x23424b8c8f505f6 0xe261c4838b08da) (w 0x6942a9837f0301 0xb0413b8269019e 0x1154367438b857e 0x2c8e18b8d448aa7)) (q (w 0x2a7a592c4550e75 0xb3406e4a9f864e 0xbfa59bc45501bb 0xb02237c3e708de) (w 0x363a4a3c257128e 0x2faa5bfc309018a 0x2e063dc87bb096a 0xc244198a011071)))) (q (q (q (w 0x17d417782eb03ae 0x2e04080887d0b72 0x97413e800b0366 0x6340d485010a06) (w 0x289c3dd427d830e 0x291c6874b818f72 0xdc43378215085a 0xf5429385290a7a)) (q (w 0x21f42dc89130892 0x140c13e8b810202 0x9a13ec1a90a02 0x1e843f3881906e2) (w 0x35b45dd856b0d8e 0x2e04067887d053e 0x9740d485010a06 0x14a429f8cb4804f))) (q (q (w 0x244c22483d50a4e 0x9c080887d0b72 0x6a428085031702 0x2c042b3827d004f) (w 0x1154167427d80f2 0x6a4280850304fa 0x40446e8adc84fb 0x1ef436587a5107a)) (q (w 0x2e0657287b8859f 0x2e040808a5f10f9 0x14e252fc50300f2 0x353c6c7867d060a) (w 0x21f406282610b72 0x20a43e087710f52 0xf6c52f855308aa 0x140c2ac827d059e))))) (q (q (q (q (w 0x1eca13ec1a90a02 0x205c3cd86c116fe 0x6a409a827d059f 0x234c2e0453980c6) (w 0x16ec20b87bd16ff 0x31459c8b810cba 0x2e063c887b90f76 0x343c5c4c42d1955)) (q (w 0x159c5808a17004e 0x9e29d81a900f2 0x343c3f68ae1142d 0x234450d899309ea) (w 0x140429d8027089e 0x175c41a40278352 0x88c1774b9b905e 0x31413082238572))) (q (q (w 0x2c0457f873c9743 0x2e8400387a30f06 0x2e6c1ed8a5f089e 0x16ec2fa8597004e) (w 0x2e04080887d0b72 0x248c0d485030a02 0x140c54583ae804f 0x6a409a8027075f)) (q (w 0x18c491853902ca 0x2c941848dac8a73 0x291c3994a5f8e76 0x297c5c0c503133e) (w 0x14e4396872314bf 0x14e603181a9026a 0x1c043dc83170ed5 0x87c1aa4ba38f82)))) (q (q (q (w 0x21042fa860505da 0x2ece0978bab8b72 0x2ee64988bb78202 0x255c0d485031746) (w 0x1ee42eb87ba9777 0x1c4c32e89349787 0x165c18389331742 0x16e42dd8bab0bea)) (q (w 0x404280850310e2 0x1e842eb87a28cbb 0x140c2808bc30cba 0x19764918bbb0352) (w 0x115c6d68b810e75 0x1cb437b8723060e 0x4d429c815b0cba 0x363a29cc0630352))) (q (q (w 0x275a32ec0c50602 0x108469d4bbb9086 0x1e443df86b70f82 0x1b3c4c5883e9797) (w 0x21043028bab0612 0x2f5606288470202 0x1ce439d842118b5 0x1ea44738adc980f)) (q (w 0x248c5e58c0717aa 0x2f2c167872c9797 0x354c35b42cf9246 0x2f2e3c887230f7e) (w 0x25f4418881f106d 0x187a40fc5010a06 0x4045d0881f059a 0x16ec2cb85b90bea)))))))) (q (q (q (q (w 0x187e43888410c0a 0x1084166899f10b9 0x231230fc61f0e72 0xb6c229845107a2) (w 0x11d442f8303060a 0x1814326835512be 0x239c11b887d1082 0x1e5439086b50f4e)) (q (w 0x187e30f879d0e82 0x2f2c30f8a850e59 0x14e40d48135059e 0x1c02167c0631246) (w 0x24c240fc7bf122e 0x4044388bab023a 0x257208ec1a9103e 0x1c2c4a18871060e))) (q (q (w 0x31408e88ed0f66 0xc1c5d9411d8352 0x4743c886ff0202 0x2aea08ec9230352) (w 0xc1c22b8421059a 0x1ce439687210e46 0x476491811d0dee 0x4d429c82cf02b6)) (q (w 0x289c3e942cf80c6 0x2e843e787d10a73 0x17d42cb85030a02 0x2a1643885b90b76) (w 0x4d43c987250202 0x1f4452487d29577 0x14044cc8ba10f9e 0x16ec2fa85970a06)))) (q (q (q (w 0x40443887d70b72 0x1eac0d48d3b0e4a 0x4d455d87d50842 0x1ae43d587930352) (w 0x18c16787c91246 0x1e4c0798a849577 0x245c3ea4a858e4a 0x1c943c98703150a)) (q (w 0x1f243d58abb02b6 0x248c0d48135059e 0x75c5e042cf80c6 0x147c5e685dd044a) (w 0x155432b8195034e 0x11d416082bf18fa 0x15b420b80e3086e 0x1ee43dd84b51ada))) (q (q (w 0x115409a85030a02 0x14045e1451f8f82 0x8dc28f8a858a06 0x18c16781a90d6e) (w 0x2aee2818ba28a3f 0x56c09a8bf5150a 0x147e03181a90a3e 0x24645d1c309176d)) (q (w 0x216c41c4bb78a06 0x273c2a94bc39066 0x210432684751786 0x155412e810110fa) (w 0x38c21b82bf18fa 0x2edc2b68569082e 0x6a42808503026a 0xaab)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14564114486),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,12483739734),(19,2821383220756821959800906408987668898627452959),(20,1135009921240342615),(25,1103488573884522677),(31,136905574031512),(36,37783175050991663111733270),(40,626464157735231702525732356240),(41,136904902598703),(43,1040438728521531560),(49,864793944470593689),(50,1067447680156934282),(57,76472970760795992041685149),(60,65590940765836210233147423),(61,26216800788927012968970154280951686093392832618513),(69,102815948431456),(72,65289816489413132611166344),(80,100065759379479),(81,8458230324886023307713366859161626),(94,73148756690155549895319725),(96,5131912663126590809922917982658592),(102,134702322532448),(103,1026919683100868776),(110,1349331213576626669451669477568332326569762833),(114,8633923006042299809964),(124,75264155229776004036132896),(126,1139547611231649980),(138,136903693557790),(139,1116992773347090489),(142,614076294787898664770467274784),(143,1116998270905163831),(148,5132066189152146416907261819691153),(172,9664208929),(179,80273610948643),(183,1139544311153205436),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(189,170161124192848317612814753845656523497504),(191,67132504457823135167063773071087501341),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(201,107214464712872),(205,14351810109017361276934),(206,14352026281799475060742),(207,10847144912192706764806),(210,8412557571358731853959),(212,1425454),(215,133047350124627),(217,819750800968704134),(218,1035923583082487942),(219,1035927981128999046),(220,835852150084211851550616663094866676878955303157171794010396260818961),(222,16711999605),(223,139101174366365),(226,1053941280395296874),(227,70122309660563915285987358),(233,136904834408478),(236,117570471175457090184601610),(239,10994736874783114616842),(249,837765199746654346),(250,1053937981860438154),(251,1053944578930204810),(252,1053944579064422538),(263,390685534355258799975684919865533719068689),(268,76473265994284959289327773),(273,777520038599202472565867233302),(284,22654669338555558172380446664231545834290370830353),(285,11806208971389213605905),(303,138551351525462),(305,12953550881),(306,11289920813158069854226),(307,11289920815357093109778),(313,1058449279075868826),(318,2810232847160554501939649069505153598295900191),(319,136904970133709),(320,1089971177462849682),(321,1089973376486105234),(322,819738700904062999),(324,139101174456496),(330,114859759342597481028821024),(331,517249969341432039186687935647780430217282),(342,139103993299125),(343,15772164269),(344,136904700764249),(345,160950341171361687691292172326),(353,68915671624575129729958038),(355,601693871821808997973944033322),(359,864791195691524249),(360,102816284008587),(362,11806208973589042167833),(368,2810231487028109249356630344246241332420075552),(372,52174511276858908223245567086349860904),(377,616531922259555022093987086366),(378,337590517686629725974456288312022140190751),(379,5111607973925855673891418081067039),(389,11677786198),(390,1032515441575152631512595652639),(392,6715317452202982998039),(396,6899906540166253322336),(397,129207784399021),(416,1135012671898730652),(417,4243165515952637394966),(422,309521584107519482296655028257),(423,1585335794821365792),(429,139104530292967),(444,19109802627395240609997669900025610272),(445,14794739153262386675778),(450,16711983256),(452,16980418716),(453,5030644241240535726044349096673418),(455,9298280536462973132979),(456,309517654212968340240143417392),(457,1468229558448218118),(458,1121525515334918230),(460,13651113095329600725047),(464,9187523509178924023961),(465,100617059377302),(469,127008090169480),(471,1139547606600122415),(472,1089970077414260850),(473,1486246156249423882),(477,8929282604044377350323),(481,4908818530841300756292857697140758),(482,2810155262947070265286855293049638098294800415),(483,846779546028318867),(492,1032536902406527520762688397343),(495,12470512451469814947858),(497,133605830836370),(498,16242073746),(499,1026919682631098536),(504,15503999015),(505,623976791680553264061052624928),(506,212523165492200682788326650029407069528578917757329434),(512,133605831123122),(517,15052993570294320398402),(518,41375913153628445916109955286182395935),(525,29319698144455136666443805),(530,42041886149733861131867751934596358233),(534,15772033197),(536,106115020251311),(538,15704178735),(540,1139514622124294240),(543,16644776088),(544,511805285337479959051515661745160391819330),(556,19647258443769736931434535),(559,23021427492106869688408591144878633695027365412895),(560,133606435250353),(567,68915671611063231336218780),(568,134156727894237),(569,1585335794821431376),(574,139103993028781),(576,15705358563),(577,16242229475),(578,16242262243),(579,9335169527061300076717),(588,1135044003617456175),(592,564557181948519454500539539591),(601,1621353597059530792),(611,623996741945458425264772317352),(613,16979959953),(615,76473745411442252207505514),(616,8458680984928513353354066013159506),(617,940939006552453628516024803354),(624,129758144192651),(627,1639370194860736556),(631,1135044007308345430),(632,36573216069575573701394463),(633,129206374998186),(638,85772310036625),(642,213862125977646),(652,189339731509800565766081683612307100544665741896712223),(654,329410945519458550516495212396348050767902),(655,616552174423652980410229989434),(656,16644243545),(663,32039522930116279035576326),(665,106114214789265),(666,13724918087124272185396),(667,13724936101522781667380),(668,9187537021626267615296),(679,1135043461982863572),(680,9150688575525389566132),(681,1134986277444886544),(682,343046001789786585944462326951041886019615),(683,1135043461982617780),(690,139104932429854),(691,16711983320),(696,343045835839143401957567630717269603254303),(702,136355885326525),(703,139103053521072),(709,14351864145614343323654),(710,4464580488031405129753),(711,14315123789751604543522),(712,14942159955973048975366),(713,136896043466801),(714,15089887040847405711394),(715,3449143),(716,3481903),(717,3514655),(718,3547451),(719,1445753894462185570),(721,623996740285017230762989772832),(722,8707921674059747000488),(723,3481873),(726,3350805),(728,3449113),(729,3547417),(730,3416349),(731,309521584070535900715876286496),(735,139101174210713),(736,1540294300385599510),(737,259998239548003133278107533346),(738,14647165183078376472610),(739,14794739135668052885538),(740,14499591248083033849922),(741,238046415151126),(742,37782510927659966457446429),(743,9187505481585603715225),(745,73449401725068866288173190),(746,2711851),(747,139104932946151),(748,86444911419898189041623068),(749,1292601818035249181),(750,3547439),(751,3186995),(752,4243147501551309021206),(753,75262753556496865591304345),(754,36272091640008663909163026),(755,76473745596113478644990146),(756,270248416054075414),(757,106115489964192),(759,3547447),(760,710615365946220198338247458848),(761,3383611),(762,3416379),(764,139104931725359),(766,343045836853263882140188144523207572078726),(767,2515266397298923014271456770277404),(769,80273610948675),(774,3547457),(775,1117025756548620371),(776,9150688575525322817748),(777,222108463185966),(778,14647165200672710262850),(779,3187015),(780,14942313105852063088706),(781,3514711),(782,1540294300385599558),(783,42041865854933369303292783118577426464),(784,3318087),(785,1058470169729679498),(786,32040223946946570214768650),(787,106115422748829),(788,30226244908203468663570448),(790,3318097),(791,3187027),(792,14161469587),(794,34760196396650438494257174),(796,26296202859679909463449626),(798,626472622208483092661764014127),(799,3383643),(800,2842911),(802,3514715),(805,80273610948709),(809,3579082729846030458902),(810,4243147501551309021209),(812,80273610948638),(813,1035908187906162790),(814,467967631384774815498836893713),(815,3481959),(816,2821366886538616041738617688730877197403152416),(819,71032546318105430898081948),(820,3416427),(821,139104932446294),(823,9187505485983650283693),(824,1089951383434608754),(825,702641815480746012),(826,1116972981198831736),(827,1053922586415644778),(828,3579060201952221806617),(829,9150639008432972570679),(830,3416435),(831,3449203),(837,1032495794575179481831784808474),(840,36574286124867380446691360),(841,1292566082363998234),(844,1414199006430904349),(845,1099011912359174291),(847,100616656593031),(848,10551929455767185514521),(851,136904701575337),(856,11806208973589243494429),(857,227051298873373),(862,14832738480),(875,684627416971264024),(876,7627057597232179598503592690384928),(893,1053937981860438171),(894,2535563673971511759601027539877919),(899,139103993036893),(910,4464634531228745654297),(926,819754099772031030),(927,1288077324331507737),(929,819735405792378934),(931,837749804301860922),(933,864771402066083904),(935,1896081970556502072),(936,10551929453568162258973),(937,95667377799306),(939,98967590600790),(941,80273610948704),(942,138554170474700),(943,64080595611984007657504902),(945,794833976715825522382461141024),(947,123617277192009961460531234),(949,75264155229773255257063456),(951,1139544311220068533),(953,1135006073687965820),(954,133056679428266),(955,23021416343095400418185335739298958639625385803807),(961,139104932790453),(963,1139547609687883957),(964,130307765838012),(966,2066283061724913590297),(967,477901680322945362972878561302),(1009,134156727894228),(1039,5030498142551914451767075369386015),(1056,3383583),(1057,2629919),(1058,1445673074652561430),(1059,1288061931168718870),(1060,86447346525242053827764246),(1061,42041865854936996929387443133176537120),(1062,2398328957551801262102),(1063,102816283074587),(1064,3449209),(1065,3088705),(1066,1445722008624889912),(1067,36574286156377732283760672),(1068,102261024088091),(1069,133606435258599),(1070,8707408186728694349856),(1071,12986944725439260139551),(1072,2892063),(1073,194065950040086),(1074,3088695),(1075,12953452577),(1076,3547423),(1077,133603213631638),(1078,100617059246215),(1079,2482463),(1080,10551929455768729026591),(1081,86441775162645191313514527),(1082,1139547061072363626),(1083,100617260572819),(1084,12282380311),(1085,15839617219),(1086,157234122457119),(1087,1288082824104468511),(1088,75264672202539662455619765),(1089,8965991420966902775942),(1090,1040438178832842927),(1091,76473745636652471689748633),(1092,1896143544348737592),(1093,1288082823433150489),(1094,139104596893867),(1095,1292629858467938364),(1096,1445752245798535228),(1097,230899589570582),(1098,16980467944),(1099,1044962122311065775),(1100,16980467938),(1101,176473763995670),(1102,2398346971950310744086),(1103,3121505),(1104,1139513522008596634),(1105,80273610948694),(1106,98967925956694),(1107,3514721),(1108,2892097),(1109,157235934617632),(1110,12953395360),(1111,1896046233139855382),(1112,1292586425543950368),(1113,16712007769),(1114,106115422724249),(1115,3579082729849386254368),(1116,2842939),(1117,2580767),(1118,9334894775042396831791),(1119,4612208481068501950493),(1120,1134987379708313724),(1121,9298028310144358809756),(1122,2028448957264014187371642338213922),(1123,3383607),(1124,36574286084320138514333728),(1125,53332085841953),(1126,1544765462205054998),(1127,1292563883072208918),(1128,16980418780),(1129,3449175),(1130,2810143),(1131,26599578080260235488083990),(1132,3383639),(1133,3088727),(1134,170161123848020116647520590696944293330961),(1135,100065961238662),(1136,869298093920985248),(1137,1116998272918667321),(1138,1040432131183337622),(1139,136351656386614),(1140,2892119),(1141,3416445),(1142,1116998272918749241),(1143,7121294490094010843182),(1144,3579082729846030458909),(1145,14315123807345938333762),(1146,16980418748),(1147,1621353595046060072),(1148,7158183480145334345862),(1149,23021416341734270970727039900023518211983997935648),(1150,139104933011672),(1151,106115422896301),(1152,103366643826827),(1153,29319845722916825407553568),(1154,74960116133564710916456479),(1155,1058448728581857446),(1156,129758144192687),(1157,12953551023),(1158,127247965928106557822631992),(1159,55310754594347283441254431),(1160,1094504467595583658),(1161,3416411),(1162,2842967),(1163,36573585103536238486609949),(1164,1135044010932404326),(1165,614073271366162132719808806943),(1166,1135013220848730158),(1167,136904834859094),(1168,15503581353),(1169,12886425686),(1170,139101174341792),(1171,103916131229862),(1172,3247018808625517027353),(1173,1585386372356341792),(1174,127558852468911),(1175,1089997560506671187),(1176,1134992872366907451),(1177,8486340029205837258813),(1178,8929061886975671803965),(1179,96217066422302),(1180,15503745190),(1181,1094478076094660755),(1182,2776697338006371874858099290582244472819802141),(1183,783706608773414958),(1184,116560246309013),(1185,85768349671451),(1186,138555110088899),(1187,100616656568465),(1188,1035913683047768091),(1189,869297544702107818),(1190,2040037),(1191,102816619372691),(1192,14564270256),(1193,1139544311153000629),(1194,15704899680),(1195,16912711773),(1196,15772131501),(1197,11585037196439035699226),(1198,710595718614070529746301829142),(1199,11806208971939372072977),(1200,873798944836411558),(1201,3383667),(1202,1715907196183052320),(1203,3039543),(1204,103366643761203),(1205,1135037413930401964),(1206,96217066422358),(1207,873798944836411561),(1208,626472620216036571570293244058),(1209,93547158510479405826523912558323531735231469273210897),(1210,6752197464743073595478),(1211,13872496542762679066649),(1212,1135043453391888414),(1213,102816283836477),(1214,1139547061072363567),(1215,1139541007517171728),(1216,1135013221453078684),(1217,1035928531555958952),(1218,6863008486290155315225),(1219,5132063702995903127893156936818720),(1220,15772434571),(1221,96718529974000387191210001),(1222,1589837195895308344),(1223,139103993348266),(1224,139102985822269),(1225,139104597401820),(1226,864757652734271518),(1227,1116999922856960055),(1228,1139541010738053167),(1229,139104060407989),(1230,11585073225236054728730),(1231,139104126099486),(1232,15839584457),(1233,12215263399),(1234,138548934877277),(1235,1558298802887548957),(1236,1693481561116835896),(1237,1693450225035444280),(1238,1139544860908855483),(1239,1139541010403442861),(1240,1117022465396867272),(1241,13872496542762007986201),(1242,102815746965555),(1243,136903694622889),(1244,1094477526070542490),(1245,1139544312226742453),(1246,76473265994284957477339293),(1247,10551929453568162258970),(1248,1292586425544015904),(1249,4908922527174107934698546051866656),(1250,10551929440923711389721),(1251,1094498968359362743),(1252,100617461874835),(1253,3394534208372723671062),(1254,76473745663674069454127261),(1256,693282995252667918627511648273),(1257,1292566082363932698),(1258,106394807241541537069989920),(1259,11806479192865420607517),(1260,42041866003514283719645845668946960416),(1261,16711999664),(1262,29319698144468883111936022),(1263,106115489833113),(1264,247614305056154502556540813318),(1265,860209),(1266,9150648009039587246182),(1267,113650833504966254321205273),(1268,9298280538115193733341),(1269,134702725243050),(1270,29319698112917294823981078),(1271,10551803340134145040406),(1272,810743601982406702),(1273,1558314197057093658),(1274,3579082729849385910298),(1275,16980467761),(1276,32039338462675541940060166),(1277,1099011914909311159),(1278,1139547609688121549),(1279,16711876725),(1280,133606435250346),(1281,26599578080272879938953242),(1282,12953321617),(1283,136904701354157),(1284,16926990841650492131721238),(1285,2515308503280075497729613917339700),(1286,12987052816778924843040),(1287,8966176068551893532811),(1288,188568391901206),(1289,3247018815222586794006),(1290,1121529913046130869),(1291,136905574113496),(1292,127008761110697),(1293,1139547611231781084),(1294,15839617067),(1295,1855536378965262368),(1296,41875712355470533529755884903651868703),(1297,1121529911972389045),(1298,16711999714),(1299,136905507037415),(1300,139103992946857),(1301,1121524412534538294),(1302,1135041812513890484),(1303,1135044011537268916),(1304,16712106073),(1305,15839617197),(1306,3579064684661128273942),(1307,11437373169657520209951),(1308,136904768463029),(1309,12953452605),(1310,254561619508853917268165880032996651958288),(1311,869297544366366874),(1312,15839133801),(1313,9335147005214604058805),(1314,75264192123264151119437841),(1315,16712040679),(1316,133606502392039),(1317,102816283967515),(1318,12282380423),(1319,139103993389225),(1320,126039482614154373628395546),(1321,1288077324264382489),(1322,12282150963),(1323,1139540462862344379),(1324,623979814954346516459907579936),(1325,4612208495363965468698),(1326,36574249208858482286215193),(1327,75259211232127380304953374),(1328,15435743279),(1329,114860719424487788795879453),(1330,15772025005),(1331,1139544860908806301),(1332,12618009843415447429145),(1333,7158129430352400441490),(1334,12281339927),(1335,13318999627365622546498),(1336,4464503924087350042641),(1337,849303339624973870246088081440),(1338,269902968788159846498022473772),(1339,269902968788159846498022473789),(1340,916178996508921049908308009042),(1341,10588976082247068418073),(1342,106115422855328),(1343,1288114707726852118),(1344,129208186962093),(1345,1558314196050108445),(1346,1139547607405117487),(1347,1099011915513651378),(1348,1933417),(1349,139104127139936),(1350,1139544860908757149),(1351,1558296054108479517),(1352,9335115457474271305909),(1353,113652309244507546731610184),(1354,9335079443521531822237),(1355,136904701452441),(1356,14020647011082119643196),(1357,893033),(1358,3579064712148986077210),(1359,1103484725190959258),(1360,626472620216036571570226184288),(1361,190229672329242),(1362,8929061901823508865193),(1363,626468993438280442822187745312),(1364,8194403001458791881268203455152162),(1365,15570837649),(1366,623996742166823858302160109778),(1367,931043344219167655751412547668),(1368,623979815212880184710983262357),(1369,127005875314838),(1370,6973711533054597242934),(1371,9334894773395076030560),(1372,37783211944482009621430304),(1373,5111783770480591476809764830568480),(1374,1139509671502405662),(1375,1089975025887764626),(1376,8929066404873044705419),(1377,29319845686869884500394006),(1378,37782510927659966658904096),(1379,1396214294534086678),(1380,129758144094347),(1381,846779546028187787),(1382,1058449279075721355),(1383,76471716269599641916547168),(1384,138554170466505),(1385,869291495575978128),(1386,133603213631654),(1387,3394570222326268510230),(1388,139104597278925),(1389,15772434637),(1390,4612122915973714149407),(1391,136904701657289),(1392,9187505488733100589209),(1393,139102986395821),(1394,16711999704),(1395,16711876809),(1396,11806479192865622130720),(1397,11806479192865622065184),(1398,139104932921525),(1399,8744815164959368052930),(1400,1139547609687875765),(1401,7158160957197448724614),(1402,8929070911221921120426),(1403,842273746773524627),(1404,136903694917813),(1405,842273747780214938),(1406,1139540462862180509),(1407,1139539913106366621),(1408,16711876777),(1409,4612122915974116933661),(1410,343035700272688011856997738785380963180561),(1411,136905506881717),(1412,37783211921949166198521888),(1413,8966176069101918019757),(1414,837757502158413910),(1415,1058448728716075162),(1416,10551785325185745502233),(1417,1094478076094898330),(1418,1121529911972421813),(1419,139104597016749),(1420,564559297568703791647675449490),(1421,1105966),(1422,9187320822454532907143),(1423,75264229323044360119787688),(1424,56524034377041947284152416),(1425,710652842794202206631362822173),(1426,138544975421470),(1427,1121524411998199942),(1428,76473745672681269380055234),(1429,15772000401),(1430,15237406969485557424159),(1431,134702725243034),(1432,103375185313602399407587400),(1433,139104865837273),(1434,14020088512500852293692),(1435,1393961288191071185033033548271700701973045265),(1436,1288077325875019807),(1437,14020088505352482938909),(1438,106115489833105),(1439,616555801939071663091001532552),(1440,1950091076392181782),(1441,6715317470896962609180),(1442,3579082729847842406431),(1443,9335110972568355045570),(1444,1094503917571219669),(1445,15772115117),(1446,129757875806377),(1447,15503999177),(1448,14564352146),(1449,414376247842562074),(1450,4464548965583463874585),(1451,11806479223652350337056),(1452,117269494144196338226946082),(1453,14942159955973921529862),(1454,2329486767356351424437063343924869841002446768916767563810),(1455,102816485294234),(1456,133605831155925),(1457,1139544860908757171),(1458,1711436585663037537),(1459,15772262575),(1460,1044962122311000233),(1461,1585388571379564576),(1462,3247018815225405685786),(1463,1094478076094881962),(1464,106115020095645),(1465,8117414157133615882380),(1466,1049465169229701254),(1467,1121529913046163637),(1468,1040428282691272873),(1469,103366643761299),(1470,15839240365),(1471,1896078670947868694),(1472,139104931405854),(1473,157232310509597),(1474,1441255788969852960),(1475,702614870398582801),(1476,16980467885),(1477,1103514961828012178),(1478,69823804556050088738611222),(1479,873796744135196810),(1480,1135043453593067613),(1481,15839125677),(1482,9298023808193931870364),(1483,873796744135131270),(1484,8966135548799832473746),(1485,9335174030652806611046),(1486,127005875363990),(1487,1040455770951762054),(1488,6369444173130808762021906334605338),(1489,4611978784841914384415),(1490,1876088),(1491,11437499272096421175334),(1492,12953542829),(1493,86742825904327641916506138),(1494,15503999111),(1495,1098993769745629280),(1496,136904701657254),(1497,19647258443764787921018906),(1498,16712040649),(1500,76168082312639049913073695),(1501,10588994084000590200861),(1502,12617969311018801094687),(1503,12886081569),(1504,129207784284330),(1506,702614872546091038),(1507,8929021365024385925136),(1508,8929034874177625145458),(1510,837768498281513018),(1511,8412526042313250930856),(1512,98967590600734),(1513,37782510927672061018243103),(1515,138553901154351),(1516,7158183480145401471146),(1517,7158183480145401471149),(1518,56826413414915840278855710),(1519,76473487157030168680571050),(1520,9335169527061367193780),(1521,864790096045736000),(1522,76169226542250259253502076),(1523,102816283992218),(1524,133606435250342),(1525,1094503917638443174),(1526,14832787602),(1527,16979976365),(1528,1139539913509134509),(1529,1139539913509036205),(1530,102265051127866),(1531,819740900598718518),(1532,139103993397424),(1533,1135007168165814326),(1534,1139547611231781052),(1535,869298643206905942),(1536,106115422920864),(1537,465517444485211665817465389194),(1538,129207784399023),(1539,76171476657679193709215774),(1540,1134992876326101023),(1541,614056042845067048750173052960),(1543,14564352155),(1544,100616521998366),(1545,129207784300717),(1547,9799082014),(1548,128655344107691),(1549,98967925956638),(1551,16712106153),(1552,1585335794821431328),(1554,139101174456489),(1555,139104597401788),(1556,1094503917571219657),(1557,15704317982),(1558,9187537021628684189849),(1559,1933361),(1560,9298276039463032750258),(1561,133606435250206),(1562,139104060145757),(1564,9150404799260976144438),(1565,15368659031),(1566,10201538649),(1567,136349643120727),(1568,37783211921949165929889821),(1569,106114617516192),(1570,134702456807590),(1571,1089954680358510679),(1572,139101174358189),(1573,96768768655499),(1574,7121253957703338098718),(1575,1089973376687440038),(1576,12685017261),(1577,869298643206905886),(1579,106114953125918),(1580,129208119345182),(1581,37782510927672060481372190),(1582,16711549097),(1583,15570501721),(1584,106394622530856391981580320),(1585,7121294495597609738408),(1586,76473598022154291630325941),(1587,14564303000),(1589,139101174407344),(1590,8744810635517526139046),(1591,7158129430351393734795),(1592,599232499111751435999570624679),(1593,1876144),(1594,12685009069),(1595,12282282119),(1596,1135044009791553638),(1597,100617462005907),(1598,1121523862846480534),(1600,1116991675178483832),(1601,1540294300922478614),(1602,1540364119910842390),(1604,1134973634403524694),(1605,1135040155125456982),(1607,16979984557),(1608,85772310077578),(1609,1053944579198673062),(1610,10201784466),(1611,96218073235608),(1612,846779546229514387),(1613,68915893012529460567990440),(1614,846779546229465235),(1616,70729281732942006387622062),(1617,824256598545457298),(1618,1139539913106530491),(1619,12953551017),(1620,1058473471016042667),(1621,16980467888),(1624,9335169527058145902765),(1626,124806650757288),(1627,8412557571359201657000),(1628,564559297457987292910505246854),(1629,106115422871725),(1630,9150404784419448447030),(1632,106115489980585),(1633,12618090908758831259673),(1634,8670843516337842946223),(1635,1094498966211616915),(1636,6899789433930282745942),(1637,71783342245759839090456752598058008593),(1638,299608088273422497123072688150),(1640,102815746965565),(1642,68915893003520062491336849),(1643,1094478076094898346),(1644,136904701386927),(1645,842270998262898835),(1646,102816619511955),(1647,133603213631623),(1648,8412557571358731862166),(1650,12618117945200002408470),(1651,8929278100993700389035),(1652,10470252690),(1653,1499271),(1654,9298262511619103187123),(1655,106115557187614),(1656,3200495877997752731198113619736719178917494816),(1657,127005875388591),(1658,8523422685585472848022),(1659,309521584070576447957808676896),(1660,1135044011536842921),(1661,15503589545),(1662,15503728809),(1663,127001244287006),(1664,9298280542513239851177),(1665,11437499272096421175318),(1666,1139513522210095258),(1668,810742502202212376),(1669,136905574162609),(1670,16980582593),(1671,15705358383),(1672,139104933011688),(1673,16711688361),(1674,1139516821147631786),(1675,1139544861982597307),(1676,69519950035413760782459014),(1678,100065758928919),(1679,702641815480746077),(1680,98967590600800),(1681,10469466139),(1682,837755296490446875),(1683,126456052383911),(1684,102264782405655),(1685,79167052046361),(1686,564555065922452710034360025104),(1687,1035926881885814886),(1688,139101174407328),(1690,13087752347),(1691,11806780977473848311855),(1692,11437373169657520111647),(1694,11806208974138932191257),(1696,16980467882),(1697,238046348001302),(1698,86749614598901636551639072),(1699,623985859804967667872587481233),(1700,1099011913835569335),(1701,15435825199),(1702,869298093786661009),(1703,19647110815760756311769105),(1706,2398346971950310744090),(1707,1445687918126686230),(1708,1666395641519726642),(1710,36573843362462369485094960),(1711,127005875183751),(1712,837770148085809267),(1713,127008761045127),(1714,127008761110703),(1715,846779546430816403),(1716,1139514622124294230),(1717,7969817686545534189703),(1718,16712106215),(1719,106115020071065),(1720,1139539913844588713),(1721,188022327369750),(1722,136904701247574),(1723,15435915350),(1724,1072112598055007392770705055761),(1725,98967926202454),(1726,1010189298781429888547734175761),(1727,15772262570),(1728,1067482316384043094),(1729,100617126535303),(1730,2620651999348723156388571003765851827202162718),(1731,9002857884217955819673),(1732,2213875024314985824278),(1733,1445703312832987167),(1734,4611951758295341195293),(1735,19647258389713345988182033),(1736,130304678666394),(1737,127008828162215),(1740,13490323625),(1741,1425511),(1742,105564861636764),(1743,128108541165735),(1744,16711491729),(1745,9187505485983650390189),(1747,15703859230),(1750,616531921890476010588313223198),(1751,1425515),(1753,873792345753133194),(1757,9187577552374452469913),(1758,702630267856855070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273e363897f148d 0xb946ac84b5105d 0x16f433e8599044a 0x21f448781950b72) (w 0x23f43c1852b189e 0xb96281856d0ad6 0x161c57084e90fd9 0x193423a844f13fa)) (q (w 0x21f448788410602 0x273c11b82e5082e 0x4d428185010aaa 0x1f8a172c94d0352) (w 0x14ec4e6843706e2 0x248a2aac94d11fa 0x147c167806305ca 0x27365dc81a885cb))) (q (q (w 0x24cc5dbc5d70e25 0x27340808bb3060e 0x2f0e0d485030a02 0x18c09a82e502b6) (w 0x2ed454a42e58a3e 0x2f5609a8a5e9797 0x2f52606ccff0e65 0xb960d4851f05ca)) (q (w 0x243c11889db1a95 0xebc09a88170612 0xb943d982cf0352 0xb96172872d00c6) (w 0x147e210823712e5 0x56c4b9cb830e01 0x195c434851f0d6e 0x1d1409a845508ea)))) (q (q (q (w 0x1ade21087b50f5a 0x2f345eac1a7189d 0x113c5fa82ad15fe 0x30561ad87bd06f2) (w 0x1ee43dd86b70f82 0x6a409a85030a02 0x1ade21087ad0e8a 0x1efa60ec1d104b5)) (q (w 0xb3c03189230d6e 0x114446246b785ca 0xf3c4af847505b6 0x1ec302864d07a2) (w 0x1b3c210887d1082 0x1fdc4148771107e 0x308e1848303060a 0x1aec36186fd0d9d))) (q (q (w 0x1b0e2808237043e 0xd54302884110fd 0x298a361c6c31846 0x1c5c2f9863f11d6) (w 0x1fcc412883f02f6 0xd5421086050c0e 0x5ee49889a51206 0x4d4361815b1771)) (q (w 0xaf42538bf88dfb 0x63414f84dd04b6 0x24c62c185510312 0xcf419d8bd50b49) (w 0x2ee61ad89319262 0x1b144bf86c90d8e 0x20c45dc88369847 0x1404281882712fa))))) (q (q (q (q (w 0x1d9440e88c49773 0xf442c384e90fd6 0x217c227845308a2 0x2ee421082db08ea) (w 0x2104302864d12be 0xc0c1828c2310fa 0x1404281890f0602 0x25fc28648c58352)) (q (w 0x5944628231046e 0x1adc37e82cf026a 0x6a4280892305ca 0x113c1bc4bb980c6) (w 0x13a449a85871847 0x1c5c389835b0842 0xc1c49987050df2 0x2eac43f49338602))) (q (q (w 0x30de08089339266 0x31560d485010a06 0x14045dc815b186d 0x1adc37e81350a06) (w 0x18c0d4892305ca 0x203449881648d6f 0x1c2c183890e8dfb 0x1ecc09a86fd02b6)) (q (w 0x140c407835b1516 0x27dc03181a912aa 0x1ecc5d1881712aa 0x18c0d481350d6e) (w 0x1c4a35bc2e5059e 0x12242ae46fd9956 0x2af4498448d891a 0x113c22b82ad0dee)))) (q (q (q (w 0x1cd4619873706f2 0x140c280899f0e66 0x108439887270e36 0x4d4603855d8e72) (w 0xb3c03189230352 0x1adc39686b705ca 0x1ade0e5850a85cb 0x29340718b270ad9)) (q (w 0x35fa5dcc2bf057a 0x15b41778ae103ae 0x1f3c5dc84b504ba 0x1f443e287cd0a06) (w 0x16e42fa81010a02 0xb3c0d4813510fa 0xb3e03182e50f56 0x2bfc44a84b90b49))) (q (q (w 0x113c3e787d1055a 0x266423a85030a02 0x2b7442087d70c9a 0x1f3409a816510fa) (w 0x115c5a24bb98f92 0x4d45dc815b0e06 0x1f5421087ab0352 0x1f240318923059e)) (q (w 0x18e172872505ca 0xae41aa825d12f5 0x16ec42085970c0a 0x2a4513828082b7) (w 0xbf40f38c030156 0x1daa167cacd05f6 0xc0419786cf0aa6 0x115467842cf859e)))))) (q (q (q (q (q (w 0x1e446e8c7885cb 0x2104326855908ea 0x20f23b5c149025e 0x15b420b85c110b6) (w 0x115441989191072 0x16ec46980c50ed6 0x24aa4bdc149025e 0x247c404856d08aa)) (q (w 0x4bc420864d12f6 0x13a40e2492b8292 0x2c043c18ae30b0e 0x17042248417089e) (w 0x15540628b9b07b6 0x1404281892b0bf2 0x16ec46985b91226 0x24ae0a481a9025e))) (q (q (w 0x1e844bdc00715c9 0x6a4281892b168b 0x22cc2e0492b8602 0x31425a8a270d96) (w 0x1afc36386c90d6a 0x6a428085031256 0x52409785bb11a6 0xb1417286ce9167)) (q (w 0x1aec35786b5139e 0xd4c11b82350d7e 0x210430288b306aa 0x14042818149025e) (w 0xf4401d48b38352 0x5f4103807b00ee 0xb9430085a1063a 0x65c6b98b5b0b16)))) (q (q (q (w 0x56c46985a702d2 0x31459c85bb0b7a 0x3ec07f80f105c6 0x257c148823b046e) (w 0x17e4277403b8292 0x6a4281803b00ef 0xee078830105f6 0x18144208b3900ed)) (q (w 0x34c18082fb0076 0x3c40d485030292 0x200407c88088077 0xec44e80c50bf2) (w 0x6a411b85030292 0x6a42818b448077 0x1b1c16786c880ef 0x22cc07880770076))) (q (q (w 0x1404281810d0292 0x105c51e403b8352 0x273c25a86cf0ada 0x5da03bc6bf0d8e) (w 0x9dc66f83e31202 0x20cc1c782fa81f3 0xd54180850317ca 0x52409788410c0a)) (q (w 0x11220adc1a9046e 0x20b449784e9186a 0x96c3f6888682fb 0x143c523889515c6) (w 0x15b420b8475089e 0x83c0ad817d096a 0x191c4a685010a06 0xd541808d790cae))))) (q (q (q (q (w 0x52409788410c0a 0x28b20adc1a9046e 0x247c2b685690066 0x3e40ad87db0bf2) (w 0x210430283550602 0x253c2818149025e 0x196a0adc1a9046e 0x12840bec82d159a)) (q (w 0x140c17d8269071e 0x25344a781a90a02 0x20b413b83ba832f 0x22740588cf5057e) (w 0x81e0a483010656 0x83e3388acd1069 0x14ac1078d590bf1 0x9a4250817d1ada))) (q (q (w 0x3e417d819704ba 0x1a0c0ad80f1040e 0x253403b82371af2 0x140c280803b129e) (w 0xee0a481a900c6 0x11d421088dd11cd 0x20fa0adc14908aa 0x21840ad419794b2)) (q (w 0x8e20adc149025e 0x1084473841f0832 0x1934112847502d2 0x5242de88410b32) (w 0x1e9a0b4c455046e 0x1e743a087950a3e 0xbf40eb81691672 0x56e0a4815b01e2)))) (q (q (q (w 0x239c3d1870708e9 0xaac0ff822482d3 0x1464412876d0bfe 0xa440b4898b0476) (w 0x1814326895f06aa 0xb8c2de88410b32 0x56c0cb8501021a 0x892103c149046e)) (q (w 0x75c2e882db033e 0xbf45ad8aa70bba 0x3c406184e90cae 0x239c3d387a302d2) (w 0x4bc09887410f2a 0x56c0cb82071672 0x8dc28085030292 0x5a6274858682b7))) (q (q (w 0x37422784551012 0x1d543cc88071006 0x5240ad87d90ffa 0x1154630415b8a02) (w 0x20220cbc197018a 0x1d543cc8807166e 0x229c0cb87d90ffa 0xcbc6c783550c16)) (q (w 0x52411b815b0602 0xcbc4bf858682b7 0x1084329844f0aa6 0x1afc35a86cd018a) (w 0x56e280814902b6 0x106466588270371 0x115423a8421083e 0x5240d48d790cae))))))) (q (q (q (q (q (q (w 0x20c20cbc14905c2 0x1fd443a819f937a 0x27520dcc32f11ea 0xcbc0dc84210cc2) (w 0x195c2808503032e 0x65e0a481a91af2 0x2c2c1f18a19002d 0x18f4548827708fe)) (q (w 0x200c58284e9065e 0x1ffc3ed8801100e 0x14042818149032e 0x65e0d4803b02b6) (w 0xde4063886b0d95 0x1aec3678553147a 0x6e636684210d5e 0xde44a780f90d95))) (q (q (w 0xcbc4bf8587089e 0x1abc36684210372 0x56c0cb86bf0d76 0x5240d485030a02) (w 0x3c422f403b8076 0x15b448c840d0ed6 0x140c0a489a500f2 0xac05780e882b7)) (q (w 0x2441d480450016 0x1e0c2b6856b0a8e 0x5a4389402b9602 0x1c03c841b089e) (w 0x1acc37f4091882e 0x353c4af80c50c0a 0x197404840af8292 0x14040ad802b000e)))) (q (q (q (w 0xec0d4814900c6 0xf6c51386ca8123 0x140422486c70d92 0x115c2dc89130a06) (w 0x1ad43558b3901ea 0xec0a481a90122 0xc5c33588088123 0x2e0c420860506aa)) (q (w 0x24435f8709046e 0x24601d81490352 0x1ec20d85951af9 0x20943b687170626) (w 0xb241628d8f0fe6 0x2bc0628b39059a 0x37203dc2370292 0x1d54403870908ae))) (q (q (w 0x52403d87d90ffa 0x1b3448b86aa80f7 0x244482807b0d7e 0x1ee01d81490352) (w 0x82418b870514e9 0x14ac2b985770916 0xf3c2b6856b1232 0x11dc20b841f0832)) (q (w 0x1c42048c9a508ea 0x11d422b80af976e 0x1404048802b082e 0x195c0a481a90a06) (w 0x5240d48d790d4a 0x105c01588088123 0x115c5c184751646 0x35e432b80910e12))))) (q (q (q (q (w 0x1692015c1490352 0xab437e889503a2 0x1c64227847d09d2 0x1c4c210851f08ea) (w 0x1c3437c870f0e2e 0x24628081490e0a 0x20c441b847f138d 0xf541ed84211076)) (q (w 0x3d422b844908ea 0x191c28185010122 0x6a40a48d790cae 0x18640bf895e8123) (w 0x10bc21583cf0c0a 0x2e0c23a84771082 0x1d54403870908ae 0xac04887d90ffa))) (q (q (w 0x6a411b8d790cae 0x140403b402b8292 0x23c203bc94f0a06 0x115c03b86cd0842) (w 0x6a401586bf0d56 0x18c01d807b0292 0xf4c316866c8057 0xc542b983c109ce)) (q (w 0xee2dc8d4511d6 0x15cc2bb83c114ed 0x33c0f3805280ef 0xf9a03dc2fb05fa) (w 0xe82048c2f9135e 0x289428484eb06e2 0x20ac48c88331072 0x24405e80ce81bb)))) (q (q (q (w 0xdc4254409191ea 0x161c6d08090817b 0x3741978af101fa 0x287a048c44f08aa) (w 0x14ac59c88410076 0x5242b6856b1456 0x8842cb8d388077 0x31459c884d0b76)) (q (w 0x2f220b4c14902b7 0xa041ed82f9099e 0x1ec07881050892 0x374197878311fa) (w 0x244c23a841f0076 0x2ce42dc88410c9a 0x159c580856d1456 0x140c280809100f2))) (q (q (w 0x1ee03a81490352 0x13a465582510b49 0x5fe54f856a8123 0x200a0cbc27101c9) (w 0x140c2808801072a 0x15ac1e58ae08373 0xc9c54f81250242 0x1ec0dc42078156)) (q (w 0x4a4212407b8352 0x105c20d4129882e 0x11d420f803a8413 0x5244d280dd00f2) (w 0x6a4280850300ea 0x4a423e80528077 0xec057841b084a 0x19340d485030a02)))))) (q (q (q (q (q (w 0x1ec0a48b391082 0x28ac2b6403b8056 0x11d420b81a90a06 0x115c5c188410c9a) (w 0x1ec0a4803b0dfe 0xee0d481b90056 0x14e0a48b5d1139 0x14d41db83db088d)) (q (w 0x14c3b386890816 0x31422a847700ee 0x19342dc88eb1226 0xb340a48b391082) (w 0x106420f82c9058a 0xcbc4be89bc80a7 0x11d203dc5031062 0x1ec41f845500a6))) (q (q (w 0x265c5d288250eda 0x19342808169059a 0x35cc0a48b391082 0x31459c85bb11a6) (w 0x15a03dc1490352 0x13a465589bd04ae 0x2aa41ab4057865e 0x162c2c88b591206)) (q (w 0x4c407f80fb0186 0x18344348b57025e 0x52422a84750cae 0x1e8402b87a2815f) (w 0x1ea43cf85030a02 0x1e5447387a7015e 0x6a403d879d0e82 0x22ba03dc03b0056)))) (q (q (q (w 0x4c442685bb0442 0x75c16340dd8292 0x1dc17e82fb1916 0x229c097847701e2) (w 0x181c305884111d6 0x1f640a483570c0a 0x10bc40485010ffa 0x12e46c040fb8856)) (q (w 0x2d64287850d050e 0x20043aa87fd0462 0x4a628088030a06 0xc0419388a51121) (w 0x20240a4835701f6 0x2bbc05680e881f7 0x3ec118850f0a1a 0x140c40087db082e))) (q (q (w 0x202422a85011006 0x4a41ab40fb8162 0x195c07f860d03b2 0x3ec2f88475025e) (w 0x304404845501ba 0x1e643aa87d90292 0x18c03d880711c6 0x1ee01d802b0352)) (q (w 0x212c20d8053107d 0x1fcc412876d0e2e 0x140c2808169059a 0xfca029c1490352) (w 0x52402987a7130e 0x2e0c5dd880880a7 0x238c38481490182 0xec03d8053100e))))) (q (q (q (q (w 0x289201dc02b0352 0x1a4675865b02ee 0x14e4a781a90a06 0x9dc66f817707c5) (w 0xac029803a80f7 0x3064a784fc80a7 0xcb406ec1e505f9 0x41c082807a81f7)) (q (w 0x1a7c4a785fc8253 0xc9c1958c31196a 0x6e613b812905f6 0x1f9c0ecc42106f1) (w 0x83e418882f0ec2 0x19c4301816703b1 0x59e1078d5f0cea 0x11544198d5f1181))) (q (q (w 0x32dc4c141d982ce 0x253c03481d8841f 0x8e60dc85010a06 0x1d5a11dc1071991) (w 0x143c28684b91b22 0x1ac11d8afb114a 0x8e628182391002 0xe2c27480c90ced)) (q (w 0x113c57185850b0e 0x41c19788f502ce 0x14042818129020a 0x13a42428a188503) (w 0x9d434f8be102fa 0x2bec17d897104ee 0x8e419788bd0502 0x5240d485030a02)))) (q (q (q (w 0x24005810882fb 0x14c0be80c08473 0x19da060c02b0076 0x228a140c50100d6) (w 0xa1e4a7867511f6 0x3b407384071281 0xf40648a4d0523 0xf40348286807b)) (q (w 0xec029817d0292 0x59a143c0630056 0x1ee4a7807b1a3e 0x341424081a707cd) (w 0x2b541f18a0f05fe 0x270a07dc0fb04ee 0x13820b3c8370842 0x1ec07d816713b2))) (q (q (w 0xe242818501117a 0x5240d4803d129e 0x33c237403d82fa 0x30401e828680f7) (w 0xec015806300a6 0xee19580dc8057 0xf600680171a59 0xa42029c29f019d)) (q (w 0x32452682c1005a 0x3060a4827c805b 0x376004800b0215 0x19ba07dc0130215) (w 0x3a4073807d086e 0x42a03ec94d0152 0x1f669a807d00d2 0x1f407dc01701f5)))))))) (q (q (q (q (q (q (q (w 0x1ed430a407d929a 0xf4c180862b1756 0xd9c1f583970256 0x217c22783b500c2) (w 0x1e45708a03177a 0x2ac0748417000e 0x234c3268da100fa 0x237c09785bb1082)) (q (w 0x5240318d3501ba 0x248c060807501e2 0x1f64a681a90056 0x5243db8ba31055) (w 0x276c2768d0e81bb 0x196a0bec2510a1a 0x5c65a8013144a 0x22042b5427d801a))) (q (q (w 0xa1e59f8ae10086 0x6cc32d8177095d 0x343a0d9c06900d6 0x1846bf812313d2) (w 0x6400881f3050e 0x5f413e80ab0366 0x3740d485031b42 0x94454040dd8352)) (q (w 0x18c06e80c08367 0x1f603e802b1246 0x5243a38ba31181 0x1841bf82868183) (w 0x37605581211a8e 0x27f2090c1010f81 0x7ce3c1828708d2 0x206a07dcd3501f6)))) (q (q (q (w 0x1e2148c48f144a 0x1e0c19d8125089e 0x5f413e80fb0156 0x5240138da10522) (w 0x18c0d485031246 0x342013c07d0056 0x2b9c1c64079805e 0x2ac4091407d95c2)) (q (w 0x2b8407740d1824e 0x5c091804100c2 0x11407740fb8152 0x2b8403e8383015a) (w 0x2b8458080ef929a 0x154085417d929a 0xaae04e88768217 0x42a162c40908d5))) (q (q (w 0x9c01582ab8556 0x3bc0568d6a858f 0x3be4a68ae100fa 0x291c1058d7f1a1d) (w 0x3bc1c384f90cde 0xb260c3894d0352 0x3c00a80190181 0x5f434f80ee8183)) (q (w 0x143460e850881df 0xf241e680d082fb 0x30416480ef02fa 0x10c04040ef8352) (w 0x49c0568213071a 0x15ac162805f0246 0x60a02fc94d15c2 0x351a093c06919d6))))) (q (q (q (q (w 0xe1c09380a91b46 0x6a4060894d00be 0x1314067898280bf 0x492093c94d152e) (w 0x49c1c680ad0812 0x2b8419f856d0ad6 0x372056c94d050e 0x291c4c180cf0536)) (q (w 0x18406883c91b42 0x304077805f015a 0xac0d48063058e 0x3b202fc027129a) (w 0x2a5c1d489830576 0x15b42b58547071a 0x161a030c94d15c2 0x2b619e846909f6))) (q (q (w 0x5431185010fd9 0x18462740c186e2 0x61c19e80ad0aaa 0x49c5944061831a) (w 0x2b843c1856d0ad6 0x73c62740ad929a 0x142068c56d11fa 0x5c2028c0ab0676)) (q (w 0x3446278013001a 0x2c62068c94d11fa 0x73c68840dd819e 0x37c15f82c10506) (w 0x1a7c0c0805d0246 0x11a44a680d101ba 0xb040e680e680bb 0x17405480c7002e)))) (q (q (q (w 0x11a402882ab0153 0x25340608061015a 0x64311828080a3 0x184060c371002a) (w 0x3ec02e40d18352 0x7cc05684690556 0x14406880c1129a 0xac031805f0352)) (q (w 0x5d45794027804e 0x1764a680a880a3 0x27344d281491575 0x2a1202fc1490352) (w 0x17c0a481a91786 0x194a013c02b004e 0x31422a805f8842 0x5243c887c10f7e))) (q (q (w 0x3065d1883e8153 0x2e8c3d440d1859a 0x3440b440df8292 0x5240d480a901be) (w 0x13a442e40a99246 0xb3428087bb01a3 0x5243c887bf0842 0x2e944be819e81bf)) (q (w 0x5a428182cd132e 0x5244388bab0602 0x113c15640ed8202 0x12e412883790e7a) (w 0xd6c44a8cab0f4a 0x1e5447387a10f46 0x140c28080ed0e82 0x2a449180df0c3e)))))) (q (q (q (q (q (w 0x472054c1490352 0x2ba054c0a90292 0x1ed43e087bf0842 0x302057c7450f5a) (w 0xc2444e40c18292 0xe5c22983d281bf 0x171420984750c56 0xb6c469864d060a)) (q (w 0x16ec4208bab05ae 0x27b43b88829199a 0x5240808ba3108e 0x4aa076c42100ea) (w 0x10ec0ec840300b6 0xc04136826b0086 0x243c15f80e701d2 0x1dca021c1490156))) (q (q (w 0x2e8c41c80431656 0x5ec07680b1128e 0x30428085030292 0x16e0a48bb28087) (w 0x16c2dd834b0e9d 0x143c258810110fe 0x30421080430462 0x5240d480af0d86)) (q (w 0x1eec2108c148087 0x1d143d687bf0f72 0xcf419d89e4815f 0x25f43fa8827137a) (w 0x24cc0d485031062 0x140428181490202 0x52446240c18352 0x3be3b1835681db)))) (q (q (q (w 0x76c43f886f0449 0xb042c781950b16 0xc1418180ef05b6 0x18a207dc1490602) (w 0x11d41f5839708a6 0x12346b984110826 0x210442888d30c9a 0x108442389ed0b76)) (q (w 0xdac07d411d8202 0x114c4fc844d091a 0xbbc23a816b03b6 0x17d448988510c9a) (w 0x21fc2dc85bb1082 0x30c05f82bf04ba 0x40402d811d0162 0x14040a480ed00ea))) (q (q (w 0x30462a84210352 0x14040318043015e 0x9c05481a90a06 0x3060a4802b1246) (w 0x25f441889bd0e2d 0x3b628188270fea 0x193407684210db1 0xc04183834b10a2)) (q (w 0x21fc02d85bb1082 0x10c05780c10202 0x6a403185030a02 0x9c05489230292) (w 0x13ac14340278056 0x6cc5238d210057 0x12d43ef880d1b42 0x15b40668a2c8087))))) (q (q (q (q (w 0x289c1d784b51ada 0x6a42818955101e 0x203a02dc027102a 0x10e28189550086) (w 0x1d6a054c1051b65 0x9c46c3406980d2 0x3642057c327019a 0x944286813301e2)) (q (w 0x3b602181a88183 0x97417d80a905f1 0x1f7c4aa8acd09e2 0x6a40628d4f0d82) (w 0x3ee12b8cfa8153 0x47619583271a41 0x3342c140a98152 0x168c55b8a8b0872))) (q (q (w 0x140c40780fb0152 0x23b40628d4f0d82 0x156401381a90f36 0x356412e83188153) (w 0x205c0dc88130a5a 0x1fec6bc86830ab2 0x2c840948be08247 0x48c5458aa11522)) (q (w 0x48e0d485590fbe 0x363c69080b11565 0x48c180832b064e 0x48e0d48503101e) (w 0xb454584e10eb5 0x34dc18b8817129e 0x1c2c5c188410c0a 0x18c36089550246)))) (q (q (q (w 0x1fec02d80a90352 0x9d464c402d804e 0x3ec08e8acd0eb6 0x140c4aa880f00d6) (w 0x24045268172823b 0x4740d4412385f2 0xf143ef8ace823b 0x16c054802d023a)) (q (w 0x3562016c0270ff6 0x97429682b512ce 0x33405782a71026 0x205c3cd87fb0156) (w 0x2cac690880d00ae 0x348419380fb12aa 0x255440780fb1656 0x1c2c0ac81a90a06))) (q (q (w 0x1fec3cd80c50276 0xb402d855911da 0x4143ad405b804e 0x4740ac40a9820e) (w 0x9c016813b0e16 0xd6c409402d80b6 0x140c4aa8ba1101e 0x205c02dc7b30202)) (q (w 0x16ec2fa85971746 0x4040d489bf0b72 0x1fec3cd802d0f66 0x257409940af804e) (w 0xc24021c04311da 0x1e6c08081a900c6 0x26f4407411d804e 0x1f7c40685031516))))))) (q (q (q (q (q (q (w 0x56408e8125902e 0x6a43cd80c5015e 0x9c01687b30ff6 0x1745b9810a823b) (w 0x16142c380cd079a 0x1f7c03080ad08d2 0xd6c066855080bb 0x2554545880f0b06)) (q (w 0x205c02e80618a06 0x1ecc0d480631746 0x17608e8027005a 0x2b615f80c707c5) (w 0x17dc296867f1ab1 0x97413682eb1026 0x348406680ab054e 0x255440780fb1656))) (q (q (w 0xc2407688150a06 0x49408087fb0352 0x18c08e805d02b2 0x9c01687b30352) (w 0x17d42cb805a80bb 0x1841d781a880b7 0x1c2c09d8ba3102e 0xb43d981a900ba)) (q (w 0x3ec407405d804e 0x10c0ac40618a06 0x4040d48063015e 0x174180802d0f66) (w 0x9c3fd879b018a 0x16e402d85ba8087 0x1c2c1a0813b0ea2 0x1fec0d4879b0086)))) (q (q (q (w 0x10e02e8027005a 0x205c4aa89f7121d 0xb43d981a91746 0x10c02e8301004e) (w 0xafc0638068805b 0x2cac0358d210536 0x5640d4895500c2 0x9c02e8043005a)) (q (w 0xb602080e6804f 0x12d439d8bbf038d 0x9c38f85030e66 0x13ac4f58dba8087) (w 0x28945238c1b09b6 0x1cd425a80430a1e 0x1c7c28185010e66 0x10e01387310e52))) (q (q (w 0x2cac0828d67002d 0x140439a80fb182e 0x301c0ac81530dee 0x1cc428187330086) (w 0x1c8c013871f0e56 0x26f4399405b804e 0x1763948503133e 0x3bc030c1530dee)) (q (w 0x2e0439c8421059a 0x11c2034c8f50e56 0x2be2c1858509b6 0x1c8401380690e3d) (w 0x196202dc05b004e 0x56437b806b159a 0x45420b8c5b1606 0x369c39d894f0e56))))) (q (q (q (q (w 0x19640638ce080d3 0x1ccc07d806b1656 0x1cc462d81590a06 0x1cac39c84210e76) (w 0x2c0c37b8da7159a 0x1cac39d87390842 0x31c32c406980d2 0x9dc0f882bf0192)) (q (w 0x2a445f040ed99ae 0x369c5c080ed133e 0x9c38f80690e52 0x16e013805b0e46) (w 0x13ac1c68ae115f1 0x2cac28684bf17a2 0x1cc4394850f1b42 0xd32076c02700d3))) (q (q (w 0x12c439b84e512f2 0x301c2878c330a1a 0x1cec11885030e66 0x1cac07680ef8e72) (w 0x1c7c11b86ad1b4e 0x369c6558231004e 0x9c38f805b0462 0x3b622a883280b7)) (q (w 0x42e16684210ac5 0x1caa08ac3db0a35 0x1cca021c0270086 0x25e439b8c330a06) (w 0xd4430488510ac2 0x10c39c82cd0842 0x1c84180871f1b4e 0x2f42021c0270e56)))) (q (q (q (w 0x1ab208ec32b064e 0x1c7c6d3823700d2 0x3bc0218231004e 0x1cac39180431b4e) (w 0x10e02d80270e3e 0x1c5a034c3270ead 0x108448141259686 0x15940a984570e72)) (q (w 0xc04013872b0dee 0x1ab2093c32d065e 0x13c0324129957a 0x4a2027c50d0102) (w 0x1c7c1948127046e 0x16c0138723004e 0x54c6d640438086 0xc0419586f71b7a))) (q (q (w 0x33b415e40658e76 0x143c2b484370396 0x474040c4c11602 0x49e013804300b6) (w 0xd1c58180331461 0x1cec39481270dee 0x1c7c02d804300ca 0x2c9c15e4127804e)) (q (w 0x8c4040850f196e 0x1c7c0328b1d024e 0x10c4a6805b004e 0x56407d873280cb) (w 0x108439d8c5b0a06 0x20608e872b0e72 0x108439d8b030dee 0x23ea093c72b0e72)))))) (q (q (q (q (q (w 0x20439c86f702a6 0x1cac09382370d5a 0x16c013871f00ca 0x115c48140438086) (w 0x13a032c6f702a6 0x8c411b86ad0082 0x159439c842100ca 0xca4180872b17a2)) (q (w 0x1c7c021832d065e 0x1c8c02d8063004e 0x98408a4041804e 0x306c01585088087) (w 0x297c25a81590a1e 0x140c28087330e6a 0xe42015c7310e52 0x11540778d5d1536))) (q (q (w 0x1cec18485010e6a 0x1ce416687390842 0x1c8417189230056 0x54c6d68c06809f) (w 0xc240278dbd0dee 0x13e17189230e76 0x2cc202dc73100b9 0x2dac2c2405d87ae)) (q (w 0x2324305852b114e 0x1bdc0a9830706a6 0x1ce4166842100b6 0x1c7c390804f1702) (w 0xb8c4918063004e 0xac5e2404f8082 0x18c013871f14be 0x40c297402b8082)))) (q (q (q (w 0x111c23980250112 0x229c30e85c10892 0x1a7435188d90c7e 0x30cc39b8b3507b6) (w 0x1404399873508aa 0xc24210871b0a06 0x1c7c015873b0e72 0x1041718923004e)) (q (w 0x2e04030855c804b 0x248c013871f0e62 0x94027804105c6 0x13e22a88388057) (w 0xb3413084590565 0x1bdc19d8abc80b7 0x1c842ae815302b2 0x1ce4619873700b6))) (q (q (w 0x14045c087330e6a 0x1c7c18082e30a06 0x1041718923004e 0x188a012c0250056) (w 0x137a015c371002a 0x943964041842e 0x10c3e94025804e 0x1de2013c47b08fe)) (q (w 0x1f2021c7cf0a06 0x27c17d405b95b6 0x10a030c52907c6 0x2eb45cf4043804a) (w 0x20629f856880cb 0x2263bc85010fa1 0x350c34140ef804a 0x9e06280270202))))) (q (q (q (q (w 0x36840d9820717c5 0x4f45df80f10e06 0x1f243e68b390266 0x1c943e380c50f8a) (w 0x145415884108207 0x16e42dd867d11a6 0x12d401387ab0206 0x3141ed8a2508f6)) (q (w 0x3bc39287930f8e 0x14e403180250086 0x9e012804301de 0x14b4153825d1ab1) (w 0x1f5c54f80ab064e 0x1eac060805717c6 0x3c4080870301f6 0x2ce4099813d177e))) (q (q (w 0x18ec31988690cfa 0x1e4c06287cd0b82 0x108402180ef0e4a 0x1f243e380270faa) (w 0x11fc0324027804a 0x9407780270fa6 0x4f438140278086 0x18e22b870280af)) (q (w 0x3ba032c13d1469 0x943e287cd185a 0x266426e40ab8086 0x29b428d40c18ef2) (w 0xf6c469867f0b82 0xab407d8be28207 0x1c0c227893115fe 0x1eac08089a70892)))) (q (q (q (w 0x1f1c1ed87250f9a 0x13843a541158fa6 0x190c4cc8115129e 0x357c060847b0206) (w 0x1f543e384210ef2 0x139452d40c18fa6 0x4563d584dd0202 0x253c57d81070e95)) (q (w 0x11240818642824f 0x1eac08a810108f6 0x3ec5958be3024e 0x1ac3e383db0e4a) (w 0xde409e8bbf0e06 0x3043eb852d08aa 0x125c3e187490fa6 0x1f1c21087250992))) (q (q (w 0x1f54013804301de 0x2ae01287c90156 0x28040f48a1917c5 0x2b413c826d0e96) (w 0x3bc055847f1abe 0x9601280270086 0x32c2013c20b07cd 0x343441b4043866e)) (q (w 0xccc65a40ab9072 0x22c45c140c1866e 0x51c35540ef88ae 0x33c0724103827a) (w 0x93c0cb8255049e 0x49e06783e2822b 0x4a614d82a30a49 0x3482095cc090e75))))))))) (q (q (q (q (q (q (q (q (w 0xd8c12a824f1a62 0x64c00b80dc82b3 0x12e407081d481bb 0x1612070c1a71566) (w 0x28120b4c5430ede 0x2e1c356416b82c2 0x124c1f3417b8206 0x5f665a84dd09c6)) (q (w 0x1ea0cbc13d13dd 0x29f41b08c730646 0x58412c85331802 0x14b431783de833f) (w 0x189403b88f30006 0x14ca001c47507d2 0x4e438541b982c2 0x29340638170838f))) (q (q (w 0x160a0eac2bf057a 0x766274838900a6 0xccc0edc5010389 0x288460341e9866e) (w 0x35b468741f38352 0xd14151829b03e6 0x4d401181a9040f 0xd8c628802502ba)) (q (w 0x940d481e9004a 0x3140ee85e8844b 0x20443cd87b30e5a 0xc04011822504af) (w 0x35bc0ed42258352 0xa040bd82068503 0x84c0d481e90046 0x95c012822504b2)))) (q (q (q (w 0x7a618080230352 0x1e8c05589170e25 0x16fc0bd85010e6a 0x8c0d4835d04b2) (w 0x2554012856f03d2 0x17d41ec8834840f 0x65c6c685b904c2 0x1c4c062830f027a)) (q (w 0x1cd43d187bb1072 0x89601189df0a02 0x35bc0ae85eb1a41 0x1c2c1878d8884af) (w 0x774062810104ae 0x1e6c3d9872d102e 0x6a410382251022 0x7760f48023004a))) (q (q (w 0x199a060c0c109b9 0x32ac12785a51ade 0x161c2c18409092a 0x5f2060c4e90182) (w 0x301a0becd6f066a 0x1e820f4c73b05e6 0x35b42b587110412 0xa8c14d81f3040f)) (q (w 0x5f40bd81e9068a 0x5ac01181a90a06 0x940ee89590182 0x1c2c09c82f682fb) (w 0x1e6c3968d6f0536 0x25640be86c11a42 0x304011830102d6 0x920bec02503ba))))) (q (q (q (q (w 0x120a0f9c17d13be 0x14fc02d807d04fe 0x2534103827d0a96 0x17d42cb822280b7) (w 0x40443885b90b76 0x246c12e80c5103e 0x93c0f4805b1442 0x8c0b5835d02f6)) (q (w 0x5f40f9850312ae 0x6a40ee802b0182 0x4f420d405b804a 0x1e3c23081ae80fb) (w 0x203c3cd80c506ba 0x16c39688170a06 0x940d480c102fa 0xd7202dc1dd0046))) (q (q (w 0x9419288f5022a 0x4f40b3411580b6 0x200c39a81150e26 0x140c02d88b51a1a) (w 0x45601281a90a02 0x11b407583810089 0x1534152823911be 0x7642c185a505f6)) (q (w 0x32942748b3308fa 0x343419288f5033e 0x454408417d916a 0x940d4850102fa) (w 0xc840ed411580b6 0xa421a417d863e 0x16c08a817d06be 0x1f20bec0250352)))) (q (q (q (w 0x29f403d41af8842 0x1ddc51041dd9802 0x16c01281a9180e 0x24f20f4c17b022a) (w 0x1c24395880909de 0x255c14881dd0052 0x6a428188b502f6 0x9402d819f022a)) (q (w 0x2a0c001844a83e7 0x210448988eb0c9a 0x2e0c1e783d10b72 0x201c35f80f501de) (w 0x1cac40487d90ffa 0x5ec0f981e90e12 0x940cf88b512ae 0x5f4264811500b6))) (q (q (w 0x5f61908d4c8007 0xa46008a7d1a41 0x16c08a80030ff6 0x115c37b4003804a) (w 0x1c4c0d787a280b7 0x32aa055c0ab0e6a 0x15bc055811584aa 0xc0d485010b7e)) (q (w 0x309401140ab804a 0x2ae01280030156 0x20443d9830112b5 0x95408a828906ba) (w 0x250c4df85b90bea 0x6e436081390f36 0x1fec39685bf0e16 0x9400181a90156)))))) (q (q (q (q (q (w 0xa467d88008157 0xd8c1ae815d068a 0x140c0c3818904aa 0x2ac01280030352) (w 0x57401483448007 0x954055c36306ba 0xcdc19980dc822b 0xbec4808108833f)) (q (w 0x3040ec894f035f 0xe240cf835d049e 0x59c40140c18b7e 0x5a428185010182) (w 0x6a40bd824f01ba 0x67c1ae8d0d02d6 0x9400185bf0712 0x3846558d0e82cf))) (q (q (w 0xc12a81a906c6 0x25520b3c02502ce 0x59c01280030182 0x5640708d4a8183) (w 0x9400180c104aa 0xd7a060c1670f02 0x4d40bd80e198a6 0x59e62989de82b3)) (q (w 0x1caa014c02903b9 0x74c52241d9980e 0xa4391830f03b2 0x1cc40b586ad02b2) (w 0x1bdc060873b0e56 0x76a0acc02502ce 0x37465a849309ba 0x59e6b789df066a)))) (q (q (q (w 0x1ec443e830f1a89 0x30b20e9c7091012 0x1b1c364802b8056 0x1c44015871283b7) (w 0x14ac40c80768057 0x15b42b584b51232 0x11d41b483d7082e 0x23ac326844b0892)) (q (w 0xf442dc88411226 0xac07a80ef1706 0x74c281850103b6 0xae4a6816b02f6) (w 0x7745d48cb70bc5 0xae0b3894d0056 0x1c0438b842115b9 0xc3c1ec41d38e32))) (q (q (w 0x108441d883f0f7e 0x1934224847507b6 0x16e442085f51226 0x76e0e980f51706) (w 0xc344758c8b00ed 0x9742dc842b085e 0xc3c43e8add01de 0x1ff43d888071b1a)) (q (w 0x76c38488090fb2 0x20aa0edc17b0a02 0x255c014857105ea 0x29420eec16b02f6) (w 0x3e613b80f90602 0x3e4645850100ed 0x1934224847507d2 0x21041e8891311d6))))) (q (q (q (q (w 0x3d409780ef0b72 0x1ff43ec88090e12 0x77435f80ef900e 0x5ec01581db129e) (w 0x59c4ab815902d6 0xae06080250006 0x22b207cc14715b9 0x38c1af415982ba)) (q (w 0x29142b682c10602 0x1bdc05581d10396 0x1cac39d86ad03b2 0x6e40bd81870312) (w 0xaf42b881da82cf 0x61c0c480ab0396 0x59c0dc817b12ae 0x253c07740ab9a26))) (q (q (w 0x344c05586bf03b6 0x5644ab817b02ce 0x94001802b0372 0x1a4c099402b8182) (w 0xb0415e80b104ba 0xcd40808d210396 0x277c1b187b30602 0x2ae6b7815d116a)) (q (w 0x1a64531825d0d15 0xc3c2fa891311d6 0x1b0409c887c81df 0x3be07785b902d6) (w 0x203407780290f65 0x1c2c4a189570ff6 0xc39688170156 0x9406081a90056)))) (q (q (q (w 0x6240c381148007 0x6a401587fb0006 0x1612001c0250182 0xa62a48025807e) (w 0xae0a481430dbd 0x2ae0a481570da5 0x1cd439585211b09 0x1c9c02d8b810e66)) (q (w 0x16e28085030e36 0xcbc5f1835b17a9 0x8642c38aff055a 0x14044cc87cf0fa2) (w 0x108c51a87030a06 0x1f343e2802b016e 0xc39286df0f8e 0x32d409340c1843a))) (q (q (w 0x93468440ef802e 0x4560a381430d52 0x69c25e8d11189d 0x566559819e824f) (w 0xbec4808c91057d 0xd741af816319aa 0x50c09e86d082cf 0x1b4c0a686f683b7)) (q (w 0x13a45a6414d83b6 0x20020edc7110e26 0x2c40ac86ed016e 0xc0cf81db146a) (w 0xe242808503043a 0xd7412c816282b3 0x16c290815906be 0x534686821d0006))))))) (q (q (q (q (q (q (w 0x2daa02dc21d0006 0x20d442082ad0c9a 0x5a405b86550262 0x56610e80030a42) (w 0x71465a849309b9 0x308c156419f81ba 0x1b5437086ef0de2 0x874001852102b2)) (q (w 0x18f4400415982d2 0x93c0cf816902b2 0x1404281835d04aa 0x93c64741598672) (w 0x5660ac805a82d3 0x161c619844f0a39 0x267c38d87330e6a 0x14840ac872b0e4e))) (q (q (w 0x140c10e80031a1a 0x98c02d83390a02 0x16e060805b0672 0x2922060c3e71a29) (w 0x7620acca010422 0x1154404419f90fa 0x67c420864d08ea 0xabc3b9419f8f62)) (q (w 0x11d42808455009e 0x4c20edc8410c9a 0x20fa0eec87d1a52 0x1ec20f4c6f50866) (w 0x195c43481d910fa 0x274433188f683e7 0x2dc2e48ce50882 0x1fdc414883f07a2)))) (q (q (q (w 0x114422a85530dea 0x193423c8475077e 0x210442885b111a6 0x67c0ec81dd0b76) (w 0xc290821d0006 0x22ac3d8419f843a 0x1b4c2118c5a840f 0x21a410381dd0e76)) (q (w 0x77610e80030cae 0x93c58f829f01b9 0x81e2b5856d129a 0x1afc07c8209882e) (w 0x8663d8872b1012 0x2854136847f1305 0x20f412787730447 0x1bd42808655009e))) (q (q (w 0x87423a8455164a 0x67c0ee82190412 0x4d40af821d0006 0x58a0eec35d06be) (w 0xd7c1ae81dd00fe 0x32a03fc21d0006 0xb0415e809919d6 0xc03f835d0396)) (q (w 0x414091407f843a 0x1fe43b98cb715f6 0x81c29041239056 0x48c22a8475082e) (w 0x2022091c35d049e 0x58a0eec6f50846 0xc03f835f0246 0x30ec3ff4123843a))))) (q (q (q (q (w 0x57c4d2816708ea 0x874001835f0246 0x328c15f412380fe 0x81e57d8269020a) (w 0x1d5c62b873f1a11 0x4bc3954209849e 0x58c10382088433 0x1ffa103c21d0006)) (q (w 0x1cc4375870f14a6 0xd74103815f02ce 0x21a410e800306be 0x329c03f81230cae) (w 0x28d40e9407f84c6 0x764290847503e6 0xafc4c180b11ada 0xcc414d82a312ae))) (q (q (w 0x48e03f821d0006 0x3740b3c21318a1 0x74e091807f129a 0x2f3405b81db108d) (w 0x148419a8bff1a12 0x76c0b3834483b7 0xc09181d303b2 0x208a091c07f043a)) (q (w 0x27ec231843319ee 0x32d424a870f174a 0xc8406e87731a12 0xc091831f0646) (w 0x48e03f8301043a 0x314c19a81431a11 0xc091814d0662 0xd8a091c07f043a)))) (q (q (q (w 0x67a0b3c25302be 0x1fc19181671a26 0x1ac065407f8246 0x73c16082bd0132) (w 0x9541b181631556 0x48c10e800300fe 0x51c0aa86d280ff 0x1ab40a186a8833f)) (q (w 0x5340b3819f833e 0x874001812300fe 0x48e21186ec80ff 0x27120e9c927189d) (w 0x97c08084551382 0xac3d586df0fae 0xc02d807f0e4a 0x108c3e341d9843a))) (q (q (w 0x16c03f86df03b2 0x2bea0ecc21d0006 0x195c381886914fe 0x108c05b8475146a) (w 0x1b7c3eb84550f8e 0x16c03f87250056 0x1f5a0edc21d0006 0x3c44e241f388aa)) (q (w 0x9dc434832b05f6 0x28d41e186570e06 0x1f1c21180b708ea 0xac0ed8be303e6) (w 0xc36f87d70e4a 0x76402d807f043a 0x76e23f8a1883b3 0x140428187d10f9e)))))) (q (q (q (q (q (w 0x1f5c21180b70786 0x1c9401581d90dbe 0x874001805b00fe 0x16e02d807f0f8e) (w 0x281203fc15f1a99 0xce459e41d982be 0x2d84262843c83e7 0x10a103cd1111fa)) (q (w 0x23544234043831a 0x120a112c5c10413 0x2c3211cc18917aa 0xcd403f415f82be) (w 0x20fc6c6871680ff 0x6245ea424d8f7e 0x25345d4820e84a7 0x9561348ca0841f))) (q (q (w 0x32e212bc18919f1 0x97e0098193001a 0x40c3628d6f0079 0x31c4e4403d828e) (w 0x98e1368d088207 0x9f638b813d0499 0xa064c18c71189d 0x16a141c1050dad)) (q (w 0x108c3d842878692 0x108c38442918dba 0x12ec21e42a58da2 0xaae19a85ea854f) (w 0xea142c2a90509 0x57c491403b820e 0x10e686804282bf 0x3402157c0991939)))) (q (q (q (w 0x45401542b18312 0x95e6868256822b 0x3632159c18d1961 0x63c33742c5827a) (w 0xb262468440858f 0x49a167c47f0a45 0x54c2e641278312 0x1fbc30e87d885c3)) (q (w 0x8441f342e586ce 0x30606780c08423 0x1342179c0f71539 0x148a17ac9130cfa) (w 0xc7c64042f786de 0x9d40ba43038642 0x1ec421087b2861b 0xc5604c80ca8627))) (q (q (w 0xc660d689391109 0x20ba18ecc110e69 0x20ca19fc83509fe 0x200a1a0c83909fe) (w 0x131c28643499aee 0x1b040e3872c8697 0x9241b141c782f6 0x20221a8c1a9069b)) (q (w 0x23821adc8170842 0x13fc3dc4361866a 0x13fc38943838f76 0x4dc385438b8e22) (w 0xe460c48aa4871f 0xcd619a823d06b9 0x1c521cac0f305d5 0x8ba09bc6f1026e))))) (q (q (q (q (w 0xc4c3df43a99832 0xaf411382f8875f 0x68462543b5996e 0x1d2c16e86d68777) (w 0xac05587248783 0xf1622a8ab88787 0x5ca1e4c4570c69 0xf2e17e82fb04ea)) (q (w 0xbfa02bc0570e49 0x1bda1e6c1ed04ea 0x15e02b81530292 0x19621e9c32f0795) (w 0x2e521efc74b0292 0x13fc3e843f39782 0x13fc33b44038f9e 0x9141dd44078cb6))) (q (q (w 0x9140d0822e8777 0x106e2768b92881b 0x1cca212c29f16c5 0x274663442b9856) (w 0x17ec52a82ea885f 0x12442498508886f 0x11664b285748883 0x2e62050c2850141)) (q (w 0xa161b8836f0032 0x1aaa08fc11f0f25 0x112222fc1450276 0x211c32084618202) (w 0x1b9c695872c88c7 0x5243e8419f833e 0x1f12234c7351022 0x2d4422446b8282)))) (q (q (q (w 0x14fc50b446f9a7a 0x10b621686bc88e7 0x16e41ecc5f507b1 0x123e4db836288fb) (w 0x12460dc8d6f0ee5 0x1f24385813b0e59 0x233c096405780ae 0x12ee08b83568943)) (q (w 0x131613881e1019d 0xbea263cacb0ba5 0x5ca262c2fd098a 0x335c5898059020a) (w 0x13460828176899f 0x220c082817305f1 0x1342263cacb098e 0xec0094107820e))) (q (q (w 0x13460f581728077 0xd4c118830117b1 0x1bdc0a786ac89c3 0x13862708356829f) (w 0x335a273c3251215 0x53a02ccb1300b2 0x93439c414f88be 0x117e1d18ce0849b)) (q (w 0x20f2275c275171d 0x244c22544ef9a1a 0xbde1b882f689e3 0x28668e80a10e41) (w 0x28ca27cc8cd0821 0x235420a44ed89da 0x260c14d8280882b 0x22e4547420f841e)))))))) (q (q (q (q (q (q (w 0x13f66cf822e89f7 0x145609688471a49 0x11e210dc1e10435 0xb642ca45199152) (w 0x147e622856a8a3b 0x14be00480110195 0x285a29ac4f716f9 0x8544ed45398a8e)) (q (w 0x14644af4547948e 0x2144258810a8a33 0xb601683b08217 0x1bc22a8c01118dd) (w 0x13bc41d45538006 0x155622a844689df 0x5d22aec0710305 0x336a2b3c07100de))) (q (q (w 0x236c4d9457184ea 0x111a2c8cce50a5a 0x104a223c6331226 0x16c3e4459991d2) (w 0x165c1f882b880b7 0xf541ed8bae87e3 0x168e2b287388b43 0x28b22d3c6410899)) (q (w 0x12d405e45bd8312 0x47e08b811e8b7f 0x1fb227cc26109f1 0x13dc57e45c590f6) (w 0x4042d3887c8b93 0x13d456f875e8b9b 0x32d400b8013001a 0x12542a48547148e)))) (q (q (q (w 0x14e425a80bd0d4e 0x13d42f34539942e 0x17462b684bf0882 0x341f3898f080d) (w 0x110465a80170026 0x6a22e9c56d0982 0x263c12085dd9a1e 0x14341058bfd0906)) (q (w 0x1e0c2e885d30a6a 0x3c20345d18a72 0x21ea2e9c019002a 0x17442e9c5d309d2) (w 0x250c23745398a72 0x11be3e4879b0dce 0x2f6a2e8c4ff1021 0x7b427045e38482))) (q (q (w 0x10a405b84108bcf 0xecc2ea81de8bd3 0x11340ff804d0772 0x191417782eb08c2) (w 0x146c34186810b3a 0x1174528404d8202 0x7fe0a089c483bf 0x18344348353109e)) (q (w 0xa6c29342ef8282 0x78c02043b38546 0x33041da835c8083 0xed60c8831f1976) (w 0x1caa226c0f51621 0x2e0c39545d58276 0xd5430288410bd7 0x1f1c11883010baa))))) (q (q (q (q (w 0x1756171821d11de 0x1c222f8c45d1881 0x7b417c83270baa 0x360428645d59af6) (w 0x1d5a2fbc0fb114a 0x8bc5bc84a71502 0x1fea2fec1ed1af6 0x17ac2fb86bf02a2)) (q (w 0x228c11d8d6682a3 0x1f1c46587fa8bd7 0x1c2409e87fa8bef 0x30020afc15f0e56) (w 0x1d5a300c15f026a 0x57c0be86010a66 0x1caa0afc5f7026a 0x57c35f87fb028e))) (q (q (w 0x1a6195806882bf 0x1b942fbc06d0005 0xc8411e8bd88c03 0xc843ab460383c2) (w 0x281c2f1461f863e 0x23f4570803e8c53 0x9c409480608c57 0x1c2403884c680c3)) (q (w 0x18be693822e8c5b 0x180231ec5110ee9 0x1c44b646018596 0x194e5bd8ce88c83) (w 0x86232ec0711145 0x33ea330c15f01e2 0x3412331c7571af6 0x13dc331826f0cc2)))) (q (q (q (w 0x19760f5865c8cc3 0x157a320c6610c81 0xca42c1852b1512 0x182442881e10cc6) (w 0xd5c30288410c82 0x160a330c15f059a 0x198a333c32913d6 0x1904330866717be)) (q (w 0xd5c30288410046 0x19063cc815f059a 0xd22330c1ed131d 0x190601186610c82) (w 0x8c32084e70f8d 0xca41168bd88c83 0x12bc28684f70cc6 0x190411880230fb6))) (q (q (w 0x70e0e185c28c83 0x8c33086410691 0x201c51283488b87 0x170e01186610b86) (w 0x17aa320ca25100d 0x1c222f5c0691596 0x238c03885eb0be2 0x35ec12282490f8e)) (q (w 0x17c62ac802302be 0x238c2af885309c1 0x143c30f84b10f8e 0x1f6c2f88bd916f2) (w 0x20242ac802302be 0xd5c48686088be3 0x92411387c711c6 0x198e2ac815f0462)))))) (q (q (q (w 0x1f1c471885513ad 0x242a335c55902be 0x2024011866b0c3e 0x12c467d85eb0e12) (w 0x1d5c287802300e2 0x198c01181e119f6 0x170c3208c8b0be2 0x17c627e850e8bd7)) (q (w 0x7b41a446418492 0x190601186410cc7 0x17c4336c6630045 0x23ac5b287fa8be3) (w 0x137c30384e50cdf 0x8c41a4835703da 0x19043e388e30be2 0x2024011815f0ab2))) (w 0x342a2f8c5eb0b86 0x7b46bd84df13d6 0x1a2640386418692 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425561),(3,14564114486),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,12483739734),(18,1139547611298496664),(19,1026919682966642856),(20,1139547607540342936),(21,864774697848676383),(22,4908788834487560870160056357888114),(25,1103488573884522677),(29,8412557569709195894923),(30,477896845173195353846318374943),(31,136905574031512),(32,1058470169931014317),(33,139104462839981),(36,37783175050991663111733270),(38,284758249185788416955393622047),(39,1135035756072149085),(40,873798942822842502),(41,1103507265045233832),(43,12886179873),(44,1094478076094898315),(45,105565397712943),(46,103375185313602399407611976),(47,36573585126071828809506838),(48,133605830910133),(49,864776896872423488),(50,436897544447172630),(52,851283145185796182),(57,76472970760795992041685149),(59,63140865388218089759925032312006836290),(60,12215050386),(61,8412557569709464420508),(62,3579064714899308666909),(63,106114483200145),(64,136905507012789),(68,128655746777152),(69,102815948431456),(72,9335110972565871722641),(80,12215058455),(81,8458230324886023307713366859161626),(84,842259452384034912),(85,83569393803297),(86,1094498966547349657),(87,9335151513212546416811),(94,15571148995),(96,76472970675220451356410024),(102,134702322532448),(103,1026919683100868776),(104,76473228605323876575412256),(110,1026921332435419304),(111,37781330205425512392941590),(112,869287097797943326),(114,8633923006042299809964),(118,1135033556780458077),(119,1094500065857601704),(124,4612122915973714141201),(125,15503532177),(126,1139547611231649980),(129,100617461899411),(131,1022419930287661190),(133,127248039242166956353658935),(138,54408192786748712834834463),(139,1116992773347090489),(142,851283145185796126),(143,1116998272919207993),(144,1135009369000501275),(145,8486186877131357364311),(146,9150404801458388541468),(147,9335174024610325127337),(148,133605830926517),(149,138548935098401),(155,8928926776787827171359),(166,85772108308513),(167,85771571175457),(168,10552596083079968899101),(172,133606435250349),(173,26296534905579585648459807),(175,704545),(179,106114214764689),(180,16980123821),(181,12953264273),(183,1139544311153205436),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(189,85771571437601),(190,869297544030847121),(191,9187451429043353919642),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(201,107214464712872),(203,10551974491763392094230),(205,14351810109017361276934),(206,14352026281799475060742),(207,10201727009),(210,8412557571358731853959),(212,1425454),(215,846779546229506194),(217,129208186937489),(218,1035923583082487942),(219,1035927981128999046),(220,106114214731921),(222,16711999605),(223,139101174366365),(225,259998239548003133278443110434),(226,1053941280395296874),(227,10470162465),(233,1089975026156232870),(234,873798944970449034),(236,12953297041),(237,1094503917570941097),(238,1134990677303369817),(239,126039482614154371480657946),(244,9298275989428407902297),(249,139101174210705),(250,1053937981860438154),(251,1053944578930204810),(252,1053944579064422538),(255,10551929459065653248025),(259,9335174031210079133848),(260,1544767109928837142),(263,616567288062577634515441008808),(264,1067478468093370536),(268,157235934396442),(269,71333560175304735186067596),(273,75264598447077018861682856),(274,34759864332723166975877142),(284,1089995916877160617),(285,842259452384034902),(294,76171477058537498595442720),(297,1089998115900416169),(298,8633945524040772264110),(299,136905439584425),(303,1026919682631073959),(305,73448995856158602634133528),(306,11289920813158069854226),(307,11289920815357093109778),(313,1058449279075868826),(318,623996740063539188497021026335),(319,136904970133709),(320,73148498426729119549341864),(321,56523075042764573104979992),(322,133603750527158),(323,106115153797167),(324,139101174456496),(328,837753100084912186),(330,114859759342597481028821024),(331,517249969341432039186687935647780430217282),(338,702645111263797276),(339,9187528014428691398808),(341,106114483224733),(342,139103993299125),(343,103366643605651),(344,1135044011537260713),(345,1139547061408465069),(353,68915671624575129729958038),(354,4612122900030191558685),(355,1121512868468359341),(356,62476231120297846563851675032787419202),(359,1099011915513651410),(360,102816284008587),(362,11806208973589042167833),(368,4612122915974116999197),(370,188032729415747),(372,52174511276858908223245567086349860904),(375,1072112597870639041122626953241),(377,3579064712150798041117),(378,126035128903324304725999698),(379,16376553667),(385,9150454359204419666040),(389,11677786198),(390,7158178974346951868550),(392,6715317452202982998039),(393,102262702284858),(394,98416492470406),(396,127005875372207),(397,129207784399021),(398,128655142739998),(410,106114617548957),(415,133056612319346),(416,138554170458236),(417,4243165515952637394966),(420,15705358422),(421,76171477274750966398550184),(422,12953444512),(423,1585335794821365792),(424,12953321518),(429,138546787590233),(432,869290946961080477),(444,19109802627395240609997669900025610272),(445,14794739153262386675778),(449,128658297012282),(450,16711983256),(452,16980418716),(453,128658296766492),(455,702614320642777113),(456,1089973376687399081),(457,1468229558448218118),(458,11584825526706189361181),(460,13651113095329600725047),(464,9187523509178924023961),(465,100617059377302),(468,8633913992795529773222),(469,127008090169480),(471,136351924822074),(472,1089970077414260850),(473,133604757184693),(474,869297544702107823),(477,100617059377291),(480,58034047809302028981575737),(481,105563317608481),(482,4612208489316382900256),(483,846779546028318867),(484,34760196378635486537949206),(485,58639839069354975732777094),(486,8670811988390866796691),(489,626456299680560257235109888134),(492,126039482375448198067478559),(495,7084207325725359611937),(497,133605830836370),(498,16242073746),(499,1026919682631098536),(504,15533198965825870381078),(505,623992812530527134374207766684),(506,212523165492200682788326650029407069528578917757329434),(512,133605831123122),(513,128658297061440),(515,1053968766440915078),(517,15052993570294320398402),(518,100617059385513),(522,1292580927314640918),(525,15772016813),(530,139102986346675),(533,15705358366),(534,129207449002157),(535,133605830647955),(536,106115020251311),(538,15704178735),(539,15791237168294584082458),(540,1139514622124294240),(543,16644776088),(544,229),(547,188572418850890),(550,1288059732078338073),(556,37783211994006760236449824),(559,8412557571358933221526),(560,1558296054108479519),(561,3394570237169742635030),(564,128655746220065),(565,878307482668359705),(567,475423986966447242110038179871),(568,134156727894237),(569,1121529913381945525),(574,86749393237972749889527839),(576,15705358563),(577,16242229475),(578,16242262243),(579,9335169527061300076717),(582,206716307021912),(583,1121515067424448672),(584,76169447853639547732762748),(588,1135044003617456175),(592,16926990787607296603275286),(601,1621353597059530792),(605,96723215973969593341706272),(610,73450656103665879947215002),(611,73449401725068867697614982),(613,16979959953),(615,73449401725068868234485894),(616,7158178969948368552070),(617,940939006552453628516024803354),(624,792340264944765192415425789984),(627,139101174456495),(629,7158178974346951975050),(630,1925293),(631,1089977221018222706),(632,229254349013018),(633,129206374998186),(636,284752808613771781502900035606),(637,1418684465659994141),(638,8597218666330316988586),(642,213862125977646),(650,10552375365456609140758),(652,240186966941167111731060932625),(654,1012665177679264893948108488729),(655,1121515066753458342),(656,16644243545),(663,10201784459),(665,106114214789265),(666,16980091053),(667,13724936101522781667380),(668,16980582616),(675,16711999661),(679,1135043461982863572),(680,873795096478441611),(681,133052584837144),(682,1558314197057159242),(683,1135043461982617780),(686,873794546588336266),(690,139104932429854),(691,106664641814674),(696,842273747041968275),(702,136355885326525),(703,139103053521072),(709,14351864145614343323654),(710,4464580488031405129753),(711,14315123789751604543522),(712,37783396492984789082775574),(713,136896043466801),(714,15089887040847405711394),(715,3449143),(716,1589819052812451862),(717,3514655),(718,3547451),(719,1445753894462185570),(720,1098976172056436819),(721,139099764621342),(722,8707921674059747000488),(723,157785422118938),(726,3350805),(728,3449113),(729,3547417),(730,3416349),(731,309521584070535900715876286496),(734,1135041812513890473),(735,16711999683),(736,1540294300385599510),(737,9335142496663885963350),(738,15839289450),(739,14794739135668052885538),(740,139102986281117),(741,238046415151126),(742,369335855334293535),(743,9187505481585603715225),(744,15704318048),(745,16980426947),(746,8670811985642222116950),(747,139104932946151),(748,86444911419898189041623068),(749,1292601818035249181),(750,15705358510),(751,3186995),(752,4243147501551309021206),(753,873801694353678509),(754,36272091640008663909163026),(755,792352656692724705340707766304),(756,12618117929806504124441),(757,8929264587446374752342),(759,3547447),(760,73148350834757729357037654),(761,3383611),(762,3416379),(763,1253521),(764,139104931725359),(766,71032915320541449658163286),(767,2515266397298923014271456770277404),(768,653069229331259447),(769,873804443132747949),(774,3547457),(775,1117025756548620371),(776,9150688575525322817748),(777,222108463185966),(778,14647165200672710262850),(779,3187015),(780,14942313105852063088706),(781,3514711),(782,1540294300385599558),(783,869298644482064470),(784,3318087),(785,1058470169729679498),(786,32040223946946570214768650),(787,106115422748829),(788,9187518986886457974957),(789,626472924513779037803952832706),(790,73449401725068867697033244),(791,8486322025807343861928),(792,14161469587),(794,34760196396650438494257174),(796,26296202859679909463449626),(798,129208052695155),(799,3383643),(800,75264118791200904521834582),(802,3514715),(805,80273610948709),(809,846779545692635291),(810,4243147501551309021209),(812,80273610948638),(813,1035908187906162790),(814,842269349062525014),(815,3481959),(816,1139539913509134511),(817,1035930730377863254),(819,1139540460647653546),(820,3416427),(821,475423985822609508949667004445),(822,1035927981598793814),(823,1878069771875745878),(824,1089951383434608754),(825,702641815480746012),(826,1116972981198831736),(827,1053922586415644778),(828,3579060201952221806617),(829,9150639008432972570679),(830,3416435),(831,3449203),(836,69521573398432943105310806),(840,36574286124867380446691360),(844,1414199006430904349),(845,1099011912359174291),(847,100616656593031),(848,10551929455767185514521),(851,136904701575337),(856,11806208973589243494429),(859,129757942718631),(875,684627416971264024),(893,1053937981860438171),(910,4464634531228745654297),(926,819754099772031030),(929,819735405792378934),(931,837749804301860922),(933,864771402066083904),(935,1896081970556502072),(936,10551929453568162258973),(937,95667377799306),(939,98967590600790),(941,80273610948704),(942,138554170474700),(953,1135006073687965820),(961,139104932790453),(963,1139547609687883957),(964,130307765838012),(966,2066283061724913590297),(1009,134156727894228),(1056,3383583),(1057,2629919),(1059,1288061931168718870),(1060,86447346525242053827764246),(1064,3449209),(1065,3088705),(1067,36574286156377732283760672),(1068,102261024088091),(1069,133606435258599),(1070,8707408186728694349856),(1072,2892063),(1073,194065950040086),(1074,3088695),(1075,12953452577),(1076,3547423),(1077,133603213631638),(1078,100617059246215),(1080,10551929455768729026591),(1081,86441775162645191313514527),(1082,1139547061072363626),(1084,12282380311),(1085,15839617219),(1086,157234122457119),(1087,1288082824104468511),(1089,8965991420966902775942),(1092,1896143544348737592),(1093,1288082823433150489),(1094,139104596893867),(1095,1292629858467938364),(1097,230899589570582),(1098,16980467944),(1099,1044962122311065775),(1100,16980467938),(1101,176473763995670),(1102,2398346971950310744086),(1103,3121505),(1104,1139513522008596634),(1105,80273610948694),(1106,98967925956694),(1107,3514721),(1108,2892097),(1110,12953395360),(1114,106115422724249),(1115,3579082729849386254368),(1117,2580767),(1119,4612208481068501950493),(1120,1134987379708313724),(1121,9298028310144358809756),(1123,3383607),(1128,16980418780),(1129,3449175),(1130,2810143),(1131,26599578080260235488083990),(1132,3383639),(1133,3088727),(1137,1116998272918667321),(1138,1040432131183337622),(1139,136351656386614),(1140,2892119),(1141,3416445),(1142,1116998272918749241),(1143,7121294490094010843182),(1144,3579082729846030458909),(1145,14315123807345938333762),(1146,16980418748),(1147,1621353595046060072),(1148,7158183480145334345862),(1150,139104933011672),(1151,106115422896301),(1152,103366643826827),(1155,1058448728581857446),(1156,129758144192687),(1157,12953551023),(1159,55310754594347283441254431),(1160,1094504467595583658),(1161,3416411),(1162,2842967),(1164,1135044010932404326),(1166,1135013220848730158),(1167,136904834859094),(1168,15503581353),(1169,12886425686),(1170,139101174341792),(1172,3247018808625517027353),(1174,127558852468911),(1178,8929061886975671803965),(1179,96217066422302),(1180,15503745190),(1181,1094478076094660755),(1183,783706608773414958),(1185,85768349671451),(1186,138555110088899),(1188,1035913683047768091),(1189,869297544702107818),(1190,2040037),(1192,14564270256),(1193,1139544311153000629),(1194,15704899680),(1195,16912711773),(1196,15772131501),(1199,11806208971939372072977),(1200,873798944836411558),(1201,3383667),(1204,103366643761203),(1205,1135037413930401964),(1207,873798944836411561),(1209,10552375365458353979423),(1210,6752197464743073595478),(1211,13872496542762679066649),(1212,1135043453391888414),(1213,136904701296694),(1216,1135013221453078684),(1217,1035928531555958952),(1218,6863008486290155315225),(1220,15772434571),(1221,96718529974000387191210001),(1222,1589837195895308344),(1223,139103993348266),(1224,139102985822269),(1225,139104597401820),(1226,864757652734271518),(1227,1116999922856960055),(1229,139104060407989),(1230,11585073225236054728730),(1231,139104126099486),(1232,15839584457),(1233,12215263399),(1234,138548934877277),(1235,1558298802887548957),(1236,1693481561116835896),(1237,1693450225035444280),(1238,1139544860908855483),(1240,1117022465396867272),(1241,13872496542762007986201),(1242,102815746965555),(1244,1094477526070542490),(1245,1139544312226742453),(1247,10551929453568162258970),(1250,10551929440923711389721),(1251,1094498968359362743),(1253,3394534208372723671062),(1257,1292566082363932698),(1259,11806479192865420607517),(1261,16711999664),(1262,29319698144468883111936022),(1264,247614305056154502556540813318),(1265,860209),(1267,113650833504966254321205273),(1269,134702725243050),(1270,29319698112917294823981078),(1271,10551803340134145040406),(1272,810743601982406702),(1273,1558314197057093658),(1274,3579082729849385910298),(1275,16980467761),(1279,16711876725),(1281,26599578080272879938953242),(1282,12953321617),(1283,136904701354157),(1284,16926990841650492131721238),(1285,2515308503280075497729613917339700),(1286,12987052816778924843040),(1288,188568391901206),(1289,3247018815222586794006),(1292,127008761110697),(1293,1139547611231781084),(1294,15839617067),(1297,1121529911972389045),(1298,16711999714),(1300,139103992946857),(1302,1135041812513890484),(1303,1135044011537268916),(1304,16712106073),(1307,11437373169657520209951),(1308,136904768463029),(1309,12953452605),(1311,869297544366366874),(1312,15839133801),(1313,9335147005214604058805),(1315,16712040679),(1317,102816283967515),(1318,12282380423),(1319,139103993389225),(1320,126039482614154373628395546),(1323,1139540462862344379),(1326,36574249208858482286215193),(1328,15435743279),(1329,114860719424487788795879453),(1330,15772025005),(1331,1139544860908806301),(1332,12618009843415447429145),(1333,7158129430352400441490),(1335,13318999627365622546498),(1336,4464503924087350042641),(1337,849303339624973870246088081440),(1340,916178996508921049908308009042),(1341,10588976082247068418073),(1345,1558314196050108445),(1347,1099011915513651378),(1350,1139544860908757149),(1353,113652309244507546731610184),(1354,9335079443521531822237),(1356,14020647011082119643196),(1359,1103484725190959258),(1361,190229672329242),(1365,15570837649),(1366,623996742166823858302160109778),(1367,931043344219167655751412547668),(1370,6973711533054597242934),(1372,37783211944482009621430304),(1375,1089975025887764626),(1376,8929066404873044705419),(1377,29319845686869884500394006),(1378,37782510927659966658904096),(1379,1396214294534086678),(1380,129758144094347),(1381,846779546028187787),(1382,1058449279075721355),(1384,138554170466505),(1385,869291495575978128),(1387,3394570222326268510230),(1388,139104597278925),(1389,15772434637),(1392,9187505488733100589209),(1393,139102986395821),(1394,16711999704),(1395,16711876809),(1396,11806479192865622130720),(1397,11806479192865622065184),(1398,139104932921525),(1400,1139547609687875765),(1402,8929070911221921120426),(1403,842273746773524627),(1404,136903694917813),(1405,842273747780214938),(1407,1139539913106366621),(1408,16711876777),(1411,136905506881717),(1412,37783211921949166198521888),(1415,1058448728716075162),(1417,1094478076094898330),(1418,1121529911972421813),(1419,139104597016749),(1421,1105966),(1426,138544975421470),(1430,15237406969485557424159),(1431,134702725243034),(1436,1288077325875019807),(1437,14020088505352482938909),(1438,106115489833105),(1440,1950091076392181782),(1443,9335110972568355045570),(1444,1094503917571219669),(1445,15772115117),(1446,129757875806377),(1447,15503999177),(1448,14564352146),(1449,414376247842562074),(1450,4464548965583463874585),(1451,11806479223652350337056),(1452,117269494144196338226946082),(1455,102816485294234),(1456,133605831155925),(1459,15772262575),(1460,1044962122311000233),(1461,1585388571379564576),(1462,3247018815225405685786),(1463,1094478076094881962),(1464,106115020095645),(1466,1049465169229701254),(1467,1121529913046163637),(1468,1040428282691272873),(1469,103366643761299),(1470,15839240365),(1471,1896078670947868694),(1473,157232310509597),(1474,1441255788969852960),(1476,16980467885),(1477,1103514961828012178),(1478,69823804556050088738611222),(1480,1135043453593067613),(1481,15839125677),(1483,873796744135131270),(1486,127005875363990),(1487,1040455770951762054),(1489,4611978784841914384415),(1490,1876088),(1491,11437499272096421175334),(1492,12953542829),(1496,136904701657254),(1498,16712040649),(1502,12617969311018801094687),(1503,12886081569),(1507,8929021365024385925136),(1509,76473745632148873874522269),(1510,837768498281513018),(1511,8412526042313250930856),(1512,98967590600734),(1513,37782510927672061018243103),(1515,138553901154351),(1516,7158183480145401471146),(1517,7158183480145401471149),(1518,56826413414915840278855710),(1519,76473487157030168680571050),(1520,9335169527061367193780),(1521,864790096045736000),(1523,102816283992218),(1524,133606435250342),(1525,1094503917638443174),(1526,14832787602),(1527,16979976365),(1528,1139539913509134509),(1529,1139539913509036205),(1530,102265051127866),(1531,819740900598718518),(1532,139103993397424),(1533,1135007168165814326),(1534,1139547611231781052),(1536,106115422920864),(1538,129207784399023),(1541,614056042845067048750173052960),(1542,62679277158430),(1543,14564352155),(1545,129207784300717),(1548,128655344107691),(1551,16712106153),(1552,1585335794821431328),(1554,139101174456489),(1555,139104597401788),(1556,1094503917571219657),(1559,1933361),(1560,9298276039463032750258),(1562,139104060145757),(1564,9150404799260976144438),(1566,10201538649),(1567,136349643120727),(1569,106114617516192),(1571,1089954680358510679),(1572,139101174358189),(1573,96768768655499),(1574,7121253957703338098718),(1576,12685017261),(1580,129208119345182),(1582,16711549097),(1583,15570501721),(1585,7121294495597609738408),(1586,76473598022154291630325941),(1587,14564303000),(1589,139101174407344),(1590,8744810635517526139046),(1593,1876144),(1594,12685009069),(1595,12282282119),(1597,100617462005907),(1598,1121523862846480534),(1600,1116991675178483832),(1601,1540294300922478614),(1602,1540364119910842390),(1604,1134973634403524694),(1605,1135040155125456982),(1607,16979984557),(1608,85772310077578),(1609,1053944579198673062),(1610,10201784466),(1611,96218073235608),(1613,68915893012529460567990440),(1618,1139539913106530491),(1619,12953551017),(1620,1058473471016042667),(1621,16980467888),(1626,124806650757288),(1627,8412557571359201657000),(1629,106115422871725),(1630,9150404784419448447030),(1632,106115489980585),(1633,12618090908758831259673),(1634,8670843516337842946223),(1640,102815746965565),(1643,1094478076094898346),(1644,136904701386927),(1646,102816619511955),(1647,133603213631623),(1648,8412557571358731862166),(1651,8929278100993700389035),(1653,1499271),(1655,106115557187614),(1657,127005875388591),(1658,8523422685585472848022),(1659,309521584070576447957808676896),(1660,1135044011536842921),(1661,15503589545),(1662,15503728809),(1663,127001244287006),(1665,11437499272096421175318),(1666,1139513522210095258),(1668,810742502202212376),(1670,16980582593),(1671,15705358383),(1672,139104933011688),(1675,1139544861982597307),(1676,69519950035413760782459014),(1678,100065758928919),(1680,98967590600800),(1681,10469466139),(1682,837755296490446875),(1684,102264782405655),(1687,1035926881885814886),(1696,16980467882),(1700,1099011913835569335),(1701,15435825199),(1706,2398346971950310744090),(1707,1445687918126686230),(1708,1666395641519726642),(1712,837770148085809267),(1713,127008761045127),(1714,127008761110703),(1715,846779546430816403),(1716,1139514622124294230),(1718,16712106215),(1719,106115020071065),(1720,1139539913844588713),(1722,136904701247574),(1725,98967926202454),(1729,100617126535303),(1731,9002857884217955819673),(1733,1445703312832987167),(1734,4611951758295341195293),(1736,130304678666394),(1737,127008828162215),(1740,13490323625),(1741,1425511),(1742,105564861636764),(1744,16711491729),(1751,1425515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2e3318c5d0c5d 0x201c2f580230d12 0x187c1ae45f18be2 0x201c34580228d13) (w 0x201c32088090a5a 0x20242f585f10a5a 0x170e40280230b86 0x238c1ab859f0ba9)) (q (w 0x57c11882490f8e 0x2c222cfc02308f6 0x1f1c471870908ba 0x2f64180861f00d2) (w 0x1f6c4048c8b0b3e 0x201c0c4880502be 0x120c2fe89eb1ada 0x8c2e1848503da))) (q (q (w 0x167c27486668b3f 0x121424185fd03da 0x215a2cfc0230b86 0x12122e1c2310962) (w 0x170c28445eb9a82 0x201c47185c38a1a 0x1f1c0af87570a92 0x17c627485830a56)) (q (w 0x17f62428a4f0905 0x8c3ab83290be1 0x17ac0f385fd0be3 0x58a2f5c4850046) (w 0x96468281190006 0xd7c5f08289053e 0x34341928a571a2e 0x167c01184e90bd6)))) (q (q (q (w 0xb4c34845eb890a 0x1fec00186e50a42 0x1fec22a880702be 0x1e6452388071916) (w 0x17ac40484830b3e 0x1a0c43482188c83 0x9744038c8b0a2e 0xbe44f58d6d01e2)) (q (w 0x20140af84db05fa 0x17ac242848308f6 0x1d5a10cc6410046 0x2bd40f384db169a) (w 0x8c24284830432 0x1a9443481508433 0x13944038c8b0aea 0xc8c5a682b10e12))) (q (q (w 0x864180861f063e 0x202424184850046 0x322c22c41518bd6 0x866404815f059a) (w 0x1a94306859306a9 0x11543fd42b182be 0x86440382b10af2 0x2024241849709ca)) (q (w 0x2b9210cc3010f8e 0xac64038d6d145a 0xac41668c8b0b85 0x1f1c241815f0432) (w 0x170c26d8af48433 0x12140af82cd1916 0x17ac0a882190f8e 0x17ac15880230f32))))) (q (q (q (q (w 0x35d424142198906 0x8640c6818904b6 0x1822158c1510b3e 0x262c28784599112) (w 0xac440388e31916 0x1e640af86bf04b6 0x1f1c2f5859f0efe 0x8640c6818902a2)) (q (w 0x157c337868e8563 0x1582320c4b10aeb 0xd5c3048851187a 0x17dc320850f0462) (w 0x238c64585c309ca 0x17ac404815f100e 0x17ae15881510f8e 0x18144b189690a2d))) (q (q (w 0x57c30083568a2f 0x6f428b46018f32 0x201452384db0c02 0x1f1c011848508f6) (w 0x12d451c82b102a2 0x164c10c84830bd6 0x54624184970bd6 0x1dfc28188010952)) (q (w 0x35a42c141bd8b3e 0x57c2e1852b1916 0xac627484348433 0x322c2ba45178efe) (w 0x86427285171012 0x167c01187c711c6 0x12d440384b90962 0x12e43444219837a)))) (q (q (q (w 0x13722bac023037a 0x6f410c85750a0e 0x167c3bf843502a2 0x5462cf877f14c2) (w 0x6f60118c250ead 0x26b4293869b17d9 0x6f413885430433 0x8c0a8832502d2)) (q (w 0x9c45f68526837b 0x19745ec45758d36 0x161434d85751af6 0x36641c645938fb6) (w 0x35ec2a087ff09ea 0x35ec28687db0a86 0x5442c985430eae 0xbc420045938046))) (q (q (w 0x130c27e8481071a 0x1ffc3ed850f19f6 0x8c1948d7b02a2 0x35ec2bf899315b2) (w 0xd4a200c0230652 0x201c471850b08b2 0x1004295853b0af6 0xc0419487571af6)) (q (w 0x5440af80230b26 0x170a200c1bd0f8e 0x238c28b845982be 0x544295853b100e) (w 0x130e20081bd0f8e 0xac63bf82b10b05 0x1b92285cc1f100d 0x113c3fd800316aa)))))) (q (q (q (q (q (w 0x264c21a45178602 0x1f1c158877f0a2e 0x1d5c261850b037a 0x1bec17c42b18802) (w 0x9c419485f11a0a 0x8c0a882b10312 0x1162158c401037a 0x2ff4295880711c6)) (q (w 0xac419684f7162e 0x6f43e3802302a2 0xac625c8a60837b 0x14044008a871005) (w 0xbc41f944018a06 0x140c400847f0a4a 0xac403485011006 0xfce01181bd02a2))) (q (q (w 0x8c1f982b10c3d 0xbc424085248563 0x12e427e81ed07e7 0x54417188ef0c3e) (w 0x10d601182b10352 0x116626484b90691 0x130e2bc84cd0895 0x23ac4ab872b01ea)) (q (w 0x202430286070c7e 0xfcc317450b8e12 0xd5447182311ada 0x1164034850b06a6) (w 0x6f40a8815f0992 0x8c15881a90602 0x24221f9c4350f8e 0x200c0f6862f0a0e)))) (q (q (q (w 0x8c15881a907e6 0x104094834688b3 0x544034845908fe 0x8c15881a9037a) (w 0x1061f98803086a 0x10412281cf045d 0x6a41f9880303da 0x1c22020c0230562)) (q (w 0x201c30f80690cd6 0x8c400891f0972 0x14ac25881bd1012 0xac628180698082) (w 0x1d5c24084c11861 0x13f40f081ed05e2 0x54415881a91af6 0x1041518023037a))) (q (q (w 0xd74020c069092e 0xac6200815080d3 0x18342fb898b0d7d 0x1e640af855f0d2e) (w 0x99a1f9c7c70962 0x884250878d011a 0x2d5c25d8b590bbe 0x1d543fe8d1d1136)) (q (w 0x1444171879902be 0x8c0de880902a2 0x1b9447187c7100e 0x11fc18d408d8e56) (w 0x140c28088011006 0xac413887570803 0x54404683f30a56 0x23647188070046))))) (q (q (q (q (w 0x210430289d70c59 0x1314078872b025e 0x1f1c471808d0352 0x1ffc0af87db00d2) (w 0x8c0de880902a2 0x19b45ec40698082 0x12e402080230fb6 0x12e4400830b00d2)) (q (w 0x140c48f406980d2 0x12045bb42b180d2 0x6a42f18cc50eae 0x1a426084b50562) (w 0x10401181510fb6 0xbe40f6848080d3 0x35ec1388b770563 0x54425a891f0616))) (q (q (w 0xc2e03480410046 0x140c400847f00c1 0x93c3ab827101ca 0x8c0a8821d011a) (w 0xc2c03481d10082 0x1fec22a8448811b 0x14ac31f852707aa 0x238c1ab85c30c0a)) (q (w 0x92413880f10f8e 0x2340d48d7b098a 0x744283830b100e 0x57c02080690462) (w 0x6f440481510ffe 0x89c25640418046 0x35ec138804105f2 0xd52034c02302a2)))) (q (q (q (w 0x1a418083270a16 0x57c030847f1006 0x8c11881bd02a2 0x1a612487c71af6) (w 0x142c40182710ba9 0x8c4180835502a2 0xc9c0af81bd0f8e 0x2361248d7b0046)) (q (w 0x1a4046866305f1 0x8c0a88d7b04e2 0x8c280877e8047 0x216c40040699006) (w 0x140c034804102a2 0x143a011c0230efe 0x2f3a011c0230082 0xe62020c32b064e))) (q (q (w 0x3145de8d030ab6 0x19fc46986470bde 0x2872034c3db0c86 0xc3c59d82ed09ca) (w 0x181434689e6811b 0x6f615687a882a3 0x23ca185c9e1081d 0x1ac21f9c3cf07a2)) (q (w 0x15427544358276 0x1efc16687aa8893 0x13ae07a871288b3 0x1132015c02b0f91) (w 0x2d1c29c450b8bb6 0x20ec5708ae48a2f 0x208c16582cd0de2 0x7bc271455b8fe2))))))) (q (q (q (q (q (q (w 0x120c4c7833e83df 0x164e5148caa8aff 0x167e2c289eb15e9 0x29a22eac0c912e9) (w 0x105459c45db91b2 0x90406745eb818a 0x13fc27485c48be3 0x1df22e2c65b080e)) (q (w 0x196c2038503180a 0x5d40bb82bb1272 0x504015417584ea 0xae1e186e70e5a) (w 0x5d215dc5c10f8d 0xc065417599d6 0x18060ee88168787 0xf0a30fcb250e59))) (q (q (w 0x5d4004827500de 0x36445be82fc82eb 0x33e406781e500aa 0x9dc0378003070a) (w 0x33e4067405584d2 0x1fea0f2c26904ee 0x329c06743858caa 0x2ea4134832511ea)) (q (w 0x348414389f08787 0x9a41ae8ca70492 0x29743fd462d9752 0x204c40a89571286) (w 0xa1c373872d0c83 0x6a419183c304ee 0x103463146478006 0x18b417886470492)))) (q (q (q (w 0x137e0f684de85e3 0xbc42ac8ba503c9 0x3720f2cba90786 0x612178c3b50342) (w 0x9540f882af0b7e 0x3740da894b063e 0x6d62ac8ba505e2 0x15a429e89510879)) (q (w 0x73c0e58a2f0ada 0xafc52681b50312 0x2e9447f82f10006 0x6d60f282bd0ab2) (w 0xabc3ad8287127d 0x6d419282559202 0x23fc15f8a4d05e2 0x7942ac82bd174a))) (q (q (w 0x293412a82be836b 0xa1c6a5425583ca 0xc7c06e81a70352 0xaf447f82f104aa) (w 0x89c1a5425583ca 0x62c04b8cdd079a 0xbfc1248550844f 0xaf4113817103d6)) (q (w 0x23fc3f28a4d057e 0x33cc24a84931a2e 0x95440682870f0a 0x31ca0b8c1b503ca) (w 0x90c4b741b58492 0x258443d81f683cb 0x90c0d08c4b045e 0x7ac1c480dc83d7))))) (q (q (q (q (w 0x242c19b83390666 0xbdc4b0422782e2 0x37412181a10722 0x124c19b857b0666) (w 0x31dc037805084ab 0x24e42e242f198f6 0x31ec178800f002a 0x124c06e8c6b0456)) (q (w 0x5c411382551982 0x1a8439c42279892 0xbc623a865710d2 0x2dc462183611901) (w 0x201c29082f0866f 0xcdc09a815d0de6 0x20fc0b887bf08aa 0xf5c31242f1844e))) (q (q (w 0x19427f839b079e 0x20c456189cb08c6 0x33cc02388070162 0x58c12e81d5057e) (w 0x11543fa882504fa 0x20fc178871701ee 0x4d40b887bf044e 0x17920eac7390d9a)) (q (w 0x2ae404783ed0a26 0x1484187845505e6 0x4d40ea8161049a 0x20fc17887170552) (w 0x7560b887bf044e 0x201a19bc87908c5 0xd7c46183b30c1e 0x93412e833707aa)))) (q (q (q (w 0x1efc41f84550e72 0x4f439c424d82e2 0xbc438b81d5049a 0x4d41a841d5844e) (w 0xe444a28960849b 0x372178c2430342 0x18920dac2f1036a 0x13fc1cd83b707d2)) (q (w 0x2b0c4e5846300ca 0xafc67980b11002 0x1c2402382c504ba 0x348c451872b0ffa) (w 0x9b434c8714858b 0xc3c52842f184ba 0x2c409686f70e6e 0x21a42ce82f1057e))) (q (q (w 0x27d432b864f07b6 0x348c162842108ea 0xbc613682be858b 0x1941ed80b1107a) (w 0x1cec38c880913ea 0x40c69182c506b6 0x89c0ea8d6f10da 0x21a4350873a858b)) (q (w 0x7a440484750cae 0x10c415f43378dea 0x21a442380b10713 0x1cac1dac4750cae) (w 0xede16281d5187a 0x298c1ea83b30e6d 0x348c37b89f50146 0x193431f86570b3a)))))) (q (q (q (q (q (w 0x28e23a864f11d6 0x28c1e1c3311215 0xcdc1db8421076a 0x75412681b5058a) (w 0x28e0b881a9044e 0x255c198891d06b9 0x89c0da80a308aa 0x6d2051c1710352)) (q (w 0x5c40d482270786 0xafc058851483ab 0x1ec2162c17104da 0x2a0c16287bd07b6) (w 0x21a40da81d50e02 0x11d4326863f0cae 0x93405187c108aa 0x1c8c0b881a9044e))) (q (q (w 0x28c1d781710146 0x85c1ae40a382e2 0x28c0dac23d0a1a 0x75610e80a38352) (w 0x2a0a113c5d1101d 0xa8c40b870b0b42 0x10c44858c6b0662 0x79469087fb0492)) (q (w 0x16e448981b50fbe 0x4d439680b1108e 0xd341c481710f66 0x6d43ef81e51a42) (w 0x118a0eac1d5049b 0x325a162c3db08aa 0xe240ea856b01c6 0x9241ae82a30662)))) (q (q (q (w 0x372071c21d06a2 0xcde07181b5129a 0x934621821d0146 0x640ae80ca8147) (w 0x9541a28d830582 0x90c0d081eb03ca 0x28c0ea83371982 0x28e0b881b501c6)) (q (w 0x38e05182870351 0x6d609a8533033d 0x20446a581db04a5 0x28c0d48d210a02) (w 0x29944aa417182e2 0xa1c0518171049e 0x25520b8c0a30352 0x28c0d482870146))) (q (q (w 0xaf4253861083ab 0x150c14f854d0906 0xccc6868899184e 0x62411141db82e2) (w 0x83c3c484dc83cb 0x7946b685690906 0x14841c241e58312 0xc373835f026a)) (q (w 0xcc432041eb8146 0xc373881303d6 0x38c06681e50e5a 0x7540ed80a302e2) (w 0x9b4543898283b7 0x28c07180cd03b6 0x28e0ea81710312 0x4d4071ca05033d))))) (q (q (q (q (w 0xa6199802882e3 0x104a0eac53f1ad9 0x5d416041db8176 0x15c410682ae82eb) (w 0x5dc1b789c683cb 0x335c15781eb82e6 0x1f544d986de841f 0x2104428860506a6)) (q (w 0x6345ef42238b76 0x5d60ba82bc849b 0x84202cc059041d 0xf54596420f8926) (w 0x1c9409c86b88423 0x171209cc14f0e06 0x62c2e7414f801e 0x94e2df86288317))) (q (q (w 0x24212ac4411361 0x12240e140918b26 0x5600a814e8387 0x12020a7c2371aa9) (w 0x29cc2084237897a 0x8661928218850f 0x32d219bc4210d21 0x1c821a2c32d0652)) (q (w 0x22a45064351932a 0xe16392872d06a6 0x17fa1c4c3450b09 0x6ee14582010376) (w 0x254a100c52b1359 0x23d4060428b8666 0xa542e340c1864a 0xe3c3734235846a)))) (q (q (q (w 0x1094067438f829a 0xede4c68c20876b 0xf0e184847d10fd 0x20fc37a89770f51) (w 0x58402243e9902e 0xd82022c0eb01d2 0x1adc25543ed82ba 0xcbc26344138972)) (q (w 0x4044e9887c884b 0x11f60f1862e8863 0x67a249c87d12e5 0xd4439c44ab8006) (w 0x116622c879086a3 0x12aa202c4050aad 0xd8609a807f06c2 0x12ae07e82171435))) (q (q (w 0x143428784db09f9 0x9141b8896e8aa3 0x14340e885088aaf 0x14fc2a1883e8ae3) (w 0x16860788aa28b27 0x1bd22e2c5431519 0x9142f8415182a2 0x67c6b781c68b8f)) (q (w 0x8ae1158d928b9f 0x33cc2e8c0c70acd 0x83c27145e5973a 0x264c3eb44dd89ba) (w 0x1422f8c44f08aa 0x1cca2ffc10310da 0x8a307c7a1018a 0x2efa308c9230146)))))))) (q (q (q (q (q (q (q (w 0x3172312c1351886 0x8142c74629848a 0xd4c0e08579052a 0x98c378462d86aa) (w 0xe6e1cd83f484c7 0x165405282030225 0x2961bd840b0b56 0x44e1978cdf099d)) (q (w 0x1c72101c24512dd 0xb342e143f587b6 0x190615781ae8b87 0x3492323c65305f9) (w 0x23542f446538202 0x4cc09d83108cbb 0x28ec4ce41338926 0x124e2dc85f50623))) (q (q (w 0x17d44ce89910731 0x69c0ba46638cfa 0x17665c185d88ccf 0x29c1c986170b51) (w 0x3641f7828d0072 0x16ec04785b101ae 0xe6214813114e2 0x16ec01085b101b1)) (q (w 0x2d43c681310072 0x11d2010c2d30852 0xd541a984770736 0x21042da86050c9a) (w 0x138a01cc3070b72 0x179c047c1ed06e2 0x5be233816e851b 0x222a1f7c62f0005)))) (q (q (q (w 0x2c6a233c65710d2 0x220c587447780b6 0x19b618f8b6e8cd7 0x1182315c53b0c55) (w 0xe32034c3db00d2 0x11da337cb491852 0x11de051874b0146 0x1bba33fc0a300b5)) (q (w 0x7fe401873503fe 0x103a341c8d10769 0x28c5df46898842 0x6ac0d885dc8d17) (w 0x31da017c02f0582 0xc6c0d2468f8362 0x25340ba8cdf0906 0x1ccc32a86ec8637))) (q (q (w 0x14842818801105e 0xc347831b19be 0x1a2c01780710352 0x1bcc6618738805f) (w 0xba18dc8071076 0x355c574402f80d6 0x1cec09089c480d7 0x2e8c39941218dea)) (q (w 0xf8c04d886a8d17 0x312a347c277138e 0x7dc287800916ea 0x92462e862f041a) (w 0x26fc37b46939216 0x13e61ed84f88d43 0x2ec2354c8a915d1 0x203a355c25f196a))))) (q (q (q (q (w 0x9b41f141238246 0xd661ac8c9a8d5b 0x1abe1068a0709f9 0x1ace63983591215) (w 0x1ade2b78957111d 0x33bc35b85d90045 0x4d40ae890b0602 0x242a2ecc0a306c6)) (q (w 0x10cc1db46b78646 0x176435b8162876f 0x312a2ecc36300da 0x8340fb834b039e) (w 0x135c27844fd89fa 0x242a218c4310b72 0x10c443e44f198a2 0x255c180872d1022))) (q (q (w 0x112218cd230ade 0x145436e84170162 0x1c04391844d1842 0x11605187910f66) (w 0x27cc43e84d70e69 0x114691843105da 0x21a42ce863f114e 0x15e4352869d0d46)) (q (w 0x324c286803109ca 0x12dc1b181350602 0x2f3c19889570542 0x13f467e8c7309e2) (w 0x242c05185d90a1e 0x2468c40458ade 0x12d4357862f03ee 0x242c287804518ba)))) (q (q (q (w 0x20c2004c5d90146 0x11627f822f035a 0x1d4a0fbc06f0ce9 0x5f401640118022) (w 0x14cc1d8402d82c2 0x276c417416182fa 0x20ec3c5850304b2 0x58409a878d05a6)) (q (w 0x254008802d0de2 0x28c3d2809904de 0x20ba008c73704ba 0x165c15c81991ada) (w 0x28c3d2878b0b76 0x28c3c687a4805b 0xb40984161826a 0x20ec09a80b51716))) (q (q (w 0x1cdc1af816105a6 0x4455f87a504ba 0xd7a008c5530146 0xc8c59e402d864a) (w 0xb4c1db881282c3 0x13a425a883d1076 0x14042818835105e 0x12c439b8161026e)) (q (w 0x1e9455582590a1a 0xc0b186f10146 0x311c40241378f16 0x329441e8c2102c3) (w 0x20d43268a3f0232 0x204c44585011082 0x1e9409a81370e6e 0x4400186f10146)))))) (q (q (q (q (q (w 0x192008c6270f16 0x28c3d280b502c2 0x1c5439b88130de2 0x20d2008c0030022) (w 0x76438a41198a02 0xc4028c4700fa 0x1cdc40980a30f4a 0x1f401084ee826f)) (q (w 0x2014623867901f2 0x28c3d280030de2 0x1b2c0a385030202 0x443de8813026e) (w 0x29a008c78b0e6e 0x14c406c80db010a 0x16ac4eb81c3074a 0x8d416e83b70ac2))) (q (q (w 0x276c41e883b052a 0x1da411882331956 0x183424b878b1042 0x193c47586570b66) (w 0x55c23a865110a2 0x20f209bc0110fa6 0x2254272852b0ae6 0x20ec25a8a471ada)) (q (w 0x23ac09b835705ba 0x11d432b864f0c1a 0x4de00887d302ae 0x115441e82ad0121) (w 0x4644118137089e 0x140c41740918f16 0x1bc40b0878b0122 0x22542de825a8123)))) (q (q (q (w 0x12d42a38d6d15ca 0x5f641d813793b6 0x20d400887d305ba 0x1e2c281882f0a02) (w 0xfdc53788f68333 0x4dc41d85610ac6 0x182c42888a708ea 0x5840cc895f0c12)) (q (w 0x20843f783cf07a2 0x443e986f102ae 0x140441a80910d96 0x6663c58503105e) (w 0x55c16e84330a31 0x7661a7883c8387 0x20bc0cc81c302f9 0x1e2c2808503106a))) (q (q (w 0x1b2c00887d30de2 0xb8429b417d8122 0x18642d68687014e 0xfe404285610816) (w 0x11d406c80db1076 0xf3c1e88161026e 0xdc0bc88210fde 0x229c30485b110a2)) (q (w 0x20bc4af81190c16 0xb640ab86cb0a06 0x1e2c378809102fa 0x76201bc0110fa6) (w 0x11e441d84170a72 0x182c45380370386 0x1b2c0be82d912be 0x1f4c3c581570122))))) (q (q (q (q (w 0xc40986f10022 0xde1aa87d28023 0xada042c2490bb1 0x24841d8409185a6) (w 0xda06dc01103c2 0x76a01bc2310492 0x7b44f541198852 0xc2448587d2826f)) (q (w 0x16e42fa82ed0602 0x4bc39b41578022 0x5820abc15702c3 0x5e617685fb0b36) (w 0x161201bc0370021 0xec41c68a950a9a 0x13dc27a81cf096e 0x14342878c93067e))) (q (q (w 0x1fc441189351956 0x420bec3010022 0xc040be87d31216 0x20ec2e187a482fb) (w 0x14ac2a4829f19e6 0x441568589067e 0x2684114857e8333 0x1fc44118199152a)) (q (w 0x9041d882490fa6 0x5820ccc011048a 0x156c1ab86051082 0x121419f88970f4a) (w 0x66428384e909ea 0x8c412487d3126a 0x440bc830102fa 0x55e0ab883d05c6)))) (q (q (q (w 0x5860c381cf0751 0x31437885e50f49 0x5e600887f1016e 0x51c3e98bc706c5) (w 0x5f600881350292 0x1ef20ccc1010f79 0x3d408087150082 0x662020c0111046)) (q (w 0x3c4105821305fa 0x1045ed87bc8333 0x1fc40c381990202 0x9bc33841998022) (w 0xbec19f80db00e2 0x1bc3f88cc505fa 0x36c19f41c38022 0xcfa06dc01103da))) (q (q (w 0x36c5bc8483180a 0x440e18041064e 0x1ef407a871501e2 0x9cc67340418202) (w 0x1c543de832705fa 0x3c400880f50202 0x74425640db8082 0x36c1d881c38396)) (q (w 0x9ca06dc0410332 0x40438a87bd064e 0xcfc12283b101ea 0x3c40cc804101b6) (w 0x55c3de40418022 0x138c06dc1d703da 0x120c19f881302fa 0x420abc0410022))))))) (q (q (q (q (q (q (w 0x204c0be804101b6 0x8bc11584e281b7 0x36e0ab801101b6 0x114422983970591) (w 0x283446b89ed1842 0x143c41d84b10842 0x19340be87ef13b6 0x26fc2dd884110a2)) (q (w 0x12bc0d687a5018a 0x20140be80db090a 0x55c02080111026 0x1084572883a81b7) (w 0x234c02e417d882e 0x27b42dd839707e6 0x5e40be812d11ae 0x184c2828621100a))) (q (q (w 0x20843f784c91026 0x55c24b8041043a 0x1b2c12487d3028a 0x17606d80110496) (w 0x141c1808c351079 0x12a401b8c2108ea 0x4b442086050c9a 0x204c402817902fa)) (q (w 0x1f4c0a2805d090a 0x4412582490d96 0x1cdc06d81570082 0xde0ae8c428023) (w 0x952020c1ad15ed 0x159a02ec38109ea 0x33cc05187c504ea 0x1c941ed804c81b7)))) (q (q (q (w 0x13240d684af08f6 0x44679825d0f56 0x1f1c051877901b6 0x85448840db8146) (w 0xc640e8802717c6 0x28c3e68beb04da 0x1de406d8cf3035a 0x12146b240db8146)) (q (w 0x36e05180db0ef2 0x1bc3a5827919e5 0x36c051877900e2 0xc6413685c681b7) (w 0x3dc381414599e6 0x5860b0850e82af 0x5e620483ff0a4d 0x5d20bec3091531))) (q (q (w 0xc9c1574199835a 0x105c2b68c3e83a3 0x76e5f4801083b3 0x8ce228845311e5) (w 0x342211ac0ab0dcd 0x92e0b3807f16e2 0x205212ac3d90021 0x96e39c86cd028e)) (q (w 0x8662a182710431 0xd72139c4e71b35 0x1b1a14ac32504b2 0x24a2139c29504e6) (w 0x140c39988310042 0x9cc03a8163021a 0x148401681a9026a 0x139c05180231a1a))))) (q (q (q (q (w 0xb622782008043 0x6a401085030dd9 0x140c3d0402189ce 0x8405184e70352) (w 0x33f41da80e48043 0x193423a844f194a 0x55439081311082 0x139c19288f50d6a)) (q (w 0x8c61c802102d2 0xa5468680a30db6 0x28c05080a30f36 0xfd4016863480eb) (w 0x178436985a30e5a 0x1d405181690046 0x446868521026a 0x33f4060402d8432))) (q (q (w 0x2840108169005a 0x113c56b40218146 0x1b9c05d8c84805b 0xc94010835e80eb) (w 0x14a010c4e70006 0x14a40084053892a 0x396249812c8183 0x1c5a0aac44f0cc5)) (q (w 0x20fa079c73901e6 0x8660108201810a 0x9243ea8b8516f5 0x8c409788410c0a) (w 0x4f440a4273845e 0x3ac29042958e2e 0x6dc03e81cd082e 0x125c1398cdd0f4e)))) (q (q (q (w 0x9ce40388150016 0xef414981c10149 0x43c225835506a6 0x244c30287d50222) (w 0x16e442082190b6a 0x26fc211841f0832 0x20c447287a700fa 0x1db441287f304e6)) (q (w 0x27404b808301e2 0x201c39c82950126 0x205422b8b7b0602 0x1ce2041c1050e2e) (w 0x26d415c40978262 0x165c118822f032a 0x1ce42dd8083113a 0x1bc03880970cea))) (q (q (w 0xc0c3ea83010f4e 0x8c40228836813b 0x1ce4041889d079a 0x27403780710cea) (w 0xbf418083030faa 0x20c03881f6808b 0x9141174045808a 0x2960628806813b)) (q (w 0x39c379410f8f4e 0x166c04b8135027e 0x25405282b90bda 0x1fd417f825d172e) (w 0x65403686cd0e72 0x1c433a8083039a 0x2740d087a700de 0xa540528044812b)))))) (q (q (q (q (q (w 0x32043d3832b0e72 0x2dec17f8b5f04ea 0x1572041c0950106 0x1fd45af8c8100de) (w 0x43a04ec083012a 0xa5402280b119c2 0x209c1098c81064e 0x1fd40418a6b012a)) (q (w 0x1142b382f8808b 0x1ce43fa8083013a 0x1a6a041c1ed008b 0x25641f85930652) (w 0x1154610841f052d 0x139426c83ad012a 0x2484286847b07ce 0x19a4475864d095e))) (q (q (w 0x13fc2dc88411062 0x209c41287f3012e 0x8b411481e103ae 0x20544038511008a) (w 0x1bc038867504b6 0x256041883700da 0x2c40628af70f4d 0x8b439c8807012a)) (q (w 0x1bc0388675008a 0x13fc2578830812b 0x20dc04a8485045a 0x1aaa041c0450106) (w 0x2c0404ac54708e6 0x1f420b84210faa 0x100c28080db0f26 0x1f3438187250fa2)))) (q (q (q (w 0x1c0a04bc7c90f8e 0x13b45f1409d80fa 0x1f5420b8b071602 0x1f1c3c9809d0842) (w 0x106c06e409d8f92 0x10843ea8b071602 0x23c43e387cd082e 0x27402d81a900c6)) (q (w 0x1c9404b87c90e06 0x23ac261406380ae 0x8d436f409d9226 0x92c0a180e0814b) (w 0x4d40a6819f02ce 0x39e01e8bd081c3 0x43e5568545059d 0x42088c26d0021))) (q (q (w 0x14fc008413184e2 0x7de2a28010827f 0x4210cc5430021 0x148c00842298a4a) (w 0x96e29380108497 0x153a136c47f0021 0x220c00842718a22 0xa4e288848484e7)) (q (w 0x4214ac53b0021 0xf8400842978a82 0xa8628883e4853f 0x4213bc2770021) (w 0x9ec00842af8a7a 0x9e613c801084f7 0x4215cc5110905 0x216c00842f99446))))) (q (q (q (q (w 0xc0e3f1801085ff 0x42192cb070021 0x2ddc008433f96c2 0xeb62888ac0869f) (w 0x121a1d8c93b0021 0x1a6c00843b58a22 0xf366188010877b 0x42159c5110565)) (q (w 0x335c00843cf99be 0xf665fe801087a3 0x421f0c9450021 0x344400843e59a92) (w 0xfde58a801087e7 0x4207ec0fd0021 0x290c00843f991fa 0xf8e1f1801087ff))) (q (q (w 0x42214c51115e9 0x4a400840ad815a 0x2be05780108253 0xa020acc1590021) (w 0xb3c00842818a22 0x74e28881d2859f 0xb92021c5110085 0x81c00842e58a22)) (q (w 0x8e62888238840f 0x421c8c5110721 0x131c008442f885e 0x112e26780108863) (w 0x42226c4c50021 0x144412b4285850a 0x11ce4dc801084af 0x42077c0ef0021)))) (q (q (q (w 0x18400842f785ee 0x11fe288859e80c3 0x42200c4010021 0x15d400840818102) (w 0x121658980108907 0x17f21d9c3b30021 0x75400844878a22 0x11c6238801083ab)) (q (w 0x42249c511145d 0x7ac00841df83be 0x130e435801083d7 0x93202cc0590021) (w 0x12ac008424d8a22 0x109621280108957 0x42145c28b0021 0x44c00844c58b8a))) (q (q (w 0xf0e1e180108227 0x420b7c16f0021 0x19b400844c78c56 0x135e3568010899f) (w 0xc6a26cc66f0021 0x19ac008431b8a22 0x13b6347801089cf 0x420a2c1450021)) (q (w 0x144403a417982f2 0x13be4dd801080eb 0x4204ac0950021 0x25c00842f185e2) (w 0x18e0318010812f 0x2052008c10f0021 0x7a440b410f88ae 0xc3c26982ec83d3))))))))) (q (q (q (q (q (q (q (q (w 0x1a6207bc0f708ba 0x13d463242ed89f6 0x6460c885870b0a 0x108450688e90c39) (w 0x4f439a445d88ae 0xf6c32e44d38e26 0x78412644f1938a 0x843d444fb8e7a)) (q (w 0x144629a858689fb 0x140441b85c30fa1 0x6a44c78a950272 0x93c12080271342) (w 0x1254295850d04a2 0x4e614a84130432 0x171c10d811b0899 0xdf41428b9f08da))) (q (q (w 0xa5c09c80cf001e 0x104c06785110afa 0x30414a84950432 0x24942658bbe819f) (w 0x174c5e5411b826a 0x13dc0c785c90a8e 0x4e419e82b28273 0x86e5f785dc8273)) (q (w 0x33a039c9a100e5 0x160c154837106de 0x1cc27b833d0272 0x4e40b7818f0436) (w 0x1ce5c484f7067a 0x1ecc189807d0e45 0x33e15480230e02 0x4e61ed842105e5)))) (q (q (q (w 0x36ba087c10f0e2d 0x784317416f8482 0x178c0d4418f830e 0x1fa45f8832d1a1e) (w 0x63c1c1421b8f72 0x140c0d482411826 0x86e15c82a90436 0x13dc2818b930351)) (q (w 0x1814617835484a3 0x1f3c183899d0be6 0x13dc12889490e22 0x86c0b480730236) (w 0x94627b8a468437 0xc4e2af885306a5 0x86c12885350565 0x94616683128437))) (q (q (w 0x14d41ec40f381e6 0x25c28081fe8567 0x46c001811f0446 0x10b40b482410352) (w 0x11b410d83d90046 0x84c2c385830812 0xaa403984f7191e 0x25c0798156812f)) (q (w 0x5a408d85090962 0x84c039821b07b2 0x94204bc4f7191e 0x161c3df82131482) (w 0x3ce08d84f715c6 0x1eec128816f1481 0x94441b41578f7e 0x178c28484b11b5e))))) (q (q (q (q (w 0x160c204846d06fa 0x46c27b8157065a 0x55e04b80f300e6 0x11b414b8535184d) (w 0x1cc0798157085a 0x222079c0970436 0x160c204846d085a 0x1eac19685870bc6)) (q (w 0x1cc27b80f30f8a 0x13dc159809702d2 0x14d458b40898436 0x19ea044c0890a56) (w 0x90421681691b5e 0x160c204846d0a1a 0xc041ec80730b0e 0x25e10d84f70112))) (q (q (w 0x25546d78337106d 0x25c22782a90046 0x11b4216850d0482 0x160c1ec852b0812) (w 0x86c04483010b0e 0x22627b811b00e6 0x2efa04bc5cf177d 0x46e01580f38bee)) (q (w 0x6e3ad81470035 0x1cb20abcc4317a1 0xb9c28d414d829a 0x1354306896306a6) (w 0xde445b86570c9a 0x10841ed8a0d13ea 0x86e4ff839882df 0x205202dc05b01b5)))) (q (q (q (w 0x3342b542239722 0xd4a066c4170846 0x23c6624251859a 0x5f634e817c852f) (w 0xace00780190195 0xb9e20888db0ac5 0xc4e42381010b4d 0xf8a19ec09b1929)) (q (w 0xcf40648177172e 0x32604d836f0542 0x324297806f0005 0xa861ad883e8193) (w 0x1e219ec8490fa9 0x196203cc0c90136 0xc4c3c8401b8036 0x11041f68bce8137))) (q (q (w 0x1d9402783788193 0x11041c6437d8fd6 0x5e2208016871b 0x32009c4410025) (w 0x11045a3400d8882 0xf662208ae08733 0x2f3a204c4411529 0x110465b44138882)) (q (w 0x69622081a4885b 0xb0a24ac44119e9 0x11042d242c38882 0x1ee220807a8997) (w 0x3721f3c44107cd 0x110422640dd8882 0xee220803a889b 0x9a077c44101dd)))))) (q (q (q (q (q (w 0x110428b40278882 0x97e220825e89ab 0x131a22fc44108bd 0x110426c44c78882) (w 0xd66220835889b3 0x421d0c4410741 0x11040a240118882 0x2562208094828b)) (q (w 0x6da048c0bb0121 0x6de0518c5d13b6 0x143c1ac84b50d25 0xd340518c5d1216) (w 0x9841e644418492 0x8bc6c684a704ba 0x205c28787b30e16 0x5a465d8335041a))) (q (q (w 0x1cb4051879b031a 0x1104124834d026a 0x8a2106c2271216 0x8bc2538d8d04c2) (w 0xcc4151870b1832 0xd6469087b30536 0x1e6c40b850f19fa 0x9241a681350e5a)) (q (w 0x834113890b0146 0x2d340d18c6c8537 0xa6c19982891a42 0x9244858227041a) (w 0xc046c58250841b 0x28dc12e82fb0513 0xa8e03884308537 0x231c30283530602)))) (q (q (q (w 0x210c4f7429b8536 0x4ee09d80c5086a 0x6a46d785031819 0x36401a83aa85f7) (w 0x24b405086570b66 0x214436985630962 0x1c8201ac42b0ca2 0xd425b892d05a6)) (q (w 0x55a01ac6d30856 0x55e0ae83ed1ade 0x5763918cef1215 0x187a19ac11d17b9) (w 0x10921acc44f15e2 0xd9c2f543ab80e2 0x10d63ec843186d6 0x96407d80c90005))) (q (q (w 0x1aec38286e11ade 0x51c09e81430f86 0x32207dc4350292 0x2da201bc0371ade) (w 0x32625c8b791952 0xd5a07dc0fb0fb9 0x136209ec2cd13ee 0xa5a21ac26d15b6)) (q (w 0x3ec393444198c6 0xdac1b4855481f7 0x1aec0a387dc894f 0x1f64393843100da) (w 0x12e6281877a8863 0x3ee07d87e70862 0x10c61b583670d11 0x32d2280cdaf0fd5))))) (q (q (q (q (w 0x142620d84e3081a 0x106c284820307cd 0xf9e07d879506ca 0x3ba04acb010129) (w 0x1fdc38284c50b92 0x1426227845508ae 0x144625389150861 0x140228bc7f70fba)) (q (w 0x146607d8795028a 0xffc4c780271955 0x145c013c26d1432 0x2543f987d90a32) (w 0x10d21ffc0fb0f2a 0xffe28c83ff06ca 0x158c34282db0335 0x197c34684a5155e))) (q (q (w 0x1084218863711b2 0xddc000836d06ce 0x3ec3ca80a30f86 0xdac1b484468337) (w 0x28c426085090616 0x12c40cd87f3052a 0x1d343f0837506ce 0x1f9c1b980050002)) (q (w 0xc0a0cdc56f07fe 0x13fc3f5433f867e 0x5e423643778fce 0x16042c181110676) (w 0x13a412284cb0432 0x66c5f7837717f2 0x1f7410e87d907fe 0xbca0bcc0fb0f2a)))) (q (q (q (w 0x1c143d68a3102a6 0x10242ab834500ba 0xd9456c83030b06 0xffc05187c306d6) (w 0xe0407d87950fba 0x54e0bc84f5070e 0x5e40a9829500b9 0x4fc1f3405d87fe)) (q (w 0x54e3ee85110fe6 0x1fcc4698a310615 0x1f7425385110c86 0x1fdc27f87eb02a6) (w 0x1f841ba836700ba 0xdcc00280010e9a 0x12e41ff87e70fb2 0x1fca000c3ff0fce))) (q (q (w 0x103c218841715ca 0x161b583670fb2 0xafa02ec3070729 0x1fcc5188b0100a6) (w 0x1f641728431082e 0x415c87dd1826 0x140c3bd84ff0fd6 0x54e07d87950fce)) (q (w 0x97407d82bf0f29 0x54c319867d0a36 0x54e000836b06da 0x11543d686610fed) (w 0x2c43ec83130686 0x140c3f5877b02a6 0xdac1b4836709fe 0x28c3e187270292))))))) (q (q (q (q (q (q (w 0x1f9c3ee80fb0f2a 0x17320a9c0010572 0x1c9c0a4836b06d2 0x3ec3ca80a30f86) (w 0x54a0bcc7ad0fba 0x2b341e5419b8bae 0x2db419780f105cb 0x1fcc22e84210e0a)) (q (w 0xd941b483670336 0x1f0c393814906d6 0x1e5401787dd0146 0x40bc87d901f6) (w 0x129c48a800482f3 0x54c3ee81790fee 0x35920bcc21d0a02 0x186c002419b8526))) (q (q (w 0xdb412e851b0d02 0x54c3ee800106d6 0x172c31d80048003 0x52400088e50162) (w 0x1f7405187c30e4e 0x5e43bd80fb0f2a 0x10bc084400182a6 0xb2414a87d4800b)) (q (w 0xf5c22985f10fae 0x11d461083970936 0x235c15d89ed0822 0x234c32687c70846) (w 0x100c2dd884110a2 0x43e78101108e 0x54e1938d6681f7 0xf8a0bcc4bd0925)))) (q (q (q (w 0xf3c13b8105020e 0xd542248cd08607 0x210430282bd0582 0x7b41178231025e) (w 0x6b449c821d01b6 0x4be2a5838c81b7 0x7c40f381a502e5 0x7c60c3847c834b)) (q (w 0xb8c69189d30a29 0xc2e4e9812c845f 0x2d4414fc29f0719 0x28e41d9856b097e) (w 0x6d40154343827e 0x1ca423586e2836b 0xc0368624868b 0x18a400141b5836a))) (q (q (w 0x2c416080a086cb 0xc2e080830a86cf 0xd94103823707e5 0xbdc1b28c670732) (w 0x2ed2103c3f9052a 0xabc2b9843d09ca 0x193c4758c1f0a56 0xd9420b84551842)) (q (w 0x18a40d441b5836a 0xda640782378a06 0x25ac1578bb50879 0xdae25e84d90ad2) (w 0x61c0da87df06d2 0x6d61b2820718ce 0x1fe4633818706d5 0xd961b28207036a))))) (q (q (q (q (w 0x6d41b282371065 0x1b720dacb01040e 0x18345628357130a 0x15ca103cc210cae) (w 0x8de22a8c21113e 0x422984511415 0x35c1ce829906cb 0xfa423a84790ac6)) (q (w 0x34c414881703d2 0x52c35841e98ab2 0x131c27984808297 0xa542558471111a) (w 0x4410c82ce8533 0xc9c19580ee8023 0x13340ff42cf8896 0x195c43480f113e6))) (q (q (w 0x1c8a0ffc64d0c7e 0xf921b4cd290b96 0x14ac1b484850b42 0x15e42b983010612) (w 0x23ac326863f0cae 0x1e41f2436b8c9e 0xc042bb836d8a56 0x23ac0ff84850986)) (q (w 0x16c055836b0c9e 0x6a20ffc4550146 0x81418c82e9043e 0x2ba457582310382) (w 0x122c0ff83690612 0x2ac22a82a906d6 0x167430680a300b6 0x25429041c18cae)))) (q (q (q (w 0x2ac0e08475082e 0x25622a80a300b6 0x5d2055c1231001 0x2832091c56d039e) (w 0x21942b041c190c2 0x65c45d805c839f 0x27604e85b880bb 0x1920cbc1491745)) (q (w 0xa3c1b241ff816e 0x19342b084751842 0x16ec420839710a2 0x26fc50189ed0c72) (w 0xe741b24205818a 0x158c23a8c21051e 0x2104428864d0ac2 0x4b44f68a090b76))) (q (q (w 0xba60008614843f 0x186218cc00106f5 0x447943658002 0xdae000840a86d3) (w 0xde21b9c0010b15 0x416443758002 0x1de00080768593 0xe21bbc0010735)) (q (w 0x411940398002 0x6000816e8467 0x18420b7c30308e5 0x8ec308430385c6) (w 0x16e051805a8477 0x18420a6c38f0299 0xc41d443798802 0xdee2a884808063)))))) (q (q (q (q (q (w 0x4ca1c0c38f08dd 0x1d43fd41338ca6 0xe1e051869280eb 0xe3e0628415137d) (w 0xe161a883850e71 0x1bd43eb83610921 0x50c0a4812b0d9e 0x4ae40b873b028e)) (q (w 0xc9417c863116a1 0x106c0da87730293 0x234c30085c085f3 0x50460281210b76) (w 0x1bd439d82b90162 0x9ac0818cf3057e 0x202406e80a30fae 0x1bc67580508283))) (q (q (w 0x80c20d82f90282 0x166c44540518ff2 0x158428982b48283 0x24643ae426b859a) (w 0x7740588a1285f3 0x268c63e873b0256 0x70c65a83db0742 0x205c25484ad05fe)) (q (w 0x1fe448c854713b6 0x1e32095c49705f2 0x144c4fa41c38286 0xc6413380ff08a6) (w 0x16a42d585df06e6 0x7c04383fb014e 0x50c06c80d7074a 0x21044454087851e)))) (q (q (q (w 0x158c15b80870b5e 0x50434a85ed12ee 0x21e21980b50386 0x2d606981710055) (w 0x39a01bc249006d 0x4d41558d6f115a 0x34e5df817b033e 0x39e0b9822d1271)) (q (w 0x5dc073862303f1 0x5dc6b28dae81cf 0x3fe07381e70cee 0x230429688bf0cb1) (w 0x5dc2df88990fea 0x7ac33988a307b6 0x7d407380a30e96 0x3fc0b981771aca))) (q (q (w 0xf041db87de82e3 0x23046c383450dae 0x16fc44c87f504e2 0x12c40bb80a306fe) (w 0x64c0b88327017a 0x7d425781a7085a 0x5dc0f58d6501fe 0x12ba05ec0e702e6)) (q (w 0x2f40bb8b9f045a 0x39e14e80e8817b 0x3fe05e8d9b0cb5 0x92c1f0862900a5) (w 0x541b781770182 0x2f420381e302e6 0xf6c5a9405381fe 0x228c08080c188aa))))) (q (q (q (q (w 0x1d1c3ad806d01a6 0x5420388c103da 0x3fc0b98659017a 0x161c30f401580a6) (w 0x84c10a8053889e 0x2f440e581d2817b 0x113c029899b065e 0x1cb422b86f70c3e)) (q (w 0x84c17e4053817a 0x17ec18840bd8416 0xcec204819081a7 0x5e4333812681ff) (w 0x8fc11e8bbe824f 0x5ec01e815682e3 0x310c433824702e2 0xa5a01ec003026a))) (q (q (w 0x134c40841718646 0x34009801a82e7 0x35bc0dc81c4801b 0x50c36486ef00fe) (w 0x11a439a8173028e 0x845e988388027 0x28c3d188030026 0x14ac549401b8e6a)) (q (w 0x199407e8585106e 0x13c22983650672 0x104423a83eb089e 0x2144469864d072e) (w 0x16ec42089ed1406 0x6c3dd88710202 0x4c40e80650e26 0x28c3d18803018a)))) (q (q (q (w 0x2b9441b407f8e6a 0x125c03f84170842 0x23ac03b407f9006 0x1d4407a85b91586) (w 0x15ac45a852b0e26 0x1064210841f106e 0x6c41c804f082e 0x314009881d0042)) (q (w 0x1cd405187a31006 0x10841c388368037 0x6a401b871300fa 0x200c03f801b1a1e) (w 0x1de39a80a30f46 0x16e42278663009d 0x1eec438810108c6 0x4c03b83db0036))) (q (q (w 0x28c3d18803018a 0x2b1c12d40138e6a 0xcdc32b852b0bde 0x12740ce401b88ea) (w 0xe7c00f81c90466 0x3640488a0d0ac6 0x16cc2f7864d0d1a 0x4644ee863b11b2)) (q (w 0x94200fc2d30176 0x108c68440778602 0x36840d9850f114a 0xcc2b5407f8a42) (w 0x24601186110fb6 0x36609a835f0149 0x3f620b85390a41 0x10da08cc6e703ba)))))))) (q (q (q (q (q (q (w 0xc2423186450162 0xc320a1c10108c2 0xa0c5f3405580aa 0xcc5808d090076) (w 0x15ac29588bf0da2 0x1b7c0a1829100aa 0x105c0518ceb014a 0x11542b786e30a42)) (q (w 0x1b941ed81190dce 0x28c429041478da6 0x2f46c8850c82e7 0x3c40b98a9f1a12) (w 0x3d436884630522 0x115437283db15ae 0x51c05081190dce 0x130462f41198da6))) (q (q (w 0x46608c81478a42 0x464070c0e10149 0x9040d441198dce 0x12d405582c70a06) (w 0x7642b582af0a42 0x3bc37286e30157 0x14840da8417064a 0x38437341198232)) (q (w 0x1f6c47c861081c3 0x8ec01d83d282e7 0x5e63ed86110046 0xd8c69082470199) (w 0x5340cf8361091e 0xd4c06a812c82f7 0xc5c0ef86070b72 0x1cac67582cf054a)))) (q (q (q (w 0x28c3e387db02be 0xc943ab8be701e2 0x184401182770246 0x105c29083f903ba) (w 0xc9206ac1190846 0xd84690415f882e 0x5cc0d44193891e 0x33ac30885f9065a)) (q (w 0x13741a441738046 0x42464880410572 0x1d5c5f3802305a2 0x1fc35f40418c22) (w 0x140c0a78803123e 0xc5c02081a91b5e 0x2f9c078823b054a 0x1cac0b981dd00aa))) (q (q (w 0x48c3ab87c719d6 0x18443ed80910146 0x105c21180b50046 0xe32020c1190a42) (w 0x89c15c8ae715b6 0x2be428f80cd035a 0x1f7c08c8521082e 0x52c232407f8ff6)) (q (w 0x165432482d915d2 0x18141b582e905aa 0x211c23188410772 0xd52048c0b70626) (w 0xc14302830b03fa 0xac42380911082 0x2dc40587590f92 0x19f410d40918e5a))))) (q (q (q (q (w 0x1cb43fd88470b72 0x4d40bd40cd8f36 0x105c04880a3019a 0xf6c20e84270a42) (w 0x1fec08c872d016e 0x255c56b40918082 0x1545f380f10152 0x33ac0158d2101fa)) (q (w 0x105c051812300fe 0x2dc1ed87df0a42 0x1ecc3fd81190e5a 0x137a03fc0410122) (w 0xae40d482970a0e 0xe4c24b8503044e 0x116c1b486170ada 0x2a456b838f003a))) (q (q (w 0x1c2c0bf832701e2 0x105c3c188170a16 0x1074213880b0a42 0x46439680b707b6) (w 0x1e6c04887b30ff6 0xe0200ec04100fe 0x10a4180832b0642 0x3482045c72d0116)) (q (w 0x1ecc03f808b028e 0x7600e80410122 0xac0a68c010325 0x2443d9801d026a) (w 0x7629084170082 0x7420b83250a41 0x1fec3ef80aa8083 0x10407780d5082e)))) (q (q (q (w 0x7600e8521036a 0x132020cb2f0ad5 0x4dc2b5407f893e 0x24607880408117) (w 0x121c1728a190691 0x2bec3ed832f02f2 0x1a42055c6110476 0x3364048c8908aa)) (q (w 0xbc03280ab0e11 0x3563fd86110e56 0xd244018b9d1b5d 0x1a44180852b184e) (w 0x2ac384845716aa 0x33406a802f0162 0x28c3e382dd0c22 0x3562055c8070ff6))) (q (q (w 0x2284533825d0a56 0x3c422782230e2e 0x19f431a83c9067a 0x18cc05b8869138a) (w 0x205418d87390c76 0x33600e80ab0146 0xf6c31a844f050d 0x16c07ec2dd01ab)) (q (w 0x3ee07d87aa8233 0x46407e81238e4a 0x23640a841198146 0xb7400e85c10b22) (w 0x52e18485b6828f 0x51c392805b01f5 0x3ee051801d0232 0xab40298d7117a1)))))) (q (q (q (q (q (w 0x12ba029c44f09d2 0x17240298293063a 0x1c6c24b8001089e 0xbcc37b80a30e4a) (w 0x2264215400187b6 0x1cea000c0010572 0x1c9416e80010296 0x3ec05b80a31a52)) (q (w 0x600e80ab019a 0x3f2029c30916a9 0xae433040fb803a 0x19fc02d84030352) (w 0x7405580a301f6 0x1f5a07dc001019a 0x28c07d81470092 0x3ee066801d0156))) (q (q (w 0xc746d78af7126d 0x1a4207ec02f0e6a 0x3f406889790c3e 0x2c405b872505ba) (w 0x7405580a301f6 0x1cb2000c001019a 0x7405580010caa 0x97408f81c28003)) (q (w 0x3c43df88a10042 0x1c5c11189bf108e 0x18ec03e863510d2 0x1e9c18d87390176) (w 0x2ae0008023003a 0x45c0a380d50045 0x3360508023003a 0x40422a84fd0f21)))) (q (q (q (w 0x47c39084f10c6a 0x3ee050802305a6 0x122404d8745010d 0x13c417384450202) (w 0x26e1ed86350792 0x26c39084f90e45 0x1f2c1e480868137 0x46639287490f26)) (q (w 0x51e3b88829010d 0x52e1e485910f52 0x52c390897907e9 0x26c17181190042) (w 0x7405080cd01f6 0x26e05580010046 0x1e6c0508a1100e9 0x400e809b0e5a))) (q (q (w 0xcbc2254001816a 0x26e3548c2080eb 0x29c182851d01ad 0xdac13285ab05d6) (w 0xf741df85df0632 0xb5423a823307ae 0x181432683970822 0x27b42fa85b111a6)) (q (w 0x16e42dd88410cf2 0xaa43df833d0202 0x28c3ea876d104a 0x29e39c80b700ca) (w 0x130c180836d1571 0x1d4225883f1722 0x19438b80a7005e 0x1fd44038739016e))))) (q (q (q (w 0x1c9405b8122814f 0x2ae30880a300b6 0xbec066ca7b108d 0xbec3dd80b701af) (w 0x184400e81451b5e 0x342013c02701f7 0x2dc066411985ba 0x184408c842b0706)) (q (w 0xbfa013c01d004e 0x52e16e83b70962 0x740a58a7b0241 0x126c2cc41218c22) (w 0x1f041db8c21029f 0x14c39d41518f72 0x54406680538c3e 0x34a20a8c2dd0c22))) (q (q (w 0x14e30880b700a6 0x14c0a8812101f5 0x405380ab004e 0xf541f24027803a) (w 0x1a444fa80538a56 0x2d5207dc45701ea 0x112c404830108aa 0xb7407d870900ea)) (w 0xdc405187c70e56 0xfb89da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136349643333657),(1,1425561),(2,1017899288095703154),(3,14564114486),(4,1053948427489370237),(6,6641602578040122114081),(8,9150643533480057020530),(9,1053948425945301089),(10,94018043199622),(11,98967590600851),(13,285857295099459439154265002365190611927062),(14,1245273),(15,20106601917394184944156522723177398297),(16,16980123835),(17,1491030),(18,1139547611298496664),(19,74960263829144729987317785),(20,1139547607875887256),(21,12886147105),(22,8153830193343332827158),(23,12550856839),(24,8633913992795529773191),(25,1103488573884522677),(26,58656931932707519333524643532184485918),(27,106114617417881),(28,47688082829932397421023843468236267546),(29,842272097640358027),(30,106113140531233),(31,136905574031512),(32,1121515067021893786),(33,139101174341747),(34,1116995523670524024),(36,37783175050991663111733270),(38,284758249185788416955393622047),(39,1135035756072149085),(40,9298280538661727887484),(41,842273743484895315),(42,76171513988071489692655750),(43,12886179873),(44,6936818045460558168178),(45,15503646784),(46,29318849468124207614500886),(47,36573585126071828809506838),(48,124257364779122),(49,105563586183232),(50,436897544447172630),(52,36574249208858484165500959),(53,37781330205429910439452694),(57,139099832033335),(58,76471716269599640775606386),(59,11806767454028502065184),(60,1728663),(61,842272097908883612),(62,3579064714899308666909),(63,2332739578841136040265014619521055),(64,136904768397426),(65,136351992635512),(66,106115422871677),(67,20106601917385116856743714894085586969),(68,16979959863),(69,9187537013379595411631),(70,940929339204261472491953954842),(71,129205704024239),(72,1121515067021893659),(74,70730683667460163615211617),(75,12147884065),(77,37782510927659966658969632),(78,10588994107092750532634),(80,12215058455),(81,1581239),(82,105563317084184),(83,614073572269528027014740836377),(84,842259452384034912),(85,6863013007482371178521),(86,1017914133046304882),(87,9335151508811345649778),(90,270361),(94,102816216883354),(96,37783175050991109664923674),(100,1058472917837668521),(102,299608088273436007921954791446),(103,837755300718526519),(104,76473228605323876575412256),(105,129362183934674533876162586),(106,42039289823015535066486119761405280278),(107,3529438886982530494533665191829526),(108,103364293828632),(109,581901640830118012546023940122),(110,100617394946216),(111,37781330205425512392941590),(112,10200817688),(113,106113610743841),(114,3914940843157395123115444261830678),(115,7969808689792109715606),(118,1135033556780458077),(119,98967590600818),(121,12886155297),(123,114860719424487788259008541),(124,4612122915973714141201),(125,31074416414234381525633874940454502425),(126,1053945129424044062),(127,1139520669908115613),(129,100617461899411),(131,1022419930287661190),(133,127248039242166956353658935),(135,136349911810141),(136,100617462112370),(137,9334926302441362399346),(138,54408192786748712834834463),(139,1116992773347090489),(140,76473228605323876575215641),(141,1572897),(142,851283145185796126),(143,1116998272919207993),(145,569510453373242108424310956054),(146,9150404801458388541468),(147,9187518980838674210931),(148,124257498996850),(149,9298280536464113500247),(151,9187582042779671871669),(152,102816485367922),(153,86445059110982305872093215),(155,1103511113872875695),(156,36574249231376482302165021),(157,26296534919090934823247901),(158,96723400680084068257685536),(159,136905640812658),(160,1932097570147131417),(161,453123836704882378244878499871),(162,127005875363954),(163,41873197185626510901864717509156110361),(164,136901480063090),(165,4766938222939688883801295065186329),(166,10470228001),(167,13023874250630572466198),(169,842272646657949843),(170,1032518461565267794112427778074),(171,869290945887281182),(172,129208119828594),(173,26296534905579585648459807),(174,106114616606750),(175,136901345296473),(176,1053944579198673065),(179,106114214764689),(180,16980123821),(181,12953264273),(183,842273747042017394),(184,8670839012187721556125),(185,139104932438102),(186,12550856870),(187,124804368777350),(190,124528546871701757514752059),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(197,1121508470421790873),(199,8486344547104082747565),(200,9335043403179238064309),(203,4612122903329330552863),(204,127006143865007),(205,1053969318680060019),(207,10201727009),(210,71031550081333810429223058),(212,1425454),(215,846779546229506194),(218,16711491698),(219,1121502421899862150),(221,2515266397298923009770605854867484),(222,8670960606629216616502),(223,139101174366365),(224,10588976087196683132960),(226,1053941280395296874),(227,10470162465),(231,1400686012351053880),(232,842272646657925267),(234,136904701288562),(237,129208119771250),(239,126037084298727961674358810),(242,842273747243294867),(244,4193019261424473302305102704197218261304287254),(247,129207784300683),(248,8671005642625155195053),(249,139101174210705),(251,134704470073458),(255,3579064714897698037785),(256,9298276011972624769144),(257,106664910250153),(258,164715609117155298699828612638125523722266),(259,3772978842397303845546134776184864),(260,1544767109928837142),(262,128655813894240),(263,130304208887976),(264,15237960912789815353375),(268,139104664068210),(271,164715609117155298698684909989311453282326),(273,138555109081181),(274,34759864332723166975877142),(275,15705358432),(276,134155586650226),(277,127008828154023),(279,47150320839994852866514966),(281,1747451637511462984),(282,83567246057496),(283,4612208495364301062176),(284,1022419382276792435),(294,9334894774494520754291),(297,1121523313359052973),(298,126035128894307206712221727),(299,136902151053427),(301,134154512908402),(303,98967590600871),(305,55314960956459177848225816),(309,7626953570371634206016490975977494),(310,129208120270962),(313,7158178972145177116786),(315,102816619585650),(316,100617327632498),(317,102816350888050),(318,623996740063539188497021026335),(319,136904970133709),(320,69520097640894297032425587),(322,107214867447922),(323,42041297796418856933272514776873041942),(324,57126209480705971616743455),(325,1139531664957284466),(326,96722736381154319414001696),(329,15705333875),(330,139104933027954),(332,9335174024061106102386),(333,17722792710537006564348310494171579215849764159519),(335,7785444843393597464690),(336,138555109113945),(337,7158183480145334214770),(339,9187528014428691398808),(342,139103993299125),(344,8486524694388450672815),(345,13087473815),(348,15436898419),(349,12618437700773613142038),(353,6899906541266771706006),(354,309519770017719185218528862230),(356,7626493056676983223126425174900808),(359,58639802157844183668277362),(368,4612122915974116999197),(370,581890458303198084178522620038),(374,4612100394677042561053),(375,1072112597870639041122626953241),(376,100617461874802),(377,3579064712150798041117),(378,126035128903324304725999698),(379,16376160370),(381,11677876254),(383,129208187412594),(385,704571),(390,7158178974346951868550),(394,98416492470406),(398,128655142739998),(402,136903694655602),(410,56523923687580202316308510),(415,134155586969714),(416,138554170458236),(417,9187397389696653238386),(420,15705358422),(421,76171477274750966398550184),(422,12953444512),(423,1121520564580032626),(424,1116998272918429726),(428,1121499123699916830),(429,138546787590233),(434,1824012830304206920),(435,11141316631),(441,1751918947952836614),(442,2332739578539458082275106188705824),(443,3166841946426044148029137236295895989476368410),(444,95115406917679),(445,1035952721080221871),(446,5111746610819134987888069523988512),(449,128658297012282),(450,614076294639919340379128987678),(452,9335151504415446753448),(453,128658296766492),(454,116561924391106),(455,26297162157928485549760538),(456,837770147750289523),(464,1121523864255873177),(465,100617059377302),(468,8633913992795529773222),(469,9334926302440825528434),(470,6899902034917157068915),(471,136351924822074),(472,846779544618819698),(473,115461405974642),(474,9335169523209788039283),(475,37783396443450690739896345),(477,100617059377291),(478,1098981675721973874),(481,4612199482115584647199),(482,4612208489316382900256),(483,846779546028318867),(484,34760196378635486537949206),(486,9298276030114096889970),(488,846779546565165170),(492,1121515617918664857),(495,7084207325725359611937),(496,138555109695602),(502,869290946961055897),(503,8486322025807008301209),(504,15533198965825870381078),(507,1121511768487010418),(513,128658297061440),(514,1135043461982658740),(515,1053968766440915078),(518,100617059385513),(521,810744701695393960),(525,15772016813),(530,76471716269595242729095282),(532,6936818044912748806259),(533,15705358366),(540,1139514622124294240),(543,16644776088),(544,8670839012187721556136),(549,58639839069354975934070898),(550,6936818041063652671602),(556,9150449853955188408377),(559,842273747377684630),(560,1558296054108479519),(563,1589823998466973721),(568,134155587002482),(571,100615112966208),(575,76472675504797274000932979),(576,15705358563),(577,9003006506854553919602),(582,206716307021912),(585,1135044010865754227),(586,1040434330542112918),(588,1135044003617456175),(592,16926990787607296603275286),(597,1139547609687761010),(601,1621353597059530792),(605,96723215973969593341706272),(609,102816619348082),(610,1139531664151781490),(615,869297544567799922),(616,7158178969948368552070),(618,1139547610694648002),(619,1017914133247574130),(624,792340264944765192415425789984),(627,581890458266250536891381235826),(629,1053928081825456155),(630,124257364795506),(631,1139540460714762354),(637,626454183875894989994620510262),(638,869297544634531894),(642,213862125977646),(668,16980582616),(675,16711999661),(690,139104932429854),(696,1933481),(710,4464580488031405129753),(711,14315123789751604543522),(715,3449143),(718,3547451),(721,139099764621342),(728,3449113),(730,3416349),(735,16711999683),(736,1540294300385599510),(740,139102986281117),(741,238046415151126),(744,7158160957749150818455),(746,824242854582894678),(749,15237447501882203758617),(752,4243147501551309021206),(753,873801694353678509),(754,1040438178832834713),(755,792352656692724705340707766304),(756,12618117929806504124441),(759,3547447),(763,1253521),(767,7158160958848662446218),(769,873804443132747949),(774,3547457),(775,1035927976699158551),(776,1523798),(783,16912195614),(790,64475265903537215234865257122017591328),(791,8486322025807343861928),(794,34760196396650438494257174),(798,129208052695155),(799,3383643),(800,846779546229506199),(802,3514715),(803,103366643761308),(805,80273610948709),(809,102265050619931),(810,4243147501551309021209),(812,80273610948638),(828,3579060201952221806617),(831,12281446447),(833,1139531664017686696),(837,69517846773262505013010464),(847,100616656593031),(848,86443951878440389670305818),(851,136904701575337),(857,7121285482350973878433),(875,684627416971264024),(926,819754099772031030),(929,819735405792378934),(935,1896081970556502072),(936,10551929453568162258973),(953,1135006073687965820),(961,139104932790453),(963,1139547609687883957),(1056,3383583),(1057,2629919),(1059,1288061931168718870),(1064,3449209),(1068,102261024088091),(1070,8707408186728694349856),(1072,2892063),(1073,194065950040086),(1074,3088695),(1076,3547423),(1078,100617059246215),(1080,10551929455768729026591),(1081,86441775162645191313514527),(1082,1139547061072363626),(1097,230899589570582),(1098,16980467944),(1100,16980467938),(1104,1139513522008596634),(1105,80273610948694),(1107,3514721),(1114,106115422724249),(1115,3579082729849386254368),(1119,4612208481068501950493),(1120,1134987379708313724),(1129,3449175),(1131,26599578080260235488083990),(1132,3383639),(1138,1040432131183337622),(1139,136351656386614),(1141,3416445),(1142,1116998272918749241),(1152,103366643826827),(1155,1058448728581857446),(1156,129758144192687),(1157,12953551023),(1159,55310754594347283441254431),(1164,1135044010932404326),(1168,15503581353),(1179,96217066422302),(1180,15503745190),(1185,85768349671451),(1194,15704899680),(1195,16912711773),(1196,15772131501),(1201,3383667),(1213,136904701296694),(1216,1135013221453078684),(1220,15772434571),(1227,1116999922856960055),(1231,139104126099486),(1234,138548934877277),(1235,1558298802887548957),(1236,1693481561116835896),(1237,1693450225035444280),(1241,13872496542762007986201),(1247,10551929453568162258970),(1250,10551929440923711389721),(1261,16711999664),(1265,860209),(1270,29319698112917294823981078),(1274,3579082729849385910298),(1281,26599578080272879938953242),(1286,12987052816778924843040),(1289,3247018815222586794006),(1298,16711999714),(1308,136904768463029),(1317,102816283967515),(1332,12618009843415447429145),(1340,916178996508921049908308009042),(1341,10588976082247068418073),(1345,1558314196050108445),(1370,6973711533054597242934),(1377,29319845686869884500394006),(1378,37782510927659966658904096),(1380,129758144094347),(1381,846779546028187787),(1384,138554170466505),(1385,869291495575978128),(1387,3394570222326268510230),(1388,139104597278925),(1389,15772434637),(1394,16711999704),(1395,16711876809),(1398,139104932921525),(1404,136903694917813),(1407,1139539913106366621),(1408,16711876777),(1415,1058448728716075162),(1426,138544975421470),(1436,1288077325875019807),(1440,1950091076392181782),(1445,15772115117),(1447,15503999177),(1450,4464548965583463874585),(1452,117269494144196338226946082),(1459,15772262575),(1461,1585388571379564576),(1471,1896078670947868694),(1478,69823804556050088738611222),(1480,1135043453593067613),(1481,15839125677),(1486,127005875363990),(1491,11437499272096421175334),(1502,12617969311018801094687),(1510,837768498281513018),(1512,98967590600734),(1515,138553901154351),(1518,56826413414915840278855710),(1527,16979976365),(1529,1139539913509036205),(1530,102265051127866),(1531,819740900598718518),(1533,1135007168165814326),(1538,129207784399023),(1541,614056042845067048750173052960),(1543,14564352155),(1545,129207784300717),(1552,1585335794821431328),(1555,139104597401788),(1569,106114617516192),(1574,7121253957703338098718),(1580,129208119345182),(1587,14564303000),(1594,12685009069),(1600,1116991675178483832),(1601,1540294300922478614),(1607,16979984557),(1608,85772310077578),(1609,1053944579198673062),(1610,10201784466),(1621,16980467888),(1626,124806650757288),(1629,106115422871725),(1630,9150404784419448447030),(1644,136904701386927),(1646,102816619511955),(1653,1499271),(1657,127005875388591),(1659,309521584070576447957808676896),(1663,127001244287006),(1665,11437499272096421175318),(1666,1139513522210095258),(1668,810742502202212376),(1670,16980582593),(1671,15705358383),(1678,100065758928919),(1680,98967590600800),(1681,10469466139),(1687,1035926881885814886),(1712,837770148085809267),(1713,127008761045127),(1718,16712106215),(1719,106115020071065),(1733,1445703312832987167),(1736,130304678666394),(1737,127008828162215),(1741,1425511),(1742,105564861636764),(1751,1425515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5c2f480531365 0xb7413b82ef0c76 0x2d54180805880a7 0x1bdc08c845701fa) (w 0x166029802f00ea 0xb84180844b0ded 0x16430f873b16aa 0x13b41b882dd00a6)) (q (w 0x100a02cc02f01f6 0x16c0d4816f03da 0x9c02c867f00c6 0x7400080a70146) (w 0x18341188356804f 0x14e029872c80b3 0x16ec42889a905fd 0x1cb402dc0b7108e))) (q (q (w 0x1f2440a82dd0ff6 0x126c3a740758146 0x211c46b85bb014f 0x203c39680b70202) (w 0x5144aa40fb8ff6 0x743d980fb00ea 0x1f2440a82dd0002 0x402980270146)) (q (w 0x9c3e488150ff6 0x9e051802b0146 0x20c2029c26d1719 0x12840ca84a303b6) (w 0x1d639c81011406 0x12ec0ca82310751 0x404044860b0942 0x20dc6d787390282)))) (q (q (q (w 0x2ec04d883f00ea 0x400e87a70f7e 0x1d601381170046 0x1c8c086c10d010d) (w 0x1e443a287b5019e 0x464066873a8243 0x1d405081210136 0x5460138117003a)) (q (w 0x3fc262803516d5 0xc1c5aa4035803a 0x3bc01a86f708ae 0x1cec21580891242) (w 0x26c06680d70e42 0x1d4142843f0242 0x40a88117003a 0x176a01ac0270142))) (q (q (w 0x11d400d864d07aa 0xce443a858680eb 0x193423a844f0446 0x211c03288410e2e) (w 0x1efc05d87390992 0x22601187a70faa 0xb24332849b0965 0x30841eb845306ca)) (q (w 0x19341cb841108ea 0x19e44f6885111a6 0x211c08085bb1082 0xb7c3ce87910e42) (w 0x29c3d040d785a6 0x40402d85bb0cf2 0x35c3c88721108e 0x87c428848c80b7))))) (q (q (q (q (w 0x29e42381010b76 0x7c24d84a30b19 0x316417d8733043a 0x35c09080a70e5e) (w 0x74050802300b6 0x9c000801d0112 0x131412f401f806a 0x324c227822309ee)) (q (w 0x193423a89210a1a 0x20c412488410e2e 0x13fc6d7884700ca 0x1f543df88370e72) (w 0x92442889aa80b7 0x1e8c4238daf0b76 0x2263c887930e42 0x248414585c91969))) (q (q (w 0x10ac30f86f7171a 0x29c22b872505f6 0x8c06b80890242 0x35c0448075089e) (w 0x400e80a100b6 0x7c01a80270046 0xadc11081a8803f 0x182c2f684bb0bce)) (q (w 0x1fd43d387390282 0x53c3d04035822e 0x1ea40a583b71842 0x7a202dc0230232) (w 0x21442d888a71842 0x21a044c6090c16 0x140c03288190ec2 0x222043c1a905f6)))) (q (q (q (w 0x21c04785e70232 0xd402d82e300a6 0x7c000801d0142 0x6a201ac027022e) (w 0x20c6d7405b980a 0x278c25d40d7906e 0xeac3d48089076e 0x1e8c0328daf0dfe)) (q (w 0x45c00e87970e42 0xd406b80a10002 0x1a82044c027003e 0x6a208cca7b0756) (w 0x217408c89bf133e 0x113c143844314f6 0x8c5c6837108ae 0x4860a3873a8233))) (q (q (w 0x110c2158a7b137d 0x115c09082870232 0x1d422782e308aa 0x28406b80890046) (w 0x45c00f8001003a 0x1e4a01ac035004e 0x302c41f408989fa 0x8c3d387d50042)) (q (w 0x284431872081af 0x9c00e80891842 0x1c9208cc035003e 0x1d243e58063021a) (w 0x41c569410d85a6 0x1b407784e70486 0x43430184cf00e2 0x23c0378c0503da)))))) (q (q (q (q (q (w 0x2ec171801d010e 0xb4c02982d30046 0x7406b81190176 0x7c01380230002) (w 0x2146d74087806a 0x2263c987a30112 0x20dc01082011b5d 0x84090408f8faa)) (q (w 0x1d422a8457021a 0x22405d808f05a6 0x8c000801d010e 0xd400f82e3004e) (w 0x1b40b88162803f 0x3ea01ac34d0492 0x8c05d87b300a6 0x1cb2036c79b05a6))) (q (q (w 0x255410687c9019a 0x1e6c05d87b300da 0x56c02d406d8046 0x179a02dc02304da) (w 0x203c28181a91b16 0x1f7c011872d00b6 0xd40d4405b8f36 0x1f24029880f0a06)) (q (w 0x7440a879b00b6 0x1c2c53d8750806b 0x1c405440538e5a 0x1cb4029829b00b7) (w 0xd44aa820d0f92 0x1e6c16980bb00da 0x7400f87df102a 0x601380230002)))) (q (q (q (w 0x200fc32b0899 0xbc1724001816a 0x211c07886dd065e 0x45c31d8869025a) (w 0x1bcc37180d50b82 0x7403286d10dca 0x12c444a40278002 0x11d41eb84530592)) (q (w 0x234c32683970822 0x210446b89ed10a2 0x15bc42381010b76 0xad429581ce805f) (w 0x228417e825d015e 0x1b6c08f821f01e2 0xbc36e832f0226 0x1bcc37186e9004e))) (q (q (w 0x19436886df0dca 0x3082013c001003a 0x14e37a803590c6 0x9e000801d004e) (w 0x2bfc34182391131 0xbcc4fa86d1089e 0xf6c00e86dd0202 0x18f2036c0010dca)) (q (w 0xed413a8495034a 0x1b8c1b382bf00da 0x28400086d30162 0x6845ac81a880db) (w 0x7ec1828263121e 0x1b7436a86e90b1e 0x366c376407584ee 0x11c36b81b10356))))) (q (q (q (q (w 0xafc13c807506e6 0x1b5416d82d706ce 0x2fc05080b10de6 0x437286d30186) (w 0x7403680d1008f 0x1b600086df0de6 0xf6c2968a7906e9 0x19344b188d908aa)) (q (w 0x130c36e40759842 0x1bd403a80470136 0x9c05880a100da 0x1b5400e86e7046a) (w 0x1b7c26486f30dca 0x1042013c0010da6 0x21442cb88d304d6 0x5542dc40478b76))) (q (q (w 0x21c4080802f00d2 0x1b9400e86d30142 0x1b9c05186db0de6 0x401380210dba) (w 0x5340f9819e805f 0x452017c027005e 0x3641b181670662 0xd40cf81350dce)) (q (w 0x1b4c050807d0da2 0x1b6c01786f50dce 0x1b9400e80270146 0x172434140278002) (w 0x36bc376820319e6 0x45c368844f09fe 0x7406a80650c6a 0x1bbc37286f30dc6)))) (q (q (q (w 0x8d437386d3004e 0x2e74376402f8002 0x2c405084ff1b5e 0x9c36f86ef005e) (w 0xbd4327402f8002 0xf6c034c4551842 0x9c37786e5003a 0x8d400086f30a5a)) (q (w 0x1b7c01786f50dce 0xeac36e402f8002 0x51436d811f014e 0x1b8c00e80650da2) (w 0x8d4373802f0de6 0x1bb46d786d30dbe 0x401386ef09fe 0x1940a280a080cb))) (q (q (w 0x1bbc27f8daf0dda 0x1960178001004e 0x1bb404a8b390db5 0x308432b84ff10d2) (w 0x1bbc372801d0da6 0x19437a802f004e 0x29400086e70002 0x9240df402f8002)) (q (w 0x1b9c03e86d11b5e 0x1bbc37286d3003a 0xbc05186db004e 0x2d0436e40658002) (w 0x1bd461080850cae 0x1b9c36980a100ca 0x9c377801d1b5e 0x19601780a30002))))))) (q (q (q (q (q (q (w 0x9c377834d1b5d 0x19409a802f0002 0x33ac02a82be8003 0x1f6c30880230002) (w 0xbe0a48000804f 0x414a803f0955 0x33cc04c8c9480ab 0xfc1564065973a)) (q (w 0x1b600080dd0a92 0x97c00b80cb0581 0x12602487c0810b 0x21e5ce831519e5) (w 0x8c463380df0255 0x22600089db15ca 0x12400082c500a1 0x1b400e8611016e))) (q (q (w 0x140c3458bd680a3 0x12404480510352 0x184405b801d00da 0xf241c540518156) (w 0x2bb4012833b096a 0x96000801d0a92 0x125c0438daf06f9 0x21e162834080db)) (q (w 0x144012804900da 0x184405b801d010a 0x2264249402599d6 0x49c0d484c11a1e) (w 0x1460c482390722 0x9464182090f65 0x14430880b7003a 0x151c00040258002)))) (q (q (q (w 0x2fcc112838280a3 0x7402882b90502 0x61c0c68611016e 0x42a3802480db) (w 0xe0c0438226810b 0x21415c82811826 0x63430880b700da 0x20e2012c025030e)) (q (w 0x1946d78955012a 0x524077815900aa 0xe0a036c001036a 0x106c1a040858836) (w 0x308423a844f0956 0x89a043c001003a 0x218404340898836 0x21404480b7108e))) (q (q (w 0x40da814901de 0x2f5a043c61100da 0x203c3dc8055032e 0x21c0d4867f0a06) (w 0x6d40a480ef00da 0x2012c0250002 0xf54509405583aa 0x184432a805480db)) (q (w 0x48c3e44087803a 0x1c16582b48113 0xf5412d856b04ba 0x742cb88d30822) (w 0x224c047c001027e 0x195405b80870112 0x21e00e8611004a 0x6d404ac54701dd))))) (q (q (q (q (w 0x7c2055c0010133 0x140c10381a90462 0x1ecc1c187b90f82 0x89c6108340815f) (w 0x2104326824103e2 0x126205ac01d108e 0x2d40d485030d16 0x2ac0448299015e)) (q (w 0x21c0778285016e 0x18440128655036a 0x35b2012c001003a 0x424a82b30066) (w 0x5c06582c28067 0x46758033024e 0x2260f280ca810f 0x9e0008173004d))) (q (q (w 0x21e0008547010d 0x7b40f78cdd1145 0xd2440085030352 0xf2411340ab99d6) (w 0x32c0e88c050716 0x33ac00e8269057e 0x68406e40af8572 0xae405580af02ea)) (q (w 0x13540768634815f 0x140c56d87e9101e 0x2dc05781a91a1e 0xae4000801d0156) (w 0x19540134087810e 0x7467580870112 0x7432a4027804a 0x3ba013c0270046)))) (q (q (q (w 0x52467588e50112 0x21e00081b504ee 0x1041fe82a70ad1 0x18ec43489c501e2) (w 0x4fc1fb83d50822 0x34740118001003a 0x2ae1f885ba8113 0x21c044825301dd)) (q (w 0x401381b5004a 0x25540ff8712810f 0x9b407782cf06f2 0x74276814919d6) (w 0x6a42df8daf036a 0x22404a40af8002 0x6d40128087015e 0x3ba043c001004e))) (q (q (w 0x13b40a484810836 0x22a044c001036a 0xd3c2408b0f181e 0x18ba045c13107ee) (w 0x22c07781e10482 0x9c0da80250112 0xfda044c0870002 0x2dc000801d00da)) (q (w 0x1b60d485031002 0x343c0368b4b01dd 0x9404380890352 0x960008027036a) (w 0x36bc1ba85650c3d 0x1c8a013c72d0e36 0x18ec2f783591a06 0x2841658a690c6a)))))) (q (q (q (q (q (w 0x63401380650e42 0x1cac1ed872d092e 0x49c2a38bd0804f 0x6ec15b406d8002) (w 0xd4c1ab8d03056a 0x18ec22a860d0bde 0xb2c53486350792 0x9c03687210142)) (q (w 0x1c6c392872d07b6 0x400e872b0e5e 0xc243164027804a 0x23ac60283730e46) (w 0x2cc05c804b0c1a 0x22dc4fa86570c9e 0x1cec30f8c210c6a 0x140c0d48c130aca))) (q (q (w 0x1c9439983db0856 0x1cb4395872f0e36 0x400e80270572 0x2b641a14027804a) (w 0xfc3c3813f05ee 0x194201fc001027e 0x1cec0508c21011e 0x740778565005e)) (q (w 0x1cac00081b50e5a 0x401385470097 0x7c2036c0250e4a 0x106c02540878482) (w 0x1c94036842b05f6 0x960158025004e 0x2013c0290001 0x1243d940299a1a)))) (q (q (q (w 0x1cb459286348057 0x284011801d0caa 0x12601280290146 0x144077404b80aa) (w 0x402481b50096 0x14611e81f08097 0x203c36380f90f71 0x6a428184990e66)) (q (w 0xd7448583f704b2 0xe9c21e834307fa 0x2040138c6705ee 0x400e8325027e) (w 0x7c40048340804f 0x261278d0d0146 0x203c3d084671841 0x6a417d85030932))) (q (q (w 0x28c00e8d0d0012 0x94025802701de 0x260248001036a 0x2409a80e30049) (w 0x9605180508013 0x6a436e81970de9 0x4032803315da 0x9e0c680090da6)) (q (w 0x113c22a87870de9 0x28e401380a10c6a 0x7400486e50002 0x284a013c001096a) (w 0x400e81270142 0xce00486d30dca 0xcc024c5471a11 0xf6c01380090002))))) (q (q (q (q (w 0x1b9405286df0dce 0x301436e40278012 0x1bd2019c9f50202 0xcc56d845509aa) (w 0x140c27f81a90dde 0x1b4c37386e30002 0xae400e86e507b6 0x2405280270dda)) (q (w 0x40048048804f 0x401381b503aa 0xd401f86f48067 0x1b9c00e802f0142) (w 0x243698027014a 0x6a420d86ee805f 0xbc684850309fe 0x1bb40008027036a))) (q (q (w 0x14a000c0090066 0x7436980a10052 0x2400080a30dce 0x2ce2000c00901c2) (w 0x24e42e84009808e 0xc0d68b9d19e6 0x17dc000401d8002 0xa6421828c804f)) (q (w 0x117a017c6050279 0xce00086110baa 0x7b406d830d1495 0x1bc2ff8d6100e2) (w 0x400181ad1272 0xfe00080030336 0x1d406280d50f81 0x1eac3a284590f22)))) (q (q (q (w 0x11e01183af0f7e 0xdd403a844f0379 0x12621084c90e82 0xaea004c0c50011) (w 0x2ce400485bb11a6 0x11fc3d44009818a 0xdd403a844f156a 0x11421080090e82)) (q (w 0xc264804703da 0xfc01184970002 0x31406a802a8013 0x1efc3d584590f22) (w 0x2b5a015c023075e 0x11e0788105021e 0x1c5c5c880f515ad 0x9bc02381531a0a))) (q (q (w 0x1140f084d11902 0x108406283db0fea 0x8c000800311ce 0x12e2f08022808f) (w 0x3c40828bf713e9 0x39a028c26f1a0a 0x19c4808acb02ca 0x12c05880510e86)) (q (w 0xac49080470652 0xc00482931ac6 0x8c1ed80070002 0x32f40344007807e) (w 0x1ea400384fa8097 0x8c3d183db0096 0x358c0158921008e 0x400180090526)))))))) (q (q (q (q (q (q (q (w 0x16ec59c4007807e 0x11c00380c516fe 0xa4c6b180231242 0xac00080030012) (w 0x17940004007807e 0x2b5a004c1ad1272 0xf6c08088250466 0x239c210841f018a)) (q (w 0x1243d3403f8606 0x1260628224808f 0x91406440518606 0x1ea42e4873d00a7) (w 0xdd403a86ff089e 0x1d0402383db05e6 0x141401f80510f4e 0x4001821d0992))) (q (q (w 0x1c00e8303092e 0x9840558870807f 0x11e18188e7018a 0x12c37f80ff0f51) (w 0x1e5c3d183db05e6 0x1ea202ac3030092 0xf6c120804b191e 0x12418187a30e7a)) (q (w 0x24840238b4f00aa 0x4001803f0526 0x1e003801d0606 0x9841ed847b0099) (w 0xc10e88e7008e 0x2ce201fc3030002 0xfc11240298052 0xc26480290f66)))) (q (q (q (w 0x1fec3cd80c50002 0x6444a1802c8053 0xb63ef843901fe 0x2a41d681530309) (w 0x205c29688bf0e16 0x1f7c0008003005a 0x1fec3cd80c507b6 0x348414485e2805b)) (q (w 0x1fec0008003005a 0x892016c79b0fbe 0x2d3c01687b3008e 0xa41498d631242) (w 0x743cd88ed018a 0x1c3fd88150f92 0xf62003c0010006 0x42df8ae504fe))) (q (q (w 0x3c40278ad68053 0x2b5a016c0410f06 0x10a4027832b09d6 0xb40e281e1049a) (w 0x1a016c02307b6 0x105c509403f95ca 0x25ec06283db007e 0xc00380090046)) (q (w 0xa4c51240078002 0x14c1568bd08013 0x187c22b86f715fe 0xc2648375089e) (w 0x108438d84970002 0xfe003872d0e56 0x407e80c7126d 0x42c32840418e46))))) (q (q (q (q (w 0x11e22b8a0d0952 0x2f440c2810502a5 0x1bdc08e85e31596 0x1c8c0208721008e) (w 0x24846b1872b0e52 0x21945d340418526 0xd4439084b10ac6 0x12bc0ca831d0952)) (q (w 0x108401f82930082 0x1c9400080030e72 0x1e003872b0e5a 0x46c00380090052) (w 0x260198022800f 0xa65e681a11ac1 0xe842b584bf025d 0x62c1ec8bcd0067))) (q (q (w 0x104a01fc0010f5e 0xc0c583d90066 0x17fc01440338002 0x1dca014c0010f5e) (w 0x10600088c10206 0x1d41e283090e91 0x102023c4210a5a 0x106000886d0722)) (q (w 0x40c32c814308ed 0x21b422a839101ba 0x241ed80290002 0x17fc1c88d208053) (w 0x226402080290fbe 0x1c15c8c1303de 0x2262014c0010006 0x1c8a020c0070572)))) (q (q (q (w 0x314162402b8056 0x239c21082a10e72 0x1445fd89f48093 0x1d439d404b8202) (w 0x124025871b0e72 0x2401584c907b6 0x1c15c81ef1826 0x10401480010006)) (q (w 0x98403f838e8057 0xf6c41987a90097 0x5f43c9404d8202 0xb1423080c50c7e) (w 0xc10e804d08aa 0xf6c26480070002 0x2f4457c838c809b 0x2c04573804d0e52))) (q (q (w 0x7bc609800915b6 0x400180070572 0x6400a84e2809b 0x3014014400f801e) (w 0x400180070572 0xfc1ec804c8053 0x7bc00780410056 0x1c15c8c1315b6)) (q (w 0xae01480010006 0x1ecc3cd83db0095 0xac3968859101e 0x304c00484c9043a) (w 0xc00382b903de 0xc60280290002 0xa600382b90002 0x20ca015c683057d)))))) (q (q (q (q (q (w 0x113c22a82bf0d06 0x40411289f50162 0x10622a8142807f 0x20c42b687831232) (w 0x34bc01f84170842 0x1ccc3e783db0f72 0x2c4015403f8c22 0x27d41128341089e)) (q (w 0x4041ed8421008e 0xd0402781428057 0x3fc1798712808f 0x2bb429c84bf082e) (w 0xf6c0158837008e 0x10ac1c187ed038a 0x1c01f84ff0806 0xc1c886110052))) (q (q (w 0x2fbc419402b8002 0x1f3c1ed87b90082 0x1c00080030e66 0x11a01fc02b0c22) (w 0x100c21583db17de 0xac01f84ff010a 0xa400380010006 0xa400382270c22)) (q (w 0x2603780088057 0x2401fcc750bc5 0x1bc20340098fb6 0xc038845f018e) (w 0x30446040418002 0x13dc07883c717ba 0x1bc2868d91042e 0x1040c681870482)))) (q (q (q (w 0x400180710012 0xa4003802b044e 0xae12281608013 0x10641884ff106d) (w 0x183c06284ff0f45 0x14e402040478856 0xb1420b84210682 0xe0c2158047044a)) (q (w 0x2401480070046 0x12e0148007044e 0x2b5a026c241031d 0x13fc22a8d2f0122) (w 0x2c0429c802d0682 0x13420b84210082 0x89c02580010006 0xa41ed80470856))) (q (q (w 0x284c0048023000e 0x8c215804707b6 0x46c01480070012 0x1ea443887c0800f) (w 0x32ac4d289f48013 0x8c1ed879b11ce 0x2b5a014c0070146 0xa406280e517ea)) (q (w 0x1c051802307b6 0x14c22080298ca6 0x401b8cd90492 0x5c006402d800e) (w 0x310c04b81c707da 0x360138001026a 0xeba00bc007005a 0x8c1ed89f50092))))) (q (q (q (q (w 0x3364199802792ae 0x5c10680a31216 0x1c00080370ca6 0x151c0218026805b) (w 0x28c329802d0826 0x9240008037041a 0x9e00b8921000e 0x248401386b30699)) (q (w 0x83401e80070492 0xc00b80070002 0xdc01440178002 0x26240078adb0066) (w 0xae40038249004a 0x3e0008003002e 0xc41d481b70695 0x6240c6890b0666))) (q (q (w 0x9600080030492 0x28c1f7820f0a19 0x9e00080030492 0x5c00780250056) (w 0x3e0008003000e 0x3a014c16b0001 0x1c01b8029038e 0xa007c0010006)) (q (w 0xd02006c001001a 0xc04041842119ee 0x95c602890b041a 0x9244ab83630d66) (w 0xae40518023006e 0x400180070042 0x1c00b800d001e 0x10843c18738801f)))) (q (q (q (w 0xbb4179873b082e 0x1bdc1ed826108ae 0x8c39687210e46 0x1c6b7800f0146) (w 0x1a9c62640178002 0x1084322873901a6 0x348c17989a7082e 0x55c39186f707b6)) (q (w 0x28c011872d0e42 0x4001800f000e 0x4e439c4029802e 0x95c39687230dee) (w 0x1c0518023004e 0x55c0148017001e 0x4001800f000e 0x1c01e872c802f))) (q (q (w 0x5e00b8001001e 0x4001800f02b9 0x1e003801705c6 0x1c0d681110579) (w 0x1efc0af807c801f 0x1ecc3c880cf0e02 0x4ca00bc611000e 0x1d0437f84570072)) (q (w 0xa632986110f3a 0x49438b8421014d 0x20941bb402d818a 0xb341aa8ac302da) (w 0xc1c22b807d00ba 0x16d4302802d0276 0x3144df85b91082 0x194c30880070052))))))) (q (q (q (q (q (q (w 0xb600381d48053 0x1e6c476813b0e15 0xb4014c6110052 0x4001800f002e) (w 0x1efa018c00700c6 0xa4019c791019e 0x7400380630073 0xc600380310132)) (q (w 0x135c436806f02ed 0xf600380010206 0xeec20680c70029 0x5600083a30d3e) (w 0x1bc1e682790305 0x2fbc240807107c2 0x1c00a80ef0836 0x1060008003002b))) (q (q (w 0x1bc0568279080d 0x1c021c41b0902 0x6d407780010006 0xf601e804119d6) (w 0x1060008003000e 0xf6419f8b670901 0xa4024c325027e 0xa140008003002e)) (q (w 0x1c03180310082 0xc40208038802f 0xe0a014c00700c6 0xc1c1174039810e) (w 0x7c40eb80470716 0x904000800307de 0xa40da80ef0072 0xc0188041002e)))) (q (q (q (w 0x1c03186110002 0x1c0218000802f 0xc00e803c8053 0x612018c0070002) (w 0x2b6c6b18b4f053e 0x1c136801103de 0x1314227805e8023 0x193201cc0c5000e)) (q (w 0x1154610801b0422 0x1efc00380390f82 0xea200dc611018a 0x2f340d18053048a) (w 0x1cc01a87c08073 0xebc062801b0072 0xc3d9879108b2 0x5c01886110002))) (q (q (w 0x12dc11584ac8037 0x131410c80ff08e2 0xc2412a4035800e 0x16e401a82a10073) (w 0xc00388e710e6 0xf0c41f403d8002 0xe40044041800e 0x1c32b864f10d2)) (q (w 0xb3410f40098c22 0x30843d48829018a 0xd402080090073 0xa140008003007a) (w 0xf60808611000e 0xd43268c210fad 0x1f5443884211082 0x4001803d0f26))))) (q (q (q (q (w 0xf600382850c22 0x1f5422a81c110e1 0x205a021c7d70f26 0x23b4062806b006a) (w 0xc01e87c90f36 0x1c14286110002 0xc2412a85b8806b 0x1c47382a110e6)) (q (w 0xf401c8040807b 0x40430880070012 0x3ba004c6110086 0xe6003892117de) (w 0xd400080030012 0x1ac01c8816807b 0x1f243cd88ed018a 0xc00d8035007a))) (q (q (w 0x5c01886110002 0x2ef42218a0c8037 0x8142e5863b0cae 0x1efc22c83af018a) (w 0x1c3d987910f6a 0x13a424040358c22 0xcec10c847109de 0xaa01ec007098a)) (q (w 0x2fbc07782451956 0x2401e802b800e 0x6c00b80010006 0x205a004c031006a) (w 0x21c40358841005e 0x23b440a8227018a 0xd400487c90f36 0x2600d80310c22)))) (q (q (q (w 0x1c0da802d0129 0xa00dc009002f 0x1c14280010092 0xfbc1078b92805f) (w 0xd600080030482 0x6d400d802f01de 0x3cc00380310012 0x115c1c240098002)) (q (w 0x6e3968725060e 0x11d428780590cad 0x131407f844f096e 0x26c39d801b0dee) (w 0xc003800f06a2 0x108439487250002 0x1cea007c72d0e72 0x741a8809b0072))) (q (q (w 0x1c940008003001e 0x184439c84210e46 0x1cea007c0090e5a 0x13942958219046e) (w 0x1e42408ac904b6 0xbc408884d70bfe 0x1ca400380010206 0x1ce43088421002a)) (q (w 0xcec613842a802b 0x1bdc39d802b0432 0x541a8801b0136 0x1c0008003001e) (w 0x1ce421087230e4a 0x3cc004872d0c22 0x5600b800f8002 0x1cec1bd82311589)))))) (q (q (q (q (q (w 0x4fc20b833f0b46 0x15640c68149064a 0x33ac014401b800e 0x1c94396801b17a2) (w 0x1c0da80010006 0x5400d8bd1006a 0x1cb439280010006 0x3c0da80090e46)) (q (w 0x2600080f3000e 0x441d48d930251 0x28c14282491216 0xc007c18d000e) (w 0x1f200ac0090002 0x1ea438c883f06b6 0xc3c12e81de8037 0x21c438b827d0b72))) (q (q (w 0x6c00388e70842 0x3dc37f401d8c22 0x167431f88eb137e 0x195c326864f10d2) (w 0x184400d801d1842 0x194c05180010026 0x5a420d8033041a 0xdc12489210826)) (q (w 0x2405180010006 0x136c0944013802a 0x242c01283ef0a1a 0x400180070492) (w 0x3400981890146 0xac4c040158012 0x40018037004e 0x54004800d0026)))) (q (q (q (w 0x2f440b4873a8027 0x33fc490800f01ee 0x55c37b8723000e 0x23439d400f8002) (w 0x924007842b1956 0x193c2ce863f11d6 0x115c23a86570c9a 0x1ce437b8d230842)) (q (w 0x4c396872302ae 0x3430880010006 0xdec094400d8012 0x92466c890b004e) (w 0x24051800d036a 0x260008003000e 0xca410c84830711 0x191a006c00700c2))) (q (q (w 0x3403d81e1065a 0x2743a8400d9242 0x1c5c41b831701ea 0x239c21082a10e72) (w 0x492007c9570046 0xd4c1ea801b1506 0x8c18083b3070a 0x4e003806300ae)) (q (w 0x2b4421d8d9d01d1 0x190404983bd03ee 0x4c4490844d035e 0x2400683e10022) (w 0x560008003000e 0x1934306863f0026 0x4400784750cae 0xf8403180570332))))) (q (q (q (q (w 0x24003800d12ae 0x1ea007c0010006 0x341f0800f007e 0x2400080031242) (w 0xdc4151400d800e 0x340048061064e 0x3e0008003000e 0x108407889970409)) (q (w 0xcd41ef864b0e86 0x11422685e3078e 0x784195824100e2 0x2484007803b01de) (w 0x2400381990046 0x5c00680010006 0x27c0378108801b 0x120409b8b0f04b6))) (q (q (w 0x3e00380610262 0x13b41e889590901 0x422008c1e1000e 0x18bc05e8213078e) (w 0x3bc0f0801100de 0x96a009c00f000e 0x24241a3809f0af6 0x191c0c084e704e6)) (q (w 0xdc424081ed00e2 0x1bc0c3800f000e 0x15ec1e6401b8026 0x9ec1d882290ae2) (w 0x30140378071080e 0x1bc00d8005000e 0xc003800f0026 0x1600680090002)))) (q (q (q (w 0x2400080130005 0x1c00281b50027 0xc9c1584005801a 0x7600380610262) (w 0x7407780110099 0xc004800d000a 0x139a008c0070002 0xdc42408071020e)) (q (w 0x301403884068047 0x34002806f0046 0x400180070012 0x9ec21283cc804b) (w 0x8c012800b0032 0x1c00881b500de 0x240068005003a 0x3ba002c0010006))) (q (q (w 0x2052005c007003e 0x1f24016801500ee 0x1c2c3a888410c0a 0x1cb400481990f36) (w 0x1fec000800300ae 0x5c476400d800a 0x1f7c3e481e109c2 0x400180090332)) (q (w 0x248403d4011800a 0x2104302800d0022 0x1fec38580570ea2 0x240cc879b0e5a) (w 0x3600280010006 0x1c3ef83270545 0x1400080030012 0x16c0054011801a))))))))) (q (q (q (w 0x2400080030022 0xc490800d000a 0x3014113400b8002 0x4001801b001b) (w 0x46002800b0012 0x4403780230019 0x400180070016 0x242a002c0050012)) (q (w 0x240008003063e 0x2484077400b800a 0x40018cbb0016 0x2e0048005000e) (w 0x3aa006c8b50001 0x24c0e6825b080a 0x2c3c4838c91013e 0x60413983cd0902))) (q (w 0x6d412183e100e2 0x2c0378013001e 0x140068021000e 0x80030012) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h45 h55 h59 h61 h64 h92 h99 h101 h103 h104 h119 h120
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u111 := (R (R (R u103 (R (R Z2005 u99 99) u101 101) 103) u104 104) u119 119)
  have u71 := (R (R (R u103 (R (R Z2007 u99 99) u101 101) 103) u104 104) u119 119)
  have u109 := (R u45 Z2276 45)
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u7 := (R u71 Z300 71)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4118 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1087 18),(R u98 Z2151 98),Z3603⟩,⟨(R Z405 u104 104),Z1285,Z2537,Z3840⟩,⟨(R u45 Z634 45),Z1500,(R u63 (R u55 Z2821 55) 63),Z3945⟩,⟨(R u82 Z901 82),(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4147,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u55 Z1136 55),Z2229,Z3649⟩,⟨(R u65 Z452 65),(R u82 Z1331 82),(R u55 Z2607 55),Z3875⟩,⟨Z718,Z1528,Z2948,(R Z3964 u79 79)⟩,⟨Z948,(R u34 Z1813 34),Z3351,Z4044⟩⟩,⟨⟨Z184,(R u120 Z1212 120),(R (R Z2274 u107 107) u112 112),Z3735⟩,⟨Z529,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u120 Z2691 120),(R Z3909 u112 112)⟩,⟨Z783,Z1549,Z2997,Z3983⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),Z3467,Z4064⟩⟩,⟨⟨Z288,Z1248,Z2343,Z3793⟩,⟨Z596,Z1418,(R (R (R Z2750 u101 101) u119 119) u125 125),Z3926⟩,⟨Z820,(R (R Z1656 u95 95) u128 128),(R (R Z3094 u59 59) u64 64),Z4005⟩,⟨Z1051,Z2100,Z3559,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4123 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),(R u98 Z2160 98),Z3616⟩,⟨(R u1 Z417 1),(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨(R (R Z666 u79 79) u109 109),Z1504,(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128),(R Z3950 u107 107)⟩,⟨(R u82 Z907 82),(R u98 Z1740 98),(R Z3229 u128 128),Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4151,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1158 71),Z2233,Z3690⟩,⟨Z486,Z1341,(R (R (R Z2641 u99 99) u119 119) u123 123),Z3895⟩,⟨Z722,Z1533,(R (R Z2964 u123 123) u125 125),(R Z3968 u79 79)⟩,⟨Z953,(R u98 Z1841 98),Z3412,Z4049⟩⟩,⟨⟨(R u1 Z199 1),(R u120 Z1217 120),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3745⟩,⟨Z546,Z1399,Z2700,Z3913⟩,⟨Z787,Z1606,Z3004,Z3987⟩,⟨(R u18 Z986 18),(R u98 Z1948 98),Z3493,(R Z4070 u112 112)⟩⟩,⟨⟨(R u103 (R u71 Z330 71) 103),Z1262,Z2375,Z3803⟩,⟨(R Z614 u92 92),(R (R Z1469 u31 31) u61 61),(R u120 Z2781 120),Z3932⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4011⟩,⟨Z1059,(R u34 Z2119 34),Z3574,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4136 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),(R (R Z2193 u47 47) u59 59),Z3632⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨Z695,Z1513,Z2912,Z3955⟩,⟨(R u82 Z914 82),Z1766,Z3325,Z4034⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4156,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2241,Z3716⟩,⟨Z512,(R Z1362 u31 31),Z2647,Z3899⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),Z1538,Z2977,(R Z3974 u79 79)⟩,⟨Z963,(R u45 Z1872 45),Z3434,(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z225 65),(R u120 Z1224 120),(R u45 Z2330 45),Z3760⟩,⟨(R (R Z564 u79 79) u107 107),Z1403,Z2706,Z3918⟩,⟨Z792,(R (R Z1628 u31 31) u64 64),Z3013,Z3991⟩,⟨(R u82 Z1009 82),Z2029,Z3505,Z4074⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),Z1268,(R (R Z2379 u109 109) u112 112),Z3818⟩,⟨Z618,Z1478,Z2788,Z3937⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1695 65) 98),Z3196,Z4015⟩,⟨Z1069,(R u34 Z2128 34),Z3582,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4141,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1121 82),Z2224,Z3639⟩,⟨(R u65 Z446 65),(R u18 Z1308 18),(R u55 Z2595 55),Z3866⟩,⟨Z701,Z1519,(R (R Z2935 u59 59) u61 61),Z3960⟩,⟨Z935,(R u34 Z1801 34),Z3335,(R Z4039 u107 107)⟩⟩,⟨⟨⟨Z159,Z4161,Z159,Z159⟩,Z1196,Z2269,Z3722⟩,⟨Z521,(R (R Z1367 u31 31) u59 59),(R u120 Z2680 120),Z3903⟩,⟨Z779,Z1542,Z2991,(R Z3979 u79 79)⟩,⟨Z970,(R u34 Z1910 34),Z3462,Z4059⟩⟩,⟨⟨(R u65 Z237 65),(R u120 Z1228 120),(R u45 Z2335 45),Z3765⟩,⟨Z590,Z1411,(R Z2725 u61 61),Z3922⟩,⟨Z797,Z1646,Z3071,(R Z3999 u112 112)⟩,⟨Z1025,(R u45 Z2070 45),Z3540,(R Z4081 u107 107)⟩⟩,⟨⟨(R Z377 u7 7),Z1277,(R (R Z2460 u47 47) u64 64),Z3830⟩,⟨Z630,(R (R Z1495 u95 95) u125 125),(R u120 Z2795 120),Z3941⟩,⟨(R u18 Z891 18),(R u34 Z1719 34),(R (R Z3201 u61 61) u64 64),Z4019⟩,⟨Z1075,(R u34 Z2135 34),Z3594,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4119 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1088 18),(R u98 Z2154 98),Z3613⟩,⟨Z406,Z1286,Z2538,Z3841⟩,⟨(R u45 Z638 45),Z1501,(R u63 (R u55 Z2824 55) 63),Z3946⟩,⟨(R u82 Z902 82),(R u98 Z1736 98),(R (R Z3225 u125 125) u128 128),Z4026⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4148,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u55 Z1142 55),Z2230,Z3651⟩,⟨Z459,(R u82 Z1332 82),(R u55 Z2613 55),Z3878⟩,⟨Z719,Z1529,(R (R Z2959 u123 123) u125 125),(R Z3965 u79 79)⟩,⟨Z950,(R u34 Z1814 34),Z3357,Z4045⟩⟩,⟨⟨Z185,Z1213,(R u45 Z2283 45),Z3737⟩,⟨Z530,(R (R Z1393 u95 95) u123 123),(R u120 Z2692 120),Z3910⟩,⟨Z784,Z1550,Z2998,Z3984⟩,⟨(R u18 Z983 18),(R u34 Z1918 34),Z3488,Z4065⟩⟩,⟨⟨(R Z296 u66 66),Z1256,Z2345,Z3794⟩,⟨Z598,Z1447,(R (R (R Z2752 u101 101) u119 119) u125 125),Z3927⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z3096 u59 59) u64 64),Z4006⟩,⟨Z1053,(R (R Z2112 u107 107) u109 109),Z3560,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4133 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1103 82),(R u98 Z2163 98),Z3618⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨(R (R Z670 u79 79) u109 109),Z1507,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z3952 u112 112)⟩,⟨(R u82 Z909 82),(R u98 Z1742 98),Z3317,Z4031⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u71 Z1161 71),Z2235,Z3691⟩,⟨Z497,Z1343,(R (R Z2642 u119 119) u123 123),Z3896⟩,⟨Z723,Z1534,Z2965,(R (R Z3970 u79 79) u107 107)⟩,⟨Z960,(R (R Z1850 u99 99) u104 104),Z3417,Z4050⟩⟩,⟨⟨(R u1 Z212 1),(R u120 Z1218 120),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3756⟩,⟨(R (R Z560 u79 79) u107 107),Z1400,(R u55 Z2701 55),Z3915⟩,⟨Z789,Z1617,Z3007,Z3988⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z3495,Z4071⟩⟩,⟨⟨(R u103 (R u71 Z333 71) 103),Z1264,(R (R Z2376 u109 109) u112 112),Z3813⟩,⟨(R Z615 u92 92),(R (R Z1470 u31 31) u61 61),(R u120 Z2782 120),Z3933⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4012⟩,⟨Z1063,(R u34 Z2122 34),Z3575,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4138 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1113 82),(R (R Z2195 u47 47) u59 59),Z3633⟩,⟨(R u65 Z437 65),(R u18 Z1302 18),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨Z697,Z1514,Z2922,Z3956⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1769 u39 39),Z3327,Z4035⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1184,Z2242,Z3718⟩,⟨Z516,(R (R Z1363 u31 31) u59 59),(R Z2670 u56 56),Z3900⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1539,Z2978,(R Z3975 u79 79)⟩,⟨Z964,(R Z1875 u39 39),Z3439,(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z1225,(R u45 Z2331 45),Z3762⟩,⟨Z565,Z1404,Z2710,(R Z3919 u79 79)⟩,⟨Z793,(R (R Z1629 u31 31) u64 64),Z3015,Z3992⟩,⟨(R u82 Z1012 82),(R (R Z2034 u39 39) u56 56),Z3524,Z4076⟩⟩,⟨⟨(R (R u71 Z347 71) u79 79),Z1271,(R (R Z2456 u47 47) u64 64),Z3820⟩,⟨Z621,Z1479,Z2789,Z3938⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1714 34),(R (R Z3198 u61 61) u64 64),Z4016⟩,⟨Z1070,(R u34 Z2131 34),Z3589,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4142,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1126,Z2226,Z3641⟩,⟨(R u65 Z447 65),(R u82 Z1319 82),(R u55 Z2600 55),Z3868⟩,⟨Z706,Z1520,(R (R Z2938 u59 59) u61 61),(R Z3961 u79 79)⟩,⟨Z938,(R u34 Z1810 34),Z3337,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4165,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1199,(R (R Z2270 u107 107) u112 112),Z3724⟩,⟨Z522,Z1381,Z2681,Z3904⟩,⟨Z780,Z1545,Z2992,(R Z3980 u79 79)⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),Z3463,Z4060⟩⟩,⟨⟨Z275,Z1229,(R u45 Z2337 45),Z3767⟩,⟨Z591,Z1412,Z2733,Z3923⟩,⟨Z814,(R (R Z1653 u92 92) u95 95),Z3087,(R Z4000 u112 112)⟩,⟨Z1037,(R u45 Z2076 45),Z3542,(R Z4082 u107 107)⟩⟩,⟨⟨(R Z378 u7 7),Z1280,Z2488,Z3833⟩,⟨(R u45 Z631 45),(R (R Z1496 u95 95) u125 125),Z2799,Z3942⟩,⟨(R u18 Z894 18),(R u34 (R Z1729 u2 2) 34),Z3221,Z4020⟩,⟨Z1076,(R u34 Z2137 34),Z3595,(R (R Z4115 u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4121 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1089 18),(R u98 Z2157 98),Z3614⟩,⟨(R u1 Z408 1),Z1287,Z2539,Z3842⟩,⟨Z650,Z1502,(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3947⟩,⟨(R u82 Z903 82),(R u98 Z1737 98),(R (R Z3226 u125 125) u128 128),Z4027⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4149,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1150 u7 7) u31 31),Z2231,Z3661⟩,⟨(R Z483 u2 2),(R u82 Z1334 82),(R Z2618 u59 59),Z3879⟩,⟨Z720,Z1530,(R (R Z2960 u123 123) u125 125),(R Z3966 u79 79)⟩,⟨Z951,(R u34 Z1815 34),Z3392,Z4047⟩⟩,⟨⟨(R Z190 u66 66),(R u120 Z1215 120),(R u45 Z2285 45),Z3739⟩,⟨Z531,Z1395,Z2693,Z3911⟩,⟨Z785,Z1551,Z3001,Z3985⟩,⟨(R u18 Z984 18),(R u34 Z1922 34),Z3489,Z4066⟩⟩,⟨⟨(R Z298 u66 66),Z1259,Z2355,Z3799⟩,⟨Z604,Z1452,Z2753,(R Z3929 u107 107)⟩,⟨(R (R Z827 u79 79) u112 112),Z1659,Z3111,Z4007⟩,⟨Z1057,(R (R Z2116 u107 107) u109 109),Z3561,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4134 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1107 82),Z2174,Z3619⟩,⟨(R u1 Z423 1),(R u18 Z1296 18),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z671,Z1509,(R (R u120 (R (R Z2909 u104 104) u119 119) 120) u128 128),Z3953⟩,⟨(R u82 Z910 82),(R u98 (R Z1745 u66 66) 98),Z3318,Z4032⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4153,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u71 Z1167 71),Z2236,Z3694⟩,⟨Z498,Z1344,(R (R (R Z2645 u99 99) u119 119) u123 123),(R Z3897 u79 79)⟩,⟨(R (R Z747 u31 31) u47 47),Z1535,Z2966,(R (R Z3972 u79 79) u112 112)⟩,⟨Z961,(R u45 Z1860 45),Z3420,Z4051⟩⟩,⟨⟨(R u1 Z213 1),Z1222,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3758⟩,⟨(R (R Z561 u79 79) u107 107),Z1401,(R u55 Z2703 55),Z3916⟩,⟨Z790,Z1620,Z3010,Z3989⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),Z3496,Z4072⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),Z1265,(R (R Z2377 u109 109) u112 112),Z3816⟩,⟨(R Z616 u92 92),(R (R Z1471 u31 31) u61 61),(R u120 Z2783 120),Z3934⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4013⟩,⟨Z1064,(R u34 Z2125 34),Z3578,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4139 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1115 82),(R (R Z2196 u47 47) u59 59),Z3635⟩,⟨(R u65 Z440 65),(R u18 Z1303 18),(R u98 (R u82 Z2587 82) 98),Z3863⟩,⟨Z698,Z1515,(R (R Z2933 u59 59) u61 61),Z3958⟩,⟨Z917,Z1799,Z3328,Z4036⟩⟩,⟨⟨⟨Z141,Z4159,Z141,Z141⟩,Z1187,Z2247,Z3719⟩,⟨Z518,(R (R Z1364 u31 31) u59 59),(R u120 Z2678 120),Z3901⟩,⟨Z777,Z1540,Z2989,(R Z3976 u79 79)⟩,⟨Z966,Z1905,Z3452,Z4057⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u120 Z1226 120),(R u45 Z2332 45),Z3763⟩,⟨Z575,Z1406,(R u55 Z2712 55),Z3920⟩,⟨Z795,(R (R Z1630 u31 31) u64 64),Z3016,(R Z3995 u107 107)⟩,⟨(R Z1021 u92 92),Z2064,Z3525,Z4077⟩⟩,⟨⟨Z353,Z1273,(R (R Z2458 u47 47) u64 64),Z3823⟩,⟨(R u45 Z622 45),Z1481,(R u120 Z2793 120),Z3939⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1715 34),(R (R Z3199 u61 61) u64 64),Z4017⟩,⟨Z1072,(R u34 Z2132 34),Z3591,Z4100⟩⟩⟩,⟨⟨⟨⟨Z88,Z4143,Z88,Z88⟩,Z1129,Z2227,Z3642⟩,⟨(R u65 Z449 65),(R u82 Z1322 82),(R u55 Z2601 55),Z3873⟩,⟨Z710,Z1525,Z2946,(R Z3962 u79 79)⟩,⟨Z940,(R u34 Z1811 34),Z3339,Z4042⟩⟩,⟨⟨⟨Z172,Z4166,Z172,Z172⟩,Z1210,(R (R Z2271 u107 107) u112 112),Z3730⟩,⟨Z524,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2682,Z3905⟩,⟨Z781,Z1546,Z2994,Z3981⟩,⟨(R u18 Z972 18),(R u34 Z1912 34),Z3464,Z4062⟩⟩,⟨⟨Z282,Z1235,(R u45 Z2339 45),Z3774⟩,⟨Z592,Z1413,(R (R (R Z2747 u101 101) u119 119) u125 125),Z3924⟩,⟨Z815,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3092 u59 59) u64 64),Z4003⟩,⟨Z1038,(R u45 Z2077 45),Z3543,(R Z4085 u112 112)⟩⟩,⟨⟨(R u71 Z385 71),Z1282,Z2511,Z3835⟩,⟨Z632,(R (R Z1497 u95 95) u125 125),Z2804,Z3943⟩,⟨(R u18 Z896 18),(R u98 Z1731 98),Z3222,Z4021⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3596,(R Z4116 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4122 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1093 18),(R u98 Z2158 98),Z3615⟩,⟨(R u1 Z414 1),Z1288,(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨Z652,Z1503,(R u120 Z2898 120),Z3948⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),(R (R Z3227 u125 125) u128 128),Z4028⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4150,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1156,Z2232,Z3670⟩,⟨(R Z484 u2 2),(R Z1337 u92 92),Z2624,Z3881⟩,⟨Z721,Z1532,(R (R Z2961 u123 123) u125 125),(R Z3967 u79 79)⟩,⟨Z952,(R u98 Z1839 98),Z3395,Z4048⟩⟩,⟨⟨Z194,Z1216,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3741⟩,⟨Z541,Z1398,Z2697,Z3912⟩,⟨Z786,Z1552,Z3003,Z3986⟩,⟨(R u18 Z985 18),(R u34 Z1923 34),Z3491,(R Z4068 u107 107)⟩⟩,⟨⟨(R u71 Z329 71),Z1260,Z2374,Z3800⟩,⟨(R Z612 u92 92),Z1453,(R Z2776 u56 56),(R Z3931 u112 112)⟩,⟨Z830,(R u34 (R u1 Z1663 1) 34),(R (R Z3118 u123 123) u128 128),Z4008⟩,⟨Z1058,Z2117,Z3572,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4135 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1108 82),(R (R Z2191 u47 47) u59 59),Z3620⟩,⟨(R u1 Z426 1),(R u18 Z1297 18),(R u98 (R u82 Z2577 82) 98),Z3859⟩,⟨Z694,Z1510,(R (R u120 (R (R Z2910 u104 104) u119 119) 120) u128 128),Z3954⟩,⟨(R u82 Z912 82),Z1754,Z3323,Z4033⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4155,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1177 u95 95) u119 119),Z2240,Z3697⟩,⟨(R Z510 u66 66),Z1349,(R (R (R Z2646 u99 99) u119 119) u123 123),Z3898⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),Z1536,Z2972,(R Z3973 u79 79)⟩,⟨Z962,(R u45 Z1861 45),Z3432,Z4052⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u120 Z1223 120),Z2329,Z3759⟩,⟨(R (R Z563 u79 79) u107 107),Z1402,(R u55 Z2704 55),Z3917⟩,⟨Z791,Z1623,Z3012,Z3990⟩,⟨(R u82 Z1000 82),Z2026,Z3498,Z4073⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),Z1267,(R (R Z2378 u109 109) u112 112),Z3817⟩,⟨(R Z617 u92 92),(R (R Z1473 u31 31) u61 61),Z2787,Z3935⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1694 65) 98),Z3177,Z4014⟩,⟨Z1065,(R u34 Z2126 34),Z3579,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4140 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1120 82),Z2223,Z3637⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),Z2594,Z3864⟩,⟨Z700,Z1516,(R (R Z2934 u59 59) u61 61),Z3959⟩,⟨Z934,(R u34 Z1800 34),Z3333,Z4037⟩⟩,⟨⟨⟨Z158,Z4160,Z158,Z158⟩,Z1190,Z2265,Z3721⟩,⟨Z519,(R (R Z1366 u31 31) u59 59),(R u120 Z2679 120),Z3902⟩,⟨Z778,Z1541,Z2990,(R Z3978 u79 79)⟩,⟨Z967,(R u34 Z1906 34),Z3460,Z4058⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u120 Z1227 120),(R u45 Z2333 45),Z3764⟩,⟨Z588,Z1407,(R u55 Z2716 55),Z3921⟩,⟨Z796,(R (R Z1631 u31 31) u64 64),Z3017,(R Z3996 u107 107)⟩,⟨Z1023,(R u45 Z2065 45),Z3539,Z4078⟩⟩,⟨⟨(R Z374 u7 7),Z1274,(R (R Z2459 u47 47) u64 64),Z3824⟩,⟨(R u45 Z628 45),Z1490,(R u120 Z2794 120),(R Z3940 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1716 34),(R (R Z3200 u61 61) u64 64),Z4018⟩,⟨Z1074,(R u34 Z2134 34),Z3593,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4144,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u55 Z1133 55),Z2228,Z3644⟩,⟨(R u65 Z450 65),(R u82 Z1323 82),(R u55 Z2606 55),Z3874⟩,⟨Z713,Z1527,Z2947,(R Z3963 u79 79)⟩,⟨Z941,(R u34 Z1812 34),Z3341,Z4043⟩⟩,⟨⟨⟨Z175,Z4167,Z175,Z175⟩,Z1211,(R (R Z2272 u107 107) u112 112),Z3733⟩,⟨Z525,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u120 Z2690 120),(R Z3907 u107 107)⟩,⟨Z782,Z1548,Z2995,Z3982⟩,⟨(R u18 Z974 18),(R u34 Z1916 34),Z3465,Z4063⟩⟩,⟨⟨Z287,Z1247,Z2341,Z3789⟩,⟨Z595,Z1414,(R (R Z2748 u119 119) u125 125),Z3925⟩,⟨Z817,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z3093 u59 59) u64 64),Z4004⟩,⟨Z1046,Z2088,Z3553,(R Z4086 u112 112)⟩⟩,⟨⟨(R u71 Z387 71),Z1283,Z2525,Z3837⟩,⟨(R u45 Z633 45),(R (R Z1499 u95 95) u125 125),(R u63 (R u55 Z2817 55) 63),Z3944⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1732 98),Z3223,(R Z4023 u107 107)⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3602,(R Z4117 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
