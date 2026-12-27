import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 999887088878043278) (lf 16242221170) (lf 999887088878043278) (lf 999887088878043278)) (lf 68723839311901) (lf 14967038111)) (node (node (lf 918828891648401546) (lf 9664225296) (lf 918828891648401546) (lf 918828891648401546)) (lf 56628540203047) (lf 14564270217) (lf 136904835670185)) (node (node (lf 10403111059) (lf 133051511095326) (lf 10403111059) (lf 10403111059)) (lf 1360113478899417102) (lf 123709085524113) (lf 139104933028021)) (node (node (lf 7969714099905612644488) (lf 13825065024) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416622741) (lf 66526963769431) (lf 3162391))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 53328528777241) (lf 138554572243056) (lf 53328528777241) (lf 53328528777241)) (lf 581699) (lf 1013431976714698912)) (node (node (lf 113809185431691) (lf 100065759117336) (lf 113809185431691) (lf 113809185431691)) (lf 8486322021408760414342) (lf 15906480331) (lf 1135039063399366860)) (node (node (lf 17044108140563) (lf 1876131) (lf 17044108140563) (lf 17044108140563)) (lf 35737416622097) (lf 117661972979858) (lf 136904768684216)) (node (node (lf 87421711769747) (lf 868419) (lf 87421711769747) (lf 87421711769747)) (lf 828762948696850582) (lf 136903762043081) (lf 3227941))) (node (node (node (lf 92919001325703) (lf 3342697) (lf 92919001325703) (lf 92919001325703)) (lf 123705863938193) (lf 56630687948871) (lf 57731273252903)) (node (node (lf 7600842271574581174410) (lf 10940022812) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 15637749897) (lf 131405532717199) (lf 132507057856721)) (node (node (lf 118208171548823) (lf 123156980039726) (lf 118208171548823) (lf 118208171548823)) (lf 797232803100295312) (lf 14832836821) (lf 14020088509751603462204)) (node (node (lf 121506840682651) (lf 14362034262) (lf 121506840682651) (lf 121506840682651)) (lf 94300641405253634983526424) (lf 6241869899) (lf 3162419))) (node (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (lf 434221) (lf 5436416071) (lf 1071983720075411622)) (node (node (lf 7674638256168252850316) (lf 138548935098396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094009357) (lf 62128917192777) (lf 134706483585203)) (node (node (lf 7896026205551422750854) (lf 131953610063926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 6863008549520194945170) (lf 122610110881991) (lf 3227907)) (node (node (lf 10551681742394114621454) (lf 16241279066) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 3959775259) (lf 53332555702301) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 1335431) (lf 1335431)) (node (lf 18144022470681) (lf 16913309820) (lf 18144022470681) (lf 18144022470681)) (lf 103916399599773) (lf 53332555800657)) (node (node (lf 25840603766799) (lf 123154966773776) (lf 25840603766799) (lf 25840603766799)) (lf 96218610196615) (lf 50033081294923) (lf 9150666052578913616040)) (node (node (lf 14161240211) (lf 12214255651) (lf 14161240211) (lf 14161240211)) (lf 97318524510351) (lf 8265082710607389065360) (lf 9298276040562678857908)) (node (node (lf 7969822190145161560200) (lf 827456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16443154581) (lf 66526963769429) (lf 3522841))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (lf 35736342700049) (lf 696393) (lf 106994141370980030466244642)) (node (node (lf 96217938927759) (lf 117657945423896) (lf 96217938927759) (lf 96217938927759)) (lf 2751782921) (lf 15906611405) (lf 16175194319)) (node (node (lf 30238650327059) (lf 1335402) (lf 30238650327059) (lf 30238650327059)) (lf 35737416572945) (lf 6241820755) (lf 1024059)) (node (node (lf 102814874558603) (lf 16912449603) (lf 102814874558603) (lf 102814874558603)) (lf 100617260679318) (lf 123709622493337) (lf 3162407))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (lf 1008894837821472912) (lf 113812943986823) (lf 1612345298024710182)) (node (node (lf 82208726765350394861289480) (lf 10469531676) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 58827831894059) (lf 8781587041621250719886) (lf 1085498367919587536)) (node (node (lf 100615985488019) (lf 136351119769646) (lf 100615985488019) (lf 100615985488019)) (lf 1080961228892078224) (lf 14832803989) (lf 139104127525053)) (node (node (lf 121506572230797) (lf 126458199326806) (lf 121506572230797) (lf 121506572230797)) (lf 136901614297257) (lf 6107586587) (lf 3359031))) (node (node (node (lf 10403045515) (lf 3391869) (lf 10403045515) (lf 10403045515)) (lf 1482915) (lf 7047094345) (lf 66527500754985)) (node (node (lf 1812111379) (lf 100066161770526) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 132505178595533) (lf 134156727763122)) (node (node (lf 84628054252200188107210760) (lf 12482773050) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4094074931) (lf 122609976631447) (lf 3350935)) (node (node (lf 1288046537603203086) (lf 126458870415456) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 102816351084699) (lf 123709890928797) (lf 3547567)))) (node (node (node (node (lf 89070240874630) (lf 3490135) (lf 89070240874630) (lf 89070240874630)) (node (lf 18144022437905) (lf 136354877866086) (lf 18144022437905) (lf 18144022437905)) (lf 139100905906333) (lf 1585320401323032608)) (node (node (lf 43432789794827) (lf 9664544784) (lf 43432789794827) (lf 43432789794827)) (lf 127004935774343) (lf 13691871370) (lf 7181459499)) (node (node (lf 29139004497941) (lf 1335360) (lf 29139004497941) (lf 29139004497941)) (lf 792729753094504590) (lf 50033618231379) (lf 1693419988130267192)) (node (node (lf 32437673631771) (lf 16107044928) (lf 32437673631771) (lf 32437673631771)) (lf 11437233557518980268054) (lf 66526426767385) (lf 3359007))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (lf 88521357631641) (lf 1745097) (lf 827491)) (node (node (lf 113810124955787) (lf 126454038577176) (lf 113810124955787) (lf 113810124955787)) (lf 12416524455) (lf 1695823) (lf 16040714415)) (node (node (lf 47832447049751) (lf 16241680498) (lf 47832447049751) (lf 47832447049751)) (lf 91882494649641645356941328) (lf 5973385237) (lf 876635)) (node (node (lf 1286173) (lf 13825253454) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 136904298930329) (lf 3309867))) (node (node (node (lf 900812294652502150) (lf 3277173) (lf 900812294652502150) (lf 900812294652502150)) (lf 417827) (lf 118211393151111) (lf 128108608413863)) (node (node (lf 114908697059469) (lf 123155772080156) (lf 114908697059469) (lf 114908697059469)) (lf 96218878664843) (lf 1712209) (lf 1085497268139327664)) (node (node (lf 118208171532423) (lf 113261912113206) (lf 118208171532423) (lf 118208171532423)) (lf 102816619602099) (lf 48934106587207) (lf 139104060407996)) (node (node (lf 6936696433977169445004) (lf 136353804124246) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 833265998702641304) (lf 53332555817045) (lf 3522871))) (node (node (node (lf 13624369291) (lf 85771570872336) (lf 13624369291) (lf 13624369291)) (lf 1482925) (lf 14027399367) (lf 132506789404873)) (node (node (lf 5570224147) (lf 117658348077086) (lf 5570224147) (lf 5570224147)) (lf 12684992653) (lf 114912858284177) (lf 112434528969722038816768052)) (node (node (lf 101715631349911) (lf 15369453626) (lf 101715631349911) (lf 101715631349911)) (lf 3825639445) (lf 999917878962176150) (lf 3547567)) (node (node (lf 122606352326799) (lf 136354475212896) (lf 122606352326799) (lf 122606352326799)) (lf 846779546229620890) (lf 139103053717661) (lf 3260741)))) (node (node (node (node (lf 1543626759) (lf 3359067) (lf 1543626759) (lf 1543626759)) (node (lf 53328528793617) (lf 16643981418) (lf 53328528793617) (lf 53328528793617)) (lf 1441187618913452080) (lf 123710025212065)) (node (node (lf 43433863536647) (lf 138548129792016) (lf 43433863536647) (lf 43433863536647)) (lf 127005875298439) (lf 7315529805) (lf 139104396091597)) (node (node (lf 117108525703317) (lf 14362632278) (lf 117108525703317) (lf 117108525703317)) (lf 1071952929991475342) (lf 63227757748243) (lf 136905641107641)) (node (node (lf 50029859659795) (lf 13825065027) (lf 50029859659795) (lf 50029859659795)) (lf 1396146124410372118) (lf 119311441764505) (lf 3490079))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (lf 123705863954585) (lf 1876181) (lf 1908965)) (node (node (lf 113811198697607) (lf 136349643374616) (lf 113811198697607) (lf 113811198697607)) (lf 11879653513) (lf 1504246261309030414) (lf 1657386792527921232)) (node (node (lf 100615582834835) (lf 16912769148) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 14564368595) (lf 8389566557)) (node (node (lf 85835946946058649289785356) (lf 131955220676686) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 66524279136281) (lf 9150562459341049888920) (lf 3457327))) (node (node (node (lf 5033287691) (lf 3375481) (lf 5033287691) (lf 5033287691)) (lf 1466531) (lf 963883583378350214) (lf 1071984270166999238)) (node (node (lf 114909770817673) (lf 10469851164) (lf 114909770817673) (lf 114909770817673)) (lf 837764100167843978) (lf 53331750412305) (lf 64329148424243)) (node (node (lf 7895918115861830975622) (lf 12214640694) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 102816619585683) (lf 1540278906820018198) (lf 1949918)) (node (node (lf 8117414155484147122316) (lf 1876058) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1116994424494424216) (lf 68725718605853) (lf 3309885))) (node (node (node (lf 86321394720907) (lf 95667175669776) (lf 86321394720907) (lf 86321394720907)) (lf 1368103) (lf 14564335817) (lf 128108608430249)) (node (node (lf 10134659219) (lf 15369224222) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 132506252353741) (lf 136905641320629)) (node (node (lf 101715631349897) (lf 133053390143546) (lf 101715631349897) (lf 101715631349897)) (lf 12685058227) (lf 1777753) (lf 3260681)) (node (node (lf 122606218043535) (lf 1876074) (lf 122606218043535) (lf 122606218043535)) (lf 35738221977629) (lf 15101321431) (lf 3227975))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3490127) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 999887088878010510) (lf 16643981413) (lf 999887088878010510) (lf 999887088878010510)) (lf 95509714816837451367415836) (lf 14966972575)) (node (node (lf 918828892453707914) (lf 113259361976336) (lf 918828892453707914) (lf 918828892453707914)) (lf 88859811084653856798556166) (lf 15638012041) (lf 9150666052579048063176)) (node (node (lf 12013723795) (lf 136350046027806) (lf 12013723795) (lf 12013723795)) (lf 1360113478899384334) (lf 132505178546321) (lf 9298276040563618513076)) (node (node (lf 7969822190145161576596) (lf 14362001472) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16443187381) (lf 53332287348761) (lf 3211543))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 35736342732817) (lf 138554706460786) (lf 35736342732817) (lf 35736342732817)) (lf 614467) (lf 1013431976446263456)) (node (node (lf 87420906365063) (lf 102264782405656) (lf 87420906365063) (lf 87420906365063)) (lf 1384489) (lf 13758980237) (lf 1080994217999302828)) (node (node (lf 30238650343447) (lf 15435874339) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446959) (lf 133055135768722) (lf 1024115)) (node (node (lf 87421711769739) (lf 16107044931) (lf 87421711769739) (lf 87421711769739)) (lf 101167352135846) (lf 119311441666201) (lf 3260709))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (lf 123705863905425) (lf 98531217785703672605851654) (lf 1612345848116297798)) (node (node (lf 7600842271574581174406) (lf 100066027552796) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8560118009301034123400) (lf 122609439662223) (lf 132507057856689)) (node (node (lf 100615582834823) (lf 15369355310) (lf 100615582834823) (lf 100615582834823)) (lf 1080961229026328744) (lf 16443449557) (lf 139104664527069)) (node (node (lf 86322065875085) (lf 123159664394326) (lf 86322065875085) (lf 86322065875085)) (lf 101717107974297) (lf 51133398212635) (lf 3277107))) (node (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (lf 10773348927599370633250) (lf 5973286983) (lf 1908841)) (node (node (lf 7674638256168252850312) (lf 10603487262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686315) (lf 53331750363153) (lf 133605898215603)) (node (node (lf 1253401) (lf 133053121708086) (lf 1253401) (lf 1253401)) (lf 8929043885775664726162) (lf 122610110881943) (lf 3285391)) (node (node (lf 1288047087694594070) (lf 16643981402) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 103916399648939) (lf 68725987057693) (lf 3473729)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 18144022470673) (lf 15435907174) (lf 18144022470673) (lf 18144022470673)) (lf 139100906021037) (lf 53332287299617)) (node (node (lf 43432789811215) (lf 9664503824) (lf 43432789811215) (lf 43432789811215)) (lf 127005338443943) (lf 58829174317131) (lf 7315742819)) (node (node (lf 14161436819) (lf 12215148598) (lf 14161436819) (lf 14161436819)) (lf 131403519221931) (lf 8855378520966094717072) (lf 2039929)) (node (node (lf 1269787) (lf 1876032) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 66526426865689) (lf 3244315))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (lf 53328528744465) (lf 827465) (lf 126459139874978)) (node (node (lf 113810124972175) (lf 10201284632) (lf 113810124972175) (lf 113810124972175)) (lf 7046832169) (lf 14832738445) (lf 16175194287)) (node (node (lf 47830836371475) (lf 16107044899) (lf 47830836371475) (lf 47830836371475)) (lf 62126769446953) (lf 7852433491) (lf 942187)) (node (node (lf 102815008776339) (lf 117661569302606) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 136903762026649) (lf 3211559))) (node (node (node (lf 110512261177481) (lf 3506545) (lf 110512261177481) (lf 110512261177481)) (lf 1008894837687255184) (lf 127008023060679) (lf 131407277777123)) (node (node (lf 82209907429036952849072140) (lf 113260167282716) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 58827026554891) (lf 8781650092566125297806) (lf 1085498367919587504)) (node (node (lf 118208171532435) (lf 102266795671606) (lf 118208171532435) (lf 118208171532435)) (lf 1466419) (lf 16443416725) (lf 139104597410012)) (node (node (lf 103914654638229) (lf 14362165334) (lf 103914654638229) (lf 103914654638229)) (lf 136901614297241) (lf 6107521051) (lf 3424567))) (node (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (lf 1417385) (lf 5436416009) (lf 108807456308923179341512744)) (node (node (lf 3422724115) (lf 102265185058846) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 114912858316945) (lf 1099011914909499570)) (node (node (lf 84122774184073) (lf 113262180548666) (lf 84122774184073) (lf 84122774184073)) (lf 3557187605) (lf 118211661586583) (lf 3449251)) (node (node (lf 88521357615247) (lf 15033253984) (lf 88521357615247) (lf 88521357615247)) (lf 103366643826858) (lf 139103322218701) (lf 3178821)))) (node (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (node (lf 35736342749209) (lf 138553901154406) (lf 35736342749209) (lf 35736342749209)) (lf 851282596235411612) (lf 1585320401054597152)) (node (node (lf 43433863536651) (lf 131951059927056) (lf 43433863536651) (lf 43433863536651)) (lf 100617059360903) (lf 1679437) (lf 7181262891)) (node (node (lf 86321931657363) (lf 13825064995) (lf 86321931657363) (lf 86321931657363)) (lf 1071953480082866342) (lf 63227757764691) (lf 1693419988130136120)) (node (node (lf 50029859676187) (lf 16241279040) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501828646) (lf 103972048106303450790821912) (lf 3408159))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (lf 88521357631633) (lf 1876169) (lf 860261)) (node (node (lf 113811198697611) (lf 10201415704) (lf 113811198697611) (lf 113811198697611)) (lf 11342766217) (lf 44535523106831) (lf 1080995317645164718)) (node (node (lf 84023517438318590189256710) (lf 16643981347) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318524526737) (lf 7852499029) (lf 876603)) (node (node (lf 33537051025421) (lf 15369617486) (lf 33537051025421) (lf 33537051025421)) (lf 35737953558553) (lf 136903761928345) (lf 3326251))) (node (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (lf 811043) (lf 127007486173319) (lf 131407143526599)) (node (node (lf 114909770817679) (lf 10469810204) (lf 114909770817679) (lf 114909770817679)) (lf 102815948431499) (lf 53331750412365) (lf 1990771)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 133602945179827) (lf 1540279456911474758) (lf 1139544861982818492)) (node (node (lf 8117288054694580748428) (lf 138552827412566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1116994424628740264) (lf 68725987057755) (lf 3211577))) (node (node (node (lf 13624500363) (lf 86871082516496) (lf 13624500363) (lf 13624500363)) (lf 1876141) (lf 14564270279) (lf 132506789404841)) (node (node (lf 3422773267) (lf 10603937822) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 132506252353743) (lf 112434676543674628493180980)) (node (node (lf 119307817394327) (lf 126456320278586) (lf 119307817394327) (lf 119307817394327)) (lf 7852204085) (lf 972895731106496662) (lf 3383707)) (node (node (lf 87421577519247) (lf 138553498501216) (lf 87421577519247) (lf 87421577519247)) (lf 102816283967642) (lf 139103053652125) (lf 3293509)))) (node (node (node (node (lf 2617368583) (lf 3539291) (lf 2617368583) (lf 2617368583)) (node (lf 53330676293663) (lf 16912449642) (lf 53330676293663) (lf 53330676293663)) (lf 1441187618913452064) (lf 123709890961617)) (node (node (lf 43433863667727) (lf 85772107743256) (lf 43433863667727) (lf 43433863667727)) (lf 6715398561535624495238) (lf 6241755149) (lf 139104396091565)) (node (node (lf 954862087250813074) (lf 737315) (lf 954862087250813074) (lf 954862087250813074)) (lf 1450033) (lf 102158438020455122562727954) (lf 136905574121688)) (node (node (lf 50029859659787) (lf 14362001475) (lf 50029859659787) (lf 50029859659787)) (lf 101717107957927) (lf 123709622509769) (lf 3522847))) (node (node (node (lf 9740205152083120300038) (lf 3539303) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 123705863954577) (lf 125358554317000) (lf 1941733)) (node (node (lf 113811198828687) (lf 138548666662936) (lf 113811198828687) (lf 113811198828687)) (lf 15637815465) (lf 1504245711217672206) (lf 1657386792527921200)) (node (node (lf 118207768879251) (lf 100067235512366) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849681) (lf 14832804051) (lf 8389566525)) (node (node (lf 85837127663781805736280084) (lf 133054732320846) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023605) (lf 9150593986187708924056) (lf 3506479))) (node (node (node (lf 2885902347) (lf 3424633) (lf 2885902347) (lf 2885902347)) (lf 1859747) (lf 1035941177416278150) (lf 1071984270166999206)) (node (node (lf 6493974569610265067656) (lf 131951865233436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 62127843434513) (lf 7718330419)) (node (node (lf 7896026205551489900690) (lf 15369420854) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 133603213631667) (lf 122610110882003) (lf 3162371)) (node (node (lf 8117414157133615890572) (lf 15435874394) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1531963) (lf 68725987057749) (lf 3350935))) (node (node (node (lf 95117487743115) (lf 100065222246416) (lf 95117487743115) (lf 95117487743115)) (lf 30239724216359) (lf 15638077641) (lf 136905372803273)) (node (node (lf 10403094675) (lf 126454441230366) (lf 10403094675) (lf 10403094675)) (lf 26941189316623) (lf 123709085556881) (lf 139104664576213)) (node (node (lf 119309428072601) (lf 136351925076026) (lf 119309428072601) (lf 119309428072601)) (lf 12148170901) (lf 53332287348821) (lf 3326217)) (node (node (lf 720663361889681550) (lf 16107044965) (lf 720663361889681550) (lf 720663361889681550)) (lf 68723839311925) (lf 15101321423) (lf 3293511))))) (node (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 16644874360) (lf 999886538786652302) (lf 999886538786652302)) (lf 103916399665309) (lf 1008928926440472734)) (node (node (lf 918828892453732493) (lf 117657408552976) (lf 918828892453732493) (lf 918828892453732493)) (lf 88859811120682653817520134) (lf 8560262142083443769480) (lf 8855486620552901755048)) (node (node (lf 14161207443) (lf 138549069316126) (lf 14161207443) (lf 14161207443)) (lf 1360112928808026126) (lf 132506252353681) (lf 9150688575524852891828)) (node (node (lf 7969822186296669536392) (lf 737344) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685058197) (lf 66526426882121) (lf 3424537))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 53328528777233) (lf 138555109113976) (lf 53328528777233) (lf 53328528777233)) (lf 680003) (lf 1013430876934635680)) (node (node (lf 96216999387271) (lf 10201071640) (lf 96216999387271) (lf 96216999387271)) (lf 3288670247) (lf 14832771277) (lf 1135037413527748780)) (node (node (lf 47830836387863) (lf 15436374118) (lf 47830836387863) (lf 47830836387863)) (lf 62125695688721) (lf 1744981) (lf 1024107)) (node (node (lf 102815008792731) (lf 16241279043) (lf 102815008792731) (lf 102815008792731)) (lf 101167352135830) (lf 136903762043033) (lf 3309861))) (node (node (node (lf 110512261111943) (lf 3375473) (lf 110512261111943) (lf 110512261111943)) (lf 1008894837821505688) (lf 98531217821732469624815622) (lf 1612345848116297766)) (node (node (lf 7600842271574514024582) (lf 102265050841116) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1400875) (lf 8781650092566125297862) (lf 132507057660081)) (node (node (lf 118207768879239) (lf 11677810734) (lf 118207768879239) (lf 118207768879239)) (lf 1080961229026328720) (lf 14564368533) (lf 139104664527037)) (node (node (lf 121506572230805) (lf 14362124374) (lf 121506572230805) (lf 121506572230805)) (lf 136901614297269) (lf 6241869851) (lf 3309875))) (node (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (lf 1384611) (lf 7047028807) (lf 66528037642343)) (node (node (lf 7674638256168252833928) (lf 10940039198) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992683) (lf 62128917192721) (lf 134156727894226)) (node (node (lf 84626873552489231146975240) (lf 136351656640566) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1482805) (lf 119311441649815) (lf 3293443)) (node (node (lf 1288047087694594062) (lf 16912449626) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 103916399648923) (lf 105181121517887267174711324) (lf 3506497)))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 35736342749213) (lf 131956831289446) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021021) (lf 1585320401323098192)) (node (node (lf 43433863553039) (lf 15369109520) (lf 43433863553039) (lf 43433863553039)) (lf 100616656707719) (lf 58829979639883) (lf 59930564976683)) (node (node (lf 1220629) (lf 12483584058) (lf 1220629) (lf 1220629)) (lf 131403384971431) (lf 8855446076609772716176) (lf 66527500640313)) (node (node (lf 17044376608787) (lf 15435874368) (lf 17044376608787) (lf 17044376608787)) (lf 31339772796967) (lf 66526963769417) (lf 3326235))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (lf 53330676293657) (lf 11953940565911115726914) (lf 133056209641634)) (node (node (lf 113811198713999) (lf 123155503644696) (lf 113811198713999) (lf 113811198713999)) (lf 3825541129) (lf 15906480269) (lf 16040911055)) (node (node (lf 30238650327047) (lf 16107462768) (lf 30238650327047) (lf 30238650327047)) (lf 62126769446929) (lf 6241853525) (lf 942171)) (node (node (lf 102815008776331) (lf 13825163342) (lf 102815008776331) (lf 102815008776331)) (lf 35737953558581) (lf 136904298930377) (lf 3309863))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (lf 319523) (lf 118210990497927) (lf 128108608643271)) (node (node (lf 82209907429036952849072136) (lf 117658213859356) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 90068884532266470469812234) (lf 8781650092566125265038) (lf 1085498367919390896)) (node (node (lf 118209782145171) (lf 12214337590) (lf 118209782145171) (lf 118209782145171)) (lf 30240126951443) (lf 9003002018649834406036) (lf 139104597409980)) (node (node (lf 103914654638221) (lf 131955757547606) (lf 103914654638221) (lf 103914654638221)) (lf 136901614280857) (lf 12765561280206010400794) (lf 3473719))) (node (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (lf 1482921) (lf 7047159881) (lf 108807751488355205353373736)) (node (node (lf 1812127763) (lf 10603724830) (lf 1812127763) (lf 1812127763)) (lf 11879686285) (lf 123709085573321) (lf 133605831098546)) (node (node (lf 101715094462613) (lf 12482986042) (lf 101715094462613) (lf 101715094462613)) (lf 7852171315) (lf 122609976533143) (lf 3482023)) (node (node (lf 122606352326811) (lf 131956428636256) (lf 122606352326811) (lf 122606352326811)) (lf 103366643826842) (lf 123709890863261) (lf 3195205)))) (node (node (node (node (lf 2617319431) (lf 3211609) (lf 2617319431) (lf 2617319431)) (node (lf 53328528793625) (lf 16107044970) (lf 53328528793625) (lf 53328528793625)) (lf 1135011022027194524) (lf 123710025212121)) (node (node (lf 25840603750407) (lf 133050571571216) (lf 25840603750407) (lf 25840603750407)) (lf 127005875364007) (lf 6241755211) (lf 1941613)) (node (node (lf 99516071190675) (lf 13825761358) (lf 99516071190675) (lf 99516071190675)) (lf 1071953480082866318) (lf 63228026216531) (lf 1693419987324829752)) (node (node (lf 50029725442067) (lf 16643981376) (lf 50029725442067) (lf 50029725442067)) (lf 1396146674501828630) (lf 123709622509781) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3359079) (lf 13356032135) (lf 13356032135)) (lf 123705863954589) (lf 1745101) (lf 958565)) (node (node (lf 96217938911367) (lf 131951596797976) (lf 96217938911367) (lf 96217938911367)) (lf 15637749927) (lf 1504246261309063238) (lf 1974385)) (node (node (lf 84023517546404981246148614) (lf 16644333688) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030849709) (lf 6241820693) (lf 745531)) (node (node (lf 51131384569883) (lf 126457662455886) (lf 51131384569883) (lf 51131384569883)) (lf 66524816023607) (lf 9150593986187843240136) (lf 3359023))) (node (node (node (lf 1812062219) (lf 3342709) (lf 1812062219) (lf 1812062219)) (lf 1368227) (lf 127008023044231) (lf 131407143526567)) (node (node (lf 114909770817677) (lf 15369207836) (lf 114909770817677) (lf 114909770817677)) (lf 102816082649227) (lf 53331750412361) (lf 7852679251)) (node (node (lf 118209782145159) (lf 12214550582) (lf 118209782145159) (lf 118209782145159)) (lf 102816485367955) (lf 1540279456911474710) (lf 1139544861982818492)) (node (node (lf 8117414157133615939732) (lf 15033172058) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116994424628740248) (lf 53332555816989) (lf 3309881))) (node (node (node (lf 7453250302387237781643) (lf 9663963152) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1876149) (lf 15638012103) (lf 136904835915977)) (node (node (lf 5570256915) (lf 123155906297886) (lf 5570256915) (lf 5570256915)) (lf 15906218125) (lf 123709085573265) (lf 139104933028083)) (node (node (lf 101715631349909) (lf 12483117114) (lf 101715631349909) (lf 101715631349909)) (lf 7852236853) (lf 999917878962077846) (lf 3178761)) (node (node (lf 122606218076311) (lf 15436914790) (lf 122606218076311) (lf 122606218076311)) (lf 1548349) (lf 1008927826794610844) (lf 3342661)))) (node (node (node (node (lf 2617434119) (lf 3244381) (lf 2617434119) (lf 2617434119)) (node (lf 18143888220177) (lf 133057014022256) (lf 18143888220177) (lf 18143888220177)) (lf 1441187618913386528) (lf 1013431976714764496)) (node (node (lf 87420906365067) (lf 86871619387416) (lf 87420906365067) (lf 87420906365067)) (lf 8486322024707362447522) (lf 14027432139) (lf 132507057627309)) (node (node (lf 954862087519248530) (lf 1335386) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416622125) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 50031738740763) (lf 737347) (lf 50031738740763) (lf 50031738740763)) (lf 101717107957911) (lf 136904298930391) (lf 3178789))) (node (node (node (lf 9740205152083657170950) (lf 3211625) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 88521223381137) (lf 1630279) (lf 2007269)) (node (node (lf 7600770206283894702214) (lf 86871887822876) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12416524425) (lf 122609573945487) (lf 1657386792527724592)) (node (node (lf 87421443301511) (lf 11677466670) (lf 87421443301511) (lf 87421443301511)) (lf 132503030833297) (lf 16443416787) (lf 8389501021)) (node (node (lf 88521223397525) (lf 136353267253326) (lf 88521223397525) (lf 88521223397525)) (lf 66524816023593) (lf 6241869907) (lf 3522863))) (node (node (node (lf 5033385995) (lf 3449251) (lf 5033385995) (lf 5033385995)) (lf 368681) (lf 1035945575462789254) (lf 1044962122311188646)) (node (node (lf 7674566190327676371080) (lf 133051376877596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094009387) (lf 62128917192781) (lf 134706483716307)) (node (node (lf 7896026202252887867526) (lf 126456051843126) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 133602945163411) (lf 119311441748167) (lf 3187075)) (node (node (lf 1302559) (lf 868442) (lf 1302559) (lf 1302559)) (lf 4094124075) (lf 53332555767837) (lf 3375425))) (node (node (node (lf 95118293082253) (lf 102264245534736) (lf 95118293082253) (lf 95118293082253)) (lf 56628540153895) (lf 14027399305) (lf 136905372803241)) (node (node (lf 12013707411) (lf 10604068894) (lf 12013707411) (lf 12013707411)) (lf 11142049619144025096206) (lf 132505178579089) (lf 139104664576181)) (node (node (lf 119309428007049) (lf 138550948364346) (lf 119309428007049) (lf 119309428007049)) (lf 16443154611) (lf 66526426882133) (lf 3457297)) (node (node (lf 8191075032088930599054) (lf 16108003440) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738221912093) (lf 15101321375) (lf 3342663))))) (node (node (node (node (node (lf 1204359) (lf 3162451) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 16912449637) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 1843297)) (node (node (lf 1171471) (lf 9664413712) (lf 1171471) (lf 1171471)) (lf 100617059377319) (lf 1663051) (lf 9150634525732254580904)) (node (node (lf 12013756563) (lf 11678277678) (lf 12013756563) (lf 12013756563)) (lf 97318524510375) (lf 8855446076609906966728) (lf 9298262528114529304756)) (node (node (lf 7969822190145161576584) (lf 15033172032) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16443220149) (lf 66526426882073) (lf 3490073))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (lf 53330676293661) (lf 811075) (lf 1859683)) (node (node (lf 113809185431687) (lf 113259898847256) (lf 113809185431687) (lf 113809185431687)) (lf 3825541159) (lf 15906513101) (lf 16175194343)) (node (node (lf 47832447000599) (lf 868387) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446957) (lf 5973385299) (lf 1024091)) (node (node (lf 102814874558611) (lf 16643981379) (lf 102814874558611) (lf 102814874558611)) (lf 101167352037526) (lf 136904298930389) (lf 3326245))) (node (node (node (lf 92919001391241) (lf 3457393) (lf 92919001391241) (lf 92919001391241)) (lf 1008894837821505680) (lf 118211393167559) (lf 1612345848116068390)) (node (node (lf 1187857) (lf 10469507100) (lf 1187857) (lf 1187857)) (lf 58827026571307) (lf 8191291231262545068174) (lf 132506789224625)) (node (node (lf 118209782161559) (lf 131953073193006) (lf 118209782161559) (lf 118209782161559)) (lf 1080961229026295952) (lf 16443482325) (lf 139104664395965)) (node (node (lf 103914386186381) (lf 15369683030) (lf 103914386186381) (lf 103914386186381)) (lf 101717107875993) (lf 6107586635) (lf 3326259))) (node (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (lf 1417379) (lf 4899528713) (lf 66527500755017)) (node (node (lf 1204243) (lf 95668115193886) (lf 1204243) (lf 1204243)) (lf 11611234445) (lf 123709085573325) (lf 134156727894194)) (node (node (lf 84628054252200188107210772) (lf 138550679928886) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825639475) (lf 122609976631495) (lf 3326211)) (node (node (lf 1288047087694561294) (lf 15369764960) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 103916399583387) (lf 139103322218709) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 53328528793629) (lf 133056342933606) (lf 53328528793629) (lf 53328528793629)) (lf 139100905971869) (lf 1585320401323098144)) (node (node (lf 25840603750411) (lf 126453501706256) (lf 25840603750411) (lf 25840603750411)) (lf 127005875314855) (lf 13826097355) (lf 7181459531)) (node (node (lf 15944596496403) (lf 524323) (lf 15944596496403) (lf 15944596496403)) (lf 131403384971407) (lf 1728595) (lf 1693419988130267224)) (node (node (lf 17044376608779) (lf 868416) (lf 17044376608779) (lf 17044376608779)) (lf 31339772698647) (lf 66526963769369) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3260771) (lf 13355835527) (lf 13355835527)) (lf 53330676293649) (lf 1679561) (lf 1876069)) (node (node (lf 96217938911371) (lf 15369175064) (lf 96217938911371) (lf 96217938911371)) (lf 11879653543) (lf 8707854109071898132620) (lf 16040911023)) (node (node (lf 47830836371463) (lf 16241279011) (lf 47830836371463) (lf 47830836371463)) (lf 91882494582086001678942224) (lf 7852466261) (lf 942139)) (node (node (lf 711654513434574986) (lf 123159127523406) (lf 711654513434574986) (lf 711654513434574986)) (lf 31339772813337) (lf 123709622395033) (lf 3244331))) (node (node (node (lf 900812294115631238) (lf 3178869) (lf 900812294115631238) (lf 900812294115631238)) (lf 352291) (lf 127008023109831) (lf 128108608643239)) (node (node (lf 97316511015053) (lf 10469720092) (lf 97316511015053) (lf 97316511015053)) (lf 102816082665643) (lf 8781650092016033906830) (lf 1085498367650955440)) (node (node (lf 100615985488007) (lf 12214362166) (lf 100615985488007) (lf 100615985488007)) (lf 92487031319405306755432466) (lf 1761367) (lf 139104597278908)) (node (node (lf 121508719763613) (lf 133055269191766) (lf 121508719763613) (lf 121508719763613)) (lf 136901614182553) (lf 1810525) (lf 3506487))) (node (node (node (lf 11476885643) (lf 83572547584016) (lf 11476885643) (lf 11476885643)) (lf 1876137) (lf 5973286921) (lf 136905372803303)) (node (node (lf 3422740499) (lf 113260301500446) (lf 3422740499) (lf 3422740499)) (lf 15906250925) (lf 132505178595529) (lf 2007157)) (node (node (lf 88520954929289) (lf 123157785346106) (lf 88520954929289) (lf 88520954929289)) (lf 4094107701) (lf 999917878962176198) (lf 3514795)) (node (node (lf 122606352326807) (lf 133055940280416) (lf 122606352326807) (lf 122606352326807)) (lf 103366643761306) (lf 139103322218653) (lf 3227973)))) (node (node (node (node (lf 4764803079) (lf 3277145) (lf 4764803079) (lf 4764803079)) (node (lf 35736342749201) (lf 16241279082) (lf 35736342749201) (lf 35736342749201)) (lf 35738222010417) (lf 123710025212113)) (node (node (lf 43432789794823) (lf 136349106503696) (lf 43432789794823) (lf 43432789794823)) (lf 127005338427527) (lf 6241787981) (lf 68727060930667)) (node (node (lf 99516339658901) (lf 14362001443) (lf 99516339658901) (lf 99516339658901)) (lf 1071953480082833550) (lf 50033618214931) (lf 136905641238745)) (node (node (lf 50031738724379) (lf 16912449600) (lf 50031738724379) (lf 50031738724379)) (lf 1396146674501730326) (lf 136903762043093) (lf 3473695))) (node (node (node (lf 7305658333200028598407) (lf 3424615) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88521357598865) (lf 1876173) (lf 1876195)) (node (node (lf 113810124955783) (lf 133051108442136) (lf 113810124955783) (lf 113810124955783)) (lf 12416589993) (lf 1504246261309063182) (lf 62129454063665)) (node (node (lf 87421443301523) (lf 16912449571) (lf 87421443301523) (lf 87421443301523)) (lf 97318524493969) (lf 7852433429) (lf 2072701)) (node (node (lf 51131384569877) (lf 13825294414) (lf 51131384569877) (lf 51131384569877)) (lf 31339772715033) (lf 8265118743802991411352) (lf 3440943))) (node (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (lf 1400995) (lf 1035945575865450695) (lf 127008828350631)) (node (node (lf 97317584773257) (lf 126454307012636) (lf 97317584773257) (lf 97317584773257)) (lf 783720904639398026) (lf 62128917192783) (lf 7852679219)) (node (node (lf 6715326495144419672198) (lf 123157516910646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 133603213615283) (lf 1540279456911376406) (lf 1958111)) (node (node (lf 8117414157133615939724) (lf 827482) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1116994424628641944) (lf 51133398229021) (lf 3277117))) (node (node (node (lf 1155085) (lf 10939924496) (lf 1155085) (lf 1155085)) (lf 1026919682631073954) (lf 13490512009) (lf 136904835915945)) (node (node (lf 5570453523) (lf 10604027934) (lf 5570453523) (lf 5570453523)) (lf 8707709976289488486540) (lf 132505178595473) (lf 136905641320661)) (node (node (lf 119309428007061) (lf 131953878499386) (lf 119309428007061) (lf 119309428007061)) (lf 12416622771) (lf 999917328870719638) (lf 3211529)) (node (node (lf 122606218076303) (lf 868453) (lf 122606218076303) (lf 122606218076303)) (lf 35738222026781) (lf 1135028616360984732) (lf 3211591)))) (node (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 35736342732825) (lf 136355548954736) (lf 35736342732825) (lf 35736342732825)) (lf 1441187618644951072) (lf 1013431976714764448)) (node (node (lf 96216999387275) (lf 10939990040) (lf 96216999387275) (lf 96216999387275)) (lf 8486285992611741450374) (lf 14832738507) (lf 139104127393965)) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 133605092909203) (lf 136905573990584)) (node (node (lf 85232590957988797898440714) (lf 1876035) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 101717107859607) (lf 123709622509721) (lf 3195173))) (node (node (node (lf 84122371432583) (lf 3309929) (lf 84122371432583) (lf 84122371432583)) (lf 123705863938201) (lf 56630687899719) (lf 1892455)) (node (node (lf 7600842263877932630150) (lf 10469269532) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 15637881001) (lf 131405666967695) (lf 1657386792259289136)) (node (node (lf 100615985504407) (lf 11677679662) (lf 100615985504407) (lf 100615985504407)) (lf 132503030800529) (lf 14295916693) (lf 8389369917)) (node (node (lf 103914654638235) (lf 138552290541646) (lf 103914654638235) (lf 103914654638235)) (lf 66524816023577) (lf 51133398278171) (lf 3244337))) (node (node (node (lf 5033517067) (lf 3473785) (lf 5033517067) (lf 5033517067)) (lf 434217) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 7674638247921714299016) (lf 136349911810076) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094042157) (lf 53331750395921) (lf 134706483716275)) (node (node (lf 7896026205551489900678) (lf 12214681654) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 133603213598867) (lf 119311441748119) (lf 3195139)) (node (node (lf 17044242358287) (lf 16107044954) (lf 17044242358287) (lf 17044242358287)) (lf 4094124059) (lf 68725987057741) (lf 3408193))) (node (node (node (lf 112710479126669) (lf 9664200720) (lf 112710479126669) (lf 112710479126669)) (lf 30239724199943) (lf 15638143177) (lf 132506789159081)) (node (node (lf 14161191059) (lf 131951999451166) (lf 14161191059) (lf 14161191059)) (lf 1360113478899417126) (lf 132506252353737) (lf 139104933028053)) (node (node (lf 6789122479188201341064) (lf 548928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685090997) (lf 53332287348809) (lf 3490065)) (node (node (lf 999887088878043286) (lf 16241279077) (lf 999887088878043286) (lf 999887088878043286)) (lf 68723839311917) (lf 14967038159) (lf 3359055))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x289e192832d1279 0x289c43c832310fd 0x289e26b84b490f3 0x132a514c4790875) (w 0x20d2515c4cf08e2 0x21b43c8483590da 0x78c517c7dd145b 0x28ce42e87b69463)) (q (w 0x28d64f4866513e1 0x107251bc86d0fb9 0x22d251cc1e3145e 0x28ee50f89ed0b1e) (w 0x217a51ec10107d9 0x28fe41c87110eda 0x1f923f3c7710fcd 0x29063cc841f0ede))) (q (q (w 0x216a521c18b07d9 0x291e3f08a4590ba 0x292e20f8a498e22 0x10ea526c4790b75) (w 0x21b43da4a4f8b46 0x294e516885894a3 0x216c52ac85d1045 0x1c4c52bc61310b7)) (q (w 0x296e10d861294b3 0x208252ec6650e1d 0x29860f38a5f945a 0x298e479873511d5) (w 0x2082532c86d10b1 0x20d442c4a6790da 0x277c39a897694d3 0x276c39a897294d7)))) (q (q (q (w 0x2834272888e92e7 0x1fcc40f87a494db 0x107a537c42d04c6 0x20e2538c713148e) (w 0xac41d248398eda 0x28dc3da4a738752 0x299653287c8946f 0x1a2251fca3f0c89)) (q (w 0xac2664a75856a 0x29e624e8a2894ef 0x10ea53dc42f0921 0x183a53ec4eb09e2) (w 0x12742484a7f8b7a 0x2a0e3b8879a9503 0xbfa3bfc8290efd 0xb141f74a858502))) (q (q (w 0x794180818b150f 0x1e463b987910f6a 0x2a260a18293074d 0xfba545ca511089) (w 0xc8c20f4a8d8316 0x277c2ea88da951f 0x1ee442487969523 0x106c1fb88ce9527)) (q (w 0x2a5e39a896e952b 0x79254cc73513a9 0x5142ba4a9b8b8a 0x1cc4399896c953b) (w 0x2a7e0ce81e48e67 0x23ac550c2c90601 0x85c44448e791ce 0x8c44664aa38436))))) (q (q (q (q (w 0x163c4e088a90baa 0x81c30986110b02 0x184c38686be954b 0x1f744108845083e) (w 0x9641af80108e1b 0x1f0643287c0954f 0xe4a554c1530409 0xe0c3844aab876a)) (q (w 0x11c423c8574955b 0xd4225829e955f 0x2ace54981e49563 0x106c0f283f51485) (w 0x1dcc3b687dd0f2e 0x79a3dac7b50f72 0x1d3255ac2150246 0x29e255bc2e505d2))) (q (q (w 0x16943904a798a72 0x2aee37a86e89573 0x107455eca2f03cd 0x2b062d78622957f) (w 0x2b0e4cb840d12d1 0xfb2562c67b0e35 0x24640084ac7881a 0x2b2e41488269593)) (q (w 0x2b3e3088acd8fca 0x188a568c8491001 0x20a44014ad389fe 0x1dac3e548038f76) (w 0x2b5652f86108ed7 0x21b440c41e183c2 0x1c9c4be48199042 0x10344f94ad792da)))) (q (q (q (w 0x24740084ad992de 0x25b40d381a9123b 0x2b76567841c95b7 0x4256fc9390021) (w 0x247c00849119222 0x24364868010923f 0x17ac2f384ed0875 0x1312570c61f0c46)) (q (w 0x139c3104ae3889e 0x16bc2d4843b0bd6 0x10ea572c5fb15c2 0x293a573c5eb0bce) (w 0x1db43dc4a4f8b32 0x2ba63f183030f73 0x2bae48f80b1135d 0x2bb64c086b11279))) (q (q (w 0x42577c4e70875 0x21b43e449219242 0x2bce523871295e3 0xe5c57acaf10fb9) (w 0x2be63b787ce95ef 0x1d2a57dc799072e 0x203257ec63b0c7a 0x2c063ca8aff90ba)) (q (w 0x21b44054b038aae 0x1e52583c859160b 0x4040b04b098ed6 0x2c3648580109617) (w 0x27423b8c7710f79 0x1ef64c18953076a 0x2592587c2950751 0x2c464ab89530b02)))))) (q (q (q (q (q (w 0x21a2589cb051041 0x1dbc3cc486990d6 0x261c1da89f08f33 0x219c3cf4b1592ae) (w 0x18423e9c2630fa6 0x8023b7c76f104e 0x1f0a58bc1ad0162 0x1d8e3d1834f0ec6)) (q (w 0x24664e3891904ed 0x1d3258cc7eb0859 0x9da58dc63b0c7a 0x1e9a49cca091272) (w 0xc623b4c2630ed2 0xe6c00887a780d2 0xb3c1f783eb020e 0x2c7e0578200963b))) (q (q (w 0x2c860d5813703fd 0x2642591c6f50e3d 0x18f43734b258d7e 0xfaa594c637164f) (w 0xfca595c3ed00de 0x29444104b2d80d6 0x2cc63088303165f 0x252c4858b210021)) (q (w 0x2cce566841c9217 0x25064a082d5123d 0x2cd612a82590751 0x2cde0d681ab1239) (w 0x2ce60d680af0409 0x2cee05d86030409 0x1d6259ec6f50dcd 0x21b43ff4b3f8bf6)))) (q (q (q (w 0x12e45a0c8210fff 0x284c3378a209687 0x2d1e37a871a968b 0x1b325a4cad10f2d) (w 0x19cc32f4b4b8d32 0x28cc3e54b4d8516 0x25d439a89dc8f97 0x1abc32f4a338e66)) (q (w 0xb5418c4b4f852a 0x2d4e332864696a3 0xf025aaca4103cd 0x1e9c1f747d38fa6) (w 0x423d3c75705aa 0x2cd40084907920e 0x15240e2811c966b 0x24540084b5781f6))) (q (q (w 0xdee1bd811c922b 0x2d66468819313a9 0x2d6e31b863d0dc9 0x2d7605982d50629) (w 0x2d7e1818a9303cd 0x1a1a14fc255053d 0x2d8636686cb08f6 0x2d8e31c863d0e39)) (q (w 0x2d9609c83590749 0x2d9e23c847f0d9d 0x27525b4c76d108d 0x176646889f30bb2) (w 0xf525b5c4530999 0x107a1eac3d704da 0x2a2c35d43d78642 0x19403580da96db))))) (q (q (q (q (w 0x50411881fe96df 0x9ac13883d296e3 0x2dd615b834096e7 0x2dde4aa828113b5) (w 0x2de6162834b07d5 0x18ec3524b7b87ea 0xddc1bf83ec8d4b 0x2dfe432875a96fb)) (q (w 0x2e0613180030f3a 0x221a163c2c70596 0x1c4a165cb370146 0x151408e4b838b1e) (w 0x2e1e240804e970b 0x2e2650c83b5131d 0x10725c5c3b5132d 0xa5c6c301146e))) (q (q (w 0xe523adc75d0eb6 0x1c523aec7730f92 0xb623b9c39714ca 0xed445c4b8f85c6) (w 0x95414e4b918766 0x2a1e1fa8a86853b 0xc12277c4ef0875 0xee43894b938502)) (q (w 0x2e0e1dc8b82972b 0x80a5cbc2810c91 0x11ec2844b99816e 0x2aaa5cdc6cb0d9a) (w 0x107a5cec41f15ea 0x199438a4b9f876a 0x1db63b687e29743 0x17d25d1c6ef0e95)))) (q (q (q (w 0x1db44234ba58a8e 0x1d3a423c41f0edb 0xc025d3c6ef07ea 0x150c3824b6d96da) (w 0x2eae57a83949753 0x1a545d14bad8836 0x2ebe04488889747 0x1bbc3a74bb191ea)) (q (w 0xbac18a4bb38b9e 0xabc18a4bb585ca 0x1b1636286a2976f 0x2ee61fa86950ea1) (w 0xc025ddc6710d91 0xa041c94a8b9516 0x2efe2a38750977b 0x1c4a403c865100d))) (q (q (w 0x13cc30e4bc18dde 0x251c19088929787 0x2f1617c8323128f 0x26524a3c879128d) (w 0x11cc22d4bc78772 0x1af25e4c5770ae2 0x217441b4bcb8d2e 0x1ab422784ce906f)) (q (w 0x2b8e3568ae2979b 0x15d25e7c5410875 0xaec3434a7994f2 0x10ea5e8c6c90d9a) (w 0x166c21d4bd38a86 0x11442bb4bd58b2a 0x2f662d6843a97af 0x10ea5edc26b07b1))))))) (q (q (q (q (q (q (w 0x161c3894bdd8a76 0xd1c135834497bf 0xd1e1a583f2868b 0x1a125f0c37707a1) (w 0x2f8e38d871f057e 0x133a276c4ed15dd 0xa7a577c6b10176 0x2f9e1d28be58562)) (q (w 0x7fc0838be98752 0x227c0084beb8292 0x2fb602880dc913f 0x10b40018b7f0fd5) (w 0x2fbe357862a96ff 0x2fc63a383870e11 0x10ea132c2650021 0x27410044ff89fe))) (q (q (w 0x2fd631386e697e7 0xfca5fbc35b0751 0x11e430f4bf986b6 0x8ec1004bfb8c42) (w 0x18dc3154bfd813a 0x9bc025843a8c57 0x2ffe599860e8097 0x212a600c4e50c25)) (q (w 0x293c54e484b9052 0x300e2a386e4953b 0x30162fe82391641 0x1c7a603c5830c1d) (w 0x107a604c71b057e 0x21ea605c39515ea 0x98a49dc93b0112 0xdb436b87638ec6)))) (q (q (q (w 0x303e39889de981b 0x304625284ab01bd 0x2c060f18b010aa9 0x78c609ca5f0c1d) (w 0x305e09281e2982b 0x79a60cc35b0dd9 0x106a60dc3951612 0x1b843824c1d8802)) (q (w 0x2bcc20d4c1f86fa 0x187c120850a95e7 0x308621a84310c3a 0x1d5c611c66f0d9d) (w 0x155c5898612984b 0x16bc2d4843a984f 0x2f662d38bd89853 0xfaa27cc4f909fd))) (q (q (w 0x184a27fc37d070e 0x13640f28c2b94be 0x295c38a4c2d8116 0x14252bc6650b1e) (w 0x14607280e10046 0x30be2ff844f0aed 0x1ac45dbcbb70631 0x1c403484ca9863)) (q (w 0x30d611b82029867 0x1b9a413c84b104d 0x8dc0fd484b86b6 0x2d0425a4c37813a) (w 0x2be44084c398c26 0x30ee2ab8af9872a 0xe5261ec34b0729 0x29543074c3f9612))))) (q (q (q (q (w 0x17242aa480d901a 0x21b43cd880b03c6 0x4c441588210fd2 0x1e6e61581e28b93) (w 0x78a405c4d70d71 0x184a436c1311606 0x116c2b94a5589aa 0x30ae1d58af29607)) (q (w 0x310614683c7074d 0x10b22e4c5c90c1d 0x299c3e447f58fea 0x812533c60f0f93) (w 0x21c0f34c438162 0x311e2688610988b 0x3072408c8291021 0x1f42624c82b0fce))) (q (q (w 0xcc2b847d18fd2 0x31243074c4b8ade 0x31363e883989893 0x313e625845b0add) (w 0x1af2628c5790add 0x11742644c5389ae 0xa7a62ac7570bfe 0x315e1d183a50062)) (q (w 0x187262cc13103c5 0x1faa62dc4a9094e 0x1fae216882d10ca 0xe9a321c6650c85) (w 0x2bfc2aa4c5d856e 0xac43904c5f9046 0x10b2630c6770cb6 0x29d433047ef8fde)))) (q (q (q (w 0x19bc38d4a758cb2 0x319637a874a98c7 0x1832633c2b50d09 0x10b2589c5571626) (w 0xdf438447f38fe6 0x1842634c6e50dda 0x86404584b71682 0x170425b4c6b89b2)) (q (w 0x21243cb81e498db 0x22c25c88019002 0x2d0e5a1861298df 0x1532638c1310729) (w 0x179c3a54c738232 0x188a63bc6fb18eb 0x1d2a63cc6210a82 0x11045134c7b95ce))) (q (q (w 0x2f0e2fd8bc2944f 0x1b2263ec44f0add 0x1a41014c7f8cde 0x2bca640c75703fe) (w 0x22c0f24c83877e 0x321e21e84b8990b 0xe8a644c3b3083d 0xdea645c3a50062)) (q (w 0x96c315437b81fa 0xa6e12a829a8c57 0x1c1a382c63d0e09 0x96c31647078c7a) (w 0xd8e12c83628c5b 0xb5a16cc25705b1 0x95415042d784ae 0x1c0e31e87028543)))))) (q (q (q (q (q (w 0x2ab21b0c25906c1 0x18f43844aad8c7a 0x1a8e31d86a28e13 0x1a12341c6390d05) (w 0x18e434446858c72 0x1a8631d86a08d13 0x2b8a343c6390d0d 0x18f45d44ae38bfe)) (q (w 0x2e3e12b8b8e9753 0x2fba577c60315dd 0x18f460f4bef84b6 0x2fc62a38bf0983f) (w 0x19aa558c2551561 0x18d4379466b8c66 0x111621084448de7 0x19b2166c24f0599))) (q (q (w 0x18d4378466d8c66 0xd3e128834e8de3 0xa1228dc4250a35 0x9341414285849a) (w 0x110e21084428507 0x2d72314c2530c51 0x17fc5eb4b5d8d62 0x1b1631d86c497af)) (q (w 0x31025fec5fd17f9 0x17ec5704c418286 0x30862f48c2095c3 0xb1a606c6351819) (w 0x99c58e42c7849e 0x1d963b28002963b 0xa3b3c7670005 0x1d84001475f8ebe)))) (q (q (q (w 0x1d863ce82628007 0x98a3cec79f04c5 0x1e8c131479f8f42 0x98e3d282628f43) (w 0x10b23d1c7ed0859 0x21ac3c7442d8fe2 0x1e1642e87848f1f 0x1e1a3bec8490ef9)) (q (w 0x1fa43c447879052 0x1e96432882c8f13 0x1ea23c0c8650f01 0x219c3af47a990ca) (w 0x1e76433879c8ebf 0x1fe23d1c8670f45 0x215c00147e990ae 0x1e7e42b879e8007))) (q (q (w 0x20ba3f6c8570fdd 0x210c3bc47ef9086 0x1e8642187a08ef3 0x1fea216c8430859) (w 0x207c3b247f1903e 0x1fce40f87f28ecb 0x1e323bdc7db0ef5 0x1f6c3d9478d8fb6)) (q (w 0x1f1e3ed87c68f67 0x423b3c7db0ecd 0x9a4008425584aa 0x96e12d801084d3) (w 0x4212bc2570021 0x99c008425984b2 0x1f6e472801084cf 0x423fcc9250021))))) (q (q (q (q (w 0x24b400847fb9262 0x20a64608010903f 0x42416c9350021 0x21dc008482f9252) (w 0x2600482768023 0x9da006c00d04ed 0x109c314400f801e 0x18dc31642778c62)) (q (w 0x18b631b8bee8c53 0x2fc2318c53d183d 0x129c36248438c7a 0x21261288c0c8d8b) (w 0x1fca42bc2191859 0x187242ec5850afa 0x1cc449f4865893e 0x2412c4867928a))) (q (q (w 0xfdc20d486b801a 0x230625486cc90ef 0xb5a472c02b02b9 0xb9420a492580de) (w 0x24b60d783ec9253 0x24c61f682e505ad 0x2c084893587e6 0x10743b686bc97df)) (q (w 0x30363b287c497e3 0x316260fc7d10729 0x1a645e84c2d8326 0x300e29d8c0297a3) (w 0x3236373853d0dd9 0x1d62647c8010975 0x1b42484c918d4e 0x1a92036c4cd098a)))) (q (q (q (w 0x324e36486cf05de 0x32563a782f30d45 0x6941f64c7598ea 0x4bc0958766992f) (w 0xffc3b44c9983ce 0x318e37b8c629937 0x148264ecb690d79 0x42c2904c9f820a)) (q (w 0x13ec12086209943 0x1ac16b4ca38bda 0x107c5238714994b 0x1b2418d8663148f) (w 0x244834ca78d9a 0x1ba2483c00d001e 0xa3c1ec4ca98a1e 0x12da655cbf7074a))) (q (q (w 0x22c26d88019002 0x2fd61a58bf4995b 0x24c61ad893117f1 0x15da657c1251601) (w 0x10343a74cb18a3e 0x32d609385549967 0x1c4a65bc02d04a9 0x216465cc41b174e)) (q (w 0x204c58287e71977 0x1e7441e866a997b 0x32fe0518202907b 0x33060c2828f009d) (w 0x1d2a661c18b03c5 0x1db435f4c95992a 0x250c4834cc5883e 0x18040a08570920f)))))))) (q (q (q (q (q (q (q (w 0x17c42f9843a9287 0x31ca664c751198f 0x106a639c6fb0a3a 0x19c432c4ccb845a) (w 0xfb2666c44b0d4e 0x112c32c4ccf86fa 0x1b3423d86ca99a3 0x33560a0857499a7)) (q (w 0x1bca66bc3ff04c5 0x1b921b9c71506e6 0x1c3a66cc6fb0a3a 0x51c2ba437386e6) (w 0x337637e86e699b7 0x12d402c80190ecd 0x3c428d40198972 0x202202cc5530aae))) (q (q (w 0x155c078851b0032 0x20742f240198aa6 0x112c2b740f18fda 0x1fb6566860e8bcb) (w 0x1cec20d481d8836 0x198423a865a99bf 0xfcc20582d699c3 0x33960988bac99c7)) (q (w 0x2dfa62fcc5f0c1d 0x1b7c3a64ce78122 0x33ae22a857499d3 0x1b9a676cad503c5) (w 0xfba677c6fd06ae 0x13e43104cf18352 0x33d6152876899e7 0x2fba67bc4410aa5)))) (q (q (q (w 0x165430f4bef8216 0xe8a67cc5f919e6 0x3e408e4cfb86b6 0x106a07cc1870312) (w 0x1da442a4ba7974e 0x33fe0a88cea99fb 0xa6a680c44d0ae9 0x1a643a54d03806a)) (q (w 0x196c68186589a0b 0x146409585589a07 0x342633d843a9a0f 0x10ea673c4d319cd) (w 0x3342685c5a10b2e 0x16ac21d4cd18cea 0x12945144d0d8b66 0x101c3a74a298a82))) (q (q (w 0x1eac1414d0f8e02 0xfbc08383629a23 0x106a68ac3eb1a27 0xd641d44d17957a) (w 0x14f432885729a33 0x51c390871f074e 0xd441f64d1b8796 0xf243904d1d880a)) (q (w 0xb8c1a04d1f8cee 0x1dbe268876e9a43 0x1962691c4d10d9d 0x13443664d258ac2) (w 0x34a656686129a4f 0x184a695c12303c5 0xd6c1f64d2d9596 0x1be41ab86e89a5f))))) (q (q (q (q (w 0x1fae3f582769a63 0x17d2699c07d01b5 0x1bd4632874d081a 0x34de34d874c9a6b) (w 0x34e621d869918c9 0x32863728ca10dcd 0x80269dc35b18ad 0x1a1269ec0ab0466)) (q (w 0x113c32c4d3f8576 0x29dc2ba4d418d5a 0x160c65a4a7788a2 0x7940c78c98996b) (w 0x35161c383ec9a87 0x216c3074d4786fa 0x35263d187f690b7 0x19126a5c4310be9))) (q (q (w 0x79a334c66904fa 0x127c5e74d4d8262 0x3546268860c9a9f 0x197a6a9c6ad0eb1) (w 0x5342b84d558cc6 0x12843644d578a3e 0x13a4354866f15c6 0x13a627484ee9ab3)) (q (w 0x16d2277c51f0ae1 0x8026adc42f086a 0x357e2678d5d80e2 0xd826b0c44700d9) (w 0xd7c1f9436186f2 0x359624f8bdc9ac7 0x184a6b3c7f310a5 0xf3c3904d698b02)))) (q (q (q (w 0x1da26b6c6771ad7 0xdd43884d6f85ba 0x35ce41386be9ae3 0x15526bac4e51802) (w 0x293c66a45158a2a 0x35de55383ec99ab 0x1b26bcc14903fd 0x2b9a6bdc42f08e6)) (q (w 0x35f631186210b5a 0x1d3a6bfc1231835 0x1aa46bd4d818dfa 0x360e2738bd89af7) (w 0x80a6c2c2ef0e99 0x41412a4d87827e 0xa5c3154d898062 0x11442ba4d8b862e))) (q (q (w 0x363e39389549b1b 0x1cd44aa4d9192ce 0x10344614d939296 0x36562e985d512ce) (w 0x2c326cbc73112bd 0x167c2ba4d998342 0x31262f18c489b37 0x367620085e317fd)) (q (w 0x18426cfc3bf12c9 0x1bc12b4da19056 0x36660d18d989b47 0x369646182231299) (w 0x369e4af873112a9 0x20726d4c72d12c5 0xc026d5c58f077e 0x16245374dad946e)))))) (q (q (q (q (q (w 0xeec1fd841a9b5f 0xc7418f87609b63 0x6640cd87649b67 0x184440c85cc9b6b) (w 0x17b42f4843a9033 0x2d2e27e8b4a8bdb 0x36de18e831f04c5 0xfbc6dcc37907e5)) (q (w 0x3c0068b0c9b77 0x91c0bf4dbd92b6 0x36f60048dbc9b7f 0x1b926e0c22d1299) (w 0xfba6e1c5430a72 0x29418b4dc5881a 0x3726145865e9b8f 0x14826e5c3350629))) (q (q (w 0xa8418c4dcd8a72 0xde43a74dcf9862 0x374e117894c9ba3 0x2e3e18b8b8f0631) (w 0x8026eac28b0cb5 0x375e2fe81a5046a 0x1bca64fc539193d 0x359c1b94cfd99fa)) (q (w 0x359e4ad8dbc86e7 0xfb26dec4f50c41 0x19945234dd986be 0x29a43234a478646) (w 0x3ec0ed4a698e2a 0x120c0284ddb83ae 0x1b9a028c0e50582 0xc4a6eec3570df2)))) (q (q (q (w 0x41c1f54ddf8516 0x64c0f24de187de 0xd3c39486f29bc7 0x1f161b687c510a6) (w 0xc0a60fc11f183d 0x379e3b88de584f2 0x37a62b78d890ae9 0x37ae081802b04b1)) (q (w 0x37b6135833516c1 0xb265e582c91515 0x247a545caf7083d 0x40c12c4af782a2) (w 0x2a0654084cc9bdf 0x29e42664df195de 0x11445eb8aef14f3 0x2f5e522871095df))) (q (q (w 0x2e026f9c3b3130d 0x95418c4df585ba 0x5445774df784ae 0x2a2a577c6b10176) (w 0x2c46af4a8b8766 0x5440a5891c9abf 0x198415a829a9bf3 0x13dc4434dfb8cb2)) (q (w 0x37f6191832113be 0x37fe1fb82230839 0x227a5b5c6ad16d5 0x1982700c8a90296) (w 0x12a42fa4e03889e 0x381e3a7874d1c0b 0xd1a704c6e707ca 0x2bc417f8399058a))))) (q (q (q (q (w 0x1dc417f4e0b94a2 0x18e46a089f49c1b 0xc8c64449f58c6e 0x2f3453c8c2e9913) (w 0x28dc17f4a79889e 0x11fc23a8574946f 0x1f745788392985f 0x30241bf83d09a83)) (q (w 0xbc3304e0f8e3e 0xfd45c64e11805a 0x10bc5578d609c27 0x338e67183ec9ac3) (w 0x3856002800b02b9 0xbfa70bc28113d1 0x4f448e4e1984f2 0x2bc41cb4e1b826e))) (q (q (w 0x387e05b8b6a9c3b 0x1172710c69f0ea1 0x43c0dd4e2388e6 0x1bd4425410f832a) (w 0x389633d86c8832b 0x389e4bb87291441 0x2db2714c729137d 0x26c4394b6d8646)) (q (w 0x2244414e2b811a 0x265a715ce2b11de 0x2752716c9850e4e 0x26b2717c9f30e4e) (w 0x12e2718c9bf0e4e 0x136c35f4e338882 0x288439389de9c6b 0x38e639389849c6f)))) (q (q (q (w 0x2d5270bce1712ad 0x4c42aa4e3b8646 0x23b410c887e9c7b 0x2ef44334e3f930e) (w 0x390639389be977b 0x306a721c12316a9 0x1c9c4794e458262 0x12da724c9051c8f)) (q (w 0xc8c4c04e4b89ae 0x1ae635c86bb09ae 0x39364c0809b11d9 0x280400680090ff5) (w 0x34004890c9c9f 0x2d41014e5192e2 0x9541894e53827a 0x3956006800904ae))) (q (q (w 0xc541898069196d 0x39460078e50996f 0x32da5ccc6031731 0x3c72a4cb79bc2) (w 0x32de65b83ee9cab 0x14ec2914e57859e 0x2400687da9cb3 0x396e47c800f11f2)) (q (w 0x24006800f1221 0x50c1d44e5d9316 0x32345564e5f8526 0x2d44884e618dce) (w 0x399635583129cc7 0x1b2c36784a70d49 0x398e0578e628d4b 0xc5c16880b504ad))))))) (q (q (q (q (q (q (w 0xb4619a8e650d56 0x1c4a732c17b0405 0x6b4488485b90b6 0xe6c1e94e678356) (w 0xda1cdc2b106ee 0x338422c4e6988a6 0x39b637a83629cd7 0xc4a737c37f07d5)) (q (w 0x32fa738c2b70562 0x102c68a4cbf846e 0x39d629d85209ce7 0x18043a78e778dd2) (w 0x2efe5df87049cf3 0x37b634d86ab1bd9 0x39ee1678bb507dd 0xc42737c3771cdd))) (q (q (w 0x1c0a73ec2b70562 0x13944dc4703977e 0x17544704bbf89b2 0x6ac48f4e7f8ba6) (w 0x80a740c96f035a 0x37a2741c5fd0472 0xea401a802d1cca 0x1bc0d583e904ae)) (q (w 0x1b9a6f4c13f0c02 0x163c4554e658c5a 0x13e43674e8593c6 0x13962728a569d0f) (w 0x1392744c6a716cd 0x1ffc25b44e58456 0x3a363578bc89d17 0x42747c48d096d)))) (q (q (q (w 0x3a4605a80a9015e 0xea2749c0b50409 0x13643094e958526 0x178c4f24e978af2) (w 0xfba73fce7f119e 0x3a660d6820100d6 0xfb274dc6a70c55 0x1d326f5c2011bd6)) (q (w 0x203428a4e9d8dea 0x37ae74c8dea901b 0x2e160c38b8502fd 0x1a8a74fc13d0082) (w 0x4dc0fd4ea18952 0x10c42fb4ea38356 0x39fc2ec45f7885e 0x3a962fb8bfa8bb3))) (q (q (w 0x3a9e6ec81090dd1 0x1d3a34bc69711f9 0x371a750c74d1d42 0x140421d4ea98512) (w 0x1b0428344fb89f6 0xc5a360c4a708f6 0x1d5c755c02b0062 0xe9c1d18def1d5b)) (q (w 0x129457385f49d5f 0x319a758c547198e 0x319e38e871f08fe 0x5623780150079) (w 0xfb2759c4350a11 0xdf41c384ff00de 0xba417783129d6b 0x135c3084eb78eae))))) (q (q (q (q (w 0x23e45738e489d73 0xc5c03582d89d77 0x3afe33286ba9d7b 0xcfc72d4ec18646) (w 0x1240c04ec3867a 0x10745dc86bc9d8b 0x20ac41287e716d2 0x1cb44794bb98c26)) (q (w 0x5c01e4ec79202 0x33430984b908de 0x17e46cd401789b2 0x2eee3538bba9b37) (w 0x3ac63a68eb10ea1 0x3b2633786a70d95 0x23cc765c73111f9 0x1b4435386869d9b))) (q (q (w 0x101c3a646878d9a 0xadc3684ecf8e02 0x3b4e27c861c9da3 0x23ca76ac5030875) (w 0x200c1814ed78ba6 0x3b6621786889007 0x132276dc5cf0ea1 0x1b3a263c4c70eae)) (q (w 0x161c45044c98d52 0x11ec3444edd92ca 0x16042c388ac9dbf 0x22e42c189f09dc3) (w 0x163c45448b99dc2 0x22e645c89d11386 0x26aa770c48d1435 0x37a771c8a70b06)))) (q (q (q (w 0x1ac1894ee58906 0x179c35187549dcf 0x11f40274755886a 0x1040a281869dd3) (w 0x3b9e77383169dd7 0x1d4403184ad0101 0x2b4a776c1d503b6 0xc5a777c42f1852)) (q (w 0x2cd2778c2bb056a 0x54c55481ad0356 0x10bc2488a2a9de7 0x34ae1048d2a9457) (w 0x37ba77ac441184d 0x3bde1f683ef05aa 0x23d277cc6af0eb1 0x2a8e5518873045e))) (q (q (w 0x184a77dcbd50c45 0x4f45864efd89ae 0x10d42db4eff826e 0xbbc3624f01885e) (w 0x157e2af8c9e8d8b 0x31fa64fc1091cb1 0x18045544c7f8d4e 0x2f362ff8bcc9553)) (q (w 0x387a551caa31c7d 0xaa400a4e1f8c06 0xaa609f8efe802b 0x2d3263ec5ff18f9) (w 0x180c69e4b4d8d4e 0x21ae007886a9a7b 0x377a36bc6d70f89 0x4f465f47c58d5e)))))) (q (q (q (q (q (w 0x377e1398dec997f 0x3a526f6c6ad1c05 0x16646394e0382aa 0x29de2ff8a768b33) (w 0x2bba639c4791af5 0x180c6af4aef8bfe 0x35ee3ab8e8c9abf 0x373a634cb5b18d1)) (q (w 0x180466a4dcf8d62 0x35862ff8d6099ab 0x319a53cc5ff14f1 0x89c6ce4c6796c6) (w 0x38fe1368e9e9b3b 0x362a68dc5971a35 0x180c6f84d8b8c5a 0x30400280c29be3))) (q (q (w 0x56c003815e8183 0x56e2f885988187 0x3a9a0afc6b11af5 0x1ab453c459986be) (w 0x35ee0038e3e94f3 0x36aa71fc6011de5 0x2ec6f84dab845a 0x396617486a29be3)) (q (w 0x110426c808d0971 0x3a5603884909d1b 0x1b9a4b8c9711ca1 0x2262384cc8d0e12) (w 0x232a728c9bf09b2 0xb6274fc87109b2 0xb661898ee705d2 0x1b2a753c279062d)))) (q (q (q (w 0x284a779c6390c76 0xea277fc9bf0882 0x231a781c14906ba 0x33843444f058442) (w 0x300c6504ce18cb6 0x3c2609f81fe9e0f 0x26ba785c6550dcd 0x37da786c88909b6)) (q (w 0x3c4164f0f801e 0x3c465028009001a 0x270a735ce6b0cc1 0x3c4e4f789d50a2a) (w 0x6ba78ac6ef14b1 0x12b40414f178202 0x3c6e0a383a49e33 0x6ba78ec5f90eb1))) (q (q (w 0xfb41f58bef05a6 0x3c861ad8e609e3f 0x3c7e1ad8f1f0dd1 0x18aa791c69b0ea1) (w 0xd6c67d8709051e 0x1a6c3818d369e4b 0x3ca617483ea9e4f 0x34ee69d82af19f5)) (q (w 0x24006800f04b5 0xd444354f2b8c6e 0x3cbe00782549e5b 0x1e843eb4f31801a) (w 0xfbc03881ae8faf 0x3b744a94f339bc2 0x3cd633287109dbb 0x131a79bc6b1167d))))) (q (q (q (q (w 0x6343b34f398cae 0x2a243ed4f3b831e 0xcec18a4f3d96ca 0xfbc2048f2c9e7f) (w 0xd6c1f54f4187e6 0x33ec01883a49e87 0x58c1ec4f4586b6 0x1c0e381874c9e8f)) (q (w 0x15c42bb8473179d 0xdfc2058e5a9e93 0x18b422a865e9e97 0xac1d34f4d8c56) (w 0x11e43904f4f805a 0x11242634f5188f6 0xd6c1a887068893 0xfcc0348bb49ea7))) (q (q (w 0xbac7734bb587d6 0x3d5e08083a49eab 0x3cb27acc2ef0e05 0xa4c7a783a31de2) (w 0x3d6e0a683a49e9f 0x627aec2950745 0x17fc3ac40198882 0x161c09387729ebf)) (q (w 0x1ab459f47738772 0x39bc7388f2a967f 0xf141e48f2a9ec3 0x3d9620383ec9ec7) (w 0x1c7a6a2cd451095 0x5447004f6787a2 0x53c44f4e018a9e 0x2ba420c4f698292)))) (q (q (q (w 0x34007889e9ed7 0x22be4578009115e 0x29ba7b6cbef0dd1 0xb84156846f0af6) (w 0x107c52d86110936 0x208406580cd083a 0x1e5c516877d0fba 0x34004882e85c3)) (q (w 0xe9a237c9f9001e 0x378224dc3c7050e 0x2412b4f6f859e 0x17fc4d64f71801e) (w 0x3400489149ee7 0x14224d9c9b3001e 0x3dd636586cf0d32 0x3dde4da828112a1))) (q (q (w 0x3de638e87450d95 0x2a7c7bdc191119d 0x19bc6814a9f83ca 0x3df637a871c9a07) (w 0x3dfe4d7848d13a9 0x9e414083a312a9 0x3dee0ce8f7a9f03 0x25d25eecbdd1895)) (q (w 0x22a2397c72f0e56 0x24727c1c1310246 0x24414891f0baa 0x247a7c2c00d001e) (w 0x3e1e006800f0012 0x3e26112822110dd 0x76c0ea80630101 0x65c0ce88bc8103))))))))) (q (q (q (q (q (q (q (q (w 0x22840928952832f 0x3a3c4a84f839f06 0x8544444e8f92be 0x340084f8b8422) (w 0x279e4f38f869f1b 0x393a597cb2f0601 0xa045084f87801e 0x13dc2644a1192ca)) (q (w 0x3ae404d8a609f1f 0x3e4e09883969f23 0xc0c17f80571be9 0xc8c4238ec09f2b) (w 0x19143778bf49d83 0x1dac41b87111556 0x1cc44ea4bf5948a 0xd2c5554f9793d6))) (q (q (w 0x211e4238e349f33 0x3e6e4f7872d13a9 0xc4a7ceca2f18b1 0x3e7420e4f9f85d6) (w 0x3e86191841c9f3b 0x28b44f68fa38fba 0xecc109841a9f4b 0x4ec0a282569f4f)) (q (w 0x3ad451e82549f53 0xe8c1d28031070e 0x2d7a7d5c37d0706 0x83471d4fad8136) (w 0xc840448b549c77 0x1f1e3e388549f5f 0x3ec631e86390e35 0x12dc220848d1415)))) (q (q (q (w 0x21e44c84fb38972 0xadc1a14879978a 0x37415c83429f6b 0xf3c4d9434381c2) (w 0xd6c3744fb7879a 0xecc5d58c889f73 0x3eee31682d69757 0x2b0279fc0a91e7d)) (q (w 0x9c45ed4ac18472 0x3ef61518a6e97b7 0x3ada5e0cbc10e9d 0xbbc0704fbf852a) (w 0xa2418b4fc185ea 0x2d409e81fa9f87 0x3f1e39389c09f8b 0x176c3f94fc993a6))) (q (q (w 0x326e1fd8c9a9f97 0x7fa3f5c4dd0fd5 0x3f360d28deb9bd6 0x3f3e4e7872d1381) (w 0x3b9c18b80a5154d 0x15e02b82cc9fa3 0x176e2ef85db0fe9 0x15e17f80570605)) (q (w 0x3f2a52ac58d14a9 0x6c14245df8bbe 0x34f27e5c2ff0602 0xb545da4d3d834a) (w 0x3f4e2e989c0976b 0x2da435e873d0c21 0x1cf63f28acb0fc6 0x3f56006840b1655))))) (q (q (q (q (w 0x2e3a708ce111cd5 0x68c5f94b8f8172 0x3f5e337871c9cd7 0x188a7ecc5050d99) (w 0x38d27edc5fb09ea 0x32342904e35865a 0xabc1504fdd8dda 0x3f8604383169fbf)) (q (w 0x3f8e51688211d71 0x1d6a22cc47108b1 0x318c21d4fe5825a 0x309427e85031a1a) (w 0x3f9e567841e98c7 0x1a6c3a88cd3198d 0x184434a8eda9fd3 0x1f945b48acb0d7a))) (q (q (w 0x11f43674edb8fc6 0x16243fa447d8906 0x3fb651681e49fd7 0x1c827f7ca2f1995) (w 0xf3c34c867d1a1a 0x3fce33d8e869fe3 0x13ea7fac54503b5 0x3fde30f86210b52)) (q (w 0x1c6a7fcc6f50e9d 0x19ec5b38cd30e86 0x3ff626b8a569ff7 0x191432484650cd9) (w 0x3ffe3318f8e88cb 0x1b345b384a90875 0x400e1c781e6a003 0x11927f2c1291fc9)))) (q (q (q (w 0x1da4419884104ee 0x20ce2c6860c88cb 0x1d92802c6990875 0x1d3a803c095011e) (w 0x3e0c47850098df6 0x40062a09000a017 0xc02806cae70c3d 0x39841d2500f9526)) (q (w 0x1e8c40a85929cc3 0x1b3c34e8d08902b 0x13f476a469d8d9a 0xe9a76ac69d1a13) (w 0x1f7408f8a511bca 0x24626f2c41d157e 0x382808c33f067a 0xdfc3a6501380fa))) (q (q (w 0x3b9c75750158706 0x405e6698eb09d5f 0x34fa80cc1391591 0x34fe5918f7d08fe) (w 0x3df47fc847f198d 0x140c5dd501b9646 0x407e08f8184a03b 0x1c4438a852f0de5)) (q (w 0x19c428186cea043 0x173c34a8c64a047 0x15e43318bff0d76 0x3322812cb231efa) (w 0xdfc1d14cc9a03a 0x19fc21d501d86f2 0x3fde1218ff6a04f 0x26fc190808d0601)))))) (q (q (q (q (q (w 0x1c945125029932e 0x1c944ee502b9432 0x106a817c727205b 0x40c64cb8967076a) (w 0x230a819c32117fd 0x16048155035876a 0x40e639189e0a06f 0x1cb4511503b8e4e)) (q (w 0x40ec81fc9e5207b 0xe94820c35b2077 0x3036606834ea087 0x612822c73915e5) (w 0xc845cf5047804e 0x10745438300973f 0x2a1e41587e70ee2 0x353430984d911dd))) (q (q (w 0x1f743f28a2d1596 0x183c2df89e4a093 0x2c145658c591c7a 0x107c3ee87e5145a) (w 0x265c4b38905076a 0x6640978b808b7f 0x7940f383bd0336 0xfec3f38a83083e)) (q (w 0x183c819882b07fe 0x3cb2825c0890ba6 0xa4c4908f41059e 0x47c1d283a70936) (w 0x2d940f281e70316 0xa4c75b8f4e9243 0x276448e86cd0d9e 0x184c2e989df09a2)))) (q (q (q (w 0x28b4410860f1802 0x24865b28b5d1242 0xe9c162827905f9 0xfd40c5811f07de) (w 0x2a0c20e81e503ce 0x1c3a17ec7e70ee2 0x134436786630e72 0x300430985d313be)) (q (w 0xbf441588630c1e 0x1c3e49088670642 0x247279ecb5d1e79 0xc5c1498f4f8e4e) (w 0x21c044886716ba 0x153c3028e470e1e 0xbf2387ce3916ca 0x248649088670642))) (q (q (w 0x2d7418b82931059 0x248404380891292 0x278c2e9860f1056 0x26544818b650c0a) (w 0x3aba387c54f0e1e 0xa1c7a049218526 0x2b7c16a81a91dce 0xdca490ca091242)) (q (w 0x198c4f285d10e5a 0x134427184970d9e 0x183c60086131442 0xc8417e882b10c6) (w 0x241449088670112 0x26a45038997144a 0x3d021b9cb650e1e 0x397c1d18adb060e))))) (q (q (q (q (w 0x276419a83391e5a 0x183c60085d313be 0xb54678470f87b6 0x2a245b28f4f1243) (w 0x47c62283189293 0x2444157849b05aa 0xbac20e8e5d11da 0x2a0c4a483f5080a)) (q (w 0x2d94387882b0fce 0x2afa387ca890636 0x126c18c811f010e 0x24847a083f5055e) (w 0x282448282d50352 0x2a243878adf132e 0x40e2387c31b16ca 0xef466b49499e8a))) (q (q (w 0x1f7420f841d1b62 0x24740298c99145a 0x278c2ed85df1292 0x2d944eb899d1236) (w 0x3d024a4c5d30636 0x25221a0c34105c6 0x20ac307861309c6 0x219c18d808905fa)) (q (w 0x25261b9870f1c8e 0x14525aecf452079 0x33ec1d38a23023e 0x2b7c0d48341055e) (w 0xbf440989e516ba 0x252450489050112 0x1c3c433831b16ca 0x40dc1a0ce2d06e6)))) (q (q (q (w 0x1c3e393888686e7 0x2c247c949499132 0x3412a83a896bb 0x3116796800f0012) (w 0x26f264cc2e703b1 0x183c308858109b2 0x183c0da841a99af 0x1e6456587dd18b2)) (q (w 0x1812678c7cf15e2 0x1c9446c40ad815a 0xfb449483f29b63 0xc3c5819e9253) (w 0x1d0439186f08f17 0x1da43f988550932 0xc741d883ad1b6e 0x33ec77387fa8933))) (q (q (w 0x1fec04f8e7a8de3 0x1d06494835b1c9e 0xe1c315884b0ff5 0xd441f983ed05aa) (w 0xfa418a47418e82 0x79408f8087074a 0x1812727c18b03c6 0xa543a08e4f1e7a)) (q (w 0x2a0c39186f1050e 0x3674307831b1056 0x2a245b28db10bc6 0xfd42ec8bfe8de3) (w 0xc6c1998f2d07d6 0x27c18c8315050e 0x1bc45048adf05aa 0x2a245b2854f0b02))))))) (q (q (q (q (q (q (w 0x28b408f8cc28de3 0x3cb43ee83a507e6 0xa1c18d8333083a 0xb5404f8319062a) (w 0x237c481882d0802 0x2a243788a05144a 0x2a4c18246f196ca 0x47c162874183ce)) (q (w 0xe8c1d283f304f2 0x24bc4ff8b809513 0x63428784250dd2 0x78c2aa808f012a) (w 0xfb408f838703ce 0x285a549c3a51252 0x2a4c47e4cc386b6 0x1d946db4a939986))) (q (q (w 0xd6c49789ff134a 0x25408f812b074a 0x391c0f281e3011e 0x1c8c3928a930316) (w 0x20ac4108a83160a 0x183c18f831d0776 0x36c42f18d9d1892 0x4ae2c086f110ce)) (q (w 0x1554378c50f1f71 0xe94494811f1f56 0xba41f74a9386b6 0x40fa6cec2f31987) (w 0x183c4108b051526 0x2a4e09585810bb2 0x47c1d2835b207d 0x183c4158a8303c6)))) (q (q (q (w 0x2414549818b0bb2 0x2d7a095c5810256 0x9e41908a938112 0xe941d18941023e) (w 0x279c1e38c4116ca 0xfcc1f684050812 0x36c651781e49283 0x146c0cf878d1011)) (q (w 0x10942ac419f81ea 0x1cf420e44258842 0xbec18b88668e7b 0x1e3618d808704f2) (w 0x391e12880f31819 0x3532727c089110d 0x3d061908f3da01e 0x15fc2bd84df0fe9))) (q (q (w 0x184c27185da9e9f 0xca420f50378c1e 0x30fc62c50398762 0x32641f7503d8262) (w 0x1f5e3eb84029933 0x2c026a4cd490885 0x1cc450d503f8b7a 0x22479e504d93ca)) (q (w 0x40bc8264f3d8642 0x41460448abea09f 0x1c7c0c286f706f5 0x2e5e2208b96a0a7) (w 0x61282ac57b0931 0x15e462f5057808e 0x1be4698871f0a1e 0x416619b8fc298bf))))) (q (q (q (q (w 0x416e17982eb1d91 0xc1282ec3371d51 0xcf476a505f80b6 0x22473d893ca0c3) (w 0xf3c7228e5d010e 0x24f64a683ab079a 0xc62831c3cd18bd 0xc8482850658172)) (q (w 0x6a40a1891ea0cf 0x25065b28941074a 0x30b2834c19310e1 0x287c46d85811826) (w 0x35340448870a0d7 0x297c6f1506d985a 0x230c49d89550c1e 0x1604307493b9622))) (q (q (w 0x183c2c0889694bf 0x3a7c6b44b1199ae 0x135c4494cd791be 0x32449cbbf1106) (w 0x3c947954bbf9d6a 0x64c60a4e9f9fba 0x3c9633b89e69d6b 0x3532837c6770cbd)) (q (w 0x137c5bf50718f1a 0x183c2c089e2a0e7 0x73c0e083eca0eb 0x41de3928966839f) (w 0x41e61d981271759 0x1c742a0847f0b6d 0xcfc367507b8e3e 0xc5283ec4f70cfa)))) (q (q (q (w 0x3b9283fc2cf0666 0x49c5d54ee59ea2 0x42065668aa49ea3 0x367e5c88d9f1141) (w 0x2e465c88bc71149 0x22725e3c91b0f15 0x420e2a78f83024e 0x421645587271175)) (q (w 0x79a07ac0f50f15 0x347b850878136 0x343c7fc83629ee3 0x422620681a70382) (w 0x25544438e4f1e81 0x285a7a0c86711e6 0x2a4a845cab70dea 0x258c44a8281128e))) (q (q (w 0x1c845918a0f0cfa 0x422c43583cf1ada 0x2a4e433872d0e62 0x423638083cd0e3d) (w 0x2a3c4b0903d11fd 0x1344308882b0fce 0x21ac69b82ef01be 0x30242e783ab02f2)) (q (w 0x2c8c74e80a100c6 0x91c0d786f51ff2 0x41c8448b1b06c6 0x180c103818b07ca) (w 0x423e827908d0696 0x2a4c848c1311b2d 0x2c16b4a93a11a 0x1d441b182e92127)))))) (q (q (q (q (q (w 0x2a4c76550959ff2 0x2c6c1f782c51e82 0x15e4103840d047a 0x277439589e09e83) (w 0x426655b86f5212f 0xd8c1bd81030309 0xf3c6048b230dfe 0x422a84dd08d008e)) (q (w 0x4264845c72d0e62 0x2c6c1f7886b213b 0x42863968992a13f 0x261443f893d1646) (w 0x8f48448f4111da 0xd2c30182070eae 0xeac81e493d8af2 0xd8c476894d1646))) (q (q (w 0x427c0c58107211e 0x91c84d886b0816 0x180c4338207127a 0x3ec4827908d0696) (w 0x1934704493d8af2 0x1cb448086f51efa 0x10f46d3886d11e6 0x34342758c55098e)) (q (w 0x16ac0bd80050142 0x2c6c1238f330b66 0x41c844908f035e 0x81c0c583e907ca) (w 0x3c262ad04f0c06 0x137c71e860f0a52 0xb8457f882109c6 0x39141b78795145a)))) (q (q (q (w 0x4c419090671a9a 0x246c4ce88871c9e 0x2a4a799c95513ae 0x2a4e20683ef1636) (w 0x42527a0c6f51941 0x331c687508f998e 0x3ccc54985b3211e 0x103411e8b1b07de)) (q (w 0x1cdc43382070362 0x426c4354a938696 0x381474e4f33a11a 0x424c1b1508f9ff2) (w 0x343c7028ecea127 0x16ac8478e05a126 0x27641f790991e66 0x426679d87f4a127))) (q (q (w 0x2ee451684e118b2 0x17742f080950fba 0x2ffc55f841d0b9e 0x138683e89df0646) (w 0xfd4205840710d6 0x276446781312126 0x25544eb891b133a 0x3cca849c8670eae)) (q (w 0x381284dcb1b2116 0x426c2d5908f2116 0x3cca702d04f07de 0x19dc3154f339f62) (w 0x3df484fcca12137 0x428e2d585ff0dea 0x1cb4852c3231439 0x1cb446e50a797fe))))) (q (q (q (q (w 0x428c85385d52153 0x5ec5b1886b20fa 0xfd420584071e66 0x2a4c12390931c0a) (w 0x31543ab904f040e 0x2a4e3018867127a 0x3b3262ac72d1201 0x3fe2549c6031526)) (q (w 0x145430789930b9e 0x1e545168aff1042 0x8f443f80891a9a 0x38160988207081a) (w 0x304e61685d51825 0x25344c28e05118e 0x2a4c702c20711da 0x413c3018867127a))) (q (q (w 0x22241628f3c927b 0x103411e908907de 0x2a4e4ab904f040e 0x2c8c4f7c72d13dd) (w 0x3df42058f249e7b 0x16ac789908f06ae 0xa044f48f3d0af2 0xeac3b58aff0732)) (q (w 0x2d64616903d0f2a 0x255c0988a9311a2 0x24f447a898713aa 0x219c2ff82070696) (w 0xb5a49ed04f0c06 0x2cac549c75105d2 0x10340e78f1387d6 0x11c1e781849e4b)))) (q (q (q (w 0x3cf484e8f709e7b 0x2cac0d7810101f6 0x423430183ed07d6 0x1b32853c5791f62) (w 0xeac4ef871f0e8a 0x106c18d83231bfa 0x37f61fa8757083a 0x17844ef84dd0c21)) (q (w 0x1d9c7b887f520fa 0x63c0c6809507e6 0x2b2c62c8d4d0316 0x37f43ee87e5145a) (w 0x275c48d899d119e 0x102c7d8875712aa 0x2cf46048f2aa157 0x340d750ad8dea))) (q (q (w 0x1cc450b50af801e 0x42ac85690b18e5a 0x423443390a70816 0x42ae2bd857f0af2) (w 0x3cf4859d08b1ee1 0x2cac0d7810101f6 0x3ec484683ed07d6 0x42b462a50b591e6)) (q (w 0x42ac47990b50816 0x42ae2bc908d0c06 0x429c20590ad2141 0x15e484690ab130a) (w 0x3cf484589e6a14f 0x2cac0d7810101f6 0x275484683ed07d6 0xc8c83e89eca16b)))))))) (q (q (q (q (q (q (q (w 0xfd4205841d13ce 0x30b451687dd216a 0x261c4ea895711a2 0x219c3ab90a711ea) (w 0x429e2bc908d0c06 0x2cac1f5909d05ad 0x17842309098a13b 0x183c30980950a26)) (q (w 0x31646a68e3d0aae 0x1f945168b051596 0x37f44f081310fba 0x275c48d899d119e) (w 0x42b443390b112aa 0x2ffa289c4070816 0x144c7664dfd8646 0x180c43382071c0a))) (q (q (w 0x101c20590ad1f36 0x3c9412390a7213a 0x413c1038603127a 0x28b47d189de8a27) (w 0x62c8578c5920fa 0x3dc27d1c6030eae 0x4c47d183f309c2 0x275c48d899d119e)) (q (w 0x1386433875712aa 0x1f7428a90a50839 0x31643ca8a2d15fe 0x36546fe45158262) (w 0x41f4851851512c2 0x1d5c1f9818b215e 0x101c20583f50c06 0x426c7be4dfd96c6)))) (q (q (q (w 0x258284ccb3d1f47 0x64c5ff85150646 0x41f484c90a90baa 0x1d5c2708dfd1ee2) (w 0x101c20583f510ce 0x81c7028ecd16c6 0x14560bd860310ce 0x279c616907d1f49)) (q (w 0x261c4ea895711a2 0x101c289851511ea 0x219c84e83f50816 0x3c943018247214e) (w 0x81c3ab904f127a 0x14561ad90b08a27 0x425a49ec35b212d 0x145449e4dfda162))) (q (q (w 0x95249ec5130a2b 0x423439082b51faa 0xe941d18c8b02e6 0xf2c5b18b65127a) (w 0x1d42289d04f0a26 0x19ec663843b0d32 0x24f638f87210dfe 0x3816205840713cd)) (q (w 0x2c627d2c72713a5 0x1cc44e550999fca 0x428e2ff909d9382 0x1e0a35dc76d0d75) (w 0x428a852c1350ebe 0x8f446745138a26 0x39141ca8e4f19e2 0x26142c083b50262))))) (q (q (q (q (w 0x81c47989e312aa 0xe542e28a669c9f 0x4c42c083b5207a 0x1ee416e830094cf) (w 0xeb43cb90b58fae 0x419c7228d4d0762 0x24cc44b83210112 0x42de0988a671406)) (q (w 0xf6c103873112be 0x6c41a5873710ce 0x137c2718d48a173 0x184c13f82810a22) (w 0x20841cc85550aae 0x1e54516876b15fe 0x160404481311a9a 0x25fc4ca887f129a))) (q (q (w 0x12c410390b91312 0x183a288c34b10ce 0x291456587131766 0x2e7c4bfc7e10fca) (w 0x240c4398581076a 0x103428888ed11d2 0x393c8278207047a 0x180c43385130696)) (q (w 0x1cc45338a188a23 0xff41314a678696 0x2ece20e83bd0776 0x352619e833f10d5) (w 0x304a533ca671b2d 0x231c4a690b98b02 0x299e53390bb932a 0x1c5418d8fff11fd)))) (q (q (q (w 0x1f9c522841f151e 0x1754307882b1046 0x240c45e8581076a 0x91c53388ed11d2) (w 0x219c1038e4f0a22 0x14461a585130c06 0x1f9c17e83ab07ad 0x42844c24a678642)) (q (w 0x42f63968a169c9f 0x329a288c5150a21 0x175483550bf89ee 0x42fa835c8db12c2) (w 0x41ac47f50bf8eae 0x43061b68e46a0d7 0x1f9c5419071083d 0x10f46aa50718eae))) (q (q (w 0x204c43185570e2a 0x9e414089db20e2 0x16041da8cf11f26 0x25544c288cf0262) (w 0x33c63ab88f313c6 0x23626aac7311431 0x160460990c38e62 0x3ffc83550c59b2e)) (q (w 0x107c54787150636 0x20ac41187e7148a 0x22f41da85d50c1e 0x35542c090c511d2) (w 0x23b27ffc8670c06 0x91c6788fff2176 0x180c43382071e4a 0x41ae288904f0a26)))))) (q (q (q (q (q (w 0x2b6c1748c411ee1 0xfb41f590970dfa 0x73c20687510e9e 0x311285dc9d907b6) (w 0x5c4862c3c70786 0xa3c2038fd4a18f 0x3f7448e862b1656 0x17fc5b283a31916)) (q (w 0x102c79450c993b2 0x278486390c89e53 0x27644ee8f290e56 0x294417f50c7a09e) (w 0x2a3c1f587dd058a 0x277c13c840b0646 0xf0c85f83a9188a 0x43241d58171078e))) (q (q (w 0x431c4ee872b13c2 0x27642c090bb048e 0x219c10389e3130a 0x144482785130c06) (w 0x3eac3a650bba0d6 0x43141d250bf880e 0x3ad62ea8eb4a18b 0x3b2c863c5812186)) (q (w 0x18ec79490c5023e 0x173c42d50c98c06 0x432e3a687510dde 0x432c205873108dd) (w 0xe941d583c70786 0x431e2c090c7023e 0x81c6aa90c91d96 0x41ac85d8f250c06)))) (q (q (q (w 0x144682785130a22 0x27ba289c73113d5 0xf0c4f349ef86b6 0x25043a882e9078e) (w 0x22244f781cf07d6 0xf6c103823d15b2 0x14447cb41cf8e6e 0x16242c690728a23)) (q (w 0x79430786110336 0x4b40948a2d1596 0x2e7c7d787dd0fca 0x144484e49418112) (w 0x1ed418245118bfe 0x2b6684a83ec93df 0x344e13882e91a25 0xd8c00582d71bc1))) (q (q (w 0x3c966898ea10e02 0x41ae1f58b2b05ad 0x135c3318fb70e39 0x1f8c5b486bd0d72) (w 0x1b2a839c323083a 0x42563ab867d067e 0x2ee27c3ca011f0d 0x181285dc32309ae)) (q (w 0x43362a790cb8a22 0x427a661c40b1985 0xf3c6048f7d0b56 0x18ec37a835710d6) (w 0x34348468362a13f 0x3c9416b86990016 0x3c96661863b07de 0x287650e872d13bd))))) (q (q (q (q (w 0x1d14839886b1fe2 0x1a5431d83f5080e 0x433e39689baa0e7 0x219c66190731e49) (w 0x153c661909f1c9e 0x41ce74e8dfc9e4b 0x1cc44db50d18816 0x15e460450d3935a)) (q (w 0x221c4359033a066 0x40cc23750d593b2 0x40ce86a87311122 0x261486ac731131d) (w 0xfd42e7903321af 0x3b3c37a8e9d18ca 0x2cbe59786109d9f 0x37f2819ce0d1055))) (q (q (w 0x219c79290d11d9e 0x107435e89909d9f 0x20ac41287e716d2 0x19f444988790c26) (w 0x30241e785790e3a 0x18ec34a87451ee2 0x2c92792c3f510ce 0x2da44498879083a)) (q (w 0x2094331867d0fce 0x5ec307871d1056 0x42b479585cf0af2 0x81c37a8b3d18ca) (w 0x2345c64b2590ce 0x26b444390d18642 0x436e3968894a1b3 0x219c86c90cf21a2)))) (q (q (q (w 0xb147928b251c9e 0x3d941f983f50816 0x14441038ecf07da 0x433411b81ed209e) (w 0x405c34e4b259f2e 0xfbc69b82e30dfe 0x3b3e3ab840b1986 0x4252791c40b1e45)) (q (w 0x175466b4f259fe2 0x34a45cf4b119622 0x2554443858109b2 0x2e7c4af4cd793c6) (w 0x1f9c3988a191122 0x434c66b8b111056 0xed443d4b1190ce 0x106c1908ff1912e))) (q (q (w 0x2c4486b5017883a 0x181411882371f2e 0x2c942a78511040e 0x2c9664e87969623) (w 0xc8c26b8edb151d 0x425604d8d4c993b 0x184c86cc6631a45 0x425476150dd867e)) (q (w 0x184c33184d10d9e 0x28b45228acb0e2a 0x106c3ee87e10fca 0x3b0e2c08757076a) (w 0xe8a629c32318a5 0x40cc309509584aa 0x16cc7ba889310f2 0xabc15a87210af2))))))) (q (q (q (q (q (q (w 0x9e41e588670eae 0x21e48198610a1bf 0x1d442e78ecf1126 0xb1486f8f2d1986) (w 0xf2c5b1886707de 0x23443f4ecf84f2 0x1dc420e83031302 0x21e4309882b0fce)) (q (w 0x15e42d98f751126 0x21ac15782b50e42 0x1d5c76783f50816 0xd441e58b6310ce) (w 0xe9c1ad8f9b04f2 0x7b40f78237074a 0x144410383cb219a 0xe922d9cb11209e))) (q (q (w 0x330c3814ecf8a2a 0x2c6c1f6886b06b6 0x10e42fa8afc9987 0x102c6614f75886e) (w 0xf1c1e18c451987 0x7bc7ba8ecf1f37 0x1444302823103da 0x16cc588904f0a9e)) (q (w 0x1fec395882e8b67 0x2c461358cc28ff7 0x3e02661ce411ee5 0xc1425b86110b82) (w 0x28b43dc8ad11042 0x390676681e50f2e 0x282c2e9848d1031 0x330c7208a1313b6)))) (q (q (q (w 0x1a1434e84d11c5e 0xfac33082c505c6 0x14f438386e10dba 0x9c01485730a1e) (w 0x1d5c0c28483009e 0x38ac139826b04e2 0x18142d2871f1572 0x174c26c81e09033)) (q (w 0x247c3ed8011122a 0x47c0a28adf15b6 0x69c0de86051032 0x91c71584090352) (w 0x7b40c583db040e 0x35c76a868483c3 0xd8c82986f70092 0x9c43ab83eb1bc2))) (q (q (w 0x1c7c11e827304d6 0x15cc772845a9033 0x6bc0038bef018a 0x206403782e305ce) (w 0x2ae42d2823d03da 0x314c4138eb89033 0x26c2468c8e9c83 0x323e4ef88ff142a)) (q (w 0x323c75c88271015 0xbdc21e869521a6 0x1b8403d80d70ae6 0x37841b181af20a6) (w 0x62c138820707d6 0x169438f823d03da 0x393206bcab90cc6 0x2da425c86bf0646))))) (q (q (q (q (w 0x3ae441088250ffe 0x40ea17bcc8f09ae 0x2fbc2b9864d0dda 0x35c1f4806f035e) (w 0x8f40f688190cde 0x35e4338ab90b4a 0x1240c280fb0239 0x152c08e48198862)) (q (w 0x1b74314482781f6 0xbdc21e85730cc2 0xa6c366868521a6 0x20640c2803f01b2) (w 0x1d5c06b82eb05e6 0x62c1358867040e 0x209c55c866303da 0x9c411e85a50e3e))) (q (q (w 0x135c6b98eb881af 0xbde2008abe8537 0x23fc46d809b1322 0x3b9418d829b1442) (w 0x4184331868521a6 0xd8c36f86f71bf6 0x9ac13888670eae 0x39221b1c71f04e6)) (q (w 0xbac06f84d119da 0x1ec03483631656 0x4ec0b7856d035e 0x81c06b811f028a) (w 0x169411e81ed0316 0x18142ec8f971572 0x219c0f0823d03da 0x174c4ef407b8a22)))) (q (q (q (w 0x211430886bf1442 0xc043dd8a511596 0x35e433889310f2 0x5be44c85d3110d) (w 0xc8481485d31309 0x2084180861102de 0x78640287ff0ee2 0x7847d48c870ae5)) (q (w 0x142421a87070dc2 0x35c33d86cd09a2 0xb14715875721a6 0x198c30285a510ce) (w 0x169455c871f1c5e 0xb8c16982e90c0a 0x8c420483ef07da 0x1ec1388511040e))) (q (q (w 0x13641908adc83c3 0x221446685d90802 0x270c4c189ab13a6 0x784383c2470c02) (w 0x219c2d98511040e 0x2066191829a83c3 0x152c1bd4bef9c6e 0x26447f18de2990f)) (q (w 0x23b44c28e4d118e 0x15b41b14bef97de 0x61408f81450276 0x1b3406c80d501a6) (w 0x1d5c6618bef067a 0x198c11b8867040e 0x169438f8c871572 0x18142ec8e2f047a)))))) (q (q (q (q (q (w 0x1b3206cc237047a 0x367406c4363a022 0x1ec0f0823d1252 0x23b203dc2710a22) (w 0x1f9c541841f03ca 0x224c43c86111056 0x1a7206cc8671c56 0x134c64d87f50a4a)) (q (w 0x222c44c84d109aa 0xc6c18f888110ea 0x107c1eb841b0c22 0x9cc3ab87dd1042) (w 0x136456783d683c3 0x28b40f2887310eb 0x136456a41e183c2 0x784476887f03ca))) (q (q (w 0x219c715818b01b2 0x224c43c8b2e81b3 0x129428441e190ce 0x7640f08cd30d9a) (w 0xfbc16282e305ce 0x10243ab80d91b3a 0x241206cc8671c56 0x262421641e19dae)) (q (w 0x12dc1eb8817092a 0x14b456887dd0b26 0x1e5c516842108c6 0x13640f28c6f10ae) (w 0x10b40c58c98885b 0x3642e7816f03c2 0x102438586051986 0x76206cc8671c56)))) (q (q (q (w 0x364717442d8b9e 0x144410381630462 0x1ec0ba83ab0b66 0x5d626c8ace81b3) (w 0x26ac44285d910e9 0x91c30089c31306 0x16cc288820701b2 0x36603d83ab10ce)) (q (w 0x13444e68d9d06c5 0x7943088eb90316 0x1f743f28a2d1596 0x23342f1809b183a) (w 0x260c4d589d311e2 0x39221b1c2710eae 0x100451048758136 0x1a40d7488b91b6))) (q (q (w 0xbd46f080df159f 0x134444586cd05d2 0x107c30883f50636 0x1f74410841b151e) (w 0x7947244b2f8eae 0x62c5978c8f945a 0x349a597c8751c5a 0x107c308888b0636)) (q (w 0x1f74410841b151e 0x64c4ef4c998eae 0x2b345474d2791b6 0x1d2767ceb91ae7) (w 0xdc085825905a6 0x12e4243843d0ae6 0x134406a80d3096e 0xcf476486cd053a))))) (q (q (q (q (w 0x34e6ce826b0eae 0x34c47f8d2703c9 0x326451687ff1d9e 0x2cbc4948d9d10ea) (w 0x81c43383631986 0x3ae44c840d584e2 0x28b4568882101a6 0x39344638de30f2e)) (q (w 0x24a406a88ed130a 0xd8c2ec8cc3165e 0x34e1388867040e 0x2d6404d8db11839) (w 0x23d44c389af11a2 0x8f411b80d313e6 0x5ec0b8817901b2 0x1444103807b0756))) (q (q (w 0x1c3a03dc8670b66 0x184472880d389b2 0x184206aca2d1042 0x2f1a06cc82101a6) (w 0x108c02e801f0e4e 0x1ffc06984b70972 0x333a00fc0ed01b2 0x7c49c40d9880a)) (q (w 0x198c40c8e370cfa 0x219c06a81e703ca 0x224c43c8fe6803f 0x3dc41f9410b90ce) (w 0x36400f429d90d6 0xf6c06a81e50316 0x330c7158e490362 0x1de440b401f90ce)))) (q (q (q (w 0x20842c982a3002e 0x118c435877d15a2 0xfac3cb8a2d0a5a 0x6fc0f2885718de) (w 0x5e26c82070316 0x72c160901f20cd 0xfcc1f7886b07ea 0x81c0b184ff002e)) (q (w 0x62c06c40178642 0x19f43cc8f7103ca 0xb1418080d70f76 0x5bc0f08321002e) (w 0x3ec4715870b003e 0x330c33185a50e3e 0x219c10382311572 0x6fc1f940179c5a))) (q (q (w 0xf3c4358f7107d6 0x16947d88017079a 0x1ec2d985110c0a 0x400c18140178462) (w 0x1f9c3b88a8307ae 0x5c717401f8642 0x3562008adc802f 0x144410380170e0d)) (q (w 0x2c0a00bc8670b66 0x6bc003813b0212 0x366435892881af 0x19bc5df80d71a8e) (w 0x198c5f7867d0cf6 0x16947d88ab90e3e 0xf3c85780d881af 0x3ec466180d7079a)))))))))) (q (q (q (q (q (w 0x38bc30285d90b4a 0x1ec00b823d046e 0x5e4338511040e 0x174c03dc3b51281) (w 0x266448989b11106 0x23bc4a88981137a 0x35e3008f73137e 0x1844415801f0e1d)) (q (w 0x2262069cd8f01a6 0x28944f2896700f6 0x34c4d48a07126e 0x2f1a069ce2b1c92) (w 0x12dc86881e500be 0x1cfc094812d145a 0x7c7d787dd100a 0x25544ce83b5173e))) (q (q (w 0x17e26c85d313c6 0x7c06cc80518d9 0x136402f89e512ce 0x38b4069816f03c2) (w 0x38bc3008e2b01ae 0x3f2430082470362 0x134c5bf405f840e 0x18440c6818f025a)) (q (w 0x28b456581e503ce 0x1f743f285890b1a 0x30742f18c4901a7 0x27443de88cd0136) (w 0x26ac4a989d311e2 0x266c4e289171306 0x31240698c1c81af 0x246c4ce88cf076a)))) (q (q (q (w 0x26c39389e313ae 0x134c6d740d39b1e 0xc7418f816f87f2 0x40c452a86110c1e) (w 0x28b43ee8821083e 0x259c47083b51bc6 0x281c49b8a2513ca 0x392404d80d31352)) (q (w 0x35c2ec8cc31c5a 0x17c11e82371c5e 0x14441ed8207002e 0x184200bc8670b66) (w 0x23344e085d5150e 0xc84302823103da 0x26ac44284d9011a 0x16cc28882071306))) (q (q (w 0x7c6d0405f90ce 0x1cc444840d389b2 0x34c0dfc88701af 0xb7415387d681a7) (w 0xc04181836386de 0x1f9c3b883d7083a 0x136419086111056 0x121e4ac890910f6)) (q (w 0x1f5a2c9c0d310cd 0xc041d685e385ba 0x1dc41eb9039083a 0xc84308882b0fce) (w 0x238c47b887309b2 0x1cdc1ed84870b26 0x263a2c9c8671c56 0x1ffc25b8707891a))))) (q (q (w 0x21fc26c86111042 0x219c7158593130a 0x103456c83ee8b27 0x4224794906a8e1f) (w 0x164c2e787510e1e 0x91c0d8840d21a6 0x17c2d28601211a 0x17e00b8511040e)) (q (w 0x2e7c3ee8a2d1535 0x244c4d8888300f6 0x25444c089bd1332 0x164e7158f7311de) (w 0x1cdc1ed80d3090d 0x4878362 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1188999232510689289),(11,623989487873820207854956847257),(12,3813882065134531181969828853543102339344777250),(15,1072075721095061590671534202894),(37,954875282531164297),(40,70427603630808318149271692),(43,747805852612901954708832616486),(44,846853145309220565352855535686),(47,41376765180734506037051103140834836577),(54,8781650092566125314246),(61,11053721301619726183210795354219865268137601785873),(64,544755279439118145865691332752),(86,67708074110142646372671631),(96,927837191354318991),(97,963870386419859607),(105,23928071545664885836071462878478327822),(106,309514329667031956752364208157),(107,9664421904),(108,15938405764483546472462),(120,2515266406971510306941989988876316),(122,1825622382324587710372599866408966),(124,534854176828936409132123234440),(133,4868288388766172730849941950758944),(135,703177750965524787600633831443),(149,103679242340182379806271348912111424826151735741854815749396766752),(173,9335146994218279608473),(175,8818512056613516525702),(183,90552084902864711843188478208395966570701061502550045),(186,11843246595068223815697),(202,9335174031210079281335),(203,711654509138894875),(207,282277532887434866873424109578),(223,1179664),(231,344402977501135433271674434008881083981855),(240,1134993974026280990),(298,91819019944070),(299,94018043199622),(300,98416089710726),(301,124804368777350),(305,14905419600110310195234),(306,92918531571846),(307,95117554827398),(308,99515601338502),(315,194621209395299),(321,10847144907794660253702),(322,10847144912192706764806),(333,34155991763780352463994912),(334,8412557569709464420506),(335,1035923583082487942),(336,1035927981128999046),(340,716156463526002742),(355,2170465435547780508135207559380998),(356,309519165923712734181814820878),(357,6899798441129872670736),(358,10994736881380184383498),(360,8892118868581690892434),(363,95669055742090),(364,8781717634463827353766),(368,214768032062890090241803503869556212477074084810858510),(379,309504656636945369757439410190),(382,71948258538071699694848073926311141390),(416,103679242340182379806271348912111424828627615783423996812916424721),(417,594274089419844137426158207116),(418,131953275027600),(419,102815746965555),(423,11289920815357093109778),(432,851282596369686674),(433,2515266397298923036788905084207132),(441,12656157512229294409945233021497976663650832004812499543392273),(445,116560246309013),(461,136351858450599),(490,136351858475160),(491,11806208971939372072977),(530,188022327369750),(534,6936682921528617173085),(545,12027736546106405347334),(546,12027736550504451858438),(548,7674777890850203615367),(556,963885233048445062),(562,3991996745016874425082438024521077753788022818),(567,98967590600810),(574,1085498365570318473),(579,23112080007722617146127151483997803575663694962702),(588,19083155613149738475282599925326104287671187353715767102529570),(589,824254950418882710),(611,936862535504150670),(612,1085495067505451184),(624,468782696477448837690561325757899177083143951230465844758811869737793191325990943),(626,36574175471427282584936465),(628,1085492868750647503),(630,1026944424327389391),(631,8966117537701803770003),(636,1085492869623087313),(637,1026944424327389329),(639,134702725243050),(648,67708074078624047124717721),(649,15033172059),(650,12550856883),(653,12470512453668838203410),(687,14564352151),(713,337597164577181611378874134180634403659808),(716,1099011912359174291),(729,67708073988544906879246423),(735,41874373656999248179624264557020971040),(740,240188176272918695816242397215),(748,138553498763357),(749,123315045737123898500644930),(751,122408351372412926619615298),(753,2515266397298923014270907014463516),(754,8523395679932775022793),(758,1026944424931295389),(763,138553297805468),(788,1982691),(789,1884387),(790,16040878255),(792,136355885244595),(801,13208413754460270772294),(820,13208413748962376736809),(821,13282160193960348811304),(822,13282196226605859799080),(833,1117024664621465800),(834,1080992019110232232),(835,74962293209714411527602344),(836,1117024664621220008),(843,711637468185468958),(846,616566986126428274670519582893),(848,138554573168844),(849,131957301805228),(850,9298244511517264707756),(860,111228775972070390909116463),(861,1445717610041507888),(864,1067481219825541326),(866,15906513073),(875,1819518576525467666),(888,1099011912292032595),(889,13724936101522781667380),(897,9335169527061367193780),(898,1117027414004367540),(899,50033081278528),(900,9298276039463032750258),(902,1020099166546597742856454406176),(919,1523827),(921,1523819),(926,309519165554777856006963986464),(928,14206428078128464511811598),(938,76473561182720885484126380),(941,14351864145614343323654),(942,1860017436120989718),(943,14499438098204019736582),(944,14315123789751604543522),(945,2312442300355490579888528234397714),(946,14942159955973048975366),(947,15089733908562725388294),(948,15089887040847405711394),(949,3449143),(950,3023169),(951,1932159145617358880),(952,3547439),(953,4464580488031405129753),(957,3350793),(958,3481873),(959,3514641),(960,3186967),(962,3449113),(963,3514649),(964,3547417),(965,1825580289944514897476308764278790),(966,130845172359183),(967,3416349),(968,1022595298862544476828044877838),(972,3514655),(973,29319698112917294823981078),(974,14499591230488700059682),(975,14647165183078376472610),(976,14794739135668052885538),(977,14499591248083033849922),(978,3187043),(979,8228094636420488282251),(980,3186983),(985,3350827),(986,750248187656341085507639566350),(988,3481903),(990,1117010367546572857),(992,3186995),(994,1040428282691272873),(995,3055923),(996,2892087),(997,2548015),(1000,3547447),(1001,2434136757675242939008448914014232),(1003,2515266397298923014271456770277404),(1005,711649014735487006),(1011,3547457),(1012,3252551),(1013,18943791114693778954520362599643152450),(1014,1445708812874612768),(1015,3285347),(1016,3318087),(1017,14942313105852063088706),(1018,15052993570294320398402),(1020,1035908187906162790),(1021,133050705985670),(1023,3383631),(1024,24181431311140196295327758),(1025,1508732266602610702),(1027,3187027),(1029,13577312604388730871887),(1030,284755528881373903497283764246),(1032,3514711),(1034,2434136767347830231678982132613144),(1036,279805884528888647386187292704),(1038,29319845722916825407619104),(1039,1080944184179867760),(1043,1103480875222524053),(1044,702641815480746012),(1046,1116972981198831736),(1047,80273610948714),(1049,12987052816778924785737),(1050,3383655),(1051,3449191),(1052,3481959),(1054,2271889873848535090615370251567138),(1057,136355885326525),(1059,279805883864684250897179738129),(1060,4316799350066922192914),(1061,1099011914909311159),(1067,3579064710499651502097),(1069,36574286124867380446691360),(1070,122408203798455938494070850),(1074,8302034751047790600395),(1075,1425454),(1076,3416445),(1077,1026919683100868776),(1078,26599578080272879938953242),(1083,11806208973589243494429),(1084,1080959577744613423),(1093,9298239962829606625341),(1097,1080977169931051089),(1103,684627416971264024),(1111,810742502202212376),(1116,1117015867252736089),(1120,8892402621749313249456),(1138,7896026202252887867535),(1139,747772005199160331514836926478),(1155,810743601982406702),(1157,4503145590547870250863577975439414),(1158,837749804301860922),(1160,80273610948672),(1162,927821796849270862),(1164,963869287847886934),(1166,80273610948698),(1167,1008886590141939808),(1168,846779546028187787),(1170,95669055742107),(1172,9298001285247925452954),(1174,56826413405898744144216202),(1176,8965959893570152513674),(1178,842270998531358858),(1180,1135006073687965820),(1181,2765597333179099147058343545027152129365901343),(1182,626472924403031012768000442525),(1185,972895731106177177),(1187,1080959577744744497),(1188,16912613392),(1208,837768498281513018),(1209,15436562534),(1215,794833976715825522382461141024),(1241,927840490828922958),(1267,1008905284121591904),(1271,31074314831330990329219108196030078990),(1274,125908511481958),(1288,9150620988537844391975),(1294,16242311280),(1299,100949475365906288218857546),(1300,125359158403281),(1301,8781650092015966339210),(1302,3383583),(1303,2629919),(1304,1445673074652561430),(1305,186),(1306,9150621011627119288416),(1307,1445681871819456550),(1308,19647258394216945615585302),(1309,9150666047626010296409),(1310,846779546229465235),(1311,36574286156398625823326246),(1312,1292568830941724704),(1313,103366643826715),(1314,3449209),(1315,299615645461891771489036132384),(1316,1445722008624889912),(1317,36574286156377732283760672),(1318,9150593986187708997784),(1319,1026940026482163865),(1320,3383599),(1321,3088671),(1322,12987052816778052313120),(1323,299615645461932312132019552281),(1324,36574286124865180886564896),(1325,12986944725439260139551),(1326,13872496542763753201752),(1327,12987052816778924843040),(1328,1589788262728384526),(1329,12483543070),(1330,3088695),(1331,8782746403266620561577615816794126),(1332,36573843430029008950460454),(1333,16107651184),(1334,8855473062466563088465),(1335,2028448957264014187371642338213922),(1336,36574286084320138245832736),(1337,100617260703894),(1338,614090803816416130059610947782),(1339,8781623074816718921863),(1340,8523422700980246069390),(1341,13624746122),(1342,1026937277300465809),(1343,12986944727089064599584),(1344,71939277553795899520565386),(1345,3547423),(1346,11142297321521979711530),(1348,3793266213132243371059007497429006),(1349,19647073926779507122053142),(1350,103366643761179),(1351,11806425149669892284448),(1352,1080949679992873053),(1353,9335043396580825981066),(1354,96719821358681035907727392),(1355,123157785346139),(1356,15033172027),(1357,10551956494957135781902),(1358,68916963040788673358667911),(1359,10552240204141474078734),(1360,11142315338119512449038),(1361,123155906691105),(1362,106393368057717874364260432),(1363,1094477525801844870),(1364,968374535870169230),(1365,11437526296992653131814),(1366,1135043461982617785),(1367,999917328803635350),(1368,7933005284633293947047),(1369,1364608281359892494),(1370,10551974489564368805902),(1371,139104596893867),(1372,1121523864993988761),(1373,1139547611231568050),(1374,1445673074652528654),(1375,19647258394216945615552526),(1376,8302034746649273950361),(1377,851266649557827642),(1378,1121530463808848073),(1379,1139513522008596634),(1380,963850593868234838),(1381,3514721),(1382,2892097),(1383,711654513434574991),(1384,3481935),(1385,8892344075504450085024),(1386,1292586425543950368),(1387,16912957498),(1389,707150362641645626),(1390,29319845686888028388589600),(1391,1134987379708313724),(1392,9335079445721628926112),(1393,1040449725382910154),(1394,9335079445721024561305),(1395,1139536065151606984),(1396,1445681871819423758),(1397,67705712620638843091812430),(1398,131396874534958),(1399,8412683685342639022215),(1400,3383607),(1401,36574286084320138514333728),(1402,2629943),(1403,67707778714526292569571424),(1404,1544765462205054998),(1405,1292563883072208918),(1406,16980418780),(1407,3449175),(1408,26599578134303431016529942),(1410,3383639),(1411,3088727),(1412,2547999),(1413,7896026205551691227270),(1414,819735405792378934),(1415,1040432131183337622),(1416,76473708517959602951004314),(1417,29319845722928921377816598),(1418,1117015865104793657),(1419,8191286716664982528139),(1420,14315123807345938333762),(1421,16980418748),(1422,589316285113278448538689577094),(1423,8191142586633432547467),(1424,8191196629828960985235),(1425,1139547611231617208),(1426,1292595222710714416),(1427,133606032556210),(1428,16309330098),(1429,103366643826827),(1430,842270997189091467),(1432,240188175866910160218164035598),(1433,1589806406616612896),(1434,824241204979908742),(1435,842260551895662682),(1436,8191196638075298168971),(1437,932341340804694166),(1438,1139547611231699122),(1439,15503990991),(1440,2892111),(1441,29319698112943135964528654),(1442,9298280537558256320614),(1443,1139547611231748312),(1444,2744607),(1445,9335137999662871871633),(1446,1085494517078286505),(1447,1044962120432017583),(1448,8781492448434473517195),(1449,13208413754460270542886),(1450,19647110820264355939139598),(1451,121508115734677),(1452,1008892084880662555),(1453,16309330130),(1454,10588822942266880737311),(1455,14508844000472858901004302),(1456,614091106047893552814687125672),(1457,16711983288),(1458,842274297670213779),(1459,1085498366644265136),(1460,3481969),(1461,8523395675534191083655),(1462,34156139369243293977493518),(1463,6494024117452704669832),(1464,8191322730068637335705),(1465,136351858475181),(1466,833263249520951440),(1467,1035927975893524519),(1468,103366642786347),(1469,102808431255595),(1470,102816753819802),(1471,2028448957264014187361744988487686),(1472,2028404384168011861222355525255174),(1473,13872496542762679066649),(1474,455616342022563348727372857480),(1475,977373487780929670),(1476,136346555850807),(1477,1134975283938926647),(1478,19647258394225192691040270),(1479,71938724056882700748931207),(1480,136349642858551),(1481,11142297321521912561678),(1482,13872496542762075086873),(1483,108202661326189092844003375),(1484,932333094467453063),(1485,596759038729692485308101558416),(1486,299601136617913825975664427040),(1487,96718529974000387191210001),(1488,13872496541113814548536),(1489,139102985822317),(1490,1103505068840812700),(1491,96723400612527874823880736),(1492,1117027414004408500),(1493,279794095952431733781381193750),(1494,19647258430258388293386262),(1495,8264789916147932979215),(1496,8264852992934283698191),(1497,67132504457823135167063773071087501341),(1498,8781492450084345192587),(1499,1071952929991499918),(1500,5131994357496891653403936064667680),(1501,1085497268072218825),(1502,11437765008663691845682),(1504,113648362087171719690911800),(1505,1085491220020134095),(1506,1080943079768596527),(1507,222849156487340519047714390022),(1508,69521425950599287017750662),(1509,13577366650333239574576),(1510,1040449725315760270),(1511,1026942225639637192),(1512,5132063720829920483788770644697288),(1513,1103507267595632840),(1514,1026944424662982860),(1515,1896081971361939512),(1516,1121521666642092236),(1517,136351858401432),(1518,564567761451555793583522513031),(1519,13872496542762007986201),(1520,833265998635532440),(1521,75264635363109006095352008),(1522,1035929630799093894),(1523,69519986937908557633470598),(1524,8486326530506415587462),(1525,569519520206555583657253429382),(1526,4219236424356049666835867795292294),(1528,34156139261156903793066016),(1529,8191075032088930558091),(1530,8539496118570289373311757392994342),(1531,1094477526070509718),(1532,1094477526070542490),(1533,1013431976714641568),(1534,1013397337668722827),(1535,29319845722916825407553568),(1536,12987016787981636993041),(1537,133605831188693),(1538,1013412731167121555),(1539,12986944727638752886809),(1540,136905573990569),(1541,19647110851799450076315670),(1542,2312358120432819174024336059219974),(1543,16107044971),(1544,8154384215269987958920),(1545,240187873930778806523334483997),(1546,29319845722898681519357974),(1547,10551929440923711389721),(1548,1094498968359362743),(1549,16926990841650492131688462),(1550,11806479192865420607517),(1551,1950141655537868850),(1552,72543851211628798608523421),(1553,9187564047074940551344),(1554,9187564043226112983216),(1555,29319698144468883111936022),(1556,1026944424662892697),(1557,55917283791708376690819104),(1558,86441553801710807428620317),(1559,1049460773398061206),(1560,932341341543014542),(1561,8781650092566124912779),(1562,8191070525190499868814),(1563,5866758253904959512715),(1564,29319698112943136233275424),(1565,26599578080273431238426646),(1566,1396214294534086678),(1567,1292563883072307222),(1568,100616656593031),(1569,8191286701271417012363),(1570,68915671624575129729958038),(1571,1585381974309830688),(1573,999917878962176135),(1574,1950088878576943126),(1575,69521425955105635693084872),(1576,999917328870719577),(1577,111225344855148633803726895),(1578,133051510906910),(1579,8486331036855090659496),(1580,10551929453568162258970),(1581,1067476821644869837),(1582,824256049930616982),(1583,41377150457384385858636764117683404822),(1584,9187550532427432263849),(1585,5050921703014662684863250532868241),(1586,1139547611231781084),(1587,9187577558973266985127),(1588,9298276039463033012434),(1589,3579082724901046706193),(1591,24181431293125797785845777),(1592,11437373169657520209951),(1593,1085489570551292105),(1594,76473561182720885954093260),(1595,1139544312227045589),(1596,1013431976244936864),(1597,9335151509363786260680),(1598,1040450275608510671),(1599,1121528814205984976),(1600,1076448282543308939),(1601,36574286084320138514137113),(1602,10551893412126692425745),(1603,134702188167317),(1604,96718234826095207838384153),(1605,101167352135815),(1606,133605831123122),(1607,15238145598853753290766),(1608,16175128798),(1609,9298244511517264969932),(1610,1139544862251253964),(1611,846779546229530781),(1612,560827216154774647508639370311850227261472),(1613,123617277192009961460531234),(1614,5131915129334377348525698933186592),(1615,133055739748507),(1616,1099011914909532372),(1617,1013431975707648145),(1618,95669055742095),(1619,4888650045273050160963861810184224),(1620,134156727500883),(1621,5030639290387072949238621306814614),(1622,34155069322960886986653713),(1623,26599578134303431016529945),(1624,8966117537150907105427),(1625,1139544860908806301),(1626,12618009843415447429145),(1627,8781496958631842013354),(1628,7626978369070845925781767211909152),(1629,8357145114802306061043868258205728),(1630,849303339624973870246088081440),(1631,999886538719502471),(1632,314456800247770870948035793811314557714566),(1633,1135029716073955406),(1634,34155991687204313848217632),(1635,1139536064882999453),(1636,626470506366937860168507170961),(1637,11806353092076122865689),(1638,1085494518957662409),(1640,9187550532427432255689),(1641,1085498367919333552),(1642,8412683683694915084441),(1643,41209759624436307750156141067231420448),(1644,1139544311555875029),(1645,8191327264457341984921),(1646,1139544311555596466),(1647,11806479221453327106080),(1648,74962256325246109491724454),(1649,9334894772295564476554),(1650,215421214094086426220741001247),(1651,1115169303443433507736411460740919381498912774),(1652,9335147005764091478195),(1653,8523395679932774531207),(1654,29319845686869884500394006),(1655,1139544311555645621),(1656,41210591297331939008096806666506723360),(1657,72846193360510996046315680),(1658,123616354638624696635285538),(1659,12618036865563303231567),(1660,8892357587952868188320),(1661,1094477526137757862),(1662,2515308503280075497716417898545186),(1663,8523395679932774604935),(1664,8191327264457543041159),(1665,616566986126441793164238241960),(1666,1139544862318362829),(1667,12618090908207934595091),(1668,1085492868750647441),(1669,1121521666105204940),(1670,1121521666105114777),(1671,1139547609687875765),(1672,14462706746241732370438),(1673,73148756690155549895319725),(1674,8929070911221921120426),(1675,19647258430245742634516494),(1676,842273746773524627),(1677,9187518998433074962585),(1678,842273747780214938),(1679,1121523315305275561),(1680,797232803033186448),(1681,1085498367650693201),(1682,71939646596776410830545111),(1683,1080949679992332315),(1684,1445708812606111776),(1685,10551785325185745502233),(1686,1932097572362125344),(1687,1094478076094898330),(1688,1121529911972421813),(1689,53199119357155448965939336),(1690,626472924476854022259514900667),(1691,1139544862318100653),(1692,626472924476876542457211945160),(1693,73450729886136926427553966),(1694,932347937874485393),(1695,76473745663680668939780273),(1696,1445686270402904102),(1697,8296213655892576140887563882962958),(1698,73450582312183786861117594),(1700,8892357563211104788625),(1701,1008927826257715356),(1702,10551929453568162258958),(1703,1026942225639629000),(1704,1585381974309830744),(1705,15503966415),(1706,16643981403),(1707,8966117537701804040339),(1708,9187564043225576104141),(1709,1117015867454570701),(1710,8191268687422998823051),(1711,8781582533071002132619),(1712,1071974922707345558),(1713,1094477525197996179),(1714,1026942225236975816),(1715,819754099772031030),(1716,12987052816778589241376),(1717,1121523865060974745),(1718,1121523315305160857),(1719,123616354679158742481960994),(1720,13872496536163193389109),(1721,13023910258534722691104),(1722,34155991763778151360233489),(1723,8965964399367460831366),(1724,8191178615430451511443),(1725,55616823422433217888854151),(1726,76473745596118427655340192),(1727,16926990841650492131713038),(1728,1139544311153000629),(1729,9187505493132019638479),(1730,1139544858761240749),(1731,8191178615430451503246),(1732,116009685147786),(1733,1022413884181561479),(1734,8191327264457945694343),(1736,16912924726),(1737,12483739702),(1738,57128644878783260614418486),(1739,12214558774),(1740,6715331001493094449206),(1741,1013428126947156118),(1742,130304678666394),(1743,1116992773347090489),(1745,94018647244934),(1746,819740897712545809),(1747,1490998),(1748,133053121519670),(1749,4464548965583463874585),(1750,1445681871819456526),(1752,1445673074652561422),(1753,117269494144196338226946082),(1754,122407096840658888262115334),(1755,122105197422654854925770786),(1756,851283146058317978),(1757,102816485294234),(1758,8302034753246746378385),(1759,4543715360910757142967413239840904),(1760,819708462119526425),(1761,133605831155925),(1762,1139513521471725722),(1763,8781442908838572466311),(1764,8781695141206178521257),(1765,8892402596458196713614),(1766,119311374639250),(1767,69520872399639044158505094),(1768,1139544860908757171),(1769,819708462119526417),(1770,8781695141208057569449),(1771,1013412731167154318),(1772,1094478076094660755),(1773,8117414157133615882380),(1774,1121529913046163637),(1775,9335169526511208620205),(1776,103366643761299),(1777,10551947455322220896270),(1778,3732416472773544201412099336036366),(1779,1950150451093954574),(1780,532370741000900062143799582873),(1781,8191201148272062488730),(1782,1040455773166624934),(1783,98416425255046),(1784,8781582533072008765578),(1785,1008859096914780185),(1786,16616688737389691836617105506075492358),(1787,8781438389294415822982),(1788,968361341193633882),(1789,71939609680754869359984774),(1790,242),(1791,11806208973588706598929),(1792,7932816107608877383704),(1793,968374537145409671),(1794,9335061411529963667552),(1795,9335151502765642449052),(1796,5132053817913626361665721742885019),(1797,1022594995413635990054074892310),(1798,1950085030084952102),(1799,9187577545776375971992),(1800,71939609680763667063554191),(1801,57124143269719434202447886),(1802,963870386017198219),(1803,8486511180284925698087),(1804,1360178899908419626),(1805,716156463526002778),(1806,1860017436120891414),(1807,1040445877024710791),(1808,1139531665762648237),(1809,1035947225669755014),(1810,9187564047075276095689),(1811,138554572750960),(1812,138552290164795),(1813,927828394320977935),(1814,2064448),(1815,16913268832),(1816,16913121358),(1817,12322888959833724805134),(1818,13577312602188029632529),(1819,16913399920),(1820,1024064),(1821,279794095989311702333623812110),(1822,12617969311018801094687),(1823,7932942225441410891910),(1824,279807093454708262015361998880),(1825,160949132097932079029763121166),(1826,26296202859679909463449614),(1827,282270278373146871828672757766),(1828,16912728094),(1829,12322934001327489499150),(1830,927828388952268815),(1831,1982528),(1832,9298086833846011830353),(1833,8191142586633432539271),(1834,71939498793112749145948328),(1835,8781496958631842013357),(1836,131957301805227),(1837,810742502202261534),(1838,98967590600768),(1839,824256600088977543),(1840,76171477315281164491440278),(1841,788217355763310656),(1842,1099011915781652655),(1843,842260551895662656),(1844,69823103782471361639809159),(1845,8191075032089131884683),(1846,76473745672655979001831570),(1847,102816753819818),(1848,1071958427885191337),(1849,76473487157030168680571050),(1850,121510397894802),(1851,9003105604190109843602),(1852,626471413319520937384399331474),(1853,8781492448434943377550),(1854,833262149740863630),(1855,138548934877277),(1856,8264857502583775559738),(1857,1013397337601654926),(1858,1116976276981891161),(1859,72846562326920966499369136),(1860,1085494518353567920),(1861,1860030631871332366),(1862,100949106403997718168330257),(1863,100952906816085069752877070),(1864,788217355763310608),(1865,8191142586083341156487),(1866,13691871387),(1867,12987485162342279544849),(1868,8191201148272062488715),(1869,16175194339),(1870,1139547611231781052),(1871,343045836853330732111382971147668770095250),(1872,1139544862250991788),(1873,6899802946929194852494),(1874,9298172445125053251740),(1875,1071953480082636839),(1876,8781442908838773792903),(1877,1071953480082710663),(1878,1004399485672153223),(1879,71939314343690258917744806),(1880,9335115476167445512380),(1881,8265100726655300206736),(1882,29319808829410534100279318),(1883,1067475718978773158),(1884,12987016787981905813536),(1885,1013431425616298014),(1886,71937949248595609076981926),(1887,13577348635934797389872),(1888,299615645646426766220542205984),(1889,180357981719887222760773493933313796167743406845845536),(1890,65289410570967669760229521),(1891,16241639454),(1892,1121528814205984944),(1893,10603946014),(1894,1294366),(1895,279803768724178326555694850080),(1896,8892393620597372297385),(1897,72846193360510996046348500),(1900,1117024664621260968),(1901,794833976715789493584905240608),(1902,9150548930945954291766),(1903,1117024664621293736),(1904,1134975281925840971),(1905,7896134288640320413774),(1907,1071953480082833547),(1908,941344690761965702),(1909,65289927187896921448718471),(1910,626464157735231702525732356240),(1911,72846193360510994770821273),(1912,1071984816164249742),(1913,132507124932784),(1914,255044967790932805512935505942),(1915,6936818041062713122950),(1916,15503966383),(1917,68917073752784360993030304),(1918,12987016787981637378080),(1919,9298194954321929101383),(1920,1008925627905581208),(1921,1094475325906346131),(1922,702614872478982169),(1923,1099011914909589718),(1924,8191178615430451511449),(1925,9003105614086855344295),(1926,8265069165717538734161),(1927,4827778040735130712100415426609286),(1928,1116991675178483832),(1929,9335043396581698453678),(1930,74051171000359422397972512),(1931,711654513434615946),(1932,1067447680156934282),(1933,968375087236792473),(1934,15973753047),(1935,4949509638976513706682269803200668),(1936,76171477315281164759933111),(1937,1139543211641364653),(1938,626472924403031016615015817361),(1939,76473708765689468830515373),(1940,1139541010403442861),(1941,124806650757288),(1942,8412557571359201657000),(1943,68915413320611904489603206),(1944,8412526040113757872262),(1945,5132066189152146416907261819691153),(1946,13872496542763753201720),(1947,15101190319),(1948,69823841841416834479612046),(1949,123615100178952994481725446),(1950,75263602025642968384438417),(1951,8892402596457995296913),(1952,9335174031210079502548),(1953,1094478076094898346),(1954,1094477526137757831),(1955,1116994424494424089),(1956,68916963067816319242567830),(1957,76471531802160003930112030),(1958,8560311685525890449543),(1959,1010189298781429888547734175761),(1960,279800745413397015364444094489),(1961,9298262511619103187123),(1962,8781501455634198216843),(1963,828762948696760467),(1964,76473708765660331235483821),(1965,968375087236792467),(1966,1040432681274720431),(1967,15973671119),(1968,71939461931154746920763562),(1969,1121521114201645228),(1970,1139513522210095258),(1971,75264635254996223537774744),(1972,6752224486891466080280),(1973,19647258430254539801411598),(1974,9003105585495996219539),(1975,846779546028318867),(1976,1026919682631098536),(1977,122609975640142),(1978,139103590678684),(1979,8486430115490425069607),(1980,626472924403076057560434278576),(1981,85765866643483),(1982,1139547611231748280),(1983,1008919573410086987),(1985,963870386016215063),(1986,68917036670121387039621213),(1987,1089970077414260850),(1988,684626314707345437),(1989,1008885483583037465),(1990,564555065922452710034360025104),(1991,1085495067438088337),(1992,279803768724178316658479456278),(1993,11437373169657520111647),(1994,3367548648892260790728930442054176270729756678),(1995,1835104),(1996,11437787536558037327910),(1997,5132063716899029799458981585035414),(1998,215421214094081918771614965786),(1999,8781501455634198249638),(2000,11806425149670160719904),(2001,9335174031210146365609),(2002,138552827142230),(2003,11806208974138932191257),(2004,968367938397724810),(2005,134702725259445),(2006,23878056036510077672480790),(2007,19647110815760756311769105),(2008,16711983320),(2009,100953791849970842697588750),(2010,1080965627274182828),(2011,9187406391946964574286),(2012,1099011913835569335),(2013,1076485117055426698),(2014,3427974836415235819003942357270562),(2015,8744797145060078903469),(2016,8744693534779314937998),(2017,8781442908838773768327),(2018,6457081089160232771719),(2019,14362320982),(2020,16913186902),(2021,747804643539490373091471999016),(2022,8191201148272062488733),(2023,16242098262),(2024,601710797078850408706309669009),(2025,963839046244343894),(2026,76472970648195005167239307),(2027,1121530463808970936),(2028,8892402629996791070865),(2029,1013428677307007121),(2030,1094498968627724434),(2031,1035927981732978822),(2032,1071953480082833423),(2034,117570471175457090184601610),(2036,626470506440711303673425535133),(2037,1010195645752699359689353789506),(2038,1860004240370647054),(2039,10588867983211292459033),(2040,9150404794861318774800),(2041,616566986126428281817613803696),(2042,66498926925102680015872140),(2043,8412728729588269785233),(2044,1139547611231649980),(2045,76473745654672369569570992),(2046,299615645461932311582263738393),(2047,2765595970886556966992688339631378824425906208),(2048,72846562308902719162286256),(2050,9335137999114659856584),(2051,122406174417886809864421391),(2052,1139544311153205436),(2053,7896026205551489368087),(2054,76472970819354883301900448),(2055,1292559484488859662),(2057,62870636653085369849487502),(2058,139104060121269),(2059,792356585258722879859044245536),(2060,64684283546847403920375894),(2061,76473745663674069051441309),(2062,103916131229862),(2064,931043344219167655751412285492),(2065,8892402627246401388689),(2066,500937685993909801965683738732813122666528),(2067,8892380107599735521449),(2069,16913465464),(2070,1024090),(2071,125),(2074,6715317470896962609180),(2075,8276094665860160089353457924046865),(2077,2064626),(2078,26296202859679909463449626),(2079,230284353616495751679690620950),(2080,138551015956659),(2081,1135009922784092310),(2082,309521583258879161472656015392),(2083,65288783413194361027068039),(2084,53339451898466473756697213432303329294),(2085,766338322517847296614438874161603742754959523008118775825),(2086,2064508),(2087,252),(2088,160950340765492773027376709649),(2090,1280648894733702414715482391564296838933910298601080502880057453568034),(2091,65288783422201560281809041),(2092,8781438401939000901767),(2093,1121528813870096557),(2094,1071952929924194439),(2095,11142045110595588571147),(2097,41377150457383478131254385018067484694),(2098,8781582520427289559175),(2099,19647258389713345988182033),(2100,5756032719373581115408),(2101,846779546229653676),(2102,5801155427461321985286155127750687),(2103,9187550532425552830630),(2104,8782835505935229478751349927837727),(2105,139104932954300),(2106,106394622148047674742071328),(2107,138550679789622),(2108,26296534923593984359268377),(2109,75264635291046463315312792),(2110,9187564047073329619089),(2111,8781492448434943303822),(2112,97024192955704498260287568),(2113,6715326495140123959319),(2114,16912678936),(2115,10551893420373096783894),(2117,1139547606533627995),(2118,1139547609419391129),(2119,76473745663671871638831260),(2120,819705165799219223),(2121,57224450240114855486073279438256155868195505536589825364501036268783698968607),(2122,6789226075723257692294),(2123,1982554),(2124,16617053857906804222961999335368351754),(2125,136904835883177),(2126,1753174),(2127,5132066197314424998788351638470809),(2128,16241090624),(2129,14966972502),(2130,1744450650320982378149293051691014),(2131,1551071831740529304317034368957762386749276952300805087264),(2132,133051376689180),(2133,12706380444868665498000134056123676870819226249454302595129376),(2134,76473745663667471444754604),(2135,68915413320611903885770907),(2136,1982555),(2137,76473745596093685220835419),(2138,4739077151358337520968251493794736331573919758),(2139,185588786799242954057092060020187831961481044967022620),(2140,299610809315886946104511815709),(2141,5131994357496891653403386308845600),(2142,16241213531),(2143,1139540460647669941),(2144,289712426013869455805281026054),(2145,10469728284),(2146,68915671624574030218207382),(2147,23112626382789949165547211241410802033414046482463),(2148,189338727073113678922299951084985831374721568779984928),(2149,554664543110342611077621334169),(2151,133054732132430),(2153,1687630),(2154,745536),(2155,64),(2156,1085498363892015185),(2157,133050571382800),(2158,7140004939521645462168960393478176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffc0f285cb096d 0x184441588211506 0x121c4c2887f09b2 0x5d45cf448790ce) (w 0x23b4474890310e6 0x18142c98e2b090e 0x275c078417590ce 0x14b423185c1090f)) (q (w 0x12e43098423092a 0x7c402882b096e 0x14b60df873709b2 0x178a387c8051d1d) (w 0x107418083bd0776 0xeee3f3877107ae 0x259426c83210e1e 0x2564484887b12aa))) (q (q (w 0x2a6a296c7370a5a 0x13642f1c0d91506 0x14b6296898510fe 0x2e7c26c87e701b1) (w 0x23a448188f310e6 0x164c0ba852d11da 0x91c71581b10c0a 0x14b643383db040e)) (q (w 0x274426c9081173d 0x260c4d58953110a 0x81c02f852d0c02 0x5c43385b30a22) (w 0x14b67bf89ea80bf 0x1f7202fc05f1f2d 0x1dc47ca45938f22 0x20ac094812d071e)))) (q (q (q (w 0xe3e26b86111f22 0x1d440f286951649 0x10741c785cf036a 0x327476d83ad0762) (w 0x6d619184d70136 0x3dca1c7cd131e51 0x19345f1470fa19e 0x300c28e85731a6e)) (q (w 0x3dd48478ff90862 0x3edc20586f50e36 0x8f43878b2302e2 0x3ec79e470f8b4a) (w 0xfb40d78f710276 0x42347998b2b07d6 0xe3c3a840fb8b4a 0x2c8c33188190b9e))) (q (q (w 0x169464e83ab1572 0x277c3988a14871f 0x1b3427e85f48ef3 0x1a6c19e86ff0f23) (w 0x205e3ab8f231a6e 0x205c3bc838f21ad 0x3e1207dcf7501f6 0x1afc30886631ad6)) (q (w 0x1f8c3f28b691596 0xe3e26b8323083a 0x21d67b890af07e5 0x19f450e838f1c9d) (w 0x42b443a83cf1572 0x3ec1fa840b1e66 0x16947ba908d0e1e 0x8dc11e82070c0a))))) (q (q (q (q (w 0x205e20588168e1f 0x107a387c70f1f2d 0x134c7f545938b26 0x2954308860f1e76) (w 0x1f945168acb03ca 0x17743fa49418fba 0x6d446f49538bc2 0xed44d38a031266)) (q (w 0x28b438641b5993a 0x255446189651bc6 0x26c26b8323036a 0x18440b7860e836b) (w 0xc7418f841b14aa 0x28b42c987dd1042 0x287c0f285d5076a 0x349c4ef892b13f6))) (q (q (w 0x26c46d89611346 0x3c8c2a3879082df 0x1e463ab8d370d36 0x1e424d1d0c3119d) (w 0x35544f14791867a 0xfbc6f081ae943b 0xfe420d4a8785ae 0x378a54dc9410ec2)) (q (w 0x18cc4eb871114a6 0x1d6c54d4a538c6a 0x267439889a09537 0xc143e58aaa95b3) (w 0x2cbe127824d1607 0x1d3c26a858d1e29 0x2a6c3b385cf12a6 0x14c5298b2f15b2)))) (q (q (q (w 0x306c094812d150e 0xc7418f906b0696 0x268c50e83b50b26 0x369c3c888670136) (w 0x3b3443381b502de 0x1a344ee416fa1ae 0x392c6298eb90b86 0x1ffc5b48acb03ca)) (q (w 0x1f743f187e5145a 0x26c191841d171a 0x170e2698a6e836b 0xdc4298831d09aa) (w 0x106c20e86110c1e 0x1e3c3ee88210376 0x378c1518793145a 0x278c78885d50326))) (q (q (w 0x269c501893311be 0x162458c468d8136 0x3f94308860f09a6 0x22fc467819b0b8a) (w 0x2a1e52a88c911a6 0x26743b389531281 0x294c6f1818f1236 0x2954076812d150e)) (q (w 0x28b456581e503ce 0xed420d87dd0fca 0x14c418e85c29283 0x2954308860f06e2) (w 0x20840dd841b083a 0x1e4c516878f0fba 0x17546f181930546 0x253c4aa88c31ace)))))) (q (q (q (q (q (w 0x1a344a089591212 0x101c86b8ecd0136 0x219c0b783f50816 0x1c3c8698f9702df) (w 0x5c02f823d046e 0x5e288820710ce 0x346c08c9047053d 0x51c1d382b50b4a)) (q (w 0x26e202fc3cb1572 0x3d4c49e88930d7e 0x2134796840900be 0xe9c33182fd056a) (w 0x91c71588ef0e3e 0x16940a38ab90642 0x260444186011e36 0x144410389ab135e))) (q (q (w 0x5c1e58b630b66 0x8c430241bb90ce 0x23347e980d486e3 0x221426c832106e2) (w 0x81c4e1898313a6 0x1c7c02f8f5281ab 0x180478d85a5048e 0xf2c2d9851101aa)) (q (w 0x3560dd8867002e 0xe9c2ea82791661 0x91c46681ef1382 0x1364046832106e2) (w 0x81c4e18983110a 0x24f434245318796 0x148c2b98ab10ca2 0xe9c15a805f081a)))) (q (q (q (w 0x51c55c824706b6 0x14c43008f1b0b4a 0x144443381bb01aa 0xf2c5b18b650b66) (w 0x8dc865405f802e 0x148c2b940d580be 0xa7c68d81bb8ca2 0xad46438185007e)) (q (w 0x2ae41ad871f074e 0x35478d85a5028e 0xf2c5b2805f047a 0x379c1d3405f802e) (w 0x7bc5528f9b1056 0x274c1b8824703da 0x136404683211f8e 0x270c4e38017110a))) (q (q (w 0x26ac02f89d11306 0x3562d988670a22 0x18120f7c76712a5 0x35628880d5046e) (w 0xdc61d590411e35 0x3dac13c8bf72075 0x51c1b8859307ea 0xc121b8c6011c56)) (q (w 0x2fdc3da82c504f2 0x2262298c35b1e86 0xc844a445c38e4e 0x392443383710ca3) (w 0xd6c78d43718c02 0x164c39683ab1376 0x220c7b988ef0642 0x1a3643386011c56))))) (q (q (q (q (w 0x118c24a85d11029 0x12e425b86110c26 0x136453388051056 0x27c444b890313c6) (w 0x6fa24ac9a71406 0xbf4415861109b2 0x3c6a17ec5930756 0x51c1ad85310756)) (q (w 0xc8486d88868ba3 0x38ac34685d105fa 0x116a17ec8670c02 0x10c408c80351982) (w 0x18c45d487050ae6 0x51c78d83a706a2 0x311434d89468233 0xeac1e383c30b26))) (q (q (w 0x173c3a8874f0232 0x38ac0a385d105fa 0x219c2068b1b0c02 0xbf619083ba8233) (w 0x36641580d90c21 0x23cc43984d905fa 0xf6c08c88e311ee 0x1cdc0d886011c56)) (q (w 0x466433840d0d1a 0x46447a81cf13a9 0xdc4206868d092a 0x17c00b820702c6) (w 0x3543008e2b048e 0x17e2d988670a22 0x7944c9818b1a5d 0x4664158a830e5a)))) (q (q (q (w 0x42820e7cf292189 0x173c3a881cf06b6 0x265c56181190c22 0x23b44c284d91c72) (w 0x262c4c3898110fe 0x81c1238e2b00be 0x1804433851107b6 0x17e00b80d5028e)) (q (w 0x24a43ee818b1fd9 0xfd41d583c30836 0x40ec1ad85d11e36 0x18046618e490136) (w 0xb8c6088ba48233 0x3d0c3a8874d010e 0x43140bc840b0ba2 0x26ec1ad8f1b039e))) (q (q (w 0x81c7b988ef0e5a 0x3dd40a3860110ce 0x102c8624179847a 0x37f40a3835b0ba2) (w 0xbf67ba809b039f 0x1e443bc437190ce 0x43141d5840b193a 0x3dd40a3835b1e36)) (q (w 0x125679690c48777 0x23d447983bb18a9 0x81c08c817906e2 0x35430088670a22) (w 0x435c02f823d002e 0x17e3998974802f 0x2a5c4ea40d58e6a 0x1cd439489e482f3))))))) (q (q (q (q (q (q (w 0x5c519437195ae 0xeee393896c802f 0x221a288c3f520cd 0x200c71945b38e6a) (w 0x318c505468d8502 0x3eba382ca15142e 0x1c3e4f18887076a 0x23d42c09049173d)) (q (w 0x1cce715890310e6 0x200e2c083b51039 0x261240ac0f71091 0x1fd240ec9690e6a) (w 0xa9c3e948e38af6 0x107c18183f907fa 0x1f4e3dd87e5083a 0x278247bcb632035))) (q (q (w 0x26c714493d8e6a 0x264e2bc8d2c9293 0x26ee2c083212095 0x254c08f8a610c1d) (w 0xef413c8769074e 0xc0c1fc83fd0756 0x1621dec41d083e 0x36dc40387f30842)) (q (w 0xabc36548079b66 0x294e1d583a69387 0x3d147ee8b2b04b5 0x238c81b4a6186b6) (w 0x1da43eb84df09c6 0x27044eb899d05c2 0x28b43ee841d1042 0x406c4ff48e38436)))) (q (q (q (w 0x1c9c39687d7140e 0xdbc1fa8b6311c6 0x93415382dd0756 0xc0c18083d7083a) (w 0x1e5c51687b90fba 0x22419081b10436 0x2704098895491c7 0x9743938402950f)) (q (w 0xfd42c9836f0782 0x259a1e0c3db0436 0x2e3439382c51b8a 0x36d43ea87d90782) (w 0x4c40978909129e 0xf060c581b10436 0x273c201c40d11ed 0xf04393872d13a6))) (q (q (w 0x2a1c0f283210e16 0x58c1ed88e303ce 0x359a1e0c0890436 0x164c20489190262) (w 0xf041d583cd079e 0xc8404488e303ce 0x22521e0c3db0436 0x1c9c396889911ee)) (q (w 0xf040df47d5910e 0x10342e143c190ce 0x298484b45c3910e 0x37923ecc3cb16ca) (w 0x225604483210436 0xfd453090b10fb1 0x1f661e58b65112a 0x1f642e183cb0fa9))))) (q (q (q (q (w 0x1c3a1e0c8670782 0x170e10d8955150e 0x16fe51285810b7d 0x4c45af838d216d) (w 0x365c04483210436 0x7742df840d0b26 0xc840d883db0436 0x164a1c6c7270112)) (q (w 0xe344e987bd081a 0x86c19080890e4e 0x30aa1c6c5c301ae 0x16041a0873f0e72) (w 0x1d5c4f1907513ca 0x224533882b03ba 0x1d5c1b943418436 0x26ea1b9c21b03ba))) (q (q (w 0x24e4127862f133e 0x10245c684951e22 0x3ebc2c9811f07ea 0xdcc1d583c70786) (w 0x224190821b0682 0x2d945308dfc8683 0xd0420685930756 0x224190838d0436)) (q (w 0x2d94530434190ce 0x10344e785930756 0xd044e08fa50e5a 0xe3410d83210112) (w 0xd061e081bf10ce 0x1f744618a2d1bc5 0x86c7d783d70262 0xbdc4f243738112)))) (q (q (q (w 0xbde10d88cf150e 0x254c3f9857b0c1d 0x1da413184df09c6 0xfe41fe83b105c2) (w 0x7c8338faf1056 0x25545438d4d071b 0x275c48d899d119e 0xf0604483210436)) (q (w 0x145c21584430ab1 0x1ebc3f480030f3e 0x37840d78053059a 0xc0416282dd07de) (w 0x9fc39887b9084a 0x1e5c409824d0502 0xec41d6906716be 0x7740988d4d003e))) (q (q (w 0x22419083db0436 0x1f4c3cc8de28007 0x256448488c3003f 0x1444001427f8436) (w 0xf041b9827f0262 0x219c0b183210112 0x6fc38583410436 0x4c41c64003a146)) (q (w 0x232c4a88d4d0642 0x244c4d88e2b1106 0x86c0ee89ab1332 0x230c2ea893a84ff) (w 0x304c3b48f4e871b 0x24cc46f83fd05c2 0xeb483389a71406 0x4c483683b50762)))))) (q (q (q (q (q (w 0x224190821b06e6 0x23342ea807a85c3 0x266c4e2891713a2 0x21c203dc21b05c2) (w 0x1ec44288972172 0x9fc00185c3071a 0xe1a0821b10ce 0x1ddc27182ad0079)) (q (w 0x4bc3af80cb0192 0x164c0c681b3031e 0x1e641fa81e503ce 0x233c3e988950efe) (w 0x58c4eb891b133a 0x224190838b0436 0xf61e5870b10ce 0x24bc46e89ff003d))) (q (q (w 0x22541fa8a610e5a 0xc841c58163007a 0x1c2c10d88670112 0x233201ec3cb16ca) (w 0x271448b89c1003e 0xe2c0b1870b007a 0x86c43380890642 0x1ee43ee83bc803f)) (q (w 0x254c6a18797145a 0x41d42c08a5b09c6 0x246c4ce88cf13c6 0x224190821b13ae) (w 0x4324863403d90ce 0x23744dd835b11c2 0x232446988bf11be 0x1ee433872d0436)))) (q (q (q (w 0x160450189330fa5 0x17546f1860f0f32 0xe2c0b1803d00f6 0x224533882b0642) (w 0xf5a01ec21b10ce 0x137c3ee87f31766 0x1844516858d0b12 0x23342ea8de30c1e)) (q (w 0x271448b89c113a2 0x20ac00f803d1336 0x219c190808914ce 0x37347dc401f8436) (w 0x6fa01ec6f51646 0xd040018605003e 0x3ca47b8400383ba 0x344c435401f87d6))) (q (q (w 0x15a03dcb1b003e 0x1f9c3b8841d07fe 0x1ec413b86451076 0x2bd47c940c99062) (w 0x4be10d8a8f0197 0x2c1462c80f51c79 0x183c41588211506 0x6ce81689e481eb)) (q (w 0x4bc1d58b23212d 0x23c07a85790366 0x6c448d899d012a 0x2554140821b07b6) (w 0x34dc84f427f90ce 0x278437a8e9d167a 0x277c4ee862b0e56 0x6cc206863f04fe))))) (q (q (q (q (w 0x3f042688eda84ff 0x3a741d58ea1151e 0x1cac4f088f70dea 0x277410d86b50646) (w 0x31fc7e08f2a855b 0xab44ef84f71a06 0x423413f89db1ada 0x3d42bc81b3081a)) (q (w 0x1d5c0438095011e 0x6c41ed821b10ce 0x9fe4aa899d1236 0x12641f5840d13c9) (w 0xe6416284170696 0x275c5af83051f26 0x1e4c434899d1236 0x1e5c3dc87950ed6))) (q (q (w 0x183c2bd857f0c22 0x86c6a68a2d1042 0xeb46b787f4855b 0x2a3c26e8abf0602) (w 0x2d52170c21b0646 0x3094390831b0756 0x276c17089df0cde 0x1344156827b0502)) (q (w 0x18442bc857f0af6 0x1ee43ee88210c1e 0x9fc6a68797145a 0x275c385821b10ce) (w 0x2a1c4aa899d1236 0xe640798f9484ff 0x2a0c3e8841d18b2 0xc8c10d87e70ee2)))) (q (q (q (w 0xab609783b1075a 0x182439086630d7d 0x67c7ce42e18af2 0x125c24387230e7e) (w 0x155c52d8529087e 0x20ac42682e11c7a 0x4bc1d582ad1026 0x246c4eb821b0646)) (q (w 0x15a1a0c281133a 0x1f743368a5104ba 0x15e41f841d0192 0x36dc1d6834d1759) (w 0x177c3d9876700ae 0x1c8c39285db0e7e 0x3fe403d40578502 0x103484680c98ea2))) (q (q (w 0x15e42bf805713ca 0x246c4eb870b07b6 0x9762e78955133a 0x1e2c0798c4d1025) (w 0x3221a6c86d0aae 0x279420683739a1e 0x9741a6843f00ae 0x23c1a089df20fa)) (q (w 0xf6c10d8757012a 0x246c4eb81b10e16 0x255414085cf133a 0x1b6c348827680af) (w 0x198c6d986450f4a 0xe641828f8f075a 0x20dc3dc89df1f26 0x1e5c18d83230ed6)))))))) (q (q (q (q (q (q (q (w 0x15c6a68b5f0f2a 0x246c4eb821b0502 0x1034064405792aa 0x15e40d9908d1ada) (w 0x1fc68640c993b6 0x1ec1a18d6d04bb 0x3fe43a884d11f82 0x6cc2068d0f1772)) (q (w 0x276410d80870192 0x219c19186b513b6 0x1cfc1d690b480f7 0x2afc5aa879704f6) (w 0xc8c03d8d4d16be 0x275c0d883db0436 0x15c2e789551236 0x9740ed407b90ce))) (q (q (w 0x10141e681170e42 0x19bc612833d1e56 0x277c27b907d1a06 0x173c02b89db00f6) (w 0x1d5c4ec8a8704fe 0x1fac322405790ce 0xab4415883b0c22 0x27fa03dc2810436)) (q (w 0x2692064ca070806 0x24ba12ec9a90806 0x1ea13fc9370806 0x15fc2bd87210cc6) (w 0xab4415860f0af2 0x1cb4064825d04fe 0x4bc1d587270e62 0x2546cb821b0502)))) (q (q (q (w 0xab442682e080f7 0x32412e827f1602 0xeac39685bd0b8a 0xc8c10d8281025e) (w 0x3fe46d4425d8ba6 0x174c12e8d9512ce 0x1ee04a807b0b9e 0xeac4b188f712cd)) (q (w 0x1c9c396828107ea 0x1ec5af8abf16aa 0x1ee84883230436 0x24e212ec33d2025) (w 0x13dc83e825d20c6 0x9fe3ab8a212076 0xab620688f7142d 0x31640c590b307dd))) (q (q (w 0xf3c7c987cf0f32 0x3ec484682ad0756 0xab6206872d0e62 0x9fc15685790b91) (w 0x24e213fc21b0e4e 0x41f412e871f0df2 0x288481d83ab09ee 0x15e43b582ad1f26)) (q (w 0x16f462c8b010f2a 0xa0413f85d30b8a 0x9fe043821b0eae 0x259a156cc5f1b51) (w 0xab42e785d31a1e 0x9746b382ad879a 0x9fc4b084f720fa 0x1ec10d8757010e))))) (q (q (q (q (w 0xeac064846484ff 0xc7418f825106ce 0xa045af83991f26 0x1e5441b876b0e16) (w 0x1cc4396895f03ce 0x1ec10d827f0e4e 0x198c35d407ba122 0xeac38d8695151e)) (q (w 0x285c47b86f51d3a 0x40fa13fc40d0646 0x15e4170c5c90b8a 0x1cb450d827f0683) (w 0x219c10d87270e62 0x1a6c50a427f9b2e 0x3a741e7801f10d6 0x2c6c8468a1711ee))) (q (q (w 0x286c1a0834d881a 0x86c39387310e5a 0x9741568f2a8683 0x257427b907d1a06) (w 0x21c13f834112c2 0x15c03d821b0eae 0x3243eb407b90ce 0xeb41d8824d05ba)) (q (w 0x2d7c55f83010756 0x6c41ed8323151e 0x28b43ee87970f72 0x38f2064c21b03ce) (w 0xd342bc85c90b7a 0x1c9c43380c91436 0x1e5457f872d0e62 0x1cc44af821b03ce)))) (q (q (q (w 0x15c848805700f6 0x2dec20e4057a13a 0x1ee43ee839905fe 0x1e543cb8a2d0ed6) (w 0x107470587dc80f7 0x634803826307fa 0xec403d8c590316 0x4c410d812f075a)) (q (w 0x16ac84740c98646 0x118c221427f9646 0x278428c8d071602 0x98c3fe900704fe) (w 0x10041fe89e50ed2 0x10741d583ad07ea 0x28b457f87dd151e 0x25410d8c590f2a))) (q (q (w 0x267448d89d70262 0x6ca156c323119e 0x10743f18b69204a 0xeac1d6826307fa) (w 0x233c48d89d70436 0x24a485584e085bb 0xfcc1b283f905ca 0xe541a58e4707da)) (q (w 0xb7454787dd15e2 0x2541ed821b0da6 0xc8c4ec8131011e 0x62c4eb80c904f6) (w 0x246c467818d200e 0x429a16ec867133a 0x425a1a0c5791e66 0xa0413d82ad05ba)))))) (q (q (q (q (q (w 0x246c4ce88cf0192 0x6e2064c86713ae 0x384803807701d6 0xeb420b831b1b6e) (w 0x21c7c9807b0732 0x1dac3c9878f0262 0x1de10d8c590f2a 0x340c4f2827f0c51)) (q (w 0x276c1d583f50802 0x1e34140841f083a 0x316451687dd00ee 0x275c10d88670eae) (w 0x1de467899d1236 0x424c03dcf6510e9 0x86c0ee88170682 0x6e63ab907d13b2))) (q (q (w 0x41f403b818b0366 0x1d5c06489df09ee 0x9fc50b4077802e 0x10741d583f5209a) (w 0x1cc439687dd151e 0x86c62c8a2d0e4e 0x64c86140c98646 0x9ee43380c90367)) (q (w 0x4134855903f0b91 0x1c9c3b583990696 0x4c410d8c590f2a 0x42f20d9c1b3055b) (w 0x10741d583f504fe 0x1cc43ee8a1b083e 0x86c62c8a2d0e4e 0x1c0439388e085bb)))) (q (q (q (w 0x3f0479583cd1fae 0x13dc83e8d0318fe 0xb740c98d2711ae 0x9ec0d9878d0502) (w 0x219c00b875700ee 0xb3203bcda7010e 0x27840d7872b00a6 0x9fc6f083ef0f5e)) (q (w 0xfd41fe82c50f3e 0xbdc1d583ad0762 0xc8c5478abf0602 0x275c1ed821b03ba) (w 0x41520d9c8cf1236 0x18442008c1d0afe 0x39fc17b89e50c1e 0x20843ee879310d2))) (q (q (w 0x275c10d8d4d145a 0x343a13dc8cf1236 0xd04857860f0b9e 0x41f413d81b9102e) (w 0x1d5c4ec81b313be 0x1ee4385886703ba 0x28b441087dd0f2e 0x35343ca8aff084a)) (q (w 0x3220d9c21b0262 0xc041fa82c5151a 0x1ee40988323157e 0x32610d8d4d0f2e) (w 0xe64162818b068d 0x4c44338305055a 0x1e5c3dc87950ed6 0x1c120dcc21b1a9a))))) (q (q (q (q (w 0x23640c982dd0636 0x41347ba81b90502 0x1c9c398872d0192 0x15c03b88670366) (w 0x42746d38003002e 0x14a436c819e80af 0x38f43898c59072a 0x204c4318a2d15e2)) (q (w 0x4bc54790710fba 0xed42c081310436 0x32639f904480ef 0x14a4395819f2079) (w 0x41ac71e89dd0696 0x3244f2840d197a 0x1dc4ef84f704ba 0x16041da80f50b9e))) (q (q (w 0x219c48d899d13c6 0x1de0d883db0436 0xb8407ac5811aa9 0x21c04a808f00ee) (w 0x1de098821b10ce 0x1b5424b836d100d 0x2d5438984690a52 0x38f43078a5b1836)) (q (w 0x278c2c083b50e2a 0x291409889d71236 0x28b4410879515fe 0x38f2097c21b1a9a) (w 0x1cc450c858114fe 0x28b457f8821025e 0x219c03b8d4d0f2a 0xc00b8da70436)))) (q (q (q (w 0x35c43eb407780ae 0x1de03b909c825f 0x7744338fff19e1 0x15c03b909d0436) (w 0x15e0ee86050006 0x40ec7a2825519f5 0x96c7ee40778352 0x6ce1ad8f45033f)) (q (w 0x1e402382af01b5 0x6cc20284091e56 0xd6c67d8a611fba 0xf2c043903b16ca) (w 0xf2c5b280768373 0x86c8208a8880ef 0x219c0dc80770796 0x103447b8dfc80ef))) (q (q (w 0x28e203bc3cb00ee 0x29841d283f5023e 0x33b20dcc21b06b6 0xc6c08f80e109a2) (w 0x9761ad81b9074a 0x6bc05080632076 0x2d9410d81dd0316 0x1c7213dce7f0796)) (q (w 0x24a43158fab0c9e 0x40ec1ad8cfb1fba 0x1dc1e58b6504f6 0x1de00b800300ae) (w 0x102c13dc2d307dd 0x1dc01e8dfc855b 0xf602b83cb16ca 0x50c05382991cd1))))))) (q (q (q (q (q (q (w 0x3f7412d862b007e 0x37f40d381a906b6 0xf1c09c8e9e80ef 0x18dc2048f2b218a) (w 0x34741ad870907da 0xb7603e81d6814f 0x29e03b80a72075 0x29c206851507d9)) (q (w 0x1c0d7407780ee 0x11c06d40a7800a 0x6e4203831b1faa 0x9720dcc35b14c2) (w 0x39fc81d825d8436 0x3843b787e485c3 0x3cac1fa82eb0836 0x3861d58f211e86))) (q (q (w 0x6bc050806304b9 0x9760c581dd16ca 0x284037806301c1 0x106c547888a81c3) (w 0x13dc308882b0fce 0x28b464c42f789a2 0x324c04386a103ca 0x10d424882f7098e)) (q (w 0x3ee432b864f155a 0x4e468c810917ca 0xf0c79080e1035e 0x40ec12e83ab078e) (w 0x86c43387571cfe 0x3860ee80a70316 0x28403181b91bf9 0x62c0ee8b65035e)))) (q (q (q (w 0x3ce20dcc0e11eea 0x3064275849f010e 0x4242fa853117ca 0x6bc3a881391a32) (w 0x3c7c7ea8f290df6 0x29c10d886706b6 0xf0c857840b0756 0x37f40ee83c71eea)) (q (w 0xf403b80e10372 0x38600b800300ae 0x1d5c416812b1591 0x15141bd412b96ca) (w 0x322c0dcc18702fe 0x383212ec03f0286 0x1844693882b0646 0xb8426384d109ee))) (q (q (w 0xb1403280730cae 0x3f741f982790c56 0x2d9473f835b19f6 0x86c12e812b0142) (w 0x24a2095d03b03ba 0x219c09583c32082 0xc02b803d00ee 0x3dc2095c0e1002e)) (q (w 0xfcc7b2862b051e 0xab41ad8cfb1fba 0xb860d987fa855b 0xbde0068f2d1ec9) (w 0x97417082ad1bf9 0x97603b8f7516ca 0x2c44156c86b10e9 0x3dd412e83c70786))))) (q (q (q (q (w 0xf403b80e10256 0x15c00181dd002e 0x9ea001c1dd0c0a 0x1cec42d403d8812) (w 0x3e3202bc4170e7e 0xa7203bc009001e 0x1812070c4070816 0x28cc0ee80030962)) (q (w 0x4ae714896a8007 0x3cac0068d030ff1 0x9763ab8009001e 0x9ee48e87351219) (w 0x17cc6638d0d1d89 0x104413981131bb6 0x104416e429d80fa 0xb8633e872085bb))) (q (q (w 0x38821a0c11702fd 0x7521a3c4110be6 0x42520eac117081e 0xacc1d3434d84b2) (w 0xe364bf841e86cf 0x434a1d6c07901b5 0xf0600183bd8bfe 0xeac1ffcb231bf9)) (q (w 0x100e2d2809b0b26 0x277c1e7867d1571 0x103420581b5055a 0x2794846840307ea) (w 0x16947d8821b03ba 0x135c2f18818836b 0x1f5a201c09b0436 0x1eec16d87991bc6)))) (q (q (q (w 0x19f437c83031272 0x281c510903b0502 0x259c1d88b45126e 0x1c7c331840307fe) (w 0x164c1d5836f1572 0x16941ed821b07ea 0xa0409a43b18136 0x1d7c3fe8783088a)) (q (w 0x12ec23184210ece 0x17142e5801d17fe 0x794181819b0332 0x93c5168a510ffe) (w 0x10745c68abf0fba 0x58c81781b50762 0x219c04d854f0436 0xa042308444826b))) (q (q (w 0x17418284bb096e 0xfbc5e387fd058a 0x153c1fa84011936 0x267448d89d707b6) (w 0x16c5e341b58316 0x2adc14e8e6c8763 0x349c8468d6d1ee2 0x3ec443c8a21141a)) (q (w 0x2d14846825c853b 0x1b343678d9d0cfa 0xc6c14e8fb10eae 0x253c852425d8316) (w 0x93400e825d0502 0xfbc1f682c5060a 0x47c2d2854f02c6 0x19f41b9425d8316)))))) (q (q (q (q (q (w 0x3b8425b429d968a 0x1b3c1e784d106e6 0xa763ab829d1572 0x100e6048d371acd) (w 0x794094812d0369 0x16941ff41b583ce 0xdcc7fd8cc687ff 0x16947d8875701f6)) (q (w 0x102c85780e081f7 0xffc1e780fb081a 0x221c81689e5211a 0x3ec410d81dd13be) (w 0xc84191831b0b4a 0x219c00183c1026a 0xe4c5bc830481f7 0x1e543cb876b0f72))) (q (q (w 0x1cc43938a1a86e7 0x173c38280d28857 0x86c1b98281053a 0x219c04d85a51f62) (w 0x100a069c79715a2 0x3dc214ec9630dea 0xfbc1ff908b079e 0xa7406981e50316)) (q (w 0xfd420b842b211a 0x26c2d28fb10436 0x1c9c43383230636 0x972069c72d0e62) (w 0x6642e280e1188e 0x79c0f2818b0336 0x1f945168a511596 0xeac1e7841b0fba)))) (q (q (q (w 0x2854069842b07fe 0xc8c07d87270e62 0x3ec410d8017026a 0xf0404d80030b4a) (w 0x6ec14f40d390ce 0xad4013835b0a96 0x2ae438f81870306 0xf2c1d383a516ca)) (q (w 0x5c2d280d3028e 0x1e42069ca1d0006 0x79207dc7571fd2 0x2e3451681b10762) (w 0x1f74094812d1282 0x164c20f8b5507ea 0x267404d83db0436 0x1ffc0da4135876a))) (q (q (w 0x20ac41087711506 0x16243f984d30c22 0x1cfc02b8db70b1a 0x275c04d821b07f6) (w 0x4d418f899d1236 0x408c8028cc880af 0x417c3c541b58eae 0xdcc3e681e50f72)) (q (w 0x4b409483db1556 0x37f20ddc3b51836 0xa044ed81b502b6 0x6c43eb83690376) (w 0xfd402b89e502de 0x26c1ed821b03ba 0x267448d89d713b2 0x277c1908887063a))))) (q (q (q (q (w 0x4d418d831f0646 0x1c2c43383bd12aa 0x1c5202bc00301a6 0x1fdc33187a30b12) (w 0x111426989db0cbe 0x12dc13c8281087a 0x16c02e83050976 0x2954076812d0f16)) (q (w 0x291456581e503ce 0x1f945168a510ffe 0x106c0d887dd0fc2 0x25541da80571282) (w 0x1d5c4eb891b133a 0x26c1ed854f0436 0x219c00180d3077a 0x164c1da8d9680af))) (q (q (w 0xfd4433809b0436 0x36486c8710826b 0x1d5c3ca8a83148a 0x22440d8816e8377) (w 0xf6c31a83750fae 0x56c0da8a0a82df 0x17fc0ba87571de6 0x2c0c14089a31bfa)) (q (w 0xfbc1f682c50696 0x378c0f2818b0b8a 0x774215816f0376 0xfd404d870b0436) (w 0x1c9c3988a150642 0xc8c18e831f082e 0xef402b81350636 0x4d606988670006)))) (q (q (q (w 0x4d40adc251165d 0xc06983bd0136 0x4d602b8d9710ce 0x10341278a072131) (w 0x28b40f38593171a 0x5be10d841b0fba 0x1ff41668b930889 0x66c6da87670f62)) (q (w 0xc740ad84210332 0x12ec2c4842102de 0x17142e5812d0c1e 0x79c52a84d30336) (w 0x1ffc56580d903ca 0x1f943f38a2d14a2 0x106c39387310fba 0xf6c10d83b51282))) (q (q (w 0x15c09a8d970136 0xc06983bd0a9e 0x17446fe405790ce 0x431209ac86701a7) (w 0x40ec0adc40906b6 0x73c0a385ff0232 0x15c04d89d9026a 0x86c4338003077a)) (q (w 0x28240ad8a22826b 0x4660a385ff0232 0x34c08c840d05f9 0x15c09a87270e5a) (w 0x86c43383bd0136 0xd4c78d40038006 0xc51940578786 0x34e3ab8b4a8007))))))))) (q (q (q (q (q (q (q (q (w 0x23ca001c0031f2d 0x4d64d681198c06 0x56e11384010e79 0xe320b7c7571c21) (w 0x314c4ef4175844e 0x39e434a909f0d36 0x1c6a0ccc6f51d3a 0x1a7c7e08d0d0d82)) (q (w 0x1bd474e8e79213e 0x37f40cdcea31636 0x6d60468887010e 0x173c2ab84b30c19) (w 0x1f3c0eb88111596 0x47c70d839500ca 0xfb41f781fb0696 0xe3411388cf034a))) (q (q (w 0x6d44f18581076a 0x5c43388f31382 0x21c00181350232 0x1ffc34984b6836b) (w 0x277c42284d716da 0x198c1af8d370332 0x302438d801f10d6 0x1a542548d0d211a)) (q (w 0x37f437a8e9d1ff2 0xb5a0cccb1b13ba 0x47c55b81bb986e 0x1dac38983950dde) (w 0xb1418087b7148a 0x6941f683ef0696 0x89c11788cf110e 0x278c2c083b5071a)))) (q (q (q (w 0x6d447989c10332 0xc433813512aa 0x89c11788708333 0xeac0cd810b036b) (w 0x34dc6ce81a504fe 0x5c7518e79213e 0x173c74e86f50c06 0x367484f410b9ff2)) (q (w 0x3a7408581f707da 0x66476590b10217 0xed40ba419b8006 0x272c50c88d90b02) (w 0x73e0d2873102eb 0x1f3c06e8acb1aa1 0x22441ca816b0b9e 0xed403281d103ae))) (q (q (w 0x20bc0ba808d0b02 0x1cc486989cb1432 0x21c0fd811f027a 0x6ec448416b8c06) (w 0x1bbc117811f156e 0xed4389838d072a 0x1cc44e58a190b02 0xc043db8a450ed6)) (q (w 0x37641a582c502d6 0x3b2c0e783ed07de 0xc00b88670332 0x365c0cc90b10336) (w 0x5ae8278a330332 0x37f20bac1390fb5 0xa6412d410b8216 0x6ac7ee81998c56))))) (q (q (q (q (w 0xd6c5fb83ed1656 0x3b340cdc13f1bfa 0x5ae0b58a330006 0x20ca0ddc6011d99) (w 0x6ec0b541cf89aa 0xf3c170416b8006 0x1ffc582801883af 0x9760018ecc8033)) (q (w 0x974519810b209d 0xed42c087148217 0x134434784b484ff 0x2b4441c86cf0c92) (w 0x2aac53487cd0cc6 0xed43ab82810882 0x60460f882a853b 0x173c2a085490c1a))) (q (q (w 0x1b3c37d84d10e9e 0xb3681186730876 0x21ac023829d13b6 0x34c835834b06ae) (w 0x221c07d83b50b02 0x2c6c3ab89dd13c6 0x171c25a429d9bfa 0x2044367855309a2)) (q (w 0x1f343e7866315a2 0xa042208aab14d2 0x282a170c3b50eae 0x11bc02382e1059a) (w 0x34c835834b06ae 0x224407d83b50b02 0x1d5c14e87311432 0x369c84e8dfd1636)))) (q (q (q (w 0xc6c82790d30ef2 0x219c30183210646 0x5ac0858a33002e 0x110432440fb84ba) (w 0x5ae1918e368217 0x1de20cdc19b1465 0x66c766425d8646 0xc0dd800301f6)) (q (w 0x66e0018e4881f7 0x23420e87e701b1 0x134456e40d9845e 0x233c14ec6cd044e) (w 0x102417582f31cfe 0x2382166c3f50eae 0xbac1798e7f053a 0xa761fa87570812))) (q (q (w 0x278a170d03511bd 0x26f217ec955076a 0x56a1b9c951076a 0x1c9c09a88cf09ae) (w 0x240c1e78b2282b7 0x1cb42bc85811202 0x22f411385d517fe 0x4647ba88f1055a)) (q (w 0x264c3f2438d8c06 0x135c113841d071e 0xec609a89df119e 0x21c446e8f332159) (w 0x135c1c780d9044e 0x1cb43988f75142a 0x2ffc11388d881b3 0x1cc486980d90af2)))))) (q (q (q (q (q (w 0x3642ea88d881b3 0xe347ba83b10e62 0x10341fa84070816 0x3b3c2e790ba81b3) (w 0x278c17e82270b02 0x4d44e089df119e 0x89c2c08bfe871f 0x18321d8c8cb137a)) (q (w 0x135c2c08419159a 0xef646d88df05c2 0x16045658eb9143d 0x89c20e8bff0fca) (w 0x314a1d8c3b1077a 0x29145b487131746 0x160420c87e10fc6 0x175446f88cb05c2))) (q (q (w 0xb861d885cf1522 0x1ef411385d51d9d 0xb844d589cd119a 0xfd41c680d9071e) (w 0x366205840d080e 0x2cda170c6031d99 0x102c20380e10012 0x75c74b8886871b)) (q (w 0x1f94565838d1e4a 0x4d44678227083a 0xe3e766840d07ea 0x240078b3d0ff5) (w 0xec6795886b001a 0x19f41e78f7d2151 0x102c20684070762 0x15e40eb83b0877b)))) (q (q (q (w 0xef411385d517fe 0xe3c205840707ea 0x1cca0ebc40d1eea 0x23bc48182271d86) (w 0xe3e47888e9117a 0x335c2c090dd04fd 0x4d44aa89e3071a 0x3d45ff41358eae)) (q (w 0x291456581350baa 0x89c20e87e10fca 0x427420683f51346 0xb840eb838f1eea) (w 0xfd4001886701b2 0x3de206cc40d080e 0xec43ab867d079e 0x75e3ab831b1de6))) (q (q (w 0x4661c78ecb0231 0x1f945228acb0269 0xbf4113841b0fc2 0x4d620683f5119e) (w 0x34004800f1051 0x38c0308f1885c3 0x286217ec6cd01ca 0x1f9c20d8da7076a)) (q (w 0x3d4307882b0e62 0x4d486182270baa 0xc6c08c87571de6 0x3d61fa8407081a) (w 0x11c3f2876f05f9 0x221411385d50836 0x270446687bd1232 0xc8412e81d701ea))))) (q (q (q (q (w 0x103420580d90636 0xc4338757080e 0x3ec51983f5002e 0x19dc38e40d9a09e) (w 0xc0dd40f5879e 0x30dc40f40d981b2 0x4fc8214119928e 0x4d606c83cb0336)) (q (w 0x125449c872713b1 0x66e09f8409080a 0x23844df82271d71 0x1f945658e3702b6) (w 0xfd482183ab0832 0xb320adce7f0c06 0x10520ebc29d0e4e 0x56c0eb849504ea))) (q (q (w 0x410a0adc13f0336 0x56e09f815b078e 0xd6c5fb864f1cc1 0xbcc3658b612076) (w 0x1d5c0b58ef3092a 0x4620b5c31b027e 0xe9c0d282b50d4a 0xf1c620841516ca)) (q (w 0xc8c0b5826d04d6 0x392409f815b0636 0xc4338757026a 0x6e208cc0d901f6) (w 0x43141e383a70566 0x3b3409f8f75188a 0x464203840d0816 0x36407d80170006)))) (q (q (q (w 0x104420789708007 0xe0018a32802f 0x34004800f103d 0x3ee11388ca81b3) (w 0x275c48d899d14dd 0x4d61ed8a328233 0xfaa001c0031f2d 0xd9c0c3415b99d2)) (q (w 0x435a0cdc3c702d7 0x4241f640038006 0x21aa0dcc6ed1fba 0xd2c1cc41d78816) (w 0xa7610788c684bb 0x2c62166c5d5118d 0x6a448842fd8f02 0xe361718f7086cf))) (q (q (w 0xe3e397893d12f1 0xef624681931959 0xf062ea8ad51bc5 0xfee505873113b5) (w 0x1b9a1ffc86b1fb9 0xde61bc8401870e 0x100e2b4855b0305 0x26da207c72912e9)) (q (w 0x23aa20bc96b1542 0x221a215c96b0136 0x3a8221fc8710782 0x6ba222c2710dfa) (w 0x2642230c3ed1656 0x2292232c8b5045a 0x2272234c21b042a 0x228a24cc21b045a))))))) (q (q (q (q (q (q (w 0x22da269c8ab0e6a 0x318226ac8ab0e5a 0xffa26ec7571a4a 0x24721ffc00f1e56) (w 0x137e007800d0012 0x138610a820f1135 0x138444e82211179 0x13ae09289c889c3)) (q (w 0x26f206cc9fd01b1 0x137a288c8a70b1e 0x163c43744df93b2 0x184428884d9112e) (w 0x223403b45198c1e 0x226c115887080ef 0x19944c645299f12 0x22ec2c78a248a63))) (q (q (w 0x22ec2c189d28af7 0x144426b8a3a8aff 0x164e303860f0c22 0x16ae10c822b1139) (w 0x16ac439821510dd 0x26b404688868b57 0x26e427289b48b7f 0x139645389bd1106)) (q (w 0x16da2e1c86b1679 0x3df45918dc30d02 0x17160158bf68b6f 0x17260a6815504b5) (w 0x174641084d91d15 0x3cba227c44f0ae9 0x26b22e9c00d0012 0x78c04d842b033a)))) (q (q (q (w 0x361475045db83ce 0x235c75a89da8bbf 0x15dc23985ba8bc7 0x1bd463345778ae2) (w 0x18be33986a48c13 0x1916462819312d9 0xc02192c3251ae9 0x2354170464f9566)) (q (w 0x22d42c189cc85c3 0x1a0604e8d5c8cdb 0x3c62348c49f1d29 0xe24413469385ea) (w 0x1aee17c88788d4b 0x3da235fc1411c01 0xe2c84146c1827e 0xf60d4803c8db3))) (q (q (w 0x2b0200bc40d002d 0x1aac79f46db8bfa 0x1c3e35390228e0b 0x1372391c6b120c9) (w 0x8cc73544dd8cee 0x1cbe3588df08e53 0x3512399c1031479 0x18b47b0435186a2)) (q (w 0x1cee3ab8eae8e73 0x31d239ec2711621 0x9c4793473f8bce 0x1dde1af8f6c8edf) (w 0x2f1a3bfc4311fe5 0x18ec00f4781933a 0x121e4ce8486803f 0x3eba3c1c21720cd))))) (q (q (q (q (w 0x82c1de478b842e 0x1a76139869c877b 0x1cfa3c8c4331ddd 0x3bcc800473f8df6) (w 0x1e8e1078eb48f27 0x12da1e0c20f0781 0x10c475947a589b2 0x53c0a482568f5f)) (q (w 0x221c2ea88708f63 0x1ef61748f708f67 0xb5a3e9c43d0909 0x198c36847d585c6) (w 0x16ce2d9887c8fb3 0x16e23f4cad11c65 0x187a2dcc62318f2 0x33ca2f4c5e91fea))) (q (q (w 0x276a2d4c61f0b52 0x136c71947eb8882 0x1096212899a8fef 0x1fee4e585871165) (w 0x10e631e84391941 0x1ff614a86af19c1 0x201e4e485871161 0x62223ec47d009d)) (q (w 0x234240bc6231dd2 0x179421d48198412 0x209e47388fc8bcb 0x3dc2416cebd0625) (w 0xd747ad4831859e 0x1ba42a185769067 0x147c6ab835d029a 0x227c1df8a468a87)))) (q (q (q (w 0x15de3fc8911103e 0x20de234849911d9 0x37a41dc22b10fd 0x35e20e6c0e3039a) (w 0x14c438a483f8356 0x208c3f38a45151e 0x3a42298c6131056 0x227a426ce63045e)) (q (w 0x8040d68e67045a 0x20fc41b8207109a 0x228a41fc207106e 0x13fa434c969045a) (w 0x3c843848cfb061a 0x21b61ad862d1cca 0xd6c31583510e11 0xd6c5f38bf690eb))) (q (q (w 0x22160d6887490f3 0x24c2445c57702b2 0x21e4445800b0202 0x22e43ac886d10ce) (w 0x222e1b8903b0c0e 0x2214360822d1221 0x20dc41f88790292 0x222c81d83710293)) (q (w 0xd640a68be88d83 0x2a0c0f18e48907f 0x6a473f860f1056 0x22162bb88750316) (w 0x22142bd87271d09 0x2fa408f815310ce 0xd6c0a4886d0a86 0x1b04303903b0eb2)))))) (q (q (q (q (q (w 0x2f9468c414986e2 0x2c822bdc13916ca 0x51c59a46c1846e 0x21d40d488c6910b) (w 0x222e4768911041e 0x1f6c45e81a910e9 0x222e44582270436 0x51c44ac62b1fb9)) (q (w 0xd6c43688790af6 0x5260a4903b0eb2 0xdc2436c0a91869 0x102c17b41498292) (w 0x1754406489787de 0x228e054824a901b 0x42bc1438e7d19f5 0xfcc203840b00d2))) (q (q (w 0x22fe1ad82d51e86 0x415a464c35b1129 0xb4c17b48d3878e 0x69c1b342f7912e) (w 0x399c476820f118e 0xc941df886e86cf 0x14c2192c665148e 0xc944588a6d077e)) (q (w 0x22dc40688aa8a63 0x2c46448979152 0xefc44b889a9153 0x20344ed4897948e) (w 0x225c50789c911ae 0x54c29887291152 0x2742984729823e 0x435c4338729040a)))) (q (q (q (w 0x23ec1df878a8a63 0xc9619288b1111e 0x1e8c1ad8ac71135 0xefc44e88ab09aa) (w 0x10b2394c11f148e 0x183c2068079021a 0x1e1456585e302ce 0xefc54787e10fca)) (q (w 0xc9439488b111f6 0xefc26a410d823e 0x1cac5054325948e 0x21e4192842d941e) (w 0x219c298810d064b 0x338a086d0d70292 0x524086857706b2 0x1e8c455410d90ce))) (q (q (w 0x23ea298c89d1136 0x14c41df8a470bc6 0x14c408f83248a63 0xc9643381ad0352) (w 0xefc52384eb11f5 0x6ac43c853109aa 0x15dc41f8101034e 0x435c433810d064a)) (q (w 0x3a1439888b2821b 0x371412543258b1e 0x8140ff809d00d6 0x436192810c89ab) (w 0x226c275c40d1f99 0x81c113822d106e 0x43686b8149021a 0xfcc1f682c51c25))))) (q (q (q (q (w 0x51c4548dfc8a63 0x21e46fe4577821a 0x95a2bbc5770bc7 0x1ca61f783ed06b2) (w 0x291c1d5857b0699 0x1e8e1ad8fdc8e57 0x203612d891d2162 0x10b244bc1470272)) (q (w 0x219c44b88790e56 0x15de08690d70aee 0x178c0a388a91f9d 0x178e2bb8581021a) (w 0xf1c0b588d3048d 0x1cae0a3901882d7 0x1f741d08a511c31 0xb147b8841d078e))) (q (q (w 0x3d944e383f50816 0xd6441f872907e6 0x5242f1872b166a 0x43443390d70646) (w 0x42722f1c5770b02 0x294c7604897828e 0x1d4c0b58695053e 0x148c64f86310a7e)) (q (w 0x3f3c5f4857107ca 0x6a444b8879085a 0x219c303800b035a 0x2cd441f8fce82d7) (w 0x178c0b5872b10f2 0x5242bb85790b02 0x3b1a0b5c10d21ae 0x22f420683ed06b6)))) (q (q (q (w 0x81c08681491e12 0x435c0b5821b044e 0x6b40d488bc821b 0x5d609f8174885b) (w 0x148e0d581a51051 0x148c45e81a70fb5 0x89c10d810d085a 0x4363bc90d702d6)) (q (w 0x28ca0b5ca370839 0xefc6b9410d821a 0x15de41d88a4885b 0x178e1038f0917e6) (w 0x18c6089823d02fd 0x227c3ed817503fd 0x4fc11088a482eb 0x81c0d18203118e))) (q (q (w 0xa74476422180d2 0x68c09f889a853b 0x20a65f5827a8e57 0xb5441dc51507e5) (w 0x133a41fc10d1466 0x147437448978d62 0x6a445f8dfc916f 0x212c85848d3835a)) (q (w 0x234c31b863d13b2 0x43441f8a3311a7 0x221444f483f8292 0x96412b83f2910b) (w 0x9941348f4691af 0x9ea442c885069a 0xa1c7b848d791ae 0x212c082863d1a32)))))))) (q (q (q (q (q (q (w 0x102c6fe88db9832 0x1ca41f98f650c56 0x52446b8a3306b2 0x2612394c83f021a) (w 0x203413d42cd859a 0x18b43ac480d910a 0x235e0848dfd1832 0x9e41d58627147d)) (q (w 0xea41d286ed0dde 0x25cc332838f0dd2 0x41c080810911ae 0x43441f8729101a) (w 0x89c10d88bc8c4f 0x86c477429d853a 0x86c47d480d9302 0x8b40ba483f931a))) (q (q (w 0x60c5c3817e82eb 0x237e10d87da91bb 0x238e14e8367034e 0x298a46fc8df1221) (w 0x207a473c81d0436 0x1ca453588d311ae 0x2874313810d0292 0x5261238180821b)) (q (w 0x133a313c6ab0eb1 0x2f4421d47298d52 0x51c6d588b291a7 0x338c46c88a90baa) (w 0xfd44c78875081a 0xd6c31383ed10f2 0x37f45198731021a 0x22ac7428c8291af)))) (q (q (q (w 0x212c45486ef028e 0x21d43ac8e9b19c6 0x189c1f6887907ea 0x26146fe8a3306b6) (w 0x338a43ac10d11ae 0xdf46e848a984b2 0x11cc23b818486fb 0x19fc025848488ef)) (q (w 0x131627484c48097 0x2fa246bc8851591 0x92404048eb8d56 0x1b445ba8d3a8103) (w 0x12bc21d867f0096 0xc943cd8ecc895f 0x157c2b584af09a2 0x23ac857811f028e))) (q (q (w 0x1d6445f840b0e8a 0x3d0c27f88430e12 0x18c03781ad0352 0x18f4290888500e2) (w 0x30644258c8d0212 0x21d40c5810d06b6 0xc96519862b1bfa 0x12be08381090dd9)) (q (w 0x21ba215c9490855 0x2fcc27fc22f045a 0x178e10385e3027e 0x1e6e763821b1c9d) (w 0x7fc2f181751221 0x5d610381dd1af2 0x39722f1c3250f36 0x89c291479b8436))))) (q (q (q (q (w 0x1caa1b3c367035a 0x8841018227045a 0xe3a110c20700d2 0x148e2f1832506ce) (w 0x1cae14e81a911c5 0xc942f18523071e 0x15ec563888a871f 0x239c14e883706b6)) (q (w 0x5d61c7832502ea 0x81c1b382211051 0x88439588e68443 0x434313832502ea) (w 0x231c112887e82eb 0x5d450e41b5836a 0x8867908f4482eb 0xc5c18c82b71061))) (q (q (w 0xe3e37d88b6864b 0xd74291c51f0dd9 0xea409f83d88af7 0x99412a8259069a) (w 0x18ec364434d84d2 0xc8c57445e38c72 0x17246584829951e 0x2cb2314c62904b6)) (q (w 0x20c671f835b035a 0x402a43ac32d1989 0x1cfc27646d98db2 0x281421d44e789ce) (w 0x2b9a445c59d0b36 0x2c8c2fb48b7888e 0x21ba2fbc23f02e2 0x50443648e38446)))) (q (q (q (w 0x87c114887091cf 0x13be0a584ee91d7 0x812471c8e31135 0x4f45cc48f79c2a) (w 0x9541328ce09203 0x243670f825b1c3e 0x14c248bc2ed0105 0x2f843734919811a)) (q (w 0x2d8a497c71f1812 0x24c613a826f07a2 0x1bae29d85470dd5 0x2ff2499c2d51b9d) (w 0xe0408e4937835a 0x238a49cc181030e 0x2e444a648e391d6 0xbc01585749277))) (q (q (w 0x25067158866927b 0x252610b820d10e1 0x253e4798b551309 0x16ac4568f8b11e9) (w 0x203640689ae8b57 0x258e4f5821b131d 0x22b24b8c21b1309 0x8bc44149738426)) (q (w 0x22424bac9af1302 0x25c44794979845e 0x25fe4b188fc92e3 0x264e479820d119d) (w 0x231c452820911d9 0x226e109889a9337 0x267e4c7822d1165 0x26964ec873113f1)))))) (w 0x269e7d381231461 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1188999232510689289),(11,1139514620849135674),(12,562165413741641321675455296180960576946210),(15,76473302694095779991535784),(30,102815948316811),(37,4888595568657767060404891605606545),(40,70427603630808318149271692),(43,1094492919233421465),(44,846853145309220565352855535686),(47,1523770),(54,8781650092566125314246),(59,810742502202146832),(61,5132014186905636633249668582834330),(64,37222846517226809697148522232261279888),(83,86871888846983),(86,67708074110142646372671631),(96,927837191354318991),(97,963870386419859607),(100,37783396393906147640672288),(101,11843201539279130247199),(105,9335137991416534663313),(106,1523803),(107,9664421904),(108,1080962878159519856),(112,9335079425928473149594),(120,2515266406971510306941989988876316),(122,1121530463137374361),(124,534854176828936409132123234440),(125,7600761173241754034209),(133,13208332681419566997542),(134,74962256289212361784475745),(135,703177750965524787600633831443),(140,27203930336646697224339496),(149,138552291049550),(151,4192708897484432990538671336357066817151451164),(154,59),(164,4543794589073271407305006783791240),(173,76473524271219437389439146),(175,8818512056613516525702),(181,19647258394225192691089440),(183,69823805015486530030190735),(186,9150621010532305518689),(188,15033909344),(202,9335174031210079281335),(203,711654509138894875),(204,1022417731935420554),(205,7969817691493806317718),(207,8966081488009433268358),(217,73450139590326567721648266),(218,85771571437601),(220,8966135550998989988018),(221,14967037982),(223,1179664),(230,62871116281940435107168392),(231,12987052816778924777545),(234,76472675473257231524511897),(235,76472970657206052846985384),(240,1134993974026280990),(247,16617317571321613030285861654378921990),(272,76171477315281164759916679),(298,91819019944070),(299,94018043199622),(300,98416089710726),(301,124804368777350),(302,1396214294466838550),(305,14905419600110310195234),(306,92918531571846),(307,95117554827398),(308,99515601338502),(315,194621209395299),(317,102264380407942),(319,113643491624268673533354039),(321,10847144907794660253702),(322,10847144912192706764806),(333,34155991763780352463994912),(334,86871888371745),(335,1035923583082487942),(336,1035927981128999046),(340,716156463526002742),(342,68915671611059932532818076),(355,2170465435547780508135207559380998),(356,309519165923712734181814820878),(357,6899798441129872670736),(358,85768417288256),(360,8892118868581690892434),(363,95669055742090),(364,8781717634463827353766),(366,76472675437228434505547921),(368,810742502202245148),(379,76472970648196653763477643),(382,10293733599277256081474),(402,589328374371474593181169139854),(416,55617266144289887205113992),(417,594274089419844137426158207116),(418,131953275027600),(419,139101979648157),(422,9150409306712719835270),(423,11289920815357093109778),(424,8966135536155247419546),(432,851282596369686674),(433,2515266397298923036788905084207132),(435,6899798441129268748321),(440,2064570),(441,9150512902143969075257),(444,133605830926517),(445,116560246309013),(446,139102986346675),(454,1026919682966642856),(455,1139544310817661106),(461,136351858450599),(470,53198639728292136364368008),(472,9335174022960654942376),(477,12483272762),(478,34156102417216046910119953),(480,3579078221848289452046),(490,136351858475160),(491,11806208971939372072977),(509,1884262),(511,8966144558197707735208),(512,1094498966950027442),(513,67405547493827958780666004),(519,12483272810),(523,91281500277175285891588110),(530,188030850195478),(533,76169927532036401605632015),(534,106692168201999357554458649),(540,133606032556246),(543,386280817165573428282925383694),(545,12027736546106405347334),(546,1139544312495177909),(548,7674777890850203615367),(551,8523395679932774998166),(556,963885233048445062),(560,6936818042712249041042),(562,1080947480969617441),(564,83569393541151),(567,98967590600810),(571,7416487435122425118868),(574,72846562074686396581355654),(579,37480131907821365445066780),(586,68915671624570731414888598),(588,711652310518341665),(589,824254950418882710),(599,133605830647955),(610,596759038434535576228230414534),(611,936862535504150670),(612,1085495067505451184),(617,12483493912),(618,5132004293963755254674309300535435),(622,9187519004481060266153),(623,98967590600794),(624,711654513232846881),(626,5030631862445306618696730487144504),(627,76473524289234388137943247),(628,1085492868750647503),(629,9335052403229385285789),(630,1026944424327389391),(631,8966117537701803843731),(636,1085492869623087313),(637,1026944424327389329),(639,684626314707607585),(648,9150512885652569923662),(649,15033172059),(650,12550856883),(652,871584748658467005220858331168),(653,12470512453668838203410),(657,1094498968694833299),(660,702645114417979425),(662,123159127523403),(664,463043377573595008880301309966),(673,614091709994231467421266542739),(687,14564352151),(699,684626314707599393),(701,1094498968694874259),(703,9298122867041077305433),(713,871584749913088801011032358944),(716,1099011912359174291),(724,72846193360510996045889689),(725,1008893188151312417),(729,12483428368),(731,5132066197314019215469570044534936),(732,614086269754220192650973413528),(735,927820694115704847),(737,626472924476817994559859818664),(738,8965959893569615552647),(740,1022435325195247754),(744,13023838208638473871374),(745,1026919682631073959),(748,138553498763357),(749,708163969013848060646545154070),(751,1139544862250991793),(753,132507124932816),(754,571997215112890985324635373772),(756,68010268667061703579771020),(758,1026944424931295389),(763,5050921698178590417467968480026775),(772,76473745663680668939780263),(787,16175055023),(788,68614731585881716523352198),(789,1884387),(790,16040878255),(791,76171219038348882730123433),(792,55616380669045303061651592),(801,13208413754460270772294),(802,837755296490446875),(807,14508844018487257410519054),(808,1134986275297042479),(820,13208413748962376736809),(821,13282160193960348811304),(822,8855401009271242760281),(832,8191268687422998847627),(833,1117024664621465800),(834,1080992019110232232),(835,74962293209714411527602344),(836,1117024664621220008),(838,255041945181199821217651351566),(840,14832722075),(841,130302598029450),(843,711637468185468958),(846,75264524673627467636146349),(848,138554573168844),(849,131957301805228),(850,134700644655253),(860,111228775972070390909116463),(861,131951059410991),(863,968361341193633816),(864,8191196629278802469009),(866,15906513073),(875,1819518576525467666),(876,7896026205551489114135),(877,1013424278857834649),(885,1094498969097773234),(888,1099011912292032595),(889,13724936101522781667380),(897,9335169527061367193780),(898,1085463728873529489),(899,50033081278528),(900,9298276039463032750258),(902,1020099166546597742856454406176),(903,1085494517279621265),(913,932341341542989959),(916,8892330556458291216526),(917,6899793937529641377825),(919,932353986262196362),(921,103366643605651),(924,8375664084311025746090),(925,8228076619823022727334),(926,9335169496821240537242),(927,9335147007962980720844),(928,14206428078128464511811598),(938,76473561182720885484126380),(941,14351864145614343323654),(942,1860017436120989718),(943,14499438098204019736582),(944,14315123789751604543522),(945,2312442300355490579888528234397714),(946,14942159955973048975366),(947,15089733908562725388294),(948,15089887040847405711394),(949,3449143),(950,3023169),(951,9335169527061702738093),(952,3547439),(953,4464580488031405129753),(955,1099011912291958931),(956,1966192),(957,3350793),(958,3481873),(959,75264524673636264870224048),(960,27202970889757340920266758),(961,2398346971400487747601),(962,3449113),(963,3514649),(964,3547417),(965,2398328957001978265617),(966,130845172359183),(967,3416349),(968,8892344075503443116185),(969,8892402621749917253808),(972,3514655),(973,6641602578036832870431),(974,14499591230488700059682),(975,14647165183078376472610),(976,14794739135668052885538),(977,8966135550998922846354),(978,12322861933837510909966),(979,8228094636420488282251),(980,3186983),(983,1008923428546789520),(984,824252750724522122),(985,702640713217318928),(986,750248187656341085507639566350),(988,3481903),(990,1067478468093370536),(992,3186995),(994,1040428282691272873),(995,3055923),(996,2892087),(997,2548015),(1000,3547447),(1001,8560262142083443261511),(1002,97318457401482),(1003,2515266397298923014271456770277404),(1004,1085497266528452713),(1005,711649014735487006),(1011,3547457),(1012,15680196381248863199246),(1013,1035877398157582407),(1014,1445708812874612768),(1015,3285347),(1016,3318087),(1017,14942313105852063088706),(1018,15052993570294320398402),(1019,100949475365900790123339790),(1020,1035908187906162790),(1021,963853891262038105),(1022,74962256293718160435437736),(1023,3383631),(1024,24181431311140196295327758),(1025,299610809352780439751368302624),(1027,8486466127797655748697),(1029,13577312604388730871887),(1030,1008919576832491553),(1032,3514711),(1034,4316911943906366947368),(1035,37389040611228483354066910387989774470),(1036,8264843959342521901081),(1038,1523776),(1039,1080944184179867760),(1043,91280762353413122446049294),(1044,34154552733070276633559054),(1046,8781487945385206186150),(1047,80273610948714),(1048,73450176483814163774267526),(1049,1094492919300546707),(1050,3383655),(1051,86871619936289),(1052,3481959),(1053,102816619511962),(1054,2271889873848535090615370251567138),(1055,1035914782559707169),(1057,136355885326525),(1059,279805883864684250897179738129),(1060,4316799350066922192914),(1061,1099011914909311159),(1062,6457076578413041164321),(1067,3579064710499651502097),(1069,36574286124867380446691360),(1070,122408203798455938494070850),(1074,8302034751047790600395),(1075,1425454),(1076,837753100084658209),(1077,1026919683100868776),(1078,8191142586083274047633),(1082,34155991687204313848086545),(1083,11806208973589243494429),(1084,73450729886136376067539078),(1090,9150553435094935224454),(1093,8302012232500166361208),(1097,1080977169931051089),(1098,1094501167650979986),(1099,8191286724913870004366),(1101,5756068733877083168796),(1103,684627416971264024),(1105,67706302984011993777897615),(1108,76471457956619870029299846),(1111,810742502202212376),(1115,76472970819354333479035079),(1116,1117015867252736089),(1119,5132051337498636936644635561001099),(1120,8892402621749313249456),(1124,8966153565397432328338),(1129,5132063720829920483788770913157320),(1131,9150409299565357350998),(1133,4929185139109147290962479818301587),(1134,455612715245090992391564951686),(1135,5829828728713110102049),(1137,702645114417717281),(1138,7896026202252887867535),(1139,8191322738864864567441),(1141,702640711069343769),(1147,549710061689389224559683682443),(1152,932333094467477639),(1155,810743601982406702),(1157,4503145590547870250863577975439414),(1158,5030631864864080847365892224467082),(1160,80273610948672),(1162,927821796849270862),(1163,918831641232777354),(1164,3793251349083406898143236626579473),(1166,80273610948698),(1167,1008886590141939808),(1168,846779546028187787),(1170,95669055742107),(1172,9298001285247925452954),(1174,56826413405898744144216202),(1175,75264635376617605148623000),(1176,136904567079064),(1177,569514986882342018429739950214),(1178,842270998531358858),(1179,1013412731167056011),(1180,534854175943384603354314457224),(1181,1116992773347082297),(1182,999917878961627271),(1184,927837191354318863),(1185,972895731106177177),(1187,1080959577744744497),(1188,702640711069343775),(1191,47755890540939089679663118),(1193,123314123386407213708361757),(1201,123152416120863),(1208,86867928891425),(1209,8264825944946159919135),(1210,1008919575892967457),(1212,648576626967715873),(1215,123155906379809),(1225,711654509071835169),(1229,711654513232576545),(1231,83569998045217),(1233,1277980),(1234,229),(1235,19647258425742143007178777),(1241,927840490828922958),(1249,8892402629997260775591),(1267,1008905284121591904),(1271,31074314831330990329219108196030078990),(1274,125908511481958),(1288,9150620988537844391975),(1294,2031736),(1299,100949475365906288218857546),(1300,125359158403281),(1301,8781650092015966339210),(1302,3383583),(1303,2629919),(1304,1445673074652561430),(1305,186),(1306,9150621011627119288416),(1312,1292568830941724704),(1313,103366643826715),(1314,3449209),(1315,299615645461891771489036132384),(1316,1445722008624889912),(1317,36574286156377732283760672),(1318,9150593986187708997784),(1319,1026940026482163865),(1320,3383599),(1322,12987052816778052313120),(1323,299615645461932312132019552281),(1324,36574286124865180886564896),(1326,13872496542763753201752),(1327,12987052816778924843040),(1329,12483543070),(1330,3088695),(1336,36574286084320138245832736),(1337,100617260703894),(1338,614090803816416130059610947782),(1339,8781623074816718921863),(1340,8523422700980246069390),(1341,13624746122),(1342,1026937277300465809),(1344,71939277553795899520565386),(1345,3547423),(1346,11142297321521979711530),(1347,963870381855465495),(1349,19647073926779507122053142),(1351,11806425149669892284448),(1353,9335043396580825981066),(1354,96719821358681035907727392),(1356,15033172027),(1358,68916963040788673358667911),(1359,10552240204141474078734),(1361,123155906691105),(1362,106393368057717874364260432),(1363,1094477525801844870),(1364,968374535870169230),(1365,11437526296992653131814),(1367,999917328803635350),(1370,10551974489564368805902),(1371,139104596893867),(1373,1139547611231568050),(1374,1445673074652528654),(1375,19647258394216945615552526),(1378,1121530463808848073),(1381,3514721),(1383,711654513434574991),(1384,3481935),(1385,8892344075504450085024),(1386,1292586425543950368),(1388,67),(1389,707150362641645626),(1391,1134987379708313724),(1392,9335079445721628926112),(1393,1040449725382910154),(1394,9335079445721024561305),(1395,1139536065151606984),(1396,1445681871819423758),(1397,67705712620638843091812430),(1398,131396874534958),(1399,8412683685342639022215),(1400,3383607),(1401,36574286084320138514333728),(1403,67707778714526292569571424),(1404,1544765462205054998),(1405,1292563883072208918),(1406,16980418780),(1407,3449175),(1410,3383639),(1411,3088727),(1412,2547999),(1413,7896026205551691227270),(1414,819735405792378934),(1415,1040432131183337622),(1417,29319845722928921377816598),(1418,1117015865104793657),(1419,8191286716664982528139),(1420,14315123807345938333762),(1421,16980418748),(1422,589316285113278448538689577094),(1423,8191142586633432547467),(1424,8191196629828960985235),(1425,1139547611231617208),(1426,1292595222710714416),(1427,133606032556210),(1428,16309330098),(1429,103366643826827),(1433,1589806406616612896),(1434,824241204979908742),(1435,842260551895662682),(1436,8191196638075298168971),(1437,932341340804694166),(1438,1139547611231699122),(1439,15503990991),(1440,2892111),(1441,29319698112943135964528654),(1443,1139547611231748312),(1444,2744607),(1446,1085494517078286505),(1447,1044962120432017583),(1448,8781492448434473517195),(1449,13208413754460270542886),(1450,19647110820264355939139598),(1451,121508115734677),(1452,1008892084880662555),(1453,16309330130),(1454,10588822942266880737311),(1459,1085498366644265136),(1460,3481969),(1461,8523395675534191083655),(1463,6494024117452704669832),(1464,8191322730068637335705),(1465,136351858475181),(1467,1035927975893524519),(1470,102816753819802),(1471,2028448957264014187361744988487686),(1472,2028404384168011861222355525255174),(1473,13872496542762679066649),(1474,455616342022563348727372857480),(1476,136346555850807),(1477,1134975283938926647),(1478,19647258394225192691040270),(1479,71938724056882700748931207),(1480,136349642858551),(1482,13872496542762075086873),(1483,108202661326189092844003375),(1485,596759038729692485308101558416),(1486,299601136617913825975664427040),(1487,96718529974000387191210001),(1488,13872496541113814548536),(1491,96723400612527874823880736),(1493,279794095952431733781381193750),(1494,19647258430258388293386262),(1495,8264789916147932979215),(1496,8264852992934283698191),(1498,8781492450084345192587),(1499,1071952929991499918),(1501,1085497268072218825),(1502,11437765008663691845682),(1504,113648362087171719690911800),(1505,1085491220020134095),(1506,1080943079768596527),(1508,69521425950599287017750662),(1509,13577366650333239574576),(1510,1040449725315760270),(1511,1026942225639637192),(1513,1103507267595632840),(1514,1026944424662982860),(1515,1896081971361939512),(1516,1121521666642092236),(1517,136351858401432),(1518,564567761451555793583522513031),(1519,13872496542762007986201),(1521,75264635363109006095352008),(1526,4219236424356049666835867795292294),(1528,34156139261156903793066016),(1530,8539496118570289373311757392994342),(1531,1094477526070509718),(1532,1094477526070542490),(1533,1013431976714641568),(1534,1013397337668722827),(1535,29319845722916825407553568),(1536,12987016787981636993041),(1537,133605831188693),(1538,1013412731167121555),(1539,12986944727638752886809),(1540,136905573990569),(1541,19647110851799450076315670),(1542,2312358120432819174024336059219974),(1543,16107044971),(1544,8154384215269987958920),(1546,29319845722898681519357974),(1547,10551929440923711389721),(1548,1094498968359362743),(1549,16926990841650492131688462),(1552,72543851211628798608523421),(1553,9187564047074940551344),(1555,29319698144468883111936022),(1556,1026944424662892697),(1558,86441553801710807428620317),(1559,1049460773398061206),(1560,932341341543014542),(1561,8781650092566124912779),(1564,29319698112943136233275424),(1565,26599578080273431238426646),(1566,1396214294534086678),(1567,1292563883072307222),(1569,8191286701271417012363),(1573,999917878962176135),(1575,69521425955105635693084872),(1576,999917328870719577),(1577,111225344855148633803726895),(1579,8486331036855090659496),(1580,10551929453568162258970),(1581,1067476821644869837),(1582,824256049930616982),(1586,1139547611231781084),(1588,9298276039463033012434),(1589,3579082724901046706193),(1591,24181431293125797785845777),(1592,11437373169657520209951),(1593,1085489570551292105),(1595,1139544312227045589),(1597,9335151509363786260680),(1598,1040450275608510671),(1599,1121528814205984976),(1600,1076448282543308939),(1602,10551893412126692425745),(1603,134702188167317),(1604,96718234826095207838384153),(1606,133605831123122),(1607,15238145598853753290766),(1608,16175128798),(1610,1139544862251253964),(1611,846779546229530781),(1616,1099011914909532372),(1617,1013431975707648145),(1618,95669055742095),(1619,4888650045273050160963861810184224),(1620,134156727500883),(1621,5030639290387072949238621306814614),(1623,26599578134303431016529945),(1625,1139544860908806301),(1626,12618009843415447429145),(1627,8781496958631842013354),(1628,7626978369070845925781767211909152),(1629,8357145114802306061043868258205728),(1631,999886538719502471),(1634,34155991687204313848217632),(1635,1139536064882999453),(1636,626470506366937860168507170961),(1637,11806353092076122865689),(1638,1085494518957662409),(1640,9187550532427432255689),(1641,1085498367919333552),(1642,8412683683694915084441),(1644,1139544311555875029),(1645,8191327264457341984921),(1646,1139544311555596466),(1647,11806479221453327106080),(1648,74962256325246109491724454),(1649,9334894772295564476554),(1650,215421214094086426220741001247),(1651,1115169303443433507736411460740919381498912774),(1653,8523395679932774531207),(1654,29319845686869884500394006),(1655,1139544311555645621),(1658,123616354638624696635285538),(1659,12618036865563303231567),(1660,8892357587952868188320),(1661,1094477526137757862),(1662,2515308503280075497716417898545186),(1663,8523395679932774604935),(1664,8191327264457543041159),(1666,1139544862318362829),(1668,1085492868750647441),(1669,1121521666105204940),(1670,1121521666105114777),(1671,1139547609687875765),(1672,14462706746241732370438),(1674,8929070911221921120426),(1675,19647258430245742634516494),(1679,1121523315305275561),(1680,797232803033186448),(1681,1085498367650693201),(1683,1080949679992332315),(1684,1445708812606111776),(1685,10551785325185745502233),(1687,1094478076094898330),(1688,1121529911972421813),(1689,53199119357155448965939336),(1690,626472924476854022259514900667),(1691,1139544862318100653),(1692,626472924476876542457211945160),(1694,932347937874485393),(1695,76473745663680668939780273),(1696,1445686270402904102),(1700,8892357563211104788625),(1701,1008927826257715356),(1702,10551929453568162258958),(1703,1026942225639629000),(1705,15503966415),(1707,8966117537701804040339),(1708,9187564043225576104141),(1709,1117015867454570701),(1711,8781582533071002132619),(1712,1071974922707345558),(1713,1094477525197996179),(1714,1026942225236975816),(1715,819754099772031030),(1716,12987052816778589241376),(1723,8965964399367460831366),(1725,55616823422433217888854151),(1726,76473745596118427655340192),(1727,16926990841650492131713038),(1728,1139544311153000629),(1729,9187505493132019638479),(1731,8191178615430451503246),(1732,116009685147786),(1733,1022413884181561479),(1734,8191327264457945694343),(1736,16912924726),(1737,12483739702),(1740,6715331001493094449206),(1741,1013428126947156118),(1742,130304678666394),(1743,1116992773347090489),(1745,94018647244934),(1746,819740897712545809),(1747,1490998),(1750,1445681871819456526),(1752,1445673074652561422),(1754,122407096840658888262115334),(1756,851283146058317978),(1757,102816485294234),(1758,8302034753246746378385),(1759,4543715360910757142967413239840904),(1760,819708462119526425),(1761,133605831155925),(1763,8781442908838572466311),(1764,8781695141206178521257),(1765,8892402596458196713614),(1766,119311374639250),(1767,69520872399639044158505094),(1769,819708462119526417),(1770,8781695141208057569449),(1771,1013412731167154318),(1772,1094478076094660755),(1773,8117414157133615882380),(1774,1121529913046163637),(1775,9335169526511208620205),(1776,103366643761299),(1777,10551947455322220896270),(1780,532370741000900062143799582873),(1781,8191201148272062488730),(1782,1040455773166624934),(1783,98416425255046),(1785,1008859096914780185),(1786,16616688737389691836617105506075492358),(1787,8781438389294415822982),(1788,968361341193633882),(1789,71939609680754869359984774),(1790,242),(1791,11806208973588706598929),(1793,968374537145409671),(1794,9335061411529963667552),(1795,9335151502765642449052),(1796,5132053817913626361665721742885019),(1799,9187577545776375971992),(1802,963870386017198219),(1803,8486511180284925698087),(1805,716156463526002778),(1806,1860017436120891414),(1808,1139531665762648237),(1809,1035947225669755014),(1810,9187564047075276095689),(1811,138554572750960),(1813,927828394320977935),(1814,2064448),(1815,16913268832),(1816,16913121358),(1818,13577312602188029632529),(1819,16913399920),(1821,279794095989311702333623812110),(1822,12617969311018801094687),(1823,7932942225441410891910),(1824,279807093454708262015361998880),(1825,160949132097932079029763121166),(1826,26296202859679909463449614),(1827,282270278373146871828672757766),(1828,16912728094),(1829,12322934001327489499150),(1830,927828388952268815),(1832,9298086833846011830353),(1833,8191142586633432539271),(1834,71939498793112749145948328),(1835,8781496958631842013357),(1836,131957301805227),(1837,810742502202261534),(1838,98967590600768),(1839,824256600088977543),(1842,1099011915781652655),(1847,102816753819818),(1848,1071958427885191337),(1849,76473487157030168680571050),(1850,121510397894802),(1851,9003105604190109843602),(1853,8781492448434943377550),(1854,833262149740863630),(1855,138548934877277),(1856,8264857502583775559738),(1857,1013397337601654926),(1858,1116976276981891161),(1859,72846562326920966499369136),(1860,1085494518353567920),(1861,1860030631871332366),(1862,100949106403997718168330257),(1863,100952906816085069752877070),(1865,8191142586083341156487),(1868,8191201148272062488715),(1869,16175194339),(1870,1139547611231781052),(1872,1139544862250991788),(1873,6899802946929194852494),(1874,9298172445125053251740),(1875,1071953480082636839),(1876,8781442908838773792903),(1877,1071953480082710663),(1878,1004399485672153223),(1880,9335115476167445512380),(1883,1067475718978773158),(1884,12987016787981905813536),(1885,1013431425616298014),(1887,13577348635934797389872),(1890,65289410570967669760229521),(1892,1121528814205984944),(1894,1294366),(1895,279803768724178326555694850080),(1896,8892393620597372297385),(1897,72846193360510996046348500),(1900,1117024664621260968),(1901,794833976715789493584905240608),(1902,9150548930945954291766),(1903,1117024664621293736),(1904,1134975281925840971),(1905,7896134288640320413774),(1907,1071953480082833547),(1909,65289927187896921448718471),(1910,626464157735231702525732356240),(1912,1071984816164249742),(1914,255044967790932805512935505942),(1915,6936818041062713122950),(1916,15503966383),(1917,68917073752784360993030304),(1918,12987016787981637378080),(1919,9298194954321929101383),(1920,1008925627905581208),(1921,1094475325906346131),(1922,702614872478982169),(1923,1099011914909589718),(1925,9003105614086855344295),(1926,8265069165717538734161),(1927,4827778040735130712100415426609286),(1929,9335043396581698453678),(1931,711654513434615946),(1934,15973753047),(1936,76171477315281164759933111),(1937,1139543211641364653),(1940,1139541010403442861),(1941,124806650757288),(1942,8412557571359201657000),(1944,8412526040113757872262),(1946,13872496542763753201720),(1947,15101190319),(1949,123615100178952994481725446),(1952,9335174031210079502548),(1953,1094478076094898346),(1954,1094477526137757831),(1956,68916963067816319242567830),(1957,76471531802160003930112030),(1958,8560311685525890449543),(1960,279800745413397015364444094489),(1962,8781501455634198216843),(1963,828762948696760467),(1964,76473708765660331235483821),(1966,1040432681274720431),(1967,15973671119),(1969,1121521114201645228),(1970,1139513522210095258),(1971,75264635254996223537774744),(1975,846779546028318867),(1976,1026919682631098536),(1978,139103590678684),(1979,8486430115490425069607),(1981,85765866643483),(1982,1139547611231748280),(1983,1008919573410086987),(1985,963870386016215063),(1987,1089970077414260850),(1991,1085495067438088337),(1993,11437373169657520111647),(1995,1835104),(1996,11437787536558037327910),(1999,8781501455634198249638),(2000,11806425149670160719904),(2001,9335174031210146365609),(2004,968367938397724810),(2006,23878056036510077672480790),(2008,16711983320),(2009,100953791849970842697588750),(2010,1080965627274182828),(2012,1099011913835569335),(2013,1076485117055426698),(2014,3427974836415235819003942357270562),(2015,8744797145060078903469),(2017,8781442908838773768327),(2018,6457081089160232771719),(2020,16913186902),(2021,747804643539490373091471999016),(2022,8191201148272062488733),(2024,601710797078850408706309669009),(2026,76472970648195005167239307),(2028,8892402629996791070865),(2029,1013428677307007121),(2030,1094498968627724434),(2031,1035927981732978822),(2032,1071953480082833423),(2034,117570471175457090184601610),(2039,10588867983211292459033),(2040,9150404794861318774800),(2043,8412728729588269785233),(2044,1139547611231649980),(2046,299615645461932311582263738393),(2050,9335137999114659856584),(2051,122406174417886809864421391),(2052,1139544311153205436),(2054,76472970819354883301900448),(2055,1292559484488859662),(2058,139104060121269),(2059,792356585258722879859044245536),(2061,76473745663674069051441309),(2062,103916131229862),(2064,931043344219167655751412285492),(2067,8892380107599735521449),(2069,16913465464),(2078,26296202859679909463449626),(2086,2064508),(2087,252),(2088,160950340765492773027376709649),(2092,8781438401939000901767),(2093,1121528813870096557),(2094,1071952929924194439),(2100,5756032719373581115408),(2101,846779546229653676),(2103,9187550532425552830630),(2105,139104932954300),(2107,138550679789622),(2108,26296534923593984359268377),(2109,75264635291046463315312792),(2111,8781492448434943303822),(2114,16912678936),(2115,10551893420373096783894),(2118,1139547609419391129),(2125,136904835883177),(2126,1753174),(2134,76473745663667471444754604),(2143,1139540460647669941),(2144,289712426013869455805281026054),(2145,10469728284),(2153,1687630),(2154,745536),(2155,64)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18424bcc97913d5 0x174626c808d0ba2 0x13fc45682291111 0x26a64b889d489ff) (w 0x26d626c8ad51909 0x26ee19f833d09bd 0x1792460c4a51181 0x8542c945e596b6)) (q (w 0x26fe4d788ef114e 0x33fa4e2cfb117c5 0x193437249c78c02 0x1a5c47f49c98e36) (w 0x27264e4856e8d2f 0x335244dc20d1135 0x188a36dc6db08e2 0x220a4e6c5010486))) (q (q (w 0x220e4c088ef042e 0x27aa4e7c44d1539 0x89c4ea499f933e 0x23d24e8c985119e) (w 0xa744c388d1041a 0x2adc7cf874c853b 0x3cac1d486df1f7e 0x51c24d82950ffa)) (q (w 0x17e43ab800300ae 0x1ff657d81e280af 0x18e45ad85670cb1 0x247231cc7570c6e) (w 0x2154810491d80f2 0x27f62178d4a93c3 0x221a4ffc1551a01 0x89c4674a038446)))) (q (q (q (w 0x9e401b4a05930a 0xe744974a07814a 0x18ac6be85f70dce 0x2b9c33a847b185e) (w 0x1bd438d8fb11646 0x13fc2bb898688f7 0x2a3c3b686b88aef 0x1ae609187fc8bef)) (q (w 0x26022cdc59b15cd 0x367c20f40fb81f6 0x119626b84649413 0x3ee307860d01f6) (w 0x88c44f893710dd 0x87c45e4937843e 0x226e4cd889b113a 0x265a4cdc2c50c9d))) (q (q (w 0x34aa507c8e1041a 0x3a2c3ee4a178326 0x20c459a4a1b811a 0xa0443d483182a6) (w 0x12342e84a21911e 0xd5c167886a8ba3 0x1a9c135862e9447 0x28964908d768c5f)) (q (w 0x288e1f78a2307d9 0x21fa51bc2971b8d 0x17464c0898f0ba2 0x2fda51ccaa71269) (w 0x95a51dc29902aa 0x3d0c697806f034e 0x28fe3008b70947b 0x28fa529c5f90c4d))))) (q (q (q (q (w 0x2d2455a4a3f834a 0x29860d3825a94b7 0x3ee4147856917ed 0x29a626b8a1494cf) (w 0x29ae357828b20dd 0x1abc22a82970cc1 0x69c12b83ea94db 0x24845128a6f954e)) (q (w 0x8b43f68c8894ff 0x26044dc8951114e 0x6a453047ed935e 0x12e42468a6894c3) (w 0x1a5c7204a698976 0x3d8c14783a28d2f 0x6a45374a8986b6 0x184459985d094df))) (q (q (w 0xf601e800c8ba3 0x421a537ca6f1471 0x258447f88b50246 0x8d611a8fcc951b) (w 0x32da548c2d504ad 0x2a5e20d831b07ea 0x313a54dc3b517e9 0x3ee2550c53b0a82)) (q (w 0x2582556c53b0a8e 0x3b3a506ca0d0502 0x3d9a558c22d0766 0x14ec2a38d311812) (w 0x2ae6045887c9567 0x291413e876913c1 0x1e543fe83fd07f2 0xed46958123134e)))) (q (q (q (w 0x172c4da427d841a 0x32424f0cc6b0432 0x1cc45054ac18bf2 0x1f845cf80d69587) (w 0x210c0d683ec958f 0x15d42268731105e 0xe5c1a5811f0dce 0xa04563876b1556)) (q (w 0x4354277862b1586 0xc845748b9e89df 0x276c44382811593 0x287427789850b7e) (w 0x17e436d823b1722 0x26942cd8ae70bd6 0x1ae2277c207209e 0x236447e88b30326))) (q (q (w 0x1ae656182810e62 0x3b3418d87b50605 0xd2c37387430da2 0x1dac54d8aab0cc6) (w 0x38ac5618ac70502 0x294c43386b9139a 0x17e456982070c56 0x2bec84346b9876a)) (q (w 0x27345648886958f 0xa0456381231156 0x1ae447989db0136 0x81c5298867076a) (w 0x435c50e85f915a6 0x13e443390d309de 0x17e45738ad30bce 0x294c56089a50b36)))))) (q (q (q (q (q (w 0x13be6d3904f1466 0x2eac448834b1231 0x24dc0d68bfd0646 0x263c459882f142a) (w 0x16fc29846b991b2 0xc8c5d58bfd0696 0x37e44558b37126e 0x1cc4467898513be)) (q (w 0x219c36d89c70d72 0x112c2ba811f1df2 0x38ec50a46b98bf2 0x38ec4ef491991b2) (w 0x26c48c8731119e 0x1ae486b8ecd076a 0x15d408f8ef910ce 0x147c50e85f90896))) (q (q (w 0x2694573859b0bca 0x13bc86985e70bd6 0x369c8278a330bf2 0x188c11d88908d73) (w 0x188a49bc4d109b6 0x21d2560c5010476 0x22443328937043e 0x23645058a151166)) (q (w 0x211e196884690eb 0x277c44386650446 0x21d439888cf13b6 0x2e445608a1d21ae) (w 0x2b9c2f585f90db6 0x1b6e82789a50b36 0x22cc4e688471121 0x8340c9866504fa)))) (q (q (q (w 0x236447e8a0b142a 0xed4398892713ee 0x287486a85f90da6 0x22c1968b5490eb) (w 0x190c3458ebe926f 0x1f8c259883516d2 0x28246628b550fba 0x1e52259c665076a)) (q (w 0x35fc0f3884917ae 0x1e143f046438246 0xfe4088841b02ca 0x1d6c3ba87610076) (w 0xc9c1958643012e 0x6340c789370966 0x275c455812304fa 0x199410683b51236))) (q (q (w 0x211c443403b93c6 0x834332803b139a 0x23cc4ed89df076a 0x233c4ee89e3130a) (w 0x4d436986db10ea 0x13bc56c85f90e6e 0x2b9c22f859b21a6 0x369c82786b9134a)) (q (w 0x4463008c908077 0x24404b81290ecd 0x16346f181e30fea 0x27ac51681930b12) (w 0x1f7449389f711fa 0x329c18d841f0e62 0x124c25284a91182 0x4a46734165876a))))) (q (q (q (q (w 0x378c0e78611025a 0x1f945168acb03c6 0xf020e7c1930fba 0x1efc268832f0136) (w 0xa8c339879f0d9e 0xff41fc8d3708de 0x73c20f841b07ea 0x64c4da88911a92)) (q (w 0x249c4fb88fd13d6 0x151c1c783570e62 0x1ad40b285f50a4a 0x173c56c81110d4e) (w 0x435450e90c3076a 0x413c088829d134a 0x596869803b1466 0xd9426c89bb110d))) (q (q (w 0x291456590210c22 0x1fcc3f087e510a6 0x198c2c68589083e 0x23043648ca70636) (w 0x173c24984a50952 0x2a9a0e7c9d7133a 0x11544dd827d9dce 0x15c42b988870006)) (q (w 0x9e408f84d91d0a 0x2aac1ca86110c1e 0x1f743f28af11596 0x278c1da89d50d4e) (w 0x40821b2c3570696 0x208c2c68a450cd6 0x1344379861114b2 0x1da4367884110aa)))) (q (q (q (w 0x34dc26f82a30ce6 0xc6c1fa83fd07f2 0xd5c1b2841f0836 0x14ec2a3838f0a82) (w 0xed40e785f50a4a 0x233c4f1898513aa 0x434c0b289d71236 0x1ad43538111053a)) (q (w 0x413c39b86d30b9e 0x44631f803b1466 0x1cc450a8ecf13d5 0x3be44334165876a) (w 0x73e30085cf02ca 0x1cc446c822713d5 0x3be449f41cf839e 0x277c4ea82271d9e))) (q (q (w 0x28741da81cf119e 0x434c86b86010b9e 0x1d820e7c1110076 0x106c193832b07f2) (w 0x2443f38fe5083e 0x3ae467683c11056 0x23f450a819309ae 0x1cc449389f711b2)) (q (w 0x435450e83b50a26 0x7921b2cad9053a 0xd3c0c58aab0f1a 0x1f0412b80e71bb2) (w 0x32dc3b08a3705aa 0xcac1fa83f9110e 0x106c18d832d064e 0x1f9c54187d1083e))))))) (q (q (q (q (q (q (w 0x3ae449f882b0d5e 0x277c4ea83b51d9e 0x233c4f1898511e6 0xa7436989d71236) (w 0x4440e790d306ca 0xec51981350b9e 0x1f6454d40e79b4e 0x3bc2c48b7e8223)) (q (w 0x199c30780990126 0x2b2c1818aab072e 0x1f945288af11536 0xa0420f87dd0fc2) (w 0x358c4174093876a 0x32940f580a3013a 0xb041358c1101ca 0xc8436886871122))) (q (q (w 0x124c2e780930636 0x219c25584a9094a 0x263c50c89f7124e 0x263a04cc7311416) (w 0x1cc40e7c8d9044e 0x26628980990783 0x28c04e8d631151 0x9ac60882cb194a)) (q (w 0x1b4434388870582 0x89c049831b0642 0x278c4c289db13aa 0x2644eb891b119e) (w 0x434c56c84931466 0x27f446986ab10ce 0x17d425284a9134a 0x173c827862b19b2)))) (q (q (q (w 0x1e5204cc0e70076 0x24c6f1831b0222 0x23f4505809b0502 0x1cc449389f711b2) (w 0x44656c8a1d0a26 0x106c18283f9058d 0x198c54d87e10f6e 0xc7c09681290da2)) (q (w 0xa040498ac70636 0x276c4ea83b50136 0x233c4ee89e311e6 0x435c08889d71236) (w 0x2b646d38099053a 0x234c355886721a6 0x124c2e789a513fa 0x33642fa84a9094a))) (q (q (w 0xec82780e70c56 0x22cc47388908127 0xa6c4338a57065a 0x19941da816509ae) (w 0x28644c78a0b142a 0xd9430085130e62 0x16342c481188133 0x291420d871507f2)) (q (w 0x208c193832b0fce 0xed475c829b1056 0x276c4ef89d50cca 0x26446789e3130a) (w 0x1cc40e785128133 0x17d4249809913a2 0x434c827862b19b2 0x173c01d80e70126))))) (q (q (q (q (w 0x48c563403b9b4e 0x22f411188728127 0x1f841408a9a8133 0x3b3c54789e9146a) (w 0x2a5c20f40e7876a 0xc0c04d8ecc8223 0xed420f87dd14a2 0xed476787788233)) (q (w 0x434c6488f97143a 0x413c01d85ef0b9e 0x5966d38ef910ce 0x1f445cf8bbd111d) (w 0xd2c28c882b0fce 0x28fc6f583ed0466 0x413c20685cf034a 0x29ba0e7c3b510ce))) (q (q (w 0x1244e780e500f2 0x224455788b3047a 0xc6c190811f0246 0x282c1408119158e) (w 0xed4313886711fa 0x273c48e80e48467 0x22ac11e80490a3e 0x48c4438aaf1e92)) (q (w 0x2b1c18d8321023e 0x276c47982810232 0x3e5c0e782330e62 0x331c2f785f3076a) (w 0x219c827840d1636 0xec8698a1d0c4e 0x22ca0e7ca3302ca 0x22aa119ca0b14ae)))) (q (q (q (w 0x8cc39889db14ae 0x28747cb877909ae 0x39c3bc42c19722 0x29fc4338a1d0b9e) (w 0x73c86982c1139e 0x2c6c66385ef0be6 0x413c01d8a33081a 0x3b32073cda702ca)) (q (w 0x240a0b2cf970436 0x23a20e7c9f10436 0x592160c9570436 0x28cc20682071f9a) (w 0x413c01d85ef01ce 0x3adc0ad40e7a1ae 0x19e42228009059e 0xa5c5368f4d0ce2))) (q (q (w 0x56e2068b1b14fe 0xc6c190870f037d 0x59408c8a1c82cb 0x1d5c338865f04f2) (w 0x2a3208cc44b0c02 0x164c767882b1506 0x367c30081191f2e 0x219c00190d31b4e)) (q (w 0x172c3c0411982b6 0x1ffc0f284b700ba 0x184441588211506 0xd2c60d81291f2e) (w 0x1d0c1d586e71d9a 0x334c04382c309a2 0x3f0c14480450d9e 0x377c004867f0672)))))) (q (q (q (q (q (w 0x18043ab81350b9e 0x116009862b19de 0x1de439884d70465 0x2a6c503889080bb) (w 0x3ae433289e11046 0x3b343988a151416 0xed402e81450086 0x4bc20d405d889a)) (q (w 0xc9c19587e7148a 0x3ae414d882b1046 0x246c4ed89df0cca 0x28741da805d13ae) (w 0x6c439b80451f2e 0x4d408c90d314fe 0x39c3008b1b198e 0xec82785ef081a))) (q (q (w 0x1166d385cf1466 0x22cc02ec2810125 0x22aa049c8fd1416 0x1cc44ed88f300ba) (w 0x367c8698da70126 0x46402288670006 0x331c30085ef0b9e 0x28cc20680e71636)) (q (w 0x22022d04f0076 0x18ac83f8cef20b2 0x1d5c53f815b014a 0x23d202ec40d1636) (w 0x174001849912e6 0x18042f780451546 0x10340738b1b198e 0x435c827803b1466)))) (q (q (q (w 0x11627289ae8077 0x17645987311155 0x812049c59d08f5 0x34fa073c1ff1146) (w 0xef447a4119856e 0x23444f589ed1112 0x38d486b412f93aa 0x21c21f89b51a4e)) (q (w 0x3df430486630622 0x59620d90d682b7 0x1f9c5b4815b0756 0x3ec766882b104a) (w 0x46414e812f1126 0xaf47be40fba1a6 0x46407d80e500a2 0x157c43580e7048a))) (q (q (w 0x129425585790b4a 0xfd420583e3086e 0x381c70485f5138a 0x399466c8ddd0dca) (w 0x189c77c87590c56 0x27f437a8a330b9e 0x39e827803b0126 0x21ac13280a30495)) (q (w 0x102c10284d503fe 0x38244978e070abe 0x2a8459e8ddd0dca 0x27f437a86a71d36) (w 0xec51987591262 0x150455940fba09e 0x56e05182648233 0x3ed415e80df013a))))) (q (q (q (q (w 0x8ce3258f2b1efa 0x157c10284d502b5 0x2cf43728e0910d6 0x24c41258e0f0466) (w 0x1bd4703840b080e 0x2ffc2e8898482b7 0x92e35d85291126 0x3dfc27f8a1b07ad)) (q (w 0x261c4f688891e1a 0x15e43f6824b13d6 0x8cc7be871b0756 0x1acc43386f50c96) (w 0x24bc2af81fe8467 0x56c11986e51c12 0x1d643bb80fb0d66 0x101c1fa80e70b9e))) (q (q (w 0x129437a8e070816 0x28cc08c85f50956 0x3ee827803b0126 0x21ac33e8ed11ef9) (w 0x56e63f862b167a 0x1fb4072824b025d 0x3df42bc8fb5057a 0x219c37a86771812)) (q (w 0x2ac44574233848a 0x38146b380d91366 0x36620584071cba 0x36411986b30eb1) (w 0x129425580fb02b6 0xfd43a484070816 0x24c408c8e070bea 0x24c37a8a330b9e)))) (q (q (q (w 0x39c433904f0076 0x2cf40eb8e0681b3 0x1bd4519862b1542 0x39e4fe904f0076) (w 0x102c07dcf2b0b85 0x39c4e4853b1c0e 0x3ec45918c09079a 0x28cc04980d90b4a)) (q (w 0x24e827803b0dea 0x1b943158a6b0465 0x56c604855b0ac2 0x102c25284ab055a) (w 0x17d41fa8749080e 0x1bd42e781191c0e 0x3662fc8f750c02 0xb3c74e82ef196d))) (q (q (w 0xc60482ad0816 0x3dd406c85a5211a 0x24c3ab85f90c02 0x413c01d86f51466) (w 0x9640d481d08127 0x30bc4e7816d02e2 0x1d5c65b800281b3 0x2cf4497835f01b2)) (q (w 0x177c72c862b05ea 0x19d433d901b1d42 0x103458d8d0b0e36 0x331c2f985ef0dea) (w 0x17bc69a840d1636 0xec04985f30be2 0x368a01dd04f1466 0x166c6978f4313fe)))))))) (q (q (q (q (q (q (q (w 0x212c31e884315ce 0x246447e40938af6 0x1cc44a740d9931e 0x13ec71586bb01b2) (w 0x101c79582bd090a 0xeac5ed889b1d42 0x33ec433811f028e 0x355c41885750dba)) (q (w 0x112c2f286550c96 0x3a6c573859b1476 0x24c31b862b0c5a 0x1d64556904f0bd6) (w 0x2f6a049ca330076 0xb5c0d78f451bd2 0x34bc7a1806f110a 0x3a6c2bd884b1086))) (q (q (w 0x26fa06cc7590c4e 0x26f44dc88a7085a 0x1bc7a140e79302 0x174474241199a5e) (w 0x4bc44986bb0496 0xa7412280e701ca 0x33ec15b82bd078e 0x101c2058f0b001a)) (q (w 0x219c08c83f50e8e 0x3be451d883111ae 0xd6c82785cf0a9e 0x12ac25284370eb2) (w 0x24c06c8aad0bea 0x235a073c03b1466 0x212c70188430232 0x153c073862b0d66)))) (q (q (q (w 0x28cc06c875906b6 0x194c5e440d98076 0x147c09c857b0c52 0x364003800b0a86) (w 0x24e01d87590126 0xcd47ae90150559 0xf64419826681b3 0xc85f82ad1faa)) (q (w 0x1b2451d867301b2 0x2ab41ad88c111a6 0x129430085f90eae 0x172453a40d98952) (w 0xa5445f8bf70ada 0x299a073c6010eae 0xd6c5958fd50e8e 0x56e1ad8caa8273))) (q (q (w 0x28e40ad814d035d 0x15c07390bf0272 0x27f47ba86011476 0x2ab42fc85f50952) (w 0x34bc08c81ae80af 0x18ac2bd884b1086 0x27f42fa80d900ae 0x24c2fc86011eea)) (q (w 0xec5198aad209e 0x2f6c00189ce80af 0x380c7a2843b05ae 0x28f47a18b1b0232) (w 0x15c2f985ef081a 0x413c519835b155a 0x28bc7d040578076 0x3caa06cc1e30127))))) (q (q (q (q (w 0x464203840b1512 0x147c0ca8a3b04b6 0x65431586f51f72 0x413c01d80571466) (w 0x15e4a480988077 0xea4701814d04ad 0x1d5c7aa87a68133 0x4e6192886681cf)) (q (w 0x23a20adcafd1a71 0x13e20b6cf830db2 0x2b140ad41d18c6e 0xadc1ff41d78dea) (w 0xbbc38d87210df2 0x3ec43bf8e250cf6 0x92e37b8c088467 0x7445738bd90465))) (q (q (w 0x17ac65086371d36 0x2b9a0e8c6f50bce 0x16747d8871b0cf6 0x23ba0e8c6f503a2) (w 0x8ce4d589511c8a 0x272a14dc02d0541 0x221a163c48d1f66 0x22c0f342f5a0d2)) (q (w 0xd9604481e6864f 0x37fa1dec07903a5 0x188a0c8c1911b62 0x5546c6442d8f26) (w 0x26c25c44378bfe 0x117e5a48e4a887f 0x107a23dcc2f0d09 0x1aac6e544999db6)))) (q (q (q (w 0x22480781e68957 0x1400581588967 0x741538df489ab 0xc0c18080ed00b6) (w 0x2a0c3b881e703ca 0x1a9c611405b86de 0xdbe2ff844e854f 0x1f9c20f805b0839)) (q (w 0x59c07481e280b7 0x72406e40e98242 0x60c09e88168243 0x187c5ab81808393) (w 0x139626b8d28889f 0x28b452287dd1971 0x1f7465d44ef8f2a 0x107c1b1841c89ff))) (q (q (w 0x28b43dc87dd0606 0x26c0f2864f0f2e 0xecc20d43638646 0x146626b8b428a27) (w 0x149637987c7069d 0x14a61218c290c49 0x3ee431683830649 0x2c142aa45419832)) (q (w 0x15ee04f907e8a87 0x163639180b304b1 0x4061ac810107e5 0x321acca81112d) (w 0x164e16a8e7b176e 0x15542e1c6ef0de1 0x174634884c68b97 0x1d5c043809b0271)))))) (q (q (q (q (q (w 0x179621e8c3a8273 0x392304c37f0e9d 0x3c3a314c2eb05e2 0x3dc2321c00d0012) (w 0x3452325c3cf079a 0x367c49d46679cde 0x8ec27d86208cd7 0x17bc120861e8cf3)) (q (w 0x8ec560900c8cf7 0x1a2e569900c8d0b 0x1a461c7803b1da5 0x269a35acb471bf9) (w 0x261c4ab88ad16b2 0x1aac19a8e568d73 0x48c1098a8a8db3 0x1a162fe86848db7))) (q (q (w 0x8340478fe503c5 0x1bc610989a6811f 0x434a37bc2870e75 0x17b4312473b8bf6) (w 0x1f4072804902fa 0xdce1b9898082fb 0x4962c381250aa9 0xfaa312c32d0d79)) (q (w 0x3bc432d475b881a 0x5be3ab8ce102de 0x6ca3b3c213182d 0x12da0d9c35b1eae) (w 0x1aa436642c7858e 0xfc07144b789ee 0xddc83544f7814a 0x17b42d4477186fe)))) (q (q (q (w 0xe0c1e945a98f22 0xac0c045ed8e32 0xfc07280e30386 0x1dfe3ee8a8e8eeb) (w 0x1e0633986a70d9d 0x1c5420f86b70c25 0x28b452287dd1042 0x44c0e946b78f2a)) (q (w 0x1f7451690868227 0x1ede2a4811c8f27 0x23da326c64d0e35 0x8d238dc2d7194a) (w 0x21c55e42358bfa 0x1f1e167907f0222 0x36b23f9d05b0db1 0x205e1918a8f0136))) (q (q (w 0x6e2411c1090a41 0xc4a1bcc35706f2 0x2c8a14dc3150536 0x8e457248319a1a) (w 0x21062fe80029067 0x3fdc57385af1399 0xbbc74e86668b5f 0xa5c391466785c6)) (q (w 0x9c43808ea0908f 0x179c3388e868e03 0xaac41e467195ce 0x16a611f85a8907b) (w 0x1b2418d86631495 0xd5c73b48538d9a 0x4b479d48758b32 0x254a442c1e503ce))))) (q (q (q (q (w 0x24941f5477b8ef6 0x148244bc4071eca 0x228e1f686ed095e 0x208a457cd090da1) (w 0x2d9c80248238a76 0x1ba415b85390d96 0x1bd433e8f7d168e 0x3a6c200906a8cfb)) (q (w 0x7a2200c35704e2 0x261245ec8f3150e 0x2e844ae48c1952a 0x1c9c37948d792ca) (w 0x154c29586d500b2 0x184a02cc8551012 0x2edc15045538b06 0x103482742a18632))) (q (q (w 0x19ac0b68b548dab 0x13342398d4e91cf 0x86c4c844738996 0x246655b8ea091ef) (w 0x32ba43bc20d10ed 0x28c420d491d8a1e 0x36243158c18924b 0x24be16a8cfb052a)) (q (w 0x25a2498c9931309 0x231249dc97b076a 0x252646787358e6a 0x23064b689311181) (w 0x6764ef819d12ed 0xbfa234c469130d 0x11e428642ff8646 0x1564293851a88f3)))) (q (q (q (w 0x1db4629450d8aae 0x193c1ef8b8c8a37 0xf846d8841c87bf 0xf7604d83df07ba) (w 0xf721efc0610105 0x118c4a943dd8646 0x135c30886130972 0x118e28d8fa087c3)) (q (w 0x3b1228dcb410c25 0x30842834527847a 0x193e1d98e428a0f 0x1db62f7823f0c41) (w 0xfba4a7c3b51739 0x2b3a4b2c40d034a 0x84c6bf4107820e 0x12045e749738766))) (q (q (w 0x266a240c17f0306 0x264e29883eb0316 0x62c1fa809303c9 0x24e19185311326) (w 0x184c233877b0029 0xc0c25c80cd0c22 0x29443ff877d1596 0x13643ee87e30fca)) (q (w 0xe861d08954802b 0xe82233c40d192d 0x1f7420f83ab0766 0xb4190830114a2) (w 0x2cdc16581f3058a 0xb2e04383ed07d6 0x16fc4ed84d116d5 0x2b2c1808a850c26))))))) (q (q (q (q (q (q (w 0xe863ee87e514a2 0x30522dfcb051969 0x214a3bdc2151d0a 0x17bc4ea4993876a) (w 0x4824cdc93112e2 0x17ec00141218382 0x26ee1d98396934f 0xf5a1b2c21706c9)) (q (w 0x26fe190808915d2 0x11a24e2c33510d5 0x22b447a84698426 0x360c6be49c9906e) (w 0x102c71049cd95c2 0x19b44f649d18bd6 0x7860f088f48cdb 0xa7455181a90779))) (q (q (w 0x3c344f643bd840e 0x78434b49e19126 0x23bc47a88ed120a 0x6a42ec41e191fe) (w 0x1a5e2fd89cc8bb3 0x27363ab8f5f0075 0x27fe1e4828f19f5 0x1abc5878bb51e2d)) (q (w 0x286e26d84b8940f 0x28be1588b7d1ee1 0x160c518c1270aad 0x15962b28e22946b) (w 0x20b672a82871059 0x1276267849d0999 0x2b843108c7315cd 0x13ce35484f30bc6)))) (q (q (q (w 0x28fe3ac86a921a5 0x292e01a803317ed 0x1cca016c02d0b89 0x2bca2e2c10105ca) (w 0x36d44d64a578b0e 0x244c4cc88ef03c6 0x3cac5934913823e 0x2fe41728a2f1333)) (q (w 0x299e1bf82b106b6 0x38b2537cc8f0fb9 0x95a537ca6f0836 0x229253acf430e66) (w 0x1f7420d899517be 0x2a063ca8a2d148a 0x4142e28fbb1831 0x34ba542c00b0202))) (q (q (w 0xd6c1d283a914ce 0x18b432a887894cf 0x2a141d48a67095e 0x18aa542c35b000e) (w 0xd6c1d487590caa 0x1c642ba8fdc8cab 0x292c542840b0442 0x1b9c1c1863d0012)) (q (w 0xd6c1d483a50562 0x1d442f980a68443 0xf643848a9d1bd2 0x1acc3d184370e32) (w 0xa641108f430f7a 0x299c3ac8a851496 0xe0c31e83a90562 0x8861ad83a50dce))))) (q (q (q (q (w 0x1ab421bc40b1c61 0x95443c8f310232 0x1d645428a3f0442 0xe0c31e83a90562) (w 0xd6c1d286550dce 0x3d0c21b8f308443 0x88418682930d62 0x1954373863d0706)) (q (w 0xd6c1d483a50562 0x33b45d742218eb2 0x29f427685d91c92 0x15ac53784c709a2) (w 0x99c0ac807100d2 0xeac1e5889b014e 0x315c60c8c8d1e42 0x1ac435688670c56))) (q (q (w 0xfd408f8a85086e 0x24a40c5827304d6 0x9c4205835b0812 0x53c0a9819e861b) (w 0x1024494830d035a 0x2a141ad82710816 0x3994785829e833f 0xa7e1368387203a)) (q (w 0x23243ac86ad21a5 0x1d641108a8502a6 0x1d645428894861b 0x41444c3438786b6) (w 0x13b435d888911ea 0x219c35984c714fa 0x15ac31e810d117e 0x18ac60c86e7032a)))) (q (q (q (w 0x1a420a889b071e 0xfd408f81a900e2 0xa7c1868a3f033e 0xe1c0a3835b0eb2) (w 0x36443344158442 0x245444f86b10426 0x1054488881f0fb6 0x28fc0c58387028e)) (q (w 0x88408f8759150a 0x2ec206cc30d07ea 0x9e467d83c9021a 0x21fa086cb8d02d6) (w 0x16ac08688ed0966 0x131c53e84ed0d76 0x43608f81590ad6 0x3dc408681471fb9))) (q (q (w 0x30643738c8d0c7a 0xb5431588670d66 0xb1412b806b00e6 0xfd454280d917f2) (w 0xc3451f8221033e 0x3661ad8759053e 0xb1448987ad1f95 0x78c04a818b17f2)) (q (w 0x84c5168a51157e 0xf1c20c88a70fba 0xa8c1478cfb0756 0x26044d988ef0646) (w 0x1abc35688671372 0xe2c14f80d90c7e 0x67c1fa811f06b6 0xc3451f87590442)))))) (q (q (q (q (q (w 0x4362e1812481b3 0x1f742c38b0515e6 0xf241098419137a 0x23bc45389ab0646) (w 0xeac4dc89811366 0x5663568894824b 0x2a141ad8867024a 0x295c4de41259e8a)) (q (w 0x26ac37783c90426 0x2bb44d988ef114e 0x49417c86b11cca 0x50c0aa83ab06fe) (w 0x67c18680d91e8a 0x1d6451f835b07ea 0x18b40dc40d98442 0x29d40aa875906b6))) (q (q (w 0x49611080d90232 0x554542835b02b1 0x84c520876682b3 0x23bc45389ab0646) (w 0x219c0ac89b91302 0x5540a783ab024a 0x62c53a8f450286 0x88406c8d2f0232)) (q (w 0x2a3a06cca3f0eb2 0x16c40241259492 0x5661388e7280b7 0x1a8a0cfd0271d0d) (w 0x24a0dcce5902b2 0x350454740938136 0xa7e19b8ea68443 0x35a2186c5cf14bd)))) (q (q (q (w 0x14541d1438789ae 0x28544578890882b 0x78a21bc3230642 0x6dc20d44b38d6e) (w 0xf2420a45c382ce 0x2c94642428d851a 0x1aa42624415865a 0x413c43a874e898b)) (q (w 0x1664315825b1476 0x37f408c83831096 0x176649783a48b33 0x37f47a1906b0b32) (w 0x101c827459984e2 0x1fec2aa45998b32 0x64c0f146559396 0x195471f89dd11fa))) (q (q (w 0x106c3ee8a2d160a 0x413c20688d9043e 0x33ec1d583c71166 0xfd44ff828f1432) (w 0x299c08f82e508de 0x263c0028dfd07ce 0x3b4c35946b78a1e 0x5d43ac84b113d6)) (q (w 0x15a40ca874701b2 0x27e47ee904f0abe 0x24d4005800514ce 0x37f43158c8d0dce) (w 0xb9465285990d6e 0x43a0bac3e7126a 0x1e3c58c875f0bae 0x162c2c887ab0f52))))) (q (q (q (q (w 0x2bcc00d82850fbe 0x87c0b58531083e 0x1d1437d88d9086e 0x413c4ee88b3081a) (w 0xeac1e382b7057e 0x27fc1478a1919f6 0x3064377862b0c7e 0x37f44c781751f72)) (q (w 0x27e449389f70716 0xb1443383f51342 0xa8c1f3893500a6 0x43e2cc82e508de) (w 0x23f40d6814f105d 0x106c3ee8a2d03c6 0x2fdc10f811f0202 0xeac1e382b11166))) (q (q (w 0x5d66fe8bf90316 0x226c21b8fad01b1 0x1d142b4814711fa 0x1b9c6468fdd035a) (w 0x404315882f1832 0xabc14782b5023e 0x3d1467d83a504f2 0x263c23788d902ea)) (q (w 0x2fe4827840b081a 0x27e46fe8867021e 0x413a087c3f50b32 0x33ec143846f0816) (w 0x5d608785991bfa 0x6b40d488bf209d 0x281c39c41959bfa 0x12bc0d381ab0c56)))) (q (q (q (w 0xbac23741a79bfa 0xb41498e7d0622 0x5d40ca81a7105e 0x16644fc8dfd07ce) (w 0x143c32a4175821e 0x1f743778b051f72 0x84c3fd841b15e6 0x2644c78a191166)) (q (w 0x28bc1e483c711fa 0x24bc23787b10756 0x2fe408f82cf05aa 0xfd4087817514ce) (w 0x43e2cc89f91bfa 0xb4109891d0a81 0x29d44e587fb11fa 0x26450c88b30f62))) (q (q (w 0xf241e3898f17ee 0xb3c2ec846f050e 0x3d0c08c859913f2 0x37f40878d2f0316) (w 0xf6474e904e8133 0x46453a81431bfa 0x12dc4db41759bfa 0xbfc1828a150136)) (q (w 0x26dc25b8a14832b 0x1ed43ee809b151e 0x26fc448819514a2 0x413c2808eb0832b) (w 0x22cc46c889102fa 0x258c109820d042e 0xeac4fc8195040e 0x4643ea82c5131e))))))))) (q (q (q (q (q (q (q (q (w 0xba40ba8bf704f2 0x219c835826b1e86 0x37f42cc810f0132 0x3f746f483d882fb) (w 0x95c74e82990c56 0x5f447e81ab209e 0x34bc2cc817517ee 0x41ac174826b0232)) (q (w 0x37f40878f430132 0x3d1453a83a48133 0x37f408781190132 0x43e08c8a748133) (w 0xa5408085c505ad 0x362460c862b04b6 0x26c3a041019bfa 0xbdc8274175841a))) (q (q (w 0x37f408783e70c6e 0x3dc20bec28f0202 0x5f437383510c7a 0xb941f38cfb051e) (w 0x37f47a283a5021e 0x6565548fdc82fb 0x14840ba856901b1 0x1034467898511e6)) (q (w 0x30646468195209e 0x1ac433817d0c56 0x1cc416283e705aa 0x43c08f82790132) (w 0x33ec1d281010016 0x9120bacdfd1e8a 0x36c06f814709f6 0x18ac4438c8d1fba)))) (q (q (q (w 0xabc159828f0f06 0x22fc006898510ce 0x23cc4ec84070816 0x2b6c0348063209e) (w 0x2c0ba8bf9166e 0x47c08783f50202 0x37f47a28cfb074a 0x18e04c873107b6)) (q (w 0x23cc4c289311249 0x2cdc56d83f50203 0x26520bac18b07b6 0x260c1e48a81021a) (w 0x1f7420d8e5d114a 0x78c3ca8a2d15fe 0x172c389410d8756 0x1f842c38b05148a))) (q (q (w 0xf2420d89030fba 0x227472d88f111da 0xeac205889b021a 0x106c4cb410d87ea) (w 0x82460b8a2d0fba 0x392447089d31176 0x2643928dfd021a 0x1b541fa80630756)) (q (w 0x5d40aa8143029e 0x3d0c5fc8e6f0316 0xeac04c87311bfa 0x1a8a086c11f00c6) (w 0x2d3c3a986c31db2 0xb5c31588751b16 0x9c437e8cdd078a 0x292c002806304da))))) (q (q (q (q (w 0xc920a7cdfd005a 0x5f618582b71332 0x6560be8d8b1fb9 0x14031839f05ae) (w 0x53c6fe802d000e 0x4340aa83e7209e 0x50e0a1806317b6 0x3a740d3c63b0f79)) (q (w 0x413c0a78143051a 0x5540868dfd07ce 0x24d417281948287 0x5540a18d2f16fa) (w 0x37f40028007005a 0x50e0868063073e 0xb5412b8a850eb1 0x2d3c2618604829f))) (q (q (w 0x18ac7958325057e 0x1d5c46d814d0c6e 0xe7c16a814f04ae 0x43c172806306fe) (w 0x5360868dfd0286 0xadc15e8b6f110d 0x23cc26f89850f16 0x9140a68867126a)) (q (w 0x47c1d580990e62 0xb941f3806306fe 0x50c087840d021a 0x1e4c20d414d9bfa) (w 0x17e4479898501b2 0x1cc4433893509aa 0x47c03183ab0132 0x50c08783e707ea)))) (q (q (q (w 0x345a0aac10d1bfa 0x23cc4ec89850272 0x5540a78f3721a6 0x264398889b029a) (w 0x4341cf811f0756 0x1034031837f07ea 0x5366fe8143021e 0x295a0a7c9991ee1)) (q (w 0x1744c289e3043e 0xfd437788cf1382 0x150c3ee4155881a 0x278c10f841b0b0e) (w 0x233c4e0805d130a 0x5547dc850f032b 0x1cc4206814d02a6 0xfd408f83ab0132))) (q (q (w 0xb940a783c70792 0x4340a1810f06fe 0x43682780631bfa 0x43e6778b3d07b1) (w 0x137a0a1c09b13dd 0x5367a18e6f0816 0x36486989a707b1 0xba40a182711d3a)) (q (w 0x9e41d5886705ae 0x1bc1f382c511e6 0x2fdc158904f029a 0x37f40868a6700c6) (w 0x54e04c8731130a 0xa540a7862b19b9 0x4345fb82b1059e 0x82682780631bfa)))))) (q (q (q (q (q (w 0xf9c0a9899b0ea1 0x299c03782d705d2 0xac4827814d0412 0x1cc4031810d17ee) (w 0x43a037cdfd0132 0x5340cc8fdd1bd2 0x413c03781ad0356 0x4345fb8a670562)) (q (w 0x37f404c873100c6 0x82c43f40639466 0x15e02b88c711da 0x25fa037c3c11409) (w 0x1bc23389710e62 0x20ba04cca330c0e 0x7c8358ddb20ba 0x274403f87571656))) (q (q (w 0x224427d85290b5e 0x85c37e86fb1166 0x1d4447e874f0426 0x37f420684670bde) (w 0x7e4fc8a33040e 0x22cc44885fd0b5d 0x83410f822311fa 0x27e44c7801f11b2)) (q (w 0x221a00fc0991f2e 0x87c111805d0b5e 0x276449888cf0bfa 0xcdc27b410d930a) (w 0x17444384fb20d6 0x1bec56d82e90f7a 0xfac10982170dfa 0x1d44479874f07da)))) (q (q (q (w 0x43420684670bde 0x7c39889d9130a 0x81c6fe80991f2e 0x7e8278a3307b6) (w 0x1b9204cc5951115 0x1aac200410f8dea 0x54e0b18468829b 0x1cfa0ccc9cd1e0d)) (q (w 0x1abc51b4209886a 0x9163018c428417 0x10e2146c6af1ba9 0x10bc4e742938c6e) (w 0xbde109864e85cb 0x3ac2182c5fb09e5 0x7742ed43119636 0x86610c89b486a3))) (q (q (w 0x19e21acc6b106b1 0x17e477d439f8bfa 0xf1635386708783 0x20f20c8c20d0321) (w 0x8f43ba44018c66 0x10e61388770886f 0x1a82234c2eb0ccd 0x10c402541b98372)) (q (w 0x12de0d685928097 0x141a26ac6eb1145 0x136c20a44f38862 0x1406356890c882b) (w 0x1dea0e4c5fd0391 0x87c2e1450782c6 0xd8e1ee83628a53 0x159200ac08d0029))))) (q (q (q (q (w 0x10cc17243dd8066 0x14c610b893685cb 0x12da025c5030095 0x10d427944b7815e) (w 0x105610b841489e7 0x19f20e4c2390391 0x89400a450384de 0x155440a8712802b)) (q (w 0x150e37786e88a83 0x1954459850f17be 0x159650c854f1bfa 0x31c4389801b2181) (w 0x3f0a2c5c0551f26 0x3a4a2c8c6b10172 0x10bc3414593827a 0x2cf47dd87588b33))) (q (q (w 0x17163168fdc8b87 0x143c2aa81271b4d 0x161c0318dfd0dd2 0x1f743778b05143a) (w 0x161c86b841b15e6 0xfd400f805d143a 0x170c1f680630cd6 0x413c1f6840b1bfa)) (q (w 0x276a2e5c3f305aa 0x11043bc85bd169a 0x28d477e860f087a 0x1f945828acb196a) (w 0x160c1d9841b0fba 0x3e5c869805d21ae 0x17f43018da7029e 0xfcc1fa840b0b96)))) (q (q (q (w 0x18c6fe8f6507da 0x53a2e5d04f003e 0x1ba401b86fd0572 0x32d451a850f087a) (w 0x3fe4504887e8bb3 0x1de42e784d90676 0x208477e860f0c26 0x17644098b050fce)) (q (w 0xc5c1f382cf0636 0x96c2c182970632 0x3f747cb90d30c56 0x180c0fb8da703ea) (w 0x413c00f80630bfa 0x6ac2e2805d035a 0x17666fe854f0b96 0xdb429b80eb0a49))) (q (q (w 0xee45ca8167072a 0x1f443c48587024e 0x3ae58288591026 0x1bf418b82bb029d) (w 0x1ba405a82970cbe 0x413c6fe882f1416 0xaec37e83fe86db 0x197c05a86e91b16)) (q (w 0x276c59b82970cc2 0x11041b6873113b2 0x10f4287872f21a6 0x161c07585570aaa) (w 0x1b4c16785c3143a 0xf6c8278737003e 0x153c0d585c5035a 0x18c6d381271bfa))))))) (q (q (q (q (q (q (w 0x1496398882e86db 0x9e418c80b502ea 0x106c3ee8af1072e 0xfac86b83f50766) (w 0x17646d3812706da 0x6b40d5805d0b8a 0x7c0318dfd0b96 0x373460441758a9e)) (q (w 0x15941b6c6f50dd2 0x1f743f08b05148a 0x101c1d9841b08de 0xfac86b83f50816) (w 0x153c827801f1bfa 0x1740318da7024e 0x13e411d80e48a6f 0x1de444880391f2e))) (q (q (w 0x32245cf8169180e 0x1f9c3c48acb0df6 0x435c43188610dd2 0x19542b2850f0b7a) (w 0x28742c383b901d6 0xb5c17382e91d3a 0x27e429b83e70faa 0x7c6fe86d30e62)) (q (w 0xf6c2a7904f0e6e 0x369c093817510ce 0x6ac0d6805d00c6 0x275427c80de8a6f) (w 0x301c3bc88870072 0x32245cf81690a52 0x21843f387891596 0x1bbc37d871310c6)))) (q (q (q (w 0x435c28782cb0dd2 0x161c1dc80eb0aaa 0xb9c1748e9d143a 0x1b4c1f387d505ae) (w 0xf6c39b801f1bfa 0x369c093817510ce 0x27640d6805d00c6 0x14dc8278467119e)) (q (w 0x554654819481bf 0xfd482784671bfa 0x369c02e90d70766 0x101c004836d00c6) (w 0x2cdc06f83eb0816 0x37f40d5853713b2 0x369c093854f209e 0x303206fc05d00c6))) (q (q (w 0x109401080f706d6 0x155c2aa8167072e 0x160c5788b050f0a 0x3e5c3ee87e104a2) (w 0x17f41d9841b20f2 0xb4c1fa871b21ae 0x338c1f683f300a6 0x1746d3812701be)) (q (w 0x7c6fe86d300c6 0x5d41ed854f209e 0x134436788928043 0x2b2c13f8aa50cc6) (w 0x106c3f087e5148a 0xc3c1848f97076a 0x2cec1fa823921ae 0x7c1f681ff040a))))) (q (q (q (q (w 0x28740318da70a9e 0x413c16782d50b86 0x37e010886d1bfa 0x5560d58525166d) (w 0x5d637488230e9d 0x23642ea885b0dde 0x413c00f8dfd0e62 0x28740318da7076a)) (q (w 0x413c0ba8dfc832b 0x17842718fbc82eb 0x3dc41fe83f90bba 0x1bf4579885b14b2) (w 0x233c44381750dde 0x276448d899d13ae 0x435c2c083b5032a 0x55405a8e831f2e))) (q (q (w 0x7c43680df07ce 0x369c01084670a9e 0xb542e18a1d00c6 0x37e6fe904f059e) (w 0x4dc70d813d0a49 0x37e01082d501be 0x2edc237873109bd 0x102c20385c5016a)) (q (w 0xfac0d681ab02aa 0xb2e8278dfd07e6 0xb3c0a7817d1af5 0x1bf40ba430f816a) (w 0x119c1f381ed061e 0xb2c05a8d8b209e 0x1c7ee862b052e 0x2b2c77e41759bfa)))) (q (q (q (w 0x1de43f28a1d0b02 0x435c187c41d1efa 0x5f41fa8ef10672 0x5d47b283ed01c2) (w 0x18ac6c582970636 0x7c00380b51fba 0x1d5c1678021209e 0x17f47cb8dfd1652)) (q (w 0xb2c06f860321a6 0xaec18741758a9e 0xc24183817d0672 0x413c00f8dfd0636) (w 0x348c3bc417d859e 0x9fc77e86130cc6 0x1f843f28a451596 0xc1e1da85810836))) (q (q (w 0x287459e864b1f45 0xfd486b817d060e 0x5547b283ed01c2 0x2ca47cb90d302ea) (w 0x37c3ab85fd0c06 0x37f416582cf05aa 0x842a7904f003e 0x155206fc0631b4e)) (q (w 0x2bcc58286ef1952 0x405c1da85810fba 0x5c47cb8b23143a 0x47c11c823702e6) (w 0x329486b82050402 0x37f41fa840b07ce 0x18c6d3904f003e 0x8406f884110ce)))))) (q (q (q (q (q (w 0x5405b90d282e7 0x221c1908b9f0742 0x6544ce89d7119e 0x119c2a7801f0b02) (w 0x18c6d38163209e 0x6b40aa8cbf10ce 0x8406f884107da 0x2d5c0e44015943a)) (q (w 0x3e5c4e887511852 0x9ac0318b73002a 0x6b40aa8cbf20d6 0x8406f884107da) (w 0x435c8278dfd1d3a 0x2ca40b9906b05d2 0x5616280df1bfa 0x58e8278271112d))) (q (q (w 0x2bca00ac0df002a 0x37f42bc8dcd0a86 0x3e5a0b9ca1d003e 0x1de40b9844f070e) (w 0x197c3f28e9b1596 0xf3c15f841b143a 0xbc6bd90d30756 0x119c00f81eb016e)) (q (w 0x4f41fa90d71082 0x18ac14880210082 0x242a781ab1fba 0x37c0b18dfd1652) (w 0x55482783eb0816 0x5ce00a83f3035a 0xdc0bac6530eb1 0x18ac020829102e6)))) (q (q (q (w 0x37f45948fdd0012 0x37c0b188410a9e 0x413c1f5840b0356 0xfcc0d68155027a) (w 0x565198021002a 0x8614086650ee5 0x3caa06fc58110b5 0xfc20b1c40b080e)) (q (w 0x3a7441184a91cb2 0x18ac33781630e9e 0x2cf437a8b471812 0x28cc2a7904f1bfa) (w 0x5f62bc8a1d02e7 0x10ec3a784a91d39 0x1bd433b867502c6 0x1d3c41183ec832b))) (q (q (w 0x413c51986f50a9e 0x1f9c0b241c99bfa 0xf3c0b685551026 0xeac0e483f502c6) (w 0x18ac29c81951efa 0x287459e81731652 0x18c6fe850f02fa 0x542a7904f003e)) (q (w 0x117c0f341659466 0x59455d8a1c82e7 0x1b2a0b2d04f1bfa 0x3c8c79586730672) (w 0xda4200417d8d32 0x1c44389841b08da 0xc741918a450fba 0x39143ca8a2d049a))))) (q (q (q (q (w 0x26c8438ac716aa 0x110414141c98262 0x97c7c985590f5a 0x391c5788b050eca) (w 0x2eb43ee825101e6 0x62c1f683f50836 0x353462c8055012e 0x3ce09883db210e)) (q (w 0x20ac52c87e7174d 0x1d3a0f5cefd09ae 0x139c30e425182c6 0x1904221425f9786) (w 0xb2c07b85588597 0x15400d8e468597 0x31647c98c7107f2 0x2a0c3e8841b1a9a))) (q (q (w 0x416540558fce 0x21543e09021069e 0x98c3b487610fe2 0x107c152836907fa) (w 0x1f747c98c710836 0x4c43ca8a2d0ed6 0xa942a042cb876a 0x107c2c283fd05d3)) (q (w 0x218c3ee82cb0836 0x40f43fe8a2d1026 0xed40c98c2d00aa 0xa943eb43078262) (w 0xb7e20f836905be 0x316451687dd0836 0xc26098903d0ffa 0x2364187c40d1486)))) (q (q (q (w 0x37f4369830706d3 0xf6c8278737003e 0x18c6d383b51466 0x54766816521ae) (w 0x1cc44d089f7124e 0x1cdc00f8368860f 0xed451983db209e 0x54766816521ae)) (q (w 0x27dc49380631b4e 0x145c2e643698e62 0x21741a785d70912 0x1e8413185410f86) (w 0x107c1fc83fd054a 0x206c43187dd0836 0x40f43fe8a2d1026 0xda40c98c2d00aa))) (q (q (w 0x249c4fb89a1060e 0x7c6fe86d30e62 0x435c1da8a3307b6 0x54766813102ca) (w 0xa0a131c0631b4e 0x3dc2ac84410392 0x15f4379834f0002 0x150442a87c30f56)) (q (w 0xa943b487a10f3a 0xff451687dd083e 0x40f43fe8c5907f2 0x275c48d81310202) (w 0x15443188130362 0x3e4a07bc3b5133a 0x221c2d787570f1a 0x28b45788d4d064e)))))))) (q (q (q (q (q (w 0x1d8c1fc841b0fba 0x2f7c2c088ab1f2e 0x276409888490a82 0x218c40989d71236) (w 0xf6c1da899d00aa 0x2e020e4cdfd0da6 0x306c5d6809707f2 0x246c09883b50392)) (q (w 0x1ea0e4c9d7133a 0x1de443386ab0f8e 0xca4195831f110e 0x28cc827801f0546) (w 0x4c40b290d7076a 0x18c6d380151d9a 0x353203dc26313b2 0x1f747238a2d012e))) (q (q (w 0x9841fe841b175a 0x1432130c18f0262 0x20242c580f30aa2 0x1f7479d8a2d15e2) (w 0x4c45aa841f012e 0xed402a88631026 0x72204bc18d07b6 0x63c130809700f6)) (q (w 0x6c407b818b031a 0x1cdc00f8dfd0da6 0xed451983db209e 0x59486b80631b4e) (w 0x267448d80151d9a 0xc3c467409784c6 0x1cdc00f809701e7 0xed451983db209e)))) (q (q (q (w 0x54766816521ae 0x275c48d80631b4e 0x7c079409784c6 0x28cc1ed904f0e6e) (w 0x3b340b290d7076a 0x246c0318da7002a 0x3e5a079c26313ae 0x3de26884f51ad2)) (q (w 0x413c1f9807319c5 0x143421e80f7098e 0x2544438f3b1012 0x246c09882f90f16) (w 0x20ac409809721a6 0xed4131899d00aa 0x435c0318da702ca 0x1b4c00f8a3307b6))) (q (q (w 0x3cc0c6818b1bfa 0x25604380151d9a 0x17ec1048a2b0875 0x1fd47cb83390926) (w 0x16042c283171e76 0x162c13c801b0afa 0x106c3ee8af11f26 0x39ec1fa84df05aa)) (q (w 0x1ac41f68f6507e6 0x413c043809510ce 0x434c4eb891b13b2 0x3cc02a8863012e) (w 0x5941da8263133a 0x3b3486b80631b4e 0x7c51983db002a 0x6e0c58dfd0da6))))) (q (q (w 0x161420d83fd0a81 0x28b4165807b0fba 0x6c6a68b551c8a 0x4c482787370316) (w 0x6c404b89d71236 0x3cc02a88631026 0x5941da8263133a 0x3b3486b80631b4e)) (w 0x7c51983db002a 0xdcdfd0da6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123160269013145),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,11946680407),(11,1139514620849135674),(12,562165413741641321675455296180960576946210),(13,11946090523),(15,1458209),(16,36574175471421784959868953),(22,1094477526070321287),(29,133605495595214),(30,8412557569709195894923),(34,5030631862445970944682165109637176),(37,72845750544066088493457553),(40,70427603630808318149271692),(42,589388002770738417019819339684221330645021),(43,86871888756769),(44,123323051700608133906350132),(45,55663450727881449346227368337590181902),(46,1245208),(47,1523770),(49,1499314),(54,8781650092566125314246),(55,10469777441),(59,810742502202146832),(64,37222846517226809697148522232261279888),(71,529526884168629542562048714466003387629583),(73,463043376061025054576750100511),(75,11946090575),(76,1013429227600052344),(83,86871888846983),(86,67708074110142646372671631),(96,927837191354318991),(97,963870386419859607),(100,37783396393906147640672288),(101,11843201539279130247199),(105,9335137991416534663313),(106,1523803),(107,9664421904),(108,1094496767792570446),(111,36574286124867380379582496),(112,9335079425928473149594),(115,8228090126223656927371),(116,708186330525489717430808944659),(117,6957173539756478022558477596229657),(120,2515266406971510306941989988876316),(121,11946090524),(122,1121530463137374361),(124,534854176828936409132123234440),(125,76473745663674068514472104),(128,47758325664285805351485462),(131,806231205188165775),(133,13208332681419566997542),(134,1139534411252580385),(135,1139547611231699154),(136,792353563128780953336347557920),(137,66496823744058005826723980),(140,1094478076094898315),(144,66800826086393288456257672),(146,299616552525263421529146122272),(149,138552291049550),(151,72543814029877285057462351),(154,59),(156,4624941567414210309292962447876111),(161,31074314865996031844367802333183344671),(164,4543794589073271407305006783791240),(166,1094507216642728117),(167,8965928365623847772328),(169,123147517157401),(170,842260551895695494),(172,9335142475223409205418),(173,76473745663681218024734920),(175,8818512056613516525702),(177,1139535512979595432),(178,11946360919),(181,19647258394225192691089440),(182,963870386419859479),(183,5030631862748276263157399928823974),(185,279803768244540444497489870862),(186,127008828539079),(188,15033909344),(190,42041724016741727074891539350398861487),(200,19647221500728248306376718),(202,5132066197314277501419498837278907),(203,711654509138894875),(204,1099011914909606109),(205,7969817691493806317718),(206,1080966172666748955),(207,596759038434549087026910986409),(211,130304208887976),(217,73450139590326567721721994),(218,85771571437601),(220,8929305125891811532982),(221,14967037982),(223,1179664),(230,62871116281940435107168392),(231,9150593953745940783137),(232,9335174031211086225629),(234,76472675473257231524511897),(235,76473745663681218024767700),(240,623994323614077709709331398686),(245,42041297796426413088607016978355781664),(247,16617317571321613030285861654378921990),(260,1139544312495481045),(261,1040428282691068039),(268,3579082724898160984081),(272,279794095989347741577211330592),(281,4340945741489597362302450498011150),(282,1013413282802032797),(290,932332544376094859),(293,1121529912375287977),(296,9335151504415446753448),(298,91819019944070),(299,94018043199622),(300,98416089710726),(301,124804368777350),(302,1396214294466838550),(303,626471110534672737409590558927),(305,11946123351),(306,92918531571846),(307,95117554827398),(308,99515601338502),(315,194621209395299),(317,102264380407942),(318,601710797078850408706309668998),(319,113643491624268673533354039),(321,10847144907794660253702),(322,10847144912192706764806),(326,1044962122311000233),(329,16309330134),(333,71939572589096243238879400),(334,123155906789409),(335,8781438401939000901671),(336,71939572589095693147291782),(339,1121528813870252208),(340,716156463526002742),(342,68915671611059932532818076),(352,8264961087019841667105),(355,100953792403915795887415310),(356,309519165923712734181814820878),(357,154694604297939065705005642558779415825118588082846750525746307101),(358,85768417288256),(360,8892118868581690892434),(363,95669055742090),(364,8781717634463827353766),(366,76472675437228434505547921),(367,3568288028435560943105494810770015762778423324),(368,810742502202245148),(370,999917328266371207),(372,4193005623708063498137805182693874499825491990),(378,702640708787593232),(379,2398324453952106733582),(382,10293733599277256081474),(383,11142342363015744405542),(386,1139543211977072800),(388,1382782329712339964563768907027334258929926170),(390,12987503189936136970272),(392,1139540462124204220),(402,589328374371474593181169139854),(403,10551893412126692392977),(416,55617266144289887205113992),(417,594274089419844137426158207116),(418,131953275027600),(419,139101979648157),(422,9150409306712719835270),(423,11289920815357093109778),(424,86445796998699725688659990),(428,8191286722713302974602),(432,851282596369686674),(433,168798831366662514352691419859677067051034),(434,10551830369978246414353),(435,6899798441129268748321),(439,1040450275608486038),(440,2064570),(441,1117005969499996217),(444,1094498968627798197),(445,116560246309013),(446,139102986346675),(454,1026919682966642856),(455,1139544310817661106),(461,136351858450599),(463,8412728728488221335697),(470,53198639728292136364368008),(472,9335174022960654942376),(477,12483272762),(478,67707963308071667656384545),(480,8412728725739174199456),(482,76473450461725696653500592),(490,136351858475160),(491,11806208971939372072977),(494,126458401448087),(495,918828892453724301),(496,555399315621390720965896058916492802236430),(509,1884262),(511,8966144558197707735208),(512,277330306866150144393750085666),(513,67405547493827958780666004),(519,12483272810),(522,34156139256653302219358225),(523,91281500277175285891588110),(533,76169927532036401605632015),(534,596759038323855116733842325664),(539,534852967607865303783185719431),(540,102816753819822),(543,12322785372643577421855),(546,1139544312495177909),(548,7674777890850203615367),(556,963885233048445062),(560,6936818042712249041042),(561,279807093454649707523289243680),(562,8855121755855695503393),(563,1139513522008613021),(564,76473745411448850015985837),(569,589328375662908828270603133070),(571,7416487435122425118868),(572,8855446081008154804368),(573,72544146395566073649102998),(574,72846562074686396581355654),(576,564567458592767445992035500180),(579,37480131907821365445066780),(586,68915671624570731414888598),(588,5131915129334377353029298560565280),(589,824254950418882710),(590,8781650092016235233422),(597,1085463729074946190),(599,133605830647955),(601,20106865588719031604152231754050256918),(603,71939498824640145560690827),(610,72846193346994698733568198),(611,936862535504150670),(612,1085495067505451184),(617,12483493912),(618,73450582465323217091780786),(622,9187519004481060266153),(623,98967590600794),(624,711654513232846881),(626,11843318655411645177888),(628,1085492868750647503),(629,9335052403229385285789),(630,1026944424327389391),(631,710654055225011279457386168352),(633,72543740504141109051113629),(635,62870636662092568835793031),(636,1085492869623087313),(637,1026944424327389329),(639,1020139065046356348182167224352),(640,614090803558058118686878875786),(641,76473745663681219232415913),(643,614047579331280521680648347670),(648,9150512885652569923662),(649,11806208974138932199449),(650,12550856883),(652,34155733468823776454246414),(653,1508759207389298720),(657,1094498968694833299),(658,80273610948699),(659,65289410557456870878118033),(662,123159127523403),(664,34155069282441684479819793),(681,12986944724889504055321),(687,14564352151),(699,123155504037921),(701,8781492448434943303819),(703,9298122867041077305433),(710,62568515887658852229988495),(712,932341891634372743),(713,8191142586083341181063),(716,1117024664621465805),(717,9335079445721964552407),(724,8892357587953001930905),(725,1008893188151312417),(727,9335079445722031136913),(729,12483428368),(731,5132066197314019215469570044534936),(732,614086269754220192650973413528),(735,15237447501882203758617),(737,626472924476790946573279649930),(740,1022435325195247754),(744,8154397743114857177230),(745,1026919682631073959),(751,1139544862250991793),(753,132507124932816),(754,60147306544628731920924694),(756,68010268667061703579771020),(758,1103501218134016168),(763,4178456185445957092522482012119072),(772,1139544860908789941),(786,13577312604387119996945),(787,16175055023),(788,7674696810111240904840),(789,1884387),(790,16040878255),(791,1135039612752101545),(792,55616380669045303061651592),(796,1094501718413795543),(801,71939498793112199188775054),(802,837755296490446875),(806,9187577554025263595719),(808,1134986275297042479),(820,13208413748962376736809),(821,136351656902713),(822,8855446079355061403737),(829,9335065933273478963345),(832,8191268687422998847627),(833,1117024664621465800),(834,9335079445721628532881),(835,74962293209714411527602344),(836,1117024664621220008),(837,76473450448213248302579872),(838,255041945181199821217651351566),(840,42041764588987667845801994876024897714),(841,130302598029450),(843,9335174022963675127968),(846,75264524673627467636146349),(849,131957301805228),(850,134700644655253),(858,139104932921560),(860,554652149480711579703582130207),(861,131951059410991),(863,968361341193633816),(864,8191196629278802469009),(866,15906513073),(875,1819518576525467666),(876,1085470876840091821),(877,2398324453952576544793),(888,2398346975798534291481),(889,13724936101522781667380),(891,8228076619823022727337),(896,1139547611030061237),(897,9335169527061367193780),(898,1085463728873529489),(899,50033081278528),(900,9298276039463032750258),(902,1020099166546597742856454406176),(903,1085494517279621265),(913,932341341542989959),(916,8892330556458291216526),(917,6899793937529641377825),(919,932353986262196362),(921,103366643605651),(922,102265051111452),(925,15101321294),(926,9335169496821240537242),(928,14206428078128464511811598),(938,76473561182720885484126380),(941,1139513522008703133),(942,1860017436120989718),(943,14499438098204019736582),(944,14315123789751604543522),(945,2312442300355490579888528234397714),(948,15089887040847405711394),(949,3449143),(950,9335065933272942092441),(951,9335169527061702738093),(955,1099011912291958931),(956,1966192),(958,3481873),(959,15200626059232449781792),(960,1085494517749383337),(962,3449113),(963,3514649),(965,2398328957001978265617),(968,8892344075503443116185),(972,3514655),(973,6641602578036832870431),(974,14499591230488700059682),(975,14647165183078376472610),(976,14794739135668052885538),(978,12322861933837510909966),(979,8228094636420488282251),(983,1008923428546789520),(985,702640713217318928),(987,995394484165582994),(988,3481903),(992,3186995),(994,1040428282691272873),(996,2892087),(997,2548015),(1000,3547447),(1001,8560262142083443261511),(1004,1085497266528452713),(1005,711649014735487006),(1011,3547457),(1012,15680196381248863199246),(1013,1035877398157582407),(1014,4868332964280395761704454691864623),(1015,3285347),(1017,9187564043223696793773),(1019,100949475365900790123339790),(1020,1035908187906162790),(1022,16926990787607296603275286),(1023,3383631),(1024,24181431311140196295327758),(1025,299610809352780439751368302624),(1027,8486466127797655748697),(1029,13577312604388730871887),(1030,1008919576832491553),(1032,3514711),(1035,279798327561762288056119066655),(1036,8264843959342521901081),(1038,1523776),(1041,121510397894811),(1043,91280762353413122446049294),(1044,34154552733070276633559054),(1046,589328374334572097834562478252),(1047,80273610948714),(1048,76473745663674070125183129),(1049,9335079445721024553113),(1050,3383655),(1051,86871619936289),(1052,3481959),(1053,102816619511962),(1055,1035914782559707169),(1056,122607224742041),(1057,136355885326525),(1059,1040445325121503367),(1061,1099011914909311159),(1062,6457076578413041164321),(1065,4888650045273050160979254972973088),(1067,3579064710499651502097),(1069,36574286124867380446691360),(1074,8302034751047790600395),(1075,1425454),(1076,837753100084658209),(1077,1026919683100868776),(1082,73753441109525380510212277),(1083,11806208973589243486237),(1089,927828394321231905),(1090,8296213649545309759541139105619982),(1097,1080977169931051089),(1101,86871888822305),(1108,76471457956619870029299846),(1115,76472970819354333479035079),(1116,1117015867252736089),(1118,86446092128651533319618574),(1120,11806753963576692260920),(1129,5132063720829920483788770913157320),(1131,931005871429744064899861381174),(1134,455612715245090992391564951686),(1135,5829828728713110102049),(1137,702645114417717281),(1138,7896026202252887867535),(1139,41210408755645505995344900270057578510),(1141,702640711069343769),(1147,1080925489729904671),(1152,932333094467477639),(1155,810743601982406702),(1157,4503145590547870250863577975439414),(1160,80273610948672),(1162,927821796849270862),(1163,918831641232777354),(1164,1139544862250991787),(1167,1008886590141939808),(1168,846779546028187787),(1174,56826413405898744144216202),(1176,86871888314401),(1177,569514986882342018429739950214),(1180,534854175943384603354314457224),(1181,1116994966062047287),(1182,999917878961627271),(1184,927837191354318863),(1185,972895731106177177),(1187,1080959577744744497),(1188,12483526684),(1191,36572404367797585294180384),(1193,123314123386407213708361757),(1202,1139513521471742109),(1209,2398324455051618361358),(1210,1008919575892967457),(1212,1008885488482263073),(1215,123155906379809),(1225,4888650045273050160979254972964896),(1231,123155503726625),(1233,1277980),(1234,229),(1236,123155906248737),(1241,927840490828922958),(1245,11437274089914821189654),(1249,8892402629997260775591),(1250,72846193157825370428661928),(1251,1040450275608092807),(1252,123155906756641),(1254,133605629862103),(1256,1139534414541709485),(1264,1080987069696835665),(1267,1008905284121591904),(1274,125908511481958),(1278,123160135016604),(1281,648567828726947869),(1284,96723215973969593341706272),(1286,8855473083357954695207),(1287,1134992876326101023),(1288,9150620988537844391975),(1291,10551947467966604615705),(1293,12322933991431280402446),(1294,2031736),(1296,8486322008206566809616),(1297,73450656103665879947215002),(1298,73449180359629785277874310),(1299,100949475365906288218857546),(1300,125359158403281),(1301,8781650092015966339210),(1302,3383583),(1303,68915671633577930871070874),(1304,12617969311017995788313),(1305,186),(1306,12618009843414642122777),(1308,8965959888621007880326),(1310,8965964399369407144070),(1313,103366643826715),(1314,3449209),(1315,299615645461891771489036132384),(1317,1094484123408851079),(1318,9150593986187708997784),(1319,1026940026482163865),(1320,3383599),(1321,132506252402863),(1322,12987052816778052313120),(1324,36574286124865180886564896),(1325,12359755408787904864270),(1326,13872496542763753201752),(1327,12987052816778924843040),(1328,1022419930287661190),(1329,12483543070),(1330,3088695),(1331,1094477526070411414),(1332,100954160811876113608917006),(1333,1121523314097250473),(1334,1040455773166362759),(1336,36574286084320138245832736),(1337,100617260703894),(1339,8781623074816718921863),(1340,8523422700980246069390),(1341,13624746122),(1342,1026937277300465809),(1343,8965964399368870273158),(1345,3547423),(1347,963870381855465495),(1350,5801363412875189371982506428325920),(1351,11806425149669892284448),(1352,842269349062525062),(1353,9335043396580825981066),(1356,15033172027),(1357,1042418959786412277015595376678),(1359,10552240204141474078734),(1361,123155906691105),(1362,106393368057717874364260432),(1363,1094477525801844870),(1365,11437526296992653131814),(1370,10551974489564368805902),(1372,6862837357200896417807),(1373,1139547611231568050),(1377,15435874395),(1381,3514721),(1384,3481935),(1388,67),(1389,707150362641645626),(1391,1134987379708313724),(1392,9335079445721628926112),(1393,1040449725382910154),(1394,9335079445721024561305),(1395,1139536065151606984),(1397,67705712620638843091812430),(1399,8412683685342639022215),(1400,3383607),(1401,36574286084320138514333728),(1403,67707778714526292569571424),(1404,1544765462205054998),(1406,16980418780),(1410,3383639),(1411,3088727),(1412,2547999),(1413,7896026205551691227270),(1414,819735405792378934),(1417,29319845722928921377816598),(1418,1117015865104793657),(1419,8191286716664982528139),(1421,16980418748),(1422,589316285113278448538689577094),(1423,8191142586633432547467),(1424,8191196629828960985235),(1425,1139547611231617208),(1428,16309330098),(1435,842260551895662682),(1436,8191196638075298168971),(1437,932341340804694166),(1438,1139547611231699122),(1439,15503990991),(1443,1139547611231748312),(1444,2744607),(1446,1085494517078286505),(1448,8781492448434473517195),(1449,13208413754460270542886),(1450,19647110820264355939139598),(1451,121508115734677),(1452,1008892084880662555),(1454,10588822942266880737311),(1459,1085498366644265136),(1460,3481969),(1465,136351858475181),(1467,1035927975893524519),(1473,13872496542762679066649),(1474,455616342022563348727372857480),(1476,136346555850807),(1477,1134975283938926647),(1479,71938724056882700748931207),(1483,108202661326189092844003375),(1485,596759038729692485308101558416),(1493,279794095952431733781381193750),(1494,19647258430258388293386262),(1498,8781492450084345192587),(1501,1085497268072218825),(1504,113648362087171719690911800),(1505,1085491220020134095),(1506,1080943079768596527),(1509,13577366650333239574576),(1510,1040449725315760270),(1513,1103507267595632840),(1514,1026944424662982860),(1516,1121521666642092236),(1518,564567761451555793583522513031),(1519,13872496542762007986201),(1526,4219236424356049666835867795292294),(1528,34156139261156903793066016),(1531,1094477526070509718),(1533,1013431976714641568),(1536,12987016787981636993041),(1537,133605831188693),(1538,1013412731167121555),(1540,136905573990569),(1541,19647110851799450076315670),(1543,16107044971),(1548,1094498968359362743),(1549,16926990841650492131688462),(1555,29319698144468883111936022),(1556,1026944424662892697),(1560,932341341543014542),(1561,8781650092566124912779),(1564,29319698112943136233275424),(1566,1396214294534086678),(1567,1292563883072307222),(1573,999917878962176135),(1575,69521425955105635693084872),(1576,999917328870719577),(1577,111225344855148633803726895),(1580,10551929453568162258970),(1581,1067476821644869837),(1582,824256049930616982),(1586,1139547611231781084),(1588,9298276039463033012434),(1591,24181431293125797785845777),(1592,11437373169657520209951),(1595,1139544312227045589),(1597,9335151509363786260680),(1598,1040450275608510671),(1600,1076448282543308939),(1602,10551893412126692425745),(1603,134702188167317),(1606,133605831123122),(1608,16175128798),(1610,1139544862251253964),(1616,1099011914909532372),(1617,1013431975707648145),(1618,95669055742095),(1625,1139544860908806301),(1627,8781496958631842013354),(1631,999886538719502471),(1635,1139536064882999453),(1636,626470506366937860168507170961),(1637,11806353092076122865689),(1638,1085494518957662409),(1640,9187550532427432255689),(1641,1085498367919333552),(1644,1139544311555875029),(1645,8191327264457341984921),(1646,1139544311555596466),(1647,11806479221453327106080),(1649,9334894772295564476554),(1650,215421214094086426220741001247),(1653,8523395679932774531207),(1658,123616354638624696635285538),(1659,12618036865563303231567),(1660,8892357587952868188320),(1661,1094477526137757862),(1662,2515308503280075497716417898545186),(1666,1139544862318362829),(1668,1085492868750647441),(1669,1121521666105204940),(1670,1121521666105114777),(1671,1139547609687875765),(1672,14462706746241732370438),(1679,1121523315305275561),(1680,797232803033186448),(1683,1080949679992332315),(1689,53199119357155448965939336),(1691,1139544862318100653),(1694,932347937874485393),(1702,10551929453568162258958),(1705,15503966415),(1708,9187564043225576104141),(1709,1117015867454570701),(1711,8781582533071002132619),(1712,1071974922707345558),(1713,1094477525197996179),(1714,1026942225236975816),(1715,819754099772031030),(1716,12987052816778589241376),(1726,76473745596118427655340192),(1727,16926990841650492131713038),(1728,1139544311153000629),(1731,8191178615430451503246),(1733,1022413884181561479),(1736,16912924726),(1737,12483739702),(1740,6715331001493094449206),(1741,1013428126947156118),(1742,130304678666394),(1743,1116992773347090489),(1746,819740897712545809),(1747,1490998),(1756,851283146058317978),(1757,102816485294234),(1758,8302034753246746378385),(1759,4543715360910757142967413239840904),(1760,819708462119526425),(1761,133605831155925),(1764,8781695141206178521257),(1766,119311374639250),(1767,69520872399639044158505094),(1769,819708462119526417),(1771,1013412731167154318),(1772,1094478076094660755),(1775,9335169526511208620205),(1776,103366643761299),(1777,10551947455322220896270),(1782,1040455773166624934),(1783,98416425255046),(1785,1008859096914780185),(1787,8781438389294415822982),(1789,71939609680754869359984774),(1790,242),(1795,9335151502765642449052),(1802,963870386017198219),(1803,8486511180284925698087),(1806,1860017436120891414),(1811,138554572750960),(1813,927828394320977935),(1814,2064448),(1815,16913268832),(1816,16913121358),(1818,13577312602188029632529),(1819,16913399920),(1822,12617969311018801094687),(1824,279807093454708262015361998880),(1828,16912728094),(1829,12322934001327489499150),(1830,927828388952268815),(1832,9298086833846011830353),(1833,8191142586633432539271),(1835,8781496958631842013357),(1836,131957301805227),(1837,810742502202261534),(1838,98967590600768),(1839,824256600088977543),(1842,1099011915781652655),(1848,1071958427885191337),(1850,121510397894802),(1853,8781492448434943377550),(1854,833262149740863630),(1855,138548934877277),(1856,8264857502583775559738),(1857,1013397337601654926),(1860,1085494518353567920),(1862,100949106403997718168330257),(1863,100952906816085069752877070),(1868,8191201148272062488715),(1869,16175194339),(1870,1139547611231781052),(1872,1139544862250991788),(1873,6899802946929194852494),(1874,9298172445125053251740),(1876,8781442908838773792903),(1877,1071953480082710663),(1878,1004399485672153223),(1884,12987016787981905813536),(1885,1013431425616298014),(1892,1121528814205984944),(1894,1294366),(1897,72846193360510996046348500),(1902,9150548930945954291766),(1903,1117024664621293736),(1904,1134975281925840971),(1905,7896134288640320413774),(1907,1071953480082833547),(1909,65289927187896921448718471),(1910,626464157735231702525732356240),(1912,1071984816164249742),(1914,255044967790932805512935505942),(1915,6936818041062713122950),(1916,15503966383),(1918,12987016787981637378080),(1919,9298194954321929101383),(1920,1008925627905581208),(1921,1094475325906346131),(1922,702614872478982169),(1929,9335043396581698453678),(1931,711654513434615946),(1934,15973753047),(1937,1139543211641364653),(1940,1139541010403442861),(1941,124806650757288),(1942,8412557571359201657000),(1946,13872496542763753201720),(1952,9335174031210079502548),(1953,1094478076094898346),(1954,1094477526137757831),(1957,76471531802160003930112030),(1958,8560311685525890449543),(1960,279800745413397015364444094489),(1964,76473708765660331235483821),(1967,15973671119),(1975,846779546028318867),(1976,1026919682631098536),(1979,8486430115490425069607),(1981,85765866643483),(1982,1139547611231748280),(1987,1089970077414260850),(1991,1085495067438088337),(1995,1835104),(1996,11437787536558037327910),(2000,11806425149670160719904),(2004,968367938397724810),(2006,23878056036510077672480790),(2008,16711983320),(2012,1099011913835569335),(2017,8781442908838773768327),(2018,6457081089160232771719),(2020,16913186902),(2022,8191201148272062488733),(2024,601710797078850408706309669009),(2028,8892402629996791070865),(2029,1013428677307007121),(2030,1094498968627724434),(2031,1035927981732978822),(2032,1071953480082833423),(2039,10588867983211292459033),(2040,9150404794861318774800),(2044,1139547611231649980),(2046,299615645461932311582263738393),(2051,122406174417886809864421391),(2052,1139544311153205436),(2069,16913465464),(2078,26296202859679909463449626),(2086,2064508),(2087,252),(2101,846779546229653676),(2105,139104932954300),(2107,138550679789622),(2108,26296534923593984359268377),(2109,75264635291046463315312792),(2111,8781492448434943303822),(2114,16912678936),(2115,10551893420373096783894),(2118,1139547609419391129),(2125,136904835883177),(2126,1753174),(2134,76473745663667471444754604),(2153,1687630),(2154,745536),(2155,64)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f742c282e9083d 0x31641fe8a2d0596 0x6c080903d0ffa 0x6c402a881310c6) (w 0x26744eb809701e6 0x3b3409882631236 0x5946d390d7076a 0x18c00a8a3307b6)) (q (w 0x1cdc00f8dfd0da6 0x17e477c4015a09e 0x183c5478f9710ce 0x18fc21485330802) (w 0x1b9c42a862b0de6 0x1c4c15586ef0ed2 0x1b4c41088590e2a 0x5484e904f0e6e))) (q (q (w 0x6e00f841f1bfa 0x1bb4519851f08c1 0xbec141863f0c56 0x1e743b187ab0726) (w 0x37f400a909d0da6 0x28cc36c84de80f7 0x9dc66e8731181e 0x1b4c31f86690c56)) (q (w 0x2561518dfd209e 0xfac72b8d81029d 0x42748278a330076 0x29e43578dfd002a) (w 0x1f0c3f7809507f6 0xc7c5558867069e 0x1ec15182a50656 0x47c094812d010e)))) (q (q (q (w 0x2bc441a81e303ca 0xff418d801b145a 0x106c20f83f507f2 0x4274594801f0da6) (w 0x7740d88dfd002a 0x17544ce81ee8037 0x3c747cb860f14aa 0x24404d88671cca)) (q (w 0x1b9c3158a7921a6 0x4a409680870dde 0x78c0f28713023e 0x1f945168a451596) (w 0x7c00d87dd0fc2 0x37f400a909d1652 0x27dc39889d68037 0x18c09a8da70036))) (q (q (w 0x2a3c00082828037 0x1e7420087630f56 0x11b415583f907fa 0xe5420d841f0c66) (w 0x29143b587dd0e22 0x78c3fe8795145a 0x1ee18d8fe08003 0x28b4568870d0972)) (q (w 0x61a048c4d70f2e 0xe3419b82b9048e 0x21c09c83170632 0x5f43bc809103ca) (w 0x112c32b8f970876 0x1d5c2fc8003087a 0x48c2b8857300ba 0x434c01d8001023e))))) (q (q (q (q (w 0x1bf4315863f18fa 0x1b4c37486ed0dde 0x2ca4827838f003e 0x6c46fe8015213a) (w 0xf6c0318da703ba 0x24600d85791466 0x1d3c0b18ef11b91 0x2d4204ac6af0ace)) (q (w 0x33ac2ba8df70cae 0x1abc28f86dd012a 0xab4778828c812b 0x29b466e8df7176a) (w 0x26c43386af012a 0x21c53c90d30076 0x7c0f181e5023e 0x28cc0ee8b29209e))) (q (q (w 0x5484e8dfd0a3e 0x2a3c6888392812b 0xaac20087630f3a 0x4a4096863308da) (w 0xfe420f80010e22 0xd3a000c41b07fa 0xa943fe8aab0252 0x213c42887c10f42)) (q (w 0x431a852f0de6 0x106c20f83f907fa 0x28b4522876b0fba 0x1b4c31f80950f2a) (w 0x413c39b801f1bfa 0xf6c0318da70362 0x24400d85791466 0x1aac773892c8003)))) (q (q (q (w 0x6e13c828110ce 0x1aac0458f5f21a5 0x2563bc8867065e 0xf5c8698f8f1101) (w 0x79404a809b011e 0x6c55587cf0f32 0x1d843b187790f7e 0x198c15586650f3e)) (q (w 0xfe41fe831b0c66 0x106c20f871107ea 0x7c36987dd10b2 0xf6c6d381dd0362) (w 0xfec048851f1466 0x431586e70dde 0x37f40318015213a 0x6c41fa8460811f))) (q (q (w 0x95204aca3303ba 0xc5c0a782d50512 0x25e3558ddf062a 0x26c86984e90991) (w 0x19943bc809710ce 0x1f8452287110cc6 0x7c18d80950836 0x28cc3858b29071e)) (q (w 0x1bbc8278cdd07f6 0x5484e862b0dce 0x234a04ac0871bfa 0x3ce35484e91ac2) (w 0x377c04b83390559 0x3cc869809b10ce 0x291438886650ef2 0x21c04a841f0fc2)))))) (q (q (q (q (q (w 0x4a40478a2d03ca 0x2ca41c7801f023e 0x28cc0ee81b10e16 0xfec048851f1b4e) (w 0x1b9c377904f19ba 0x5484e80010c56 0x1de2047cdfd00c6 0x19941fa831b0036)) (q (w 0x1f74388841b083e 0x1ff43ca8a2d148a 0x1b9c377808f03c6 0x147c000862b07f6) (w 0x7c5198da70122 0x37f40318015213a 0x246a000c1dd0362 0x600089270e62))) (q (q (w 0x6e03183b51b4d 0x1d642bc86530add 0x23e37486ef0e26 0x2467cb839f037d) (w 0x1a5435e846309b6 0xc8c3a7874b07ea 0x1b746288712812b 0x29145b480950dde)) (q (w 0xec54787e10fc6 0x1ab4329886721a6 0x32443bc87591df2 0x3de6fe86010c56) (w 0x2ca4827838f003e 0x5484e801b1bfa 0x1a5440580908203 0xec1fa832d0ea2)))) (q (q (q (w 0x2bbc20d841f21a6 0x217c43387e716d2 0x1994388812510c6 0x1a6c83540919bfa) (w 0xbf2094d04f0ea2 0x162409984270926 0x3bc324843b0b1e 0x11b421e844d1f2e)) (q (w 0x1a441cb8aab0c66 0x2bc441a8a9b0aea 0x2bcc3ee87e10af2 0xa0409483f50836) (w 0x189c07988670076 0x4c0a880910ef2 0x2ca4827838f003e 0x369c00d870b1bfa))) (q (q (w 0x18c00a909d0c02 0x4e1fd8a331d9a 0x3be12b815507e5 0x1f74140811f1c39) (w 0x1ac20d8867040a 0xfb41f983f505aa 0xfec00980ef035a 0x18046d3801b003e)) (q (w 0x3b340318015213a 0x15ac32e40139466 0x1ac17f820504f2 0x3bc0d683f3058a) (w 0x29143898579138e 0x198c3ee87e114a2 0x1de44338125151e 0x147c0098c911df2))))) (q (q (q (q (w 0x40437386ed0dde 0x45198ecd0c02 0x37f400a909d003e 0x119c4d140018036) (w 0xfb2077d04f1466 0x413c20686ed14c2 0xfb2079ca331bfa 0x3cc28f882f0352)) (q (w 0x10346fe8015213a 0x2a4a079d04f1466 0x40651989a3081a 0x3aa2096c6b11ebd) (w 0x1de444886ab0672 0x862099c4d709b2 0x29440088910b82 0x1de20b2c731010e))) (q (q (w 0x5f618d83390932 0x10ec44884a7086d 0x10f4226817d18de 0x5140208165006e) (w 0x29642bc858f00ba 0xa24398840d0266 0x4ce519812d21a6 0x396420a8ca31121)) (q (w 0x3e5c52985f90ef2 0x2409690d30266 0x1d3c34a86ef0dfa 0x40416783ed0ea2) (w 0x4274594838f003e 0x103400d8dfd002a 0x3cc002904f1466 0x3bc76689a30e62)))) (q (q (q (w 0x28cc20683eb0002 0x40600089a3209e 0x48c2c784b30ef1 0x3e5c248805d098a) (w 0x17cc4e6845105ca 0x40401d8cc70bde 0x7c39880f3000a 0x4274594904f071e)) (q (w 0x369c00d8dfd002a 0x268c0778ecd00c6 0x48c28340f38002 0x17bc1728f9700ba) (w 0xe52080c5cf198e 0x28b43b587dd05be 0x1bc40f187fd0f2a 0xd6478941338246))) (q (q (w 0x15e427781e5010e 0x17fc22881010aea 0x10343858dfd1652 0x1740a280051346) (w 0x3cc48d89d70266 0x3bc7668a3307b6 0x1cdc00d80011b4e 0x5484e801f209e)) (q (w 0x45c1c6410180c6 0x8f406d81db066e 0x1fc5278180822f 0xfac1f681170386) (w 0x221c433823d007e 0x79464280870136 0x19943bc407f828a 0x1bbc1fd80970e22))))))) (q (q (q (q (q (q (w 0x362c3738cdd14da 0x37f400a909d209e 0x25e0038a330e16 0x29542c4848b090d) (w 0x3e5c10c88570f4a 0xbc0528d9b110e 0x5144ee8097010e 0x1e5c5688795148a)) (q (w 0x1f7420f831b1042 0x434c01d807f145a 0x275c099805d0202 0x1cdc6d383db1236) (w 0x268c827840d01e6 0x28cc00080ef1d9a 0x5484e8dfd1652 0x1fe00d801f00c6))) (q (q (w 0x219c1b181290ef1 0x404869803b00fe 0x10346fe8015213a 0x3cc48d89d71346) (w 0x40778ecd1466 0x1fe00f904f0e6e 0x3cc03f8adb07d9 0x28cc1ed89a3081a)) (q (w 0x686b904f0002 0x1de4869803b0129 0x3b3474d86ad16d2 0x106c378865f0fc6) (w 0xfd40b190d70562 0xeac3158a331bfa 0x3fe42f98e0680ff 0x3be402e886700fe)))) (q (q (q (w 0x1574685859d0b4a 0x6545a38f7d0ab6 0x2cf437a8abb0c56 0x45198da7143a) (w 0x2ca4827838f003e 0x37f40318015213a 0x1fe17b805c8003 0x3be5198a430001)) (q (w 0x1bbc32e86630249 0x81404a86ed0ad6 0xbfc766827901ee 0xe3c3bc86b30126) (w 0xb14000818b1652 0x1d6401d840b194a 0x5484e886721a6 0x2da43ee8a511bfa))) (q (q (w 0xfd400d841b0fc6 0x413c51980ef21ae 0x50c0094093803e 0xfec37382810dde) (w 0x6c0498c911d36 0x2c86b8da7003e 0x219c8698759058a 0x4e5198dfd00c6)) (q (w 0x1a543bc84631f2d 0x30246328e9b0b3a 0x4c50e8b3d0dea 0x7c869803b0eb2) (w 0x3443390d707ea 0x37f400a909d1652 0x3bc827840b080e 0x1aa43bc40139466))))) (q (q (q (q (w 0xa040b587590646 0x1cc0098bcd07f6 0x427400f82c5194a 0xfd40318da7002a) (w 0x28cc07790d70816 0x62c1f98867209e 0x62c6718a330002 0x4e8278a330002)) (q (w 0x26c1d98fef1569 0x3e5c8698ecd00ba 0x17e42ff86010006 0x5484e88670026) (w 0x435c1fa80631b4e 0x1d14374401381de 0xce433985670d96 0xf82049c757169a))) (q (q (w 0x1f9456587dd0ffe 0x18442688852812b 0x1b9c4a986ef0e8a 0x24c50e862b14aa) (w 0x221404a87790a06 0x53c86b8da7003e 0x101c0c5801307e6 0x3e5c3ab8dfd0816)) (q (w 0x246c2ff90d30bf2 0x3b340c989d7133a 0x18c00a909d0c02 0x28cc077840d1346) (w 0x1f745168001209e 0x221a049c7e51596 0x77c0458397053e 0x53c6d38093010e)))) (q (q (q (w 0x101c0c5801307e6 0x434c3ab8dfd0816 0x180476681930bfe 0x268c0318015213a) (w 0x413c51980ef081a 0x24e3ee8af10002 0x287402e85a52159 0x42746fe83b50766)) (q (w 0x102c0318da7002a 0x28cc07790d7080e 0x24c20d4095a09e 0x435c1fa801f012a) (w 0x39943ac409381de 0x6c2bc8af30dde 0xb5404985c3143a 0x4c000818b07e6))) (q (q (w 0x435c1fa8dfd0816 0x7c8278a3301de 0x25c1858758812b 0x106c3f08a45127a) (w 0xb542e18a1d0036 0x4c000818b07e6 0x3bc86b83f50816 0x25400f904f1466)) (q (w 0x24c00a909d1bfa 0x1bb4047862a812b 0x291404a82570a3e 0x287400d841b0fc2) (w 0xfcc16a80930b86 0xfd420590d70026 0x413c00f8a3301de 0x62c6fe8015213a)))))) (q (q (q (q (q (w 0xec3a540018002 0x4e31e863b1402 0xb1c25c87eb1381 0x18c1ad8a328037) (w 0x1dc0458e5a803f 0x277c3fb89da80c7 0x25ba03bc9c1110e 0x794413408f90d2)) (q (w 0x123c03a818b07ca 0x12ec211875e80eb 0x7414284170f56 0x3b44148323049a) (w 0x1ffc1a881e5033a 0x22b200eca2d14a2 0x21aa049c4e11032 0x20fc4f4409586fa))) (q (q (w 0x2a9c1c7843a812f 0x115416c8ee70d32 0xa2c365862f0896 0x1d5c3398339169a) (w 0x3be0ab857281db 0xbc01a83250309 0xa60a285730052 0x1d5c3d38fdf196d)) (q (w 0x163c42d40f385aa 0x45e66c904e8203 0xa2c14682bb04f9 0x19cc4e1865a824b) (w 0x1d5c791869910d6 0x163c0f590d68253 0x1de48698da70772 0x29fa099c05d143a)))) (q (q (q (w 0x17fc0994143881a 0x10ea0a7c35b139a 0x27340a78ccd0252 0x180441b8639022e) (w 0x1c5c2b94129a09e 0x1b8438f414f8dca 0x19641e8814f0ab6 0xd6c0ab84dd0eae)) (q (w 0x413a0a7c60106be 0x53c2b38165821e 0x13c0a441298252 0x2a9c01e857b06f6) (w 0x169443581650ad2 0x18043ab84dd19a2 0x4a40018639022e 0xbbc72b404f8bf2))) (q (q (w 0x100c634840b0ea2 0x15ec1bd82470736 0x18043ab803d01ce 0x17e40018117139a) (w 0x18e455380e790d6 0xc092804f0252 0x13e2fc87570252 0x49614682bb0f89)) (q (w 0xf43f9857b025d 0xb54092886b01ce 0x26bc31c87570006 0x13c48f86010bfe) (w 0x442073c35f0bf2 0x12ea088c9870766 0x37ec04d843d0a5a 0x2b443ee811110ce))))) (q (q (q (q (w 0x24c0f18797145a 0x21ac01e82d316b2 0x17fc4d786390eae 0x22b4091835f123e) (w 0x23d41ad895701ce 0x24e2fc8601009e 0x180443383bd210d 0x492088c9cd0bf2)) (q (w 0x1f3c3cc811105aa 0x13744f883b9072a 0x22b408d81230126 0x26bc4ab891f01ce) (w 0x18042ff804f11ea 0xd6c1a581170bf2 0x54c843404f86be 0x24e47a88ad0246))) (q (q (w 0x1e543b58df30721 0x255c45681230126 0xcc2049c8f5135e 0x1c1c3df8e4b0f4a) (w 0xedc4c289890f3e 0x2b441c883b3075e 0x1e543cb824f0ed6 0x26c8438fad0e82)) (q (w 0x48c10a82db0696 0x1f420481d881cf 0x78c71588cb0316 0x1f3c3cc8ab5142e) (w 0x48c07389ad04ba 0x9e44e686010bfe 0x369c10a87570cc2 0x45c08d805d06b6)))) (q (q (q (w 0xa44435809306be 0x115433082790c72 0x29b400188670eae 0x17e41a5835b009e) (w 0x180476685ff0c02 0x102c7948750809f 0x174c073d04f0127 0x159c32c8661056a)) (q (w 0x27343ab804f0dda 0x472027ca330c72 0x792088cc870a46 0x1bb2094ca9f0c8a) (w 0x31720a4c51f06be 0x2c05e414f855e 0x3f42914153800e 0x3b844f240fd8236))) (q (q (w 0x72c0de8a248237 0xc0a3849a82cb 0xbcc43541478bf2 0x5ae59e8ff918ca) (w 0x252a0bec1cf1329 0x156c604418d9276 0x273437a810f02d6 0x17fc369904f0026)) (q (w 0x22947268d7e831f 0x26c4b9419d929a 0x67402e90d31b4e 0x369c0918bac8353) (w 0x6ec86b81c980ba 0x17e4300829d0cd6 0x60c0238246839f 0x73c0018e71030a)))))))) (q (q (q (q (q (q (q (w 0xfd420683e3023a 0x1b9c425874f0696 0x27342fc86010eae 0x28cc0a4904f022e) (w 0x20e7c569031e 0x26420e7c1cf0dc2 0x26344ca88a51ffa 0x2020edc9871302)) (q (w 0x9ac34c843b0096 0x342423885088097 0x20636586cf0d32 0x776192800307a9) (w 0xf8c1ea8e710005 0x3f420efc7570ea2 0x10bc35141ef8eae 0x77210ac00508b6))) (q (q (w 0x20410a8aa7005e 0x13c08b85f90eae 0x63c2ff86d30026 0x413c5198c190dda) (w 0x30640a283d483bb 0x7742b9818f1466 0x4e446f8c1a8433 0x247c3ed8915161a)) (q (w 0x4c2fc86010432 0x5242ff86d3209e 0x28cc60c86ed0696 0x7742b9811f0756) (w 0x1e9c00181568273 0x7742b98139000a 0xac415f81df0e8a 0x27342fc8601056e)))) (q (q (q (w 0x9ac0c78149209e 0x73c60c86e50dda 0x91c07c41399466 0x3b9c20683370572) (w 0x77600187570f4e 0x8663768aa71465 0xc5407c809f048d 0x3cc15782b3081a)) (q (w 0x51410c82d503ba 0x17e430087570006 0x3064827804f022e 0x51609c8a33039e) (w 0x10340dd829d0351 0x18041a585f90bfe 0x12c2cc86a283bb 0x9ac16b83ef1e2e))) (q (q (w 0x19ac43381dd0ea2 0x17e43ab83170586 0x1b4c8278013139a 0x13c0c786ed0bfe) (w 0x45c07e856d0272 0x940158031000a 0x73c60c814502ae 0x12e3008a330292)) (q (w 0xd0c10381331f2d 0x10ec46984ad068a 0x17e43ab86c5090a 0x17fc3698013022e) (w 0x413c3a8804f031e 0xac2b6826b139a 0x30640a28157004a 0x12c15d8a330292))))) (q (q (q (q (w 0x772012c601039e 0x413c43380250cd6 0x28cc0e78c190dda 0x4ba012c145031e) (w 0x11477681dd8266 0x19ac1f185ab0492 0x9418c8339066e 0x55c018802b0096)) (q (w 0x18043ab814501fa 0x413c08b89cd0bf2 0x1bb413581490bfe 0x63c51981cf1832) (w 0x7640ee4025809e 0xcdc1f485ab008a 0xd40178fc30632 0x8543518aa7095a))) (q (q (w 0x19ac3a8875704d6 0x10ec33f8080808b 0x114025c6990672 0x402022c7570ea2) (w 0x7244ca88a5059a 0x6ec14e866b0d72 0x180402283f5081a 0x413c00989cd0bf2)) (q (w 0x1bb41a585ff0da6 0x28cc60c86e50dde 0x942b9804f031e 0x11608b80fd039e) (w 0x434a07ec19d11d9 0x3b34080cd7f0136 0x19ac02e88371b4e 0x1140a2c8671f2e)))) (q (q (q (w 0xd2c2fc86010bfe 0x63c5198c190dda 0x224c24c4045839e 0x28746d38779076a) (w 0xcdc0abd0d71f2e 0x3bac18b82070636 0x8545538035005e 0x9ac4e687510096)) (q (w 0xc3ab804f1832 0x942b985f9008a 0x63c0e786ed0272 0x1b4c82780131466) (w 0x116a025c1170bfe 0x103408884770052 0x15cc02280030096 0x73c3728139004a))) (q (q (w 0x13c08b85f90eae 0x17fc369904f0026 0x27c6df40259466 0xa618983150566) (w 0x11615c83371b7d 0xc4c01482890431 0x4442b18601008a 0x1d5c1f18117081a)) (q (w 0x3064372874503be 0x63c012855b0dda 0x17e44e6904f1466 0x1b240e481da8053) (w 0x29340dd866b08fe 0xa742ff87570b76 0xa022c6010bf2 0x10343a280450052)))))) (q (q (q (q (q (w 0x13c08b85f907ea 0x3064372818f209e 0x156c376834b1466 0x29c0794029804a) (w 0x156c10c4045835e 0x3e5c4498a588097 0x91c0bf83ab143a 0xdc52780a50d32)) (q (w 0xa7402580410512 0x15e436980130bf2 0x63c37785610ac6 0x17fc4e6904f0ea2) (w 0xb5408b86e50222 0x156c60c804507de 0x18040278149004a 0x55a04fca330052))) (q (q (w 0x762053caa30636 0x32dc16183e902ee 0x1a642568683014e 0xa2401b8a4f014a) (w 0x27c490804b0082 0x13c2fc86010b46 0x158c0c786d30026 0x156c60c86ed0ac2)) (q (w 0x413c0148751004a 0x1d5c2ff8a33139a 0x1a8c19c8b668097 0x1d5c02585bb085e) (w 0x9ac0c781170bf2 0x413c0148751004a 0xc0a24029939a 0x1bb460c834b0052)))) (q (q (q (w 0x17e430080250ab6 0x960c78a330bfe 0x41a5835b0289 0x1d6c15640298006) (w 0xa6a025c86b1ee2 0xb3c1ad875105de 0xa402580930816 0x4c519818f004a)) (q (w 0x1d5c369804f209e 0x27342fc86010bfe 0x1b7c128904e8027 0x3cac07389cd0026) (w 0x3192012c013139a 0x28ca014cff905e6 0xbdc4564025804a 0x135c16483ba8097))) (q (q (w 0x103c71383230256 0x1d5c754404f8856 0x4ec318409f866e 0x39e2cb824a814f) (w 0x1d5c36682bb0d91 0xc8c025895681e7 0x12e47a898713da 0x4132088c18b14cd)) (q (w 0x13e7cb81e1009e 0x7404381cd1c55 0x104c20d87dd1d9a 0x1d2c3a784a707ea) (w 0x7631f804f192a 0x2b2c25c85110c25 0x1f743f280870ffe 0x1e40e5841b01b6))))) (q (q (q (q (w 0x1ebc2a683f50826 0x1b3c040874f09a2 0x994029801d0c5e 0x197c21e856108aa) (w 0xafc15e8f9721ae 0x20b443383ab0792 0xe9c36f86e306ba 0x1d5c0a783a917ee)) (q (w 0x9ac31b89cd0bfe 0x18ac147838b0546 0x940a389c90026 0x26f200ec6010bf2) (w 0x118c2fb88a7077e 0x1d3c34a83f50ef2 0x3e5c86b804f0e96 0xe8c67d88670dbe))) (q (q (w 0x19cc15d82bf1dce 0x172468f865f0cc6 0x272400e85630ada 0x17fc3ab8147051e) (w 0x180401289cd0bf2 0x5ca00ec0130c56 0x26444528123091a 0x14e33b8720809f)) (q (w 0x3b9c3e280a704ad 0x272419b820b008e 0x18043ab8aa3053a 0x2053c28b0bf2) (w 0xa2c51980db83de 0x45e009862b004a 0x7aa095c2471709 0x369c3bc8139876a)))) (q (q (q (w 0x413c86b8f97143a 0x72c1f6413ba1a6 0x15cc0c281bd0dc6 0x4ac09d85791dd6) (w 0x2f40a984550082 0x1f1418b8fa9022e 0x17e42ff87571dce 0x28cc00e8601139a)) (q (w 0x9431580a70516 0x59412341178026 0x15b42b08187030a 0xae419b865f1e9a) (w 0x18043ab81170576 0x941458a330bf2 0x26ba08bc0130c56 0x413c0a18133025e))) (q (q (w 0x18044e682bb1e9a 0x29c1458a33003a 0x45c00980250c56 0x208bc5ff0bf2) (w 0x115475685730dc6 0x45c7738317017a 0xa2c30085ff0eae 0x45e00980250c56)) (q (w 0xa2c519833701b5 0x36e00980250c56 0x36c08b85790275 0x27342fc85ff014e) (w 0x4c3158025003a 0x3d345538000814f 0x29c15b82bf1dce 0x941458a330eae))))))) (q (q (q (q (q (q (w 0x413a053c0130c56 0x19dc5358561168e 0x4c3158025014e 0x28241d58052814f) (w 0x15e440287e7151e 0xc8c26b85190972 0x2a345a48a6880a7 0x296c45240db93be)) (q (w 0x14c25c88ed129a 0x263a029c0db09ae 0x23b44a68985009e 0x1fe191807e809f) (w 0x24244ac805b1d1d 0x6ec191807f12aa 0x12c02785ff09ae 0x1de430085f91392))) (q (q (w 0x18ac01280530842 0x219c02589c90026 0x17e400e80a70006 0xc8c17b404b8c02) (w 0x25444c089b9114e 0x742ff804b11de 0x29c43385f90006 0x26c0dd404b8c02)) (q (w 0x12c2ff90d3009f 0x219a025c0a710ce 0x18dc02580ed009e 0x13e01280130c56) (w 0x103465986df20d5 0xf8c042807480a7 0x1d3c6828a2d14a2 0x115436f8aa70fba)))) (q (q (q (w 0x3df432f80011412 0x1d5c18d82b7055e 0x413c02989c90ce6 0x9ac00e85f90006) (w 0x18042ff80c1139a 0x18ac31b804b01da 0x3ba029c0250026 0xa4400086e306be)) (q (w 0x20421d865f1d12 0x1b3c36587af0d32 0x19cc2ff875700a6 0x17e4001904f0c02) (w 0x18dc02580ed003a 0x14e00980250c56 0xe3c335834b0351 0x1c3c069843b01ce))) (q (q (w 0x413c86b8053067e 0x742ff804f0376 0x3b400189c910ce 0x4c31586370096) (w 0x28cc30085f9004a 0x2009c5ff21a6 0x413c00989cd06fa 0x961ab8000803b)) (q (w 0x2f52025c3391389 0x13e57e8ed31a0a 0x198c332865d07f5 0x29141c9871504f2) (w 0x106c27f87e115e2 0x18843358a1d040e 0x15e42ce855d0b3e 0x435c62d84a707ea))))) (q (q (q (q (w 0xd2c64a874b0e9e 0x413c3bc8da70002 0x1ac4523890680a7 0x27d44c583b9043e) (w 0x174036826f04e6 0x167c30d8bd50132 0x1de46d385790aba 0x413c2f789a30bd6)) (q (w 0xa046f683fa80b7 0x3f6c06b407584f2 0x268c103810d0446 0x1c7c50e407fa1ae) (w 0x1fc110894f0756 0x41a590d70646 0x1b84371805b00ea 0xd5c2f7803b003a))) (q (q (w 0x7c6d38a330002 0x22dc2b7405b8ef2 0x413c27f90d680ff 0x41ad8da70772) (w 0x14a040ca331bfa 0x4c1ad86e1009e 0x28cc0008357209e 0x244447404f9bfa)) (q (w 0x1de477c815f065a 0x1d4420f8699128e 0x2bcc43183f50fce 0x13c37286ef0e26) (w 0xe7c78e90d701ee 0xe5408f81231d9a 0xd2c103808115e2 0x16542bc83570026)))) (q (q (q (w 0x369c2cf805d0772 0x28cc6fe800106b6 0x413c2cd859d143a 0x23ac579405397aa) (w 0x1bbc86b83f5081a 0x13ec253874b0ea2 0x166c5ea80530c42 0x15e482783570026)) (q (w 0x167c02e83b90b2a 0x37f4000835b1b4e 0x14e2ce8a1d1466 0x219c03686a900b5) (w 0x4b4276807f088e 0xec2f585e715ce 0x28cc00083570026 0x2694029904f1bfa))) (q (q (w 0x1fe08f8bac80b7 0x28741fa8571076a 0x31943a886e121ae 0xd6c6d3834b0e96) (w 0x4c02d861f040e 0x37f4519800106ae 0x2064d28053209e 0x10ec6278c910411)) (q (w 0x97c30e856f08e2 0x13a042c3570026 0x129c042851d0dc6 0x14c02d861d0102) (w 0x41ab904f0026 0x13e4d28dfd1466 0x14e1408ac316ed 0x106c3ee8af10726)))))) (q (q (q (q (q (w 0x75c4338a1d076a 0x435c1fa806f0c4e 0x1d3c6598c95199a 0x147437086e30876) (w 0xd5c82780130696 0x37f4000835b1b4e 0x13c7cb89a51466 0x2061da8bac80b7)) (q (w 0xfd420690d700de 0xd6c6d3834b209e 0x2165198dfd0002 0x78c433818b1ded) (w 0x1744a18ecd210e 0x2bc43cc88591706 0x312c1ad8da70f9e 0x1b94377844721a6))) (q (q (w 0x2874042844b0c56 0x47c2b78475168e 0xd5c82780130ae2 0x3e5c6fe8a330002) (w 0xed486b4091809e 0x41ad8da70133 0x268a053ca331bfa 0x10fc107886714fe)) (q (w 0x1c4c74c860b1d9a 0x2445688859040e 0x29c1ca87cd15e2 0x1b9450e86ef010a) (w 0x11d431590d3168e 0x369c1a5844b088e 0x9640278f9706b6 0x15c408f835f1896)))) (q (q (q (w 0x4c02d856f087a 0x28cc0008357209e 0x5d431540919bfa 0x15bc048843b19b2) (w 0xd5c827801300b6 0x26946fe8a330002 0x15c408f808480b7 0x1d2c63286e1143a)) (q (w 0x41ab904f0026 0x13c7cb8dfd1466 0x219c23190d28123 0xd5c0098ef90d5a) (w 0x3e5c6fe8a330002 0x1d443340a7809e 0x41ad8da70d66 0x612060ca331bfa))) (q (q (w 0x4cc01780411cfa 0x29c060812d08b6 0x1f743718af11556 0x47c20d85710aea) (w 0x302450e8085076a 0x1a5434c87450ef2 0x1bc1bd886b0122 0x103420590d70eb2)) (q (w 0x4c1a583f507c6 0xd6c6d38357209e 0x26945198dfd0002 0x10d4217804f1f2e) (w 0x2d4c1fd402f80b6 0x1d41cc87cd1072 0xd2c627812d10ce 0x15c408f835b1b4e))))) (q (q (q (q (w 0xd5c009856f087a 0x2166fe8a330002 0x1f345b48c5321ad 0x24682787510d2a) (w 0x434c04880990729 0x21477c8ae310ce 0x1a642b88779023e 0x1b8436f84a1094e)) (q (w 0x3fe43a78751143a 0xd2c02d842f005e 0x369c1ab904f0026 0x28cc6fe800106b6) (w 0x3b32017c04f1f2e 0x81c037821b1f9a 0x31f202dd0d71466 0x16a042c62b0dc6))) (q (q (w 0x413c519806f081a 0x1be2c6831880b7 0x2a9c05c845106b1 0x4c1af806f05aa) (w 0x37f4519800106ae 0x37f4096803a8123 0x28ac2528bdc8133 0x4c002893d14ee)) (q (w 0x2694519800106ae 0x29e6fe802f0076 0x13441cc87c90c21 0x111c6b0806d023e) (w 0xd6c6d3834b0876 0x21466c85cf134a 0x3e5c02d802f0076 0xd5c8278013009e)))) (q (q (q (w 0x1b66fe8a330002 0xc0c6f18321110d 0x1f343e787b90f32 0x47c1d5818281a7) (w 0x17406983990726 0x284766824712e6 0x268c3db80870162 0x129424f85f30996)) (q (w 0x16c053825900da 0x4c1af834b21ae 0xd6c6d38357209e 0x13c7cb8a330002) (w 0x2644338dfd0076 0x2c8c50e406d805e 0x435c11083b50756 0xd6c6d3834b209e))) (q (q (w 0x2644338a330002 0xec03686a90ef2 0x4c02d8dfd005e 0x13c7cb8a3306ae) (w 0x242036cdfd0002 0x9e403a88670d62 0xbc01d808500da 0x37f4000835b1b4e)) (q (w 0x4c3ac402f9466 0x37f4519800106ae 0xfd4289805c80db 0x4e450e8ff90b4a) (w 0x41ad8da7209e 0x1f9c6fe803b1466 0xbc2bc8efd1056 0x1d60278f9721a6))))))))) (q (q (q (q (q (q (q (w 0x1aac042c77921ae 0x41ab801300b6 0x13c7cb8dfd1466 0xd6c0298da68123) (w 0x14e5198dfd0002 0x16c0298c910109 0xd5c009809110ce 0x3e5c6fe8a330002)) (q (w 0x302042c06d009e 0x1ab435886a90c56 0x172042c06d010a 0xed41d98a1d0b4a) (w 0xd2c86b805b0442 0xd6c6d383570026 0x3e5c5198dfd0002 0x246042802f009e))) (q (q (w 0x1d404cc6b110cd 0x4c86b805b0122 0x37f4519800106ae 0x1d63bc804f1f2e) (w 0x2aac1da8af109fd 0x28742d0815a8123 0xec02d90d70122 0x1d474d86a919b2)) (q (w 0xd5c82780130696 0x37f4000835b1b4e 0x15e40278f971466 0x4c3ac8085005e) (w 0x37f4519800106ae 0x1d602680f88027 0x1832042c28910cd 0x22c2048c60f08ca)))) (q (q (q (w 0x33dc2aa895d024e 0x261c11188888143 0xda053c1b511a2 0x60201bc13d016a) (w 0x23a060c03f046e 0x2074269822d1532 0x46416b8f42811f 0x10347a28a3c81a7)) (q (w 0x39e19c86f681b7 0x3b619983371cb5 0x34ca077c40d1135 0x13ca052c0a5007e) (w 0x2f4a07bc4fb0a0a 0x4362f7867b17f6 0xf045ea84f501ed 0x8344c540f79946))) (q (q (w 0x235a08bc8f911aa 0x141ac41239dba 0xbac1779072825b 0x2874029894e825f) (w 0xffa099c34b1b4e 0x101c222407580ea 0x198c01c87d28273 0x2b4471a80cd1436)) (q (w 0xcb426d8b690efa 0x47c0888a868073 0xe43cb81e703ca 0xcb40c8896d1bfa) (w 0x4bc34e40cd8116 0x299c07084950ede 0x47c543818b0336 0x1d5c09481e703ca))))) (q (q (q (q (w 0x186430b85e70bde 0x17e42fe88f30c2a 0x45423040e193b2 0x44607c818906f6) (w 0x1a6c26f88751bf9 0x13424186c90e86 0x25b41d583f50222 0xc6c0c8841f083a)) (q (w 0x3344ef808b0eae 0x26b446789851262 0x32846fe413b91e6 0xf14366862b0e86) (w 0x38451687dd0276 0x1d5c04580cd13be 0x186430b85e70bf2 0x17ec4d688f30c2a))) (q (q (w 0x17bc4988985119e 0x3364ec8ae70bfa 0x38c072869b07bd 0x4444b6413b9fb2) (w 0x10741d583f507ee 0x4ec18d8145883e 0x1d5c0708a2d0fba 0x186430b85eb0bce)) (q (w 0x24c44c288cf0c2a 0x221c02485fd0bde 0x3864ec8ae7019a 0x24c44c28145119d) (w 0x12541e5873c828b 0x2a1c0c581870336 0x4a40f381e5023e 0xeac460412993b2)))) (q (q (q (w 0x9c43148f6f01f2 0x18427b808304ce 0xc8c07180e5127e 0x28b43ee81450636) (w 0x17e407089df0252 0x186430b85eb0bce 0x24c44c288f30c2a 0x221c02485fd0bde)) (q (w 0x3864ec8ae7019a 0xd2c1a98aab1b25 0x37f437e86e90272 0x1f744f1827915e2) (w 0x51484685210632 0xcdc26f800b00ca 0xbb448b831b0676 0x26c06e80e3127e))) (q (q (w 0x221c02480e1010e 0x27644c28ae7019a 0x17ec3ab88f3135a 0x17ac2f385ef0bf2) (w 0x17f430a86190c2e 0x61c1c0818080cb 0x3862f78948819b 0x268a094d0d500c9)) (q (w 0xadc00741398bde 0x61c066893905da 0x21c08f80dd01c6 0x64c1068de303c6) (w 0x17e46fe82930272 0x186430b85e70bde 0x4a451680650c2a 0x4a62fe8ecc801f)))))) (q (q (q (q (q (w 0x3d0c5b9400f801e 0xb9c74e814581f2 0x20c34982710c52 0x51e07180e500c2) (w 0x4bc17582e30289 0xadc03a412f84e2 0x1ccc2304075855a 0x3342038357028b)) (q (w 0x37f40a3812f00ea 0x185c2f585e70bde 0x17e447c86150c32 0x17f453185fd1d76) (w 0x2a3c72b8944828f 0x21dc398877900be 0x18a486b89a3041a 0x18406780830276))) (q (q (w 0x185c2f585ef0eae 0x41c1f540618c32 0xccc062408387de 0x24e417080070016) (w 0x20c4a440c5819a 0xfb439a40cf871a 0x33c1e183771616 0x10641fa80c50056)) (q (w 0xadc18d83ab118e 0x33e3748dfc818b 0x435c083c20d083d 0x184072831b018a) (w 0x179c2f785f90bf6 0x17f430a86190c2e 0x51c00787dd00ca 0x582007c3ab0866)))) (q (q (q (w 0x2c00689390786 0xadc1768917000a 0x17f400780dd01c6 0x17ac2f385ef0bf2) (w 0x10cc30a86190c2e 0x45429080ce801b 0x62407c838906f6 0x179c2f785f9001a)) (q (w 0x2802006c6150c32 0x3457382930e5a 0xd22006c0650bf2 0x3e13782730bc6) (w 0x4444bb803910f9 0x10741d583f507ee 0x1e5c51687dd020e 0x22c06b40619bc6))) (q (q (w 0x185430c85e700c2 0x17bc02b8ae70636 0x3400785fd00ca 0x435439d87570c2e) (w 0x44402f406180ca 0x10741d583f507ee 0x378c51687dd020e 0x44455c896a80bf)) (q (w 0x10741d583f507ee 0x78c51687dd020e 0xcd432180cd023e 0x17c71588670672) (w 0x17ec0c9806121aa 0x19430a86190bce 0xc6c2f785fd00ae 0x1d5c30b800d001e))))) (q (q (q (q (w 0xfd4088873480bf 0x18620f841d0756 0x4bc03a811f0199 0x28b46fe80e1064e) (w 0x15c30a86190bce 0x3c57385f90bfa 0x3443887570c2e 0x1d62f785fb1196)) (q (w 0x231c03a87dd00c1 0x185430c85e700be 0x17bc2fe805700ca 0x44202fc00d0636) (w 0x1860c480f9070a 0xe7472d846907a5 0x3d2c0a282b706ee 0xe346f04075856e))) (q (q (w 0x3d2c03a80cd1272 0x17c5318061056e 0x17bc2fe8757001e 0x185430c86170bce) (w 0x2d5c1f6400f801a 0x17e0c080cd06f6 0x219c57887dd07ad 0x5844748eab072a)) (q (w 0x1ccc0a2834b073a 0x23b43ab805f023e 0xe203ac0610756 0x1f8c47f83171282) (w 0x3d2c20d86cd0562 0xeac03a83f50e92 0x21cc02b875700c2 0x3aec53188ed11de)))) (q (q (q (w 0x185c2f385f90bf6 0x17f400686150c32 0xab201cc00f0bde 0x1b3c34d8439057e) (w 0xf5c5e2888d0d9a 0xeac02b8757083e 0x299c461407590ce 0x47c098818b1bfa)) (q (w 0x378c0f381e5119a 0x435403a87dd145a 0x17e42fd88671c56 0x17bc2fe80570c2e) (w 0x33403189b280eb 0x64c6f181e3023e 0x15c2fd8a2d0272 0xc5416783170562))) (q (q (w 0x185403080750eae 0x17f42f785e70c32 0x3400780391466 0x3c5c517406380ca) (w 0x17e0308b1b00be 0xfd41bf841b1cb9 0xb5403187dd00be 0xc5c18a82b1059e)) (q (w 0x28cc03083ab00ea 0x179c3ab800f0072 0x15c03286150c32 0x3e2f785fd001a) (w 0x28cc030839d07e5 0x58405e806900d6 0x3c0a989390056 0x17bc2fc85fb001a))))))) (q (q (q (q (q (q (w 0x17f430a86190bce 0x64c0cb88c4801b 0xe606a8064801f 0x9cc149872d1f0d) (w 0x2b9c13785f904ea 0x99c156405f80ca 0x2d5c51c406184d2 0x69c24087210e06)) (q (w 0x3dbc6f08d2100ea 0x17ac156840b0e66 0x120c03286150c32 0x13402180610092) (w 0x3401c805f0866 0x33a031c5fd0bde 0x60c1f683831046 0x101c08a83550e66))) (q (q (w 0x17bc2fc806100c6 0x17f401c86150c32 0x17c021804d0866 0x5842404061801a) (w 0x11841bd8f2d06ee 0x37f2031c271080e 0x1edc24081611e86 0x18c15682d30816)) (q (w 0x17ac30c80430016 0x17bc02685f90bce 0x3401c805f0866 0x3d6403a40698bfa) (w 0x1d5c1e58b1d1e86 0x102c021804900ca 0x10cc2f7804d055a 0x342fe803900be)))) (q (q (q (w 0x5645a383d280cb 0xab4169806900ca 0x17e4030800b00c6 0x18642f585e70bde) (w 0x10cc2fe80390c2a 0x17c0218483009a 0x25b2006c129001a 0x20a007cf7b001e)) (q (w 0x3c73d840b059e 0x2f7c02e400f8316 0x369c50e805510c6 0x226c56c90d71346) (w 0x3d04377835b07b6 0x1b4c2f78ca109aa 0x17f46fe81290816 0xe62fc85e7001a))) (q (q (w 0x40f4080800f10cd 0x46d3805d0696 0x1cf408c81b2801f 0x1d5c1ec800f0087) (w 0x2d1a007c40b1136 0xe4315800f0cea 0xffc57386150bde 0x17ec00685fd0252)) (q (w 0x3e2fc8dfd0526 0xeac59180430cd5 0x3c84e40398816 0xffc00686150072) (w 0x3e6fe85f90526 0x28ca01cc67515cd 0x1bd4604400f801e 0x14840828bf68087))))) (q (q (q (q (w 0x2026cfb9051e 0x369c81e80558696 0x1741a5907880bf 0x18686b80011b4e) (w 0x17bc44d8ea107ea 0x342fe909d04d6 0x28cc650862b009a 0x37f400785f90bce)) (q (w 0xd2c47380fc80c7 0xcfc433906b1c56 0x67c3a4831b0672 0x134335806301e6) (w 0x17ec3ab8ca10c56 0x226c30b85eb0bce 0xa4c2f7800d0bfa 0x28cc13581290bf2))) (q (q (w 0x18546fe800f0086 0x99404f82f4809b 0x14c440b886705aa 0x37641f782c521ae) (w 0x19ac02f818b1a4e 0x17e44d909d02da 0x34c0a282870751 0x3cc39d805f06b6)) (q (w 0x28cc02687430e8e 0x185c2f785f90bfa 0x10c1358129001a 0x3630a8dfd001e) (w 0x101c6fe86fd10e9 0x36519800d0bf2 0x67a007c6d31bf9 0x85c43d404d8d32)))) (q (q (q (w 0x10c07d405f929a 0x3dc400b83ea80c7 0xf6c57e82ad012a 0x2bf40318dfc802f) (w 0x18e0068a331a1e 0x42741fa80ef00c1 0x17e438c83c90e9e 0x16c42fe8a33001a)) (q (w 0x3df40ca862a80c3 0x3457e85f91e82 0x169c0308dfd1466 0x17f4687801700c6) (w 0x202030ca33001a 0x287484e834b0262 0x3b3400f80011b4e 0x1846fe83f50bfa))) (q (q (w 0x8344d140638bf2 0x103403185fd1d9a 0x29ca031d0d71466 0xe52032c35b028a) (w 0xed409883010f96 0x286447e895f0136 0x22f41da8c3e80d3 0x1cc44f18955150e)) (q (w 0x7a203acecd0136 0xed40988c711612 0x286447e895f0136 0xc2203ad09d00ea) (w 0x257c44883b5042e 0x286447e89f7124e 0x1cc45688076812b 0x369c09881e90f2e)))))) (q (q (q (q (q (w 0x21c04a8ecd213a 0xabc02283190362 0x219c65b8125066e 0xf6c3ab873b00ea) (w 0x37842fc909d0bfa 0xfbc0c583eb0696 0x219c03a90d2808b 0x11434c819f0096)) (q (w 0xfbc1a586df0316 0x1bec3a8873707d6 0x1d3c37e801721ae 0x17ec0068afd00c6) (w 0x28cc0308dfd0eae 0x1892022c5fd0bf2 0x1343a8404b89b6 0x1d3c37e80170df6))) (q (q (w 0x1d5c0068afd00c6 0x1362fe8a331bfa 0x1de51983e90001 0x27c12c4095808a) (w 0x205c47940bd85aa 0x81c12187310cd6 0x12b4191834300d2 0x17e484e86a30ef2)) (q (w 0x132062c5fd10ce 0x1d3c37e8017067e 0x345198dfd00c6 0x31439d40cd8bfa) (w 0x13ec05e8ca5019a 0x5c86b86fb0ea2 0x3457e874f0dfa 0x11416285fd00c2)))) (q (q (q (w 0xfb41a58dfd1bb2 0x2f65198063012a 0x23cc543879906c9 0x1a418087310f76) (w 0x1a684e81bf0642 0x1a41b988830465 0xce402640699c56 0x18c3a786fd002e)) (q (w 0x17f40068a331bfa 0x6c0458ecc809b 0x12c26d88450ffe 0x1cec3bc816f037e) (w 0xb5412c8289009a 0x1b7c05e806910ce 0x2541f68dd90696 0x1d4434a8045058a))) (q (q (w 0x1d3c37e801721ae 0x37f42fd800d00c6 0x17f42fc8a3300c2 0x28f415b8eaa8037) (w 0x29cc069806501b6 0x1bf400b801b06b6 0x1d5c6fe80630e9e 0x5e519800d0bfa)) (q (w 0x28cc00b85150125 0x1d5c72b401b801a 0x28cc205875105de 0x435a022c017001a) (w 0x6e47fc886700ea 0x1cec4e885f90bfa 0x62c049834b1e46 0x3420587511b3a))))) (q (q (q (w 0x6c0228a33002e 0x5e1c18608801b 0xa9a00dc0251bf9 0x3ea012cec9094e) (w 0x2c8c0218fb106fe 0x17c480440459ff2 0x13610f88d08097 0x136404587e90f2d)) (q (w 0xd40964061864e 0x180c05d83191b9e 0x196006825e80c7 0x146a034cc330489) (w 0xa402240758b02 0x22e00e8dfc808b 0x20c45918bd920f5 0x1c9450540938dea))) (q (w 0x17e02f88e8812b 0x37f205ec0d91bf9 0x414533401f803e 0xd6c60c8fdd0212) (w 0x37f41ad8000818b 0x140598932819b 0x167 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,178),(1,123160269013145),(4,1026919682631073927),(6,16980386015),(7,115),(8,657604719695413264),(9,215),(10,1458263),(11,139102986379445),(12,562165413741641321675455296180960576946210),(13,1532085),(14,16309280983),(15,183),(16,36574175471421784959868953),(18,1121528813870227632),(20,1139547611231649965),(22,1094477526070321287),(23,1769687),(27,59848285179034902077702279),(28,76473745618639724729868509),(29,133605495595214),(30,8412557569709195894923),(33,1139547611231617193),(34,1139547611231650008),(37,1139544310683238557),(38,8264843959344669401113),(39,1843415),(40,70427603630808318149271692),(41,15435423783),(42,51),(43,86871888756769),(44,123323051700608133906350132),(45,14898962465),(46,1245208),(47,819742003264143393),(48,255044967754003262176997064721),(49,71939572701689532458025119),(50,76473524235189543006568655),(52,71939277558301695554011275),(54,1949911),(55,71938724025357503626002578),(58,12359863518272464486432),(59,1400987),(61,1071952929722081295),(63,45639348037428601246072864),(64,36572404390318332344270870),(65,6936818038314202529935),(66,92919940833326),(69,1827031),(71,123157785804833),(72,106394327247843223807918159),(73,626472924476817991813362712760),(74,15436062822),(75,1035951070201561121),(76,16040714286),(79,1004398935513636999),(80,846820506821127387566534443087),(82,435807790716356108556700885127),(83,123155772473377),(86,67708074110142646372671631),(89,8486434621845811880075),(94,122058341539918),(96,65287861012938631364616327),(97,963870386419859607),(98,1094498968627798199),(100,37783396393906147640672288),(101,11843201539279130247199),(102,1532087),(103,16376283314),(111,36574286124867380379582496),(115,8892335047412259610793),(116,708186330525489717430808944659),(117,6957173539756478022558477596229657),(118,6641625099887354978334),(119,9334903784441547784225),(120,2515266406971510306941989988876316),(121,1085497267535347881),(122,1121530463137374361),(123,68917073752784357771419793),(133,13208332681419566997542),(134,5132056289260196206371665603698833),(135,1139547611231699154),(137,66496823744058005826723980),(139,125904685858849),(141,138546787246155),(144,66800826086393288456257672),(145,7626800098753644282063944331755574),(149,37222116291050888817349565011710836872),(153,614087779435597480428436840480),(154,59),(161,9335146978822566682758),(166,1094507216642728117),(170,842260551895695494),(177,1139535512979595432),(181,626472924476817994562544238760),(182,963870386419859479),(183,5030631862748276263157399928823974),(188,15033909344),(190,1117015863494377505),(198,1116994974383554617),(204,1099011914909606109),(223,1179664),(232,9335174031211086225629),(234,76472675473257231524511897),(260,1139544312495481045),(282,1013413282802032797),(296,9335151504415446753448),(299,94018043199622),(300,98416089710726),(301,124804368777350),(306,92918531571846),(307,95117554827398),(308,99515601338502),(317,102264380407942),(319,113643491624268673533354039),(333,71939572589096243238879400),(334,123155906789409),(336,71939572589095693147291782),(340,716156463526002742),(342,68915671611059932532818076),(352,8264961087019841667105),(360,8892118868581690892434),(366,76472675437228434505547921),(383,11142342363015744405542),(386,1139543211977072800),(390,12987503189936136970272),(392,1139540462124204220),(402,589328374371474593181169139854),(416,55617266144289887205113992),(419,139101979648157),(422,9150409306712719835270),(428,8191286722713302974602),(432,851282596369686674),(435,6899798441129268748321),(439,1040450275608486038),(440,2064570),(444,1094498968627798197),(445,116560246309013),(454,1026919682966642856),(463,8412728728488221335697),(470,53198639728292136364368008),(472,9335174022960654942376),(494,126458401448087),(509,1884262),(511,8966144558197707735208),(534,596759038323855116733842325664),(548,7674777890850203615367),(556,963885233048445062),(561,279807093454649707523289243680),(569,589328375662908828270603133070),(571,7416487435122425118868),(572,8855446081008154804368),(573,72544146395566073649102998),(574,72846562074686396581355654),(576,564567458592767445992035500180),(590,8781650092016235233422),(597,1085463729074946190),(599,133605830647955),(603,71939498824640145560690827),(611,936862535504150670),(626,11843318655411645177888),(628,1085492868750647503),(629,9335052403229385285789),(630,1026944424327389391),(636,1085492869623087313),(637,1026944424327389329),(639,1020139065046356348182167224352),(640,614090803558058118686878875786),(650,12550856883),(658,80273610948699),(659,65289410557456870878118033),(681,12986944724889504055321),(687,14564352151),(699,123155504037921),(703,9298122867041077305433),(712,932341891634372743),(713,8191142586083341181063),(717,9335079445721964552407),(724,8892357587953001930905),(727,9335079445722031136913),(729,12483428368),(731,5132066197314019215469570044534936),(732,614086269754220192650973413528),(735,15237447501882203758617),(744,8154397743114857177230),(745,1026919682631073959),(751,1139544862250991793),(754,60147306544628731920924694),(756,68010268667061703579771020),(758,1103501218134016168),(787,16175055023),(788,7674696810111240904840),(789,1884387),(790,16040878255),(801,71939498793112199188775054),(806,9187577554025263595719),(808,1134986275297042479),(821,136351656902713),(822,8855446079355061403737),(832,8191268687422998847627),(834,9335079445721628532881),(835,74962293209714411527602344),(836,1117024664621220008),(837,76473450448213248302579872),(838,255041945181199821217651351566),(843,9335174022963675127968),(850,134700644655253),(858,139104932921560),(861,131951059410991),(863,968361341193633816),(864,8191196629278802469009),(875,1819518576525467666),(876,1085470876840091821),(877,2398324453952576544793),(896,1139547611030061237),(898,1085463728873529489),(900,9298276039463032750258),(913,932341341542989959),(916,8892330556458291216526),(917,6899793937529641377825),(919,932353986262196362),(938,76473561182720885484126380),(942,1860017436120989718),(950,9335065933272942092441),(955,1099011912291958931),(956,1966192),(959,15200626059232449781792),(960,1085494517749383337),(962,3449113),(963,3514649),(965,2398328957001978265617),(968,8892344075503443116185),(973,6641602578036832870431),(985,702640713217318928),(988,3481903),(1000,3547447),(1004,1085497266528452713),(1011,3547457),(1014,4868332964280395761704454691864623),(1020,1035908187906162790),(1022,16926990787607296603275286),(1023,3383631),(1025,299610809352780439751368302624),(1027,8486466127797655748697),(1030,1008919576832491553),(1032,3514711),(1038,1523776),(1048,76473745663674070125183129),(1049,9335079445721024553113),(1050,3383655),(1052,3481959),(1053,102816619511962),(1056,122607224742041),(1057,136355885326525),(1059,1040445325121503367),(1062,6457076578413041164321),(1074,8302034751047790600395),(1075,1425454),(1101,86871888822305),(1108,76471457956619870029299846),(1116,1117015867252736089),(1134,455612715245090992391564951686),(1135,5829828728713110102049),(1137,702645114417717281),(1138,7896026202252887867535),(1147,1080925489729904671),(1152,932333094467477639),(1157,4503145590547870250863577975439414),(1160,80273610948672),(1162,927821796849270862),(1164,1139544862250991787),(1167,1008886590141939808),(1168,846779546028187787),(1176,86871888314401),(1180,534854175943384603354314457224),(1185,972895731106177177),(1191,36572404367797585294180384),(1202,1139513521471742109),(1209,2398324455051618361358),(1210,1008919575892967457),(1212,1008885488482263073),(1215,123155906379809),(1225,4888650045273050160979254972964896),(1231,123155503726625),(1233,1277980),(1234,229),(1236,123155906248737),(1245,11437274089914821189654),(1252,123155906756641),(1264,1080987069696835665),(1267,1008905284121591904),(1278,123160135016604),(1281,648567828726947869),(1286,8855473083357954695207),(1287,1134992876326101023),(1288,9150620988537844391975),(1294,2031736),(1296,8486322008206566809616),(1297,73450656103665879947215002),(1299,100949475365906288218857546),(1300,125359158403281),(1301,8781650092015966339210),(1302,3383583),(1304,12617969311017995788313),(1305,186),(1306,12618009843414642122777),(1308,8965959888621007880326),(1314,3449209),(1317,1094484123408851079),(1319,1026940026482163865),(1320,3383599),(1326,13872496542763753201752),(1327,12987052816778924843040),(1330,3088695),(1331,1094477526070411414),(1336,36574286084320138245832736),(1341,13624746122),(1342,1026937277300465809),(1343,8965964399368870273158),(1345,3547423),(1351,11806425149669892284448),(1352,842269349062525062),(1361,123155906691105),(1362,106393368057717874364260432),(1363,1094477525801844870),(1365,11437526296992653131814),(1373,1139547611231568050),(1381,3514721),(1384,3481935),(1388,67),(1391,1134987379708313724),(1392,9335079445721628926112),(1394,9335079445721024561305),(1395,1139536065151606984),(1397,67705712620638843091812430),(1400,3383607),(1401,36574286084320138514333728),(1403,67707778714526292569571424),(1404,1544765462205054998),(1410,3383639),(1411,3088727),(1414,819735405792378934),(1417,29319845722928921377816598),(1418,1117015865104793657),(1419,8191286716664982528139),(1423,8191142586633432547467),(1424,8191196629828960985235),(1435,842260551895662682),(1436,8191196638075298168971),(1437,932341340804694166),(1438,1139547611231699122),(1439,15503990991),(1443,1139547611231748312),(1446,1085494517078286505),(1450,19647110820264355939139598),(1454,10588822942266880737311),(1459,1085498366644265136),(1460,3481969),(1474,455616342022563348727372857480),(1476,136346555850807),(1477,1134975283938926647),(1479,71938724056882700748931207),(1483,108202661326189092844003375),(1485,596759038729692485308101558416),(1493,279794095952431733781381193750),(1501,1085497268072218825),(1504,113648362087171719690911800),(1505,1085491220020134095),(1509,13577366650333239574576),(1516,1121521666642092236),(1526,4219236424356049666835867795292294),(1528,34156139261156903793066016),(1531,1094477526070509718),(1533,1013431976714641568),(1536,12987016787981636993041),(1537,133605831188693),(1538,1013412731167121555),(1541,19647110851799450076315670),(1555,29319698144468883111936022),(1556,1026944424662892697),(1560,932341341543014542),(1564,29319698112943136233275424),(1566,1396214294534086678),(1586,1139547611231781084),(1592,11437373169657520209951),(1595,1139544312227045589),(1597,9335151509363786260680),(1598,1040450275608510671),(1600,1076448282543308939),(1603,134702188167317),(1606,133605831123122),(1608,16175128798),(1610,1139544862251253964),(1617,1013431975707648145),(1618,95669055742095),(1631,999886538719502471),(1635,1139536064882999453),(1636,626470506366937860168507170961),(1637,11806353092076122865689),(1641,1085498367919333552),(1645,8191327264457341984921),(1647,11806479221453327106080),(1650,215421214094086426220741001247),(1658,123616354638624696635285538),(1659,12618036865563303231567),(1660,8892357587952868188320),(1662,2515308503280075497716417898545186),(1666,1139544862318362829),(1668,1085492868750647441),(1669,1121521666105204940),(1670,1121521666105114777),(1683,1080949679992332315),(1689,53199119357155448965939336),(1691,1139544862318100653),(1694,932347937874485393),(1702,10551929453568162258958),(1705,15503966415),(1708,9187564043225576104141),(1709,1117015867454570701),(1711,8781582533071002132619),(1713,1094477525197996179),(1714,1026942225236975816),(1715,819754099772031030),(1716,12987052816778589241376),(1726,76473745596118427655340192),(1731,8191178615430451503246),(1736,16912924726),(1737,12483739702),(1740,6715331001493094449206),(1743,1116992773347090489),(1746,819740897712545809),(1747,1490998),(1756,851283146058317978),(1757,102816485294234),(1758,8302034753246746378385),(1760,819708462119526425),(1761,133605831155925),(1766,119311374639250),(1769,819708462119526417),(1771,1013412731167154318),(1772,1094478076094660755),(1775,9335169526511208620205),(1776,103366643761299),(1783,98416425255046),(1790,242),(1802,963870386017198219),(1803,8486511180284925698087),(1814,2064448),(1815,16913268832),(1816,16913121358),(1819,16913399920),(1822,12617969311018801094687),(1824,279807093454708262015361998880),(1828,16912728094),(1832,9298086833846011830353),(1833,8191142586633432539271),(1835,8781496958631842013357),(1838,98967590600768),(1839,824256600088977543),(1850,121510397894802),(1855,138548934877277),(1856,8264857502583775559738),(1857,1013397337601654926),(1862,100949106403997718168330257),(1869,16175194339),(1872,1139544862250991788),(1873,6899802946929194852494),(1874,9298172445125053251740),(1876,8781442908838773792903),(1878,1004399485672153223),(1884,12987016787981905813536),(1894,1294366),(1897,72846193360510996046348500),(1903,1117024664621293736),(1905,7896134288640320413774),(1912,1071984816164249742),(1914,255044967790932805512935505942),(1915,6936818041062713122950),(1916,15503966383),(1919,9298194954321929101383),(1920,1008925627905581208),(1921,1094475325906346131),(1922,702614872478982169),(1937,1139543211641364653),(1941,124806650757288),(1946,13872496542763753201720),(1952,9335174031210079502548),(1960,279800745413397015364444094489),(1975,846779546028318867),(1976,1026919682631098536),(1979,8486430115490425069607),(1982,1139547611231748280),(1995,1835104),(1996,11437787536558037327910),(2000,11806425149670160719904),(2018,6457081089160232771719),(2020,16913186902),(2030,1094498968627724434),(2040,9150404794861318774800),(2044,1139547611231649980),(2051,122406174417886809864421391),(2069,16913465464),(2078,26296202859679909463449626),(2087,252),(2105,139104932954300),(2107,138550679789622),(2108,26296534923593984359268377),(2109,75264635291046463315312792),(2111,8781492448434943303822),(2114,16912678936),(2125,136904835883177),(2126,1753174),(2153,1687630),(2155,64)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ba069c7271261 0x1f9c66f40d5801a 0x139454740d79056 0xd8442186e881b3) (w 0x12dc16a8db881b7 0x8ac00840e19dee 0x3960a581510d7e 0x11da07cc64d0add)) (q (w 0x3da07dc43106f6 0x1f43aa40f78482 0x328c27d810d0bd2 0x1f62f7800d0c42) (w 0xbcc17880510da1 0x3f6216862080a3 0x40622085810aad 0x28c2083c3b9072d))) (q (q (w 0xf2c1d241098b0e 0x4463558866821b 0xe60228039168d 0x309a08ac5ef0c3d) (w 0x183a08cc44109b2 0x33e2092cc010f66 0x4a6006868b0b36 0x4b67be909b021d)) (q (w 0x37f2097c1930ff9 0x334c18841398dda 0x2aec6fe413b8d9a 0x51e6b18dfc828b) (w 0x40a4caa71bf9 0x283a005c00b000e 0x226c08b80d501a6 0x3922069c29d00ae)))) (q (q (q (w 0x15c44d811701aa 0x413a069c0d3053a 0x370c0224117801a 0x413c37a8f410332) (w 0xc1e8414f803a 0xbbc34f8e570126 0x3cac0b182510e9a 0x3400e86370eae)) (q (w 0x197c09385e48127 0x15e41d582b100ba 0x10c0968677079e 0x1b7c6d3904f0126) (w 0x6c3ab814f0dc6 0x28cc1ad909d0696 0x3bfa00ec01d0002 0x24e7188441012a))) (q (q (w 0x7600e862b029d 0xccc19b879b01d9 0x2b60568002812b 0x1d5c19b83330c85) (w 0x21cc109886e81db 0x8a410b889c825b 0x17e47e4412d825a 0xf1c073414f801a)) (q (w 0x54e1a98dfc81cf 0x37f20abc6f91bf9 0x1b946fe41598dce 0x57e36f8dfc82b7) (w 0x37f20b1c6f51bf9 0x1b846fe41658df6 0x5d61af8dfc82e7 0x37f20bbcc651bf9))))) (q (q (q (q (w 0x31dc6fe418197ee 0x63e1048dfc830b 0x37f20c8cc031bf9 0x370c6fe4195991a) (w 0x6666ec8dfc832f 0x37f20cdcb3d1bf9 0x3df46fe419d8e12 0x69e3bb8dfc833f)) (q (w 0x37f20d4cff91bf9 0x16dc6fe41b19fba 0x6d62578dfc8367 0x37f201dc03b1bf9) (w 0x288c6fe41b994fe 0x6f651c8dfc8377 0x37f20e4c3ff1bf9 0x7446fe410f821e))) (q (q (w 0x7364188dfc8397 0x37f20e7c3791bf9 0x1946fe414d829a 0x7465338dfc80cb) (w 0x37f2016c02d1bf9 0xa46fe41d79496 0x50e0a18dfc8053 0x37f20b5c16b1bf9)) (q (w 0x12c6fe40438086 0x36e06d8dfc8097 0x37f2022c0451bf9 0x3c0c6fe40c5818a) (w 0xe601c8dfc83b3 0x21fa00ec01d1bf9 0x2a441f741db9fe2 0x8b402e41dd8332)))) (q (q (q (w 0xf720efce5d13ce 0x7cc23985d10d5a 0x17ac6ad41e18c06 0x79610f894c83c7) (w 0x230a0f4c0d510f5 0x255c2f781e583ca 0x255a0f5c8a11b82 0x256c113822303d2)) (q (w 0x7be0f581e9929a 0x230c2f78dd312ad 0x1e415441f383de 0x7f60fe80dd0413) (w 0x7ea105c4eb1b25 0x48609080dd0412 0xaa409e80e11b25 0x2a43ab895b03f6))) (q (q (w 0x7140fa852681c3 0x2a40908a2901c2 0x1242f7820b0006 0x2532070c95b198e) (w 0x21ec07081218582 0x7bc46185ef03e6 0x482070c20703d6 0x2c32090c95b01aa)) (q (w 0x2740518d990226 0x3662068c20101a2 0x17b2068c0d1197e 0x3040bf874f056e) (w 0x36640e181c70552 0x38c06e81fd00f2 0x36640ff407981a2 0x1e404e80a30552)))))) (q (q (q (q (q (w 0xb740ea8d6680f3 0xfe01f80471b32 0x7ec07683ad0551 0x359a023c0a903aa) (w 0x28e4ad80ed1a66 0x27c05180170681 0x2a40238d9903ea 0x48401f80790006)) (q (w 0x256c06a80e1040e 0x5c0f488c2802f 0x5c0f288a0802f 0x255c006820a807f) (w 0x81c4a6822d008f 0xfe01f80171142 0xfc47482131299 0x17c00bc0171142))) (q (q (w 0x25341178046807f 0x5c43d8207007e 0x364400b887b1b4a 0x10d42a48480802f) (w 0x1db42538750807f 0x2872023c00d081a 0x1a3202fd0d71326 0x134436840798642)) (q (w 0x191c3478663096a 0x1f345688839172e 0x110400a834b0726 0x27ac4d78e1713d2) (w 0x191a051c38b162a 0x102c51940c18fb2 0x1d5c19e813a81a3 0x259404740dd8d36)))) (q (q (q (w 0x2e6c19a838d0006 0x29c55183470c06 0x1d5c00680d101ba 0x1a6c139826b04e2) (w 0x5e411785b281bb 0x9c41c68965103a 0x28a070c27304d6 0x1a6c09d86a90d4e)) (q (w 0x189c051c05b10ce 0x2a8c06e909d01c2 0x13f434340e1814e 0x28a071c5f513fa) (w 0x38419e909d1bbe 0xcf40718cc901ba 0x1d44139826b01c2 0x28e34d874d02ca))) (q (q (w 0x1a1c368847f0c45 0x38e2f5843a81c3 0x435c089c21f00b9 0x38c3c881219346) (w 0x1d340b280a30bde 0x81c34d82730ea2 0x13e407040a381ba 0x1a6c139826b030a)) (q (w 0x12434340e1840e 0xbac13580510c52 0x40c01f808e8093 0x1d2c29d80db019e) (w 0x29c0248d0902ca 0x104417583d301c2 0xe2c06e80a30816 0x1a6c139826b04e2))))) (q (q (q (q (w 0x14fc4a1403f840e 0x5041038a4f0306 0x12427e808f1a12 0x1a6c13980a7053a) (w 0xf4c208840b040e 0xe2c094826b04e2 0xea024c20704e6 0x1a6c03687510d52)) (q (w 0x41ca01fc03f0092 0xfc34d804981a2 0x42741da80de807f 0x1460098f9721ae) (w 0x28e2e7806d943a 0xfc0518f231465 0x34da024c69b0092 0x12602486ef01a2))) (q (q (w 0x2bca051c1cb0051 0x25a43778ed30af2 0x3c8c3a5897b031a 0x1a6c0c2800d04e6) (w 0x2bc47cc40db8146 0x106c3ee800100a6 0x377c43390d7076a 0x4d406d8ae71776)) (q (w 0x1a6c0c284f9007e 0xe2c02480a304e6 0x12602480a3143a 0x1f3418d88390181) (w 0x434c555894f0882 0x4c354834b213a 0x14c50e805f0002 0x1bbc01f90d707f6)))) (q (q (q (w 0x2b9c5dd8ddf10ce 0x1d443a6854709f2 0x1241fa907304e6 0x173c377806d0d36) (w 0xfd43a8874d20e6 0xfe34d803f0092 0x29f426386810921 0x10ec30084470156)) (q (w 0x17e0a58af68093 0x261a026c22d0099 0x13602e804d1e0a 0x321c08e80ff0271) (w 0x247a036c54b0712 0x28e05780b5109a 0x226472882250c21 0xa5c16840af93e6))) (q (q (w 0x2442060c0070012 0x46008891f045e 0x36e05a82970631 0x962da80250875) (w 0x3ae206ecee3135d 0x269406a40e18b9e 0x38e583871481ab 0x19e033807103a5)) (q (w 0x3fe21a8c95209d 0x40e290853d1cea 0x18ac0e7411d820a 0xce4363838d0cbe) (w 0xc7568723171e 0x142488729098e 0x1aa401580330062 0x30c08e8bc3134a))))))) (q (q (q (q (q (q (w 0x39d46e6801f02c2 0x4c0828521086a 0x131c43284908187 0x413c4d28064823b) (w 0x269427685390a76 0x4a63018b1680cb 0x57411c8dcd0c45 0x373408e4139820a)) (q (w 0x4e400280b70066 0x30c3018105009e 0x4272032c01f00ca 0x3854248411d8026) (w 0x148209cc01f0026 0x4c09c813b886a 0xfd40404139820a 0xd2c0e683ef143a))) (q (q (w 0x369c8278a3321ae 0x8040b889a50002 0x2c400f8603023e 0x4ec248807300e2) (w 0x41406181390282 0x2066a9845c80e7 0x15ac01985210862 0x4e60618603020a)) (q (w 0x14820a5cdef0001 0xbc0b98e7501fe 0x41405887290002 0x1cc09c855f0c06) (w 0x1ca4081402f8186 0xbc0a580b702a2 0x1cc0618603020a 0xd9c1f9402f8272)))) (q (q (q (w 0x37bc017827b123e 0x30c082825700ca 0x13469e808e80e7 0xbc032808f8aee) (w 0x1ce03980c3027a 0x1246b2853f00cd 0x12742bb804d09e2 0x38542b584cf099a)) (q (w 0x81c00f80650c06 0x30c03980b1005e 0x81c6af4049934a 0x41429084310102) (w 0x50403980050c06 0x1601780c30092 0x17c072826517d9 0x128c09d814102a2))) (q (q (w 0x8040388491085e 0x30c30181050982 0x14017820700ca 0x117421885208093) (w 0x17e082856b0066 0xbc6f780e50361 0x2ac00286ad0c56 0x30c082802b15d6)) (q (w 0x131c05880650962 0x1ab4061804900be 0x5040264049800a 0x17e061802f00ca) (w 0x77a033c6a90205 0x68c133826504d2 0x19c0a0815100be 0x1402484bf0402))))) (q (q (q (q (w 0x180c032802f040e 0x10ea002c1050186 0x2694572402f934a 0x17e4d28ae08093) (w 0x2f62032c9a515cd 0x26946144067934a 0x264d2800880e3 0x342a039c9a518f5)) (q (w 0x26946be4081934a 0x2de4d28d0c8163 0x13ea061c9a5198d 0x269427440e5934a) (w 0x40e4d282ac81ff 0xc92082c9a51ee1 0x26940dd4139934a 0xf64d2803c8277))) (q (q (w 0x1a120a0c9a50391 0x26941cf4151934a 0x5964d284b682bb 0x20ca0b8c9a50b51) (w 0x26942404173934a 0x60e4d285d282f3 0xec20c2c9a50d2d 0x26940b5418d934a)) (q (w 0x3de4d280f682d7 0xe203ec9a500f9 0x26940764039934a 0x68e4d281e081db) (w 0x92060c9a50181 0x49c0834025934a 0x31f4002836e820f 0x18120ddcd590102)))) (q (q (q (w 0xce418b41c38116 0x1146828080838f 0x1ec0f3408182c6 0x1ee3f38a83083e) (w 0x11c31081710a15 0x345fd80d50092 0x6d40d740478bde 0x1abc14581c68093)) (q (w 0x20601d8080836b 0x229443f821111d9 0xcdc433412d825a 0x6cc84d819e838f) (w 0x22c31580c4833f 0x10f4778865e8367 0x2c146a68557010e 0x1d5c41588211506))) (q (q (w 0x2ba0e4c1310516 0x2be47086071cfe 0x42742c0801d1439 0x17f47cb41cd8c02) (w 0x7445c41cd839a 0x94c085892283a7 0x2994389410b849a 0x27b4336809083ab)) (q (w 0x77e47b88fe8123 0x36f20ecc29503b1 0x2b6407841e18bf6 0x79656c900681e3) (w 0x73a00ccad90031 0x345fd41cf8116 0x2c600680b083cf 0x1caa07bc5f901ed)))))) (q (q (q (q (q (w 0x180c03441e986ce 0x1be358806e80d3 0x25f20f5c2f30db1 0x462066c3db019a) (w 0x22ec09389d30afe 0x2c1467b411993a6 0x184c61c88210b8e 0x2b7a0e6c1cd13ca)) (q (w 0x219c1008e53035a 0x236043808d1d46 0x394c56f81ad163d 0x1e443341ef9642) (w 0x265c0e6808d03de 0x1e6509811913a6 0x28ca046c11b0969 0x110431f84d900f2))) (q (q (w 0x1104046407993a6 0x2ba046c9d309b2 0x12c404687ff1042 0x46403c8231018e) (w 0x2414098806080f3 0x259a030c9d300f2 0x1861b88061019a 0x1e635a804308f5)) (q (w 0x23617182eb07dd 0x22057c0ed062d 0x237c04a809f014a 0xc103829d1546) (w 0x223c11789e88013 0x8744634095931a 0x187a052c8e310fe 0x169402240c78076)))) (q (q (q (w 0x3b60458cda819b 0x31a08cc33b10cd 0x2a42063c08b0b3e 0x2594420813b013e) (w 0x694827805b081a 0x89c46c8a3302ea 0x263c4bf899f12f2 0x197a02dc6070002)) (q (w 0x33a08dc2af0576 0x20ac37787d1187a 0x219a067c60f01be 0x22c0e941cd859e) (w 0x40aa0a7c14f03a7 0x74c006814f0b0e 0x74c0069085003a 0x3c624b80f0801b))) (q (q (w 0x33c410850f0b7d 0x1d7427f40cf8c1e 0x49c06785cf0696 0x28748278da70002) (w 0x367c045909d001a 0x2be451a400d803e 0x3486b40cf8696 0x102409d400d9f2e)) (q (w 0x3411690d6829f 0x7402e81171f2e 0x1ec13c8396801b 0x12f40f586cc83a7) (w 0x7ae19a82cf062a 0xa541e181530745 0x39c0064153801a 0x74e3e881d281cf))))) (q (q (q (q (w 0x7be0da84c31699 0x5020e9c75703a5 0x54c07381d905a2 0x28ca073c08b052a) (w 0x7ac081401b8036 0xc3ab81ef0036 0x54e0e18a33001a 0x177c352824711b9)) (q (w 0xc5409d816120fe 0x102c4238de10106 0x1d5c1e98103059e 0x28cc0e1801f0116) (w 0x2ba041c00d0006 0xc0458757015a 0x72409240ad801a 0x1de46d38a1d0b02))) (q (q (w 0x427414580ad1d9a 0x34001801f0116 0x2b606981530036 0x6c0568083209d) (w 0x102436c408382a6 0x70c0f7801b0282 0x22c00680031466 0x29ec26340ad8106)) (q (w 0xa5c32f8edf0d12 0x24840dc84530172 0x2be3ab826d080a 0xb3c20488470371) (w 0x2be057808b0282 0x1d5c229811b0b21 0x40c0a1904e8207 0x70c04180ad015e)))) (q (q (q (w 0x20e519800d0006 0x5fc5b385450049 0x11f40f881f9030e 0xb3c19a87050956) (w 0x1d5c1e981410182 0xc0738a330116 0x2d422c4025801a 0x6d419c8b4d0f02)) (q (w 0xc045801b004a 0x960418603001a 0x36c13381ab028d 0x5940458141059e) (w 0xf8c48c40ad8eae 0x40a4815f01b6 0x2b4145816f209e 0x1d5c012801b02ca))) (q (q (w 0x28cc00680030116 0x9600e80830c06 0x6ba041c62b039d 0xa6c04682eb1ede) (w 0x50416781b30166 0x2b6041808b0eae 0x3fc07987450339 0x5d40cc819502b2)) (q (w 0x2cc19c859104ca 0x11e422440af8366 0x356c0cb85b50922 0x140ad806d0312) (w 0x10415b82470256 0x9942c880b9013e 0x3400181c30116 0x18ac02480af0016)))))))) (q (q (q (q (q (q (q (w 0x20c05681b30166 0x28cc00680030386 0x6ac12d4049804a 0x31428a8e5f1076) (w 0x2e12036c00d0116 0x7b41508319004e 0x2340d581f703ea 0xb3c03683d30536)) (q (w 0x594006808b0282 0x992013c7570106 0x9c3ab808302ca 0x340018a33004a) (w 0x2c519406d8092 0xdc07d84568017 0x2d414480410272 0x2c0d8806d027a))) (q (q (w 0x180c04180270c56 0xc04587570092 0x740128a33001a 0x7140e08178804f) (w 0x102400683470ea2 0x99c0378031209e 0x3dbc1f5813b07a6 0xa6c177803d0812)) (q (w 0xb3c3ab81c30366 0x9c041808b0282 0x340018a33004a 0x74c4314031803a) (w 0x4c42c083b514ba 0x1de46d390d7143a 0x177c3778ecd07f6 0xf8c827808b213a)))) (q (q (q (w 0x164405c83391862 0x22c0d8800904ca 0x2cc315801d0106 0x940e180310366) (w 0x2600680031466 0xc60ba81430339 0x743158009000e 0x28cc01280270106)) (q (w 0x502004c00d0006 0x3201bc08b029e 0xc4132403d9f8a 0xdc00e862b007a) (w 0x2411881a502ca 0x1d5c01280270106 0x3e5c519800d0006 0x265ae8d4c8007))) (q (q (w 0x3244001c1170005 0x763d98888801b 0x9612682ff1255 0x1f2013c0611131) (w 0xc0b840318482 0x3940f385b8806f 0x17bc06a80f70482 0x2b44513403d8006)) (q (w 0x55c1e6871c8083 0x18637f802e8093 0x3e201dc03b0199 0x16c4f5406d8006) (w 0x1f6001875880b7 0x812041c0030405 0xc0ff408b8006 0x27e0018200811b))))) (q (q (q (q (w 0x242a056c0031641 0xc65140af8006 0x3360018e528183 0x3a9206dc003197d) (w 0xc51540e78006 0x3de00185b881e7 0x1b0207cc003163d 0xc59c40fb8006)) (q (w 0x40e001862681ff 0x2f208bc00306b1 0xc77c40bd8006 0x49600185928237) (w 0x3f2095c0031b0d 0xc27540fd8006 0x1e600180788273 0x27a001c0030229))) (q (q (w 0x2e44334115810e 0x2d605a88668173 0x219a05fc2f9017d 0x2ec43340a98152) (w 0x4f617c86b28177 0x219a0a7c62d10cd 0x33443341538e5e 0x55e59d8866819b)) (q (w 0x32920acc2f9034d 0x3e4433415b85f2 0x57e17c88a881f3 0x219a07fc0ff10cd) (w 0x4ec43341038206 0x58617c81bc8277 0x219a08bc11710cd 0x494433411b8236)))) (q (q (q (w 0x1be0378866824b 0x219a0b2cea910cd 0x2cc433406380c6 0x50e0a188668167) (w 0x219a0b7ca9110cd 0x28c433417183ba 0x1ee03d88668147 0x1c7a09bc1370119)) (q (w 0x27a030c67500c2 0x4c103808d11ca 0x29c0d0813682f3 0x81c00180d2826f) (w 0x4242c380e28007 0xfd40d440e38882 0x8e4066417f8b9e 0x4b4060889a830f))) (q (q (w 0xe00185b100ce 0x3852060ca03119d 0x1843904189846e 0x4dc2bb4061816e) (w 0x28e05482070146 0x1a5456580e102ed 0x2a67d084630fca 0x41cc2e786951c81)) (q (w 0x2a605483f50352 0x386448822311b1 0x3f209bc1bb0101 0x3f608885050232) (w 0x15a060c7310181 0x1403c4037806e 0x45c079845c800b 0x39d402240578132)))))) (q (q (q (q (q (w 0x169c07240799b9a 0x2292058c1510162 0x183a052c8e3014a 0x284a072c41b02fe) (w 0x1e40874027804e 0x4462038a3281e7 0x28ca08cc1491465 0xf945194149835a)) (q (w 0x5de0d28a3282a3 0x28ca0bfc1ab1465 0xfbc519419587d6 0x6662068a32832f) (w 0x28ca0cec3f31465 0x73451941a18a2a 0x5d60ba8a32834b 0x28ca0d3c3e31465))) (q (q (w 0x2b451941ab8812 0x6b659b8a32815b 0x28ca057c135015d 0x60451941af980a) (w 0x6c66eb8a328303 0x28ca0a3c1471465 0x4d474041b39bc2 0x5660ac8a32836b)) (q (w 0x28ca0afc15f1465 0x3fc51940fb81f6 0x6e611a8a3281ff 0x28ca09dc13b1465) (w 0x534519416182c2 0x2f605e8a32829b 0x3aa0ddc1d11465 0x55451940eb826a)))) (q (q (q (w 0xb60168a32826b 0x28ca0aac1d71465 0x3bc51941bd84a2 0x2ce0598a3281df) (w 0x28ca062c0c51465 0x4e451941c19b76 0x70e0f48a328273 0x28ca0a1c1431465)) (q (w 0x5c4519416f82de 0x4a60948a3282e3 0x2e2a023c0471465 0x71c0b241c58e4a) (w 0xd601a811682cb 0x4c413f807b10c5 0xed484e8665010a 0x4c1fd816f020a))) (q (q (w 0x1de46d390d71d9a 0x69404c800b0036 0x59409d401b943a 0xa7455181430332) (w 0x1ec00d8f9680f7 0x2140c1401b8132 0x67412c806f01a2 0x6c0a381c1032e)) (q (w 0x4c477a401b8166 0xfec26b909d0b02 0x3b3450e90d30026 0x6e00d87791b4e) (w 0x16e02d87311351 0x427200dcf970036 0x3b3400983b519ca 0xfd450e8da721ae))))) (q (q (q (q (w 0x413a03dc19d0696 0x21603b801b8036 0x46403780b90069 0x201ac1950366) (w 0x2cc00d803502a2 0x40f484e4035810a 0x3b34009834b076a 0x287400090d71b4e)) (q (w 0x6c042c18b00df 0x203c2e080408037 0x3b3409881011626 0x20342c084d70882) (w 0x5f404b89a903be 0xd400d8017023a 0x2c079401b9f2e 0x18ac020c013006b))) (q (q (w 0x7c081904f0036 0xcc03b81568037 0x2cc0a9806300ae 0xce00980990176) (w 0x3ac08440578036 0xfd403f80fe80c7 0xd2c09281710232 0x1640858cf480ef)) (q (w 0x2c1441a841f1556 0xfe431a87e70fa2 0x144415882107fa 0x41a58a5f1006) (w 0xfec22090d7076a 0x208455240518b02 0x177426c891b0032 0x33402887b30baa)))) (q (q (q (w 0x52409a89a301b6 0x18c02e807702ee 0x28741da84410b02 0x435c6d390d307f6) (w 0x3c009909d0002 0x3e5c00d873700ae 0x70c0da4019a09e 0x13404f80cd00af)) (q (w 0x413c10381390146 0x6600f801b0032 0x18ac00dc041209d 0x3cd200cc01900b3) (w 0x3a8457886ef10b2 0xd2c0d383b518e2 0xfec3bc8da7213a 0x3b3450e800121ae))) (q (q (w 0x413c0d28019009e 0x1ec0cb407f8206 0x7145c4407b80fe 0x1ee042807a80ff) (w 0x81c07e80370259 0x664018812c806f 0xdc8278207008e 0xc603d801901a6)) (q (w 0xc403e814f0035 0x2582019c0330063 0x38c02e40378246 0x369c1da866500ee) (w 0x435c1fd90d30ef2 0x4c84e8a1d0002 0x1de08180330062 0x8e406685250359))))))) (q (q (q (q (q (q (w 0xc40bf81490032 0x38c0c3805c80f7 0x1de46d383b50cca 0x435c1fd90d3026a) (w 0x4c84e8019143a 0xc403b81490066 0x2d40a540198206 0xc407c808d013e)) (q (w 0x1ec019c019040e 0x1ee08989a280ef 0xcc0bb80770241 0x18ac00d80310032) (w 0x106a00cc11b003e 0xed4004401b8196 0x93c012890e8013 0x161c1dc81d4804b))) (q (q (w 0x4443804031820e 0x23401580be8067 0x2740af4077813e 0x22a042c019013e) (w 0x57c11b809d1c2a 0x27a04bc019010a 0x22e04e808b0312 0x2667bb89bb114d)) (q (w 0x15dc00882310159 0x27c01580ab014e 0x461038129011a 0xae11d80ab013d) (w 0x4b4077804b0079 0xecc4a8403d81a6 0x1545d5404b914e 0x41ec0de816a813b)))) (q (q (q (w 0x25ca051c163033e 0x6402e809b00aa 0x3b3486b90d31b4e 0x1c0b04055803e) (w 0x15dc0bb808b02f2 0x112003c019009a 0x58c0e58d0500ce 0x19e093809c808b)) (q (w 0x3ae404dc8ad12ae 0x1f943f68acb0122 0xfd464a841b0b9e 0x10c75085791e02) (w 0x28c1d583d104d6 0x435c00c81630066 0x1540098007213a 0x257c5e589668123))) (q (q (w 0x36441283b316d2 0x135c19185830aa6 0x38dc7178e31210a 0x435c02a80070122) (w 0x246009909d0032 0x364453806712a1 0x1c45c87790136 0x2443358013213a)) (q (w 0x19e86b80550032 0x2c143f3882101c9 0x10c2bc80a11026 0x43c1d583d10a1e) (w 0x33a021d09d0146 0xecc09380150126 0x3a6c0218d91210a 0x1c84e807d029a))))) (q (q (q (q (w 0x19c00690d70026 0x14d4078404380aa 0x1cc4392846b036e 0x59c30786131996) (w 0x1e1c56587dd02d2 0x49c04c87cf15e2 0x254402589b701ba 0x6402189b1114e)) (q (w 0x435c0098007213a 0x10e02a8067001a 0x1564717850f021d 0x11041cb87cf1022) (w 0x385c4f481270766 0x10c45689af12ae 0x3474d8013213a 0x19c86b801900fa))) (q (q (w 0x17422080628087 0x12e1fd8a1d21a6 0x413c0078737001a 0x4c84e80071b4e) (w 0x1e02a80670086 0x172021c34b1ea1 0xd2c0d483f520f2 0x1e42d6814500ca)) (q (w 0x4c01c8159213a 0x1f400c813d02c6 0x18e00390d7209e 0x81c05881390149) (w 0x18c02a8007209e 0x21ec26d8bf080c7 0x6a40ae869507ea 0xe42d6806500e6)))) (q (q (q (w 0xc8c00b8163031e 0x257c83b801912c2 0x435c09e806312a2 0x154003807d0032) (w 0x18c022904e80c7 0x10c02e4063800e 0x369c00ac0150ef2 0x435c00c8013213a)) (q (w 0x15409c807a8087 0x10c02ec20721ae 0x12c6d34043a09e 0x3439b8013213a) (w 0x413c0318043001e 0x3da02ec05d0097 0x81c47180e70a0a 0x56c0a340658026))) (q (q (w 0x6c40dc81ab02f2 0x12c02e806502ee 0x6400380630086 0x1e00f90d700aa) (w 0x26444c680211329 0x1b5a010c8a5129a 0x14ac5aa80e903ca 0x29c447d88b10aaa)) (q (w 0xe5c5088281100e 0x1e140128037072a 0x29445788b05148a 0x2a3c3ee87e1145a) (w 0x19ac010816d0646 0x1ab403e4025a13a 0x18ac01a4037800e 0x33f201ac013006e)))))) (q (q (q (q (q (w 0xc7c71e852b06ea 0x161c0758031063a 0x287c50686db0036 0x258445a89fb1256) (w 0x19ac010802511fe 0x1cdc00c8037006a 0x12c405e8013213a 0x1f2007c00f000e)) (q (w 0x96003801b8d52 0xc01e400f801e 0xe827800f1392 0x4c84e80150031) (w 0x369a007c02521ae 0x1c00784b1017a 0x61459f8020801f 0x6409c804d060a))) (q (q (w 0xc00384b1017a 0x38b4007811d040e 0x13d40d18082802b 0x238c055802b03c2) (w 0x54103813900be 0x1c001800f011e 0x35c06f4003a09e 0x1e2c080c90c1e)) (q (w 0x28840ed812f10e1 0x1dfc86b400f910e 0x31c481e8af11a4e 0x1b40a2909d0696) (w 0x30c01781910a76 0x18435a83ab0cea 0x34483984a9016e 0x58c07a818d0052)))) (q (q (q (w 0x413c00c80030066 0xfc07a8140802b 0x19bc0248163026e 0x5600a904f0006) (w 0x3cc2d280050075 0xc0cd810f02ea 0x369c00a8058800b 0x18ac00240159d9a)) (q (w 0x2b2c18684fe800b 0x31c42c087cf15e2 0x3e5c1da909d0696 0x8650e80130002) (w 0x435a012c07f2055 0x413c6d380150042 0x5602d801f1d9a 0x8600185b10071))) (q (q (w 0x4c40c9878b110d 0x369c4d1909d076a 0x435c0278a1d00de 0x8400180d50032) (w 0x8fc0234029802a 0x224004402b8006 0x42740988a1d001e 0x13c0298da70082)) (q (w 0xac014862b21ae 0x54001801901aa 0x413a004cecd209e 0x5410380d3008e) (w 0x2600f80090006 0x3e5c3bc80a921a5 0x413c00c807d0d5a 0x1402007c00d21ae))))) (q (q (q (q (w 0x1ab46b484d100d2 0x47c3f290d31596 0xc8c6058a8f01b2 0x1de484e83b50b02) (w 0x3e5c0098da7143a 0x41a5800b0032 0x34007800921ae 0x4448080568017)) (q (w 0x15c04b400f840e 0x4c09c80a701b6 0xc0058207015a 0x14005d04f0012) (w 0x21c26b868c800b 0x27c3fc8915015e 0x36c11b80190116 0x247c84e800301f6))) (q (q (w 0x8c409c40118116 0x52409a40158006 0x8dc06d80fb010a 0x200fc0090006) (w 0x1aec86b80298266 0x2c00c8005003e 0x36c0084005a09e 0x435c19180570006)) (q (w 0x2c00c80db0ef2 0x81c056800f0026 0x460048003000a 0x278434681770229) (w 0x25435d80a712ea 0x47400b800f0022 0xc00c8005040e 0x413a002c00b0012)))) (q (q (q (w 0x5640794011803e 0x413c00c808102c6 0x7e005862b000a 0x265426c80751d19) (w 0x261c4c6887f1302 0xc8400e8050805f 0x369c0148f971346 0x2400a8a1d21a6)) (q (w 0x7c009909d005e 0x5600c800b0022 0x9401380072139 0x38bc71680131b22) (w 0x7c00a902b1c62 0x1400d80110016 0xa419081be800b 0x19447164007a1ae))) (q (q (w 0xe643e687b90606 0x21c035819d0696 0x23403b809f023e 0x3c0bb81390502) (w 0x2540538207002e 0x640058011000a 0x4f2002c0090006 0x64010807d008a)) (q (w 0x3e06380028017 0x15e403881e31781 0x4d40a880231272 0x3a0c0468c81148a) (w 0x302c547811f0fc2 0x28746d3834b076a 0x63c86b80010ef2 0x64006807d0d76))))))))) (q (q (w 0x354007802b035e 0xc0b9800b0472 0x2c0038009000a 0x1400c80d502e6) (w 0x682780030012 0x486b80c101c1 0x14001802b01aa 0x18ac0624001a09e)) (q (w 0xa64095817b01da 0x5fc1a6802d02aa 0x6ec1d2810d0292 0x40d0813f0302) (w 0x30012 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h95 h96 h97 h109 h117 h123 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z774 u95 95),Z4148,(R Z774 u95 95),(R Z774 u95 95)⟩,Z1516,(R u127 Z2427 127)⟩,⟨⟨(R Z296 u66 66),Z3904,(R Z296 u66 66),(R Z296 u66 66)⟩,Z935,(R u98 Z1840 98),Z2693⟩,⟨⟨(R u65 Z443 65),Z3978,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1153 u31 31) u55 55),Z2055,Z3004⟩,⟨⟨Z613,(R Z4067 u96 96),Z613,Z613⟩,(R u82 Z1328 82),Z2229,Z3422⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z790,Z4164,Z790,Z790⟩,(R u34 (R u1 Z1663 1) 34),(R Z2485 u128 128)⟩,⟨⟨Z330,Z3923,Z330,Z330⟩,Z967,(R u98 Z1937 98),(R Z2800 u117 117)⟩,⟨⟨Z513,Z4004,Z513,Z513⟩,Z1190,(R (R Z2112 u97 97) u109 109),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z645,(R Z4093 u117 117),Z645,Z645⟩,(R Z1388 u95 95),Z2257,Z3491⟩⟩,⟨⟨⟨Z175,Z3800,Z175,Z175⟩,Z818,Z1763,Z2604⟩,⟨⟨Z350,Z3942,Z350,Z350⟩,(R u82 Z1012 82),Z2000,Z2897⟩,⟨⟨Z545,Z4025,Z545,Z545⟩,(R Z1229 u96 96),(R u98 Z2154 98),(R Z3203 u64 64)⟩,⟨⟨Z701,(R Z4114 u109 109),Z701,Z701⟩,Z1418,(R u61 Z2284 61),Z3553⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z894 18),(R u34 Z1800 34),(R Z2646 u123 123)⟩,⟨⟨Z403,Z3960,Z403,Z403⟩,(R u18 Z1093 18),Z2028,Z2948⟩,⟨⟨Z564,Z4046,Z564,Z564⟩,Z1282,Z2201,Z3321⟩,⟨⟨(R Z746 u47 47),(R Z4130 u109 109),(R Z746 u47 47),(R Z746 u47 47)⟩,(R u61 Z1467 61),Z2344,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z778,Z4152,Z778,Z778⟩,Z1534,Z2446⟩,⟨⟨Z308,Z3909,Z308,Z308⟩,Z949,Z1854,Z2699⟩,⟨⟨(R u65 Z450 65),Z3983,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1158,Z2059,Z3017⟩,⟨⟨Z617,(R Z4071 u96 96),Z617,Z617⟩,(R u82 Z1334 82),Z2235,Z3439⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,Z794,(R u34 Z1720 34),Z2513⟩,⟨⟨Z334,Z3929,Z334,Z334⟩,(R u18 Z973 18),(R u98 Z1948 98),(R u127 Z2840 127)⟩,⟨⟨Z524,(R Z4008 u117 117),Z524,Z524⟩,Z1199,(R u34 Z2122 34),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z652,Z4101,Z652,Z652⟩,(R (R Z1393 u95 95) u123 123),Z2262,Z3498⟩⟩,⟨⟨⟨Z185,Z3830,Z185,Z185⟩,(R Z828 u96 96),Z1779,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z374,Z3947,Z374,Z374⟩,Z1038,Z2007,(R Z2906 u128 128)⟩,⟨⟨Z550,Z4032,Z550,Z550⟩,(R Z1234 u96 96),(R u98 Z2161 98),Z3223⟩,⟨⟨Z706,Z4118,Z706,Z706⟩,Z1429,(R u61 Z2295 61),Z3572⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3874,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z903 82),(R u34 Z1811 34),Z2656⟩,⟨⟨(R u1 Z411 1),Z3964,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1109 82),Z2040,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z590,(R Z4050 u96 96),Z590,Z590⟩,(R u18 Z1293 18),Z2209,Z3328⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4135,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1490,Z2368,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3722,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z782,Z4156,Z782,Z782⟩,Z1546,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z315,(R Z3913 u117 117),Z315,Z315⟩,Z953,(R (R (R Z1903 u97 97) u109 109) u117 117),(R u61 Z2718 61)⟩,⟨⟨Z471,(R Z3988 u96 96),Z471,Z471⟩,(R Z1176 u95 95),Z2065,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z621,(R Z4075 u96 96),Z621,Z621⟩,(R Z1362 u31 31),Z2243,Z3460⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,Z804,(R u98 Z1736 98),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z341,Z3934,Z341,Z341⟩,(R u82 Z998 82),Z1958,(R u127 Z2852 127)⟩,⟨⟨Z531,Z4012,Z531,Z531⟩,Z1208,(R u34 Z2132 34),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z671,Z4106,Z671,Z671⟩,Z1399,Z2268,Z3524⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3847,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 (R u1 Z838 1) 18),Z1790,Z2630⟩,⟨⟨Z383,Z3952,Z383,Z383⟩,Z1052,Z2011,(R Z2911 u128 128)⟩,⟨⟨Z556,Z4038,Z556,Z556⟩,Z1262,Z2172,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z718,Z4122,Z718,Z718⟩,(R Z1441 u96 96),Z2330,Z3579⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3896,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z910 82),(R u98 Z1826 98),Z2679⟩,⟨⟨(R u1 Z421 1),Z3970,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1119 82),Z2044,Z2989⟩,⟨⟨Z597,Z4058,Z597,Z597⟩,(R u18 Z1302 18),(R Z2219 u123 123),Z3339⟩,⟨⟨Z759,Z4139,Z759,Z759⟩,(R Z1498 u125 125),Z2374,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3733,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z786,(R Z4160 u117 117),Z786,Z786⟩,(R (R Z1628 u31 31) u64 64),Z2465⟩,⟨⟨Z319,Z3917,Z319,Z319⟩,Z963,(R u34 Z1917 34),Z2793⟩,⟨⟨Z498,Z3996,Z498,Z498⟩,(R Z1181 u95 95),Z2080,Z3113⟩,⟨⟨Z631,Z4079,Z631,Z631⟩,(R (R Z1367 u31 31) u59 59),Z2253,Z3465⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,Z810,(R u98 Z1742 98),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z345,Z3938,Z345,Z345⟩,(R u82 Z1008 82),(R (R Z1983 u47 47) u55 55),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z541,Z4016,Z541,Z541⟩,Z1215,(R u98 Z2145 98),(R u61 Z3183 61)⟩,⟨⟨Z692,Z4110,Z692,Z692⟩,Z1404,Z2273,Z3540⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3858,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 (R u65 Z864 65) 82),(R Z1794 u97 97),(R Z2641 u123 123)⟩,⟨⟨Z397,(R Z3956 u117 117),Z397,Z397⟩,(R Z1074 u117 117),Z2020,Z2922⟩,⟨⟨Z560,Z4042,Z560,Z560⟩,Z1273,(R (R Z2196 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z722,(R Z4126 u109 109),Z722,Z722⟩,(R Z1446 u96 96),Z2339,Z3603⟩⟩,⟨⟨⟨Z275,Z3900,Z275,Z275⟩,Z917,(R u98 Z1836 98),Z2683⟩,⟨⟨(R u65 Z434 65),Z3974,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,Z2051,Z2995⟩,⟨⟨Z608,Z4062,Z608,Z608⟩,(R u82 Z1319 82),Z2223,Z3355⟩,⟨⟨Z768,(R Z4144 u117 117),Z768,Z768⟩,Z1512,(R u127 Z2414 127),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3686,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z775 u95 95),Z4149,(R Z775 u95 95),(R Z775 u95 95)⟩,Z1525,(R u127 Z2428 127)⟩,⟨⟨(R Z298 u66 66),Z3906,(R Z298 u66 66),(R Z298 u66 66)⟩,Z940,(R u98 Z1841 98),Z2694⟩,⟨⟨(R u65 Z446 65),Z3979,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1154 u31 31) u55 55),Z2056,Z3013⟩,⟨⟨Z614,(R Z4068 u96 96),Z614,Z614⟩,(R u82 Z1329 82),Z2230,Z3424⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z791,Z4166,Z791,Z791⟩,(R u34 (R u1 Z1666 1) 34),(R Z2486 u128 128)⟩,⟨⟨Z331,Z3924,Z331,Z331⟩,Z970,(R u98 Z1938 98),(R Z2802 u117 117)⟩,⟨⟨Z518,Z4005,Z518,Z518⟩,Z1191,(R (R Z2115 u97 97) u109 109),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z646,Z4095,Z646,Z646⟩,(R (R Z1389 u95 95) u123 123),Z2258,Z3493⟩⟩,⟨⟨⟨Z176,Z3823,Z176,Z176⟩,Z821,Z1769,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z351,Z3944,Z351,Z351⟩,Z1021,Z2002,Z2898⟩,⟨⟨Z546,Z4027,Z546,Z546⟩,(R Z1230 u96 96),(R u98 Z2157 98),Z3220⟩,⟨⟨Z702,Z4115,Z702,Z702⟩,Z1423,Z2285,Z3559⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3864,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),Z2647⟩,⟨⟨Z404,Z3961,Z404,Z404⟩,(R u82 Z1103 82),Z2029,Z2958⟩,⟨⟨Z565,Z4047,Z565,Z565⟩,Z1285,Z2203,Z3324⟩,⟨⟨(R (R Z747 u31 31) u47 47),(R Z4131 u109 109),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1478,Z2345,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z779,(R Z4153 u117 117),Z779,Z779⟩,Z1535,Z2453⟩,⟨⟨Z309,Z3910,Z309,Z309⟩,Z950,Z1855,(R u61 Z2705 61)⟩,⟨⟨(R u65 Z452 65),Z3984,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1159,Z2060,Z3071⟩,⟨⟨Z618,(R Z4072 u96 96),Z618,Z618⟩,Z1341,Z2239,Z3445⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,Z795,(R u34 Z1721 34),(R (R Z2537 u97 97) u117 117)⟩,⟨⟨Z335,(R Z3930 u109 109),Z335,Z335⟩,(R u18 Z983 18),(R u98 Z1949 98),(R u127 Z2841 127)⟩,⟨⟨Z525,Z4009,Z525,Z525⟩,Z1200,(R u34 Z2125 34),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z656,Z4103,Z656,Z656⟩,Z1394,Z2265,Z3500⟩⟩,⟨⟨⟨Z186,Z3831,Z186,Z186⟩,(R Z829 u96 96),Z1780,Z2621⟩,⟨⟨Z377,Z3949,Z377,Z377⟩,Z1039,Z2008,(R Z2907 u128 128)⟩,⟨⟨Z551,Z4034,Z551,Z551⟩,Z1235,(R u98 Z2163 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z709,(R Z4119 u117 117),Z709,Z709⟩,Z1430,(R u61 Z2296 61),Z3575⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z906 82),(R u34 Z1812 34),Z2670⟩,⟨⟨(R u1 Z414 1),Z3965,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1113 82),Z2041,(R Z2962 u123 123)⟩,⟨⟨Z593,Z4053,Z593,Z593⟩,(R u18 Z1296 18),Z2211,Z3333⟩,⟨⟨Z752,(R Z4136 u117 117),Z752,Z752⟩,(R (R Z1495 u95 95) u125 125),Z2369,Z3632⟩⟩⟩,⟨⟨⟨⟨Z88,Z3724,Z88,Z88⟩,⟨Z783,Z4157,Z783,Z783⟩,(R Z1547 u96 96),(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z316,Z3914,Z316,Z316⟩,Z960,Z1905,(R u61 Z2720 61)⟩,⟨⟨Z486,Z3993,Z486,Z486⟩,(R Z1177 u95 95),Z2067,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z622,(R Z4076 u96 96),Z622,Z622⟩,(R (R Z1363 u31 31) u59 59),Z2247,Z3462⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,Z805,(R u98 Z1737 98),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z342,(R Z3935 u117 117),Z342,Z342⟩,(R u82 Z999 82),Z1965,(R Z2855 u117 117)⟩,⟨⟨Z534,Z4013,Z534,Z534⟩,Z1211,(R u34 Z2134 34),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z679,Z4107,Z679,Z679⟩,Z1400,Z2269,Z3525⟩⟩,⟨⟨⟨Z194,Z3848,Z194,Z194⟩,(R u18 (R u1 Z840 1) 18),Z1791,Z2632⟩,⟨⟨Z388,Z3953,Z388,Z388⟩,Z1057,Z2013,Z2912⟩,⟨⟨Z557,Z4039,Z557,Z557⟩,Z1265,(R (R Z2191 u47 47) u59 59),(R Z3228 u125 125)⟩,⟨⟨Z719,Z4123,Z719,Z719⟩,(R Z1442 u96 96),Z2332,Z3582⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3897,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z912 82),(R u98 Z1827 98),Z2680⟩,⟨⟨(R u1 Z423 1),(R Z3971 u109 109),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1120 82),Z2045,Z2990⟩,⟨⟨Z598,Z4059,Z598,Z598⟩,(R u18 Z1303 18),(R Z2220 u123 123),Z3341⟩,⟨⟨Z761,Z4140,Z761,Z761⟩,(R (R Z1499 u95 95) u125 125),Z2375,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3741,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z787,(R Z4161 u117 117),Z787,Z787⟩,(R (R Z1629 u31 31) u64 64),Z2472⟩,⟨⟨Z320,Z3918,Z320,Z320⟩,Z964,(R u34 Z1923 34),Z2794⟩,⟨⟨(R Z509 u66 66),(R Z3997 u109 109),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1182,Z2089,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z633,Z4081,Z633,Z633⟩,Z1369,Z2254,Z3467⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3792,(R Z164 u2 2),(R Z164 u2 2)⟩,Z812,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z346,Z3939,Z346,Z346⟩,(R u82 Z1009 82),(R (R Z1984 u47 47) u55 55),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z542,Z4017,Z542,Z542⟩,Z1218,(R u98 Z2148 98),(R u61 Z3184 61)⟩,⟨⟨Z694,Z4111,Z694,Z694⟩,Z1407,Z2275,Z3542⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3860,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 (R u65 Z866 65) 82),(R Z1795 u97 97),(R Z2642 u123 123)⟩,⟨⟨Z400,Z3957,Z400,Z400⟩,Z1076,Z2021,(R u61 Z2930 61)⟩,⟨⟨Z561,Z4043,Z561,Z561⟩,Z1274,Z2197,Z3317⟩,⟨⟨Z723,(R Z4127 u109 109),Z723,Z723⟩,Z1447,Z2341,Z3613⟩⟩,⟨⟨⟨Z276,Z3901,Z276,Z276⟩,Z922,(R u98 Z1837 98),Z2690⟩,⟨⟨(R u65 Z437 65),Z3975,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1135,Z2052,Z2997⟩,⟨⟨Z610,Z4063,Z610,Z610⟩,(R u82 Z1322 82),Z2224,Z3359⟩,⟨⟨(R Z771 u95 95),Z4145,(R Z771 u95 95),(R Z771 u95 95)⟩,Z1513,(R u127 Z2416 127),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z776 u95 95),Z4150,(R Z776 u95 95),(R Z776 u95 95)⟩,Z1532,(R Z2430 u109 109)⟩,⟨⟨(R Z299 u66 66),Z3907,(R Z299 u66 66),(R Z299 u66 66)⟩,Z941,Z1850,Z2696⟩,⟨⟨(R u65 Z447 65),Z3980,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1155 u31 31) u55 55),Z2057,Z3015⟩,⟨⟨Z615,(R (R Z4069 u96 96) u109 109),Z615,Z615⟩,(R u82 Z1331 82),Z2231,Z3434⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z792,Z4167,Z792,Z792⟩,(R u34 (R u1 Z1668 1) 34),(R Z2487 u128 128)⟩,⟨⟨Z332,(R Z3925 u96 96),Z332,Z332⟩,(R u18 Z971 18),(R u98 Z1942 98),(R Z2804 u117 117)⟩,⟨⟨Z519,Z4006,Z519,Z519⟩,Z1192,Z2117,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z647,Z4097,Z647,Z647⟩,(R (R Z1390 u95 95) u123 123),Z2259,Z3495⟩⟩,⟨⟨⟨Z177,Z3826,Z177,Z177⟩,(R Z826 u96 96),Z1770,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z352,Z3945,Z352,Z352⟩,Z1023,Z2005,Z2901⟩,⟨⟨Z547,(R Z4029 u117 117),Z547,Z547⟩,(R Z1232 u96 96),(R u98 Z2158 98),Z3221⟩,⟨⟨Z704,Z4116,Z704,Z704⟩,Z1424,(R u61 Z2286 61),Z3560⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z901 82),(R u34 Z1802 34),Z2652⟩,⟨⟨Z405,Z3962,Z405,Z405⟩,(R u82 Z1107 82),Z2031,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z586,Z4048,Z586,Z586⟩,Z1288,Z2205,Z3325⟩,⟨⟨(R (R Z748 u31 31) u47 47),(R Z4132 u109 109),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1479,Z2354,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z780,Z4154,Z780,Z780⟩,Z1536,(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z310,Z3911,Z310,Z310⟩,Z951,Z1866,Z2710⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,Z1168,Z2063,Z3091⟩,⟨⟨Z619,(R Z4073 u96 96),Z619,Z619⟩,Z1343,Z2240,Z3449⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,Z796,(R u34 (R Z1729 u2 2) 34),(R (R Z2539 u97 97) u117 117)⟩,⟨⟨Z336,Z3931,Z336,Z336⟩,(R u18 Z984 18),(R u98 Z1950 98),(R u127 Z2849 127)⟩,⟨⟨Z529,Z4010,Z529,Z529⟩,Z1202,(R u34 Z2128 34),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z658,(R Z4104 u109 109),Z658,Z658⟩,Z1395,Z2266,Z3505⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,(R u18 (R u1 Z833 1) 18),Z1781,Z2623⟩,⟨⟨Z378,Z3950,Z378,Z378⟩,Z1048,Z2009,(R Z2909 u128 128)⟩,⟨⟨Z554,(R Z4035 u96 96),Z554,Z554⟩,Z1238,Z2166,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z711,Z4120,Z711,Z711⟩,Z1436,(R Z2298 u47 47),Z3577⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z907 82),(R u34 Z1813 34),Z2673⟩,⟨⟨(R u1 Z417 1),(R Z3966 u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1114 82),Z2042,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z594,(R Z4055 u109 109),Z594,Z594⟩,(R u18 Z1297 18),Z2214,Z3335⟩,⟨⟨Z754,Z4137,Z754,Z754⟩,(R (R Z1496 u95 95) u125 125),Z2370,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3726,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z784,(R Z4158 u117 117),Z784,Z784⟩,(R Z1552 u96 96),Z2462⟩,⟨⟨Z317,Z3915,Z317,Z317⟩,Z961,(R u34 Z1910 34),Z2753⟩,⟨⟨Z488,Z3994,Z488,Z488⟩,(R Z1179 u95 95),Z2076,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z625,(R Z4077 u96 96),Z625,Z625⟩,(R (R Z1364 u31 31) u59 59),Z2250,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3784,(R u65 Z130 65),(R u65 Z130 65)⟩,Z807,(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z343,Z3936,Z343,Z343⟩,(R u82 Z1000 82),(R (R Z1979 u47 47) u55 55),Z2859⟩,⟨⟨Z536,Z4014,Z536,Z536⟩,Z1212,(R u34 Z2135 34),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z681,Z4108,Z681,Z681⟩,Z1401,Z2270,Z3536⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3849,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R u65 Z859 65) 82),Z1792,Z2633⟩,⟨⟨Z394,Z3954,Z394,Z394⟩,Z1063,Z2016,(R u61 Z2918 61)⟩,⟨⟨Z558,(R Z4040 u109 109),Z558,Z558⟩,Z1267,(R (R Z2193 u47 47) u59 59),(R Z3229 u128 128)⟩,⟨⟨Z720,(R Z4124 u109 109),Z720,Z720⟩,(R Z1443 u96 96),Z2333,Z3586⟩⟩,⟨⟨⟨Z244,Z3898,Z244,Z244⟩,(R u82 Z914 82),(R u98 Z1828 98),Z2681⟩,⟨⟨(R u1 Z424 1),Z3972,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1121 82),Z2046,Z2992⟩,⟨⟨Z603,(R Z4060 u117 117),Z603,Z603⟩,(R u18 Z1306 18),(R Z2221 u123 123),Z3351⟩,⟨⟨Z763,Z4142,Z763,Z763⟩,Z1500,(R Z2377 u109 109),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3745,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z788,Z4162,Z788,Z788⟩,(R (R Z1630 u31 31) u64 64),(R Z2482 u128 128)⟩,⟨⟨Z328,Z3919,Z328,Z328⟩,Z965,(R u98 Z1932 98),Z2795⟩,⟨⟨(R Z510 u66 66),(R Z3998 u109 109),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1184,Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z634,(R Z4083 u109 109),Z634,Z634⟩,Z1370,Z2255,Z3488⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3794,(R Z165 u2 2),(R Z165 u2 2)⟩,Z814,Z1746,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z348,Z3940,Z348,Z348⟩,(R u82 Z1010 82),Z1993,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z543,(R Z4019 u96 96),Z543,Z543⟩,Z1224,(R u98 Z2151 98),(R u61 Z3185 61)⟩,⟨⟨Z698,Z4112,Z698,Z698⟩,Z1412,(R u61 Z2282 61),Z3543⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3861,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z890 18),(R Z1796 u97 97),(R Z2644 u123 123)⟩,⟨⟨Z401,Z3958,Z401,Z401⟩,(R u18 Z1081 18),Z2025,Z2946⟩,⟨⟨Z562,Z4044,Z562,Z562⟩,Z1277,Z2198,Z3318⟩,⟨⟨Z724,(R (R Z4128 u109 109) u117 117),Z724,Z724⟩,(R u61 Z1456 61),Z2342,Z3614⟩⟩,⟨⟨⟨Z287,Z3902,Z287,Z287⟩,Z926,(R u98 Z1838 98),Z2691⟩,⟨⟨(R u65 Z440 65),(R Z3976 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1150 u31 31),Z2053,Z2998⟩,⟨⟨Z611,Z4064,Z611,Z611⟩,(R u82 Z1323 82),Z2226,Z3395⟩,⟨⟨Z772,Z4146,Z772,Z772⟩,Z1514,(R u127 Z2418 127),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z777,Z4151,Z777,Z777⟩,Z1533,Z2435⟩,⟨⟨Z300,(R Z3908 u109 109),Z300,Z300⟩,Z948,Z1852,Z2697⟩,⟨⟨(R u65 Z449 65),Z3982,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1156,Z2058,Z3016⟩,⟨⟨Z616,(R Z4070 u96 96),Z616,Z616⟩,(R u82 Z1332 82),Z2233,Z3437⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,Z793,(R u34 (R u1 Z1669 1) 34),Z2488⟩,⟨⟨Z333,Z3928,Z333,Z333⟩,(R u18 Z972 18),(R u98 Z1943 98),(R u127 Z2837 127)⟩,⟨⟨Z522,(R Z4007 u117 117),Z522,Z522⟩,Z1197,(R u34 Z2119 34),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z650,Z4099,Z650,Z650⟩,(R (R Z1392 u95 95) u123 123),Z2261,Z3496⟩⟩,⟨⟨⟨Z184,Z3829,Z184,Z184⟩,(R Z827 u96 96),Z1777,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z353,(R Z3946 u96 96),Z353,Z353⟩,Z1027,Z2006,Z2904⟩,⟨⟨Z548,Z4030,Z548,Z548⟩,(R Z1233 u96 96),(R u98 Z2160 98),Z3222⟩,⟨⟨Z705,Z4117,Z705,Z705⟩,Z1428,(R u61 Z2293 61),Z3561⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z902 82),(R u34 Z1803 34),Z2655⟩,⟨⟨Z406,Z3963,Z406,Z406⟩,(R u82 Z1108 82),Z2039,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z588,Z4049,Z588,Z588⟩,(R u18 Z1290 18),Z2207,Z3327⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4134,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1481,Z2367,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z781,Z4155,Z781,Z781⟩,Z1545,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z314,Z3912,Z314,Z314⟩,Z952,(R (R (R Z1899 u97 97) u109 109) u117 117),(R u61 Z2717 61)⟩,⟨⟨Z460,(R Z3987 u96 96),Z460,Z460⟩,Z1171,Z2064,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z620,(R (R Z4074 u96 96) u117 117),Z620,Z620⟩,Z1349,Z2242,Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R u65 Z127 65),(R u65 Z127 65)⟩,Z797,(R u98 Z1735 98),Z2541⟩,⟨⟨Z340,Z3933,Z340,Z340⟩,(R u82 Z997 82),Z1955,(R u127 Z2850 127)⟩,⟨⟨Z530,Z4011,Z530,Z530⟩,Z1205,(R u34 Z2131 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R Z666 u109 109),Z4105,(R Z666 u109 109),(R Z666 u109 109)⟩,Z1397,Z2267,Z3521⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3842,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R u1 Z836 1) 18),Z1789,Z2624⟩,⟨⟨Z382,(R Z3951 u109 109),Z382,Z382⟩,Z1051,Z2010,(R Z2910 u128 128)⟩,⟨⟨Z555,Z4036,Z555,Z555⟩,Z1260,Z2170,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z713,Z4121,Z713,Z713⟩,Z1440,Z2329,Z3578⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3895,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z909 82),(R u34 Z1814 34),Z2678⟩,⟨⟨(R u1 Z420 1),Z3969,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1115 82),Z2043,Z2965⟩,⟨⟨Z596,Z4056,Z596,Z596⟩,(R u18 Z1299 18),(R Z2217 u123 123),Z3337⟩,⟨⟨Z757,Z4138,Z757,Z757⟩,(R (R Z1497 u95 95) u125 125),Z2371,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3729,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z785,(R Z4159 u117 117),Z785,Z785⟩,Z1617,Z2463⟩,⟨⟨Z318,Z3916,Z318,Z318⟩,Z962,(R u34 Z1916 34),Z2755⟩,⟨⟨Z497,Z3995,Z497,Z497⟩,(R Z1180 u95 95),Z2077,Z3111⟩,⟨⟨Z628,(R Z4078 u96 96),Z628,Z628⟩,(R (R Z1366 u31 31) u59 59),Z2252,Z3464⟩⟩,⟨⟨⟨Z139,Z3787,Z139,Z139⟩,Z808,(R u98 Z1740 98),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z344,Z3937,Z344,Z344⟩,(R u82 Z1007 82),(R (R Z1982 u47 47) u55 55),Z2878⟩,⟨⟨Z539,Z4015,Z539,Z539⟩,Z1214,(R u34 Z2137 34),Z3177⟩,⟨⟨Z690,(R Z4109 u117 117),Z690,Z690⟩,Z1402,Z2271,Z3539⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 (R u65 Z862 65) 82),(R Z1793 u97 97),Z2636⟩,⟨⟨Z396,Z3955,Z396,Z396⟩,(R Z1072 u117 117),Z2019,(R u61 Z2919 61)⟩,⟨⟨Z559,Z4041,Z559,Z559⟩,Z1268,(R (R Z2195 u47 47) u59 59),(R u127 Z3260 127)⟩,⟨⟨Z721,(R Z4125 u109 109),Z721,Z721⟩,(R Z1445 u96 96),Z2338,Z3602⟩⟩,⟨⟨⟨Z247,Z3899,Z247,Z247⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),Z2682⟩,⟨⟨(R u1 Z426 1),Z3973,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1126,Z2047,Z2994⟩,⟨⟨Z607,Z4061,Z607,Z607⟩,(R u82 Z1316 82),(R Z2222 u123 123),Z3352⟩,⟨⟨Z765,(R Z4143 u117 117),Z765,Z765⟩,Z1503,(R Z2380 u109 109),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z789,Z4163,Z789,Z789⟩,(R (R Z1631 u31 31) u64 64),(R Z2484 u128 128)⟩,⟨⟨Z329,Z3921,Z329,Z329⟩,Z966,(R u98 Z1936 98),Z2799⟩,⟨⟨Z512,Z4000,Z512,Z512⟩,Z1187,Z2106,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z643,Z4088,Z643,Z643⟩,Z1375,Z2256,Z3489⟩⟩,⟨⟨⟨Z172,Z3799,Z172,Z172⟩,Z816,Z1754,Z2594⟩,⟨⟨Z349,Z3941,Z349,Z349⟩,(R u82 Z1011 82),Z1994,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z544,(R Z4024 u109 109),Z544,Z544⟩,Z1227,(R u98 Z2152 98),(R u61 Z3187 61)⟩,⟨⟨Z700,Z4113,Z700,Z700⟩,Z1413,Z2283,Z3547⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3862,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z891 18),Z1799,(R Z2645 u123 123)⟩,⟨⟨Z402,Z3959,Z402,Z402⟩,(R u18 Z1087 18),Z2026,Z2947⟩,⟨⟨Z563,(R Z4045 u117 117),Z563,Z563⟩,Z1280,Z2200,Z3319⟩,⟨⟨Z735,(R Z4129 u109 109),Z735,Z735⟩,(R u61 Z1457 61),Z2343,Z3615⟩⟩,⟨⟨⟨Z288,(R Z3903 u96 96),Z288,Z288⟩,Z934,(R u98 Z1839 98),Z2692⟩,⟨⟨(R u65 Z441 65),Z3977,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1151 u31 31) u55 55),Z2054,Z3003⟩,⟨⟨Z612,(R Z4065 u96 96),Z612,Z612⟩,(R u82 Z1325 82),Z2228,Z3397⟩,⟨⟨(R Z773 u95 95),Z4147,(R Z773 u95 95),(R Z773 u95 95)⟩,Z1515,(R u127 Z2425 127),Z3680⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
