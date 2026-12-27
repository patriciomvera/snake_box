import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15704342563) (lf 155655) (lf 155655)) (lf 368681) (lf 120410416455883) (lf 1135041811574325428)) (node (node (lf 113809185431691) (lf 14630469699) (lf 113809185431691) (lf 113809185431691)) (lf 97318524510375) (lf 2007253) (lf 3211569)) (node (lf 118207768879251) (lf 828762948696850582) (lf 16980385997) (lf 3342691)) (node (lf 10537312397) (lf 1532087) (lf 130307900334283) (lf 113259898847256))) (node (node (node (lf 4765048839) (lf 1425509) (lf 4765048839) (lf 4765048839)) (lf 127005338427527) (lf 1679563) (lf 1711436585663037500)) (node (node (lf 44533509398543) (lf 136353267253326) (lf 44533509398543) (lf 44533509398543)) (lf 11216124826914660876304) (lf 53332287348809) (lf 3408193)) (node (lf 84628054252200188107210772) (lf 136901614297269) (lf 1859683) (lf 3391859)) (node (lf 720663361889681550) (lf 581699) (lf 130307900154029) (lf 105563585773596))) (node (node (node (lf 756688309946753158) (lf 126456051843126) (lf 756688309946753158) (lf 756688309946753158)) (lf 12416524425) (lf 53331750412365) (lf 3449251)) (node (node (lf 3422740499) (lf 131956025983066) (lf 3422740499) (lf 3422740499)) (lf 7084346957107568115856) (lf 136903762043081) (lf 3244363)) (node (lf 7969822190145161560200) (lf 1414163272303001642) (lf 7047274535) (lf 3391869)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 7584194641) (lf 102265185058846))) (node (node (node (lf 9887797121271134789642) (lf 136351925076026) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3288703019) (lf 102157552558725185994768402) (lf 3359007)) (node (node (lf 117108525703317) (lf 16643981413) (lf 117108525703317) (lf 117108525703317)) (lf 12685090997) (lf 190221619183642) (lf 3440987)) (node (lf 87421711769747) (lf 68723839311917) (lf 132506789404873) (lf 117657408552976)) (node (lf 123705863938193) (lf 5973352521) (lf 203417436569650) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 16643981347) (lf 1204359) (lf 1204359)) (lf 1482921) (lf 120410416439435) (lf 1693419988130267192)) (node (node (lf 96217938927759) (lf 15704342595) (lf 96217938927759) (lf 96217938927759)) (lf 97318524477583) (lf 1540279456911474710) (lf 3408183)) (node (lf 118207768879239) (lf 35737953558569) (lf 16980222109) (lf 3342697)) (node (lf 1302559) (lf 1499295) (lf 129758144315562) (lf 15369175064))) (node (node (node (lf 10134610055) (lf 16107552880) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 5436465227) (lf 139104664527037)) (node (node (lf 88520417992841) (lf 14362124374) (lf 88520417992841) (lf 88520417992841)) (lf 97318524493969) (lf 66526426882073) (lf 3522881)) (node (lf 101715094462613) (lf 136901614297241) (lf 827491) (lf 3277173)) (node (lf 35736342749213) (lf 630857) (lf 8855504637150434525356) (lf 119857237147676))) (node (node (node (lf 2885787659) (lf 138550679928886) (lf 2885787659) (lf 2885787659)) (lf 58827831877675) (lf 62128917192781) (lf 3383707)) (node (node (lf 12013707411) (lf 15369764960) (lf 12013707411) (lf 12013707411)) (lf 92484965266054652776169490) (lf 123709622493337) (lf 3162451)) (node (lf 32437539397651) (lf 12685107371) (lf 128108608643271) (lf 3539325)) (node (lf 53330676293657) (lf 118210990497927) (lf 7583965233) (lf 117658348077086))) (node (node (node (lf 112711552966797) (lf 117660629778496) (lf 112711552966797) (lf 112711552966797)) (lf 4094042157) (lf 120410953375891) (lf 3522847)) (node (node (lf 17044108140563) (lf 128658296356966) (lf 17044108140563) (lf 17044108140563)) (lf 16443220149) (lf 120410617757850) (lf 3318163)) (node (lf 102814874558603) (lf 106115557138589) (lf 136905372803273) (lf 126453501706256)) (node (lf 123708011454617) (lf 15638012103) (lf 8389599349) (lf 12885426211)))) (node (node (node (node (lf 1335443) (lf 12215238710) (lf 1335443) (lf 1335443)) (lf 1876149) (lf 981897982156300426) (lf 136905641238713)) (node (node (lf 113811198697611) (lf 117661569302606) (lf 113811198697611) (lf 113811198697611)) (lf 11745419407) (lf 118211661586583) (lf 3211577)) (node (lf 118208171532423) (lf 66524279136281) (lf 1843297) (lf 3342701)) (node (lf 1288047087694594070) (lf 35738221944865) (lf 68727060930637) (lf 136349643374616))) (node (node (node (lf 13355901063) (lf 105565330604086) (lf 13355901063) (lf 13355901063)) (lf 3288670217) (lf 5302214671) (lf 3162371)) (node (node (lf 720655664502898824) (lf 131955757547606) (lf 720655664502898824) (lf 720655664502898824)) (lf 132503030849681) (lf 66526963769369) (lf 3227973)) (node (lf 101715094446217) (lf 106115288604825) (lf 1876195) (lf 3408249)) (node (lf 53328528793625) (lf 1745097) (lf 925799) (lf 128653330300956))) (node (node (node (lf 5033385995) (lf 117660227125306) (lf 5033385995) (lf 5033385995)) (lf 129205167038635) (lf 62128917192721) (lf 3227925)) (node (node (lf 14161207443) (lf 136354475212896) (lf 14161207443) (lf 14161207443)) (lf 4094074931) (lf 136904298930329) (lf 3408215)) (node (lf 50029859659795) (lf 35738222026805) (lf 127558852821158) (lf 86871082516496)) (node (lf 88521357598865) (lf 127008023044231) (lf 16175169768) (lf 15369224222))) (node (node (node (lf 17043571204107) (lf 15369502784) (lf 17043571204107) (lf 17043571204107)) (lf 7315234829) (lf 5973385299) (lf 3260709)) (node (node (lf 30238650327059) (lf 131957099724906) (lf 30238650327059) (lf 30238650327059)) (lf 11437233557518980268054) (lf 15101288605) (lf 3473761)) (node (lf 120409073868939) (lf 139101174472861) (lf 8855486620552901755048) (lf 138548129792016)) (node (lf 319523) (lf 15638012041) (lf 8389566517) (lf 14362001443)))) (node (node (node (node (lf 2617368583) (lf 13825851470) (lf 2617368583) (lf 2617368583)) (lf 56628540137479) (lf 7315497035) (lf 136904768684216)) (node (node (lf 6420178585566483398790) (lf 15369617486) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446957) (lf 118761685827734) (lf 3506491)) (node (lf 7896026205551422750854) (lf 66524816023577) (lf 193520556703776) (lf 3309935)) (node (lf 88521357582479) (lf 1441187618644951072) (lf 132507057873101) (lf 10940022812))) (node (node (node (lf 110511187370119) (lf 119858981978166) (lf 110511187370119) (lf 110511187370119)) (lf 12416524455) (lf 13893189830) (lf 3293443)) (node (node (lf 1204243) (lf 14630559834) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 119311441764505) (lf 3211591)) (node (lf 7969714099905612644488) (lf 7084382990303170461848) (lf 1892455) (lf 3539321)) (node (lf 18143888220177) (lf 1876181) (lf 843855) (lf 10603487262))) (node (node (node (lf 11476787339) (lf 15369453626) (lf 11476787339) (lf 11476787339)) (lf 6862972516324592599178) (lf 6107603027) (lf 3244315)) (node (node (lf 10182981059645553156114) (lf 15704342629) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4094074901) (lf 9150562459341049888920) (lf 3539287)) (node (lf 50031738707987) (lf 68723570860085) (lf 66527500755017) (lf 102264245534736)) (node (lf 123708011454623) (lf 1035945575462789254) (lf 16175136944) (lf 136350046027806))) (node (node (node (lf 43432789794823) (lf 136352327729216) (lf 43432789794823) (lf 43432789794823)) (lf 12685025453) (lf 14564368595) (lf 3309863)) (node (node (lf 47832447049751) (lf 138554572243056) (lf 47832447049751) (lf 47832447049751)) (lf 1396146124410372118) (lf 14698520733) (lf 3162467)) (node (lf 10478020867438799962132) (lf 1581243) (lf 7315742819) (lf 100065759117336)) (node (lf 1368227) (lf 58829979639883) (lf 139104933028053) (lf 15033720928))))) (node (node (node (node (node (lf 548875) (lf 15704809578) (lf 548875) (lf 548875)) (lf 10773348927599370633250) (lf 129206509478091) (lf 2039929)) (node (node (lf 87420906365063) (lf 15033172035) (lf 87420906365063) (lf 87420906365063)) (lf 11879702699) (lf 1745045) (lf 3162419)) (node (lf 87421443301511) (lf 1515577) (lf 15101173917) (lf 3178857)) (node (lf 12684861589) (lf 1532079) (lf 130307900137643) (lf 117657945423896))) (node (node (node (lf 9597689991) (lf 1876142) (lf 9597689991) (lf 9597689991)) (lf 6715398561535624495238) (lf 15906480331) (lf 208915598835772)) (node (node (lf 82209907429036952849072140) (lf 138552290541646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783085) (lf 66526963769431) (lf 3440961)) (node (lf 84628054252196339615170568) (lf 106115288719513) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 1318945) (lf 614467) (lf 139104396091597) (lf 10469531676))) (node (node (node (lf 900812294115631238) (lf 128655075131446) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637881001) (lf 53331750412361) (lf 3482023)) (node (node (lf 5570224147) (lf 136354072559706) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 119311441666201) (lf 3342667)) (node (lf 1269787) (lf 1414163272303001626) (lf 6913024071) (lf 3416479)) (node (lf 53330676293661) (lf 118211393167559) (lf 7584194609) (lf 105563719991326))) (node (node (node (lf 86321394720907) (lf 138550948364346) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 120410953392339) (lf 3408159)) (node (node (lf 117110136348821) (lf 16644874360) (lf 117110136348821) (lf 117110136348821)) (lf 12416622741) (lf 190221619118106) (lf 3473755)) (node (lf 87421711769739) (lf 68723839311901) (lf 132506789404841) (lf 119856431841296)) (node (lf 123708011454621) (lf 7047094345) (lf 203417436438578) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 1876137) (lf 129206509461643) (lf 1693419988130136120)) (node (node (lf 113810124972175) (lf 16107044931) (lf 113810124972175) (lf 113810124972175)) (lf 11879702671) (lf 1540279456911376406) (lf 3424567)) (node (lf 118209782161559) (lf 35737953558553) (lf 1008926177527169180) (lf 3178861)) (node (lf 18144022454295) (lf 1433759) (lf 129207784521898) (lf 126454038577176))) (node (node (node (lf 11208351879) (lf 16644423800) (lf 11208351879) (lf 11208351879)) (lf 3825541159) (lf 5436465223) (lf 16980549821)) (node (node (lf 97316511015049) (lf 15369683030) (lf 97316511015049) (lf 97316511015049)) (lf 132503030849705) (lf 66526963769429) (lf 3547567)) (node (lf 88520954929289) (lf 106115288703129) (lf 860261) (lf 3342709)) (node (lf 53328528793629) (lf 696397) (lf 9298226494919463764140) (lf 123155772080156))) (node (node (node (lf 2885804043) (lf 105565599039546) (lf 2885804043) (lf 2885804043)) (lf 58827831861259) (lf 53331750395921) (lf 3178765)) (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (lf 837769598330101922) (lf 136903762026649) (lf 3293523)) (node (lf 32437539397643) (lf 12550758555) (lf 128108608643239) (lf 3383707)) (node (lf 53330676293649) (lf 127008023109831) (lf 62129722695729) (lf 119857371365406))) (node (node (node (lf 918828891648401546) (lf 119859653066816) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288702989) (lf 119861130461395) (lf 3178789)) (node (node (lf 30238650343447) (lf 131956831289446) (lf 30238650343447) (lf 30238650343447)) (lf 16443154581) (lf 15101288661) (lf 3375457)) (node (lf 120407060603019) (lf 139101174472885) (lf 136905372803241) (lf 128652524994576)) (node (lf 123708011454609) (lf 13490512009) (lf 8121131093) (lf 12886237248)))) (node (node (node (node (lf 89070240874630) (lf 12483674170) (lf 89070240874630) (lf 89070240874630)) (lf 1026919682631073954) (lf 1053962173263995018) (lf 136905574121688)) (node (node (lf 113810124955783) (lf 119860592590926) (lf 113810124955783) (lf 113810124955783)) (lf 792729753094504590) (lf 118761685926086) (lf 3359035)) (node (lf 118209782210711) (lf 35737953542169) (lf 53332287299617) (lf 3211631)) (node (lf 1288047087694594062) (lf 1441187618913452080) (lf 68726792233005) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (lf 7046832169) (lf 5302181903) (lf 3187075)) (node (node (lf 792721505079378060) (lf 136353804124246) (lf 792721505079378060) (lf 792721505079378060)) (lf 106114751766673) (lf 103972048106303450790821912) (lf 3260741)) (node (lf 101715631349897) (lf 136902151184553) (lf 1908965) (lf 3424633)) (node (lf 35736342749201) (lf 1876169) (lf 925775) (lf 131951865233436))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 129205167055019) (lf 101553901283135817486237712) (lf 3211543)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 136903761928345) (lf 3424599)) (node (lf 32437673615371) (lf 35738222026797) (lf 127558852591782) (lf 10939924496)) (node (lf 106113677910169) (lf 1035945575865450695) (lf 132506990739632) (lf 126454441230366))) (node (node (node (lf 17043571204103) (lf 126456722931776) (lf 17043571204103) (lf 17043571204103)) (lf 11879686315) (lf 7852433491) (lf 3309861)) (node (node (lf 47830836371475) (lf 136355146301546) (lf 47830836371475) (lf 47830836371475)) (lf 1396146674501828646) (lf 16980336853) (lf 3490145)) (node (lf 8043492070650799079562) (lf 139100905971869) (lf 9150634525732254580904) (lf 85772107743256)) (node (lf 352291) (lf 1044953874296258696) (lf 68727597867093) (lf 14362632278)))) (node (node (node (node (lf 4764852231) (lf 14362722390) (lf 4764852231) (lf 4764852231)) (lf 10847144904496058220550) (lf 7315529805) (lf 1121530463204868280)) (node (node (lf 7600842271574514024582) (lf 126457662455886) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 35737416572945) (lf 118211594469526) (lf 3522875)) (node (lf 1253401) (lf 66524279021593) (lf 1585320401054597152) (lf 3457393)) (node (lf 10805829783) (lf 12953526433) (lf 132507057873069) (lf 11678220316))) (node (node (node (lf 92919001391241) (lf 123157516910646) (lf 92919001391241) (lf 92919001391241)) (lf 15637749927) (lf 13893189774) (lf 3326211)) (node (node (lf 1543675923) (lf 15369715802) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 123709622509769) (lf 3342663)) (node (lf 7969822190145161576596) (lf 9150449853405433594024) (lf 7047274595) (lf 3187075)) (node (lf 35736342732825) (lf 125358554317000) (lf 1648379043383132238) (lf 10940039198))) (node (node (node (lf 13624270987) (lf 126456320278586) (lf 13624270987) (lf 13624270987)) (lf 8633859947400709554314) (lf 6107619411) (lf 3391773)) (node (node (lf 86321931657363) (lf 15705350250) (lf 86321931657363) (lf 86321931657363)) (lf 12416622771) (lf 9150593986187708924056) (lf 3293529)) (node (lf 50031738707979) (lf 68723570860077) (lf 66527500754985) (lf 105562780467216)) (node (lf 88521223381137) (lf 1646665) (lf 7852548147) (lf 138549069316126))) (node (node (node (lf 9961593089371192508422) (lf 138551351017536) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 15906250925) (lf 1745107) (lf 3244331)) (node (node (lf 47832446984199) (lf 138555109113976) (lf 47832446984199) (lf 47832446984199)) (lf 12416639143) (lf 16980336797) (lf 3195235)) (node (lf 10478020867438799962124) (lf 1581239) (lf 7315742763) (lf 102264782405656)) (node (lf 1400995) (lf 50033081278475) (lf 139104933028021) (lf 1876131))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044899) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417379) (lf 129207314784459) (lf 66528305946681)) (node (node (lf 96216999387271) (lf 827459) (lf 96216999387271) (lf 96216999387271)) (lf 97318524510351) (lf 1761367) (lf 3309875)) (node (lf 100615985504407) (lf 35737953558581) (lf 16980385949) (lf 3211625)) (node (lf 12684861581) (lf 1532063) (lf 129758144512202) (lf 119856968712216))) (node (node (node (lf 11208302727) (lf 15436464230) (lf 11208302727) (lf 11208302727)) (lf 8486322021408760414342) (lf 1941709) (lf 208915598770236)) (node (node (lf 79724190736521) (lf 119861129461846) (lf 79724190736521) (lf 79724190736521)) (lf 97318524526737) (lf 53332287348761) (lf 3473729)) (node (lf 84628054252200188107210760) (lf 136902151184567) (lf 126459139874978) (lf 3506547)) (node (lf 18144022470681) (lf 680003) (lf 139104396091565) (lf 113260167282716))) (node (node (node (lf 1138699) (lf 131953610063926) (lf 1138699) (lf 1138699)) (lf 15637749897) (lf 62128917192783) (lf 3514795)) (node (node (lf 5570453523) (lf 138553095848026) (lf 5570453523) (lf 5570453523)) (lf 3691421747) (lf 136903762043033) (lf 3490127)) (node (lf 32437673631771) (lf 1414163272302936090) (lf 6913024039) (lf 3441021)) (node (lf 35736342700049) (lf 127007486189767) (lf 7584161873) (lf 10603749406))) (node (node (node (lf 95118293082253) (lf 12885450816) (lf 95118293082253) (lf 95118293082253)) (lf 3020251149) (lf 118211795902611) (lf 3440927)) (node (node (lf 954862087519248530) (lf 16912449637) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443187381) (lf 1558295504352788506) (lf 3490139)) (node (lf 102814874558611) (lf 139100906021045) (lf 136904835915977) (lf 123154966773776)) (node (lf 106113677861009) (lf 7047159881) (lf 203416228479026) (lf 12482723875)))) (node (node (node (node (lf 1204363) (lf 16912449571) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 129207314768011) (lf 1693419987324829752)) (node (node (lf 113811198713999) (lf 16643981379) (lf 113811198713999) (lf 113811198713999)) (lf 11745452199) (lf 1540278906820018198) (lf 3506487)) (node (lf 118208171532435) (lf 66524816023607) (lf 1135026967093543068) (lf 3244397)) (node (lf 18144022454287) (lf 1581121) (lf 1941613) (lf 128653061865496))) (node (node (node (lf 13355835527) (lf 16912859260) (lf 13355835527) (lf 13355835527)) (lf 7046766631) (lf 5436465167) (lf 16980484285)) (node (node (lf 97317584773263) (lf 126458199326806) (lf 97317584773263) (lf 97317584773263)) (lf 106114751783057) (lf 66526426865689) (lf 3178821)) (node (lf 101715094462601) (lf 136902151184565) (lf 893029) (lf 3252619)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 9298240007367613317292) (lf 15369207836))) (node (node (node (lf 5033287691) (lf 12482797626) (lf 5033287691) (lf 5033287691)) (lf 10994736873683535806474) (lf 62128917192777) (lf 3244303)) (node (node (lf 10403111059) (lf 128657893703776) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 136904298930377) (lf 3342675)) (node (lf 50031738724379) (lf 846779546229620890) (lf 128108608413863) (lf 83572547584016)) (node (lf 88521357631641) (lf 118211393151111) (lf 13577312604388730732592) (lf 123155906297886))) (node (node (node (lf 918828892453707914) (lf 123158187999296) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 119860996235410) (lf 3195173)) (node (node (lf 47830836387863) (lf 136354877866086) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 15101288653) (lf 3408225)) (node (lf 120407194820755) (lf 106115557073053) (lf 132506789159081) (lf 131951059927056)) (node (lf 7084274890716363292816) (lf 15638143177) (lf 8121131061) (lf 13825064995)))) (node (node (node (node (lf 1006706695) (lf 12886327360) (lf 1006706695) (lf 1006706695)) (lf 1368103) (lf 1679437) (lf 136905574121656)) (node (node (lf 113811198697607) (lf 123159127523406) (lf 113811198697607) (lf 113811198697607)) (lf 1450033) (lf 972895731106496662) (lf 3391803)) (node (lf 118209782145159) (lf 66524816023605) (lf 193520556769360) (lf 3244399)) (node (lf 1288047087694561294) (lf 1441187618913452064) (lf 110016382146554406048989228) (lf 86871887822876))) (node (node (node (lf 40134926082057) (lf 113261912113206) (lf 40134926082057) (lf 40134926082057)) (lf 7046897705) (lf 12322785372643846045710) (lf 3195139)) (node (node (lf 792721505079378056) (lf 138552827412566) (lf 792721505079378056) (lf 792721505079378056)) (lf 132504104607917) (lf 123709622509781) (lf 3293509)) (node (lf 119309428007049) (lf 136902151184537) (lf 1941733) (lf 3449251)) (node (lf 53328528793617) (lf 1745101) (lf 876647) (lf 136349911810076))) (node (node (node (lf 9597722763) (lf 123157785346106) (lf 9597722763) (lf 9597722763)) (lf 129204361715851) (lf 1728595) (lf 3490073)) (node (node (lf 14161436819) (lf 15435874405) (lf 14161436819) (lf 14161436819)) (lf 4094107701) (lf 9150593986187843240136) (lf 3473751)) (node (lf 50029859659787) (lf 35738222026781) (lf 127008761233574) (lf 11678122000)) (node (lf 123705863954585) (lf 963883583378350214) (lf 132506990739632) (lf 128653464518686))) (node (node (node (lf 43432789811215) (lf 128655746220096) (lf 43432789811215) (lf 43432789811215)) (lf 12684992683) (lf 7852466261) (lf 3326245)) (node (node (lf 30238650327047) (lf 138554169589866) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501828630) (lf 14698586269) (lf 3514795)) (node (lf 8043618172539877081226) (lf 139100905906333) (lf 9150666052578913616040) (lf 86871619387416)) (node (lf 417827) (lf 1663051) (lf 68727597867061) (lf 14630469667)))) (node (node (node (node (lf 2617434119) (lf 14631157850) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 5436448781) (lf 2072701)) (node (node (lf 1187857) (lf 128656685744206) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 1777753) (lf 3350935)) (node (lf 48932092846103) (lf 94300641436780481642561560) (lf 15101272225) (lf 3482023)) (node (lf 10671579279) (lf 12953460897) (lf 139104127639757) (lf 100066027552796))) (node (node (node (lf 110511187435657) (lf 12214640694) (lf 110511187435657) (lf 110511187435657)) (lf 12416589993) (lf 13893157006) (lf 3350935)) (node (node (lf 1812111379) (lf 126458467762266) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 136904298930391) (lf 3162443)) (node (lf 7969822186296669536392) (lf 1531963) (lf 57731273482311) (lf 3219847)) (node (lf 53328528777241) (lf 1630279) (lf 1974385) (lf 11678236702))) (node (node (node (lf 13624500363) (lf 128655343566906) (lf 13624500363) (lf 13624500363)) (lf 8633913990596238000266) (lf 5839151123) (lf 3490077)) (node (node (lf 117108257235091) (lf 16107044965) (lf 117108257235091) (lf 117108257235091)) (lf 12685058227) (lf 1794139) (lf 3359067)) (node (lf 85231410240267290920763402) (lf 68723570860061) (lf 108807456308923179341512744) (lf 9664225296)) (node (lf 106113677893785) (lf 5436416071) (lf 7852417075) (lf 1425443))) (node (node (node (lf 87420906365067) (lf 13825065027) (lf 87420906365067) (lf 87420906365067)) (lf 15906349229) (lf 16443416787) (lf 3309867)) (node (lf 84023517546404981246148614) (lf 12282388647) (lf 16980386005) (lf 3228003)) (node (lf 86322065875085) (lf 1581231) (lf 7181459499) (lf 105563317338136)) (node (lf 1466531) (lf 99740291233317385855918146) (lf 136905641074869) (lf 15435874339))))) (node (node (node (node (node (lf 1138823) (lf 16107462768) (lf 1138823) (lf 1138823)) (lf 1417385) (lf 129207314800843) (lf 1693419988130267224)) (node (node (lf 113809185431687) (lf 15435874371) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 1540279456911474758) (lf 3359031)) (node (lf 118208171548823) (lf 66524279136309) (lf 16980287645) (lf 3228009)) (node (lf 6936696433977169445004) (lf 1499311) (lf 129758144512170) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 15704899690) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 1695823) (lf 16980549869)) (node (node (lf 97316511015053) (lf 123159664394326) (lf 97316511015053) (lf 97316511015053)) (lf 132503030849709) (lf 66526426882121) (lf 3506497)) (node (lf 84122774184073) (lf 136901614297257) (lf 128658163130530) (lf 3539315)) (node (lf 18144022470673) (lf 811075) (lf 132507057627309) (lf 117658213859356))) (node (node (node (lf 1006739467) (lf 136351656640566) (lf 1006739467) (lf 1006739467)) (lf 1400875) (lf 53331750412305) (lf 3547567)) (node (node (lf 10134659219) (lf 15033213024) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 136904298930389) (lf 3211601)) (node (lf 50029859676187) (lf 1414162721943142426) (lf 6912794663) (lf 3506557)) (node (lf 53328528744465) (lf 127008023060679) (lf 7584161841) (lf 113260301500446))) (node (node (node (lf 112710479126669) (lf 113262583201856) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 120410819158163) (lf 3490079)) (node (node (lf 1237015) (lf 16913309820) (lf 1237015) (lf 1237015)) (lf 12685058197) (lf 14698569931) (lf 3539291)) (node (lf 120407060603027) (lf 139100906021021) (lf 136904835915945) (lf 15369109520)) (node (lf 123705863905425) (lf 14564270279) (lf 2007157) (lf 12483584058)))) (node (node (node (node (lf 1335435) (lf 16912769148) (lf 1335435) (lf 1335435)) (lf 1876141) (lf 1053962173398221003) (lf 136905641238745)) (node (node (lf 113810124955787) (lf 16912449603) (lf 113810124955787) (lf 113810124955787)) (lf 11745452175) (lf 119311441748119) (lf 3522871)) (node (lf 118209782145171) (lf 66524279136297) (lf 1135030265628426396) (lf 3309933)) (node (lf 17044242358287) (lf 35738222010417) (lf 68726792478765) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 102266795671606) (lf 11208417415) (lf 11208417415)) (lf 3825606697) (lf 5302214727) (lf 139104597409980)) (node (node (lf 6493974569610265067656) (lf 128657222615126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607919) (lf 66526963769417) (lf 3195205)) (node (lf 119307280507017) (lf 136901614280857) (lf 958565) (lf 3375481)) (node (lf 35736342749209) (lf 1679561) (lf 925803) (lf 126454307012636))) (node (node (node (lf 2885902347) (lf 113262180548666) (lf 2885902347) (lf 2885902347)) (lf 129204361732267) (lf 53331750363153) (lf 3457297)) (node (node (lf 12013723795) (lf 131956428636256) (lf 12013723795) (lf 12013723795)) (lf 3825639475) (lf 123709622395033) (lf 3359063)) (node (lf 32437673615379) (lf 1548349) (lf 127558852821190) (lf 85771570872336)) (node (lf 123705863954589) (lf 127007486173319) (lf 132507057856689) (lf 10604027934))) (node (node (node (lf 1171471) (lf 12885729344) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 1744981) (lf 3227941)) (node (node (lf 47832447000599) (lf 138553901154406) (lf 47832447000599) (lf 47832447000599)) (lf 31339772698647) (lf 16980386011) (lf 3440993)) (node (lf 120409073868947) (lf 139101174472877) (lf 136904835670185) (lf 136349106503696)) (node (lf 8265006124671624741008) (lf 14564270217) (lf 8389566549) (lf 13825761358)))) (node (node (node (node (lf 1543626759) (lf 1425475) (lf 1543626759) (lf 1543626759)) (lf 56628540153895) (lf 5436448843) (lf 136905573990584)) (node (node (lf 113811198828687) (lf 13825253454) (lf 113811198828687) (lf 113811198828687)) (lf 35737416605713) (lf 118761685926038) (lf 3440955)) (node (lf 6715326495144419672198) (lf 66524816023593) (lf 193520556769312) (lf 3285391)) (node (lf 1288046537603203086) (lf 1441187618913386528) (lf 139104396091627) (lf 10469269532))) (node (node (node (lf 84122371432583) (lf 117659958689846) (lf 84122371432583) (lf 84122371432583)) (lf 11879653543) (lf 113813078204559) (lf 3227907)) (node (node (lf 792721505079361672) (lf 123159932829786) (lf 792721505079361672) (lf 792721505079361672)) (lf 132503030833297) (lf 136903762043093) (lf 3342661)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 2007269) (lf 3506553)) (node (lf 53330676293663) (lf 1876173) (lf 876623) (lf 138548935098396))) (node (node (node (lf 10403045515) (lf 12483076154) (lf 10403045515) (lf 10403045515)) (lf 129205167022219) (lf 5839167571) (lf 3522841)) (node (node (lf 7748434236364146507923) (lf 15436914790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852204085) (lf 8265118743802991411352) (lf 3490135)) (node (lf 50031738740763) (lf 68723839311931) (lf 1908841) (lf 100065222246416)) (node (lf 123705863954577) (lf 1035941177416278150) (lf 16175169712) (lf 131951999451166))) (node (node (node (lf 43432789794827) (lf 131954281152576) (lf 43432789794827) (lf 43432789794827)) (lf 15906218155) (lf 7852433429) (lf 3162407)) (node (node (lf 47830836371463) (lf 136355548954736) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501730326) (lf 16980336845) (lf 3539297)) (node (lf 1286173) (lf 7084401006900703232156) (lf 1925227) (lf 11678187544)) (node (lf 811043) (lf 50033081294923) (lf 112434676557187076642734132) (lf 14631067738)))) (node (node (node (node (lf 4764917767) (lf 15033811040) (lf 4764917767) (lf 4764917767)) (lf 127005875364007) (lf 7315496973) (lf 208915598835820)) (node (node (lf 26939175854093) (lf 131955220676686) (lf 26939175854093) (lf 26939175854093)) (lf 62126769446929) (lf 53332287348821) (lf 3375425)) (node (lf 48932092911641) (lf 101717107974297) (lf 15101264032) (lf 3359091)) (node (lf 10671546511) (lf 869298094524989600) (lf 139104127639725) (lf 102265050841116))) (node (node (node (lf 110512261243017) (lf 15369420854) (lf 110512261243017) (lf 110512261243017)) (lf 15637815465) (lf 113813011087502) (lf 3416479)) (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 132504104607889) (lf 123709622509721) (lf 3195211)) (node (lf 7969822190145161576584) (lf 33539064487979) (lf 57731273482279) (lf 3375485)) (node (lf 35736342732817) (lf 56630687883271) (lf 7584194665) (lf 100066161770526))) (node (node (node (lf 42333143965709) (lf 131953878499386) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 6107586579) (lf 3522845)) (node (node (lf 99516339658901) (lf 16108003440) (lf 99516339658901) (lf 99516339658901)) (lf 16443154611) (lf 190221619183690) (lf 3391835)) (node (lf 85232590957988797898440714) (lf 68723839311925) (lf 136905372803303) (lf 113259361976336)) (node (lf 123705863938201) (lf 7047028807) (lf 203417436569682) (lf 1425571))) (node (node (node (lf 96216999387275) (lf 14362001475) (lf 96216999387275) (lf 96216999387275)) (lf 8707709976289488486540) (lf 1777877) (lf 3326251)) (node (lf 87421443301523) (lf 12282290327) (lf 15101239453) (lf 3309923)) (node (lf 10537361557) (lf 1581215) (lf 7181262891) (lf 10201096216)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 1117027413064843444) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f63aa829f1029 0x23fe2d885b31135 0x240641285b11051 0x1a7c481c74b0cc1) (w 0x1e2a483c191120b 0x1d2c34f49098962 0x24360ab81909217 0x10ea487c0590131)) (q (w 0x191c3544911811a 0x232a489c3990d53 0x1a9a484c8ed1212 0x245633383990c8a) (w 0x1a8c48bc7350e65 0x246e1cc86091233 0xeea48ec15710a9 0x1cd4377491f8986))) (q (q (w 0x146c491c7331243 0x6dc28d49258c16 0x22f40ab885a924f 0x24ae48186ea9253) (w 0x1baa496c74b0e5d 0x1d2c349492f8e96 0x1f5c22887509263 0x24b649686869267)) (q (w 0x10f249ac23b0ae9 0x191c33449378052 0x24e61de843e8cd3 0x6dc49dc0f91219) (w 0x24fe1aa87b2927b 0x23aa4a0c1090931 0x64a4a1c5af0b6a 0x6cc3b2494582ae)))) (q (q (q (w 0x1cec3414947836e 0x252618682f28d07 0x6524a5c3570725 0x1a7a4a6c1b101d6) (w 0x25461a0894f9262 0x254e0db8357072a 0x21ac43684ef10f5 0x255e2cb85d092ab)) (q (w 0x1542328c72d0ca1 0x131430c421f843e 0x256e2cb858492b3 0x25761cb89050329) (w 0x1bb24afc4cf0a3d 0x1ef24b0c7410e86 0x1cfa4b1c37f06fa 0x1bd437949658c92))) (q (q (w 0x14644b3c6a70de7 0xcd4268861a92d3 0x25ae299853711c6 0x1a2a362c6f50d89) (w 0x2594330468b8c82 0x25b649585188cc3 0x25be3a087430d41 0x1d2c36e4971872e)) (q (w 0x1a624bac6eb12e7 0x1d0c34a49778c8a 0x1b924bcc6630d2b 0x1fdc009497792ee) (w 0x25ee4b9873e8fef 0x4a407c80f0025 0x1fe400947eb8fd6 0x1f9e3f380128ff3))))) (q (q (q (q (w 0x19d41d6863d0d6d 0x25fe1e5843892fb 0x13244c0c5010775 0xeea4c1c51f099e) (w 0x247a4c2c50109fa 0x259c1cb491f8972 0x262645d8982930f 0x1fee1dd87fb0025)) (q (w 0xbda4c5c74b0d0d 0x2464305498d925a 0x26464c5869e931f 0x1b4a4c9c6450d19) (w 0x265e33289958e6a 0x1d2c36749998916 0x19924cdc72f0d9f 0x1f8c009499d8d16))) (q (q (w 0x20dc18688b28fc7 0x13dc1dd499f90d2 0x268e16382f89343 0x20ec41b84a3108d) (w 0x269e36786ea934b 0x199a4d4c7430e81 0x131430b46458c8a 0x21b418688d08ccf)) (q (w 0x1cf433649ab9076 0x84a348c2030d22 0xeb23f9c8ab0fe6 0x14dc31749ad8d5a) (w 0x16cc3e349af8a6a 0x219a4d9c7d71363 0x26de43b89b58b66 0x18f6101863d0ce9)))) (q (q (q (w 0x1a2233ac5a30ba1 0xbe41a189b98d2a 0x26f616383429377 0x1b444dfc7430dbd) (w 0x22c42af88ac9383 0x27162d185d69387 0x271e412855f1051 0x3924e4c3030c2d)) (q (w 0x60e17384830306 0x10f421c805b0131 0x10e421083ba9397 0x206c4cc8194939b) (w 0x16bc3ea49cf8f7a 0x16e43e349d18fae 0x116c45e49d38fa6 0x1f1c2db87d493ab))) (q (q (w 0xd5c1aa87b693af 0x216c1aa87ae93b3 0x1e6c1b1882c93b7 0x277e48a819493bb) (w 0x22b24f0c7df0025 0x4a4f1c8910b72 0x119424b47ef8fde 0x17624f3c4b913cb)) (q (w 0x23c24f4c2370476 0x1eba4f5c5b50b62 0x27b642d87d3028a 0x27be29985370c29) (w 0x1c6a4f8c3ed0bb1 0x16bc41346438c86 0x128c415471b9052 0x15841f949f39036)))))) (q (q (q (q (q (w 0x9d413e858893eb 0x27de1e7843c84fb 0x1a5c391c7350e45 0x1d2e3a5871e8e6b) (w 0x83419d49f98d3e 0x17a431149fb840e 0x18fe31f874113fb 0x188c3a0c96f0729)) (q (w 0x28063a1868893ff 0x259438f4a038e42 0x259612183f28e3f 0x1ccc31186410e89) (w 0x44408680128c83 0x281629a85aa8e67 0xe52503c9a90e61 0x253c1a14a098d3e))) (q (q (w 0x283616383951417 0x19ac507c73b0c61 0x1822508c203000a 0x17a43ec4a138aae) (w 0x1c863a18720942b 0x10a50bc2950bad 0x1a7c1cb4a1987de 0x23cc18688749437)) (q (w 0x285650a87da943b 0x18c631986310009 0x178a319c0310879 0x24b43064a1f8bd2) (w 0x1a4c4de4a2185ee 0x143a349c69f0c92 0xb1c17a450f88f6 0x1a7c32486871447)))) (q (q (q (w 0xc2c1868790944b 0x28a64a78344944f 0x28ae408830d1029 0xd1a516c30b105d) (w 0x191c34d4a2f858e 0x7fc29885248c8f 0x1a6e498873e8a4b 0x10fa518c6230686)) (q (w 0xc341cc4a33880e 0x28de2cb8586946b 0xbca51cc5e70bc1 0xc343e149b99372) (w 0x28f616385e49477 0x12524d0c4f31341 0x174251fc91f0202 0x16342e84a418ac2))) (q (q (w 0x291614a85d89487 0x1af2364c73b0d91 0x17a445146bd8e76 0x24c04b89e0948f) (w 0x292620384e88127 0x21e2525c8fd1051 0xf1421e4a4d8622 0xf0c25a83ba949f)) (q (w 0x1262528c49b092e 0xeea529c4bb0786 0xd743d04a5589da 0x26364c6860894af) (w 0x10ea52cc47f0775 0xf0c21c4a5b812e 0x297e1f3849694bb 0x17442eb823f0ae5))))) (q (q (q (q (w 0x12d425d83ba94c3 0x298e1e6849a896b 0xeea532c4cd0775 0x280436f4a6787ce) (w 0x29a623d83ba9403 0x184c30c82e50c01 0x29b62758a5494d7 0x15c2537c4a90c15)) (q (w 0x29c630986170486 0x1924539c73f0c49 0x1450786ac8c93 0x14dc53546ad875a) (w 0x25f41014a0f8c26 0x2044185877692fb 0x261e4c3851694eb 0x250253bc4510a35))) (q (q (w 0x101c21c4a79923e 0x184c121861694f7 0x297e52f849a8487 0x12221a4c3490c5d) (w 0x24ac28b4a7d932e 0x2a0621084e894ff 0x198a541c0ed0321 0x25e40c94a858e86)) (q (w 0x2a1e1ab81b30686 0xb1c2708a0105e9 0xfec3564a0188b6 0x12f424b43fb87ee) (w 0xbd44ce81949513 0x2a361b183949517 0x16aa4c7c98f0729 0x192436e45ab884a)))) (q (q (q (w 0x157c2ec464989be 0x122c4d3851a951f 0x1b7e54286de9523 0x2a160ab84e3121a) (w 0x132626784c90775 0x2a4e14a85570bb1 0xc641cc8a958c1a 0x131e2638a64952f)) (q (w 0x17642e8827b0b55 0x2996495851a8b57 0x2a6603a84470326 0x104254dc1450321) (w 0x1dca54ec3bb08c6 0x126a54fc74d034e 0xac4e54aa18796 0x1bd43924aa3887a))) (q (q (w 0x1b0a552c6e50bbe 0x141ff863b0d3a 0x2aa62ce8584954f 0xe443124aab8806) (w 0x264c36b43918a32 0xbd2556c2f51327 0x2ac60c88aaf933a 0x1b4e36989210a2d)) (q (w 0x248624489970329 0x642532ca650321 0x146a4ccc0f91332 0x6ac3cd4ab38886) (w 0x2ade0d88776956b 0xeb21b3c3670f35 0x4ec3bb46b78d6e 0x2aee08587769573))))))) (q (q (q (q (q (q (w 0x1a1e28b892f0d0d 0x24be07581b105ea 0xe544b7c96f0c49 0x260a55ec3570392) (w 0xd5c4094abf83d2 0x1bd436b4ac1902a 0x1a3e355868e8daf 0x2b0e2498031092d)) (q (w 0x10e2562c3bd0871 0x2b02563c43b005a 0x2b063de8963070a 0xbe2564c35d0685) (w 0xf5c2494acb8d1e 0x22c3de4acd9586 0xf62568c755159f 0x64a569c439158e))) (q (q (w 0x2052495c5191256 0x12f45384ad586f6 0x25d64ba851895af 0x122256cc0f90321) (w 0x2b763778adb932a 0x159c2a882390c31 0x1ac635883ac95bf 0xf52570cacf0875)) (q (w 0x2b8e2a785510066 0x1552572c3cf0aa9 0x184a49ac54f126a 0x7a43bb4ae78abe) (w 0x2ba64088a2b0622 0x40455bcab70f79 0x1cce3ef80130e66 0x20523efc3f50b11)))) (q (q (q (w 0x258c40a4aeb951a 0x2bbe0e581b515db 0x100c5694af18eaa 0x2bd62f3861e95e7) (w 0x138a57bc0ed0eed 0x1ad41d64af982ae 0xc640dd83948d6b 0x1454491860695f7)) (q (w 0x2b3257ec62f0bce 0x72c5684aff897a 0x4043bb4ad1836e 0x2c0624e84b1092e) (w 0x55c0a383671025 0x205415f875486cf 0x1b92581c1b7036a 0xe143de46e58dea))) (q (q (w 0x242c36e4b059026 0x242e07c82f48dbb 0x2c1e0d881c915d9 0x2c260a3814d1609) (w 0x161c2c2805d0821 0x28ac18c8aba9617 0x24641ca4abb902a 0x2042587c60d161b)) (q (w 0x11fc28f4b1181f2 0x28ac0e18b0e9627 0x155c2e94b0f902a 0x181a58bc295162b) (w 0xf2c2494b198aae 0x2c7634d86229637 0x64a58fc55f0ba1 0x2c243cd4b2180ea))))) (q (q (q (q (w 0x7e41114b2389c2 0x17fe29b85fe8447 0x149a300c5370c01 0x7ec12c452783fe) (w 0x9760fd825c84b3 0x89212dc1fb04b5 0x7f4165422583f2 0x16a629a85a88597)) (q (w 0x15d22b8c5330ae1 0x14d42d645758a66 0x15ce29985728b5b 0x24a525c38d1495) (w 0x7cc126408f811e 0x936295855c8127 0xffa1fec3a307f9 0x14bc2fb43ff8746))) (q (q (w 0xb260fa82c88abb 0x11822cac52d0b29 0x7c410d4461874a 0xf061d083c08437) (w 0x279a0fbc1f70a45 0xf144fa45238202 0x279e1d18aa68bef 0x27321fdc3a307f5)) (q (w 0x18e400249cd875e 0x18ee31d80048c73 0x1231ac6350009 0x19ac10140058c6e) (w 0x19ae33682028c6f 0x80a336c66f0405 0x19cc101466f8ce2 0x19c635783ac8407)))) (q (q (q (w 0x16ea1d6c6b30759 0x1c4c2dd46738e2a 0x16ee38c85ba8d5f 0x193a32dc7430cb5) (w 0x1bd432a464f8e3a 0x197637a865c8cab 0x197a32bc6ab0cad 0x1cec37c465f8d56)) (q (w 0x19de39d86768d57 0x1afa359c73d0df5 0x1cf431a46bf8e7a 0x19ae39e866a8c6b) (w 0x1bf2338c73d0ce1 0x1cb438346f58e5a 0x1639680048df3 0x1ac2336c72d0cd9))) (q (q (w 0x1c5c33746b18e5a 0xeb638b83ac8cdf 0x1b6a365c6e90d95 0x1ba431c46db8dd2) (w 0x1ad637486b48c73 0x18ea33fc69d0cfd 0x7e4009463b8d3a 0x7fe0ff801283f3)) (q (w 0x4a0fdc1fb0025 0x81400941fd83fa 0x1a763dd8012840b 0x4a374c7ff0025) (w 0x1e6400946fb900e 0x1c1e40580128dfb 0x4a389c8030025 0x2c10940138ea6)))))) (q (q (q (q (q (w 0x3e00782128017 0x7da008c0110425 0x149a0fbc529074e 0x6d454c42138a62) (w 0x1c561db89cc8a4f 0xd0a38bc5031645 0x15cc2ec47198d2a 0x81e502827b040e)) (q (w 0x204238ec14d1591 0xd541ca41138226 0x1cee18c8a8c8e5b 0x25f239ec4250bad) (w 0xe5a2acc5590ab6 0xe243de47438d52 0x1e6636f81928ea7 0x1eee305899b0911))) (q (q (w 0x2b6238cc7190cc5 0x2c2427147ff828e 0x201e1bd88109007 0x104a405c1930f79) (w 0x273621e843900b6 0x17442ec827b1409 0x28161b0863c93eb 0xe52089c1130f79)) (q (w 0x2a5a54cc3570632 0x2a9e40a87770952 0x64a564c96f072d 0x1832591c6250cc2) (w 0x155c592c3991232 0x2c9e2eb85d1052a 0x3c008800b13c1 0x2cae0a38a829653)))) (q (q (q (w 0x7a40f187770f36 0x157c2d54b2d8346 0x163414a8ac8965f 0x2b262af85d10bb2) (w 0x2b6e33284a915b5 0x2c464b1837b1621 0x2cc6087811513c1 0x2cce2ef871f0c3d)) (q (w 0x1384271845f07f5 0x2cd64bd84e087f7 0x3b427089c10911 0x187a59bc45b0952) (w 0x29842c681910cc2 0x206c5668a5101ce 0x1ef43bb8147166e 0x17a423d81d903d2))) (q (q (w 0x13fc3cd851f0346 0x13ac40e84fd105a 0xeec23f882b1202 0x2c2427046619046) (w 0x294455d8394966f 0x2cdc22d881b159a 0x1d2439f86a912e6 0x198440a89dd0c46)) (q (w 0x147c0d185e908f6 0x13f441684ff0f36 0x11fc41584eb103a 0x188a330c8230776) (w 0x25cc1ae8b398e7e 0x2c241bc84e11026 0x2cf62d988189677 0x116c59fc81b1636))))) (q (q (q (q (w 0x2cda59dcb3b1683 0x188c39f89731682 0x20b459d881513ba 0x11ec27f847f0f36) (w 0x20ac2f484eb103a 0x208c1dd84fd105a 0x2c2a59dc8290cc2 0x177c30f85210b1a)) (q (w 0x1b844b987230e7e 0x3bc3dd4b4189c2 0x2b0459688148f77 0x19a439f862306c6) (w 0x116c27086e712e6 0x15245854b439612 0x26a430f858d0ba2 0x6442db8663104e))) (q (q (w 0x2064073819b0f7a 0x206c58d8493092e 0x147c0d18b091686 0x17a43308b3b103a) (w 0x20b423d847f1056 0x13ac27f879b09fa 0x29c2330c8230776 0x208c1dd848108fe)) (q (w 0x28044094b3b8cc2 0x20440778b0906f2 0xc0c19a83250eee 0x2d162e186249687) (w 0x25cc354873f0726 0x277458484e10dce 0x20b422d8b43102a 0x2cfe59f83030f36)))) (q (q (q (w 0x2c2454686dd09c1 0x185a36ec39b102a 0x13f423f8b3b167e 0x207427f848108f6) (w 0x198441183bb09d6 0x16d44134b3b9052 0x147c0d186dc967f 0x2a3236ec45b0606)) (q (w 0x66c40a87bd120e 0x39c0d18b090736 0x206c57f8a510a3e 0x11ec30b83030dba) (w 0x13f441684eb103a 0x2cec57384ff0f36 0x208c1dd848108fe 0xccc59446618cc2))) (q (q (w 0x138236ec823065a 0x51c5418a518dbe 0x7640f487bd0eee 0x2cd43114aff8346) (w 0x44a59ac35d029a 0x1c7421882c7032e 0x19a4323897309c6 0x53431187490e7e)) (q (w 0x39c2f4881306ba 0x1c1ec843c8227 0x2cee569841300b6 0x188c38e85dd09c1) (w 0x2d1e2cd85d69687 0x204259ecb3d1051 0x2d2e3de8b498712 0x2d3621f83bd0919)))))))) (q (q (q (q (q (q (q (w 0x188a5a7c2c71561 0x17a41b1897192e2 0x2d4e13b85ac96a3 0x2ae25aac5850b16) (w 0x20541818abb0632 0x1aa439d87769573 0x188c47e874903ce 0x17a440a836316a2)) (q (w 0x3b456d473b8346 0x7643de845b165a 0x122247ec1e90eee 0xb1c5564adb81de) (w 0x2d2e0778b4a965b 0x182a3ddc3110f75 0x19062f483630c82 0x24825abc5e70bbd))) (q (q (w 0x2d6625480ed035a 0x165c5adc5b7104d 0x2d7e2cb8b0a96bb 0x2d862ca86b50e1d) (w 0x1d40ca4b6384de 0x2d9e382824c96cb 0x150c2ef4b698cd6 0x27825b6c48716d7)) (q (w 0x3344f04b6f80b6 0x1c6a5b8c4971586 0x17743054b73880e 0x1d45ac4b7585ea) (w 0x2dde1c0881096b3 0x27825bcc0f91026 0x279a5bdca3f0212 0x26a43104b7d8832)))) (q (q (q (w 0x2e062d9882896ff 0x2d525c1c3791025 0x157c5714b55880e 0x2e1e22a8496970b) (w 0x2e2618185e70c2d 0x13825a1c14d1685 0x2d4440a4b8b828e 0x68c2eb8295073a)) (q (w 0x1e6c41685b31052 0x208c2128503130a 0x1dda1cec8190cc2 0x7840ef875516b2) (w 0x147c1ce882a96b3 0x2e3639186e0873b 0x17425c7caa509bd 0x245c5c8c6070aae))) (q (q (w 0x2e0438b8b938dc2 0x1ef238bc4250bd2 0x44c3348385032e 0x181c24d873901ce) (w 0x138c2ab85490862 0x2c245c985d10b0a 0x16dc4128829104e 0x116c40d85b90b66)) (q (w 0x140c3cd871708aa 0x17a424e84250842 0x137a089c6611032 0x1cbc3678487085e) (w 0x2e4c2e885570c0e 0x1c5e22d85e90b32 0x137a089c1131055 0x14043304b959726))))) (q (q (q (q (w 0xe7440e8113105a 0x2e5e21085848227 0x2ca25cac3f51729 0x70c4c34b299046) (w 0x2e6e21585149733 0x26fc4ca86ed090e 0x269c2434b9d8dc2 0x137c214842f0a2a)) (q (w 0x206c4d3c45b173a 0x9325cec819103e 0xb9c55c4b9f846a 0x155c3178b290c1a) (w 0x179c15e82bf056e 0x2e4c2eb85d10eaa 0x245c3768515088e 0x16cc41486e1137e))) (q (q (w 0x204c163881085cf 0xd9c3de83490712 0x177c2f285e70c5e 0x145429086eb0e96) (w 0xfd421485850b12 0x16dc41384df09c2 0x165c5c8882a9743 0x204455d82f49723)) (q (w 0x125c1c4896301ce 0x177431783670f7a 0x1a3c48b8b910bce 0x165c41586f70dde) (w 0x41c3bb436788aa 0x1ef440a81c9092e 0x175c3aa8b03057e 0x2aee28a8517088e)))) (q (q (q (w 0x91c1a383491025 0xfd42f385dd0b12 0x191c48b84e31722 0x2aec37b86ef06ce) (w 0x165c1738ba108aa 0x16cc41485b7104e 0x20b440c881f173a 0x125a173c81d1056)) (q (w 0x14241dd4367820e 0x2e463cd8abb8a0e 0x18ba5cec8230356 0xe641a78ab905d6) (w 0xadc5948815072e 0x1d5414a82bd057e 0xbae28c84470bae 0x161455cc5490ba1))) (q (q (w 0x2c2a5d1c4df07ea 0x1c8c2f285210a12 0xb1c3cd8ba30dc2 0x204440a88130386) (w 0x11541c48963070a 0x1ef408383670932 0x2e8e2cb881d173a 0x2e4641181471721)) (q (w 0x2e4427184310325 0x1bac4b986f70cd2 0x161429085e4974b 0x204440983f5058e) (w 0x11541c4838509be 0x1d2c5d287bd06ce 0x209c2cb86eb12e6 0x2e9e2d988290b6e)))))) (q (q (q (q (q (w 0x11545c883670f79 0x10a44b984df09c6 0x2e9c17585190d3e 0x20a441385971746) (w 0x16e42d985b7104a 0x1ddc4f9881d1032 0x207c173882b0962 0x2d7441642e7905a)) (q (w 0x2c3c085830085d7 0xd3c17082dd06d6 0x10a45c988028603 0x155c3178afd0bce) (w 0xc0426a48038ba2 0x155c2b18b291006 0x175c2e8854b04e6 0x10843cd85850b12))) (q (q (w 0x11fc1dd84db0a12 0x16e42db8825104e 0x20ac40f882305d6 0x2cf440c849d105a) (w 0x1dda173c81d05ce 0x7241ca42eb8392 0x158e58888148603 0x126424980d108d9)) (q (w 0x165257ec3c71007 0x2c3e30f862304de 0xfee0c9801707f5 0x153a59ec70d0b29) (w 0x290a5aec3c70ac2 0x2e46303861f0aae 0xb9c57ec3b115f9 0x127426e8511084e)))) (q (q (q (w 0x29045d34ba393e6 0x12745d181a30a32 0x1ddc2dc882513e6 0x20b42cb882b0962) (w 0x138a5d1c5b7104e 0x1ef45d4c1470f32 0xb9c0ed81d10f36 0x111c2e887550ac2)) (q (w 0x2e8c2898429085a 0x1444213882d0b2e 0x20942d9882909ba 0x1ddc2db88270b72) (w 0x2e0a5d1c82b0962 0x6dc4088815058e 0xd9c24b87bd0216 0x2e0e2ef85e108aa))) (q (q (w 0x1ef41de818d0869 0x137c22a83670926 0x1bfc35a83f709c6 0x205c4108b8303ee) (w 0x1cfc3a586e50d8a 0xfde2c6861f031b 0x175a0c6c5e90319 0x1b1656084359606)) (q (w 0x17a41fb818d0c46 0x188c2c686c4831b 0x6343a383f78c3e 0x2c5c1cc418d8bd2) (w 0x204c1c08a2b0c12 0x2432362c81506ae 0x1b121fdc15707f6 0x2b041fd881306f2))))) (q (q (q (q (w 0x16342f487dd1042 0x26a448b861f0c46 0x1bbc354866912e6 0x146437b86eb0dda) (w 0x17a42dc85b7031a 0x6540738496831b 0x1ef458787490cd2 0x7dc5c7845506ce)) (q (w 0x1ac435a870d0dfe 0x144c214842d0882 0x12742db88171042 0x2e8c2f4818d0b72) (w 0x12bc24e85b31052 0x12c43bb89f30956 0x42c111418d9056 0x16dc4ab882687f7))) (q (q (w 0x15845ce8ba68d8b 0x20941b387bd0d8a 0x74c16043678b72 0x1ef411f827303a2) (w 0x2e942eb85d10b12 0x247c17381a30842 0x109c41183670986 0x2e8422a84dd0a22)) (q (w 0x20a42cb86eb12e6 0x16dc413818d0b66 0x2bf441241d1905a 0x66c24b41d38b72) (w 0x74c1738ba50f7a 0x8fe41684dd084e 0x8fc23f8a4109b5 0x11540e88777160e)))) (q (q (q (w 0x144437589731742 0x20a44168597031a 0x20942db88270b66 0x158417341d18b72) (w 0x144428b81a30ba2 0x109c41681d10b2e 0x20942d9882909ba 0x206c2db88270b72)) (q (w 0x2d9a0e8c18d134e 0x182c22c82350ce2 0x25cc48b84df0c0e 0x137a11fc73f0e8a) (w 0x1c345c986b108b2 0x8fc30f8b0f0b1a 0x16e421484430882 0x2c3a11fc5e90b6e))) (q (q (w 0x1c24388824d0752 0x9bc11a82d50c7a 0x187c31186070c16 0x1bb437789a9122e) (w 0x17a411f82e78a2a 0x1f7440b882103a2 0x16e42d988291056 0x153a0c6c18d0b6e)) (q (w 0xfa42e841d1878e 0xd9e1b08202847f 0x250226dc3991029 0xafc2ec46c587a2) (w 0x1c461e385528e13 0x25063038b9f0c15 0x2502403c8071029 0x118258bc6710e0a))))))) (q (q (q (q (q (q (w 0x3162f085df018a 0x2d9e2cc84050b09 0x1ccc0888109156d 0x1cc44d48b0e8223) (w 0x17a43588b170e1a 0x250437c870c8e67 0x26a439786f9961e 0x115c24386d10d9e)) (q (w 0x10ac22184410e66 0xb9c2f485b70b72 0xb9e2db85b90bd2 0x268422bc56112ad) (w 0x20944138733905a 0x208c2dc85b705ce 0x20ac3ee88171042 0x20a440d818d103a))) (q (q (w 0x165c11f42e78b66 0x2c0c3a98a2a956f 0x1d4e2ab85d90e12 0x1bbc4d489170df1) (w 0x182a37cc5e90dda 0xfda3a9c6070ea6 0x145c3a987311352 0x110422387550df2)) (q (w 0x1be62f488290886 0x7dc58783ab0189 0x19b436586ab0e1a 0x8d416a82030c6e) (w 0x187c303860b04de 0x1d2c4d489170c46 0x145437586ed0dde 0x1f7441085e90df2)))) (q (q (q (w 0x8d62dc85b7090a 0x1cca1d5c02f0445 0x16dc4128827046a 0x207441588230b72) (w 0x63417385b31052 0xb9e4b08516846b 0x204c1ae82c71461 0x50c0b581710f36)) (q (w 0x42c206881109d2 0x2c0424b8ac313c2 0x17a42588777093a 0x2c3c38f80c482d7) (w 0x1bfc38786c903ee 0xfca0b8c6b5135a 0x154c0858223007e 0xf1c2b08a790932))) (q (q (w 0x118c0b884150776 0x2084411857702d6 0x128c257849d102e 0x12c43bb881d0956) (w 0x2d6c29c85e90b7a 0x1ad43878b0e8217 0x5c62dc882482d7 0x8d40c689f30216)) (q (w 0x8dc1fd410b9056 0x175c53c84990aa6 0x268427b83c70ac2 0x12521fdc5971046) (w 0x208c4d0823f16f6 0x1614202840d09ce 0x2d6c2cb83fb0a4a 0x12c43bb89f3093a))))) (q (q (q (q (w 0x63440e882b046a 0x42e5c0810b105a 0x15420c6c6790435 0x145a11ac55507d2) (w 0xd545cc43fb95ba 0x1be61e884988d97 0x255a399c96d0321 0x4044f04a3187da)) (q (w 0x6a41cb4add8212 0xdec1c488150f7a 0x1274574851e962f 0x1c0c07d894105ea) (w 0x13c37f86ab0c72 0xd041a1845d03ee 0x204416385e30bc2 0x15842ec8295162e))) (q (q (w 0x16e42d988251052 0x1a3c323874b122e 0x1d2439f87450d52 0x13c43cd835d0c46) (w 0x17a440d87dd102e 0xf6c085881f1056 0x42c40f84ed0cc2 0x1c5a381c577105a)) (q (w 0x20ac213839d093a 0x42c40f8661103a 0x73c5ac87bc8e2f 0x1ef43dd8b489283) (w 0x127426781570eee 0x116c2f4851f1682 0x25042818661103a 0x207422d8b350f36)))) (q (q (q (w 0x42c40f84270e06 0x20ac41685e91036 0x122a381c81316b6 0x13b438b4b1781da) (w 0x42c40f86611036 0xc64403471796b6 0x133c30587770622 0x2ba45754807893a)) (q (w 0x147c0d1838106f2 0x1d143548917100e 0x17442c6861f0e92 0x13c43cd81710ac2) (w 0x20ac2f4810b103e 0x201e381882d0e2e 0x133c3bb87bb16ed 0x14344a0851f093a))) (q (q (w 0x206c403881d08b6 0x207c1d7882b0bd2 0x1c0c38b83b10216 0x2bea381cb81105a) (w 0x147a38bc79b13ba 0xf1c24c83f30256 0x1ddc41288290ac2 0x1aa438b85b90b66)) (q (w 0x12d44ee86230e92 0x208c276866109e2 0x2054085881f0e06 0x4ae415882d0bd2) (w 0x44c38bc4bb0a3d 0x14740e9839c8227 0x207c38184270226 0x27d2095c12b0216)))))) (q (q (q (q (q (w 0x2e1a0e9c3af0ac2 0x245c5c8480781ce 0x147408949419352 0x109c330839d09da) (w 0x44e085881f0e06 0x12641bd89e90755 0x20942b083c70aa6 0x1c0c08984bb0b72)) (q (w 0x44e085881f0256 0x2e02095c1f70bbd 0x26fc59b41138226 0x2c2c2b08524873b) (w 0x2e041d5c59712ae 0x140427785b7104e 0x44c2138823130a 0x1222085c10b103e))) (q (q (w 0x44e24e84cf15ee 0x16dc4128457104d 0x31c07244578b72 0x20a2063c13f0282) (w 0x1382072c5b308ae 0x2b045644457900e 0x42c0b88963102a 0x134c53547039702)) (q (w 0x1e6c27c84f50776 0x205458381c30eee 0x201e411855f12c6 0xeea574c2470681) (w 0x5c2575c4f909ea 0x20b4381810b100e 0x201e2b28a6a8e07 0x16142c5842516a5)))) (q (q (q (w 0x207c3818b8095ef 0x2bee2f386148e07 0x19ee336867b0125 0x2e0459bc597163d) (w 0xd541a14b418216 0x20544098811058e 0x2d261bf83850712 0x1c0c5a9cb4102e1)) (q (w 0x27a41114703903a 0x153c2a883890066 0x25843124b598abe 0x88a5bdc51916ef) (w 0x2e0e2a8854f0066 0x2e1e1e384c10931 0x2d6a5c8c49d0c2d 0x4344f047038e06))) (q (q (w 0x2e6656184971727 0x2b7c30c82fb1705 0x16642e842fb8aa2 0x2e8619a8814973f) (w 0xeea5d1c5990b09 0x153a5d2c4c1096e 0x15940e84ba78aca 0x2eae08a86f883a3)) (q (w 0x2b8a5d6c49f0a29 0xeea5d7c54f07ce 0x273a5d8c4d30996 0x206c076842b085a) (w 0x134c24e8ba50eee 0x277427a8aeb14d6 0x2c0c15f88151592 0x17442ec8755084a))))) (q (q (q (q (w 0x20b40c48823088e 0x29aa27ac10b0abe 0x157c57389cf8902 0xc0c36e84da9767) (w 0x179c4f88615052a 0x10942cd861f0776 0x2c0c23f88230b1a 0x1aa44d485d10bb2)) (q (w 0x127428a86f70dda 0x208c2af84f51766 0x29aa27ac10b105a 0x5c2581c3b10ad2) (w 0x2e241ca44f589ea 0x2e025c4c3570c46 0x2074381881f09ea 0x1c0e19a861889eb))) (q (q (w 0xe5227acb5309e9 0xd5c1cb4b5386ae 0x13d627a8b5a976b 0x2a42554c4051551) (w 0x5c25dbc1b101da 0x13ac2768661100e 0x208c08584f5103a 0x201e40e84f509de)) (q (w 0x13d440384ed098d 0x13d60858823103a 0x2ca4403c23d0bb1 0x17f45dcc5d10b36) (w 0x157c5738a6b0c32 0x16e42d988251052 0x6425ddc10b1046 0xba4300445788ae)))) (q (q (q (w 0x2e3c13987de85d3 0x17ec11e85211652 0x174c30c82fb0bce 0x116c2cb855f15ce) (w 0x2d5e0fb8b568fbf 0x18625a0cb411775 0x8f430c4327864e 0x2eee2cb856b0ba6)) (q (w 0x5c2175c2eb1029 0x9cc1604b419682 0xec41da8660977b 0x16e42d989c6977f) (w 0x2f062928584938f 0x18025e1c5490b09 0x42a2b8c5710412 0xdd45944601938e))) (q (q (w 0x2d045ad49c786e6 0x16dc5cf88269683 0x2e942d988290abe 0x12744d3881b1046) (w 0x13d65a0810b09ea 0x1ef25e2c357130d 0x13d440f4bc782ae 0x2f26583851689eb)) (q (w 0x2e020b8c4f502e1 0x5c441184c7173e 0x2d6c3008b410216 0x5c621a85168217) (w 0x2b2221acadf1705 0x70c40a44f586ae 0x271c594879b06de 0x3ac0c8460185c2))))))))) (q (q (q (q (q (q (q (q (w 0x12940e4851a938f 0xca41928777102a 0x1cfc521861e9683 0x1b7419782ea9487) (w 0x169431742eb9652 0x2e065dc89f496b7 0x9625dcc3f51589 0x2e8c4804bcb80b2)) (q (w 0x2f36201897f0a4a 0x2e925a1c35d1685 0x42c40c8823179a 0x1ae42f78670979f) (w 0x170422483c10c3e 0x137a5e8c3dd0b62 0x1b3c4b984871772 0x1641bc825897a7))) (q (q (w 0x16142c588150b42 0x10e421d854915a2 0x132c1dd840315a6 0x1bac28b8b070eee) (w 0xfb424e882317a6 0x2f3c40d845b1032 0x152457b4bd58216 0x101c56984390abe)) (q (w 0x2f5440e8bcf17af 0x2f561f6810b1032 0x16d438d855f1049 0x13e455a4bd9904e) (w 0x207c5ea8bd897b7 0x17442cc83ba97ab 0x1ddc41484d30996 0x2f7641181c708a2)))) (q (q (q (w 0x205430f833515f5 0x10ec4148ad10b82 0x132c1dd8403173e 0x1454583877709a6) (w 0x2f4c375873f0a2e 0x116c40c849d1046 0x2bee0858bcf1036 0x13a40a1819d1015)) (q (w 0x19a4367848708aa 0x1bc28b86f70dd6 0x258c5ed83ba833b 0x2b443bb88150996) (w 0xef41f3819d160e 0x206441184390876 0x202e40d849d0216 0x2bec40e8407179e))) (q (q (w 0x153a57dc10b1032 0x169c1754bcf8796 0x18542e889f50472 0x1bbc52185170bce) (w 0x116c24389950d9e 0x108c40545a7905a 0x169c40e85d113ea 0x206c24e8551077a)) (q (w 0x153c0858819179e 0x209c2da88250426 0x2f544168afb0e36 0xf9c56945a7903e) (w 0x2f345ec4afb8872 0x208c5d2810b1032 0x42c5e6881897ab 0x2f6c33a871a97b7))))) (q (q (q (q (w 0x169c4118ba517aa 0x9f41a48bca8ceb 0x100c31785890876 0x1ddc26583bb0b3a) (w 0x2f4c3758517160e 0x183c5ec849d1046 0x2e74570427d87da 0x134c26583bb0806)) (q (w 0x2f743aa8b070eee 0x168c5d844cb9046 0x1c6c58385d10eee 0x1bac28b85150996) (w 0x9f424e882317a6 0x206433a881b08b6 0x9f62d3881f0216 0x132e41184f71749))) (q (q (w 0x42c40c84071015 0x202e26989a08ceb 0x2d641de8b170f79 0x1c6c2da88250a9e) (w 0x19d4413821317b2 0x145c37586cf1036 0x202c3bb849d160e 0x208c13e881d0996)) (q (w 0xf0213ec5a7103e 0x18ec4f386bb0752 0x138400f8051017e 0xea6244848709be) (w 0x1ef4047810d13c9 0xf0c03783bb128a 0x132e41184390876 0x55c22a8b990f79)))) (q (q (q (w 0xfd420584e309be 0x1bac33489730996 0x42c40c85170dee 0x19d613b82588b4f) (w 0x162c2c2837900b2 0x25fc5688525102a 0x148c4f046bb8876 0x162c3bb82571017)) (q (w 0x1bc29283bb129a 0x10ec563897f0786 0x284212bc8230872 0xb1410b821906c2) (w 0x29d449782f7072a 0x20940738add0eee 0x137c22a8b1b092e 0x54412b83f50816))) (q (q (w 0x1ef440a845702aa 0xe041c283791022 0x1aa4334868f12e6 0x169c37b86eb1026) (w 0x1f7440b88210a2e 0xeea2d3c10b1032 0x12641e183cd1016 0x1aec3bb840b15ba)) (q (w 0x2f645e685a7160e 0x202e08588191046 0x25f2497cb930f79 0x14c1a3497d8452) (w 0x5ac35e85dd07fe 0x2a142708417135a 0x43404749e582ae 0x208407389e50f7a)))))) (q (q (q (q (q (w 0x27960858819102e 0x1194270808f178d 0xf844f2849708aa 0x26fc4d486eb0a32) (w 0x132c33189030d2a 0xf0c1dd846f0876 0x208c08588190872 0x2ca42fe8616811f)) (q (w 0x1a02265c2b50dba 0x85c150c2a10cd6 0x1a2c31282f706c2 0x277c33186651352) (w 0xc2c0758257013a 0x1ef404c88150eee 0xde429182cd1022 0x27845948381070a))) (q (q (w 0x1642c682771026 0x162c2c2856b011e 0x149448083bb0b62 0x1aec1e1806f104a) (w 0x10e421d8ac712fe 0x202c3ee88211046 0x20645ec8bcd0aee 0x2cc408b408f8216)) (q (w 0x1194014819f15ba 0xf2c1dd8499087a 0x67e4118b1b15fa 0x177431c836713fd) (w 0x55400c8217058a 0x253417b82f509be 0x240c4c5897308ae 0xd342c185d684af)))) (q (q (q (w 0xe541cc834f052a 0x2e406782570d3e 0x2b7408b877714ea 0x125c5618b7101ce) (w 0xfd43ee88171042 0x204408588190816 0x20541c287bd0702 0x24dc24c425786f2)) (q (w 0x95c4094367879a 0x4343de8111150a 0x2784232849701ce 0x240458183bb06ce) (w 0xfd4205819f104a 0x208c5ec8bcd011e 0x20b426e810b1032 0x2c6c5c08900811f))) (q (q (w 0x29ac2fe847d076a 0x208c04786130c32 0x29c2047c10b1032 0x165c1dd810d8bf2) (w 0xf0c29285850b3a 0xeea12bc43912fe 0xec408644578a0e 0x17e41a48258821b)) (q (w 0x15a42c383bb04e6 0x24044ab85970bae 0x95c205819f0a4a 0x20920cfc823179a) (w 0x84c5ec85b5179e 0x23c0cf8257904e 0x207c26e810b1032 0x1af41ff408f84fa))))) (q (q (q (q (w 0x2b44576419f935a 0x10ec1de848d0316 0xb4c2ae46818872 0x2842169c5df0bca) (w 0x173412f829d01f6 0x20a459488151022 0x155c19783350652 0x184c30b824315ce)) (q (w 0x187c05f85e70be2 0xef420c8417091a 0x1443bb8439033e 0x128424f84a507ea) (w 0x190c4d484df09c2 0x1bb4367897317a6 0x205c41086eb0de2 0x2fe22d88190fba))) (q (q (w 0xef456885630919 0x2c1207dc4390876 0x204440a82c7036e 0x179c30b8b41066a) (w 0x185a2b1c5df0bca 0x17342f383911742 0x157c41485910c3e 0x2bd430943918aae)) (q (w 0x1ad41c886af0b22 0x158c0fb86ff0d66 0x25cc32187230e7e 0x205c41086e30dc2) (w 0x128428c8bad0a72 0x173628a84a50eee 0x190c4d483910e05 0x2b4436a86d1102a)))) (q (q (q (w 0x14421d8681033e 0x173426f84e107ea 0x145425084a50eee 0x205c4108bad0a32) (w 0xe4605f845b1032 0x2cca2e6c4a51791 0x170422686b10bde 0x1afc37a86af03ee)) (q (w 0x105c02883ff0d82 0x205c41084df09c2 0xc0c19a84da8c87 0x172430f85e70c2e) (w 0x1acc5ab44db8b82 0x14e441486af15ce 0x122400f8bd08d03 0x1a0426d8513090e))) (q (q (w 0x1aa44ca87230e7e 0x190c37386e112e6 0x2fc1c885cd0eee 0x116c08588171042) (w 0x115a05fc5390aee 0x67c3cd83c5082a 0xfd40288b090872 0x1384250849f0723)) (q (w 0x208c4b98bd309be 0x15dc40c88171042 0x137c1c884e088af 0x206440b88211046) (w 0x167c31743918aee 0x17e430b82eb0c02 0x3ec2b284030776 0x158c2908adf05f6))))))) (q (q (q (q (q (q (w 0xe4437089950e46 0x2c1c250849f0eee 0x206441185190a2a 0x3ee22d84570dd6) (w 0xf140458b9d0f79 0x127c21c843b0a2e 0x206426f839107ea 0x1bfc0fb82d28723)) (q (w 0xeb61d686b50e52 0x2c4421e8ad11029 0x145c2438489077a 0x265439183ad093e) (w 0x11443aa83910dc2 0x1bac07d8449089a 0x20b43ef882908ae 0x206440b8821017e))) (q (q (w 0x15dc22d86030216 0x9f4047881b0a72 0x2d1c17540bf903e 0x205430b82430996) (w 0x10f45c78ad10bce 0x145c24383bd0a86 0x26fc37686e1132a 0x18f207dc45b09be)) (q (w 0xe541cc83610536 0x114c1818335102a 0x179c2f886c70c2e 0x20840b586b70ce2) (w 0x175a175c7dd102e 0xcbc594859b056e 0x187c2f386170486 0xbac225841b0eaa)))) (q (q (q (w 0xbae2bb810b0a32 0xc0c5a082f31021 0xfdc2f385db0c2e 0xbac28985630a8a) (w 0x3ec25084a50eee 0x1a3c39186ed0e7e 0x26fc4b9846f0d52 0x137c1dd86e70dc2)) (q (w 0x2c0c56983f50806 0x42c40c8823105a 0x20942d8890108b6 0x17ec1a440fb9036) (w 0x9cc2058b2904b2 0x2eec2c385850bae 0x42c40c80fb0b2e 0x23c05f89010a4a))) (q (q (w 0x121a05fc81f04fa 0x205425281c90da6 0xef419483250eee 0x1864412854f086a) (w 0x209c1098bd90b6a 0x23c40d845b017e 0x2062047c27d103e 0x95c05fc10b14f6)) (q (w 0x42c40c881b0796 0xbae41189a081f7 0x2f5c192c9cf0c25 0x208c21c83c505d6) (w 0x129456d42eb880e 0x123403789388693 0x42c17588188723 0x23c40e80fb090a))))) (q (q (q (q (w 0x2f6417d40fb84fa 0x3ee13e80fb0426 0x964234834b09d1 0xd9c21d805913c2) (w 0x16142c5827705d7 0x206440d8257080e 0x29aa12bc81d0216 0xec41f486130c4e)) (q (w 0x101c2c28ad30872 0x121459f88230a4a 0x3ec412852504ae 0x42c40c808f103a) (w 0x2dbc21e408f84fa 0x3ee1e5897f06ce 0x4f212bc40715ed 0x9e1ec8031004e))) (q (q (w 0x39c0148195125d 0x25cc26f84550936 0x145c37b86eb0cd2 0x1bc48f8777160e) (w 0x10f41fa84030816 0x206441183cb12fe 0x135213ec49d0216 0xbee21c83e708fe)) (q (w 0x1224243801f0781 0x137c37089950697 0x1ae417d83ad87ea 0x171430385eb0ce2) (w 0x1cbc28a844d0892 0x206c22d8bd30dd6 0x205c410849d04fa 0x2064047882b103e)))) (q (q (q (w 0x126217dc5390216 0x2c6c1e580fb01a2 0x204c0ab819681f7 0x1b6458883790cd2) (w 0x22c24388150f7a 0x10ec1de806f15a2 0x1ae41d683f78872 0x1d5430385eb0ce2)) (q (w 0x114422684490b8a 0x1bac39785170a2a 0x206c4f9845b17a6 0x205c41082fb01f6) (w 0x2064047882b103e 0x187a17dc5390216 0xeb62f486070b7e 0x20721d4c45b0751))) (q (q (w 0xbee480882905f6 0x2c6c21ac47b1005 0x42c40c83cb04fa 0x2c64521427d903a) (w 0x1bb44a086ee889b 0x1ddc583851708af 0x12744118bcd123e 0x28c453044cb8bd2)) (q (w 0x208c265882d0b2e 0x136e08588191056 0x144e1d883c31005 0x162c2b1c0590875) (w 0x4442d345cd8816 0x278423284971602 0x165c1dd882d0b9a 0x208c1b38a610b32)))))) (q (q (q (q (q (w 0x149408588191056 0x9f426d851309b6 0x44640e810b1032 0x2db213ec72f0899) (w 0x17a413e86cf0e96 0x1acc095444d88b6 0x113413e86af0e96 0x4ae22d85bd0bd2)) (q (w 0x1ef44b183891455 0x1cbc2ab81710c1a 0x165c5e989570dd6 0x27cc22d812b105a) (w 0x207417d81111036 0x15dc047882b103e 0x2402088c10b1032 0xf2c05f412b92fe))) (q (q (w 0x240405fc10b1032 0xbee1e2843884fb 0x20544b18aeb1569 0xef41e2819d15a2) (w 0x206441184390876 0xeb20cec81b0216 0x1bb437789a9122e 0x27cc0ce444d8a2a)) (q (w 0x23c0858819080e 0x44413e8901103e 0x136e203897e84fb 0x20b420384cb05d5) (w 0x16142c5859b0b2e 0x20ac40f80bf0a4a 0x20640888407011e 0x67205fc27d0216)))) (q (q (q (w 0xbae0858819080e 0x145c57787530ea9 0x1d1c3a286f3122e 0x165c41685e90c3e) (w 0xbac29285850b1a 0x101c13e80bf13e6 0x23c415881f0222 0xe6205fc10b1032)) (q (w 0x2e8a088c60d0b8e 0x1084209427d8806 0xf2c4bf843d00b6 0xbae0858819017e) (w 0x88c231810f1541 0x102401583bb13c2 0x25fc21e83ed0802 0x8ec1e5882301f6))) (q (q (w 0xf2c5e7855505d6 0x42c40c80bf0426 0x17ac20a867081f7 0x16c35c86070826) (w 0x153c21e83c10aae 0x12241de83dd003e 0x137c3708995090e 0x2f4c397853907ea)) (q (w 0xfdc57842eb88b6 0x1bac28b851505d6 0x206440b882117a6 0xbae40e845b0216) (w 0x676109881b033a 0xac5688ad50445 0x15542a7843d0476 0x50c06e80d687bb))))) (q (q (q (q (w 0x1ef454b81930eee 0x1aa43348917102a 0xbfc17e837b0712 0x88c37b86ef08ce) (w 0xac28b83bb13c2 0xf7411d856100de 0x208c2aa854f087a 0x2b0217ec10b1032)) (q (w 0x187c311858d02e2 0x115c30387311352 0x20b44fa85e90aae 0x1c6c17e83c51342) (w 0x208c0ce84010812 0x206c175810b1032 0x207c07d89f30426 0x23e05f808f1056))) (q (q (w 0x209207dc9230a2d 0x23c41381718b6a 0xa7431e408f817e 0x281c30340bf8532) (w 0x11342e085c50c3e 0x3e40ca419d8bd2 0xbf622d8bd285d7 0x29621eec3f50875)) (q (w 0x102c21d43f78842 0x115e21185d0889b 0x10e2265c55f12fe 0xebc57945a78806) (w 0x17ae5188a588bb7 0x81a2f8c9130ded 0x115c4fa42078846 0x81e1038a6088af)))) (q (q (q (w 0x65440e815716f1 0x10e403784070326 0x10845344601887a 0x1b3c4b983a88c87) (w 0x10fa1d4c5170dd6 0x34458d43cf879e 0x24d2340c3cb0932 0x1c92358c54f07da)) (q (w 0xcdc30c46bb8dae 0x2e9a35fc5670d7b 0x8dc11146c1878a 0x1b56211897e846f) (w 0x121a36ec45b0911 0x116c26f46e388b6 0x65433189bf0de3 0x1c0e40d87bd01da))) (q (q (w 0xbf4397873f0759 0x1c24414810b1032 0x1ef438181af102a 0x10e4037808b07ea) (w 0x1ddc40d881d087a 0x13c41f683e71056 0x198426384c9096a 0x206428f8503093a)) (q (w 0x78441688230216 0x17a44c743ad811e 0xf2c59389008ea7 0x127441584d90632) (w 0xf9c33084230eee 0x23c5df843b087a 0x17423eec10b1032 0x108c3ee871b17b2)))))))) (q (q (q (q (q (q (q (w 0x10f41f386610806 0x42c40c808f0876 0x3b422d89208fbb 0x2c9c36a88248fbf) (w 0x2f34413871b0b6a 0x12f425a882b0632 0x206404787df1036 0x1bc24e88230216)) (q (w 0x1b563bb881d0fba 0x20442f4845b0f75 0x207438187dd8712 0x1ddc415849d105a) (w 0x131c25a881b0992 0xfd421e806f09e2 0x198428f83e70872 0x42c40c808f0a06))) (q (q (w 0x1f743de47039046 0x1ddc40d8703035a 0x131c26484b51056 0x20b4411851f093a) (w 0x207428183ad0eaa 0x1232381c08f09e2 0x116c3aac4df1382 0xf0c40d80ed0fbb)) (q (w 0x10ec21e83f5077a 0x23c330810b1032 0x11b424a480b8eee 0xf0c4e580090052) (w 0x137c5dc848c892b 0x198c33289bf132a 0x206c076845b032a 0x20640478bbf092a)))) (q (q (q (w 0x1bc3de881d0216 0x77c3de87771016 0x1c0c0d1851d039e 0x140c2788661103a) (w 0x1c6a1d6c3ad011e 0x84a28ec43b0806 0xebc49a84390806 0xf2c53089008e07)) (q (w 0x42c40c808f097a 0xe74368480b9046 0x202c40d845b0dc6 0xebc38a8425077a) (w 0x2efc28f849d0a1a 0x20740858819011e 0x1c0a1cec3ad0f36 0x42c40c89010796))) (q (q (w 0x66455047039046 0x155422a80ad1546 0x81c1098b950bae 0x10f421c84030846) (w 0x20942cc8b3e8333 0x1c0c0cc83cb1016 0x12ec25a882b0bd2 0x42c40c808f097a)) (q (w 0xe74416881d1046 0x1b545674199893a 0x131c2688a4b0a3a 0xa542c6882b0bae) (w 0x188c1cb86250bd2 0x205434f873f13ba 0x206c22d8aff17a6 0x2064047849d0332))))) (q (q (q (q (w 0x20b440e88230216 0xe740d183ad0f36 0x1434210812a8333 0x20640478bbf075a) (w 0x25fc5e0412b8216 0x29845ec810b1032 0xebc4bf812b0ba2 0xeb42868421084a)) (q (w 0x42c40c8823177e 0x25dc1a2412b811e 0x20ac5e18a6a840f 0x1094414871b0e76) (w 0x10841d78ad30872 0x208c5df81990a1a 0x116c57f810b1032 0x1e6c416881d073a))) (q (q (w 0xeb4047812b1036 0x20ac14a8b508a3b 0x205428e8bb30bae 0x206c569845b15fe) (w 0xebc21284210256 0xe740d181990a1a 0x20640478bbf103a 0xeb43cd88230216)) (q (w 0x2dcc21c412b905a 0xe7633083e70333 0x23c1ce84ed011d 0xe76095810b1032) (w 0xfb41f38a7b13e9 0x23c1ce84ed0cc2 0xe76095810b1032 0x206429282570e35)))) (q (q (q (w 0x6621d6c12b0216 0x13b433083ad078a 0x23c095810b1032 0x209c0e981708333) (w 0xf0c21c8407075b 0x13b4330810b1032 0x208c581451d811e 0x1aa448b8aa68dab)) (q (w 0x1d243a281d903aa 0x162c056861f121e 0x8fc29285d90b1a 0x10e421d83c507d2) (w 0x17a40d18407158e 0x206c36a882b075a 0x13b433081990a3a 0x23c095839d0a3e))) (q (q (w 0x4ae416810b1032 0x265424481131695 0x116c1fa84df0dc2 0xf9c40d87770872) (w 0x20644c284bb099e 0x23c09588230216 0x2732089c81d093a 0x6661d783e71462)) (q (w 0xf145a486010f79 0x1b9c33486471202 0x42c40c8b0909c2 0x206c38d845b0346) (w 0x261428f881d0a26 0x208c08985050f36 0x4ac047810b1032 0x17443138612873b)))))) (q (q (q (q (q (w 0x44c4c283ad8ad2 0xe74095808f1046 0x76424a881a8a3b 0x2b413982c111fa) (w 0x175c292843d0b0e 0x165c2b0856d07d2 0x261428f881d12ae 0x208c0958bbf0226)) (q (w 0x42c40c839d011e 0x5c2089c51d1056 0x44c41389cd078a 0x42c40c89850a02) (w 0x13bc047812b1046 0x185a047c08f0256 0x12041dd410b8bf6 0x147c26689848227))) (q (q (w 0x5c60758a8a8257 0x7661dd84250ba1 0x1bb21cec2c71375 0x138224ac5170c7e) (w 0x3440fc451d829a 0x16dc41a402f805e 0xd5c41746019086 0x1b560b087e28cc3)) (q (w 0x1de2381c319108d 0x25a45da4715820e 0x269425887148e77 0x212238ac511108e) (w 0xf3421e47bd86c6 0x1b560b186d49017 0x20e2409c96f1769 0x17a4423481d880e)))) (q (q (q (w 0x53c0a9863a9043 0xc541af83949047 0xe5416b8622904b 0x55431c42d786be) (w 0x13fc1dd482782a2 0xc4c1ca44ff8a06 0x100c488431386a2 0x4400787e29053)) (q (w 0x1ef43ce482d907e 0x27c23dec5030a02 0x21041f38553050e 0x16cc42288110b72) (w 0xa4440848fd87da 0xac1448236921f 0x210448785528057 0xfb447e8835087a))) (q (q (w 0xa2c2ec423787ce 0x20d41f383ed087a 0x20442d8884511fa 0xa442aa4237846e) (w 0x16dc41a8811087a 0x84c42185b51082 0x20b6005882c8513 0x161c47ec2831021)) (q (w 0x17442eb855f0a4a 0x1efc0458756921f 0x1bac28b81b1038e 0x269c41a843d05fa) (w 0x2e9441d8779106e 0x243c2cc84c71762 0xbf6144849d107e 0x8dc41f859914b1))))) (q (q (q (q (w 0xfd426f490f8512 0x177c29085851227 0x364091492188b6 0x39c5a1831b006a) (w 0x126c0b582c90cda 0x115422f845905a2 0x19440fb85df0bc2 0x1c2c38686ab0d06)) (q (w 0x12fc20a8779161e 0x1f84419883f096a 0x187c137849d107a 0x20c201ac5e90c46) (w 0x113c1ab8757057e 0x1164168816b0592 0x7dc2ef85e108be 0x2c3c38586ab0d06))) (q (q (w 0xd441d85150836 0x248441b861f0c46 0x25cc3a589a90de6 0x1cc439b86570c8e) (w 0x17a430387390e5e 0x15dc24e883d1066 0x17442ab85bd0512 0x243c53085390bae)) (q (w 0x8dc41f82fd108e 0x108447e8588806b 0x175c01a88490bd6 0xd6144883f121e) (w 0x2ed206cc5b91069 0xe0c3df882f0366 0x20c43ab81238716 0x175c14a82af0562)))) (q (q (q (w 0x1984418416b9022 0x1634310837d0706 0x1cc435489a902d6 0x12742f486070e72) (w 0x154a0b5c5571022 0x157c168c5d9050e 0x21240b582d085fb 0x204417e88471342)) (q (w 0x29ec41a85b91082 0x8dc41f80351072 0x169c41a40358512 0xd44228a590b66) (w 0xd641f82370512 0x20420b5c35713f9 0x29f448642898716 0x24421f42d188b6))) (q (q (w 0x1efc1bf883085fb 0x19460da81cb0637 0x211c3bc8a991061 0x1a0e292827c8cc3) (w 0x10942c4828f0875 0x8dc52c88110806 0xa243df470b907e 0x8dc41f8a588e1b)) (q (w 0x23f41da8a5491fb 0x2952487c237107e 0x2cbc26a492188fe 0x20fc487847f1342) (w 0xf2c2d78845046e 0x1c2c42185b51082 0x1ef450d490f806a 0x69c0c988311206))))))) (q (q (q (w 0x1d5c14a82af028e 0x24442eb879d00de 0x2c7c26a85030876 0x10942108a5b0f7e) (w 0x8dc41f847f0776 0xf2c2d788451022 0x1c2c42185b51082 0x8de4878839006a)) (q (w 0x131a26ac37f0f7d 0x166458f470b973e 0x21142dc88410f7b 0x20d42db88430b66) (w 0x111c5db490f846e 0xac41c587570f7e 0x2e943bc88370bb2 0x1c2c41d890f1762))) (q (q (w 0xef424e883f0abe 0x21042db8843006a 0x20442d988450b72 0x48a487c237106a) (w 0x72c28d86f70d52 0xac44188757088e 0x1542091c295055e 0xd5c3a9492f843a)) (w 0x126f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(19,569517707961641409315949715604),(21,100067437764751),(23,116009685147786),(26,119310300659766),(71,174),(73,1342130966025822218),(95,123616834470152191827386402),(98,111838108835818465202454612),(99,534854176828936409132123234440),(108,113261912318006),(114,139101711220815),(125,207264452116512),(133,1139547609419415733),(134,76473745650164372365574357),(136,931027628072796158036596424736),(137,134705476894920),(145,4888511378155776891967775806447670),(149,1139547610225057952),(181,1711436585998229563),(184,16926990841650492131713038),(193,12684796050),(198,1819510327235371014),(204,9335137988668561154249),(206,563016481458888792),(207,2150183031385254387290908018622474),(232,1121523315976626377),(233,1135039612953878729),(236,1085495068847669448),(251,194620672491619),(252,91819019944070),(253,94018043199622),(254,98416089710726),(255,124804368777350),(257,14905419600110310195234),(258,95117554827398),(259,1562782060006162458),(265,1917155),(269,1324114368224616454),(271,1044962122311065775),(273,819750800968704134),(274,1035927981128999046),(282,127008761258150),(283,119310904639542),(287,132506990485703),(289,136905573990569),(294,13282160193960348811304),(299,9298240006267967594703),(300,837765199746654346),(301,1053937981860438154),(302,1053944578930204810),(318,1085496717980852429),(324,12215115830),(336,277328793864097631546246447120),(356,11289668611578937106450),(357,102266796671155),(360,27506309415035391927640086),(361,112443752373287389384835154),(363,14020966716623857033248),(371,209463475372064),(372,138554908508349),(373,10551929453568162258958),(381,127007486197961),(382,932356186829086859),(384,11806353092076122865689),(393,11806208973589042167833),(397,100059853537310),(402,1135044010866147544),(403,1121523865061089449),(420,12618009843415447429145),(421,846849518089030855946956030024),(435,118761685901447),(456,103370795438872269179502607),(462,2213875031462281166870),(468,17614339990117581717137505338345668640),(469,76473450479734596329636041),(470,1139547611097399497),(480,12027736546106405347334),(487,1040445326933213319),(494,13892698187),(507,125358889853128),(509,3579064714901120614422),(510,12175328519692063703115),(511,12175328513094859710474),(538,981903480452702406),(550,129206508961931),(555,1135039612953886923),(560,12470404365078758055954),(586,4612231007314519752736),(602,1026944424662982860),(611,1121521666642092236),(612,1026944424662892697),(613,9187564043225576104141),(618,106115086336030),(621,1058472920723677391),(634,75264524642054431891218464),(639,125359426699421),(647,1135030265561317532),(649,981903480452669641),(654,1558295504352665629),(657,118211795427475),(658,1884387),(659,3579064710499651502097),(684,20106703344301110340738612848971055138),(686,13724936103172250435636),(689,113813010866315),(696,76171366621309774797111496),(697,1117020816129196200),(698,1117024664621220008),(714,13429734148749316948012),(723,129206509478086),(724,1080994218401956012),(725,1135039612953886948),(726,1135039063399170220),(733,1819515829223211086),(742,129207784562827),(749,1058472370632253645),(757,9335137998015148269772),(760,1589806406348177440),(763,8892371093803075444872),(767,136355885252788),(768,128656686366774),(792,14351864145614343323654),(793,113809588076679),(794,14499438098204019736582),(795,14315123789751604543522),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,229256563990588),(800,4612231002365173891101),(801,125358487199944),(802,3514655),(803,3547451),(804,4612172457220426514492),(807,3481873),(808,819708462119526417),(810,3514649),(811,3547417),(813,3416349),(814,3514653),(815,3547421),(816,6490985149463174725240367836741664),(819,1121530462063755417),(820,3547423),(821,14499591230488700059682),(822,14647165183078376472610),(823,14794739135668052885538),(824,14499591248083033849922),(825,1783487032204247118),(826,1067455377946534026),(827,3186983),(829,262473513392650549699564290058),(831,3350827),(832,1040450275608486035),(833,1085496718249287885),(835,170980568399904),(837,3449143),(839,3547447),(840,11548112178695171801122),(841,1445688469694636058),(842,3416379),(845,3121467),(846,711649014735487006),(852,3547457),(853,3187043),(854,2028448957264014187361744988487686),(855,1765472633694765134),(856,74962256293719262833090758),(857,3219811),(858,14942313105852063088706),(859,15052993570294320398402),(861,3039575),(862,1121523865060974745),(863,1121523315305160857),(864,1121523315976560841),(866,1040450275608043655),(868,3187027),(869,3579064702804949336093),(871,3383639),(873,188572754444320),(874,6715331001493094449206),(875,3514711),(877,3318105),(878,1540281106246066198),(879,2842911),(881,1540281106246066246),(882,3514715),(884,1035908187906162790),(888,190221619224650),(889,3514721),(890,3252579),(892,1040450275608019079),(893,1080944184179867760),(894,702641815480746012),(897,9150404751430072582169),(899,1116972981198831736),(900,132506721984657),(901,75264524660127665212891353),(902,12214255646),(904,1044962121573015718),(905,1053922586415644778),(906,74960116147105199498666038),(907,123709488177312),(908,1292566082363998234),(909,16108044462),(910,11585118278274758623261),(911,3121523),(912,3416435),(913,3449203),(918,11806208973589243494429),(921,3579028655864109285398),(922,3039547),(925,37782510891631169639940128),(926,16174915760),(928,1715907196183052320),(929,1950094376806252576),(933,3383667),(937,37783396371375504784556064),(938,3357699279667662995478),(972,1562766664964194318),(989,36574286084332234618626073),(990,1121528814138876109),(1006,409875399813152790),(1007,27506309415020548453507086),(1009,819735405792378934),(1011,837749804301860922),(1013,864771402066083904),(1015,927821796849270862),(1017,963869287847886934),(1019,981864992377716826),(1020,1008886590141939808),(1021,7822338331537795268742),(1023,86441553801710807428620317),(1025,981903480452710598),(1027,132506721919145),(1029,118211392684167),(1031,1134987379708313724),(1033,37782916652444048060448800),(1038,8670902071378999722038),(1040,1116992771535577142),(1041,123615100291544634567647238),(1042,11806479223652350337056),(1043,122407096840658888262115334),(1044,1058459725644292241),(1046,8412535051711327567926),(1150,119310703312950),(1151,15436726385),(1152,16108011694),(1153,3383583),(1154,2629919),(1155,1445673074652561430),(1156,9150621011629736509529),(1157,11437373169657520209951),(1158,10551947470165694996502),(1159,136903761772598),(1160,113813010899089),(1161,190229135450194),(1162,1292568830941724704),(1163,3449209),(1164,3088705),(1165,36574286156377732283760672),(1166,8264979067335235330075),(1167,1026940026482163865),(1168,1026944424797216968),(1169,3088737),(1170,36574286124865180886564896),(1171,12986944725439260139551),(1172,8486484160886587252763),(1173,3579028655864109285390),(1174,3088695),(1175,1044962122311000233),(1176,3383611),(1177,8855148803293056737310),(1178,74962256293719262832951494),(1179,37783396371375504717447200),(1181,86441553801713007995387935),(1182,708131022280062442320593084447),(1183,8855139778499468304443),(1185,16108011627),(1186,10551947470165694996494),(1187,1008885485730537503),(1188,11437526296992653131814),(1189,11806479192865622130736),(1190,10551974489564368805902),(1191,2629947),(1192,1445688469694595114),(1193,309514328670813196232205615135),(1194,864759304619245632),(1195,139104396075240),(1196,1121523864993988761),(1197,1139543212648317130),(1198,19647258394216945615552526),(1199,123708548317337),(1200,3121505),(1201,1581086),(1202,7969898772231695442056),(1203,2892097),(1204,176478126473248),(1205,1031448022679232632),(1206,157786428801056),(1207,176480005750844),(1208,4612208471722317709344),(1209,3383643),(1210,190771777634336),(1211,2842939),(1212,2580767),(1213,3121499),(1214,16617053857906804222948496783695994914),(1215,127008023109834),(1216,1139536065151533256),(1217,1139536065151107225),(1218,139103523578056),(1219,3579064702805016444960),(1220,9335065931070697578586),(1221,3383607),(1222,36574286156372784414244886),(1224,2629943),(1225,2810167),(1226,3449175),(1227,2810143),(1228,26599578080272879938953242),(1229,3088727),(1230,2547999),(1231,9150548936445525671993),(1232,139103523528904),(1233,1396148323769171990),(1234,9150593984536427307062),(1236,3416445),(1237,9150593972441799458873),(1238,14315123807345938333762),(1239,16980418748),(1240,113260301787166),(1241,131955221053470),(1242,113262583488576),(1243,131955221332032),(1244,1418664672638681126),(1245,18136064257745605194104854),(1246,1414163272303042586),(1247,3416411),(1248,2842967),(1249,9187528005075795230806),(1250,139104395829424),(1251,10551785325735635533849),(1252,136905573990457),(1254,1053962173465329862),(1256,131957100101662),(1257,126457662914590),(1258,1035947767908458579),(1259,128656686170142),(1260,1134992872366907451),(1261,8486340029205837258813),(1263,19647110820264355939139598),(1265,126458200178774),(1267,262466865186225991416331452422),(1268,16174620839),(1269,16108044391),(1270,8486340030308973068315),(1271,16711983288),(1272,132505715417264),(1275,127007485706375),(1276,3039553),(1277,1116998273120780461),(1278,208915598876732),(1279,4612208471722317774880),(1280,27506272395444807218184214),(1281,3039543),(1282,1012672734756945604285477224482),(1284,1855518784631537696),(1285,1445688469694595098),(1286,19647258443769737266855962),(1287,1135044010866049236),(1288,2028404384168011861222355525255174),(1289,1693481561117065272),(1290,1135043456143368222),(1291,16175169585),(1292,977373487780929670),(1294,9150639008432972570679),(1295,1666400589724663858),(1296,36573843362457421347078166),(1297,1396148323836420118),(1298,1445687919737495574),(1299,1116976274834137143),(1300,1445688469694529562),(1302,6863008486290155315225),(1303,1414162722278686746),(1304,1139543212648243401),(1305,1058466322848465038),(1306,11806461178466844147744),(1307,1139543212648317098),(1308,203426093613106),(1309,7084261359569871495198),(1310,1666385743700254775),(1311,68916704763853643288092819),(1312,132506990731465),(1314,16175136817),(1315,1135020363916157006),(1316,1058466323049865370),(1318,9150449786876590481433),(1319,127007486189710),(1320,157786026164250),(1321,1013428127551529110),(1323,7084252354570109820987),(1324,125358889861320),(1325,113813010899103),(1326,118211393175753),(1327,118211594494102),(1328,9150670557827942875336),(1329,968389382498336903),(1330,29319698112917294823981078),(1331,1026940026280837319),(1333,9298280537015480680660),(1334,125359426855112),(1335,13872496542762007986201),(1336,75264635363109006095352008),(1337,226507784814652),(1339,12987016787981636993041),(1340,8412683683694915035271),(1341,129207314800838),(1343,157786428866592),(1344,120410617782426),(1345,10551929440923711389721),(1346,3357640720225304567830),(1347,309504657042854804172140847118),(1348,1121520016703504534),(1349,16926990841650492131688462),(1350,11806479192865420607517),(1351,136905372786864),(1352,29319698144468883111936022),(1353,16174096433),(1354,13873036977466138624049),(1355,931027632500050764523907579929),(1357,10551803340134145040406),(1358,564565645462391544464620978314),(1359,5756068777307792465944),(1360,1040449725517127830),(1362,190773052850258),(1364,1139539913509396685),(1365,1139539913509298381),(1366,1544765462205054998),(1367,1292563883072307222),(1368,16926990841650492131721238),(1369,12986944725439193096224),(1371,1139543212648112327),(1372,1085497268072374471),(1373,139103523373213),(1374,37782916796561984915439641),(1375,1139536065151377561),(1377,118761685926023),(1378,13893189703),(1379,13893189767),(1380,75264524642054431891226656),(1381,1950088878576943126),(1382,8486475169637500305608),(1385,1035945575932575944),(1387,616567892894588977933727752392),(1388,10551929453568162258970),(1391,1121523315976634537),(1393,8560329705974331457736),(1394,1040455772629418119),(1395,1121530463808970968),(1396,1414224295265525810),(1397,125359024046237),(1403,1135039063265132746),(1404,1558295503815794719),(1405,1035947225669820618),(1406,1040451375187288265),(1409,9298280541963283005641),(1413,8707921672962785788108),(1414,1697892797673570336),(1417,15101239456),(1418,132506990280809),(1421,1040450275608510671),(1422,173181470933052),(1423,136905372827879),(1424,10551893412126692425745),(1425,37782916629910654881579022),(1426,36573843362462369216593952),(1427,72846488039968136470396960),(1428,98967724851368),(1429,86441553801698162977775641),(1430,1544767111539646486),(1434,4612208486017445355549),(1435,1139547611097555175),(1436,226507784880188),(1437,70730646931632093518201032),(1438,14610325769466728251436),(1441,114860719424487787185266717),(1442,1711436585461317681),(1446,103370795438902506085302294),(1447,17833722122367609568706582),(1448,4612230989719649124381),(1449,11806479192865622130720),(1450,76171182131347190535807180),(1453,1139544862318100653),(1454,1085494518957662409),(1455,76473450479738995181469900),(1456,2271899778577775247328590166507564),(1457,2271899778577775247328590166507581),(1458,10551893412126692392977),(1459,1085496717980950733),(1460,2271889873848535090615370251567138),(1461,1666395640714379335),(1466,931024605758134528723592339478),(1467,194072191795260),(1469,4612172460518827065376),(1470,269902967976462551764787347462),(1471,1878069771875745852),(1473,8560329705972183711912),(1474,75264524642109967228846280),(1475,1121523315238314134),(1476,940931153109909574208018931744),(1477,1558295504352436253),(1478,3039579),(1480,136905573728345),(1483,129758144512205),(1485,1585320401054588999),(1487,132506923630797),(1490,1121521666105204940),(1492,3357640705381830467598),(1493,1040450275608289415),(1495,8560329705974532849870),(1496,1121521666105114777),(1497,9298280541963484430552),(1498,11806479192865622065184),(1501,9335174030111171870889),(1502,7084346957107501006992),(1506,37782510927659966658904096),(1511,1044962122311327951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211449cc5990bad 0x25062db88430b66 0x255c2a482830b0d 0x21044a081231092) (w 0x21142cc88110b72 0xd42db88430b66 0x127411b883511fa 0xa0c55c85868247)) (q (w 0x21042db8843006a 0x20442d988450b72 0x21142eb8237106a 0xd611b88350b66) (w 0x20bc0d78319126d 0xdf41c187bf1062 0x132442487790716 0x20ec01a85990b2e))) (q (q (w 0x204448788470246 0x16dc2d98843108a 0x127441f8237106a 0x48e04b843c806b) (w 0x8de27289c1090d 0x1322243c83f1059 0xda4243482d8a06 0x8ec11248fd86da)) (q (w 0x9e613c85d6844b 0x243e1958331090d 0xeea4a0c1470325 0x1e524c7c4f7078a) (w 0xb1c2f049a78382 0x29ac2b88a709397 0x177c50182f68ae3 0x184c30c85e70606)))) (q (q (q (w 0x124c0178498939f 0x155c10a8a2093bb 0xe5a4f0c54f0aaa 0x33c0fe49e59452) (w 0x7f65408a58819f 0x262c4f9c2c705e5 0xd540df839693eb 0x298c23c8498940f)) (q (w 0x297c0fe4479879a 0x26e41a14a1b892e 0x19d42c249b9858e 0xf2c2aa46758b16) (w 0x28a6203858a9443 0x142a515c4550bc9 0x11b2521c62f084a 0x11e653184790012))) (q (q (w 0x238a525c2c70bc5 0x2f3c46b4a5593de 0x10f252fc5310a66 0x174446f4a638796) (w 0x29ae299853514d3 0xfa424c4a719436 0x18ac1744a7587da 0x125c1e381fc85d3)) (q (w 0x157c2a841fd8936 0x29f61e289848c57 0x147a54cc3e907b1 0x15a42e84aa38992) (w 0x161c211858a954f 0x2ae607c8488956b 0x21b43e181b50eb5 0x1f1c0a287a49583))))) (q (q (q (q (w 0x5143d94acf909e 0x161a568c85f0fae 0x251c5604ad58b36 0x2a2a56dc1a3016e) (w 0x2c3f34add81f2 0x2b860088859001e 0x1f44005800f0d39 0x1faa576c7d10022)) (q (w 0x21c4005800f0022 0x3ee07d860a95df 0x17fa1eac23507a9 0xe409c45ff8902) (w 0x93c2cf85868073 0x1ed4258877295e3 0x2bd62cb85d295e7 0x16a2369c6d30db9))) (q (q (w 0xec428645a9884a 0x16a43174aff875e 0x125c56181168b53 0x21403f869c9603) (w 0xaac1538aec960b 0x2c261278ad4960f 0x1a72587c23d0ba5 0x4e2588c081010e)) (q (w 0x157c2e94b17807a 0x17ec1b2862e9633 0x1f4c2da87d486cb 0x142c23f8ae7165f) (w 0x5de0bb851109ba 0x1e540bb89850f99 0x15a44d08abb0f96 0x10942fd87d10bb2)))) (q (q (q (w 0x145a0bbc3650b2e 0x1f0c0e4850b8be2 0x2ec4181832d0eea 0x1f443098615093a) (w 0x13343094b318bf6 0x173c59887cd130a 0xd942128177052a 0x201a0bbc7d10bf6)) (q (w 0x189c2e848078ad6 0x189e2b588070c2a 0x2bb2599c3790f85 0x5de0bb86278c4e) (w 0x8e42a885b50fa5 0x2eec30c87d50426 0x17e41214b3f8ad6 0x2d1e2fd86129683))) (q (q (w 0x28361aa814d1419 0x268455d87cb0f2a 0x1efc4c287cd0392 0xcbc19087c30eea) (w 0x15a43e88303065a 0x2d2e2cb862e9693 0x17ec5a38b490c2d 0x5dc3e08b3f15da)) (q (w 0x2d1e3e88984967f 0xdac3e18a170d95 0x1e541dd85a30c5e 0x2d1c3e68abb08fe) (w 0x15ac2b4860f15da 0x12740bb87c10fa2 0xa545984177967e 0x168c26387cd0bb2)))))) (q (q (q (q (q (w 0x2cfc31385d10fa2 0x26a4368417782ee 0x200c00483d68c4f 0x159c2a843d788da) (w 0x1eee25487ba88db 0x10ea17fc2ff0931 0x12a43bd4a17880e 0x12a43bc4b3190c2)) (q (w 0x12a43c34b3f908e 0x12944684b478946 0x1e0a5a3cb470f22 0x2d1c45988a70962) (w 0x1e042528890968f 0x1b7435d85e49693 0x104c21d4b5788b6 0x15ac2ec4b59875e))) (q (q (w 0x271e0d289c696db 0x1f3233fc67f0d85 0x251e4a387510396 0x121a5b7c3cb0b4d) (w 0x147a5b8c2b30572 0xd428f4b73896a 0x2e0606f814096f3 0x20425c7c3c514f5)) (q (w 0xcbc5c04b9386fa 0x12ec4904b959762 0x3fc08187e29243 0xfb41f8814081ff) (w 0x12041744b998ae6 0x2e4e1bd8b9285d3 0x2b02191c323121d 0x22c588490f928e)))) (q (q (q (w 0x3fe08280fe928f 0x2caa082c3b31605 0xee40864ac1834a 0x67e1d1819e821b) (w 0x2e521dcc18915b5 0x14ac2ac4adb8422 0x2c0e26085128ab3 0x1ea1d5c3af0755)) (q (w 0x2b8203dc0050c9a 0xac42ec464d90b2 0x2c461b189fe95c3 0xce019854d0449) (w 0x89645184470ee1 0x15363a784470f49 0x14c41db85351615 0x14cc29a85d29617))) (q (q (w 0xef41fa82369657 0x8d42ba42378876 0x25ec4fe45758aa2 0x161402e8258972b) (w 0xd744fe42598b0e 0x161c55a85ac973b 0x3c00887069743 0x1552383c8e30016)) (q (w 0x1b7445343d587aa 0x17a445a4ba3916e 0x5ce0668172974f 0x188a5d6c0cd022d) (w 0x177a4bdcb8b12f6 0x17fc5ad4bb788b6 0x2ee628184b48bff 0x2c007801103fd))))) (q (q (q (q (w 0x440fc4bbf8a62 0x2f0e2f488f89783 0xf3a5e3cb3f106d 0xf9c52c43cf812a) (w 0x1b7224dc4970936 0x11fc30b4bc98952 0x1c842f04bcb8bf2 0x1c7e38f89fc979b)) (q (w 0x1c4a5e8c40715a5 0x236c008800f0016 0x4400581fa97a7 0x3c00587ee97ab) (w 0x174a5ebc8990022 0x2db2314c6150c52 0x27141dd4bd98576 0x2f2c1dd4bdb8bf2))) (q (q (w 0x15a45ed862f0b46 0x29563018a550bb2 0x2f2e31785cf0c29 0x29525edc1450f51) (w 0xad45944bcb9796 0x2f641be8bcb0bf6 0xdf45944a5594aa 0x29541b5836f1653)) (q (w 0x2f6639186649797 0x2f6a5eecbb10c35 0x15ac3144bdb82ae 0xaee52a8bcb0576) (w 0xccc19685a51651 0xcb459446298576 0x2d6a196c2bb0666 0xad415d85d30c22)))) (q (q (q (w 0xad6314832d06de 0xaee07c80eb0f05 0x3c008800b0ff1 0x5340ab8794865b) (w 0xcce0a3879e829b 0x1dec3e080ed10a1 0x1de4076883686df 0x6c43b246298576)) (q (w 0x3c0094a55835a 0xcb6464832c9653 0x3c008800b0dd1 0x3e417b4b5b91ae) (w 0x2f7e0a289c69797 0x2f8618581af0729 0xd041a1804f0125 0xcbc190811697c7))) (q (q (w 0x233a003c00d000e 0x2f9646681178b5e 0x9325f3c6df1715 0x116c525424d87ca) (w 0x292e2f38b9087cb 0x2e4629b85330c25 0x257a4bdc36312f5 0x81c2714be983aa)) (q (w 0x16563878594840f 0x162a387c35f1409 0x12bc5594a05881a 0x2b961108ae49567) (w 0x745f182010435 0x262c51182c713e6 0x7410d4beb9262 0xc3c183863c97db))))))) (q (q (q (q (q (q (w 0x2fc61fa8af897df 0x272a5f9c063030d 0x21c4fb4bf5974e 0x2fde204802e93ef) (w 0x18c25fcc4090875 0x24e44584bfb82a6 0x12745d889270b92 0xe5c4cf82950c2e)) (q (w 0x1bcc45581b712a6 0x1a7c5f087830d32 0x21a41ab83411262 0x27f44594939906e) (w 0x2ffe268861697fb 0x2cf2236c21d08d9 0x179c3114b3d8cda 0xc0c39f89391803))) (q (q (w 0xb1c1a089531262 0x91c4348357106e 0xcbc5ff4939915e 0x13441214c0397fa) (w 0x2f843c1873f17fa 0xb1c1a089310d3e 0x2ff641b886906ae 0x1cfc5fe8c030fe5)) (q (w 0x24c434f8be10f06 0x21a41ab82c70682 0x24c439f8c01106e 0x24e445382c70682) (w 0x1f244348357106e 0x24e6457824f048e 0x14e445889c30bb1 0x2e9c2bc862097fb)))) (q (q (q (w 0xd5c30e88b317ea 0x15425d3c83710d2 0x22b44e18bfd0502 0x1cfc5d385af0b6a) (w 0xd0434b89310e46 0x24e42bb8213058e 0x21a41ab8837048e 0x2be4452428190a2)) (q (w 0x1b9449cc3f5080e 0x22940ab83430d32 0x14944f1858b080e 0x1c024f1c2c706ae) (w 0x2fd400e81f71046 0x1d2c4a48a230686 0x1fc443f898b1262 0x2e9e16383570c3a))) (q (q (w 0x2e9c5fac73f13f9 0x21a41ab88b3133e 0x6dc56448b3906e 0x1c2c5d94ba786ae) (w 0x22ac2af8ba7114e 0x2faa5d3c8af0c3a 0x13c31c86790cfa 0xd041a1801d01e2)) (q (w 0x262c49882f31446 0x2d144a54beb858e 0x22c45f5869f0e7e 0xd5c3f8887f174e) (w 0x252e45789e30a72 0x2d162cc84050b11 0x22942908a2b09d1 0x24e40a181570b16))))) (q (q (q (q (w 0x24c44b9874b0686 0x249c52586209273 0x1cfc1cb85c90b86 0x224449c869f0dd6) (w 0x6dc56488b10b66 0x2924452493986ae 0x178c0a1815708aa 0x2ce4498874b0686)) (q (w 0x270c2f385b31122 0x229c26886190c2e 0xc0c18587831272 0x278c29c88b31296) (w 0xb1c457886906ae 0x2442459c7c9106e 0x1d840e9851f07ee 0x68c0db81b3114e))) (q (q (w 0x20b428f49399156 0x22b24a5c7a7105b 0x17bc23049e38b6a 0x208c2f085e50d9a) (w 0x3c407a857d02ae 0x1d2c51183410686 0xe5434f898b1262 0x17622f7c2c706ae)) (q (w 0x267c4e18551050e 0x22c444889390bde 0x1fc443f85af0b6e 0x84c41b88690c3a) (w 0x22cc4f185390aee 0xa063e488510502 0x6dc0d4894b114d 0x6bc3c188ab0346)))) (q (q (q (w 0xdf41c582808bdf 0x1b3622885188503 0x1ab2459c0f50c61 0x11dc05d801707c2) (w 0x1464311841d008e 0x5e40c981910a2e 0x1914379873f02f6 0xd0c34c89310cba)) (q (w 0x176205dc35d028a 0xf405a41798ada 0x11de239855c883b 0x21422aec70103ed) (w 0x2f7a49cc837058e 0x1ab238cc1450e32 0x134356c471082e 0x145c28c80f101ea))) (q (q (w 0x24344a28af909c2 0x1a6432286e50de6 0xf6c45381570686 0x13ec55d8505114a) (w 0x1fc445588a910fe 0x514505494b8f92 0x3d40238630933f 0x51454d819301e2)) (q (w 0x19140bd826b0c6e 0xc141a186990cba 0x21fc1cb83950612 0x21a441b87f11152) (w 0x15a42ec4047828a 0x1e9c4cf804684d7 0x11e3e488371296 0x3c407a804b0d59)))))) (q (q (q (q (q (w 0x2be427085170a32 0x1bcc0c88193068e 0x1a9c481893112e6 0x2be232ec1570d3e) (w 0x134356c34712ee 0x3c407a86310096 0x252e0ab81910326 0x138428b84590965)) (q (w 0x198c48189bf0dd6 0x18dc10186db1296 0x22a443f830d0612 0xf6c08d88370fe2) (w 0x1072259c86902ae 0x18dc14d876103b6 0x21fc0c9894b00de 0xa540ab87f11152))) (q (q (w 0xa6c1fc8452883b 0x80c05f86c70126 0x1ad435b86710cfa 0x14640298471082e) (w 0xd1c57c84e10a2e 0x240c34a89bf0dd6 0x12cc1cc841d0cc6 0xf6c45381570cba)) (q (w 0x13ec55d8505114a 0xd4c1aa83510f4e 0x22ac454887f008e 0x1f2443488370fe2) (w 0xd4c238897c808f 0x105c27082f10a2e 0x1bac5f083130732 0x197439989bf0d16)))) (q (q (q (w 0x2a1433186651206 0xf6c4538157121a 0x13ec55d8505114a 0x1fc445588a910fe) (w 0xd5438c42f18616 0x1e0c31482f10f4e 0x20dc4288939008e 0x1f244348281116a)) (q (w 0xe2c43487c90bde 0xeea023c81b06fa 0xa062eb89f1084a 0x2512178c5e71395) (w 0x53c5fd43138cd2 0x107607888b287f3 0x147a229c4af0a29 0x12ce2818471898e))) (q (q (w 0x7dc2f084770bc9 0x18f435584778e56 0x17b42f0465d8c6e 0x1aae37f820303ee) (w 0x175a23bc70108ed 0x18a43e446c78b2e 0xa0623f82808db7 0x1c6602383871035)) (q (w 0x1cae17282e10c5d 0x17623b0c03d0279 0xf9c2a947838ac2 0x20de2fd85a88fe3) (w 0x2e02453ca411575 0x27ac474431f863e 0x116c2f148b39286 0x1432c815e8bc7))))) (q (q (q (q (w 0x24e62f489fe82bf 0xe861d083a50919 0xc244a1c29b0731 0x25f6122813c9297) (w 0x267e07c8aaf15b1 0x2e2a2d0c5a10b11 0x16bc46049c388b6 0x16dc2d7889e9397)) (q (w 0x2b8c2dc88d69417 0x14c41d985331132 0x2abe2b385529457 0x185423f83ed09ad) (w 0x159c48043ed8c2e 0x1c0c3bc44d78ad6 0x29343be4703944e 0x3bc3ba4a27944e))) (q (q (w 0x1e32526c4850c52 0x2b8e3c08ac98b6e 0x185a59cc00f17a9 0x1ffa5d3c5fb065e) (w 0x1ae41e047ff94fe 0x2f561de86e294ff 0x1d5a5efc99705d5 0x16225f5c76f061a)) (q (w 0xd8c47c4bfb881a 0x51c4604bfd8f66 0xc0c30c4c018f66 0x30162af86189807) (w 0x229645280f91071 0x187c311841b16c5 0x2b2e56586d896c7 0x2ca600580111651)))) (q (q (q (w 0x3f2603c157105d 0xaf40bc40fd8ca6 0x5a40b287f882f3 0x1432c815c82d3) (w 0x70c0e5874e800b 0x114e221845282bb 0x194e18684a30c19 0x196623f84830271)) (q (w 0x302641a830d1141 0x1c1e243830d0e0d 0x3c00580110df9 0x2c00886fa9817) (w 0x116c2f24c0d801e 0x24c45fa4c0f858e 0x3046032827e97eb 0x18e2609c5970fad))) (q (q (w 0xc720acc15902b6 0x6ac3d0415b8d22 0x1a4624e8bd4863b 0x138260ac5a3163d) (w 0x62e22d86dd0316 0x1d3a139c2731671 0x16a260bc1ab036a 0x1d422d4c20d06d6)) (q (w 0x2a6a4d3cc17134e 0x14d412c4c178356 0x306e0d387aa9833 0x21da3ffc1ab0ffd) (w 0x1df260ec78f0392 0x1dd260fc1b70362 0x1fda610c1b70392 0x308e008800f0016)))))))) (q (q (q (q (q (q (q (w 0x30960d881ab0ee5 0x30943ba81bd0f29 0x303646f8c0c837b 0x2ca2611c8bb1845) (w 0x71c3ba4b298ece 0x6c43a641c7836a 0x19d20e3c1c70ea2 0x165c12c4675880e)) (q (w 0x218c0ab88c4984b 0x297c3588498984f 0x2fdc4bf4c298796 0x1ac449a8b1b15fa) (w 0x15d429c83cb14be 0x24d629c8c288aeb 0x12625fbc5330a9d 0x2c5e04c298796))) (q (q (w 0x108c4e64bc1801e 0x30ae1e5897f0bae 0x30b654d890d0f51 0x2bda605c7ad1815) (w 0x12944584af7880a 0x12944284c2f8f1e 0xbb45264c318ef6 0x17fe10685fe949b)) (q (w 0x2cf25b0c52d16c1 0x76c416452d8a5a 0x2ee0d580ba967b 0x2bda140cb2b0501) (w 0x9dc59c4af796ce 0x30d62dc88949867 0x136261bc2670681 0x1d3a26cc51f1626)))) (q (q (q (w 0x2a7c3ba4b13835a 0x1f5c0d287b2953f 0x2a7c0d28b129873 0x30ee1d0887e9627) (w 0x214642884a310a9 0x23fc47585b9113d 0x23d42da88ee91ff 0x22be4f188ae987b)) (q (w 0x228a4f1cc351195 0x16e43b44c358b72 0x306c3e64c3f80ea 0x22d24d3c9a70eca) (w 0x216a45ac8d30946 0x1ec260dc85d0b6a 0x22fa620c7af0b6a 0x1e3a621c8bd0b6a))) (q (q (w 0x6943d54c399872 0x2bce57987aa988b 0x288449a823b0ae9 0x5141a1423b979e) (w 0x226a49ac35d0aeb 0x30d4477489b8b6e 0x1e540dc8750986b 0x216a54fcb13153e)) (q (w 0x232a589c85f0b62 0x233a623c8cf0b62 0x312647b88b10946 0x1f2a625c85110c1) (w 0x29da626c14d17b6 0x16c44764c4f836a 0x30843e14c5191ee 0x7243bd4c53983e))))) (q (q (q (q (w 0x16c43744c559096 0xe1c4804c578df6 0xb9e173862298b3 0x2fca040c0810899) (w 0x11541fd444d83b6 0xc743e143fb89d2 0x1384239819e863b 0xec0074bf389c6)) (q (w 0x281612a8a0498b7 0x44262ec1db030d 0x1bdc37786a9122e 0x17242e28b248223) (w 0x1e52088c1110a36 0xc7618e81c3036e 0x171643381b70f8d 0x2c9643981b70fa5))) (q (q (w 0x286609d8a19026d 0x317e3f581b70d39 0x1ed2630c03d0161 0x16d443a4c6389f6) (w 0x1742b14c6590e6 0x1ba42da87128ac7 0x250e18b89428dd3 0x309451b82750bfd)) (q (w 0xedc2118a60984b 0x319e4e68439075e 0x23a634c35713fd 0x16e44274c6b870e) (w 0xfac09e4c6d90b6 0x226c474413d87ce 0x16d42dc889c87d7 0xe1c61243eb87d6)))) (q (q (q (w 0x72c0e4874c9137 0x31c60db8aee98df 0x5743d081c10eb5 0x70601e83d882bb) (w 0x31ce3e881b710e1 0x306263ac1af0f01 0x10f260cc531041e 0x14d42e84c7780b6)) (q (w 0x2fdc3584c798a66 0x27740ff8a208d63 0x1882340c3cb0d02 0x1cd44de47418e82) (w 0x277620184b48e6b 0x1b6a5fbc28f0b15 0x102c34046db949a 0x88a526c36712fe))) (q (q (w 0xfcc4f48287004a 0x962b085d90aa6 0x147a062c1f70189 0xd8c49c42238346) (w 0x31f62af8bae98f7 0x31fe46b838b1705 0x20c2640c8df0775 0x10842074a27944e)) (q (w 0x282c2d988f0881f 0xb401484989907 0x6cc0d4874e805b 0x32160ab84e08e9f) (w 0x3212643c0750ee1 0x1f32644c90d0dbe 0x71e0e3878714aa 0x21d22e2c5c51129)))))) (q (q (q (q (q (w 0x21aa52ac8cd036e 0x1f52645c7cb036e 0x6a43d44c8d94aa 0x6943e14c8f8f96) (w 0x1dca648c7a10efa 0x3ac4834c93835e 0x7143b24be197c2 0x21d2637cc6f0f0e)) (q (w 0x224a64ac8670b6e 0x22da64bc8bf0b6e 0x25b45904c8b9916 0x16e44394b21888e) (w 0x22f264dc8671933 0x298264ec8930b72 0x15ac6114c9f884a 0xc9e2b583269943))) (q (q (w 0x22765058c831139 0x2be2505c29f0ed1 0x324a4bac1b712ea 0x79c28f4c838352) (w 0x1f1c0d9875e9927 0x14cc5c1475f90ce 0x28225c1c5310416 0x6a43e64a0986aa)) (q (w 0x328e18e886d0f56 0x329644a85b71199 0x4e2653c2b10f05 0x18da654c0db0202) (w 0x1fc62f4cab862a 0x7ae0f5851e995b 0x21da657c14d0685 0x111460e493f927e)))) (q (q (q (w 0x1dd40dd8794888b 0x147a60ecc911906 0x8745574c91897e 0xf441108554843b) (w 0x96e12d834c8443 0xd3623d847f1599 0x1d420ebc1d70a3d 0x1f62557c795037e)) (q (w 0x1efa658c8d1036e 0x2aba659c83b036e 0xd341eb474f8e9e 0x291c450434d959a) (w 0x22842db88f287af 0x228c2db88f4948f 0x2e7434d871c955f 0x13fc5dc8afc996b))) (q (q (w 0x2fd65fa8342996f 0x10a621884291255 0x64c495c42d0a31 0x25cc33486eb1973) (w 0x10a621484e30dce 0xa5403782150525 0x1a3c1cc819505ee 0x138a65dc6a90cd2)) (q (w 0x29b41a64cbd8dbe 0x18a436d87be869b 0x1b6e55684888c53 0x1232556c2af011d) (w 0x2b743e34997932e 0x2c02448c891106a 0x25dc28e4b01801a 0xf645808412997f))))) (q (q (q (q (w 0xcca1ecc43d0876 0x11a199c191121a 0x1cf42864b0186f6 0x33061be808e8e7b) (w 0x23a200c40112fd 0x13c465b4cc38526 0xce61728338996f 0x33164a2890516a5)) (q (w 0x51450389050325 0x11062208518998f 0x2a82664c1450325 0x169413c4aa188d2) (w 0x332e2fc8ae684f3 0x9ee58f827b151d 0x3a409080bd0321 0x3a66308aba817b))) (q (q (w 0x3186201859d0b11 0x21aa666c3e714f5 0x6b43be4ccf8dba 0x17a44cd8a6e99a3) (w 0x265c0cb4a6f9792 0xb1c0a2899e9793 0x3356163899e99a7 0x123266bc45b09c9)) (q (w 0x1cd41f246bb8d76 0x33660bb87d88e6b 0x139266dc2ab011d 0x1c2c5734cdd8dbe) (w 0xe2c0f64cdf8abe 0x2b41428bbc99c3 0x2ef62038a170b16 0x23a208c4210821)))) (q (q (q (w 0x149451b4ce38716 0x29f44e64285850a 0xeec58f85da94fb 0x15a459d45db954e) (w 0x175c54785d90b46 0x18443174b3b8d8e 0x267a308cb3b0b9e 0x2682672c2c702ae)) (q (w 0x20c21d6cb91075a 0xd12673c77d01de 0x289a674c26f04ce 0x2f3436847038e06) (w 0x1b6e16386da944f 0x20c25e6c3871089 0xeac4c24ceb98d6 0x14945af4ced89de))) (q (q (w 0x2b7c5dd821299df 0x55c66e89449777 0x2eec13d8bd699e3 0x1fea679cae70bf6) (w 0x3c00585a30d82 0x9ec58f8bbf0022 0x2eec29b85fb19e6 0x1ba229bcae71996)) (q (w 0x1fee008800f0016 0x184c2d288070bf6 0x31e44ab85d10c32 0x16942cb87fa900f) (w 0x1fee403856b18f2 0x2c59c8a370dd1 0x31e45df8011001e 0x23a58fc8070ad6))))))) (q (q (q (q (q (q (w 0x33ce2eb8ccb854e 0x13823fdc7fb163e 0x5cc12d4b1f88b6 0x2cec24d8385000e) (w 0x173c521847b0706 0x2aec4c285a30b2e 0x15a463c8365075a 0xb8416d820d100e)) (q (w 0x1e3fd85fb0c2e 0x306c6208a0918c9 0xf6403781951206 0x39c6718177183a) (w 0x2aec23d8b3b0936 0xc84181820d075a 0xeec2e785fb0c2e 0x165c63c85690b46))) (q (q (w 0x201c3fd8ba7000e 0x268430883670e56 0x1fec2fd861705c2 0x14dc63c88070ad2) (w 0x30b41998852800f 0x15ac587861a82e7 0xeb62da88cc84b7 0xf661f58b091031)) (q (w 0x186a308c5370a49 0x2f5c4d0872b0ad2 0x161444c825b0822 0xaac57a425b8b2e) (w 0x96c2fd8bd70ad6 0x18441ec8a3704aa 0x14dc00383eb1032 0x96e0d78be0800f)))) (q (q (q (w 0x24a1eccc0910cd 0x32121ffc3ff0cfe 0x14de2f287250dca 0x271a308c1a90f49) (w 0xe0c047461b828e 0x1fee1c287c88cff 0x201e04280370169 0x17be2f787fb0e31)) (q (w 0x17bc43483791601 0x1fee403808e8bdf 0x5f440cc0290271 0x271e01b80b7016a) (w 0xfca504c23d016d 0xe0c02340318062 0x290e2a48612808f 0xce630983390c31))) (q (q (w 0xeea57ac1d51305 0x133c6494b01971e 0x20da59dc985161f 0x8cc5b4420d841a) (w 0x20b60ef882c906f 0x174414a85571235 0x173c5ee491b8bae 0xd962fd8365084a)) (q (w 0x10f25b4c02b0879 0x11c40d4bdd8116 0x288c30283e4808f 0x1b9c34780f91572) (w 0x116c3708723132a 0x2f8611f89849037 0x302624f84a10d6d 0x2a5e34f872f152d))))) (q (q (q (q (w 0x284259ac5e91669 0x8c400a826905b2 0x4941cc80bd0242 0xa6c6554015832a) (w 0x2f61cb8395052e 0x486225844f1359 0x10ec21e83e707ed 0x230460084e2824b)) (q (w 0x198c4df823189de 0xb6625e834c84d3 0x2a401181330081 0xfcc2a9843d0472) (w 0x15941e2851f0c32 0x6a43964023899a 0xd2c29e85e48083 0x18d434286b90592))) (q (q (w 0x2ae40ab8155104e 0x116c24480f301ee 0xe52054c6e307be 0x45437d4015802a) (w 0xd5c10340f3821e 0x456647886a821f 0x234099c1250a3d 0x122c45287ca840f)) (q (w 0xc3442542c98dc6 0x133c1fb434b90c2 0x81c047434d8a3e 0x23040ab885e840f) (w 0x133e60f886c899b 0x24d229ecbe70c35 0x2cb4245461b92f2 0x284625480ef0d0b)))) (q (q (q (w 0x2d4a2f5c5eb000d 0x972596ca231322 0xa4c2b182770b06 0x9de219848a84bb) (w 0x972149c5990bb5 0x175c21d843d0066 0xe1c158808d0bb2 0x102c12a858a8067)) (q (w 0xbcc19f839484bb 0x1b219fc229045e 0x76c58b405580aa 0x160e0378a168ac7) (w 0x5c618581af02e1 0x4dc09d83ef14b1 0x5960b2818687df 0x18542fc8a670c31))) (q (q (w 0x29662618afc8bb7 0xbaa533c1e5016d 0x13a258bc0f9132e 0x6bc26744e98a1e) (w 0x314c3c387cd099f 0x21a666788688a1f 0xe5a5f3cc2f119d 0x232260fc87717fa)) (q (w 0x94c2c34c2d98e6 0x1294077848a84a7 0x323e37284e0985f 0x261230dc61b1535) (w 0x31e428f84ef0332 0x32142ee86229927 0x26fc4d483430bbb 0x25140ab86630d2a)))))) (q (q (q (q (q (w 0x333e046843c9957 0x1af263acc750f8d 0x128c28b456f8ade 0x33d6251851a8d7b) (w 0x328a619c5351865 0xcc41cf4cf789f6 0x69c3ad4cf98572 0x33ee3a787a10f86)) (q (w 0x133a003c2b5000d 0x94456a44cf8236 0x2b560f28cf884a3 0x16aa103c1e7040d) (w 0x31e453045ab98f2 0xc965c8832494c3 0x2c8257bcaa915ed 0xebc64f4b21836a))) (q (q (w 0x7ce0f9867a993f 0x20da33dc1a9198d 0x76c4e3452b8a56 0x271e1888a10906f) (w 0xb222f5c2b50bd5 0x2e442b842c9890a 0x3a60ed80e88ae3 0x327a508c52f17e5)) (q (w 0xcbc1b24bf3876e 0xcc4195800a86cb 0x331e25180fa993f 0x1af251dca3b0f7d) (w 0x33e61ca896792ce 0x322267ec7c30f9a 0x116c50f4cff88b6 0x321e64387da9a03)))) (q (q (q (w 0x1e1a62acc5510a9 0x1382622c1bd188a 0x3ac41c47998f32 0xc644304d038f0a) (w 0x1cec3e14d058ef6 0x213a39dc7c10fb6 0x341e3e3889302ae 0x21e20bac05702e9)) (q (w 0x28ec3ec4cb19962 0xd2e1a5882e9a13 0x211443b830d11ed 0x343632281929a17) (w 0x1d42687c30d16a5 0x1cec3e187d7053e 0x1e7c1b188628e77 0x2a5c47c49d993b2))) (q (q (w 0x16e44764d118f26 0xd5c4094d139142 0x30402889e69027 0x30cc2c549e7803e) (w 0x25dc1a34c338b0a 0x345622d82c709ca 0x264e17c89930919 0x2e7c66f80230225)) (q (w 0x16c443941138abe 0x16c44774cdf90ee 0x1f4a68cc8f91a2f 0x31a68dc84101f2) (w 0x11fc0ec403f807e 0x145c2228514818f 0x21b40df876483b3 0x18620aec15d0f56))))) (q (q (q (q (w 0x131424b4445898e 0x2db61558b6c8a2b 0xd04027826103e5 0xd546574d1d8686) (w 0x31dc52e4caf8f2a 0xaa45764c778786 0xd344884d1f854a 0x59606d8164869b)) (q (w 0x2eca690c50316e5 0x1f5a691c55f018e 0x155c14a85c70bb2 0x11aa2e3c6090726) (w 0x29b423d864312fe 0x190e25e8b1a88d7 0x53428e89771379 0x19fc22d87c106ba))) (q (q (w 0x190e3ca86430f92 0x1f023e4c2c71969 0x190c3ec87c90cfe 0x1e5453687cb08d6) (w 0x1f6c63587bf09fe 0x2cca235c7d1130a 0x11ac4d9464386c6 0x28542e38b3288d7)) (q (w 0x31ac3df87c90f82 0x29b43e584ff0f2a 0x1d1448b87490d52 0x11ac69187d913fa) (w 0x171e3e889850fb6 0x1eea599c3791a11 0x190c2e347bb88b6 0x1f643e487c11666)))) (q (q (q (w 0x31ac3df846b1a46 0x26143ed8a6d0f96 0x11ae3e884ff0f2a 0x1904588849d0445) (w 0x1f0459983790f86 0x29b43e587bf0f92 0x1f6427f87950fb6 0x31ac3e88985142a)) (q (w 0x10842c28b2e8b8f 0x149424083bb084a 0x2ffa320c7d108d6 0x2bec3e343298652) (w 0x1f4425e83f70b72 0x190e2e3846b0fa6 0x2d0c59782510f81 0x1a8449889731352))) (q (q (w 0xc841ca8aed0d3e 0x190c19386170606 0x1f2c3208329183a 0x171c235852514da) (w 0x1e541bd87c306c6 0x1f444c287db09fe 0xc862d887d684a3 0x94623587d304a2)) (q (w 0x147a190c3210fa5 0x272439643278c86 0x5344de89310d3e 0xc9c0d1867f0f82) (w 0x1f0c320864306c6 0x171c12887bf12c6 0x26143ed8a6d0f96 0x9463e884ff0f2a))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c59785b11825 0xca62d88a0a864f 0xd544ed85b10f65 0x16c446b446b9626) (w 0x140427e89851902 0x2b040a38cbc8b8f 0x22f43d788ad0f16 0x1b7c56046418fa6)) (q (w 0x22c4460878f0462 0x19042d887d70f66 0x4941fa83c303ae 0x2344888b0f087a) (w 0xecc48084ef0a0a 0x2f32092c8ff0b8e 0x8c4373866915b2 0x240427785051802))) (q (q (w 0x22c41f3851f0346 0x8c647f85c70786 0xf4e2078ab707a5 0x16d44c28ab70f19) (w 0x190e3c5878f0f12 0x338236fc3831835 0x17640478ae1055e 0x324c63c898507d2)) (q (w 0x1214277850507a6 0xe2c3eb47c78236 0xfd43e389010462 0x8c457a87d68f8f) (w 0xd5436f423191be 0x138c37386a9072e 0x31046328147011e 0x255c19382951886)))) (q (q (q (w 0x26141f4823f0bb2 0x31e40d181e903aa 0x190c11883d31926 0x13bc28284850f8e) (w 0x255c457432787ea 0x31e44c283c307d2 0xf4c677840e87a7 0x13bc28085bd064e)) (q (w 0xfd41188642881f 0xe044204231881e 0x19a41cb8ad908d6 0xca427186e70d52) (w 0x2afc3e98cdf028e 0x1ebc456878b17d2 0x141411885b1117a 0xf0c09283f509de))) (q (q (w 0x23fc1f3851f0346 0x8c620785c70766 0x24042d8838b0c81 0xc9c45843298236) (w 0x171c1e182310652 0x14141fa840f11fe 0x116c3cc423189de 0x230445887d71802)) (q (w 0x1bc1e184ef0a0a 0x2404118843b012e 0x23fc1f3851f0346 0x27543cc43278b8e) (w 0x1ebc45687d3028e 0x68c19385b1117a 0xf9c03780970a3e 0x24042e3843b0786))))) (q (q (q (q (w 0x8c4277850511fe 0x1764145808e864f 0xf4c21d84851532 0x8c61938231158e) (w 0xfac2cb8b0b17c1 0x8c627783270462 0xfaa145c5b90f01 0xc9e277850119de)) (q (w 0x22f43d78ba90fa5 0x1b1c142808e8653 0x140419389cd087a 0x2502142c23109de) (w 0x1ecc46087d704d2 0x13bc28283290b62 0x10e41fa89010246 0x23fc118843d00de))) (q (q (w 0x260c54f4269850a 0xecc09182690346 0x23fc48085c7024a 0x48e2828231050a) (w 0xcc4264803f1309 0x13f428282090416 0x16bc42e403f8a02 0x28d4479412590be)) (q (w 0x4e2118c8751086 0xe62134c13f05c6 0x5343cf42858352 0x21c44c242e3828e) (w 0x14143d68984864f 0x2f6c17188528653 0x15602a80b485c7 0x219a1e9ca510321)))) (q (q (q (w 0x2a5a207c7a506aa 0xc2c435446b8952 0x6cc3ab45c78f0a 0x301c41c46419062) (w 0x1ecc2d887ae8c87 0x1f5c0d487b28dbf 0x22b624e85168f8f 0x1484163821f0f39)) (q (w 0x1a02457c5df143e 0xd9c4bf843d00b6 0x1e741bd87a080b7 0x219a4a0c3110632) (w 0x10ac493495798ea 0x1bac33289950916 0x270428e49279206 0x1dca28ec45b0dba))) (q (q (w 0xed414949419282 0x21b433d88548527 0x1f324e0c7ab0f9a 0xeea4e4c83b133e) (w 0x212a4e6c47f199a 0x1bdc28b4a0b8706 0x1a3c5118a0a946b 0x21e42588a3501d6)) (q (w 0x144426787031062 0x1faa258c08f0efa 0xd12267c1010212 0x2c3c5364a0b963a) (w 0x165c5cb8b5e946b 0x1db40d987d694a3 0x19043df4a9790ee 0x1d6c4168cd08c83)))))) (q (q (q (q (q (w 0x1d9c4164a9990e2 0x2a640d781b30e9a 0x116c40d8c849533 0xf2c20582fc956f) (w 0x285c43542fd8d02 0x3e4175890d00de 0x1a062f483e48817 0x1f0a205c40b1095)) (q (w 0x40c0d044b18962 0x55c2724abf8106 0x33ea563c45b1583 0x16d43c54a999532) (w 0x2edc4544ae18f1a 0x14be29785291172 0x1d8c3b78d010ee1 0x1e440d787d89153))) (q (q (w 0x18ce014863295eb 0x1a6034842504fd 0x21b43ad8a7710ed 0x3440668a4884ff) (w 0x2bee0d487ac94ef 0x3074585c4bf0445 0x2bec3e84b119946 0x81c6514afb90e2)) (q (w 0x2c7667d8c1d15f6 0x1eb40d1834d011d 0x328c641874f0f4a 0x2c5a3a7c795071a) (w 0x1e92599c3bd00de 0xbf43d24b5f8b66 0x16c42d987b10f5e 0x172c3104b978b5e)))) (q (q (q (w 0x4245cb43938726 0x1e6c3d287af1852 0x1e9c2e5c5b30b62 0x1ed424e8af30946) (w 0x1ed43d5819d0f56 0x172e25f85ca833b 0x13ae27684eb1601 0x30400f80a90009)) (q (w 0xb3c27088af00a2 0x116c26f86dd0dc6 0x1e9c27587a90bc6 0x1b3c4b9874b0b96) (w 0x1e6c3d2861f0e7e 0x25042ab85b30b7e 0x1e5c3d6860b0c0e 0x17a42d787b10f46))) (q (q (w 0x1b8c4f384e0800b 0x178c22d84df0dba 0x1eb43d384eb0f52 0x7e3d287b10f2e) (w 0x115458d89dd12fd 0x7c11d85210bbe 0x16cc30f87a50b22 0x1b3c4b9874b1352)) (q (w 0x1b7c002872f0e62 0x1ec40ce85bd0f5a 0x163da85e90b5e 0x16cc3d28a4d0f61) (w 0x1e8200fc5b10f5e 0x1cfc1bd862313b2 0x321440d89730f3a 0xe0c2f4861d0f3e))))) (q (q (q (q (w 0x127400f87a70f36 0x1ea400287b50b5e 0x2a61818a0080a3 0x7543ca84eb00a1) (w 0x1e943d887ad0a3e 0x1dcc2d887af0b66 0x127400f87a70952 0x143da819d0b5e)) (q (w 0x116c27587a880a3 0x1ebc00f87a700a2 0x1eb42d985b10f4a 0x12742d787b1033a) (w 0x17245bd4005800a 0x116c36d401f8b86 0x58c03e81a080a3 0x2f045df862a8183))) (q (q (w 0xf2c5b48a2082c7 0xb3e075890c833b 0x124a275c09714c5 0x1b9426f45919486) (w 0x20ac1c587d88b87 0x178e2d788f28b97 0x6540c8807307f1 0x1b7e0f08d208db7)) (q (w 0x11c23cbc95f14d9 0x297453644ed89da 0xa0428f479b880e 0x22be0c081409057) (w 0xbda2ffc2790bfd 0x25e466449418622 0x17c1ff4935926a 0xd1427182650092)))) (q (q (q (w 0x196c34a89bf02f6 0xf3404a843e8093 0x26621ffc40700bf 0x7a455149e78856) (w 0x168e2d18a6083d3 0x2052500c45b0a6d 0x1e3a521c37b070e 0x2a8e3c08a618b66)) (q (w 0x16d43c0897f0f15 0x2e7c211878d0b6e 0xe0c3bd44238ba2 0x23c157877d06ae) (w 0x26a430f858d0bae 0x108c2ab86070e62 0x108e3c484b5093a 0x1e343c08b6f0f15))) (q (q (w 0x1e3c2d785b30b62 0x108e3c484b50846 0x100c4bf85b10f15 0x2bce3c08789096a) (w 0x1e04570842112fd 0x1e3a570c789096a 0x100c4bf8bf315e6 0x12d425e878115c2)) (q (w 0x2ab43be4ae18f12 0x26a421189fc95e7 0x1e4c2f486070e62 0x12745cf8557130a) (w 0x1e443c484b50976 0x2b245708a61097a 0x1c0c634442395c2 0x1f243b981e30efa))))))) (q (q (q (q (q (q (w 0x147c3cd81a30f0a 0x1de43c884230f12 0x1dec3c9878b0516 0x16d43c644bb8cfe) (w 0x1e4c2f4878b0976 0x1e2a25dcc6b0f22 0x51c483428b8516 0x66c3be8775151a)) (q (w 0xc0c07381a30736 0x11ec2408a890c2e 0x7b20cdc4230a3e 0x2b43bb82af14b6) (w 0xeec39e84210876 0x13fc3c287730336 0xa2c28f810514da 0x1e4c21187890976))) (q (q (w 0x16e1e5805a815b 0x15842a982ff0049 0x124c23d880314da 0xa545a88af28337) (w 0x7b2157c5d903db 0xdf438141ed8346 0x23c48b8609070e 0x175c2c6861f0e8a)) (q (w 0x17a4157855703da 0x13fc3b98bb30f22 0x147c0d1819b078e 0x108c05687930f12) (w 0x2b20cdc123015b 0x2bf44c241ed89de 0x66c21180ad0f12 0xbf43c040ad83da)))) (q (q (q (w 0x16cc3c6878b011e 0x1dda0cdc5af0b62 0xb1c29b41ed8716 0x11543bc85210f0a) (w 0x2b0c5d5822107fe 0x1e343c5808f0f02 0x16bc2d885b30336 0x1dd4056878f0846)) (q (w 0xd12056c77b03da 0xe0c3bb419b83e6 0x16cc3c040ad815a 0xeec1e18bdc855f) (w 0xbfe2908c0e85fb 0x7b63c381ed1841 0xe6e3ab80751069 0x108e3b780751141))) (q (q (w 0x12ee3c780ef1089 0x1f5239ec4ef14f9 0x3ac056477386fe 0xb7e16f82ca8eef) (w 0x319a3cdc0eb0ef5 0x9621f4c57307d2 0x2f640cb425986f2 0x241e07c8157181e)) (q (w 0xaea3f8c5650fe1 0x16bc43b42bb8eee 0x1cf252dc8750eef 0xd3467d473d8a02) (w 0x23c43381a315f6 0xd366518c1d0b66 0x2a3c41887c910f1 0x326c40a82b11486))))) (q (q (q (q (w 0x21ac59d887b040e 0x33ec57d81a30f2e 0x29863d08ca3183a 0xd36530834d10ed) (w 0x942308c61110cd 0x9dc1754a6192be 0x1bdc37586690d9e 0x7b4673427781f2)) (q (w 0x7b43be4a7d81de 0xaa46388d1e83db 0xd3442542a9854a 0x1d440d7874c869b) (w 0x7140d987748e9b 0xd5c1a141c58e9a 0xc1468e474d82ae 0x2a42564c22f058e))) (q (q (w 0x249c0ca8433085a 0x2b8607684a51523 0x25b6223896d16c9 0x217a579cbeb0eb5) (w 0x134c3b04afb927e 0x2c061868c7a8ec3 0x217238eccbf0e39 0x230a58dc84f0b6e)) (q (w 0x18825a8c8b70946 0x22fa34dc3410d36 0x16bc42249cb9396 0x16cc4274b699086) (w 0x1f525cbc85f16f7 0x20c25cfc7b10356 0x6ac26a4b939726 0x2eae59d87569753)))) (q (q (q (w 0x23f401a84d70c31 0xdf43df81ab0f3a 0x68c19a839f06fe 0x6c40e4831a866b) (w 0x1efc01a81d68637 0x1e740dc81a50eae 0x1de418d883b0a0a 0x75e5d5883a8373)) (q (w 0x135e41f81c3037e 0x20fc0d581a703ad 0x6e426b883109aa 0x1414328883a83af) (w 0x1f8a26bc1d70f3a 0x306060856301b6 0x3fc03e806301d1 0x30641f8abb0182))) (q (q (w 0x2afc081817f0ac5 0x30641f8abb0182 0x684058806301fd 0x30601a80c08207) (w 0x3040bfccb31725 0x1e7428284d70eae 0x3060d181b903ae 0x21020dcc5b31089)) (q (w 0x2ea441d41d78b72 0x6e441a44d78f3a 0x68c28f84d68373 0x68c5bc44d7806a) (w 0x20c40e1883b0ca3 0x22ba0e1c79d09ae 0x3fc0bf44c98992 0x20c226bc1a3026e)))))) (q (q (q (q (q (w 0x5f45b881031966 0x18c26484d701be 0x20fc05880b500ce 0x502081c1c30346) (w 0x20c3f144c9806a 0xa43f1407d80fa 0x1322041c057019a 0x348465944c98346)) (q (w 0x18c05b8b711062 0x20fc01481190fc6 0x36c03e80df0346 0x40e08181c30992) (w 0x68c0818035027d 0x8f417084868207 0x5f455f87e2847b 0x68c07f813901b6))) (q (q (w 0x5f60e18063006a 0x20c40be8b3d1965 0x70c41f80650646 0x20c0c3417d8206) (w 0xcc45b888fd015e 0x4a40e181a30656 0x27ec11e80b68107 0x32cc06684b318ba)) (q (w 0x68c41f80ff0fc6 0x20c41881290386 0x2042041c10302fa 0x2c4014808300fe) (w 0x2c203fc17d0346 0xcea041c1a302fa 0x1f465984b31412 0x40c41f838d0106)))) (q (q (q (w 0x4e406d826902fa 0x70c01a81a300fe 0x20c45b880b680fb 0x5f403f826900fa) (w 0x1a203ec1a3006a 0x36c1dd87e300b2 0x68c41f818701c2 0xa2465940598386)) (q (w 0x70c02c88fd1062 0x32cc044881080b3 0x31741b480699062 0x70c02c848701be) (w 0x1b3c4b9818a80b3 0x11c4d2860b0e5e 0xc0c09a84970bd2 0x59c47e839f1072))) (q (q (w 0x1f8c41880cd01a6 0x1b5402b87bf1966 0x21240d1884700b2 0xdc01e81c30182) (w 0x1f405280ab0076 0x16419a806880b3 0x2cf403e80ab1076 0x70a02cc1c3107e)) (q (w 0x1b72034c83f167a 0x211c38a89fd0c4e 0x2bac41c82e90c2e 0x4bc0968107008e) (w 0x32cc36a81a101ce 0x20fc1a788fd1062 0x70c06088490346 0x1f401d8037007a))))) (q (q (q (q (w 0x1fe034883b00b2 0x684093844d01fd 0xdc0e181a30daa 0x5fc03f805900fa) (w 0x2fa427f405980d2 0x20c432081cb1076 0x1643ab81c3107e 0x20ec0da84d480d3)) (q (w 0x1f428181e880fb 0x1d5c0e1883f00d2 0xc6c41d405980b2 0x16602c87790ca2) (w 0x1a601a81e10a3d 0x204203ec0590cc1 0x2fc421d407f8706 0x331434f806f12e6))) (q (q (w 0x1efc03f882f00fa 0x212441c851f039e 0xd402c850509e2 0x18a203ec7031062) (w 0x147a03fc0e71852 0x1f601a807d03c6 0x20e01a81cf0a3d 0x22642085b11089)) (q (w 0x20bc14a858d1025 0x1f41c1826b154e 0x13fc2dc88351022 0x77c41885051092) (w 0x210402c883f03c6 0x29601a851f0112 0x13fc0ef802300f9 0x29401a883f0a3e)))) (q (q (q (w 0x20fc65b80a480fb 0x20e45e387de8157 0x11c28284f11766 0x20fc41687790156) (w 0xe6c052803500b2 0x20d42d9884500d2 0x1a603e80830f7e 0x174c213860f000d)) (q (w 0xe2c40a407d87d6 0x2c64363807c8107 0x9e42d2862f1996 0x338c487407d8bfe) (w 0x21443ff87c0814b 0x11c3cf885310aa 0x283442e40ab85da 0x2be45f87b110ea))) (q (q (w 0x219c07fcb0d0c11 0x3fa081c3d91142 0x164c31240ff861a 0x1ae4338866b06b6) (w 0x8b41ef80210782 0xbd45f682f2820f 0x232c1c58b24824f 0x4a61c681a31926)) (q (w 0x1a096c3871081 0x4be47485b70502 0x16dc003849d0a15 0x4bc14a83eb0252) (w 0x23a404782b510e6 0x21cc185812c8253 0x4b604788b3056a 0x4b409481231195)))))))) (q (q (q (q (q (q (q (w 0x2aec3d741299166 0xd94465885b0d96 0x4a43c584d109a6 0xa5415582a716b6) (w 0x1c439849d025e 0x16dc45988d7056a 0x2102094c8e9011e 0xeac1f5412d8b6a)) (q (w 0x275c2db8a54825f 0x5fe2cb817d8b8a 0x30b455d84fb025d 0xfa405385d8825f) (w 0x17dc06681870876 0x4456d819904d2 0x165c2d2862d0826 0xf406d84fb001a))) (q (q (w 0x29e55d81790a12 0xadc5cc872b0021 0x29042eb85d1154e 0x2aec0d18179014e) (w 0x143c06d890f185a 0x4bc0bf88a6814f 0x2da053c0a7185a 0x2d2097c2b700ca)) (q (w 0x15b41f883e90136 0x1b1c55d87830e12 0x2415f837d1656 0x420bcc2b5001a) (w 0x5fe1f7832b0662 0x36c0c380cd135e 0x17fc0bc81c700d6 0x142405382b506e2)))) (q (q (q (w 0x29e00681a309f6 0x23243e881ab0f59 0xeec01e8a6682f3 0x2adc3cf418b857e) (w 0x1ed408087a706f2 0x3740bf41a1856a 0x62c27987a90342 0x27120d0c00d00da)) (q (w 0x2adc05541c3857e 0x5fc08085ef06f2 0x37427988b711a2 0x31140d0818b0356) (w 0x269c0e1806d02f2 0xad42ff800d0346 0x29c651837b0182 0x2ac251851c8343))) (q (q (w 0x39c08085ef06f2 0x374279817f0f96 0x1f343ca81bd0316 0x70c03681a119b2) (w 0xad406085ff02f2 0x29c65189a706f6 0x502053c1a3001a 0x3a055cc9f006e)) (q (w 0x316a06ec32b0662 0x3741cf814106d6 0x11fc24180ab0d3a 0x62c01e80548157) (w 0x1f340de80ab0776 0x70c15f8179014e 0xad42ff81a3134e 0x9140a040559946))))) (q (q (q (q (w 0xdac14085d3001e 0x3741cf862d0306 0x1fe40d586fc801f 0x196401480b48157) (w 0x1b405580370316 0x17fc02a8c45001e 0x5e415a82bf0386 0x29c0d18ca3134e)) (q (w 0x21c64c85c4801f 0xee405a806318be 0x3c05381a30f06 0x6dc487850f007a) (w 0x1b6158808e80ab 0x1fe202ac90f00aa 0x60403181390212 0x4240b48174810f))) (q (q (w 0xdcc06f8269030e 0xee407482bd065a 0xf409784fb010e 0x243c02a81a30a1e) (w 0x141c28480a70776 0xc2043ccc1001e 0x2e0439581190b9e 0xaf4196831f04d2)) (q (w 0x3c01e812f014e 0xa43fc40318346 0x2d40c080630272 0x68c04380310772) (w 0x243c02a850f007a 0x141c28480a70776 0x207a014ccc1001e 0x15401489f10562)))) (q (q (q (w 0x141c660890f0776 0x275a014c00f0a12 0xeec27d8a310332 0xa400785070a12) (w 0x2c1440c809a8063 0x2d40c08063128e 0xf4018806d016e 0x29c0d1890f0a1e)) (q (w 0x141c28480290776 0x26ba014ccc1001e 0xa44648c7306e2 0x2adc3da400f801e) (w 0x1e12014c7a90f3e 0xa40d2877b0a3a 0x68c0f5812b093a 0xdec06082bb153e))) (q (q (w 0x30741bc85ef188a 0x62462284ef0312 0x1e240d287ac8053 0xc45b980288063) (w 0x6240d18c450a02 0x1414660850e8053 0x7b2014c1890052 0x258a018c77506fe)) (q (w 0x15942a840558052 0xeec290854510e6 0x47c10a887116ae 0xbe418585c70e06) (w 0x21e16382ed1446 0x26e43481c91745 0x10bc46586c11129 0x123426f85210a86)))))) (q (q (q (q (q (w 0x22dc1dd845b181e 0x26c2528b471192 0x1a2436b86e50e42 0xbb453e80870d1a) (w 0xe2402c40878bde 0x14240188c55010e 0x143c014850709f6 0x143a014c50500aa)) (q (w 0x14140148055070a 0x1414041850e8053 0x22541c580e48063 0x72446483bb05fa) (w 0x143c0f6803118de 0x141c284802900aa 0x338c60e40298a0a 0x269a014c0550052))) (q (q (w 0x302a018c15d06fe 0x1565778b29037e 0x82c041c95f1301 0x13f401481a300aa) (w 0x260a02ac37f0062 0xa401880550422 0x83c04140558346 0x13f401481a300aa)) (q (w 0x69c3b340558062 0x20e194898504a2 0x33ec04183b303d1 0xa4018850100aa) (w 0x2adc64885ee8063 0x25ac45d83790c9a 0xfc59d8211041e 0xdec06081a309de)))) (q (q (q (w 0x2c3c19481a9064e 0xa458782510052 0x330465140318062 0x13bc67b40318062) (w 0x1561588a8e807f 0x217a041c2dd0595 0x31b44278c050b66 0xbdc16383030696)) (q (w 0x16cc5a4408785f2 0x29e197864c8137 0x2ae4f98a03181d 0x2b2a060c71f0d01) (w 0x127401a86dd058e 0x32942518a4681bb 0x2b9c172816281bf 0x39615582a7180a))) (q (q (w 0xe52074cbbb0671 0x16bc3c6411f861a 0x7c466412b8f1e 0x284a097c5af11ea) (w 0x31f408241418bd2 0x295c43d415d970a 0x1cfc5c4416993b2 0x1f420bcc6a902eb)) (q (w 0x259c08f417f8716 0xd5419488e68307 0x29a20c5c3b306ae 0x68629a85330b62) (w 0x83c108820b16b6 0x6f610f808e834b 0x6fe2998531034a 0x21640c581570739))))) (q (q (q (q (w 0x22ec29a853104a6 0x84410787f301f2 0x16bc53541c38416 0x2bbc5e781c311b6) (w 0x20fc10782110416 0x14cc2a88215037e 0x55c4dc41c38a62 0x14c412988590316)) (q (w 0x1c1a0c5c8bb0a6a 0x82c108830313de 0x70c5c141c7841e 0x6fc51581a111ae) (w 0x62c2db88da8387 0x235c52f8b831132 0x2bbc0e381c30342 0x20fc10782110416))) (q (q (w 0x154446b418b837e 0x85429985310342 0x68463f418b8316 0x82c0df85310a66) (w 0x236a0c5c18b0fa2 0x16cc2d7889916aa 0x6861db853111be 0x62e0c584ef18f2)) (q (w 0x4420dfc4fb06ed 0x26ba0e1c30d0946 0x6fe1078211037e 0x22620e3c38b1859) (w 0x237c2d88a5f0b66 0x2bb20e7c8ab18f2 0x12741c586d301f2 0x2bbc0e188e31722)))) (q (q (q (w 0x232410782110416 0x71c63c88df0316 0x22ec0c58387107e 0x62e04781cf037e) (w 0x116c4c980f902fd 0x22ec44c8a5f0fe6 0x20fc16381a10b66 0x8541de8c19043e)) (q (w 0x14cc29885510a9e 0x62c42c8c7911be 0x14e4108820f0416 0x16bc46d417f834a) (w 0xe0c63c88df02fe 0x16bc46f417f811e 0x14c41be82588317 0x236c0bf8535041e))) (q (q (w 0x2ab4595418b8316 0x2cec0bfc17f0316 0x68662f87f88317 0x696244899b0c19) (w 0x33720dfc5b10fa5 0x232a0e3c90d02ae 0x6dc43b41cf875a 0x7a61fa81c683c7)) (q (w 0x212a0f5c8b511f5 0x4620b4c16913b2 0x46663580d10c66 0x82e46085b11179) (w 0x46424784910869 0x4642488a7b041f 0x46424884388423 0x8b61c1884c843f))))))) (q (q (q (q (q (q (w 0x288406886330dd1 0x84c10f8409005e 0x218a08cc1190422 0x83a108c8c5038e) (w 0x4662498ce30232 0x1b7a107c17f09fd 0x17a40f5421f82fe 0xeea0f5c6090c1a)) (q (w 0x5fc4c1423d82fe 0x94e0bf8984848b 0x268212cc17f123d 0x5fc51f427982fe) (w 0xa9e0bf8a788513 0x2a72155c17f0969 0x5fc56b42b582fe 0xaf60bf84c6856f))) (q (q (w 0x2a008c17f0021 0x5fc5d9400b82fe 0xba60bf8ba485bb 0x2ec2179c17f15d5) (w 0x5fc38542f782fe 0xc6e0bf8a1a85fb 0x7f218fc17f1575 0x5fc4c741fd82fe)) (q (w 0xc9e0bf83f68647 0x229a194c17f0935 0x5fc259433182fe 0xcee0bf8b3c866b) (w 0x27721b2c17f1671 0x5fc536436b82fe 0xdde0bf8bb886e3 0x20b21cec17f19d9)))) (q (q (q (w 0x5fc10343ab82fe 0x9ce0bf8272840f 0xfba16cc17f05b1 0x5fc2f543ad82fe) (w 0xede0bf8bc08767 0x31a1dcc17f0bb5 0x5fc22240c782fe 0x44e0bf81128777)) (q (w 0x4ca149c17f0525 0x5fc691413382fe 0x58e0bf81628783 0x13b21efc17f0f2d) (w 0x5fc4e643e982fe 0xfc60bf8a3487df 0x1cf21fbc17f08e1 0x5fc490440982fe))) (q (q (w 0x3960bf80e48827 0x2a6a0bfc0ef1281 0x6a407c8041120a 0x21fc07c8c3a886b) (w 0x11362db887c888b 0x132c238c2e900b5 0x123e1c587c488ff 0x1c9436b83a101f2)) (q (w 0xe941d382c70bca 0x19fc047884d0743 0x1bc67888808923 0x220c21e81b70802) (w 0xe941d184bf04b2 0x5c2200c05b0796 0x10043bf806f058e 0x19fc426849110fe))))) (q (q (q (q (w 0x10f46608865089a 0x1134248887f0796 0x20aa200c08f091e 0x12460f0844d8562) (w 0x213467884f11101 0x1d7403a81ad0706 0xe8c1d5877f0922 0xc140cd4491874a)) (q (w 0x252c0208355052e 0x1a5434f8865140e 0x3324331890306fa 0x69c1c1884d028a) (w 0xe001888500ea 0x1dfc29e83711101 0xac4653882b03ce 0x12443d180030eba))) (q (q (w 0x2192001c401074a 0x2b245da419b86fa 0xdf4432835716a6 0x179439386a90c8e) (w 0xe9444283a7058e 0x12462008383109a 0xc341cc82950d8d 0x1a7c3a58a3c8937)) (q (w 0x219459b888d0936 0x2134248888f06fa 0x22241d283a70706 0x6dc0cd44918802) (w 0xe00188830922 0x14dc43f84db1101 0xe941d382c70742 0xc43e84011112)))) (q (q (q (w 0xe9c51e4003845a 0xe8c560419b874a 0xc40b43a1874a 0x1f141c588168007) (w 0x2fdc50b40038006 0xe8424743a3880e 0x16e443e83a31102 0x221c0cd87250dca)) (q (w 0x205c11680030a4a 0xe842da88888743 0x16a001c003110e 0x16c444343a1897a) (w 0x66a1d1c0031116 0x66e40b822d0e4a 0x1b5c40b8445091d 0xe8c531822d8336))) (q (q (w 0x220c2d382aa874b 0x2343e2875d189e 0xc44583a5012e 0xf2c0cd86f3102e) (w 0xe8c116805b093a 0x1bc4a687c48557 0x10f4441877f09d6 0x84c35884bd098a)) (q (w 0x8b402d83cb0556 0x191440b83a30006 0x16cc43e419b8336 0xe001888b0336) (w 0x15d20cdc8ad1711 0xdac4bf422d86aa 0xe1c40b42ab949a 0xce2001c0031066)))))) (q (q (q (q (q (w 0x5540c9436b8aca 0x24141ca43a380ee 0x24540c943a58322 0x182c2f6852a874f) (w 0x17f411e44018c1a 0xad42b08552888b 0x2b0c1e886f9005e 0xad624e8496805f)) (q (w 0xf4619484630479 0x1df43ad81ad0f85 0x24cc39d41ad838a 0xe64516877a891f) (w 0x145c37b86a9178a 0x145c4b0861e8923 0x72c2f886cc8967 0x6ee0dd872c8397))) (q (q (w 0x211447b8d0f10bd 0x96225ac8f910ee 0x13261e584c78b4e 0x1eba1bac3751821) (w 0x23543fe87d30176 0x132e00188cb11de 0x19944ca842b185d 0x146c13b89b289a7)) (q (w 0x12ec5f383fa89ab 0x1c4226bc8cf090a 0x131411d44eb94ea 0x90409d44ed80b6) (w 0x36c25f81df1952 0x1f1c5fe8b228483 0x14b2279c8f90fae 0x13cc0bd82d7083e)))) (q (q (q (w 0x26a432d8bfd100a 0x23e4546822f0cc6 0x240c34f8c1f0f66 0x9b41c687d70326) (w 0x240c34f8c1f09e6 0xb5e3eb838d0326 0x13413886390b29 0x189406180170832)) (q (w 0x6445c584e302f6 0x240c4b9865b1352 0x30e001869f0d42 0xdf443b8afb04b5) (w 0x145468542718fae 0x1a7c56c80411162 0x8b434c89310c8a 0x1e3c1be88770f8e))) (q (q (w 0x34c066814304e2 0x59c3d9816d0fae 0x21140b7885f058e 0x5b656c88b08083) (w 0x5be46783f10ed9 0x10604783870081 0x30e40d581a702dd 0x3ea0b7c7b30fae)) (q (w 0x23dc46783110362 0x69e24e84c10826 0x6c40d5c4f1119d 0x41a20fc7d702de) (w 0x5fc245860d0a8e 0x1a3c36789a9122e 0x1bbc13b85f30bea 0x331c37b86eb0dda))))) (w 0x201420f83110d7a 0xc3eb80f911ba 0x20f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,1116978477884383260),(3,1139547611097399374),(5,98967590600839),(7,1139543211909562401),(8,98967590600851),(9,657604719695413264),(10,239478555724302879372056982676053456799775627191435274),(15,4612194978515621650464),(17,1121523315909451977),(18,8892371093802672767158),(19,569517707961641409315949715604),(20,16979787809),(21,100067437764751),(22,118761685377159),(23,4888632708068129704853648545235079),(24,139098825392161),(25,1085481322133446801),(26,14564114486),(28,65289410570967669760229511),(31,1139531115134173217),(32,1080984317495238768),(35,14362787926),(36,69288159441035390369472595543590125585),(40,27506309415035393538449430),(42,1121528813869981841),(44,12214255649),(45,127008090284239),(47,968387732895555719),(52,123707273224246),(54,16174686353),(61,193138594659002634868287946758),(62,16980517037),(63,69823436008529866393845783),(64,129206508986507),(65,103916332564659),(67,6288081829495753213349701225857046),(68,131956831862838),(71,174),(73,1342130966025822218),(77,7896134288641394221145),(82,123158188392481),(83,75262495293066586417733690),(84,55916176856443621334007830),(85,29622040279825436851494950),(86,123709487775768),(87,4746623647146921537920952902803488),(93,2535548817783202240660741470543901),(94,7870367244415686452791706793541649),(95,123616834470152191827386402),(96,37783396384898398294597687),(97,3579439764158967585178246059538173872339894287),(98,7505368117057443985594019069214804),(99,132506722181320),(103,98416425255046),(108,113261912318006),(110,65590940738811861810855958),(111,9150639026031869763671),(114,9187564043225642967215),(116,5132066196709777698117437411999896),(121,8855405529915917942896),(125,4464634536726706454560),(126,118477903405421912725274630),(127,36574286156377732552253472),(129,5030547671036954320631944035401760),(130,1135044011470029001),(131,2676387537431886036646168066603047498675576857),(133,1139547609419415733),(134,9335174029561080512725),(135,37782289503680687361048602),(136,36574175444400737622622240),(137,9187564045425673248975),(138,8043645194137707954209),(139,131956428595296),(140,972895730905170071),(143,11806461178467179749408),(144,117269494288329120636485649),(145,16980426977),(146,131957100331066),(147,93702598165047054264844328),(148,1139547610627752038),(149,131957100052504),(150,126456051884086),(151,76170960720816577041539104),(153,123708950970510),(158,7416487435122425118868),(160,1693481561385541688),(166,711654509138894875),(172,122407096840672632358789126),(173,2434136759790973803798492227059736),(174,76171514199764864320848078),(175,1825580289944514897476308764278790),(177,9187564043223227007144),(178,56826413324833400894414988),(180,1135012671697158205),(181,1711436585998229563),(182,708174245916125291937452515354),(183,8855423530570867408929),(184,2398324455051618361358),(185,86446239720617418101612566),(186,1020159315624173911801562882080),(187,9335174030106943537182),(188,1072180602568011019818344341536),(190,8634085146075185004577),(193,36573585103541737923993632),(197,139103321661585),(198,1819510327235371014),(204,9335137988668561154249),(205,7708187255898544279535809903157280),(206,8523413693780991590577),(207,262473514573395310948597170186),(208,67706930159792552986853409),(210,36573843362474465589395478),(211,39881282258581640131709978645159469081),(213,1080984317629169760),(214,864778000075456545),(220,131955221250102),(221,11806208973589243469849),(222,127558852821175),(223,126454441320478),(224,69521130730605173451858054),(225,36574175444400187866800160),(226,711652313672458273),(227,27506087995559712257204246),(229,4169401045560099995665),(231,128658297323616),(232,1121523315976626377),(233,1135039612953878729),(235,126456051654710),(236,106394327428017445808046159),(241,8855301908088200896543),(244,61356343022191452939870230),(245,931007081019835672894481694776),(246,1008911879848075288),(249,32040223802813787805122570),(251,194620672491619),(252,91819019944070),(253,94018043199622),(254,8523382168583801094294),(255,124804368777350),(257,14905419600110310195234),(258,95117554827398),(259,123708950913169),(261,131956832157786),(262,9335174029561348718773),(263,15101132957),(264,5111707018196975146580953457221654),(265,1917155),(269,1324114368224616454),(270,1121523314097250473),(271,123709487816849),(272,1040455773166362759),(273,15101263905),(274,9298086833846011830353),(278,11584848044704326213661),(280,792356587177400500631468638240),(282,127008761258150),(283,512567325562958454493633200154),(285,9150666051479267893455),(286,14228750536),(287,132506990485703),(288,68010010214469245141696659),(289,136905573990569),(290,139103321718937),(294,13282160193960348950568),(296,123708481191966),(297,16980385992),(299,9298240006267967594703),(300,119311441690777),(301,2398346975798534291481),(302,1058470171138973835),(308,7969808679346279465096),(309,136905372541104),(312,4868238871467349545100039606714393),(313,98967926169768),(315,106690950599804599530684447),(316,16980336840),(317,136905372786861),(318,1085496717980852429),(319,871582331471090706600543387680),(320,16175014064),(322,11806208971939439173661),(324,7933045819780329840787),(325,126457662865432),(329,9187564045424532250829),(336,277328793864097631546246447120),(339,968386083359498375),(340,475423383278404302773246763041),(341,1058472921126330575),(343,113259899133976),(346,118211594076249),(347,75264635363109005894017224),(349,1013393482733314071),(350,136904298930380),(356,103371201177208931308200006),(357,102266796671155),(359,86441553675610017862246425),(360,27506309415035391927640086),(361,112443752373287389384835154),(363,41875550036765931051064896952792727566),(364,9187514500331140137160),(366,1135044011470151896),(367,134702658142387),(369,8043618172539943247899),(371,4612208489316382900256),(372,136903762043084),(373,10551929453568162258958),(376,1666466558878638135),(377,14698479773),(379,136903761952921),(381,127007486197961),(382,9187564045425740357849),(383,13651612981694099316791),(384,11806353092076122865689),(393,15975290227836303171598),(397,986406529988247702),(398,864778000343506977),(399,16980181149),(400,131956831666206),(401,9335092953221707718855),(402,138555177107672),(403,14564286664),(404,118211594518678),(406,1008905284121591904),(408,1139543212715466909),(409,86445058993852977741291542),(410,136904298463389),(412,75264192533143952200892568),(413,123705595469969),(415,6491138615640113003696900110884896),(420,12618009843415447429145),(421,9150449853955188408377),(422,7084387480707046834209),(434,98967590625448),(435,118761685901447),(437,616563963000100890667562369176),(439,7896044219949998620695),(440,15101288648),(442,76473265746556739791331473),(443,123709622509725),(456,103370795438872269179502607),(457,7708107968795989421022639869624376),(461,7600878292668978028559),(462,1139543212648308942),(464,1121523315909517519),(465,10551947481160811274251),(466,19647258430245742634549270),(467,19647110820264355939172366),(468,17614339990117581717137505338345668640),(469,15100780697),(470,7527100332376132337812),(473,9335174030111171772494),(475,98967590600871),(476,9335174025161289031864),(477,1121523865665241272),(480,1135044011470151880),(487,1040445326933483655),(488,986406529585971350),(489,3357676734178849406998),(490,8523413693231168536710),(491,1135043459364593742),(492,9150512907648506642489),(494,13892698187),(495,123709756276889),(498,13651113082135461191735),(500,136904298946720),(501,15705358542),(502,9187577550176100221080),(503,1058466323519627468),(504,123709756219537),(507,136904298823840),(508,117570471193471488694116358),(509,542278793642921171429886263318),(510,12175328519692063703115),(511,8670956121173276352647),(512,62476170250782487533876831007606669346),(516,1139539364089176271),(517,47524667728132812164930309793295630367),(519,7600923335263932358715),(520,119860593516682),(521,123709756743895),(526,117570471175457090184601610),(529,9150512881256066441231),(532,3579078221298600763418),(538,26296534919090934823247901),(544,1585320400450592800),(546,1121531011081502901),(550,1085491216999776401),(553,1585333595798102089),(555,1135039612953886923),(560,12470404365078758055954),(565,124528251295933721028591641),(566,1121523315976298665),(568,1121523315238363340),(571,1010270902270517678032560750642),(572,981902930159517831),(575,1121528813870309583),(579,819754099772031030),(583,5111761489374380171312191714361374),(584,3772978842397303845546134776184864),(586,4612231007314519752736),(589,792358098593123057195991621664),(600,74960485185573317100970048),(601,4612208495364301062176),(602,6490995069910590485377454237941792),(605,8855256894083166822423),(611,8670947113974021800089),(612,8671010165468853559449),(613,623991301299312499258460430386),(614,8855419042361449373723),(615,7932964726946336424000),(617,86744006617557646042390553),(618,39881018441144200543546180694014615584),(619,39881383675577488837484755915129937952),(620,9150598488137263218840),(621,1058472920723677391),(628,76170591763467142023053466),(629,1040449724912812182),(630,8855477611153751400601),(634,75264524642054431891218464),(647,1008911880251703329),(649,981903480452669641),(657,118211795427475),(658,1884387),(659,3579064710499651502097),(661,277330306866150144393750085666),(662,277331515939561726010775109666),(663,203424282624101),(667,3615971711097099403295),(678,7600761199081552486428),(684,2454431560583041301546289728946210),(686,224307486441571),(689,65289410557456870878118033),(695,1121515067961319577),(696,76171514195260714266558664),(697,1117020816129196200),(705,129207314800655),(712,75264635322574959376261330),(720,1058458625931321514),(721,9335169526511208865992),(723,129206509478086),(724,9335151511563211907253),(725,138554640253160),(726,1135039063399170220),(733,1819515829223211086),(737,235851351736394),(738,8265069192108837552161),(739,8043645190834743615543),(741,16643981342),(742,129207784562827),(750,940939006552381553329733787679),(753,136355146301553),(759,14362001441),(768,128656686366774),(776,7600923335263932129311),(781,37781108803955435071840278),(788,963870386419859479),(789,1121528813870399654),(792,14351864145614343323654),(794,14499438098204019736582),(795,14315123789751604543522),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,229256563990588),(801,8043618185727237677083),(802,3514655),(803,3547451),(804,4612172457220426514492),(806,837768498281513018),(807,3481873),(809,113643491624268673533354039),(810,3514649),(811,3547417),(814,503638508511075218679651362702857299361826),(815,3547421),(819,1121530462063755417),(820,3547423),(821,14499591230488700059682),(822,14647165183078376472610),(823,14794739135668052885538),(825,1783487032204247118),(826,71032730817082911062605962),(827,3186983),(829,19647221500728248306376718),(831,187),(832,111830250545357214578073655),(833,1085496718249287885),(834,26599578080275080573018134),(835,170980568399904),(837,3449143),(839,3547447),(840,1540350382927732823),(841,1445688469694636058),(842,3416379),(845,37783211994004011390222378),(846,711649014735487006),(852,3547457),(853,67133518578305132504567109716080394274),(854,27505792780095591362584602),(855,1765472633694765134),(857,3219811),(858,14942313105852063088706),(859,15052993570294320398402),(861,1670883296013762582),(862,1585333595798167584),(863,1121523315305160857),(864,1121523315976560841),(866,1040450275608043655),(867,139104396075184),(868,3187027),(870,1585329197751205905),(871,3383639),(873,3579078226250094084118),(875,3514711),(877,7890565457472423925014783756255249),(878,1540281106246066198),(881,1540281106246066246),(882,3514715),(884,1053968766440915078),(888,190221619224650),(889,3514721),(890,3252579),(892,1040450275608019079),(893,1080944184179867760),(897,1116998272919207993),(902,12214255646),(903,123617277192009961460531234),(905,1053922586415644778),(907,123709488177312),(908,14362820694),(909,16108044462),(910,4612095891077415190557),(912,3416435),(913,3449203),(918,11806208973589243494429),(921,3579028655864109285398),(922,35062206468091818094813210),(928,37783211994006760236449824),(929,1950094376806252576),(933,3383667),(934,94905288935630121780789279),(935,5829873731719403937820),(937,37783396371375504784556064),(938,3357699279667662995478),(943,7600923336367873310753),(944,75263048690874751508447377),(953,128655813328926),(955,131954281111616),(961,132506654941360),(972,3357676734178849406990),(973,6862873374452841963543),(989,4464634533428104454169),(990,1121528814138876109),(995,8855148809891133005857),(996,4612231004014038671389),(1006,409875399813152790),(1009,819735405792378934),(1011,837749804301860922),(1013,864771402066083904),(1015,927821796849270862),(1016,1121523315372531878),(1019,981864992377716826),(1020,1008886590141939808),(1021,792721505616273543),(1025,981903480452710598),(1027,6494042131851751071879),(1029,118211392684167),(1031,1134987379708313724),(1033,4612172442925231636512),(1037,104878779373510317423648799),(1038,8670902071378999722038),(1040,1116992771535577142),(1041,123615100291544634567647238),(1042,11806479223652350337056),(1043,122407096840658888262115334),(1044,1058459725644292241),(1045,132506252083360),(1051,65288488220254285113467015),(1076,103371201321342811081539606),(1096,4340945741489597362302450498011150),(1101,76473708761182573218447543),(1102,16108044494),(1106,8043744286519219970071),(1108,916151800548384049512738865168),(1113,16108044518),(1151,16108011726),(1152,16108011694),(1153,3383583),(1155,29622040279825436784189454),(1156,9150621011629736509529),(1157,11437373169657520209951),(1158,10551947470165694996502),(1159,1008911880251637793),(1160,113813010899089),(1161,190229135450194),(1163,3449209),(1164,3088705),(1165,72846488039983529633185824),(1166,8264979067335235330075),(1169,3088737),(1170,36574286124865180886564896),(1171,710606902247952746125117874198),(1172,8486484160886587252763),(1173,1585320400450224143),(1174,3088695),(1175,1044962122311000233),(1176,3383611),(1178,37781108803955435071840270),(1179,37783396371375504717447200),(1180,4612230989720454627360),(1181,86441553801713007995387935),(1182,708131022280062442320593084447),(1183,8855301932278463569979),(1185,11806461178465904492561),(1186,10551947470165694996494),(1188,11437526296992653131814),(1190,10551974489564368805902),(1191,2629947),(1192,1445688469694595114),(1193,309514328670813196232205615135),(1194,864759304619245632),(1195,7600923336368410181665),(1196,1121523864993988761),(1197,1139543212648317130),(1198,19647258394216945615552526),(1202,7969898772231695442056),(1204,176478126473248),(1206,3579024152264481882129),(1207,176480005750844),(1208,4612208471722317709344),(1209,3383643),(1210,29319808793404829107445791),(1211,2842939),(1212,2580767),(1213,37783211917454912755327005),(1214,70427898814747242390536340),(1215,127008023109834),(1219,3579064702805016444960),(1220,9335065931070697578586),(1221,3383607),(1222,36574286156372784414244886),(1224,2629943),(1226,3449175),(1227,1292580927314640918),(1228,26599578080272879938953242),(1230,2547999),(1231,26296202859679909463449626),(1233,1396148323769171990),(1234,9150593984536427307062),(1236,3416445),(1237,9150593972441799458873),(1238,14315123807345938333762),(1240,113260301787166),(1241,131955221053470),(1242,113262583488576),(1243,131955221332032),(1245,18136064257745605194104854),(1246,1414163272303042586),(1247,3416411),(1248,4543735176413940246811616043212814),(1249,1558295504687980573),(1251,4464503917492159569945),(1252,4543710409148386094868209466605594),(1253,131957100593242),(1255,616564265231091863081573466134),(1256,131957100101662),(1257,126457662914590),(1258,1035947767908458579),(1259,128656686170142),(1261,8486340029205837258813),(1263,19647110820264355939139598),(1264,571996609764109550677930729494),(1265,126458871267424),(1266,19647258443765338347929626),(1267,217903744039531901117022855194),(1268,16174620839),(1269,16108044391),(1270,8486340030308973068315),(1273,1396148323836420134),(1274,1860019085455581222),(1275,127007485730951),(1276,3039553),(1278,208915598876732),(1279,4612208471722317774880),(1280,3615971713845878472735),(1281,3039543),(1282,1058470171944280203),(1283,11806208973588706598929),(1285,4612208468973471481882),(1287,1135044010866049236),(1288,7018003432872562624201720816943114),(1290,1135043456143368222),(1291,129207314800782),(1292,455612715245090992391564951686),(1294,9150639008432972570679),(1295,1666400589724663858),(1296,1040455773166624934),(1297,1396148323836420118),(1298,1445687919737495574),(1299,188574029594674),(1300,1058470171944542378),(1303,1414162722278686746),(1304,1139543212648243401),(1305,1058466322848465038),(1307,1139543212648317098),(1308,203426093613106),(1309,7084369466306188484638),(1312,132506990731465),(1313,1499200),(1314,16175136817),(1315,136355147006072),(1316,1058466323049865370),(1317,136901546647641),(1319,127007486189710),(1320,9335137998015014060238),(1321,1013428127551529110),(1324,1040451375120064665),(1325,131957100380224),(1326,118211393175753),(1328,1013397887693037598),(1329,127008023109774),(1330,29319698112917294823981078),(1331,7121235930108675588232),(1335,37783396384898398025883670),(1336,8080642293663725174896),(1337,226507784814652),(1339,1058466322848080019),(1341,129207314800838),(1343,14462706763836066160646),(1344,120410617782426),(1345,10551929440923711389721),(1346,3357640720225304567830),(1347,309504657042854804172140847118),(1348,1121520016703504534),(1349,16926990841650492131688462),(1351,136905372786864),(1352,240186967199484584104573526038),(1353,16174096433),(1354,13873036977466138624049),(1355,8855301933380123099169),(1356,8301899611168835903519),(1360,8523382168583599734931),(1361,131955221004312),(1362,190773052850258),(1364,1139539913509396685),(1365,1139539913509298381),(1367,138554170261628),(1368,16926990841650492131721238),(1369,12987052816778052313120),(1370,129207784546474),(1371,4464521941236517888031),(1372,12617969311018801094687),(1374,37782916796561984915439641),(1378,13893189703),(1379,12765556774406822780959),(1380,6368939089060496851081444188414001),(1382,8486475169637500305608),(1383,7600896314770914394139),(1384,8855274911783164182555),(1385,1035945575932575944),(1386,869298093518168209),(1388,10551929453568162258970),(1390,26296202859679909463449614),(1391,1121523315976634537),(1392,29319661214943689786515481),(1393,128656686120984),(1394,1040455772629491847),(1395,1121530463808970968),(1396,1414224295265525810),(1398,810742502202261534),(1399,864790096045736000),(1400,1139539913509036205),(1401,9150449851753615007760),(1402,9150296712871999447073),(1403,129207784661197),(1404,1558295503815794719),(1405,8855301948774091194429),(1406,1040451375187288265),(1407,138553096478876),(1408,4612230989720118886429),(1409,1121516168412782793),(1411,8892141388779454971934),(1412,1085496717980590253),(1413,123709487783969),(1416,968379483605401633),(1417,131956831895610),(1418,132506990280809),(1419,26297162157928485549760526),(1420,1121528814205984944),(1421,128656686399546),(1422,932350686586437665),(1423,190221619224602),(1424,436892596644823057),(1426,8486367051903113371681),(1427,72846488039968136470396960),(1430,37781330205429911982964758),(1431,128658296782878),(1432,9150422813659485626426),(1433,60149335686491133622616095),(1434,4612231004015582208029),(1435,1139547611097555175),(1439,9150404799260976144438),(1440,1139547609419653289),(1441,114860719424487787185266717),(1442,1085496717511073962),(1445,1139544862318485692),(1446,103370795438902506085302294),(1447,17833722122367609568706582),(1448,9150593986729276547159),(1449,11806479192865622130720),(1451,3615971714397513334806),(1452,8634058125027780444298),(1453,1035926881885814886),(1454,1085494518957662409),(1455,113260167569436),(1456,277331515939597768003812868140),(1457,63140865388219903370051411937302478914),(1458,10551893412126692392977),(1459,1085496717980950733),(1460,131957100298294),(1461,1666395640714379335),(1462,136905372328105),(1463,1058472920455176397),(1466,931024605758134528723592339478),(1467,194072191795260),(1469,113262180835386),(1470,269902967976462551764787347462),(1471,1878069771875745852),(1475,1121523315238314134),(1476,940931153109909574208018931744),(1478,3039579),(1479,1058472920723611849),(1482,190773657018428),(1483,131955221282874),(1485,1585320401054588999),(1486,1711436585998180381),(1487,8633787881006215995425),(1488,9298240006267967209642),(1491,1139547609419391129),(1494,6715326496793754263686),(1495,8560329705974532849870),(1498,11806479192865622065184),(1501,9335174030110903435433),(1502,581900130853543210723604496545),(1503,124806650757288),(1505,1135039055613829232),(1506,37782510927659966658904096),(1508,26297162157915291007500302),(1509,11437373169657520111647),(1510,131953140301878),(1511,1044962122311327951),(1512,8671005662968670707912),(1513,1053941280395296874),(1514,1540340480075300951),(1515,927840490828922958),(1516,3039519),(1519,12654858277971051143182),(1521,94911671576630870917136428),(1522,131957100642400),(1523,8855446079355061403737),(1527,123617129618052973334986786),(1530,4612230986971608399898),(1531,1058470170803429519),(1532,120410415939723),(1533,1062978719373934731),(1535,1121530462734844057),(1537,136904768684089),(1538,1121528813870317752),(1540,123314123386405015691821122),(1542,1080962878159519856),(1543,13651032017342168522807),(1546,1139547611097522381),(1547,10551974491763392094230),(1549,128658297012282),(1550,864778000343957537),(1553,981883686357368922),(1554,76473708761182573218447534),(1555,9298140900131283918875),(1557,72846414748459278966317232),(1560,7896044216647773003834),(1561,1058470170803470504),(1562,138553901826172),(1563,11585046203638290464813),(1566,138554170458236),(1567,1035907084434268175),(1568,128658296766492),(1569,128658297274458),(1571,131956832206944),(1572,9150666047630171045977),(1573,9150593984536695742522),(1574,981871590654828571),(1575,12987016787981636984849),(1576,136355549855864),(1577,864778000075071521),(1579,1080990364205138054),(1580,16108011703),(1582,56825306493165181198278796),(1583,58034269170230913495998497),(1584,1139539912234213546),(1585,1139547059864403996),(1586,128658297061440),(1587,74962293200719308108980422),(1588,4612208471722250666016),(1589,183),(1590,126457663143994),(1595,118211393167499),(1602,1558295504352665631),(1603,9297870661063897899023),(1604,3357676749022323531798),(1605,8265123235304366096417),(1606,8634085138376321482785),(1607,235851351736346),(1608,123709487841433),(1609,1139543211977072800),(1610,128656686448704),(1611,128657491869786),(1613,126457663193152),(1614,126458468614234),(1616,75264524651112766155096154),(1617,1008911880251736097),(1618,128657894522976),(1619,1085494517279613073),(1620,65289927079803932852248712),(1621,37782289440626992230948878),(1622,3894655970672827581642032573849633),(1623,777474102996887604790609461278),(1624,9150593972440189042721),(1628,106396024100590125949640730),(1629,8782716688776668839248514517295126),(1632,193),(1633,96768433111182),(1634,309512515282083774287235506190),(1636,10551803340134145040398),(1639,113812742463633),(1641,26296313544650700127199261),(1642,26296313544650700127199258),(1643,1558295504688332826),(1645,16174686377),(1647,131956831944768),(1649,159),(1650,27506272395444807218233375),(1652,1414190210337841178),(1653,12885426230),(1656,27506087995559712257204238),(1657,16175169709),(1658,12987052816778589241376),(1660,36573585103541737924001824),(1661,864778000343892001),(1662,4543735167950094139679592352579614),(1663,3357699267020460384278),(1665,8043600154838469697559),(1666,9150422813657874776121),(1667,8043708259925788049435),(1668,9150449851754554531870),(1669,9150666030035837517881),(1670,1932061834408574990),(1671,96718677800160054364004384),(1672,8356976724428044529208138765180960),(1673,136354878570616),(1674,27506272463000450896314394),(1675,138553901154417),(1676,138554573111420),(1677,8486322015906839584791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d40c184fb15f5 0x1bdc354884510ee 0x182a0bfc8f70d7a 0x1e3a20fc90b125a) (w 0x233c0db88b115c2 0x13bc59088ce896b 0x2b4403a893511f2 0x217c3d9838b0fae)) (q (w 0x13ce0d1876d113e 0x1f5c46780f912d9 0x68c27981cd03be 0x227c004876d1432) (w 0x186c3d941cd908a 0x186a0efc1a303b6 0xbcc279c7b302de 0xb0c0ef8137007a))) (q (q (w 0x2400680cf0192 0x7940bf41378fae 0x1d840b788cf075a 0x9e427d818b1502) (w 0x1f5c07c813711f2 0xb0c02081cd0716 0x2400680cf0192 0x824422885f01aa)) (q (w 0x31ac04782cb05b6 0x2f9c0ec41379162 0x6ec3d984f1119e 0x1a344c586f30d3e) (w 0xdf443b830b05ea 0xb0c42284bb011e 0x1e3c458889f10be 0x4de0478387026e)))) (q (q (q (w 0x2400680cf0635 0x4da0ddc04101aa 0x3406780410636 0x22ca09bc0d50012) (w 0x73602080d51492 0x76652483870e35 0x77e27d85a915f5 0x41c3c781dd0759)) (q (w 0x1b044678c4911ee 0x41e45882f309e2 0x5fa0eec4f30fad 0x1b044678877036e) (w 0x77417984f1020e 0x1f5c07c8a8110be 0x41e45881d9108a 0x2b4443b8d0b0749))) (q (q (w 0x8342d481df007e 0x3e408388f909f6 0xb6c047838b0fae 0x76442280830596) (w 0x33c06482c3039a 0x29241098009001a 0x22c406a8041026e 0xf0c144403f8376)) (q (w 0x6dc1bc88768107 0x191c57440c98fae 0x23e4393858906ba 0x9e42f287b3084a) (w 0x2e3c29082f3047a 0x115442f800d0cea 0x1c6a067c4e708ce 0xe1c02080d59492))))) (q (q (q (q (w 0x1c6c0678a48820f 0x33e42f82c70082 0x135c181813d0871 0x2343b681b515ba) (w 0xbcc278843b119e 0xbb41c587d709ce 0x5bc5628b16826f 0x32c22a84e7026e)) (q (w 0xe2c3eb84691162 0x10ea065c04101a2 0x2f34065806f09ce 0xb1c1c1885e8197) (w 0x32e0658387108a 0x29ea068cbc311ed 0x1c6c09bca171666 0x6ac0b7413d88aa))) (q (q (w 0xe143eb813d0192 0x211406584691162 0x33c48040c98702 0x3240658389108a) (w 0x2438d8a170132 0x1492004c0cb001a 0x32c0068675019e 0x32c38d40998192)) (q (w 0x5bc56882d6819f 0xf141bd82f310ee 0x22c29288450646 0x19d404c8a7b00de) (w 0x240678577142e 0x3423380cb0192 0x22e02080d50013 0x1b0417940998716)))) (q (q (q (w 0x32651188b31a16 0x292410986970d16 0x217c17680410012 0x1a2406440cb81ce) (w 0x1040048a490426 0x326073885f05da 0x21dc1ab857b0c49 0x292447884fb11f2)) (q (w 0xd0406489a910be 0x21dc1ab82c70196 0x10400484fb11f2 0x6bc59640c990be) (w 0xb7c01f40cb81d6 0x32e18580ca807f 0x32406b80db0f1e 0x2643eb885f10ee))) (q (q (w 0x13ec47c82ed007e 0x22c1be80410012 0x3265688270807f 0x1a64276864502d9) (w 0xdf443b822d1166 0x5bc56880c90f1e 0x2643eb803f0f66 0x245248213058e)) (q (w 0xfe045885f0082 0x2401f81071089 0x22e0808328807f 0x292438d8383007d) (w 0x23e2004c0410012 0x217c27881dd09de 0x211416380f90cfe 0x1f5c33f885f18d6)))))) (q (q (q (q (q (w 0x10b44a6403f9162 0xdec42284d509a6 0x12d45f381b110ee 0x22c43eb889f0f1e) (w 0x13ec5074099919e 0x23fc17983b10aca 0x25e411640cf8012 0x33c3d940d5982e)) (q (w 0x31241be887701aa 0x217c16388cf093a 0x23c45880f90cfe 0x65421684d4819f) (w 0x35e07c8927036e 0x10ac2168bdf0915 0x35c1be8876820f 0x22c43eb889f019e))) (q (q (w 0x24047803f119e 0x33e5cd848a807f 0xfe01f8c6b1089 0x124c26080d1034d) (w 0x32427d82f3078e 0x22c079878f108a 0x23fc0478a8103fa 0x104006803f08d2)) (q (w 0x363eb867f0012 0x3201fca250e59 0x25a45a9404199c6 0x32639083e48117) (w 0x32a412087170085 0x217c2668b4e8087 0x27e04f817a81a3 0x18e206bc101092d)))) (q (q (q (w 0xc31d40f38006 0x5b600186b4827b 0x1ada0b7c0031359 0xc318417b8006) (w 0x69e001863482ff 0xea20d5c003104d 0xc41141bb8006 0x7660018558839b)) (q (w 0x2ea0efc00316c1 0xc20e40bb8006 0x82600183f883cb 0x2d8a0afc00302bd) (w 0xc0ac420d8006 0x56001801482b3 0x482120c0031811 0xc03d41218006))) (q (q (w 0xe00186da80f7 0x1bea138c9030325 0xcf438c42898122 0xce1c180328587) (w 0x25b2165c18905c5 0x6c457042d7836a 0xb7e54c890e85b7 0x2b62171c09117f1)) (q (w 0x1f6218dc0f9132e 0x2da2191cd0919fa 0x1ec219ec9d101f2 0x1b343ab435d8b5e) (w 0x23a1bcc8451076 0x25440542e385c6 0xe0e1868b748703 0x2a3a0eac1d507bd))))) (q (q (q (q (w 0x1d343c2438581ca 0x16e456743898f26 0x31b44f283a993da 0x25445da43ad9936) (w 0xd0402783428763 0x233c19d878e809f 0x1f1c54b81b7035e 0x8f21a1c8770fae)) (q (w 0x2e9c2fc8c0d0ade 0x36c01b86fa87bf 0xfe60ed813b027e 0x34220ec693072d) (w 0xd1a215c30b01d6 0x198c0e386950afe 0x12d6531871888cf 0x133442f82c7133e))) (q (q (w 0x134e02581f28977 0x318417b83df0c2d 0xf7e2928af1048e 0x1c6407384c507f1) (w 0x1a643228ad90322 0x23e412e83df068e 0x217c163835715f6 0x10ac3c78525099a)) (q (w 0xe341768d0b0606 0x11423286fa89ab 0x1ec4148497047a 0x3c42628b030702) (w 0x64400b871901ce 0x1a64322819315b2 0x217c40284d5137a 0x10ac3c78427099a)))) (q (q (q (w 0xe341768d0b013a 0x227226ac8eb13d6 0x1e3c10988b309da 0x13344cf87190856) (w 0x11da26bc85f058e 0xe8c218813d021e 0x64c00b82c70b72 0x135200bc19101e2)) (q (w 0x1db400b889f14c6 0x23044028261052e 0x1bc08f86970e46 0xe541828ad90e32) (w 0x64c04789310d3e 0x10744de86990c8a 0x79200bc4cd10be 0x18dc150810f80e2))) (q (q (w 0xe541848305002e 0x191434f81930322 0x26f420e86991262 0x133442f880511ba) (w 0x1c41fc876c802f 0x39c0f284c5008a 0x64c56c81910e32 0xf7c47f413d900a)) (q (w 0x197429c878f1202 0x198c34a8721068e 0x342c1868637027a 0x201446e83030612) (w 0x1e3c26682c705da 0x2bec1a983510856 0x5c1ab88f9071a 0x189209ec85f0aee))))))) (q (q (q (q (q (q (w 0x23da1c6c35b19d2 0x5fc31b43df8b66 0xe2c1be850e87f3 0x46e047811b0a22) (w 0xdf63f785b30df5 0xe2e2888cc10149 0x1aea23bc3c50049 0x13562908c0f08b6)) (q (w 0x20604089f718bd 0x2020f1c1e30fad 0x32b2040c38b19c6 0x10cc48344e7810a) (w 0x10ce29080f909aa 0x68c62f80630165 0x78c15884e7063a 0x1714047838b0b66))) (q (q (w 0x201c67185110102 0x16cc04781e30562 0xe2c0d180810b8a 0x338c288811b03da) (w 0x212c0db87c08103 0x1f6c0db887a8237 0x201c0318c5e8717 0xc7462981a30166)) (q (w 0x18e288890f09ce 0x2c7a18ecbbf1865 0x2fea273c34512ee 0x2f3c557425584aa) (w 0x183430585570bd2 0x13ce109898b0e5e 0x219a27ec53f0bc1 0x13fe1ab81570852)))) (q (q (q (w 0x140e44985b31181 0x228a283c0eb1561 0x141a285c8f90b66 0x47a28ac2c70622) (w 0x65228ec9bd129e 0x14640b7842d03ca 0x14c632286f30882 0x1cdc1cc852b0c11)) (q (w 0x212a299c5310d4e 0x3f229ac86b02ae 0x25144868079034e 0xa8c48740798746) (w 0xdc13440fd854a 0xac403142698212 0x11a40b38a4880c7 0x2b605687868547))) (q (q (w 0x163db80050f65 0x2da29ec3df1141 0x13145d341318262 0x1326264805a8a7f) (w 0xe626181090071 0x287a2a3c3c70479 0x23a270c4e1171a 0x96403380b1010a)) (q (w 0x243c01b8ca30346 0x2c1e48964810b 0x2e0338065047a 0x68c01b802d0161) (w 0xb428f890e805b 0xb66718cc10346 0xb4058c51f0a1d 0xb66718cc10346))))) (q (q (q (q (w 0x338c66081a30161 0x83c0c080388163 0x4e4070800a8073 0x243c01b8269027e) (w 0xb405881090072 0x2e6718cc10346 0x68c005851f1945 0x232a005cce31982)) (q (w 0x46c42a402d964a 0x12fc6608084806f 0x6b2005cce30016 0xe62878c1d043e) (w 0x2e6718cc10016 0x216287821f1839 0x233c2b083c707e5 0x143c01e85b313c6))) (q (q (w 0xf666085c5121e 0x16cc0f18063011d 0x33042e2890f007a 0x143c17984f904b2) (w 0x328c00581a105c6 0x9642b1403d9982 0xf408080db05e6 0x243c651850f09f2)) (q (w 0xe2c469403d9982 0x2c6278803c80c7 0x42660e83f119f5 0x338c01e80b11982) (w 0x2c624e805a807b 0x1f0208dc47b0479 0x21da09cc79f0352 0x20464a413f8b66)))) (q (q (q (w 0x56e115815a8303 0x46652983c30231 0x68c0d68c91121d 0x23404741a19982) (w 0xe2e019808e84d3 0xb40d085b10686 0xf266608ce30446 0x323415885af0685)) (q (w 0x23c04688290166 0x12e411e80670346 0x12fc65181a10986 0x2146718cc10792) (w 0x2166718cc10342 0xe20d0caf510f1 0xf265858ce31982 0xfc6047838700b1))) (q (q (w 0x16e401643f3858e 0x33041e484b98b8a 0x3232042c08519c6 0x4413a85b70b12) (w 0xec069818705c2 0x68c65484970276 0x33042e280db0202 0xac4140401199c6)) (q (w 0x25fc2e285b30686 0x44069c08f1982 0x19c212842112fe 0x148c671820f047a) (w 0x130c2b14011810a 0x4606d81010022 0x4448784bf0085 0x338c0058cc10346)))))) (q (q (q (q (q (w 0x338c6608b110202 0x462d988ce8017 0xfcc5fa40438782 0x6dc0ab80431962) (w 0xdc1ab85c51916 0x16c57e831f00c6 0x88c6518085007a 0x275a01eccc119c6)) (q (w 0x2c01e87cd0102 0x338c111808500b6 0x604436403d9982 0x3304111800b007a) (w 0x23a005c08500b6 0x16cc2e2403d8552 0x243c19380d28087 0x330400584bf0986))) (q (q (w 0x338c01c808519c6 0x1822005c67f1982 0x6cc68440398726 0x338c646406795e6) (w 0xec05b40818a22 0xdb41b48bd30572 0xee0c281a30102 0xe7c15682bf0e35)) (q (w 0x1945e9832b010b 0x20401d8ad50346 0xec0d1808480cb 0x4d453340b78102) (w 0x20dc02b871281a7 0x68c62e80d30166 0xcac5e982b300ca 0x20401d8ad5016e)))) (q (q (q (w 0xcac5e982b30262 0xec56a81a3016e 0x210a02bc0650102 0x31740a1837b0152) (w 0x1f5445f80f9010a 0x317442e816102ce 0x19402b80db02ca 0x2c2f781a30076)) (q (w 0xee040837b1086 0xec3c681b10ee5 0x6d43b9403b8102 0xee040803b0ed6) (w 0x20401d837f173d 0x1af41ac815a8077 0x1bac4de838d05f2 0x240c34a89a90d16))) (q (q (w 0x2b644cf86630cca 0xbe202bc2c701f2 0x240c4c582eb0032 0xf34389406581f2) (w 0xb8c24b849908d2 0x1cbc54a82308103 0xbb4511898b0d3e 0xec08888f10c06)) (q (w 0x48a042ccc110ea 0xe1c03f40a98a72 0x2ce2b2827880ff 0x2de49d8bd90d01) (w 0x14da069c21d011d 0x230a06dc31b0a86 0x12c443641318dba 0x6ec5b586e2826b))))) (q (q (q (q (w 0x1d2c367845b0bd2 0x146a09dc5170dd6 0x249c13b8195085a 0x26541c1848882b7) (w 0x214a0b0c9170d16 0x55400a41658da6 0x19a432b830b1506 0x212c3f288570d52)) (q (w 0x1b7416886d9105e 0x1a7c00a418181da 0x262c0a986550c8a 0xb1c5118ab10d1a) (w 0x21ac41c88530616 0x3b40c087f51172 0x3b60b28854802b 0x2f5c0b185b31819))) (q (q (w 0x6065b6808e82cb 0x61610d80f30cf1 0x177c163845b10a5 0x247445b41b18bc2) (w 0x8761c78ac8836b 0xd4c05e42239446 0x3dc079817f0406 0x1aa43348943032a)) (q (w 0x146c0a781530dee 0xe6c3ab84470a4e 0x8c641a87e1107a 0x312c427815b1095) (w 0x28403d427581f2 0x53c0a9839919ea 0x2ac435186ef0036 0xf6444881610d0a)))) (q (q (q (w 0x3e40ad87ed1142 0x33d2140c2c7008e 0x732083c277020e 0x2ed420e869f00ca) (w 0x2fe1ab82c7017e 0xf4a0e6cc4b01d9 0x5840984147828e 0x26544348131932a)) (q (w 0xaa607c8cfe84ef 0xab616189a516a2 0x1a8c687849b1189 0xb4413b88c310d6) (w 0x2ed213bc2c301f2 0x1aa434786470446 0x183449689f28447 0x36442042b38aae))) (q (q (w 0xae607c89a281b3 0x4ec17383570fd1 0x1f5a09dc4a30bd2 0x1f0c3ec8d090222) (w 0xb0e07c82d0857f 0xb4647685b511e5 0x346c07c85b51085 0x69c53f432b965e)) (q (w 0x20e44e1879c834f 0x3e40a3436980d2 0x2c7a0a3c8470f6a 0x51c1658169172a) (w 0x1a43ce414788b6 0xdb61ab8b350a3a 0x1cd21bdc5e90e69 0xb2c1e9437f86ae)))))))) (q (q (q (q (q (q (q (w 0x230c18684348707 0x1eca1c7c8390f52 0x16bc47a435d86ba 0xd54191439391f2) (w 0x8c442343238f86 0x1c64418882f134a 0x1f64543876e8463 0x2ddc35e439f90c2)) (q (w 0x2f60bf80bc8793 0xcc21f9c3550a39 0xd5c4de442d8b2e 0x10d643c884711f6) (w 0x1e12244c3ab0575 0x4540d784b18756 0x234208ac86b0312 0x12ac298451b8852))) (q (q (w 0x1bcc28b84530746 0x126c34f86a71206 0x16dc42e87e510ae 0x12bc25585328747) (w 0x3ec1af836102aa 0x218c2f489ff0852 0x2184417834b0746 0x215442b87e51096)) (q (w 0xc7a1d1c5bd0a72 0x1e1c38c87ab14b2 0x147428a843306aa 0x109c52884291076) (w 0x10a4652443382ae 0x10ce0ab84270866 0x10cc229c42910d9 0x31ac1d181570a36)))) (q (q (q (w 0x14c60ab84288867 0x20ec299c3570a39 0x114c0ab853111a6 0xe8c0ab84330a36) (w 0x10bc5e443a398d6 0x3e440d84e50862 0x116c0ab838700b2 0x2c2f780371962)) (q (w 0xe8e04781890746 0x182430587050499 0xa5c14d89170cd6 0x5c44ef8665058a) (w 0x87c3ac807516ca 0x1dec15d87bb0e32 0x1f9442b85bd0756 0x87c580879e843f))) (q (q (w 0xd2c1ce88630bd2 0x212c430885d105e 0xe8c2db84270a72 0xe74523421f98d6) (w 0xb161d5878c849b 0x180450e8515015e 0x16dc213824d073a 0x251421884e2815f)) (q (w 0x10d434c86450dca 0x19a403c424d82ae 0xdb45ce845f0e92 0x1f84424879d028e) (w 0x55c18c830d00d2 0x1e740618cc480f3 0x14741ca87e11092 0x2ac20a3c15702d2))))) (q (q (q (q (w 0x51c03482c70912 0x55c2db85bd00f2 0xeac3d04079849a 0x21ec28a87c90efa) (w 0x2bc12680791062 0xe8c635821f02ae 0x68c22682de80f3 0x23c0c483a300f2)) (q (w 0x215413a871880f3 0x1ea4275831e815f 0x8b407388a5042a 0x262c4988a2313e6) (w 0xc34163849b0d3e 0x17a463441479072 0xc340a388c5043f 0x230c42983871072))) (q (q (w 0x62408a8c8a828f 0x21ac64b8147022b 0x1e6213808f00f2 0x25fa0a3ca4104a5) (w 0x93602d8a31064e 0x228a13ac0b10e31 0x213c45088351a1e 0x1d0c393432790ce)) (q (w 0x26545ea8438873b 0x2514678866507ea 0xcfc1fc43a388b6 0x1a2c34f83470496) (w 0x198c33289030d2a 0x3d40788945074e 0x2d7418f424b9562 0x103c38c842d0426)))) (q (q (q (w 0xf64163851d133e 0x213c68388a1106a 0xcfe03c818910ce 0x312c59883ab0665) (w 0x1a7c35181311206 0x2184417849b01f2 0x6ea098c7191096 0xb1c41d8333934a)) (q (w 0x1bd40fb853703ea 0x15dc2de85390ce6 0x4c40a3824d08b6 0x1e42cb824d0e32) (w 0x30aa098cc6b067e 0x29141cc4147833a 0x5840d286a30aae 0x1c6407c88611896))) (q (q (w 0x51c38c845b0812 0xcfc425882f0696 0x676098821318d6 0x119a0d2c213028d) (w 0x23cc49e82c701f2 0x55c4688879108e 0xc344e441f588b6 0xfe64d284a3058e)) (q (w 0x1bc11bc2370879 0x55c0c483f90746 0x128c16143a388b6 0xe8c418886d085f) (w 0x69438c840903ea 0x31ac19f8131033a 0xe1c28e88348263 0x2284451808f06ae)))))) (q (q (q (q (q (w 0x624433884f1a0e 0x96420a852c833b 0x3ec1af8d05062e 0x215425982e704de) (w 0x16f402d82ab093a 0x6962bb88610fca 0x1f9442a8c4b0375 0xdbc53741f58e32)) (q (w 0x7d41d5877b1a0a 0x1c6422d897b0f3e 0x14e40c48577034a 0x7320d2c8610bd2) (w 0x25ec3bd879f0756 0x1c6422d87bb01f2 0x6942f48213028e 0x212c430882f10c6))) (q (q (w 0x31ac03c8131033a 0x69603784b4828f 0x1a6432289451276 0x7360ab8847086a) (w 0x1df20fac4c70f25 0x14540fa8533098e 0x7d602d83cb006a 0x2124163830d133d)) (q (w 0x116c0ab83a306da 0x20c405b887a84df 0x252205bc71904de 0x1ce2137c30d09e6) (w 0x298c303806f0626 0x155c137887b0bd2 0xb1c5108bcf042a 0x7d424e80350426)))) (q (q (q (w 0x55c0e680b700b6 0x4c40ce8c6b028e 0xf1c012413180f2 0xc7c0cc8476804b) (w 0xb2c0b483a4828f 0x2ed448c86068333 0x175c2e882950aae 0x2a4c303419d8bd2)) (q (w 0x1d143548917176a 0x6742c686210e92 0xe3a0cec5e906ae 0x1c645a884a90962) (w 0x1e4449824d04ee 0x20e4461886b10a6 0xaca0fac13118d6 0x28845e7849d042a))) (q (q (w 0xf8c200424d80b6 0x22dc5a8865319ea 0x9be461830d0fea 0x9bc1d5846b0f09) (w 0x1cbc08f839906a6 0x1a344c586f30d3e 0x93438c838f1216 0x16f429c81f50426)) (q (w 0x230c18680791126 0x31ac41c82c710d6 0x22920fac13110a6 0xd5c59687530162) (w 0x1e444981f5118a 0x31ac41c830d10a6 0x2c6098886b1186 0x255c2e283ab0c21))))) (q (q (q (q (w 0xfd448841318312 0x6d440d8cd7103e 0x68c64980371962 0x4c40c482df022a) (w 0x17bc635805900f2 0x7d605881b70016 0x18c0da835706f5 0x17bc0c480371962)) (q (w 0x1dea137c1b70016 0x9bc10381a1156e 0x2c2f781af03ea 0x4c40c482df022a) (w 0x2c4635805900f2 0x1bc1de8bc88343 0x335c1fa843b0872 0x14d442588791036))) (q (q (w 0x4c408a845b0342 0x31ac02c80f900f2 0x1e6058800b0bde 0x228c24e8afd063d) (w 0x14cc088840f0e32 0x20d41ec851d0386 0x55c298889f1142 0x2c603c8c6b172e)) (q (w 0x2c4008c0111129 0x2c603c850300f2 0x14cc49f850511f1 0x2e5c0ab88450a3a) (w 0x16cc03c80b118d6 0x228a08ac07907be 0x1474299840f0a0a 0x55c08a88a1106a)))) (q (q (q (w 0x2c403c8c6b172e 0x312a058c0790a06 0x19b208ac49d00b6 0x1db41d386730536) (w 0xd44046806f0aee 0x23c25d84d706a6 0x133447b8d0b0a3a 0x211442f880511ba)) (q (w 0x2c421380790a72 0x44442a41a198d6 0x7d608a88610696 0x19a44a2810f1219) (w 0xb1c31b865d0e4e 0x267c0d283a6821f 0xd4c1a8810f0612 0x55c29c829f083a))) (q (q (w 0xab4161410f858e 0x23453188470e32 0x73430e810f0ede 0x16bc4708809108e) (w 0x31ac0d081f5011e 0xccc38c41a58162 0x26ac3f0803500b6 0x9be2138539061a)) (q (w 0x70c13ac2750221 0x20ea13bc7570eca 0x1c641fc80f9189e 0x240c379890d14c6) (w 0xe9c34f86a700de 0x9bc13b829f0732 0x9be0fa81570312 0x1c644d2845b046d))))))) (q (q (q (q (q (q (w 0x9de0ab830d14c6 0xfe416181111075 0x23413b8a630e32 0x7d40ab81a504de) (w 0x6240d085af011e 0x9d20d2cc6b0162 0x22dc41c81c3061a 0x1e40d288c31182)) (q (w 0x43a0d2cc6b0162 0x218440488e10b5e 0xaec55841f5908e 0x1dbc0c5870304df) (w 0x55c163861d03ea 0x7364308847039a 0x123401084a7034d 0x2f2c55c815502a2))) (q (q (w 0x1c6422d8ad901f2 0x240c4c586cf0556 0xa7c1cc81250d3e 0x69e3f284270a72) (w 0x1c6422d80f90ea9 0x10f453183f5077a 0x69c3ac808d1222 0x1e4417834b011e)) (q (w 0x31ac0d281a1039a 0x12435041a78162 0x1e741aa8a070093 0xc345798069053e) (w 0x16bc0ab81cd084e 0x12fc163826e83eb 0xa12137c05b006a 0x1e7414f83550092)))) (q (q (q (w 0x33540ab80690eae 0x16bc0fa826f0e32 0x2122024c157084e 0xc6c1b68b3f0316) (w 0x1c641de845b046e 0x23c0468a63087a 0x7340d381570092 0x69463580b10342)) (q (w 0x262c4528a228093 0xe644e5869f0556 0x1a641c88c1053e 0x78446289890f09) (w 0xef41c78b2d138e 0x298c21e8719114a 0x23c0348763011a 0x214c4618839061a))) (q (q (w 0x2c463581a50092 0x6241a1404980f2 0x10a034c04900f2 0x10e03480490312) (w 0x62c1eb837f1145 0x55c2d989570ebe 0x2c2f7818916f6 0x10c63580590a06)) (q (w 0x10e024807900d2 0xfd436b808d1699 0x288c272868d011e 0x1644d580f91036) (w 0x243c0da845b18d6 0x62401b8cb11916 0x12400581b70bde 0x81c3c740698086))))) (q (q (q (q (w 0xcec3bd40b1952e 0x280c454418b8eb2 0x6b403382451446 0xb1c00585ef0346) (w 0xf14107406780b2 0x23c033808d087a 0x16407c874f0316 0x6cc2f7818918d6)) (q (w 0x12400581af0352 0x10e0348043084e 0x21d421784c90e31 0x20c428a877d0b5e) (w 0x14d4435886d1486 0x322024c9b51096 0x24ec4cf86630c0a 0x21d415587190586))) (q (q (w 0x290c41882c70b5e 0x14d443589b50092 0x10c52140499096 0x1a6488890e80cf) (w 0x7dc4858bef0e01 0x1c9c1ad85370d1e 0x17a434087350b5e 0x24440d6824510f6)) (q (w 0x335c04783f500d2 0x19c02c82c71036 0x2c2f7845b136a 0x21e443b80490346) (w 0x21bc43585351096 0x14e40c480430fd2 0x18f4120404380f2 0x19e04a82888093)))) (q (q (q (w 0x1a633189a90c45 0xe6203cc9690935 0x248c30440c992d2 0x12bc1af852b0a32) (w 0x32414b89ff124a 0x1f9429c88630bd2 0x213c223834b10c2 0x1d64223807910aa)) (q (w 0x213c430882f10aa 0x318a0c5cc6b0b7a 0x6863b784230cf6 0x13ec3ce854d00f1) (w 0xcc42a6407986aa 0xbd20d2ccc90a32 0xb1c186851d031e 0x3d407941a78736))) (q (q (w 0x1bcc0d381a48367 0x1a7c35389031316 0x6842cb8079072e 0x1d427d89c0834b) (w 0x6240d288950eca 0x175c14a818b18d6 0x18203ac0430b2e 0x28c220864b04ca)) (q (w 0x193c37981e50682 0x1a9435381531262 0x2ed41cf895d0d3e 0xb1c223867b06ae) (w 0x211c3b7842311f6 0x322030c1891012 0x28e4248225061a 0x2ed4064c63f0d41)))))) (q (q (q (q (q (w 0x18405181a586ae 0x28e0a781b280c3 0xd5c2dd8931009e 0x1a7c1638533165a) (w 0xc9c41a83d91146 0x14e403087ed1142 0x19140f28002809f 0x87418286990c6e)) (q (w 0x19f2030c29b052e 0x3d4049c09301e6 0x1845968953034f 0xa5c1cf8153029e) (w 0x1dbc21188fb058e 0x6244708809108e 0x1aac50181268367 0x11a440741cd8cf2))) (q (q (w 0x149c24e86f9092e 0x734079804502a6 0x1c6407380f101ea 0xa5c14d8add1516) (w 0x23943b882c7061a 0x78629c8849101a 0x7d624c83c705e5 0x8c44d283150ea5)) (q (w 0x3324073879d03ea 0xd43ab806916ca 0x62c1ab8c6b0086 0xc344ff40698bd2) (w 0xd5c2f48069044b 0x13c0d9804303c2 0x31ac0c580750b7a 0x63c59640698aee)))) (q (q (q (w 0xe6c643830d0a66 0x13c0d9818900d2 0x31ac0c580750b7a 0x54c05140698aee) (w 0x228c2998b2d0b76 0x1a43f6883507b2 0x15dc29c804f0366 0x1d40c58c6b0b7a)) (q (w 0x234c4d5821e809f 0x1d4027806991a2 0x9e2027cc6b0316 0x31203ac5971482) (w 0x5b40b786ff0d92 0x182c2208ab30956 0x12143a589170de6 0x2bc34f86a30d4e))) (q (q (w 0x10c26e85390732 0x17a442a884f10ae 0x201c3f340a390c2 0x57c02281fd08d2) (w 0x13740b4836303b6 0x32e40a188630fca 0x3c407a80eb0ef6 0x263433286ef01ce)) (q (w 0x8cc1148609122e 0x2742de808f0542 0xd7c14a87e510ae 0x2bc49c886306c2) (w 0x1d443185e90146 0x2184417834b10aa 0x31ac0218577109e 0xac43634045809e))))) (q (q (q (q (w 0x110c0ef4075811e 0x204c28c847504ce 0xd0422089870c46 0x1a9c49889a90de6) (w 0x15dc5da869f0d42 0x1892051c357058e 0x24c4150873f04da 0x15dc117821d060a)) (q (w 0x9840d340af86ae 0x53c0578953165a 0x28c163857702a6 0x19143798cb8815f) (w 0x238405784350d32 0x228442388fb1012 0x7d435e8718815f 0x1e74495819501ce))) (q (q (w 0x191c3798345028a 0x18843a487470cd2 0x8bc150826d04c2 0x3244128bb516a6) (w 0xd442483570bd2 0xbca062c83d0fc2 0x39c38c87b709d6 0x288c485822d042a)) (q (w 0x1a7c4c589311292 0x32618682c70732 0x24ac54580e703e9 0x2acc20081eb093a) (w 0x1a344c586f30e5e 0xa84119822913e6 0x16f429c835306a2 0x203418682c7013a)))) (q (q (q (w 0x57e0a287b711ca 0x8a413080f30399 0x25245118341003a 0x47c34f898b1262) (w 0x14e40a9814f02be 0x203418682c70aee 0x1dc049415f91ca 0x191434a8193145e)) (q (w 0x8a44f9868d0d12 0xd4407880f50542 0x57c28e8ab106a6 0x15dc40688e50192) (w 0xc34163809d0b7a 0x2bc062830d043e 0x13c04e804500ea 0x1de02185bd18d6))) (q (q (w 0xf641eb8c691145 0x13c022807500ee 0x11403a806918d6 0x2e5c022cc6b009e) (w 0x62427d8ad0809f 0x147427d893e80d3 0xf7c021884500d2 0x13c0228c6b0b66)) (q (w 0x8b427d87a480d3 0x103a03ac2c71262 0x1d434f811f09f6 0x22840478387106a) (w 0x1a6027804300d2 0xf7c685821f11f1 0x13c0228c6b0b66 0x16fc5bf407580d2))))))))) (q (q (q (q (q (q (q (q (w 0xe1c19381030d42 0xf5c4518357011e 0x1140348075113e 0xbcc3da4045809e) (w 0xb1c38c80f901aa 0x218442388d109b6 0x10c20382fb18d6 0xbcc0b4404f808a)) (q (w 0x12540c1884880d3 0x9e438c80690946 0x101c17d8c6b09b6 0x13e02780450086) (w 0x1a646980f91659 0x26ac26d82790e32 0xbec02788551076 0x31ac0218045080e))) (q (q (w 0x13e22a8136808b 0x175a03ac0f902c1 0x1de2cb85890506 0x854393868f010d) (w 0x12642a985e101ce 0x130c5ae83c70a42 0x2ec3d082f30ac2 0x1fa403b887b0bd2)) (q (w 0x212c41882c710de 0x299203bc8790086 0x3e41fd814313ce 0x4d403b87190946) (w 0x6240478a431062 0x219c43688790086 0x11a43f54077808a 0x964267802f092e)))) (q (q (q (w 0x128c07c8106805f 0x20c409a802f0e32 0x1dc202840d1486 0x21b443c80430312) (w 0x219c09f804510ce 0x114521402f808a 0x50c562899880ef 0x1c6425180f907f6)) (q (w 0x21e403b883109b6 0xbc203804510da 0x104c012402f8086 0x108c49a402586e2) (w 0x13bc65387b511f6 0x1472022c37109e2 0x218c42487b7028a 0xe5c35089a913fa))) (q (q (w 0x15840b485d9052a 0x1de1b884f109de 0x211c1638045011d 0x10c017807710c2) (w 0x1de5cb804598d6 0x5a40a2851d0371 0x10c27884ef000a 0x11429e802f00ee)) (q (w 0xbec1b8400598d6 0xbc0028045880e 0x9409f40058086 0x960028043005e) (w 0x13c44aa861b0f41 0xb1c03bc51109ba 0x1c6407c884b1062 0x10c5218831004a))))) (q (q (q (q (w 0x1140028867005e 0x18a002c043005e 0x233c4d4800f02d6 0xb1c48585b30d12) (w 0x171463580591356 0x2c65880370bde 0x960028189036e 0xbe20382fb05e5)) (q (w 0x146518043004a 0x13c408440258312 0x21e02180050312 0x1bcc0674025804a) (w 0x187c39f87470d9e 0x205415885d50b1a 0x1584521805901f2 0x16cc43d81e30bd2))) (q (q (w 0x62448782f309f6 0x2c2f7886d0946 0x21e40c4834d10ce 0xbc0218005004a) (w 0x14012834d0086 0xa02002c0870312 0x963008ca501be 0x24e2043c1890e32)) (q (w 0x18045238aaf061a 0x21c5ae827902d2 0x10c00282131636 0x21e002889d18d6) (w 0x24e43086bd10a9 0x27610985610379 0x27438c80251635 0x14109818916ba)))) (q (q (q (w 0x10c04382f3113a 0x140c4817d000a 0x932012c005192a 0x21e02d8035061a) (w 0x9e43818b2d11f5 0x7e455080e70202 0xb8c5ae8a210442 0x63415c409d908e)) (q (w 0x54c4c5806501e6 0xb1c1cb841d0d3e 0x106c2c78048815f 0x1d2437b85190c4a) (w 0xa5c019876e8093 0x1bac02485168067 0xa8400189030cd2 0x23842de80330c6e))) (q (q (w 0xd5c07c88f31012 0x211c182830911f6 0x10740a780ae8067 0x211c40483090066) (w 0x23ec59688fb06ae 0x3e406a87b509f6 0x23c163809d0e32 0x14e443088d1108e)) (q (w 0x140128c6b0426 0x1e6c4f040338086 0x27602d83cb04b2 0x1c6403a86ef0125) (w 0x45410984f7013a 0x218c2f480fa8127 0x454417834b0126 0x140128c6b10aa)))))) (q (q (q (q (q (w 0x1e72049c0330086 0x1ea04ec35509f6 0xd1407b804b017a 0x19a43238c171992) (w 0x51435e86f70d52 0x1f8c05c84fb0f3a 0x1f8441e82e3084e 0x23c04e8ae5061a)) (q (w 0x21c38c89ab061a 0x940198c6b0126 0x2f602180050426 0x210c25180f90109) (w 0x27467c4085919a 0x27610980870e32 0x1d603a86ef0d79 0x21c38c84a3013a))) (q (q (w 0x13ec3d5409d8426 0x2f404e883b19a6 0x31ac04980870e32 0x84c01280330086) (w 0x128c0ce409d800a 0x1c644d5830d1092 0xcc6358093010e 0x2740028213004a)) (q (w 0x24dc03a8848817b 0x1a441d40758946 0x1c6404e80bd00ea 0x84c0198093010e) (w 0xce002802518d6 0x1a647985af11ed 0x2142d780090df5 0x1c645728069061a)))) (q (q (q (w 0x2da411d81250e36 0x141098c6b0066 0xce021802505c6 0x624487838b0049) (w 0x32340db81170066 0xce00281890066 0x93455084cf0e05 0x1a6418887905c6)) (q (w 0x305c48186eb0d79 0x194104409381f2 0xb1c28b80570dd6 0xc3c251835b0c6e) (w 0x1fa44378311060e 0x196251849480af 0x107c418805710f1 0x13ec43d85e900ca))) (q (q (w 0x1c6425180930f42 0x23c57287eb00d2 0x84c5218831058e 0x212c021802505c6) (w 0xcc436800510f2 0x15c1c5890e80af 0x21d43bb80250312 0xdc2012c0050066)) (q (w 0x10c277803383a6 0x227402bc005004a 0x13bc0214065800a 0x145b44093804a) (w 0x49204ec05718d6 0x178a05ec00500ae 0xe4a062cd0b061a 0x3e405e80c5165a))))) (q (q (q (q (w 0x15c11d8719013a 0x24c0328c6b0426 0x3e403b4057800a 0x2b943f580690e32) (w 0x9410982c7011e 0x212c021806505c6 0x31ac02b8831000a 0x1a7c397803880af)) (q (w 0x262c2f483571352 0x49451183930d12 0x31444e80b10bc6 0x17bc07c8189035e) (w 0xcc63580590016 0x14012805709de 0x13bc0198a5b0086 0x9601280050086))) (q (q (w 0x36401285251135 0xce01283eb004a 0xeb201cc02518d9 0xac40d089e300f2) (w 0xbb40c486c7052a 0x91c5288c250066 0xe40128525146e 0x942928a5109f6)) (q (w 0x1b1a019c02507d6 0x14946128a370506 0x55c3564039804a 0x256c1fa8a37048e) (w 0x306a021c2c70a4a 0xb4202bc039004a 0x4b44214065804a 0xe40128c6b00d3)))) (q (q (q (w 0x254291871280ef 0x168c11e843b0122 0x55c28a878d14ba 0x24621b8c6680f3) (w 0x25241a3821709a5 0x2d62049c98b1262 0x24404ac31f18ee 0x1bc21d407980f2)) (q (w 0x92c03780948123 0x1e42da88d50ffa 0xd44163830d011e 0x14741aa8c4106a6) (w 0x10bc38c8c4302ae 0xcc01280651886 0x73c02b80770072 0x310203bc039004a))) (q (q (w 0x20203cc14509f6 0x2ac43c680e704b2 0x21438c80790a2a 0x1e6034830d058e) (w 0x16d428e84fb13b5 0x21427d89ec810b 0xe1c03480790b6a 0x13dc0128189011e)) (q (w 0xe402b807700ca 0x9458940338066 0x119411e40398066 0xe04289849718ae) (w 0x96402bc90111fe 0x2aac480825d0f1e 0x39c28a852511fe 0x82c0ab830d1562))))))) (q (q (q (q (q (q (w 0x127402b4077858e 0x1c6407380770222 0xb1c186842f1562 0x240412e83870112) (w 0x23fc555820b02ae 0xe46288c470a4a 0x211a01cc033004a 0xa7c0e54057870e)) (q (w 0x240338a1680ef 0x11a404182788013 0x242438c83ff18ae 0x242d881110386) (w 0x24041c38089061a 0xb8c2928aa918a2 0x9401c8c4711fe 0x9401988b30066))) (q (q (w 0xe1c0eb83268013 0x27fc3a4830d0d52 0x344c2f4808f13fa 0x946368c3506ae) (w 0x82431b40338012 0x26a42ee874c8073 0x1a7c350893112e6 0x105c508406786ae)) (q (w 0x1464311804d07c2 0x1bcc39f8af90a2e 0x10d434c89310dca 0x230c0ab8cab070e) (w 0x218447d8357084e 0x8744988a7280f3 0x2d4c5da8387108e 0x101c2c2858d12de)))) (q (q (q (w 0x23ec1ab808f00f2 0x9429288e110c2 0x2c5430440798aee 0x163428c86ef122e) (w 0x12ac2de861f041a 0xa82041c0fb095e 0x18242ad81d90896 0x1d1437989170a32)) (q (w 0x16f414a80830e8e 0x1462041c0fb0956 0x1a9c4d486f3041a 0x12bc04183990d42) (w 0x3ec1af83610956 0x16f41c3834b13fe 0x23c2f487e510ae 0xffc3f3408390b6))) (q (q (w 0x218a042c2e30546 0x1e42bb80250106 0x8f2041c0090066 0x25613e8a5d0a46) (w 0x162c04a805f03f5 0x8a4269405f84ba 0x191c4a28949145e 0xd4416386690d1e)) (q (w 0x17a04ac51d06a6 0x2543738af907ea 0x1a7a02fc08f0aee 0xc341d383990126) (w 0xd441a9879300be 0x2124163851d0a2a 0x23940478387016e 0x149446288ef184e))))) (q (q (q (q (w 0xcc03c8577004a 0x7ca02fc0830012 0x12c1308825062e 0x282c03389ff107a) (w 0x55c65589710a66 0x27d2049c3570bd2 0x343c07f869f0a82 0x17a445e8839061a)) (q (w 0x17c635809306ae 0xcc03c8577004a 0x147202fc0830012 0xa8c52481690286) (w 0x1c641ff81fb08d2 0x1d6171830d00ea 0xbcc1e48a5d0e31 0x191c1a2814309d2))) (q (q (w 0x20841ab86210e92 0xe1c12380751092 0x101c2c2858b0b1a 0x20c02f8b67011e) (w 0x24012852500f2 0xe1c41d405f8066 0x234c46881b50a66 0x17c04788550012)) (q (w 0x2d4c1c389aa80eb 0x101c2c2858d12de 0x234c1ab808f00ea 0x1494019805f10aa) (w 0x3162019c009004a 0x24c105405f804a 0x17e0128c5100be 0x346402f825711fd)))) (q (q (q (w 0x2401285251626 0x30f4019c0330aee 0xb42004c0250012 0x1a202fc0250066) (w 0x17a403acc6b044a 0x306c004835700be 0x48c004c0250066 0x17e47d8033804a)) (q (w 0x1e63d783ab0f15 0x2122041c2bb1445 0x262c0418093870e 0x83a041c3ab10c6) (w 0x344438c849d0232 0x1e4c18c808308d6 0x24a041c5bd0756 0x5a43db81450a3a))) (q (q (w 0x218c61a808f0106 0x2402f80250066 0x20e28287ae8067 0xe1c3c7842b1089) (w 0x2404589893f0756 0x3164044409389de 0x24c2d88082812b 0x252041cb1306aa)) (q (w 0x82c0ab80830a3a 0xcc68c8b1309de 0xce02f8009004a 0x23c3c880cb00ad) (w 0x1bc50b88c280af 0x24c44818cc91686 0x1a844d4869f12e6 0x218402b803280bf)))))) (q (q (q (q (q (w 0x197c04f8cc880af 0x163431287490cd2 0x17c50382950bae 0x81c3da876f028a) (w 0x344c1ab80570756 0x24019802510c2 0x17e4d4861e80af 0x17c39840838d42)) (q (w 0xa542ec85570c12 0x246c2c680830732 0xd2a02fc5e91a0a 0x16343a04083870e) (w 0x5a4041891b0127 0x1874047805f0756 0xcc02b85e90012 0x27fc635870280bf))) (q (q (w 0x7ca041c3570bd2 0x30fc0258261112e 0x6241d48193068a 0x120c4be8572812b) (w 0x5cc2868aff01ce 0x23c2038bf6813b 0x25404e809f942e 0x79c3a486690c8e)) (q (w 0x16342cc851f0c42 0x6742eb85d9093a 0x17a42bb861d0a4a 0xc5c18a830306ae) (w 0x17c04181a5052a 0x15c01280090066 0xd5c04183ab13fe 0x2402b85e900be)))) (q (q (q (w 0x15e03280098066 0x1d202fc4bf0e31 0x15c2f48c1b06ae 0x2601980250012) (w 0x314418683870111 0x2c4c1ab89ff1202 0xcc0048c510bd2 0xe1c4184009804a)) (q (w 0x3094203886b0086 0x149464d8c6512b6 0x2443d884b004a 0x10e1fa843e8067) (w 0x94004803319bd 0xef458b87188067 0x31ac21c8a5d1062 0x1e8422a806f05e6))) (q (q (w 0x5145248a17080e 0x326c42581430a6a 0x15e004802518ca 0x187c07a804b16f9) (w 0x6440c9834709c6 0x19a432386e50e7e 0x12e39387250e96 0x14e029830f03e5)) (q (w 0x245c1a384e30c12 0x198c3328695137e 0x1d615a84b280cb 0x27cc1a3805309c5) (w 0x1bac347864712e6 0x2fd41ad83590dee 0xf840ef4053858e 0x14c28c85170836))))) (q (q (q (q (w 0x1940c880e700ea 0x12c2f085450a76 0xd6c22a845f08b2 0xb1c5fa84e106b2) (w 0x4ec38c83871062 0x17a4425886f0fd2 0x23c2d885b90b6a 0x1cfc30f404b90e6)) (q (w 0x20c416383471262 0x1614123858d070e 0x12c43584070b16 0x17a4425852500ae) (w 0x319464d88790066 0x12e0128009011e 0x14d40a284f10f41 0xddc08c40539096))) (q (q (w 0x1e8422d8719041e 0x1c844d48b430bbe 0x17a44258695137e 0xca438c405790f2) (w 0x1392032c45508b6 0xfd42018065154a 0x64c073806f0876 0x17a402b86630322)) (q (w 0x21b402988790066 0x9464d8c650096 0x10640ef40578012 0x12b430f8af9071a) (w 0xeac107877d07b6 0x245c5a186070f42 0x199434a89bf1352 0x181a03ac5e90cc6)))) (q (q (q (w 0x245c3be8609023a 0x13943d086e10756 0xfd42018065166a 0x64c073806f0876) (w 0x15c29d80750322 0x21e401985e91096 0x14c43985b10b6a 0x326c632804b10da)) (q (w 0x282a02bc009004a 0x13c42c58169048e 0x14c02b886b080e 0x326c632804b10da) (w 0x21e4019861d0bd2 0x9429280091096 0xce1c0808e8013 0xe5434f80c304e1))) (q (q (w 0x218c3f281690f3e 0x14e15885d68097 0x2a1202bc5b90f49 0x704667406587ba) (w 0xac404680b5100e 0x243c62389e3011e 0x68c01281890a1e 0x1d600481b70016)) (q (w 0x6a409885b900f1 0x6a403c4083835e 0x11343c7408d835e 0xb7a04ac1a3035a) (w 0x23c04a8189040e 0x1d4041808d0b62 0x240d780250312 0x326c1c582de80eb)))))))) (q (q (q (q (q (w 0x94004807519be 0x309c29340098312 0x1d646988a30ee2 0x2a3c4f482870581) (w 0x17e411e408384f6 0xc2414e8398811b 0xf0426082dc812b 0x2c6082823c813b)) (q (w 0x2d623184b71599 0x121a05bc4c10209 0xce41978b190b4a 0xd45dd8c0501ca) (w 0x24c58c40bd8abe 0x3941ab83030bce 0xd44248c0515ce 0x30e2f386668127))) (q (q (w 0x39c10a8455139d 0xf1c5c385530926 0x74413c40c58aca 0x164426082788193) (w 0x17842f285e708aa 0x12042c840cf8a42 0x159411e40df88c6 0x200206fc0df141e)) (q (w 0x7c40c240e58b5e 0x118c2a340f18456 0xbe207bc4970932 0xb1c511814f01e2) (w 0x340c4a2877a81e3 0x16c53184c500de 0x3ee07c80eb0e32 0x1ec34686f3189d)))) (q (q (q (w 0x1ee0a7815301e2 0x3fe20382fb0781 0xc2080c68f0571 0x15f40f9410389f6) (w 0x13411582d504c6 0x288c4de8347158e 0x1a3c32389bf032e 0x1b6436885290cd2)) (q (w 0x127406e86dd16ae 0xb1c00585ef01f2 0x1ea2026c15700b2 0xec46640598756) (w 0x178423984608077 0x3e402f40dd8bca 0x1b3442f405f8576 0x8fc53d41078eb2))) (q (q (w 0x35a084c2790b2e 0x2b9437d40d788d2 0x15e02b87ae8223 0x17a44f984fd0c11) (w 0x15a42d54115858e 0x93c047411786e2 0x476146808e8233 0x23a08fc28f011d)) (q (w 0x25c047412d8522 0x4c6152808e812f 0x23a09ac283011d 0x20a404741379222) (w 0x4fe583808e8277 0x23a0a2cb09011d 0x32ec047414f940a 0x586236808e82bf))))) (q (q (q (q (w 0x23a0b5cca7011d 0x24bc047416d95e2 0x5f61ff808e82df 0x23a0c2cae5011d) (w 0xe14047405580aa 0x62e12a808e8313 0x23a07ec0fd011d 0x333c047407f80fe)) (q (w 0x446088808e831b 0x23a0c7c3cf011d 0x24c04740bd817a 0x14e029808e8127) (w 0x17ba042c085011d 0x28541f2408f8016 0x159404686168327 0x129402d8046811b))) (q (q (w 0x8544dd4197893a 0x33040048320833b 0xd4c0ac82028343 0xd1c1668219042e) (w 0x24c409f89f30682 0x126c34f86c71316 0x42402987cb121e 0x165c3e187cf0f72)) (q (w 0x161c12389d3058e 0x1f4c3ec87c10a4a 0xbb466080091a12 0x1a6a029c1a10b2e) (w 0x162c2c282470b1a 0x3040474109880e 0x1f6c1ab87cb13fe 0x4fc08489d2827f)))) (q (q (w 0xd5c1638525142a 0x14c3e187c10fb6 0x243ec82ed1a12 0x330466f40539982) (w 0x14e67180528213 0x4520acc4a3164d 0x1a8c4c5874b122e 0x48c3ed8d0f0d3e)) (w 0x1f0c3e987c100a6 0xbb466080091a12 0x22b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,963203790936997240536834424849),(2,9150643533478849101855),(3,1139547611097399374),(4,136352328269855),(5,1761313),(6,1080984317696565360),(7,1139543211909562401),(8,131956429406304),(9,657604719695413264),(10,4422040718792915361733747056828441),(11,39881261899388620699379814779800780831),(15,4612194978515621650464),(17,1121523315909451977),(18,1117019714067316767),(19,569517707961641409315949715604),(20,16979787809),(21,100067437764751),(22,8486511185786645037089),(23,1058472920723611805),(24,139098825392161),(25,14430101639),(26,14564114486),(27,8265006138415519318049),(28,2028387053007461865898507810070534),(29,128657893703713),(30,58035080966592741019230241),(31,19647221536770239666298902),(32,131956093378672),(33,113812742193227),(34,1058472921126363343),(35,14362787926),(36,4817131121846527992574331232180488348434186272),(37,23020791912696783108517992623284286271530113163290),(38,8006706633153865588767),(39,581898014938210922210647080991),(40,27506309415035393538449430),(41,9150643532931240771639),(42,136905372786833),(43,126457662898204),(44,1013429773194182684),(45,127008090284239),(47,8302012216546710249495),(48,1182075619270065670947624350678892814490804234),(49,9298167925029865488417),(50,62567150450233997135175702),(51,11843372695307095072799),(52,128658296979510),(54,16174686353),(58,5111721883151878862502224338812959),(59,508960088569348113),(60,1035951616198672408),(61,10322992783698808377045542984532449318866409086982),(62,16980517037),(63,8523368653383382794263),(64,70730241094255822408695914),(65,9187564043224032272528),(66,71032472544651480619262010),(67,571996610391686210433418010683),(68,131956831862838),(69,37782510891631169640005664),(70,76473745618639723924390072),(71,704545),(72,13893189647),(73,5111783787106088913445938946031648),(74,11806425149669825126432),(75,13892837519),(76,72543814282106352920887408),(77,7896134288641394221145),(78,1135044011470151895),(79,129207784661199),(81,39048607954710248391281492198208962592),(82,123158188392481),(83,75262495293066586417733690),(84,16980385895),(85,29622040279825436851494950),(86,118207701319704),(87,1137456434189944823225816590599489236303601682),(88,9298280541962477666508),(89,1139547610560651483),(90,75264118759691102709203144),(91,1135044011470020809),(93,309515236545769524621889232925),(94,76473745654668519332560950),(95,4560672553060346798519302003057408087020535839),(96,37783396384898398294597687),(97,1121514517064523893),(98,75264155639668450440003639),(99,132506722181320),(100,9335174024613009776855),(101,4611978784842451247129),(103,916152102816791033751199735858),(104,4868318102952712262531781740453910),(105,136904701427881),(106,29318849468124207614500886),(107,986407080079597715),(108,126457663111222),(109,17115656360431076157566888998676455450),(110,111838108754749273594544146),(111,623997043955520868795530535116),(114,15704399907),(116,5132066196709777698117437411999896),(118,554663030919604520464639328278),(120,6287799534733717169790049029537798),(121,1823976541990764550),(123,8523382169133892862102),(125,389324404664698830578083149166215768039447),(126,1008903634921177121),(127,76171514199767063679688911),(128,15975272213439337250847),(129,139102919049249),(130,1135044011470029001),(131,106394327400991449997066272),(132,16108011584),(133,1139547609419415733),(134,9335174029561080512725),(135,11601353052495474909727657925400703652515201069403055453364241),(136,72544072590567129333448816),(137,9187564045425673248975),(138,614089292363791006120603476000),(139,9298280541963685732571),(140,15772000427),(141,14161641672),(142,1400999),(143,1400975),(144,14315123814493300858897),(145,16980426977),(146,131957100331066),(147,93702598165047054264844328),(148,1139547610627752038),(149,131957100052504),(150,1368207),(151,76170960720816577041539104),(152,11879686289),(153,123708950970510),(154,1450155),(155,13893189777),(156,6862900449927347257377),(157,129206509478033),(158,39881606779602410641065157351595835423),(159,41875103823744072760783243816015945758),(160,1693481561385541688),(162,132506923581613),(163,76473450461720197887082653),(166,711654509138894875),(167,129207784661131),(172,596758430023459518457370312736),(173,1967611635298177712997310776205334),(174,76171514199764864320848078),(175,1072107455766801901202658549782),(176,136904701657257),(177,9187564043223227007144),(178,9187518993483057954984),(180,1135012671697158205),(181,132506654941329),(182,139103993348269),(183,127558852821161),(184,2398324455051618361358),(185,86446239720617418101612566),(186,1020159315624173911801562882080),(187,9335174030106943537182),(188,1072180602568011019818344341536),(189,1837523629186318408),(190,1058466323385409671),(191,1751918947952836614),(192,16712081577),(193,36573585103541737923993632),(194,127008761307271),(196,136905372786904),(197,129758144454795),(198,13893157009),(199,127007486197895),(201,7505115550090148285628731990925342),(203,8523328107238746955801),(204,41875103907943641952497364479131246614),(205,7708187255898544279535809903157280),(206,50474866843942231130456086),(207,262473514573395310948597170186),(213,14942272545964605792262),(216,111833681932502644967530551),(218,8265123232001669980187),(220,131955221250102),(221,2150187987074900111955261881860128),(223,126454441320478),(226,711652313672458273),(227,27506087995559712257204246),(231,128658297323616),(234,123709756268697),(238,4868320570371933720248125938352150),(239,33853944816845430664527916),(241,8855301933377975492641),(242,14351814606019314769930),(244,61356343022191452939870230),(246,1008911879848075288),(251,194620672491619),(253,94018043199622),(255,124804368777350),(257,14905419600110310195234),(258,95117554827398),(260,14351832620417824284678),(261,131956832157786),(263,15101132957),(264,5111707018196975146580953457221654),(265,1917155),(269,1324114368224616454),(270,777458384895080181466887807025),(273,8782592875431218500006714691289110),(282,127008761258150),(286,14228750536),(289,136905573990569),(296,123708481191966),(297,16980385992),(299,9298240006267967594703),(301,2398346975798534291481),(308,13892722831),(309,136905372541104),(313,98967926169768),(316,16980336840),(317,136905372786861),(318,1085496717980852429),(319,871582331471090706600543387680),(325,126457662865432),(329,9187564045424532250829),(336,277328793864097631546246447120),(339,968386083359498375),(340,3357699267022003896351),(341,1058472921126330575),(343,113259899133976),(347,75264635363109005894017224),(348,11437373171306787553311),(350,136904298930380),(351,5030631850959625915637973905571870),(353,27506309415035393471152159),(354,1053966018399780888),(356,103371201177208931308200006),(357,981886983817388059),(359,86441553675610017862246425),(361,112443752373287389384835154),(363,436892596644790289),(364,9187514500331140137160),(365,3579060206902305873945),(366,1135044011470151896),(367,864777999537676319),(369,14698537099),(372,136903762043084),(373,10551929453568162258958),(376,1666466558878638135),(377,14698479773),(379,136903761952921),(381,127007486197961),(382,9187564045425740357849),(383,13651612981694099316791),(384,11806353092076122865689),(398,1058456975187476648),(399,16980181149),(400,131956831666206),(401,41210611604507597074134447139231875101),(402,138555177107672),(405,8634112154476527411223),(406,1008905284121591904),(410,136904298463389),(412,75264192533143952200892568),(414,8855491097759551512599),(417,1080969474289303585),(420,12618009843415447429145),(430,131957100085276),(434,98967590625448),(435,118761685901447),(436,104580385413383373074120735),(437,616563963000100890667562369176),(440,15101288648),(442,76473265746556739791331473),(444,106394327572149129712156704),(446,1080977170065604742),(449,539798077934831903758237294614),(452,6369300603218489616740098515394584),(453,16174932113),(456,103370795438872269179502607),(457,138554573144188),(462,1670871199909281824),(464,1121523315909517519),(469,15100780697),(472,309504657079788835163043348512),(473,9335174030111171772494),(475,98967590600871),(476,9335174025161289031864),(477,1121523865665241272),(488,986406529585971350),(489,3357676734178849406998),(490,8523413693231168536710),(494,13892698187),(500,136904298946720),(501,15705358542),(502,9187577550176100221080),(503,1058466323519627468),(504,442401),(505,36572404385814731508916250),(507,136904298823840),(510,12175328519692063703115),(516,1139539364089176271),(517,47524667728132812164930309793295630367),(520,119860593516682),(526,19647258443769187041280026),(532,3579078221298600763418),(534,1139543212648358045),(546,1121531011081502901),(555,1135039612953886923),(568,1121523315238363340),(572,981902930159517831),(575,1121528813870309583),(579,819754099772031030),(583,5111761489374380171312191714361374),(584,3772978842397303845546134776184864),(604,8486511193485508591649),(613,623991301299312499258460430386),(614,8855419042361449373723),(618,68609897962403275251048470),(620,9150598488137263218840),(627,3357699267572028227610),(628,76170591763467142023053466),(629,1040449724912812182),(630,8855477611153751400601),(634,75264524642054431891218464),(639,4178651785109840634527261546250271),(641,131956026753114),(643,16926990841650492131721241),(645,138554572914812),(647,1008911880251703329),(654,36572404390320531703070746),(657,118211795427475),(658,1884387),(663,203424282624101),(666,8043645209524696244251),(667,3615971711097099403295),(671,1139547609352282265),(686,224307486441571),(696,76171514195260714266558664),(705,129207314800655),(712,75264635322574959376261330),(720,1058458625931321514),(723,129206509478086),(726,1135039063399170220),(737,235851351736394),(739,8043645190834743615543),(741,16643981342),(742,129207784562827),(781,37781108803955435071840278),(788,963870386419859479),(789,1121528813870399654),(795,14315123789751604543522),(801,8043618185727237677083),(802,3514655),(803,3547451),(804,4612172457220426514492),(806,837768498281513018),(814,503638508511075218679651362702857299361826),(819,1121530462063755417),(820,3547423),(823,14794739135668052885538),(827,3186983),(829,19647221500728248306376718),(831,187),(833,1085496718249287885),(834,26599578080275080573018134),(835,170980568399904),(837,3449143),(840,1540350382927732823),(842,3416379),(846,711649014735487006),(852,3547457),(855,1765472633694765134),(857,3219811),(863,1121523315305160857),(864,1121523315976560841),(866,1040450275608043655),(867,139104396075184),(868,3187027),(871,3383639),(875,3514711),(878,1540281106246066198),(882,3514715),(884,1053968766440915078),(888,190221619224650),(889,3514721),(902,12214255646),(903,123617277192009961460531234),(905,1053922586415644778),(908,14362820694),(910,4612095891077415190557),(912,3416435),(913,3449203),(918,11806208973589243494429),(921,3579028655864109285398),(933,3383667),(934,94905288935630121780789279),(961,132506654941360),(972,3357676734178849406990),(990,1121528814138876109),(1006,409875399813152790),(1009,819735405792378934),(1011,837749804301860922),(1013,864771402066083904),(1016,1121523315372531878),(1019,981864992377716826),(1020,1008886590141939808),(1021,792721505616273543),(1025,981903480452710598),(1031,1134987379708313724),(1033,4612172442925231636512),(1038,8670902071378999722038),(1045,132506252083360),(1102,16108044494),(1106,8043744286519219970071),(1113,16108044518),(1151,16108011726),(1153,3383583),(1157,11437373169657520209951),(1159,1008911880251637793),(1161,190229135450194),(1163,3449209),(1172,8486484160886587252763),(1176,3383611),(1179,37783396371375504717447200),(1181,86441553801713007995387935),(1188,11437526296992653131814),(1193,309514328670813196232205615135),(1196,1121523864993988761),(1209,3383643),(1210,29319808793404829107445791),(1211,2842939),(1212,2580767),(1213,37783211917454912755327005),(1215,127008023109834),(1221,3383607),(1224,2629943),(1226,3449175),(1230,2547999),(1231,26296202859679909463449626),(1240,113260301787166),(1241,131955221053470),(1242,113262583488576),(1243,131955221332032),(1246,1414163272303042586),(1253,131957100593242),(1256,131957100101662),(1257,126457662914590),(1258,1035947767908458579),(1259,128656686170142),(1265,126458871267424),(1273,1396148323836420134),(1276,3039553),(1280,3615971713845878472735),(1287,1135044010866049236),(1290,1135043456143368222),(1291,129207314800782),(1297,1396148323836420118),(1299,188574029594674),(1300,1058470171944542378),(1305,1058466322848465038),(1307,1139543212648317098),(1308,203426093613106),(1309,7084369466306188484638),(1316,1058466323049865370),(1317,136901546647641),(1319,127007486189710),(1320,9335137998015014060238),(1325,131957100380224),(1328,1013397887693037598),(1329,127008023109774),(1336,8080642293663725174896),(1339,1058466322848080019),(1346,3357640720225304567830),(1347,309504657042854804172140847118),(1348,1121520016703504534),(1351,136905372786864),(1352,240186967199484584104573526038),(1361,131955221004312),(1364,1139539913509396685),(1365,1139539913509298381),(1367,138554170261628),(1368,16926990841650492131721238),(1370,129207784546474),(1374,37782916796561984915439641),(1385,1035945575932575944),(1388,10551929453568162258970),(1390,26296202859679909463449614),(1391,1121523315976634537),(1393,128656686120984),(1395,1121530463808970968),(1398,810742502202261534),(1399,864790096045736000),(1403,129207784661197),(1406,1040451375187288265),(1407,138553096478876),(1409,1121516168412782793),(1417,131956831895610),(1419,26297162157928485549760526),(1421,128656686399546),(1422,932350686586437665),(1426,8486367051903113371681),(1430,37781330205429911982964758),(1431,128658296782878),(1435,1139547611097555175),(1440,1139547609419653289),(1442,1085496717511073962),(1445,1139544862318485692),(1449,11806479192865622130720),(1453,1035926881885814886),(1455,113260167569436),(1459,1085496717980950733),(1460,131957100298294),(1463,1058472920455176397),(1476,940931153109909574208018931744),(1483,131955221282874),(1488,9298240006267967209642),(1491,1139547609419391129),(1494,6715326496793754263686),(1495,8560329705974532849870),(1498,11806479192865622065184),(1501,9335174030110903435433),(1502,581900130853543210723604496545),(1503,124806650757288),(1506,37782510927659966658904096),(1512,8671005662968670707912),(1515,927840490828922958),(1521,94911671576630870917136428),(1522,131957100642400),(1535,1121530462734844057),(1537,136904768684089),(1538,1121528813870317752),(1546,1139547611097522381),(1549,128658297012282),(1553,981883686357368922),(1555,9298140900131283918875),(1560,7896044216647773003834),(1561,1058470170803470504),(1562,138553901826172),(1563,11585046203638290464813),(1566,138554170458236),(1569,128658297274458),(1571,131956832206944),(1574,981871590654828571),(1584,1139539912234213546),(1586,128658297061440),(1588,4612208471722250666016),(1589,183),(1590,126457663143994),(1602,1558295504352665631),(1604,3357676749022323531798),(1605,8265123235304366096417),(1607,235851351736346),(1610,128656686448704),(1613,126457663193152),(1614,126458468614234),(1616,75264524651112766155096154),(1617,1008911880251736097),(1621,37782289440626992230948878),(1623,777474102996887604790609461278),(1632,193),(1633,96768433111182),(1641,26296313544650700127199261),(1645,16174686377),(1647,131956831944768),(1649,159),(1650,27506272395444807218233375),(1653,12885426230),(1657,16175169709),(1663,3357699267020460384278),(1667,8043708259925788049435),(1668,9150449851754554531870),(1670,1932061834408574990),(1671,96718677800160054364004384),(1674,27506272463000450896314394),(1675,138553901154417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x712018c5050061 0x2c7441583ab00da 0x1f0c0df87d713a6 0x2402981150346) (w 0x4ca029cce31982 0xeac3c04115812e 0x242e541338f4a 0x102a029c0531982)) (q (w 0x27c58141a19982 0x2aac174810d047a 0x160c494409f8a4a 0x3222086c99f15ba) (w 0x1ebc27d88bd13aa 0x14c04f804701f2 0x4f406841a585da 0x6942d887b309f6))) (q (q (w 0x2c4c16380f901aa 0x14c47f809f008e 0x424623832105da 0xb42d88342813f) (w 0x338c660809f005b 0x33040d087c2813f 0x338c3e141a199c6 0x69e67187c0834b)) (q (w 0x2b6400c81f10071 0x27a01cc2eb0572 0xbcc105409f8246 0x24c424c874d0786) (w 0x1e2c34f80e7098a 0x32c5a98b2d008e 0xbb426588ef021a 0x337c163809f00a6)))) (q (q (q (w 0x43619088ff1982 0x254c00b82471451 0x4342d888f906ae 0xb1c292809f0aee) (w 0x330466f8c471626 0x1072086c32111fe 0x16c449481a9803e 0x345c6608cdf06ae)) (q (w 0xc840868257027a 0x33046238cdf11fe 0x338c5898525013e 0x434660802c821b) (w 0x1d34477402d99c6 0x198c09e86950b62 0xb1c04f81911562 0x15c2086c20b02ae))) (q (q (w 0x2c0c54482b708fa 0x39c07c805f008e 0xbb412b8321021a 0x14c0168525013e) (w 0x338c47f8b130212 0x68c19a813880bf 0x4260d18334813f 0xb466083351639)) (q (w 0xb602f81a300a6 0x23fa02fc1a307d1 0x212a016cce3005a 0x292204fccc1013e) (w 0x2b640a1804f809e 0x109c55583b2821b 0x185c17081868273 0x38c29181ef00d6))))) (q (q (q (q (w 0x19343f3838b0bfa 0x9f40a285cd047a 0x160421d406b9982 0x1f9c06683d081c7) (w 0x101c042817d09d2 0xa9a042cb6705c6 0x148c3f380cd879a 0x6645d6806a827b)) (q (w 0x1f9c23284970616 0x1dec075818106ce 0x1734174823d027a 0x330442582ed04fa) (w 0x14c09c80850f82 0x149409c80b7005a 0x10a035c053005a 0x123426f806f077a))) (q (q (w 0x19a43678973032a 0x1d62021c6f70dd6 0xefc0c6817f0242 0x2b4c1fa87dd004e) (w 0x215c3f2823d01c2 0x4145e8402790b6 0x216292813907de 0xcbc326859b19e5)) (q (w 0x54428c80270302 0xf4c021810502aa 0x1274618849f0706 0x21442980ed08b6) (w 0x1a0c035804701f2 0x4e417688550f82 0x9e029802d0a4a 0x162c0fd8a77092d)))) (q (q (q (w 0xb8c203817d08c6 0x148c066880e8087 0x386185850680d7 0x1f6c0358c270f26) (w 0x1faa035ccc110f6 0x2844ba41218066 0xd5c0ab8cab083a 0x1fe42c583f50d3a)) (q (w 0x3340fd80130fee 0x162a009c5230242 0x194542811f07ea 0x286435877d01d6) (w 0x24c4066c69f02e9 0xb1c05080cb0712 0x77c4988c368143 0x2af434f844f0896))) (q (q (w 0xd5c18583010116 0x1f0c3e687510eea 0x15dc1c580130142 0x10c23782c70b7a) (w 0xba409c80b7047a 0xba411e804300d6 0xb1c09c8cc1016e 0x14c0168683004e)) (q (w 0x36a009c5250b9a 0x23bc4628c2708b6 0x21aa035c2c70fb6 0x25e43a6408b99fe) (w 0x163432440a19276 0x36e2c5858707ea 0x22e3e180f90115 0x185c30c85fd1941)))))) (q (q (q (q (q (w 0xbdc058878505ee 0x2cb418180a10f0a 0x2c616380f90196 0x1bcc34f873f0335) (w 0x36a090c6991262 0x4841a0813d848e 0x2c43e687cb08b6 0x1ac0458357028a)) (q (w 0x1a0c0098047010a 0x149409c82ed1982 0x9c1638053005a 0x30c407780ec8027) (w 0x215417680470ef6 0x4e6718012804f 0xb4009838b0149 0x2ef413540139982))) (q (q (w 0x1a0c1fb818106e2 0x3e4322817280d7 0x2bfc4de82510d32 0x12c42940b1989a) (w 0x12e1658cc11096 0x2ac402380e71511 0xc0c02582c70162 0xb2c240847b0c2e)) (q (w 0x944107823d02d2 0x16f42bb82ed020a 0xfdc0d182bd0766 0x149403584270d06) (w 0x3304029802d0026 0x17ec5a5401399c6 0x336c139804b869e 0x28dc12386c70682)))) (q (q (q (w 0x41405a823c80d7 0x4d436340b185d2 0x17f45eb40b5946e 0x41430c823d0ad6) (w 0x3b63c082f70c2e 0x8f42b585fd16b5 0x127430b81050c32 0xc0c07685b902b6)) (q (w 0x11c06580f9165a 0x274c05a80b1186a 0x330463689e31936 0xbb40a2801300a6) (w 0x12e4016852516ce 0x326a058c0131982 0x4843a640b59982 0x278c4e98c9d186a))) (q (q (w 0x14c63682c7016a 0xb429280b114a2 0x4c66084b90026 0x9cc02583968163) (w 0x1b1c34f829519b6 0x12e51b806b1262 0x1ae18580ef1659 0x242a058cce30161)) (q (w 0x326a05ac3951322 0xb62076ccc10026 0x1494163804b016e 0x1e42dc8132816f) (w 0x48607c861a80f3 0xa2c03c81d513a6 0x116c38e80788267 0x11c0358133193a))))) (q (q (q (q (w 0xb1c0258c35016e 0x14c17680ed18da 0x14940588013005a 0x1c7419a80568097) (w 0x30d464e82c708b6 0x4c2928a5118da 0x12c0d183e9011e 0x4e029802d0162)) (q (w 0x101c4bf81a1008d 0xafa016c2ed0026 0x338c3ec87cd0946 0xafc3e6404b808e) (w 0x14e02d849d19c6 0xbb400980050095 0x1417680531982 0x26ca025ccc10026))) (q (q (w 0x33040098053800a 0x14a025c04b19c6 0x338c00982ab1982 0x27e468740538096) (w 0x1f2c28287db0326 0x1f64176804709e2 0x31341f9879480af 0x1f0c4d98057008a)) (q (w 0x4c00287d90f82 0x338c029804b1982 0x1f6450a813e8097 0x14c527831e80a7) (w 0x328c4d98269005e 0x1f6451d804b121e 0x143e187c105da 0x30202bccc10026)))) (q (q (q (w 0x14143ec87db06ae 0x1f0c04784f10f96 0x1f0402b89b3163a 0x12c6608013000a) (w 0x2854634404b99c6 0x28ec21680578fb6 0x1e63e182ed0fb2 0x24dc3ed859702b1)) (q (w 0x2d141e840b18946 0xd0410a824709d6 0x31344c589311292 0xfc28e869f01ce) (w 0x1e43ca83550e5a 0x1f6451d80b1008e 0x1f3416387c305da 0x14c3c182f280f3))) (q (q (w 0x243c651806d001e 0xbb43ec8a3b00f2 0x141402b400f8f86 0x49c1008be280a7) (w 0x7407986790cfa 0x5244c589311292 0xfc28e869f0296 0x14c3ca83550e5a)) (q (w 0x1ee43ec85390aee 0x5ac26c401d858e 0xfe00581a3038a 0x3c00e81a314c2) (w 0x1f6451d87c10f86 0x3304009800505da 0x1e82002cce30096 0x3e0238cd309f6))))))) (q (q (q (q (q (q (w 0x212c00982ed0192 0x1df200ec0051982 0x2ac402380eb0a7e 0xbb400e8535133e) (w 0x330442582c7000a 0x11c00a877c803b 0x2aac23882f707de 0x42c24e85b310ce)) (q (w 0x5b4577801d0606 0x141768cc102c2 0xb44da401d8026 0xb666087270cd2) (w 0xbb401680cf001d 0x212c1638013000a 0x16c4da400f9982 0x11c075877d098a))) (q (q (w 0x3c29a899f1562 0xb1c002801305da 0x26d2007ccc11096 0x179c27b861707de) (w 0xb1c002802d0bc2 0xb62908cc11096 0x25642fc85491005 0x9fa025c4c50cce)) (q (w 0x1bac0cb84710276 0xb3c2d9890310ce 0x21dc176804b0efa 0x2804023404b90d6) (w 0xb4435804b00a7 0x74290800f0606 0x212c3e18877058e 0xbb466080050026)))) (q (q (q (w 0x594203831c801f 0xb617b8ba6803b 0x1ea025c0b30671 0x1a1407081710036) (w 0x2643f68781058e 0x12741f78a91172e 0x74016804b0037 0x584007853901f2)) (q (w 0x3240238aa902da 0xbb466080050026 0x26cc1f7804a80af 0x2aa402b8aed005a) (w 0x14009816d02c2 0x11c202bc2ed1982 0x384551406d9556 0x2e5c29f8157058e))) (q (q (w 0x1403681650a06 0x339461140798026 0xb0c5cb407b8c9a 0x2e9c555849d0a06) (w 0x1dea058c005005a 0x11c6608c31002a 0x2ce04a865c802b 0x1c8434f88b90fea)) (q (w 0x1a244c5835302ae 0xb1c51180b5133e 0x1ec16680b1002a 0x1e402380f901a2) (w 0x180c29c857705da 0x4c00281610c3a 0x1294028407b82da 0xb402387750c52))))) (q (q (q (q (w 0x1f2c4d98aab00da 0x15c03d87c115da 0x4c0b68161001e 0x1e02028c2ed000a) (w 0xb424e83ef1522 0x1407c801d0216 0xb43ba40578026 0x2aa4023805715da)) (q (w 0x4c0b681610192 0x7a2036c2ed000a 0x1934611831d08b6 0x171c161801480f7) (w 0x1ec08580b1093a 0x330403c804701f2 0x4c002816105da 0x26c203cc30302da))) (q (q (w 0x2bb43ba802d1556 0xc2c03680790fae 0x5840b680510606 0x14600780050026) (w 0x1417480c504f1 0x1b629084f70026 0x1c9c30982f1172d 0x16240af8565080e)) (q (w 0x742cf811904f2 0x4c002802d05ee 0x4c29c801a803b 0x6e176804701f2) (w 0x13dc290801d0096 0x144036804701f2 0x33040028013001e 0x26c342401d85da)))) (q (q (q (w 0x8f41e28b970132 0xcdc00d82430bf2 0x159c06983bd0772 0x11c07c84f7003a) (w 0x4c007805100da 0x1e0200dc2ed000a 0x186424e82f702b6 0x9e42c48565080e)) (q (w 0x7607c859f0232 0x15c2b383b901a5 0x6c181830b003a 0x11c00780050026) (w 0x14403684f705da 0x101c17d82788037 0x6e009801b1366 0xba457e811b0b21))) (q (q (w 0x96c157401d8bf6 0xd3c165897f002e 0x1674317831f0842 0x17ec29f801d075e) (w 0x12e00980050aee 0x8f42fc847b0b21 0x108402bc2e915fa 0x142cf81190b12)) (q (w 0x2d0411e406d8026 0x131435f407985d2 0x55c16380e11546 0x34c1e58503172e) (w 0x2efa03dc0050026 0x12e025807b00da 0x341c03780e30c5d 0x2d44cf8add069e)))))) (q (q (q (q (q (w 0xb4284838280db 0x11c429801508b6 0x3442d9806c80f7 0xc7c3d4406d81f2) (w 0x185424e85650586 0x35403683030216 0x3e42fd807b058e 0x14400d804b008e)) (q (w 0xbb40028013001e 0x266378885280f7 0x2641638a3900d9 0x14840af86e70e4e) (w 0x16241fa804701f2 0x14402581190b3e 0x1b6176800f0036 0xb4c36e84750bbd))) (q (q (w 0x1b8439489950e46 0x214c04c866f08b6 0x97c30e87e510ae 0xbdc04686188133) (w 0x171c22d81c6811b 0xc1404c8421011a 0xfd403683030612 0x180c2cf81190b12)) (q (w 0x12c02380f90a42 0x4c00780510036 0x1b61768cc1000a 0x23458b84030121) (w 0x2e5c00a845b066e 0x11c009800510a6 0x1c8432e401585da 0x22e43fa835306a2)))) (q (q (q (w 0x288c26a80b50d12 0x14e42bb8015058e 0x11c07c861d0c06 0xef411382ed0096) (w 0x246009800501a6 0x5416482c7144d 0x185430c85e7093a 0x34c1de80910606)) (q (w 0x1ec0368bbf0ace 0x14009804b008e 0x144290800f05da 0x25fc4d940158036) (w 0x26ca00ec01d0842 0x26ca025c0d30796 0x2efc08c805718c2 0x18ba00ec01d0096))) (q (q (w 0x17ec1b9802d0b3a 0x34c34886be8097 0x464489858880db 0x12c0368bbf0b3e) (w 0x1b9465783490eea 0x1c9c39286470dae 0x7402382ff08b6 0x543e087cb058e)) (q (w 0x4c00780510036 0x154a007c2ed000a 0x15941e28a17025a 0x4c2d9889504f2) (w 0x5600788cf000a 0xcb429f80b1008d 0x14176816102da 0x6d407087870026))))) (q (q (q (q (w 0x21541638cc110da 0x131402d80108037 0x3843c380050026 0xb1c660886d036a) (w 0x6c290805310aa 0x1f341638015116e 0x2cdc176800f10aa 0x2b7a007c013000a)) (q (w 0xee200ac567175e 0x159c2a8854f0472 0xba457e80788037 0x3e671800e803b) (w 0x12c57781b715d9 0x5840b6850f1946 0x4c0028cc119c6 0x4641ba4051801e))) (q (q (w 0x1b5c0368bbf0b3e 0x40c64582ff0e4a 0x143c651804b007a 0x33046718037121e) (w 0x3c0478013000a 0xa60168028807b 0xcb201ec03d00a1 0x6c014804b82da)) (q (w 0x174208405195ee 0x167455a8aab0b0a 0x2aac00d40298052 0x144014804b002a) (w 0x3c0058013000a 0x338c0814015807a 0x14dc3e64029801e 0xa445b845b19c6)))) (q (q (q (w 0x215416380150a42 0x3e007808f007a 0x561db823504a5 0x17ec309856504a5) (w 0x140415e801b002a 0x13bc007401582da 0xaf4016836a8037 0xa65df850104a6)) (q (w 0x2e5c55180ef09a9 0x8c2a983bd0a06 0x1afc02382530472 0xaf400e83bb1776) (w 0x6c176800f002a 0x140400980050ace 0x1400780150052 0x7666082ed0026))) (q (q (w 0x338c22d814d191d 0x6c42818b970e4a 0x8c2b286130bce 0x15c023850504a6) (w 0x3c00a8521057a 0x6c1768013000a 0x3c280801d00fa 0x561ab8340801f)) (q (w 0x243c28787fb07a9 0x1e82005c1a30016 0xc0c30d82f312a6 0xba407b861701ce) (w 0x1a142528aa28037 0xfb200ec303065e 0x3e400e861705ee 0x26cc163801b008e)))))))) (q (q (q (q (q (q (q (w 0x2c008850b172e 0x8d41de823d0bfa 0x47409a83650aaa 0x2e841238ce302c2) (w 0x141768cc104ae 0x572005c013001e 0x1400580ff013a 0x2e57b8013001e)) (q (w 0x6e06b86c503fd 0x33043e080370219 0x5a42e48396803b 0x1a7c37581670a32) (w 0x1f0401b8903009e 0x2154660884b003a 0xa60178ca2803b 0xc92016c2e901bd))) (q (q (w 0x162408f8a330a92 0x1112017c40707de 0x186430b8bbf0aca 0x2a8c18182f70d7e) (w 0xd5c0db80cb016a 0x2e5c4db89b3058e 0x338c01780110a16 0xb402385ad1982)) (q (w 0x4c002800f0016 0xb945df402f85da 0x127435f8c0515ce 0xb6c07c815b0ef6) (w 0x215442787c1006e 0x140098cc11096 0x5ac04187f0807b 0xbc2af82dd018e)))) (q (q (q (w 0x4c00780051982 0x162408f843a805f 0x6a025c02f080a 0x26cc0658aa3098a) (w 0x338c2858b97136e 0x3c00980051982 0x4845af81dc8037 0x26cc163805181f2)) (q (w 0x338c651850b172e 0x12c00d804709f2 0x3c1768cc10316 0xbc212802f0016) (w 0x4c002802f0f7a 0x5ec38783968017 0x128424f84490b92 0x6e04a81bb0a32))) (q (q (w 0x6c017cce3006d 0x1b9c4b986a90dd6 0x218c429845b09be 0x215c425885f10aa) (w 0x14e42bb8cc10fca 0x345201bc00f0026 0x12e3ed88c5184e 0x1f5c3e587b90035)) (q (w 0x133414c80388037 0x6c3e6403995b2 0x2d4c5da83090072 0x1a2c391869f0a5e) (w 0x1a5c49886450de6 0x12c1ab83410d32 0x14e42bb8cc10116 0xdc163800f0026))))) (q (q (q (q (w 0xb3467182ed008e 0x2e840b0824706ca 0x109c009800f000a 0x2804462401b8016) (w 0x7c05740398fb6 0xc2439385e508ba 0x1fd445280b50446 0x11c46088b90f96)) (q (w 0x12e1ab82c705da 0xbfc3eb801f0739 0x14e42bb804b0142 0x148416382ed008e) (w 0x28445b405386ae 0x22c01c80530f9a 0x148416382ed008e 0x330400d8ce300a7))) (q (q (w 0xfd401b8013001e 0x2c21382ed008e 0x137c4bb834080af 0x34540ab87c306ae) (w 0x1c9202ec45b058e 0x91c2c382ff0b86 0x322c031845b00ba 0xfd401b805719c6)) (q (w 0x109c005800f1982 0xbaa02bc2ed008e 0x1bac33486cf0722 0x67c22485190dee) (w 0x109c07c83d302aa 0x128424f81a700bb 0x109c29c85770376 0x215442f88570fca)))) (q (q (q (w 0x11c4023885308b6 0xbc17680050026 0x11c2138cc1006e 0xbb4002801308e2) (w 0x1f0c323801480db 0x116c17f85370e4e 0x338c01c80531916 0x1484123806d058e)) (q (w 0x11c02b85850b12 0x141768cc108e2 0x3c2d6800b0026 0x3e422d8210802b) (w 0x6a202bc7db118a 0x26cc27f801702ae 0x140c008850b136e 0x3c5cb85771982))) (q (q (w 0x54005801799c6 0x1e667189b280db 0x444db807b836e 0x56660801500da) (w 0x1ccc0ca80730355 0x338c10187c101f6 0x1aa4334839706c2 0xa7c37b83050612)) (q (w 0x1d64083845100ee 0x217c42a886310a6 0x33043f288571096 0x1b6002801305da) (w 0x1fd41fe80bf0d85 0x230445c88c50f96 0x330424787cc80e7 0xef422d8b1680ef)))))) (q (q (q (q (q (w 0xb342d3806f00e6 0x58400d8c330876 0x2dbc02380530116 0x4c2bb82ed1982) (w 0x100c2138415000a 0x5409d807700da 0x4a00dc00f0016 0x2fc2ae407392fe)) (q (w 0x231445b87f50096 0xbb402388c11172 0x294671801a8097 0x5600a8cc10276) (w 0x26ca00dccc1136d 0x338c00d8011036e 0x2c00a8077802e 0x301435f80a6802b))) (q (q (w 0xa4c005802705ee 0x4c002801508fe 0x7dc27a8038804f 0x330404586af0d66) (w 0x2c00785390aee 0x11fc02384270b7a 0xbb40098015000a 0x2946718027058e)) (q (w 0x540098cc100aa 0xba40c44027800a 0x127426284908073 0xed45478a0f052a) (w 0x57201cc55f0072 0xbb401c8047007a 0x212c00a80050026 0x218c42a80271982)))) (q (q (q (w 0x10a201ccce3001e 0x21b443588670a6a 0x1d201eccc10f86 0x1f6c0c4849d00aa) (w 0x2c0138013002a 0xf427a8005001e 0x1400980150016 0x2e6718039004e)) (q (w 0x2c6718055121d 0x1400980151982 0x1afc19781628017 0x1e8200ac2f7180a) (w 0xb1c02780bb02ce 0x21bc436887b034a 0x3c660884b0fd2 0x2c203818f040a))) (q (q (w 0x72013c2e30026 0x3543db401d801e 0x1f6c02780f902ce 0x204c1ab801e8073) (w 0x88c3a440398072 0x1f341ab80f90c4a 0xb1c01c88c711a6 0x11c0068027003a)) (q (w 0x16342388ce3040a 0x101c2c485a1031e 0x4c2bb82ed05c6 0x2c08c800f000a) (w 0x11c42018072801b 0x22a00ec0050026 0x212c00e804719c6 0x9e00682ed1982))))) (q (q (q (q (w 0x128424f83f500b9 0x11c22d81bb006e 0x4ec67184710f82 0x217c42a885300da) (w 0x15dc17687e510ae 0x3c00280130a72 0x1f6a01bc00d084e 0x12a01cc8c50552)) (q (w 0xb1c05080b5060a 0xf61ab82ed008e 0xf43e5845b01b5 0x46429c803906ae) (w 0x14c17680470016 0x7401b8577004e 0x3304009800f001a 0x4c002827b19c6))) (q (q (w 0x1684016400d8016 0x1b14102814f081a 0x32c55184c501ae 0x26dc08c8ce31366) (w 0x2c0068b970a16 0x33040098005001e 0x14642e08624803b 0x225c11186f70e92)) (q (w 0x9e1ab80f90b66 0x227c05182d70541 0xc24013880511ba 0x15dc07c80b5060a) (w 0x97c03c8357058e 0x142c176801d008e 0x345cb89b70022 0x5c660800f0016)))) (q (q (q (w 0x4c002827b001a 0x338c014400d8016 0x5e00680131982 0x1ec008401d8036) (w 0x9ec00b800d003a 0x460058013000a 0x330c37382150201 0x3f43e18269190a)) (q (w 0x21ac671845b121e 0x340478cc11096 0x5e00581190022 0x2aa00eccc1005d) (w 0x36c290854b1806 0xd5c17b8cc3042a 0x3f422d813b04d2 0x23c645890f00c6))) (q (q (w 0x338c0e481ed0232 0x6d40ce8cc2804f 0x3f43e6826901f2 0x4640478cc1121e) (w 0x234c1ab8ce3003a 0x5c00e82c7004e 0x3c00280131982 0x36008800d0016)) (q (w 0x9ec006801100ed 0x2e00980050016 0xeac2f3897b0f3d 0xc0c185877b17fe) (w 0x36660884b000a 0x3e4006820f0331 0x218c660884b0046 0x114429845b001e))))))) (q (q (q (q (q (q (w 0x1400583a1008e 0x360d382ed0026 0xe840238cc10115 0x4c002800b008a) (w 0x4dc3b8401185da 0x1f6c02b810f07ea 0x203447288f9118a 0x11c00786030aee)) (q (w 0x1400580450742 0x3400882ed0026 0x48402c8784802f 0x1c743ca401d8142) (w 0x1f2c3ba845b0756 0x4400b806b003a 0x2c02283a1008e 0xb1c1768013000a))) (q (q (w 0x2c72006cce3001a 0x338c66080118212 0x44c002800b001a 0x3600580050026) (w 0x109406f40178036 0x1b141be814f0316 0x144425e80ad01ae 0x6c02880468037)) (q (w 0x13c428589b30196 0x4c1768b97058e 0x34005800f000a 0x345cb401b802e) (w 0x24c426880cc803b 0x26cc065874d1546 0x7416385030a16 0x34002800b001e)))) (q (q (q (w 0x5e671801b002e 0x157c17e800f0649 0x2c00b80050026 0x26cc026851e802f) (w 0xbb404f805f0a06 0x68c00680050016 0xc92006cce3002e 0x2c006855f05fa)) (q (w 0x160098005001e 0x2e00284690dd1 0x3c2006c0051165 0xbac56c81530032) (w 0x296a007c2b901f2 0x4da009c0051982 0x338c684401787ea 0x9467189d08037))) (q (q (w 0x76002800d1982 0x25c4e881710255 0x22742768a6300de 0x1a7c05940258426) (w 0x262c1a883530e42 0xb1c48580b50d12 0x71c00b876a804f 0x13dc4e5845b021e)) (q (w 0x2744301889d0c3a 0x740128047067a 0x340098125058e 0x16bc40088d905da) (w 0x2343c64017800a 0x9c18180170616 0x14e42d788d91002 0x9402386030c3a))))) (q (q (q (q (w 0x4c09282c7003a 0x144e882ed001a 0x35418f835c802f 0x274419e8017119e) (w 0x11c109889d0d82 0x494163801d004a 0xbb4002800d0026 0x1b04129401799c6)) (q (w 0x3400e8213113a 0x2f9200bc017000a 0x338c4e881b70062 0x4e0028013002e) (w 0x1c4c05c812f015d 0x2d418480e50b5e 0x44200bc2c706ae 0x5a00ec2e30082))) (q (q (w 0xb8c00e85af058a 0x484050835d1396 0x61401280cb008e 0x14e410982ed13a2) (w 0x4c1c9889d001a 0x1452d8125058e 0x78a006cce31982 0xec2d788cf19c6)) (q (w 0x274400880088027 0x338c6608013113a 0x692006c005001a 0x69a008ccc10012) (w 0x60a009ccc10012 0x11c27d879506aa 0x440028213010e 0x4c66080090fb2)))) (q (q (q (w 0x51c006401785da 0x275c597801705da 0x1e546608009000a 0x11c1c5890f0646) (w 0x1f644eb8b2f010e 0x330400482ed0f9a 0x14109800d0022 0x2cba00bcce30026)) (q (w 0x5c00289d70812 0x5e6718cc10012 0x1e3200ecce302ed 0x242c0758047098a) (w 0x1a1c16382ed1446 0x16e4003849d1836 0x5c00281290b6a 0x5c03e801d001a))) (q (q (w 0xb0c00e4025801a 0xbdc02384f7117e 0x94185878d098a 0x16e42da8007093a) (w 0x319409481cf1836 0x1f400282ed1982 0x31a00ec017001a 0x58c2fd8ae707ce)) (q (w 0x14109854f02de 0x3400b855f00fa 0x4a200ec01d004b 0x7400b80050152) (w 0xaf400a80e8804f 0x74013855f182a 0x3403e82ed1982 0x16d40944015802e)))))) (q (q (q (q (q (w 0x5400b80050076 0x2cba00ac0250246 0x3304004801799c6 0x2c538401d800a) (w 0x310c019814305c6 0x24c43a68047137a 0x1a7c0738b2f0656 0xbb45a98b2d19c6)) (q (w 0xd5c1f5800d0b7a 0x33046328015187a 0x2e0028c1b058e 0x11c073849d0101) (w 0x310c15c82f9178a 0x107434f81571316 0xd5c1f582ed176a 0x1c46864025858e))) (q (q (w 0x874030869902a6 0x17845258bc4804f 0x9434f85450e96 0x23a43b58027176a) (w 0xc0c16388d91002 0x18840618046804b 0x1914345873f001e 0xd0434c86971262)) (q (w 0xb1c17685790afa 0x124245400f8b6a 0x1c844ca8cab01ba 0x19a400080190042) (w 0xc10d86630cca 0x631b86770d92 0xd5c12482970761 0xb1c17780008033)))) (q (q (q (w 0x8240388a868003 0xa010c0f503ca 0x401082f9133a 0x1da400780190c6e) (w 0x16d43fe88d50f16 0xc0c1638357004a 0x5c184830b060a 0x74006838b0016)) (q (w 0x30f46608c651836 0x73c00283eb002a 0x338c5924001800a 0x401d81cf0b6a) (w 0x2e22000c0051982 0x11c34f873f097a 0xbb43a680a11262 0x7408b8c43002e))) (q (q (w 0x33046328015187a 0x40028c1b058e 0xb7c5974003801a 0xe2c00181a3022a) (w 0x14660800107d6 0x338c3ed4001801a 0x172c0a085508007 0x262c48b89f3042a)) (q (w 0x45a9869f0d46 0x141098cc10012 0x330400482ed0036 0x330400480150006) (w 0x275a001c0130022 0xc671890f0716 0x3304004800d000a 0x275c1d58b1c8017))))) (q (q (q (q (w 0x3467187c3007e 0x2c66080090002 0x10ea001c003000a 0x157c54784570056) (w 0x1400a82130c56 0xbb4000800d0006 0x2b8c26281888017 0xc10980cb02ba)) (q (w 0x54557800d0002 0x2c6c6608c9513ae 0x6671800b000a 0x240008c6b0f7d) (w 0x1667180039982 0x2e63580010111 0x1aa427d8bb51091 0xa7c33d86f70f3a))) (q (q (w 0x1bc134875706f2 0x365b48845142e 0x3e197807f07a5 0x5b4098854b1985) (w 0x90c00784870232 0x8f42fc86170c26 0x3e3df813b149e 0x20bc66089751061)) (q (w 0xf7400088390f7e 0x116c007875708a2 0x211441d8643008e 0x3402d883916d2) (w 0x3304418882f0f7e 0x4002800b006a 0x140378798800b 0x20e4023845b0c86)))) (q (q (q (w 0x1efc006803500b6 0x2c6608831105e 0x19c5da40058002 0x144248357003e) (w 0x20ec3df800d1072 0x3304418882f108a 0xfc46718c6b0002 0x41f840058002)) (q (w 0x240118252801b 0x140058cc10f7e 0x25cc0bc400f8002 0x3c42483690dce) (w 0x1efc0228009006a 0x1c644178cc11062 0x4002800b0556 0x31ac0008b6919c6))) (q (q (w 0x212002c00107e2 0x11943f1400b8d06 0x1940738479092e 0x3e01a80431072) (w 0x190c22d813d09cd 0x3c38c800b1072 0x20c4417884906ae 0x41411e85250b9a)) (q (w 0x421383b3006a 0x1466080090d06 0x32ac40e858a8017 0x1494005806f023e) (w 0x1a0c1d9884906ae 0x143df8009084e 0x46608831105e 0xecc049400b99c6))))))))) (q (q (q (w 0x14213847f0526 0x44178cc11062 0x24386400b8016 0x4660800b0013) (w 0x2c00080688017 0xd400380928017 0x20c400284270012 0x2c000882f1982)) (q (w 0x1600083f118d6 0x31ac00280010371 0x46608cea800f 0x1400080d88013) (w 0x31ac417400598d6 0x31ac05e400b8002 0x3e00380011982 0x240078c6b0125))) (w 0xc00380010016 0x19fc671800d000a 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1873 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h57 h59 h61 h95 h97 h104 h110
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z890 18),Z1880,(R Z3016 u121 121)⟩,⟨⟨Z330,Z4083,Z330,Z330⟩,Z1156,(R u110 (R u98 Z2160 98) 110),Z3546⟩,⟨Z542,(R Z1391 u123 123),(R u110 Z2369 110),Z3774⟩,⟨(R u110 Z715 110),(R u127 (R u95 Z1592 95) 127),Z2732,Z3928⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4026 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z962,(R u110 (R u98 Z1936 98) 110),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z363,Z4112,Z363,Z363⟩,(R Z1205 u23 23),Z2228,Z3615⟩,⟨Z588,Z1424,Z2488,Z3835⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1663 1) 34),Z2789,Z3946⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4044,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1010 82),Z2013,Z3333⟩,⟨⟨(R u1 Z420 1),Z4129,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1229,Z2257,Z3665⟩,⟨Z617,(R (R Z1469 u31 31) u61 61),(R u55 Z2601 55),Z3874⟩,⟨Z792,Z1769,(R u55 Z2862 55),Z3965⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4063,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1077 18),Z2086,Z3460⟩,⟨⟨Z498,Z4149,Z498,Z498⟩,(R u82 Z1325 82),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3737⟩,⟨Z645,Z1515,Z2679,Z3907⟩,⟨Z818,(R u34 Z1810 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z907 82),Z1893,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z334,Z4093,Z334,Z334⟩,Z1161,(R (R Z2193 u47 47) u59 59),Z3574⟩,⟨Z547,Z1399,(R u110 Z2375 110),Z3800⟩,⟨Z724,(R u127 (R u95 Z1598 95) 127),(R (R Z2750 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4030 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),(R u55 Z1961 55),Z3221⟩,⟨⟨Z384,Z4116,Z384,Z384⟩,Z1214,Z2233,Z3619⟩,⟨Z594,Z1430,(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨Z780,(R u34 Z1719 34),Z2802,Z3951⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4049,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1032,Z2025,Z3341⟩,⟨⟨(R u65 Z440 65),Z4134,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1256,Z2262,Z3697⟩,⟨Z624,(R u95 Z1475 95),Z2623,Z3879⟩,⟨Z796,Z1781,(R u55 Z2869 55),Z3970⟩⟩,⟨⟨⟨Z293,Z4068,Z293,Z293⟩,(R u18 Z1087 18),Z2103,Z3467⟩,⟨⟨Z513,Z4153,Z513,Z513⟩,(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3756⟩,⟨Z652,Z1538,Z2690,Z3912⟩,⟨Z822,(R u98 Z1828 98),(R u57 Z2966 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4017 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z914 82),(R Z1900 u97 97),Z3112⟩,⟨⟨Z342,Z4103,Z342,Z342⟩,(R u95 Z1172 95),Z2211,Z3582⟩,⟨Z556,Z1404,Z2435,Z3817⟩,⟨(R (R Z747 u31 31) u47 47),Z1620,Z2767,Z3938⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4035,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z982 18),(R u55 Z1974 55),Z3317⟩,⟨⟨(R Z401 u104 104),Z4120,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1218,Z2242,Z3635⟩,⟨Z605,Z1437,(R u98 (R u82 Z2577 82) 98),Z3859⟩,⟨Z784,(R u98 Z1736 98),(R u63 (R u55 Z2811 55) 63),Z3956⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4054,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1058,Z2031,Z3415⟩,⟨⟨(R u65 Z447 65),Z4139,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1293 18),Z2268,Z3718⟩,⟨Z631,Z1501,(R (R Z2642 u119 119) u123 123),Z3897⟩,⟨Z808,Z1792,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨Z302,Z4072,Z302,Z302⟩,(R u18 Z1095 18),(R u34 Z2119 34),Z3493⟩,⟨⟨Z524,Z4158,Z524,Z524⟩,(R Z1362 u31 31),(R u110 Z2359 110),Z3761⟩,⟨Z664,Z1542,Z2696,Z3917⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R u57 Z2972 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4022 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,Z937,(R u34 Z1911 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z347,Z4107,Z347,Z347⟩,Z1197,(R (R Z2221 u111 111) u123 123),Z3595⟩,⟨Z564,Z1413,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3824⟩,⟨Z755,(R (R Z1631 u31 31) u64 64),Z2782,Z3942⟩⟩,⟨⟨⟨Z176,Z4040,Z176,Z176⟩,(R u82 Z998 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3325⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,Z1225,Z2253,Z3644⟩,⟨Z613,Z1441,Z2594,Z3864⟩,⟨Z788,(R u98 Z1742 98),(R u63 (R u55 Z2823 55) 63),Z3961⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4058,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1070,(R u57 Z2070 57),Z3445⟩,⟨⟨(R Z484 u2 2),Z4143,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1305 18),Z2273,Z3724⟩,⟨Z637,Z1507,Z2655,Z3902⟩,⟨Z813,(R Z1796 u97 97),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3979⟩⟩,⟨⟨⟨Z318,Z4077,Z318,Z318⟩,(R u82 Z1113 82),(R u98 Z2145 98),Z3505⟩,⟨⟨Z531,Z4164,Z531,Z531⟩,(R (R Z1367 u31 31) u59 59),(R u110 Z2364 110),Z3765⟩,⟨(R Z694 u46 46),(R u127 (R u95 Z1583 95) 127),(R u55 Z2701 55),Z3923⟩,⟨(R u82 (R u65 Z859 65) 82),Z1866,Z3003,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4008,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 (R Z900 u2 2) 18),Z1881,Z3071⟩,⟨⟨Z331,Z4085,Z331,Z331⟩,(R u95 Z1157 95),(R u110 (R u98 Z2161 98) 110),Z3553⟩,⟨Z543,Z1394,(R u110 Z2370 110),Z3793⟩,⟨(R u110 Z716 110),(R u127 (R u95 Z1594 95) 127),Z2736,Z3929⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4027 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,Z964,(R u98 Z1937 98),(R (R (R Z3200 u46 46) u61 61) u64 64)⟩,⟨⟨Z377,Z4113,Z377,Z377⟩,Z1210,Z2229,Z3616⟩,⟨Z589,Z1426,Z2511,Z3837⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),Z2793,Z3947⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4045,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1011 82),Z2016,Z3335⟩,⟨⟨(R u1 Z421 1),Z4131,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,Z2258,Z3670⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),(R u55 Z2606 55),Z3875⟩,⟨Z793,Z1777,(R u55 Z2863 55),Z3966⟩⟩,⟨⟨⟨Z275,Z4064,Z275,Z275⟩,(R u18 Z1081 18),Z2091,Z3462⟩,⟨⟨Z504,Z4150,Z504,Z504⟩,(R u82 Z1328 82),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3738⟩,⟨Z646,Z1516,Z2680,Z3908⟩,⟨Z819,(R u34 Z1811 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z909 82),Z1894,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z335,Z4095,Z335,Z335⟩,(R u95 Z1163 95),(R (R Z2195 u47 47) u59 59),Z3575⟩,⟨Z548,Z1400,(R u110 Z2377 110),Z3810⟩,⟨Z725,(R u127 (R u95 Z1599 95) 127),(R (R Z2752 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4032 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z972 18),(R u55 Z1964 55),(R u110 Z3222 110)⟩,⟨⟨Z385,Z4117,Z385,Z385⟩,Z1215,Z2235,Z3620⟩,⟨Z596,Z1432,(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨Z781,(R u34 Z1723 34),Z2804,Z3952⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4050,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1043,Z2026,Z3372⟩,⟨⟨(R u65 Z441 65),Z4135,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1283 u121 121),Z2265,Z3704⟩,⟨Z626,(R u95 Z1487 95),Z2624,Z3881⟩,⟨Z797,Z1789,Z2872,Z3971⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4069,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1088 18),(R (R Z2111 u97 97) u121 121),Z3488⟩,⟨⟨Z518,Z4154,Z518,Z518⟩,(R u82 Z1334 82),(R u110 Z2356 110),Z3758⟩,⟨Z653,Z1539,Z2691,Z3913⟩,⟨Z823,(R u98 Z1829 98),(R u57 Z2968 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4018 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R Z916 u66 66) 82),(R Z1903 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z344,Z4104,Z344,Z344⟩,(R Z1178 u119 119),(R (R Z2217 u111 111) u123 123),Z3589⟩,⟨Z557,Z1406,Z2453,Z3820⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2773,Z3939⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z983 18),(R u55 Z1977 55),Z3318⟩,⟨⟨(R Z403 u104 104),Z4122,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1222,Z2247,Z3637⟩,⟨Z608,Z1438,(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨Z785,(R u98 Z1737 98),(R u63 (R u55 Z2814 55) 63),Z3957⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1064,Z2034,Z3424⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),Z2269,Z3719⟩,⟨Z632,Z1502,(R (R Z2645 u119 119) u123 123),Z3899⟩,⟨Z809,(R Z1793 u97 97),(R (R Z2907 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨Z305,Z4073,Z305,Z305⟩,(R u82 Z1103 82),(R u34 Z2125 34),Z3495⟩,⟨⟨Z525,Z4160,Z525,Z525⟩,(R (R Z1363 u31 31) u59 59),(R u110 Z2361 110),Z3762⟩,⟨Z666,Z1545,Z2697,Z3918⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1850 u104 104),Z2977,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4023 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z940 u23 23),(R u34 Z1917 34),(R Z3123 u128 128)⟩,⟨⟨Z352,Z4108,Z352,Z352⟩,Z1199,(R (R Z2222 u111 111) u123 123),Z3596⟩,⟨Z565,Z1414,(R (R Z2460 u47 47) u64 64),Z3829⟩,⟨(R u95 Z756 95),(R u95 Z1638 95),Z2783,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z184,Z4041,Z184,Z184⟩,(R u82 Z1000 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3327⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1226,Z2254,Z3651⟩,⟨Z614,Z1442,(R u55 Z2595 55),Z3866⟩,⟨Z789,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 (R Z2829 u23 23) 55),Z3962⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4059,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1072,(R u57 Z2076 57),Z3452⟩,⟨⟨Z486,Z4144,Z486,Z486⟩,(R u82 Z1316 82),Z2275,Z3730⟩,⟨Z638,Z1509,Z2656,Z3903⟩,⟨Z814,Z1799,(R u57 Z2921 57),Z3980⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4078,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1115 82),(R u110 (R u98 Z2148 98) 110),Z3521⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,(R u95 Z1372 95),(R u110 Z2365 110),Z3767⟩,⟨(R Z695 u46 46),(R u127 (R u95 Z1586 95) 127),(R u55 Z2704 55),Z3924⟩,⟨(R u82 (R u65 Z862 65) 82),Z1867,Z3004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4009,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z902 82),Z1886,Z3087⟩,⟨⟨Z332,Z4087,Z332,Z332⟩,Z1158,Z2170,Z3560⟩,⟨Z544,Z1395,(R u110 Z2371 110),Z3794⟩,⟨(R u110 Z717 110),(R u127 (R u95 Z1595 95) 127),(R (R Z2747 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4028 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,Z967,(R u110 (R u98 Z1948 98) 110),(R (R (R Z3201 u46 46) u61 61) u64 64)⟩,⟨⟨Z380,Z4114,Z380,Z380⟩,Z1211,Z2230,Z3617⟩,⟨Z590,Z1427,(R (R Z2538 u97 97) u121 121),Z3840⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),Z2794,Z3949⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,(R u82 Z1012 82),Z2019,Z3337⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u57 Z1239 57),Z2259,Z3686⟩,⟨Z621,(R (R Z1471 u31 31) u61 61),(R u55 Z2607 55),Z3876⟩,⟨Z794,Z1778,(R u55 Z2865 55),Z3967⟩⟩,⟨⟨⟨Z287,Z4065,Z287,Z287⟩,(R u18 Z1082 18),Z2094,Z3463⟩,⟨⟨(R Z510 u66 66),Z4151,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3739⟩,⟨Z650,Z1533,Z2681,Z3909⟩,⟨Z820,(R u34 Z1813 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4015,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),Z1898,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,(R u95 Z1166 95),(R (R Z2196 u47 47) u59 59),Z3578⟩,⟨Z551,Z1401,(R u110 Z2380 110),Z3813⟩,⟨Z726,Z1606,Z2753,Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4033 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z974 18),(R u55 Z1968 55),(R u110 Z3223 110)⟩,⟨⟨Z387,Z4118,Z387,Z387⟩,Z1216,Z2239,Z3632⟩,⟨Z599,Z1433,(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),Z2805,Z3954⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4051,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1046 u23 23),Z2028,Z3385⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2266,Z3706⟩,⟨Z628,(R Z1498 u125 125),Z2630,Z3895⟩,⟨Z804,Z1790,(R Z2885 u64 64),Z3972⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4070,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),(R (R Z2115 u97 97) u121 121),Z3489⟩,⟨⟨Z519,Z4156,Z519,Z519⟩,Z1341,(R u110 Z2357 110),Z3759⟩,⟨Z657,Z1540,Z2692,Z3914⟩,⟨Z824,(R u98 Z1839 98),(R u57 Z2969 57),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4019 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,Z917,Z1905,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z345,Z4105,Z345,Z345⟩,Z1182,(R Z2218 u111 111),Z3591⟩,⟨Z558,Z1407,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3821⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2776,Z3940⟩⟩,⟨⟨⟨Z161,Z4038,Z161,Z161⟩,(R u18 Z985 18),(R Z1980 u47 47),Z3319⟩,⟨⟨(R Z404 u104 104),Z4123,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1223,Z2250,Z3639⟩,⟨Z611,Z1439,(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨Z786,(R u98 Z1739 98),(R u63 (R u55 Z2817 55) 63),Z3959⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4056,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1065,Z2064,Z3437⟩,⟨⟨(R u65 Z452 65),Z4141,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1299 18),Z2270,Z3721⟩,⟨Z633,Z1503,(R (R Z2646 u119 119) u123 123),(R Z3900 u23 23)⟩,⟨Z810,(R Z1794 u97 97),(R (R Z2908 u104 104) u119 119),Z3976⟩⟩,⟨⟨⟨Z309,Z4074,Z309,Z309⟩,(R u82 Z1107 82),(R u34 Z2131 34),Z3496⟩,⟨⟨Z529,Z4161,Z529,Z529⟩,(R (R Z1364 u31 31) u59 59),(R u110 Z2362 110),Z3763⟩,⟨Z670,Z1546,Z2699,Z3919⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z2978,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4024 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,Z950,(R u34 Z1918 34),Z3177⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,Z1200,Z2223,Z3613⟩,⟨Z575,Z1420,(R u110 Z2474 110),Z3830⟩,⟨(R u95 Z764 95),(R u95 Z1640 95),Z2787,Z3944⟩⟩,⟨⟨⟨Z185,Z4042,Z185,Z185⟩,(R u82 Z1007 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3328⟩,⟨⟨(R u1 Z411 1),Z4127,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,Z2255,Z3661⟩,⟨Z615,Z1447,Z2597,Z3868⟩,⟨Z790,Z1746,Z2859,(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1074,(R u57 Z2080 57),Z3456⟩,⟨⟨Z489,Z4145,Z489,Z489⟩,(R u82 Z1319 82),Z2276,Z3733⟩,⟨Z639,Z1510,Z2670,Z3904⟩,⟨Z815,(R u34 Z1800 34),(R u57 Z2922 57),(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z328,Z4079,Z328,Z328⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3524⟩,⟨Z536,(R u95 Z1378 95),(R u110 Z2367 110),Z3769⟩,⟨Z702,(R u127 (R u95 Z1588 95) 127),(R u55 Z2713 55),Z3925⟩,⟨(R u82 (R u65 Z864 65) 82),Z1873,Z3007,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4010,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z906 82),Z1892,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z333,Z4091,Z333,Z333⟩,(R u95 Z1160 95),(R (R Z2191 u47 47) u59 59),Z3572⟩,⟨Z545,Z1398,(R u110 Z2374 110),Z3795⟩,⟨Z718,(R u127 (R u95 Z1597 95) 127),(R (R Z2748 u119 119) u125 125),Z3931⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4029 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,Z1958,(R u110 Z3220 110)⟩,⟨⟨Z382,Z4115,Z382,Z382⟩,Z1212,Z2231,Z3618⟩,⟨Z593,Z1429,(R (R Z2539 u97 97) u121 121),Z3841⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),Z2795,Z3950⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4048,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1023,Z2020,Z3339⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),Z2261,Z3690⟩,⟨Z622,(R (R Z1473 u31 31) u61 61),(R u55 Z2613 55),Z3878⟩,⟨Z795,Z1780,(R u55 Z2866 55),Z3969⟩⟩,⟨⟨⟨Z288,Z4067,Z288,Z288⟩,(R u18 Z1083 18),Z2097,Z3465⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,(R u82 Z1331 82),(R u110 Z2307 110),Z3741⟩,⟨Z651,Z1536,Z2682,Z3911⟩,⟨Z821,(R u98 Z1827 98),Z2965,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4016,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z912 82),(R Z1899 u97 97),Z3111⟩,⟨⟨Z341,Z4101,Z341,Z341⟩,(R u95 Z1169 95),Z2200,Z3579⟩,⟨Z554,Z1403,(R u110 Z2381 110),Z3816⟩,⟨Z735,Z1617,Z2762,Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z981 18),(R u55 Z1970 55),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z400,Z4119,Z400,Z400⟩,Z1217,Z2240,Z3633⟩,⟨Z600,Z1436,(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z783,(R u98 Z1735 98),(R u63 (R u55 Z2808 55) 63),Z3955⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4053,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1053,Z2029,Z3395⟩,⟨⟨(R u65 Z446 65),Z4137,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1290 18),Z2267,Z3716⟩,⟨Z630,Z1500,(R (R Z2641 u119 119) u123 123),Z3896⟩,⟨Z807,Z1791,Z2898,Z3973⟩⟩,⟨⟨⟨Z300,Z4071,Z300,Z300⟩,(R u18 Z1094 18),Z2117,Z3491⟩,⟨⟨Z522,Z4157,Z522,Z522⟩,Z1349,(R u110 Z2358 110),Z3760⟩,⟨Z663,Z1541,Z2693,Z3916⟩,⟨Z828,(R u98 Z1840 98),(R u57 Z2971 57),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4020 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,Z926,(R u34 Z1906 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z346,Z4106,Z346,Z346⟩,Z1196,(R (R Z2219 u111 111) u123 123),Z3593⟩,⟨Z559,Z1412,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3823⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z2781,Z3941⟩⟩,⟨⟨⟨Z172,Z4039,Z172,Z172⟩,(R u82 Z997 82),Z1997,Z3321⟩,⟨⟨(R Z405 u104 104),Z4124,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1224,Z2252,Z3641⟩,⟨Z612,Z1440,(R u98 (R u82 Z2587 82) 98),Z3863⟩,⟨Z787,(R u98 Z1740 98),(R u63 (R u55 Z2820 55) 63),Z3960⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4057,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1069,(R u57 Z2067 57),Z3439⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,(R u18 Z1303 18),Z2271,Z3722⟩,⟨Z634,Z1504,Z2647,Z3901⟩,⟨Z812,(R Z1795 u97 97),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3977⟩⟩,⟨⟨⟨Z315,Z4075,Z315,Z315⟩,(R u82 Z1109 82),(R u34 Z2137 34),Z3498⟩,⟨⟨Z530,Z4163,Z530,Z530⟩,(R (R Z1366 u31 31) u59 59),(R u110 Z2363 110),Z3764⟩,⟨Z671,Z1547,Z2700,(R Z3922 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,Z2991,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4025 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,Z961,(R u34 Z1924 34),(R (R (R Z3198 u46 46) u61 61) u64 64)⟩,⟨⟨Z356,Z4110,Z356,Z356⟩,Z1202,Z2224,Z3614⟩,⟨Z584,Z1423,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3833⟩,⟨(R u95 Z767 95),(R Z1658 u128 128),Z2788,Z3945⟩⟩,⟨⟨⟨Z187,Z4043,Z187,Z187⟩,(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z3331⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1228,Z2256,Z3663⟩,⟨Z616,Z1452,Z2598,Z3873⟩,⟨Z791,Z1766,(R u55 Z2860 55),Z3964⟩⟩,⟨⟨⟨Z262,Z4061,Z262,Z262⟩,Z1076,(R u57 Z2083 57),Z3458⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,(R u82 Z1323 82),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3735⟩,⟨Z643,Z1513,Z2678,Z3906⟩,⟨Z816,(R u34 Z1802 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z329,Z4081,Z329,Z329⟩,Z1126,(R u110 (R u98 Z2154 98) 110),Z3525⟩,⟨Z539,(R u95 Z1384 95),(R u110 Z2368 110),Z3773⟩,⟨(R u110 Z704 110),(R u127 (R u95 Z1589 95) 127),(R u55 Z2716 55),Z3926⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,(R Z3015 u121 121),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
