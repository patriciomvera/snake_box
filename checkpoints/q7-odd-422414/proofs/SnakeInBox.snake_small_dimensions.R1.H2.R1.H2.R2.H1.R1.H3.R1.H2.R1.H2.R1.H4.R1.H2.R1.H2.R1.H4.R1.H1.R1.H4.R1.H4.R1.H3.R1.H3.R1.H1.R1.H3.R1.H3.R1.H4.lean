import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s927148 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 14832771277) (lf 128653330300956) (lf 1161964990027153418)) (node (lf 120407194837147) (lf 1794139) (lf 119861129461846) (lf 120407194837147)) (node (lf 102266259734699) (lf 128108407095464) (lf 102266259734699) (lf 102266259734699)) (node (lf 4501284810151336230954) (lf 1007735) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 112161729937549) (lf 53331750412305) (lf 10604118046) (lf 112161729937549)) (node (lf 88521357582479) (lf 68725987057693) (lf 14630748250) (lf 88521357582479)) (node (lf 4058562945234340462606) (lf 7584211047) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 12684992669) (lf 3350935) (lf 12684992669) (lf 12684992669))) (node (node (lf 7674638256168252850316) (lf 133055269994707) (lf 128654538260526) (lf 7674638256168252850316)) (node (lf 10805829777) (lf 436900847076180048) (lf 15435956326) (lf 10805829777)) (node (lf 11879653521) (lf 134156727763122) (lf 11879653521) (lf 11879653521)) (node (lf 1679561) (lf 113259361976336) (lf 1679561) (lf 1679561))) (node (node (lf 14429708439) (lf 119311441748119) (lf 12483264570) (lf 14429708439)) (node (lf 1384615) (lf 1941733) (lf 1384615) (lf 1384615)) (node (lf 12416606359) (lf 545000433883217976) (lf 12416606359) (lf 12416606359)) (node (lf 14564335817) (lf 10201333784) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1630345) (lf 52232104501263) (lf 10603487262) (lf 1630345)) (node (lf 119857371906203) (lf 121510733439179) (lf 126458199326806) (lf 119857371906203)) (node (lf 11879686315) (lf 4501501009324950503466) (lf 11879686315) (lf 11879686315)) (node (lf 102816351084699) (lf 974943) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 25840603750411) (lf 114912858316945) (lf 12482723875) (lf 25840603750411)) (node (lf 87971601760398) (lf 121510263619740) (lf 917600) (lf 87971601760398)) (node (lf 96768768688294) (lf 7449960495) (lf 96768768688294) (lf 96768768688294)) (node (lf 4228243487) (lf 3342661) (lf 4228243487) (lf 4228243487))) (node (node (lf 99516339658901) (lf 14832804051) (lf 11677958190) (lf 99516339658901)) (node (lf 319523) (lf 436899747296051232) (lf 15704391786) (lf 319523)) (node (lf 16308936883) (lf 68727597867093) (lf 16308936883) (lf 16308936883)) (node (lf 1630279) (lf 126453501706256) (lf 1630279) (lf 1630279))) (node (node (lf 31338296188951) (lf 118211594469526) (lf 1015875) (lf 31338296188951)) (node (lf 15503581351) (lf 4353927054535982596134) (lf 15503581351) (lf 15503581351)) (node (lf 12349390998) (lf 8389615707) (lf 12349390998) (lf 12349390998)) (node (lf 58829979639883) (lf 10201464856) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 1368215) (lf 114363102478534) (lf 113260301500446) (lf 1368215)) (node (lf 6936696433977169445004) (lf 120960977551514) (lf 14362280022) (lf 6936696433977169445004)) (node (lf 15906250925) (lf 129758144512170) (lf 15906250925) (lf 15906250925)) (node (lf 102816283967642) (lf 778303) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 13892722831) (lf 1728595) (lf 1015843) (lf 13892722831)) (node (lf 53328528793629) (lf 6510338079) (lf 15436914790) (lf 53328528793629)) (node (lf 1450033) (lf 62129722695761) (lf 1450033) (lf 1450033)) (node (lf 1515697) (lf 3309923) (lf 1515697) (lf 1515697))) (node (node (lf 1237015) (lf 16443449557) (lf 119859250413626) (lf 1237015)) (node (lf 1482921) (lf 106994141352965631956762658) (lf 16241279088) (lf 1482921)) (node (lf 1482805) (lf 8121147507) (lf 1482805) (lf 1482805)) (node (lf 14430052551) (lf 9664692240) (lf 14430052551) (lf 14430052551))) (node (node (lf 1269787) (lf 53332287348761) (lf 13825253454) (lf 1269787)) (node (lf 15637815465) (lf 127558852821158) (lf 15637815465) (lf 15637815465)) (node (lf 1515701) (lf 8255332411) (lf 1515701) (lf 1515701)) (node (lf 129207314784459) (lf 86871887822876) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 110511187435657) (lf 113813011087502) (lf 10604027934) (lf 110511187435657)) (node (lf 3468267126628559306774) (lf 53332555816989) (lf 126458467762266) (lf 3468267126628559306774)) (node (lf 34637770743847) (lf 68727060930667) (lf 34637770743847) (lf 34637770743847)) (node (lf 12685107381) (lf 3326211) (lf 12685107381) (lf 12685107381))) (node (node (lf 13892968591) (lf 133605092925651) (lf 119858445107246) (lf 13892968591)) (node (lf 53328528777233) (lf 6376054863) (lf 16242221170) (lf 53328528777233)) (node (lf 11879702701) (lf 4501537041969656250418) (lf 11879702701) (lf 11879702701)) (node (lf 614467) (lf 85771570872336) (lf 614467) (lf 614467))) (node (node (lf 1253527) (lf 4353854988144777773126) (lf 128655343566906) (lf 1253527)) (node (lf 125356406571176) (lf 133056612303075) (lf 16241361010) (lf 125356406571176)) (node (lf 16443154611) (lf 7986896983) (lf 16443154611) (lf 16443154611)) (node (lf 15503843527) (lf 102264782405656) (lf 15503843527) (lf 15503843527))) (node (node (lf 32437673615379) (lf 66526963769369) (lf 13825343566) (lf 32437673615379)) (node (lf 102816082665643) (lf 1908841) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416524441) (lf 563017031416119388) (lf 12416524441) (lf 12416524441)) (node (lf 6241787981) (lf 117658213859356) (lf 6241787981) (lf 6241787981))))) (node (node (node (node (lf 1171593) (lf 15906513101) (lf 10469900316) (lf 1171593)) (node (lf 120409073885339) (lf 4501428942933745877066) (lf 14362083414) (lf 120409073885339)) (node (lf 128654538801323) (lf 1925227) (lf 128654538801323) (lf 128654538801323)) (node (lf 4501284810151336230938) (lf 1007711) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 1171471) (lf 62127843434513) (lf 133051511095326) (lf 1171471)) (node (lf 87421577519247) (lf 121510733455517) (lf 1876064) (lf 87421577519247)) (node (lf 97318524510375) (lf 7584211023) (lf 97318524510375) (lf 97318524510375)) (node (lf 851282596235411612) (lf 3178821) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 7674638256168252850312) (lf 133055538430163) (lf 11677859886) (lf 7674638256168252850312)) (node (lf 10805813401) (lf 436900847076180000) (lf 133056342933606) (lf 10805813401)) (node (lf 797232803100295312) (lf 133605831098546) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1745097) (lf 117657408552976) (lf 1745097) (lf 1745097))) (node (node (lf 14429708439) (lf 118761685926086) (lf 13825065027) (lf 14429708439)) (node (lf 15503532199) (lf 2007269) (lf 15503532199) (lf 15503532199)) (node (lf 12013854871) (lf 545000433077911608) (lf 12013854871) (lf 12013854871)) (node (lf 15638077641) (lf 15369175064) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 1237135) (lf 4058707078566841499718) (lf 95668115193886) (lf 1237135)) (node (lf 119859250954395) (lf 120410684874907) (lf 128657222615126) (lf 119859250954395)) (node (lf 12684992683) (lf 130307900334283) (lf 12684992683) (lf 12684992683)) (node (lf 103366643826858) (lf 974911) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 43433863667727) (lf 114912858284177) (lf 13825064995) (lf 43433863667727)) (node (lf 87421510402190) (lf 6510338139) (lf 16241279072) (lf 87421510402190)) (node (lf 96768768688270) (lf 7449927759) (lf 96768768688270) (lf 96768768688270)) (node (lf 1548473) (lf 3244363) (lf 1548473) (lf 1548473))) (node (node (lf 117108525703317) (lf 16443416787) (lf 12482797626) (lf 117108525703317)) (node (lf 811043) (lf 1859683) (lf 133056611369066) (lf 811043)) (node (lf 133603213615283) (lf 68727597867061) (lf 133603213615283) (lf 133603213615283)) (node (lf 56630687948871) (lf 9664593936) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 6789122479188201341064) (lf 1777753) (lf 117661569302606) (lf 6789122479188201341064)) (node (lf 1892519) (lf 4353927054535982366758) (lf 1892519) (lf 1892519)) (node (lf 11946737814) (lf 8389615675) (lf 11946737814) (lf 11946737814)) (node (lf 99740291233316286277107722) (lf 133051108442136) (lf 99740291233316286277107722) (lf 99740291233316286277107722)))) (node (node (node (lf 1630359) (lf 936862535504150670) (lf 117658348077086) (lf 1630359)) (node (lf 8117288054694580748428) (lf 120410617757850) (lf 14362312790) (lf 8117288054694580748428)) (node (lf 12684992653) (lf 129758144315562) (lf 12684992653) (lf 12684992653)) (node (lf 1548349) (lf 549504033107984446) (lf 1548349) (lf 1548349))) (node (node (lf 113810124972175) (lf 63228026216531) (lf 102266258800686) (lf 113810124972175)) (node (lf 53328528793625) (lf 6376087639) (lf 15705350250) (lf 53328528793625)) (node (lf 62125695688749) (lf 1990771) (lf 62125695688749) (lf 62125695688749)) (node (lf 1515681) (lf 3342691) (lf 1515681) (lf 1515681))) (node (node (lf 17044108140563) (lf 14564368533) (lf 12483035194) (lf 17044108140563)) (node (lf 1876137) (lf 133606435250403) (lf 983152) (lf 1876137)) (node (lf 12416622771) (lf 8121147495) (lf 12416622771) (lf 12416622771)) (node (lf 15503794375) (lf 85772107743256) (lf 15503794375) (lf 15503794375))) (node (node (lf 32437673631771) (lf 66526426882121) (lf 15369617486) (lf 32437673631771)) (node (lf 15637881001) (lf 1044962122311188646) (lf 15637881001) (lf 15637881001)) (node (lf 12416622745) (lf 8255266907) (lf 12416622745) (lf 12416622745)) (node (lf 129207314800843) (lf 95667980976156) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 5033287691) (lf 1712209) (lf 15369224222) (lf 5033287691)) (node (lf 3468267126628559306766) (lf 68725718605853) (lf 14630649946) (lf 3468267126628559306766)) (node (lf 4058562945784431853606) (lf 130307900154029) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 12685107373) (lf 3350935) (lf 12685107373) (lf 12685107373))) (node (node (lf 113811198828687) (lf 133605361361107) (lf 11677728814) (lf 113811198828687)) (node (lf 53328528744465) (lf 6376054815) (lf 1876088) (lf 53328528744465)) (node (lf 11879702697) (lf 133605898215603) (lf 11879702697) (lf 11879702697)) (node (lf 680003) (lf 86871082516496) (lf 680003) (lf 680003))) (node (node (lf 14429659287) (lf 4353854988144777773078) (lf 12483166266) (lf 14429659287)) (node (lf 1368103) (lf 827491) (lf 1015928) (lf 1368103)) (node (lf 16443187381) (lf 7986798679) (lf 16443187381) (lf 16443187381)) (node (lf 15503909063) (lf 113259898847256) (lf 15503909063) (lf 15503909063))) (node (node (lf 32437673615371) (lf 119311441764505) (lf 133054732320846) (lf 32437673615371)) (node (lf 129204361732267) (lf 66528037642343) (lf 129204361732267) (lf 129204361732267)) (node (lf 12416622745) (lf 563017031416119356) (lf 12416622745) (lf 12416622745)) (node (lf 14027432139) (lf 119857237147676) (lf 14027432139) (lf 14027432139))))) (node (node (node (node (lf 1237129) (lf 15906611405) (lf 10469965852) (lf 1237129)) (node (lf 120409073901723) (lf 4501428942933745877018) (lf 14362124374) (lf 120409073901723)) (node (lf 128655344107691) (lf 4501501009324950700106) (lf 128655344107691) (lf 128655344107691)) (node (lf 4501284810151336165402) (lf 1007679) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 25840603766799) (lf 62128917192777) (lf 10604183582) (lf 25840603766799)) (node (lf 87971601793174) (lf 121510733389981) (lf 15435874400) (lf 87971601793174)) (node (lf 97318524510351) (lf 7584210991) (lf 97318524510351) (lf 97318524510351)) (node (lf 4228341807) (lf 3227973) (lf 4228341807) (lf 4228341807))) (node (node (lf 7674638256168252833928) (lf 6241820755) (lf 133052584837166) (lf 7674638256168252833928)) (node (lf 10805813393) (lf 436900847076114464) (lf 15436021862) (lf 10805813393)) (node (lf 1466419) (lf 2007157) (lf 1466419) (lf 1466419)) (node (lf 1745101) (lf 119856431841296) (lf 1745101) (lf 1745101))) (node (node (lf 1761431) (lf 118761685926038) (lf 14362001475) (lf 1761431)) (node (lf 1433767) (lf 1892455) (lf 1433767) (lf 1433767)) (node (lf 12349489318) (lf 8389615731) (lf 12349489318) (lf 12349489318)) (node (lf 15638143177) (lf 126454038577176) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 1368207) (lf 4058707078566841466894) (lf 102265185058846) (lf 1368207)) (node (lf 119859250970779) (lf 120960977617098) (lf 14362214486) (lf 119859250970779)) (node (lf 11611234445) (lf 129207851638955) (lf 11611234445) (lf 11611234445)) (node (lf 103366643826842) (lf 909407) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 10671497359) (lf 114912791199944) (lf 14362001443) (lf 10671497359)) (node (lf 1318945) (lf 6510338135) (lf 983136) (lf 1318945)) (node (lf 96768768655502) (lf 7449927727) (lf 96768768655502) (lf 96768768655502)) (node (lf 1548465) (lf 3342675) (lf 1548465) (lf 1548465))) (node (node (lf 116560313385109) (lf 14295916693) (lf 113262180548666) (lf 116560313385109)) (node (lf 10773348927599370633250) (lf 63229100089443) (lf 15704457322) (lf 10773348927599370633250)) (node (lf 16308986035) (lf 134706483601589) (lf 16308986035) (lf 16308986035)) (node (lf 118211393167559) (lf 133050571571216) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 7969822190145161576596) (lf 66526426882133) (lf 119860592590926) (lf 7969822190145161576596)) (node (lf 1384489) (lf 4353927053985891008550) (lf 1384489) (lf 1384489)) (node (lf 1515577) (lf 8255332459) (lf 1515577) (lf 1515577)) (node (lf 120410416455883) (lf 10201530392) (lf 120410416455883) (lf 120410416455883)))) (node (node (node (lf 1630375) (lf 114363102478478) (lf 119857371365406) (lf 1630375)) (node (lf 8117414157133615939732) (lf 1810525) (lf 14630518874) (lf 8117414157133615939732)) (node (lf 15906349229) (lf 129207784521898) (lf 15906349229) (lf 15906349229)) (node (lf 68723570860085) (lf 3162371) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 11745353871) (lf 102158438020455122562727954) (lf 113261375242286) (lf 11745353871)) (node (lf 53328528793617) (lf 6376087631) (lf 917605) (lf 53328528793617)) (node (lf 62125695688745) (lf 4501537042520553046098) (lf 62125695688745) (lf 62125695688745)) (node (lf 1450145) (lf 3252619) (lf 1450145) (lf 1450145))) (node (node (lf 47830836387863) (lf 16443482325) (lf 15369453626) (lf 47830836387863)) (node (lf 1482925) (lf 128658297356515) (lf 1015920) (lf 1482925)) (node (lf 12685058227) (lf 8121147479) (lf 12685058227) (lf 12685058227)) (node (lf 127008023109831) (lf 86871619387416) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 50029859676187) (lf 66526426882073) (lf 126457662455886) (lf 50029859676187)) (node (lf 1400875) (lf 127558852591782) (lf 1400875) (lf 1400875)) (node (lf 1515689) (lf 8255266875) (lf 1515689) (lf 1515689)) (node (lf 119860593524939) (lf 102265050841116) (lf 119860593524939) (lf 119860593524939)))) (node (node (node (lf 95118293082253) (lf 53331750412361) (lf 126454441230366) (lf 95118293082253)) (node (lf 3468267126628559273998) (lf 68725987057749) (lf 133055537627226) (lf 3468267126628559273998)) (node (lf 4058562945784431853582) (lf 130307430383788) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 12685107357) (lf 3326245) (lf 12685107357) (lf 12685107357))) (node (node (lf 6493974569610265067656) (lf 133605361377491) (lf 15369355310) (lf 6493974569610265067656)) (node (lf 10805829789) (lf 6375989279) (lf 1876092) (lf 10805829789)) (node (lf 11879702673) (lf 134156727894226) (lf 11879702673) (lf 11879702673)) (node (lf 811075) (lf 95667175669776) (lf 811075) (lf 811075))) (node (node (lf 14429659287) (lf 4353854988144777674774) (lf 133053390143546) (lf 14429659287)) (node (lf 1324114368224616482) (lf 1876195) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 16443220149) (lf 545000433883349080) (lf 16443220149) (lf 16443220149)) (node (lf 14027399367) (lf 117657945423896) (lf 14027399367) (lf 14027399367))) (node (node (lf 50031738740763) (lf 119311441666201) (lf 13825409102) (lf 50031738740763)) (node (lf 129205167038635) (lf 66528037642313) (lf 129205167038635) (lf 129205167038635)) (node (lf 12416524441) (lf 563017031415988284) (lf 12416524441) (lf 12416524441)) (node (lf 14832738507) (lf 10469769244) (lf 14832738507) (lf 14832738507))))) (node (node (node (node (lf 1368201) (lf 15906480269) (lf 10469998620) (lf 1368201)) (node (lf 102265185861787) (lf 4501428942933745811482) (lf 15369683030) (lf 102265185861787)) (node (lf 1417261) (lf 4501501009324950700074) (lf 1417261) (lf 1417261)) (node (lf 103916399648923) (lf 974959) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 43433863553039) (lf 62128917192721) (lf 10604216350) (lf 43433863553039)) (node (lf 87971601793166) (lf 121510666338508) (lf 15704342624) (lf 87971601793166)) (node (lf 97318524477583) (lf 7449960551) (lf 97318524477583) (lf 97318524477583)) (node (lf 4228341791) (lf 3293509) (lf 4228341791) (lf 4228341791))) (node (node (lf 5570224147) (lf 14564368595) (lf 11677925422) (lf 5570224147)) (node (lf 10805780625) (lf 436900846807679008) (lf 15436054630) (lf 10805780625)) (node (lf 12550840499) (lf 68727597867123) (lf 12550840499) (lf 12550840499)) (node (lf 125358554317000) (lf 9664462864) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 1253401) (lf 118761685827734) (lf 917571) (lf 1253401)) (node (lf 15503581351) (lf 4353927054535982596166) (lf 15503581351) (lf 15503581351)) (node (lf 12349489302) (lf 8389615723) (lf 12349489302) (lf 12349489302)) (node (lf 1663051) (lf 128653061865496) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1630351) (lf 114912858300615) (lf 10603749406) (lf 1630351)) (node (lf 1286173) (lf 120960977617050) (lf 133055269191766) (lf 1286173)) (node (lf 15906218155) (lf 129758144512202) (lf 15906218155) (lf 15906218155)) (node (lf 103366643761306) (lf 909375) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 11745239183) (lf 114912656949392) (lf 917539) (lf 11745239183)) (node (lf 18144022470681) (lf 6510338127) (lf 1015904) (lf 18144022470681)) (node (lf 96218677297294) (lf 7449731119) (lf 96218677297294) (lf 96218677297294)) (node (lf 1548449) (lf 3318163) (lf 1548449) (lf 1548449))) (node (node (lf 116560313417877) (lf 14832836821) (lf 117660227125306) (lf 116560313417877)) (node (lf 1417385) (lf 106993846205060452603936802) (lf 15704490090) (lf 1417385)) (node (lf 133053390684339) (lf 134705476960436) (lf 133053390684339) (lf 133053390684339)) (node (lf 13893181639) (lf 9664659472) (lf 13893181639) (lf 13893181639))) (node (node (lf 7969822190145161576584) (lf 66526963769431) (lf 13825212494) (lf 7969822190145161576584)) (node (lf 15637749927) (lf 127558852821190) (lf 15637749927) (lf 15637749927)) (node (lf 66524279021593) (lf 8255332443) (lf 66524279021593) (lf 66524279021593)) (node (lf 129206509478091) (lf 10201563160) (lf 129206509478091) (lf 129206509478091)))) (node (node (node (lf 92919001391241) (lf 114363102445710) (lf 10603986974) (lf 92919001391241)) (node (lf 8117414157133615890572) (lf 68725987057755) (lf 15369715802) (lf 8117414157133615890572)) (node (lf 1433647) (lf 1941613) (lf 1433647) (lf 1433647)) (node (lf 68723570860061) (lf 3187075) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 13892837519) (lf 120410953392339) (lf 117659421818926) (lf 13892837519)) (node (lf 53328528777241) (lf 6376087583) (lf 1876080) (lf 53328528777241)) (node (lf 62125695688721) (lf 4501537042520553046066) (lf 62125695688721) (lf 62125695688721)) (node (lf 103366442483872) (lf 83572547584016) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 10671562903) (lf 1761367) (lf 126456320278586) (lf 10671562903)) (node (lf 1876141) (lf 133056343867619) (lf 16241328242) (lf 1876141)) (node (lf 12148170901) (lf 7986896999) (lf 12148170901) (lf 12148170901)) (node (lf 14430101703) (lf 95667712540696) (lf 14430101703) (lf 14430101703))) (node (node (lf 50031738724379) (lf 66526963769417) (lf 128656685744206) (lf 50031738724379)) (node (lf 58827831894059) (lf 127008761233574) (lf 58827831894059) (lf 58827831894059)) (node (lf 1515673) (lf 8255135803) (lf 1515673) (lf 1515673)) (node (lf 1679437) (lf 113260167282716) (lf 1679437) (lf 1679437)))) (node (node (node (lf 112710479126669) (lf 62128917192783) (lf 128653464518686) (lf 112710479126669)) (node (lf 88521357615255) (lf 68725987057741) (lf 14630715482) (lf 88521357615255)) (node (lf 4058562945784431820814) (lf 7584211051) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 12685058205) (lf 3326247) (lf 12685058205) (lf 12685058205))) (node (node (lf 7674638247921714299016) (lf 119861130461395) (lf 126455514972206) (lf 7674638247921714299016)) (node (lf 10805829785) (lf 53332555800609) (lf 128658296356966) (lf 10805829785)) (node (lf 11879686289) (lf 134156727894194) (lf 11879686289) (lf 11879686289)) (node (lf 11953940565911115726914) (lf 102264245534736) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 1302679) (lf 119311441748167) (lf 12483231802) (lf 1302679)) (node (lf 127005338443943) (lf 1908965) (lf 127005338443943) (lf 127005338443943)) (node (lf 12416606375) (lf 545000433883349048) (lf 12416606375) (lf 12416606375)) (node (lf 14564270279) (lf 119856968712216) (lf 14564270279) (lf 14564270279))) (node (node (lf 102815008792731) (lf 119311240331416) (lf 13825441870) (lf 102815008792731)) (node (lf 129205167055019) (lf 66528037642281) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531963) (lf 563017030879117372) (lf 1531963) (lf 1531963)) (node (lf 15906480331) (lf 126454307012636) (lf 15906480331) (lf 15906480331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ea131c23d04c5 0x82a26ec3c7026e 0x137e10f8323055e 0x852270c1e1038d) (w 0x99a271c21903ba 0xd4c17344e580b6 0x1304192843e89cf 0xc84196844289d3)) (q (w 0xbec25644e989d2 0x9e41f444eb894a 0x852276c4d30952 0x78413f44ef8452) (w 0x13ce16982ee89e3 0x13d610b800b04cd 0xd7213ec27d038d 0x85a27bc2fb06a6))) (q (q (w 0xc841c944f9801a 0xba227ec35309f7 0x14060b284ff81b6 0xa32281c00b0431) (w 0x3bc180450583e6 0x13860fd84e081df 0x5340b34507842e 0x142e07281688a13)) (q (w 0x62a286c21b058d 0x72410b450f829a 0x144e0b683608a23 0xd7228ac05102cd) (w 0x2ec163451785f2 0xd542444519844e 0xc9c260451b86a6 0xab4240451d863e)))) (q (q (q (w 0xd6c248451f8556 0x125228dc51b098a 0x147e28f84830566 0x10da290c07d0135) (w 0x862291c44706aa 0xac420a45078a0e 0xadc20b44158556 0x47220ac415092a)) (q (w 0x9bc163452581ee 0x14a607482f48a4f 0xcf2295c0630155 0x14b611c826504a2) (w 0x99a0adc15b069d 0xbaa297c1dd03c2 0xbec1b142eb85f6 0x14ce0d980a88a63))) (q (q (w 0xfec1fb81f30801 0x138612384e08803 0x36229ac0e705e1 0xda4230417b82f6) (w 0x754108445188a2 0x5ee0be817a8a6f 0x120a0bec27b04f9 0x10ea13ec2af0572)) (q (w 0x11aa29cc437055a 0x104a29dc4110576 0x14ee29d82bd0572 0x14f625182ab092d) (w 0x12b229fc1450305 0x3622a0c48306aa 0x12f422485438272 0x151409d84488a8b))))) (q (q (q (q (w 0x151e24380d88a8b 0x3621d1c3a3037d 0xd542124549897a 0xc8c208454b8826) (w 0xe6c1ce454d8842 0xab420b40cd819a 0xab4227439b8576 0xab4162439d88a6)) (q (w 0x102c0d384328a9f 0x6a40d2840c8aa3 0x53420645518aa2 0x109c1b2836b0846) (w 0x15561b283928aa7 0xe6c24182b10825 0x1294158841c8737 0x108c166841e8aaf))) (q (q (w 0x12ac16684a68ab3 0x13a2adc5590562 0xac4251404f82ae 0x1d424a41578836) (w 0xb8c19e407587fa 0x6a408f455d85ba 0xc9c19084c88abf 0x6640a3818a8ac3)) (q (w 0x7840fd822e8ac7 0x110a2b2c2170432 0x1102264c4c90652 0x13262648325063e) (w 0x159e21b826f088d 0xff4257829b0929 0x42c08a83128537 0xb84101831c8ad3)))) (q (q (q (w 0x70c0e2822e8ad7 0x15be1a383608adb 0x6122b8c1d9042d 0xff40c2c19701ee) (w 0x1c4042808108a6 0xd822b9c3910706 0xc64183457584ea 0xc2618c83088aef)) (q (w 0xe441c680f70241 0x11bc15a84948af3 0x109c1a38424856b 0xe5c1ca8000892b) (w 0xb2613c82c8872b 0x4121bfc31906fd 0x3dc22341058212 0xabc23d439788be))) (q (q (w 0xabc23e457b8956 0xabc257457d895a 0xabc236457f88fe 0xb5a15ac2b50556) (w 0xdc05442d785ba 0x160e0f982188b03 0x161623782ad08d5 0x161e13e851f03e6)) (q (w 0x162615782b10821 0x162423782bd082d 0x162620a81f3057b 0x102a13ec27d0b09) (w 0x4722c2c43b0562 0xad22c5c391071a 0xabc23a458d806e 0xbe41b1458f894a)))))) (q (q (q (q (q (w 0x164e0ea82188b23 0x442cac01504d1 0x166612781c68b2f 0x84e00680150425) (w 0x9a2270c4e104cd 0x5140b5459b83ae 0x7f60fe828e8b3b 0xd7a2cfc00f0429)) (q (w 0xec10c45a1868e 0x16960ae834e8b47 0x10da2d3c14d02d5 0x10e215cc4350572) (w 0xb522d4c4370566 0xabc25342d585ba 0xabc21d447788ee 0x89c16345ab886a))) (q (q (w 0x16be11e82648b5b 0xcf22d8c17d09c9 0x8ec14785b384aa 0x16de0f982108b6b) (w 0x2620fec1fd0525 0xd0a15dc2bb00aa 0xd441c945b9829a 0xbe41a2835c8b77)) (q (w 0xc122dec2ef067a 0xc161b3831f0632 0x16fe03e81a70131 0x62a2e0c07d050d) (w 0x2620aec15902ba 0xd8a2e1c1a700e6 0x1022e2c2fb04f2 0x9a2022c0450006)))) (q (q (q (w 0xa5c14345c783aa 0x167c108428786d2 0x172619783928b3f 0x10fc2e5c3530725) (w 0x7b427745cd89d2 0x17460a6833e8b9f 0x11222e9c081014d 0x9e416145d586d2)) (q (w 0x176614b82c28baf 0x2cc1eb45db8892 0x177e14b83788bbb 0x2c42f0c2a10585) (w 0x179614b84488bc7 0x179e1a285df0891 0x5e6070817902d1 0x6fa2f3c5d50bcd))) (q (q (w 0x1b41eb43a98752 0xe4a034c069015a 0x5417845e986d6 0xc042f6c2ef0bd7) (w 0xb4c2f7c31d019e 0x13dc22145f1838a 0x13a417d84e68be7 0x1741eb45f58886)) (q (w 0xd1418b85de8bef 0x10fa2efc44906d2 0xda41c945f58bea 0xcac17d82e68bf3) (w 0xcf4165844305cf 0xc5c1ad81cb0bce 0x17f62f9843e8bf7 0x102a2ffc06504c9))))) (q (q (q (q (w 0xb0c05680b30152 0x9ec21d83d7052e 0x1941348265001e 0x17fc21d826b0556) (w 0x177e2ef843a84f7 0x6dc10980c7045d 0x44408a817702d2 0x84e02c817901b2)) (q (w 0x102c0b080370a65 0x176c05680b3036e 0xf5c18e8111022a 0x10ec0e2843d0426) (w 0x111a109c4390b52 0x10ec10984350bf6 0x177c1a08149087e 0x84e21c827b086e))) (q (q (w 0x167c2d4c21b0581 0x10ec13d85668bb7 0x140a109c4390426 0x139a13dc59b03ae) (w 0x8bc01882190392 0x1122273c2fb0b3e 0x179c21d42138426 0x179e2b3843a8bbf)) (q (w 0x84c18585df0679 0xb9a109c3170872 0x139c21a85df8396 0x10d2273c35b0886) (w 0x111c273832b0bb6 0x159c21d82ad087e 0x17fc19e84370596 0xa5412782550876)))) (q (q (q (w 0x84e10981c5051a 0x17f2273c5e90865 0x10ec1a284470ace 0xc2c19e82510bfe) (w 0x62408042138426 0x10f42f882128617 0xcf41a283788427 0x9ac16045f18892)) (q (w 0x10d410f82ab0bfe 0x72c17384468bf7 0x17ec173c43706b6 0x10fc221859f086a) (w 0xc5c2f882cb052e 0xa5c1b4820303fe 0x10f410981c70892 0x59400881668be3))) (q (q (w 0x17c62f8843a8bf7 0x10e22fec14d0aa1 0x8140ff85f1051a 0x17c621e8213038e) (w 0x159c300c21f0581 0xd3a302c2970c07 0x56619e834302b2 0x84c2f8860785a6)) (q (w 0x540b44213887a 0x5ec304c2670be3 0x9ac13c83d700ba 0x10d410f86050582) (w 0xc6c22482970b3e 0x111c155843d0406 0x9620bdc4430876 0x14403446058396))))))) (q (q (q (q (q (q (w 0xd8c12d82c702da 0x181421a859f0436 0x93412384370ace 0xbec0bd81c70472) (w 0x10f4221844706a6 0xaac21f82130462 0x181421a40698876 0x2d4205417b8b3e)) (q (w 0xa5c1414605877a 0x1a40f3844906d2 0x10ec10982310556 0x80c2b3817a80d3) (w 0x71c1ad82ad03fe 0x10e411e823b086e 0x8c421e843b00d2 0x592034c43f0426))) (q (q (w 0xb4054417b82ea 0xc541858290805b 0x71c0ff82050636 0x6fa185c2d30476) (w 0x76417b43a5874a 0xbbc07782f68c17 0xa0411f821281df 0x10f416980ef03b6)) (q (w 0x7142f7460d80d2 0x1a421e82d30c1a 0x34418085ea8bdf 0x8ec185833f069e) (w 0x10f407785ef0872 0x1a603482d30426 0x9ea109c4f905ed 0x1774205430b83de)))) (q (q (q (w 0x17ae15585f88bbb 0x59a2f7c4e90725 0xc2c0e345f980b2 0xe9c0df430b887a) (w 0x10e40f8828c837f 0x9ac3008295052e 0xc2c21a85ab0bfe 0x110c21e81c70876)) (q (w 0x10d40f785da8617 0xacc2b382970c02 0x110c0e3843b086e 0x180a159c30b087a) (w 0x167c21d84350572 0x7c414682950402 0x71c18582b30872 0xace2248443087a))) (q (q (w 0xc4c149818909cd 0xc2e1bb85c08573 0x17321d3c27506b9 0xb9c22144e786d2) (w 0x2c05342e7887e 0x173603f85c1814a 0x167c10c8033045d 0x180e02f80a88bb7)) (q (w 0xdc10b822f0182 0x139c2fe85f50392 0xb9c21a82b3038a 0x111c1a0833d0596) (w 0x159c2f9422f8892 0x111c11783450876 0x184134422f887e 0x1762173c5f50392))))) (q (q (q (q (w 0x111c173840b0166 0x9ac0be83d70876 0x10f419e82cb0bfe 0xb9e11782b3038a) (w 0xb9c2f9c2510bfd 0x8be224822f0566 0x176a173c3530bbd 0xae42fe85f50392)) (q (w 0x1a4173843503e6 0xd0421f8353038a 0x10e421b833d0596 0x110c1598447045e) (w 0x110a15cc44909d2 0x10d40e5843b09be 0x954146850503ce 0x10e421f82b30572))) (q (q (w 0x26215cc437045e 0x18420585fd0166 0x17d40e4826900a2 0x5f414783d700e2) (w 0x71421e85ff049e 0x10e415c843b088e 0xb2c1a082b3045e 0x7cc13d422f867a)) (q (w 0xae42f9822e85cf 0xb9c21c422f8566 0x16ac29c843b0556 0x159c28b422f845e) (w 0x17fc22385230bda 0x10ec19e8251068a 0x137a128c22f05a6 0x110c21e80ef0392)))) (q (q (q (w 0x9440e381ef086a 0xc3c0f3843d0876 0x8be034822f05a6 0x56a128c1c90419) (w 0xb8c1a7415b85c6 0xae616f83008567 0x1052180c2e10639 0x9542d2431d8b1a)) (q (w 0x6e60dc81ea84ab 0x3720ddc1bb0469 0x32c16840c98192 0x32e06582ce81bb) (w 0x5e20f5c2b70b7d 0xaac143417980b2 0x6161b58184846b 0x262143c2ab0bb1))) (q (q (w 0xaac14242cf8562 0x61cc800085a3 0x6fa1a7c3b50749 0xe841cf41bf875e) (w 0x61d080008733 0x32a06ec1bd01b9 0xb6c06e40cb837a 0x32e16d80ca81bb)) (q (w 0x9520dec2dd05b1 0x6940c2425585c6 0xb6615b830a830b 0x84216dc3530b89) (w 0x76c11f42e38392 0xdce1b983928617 0xe4a1cfc1e90505 0x9242d943a186ce)))))) (q (q (q (q (q (w 0xcfc1258342874b 0xed62648392875f 0xdce26483730881 0x110422182cb0609) (w 0x137e0ec8218860b 0xd0228bc0eb02d1 0xd9c1da458d8462 0x1c4118828e8b4b)) (q (w 0x15415d85b384b6 0x16fe0ed82688577 0x26203bc0770509 0x43c18045c580a2) (w 0xc3c2edc3150bb3 0x17d619183928bbf 0x96228ac1450a29 0x8c28845fd8462))) (q (q (w 0xd942dd451184ba 0x183e00982188c1b 0x17d2308c31f0725 0x167a309c44706a2) (w 0x18405446158516 0x186618c837a8c2f 0xe4a30dc5f50885 0x7cc2ef461d86ae)) (q (w 0x187e00782688bbf 0xe7a310c43d01b1 0xa0a1cfc4410462 0x184c22146238462) (w 0x189616583368c27 0x76c313c0eb05ed 0x76c272462985a6 0xf5c2f5832b087e)))) (q (q (q (w 0xe7a195c26b04f2 0x10fc02e82650c52 0xf5c224832b06a6 0x111c135856704f2) (w 0x110c3008613088a 0xe7e169830e8657 0x2195c5e50655 0xeb4106820b0036)) (q (w 0x96412e80470376 0x71c11d822e808f 0x148c30d41bb887a 0x82c00d81b884bb) (w 0x16c2ee401b841a 0x1942df405b80c2 0x1114105c23d0373 0x186c1a98351087e))) (q (q (w 0xcac21c825d088e 0x97611e85fe841b 0x10f430381c3045d 0x11141b284488657) (w 0x70418043ad841a 0xe7c18a8069021e 0x74c313406985a6 0xb4c03481f10376)) (q (w 0x74c17b45bf875a 0x179610f82c68bbb 0x17fe22083670891 0x11222dfc20d0b7e) (w 0xaca309c43306d6 0xc340ae822f0386 0x5342dc834105aa 0xeb42df8613051a))))) (q (q (q (q (w 0x20c0c6415d841a 0x70c1a082a904aa 0x10cc117814d0382 0x11241b3836b0882) (w 0x8340ae83ad0383 0x16fc21f81cb0bfa 0x159c21b820d0702 0x70e2ea843882bb)) (q (w 0x99a0aec20d02ba 0xb3c20542a983b6 0x9a4028805b00c2 0xdd4220822f03be) (w 0x171413445bf80e2 0x1c412e822f03be 0x102c04183f30162 0x17fc11e828f010a))) (q (q (w 0x97414785bf0866 0x57410683ad047a 0xeb411e81c0845f 0x70c0ae820d045e) (w 0x79c311415d841a 0xc020e0c0690656 0x70e18a830f01fa 0x8360cd80fd031d)) (q (w 0x2720aec15d0875 0xdb42dd422f80a2 0x59212ec4410992 0xa84162432b829a) (w 0x16fe14f83a8875b 0xa8e15282a3038d 0x1762152c0810b81 0x8161878315040a)))) (q (q (q (w 0x5ac0b48153029d 0x17c2e2c0eb02a7 0x176613582c68bab 0xc3c18a831b0201) (w 0x17f603282a88637 0x8d2120c2410519 0x144167423580fa 0x17fe02c8516859f)) (q (w 0x1102309c201038d 0x5342fd43a18742 0xa0c0f382e28c37 0x71412042e384b2) (w 0xbba102c5df040a 0x16c054462383aa 0x2ec20583bd0066 0x29a314c0ad0166))) (q (q (w 0xfcc1de80810066 0x2cc05b80bb0816 0x91c282462b815a 0xf5c31482c28c5b) (w 0x18be08781008c53 0xbda27ac1d709e9 0x18c60ea82670022 0xb12319c0310429)) (q (w 0x81231ac2270172 0x18cc1de420583e6 0x5f43144633844e 0x10d421e853703de) (w 0xb8a0bec26b02ba 0x93c31642338466 0x10d40be84f4849f 0x17dc133417d82ba)))))))) (q (q (q (q (q (q (q (w 0x86c160826b04f2 0x57421a81d502fa 0x17bc0bec4470876 0x10e41b7844706a2) (w 0x7cc2cf42e3888a 0xc3c18a810f0ad6 0xb8c0f9817d05ae 0x8ca0bec15d086a)) (q (w 0x57421a835106de 0x10d431982c08467 0x185414842e382ba 0x110a27ac1f30a0a) (w 0x8cc21c81f305c6 0x10dc0ae8435088a 0x10ec0be85670b52 0x75427c417d888e))) (q (q (w 0x84e0ea82128467 0x78e10981e301dd 0x11140be825d088d 0x16c118826882fb) (w 0x16e10881e70506 0x764109c031042d 0xa0e01b80aa84bb 0xb0c160821b00b5)) (q (w 0xda40ae843503aa 0x171a02dc43b0892 0x16c21c823d00ca 0x16e0ae843502fa) (w 0xdcc22483690381 0x7cc03441c18a46 0xb8e2d2844080d3 0x148c0e0843900d2)))) (q (q (q (w 0x11240ae843500b6 0x8f4173405b82fa 0xb0410d86328383 0x110c0ae843503e6) (w 0xd4c27383a10872 0x112402d843f09d2 0x13ca02dc4470876 0x75421e82d303c6)) (q (w 0x7042f5843883c7 0x10ec0ae8435086e 0x85a173c44902fa 0xc4273c22b039e) (w 0x85411481ba89e7 0x6ee0f9803109e6 0xd4c21f81d509c9 0x10e40f1837289cb))) (q (q (w 0xf5c27281d504c6 0x10d4135856704f2 0x9bc17341e382ba 0x159c13c83d709ca) (w 0x13a40ae843504d6 0x5f402d844703c6 0x139422483a10876 0x9ac2b3827907ae)) (q (w 0x78c274815d086a 0x111c21d817d00b6 0x71c0f784ee80b7 0x5f621e84f30062) (w 0x8ca0f1c5110139 0x8ce0ea82f70a1a 0x98e26483650c39 0x10e414a850d09e9))))) (q (q (q (q (w 0x10d421d805b052e 0x8cc21f42e782ba 0x10d417381bd04c6 0x8ce222843b02ba) (w 0xaa416b831b0bbd 0x20c0eb82190016 0x10fa173c1f30522 0xb9c0de82630c62)) (q (w 0xfcc14a823304d6 0x112414b84390542 0x57421a843b00b6 0xc426f4233888a) (w 0x81412082d70ada 0xed4102c4f503e6 0x10d4119843706b2 0xa5c21c829502ba))) (q (q (w 0x11141b2843b00b6 0xb1c21d42338892 0x16c14a84f50436 0xd72120c15d086a) (w 0xb3c2cd4263868e 0xa3c03880810816 0xa841f98295047a 0x10e4119815d086a)) (q (w 0x10ec02d8449052e 0xb8a167c5230467 0xa5c21c82cf0482 0x159c02d843b0892) (w 0x90a119c43b0466 0x7940774241848e 0x80c0e340ef85de 0xb8e2d683bc859f)))) (q (q (q (w 0xc42e784e7038d 0x111a18dc43d0476 0x174c205437386a2 0x93c17343a1816a) (w 0xdcc1da4205840a 0x2040be8604849f 0x10ec0f982050522 0xa841f98295049e)) (q (w 0x16c14b84390466 0xd940ae84350876 0x18120bec449088a 0x148a102c031006e) (w 0x173c146820f0b62 0x18ac1eb843d0636 0x16f2127c2050ae2 0x111c0f3820f060a))) (q (q (w 0xef418d824f051a 0x1a42e9840b016a 0x8142b882bf015a 0xa841f9817d0466) (w 0x112414b8439052a 0x57421a843b00b6 0x5b4298844680d3 0x10dc025835b00d6)) (q (w 0x240eb8013038e 0x85410b81ed039e 0xf5c15f80ad087a 0xa841f982050c56) (w 0x16c22482970872 0x57421a843b0466 0x12e0348443087e 0x10f41ad85b1086d)))))) (q (q (q (q (q (w 0x8ec146820f0726 0x8ac22081c706ce 0x10f41de81bb0452 0x5f4119862b07ae) (w 0xa5c21c815d086a 0x16c14a843b0892 0x73e05683a080d7 0x1104193806b0095)) (q (w 0x8140e783bd0376 0x5f415083f30466 0x16c22482970872 0x10fc0ae84350876) (w 0x146c1c9404b80d2 0x1a611383ac80b7 0xdf2035c5e107e5 0x314171415d8542))) (q (q (w 0xba2035c06b015a 0x3d4183417d8596 0xbfc0b783628377 0x89c162416f8716) (w 0x89c05d82c4839f 0x83e07a811c840b 0x8a615785d904c9 0x4b2115c25104cd)) (q (w 0xb4c18a42338022 0x75c1458218849f 0x91c28342518b36 0xa362cd81d704ce) (w 0x4ba15fc36706fd 0xb8e07482f7061a 0x4ba173c0b50b59 0x176a082c12d020a)))) (q (q (q (w 0xb0217fc39f05a6 0xd82182c21f055e 0x37c094430d8716 0x4ac00681288637) (w 0x25408980208257 0x53425540218126 0x24e1b5836508a6 0xc9e1cd81d70579)) (q (w 0x16dc187852f059d 0x5a40bb84f086b7 0x99c2cf8219001a 0x10540eb859b046e) (w 0xfc21b9c39b057a 0x167419c437f8172 0xc1a19cc3830712 0x75c10943a181ee))) (q (q (w 0xeb6032839a8427 0xe6c0eb839b04d2 0x125419a43b5857a 0xdca19ac3830712) (w 0xaf41b9c2190016 0x108c2ad833489bf 0x8c41cd8415047a 0x15ac2db4335876a)) (q (w 0xc3c18a810f064e 0xaf41cd823d05ae 0x162413d8589082a 0xb9415e839b066a) (w 0xaf40eb84de84f7 0x137e0088266866b 0x9ac212849506b9 0xbbc17b82f909be))))) (q (q (q (q (w 0x7541c48423037a 0x16241cd827b083a 0xeb42e344e5857a 0x107420a84e5047a) (w 0xcd41cd82bd04f6 0x8c419c427b8736 0xe6c11e83358956 0x9ec15883b5082a)) (q (w 0xb9416b835b0ab6 0xa2c0068261047a 0x55c20a82370a0e 0xaf41da839b04be) (w 0x6f410783128673 0x137419c84a505ee 0x3401882030b0a 0x8c0f081c70072))) (q (q (w 0xe4414585070422 0xac415e8157071a 0x105411b823d04f6 0x7861da839b04be) (w 0x83e20a85890521 0x55c283800d05ed 0x97c20a8237057a 0xcd219cc3b50736)) (q (w 0xce42ab855b04c2 0x10541da823d037a 0xac40f0820f0736 0x55c283800d04f6) (w 0x97c20a8237057a 0xac425483b50736 0x140c13341e184f6 0x75c15e81e10736)))) (q (q (q (w 0x99a107c39b057a 0x7b40e381cd075a 0xe6c0ab83b5046e 0xaf420a820f03c2) (w 0xaf4193821083c3 0x10541da81e10512 0x71c0e6837283db 0x78414481ed0402)) (q (w 0xaf420a83b5046e 0xd40abc1570736 0x3940da812c839b 0x9f403081e18152) (w 0x2aa0f6c157039a 0x734042820180be 0x55a107c15708a6 0x147c146821180c6))) (q (q (w 0x7b40e684a3041e 0x8de1208266841f 0xa4c14882490c25 0x161c08241dd83ba) (w 0x18400980110b46 0x7b40e6810582ae 0x55c0f0820f02fe 0x138410b41cd839a)) (q (w 0x75c2cd85a3041f 0x9f430b81568493 0x98611e834284bf 0x80213dc0e702d1) (w 0x8060ab81ed0076 0x804042810503c1 0x4160ab81ed0076 0x120401d80610491))))))) (q (q (q (q (q (q (w 0xaac0f68105092e 0xee0ab81cd055a 0x55c030831d0151 0x91c13341058a3e) (w 0x55a0e6c1d70b36 0x18405241e1806e 0xc3a0f6c15704fa 0x54a100c3150c5e)) (q (w 0x340078269047a 0x97c0f680850146 0x28e0ab810504fa 0x183c05441e183c2) (w 0x55c08281f303c2 0x15cc25741ed8146 0xec21d8105014e 0xdc0f684a702ae))) (q (q (w 0x55a051c1570146 0xe720f6c1e10152 0x124c0388085030a 0x8640f9848b014e) (w 0x9f40f0810502ae 0x28c156803b086e 0x29c2e983f8814f 0x78408281570026)) (q (w 0x852051c0a3055a 0x7b2053c21903ba 0x55c0f680610146 0x55c06084dc8147) (w 0xa32082c03b0146 0x28c0ab809f0a7a 0x28c0ab809f04a2 0x78627585a083bb)))) (q (q (q (w 0x7740ab82110155 0xb7c31184b083bb 0x83c2e341ed85ba 0xbb2107c1d50b26) (w 0x15ec2bc82cd0412 0xe3406d8597047a 0xec2d582b50712 0x28c0d981688413)) (q (w 0xb5c01d82008423 0x8440758597047a 0x82423b4249856a 0x165c2c7828b0492) (w 0x114c237821101d6 0xad40ab80ab010a 0x61423f420983ba 0xabc01d85ab08ee))) (q (q (w 0x8f416b803b0402 0x113410880eb0b2e 0x165c14582b5055e 0xfdc04280710422) (w 0x2ac0408209055e 0x1840ab81dd056a 0x3dc0c041dd82ae 0x5b42b7857c8413)) (q (w 0x3c133826b02d2 0x15fc2bd8389001a 0x55c050861f047a 0x28615a81dd0146) (w 0x54a108c1150601 0x3c17b4249801a 0xdc0504251801a 0x14e2050c15703ba))))) (q (q (q (q (w 0x12420eec0a10076 0xfe41ee82a10592 0x2b40ab80bd017e 0x89c15680a10146) (w 0x97e15680a10926 0x29a144c01305ed 0xf0a148c27d0b0e 0x28c0ab825f0182)) (q (w 0x63212fc2ad0142 0xa4428f41af835e 0x36c08d42918142 0x28401b827c8527) (w 0x15b416742b182ae 0x28413e821509c6 0xc4c158825f0946 0x3d407b84a70b0e))) (q (q (w 0x55c06081dd0142 0x77210ac25f0146 0x85412f81050b16 0x6cc04f85f08563) (w 0x9f405180a70432 0x97c25180a10a3e 0x28e158802302ae 0xe0c1c68309095d)) (q (w 0x7cc25381e7042a 0x28413e851f0146 0x17c0b440a384be 0x6440b180aa814f) (w 0x46c08f80f50046 0x147c04280a701b6 0x41405080a3073a 0xe340ab81dd04be)))) (q (q (q (w 0x584141411f8722 0x147c0ab808504fa 0xa4408142158142 0x3d4085811d0046) (w 0x47c10a818d0322 0x77401d838d0722 0x21412f81050946 0x147c051839d02ae)) (q (w 0xab4254403b8142 0xee01d80a1091a 0x5aa01bc0370ae1 0xcda050c12f0312) (w 0x7fc18a40a3859a 0xac1dd41058622 0x941e0411d804e 0x27208ec11d0822))) (q (q (w 0x8440c7411f8056 0x362097c1050622 0x4ec2a141578972 0x64622a80d8831f) (w 0x56a0eec41b01b1 0x11e20ffc33f075e 0x101a108c221044e 0xf4a10ac2970532)) (q (w 0xf7a12fc40504f2 0x110a13ec49f04f2 0xcec17b428385b6 0x3ac0dc81db02d6) (w 0x10ea148c0630baa 0x111c1eb843f0506 0x114c16d845a8507 0x6941ec845f08ae)))))) (q (q (q (q (q (w 0xd40bb816d0506 0x18c14881b30152 0xa4600685328507 0x8da156c2790a31) (w 0x282158c597002a 0xd403080ab01ca 0x3940b540a18506 0x3c11b861e8157)) (q (w 0xa842eb4237810a 0xfec15084a0856b 0xd1c1e64215842a 0x169c12142bd87a2) (w 0x3c1348267048e 0x29404280a9001a 0x18614181b300c2 0xa6a141c3450b19))) (q (q (w 0x12541864215842a 0xa6e212842304f2 0x4b215ac3910569 0x8ca164c25101d2) (w 0xddc03b42338016 0xb3e2ac833680ef 0x79607981e50571 0x5a216fc3250725)) (q (w 0xc2c0ac42ed81e6 0x106c0fac1f5038a 0x1722184c2d303b2 0x77407d840b0aa2) (w 0xcf41a6855305da 0xc240f881c70476 0x4c2f6853b0a96 0x106c0ed81d3002a)))) (q (q (q (w 0x8ee0ec841105a6 0x106c0f885b5038d 0x6240e981f505a6 0x764169841b0476) (w 0x71c0f8823e83eb 0xd0c1d781db03a6 0x7c6169841b03ea 0xc042f680cf0571)) (q (w 0x7c408281d30622 0x7fc0b341f185a6 0xb4c11f815883eb 0x8ec0e282fe8477) (w 0x8ee0f8841b03b6 0xd3a11fc1c50601 0x9641d5826d04e6 0xfc1dd82230036))) (q (q (w 0xae40ac80f10462 0x81c10184210a9a 0x2411f81c703ee 0x14ec2a585ed04a2) (w 0x1064207841b0826 0x76420881c90606 0xc541cf810f084a 0x8ec14082d303e2)) (q (w 0x189a00dc1d303b6 0xf8200dc01b05a6 0x12b201fc26f04ea 0x71e01f83ed04e2) (w 0x74e241827907b9 0x1da0f8c1c70922 0x2840f840778532 0x7de0a781648143))))) (q (q (q (q (w 0xf542128279082d 0x7c4031850a8407 0x2860d382030142 0xf5c21d8279088d) (w 0x5a2050c1a50142 0x15c103c0a9001a 0x5dc11dc0bf0447 0xfc2128c0a1047f)) (q (w 0x31c06183bb00d2 0xbac20e4069815a 0x5a40e480db01ce 0x9bc209805d04ce) (w 0x154420b84250842 0x69c050817704a2 0x5fc135838b071e 0x72602e86088143))) (q (q (w 0x5dc212826f0826 0x37c06c425184d6 0x85206fc2dd05aa 0x26a136c295051e) (w 0x1cc0c24273816a 0x65c0398182830b 0x9d619485248307 0x2aa01fc03f03a5)) (q (w 0xadc29040ab80ca 0xa661ba83a083a7 0x187a0acc55d02b1 0xaac16242b78016) (w 0x74e0d381d28557 0x17d214cc3290531 0xd9c30842af855e 0x1a605f806885d7)))) (q (q (q (w 0xbb625780b1080d 0xbfe1d782b3067d 0xf42184c3910bc1 0xfda185c47f0442) (w 0x362186c3b90442 0x4b2187c17502e2 0xe44160431d81ca 0x5761c2815c864f)) (q (w 0xae617885dd0571 0xd429485910849 0xe2c0b4816d001e 0x2c09680a1034e) (w 0x2c0b44335825a 0x107219fc12d0673 0xd421084250a62 0x5b405081a70716))) (q (q (w 0x39419a812d067e 0xef40198602866b 0xce10f8227086a 0xe4416182c1015a) (w 0x110c0bf85510142 0xa9219fc1a5066a 0xa5c1f98439017a 0x10ec19f83438542)) (q (w 0x69419a817f0aa2 0xcd60d283350892 0x10d219fc1010621 0x10ec10d821f006e) (w 0xd0c0508326806f 0x5fc2a884490876 0x10ec2218033034a 0x6940bf8551036a))))))))) (q (q (q (q (q (q (q (q (w 0x3940534033866a 0x7740b8850a82ff 0xcd4019813b0272 0x1641ea41a5834e) (w 0xeec05083910a32 0xcd409e81a7082e 0x1072050c1a50066 0x41418041a589ee)) (q (w 0x12ec06c43018622 0x5a409380a8864f 0xcc19a81b1036a 0xd1c24941278142) (w 0x17c093434d891e 0x5c40bf40a18142 0xcc05084b7031e 0x69c0508421066a))) (q (q (w 0x35408185628067 0x40e02e81668143 0xb52093c14d03fd 0xcac0bfc2ff01c6) (w 0x9bc20b41a7829a 0xd3e16e830e866b 0x12ec25c83470979 0x3621b9c0d906b7)) (q (w 0x51c06c438385ba 0xe2c1c280a28713 0xe3607f812a8147 0xcf21cdc015042d) (w 0x2840ee439d847a 0xe8609e8141027e 0x1ba1d5c3910c69 0x9bc00b841300ba)))) (q (q (q (w 0x66c0cc842503ba 0xeb61d0826b036e 0xe4416282c1015a 0xebe0bb8033081a) (w 0x664021801703b9 0xe840db80310336 0x1a41d64017815a 0x5dc019840d0722)) (q (w 0x87c20880170586 0xeac1dd83af0436 0xcc20683910606 0x224106401782ee) (w 0x5400683890b06 0xcc206841b02f2 0x104c19a84248113 0x58c135801504ce))) (q (q (w 0x104c1378424866b 0x5dc19a816900ba 0x5dc2fc841707aa 0x5dc2fc433587aa) (w 0x180420843a187aa 0xe4402c81690112 0x5c20f808f02ee 0x105c19a83a107aa)) (q (w 0xc1420840178842 0x1c09f806f0aca 0x5a41c48015001a 0x94402c817902ce) (w 0x6740618421036e 0xf540bb801707e2 0x105c20d8033081a 0x10841c88204800f))))) (q (q (q (q (w 0x4fc0a08388802f 0xeec06281b70113 0x103420d819d002e 0x80c16140178066) (w 0x2dc047c0670722 0x5c003841707e2 0xa6a00bc007082e 0x10340a6801702da)) (q (w 0x5e00384170066 0x3640ba80e102c9 0x10340c581990336 0x5e00b841b0066) (w 0x434160821b0089 0x10940ee82790212 0x2b41c8817102ea 0x17ea022c0bb0776))) (q (q (w 0x67402281b70112 0x2ec05b83bb07e2 0x106c019840d015a 0x105c0038017011e) (w 0xbd40098168800f 0xd7420e82f901d6 0x59a00bc38b09ee 0x11600880e10712)) (q (w 0xe3c1c28559060d 0x16fa047c41f0632 0xd241a58007019a 0x5bc17e8417084e) (w 0x1024207836106c6 0xf540b6838b0832 0x109410181070842 0x1e0b881dd02ee)))) (q (q (q (w 0x99413481df0b31 0x1e0ba8006820f 0xc22086c00d0671 0x1c2fd416f816e) (w 0xe14312812e83bf 0x1254019840d0716 0x186420f412f8846 0x109c24a8421025e)) (q (w 0x5140a681870846 0xcc206838503be 0xe14167412f8326 0x4bc28784230716) (w 0x77c0a28033081a 0xc040888310830f 0x80c0348416840b 0xe4427b8205036e))) (q (q (w 0xb9416b8425000e 0xcc206812f0a1e 0x1a621381870842 0xe9a0c3c1370775) (w 0x104c17983d505f2 0x5a4032801300b2 0x1094003838b01d6 0x5a034c069083a)) (q (w 0x5e00380590406 0x62c0a2862500d1 0x143c211838b070a 0x1254019840d025e) (w 0x1034097850f0846 0x3940b240698066 0x80e07582b8825f 0x6f4213808f083a)))))) (q (q (q (q (q (w 0x3d420d8389041a 0x53403481890842 0x1a6019840d03be 0x1254212801702d1) (w 0x5342118421000e 0xcc20681df01c2 0x38c1c4400780d2 0xdf200bc16702d2)) (q (w 0x5a2034c2850506 0x4ec18d408f80ca 0x11e0e580468313 0xd9c211801b083d) (w 0x3fc0c441df86ca 0x3cc00980168313 0x94607182f105ee 0x362141c3e301b1))) (q (q (w 0xe0c17f42858966 0x11cc06c429b82ea 0xcb419484be859f 0x12c019843285ef) (w 0xc16019820885f3 0x2e605c80b7076d 0x362184c4a301b1 0x94139431b8962)) (q (w 0x41c147427380fa 0x17a2083c23d03fa 0xdac25741fd8066 0xcd607e850e8653) (w 0xce60d581710536 0x129c04983498c36 0x12bc1b284ab06ce 0x4aa049c32908a6)))) (q (q (q (w 0xca607f818b035a 0x17c0b3829102d5 0x11602281688523 0xd2e197802b0abd) (w 0x254048801f054d 0x12bc2aa84aa803f 0x1e0d480068123 0xe4a04ac0330725)) (q (w 0xc6414c41a98076 0x62c0af812886c3 0xdf60a6834086c7 0x26a1d0c1f1058d) (w 0x7fc2fd43a7804a 0x123c22783ab829a 0xeb6249836506d6 0x124c1b5838d089d))) (q (q (w 0x6fe14e81be875f 0x4ae07f82050255 0xebc22780ff0409 0xb9402d43af86d6) (w 0x16e01d848d0642 0x16a1d7c3af0925 0xd3202dc2cb075a 0x7c21a2c3450ba2)) (q (w 0xd7c27b816d0476 0xed617d82e50a36 0xa941fc43e38922 0xa9614b82a10902) (w 0x10dc003834507c5 0xcc22784910256 0xb2c245848d00b6 0x124c01d82ea87c7))))) (q (q (q (q (w 0x101e0b6861a87ef 0xb9428d834506bd 0x124417d8033089e 0x101c2274409891a) (w 0x123c02d84090066 0x16e16583e3059a 0xea20d4c3210351 0x6fa1d4c29f053a)) (q (w 0x5242a341bf853e 0xf8e1d5848e853f 0xb22203c49106a2 0xb2602d84890596) (w 0x942074c0e90c15 0x102607382b9019e 0x46a207c23304f5 0x3cc20740c98192))) (q (q (w 0x14d407382b901e2 0x3a6074846a882b 0xe4c1928323086e 0xec02d84890596) (w 0x1066249836b091a 0xf8a219c1bf06f1 0x124c01d839306ca 0x122c0958437064a)) (q (w 0x12341658419089e 0xf8c1fb848c87c7 0x3d4064843687c7 0x3b407883010592) (w 0xb2c17882b9019e 0xecc1cc83870912 0x12441f1835101ba 0x16c24480eb00b6)))) (q (q (q (w 0x10dc07b80c88833 0x3cc0d382c9089e 0xae406880ed01e2 0xe1c24482cb05e2) (w 0x3741d98399091e 0x16c24883e306a2 0x92c15940c98916 0x113c2e885b90ac6)) (q (w 0x10dc08d80f501ee 0xb2c06480db01ce 0x123c1c3805b0912 0x122c24883e306a2) (w 0x33c10140c98832 0x3dc245830101db 0x113c0ca818101ea 0x54417f8145029a))) (q (q (w 0x10dc09a8133019a 0x123c06e82c90766 0x10b4242838106a2 0x124c02d84890596) (w 0x3240988491091a 0x9dc1ae40c987c6 0x5c400b40cd837e 0x3f4128805f0a8e)) (q (w 0x122416584870622 0x1c019844f00b6 0x10ca06ec0c9086e 0xa941bc40f185fa) (w 0xde2079c3c30182 0xe142428465019a 0x32c1d884930716 0x120c06e831700b6))))))) (q (q (q (q (q (q (w 0x122c0958491068a 0xb2c0648033089e 0xe14242846501e2 0x16c06583b10926) (w 0xd1424180dd062e 0x113c245812b0922 0x32e16580c90066 0x8fc1ee82ad01e5)) (q (w 0x10241a28437000e 0x16c24482cb090e 0xcc2278391070a 0x32c18c84910192) (w 0x16e24684830926 0x10da064c34d06f5 0xb4c24740cb85be 0x336248851b06a2))) (q (q (w 0x6ea06ec31f03f9 0xebc24540f18632 0x3a2079c49306ce 0x3cc0d484890646) (w 0x3a6079803b0726 0x862079c2eb0915 0x11ac01c81d905c6 0x123c1b283930646)) (q (w 0x3a4249803b05a6 0x3ce249803b01e6 0x4e40c5814b0a8d 0x36c09481ad0276) (w 0x7f422780ff05d2 0xb5416b832105f6 0x16c07480f30912 0x3a624884930076)))) (q (q (q (w 0xc6402d81bb0251 0x4e414f816481e7 0x122c07981b10276 0x39c20a848f019a) (w 0xe1c1c0851b06a2 0x3a6248849301d2 0x32a000c0010751 0xeaa065c03b01d2)) (q (w 0x123c22780f385a6 0x124c065836b06ca 0x4d61d680ca8267 0x36c0a683390655) (w 0x32c1b5844f05d2 0x122417d813505ae 0x1244249805b0266 0x32e0748437064a))) (q (q (w 0x67415f82a107f1 0x32c24541338326 0x40418040cb87ee 0x146c07480ed026b) (w 0x33606580cd080e 0x113c07a81330a1d 0x120c02d8361060e 0x122c2498319064a)) (q (w 0xe041a8848f019a 0x124407484370196 0x336086831c8197 0xca2065c0cb0919) (w 0x4e41c140e9829a 0x3a416b838d0312 0x3a607f812b0ac6 0x53419c805f0a11))))) (q (q (q (q (w 0x1fc05e85c081db 0xd340ae812b87f2 0x3a421b800701da 0x120c0658033089e) (w 0x37c09440e98922 0x143c17f81ad0336 0x16c0dd814d0ac6 0xcc227838f070a)) (q (w 0x1234074848b0632 0xc641c280c90196 0x123424880e90916 0x5bc09540c98196) (w 0x1c11f83dd007e 0x120c24880c9086e 0xfe0658033089e 0x62c07c830f025d))) (q (q (w 0x32c019844f090e 0xfe249803f0326 0x534247834d066d 0x124401f80c9828a) (w 0x113c1c5838500b6 0x1a01fc0cb0066 0x32c01f84370522 0xe2c22784910192)) (q (w 0x16c0658033070a 0x16e19081fc807f 0x60a064c07307f1 0x3a61b580df8066) (w 0x7f2076c2cb0531 0x1401e412b864a 0xa5c03e8068800b 0xd440fe406986d6)))) (q (q (q (w 0x1f429f80688267 0xc4a034c36b0066 0x262088c1090222 0xd44247414b8a2a) (w 0x57601984fa82a3 0x5be235802b03a5 0x27406d805102d1 0x158425f41218242)) (q (w 0x8842a741818a3a 0x60e161826f08fa 0x135a0c4c3650939 0xb0a0cac35506b2) (w 0x89c26a41a9842a 0x6261b48188837f 0x74e1b383650995 0x60c161826f079d))) (q (q (w 0x101418685268307 0x136c185852683b3 0x60e0c181d90542 0x8441e0821f0795) (w 0x12841b784d883b3 0x16b424d41898312 0xa5c110846c8407 0x47a108c2c3058e)) (q (w 0x1794210421980aa 0x92e0ec82c6847f 0x946197832508f1 0x131c24c82970555) (w 0xf4414b83c484ef 0xa661b584a08523 0xa620fbc0e303ed 0xe5c266429986ee)))))) (q (q (q (q (q (w 0x5cc0a48102853f 0xa96306842282e7 0x5460ca81510921 0x1804023824504b1) (w 0x11e0e5826f043e 0x133a0cac32d0b95 0x2d41dc41cb86da 0x61c21042458162)) (q (w 0x9661b58458830f 0xaae1ba836708c1 0x9d2159c2ed084d 0x9e23783c7004e) (w 0x916122837f0775 0x1142164c2750819 0xb8406c42998532 0xdc41b584d885c3))) (q (q (w 0x11841b2845c85c7 0x6411642e385c6 0x66020803d03f6 0x113a01ec35508f9) (w 0x9cc14840418192 0x4fc14140c985b2 0x7ee05a80b3076e 0x9ce05980b107a5)) (q (w 0x9cc1ea80b707e1 0xb6625b80d8816f 0x11f2176c11f08f1 0x1242178c3db04f2) (w 0x36210cc3ed0432 0x9e422f42fd892e 0xf3c13c83b6861b 0xb0c16282f10442)))) (q (q (q (w 0xf4c05d83b88443 0x43c1cf40b98172 0x9e426d410f849e 0xc341ec424f87de) (w 0xc3e1508404861b 0xb1c16182970615 0x88414b824e8617 0xc3e18784da8627)) (q (w 0x104a185c3130615 0x13b2189c3c3074e 0xb0c16282f1043e 0x2d405d83d4858b) (w 0xeec05983b6863b 0xf4235431f863a 0x57e0af82b8807b 0x2ec1ef829707dd))) (q (q (w 0x76405dc2c10522 0x18340ab432183e2 0x11e416d84748647 0x109216dc3db08fa) (w 0x210cc0070432 0x264112802900f2 0x10ac2388479013a 0x4fc0db407988c6)) (q (w 0x2621a2c0c50653 0xaac12c434d8b66 0x89c12e83ce84b3 0x146c26982c70436) (w 0x17ea12ec25706aa 0xcc41ae43598292 0x47c23f433186f2 0x78a1b4c0550166))))) (q (q (q (q (w 0x11b20f1c2c70436 0xa421b6c44d03d6 0xf2101c2970406 0x95c05980670432) (w 0x2cc12e403d86aa 0xdb201ec03d04e2 0xa5415d4219823e 0x95e13880b30586)) (q (w 0x95a12ec11f08d9 0x97212bc03d000e 0x9c40598369050e 0x1c12b81e300aa) (w 0xf402a82710166 0x74c0e584d8807b 0xb4c14481688397 0x96426741d381c6))) (q (q (w 0x58c13041e38556 0xb4c15c86070a5a 0x5a20b1c23d0aba 0x96603282578b2a) (w 0xf400380cb047a 0xe742f9815884bb 0x56a130c20b05aa 0x8a416d415b8be6)) (q (w 0x94c04b801d03b2 0x21c0e8827f0546 0x5842d7810704d2 0x56c19e83410706) (w 0x6e411e855d02da 0x32c0d981ab047a 0x19c003825d02e2 0xfa04bc03d0166)))) (q (q (q (w 0x5d412c4107807a 0x25e04b8107047a 0x41e012813704e9 0xfc11e81c104c1) (w 0x113a04bc03d012e 0x64209bc48102de 0x5be17e8549046a 0x5ba0e0c2150589)) (q (w 0xbf4167828503d2 0x128413e821082df 0x7a6110830b0522 0x64414b807d05a1) (w 0x1f614c82fd0a92 0x6dc0d0819f02dd 0x3141b6834b0262 0x59402880db03d2))) (q (q (w 0x6841a2416f82ce 0x8560e081e90423 0x85403e422181b2 0x88210ac0b300ce) (w 0x52410a82310aba 0x2cc04b80670bf6 0x2cc03381e8842b 0x7a4046801e83d3)) (q (w 0x19c11c81c1009a 0x2cc01e8097026e 0x8540d581b302e2 0x7141168042803f) (w 0x744135827f0496 0x187c13482650012 0x7c0ad834102c2 0x19c10a81b30362)))))))) (q (q (q (q (q (q (q (w 0x2cc01e8097026e 0x1c02882188013 0x10e0708168803f 0x2cc0048175003e) (w 0x80c0df4009812e 0x7e16382c30522 0x13b42668107079d 0x19c00f830d04f2)) (q (w 0x19401f40e18166 0x3bc1334137807a 0x7540f6833b01df 0x85a0adc2e50b8e) (w 0x4340e684df09e2 0xfc09b816903ae 0x6fe004803d00ce 0x38604b800701c1))) (q (q (w 0x36403e82310ab9 0x706006828c80fb 0x7160b581f505ba 0x7bc15380210351) (w 0x99c026820104d6 0x75c04681cd0676 0x2cc03381c50b36 0x1940d9817101c2)) (q (w 0x240df803d0196 0x8608b8007012e 0x1f406b80310519 0x5c406580650042) (w 0x25c01e8007037e 0x19406540098012 0x5d409b80428043 0x5fc0bd40098012)))) (q (q (q (w 0x5c414d403181a2 0x1360a683488087 0x1f603280eb0b4d 0x28406582ff05aa) (w 0x24026c14d009a 0x2601e8007022e 0x2362a48323064d 0x25e1a883530985)) (q (w 0x1012070c35709ad 0x5ee22f84db01d2 0x5fe26a860d09a1 0x6a623d860d08fd) (w 0x3be0ea81ed01dd 0xf3c266810709a5 0x1e423f41bf88be 0xb1c176821f089a))) (q (q (w 0xe8a03cc0070586 0x11e414e8395043a 0x1354233842f096a 0x423f41c583f2) (w 0x894238842b08c6 0x1712000c1c5043e 0x90a0e2c009026e 0x74612384f10b6e)) (q (w 0x11f2077c2e501dd 0x11720ebc4d30bca 0x26c03d84610c1a 0xb0c02980010052) (w 0x1c0eb8079058e 0x608b84e90166 0x86c0a982490735 0x240598001058e))))) (q (q (q (q (w 0x54a000c1c5026e 0x41358267002a 0xf400380cb026e 0x3440fb40018012) (w 0x25c07084c4802b 0x14e0d4847c8053 0x14c2f2817f09a5 0x2cc004800704a2)) (q (w 0x99c0e881bc80a7 0x32c0ea80ef0b8e 0x19c00380530042 0x70a03cc009007a) (w 0xe4a03dc20d0516 0x13dc25840978052 0xb64193838906e6 0x7040b440e1828e))) (q (q (w 0x17ec07080d700ca 0xc540f9824281af 0x38607e81cd0b36 0x19407081cb0725) (w 0xa406b8171011a 0xb5c27480530196 0xf4003811700f2 0x17ba029c0010012)) (q (w 0x1940224079822e 0x33c06981750196 0x401e800700a6 0x47c028822a8003) (w 0x134c178802b043e 0x19c003825103e2 0x413c826b0166 0x840ea82668057)))) (q (q (q (w 0x19c003802b03e2 0x8601e800104d6 0xae26b80290aa9 0x45c01084e9049e) (w 0x9e40048067000e 0x64c10440018002 0x411f84108013 0xf61ac81dc8043)) (q (w 0xc40db81450011 0x6c20f803d0282 0x844213836b000e 0xf61a982ae8013) (w 0x109401e80090839 0x109c206836b0842 0x7fa004c001000e 0x5d4076805382be))) (q (q (w 0x6c20f83190012 0x1084212803d083a 0x1c213840d06d6 0xeec21282a50002) (w 0x8405680b7063a 0xcbc2138067000e 0x1092004c0010822 0x26000800904f2)) (q (w 0x59a010c5cb0839 0x3ba033c06502b6 0x152c1b082cb00ca 0x6c20f8421084e) (w 0x109c1b580070726 0xb02046c421064a 0x23415240d38662 0xc942128427000e)))))) (q (q (q (q (q (w 0x420680090842 0x109421083250042 0x1034003842706d6 0xc9430640098002) (w 0x1c21084250043 0x2430d8423011b 0x107a06bc001084e 0x3cc28782cb01e2)) (q (w 0xc943068423024e 0x7740cd80070842 0x1094004817502e2 0x421381df01ae) (w 0xcd416a812681c3 0xcb4306842301db 0x10940cd80e1083a 0x35c0b8817503ba))) (q (q (w 0x240008007084e 0xa0c0cf80b68003 0x35e07b82928013 0x3a2070c2d30269) (w 0x84417f83d3028a 0x16b41db80e101aa 0xfbc1ec811705a6 0xd6414140ef87d2)) (q (w 0x6141db83d30422 0x1c07783e7020e 0x41f483ef07b2 0x3c60c9830481df) (w 0xedc0a080c5036e 0xf4c0e983e7020e 0x38c0b2814501d2 0xdac1f4800701de)))) (q (q (q (w 0x3be00083d907de 0xf9c09880d702c9 0xa0c07081b70292 0xf6400381170012) (w 0x2b400083e9064a 0xf9a004c0b70422 0x5140c980e10412 0x38c0a08165036e)) (q (w 0x2dc1db82110012 0xdac07780ad016a 0x1c08b83d907de 0x3a420140b78002) (w 0x5142d684d508b6 0x35e012822f02ce 0x3be26681850809 0x2da07bc1a3036d))) (q (q (w 0x10418940b78bfe 0xd440694041800e 0x47e2dd83ec81a7 0xfb209bc30f0585) (w 0xfbc1f483eb0042 0xe0c170833e82a7 0x5fe0cf81a102bf 0x405b85ff02a5)) (q (w 0xa8406940b7800e 0xf2c1e683d1057a 0x4dc17180d70772 0x372069c007048a) (w 0x94090413786a2 0x79c0644121816a 0x3840b1810f07be 0xf64003811703a6))))) (q (q (q (q (w 0x32605b81f10002 0x45c064821101c1 0x32408f83ea8193 0xf641f7836b000e) (w 0x32600083e9064a 0xf4c039814b01d1 0xf641f780c904e6 0x53a064c001000e)) (q (w 0x174081806d0092 0x3262ff80c88093 0x134c18781cf079d 0x1b4126804e81c3) (w 0x13e02e810304ca 0xf0c2468107089d 0x6fc13785fd0916 0x5240b7406d84d6))) (q (q (w 0x19c14180090416 0x61412f821103e2 0x1b41f783e707b2 0x40648007016e) (w 0x6dc0a280f08013 0x31400481410062 0xfbc1f3818504be 0x32403681e307b2)) (q (w 0x260038001016e 0x19e26d80ef08bd 0xfe42498185089d 0x13c033826f0916) (w 0x262ff8008809f 0xf9c1f6813707d5 0x3a61ec83ef07d2 0x46c0cf8131036d)))) (q (q (q (w 0x9bc06d829f064e 0x844024803f0572 0x5408b84c904d6 0x31c02780c7037a) (w 0x324004806d01d2 0x400380b704d6 0xf941b581948013 0x1c1ec83ef07da)) (q (w 0x17412b40158002 0x11fc02384c68093 0x10c423484d509b6 0x45c274837706d6) (w 0x11340238456809f 0x10a4225845b08be 0xa640f9804f0502 0x12428d803f00f2))) (q (q (w 0x42410281110676 0x17ec0bf81b70286 0x30c199811709d2 0x2400a800702f2) (w 0xf4415083b8808f 0x1c12280d70586 0x724065404f808e 0x17ec0a2817b04de)) (q (w 0x1c023804f04d6 0x812023c009002a 0x5fc0db81430212 0x13c0678134809f) (w 0xb5c00a80d30186 0x1b608b8009008e 0x914020826f01c1 0xf3c07a81208083))))))) (q (q (q (q (q (w 0xfc067826f0602 0x72402080c3009e 0x11c16b806d04d6 0x54003811709d2) (w 0x1c1c940418012 0x560048014808f 0x1b62fd814902bd 0x12c203cc21102f2)) (q (w 0x1e205bc0d90b96 0x21c1364079822e 0x1a420040c98586 0xffc20183f5007a) (w 0x5ec06480b10566 0x15a408a83110676 0x4fc0db81930216 0xc0c2fd806d028a))) (q (q (w 0x104063800700f2 0xf600a81170012 0x344067814101ed 0x7cc086801880d3) (w 0xf200cc1130ad2 0x12414c803f04de 0x454188833b0032 0x4fc0bd81b70216)) (q (w 0x1a42fd806d028a 0x54063811700f2 0x53c2fd40198082 0x6dc0808204807b) (w 0x17ec01e80d502aa 0x54063801905ae 0x660208009022e 0x115c25f81070791)))) (q (q (q (w 0x78c0df85cb0982 0x2dc193403d85ee 0xbdc0f185fb0292 0x115c18284be8083) (w 0x117c18284cc80d3 0x1a417b85ca80db 0x5140c981e300da 0x1040a08031036e)) (q (w 0x1c061803d0422 0x5600a80190012 0x131c25f818507fd 0x5403385cb08ae) (w 0x6417b81e3000e 0x1c04b40158012 0x2400c82f703c6 0x1741074009802a))) (q (q (w 0x1844011811d0a96 0x106c00381870592 0x1084206842706d6 0x5a407180d8802b) (w 0xbaa00cc05d02e6 0x5410880190a96 0xf5420d80070842 0x6c20f84270002)) (q (w 0xafc21040158012 0x541f882a1032e 0x1034213801b083e 0xd4409540158012) (w 0x109c2108423084a 0x560048015081a 0xdac00385cb0849 0x1074196840d084e))))) (q (q (q (w 0xf9a004c009002a 0x14c16582d306c2 0xfa41ec83ef02ea 0x56000800902ee) (w 0xc9400a85cb07c9 0xdac1f6800707d2 0x240bb83d907de 0x841f440158002)) (q (w 0xfb4003801507d6 0x4004817707de 0x170c0f583fa8013 0x6600083ec802b) (w 0x6400dc1770bfd 0x8e0bb861a8043 0x8427484db0056 0x2400381170032))) (w 0x33 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,711622073747103769),(2,6493974572909001293964),(3,10603716655),(4,837756398619836463),(10,65892212976519090115174422),(11,8523422685585539956886),(12,711634718332534831),(13,1892505),(15,8043428987816328757280),(17,16308986009),(19,510074821463118411335620493359),(20,16242229367),(22,87971601760401),(24,133606367707305),(25,516155),(27,8523179475807733686318),(29,95),(31,1753174),(33,133603079372972),(34,1026923531727110294),(35,5829720631325326295087),(36,118211594354841),(37,95663820357678),(38,1094477525465874494),(39,4766925861977739339129945073098896),(45,4612217505312737574971),(48,118209916428351),(53,3529537925511141810234006117400608),(58,981870487116439579),(59,3579091738697908314141),(61,71032730817085111293927597),(62,133606166683835),(68,1026923531391606929),(70,5829734140473866838046),(71,14429913254),(72,8928755616911035449406),(73,1007712),(74,549504033107984443),(80,128655411290286),(81,4280162597888548397106),(83,12349391007),(85,14429864111),(92,702645114417979425),(93,539787801622670349839815540769),(101,14362001470),(102,12349472943),(110,4612217505313006010427),(111,4612235490020875821085),(118,8966153551103781183661),(121,133606435250363),(130,129207784546474),(134,1507471),(147,133605830910137),(151,12349489327),(153,4612231017211601076283),(168,16242098295),(171,1089970077414260850),(172,133605831114962),(173,8966158069548157657238),(174,4501537040870480265275),(188,1384601),(190,8375353294700285845542),(192,15705358447),(193,62265435742876078841716768),(194,4612167936026263937053),(196,16242131067),(199,125356406612143),(200,837768498281513018),(210,69519064343967803934179358),(211,8966171564952333484201),(215,102816283893914),(220,15503909074),(221,6309335972843594014818),(222,16242262243),(227,10201276503),(229,16242262139),(236,113259362132049),(240,569490201467781437438550605880),(242,15638143161),(248,14362542169),(253,54408192786748712834834463),(254,563014831990095931),(257,539785383070054845780838776864),(258,129207784317098),(259,101165808476310),(264,101166680875153),(265,118211460325521),(273,101165808476313),(281,11812593815),(283,73147945028897312072712335),(285,12349333657),(288,133055538471123),(292,133053390438543),(296,13825335343),(298,16443482301),(299,118211594354838),(303,702645111263797276),(305,4612231018861204144216),(313,702645111263338527),(315,8486484114706763743264),(317,127005942472854),(318,981868288160776281),(321,810742502202212376),(332,14631256187),(340,127008090284182),(342,4464621025928226742289),(344,1089990971020861590),(346,37783396411906800039993369),(347,14430126223),(348,127008760987814),(360,4501442453732627988506),(362,15705358563),(363,16242229475),(364,98967590600816),(367,4501537040869876023343),(369,16241868923),(371,4169401061505165942801),(373,4612217505313006010430),(380,102266259095598),(383,133605830852786),(384,129207784276138),(388,98967590600800),(390,837753100084912186),(397,1035926881885814886),(398,711652310518079505),(399,711652313672720417),(400,539806542260518367199908053025),(403,98967590600824),(404,846777896626552977),(405,133603213639846),(412,1094503914618167474),(417,6420183078717662928942),(422,36558212023970648495807031495010541590),(423,15235227820),(429,16242221173),(433,6936818046561747853482),(441,1089970077414260853),(446,134156727763131),(452,1026923531391565992),(464,7895891064023671242784),(466,133605831188693),(469,16309305531),(474,7895922602416679034983),(519,127005942481071),(522,15503999151),(586,86869271273502),(622,783705507583754289),(628,15436464239),(629,126451421356128),(638,4501550551669362376766),(639,6161744005855139651682),(640,55617155274648418786271330),(644,133603213639830),(647,133603280773290),(649,833232459436818520),(651,15503655062),(653,15436791927),(657,117659422089262),(661,118208171557006),(672,14362271840),(674,98967925784622),(676,98967590600828),(682,4612217506412718964798),(698,4464643554371254550553),(699,37783433377478385054007338),(704,113810192195734),(720,4612231018861204144184),(723,133603213492374),(726,4169401061505165950993),(727,1094495120471548054),(736,10738720922),(742,102815075917981),(746,133056410632351),(748,977334451762233376),(751,1058470171944542412),(752,4612122919274195189789),(753,4612122919274195181597),(755,117659421843502),(759,8486285967319685120062),(765,1507506),(766,15503917271),(767,15503655065),(772,118761685713046),(774,4612231017211601076286),(781,16308986040),(784,810743601982406702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s927148,get4 s927148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s927148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x2430d855507d5 0xfa41928021800e 0x186c1f583510002 0xb0a015c0010012) (w 0x1c08b804d038e 0xac00c403d8012 0x82015c00107de 0x41f28353065a)) (q (w 0x10630683ea8043 0xa841ef808307a5 0x53401e818d052e 0x5d4141819b07de) (w 0x24000802b02e2 0xfbc00c80070082 0xae00083e9064a 0xf607685a107d5))) (q (q (w 0x3ac2d3800b0009 0xc40fd8283003a 0x2b40a680f30142 0x1613980b5076e) (w 0x22400b801102c9 0x2e0ce81b70422 0x161f780050081 0x5c40ba803d0505)) (q (w 0xd4c17d802102da 0xfa4192800507ca 0xfbc0158273033a 0x240008007022e) (w 0x4600d80058032 0x5e0ab83650a91 0x6e10280fd0285 0x760ce80c3036d)))) (q (q (q (w 0x8c010c0290bdd 0x45c0038009000a 0x124065402b8022 0x4142ef807b0306) (w 0x51c00e801701fa 0xb5c0bb85fb0036 0x8c01581cb0312 0x1c00480050022)) (q (w 0x66c194401b822e 0x51c0638017003b 0xac0bc85fb0036 0x140bb80090046) (w 0xd9416f83ca8037 0x1c1e883cd06a2 0x1400d8023016a 0xe4a00cc0090032))) (q (q (w 0x1c2fd8147002e 0xa400480ad003a 0x440bc811709d2 0x5dc00d80230032) (w 0x109a002c009000a 0x5dc30d8423011a 0x14004800107aa 0x117c156845a8003)) (q (w 0x1601983d9077e 0x261dc82270805 0x4610d821703b1 0x5e0ec8321058d) (w 0x2616385e10011 0x661e885ad09a9 0x6e0f880098012 0x1dc13e401d8172))))) (q (q (q (q (w 0xae02f82068047 0x95a01ec001017a 0x2e4004404180c6 0x8c40114009807a) (w 0x7c403180410b5e 0x24135825f061a 0x2004c03d0002 0x45c01080090baa)) (q (w 0x16002800905c6 0x29a004c0c10055 0x17c016402181d6 0x400480048047) (w 0x260608022800b 0x16000823b0009 0x127a015c1f1002d 0x80c13b82d106a6))) (q (q (w 0xbbc1c980bb0032 0x9ac0f282310676 0xac0308267056e 0xa640b5825103b2) (w 0x1c4040800d001e 0x17c2c080a50152 0x140bb8001017a 0x6619d82f2801b)) (q (w 0xada015c1b30009 0x294054808b047a 0x34015801d00c6 0x2400281770002) (w 0x924054400d8002 0x20400b402d80c6 0x7402f8581014a 0x4015802d03e2)))) (q (q (q (w 0x24006800502ee 0x12c40c740058002 0x361aa85748013 0x69a00bc14d0671) (w 0xcc013402b81a2 0x29411b80a8804f 0x59c04f81ae805b 0x6a01ec1b3029a)) (q (w 0x2f405f80c1015a 0xc03740418002 0x15c054801f04d6 0xe02080010036) (w 0x2e200dc0850b81 0x6c2e680030446 0x8c00080050082 0x632001c0410002))) (q (q (w 0x1fc0ce80a502c2 0x1040018177003a 0x1040118001000a 0x43429540038002) (w 0x18c04282b08037 0x6cc03181690036 0xc00280010037 0xc0318005005a)) (q (w 0x3ac076401d8002 0x169c0b380430336 0xc031801d029a 0x81a000c001000a) (w 0x13ac1ae400380c6 0xd1c0d98021095a 0x120c0e384af0956 0x425680bf0a82)))))) (q (q (q (q (q (w 0x114a002c0010952 0x1401e801d83fa 0x12bc2a084a9064a 0x25422940058002) (w 0x12a41b282de803f 0x1c0a884af0956 0x12a2011c001000a 0x9540c6402d864a)) (q (w 0x114c118814d06fa 0x1d4039825b069a 0xf61fe809900e2 0xf401280c5078d) (w 0x7c41f08055013a 0x15042418007015a 0x40118005082e 0x5340398452807b))) (q (q (w 0x27402881670136 0x30c1e383fd004a 0x105c01e8177018e 0x1400380ad0002) (w 0x5b400640058046 0x8e043828e801b 0xb34183811905d1 0xf61928046804b)) (q (w 0xd9418c80250725 0xd1c1da4025864a 0x12a425684ab095e 0xf8400680208083) (w 0x120c25684af068e 0x5dc010400d8002 0x10425284ab001a 0x4048400d8002)))) (q (q (q (w 0xb4006800702a2 0x6c430d400d8002 0x129c1b385768043 0x6dc09380170596) (w 0x12bc28780f50042 0xb400e8001005a 0x42a084af0952 0xc22002c00d000a)) (q (w 0x6ac0cd81990056 0x12bc2538367003e 0x13ac0be401d8002 0x3cc1d580db094a) (w 0x7e000802d0656 0x114c2a081fd095d 0x12a4016801d003e 0x150400680050356))) (q (q (w 0x28c25840058002 0x5141c4835b0972 0x7600882c6801b 0x361c4800d0965) (w 0xc0200fc0e70571 0x1882010c19b01fe 0xae17c81990336 0x12bc25384eb0049)) (q (w 0xa425584a9094a 0x51428040258002 0xbec1a382cd0146 0x1060018046805b) (w 0x12a425681e1095d 0xbfa023c0290956 0x1260a682d50142 0xdcc1af82fb0635))))) (q (q (q (q (w 0x115a026c02905b2 0x117422d8459005a 0xb60c0803308c2 0x7f2029c4fd0949) (w 0xd1c19b405586a6 0x105c0c284a680af 0xaa2033c3fd08a6 0x2a404282b70482)) (q (w 0x12ba034c063014a 0x640b5406780ce 0xaa407581db03ca 0x18c00180a9056e) (w 0x112400084ae8033 0x8c1d2815880c7 0x6942124023847a 0xbec131406d8842))) (q (q (w 0x111c21f8443088a 0xa403180050bce 0xf5a00dc01b00df 0xa8413c83f30186) (w 0x1c60568379058e 0x31c1f982b507ad 0x1c411383bd018a 0x10ec22083470632)) (q (w 0x111c0258443088a 0x2b403181cb004a 0x1c0498392804b 0x112003c0290002) (w 0xf5c188805d01fa 0xb1c0388279062e 0x10ec21e81b3015a 0xef2022c04b070a)))) (q (q (q (w 0x87c11384350426 0x10ec1a380450436 0x1c2238443088a 0xb5c037801b004a) (w 0x10ea003c06309d2 0x142f3844300d6 0x145a00dc0ad00c6 0x6e00d81b300ca)) (q (w 0x1e0d9861b000e 0x18c1a180370581 0x2a012c43b0886 0x10f417383bd0a26) (w 0x11142f183f3068e 0x9420584470886 0x5442f3843b00de 0x960038063000a))) (q (q (w 0x24c020816d008d 0xa01bc0290002 0xa41ae400380c2 0x10fc17d8445068e) (w 0x1822020c4470886 0x9e41eb805d02ee 0x111c21d804104d6 0x1c03184e9006e)) (q (w 0xf42544037804a 0x12b4255835106ca 0x1c03480630002 0xef201ec037004a) (w 0x110c21e800b05ce 0x12c001840b0876 0x10ec2f183f30a26 0x18c22283470716))))))) (q (q (q (q (q (w 0xe02580030816 0x111c001826b0bf9 0x1c0128037007a 0xcac16584fe8007) (w 0x10fc00b83ab05f6 0xe3c22184470092 0x143c16581ba800f 0x110401582ff0632)) (q (w 0x1c07980310142 0x12c2218385071e 0x53403180050a46 0x19428440078006) (w 0x1c0018049002e 0xe001800700fa 0xc9425681330955 0xbe400084530952))) (q (q (w 0x1292003c0630006 0x12a419284ad00aa 0xc17c800108a6 0x14400a400b80c6) (w 0x59c0a280de802b 0x6c0054015802a 0xf840578014802f 0xff416985ff0046)) (q (w 0x18c229836b00ce 0x1c00b8019082e 0xbe400080050016 0x137401340158006) (w 0x56c0a480d90422 0x1940b4816701c6 0x128c25482f9094e 0x844027401988a6)))) (q (q (q (w 0x59c071814901b2 0x64169806502d2 0x1c00b84a3002a 0xbe400080050016) (w 0x79417a40018006 0x42fe80eb03b6 0xc17c80050016 0x1254137806c8003)) (q (w 0x332001c4250846 0x6da002c1b50366 0x1e01080ff040a 0x2e0b281230315) (w 0xd8c07c804d064d 0x5c40d881750356 0x3b4021401582da 0x5e0a6861b0356))) (q (q (w 0x12f425b82eb0965 0x2c0038389001a 0xb5c0da81390276 0x1e0db80170052) (w 0x1400381ad0199 0x5c00a40058002 0x63a002c001000a 0x39c0b2840f028e)) (q (w 0xd3c07c8362800f 0xb7400381b10356 0x160008005082a 0xa4019802d08bd) (w 0xb8c003c1810726 0x3601480050017 0xb1c059831d076d 0x16400981f10022))))) (q (q (q (q (w 0x814092805f0006 0xb5c000813d001a 0xc040034003807e 0x409c81690246) (w 0xa416b800505c6 0xa400540038006 0x814091808e800f 0x1400182d7000e)) (q (w 0x16c16c40038002 0x5240c885450012 0x1e09d8139022e 0x14001851b025e) (w 0xd4c193400b8002 0x4e40a480070012 0xc00580ab0276 0x406680050002))) (q (q (w 0xd4c0ae84a88007 0x114c1b584ad094a 0xe00184af000a 0x4c18f81f10039) (w 0x17542ff810d00ca 0x63c0a4813d000a 0x594207827b05ba 0xc00080e7082a)) (q (w 0x12ac1a88056800f 0xb8c00384af095a 0xb2c16e818f0292 0x59420a840f028a) (w 0x14000800301ce 0x1e18f83a08007 0x8cc00385d904cd 0x76401a831f001e)))) (q (q (w 0x394096802f0072 0xc0bb80010362 0x12b402984a8800f 0x114c01984af06d6) (w 0x6e2004c005000e 0x1504032816b0676 0x3ec0de84a701ba 0x24073801f0252)) (w 0x12bc25484530612 0x5c40d88175000e 0xec00080050006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h67 h69 h91 h95 h96 h126 h128 h184
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s927148 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u98 Z1942 98),Z3956,(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z648,Z2276,Z4114,Z648⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2699 u120 120) u124 124),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R Z1469 u157 157),(R u63 Z3237 63),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z2020,(R Z3977 u120 120),(R (R Z296 u66 66) u69 69)⟩,⟨Z755,Z2345,(R Z4132 u126 126),Z755⟩,⟨(R Z1155 u151 151),(R u63 Z2811 63),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨(R u96 Z1540 96),Z3613,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z403,(R (R Z2114 u73 73) u97 97),Z4029,Z403⟩,⟨(R u96 Z811 96),(R (R Z2456 u64 64) u176 176),(R Z4154 u120 120),(R u96 Z811 96)⟩,⟨(R u96 Z1225 96),(R (R Z2961 u123 123) u125 125),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u98 Z1735 98),Z3906,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u67 Z556 67),Z2200,(R Z4064 u126 126),(R u67 Z556 67)⟩,⟨(R u91 (R u67 Z951 67) 91),(R u98 (R u82 Z2586 82) 98),(R u91 (R u67 Z951 67) 91),(R u91 (R u67 Z951 67) 91)⟩,⟨(R u91 Z1370 91),(R (R Z3094 u64 64) u188 188),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u98 Z1836 98),(R Z3931 u112 112),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1976,Z3961,(R u67 (R u65 Z118 65) 67)⟩,⟨(R (R Z666 u69 69) u73 73),Z2307,Z4118,(R (R Z666 u69 69) u73 73)⟩,⟨(R u82 Z1103 82),(R Z2724 u181 181),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1490,(R u63 Z3242 63),Z1490,Z1490⟩⟩,⟨⟨Z314,Z2041,Z3985,Z314⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2381 u112 112) u126 126),(R (R Z4137 u112 112) u120 120),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2821 63),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u63 Z1573 63),Z3641,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨Z497,(R u98 Z2148 98),(R Z4033 u126 126),Z497⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2461 u64 64) u176 176),(R Z4158 u120 120),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u91 Z1265 91),Z2977,(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨Z1746,Z3912,Z1746,Z1746⟩⟩,⟨⟨Z571,(R (R Z2222 u111 111) u123 123),(R Z4101 u126 126),Z571⟩,⟨(R u67 Z962 67),(R Z2616 u179 179),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R u63 Z3127 63),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨Z1866,(R Z3936 u120 120),Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z2005 u111 111) u119 119),Z3969,(R u67 (R u65 Z128 65) 67)⟩,⟨Z718,(R (R Z2326 u111 111) u125 125),(R Z4122 u124 124),Z718⟩,⟨(R u82 Z1115 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3246 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z333 67),Z2064,(R Z4015 u126 126),(R u67 Z333 67)⟩,⟨Z781,(R u63 Z2392 63),Z4142,Z781⟩,⟨Z1182,Z2871,Z1182,Z1182⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3773,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩,⟨⟨Z512,(R u98 Z2157 98),Z4055,Z512⟩,⟨(R u82 Z907 82),Z2512,(R Z4162 u120 120),(R u82 Z907 82)⟩,⟨Z1288,(R u63 Z3019 63),Z1288,Z1288⟩,⟨(R u67 Z1781 67),(R Z3917 u126 126),(R u67 Z1781 67),(R u67 Z1781 67)⟩⟩,⟨⟨Z618,Z2230,Z4106,Z618⟩,⟨(R u82 Z1009 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R u63 Z3137 63),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z1886,Z3940,Z1886,Z1886⟩⟩⟩,⟨⟨⟨Z185,(R (R Z2010 u111 111) u119 119),Z3973,Z185⟩,⟨(R Z747 u143 143),Z2333,Z4127,(R Z747 u143 143)⟩,⟨Z1140,Z2755,Z1140,Z1140⟩,⟨(R u96 Z1527 96),Z3327,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u67 Z345 67),Z2093,Z4024,(R u67 Z345 67)⟩,⟨Z792,(R u63 Z2399 63),Z4148,Z792⟩,⟨(R u96 Z1210 96),(R Z2938 u185 185),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3896,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u91 (R u67 Z546 67) 91),(R Z2191 u171 171),Z4060,(R u91 (R u67 Z546 67) 91)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2539 u81 81) u97 97),(R Z4166 u126 126),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u82 Z1323 82),(R u63 Z3030 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u67 Z1791 67),Z3924,(R u67 Z1791 67),(R u67 Z1791 67)⟩⟩,⟨⟨Z630,Z2242,(R Z4110 u120 120),Z630⟩,⟨Z1051,Z2647,Z1051,Z1051⟩,⟨(R u91 Z1428 91),(R (R Z3198 u64 64) u190 190),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u34 Z1916 34),Z3950,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u98 Z1943 98),(R Z3957 u120 120),(R u67 (R u65 Z115 65) 67)⟩,⟨Z654,(R Z2297 u173 173),(R Z4115 u112 112),Z654⟩,⟨(R (R Z1072 u69 69) u81 81),Z2700,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R Z1470 u157 157),(R u63 Z3239 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z300,Z2021,Z3978,Z300⟩,⟨Z761,Z2362,(R Z4134 u112 112),Z761⟩,⟨Z1156,(R u63 Z2814 63),Z1156,Z1156⟩,⟨(R Z1551 u126 126),Z3632,(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩,⟨⟨Z404,(R (R Z2115 u73 73) u97 97),(R Z4030 u120 120),Z404⟩,⟨(R u96 Z815 96),(R (R Z2458 u64 64) u176 176),Z4155,(R u96 Z815 96)⟩,⟨(R Z1231 u120 120),(R (R Z2964 u123 123) u125 125),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u98 Z1736 98),Z3907,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z2217 u111 111) u123 123),Z4079,(R u91 Z557 91)⟩,⟨(R u91 Z952 91),(R u98 (R u82 Z2587 82) 98),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u91 Z1381 91),(R (R Z3096 u64 64) u188 188),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u98 Z1837 98),Z3933,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1979 u167 167),Z3963,(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z669 u69 69) u73 73),Z2320,Z4119,(R (R Z669 u69 69) u73 73)⟩,⟨(R u82 Z1107 82),Z2732,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3243 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z320,Z2044,Z3993,Z320⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z2385 63),(R Z4138 u112 112),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2823 63),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3665,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩,⟨⟨Z498,(R u98 Z2151 98),Z4051,Z498⟩,⟨(R u18 (R u1 Z840 1) 18),Z2488,Z4159,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1268,Z2978,Z1268,Z1268⟩,⟨Z1763,(R Z3914 u120 120),Z1763,Z1763⟩⟩,⟨⟨Z612,Z2223,Z4103,Z612⟩,⟨(R u91 (R u67 Z963 67) 91),(R Z2619 u179 179),(R u91 (R u67 Z963 67) 91),(R u91 (R u67 Z963 67) 91)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R u63 Z3128 63),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨Z1877,Z3937,Z1877,Z1877⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z2006 u111 111),Z3970,(R u67 (R u65 Z129 65) 67)⟩,⟨Z719,(R (R Z2328 u111 111) u125 125),(R Z4123 u126 126),Z719⟩,⟨(R u82 Z1119 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1500,(R (R (R u63 Z3247 63) u64 64) u191 191),Z1500,Z1500⟩⟩,⟨⟨Z335,Z2076,Z4018,Z335⟩,⟨Z784,(R u63 Z2394 63),Z4144,Z784⟩,⟨Z1186,Z2912,Z1186,Z1186⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3774,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩,⟨⟨Z513,(R u98 Z2158 98),(R Z4056 u112 112),Z513⟩,⟨(R u82 Z909 82),Z2525,(R (R Z4163 u120 120) u124 124),(R u82 Z909 82)⟩,⟨(R u82 Z1316 82),(R u63 Z3023 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u67 Z1782 67),Z3918,(R u67 Z1782 67),(R u67 Z1782 67)⟩⟩,⟨⟨Z621,Z2231,Z4107,Z621⟩,⟨(R u82 Z1011 82),(R Z2644 u123 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u91 Z1423 91),(R u63 Z3138 63),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z1892,Z3943,Z1892,Z1892⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z2011,Z3974,(R u1 Z207 1)⟩,⟨(R Z748 u143 143),Z2339,(R Z4129 u120 120),(R Z748 u143 143)⟩,⟨(R Z1151 u151 151),Z2789,(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R u96 Z1528 96),Z3328,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z346,Z2096,(R Z4025 u112 112),Z346⟩,⟨Z795,(R u63 Z2401 63),(R Z4150 u124 124),Z795⟩,⟨(R u96 Z1213 96),Z2958,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3897,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u67 Z547 67),(R Z2193 u171 171),(R Z4061 u120 120),(R u67 Z547 67)⟩,⟨Z917,(R u34 (R u18 Z2551 18) 34),(R (R Z4167 u124 124) u126 126),Z917⟩,⟨(R u82 Z1329 82),(R u63 Z3035 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u67 Z1792 67),Z3928,(R u67 Z1792 67),(R u67 Z1792 67)⟩⟩,⟨⟨Z632,Z2253,Z4111,Z632⟩,⟨Z1053,Z2652,Z1053,Z1053⟩,⟨(R u96 Z1432 96),(R (R Z3199 u64 64) u190 190),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u98 Z1932 98),Z3951,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u98 Z1948 98),(R Z3959 u124 124),(R u67 (R u65 Z116 65) 67)⟩,⟨Z660,(R Z2299 u173 173),Z4116,Z660⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z2721 u181 181),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R Z1471 u157 157),(R u63 Z3240 63),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨Z308,Z2028,(R Z3979 u124 124),Z308⟩,⟨(R (R Z773 u95 95) u111 111),Z2364,(R Z4135 u112 112),(R (R Z773 u95 95) u111 111)⟩,⟨Z1158,(R u63 Z2815 63),Z1158,Z1158⟩,⟨(R u63 Z1568 63),Z3635,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z405,(R u34 Z2122 34),Z4031,Z405⟩,⟨(R u96 Z817 96),(R (R Z2459 u64 64) u176 176),(R Z4156 u124 124),(R u96 Z817 96)⟩,⟨Z1235,Z2965,Z1235,Z1235⟩,⟨(R u98 Z1739 98),Z3908,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u91 (R u67 Z558 67) 91),(R (R Z2219 u111 111) u123 123),Z4081,(R u91 (R u67 Z558 67) 91)⟩,⟨(R u91 (R u67 Z960 67) 91),Z2594,(R u91 (R u67 Z960 67) 91),(R u91 (R u67 Z960 67) 91)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R u63 Z3125 63),(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨(R u98 Z1839 98),Z3934,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z1983 u167 167),Z3965,(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z2323 u111 111) u125 125),(R Z4120 u120 120),(R (R Z670 u69 69) u73 73)⟩,⟨(R u82 Z1108 82),Z2745,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3244 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z331 67),(R (R Z2058 u112 112) u120 120),Z3995,(R u67 Z331 67)⟩,⟨Z777,(R u63 Z2388 63),(R (R Z4139 u112 112) u124 124),Z777⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2824 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3706,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z2152 98),Z4053,(R (R Z509 u66 66) u73 73)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2499,(R Z4160 u124 124),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u91 Z1274 91),Z3001,(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨Z1777,Z3915,Z1777,Z1777⟩⟩,⟨⟨Z614,Z2226,Z4104,Z614⟩,⟨Z970,(R Z2620 u179 179),Z970,Z970⟩,⟨Z1394,(R u63 Z3135 63),Z1394,Z1394⟩,⟨Z1880,(R Z3938 u124 124),Z1880,Z1880⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z2008 u111 111) u119 119),Z3971,(R u67 (R u65 Z130 65) 67)⟩,⟨Z720,Z2329,(R Z4124 u112 112),Z720⟩,⟨(R u82 Z1120 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1507,Z3317,Z1507,Z1507⟩⟩,⟨⟨(R u67 Z343 67),Z2089,Z4022,(R u67 Z343 67)⟩,⟨Z786,(R u63 Z2396 63),(R Z4145 u120 120),Z786⟩,⟨Z1189,(R Z2933 u185 185),Z1189,Z1189⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3854,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩,⟨⟨Z519,(R u98 Z2160 98),Z4058,Z519⟩,⟨(R u82 Z910 82),(R (R Z2537 u81 81) u97 97),(R (R Z4164 u120 120) u126 126),(R u82 Z910 82)⟩,⟨(R u82 Z1319 82),(R u63 Z3024 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1789,Z3919,Z1789,Z1789⟩⟩,⟨⟨Z622,Z2233,Z4108,Z622⟩,⟨Z1023,(R (R Z2645 u119 119) u123 123),Z1023,Z1023⟩,⟨(R u96 (R u91 Z1425 91) 96),(R u63 Z3139 63),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z1900 u69 69) u97 97),Z3945,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨Z287,Z2016,Z3975,Z287⟩,⟨(R Z749 u143 143),Z2341,Z4130,(R Z749 u143 143)⟩,⟨(R Z1153 u151 151),(R (R Z2805 u120 120) u126 126),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R u96 Z1529 96),Z3496,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z400,Z2102,Z4027,Z400⟩,⟨(R u96 Z806 96),(R u63 Z2402 63),(R Z4152 u126 126),(R u96 Z806 96)⟩,⟨(R u96 Z1216 96),(R (R Z2959 u123 123) u125 125),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3900,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u91 Z548 91),(R Z2195 u171 171),Z4062,(R u91 Z548 91)⟩,⟨(R (R Z941 u3 3) u27 27),(R u98 (R u82 Z2577 82) 98),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R u82 Z1332 82),(R (R Z3092 u64 64) u188 188),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1826 98),Z3929,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z634,Z2258,(R Z4112 u124 124),Z634⟩,⟨Z1058,Z2664,Z1058,Z1058⟩,⟨(R u96 Z1437 96),(R (R Z3200 u64 64) u190 190),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u98 Z1936 98),(R Z3952 u112 112),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u98 Z1950 98),(R Z3960 u126 126),(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R Z665 u69 69) u73 73),(R Z2300 u173 173),Z4117,(R (R Z665 u69 69) u73 73)⟩,⟨Z1076,(R Z2722 u181 181),Z1076,Z1076⟩,⟨Z1479,(R u63 Z3241 63),Z1479,Z1479⟩⟩,⟨⟨Z310,Z2031,(R Z3980 u126 126),Z310⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2376 u112 112) u126 126),(R Z4136 u112 112),(R (R Z774 u95 95) u111 111)⟩,⟨Z1161,(R u63 Z2817 63),Z1161,Z1161⟩,⟨(R u63 Z1569 63),Z3639,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z2145 98),(R Z4032 u124 124),(R u1 Z421 1)⟩,⟨(R u96 Z820 96),(R (R Z2460 u64 64) u176 176),(R Z4157 u126 126),(R u96 Z820 96)⟩,⟨(R u91 Z1262 91),Z2966,(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3909 u112 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z565,(R (R Z2221 u111 111) u123 123),(R Z4095 u120 120),Z565⟩,⟨(R u91 Z961 91),(R Z2615 u179 179),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R u63 Z3126 63),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨Z1852,Z3935,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1985,Z3967,(R u67 (R u65 Z127 65) 67)⟩,⟨Z671,(R (R Z2325 u111 111) u125 125),Z4121,Z671⟩,⟨(R u82 Z1109 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3245 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z2063 u112 112) u120 120),(R Z4009 u120 120),(R u67 Z332 67)⟩,⟨Z778,(R u63 Z2390 63),(R (R Z4140 u112 112) u126 126),Z778⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2826 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3756,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z2154 98),Z4054,(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 Z906 82),Z2511,(R Z4161 u126 126),(R u82 Z906 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z3017 u124 124) u126 126),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u67 Z1779 67),(R Z3916 u124 124),(R u67 Z1779 67),(R u67 Z1779 67)⟩⟩,⟨⟨Z616,Z2229,(R Z4105 u112 112),Z616⟩,⟨(R u82 Z1000 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1414,(R u63 Z3136 63),Z1414,Z1414⟩,⟨Z1881,(R Z3939 u126 126),Z1881,Z1881⟩⟩⟩,⟨⟨⟨Z184,(R (R Z2009 u111 111) u119 119),(R Z3972 u112 112),Z184⟩,⟨Z723,Z2332,Z4126,Z723⟩,⟨Z1129,Z2753,Z1129,Z1129⟩,⟨Z1510,Z3318,Z1510,Z1510⟩⟩,⟨⟨(R u67 Z344 67),Z2091,Z4023,(R u67 Z344 67)⟩,⟨Z790,(R u63 Z2398 63),(R Z4146 u120 120),Z790⟩,⟨Z1192,(R Z2934 u185 185),Z1192,Z1192⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3895,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩,⟨⟨(R u91 Z544 91),Z2170,Z4059,(R u91 Z544 91)⟩,⟨(R u82 Z912 82),(R (R Z2538 u81 81) u97 97),(R Z4165 u124 124),(R u82 Z912 82)⟩,⟨(R u82 Z1322 82),(R u63 Z3029 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u67 Z1790 67),Z3922,(R u67 Z1790 67),(R u67 Z1790 67)⟩⟩,⟨⟨Z628,Z2240,Z4109,Z628⟩,⟨Z1038,(R (R Z2646 u119 119) u123 123),Z1038,Z1038⟩,⟨(R u96 (R u91 Z1426 91) 96),(R u63 Z3140 63),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z1905,Z3949,Z1905,Z1905⟩⟩⟩,⟨⟨⟨Z288,Z2019,Z3976,Z288⟩,⟨Z751,Z2343,(R Z4131 u124 124),Z751⟩,⟨(R Z1154 u151 151),(R u63 Z2808 63),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u96 Z1538 96),Z3506,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z402,(R (R Z2112 u73 73) u97 97),Z4028,Z402⟩,⟨(R u96 Z809 96),Z2448,Z4153,(R u96 Z809 96)⟩,⟨(R u96 Z1222 96),(R (R Z2960 u123 123) u125 125),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3902,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u91 (R u67 Z555 67) 91),Z2198,(R Z4063 u124 124),(R u91 (R u67 Z555 67) 91)⟩,⟨Z950,(R u98 (R u82 Z2583 82) 98),Z950,Z950⟩,⟨(R u91 Z1369 91),(R (R Z3093 u64 64) u188 188),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u98 Z1827 98),Z3930,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z647,(R (R Z2275 u112 112) u124 124),(R Z4113 u126 126),Z647⟩,⟨Z1064,Z2665,Z1064,Z1064⟩,⟨Z1447,(R (R Z3201 u64 64) u190 190),Z1447,Z1447⟩,⟨(R u98 Z1937 98),Z3955,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
