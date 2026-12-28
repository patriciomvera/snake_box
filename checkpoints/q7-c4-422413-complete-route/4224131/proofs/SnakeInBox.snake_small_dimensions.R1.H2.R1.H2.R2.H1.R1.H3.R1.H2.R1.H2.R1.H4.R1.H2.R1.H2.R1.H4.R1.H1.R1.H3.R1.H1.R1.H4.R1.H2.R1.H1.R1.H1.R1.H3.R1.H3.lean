import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2539828 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138548935098396) (lf 155655) (lf 155655)) (lf 1515689) (lf 15772246155) (lf 135805995344051)) (node (node (lf 43431850270727) (lf 12214362166) (lf 43431850270727) (lf 43431850270727)) (lf 1080969475363504272) (lf 14295916693) (lf 139104597410012)) (node (node (lf 118207768879239) (lf 138552827412566) (lf 118207768879239) (lf 118207768879239)) (lf 66524279136281) (lf 68725987057741) (lf 3522875)) (node (lf 35736342749209) (lf 139101174472885) (lf 136905372803241) (lf 3219847))) (node (node (node (lf 2617368583) (lf 16241279006) (lf 2617368583) (lf 2617368583)) (lf 129205167022219) (lf 15906480269) (lf 139104664576213)) (node (node (lf 95667109314694) (lf 12483035194) (lf 95667109314694) (lf 95667109314694)) (lf 133603213631667) (lf 122610110881991) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 16643981413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 53332555800657) (lf 3211591)) (node (lf 88521156264080) (lf 12953526433) (lf 1062978719843958954) (lf 9664225296))) (node (node (node (lf 110511187370119) (lf 786467) (lf 110511187370119) (lf 110511187370119)) (lf 1941677) (lf 62128917192721) (lf 16577880279)) (node (node (lf 5570453523) (lf 128655746220096) (lf 5570453523) (lf 5570453523)) (lf 12685090997) (lf 66526426882121) (lf 3391773)) (node (node (lf 102814874558603) (lf 136355683172466) (lf 102814874558603) (lf 102814874558603)) (lf 103916399583387) (lf 958565) (lf 3514795)) (node (lf 1482915) (lf 43435608825863) (lf 8855504637150434525356) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 102266258800686) (lf 13624270987) (lf 13624270987)) (lf 12953444521) (lf 14430134419) (lf 1121531563521933528)) (node (node (lf 954848893111279762) (lf 827470) (lf 954848893111279762) (lf 954848893111279762)) (lf 135802102669463) (lf 14967087259) (lf 3326247)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 135805190037671) (lf 3482023)) (node (lf 127005875314855) (lf 7047159881) (lf 7584161873) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 12214255646) (lf 1204359) (lf 1204359)) (lf 15637749897) (lf 7315529805) (lf 1108019665060905138)) (node (node (lf 25840603750411) (lf 12214640694) (lf 25840603750411) (lf 25840603750411)) (lf 63225610002451) (lf 16443482325) (lf 2023647)) (node (node (lf 963853893275631750) (lf 15704342624) (lf 963853893275631750) (lf 963853893275631750)) (lf 106115288719541) (lf 68725718491165) (lf 3440961)) (node (lf 53330676293663) (lf 139100905971869) (lf 9150666052578913616040) (lf 3506557))) (node (node (node (lf 4765048839) (lf 11678277678) (lf 4765048839) (lf 4765048839)) (lf 8633913990596238000266) (lf 5436465167) (lf 139104933028021)) (node (node (lf 88520417992841) (lf 128655343566906) (lf 88520417992841) (lf 88520417992841)) (lf 8929061901273753084066) (lf 122609976533143) (lf 3244301)) (node (node (lf 7969822190145161576584) (lf 128658296356966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7084382990303170461848) (lf 1585320401323032608) (lf 3342675)) (node (lf 319523) (lf 811075) (lf 68727060930637) (lf 9664503824))) (node (node (node (lf 900812294115631238) (lf 15435874339) (lf 900812294115631238) (lf 900812294115631238)) (lf 1433647) (lf 131955422757008) (lf 16577650871)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 16443154581) (lf 66526963769369) (lf 3440927)) (node (lf 12550627467) (lf 103366643826842) (lf 2007269) (lf 3342691)) (node (lf 1482925) (lf 98531217785703672605851654) (lf 925775) (lf 10201186328))) (node (node (node (lf 7453250302387237781643) (lf 117659421818926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16174817455) (lf 1744981) (lf 1121531562716496056)) (node (node (lf 17044108140563) (lf 16107044942) (lf 17044108140563) (lf 17044108140563)) (lf 1107986675685277862) (lf 14967005387) (lf 3506479)) (node (lf 8117414157133615890572) (lf 68723570810909) (lf 9076843046387410583718) (lf 3506547)) (node (lf 127005338427527) (lf 15638012103) (lf 132506990739664) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 639006) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 14027432139) (lf 68727597867123)) (node (node (lf 43433863667727) (lf 131953610063926) (lf 43433863667727) (lf 43433863667727)) (lf 92487031319405306755432466) (lf 1761367) (lf 3195139)) (node (node (lf 84628054252200188107210772) (lf 16912449632) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719513) (lf 14832803997) (lf 3547567)) (node (lf 53330676293661) (lf 9298023808193998979228) (lf 130307900334283) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 12483584058) (lf 10134610055) (lf 10134610055)) (lf 4094009357) (lf 53331750412365) (lf 9150688575524852891828)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 9076798002144061472918) (lf 3522833)) (node (node (lf 17044376608779) (lf 138553901154406) (lf 17044376608779) (lf 17044376608779)) (lf 1531963) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 1368227) (lf 1745097) (lf 139104396091627) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 16107462768) (lf 2885804043) (lf 2885804043)) (lf 1360112928808026126) (lf 63227757748243) (lf 1693419988130267192)) (node (node (lf 14161240211) (lf 1876035) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 119311441666201) (lf 3178789)) (node (lf 51129237069837) (lf 35738222026805) (lf 7047274535) (lf 3342697)) (node (lf 1368103) (lf 117661167575174) (lf 876591) (lf 126454038577176))) (node (node (node (lf 86321394720907) (lf 126455514972206) (lf 86321394720907) (lf 86321394720907)) (lf 16174653585) (lf 6241853525) (lf 1711436585663037532)) (node (node (lf 30238650327059) (lf 14362083414) (lf 30238650327059) (lf 30238650327059)) (lf 1515577) (lf 122060556353738) (lf 3326259)) (node (lf 1288047087694561294) (lf 106115557187741) (lf 66528037642343) (lf 3252619)) (node (lf 8486285992611741450374) (lf 14027399305) (lf 1666395641519816754) (lf 10469769244)))) (node (node (node (node (lf 1543577607) (lf 1875998) (lf 1543577607) (lf 1543577607)) (lf 129204227498123) (lf 14832771277) (lf 112434528969722038816768052)) (node (node (lf 783705509597364358) (lf 105565599039546) (lf 783705509597364358) (lf 783705509597364358)) (lf 102816485367955) (lf 1540279456911376406) (lf 3326211)) (node (node (lf 119307817394327) (lf 16107044965) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297241) (lf 139103053717661) (lf 3260741)) (node (lf 88521223381137) (lf 175926223011872) (lf 129758144512202) (lf 95667175669776))) (node (node (node (lf 13355901063) (lf 639011) (lf 13355901063) (lf 13355901063)) (lf 11611234445) (lf 62127843434513) (lf 16712130791)) (node (node (lf 3422740499) (lf 12885688384) (lf 3422740499) (lf 3422740499)) (lf 12416622771) (lf 66526426882133) (lf 3490073)) (node (node (lf 32437673615371) (lf 138554169589866) (lf 32437673615371) (lf 32437673615371)) (lf 1414163272302936090) (lf 1089999767986790562) (lf 3375457)) (node (lf 368675) (lf 1876181) (lf 139104127639725) (lf 85772107743256))) (node (node (node (lf 11476770955) (lf 16644333688) (lf 11476770955) (lf 11476770955)) (lf 96218677297294) (lf 133605092925651) (lf 136905775554745)) (node (node (lf 10182981059645553156114) (lf 16241279043) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101717107957927) (lf 1117012018962530504) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 33539064438813) (lf 6912794663) (lf 3162479)) (node (lf 100617059377319) (lf 7047028807) (lf 13503521123394619293742) (lf 136349643374616))) (node (node (node (lf 1171471) (lf 136351119769646) (lf 1171471) (lf 1171471)) (lf 16174817425) (lf 7852433429) (lf 139104664527069)) (node (node (lf 47832447049751) (lf 128657222615126) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558553) (lf 122059885199514) (lf 3522871)) (node (lf 18144022470673) (lf 103916399599773) (lf 132506789404841) (lf 3449251)) (node (lf 7046897705) (lf 8560262142083443769480) (lf 135806129692883) (lf 128653330300956))))) (node (node (node (node (node (lf 155659) (lf 286750) (lf 155659) (lf 155659)) (lf 1908905) (lf 128656552321162) (lf 133605898215603)) (node (node (lf 25840603766799) (lf 12214452278) (lf 25840603766799) (lf 25840603766799)) (lf 1080969475229286544) (lf 14832836821) (lf 139104597409980)) (node (node (lf 118209782161559) (lf 827488) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023605) (lf 53332555702301) (lf 3350935)) (node (lf 53328528793625) (lf 106115557073053) (lf 136904835670185) (lf 3375485))) (node (node (node (lf 4764852231) (lf 16643981342) (lf 4764852231) (lf 4764852231)) (lf 6862972516324592599178) (lf 8707854109071898132620) (lf 139104664576181)) (node (node (lf 1187857) (lf 12483076154) (lf 1187857) (lf 1187857)) (lf 133602945163411) (lf 122610110881943) (lf 3547567)) (node (node (lf 7969714099905612644488) (lf 16644874360) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184553) (lf 53332555735073) (lf 3359055)) (node (lf 105563922071704) (lf 106115490054304) (lf 129207784521898) (lf 9664315408))) (node (node (node (lf 92919001391241) (lf 1335392) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 132505178579089) (lf 16577880247)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 16443187381) (lf 66526426882073) (lf 3490077)) (node (node (lf 10537361547) (lf 138554706460786) (lf 10537361547) (lf 10537361547)) (lf 102816351084699) (lf 1876195) (lf 3539297)) (node (lf 1417385) (lf 56630687899719) (lf 9298240007367613317292) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 105564793733166) (lf 11476885643) (lf 11476885643)) (lf 11745435793) (lf 133605092909203) (lf 1121531563521933496)) (node (node (lf 954862087250813074) (lf 1876046) (lf 954862087250813074) (lf 954862087250813074)) (lf 100617327796375) (lf 14832787659) (lf 3244331)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 1108013067185963206) (lf 3359091)) (node (lf 127004935774343) (lf 5973286921) (lf 1657386792527921232) (lf 95667980976156)))) (node (node (node (node (lf 1335431) (lf 12482723870) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 5436448781) (lf 1099011914909499570)) (node (node (lf 43432789794827) (lf 15369420854) (lf 43432789794827) (lf 43432789794827)) (lf 63225878437907) (lf 14832803989) (lf 2015454)) (node (node (lf 963870385950048390) (lf 16107044960) (lf 963870385950048390) (lf 963870385950048390)) (lf 101717107974297) (lf 12839366271999003951132) (lf 3473729)) (node (lf 53328528777241) (lf 139100905906333) (lf 1925227) (lf 3539325))) (node (node (node (lf 9597689991) (lf 12214255651) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 5302181903) (lf 136905641074869)) (node (node (lf 9731940489) (lf 131953878499386) (lf 9731940489) (lf 9731940489)) (lf 8929043885775664726162) (lf 9076798002144061571270) (lf 3211535)) (node (node (lf 7969822190145161560200) (lf 131956831289446) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150449853405433594024) (lf 1585320401054597152) (lf 3359063)) (node (lf 352291) (lf 630857) (lf 68727060930605) (lf 15369109520))) (node (node (node (lf 1138699) (lf 15436374118) (lf 1138699) (lf 1138699)) (lf 3154468903) (lf 131955422724240) (lf 9150697582724241866934)) (node (node (lf 12013723795) (lf 639043) (lf 12013723795) (lf 12013723795)) (lf 9002857885867424759956) (lf 136903762043093) (lf 3473695)) (node (lf 837755303000948874) (lf 103366643761306) (lf 1892455) (lf 3211625)) (node (lf 1876141) (lf 127008023060679) (lf 925743) (lf 117657945423896))) (node (node (node (lf 24740957921293) (lf 11677728814) (lf 24740957921293) (lf 24740957921293)) (lf 16174669969) (lf 5973385299) (lf 1121530463204868280)) (node (node (lf 30238650343447) (lf 16241279054) (lf 30238650343447) (lf 30238650343447)) (lf 1107986675685277846) (lf 14967005339) (lf 3522863)) (node (lf 17044242358287) (lf 68723570745373) (lf 1108013067185733798) (lf 3539315)) (node (lf 127005875298439) (lf 13490512009) (lf 1990771) (lf 10469531676)))) (node (node (node (node (lf 89070240874630) (lf 14362001438) (lf 89070240874630) (lf 89070240874630)) (lf 129204361732267) (lf 14832738507) (lf 68727329415253)) (node (node (lf 81605370723237347941498886) (lf 133053121708086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 102816619602099) (lf 48934106587159) (lf 3227907)) (node (node (lf 84628054252200188107210760) (lf 15435874405) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184567) (lf 16980353229) (lf 3178821)) (node (lf 53328528744465) (lf 1581121) (lf 130307900334251) (lf 9663922192))) (node (node (node (lf 11208351879) (lf 12885426211) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 53331750412361) (lf 9298262528114529304756)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (lf 7852171315) (lf 9076798001593970114710) (lf 3277077)) (node (node (lf 32437673631771) (lf 131957099724906) (lf 32437673631771) (lf 32437673631771)) (lf 32439015923739) (lf 133606435250403) (lf 3539287)) (node (lf 1400995) (lf 1876169) (lf 132507057873101) (lf 133050571571216))) (node (node (node (lf 2885902347) (lf 16241279011) (lf 2885902347) (lf 2885902347)) (lf 11745452199) (lf 12470386349580669698066) (lf 1693419988130136120)) (node (node (lf 14161436819) (lf 15435874371) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828630) (lf 136903762043033) (lf 3195173)) (node (lf 51131384569883) (lf 35738222026797) (lf 57731273252903) (lf 3244397)) (node (lf 30239724199943) (lf 126457260597382) (lf 843855) (lf 128653061865496))) (node (node (node (lf 95118293082253) (lf 128654538260526) (lf 95118293082253) (lf 95118293082253)) (lf 12953395345) (lf 7852466261) (lf 1711436585663037500)) (node (node (lf 47830836371475) (lf 14362124374) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558581) (lf 122060556353690) (lf 3359031)) (node (lf 1288046537603203086) (lf 139101174472891) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 3825541159) (lf 15638143177) (lf 1666395641519685682) (lf 10469810204)))) (node (node (node (node (lf 2617319431) (lf 15435874334) (lf 2617319431) (lf 2617319431)) (lf 102816082649227) (lf 15906513101) (lf 139104933028083)) (node (node (lf 79174434898054) (lf 12482797626) (lf 79174434898054) (lf 79174434898054)) (lf 133603213615283) (lf 1540278906820018198) (lf 3350935)) (node (node (lf 101715631349909) (lf 16108003440) (lf 101715631349909) (lf 101715631349909)) (lf 106115288703129) (lf 139103053652125) (lf 3293509)) (node (lf 106113677893785) (lf 175926222979104) (lf 129758144512170) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 1335374) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 53331750395921) (lf 16712130775)) (node (node (lf 5570224147) (lf 12885729344) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 53332287348809) (lf 3522841)) (node (node (lf 10404224881745549475850) (lf 133057014022256) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 1414162721943142426) (lf 827491) (lf 3408225)) (node (lf 10773348927599370633250) (lf 125358554317000) (lf 130307900154029) (lf 10200793112))) (node (node (node (lf 13624254603) (lf 16912449571) (lf 13624254603) (lf 13624254603)) (lf 12953444525) (lf 16309199059) (lf 136905641238745)) (node (node (lf 86321931657363) (lf 16643981379) (lf 86321931657363) (lf 86321931657363)) (lf 101717107957911) (lf 977398781112287384) (lf 3162407)) (node (lf 121506840682651) (lf 68723570860077) (lf 135805324288227) (lf 3285391)) (node (lf 96218610196615) (lf 5973352521) (lf 1974385) (lf 138548666662936))) (node (node (node (lf 17043571204107) (lf 138550143057966) (lf 17043571204107) (lf 17043571204107)) (lf 864786797510852752) (lf 14564368595) (lf 139104664527037)) (node (node (lf 100615582834835) (lf 131955757547606) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023607) (lf 1810525) (lf 3359035)) (node (lf 35736342749213) (lf 139100906021037) (lf 136904835915977) (lf 3506553)) (node (lf 1384615) (lf 1663051) (lf 135806129692851) (lf 131951865233436))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416524425) (lf 1679437) (lf 1108019665061036242)) (node (node (lf 43432789811215) (lf 117659958689846) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 16443449557) (lf 139104597278908)) (node (node (lf 118209782145171) (lf 1876064) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023593) (lf 68725987057693) (lf 3375425)) (node (lf 35736342749201) (lf 139101174472877) (lf 8855486620552901755048) (lf 3391869))) (node (node (node (lf 2617434119) (lf 16912449566) (lf 2617434119) (lf 2617434119)) (lf 8633913991695816810658) (lf 5436465223) (lf 134706483601589)) (node (node (lf 10035389081661512728588) (lf 15369453626) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 133603213598867) (lf 135804250415303) (lf 3383707)) (node (node (lf 7969822190145161576596) (lf 16912449637) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184537) (lf 1585320401323098192) (lf 3162451)) (node (lf 105563922071696) (lf 581699) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 110511187435657) (lf 1876003) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 132505178546321) (lf 16577781975)) (node (node (lf 10403094675) (lf 133053792796736) (lf 10403094675) (lf 10403094675)) (lf 12685058197) (lf 66526963769429) (lf 3359007)) (node (node (lf 12550643867) (lf 138555109113976) (lf 12550643867) (lf 12550643867)) (lf 846779546229620890) (lf 1908965) (lf 3162467)) (node (lf 1482921) (lf 56630687948871) (lf 925803) (lf 105563317338136))) (node (node (node (lf 13624369291) (lf 11677491246) (lf 13624369291) (lf 13624369291)) (lf 16174669993) (lf 16309182611) (lf 1121531563521802424)) (node (node (lf 954862087519248530) (lf 15435874382) (lf 954862087519248530) (lf 954862087519248530)) (lf 135801968418983) (lf 14832787611) (lf 3326251)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 1108013067185963174) (lf 3391859)) (node (lf 100617059360903) (lf 14027399367) (lf 16175177961) (lf 100066027552796)))) (node (node (node (node (lf 1204363) (lf 12885426206) (lf 1204363) (lf 1204363)) (lf 32438747504683) (lf 7315628109) (lf 1108019114164240562)) (node (node (lf 25840603750407) (lf 126456051843126) (lf 25840603750407) (lf 25840603750407)) (lf 92484965266054652776169490) (lf 16443416725) (lf 3162371)) (node (node (lf 1253401) (lf 16241279072) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 12839492372788570325020) (lf 3506497)) (node (lf 35736342732817) (lf 7084401006900703232156) (lf 7315742819) (lf 3383707))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (lf 3020251149) (lf 12322785372643846045710) (lf 139104664330421)) (node (node (lf 14027071633) (lf 133053390143546) (lf 14027071633) (lf 14027071633)) (lf 8929061900174174208146) (lf 8191327264458147414166) (lf 3244303)) (node (node (lf 1269787) (lf 133056342933606) (lf 1269787) (lf 1269787)) (lf 9150418326558640242840) (lf 1859683) (lf 3408215)) (node (lf 417827) (lf 11953940565911115726914) (lf 68726792233005) (lf 126453501706256))) (node (node (node (lf 1006739467) (lf 15704809578) (lf 1006739467) (lf 1006739467)) (lf 3154468879) (lf 1728595) (lf 2039929)) (node (node (lf 14161207443) (lf 14362001475) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 119311441764505) (lf 3490079)) (node (lf 1286173) (lf 102816283967642) (lf 7047274595) (lf 3228009)) (node (lf 1876149) (lf 127007083520135) (lf 876647) (lf 10201333784))) (node (node (node (lf 9887797121270329483274) (lf 11677769774) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12953428113) (lf 6241820755) (lf 2072701)) (node (node (lf 47830836387863) (lf 16643981390) (lf 47830836387863) (lf 47830836387863)) (lf 1107986675685179542) (lf 14966939803) (lf 3277107)) (node (lf 1288047087694594070) (lf 106115557187765) (lf 1108012517094375590) (lf 3309941)) (node (lf 6715398561535624495238) (lf 14564335817) (lf 64329148424243) (lf 10469621788)))) (node (node (node (node (lf 1105927) (lf 786462) (lf 1105927) (lf 1105927)) (lf 102815948431499) (lf 15906480331) (lf 68727597867093)) (node (node (lf 96216999387275) (lf 136351656640566) (lf 96216999387275) (lf 96216999387275)) (lf 100617462112403) (lf 1540279456911474758) (lf 3260675)) (node (node (lf 88520954929301) (lf 15436914790) (lf 88520954929301) (lf 88520954929301)) (lf 101717107875993) (lf 14832738461) (lf 3195205)) (node (lf 53330676293657) (lf 175926223011896) (lf 130307900137643) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (lf 1417387) (lf 62128917192783) (lf 9298276040562678857908)) (node (node (lf 1812111379) (lf 12885540928) (lf 1812111379) (lf 1812111379)) (lf 4094107701) (lf 1777753) (lf 3326229)) (node (node (lf 32437539397651) (lf 133056611369066) (lf 32437539397651) (lf 32437539397651)) (lf 1414163272303001642) (lf 1053968771944571042) (lf 3244381)) (node (lf 1466531) (lf 1745101) (lf 132507057873069) (lf 136349106503696))) (node (node (node (lf 9597722763) (lf 16241680498) (lf 9597722763) (lf 9597722763)) (lf 11745452175) (lf 12470512450370236071954) (lf 1693419987324829752)) (node (node (lf 1220629) (lf 15704342595) (lf 1220629) (lf 1220629)) (lf 1396146674501730326) (lf 136903762026649) (lf 3227941)) (node (lf 51131384569869) (lf 35738222026781) (lf 6913024071) (lf 3309933)) (node (lf 56628540203047) (lf 1646665) (lf 843823) (lf 131951596797976))) (node (node (node (lf 112710479126669) (lf 131953073193006) (lf 112710479126669) (lf 112710479126669)) (lf 16174817449) (lf 7852499029) (lf 1711436585662906428)) (node (node (lf 30238650327047) (lf 15369683030) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136309) (lf 122060556288154) (lf 3424567)) (node (lf 1318945) (lf 103916399665309) (lf 136905372803303) (lf 3408249)) (node (lf 7046766631) (lf 14564270217) (lf 1666395090623021106) (lf 15369207836)))) (node (node (node (node (lf 4764803079) (lf 15704342558) (lf 4764803079) (lf 4764803079)) (lf 129205167055019) (lf 15906611405) (lf 136905641320661)) (node (node (lf 95667176464522) (lf 12482887738) (lf 95667176464522) (lf 95667176464522)) (lf 133602810945683) (lf 122610110882003) (lf 3449251)) (node (node (lf 119307817394325) (lf 16241279077) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184565) (lf 1135028616360984732) (lf 3342661)) (node (lf 106113677893777) (lf 12953559225) (lf 1062978719843958954) (lf 102264245534736))) (node (node (node (lf 13745036271623) (lf 14362001443) (lf 13745036271623) (lf 13745036271623)) (lf 1548461) (lf 62128917192777) (lf 16712130743)) (node (node (lf 3422773267) (lf 15369502784) (lf 3422773267) (lf 3422773267)) (lf 12148170901) (lf 66526963769431) (lf 3244315)) (node (node (lf 102814874558611) (lf 136355548954736) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648939) (lf 860261) (lf 3440993)) (node (lf 1384611) (lf 1630279) (lf 139104396091597) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 16912769148) (lf 10403045515) (lf 10403045515)) (lf 11745468561) (lf 14295916691) (lf 136905641107641)) (node (node (lf 99516339658901) (lf 14362001486) (lf 99516339658901) (lf 99516339658901)) (lf 135802102669491) (lf 14967087315) (lf 3211559)) (node (lf 121508719763613) (lf 68723570860061) (lf 128108608643271) (lf 3309935)) (node (lf 127005338443943) (lf 7047094345) (lf 7584194665) (lf 10469228572))) (node (node (node (lf 43431850270731) (lf 102266795671606) (lf 43431850270731) (lf 43431850270731)) (lf 1080959579624636560) (lf 14832804051) (lf 139104664395965)) (node (node (lf 118207768879251) (lf 133055269191766) (lf 118207768879251) (lf 118207768879251)) (lf 31339772715033) (lf 68725987057749) (lf 3391803)) (node (lf 53328528793629) (lf 139100906021021) (lf 136904835915945) (lf 3539321)) (node (lf 12416524455) (lf 15772262603) (lf 134706483716275) (lf 133051376877596))))) (node (node (node (node (node (lf 1138823) (lf 11677319198) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 6241787981) (lf 1108019665061036210)) (node (node (lf 43433863553039) (lf 12214599734) (lf 43433863553039) (lf 43433863553039)) (lf 63225878470707) (lf 14564368533) (lf 139104060407996)) (node (node (lf 118209782145159) (lf 15435874400) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023577) (lf 68725718556701) (lf 3408193)) (node (lf 53328528793617) (lf 139101174472861) (lf 9150634525732254580904) (lf 3416479))) (node (node (node (lf 4764917767) (lf 11677319203) (lf 4764917767) (lf 4764917767)) (lf 8633859947400709554314) (lf 44535523106831) (lf 139104933028053)) (node (node (lf 10035389081661512728584) (lf 126456320278586) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 6863008549520194945170) (lf 119311441649815) (lf 3178765)) (node (node (lf 7969822186296669536392) (lf 16913309820) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 1585320401323098144) (lf 3277139)) (node (lf 105563922038928) (lf 680003) (lf 68727060930667) (lf 9664462864))) (node (node (node (lf 110512261243017) (lf 1876131) (lf 110512261243017) (lf 110512261243017)) (lf 15906218125) (lf 114912656949392) (lf 16577781943)) (node (node (lf 12013707411) (lf 136352327729216) (lf 12013707411) (lf 12013707411)) (lf 16443220149) (lf 66526963769417) (lf 3408159)) (node (lf 12550627475) (lf 103366643826858) (lf 1941733) (lf 3309923)) (node (lf 1876137) (lf 47834057990151) (lf 925799) (lf 10201096216))) (node (node (node (lf 13624500363) (lf 11677581358) (lf 13624500363) (lf 13624500363)) (lf 12953444497) (lf 1089988771796639890) (lf 9187586568371679461560)) (node (node (lf 1237015) (lf 15704342606) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 14832722075) (lf 3359023)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 1044962122311188646) (lf 3424627)) (node (lf 127005875364007) (lf 14564270279) (lf 16175177937) (lf 102265050841116)))) (node (node (node (node (lf 1335435) (lf 548894) (lf 1335435) (lf 1335435)) (lf 90068884478223274941366282) (lf 6241755149) (lf 2007157)) (node (node (lf 43432789794823) (lf 128655075131446) (lf 43432789794823) (lf 43432789794823)) (lf 92487031301390908245950482) (lf 9003002018649834406036) (lf 3187075)) (node (node (lf 84628054144109948558278664) (lf 16643981408) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115288719529) (lf 16980353237) (lf 3522881)) (node (lf 53328528777233) (lf 9298023808194401697964) (lf 7181459499) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 12482723875) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 1712209) (lf 9298276040563618513076)) (node (node (lf 7674566190327676371080) (lf 136351925076026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482805) (lf 9076798002144061571222) (lf 3457297)) (node (node (lf 17044376608787) (lf 136354877866086) (lf 17044376608787) (lf 17044376608787)) (lf 9150449853405299277976) (lf 63229100089443) (lf 3424599)) (node (lf 811043) (lf 1679561) (lf 110016382146554406048989228) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 16107044899) (lf 1812062219) (lf 1812062219)) (lf 3154436111) (lf 63227757764691) (lf 1693419988130267224)) (node (node (lf 12013756563) (lf 786499) (lf 12013756563) (lf 12013756563)) (lf 31339772796951) (lf 136903762043081) (lf 3522847)) (node (lf 51129237069845) (lf 1548349) (lf 7047274567) (lf 3309929)) (node (lf 1026919682631073954) (lf 127008023044231) (lf 876623) (lf 15369175064))) (node (node (node (lf 9887797121271134789642) (lf 15369355310) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 16174817453) (lf 7852433491) (lf 68727329235005)) (node (node (lf 47832447000599) (lf 16912449614) (lf 47832447000599) (lf 47832447000599)) (lf 1107986125593821334) (lf 14161633435) (lf 3309875)) (node (lf 1288047087694594062) (lf 106115557187757) (lf 1908841) (lf 3342709)) (node (lf 8486322024707362447522) (lf 15638077641) (lf 1666395641519816786) (lf 117658213859356)))) (node (node (node (node (lf 1006706695) (lf 827422) (lf 1006706695) (lf 1006706695)) (lf 129205167038635) (lf 13758980237) (lf 68727597867061)) (node (node (lf 96216999387271) (lf 138550679928886) (lf 96216999387271) (lf 96216999387271)) (lf 133602945179827) (lf 1540279456911474710) (lf 3293443)) (node (node (lf 101715631349911) (lf 15705350250) (lf 101715631349911) (lf 101715631349911)) (lf 136901614297257) (lf 16980353181) (lf 3227973)) (node (lf 53330676293649) (lf 1441187618913452064) (lf 129207851638955) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 53331750412305) (lf 16712130803)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (lf 7852171285) (lf 53332287348821) (lf 3424537)) (node (node (lf 32437673615379) (lf 136355146301546) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272303001626) (lf 1089997568963535010) (lf 3318163)) (node (lf 1859747) (lf 1876173) (lf 139104127639757) (lf 138548129792016))) (node (node (node (lf 10403029131) (lf 16643981347) (lf 10403029131) (lf 10403029131)) (lf 11745419407) (lf 14430150867) (lf 136905775554777)) (node (node (lf 10182981059645284720658) (lf 16107044931) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1396146124410372118) (lf 136903761928345) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 68723839311931) (lf 6913024039) (lf 3342701)) (node (lf 88859811084653856798556166) (lf 5436416071) (lf 647215) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 133052584837166) (lf 918828891648401546) (lf 918828891648401546)) (lf 16174620817) (lf 6241820693) (lf 1711436585126035516)) (node (node (lf 47830836371463) (lf 126458199326806) (lf 47830836371463) (lf 47830836371463)) (lf 35737953558569) (lf 120960373571738) (lf 3506487)) (node (lf 18144022470681) (lf 139100906021045) (lf 132506789404873) (lf 3424633)) (node (lf 3825541129) (lf 15638012041) (lf 135806129692899) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 16107044894) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 14832738445) (lf 136905641320629)) (node (node (lf 95667176464518) (lf 117660227125306) (lf 95667176464518) (lf 95667176464518)) (lf 102816619585683) (lf 119311441748167) (lf 3482023)) (node (node (lf 119309428072601) (lf 16242221170) (lf 119309428072601) (lf 119309428072601)) (lf 136901614280857) (lf 1827031) (lf 3162439)) (node (lf 106113677861009) (lf 12953559201) (lf 129758144315562) (lf 105562780467216))) (node (node (node (lf 84122371432583) (lf 14362632278) (lf 84122371432583) (lf 84122371432583)) (lf 1417357) (lf 53331750363153) (lf 16577880295)) (node (node (lf 5570256915) (lf 126456722931776) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 53332287348761) (lf 3326235)) (node (node (lf 10537361555) (lf 138554572243056) (lf 10537361555) (lf 10537361555)) (lf 103916399648923) (lf 893029) (lf 3490145)) (node (lf 1417379) (lf 47834058006599) (lf 139104396091565) (lf 95667712540696))) (node (node (node (lf 11476787339) (lf 100067235512366) (lf 11476787339) (lf 11476787339)) (lf 16174669997) (lf 16309215443) (lf 136904835801273)) (node (node (lf 117108525703317) (lf 786510) (lf 117108525703317) (lf 117108525703317)) (lf 101717107859607) (lf 14967087307) (lf 3309863)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 128108608643239) (lf 3457393)) (node (lf 100616656707719) (lf 5436416009) (lf 7584194641) (lf 10469269532))) (node (node (node (lf 17043571204103) (lf 105565330604086) (lf 17043571204103) (lf 17043571204103)) (lf 1080969475363537040) (lf 16443416787) (lf 139104127525053)) (node (node (lf 100615582834823) (lf 136353804124246) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136297) (lf 53332555767837) (lf 3506491)) (node (lf 18144022437905) (lf 106115557138589) (lf 136905372803273) (lf 3187075)) (node (lf 15637749927) (lf 129206375243915) (lf 134706483585203) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251e2e385c911c9 0x21c24a4c3ed0775 0x21d24a5c92b0b96 0x252e4a585c70baa) (w 0x1c14362c78d0d89 0x1f424a7c16d129b 0x25341cc49518992 0x1c3e351870e92a7)) (q (w 0x254448349558736 0x1a843864951925e 0xd224abc6cd0736 0x1de43bb4959825a) (w 0x19444aec70912b7 0x158a4b0c39b12bf 0x13441dd49638a66 0x1b9e3c686e689a3))) (q (q (w 0x1ddc4b2c7790e79 0x194c4b3c52b0eef 0x25ae0c4852a92d3 0x5c44b6c6c50e71) (w 0x25c63c6877292df 0x1bea4b9c78d0e71 0x25c437946fb8f1a 0x25d617882ea92e3)) (q (w 0x194a4bbc4111291 0x1a8c36749798eee 0x25ee10e82588d9f 0x25f607f81e505d9) (w 0x1fea4bfc12d0695 0x874405498186aa 0x4042584983900e 0x17142e6892a930b)))) (q (q (q (w 0x6240c287a6930f 0x6d415280129313 0x263617d82d09317 0x18d24c7c3570729) (w 0xd3c4ac49918586 0x60c075817092b3 0x265615c82a69327 0xcd44cbc6fb0e09)) (q (w 0x26660c48357072e 0x17a24cdc6c902e1 0x1dc438b499d8b62 0x142e28583ad0e6a) (w 0x15d44cfc1e70ac9 0x268e30d86089343 0x26961cc894d02e1 0x1cea4d3c31b039d))) (q (q (w 0x19824d4c7850f0e 0x191434549ab8afe 0x26be41f8012935b 0x1cfa4d8c6a50f05) (w 0x26ce386873f8e82 0x1a7437a49b58a52 0x1bd64b685288d3b 0x26de3c287870e0d)) (q (w 0x26e609f81430025 0x1b1c37ec7870df9 0x51441889b89377 0x26f64da83989373) (w 0x4a4dfc85d0025 0x210c0094835906a 0x20c641880129087 0xeb44e0c69b0e39))))) (q (q (q (q (w 0xc844d349c38db2 0x133626684d0934f 0x134622f86410955 0x4a4e2c9b30731) (w 0x1e343794847908e 0x27264ae8652938f 0xb544e5c9c70e09 0x273e32482ea939b)) (q (w 0x1bda4e8c285066d 0x1b3416a89d38d42 0x151c2a4868093ab 0x27663bc872e93af) (w 0x277624c89db8d92 0x1dcc395c78d0e55 0x278634e86c893bf 0x4a085c0c90215))) (q (q (w 0x1a8c375482d905a 0x221417d88fe8dd7 0x79c17749e3916e 0x279e28983ba93cb) (w 0x221c44284bd1129 0x27ae395873893d3 0x4aa3c2c7870f09 0x1a8436649ed864a)) (q (w 0x1b360ff81ce8d43 0x221c45c82fb121d 0xdb413081ce93df 0x227c47a883f10d2) (w 0x96c0e749f1847a 0x249c42e887b13e7 0x27d4130887a93eb 0x23d441f81ce93eb)))) (q (q (q (w 0x27de38983ac907f 0x27e60d981b5068d 0x27ee2a385490d05 0x73a4d3c9f9134e) (w 0x204242ec92710ba 0x22d24fcc81f0b92 0x1b624fec8c30b92 0x1a2a34dc1bb0d36)) (q (w 0x17412c46d98c86 0x280630d866493ff 0x27ca501c1490695 0x8d41a349f384c2) (w 0x187c3664a0586de 0x6c433286690a92 0x281e2a486068d9b 0xd1a504c3730691))) (q (q (w 0x210a505c34900c6 0x12ba506c86b0436 0x6d41774a0f88c2 0x8742cf4a118362) (w 0x285606780129427 0x166a50bc61b0c0d 0x1e343914a198a66 0x24c42ba893e8e47)) (q (w 0x21ec134893e9437 0x18dc30d8660943b 0x23ec2ba88f6943f 0x21c42ba88749443) (w 0x6c40da82e89447 0x289e15d82e8944b 0x21a4514c9dd02e1 0x289c4f94a2b900e)))))) (q (q (q (q (q (w 0x20724f9ca2503ce 0x15aa512c81f0b8a 0x79c12c4a2783ce 0x206c2e98810945b) (w 0x20442e7881c945f 0xd5c1aa88009463 0x229c1aa87f69467 0x1f8c1b3887a946b)) (q (w 0x28e62eb88b4946f 0x255c0b84a3b90c6 0x28bc2ba89f8947b 0x86c4ff834a947f) (w 0x2906414801293ff 0x28463248a110025 0x290e46e85d311ed 0x39241dc83b0025))) (q (q (w 0x15243024a45857a 0x6c40f84a478a86 0x17342e3893283e3 0x206c09987f69493) (w 0x15243314a4b914e 0xa7c1754a4d8a8a 0x1a7c3af4a4f81f6 0x24cc2e888748d3f)) (q (w 0x172c2e288728ebf 0x12f443c475f8ebe 0x17444844a5190d2 0x9142cf4a5390d6) (w 0x1de43b34a55846e 0x295e0a281a08ecf 0x9ea3c6c78d0ec5 0x26dc1cb4a598402)))) (q (q (q (w 0x297622b83ba94b7 0x24b24d8c9b10ec5 0x23f252fc6450c82 0x297e52f88f70c7e) (w 0x298615c82c10691 0xcda531c7850ee9 0x299e1cb8a65932e 0x1b44534c77f0d19)) (q (w 0x1942535c1bb000a 0x13243294a6d8ade 0x29c6308882294df 0x1d92539c34f0691) (w 0x1e343b947658f0e 0x1a943b185f094eb 0x1223b1c705050a 0x191447f4a7787ea))) (q (q (w 0x18ec47b4a79925e 0x209253cca790c72 0x1a340024a7194e2 0x1bcc169468d8d1e) (w 0x18442f9468f8d4a 0xb544b886548d4b 0x8a611a822892e3 0x29ee17c82fb0fb1)) (q (w 0x7ba53ec9970671 0xbec43141ef8362 0x1a8c3804a7f90be 0x1c061808a6e8d47) (w 0x29be0db85430a6d 0x2a0619b86fb0f05 0x168a541c5050ce1 0x19d2542c06300ca))))) (q (q (q (q (w 0x1842d14a819502 0xbec1cd4a8780be 0x2a2e2d8859a9513 0x2032546c5b10d01) (w 0x18dc29b4a8f85f6 0x191c29b4a918c72 0x143c4f345378c86 0x12b2549c4f113cf)) (q (w 0x13ca54ac4cd01fa 0xb1c3404a97828e 0xa1c19b4a998d0e 0x2a7623f84669537) (w 0x17a254fc5770bd1 0x12243434aa18b4a 0x1c963bf87249547 0xeb42298aa58e26))) (q (q (w 0x2aa630888ee954f 0x1a12555c56f0ca9 0xc044634aad86e6 0x2ac622f84f8955f) (w 0x12ca559c35d0fd1 0xeea55ac0370076 0x7241414ab78906 0x17a410185869573)) (q (w 0x2aee20a84028b0f 0x18ca55ec0650805 0x2afe33086690586 0x9fa560c4c30ca5) (w 0x4a13fc2810386 0x29a438942818f7a 0x18d2389c3ad000a 0x4a3dec67d058e)))) (q (q (q (w 0x80419641bd837a 0x152455f432d8746 0xa841774a698cc2 0x2b16150834c9587) (w 0x6ea563c36f0695 0xd3c34349c39386 0x2b2e24286809593 0x2b3633e82c70721)) (q (w 0xf4229ac5430a69 0x27142934acf87ce 0x2b4e220852a95a3 0x2b5622f8641095d) (w 0x18124c2c4cd1309 0x116c2798ad78912 0x280631b8a0095b3 0x2b6e33082070cc9))) (q (q (w 0x2b7625983e7095d 0x13ca56fc96d0a4d 0x5b2570c4f90826 0xa843064ae381da) (w 0x2b9e14a82ea95cb 0x61419b89bb02dd 0x26ec19c4ae986ae 0x2bb60998ae315d7)) (q (w 0x2af62798abd09e1 0x2bbe16989e102e1 0x18c2578c367072d 0xe5a579c2bf0bfe) (w 0x27ac29549c99392 0x66c1d14af58932 0x2be631c866295ef 0xd1a57dc3070735))))))) (q (q (q (q (q (q (w 0x14aa57ec2bf058e 0x2c060b78aff92da 0x5b2581c085086e 0x12fc4ee4b058266) (w 0x181a583cae301da 0x16d42c44b098542 0x2c2e312861d039e 0x14cc586c4010b45)) (q (w 0x88431282a6961f 0x14cc58786050c1a 0x2c4600686891052 0xb4a4e9c9d30e61) (w 0x2c4e0b689e193c2 0x1cbe39789650a4d 0x259624b89db02e1 0x5b258acaff02d9))) (q (q (w 0x2c5e07c89dd93ba 0x2c6643885d310cd 0x1c40344b119622 0x1c61108ac480d3) (w 0x78458dc5790ac9 0x18840e785c3163b 0x2c3c30282190c4a 0xed443788290a66)) (q (w 0x10cc2954b0f8d12 0x2c860fd81f0963f 0x2c3e5888b0f1631 0x88a588c55905ad) (w 0x18342d1898b0476 0x14cc58c4b238d12 0x2c3e4148b0f1646 0x2c2a591c5d310e1)))) (q (q (q (w 0xf442b1856d03fe 0x16443028b190a3e 0x1a244378829161e 0x77c18a82ec961f) (w 0x2c961b88af683bf 0x2c6a38ec71d0759 0x78e0e785c303c6 0x2c2c2b1803b0ac9)) (q (w 0x189431081e30386 0x2c2e1da85330c0a 0x20a43448b0f1632 0x25cc3794b0f90de) (w 0x19da379c2d30a4e 0x1e40b84973936e 0x1cc63a08730936f 0x88a58dc2211315))) (q (q (w 0x12aa593c2a7001a 0x1c3c5784b2987a6 0x1c4437c4b2b8e86 0x12ac01c84ae8df3) (w 0x2cae5958526965b 0x2852397c72f0931 0x122456c84f100ca 0x18fc58586050c1a)) (q (w 0x21bc4148b190a66 0x12d43344a15961e 0x2c3e5968b289617 0xba4175803703e1) (w 0xeec2d9894a83e3 0x2c9a594c86f142a 0x159401d81e11636 0x73c31a857d0ac6))))) (q (q (q (q (w 0x181430685a3057e 0x16ec59485330c7e 0x28541dd84150b6e 0x5b250ac86f1052) (w 0x116c1dd4b2781f2 0x2cbe10082ec9653 0x2cc643182790f31 0x125a599c189030e)) (q (w 0x2ca259ac73d13b2 0xe41774b298b66 0x7f43344b378ada 0x159259cc57d0aca) (w 0x181a59dc57d03c2 0xeb259ec61f052e 0x172443347178e2e 0xec1e84b3f90ea))) (q (q (w 0x2d0e2b18b418aca 0x2cfa5a2c5750cc1 0x285650a886f1652 0x1a02594c63f1295) (w 0x2d264f38b478c36 0x18225a5c1ff0b09 0x19c25a6c61f052e 0x27ac2924b4f8c1e)) (q (w 0x1c6c1d64b518932 0x183415f86348e37 0x27043704b538c0a 0x1ddc32746e1875a) (w 0x13ec30785251383 0x1efa5aac6870d06 0x12d426484af01fa 0x2a9655283ac96af)))) (q (q (q (w 0x2c3a5acc14909f1 0x3b44034b5b8996 0x2d7e07c82d296bb 0xd225b0c50f0d01) (w 0x10642784b6386e2 0x29442b7864e96cb 0x1a2a5b3c8791686 0x8d40e74b698c7e)) (q (w 0x2da428f8b430af2 0x2cfc41482bf10de 0x286431f860d0c0a 0x20a658c8a150a66) (w 0x17a258cc3fd0775 0x2140b74b3f8aea 0xbac01b82e896d7 0x2dbe189866496db))) (q (q (w 0x14d2522c0c71489 0x6d41564535836e 0x7b60d881ec855b 0x18ca318c5490c61) (w 0x6dc29c46338a92 0xaae0da82aa8a73 0x892111c1b30445 0x6cc11342258366)) (q (w 0x18be2a4862e844f 0xa9a154c1b50551 0x15244c842a7836a 0x18d62a486349323) (w 0x16122e0c5470b81 0x15142c445858a8a 0x170e2a385c28b13 0x289a4cac1b51329)))))) (q (q (q (q (q (w 0x147c5584a278c8e 0x2a460db8a909563 0x14da114c1b30451 0x190c5724537836e) (w 0x2bce2a48af295cb 0x2d123dec4890f79 0x190c5614b458c72 0x83e0d5820e9587)) (q (w 0x18622b9c53d0ae5 0x6b414846198a82 0xa3e0d6828e8523 0x16ba146c1ad0519) (w 0xe9c22a45af8a7e 0x114e1d3845288ab 0xf220ebc1a903ad 0x6bc29843c9874a))) (q (q (w 0x77e07f81de8a63 0x1b3259dc63d1675 0x18e459c46cd8c6e 0x27ce1ce89f29673) (w 0x120f1c00b03c5 0x1a6400246978d2e 0x1a4634880048d33 0x12349c6930009)) (q (w 0x1b440dd40058d2a 0x1b4636981ba8d2b 0x6ea369c6d50375 0x1c541d641bb8dae) (w 0xeb638c83ac8dab 0x176236bc75d0bb1 0x1e1c36045d98eb2 0x1ade3bc86b68d83)))) (q (q (q (w 0x1ae2357c7610d5d 0x1d0436146b98e82 0x1ac638886b08d87 0x1d1235dc7110d75) (w 0x1dfc38f47118efe 0x1b6e3bf86da8e2b 0x1a422ecc77f0bb1 0x1e0436846918f02)) (q (w 0x1b563c086d48da3 0x1a4a38cc7710e99 0x1dc436946938ee2 0x1c5e3b887168da7) (w 0xeb2002c75b0009 0x1cdc34b43ad8eb6 0x1c6e39b871a8d2f 0x1afa35ac7030d69))) (q (q (w 0x1c0c37246bf8e06 0x1bc638186f08dcb 0x4a34cc7030d31 0x70400941b18362) (w 0x6de0db80128383 0x4a0d9c1b30025 0x6fc00941b5836a 0x1c0e41b8012837f)) (q (w 0x4a38fc8050025 0x215400947379096 0x1d1642880128e83 0x4a3a6c7e10025) (w 0x2134009475990b2 0x4e3cb80128eb7 0x73a005c00b039d 0x440e7400f801e))))) (q (q (q (q (w 0x14ec1d485308023 0x14c62a18538839f 0x1ef229cc47f15e5 0xdcc4d3475d8a92) (w 0x1dc632389f28ec3 0x2c0a3bcc17715d9 0x60c583477f830e 0x78e2a381e28f03)) (q (w 0x1e1e26084b90e35 0x6d23cbc6fd066d 0xe5a3dec00f0016 0x18c11347e186aa) (w 0x20de3878398900b 0x2b5a3cbc7970d8d 0x11fc306484b88fa 0x3cc34c484d8c0e))) (q (q (w 0xe62428c17101ee 0x90452c485592e6 0x269e4ae865490b3 0x17a42b789f38736) (w 0x440058a4094b3 0x157c1744ad7801e 0xa144ba4aed8cc6 0x17a42d2885492eb)) (q (w 0xdcc34348558aea 0x2c0e307860495e7 0x2b5a583c3cf0965 0x2dc6437831d0646) (w 0x2dce2d1823b0b85 0x25925bac0ef092d 0x2dde26180ed02fe 0x1d525bcc6470d15)))) (q (q (q (w 0x15ca5bdc5af0e36 0x29025bec6d10e96 0x13c427980c900ca 0x115c5bfc4af165a) (w 0x2bee3828afa9703 0x4045204b838d8a 0x16a44e14a95952a 0x1e1433945a98b56)) (q (w 0x216642c85e88b57 0x1a025c2c12d02d9 0x4b45934b878c4e 0x2e2e2ba8b429713) (w 0x18c25c6c2c70d0d 0xa141a44b8f858e 0x38a5c9c12d1723 0x38e0b48165018a))) (q (q (w 0x1a1a5cac0350965 0x2b5a5c7c681171e 0x6445684ad790de 0x2e660fc8572972f) (w 0xeea5cdc27515ad 0x1a1c28cc5190a36 0x6243f18863070e 0x1a621c3c86f02fa)) (q (w 0x120c565451b817e 0x2e761388ad69597 0x6541cb4b9f84ee 0x19d411985ae9743) (w 0x15dc2b145af8ce2 0x2e961e586451747 0x193c338856f1541 0x2e9e15f83489543)))))))) (q (q (q (q (q (q (q (w 0x17c25d4cb33100d 0x40c0f64bab8a5a 0x6540c98b30975b 0x15cc1d585ae975f) (w 0xad434d87510eae 0x193c329823303f2 0x1e144ad86710cea 0xeae292873b0e7a)) (q (w 0x17a23abc5331749 0x218a5d8c3e907ca 0x14cc5a94bb38736 0x14cc2cc4bb58c7e) (w 0x188422c8604976f 0xf2c2b54bb98c82 0x2ef631186069777 0x1efa5dfc1e105d9))) (q (q (w 0x111a5aecaf716ba 0xec41da85e9173e 0xb1c327856f171e 0x21e434386810c1e) (w 0xd8c18281ba973f 0x2b5c1cc839b055e 0x21b413c827710c6 0x2ec22a4bc1904e)) (q (w 0x2cc205dc4950932 0x258a598c191031e 0x2f0e31f8a150aee 0xeec2bc8bb112c5) (w 0xb1c31083fd15ae 0x1a0450c8bb7046e 0x18fc43785b10d0e 0x14ac2148850978b)))) (q (q (q (w 0x1b3c39e88071666 0x290439989d90096 0x1c742268465092a 0xf541de83cd16a6) (w 0x21bc50a8bc30762 0x21a4413886510da 0x2f14299863f14a2 0x2ea5e3c5cf10e6)) (q (w 0x2f262128433154a 0x21bc1dd845b1051 0x11941e68a409797 0xec42bb8b5312c6) (w 0x2edc03383fd1796 0x21ec2808bc71432 0x21bc31f8533178a 0x2f1e2e7887309f6))) (q (q (w 0x148c3cc82711781 0x2cc42954bc1886e 0x1c6c39a850d1782 0x2cc6432886d0e2e) (w 0x494102823d15ad 0xefc24c80e70246 0x14ac0ba8baf0f7e 0xe1c40341238866)) (q (w 0x48c59884070a56 0x1dec387872b0e7e 0x12341d8877d0ee6 0x2e3c5cf82c7090a) (w 0x21ec2d886870d02 0x294443484fb10f2 0x193c5cc86528247 0xe6c167828c840b))))) (q (q (q (q (w 0xac413c886306ae 0x125424c8451051b 0x109421b85230f32 0x2cc65d4852a8563) (w 0x1cfc2f886730562 0x1c3c395878d0f0a 0x1df43b987750ef6 0x1d1c37781cf040a)) (q (w 0x21b436a871b0e96 0x184428085db10ca 0x13da158c5cf0b4a 0x2d9c0a28b998b22) (w 0x29fc1ab864710c2 0xd3c1788b5d10c6 0x1e144ad86730ca6 0x21a443c873b0e7a))) (q (q (w 0x294459885a514a2 0x21a424a8499089a 0x1cf45984baf94a2 0x10cc1df8baf13b2) (w 0x21a427d82b107aa 0x21e443b861114a2 0x2f1c09185050fc6 0x174c43885cf10e6)) (q (w 0xe6414685f08563 0x1df43b9870f0f1a 0x9e432781cf10c6 0x15bc22887470dde) (w 0x125424c871b0f32 0x10cc21b85230bd2 0x2194436842f084a 0xa3630885010b9e)))) (q (q (q (w 0x8143bd873f1661 0x219443686d50e96 0x2eaa291c6110bb6 0x191c1758b67050a) (w 0x21a41a78b5d14fe 0x294432982f101ce 0x2b5a377c8790c22 0x9d41378b5d06fe)) (q (w 0xbc4377839910c6 0x1c3c3c6895b0ca6 0x14ac3a187390e7a 0x21e43088a5110d2) (w 0xf541df84991752 0x2944434828d0a46 0x1f8c43c88770a02 0x21cc5e381230a0a))) (q (q (w 0xac42e988710b9e 0x1b543a58204851b 0x17a42178b308a47 0x1cf43b9864f0ade) (w 0xac414689d90e56 0x2f1c43b81230c22 0x174c4388a5110f2 0x2e3a091c5cf10e6)) (q (w 0x13f443d85b1178a 0x173c439812308d2 0x48e27d85d310e2 0xa3638b87350a19) (w 0xb3c42f864705d5 0xbc407385f3050a 0xb3e2e488748563 0x30422941238246)))))) (q (q (q (q (q (w 0x20a2060c5f10bde 0x1662286c45f0eae 0x1a2a377c5b307fa 0x1d2e32287358a3e) (w 0x2e0253fc5d310e2 0x16c45468b8f090a 0x29fc0914b318a3e 0x2c1e0838b068247)) (q (w 0x147c22f864116fd 0x1dd43c285ae96bb 0x184438b85230ea6 0x81438c87528eeb) (w 0x1cac3c287730b5e 0x1dd422784950e5a 0x174c21284330862 0x18441d586110b9e))) (q (q (w 0x2e721d5c5cf0ba6 0x10dc4ce87990af2 0x1dec39f8525085e 0x2a345cf8b8f0c5a) (w 0x21cc1d5887b0b62 0x21b42e985cf10e2 0x21d443c882710ca 0x48c2e488690bd6)) (q (w 0x218c1c08b9a8e33 0x1d4e1a7823d15a2 0x1a62158c2b1092d 0x1144052808100fa) (w 0x1d4434d82b100d6 0x194c10282af03f2 0x2d54341860f0c62 0x1cac3c6895b0ea6)))) (q (q (q (w 0x1ce439e818f0d62 0x111429287990e86 0x15dc3f1899d085e 0x143c4f3851707aa) (w 0x21c4439887b0b62 0x21bc2e985cf0756 0x21e4413886510da 0x48c2e4887510d2)) (q (w 0x2f22035c7190bd6 0x10cc2e9852313be 0x1a6c3a842b18862 0x81411982b503f2) (w 0x19c433a864f0ca6 0x1cb439587850ee6 0x11a45da844d092a 0x10cc21285d30562))) (q (q (w 0x1cf45d485268563 0xac430a8bc913b2 0x2194436886f0862 0x21ec4348879104e) (w 0x21d42e78873178a 0x1ac43b81230b92 0x2df2158c5d310e2 0x8cc15a81f907aa)) (q (w 0x19d4327865316ce 0x21e4413886d0ce2 0xff45e5423390e2 0x258c5e18577176e) (w 0x113458143ab8c7e 0x1e144ad84950466 0x1ce439d873d0e56 0x2f14158887b0a4a))))) (q (q (q (q (w 0xef4299863f10d2 0x21c42e788730756 0x21d403588770ba6 0x1e62119c1230b92) (w 0x5d402c805f015e 0x14942938a41086e 0x1cf41f583e5079a 0x2edc2d189d9142a)) (q (w 0x113423284e3092a 0x2ec202fc3bd0a66 0x17c5da88290b62 0x14cc1d582331096) (w 0x173c43888730c7e 0x21d4434886f0ba6 0x1ac43b81230b92 0x2ac40a1851c80bf))) (q (q (w 0x17e53f805e80d7 0x19d4119c9a90a4d 0xd741438a808563 0x50c0a487e310c2) (w 0x100442f84f9025a 0x12bc5968a410206 0x1efc28f84b516ae 0x3021d5c6110992)) (q (w 0x1c940e785af1362 0x1c6c4fb87470eaa 0x11140c387988b5f 0x1cfc1fc8529100e) (w 0x40c0f68769008e 0x2614258856b0bde 0x2e941e585770a5a 0x16bc20284310776)))) (q (q (q (w 0x162c1d5844d08ae 0x12d4432886d10de 0x147c26284bd098e 0x18442ed84c90f7e) (w 0x21ca023c6450a96 0x21dc02383ab8b9e 0xfe655280c0808f 0x1aa023c0471645)) (q (w 0x20a420083af0762 0x2cb452083ab08be 0x117c3208b5d16ae 0x12d4091866d008e) (w 0x21e402f8a510a3e 0x15ac0fd8bac808f 0xf2c2bb89850962 0x191459889e70a26))) (q (q (w 0x88a035c51f10de 0x13cc3438341046e 0x2ec454a84ac8247 0x147c437812313ce) (w 0x115c2718b8e8247 0x166c1fe84010246 0x16c40358a6f0b32 0x1efc52884b50756)) (q (w 0x21ec43c805f0992 0xf2c591406b808e 0x19045ae84ab13ce 0x11c43d806b08be) (w 0x294428f84b510de 0x13da023c2cf00be 0x18c202fc1490802 0x1b7c0eb406b857e))))))) (q (q (q (q (q (q (w 0x12b627383488247 0x16be2b683e90ac9 0x48a38cc3730695 0x2cd429347538d2e) (w 0x1dd61aa8b968eab 0x209e32283cf0961 0xd341a582bb0555 0x21e65d884aa90db)) (q (w 0x26724c2c6f502d9 0x21e44efc3ed07e6 0x5041a548798b62 0x119a528c221142b) (w 0x274253fc4f501a2 0x27462798609025a 0x170a540c63f12c5 0x2a562d18599042e))) (q (q (w 0x2a961b782170695 0x2a863c2895b1541 0xba2581c40309e9 0x2672598c6430542) (w 0x21c44398b358aee 0x3925aac5d30b9e 0x30e094812b0186 0x3962e48b5510e9)) (q (w 0xeea023c04710d5 0x2be25aac5150a22 0xe5c33a82f10c1e 0x1d0c39d870f0f0a) (w 0x215642a842f0a52 0x1b4e36986e3041d 0x2672371c57510a9 0x10bc21a88750afe)))) (q (q (q (w 0x2d5e4d4867690ab 0x1a025aec03b03d9 0x2d742b14b678b7a 0xae41564b5d8aca) (w 0x19925bec2ef05da 0xbc41cd4b7f896a 0x2e5e31c868a9703 0x17a41008b9d088d)) (q (w 0x133c26583ba9737 0x2e765cb80468997 0x1efc2b583bd0f01 0x13dc19381fd025a) (w 0x2e6c2da859115ae 0xec41da847f1686 0x2d1455f86690c56 0x18e4435886f0aea))) (q (q (w 0xa1c430478190d2 0xc4c5b8885f154a 0x201c3c082ce90c3 0x1e065ce851f008e) (w 0x2e6e2b183e71685 0x198c431870f1701 0x14ac24282790e86 0x10bc1f68977088e)) (q (w 0xff42c885e91666 0x12d4435804710de 0x135c26a83ba92ef 0x28ac07687bf173f) (w 0x10a42f48b330b66 0x21a4437842f084a 0x2c525d4c575096a 0x1efc096818301da))))) (q (q (q (q (w 0x12d423d84d509ee 0x2eb615f86329757 0x217c18c8af905d6 0x39c07680f90f7e) (w 0x2ccc58a4baf8c72 0x198a5e0c4f7025a 0x25ac307886310c2 0x1d9439e85ef0bea)) (q (w 0x13ac24b872d13b2 0x2eac5d78bc1089a 0x21dc28f88690c72 0x25dc5d48575096a) (w 0x21ac2ba8b9b0a5a 0xb3c28f80470c72 0x2c8c4038b9d0f02 0x10942148a2a8e5b))) (q (q (w 0x132c3df886901da 0x2d5455f84d7096a 0x218c3718a370a22 0x1e6420e8b3304f2) (w 0x21bc21784370bd2 0x15d431c84fb10f6 0x122455f4781808e 0x1efe2ba8639168a)) (q (w 0x198c1788b711765 0x16942da86710c1e 0x10644a4486189f6 0x2ccc43049498906) (w 0x1c3c3c289490bd2 0x12d429287430e76 0x18e42ba87810f7e 0x11c27d887b10de)))) (q (q (q (w 0xec42bf8abe8f03 0xb3c3c08b2290c3 0x1cb6403872d10d6 0x19a411e820115ad) (w 0x2a342ba86870c52 0x13c23c0c6390b62 0x2954343497794fe 0x11c3c082ce9457)) (q (w 0x28de2db83ba8f03 0x9d43a1883710c5 0x8f42178ad70a56 0x17a43148387069e) (w 0x2a342ba89df0d0e 0x1e0416784b50b62 0xc943344387808e 0x21ac1c38b228f03))) (q (q (w 0x218a1c3c72d100e 0x8041cd8ad704de 0x19a431482cf05e2 0x279c2bd86390cc2) (w 0x392167c04710de 0x2c8a072c86f1292 0x1d0c38780e5059e 0x21543f1817d0a52)) (q (w 0xe1c27d89e70a2e 0x21ac023886f0e5a 0xd5c1cb40e5900e 0xe1e1ab8398859f) (w 0x1cb6314830d0cc5 0x1a12072c0e50755 0x75a3f1c62906ee 0x33c15546dd8dba)))))) (q (q (q (q (q (w 0x2bd242ac3470696 0x2afa53fc18301da 0xbba55fc3b107de 0xc343324b33853e) (w 0x2ea6344862b173b 0x2eae1ba82930691 0x1a1a5d7c2c70c65 0x19a25d9c5b90716)) (q (w 0x288a5e0c5810402 0x43a511c5d30b92 0xe456740d981b2 0x2e6c24f8828821f) (w 0x127e4b1853307ce 0x20a631b861f1739 0x168a5ceca5b0ce9 0x11942748a410432))) (q (q (w 0x20a416c8ad70c1a 0x2f0e31b86690d16 0x1b8a5e2c4650c19 0x3ac0b64bc786ae) (w 0x107420a84f09793 0x2f362898b469797 0xbb25e7c4351629 0x132a5e8c0ff03d6)) (q (w 0x2f4e22f851f1796 0xd225eac3190cc9 0x288c0234bd78542 0x187c14d860897b3) (w 0x18dc24f8b2297b7 0xeac5ec80e5008e 0x132c5e98bcc8757 0x2d741e68bc2893f)))) (q (q (q (w 0x14345a18b390aca 0x21d443989630a66 0x17242e78a2310e2 0x11c07286370ba6) (w 0x16fc34140478756 0xeec2de8b4681cb 0x143610185848757 0x2dd2438c23b0445)) (q (w 0x2e1c1dd4873897e 0x4c4428487593ce 0x183c335496382de 0x2c8e5aa84f49447) (w 0x125c24a80270791 0x193c2ee8670804f 0x2a8439e4b758c22 0x2b2c26c4aa18e76))) (q (q (w 0x2dd25c3c5b113be 0x1cec39e878512b6 0x184433a4b758a4a 0x1dde3bb85269787) (w 0x2f361c2838115ad 0x17843388a630c9d 0x298e3088b750bbe 0x5c25bac5ed05a5)) (q (w 0x10bc4ce4bd381f2 0x1c6c3b6861897b3 0x2f7e2098ab697bb 0x1c25f0c56f0ad5) (w 0x41425740718292 0x18743024be388c6 0x2f9e22d860497cb 0x16c44ef8acb0775))))) (q (q (q (q (w 0x2fa64aa87429597 0x2fae1d783b509b1 0x14aa5f6c4bd0a55 0x1cc43b449c19382) (w 0xed42de8b8e8ed3 0x15f4193866897df 0xed42e04bf18c72 0x2fd630889c897e7)) (q (w 0x219a5fbc0ed02e1 0x2f341d14047808e 0x2fe60758aee979b 0x2fee1dd841d0bd1) (w 0x17a25fec3230cd1 0x2ffe2de86810cb6 0x198c600c4850c65 0x301628282b09807))) (q (q (w 0x301e282818f0561 0x181a119c2330ce1 0x105c03b4c098a66 0x302e31e8668882f) (w 0x303601b80cd0361 0x303e44785cf1105 0xc1c608cbe90a55 0x305610d834a9827)) (q (w 0x2caa60bc1891011 0x14145684b2b8a0a 0xc1c44a4c1986ce 0x307610e834c9837) (w 0x168a60fc0630365 0xd7433b4c218a66 0x309639f8ad29847 0x217a4b9c973070d)))) (q (q (q (w 0x175c4414c278bae 0x30ae135879a9853 0x30b609b81390d31 0xd32617c17b0731) (w 0x220a618c34b0576 0x20b2619c88d0ba6 0x30d64458011001e 0x30de2f3859b181d)) (q (w 0xd9c1a589b90fc9 0xe1c1cc887d069e 0x26743a188970e1e 0x173c21b888f0a56) (w 0x21fc0cb8c371106 0x221c13582690f36 0x149421b879a986f 0x217c25a8aa104d6))) (q (q (w 0x225c30888870bae 0xfb42e48891133a 0x173c4478a811126 0xfcc1f385d3111a) (w 0x30e60a2834a9543 0xd3c1b3887d0fca 0x21fc0ca86e3178e 0x15ac3e0826904a6)) (q (w 0x2a8444a8639173e 0xf9c1d7888b110e 0x175c42f85d3111a 0x1724448899d112e) (w 0xfcc1f685cf111e 0x3b4042896e9543 0x10dc4048c3b8a56 0x9ac43f879b032a))))))))) (q (q (q (q (q (q (q (q (w 0x1f04443888504d2 0x12d44458b9f099e 0x217c2e48891075e 0x259c2914c3d8bae) (w 0x140427e8197086e 0x1e6c44385c90ba6 0x2204134826b10fe 0x217c1ea84b51112)) (q (w 0x22543088aa10bae 0x22444ce8897187a 0x2a0444983ed0b92 0x174c44685cf111e) (w 0x148e44183f307ce 0x21fa4b3c00b1869 0x61c0c4879b04f2 0x120c23d84f69543))) (q (q (w 0x16443bf83bb025a 0x17a42b1879b0b66 0x12d4445857504d6 0x221c3448c0f0a46) (w 0x217c2e9888d1012 0x1dfa61ac8830bae 0x16443cd84f7025a 0x1a242f4856304d6)) (q (w 0x174c4468809110e 0x30f644185d710be 0x1cfc29584371855 0x30f42b7864f0ef6) (w 0x1364308848308f6 0x2a8442f8c35112a 0x220c44388090bae 0x303c29184b50a3e)))) (q (q (q (w 0x30d45c34aa19126 0x2a8444b8c0f0a3e 0x13cc09683389543 0x21f4241847b06ae) (w 0x1bbc105821d0776 0x21fc345855b0b36 0x2234291888b04d2 0x17942eb885f0ba6)) (q (w 0x1844327877d0d46 0x2fba5c3c56f096a 0x30da61acacb13ce 0x16442ca856703d2) (w 0xeec241847b09e2 0x217c5c385e90b66 0x12d42e985d7111a 0x30d444b8aa11126))) (q (q (w 0x222c2918c0f0c9a 0x174c4468b97112a 0x1812550caa11106 0xeec5c3c48508f6) (w 0x30cc31f85330dde 0x2a8460785231116 0x22442e488829543 0x2022550caa1186b)) (q (w 0x13d461bc12d0efe 0x1e6c4458949096a 0x172444888870886 0x15aa61ecaa10822) (w 0x147c26c4c3f84a6 0x1a242cf8c3f0aea 0xed420d8411187a 0x174c4468aa10a46))))) (q (q (q (q (w 0x175c42f85c91122 0x30f6135844689b3 0x217c2e488911542 0x136629184d90bae) (w 0x2e1a550c21d0695 0x13644414c3f8a66 0xaec34244d9981e 0x30fe31f8c3e9883)) (q (w 0x25aa621c55d0bd1 0x8a412c49eb93d6 0x28a60768a288453 0xe1c1a78687112d) (w 0x14ac3a1870f0732 0x1e6c43f887d032e 0x104422182691426 0x16cc59f842f1292))) (q (q (w 0x221c2eb885f096a 0x172444885d3111a 0x222c44185cf111e 0x202421b8a7e988b) (w 0x1f04442826b0f36 0x221c6228b9f0996 0x13641de84b51116 0x175c42f85c91122)) (q (w 0x30dc1a54c459106 0xe1c1a7887d043a 0x14ac3a1870f0732 0x21fc3cd8437032e) (w 0x30de44b826904d6 0x2fd2623c1dd0ac9 0x12843454c4986ae 0x12145468c368943)))) (q (q (q (w 0x12d444583bb0906 0x22442e7888f0a46 0x220c2eb885f0b92 0x2fac25284a08a47) (w 0x221c622852309b2 0x129627d85268943 0x136629a860b0c95 0x259a291c29b068d)) (q (w 0x60c443485f9116 0xc6c1d149679012 0xdfc1d14beb86fe 0xe0c1bf885e986f) (w 0x2edc2998b72988b 0x312e1f983ba96e7 0x31362998c3f1736 0x313e416898b1789))) (q (q (w 0x314614d861f0c0d 0x314e1b7836d10bd 0x31561a580cf068d 0x18c262bc7390a4d) (w 0x1f7262cc5f908fe 0x279c2794c5b831e 0x317e14385f098bb 0x25c2630c2bf0555)) (q (w 0x158c2b6856f03a2 0x29d653a85ee98c7 0x13ca632c411088d 0xe62633c3bb0906) (w 0xaec1c84a7d94fa 0xe6a635c23d18d3 0x32c0da49cd939a 0x181415f82a698db)))))) (q (q (q (q (q (w 0xf9c1e94c6f8c1a 0x11841e9c4b3095e 0x31ce22f860c98e3 0x117c30282bf0c19) (w 0x31d4153860c98eb 0x86c4364c7788be 0x319e5708c6698f3 0x96263dc1e705d9)) (q (w 0x273263ec1b30362 0x7fc0f649cd85f2 0xe620f6c5630ada 0x170a63fc355031a) (w 0x21c42cc4c81883a 0xfcc2b548718b46 0x321628b87ec9907 0x321e1aa85170fdd))) (q (q (w 0x248a644c3cb0775 0xa1c1684c8b949a 0xea429d8a6a991b 0xfcc1f484b08a77) (w 0x19f633e8bae94d7 0x2ebe01980350ad9 0x12cc25783cb18cd 0x119c23e84f498cf)) (q (w 0x11f42334c8f96b2 0x324e2ba85649923 0x198a64ac3651385 0xa9c4ca81cd1896) (w 0x168419e82a69897 0x1a0434184130576 0xcf42d04c978b6e 0x138e340868309c6)))) (q (q (q (w 0x1a1264cc4e90d15 0x168c19e868b09ba 0xfcc33189951932 0x18140698c970776) (w 0x18dc5c3861b0c0e 0x151c27182a6992f 0x18140698c97039a 0x138e30d86370c0e)) (q (w 0x1ef42dc837b0d05 0x19844ca82b90a8a 0x34c271866515b6 0x18dc30d86070c0a) (w 0x166c20a85a289c7 0x21c0488792992f 0x204404187a2810f 0x8744a54087810e))) (q (q (w 0x16140e282a71937 0x181c30280d307e6 0x3e424b4c9d8c6e 0x20340c3879e993f) (w 0x327464b4ca19172 0x18dc5c383f30776 0x85c2d04c9d8a8a 0x136c19387bd0b76)) (q (w 0xae41d783b707fa 0x32960c188129947 0x117c6518c991529 0x198c4ca8b8709c6) (w 0x181c30280d3193a 0x2b3c0f64a958c6e 0x237264ec223000e 0x1ce439585c9092a))))) (q (q (q (q (w 0x204409987ec9947 0x4cc3fd4ca7913a 0x1724654c8ab103e 0x172446f4cab994e) (w 0x14142934cad9216 0x23bc3f68ca3195f 0x276c5934ca38b92 0x328c510881f193e)) (q (w 0x2242651ccab195a 0x328c61a4cab8b92 0xe4017812102ea 0x6d40f4856d077a) (w 0xaf40b38c9d043e 0x136c3de82bb0536 0x16ec1d7865f0afa 0x168c5cd85470842))) (q (q (w 0x13ac26e8bb716e6 0x152c5b4849d09d2 0x1814069844d09c6 0x18dc5c384b50c0e) (w 0x8043314421952a 0x1ef41dd8583093b 0x168c62882170a8e 0x1bbc2748c4b0b32)) (q (w 0x34c5c384210d16 0x108631b86070c0a 0x2bba2ddc5b50b35 0x3264302465f81f2) (w 0x1ef44ca82170b46 0x151456d86650572 0x181406984210cc2 0x1812210c6370c0e)))) (q (q (q (w 0x13bc2d1499588be 0x2e1e10f8258952b 0x247c007800b0e81 0x98412d800a9897) (w 0x98412d87bc9933 0x3c0058830993b 0x20640074831914a 0x32c640c800a9947)) (q (w 0x328e6588ca30e3d 0x328a418c0111061 0x18c2651c8190022 0x32c634386830912) (w 0x2c659c0111069 0x32d645e82110436 0x22f4005800f1965 0x79407f82ee9967))) (q (q (w 0x181c4268990996f 0x32e621b85289323 0xf423bbc7770ca5 0x14cc2b64cbb8b5e) (w 0x22fc1e288b6997b 0x33062998564997f 0x2152661c2c1068d 0x2a8c3184cc586f6)) (q (w 0x96410982289547 0x33262dc859a998f 0x8f41a54ccb8426 0x330a667c211199b) (w 0x2a8c3174cc38572 0x10dc22088e88c5f 0x13e457084029547 0x19240f282ee99a3))))))) (q (q (q (q (q (q (w 0x335621b852a99a7 0x1eca554caa911d5 0x1a0a66bc7b70c22 0x10742e04cd98c36) (w 0x1a14341821d19b7 0x337e1618cc319bb 0x1362670c21d0b45 0x15145a144d98c7e)) (q (w 0x18244624ce38766 0x13e4069834899cb 0x336c3424ce7828e 0x337c1d14cdb8d06) (w 0x13943054cdf86da 0x33ae11d8ca299d3 0x33b6132825f1945 0x16ea677c9e70d0d))) (q (q (w 0xfcc5a54cf18426 0x19a2679c6630cca 0x18cc24283b11696 0x50c27a4cf599e6) (w 0xed42234cf78802 0xebc2254cf98762 0x18c1a444498892 0x112e15f82c715fa)) (q (w 0x328a67dc4350a51 0x30e267ec27104ee 0x20644f34cff86fa 0x340e2bd89e69a03) (w 0x17a42df81fb1945 0x16c45c68a8c9a0b 0x341e2eb8806971b 0x682684c81104be)))) (q (q (q (w 0x175c4084d0b8a2e 0x18a41bb86829a1b 0x34462bf89e69a1f 0x18e4689c5cd1035) (w 0x345e5f485269a2b 0xc743dd880d032a 0x198c25a8b9f05e2 0x18a440c8d150cc2)) (q (w 0x179468cc81509f6 0x343c20e85b1103a 0x19e42f44d0f8fc6 0x2f044a482010cc6) (w 0x207268dc5811032 0x17544034d1d8b9a 0x347e31c881b19da 0x160424e4d1b9a36))) (q (q (w 0x14ac21785e8893b 0x6441cc870d0e7e 0x1a1c1a7837d0fba 0x33b42e888069a43) (w 0x12d469085b1103a 0x2032690c5811a36 0x2f0440a8d2104ea 0x343e6878ca31a3e)) (q (w 0x88a68fc5651a25 0x166c2cc806719da 0x18e440d8d1d0b62 0x71440c8bc11522) (w 0x8043354d0f9a1e 0x16c468a881c9a43 0x198433582c10d06 0x16c43414d158c52))))) (q (q (q (q (w 0x34765468d1c9a47 0x206c68a857f1a02 0x343c6518629168a 0x206c32d8d1c9a03) (w 0x20642bf89e70aea 0x19fc2f44d0f9a02 0x20742de8d189a2b 0x1a0c40c8949133a)) (q (w 0x20644a486291a2a 0x345468d8ca29a2b 0x273268acd0f1a02 0x201c406819703aa) (w 0x33b413a80ef0f26 0x18f440d880919fa 0x2054100866315f2 0x132c5cf88130f76))) (q (q (w 0x273640c86810b7a 0x195c2988d051a3d 0x267440e89cd0c36 0x65c4e2852a8caf) (w 0x2064677834f102a 0x20341f6842f096a 0x33f413a85e70f26 0x343c6808ca30cae)) (q (w 0x2be468946579a2a 0x2a3440e86850582 0x343c68a86570c52 0x271622283ba8caf) (w 0x2a024e6c3890d09 0x21c267ec3f307ce 0x7840ee82a7001a 0x187c58d8ca310e3)))) (q (q (q (w 0x14cc31f86050c1a 0x34162be85649a03 0x328c2bc88710ac9 0x168c5b9823b1636) (w 0x21c6299863f176e 0xf44633c51f18cd 0x88c0ee85af1a1f 0x14cc31f88191946)) (q (w 0xfa46874d1380ce 0x344c0e1821316ba 0xa7415180cf0196 0x18fc40c800901a6) (w 0x81c1764d138a66 0x328c1098d06840f 0x181431282a7040e 0x2d0c1fe83bb08b6))) (q (q (w 0xf3c1e6803b0072 0x18fc40c8d130e3e 0x81e03388110a66 0xf3465182031685) (w 0xa6c4c58217079e 0x19c299863f040e 0xf3c231871e840f 0xf34232871e88c7)) (q (w 0x81c306884d1632 0x14cc31f881900ce 0x1194200871e840f 0x34562d889f89a27) (w 0xec41e68d1316a6 0x81c2cd863f1032 0x32c6874d198a66 0x1622687c009019e)))))) (q (q (q (q (q (w 0x78c5a181c30b76 0x1884687871f079e 0x100422d86050c4a 0x34641dd884d0b36) (w 0x14cc40c8207192e 0x189443842078c7e 0x213422c8bb90c0a 0x1166299863f076a)) (q (w 0x118c22c8a3716a5 0x14cc31f8819079e 0x78a22cc207176e 0x116c30286250c42) (w 0x27e20f1c63f076a 0xf440f183bb0dde 0x168c5db823b1032 0x11620f1c533040e))) (q (q (w 0x168c0f18ab100c6 0x341a0f1c533040e 0x81c2d18811043e 0x19e427b44598a66) (w 0x18143068b53019e 0xf3422c871f08ca 0x81c5db81e30762 0x78e299863f1032)) (q (w 0x8ec103cb391945 0xf346898bb70b46 0x78c30f853307ce 0x2edc2be8cea88b3) (w 0xeec58c8b43192e 0x18fc40c846308b2 0x78c30f861d0a66 0x159401d8d0088b3)))) (q (q (q (w 0x2edc11d8ca30afa 0x21c60f185330c7e 0x2d7401d82a30e3d 0x21c201dc63f0aca) (w 0x20641dd8c9707fa 0x14cc0f1861f0c3a 0xec67889f890e3 0x15ec10385330386)) (q (w 0x1164306887107ce 0x78c299863f0c3e 0xf3451f8b428077 0x181c23180d30e3e) (w 0x14cc31f803b0c0a 0x864586403b83c6 0x2cec65185330076 0x81e29981e3052e))) (q (q (w 0xf9c59c82411945 0x2c6c2cd8c970776 0x206430e861f054e 0xec00680070a66) (w 0x81c210820703c6 0x168a103c1e30a66 0x183401d80071a26 0x116631f8533040e)) (q (w 0x15f4231c1fb0ac9 0x187c22c82191946 0x78c01d82070c0e 0xeea01dc5330c7e) (w 0x2dca0f1c5b30aee 0x188c0f18589075e 0x181c426861f040f 0x2edc0f68ca3052e))))) (q (q (q (q (w 0x1c033821f0432 0x18fc2b681ff1032 0x86601d8a810a66 0x88c06981e90e3d) (w 0x187c62886050c0e 0x7a411144598c7e 0x181c069829b0e3e 0x81a438c63f0c0a)) (q (w 0x328c22c88710c4a 0x7fc40c823b0b2a 0x2a04299863f0ada 0xd22103c2190076) (w 0x81c5db822309de 0x20643128b53058e 0x116443882bf0c46 0xec2b682190392))) (q (q (w 0x344a277c5330c7e 0x2d4c2778a3783d2 0x116443886250c46 0x18fc2b688190392) (w 0x2edc10c803b0a66 0x172c40f4207840e 0x81c11a8ca28433 0x14cc31f856d03fe)) (q (w 0x201a103c03b1502 0x188c30285cb146e 0x16c42dc881f1946 0x2a0431f856d03fe) (w 0x81c2cd85a30076 0x9042e144598a66 0x81c2cd8459192e 0x18945f344598a66)))) (q (q (q (w 0x11642dd81e31946 0x18fc2b681ff1032 0x81c2cd803b1502 0x19a4411403b8a66) (w 0x302a0f1c4b5097a 0x12f464542078626 0x130c3e64459920a 0x12fc48744ef897a)) (q (w 0x1f2a277c4ef0fb2 0x13bc47f88f10992 0x1f2425f88dc89df 0x28de15f82e890e3) (w 0x19ca508ca11135d 0xfa458749b19362 0x32c1564b0f8956 0x328a58cc2ed05d2))) (q (q (w 0x328a58dc38306fe 0x328a59dc27504de 0x20825b9c323063a 0x18dc3064bb98076) (w 0x31ce3208c7297cf 0x19825e4c1771791 0x15241dc854509b6 0x13ec2794ceb8766)) (q (w 0x1e4c0cb88149a03 0x87457e49899312 0x16cc1fe859e9a0f 0x344e31583ba9a1f) (w 0x3466136827310bd 0x4aa68dc187110d 0x183c1654d1d81ba 0xcdc33a80d5050a)))))))) (q (q (q (q (q (q (q (w 0x1b0437e878502ae 0x18b41dd40d586ba 0x346e68d88089a3f 0x26f61aa81911379) (w 0x34965cf831f1a39 0xebc693c3b509b5 0x2a462a18a909a53 0x19f229bc5430a6d)) (q (w 0x16c20b467d8912 0x105e2a28b4a80b7 0x1cb2268c51f09a1 0x2624650472d8c7a) (w 0x2d2e0cd8bea9313 0x2d3250bc637142d 0x191c5834b4d8c7a 0x18863108b60960f))) (q (q (w 0x31d25b0c64917c5 0x443de4be38c82 0x2dbe31e8b6e8f7b 0x21825f5c10719a5) (w 0x190463b48618766 0x6be0d7853a98eb 0x2f7229dca4716a5 0x12fc53f4a478a82)) (q (w 0x2d4e0e48cde94ff 0x30625eeca4d19e5 0x7346924c198322 0x16a629f85a898ef) (w 0x27a626c63f1899 0x314204ec09d000e 0x3463c409f8c6e 0x1a4c356809298a3)))) (q (q (q (w 0x1ae2fd806a8d5b 0x31e6488817d1001 0x181a418c8a51061 0x2e52452c84d0c6a) (w 0x7945be4b958062 0x1c004814a9943 0x337e1b38b9c99a7 0x2a0431f85331681)) (q (w 0x23bc21b87b69683 0x1e4421b87ec99e7 0x34ae21b88109a4b 0x349c2234d2d8f26) (w 0xc3c1848ad69a4f 0x34c629588149a5f 0x2f72699c3c51021 0x18f4176863d03ce))) (q (q (w 0x15942d785889a6b 0x34de21a88108b13 0x166c2cc80670445 0x19c11a82229a73) (w 0x1a0a111ca19176e 0xb1c3314bb7873a 0x1e9c21c88de9a77 0x198c15f82ea8873)) (q (w 0x191c63d4d3d8c7a 0x166c64b85c298f7 0x35060088c7c9a7f 0x96c1308c99001e) (w 0x3c00887589a87 0x15b26a2c9230016 0x18444804cbb9976 0x139c2cc4d4791fa))))) (q (q (q (q (w 0x352e28b86849a93 0xd226a6c0c90691 0x40c4e74805900a 0x353e2828814939f) (w 0x3926a8c6490e69 0x249a072c5bf0c5e 0x354e491891f0c22 0x1d644df86111895)) (q (w 0x354c005800f0022 0x3c00881b69aab 0x1ef26abc5430016 0x440d84d598526) (w 0x24fc308893a9ab7 0x357e04288829abb 0x265261cc3711871 0x117c59649958c82))) (q (q (w 0x4bc34c4d618c82 0x78453741318262 0x35960a4834c9ac7 0x2d626b3c6430c11) (w 0x25f438f4b598802 0xde41a54d69949e 0xd126b5c34d1ab2 0x9621a2c3750526)) (q (w 0x9cc6ac4d6d812e 0x3241a64d6f84da 0xbaa6b9c2eb1ae3 0x35d61508b31006e) (w 0x2ada6bbc4a70211 0x35e625784b307ce 0x18c26bdc34f068d 0x18c666d8cb117e6)))) (q (q (q (w 0xbb25f9c0ff024d 0x19a26bec0330062 0x17ca1f7c3ef07da 0xa4c31947698ed2) (w 0x79412c4d7f8542 0xd160a083449b03 0x35926c1c23d068d 0xa7c6b94d859ab2)) (q (w 0x361e120859a9ae7 0x79c1744d899a7e 0x34026c6c6471b17 0x7846ac4d8f889a) (w 0x364632382eb05da 0xbb408c84a30211 0x356410181fb040e 0x364e31e83490746))) (q (q (w 0x26a629389a91785 0x16046cacc03040d 0x366668688069b2f 0x207c2e58261100d) (w 0x36762e3881a9b37 0xdb465182751b35 0x190439a4d9b86de 0x2be460086689b3f)) (q (w 0x368619186390afa 0xc0426180ef12e1 0x368e14382d292e3 0x355a4d8c9b10be1) (w 0x355a6d2ccc30402 0xd226d3c30d062e 0x19c5584da986ee 0x441404dab80c6)))))) (q (q (q (q (q (w 0x1f3c00587cf001e 0x36b60fb89c28f9f 0x7dc1f184b71385 0x25ac294840f0462) (w 0x29405383990736 0x1b1435787050e72 0x2c3ad41f78d96 0x270e48b8011001e)) (q (w 0x1a2418a81d905d9 0x4400581b29b5f 0x22966ab88a49b63 0x44007800b1075) (w 0xa541744db391c6 0x17542e889289b6b 0x2e7c68586849b6f 0x151c2de85e50cd6))) (q (q (w 0x36e613c83a30d06 0x270a6ddc57516b9 0x2b5c0d98a8b0ba2 0x355c008800f0016) (w 0x9a46dc85490c52 0x2b5a6dcc26f04ea 0x270c2e88dbd84d2 0x2c6ab81b31516)) (q (w 0x19346458011001e 0x36fe6dc8381070a 0x1cdc54585cd1385 0xe041c28d570366) (w 0x17a413c84469b83 0xecc1db85450a8e 0xe141c0800b1b87 0x370c0074dc59b72)))) (q (q (q (w 0xe046df86391b82 0x37066e28db9070a 0xe7c13485d51799 0x18e46e08011122a) (w 0x36e41c083851b7e 0x1d9c3644bcd84ea 0x186c33147678be2 0x17445b84db98c6e)) (q (w 0x16c42df89c304d2 0x2edc5e68323063a 0xd1a32ccbcd0cb2 0x175439b4b7186e6) (w 0x36fe1b98682976f 0x2c6e0c5d51229 0x2f34191831d176e 0x370c6e0800e9b87))) (q (q (w 0x370e5e6831d0646 0xc8c6e18dc10021 0x9246dd8bcd063a 0xc8c6ab86590626) (w 0xc746de8bcd063a 0x1f2a191cbcd0646 0xc8a32cc0f901d6 0x2c421432384de)) (q (w 0x1da5e6c00f0022 0x15e0b4816300ae 0x1f0c40580ed113d 0x1f0407688849b7b) (w 0x60c3d346598cb2 0x3c0094dc182fe 0x371626485249b87 0x1cda5e6c9051799))))) (q (q (q (q (w 0x245400780110016 0x37261c083a29b8f 0x13ca6e5c0111895 0x147c22f8ae11af2) (w 0xfa41f984d09b9b 0xf941f684d087d3 0x13442ae8b0e9b9f 0xfa41dd8bdf1096)) (q (w 0x13cc57086411562 0xb522aec45f0a3e 0x5ec40a4bdf81f2 0x2ef614d8bbc9ba3) (w 0xe5a664c2171991 0x2ff26e9c2f90302 0x1a246c54bfd8afa 0x37562eb88de9b17))) (q (q (w 0x35340d84dd790d6 0xbac01b82c70896 0xafc34482c305d2 0x376e0418a3c9bb3) (w 0xa3c30c86f10edd 0x183c5bf428f8566 0x1982378c6750a4e 0x239a3b7c5490a8a)) (q (w 0x37762eb8b7f8ba2 0x377e18f83271b65 0x23ea6b3c2a11acd 0x304a6f0c8f90b8a) (w 0x1f2c47888ff09de 0x378e0c488129827 0x290a6f2c8b711e2 0x13f438d4de78a96)))) (q (q (q (w 0x2e861838ba09bd3 0xe526f5c5d510d1 0x1c726f6c65512ba 0x23726f7c50109fa) (w 0x37ce47d8df18b92 0x37a258fc4c7163d 0x175c46e4de98a02 0x2c626fbc8691beb)) (q (w 0x173c46e4df98bd6 0x37f62e888689bf7 0x37fe2b282030b11 0xbd617f82f50d35) (w 0x1fba6c1c21b1b05 0x351c62f4e01828a 0x1b6c0eb4e0391fa 0xf4236dc0250d2a))) (q (q (w 0x38162d7856d175e 0x37ba703c1871025 0x14143f74e098d32 0x38362998a429c17) (w 0x23e2707c09102dd 0x173447b4e119bf6 0x10fc5bd4e1391f2 0x14043c683f89c2b)) (q (w 0x2e7438284c5098e 0x181a1fcc39717ea 0x18fc5214e179c1a 0x386e47c8e171c33) (w 0x2be270ec1390d19 0x6241cc4e1f8aea 0xd5c19a86fb0e0a 0x2e5c5214e21916e))))))) (q (q (q (q (q (q (w 0x1a2445b899913c6 0x385c47c4e2391e2 0xb5401081709c2f 0x1bec19c8c2d01ea) (w 0x1c146f786c5138e 0x27241cb8b9d098e 0x23cc46688ff13c6 0x6241ab8885107a)) (q (w 0x7746824e25916e 0x290c713c5331a0b 0x183c712861f107e 0x23e4109820b1c2e) (w 0x23f41438e209c2f 0x23c410588851c2e 0x4cc3f74e179026 0x183c71288f09c43))) (q (q (w 0x82c40986371c36 0xa1c7114e1b9c2e 0x221470b8e1b11fa 0x227c6fd820b1026) (w 0x386e12f883e9c2f 0x1c3c4c74e2384ca 0x181c30786730f16 0xd5c50c85330b4a)) (q (w 0x389645b89e31486 0x23ea714cd0f173d 0x16d46f94e2b8b92 0x389c210861f107e) (w 0x38945218a190a66 0x1d2270cce1911f2 0x380c01281cf185a 0x1e344c68da3066e)))) (q (q (q (w 0x20f446689c70df6 0x23f414383570cda 0x380c382898e9c07 0x221445b88ff13c6) (w 0x1ca422985f4931f 0x3c42b28c2d0a5a 0x368c19b81d1004a 0x271c37d878d05a2)) (q (w 0x1b8c1cb84fd0e0a 0x15d414383570312 0x23f441e88cd11e2 0x19a2168ca431be6) (w 0x37cc47a85751c52 0xb4417882f90f96 0x22dc521854b131e 0xb46409888511f2))) (q (q (w 0x290c2a58639131d 0x204c70c82d185a2 0x263e09684f688a7 0x227c70b8dfb08a5) (w 0x380e0c488f088a7 0x290a70bc1d105ad 0x9a447d4e1996d2 0x114c712c8dd0b92)) (q (w 0xdfc1c1883e88a7 0x5ce4dd81729c53 0x13f41f18c2d0e39 0x14ac05380f50a02) (w 0x21421b89a50a52 0x66447887a511ba 0x221441e88f3119a 0x1c3439f870b0d5e))))) (q (q (q (q (w 0x1fbc45b83570732 0xfac68e4e2d8266 0x2e6c5408b410572 0x97c13285e5107e) (w 0x23e447d8a190a66 0x237452185cf0b92 0x82c7168e190d12 0xcdc09987ef066a)) (q (w 0xd5c1cc87050df6 0xb4a68ec285116e 0x1f2c32c8e1985f2 0xe6438289c71a3a) (w 0x22dc1ab8285110a 0x227c22988b71c06 0x82c6fd82d09a3b 0x1c1437d83351a3a))) (q (q (w 0x114c1428e030732 0x204c44f88b706ae 0x114e31b89e285a3 0x1c4a68ec0f50d19) (w 0x11e4059801f07b6 0x14a433a840b009a 0x55c0b7816d0a4e 0x1a8439f878302b2)) (q (w 0xcdc37f86fb0d86 0x7e1ae81330a0a 0x3302026ce2505a1 0x171c47c88f714be) (w 0x80c0fd88fb0b8a 0x20fa059c5eb04ca 0x352a168c3890716 0x29b21edc83f0c46)))) (q (q (q (w 0x2dac46e44798c1e 0xb4412f83da8d87 0x1344808df30166 0x9ac71580928167) (w 0x1e92049c2490146 0x1a4435580930d86 0xce407880f500a2 0x1b1437d8b0502de)) (q (w 0x20f446683990e0a 0x22dc442813306aa 0x227c40980b30fde 0x2ce26e86088127) (w 0x17c21edc40b0e25 0x2e3430788f90b1e 0x994168883f0d0a 0xcd46f888fb04be))) (q (q (w 0xe6438286fb0f1a 0x221447e8287116e 0xd3c342890085a3 0x15440fa86da8b1f) (w 0x278c328898d1b46 0xa1c41e88f311fe 0xd441a9888511fa 0x2ecc47c46ab916e)) (q (w 0x80c510883f0b8a 0x155c47b8a790aca 0x155e326852d03a2 0x4e419d805102dd) (w 0x14607880f5035e 0x155c64682d705ee 0x183c2f886ab0c52 0x1bec3c6895b0b1e)))))) (q (q (q (q (q (w 0x1c1438486c5138e 0x221447e82871202 0x6be45b835106a6 0x17c42ab805105ad) (w 0x1b144e386fb0f1a 0x2b4a028c8fd050e 0x23ec33487a5096a 0x23c4132820304c6)) (q (w 0x97c5d98de08aaf 0x23ec2e38a788b1f 0x163c41f82650aae 0x183c31480510e72) (w 0x278c17d82f70d0a 0x22140d7839b05e2 0xd4c1a789010492 0xb4440988b706a2))) (q (q (w 0x24c026889f1202 0x6be1cc88b680a3 0xa1c19b86fb0e0a 0xd54099888511fa) (w 0x14444f88b70fde 0x23f2028c0931026 0x221444f82870126 0xb460998a648127)) (q (w 0x6ba2abc513173d 0x204c28b87ef05a2 0x24c02888b7190e 0x380c0268901113e) (w 0x1a12026c8b71026 0x1bec54d40518c36 0x389402640938e0a 0x16942178b3e809b)))) (q (q (q (w 0x183c25a867312d6 0x23ec5108e1f0cd2 0x1346fb41af91ee 0xb463078c5e809b) (w 0x14cc11185e516b9 0x163e09b8e1c8447 0xe8a078c0f11a39 0x1c440e746ab863a)) (q (w 0x2e6c5a246958d2a 0x20f629984e28db7 0x14cc30384790ac9 0x34c15344798c7e) (w 0x299632c8812854f 0x13452181e708f1 0x14cc7028a2c88f3 0x26641058a4303ce))) (q (q (w 0x256c3218479050a 0xd5c0c483970e12 0x3844026889f11e2 0x24046fb881311fe) (w 0x16342a681ce88f3 0x19cc3288a6d8e8e 0x131c3c2895b1bd2 0x2fd41fc87070e12)) (q (w 0x204c0c48397173a 0x233423c88fd1a8e 0x24041ab88f111e6 0x32ea1fcc8ff113e) (w 0x31ec47c80ff0a66 0x237452185cf03ce 0x1f2c178804d0c86 0xfe46fb88ff060e))))) (q (q (q (w 0x1345bc8a4288f3 0x167c2d289b098bf 0x100465d821f0a5a 0x23e407f828518da) (w 0x173c0f38c7b1b16 0x317c34488dd1486 0x23f444f8357009a 0x1f2c23c8d471bee)) (q (w 0x23fc1fc82f1060e 0x14cc4cf43f99202 0x174c2e78a2111f2 0x18f446e8a430b92) (w 0x11e602683f91bee 0x317e1868317107d 0x2cf2643c2130b3d 0x9042cf4b3d8c7a))) (q (q (w 0x18f43454d1d846a 0x110e22189c49a97 0x1e1439f8de7035d 0xe6462f87070e1a) (w 0x24041ab88f104be 0x1341fc863d113e 0x37cc40988690bb6 0x37862b7899e938b)) (q (w 0x59453784fb178d 0x4b409987ef0b76 0x1e940d3808302de 0x9c411a823d047e) (w 0xfe4026831918be 0x1b1440989c508f2 0x24041ab83990e0a 0x11e645b88f1113e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,20771215915279992755492794126762762269),(19,846849518089030855946956030024),(29,133606435250206),(35,1425454),(38,117660227911766),(40,1139547611231649980),(43,544755279439118145865691332752),(45,111611974123661),(47,1058466872805515403),(52,61057026490673648194666635),(53,1117028513717321907),(56,1094503914618151051),(67,9664061455),(73,11843327642267988451354),(78,11678122127),(79,1121529913046163637),(89,9076897096179807658162),(93,103375628089503363965288518),(96,111838108835827811588161620),(97,534854176828936409132123234440),(106,69289822828910869351608530264234631194),(108,381162111102365693441758055586132855504904),(113,544757697290793403921059741836),(114,76473708765689468830515373),(120,117570471175457090184601610),(133,963870386218524806),(135,119311374540951),(145,14905428604010761609222),(152,123615100178952994481725446),(185,1418650926796947470),(215,284381914371899402256603346821279683490935515866693663),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(231,194620672491619),(235,10847144907794660253702),(239,1107986124989735047),(241,74357498024265559199899678),(246,74357461319984127709397126),(247,1035927981531660455),(248,74357424237336549335089320),(251,26216800788927012968970154280951623041898470580238),(258,931039717331005828323848421448),(259,1121523865061171383),(263,10994736874783114616842),(268,16106512414),(273,4990074474203855261034456775245992),(274,1053944579064430763),(275,1053937981860438154),(276,8633913992245169733770),(281,37783211994024354570240032),(319,131954281660560),(320,684627416971264024),(326,307039356319737415769300418588),(327,36272091640008663909163026),(328,11289920815357093109778),(339,950361788171845811),(340,1089973376620331187),(341,1089971177462849682),(342,1089973376486105234),(344,37783211944482009621430304),(359,11806479192865622130720),(360,13651694059682269716535),(378,123617129618052973334986786),(401,139104932995265),(406,74960522106096258303393944),(418,6899906541816393212043),(451,1441220604597854240),(469,626472924476876542457211945160),(470,14794739153262386675778),(484,12027736546106405347334),(489,74357424408490929508499590),(493,16617053870286204615721217694883725318),(500,133606300901577),(503,1121531561172869304),(508,9298276023517429022785),(523,1080992019110232231),(528,9187577560622870315190),(540,79172421288017),(545,1085492868750647441),(548,16107839632),(549,134702725243019),(553,74660135442699059968262201),(554,1522279351851835410),(556,1108011414763282519),(561,1108013067185963177),(572,5111763978251444473743615856394272),(590,1121531563522007209),(591,9335174031210213744855),(592,14564114486),(594,1585388571379564576),(598,995407130697097394),(613,1121521666105204940),(614,1026940026482163865),(616,133605160050886),(620,5030649197838462411066895628681394),(625,9335174031210683580598),(631,136353804386393),(645,247617025508219547944967749660),(646,131957033582792),(652,1139536064882999453),(653,123615727512368337815420934),(657,1094478076094881962),(664,16242262243),(666,15705358563),(667,16577749175),(668,136355885244595),(669,76171477328801312108347602),(683,9335174022963406774425),(686,1094502817858248858),(697,13282160193960348811304),(706,1080992019110232232),(707,74962293209726508034818248),(708,74962477695182193261084838),(711,117570471193471488694116358),(724,2535581007851665260734022372622370),(725,1878069771875745852),(727,1108012517094400166),(733,1085496717980573866),(736,1080994218401956012),(737,1135039063399170220),(748,14352071350785258668078),(780,13724918087124272185396),(784,139104530301141),(791,9150688575525389566132),(792,626472622208523650349258932396),(793,1135041812513849524),(794,1135043461982617780),(811,1139547611097038878),(812,963870386016215063),(815,26296202859679909463449614),(830,134706416558269),(838,14351864145614343323654),(839,1860017436120989718),(840,14499438098204019736582),(841,14647012050793696149510),(842,262474119626695491017844785186),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,3449143),(847,3481969),(848,3514655),(849,3547451),(850,13651153631026661179442),(853,1121502422705283232),(854,1582191371073917348503010435743750),(855,3481873),(856,3547409),(858,3350805),(859,3449113),(860,3514649),(861,3547417),(863,3350811),(864,3416349),(865,86446091696236695900078097),(866,3383583),(870,9187573042176412975271),(871,3547423),(872,14499591230488700059682),(873,2150183021712667094620374800023562),(874,14499591248083033849922),(875,14905473672996545216558),(876,16309272759),(877,616568497505122279633318592726),(878,14462706746241732370438),(880,10884029409635961733186),(881,5050916748228279694518374927663136),(882,3350827),(883,3383599),(885,3547439),(887,132506923581645),(888,63145469824532484641910563800802099232),(889,240188176162094098593387642902),(890,1292586425543950368),(892,3547447),(893,3383611),(894,3416379),(896,13872496542762679066649),(897,80273610948675),(903,3547457),(904,3187043),(905,2028448957264014187361744988487686),(906,3187015),(907,14647165200672710262850),(908,1139516821147566234),(909,14942313105852063088706),(910,15052993570294320398402),(911,80273610948638),(913,3383631),(914,3187027),(917,3383639),(918,1139547610493149365),(919,29319845722928920706416662),(920,3514711),(922,2015447),(923,1035908187906162790),(927,3514721),(928,1089951383434608754),(930,1080944184179867760),(933,1892567),(934,702641815480746012),(937,2068969201561778894192116961984518),(938,29319845722928921511723030),(939,8966203116541158547657),(940,1116972981198831736),(941,1053922586415644778),(942,136355885326525),(943,16108044462),(944,9334921798841869369497),(945,1445753894462185570),(946,3416435),(947,1292596872448065586),(948,1544798451580682290),(951,136905708314840),(952,8523422688884410474671),(954,3579082729848245280797),(955,36574286124867380446691360),(956,26296350451642499535708185),(959,3579064710499651502097),(960,9187586561773535764633),(962,3416445),(963,122408203798455938494070850),(966,3383667),(971,1292566082363998234),(990,1026919683100868776),(991,623997044361412295409798979800),(999,810742502202212376),(1008,11806208973589243494429),(1009,1139547609687875765),(1026,70729097265498520043225259),(1043,8523395679932774531207),(1044,1121529912375042229),(1046,819735405792378934),(1048,837768498281513018),(1050,864771402066083904),(1051,238048629981216),(1053,80273610948686),(1054,9335174031210683621558),(1055,963869287847886934),(1057,80273610948704),(1059,125903880405126),(1061,1108019114164330709),(1062,1108019114164265138),(1064,8296213655892576140887563882840074),(1066,8929070911221921120426),(1068,72846340857885897033891984),(1070,1135006073687965820),(1071,819754099772031030),(1072,76171514222288910778302665),(1078,8929066404872709161106),(1080,963853889651286094),(1081,12618009843415447429145),(1082,9335174027361922941128),(1084,626472017708697830293858042057),(1106,623996742277540323500534104232),(1187,1884273),(1188,125359158403281),(1189,16108011694),(1190,2629919),(1191,1445673074652561430),(1192,1117019161626460249),(1193,157784281153568),(1194,238048629948448),(1195,157784281120800),(1196,102816283074587),(1197,3449209),(1198,3088705),(1199,1445722008624889912),(1200,4464634540573453647904),(1201,8296213655892576140887563882962958),(1202,26599578134303431016497166),(1203,100059182276633),(1204,36574286124865180886564896),(1205,12986944725439260139551),(1206,2892063),(1207,1589788262728384526),(1208,4464580488031405129753),(1209,37782916774043986845720608),(1210,1107986123713880115),(1211,8929224051753341321418),(1212,1589837196700614712),(1213,1058448728514674830),(1214,9076626847213594812551),(1215,103366643761179),(1216,8855139778499468304443),(1217,1058439924568932382),(1218,29319845686869884500394006),(1219,16108011627),(1220,12886081569),(1221,1094477525801844870),(1222,11437526296992653131814),(1223,120960373571611),(1224,76171477328801312108126386),(1225,10551974489564368805902),(1226,134156727894231),(1227,2629947),(1228,309514328670813196232205615135),(1229,1891529437762207758),(1230,1139543212648366288),(1231,9076843046387410460847),(1232,75264709154589450182254767),(1233,9335174032860487762098),(1234,2398346963154150539278),(1235,1445722007819452472),(1236,309521584070576447957808676896),(1237,9187586568372283441353),(1238,15503966423),(1239,963850593868234838),(1240,37783212025555599678210098),(1241,2892097),(1242,1445708812874547232),(1243,1288108110657085462),(1244,86322065752122),(1245,2580767),(1246,3579082725450198769693),(1247,1134987379708313724),(1248,36574286156395326617550880),(1249,1053941280395296874),(1250,76170222679901999747940384),(1251,3383607),(1252,36574286084320138514333728),(1253,2629943),(1254,1139544860908757149),(1255,968375087236792473),(1256,6369285755799394034246967420747835),(1257,2810167),(1258,1292563883072208918),(1259,16980418780),(1260,3449175),(1261,2810143),(1262,26599578080260235488083990),(1263,1139543212648243401),(1264,1292563883072307222),(1265,9150548936445525671993),(1266,9076838516396282732694),(1267,139103523545288),(1268,1117010367546597430),(1269,12654903332112488210463),(1270,75263602133733207933354120),(1271,1116998272918749241),(1272,7896075762185391259694),(1273,4464580488581832179744),(1274,1135013221050056750),(1275,14315123807345938333762),(1276,1966110),(1277,16980418748),(1278,16107700288),(1279,846779546028261515),(1280,1139547611231617208),(1281,103366643761291),(1282,106115422896301),(1283,1108019114365698226),(1284,1139516821147631770),(1285,103366643826827),(1286,6899852479376994861102),(1287,9076798002144061079699),(1288,6752183951195412414550),(1289,1062978718233223343),(1290,846779545692643467),(1291,1139547611231699122),(1292,1094504467595583658),(1293,9298280537558256320614),(1294,1135013217291862062),(1295,1139547611231748312),(1296,9187528005075795230806),(1297,1121523865061097589),(1298,16108044318),(1299,1044962120432017583),(1300,26599578080260235488075790),(1301,9335115480016474423469),(1302,1040432130981970062),(1303,1884190),(1304,1916958),(1305,1134992872366907451),(1306,8486340029205837258813),(1307,9076901567341157327014),(1308,12885426223),(1309,12886327360),(1310,2398328948755641057294),(1311,16712015902),(1312,783706608773414958),(1313,15436791894),(1314,116560246309013),(1315,297140974714950986839901093940),(1316,16108044391),(1317,1035930179346415643),(1318,136905708314808),(1319,9076640358562769608851),(1320,1058449279075721355),(1321,15704899680),(1322,129206173802669),(1323,842261651407437968),(1324,596758433233301074223644999712),(1325,1715907196183052320),(1326,1026938926702100680),(1327,135797337276502),(1328,102816753819802),(1329,37783396492999085485949016),(1330,963870386016665623),(1331,19647258443769736931311642),(1332,76171514222288910174322900),(1333,9076847545038497456278),(1334,222108664537187),(1335,16242229475),(1336,1135043453391888414),(1337,102816283836477),(1338,1697920838911410258),(1339,977373487780929670),(1340,135797739929686),(1341,1116976274834137143),(1342,2398346977998295793690),(1343,3579060207452397232153),(1344,1094503917638443206),(1345,14020088509751603503133),(1346,129207784136843),(1347,129207784038539),(1348,1441218405574565920),(1349,1139543212648317098),(1350,1139544862318485724),(1351,864757652734271518),(1352,16712130787),(1353,9335079444071958790344),(1354,1058470171407368347),(1355,999920077649698963),(1356,139104060407989),(1357,11585073225236054728730),(1358,1103514963975757970),(1359,1085497268072218825),(1360,1058449279075868826),(1361,131947905556497),(1362,1058452027854921882),(1363,247614002861624614445631684626),(1364,1135040155125456974),(1365,1693481561116835896),(1366,1139544860908855483),(1367,9150449786876590481433),(1368,133605092835482),(1369,7084252354570109820987),(1370,9076798001593969860743),(1371,1026942225639637192),(1372,1080969475833266320),(1373,130307833028746),(1374,1053964373361049804),(1375,623997044508990749949029916873),(1376,13872496542762007986201),(1377,1094477526070509718),(1378,1094477526070542490),(1379,869297544030929050),(1380,139104060407869),(1381,9335137998015148269772),(1382,9039899997201130422428),(1383,119311374540934),(1384,3579082729848245288992),(1385,12987016787981636993041),(1386,1094496769738989718),(1387,810743601982406702),(1388,9076892583234264277146),(1389,1121531563521802409),(1390,9076798001593970139286),(1391,1292586425544015904),(1392,122059885224090),(1393,10551929440923711389721),(1394,1094498968359362743),(1395,9076626847213997441171),(1396,309504657042854804172140847118),(1397,1292566082363932698),(1398,616568497505077240885111349426),(1399,16926990841650492131688462),(1400,11806479192865420607517),(1401,1139540462862344379),(1402,29319698144468883111936022),(1403,869298094524833945),(1404,1121530463204991160),(1405,1855549571292463129),(1406,134702725243050),(1407,1292586425275514912),(1408,29319698112917294823981070),(1409,8634076146573316931722),(1410,10551803340134145040406),(1411,8523395679382683443335),(1412,9076897096180008706231),(1413,1121531562716233817),(1414,129207784259723),(1415,74357535124988017478656210),(1416,11437445235497895346198),(1417,16926990841650492131721238),(1418,29319698112917294823981078),(1419,26599578080272879938953242),(1420,74357866968202067710476454),(1421,869298643206905886),(1422,9076883578784056795305),(1423,12987052816778052313120),(1424,126455515504774),(1425,8412715207792929251482),(1426,869297544769020057),(1427,10551929453568162258970),(1428,135805995450542),(1429,37782510927659966457446429),(1430,9076798002144061571207),(1431,1107986124989841558),(1432,1094477526137757862),(1433,9076640358011872919699),(1434,9335137998015349522633),(1435,74357461319975881103687815),(1436,1121523315976634537),(1437,132504104632350),(1438,1121529913046130869),(1439,1121528814205984976),(1440,8966176093294126874824),(1441,9076843046387410714824),(1442,1121530463808970968),(1443,1139547611231781084),(1444,9335174031210750705864),(1445,106115020071065),(1446,1121529911972389045),(1447,1711502556964683868),(1448,29319845722928921377816598),(1449,76473413397078220452782240),(1450,125359158263965),(1451,1589839395187032124),(1452,1058467972317143179),(1453,616568496988527867829474181320),(1454,74357498236005666428141736),(1455,11437373169657520209951),(1456,8966117537701804040339),(1457,869297544366366874),(1458,999914580024598730),(1459,1139544862318362829),(1460,16309346526),(1461,10551893412126692425745),(1462,1107986675685277831),(1463,1121530462130938039),(1464,1139516821147631786),(1465,1121502422503882782),(1466,93696068076206599713513494),(1467,36573216146123571549315086),(1468,15503966391),(1469,2271899778577775247328590166507564),(1470,74357866968201516813566098),(1471,15704113199),(1472,175934276116512),(1473,1292599617871151129),(1474,1288114707726852118),(1475,1058442130840731787),(1476,10552235715936553009183),(1477,75264709154589450182508744),(1478,1139543212648267957),(1479,9335169527061367455956),(1480,103366643630131),(1481,103366642786331),(1482,9076798001593969664135),(1483,16711999710),(1484,8744815161660094955674),(1485,9076843046387410739414),(1486,37783211921949166198521888),(1487,1121521666105114777),(1488,11806461196059701379097),(1489,9076883578784056942790),(1490,1085494518957662409),(1491,1103485275349622938),(1492,9187482970185811812533),(1493,842273747780214938),(1494,1135041812513849523),(1495,1108012517093924999),(1496,132506990485703),(1497,1139539913106366621),(1498,623996742166823858302160109778),(1499,1035908187906162735),(1500,129208119345182),(1501,9076843046386672410790),(1502,9335160520411197169845),(1503,9076838516946374041750),(1504,1121531563320475817),(1505,14020088512500852293692),(1506,1108019114163978387),(1507,5050916748228279694518374927654944),(1508,10551785325185745502233),(1509,130307027779789),(1510,98967590600800),(1511,279803768576604355822398685206),(1512,9076838516946373910663),(1513,10551929453568162258958),(1514,9187586568370605449369),(1515,1094478076094898330),(1516,1139543212648366161),(1517,9187586567820447015093),(1518,75264709168105197135134887),(1519,11437373169657520111647),(1520,1108012515215065193),(1521,133605831139509),(1522,9187586567821520969938),(1523,1121529913046352050),(1524,194068164837408),(1525,968374537145409671),(1526,12987052816778589241376),(1527,9335169527061703000269),(1528,1121523315305160857),(1529,65288783485251954930679943),(1530,309521584070535900715876286496),(1531,10551929440923711381518),(1532,16926990841650492131713038),(1533,72846340947973834312122568),(1534,9187586561223779950761),(1535,76473745654662473696542925),(1536,1135041812513890484),(1537,623997044508990752148120076468),(1538,37783211944479808718897181),(1539,37783211944479808718872593),(1540,9076897096180613046450),(1541,1121523865061097655),(1542,116009685147786),(1543,15704965174),(1544,3579064711051689263136),(1545,74961296707164984249425952),(1546,846779546028163211),(1547,819708462857895969),(1548,563003285641371677),(1549,9150404751430072582169),(1550,1058448728716075162),(1551,94018647244934),(1552,1094503917571096746),(1553,14020088505352482938909),(1554,15827815375332907941905),(1555,100067235717174),(1556,12214255663),(1557,1085467577498910736),(1558,123615100291544634567647238),(1559,1441187618913247261),(1560,102816485294234),(1561,15436529718),(1562,16107618358),(1563,869295895300276381),(1564,106115422830749),(1565,1967611635298214669523208527618065),(1566,1085482422853238959),(1567,1094503917571219669),(1568,1139544860908757171),(1569,8892393620048891740359),(1570,7121294492848293650486),(1571,9076843046387410395305),(1572,309521584070535900715809177632),(1573,8929034874177625145458),(1574,73450914551760238665187532),(1575,609139949910719278484588380214),(1576,8929066404873044705419),(1577,7121294495598012334134),(1578,103366643761299),(1579,1855536378965327904),(1580,1117028513717313716),(1581,702614870398582801),(1582,9335079444071958773914),(1584,1103514961828012178),(1585,4990044759108075033841701747089430),(1586,114912589840528),(1587,74357461329000674691858582),(1588,9298023808193931870364),(1589,1135012671898673308),(1590,98416425255046),(1591,74357904041848494076903570),(1592,74357424408490925481943174),(1593,133605831139506),(1594,8966135551548611543186),(1595,75263159357832243644145800),(1596,1134992876326101023),(1597,1040432681274695830),(1598,788210208669253766),(1599,1441187618846122001),(1600,1135039063399309484),(1601,9076838535089524097190),(1602,139103052611612),(1603,1062978718233125037),(1604,8523422700980582056135),(1605,135255299653752),(1606,11437499272096421175334),(1607,599230082293228958457462407307),(1608,1089992620221554834),(1609,9187586566722344992934),(1610,170157800514327138535910310766060564185122),(1611,129207784546474),(1612,1026926829993582727),(1613,1080993118621753515),(1614,8412584591307698462866),(1615,12617969311018801094687),(1616,609139646203506830684535799943),(1617,98967590600734),(1618,963823652342865945),(1619,102265051004955),(1620,1080966175620202523),(1621,131953609793590),(1622,1966176),(1623,12987070831177165439005),(1624,9335169527061367193780),(1625,864790096045736000),(1626,58035339234529919429312576),(1627,9076622340865188372615),(1628,12986944727638216015889),(1629,9076838540038198575238),(1630,9076892588182670459046),(1631,8486466149785069477952),(1632,9076892588182737838246),(1633,102816753819818),(1634,76473487157030168680571050),(1635,6862977020473640075402),(1636,1139539913509134509),(1637,1139539913509036205),(1638,102815948423322),(1639,102816082665626),(1640,1053964372689502346),(1641,102265051635847),(1642,12986944725439192760337),(1643,9298248963432396005392),(1644,1139547611231781052),(1645,9335151511563211866284),(1646,626471413208682846405227020459),(1647,37783211921949165929889821),(1648,1058470170803527855),(1649,1108012517295931606),(1650,74357940863269151316000832),(1651,999910180568653971),(1652,9003105606939358675099),(1653,1121531562515153048),(1654,132503232176158),(1655,1139540463399272636),(1656,1085496717980590253),(1657,1134986279256858705),(1658,41875732796355807458372374231394975911),(1659,1058467972987986059),(1660,14295900304),(1661,12987016787981905813536),(1662,1094503917571219657),(1663,139100771664029),(1664,122059884806237),(1665,9335174025712857022685),(1666,9187586561224450891945),(1667,1103511113872875695),(1668,16174653470),(1669,1139532212565377168),(1670,385054),(1671,132506923409578),(1672,9335174030111037751517),(1673,9187582055974079889589),(1674,139104127639582),(1675,3579082729848245256224),(1676,869294795721416758),(1677,100059182276625),(1678,15772237997),(1679,9335156008563756302517),(1680,1121530463204868265),(1681,1139544862318485692),(1682,702640713217220636),(1683,8006850813222590808208),(1684,119311374590104),(1685,53331750010897),(1686,79171347423262),(1687,7121276478999942758446),(1688,1585315452715008030),(1689,56630687883294),(1690,75264635363083714307678358),(1691,62128917192734),(1692,8707921672960638042284),(1693,9187586561771723751605),(1694,9187523484988258820246),(1695,9298240006267967209642),(1696,564555066033151200969620537478),(1697,1026926829993582734),(1698,1116991675178483832),(1699,9298249001915302977622),(1700,1062978719844114587),(1701,16711925943),(1702,846779546229465235),(1703,68725718106141),(1704,1761463),(1705,1135043461781430389),(1706,76171477310752275358351477),(1707,124806650757288),(1708,8412557571359201657000),(1709,68915413320611904489603206),(1710,9298249016208954138736),(1711,819684821075894287),(1712,1094496769738989703),(1713,1089995916675719335),(1714,102816283967627),(1715,1099011913835569335),(1716,609123023399700153238746644510),(1717,68915671624569631903293594),(1718,788223404419457159),(1719,8412584595156257628305),(1720,842270998262898835),(1721,9076640358562769748115),(1722,9076892561791237152903),(1723,8006783227888810475654),(1724,609135416291474911569611686038),(1725,102816283967549),(1726,1107986675684991111),(1727,9298262511619103187123),(1728,824254950485901447),(1729,842270998598623371),(1730,68915671624570731549229195),(1731,129207784284330),(1732,1135039063265132714),(1733,8523400165938068603055),(1734,1040432681274720431),(1735,122056126210131),(1736,69823878640316744065187990),(1737,2776753151791839830079889094768182106164183174),(1738,5111783788617652241584205526917300),(1739,41875732796355807495099205003278450857),(1740,1425438),(1741,106115557187614),(1742,15435964446),(1743,1990871),(1744,76171514204268461733347497),(1745,11437499272096421175318),(1746,1022419932166848682),(1747,1121521114201645228),(1748,1139513522210095258),(1749,133605092581515),(1750,16617053857906804222971016431100248073),(1751,8228072111824878903446),(1752,8412526040113959207050),(1753,98967590600782),(1754,9076626847213997572243),(1755,15705358383),(1756,1139547611231748280),(1757,616568497394396775892963934376),(1758,963872585039691799),(1759,1139544861982597307),(1760,79167052046361),(1761,564555065922452710034360025104),(1762,12987052816778924785689),(1763,1035926881885814886),(1764,1139516820946329760),(1765,8929251051358054056050),(1766,9076892584333305659542),(1767,133605092892873),(1768,52780920479773),(1769,11806208974138932191257),(1770,786479),(1771,1425504),(1772,1103504516803125429),(1773,19647110815760756311769105),(1774,1916975),(1775,1121498023584800846),(1776,9076838540036118274153),(1777,963823652343128097),(1778,117660629778465),(1780,122408351372412926619615298),(1781,117659421958230),(1782,4464580488581832212536),(1783,123315045737123898500644930),(1784,14362222678),(1786,14362001455),(1787,14362722390),(1788,74355800923858063028699251),(1789,14362173526),(1790,117659421990998),(1791,9150693078025170075814),(1792,963873134997061660),(1794,9076838540038198575247),(1795,963823652342865937),(1796,20771215915288153484462596383238602758),(1797,7895909093815544946774),(1798,1094503917302759510),(1799,10551893420373096783898),(1800,15705227350),(1801,128658297241686),(1802,152464613262206036424844822986513319297041),(1803,1396207697397170198),(1804,11437274089915626496022),(1805,8892294512816053092438),(1807,1121530463808970936),(1808,7895909072372517560347),(1809,1085485170021490774),(1811,75264709163598848795730089),(1812,7896075762190894997590),(1813,131955757334607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539828,get4 s2539828 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539828 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfc23c85d5035d 0xe64383870d0f0a 0x227c480835711e2 0x271402683f90c7a) (w 0x6be47d8813116e 0x6ba1fcc5d511ed 0x6be45b89c50b96 0x27140d785d111f1)) (q (w 0xafc67a41af916e 0x378c0d7447997ba 0x386a0d7c8f1116e 0x304a4e2c30b062a) (w 0x27142778a59085e 0xbc447f804d0b62 0x188c05949c59c22 0x2e34026868b052e))) (q (q (w 0x1cfc65c88dc8167 0x2f7647883990e1a 0xba453782531515 0xd3c34182bf1b16) (w 0x2e3427d80b317ba 0x994135883f0f4a 0x13434585b104be 0x290a059c9c51c22)) (q (w 0x2ce02680b30c8e 0x271616182c10d05 0x6bc45b80b311f5 0x1341868e228167) (w 0x12d43ba87ee97bb 0x15fc33284fb0a32 0x388c3968629171a 0x13431e889f11ea)))) (q (q (q (w 0x21d637788749827 0x28825eecbdd1825 0x23ec711872d0b9a 0x23ec5ee88f9009a) (w 0x6bc45b88f10166 0x6be07d89ae8167 0x2ce4348df10165 0x28046dc83f30a19)) (q (w 0x2f7627d8a8c8a1b 0x2a7a609c045024d 0x39c0934445888a 0x2ce6fa80b298bf) (w 0x302a58ec6471639 0x32e618c857b09ae 0x22dc4788de30165 0xaec16082e88167))) (q (q (w 0x2f161518bc49bc7 0xe3a6f3c1d91631 0x9b441f4df381ba 0x1340598309061e) (w 0xe8c1398e289c07 0x7c2701c0b31c06 0x18f4189857504d2 0x1ff430888009c37)) (q (w 0x24dc2e788ec9c3b 0x261c52489289c4b 0x292617d8396930f 0x23aa714c8c9112e) (w 0x223a716c9350b9e 0x2145e94e2f8b9e 0xe5c33786529c63 0x173c4604e338ee6))))) (q (q (q (q (w 0x10dc4764e35916a 0x1b1439c852b1c6f 0x38e644a882317a6 0x1c141cc836103ed) (w 0x14aa71dcbd30d8a 0x1b1439f8bd31a56 0x2bfa695c7050e1a 0x203445a8bd3086e)) (q (w 0x30a40438d2b1512 0x208c0418e389c7b 0xbdc64a4e3f9c7a 0x28f44d2843b05e6) (w 0x20da64ac0f91c76 0x14ac1a58743069e 0x220c6078437043a 0x327a71dc87f028a))) (q (q (w 0x1ec03f8b270a36 0x232c41c88110e3a 0x11d42808437087e 0x194c293852b0a7a) (w 0x1cac4ad873f0caa 0x1c243868d2b0d8a 0x11d617d839b0e0a 0x10dc042896f0a55)) (q (w 0x11d440688b501f2 0x21447744759c76 0x209417d80f9147a 0x11a28dc8c9112e) (w 0x11d628d84751c7a 0x38e428dc08511d9 0x325223ac4751046 0x231c4a288230a36)))) (q (q (q (w 0x27a446d892110ae 0x11d425e84bb096e 0x32560d281750922 0x211c6b582111ab1) (w 0xbac1768daf03ca 0x5bc0b8812d01ce 0x942423c689149e 0xd2c176820b03a2)) (q (w 0x5c41a7812d01ce 0x1bac367839902de 0x1a4a375c6890e1e 0x35ac35e884511a2) (w 0x12c10d8daf0276 0x211c07380f701e6 0x534198816f02e2 0x175c023404b828a))) (q (q (w 0x2346679852a908b 0x285271cc6eb0e86 0x1a244be4a158436 0x86c1a28db292fb) (w 0x23a441d825f04ca 0x293c569852b086e 0x20ea1a2c97d0d12 0x28546b48847010a)) (q (w 0x211e4be8689149e 0x86c07389b704b1 0x203441a81fb1b5e 0xdd411e83991966) (w 0x1c3c3678847069e 0x1a2452783450e86 0x1e44d2434592fa 0x7ec6d7825901ce)))))) (q (q (q (q (q (w 0x50450a8d6b069e 0x8d46b548478436 0x17c271dc27b136f 0x184424c82050aaa) (w 0xbb4475828501ce 0x38ec0fd8b3105d2 0x23844658de90e9e 0x10fc0a288ed11c6)) (q (w 0x1df4293852b086e 0x1bac39987430ed6 0x176c02386890106 0xd140238d0d04fe) (w 0x20940418e3884ff 0x28ec1a2804704fe 0x175c476427f868a 0x1d622aac047068b))) (q (q (w 0x1a24527897d108e 0x116446388230aaa 0x69464a827f097a 0x149a22cc68902ea) (w 0x155632983970cde 0x1b144ad87050e72 0x1dcc2aa466f8d92 0x1bdc4e3873f0e0a)) (q (w 0x272430b82908aab 0x141a786ed17ea 0x8414280bd0692 0x2f7c169812d009e) (w 0x1e4c07c8bd3164e 0x1e6c17d866f0aaa 0x1e543d081750662 0x325625e879f0f6e)))) (q (q (q (w 0x1eac4be88470025 0x1e8a423c689149e 0x69442387990bae 0x1e663cf81750f26) (w 0x116622c87b5192a 0x1c1453086c51711 0xbc4100839b0656 0x12f44f48823108f)) (q (w 0x11d271cc49108ea 0x69471c88c7097a 0x1ed271cc45902ea 0x38e671c8c95992a) (w 0x2b0c625825f1275 0x26e41a64c4b9666 0x312c16c81e504a6 0x1cfc3298ad30c22))) (q (q (w 0xe6c384870d12b6 0x5d417886890662 0x10dc42c88e89897 0x2b4c295856f085e) (w 0x1c344ad873f0caa 0x5d4625839b0e12 0xbba42cc1a505e2 0x44005800f0362)) (q (w 0x1c32625c6891ab2 0x97c1cd893f184a 0x4b471d4c2585e2 0xe6c38286c502de) (w 0x312c61280470106 0x12f442c8927104a 0x21660d282f102ea 0x844612c1451ad5))))) (q (q (q (q (w 0x390611c81669c7b 0x5bc0968e439ad6 0x20c1cd87050d8a 0x35141bc8e3d008e) (w 0x5d442c89231046 0x390a722c1a505e2 0x391e0a28e4386f2 0x69472288bd1966)) (q (w 0x14a425e8e369c8b 0x45c7224e378a4e 0x38e418583150236 0x391c0d24e4588b2) (w 0xc2c72287ab1896 0x45c08d8e39062a 0x54c1cb445988b2 0x1cfc3828b270a4e))) (q (q (w 0x54e37b89c70d42 0x15545938b9305a5 0x217c07c82fb0cde 0x2e4e25e83911946) (w 0xd3471cc21d181d 0x1f92723c29b1c8b 0x12f417d8e499832 0x391c5fa88929c97)) (q (w 0x1fea723c7e506ce 0x30644bd87f90b8a 0x2f7c03c826b03a2 0x15543378e4717a6) (w 0x1f743f28b89097a 0x2e4c725866f1656 0xe425c4c4bd04ba 0x2e4e1a4834d046e)))) (q (q (q (w 0x5b2723c7050735 0x109c2954e4b92ae 0x1cac39f8bd30932 0x23bc382870d0d8a) (w 0x4b41a4834f1c52 0x54c16982851c96 0x200441282fb01f2 0x12f41318b89112e)) (q (w 0x38a660c89449713 0x24da726cccf1a89 0x1e1433b4e4f8b9e 0xe6449e87070b52) (w 0xbcc42b88db04d6 0xd9c282889505ee 0x38a425b84bb128a 0x11640cc8b890ffe))) (q (q (w 0x33ec4764e2982ea 0x1c3439f826b127a 0x1ffc2828e2915e2 0x6640ba8b89128a) (w 0x10ac45a4e2988b2 0x1b3c3958bd30932 0x3e429387430e72 0x1fa443f84bd0a0a)) (q (w 0x394640688c9118e 0x4ea724c4bd1c91 0x2f4729c6930d7a 0x1f7c0e980891cab) (w 0xb4c0b8816d0fd6 0x19bc2aa8b2b17be 0x12f472482fb01f2 0x1f7417d8b2a9c93))))))) (q (q (q (q (q (q (w 0x395e25e8e491012 0x3e447780911479 0x395c44b882505f6 0x2444764e598662) (w 0x1c141cc4e5b97a6 0xd9c4a98e5a9cbb 0x25143ff88951046 0x394471480471cb2)) (q (w 0x38a622c819902ea 0x9640ec825d1b09 0x1d346c2c21b012a 0x1a245278c190fea) (w 0x36144df4e5b92fa 0x293c25e8e5b124e 0x2e126c2c97d0d12 0xd343628b8581ce))) (q (q (w 0xe646ac870505d6 0x25412c81d904ba 0x208c3ac83670436 0x361449189450ffe) (w 0x36163448a4f12fa 0x361402385d70fd9 0xd2a72dc4bd1832 0x39861228e5f8476)) (q (w 0xd2c1c8840114a9 0x175c4774e638442 0x396c6c280471ccb 0x399e2e889369cb7) (w 0xd3407f81b10442 0x1a2452782e905d6 0x7ac2ea892e9cd3 0x39ae34480ff05da)))) (q (q (q (w 0x39ac3ac8e631ccd 0x1a245278e690526 0x66472d8d85008e 0x5240d84d8582ea) (w 0x35d63448b311aea 0x5d4073895302d9 0x24da734c12d1046 0x24bc53785a30b9a)) (q (w 0x5243ac81eb09da 0x39a417582ed0686 0x1ffc1b38d851aea 0x6640ba8e5b128a) (w 0x33926bac689149e 0xd3c24b8bc3089a 0x2e4c1a480e7058e 0x3396464868905d6))) (q (q (w 0x16340fc854d0d29 0x17c4327836b06d2 0x18445e18a830ca6 0x22ec14282a1118a) (w 0x1e1439c878d1066 0x149c39e895b0e76 0x2e1467241f98a0a 0x1b3c34481f905d6)) (q (w 0x1e1439c872b0e86 0x141425e85270e76 0xda646388c90fd2 0x5d47148d75101a) (w 0x1f921b5c4590332 0x12f459587dd108e 0x29643af454d85e2 0xd2c11d8211042e))))) (q (q (q (q (w 0x2fd44b4834f085e 0x2e4c15087fd1c3a 0xbc45f446959656 0x22c2198e089507) (w 0x2a0c293852b0fda 0x5b40b780f701e6 0xc2c6258695025a 0x1fd43ee854d062a)) (q (w 0x19bc3f587f30fbe 0x153625e82f11656 0x184446284eb1acd 0x1cf44ad86530c1e) (w 0x7e418585271726 0x15343f48e510a0a 0x2e4a0fcc4bd05e2 0x4b4142854d94c2))) (q (q (w 0x3e40a98e4b05a6 0x200446484bd05e2 0x10d4138893e82a7 0x312c5f4852b11de) (w 0x54c44b83150616 0x7e44648927104a 0x22520a9c2f1097a 0x24f20fcc8c7108e)) (q (w 0x177e33b85df04e2 0x7e418a830b1a8a 0x1c343c2873f0a52 0x2bc428283670e0e) (w 0x231c4a287ff1046 0xdac178811702a6 0x7e60ba84590332 0x1cac304844d193d)))) (q (q (q (w 0x272448687050c1e 0xd241a78bf5072e 0x237a1b5c8150d12 0x205432f8459810a) (w 0x1b1422c8bd28cdf 0xd241a783970e0a 0x5143378285102a 0x116645c888713de)) (q (w 0x28340f082211b6d 0x77c52782e91086 0xdd41bc8bcd062a 0x19be344834d0692) (w 0x2142eb804b008d 0x390c5e6404b91be 0x1a56482811b062a 0x241c4be81e71975))) (q (q (w 0x237c2eb85d3008e 0x1d94423c5f10a5a 0x184434a804b0d8e 0xa141508293121a) (w 0x124434481750cde 0x19be40a87a7121e 0x19ba34ac94d02dd 0x24440ba8459028a)) (q (w 0x19be0d281f90f4e 0xa4438e85091785 0x1bb415784b90982 0xa140028b9306d6) (w 0x84096812f0262 0x2c9c5ef82d3009e 0x1b144e3878517a6 0x3e457887050e0e)))))) (q (q (q (q (q (w 0x240c198888713de 0x205448788cf1082 0x244445c87f106ce 0x86c1108a52800b) (w 0xd3417580ff0382 0x4be3448a4f1726 0x1a24248878d108d 0x24343088e5d0523)) (q (w 0x4bc1b5c2850542 0x244445c87f106ce 0x19443c38a6c825f 0x2fd428485f10ce6) (w 0x256c4868bc30c22 0xa14150878d0f0a 0x2e4c38287070e12 0x4bc178830b15e2))) (q (q (w 0x1fc41b388cf1206 0x210a097c9111172 0xbac25cc0ff0292 0xd9c1b58689149e) (w 0x11a1b5c9110fe2 0x237c42185d7196e 0x13063448149028e 0x18445fa84930be5)) (q (w 0x130414282a1121a 0x1c14362878d02da 0x4b41b582f115e2 0x20541b38005025e) (w 0x244433781990fe2 0x5d40fc88b9121e 0x199425a8ad083f3 0x1604448436b8d12)))) (q (q (q (w 0x20dc3c5449390be 0xdae1b5860f0cea 0x2fc433489470925 0x124e344885f0942) (w 0x115409d86bf0e51 0x2f458844c1817e 0x1afc38a813b0792 0x19cc29f871d13ee)) (q (w 0x291c1cc87070f0a 0x12ec1d2842b0046 0x13c2608c9f0936 0x3e41798bd3164e) (w 0xdac28084fd0926 0x397432689c70e56 0x1e1434486f08983 0x19be36287390d8e))) (q (q (w 0x1afe1d283a70935 0xb5a260c9530981 0x1af434981ad0352 0x13c01184510276) (w 0x2c9c64f86bf0932 0x1cac24980f917a6 0x17ca349ce5d138e 0x1af409d8451017a)) (q (w 0x1e14339853f0e2e 0x1afc02783990e0e 0x124c07c8bd3164e 0x183c72e872b0f1a) (w 0x1a4c25a84bb0cca 0x1a241b5850109fa 0x395209dc9530982 0x1afc02781a90042))))) (q (q (q (q (w 0x2f4c5938bdf05a6 0x271c395849301f2 0x4ec1cb87050d8a 0xd3c1ba83790277) (w 0x13060a683310692 0x1354349c46709ed 0xa640b3866500b6 0x1af606e829b057e)) (q (w 0x239a376c1c906ea 0x11c10e87af010a 0x36ec6db46f1810e 0x20de2fe87878ebe) (w 0x47406f86650c66 0x85c11c804702ce 0x70c1bc834b0422 0x53434483310276))) (q (q (w 0x124437681750982 0x7e40cc84c10d12 0x326c4c3413b82ea 0x1a243348bf10b02) (w 0x59c02d84f68ddb 0x19a4600811d0bfe 0x1ef40cc82030cc6 0x315a2ffc689149a)) (q (w 0x1bb43628847896a 0x17fc0fc492797a6 0x7e434484910d7a 0xaaa2ffc34f0332) (w 0x47406d8665106e 0x85c11c804702ce 0x17fc0e481c30422 0x5d40fc84c10d12)))) (q (q (q (w 0x4ee09d834f0696 0x223a260c4a10dd9 0x84410b80470ba2 0x14ac21f8dee8bff) (w 0x102433846bd8a4e 0x12dc6f7871d0a52 0xbdc1cd48378976 0x4ee0a2813a948f)) (q (w 0x289440f803b1b39 0x11c2e8881c94db 0x11a541c211042e 0xec6004b118ba2) (w 0x28fc51786630cd2 0x198a5c2c6891462 0xd2415f8c57947e 0x1a240a28b8506ea))) (q (q (w 0x2c9a09dc13b03f2 0x217a5c2c0f913c2 0x3e434745ff8bfe 0xde41cb885f0e0a) (w 0xedc03b468f869e 0x59c11c80590f7a 0x8e6142868f0696 0x84593804f1ca9)) (q (w 0x1cac5e98bdf0d7e 0x1c1407c86c5138e 0x1a3c1cb885f035a 0x8e41a4834f06f2) (w 0x5340ba8331028a 0x514720834a835b 0x46c0d68ca306f2 0x4ec178831f064e)))))))) (q (q (q (q (q (q (q (w 0x34fa09dc19903f2 0x199433485fd0b02 0x16044c341ad8d12 0x1a243348bf1035a) (w 0x19a42e48a1a835b 0x1ce42e9852b096a 0x33cc0428bd30d8a 0x7e4344817511de)) (q (w 0x225c41281990f6e 0xde41a4468f8276 0xc9c08d823910ba 0x51434782f1063e) (w 0x7e40ba813b104a 0x97c6ac411b8332 0xbb463d81d908f2 0x5b404180e7008e))) (q (q (w 0x4b43448a4d02de 0x7ac6db413b8542 0xbb46b58047042e 0x3fc0ef897d0016) (w 0x390c6ac42398d12 0x46408e82ed03fe 0xc6452686650cc6 0x390c005411d8d12)) (q (w 0x59a347c68903be 0x356202cc34b00b2 0x6d402c83790406 0x300406f8c0b0d1e) (w 0xa84149811d1afe 0x1a2418c8a4f149a 0x7fc00781b280b3 0xde408c80ff1816)))) (q (q (q (w 0xd2417582e906ea 0x29340a28059069a 0x1a240fc8319149e 0x269208dc11b00b3) (w 0x18745224c9b8106 0x33963448665024e 0x37744728533192d 0x325e5cf85d70baa)) (q (w 0x19942fe85a30f0d 0x29346b68047192e 0x9740234d858d12 0x361401b8ce5192e) (w 0xd0c3448a4d0f7a 0xfc06782ab09da 0x325c0e181ac9b0b 0x29346c28263008e))) (q (q (w 0x33c15583430d12 0x6b606782ab1316 0x325e24c84250fd9 0x1b244a989d906ce) (w 0x128407c8b27162a 0x6b415f8665096a 0x5d40a48689025a 0x6b60fc811b034a)) (q (w 0xe426c2c787008d 0x38a61a38e09847a 0x10a4720c3670fd9 0x2c9c49389850cde) (w 0xd9c1b54e4b81f2 0x2c72587e51cab 0x39763448a4d046a 0x173c3fb85330ff1))))) (q (q (q (q (w 0x397428287ed0ba6 0x3976344860d036e 0x293472582350015 0x14c46c24e4b8d12) (w 0x36160e18211042e 0xd9c3f28e4b0e99 0x387c3fd4e4b86d6 0x174c2e48c010fee)) (q (w 0x1d343f6800b0dda 0x29346c28e4b0a0a 0x13ac0a38e5d0d12 0x392e0968e2900c6) (w 0x19bc4ec8505192d 0x3e45938b150d92 0x2d3a64bc4b50942 0x173c218866516f6))) (q (q (w 0x12d425d84b70b92 0x1afc29387f30fda 0x276439c836706ca 0x1b24362866f0f0a) (w 0x3e459389850d8e 0xb2462f4b4f8d12 0x325c337866502da 0x1f944168367007e)) (q (w 0x11a62fc689169e 0x175c3fd8c9784d6 0x397628287ed0b92 0x392c0a4814718be) (w 0x4b40fc8175035a 0x33920d6c11b034a 0x15942b6865b0072 0x286a32dc6890bfa)))) (q (q (q (w 0x199433184b5179e 0x11c0ea89310cb6 0xd0c16b81d11ada 0xfc0968689050a) (w 0x24c429989388cb7 0x286a5e7c5d30b9e 0x2c5424c8435078a 0x196c5e7860c98bf)) (q (w 0x1b2434e80f90d12 0x196e477812d164e 0x2c540ea84351435 0x198c6b684b5008e) (w 0xb5c15f81d10cca 0x1a2414283430556 0x387a50dc897025a 0x1bb4498893f1802))) (q (q (w 0x361442e85d30b92 0x1bb671488ef0d12 0x199433184b518bd 0x87443d4bcf8d12) (w 0x317e2e785d71272 0x286c3768bcf15fa 0x51c47789bf0cb6 0x1a744ec814909d6)) (q (w 0x225c07c8b270d92 0x4b40fc8175035a 0x2c9a0d6c11b034a 0x22c1ed465b92ae) (w 0x5bc0ac852901e6 0x1b14360873f02da 0x12dc38287070e1a 0x2cac57880150976)))))) (q (q (q (q (q (w 0x20b4441850506ce 0x222441588810fca 0x4b40a481470cb6 0x5432d8896802b) (w 0x4b40ba81ad05e2 0xec51740158236 0x1a2462b403b9462 0x28fc0f18526835b)) (q (w 0x183c33a87890e7e 0xd9c6a78689035a 0x2e720d6c8250fba 0x1b400180d7056e) (w 0x1c5c1d686a90d66 0x55c0ac85290816 0x1c3411586c10e7e 0x328c25d84b70e0e))) (q (q (w 0xc7c1938b2b15e2 0x353c1b381ad05e2 0x203c40b88250fba 0x4b40d280a3002a) (w 0x46c0fc810d02ea 0x14fc34d88368007 0x1e14337867106ca 0x12d4332860f0d8e)) (q (w 0x1a2436287390a4e 0x1a7417b82d2802b 0x1d3200ac6c9002a 0x2c443fc406d8436) (w 0x1d5206bc2170422 0x2f6c332844d096a 0x1ef20abc6890c3e 0x2440238ccf04c6)))) (q (q (q (w 0x29341b0801517a6 0x1fac14280f90d12 0x333c02341598fbe 0x5641b541ad8122) (w 0x2e4c0acce550fda 0x394a0abc0f902ae 0x520f1c08b011e 0x78c0b88aef05e6)) (q (w 0x2e4c15582850162 0x1f7c3f580f90662 0x1ce43958c9e8163 0x12d40f18527017e) (w 0xafc00a866517a6 0xabc07c8689050a 0x10ac25a8b50802b 0x19bc3328bd30852))) (q (q (w 0x541a4834f058e 0x1fac3ef87ed0162 0x2d3c07c86890662 0x2c60ab80159caa) (w 0x387a0abc4290a55 0x1fec3fc80471a0e 0x17242e785d70fee 0x8746b642b78ba6)) (q (w 0x5d472e80b086c3 0x7e408d81a50006 0x223437188908163 0xd9644185d30b92) (w 0xdae3f283670a0a 0x46c0fc81750162 0x1ef406b834a8163 0x2bc41cb87f5069e))))) (q (q (q (q (w 0x3e416989c70e0a 0xd9c1b240d7850a 0x2e4c06b836a86cb 0x2c4178831f064e) (w 0xc08d81f902ea 0x183c25a8c068163 0xf6e34486630cd2 0x172c47286e311d1)) (q (w 0x1b8c517440b8baa 0x5d43ee836713f2 0x102e2eb840a8cb7 0x87449985751251) (w 0xaec15f834b0cc6 0x196c0fc46a98d12 0x1982359c0b10236 0xd9c5ce860f147e))) (q (q (w 0x1b0634481750fba 0x25ea371c5050fb9 0x1b8c35946ed83a2 0xd2a058c11b0162) (w 0x21ea359cc5f1c12 0x173c2eb834d0d52 0x1acc62f85d30b92 0x6b447746a991de)) (q (w 0xa1441287178cbe 0xc7c1938b9310ba 0x1aa60ba86a905e2 0x2bd23c4cadf17a5) (w 0x20de1df84bb0866 0x2c4354c6a9112d 0xe0fc811b0006 0x29340f3826b08f1)))) (q (q (q (w 0x25f442240b18d12 0x1a2452787ed0e9a 0x2c4205804690f7 0x39c17582ed0542) (w 0x1a2418c866f02da 0x21ec1b38505025a 0x211243dc3190292 0x21ec40881491ad2)) (q (w 0x1a2418c8175034a 0x293c4be806c90f7 0x464414406d8d12 0x1a241508b9305d6) (w 0xfc5f94a1b8632 0x19946bf848d036a 0x2b7e3448319149e 0xbac16381190cc9))) (q (q (w 0xc643448b930692 0x1fb403688449623 0x1b61a783670696 0x1d342e78e630ff1) (w 0x2c412c4b4f8fda 0x1cda058c0950436 0x2b7c2e9811918f6 0x11c4be80b11076)) (q (w 0xc6452781750816 0x25f40234b518d12 0x1a2452785d7169e 0x6945a885050fda) (w 0xa4c50d831900da 0x105a036c87b1622 0xbb433181eb04e2 0x77c00584d71802))))))) (q (q (q (q (q (q (w 0x5244df8adf01fe 0x293c52682a10526 0x26fa43dc6890632 0x293c17580ff0292) (w 0x21ec03686890632 0x23ba43dc06d034a 0x2c44359c2930d66 0x46c001806d10f6)) (q (w 0x25b45e9400383f2 0x46e21b80850a52 0x32cc0418ccf10c5 0xbc418f83270cbe) (w 0x15d4585487b90fe 0x1ce445f88c30a56 0x2f4c36285d30b92 0x21ec45a8437010a))) (q (q (w 0x21fc0a28689050a 0x230243dc80d0f3e 0x22d42e78a3b043a 0x6640a2887b069a) (w 0x31a41a5487b82ea 0x28ec460821d199e 0x69250dc8b50b9e 0x9ac461487b90f6)) (q (w 0x22d42e48a3b15bf 0x2d3e2e48ade9617 0x32ca5a8c5811185 0x2c2c43d41ad835a) (w 0x32ca5e7c00303f2 0x7fc0a0844b1c86 0x3fc6058665106a 0xbac1748119022a)))) (q (q (q (w 0x1a2418c8a4f117a 0x35ac2e28b50822b 0x20d402f80671182 0x37c60584f70d1e) (w 0x4746bf8c01153a 0xc6452788bd028a 0x45415082930d12 0x2f3c0fc81a50922)) (q (w 0x25f451d405f8006 0x1a2418c8a4f106a 0x4540a48a1a822b 0x35ec33741158332) (w 0x4b441a816d00c6 0xbac58880e701fe 0xc645278175022a 0x1fa4282880d0d12))) (q (q (w 0x17c08ac8c90332 0xe0fc8003179e 0x2b3a02fc69d1c2d 0x19a42b58259006a) (w 0xb5c2ba821d03a2 0x11c483890b1212 0x174c2e485cf0d3a 0x2bbc36482f10bae)) (q (w 0xa1446f808517a6 0x1e9c34481750922 0x476443881501f2 0x24242e282651215) (w 0x326c5e68047043a 0xd241a7837506f2 0x3e408e8145069a 0x7e40ba8815034a))))) (q (q (q (q (w 0xc3d388871172 0x1a3e135890a823b 0x375402388df0b92 0x476001811d1437) (w 0x210a02cc1a500b2 0x3754023897d0162 0x1a2418c8a4f0542 0xbac25c8b108163)) (q (w 0x1a2418c8a4f0162 0xc02c80b18332 0x1e02001c11d03f2 0x2f4c2ba86c5108e) (w 0x220c47288e90a0a 0x175c2ea85cb0fda 0x11c0438e650d12 0x17e02f86c880b3))) (q (q (w 0x1ec208ec39f0695 0x2a8c39c87a319f6 0x2c9c4c282690d8a 0x1cba0fcc0f9025a) (w 0x19942b684b5077a 0x261c14d82bf0a62 0x9a4129821d0f7a 0x1a24526834b04c2)) (q (w 0x5d40fc839f04b6 0x9843de41f981f2 0x1a2452687ed056e 0xafc33242b784b6) (w 0x14140fc84a10926 0xadc12d819f0d12 0x28720fcc19b064a 0x7e4249c8ef0b92)))) (q (q (q (w 0x66c0ba80590492 0x9a402341f9833e 0x27e4397c5d70973 0x7e60fc8811108f) (w 0x1e8c39c85051c6d 0x175c36287ed11de 0x26160438c2917a6 0x38dc29384bd0f69)) (q (w 0x173c2e288e8943b 0x4b4378811c8b8b 0x2f4c59382690b8a 0x4760ba87430d9e) (w 0x1bc63ff8d2517d9 0x14144a28cf317d9 0x314a378ca1d0de2 0x4b410e834b04c2))) (q (q (w 0x1e6c4418b6b181e 0x1bc43a1811d0d9e 0x66c0ba8985008e 0x208208ec1f9033e) (w 0x298e40f8a6d14c6 0x298c536c2691b31 0x209441186e3097a 0x66c0fc811d14c7)) (q (w 0x171455187ae823b 0x14a41a38269043a 0x1b143378739069e 0x4b41cf834883f3) (w 0x14a21cfc175164e 0x1b140fc873919e6 0x22342ba889083f3 0x220c3c085d30b92)))))) (q (q (q (q (q (w 0x5d40fc839f0942 0x7e6192819f0d12 0x1fb42e482690ff5 0x19bc28284928cdf) (w 0x5d402c824903f2 0x16608e819f0336 0x28920fcc3f70091 0x3434023898304d2)) (q (w 0xcc402c8d9b068e 0x26140234059823a 0x1dfc0968e4487ef 0xe7c4f4879b1106) (w 0xfdc37887430d9e 0x16453181750922 0x1660cf819b023a 0x2a8c3d184350f61))) (q (q (w 0x9bc2c08d58823b 0x2b1a1fbc781073f 0x112c0074493846a 0x47425a83f68897) (w 0xbb21fbc5290a4e 0x2dbc331811903fe 0x364c1a786750c1e 0x293c2498d5903be)) (q (w 0x19be3448311149a 0x4c0438c99008d 0x4b409d814902de 0x1cec36787850cde) (w 0x67c0ba83f70e86 0x1a241888a4d149e 0xadc422413b8526 0x66c09d85050fda)))) (q (q (q (w 0x175c4fa413b8622 0x4ee149813b11de 0x2dbc0ff844b0361 0x281408c80ff0f02) (w 0x293c09d82eb05d2 0x1a2402c8311149a 0x350c023413b8006 0x239215bc0790106)) (q (w 0x112e2eb83f78baa 0x36440ec866f808e 0x4b417684931ab2 0xadc0b8816f01ce) (w 0x245215bc2930d12 0x15144718b430ba6 0x37823c0c5430766 0x193c3d680470a5a))) (q (q (w 0x12f42e985d70be2 0x1ed43d187b319ae 0x1e344ad8781056e 0x1d0c39c873d0d9e) (w 0xa1434484910de2 0x86c0d842b78542 0x21c0968047069a 0x1d0c367817102da)) (q (w 0xbac07382e90de2 0xbac07f89858d12 0x66c0ba813b056e 0x1a241888a4f033e) (w 0x201a09dc00300b2 0xa4c64e8b3b0432 0x3fc60f42199032 0x8641758349068e))))) (q (q (q (q (w 0xc44527813b1b36 0x4ee00180590d12 0x237a403c2691215 0x201c02348198ba6) (w 0x237c403c5d70b92 0x15942be8bcc93eb 0x27d2531c533013e 0x294a001c0030276)) (q (w 0x2cee108813b842e 0x17244854b51979a 0x36dc2fe8e1e979f 0x14c434487870ebe) (w 0x85c02386890f0e 0x13023c3c1c30422 0x249e04184c1924e 0x1afc05f81a91ca5))) (q (q (w 0x3e45938c9f05ae 0x1d0c37c86cf0942 0x12d429387390e56 0x1fc03d82030cd2) (w 0x15f42b54bf38d12 0x1ef45f984c0980f 0x293414283310536 0x1282260c7870d12)) (q (w 0xafc33284b50f12 0x293404189270f7a 0x15643a947898d12 0x1fc03d80bf0352) (w 0xb5c64f86bf0932 0x1cac5238bd3164e 0x1ce438786cf0df2 0x128429380f90e86)))) (q (q (q (w 0x12245d64753896a 0x13043c487530cca 0x13ec3c382850d12 0x173c3d744c1829a) (w 0x1e8c2eb8047043a 0xd2c0ba887b0982 0xc0d2815d02b6 0x11d425e88ec8983)) (q (w 0x69400184fb0236 0x11a08dc4c102ea 0x46c4f48e3f1c72 0x56c1a581750922) (w 0x130400181a502ba 0x12f417d86f28237 0x232444b894501f2 0x130408d8c9488eb))) (q (q (w 0x5414d81588237 0x560cc81751616 0x5d400a836b10fd 0x46c27084fb0332) (w 0x66427086a90006 0x393a00ac0030236 0xaec1a58159843a 0x2e2447682631c9a)) (q (w 0x46c0cc8e5109c2 0xdae0ba8003002a 0xdac0238e570689 0x46c0cc8e510662) (w 0x13ec142801508ea 0x11a00ac1750006 0x39441988e491712 0x387c15f8cec8237))))))))) (q (q (q (q (q (q (q (q (w 0x207451285cd1036 0xcc468680471306 0xdae0ae815b0696 0x66432d4475834a) (w 0x209400184fb08ea 0x345a23ac015101a 0x11d441184bd05f6 0x5d400a880d1012)) (q (w 0xd2200ac00309f6 0x2c2a23ac15d02b6 0x12d427d817515a2 0xd3c0d286890cca) (w 0x2e4c0e48349159a 0xc00a847509c2 0x175c0ac80468983 0x11a08dc11b11da))) (q (q (w 0x46c4a28b891cb2 0x6940ba84c11ca2 0x5423a84e1069a 0xbec5ce411b8006) (w 0x202432d882314e2 0x46c4108825101a 0x7241a78acd0c12 0x13742708b930692)) (q (w 0x1a240ba801508ea 0x391a00ac00309f6 0xa1407c82d3138e 0x5740ad834b0bfe) (w 0xc0ba81a510f6 0x54193831f05e2 0x197c0d688b48237 0x1f9206bc28501ae)))) (q (q (q (w 0x35e06b887f06ca 0x35c44b871710b9 0xa1408d819909c2 0xbc400184fb02ea) (w 0x35e00a8327063e 0x35c23a84e11725 0x35e00a8003063e 0x35c15c82010655)) (q (w 0x98c02340d7802a 0x11d4270854c8237 0x2a0c1008ca282b3 0x6b60ae815b0696) (w 0x2cac25e86c11045 0x209440681ad0fba 0x47c0ac82b901ae 0x13ec0ba801505e2))) (q (q (w 0x12246bf40158006 0x7fc11a8d5881af 0x1994331811905da 0x1a2432683191916) (w 0x5741a5801501ae 0x9fa08fc00302b6 0x28540098759097a 0x1d0c50e41ad92fa)) (q (w 0x12f43da80830dd6 0x5d413f879886cb 0x231a260c199002a 0x13ec26084bd06ca) (w 0x5740cc81ad008e 0x6b60ba8003002a 0x38f410b8e67008d 0xd9614989231a8a))))) (q (q (q (q (w 0x21642938cd712f1 0x13ec0ba8365097a 0x5741a581990526 0x45c178800302b6) (w 0x47c15081ad062a 0x23021b2c015053e 0x32d410b80470ba2 0xd2c14983651966)) (q (w 0xc54001815b02ba 0x5414f811f035a 0x540368114823f 0x5427086b3034a) (w 0xda208ac003023e 0x540ba81ad9aea 0xd9608a811f034a 0x1e1439f85df0a51))) (q (q (w 0xd9c57887070e1a 0x351446389450ffe 0xbc408b831502a6 0xa4c27d817506ca) (w 0xc08f81a5002a 0x2c440d64115822a 0x11d40ac81a509c2 0x540018175022a)) (q (w 0xc641b5806c822b 0xc00a880d104a 0x13043ee4117822a 0x2f0c329836705e2) (w 0x1cec39e878512b6 0x208c53884bd0a4e 0x5d41508821022e 0x2034412801509f6)))) (q (q (q (w 0x35d208bc003022a 0x11d40ac81a500da 0x454412880d022e 0x105a00ac003002a) (w 0x135c1cf82ed1b22 0x19943318a4d0232 0x862036c3110d12 0x5d406b806d056e)) (q (w 0x124c3448a4f033e 0xc44001819b09c2 0x1992036c01500b2 0x261434486cd0cfa) (w 0xd2408c80ff1b36 0x124c03682eb05d2 0x16418884e1149e 0x5d400a819b033e))) (q (q (w 0x2eb200ac0030d12 0x298c3df8e1f0906 0x294c2e589071216 0x1a7416b81d103aa) (w 0x21ac0418bd30d92 0x3e414289050d12 0x24242e788de80b3 0x2cec02c821d00db)) (q (w 0x6640ad834b0f4e 0x5440a817502ba 0x286c0d240598006 0x2d4208ac0150107) (w 0x1641a58a61064e 0x5408a815d02b6 0x79450640598006 0x3754176834b008e)))))) (q (q (q (q (q (w 0x69408c815d02b6 0x35c18c80b10cca 0x1a2402c8887053e 0x1e9a02cc003002a) (w 0x5d400284590332 0x29444844005802a 0x17c411c858d1086 0x1e0c36386710eca)) (q (w 0x205448282910096 0x12e3d3890f0c22 0xc545e68e3d0275 0x6640ad834b0096) (w 0x241427d817502ba 0x12c270812e8097 0xa8414f8293121a 0xa1402c890f000a))) (q (q (w 0xc00a891102ea 0x1423a8082800b 0x544fa8003002a 0x120c1f984da8007) (w 0x252a002c6650cc6 0x23a200ac5810afa 0x1662eb804b8b96 0x239c041c5c91265)) (q (w 0x35e02c80468163 0x45653d8c1b0f81 0x45e53d8aaf0f89 0x124432c80ef0f75) (w 0x4be2e787d2823f 0x85c2dd413b8f92 0x6b66ee804682b3 0x387c60584851afd)))) (q (q (q (w 0x85c6b542198aea 0x239410c83171b66 0xa4c6ee85d500b2 0x2440b84291828a) (w 0x1f221b2c0ed056f 0x1a245b643698bae 0xe7e0078db086d7 0x1a24314831f0cc9)) (q (w 0x59c2db8076882f 0x8ec00680db044e 0x116602886870556 0x11d613882770f79) (w 0x12163878b810dd5 0x130649e85b1126d 0x312a2a6c3bd17c1 0x1a2417583150616))) (q (q (w 0x1f8c22c83488b1b 0x33fc28b837d028a 0x2b42f44459834a 0x16447285750b62) (w 0x177e2eb8ddd0baa 0xd1a2ffc9db17a5 0x13841a4465b900a 0x247c6e546718d0e)) (q (w 0x355c1cf859a8d53 0xc2ef84588d67 0xdec72f4459808e 0x172c2d888e88d83) (w 0x105a375c5d71bba 0x1e6a2abc7e30aae 0x89a379c7b505f6 0x1b0427b80670b2a))))) (q (q (q (q (w 0x1a141a486870a72 0x33fc28b837d028a 0x1c5e37580468a73 0xbec25e80ad14b1) (w 0x5d42eb888311da 0x28ec023871700b2 0x1c5e07c8a3c815b 0x237c44389ef0122)) (q (w 0x69405688151172 0xc0ba84590a72 0x165455d40ad808e 0x1a1c54e84f700ce) (w 0xdf40a2868500a2 0x167a1beccff0a2e 0x6c417444598802 0x1e0e005800f0ea7))) (q (q (w 0x293c1be85df0349 0x124405686890632 0x32c23c3c003008e 0xd243de82a10d82) (w 0x1e261bd86c193f6 0x1e6627086eb0d0d 0xa8414986eb1961 0x1ebe02387990692)) (q (w 0x1643dfc2771b65 0x21661bb88058bae 0xc02387af06f6 0xc3c38539034a) (w 0x1e6436040ad815a 0x1e1e0e187888d83 0x2b43c4c51f1be9 0xdd45d340ad808e)))) (q (q (q (w 0x16413888048f33 0x140c27f871c90d7 0x16366ac858c90f7 0x249e1ab80f91935) (w 0x172c40f8d090cad 0x1e8c49388ee9267 0x175c493c883113a 0x24de0ba8d0d0166)) (q (w 0x1a1c07c834f1935 0x175c37588830f46 0x5d40d289798a2e 0x24cc4c2c9370166) (w 0x24ce0568047126e 0x102a49bc5d71139 0x175c47787ed0a0a 0x177c49b8a33141b))) (q (q (w 0x37540cc804702ea 0x177e0568933008e 0x205425e8d2b1511 0x5d404388230f26) (w 0x2cc02389851012 0x2c122efc5df015a 0x1fb41aa87ed12a6 0x30a407c89370bae)) (q (w 0x66468689338166 0x2b402381750bbe 0x254c0b745df9476 0x78451587bc930b) (w 0x18cc28985bd07fa 0x2e7c17682eb1a7a 0x302c5a0811909aa 0x239465c85751c3e))))))) (q (q (q (q (q (q (w 0x175c6ee85d500b2 0x13563448319149a 0x9ea50ac5df008e 0x72413d4a1b8406) (w 0x2876341862f038a 0x1acc512c1e11631 0x1a2450e838b0712 0x1bec12683388717)) (q (w 0x5bc61686bc943b 0x1c3407b86c50e7e 0xd5c1c38c9b0e0a 0xc54299838a9457) (w 0x2e345d98db31a72 0x28ac47786eb0a2e 0x5d40d280870f46 0x1a243c085df126e))) (q (q (w 0x20e446580591bba 0x12f42ea88e511c2 0x285402385d711da 0x29f21c5c0ad0166) (w 0xd544a9816f049a 0xe2c0cc87ed194e 0x11c49b81750bae 0x14f432740ad815a)) (q (w 0x2b46ea438b8a82 0x2b651d8d99008e 0x2c622efc29714dd 0x2d1c69c86b31ac6) (w 0x1a242d88bb3171a 0x28561aa8952926f 0x29ca056c51f0159 0x1c1416b8399050a)))) (q (q (q (w 0x291e36486c50d3a 0x1d12531c5750cd1 0x252c3af8a5117a2 0x1a1a539c689149e) (w 0x294439b4a7b89f6 0xa4c10c82391252 0x17542e58a730692 0x293452780470ba2)) (q (w 0x159210cc6890632 0x2cfc2ba8ddd0b26 0x23b4472842f023a 0x7440ea834b03ee) (w 0x291c1a782b505f6 0x3e45e98c9b1bb6 0x232c0c486891106 0x1e8c04388e11072))) (q (q (w 0xba40f08db283ab 0xa44472837506f2 0x11c34485d50432 0xdf418c814511c6) (w 0x8663448319149e 0x12f413f83151c75 0x75410c88ed0a72 0x237447187a3028a)) (q (w 0x149a0eac189008e 0x10fc43d871b096e 0x7dc34d81bb0876 0x1ce41af836305ee) (w 0x3e43628c9b1bb6 0x1e8c3f6888317a6 0x232c41c88e1010e 0x754023818911ba))))) (q (q (q (q (w 0x30045ec896a83ef 0x19a45a08dd9096a 0x239465c85751c3e 0x1a246ee85d500b2) (w 0x11c24287430632 0x1bac56442198312 0x258c36287050732 0x13ec4b5843f10f6)) (q (w 0x23b471b86f1097a 0x1fb424287430432 0x20e447080870f46 0x7540fb88dd1196) (w 0x1c5a0eac189008e 0x272c5ef41f78312 0x16c413886b28433 0x199420f8b9e8473))) (q (q (w 0x1a243cc816302be 0x9fe06e831f06ea 0x62410cc2190735 0x135c5a08c008523) (w 0x15d43448e1f0cd2 0x51413f886a856b 0xd9c477427f91c6 0x21aa1afc7ed141a)) (q (w 0x238c13f835f0aae 0x7dc127829084ff 0x62413f88ed05f6 0x11c056888311ba) (w 0x1a245e8436383aa 0xdec10a834a86fb 0x398410b859a890b 0x4842438a448aaf)))) (q (q (q (w 0xfc07f836b0252 0x3c6ac8da88253 0x35ac10a8db28e2f 0x2a3cccbab11c6) (w 0x2eac34481df136e 0x1e6413b8058936f 0x1a2452789b71076 0x2dfa3ccc14511c6)) (q (w 0xc546b58db3042e 0x5145d588e30f32 0xdec3604799808e 0xc6418588ed02a6) (w 0x3fc0ef81290b1a 0x20ea094c8e30d12 0x7520a9c149028e 0x2b4023818904fe))) (q (q (w 0x1ebc242885884ff 0x20ec13f88ed1cb6 0x4a40a98689149e 0x7541b188dd0f32) (w 0x9fe05680470312 0x12f43c38b2b11dd 0xc5418588ed1b66 0x54c13f82f10632)) (q (w 0x23743cc87ed0252 0x11c05681d506c6 0x370a094c8450312 0x1ef20eac00b0022) (w 0x249c023427f857e 0x254c59343638312 0x227444188ef06ae 0x4b409480b30312)))))) (q (q (q (q (q (w 0x1146898664890b 0x1b063448c77173e 0x387c06e82c702c5 0x13ec1388ddf056a) (w 0x377447283570816 0xd8c02c889d11de 0x62402380ad0baa 0xad624281290166)) (q (w 0x145c4bc8b8d10d5 0x6240238ddd00b2 0xad409483638166 0xeec2bf8668856b) (w 0x19a2205c689173e 0x37cc0b044858b02 0x211415a478782ca 0x1e6650d85e8856b))) (q (q (w 0x32e42c187bd03e1 0x160e3448319149a 0xeec06f848902c5 0xe3c60586650b06) (w 0xc6452686c1173e 0x15d422545838d12 0x12d402c8c0b0f5f 0x11c04387a31456)) (q (w 0x238441c88cb0312 0xfda42cc8ef113a 0x50c09f883b06fa 0x12c023437d8632) (w 0x144406f81608097 0x2934205804a87ef 0x592025c6890632 0xfdc0258515047a)))) (q (q (q (w 0x12e023807306fa 0x50c09f81df0379 0x293436085831b66 0x482039c6890632) (w 0x77c01f800b01ba 0x50c09f883b01fe 0x1cc28a80750f0e 0x2cc05688590096)) (q (w 0xad418c8a4d0252 0x1ef43c1403f8d12 0x24dc6ee404b8d12 0x1ce3448a4d00b2) (w 0x2b60a1813f1075 0x11c01f851700e5 0xfe15a83190252 0x4fc039c1b50ea5))) (q (q (w 0xfa0b2c6890286 0x2854593403f908a 0x227465388830fda 0x2cc02385d70312) (w 0xd7a15ac03f0252 0xd7e02385d70312 0x329c3f68a1502dd 0x21c0c485d7113a)) (q (w 0x18a470f437d808e 0x1754435805911ca 0xc641af837d0bae 0x4a4023803f056a) (w 0x15541278bde807f 0x23b425e82fb03ee 0x6242eb888311de 0x24cc1b180b3008e))))) (q (q (q (q (w 0x26120fbc189008e 0x287438242b58312 0xad60c48399056a 0xf5c1afcc2d1bdd) (w 0x2b444d28499011a 0x1cfc4b587050e56 0xd5c0c483990e1a 0x6ec106833486c7)) (q (w 0xc0c18282eb050a 0x37b2106c68905e2 0x30b46f7820d07ba 0xd8c07380f70d2e) (w 0x4dc37d873f12d6 0xad4382870d0272 0x12f40c4839915a2 0x3214343420d86ae))) (q (q (w 0x1e62181c34f06aa 0x2e344b58805085e 0x13ec653873f1766 0xe6456882b50e1a) (w 0x227402c8ddd0312 0xc0c02386eb0bae 0x12f410688ef0dd6 0x232c41c88e111da)) (q (w 0x2cc02385d7113a 0xfe094803f03ee 0x4a62c683151b21 0xfe6eb851f007d) (w 0x19920fbc315177d 0xfc6cc420d9afe 0xad63448e04807f 0xc0e34483270909)))) (q (q (q (w 0xd8e18f861f0cc9 0x23b21bec375107d 0x1d321fbc88305f6 0x102e007800b0022) (w 0x3c00580110e89 0xe3c1218160890b 0x166c11b8d3882c3 0x181415386068487)) (q (w 0x9142cd42a78d12 0x14462ea8862871f 0x13da2aac61f0cc5 0xfc51d4583889a) (w 0x1b0626f8686807f 0x1fa23a9c5990486 0x1a240fb478382fa 0x1e1e11a839e83ef))) (q (q (w 0x3923ccc51f11f5 0x4cc0b74805870a 0xe141c08d5690b3 0x24ce1d18275124f) (w 0xc8418d826f1aad 0x61c3c849339266 0xe0466d493782fa 0xb1c30349538392)) (q (w 0x20924bcc6890576 0x1ef445249b798f2 0x4402548a58d12 0x7140e4827c941b) (w 0x24dc62d87929437 0x28ae2e488aa943b 0x90a523c51f0f49 0x24cc3a94a518a8e)))))))) (q (q (q (q (q (w 0x2d7439b49338b62 0x17540058011001e 0x355c12185470bca 0x8f402386891696) (w 0x88c472424384ea 0x7c14385d511d6 0x220c47788110fda 0x2274465883911c2)) (q (w 0x90c50e85d7008e 0x9e413a83a30d12 0xfc0d68933008e 0x11c02c80471baa) (w 0x90e0be8b048447 0x249c47582d10d05 0x1d4c13a852d0a66 0x3852168c89d0b62))) (q (q (w 0x149c2398409045e 0x19d433b83390a52 0xb44477835d0a0a 0x1bf43b287850e72) (w 0x23940b786c70d8a 0x20443f68ca70f46 0x227446588e11106 0x175c2e585d500b2)) (q (w 0x66c0ba81ad0b16 0x11c111819f010e 0x88e0238dd5007e 0x175c168c26f1b65) (w 0x88c18d8321008e 0x1d12111c0d7007e 0x1e8a204c7370b8e 0x1e22499c811030e)))) (q (q (q (w 0xf6c0094a738006 0x2f34205885d0bca 0x1acc0058011001e 0x2c9413c834f06da) (w 0x9bc1918689149a 0xc6fa43db84ea 0xc8c28f83db0746 0x1b3c0b78d0c87b7)) (q (w 0x1acc15f86708817 0xdcc2d8868313f6 0x6b4111827504de 0x25b43784671807e) (w 0x147c41f8bd31507 0x366c6298bcd126e 0x29cc1d1493786da 0x2c941ed8671126e))) (q (q (w 0x9e413a826f010e 0xfc02381ad0446 0xf6e0c387aa8447 0xc6c338c5d71b65) (w 0x11c13a826f0446 0x13b468e4223807e 0x1bc446e4937954a 0x11c111805894e7)) (q (w 0x16c449387528447 0x355c52887bc955f 0x5c2528c2bb047a 0x175c40888dd1506) (w 0xf6c0254a83810e 0xc4450e8b4b1636 0xb1c70f8a828097 0x12c2eb8db31696))))) (q (q (q (q (w 0x12e52a831104f2 0x37521edc1790fe1 0x3ec0d884010096 0xba40f8836b01ce) (w 0x2abc52889cf05d6 0x88c02383110d12 0x11c02c803f035a 0x23bc00f87ec8097)) (q (w 0x295639f852894a3 0x744128842f0dd2 0x29bc174820b153e 0x375c31182bf0b3e) (w 0x355c27d84df13ce 0x1d4c34386830a86 0x5d402386890b62 0x1b1a3a9c26f0746))) (q (q (w 0x329c0b8850501aa 0x20446d988ef0fda 0x39c6ea85d7113a 0x5d457b868905d6) (w 0x67c043875304de 0xc4402580470746 0x35601f81ad0446 0x1ce42eb84d514e5)) (q (w 0x5d468681710d8a 0x135628f819f010e 0xd740b881330f2d 0x228440a89110fe2) (w 0x1a2417680e709aa 0x67c04381750622 0x29bc37744d5850a 0xc4470f8b6f173e)))) (w 0x29ce710889e8f2f 0x1ef415f82970f2d 0x1e5e1888689149a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9298163418681660612695),(2,75264709168094750700929176),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,136904835449001),(15,20771215915279992755492794126762762269),(19,846849518089030855946956030024),(29,1990686),(31,122608432824473),(35,1425454),(37,8228099139470292746393),(38,117660227911766),(40,1139547611231649980),(43,544755279439118145865691332752),(44,1966127),(45,111611974123661),(47,1292624905967648790),(52,61057026490673648194666635),(53,1117028513717321907),(54,1917024),(56,1094503914618151051),(57,9076626847211648532614),(65,131957099675727),(67,9664061455),(73,11843327642267988451354),(78,11678122127),(79,1121529913046163637),(86,86322065752142),(88,16108044394),(89,117660630597718),(93,103375628089503363965288518),(96,111838108835827811588161620),(97,534854176828936409132123234440),(106,72846008717405681140170905),(107,1966254),(108,381162111102365693441758055586132855504904),(113,544757697290793403921059741836),(114,76473708765689468830515373),(120,117570471175457090184601610),(133,963870386218524806),(135,119311374540951),(138,1116992773347090489),(139,1116998270905163831),(141,11342585902),(142,131951059804241),(143,819738700904062999),(145,14905428604010761609222),(148,571997215149653851487989866646),(151,128653061644312),(152,123615100178952994481725446),(157,15704719384),(169,102814740168782),(171,12986944725439192760335),(172,1085496717980688557),(176,41875144472763757057525538908229812372),(178,8228076619821747495046),(185,1418650926796947470),(214,1917102),(215,64684283546847403920375894),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(231,194620672491619),(234,8412526040113757683728),(235,10847144907794660253702),(239,1107986124989735047),(241,1602473784304346536324238242103311),(246,74357461319984127709397126),(247,1035927981531660455),(248,74357424237336549335089320),(251,8523400165387373060246),(252,1049431081818857606),(258,931039717331005828323848421448),(259,1121523865061171383),(262,5111783788616692920817081547940019),(263,10994736874783114616842),(268,26296534905579585044480031),(273,122607761735833),(274,1053944579064430763),(275,1053937981860438154),(276,8633913992245169733770),(281,37783211994024354570240032),(284,76473450479740092142649489),(289,10551974491763392094230),(319,1103507265045233832),(320,684627416971264024),(326,307039356319737415769300418588),(327,36272091640008663909163026),(328,29319661151888348744564767),(339,73753441132048326315131060),(340,1089973376620331187),(341,1089971177462849682),(342,1089973376486105234),(344,37783211944482009621430304),(346,8523413698179507732623),(347,10551893420373096783894),(359,11806479192865622130720),(360,1085473625149341774),(378,123617129618052973334986786),(385,9187564038827596390553),(401,139104932995265),(406,74960522106096258303393944),(418,16643981359),(431,170157800778040553344717702170278820536326),(432,8670811983992216232071),(433,9187586567820849619097),(434,86441406191725022686732313),(436,10200932376),(437,1004403884255756423),(446,64684505060910222651138134),(451,1441220604597854240),(453,206716307021912),(455,1058470169930997930),(463,1026919682631098536),(469,626472924476876542457211945160),(470,14794739153262386675778),(484,12027736546106405347334),(489,74357424408490929508499590),(493,702614320642777105),(500,133606300901577),(503,1121531561172869304),(507,1116992768381034553),(508,126458199195695),(516,1080990364205138054),(517,1950084479322374158),(523,9335174020214291865753),(528,9187577560622870315190),(540,79172421288017),(545,1085492868750647441),(546,1085497268072161425),(548,16107839632),(549,1884207),(553,74660135442699059968262201),(554,1522279351851835410),(556,129758144053387),(561,1108013067185963177),(570,1085492866602918033),(572,41875732796355807458372374231394967719),(578,8855464075063215849584),(585,106115422855322),(590,1121531563522007209),(591,9335174031210213744855),(592,14564114486),(594,1585388571379564576),(598,995407130697097394),(604,16174817326),(608,9335169524304802873450),(613,1121521666105204940),(614,1026940026482163865),(616,133605160050886),(618,343041682001654098215386280630841706225711),(620,5030649197838462411066895628681394),(625,9335174031210683580598),(631,136353804386393),(645,247617025508219547944967749660),(646,9335174031211019157688),(648,105564794052672),(652,1139536064882999453),(653,1116958680366063631),(657,1094478076094881962),(664,16242262243),(666,15705358563),(667,16577749175),(668,1139547057717362845),(669,76171477328801312108347602),(678,1108012513067081799),(682,9187586567821923385525),(683,1058470169796780186),(686,1094502817858248858),(697,13282160193960348811304),(705,120959836307539),(706,1080992019110232232),(707,74962293209726508034818248),(708,74962477695182193261084838),(710,564568062428483457798947152022),(711,117570471193471488694116358),(724,2535581007851665260734022372622370),(725,1878069771875745852),(727,1108012517094400166),(733,1085496717980573866),(736,1080994218401956012),(737,1135039063399170220),(738,1966187),(748,14352071350785258668078),(751,1035952721147371699),(767,12654858277971051143182),(780,13724918087124272185396),(784,139104530301141),(791,9150688575525389566132),(792,626472622208523650349258932396),(793,1135041812513849524),(794,1135043461982617780),(811,1139547611097038878),(812,963870386016215063),(813,8633923006042299809964),(815,26296202859679909463449614),(823,1884334),(824,98967590600751),(830,134706416558269),(838,14351864145614343323654),(839,96216999133280),(840,14499438098204019736582),(841,73148129617964379319517330),(842,1445673074652561422),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,3449143),(847,3481969),(848,3514655),(849,3547451),(850,13651153631026661179442),(852,1089970077414260850),(853,1121502422705283232),(854,1582191371073917348503010435743750),(855,3481873),(856,3547409),(857,8707921674059747000488),(858,3350805),(859,3449113),(860,3514649),(861,3547417),(862,8276094665860160089353457924046865),(863,188022327369750),(864,1139540463063752892),(865,86446091696236695900078097),(866,3383583),(870,9187573042176412975271),(871,3547423),(872,14499591230488700059682),(873,2150183021712667094620374800023562),(874,14499591248083033849922),(875,14905473672996545216558),(876,16309272759),(877,616568497505122279633318592726),(878,14462706746241732370438),(880,10884029409635961733186),(881,702630267856855070),(882,3350827),(883,3383599),(885,16980484143),(886,1058448728514478119),(887,132506923581645),(888,871585959133831136440144814112),(889,9150404794861318774800),(890,1292586425543950368),(892,3547447),(893,3383611),(894,3416379),(896,13872496542762679066649),(897,80273610948675),(903,3547457),(904,3187043),(905,2028448957264014187361744988487686),(906,3187015),(907,626466575550026989830371754123),(908,1139516821147566234),(909,14942313105852063088706),(910,15052993570294320398402),(911,80273610948638),(913,3383631),(914,3187027),(917,3383639),(918,1139547610493149365),(919,16174817359),(920,3514711),(922,2015447),(923,1035908187906162790),(927,3514721),(928,1089951383434608754),(930,1080944184179867760),(933,1892567),(934,702641815480746012),(937,2821372338866431443508246684361686638489042958),(938,29319845722928921511723030),(939,8966203116541158547657),(940,1116972981198831736),(941,1053922586415644778),(942,136355885326525),(943,16108044462),(944,9334921798841869369497),(945,1445753894462185570),(946,3416435),(947,1292596872448065586),(948,1544798451580682290),(951,136905708314840),(952,8523422688884410474671),(954,3579082729848245280797),(955,36574286124867380446691360),(956,26296350451642499535708185),(959,3579064710499651502097),(960,16510656726),(961,7084252339176946802719),(962,3416445),(963,125356406562984),(964,14965981231),(966,3383667),(971,41377110011419209796542880419394420889),(972,131956361527382),(983,136905372803119),(990,1026919683100868776),(991,1085466477786701902),(999,810742502202212376),(1008,11806208973589243494429),(1009,1139547609687875765),(1026,76473708765689469166059693),(1027,12952797263),(1036,843872),(1043,8523395679932774531207),(1044,1121529912375042229),(1046,819735405792378934),(1048,837768498281513018),(1050,864771402066083904),(1051,3579060206902842753046),(1053,80273610948686),(1054,9335174031210683621558),(1055,963869287847886934),(1057,80273610948704),(1058,1425487),(1059,12952657950),(1061,1108019114164330709),(1062,1108019114164265138),(1064,8296213655892576140887563882840074),(1066,8929070911221921120426),(1068,10551803340134145040398),(1070,1135006073687965820),(1071,819754099772031030),(1072,76171514222288910778302665),(1077,12080783407),(1078,8929066404872709161106),(1080,963853889651286094),(1081,12618009843415447429145),(1082,626472924403067052013064569032),(1084,626472017708697830293858042057),(1085,123314123386407213708361757),(1106,623996742166792328703500452008),(1128,106394769933687039560712224),(1171,1139535513248047272),(1177,79171347398689),(1179,1058468520932106413),(1187,1884273),(1188,125359158403281),(1189,16108011694),(1190,2629919),(1191,1445673074652561430),(1192,1117019161626460249),(1193,9335151511563211907253),(1194,238048629948448),(1195,157784281120800),(1196,102816283074587),(1197,3449209),(1198,3088705),(1199,1445722008624889912),(1200,4464634540573453647904),(1201,8296213655892576140887563882962958),(1202,26599578134303431016497166),(1203,100059182276633),(1204,36574286124865180886564896),(1205,12986944725439260139551),(1206,2892063),(1207,1589788262728384526),(1208,4464580488031405129753),(1209,37782916774043986845720608),(1210,1107986123713880115),(1211,8929224051753341321418),(1212,1094498969231794357),(1213,1058448728514674830),(1214,8228076619822955438215),(1215,103366643761179),(1216,8855139778499468304443),(1217,1058439924568932382),(1218,2398346963154150572046),(1219,16108044518),(1220,12886081569),(1221,1094477525801844870),(1222,11437526296992653131814),(1223,120960373571611),(1224,76171477328801312108126386),(1225,10551974489564368805902),(1226,134156727894231),(1227,2629947),(1228,309514328670813196232205615135),(1229,1891529437762207758),(1230,1139543212648366288),(1231,9076843046387410460847),(1232,75264709154589450182254767),(1233,9335174032860487762098),(1234,2398346963154150539278),(1235,1445722007819452472),(1236,309521584070576447957808676896),(1237,9187586568372283441353),(1238,15503966423),(1239,963850593868234838),(1240,37783212025555599678210098),(1241,2892097),(1242,1445708812874547232),(1243,138548935098401),(1244,86322065752122),(1245,2580767),(1246,3579082725450198769693),(1247,1134987379708313724),(1248,36574286156395326617550880),(1249,1053941280395296874),(1250,139104060121269),(1251,3383607),(1252,36574286084320138514333728),(1253,2629943),(1254,1139544860908757149),(1255,968375087236792473),(1256,6369285755799394034246967420747835),(1257,2810167),(1258,1292563883072208918),(1259,16980418780),(1260,3449175),(1261,2810143),(1262,26599578080260235488083990),(1263,1139543212648243401),(1264,1292563883072307222),(1265,9150548936445525671993),(1266,9076838516396282732694),(1267,139103523545288),(1268,1117010367546597430),(1269,12654903332112488210463),(1270,75263602133733207933354120),(1271,1116998272918749241),(1272,7896075762185391259694),(1273,4464580488581832179744),(1274,1581152),(1275,14315123807345938333762),(1276,1966110),(1277,16980418748),(1278,16107700288),(1279,846779546028261515),(1280,1139547611231617208),(1281,103366643761291),(1282,106115422896301),(1283,1108019114365698226),(1284,1139516821147631770),(1285,103366643826827),(1286,68916999794653686249390248),(1287,9076798002144061079699),(1288,6752183951195412414550),(1289,1062978718233223343),(1290,1292568831142920221),(1291,1139547611231699122),(1292,1094504467595583658),(1293,131953543463056),(1294,85771571437601),(1295,1139547611231748312),(1296,9187528005075795230806),(1297,1121523865061097589),(1298,609139647863727313067294752937),(1299,1044962120432017583),(1300,26599578080260235488075790),(1301,131953878229050),(1302,1040432130981970062),(1303,1884190),(1304,1916958),(1305,1134992872366907451),(1306,8486340029205837258813),(1307,9076901567341157327014),(1308,12885426223),(1309,12886327360),(1310,2398328948755641057294),(1311,16712015902),(1312,783706608773414958),(1313,15436791894),(1314,116560246309013),(1315,122605210877968),(1316,11806461178467179749408),(1317,1035930179346415643),(1318,136905708314808),(1319,9076640358562769608851),(1320,343030547830704921339880353139820037668895),(1321,15704899680),(1322,1932097572630560800),(1323,842261651407437968),(1324,596758433233301074223644999712),(1325,1715907196183052320),(1326,1026938926702100680),(1327,135797337276502),(1328,102816753819802),(1329,9187586566722344911032),(1330,963870386016665623),(1331,19647258443769736931311642),(1332,76171514222288910174322900),(1333,9076847545038497456278),(1334,16174817310),(1335,16242229475),(1336,1135043453391888414),(1337,7896044218846057586715),(1338,1697920838911410258),(1339,977373487780929670),(1340,135797739929686),(1341,139104060145757),(1342,2398346977998295793690),(1343,3579060207452397232153),(1344,1094503917638443206),(1346,129207784136843),(1347,129207784038539),(1348,1441218405574565920),(1349,1139543212648317098),(1350,1139544862318485724),(1351,864757652734271518),(1352,16712130787),(1353,9335079444071958790344),(1354,1058470171407368347),(1355,999920077649698963),(1356,139104060407989),(1357,11585073225236054728730),(1358,1103514963975757970),(1359,1085497268072218825),(1360,1058449279075868826),(1361,131947905556497),(1362,1058452027854921882),(1363,247614002861624614445631684626),(1364,1135040155125456974),(1365,1693481561116835896),(1366,1139544860908855483),(1368,133605092835482),(1369,7084252354570109820987),(1370,9076798001593969860743),(1371,1026942225639637192),(1372,1080969475833266320),(1374,1053964373361049804),(1375,623997044508990749949029916873),(1376,13872496542762007986201),(1377,1094477526070509718),(1378,1094477526070542490),(1379,869297544030929050),(1381,9335137998015148269772),(1383,119311374540934),(1384,3579082729848245288992),(1385,12987016787981636993041),(1386,1094496769738989718),(1387,810743601982406702),(1388,9076892583234264277146),(1389,1121531563521802409),(1390,9076798001593970139286),(1391,864787345454268480),(1392,122059885224090),(1393,10551929440923711389721),(1394,1094498968359362743),(1395,9076626847213997441171),(1396,309504657042854804172140847118),(1397,1292566082363932698),(1398,616568497505077240885111349426),(1399,16926990841650492131688462),(1400,11806479192865420607517),(1401,1139540462862344379),(1402,29319698144468883111936022),(1403,869298094524833945),(1404,1121530463204991160),(1405,1855549571292463129),(1406,134702725243050),(1407,1292586425275514912),(1408,29319698112917294823981070),(1409,8634076146573316931722),(1410,10551803340134145040406),(1411,8523395679382683443335),(1412,9076897096180008706231),(1414,129207784259723),(1415,74357535124988017478656210),(1417,16926990841650492131721238),(1418,29319698112917294823981078),(1419,26599578080272879938953242),(1420,74357866968202067710476454),(1421,869298643206905886),(1422,1085494518957400233),(1423,12987052816778052313120),(1424,126455515504774),(1425,8412715207792929251482),(1427,10551929453568162258970),(1428,135805995450542),(1429,37782510927659966457446429),(1430,9076798002144061571207),(1431,1107986124989841558),(1432,1094477526137757862),(1433,9076640358011872919699),(1434,9335137998015349522633),(1435,74357461319975881103687815),(1436,1121523315976634537),(1438,1121529913046130869),(1439,1121528814205984976),(1440,8966176093294126874824),(1441,9076843046387410714824),(1442,1121530463808970968),(1443,1139547611231781084),(1444,9335174031210750705864),(1445,106115020071065),(1446,1121529911972389045),(1447,864787345453998144),(1449,76473413397078220452782240),(1450,125359158263965),(1451,1589839395187032124),(1452,1058467972317143179),(1453,616568496988527867829474181320),(1454,74357498236005666428141736),(1455,11437373169657520209951),(1456,8966117537701804040339),(1457,869297544366366874),(1458,999914580024598730),(1459,1139544862318362829),(1460,16309346526),(1461,10551893412126692425745),(1463,1121530462130938039),(1464,1139516821147631786),(1465,1121502422503882782),(1466,93696068076206599713513494),(1467,36573216146123571549315086),(1468,15503966391),(1469,2271899778577775247328590166507564),(1470,74357866968201516813566098),(1473,1292599617871151129),(1474,26296202859679909463449626),(1475,1058442130840731787),(1477,75264709154589450182508744),(1478,1139543212648267957),(1479,9335169527061367455956),(1480,103366643630131),(1482,9076798001593969664135),(1483,16711999710),(1484,8744815161660094955674),(1485,9076843046387410739414),(1486,37783211921949166198521888),(1487,1121521666105114777),(1488,11806461196059701379097),(1489,9076883578784056942790),(1490,1085494518957662409),(1492,9187482970185811812533),(1495,1108012517093924999),(1496,132506990485703),(1497,1139539913106366621),(1498,623996742166823858302160109778),(1499,1035908187906162735),(1500,129208119345182),(1501,9076843046386672410790),(1502,9335160520411197169845),(1504,1121531563320475817),(1505,14020088512500852293692),(1506,1108019114164019347),(1507,5050916748228279694518374927654944),(1508,10551785325185745502233),(1509,130307027779789),(1510,98967590600800),(1511,16106913871),(1512,9076838516946373910663),(1513,10551929453568162258958),(1514,9187586568370605449369),(1515,1094478076094898330),(1517,9187586567820447015093),(1518,1139544862318485597),(1519,11437373169657520111647),(1521,133605831139509),(1522,9187586567821520969938),(1523,1121529913046352050),(1524,194068164837408),(1525,968374537145409671),(1526,12987052816778589241376),(1527,9335169527061703000269),(1528,1121523315305160857),(1530,309521584070535900715876286496),(1531,10551929440923711381518),(1532,16926990841650492131713038),(1533,72846340947973834312122568),(1534,9187586561223779950761),(1535,76473745654662473696542925),(1536,1135041812513890484),(1537,623997044508990752148120076468),(1538,37783211944479808718897181),(1539,9187586561222571794598),(1540,9076897096180613046450),(1541,1121523865061097655),(1542,116009685147786),(1543,15704965174),(1544,3579064711051689263136),(1545,65289410679054060817121425),(1546,846779546028163211),(1547,819708462857895969),(1548,563003285641371677),(1550,1058448728716075162),(1552,1094503917571096746),(1553,14020088505352482938909),(1554,8412557571358597644445),(1555,100067235717174),(1556,12214255663),(1557,1085467577498910736),(1558,123615100291544634567647238),(1559,1441187618913247261),(1560,102816485294234),(1561,15436529718),(1562,16107618358),(1563,869295895300276381),(1564,106115422830749),(1565,1967611635298214669523208527618065),(1566,1085482422853238959),(1567,1094503917571219669),(1568,1139544860908757171),(1569,8892393620048891740359),(1570,7121294492848293650486),(1571,9076843046387410395305),(1572,309521584070535900715809177632),(1573,564568062428483462197262221462),(1574,73450914551760238665187532),(1575,609139949910719278484588380214),(1576,8929066404873044705419),(1578,103366643761299),(1580,1117028513717313716),(1582,9335079444071958773914),(1584,1103514961828012178),(1585,4990044759108075033841701747089430),(1586,114912589840528),(1587,74357461329000674691858582),(1588,9298023808193931870364),(1589,1135012671898673308),(1590,98416425255046),(1591,74357904041848494076903570),(1592,74357424408490925481943174),(1593,133605831139506),(1594,8966135551548611543186),(1597,1040432681274695830),(1598,788210208669253766),(1599,1441187618846122001),(1600,1135039063399309484),(1601,9076838535089524097190),(1603,1062978718233125037),(1604,8523422700980582056135),(1605,135255299653752),(1606,11437499272096421175334),(1607,599230082293228958457462407307),(1608,1089992620221554834),(1609,9187586566722344992934),(1611,16174424110),(1612,1026926829993582727),(1614,8412584591307698462866),(1615,12617969311018801094687),(1616,609139646203506830684535799943),(1617,98967590600734),(1618,963823652342865945),(1619,102265051004955),(1620,1080966175620202523),(1621,131953609793590),(1622,1966176),(1623,12987070831177165439005),(1624,9335169527061367193780),(1625,864790096045736000),(1627,9076622340865188372615),(1629,9076838540038198575238),(1630,9076892588182670459046),(1631,8486466149785069477952),(1632,9076892588182737838246),(1633,102816753819818),(1634,76473487157030168680571050),(1635,6862977020473640075402),(1636,1139539913509134509),(1637,1139539913509036205),(1638,102815948423322),(1639,102816082665626),(1640,1053964372689502346),(1641,102265051635847),(1642,12986944725439192760337),(1644,1139547611231781052),(1645,9335151511563211866284),(1646,626471413208682846405227020459),(1647,37783211921949165929889821),(1648,1058470170803527855),(1649,1108012517295931606),(1651,999910180568653971),(1652,9003105606939358675099),(1653,1121531562515153048),(1654,132503232176158),(1655,1139540463399272636),(1656,1085496717980590253),(1657,1134986279256858705),(1658,41875732796355807458372374231394975911),(1659,1058467972987986059),(1660,14295900304),(1662,1094503917571219657),(1664,122059884806237),(1665,9335174025712857022685),(1666,9187586561224450891945),(1667,1103511113872875695),(1669,1139532212565377168),(1670,385054),(1671,132506923409578),(1672,9335174030111037751517),(1674,139104127639582),(1676,869294795721416758),(1677,100059182276625),(1678,15772237997),(1679,9335156008563756302517),(1680,1121530463204868265),(1681,1139544862318485692),(1682,702640713217220636),(1683,8006850813222590808208),(1684,119311374590104),(1686,79171347423262),(1687,7121276478999942758446),(1688,1585315452715008030),(1689,56630687883294),(1690,75264635363083714307678358),(1691,62128917192734),(1692,8707921672960638042284),(1693,9187586561771723751605),(1694,9187523484988258820246),(1695,9298240006267967209642),(1696,564555066033151200969620537478),(1698,1116991675178483832),(1699,9298249001915302977622),(1700,1062978719844114587),(1701,16711925943),(1702,846779546229465235),(1703,68725718106141),(1704,1761463),(1705,1135043461781430389),(1706,76171477310752275358351477),(1707,124806650757288),(1708,8412557571359201657000),(1709,68915413320611904489603206),(1710,9298249016208954138736),(1711,819684821075894287),(1712,1094496769738989703),(1714,102816283967627),(1715,1099011913835569335),(1719,8412584595156257628305),(1720,842270998262898835),(1721,9076640358562769748115),(1723,8006783227888810475654),(1724,609135416291474911569611686038),(1726,1107986675684991111),(1727,9298262511619103187123),(1728,824254950485901447),(1729,842270998598623371),(1731,129207784284330),(1732,1135039063265132714),(1733,8523400165938068603055),(1734,1040432681274720431),(1735,122056126210131),(1736,69823878640316744065187990),(1738,5111783788617652241584205526917300),(1739,41875732796355807495099205003278450857),(1740,1425438),(1742,15435964446),(1743,1990871),(1744,76171514204268461733347497),(1745,11437499272096421175318),(1746,1022419932166848682),(1747,1121521114201645228),(1749,133605092581515),(1750,16617053857906804222971016431100248073),(1751,8228072111824878903446),(1753,98967590600782),(1754,9076626847213997572243),(1755,15705358383),(1756,1139547611231748280),(1757,616568497394396775892963934376),(1758,963872585039691799),(1759,1139544861982597307),(1760,79167052046361),(1762,12987052816778924785689),(1763,1035926881885814886),(1764,1139516820946329760),(1765,8929251051358054056050),(1766,9076892584333305659542),(1767,133605092892873),(1768,52780920479773),(1769,11806208974138932191257),(1770,786479),(1771,1425504),(1772,1103504516803125429),(1773,19647110815760756311769105),(1774,1916975),(1775,1121498023584800846),(1777,1107989424464371878),(1778,117660629778465),(1779,609139646203511338684223185065),(1780,122408351372412926619615298),(1781,117659421958230),(1783,123315045737123898500644930),(1784,14362222678),(1787,14362722390),(1788,74355800923858063028699251),(1789,14362173526),(1790,117659421990998),(1791,9150693078025170075814),(1792,963873134997061660),(1793,7896044221049846505558),(1795,963823652342865937),(1797,7895909093815544946774),(1798,1094503917302759510),(1799,10551893420373096783898),(1800,15705227350),(1801,128658297241686),(1804,11437274089915626496022),(1805,75264524651099022461124776),(1806,9298248970029465772060),(1807,1121530463808970936),(1809,1085485170021490774),(1810,16644915320),(1811,75264709163598848795730089),(1813,131955757334607),(1814,16242262130),(1815,128655074910262),(1816,86441406191729420733243409),(1817,8357145076113027251948350610014240),(1818,15705047104),(1824,702630266581557309),(1827,226503757856800),(1833,163425615864559321056148537350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539828 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfc0b786f114e5 0x23845284a838d42 0x175c0d5889d1196 0x343454186e904a2) (w 0x1e5c6ea8285010e 0x1d4c06a84d503a2 0x21c0ba8af704de 0xc4402583a3033e)) (q (w 0x11c01f81ad0446 0x12e02380590a3e 0x2d0c2cd833d03e1 0xecc2a285471aa2) (w 0xdb41b78a0d1aae 0x175c52040d58d12 0xdac1a48a0b02a6 0x20fc4fd800282a7))) (q (q (w 0x54c49b82931ab2 0x293c06a83a31aa2 0xc440d686890096 0x162001c03f0446) (w 0x10040de404b84ea 0x11c025800281ab 0x2c6c1d14003807e 0x54e0028684807f)) (q (w 0x88e0c481830f89 0x6560c481950f75 0x60c3c7826d0f9d 0x36e458c44d5830e) (w 0x1ba634481e10afa 0x1d4e0c1817d0f71 0x1d4c3dd818b0fb9 0xe8c13c81a08ea7)))) (q (q (q (w 0x121648d84848f2f 0x23b249bca731c1d 0xb42528c7c90992 0x1642eb82d184ea) (w 0xc241c0879694e7 0x924001805914e6 0x1ed4264878e9507 0x149c2948a51086e)) (q (w 0x2aee28b8b8c955f 0x2a0c6ee805914e6 0x2dc2539c2491476 0x1eac0ea4a83873e) (w 0x328c136879283ab 0x2b2628f88dc8f57 0x3b4136808702e1 0x175c40887c91b66))) (q (q (w 0x472566c7430d9e 0x175c6d9826d04de 0xc3c48acd0a56 0x13ba566c3090492) (w 0x24dc4094b0b8a3e 0x240249bcac90a3e 0x24da588c51f1c16 0x2c4429387430d9e)) (q (w 0x1f246538ae29623 0x175c59dc811164b 0x2c2c58887430d9e 0x1ffa588c2490006) (w 0x14144774b518a0a 0x149c2eb8b6d8fda 0xc5858acc96ff 0x1eaa566c3130492))))) (q (q (q (q (w 0x2b3426a87bb0326 0x135612480030612 0x9bc70d82bf1419 0x2dbc1038689149a) (w 0x20445fb87c88f57 0x1b3c04387890bae 0x1e2612480030e86 0x1b3c0b880ed06d1)) (q (w 0x2b2421b8a4686d3 0x18440008454948f 0x1c9c2ea82050792 0xeb424c874f0e42) (w 0x10fc6f486d501da 0x23843e488cb16ee 0x1df42eb87a311da 0x2c2c0ba83690e66))) (q (q (w 0x176c20382490006 0x67452384fd023a 0x14ac6798d2d0746 0x9240018b0b155e) (w 0xe8c0ce808702ea 0x12d43d58798959b 0x1e66523852b0b96 0xf24000803d01b1)) (q (w 0x1b2435b85d50932 0x3b435a871502e2 0x232c35e843f13ee 0x175c3d188e10f92) (w 0x9bc27e8a0d055e 0x149c203811d19e6 0x1ccc3448a4d0a56 0xf6124800306d2)))) (q (q (q (w 0xc01e85d710e1 0x335201ec4910492 0x1e4c40880d9897e 0x2b343cc803d0f76) (w 0x5341248003010e 0xe8c0ba819d0f12 0x14143fd403d89aa 0x1e5c02c4369927e)) (q (w 0x92400184d5007a 0x9e4242403d8096 0x2d444a244d584da 0xbac1b581088d6b) (w 0x1f240768ac88d6f 0x1af60b7816d0122 0x170c27b8d390805 0xed423d800d0192))) (q (q (w 0x128c26d8109000a 0x198c2af8e1f0af6 0xbac0f8836b16de 0x72415d82c71bc6) (w 0x2db429341f18d12 0xc28f85d710e2 0x4cc3e144a38492 0x1af459283650f72)) (q (w 0x1d0c36789371a1a 0xe0c12480030946 0x29340f88a0d007a 0xf412480030d12) (w 0xc5858b7e83e3 0xdfc251cb110492 0xe0c251455f807a 0x7c42af84a38ce2)))))) (q (q (q (q (q (w 0x26a448f41f1807a 0x322c58485050992 0x1f3c6ab85490fea 0xdc41b78a0d10ba) (w 0xc34481f106da 0x7c601e834f0492 0xc4c251836f0ce1 0x7c601e81f10612)) (q (w 0x2c6c1c181830f9d 0xc0f8875306fe 0xf6025803d0492 0x12e0c381930f75) (w 0x12c3c981830f1d 0x64e25f87d08097 0x19d20f8c8a51b95 0x128e48088ff1a8e))) (q (q (w 0x924539803d1475 0x17545bc88e4807b 0x18ac26d455f8bae 0x1af664587bc8ce3) (w 0x157a3c4c7bd142d 0x20122afc393007a 0x16c469c47978392 0x29bc29b8a248f33)) (q (w 0x67470147ab838a 0x1fd613981a08f87 0x201647584370f65 0x22960e286471449) (w 0x24de18781c51b2d 0x285e007800b1ab5 0x3562512c2bf0559 0x27ec17582ed03f6)))) (q (q (q (w 0x34dc40f4a4786e6 0xe42538ace94e7 0x2b3607d8ae6894f 0x2912567c35d1351) (w 0x273c25781250902 0x80c2b244818206 0x291632381e1139f 0x18f41038119148d)) (q (w 0x2b9e18883730746 0x2c2667985051a49 0x2c463ea84bf11f5 0x2ff258dc51f1ac1) (w 0x15142ae4b258c72 0x47e166811e8abb 0x2ca26ac27309a9 0x18e471347c38f86))) (q (q (w 0x1e5e191879696a3 0x35325bbc30d1a79 0x7146d04b7f8196 0x2e263208dcc9703) (w 0x2afa49bc323126d 0x7240724abf8766 0x2dee29f8b7a81cb 0x376a5c9c6391b75)) (q (w 0xc5c3744ba7830a 0x2eae3228c668dd3 0x365200fc17d003d 0x19242404bad8626) (w 0x2efe273834a8903 0x11e25ecca4d19e9 0x18fc3024479949a 0x191c4cf4be18a66))))) (q (q (q (q (w 0x2f6e31b8bda933f 0x2afa49bc63d126d 0x7143744abf87da 0x2cae0c88b2a8dd3) (w 0x2c0a5f9c061191d 0x3344233847d076a 0x8ee11d839e88fb 0x347a541c7bd1505)) (q (w 0x7344f3868517de 0x2fde11a82269607 0x241a5fec3091b91 0x5145b14c1b8baa) (w 0x307e699881a96c7 0xd1a629c5cb1215 0x157c6ea42dd85ba 0x314e2af8c5298af))) (q (q (w 0x32ea35fc6bf1199 0x2c00780110362 0x317e0668cd098b7 0x1622633c29f0369) (w 0x241a63bc64703ce 0x228263cc90b0b8e 0x23a244fc89f097a 0x32164a3892b0ba6)) (q (w 0x32c0844c9596f2 0x315c25c8c949937 0x24d42e6892c992b 0x24e42e68930926b) (w 0x206640c8906996b 0x1eb265cc5d311dd 0x33960428cd78ba6 0x28743d383db1029)))) (q (q (q (w 0x29bc2cd898687b7 0x244425e8900943b 0x22a42e688a699eb 0x1fdc2e687f899f7) (w 0x1cfc0b88d308ff3 0x1dee3be877b0d9e 0x23aa0bbc1770fe1 0x14bc4d84cff810a)) (q (w 0x19243454d098c22 0x345e0e28de69a27 0x13c2695c5c71b8d 0x4cc19b4d2d88be) (w 0x11a699c35d1a63 0xc2461b4d379b6e 0x306e2af8c1a986f 0x24c269cc5cf11c9))) (q (q (w 0x367440f4cb99972 0x315e62b80469a7b 0x20fc6a284bd1799 0x21ec03d86989a87) (w 0x23ec25e890a90f7 0x227c4574d4d927a 0x356e1348c56913f 0xd1a6b0c18715a5)) (q (w 0xe7a6b1c2e904a6 0x35646b14d698422 0x35ae69f89869ac7 0x17246ae4d6d84a6) (w 0x35ee2e4893c9aeb 0x283a6c2c1b31a7d 0x4146384a0f820a 0x2fce02e8bf298e3))))))) (q (q (q (q (q (q (w 0x88e11181951019 0x207a65fccbf1169 0x40c5084d938312 0xbbc0698b7c9423) (w 0xd2c1bd87169b2b 0x366e21a88b49b2f 0x1c5a6b2c21b1ac9 0x6ca38bcd97042a)) (q (w 0x365e1a58349053e 0x1d120d7c103035d 0x36860a48d9d828e 0x13d422684fb0ea9) (w 0x1e0c406475589f2 0x2cc32484ae8f07 0xa026d4c4b5097a 0x2c326d8c0c9035e))) (q (q (w 0x4145994dbb843e 0xa0650882809667 0xd32508c19902bd 0x27ca6e1c21d053e) (w 0x17865f4852b0bc2 0x6f40e0810d065d 0x1244324828100e6 0x27ce3218bc48503)) (q (w 0x1f725e2c64918e1 0x1e0e3c181910312 0x31c645a81891021 0x206a6e4c51709e5) (w 0x4826e5c8bf0312 0x2e2253bc12514ee 0x145c3ff4dcd820a 0x37860a387589bb7)))) (q (q (q (w 0x2302634c5bb18d1 0xd326f3c8bf0b9a 0x37b66e1821d036a 0x1d6e39b85cd0eb5) (w 0x1f4a182c3050735 0x3924a8c9510b9a 0x37ce3cc8a8b046e 0x323a6fac54f0c9d)) (q (w 0x365a701c067001a 0x32546f34c15982a 0x38262008c8e9c0b 0x14446e1cdc31bda) (w 0x325445f8e051aa2 0x356417287808a23 0x994667834d04b2 0x34647806100ce))) (q (q (w 0xbc412982e685cb 0xa7c0668bf5069a 0x1444279875b126a 0x24d23c0cc15069e) (w 0x1e0427d82b10c22 0xb9465a8c15069e 0xd2a3c0cc851a6e 0x38226cbcd971c06)) (q (w 0x2c841734e03801a 0xbc427d84f3019a 0xa7c3088bf50562 0x2c842ea892c9643) (w 0x24c2590c047176e 0xd3c7018b210baa 0x1e046e180471b2e 0x17346e345118a22))))) (q (q (q (q (w 0x14423c0cccf1386 0xa4c3c045119a26 0x1e06132821b069a 0xa02507c649141d) (w 0x34dc7098a0f0f02 0x12f425a8c85192a 0x12f41fc47818a22 0x144628880471aa2)) (q (w 0x14446f6821d1619 0x100a288ca6f0f02 0x32ca3c0c4f517de 0x13ec5684b0d84ca) (w 0x2c341728781069e 0xddc34586491b86 0x1444337825f182a 0x384a172cc85192a))) (q (q (w 0x19246e182e5097a 0x8ca172c66f0d16 0x166427a85a509f6 0x14462e988b48467) (w 0x174c4734781917e 0x34e449448e78b9a 0x174c44e48e791ce 0x37d424a4b0d914e)) (q (w 0x1c14384872b12b6 0x20ec23080b3070e 0x812590c44d0ba6 0x1d1c3a781cf14ea) (w 0x11741dd83d51bd2 0x234c48989150e6e 0x18442ed844d1642 0x340458683571352)))) (q (q (q (w 0x100458683571352 0x1bbc2c586110466 0x24b42e988ea8467 0x1e044738a6f0466) (w 0x325464282e51972 0xa046dd88e68467 0x12d425e80b3141e 0x29bc64a866f0466)) (q (w 0xafc620423385ca 0x2a345c68c5887ab 0xf9c1f5812688bb 0x13cc22e88e687d7) (w 0x117664282330d16 0x379c67d87750ff1 0xce253ac4fb0a2e 0x22d465387ed06aa))) (q (q (w 0x28d452583389643 0x2c3459085d3117e 0x1a8c53a8a8b0416 0x13ec28b85270e86) (w 0x192405984bd08ba 0x29bc17282330d16 0x8ce36c8c85192a 0xb960a381490eb5)) (q (w 0x117646485050fd1 0x32d46f38c190ff1 0x28cc6024a758286 0x33ec6f387f90c22) (w 0x1d6c09f8935196a 0x120253ac2e514ea 0x9ac5ce81a505e2 0x11c30883570a0a)))))) (q (q (q (q (q (w 0x33ec6f387f912a2 0x50c6db8935196a 0x325425e80b30992 0x2cc507875b096a) (w 0xb9453a84b5097a 0x50e1198c85192a 0x1414172c4bd1351 0x26fc41a89af06ce)) (q (w 0x51c3a682810e82 0x8cc64a8a85028a 0x20ea140c14314de 0x2b3a240c7370ba6) (w 0x231446487e908ba 0xd9c60247379132 0x1fdc2e987ec8e83 0x38723a0c7410e9b))) (q (q (w 0x1cdc65c87411832 0x29bc5428481027e 0x36a40d98a948903 0x13240598db1141e) (w 0x2a1424084b5097a 0x8cc64a81430502 0x2a140d9414394de 0x51c0a4875b1516)) (q (w 0x32140a18a6f0466 0x12060d380568503 0x2e34343813f0719 0x166412f84e70366) (w 0x16c45458df3150a 0x29bc0a1828111ce 0x50e1198c85192a 0x8ce06780d10c19)))) (q (q (q (w 0x14420a1c6d90285 0x6245174281992a 0x32540a18dcb0502 0xe5c4ba83368287) (w 0x35a2140c70d0dfe 0x323a1c6c2590402 0x25da273c00d0292 0x17a220ac3b5082a)) (q (w 0x2a5a39bc5450a8e 0x296c339474188c2 0x47e08f8a648eb7 0x36123fcc26f073d) (w 0x6f42c44935837e 0x18445ce49518362 0x24d24bbc36712eb 0x32242684935836e))) (q (q (w 0x26fe2ba8b9a89a3 0x1822507c63710a9 0x45c43f44d989b2 0x20e2e2808294b7) (w 0x1e42532c0850f21 0x1eda53ac18502f6 0x370440a4a95810a 0x237a025c04b0f9a)) (q (w 0x6244604acf98e2 0x65c3d148c19212 0x2072484c8df116a 0xdfc355481d9182) (w 0x2c861808c629183 0x2ede6e980eb129d 0x2daa602c61f1689 0x2c2620c4370dea))))) (q (q (q (q (w 0x2d2c42e40b18b8a 0x9846ab45c584e6 0x1fc2638cb4b04b6 0x1e0e3c188b91ba2) (w 0x12a4eac9d502d9 0x26044614c8984ce 0x323e72088ee9303 0xd2414d82110f79)) (q (w 0x9dc4184cb58696 0x4f40db427784e2 0x301e0ee8c06827b 0x33ee1e781e90ad9) (w 0x6ca09ec1410279 0x104c50941418436 0x17244614413883a 0x34e60428a3c9a27))) (q (q (w 0x35463ee818d0f25 0x35a63fd81911215 0x1fe260bcc17110d 0x16c467747f984ea) (w 0x14326c2c9fb19df 0x355c3c4450d8402 0x365e51e88108f13 0x29d46a84db1916a)) (q (w 0x354655488ec94eb 0x24e647785cf1271 0xbbc5f581050365 0xa145334dc38c92) (w 0x79c63d82ef05e2 0x356466182ea94cf 0x7645974c4b9896 0xc412c4c4b9896)))) (q (q (q (w 0x374614f82e3036a 0x27fa6c0c0311b01 0x275c1d549ff847a 0x196408f88088757) (w 0x19664ed849a823f 0x23dc40d865f1119 0x197e44688a7050e 0xca2453c08502e1)) (q (w 0x28dc33249d78586 0x1a5463f4de7861a 0x91c0b346958266 0x2f1628f8bc49beb) (w 0x14aa701c2011a2d 0x6244104e058e7e 0xc3451b8e1e9c13 0x1c0068108946f))) (q (q (w 0x11b405f87129c17 0x11dc05a8712817f 0x1c4e1208b3e88ef 0x3a408880b502d9) (w 0x21dc2e5893a816b 0x61c3d9826704f2 0x3a670488c51042 0x382649d85c911d5)) (q (w 0x243220dc41b0b3d 0x8f436040e981d2 0x2cca2dcc5b91a3a 0xa7c6b846c18c92) (w 0x35c63448d729667 0x360a6b9cd810211 0x15b26c1c9ff05b2 0x51c62f456d8c8e)))))))) (q (q (q (q (q (q (q (w 0x383e083883498bf 0x15b270ac4bf1171 0xf445c4e1783ce 0x38763088ac09c37) (w 0x3886344830b05d5 0x2cde34481eb166d 0xef41e2856b120d 0x1a2424e4e278d12)) (q (w 0x38a64e98498893b 0x1a1271bcb9f0605 0x1a2431486650582 0x38ee32b88229c73) (w 0x2f5271ec265008d 0x2c6a04bd58c7a 0x38fe12f8d41801e 0x3906193831f073d))) (q (q (w 0x22aa721ccc310a9 0x276c24b4e45850e 0x392e1f986629c93 0x19e113806709cd) (w 0x1362273c639137d 0x136630586090a6e 0x20d208ac11514b5 0x25ec02349bf8192)) (q (w 0x2d14587866094b7 0x393631c8b8a961f 0x21d2033c0670449 0x60445c42258b62) (w 0x18e45e048758446 0x1cfc53d85289783 0x237c484839b0e1a 0x1c4c138823d085e)))) (q (q (q (w 0x2f0445a8db30b7e 0x298c1788b450c52 0x279c34249098c72 0x22843f087f094f7) (w 0x16046904bc19172 0x198468886809a43 0x112c67888668d03 0x186c3404d1191ce)) (q (w 0x16c44718a9114de 0x19aa340c90911ce 0x36cc11289c50afe 0x8962d888e31a42) (w 0x89431482651b65 0x112c43386811a22 0x1992112c90911ce 0x6045db46819986))) (q (q (w 0x2d0c1f285629213 0x4a607d812887cb 0x125a5a1c3f71169 0x37fa5dbc4c301da) (w 0xa1c4414d218d12 0x2c42998c849c9f 0x25640c08ae29ca3 0x60438786cf072e)) (q (w 0x3b40c08db092b3 0x28b445a87c900f2 0xbc440883130632 0x16bc16c86689b63) (w 0xe3a72ac6890af6 0x9846b1438f8426 0xdb46b1c25b0d12 0x3b44534e57839a))))) (q (q (q (q (w 0x388c7154e598f72 0xbb408786689c57 0x114e3218452821f 0x14241f08289154d) (w 0x19442f885ef0a0e 0x23f46a384a317ea 0x240447f88cd11e6 0x1c1c3c287050f1a)) (q (w 0xd3c1ca870912b6 0xddc3f7818d1c1a 0x14b410e834706ea 0x9ac3d28269116e) (w 0x5f4478418d9c46 0xa263e188130fde 0xc6c3e58ca511e1 0xa240ba836d0746))) (q (q (w 0xa24139883e8513 0x23c2144cde504da 0xa2614487a51c0e 0x384a1bec37906f9) (w 0x388c0234395843a 0x17242eb88fb0947 0x34ea283c8dd0392 0xc742aa45098582)) (q (w 0xdb41b7883e8aab 0x23ce00184da8f87 0x19a2553cb9b1671 0x124ebc66113ae) (w 0x1832652ca01173e 0xa6c4bc834909d6 0x273e0ee89ce9a77 0x2bf460e84eb0c11)))) (q (q (q (w 0x13410e86890536 0x381e06982aa9bcb 0x38362db83fd1425 0x1a0a709c21d1c21) (w 0x384272dc37715fa 0x37c447d8e131516 0x8745454e5d809a 0x152c53c86da9cbf)) (q (w 0x2e2a36dc8ff0aea 0x29e447f865d10c2 0x2e6c531465d8a96 0x29e472e86db0cba) (w 0x23ec47f85750a96 0x3804550465d9be2 0x1e14339834f06ce 0x22dc4f1839b0e0e))) (q (q (w 0x1694326828904d2 0x23ec026821d0b36 0x1b6e4808e111be2 0x22dc4f1895f15e1) (w 0x1b6a4afc64d0512 0x290c72e865d1a8e 0xe6c3b1818c8cbb 0xa2413488b713c6)) (q (w 0x14b46f888fb110a 0x23fc47e8d47009a 0x388c6618afd1c3e 0x8746f888fb14de) (w 0x1b6e026865d0a62 0x87436d85b11cb5 0x13432e85311c46 0x258232ecdf111f6)))))) (q (q (q (q (q (w 0x37da36dc5e90ade 0x51427b465d8cba 0x387c6008a628ec7 0x32d427284d891fb) (w 0x16c471181c50536 0x258647a86850d06 0x19744b086231c45 0x25866f888fb009a)) (q (w 0x1a2c24e84e11969 0x258431b861b00a2 0x19746f888fb11ea 0xddc711449d809a) (w 0x37c447d804d093a 0x23d64da8a88893b 0xfe224ec49d1bed 0x37c447d83f98af2))) (q (q (w 0x297c60488f892c3 0x17ac2ea85d111ee 0x181c19e8c68936b 0x175447b8a5f0a66) (w 0xdf42f585d111f2 0x23ec24e865d12c2 0x1f0a303c04d1be2 0x37c447d860707f2)) (q (w 0xcc44f843f9809a 0x23c2303c04d07f2 0x114c33284b5195e 0x240432e828913c6) (w 0x37943454453893a 0x18dc0c649618cba 0x1c3439f845312c2 0x31ac1cc8cc30b36)))) (q (q (q (w 0x22141448e230bca 0x37c447d849d0cba 0x87430388b7069e 0xfe40238dfb11f2) (w 0x994026837d0fde 0x37c447d83f9008e 0xdf44af87ee831b 0x28842bc88ff0f86)) (q (w 0x37c447d804d11ee 0x183c2b7849d1202 0x23ec25185d5031a 0x6360c682c71be2) (w 0x2a22163c9b50cb9 0xa24328877d0e1e 0xdf645b856f110a 0x23dc47c853302b1))) (q (q (w 0xa6c41f85d50ba2 0x19741be860f058e 0x23fc0268df111f6 0x87429a415993c6) (w 0x388c14d809f068e 0x19742ba8a211bd6 0x37c447d818d009a 0x2da42998d3a813f)) (q (w 0x196c2ea88f714be 0x564137883f0536 0x23ec32e85eb0492 0x80c0c6804d1be2) (w 0x384c1a3409f813e 0x27c0238e230536 0x37c447d865d031a 0x14cc708409f809a))))) (q (q (q (q (w 0x388c31f8d3b0cba 0x19745b48df111f6 0x1b0c4094159809a 0x23e460e812d0512) (w 0xe643828dfb0d8a 0x388c14d8289069e 0x9ac3d2865d009a 0x37c447d8269116e)) (q (w 0x6341ca8346831b 0x23ec711829b02b2 0x136026865d1be2 0x2d720acc8f91bfa) (w 0x17ac47b8a5f0a66 0x564026809f0cba 0x6342998462831b 0x19742f588f714be))) (q (q (w 0x21a42ea8159013e 0x12ec38e404d809a 0x8043c3409f896e 0x16c45c741598746) (w 0x10ec21f89f6831b 0x230c13380028513 0x60c0c487b10faa 0x2792163c90b030e)) (q (w 0x5ec3f0437d8c8e 0xfe60a48744872b 0x114e0f28c1518aa 0x3054229821b1b39) (w 0xdec242445383ca 0x114e0ec845306ee 0x35aa231cc1d130d 0xbac29b84630682)))) (q (q (q (w 0x246c6ac84850582 0x8f40f3845303b2 0xd040f28c148683 0x9621a0c1e51b42) (w 0xbb4344864917e6 0x86c00683411586 0x80411e848488a7 0x114e22984638582)) (q (w 0x127600381491829 0xb74177445388a6 0xa7c64e42dd85ce 0x3212251c91b0526) (w 0x25fc5b5453798f6 0x118c1cd87050d8a 0x207c0c288e905e2 0xd041c680970f62))) (q (q (w 0x1d1448d85370526 0x128c4618453053e 0xe3410e80b0871b 0xb9c23182dc871b) (w 0x121216ec341071a 0x261a1a0c30b062a 0xe341be82dd043a 0xe36100848485bb)) (q (w 0x126432a854d130d 0x1e4395895b12f6 0xe6c51e87050e12 0x24f407388fb0986) (w 0x114e3ea881f0302 0x128e12c80950505 0x370c22945378436 0xb7c17082f104b2))))))) (q (q (q (q (q (q (w 0x114a2a6c2dd05b6 0x153401887450d82 0xb7c17082f10a6e 0x230c0e2834105ba) (w 0x121216fc38d0612 0xb7e16f830d062e 0xd1a170c94f072d 0xb6c16f821108c6)) (q (w 0x1743a242df85ba 0xe3616e82591b02 0xd341c681e507f1 0x26921c6c2dd1666) (w 0x1ec4461881f030a 0x374403c8095193a 0xe3414982e304b2 0x2ccc073891b069e))) (q (q (w 0x1746e8438d85ba 0xd1c1a582e304b2 0x261a1c6c2dd071a 0x14d457243f98c8e) (w 0x87459881e7181a 0x8741fc44538436 0x29144c343f9871a 0x246c1fc82e91ab2)) (q (w 0xb7c22985310422 0xb761c6821d05ba 0x87416e81e7130d 0x300c60542dd871a) (w 0x414083874485bf 0x22bc17d8898871b 0x114e31c8a6287f3 0x17e41a4875d09e5)))) (q (q (q (w 0x118e31b86890bf6 0x34ca1e6c3cd0acd 0xc2472b454d9376 0x174631f8cc08af3) (w 0x3bc24c89d31b45 0x2dc22fcc4c30bab 0x180429a8dbf0b26 0x5ca2fbc63f0bee)) (q (w 0x8920b9cd330266 0x272c16746019596 0x11ac22a46079b46 0x1262235c4990936) (w 0xd440dd449b8856 0x25045cf845286a3 0xbc417c82fb0fae 0x104093465d923e))) (q (q (w 0x1b06101899c8083 0x6ba361c1fb12f5 0x2a442cd41af81fe 0xe8c15c81588f4b) (w 0xbe40c08bf88f87 0x4941fa8ab68faf 0x2a409243f58242 0x1cac43940a9824e)) (q (w 0x3e432c8bd28fc3 0xb7e31e82de8cb3 0x272103c203040d 0x81c3de825b1ade) (w 0xb6c31e8a4d0526 0x26402e8ac6813b 0x1ef412d82351ade 0x18f452680310526))))) (q (q (q (q (w 0x35dc2b5409985b6 0x18f45c0857d15ce 0x24dc4a542078386 0xc404e8099040e) (w 0x984150829f05c6 0x99464240998132 0x35fc1da85c2813b 0x14c425386670b3e)) (q (w 0x2746828c070afa 0xa8431e81c304ca 0x81e030821b05b6 0x16141d883f30419) (w 0xa4c150863d05be 0x305411e8536841b 0x29343de466785c6 0x18f4103866704be))) (q (q (w 0x17401882db0526 0x97c3de40998132 0x199e149820784ca 0x261a3b4c769092d) (w 0x14c43c38a4504ca 0xa4c150897b1b02 0x29346338d7d05c6 0x20523f7c2db0c7a)) (q (w 0x88e11187cd10ea 0x219a41fc7ef1089 0x1fbc41f88678896 0x15ac2ba80d6907f) (w 0xb8c31e87ef107e 0x1e3a3f7cc670072 0x1a6404f483f897e 0x106e208841a90d3)))) (q (q (q (w 0x18f452686671a6d 0x18f42988c9305b6 0x114a442c2e30542 0x167c53783ff1596) (w 0x22141108a8b0b62 0x18f452687ef0542 0x2e7c084422185b6 0x16ec69b43ff8996)) (q (w 0x16043de821514de 0xa4c11088fd05be 0x18f452686670542 0x242a110c7ef05b6) (w 0x12743f745bb9622 0x80c106449d808e 0xa8416f8099145a 0x86c11082db0526))) (q (q (w 0x86c12c40998fde 0x108a106c2e30fde 0x19ec106806100aa 0x198c22483ff0cfa) (w 0xa8410182631816 0x1c5c1108007053e 0xb6c31e8a4d067e 0x11c04c849d0fde)) (q (w 0xc28f81088133 0x1c14f868b041b 0x18f404c82490fde 0x32ec254856c8133) (w 0x47421c890a8443 0xc5c2c082de85b7 0x10e62eb88e287ff 0x1ef410a823d1405)))))) (q (q (q (q (q (w 0xa841ff80470872 0x111c39b42158526 0x9ac33383b3076e 0x2f6210ac2150873) (w 0x18f44ff8d8303ce 0x2eb416c85368893 0x312c0e38545149a 0xa8431e821b0892)) (q (w 0x11e2224c0990526 0x112406b44799b22 0x11e41764215842a 0x18f43de831707fe) (w 0xffe04c82930542 0x18f4526831919d5 0x11e612d8c568893 0x26424ec5390341))) (q (q (w 0xc1d18a471ade 0x27ec3de8261061e 0x11e4149868906e6 0x270428f8d428a6f) (w 0x31dc22089150ae2 0x248c6a9890503aa 0x99c13082dd0a86 0xa8462980471ac6)) (q (w 0x5d429b84790526 0x157c56b44418746 0x110413a8269179a 0x3422220c4790526) (w 0x34fc48a89c30b4e 0x1aa46ab86bd18ee 0xa1434487bd10ba 0xa4c15082dd04c2)))) (q (q (q (w 0x15c462980468ae3 0x11041a7833d1ab6 0x166a220c53708f2 0x14bc48b8571843a) (w 0x194c3b9878d0be2 0x157c26489151a5e 0x1f3c2a285470aca 0x355c5e68d451aaa)) (q (w 0xc4418787bd0d52 0x1a2422082f105b2 0x11e414982a1050a 0x322c1ff42d98a6e) (w 0x14dc16c864d0626 0x283216cc68908f2 0x29021ffc57903b2 0x282c5bf88430abe))) (q (q (w 0xb641b5868905d6 0x78460d80468883 0xffc220836d141a 0xb6434482e9140a) (w 0x11061298d7087ff 0xba42208d650361 0x157c437836b0d12 0xdae16c83ff120a)) (q (w 0x245413485c71235 0x24142af8d2f133e 0xdac2a181cb0a8a 0xe7c1ce834687ff) (w 0x1106187830904b6 0xc245e6855f1a5d 0x157c529430f861e 0xc3c1b78347042e))))) (q (q (q (q (w 0xdac16c83ff0882 0xdac1ff8441008e 0x94c50e42d985b2 0xafc1748d8b04d2) (w 0x1a0c3448623138a 0xdae12d8a0c861f 0xdac178860f0eed 0xc446cf84ef1912)) (q (w 0x13ec187862f06d6 0x27ec13086830d0e 0xc461ce8a0c861f 0xc4413485c91235) (w 0xc4447183850702 0xc3c1c2838104c2 0x6c42c48408861f 0x440078d5704d2))) (q (q (w 0x342a188c6890016 0x2ff4176826701fe 0xc2434482e907aa 0x1b3c0b889f886d7) (w 0x1e408e85290e86 0x5d41b58073170e 0xbb40738db504ce 0x9a415f895317fa)) (q (w 0x1a2417483d509f6 0x79c642436b8612 0x984188836b04d2 0x2272188c30f0a8e) (w 0xc421b5c8ab0b92 0x23b2187c30f0482 0xc46134893d0b92 0x99c3da430f861e)))) (q (q (q (w 0x1414099817d1882 0x35121b7c8ed1046 0xe1661b826104b6 0x1f6458584371875) (w 0x5d40ce819b0f6a 0x23fc1b787ff070a 0x251428f882311da 0x67618782d9115e)) (q (w 0x32121b7c2971c41 0x2164412438584be 0x32b21cec8b11002 0x14c463b43ff84d2) (w 0x362c6f38b87052e 0x1026184868903ce 0x34d4537830f1ad9 0x31ec13482bf052e))) (q (q (w 0x96c34482ed05d6 0x3212220c30907fe 0x12f4657447984d2 0xed420e86928a5f) (w 0x184298859f0b86 0x1741878c7704aa 0x4640e08de70812 0xffc12d897d0206)) (q (w 0x9a46da8441038a 0x362c14b81e70d12 0x2aa208cc30908f2 0x13bc08e89c11aea) (w 0x6762b783ff033a 0x1d0c351833b06d5 0x59c08e812d0a56 0x12d426d83b500ee))))))))) (q (q (q (q (q (q (q (q (w 0x6745b780050af6 0x289c2b685930d06 0x35f401c82290416 0xb640848e0b1ae6) (w 0x7343b883ff04b6 0xafc14282691b6a 0x6846c58297057a 0x99c0ba84410232)) (q (w 0xc2423c81e70d12 0x1dc423c41098a3e 0x73418481090746 0xc4c2248a0c8213) (w 0x34aa08cc10904b6 0x12146ab811918ee 0x42413082490972 0x375c084c51f04b6))) (q (q (w 0x42608480470abe 0x4660fe8a61073d 0x32ec0038baf198d 0x3bc24c419d83ce) (w 0x122428e4229897e 0x2dc45df83d484ab 0x153458242d986e6 0x26604c82ec8613)) (q (w 0x8dc08c8d57140d 0x7f41508643158a 0xbac1778bd70582 0x331208cc2a10c86) (w 0x144c5f742378392 0xc3e0f485ae85df 0xc4e1d8862714f5 0xba21dac4bd0a4d)))) (q (q (q (w 0x317204cc63d0132 0x8ea1ffc3b108ae 0x362c001423b8a8e 0x20340bc879e8813) (w 0x34b20bcca750fd2 0x191467d44418a3e 0x89619182248893 0x21d229bc51f0e81)) (q (w 0xc2c566454d821a 0x15e60048bc48abf 0x1052189c3b90625 0x71c71b4415883a) (w 0x107631e8de6838f 0x317a2d3cd111909 0x18f451b45af801a 0x189e3448d3a8b8f))) (q (q (w 0x283a317c2410ae1 0xee41ff467b8c7a 0x8e636082388773 0x312a1ffc1871881) (w 0x6ac36946938d12 0x5ee0bd86948d7b 0x18022fcc3010bf1 0x1a2411046018646)) (q (w 0x676323819c8443 0x43a05fc3a7017d 0x18dc2aa410f8c7a 0x50e32681428aab) (w 0x34e21dcc51f0771 0x18ec5874695830a 0x1c5e3238a668da7 0x2f4a39bc4d31635))))) (q (q (q (q (w 0x11a3a0ce53009e 0x1ce425247718122 0x1834231860a894b 0x182e31b89a288c7) (w 0x33a427285f70c11 0x13961b98349155a 0x6f23f7c4bd0eed 0xddc6ab41bd828e)) (q (w 0x2a3c404480186f6 0x21d64d983b490df 0xf22442c8010d09 0x42464a45538aa6) (w 0x7540428ca28213 0xdcc4fd8a8291f3 0x241654a882491fb 0x141427a89b90fcd))) (q (q (w 0x5dc3e6491589f6 0x42440441778ea6 0x5860b08162922f 0x49c092819f0091) (w 0x24de0fd8b2e8093 0x2506004800d0135 0x12a163c2c7103d 0x21bc411494f8006)) (q (w 0xfe61fc887c92a7 0x224446182fb1279 0x258612e800292bf 0x253e136825b129d) (w 0x9160288245168d 0x1e9a4bfc2fb059d 0x22c24c3cdc1114e 0x268e51987e706ce)))) (q (q (q (w 0x24ba4dac6231399 0x13e24dcc8ed0ba6 0xf6a4e1c4f51922 0x38e24e5c04b1696) (w 0x73431486611a06 0xd5c4b949cd8d12 0x166411d85a292e7 0x157c4be80728477)) (q (w 0x2fea2afc6890616 0x1324e9c4831292 0x230a059c0b30212 0x134c25749e39b36) (w 0x14cc59c823a93cb 0x187c59e842093e3 0x3240db860c93ff 0x100425784f318da))) (q (q (w 0x147c220845f165a 0x281e4ff823a9407 0x1a1a251c21f0945 0x282e28c83bb0b7a) (w 0x12d425e8b1b0165 0x1036206850a941f 0x1f22285c2670445 0x186c56d4a1d8ba6)) (q (w 0x1fb41aa88b49443 0x2c46ee8e3c9467 0x29065108788946f 0x2f42522c1e10131) (w 0x25aa523c3190c8e 0x1b244ec8499084a 0x1632526c6c50e72 0x17ac430458d9b5e)))))) (q (q (q (q (q (w 0x271c5ba849690c3 0x5ec4504a538e56 0x297e3f888151172 0x28843b782c10f11) (w 0x8ca028c0511402 0xbbc565476f8a66 0x1e437688988f13 0x840278e528ddb)) (q (w 0x5b405a82d51b46 0x1b3c35d86f91326 0x184465786530efa 0x14ac217899d1192) (w 0x153426488331166 0x368c3764a2181d6 0x1b3c37c899305aa 0x28844f146ed81d6))) (q (q (w 0x1df429586550ade 0x231c26486ed0e86 0x1f142a6811510fe 0x23244ce89e28ddb) (w 0x1c0432a86110ade 0x1c0621784c90efa 0x2241efc3df08ed 0x44c08882d50042)) (q (w 0x1aec37c899302da 0x149c20387010d9e 0x20cc45988bb0a56 0x226075854d0992) (w 0x1be44c9824f05a9 0x11c04487430d9e 0x231c3e280eb0dda 0x343a044c11510fe)))) (q (q (q (w 0x40441a4477843e 0x1b0413d410181fa 0x153631f8cbc8993 0x147c22f86411729) (w 0xd42a687808ddb 0x214404f40338066 0x32cc6788d128e03 0x32ec05082bf03ba)) (q (w 0x11945f0860d116a 0x18fc2998a87106a 0xcc2488511117e 0x32c3b78b888143) (w 0x14cc5438c73106a 0x22dc3208033117a 0x142019c7810142 0x7ec5c94051848a))) (q (q (w 0xdb429140a19926 0x91428687bc848b 0x3292286c61b09ca 0x7e2288c61b0c6e) (w 0x33f41dd41f98412 0x31945b24209987e 0x148e6e7845f088e 0x24c649883670fed)) (q (w 0x241a4f1c4bd0929 0x288647b892f17da 0x1fda531c0091941 0x206e40d8a35185e) (w 0xbb417386430559 0x299e0e28ab8946b 0x38ca53ac1e91bfd 0x2a0e399872b0e1e))))) (q (q (q (q (w 0x324a547c0ff14c5 0x4254aca171aae 0x241a1bfc37f0706 0x1fc2c741938326) (w 0x36221c1c17102da 0x175c4754aa9843a 0x2f2418089e0956f 0x1aac0ac49e181d6)) (q (w 0xf1425e84988d57 0x21de55b88769573 0x1326264823d01c9 0x87467082d910a9) (w 0xe644624ab78212 0x2b2e135893a958f 0xde01b803112f5 0x106a566c30105a9))) (q (q (w 0x106e2d98b3f04a6 0x8746618afd0cc5 0x26ec42c4ad78d12 0x9a45634adb9a66) (w 0x29544864ac790ee 0x224c32e839b0e1a 0xafc1d784fb1b1a 0x33bc5c6892d138a)) (q (w 0x23ac71685d31a46 0x231448f842f0bce 0x99412f86a904d2 0x18b450545e790ee) (w 0x16c4691892d153e 0x247c4758e2d0ba6 0x21dc132825f0d52 0xc6431e82ea8c5b)))) (q (q (q (w 0x123e315848e85d7 0x22b460e82bb1541 0x1c4c2ba83e48cbb 0x224e15c837c87cb) (w 0x50a246c48d1be9 0x2b2a456c1e503ce 0x247e43b8805086a 0x8f40e2836d0505)) (q (w 0xe242f3862c925b 0x99412f86a901d2 0x109458b45e790ee 0x8c41f18dac8c5b) (w 0x2940538471081e 0x23ac40283ff0efe 0x1ecc48e88d910a6 0x99435482af04d6))) (q (q (w 0x2b1c36586af04be 0x5bc36287050736 0x21dc13488c51042 0x1ecc4108cff01d2) (w 0x8c6704887704d6 0x14a41f1801906bd 0x1abc39f80a70a56 0xd5c385870d134a)) (q (w 0x1ff42f38943070e 0x247446c88530266 0x231448f823101d2 0x9ac3d9808504d2) (w 0x208443b85c91276 0x97c354865d11d6 0x23ac2e4893b04ca 0x6643b8231025a))))))) (q (q (q (q (q (q (w 0x1cfc27e82890a55 0xe1c1ab870d15a2 0x6600c8e2c814f 0x3a610181fb0ad5) (w 0x3692118c1e906c1 0x1ca4235435f847a 0x6600c890c86c3 0x97c6c68cc31965)) (q (w 0x42445e866704ca 0x36341af834687c7 0x8741f189fc86bf 0x1744df43e38212) (w 0x1a2c2548e0a8bcf 0x32cc2f2830b144e 0x4242cf8d1d0506 0x3634100837d0c8e))) (q (q (w 0x20d45168061012a 0x2d3c04d44a98212 0x28b4254800d116a 0x25bc1da44a98212) (w 0x13dc27d88b90446 0x32ec6d38597118e 0x84c0738d8d0c8e 0x3340f38dc3116e)) (q (w 0x203441a80fb0192 0x4241be84a9043e 0x2145a7879e8953 0x42440684a9116a) (w 0x1e7c0bf81708953 0x230c24c826b0856 0x1dcc2e486cf0e56 0x231c26186550efa)))) (q (q (q (w 0x22dc2b78da7116a 0x15ac2b6880d0f8a 0xc407f8beb198e 0xbc425480070072) (w 0x4241be8d8d01ce 0xc61f181e70c8e 0x28a432784250ef5 0x2324042817f0c22)) (q (w 0x4241358d230f3e 0x15ac689856f01da 0x20d415d8039116a 0x191c51282ad16fa) (w 0xf8c00c803103ce 0xcba254c109116e 0x32c58c856d926e 0x79c3238109052a))) (q (q (w 0x1976086803107c6 0x19745be8e0b0951 0x4341f181e70c8e 0x12a6084880d0c9a) (w 0x22f414a820713f9 0x1aa6084865d8062 0x1aa415685c713f9 0xc40f384a9118e)) (q (w 0x22dc70a810907c6 0x197443144a98212 0x5d4453465d8212 0x1fa43b5815f0d9e) (w 0x14b430881730be2 0x1543cf88c71192 0x22d465d80790bce 0x28b413585c71a46))))) (q (q (q (q (w 0x39c10f84a3101a 0x6d40e482bb057a 0x197451282ad16fa 0xa1444c81e71c06) (w 0x1f1454780190062 0x42443183e30952 0x90450c40558c8e 0xa5c10187871966)) (q (w 0x79c08488bd0ba2 0x17942ce415f8062 0xa540e084a300c2 0x267c2248d870f7a) (w 0xc40f38109117a 0x191c1f1815f1c06 0x18443b34061945a 0x5fc46388c902e2))) (q (q (w 0x1f142e38d230f3e 0x31b408184a3012a 0x2df46be880d01ce 0xa5415f82bb0572) (w 0x79c32388bd0f7a 0x57c00c8031050a 0x5ce03c810907c6 0x72412e89410559)) (q (w 0x28b4030852d02e6 0xf8c0af8e030062 0x383c5be40618c8e 0x18410f8787052a) (w 0x191c08488bd1c06 0x57c01883e303ce 0x424431815f00aa 0x1560848e350063)))) (q (q (q (w 0x1866c68297040d 0x1f520afc74102d9 0x117c4e841738b92 0x31320bfc0190c1e) (w 0x62156c5330dde 0x6543e643e38a9a 0x12a66398018832b 0x1f422cec2091405)) (q (w 0x23043e745d1943a 0x1e6a136c27304da 0x146c3da45e79abe 0x9143118cdc8a37) (w 0x9a4130825b11fa 0xdcc55b424586e6 0xdcc0a48aa08cbb 0x204458088de8d53))) (q (q (w 0x2f3c25a8b008e83 0x49c25a874113f2 0x1e401581a105b6 0x6d401b81e912f6) (w 0xaf432e8a6f0d52 0x4b40ad834718aa 0x2ab466d8aa1043a 0x5d4133824506e6)) (q (w 0x98447e8b530742 0x9a405841a184d2 0x98447e81a11a0e 0x68410882368343) (w 0x1d7c0d0c109048a 0x42411b82170f2e 0x17f42d0875e848b 0x9045798683177e)))))) (q (q (q (q (q (w 0xdcc502826f046a 0x1432122c2450342 0x336c41e84e30b26 0x27ec084861b19b2) (w 0xe86191824506e6 0x36fc00285931c85 0x14c454883730212 0xf9c47944e38742)) (q (w 0x122447e80e9164a 0x2a445cb84e30c52 0xe8412281a114de 0x23f41398d0a89c7) (w 0x42442a8159048a 0x18a41b989fb0742 0x198c3448ce68a1b 0xaac10082030b2a))) (q (q (w 0x4241d088fd10aa 0x9142868cdb1b7e 0x270a155c32306e6 0x168a2d0c5950686) (w 0x1434485a105b2 0xe8415582b90532 0x143466d8dbf09c6 0xaae1918373048a)) (q (w 0x31624580c501c1 0x23f2070c31d0595 0x56c06280e10fea 0xaac1a483470d56) (w 0x9141b989fb0a1a 0x56452b8348818b 0xe84084885513f6 0x1f8c47e827306e6)))) (q (q (q (w 0x13da070c245018a 0xd0c00682270b2a 0x21540708c611c0e 0x3145568af30fc6) (w 0x6841b981090742 0x286c42a40c5848a 0x1392070c3730212 0x22420acc6230536)) (q (w 0x219a0adc7d501de 0x89e0d088450342 0x196c31882bf19b5 0xb2e08488828557) (w 0xb2c0d08109184d 0xb662ca82d88597 0x12b2245c1a101ad 0xb645798683057e))) (q (q (w 0x9e424542d986e6 0x294c2528aac8917 0x122c24e44a58c1e 0x243a245c0c50342) (w 0x1ce42b785270caa 0x1b140e8856712b6 0x2c9c4ea83bd0d92 0x1dda0bbc177162e)) (q (w 0x20543ee818b094a 0x47c0bb87bb1046 0xb2c113804d0a72 0x4b40ac801905e2) (w 0x29840318bf70b26 0x2ab427d89c51986 0x42419684ef0586 0xdcc24583a3018a))))) (q (q (q (q (w 0xb642cc40638342 0x15846ee80c58b62 0x23f40f7827d0d16 0x67c084804703f6) (w 0x9143b083a30006 0x5de03181a106e6 0x1220c5c3cd1605 0x62c08583eb13a6)) (q (w 0xaf472d85e50ace 0x31432d834307aa 0x9d447e81590c96 0x5dc4fd81090646) (w 0x9143b080030d16 0x12603181a106e6 0x1a2c32583d10acd 0x6f2062c68b1652))) (q (q (w 0x3141d785c1150a 0x31431c894a818b 0x31613e82030d16 0x165427886790cd5) (w 0x10545fb8467173e 0x27ec1d0867b0626 0x9f41018a1b0006 0x6841b983a3033e)) (q (w 0x42e12280630ec2 0x279c5498a9d1559 0x27ec084864b079a 0x6841b980030d16) (w 0x13c20c5c00900c6 0x62c2728c590cf2 0x80c50d83430b2a 0x1c004810b04fa)))) (q (q (q (w 0x4240cf8177018a 0xe8c001868b0092 0x6841b982450ec2 0x2efc556418b80c6) (w 0xd1c42a85a30bf6 0xc34581090316 0x67c0d080491436 0xdcc12287610746)) (q (w 0x17ec155418b80c6 0x42c0c5865b19b6 0x42406280070012 0xc3458177033e) (w 0xdcc12287610746 0x1e02480630342 0x12606785fb18c1 0x1a0c0248d490cb5))) (q (q (w 0x1a2c084800715e6 0x6841b982450006 0x14a46ea400780c6 0x21c205842f0e86) (w 0x32c427d8a1b133a 0x67c0ba804715e6 0xdcc12287610746 0x382024c0630342)) (q (w 0x156c02485b10b26 0x17dc2988a9114de 0xc0cf868b000e 0xdcc12287610746) (w 0x1e09680630342 0x56415f8d2300cd 0x1c6450480d70ff2 0x9140318003000e)))))))) (q (q (q (q (q (q (q (w 0x1e1b989fb0342 0x62024c5d71195 0x152413f406396d2 0x316306801880cf) (w 0x132070cbe70031 0xf9c2b5410b81f2 0x5de305801882b3 0x56631c857b02b1)) (q (w 0x30c41a5823d1a89 0x9946bd418b843a 0x35ea0c5c8ed0316 0x68647689230cce) (w 0x49c25a877f121d 0x9a446387d70fb2 0x390c15e85c9127a 0x15340d0889510aa))) (q (q (w 0xdc142821d11da 0xac4dc87b51046 0x1d6412b8097006a 0x4b403c833f019e) (w 0x26120d0c18b00ba 0x32640dec8c7030a 0x1e4411809b125a 0x62c02e812d1246)) (q (w 0x8740d08347069e 0x25c6f041ef8f6a 0x1760c5805d03de 0x9a40de41ef84d6) (w 0x1e402e81ef0f6a 0x6841a3834f025a 0x38940c58823043a 0x68631b836280bb)))) (q (q (q (w 0x2fc46598cf113f9 0x12fc46387c513fe 0x14cc28f88b7097a 0x1cac24d8bd2837b) (w 0x3e43a187390d9e 0x2e3411c879e83df 0x13ec22e842f086e 0x1724293852b1186)) (q (w 0x7ee45e88b503de 0xc25a81bd0f01 0x21fc0fd84bf0f8a 0x6f628f88b9116e) (w 0x6f470d80310f01 0xc640687831c6a 0x2f4a0decc1d008d 0x3e403c82b500be))) (q (q (w 0x7ee0ca87c480bf 0xfa113c50b0095 0x9cc136818316e6 0x5d43a9804b129e) (w 0x98c12e8d40807f 0x8fc11e80e28473 0x9161ba8d5681c7 0x95e5da862517c1)) (q (w 0x19c69181451261 0x97c1a38aa104ca 0x1eb2136c21d069e 0x9b41358399030a) (w 0x24a464285d7008e 0x9b638685cf0ba6 0x6141c38abb1971 0x97c40d87ad1b8e))))) (q (q (q (q (w 0x175c023826b04ca 0x173c2e98929190a 0x10a457a4185961a 0x9ce52681710856) (w 0x371a13ec0ed097e 0x9f43e8855f04be 0x32142bc8a431032 0x6c40ec8109117e)) (q (w 0x174c2eb804703ca 0xaae6a589b884ff 0x11c0f2827f0286 0x1c3c0c2427f8bae) (w 0x288417387430526 0x1eb46e384370616 0x3fc12f826b04ca 0x11c6a5892f0286))) (q (q (w 0x9f43e88c850bae 0x6162e98a431032 0x6142af82651b8d 0x1f44642827f04be) (w 0x174c521881904fa 0xba213fc5d7008e 0x9643448a870bbe 0x371c185821f030a)) (q (w 0x11c13f825f04ca 0x173c4948c850bae 0x290c40c827d0fa2 0x1b3451041858ba6) (w 0x1b145268739096a 0x29bc1b780e702e2 0x371c1858ce51b76 0x9f43e8825f04ca)))) (q (q (q (w 0x9ac3d684371486 0x11c64285cf1252 0x20642e9827f0bae 0x22b4155427f830a) (w 0x175c023818504fe 0x1bd445341859032 0x254034427f886e 0x25629989fe80d3)) (q (w 0xaae6a88b6d0eed 0x62165c45f0031 0x190400c42d98c86 0xcb631b80188627) (w 0x6214bc2970031 0xa7400c429b8536 0xcfe30f8018853b 0x621a1c6230031))) (q (q (w 0x182400c434b8c0a 0xdce299801886c7 0x621d0c5eb0c65 0x17ac29843a39316) (w 0xf462fe8018879b 0x621eac6030031 0x116c00c43eb8c36 0x105623280188817)) (q (w 0x6222dc63f0031 0x17ac15442a18542 0x117e30e80188553 0x62152c2a50031) (w 0x2ac400c42a38546 0x119e2f58a9c88cb 0x29a2245c5eb14dd 0x2b9400c449b8bd6)))))) (q (q (q (q (q (w 0x129656c8018893b 0x62256c53b0031 0x2b0c00c44e38db2 0x13c65a6801889cb) (w 0x2e3a285cbb50031 0x1d5c00c450d8bd6 0x14ce54080188a63 0x6229cc84b0031)) (q (w 0x188400c453b909a 0x127e24f80188a93 0x622a6c5eb157d 0x20a400c455b96c2) (w 0x159e63a80188ac3 0x622cacbe30031 0x17ac62844218842 0x168662780188b33))) (q (q (w 0x622d1c5eb0cf9 0x2d0400c45c19322 0x17de58d80188bbf 0x3922fdc9950031) (w 0x17ac6ae40e58bd6 0x180e66c80188bfb 0x62302c5eb1961 0x36e400c46099ace)) (q (w 0x18365ed80188c17 0x6230dcc6f0031 0x2d2400c461d9b56 0x18866cf80188c3f) (w 0x622aec55d0031 0x2e2400c46239b9e 0x18c65de80188c4b 0x621f4c3e90031)))) (q (q (q (w 0x2cf400c46339402 0x18fe41e80188c6f 0x62320cc210031 0xec00c464396a2) (w 0x192e2f588548077 0x62153c2a70031 0x2f8400c465b92f2 0x199e2f587aa8cbb)) (q (w 0x345a33cc5eb1149 0x27cc00c467b8bd6 0x1aa62f58df28cfb 0x3652177c5eb05dd) (w 0x373400c46ab8bd6 0x8ce11980188d9b 0x62220c4410031 0x301400c46d9996a))) (q (q (w 0x134626880188deb 0x6238cc5eb1aa1 0x17ac7014741958a 0x11f62f5847c8ea7) (w 0x623abc5eb1c85 0x287c00c44d989b2 0xeae1d580188ebf 0x623b0c5eb18c1)) (q (w 0x17ac0c646278c4e 0x15562aa8018831b 0x6216fc5eb05bd 0x17ac43641198232) (w 0x1cde39b80188ecf 0x8da231c4630031 0x2f9400c42378bd6 0x1eae52080188f2f))))) (q (q (q (q (w 0x623d9c9f10031 0x27fc00c47e9936a 0x1fe650780188feb 0x623feca070031) (w 0x1dbc00c45118a22 0x82610480188edf 0x1322019c0330031 0x17ac53144c98bd6)) (q (w 0x206e2f58a8e900b 0x62028c0510031 0x2b5400c407180e2 0x148e29180189043) (w 0x1e22414c5eb1c0d 0x1bb400c47898bd6 0x18603080188ddb 0x62156c2ad0031))) (q (q (w 0x68400c459d8b3a 0xdbe1b780188343 0x62018c0310031 0x95c00c483d9ca2) (w 0x6604a801884af 0x1e7a04ac5eb0555 0x19c17442ab8de6 0x7240e286890586)) (q (w 0x355c2a285648bd7 0x22aa2b2c6890f7a 0x135c60946f39302 0x213617d89769097) (w 0x214e058857511cd 0x2156131825d001d 0x218e44e85cf1151 0x1a1c34285bd1a3d)))) (q (q (q (w 0x103433941cd839a 0x2bfa206c6111786 0x1f021b2c365097e 0x5f444345bd92ce) (w 0x1e6a433c7e51012 0x305c43f486d9a36 0x4aa452cd1910ef 0x2292454c1750942)) (q (w 0x229643388a901ba 0x229443b831b1a31 0x21de6228876914b 0x219a160c2c10655) (w 0x10e452804310ee 0x1144458b5510cd 0x37468c4877914a 0x2ac0b448a990ce))) (q (q (w 0x305c43f88a910ee 0x219c0ba88a50086 0x11341a5404390da 0x10e02185bc8157) (w 0x180a0b4c3731551 0x188c2f445bd847a 0x10dc15543e987d2 0x12f43f789c11686)) (q (w 0x22e44f786da8557 0x26e42f4856f0556 0x69406142ab953e 0x37540bc87ef022e) (w 0xaac4a483f1068a 0x1a0c30783e9009a 0x8f41958179008e 0xb34138826f04be))))))) (q (q (q (q (q (w 0x16fc2a481c30392 0x72c4f3851709f6 0x45e11e86868187 0x16fc2de85bf0186) (w 0x11c2eb82248187 0x15fc2f4825f1292 0x5e62df81cb13ce 0x45a0e5c12d0b05)) (q (w 0x39208bc5bf02f2 0x45e0618117047a 0x5e60e4837b0c09 0x3892155cbb11745) (w 0xe5a195c77d0caa 0x22d41a2c65112ba 0xd121bdcb4311da 0x16b433b434585f6))) (q (q (w 0x1c8436a86d106b6 0x7d41ec80290792 0xd6e4e5898883eb 0x4a1ecc27907b5) (w 0x320a009c843030e 0x99c02343e987ce 0xb2c43c8c3487e3 0x18922c1c88b13ce)) (q (w 0x159c25482330196 0x173444642338626 0x20b45ac8567911e 0x2b8426585f709a2) (w 0x12a415282cb0a3e 0x68a2d6c88b0466 0xbc2f380af1a32 0x5bc07380790966)))) (q (q (q (w 0x1b14404804302da 0x1cdc25a85270e72 0x168420c841f0bee 0x4b40a281490a3a) (w 0x147c02184ad0b5a 0x222c11985950596 0xbe189853909f6 0x35e436780e702d9)) (q (w 0xbc29385130e86 0x20242fb84b5110e 0xc4c02181490b42 0x222c11982cb0a3e) (w 0x160c2b3402f89f6 0x147c55a80390ad2 0x12b444586250aba 0xc4c16585390b5a))) (q (q (w 0x20b430e8bbe8073 0x11942d6875d0072 0x8cc25482a50bf6 0xe618985391116) (w 0xbe01c812d005d 0x5242d084a10bed 0x222c119802f09e6 0xbe165851f0626)) (q (w 0x30ca01cc5d31119 0x220c717802f06e6 0x114c0fe885e805f 0x116c37a8c9307ca) (w 0x2ec4ed816e815f 0x30b434c87250116 0x3cc07b871d13ee 0xeec59a88968347))))) (q (q (q (q (w 0x10bc0d1846909fa 0xed458f852b080e 0x10c440882b1112 0x1bbc017804d1116) (w 0xaac1dd404386e6 0x1bbc22d85b10a92 0xec42ef41a386e6 0x68c32784ad0ade)) (q (w 0x1254226865d0c1e 0x1ce439e872b12b6 0x2bc44a89e90086 0x222c22d8373055a) (w 0x224401c802f009a 0x26aa021c87d0b92 0xcb430f83eb13be 0x10c44340af8b62))) (q (q (w 0x2467881ec8087 0x14ec32e861b00ce 0x1bbc2bb83bb0816 0xf8c29981ff1956) (w 0xf14446845b06e6 0x1344458043077a 0xaec1544043805e 0x25604a88ec83db)) (q (w 0x1edc679818f0a51 0x9ac49f418f9222 0x2b5c1e641fd99e6 0x32ec10f83cc83ff) (w 0x150c67142a598fa 0x1b425e8e248557 0xaee43888de855b 0x1e9a1f1ce1b00a9)))) (q (q (q (w 0xb0c54a4419907e 0x99412f8453168a 0xc346d38c5a883f 0x2182155c2ab062e) (w 0x11a631c8e4d09ce 0xec61d8857b0935 0x12b64d18ab31191 0x238a289c8751491)) (q (w 0x1724471451d908a 0x15c402345339236 0xecc61e85e88a73 0x14742a38545076e) (w 0xbec25e85e08767 0x14760838804876f 0x25121d9c3b30a65 0x268c44c453399ea))) (q (q (w 0xcb402844ad895a 0x14ee4f5849680a3 0x1c7a2a1c2f90c0d 0xecc1dd40138026) (w 0x13361d984cc8777 0x29722a2c3b313cd 0xecc28545478766 0x461d980108a17)) (q (w 0x2a007c3b3001d 0xecc265400b8766 0x127e1d9849e8997 0x2d522a4c3b31291) (w 0xecc5cf455d8766 0x14661d985188acf 0x31722b4c3b30f79 0x5718766)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14966702233),(2,75264709168094750700929176),(3,139102583791803),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413281),(10,136904835449001),(12,1121525515335147634),(15,2535548817783202240660741470543901),(19,846849518089030855946956030024),(23,118209714733110),(24,1004408280489803840),(25,1058451475145834560),(27,1058448728514551943),(28,126456051654710),(29,933918),(30,1004403328727646255),(31,9187482957537333747745),(32,65289410679054060817121415),(33,581888040229869106081342677015),(35,1425454),(36,548911),(37,10201727009),(38,14362787926),(40,1139547609688113266),(42,127005874454574),(43,544755279439118145865691332752),(44,1966127),(45,111611974123661),(46,1116995523670302840),(47,38386042755045811436402874698680238111),(48,72846304054465343981478002),(49,15503966322),(51,134702188298408),(52,61057211016662830317445259),(53,1117028513717321907),(54,1917024),(56,1058448729051324530),(57,9076626847211648532614),(65,16108044367),(67,9664061455),(68,5030619471559233034823523358998559),(73,11843327642267988451354),(74,5111781285532056648456095901614112),(76,1121499123901980838),(78,15436472489),(79,123314123386405015691821122),(80,75264709154589450182246574),(83,64470093344386203849763575853694058513),(84,65288783350142316842197135),(85,1108019663919267923),(86,86322065752142),(87,9335174030111171969138),(88,1966314),(89,14362820694),(90,708186330525489717430808944659),(93,103375628089503363965288518),(95,2028471242300489109506482273075206),(96,111838108835827811588161620),(97,1139543208486649911),(98,1108009767241400434),(106,1058457524204880006),(107,1966254),(108,106389051186294267465375761),(112,1121520566123511922),(113,66498742309034908879921304),(114,9335169526508390031475),(116,135255433986217),(120,117570471175457090184601610),(128,7932964726946336424000),(132,1581239),(133,963870379506655255),(135,75264192524140601371189414),(138,1116998272919207993),(139,139104395567159),(140,842273745968218226),(141,11342585902),(142,131951059804241),(143,117659959230487),(145,14905428604010761609222),(148,571997215149653851487989866643),(151,128653061644312),(152,123615100178952994481725446),(157,15704719384),(158,1022419930287661190),(160,842269349062525062),(161,8486502173637977514081),(169,626472924587570509999622258840),(171,12986944725439192760335),(172,1121523315372531878),(173,8855256894083166822423),(175,3189124992620875076991142087282901425968005126),(176,5111711971772808855189187672096916),(178,8228076619821747495046),(180,76171182131349937167130738),(185,131951596527640),(187,1139547609016713330),(188,9335169523759543853171),(189,2398342459004633096206),(191,6369285749149453444557287637614651),(194,69521130658506892114133023),(197,9150643509288452178040),(198,76473708761182572816007283),(199,12987642814170781155357),(201,1035911484024758359),(202,83567246057496),(206,69823804974938738677637293),(208,1121515066619011186),(209,9335137998015349686386),(214,1917102),(215,824242854582894678),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(221,14905419600110310195234),(222,1058448728715903022),(223,95117554827398),(224,99515601338502),(227,9187564038826791084185),(229,120959835725851),(230,9335137989766931775669),(231,194620672491619),(234,810742502202146832),(235,10847144907794660253702),(239,1107986124989735047),(241,1602473784304346536324238242103311),(246,851282596369686643),(247,106690950599804599530684447),(248,623996741613367464854040150130),(250,284361177711570094190534982157241524557111771856691234),(251,8523400165387373060246),(252,128102769434758),(253,105563317084184),(254,9297947211261641760849),(255,616564265637483240389422211187),(258,931039717331005828323848421448),(259,1085492866602918063),(260,8671010171516301705330),(262,1004398384549871750),(263,10994736874783114616842),(266,76171514118675878886400139),(268,26296534905579585044480031),(272,69823805015469484915482758),(273,12886147105),(274,1139547611097399374),(275,11745296417),(276,12618009843414642122777),(280,8671010148973494280327),(281,8412733229337324994674),(283,9334894774494520754291),(284,1026919682832212110),(285,1058470170803470504),(289,10551974491763392094230),(290,8375673092609590755485),(298,1135041811104497820),(299,623996741871657937073822146674),(310,15791448857819310727199),(313,240186967199484584104573526038),(315,1085469776858456122),(318,29319661214943689786515481),(319,29319845682366284872990737),(320,8681480432176133911903036615426074),(324,117269494288329120636485649),(326,307039356319737415769300418588),(327,36272091640008663909163026),(328,29319661151888348744564767),(331,100617462112370),(333,102816485367922),(334,99517816004722),(336,102816619585650),(337,100617327632498),(338,40878446636895840255945047622575767667),(339,73752813929218680074698866),(340,837769598330101875),(341,75264709109544105308250284),(342,136355146047575),(344,37783211944482009621430304),(346,8523413698179507732623),(347,10551893420373096783894),(349,117657945448526),(352,9150449855604658192552),(355,131956361527329),(357,14430134386),(359,11806479192865622130720),(360,132504104632398),(364,16577388658),(365,16107307089),(366,1080966727188471920),(367,76171514159206626265301107),(368,19647258430245742634549270),(370,309521584070576447957741568032),(373,1121496924475826326),(375,1139547061341495411),(378,123617129618052973334986786),(385,9187564038827596390553),(386,1441218405574451232),(388,37781108803955435071840278),(391,9076838540037326233735),(392,136352395288696),(393,16577650802),(401,139104932995265),(405,15939103901042480971832),(406,16712130674),(415,136905640812658),(416,8855270421928506237040),(417,139104664068210),(418,36574286156377732552253472),(421,1108019663920054386),(424,1000285777286429109445917474850),(429,12147884065),(431,69823841746828046554751146),(432,123323051687096784127180818),(433,1108019662846050418),(434,240186664709775253519741476889),(436,9298239962829606887517),(437,16107651130),(439,8228072115122340020338),(441,129208120270962),(445,614076294640027436117242904608),(446,1040432131183337622),(447,8412584596254762442899),(449,7890565457472423925014783756255249),(450,15436472493),(451,1441220604597854240),(453,206716307021912),(454,8855405529915917942896),(455,1058470169931014317),(458,11806208973589243486237),(462,86447494099214436525146126),(463,1026919682631098536),(464,1135041810500321395),(465,842271545871089778),(469,76473745654662473360932978),(470,14794739153262386675778),(472,76171514222282861786505331),(473,229),(474,12987052816778924843040),(475,36574175444400187866800160),(476,139102651064474),(477,14228750536),(484,12027736546106405347334),(486,15705333875),(488,134705409581170),(489,74357424408490929508499590),(490,124808731189362),(492,132504104435745),(493,10470162465),(495,136128400686889749762659555718424179056646),(497,1040454122355482688),(498,75264709154589450182508717),(500,1108012516490420390),(501,139104933027954),(503,1121531561172869304),(504,12953198638),(506,564567458592767445992035500180),(507,1116992768381034553),(508,9150449853955188408377),(511,3579082724898160984081),(516,8523400165938068603033),(517,14295916658),(518,517249969361716922252418927612285914939420),(521,1058467422225785007),(522,14161174642),(523,9335174020214291865753),(524,684626314170916880),(525,75264524660127113913163943),(526,1121515066753458342),(527,75264709154589450316742831),(528,9187577556224219463794),(540,1085470326815875247),(544,120960709116018),(545,1085492868750647441),(546,1085497268072161425),(548,1040455773166362759),(549,1884207),(553,1121528813870317752),(554,1522279351851835410),(556,129758144053387),(557,16577781874),(558,9298023790046486437952),(559,136905641074802),(561,8338874180054748971122),(562,118211057238130),(563,1103499570611110003),(564,76171514199764864320847987),(565,103375628089502813068115986),(570,1085492866602918033),(571,1085496716571304075),(572,15436619951),(574,70730351765679526212878451),(576,4462635250374772020399927075176592),(578,1080962878159519856),(581,15436898419),(582,606662256222175263997708968090),(583,75263749811297729922900116),(585,106115422855322),(589,76171514222283411542409331),(590,1017928977057505394),(591,1139547609486778482),(592,14564114486),(593,594282250333222840224126910603),(594,9076816019840971260018),(595,14564253847),(596,124259243802738),(598,1135012671697158205),(604,16174817326),(608,9335169524304802873450),(612,5132063720829809704225343093735539),(613,136903762043084),(614,119311441690777),(616,69823878770938177635582066),(618,106114952863856),(620,74962403881174953736159346),(625,14899667058),(626,842273746773524594),(627,9187564043226314383574),(631,136353804386393),(632,1121511768218574962),(643,14362714198),(644,1121531562716274869),(645,76171477279255118197964914),(646,9335169523761758765171),(648,626472923923384140555722621042),(649,299610809352780439751368302624),(652,139103053611165),(653,1116971880478400527),(654,74356870844021537101635699),(657,999917328803168370),(663,106390084357094681826557981),(664,8892389116448459006066),(665,1135043459901522009),(666,15705358563),(667,120960708993171),(668,1062978719843835950),(669,240186967199498103152007438358),(673,309519768837001461512527880214),(674,16980353224),(675,118211661627592),(676,14832836817),(678,9298280544710786883699),(681,98531328466168114862940166),(682,1121523863517569138),(683,1058470169796780186),(685,8191327264456335057010),(686,14832697501),(687,8228072115123816439946),(688,1121515066753458290),(690,69823694141348060060778662),(691,136903761952921),(692,98968060395688),(694,614092615507837906897136189590),(696,1139532765609918618),(697,13282160193960348811304),(700,126458267099283),(706,1080992019110232232),(707,74962293209726508034818248),(708,74962477695182193261084838),(710,564568062428483459448483029142),(711,117570471193471488694116358),(714,124259243827314),(716,6899902034917157068915),(718,609137532243732158443945558130),(720,609134810537117336373589590070),(721,134705007009907),(723,126459005214798),(724,2535581007851665260734022372622370),(725,1878069771875745852),(727,1053964371145973907),(732,139103993323693),(733,1080981568514555993),(736,76171477328791963507769458),(737,1135039063399170220),(738,76169447853639547732762748),(739,9187564043223428407462),(744,15436283928),(746,284752808613717738307371589657),(748,14352071350785258668078),(752,36574175444400737622622240),(755,819734300642762767),(757,1103504516534673574),(763,118761685311602),(764,36574249186331140179812377),(765,134155586953330),(766,9298239943588489093232),(767,12654858277971051143182),(768,76473745654670720771915854),(771,309519768837001462063827255318),(772,1098993770350174322),(773,1139547610493157490),(774,1121511768487010418),(780,13724918087124272185396),(781,74357276780479199505956978),(782,118208976740466),(783,9335174027361922908274),(784,1761394),(786,1026938922876452978),(787,1017936123883069554),(790,217903744039531901117022855194),(791,1058470169796796589),(792,9335160511062731038834),(793,1139547609419415666),(794,1135043461982617780),(795,1121520564311597170),(799,9335174026812368273522),(800,1058472919582457970),(801,9187537021625127215218),(805,6936818044912748806259),(811,1139547611097038878),(812,26297162157928485549760526),(813,1017936124017287282),(814,1099007517198532722),(815,4665484103398464085158647520559118),(819,8375659580162179407987),(823,1884334),(824,75264672153005564112576664),(828,8523233532751855820915),(829,74355800923858062693179507),(830,124257096065138),(832,75264709168092000109895850),(838,14351864145614343323654),(839,96216999133280),(840,14499438098204019736582),(841,564568062428483459448483168406),(842,2914878328410294370321),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,3449143),(847,3481969),(848,3514655),(849,3547451),(850,13651153631026661179442),(852,626472622171607639805522198643),(853,74356723270068946821365875),(854,1582191371073917348503010435743750),(855,3481873),(856,3547409),(857,8707921674059747000488),(858,9298275991627162722397),(859,609133904838885837323243815058),(860,3514649),(861,3547417),(862,262473513392659557448776220682),(863,188030850195478),(864,1139543212648169641),(865,1058448728514699406),(866,3383583),(870,8412683672147090104434),(871,3547423),(873,75264635367608206870896850),(874,14499591248083033849922),(875,14905473672996545216558),(876,68915708536074926610923634),(878,14462706746241732370438),(880,10884029409635961733186),(881,702630267856855070),(882,3350827),(883,3383599),(884,76473745609628124609700009),(885,16980484143),(886,118207097659506),(887,132506923581645),(888,871585959133831136440144814112),(889,8855301948774091194429),(892,3547447),(893,3383611),(894,3416379),(896,3189142692455342283396361881810283811928391690),(897,80273610948675),(903,3547457),(904,3187043),(905,1121528813870252205),(906,3187015),(907,4685689757393953241241532473016346),(908,1135043453391888462),(909,14942313105852063088706),(910,15052993570294320398402),(911,80273610948638),(913,3383631),(914,3187027),(917,3383639),(918,1139547610493149365),(919,16174817359),(920,3514711),(922,2015447),(927,3514721),(928,842273747041992818),(930,1080944184179867760),(933,1892567),(934,15436316700),(937,9076635854412849684595),(938,549706433878633453079281008662),(939,6936818046562150465651),(940,1116972981198831736),(941,37783211994006760236449824),(943,1139547610493419634),(944,1103481976277581939),(945,990907380299948189),(946,3416435),(947,6899902032168378056819),(948,35063091916325800731099158),(951,9076856557181527548018),(952,95662813470735),(954,3579082729848245280797),(955,36574286124867380446691360),(956,26296350451642499535708185),(957,13909241392326823297038),(959,3579064710499651502097),(960,15436611648),(961,12886179873),(962,3416445),(963,125356406562984),(964,76473708761182573352919155),(966,3383667),(971,9187586558474799693938),(972,76473450479738993033724076),(978,1121532112740901034),(981,626472924587498453504558989426),(983,136905372803119),(985,75264303281175584350568562),(991,1085466477786701902),(993,8412584595705744941216),(999,810742502202212376),(1003,2398324455051618361358),(1008,15237447501882203758617),(1009,1139547609687875765),(1012,1139531664151781490),(1015,36574286124867380379582496),(1018,1121525514999603314),(1020,6862796847897752903769),(1022,9187537018878160076914),(1024,1139535512979595432),(1027,12952797263),(1036,1884256),(1037,74355800919350063542624371),(1038,128655746220065),(1040,999917878961684594),(1043,8523395679932774531207),(1044,950359589014364275),(1046,819735405792378934),(1048,837768498281513018),(1050,864771402066083904),(1051,3579060206902842753046),(1053,80273610948686),(1054,16107987058),(1058,1425487),(1059,12952657950),(1061,75263048690874751508447377),(1062,309521584070553915114050027549),(1064,8296213655892576140887563882840074),(1065,16712024297),(1066,1026919682832212107),(1068,10551803340134145040398),(1070,1135006073687965820),(1071,819754099772031030),(1072,76171514222288359344644211),(1073,15704997946),(1076,16617317561422626556905373725637033990),(1077,12080783407),(1079,864791192133902366),(1080,963853889651286094),(1081,12618009843415447429145),(1084,626472017708697830293858042057),(1085,1115169304938632429110081844723050369817632774),(1090,9335151504415446753448),(1097,8523229028602338467990),(1103,1117010367815032890),(1107,10551893412126692392977),(1110,8191178623677325320289),(1128,106394769933687039560712224),(1139,1917158),(1146,36573585126067982733598752),(1148,6641602578039987363855),(1154,1134986279256711183),(1156,2398346975798534291481),(1162,549706435059391727324541722682),(1163,12952453150),(1171,1139535513248047272),(1177,79171347398689),(1178,9298240006262598221958),(1180,16913350780),(1184,9866182799),(1187,1884273),(1189,16108011694),(1190,2629919),(1191,122608499925025),(1192,614092617278932527193330368646),(1193,1116998272918429726),(1194,238048629948448),(1195,157784281120800),(1196,1072112597870639041122626953241),(1197,3449209),(1198,3088705),(1199,9150666030035837517881),(1200,122607157584017),(1201,8296213655892576140887563882962958),(1202,26599578134303431016497166),(1204,36574286124865180886564896),(1205,12986944725439260139551),(1206,2892063),(1208,4464580488031405129753),(1209,4612172457769041354784),(1210,309521584070553915114385768480),(1213,1058448728514674830),(1214,8228076619822955438215),(1215,96718677800160054364004384),(1217,1058439924568932382),(1219,86443509197128211359801366),(1220,12886081569),(1222,11437526296992653131814),(1223,120960373571611),(1225,10551974489564368805902),(1227,2629947),(1228,309514328670813196232205615135),(1229,1891529437762207758),(1231,1044962122311065775),(1232,75264709154589450182254767),(1234,2398346963154150539278),(1235,1445722007819452472),(1236,309521584070576447957808676896),(1238,15503966423),(1239,963850593868234838),(1240,37783212025555599678210098),(1241,2892097),(1243,138548935098401),(1244,16644882552),(1245,2580767),(1246,3579082725450198769693),(1250,139104060121269),(1251,3383607),(1252,36574286084320138514333728),(1254,9335174024612808425653),(1255,1108012517094187177),(1257,8892375604000712237256),(1259,616568497062287809880083726488),(1260,3449175),(1262,26599578080260235488083990),(1263,1139543212648243401),(1264,36572035410387666330664985),(1265,12618117935304398225478),(1266,75264709069012260095205526),(1268,1117010367546597430),(1270,75263602133733207933354120),(1271,1116998272918749241),(1274,1581152),(1275,14315123807345938333762),(1276,1966110),(1286,68916999794653686249390248),(1288,56825306493165181198278796),(1289,1062978718233223343),(1290,1292568831142920221),(1291,1026919682631073959),(1297,1121523865061097589),(1300,26599578080260235488075790),(1301,131953878229050),(1302,1040432130981970062),(1303,1884190),(1304,1916958),(1305,864776895597092923),(1306,56221839838157080735432850),(1307,1917097),(1308,12885426223),(1309,12886327360),(1310,2398328948755641057294),(1311,16712015902),(1313,15436791894),(1314,9187518983037966016681),(1315,1121523313090437255),(1316,11806461178467179749408),(1317,1035930179346415643),(1318,710606902247952746125117874198),(1319,9076640358562769608851),(1320,1116976276981882958),(1324,596758433233301074223644999712),(1325,1058448727910498350),(1327,7084387479603508289550),(1328,102816753819802),(1330,5756032712776511356943),(1331,131954281717904),(1333,9076847545038497456278),(1334,16174817310),(1336,1135043453391888414),(1337,131947905556510),(1338,74962477695182193261142151),(1339,455612715245090992391564951686),(1340,135797739929686),(1341,1139544861445783740),(1342,2398346977998295793690),(1343,3579060207452397232153),(1345,849264650346164774728439889952),(1348,1441218405574565920),(1349,1139543212648317098),(1350,1139544862318485724),(1352,16712130787),(1354,616568497394396776992341328040),(1355,999920077649698963),(1356,139104060407989),(1357,11585073225236054728730),(1359,1085497268072218825),(1360,1058449279075868826),(1361,131947905556497),(1362,1058452027854921882),(1363,75264709114057053536174249),(1364,9298240006267967332527),(1365,1693481561116835896),(1367,106394622395774242019573792),(1370,9076798001593969860743),(1372,103367622153040725921095702),(1373,1139543212647948445),(1374,1053964373361049804),(1376,13872496542762007986201),(1380,14965981262),(1382,11437526291493953937430),(1383,12885540897),(1384,3579082729848245288992),(1385,12987016787981636993041),(1387,75264303285683031262011567),(1389,37781108803955435071840270),(1390,9076798001593970139286),(1391,864787345454268480),(1392,122059885224090),(1393,10551929440923711389721),(1396,309504657042854804172140847118),(1397,1292566082363932698),(1398,616568497505077240885111349426),(1399,16926990841650492131688462),(1402,29319698144468883111936022),(1403,869298094524833945),(1404,1121530463204991160),(1405,1855549571292463129),(1406,134702725243050),(1408,29319698112917294823981070),(1410,10551803340134145040406),(1411,8523395679382683443335),(1412,9297861653862831333457),(1414,15436562490),(1416,8855401009271242760281),(1417,16926990841650492131721238),(1418,29319698112917294823981078),(1419,26599578080272879938953242),(1422,1085494518957400233),(1423,12987052816778052313120),(1424,4990044759108075033841701679734806),(1425,8412715207792929251482),(1427,10551929453568162258970),(1429,4612122915974116999197),(1430,9076798002144061571207),(1435,8523413698177427456135),(1437,86445058993886516537311264),(1439,1121528814205984976),(1441,1116998272918601785),(1442,1121530463808970968),(1445,106115020071065),(1451,1589839395187032124),(1453,616568496988527867829474181320),(1455,11437373169657520209951),(1457,106115422896285),(1459,1139544862318362829),(1461,10551893412126692425745),(1462,1134992874514653262),(1466,93696068076206599713513494),(1467,1121523862846480534),(1468,15503966391),(1469,277331515939597768003812868140),(1473,1292599617871151129),(1474,26296202859679909463449626),(1478,1139543212648267957),(1480,103366643630131),(1483,16711999710),(1484,8744815161660094955674),(1486,37783211921949166198521888),(1488,11806461196059701379097),(1490,1085494518957662409),(1491,2398328957001978265617),(1492,9187482970185811812533),(1493,8523422700980447428758),(1497,1139539913106366621),(1499,12618117929806504124441),(1500,129208119345182),(1501,9076843046386672410790),(1504,96721149956649937485103136),(1505,14020088512500852293692),(1507,5050916748228279694518374927654944),(1509,130307027779789),(1510,98967590600800),(1511,16106913871),(1513,10551929453568162258958),(1514,1121530462130856089),(1518,1139544862318485597),(1519,11437373169657520111647),(1524,194068164837408),(1525,968374537145409671),(1526,12987052816778589241376),(1528,1121523315305160857),(1530,309521584070535900715876286496),(1535,76473745654662473696542925),(1542,116009685147786),(1543,15704965174),(1544,3579064711051689263136),(1548,563003285641371677),(1550,1058448728716075162),(1551,126449676247070),(1553,14020088505352482938909),(1554,8412557571358597644445),(1556,12214255663),(1557,1085467577498910736),(1558,123615100291544634567647238),(1560,102816485294234),(1561,15436529718),(1562,16107618358),(1564,106115422830749),(1569,8892393620048891740359),(1571,9076843046387410395305),(1572,309521584070535900715809177632),(1578,103366643761299),(1585,4990044759108075033841701747089430),(1587,842273747645841542),(1589,1135012671898673308),(1590,98416425255046),(1592,1022423230030520473),(1596,16108011616),(1597,1040432681274695830),(1598,788210208669253766),(1599,1441187618846122001),(1600,1135039063399309484),(1602,1966310),(1603,1062978718233125037),(1606,11437499272096421175334),(1607,1134992873239355453),(1611,16174424110),(1612,1026926829993582727),(1613,963868736749756550),(1615,12617969311018801094687),(1617,98967590600734),(1619,102265051004955),(1620,1080966175620202523),(1622,1966176),(1623,12987070831177165439005),(1627,9076622340865188372615),(1628,16913318012),(1629,9076838540038198575238),(1631,1035945574924869696),(1633,102816753819818),(1635,6862977020473640075402),(1636,1139539913509134509),(1637,1139539913509036205),(1638,102815948423322),(1639,102816082665626),(1640,1053964372689502346),(1641,102265051635847),(1642,12986944725439192760337),(1643,126453501517840),(1647,37783211921949165929889821),(1648,1058470170803527855),(1650,1035907084434268175),(1654,132503232176158),(1656,1085496717980590253),(1657,1134986279256858705),(1659,1058467972987986059),(1660,14295900304),(1664,122059884806237),(1667,1103511113872875695),(1670,385054),(1671,132506923409578),(1673,131954280882240),(1674,139104127639582),(1678,15772237997),(1680,9150666051479267958950),(1681,1139544862318485692),(1682,702640713217220636),(1683,8006850813222590808208),(1684,119311374590104),(1688,11584825526706189361181),(1694,16108011550),(1695,9298240006267967209642),(1696,8412526041763293757582),(1698,1116991675178483832),(1701,16711925943),(1702,1117024663345430617),(1703,68725718106141),(1707,124806650757288),(1708,8412557571359201657000),(1712,12987016787981636984849),(1714,102816284008587),(1716,1080949679992610849),(1724,609135416291474911569611686038),(1725,136355548954703),(1728,824254950485975175),(1730,1139543212648104124),(1732,1135039063265132714),(1734,1040432681274720431),(1735,122056126210131),(1737,1080925489730166817),(1739,2877984840262942375950),(1740,1425438),(1745,11437499272096421175318),(1746,1022419932166848682),(1747,1121521114201645228),(1748,4503214924862473048370571058618457),(1751,8228072111824878903446),(1752,616563961856321683957622693966),(1753,98967590600782),(1754,9076626847213997572243),(1755,15705358383),(1757,129207784300683),(1758,963872585039691799),(1762,12987052816778924785689),(1763,1035926881885814886),(1764,1139532765609566362),(1765,1035933474257379361),(1769,11806208974138932191257),(1770,786479),(1772,1103504516803125429),(1773,1139547059998621724),(1774,1916975),(1775,1121498023584800846),(1777,1107989424464371878),(1780,122408351372412926619615298),(1782,71031291808897980798419078),(1783,123315045737123898500644930),(1786,71636972226331059042861204),(1788,74355800923858063028699251),(1794,1932097572362125344),(1797,117657945956491),(1798,1139539912099848367),(1800,15705227350),(1803,1040455772025577647),(1804,11437274089915626496022),(1806,113643639274792352479641625),(1807,1121530463808970936),(1809,1085485170021490774),(1810,16644915320),(1811,70125925533155687133732935),(1812,1400667868462891030),(1813,963869288048541775),(1816,86441406191729420733243409),(1818,15705047104),(1821,1139543208419590174),(1822,16174620718),(1823,8892357563210836279438),(1824,9187505471138766872729),(1826,8855274888140710928435),(1827,226503757856800),(1828,1292581477406097430),(1829,9187586568370672705720),(1830,9187564043226314358984),(1831,819718359335002163),(1833,163425615864559321056148537350),(1834,616563963369134864528970277043),(1836,5801155429879026014521381324292113),(1837,1139540460647653546),(1839,9335137998015013806255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539828 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32622c1c3b31755 0xecc6ac45ad8766 0x16fe1d98d788b7b 0x18922e6c3b30c3d) (w 0xecc35945df8766 0xe7e1d9839e8c07 0x28320f8c3b303e1 0xecc59146058766)) (q (w 0x188e1d986cc8c3f 0x11d2312c3b30db1 0xecc26844758766 0x161e1d9858689a3) (w 0x3902328c3b31c7d 0xecc22146778766 0x1a0e1d98a7a8887 0x3502349c3b30d25))) (q (q (w 0xecc61246b38766 0x4a61d981288d9b 0xfd2368c3b30f0d 0xecc30043f58766) (w 0x1b661d98a168c03 0x1eaa2c6c3b30b19 0xecc4e946db8766 0x81e1d982068deb)) (q (w 0x822288c3b30a21 0xecc54a42098766 0xdfe1d9837e8e6f 0x1e223aec3b30f85) (w 0xecc2ce47878766 0x8e61d982388b3b 0x18212bc3b304ad 0xecc42a40618766)))) (q (q (q (w 0x8ce1d982328f13 0x2ba0d1c3b30345 0xecc20f40af8766 0x3be0778acc8767) (w 0x2d7a20fc60f06c5 0xf7c08947ab93de 0x27e21efc4070222 0x18ec39a47bd84d2)) (q (w 0x1f0e2e788ca8e6b 0x22ca402c9ad000d 0x1e8241fc18904d2 0x4fc0b1484384d6) (w 0x21442148558aba 0x147c32cc8cd0cb2 0x232c1d383a5107e 0x175c4324843919e))) (q (q (w 0x19644d688cb1086 0xe9c1d288cf107e 0x12443246599196 0x167232cc659107f) (w 0x1bbc2fd83bb0912 0x14c632283730a62 0x232a2cec659101d 0x16742fdc8d30ba6)) (q (w 0x9a41cd88b28b3b 0x12f424a87330e1e 0x234a32cc3a7074a 0x173c46a48438ba6) (w 0x21b6196868a90cf 0x21d61d383a513c5 0x232c2ce85c911ad 0x273c36c85888b3b))))) (q (q (q (q (w 0x5a431f86311992 0x232a0b4c37308b6 0x2352318c8d70b92 0x174c2e788d30c82) (w 0x1004433406580ca 0x232c30e806508ca 0x18c429885fa80cb 0x1dfc23a87a088cb)) (q (w 0x12d446584a90b2a 0x220458385f70a6a 0x18c440788cf0b3a 0x147c16584f3025a) (w 0x1044621447588ca 0x15e420184b31796 0x11d438181050cfa 0x220416c844108ca))) (q (q (w 0xb2c28f86310b3a 0x1dd43f5440380ca 0x51c09f84b51136 0x424459855b0c46) (w 0x147c467859d1102 0x14540a5441189f6 0x41c2ef84e50b7e 0x220416c8703156a)) (q (w 0x194165851f0b3a 0x19620184110806 0x26820a5c5b5190d 0x232c42182d906e6) (w 0x18c42ce8881107e 0x100c3e188d48807 0xbc403085fa8807 0x23340c486310cb2)))) (q (q (q (w 0x22cc467880f00ca 0x20fc2ce88810212 0x19420188da80cb 0x21942e588d680cb) (w 0x1f1c18c8c7b08a6 0x39c25a84bf11b6 0x233435f849510ea 0x167444083a7074a)) (q (w 0x100e1aa8d30874b 0x10461fe854709e5 0x39c13588a70f41 0x22cc407818918f6) (w 0x233c2ce88810212 0xae410344418bf6 0x21942e488d70882 0x1dac36788cb0092))) (q (q (w 0xe9c1d482850bea 0x1e451e406580ca 0x1c0c10f8a2d074f 0x1ccc1d28beb020a) (w 0x363407382f112aa 0x203c0c4806506fa 0x220446781091166 0x17ec02488650b3a)) (q (w 0x6c2024c7c311aa 0x7946dd8ded028e 0x244400388b880cb 0xcd41cc8898820b) (w 0x1b1c36286fd0e0a 0x2f434c8360874b 0x10ac045808f0352 0x2f7c5af80f9194e)))))) (q (q (q (q (q (w 0x12401d8b2717a6 0x2e425b828e817b 0x32bc2828cdf160a 0x21f444387e5003e) (w 0x2f4444882b112e 0x1cac39f80490076 0x1c1438686c5138e 0x12b40188783072e)) (q (w 0x9a444840b98166 0x2f608488830b92 0xa3e03c8c310471 0xb7a122c2450c49) (w 0x5ba1b0c57d062e 0xb7445543a992ae 0x110631583ba85bb 0x30342a385770ad5))) (q (q (w 0x191459683cf104e 0x1c7c63e877088cb 0x122a23ac0791076 0x25ec63e8ce103d2) (w 0x333c61886b2892b 0x5b2259c21d0d86 0xdcc55344e595d6 0x160428f86890ab7)) (q (w 0x160651b80590896 0xc5c0f0810f0ad5 0x32120f0c57d0d12 0x19a22cac44b1c7a) (w 0x80e34482010406 0x224449e897f1155 0x19722cec93f1186 0x26a12bc2570686)))) (q (q (q (w 0x2c0078d3f04d6 0x80c10e86b31aae 0x2e2101c6890db6 0xbc4063859b1bea) (w 0xe8c0df8213071e 0x15ec18780670cd2 0x13b422f83bb01c2 0x36ec1fe84df09d2)) (q (w 0x18fc1b987b30842 0x23da05cc51f0d12 0x9a452f40e18326 0x21400185c91216) (w 0x64e46f87a7102a 0x19c1098ccb1b11 0x6c420a834b018a 0xdcc53a8dbb0b12))) (q (q (w 0x12f458041bf8d12 0xc3e2e9892f1496 0x108600186890ea5 0x1724654877f0f61) (w 0x117c2e48d4c88bf 0x28cc1cc445f93f2 0x1c3c441810900aa 0x2b4c58a874301f2)) (q (w 0x1e8c47688e9097a 0x321422f889d194e 0xf6c28f80b313f2 0xb6c0c980030492) (w 0x1a1c11e860288bf 0xab42608b8d04ca 0x1ad4260c5db0b9e 0x4cc1ff877f09f6))))) (q (q (q (q (w 0x22bc41187ff0f6a 0x64c001851f0166 0x31fc406457b88be 0x1f743c9858984d2) (w 0x1c3c22f80031016 0x12f41ed852b0e86 0x16d60c9851f0166 0x7dc1be830b0ac9)) (q (w 0x7de0f3825f18f6 0x7dc43e45658fca 0xc3c073856510b2 0x147c0598085114e) (w 0xd5438b41f78006 0x4cc187c05501ce 0x1e443d6879b0486 0x16d40f781f70f3a))) (q (q (w 0x14ac3a186cf0ba6 0x117c001824907b6 0x2cc2bd8193097a 0xc3c3cd41f78a3e) (w 0x10943d68b1713ba 0x1e4c09982490ba6 0xc3e69284370f3a 0x2cc2bd84bd03ee)) (q (w 0x64c00183db0a3e 0x216443d83b483ef 0x28cc14086a10e7e 0x3cc4418109116a) (w 0x1a2407380f901ee 0x20e4470851f0166 0x329c3f6889d1022 0x2e346d945658092)))) (q (q (q (w 0x97c473857b8d82 0x17b41a783368b6b 0x430784550d0a 0x16d42a583c9040a) (w 0x1b543a787270e42 0x13ec27f871b075a 0x1ce424b86f1076a 0x1b1437e895b13b2)) (q (w 0x5b44ee86c70d92 0x10bc21d843f0aca 0x117c2ed800307b6 0x1fb444e881111c2) (w 0x23b425e87a3194e 0x147c059819303ee 0x28cc14040018092 0x3e44418109116a))) (q (q (w 0x14ac58a873f01ce 0x329c47684bd0002 0x1a240fb8811113a 0x64c1ed851f0166) (w 0xa1420188b48003 0x39c44182eb0212 0x1b3c3518243164e 0x12d41128b6c83ef)) (q (w 0x1862102c52b0a52 0x183c1598bd51c9e 0x1db41ae8675003e 0x1484112871b031e) (w 0x238432684b5096e 0x1e8c21f843b1072 0x2ffc2b342818092 0x149c47784fb044a))))))) (q (q (q (q (q (q (w 0x8142178281195e 0x16e405842058fda 0x2db44e68bf11b66 0x14ac2948947096a) (w 0x1e2c10282db11d2 0x1fb465381f70e86 0x147c0598811113a 0x7de000819307b6)) (q (w 0x17245f885b90909 0x81620b8c850106 0x24142828a650dc5 0x8142e48368844b) (w 0xb6c2958529096a 0xecc65c420587b6 0xecc3fb42818d12 0x12d434482810a0a))) (q (q (w 0xace58485d30a56 0x24a21aec6890765 0xd746e3848b19e2 0xc181841700a2) (w 0x12d4187852a86bb 0x2cc2e785d306ba 0x64c00183db0a3e 0x13ec15981f70002)) (q (w 0x7dc102800307b6 0x752159c1930002 0xc3e181841704be 0x308c2d28b3f19ad) (w 0x10dc3ce830f031e 0x14a425a842f1a4a 0x1e2c10282b30a4e 0x40c9800307b6)))) (q (q (q (w 0xbac2f3418f83ee 0x21641428b2701ce 0x1ea400f81330486 0x33cc3ce87930f2a) (w 0x8160248d25086e 0x5bc09c87010a55 0x14043f987e70fbe 0x8941ce85050dc6)) (q (w 0x147c05982050a52 0x7dc000819307b6 0x816024818f0d9e 0xa34042840f0149) (w 0x7dc3ee87f30f22 0x814336818f0d62 0x14ac25b84bb0a52 0x147c059819307b6))) (q (q (w 0x1ea443442258092 0x3dc079808b0f2a 0x4cc121885916d6 0x2144b1408b8092) (w 0x228c3ce882f013e 0x292045c0490116 0x2a6c48b415182a2 0x29463f8155101a)) (q (w 0x202c27d805102a2 0xd642e7820e82a3 0x4d414583370676 0x54403e80810d32) (w 0x205c3c9809f0dca 0x140c045880b1006 0x12d427d8051044a 0x147c059852b0a52))))) (q (q (q (q (w 0x64c001824907b6 0x1b3c38781f70002 0x8140c786a30d62 0x15145ff40518092) (w 0x10dc18784d70ace 0x814028842f023a 0x7dc00081930006 0x1e7c142840280a3)) (q (w 0x39c2f3810905d6 0x4cc1218859164e 0x1f63ce87930f22 0x292c040c31918f5) (w 0x21642e980e710fa 0x2145b588a717a6 0xc2c489f88117 0x7dc001808b1016))) (q (q (w 0x1b3c351807d0e1e 0x64c00080510e86 0x22e28f80b307b6 0x292c07380810fc9) (w 0x2dac4538bd30ba6 0x1f404587dd010a 0x1443a186cf0d46 0xc0c9800103ee)) (q (w 0x61ed851f0166 0x36f2028ce590fb9 0x1f604288a710b2 0x2032040c4b913f1) (w 0x1c3c045cc7f108e 0x10dc25f852b0e86 0x1f440a880b0f76 0x147c0598b3b00a2)))) (q (q (q (w 0x14aa09ac00107b6 0x3643dd4151897e 0x297a06cc8151022 0x2cc0428151100e) (w 0x1b143828c7e82ab 0x63c40388b8831f 0x1ce40aa84371142 0xecc58841558d8a)) (q (w 0x172425a80e1008e 0x10dc29585d30bae 0x36434481550f9a 0x409a86c50e72) (w 0x55628f80b307b6 0x23bc0c783231169 0x22740a8811d195e 0x55446f88710f92))) (q (q (w 0x41ed851f0166 0x55609a86c50e72 0x1fc469281510f71 0x4d4362873902aa) (w 0x41ed851f0166 0x22e41838bc0826b 0xa1c20f8ac082ab 0x221c4f08301050a)) (q (w 0x1c1422681550212 0x4cc36289650ef6 0x1fc44c3890f010a 0x1a240a888df1142) (w 0x364076813509de 0x147c05983db0002 0x64e21289dc82ab 0x237c45087f10266)))))) (q (q (q (q (q (w 0x154a0fbc0b301da 0x3bc180832b0052 0x42413788830af6 0x27dc45a869d0e2a) (w 0x63c36486cf13ba 0x2cec47684fb09fe 0x10fc470889d194e 0x2abc3788d250876)) (q (w 0x10bc16d81f7086e 0x2cc06c80ed02aa 0x409a84ef07b6 0x202a06cc0490a3e) (w 0x2cec028807d0116 0x2cc3a1870f0d9e 0x14628f800107b6 0x3643e68cd50f91))) (q (q (w 0x147c09a84ef00a2 0x2ca028c00107b6 0x4cc0768b150326 0x1e3c3ce87930f22) (w 0x1443d387a30832 0x147c05983db0002 0x2764212822880a3 0x174c3e8407d8d92)) (q (w 0x14ac0f789f88117 0x12a433e89ae81b3 0x37e209ac3a30b42 0x4b425941559b6a) (w 0x63e5e98b2700f2 0x64e3228a6b1775 0x7de1bc82170c95 0x1dba102c2671185)))) (q (q (q (w 0x5f4485420f88b6 0x11a0bec7fb103e 0x1bcc484421786fa 0x99c02842259186) (w 0x24f431c868b0517 0x1fec40f822513c2 0x1a2a112c8ab050e 0xa3631c82670002)) (q (w 0xace58a826705b5 0x26b447d8d4d01f2 0x5f4146890b0516 0x4b411287d5103e) (w 0x2792175c147027e 0x23ec4af8a790a3e 0x1c1459383951492 0x100c37f86fb0d42))) (q (q (w 0xbac46186f31ad2 0x32409682250faa 0x4fc3fd881f01a2 0x51c45582870a96) (w 0x83c05840d19122 0xdf4068413f990a 0x35c64280cf0192 0x60c3bb40cf827e)) (q (w 0x133c49e890b0602 0x242a068c4fb096a 0x321209fc81f0306 0x12241dd80d109a2) (w 0x207c3ea83630c1e 0xc4c2ef80fd0196 0x105406784f315c2 0x207c0f788e8841f))))) (q (q (q (q (w 0x13cc27d8b110a4e 0x83c47d8415019e 0xe0c14442eb9122 0x10a4474430f8092) (w 0x1992191c81f17a6 0x230c192851104aa 0xcb445587fb142a 0xb3c46142558ace)) (q (w 0x4ac192c2f1064a 0x36c0cc893f008a 0x1c1412a8dc90aba 0x159c45584f30d8a) (w 0x95620a80cf15c2 0x114095870f0649 0x36c0cc8743127e 0x32a42948dc90aba))) (q (q (w 0x13ec12a8b270646 0x242c40f85671156 0x2b84279820f11f6 0x23a2095c415019e) (w 0x4ac3d8825584fe 0x242c175881f01f2 0x105406784f309f6 0x4ae448820f11f6)) (q (w 0x27b2175c60f0ce9 0x6243d888c3008a 0x242c2b380db030e 0x5f409f855d0faa) (w 0x2b840958175103e 0x4ae20a80cf09e6 0x7d2191cb4b09a9 0x3bc24c86550ab2)))) (q (q (q (w 0x1be4395878512b6 0x1cf40f786150c2e 0x1fbc3a187390e76 0x213c09f8301076a) (w 0x207c07c84fb1232 0x61c12a40ef8092 0x3bc3ea83230f62 0x13cc27d8dc9127e)) (q (w 0x24f44558415019e 0x242c47d881f01f2 0xed2077c20f1a9a 0x1fec0be8b0512da) (w 0x13cc27d890b01de 0x24f44558415019e 0x83c47d881f01f2 0xd5c6e4893e81df))) (q (q (w 0x230c0c485130de6 0x13ec40f890b01de 0x22ac20a80cf09e6 0x3be49e820f11f6) (w 0x16742898dc90de5 0x1d0c38788911186 0x19f209fc93d076a 0x4ac07741f5907a)) (q (w 0xd32077c1f51122 0x241d184630b2e 0x33c20a84f901de 0x33c0068cd1001a) (w 0x20f423140ef882a 0x33c00680090746 0x20f4062412b882a 0x7d60778689082a)))))))) (q (q (q (q (q (q (q (w 0x137c0b382470b35 0x12143fe838f0426 0x35c0418c850c86 0xfac49f801f0ff6) (w 0x33c48c884f07a2 0x3bc40f890b11d2 0xa74142812b1156 0x83e02481f5018e)) (q (w 0x1054107883d0695 0x15ca107c0ef0d12 0xbd41df82ff0ea2 0x8ac24c86530c9e) (w 0x271c24287310ee6 0x11c16b81dd0dee 0x32ec307805903a2 0x174c495883d054e))) (q (q (w 0x3e4107893d1a9a 0xa14151829d1122 0x2464427800903ea 0x147c47d88e90d12) (w 0x3be09580ef103e 0xa6424982610909 0xc0678c710516 0x12145548a368257)) (q (w 0x33c14c8493000e 0xa2a0fac0030a3e 0x4ac0fa81ed15ee 0x257c18087d50006) (w 0x24f416680ef05e2 0x230c49381628257 0x7740ba817d09f6 0x11c5e9852512d6)))) (q (q (q (w 0x15ac02c842b084a 0xef42fe856f18c6 0x126432986551256 0x1cc439f87731572) (w 0x2d7c37b89c70d42 0x33c49e8d4d0256 0x1a24063828501de 0x207c07c890b11d2)) (q (w 0x542095c51f11f6 0xfc4c98229084e 0x1cc4350881f0faa 0x6241cd41638e7e) (w 0x2d7c4e387051216 0x7d628f88fb103e 0x99c3d88187114d 0x7d446181630006))) (q (q (w 0x23a45af86f70d42 0x23ec40f80f91216 0x99c3d841638a3e 0x83e07c88a703eb) (w 0x113c20386e103ad 0x14ac0f983c7078a 0xb5c24c8c9f0a4e 0x1b1434e89d90e72)) (q (w 0x246441b820f0d92 0x12412480f9050a 0x1212107c8fb108a 0x24ac16d857d04ba) (w 0x23ec14c85d301b2 0x230c17c87d50006 0x23a4485881f041e 0x4ac0b180ef0a3e))))) (q (q (q (q (w 0x1d45084247850a 0xb6c49f801f0ff6 0x22ac0f680d90d06 0xbe43ea8567048e) (w 0xfcc163820f1186 0xbc43328663096a 0x213c166812b02c6 0xa1407780cf1232)) (q (w 0x23ec4748689018e 0x12440f890b0a3e 0x23ec13e87d4803f 0x331a095c90b0312) (w 0x340f3825d1282 0x36bc242820f990a 0xa54461812b0006 0x7c448810918ce))) (q (q (w 0x31b428f88e9103e 0x321200fc009001a 0x5f43798ca90e2e 0x91e08488c31156) (w 0x14541fa825d0681 0x31b4063819902c2 0xa540848009001a 0x95606980cf1b92)) (q (w 0x3464281e7198d 0xd0433c8c84853b 0x9544a0829d090a 0x240068c6d048e) (w 0x91e06b829501de 0x13cc48584fb07fd 0x1ec4474881f1952 0xa761ab89a484ab)))) (q (q (q (w 0x24fc46180f9010a 0x9546e4819b103e 0x243d88a7702ea 0x224447488ab019e) (w 0x66418487fa8337 0x5f4184425582ea 0x48402288550ff6 0x31b4063828504aa)) (q (w 0x11640f8009001a 0x13ec1fa819f027d 0x13cc425817d1216 0x24fc2b88dc915c2) (w 0x66c40f80f9008a 0x3463680c7019e 0x224445580d30012 0xaa415c81c503da))) (q (q (w 0x11647d824701de 0x1bdc39f8dc51215 0xc042fc82d3084a 0x13cc27d8b97127a) (w 0x23ec47488ab190a 0x33c448815b0faa 0x23ec07780d3050a 0xcba09fc01f008a)) (q (w 0x321463d8201172e 0x240068c6d0212 0x4fc14a801f008a 0x160c2bc413f81ae) (w 0x34c004800d18da 0x160c642415b819e 0x34c004800d18da 0x4fe067813f0337)))))) (q (q (q (q (q (w 0x35a0cdc0cf0335 0x98406b419f843a 0xa64552848503db 0x33c069800d19a2) (w 0xfd4095881e848f 0x31ac0fb815d1b4a 0x230c5708aa11552 0x2a5c06380ef01ae)) (q (w 0x3344474829f0532 0x7c09f819b048e 0x240068c6d01a6 0x34668819f019e) (w 0x4fc00f80cf01a6 0x1a2c548893c82bb 0xd3c33f85130b36 0x64406b8aa1043a))) (q (q (w 0x1c3fd890b1186 0x2a5c27d815d1b92 0x34668829f1122 0x4fc00f80cf01a6) (w 0x6f200fc19b11f6 0x24f20aec08300b2 0x60430341918bfa 0xafc154418181d6)) (q (w 0x6020cdc0ef027e 0x9841bf418185f2 0x3f42df419f95ee 0x122431d806a81fb) (w 0x147c29b858307a6 0x34c004800d18da 0x35c55080b080d7 0x57447440d7819e)))) (q (q (q (w 0xa3c3d8415d819e 0x14b402f41f7810a 0x2c43b284b30be2 0x7dc5e986c7190a) (w 0x207c4748059008e 0x224427982c711f6 0xcf430785a300d6 0xa14069801f18ce)) (q (w 0x3400480d702ba 0x19a00fc0ef019e 0x4ac0018daf041e 0x34636881f11d2) (w 0x230c0ad813f0012 0x17e00f819b0212 0x230c02f80450255 0x23a40cd810902b6))) (q (q (w 0x85a022c81f003e 0x264a02fcc8500b2 0x224406c807d0852 0x16ec0c188c30212) (w 0x207c47487d50256 0x1212033c90b11f6 0x100a035c5171766 0x353206bc2431376)) (q (w 0x362095cc85172e 0x29340c481710852 0x17fc24c413f81f2 0x3640adc4250852) (w 0xc6c24240d981f2 0x61c0fa415d8642 0x4ac09f88c301b2 0x242c47d881f11d2))))) (q (q (q (q (w 0x17a095c059008e 0x4ac02fc89101f6 0x892095c04500ce 0x644068419b9952) (w 0x15741e584ab099e 0x1f54448819b1b92 0x2b842c180fd071a 0x164322804709e6)) (q (w 0x340958461190a 0x207c00f80ef019e 0x253c0ae819e801b 0x23a409f80d91186) (w 0xc48588fb103e 0x346006851f00ce 0x9fa07ec6890761 0x8ac3d881bb1bd2))) (q (q (w 0x123c0b084850332 0x157427b83fd0776 0x2464427893f01fa 0x242c461818917e2) (w 0x2734035412b8092 0x4940cc81f880d7 0x1ac09580cd024e 0x19a446182f705e6)) (q (w 0x12ec0b182f1033e 0x34425a8d4d17e2 0x23a4067800901b6 0x19c001890b0d12) (w 0x22ac14380b1190a 0x23ec07c80ef003e 0x33640f800d0a3e 0x364461828d1a99)))) (q (q (q (w 0x3343fd817d01ae 0x22ac474828701f2 0xc48588fb103e 0x3bc00f851f00ce) (w 0x11402f8c85001a 0x36006851f00ce 0x7e524894d17a5 0x1a62022c0490d2d)) (q (w 0x124428405f8092 0x33e02483ac819b 0x27da068c0490e35 0x12438e40ef8092) (w 0x4fe024868c824b 0x16a20aec0490d21 0x12461641618092 0x4c6024813082c7))) (q (q (w 0x37a20bec04916f5 0x1246f741998092 0x3c602480f08337 0x394a0cfc0490b1d) (w 0x1240f141f58092 0x27e024809e83c7 0x1ab20fbc0490511 0x12405341f98092)) (q (w 0x57e024815e814f 0xf7a107c0490819 0xa1416940498092 0x8966c988c2842f) (w 0x5a664281690161 0x2082121c3310165 0x4241f142478a3e 0xa26196879684ab))))))) (q (q (q (q (q (q (w 0x9fa146c6390e6d 0x18e41d9427f830e 0x28631c80a0852b 0x9f2071c1c901c5) (w 0x60c1b2427d8306 0xa8e0848da8853f 0xaaa154c51f0a45 0x109c24c42ab8c7a)) (q (w 0x2e0c57d81710e56 0xa5a163c0ed128a 0x102407d86d1054a 0x79c0f08a4718f6) (w 0x147c3448319145a 0x7bc44b42a58006 0x39c0b842f59202 0xc1528c7b00f2))) (q (q (w 0x1b3c17a8cb90632 0x147c477852b0e86 0x3592152c911104a 0x26452781b1042a) (w 0xc18c897d0d12 0xa0425a82a4842b 0x9a4464827d0fb6 0x24042e4893f03fa)) (q (w 0x244447788250a3e 0x1edc13388c883fb 0x24440fe81870312 0x7f64778845104a) (w 0xa7a140c26b1551 0x11c00187db058e 0x24440c485331202 0xbfe5f48150854b)))) (q (q (q (w 0xb1c08488c90312 0x23bc48087db060e 0x4244648189128a 0xc262e488ee858f) (w 0x39c453826b0f6d 0x1ce413588d08637 0x624477831b0d8a 0x217218dc1091192)) (q (w 0x31ec6d782b904be 0x24fc65c831b06fa 0x232415282c70612 0x244447788250212) (w 0xa9628f81fd0a66 0x14ac526842917a5 0x62448080f905ea 0x14cc48888ef112e))) (q (q (w 0x147c41282a503fa 0xbd617a852a858f 0xb1e16382691191 0x1f6c4c9807d053d) (w 0x244402380030122 0x23244a785c480fb 0x6244db87b70fb6 0x244441281870306)) (q (w 0x24fc21a82f4853f 0x2094480807d058e 0x7f4299891111de 0xa7c15288970a3e) (w 0x7f616584f280fb 0x171a14fc3010091 0x2dd432942a583ce 0x4c40f142c785f6))))) (q (q (q (q (w 0x5c40b6808f033e 0x20dc09280ef149a 0x159c48884050312 0x113c25a885b124a) (w 0x9f4477413188a2 0x25920f1c7db1222 0x244429d81890852 0x12d447781e30262)) (q (w 0x199407e84408263 0x78e31c8567063e 0x28c67981971821 0xdc10e86928147) (w 0x329a0cbce110a0e 0x29f417aca4b0ba6 0x2aa184c781161a 0x14c19b40ab8c1e))) (q (q (w 0x24c1cc4053866a 0x1bcc6548d690127 0xa0a18dc8ab1186 0x1a610f8d1d00d2) (w 0x1cfc24b8d8f0a4d 0xc86382870d0e56 0x2d424c801d02bd 0x1ae435087310226)) (q (w 0x760758b5f0dee 0x44c05a801703e9 0xdcc2e04017809e 0x2d61358204809f) (w 0x60c6cc810d044d 0x20ec2e48744821b 0x1ec42e487a282bf 0x24ca0c3c9f9030e)))) (q (q (q (w 0x61c13480470bae 0x8920fac989030f 0x175c2e4804704d6 0x8ea0fac1f5159e) (w 0x174c56742059aae 0x87c22c42259b96 0x1c642e48190844f 0xc8e72288908323)) (q (w 0x2c4a192cd151461 0x8d4666432b81d6 0xcae180832a846b 0x884197c89318f5) (w 0xa1c195422183ce 0x2a6c4cb8a488657 0xe2428c81cc866f 0x1ba418b8a44839b))) (q (q (w 0x1c54077433d86c2 0xd2e06f83ba8683 0xae616182b906c5 0x3e005800f0025) (w 0x2b3a009c3cb0775 0x372c48342c38bae 0x96410086d086b3 0xd760868dd48403)) (q (w 0x113c30984b70ed1 0x12641eb852a86c3 0x27e280819b013e 0x271c5e9802105ad) (w 0x5421b2c0f90d8a 0xdfe21783698e7e 0x183c37c821709b1 0x85e29387ef0e86)))))) (q (q (q (q (q (w 0x54421284291451 0xd3c524438383de 0x1d0c307870f0d0a 0x16521c4c52b12d2) (w 0x30746188569139e 0xe362ab8689043a 0x2f1c54f84fb1731 0x32444e83bb0886)) (q (w 0x30346948dd90c56 0x2be40f58e0b041a 0xaac2e38b7708a6 0x9c4225851f007a) (w 0x9240018ddd00b2 0x5145c8403d91be 0x2cac44e87ed003a 0x60c41c82f90c0e))) (q (q (w 0x147c46e80ed11be 0x32413c8a3a8193 0x1424234803d1106 0x377422586890032) (w 0x60c15d88ef00b2 0x92400187c911be 0x16413887bf0a3e 0x1984315849a807b)) (q (w 0xa1c16b41838d12 0x220c44e869d03d7 0x74408483471336 0x564043827b0b26) (w 0x11c225803d08d2 0x14240e481c50a3e 0x1a242a685e90306 0x15c27d8972841b)))) (q (q (q (w 0x22d40d3889d00a2 0x834135826915ae 0x1f24086881101da 0x147c46e88df11de) (w 0x17a42d285090392 0x11a02bc6890a9a 0x96c023439584be 0xeb61088046873b)) (q (w 0xcfc2758a610cc9 0x3821d8c6890c1a 0x174c2dd8047052a 0x12d415d85c90bae) (w 0xd7a070c51f09de 0x175c0238221043a 0x147c46e8e111486 0x341c34042218526))) (q (q (w 0x16215dc689043a 0x214c15d80470f5e 0xadc02343b38306 0x22e4044880c856f) (w 0x10e41af8cba8113 0x11c0f38197043a 0x2b247088a430bae 0x22dc18385e111f6)) (q (w 0x1a2447f80b311e2 0x29621dfc1090a3e 0x9f441143c5885e 0x385a1e3c8c711da) (w 0x11c1e688e7077a 0x1cac37585b10932 0xf261838afb14b2 0x143c28b844300a1))))) (q (q (q (q (w 0x1c3c5d0834f0d0a 0x5444b487430c1e 0xf2e18383c9085e 0xd5c405827d1139) (w 0xc1c1e5807d17ea 0x28dc2de83488797 0x3943428d2309c2 0x183c3878ba1069e)) (q (w 0x10bc0a889690e86 0xf1c1e583070792 0x25543be40e58212 0xf2e03e8e1d0793) (w 0x4241e3830701ca 0x9941978ca281cb 0x28bc2eb804704be 0x39407380ed1022))) (q (q (w 0x147c18385e100ce 0x42407083bf078e 0x42412a878081cb 0x19542b78e2687a3) (w 0x2554399877d0932 0xc1c2eb804703ce 0x243c46f881901da 0xefc1e880e5102a)) (q (w 0x271c57d40e581c2 0x1cac57d43bf9b46 0x208c1c188ec87bf 0x1cbc61a43e3912a) (w 0xf8c18081151106 0x38428f80e5009a 0x220c1df889c87eb 0x147c08f804d04fa)))) (q (q (q (w 0x21f41c1889c877f 0x1036397887e87ff 0x149a20cc883186a 0x1cfc01181510092) (w 0x1bdc57781390d72 0xa1c19588e11072 0x10641c185d51b46 0xf8c08f83bf07fe)) (q (w 0x38428f80e5009a 0xdfc386404987ea 0xcae2d88a8914b2 0xdfe1de83df0451) (w 0xf341bf8b2111cd 0x3221bfc6890656 0xdfc03e8bf5069e 0x178413e80671106))) (q (q (w 0x39402683e3023e 0xdfe1fa80e10a3e 0x5345b182850039 0x20e445a8007012a) (w 0xcc41bf84190706 0x39402680e10092 0x1bda00ec3f50a3e 0x17546d1842506d2)) (q (w 0x25619583ca8093 0x11c04a82691019 0x20444fc8a310bae 0xf8c1fa801d1012) (w 0x39428f804d01c2 0xa1c2158aee803b 0xe6c08240958baa 0x1b144ad87051c3a))))))))) (q (q (q (q (q (q (q (q (w 0x254450818f0d92 0x237c18085d7008e 0x2054487888700da 0x394026811f003a) (w 0xfc200ec51f01c2 0x256111804b06ba 0x1134304401d803a 0x1df45db8ac10c1e)) (q (w 0xc1c15089590e66 0x41653a804681cb 0x1840f88297009d 0xdcc58e868904be) (w 0x79c1b98d21009f 0xdcc59b813480c3 0x1c415082cd0d12 0x23fa038c51f0166))) (q (q (w 0x1c45214135878e 0x1fba038c51f1c22 0x1ca422a846d08de 0x2edc24c802300be) (w 0x5c43958139026e 0x22745c18afb15c6 0x3b413e80e51072 0xec09a830700e2)) (q (w 0x74070851f07a2 0x68c02740718212 0x17242eb890b008e 0x1c403688df1032) (w 0x13e0848223003a 0x1f82038c37318c5 0x149c10b8739089a 0x15644b840e58a3e)))) (q (q (q (w 0x6c14f41358a9e 0x1ce408982d50a4e 0x1cac09c86bb0df2 0x8a458b8a7f0e66) (w 0x1c634480708037 0x63a089c18f008d 0x11a0a6c39b129a 0x9f420641f18966)) (q (w 0x147c0268883186a 0x4d447242178076 0x4d618083bd00e2 0x44400b814f0a4d) (w 0x1cac36786bb0e72 0x2c5c514801b0e66 0x21ca00bc3010452 0x1cac09c8023017e))) (q (q (w 0x2e0c57d8b2717a6 0xc0417f83d7080e 0x6c1348e348037 0x377402380b107fe) (w 0x20e400b813501ca 0xc0401d838311c2 0x13408f821707c6 0x38400e851f009e)) (q (w 0x22141a18db28037 0xde431240c38186 0x2db40a28111848a 0x11c27d801b0186) (w 0x2c46ee80e518c6 0xef409a88e7146e 0xc044708839002e 0xec1f182170706))))) (q (q (q (q (w 0x13400e80e10d12 0x5e027851f023e 0x1e9a00dc18f056d 0xef4514808504d6) (w 0x175c038890b008e 0xc0403688190b92 0x243c44388df102a 0x74070811f002e)) (q (w 0x5e28f804f009a 0x2d4023401d821a 0x12c1c9835d0b92 0x5c00e88df0446) (w 0x229c135878e802f 0x175c3ea8a4d008e 0x147c3e580e10b92 0x7600b81950f9a))) (q (q (w 0x29340f7815702e1 0x27641638496809f 0x1eea038c95b0d3a 0x5c3e287c9003a) (w 0x30e63d8844803b 0x47c07387bb030a 0x5c3e4851f032a 0x3944e2856c81cb)) (q (w 0x1a242e487d50b62 0x39c00b87c50f92 0x39628f801d023e 0x147c0c282f10185) (w 0x30c1e486528187 0x6543ec80e10c22 0x18442240c3802e 0x1f4061851f030a)))) (q (q (q (w 0x74073811f01ca 0x147c3dd87c9032a 0x381200ec0170f8a 0x2a2452c870d085e) (w 0x175c25c87d480c3 0x1f2400b801d0b92 0x1cbc06c401d802e 0x5c00e813a8187)) (q (w 0x13845308004802f 0x147c34487e30c52 0xa5c576401d802e 0xaac302833f0c6e) (w 0xeea072c51f0d12 0x34a4331840b07e6 0x158419f84f1061a 0x147c34480e51b8e))) (q (q (w 0x39541dd40e5802e 0x33e42a480e2821b 0x1c4c2298051034e 0x349a071c01704e2) (w 0x1c4c138845307de 0x4d600b851f0d12 0x13ac26d8a611c95 0xcfc1d8860d08f6)) (q (w 0x53e00b851f0d12 0x147c344857d0ab5 0xcbc64d8d8c82af 0x36dc3cc82de832b) (w 0xcf4023894b002a 0x71418b86670cf6 0x277c6c240158d12 0x85e2268964834f)))))) (q (q (q (q (q (w 0x19941428e190941 0x125c22682b906c6 0x384344869d13b2 0x114a114c017067e) (w 0x1392122ce1f0ce2 0x82c2cb8357131e 0x17246c0847b113a 0x4c40ac84db1c2e)) (q (w 0x2c40ca800502a6 0x378c20e84a700ce 0xcbc152830d0bd6 0x5c344825503ce) (w 0x22d2002c51f0166 0x150c45040c98192 0x1f406483831172 0x14244eb81a70942))) (q (q (w 0x5c07086890aea 0x71428f80b301da 0x2a8c01181f88193 0xbfc2ea8139026e) (w 0x237c3eb82f9170a 0x17241438839116a 0x2cc0338c3506d6 0x275c1e684e68263)) (q (w 0x1409885750192 0x5c0708689038a 0x92428f80b301da 0xbc41d3820082b3) (w 0x1a2412a81e71bf2 0xa3419480e2832b 0x5640ca813104ca 0x3b400b80e10492)))) (q (q (q (w 0x832071c51f0166 0x1cb45bb824505c6 0x72406485c70556 0x377428f80b301da) (w 0x11c02c85750bae 0x1e8a064c01701c6 0x4d413882f1174e 0x2e9c43587a28263)) (q (w 0xa340f0888305f2 0x16406481358262 0x38c0238a3b0bae 0x5c28f80b301da) (w 0x15d40ff84688193 0x13b461840e38a3e 0x2c42e1821d1426 0x9ea0acc1c901c6))) (q (q (w 0x175c02c8575007a 0xecc6948159008e 0x147c0e281c9003a 0x97c146401d802e) (w 0x2620cac265007b 0x5320d3c1e71b62 0x22d40d3888305f2 0x2c42e4821d11ba)) (q (w 0x5c28f819500ce 0x4d20cac0c9003a 0x175c02c88dd01da 0x740ca80471476) (w 0x32600b851f0192 0x121c241826b0901 0x378a09ac0171752 0x1de43f6813504a6))))) (q (q (q (q (w 0x11c2d386890416 0x180403e83570896 0x9f4473848b0dde 0x321428f8a431032) (w 0x4d600b80c90f02 0xeec09a85e50b35 0x239c24586ef0afe 0x4d600b80c9190a)) (q (w 0xb24315805709b5 0x4d40c18663057e 0x1bbc3008689061a 0x9f447380170916) (w 0x1e0428f8a431032 0x546d980c9190a 0x169c58681811106 0x122c377860100fa))) (q (q (w 0x206413e88e7002e 0x32143c0851f1486 0x13b467040158192 0x112c0238015071a) (w 0x56064848b11ce 0xb3c59d87e900f9 0xae438486c909ba 0x198c114827d05f2)) (q (w 0x38d4431806d181e 0xcfc00c80e510a6 0x5c34481c50392 0x2cc076854b002a) (w 0x43405c40c98a3e 0x13a41048289018a 0x55c1b9823b07fa 0xf205cc64d0d12)))) (q (q (q (w 0x5c05c80b1146e 0x1640988db281cb 0x11c51d85d70b02 0x2cc07680c901ca) (w 0x32600a80170a3e 0x1646d9837307c9 0x11c2eb8ddd0b02 0x1a24064814f01ca)) (q (w 0x32600a80170a3e 0xa5c6d384150d6d 0x5c28f868909e2 0x1c246e940e58392) (w 0x1fd407288830452 0x36ca072c0ed002e 0x11c642825f0b2a 0xd5c07280ed8896))) (q (q (w 0x206413e80af00fa 0x321400b851f1486 0x53c07640af91ce 0x1e0413e80af113a) (w 0x540648a431032 0xbe402440158a3e 0x20544058809023e 0x195c02380e3054a)) (q (w 0x3840e489f90bae 0x204428f8813002e 0x175c67680468093 0x2034408804913f2) (w 0x545174049802a 0x5401d40498092 0x54a00ac2230092 0x1a2418e86290702))))))) (q (q (q (q (q (q (w 0x1b72024c0170a3e 0x214a057c15d05fa 0x15a064c5550032 0xb2402383af0bae) (w 0x9a412283cd057e 0x147c2ba84691c3e 0x15e0248017063a 0xd9416980af05ad)) (q (w 0x1ce409c81370df2 0x4740a88b150e86 0x30d41b5828704ce 0x237c41c80470212) (w 0x56469483b2815f 0x19c02385c9015e 0x12402b89f900b2 0x152c026801701c2))) (q (q (w 0x54084851f023e 0xa342e484848093 0x98402340579b66 0x2be13a81ec80cf) (w 0x9bc071c0590739 0x5c02480af00ae 0x55c51b4049802a 0xdcc6ee8394815f)) (q (w 0x38c28f868907ca 0x12406480af00ae 0x12e2024c015002e 0x12400a8c850896) (w 0x2ddc08f4015812a 0x12600b851f01ce 0x7402380050f81 0x15d402485d7009e)))) (q (q (q (w 0x5c07085c90faa 0x1eec28f87cb0f8a 0x1f3a002c0150f92 0x175c023826504be) (w 0x140b980150f92 0x540fd87cd0f92 0x4ba002c0150ba2 0x543e480170032)) (q (w 0x7600a87c90116 0x175c3e980b9008d 0x743e480170b9e 0x1f240458015000a) (w 0x3840614005802a 0x1eec3e487cb0f82 0x5c01f81090a3e 0x1600a87cd000a))) (q (q (w 0x51c0a481e90361 0x5602e818b12f6 0x6c096828f0bcd 0x5e10e816d02e2) (w 0x6e0eb80450dbd 0x29cc21b826b0f25 0x229c3ce401d9022 0xcbc0738a4d04d6)) (q (w 0x1724455825f1062 0x2cc44f889d0842 0x1400182550a3e 0x17247118d4c807f) (w 0x147c0cb88dd0442 0x52024c0050006 0x12400ac2ad097a 0x38aa024c0050006))))) (q (q (q (q (w 0x147c0cb88dd0442 0xa4c18584088117 0x97c47c4095800a 0x293416e817104ca) (w 0x9040bc40c38b92 0xb6c1de8af48193 0x1a246d9826501d2 0xac2070c0050006)) (q (w 0x1b3403e8b6d191e 0x97c10880c90322 0x95406180e10386 0x14001808b0092) (w 0x57a045c03f012a 0x97413580970252 0x25e00282390f12 0x1e416d812d1601))) (q (q (w 0x16341008207046a 0x22c0738c7b06fa 0xfc0248095012e 0xfe002800303ce) (w 0x96403e80790539 0x39c10f84a31a46 0xcbc2af85eb1bc6 0x1a240f380050392)) (q (w 0x974113809a8093 0x37e46ab82010482 0x206c65d83cd0092 0x147c34483310842) (w 0xd7a024c1e7000a 0x87448582b50872 0x1b445085c912f6 0x79c024803f11be)))) (q (q (q (w 0x147c002800304aa 0x4b43bf8c2a807f 0xb0405489408117 0x2a843b380cb018e) (w 0x87404584b3183a 0x22e44184a1000a 0x1140dd83530731 0x1b3c182817101ee)) (q (w 0x4dc09c87430e1e 0x1e6c21b877f0a56 0x220c41588890bce 0x147c02682af04d6) (w 0x25c12f885e812f 0x30d4132808b10fa 0x221c4f48c0f10fe 0xfc0028003112a))) (q (q (w 0x13c44c408b8a3e 0x25e07c889f113a 0x2d0c03887090735 0x13407c804f11da) (w 0x1262054c51f00e3 0x1b245f689d9084a 0x22d471a801703de 0xc00a80a9118e)) (q (w 0x13404580f9000a 0x1f2054c51f007e 0x1c1426080c3870e 0x2f4c13f86c509f6) (w 0x24f407c851b0f6a 0x9ac25e88ed0b92 0x231c47685c9127a 0x25c0028003097a)))))) (q (q (q (q (q (w 0x147c01f804d0152 0x56c5f640a98116 0x231c45a80c783de 0x22c07c80a900e2) (w 0x2a628f803f009a 0x147c0268957002d 0x3263828a88802f 0x5c4508da3138e)) (q (w 0x22e446f89ef00da 0x22c07c80a9121e 0x14001803f009a 0xa9425140178a3e) (w 0x37e463688630392 0x78463d8d8d0132 0x1a2418c81e7148e 0xa5201fc0050a3e))) (q (q (w 0x172413988ab096a 0x21f444e889901f2 0x2242045c51f009a 0x8f43254099852a) (w 0x2fc415d821d00ae 0xa5404140a9800a 0x2c2065c0a90107 0x2a605480e3852a)) (q (w 0x125c3f6844d0ec5 0x1f44ec8739195e 0x104c1fe86c90d8a 0x2c2072c18f1c1a) (w 0x394086c3cd1c9a 0x135c250804f0ace 0x13400280a9096a 0x32c441411d8a3e)))) (q (q (q (w 0x87468740cb8942 0x22d471a80d90ace 0x3e4054811d096a 0xfc026808b0196) (w 0x95201fc0050a3e 0x12600280030092 0x374095812d0125 0xbdc17983570662)) (q (w 0x181c178866508ce 0x145f8806b00fa 0x1a24461824301f2 0x4aa045c00d0a3e) (w 0xe8406f8d1d09da 0x1994233808b00ae 0x181c17882f305ee 0x35c3fd806b00fa))) (q (q (w 0x1a2414a88c3001a 0x145f885c90662 0xa1c28f824301f2 0x12ec04c8083007e) (w 0x147c01f8243096a 0x128404c406b8b92 0x10dc56f879e8107 0x3e402781ef0a56)) (q (w 0x90c2e4806b0106 0x26c2035c51f007e 0xbdc3888161039e 0x183c1ab860701de) (w 0x78c332807d080a 0x1a24157831f082e 0x20e143854b000a 0x137c07e834b02cd))))) (q (q (q (q (w 0x34742dc84ed07fa 0x15e02b823d047e 0x162c14a88e90106 0x90c07c883911c2) (w 0x38c0028bf10a3e 0x12d425b84bb0107 0x3e414380d70fda 0x14ea045c51f0486)) (q (w 0x10f404ccb150396 0xff428a83610106 0x1420b81e300fa 0x3e414380d70fda) (w 0x23a4045851f0486 0x35c3f68057052a 0x147c12180f9050e 0x15e071800517e2))) (q (q (w 0x1e8c54c80a700f9 0x16cc0a585d901c2 0xc12485db04d6 0x238428f82430a96) (w 0x142b383fd0b16 0x1c141b281628107 0xd5c14383870126 0x16dc03e8361024a)) (q (w 0xb6c21e80750846 0x20c4748099085e 0x22c41c88e107fa 0x35c3f684d70aba) (w 0x101412180f9050e 0xc28f80570ace 0x15c26b810d000a 0x12403588b51106)))) (q (q (q (w 0x147c0028003007e 0xa1c1d2403f802e 0x1f44438bd306ae 0x19dc08780851142) (w 0x82c10e839f1532 0x16cc68e856b0f4e 0xff420d826b1a1e 0xa5426b85670dea)) (q (w 0x1724485857504ca 0x23c445c88df00da 0xc3448017007e 0x328a00bc51f000a) (w 0x29c201fc25f012a 0x194c1da860f17ba 0x1c24386895b0e7e 0x203401f89530736))) (q (q (w 0x147c4098823097a 0x1f41ab89b0807f 0x348c2d2828514e2 0x17ac6f182271b1a) (w 0x328c296855f0616 0x79c40d825f1976 0x147c13280050d12 0xc9403040499016)) (q (w 0x147c40984bd13f2 0x1f41ab89c880af 0x254c404805714e2 0x12f401f880b0092) (w 0x204c518880d1046 0xfe28f89f904ca 0x260c3878b8d0185 0x1bd4687874319da)))))))) (q (q (q (q (q (w 0x12d426b85670a56 0xfc00e8a3f052a 0x203451889f9102a 0x140018249002e) (w 0x2cc0d7858c802f 0x20c200ec0050a3e 0x143448df9062a 0x1263878386807f)) (q (w 0x1400181890169 0x5c4c48acf0b92 0xc56785c90d1e 0x15e00b8989000a) (w 0x18640e85cf159d 0x5c4c4826b13f1 0x5e002800300ae 0x7628f801d0099))) (q (q (w 0xfe41881d9007d 0x16346c0809b12f5 0x157c01f821d00ca 0x1d9a01fcdbb000a) (w 0x338427684b31282 0x122c5868057843a 0x36ba01fc48b007e 0x157c63e865101f6)) (q (w 0x1a2440d809b000a 0x30ca032cdbb000a 0x1e044dc84bd00e2 0x7401f833100ca) (w 0x122c28f8dbb04be 0x32140028003002e 0x7600b8819002e 0x7201fc0f903d5)))) (q (q (q (w 0x3214002800304d6 0x15fc220401d802e 0x854140805680d7 0x15e24580051cbe) (w 0x1eb2032c26b00c9 0x371a03ac88d1c62 0x159c334866500d6 0x174c32f82f1038e)) (q (w 0x147c002868919ca 0x21842208db280d7 0x18040e385670cca 0x20e00286891bbe) (w 0x194041826b00d5 0x7467886ef00ae 0x5c24580050006 0x28ba00ec017190a))) (q (q (w 0x239a00ec01d002e 0x89200ec01d002e 0x5c40c801d002e 0x200ec269002f) (w 0xa2c00b405784ce 0x2c36c8cba80cb 0x96c63882610017 0x1428f86891696)) (q (w 0x2c042f1890a80d7 0x15bc36584b50d3e 0xd42b5816f024e 0xdc2d280790056) (w 0xaf42cf849503d2 0x13b40a482db036a 0x99c62a8347025a 0x355c6d2836d1862))))) (q (q (q (w 0x2aa410e825b04c2 0x740358065000e 0x5c002851f0d12 0x96c008800e800f) (w 0x1c133826106b6 0x1a240054007802e 0x74058400b8a3e 0x1e0028003000e)) (q (w 0x5c00282690005 0x3c0038c84801f 0x143de8002800f 0xba2003c007002e) (w 0x1a240f3830b052e 0x387a007c007000a 0x1c002831f067e 0xf5c01480be802f))) (q (w 0x126464f82d50a56 0x140409c89c70e7e 0xb84382870d1506 0xbec1ab897f0a26) (w 0x3b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1004404981955240080),(1,14966702233),(2,1826968),(3,1826931),(5,8523413698177226080424),(6,16107331696),(7,1040454121751486639),(8,98967590600851),(9,1040449725651321031),(10,74961924054138406740631639),(11,1121528813870375093),(12,1121525515335147634),(13,252553672137058329290067755014),(14,11419330872861255594058094492264443680531996205078),(15,299607786041985620508739362830),(19,846849518089030855946956030024),(23,118209714733110),(24,1004408280489803840),(25,1058451475145834560),(27,1058448728514551943),(28,126456051654710),(29,933918),(30,9187564043223227031720),(31,93695994163116321102151711),(32,65289410679054060817121415),(33,581888040229869106081342677015),(34,1823976541990764550),(35,1425454),(36,1950127362490720288),(37,10201727009),(38,14362787926),(39,1967611635298177712997310776205334),(40,122608030023824),(41,1414163272303001611),(42,127005874454574),(43,8228117153868869238937),(44,1966127),(45,111611974123661),(46,1116995523670302840),(47,1841990940500246534),(48,15705047073),(49,15503966322),(51,12953395246),(52,4868360197752703258961924991434891),(53,1040454122422526109),(54,1917024),(56,337595668729131491090884765852505546686495),(57,9076626847211648532614),(58,5801338654073886930349219314401311),(62,16913260668),(64,12952387614),(67,9664061455),(68,74962071650612846535794752),(73,34759015660898587941011482),(75,41210408780412767232747044755116130335),(76,36557867171012091341769419206670147606),(78,15436472489),(79,67797768039999964398932169738355474454),(80,9187564043226314096814),(81,76166901865149464704385041),(83,7869884441453394024628792596889617),(85,1108009760999751763),(86,86322065752142),(87,1121523315774922866),(88,1966314),(89,14362820694),(92,616565172479421906699691614322),(93,103375628089503363965288518),(94,12953444406),(95,2028471242300489109506482273075206),(96,111838108835827811588161620),(98,1108009767241400434),(99,2454411749009051605876224420995094),(100,1855549571292651552),(102,1012721393541430119660534218762),(103,1805998431794724936),(104,1824012830304206920),(106,1058457524204880006),(108,594240538555127000283929116703),(114,21468292110449887904829782267845915993364775559190),(116,135255433986217),(118,15436513358),(119,1747451636638908488),(120,14351814606019314769930),(128,7932964726946336424000),(130,74962477695182193260814382),(132,1581239),(133,963870379506655255),(136,68613440133636077340803186),(137,708172733762614003680923615263),(138,1116998272919207993),(139,139104395567159),(140,842273745968218226),(141,11342585902),(143,117659959230487),(145,14905428604010761609222),(146,1837523629186318408),(157,15704719384),(158,1022419930287661190),(159,1751918947952836614),(160,842269349062525062),(161,8486502173637977514081),(166,4766829299326549916224033975959583),(170,74355800923858062089019507),(173,217903744039531901117022855190),(177,15089702383366206349318),(178,8228076619821747495046),(180,1080966727121363058),(187,1139547609016713330),(189,2398342459004633096206),(190,33853944816845430664527916),(191,6369285749149453444557287637614651),(192,37783174906860529969782809),(194,69521130658506892114133023),(195,106112536551457),(198,76473708761182572816007283),(199,708172733763010338040922243103),(201,8523395679382079324310),(204,14942425704640249831496),(205,15053106169082507141192),(206,69823804974938738677637293),(207,14351832620417824284678),(208,1121515066619011186),(209,1139543212648358002),(214,1917102),(217,94018043199622),(218,98416089710726),(219,124804368777350),(222,1058448728715903022),(223,614090803705735662865151754354),(224,99515601338502),(230,1139543210299138205),(231,194620672491619),(234,810742502202146832),(239,1107986124989735047),(247,106690950599804599530684447),(248,1058448727105191982),(250,12885696545),(251,14315123814493300858897),(252,193132550029904561722414415878),(254,999920077984972914),(256,833264898855452814),(257,5050901890533314343519585285013618),(258,1058456975187476648),(259,132503232209071),(263,63140865400600210235890982374546571292),(267,63774084003459423694667790),(268,26296534905579585044480031),(273,12886147105),(275,129758144094347),(280,8671010148973494280327),(281,1017931725769457778),(283,9334894774494520754291),(285,1058470170803470504),(291,118761685434482),(299,9150643533480057020530),(310,15791448857819310727199),(313,240186967199484584104573526038),(315,1085469776858456122),(326,9187564043223227007144),(328,29319661151888348744564767),(330,1121528813870317743),(331,100617462112370),(333,102816485367922),(336,102816619585650),(337,549708852911251646710138282073),(339,73752813929218680074698866),(340,118211526918258),(342,136355146047575),(345,4868256202625648731358138892238870),(352,9150449855604658192552),(353,12885286945),(357,14430134386),(359,11806479192865622130720),(360,132504104632398),(364,16577388658),(365,16107307089),(368,19647258430245742634549270),(370,309521584070576447957741568032),(373,1711502556964552764),(375,1139547061341495411),(378,126456320720923),(385,9187564038827596390553),(386,1441218405574451232),(388,69520319015320778638180384),(391,389299645075102643614248539636182877913105),(392,136352395288696),(393,16577650802),(397,72542633564357355266506807),(400,794824606286236820655181135894),(401,8855274924974552252467),(406,16712130674),(411,299616248522722925113529073690),(415,136905640812658),(416,1472732059369308232),(418,36574286156377732552253472),(424,1000285777286429109445917474850),(428,126456722931745),(433,1108019662846050418),(437,16107651130),(439,8228072115122340020338),(441,129208120270962),(445,614076294640027436117242904608),(450,15436472493),(451,1441220604597854240),(452,42041297796421577053251128640680681504),(453,206716307021912),(455,1058470169931014317),(458,16174653486),(462,12953428014),(463,98967590625448),(465,842271545871089778),(468,2398328948755641090062),(469,76473745654662473360932978),(470,102815948431406),(474,12987052816778924843040),(475,36574175444400187866800160),(476,139102651064474),(477,14228750536),(482,596758430023418982762189094944),(486,15705333875),(488,14966775872),(489,74357424408490929508499590),(490,124808731189362),(492,132504104435745),(493,10470162465),(500,1108012516490420390),(501,139104933027954),(504,12953198638),(507,1116992768381034553),(508,9150449853955188408377),(513,11584848044704326213661),(520,71032583247638320201138330),(522,14161174642),(540,1085470326815875247),(546,1085497268072161425),(548,1040455773166362759),(549,1884207),(553,1121528813870317752),(557,16577781874),(558,9298023790046486437952),(562,596756922592963301793961427079),(564,76171514199764864320847987),(565,103375628089502813068115986),(570,80273610948623),(571,1085496716571304075),(572,15436619951),(574,70730351765679526212878451),(581,15436898419),(582,606662256222175263997708968090),(590,1017928977057505394),(591,1139547609486778482),(592,14564114486),(593,594282250333222840224126910603),(594,9076816019840971260018),(598,1135012671697158205),(604,16174817326),(612,5132063720829809704225343093735539),(613,136903762043084),(614,119311441690777),(620,74962403881174953736159346),(625,14899667058),(626,18136064199188913963876374),(631,136353804386393),(644,1121531562716274869),(645,76171477279255118197964914),(646,9335169523761758765171),(653,1116971880478400527),(654,74356870844021537101635699),(663,106390084357094681826557981),(664,1085496718316462194),(666,15705358563),(668,1062978719843835950),(674,16980353224),(675,118211661627592),(686,14832697501),(687,8228072115123816439946),(688,1121515066753458290),(691,136903761952921),(692,98968060395688),(706,1080992019110232232),(707,9150670557827942711496),(716,6899902034917157068915),(725,1878069771875745852),(726,106114953109639),(727,1053964371145973907),(732,139103993323693),(734,842273747646120104),(742,1139547610761724018),(751,118207835979890),(752,36574175444400737622622240),(755,819734300642762767),(768,9335174030111171772494),(771,309519768837001462063827255318),(773,1139547610493157490),(781,74357276780479199505956978),(783,999910181373714586),(784,1761394),(787,1017936123883069554),(790,217903744039531901117022855194),(791,1058470169796796589),(793,1139547609419415666),(794,1135043461982617780),(800,1058472919582457970),(805,6936818044912748806259),(813,1017936124017287282),(814,1099007517198532722),(823,1884334),(829,74355800923858062693179507),(833,139104597115068),(842,2914878328410294370321),(845,15089887040847405711394),(846,3449143),(848,3514655),(850,13651153631026661179442),(852,626472622171607639805522198643),(853,74356723270068946821365875),(855,3481873),(862,262473513392659557448776220682),(866,3383583),(870,842273747042107549),(871,3547423),(872,12080996520),(873,75264635367608206870896850),(875,14905473672996545216558),(883,3383599),(886,118207097659506),(887,132506923581645),(888,871585959133831136440144814112),(890,1085495068377948360),(893,3383611),(894,3416379),(903,3547457),(908,1135043453391888462),(911,80273610948638),(913,3383631),(914,3187027),(917,3383639),(920,3514711),(922,2040023),(927,3514721),(928,842273747041992818),(930,1080944184179867760),(933,1892567),(934,15436316700),(938,549706433878633453079281008662),(939,6936818046562150465651),(940,1116972981198831736),(941,37783211994006760236449824),(942,869298094189404320),(943,1139547610493419634),(944,1103481976277581939),(947,6899902032168378056819),(960,15436611648),(961,12886179873),(962,3416445),(963,9335169526511544508531),(966,3383667),(978,1121532112740901034),(981,6288161053426657768778425201737759),(991,1085466477786701902),(1012,1139531664151781490),(1020,6862796847897752903769),(1024,1139535512979595432),(1026,1139537714217492667),(1036,1884256),(1037,74355800919350063542624371),(1043,8523395679932774531207),(1044,950359589014364275),(1046,819735405792378934),(1048,837768498281513018),(1050,864771402066083904),(1051,3579060206902842753046),(1058,1425487),(1062,309521584070553915114050027549),(1068,10551803340134145040398),(1072,76171514222288359344644211),(1073,15704997946),(1078,16711925874),(1079,864791192133902366),(1084,626472017708697830293858042057),(1103,1117010367815032890),(1110,8191178623677325320289),(1139,1917158),(1146,36573585126067982733598752),(1154,1134986279256711183),(1162,549706435059391727324541722682),(1178,9298240006262598221958),(1180,16913350780),(1190,2629919),(1192,614092617278932527193330368646),(1193,1116998272918429726),(1194,238048629948448),(1195,157784281120800),(1197,3449209),(1198,3088705),(1199,9150666030035837517881),(1200,122607157584017),(1202,26599578134303431016497166),(1204,36574286124865180886564896),(1209,4612172457769041354784),(1210,309521584070553915114385768480),(1214,8228076619822955438215),(1215,96718677800160054364004384),(1220,12886081569),(1222,11437526296992653131814),(1228,309514328670813196232205615135),(1231,1044962122311065775),(1234,2398346963154150539278),(1235,1445722007819452472),(1236,309521584070576447957808676896),(1238,15503966423),(1241,2892097),(1244,16644882552),(1246,3579082725450198769693),(1251,3383607),(1252,36574286084320138514333728),(1260,3449175),(1268,1117010367546597430),(1271,1116998272918749241),(1274,1581152),(1276,1966110),(1297,1121523865061097589),(1301,131953878229050),(1303,1884190),(1304,1916958),(1305,864776895597092923),(1306,56221839838157080735432850),(1307,1917097),(1308,12885426223),(1310,2398328948755641057294),(1320,1116976276981882958),(1324,596758433233301074223644999712),(1325,1058448727910498350),(1327,7084387479603508289550),(1331,131954281717904),(1334,16174817310),(1338,74962477695182193261142151),(1339,455612715245090992391564951686),(1342,2398346977998295793690),(1348,1441218405574565920),(1349,1139543212648317098),(1350,1139544862318485724),(1352,16712130787),(1359,1085497268072218825),(1360,1058449279075868826),(1364,9298240006267967332527),(1365,1693481561116835896),(1373,1139543212647948445),(1374,1053964373361049804),(1376,13872496542762007986201),(1383,12885540897),(1384,3579082729848245288992),(1389,37781108803955435071840270),(1390,9076798001593970139286),(1396,309504657042854804172140847118),(1399,16926990841650492131688462),(1406,134702725243050),(1408,29319698112917294823981070),(1414,15436562490),(1418,29319698112917294823981078),(1419,26599578080272879938953242),(1423,12987052816778052313120),(1427,10551929453568162258970),(1441,1116998272918601785),(1442,1121530463808970968),(1445,106115020071065),(1451,1589839395187032124),(1453,616568496988527867829474181320),(1455,11437373169657520209951),(1457,106115422896285),(1459,1139544862318362829),(1462,1134992874514653262),(1468,15503966391),(1478,1139543212648267957),(1483,16711999710),(1486,37783211921949166198521888),(1490,1085494518957662409),(1497,1139539913106366621),(1500,129208119345182),(1505,14020088512500852293692),(1510,98967590600800),(1511,16106913871),(1513,10551929453568162258958),(1519,11437373169657520111647),(1525,968374537145409671),(1526,12987052816778589241376),(1528,1121523315305160857),(1530,309521584070535900715876286496),(1543,15704965174),(1548,563003285641371677),(1551,126449676247070),(1556,12214255663),(1560,102816485294234),(1561,15436529718),(1564,106115422830749),(1571,9076843046387410395305),(1572,309521584070535900715809177632),(1596,16108011616),(1598,788210208669253766),(1600,1135039063399309484),(1602,1966310),(1606,11437499272096421175334),(1607,1134992873239355453),(1611,16174424110),(1615,12617969311018801094687),(1622,1966176),(1627,9076622340865188372615),(1628,16913318012),(1631,1035945574924869696),(1633,102816753819818),(1637,1139539913509036205),(1640,1053964372689502346),(1641,102265051635847),(1656,1085496717980590253),(1657,1134986279256858705),(1659,1058467972987986059),(1660,14295900304),(1664,122059884806237),(1667,1103511113872875695),(1670,385054),(1671,132506923409578),(1673,131954280882240),(1680,9150666051479267958950),(1681,1139544862318485692),(1682,702640713217220636),(1694,16108011550),(1698,1116991675178483832),(1701,16711925943),(1703,68725718106141),(1707,124806650757288),(1712,12987016787981636984849),(1714,102816284008587),(1725,136355548954703),(1730,1139543212648104124),(1739,2877984840262942375950),(1745,11437499272096421175318),(1751,8228072111824878903446),(1757,129207784300683),(1773,1139547059998621724),(1774,1916975),(1788,74355800923858063028699251),(1810,16644915320),(1812,1400667868462891030),(1818,15705047104),(1821,1139543208419590174),(1822,16174620718),(1827,226503757856800),(1828,1292581477406097430),(1837,1139540460647653546),(1839,9335137998015013806255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539828 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x189a032c1a514ed 0x20e00381c50222 0x19040d9826b14e9 0x95c6dd84e9082a) (w 0xc003868906e6 0x9ac001408b800a 0x2c40028001012b 0x2a600280010116)) (q (w 0x2d600c80170161 0x2a054c0070152 0xc003837304ba 0x12061c0050002) (w 0x355c0054095812a 0x30c04a80b08197 0x2a605480050002 0xa061c9610009))) (q (q (w 0x2a406bc00504c6 0x1da054c0050002 0x13740df81670dde 0x22c32d8dbb09d6) (w 0xc003837304ae 0x1de00280dd0392 0x22e00385170fd1 0x58c3998743013d)) (q (w 0x2b442a081a90042 0x28f414882e112aa 0xbec07c83571392 0x38d47128c0f10c6) (w 0x2cc003803b055a 0x3c4c4807d0a3e 0x2a404580050006 0x2c4002800304d6)))) (q (q (q (w 0x1c05a80a900ee 0x2a403b806c801f 0x640364077801e 0x3e003800f00ee) (w 0x13b426f848d0c69 0xa9c1c78ccb0b36 0xdcc11d8213033a 0x1400180070a3e)) (q (w 0x2ba43da40198196 0xa03bc8af1046 0x22e058800504be 0x2a400780190196) (w 0xc05c808a8033 0x3c0658007000a 0x994690400f8032 0xc0ee800706e6))) (q (q (w 0x3c51b8019800a 0x3e003800f015e 0x15a410284e90189 0x22e00386891aae) (w 0xc000826b1909 0x22a000c00f000a 0x428b87e91766 0x12f44dc40a9800e)) (q (w 0x1e0416d8d3d0132 0x27405440b59312 0x27600780050006 0xc3a054cb570769) (w 0x13dc04c844d1c92 0x12f405484fb09fa 0xd5c47088390f46 0x2cc58681851372))))) (q (q (q (q (w 0x1c01d40998a3e 0x2a404c87808153 0x206403e8989001e 0x39c20082270b4a) (w 0xdbc2af897d02ca 0x3c00280030616 0x22a04cc007013a 0x140018099070a)) (q (w 0x1a204cc001001e 0x157c4be81650802 0x1a600280030616 0x9ac034825d0115) (w 0x1400180010132 0x31e464080b48003 0x24d406a80d7044e 0x77c13280e701f6))) (q (q (w 0x27400081c31b5e 0x2cc00280030d12 0xa000c00f0a3e 0x2ecc045800504ca) (w 0x1c02885170fd2 0x3e4021888280d3 0x5c45f6851a8087 0x1c1438686c50e7e)) (q (w 0x2641cc87808133 0x16c06d8167069e 0x10c05a84ed01aa 0x147c0598007000a) (w 0x1444c48001001e 0x12f41c4405b85b6 0x2034411880912a6 0x1e44d280328133)))) (q (q (q (w 0x165c3438259069e 0x76c274861b0b22 0x10c02d80b50012 0x1400186890132) (w 0x4007851f0166 0x1fa45d9808b1312 0xb6c00380510a2e 0x10c34a403380d2)) (q (w 0x205446f89ef0f4e 0x2cc00380331172 0x3212019c0010a3e 0x3c0198051812a) (w 0x23b425e801c8067 0x764708839113a 0x26e402dc4bd04e5 0x2cc00e851f0166))) (q (q (w 0x30cc3c0807d0a3e 0x147c05980070086 0xec0198001001e 0x174c1ac4001800e) (w 0x3c000801d959e 0x1732000c00f1032 0x18cc26b85670b6e 0x612019c007000a)) (q (w 0x11dc2b340698a3e 0x321407685610abe 0x14001800700d2 0x1a6000800f07a2) (w 0x87c3318d0f0b09 0x157c19f84d70ace 0x1c34481c50ac2 0x25600283190006)))))) (q (q (q (q (q (w 0x25412e82630115 0x2a204ac0050006 0x3c04a898900d2 0xc7c04540698002) (w 0x142dc8033064e 0x29c03f813e8067 0x139409b8139134a 0x238441c87a30416)) (q (w 0x12840278d0f06ae 0x159c6428781161a 0xcc03e8005096a 0x1a4021800f0002) (w 0x13e003851f0166 0xc181825f0115 0x321400280070342 0x3c000804f00d3))) (q (q (w 0x3c00e800f00a2 0x3c40c80070076 0x1d02000c00f11ce 0x6dc0d9849d09d6) (w 0x51c08c400f800e 0x359465b800f01f6 0xc00386890542 0x18bc045400f800a)) (q (w 0x51404183730032 0xc00380311c6a 0x2a018c001000a 0xdcc00c862f0c4e) (w 0x2e0028003000e 0x183c26c829b040d 0x1df424b8653089a 0x3e417d89550e66)))) (q (q (q (w 0x5a40188c0f1c4a 0x140018007002a 0x2c007851f009a 0x2c03680a90002) (w 0x5c01e400b8002 0xc00380af02d2 0x4005800f000a 0x30c427583628017)) (q (w 0x1c344829b1a0e 0x560028003043a 0x2c000800f0071 0x1a841368780802f) (w 0x2c0028003031e 0x4007804d002e 0x5e00588e70a3e 0x1df424b80ab0ca5))) (q (q (w 0x5344aa85350e66 0x220c5a184bd01f2 0x1a2400b88b511da 0x1340028003000e) (w 0x4007851f0016 0x6600588190152 0x6400584b500d1 0x1a6c11582028063)) (q (w 0x3941e1819b0ace 0x1ce401884990a4e 0x1b1417b82f313b2 0x540a6807d0d92) (w 0xc0038033031e 0x238445a8019000a 0x3e400588e51072 0x3c02680171106))))) (q (q (q (q (w 0x2c473851f0002 0x2c40c80070076 0x30c13180ca8017 0x1e0c0a280831312) (w 0x1400180010016 0xa000c00b003a 0x2e000800500ae 0x1c005826902d1)) (q (w 0x424002800300d6 0x11e400140078002 0x60008007000a 0x146a001c38b1241) (w 0x4271400584d6 0x40c35582a2800f 0x3e1ab83368017 0x5645080970165))) (q (q (w 0x22d44768a891105 0x220c4bf88ee802f 0x6645a889d11da 0x4476800b14a1) (w 0xc6000868a8017 0xe64182835306a1 0x25743274033808a 0x18442f4856f070e)) (q (w 0x19cc024878a8077 0x18441ab803b0b4a 0x10c428085288077 0x13e1dc850c807b) (w 0x66a028c00116f1 0x1ea40b68b1f02c6 0x1b1439f85290f2a 0x1c34214808f010a)))) (q (q (q (w 0xd5c1c389a50e0a 0x145c67c850c80af 0x112034c5b10992 0x73c1288747004a) (w 0x11342f985ef0666 0x4b409c813709e6 0x1b142c5816f134a 0xe64382878d0dce)) (q (w 0x73c06040258002 0x1d24394809f00d7 0x93419c816b02c6 0x13ec27e8025011a) (w 0x1e343c2873f0cea 0x1c1c38686fb0e56 0xd5c2c583990e0a 0x2e3427d8528804b))) (q (q (w 0x45c38688310e7e 0x245203eca8904ca 0xef4294842d07f6 0x209c25887230e7e) (w 0xe6c07387050e1a 0x12d40008645147a 0x22c43088969002a 0x2141fc887d115e)) (q (w 0x1fe450889d086e 0x10dc03f807d1089 0x22bc43e88a10f3a 0x2e3203ec051113a) (w 0x146c6a2817b1bb6 0x349447a407f8f6a 0x1a1c27d85170fca 0x20e2d8834f06aa))))))) (q (q (q (q (q (q (w 0x349454f81cd03a9 0x2ca045c42f086e 0x14a45f684fb009e 0x5bc42c812d0116) (w 0xcdc0b582d2809f 0x22e2f3828705f6 0x220c046c0f50089 0x2dc09c88390dae)) (q (w 0x22c4d2816f009e 0x1c3436289c70e7e 0x152c04183990e0a 0x1fc2d885db0b16) (w 0x21455d8a5e809f 0x13c46f87a7179a 0x144124826504be 0x26f43f6404f80fa))) (q (q (w 0x6342eb84fb11be 0x1324034842f19f2 0x13e03e804f008e 0xf4353822d00dd) (w 0x1cfc0788335014a 0x1c3409c86fb0d5e 0x1dc4d287050e16 0x10dc0bd8357070e)) (q (w 0x1ed428d8945050e 0x14a2034c857112a 0x1cfc09280a5081e 0x131c26281630d5e) (w 0x28c07a870b0e1a 0xbec1d48a3d0736 0x216c49287b719e6 0x1d1c035406f912e)))) (q (q (q (w 0x3440dc8727019a 0x14fc0be80cf024a 0xf458f813909fa 0x1cfc0b78bc30ce6) (w 0x1c34362878d0f0a 0x18441c387050e0e 0x15a037c06f06ae 0x179c482800f02d6)) (q (w 0x23202bc06900de 0x1b5c37d8053026e 0xa1c007860706ae 0x220c5a188ef0e0a) (w 0x15c41c88ed0032 0x1442ed858b0a96 0x83a02bc04f00fa 0x1c1c23883e10f0a))) (q (q (w 0x2fd45ce834500d3 0x1844143897f15b6 0x221c4f7808506ae 0x243c46f87a71222) (w 0x94477406f9206 0x175c47088390e32 0x1f4027806f00ae 0x9da012c0510a96)) (q (w 0x16c42228545171a 0x1d1c392806a809f 0x2c7c26280d101de 0x256c39f8653007a) (w 0x1c2438684910f1a 0x152c1cd80150e0a 0x1844450889d1146 0x66c2944057915e))))) (q (q (q (q (w 0x13c02b88b080d7 0x1442c5887d07f2 0x9946a2404f804a 0x22542eb8117008e) (w 0x175c64b405791da 0x15c19b888300df 0x11fc1a784f3025a 0xeec5468b8d0d0e)) (q (w 0xbbc2d884450a8a 0xf0421640578002 0x1140cc808f0866 0xfec2fa81cf0e8e) (w 0x13ec27984f5089a 0x5f2022c0010b16 0x14a4239822f0866 0x114568867512e6))) (q (q (w 0x1e1439f8335007a 0x4dc37d87230f1a 0x1c1c386812d0272 0x162c1c380930e0a) (w 0x2484022c357050e 0x23b444a894510ae 0x10a40b1806a80ef 0x104430f406b811e)) (q (w 0x17c0cd407d8002 0x6ac07a84c70a7a 0xd145ce8139026e 0x3c4cc860717ea) (w 0x9202fc3570c22 0x140405f408580de 0x4e407a86a5098e 0x181c3c68bf5173a)))) (q (q (q (w 0x1c141438357001e 0x220c5a1871911de 0x21447088390032 0x15c2ed854b00ee) (w 0x1de0288025009e 0xd145ce813300d1 0x1844007897f17ea 0x244444389ef06ae)) (q (w 0x15c03b8903121e 0x3e0288025009e 0x2aac2b5402586d6 0x209c32283cf096a) (w 0x368c5af80e70166 0x11c4e3895b03d2 0x16438287090e8a 0xc6c1cd851719ee))) (q (q (w 0x22444af8001001a 0x1442e48d7b0646 0x1f22006c025001e 0xc1c0aa80731036) (w 0x2c059404f85e2 0x128a005c8ed097a 0x13c6fc867b0392 0x79c00585e105e2)) (q (w 0x2e32388ed11d2 0x64c28b80ad00f9 0x74407387ed104e 0x1bec6468da30806) (w 0x391c0008287138e 0xedc2f080b3096a 0x11c00588831686 0x3447488ed00b2)))))) (q (q (q (q (q (w 0x24fa006c025001e 0x213c48c8891008a 0x3c2a580510b92 0x16aa027c00d004a) (w 0x641bd87070bba 0x1641ab80470016 0x13c474871911de 0x32b4012800f001a)) (q (w 0x5443e400b801e 0x28ac0058531000e 0x3dc10b850a801b 0x116c096819f094a) (w 0x1a007c00106e6 0x1ac59340158016 0x1c1438686c50e7e 0xd5c41b8387134a))) (q (q (w 0x1ca4395846a804b 0x22540128944809f 0x10c02d892110ae 0x68c29880b3002a) (w 0x35ea012c00d0016 0x8cc059804300b6 0x2c1b98025002a 0x4dc0b1804e804b)) (q (w 0xb84382808f0856 0x27bc021897f003e 0x2cc1ab8007110e 0x2c0d185311222) (w 0x944878841001a 0x9a006c025179e 0x11341ee84070682 0x197432a8bed076a)))) (q (q (q (w 0x1854395895b0e7e 0x1c14384870d0c1e 0xd5c2a582cf1392 0x1c5a14025897a) (w 0x14c447780b3004a 0x23b444e88e10346 0x8cc1db80b2804b 0x9447480151106)) (q (w 0xdcc00688ed11be 0x18b458a400b8016 0x12f407c8755025a 0x15443f874b0166) (w 0x22d445c88c71472 0x20d2006c0010016 0x40423284af08c2 0x560008645099a))) (q (q (w 0x2cc25e80f9018d 0x15443f8089002a 0x341fe84011472 0x2c45a88b9118e) (w 0x3bc0078b16801b 0xf427e84250852 0x20dc0f783b517da 0x28e402a887f0086)) (q (w 0x14c446480b3097a 0x22ec419800d0346 0x22d445c88c71132 0x2c45a8d130016) (w 0x2b3c03789888017 0x2b3c0c48bcf0016 0x7d445c400d8016 0x1c2005c00b001a))))) (q (q (q (q (w 0x2cc607806d055a 0x24e417d8974801b 0x15142568c0f1c4a 0x2c1e6800d174a) (w 0x2c058805109f6 0x15dc4cf81ac801f 0xf345d2800d079a 0x3c2ae80b10016)) (q (w 0x3600580610016 0x417785471579 0x1c2007c3cd174a 0x24e200ac0b3097a) (w 0xbec00a800f00be 0x218c0288c0f050e 0x2c0588e2500da 0x38d40058061001a))) (q (q (w 0x4031400d8016 0x40068062801f 0xbd45198a7c801b 0x1924545820b030a) (w 0x4006848b0d16 0x2e34132839e802b 0x2a2c00a80258a2e 0x3424586a919e2)) (q (w 0x239c0068b0d1866 0x345864015801a 0x20640418308804f 0xb34132826b00fe) (w 0x82c3548015022e 0x9c006848b1516 0x122c3548a8b004a 0x239c00a8117001a)))) (q (q (q (w 0x192428e4015801a 0x3212012c0010286 0x5600a803d801a 0x2cc01280390031) (w 0x1e2c17d84bd0e1e 0x11c5e18b9d1352 0xd5c4dc86110896 0x102027cb0d1972)) (q (w 0x28d422380dd07da 0xc1c3e480ff0076 0x12f45b68bf505e2 0x2413580b3030a) (w 0x20640a188ad004a 0x32e41ab844b008e 0x2232012c001161a 0x174c4898849008a))) (q (q (w 0x15444e3898c8077 0x220c1bd8705050e 0x9401d801911ca 0x18441ab804f0dde) (w 0x2c3465c89b91032 0x176c00a800d0916 0x1e0400688e7007a 0x22b41764015801a)) (q (w 0x1f2200cc00105b2 0xbc4183801901fe 0x964d383968033 0x2fac17682970401) (w 0xee08382d903ca 0x161a019c07b0065 0xf600085b110f2 0xf201dc6ed0075)))))))) (q (q (q (q (q (q (q (w 0xf618982cb0552 0xe617d80391685 0x1c3c41580330f35 0x150407c80f301ee) (w 0x25a458a8b010e86 0x12f452c842f17da 0x10609683208067 0x2cc02184bd0066)) (q (w 0x9ac0418397007a 0xe42d880471032 0x26e4473844b000e 0x400a800d004e) (w 0x3465c800d190a 0x2fb439281f6800f 0x1854395873f0176 0x27242a787050e1a))) (q (q (w 0x643d18025059e 0x2cc0c288e511c2 0x50c3fc826b0076 0x66000881906ae) (w 0x7f41b184fb05d5 0xb84169812d050a 0x9600082cb0626 0x12d42ae817f1391)) (q (w 0x91c56e83d319a6 0xbc01280e70bbe 0x271c1ab83130596 0x1c1c3c287050df6) (w 0xb82012c001059e 0x2cc02184bd0082 0x6401c82cf004a 0x1c4dc83571032)))) (q (q (q (w 0x40068015004e 0x34473800d0cde 0x343c0800d190a 0x340c48818800f) (w 0x1e0068781000e 0x352a006c1630249 0x45cb40158002 0x422b8b5a8033)) (q (w 0xfac24f86d2804b 0x21b2013c0010596 0x6a400d402f8002 0x115c009401b83e6) (w 0x432284af0962 0x4dc00d82d68027 0x48a00dc2871b46 0xf5c014840701a2))) (q (q (w 0x12642958527089e 0xcea001c9650006 0x74c1eb8407001a 0x126429583b50496) (w 0x1a744ec8739007e 0x1b24362844f0dfa 0x3e45e989650d8e 0x21a006c4bd050e)) (q (w 0x220c476800d04f2 0x175c02c88e11072 0x7cc001400d8212 0x1a744ec8739007e) (w 0x2bbc36486c512b6 0xe14380f917a6 0x7e437b873f1ac1 0x6e09b81390036))))) (q (q (q (q (w 0x840118e2905ad 0x23a400d82b28043 0x8402380d91072 0x3e4143854b0006) (w 0xe006804704d2 0x2f400184bd0621 0xe059800d008e 0x7bc07c815b0a55)) (q (w 0xc44e887d113e 0x2b02001c0b30212 0x2bbc36485ed12b6 0xc0407c8bd312ca) (w 0x26b400189f4801b 0x4a001c001001e 0x2d2c168401b899a 0x45cb80028043))) (q (q (w 0x32b413381868007 0x8e02c80470006 0x175c46f8279030d 0x9a40018023008e) (w 0x9a464280038046 0x27e4001c0030cde 0x13d2001c00314da 0x466840238002)) (q (w 0xce0008d008053 0x11f201dc0010c3d 0x42d7403d8002 0x60008804807f) (w 0x11a020c1b712a1 0x7940234043843a 0x1560f48046809f 0x11a02bc259008d)))) (q (q (q (w 0x31f4023405b8436 0x1862cc804680bf 0x11a031c5ad008d 0x2a8402340698892) (w 0x1be72f804680d7 0x11a038cc47008d 0x81c02340738872 0x1ee12480a080ef)) (q (w 0x11a03ecaa9008d 0x8c40234037806e 0x17602e804680ff 0x11a041c141008d) (w 0x5340234085852a 0x1600280468113 0x11e0018007145d 0x22e25e83c517d9))) (q (q (w 0x23633985e51445 0x1b441a786291a45 0x2a2c10583351c7a 0x218401283ba811f) (w 0x132012c63b0996 0x1a8464b80750e6a 0x180404785d30dfe 0x8bc04640758dde)) (q (w 0xcd410586bd0b36 0xe1a029c58b00a6 0x14a046c6fb0e0a 0x1f2402485670f16) (w 0xa1c24586ef11c2 0xbcc17b82f106ae 0x244c02240498c0e 0xcd40d580490ba6)))))) (q (q (q (q (q (w 0x6041ab85db011a 0x1bbc012804d01f2 0x122c14380751972 0x20643c08a2f059a) (w 0x32140238003161a 0x11c0178003003a 0x2c4fc401d8896 0x22a012c003003a)) (q (w 0x20942d88a891366 0x132022c4bd1892 0x208c43780450e96 0x11640a880d059a) (w 0x114024cc971311 0xc00e800b1016 0x2c4084025804a 0x942eb8003003a))) (q (q (w 0x11627d8b9c804b 0xc00580251771 0x2e00e8019003a 0x114c5f8831f0519) (w 0x2c058401d8ace 0xc0038a30804b 0x2c47340538016 0x2d141f3868280eb)) (q (w 0x1c414686290a12 0xb341e6807b0ac6 0x15d431c81170016 0xeaa038c02500a6) (w 0x5dc1f4847b0dea 0x2d7c5ef828503a2 0x182c178875f0c72 0xb34013804d0aea)))) (q (q (q (w 0x4b4226803280f7 0x1cfc5938c9f0a4e 0x1ec37b86a10e62 0x12d432681171c76) (w 0x9c026806d0ebe 0x15d4038800b059a 0x9e029802500ea 0x2d9a019c07100e9)) (q (w 0x88a036c3af0dea 0xfac3af806d003a 0x9c03a85750066 0x94001811700a6) (w 0x4ec2698084803b 0x14c1e6818108d2 0x7449c802500ea 0x218c0018e351462))) (q (q (w 0x3774029802f0016 0x144404400b8016 0x11c0058003000e 0x540058c328007) (w 0xe00180190006 0x20a401440079872 0xc618834d00c2 0x5614c80028017)) (q (w 0xa00ec29b0005 0xddc001402586da 0xbe1ba8002804f 0xa019c0430005) (w 0x52400140438746 0x14e0a38002808f 0xa036c1450005 0xd1c001407186e2))))) (q (q (q (q (w 0x1ee1a4800280eb 0xa042c34d0005 0x16c001408b875a 0x23657e800280b7) (w 0xa030c0610005 0x330c001408f94b6 0x2562de80028127 0xa04bc13d0005)) (q (w 0x192c00140998eae 0x1ae0358002813b 0xa04fc1bd0005 0x1b34001403f807e) (w 0x28e72d80028143 0xa052c5390005 0x2004001406f80de 0x1ce0398002814f))) (q (q (w 0xa054c7670005 0x1f400140ab846e 0x2b65b1800280fb 0xa01bc0370005) (w 0x30c4001407f80fe 0x17602e8002815f 0xa041c0830005 0x7c400140018002)) (q (w 0x2d608980028167 0xe7a001c0890005 0x239a044c0271c7a 0x34c01440b78066) (w 0xe4308875a8173 0xe64dc8cb90f02 0x1bc03a834f0972 0x2ee24580a50b4a)))) (q (q (q (w 0xe205ec0af00ed 0x32e43c0874d06ce 0x2ec05e806d0972 0x122c052806f0b4a) (w 0x2a2a01cc0b7190a 0x2c9c40640a5814e 0x1c3c367839910fe 0x27bc00188b8814f)) (q (w 0x1d0c3788887102a 0x294310804d014e 0x1b425c8c971c7a 0x1d4042834f025a) (w 0xc00e80768007 0x239c05b8c850072 0x7625c80488007 0xe0018039990a))) (q (q (w 0xcc024c0bd013d 0xe644a680b480ef 0x47c24c8cbf183e 0x19ac25a84a10ace) (w 0x29c04680930e66 0xcc026834f0722 0x1e0460c874c810b 0x19ac25a8cb91032)) (q (w 0x21404c80750ec2 0x4b403680530972 0xe403785e500ee 0xe540198d0f0f4a) (w 0xc41968a910e6a 0xe4738003190a 0xb9a018c073013d 0x24c0e08037009e))))))) (q (q (q (q (q (q (w 0x25403a80a50722 0xc40238053072a 0x4240198e3d0142 0xe0018c8511ce) (w 0xcc01b80930241 0xde53383908063 0xe60b78b270bcd 0xae015802d011d)) (q (w 0xc04180690079 0x2c2016c3cd00b6 0xcc016403d813e 0x16c01980b9005b) (w 0xf54014404f807a 0x13c22d8043020a 0xf402d80330006 0x10e3d58886807b))) (q (q (w 0x2bc035823d0021 0x26c08d803d0152 0x2cc03080a90012 0xf40054011807a) (w 0x3c00140118022 0xf625c80118022 0x232445c845d05c9 0x221c28289a8809f)) (q (w 0x225444b87e513d2 0x1ccc4aa804e80c3 0x13bc4b28c9f000a 0x3e464b8065022a) (w 0xb041a78a3100c2 0x38f41cf82c5005e 0x1184026808b0066 0x11340168009007e)))) (q (q (q (w 0x22c00880290112 0x1ec019803d00b6 0xe7c00a802c800b 0x22c00880051c7a) (w 0x42002c011003a 0x2a004c0050092 0xc0078009000a 0x2601980b0800b)) (q (w 0x22005c06d0f05 0x32471a40118972 0xe43628c0f1c4a 0x13400880159462) (w 0x14c0418069192e 0xf34002812d0006 0x2400e80090066 0x20d2004c003001e))) (q (q (w 0x41a7804d003e 0x10449a80750c8a 0x11d4416871f036a 0x14c00480030eb2) (w 0x22e2008c005008e 0x2fb44438815003e 0x134053874305b6 0x3a404e8645069e)) (q (w 0x4055828314ce 0x1e403f8005025a 0x15402b803500ba 0x7e00880030012) (w 0x8f401b802500c5 0x1ce43788cac8053 0x299c04080390d8a 0x1d2c0268029013a))))) (q (q (q (q (w 0x1b4008807f003e 0x24002812d0006 0xe740128d568023 0x4600880b0803f) (w 0x2a2c2d880a31aad 0xa604d805e804b 0x1c141a78399009d 0xa14021402d8d8a)) (q (w 0x1ce4378802d00ea 0xe436486c50d3a 0x20346a7884c805b 0xb440488250fba) (w 0x15c02e874b009a 0xe54012802900aa 0x14c02384b9192e 0x38f4002812d00da))) (q (q (w 0x9600180090022 0xa403480150099 0x14c02384b9192e 0xc0088005025a) (w 0xc2008c025079a 0x12c1ed80970056 0x7c03a83f1057a 0x19c1ce807d1aae)) (q (w 0x2c0ba80030002 0x2c40088009000a 0xc0078011003a 0xc00c800300a2) (w 0xa002c44b0007 0x377400140099852 0x4668680028017 0x175c3628705002d)))) (q (q (q (w 0x1e1c009401582e2 0x39c07c804d05de 0x140008003002a 0x1efa000c00b0022) (w 0x21c2228d85004e 0x1400180010122 0x2c2d881170022 0xc02c80050032)) (q (w 0x16400140018012 0x36261800c8017 0x843f6852f11bd 0x3436287c90e72) (w 0x23b43a5804d17a6 0xc51c85d711de 0x14000800b0032 0x8c6478044801b))) (q (q (w 0x6c1d783fd0076 0x5bc096871911de 0x3ac3e489570216 0x175c1fb8d9701ce) (w 0x140018019001a 0x60018d0d0002 0x862006c0190009 0x13413c88b51686)) (q (w 0x34005824f0e96 0x404380050122 0x37740018d0d0006 0x112c02880090006) (w 0x28e400140018006 0x1c038875c800b 0x5d400283d9015a 0xb0a002c00b0002)))))) (q (w 0xc00080050726 0x1844b001e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h79 h88 h95 h97 h103 h109 h112 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539828 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3960,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u88 (R u82 Z1007 82) 88),(R u109 Z1898 109),Z2953⟩,⟨⟨Z307,Z4036,Z307,Z307⟩,(R u88 Z1233 88),(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z547,Z4123,Z547,Z547⟩,Z1404,Z2343,Z3596⟩,⟨Z783,Z1539,Z2691,Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3978 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1069,(R u98 Z1950 98),Z2997⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4056 u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1274,Z2201,Z3337⟩,⟨⟨Z612,Z4149,Z612,Z612⟩,Z1437,Z2446,Z3644⟩,⟨(R (R Z825 u79 79) u112 112),(R u88 Z1649 88),(R Z2751 u125 125),Z3904⟩⟩,⟨⟨⟨Z176,(R Z3999 u112 112),Z176,Z176⟩,(R u88 (R u82 Z1115 82) 88),Z2031,(R u127 Z3056 127)⟩,⟨⟨(R u1 Z426 1),Z4074,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1325 82),Z2231,Z3452⟩,⟨⟨Z652,Z4165,Z652,Z652⟩,Z1481,(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R u82 Z903 82),Z1753,Z2802,Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4018,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 Z1213 88),(R u109 Z2103 109),(R Z3118 u128 128)⟩,⟨⟨(R Z507 u66 66),(R Z4106 u103 103),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1377,(R u109 Z2306 109),Z3506⟩,⟨Z719,Z1513,Z2635,Z3830⟩,⟨Z952,(R u34 Z1813 34),(R u55 Z2865 55),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3964 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1012 82),(R u34 Z1917 34),(R Z2961 u125 125)⟩,⟨⟨Z314,Z4042,Z314,Z314⟩,Z1251,(R u98 Z2160 98),(R u127 Z3258 127)⟩,⟨⟨(R Z560 u79 79),(R Z4136 u112 112),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1421,Z2349,Z3616⟩,⟨Z787,Z1545,Z2699,Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1074,(R u55 Z1968 55),Z3004⟩,⟨⟨Z384,Z4060,Z384,Z384⟩,Z1283,Z2214,Z3375⟩,⟨⟨Z616,Z4153,Z616,Z616⟩,Z1441,(R (R Z2459 u47 47) u64 64),Z3706⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),Z2767,Z3910⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4005,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1129,(R (R Z2061 u103 103) u112 112),(R u127 Z3063 127)⟩,⟨⟨(R u65 Z443 65),Z4078,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1334 82),Z2242,Z3463⟩,⟨(R u109 Z664 109),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨(R u82 Z910 82),Z1769,(R u63 (R u55 Z2814 55) 63),(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z244,Z4023,Z244,Z244⟩,(R u88 Z1217 88),Z2117,(R Z3122 u128 128)⟩,⟨⟨Z513,(R Z4110 u103 103),Z513,Z513⟩,(R Z1389 u95 95),(R u109 Z2313 109),Z3542⟩,⟨Z723,Z1519,Z2644,Z3840⟩,⟨Z962,(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3969 u79 79) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,(R u98 Z1932 98),Z2966⟩,⟨⟨Z320,Z4046,Z320,Z320⟩,Z1260,Z2170,Z3319⟩,⟨⟨Z588,(R Z4140 u112 112),Z588,Z588⟩,Z1426,(R u109 Z2362 109),Z3620⟩,⟨Z793,Z1552,Z2732,Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3986,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1093 18),Z2013,Z3015⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,(R u18 Z1293 18),Z2221,Z3399⟩,⟨⟨Z620,Z4157,Z620,Z620⟩,Z1447,Z2511,Z3722⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),Z2781,Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4010,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1150 u24 24) u31 31),Z2080,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u31 31) u59 59),Z2258,Z3488⟩,⟨Z680,Z1501,(R u55 Z2601 55),Z3800⟩,⟨Z917,(R (R Z1794 u97 97) u103 103),(R u63 (R u55 Z2821 55) 63),Z3934⟩⟩,⟨⟨⟨Z275,Z4028,Z275,Z275⟩,(R u88 Z1224 88),(R u34 Z2128 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z524,(R Z4115 u112 112),Z524,Z524⟩,Z1394,(R (R u109 Z2323 109) u125 125),Z3561⟩,⟨(R (R Z749 u31 31) u47 47),Z1529,Z2652,Z3854⟩,⟨Z966,(R u98 Z1838 98),(R (R Z2934 u59 59) u61 61),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3974 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1059,(R u98 Z1942 98),Z2989⟩,⟨⟨(R Z347 u79 79),Z4050,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1267,(R (R Z2195 u47 47) u59 59),Z3327⟩,⟨⟨Z598,Z4145,Z598,Z598⟩,Z1430,Z2374,Z3637⟩,⟨Z814,(R (R (R Z1630 u24 24) u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3993 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1108 82),Z2021,(R u127 Z3049 127)⟩,⟨⟨(R u1 Z420 1),(R Z4070 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1316 82),Z2226,Z3437⟩,⟨⟨Z632,Z4161,Z632,Z632⟩,(R (R Z1471 u31 31) u61 61),(R Z2539 u97 97),Z3758⟩,⟨(R u18 Z886 18),(R u98 Z1742 98),Z2788,Z3918⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4014,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1181 u95 95) u119 119),Z2093,Z3101⟩,⟨⟨(R Z484 u2 2),Z4097,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1369,(R Z2270 u112 112),Z3496⟩,⟨Z695,Z1508,(R u55 Z2613 55),Z3818⟩,⟨Z948,(R u34 Z1802 34),(R u55 Z2829 55),Z3938⟩⟩,⟨⟨⟨Z300,Z4032,Z300,Z300⟩,(R u88 Z1228 88),(R u34 Z2137 34),Z3220⟩,⟨⟨Z531,Z4119,Z531,Z531⟩,Z1400,(R (R u109 Z2328 109) u125 125),Z3579⟩,⟨Z779,Z1534,Z2680,Z3861⟩,⟨(R u18 Z985 18),Z1850,Z2941,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3961 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u88 (R u82 Z1009 82) 88),(R (R Z1901 u97 97) u103 103),Z2958⟩,⟨⟨Z308,(R Z4038 u103 103),Z308,Z308⟩,(R u88 Z1234 88),(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z548,(R Z4133 u112 112),Z548,Z548⟩,Z1407,Z2344,Z3613⟩,⟨Z784,Z1540,Z2693,Z3873⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3979 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1070,Z1955,Z2998⟩,⟨⟨Z353,Z4057,Z353,Z353⟩,Z1277,Z2203,Z3339⟩,⟨⟨Z613,Z4150,Z613,Z613⟩,Z1438,Z2450,Z3680⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1655 u95 95) u128 128),(R (R Z2752 u119 119) u125 125),(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z184,(R Z4000 u112 112),Z184,Z184⟩,(R u82 Z1119 82),Z2053,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z434 65),Z4075,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1329 82),Z2233,Z3456⟩,⟨⟨(R u109 Z653 109),Z4166,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1490,(R u98 (R u82 Z2577 82) 98),Z3764⟩,⟨(R u82 Z906 82),Z1754,Z2805,Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4019,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 Z1214 88),Z2106,(R Z3119 u128 128)⟩,⟨⟨(R Z509 u66 66),(R Z4107 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1381,(R u109 Z2307 109),Z3521⟩,⟨Z720,Z1514,(R Z2641 u119 119),Z3833⟩,⟨Z953,(R u34 Z1814 34),(R (R Z2885 u24 24) u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3965 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u34 Z1918 34),(R Z2963 u125 125)⟩,⟨⟨Z315,Z4043,Z315,Z315⟩,Z1254,(R u98 Z2161 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R Z564 u79 79),(R Z4137 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1423,(R Z2351 u45 45),Z3617⟩,⟨Z790,Z1546,Z2700,Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3983,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R u55 Z1977 55),Z3007⟩,⟨⟨(R u88 Z391 88),Z4061,(R u88 Z391 88),(R u88 Z391 88)⟩,Z1285,Z2217,Z3384⟩,⟨⟨Z617,Z4154,Z617,Z617⟩,Z1442,(R (R Z2460 u47 47) u64 64),Z3716⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1719 34),Z2768,Z3911⟩⟩,⟨⟨⟨Z194,Z4006,Z194,Z194⟩,(R u55 Z1142 55),(R (R Z2062 u103 103) u112 112),Z3068⟩,⟨⟨(R u65 Z446 65),(R Z4079 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1337,Z2252,Z3464⟩,⟨(R Z665 u79 79),(R (R Z1497 u95 95) u125 125),Z2594,Z3794⟩,⟨(R u82 Z912 82),Z1780,(R u63 (R u55 Z2815 55) 63),Z3929⟩⟩,⟨⟨⟨Z261,(R Z4025 u112 112),Z261,Z261⟩,(R u88 Z1218 88),(R u34 Z2119 34),(R Z3123 u128 128)⟩,⟨⟨Z518,(R Z4111 u103 103),Z518,Z518⟩,(R Z1390 u95 95),(R u109 Z2315 109),Z3543⟩,⟨Z735,Z1520,(R Z2645 u119 119),Z3841⟩,⟨Z963,(R u98 Z1829 98),Z2912,Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3970 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1053,(R u98 Z1936 98),Z2971⟩,⟨⟨Z323,Z4047,Z323,Z323⟩,Z1262,Z2174,Z3321⟩,⟨⟨Z590,Z4141,Z590,Z590⟩,Z1427,(R u109 Z2363 109),Z3632⟩,⟨Z795,Z1606,Z2733,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3987,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1094 18),Z2016,Z3016⟩,⟨⟨(R u1 Z408 1),Z4065,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1297 18),Z2222,Z3417⟩,⟨⟨Z621,Z4158,Z621,Z621⟩,Z1464,Z2525,Z3724⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),Z2782,Z3915⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4011,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 Z1156 88),(R Z2086 u45 45),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4091,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1364 u31 31) u59 59),Z2259,Z3489⟩,⟨Z681,Z1502,Z2604,Z3813⟩,⟨Z934,(R (R Z1795 u97 97) u103 103),(R u63 (R u55 Z2823 55) 63),Z3935⟩⟩,⟨⟨⟨Z287,Z4029,Z287,Z287⟩,(R u88 Z1225 88),(R u34 Z2131 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,Z1395,(R (R u109 Z2325 109) u125 125),Z3572⟩,⟨(R (R Z750 u31 31) u47 47),Z1530,Z2670,Z3858⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3975 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1063,(R u98 Z1943 98),Z2992⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4051,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1268,(R (R Z2196 u47 47) u59 59),Z3328⟩,⟨⟨Z603,Z4146,Z603,Z603⟩,Z1432,Z2375,Z3639⟩,⟨Z815,(R (R (R Z1631 u24 24) u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3994 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),Z2026,(R u127 Z3050 127)⟩,⟨⟨(R u1 Z421 1),Z4071,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),Z2228,Z3439⟩,⟨⟨(R Z643 u45 45),Z4162,(R Z643 u45 45),(R Z643 u45 45)⟩,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2789,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4015,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u88 Z1210 88),(R u109 Z2096 109),Z3111⟩,⟨⟨Z486,Z4099,Z486,Z486⟩,Z1370,(R Z2271 u112 112),Z3498⟩,⟨Z701,Z1509,Z2622,Z3823⟩,⟨Z949,(R u34 Z1810 34),Z2859,Z3939⟩⟩,⟨⟨⟨Z302,Z4033,Z302,Z302⟩,(R u88 Z1229 88),(R u98 Z2145 98),Z3221⟩,⟨⟨Z541,Z4120,Z541,Z541⟩,Z1401,Z2329,Z3589⟩,⟨Z780,Z1535,Z2681,Z3863⟩,⟨(R u88 (R u82 Z997 82) 88),Z1852,Z2942,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3962 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1010 82),Z1905,(R Z2959 u125 125)⟩,⟨⟨Z309,Z4039,Z309,Z309⟩,Z1235,(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z554,(R Z4134 u112 112),Z554,Z554⟩,Z1412,Z2345,Z3614⟩,⟨Z785,Z1541,Z2696,Z3874⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3980 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1071,(R u55 Z1964 55),Z3001⟩,⟨⟨(R Z377 u24 24),Z4058,(R Z377 u24 24),(R Z377 u24 24)⟩,Z1280,Z2204,Z3341⟩,⟨⟨Z614,Z4151,Z614,Z614⟩,Z1439,(R (R Z2456 u47 47) u64 64),Z3697⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R u1 Z1663 1) 34),Z2753,Z3907⟩⟩,⟨⟨⟨Z185,Z4002,Z185,Z185⟩,(R u82 Z1120 82),Z2056,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1331 82),Z2235,Z3460⟩,⟨⟨(R u109 Z654 109),Z4167,(R u109 Z654 109),(R u109 Z654 109)⟩,(R Z1494 u95 95),(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨(R u82 Z907 82),Z1763,(R u63 (R u55 Z2808 55) 63),Z3925⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4020,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 Z1215 88),(R u109 Z2109 109),(R Z3120 u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4108 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1382,(R u109 Z2309 109),Z3525⟩,⟨Z721,Z1515,(R Z2642 u119 119),Z3835⟩,⟨Z960,(R u98 Z1826 98),(R u88 Z2898 88),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3966 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1025,(R u34 Z1922 34),(R Z2964 u125 125)⟩,⟨⟨Z317,Z4044,Z317,Z317⟩,Z1256,(R u98 Z2163 98),Z3317⟩,⟨⟨Z565,(R Z4138 u112 112),Z565,Z565⟩,Z1424,(R Z2354 u45 45),Z3618⟩,⟨Z791,Z1547,(R u55 Z2701 55),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3984,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1082 18),(R Z1980 u47 47),Z3010⟩,⟨⟨(R u88 Z399 88),Z4062,(R u88 Z399 88),(R u88 Z399 88)⟩,Z1286,Z2218,Z3385⟩,⟨⟨Z618,Z4155,Z618,Z618⟩,Z1444,Z2488,Z3718⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),Z2773,Z3912⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4008,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u55 Z1145 55),Z2064,Z3071⟩,⟨⟨(R u65 Z447 65),Z4081,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1341,Z2253,Z3465⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),(R u55 Z2595 55),Z3795⟩,⟨(R u82 Z914 82),Z1782,(R u63 (R u55 Z2817 55) 63),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4026,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u88 Z1222 88),(R u34 Z2122 34),Z3177⟩,⟨⟨Z519,(R Z4112 u103 103),Z519,Z519⟩,(R Z1392 u95 95),(R u109 Z2317 109),Z3559⟩,⟨(R (R Z747 u31 31) u47 47),Z1527,(R Z2646 u119 119),Z3848⟩,⟨Z964,(R u98 Z1836 98),Z2922,(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3972 u79 79) u112 112),Z88,Z88⟩,Z1057,(R u98 Z1937 98),Z2977⟩,⟨⟨Z329,Z4048,Z329,Z329⟩,Z1264,(R (R Z2191 u47 47) u59 59),Z3323⟩,⟨⟨Z592,Z4142,Z592,Z592⟩,Z1428,(R u109 Z2364 109),Z3633⟩,⟨Z796,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2736,Z3898⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3988,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 (R u82 Z1103 82) 88),Z2019,Z3017⟩,⟨⟨(R u1 Z411 1),(R Z4067 u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1299 18),Z2223,Z3420⟩,⟨⟨Z624,Z4159,Z624,Z624⟩,(R (R Z1469 u31 31) u61 61),(R Z2537 u97 97),Z3745⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),Z2783,Z3916⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4012,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u88 Z1158 88),(R Z2089 u45 45),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,(R (R Z1366 u31 31) u59 59),Z2265,Z3491⟩,⟨Z691,Z1503,(R u55 Z2606 55),Z3816⟩,⟨Z935,Z1799,(R u63 (R u55 Z2824 55) 63),Z3936⟩⟩,⟨⟨⟨Z288,Z4030,Z288,Z288⟩,(R u88 Z1226 88),(R u34 Z2134 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,Z1398,(R (R u109 Z2326 109) u125 125),Z3575⟩,⟨Z777,Z1532,Z2678,Z3859⟩,⟨(R u18 Z974 18),(R u98 Z1840 98),(R (R Z2938 u59 59) u61 61),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3976 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1064,(R u98 Z1948 98),Z2994⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4053 u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1271,Z2197,Z3333⟩,⟨⟨Z604,Z4147,Z604,Z604⟩,Z1433,(R Z2381 u112 112),Z3641⟩,⟨Z817,(R u88 Z1643 88),(R Z2749 u119 119),Z3902⟩⟩,⟨⟨⟨Z146,Z3995,Z146,Z146⟩,(R u88 (R u82 Z1113 82) 88),Z2028,(R u127 Z3051 127)⟩,⟨⟨(R u1 Z423 1),Z4072,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1322 82),Z2229,Z3445⟩,⟨⟨Z650,Z4163,Z650,Z650⟩,Z1478,(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨(R u82 Z901 82),Z1746,Z2793,Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4016,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 Z1211 88),(R u109 Z2097 109),Z3113⟩,⟨⟨Z497,(R Z4103 u103 103),Z497,Z497⟩,Z1371,(R u109 Z2303 109),Z3500⟩,⟨Z713,Z1510,Z2623,Z3824⟩,⟨Z950,(R u34 Z1811 34),(R u55 Z2860 55),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z304,Z4034,Z304,Z304⟩,(R u88 Z1231 88),(R u98 Z2148 98),Z3222⟩,⟨⟨Z542,Z4121,Z542,Z542⟩,Z1402,Z2341,Z3591⟩,⟨Z781,Z1536,Z2682,Z3864⟩,⟨(R u82 Z998 82),(R u109 Z1886 109),Z2947,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3963 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),(R u34 Z1916 34),(R Z2960 u125 125)⟩,⟨⟨Z310,(R Z4041 u112 112),Z310,Z310⟩,Z1248,(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z558,(R Z4135 u112 112),Z558,Z558⟩,Z1413,Z2348,Z3615⟩,⟨Z786,Z1542,Z2697,Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3981,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1072,Z1965,Z3003⟩,⟨⟨(R Z378 u24 24),Z4059,(R Z378 u24 24),(R Z378 u24 24)⟩,Z1282,Z2205,Z3372⟩,⟨⟨Z615,Z4152,Z615,Z615⟩,Z1440,(R (R Z2458 u47 47) u64 64),Z3703⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 (R u1 Z1668 1) 34),Z2755,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z187,Z4004,Z187,Z187⟩,(R u82 Z1121 82),(R (R Z2059 u103 103) u112 112),(R u127 Z3062 127)⟩,⟨⟨(R u65 Z440 65),Z4077,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1332 82),Z2240,Z3462⟩,⟨(R u109 Z663 109),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨(R u82 Z909 82),Z1764,(R u63 (R u55 Z2811 55) 63),Z3926⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4022 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1216 88),(R Z2114 u97 97),Z3121⟩,⟨⟨Z512,(R Z4109 u103 103),Z512,Z512⟩,(R Z1388 u95 95),(R u109 Z2311 109),Z3536⟩,⟨Z722,Z1516,(R Z2643 u119 119),Z3837⟩,⟨Z961,(R u98 Z1827 98),(R u88 Z2901 88),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3967 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1046,(R u34 Z1923 34),Z2965⟩,⟨⟨Z318,Z4045,Z318,Z318⟩,Z1259,Z2166,Z3318⟩,⟨⟨Z587,(R Z4139 u112 112),Z587,Z587⟩,Z1425,(R u109 Z2361 109),Z3619⟩,⟨Z792,Z1548,(R u55 Z2713 55),Z3895⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3985,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),Z2011,Z3013⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,Z1288,Z2219,Z3395⟩,⟨⟨Z619,Z4156,Z619,Z619⟩,Z1446,Z2499,Z3719⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),Z2776,Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4009,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u55 Z1148 55),Z2067,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4085 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1344,Z2257,Z3467⟩,⟨Z678,Z1500,(R u55 Z2600 55),Z3799⟩,⟨(R u82 (R Z916 u66 66) 82),Z1792,(R u63 (R u55 Z2820 55) 63),Z3933⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4027,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u88 Z1223 88),(R u34 Z2125 34),Z3196⟩,⟨⟨Z522,(R Z4113 u103 103),Z522,Z522⟩,(R Z1393 u95 95),(R u109 Z2320 109),Z3560⟩,⟨(R (R Z748 u31 31) u47 47),Z1528,Z2647,Z3849⟩,⟨Z965,(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3973 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1058,(R u98 Z1938 98),Z2978⟩,⟨⟨Z332,Z4049,Z332,Z332⟩,Z1265,(R (R Z2193 u47 47) u59 59),Z3325⟩,⟨⟨Z597,Z4144,Z597,Z597⟩,Z1429,(R u109 Z2365 109),Z3635⟩,⟨Z797,(R (R Z1629 u31 31) u64 64),Z2745,Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),Z2020,(R u127 Z3045 127)⟩,⟨⟨(R u1 Z417 1),Z4068,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1308 18),Z2224,Z3434⟩,⟨⟨Z630,Z4160,Z630,Z630⟩,(R (R Z1470 u31 31) u61 61),(R Z2538 u97 97),Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1740 98),Z2787,Z3917⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4013,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 Z1161 88),(R u109 Z2091 109),Z3100⟩,⟨⟨(R Z483 u2 2),Z4095,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1367 u31 31) u59 59),Z2269,Z3495⟩,⟨Z694,Z1504,(R u55 Z2607 55),Z3817⟩,⟨Z940,(R u34 Z1800 34),(R u63 (R u55 Z2826 55) 63),Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4031,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u88 Z1227 88),(R u34 Z2135 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z530,Z4118,Z530,Z530⟩,Z1399,(R (R u109 Z2327 109) u125 125),Z3578⟩,⟨Z778,Z1533,Z2679,Z3860⟩,⟨(R u18 Z984 18),(R u98 Z1841 98),Z2940,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3977 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,(R u98 Z1949 98),Z2995⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4054,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1273,Z2198,Z3335⟩,⟨⟨Z610,Z4148,Z610,Z610⟩,Z1436,(R u127 (R u109 Z2420 109) 127),Z3642⟩,⟨Z820,(R u88 Z1646 88),(R (R Z2750 u119 119) u125 125),Z3903⟩⟩,⟨⟨⟨Z172,Z3996,Z172,Z172⟩,(R u88 (R u82 Z1114 82) 88),Z2029,(R u127 Z3055 127)⟩,⟨⟨(R u1 Z424 1),Z4073,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),Z2230,Z3449⟩,⟨⟨(R u109 Z651 109),Z4164,(R u109 Z651 109),(R u109 Z651 109)⟩,Z1479,(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R u82 Z902 82),Z1751,Z2794,Z3922⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4017,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 Z1212 88),(R u109 Z2102 109),Z3117⟩,⟨⟨Z498,(R (R Z4105 u103 103) u112 112),Z498,Z498⟩,Z1375,(R u109 Z2304 109),Z3505⟩,⟨Z718,Z1512,Z2624,Z3829⟩,⟨Z951,(R u34 Z1812 34),(R u55 Z2862 55),Z3941⟩⟩,⟨⟨⟨Z305,Z4035,Z305,Z305⟩,(R u88 Z1232 88),(R u98 Z2151 98),Z3223⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,Z1403,Z2342,Z3595⟩,⟨Z782,Z1538,Z2690,Z3866⟩,⟨(R u82 Z1000 82),Z1888,Z2948,Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
