import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2575639 : Store4 := (node (node (node (node (node (lf 155655) (lf 11953940565911115726914) (lf 3227973) (lf 155655)) (node (lf 5570453523) (lf 7852433429) (lf 1876112) (lf 5570453523)) (node (lf 720663361889681550) (lf 1013430876934635680) (lf 15704809578) (lf 720663361889681550)) (node (lf 15906349229) (lf 1693419988130267192) (lf 136353267253326) (lf 15906349229))) (node (node (lf 11208302727) (lf 14027399367) (lf 3318163) (lf 11208302727)) (node (lf 47832447049751) (lf 66526963769431) (lf 136349643374616) (lf 47832447049751)) (node (lf 88521357631641) (lf 1612345848116297798) (lf 16644423800) (lf 88521357631641)) (node (lf 7852171315) (lf 139104127525053) (lf 16912449626) (lf 7852171315))) (node (node (lf 13624369291) (lf 14832771277) (lf 3285391) (lf 13624369291)) (node (lf 1269787) (lf 136904298930377) (lf 10940039198) (lf 1269787)) (node (lf 1466531) (lf 1941613) (lf 12482797626) (lf 1466531)) (node (lf 1531963) (lf 3424537) (lf 136355146301546) (lf 1531963))) (node (node (lf 96217938911371) (lf 6510223433) (lf 3187075) (lf 96217938911371)) (node (lf 1286173) (lf 53332555816989) (lf 138549069316126) (lf 1286173)) (node (lf 8486322024707295297670) (lf 2007157) (lf 737347) (lf 8486322024707295297670)) (node (lf 139100906021037) (lf 3277107) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 1335431) (lf 1745101) (lf 3359055) (lf 1335431)) (node (lf 14161207443) (lf 16443449557) (lf 85772107743256) (lf 14161207443)) (node (lf 87421510402190) (lf 1859683) (lf 12483674170) (lf 87421510402190)) (node (lf 11745411214) (lf 1024115) (lf 15369683030) (lf 11745411214))) (node (node (lf 11208417415) (lf 50033081294923) (lf 3490145) (lf 11208417415)) (node (lf 100615985504407) (lf 66526963769429) (lf 11678220316) (lf 100615985504407)) (node (lf 123705863954585) (lf 8121032807) (lf 13087719478) (lf 123705863954585)) (node (lf 16443220149) (lf 139104060407996) (lf 136354475212896) (lf 16443220149))) (node (node (lf 918828892453707914) (lf 1504246261309063182) (lf 3482023) (lf 918828892453707914)) (node (lf 50029859676187) (lf 9150562459341049888920) (lf 10603749406) (lf 50029859676187)) (node (lf 1417385) (lf 1067481769849749676) (lf 12482986042) (lf 1417385)) (node (lf 103916399648939) (lf 3440927) (lf 138555109113976) (lf 103916399648939))) (node (node (lf 113811198697607) (lf 123709085556881) (lf 10201727000) (lf 113811198697607)) (node (lf 8117288054694580748428) (lf 139103322218701) (lf 12215148598) (lf 8117288054694580748428)) (node (lf 1044936279962468488) (lf 9150688575524852891828) (lf 1876163) (lf 1044936279962468488)) (node (lf 1135011022027194524) (lf 3424567) (lf 1135011022027194524) (lf 1135011022027194524)))) (node (node (node (lf 1597579) (lf 56630687948871) (lf 3342675) (lf 1597579)) (node (lf 46731190542357) (lf 1761367) (lf 100065759117336) (lf 46731190542357)) (node (lf 53328528793629) (lf 827491) (lf 14362722390) (lf 53328528793629)) (node (lf 102816619602099) (lf 942187) (lf 136353804124246) (lf 102816619602099))) (node (node (lf 92918464454791) (lf 129206509461643) (lf 3309923) (lf 92918464454791)) (node (lf 7896026202252887867526) (lf 136903762043093) (lf 117658213859356) (lf 7896026202252887867526)) (node (lf 123705863938193) (lf 1925227) (lf 123157516910646) (lf 123705863938193)) (node (lf 1396146674501730326) (lf 3285391) (lf 16241279077) (lf 1396146674501730326))) (node (node (lf 96216999387275) (lf 114363102478478) (lf 3342709) (lf 96216999387275)) (node (lf 87421711769739) (lf 6241869851) (lf 10603937822) (lf 87421711769739)) (node (lf 1368103) (lf 7852679251) (lf 126456320278586) (lf 1368103)) (node (lf 103366643826842) (lf 3178789) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 720655664502898824) (lf 1728595) (lf 1425552) (lf 720655664502898824)) (node (lf 1302559) (lf 139103053652125) (lf 1597603) (lf 1302559)) (node (lf 129205167038635) (lf 1990887) (lf 16241279043) (lf 129205167038635)) (node (lf 614467) (lf 3350935) (lf 614467) (lf 614467)))) (node (node (node (lf 1543626759) (lf 8486466154191170060422) (lf 3490135) (lf 1543626759)) (node (lf 30238650343447) (lf 1540279456911376406) (lf 10201284632) (lf 30238650343447)) (node (lf 2214830105) (lf 1876195) (lf 1876142) (lf 2214830105)) (node (lf 133603213598867) (lf 876603) (lf 15435874394) (lf 133603213598867))) (node (node (lf 10403045515) (lf 7315628109) (lf 3457383) (lf 10403045515)) (node (lf 101715631349909) (lf 136903762043081) (lf 128653330300956) (lf 101715631349909)) (node (lf 417827) (lf 129758144512202) (lf 128655075131446) (lf 417827)) (node (lf 3825655833) (lf 3482023) (lf 133056342933606) (lf 3825655833))) (node (node (lf 113809185431687) (lf 5436465229) (lf 3449251) (lf 113809185431687)) (node (lf 102815008776339) (lf 1810525) (lf 126454441230366) (lf 102815008776339)) (node (lf 96218610196615) (lf 16443662515) (lf 138550948364346) (lf 96218610196615)) (node (lf 4094124061) (lf 3326245) (lf 4094124061) (lf 4094124061))) (node (node (lf 3422724115) (lf 133604958691475) (lf 1597584) (lf 3422724115)) (node (lf 1288046537603203086) (lf 1585320401323098144) (lf 1335386) (lf 1288046537603203086)) (node (lf 129205167022219) (lf 1892535) (lf 13825163342) (lf 129205167022219)) (node (lf 1663171) (lf 3506497) (lf 1663171) (lf 1663171))))) (node (node (node (node (lf 9518817198302440800262) (lf 1679555) (lf 3293509) (lf 9518817198302440800262)) (node (lf 10403094675) (lf 14564368595) (lf 15704653930) (lf 10403094675)) (node (lf 87971601793174) (lf 123709823844512) (lf 16241680498) (lf 87971601793174)) (node (lf 96218677297294) (lf 1693419988130136120) (lf 14362034262) (lf 96218677297294))) (node (node (lf 10134610055) (lf 14564270279) (lf 3375457) (lf 10134610055)) (node (lf 87421443301523) (lf 53332287348761) (lf 138548666662936) (lf 87421443301523)) (node (lf 88521357631633) (lf 1612345848116297766) (lf 16912859260) (lf 88521357631633)) (node (lf 7852204085) (lf 139104597410012) (lf 126458870415456) (lf 7852204085))) (node (node (lf 13624500363) (lf 15906513101) (lf 3375473) (lf 13624500363)) (node (lf 17044376608787) (lf 123709622395033) (lf 11678236702) (lf 17044376608787)) (node (lf 1859747) (lf 13429788191944845590604) (lf 13087752250) (lf 1859747)) (node (lf 4094124083) (lf 3522841) (lf 138554169589866) (lf 4094124083))) (node (node (lf 113811198697611) (lf 123709085573325) (lf 3219847) (lf 113811198697611)) (node (lf 121506840682651) (lf 51133398229021) (lf 1425443) (lf 121506840682651)) (node (lf 12416524455) (lf 68727597867093) (lf 1597530) (lf 12416524455)) (node (lf 139100906021021) (lf 3309875) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1597575) (lf 1876173) (lf 3440975) (lf 1597575)) (node (lf 12013756563) (lf 14564368533) (lf 86871619387416) (lf 12013756563)) (node (lf 1318945) (lf 106994141370980030466244642) (lf 1425475) (lf 1318945)) (node (lf 96218677297294) (lf 1024107) (lf 126458199326806) (lf 96218677297294))) (node (node (lf 13355901063) (lf 58829979639883) (lf 3514795) (lf 13355901063)) (node (lf 100615985488019) (lf 66526963769417) (lf 100066027552796) (lf 100615985488019)) (node (lf 123705863954577) (lf 7047274569) (lf 113261912113206) (lf 123705863954577)) (node (lf 1499191) (lf 1139544861982818492) (lf 138553498501216) (lf 1499191))) (node (node (lf 1171471) (lf 1504246261309030414) (lf 3506545) (lf 1171471)) (node (lf 50031738724379) (lf 6241869907) (lf 13087522846) (lf 50031738724379)) (node (lf 1482921) (lf 1135037413527748780) (lf 123157785346106) (lf 1482921)) (node (lf 103916399648923) (lf 3473695) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 113811198828687) (lf 123709085524113) (lf 10470162460) (lf 113811198828687)) (node (lf 8117414157133615939732) (lf 123709890863261) (lf 12482723875) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 2040051) (lf 15435874371) (lf 102816082665643)) (node (lf 175925887434784) (lf 3506487) (lf 175925887434784) (lf 175925887434784)))) (node (node (node (lf 1335443) (lf 98530627489893313900199942) (lf 3359063) (lf 1335443)) (node (lf 86321931657363) (lf 48934106488855) (lf 102264782405656) (lf 86321931657363)) (node (lf 2214846489) (lf 860261) (lf 1425498) (lf 2214846489)) (node (lf 133603213615283) (lf 942171) (lf 15033172058) (lf 133603213615283))) (node (node (lf 92919001391241) (lf 927853687049044106) (lf 3342691) (lf 92919001391241)) (node (lf 1253401) (lf 119311441764505) (lf 10469720092) (lf 1253401)) (node (lf 123705863905425) (lf 130307900334283) (lf 12214640694) (lf 123705863905425)) (node (lf 12282388631) (lf 3293443) (lf 16242221170) (lf 12282388631))) (node (node (lf 113809185431691) (lf 114363102445710) (lf 3252619) (lf 113809185431691)) (node (lf 102815008792731) (lf 6107586635) (lf 123155906297886) (lf 102815008792731)) (node (lf 1324087979878400006) (lf 7852679219) (lf 128655343566906) (lf 1324087979878400006)) (node (lf 103366643761306) (lf 3195173) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 7674566190327676371080) (lf 50033618231379) (lf 12214992950) (lf 7674566190327676371080)) (node (lf 1288047087694594070) (lf 1843297) (lf 14362001443) (lf 1288047087694594070)) (node (lf 102816082649227) (lf 1990871) (lf 16241942642) (lf 102816082649227)) (node (lf 680003) (lf 3375425) (lf 680003) (lf 680003)))) (node (node (node (lf 2617368583) (lf 1646665) (lf 3539287) (lf 2617368583)) (node (lf 47830836387863) (lf 1540278906820018198) (lf 123155503644696) (lf 47830836387863)) (node (lf 53328528777241) (lf 1941733) (lf 15436464230) (lf 53328528777241)) (node (lf 6863008549520194945170) (lf 745531) (lf 15704342618) (lf 6863008549520194945170))) (node (node (lf 11476787339) (lf 14027432139) (lf 3506535) (lf 11476787339)) (node (lf 6789122479188201341064) (lf 119311441666201) (lf 133051376877596) (lf 6789122479188201341064)) (node (lf 811043) (lf 129758144512170) (lf 133053121708086) (lf 811043)) (node (lf 8120639543) (lf 3514795) (lf 136354877866086) (lf 8120639543))) (node (node (lf 96217938927759) (lf 5436465225) (lf 3473785) (lf 96217938927759)) (node (lf 102815008776331) (lf 53332555817045) (lf 128653464518686) (lf 102815008776331)) (node (lf 127005338443943) (lf 16309313747) (lf 13825065027) (lf 127005338443943)) (node (lf 4094074909) (lf 3211559) (lf 4094074909) (lf 4094074909))) (node (node (lf 3422740499) (lf 1744981) (lf 14362476630) (lf 3422740499)) (node (lf 88521357615247) (lf 1585320401323032608) (lf 15033720928) (lf 88521357615247)) (node (lf 6862972516324592599178) (lf 1761463) (lf 123159127523406) (lf 6862972516324592599178)) (node (lf 1728707) (lf 3522881) (lf 1728707) (lf 1728707))))) (node (node (node (node (lf 1138823) (lf 1679561) (lf 3162439) (lf 1138823)) (node (lf 10403111059) (lf 14832804051) (lf 16241524850) (lf 10403111059)) (node (lf 87971601793166) (lf 123709823778976) (lf 16644333688) (lf 87971601793166)) (node (lf 11745444006) (lf 1693419987324829752) (lf 123159664394326) (lf 11745444006))) (node (node (lf 11208351879) (lf 14564335817) (lf 3440993) (lf 11208351879)) (node (lf 100615582834835) (lf 66526426882121) (lf 86871887822876) (lf 100615582834835)) (node (lf 123705863954589) (lf 1612345848116068390) (lf 102266795671606) (lf 123705863954589)) (node (lf 12685058227) (lf 139104597409980) (lf 128657893703776) (lf 12685058227))) (node (node (lf 86321394720907) (lf 15906611405) (lf 3441009) (lf 86321394720907)) (node (lf 17044376608779) (lf 136904298930329) (lf 100066161770526) (lf 17044376608779)) (node (lf 160535408967714) (lf 139104127639757) (lf 113262180548666) (lf 160535408967714)) (node (lf 4094124059) (lf 3359007) (lf 136355683172466) (lf 4094124059))) (node (node (lf 96217938911367) (lf 123709085573321) (lf 3416479) (lf 96217938911367)) (node (lf 121506572230805) (lf 139103322218709) (lf 1425571) (lf 121506572230805)) (node (lf 11342766217) (lf 112434676543674628493180980) (lf 15033172035) (lf 11342766217)) (node (lf 139100905971869) (lf 3326259) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1204363) (lf 1026937276964864194) (lf 3457359) (lf 1204363)) (node (lf 14161240211) (lf 16443482325) (lf 10939990040) (lf 14161240211)) (node (lf 18144022470681) (lf 8634112179769926238370) (lf 1597614) (lf 18144022470681)) (node (lf 1466419) (lf 1024091) (lf 128657222615126) (lf 1466419))) (node (node (lf 13356032135) (lf 50033081278475) (lf 3539297) (lf 13356032135)) (node (lf 118208171532435) (lf 66526963769369) (lf 102265050841116) (lf 118208171532435)) (node (lf 88521223381137) (lf 66527500755017) (lf 117659958689846) (lf 88521223381137)) (node (lf 1396146674501828646) (lf 1139544861982818492) (lf 15704342629) (lf 1396146674501828646))) (node (node (lf 43432789794823) (lf 1504245711217672206) (lf 3178869) (lf 43432789794823)) (node (lf 50031738740763) (lf 51133398278171) (lf 113260301500446) (lf 50031738740763)) (node (lf 1482925) (lf 202317388120144) (lf 12483076154) (lf 1482925)) (node (lf 102816351084699) (lf 3490079) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 7600770206283894702214) (lf 941365585509941392) (lf 10604380190) (lf 7600770206283894702214)) (node (lf 8117414157133615939724) (lf 139103322218653) (lf 12483584058) (lf 8117414157133615939724)) (node (lf 129204361732267) (lf 2040039) (lf 15704342595) (lf 129204361732267)) (node (lf 1597507) (lf 3522871) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1597587) (lf 98531217785703672605851654) (lf 3424599) (lf 1597587)) (node (lf 99516339658901) (lf 1540279456911474758) (lf 13087473688) (lf 99516339658901)) (node (lf 53328528793625) (lf 893029) (lf 15033811040) (lf 53328528793625)) (node (lf 102816619585683) (lf 942139) (lf 827482) (lf 102816619585683))) (node (node (lf 110511187435657) (lf 1053954476615417994) (lf 3359079) (lf 110511187435657)) (node (lf 84628054252200188107210772) (lf 123709622509769) (lf 123155772080156) (lf 84628054252200188107210772)) (node (lf 725166411895472272) (lf 130307900334251) (lf 15369420854) (lf 725166411895472272)) (node (lf 828762948696850582) (lf 3350935) (lf 16644874360) (lf 828762948696850582))) (node (node (lf 87420906365063) (lf 113813011087502) (lf 3375481) (lf 87420906365063)) (node (lf 102814874558611) (lf 6107586587) (lf 10604027934) (lf 102814874558611)) (node (lf 1324114368157466630) (lf 16443662563) (lf 133053390143546) (lf 1324114368157466630)) (node (lf 102816283967642) (lf 3260709) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 936828446616682632) (lf 50033618214931) (lf 12483428410) (lf 936828446616682632)) (node (lf 1288047087694594062) (lf 53332555800609) (lf 14362632278) (lf 1288047087694594062)) (node (lf 129205167055019) (lf 1990839) (lf 16643981379) (lf 129205167055019)) (node (lf 811075) (lf 3440961) (lf 811075) (lf 811075)))) (node (node (node (lf 2617434119) (lf 5436416071) (lf 3391835) (lf 2617434119)) (node (lf 47830433718279) (lf 1777753) (lf 128653061865496) (lf 47830433718279)) (node (lf 6509830173) (lf 2007269) (lf 15704899690) (lf 6509830173)) (node (lf 8929043885775664726162) (lf 2072701) (lf 16241279066) (lf 8929043885775664726162))) (node (node (lf 13624270987) (lf 14832738507) (lf 3244397) (lf 13624270987)) (node (lf 7969714099905612644488) (lf 123709622493337) (lf 136349911810076) (lf 7969714099905612644488)) (node (lf 1368227) (lf 129758144315562) (lf 136351656640566) (lf 1368227)) (node (lf 66524279136281) (lf 3547567) (lf 138553901154406) (lf 66524279136281))) (node (node (lf 113810124972175) (lf 6510223439) (lf 3506553) (lf 113810124972175)) (node (lf 711654513434574986) (lf 53332555817037) (lf 133051511095326) (lf 711654513434574986)) (node (lf 127005338427527) (lf 16309313715) (lf 14362001475) (lf 127005338427527)) (node (lf 11658900734477227950108) (lf 3326247) (lf 11658900734477227950108) (lf 11658900734477227950108))) (node (node (lf 5570224147) (lf 7852433491) (lf 1179738) (lf 5570224147)) (node (lf 87421577519247) (lf 1585320401054597152) (lf 15435874339) (lf 87421577519247)) (node (lf 8633859947400709554314) (lf 1117025763931635894) (lf 128656685744206) (lf 8633859947400709554314)) (node (lf 1859779) (lf 3547567) (lf 1859779) (lf 1859779))))) (node (node (node (node (lf 1204359) (lf 1745097) (lf 3293511) (lf 1204359)) (node (lf 12013723795) (lf 14832836821) (lf 16644178040) (lf 12013723795)) (node (lf 87971601760398) (lf 123709555343520) (lf 12215238710) (lf 87971601760398)) (node (lf 11745443982) (lf 1121530463204868280) (lf 14362124374) (lf 11745443982))) (node (node (lf 13355835527) (lf 1663051) (lf 3473761) (lf 13355835527)) (node (lf 87421443301511) (lf 66526426882073) (lf 10940022812) (lf 87421443301511)) (node (lf 88521357598865) (lf 1612345298024710182) (lf 12214362166) (lf 88521357598865)) (node (lf 16443154611) (lf 139104597278908) (lf 133055940280416) (lf 16443154611))) (node (node (lf 95118293082253) (lf 1504246261309063238) (lf 3457393) (lf 95118293082253)) (node (lf 32437673631771) (lf 136903761928345) (lf 102265185058846) (lf 32437673631771)) (node (lf 1384611) (lf 139104127639725) (lf 117660227125306) (lf 1384611)) (node (lf 3959840795) (lf 3408159) (lf 138554706460786) (lf 3959840795))) (node (node (lf 113810124955783) (lf 123709085573265) (lf 3383707) (lf 113810124955783)) (node (lf 121506572230797) (lf 123709890928797) (lf 12214255651) (lf 121506572230797)) (node (lf 15637749927) (lf 139104664576213) (lf 15033983072) (lf 15637749927)) (node (lf 139100905906333) (lf 3359031) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 1335435) (lf 1630279) (lf 3490127) (lf 1335435)) (node (lf 15944596496403) (lf 9003002018649834406036) (lf 11678187544) (lf 15944596496403)) (node (lf 2214846493) (lf 8929260084949279064226) (lf 13825851470) (lf 2214846493)) (node (lf 92487031319405306755432466) (lf 1024059) (lf 133055269191766) (lf 92487031319405306755432466))) (node (node (lf 84122371432583) (lf 129206509478091) (lf 3162467) (lf 84122371432583)) (node (lf 118208171532423) (lf 123709622509781) (lf 13087506460) (lf 118208171532423)) (node (lf 123705863938201) (lf 1117020816129425608) (lf 12214550582) (lf 123705863938201)) (node (lf 1396146674501828630) (lf 3162371) (lf 15705350250) (lf 1396146674501828630))) (node (node (lf 87420906365067) (lf 114363102478534) (lf 3309941) (lf 87420906365067)) (node (lf 87421711769747) (lf 6241869899) (lf 117658348077086) (lf 87421711769747)) (node (lf 1026919682631073954) (lf 1990771) (lf 15369453626) (lf 1026919682631073954)) (node (lf 103366643826858) (lf 3522847) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 114908697059469) (lf 1008921229187940496) (lf 1335440) (lf 114908697059469)) (node (lf 8117414157133615890572) (lf 139103053717661) (lf 1335363) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 2039991) (lf 15705071722) (lf 102815948431499)) (node (lf 581699) (lf 3277117) (lf 581699) (lf 581699)))) (node (node (node (lf 873787397950750854) (lf 127007486173319) (lf 3473751) (lf 873787397950750854)) (node (lf 1237015) (lf 1540279456911474710) (lf 117657945423896) (lf 1237015)) (node (lf 6509830175) (lf 958565) (lf 1425509) (lf 6509830175)) (node (lf 133603213631667) (lf 876635) (lf 1876058) (lf 133603213631667))) (node (node (lf 1812062219) (lf 1679437) (lf 3424615) (lf 1812062219)) (node (lf 88520954912905) (lf 136904298930391) (lf 15369207836) (lf 88520954912905)) (node (lf 319523) (lf 130307900137643) (lf 126456051843126) (lf 319523)) (node (lf 66524279136309) (lf 3449251) (lf 128658296356966) (lf 66524279136309))) (node (node (lf 96216999387271) (lf 1712209) (lf 3424633) (lf 96216999387271)) (node (lf 102814874558603) (lf 12765561280206010400794) (lf 15369224222) (lf 102814874558603)) (node (lf 100617059377319) (lf 16443662547) (lf 136351925076026) (lf 100617059377319)) (node (lf 1548349) (lf 3309861) (lf 1548349) (lf 1548349))) (node (node (lf 936836693155233928) (lf 102158438020455122562727954) (lf 1179715) (lf 936836693155233928)) (node (lf 1288047087694561294) (lf 1585320401323098192) (lf 737315) (lf 1288047087694561294)) (node (lf 129204361715851) (lf 1892567) (lf 16644595832) (lf 129204361715851)) (node (lf 1630403) (lf 3473729) (lf 1630403) (lf 1630403)))) (node (node (node (lf 4765048839) (lf 5973352521) (lf 3539291) (lf 4765048839)) (node (lf 47832447000599) (lf 66526426882133) (lf 133051108442136) (lf 47832447000599)) (node (lf 6509830169) (lf 57731273252903) (lf 16241770610) (lf 6509830169)) (node (lf 4094074931) (lf 139104664527037) (lf 16643981402) (lf 4094074931))) (node (node (lf 11476885643) (lf 15906480331) (lf 3342701) (lf 11476885643)) (node (lf 7969822186296669536392) (lf 136903762026649) (lf 138548935098396) (lf 7969822186296669536392)) (node (lf 1400995) (lf 129207784521898) (lf 138550679928886) (lf 1400995)) (node (lf 8120639513) (lf 3383707) (lf 133056611369066) (lf 8120639513))) (node (node (lf 113811198713999) (lf 6510223437) (lf 3539321) (lf 113811198713999)) (node (lf 837755303000948874) (lf 68725987057755) (lf 136350046027806) (lf 837755303000948874)) (node (lf 8486322021408760414342) (lf 1099011914909499570) (lf 14362894422) (lf 8486322021408760414342)) (node (lf 139100906021045) (lf 3162419) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 3422773267) (lf 7852466261) (lf 15033565280) (lf 3422773267)) (node (lf 720663361889681550) (lf 123709823844560) (lf 15704342563) (lf 720663361889681550)) (node (lf 15906218155) (lf 1693419988130267224) (lf 133054732320846) (lf 15906218155)) (node (lf 696397) (lf 3178821) (lf 696397) (lf 696397))))))
set_option maxRecDepth 65536 in
private def p2575639 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91a18ac3150685 0x89410645cb84ba 0x95411082508b9b 0x174623384348b9f) (w 0xfcc1e2c4670789 0x16a22eac0f30ba7 0xfea2ebc5a30652 0x3040e843fb877a)) (q (w 0x176e22c84568bb3 0x116422245dd87ea 0x8322f0c4570bbf 0x16423842bb8576) (w 0x116421245e380d2 0x179e17e85e588ae 0x108a2f4c32906fd 0xe6c2ab45eb878a))) (q (q (w 0xe6c26345ed8b3e 0x174422a45ef89a2 0x16641cd85508be3 0x10e61dc84388be7) (w 0x110a2fac23b0b99 0xef41e745f788ce 0x1004229843c877b 0x62a1a1c2010686)) (q (w 0xe6c2a5440182ea 0x130c0ba84c6887b 0x131e1cd859288a7 0xe661cb83990a91) (w 0x11fa2fcc0cd01e9 0x66400b45fb822e 0x4ac08345fd8282 0xf7e23083de8bff)))) (q (q (q (w 0x17de1a685f70869 0x18060c3803d0679 0x45608a809901ed 0x5a301c06b0209) (w 0x18427ac55f09ea 0x181e21584288c0b 0x1124206460987f2 0x103e215840e881b)) (q (w 0xbea1dbc3b707d1 0xe342ac43e98bd6 0x13e400b460b8a92 0x35406b84f98ac6) (w 0x159c00b460d8a92 0x13b400b44fb89f6 0x99410644ed8a86 0xc0c18382e905ca))) (q (q (w 0xba413183048acf 0x159c16182bd041a 0xba4172820c8acf 0xace15982ba85d3) (w 0xf9a131c2630419 0x17741c142bb88ce 0x184615d83f28c1f 0xf340d883bb07d5)) (q (w 0xf3622c84148777 0x184e14c83eb8792 0x115430ac4670825 0x18661db83c88c2f) (w 0x13a629484e9002d 0x186e29681bb0b21 0x14c429682a10a79 0x187e30a84228c3b))))) (q (q (q (q (w 0x188629881bb0b51 0xf540c783b107c1 0x188e1ff82008763 0xed60a283b507b1) (w 0x40a1ecc0610209 0x189e06c86258146 0x18a60e8803f039d 0x18ae06d80d909f1)) (q (w 0x422316c1750309 0x5a317c0db00c2 0xcf2318c0db01b2 0x1ac084463382ea) (w 0x18de23384088c6b 0x119420e46398846 0x119620683ca883b 0x166a31dc1f70431))) (q (q (w 0xe661cc85530736 0x154e272850d002d 0x18c31ec173030d 0xee61dc84468c7f) (w 0x190628882a10a41 0x17861a685e10709 0xe1210bc21704a5 0x11841d7464388aa)) (q (w 0x51400183d1075f 0x14b41ba858e8c8b 0xdec1b9853a8c8f 0x88431d46478c8e) (w 0xefc1f381ae8443 0x9541108250877f 0x6e40dd84a08443 0x19260dd850687cf)))) (q (q (q (w 0x1602325c1bd0705 0xc64187464d8376 0x10419f464f8286 0xf419f4651807e) (w 0xb40c4403d8076 0x19560ba81868ca7 0x195e1b081d7074d 0xde61ba8379061d)) (q (w 0x18460f58611035d 0xe9c1af81a50335 0x174238465986ea 0x1854221465b80d6) (w 0x197e22c84368cbb 0x832330c2890419 0xc12331c2af056a 0xa9c1c14665824a))) (q (q (w 0x98e13282628ccf 0x5a132c06b04a9 0x6ba246c495091a 0xebc1ff4669876e) (w 0x5a1d7c2010006 0x13c0824147828e 0xc1411283028cd7 0x19be14483a28cdb)) (q (w 0x19c6027812b0209 0x112a186c3190619 0x4ac238444b8856 0x19d633884708ce7) (w 0x148a33bc1290c4d 0xec40a24679874e 0xd4e0d083530763 0x19ee07983eb052d)))))) (q (q (q (q (q (w 0xc3a33ec09b01e5 0xeba187c37306ee 0x3da33fc229045a 0x7aa340c1af0c32) (w 0x4c4136460f8c1e 0x82410382ff0606 0xa6430f82fc8d07 0x9d413983ae8d0b)) (q (w 0xb0c15e820c875f 0x17ae2f582fc8d0f 0xca415685e70709 0x1a260df83848bcf) (w 0x10a2345c127020d 0xf5c0a2444b8896 0xcac130834c87af 0x1a3e1c685128d1b))) (q (q (w 0x3fa348c38d0a45 0x91a349c04f024e 0x142231cc2fd0c72 0x4cc238469583a2) (w 0x186630c81ae8d2f 0xa5a34cc3290641 0x104c079869b85aa 0x108c1fe8467079e)) (q (w 0x75428443cf885a 0x17ae2f580f2885b 0x184e050861301e5 0xc8234ec2e50d21) (w 0x148a34fc4310616 0x1a8e1b386a18d1e 0x148c352c1e30951 0x19e4353c2df05c2)))) (q (q (q (w 0xbea33cc2d905be 0x6fc2f342fb84ba 0xc842f883848d53 0x19242f8c51b0652) (w 0x17de2fb83208d57 0xbda356c05d04dd 0x109c07c8297059a 0x111c22483cb082e)) (q (w 0x130c0508329069a 0x95c025851b0682 0x19041ba85070d5a 0x954288820905e6) (w 0x14842868219049e 0x5fc19f42cd86d6 0x8241b383550696 0x1abe13384708d5b))) (q (q (w 0x86412782cd0a2a 0xb36289850d06e6 0x1786194825d0bc1 0x1ac6194825d0bed) (w 0x1ac2359c42b0831 0xe741b246b58422 0x116c1a5844d0bd2 0x10bc224817f08c2)) (q (w 0xc241858447067e 0x1784358834d036e 0x138c285832904ba 0xd0419885190a2e) (w 0xdd4283827b0412 0x1444108834f0c82 0xc2435541b78a42 0x4cc34e83008d63))))) (q (q (q (q (w 0x110c1a6825708e2 0xca4190843508ce 0x1ab2180c309053a 0x340bd469d8a32) (w 0xe9c0d281c90336 0xcfc0bf834b05d2 0x139435886ad86be 0x1ac6104850d0a32)) (q (w 0x145429082110d3a 0xdcc288836b036e 0xdd428d82cd0a1e 0x1ade34b83028d3b) (w 0x146427283010d59 0xc0610483410a1a 0xa9c24786b7051a 0x14541ba869d053a))) (q (q (w 0x8441b58521036e 0xb3428783730a22 0xe120dbc51b0a26 0x178428742cd8c92) (w 0x14242fe86490462 0x146c1a0850d0736 0x14541b5852106ea 0xccc351835f0a26)) (q (w 0xff41f645e1836e 0x1a7612b834c87db 0x130c050810f0c21 0x78c33a86490952) (w 0xe6c28485fd0396 0x148c17483a703ae 0x141c28c85e1071a 0x1484286851106ea)))) (q (q (q (w 0x6341b9851306d6 0x6dc19986a306be 0x2e40b4814e8bc3 0xc0c19781a5016e) (w 0xba41a383a7051e 0x1454247838d0a46 0x178414e8641054e 0x146428986a306be)) (q (w 0xdd40b081b70666 0x14341b9851109ca 0x123a05bc36b0a42 0x190415385150d6e) (w 0x9c12740b9853a 0x83c2fb402784a2 0x95c137805904aa 0x143a0b0c329004e))) (q (q (w 0x58628a81610d6a 0xbda0b4c0270a1d 0x5a20dbc34d0896 0x19e40db825704ba) (w 0xc2419f817f02f6 0xd0427281610652 0x82428a80050a36 0x2dc35185210a22)) (q (w 0xdac28a86410a26 0xc2c355416186e6 0x94c210820f0862 0x11c410080590806) (w 0x142c12b826104be 0x5a6198851709c6 0xb7c33c86590a45 0x6da0bdc4e505b2))))))) (q (q (q (q (q (q (w 0x146c1a081690652 0xccc119817b02d3 0x143428a864102c2 0x1413d8209069e) (w 0xdac2908375000e 0xdcc28980b70d46 0x5ee34d80f882c3 0x28422483cb082e)) (q (w 0x19c1a684c3088e 0x9c12a82570096 0xca410782110a1e 0x141c28d83410d62) (w 0xdac290851106ea 0xdcc28980b70d46 0x334216426f82c2 0x19c26180f90182))) (q (q (w 0x83c14982550096 0x119c1e584350642 0xd3422384430892 0x19e194802704ae) (w 0x19c28782110601 0x1ab4184835d066a 0xd04286851909ca 0x1a8c1ba851b0412)) (q (w 0x123c0b08513016e 0xdcc288826f054e 0x1d2033c36b0a42 0x11c412b80590062) (w 0x115c22c8445069a 0x78c3248049070a 0xd1c174814f074e 0x13940c9868f0a46)))) (q (q (q (w 0x141a0850d0a32 0xd2c17483a68063 0xc40cd814d034a 0x143428c84e50652) (w 0xdd410480070a36 0x1a42018c36b0a42 0x143428c86970ace 0xd7c01882a7091e)) (q (w 0x58403383330466 0x14104850d0a26 0xdac29083730a22 0xc61b880b70d46) (w 0x126238805d0985 0x19e12780270431 0xc410683450d21 0xc628985190a1a))) (q (q (w 0x8441a6865d0529 0x5a4287407584ba 0xd0428d832900ea 0x53605080f2816f) (w 0xb220b0c4550d11 0x11841ff419b8d2e 0xd8c1858201085e 0xd342f4832104b6)) (q (w 0x10ac22184550876 0xa54209841908ce 0x123a10cc2110652 0x1084227424f8d2e) (w 0x96e10083650806 0xdfc1c2825f0346 0x110c22a868d069a 0x177c1a6426f8652))))) (q (q (q (q (w 0x86414a8259082a 0x143c05c83290422 0x91412180670a46 0x138c285823f068a) (w 0xd04198850d0a2e 0x2e629085110a36 0x8c416f80b7002d 0x5fc1a3833f0a46)) (q (w 0x1a4a05bc50d09ca 0x5a423880170c62 0x123c26185090cf2 0x25c04f80a10736) (w 0x9bc2338413052e 0x143c05b834b073a 0x1394285864100ea 0xd0428685190a2e))) (q (q (w 0x148419485110a0e 0xa9c12740b78a36 0x112422d8649070a 0xbfc12b834d088e) (w 0x144c05b85150606 0x9ec13c8283050a 0x146419480b9041a 0x9c41a0834f0a1a)) (q (w 0x146c018835b06ae 0xdcc288837506e2 0x1a7a018c36b0a42 0xebc1d9832b0842) (w 0x8b413a80190006 0x172c12582950532 0x119c21d84090826 0xbdc21484230856)))) (q (q (q (w 0x123a00cc25d0422 0xbda05bc2990136 0x80205cc2990c3e 0xb7c28941698806) (w 0xbdc16785ca8403 0x119c22c84230816 0x86612e8435086e 0x1422116c64903d5)) (q (w 0x92e06680c90d4a 0x7413a82730cfd 0xc9c1238295065a 0x10ec20484130642) (w 0x10a4211842b08ce 0x7610882f70172 0x7aa127c0a1035d 0xe8a12cc3850bba))) (q (q (w 0x9be289869105ca 0xb6416f83a30a45 0x9be018826e84f3 0x12a4324811d04b1) (w 0xe941d182ef03ae 0xc4194838d0a46 0x190429083750a36 0xdcc1b5826f0a2a)) (q (w 0xba41d1426f8a26 0x143401886a104f7 0xe8c34842838a32 0x143c11780670482) (w 0x138c28582790032 0x1444198850d0a2e 0x1904289851b046e 0x9bc10682830a2a)))))) (q (q (q (q (q (w 0xc41a7850d0a32 0x91a033c36b06e6 0x102c357850f0422 0x19241c0845708b2) (w 0xa2414682ff04ae 0x8de28d832906c2 0x8ec182819b05fd 0x146411b820d047a)) (q (w 0x148428883750a1a 0xd5419c822706d6 0x66e018837300ce 0x83211bc2110b95) (w 0x8dc287822f0d46 0x17a422b84590816 0x89c1b0850d0a32 0xce40cd85150c82))) (q (q (w 0x146c018806706aa 0xdcc1b585210a22 0x185c14a403186e2 0x66e0fe864e80cf) (w 0xda211ec1430619 0x5040ce4247863a 0x5f609f817c833b 0x57a119c1f90465)) (q (w 0x7e411a415f827a 0x9be18d8348846b 0xd2a13cc1f90be9 0x50c1bc42838636) (w 0xa360a1830e850b 0x63a147c31706c9 0x4dc0a9418f8272 0x9de0f9827682a7)))) (q (q (q (w 0x8520aac13702a9 0x7bc109421583de 0xa4e09d830a8427 0xd4a164c2e70d05) (w 0xa8400e4301862e 0xe1d98002803b 0x512185c3d10289 0xf540a2430d87a6)) (q (w 0xc3e22c83c0828b 0x10ba18ec3fd0785 0x1184202432b88c2 0xc36231830c865b) (w 0x101a0a2c4410289 0x1084001432f8842 0x5a621081688007 0xf92199c3f107b9))) (q (q (w 0x4f400b434987e2 0x50e0a18016827b 0x5a09fc13f002d 0x13bc00b41418282) (w 0xd4e26080168697 0x5a1abc503002d 0x141400b435b894e 0xd96280801686c7)) (q (w 0x53a00bc46f002d 0x3c0a740098012 0x4e009814e801f 0xa4a0a7c4f1029d) (w 0xa12149c31103ea 0x7f4146428583fa 0x50e0fe8142851b 0x53a188c1ed0695))))) (q (q (q (q (w 0x132c1a9414f8ad2 0xd4e2b983568697 0xd8a1abc4af06b5 0x15bc1b2435b8aee) (w 0x5e23c801686c7 0x5a2180c1390601 0x17a214fc2a5053e 0xe5c289406780ce)) (q (w 0x5021b2c0310a3a 0xf8a1b4c00f0012 0x3240a640038006 0xebe23280f486f3) (w 0x7421d9c3970a39 0x18a40be43c181a6 0x9a4098830482fb 0x1c06f43c385d6))) (q (q (w 0xf46064867c81bf 0xf4e28f83930a25 0x78c1d343d586ca 0xf8e012813c87bb) (w 0xf960f586570705 0x106c30a83fb08aa 0xff602a810687e3 0xe8c1d481a9048d)) (q (w 0xbbc178820c8353 0x45c08384c285df 0xffe143866e85e3 0x68c14744038352) (w 0x9da202c37f070a 0x1f614a829900fa 0xca41a682390685 0x91e0d382468473)))) (q (q (q (w 0x9cc17b85e50809 0x9de1c683930596 0x10941d586a705ed 0x1d41e683610682) (w 0x113413b829500ce 0x86419082930656 0xdc428d82110652 0x147c1cd850904ba)) (q (w 0xe5c1c685230726 0x144432085210a26 0x64114823680cf 0x108c31b83710a36) (w 0x142c28b825d05ee 0x147c320851109c6 0xb6428983970726 0xdc428d401980ce))) (q (q (w 0x67203ac21100cf 0x8660ea81d3034a 0x114418a81ff0809 0xe140d183b5087e) (w 0x6dc21285db0bd2 0x10120d1c32905ee 0x5a4222844f0bb6 0x68c16e82db0472)) (q (w 0xdcc28f41a38652 0x6600c85130726 0x11c20dbc0d703a5 0xb0c05b41ff84d6) (w 0x7fc1b240b7853a 0x5c60b8828283ff 0xce213bc33506bd 0x54a0b8c33f02e2)))))))) (q (q (q (q (q (q (q (w 0xc94199809f013a 0x18542e884330532 0xe142f884550526 0x84428d8329037e) (w 0x144424783710a36 0xc1c14e82b50586 0xd3c290839703fe 0x14541e983650a26)) (q (w 0x195c0f5409d8032 0x14540ff83d282a7 0x1a5c28a41ff8032 0xbfa18ac09d0032) (w 0x7fe00c851503fe 0x84405b861502c1 0xa7433984c30652 0xad42888521013a))) (q (q (w 0xd940ff82c3091e 0x19c00c851507a6 0x19cc04e406787a6 0xa6205bc0190a2a) (w 0x19f41e483cd00ea 0xc5424782a70136 0x27408583d30a42 0x12a405b84c30192)) (q (w 0x1454033851305da 0x114200cc6a10032 0xdcc2884067876a 0x83200cc3d30032) (w 0x83203ac2b90562 0x173204ec2c7057e 0xea205bc2870482 0xf520b0c34703c2)))) (q (q (q (w 0x26407941ff840e 0x641b583d28483 0x16402985528033 0x8341a281a8850f) (w 0xac62f282f88353 0xae626180c101e9 0xbc215fc0a101ed 0x84a163c10b012e)) (q (w 0x75200fc323003e 0x2840bd42138332 0x12c02e85130986 0xb1c107829882f7) (w 0x181c17c817b04a6 0x115422e83bd0c2a 0x11c4324838508be 0x141c00c850f04ae))) (q (q (w 0xdcc320851106ea 0x14841b8851b0652 0x176c16642f186d6 0xca417882f7084a) (w 0x19041b8851b06ea 0xb361b5852106e6 0xf4a116c1d70459 0x113a166c515059a)) (q (w 0x33434a42f182d2 0x148a17bc0c10496 0x80616685150402 0x1424283819505ed) (w 0x45607a85f9022a 0x92c049812d01d5 0x130c08a80f5091e 0x17415c804b00ba))))) (q (q (q (q (w 0xc8202ec04b050e 0x174129401f803e 0x117c2f883bd041e 0x11c414984050c92) (w 0x5a412b832b089e 0x86c19481a30c46 0xdac018851b0a42 0x145c198837506e2)) (q (w 0x6428784e30a16 0xf4c1a7839d05b2 0x12a416d82dd0402 0x1454166851305c2) (w 0x1902018c5130766 0x1454018837306d6 0xb1c14b403187a6 0xef430a82cb02f6))) (q (q (w 0x19241c2845f08aa 0x141c28885210652 0xbd41ba837306d6 0x143c28a82cd0062) (w 0x11c41b8851b0032 0x742018c51307a6 0x2ac081405d8bfa 0x45617481a88157)) (q (w 0x123c16081bf0a41 0x1220b4c3650586 0x27c14b82d501f2 0xef430a83750a0e) (w 0x5a41c2845f08aa 0x12c1b8851b0652 0x143c0ff826304a6 0x144c28685190032)))) (q (q (q (w 0x14442908223053a 0xb0c24782c1056a 0x12601883d306ca 0x5e406e808d04ed) (w 0xd840e781d1074a 0x6bc1c0822d031a 0xf141db85db07e6 0x130c1bc80a10792)) (q (w 0x19cc28384a90a26 0x19241b8851b0652 0x14241ba836b0a42 0x144c1b985110736) (w 0xbb4183810b07a6 0x7fc131804905fe 0x64287850d0a32 0x144c1d986a10062))) (q (q (w 0xc602d85068033 0x126292839b0a5d 0x12aa046c17903a5 0xb7c170853f03c6) (w 0x5a61cb853881f3 0x13a20bdc25d0a55 0xe3429741a3819e 0x14ec0ba82128353)) (q (w 0x16c23941ff8a72 0x14f210dc5070403 0x5d40ea422d837e 0x6a60d4853e8497) (w 0x7520d1c0d10345 0xb9c106417982f2 0x6940ea427785d6 0x3c274428783a6)))))) (q (q (q (q (q (w 0xae600485350026 0xe9a163c0570311 0x49408241a5834a 0x1ac12942cd81a6) (w 0x8f41af837c85b3 0xbae30a8642847b 0x62211dc23b0469 0x1ac32a42f58052)) (q (w 0x36c06c84e885ef 0xcec11f8232862b 0xbc42024321867e 0xae629a82b885e3) (w 0x612192c19903a1 0x22c0e7415b82b6 0x32407a433383a6 0x6760d3819c866b))) (q (q (w 0xce604380230281 0x5021a1c1510311 0x8ec1294087810e 0x8621a3c2650477) (w 0x5dc0c3421982e6 0x4fc09e818a86cb 0x7dc0fc826486fb 0x28c05384f883ef)) (q (w 0xcec11f833e8757 0xf4e0ba80188767 0x6221eac0a1052d 0x284340415d82ba) (w 0x3c0048352880b 0x19408344078b66 0xf8a209c0a70813 0xf8e0c381850072)))) (q (q (q (w 0xd2a20ac1d30666 0x4c26b8009001e 0x364084441989ae 0xac41c144218146) (w 0x109614283208563 0xff20b1c1630309 0x9141374127824e 0x5a122c3a7074a)) (q (w 0xe96032806100b6 0x152c06d80d909f5 0x152c17084ac87fb 0x10ae03281088853) (w 0x36c082803b03a5 0x41419c81d08077 0x20c05d403b8076 0xce60ba83208177))) (q (q (w 0xb1a216c3710479 0x4fc20c82c782b2 0x10be265816b02e6 0x61402b80510279) (w 0x10be265842f030e 0x9a6134826b0419 0x1342218c02305e9 0x2f2219c4e1071a)) (q (w 0xe4c26840bd806a 0xa9c249443589ba 0xa9c24844378aae 0xa9c24d443f8a7a) (w 0xa8c2d444418542 0x125a220c4410942 0x11042c88585055a 0xb9413783ac855b))))) (q (q (q (q (w 0x5dc30042098412 0x81411a85ce82ef 0x9060868240846b 0xc1a137c5fb08d9) (w 0x29c27442e58cc6 0xc6414243ad8146 0xa3618c828c850b 0xda21d6c0a90759)) (q (w 0x29c09343698026 0x43608683d0824f 0x8621b4c14f06d1 0x1ac1a34219801a) (w 0x91e1ac8246868f 0x18ea06fc00501bd 0x17fa1e8c347046a 0x18c1a5444180b6))) (q (q (w 0xecc141444380d2 0xca42e242838676 0x4c1ad43b38b72 0x11162da8009001e) (w 0x50a223c08501b9 0xc64004800f0026 0x6460c883688893 0xfba09ec0130279)) (q (w 0x10fc29643ef828a 0x112e04d8646887f 0x1052226c3290701 0x80c0b8444f82ea) (w 0xd2a0b8c1fd03f2 0x100222bc0230072 0x77c0e84459807a 0x4c004813e88b7)))) (q (q (q (w 0x33406384b288c3 0x28404c8496818f 0x46e08d846888c7 0x32e06580cd0949) (w 0x118c248809b0a59 0x101e009840688c7 0x164a232c0a10361 0x164a233c5a5072e)) (q (w 0x7aa237c5ab071a 0x1142238c1b90226 0xe6c2c143498692 0x41406884f488f3) (w 0xee01d8102891f 0x160a250c3930b05 0x16c16644a7872e 0x16602c8216859b))) (q (q (w 0x18f210bc05b0209 0x1a40c444a980a2 0x130e068866a8983 0xc1c18182e704d1) (w 0x12c4270c3c30d0e 0x45c087858508f6 0x125c2af85890216 0x33c07f44e38226)) (q (w 0x12c0c440ff8146 0xf1421182fa89cb 0x13c61b5861a89df 0x19a223cc4790a8d) (w 0x140607983c90386 0x40c08280a30c09 0x3fc209848e8a07 0x18406784f481ff))))))) (q (q (q (q (q (q (w 0x48420980ff0a06 0x3be14580ee81ff 0xc0c18282bd04d1 0xa2e12e85e68243) (w 0xc0a247c463099d 0x9fc147450385d2 0x9a213fc381070a 0x4cc09042c98592)) (q (w 0x17041c585c88243 0x14260dd81ea8a0b 0xe2e1c5838d0b35 0x63a1c4c3890b39) (w 0xb7c2cf40038006 0x5cc0db450d8b92 0x143e0b58018836f 0x7ce0f781f30535))) (q (q (w 0xa0c4c1890031 0x62001c13900fe 0x18640a6407f830e 0x2841df41398142) (w 0xfbc0ee43bf87e6 0xb2e165867a83bb 0xe220eec19f03b9 0xf8c00c4389871a)) (q (w 0xfbe1c985c687c7 0x62a289c3d303a9 0xfbc2d0406980d2 0x27c30843ef8712) (w 0x8b424845158372 0x27c245422d87ce 0x11821f3c29108c6 0xcf2230c14f001e)))) (q (q (q (w 0x372117c345045e 0x16fa19ec013001e 0x73a28bc393072e 0x16cc203417d82fa) (w 0x15e41cb857c880f 0x121c0dd84728a33 0x118419e81d48a37 0x15841cb856c8a3b)) (q (w 0x148e04083008a43 0xdfa1c7c38f0b41 0x14ba189c3170626 0xb2a1bfc5830142) (w 0xb2e1e782f905a2 0x145c2cd83910b39 0x3b602380ec879f 0x145e002800701b9))) (q (q (w 0x646007819108b5 0x149222dc3690a39 0x79c07640cd819a 0x2540f280ea81db) (w 0x3ae1cd838e812b 0x13ea0f2c1d908d5 0x11aa0f3c0d701aa 0x2941a5438f823a)) (q (w 0x16841cb85c2814b 0xa841c2438b8716 0x5a4297451d8376 0x154e10883268a7f) (w 0x1a4a2b4c64d0a55 0xfa419a457d81a2 0xe5c2cf43e985c2 0x16622c4c5c10b07))))) (q (q (q (q (w 0x182a2cdc5b7072e 0xe342cc40eb81d6 0xe4c1cd85548b43 0x15241ca859c8aab) (w 0x47c24543958aaa 0xe6c2494555822e 0xe4c24f45ab8932 0xa8c16545b58932)) (q (w 0x2427c409b8136 0xa8e2cb8013001e 0x4f208dc11b08d5 0x26007814f0012) (w 0x3e2a2839b0af1 0x110a09ec4290a91 0x3f422b414f80d6 0xb2e0d583e681fb))) (q (q (w 0x13821f3c1230985 0xc4c1784429825a 0x3f604280fc85e3 0x11aa088c11107d1) (w 0x11f2189c47d05c2 0x151a1f4c4750736 0x3bc1814443886e 0x7cc2ae40ef85ce)) (q (w 0x6060c0828283e7 0x152a141c1570c59 0x1052173c5470542 0x155a0b8c17502e2) (w 0xd040bb445785ce 0x130e06c80aa82ef 0x41406d811f0919 0x130c2aa810b074a)))) (q (q (q (w 0x124a261c10b0aaa 0xdd41f744e1823e 0x2a41d281068a8f 0x15e608586270216) (w 0x6422dfc05b0d15 0xdf22e1c1d303c2 0x15e426141f783ee 0x170c0b781908b8f)) (q (w 0xee069803a82df 0x65409f419183c6 0x2922e1c1d303a2 0x34c1ab40a58152) (w 0x8c4128435781b2 0xe6412b83e900a6 0x13b41cd84f880a7 0x2ae2f780ab0463))) (q (q (w 0x12341a580a50205 0x3440548488814b 0x2a62f78039020e 0xcec0ab831b02dd) (w 0x66c1e7817308b2 0x3460b981d5032e 0x3a033c06704fd 0xd32029c25d00a6)) (q (w 0xbf421383b902ee 0xe642f9832900a6 0xa841bd847880a7 0x642a380d100a6) (w 0xf3c0cd833e80a7 0x14c01f804106ea 0x5d40ca81d4807f 0xe4c1ba83528083)))))) (q (q (q (q (q (w 0xdd41e7405389f2 0xe52020c04101a3 0x14c020816f86ea 0x6d2020c03f0032) (w 0xc6c009815702c6 0xccc19d81df03c2 0xdd40cd83cf02ea 0x14c0b780850116)) (q (w 0x642a3803f0082 0x47408b84a48027 0x6dc08b80a4807f 0x15e4059803f03c6) (w 0x1332020c10b0986 0x45c26c40a5822e 0x5de0f185c282af 0x130c2bc80d7007d))) (q (q (w 0x35408b834a832b 0x171c0b74197807e 0x94608b85ee836b 0x2aa020c00d0082) (w 0x14c00a8177022e 0x10601f810b0082 0x42c0ca81170151 0x65c0b7405381c2)) (q (w 0xfc059804100a6 0x151c00981b50aaa 0x36c1ad40138032 0x69c0d2404181b2) (w 0x2a608f846880a7 0x2ae06d811d06ad 0x5be01f80d7032d 0x9ea0bbc125020d)))) (q (q (q (w 0x7da0cac205068a 0x1841b2419780d6 0x99c2408262834b 0x6d615a8114834f) (w 0x40a0fbc2cb091d 0x36c3384205810e 0x9ee087846a84c7 0xad6268839709b5)) (q (w 0x1692052c0a50af5 0x45c26842cb822e 0xb2e16584da8697 0xd36268810f0965) (w 0x17521abc1130911 0x11fa1b2c4710132 0xd2c2c940a98152 0xd5e087835686f7))) (q (q (w 0x4ce1358133060d 0xfc25a810f09a5 0x3ce1dd80f2807f 0x621ddc11d0965) (w 0xe5c2d74427830a 0x2c008823088b3 0x1292235c0150382 0xd5e1ab848b0232)) (q (w 0xda2238c10f097d 0x1720b5c19302d6 0x5ac0e8405d836e 0x4fc0e7416b83a6) (w 0x6dc02e85fd01aa 0x6de0b9813e80bb 0xda60f581d70829 0xf240ed85db00cd))))) (q (q (q (q (w 0x116622c8596882b 0x1206135812b060d 0x1236241839708f9 0x137a247c11d0971) (w 0x131225fc5a9022e 0x62261c531022e 0xe5c24c44ed8c66 0x9ec23644f9893a)) (q (w 0x118c0fb84c484f7 0xfae1f5829a83ef 0x62231c02502bd 0x4c424245478b7e) (w 0x9ae13584848af3 0xd4a2d2c05b0909 0x15f40938103019e 0x127c08e84bb090a))) (q (q (w 0x42c08b84dd023e 0x29c1f383528afb 0x12ec242857d0146 0x47c08e84dd093e) (w 0x39c03943e7822e 0x39e06d817880e7 0xba416181330909 0xf9c2d385730b66)) (q (w 0x15cc2d9812107de 0x5e624283e70b4e 0x9de181848104ed 0x46425d82ed07dd) (w 0xf9c2d38179093e 0x16a60f183948afb 0xa2614483ef074e 0x9dc2be830504d2)))) (q (q (q (w 0x46426e84850976 0x169c0bc849f0226 0x15cc2d9810b07ce 0xbc402c83b282f3) (w 0x974130825f0afe 0x108c17e848504ae 0x15c41e483c50bb6 0x147a02cc5c502f2)) (q (w 0x1212130c1d302ea 0x9de2b9803b0246 0xe5413b81e307dd 0x74c19b83a884ef) (w 0x9cc16d82d685e3 0xd4c1e38059083a 0xbc406080d501ea 0x94c24f804b013a))) (q (q (w 0x16741e782330136 0x9e4113829d02f2 0x13741ca81e3073a 0xa24106822304ee) (w 0xea202cc5730b66 0xf3c02c809b868a 0x169c2c7839503c6 0x54c333405987de)) (q (w 0xf241e285db07e6 0x15e4182409d837e 0xa242d9827900b2 0x12c129823280b3) (w 0x88c13c817901ee 0x15cc2d9823f041a 0x176c1f983e482a7 0x191a113c3c9078a))))))))) (q (q (q (q (q (q (q (q (w 0x6fc11381530132 0x9dc26e829d02f2 0x127c14485c50522 0x16cc201823f0566) (w 0xea20a9c0590ae6 0x54c03a823f0b52 0xfbc02c85730b66 0xdb412383a680b3)) (q (w 0xce40ba819b039e 0x83411280270032 0x26c1e785730b66 0xf3c13080d506a6) (w 0xa2402c83ef03c6 0x78c0464027872a 0xf3c1ca80d707de 0xadc0da4027804e))) (q (q (w 0x16615785730b66 0x1d61478349031d 0x23615083770b1d 0x39a04dc29d05f1) (w 0xa1419c862f0366 0x1a4031814081af 0x1a611d825480c7 0x10b2073c6170ccd)) (q (w 0xc120a9c35f050a 0xc0a0d9c12b04d2 0x140a0dac2ed0262 0xc0a106c12b0902) (w 0x922112c2ed024a 0x44c1b24227875e 0x8fe2d085bc8477 0x13c2123c3970add)))) (q (q (q (w 0xbc03b424986ea 0x98c27a425380ae 0x16142678677024e 0x46408e810f092e) (w 0xb34288425588f2 0x98612a84b108f2 0x98613084e3099d 0x62131c4310031)) (q (w 0x45c24b84cf01fe 0x12c41308585023e 0xbe207fc47b04aa 0x24c074425585be) (w 0x3a6253858c8127 0x9860c384630309 0x4ca139c1290acd 0x48609082e90586))) (q (q (w 0xfec0f5819f0761 0xca4180838108be 0x161c03d836b0b22 0x162c2c780ff09e6) (w 0x1ee0e081ad0362 0x3a4099c17506d1 0x157c03d82bb07e6 0x163c1b8824901fe)) (q (w 0x128423c85110a5a 0x129c316858c80f7 0x11e4288807b02a2 0x1f41c6828e80f7) (w 0x104414a827d06a2 0xa4043407d88a2 0x13a2074c4010496 0xdcc05780ad0432))))) (q (q (q (q (w 0x1ac1b883d0815b 0x2bc1c8853a815f 0x18f40748539015a 0x14a418a863500d6) (w 0x2be17b8048815b 0x140578653068d 0x2b4024400580d6 0xd840734005800a)) (q (w 0x10fc116823d0532 0x1ec24885290a7a 0x4240748168815b 0x14a42978049062a) (w 0x18f402440af801a 0x2be21880af09d2 0x2be057844108e5 0x39e1cb839303fd))) (q (q (w 0x14ba057c201015d 0x22405640e98726 0x86c2108109012e 0x364109819902ea) (w 0x14dc108837306d6 0x14295853b06e2 0x5ea056c0e90c8e 0x5a60578531000a)) (q (w 0x14e400e83090671 0x18e4255822b05c2 0x41c084810b01a6 0x14c427385270a66) (w 0xdcc1b5861d0a7a 0xdc429b8211015e 0x191c002852b0a76 0x194297816901d2)))) (q (q (q (w 0x12aa00ec0ad09d2 0xb8407c810b0076 0xee29480b90d0a 0xec04b862f0039) (w 0xdac30e85310a5e 0x14dc10880af06e6 0x14295853b06e2 0x1240b480e90c8e)) (q (w 0x762ea81ea800b 0x12f201dc1bb0aad 0xecc00f40ad821e 0xa84149808d0b72) (w 0xaa4311832d0656 0x97c10f85b10ae2 0x2f200fc5c504ba 0x9742a2408d825a))) (q (q (w 0x101c1c982a2815f 0x13740d98484817b 0x9c04e84bb021a 0x5e42ce85730b66) (w 0xf3c02c858f040e 0x171416185b507de 0x24403a40278582 0x6bc05a81a1011e)) (q (w 0xb6406b853b013e 0xc3c086838309ba 0xfd41e282bb0bb6 0x12ec28f813307e6) (w 0x163c0df802705da 0x88c02c85c50b6a 0xe2414e82c10586 0x15cc1ca81c1079e)))))) (q (q (q (q (q (w 0x9e0bc83ef0b3a 0x166176812f0609 0x15cc2d981210909 0xdbc2e2408f87de) (w 0x113a048c1bf0a76 0xf3c1ca851f0ae6 0x32411d853a813b 0x4ac2da84350506)) (q (w 0x16742b985b30242 0x12ec0eb83cf0a3e 0x77c0f0840703c6 0x35e1ca83ef013a) (w 0x2740f1808f0269 0x23e06b839507de 0xa340c685150b1d 0x1094190824b01ce))) (q (q (w 0x19403580fb028e 0x4a40c385b500c2 0x77c0f08407011e 0x15cc2d9809d03ae) (w 0x147c0ba81790b3a 0x23e1ca83ef079e 0x51c06c82050495 0x242030c06100ca)) (q (w 0x26422540918372 0x12c030843501ee 0x5e42b983cf072a 0x1842e9813280c3) (w 0x19540bc85730122 0x452030c395079e 0x15cc2d982bd058a 0x77c02981ce8123)))) (q (q (q (w 0x2442da8061017a 0x5d40b0866d0606 0xe541f783cf0a3e 0x2dc0134053811e) (w 0x15cc1f7805305d2 0x9ac18340278b66 0x23c02982e9004e 0x9e1f785730b66)) (q (w 0x26c1cf8387003d 0x197c211833b05f2 0x59c1e483c50336 0x44419a816302b6) (w 0x78425d845b05c2 0xfbc227818503c6 0x16742b985b30662 0xf3c0ba80270b4e))) (q (q (w 0x169c08b80f1072a 0x77c227401f804e 0xf3c2b983ef003e 0x12c32a401f872a) (w 0xe541e7801f004f 0xf3c2d28654803f 0x6400f84dd072a 0xe4c2b1844e803f)) (q (w 0x14e1ca83cf003e 0x1440ad819b0671 0x11f432a817500be 0x14c0ef81e1017a) (w 0xfbc1e7801f0726 0x78c1e0401f872a 0x7e00f801880a7 0xafa030c0e300e5))))) (q (q (q (q (w 0xcea039c0a107d6 0x27c14c408f82ea 0x180c04281068123 0xa9c307409980d6) (w 0x27615082f88137 0x7205ec2a105f9 0x123a06bc4d1069a 0xb2a071c3bb072e)) (q (w 0x38c029834b072e 0x120a071c39905e6 0x44c074c49d0242 0x16bc1cc805309b6) (w 0x46407440f98ade 0x16bc2b780f90972 0x11f2074c0e308ce 0x46427c80f98242))) (q (q (w 0x3ee2cb85630966 0x11f4134825302f9 0xd9c306817f09f2 0xe9c0e881cf0226) (w 0x14c17683a909a2 0x158c2cb80fb03c6 0x38c23380e9072e 0xe640e0810b079e)) (q (w 0xbb433240538716 0x80c105819481c7 0xa5c291838281d3 0x436053842a81f7) (w 0x34414882f50161 0x26c2c440b18212 0x2240a9836109f2 0x14c08480b1002a)))) (q (q (q (w 0xdac11681d70522 0x2260e880d1079e 0xa5c04f80e70a5d 0xf3c00a815304e2) (w 0x1624153829101a2 0x50c0fd835e8137 0xd8430a809b027e 0xa9c0f5860f07e6)) (q (w 0x14c1e784f90b12 0x8b40ea817303ae 0x22403281d101a2 0x1d2044c3cf06d6) (w 0x6bc0d0828100f2 0x27c0de864b016a 0x106c1f6831d054e 0x57203ac61508aa))) (q (q (w 0x1e61b185b700ca 0x1e41cb83710b31 0x83c1a385190422 0x162415380750532) (w 0xe74029834f06d6 0x36406d81c10716 0x34429f809f079e 0x26e1cb836280f3)) (q (w 0x64044807909f1 0x36404d862a80f3 0x1e42df848c8113 0xeac053809a813f) (w 0x1e40b9809f0146 0x224032818680f3 0x6403c81d501b6 0x27e1f8829680f3))))))) (q (q (q (q (q (q (w 0xac203cc0790731 0x91c2b140b18542 0x7840ef8448816b 0x16241b583ce81cf) (w 0x4460dd84c48213 0x55208ac6090139 0xc7c10a41178422 0x4b4040829a825b)) (q (w 0xdc00d8002825b 0x534232824f03b6 0xef41f681eb057e 0x4096400387f6) (w 0x11441ef827f031e 0xf5c1da830b065e 0x119412781eb033e 0xf241e283b707e6))) (q (q (w 0x3ea00dc1bb0142 0x117c00dc01b054a 0xde400181390836 0xde05081bb0192) (w 0xf141f981dd03d5 0x78c2ec8139029a 0xdc09ac4b9025b 0xe7402983cf069e)) (q (w 0x6ec1cc81c10716 0xad408480d10a7e 0x15b42d684ff00f2 0x14c09a4037872e) (w 0xe640e0838b073a 0x1e415a81090376 0x16b427f80d10a7e 0x9d416b4135872e)))) (q (q (q (w 0xa7c0c782e30452 0x5141eb80fb07c2 0x117c1f981eb03b6 0x4e41e2841b083e) (w 0x4d406483790006 0x13fc2d6856d006e 0x14c1e7834f072e 0x4240dd83990382)) (q (w 0x14fc03c82b50142 0x45c14d403781a2 0xf6c0c780010102 0x76c0a2830d07c2) (w 0x28406b813901e6 0x106c070859509ee 0x60dd85610006 0xa8424c80f908cd))) (q (q (w 0x28418080fb0cce 0x117c20d85630b2e 0x7040dd85610006 0x1912040c3cf069e) (w 0x1a04308804d03b6 0x13dc05081bb0102 0x30c06285950ac2 0x14c1e7834f0002)) (q (w 0x14fc1cc81c10716 0x1e415a810901a2 0x4b42594001806e 0xe740298001009b) (w 0x6ec1cc81c10716 0x14fc03c82b50212 0xdc2ca84f701a2 0xe74029804c8003))))) (q (q (q (q (w 0x6ec1cc81c10716 0x14fc03c82b50212 0xdc2ca84f701a2 0xaec1a18464809b) (w 0x7440eb81eb07e6 0x4240dd804b0032 0x1e415a80d10a7e 0x20606080530732)) (q (w 0x20415f801b0809 0x13dc050838b073a 0x117c20d80010b2a 0xdc2b0804d0006) (w 0x34429f81090376 0xe640e08079056a 0x2061e7834f00a6 0x20409c801b0299))) (q (q (w 0x134001841b08be 0x13dc2b085950002 0x6ec15a80a1006e 0xe640e081090a7e) (w 0xf3c1a780d100f2 0x61c5839d00a6 0xe25c83970965 0x344000837300f5)) (q (w 0x13842a54001879e 0xce401e86548037 0x1360f1805c806f 0x982029c43d0b25) (w 0x98400c405d82da 0x20608884de80f3 0x6201dc03b0a49 0xdcc00f40c382c6)))) (q (q (q (w 0x34604b8610818b 0x11fa031c0630315 0x131c00d40d7871e 0x7a070c5ab023e) (w 0x3e62f680f386d6 0xad207dc1e306ad 0x132c07d8109889e 0x3f405d40fb8866)) (q (w 0x58c217801f0426 0x704085865508a6 0x3ec15a80330bde 0x10ca05dc14b0bde) (w 0x10ca07dc41903c2 0x42207dc0fb03be 0x2ee05d80fb0996 0xbb40da866d0cc1))) (q (q (w 0x198c13382c881f7 0x6207ec3c305ca 0x23c00c40bb8176 0x135c08784b6811f) (w 0x32406584ac8213 0x7a063c0c70a92 0x33429740c9869e 0x3361a0869c8197)) (q (w 0x1ce12682d300e5 0x45e26f82a70915 0x5d40fe81f9067d 0x2099c133025b) (w 0x126a09ac3cf0326 0x12d20a2c489023a 0x51e0a2811f0232 0x4020a9c5fd0495)))))) (q (q (q (q (q (w 0x62080c055014e 0xe3425141558982 0xdd400f415d8932 0x58e02f801882c3) (w 0x12bc090838d08e1 0x9ec1ab8109007e 0x620b3c34d094a 0x18fc00c405b80b6)) (q (w 0x594009815e82d3 0x60419d40138042 0x57e09582168043 0x121a07ec13101f9) (w 0x11c104416d80ae 0xf0c13480fb01de 0x5c2023c2ed060a 0xa62010c1750042))) (q (q (w 0x1002077c2110542 0x242011c0290046 0x10c11a4029854e 0xc0a021c63b0442) (w 0x8c00c409185da 0x3840c8815c8047 0x126c2aa810b092a 0xc4c17c40fb828a)) (q (w 0x22c1ac819c828b 0x5761aa801e8117 0x17e0c3805f090d 0x60a0b8c4a9090d) (w 0x784282416d82da 0x56401284450caa 0x17f40e9828702da 0x7c2bb81d502e2)))) (q (q (q (w 0x5b61c6859e804b 0x15dc2c1844f0b81 0x5b60b685c882e3 0x1644206821100e5) (w 0x14f407a83730796 0x12c2dd819b0b3e 0x39c32a815b0506 0x17c2c0817102da)) (q (w 0x137c05680c102ea 0x2b60ba802480e7 0xce2020c0650081 0x15c1ad80d500e6) (w 0x5d402f8039090e 0xf3a020c0ad0082 0x3400380010bfa 0x360208577000f))) (q (q (w 0x121c02b805106b5 0x84c00f400d801a 0x14608781668083 0x42426581210865) (w 0x14401f827b06ae 0x11b4089846880a3 0x2b61ba807a80e7 0x7a073c5fd003d)) (q (w 0xdc400f410986ba 0x56e0cc801e821f 0x7a0b3c325003d 0x13400f416b82d6) (w 0x54e0a9801e809b 0x3e200fc0ad003d 0x35a056c0490376 0x6dc0e9416d819e))))) (q (q (q (q (w 0x484239416782ce 0x5ce08c84aa82e3 0x124408f853105da 0x4740b8853082eb) (w 0x5d408ec5290a6a 0x68c10b850682e3 0x29c072808c82f3 0x14a417781790202)) (q (w 0x154030408d8a6a 0x23405b81790202 0x14d429482ef006a 0x12ac17684730986) (w 0xd6085817502e2 0x14a429a81210985 0x68c04984e880c3 0x13e037804f00aa))) (q (q (w 0xeb4083405580e2 0x1dc0278055008a 0x25415c40318062 0xbc01981a301da) (w 0xd408580610062 0xbc08e84aa805f 0xbc0b98490805f 0x14a40c880488063)) (q (w 0x1312018c0310216 0xbc24880310226 0xea2017c1a908e6 0xc60f180590486) (w 0x2c2019c11909f1 0x314233807b0376 0x23c2a740358356 0x165c18d83190736)))) (q (q (q (w 0x454284404588b2 0x15604b8440809f 0x6202cc14f0031 0x65c00c406186fa) (w 0x1c6132801880df 0x1a1a046c0450acd 0x114214408f808a 0x256022833c8127)) (q (w 0x5aa053c04508c1 0x11410640b1808a 0x3960228272816f 0x22076c0450241) (w 0x11407e4009808a 0x116022804681fb 0x11e2ae80a103e5 0x3cc2b586990ae9))) (q (q (w 0x4060fa81ef021e 0x4562a0839b0ac1 0x15041cb86550ad9 0x142c03585610736) (w 0x105c21c810080d7 0x31403584c9008e 0x7cc02a84c880d7 0x159423b850b008e)) (q (w 0x7bc20786b30b96 0x314035855b03e2 0xc4406c815280ab 0x11c26481a500ca) (w 0x12c126840b079a 0x142c0f681f10802 0x31408a806b0ab6 0x15421d832702a2)))))))) (q (q (q (q (q (q (q (w 0x14842b581ef03ea 0x5842934047821e 0x139407b4047808e 0x9b41824055877a) (w 0x19b4076808d0062 0x195400c403185da 0x86010801880d7 0x1ea02ec14900b9)) (q (w 0xb6c12d408d8542 0x13f207bc04705ba 0x40609b813b0aa6 0x3da013c027057d) (w 0xe0c17c82550342 0xf1410e85db0846 0x184c2f581390792 0x8e207bc0a1029a))) (q (q (w 0x3c40634047808e 0x2ae055816e818f 0x7208ac51b03d5 0x4b405a4119845a) (w 0x4fc05ac0190462 0x4860eb8508823b 0x168a032c0650031 0xb1c00c412d82ae)) (q (w 0x4ee1288052826f 0x6209fc3a50031 0x11c17d41498882 0x2c60588018808f) (w 0x4ca0a7c1330031 0x9e01383c507e6 0xcfa02ec05d0031 0x47600a81f9023a)))) (q (q (q (w 0x2fa099c0ed08e9 0x4bc048408f811e 0x11609880448123 0xa741d180cd05fd) (w 0xee4226838506c2 0x7ac1fa83f70bb6 0xf5429240bf8652 0x274211861502c2)) (q (w 0xbcc062847908ae 0x152416882d501f2 0x150c07e8474819b 0xa74048843681fb) (w 0x149401d80a1013e 0xbb407e847902c2 0x152416a80cd0a96 0x24607c80c701d6))) (q (q (w 0x32c1bf80ad0c21 0x71c0e280c502c2 0x8da048c0910736 0x181c023409f881a) (w 0xfe415482ab0772 0xca4284825907ee 0x115c07b404784ba 0x153417980c508f2)) (q (w 0x31e29285490aae 0x124c11d84150481 0x12b409984eb0a9a 0xca4292854301fa) (w 0xec2ab80c70a96 0x324048855102c2 0x19a063c10f0ab2 0xf2400e85db033e))))) (q (q (q (q (w 0x11e40a681390142 0x149401d8329018e 0x13ac2ab855102c2 0x244064810f0a9a) (w 0x76280801c8077 0x2b400e80c506fd 0xec1cd81610092 0x15c00c401d8122)) (q (w 0x741ce80ea8077 0x74078813a803b 0x124c07685588093 0x11ac02bc54308ea) (w 0xfa42d5839d0126 0x144024806781d6 0x7600e811301e2 0xbac014404981e6))) (q (q (w 0x124c22181bd0123 0x472049c4790aae 0x65a063c00b0022 0x180a04cc099034a) (w 0x41a065c09901be 0x56400c40cd8056 0x3c61a3801881bf 0x6207bc4130031)) (q (w 0x18d400c40fd8672 0x4761ec80188227 0x62097c62f0031 0x1400c4131842e) (w 0x4ce2278018800b 0x62086c10d0031 0x18c00c4037806e 0x4ee0a9801880c7)))) (q (q (q (w 0x620a9c15f0031 0x3400c4025804a 0x17e02f8018801b 0x62026c04d0031) (w 0x59c00c4157836e 0x57e0d2801882b3 0x6202ac0550031 0x9c00c41678812)) (q (w 0x26604c8018804f 0x3fa00cc0cb0031 0x7f406340cb818a 0x46c07b8016818f) (w 0x742f740178216 0x48c009807681ff 0x2f409e82570312 0x147422e860705f2))) (q (q (w 0x11d4062807b05ce 0x155c19481ab0a96 0x4e07f865b0aa2 0x42c00d80f70131) (w 0x41a009c0ff0026 0xfb409181af012e 0x70c1f4845f0966 0xca412c851d03b2)) (q (w 0x17cc150839b0376 0x6ac00980c500f6 0x4e02980ff0cb6 0x42c04c80f701c1) (w 0x4e07c80ff0026 0x151c09380a300c1 0x1aa4249847500b6 0xfa200dc551015e)))))) (q (q (q (q (q (w 0x16ac1d580778a8e 0xe6c00785f30516 0x57c06381bb0036 0x24200dc0ff0026) (w 0x2462c2849b055a 0x18200dc01b00a5 0x28c03b4053827e 0x47c07d80f700a6)) (q (w 0x151c0b640538216 0x3dc27d80a30206 0x15ec2eb82110122 0x32c0dd80530b46) (w 0x4c00d810b018a 0x3e406380ff02be 0x35c06786248027 0xffc19b80708037))) (q (q (w 0x5dc0d3802b00fe 0x196c063822501c6 0x19a029c1250132 0x1ec10883f10052) (w 0x31400785f3015a 0x8941768053053a 0xa9c17540618356 0xa9c12c40678052)) (q (w 0x17cc0f285ab0652 0x4ac23a80c500f6 0x31c0d580e50032 0x6ec00980ff00c2) (w 0x24c059805680e3 0xca4062807b0422 0xe740d585510a8a 0xa7405b83e880af)))) (q (q (q (w 0x12cc19481d904b2 0xe6c0dd8061018e 0x3fc009807100ae 0x84403340578be6) (w 0x15e02b80ea80c3 0xfa200cc0530031 0xca403085ab01da 0x32c00785f30376)) (q (w 0x15c0858019018e 0x3e075801301fe 0x54c042826306b5 0x4c0af84870292) (w 0x3cc007801d09be 0x4e09480f6801f 0x41405480a3027d 0x7aa00cc1310206))) (q (q (w 0x43c007401d877e 0x14e0b1807e801f 0x42c09f801b0151 0x3c1cc401b80b6) (w 0x1fc0218068801f 0xdbc02484c48087 0x12024c00f01fe 0x160b08049001e)) (q (w 0x77c002400f8382 0x15e1e980048093 0x12033c0e70009 0x734002407181b6) (w 0x2160e5800480ef 0x12048c0d30009 0x354002409381b2 0x28e0e78004812f))))) (q (q (q (q (w 0x12054c1d30009 0x75400240ad83c6 0x2ce2878004815f 0x1205bc15b0009) (w 0x78400240bd8392 0x33e3158004818f 0x12069c1690009 0x10400240d589da)) (q (w 0x35e19980048083 0x1206cc00f07f9 0x79c00240db81fa 0x38e097800481c3) (w 0x12058c0b10009 0x4cc00240e58a26 0x1ae035800481cf 0x12007c00f00e9))) (q (q (w 0x2ec00240758112 0xde01b80048113 0x1205dc14f0009 0xf7400240eb826a) (w 0x3ee09d800481f3 0x12010c0210009 0x1c00240238046 0x960128004800f)) (q (w 0x1207ec2870009 0x644002400d801a 0x2ae055800481ff 0x12026c04d0009) (w 0x564002411b82ae 0xc60188004823f 0x11b2002c0270009 0x178c03f402780a6)))) (q (q (q (w 0xb601680688247 0x109a034c5e302aa 0x15422f412582a2 0xca406f80a10a3a) (w 0x166c08d80a7003e 0x3ac29f82b5018a 0x162402b80b3000e 0x4dc058400780ae)) (q (w 0xfc137804d015a 0x15c0038466809b 0x37c0044007809a 0x2bc0a08063018e) (w 0x1c02080fd0152 0x42401b400981a6 0x6ec00e801e809b 0x7629f82b5018a))) (q (q (w 0x75c0128009009a 0x2b401f80af031a 0xe2a003c0070152 0x502004c00700ae) (w 0x7e02080af0246 0x1c1c581090041 0x2003c009015e 0x26003805700ee)) (q (w 0x3d4020c04b00d5 0x18c2f1802c809b 0xb605180d700ce 0x23202ac0c10099) (w 0x1fc0b18145018a 0xf8a031c0a3015a 0xf142118063016e 0x154013406380be))))))) (q (q (q (q (q (q (w 0x6ec0d4402780c6 0x28c15081d704b2 0x314194810900f6 0x17c0138021047e) (w 0x2013c0070012 0x1c013802d010a 0x9ba013c00901a6 0x26004802700a6)) (q (w 0xbea013c65101b5 0x34035402d8a1a 0xfcc09080e680a7 0x18e060804d078a) (w 0x89c07a82cf09dd 0x5ec297852b0082 0x39a020c0c100c6 0x1364040804703ae))) (q (q (w 0x10426284d5099a 0x106029839d0662 0x15a40dd84230059 0x1ec0a68005078a) (w 0x10421981a9018a 0x1600480070182 0x6340dd813900f5 0x429f82b5018a)) (q (w 0x304002802d8b12 0xb3c04f4005800e 0x28407780b9082e 0xa8412e82110112) (w 0x4b41bd80a504de 0x1401780cb097e 0x1a402140058012 0xf141f980ba8013)))) (q (q (q (w 0x119c060804d0c42 0xec0358466805f 0xbc01f826f01c2 0x3cc003800509a6) (w 0x34c004400582c2 0x33402140078cb6 0x31432d80d301e2 0x3ec032806a8013)) (q (w 0x24c1f1402f82be 0x14017c057005e 0x1406280068077 0x3c01440078076) (w 0x75c06880e2801f 0x634086811f00ce 0x1f408083b48053 0x76c18b86150ba2))) (q (q (w 0x27402780350846 0xc4c150859b0422 0x1c403a8003024e 0x3c27c80290122) (w 0x166c2c481bb0422 0x1ec000853f0a32 0xec00380c9018a 0xec2338005073a)) (q (w 0x362003c03b0716 0x51c08280f70156 0x3e08580ff0036 0x14003810b0031) (w 0x2401180988033 0x16c035838a8013 0x2440388093002e 0x14003800f0032))))) (q (q (q (q (w 0x196c0048106802f 0x3c00b846e8013 0x160b08005000e 0x1ac078802b0085) (w 0x31432d80d30226 0x160798004800f 0x1bc034865b00d5 0x1154226400f8126)) (q (w 0x93c12282bb06c2 0x1ec0c680bd0376 0x1624000859b0a7e 0x2cc02b80c5056a) (w 0x7a00bc0570716 0x2bc0848037007a 0x7400b801980d6 0x75c057818d004a))) (q (q (w 0x16200bc0170152 0x6e03f804b01ea 0x45200ec165084d 0x15c0eb807f02c6) (w 0x3e200fc3c507e6 0x28c06e808b05da 0x45c12c402581ae 0x1364088808f0652)) (q (w 0x154061801d0106 0x7c04a801b088e 0x75c02480ad018e 0x314117807b004a) (w 0x34c00b80c1000a 0x5a00dc05700be 0x494191401d80aa 0xf2432f823f0652)))) (q (q (q (w 0xc2402b805f003a 0x6c219801b0042 0x5c060802c8037 0x7dc08c401b8036) (w 0x7405f84d8803b 0x3b406a822d0742 0x3401c806d0466 0x75c056851700d6)) (q (w 0x4240ae80a301d2 0x15c0608005018a 0x3600d8017004e 0x1e404b814b03d1) (w 0x15c02e80e707c6 0x3040168017001a 0x15c00c400d802e 0x14404b83e2802f))) (q (q (w 0x5e0068057002e 0xc4056804500e5 0x14028838b0216 0x360798017001a) (w 0x34069800f000d 0x3e017800c800f 0xca4014806109f1 0x166c28c853f0376)) (q (w 0x31403d85890002 0x5e003800f001a 0x4a407b809b019d 0x340498071000a) (w 0x18400984f88033 0x1d429f81bb0652 0x142c4859b0a32 0x3c00380c500f6)))))) (q (q (w 0x16006801700e2 0x19404380e50001 0x3408e8103020a 0x59a000c0050216) (w 0x1e06d81430046 0x2403880930032 0x34002810b0002 0x3c0198002801f)) (q (w 0x1c40498009000e 0x1408580010122 0x43c0b080f3001a 0x2001c00b0003) (w 0x5400040058022 0xc05a8000800f 0x5000e 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2575639 : (runProg 5 (evenMask 217) (s2575639,get4 s2575639 0) p2575639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h24 h32 h56 h59 h61 h95 h109 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575639 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u34 (R Z1729 u2 2) 34),Z3635,(R u1 Z9 1)⟩,⟨(R u1 Z426 1),(R u34 Z2137 34),(R Z3911 u8 8),(R u1 Z426 1)⟩,⟨(R Z772 u111 111),(R Z2483 u111 111),Z4008,(R Z772 u111 111)⟩,⟨(R u82 Z1120 82),(R (R Z3093 u59 59) u64 64),Z4112,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z117 65),(R u98 Z1826 98),Z3756,(R u65 Z117 65)⟩,⟨Z531,Z2229,Z3938,Z531⟩,⟨Z804,(R (R Z2615 u55 55) u59 59),(R Z4032 u23 23),Z804⟩,⟨(R u18 Z1297 18),Z3223,(R Z4132 u109 109),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1942 98),Z3823,(R u65 Z238 65)⟩,⟨Z618,Z2266,Z3962,Z618⟩,⟨(R u82 (R u65 Z864 65) 82),Z2753,Z4051,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1447,Z3434,Z4160,Z1447⟩⟩,⟨⟨Z340,(R u56 Z2028 56),Z3866,Z340⟩,⟨Z671,Z2333,Z3980,Z671⟩,⟨Z969,Z2965,(R Z4083 u109 109),Z969⟩,⟨Z1535,Z3559,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 Z1739 98),Z3680,(R u65 Z26 65)⟩,⟨(R u65 Z447 65),(R u98 Z2157 98),Z3918,(R u65 Z447 65)⟩,⟨(R (R Z776 u95 95) u111 111),Z2488,(R Z4018 u23 23),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u63 (R u61 Z3125 61) 63),Z4117,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z128 65),Z1854,Z3762,(R u65 Z128 65)⟩,⟨Z544,Z2235,(R Z3943 u23 23),Z544⟩,⟨Z810,(R u56 Z2652 56),Z4037,Z810⟩,⟨(R u82 Z1332 82),(R (R Z3227 u125 125) u128 128),Z4139,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1982 u47 47) u55 55),Z3830,(R Z298 u66 66)⟩,⟨Z622,Z2273,Z3967,Z622⟩,⟨(R u82 Z906 82),(R Z2802 u120 120),(R Z4055 u109 109),(R u82 Z906 82)⟩,⟨Z1478,Z3463,Z4167,Z1478⟩⟩,⟨⟨Z345,Z2052,(R Z3895 u8 8),Z345⟩,⟨Z719,Z2369,Z3984,Z719⟩,⟨(R Z1021 u88 88),Z3015,Z4090,(R Z1021 u88 88)⟩,⟨(R Z1552 u96 96),Z3575,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1763,Z3706,(R u65 Z30 65)⟩,⟨Z472,Z2170,Z3923,Z472⟩,⟨Z781,(R u34 (R u18 Z2551 18) 34),(R Z4023 u23 23),Z781⟩,⟨Z1262,(R u63 (R u61 Z3135 61) 63),Z4122,Z1262⟩⟩,⟨⟨Z173,Z1894,Z3773,Z173⟩,⟨Z562,Z2252,Z3950,Z562⟩,⟨Z818,Z2700,Z4041,Z818⟩,⟨(R (R Z1366 u31 31) u59 59),Z3324,Z4147,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z329,(R (R Z2008 u111 111) u119 119),Z3849,Z329⟩,⟨Z646,(R u61 Z2286 61),(R Z3971 u109 109),Z646⟩,⟨Z917,(R u61 Z2918 61),Z4059,Z917⟩,⟨(R (R Z1496 u95 95) u125 125),Z3488,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z400 u88 88),Z2064,(R (R Z3900 u8 8) u23 23),(R Z400 u88 88)⟩,⟨Z724,Z2375,Z3992,Z724⟩,⟨Z1058,(R u127 (R u123 Z3055 123) 127),Z4097,Z1058⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3613,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1796,Z3722,(R u1 Z99 1)⟩,⟨Z518,(R (R Z2195 u47 47) u59 59),(R Z3930 u109 109),Z518⟩,⟨(R u32 Z789 32),(R u98 (R u82 Z2577 82) 98),(R Z4027 u23 23),(R u32 Z789 32)⟩,⟨Z1280,(R u63 (R u61 Z3139 61) 63),(R Z4127 u109 109),Z1280⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1922 34),Z3789,(R u65 Z231 65)⟩,⟨Z603,Z2257,Z3956,Z603⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2747 u119 119) u125 125),Z4045,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u32 Z1400 32),Z3335,Z4155,(R u32 Z1400 32)⟩⟩,⟨⟨Z333,(R u56 Z2014 56),Z3861,Z333⟩,⟨Z656,Z2329,Z3975,Z656⟩,⟨Z949,(R u123 Z2942 123),Z4064,Z949⟩,⟨(R u32 Z1503 32),Z3496,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨(R u1 Z414 1),Z2100,(R Z3905 u8 8),(R u1 Z414 1)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2458 u47 47) u64 64),(R Z3998 u109 109),(R (R Z750 u31 31) u47 47)⟩,⟨Z1069,(R u127 (R u123 Z3062 123) 127),(R Z4104 u109 109),Z1069⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3618,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1731 98),Z3639,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z437 65),(R u98 Z2145 98),(R Z3913 u8 8),(R u65 Z437 65)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2484 u111 111) u128 128),Z4012,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z3094 u59 59) u64 64),(R Z4114 u109 109),(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨(R u65 Z125 65),(R u98 Z1827 98),Z3758,(R u65 Z125 65)⟩,⟨Z539,Z2230,Z3939,Z539⟩,⟨Z805,(R (R Z2616 u55 55) u59 59),(R Z4033 u23 23),Z805⟩,⟨(R u18 Z1303 18),(R (R Z3224 u125 125) u128 128),Z4135,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1943 98),Z3826,(R u65 Z239 65)⟩,⟨Z619,Z2267,(R Z3963 u23 23),Z619⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2778 u22 22),Z4052,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u61 Z1454 61),Z3439,Z4161,(R u61 Z1454 61)⟩⟩,⟨⟨Z342,Z2039,Z3868,Z342⟩,⟨Z701,Z2338,(R Z3981 u23 23),Z701⟩,⟨(R u82 Z998 82),Z2977,(R Z4084 u109 109),(R u82 Z998 82)⟩,⟨Z1536,Z3560,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1740 98),Z3683,(R u65 Z27 65)⟩,⟨(R u65 Z449 65),(R u98 Z2158 98),Z3919,(R u65 Z449 65)⟩,⟨Z777,Z2513,(R Z4020 u23 23),Z777⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 (R u61 Z3126 61) 63),Z4118,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),Z1866,Z3763,(R u65 Z129 65)⟩,⟨Z550,Z2240,Z3944,Z550⟩,⟨Z812,(R u56 Z2653 56),Z4038,Z812⟩,⟨Z1341,(R Z3228 u125 125),Z4140,Z1341⟩⟩,⟨⟨Z300,(R (R Z1983 u47 47) u55 55),Z3831,Z300⟩,⟨Z628,(R u61 Z2282 61),Z3968,Z628⟩,⟨(R u82 Z907 82),(R Z2805 u120 120),Z4056,(R u82 Z907 82)⟩,⟨Z1479,Z3464,Z1479,Z1479⟩⟩,⟨⟨Z346,Z2055,(R Z3896 u8 8),Z346⟩,⟨Z720,Z2370,Z3985,Z720⟩,⟨Z1051,(R u127 (R u123 Z3045 123) 127),Z4091,Z1051⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3578,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1768,Z3716,(R u65 Z31 65)⟩,⟨Z486,Z2179,Z3924,Z486⟩,⟨(R u32 Z783 32),(R u34 (R u18 Z2557 18) 34),(R (R Z4024 u23 23) u109 109),(R u32 Z783 32)⟩,⟨Z1268,(R u63 (R u61 Z3136 61) 63),(R Z4124 u109 109),Z1268⟩⟩,⟨⟨Z184,(R Z1900 u109 109),Z3774,Z184⟩,⟨Z565,Z2253,(R Z3951 u109 109),Z565⟩,⟨Z821,Z2732,Z4042,Z821⟩,⟨(R u123 Z1383 123),Z3325,Z4148,(R u123 Z1383 123)⟩⟩,⟨⟨Z330,(R (R Z2009 u111 111) u119 119),Z3854,Z330⟩,⟨Z647,(R u61 Z2293 61),Z3972,Z647⟩,⟨(R (R Z938 u20 20) u23 23),(R u61 Z2919 61),Z4060,(R (R Z938 u20 20) u23 23)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3489,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z401,Z2065,(R Z3901 u8 8),Z401⟩,⟨(R (R Z747 u31 31) u47 47),Z2435,Z3995,(R (R Z747 u31 31) u47 47)⟩,⟨Z1063,(R u127 (R u123 Z3056 123) 127),Z4098,Z1063⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3614,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1799,Z3724,(R u1 Z100 1)⟩,⟨Z519,(R (R Z2196 u47 47) u59 59),Z3931,Z519⟩,⟨Z790,(R u98 (R u82 Z2586 82) 98),(R Z4028 u23 23),Z790⟩,⟨Z1282,(R u63 (R u61 Z3140 61) 63),(R Z4128 u109 109),Z1282⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1932 98),Z3791,(R u65 Z232 65)⟩,⟨Z612,Z2258,Z3958,Z612⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2748 u119 119) u125 125),Z4047,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 Z1401 32),Z3337,Z4156,(R u32 Z1401 32)⟩⟩,⟨⟨Z334,(R u56 Z2017 56),Z3862,Z334⟩,⟨Z658,Z2330,Z3976,Z658⟩,⟨Z950,(R u123 Z2952 123),Z4079,Z950⟩,⟨(R u32 Z1512 32),Z3500,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨(R u1 Z420 1),Z2117,(R Z3907 u8 8),(R u1 Z420 1)⟩,⟨Z752,(R (R Z2459 u47 47) u64 64),Z4000,Z752⟩,⟨Z1070,(R u127 (R u123 Z3063 123) 127),Z4105,Z1070⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3619,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1735 98),Z3642,(R u65 Z24 65)⟩,⟨(R u65 Z443 65),(R u98 Z2148 98),(R Z3915 u8 8),(R u65 Z443 65)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2485 u111 111) u128 128),Z4014,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z3096 u59 59) u64 64),Z4115,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z1836 98),Z3760,(R u65 Z126 65)⟩,⟨Z541,Z2231,Z3940,Z541⟩,⟨Z807,(R (R Z2619 u55 55) u59 59),Z4034,Z807⟩,⟨(R u82 Z1319 82),(R (R Z3225 u125 125) u128 128),Z4136,(R u82 Z1319 82)⟩⟩,⟨⟨Z275,(R u98 Z1948 98),Z3828,Z275⟩,⟨Z620,Z2268,Z3964,Z620⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2787,Z4053,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩,⟨(R u61 Z1457 61),Z3460,Z4165,(R u61 Z1457 61)⟩⟩,⟨⟨Z343,Z2042,Z3875,Z343⟩,⟨Z704,Z2367,(R Z3982 u23 23),Z704⟩,⟨(R u82 Z999 82),Z2990,Z4085,(R u82 Z999 82)⟩,⟨Z1545,Z3561,Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 (R Z1745 u66 66) 98),Z3684,(R u65 Z28 65)⟩,⟨(R u65 Z450 65),(R u98 Z2160 98),Z3921,(R u65 Z450 65)⟩,⟨Z778,Z2537,(R Z4021 u23 23),Z778⟩,⟨Z1235,(R u63 (R u61 Z3127 61) 63),Z4119,Z1235⟩⟩,⟨⟨(R u65 Z130 65),Z1867,Z3764,(R u65 Z130 65)⟩,⟨Z551,Z2242,Z3945,Z551⟩,⟨Z814,Z2655,Z4039,Z814⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z3229 u128 128),Z4143,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z318,(R (R Z1984 u47 47) u55 55),Z3842,Z318⟩,⟨Z634,Z2283,Z3969,Z634⟩,⟨(R u82 Z910 82),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4057,(R u82 Z910 82)⟩,⟨Z1490,Z3465,Z1490,Z1490⟩⟩,⟨⟨Z348,(R Z2060 u120 120),(R Z3897 u8 8),Z348⟩,⟨Z721,Z2371,Z3986,Z721⟩,⟨Z1053,(R u127 (R u123 Z3049 123) 127),Z4093,Z1053⟩,⟨Z1659,Z3579,Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1769,Z3719,(R u65 Z32 65)⟩,⟨Z497,(R (R Z2191 u47 47) u59 59),Z3927,Z497⟩,⟨Z784,(R u34 (R u18 Z2560 18) 34),(R Z4025 u23 23),Z784⟩,⟨Z1273,(R u63 (R u61 Z3137 61) 63),(R Z4125 u109 109),Z1273⟩⟩,⟨⟨Z185,(R Z1903 u109 109),Z3784,Z185⟩,⟨Z588,Z2254,Z3952,Z588⟩,⟨(R Z824 u96 96),Z2733,Z4043,(R Z824 u96 96)⟩,⟨(R Z1388 u95 95),Z3328,Z4150,(R Z1388 u95 95)⟩⟩,⟨⟨Z331,(R (R Z2010 u111 111) u119 119),Z3858,Z331⟩,⟨Z650,(R u61 Z2295 61),Z3973,Z650⟩,⟨(R (R Z940 u20 20) u23 23),(R u123 Z2940 123),Z4062,(R (R Z940 u20 20) u23 23)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3493,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z402 u88 88),Z2077,(R Z3902 u8 8),(R Z402 u88 88)⟩,⟨(R (R Z748 u31 31) u47 47),Z2448,Z3996,(R (R Z748 u31 31) u47 47)⟩,⟨Z1064,(R u127 (R u123 Z3057 123) 127),Z4099,Z1064⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3616,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 Z1800 34),Z3735,(R u1 Z102 1)⟩,⟨Z521,Z2223,Z3935,Z521⟩,⟨(R u32 Z793 32),(R u98 (R u82 Z2587 82) 98),(R Z4029 u23 23),(R u32 Z793 32)⟩,⟨Z1285,Z3177,(R Z4130 u109 109),Z1285⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1936 98),Z3813,(R u65 Z233 65)⟩,⟨Z613,Z2262,Z3959,Z613⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2750 u119 119) u125 125),Z4048,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1404,Z3339,Z4157,Z1404⟩⟩,⟨⟨Z335,(R u56 Z2019 56),Z3863,Z335⟩,⟨(R Z666 u109 109),Z2331,Z3978,(R Z666 u109 109)⟩,⟨Z962,(R u123 Z2953 123),Z4081,Z962⟩,⟨(R Z1525 u22 22),Z3506,(R Z1525 u22 22),(R Z1525 u22 22)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z2125 34),(R (R Z3908 u8 8) u109 109),(R u1 Z421 1)⟩,⟨Z761,(R (R Z2460 u47 47) u64 64),Z4005,Z761⟩,⟨Z1072,(R u123 Z3068 123),Z4109,Z1072⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3620,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1736 98),Z3649,(R u65 Z25 65)⟩,⟨(R u65 Z446 65),(R u98 Z2154 98),(R Z3916 u8 8),(R u65 Z446 65)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2486 u111 111) u128 128),(R Z4017 u23 23),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z3123 u128 128),Z4116,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z127 65),Z1852,Z3761,(R u65 Z127 65)⟩,⟨Z543,Z2233,Z3942,Z543⟩,⟨Z808,(R (R Z2620 u55 55) u59 59),Z4036,Z808⟩,⟨(R u82 Z1323 82),(R (R Z3226 u125 125) u128 128),Z4138,(R u82 Z1323 82)⟩⟩,⟨⟨Z287,(R (R Z1979 u47 47) u55 55),Z3829,Z287⟩,⟨Z621,Z2269,Z3965,Z621⟩,⟨(R u82 Z901 82),Z2788,Z4054,(R u82 Z901 82)⟩,⟨(R u61 Z1466 61),Z3462,Z4166,(R u61 Z1466 61)⟩⟩,⟨⟨Z344,Z2046,Z3881,Z344⟩,⟨Z706,Z2368,Z3983,Z706⟩,⟨(R u82 Z1000 82),Z2997,Z4086,(R u82 Z1000 82)⟩,⟨Z1546,Z3572,Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1746,Z3686,(R u65 Z29 65)⟩,⟨Z460,Z2166,(R Z3922 u23 23),Z460⟩,⟨(R u32 Z780 32),Z2538,(R Z4022 u23 23),(R u32 Z780 32)⟩,⟨Z1260,(R u63 (R u61 Z3128 61) 63),Z4121,Z1260⟩⟩,⟨⟨Z172,Z1881,Z3765,Z172⟩,⟨Z556,Z2250,Z3948,Z556⟩,⟨Z816,(R Z2694 u120 120),(R Z4040 u109 109),Z816⟩,⟨(R (R Z1364 u31 31) u59 59),Z3317,Z4144,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z328,(R (R Z2005 u111 111) u119 119),Z3848,Z328⟩,⟨Z645,(R u61 Z2284 61),Z3970,Z645⟩,⟨(R u82 (R Z916 u66 66) 82),Z2912,Z4058,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3467,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z383,(R Z2063 u120 120),(R Z3899 u8 8),Z383⟩,⟨Z723,Z2374,Z3991,Z723⟩,⟨Z1057,(R u127 (R u123 Z3051 123) 127),Z4094,Z1057⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3602,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1791,Z3721,(R (R u65 Z34 65) u66 66)⟩,⟨Z512,(R (R Z2193 u47 47) u59 59),Z3929,Z512⟩,⟨(R u32 Z787 32),(R u34 (R u18 Z2561 18) 34),(R Z4026 u23 23),(R u32 Z787 32)⟩,⟨Z1274,(R u63 (R u61 Z3138 61) 63),(R Z4126 u109 109),Z1274⟩⟩,⟨⟨(R u1 Z205 1),Z1905,Z3787,(R u1 Z205 1)⟩,⟨Z602,Z2255,Z3954,Z602⟩,⟨(R u18 (R u1 Z833 1) 18),Z2736,Z4044,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1398,Z3333,Z4153,Z1398⟩⟩,⟨⟨Z332,Z2011,Z3860,Z332⟩,⟨Z652,(R Z2298 u47 47),Z3974,Z652⟩,⟨Z948,(R u123 Z2941 123),Z4063,Z948⟩,⟨Z1500,Z3495,Z1500,Z1500⟩⟩,⟨⟨(R Z404 u88 88),Z2089,(R Z3904 u8 8),(R Z404 u88 88)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2456 u47 47) u64 64),(R Z3997 u109 109),(R (R Z749 u31 31) u47 47)⟩,⟨Z1065,(R u127 (R u123 Z3061 123) 127),Z4100,Z1065⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3617,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 Z1810 34),Z3741,(R u1 Z104 1)⟩,⟨Z522,Z2226,Z3937,Z522⟩,⟨(R u32 Z796 32),Z2604,(R Z4031 u23 23),(R u32 Z796 32)⟩,⟨(R u18 Z1293 18),Z3221,(R Z4131 u109 109),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1937 98),Z3817,(R u65 Z237 65)⟩,⟨Z615,Z2265,Z3960,Z615⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2752 u119 119) u125 125),Z4049,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u32 Z1413 32),Z3341,Z4159,(R u32 Z1413 32)⟩⟩,⟨⟨Z336,(R u56 Z2025 56),Z3864,Z336⟩,⟨(R Z669 u109 109),Z2332,Z3979,(R Z669 u109 109)⟩,⟨Z967,(R Z2963 u125 125),Z4082,Z967⟩,⟨Z1533,Z3553,Z1533,Z1533⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z2131 34),(R Z3909 u8 8),(R u1 Z423 1)⟩,⟨(R Z771 u95 95),(R (R Z2482 u111 111) u128 128),Z4007,(R Z771 u95 95)⟩,⟨(R u82 Z1109 82),(R (R Z3092 u59 59) u64 64),Z4111,(R u82 Z1109 82)⟩,⟨(R u34 Z1723 34),Z3632,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2575639 ok2575639)
