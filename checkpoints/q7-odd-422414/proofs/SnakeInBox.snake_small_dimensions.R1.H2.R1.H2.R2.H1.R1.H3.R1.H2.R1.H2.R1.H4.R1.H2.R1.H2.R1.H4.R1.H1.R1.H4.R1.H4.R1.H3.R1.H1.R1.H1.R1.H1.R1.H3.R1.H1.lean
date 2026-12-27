import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12685058227) (lf 15638257831) (lf 138552290541646)) (node (lf 936828446616682632) (lf 1745097) (lf 132506990543024) (lf 936828446616682632)) (node (lf 102815008776331) (lf 114363102445710) (lf 139104664527069) (lf 102815008776331)) (node (lf 102816082665643) (lf 136904298930389) (lf 86871887822876) (lf 102816082665643))) (node (node (lf 84122371432583) (lf 12282388631) (lf 1925227) (lf 138553901154406)) (node (lf 117108257235091) (lf 963883583378350214) (lf 2007157) (lf 117108257235091)) (node (lf 3468267126628559306766) (lf 132506252353741) (lf 909407) (lf 3468267126628559306766)) (node (lf 11611234445) (lf 8389402717) (lf 126454441230366) (lf 11611234445))) (node (node (lf 86321394720907) (lf 1531963) (lf 132507057873101) (lf 86321394720907)) (node (lf 118207768879251) (lf 7181295691) (lf 1990839) (lf 118207768879251)) (node (lf 53328528744465) (lf 14564368595) (lf 3350935) (lf 53328528744465)) (node (lf 96768768688294) (lf 778327) (lf 113261912113206) (lf 96768768688294))) (node (node (lf 113809185431687) (lf 103916399599773) (lf 7449927759) (lf 113809185431687)) (node (lf 828746454143238280) (lf 15906611405) (lf 136905641238713) (lf 828746454143238280)) (node (lf 1035923583082487942) (lf 14430036119) (lf 136349106503696) (lf 1035923583082487942)) (node (lf 1080961229026328720) (lf 123709823844560) (lf 136351925076026) (lf 1080961229026328720)))) (node (node (node (lf 9799024774) (lf 16443187381) (lf 15503777959) (lf 131955757547606)) (node (lf 10134659219) (lf 56630687948871) (lf 67627817787443) (lf 10134659219)) (node (lf 1286173) (lf 53331750412305) (lf 139104597410012) (lf 1286173)) (node (lf 129205167038635) (lf 123709622395033) (lf 123155772080156) (lf 129205167038635))) (node (node (lf 110512261177481) (lf 66524279136309) (lf 130307900137643) (lf 138554169589866)) (node (lf 117110136316053) (lf 14027399367) (lf 139104664576181) (lf 117110136316053)) (node (lf 10671571086) (lf 123709085524113) (lf 8658067577) (lf 10671571086)) (node (lf 15906250925) (lf 139103322218709) (lf 136350046027806) (lf 15906250925))) (node (node (lf 112710479126669) (lf 103916399583387) (lf 139104396091597) (lf 112710479126669)) (node (lf 118207768879239) (lf 129206375243915) (lf 1117025763931635894) (lf 118207768879239)) (node (lf 1482921) (lf 16443449557) (lf 3162467) (lf 1482921)) (node (lf 96218677297294) (lf 6376054815) (lf 128655075131446) (lf 96218677297294))) (node (node (lf 96217938911371) (lf 139100905906333) (lf 62129856946257) (lf 96217938911371)) (node (lf 972878684850667656) (lf 61028197556239) (lf 1024123) (lf 972878684850667656)) (node (lf 11342766217) (lf 53332287348761) (lf 95667712540696) (lf 11342766217)) (node (lf 63225878470707) (lf 133606435250403) (lf 1835104) (lf 63225878470707)))) (node (node (node (lf 13355786375) (lf 279253966913945638) (lf 136905372803303) (lf 131956428636256)) (node (lf 12013723795) (lf 113812943986823) (lf 549502933931933746) (lf 12013723795)) (node (lf 990878240020267148) (lf 132505178595533) (lf 1139544861982818492) (lf 990878240020267148)) (node (lf 129205167022219) (lf 9150562459341049888920) (lf 136349911810076) (lf 129205167022219))) (node (node (lf 13624254603) (lf 136901614297269) (lf 1062978719843958954) (lf 138555109113976)) (node (lf 30238650343447) (lf 14564335817) (lf 1135043461982863540) (lf 30238650343447)) (node (lf 18144022470673) (lf 8855378520966094717072) (lf 8658034785) (lf 18144022470673)) (node (lf 1433647) (lf 139103322218653) (lf 117659421818926) (lf 1433647))) (node (node (lf 43432789811215) (lf 103366643761306) (lf 1135039063399170220) (lf 43432789811215)) (node (lf 100615985488007) (lf 1679437) (lf 576527280542253112) (lf 100615985488007)) (node (lf 56628540203047) (lf 16443416725) (lf 3187075) (lf 56628540203047)) (node (lf 97318524526737) (lf 4722803383716721393696) (lf 1523770) (lf 97318524526737))) (node (node (lf 113810124955783) (lf 4228341815) (lf 4722875450107657584688) (lf 113810124955783)) (node (lf 3959660571) (lf 4058707078016750108686) (lf 8255332411) (lf 3959660571)) (node (lf 15637815465) (lf 136903762043093) (lf 113259898847256) (lf 15637815465)) (node (lf 133603213615283) (lf 1892455) (lf 1982578) (lf 133603213615283)))) (node (node (node (lf 11208417415) (lf 101717107957927) (lf 136905372803241) (lf 128658296356966)) (node (lf 14161436819) (lf 127008023109831) (lf 16443662515) (lf 14161436819)) (node (lf 990895282651824268) (lf 114912858284177) (lf 1056863) (lf 990895282651824268)) (node (lf 1053944578930204810) (lf 549490837760327706) (lf 1294366) (lf 1053944578930204810))) (node (node (lf 11476885643) (lf 136901614182553) (lf 68727060930667) (lf 11476885643)) (node (lf 47830836371463) (lf 14564270217) (lf 2040023) (lf 47830836371463)) (node (lf 53328528793617) (lf 118211795902611) (lf 3326211) (lf 53328528793617)) (node (lf 4058562945784431820814) (lf 1008927826794610844) (lf 131953073193006) (lf 4058562945784431820814))) (node (node (lf 96216999387275) (lf 68723570860077) (lf 7584210991) (lf 96216999387275)) (node (lf 7896026202252887867526) (lf 15906480331) (lf 16712114361) (lf 7896026202252887867526)) (node (lf 100617059360903) (lf 423386749323493398) (lf 1179664) (lf 100617059360903)) (node (lf 132503030849681) (lf 123709823844560) (lf 126456320278586) (lf 132503030849681))) (node (node (lf 7600842263877932630150) (lf 4228309023) (lf 132506789224625) (lf 7600842263877932630150)) (node (lf 102815008792731) (lf 113813078204559) (lf 2072701) (lf 102815008792731)) (node (lf 1400875) (lf 123709622509721) (lf 128653061865496) (lf 1400875)) (node (lf 837769598330101906) (lf 495452590436827174) (lf 126457662455886) (lf 837769598330101906))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 128108608413863) (lf 123159664394326)) (node (lf 936845489248256140) (lf 1745101) (lf 132506722107568) (lf 936845489248256140)) (node (lf 711654513434574986) (lf 113813011087502) (lf 139104664527037) (lf 711654513434574986)) (node (lf 96218878664843) (lf 123709622493337) (lf 100066027552796) (lf 96218878664843))) (node (node (lf 110511187370119) (lf 12282290327) (lf 4501501009324950700106) (lf 131957099724906)) (node (lf 99516339626131) (lf 1035941177416278150) (lf 68727597867123) (lf 99516339626131)) (node (lf 3468267126628559273998) (lf 123709085556881) (lf 909375) (lf 3468267126628559273998)) (node (lf 15906218155) (lf 6510321693) (lf 128653464518686) (lf 15906218155))) (node (node (lf 112709673787531) (lf 4501284810151336230938) (lf 132507057873069) (lf 112709673787531)) (node (lf 87421443301511) (lf 12175328513094859710474) (lf 1892567) (lf 87421443301511)) (node (lf 10625756950164750401552) (lf 14832804051) (lf 3293509) (lf 10625756950164750401552)) (node (lf 792729753094504590) (lf 778319) (lf 117659958689846) (lf 792729753094504590))) (node (node (lf 96217938927759) (lf 139100906021037) (lf 7449927727) (lf 96217938927759)) (node (lf 972861642219094152) (lf 1695823) (lf 1121530463204868280) (lf 972861642219094152)) (node (lf 1035927981128999046) (lf 972895731106496662) (lf 138548129792016) (lf 1035927981128999046)) (node (lf 1080961229026295952) (lf 1859683) (lf 138550948364346) (lf 1080961229026295952)))) (node (node (node (lf 9597689991) (lf 12685058197) (lf 1044962122311188646) (lf 136353804124246)) (node (lf 10403094675) (lf 56630151012359) (lf 64329148555347) (lf 10403094675)) (node (lf 103914386186389) (lf 62127843434513) (lf 139104597409980) (lf 103914386186389)) (node (lf 102816082649227) (lf 136904298930329) (lf 126454307012636) (lf 102816082649227))) (node (node (lf 900812294115631238) (lf 66524279136297) (lf 129207851638955) (lf 136355548954736)) (node (lf 954862087250813074) (lf 14564270279) (lf 139104933028053) (lf 954862087250813074)) (node (lf 10671538318) (lf 132505178546321) (lf 8658067569) (lf 10671538318)) (node (lf 12684992653) (lf 123709890928797) (lf 138549069316126) (lf 12684992653))) (node (node (lf 918828891648401546) (lf 846779546229620890) (lf 139104396091565) (lf 918828891648401546)) (node (lf 118209782161559) (lf 129206509461643) (lf 2039929) (lf 118209782161559)) (node (lf 1482925) (lf 14564368533) (lf 3342691) (lf 1482925)) (node (lf 1450033) (lf 6375989279) (lf 131953610063926) (lf 1450033))) (node (node (lf 113810124955787) (lf 851282596235411612) (lf 62129856913489) (lf 113810124955787)) (node (lf 972878684850651272) (lf 4058707078566841499718) (lf 8389615675) (lf 972878684850651272)) (node (lf 15637749927) (lf 66526426882073) (lf 100065759117336) (lf 15637749927)) (node (lf 63225878437907) (lf 15705358563) (lf 1884262) (lf 63225878437907)))) (node (node (node (lf 10134610055) (lf 279253966913945622) (lf 132506789404873) (lf 133055940280416)) (node (lf 14161207443) (lf 127008023060679) (lf 549502933931802674) (lf 14161207443)) (node (lf 990895282651873428) (lf 114912858316945) (lf 1139544861982818492) (lf 990895282651873428)) (node (lf 837765199746654346) (lf 8255152211) (lf 138548935098396) (lf 837765199746654346))) (node (node (lf 10403045515) (lf 101717107875993) (lf 129758144315562) (lf 10403045515)) (node (lf 47830836387863) (lf 15638077641) (lf 1117027414004367540) (lf 47830836387863)) (node (lf 53328528793629) (lf 7718215763) (lf 8657969249) (lf 53328528793629)) (node (lf 34637770711055) (lf 139103053717661) (lf 123156980039726) (lf 34637770711055))) (node (node (lf 43433863553039) (lf 846779546229620890) (lf 7584211051) (lf 43433863553039)) (node (lf 118208171532423) (lf 7315529805) (lf 576527279736946744) (lf 118208171532423)) (node (lf 100617059377319) (lf 1761367) (lf 83572547584016) (lf 100617059377319)) (node (lf 132503030849709) (lf 4722803383716721328160) (lf 113262180548666) (lf 132503030849709))) (node (node (lf 113811198697607) (lf 4228341807) (lf 132507057856721) (lf 113811198697607)) (node (lf 3959676955) (lf 114912858300615) (lf 1007723) (lf 3959676955)) (node (lf 12416524425) (lf 119311441764505) (lf 117657945423896) (lf 12416524425)) (node (lf 102816619585683) (lf 495453140528414790) (lf 2031736) (lf 102816619585683)))) (node (node (node (lf 13355901063) (lf 12416639155) (lf 132506789159081) (lf 131956831289446)) (node (lf 7748434236364146507923) (lf 118211393151111) (lf 134706483716275) (lf 7748434236364146507923)) (node (lf 1302559) (lf 132506252353743) (lf 1056831) (lf 1302559)) (node (lf 7315234859) (lf 549490837089239066) (lf 113260301500446) (lf 7315234859))) (node (node (lf 13624369291) (lf 1116994424628740264) (lf 13429734148749316948012) (lf 13624369291)) (node (lf 47832447049751) (lf 15638012041) (lf 2039991) (lf 47832447049751)) (node (lf 18143888220177) (lf 133055269994707) (lf 3350935) (lf 18143888220177)) (node (lf 97318524510375) (lf 1135028616360984732) (lf 136351119769646) (lf 97318524510375))) (node (node (lf 113809185431691) (lf 68723570860061) (lf 7449960551) (lf 113809185431691)) (node (lf 7896026205551422750854) (lf 14832771277) (lf 16712016089) (lf 7896026205551422750854)) (node (lf 127005875364007) (lf 423386199232135190) (lf 113259361976336) (lf 127005875364007)) (node (lf 132503030833297) (lf 15101296856) (lf 128655343566906) (lf 132503030833297))) (node (node (lf 7600842271574514024582) (lf 4228243487) (lf 132506990739664) (lf 7600842271574514024582)) (node (lf 102814874558611) (lf 114363102478534) (lf 4722929499901061333084) (lf 102814874558611)) (node (lf 58827831877675) (lf 136903762043081) (lf 131951596797976) (lf 58827831877675)) (node (lf 1089971177462849682) (lf 128108608643271) (lf 128656685744206) (lf 1089971177462849682))))) (node (node (node (node (lf 1204359) (lf 12685090997) (lf 15504007335) (lf 126458199326806)) (node (lf 936845489248256136) (lf 14228750536) (lf 1085497268139327664) (lf 936845489248256136)) (node (lf 837755303000948874) (lf 1712209) (lf 139104664395965) (lf 837755303000948874)) (node (lf 129204361732267) (lf 136903762026649) (lf 102265050841116) (lf 129204361732267))) (node (node (lf 92919001391241) (lf 828762948696850582) (lf 4501501009324950700074) (lf 133056611369066)) (node (lf 99516339658901) (lf 1035945575462789254) (lf 139104933028083) (lf 99516339658901)) (node (lf 3468267126078467915790) (lf 132505178579089) (lf 778303) (lf 3468267126078467915790)) (node (lf 12685025453) (lf 8389369885) (lf 131951999451166) (lf 12685025453))) (node (node (lf 112710479093899) (lf 4501284809600976371738) (lf 139104127639757) (lf 112710479093899)) (node (lf 100615985504407) (lf 129206509478091) (lf 1892535) (lf 100615985504407)) (node (lf 160532187676712) (lf 14295916693) (lf 3342667) (lf 160532187676712)) (node (lf 96768768688270) (lf 778271) (lf 123157516910646) (lf 96768768688270))) (node (node (lf 113810124972175) (lf 139100906021021) (lf 7449731119) (lf 113810124972175)) (node (lf 972878684850667668) (lf 44535523139655) (lf 8389615731) (lf 972878684850667668)) (node (lf 11879653543) (lf 1777753) (lf 85772107743256) (lf 11879653543)) (node (lf 1080961228892078224) (lf 63229100089443) (lf 1687630) (lf 1080961228892078224)))) (node (node (node (lf 10134560903) (lf 16443220149) (lf 1908841) (lf 126458870415456)) (node (lf 12013707411) (lf 118211393167559) (lf 67627683438675) (lf 12013707411)) (node (lf 121506572181645) (lf 62128917192721) (lf 139104597278908) (lf 121506572181645)) (node (lf 129205167055019) (lf 136903761928345) (lf 128653330300956) (lf 129205167055019))) (node (node (lf 900812294652502150) (lf 66524279136281) (lf 129758144512202) (lf 138554572243056)) (node (lf 954862087519248530) (lf 15638012103) (lf 139104933028021) (lf 954862087519248530)) (node (lf 87421510402190) (lf 132506252353681) (lf 8658067553) (lf 87421510402190)) (node (lf 15906349229) (lf 139103322218701) (lf 100067235512366) (lf 15906349229))) (node (node (lf 1171471) (lf 103366643826858) (lf 1080994218401956012) (lf 1171471)) (node (lf 100615985488019) (lf 113263389532298) (lf 576527280542384216) (lf 100615985488019)) (node (lf 12081004712) (lf 16443482325) (lf 3178861) (lf 12081004712)) (node (lf 62125695688749) (lf 1843297) (lf 136351656640566) (lf 62125695688749))) (node (node (lf 113811198697611) (lf 1135011022429913260) (lf 4722875450107926216752) (lf 113811198697611)) (node (lf 1269787) (lf 4058707078566841499662) (lf 8255332459) (lf 1269787)) (node (lf 12416589993) (lf 66526963769369) (lf 102264782405656) (lf 12416589993)) (node (lf 102816619602099) (lf 16242229475) (lf 1917034) (lf 102816619602099)))) (node (node (node (lf 11208351879) (lf 279253966913847318) (lf 132506789404841) (lf 136354475212896)) (node (lf 12013756563) (lf 118210990497927) (lf 549502383035138098) (lf 12013756563)) (node (lf 990895282651873420) (lf 123709085573321) (lf 1056891) (lf 990895282651873420)) (node (lf 1053944579064430763) (lf 549490837760393290) (lf 100066161770526) (lf 1053944579064430763))) (node (node (lf 11476787339) (lf 136901614297241) (lf 129207784521898) (lf 11476787339)) (node (lf 47832447000599) (lf 14027399305) (lf 2040051) (lf 47832447000599)) (node (lf 18144022437905) (lf 7718232147) (lf 3162371) (lf 18144022437905)) (node (lf 4058562945784431853606) (lf 139103053652125) (lf 126455514972206) (lf 4058562945784431853606))) (node (node (lf 43433863667727) (lf 102816283967642) (lf 7584211047) (lf 43433863667727)) (node (lf 118209782210711) (lf 14027432139) (lf 16712114409) (lf 118209782210711)) (node (lf 96218610196615) (lf 423386749323591750) (lf 85771570872336) (lf 96218610196615)) (node (lf 97318524493969) (lf 4722803383716452892704) (lf 117660227125306) (lf 97318524493969))) (node (node (lf 113811198828687) (lf 4228341791) (lf 132507057856689) (lf 113811198828687)) (node (lf 87421711769747) (lf 114912858300559) (lf 8255266875) (lf 87421711769747)) (node (lf 15637881001) (lf 123709622509769) (lf 123155503644696) (lf 15637881001)) (node (lf 133603213631667) (lf 495453140528414758) (lf 2064508) (lf 133603213631667)))) (node (node (node (lf 13356032135) (lf 12416639143) (lf 1117020816129196200) (lf 133056342933606)) (node (lf 86321931657363) (lf 127007486173319) (lf 16309313715) (lf 86321931657363)) (node (lf 34636696870935) (lf 123709085573265) (lf 1007727) (lf 34636696870935)) (node (lf 11879686315) (lf 1810525) (lf 117658348077086) (lf 11879686315))) (node (node (lf 13624500363) (lf 1116994424628740248) (lf 13429788193594314162220) (lf 13624500363)) (node (lf 87421443301523) (lf 8560262142083443769480) (lf 1990887) (lf 87421443301523)) (node (lf 53328528777241) (lf 117661972979858) (lf 3178785) (lf 53328528777241)) (node (lf 97318524510351) (lf 794719) (lf 102266795671606) (lf 97318524510351))) (node (node (lf 87420906365063) (lf 103916399665309) (lf 7449960527) (lf 87420906365063)) (node (lf 1253401) (lf 15906513101) (lf 16712016057) (lf 1253401)) (node (lf 127005338427527) (lf 14564384967) (lf 123154966773776) (lf 127005338427527)) (node (lf 132503030800529) (lf 15101296848) (lf 131953878499386) (lf 132503030800529))) (node (node (lf 97316511015053) (lf 178126521466952) (lf 132506990739632) (lf 97316511015053)) (node (lf 102814874558603) (lf 936862535504150670) (lf 4722929499901061333052) (lf 102814874558603)) (node (lf 58827831894059) (lf 119311441666201) (lf 136349643374616) (lf 58827831894059)) (node (lf 1089973376486105234) (lf 128108608643239) (lf 131955220676686) (lf 1089973376486105234))))) (node (node (node (node (lf 1204363) (lf 12416622741) (lf 127008828350631) (lf 128657222615126)) (node (lf 936845489248239752) (lf 1630279) (lf 1990771) (lf 936845489248239752)) (node (lf 837756402512576650) (lf 62128917192783) (lf 139104127525053) (lf 837756402512576650)) (node (lf 102815948431499) (lf 136904298930377) (lf 1277980) (lf 102815948431499))) (node (node (lf 110511187435657) (lf 1515577) (lf 4501501008774590709802) (lf 136355146301546)) (node (lf 117108525703317) (lf 5973352521) (lf 139104664576213) (lf 117108525703317)) (node (lf 10671571094) (lf 132506252353737) (lf 576527829895462974) (lf 10671571094)) (node (lf 11879686285) (lf 68725987057693) (lf 133051511095326) (lf 11879686285))) (node (node (lf 95118293082253) (lf 103916399648939) (lf 139104127639725) (lf 95118293082253)) (node (lf 118208171548823) (lf 113813212455051) (lf 1761463) (lf 118208171548823)) (node (lf 1417385) (lf 14832836821) (lf 3318163) (lf 1417385)) (node (lf 96768768655502) (lf 6376054863) (lf 126456051843126) (lf 96768768655502))) (node (node (lf 113811198713999) (lf 139100905971869) (lf 1974385) (lf 113811198713999)) (node (lf 7969822186296669536392) (lf 61028331806795) (lf 8389615723) (lf 7969822186296669536392)) (node (lf 12416524455) (lf 66526963769431) (lf 86871619387416) (lf 12416524455)) (node (lf 1466419) (lf 194621209395299) (lf 1753174) (lf 1466419)))) (node (node (node (lf 11208302727) (lf 1499191) (lf 66528037642343) (lf 128657893703776)) (node (lf 10403111059) (lf 127007486189767) (lf 549502933931933778) (lf 10403111059)) (node (lf 846763051944411276) (lf 123709085573325) (lf 139104060407996) (lf 846763051944411276)) (node (lf 129204361715851) (lf 9150593986187843240136) (lf 131951865233436) (lf 129204361715851))) (node (node (lf 1138699) (lf 101717107974297) (lf 129758144512170) (lf 138554706460786)) (node (lf 1237015) (lf 13490512009) (lf 139104664330421) (lf 1237015)) (node (lf 18144022470681) (lf 8265082710607389065360) (lf 8658034801) (lf 18144022470681)) (node (lf 8707709976289488486540) (lf 123709890863261) (lf 1425454) (lf 8707709976289488486540))) (node (node (lf 25840603766799) (lf 103366643826842) (lf 1135037413930401964) (lf 25840603766799)) (node (lf 118208171532435) (lf 128656552321162) (lf 576527280542384184) (lf 118208171532435)) (node (lf 1368103) (lf 14832803989) (lf 3309933) (lf 1368103)) (node (lf 62125695688721) (lf 4722803383716721393744) (lf 138550679928886) (lf 62125695688721))) (node (node (lf 96217938911367) (lf 1135011022027194524) (lf 4722875450107926020144) (lf 96217938911367)) (node (lf 2080612379) (lf 4058707078566841466894) (lf 1007731) (lf 2080612379)) (node (lf 11879653513) (lf 123709622509781) (lf 1245208) (lf 11879653513)) (node (lf 102816485367955) (lf 16242262243) (lf 1966192) (lf 102816485367955)))) (node (node (node (lf 13355835527) (lf 279253416822489110) (lf 136905372803273) (lf 138553498501216)) (node (lf 14161240211) (lf 127007083520135) (lf 16443662563) (lf 14161240211)) (node (lf 8117414155484147122316) (lf 132505178595529) (lf 1056879) (lf 8117414155484147122316)) (node (lf 1053937981860438154) (lf 549490837760393242) (lf 102265185058846) (lf 1053937981860438154))) (node (node (lf 13624270987) (lf 136901614280857) (lf 1941613) (lf 13624270987)) (node (lf 47830836371475) (lf 15638143177) (lf 2040039) (lf 47830836371475)) (node (lf 53328528793625) (lf 7718199315) (lf 3187075) (lf 53328528793625)) (node (lf 4058562945784431853582) (lf 1135030266232471756) (lf 128654538260526) (lf 4058562945784431853582))) (node (node (lf 87420906365067) (lf 1548349) (lf 7584211023) (lf 87420906365067)) (node (lf 118209782145159) (lf 14832738507) (lf 16712114393) (lf 118209782145159)) (node (lf 127005338443943) (lf 423386749323591702) (lf 86871082516496) (lf 127005338443943)) (node (lf 132503030849705) (lf 123709890961617) (lf 123157785346106) (lf 132503030849705))) (node (node (lf 7600770206283894702214) (lf 4228309039) (lf 132507057660081) (lf 7600770206283894702214)) (node (lf 87421711769739) (lf 114912858267791) (lf 1007675) (lf 87421711769739)) (node (lf 8560118009301034123400) (lf 136904298930391) (lf 126454038577176) (lf 8560118009301034123400)) (node (lf 133603213598867) (lf 495453140528185382) (lf 123159127523406) (lf 133603213598867)))) (node (node (node (lf 7305658333200028598407) (lf 12282388647) (lf 1117024664621220008) (lf 136354877866086)) (node (lf 99516071190675) (lf 1035945575865450695) (lf 1099011914909499570) (lf 99516071190675)) (node (lf 3468267126628559306774) (lf 132505178595473) (lf 1007679) (lf 3468267126628559306774)) (node (lf 12684992683) (lf 6510321741) (lf 123155906297886) (lf 12684992683))) (node (node (lf 7453250302387237781643) (lf 1116994424628641944) (lf 139104396091627) (lf 7453250302387237781643)) (node (lf 100615582834835) (lf 1663051) (lf 1990871) (lf 100615582834835)) (node (lf 53328528777233) (lf 133055135768722) (lf 3326245) (lf 53328528777233)) (node (lf 96218744414351) (lf 6510338135) (lf 1490998) (lf 96218744414351))) (node (node (lf 96216999387271) (lf 139100906021045) (lf 7449960495) (lf 96216999387271)) (node (lf 84122774184073) (lf 14027432077) (lf 136905641238745) (lf 84122774184073)) (node (lf 127005875298439) (lf 14564384919) (lf 131951059927056) (lf 127005875298439)) (node (lf 797232803100295312) (lf 15101264080) (lf 133053390143546) (lf 797232803100295312))) (node (node (lf 792713258540826760) (lf 1679561) (lf 1085497268139327664) (lf 792713258540826760)) (node (lf 102815008776339) (lf 114363102478478) (lf 4722929499901061201980) (lf 102815008776339)) (node (lf 58827831861259) (lf 136903762043033) (lf 138548666662936) (lf 58827831861259)) (node (lf 12416622771) (lf 15638257863) (lf 136353267253326) (lf 12416622771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18ce2ac81cf0b5d 0x18d622a84570bf1 0xbfa31bc2b10509 0x11c231cc3030552) (w 0x11642da463b8c66 0x118c2dc45b58c36 0xbfa2dac5b508aa 0xa1231ec0670626)) (q (w 0x1154293463f86fa 0x190e16a86368c83 0xc4e18983190509 0x72218cc28706a9) (w 0x5440da4645831a 0x191e18283d4836b 0x93a324c0f50251 0x30c095464b81fe))) (q (q (w 0x193e13985ae8c9b 0x19462df82790b31 0x194e229845b0c35 0x18ea32ac0f30241) (w 0x7dc004463b881e 0x196606a812c8caf 0x196e0e280370865 0xf7a32ec43f08f5)) (q (w 0x9942e8465f8712 0xc6c1ef46618bea 0x1996063812a8cc7 0x38a333c0750251) (w 0xf7a334c379018e 0x13a42f1466b864e 0x3d407b80088cdb 0xea418a82848cdf)))) (q (q (q (w 0x19c61ed83df075a 0xf72339c29905f5 0xe0c14283ad061e 0xa1233ac6710712) (w 0x18fa33bc3ad0752 0x56c0e0463f86e6 0x19ee03580088cf3 0x179433ec30f0509)) (q (w 0x1a0613a85988cff 0x1732341c08f01b5 0x1a162e285c306ce 0x404343c06b0251) (w 0x1a2e03a81c48d13 0x722346c4e509fd 0x14ec29f468f8446 0x1a40944145828a))) (q (q (w 0x9dc080853b8b5e 0x14fe2e885bf0012 0x3fc348c0bd024d 0x14fe2e8853f0d27) (w 0x174434ac6930011 0x1a660c681c08d2f 0x40434dc0690259 0x19ee33d85e48d3b)) (q (w 0x1d434fc2770b5d 0x22350c5e50b7e 0x1a9608086a381fe 0x4b2353c18d0865) (w 0xfa421746a980ea 0x1ab629485f28d57 0x17ca357c52f0be5 0xa12358c5e90a62))))) (q (q (q (q (w 0x1ace1ee82fb05ae 0x1ad627984f70bb5 0x168a359c30f0d65 0x72235bc5a508a6) (w 0xcd42f846b982b6 0x1af623285e48d77 0x9ec2d746bf8b5e 0xf042f3427b8b32)) (q (w 0x1b0e07785888d83 0x1b16036818b0389 0x120423e82b30839 0x116c22a86228d8f) (w 0xac415b84828d93 0x188c22f85b88d97 0x116422985b68b73 0x117c30745b78b72))) (q (q (w 0xe9430b45b38b66 0x104c15e45b98b12 0x6b421946cd862e 0xa7418046cf833e) (w 0x8fc0a4823c8da3 0x8fe0f48242847b 0x1b4e18182d5059d 0x10e421246d58602)) (q (w 0x51c0a5823a8daf 0x1b6e00281048db3 0xaf236ec36d09a1 0x33c004417582ea) (w 0x81412746df81a6 0xef42f446e183fe 0x9540cf81968dc7 0x96c34646e5849e)))) (q (q (q (w 0x14dc29a80008dcf 0x14de15482a48a6b 0xc0236ec22d0db9 0x128c24946e98036) (w 0x85611682148dd7 0x14de181853705fd 0x7240e3819d0331 0x1bbe1f284268ddb)) (q (w 0xa12378c22d09a1 0x1c409546f3862e 0xe401d84348deb 0x185425186128def) (w 0xcba37cc4b9097e 0x1bee23e84810566 0x1bf601a80370869 0x71a37fc43f085d))) (q (q (w 0x6340e24701803a 0x8460f482108e07 0xfb2382c43f0a11 0xfb2383c4b7096a) (w 0x12ca384c4c1098a 0x5440dc470b8692 0x1c3e05882128e1b 0x3041b14711845a)) (q (w 0x7a410947138c7e 0x143c10685088427 0x67c0d281c48e2b 0x1c660b281c48e2f) (w 0x7240b2801902c5 0xe40e4471b838a 0x12ca38fc6ed0e3b 0x1c862878509041a)))))) (q (q (q (q (q (w 0x1132391c3170601 0x2f4004472588ee 0x5da394c0c30e4f 0x104c23d472b8572) (w 0x1cbe06781268e5b 0xf62398c34d0a1d 0x1c400447338636 0x1cde038864c8e6b)) (q (w 0x73c20684830bdd 0x8b611685f28e73 0x1cee03880190259 0x179239ec3c50b31) (w 0x10e4237473f8786 0x179418a867e8873 0x19fe12d858688df 0xa123a0c40f099d))) (q (q (w 0x1d417f4743868e 0x1794038867a8e8b 0x1d1e0a581e48cf7 0x1d261e2812b0b31) (w 0x11ec24081710839 0x1d361a482848e97 0x1d3e1b783750509 0xa123a8c3870509)) (q (w 0x128c24747538556 0xa0c35947558bea 0x1ace3a482f904fe 0x1acc3abc74f07bd) (w 0x1d2417a83c10bce 0x1d263a783628d67 0x1b8a377c6ef0bd5 0x18ec2f746b38d66)))) (q (q (q (w 0x1ace359873e8c77 0x19ec19c846f05f5 0x179c1de85e90606 0xf0c2f286b30782) (w 0xbea3acc3c50b32 0x17a43ac8749061e 0xf041de85e50bce 0x1ce23a4c6b30786)) (q (w 0x14840dc83f70396 0x17ac2df81510a4a 0x1ce61438299098e 0x1b023acc24f0ba1) (w 0x1942d785590e72 0x179417f804d0e8a 0x1cf43a486b30786 0x166417b812a8d67))) (q (q (w 0x1d241e183c50bca 0x51c0f046b38d66 0x7a424941e183c6 0x11b6207846c83c7) (w 0x18ea39cc18f0391 0x148428c831d0636 0x6c425c85f30dc6 0xf7c18284c30bd6)) (q (w 0xd7c37183c30bca 0xc0c39f435f8d66 0x1b7c034871b007a 0x130c26386b306c2) (w 0x1b0439e835f0b5e 0xd8618a867c86bf 0xbea28cc0750605 0xc9c142463b8636))))) (q (q (q (q (w 0x1ace02b81288cfb 0xe441ef82db07b5 0x4aa360c27f0506 0x7d412a46df811e) (w 0xf7415883da8dc7 0x1cfe1a485088e7b 0x17d2014c0290509 0xc341ea47498a5a)) (q (w 0x1d6e035812a861b 0x47a3aec30505d9 0xfb23afc3c90166 0xc8c1ee4407880e) (w 0xef429685268ec3 0x12fc26183ec8ec7 0x1d9e19a83968ecb 0xb84227476989ee))) (q (q (w 0x1db620884828ed7 0x1dbe0798275023d 0x1dc61c483830509 0x19f23a8c3810ea1) (w 0x3bc1cc467d8642 0x1daa3b9c4f30582 0x1dae241847b0352 0x9323bac2c1084d)) (q (w 0x134a3bbc203041a 0x15923bcc40f06da 0x7223bdc5530262 0xcc17f47198e32) (w 0x1194293477d8076 0x14e42a085448eff 0x10b2000c0010586 0xc02161c2c5088a)))) (q (q (q (w 0x2bc1ac453980ca 0x151605d83588a83 0x47a3c0c3a307a1 0xf423c1c2790176) (w 0xe741e847858742 0x2a605480e68f0f 0x4b2387c2790e1d 0x13a4293478980d6)) (q (w 0x1e3614482ea8f17 0x1e3e12d80f10485 0xbea3c8c67707b5 0x1bc23c9c2ff002e) (w 0xc6c3c946f186d6 0x1e5e1d283988f2b 0xa923ccc01b0255 0xe5a3c9c2fb0f26))) (q (q (w 0xa241aa479b81e6 0xb8416e83d88f3b 0x1e8613d85268f3f 0x1e4a3d1c4a50a11) (w 0xa141b087a5858a 0x9f62a1827c8f4f 0x150e207852f0999 0x1ea627b80f10731)) (q (w 0x10bc216803d0599 0x129c1d485088f57 0xf741a383de8f5b 0x1ec6208847a8f5f) (w 0x1b3239ac06b0e69 0x14c436e46cd851e 0x1dbe1e2876e8dbb 0xc3239cc0690e71))))))) (q (q (q (q (q (q (w 0x13a43b1430d8a66 0x14fe29f86508ec7 0x1c423d9c271042d 0xefc1ac471184f2) (w 0x1ed62748394877f 0xe5a3dbc3bd0f09 0x14c43bc47b9877a 0x15262a885488ef3)) (q (w 0x1c9213ec54704f9 0xf243c1454785ba 0x1c9629687b68aa3 0x1da22a2c3c90a89) (w 0xa1c17d47698782 0x116c160878c8f07 0x51c20e84828f1b 0x1d2c3dbc44f0352))) (q (q (w 0x1ef627985268f77 0xe6a3dfc2e10901 0x3bc2a847c18582 0x1f16224874a8f87) (w 0xb3a3dec45d0f79 0xc0417d87c7806e 0x120c0d4844e8f93 0x6b422647cb88f6)) (q (w 0xe943b947cd8a1a 0x22410580aa8ee7 0x2ae0938111022a 0x65a3b0c3af0ec1) (w 0xc2c17647cf806a 0x1d7e077875e8fa3 0x77a3e9c0bb0245 0x12042878415034a)))) (q (q (q (w 0xe5a3eac44908f6 0xa9418047d781e2 0xb3c3ecc0370006 0x149a3eec7930fb7) (w 0x2cc1ab47df89de 0x33400447e186d6 0x99428647e381a2 0x1f9e00a80088fcb)) (q (w 0x153a3f4c4a1091d 0x1e7213ec43b04fa 0x174095443b866a 0x1e7625185428a9f) (w 0x39a3f5c3e50845 0xb0417547ed8056 0xe9437347ef88ba 0x123e19a848e8dcf))) (q (q (w 0x1f3625587cd0a11 0x1fc607783a5072d 0xe523f9c20d0a1d 0xb5c21647f589de) (w 0x1fe60d2814c8fef 0xa123f5c2c10fd5 0x143c3fdc3b3076a 0x1cfe1a3873e8ffb)) (q (w 0x1ffe15682a908f5 0x200624082b308f9 0x10ba401c3e90859 0x8040fd4805892e) (w 0x202612a880784a2 0x202e15882b70cb9 0xf72406c0fd04a1 0xdbc1ed480f8cfa))))) (q (q (q (q (w 0x202c3354811901e 0x205622487209027 0x53240bc22709a5 0xb04176481984c6) (w 0x207622485089037 0xa1240fc4410859 0xa121bdc37b06e2 0x18da1c2c38d070a)) (q (w 0x11ea1c6c34705b6 0x98c28746378882 0x97c2864821888e 0x2540fd4823895a) (w 0x143a412c24d04a2 0x3a2413c44704d2 0x6740ef4829804a 0x20b633e865c9057))) (q (q (w 0x121231bc67d0c6d 0x6b4286482f83b6 0x20ce225850a9063 0x4a23c1c2bf0f05) (w 0x1e0c1ca483580ca 0xcd41aa478386aa 0xbec1558792906f 0x20ee1c685089073)) (q (w 0x2241ec2c50509 0xa1241fc06100b6 0x4407347cd8f9a 0x1e0a008c2a50036) (w 0xb1440f4783866a 0x1e0e2778782903f 0x1a32050c0a10135 0xa041dc468d8946)))) (q (q (q (w 0xf3c23484fa9083 0xb5c3a143cf8946 0x210e16582fe88d3 0xbea422c2d908f5) (w 0xc443794847858a 0x1e9613f87a48de7 0x10fc405873f0509 0x19cc3e383009093)) (q (w 0xa0c1c747c78532 0xec094438f84fe 0x2ec3b7484b8606 0x1ede16c87b6909b) (w 0x1d2a422c8450f95 0x7dc12a47b78f6e 0x213e0f3849483ef 0x26a266c4a30999))) (q (q (w 0xa0c40a485181ea 0x214e141844c902b 0xd5a42ac2910601 0x21660598857866a) (w 0x1e9a42dc0cd024d 0xaac3e4485d896e 0xaac40587c890bf 0xe8c1cc486184fe)) (q (w 0x1da6078876890c7 0xf7c1ee83870ced 0x219e26b850890cb 0x142a434c67707b9) (w 0x11cc28444a98952 0x1fd619a87f490d7 0x21b614282e108f5 0x112423d84df0a11)))))) (q (q (q (q (q (w 0x1ece0f487b290df 0x142a438c30f0ea1 0xf8c1fa48738352 0x21de27985c890eb) (w 0x21e62e4845d0b81 0x2243dc18b04a1 0x63412a487d81ea 0x220601c800890ff)) (q (w 0x10e2441c3e90869 0x64412a443988a6 0xebc1d58284910b 0x18f6162863c910f) (w 0x2226128820104a9 0x11ea445c3a30f71 0x10040e0488d89b6 0x224602f81c6911f))) (q (q (w 0x942449c1d90389 0x11e40e34895831a 0x22660e981c4912f 0xc0a200c401112d) (w 0xd0419e489780da 0x1c640b181c89137 0x227e100850c913b 0x722450c4090391)) (q (w 0x121c20348a3803a 0x229e0ec81c6914b 0x1322454c0750601 0x22a2455c3eb093e) (w 0x1d409546d38da6 0x10bc16c82cc915b 0x76436548af886a 0x22ce18e83dc9163)))) (q (q (q (w 0xbfc18082d70ea5 0x102620481628ea7 0x22d608a808b0231 0x70245bc16b02c5) (w 0x25412648b982ae 0x69424048bb84a2 0x44c0d5804a917b 0xb041cc41138222)) (q (w 0x4861e281208357 0x4fc2c048bf81de 0x5f60be84249183 0x7ea212c31705f5) (w 0x4c00448c38406 0x1b1a463c091118b 0x1422464c14703a6 0x80413747e98fd2))) (q (q (w 0x24400448cb834a 0x233e0c58808919b 0x4aa425c06b1095 0xafc21348d181a6) (w 0x6e602981b891a7 0x366001800701b1 0xc02148c2910e45 0x1c8e18b87cb055a)) (q (w 0xd823e5c3170549 0x23561ed83df0756 0x1b4210ac0b50429 0x1ebc3a948d780e2) (w 0xc74459875387be 0x236e038812891b3 0xa9246ec28f0ced 0xaac15248df855a))))) (q (q (q (q (w 0x238e07b812891c3 0x11ea248c3e50921 0xb6421a48e5882e 0x1542ab48e7885e) (w 0x13c2ad48e980a6 0xbba2adc8e90b36 0x1a7c2df48e98512 0x23ae05d83568d3f)) (q (w 0x17a42cc81390ab1 0x23be221842e91db 0x149a478c08711d9 0xfcc1fb81b3091a) (w 0x6ce14482ef06aa 0xfde292851f10c5 0x1236061806f0255 0x218e292851f0731))) (q (q (w 0x5401988bb0011 0x23ce12881c50382 0x7140e080330fcd 0x23d619a87b88fcf) (w 0x124a47bc10104a1 0xd0c19f48f9866a 0x10e6185843891f7 0x23f6285834d0965)) (q (w 0x86c12648ff8a1e 0x15262a483e69203 0x532481c21d0381 0x146c3a049058302) (w 0x8cc48289008e83 0x1a042e8827b045e 0x146c21c49078ca2 0x241c0d289028873)))) (q (q (q (w 0x8cc2e88905029a 0x1a0413d8651045e 0x241e03780089207 0x128c3a086c70bdd) (w 0x17cc2f584c10be2 0x8cc0a681ad034a 0x113a3a0c205044e 0x242623e848305ba)) (q (w 0x71c0c5806f0d2d 0x5b40b3826d0382 0x16fc11d86d904e2 0x13e448187410d3e) (w 0x1bc38b426d840a 0x1b640b181c08db3 0x1a7c0a6819f034a 0x81413682350472))) (q (q (w 0x10e42f7426d9206 0x7440e986a10ab2 0x24140e081c90396 0x9c42e8869f029a) (w 0x1bc34a44398b7e 0x240c0e081c70316 0x16fc13885d10d3e 0x3fc096469582da)) (q (w 0x193448146d9817a 0x17440e4818b0012 0x1d0634f85bf04e2 0x1d04485c069120d) (w 0x1dd23a0c9030d3e 0x192c3a0490d87ca 0x174434a843903fe 0x9b448185bf04e2)))))))) (q (q (q (q (q (q (q (w 0xf9428f848e84db 0x13042f385f10946 0x60c4834439898e 0x123e0e981c1038e) (w 0x17ca325c90b0259 0x17ac13682350872 0x1a7c246816284db 0x10e613681671206)) (q (w 0x4ac37a807502c1 0x9b410e84388d2b 0x10e61b385e684db 0x9c40ff82050eb1) (w 0x93a3a0c5bf0476 0x9cc2e88255033e 0x8640ad814d0b5e 0x1d660b38741045e))) (q (q (w 0x59c0ff82190475 0x574138853e8433 0x174229fc69f0b7e 0x57c2d786a504e6) (w 0x1a942e8415f82b6 0x1a7c2df815d04e2 0x14fc136415f82be 0x148c184881a8a7f)) (q (w 0x8d43ac481b8a4a 0x9b4481815f0a7e 0x1d6632785d08a7f 0x241e13884c50b7d) (w 0x242a487c4c504d9 0x244e34f89118d26 0x241c48185d1121e 0x62c2e8426d84da)))) (q (q (q (w 0x16fc00481c904e2 0x31406180bd0d3e 0x240c29f826d0256 0x10bc0d6824c84db) (w 0x17b40c487090436 0x8cc117814d04da 0x16bc13985d10d3e 0x14fe09389028437)) (q (w 0x243e2f582890bcd 0x61438b82510ba1 0x8e42df814d04e2 0x16fa48ac235046e) (w 0x17440a68271045e 0x6340c2816d122f 0x21d248cc1c9038e 0x6a42f7842f081e))) (q (q (w 0x8bc0a6887583a6 0x53c13685ed0a46 0x14fc0af85eb02ce 0x57e10d81bb1206) (w 0x9c4102824d0ba1 0x6ec0af85bf0476 0x8642f981670436 0x6340c2891682bf)) (q (w 0xafc3cb8586922f 0x6a42e8843301f2 0x8dc2df814d04e2 0x149428f815f046a) (w 0x714481853f01da 0x17b448c8167122e 0x22ba0afc21b04da 0x16fc11989170e12))))) (q (q (q (q (w 0x1bc034869704e2 0x240c10d815f00ea 0x1d020afc26d0bda 0x59c352821b922a) (w 0x242c13889190ba2 0x30c05e869f0b7e 0x9b42f6815f018a 0x59c10d415f9206)) (q (w 0x12940fd421b9232 0x98c0d4824d0a16 0x932136c237029a 0x86411d853f840a) (w 0x174410d80ff04da 0x17d448185bf04e2 0x59c48b81c502be 0x21d42f542199232))) (q (q (w 0x8d40ad814d0be6 0x245c0e28219045e 0x148c48c814f02ce 0x149429187d08433) (w 0x232210dc2bf0bca 0x86c2f781d30cf2 0x53448b84470866 0x17d411782350466)) (q (w 0x156403a804d02be 0x86e481821900c6 0x9b60b681670381 0x8141318679829a) (w 0x9c42e8818d1176 0x864485821b0b7e 0x8660af85f51206 0x98c22388fd1041)))) (q (q (q (w 0x624131824d03ea 0x8d411985d1029a 0x16bc34f8273045e 0x8660af85f50432) (w 0x142c1a684c10965 0x17d413182350a1e 0x8bc119814d02be 0x86c0d189008437)) (q (w 0x5340af85f504c6 0x192a10dc22f0466 0xbc211ac90b0e3e 0xa2429285230582) (w 0x131c26285e70bd6 0x1bb402680750bca 0x8642f68235000e 0x9cc2d78903018a))) (q (q (w 0x86610e821b0ba2 0x241210dc51f11e9 0x8760e481c702da 0x241411ac2631049) (w 0x192e10e8167029a 0x8dc3a0848d0d49 0x174434f89030292 0x1a5e10c85bf04e2)) (q (w 0x240c34b89110c95 0x174434f815f0bea 0x192e10c85bf04e2 0x16fc13889130ba1) (w 0x129443981c48d2f 0x53411d890504c6 0xcf210ec21d02ce 0x1934352433d8686)))))) (q (q (q (q (q (w 0x8740a482370e82 0x1a7c481864b0d2e 0x8642df82710ba2 0x12ca0afc15f0bea) (w 0x8c07142198e62 0x8763c685e68047 0xd0e0e481850dd9 0x10ba325c44b1191)) (q (w 0x1bc096464d888e 0x60438b82508d2f 0x14fe0ff853e8e63 0x164a10cc2190961) (w 0x722258c3a10746 0x1a942eb474182b2 0x86e1d1821a8f2f 0x16fa3e8c67d0905))) (q (q (w 0x21d62e8887384e2 0x4a247ec43f08f9 0xe438d49018e3e 0x244607a872e9207) (w 0x1ee2397c0ff0e5d 0x1e042c349158742 0x246625883d0922f 0x404094803504a1)) (q (w 0x4a4463824e9237 0x1296252850a918f 0x11c2463c91b118d 0x113248dc5230a36) (w 0x12342b7491d85c2 0x4a248fc6510d3e 0x244c36c80090202 0x1b6648f86510ade)))) (q (q (q (w 0x4a2489c167038d 0x242c094491f81fe 0x248e07c89218d3e 0x218a457c18d115d) (w 0xf72431c2c101da 0x17d42f4850f0a8e 0x218c1ce83a50746 0x7242f281810492)) (q (w 0x6c00c86d3038e 0x1a7c21081010256 0x249600c812a90c7 0x2443185ed0c8a) (w 0x248c34f890b0b0e 0x22aa431c9210202 0x247c43148ab897a 0xae411e8176923f))) (q (q (w 0xa141ef8387056e 0x3741ee83ab075e 0x17ac292821c9243 0xacc0bb823d096e) (w 0xeac1d78285056a 0x44a0bbc30501ba 0x24840bb811105be 0x5dc40d85e882ef)) (q (w 0x5342f681270112 0x9740c681bd037e 0x1b64127825504c2 0x218c39780ff000e) (w 0x18c2ac86a1009a 0x1d72044c69f123e 0x5de16085250a46 0x8f433b82b70e55))))) (q (q (q (q (w 0x5dc43283dd07be 0x5342f6881b0bd2 0x97c0c681bd037e 0x374127825504c6) (w 0x13443180ff0db2 0x247c03185590d42 0xa041dd41778d3e 0x127c2f8421d84fe)) (q (w 0x109c27f83e30916 0x148c28f851b072a 0x24c16083a50a4a 0x17b41378127041a) (w 0x95c0bc818d0302 0x218c07f824f04aa 0x161c34f891f0d42 0x2260bb85f50112))) (q (q (w 0x224049c091024d 0x16e2044c86301fe 0x87439e41778962 0x142c48e850c847b) (w 0x7040c6890885bf 0x127c25f833c884f 0x13fe0ae81c68917 0x222dcc1551121)) (q (w 0x194236cc05f00b2 0xca414240898112 0x74c0a643238646 0x19dc1dc472b83ae) (w 0x1d761a687fb05b6 0x11c240dc18511dd 0x5b423e447188b2 0x76c0ee814c90c7)))) (q (q (q (w 0x247e01380e2923b 0x1fce21f87f30e09 0x1d76285875d0a1d 0x1f5a208c41108f9) (w 0x97c28547d789ee 0xe1c3354921895a 0x10fc28549238cee 0x24a62568508924f)) (q (w 0xbfa495c32b0509 0x17a2496c31d00ce 0x146c3af47498e92 0x1fec13485128ebf) (w 0x24c60af80e4925f 0x131c2dd836b0b61 0x15a62d685690976 0xc1430f88e90bfd))) (q (q (w 0xf7c262804d00ea 0x18542e685a90256 0x16b61b2836906d6 0xf7c144830505dd) (w 0x1d42bb85750ae2 0x4ac2628367009a 0x16b42b3856b0afa 0x9c42b4827506ca)) (q (w 0x1a448045ad84e6 0x131c2f345b18e72 0x15aa499c5bf0b77 0x2249ac5cd06d6) (w 0x33406882230b62 0xdac2d485ad8b5a 0x24cc49a85250a46 0x90413a82730ad2))))))) (q (q (q (q (q (q (w 0x16b42b345b184e2 0x90449989350b62 0x15a413a85250a46 0x16fa139c27304e2) (w 0x9c413985698976 0x9ce159841e84e3 0x107e1b3836b0ae9 0x107c2be83690c29)) (q (w 0x180c1b68572883f 0x15f647485e48aeb 0x182a2d6c5190bc9 0x1f5a20fc41f0aea) (w 0xd40e045758746 0xea422685128b63 0x10e42f9444d8506 0xaa305c4bb098e))) (q (q (w 0x22c4854933856a 0x3140958931024e 0x9041b2875910ea 0x196a138c68104e2) (w 0x16c40e3465b831e 0x9fc3b8866a8b63 0x24de25e85a6926b 0x5ae0b8816b038d)) (q (w 0x18e2391c27f0e45 0xefa49cc27f059e 0x148c1fc43bf8512 0x24ee05280ea87f3) (w 0x24ea257c4af0509 0x3aa49ec385046e 0xaee20e82b70576 0x23ea2a3c1a90a8d)))) (q (q (q (w 0x1a8432848fb812e 0x102600e84088d43 0x1a32472c31711c9 0xf24475468d8a52) (w 0x24fe1e0885691d7 0x1e324a0c0c30a9d 0xf143f8478d8786 0x1e3e274878e8fe3)) (q (w 0x19523b9c3c30ee5 0xf0c21d4655878a 0x218615888608877 0x5f23e9c3c90fa5) (w 0x46c478417d89ea 0x1d7e097875e91e3 0x1f82294c5290a4d 0xf041cd43c98792))) (q (q (w 0x250e1de83d28fc3 0xd521e2c3c510b1 0x14c41ea4355878e 0xf3e29083ce90b3) (w 0x149a0d9c4650365 0xef41e843cb8796 0x1fc627487f08a43 0x20da13ac2750ca9)) (q (w 0x9e43e946558782 0x5f622f817c84f3 0x14a23e9c007119d 0xf0c3de452989ca) (w 0x1b4e03a86d28f7b 0xf3a3fac3c10fe9 0xf1c0d943cf8a2e 0xf061e087828367))))) (q (q (q (q (w 0x1b6a3c1c03b059d 0x100c45b46db8006 0xafc2114837803a 0x18041848562919f) (w 0x25160d181988ac7 0x7144a3c429007a 0x25124a4c0750e8a 0x113a2d8c1c10b62)) (q (w 0x10ec2f3494584fe 0x131c4a6c5f11297 0x253e43982710982 0x17ac34089490bca) (w 0xc1424085b102b6 0x16c6120875910e6 0x17c24a4c25b0d19 0x9c428d84c1099a))) (q (q (w 0x120421f85f510e6 0x17cc20685b1060a 0x16c61828482899b 0x21cc2d884bb0999) (w 0x28e0518850899b 0x128c05186e70b0d 0x1b1c0a6843f0bea 0x33428d8153043e)) (q (w 0x1c2440d84c50d02 0x13042f882410eb2 0x28e43984bb0be6 0x15f602680750af9) (w 0x149429180a3038e 0x9043ac8681099a 0x131c2f384c50bd6 0x15f409640a390e6)))) (q (q (q (w 0x17ac2f380a3012e 0x149429184c5098e 0x3341208759099a 0x1792051c8730d02) (w 0x15f603a84cd8876 0x54c0cc81a30d8d 0x179c2be81c7038a 0x12ec26385eb0be2)) (q (w 0x1d6413884c50982 0x21cc34080070482 0x4b434040a38146 0x9c429282890a82) (w 0x19642f3815b0bd6 0x71c0ac80090072 0x28c4858873038a 0x68e34082410eb2))) (q (q (w 0x15063a287cb0a31 0x19642a081a30bc9 0x5640048039007a 0x242c0e381c502b6) (w 0x90434087590146 0x14941ac40a390e6 0x52426281608347 0x15f64a2841c82c3)) (q (w 0x216a2d8c8e90bcd 0x24e415246e781ea 0x14da428c6d30f97 0x12ec43948e9807a) (w 0x7140ac8880928b 0x254604a890b038e 0xbfc4a9c2bf0fc1 0x1a040df812a92ab)))))) (q (q (q (q (q (w 0x1d40e282410eb2 0x179c138843b0bca 0x1a041208759098e 0x13142f584c10be2) (w 0x205c112495790e6 0x13142f5840f12ae 0x25442f982710a36 0x1d644a280a30bde)) (q (w 0x205e43986810482 0x1f9a4a2c13d0b0d 0x34406680090072 0x1d643408873102e) (w 0xa242d648178482 0xf42f581a3050e 0x240e381c502b6 0x35406685e71216))) (q (q (w 0x21cc13880af01a2 0x16b612087590d02 0x25463408817025a 0x148c2f584c70b61) (w 0x179418588730a4a 0x1a0412087590d52 0x1340318559120e 0x1d6440b85ad12a2)) (q (w 0x28c12086810bde 0x16b603488e28147 0x64a2d8c0c5024d 0x205e217842d007a) (w 0x28e05181cb1235 0x4aa48dc0630255 0x88c38e49518fc6 0x21cc034812b0252)))) (q (q (q (w 0xcd43f0471d8c9e 0x4aa4acc51f12af 0x256e485800901a2 0x1aa415f80ed12b1) (w 0x156418585e50e8a 0x179c4ad80cd1236 0x1304263871d0be2 0x1a04182864f10e6)) (q (w 0x1d1603680088e3b 0x256621788e708a1 0x240609582231201 0x3444adc6f70011) (w 0x4ac0948901019a 0x1c7405149018e12 0x21cc26285eb081e 0x28e43984bb0be6))) (q (q (w 0x1c7600182cb0a6d 0x179c14482710345 0x241c2f588730cb2 0x68c057812c8347) (w 0x17bc32785410bca 0x21cc32c89070146 0x1f8c01e868e8347 0x193c43981a3025a)) (q (w 0x3d41fb85868347 0xec18d80090bd2 0x193c28c88a9057e 0x68c07680a30bde) (w 0xbcc263854087ef 0x28c2f7890710e6 0x2542051c3f70c9e 0x21cc2f280a30efa))))) (q (q (q (q (w 0x1fcc2fa40a38346 0x9c613886548347 0x9c4179c4c10be1 0x17aa138c5e70512) (w 0x28e0518907129e 0x17921fbc2810545 0x28c03a84c704e2 0x193c48385eb10e6)) (q (w 0x28c03789008147 0x1a0432788730482 0x9c604781028147 0x1da327c1850381) (w 0xbd421640778066 0x23c12746818902 0x24061d2868c90e7 0x20ca483c44b0a1d))) (q (q (w 0x1d3a4a7c44b0432 0x140814951875e 0x257e0f6814c92bb 0x1c0603987010605) (w 0x22ec128803b0205 0x1496292835a92c3 0x257a4b1c18d11e5 0x259612a825104c2)) (q (w 0x259e12e81ed0495 0x12ca4b4c36b127d 0x214e16f88ff10a6 0x20624b3c0fd12cd) (w 0x7b4137496b84be 0x214c0d488fe83db 0x25640d4842e90a7 0x15f62be890892db)))) (q (q (q (w 0x25be01a803d05fd 0x19e249bc4e5126d 0x97c12746798a7e 0x25ce028827492e3) (w 0x18624bac1811175 0x5f24bbc46308be 0x13c411f417d87ca 0x9dc0a88210847f)) (q (w 0x2d41b4893e8423 0x13c427685da92f3 0x2ec058857292f7 0x15ce29885268163) (w 0x154e09f813d0aa5 0x170a4bec0ef0b09 0x2c6058856b0166 0x90a2b5c31f0905))) (q (q (w 0x62432642438146 0x8560a882148b87 0xf9e2a583e707e9 0x1ac22a5c0c90011) (w 0x78a326c749095a 0x18cc2f741e3866a 0x119422f85fa8c67 0x2606031889292ff)) (q (w 0x260e144846105dd 0x9d24c2c4f70731 0x231c0934987809a 0x7bc12748c781f2) (w 0x8ac11481449313 0x8a607c8834828b 0x93a115c0fb0011 0x3d4348483581f6))))))))) (q (q (q (q (q (q (q (q (w 0x262e03086d08d23 0x7124c6c0630251 0x3dc359498f831e 0x264e05185269323) (w 0x11044cac2c50865 0x266618e83de932f 0x266e1ed83ab0645 0x1dc24cec0ed0d51)) (q (w 0x105447e499f861e 0x22de00a88b69343 0x264a4d1c4f71325 0x116c30249a589e2) (w 0x203c1c083da934f 0x4661a581189353 0xc8a11fc0a3047d 0x26ae1ed83dd0706))) (q (q (w 0xa124d6c1e90485 0x26be24086cb05c2 0xd844d8c75107bd 0x1d424d9c3ab075e) (w 0x26d61ee83df075e 0xf9a4dbc4ab0de5 0x10fc2404145828a 0x1676058859c87cf)) (q (w 0x122a4d7c347135d 0x120a245c49f012e 0x6a421949b98636 0xc9449549bb833a) (w 0x824102850a9257 0x26fe195872c937b 0x2706209832b0905 0xa123fec9bf0ff9)))) (q (q (q (w 0xdc16649c38836 0x233e4678838938b 0x24ea4e3c75107b5 0xca432f422f845e) (w 0x194c36486189393 0x1b2639285f48ca7 0x24fa406c18b1019 0x10542b549cb815e)) (q (w 0x9540cf826e939b 0x1cc0e349cf849e 0x13fe03984fe93a3 0x18924e9c06d0e31) (w 0x18ba4eac4e709ca 0x1cc0e449d789de 0x117422985fc93b3 0x275e27489d693b7))) (q (q (w 0x11944eec4630bf1 0x149c3bf89dc93bf 0x10640ee84828eff 0x7440e249dd863e) (w 0x8b42b749e18302 0x2c405a8566845b 0x11742bc435386a6 0x11144ca45718ae2)) (q (w 0x13bc2798624888b 0x20f641e842c8af3 0x5324cac9770a4d 0x118c38649e384be) (w 0x27963e185908e1b 0x117c2f7843f0bd9 0x10fc2d149e788b2 0x27a622c845f0b4a))))) (q (q (q (q (w 0x17ea4f5c4f30c1d 0x98c48349ed89e6 0x119422c85fc93df 0x27ce20d848293e3) (w 0x27d62f280530ab1 0x16aa4fbc8bf0b0d 0xcc08149f98742 0x14d629a854c93f7)) (q (w 0x241a2a6c84d0b31 0x3c4121490784d2 0x8ae07e822a93fb 0x25724ffc3670e49) (w 0x257c4b8495d8006 0x275c2934a01829a 0x281601580ea9407 0x2732119c2331051))) (q (q (w 0x7cc41a482983ba 0x77420d856a906b 0x273602080808ad7 0x11c0c48443035d) (w 0x13a42798628835f 0xd1c1a780e2940f 0x98412e814c9413 0x283619a84949417)) (q (w 0x6b44844a0f83d2 0xe843144a1188fa 0x1d663ac85269427 0x125250ac1330b0d) (w 0xe8c2c34a178a2a 0x286e22487b09433 0x53250ec4f10ba1 0x28860b88a1f833a)))) (q (q (q (w 0x25ec2ef84f50c49 0x13b6276862889eb 0x288e1b382890a89 0x4e609981390aa9) (w 0x1862512c4f30c4d 0x23042ab4a2789e6 0x13c42d341398272 0x19b627b866c9183)) (q (w 0x13ae27884eb0c5d 0x13ac2f184e50bbd 0x28a6098858889d7 0x177a515c5510b3d) (w 0x15ba516c4ef09ee 0x13dc2de4137826e 0x6ae27981aa945f 0x154c2b281410aa9))) (q (q (w 0xf441d085628aa7 0xda42bb456387aa 0x28c607c82508acb 0x1c7240bc43f102d) (w 0x13142da4a338dfa 0x2754276862e946b 0x27560c8843489db 0x10d2484c4151211)) (q (w 0x3dc3434a3792c2 0x15b41b485d48d0f 0x28e6068854e86d3 0xb251dc3a70d19) (w 0x1fe03f8083056a 0x1e0a51ec0f7024d 0x6c4319478385ae 0xd4e10783528c67)))))) (q (q (q (q (q (w 0x1e3a122c0a30489 0xf1c4c1478f8146 0x1fbe1e187ee878f 0x21ca2bac3bd0ae9) (w 0x14bc23648738122 0x6be0ed81ae88db 0x78a4a7c14b129d 0x9dc38641e389de)) (q (w 0x260e2778a0e8e1b 0x215a268c53109a1 0x28c10943bd877a 0x11b622a846c8427) (w 0x6aa0d7c261035d 0x14741e741ab8786 0x9fc16d874a8787 0x143c285834d0772))) (q (q (w 0x215e2068484879f 0xe424c8c9910011 0x2402507c3df0f5e 0x584112425b84b6) (w 0x4641ed41618402 0x4d42aa41198756 0x15563bd85668403 0x8062aa812f0401)) (q (w 0xf6c2b3c383101d 0x28b651685268ef7 0x217e1ef885f141d 0x217a51fc30b078d) (w 0x6b44ac485f8d82 0x2906078858a92b3 0x22521c1530d31 0xd9c2eb4a4583e6)))) (q (q (q (w 0x11842fe45d58baa 0x24fa2fec6350c36 0x116c30e461b86ce 0x116c310461d8c4a) (w 0x269c30346258c52 0x15f62be86c68c0f 0x18d630684610bed 0x269e0e284290a6d)) (q (w 0x4e42ae8a290b3d 0x1576036871c8273 0x28a62ed845b0bb1 0x16362c5845b0b19) (w 0x10cc523c1bd05fd 0x292e4ca85ae9493 0x155a526c45d0bf1 0x8042aa85810276))) (q (q (w 0x184422a860c8403 0x155e46085968aab 0x184e2eb84f10c25 0x18ac30483670c21) (w 0x17562ea85e08c13 0x6aa3bcc2270ef1 0x1644c741ab81e2 0x1fe0d0807e9183)) (q (w 0x15620d0c1370b31 0x263e2f7830d861a 0x293e2fa879d0be1 0x17ba528c1410ab1) (w 0x92a527c5eb149e 0x3f448c424b84c2 0x314485812a94a7 0x293e3058a4e94ab))))) (q (q (q (q (w 0x293a52ac69314a9 0xd9c2dd4a4f8982 0x1c7602d871c94af 0x2bc06a83bd0bcd) (w 0x156402b800894b3 0x179418381b294b7 0x103c52c812d00ca 0x16bc13d898f0bd6)) (q (w 0x296a0d9c4c70bce 0x6cc0a0812910b6 0x9ec35285f10ade 0x182c13d86a50b62) (w 0x98c50041b38982 0x2bc1de430784a2 0xc1a4c7c4c70bce 0x1b44e985370076))) (q (q (w 0x2cc1df8a598bca 0x17ac0c5869d0b32 0x1de411240b38bce 0x25c4482477982a6) (w 0x86c2c3490584aa 0x296e48280ed01f6 0x2cc00481f30ef2 0x15bc26385e7131e)) (q (w 0x62c52c40b38bd6 0x2fc2f38009077e 0xefe2f580af0196 0x54c18380fd122d) (w 0x16418647798316 0xc360c587790392 0x8942f3815314b5 0xc3400481f3098e)))) (q (q (q (w 0x22186c15f077e 0xefe132880d106a 0x1662186c30d0165 0x2cc1868a550266) (w 0x17c41df85870c16 0x174452781b30982 0x17b2059c5ef0146 0x19042f541b389e6)) (q (w 0xc3626085f109de 0x28023bcc0650259 0x161a183c307030e 0x1a942cc81330456) (w 0x2ce059830c8267 0x93a186c265118d 0x16c421480d948a 0x210e528856e906b))) (q (q (w 0x382463c5b10d66 0x216c004498f813a 0x31409e856e9403 0xcc07b812b0b0e) (w 0x285650a8598949f 0x29562e885750b0d 0x29660c681f304a9 0x17aa4a9c9530a6d)) (q (w 0x13042bc4a5b88aa 0x297e27b85d094bb 0x1792530c2651019 0x2023e0c5ed0f82) (w 0x261c4a94a63804e 0x2ce05985ee930f 0x1aa232cc0690cb1 0x2cc2f94a65819a))))))) (q (q (q (q (q (q (w 0x1ac4e5812c8167 0x1794487835480d7 0xd9c2f3833500d6 0x166426085f10bce) (w 0x23bc0f6406b898e 0x64437f825504a2 0x161c077821a83db 0x181a10dc5f10bce)) (q (w 0xe8c07788f591ea 0x86c293861d0b1a 0x7b626083ed03da 0x292e08d827b1495) (w 0xefc19a83e50ea9 0x17ac2f885e70bda 0x1e821dfc4c11496 0x1d562d789df0236))) (q (q (w 0x5343aa81d70389 0x1bf451988ef12ce 0x2cc0f683bf0322 0x1ae26083ed00d6) (w 0x7b62f5845b0bd9 0x1aa1dfc0591125 0x1b840b0406b898e 0x245c3c2866082c3)) (q (w 0x1ac120860b101a 0x182e52c800880d7 0x189629387850c49 0xd9c303c6070a4d) (w 0x28c2e846258c4a 0x1ac2d789950cc3 0x119451985f88eab 0x16bc1f6852708c6)))) (q (q (q (w 0x1ac3308755098e 0x3cc00087e08eab 0x11842d180b9016e 0x254a000c02f08b6) (w 0x117407985f900da 0x1a6c00086190b42 0xcd41cf861b015e 0x149c514861d07a2)) (q (w 0x198426385e706ce 0x158a000c75500d6 0x131c2f383670aba 0x40c786ff077e) (w 0x605983ed0eaa 0x2017c7c50509 0x67c4a740018982 0x17aa05bc8170dfe))) (q (q (w 0x16bc3ac80b988c6 0xb643a5439f80d6 0x158e3e482fb04fe 0x1a6e03586610a4d) (w 0x168c3aac0f3130d 0x116c23085fb14ca 0x40048a29073e 0x1d6603585e7066a)) (q (w 0x17e453287550b41 0xcd43ac861908ba 0x1a6c514861d0012 0x1ac2f3839f0002) (w 0xd9c3c285e28bf3 0xf443aa89f88d37 0x11842f28a65066a 0x149c34d83670012))))) (q (q (q (q (w 0x179c000839f0cc2 0x18ba035c5eb00d6 0x179c1b3806b0f0a 0x54c34081c680d7) (w 0x20540a682cd03ae 0xf4621f842d0fe6 0x17e4035864b0f0e 0xe7c00085e706ce)) (q (w 0x178a000c3ed0166 0xc44017406b8e4a 0x131c000439f8506 0x54c0e040018982) (w 0x110c46445f983ae 0x13be27785f08c5f 0x600086818982 0x1a6e37f819f102d))) (q (q (w 0x149a3aac87b1019 0x80c44f475983da 0x1e8648785e48f0b 0xaf230cca4d0c31) (w 0xbea014c41b0052 0x3ec48c487b8de6 0x86e10d8598913f 0x86a477ca530001)) (q (w 0x189400480ff01f6 0x447784c709da 0x13b431248ef94ae 0x189626388ef0cc2) (w 0x22477c3351229 0x10e41f686f7113e 0x18960008625098e 0x3b42f888ef0be9)))) (q (q (q (w 0x431285e709d6 0x131c10d44eb898e 0x149c3c0858c8437 0x2408080fd0436) (w 0x44ad85790002 0x86c293462587da 0xe8c26388f48f03 0xe8e3c0861d0b1a)) (q (w 0x10fc37f8249079d 0x15e41d143cf87da 0x189407f80fb079e 0x407680b3079a) (w 0x131c30343a389d6 0x40407e821b8436 0xe8c1b380010012 0x3fc07d821a8b1b))) (q (q (w 0xe8c1b380010b1a 0x256c07d83ce8437 0x15e410d43a387da 0x405983cd0746) (w 0x1984516421b89d6 0x11842fd43a38436 0x17c21e7c61908b6 0x158a266c5eb099a)) (q (w 0xf3c19a86470632 0x295c2f383a30c3a 0x1e1a18cc4c70166 0x131c2f383d106ce) (w 0x10fc05b86f71192 0x13ac1f680010632 0x14da000c21b0166 0x17c210dc03b0066)))))) (q (q (q (q (q (w 0x17b42f585d102fa 0x6260800082fb 0x9ea18cc2f50599 0x15e44ca43a3918e) (w 0x241d183d18b5e 0x9ec1e844eb8002 0x28021e8c4eb10b6 0x221d1c27b0746)) (q (w 0x532275c85b118e 0x97419d83410466 0x6bc0f9880d0136 0x280a19dc09d017e) (w 0x1c74004833b016e 0xf442f38367099a 0x23b40d083ed0166 0x17ac2318a15079a))) (q (q (w 0x41d185af09d6 0x293c004433b898e 0x17c419a8a548747 0x409983a301ea) (w 0x28b21d1c33b0b76 0x16bc2f584630266 0x419d83a304f6 0xe8e52f85268677)) (q (w 0xcea1e8c31f1069 0x24342f2433b8982 0xf3c26085f10bda 0x62c04186b5063e) (w 0x10402c88c102f2 0x7642f58a15077e 0xa1202cc3cd11da 0x131c458838f0682)))) (q (q (q (w 0x1d621dfc0bf1262 0x298404d83bf09da 0xf34476860b03e6 0x684004809d017e) (w 0x19841d1409b942a 0x269c46f847e8747 0x19c18f8301098e 0xe8c0f684610bca)) (q (w 0x26c1e688ed03b2 0xcec27585eb00b2 0x16626080b30002 0x26e2c3813f0ab1) (w 0x23c07a812b00c6 0xa921d1ca4f0012 0xc7c1808085004e 0x6842f384cd00ce))) (q (q (w 0xefe1e688ed03b2 0xefa23fc0671125 0xe8c52b84c70982 0x2cc19d800100b2) (w 0x1bb202cc5f30003 0x4a2059c15900e6 0xdd4017433b8436 0xe8e18d837706de)) (q (w 0xa343a582e10f75 0xb143a743bf8ac6 0xd4e1a9859c899b 0xefc33982d70f8d) (w 0x13ae1468676877f 0x4b2276c0d30a9d 0xa541b140d981b2 0x163625b87928a9f))))) (q (q (q (q (w 0x4b22cec18b1139 0x1866069860780e2 0x149a30ec43f0f55 0x8b42df452786be) (w 0x276c22b86228c4b 0x191e1af879a8c47 0x161c2b7812f0b31 0x19861af87a8825f)) (q (w 0xeda339c66b110d 0x17b21dbc27f0502 0x264a38ec5e508ba 0xb6c3df475986be) (w 0x179423085ea8f03 0xb6c170874a8f0f 0x276c31185fa8f37 0x1ea619483de8bf7))) (q (q (w 0x17ba0e7c1cf0e19 0x14c38647bf8a56 0xe5e1af83968f8f 0x1622357c6af0bdd) (w 0x28542f441ab8356 0x47e1af811e90b7 0x224e04e80c101c5 0x200244fc35f1345)) (q (w 0x9fc42048b1887e 0x13de27b86469083 0x6ae30781ab0bed 0x17a2299c5330bdd) (w 0xdd433b46479086 0x1ab635685f49087 0x6de2ad8633036d 0x24222adc7730b31)))) (q (q (q (w 0x5744484773828e 0xe561af83949123 0x17d2460c37907bd 0x62c00447bf8f7e) (w 0x1dfe1af877e918f 0x6e22b9c35f0ae5 0x11ea0dcc5590c66 0x117431448ef8832)) (q (w 0xb9c1e948f58c02 0xb9e1af839906be 0xf52091c35f0245 0xd7c09243d386be) (w 0xe661af8398824b 0xd6a1acc35f06b1 0xd7c1ab435b86be 0xe6e1af839a86af))) (q (q (w 0xbba176c35f05d9 0xd7c17542ef86be 0xbc61af82f085d7 0x14a21eac35f0f69) (w 0xd7c3ef452986be 0x1f7e1af89a48f6b 0x21623ebc35f0fad 0xd7c4c2485986be)) (q (w 0x1e2e1af878a9213 0x1d9a320c35f0c81 0xd7c000476786be 0x1f061af87c08003) (w 0x1d0202cc35f00b1 0xb643ed435f8026 0x1d0618d84810f26 0x1652486c7b10f25)))))))) (q (q (q (q (q (q (q (w 0x1982058c0b106a6 0x2d41ac4353874a 0x198605881228b2b 0x58a48ac4b50be1) (w 0x165200ac1c5002a 0x22dc0e249178512 0x1dbc4be48b78382 0x63451b4919823e)) (q (w 0x254e02081109263 0xbb24adc3211435 0x134091497d8582 0x261e4d783de930b) (w 0x250a1eac2bf07a9 0x112c45e4993860a 0x1ec40d4876c932b 0x21f643e81268353))) (q (q (w 0x298a4d1c4590a4d 0x26961d987fb1256 0x21a4d3c4650a4d 0x22624d7c0e3071a) (w 0x404442489980d2 0x276e16e8432910b 0xa8a4e6c05b1399 0x149a500c3630986)) (q (w 0xb5418c4a038af2 0x1a7411088848633 0x1f02110c709115e 0xd6c171851f023a) (w 0x14961448524823b 0x147c09680ed0f81 0xbc250ac599015e 0xb8c2918a15009a)))) (q (q (q (w 0xa2421082c1023a 0x56432245258a4a 0x1d164ec8744942b 0x286e0f9808f04a9) (w 0x15ba487c4c5121d 0xcd41ad4a29826a 0x17bc1858558945b 0x63452185f903aa)) (q (w 0xbc417782c10bda 0x9ec05185d10a46 0x191408e42ef8ca2 0x166448782ef009a) (w 0x13042f885e7066a 0x1744328827b02a6 0xa1c36a411d8146 0xbc64b4856e85df))) (q (q (w 0x89425d80bf0be6 0x1b54039800903e6 0x17c408e85e50316 0x9ec0a984c10bce) (w 0x2fe05185d10ca2 0x240f98a1b0449 0x9ec0a989d913a6 0x243e05185d10ca2)) (q (w 0x7cc11280af017d 0x54c36a80730012 0x1794487818b0ca2 0x9ec05185d1023a) (w 0x2bc1ad40bf850e 0x1cc00481f3044a 0x194426085f1066a 0x28c2e8827b0316))))) (q (q (q (q (w 0xf94427822493a7 0x131415285eb0036 0x2fc4e989390daa 0x243c0c5818d0bda) (w 0x147c19a811d0bca 0x9ec0a984c10be2 0x179c05185d10ca2 0x53205fc651098e)) (q (w 0x17444b380fd0496 0x25ac126411d8146 0x2402125c0a30ba2 0x17d412685f304ae) (w 0x47412584bb0b0e 0x16ea08ec0a30ba2 0xf9424a85bb866a 0x147c01d84350bda))) (q (q (w 0x79c26283ed0bd6 0x17440c585f1023a 0x194405f827b0146 0x196c2ad85ec909f) (w 0x17d42c388cb035a 0x213c18389650eaa 0x17c408e895f0006 0x2fc328827b0316)) (q (w 0x194426080a30ba2 0x149619a8524860f 0x131c45785e70bda 0x56c2f5855b87da) (w 0x194413d80a30ba2 0x196e2f8830705c6 0x17b429284c50bd5 0x28c2e880130c8a)))) (q (q (q (w 0x1d562f8865104f6 0x17ac292860b0bd9 0x1d54004808f098a 0x17c432d84c70bce) (w 0x9ec05185d10982 0x196a292c3070ca2 0x149432882250982 0x7d42ad85f08a4b)) (q (w 0x174426285eb0a4a 0xb8c328827b0146 0xafc37741f5860e 0x6c0bc8303098a) (w 0x147c0ac89d900e6 0x17c40fa85e50a46 0x9ec32884c10bda 0x14dc1f288d2860f))) (q (q (w 0x147c0de84c50bd6 0x7d42f286510a46 0x15f2292c27b02f2 0x12ec2f9455b8996) (w 0x60405f855b0cb7 0x9ec26280a30ba2 0x1b5c2f7455b8ca2 0x13142f583e50ab6)) (q (w 0x148c28f81790a4a 0x17d42f685f10ca2 0x2fc05185d1120a 0x23340478a1b04f6) (w 0x174426083070012 0xc1e32884c70146 0x63450d835f0011 0x9ec05185d1060e)))))) (q (q (q (q (q (w 0x1b434743078ca2 0x28c2e883070316 0x7d42f2865104f6 0x17c410f811c860f) (w 0x72432880bf0982 0x17440c585e500da 0x4760fa827b0146 0x7cc004821f13b1)) (q (w 0x87e480858683e7 0x242fa80fb04ae 0x92c12a824d02b2 0x179405f81f3044a) (w 0x17c425d85f303ea 0x9ec183811d0982 0x7ce32880a30ba2 0x53c0df82ef07f1))) (q (q (w 0x17b44af83e5044a 0x17c40f9818d0302 0x13142f5811d0982 0x2fc0fa85e5060e) (w 0x194413d80a30ba2 0x4761e28598817f 0x15bc25d85f306d6 0x2fc26385e702be)) (q (w 0x2fe32884c10be2 0xd6a0afc18d1139 0xcd41ca41f3850e 0x92e0bc877483eb) (w 0x9ee05180890ba1 0xdac32d42ef8982 0x2fc13d80c50ade 0xbbc2f880af127e)))) (q (q (q (w 0xc1e4b485f284f7 0x2fa1afc52305d9 0x17a21fcc27b024e 0xd7c182830907ba) (w 0xf641b2865486bf 0xc1417283090bd2 0xc261e385ea85cb 0x28c2e88089098a)) (q (w 0x1a92172c35f05ca 0x28c2e881271472 0x1744044827b017e 0x4ac05f435f8146) (w 0x1564172804d04f6 0x1bd435242e586be 0x2fc05185d107f2 0x2fe17285e504f6))) (q (q (w 0x17c213dc01d0da9 0x216205fc0bf05de 0x1d9c2f842e5860a 0xe741fc80ed05de) (w 0x22205fc51f017e 0x174405f85e7098e 0x1d9445740898146 0x2fe1ce83948147)) (q (w 0xba177c3350ae9 0xa0c1908637082a 0x270c416435f84fe 0xf1e102850c872b) (w 0x10f21fcc2c112ad 0x2d42b4443d8a6a 0xe2c2b78365127e 0x1ab448a83770bce))))) (q (q (q (q (w 0x6f4415451f8e92 0x1efc28f86628a4b 0xafc3fa45358e92 0x7d615f81f48ab7) (w 0x161a166c2d70599 0x1ab448a83350fae 0x1d2428f83de8ad3 0x15a62b485d08cab)) (q (w 0x179c35684b70611 0x196e18285350bca 0x14d42f283090bcd 0x1ab425b804d060a) (w 0x6342b443098caa 0x196c4fa85af038a 0x221c1f687ab08ee 0x2454243839d096e))) (q (q (w 0xcb429a85e70d5a 0x1efc32a83270642 0x147c1ed83090e92 0x12dc2f543098e92) (w 0x179228fc289064f 0x195418285350fde 0x1ab428f83090bda 0x12e429a85e50bce)) (q (w 0x14cc2f443098d5a 0x17c410885be8a3f 0x26540ef42118bd6 0x248440c850a8a67) (w 0x149421745358612 0x158c21f83951162 0xeb433b828d0602 0xc6c1d187330752)))) (q (q (q (w 0x130c25c86b10d5e 0x1ac21d1c3090eca 0x65a292c6af0cc6 0x6744b782cf148e) (w 0xea41d6846f0ad3 0x53232ac2e30612 0x138c0b6865b937a 0x11e423b86f30956)) (q (w 0xb5c486468f833a 0x1a3c2b4827f0892 0x195618486550a3e 0x112423d84d51039) (w 0xc241ec85690a3e 0x1b5e34783088d5b 0x5b427184ab08dd 0x7840f281bd02d6))) (q (q (w 0x195435686d70a3e 0xe8c1718309033a 0x11bc28f41e18a4a 0x11bc1d487cc88df) (w 0xc2428f8315061e 0x1da42f8430f85c6 0x14d425285d10b0e 0x12ac0a3844b033e)) (q (w 0x23a21d4c39d0612 0x6540cc800300da 0x66620c8534832b 0x19842cc453588fa) (w 0x71c026807511da 0x23a2330c3a30a36 0x1ab60cb87cf0006 0x1b5e11b82390299))))))) (q (q (q (q (q (q (w 0x1c0429b81bf0cc2 0x138c35686c5059e 0x65429a84730976 0xc4418b87fb0752) (w 0x12dc25583a30bce 0xc240f0831b0de6 0x144a1d4c525061e 0x2612330c44b033e)) (q (w 0x14dc47685990162 0x138c38085410472 0x53423984bb059e 0x1ab441185350d8a) (w 0x12dc1d48661032a 0xc6c18886f30956 0xe8c184851b061e 0x1e4a187c1e10a4a))) (q (q (w 0x25bc2248417059e 0xea63b684810906 0xc3c1d483df0a3d 0xc241d1852503c2) (w 0xc3e46e87c883c3 0x147a1d4c84d0b7d 0x17c228dc3090ce2 0x1c1c25a842d03ea)) (q (w 0x10fc28a8705073a 0x1ec43d245418612 0x12ac362c6f3050a 0x10fc47285e70a82) (w 0x239436245418612 0xe8c2a085248d8b 0x1d720f0c1e10a36 0x138c0b689bd0ff2)))) (q (q (q (w 0x1506184854708f2 0xf942df81e9142d 0x12ec25a85f1066a 0xe8c2f385ed0bd6) (w 0xc2425585350ba2 0xa142558541096e 0x149418b83090622 0x16fc4bc856e8a6b)) (q (w 0x8e4377c5e90a8f 0x12ec2f88205029a 0x112c23984b509c6 0x12ac1d185e70a6a) (w 0x149418b8311050a 0x209229ac31b0612 0x12d410885d10a7e 0x1d72108c2270976))) (q (q (w 0x702113c4e308e6 0x16bc1368015802a 0x14d411384bb0422 0x12dc25581e10a82) (w 0x149418b8311050a 0x1c1c37f44ab8612 0x78429283090956 0x10640b684828957)) (q (w 0x112420b87dc8a6b 0xf9c240876d0906 0x2654102814c8a83 0x138428547018612) (w 0x1662270c54108ea 0x174403a88ed0752 0x7fc204824d0392 0x77c0a687c90976))))) (q (q (q (q (w 0x197423d844b0892 0x7842f3870109c2 0x14d418483a30a82 0x7fe33185250956) (w 0x5340eb817d0b5d 0x12dc2568503104a 0x10fc23a84e30976 0xc2425a84370896)) (q (w 0x140e4ca814c89c3 0x1d26184850f0e2a 0x1f6437f82cf05ae 0x11ec3c983ed0832) (w 0x12d427088e50f62 0xc24255854103fe 0x146c0f085250746 0x7fe11b84e283c3))) (q (q (w 0x12ae35783870a3d 0x138635885350e01 0x78418488610955 0x12ac43483088957) (w 0xa1228dc6b10636 0xc6c1c0879312b6 0x12ac2c6851a8a4b 0x1bbc2f845358746)) (q (w 0xe1425d83a30bce 0x146c29285350622 0xc241d181e10956 0x11ba28dc51b096a) (w 0xe8c1c0883905c6 0x146c35781e10a3e 0x11be28d86af096e 0x17c419a83e50fd1)))) (q (q (q (w 0x147c3a882d90f46 0xe8c2f383090a2a 0x12ac0f0846f08d2 0x106429985128a37) (w 0x11242a0847b09be 0x7841d183090622 0xc2423b85088a4b 0xd241d182cf0fb2)) (q (w 0x12ac2348525050a 0x5f2299c1e108de 0x14cc23e8437096a 0x99c134814d0832) (w 0xc4184811704ca 0xb3c00183a30436 0x6c429282850696 0x78423784ab08d2))) (q (q (w 0x1d7c094859882fb 0xdc10d817d0b0e 0xe14167856f0006 0xe8c2f3851b0a4a) (w 0x78423784690bd6 0x5f621081b10956 0x1abc1cf831b0fb5 0x10840be839f8d62)) (q (w 0x11bc25583a30612 0x1abc1c0851e82fb 0xc241628849050a 0x146e23784ab03c2) (w 0x23843f0801b1339 0xcd408e85151152 0x15bc16c87a30be2 0x147c1c588710ea2)))))) (q (q (q (q (q (w 0x179c15f83650612 0x78423784690746 0x17b40be85af0956 0x21bc167411d8a36) (w 0x11a41d183090fb2 0x146c25581e108de 0x12ec44e4525823a 0xbd41678003007a)) (q (w 0x11bc08e85250622 0x146c2f6817d0b5e 0xe8c184851b073e 0x1ac208ec46f0956) (w 0xe7e08e817d896e 0x1eba28dc4bd0be1 0x7841c086af0636 0x1f541844525873e))) (q (q (w 0x1c540a645338d5e 0x11ec20a853303a6 0x1dc423482d90902 0xc2435783910636) (w 0x11bc25581e10746 0x12dc292839f023a 0xdec467411d823a 0x112421b85170a2a)) (q (w 0x17b425a85f107ca 0x1d2425b85eb087e 0x47428f89dd0612 0x15020f0c3dd0d62) (w 0x78427184750972 0x534326850d09c2 0x147c4ee87490896 0xc2408e83dd0d62)))) (q (q (q (w 0xc7c18e851e83c3 0x8442714391823a 0x10fc28384750caa 0x193425b81d90b5e) (w 0xe442a081db029a 0x147c08e89dd0612 0x64c37f42118d62 0x1f6416b83ed059e)) (q (w 0x23944908793096a 0x7640a684b70422 0x784184854103b6 0x47428f89dd0722) (w 0x47635884b90d62 0xc2422488610509 0xe440f0811d068e 0x147c08e888d0a3e))) (q (q (w 0x19aa08ec3910d62 0x78408e867710c2 0x1aba0c9c3090722 0x219435741e18972) (w 0xe44184811d0326 0x64e15687c8823b 0xfca108c11d0bc9 0x12521c8c3e50a2e)) (q (w 0x7ae28a833703d6 0x1dd40bf817b0879 0x13e428b851503d6 0x119c18483910516) (w 0x108c1f282110a3e 0xb44224847b081a 0xf9421d85e706f6 0xd9418485170a2a))))) (q (q (q (q (w 0x84416086b10a3e 0x17ac2f686b1122a 0x5ec26d865c82f7 0x5ee28f86b10612) (w 0x1ac423d84df0331 0x10ec48a417f8a3e 0x84435883650333 0x5fc224837b0bce)) (q (w 0xc242f5817b0ba2 0x1ac425b851f0d62 0x5fe08e89f482f7 0x219a0f5c97d0bd9) (w 0x147c184838d08ee 0x25f2145c17b0d62 0x17b418282110a2e 0x147c18483251092))) (q (q (w 0x23f40f542d182f6 0xcbc16e850909be 0xc2428b828b05a2 0x84428f86b1023a) (w 0x5ec158838d060a 0xd9421d832683d7 0x17c41b885e70422 0x147c0bd892b096a)) (q (w 0x7ac0bf828b8d62 0x75c494814c82ff 0x147c358830903a6 0x71402682ec83d7) (w 0xb04125851705a3 0x137c38285ed07ca 0x5f42f581eb08fa 0xcbc25a82dd0be2)))) (q (q (q (w 0xac40bf85af0516 0x8440bd8305071a 0x145c28a86b10a3e 0x203a0bdc11d0612) (w 0x5ec1eb83090e7e 0x161c0f489fc82ff 0x97c13385d10b7e 0xa1c2058157029a)) (q (w 0xc2428a833506aa 0x14342f38257098a 0xd94184848707de 0x44a0f5c17b07ae) (w 0x7e404a826b000e 0x112c0f5851a8227 0x203c1a4874f08e6 0xc2421f821107ae))) (q (q (w 0x7ae0bd832102fe 0x1304089824705a1 0x145c24f850d0f0a 0x11dc225832d060a) (w 0xd04160834b0692 0x17b410883d7101e 0x7ac1f5817b0642 0x2534184817f087e)) (q (w 0x8443a781eb0bd6 0x44e0bd832106ca 0x17b416089f505d9 0xc2428b82111092) (w 0xcb41908305023a 0x44e0bd81130b5e 0x5fe24f87091155 0x7ae2b780b50b7d)))))))))) (q (q (q (q (w 0x17ac14481f986b2 0xe0c1b284bd0982 0x5ec1b785e70422 0x24fc26281ea848f) (w 0x10ec2f583830497 0xd941b785e70422 0x91e0bd82470be2 0xd943a7894b0bd5)) (q (w 0x9ae08e85e502f6 0x179a145c3ad1029 0x9ac3a787710496 0x17c41b283090516) (w 0x5ec3a8824b82f6 0x9ac1d6886e84d7 0x5ec12581130612 0xc241f8802e8497))) (q (q (w 0x92c2438915048e 0x140a017c2b70226 0x44c01785eb082a 0x11ec184850f0e2a) (w 0x12f42f5402f8226 0x4742f28365122e 0x92c3a785e70b7e 0x1dc42b784c102f6)) (q (w 0xc24017844902f6 0x12f4125402f8496 0x179c26081f88227 0x179c08985eb0512) (w 0xbc33b88430712 0x474184824b0bca 0x1aba017c17b06ca 0x17aa089c02f096e)))) (w 0x179c1b281130332 0x5ec01786af06ee 0x2f8422 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74961887142613322904313953),(8,569517707961641409315949715604),(10,8486322025807343861928),(17,7969898747490334834823),(20,4888595568657767060404891605606545),(23,1777793),(44,9150620989088540393569),(53,9297996736012524929056),(59,7600770212331275804806),(63,435807186179695350994978324614),(68,63),(73,98416962257043),(77,85771571437601),(80,64383048328715367900954771),(81,8670938101825622368394),(84,65289853400927223210492040),(85,66498742214450520209424524),(88,963870386419859479),(89,70729798237272470224715911),(91,626472622208528154501192302766),(92,15435948079),(95,121504222822474),(108,64684246680382504472526987),(140,1013427026764472460),(142,1695873),(143,279240771163602966),(144,279240771163602958),(145,279240771163570190),(146,279240221072211982),(151,86871888822305),(153,842258351462817825),(155,83569393541151),(156,1008893188419747873),(162,20106885903320517882488529357302497318),(175,71032878246906568029356166),(176,467997858884264306003884032134),(181,128104850071694),(186,65289669010057027776749704),(187,138553498763357),(190,15503982721),(191,74962403921718345767469234),(201,8634125679572349976777),(202,70730646913613845308473515),(208,86871619936289),(209,1085496717577986172),(212,1121528813870252205),(213,70730425516628120187928635),(215,8892389092256384262289),(217,1917051),(218,33249260347934903160397866),(219,594273484366512391469937319978),(220,72540862334610372714422310),(231,4169428061659701846030),(240,16107888769),(241,522480784532529207),(245,100065759387671),(246,15705358447),(249,109407246106646),(250,914297802283778135),(251,1094477525197996179),(255,9187577554574280925337),(256,711654513233231905),(264,1056846),(265,517946396499173398),(266,36573806464468972835561497),(268,9150688575525389566132),(269,8486466158036507517062),(270,138553297805468),(271,702630269467648060),(272,8670897558983347134623),(275,5132066197616804036663893900624056),(276,932347937874485393),(277,102814874558598),(278,136349642858551),(279,7969817698090674757768),(281,7969817691493336531089),(282,76473487157030168680571050),(286,138553566240924),(287,517946946456313882),(289,549472143847866394),(290,549471593488007194),(301,563016481592795165),(310,101716571013289),(312,711654513434615946),(313,1117024664621293736),(314,32437740757006),(316,391843406298734606),(317,8634008563437687357575),(318,33853944816845430664527916),(325,9335169527061703041229),(328,1085481323139809415),(349,74961998034774438123348116),(353,1139539913509298381),(358,121509860958346),(367,9335151511563211866284),(370,941318849084194848),(371,316949526390169680674216476698),(373,495439944778072134),(375,517967289300508701),(376,684613671532027926),(377,1499250),(387,1116955935345156118),(388,2064513),(390,139100771573917),(391,626468390562259068385643585740),(393,116562259992721),(396,114912589373578),(401,123709286916241),(403,2039910),(413,69521130766637268804395142),(414,121510397894802),(417,6862977020473640075402),(425,68724443275293),(427,48384350765078),(429,47834259308566),(431,76473708761182573151494313),(432,123709286916303),(436,7896044216647773003834),(450,136903761952921),(454,14832836817),(455,1117015867454570701),(458,76473450479738445022986409),(459,67076383981594),(460,67076383916058),(461,67075712827418),(468,819702964896923679),(475,138553499295945),(478,517967289367846934),(479,623996742093032372909263945935),(480,7674777843014132498519),(481,309521584070648515997811310680),(482,517962341497954329),(483,1139544860908789941),(484,544983389170819097),(485,4722915982502626050079),(487,128658297176175),(488,1085496716705276043),(489,576514084523606048),(490,111608819581010),(499,1139543212648169648),(507,1035945026109628550),(508,4501523526771989405722),(512,8892380109248801398926),(515,133056142303399),(516,109413622153383),(520,1121528814205984944),(527,1117015867252736089),(530,1085481323207401670),(531,623994626140594960057253593254),(540,117655865139289),(546,1139539912234213546),(550,626471413208890032881357258924),(564,121510599155912),(566,544997684567400496),(568,4722875446807511826479),(575,1085481321395208337),(581,9003105606939358675099),(582,96217938993287),(583,8892118868581690892434),(584,4501528034771005661234),(594,1139547611231781052),(596,1139544312226742453),(599,1139545409590984885),(600,138548934877277),(614,8670983143871089336523),(616,544999333096521784),(629,9335065932723656450247),(630,118208171483271),(631,1982587),(634,133056611958907),(635,50583038287903),(639,1040445325188653191),(652,932356186829086879),(653,1892466),(655,16107962497),(656,576514084792107040),(659,70376932360254),(660,563016481593212990),(667,8486466158039661658246),(668,936862535235395729),(669,87421510311982),(671,102816753819818),(672,76473745654659174557671600),(673,544999334170386520),(674,396364600662482975),(675,819738702783455319),(676,213862662881379),(677,968358042658816138),(678,711616573840220192),(679,7969961829224621981831),(680,391843406298734618),(681,702645114417979425),(682,1080990369439408224),(683,1089973375009251358),(685,111608148492375),(686,8671005660219421614219),(689,74962293200719307437891782),(690,8486186877131357364311),(691,1085491220020142233),(692,8634013089031708352683),(693,1085481323140030609),(696,1053955572703813656),(697,549505682375450686),(698,53331817357341),(700,16242262139),(702,623996742093032377854448730280),(714,396364600662482969),(718,69520134529876093897367686),(726,96217939026059),(728,100615985512601),(729,1053965469784858720),(730,131956831797359),(731,131957100232815),(732,792729753027223687),(733,12281864275),(737,1139539913509134509),(746,9150593984536695742522),(764,1085468127255675049),(765,131957100494959),(766,131956832059503),(771,932332544376094855),(772,9150666047630171045977),(773,71031291808897980798419078),(777,1089994267609227360),(780,968387730009702535),(781,544998783340699670),(782,9335137998015013961932),(785,1080992567254704207),(786,136351656902713),(791,9150670557278186627245),(793,131951059410991),(794,1035951073422860384),(795,8892389116998885998797),(796,113813011112078),(797,1085491219147604166),(798,1058459725644292241),(799,119311441690777),(800,576527830096863294),(801,119311240405195),(802,1058448728514674830),(803,123155504037921),(804,87421711704206),(805,9335169526511208620205),(807,1058442681200779430),(808,12215107647),(809,131957100691567),(811,1094477525801844870),(812,7932924206644854997131),(813,1139540460513362088),(814,1139543212648366288),(815,123709018415257),(816,9335151512112028033195),(817,132506252411087),(818,118208171548814),(819,113811198828698),(820,8302003194510626160776),(821,132506252411081),(822,16912957563),(823,87421711769734),(824,139103322177743),(825,1085491220087242909),(826,139103322103961),(827,139103322218696),(828,842274846889312426),(829,87420973473870),(830,132506252378321),(831,85770296074299),(832,1499259),(833,7896026205551691227270),(834,9150593984536427307062),(835,113810125070475),(836,113812004135051),(837,932341891634380959),(838,563016481593065532),(839,626472924402976965725456310443),(840,87421711753363),(841,102815008759955),(842,8486434611399444652182),(843,788217356300238983),(844,1058448728581857446),(845,76473450479738993235148974),(846,842269348257251467),(847,12215238719),(848,100065155334207),(849,842260551895695494),(850,102815008776326),(851,1062978718233223343),(852,932341340804694166),(853,1094504467595583658),(854,70730646913613844503167147),(855,16644964481),(856,16644833409),(857,87421510361227),(858,15704998011),(859,1080992564033478686),(860,1040432130981970062),(861,16241057875),(862,13825335343),(863,13825851503),(864,1117016417008984216),(865,1008892084880662555),(866,75264524664632913168072911),(867,9150670557827942449320),(868,138544975380512),(869,132505715417264),(870,8892371093803075444872),(871,129206173802669),(872,1040445877024571527),(873,8634008580482332352650),(874,1053956125546889354),(875,136901614207129),(876,96217066512527),(877,102265051635847),(878,544999333096251417),(879,87421577486478),(880,102816753819802),(881,1094477526070542490),(882,8633918497494601515146),(883,100615985537171),(884,936862532081139847),(885,4612235524110098776114),(886,8633913992245169733770),(888,4722911482202070376473),(889,132505379938511),(890,113810125013127),(891,129207784136843),(892,1008924522420543584),(893,72846488503903778604712080),(894,129207784038539),(895,1139543212648317098),(897,1058448728581857422),(898,1139544862318485724),(899,2040035),(900,1859767),(901,1117027414004408500),(902,463901001410535438),(903,252231819058208793),(904,544965794837291033),(905,7933045819780329840787),(906,139104060407989),(907,103915594293390),(908,96218677321870),(909,8486322025257252348046),(910,15705161839),(911,8633913992245169840270),(912,9335169527061367455956),(913,9298244509316563935374),(914,68725987016736),(915,716156463526002822),(916,87421443301514),(917,132503232192687),(918,1085497268072218825),(919,118210050646163),(920,842269349196808334),(921,1085491220020134095),(922,113810124980367),(923,113810125037703),(924,1058442130840871051),(925,932336942758183047),(926,15101296841),(928,596757829582516449792287637680),(929,121510599164104),(930,7637740269920173834383),(931,1080963428250878096),(932,8892393614000302391425),(933,9150670557827942711496),(934,134704738697416),(935,123709622509772),(936,136904298930380),(937,1013431426153570446),(939,123709488234700),(940,70376932360251),(941,113810125013131),(942,1139540462124204220),(944,123708816728209),(945,68726859505726),(946,1859799),(947,549502382632525850),(949,9298244509318241820880),(951,32437740757014),(952,123709622419609),(953,9298244509318174343337),(955,134702725243050),(956,932332544376094865),(957,132506252443801),(958,114363102093451),(959,8486430085806564032559),(960,132505983885488),(961,128657693171867),(962,139102986346675),(963,15436726383),(964,932332544376094859),(965,70377133686846),(966,481941790816600143),(967,68723436568605),(968,139103322177736),(969,8486466158589753508040),(970,1085491219147604103),(971,8264857502583775559738),(972,109412078436487),(973,9150670554528803823816),(974,4612231017211802476632),(975,130307229155533),(976,126458200178759),(978,8671005660219488985293),(979,71032878418060948539039944),(980,123709555286161),(981,1062978719843991756),(982,1139544312227045589),(983,15101239504),(985,517946396431925270),(986,70376462598206),(987,623996742093032377856596467912),(988,549492487027834906),(989,623996742093032377856596476104),(990,70375925473342),(992,1053955570690310170),(993,391843406298734621),(994,76473708761179823231574216),(995,3800385093794521276433),(996,1053956675907190982),(997,579425459516324627911827079302),(1000,1085495068646342832),(1001,8929066404873044705419),(1004,69521130771167260804972683),(1005,579425459516329135913662243016),(1007,70376462598203),(1009,100615985488010),(1010,1139544860908806301),(1011,792729753094414482),(1013,36876480744838482845556815),(1014,4381495706021261461097490666356870),(1016,68724979916829),(1017,1139543212648267957),(1018,63228093325386),(1019,1062978719844114637),(1021,139103053611165),(1022,76473450484245341574242449),(1023,132506990485703),(1024,132506990485680),(1025,1094504467595583690),(1026,1103515515208163498),(1027,73146911988722182323912850),(1028,8929066404872709161106),(1029,1139543212648243401),(1030,6936818045460759527558),(1032,132506252443863),(1033,1139543212648308937),(1035,76473450479738993033724076),(1037,1085496717980590253),(1038,1139544862318362829),(1039,1085496717980852429),(1040,1139539913106481325),(1042,8929070911221921120426),(1043,1139539913106366621),(1044,1085494517682217105),(1047,8892393620597372199057),(1048,1139544862049927341),(1049,1139544862318100653),(1050,1058460275534078091),(1051,128106460790951),(1053,1139544861982793937),(1054,8707921672962383143112),(1055,113809252556943),(1056,123160135016604),(1057,1139534415615697111),(1058,9298244509318241714379),(1059,1058460275534569670),(1060,1139543212648243404),(1061,113812742332555),(1064,4746653364357731243776642494054534),(1065,626472622208523650349258932401),(1066,936862535436583047),(1067,1085497266528452713),(1069,123155906789409),(1070,75264303254152887746027720),(1071,74962034905761082764812440),(1072,1139543211440201929),(1073,1085497268139139241),(1077,9335151512112900833489),(1078,8892375600151817486536),(1080,1121520016837714127),(1081,103366643605651),(1082,12483739711),(1083,128655075270710),(1084,1053955574717079606),(1085,1085484072322023622),(1086,716158662482149510),(1087,1058448728716075162),(1088,94018647244934),(1089,1094503917571096746),(1090,1058448728715944075),(1091,123709890822301),(1092,102816485294234),(1093,549492486356312090),(1095,1049465718582927530),(1096,1040428282691068039),(1097,7969961800084342595720),(1098,1058449279075868826),(1099,932356186829086859),(1100,8892118868581959327883),(1101,119311374639250),(1102,8486322025257252274310),(1103,8590835771),(1104,1040440927074992270),(1105,896312544523829383),(1106,124807925784691),(1107,1085463728604979342),(1108,936862535235526815),(1110,113811198828694),(1111,8670987641421523443850),(1112,1139543212648112304),(1113,123709823770769),(1114,990895282651816076),(1115,8597218666330316988586),(1116,1040428282691272873),(1117,103366643761299),(1118,1085497266528559277),(1119,279240771163627534),(1120,123709488234649),(1121,1103514961828012178),(1122,83022926962826),(1123,842269349062525062),(1124,9150670557827942441133),(1128,118208171458695),(1130,123709555335325),(1131,1040445877024710791),(1132,123708950847630),(1133,113810125045895),(1135,1049465171377447046),(1136,1035947225669755014),(1137,87421711663243),(1138,1121528814205788361),(1139,129207784546474),(1141,396364601467789343),(1142,123155906691105),(1143,1121528814205796521),(1144,67707520536664406315245599),(1145,846779546095444138),(1146,1135035762783256687),(1147,846779545692659851),(1148,549502933931843634),(1149,133055739748507),(1150,1139543212648366256),(1151,9335169527061367193780),(1153,69519950030899164897984651),(1155,1139543211641249949),(1156,50582501416986),(1157,96217938935951),(1160,118208171581587),(1161,833262699832221838),(1162,2039922),(1164,6862891391048831197206),(1165,96217938968721),(1166,132503232192657),(1167,7969898747490334834833),(1168,1139547610761617589),(1169,1139547611097473245),(1170,91819892392071),(1171,1139544862318485692),(1173,132505379938449),(1174,1013423729169260689),(1175,9335151509361906786461),(1176,71032730677460326759514268),(1177,941344690761965702),(1178,132506252288153),(1179,1040418383730794526),(1181,7969822201690302128264),(1182,9187397382547679944840),(1183,63227824889878),(1184,87421443252359),(1185,576514084792041504),(1186,85768416796697),(1187,130305752514731),(1188,4612231017210392829981),(1191,9335169527061702738093),(1192,1013431426757615773),(1193,8117274542246028517515),(1194,62871780211585455974137882),(1195,549502382296875034),(1196,76171182140359338062487722),(1198,86871888846983),(1199,842273747646120104),(1200,7490224873471770607772),(1201,1058449279075877039),(1204,544998782669103126),(1205,139100906021032),(1206,9298240006267967250602),(1207,114363102224523),(1208,1139513522210095258),(1209,355816808303026193),(1210,846779546028318867),(1211,128658296397871),(1212,517967289300475929),(1213,128655343706227),(1215,128656685785135),(1216,1085463728873529489),(1217,517967839056322615),(1219,1085491220087177392),(1220,846779546430816403),(1221,1040445877024596103),(1222,96217939001489),(1223,6789108968389319221384),(1224,716158662213771398),(1225,941322697374924832),(1226,1139543210836074669),(1227,1085496716705767594),(1228,123709555335313),(1229,1013428677441200273),(1231,1013429227197423769),(1232,9335137998015349260457),(1233,576527830096527407),(1234,626470505813202230350223360140),(1235,576527827814826031),(1236,136905372737756),(1237,123709823328401),(1238,4501523500931586908186),(1239,547222695745580433061920735368),(1240,136904298856652),(1241,1121520017106133149),(1242,136904298856605),(1243,9335174032310597722319),(1244,1085495068646301872),(1245,129206173704365),(1246,139104060121269),(1247,1085497268072161425),(1248,1085494517279621265),(1249,1085495617529675945),(1250,113263389532303),(1251,136904298954956),(1252,123708548259985),(1253,83020846137431),(1254,7674777866107433869448),(1255,9298001285247925452954),(1256,932341891634348167),(1258,1058470170803527819),(1259,16913416315),(1260,932341341542989959),(1261,1058460825156141226),(1263,126457662529583),(1264,842269349196734606),(1265,1139514622124327080),(1266,74959156740737793943404575),(1267,139104126623791),(1268,9335119941277587988510),(1269,128657893843040),(1270,128656685883470),(1271,1139543211641364653),(1272,131955220668463),(1273,1085481872895901865),(1274,113259361722383),(1275,702595628877996046),(1276,1134993974026280990),(1277,711654513434574991),(1279,563016480385064992),(1280,65289927305010855409795206),(1281,1089999761274945598),(1282,534850550051423518200243028102),(1283,16913350779),(1284,995412625906122888),(1285,103916399558813),(1286,549502383035179058),(1287,9150598488137800417432),(1288,9298244509318241558704),(1289,1135035756072149085),(1290,8670811988390866698375),(1292,10469777501),(1294,12483256435),(1295,98967926169768),(1296,128105185681579),(1297,36573806509518714615291935),(1298,136355146326136),(1299,128658296496230),(1300,83565098557457),(1301,67705675501939922676482074),(1302,63227757641750),(1303,102266796204086),(1304,846779545692659869),(1306,131953677680751),(1309,4612231017210728382493),(1310,87421711728779),(1311,4169428079254035374094),(1312,1035913683047768091),(1314,842273747645841542),(1316,71335294263840300300902575),(1320,79171347030041),(1325,15435964527),(1326,15704973435),(1327,1523835),(1329,7674750842310646415500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a089c1eb127d 0xbc1ed417b8762 0x12e42f341998a3e 0x91e3c685ec83f3) (w 0x91a125c7a90f21 0xf64198879f085a 0x1564185811d0cee 0x1c1c0f085e70bde)) (q (w 0x147c12584b70bd6 0x91e3578309005e 0x197c36b82b309c5 0x111c280835b03d6) (w 0x6643c685ed085a 0x1e842f88335048e 0x12dc38384b50bd6 0x4740f085e70976))) (q (q (w 0x92c2ac830b0d5e 0x17bc184802f0a3e 0x145c14482ea8333 0x156418586af03f2) (w 0xafc2f7802f0496 0xc9c0cc83090a3e 0x19ac3c841998d5e 0xbc18486b103c3)) (q (w 0xcd40fc8199048f 0x7e448a824683f3 0x23bc3a441f98332 0x10b430e82d505ae) (w 0x476358811d0612 0xa240d2885707e5 0x143c38a85e7029a 0xf9418485170972)))) (q (q (q (w 0x121c1f6811d0bda 0x1ac448a817d0bd6 0x1e342f342478332 0x91c182824b8972) (w 0xfb408e85ed0bd6 0x1ac448a848702fa 0x92c2f542478332 0x5f41f6811d0bda)) (q (w 0x6643588915090e 0x92c182847a8497 0x66435882470832 0x4742f682c1017e) (w 0x5f41f681f90a2a 0x6643588915090e 0x10fc3f585ec817f 0x5f42f580bf086e))) (q (q (w 0x145c28a86b1122a 0x6640f081990612 0x532017c309005e 0x244c0a640bf82da) (w 0x5f620b8482823b 0x8420ccc86b09c5 0x7e6501802f805e 0x8462d789770a4d)) (q (w 0x177a123c02f0a4d 0x2c4097876f0fea 0x4436d86a90b32 0x6f418088df0036) (w 0x53449085e70d36 0xb3c14286ff069e 0xb5c1ce87fb132a 0x142428582bf0fb2))))) (q (q (q (q (w 0x135426e84750f26 0x12ec25a84170832 0x4625c85410e0e 0xbc17c81c90421) (w 0x68433885e88497 0x13412582fe84d7 0x1664058826b0246 0x52420484b50af2)) (q (w 0x12ec43a82370f92 0x11ec22485690a7e 0x138c25c85410cba 0xb3a125c4ad0022) (w 0x36617f878301b2 0x36403a806503bd 0x81411b850d0496 0x12ec0a484ad09c6))) (q (q (w 0x112c32e84b90a82 0x366008847b0892 0xbc35080750421 0x92e0eb814c846f) (w 0x15e429389770b5e 0x12e42a0844b096a 0x9ae25d802f0ca2 0xc44e869f0421)) (q (w 0x9ac11b82ff059e 0x15e4224856901b2 0x1504008865d08f6 0x12e425d84b5005e) (w 0x7b40fc4011896e 0x65445b821081b3 0x264c2f4419588f2 0xc7c18d88ed005e)))) (q (q (q (w 0x12d406c42378022 0x26dc044839d0e0a 0x36600884b7046e 0x8de20c886309c5) (w 0xc14135c02f1285 0x154c39b8a048563 0xb0618b831f0562 0x10b407882bf1211)) (q (w 0x16242eb8613032a 0x21d41f684b90582 0x82c12f84b509c6 0xbc0a6820504ce) (w 0x141411b831b0976 0x116c30741958a0e 0x13d434582108417 0x21d425a83ed0dfe))) (q (q (w 0x654131819f034a 0xcea0cac4bb005e 0x1a7c0fc42118006 0x12d41f686ff0976) (w 0x1a2c23b875c846f 0x25dc11b42c1862e 0xfb437f82c10b5e 0x1d7211bc195096a)) (q (w 0x102436a42c1887e 0x89c0e3821102ce 0x1d425c89b70d1e 0x59e18b82c10976) (w 0x26dc41984b90d59 0x65411b82c102ce 0x26dc2864167862e 0x1a7c4bb81f8832b)))))) (q (q (q (q (q (w 0x7e625d84b50362 0x142422584770239 0x26dc0cc820509b2 0x26dc382411d80ea) (w 0x65408e85af03f2 0x12d4501416782ce 0x16bc4db870512ee 0xe740ca811d0d3e)) (q (w 0x36401784bb02ce 0x1eaa008c4b70022 0x179206cc42d05aa 0xec16640118022) (w 0x59e2958526823b 0x65601780890a4d 0x12020ccc4e90795 0x221c3bd41f9863e))) (q (q (w 0x4c0714211926a 0x8de20a8482844f 0xb460248325010d 0x2b215ec01b0579) (w 0x5c15040ad869e 0x59e2738166802f 0x19da150c09903f5 0x2762175c9ab1392)) (q (w 0x114c0b342ed82ba 0x120c17b840a82cf 0x1ddc2854309838e 0x63437f430b84be) (w 0x102c1548016862f 0x10540ab8237038e 0x8de22f8526802f 0x6d2197c4630a4d)))) (q (q (q (w 0x1aec3e041b588c6 0xfe42d343378af2 0x19da19dc59b0b46 0x9fc0c943418ffe) (w 0x1f241ff87ba8327 0xd742b143498326 0xb5c3ed434b8986 0x12e41df43558f26)) (q (w 0xb5e16b82fa86b3 0xd5425b83ff0692 0xd263b5819306b2 0x1c6a1acc74f0e65) (w 0xd6e0c587d3097a 0x102c23c816b04e5 0xbc3ac435d896e 0x1d4450889c86e3))) (q (q (w 0xe0e03788d086f7 0x11a21c8c43f0d4d 0xe7e17f83010556 0xf7418e80671332) (w 0x1adc29343a3863a 0x22ca1dfc089005e 0xf2e4cc838908d2 0x65431b84590bdd)) (q (w 0x211c4eb883d07f6 0xf2c33a87a51006 0xde418e87af1392 0x26ac4cc877105c2) (w 0x6521e5c3a30b5e 0xd242db43e5940e 0x19d418e83cb07ca 0x17a21a4c3a31356))))) (q (q (q (q (w 0x6444034137826e 0x112c36343a3910a 0xa5c20543cb828e 0xfc60eb88b8852f) (w 0x421f9c36b0b29 0x13c0e743f99092 0xfee22086c4839f 0x10d2204c3670a41)) (q (w 0x19da211c2cb031e 0x5c432e443b9026 0xec41ee443d87ce 0x7140b2864488d3) (w 0x9945184165831a 0xf9c45882c0838b 0x11be04a89fa8583 0x38407282b90e85))) (q (q (w 0xde01b831888e7 0x23da18cc0fb021d 0x21cc09644958322 0x12ae2778526893f) (w 0x6da256c5b50a4d 0x4dc2cf41b78112 0xbc25541a18342 0x221c3b089c68957)) (q (w 0xb5616a89da89ab 0x254a164c2c90865 0x10ce42d88ed01fa 0xd4a26cc18d085d) (w 0x6ac2eb4353857e 0x1d436f86668357 0xd8442a87a689bb 0x1f8c39a812a86c3)))) (q (q (q (w 0x138e1438a2c89c3 0x1f8c2ae818f0d71 0x86a273c07501aa 0x218433b421b8006) (w 0x13d618d867107ba 0x1bd220dc41b0e81 0x13e600188ed0fc6 0x17ac2f885790921)) (q (w 0x52c11a44918bda 0x14064e187d0846b 0x134220cc4190905 0x4c42ac44d186ce) (w 0x188a098c5870b32 0x37409b450385c6 0x60e0c18898826f 0x64a0dac2770369))) (q (q (w 0x14c400041938566 0x90e27882428003 0x16213bc27f0f35 0x12e41a54059805e) (w 0x6de4f881b68567 0xa21a5c07510a1 0x31c50040298502 0x5e0eb80168a0b)) (q (w 0xb9a1d1c0070745 0x2240dc42e78a2e 0x145604489f68373 0x20ccc45d0331) (w 0x139437540018996 0x145e29786408997 0x6e2014c32b0051 0x6b422741b988ca))))))) (q (q (q (q (q (q (w 0x149606186968a3f 0x132a279c4f30b45 0x14c51f44cb866a 0x14ae37e816480a7) (w 0x22ba297c7850299 0x11443d5452b8a56 0x1204510847a88a3 0x14c6473844101b2)) (q (w 0x14ce2cd80f30ba5 0x5229ac8310a11 0xcc0834541830a 0x14c6298861c8ad3) (w 0x224a2c6c0c1131d 0x25cc2e845958c7e 0x169e2cc85e50ab2 0x13ba2dbc15d0dd9))) (q (q (w 0x1d140e445df897e 0x19ec47180088c27 0x25ba311c2e30dce 0x7b429346378636) (w 0x17a40a083d28c9b 0x17bc18f831b0ab2 0x12d42f9836b0a2e 0x255c2f884bd0bd6)) (q (w 0x15bc32285e714be 0x24061801901a6 0xc0442582bf060a 0x1374044802f0a32) (w 0x1d4095812901da 0x53c3d985f08283 0x1ce42e8889d1106 0x24352803b0072)))) (q (q (q (w 0x139c2df81410036 0x4ac057812909ba 0x117c3ac414180ea 0x23b427c8622897b) (w 0x17a42ac813f0b0e 0x13e652d85ee827f 0x11f219fc4bf067d 0x1d4381868b128e)) (q (w 0x10ac0dd835c8c47 0x724202842e8377 0x146431184770376 0x6ee03a88a90802) (w 0x188e1a3838d10d9 0x4aa04dc09b0bd1 0x1062328c0c30016 0x12d4277441983ae))) (q (q (w 0x7440ea814c896b 0x26d419484d48cab 0x19ae0ae81c889ab 0x1d3218cc09d0631) (w 0x5ee1d8817b0e7a 0x1d843ab874f1335 0x1a2e23181948cf7 0x179a1c5c38b1331)) (q (w 0xe7c3d4468f8986 0x19dc18a85b500ce 0x3bc1cc46978bfa 0xaac33840ef8b42) (w 0x1692338c5fd0cee 0x19c22c7c58f117e 0x10fc1a0469f89ea 0xd06338869f079e))))) (q (q (q (q (w 0x162a21dc43b079d 0x10ea077c51d01de 0x11542c7443b89ea 0x148c1d8839d01de) (w 0xbec15f85b51152 0x19dc18a8301009a 0x3be21d85fd0682 0x22a407786750401)) (q (w 0x16d433b8697062a 0xec41a0843b0bfa 0x806078839881df 0x38a18ac1b30a4d) (w 0x932103c0e9040e 0x1cb21a0c25108de 0xf8c4c143998896 0x10fc3d683948877))) (q (q (w 0x11be0eb89a0872b 0x65218ac02f0629 0x194a291c8210af2 0x143c2258523098a) (w 0x12aa291c2631042 0x1314077858f8112 0xf1a291c4c10a46 0xe1c42e43c78412)) (q (w 0xa0c1fd43818702 0xfee29684fa870f 0x13ee2b789450bd1 0x17ba296ca2b0b89) (w 0x122438746718cba 0x19742f7846b0a4e 0x134c251840d0bea 0xdb4044802f0dba)))) (q (q (q (w 0xdb401783d3060a 0x17cc2b783cd026e 0x16ba09bc6250b7e 0x1df43c441bd837a) (w 0x123405e888086db 0xf4e48d898d1302 0x77a235c71d0a4d 0x17d21f3c3e7087a)) (q (w 0x195c43f44898f16 0x1a5e3c381948cbb 0x19c6206840f0ce1 0x65234fc68b0bd5) (w 0x1a9e3c386a18366 0x187621f87f70c39 0x1ab618e831b0c65 0x224357c02f0f69))) (q (q (w 0x1ade25f858e8d63 0x1ae626185eb08c6 0x1aee2ac82111451 0xb92362c2cb112d) (w 0x131427c42e586ce 0xc0418f858f0daf 0x16ba2c7c00900c2 0x17ac27c8463114e)) (q (w 0x7404480610956 0x1304004858f053a 0x12ae18e87ae803b 0x8da197c32f0bd5) (w 0x17b411bc02f0112 0x2cc2d7458f8d6a 0x181a2c7c0090b1e 0x3b4079859901a2)))))) (q (q (q (q (q (w 0xe6c19a82f28dbb 0x174415f8a5f0dba 0xe840d146dd8012 0x24542f941a3873a) (w 0x68c27b8409066a 0x7943ca85e9027e 0x1b5a09fc02f143e 0x224293813f03ae)) (q (w 0x1cc0e385d1005e 0x240ac89d9030a 0x13842cc86dd0b1e 0xbc197413f94be) (w 0x13140c2c0890b5e 0xcba09fc13f14be 0x16bc26084ef098a 0x28520d1c02f0112))) (q (q (w 0x4fc00481a300e6 0x193200ec5e7003a 0x6cc0178089098a 0x4fe002801d803a) (w 0x22425641a38006 0x13c2d2432f805e 0x4c37444ad8abe 0x7f626081fc89c3)) (q (w 0x892260c6f30ac5 0xc05941fd83fa 0xc036859c8167 0x10c4b7803e80db) (w 0xfe02d877d058e 0x1d1a27bc4650329 0x40b145278292 0x10ba0b1c00f02d2)))) (q (q (q (w 0x267c1ed455f92b2 0x1594306458f87ba 0x167605d868e8acb 0x5ec08c80470899) (w 0xec41ee87610646 0x157c4b689628233 0x21240f0417b831a 0x19364c383dc889b)) (q (w 0xf9e1f38995129d 0xd7236ec72910f9 0xbb436883030856 0x1cc27f829d02ba) (w 0x55c0eb830886bb 0x4c3224309882a 0x101440d40198032 0x6042918234882b))) (q (q (w 0xc0c01e86d48a47 0x5640ad8000807b 0x71c41b830082b7 0x146420384348dbf) (w 0x146636f8482880f 0x48236fc7291159 0xa3c21241218112 0x109623a840a851f)) (q (w 0xc8418d89c50861 0xc8623e848107fa 0x161a218c27f0f89 0x119c36b40f181e2) (w 0x1ba625f85f08daf 0x2022100c3a50401 0x1442ff43a5897e 0x126446140518ac2))))) (q (q (q (q (w 0x210c4084095812a 0x19dc2b344bf83c2 0x179a2b0c93503c2 0xc6c17f4567866a) (w 0xa0415684c08dd7 0x20043ae42ad883a 0x125c2f844c18902 0x1bb64028508892f)) (q (w 0x18ea377c5510bcd 0x2243c542d985b2 0x13a431846f5805e 0x7de0fb85f08e03) (w 0x4c2187c3ad061d 0x115c2f287058692 0xbac244885b025e 0x4c409780890bde))) (q (q (w 0x1bd2244c02f10b6 0x12041a481d90d7e 0x26ac1ef877105c2 0xbac2fa8489065a) (w 0xb8642d812f0262 0x269a244c87f0b5d 0xbc235470f805e 0x1c6e262878688d7)) (q (w 0x17c2327c1d30c9d 0xbc3ef46ab8d56 0x1cd6017877e8e53 0x17c20f8c1f10be1) (w 0x121c25943e987d2 0x195e32b85f08967 0x17c21f7c48707dd 0x12742f8449b8936)))) (q (q (q (w 0x7ee24381fa893b 0x17c2290c02f0a41 0xbc26944a7894e 0x133e01784ce89a7) (w 0x132227ec02f09f9 0x12642f844c9890e 0xfb624383ec8933 0x17c2385c4870e15)) (q (w 0x121c390473f8f5a 0x1d0601787bc8e43 0x1f4a378c02f0de1 0x121c10c4743890e) (w 0x1d1624388fa8433 0x11c2245c48b0be1 0x121c4a74471805e 0x129625285f08e8f))) (q (q (w 0x214a3a4c48711fd 0xbc44f474d890e 0x2de24380b68eab 0xa2a2abc4870aad) (w 0x1b8c2f8428b890e 0x1d6624388248dc7 0x6620bfc17f0be1 0x121c19d4199805e)) (q (w 0xe8e24383a28677 0x13ba204c02f0811 0x121c24844ef890e 0x1d7624388088923) (w 0x8d22bcc4870af1 0x121c19b4235890e 0xe561ca85f0866f 0x190225ec02f0979)))))))) (q (q (q (q (q (q (q (w 0xbc4d14641805e 0xf9e24383e6805f 0xa8232ec65d0be1 0x121c29142a1890e) (w 0x101e24384068a47 0x17c2243c4a90be1 0x3d404d44a98dda 0x17c6095812700ca)) (q (w 0x91a376c3cf048d 0xe0c351475f8bfa 0xe0c00447618202 0x1d8435480a28707) (w 0xf3a051c383019e 0x33c3b086a90986 0xe0c04480a3048e 0x1a41ad40a38bbe))) (q (q (w 0x1d8405186590d3a 0x2448585b68147 0x1a40c7889c86b7 0x1e1c1b843838006) (w 0x174c22e85da8b6f 0x19663a085c08bb7 0x143c2868449095d 0x91607982448893)) (q (w 0x16ba257c97f048d 0x19642e4450d88be 0x22d408381148cb3 0x172422985ca820f) (w 0x1a761ce85208b93 0x12462df81e90921 0x1ba2276c4ed1321 0xe3a3a2c3630e8a)))) (q (q (q (w 0x10dc27e438f875a 0xe9e1d3894889fb 0xa0e141834f08e5 0x5f2102c2050475) (w 0x21c446a417d83b2 0xe244434473936a 0x143a1c4c58f11aa 0x11a6132846905ba)) (q (w 0x16ba2c7c51b0795 0x1d860e581d30f8e 0x423b4c32b105d 0xf3c23e82e309be) (w 0x91c0f185da88fb 0x3401581db03f2 0x13bc2f380e501d6 0x83c0a5823b0112))) (q (q (w 0x7ac109400d828e 0x83c2f3800d0ba2 0x21ec4bf86ae801b 0x16bc289810f0f06) (w 0x74c0d281a70136 0x112c40087ff03b6 0x9a4420402b8502 0xa04259802a8427)) (q (w 0x224225814b001a 0x84c390400d83c2 0xae140844b0e8e 0x26c19281db0901) (w 0x52c2598285125e 0x7e425742138896 0x26c42d89810b5e 0x144c330892f034a))))) (q (q (q (q (w 0xac109834f06a2 0x224277844b001a 0x12bc2d7400d83c2 0x22427786611302) (w 0x84e22581db03f2 0x6ae4bf85730355 0x2604448806300fd 0x6ac2d788c907a6)) (q (w 0x76c0fc8213073a 0x24bc04d885b0be6 0x224277844b028e 0xac00684a103c2) (w 0x9a43a3400d83c2 0x12140d287468057 0xd1c1c78285056e 0x1c2c29a844b071a))) (q (q (w 0x1d22006c14b001a 0x179203fc14b04c6 0x16bc04d81f90e1e 0xff442481c303c2) (w 0xf2c21782d5006e 0x67c367899511fa 0x343a38269034a 0x112c03f808909de)) (q (w 0x74c27b85ae801b 0x91c39680b88357 0x142c25382850de6 0x3422581ab0bca) (w 0x297c0e985af0112 0x51c0a58a1f038a 0x163c225850f076a 0x6ae04d88ed001a)))) (q (q (q (w 0x340d581db0b1d 0x70e1d682848357 0xe6443083cf0629 0x19f41ef81c31026) (w 0x142c25380890356 0x6ae006844b0a1e 0x6ac0e1c1a50b1d 0x1944282400d801a)) (q (w 0x18fc07280e9068a 0xcac27d892b018e 0x216c0fc88bd064a 0x694134844b0136) (w 0x12fc0a3814b0476 0x1d1c37441ab841e 0x15ca006c00d0356 0x25dc2b941ab8d7e))) (q (q (w 0x10bc2f985af14be 0x125c0e98a1f049a 0x142c260851b0932 0x8b42b085e90e8e) (w 0x112c0a3814b0112 0x297c0d541c5801a 0x26c42d81f907a6 0x112c2b085f30bd2)) (q (w 0x2240d2826904c6 0x360e2800d045a 0x26042f2870f0b5d 0x224225809b03f2) (w 0x12d40cf81a504d2 0x248c4d4419f801a 0x6ac0cf885a8357 0x12920cfc00d04d2)))))) (q (q (q (q (q (w 0x7e420883cf0d62 0x67c04d81db0582 0x1da20e2c44b001a 0x1fec48341e1882e) (w 0x16ba0f0c44b03c2 0xa060048213891a 0x22d408a80f7097a 0xade47286fa822b)) (q (w 0x17ac24984c30acd 0x142c25082b70ec2 0xed43fd83850022 0x29442b7855909de) (w 0x23b418685d103d2 0x67c25281c503c2 0x104215bc00d0896 0x17b42488115034e))) (q (q (w 0xadc28988270942 0x83c52885d10ade 0xc3422584a509de 0x67c0e281e111da) (w 0x340d585e9001a 0xfb430e86ec801b 0x9a422584a509de 0x22425b801105c6)) (q (w 0x23943764115920e 0xe340d487fb1092 0x13bc48383b5022a 0x9a422584a50112) (w 0x1a82015c02b022b 0x45432585af12ee 0x297a08ac02b0a36 0x126c355869f049a)))) (q (q (q (w 0x74c50f85af0dfe 0x51c0a581150582 0x112c134802b0a16 0x51c0c080148057) (w 0x120441d8010822b 0x74c464881b08fa 0x112c23084630b5e 0x67e35883ed0bd6)) (q (w 0x8fa0d3c88f0b5d 0x1fc12b85d101e2 0x112c0cf84b70e8e 0x2864135407f8056) (w 0x1204182802b001a 0x1d2a006c5e90896 0x210425282db0a36 0x142c1a683b900fe))) (q (q (w 0x112c00681a50a1e 0x3bc123400d8056 0x297c006802b8112 0x67e120807f0a36) (w 0x112c0cf81c30a1d 0x17420cfc07f122a 0x19c426741a993de 0x142c25085eb062a)) (q (w 0x1cb407785d104c6 0x2240cf81a90cee 0x34225873f0cfa 0x197c11641ab80fe) (w 0x19f40d486770356 0x1fc48a819f0e7e 0x24542f9844b001a 0xd944e5400d80fe))))) (q (q (q (q (w 0x163449d898f0bce 0x99c01389bd090e 0x17943a085ec80ff 0x1fec044807f087e) (w 0x120a03fc1a111da 0x43c29b82ad00fa 0x218410386cd011e 0x141c167814d127a)) (q (w 0x1c002843f0896 0x165404e83b31256 0x1fec2b583b5004e 0x76c32d82ba811f) (w 0x26fc0fc847b11ca 0x24ac3fd856b011e 0x68404e83b311da 0x11c043407f80fe))) (q (q (w 0x7744f9408f83b6 0x9c03f808f029a 0x23b40d087fb1256 0x1a9a03fc85b0766) (w 0x214020800900c2 0x1fc4e088b111e2 0x23b40d0802710b6 0x6cc4bf857280c3)) (q (w 0x67e044880b10c2 0x249c0d989e7048d 0x67c0758209137a 0x99c052893d0be6) (w 0x7640ee85af029a 0x23c1da808900c2 0x216c47681a1004e 0x1042a580e280c3)))) (q (q (q (w 0x8ac2b4419f821a 0x294103810f0192 0x26940ee814d04ce 0x9c047819f11e2) (w 0xa14476892b0342 0x216c1d983b500fe 0x36c23a82bc833f 0x8bc103893b137a)) (q (w 0x23c03f81dd029a 0x38a047c85b004e 0x2140868041118a 0x9c0cf808f11e2) (w 0xa14476892b0342 0x216c1d983b500fe 0x7642d98194811f 0x23c40589eb0d96))) (q (q (w 0x23b4142892b00c2 0x18642d83b50766 0x23b40ec850d0329 0x1b2c40585a309e6) (w 0x216c1d983b5050a 0x89c03d408f80c2 0x434020883f0db2 0x91a03dc087010a)) (q (w 0x26f449381b313d2 0x16bc133893b0412 0x23c03d81d9123a 0x23b40d0892b004e) (w 0x184142807f0112 0x18642d83b3076a 0x2203dc45906e1 0x2444276407f86ba))))))) (q (q (q (q (q (q (w 0x36e22b86b0811f 0x1aba0cfc4570bb9 0x107c49f41a98bf6 0x70e25181e28357) (w 0x123a0e2c1010e85 0x76e002814d02ba 0x127a0f0c06f0cd5 0x78e07f88bb037e)) (q (w 0x78a0fcc453048d 0x8260e2800913c6 0x822113c8890299 0x55e262815702ba) (w 0x36e2f280db0bdd 0x63445d896b03ae 0x19140f0800900ea 0x13140e28699031a))) (q (q (w 0x92c2fd420982ae 0x93c0f78008845b 0x5c0d4422f84be 0x8bc03a83ef029a) (w 0x714044806f0d46 0x8b412341a9898a 0x8242bc808904be 0x1d32116c157038e)) (q (w 0x6c212423f8496 0x93c101822f0a16 0xcda117c3ef025a 0x8be117824b81da) (w 0xb7c101824b049d 0x714116823f045e 0x12dc10481a9038e 0x80e26285e702ae)))) (q (q (q (w 0x102c23c817104e5 0x1b4a0b8c8d7053a 0x3fc09680af09c6 0x80c0b888c7045b) (w 0xfbc0d481c9038e 0x71425b81570412 0x55e2d784c50bce 0x6a60e280750459)) (q (w 0x2427f815d02e1 0x71425b83ef0352 0x6ec0bd4171898a 0x19140f0837b080a) (w 0x5c42628075031a 0x24c3ae41718bce 0x1bc26286a504aa 0x2242bc846a8127))) (q (q (w 0x5c4049818d0353 0x87c2fa409382ae 0x7160f080088377 0x4a407f81010492) (w 0x8262bc81948407 0x191424a81e30389 0x1c7410481c5831a 0x5c0a641c5838a)) (q (w 0x80c0e241e38bf6 0x24e0ab809302e2 0x19fc2fa41578b5e 0x71634585a082e3) (w 0xbf2101c6810329 0x183210fc05b0626 0xf7c0d0420b8416 0x5c60b885d0845b))))) (q (q (q (q (w 0xd5a117c2cf0605 0x19b4123423f8baa 0xc45318284848f 0xc4c02d821f058e) (w 0x16e1d083fa8063 0xcc210fc30f07b1 0x19d423483dd0422 0x92e1d8873d05d6)) (q (w 0x179a134c25d1311 0x1cc41134273866e 0x282113c18d02ca 0x51c2a040a18672) (w 0x156409a8598856f 0x1c942e241358ade 0xaf61b386c88577 0xf0c163c4c30871))) (q (q (w 0x2243b184670ca6 0xb540b38a1285ab 0x7e431342d58112 0xb560448a0705aa) (w 0xb5450381f90c51 0x6c419741f98112 0xb6e05d893e85ab 0x65216fc61d0fe5)) (q (w 0xb7c29842fd879e 0x134076822685bf 0x20d218ac2790aa2 0x5cc07243138626) (w 0x5ce04e83791126 0x62613081890eb1 0x1222192c0890ebd 0x652195c50308ca)))) (q (q (q (w 0x146c2da432f8ca6 0x141415783628663 0x852157c3790cd2 0xeb41ee42158112) (w 0x22408f43378eae 0x48e0448122823f 0x85a092c0890249 0x22429442178112)) (q (w 0xd1e0448740868b 0x24621a6c0890a2d 0x2242b9434f8112 0x666044819886a3) (w 0x19020b3c08902cd 0x22401743578112 0xe3e0448734805f 0x91a1ccc0890cb1))) (q (q (w 0x17ec0ca40898112 0xcf619f833c848f 0x62219fc4b90701 0x105432741898296) (w 0x78e0f183ce8703 0x652049c0a30125 0x1aec09843ad88ae 0x15442e443b391da)) (q (w 0x114c0ca43b5832a 0xf0e25a81948773 0x15ea1e5c75307b9 0x13bc27b43fb92d2) (w 0x10464ef86b087fb 0x1ac220ac05f114d 0x1314039841f8f0e 0x2fc0fe442585e6)))))) (q (q (q (q (q (w 0x8436040bf838e 0x114413f829f003e 0x7f4255836083fb 0xd0c05f852703fb) (w 0x13140e380050006 0x191426387090976 0x14ba14fc159084a 0xbcc277829f0056)) (q (w 0xd0c05f8149044a 0x191426280050006 0xf1a14fc159084a 0xbcc27781fd0056) (w 0xa7c11884c70e12 0x2fc0e38527098a 0x109432280030686 0x362015c00502b2))) (q (q (w 0x7a06cc31b08ee 0xf7c50782b90556 0x71c26283ed01b2 0xac17984bb098e) (w 0x1d2a00fc159084a 0x7f637582910852 0x84409581310b4d 0x3640fe8415003e)) (q (w 0x131425d81c707da 0x724015864505e6 0x1c6a00fc42502b2 0xae0028003003a) (w 0x1ac206cca1d0329 0xbcc00f80d70056 0xae2a8868e803f 0x4a206bc9250011)))) (q (q (q (w 0xb8c3c388910cde 0x17ba0e3ca5100c6 0x71c2c341fd83b2 0x294409e845703fa) (w 0x8a41ad81ec827b 0x17940a084dd0d0e 0x4f6528813d128a 0x6820e3c1410bc9)) (q (w 0x4f606e83cd027a 0x220fec0dd0341 0xc7c1e888d70c92 0x17bc2f685eb00ca) (w 0x143406e86bf09f6 0x7f42d7846308b2 0x37432383cd027a 0x71c2f6413d879a))) (q (q (w 0x116422984570b5e 0x1a1c36f41c78bde 0x8a62f8800883fb 0x16b4118c48d10f9) (w 0xa4604d88ed0d7e 0xa443ad87370451 0x16b435f422991da 0x30c05e80090d0e)) (q (w 0x15bc476809b0452 0x1afa114c13d079a 0x15bc11481c707a6 0x14744ab4291827a) (w 0x2f43bc80ed0a36 0x4f42b783d10012 0x19417f82bf11ae 0xc7c29c82990bce))))) (q (q (q (q (w 0x2f61488229038e 0x3aa03fc4dd00fd 0x652075c239070a 0x118c358413d89ca) (w 0x8e60f487108453 0xa4613387fb0891 0x23b214cc0f30ba1 0x84103429f83a2)) (q (w 0x1a342f942b98192 0xd6e35980088687 0x2aa1c2c9f10329 0x1ac2055c36f12a2) (w 0x130c20843d388b2 0xdf40648022882b 0x16bc03884108047 0x161a212c4c300de))) (q (q (w 0x4aa09dc5590276 0x34e37480d3084a 0xa140a6829502e9 0x8ea0bac049008e) (w 0x21c25c816d098e 0x32401082b901d2 0xa541ef88ec852b 0xa56069822d01a6)) (q (w 0x8a116c0d30459 0x8e1f08887021a 0x3a407180a702e9 0x8c47680210572) (w 0x34c14a822d0192 0x8c1ef885a8047 0x1c342df402381a6 0x16bc26184c70bd6)))) (q (q (q (w 0x21c026805f0396 0x23b401080490102 0x34c1bc863f10b6 0x19ec09a40238046) (w 0x8c0d0810d825e 0x221c1ed402381a6 0x4d4476813106f2 0x5d601182b501a6)) (q (w 0x8b60d0867b025d 0x5d606981750042 0x43214ac4ef048d 0xcf42a742b581a6) (w 0x1405383db110e 0xad41bc80c901c6 0x2b41ed433d82ea 0xde410380e3067a))) (q (q (w 0x5d400282b50192 0x38e35c85ae815b 0x12e411d816d0b72 0x32407482b9098e) (w 0x2b447681a102ea 0x1ad40ca40c981a6 0x7e437c854282eb 0x14242f5842d0bea)) (q (w 0xd9426186e90eca 0x190c1bf85f3071a 0x24ac2f7863f05ba 0x23b40d080c906e6) (w 0x7e60698023015a 0x7e410684b30dd1 0x684064837306fe 0x17aa0fcc0d3015a))))))))) (q (q (q (q (q (q (q (q (w 0x13a41a682b58986 0xdfc2f9850f0bea 0xdcc49585ef05ba 0x18fc1c681f911da) (w 0x2b40d080c90046 0x11941b8402381a6 0x174433280650bca 0x31c04d891b0b5e)) (q (w 0x23e04780ad89f6 0x204041816f0059 0x3260118008805b 0x31c51e80d39222) (w 0x23e056808f0c8e 0x2aa056c13b0add 0x241bc80f7008a 0x8c1d7891107c2))) (q (q (w 0x2ae1bc80ac808b 0x1143ab40f787be 0x16b4071404581ee 0xbdc15740d381a6) (w 0x41404b808b06c6 0x31c33281270066 0x11406980ab015a 0x17d2022c08f0046)) (q (w 0x17442c385f31292 0xcdc1ee839d12a2 0x2ae1ef86e906ee 0x2406783391401) (w 0xca418e80230646 0x2b41b78322815b 0x2ae022808f0156 0x246c4c684c31205)))) (q (q (q (w 0x16ba056c4c700ae 0xcb405580ad070a 0xb2056c08f008a 0xf7c1ba874f0086) (w 0xb602b80231182 0x2ac016831d0159 0x24ca016c08f008a 0x8c060889302e6)) (q (w 0x118415a404386f2 0x17ba022c6b70bca 0x130c02bc5eb06ae 0x11401688ed063e) (w 0x4d41c48130811f 0xb4022808f063a 0x4d446088ec808b 0x2ae02283de811f))) (q (q (w 0x16ba056c47f0b5d 0x5ac20e40c780ce 0x16bc0ec80670906 0x65422a84630bde) (w 0xb42f58045011e 0x27342ca8008819f 0x216c067827f004e 0x11404780230156)) (q (w 0x1e742f740ab805a 0x53413386e90bea 0x940ec829f020e 0x19c0408083073e) (w 0x17ac1b2803f030a 0xdcc14280490be6 0x216c022808f06fa 0x8b401680ab06f2))))) (q (q (q (q (w 0x107c022802d011e 0x13438685ae805b 0x21c04081cb0caa 0xfe02080a501be) (w 0xb625c802d0dd1 0x16ba022c6550b5d 0x5b4074408183b2 0xb2041c025010e)) (q (w 0x43a016c5df0986 0x942043c0a504ba 0xc6400480fd030e 0xb4011804704c2) (w 0x11e476885b0342 0xb42047c2510059 0xcac1a240ab83ba 0x59c2f683130bca))) (q (q (w 0x131c0fd80ab0bde 0xdcc1bf863f0be6 0x9407e80070dd2 0x23b40d08047029a) (w 0x216c01682650bea 0x17b427e82c8819f 0x17ca069c4a302ce 0x17bc37480d30972)) (q (w 0x5340d080250156 0x2ae42d88ed008e 0x17d2065c0cb0465 0x2ae37484ef0156) (w 0x10cc075839d0685 0x34e47681a1004a 0x17aa018c28d0061 0xaa41498083007e)))) (q (q (q (w 0x34c05382850b7e 0x33c05585f50196 0x534047825704ca 0x21c47686e9008e) (w 0xb40d0885b01fa 0xa41958194807f 0xa1401885e5007e 0x7ec05580d3014e)) (q (w 0x17d427780cf0196 0x23b4047825704ca 0x21c0a680070dd2 0xb40d0885b01fa) (w 0x15e411b4029808e 0x6442d780318bda 0x1ba401680290316 0x16340b689ae8053))) (q (q (w 0x21c088814d004a 0x2407d80c1013a 0x68401680230052 0xa602388ed10b6) (w 0xa140a681ef0141 0x30404e891f004a 0x2431f859501f6 0x11c01480410092)) (q (w 0x8c0d0885b11da 0xa8c3a24029805a 0x130c370899907b6 0x394013802d0046) (w 0x24060809f040e 0x9e01483790046 0x2406082830645 0x12e41ed83df0476)))))) (q (q (q (q (q (w 0xa41bc8023098e 0x28241914027804e 0xf6c1ef80090182 0xde401380250046) (w 0x10c1ef40258052 0xde401281310012 0xa408680290046 0xa406e810c8047)) (q (w 0xb8433d8028804b 0x62c0db85ae804f 0x131c3ae403f82f2 0x1aec003803f0dd2) (w 0x9c09880fd0b32 0x235401680230052 0x15bc1bc80270262 0x322003c029004a))) (q (q (w 0x8e01680070e5e 0x49c01a80d50749 0x1cbc01181010252 0x652003c02d000e) (w 0x25fc358402394be 0x9e25184d0804b 0x16ba014c28707e5 0x6042d7402d83a6)) (q (w 0x10637a8616807f 0x16ba021c7310b5d 0xc542d7404782ca 0x17a409b85988093) (w 0x23e4f581948107 0x16ba04ec3e905bd 0x6642ff409f844e 0x189c2d486310143)))) (q (q (q (w 0x2ae1de85d6814f 0x2aa060c4190b5d 0xb6c2f340c98baa 0x33e07d82688197) (w 0x1aa069c6350329 0xd5c2d2406b8baa 0x82c0ca40d58b42 0x187c22d862681bf)) (q (w 0x3960e9811481c7 0x171a074c2ef0bcd 0x175a075c5cb08aa 0x74415b406b80d6) (w 0x41627485f481ef 0xb8c0ba809d0111 0x229c02840898d62 0x5240ef4051809a))) (q (q (w 0xb0449387fd0432 0x1c5204ec43f0e8e 0x10fc237814d073a 0x17a438e800d05ce) (w 0x16bc28e82e30b7e 0x13142e880f308ca 0xe8417341078112 0x3cc08385e90bea)) (q (w 0x41e044851d0ba2 0x2ec1cd82e90249 0xcd407984c50b7e 0x41c00385e70ba2) (w 0x1132083c0890a3a 0x11742f6810d8516 0x8442c340898112 0x8e412d810f8ade))))) (q (q (q (q (w 0x17cc2df85f50223 0x41c26285d10112 0xac2e040898a36 0xae044811b0a66) (w 0x32a083c211069d 0x16fc2f485f306ce 0x19dc39940cb8986 0xc6c145872d1092)) (q (w 0x10fc26185e70196 0x8fa065c4c50056 0x15b208ac5e70176 0x87c1b283c5020e) (w 0xcd405d81150636 0xac2de84c30bce 0x14b2083c0cb098a 0xb944aa411586ce))) (q (q (w 0xb6c2e28275009a 0xcd4079811b022a 0xb6c2df41158be6 0x45418d821f06ca) (w 0x32c08384c30bce 0xae27784c50056 0x15b42c282110191 0xcd437880bb0fe2)) (q (w 0x178c25184c30bce 0x131401585e10b7a 0x3261d485e68057 0x131401580cb8986) (w 0x41e16b87c88057 0xaea015c02b0a35 0x13409241158d0a 0xa644ab82bf05fe)))) (q (q (q (w 0x2242f2831f09de 0x16fc05d811b0766 0xac00385e7098a 0xeb42f2402b8a36) (w 0x1b5c0ca408989de 0x32e2e884ef0196 0x1c2f3861b0bd1 0x19d40e185f4824b)) (q (w 0xafc092892d026a 0x2ec03d89570b5e 0x179c04484c50b7e 0x17cc2f780cb000e) (w 0x46c27782990ba2 0x22ca015c51b0056 0xee42f6407b8762 0xe2445981348113))) (q (q (w 0x4961e382248197 0x13bc37f81790489 0x49209bc1e907da 0x2bc1ce80bf0f0a) (w 0xd9c19a893f0f72 0x131c00280730bce 0x2fe079800102b6 0x822079c6530411)) (q (w 0x3bc39940e381c6 0x162c1088576824b 0x39e3b880e68277 0x16fc05f81250bd1) (w 0x2dc3178849026e 0x3643c381ed0586 0x17cc2e8802b07da 0x287402b85f5143a))))))) (q (q (q (q (q (q (w 0xa9c13e40b78056 0x16c135852105a6 0x90c1cb82590666 0x179c26385bf03d2) (w 0x28742e883a113fe 0x17ac22a845b0946 0x3642f980b70532 0x16ec1cd40bf8056)) (q (w 0x48402686eb057e 0x2fc2f48299143a 0x36401584f90f0e 0x49408885be824b) (w 0x17a405b85f30ba2 0x36401584f9017e 0x2fe1af8394816f 0x16ba088c13b0c19))) (q (q (w 0x17c2d740b38166 0x1c8c3db86ea80bf 0x1e1c3aa41258636 0xbcc06441378ba2) (w 0x2de05b85d10dd2 0x32608d83490765 0x193404281630bd1 0x16bc03381d9114e)) (q (w 0x1e1c23183b3063e 0x17cc2f5802309f2 0x21608d802b016e 0x1bfc40b819d0581) (w 0x67c2e940b78d36 0x185c12d85888237 0x56e28685ec8277 0x58e18188a31139)))) (q (q (q (w 0x19e18f80670a31 0x6520b2c68b0b8d 0x35c38f416781d6 0x35e333807509ba) (w 0x5ae26e83830011 0xd7401c837b0d89 0xbf201cc66700fe 0x1a743f9407f8af2)) (q (w 0x25e42bf416d86ce 0x5e652089ac82e7 0x60640889510ce5 0x16ba0a9c1530b5d) (w 0x6342d74185831e 0x5660ac85ae830f 0x16ba039c0730b5d 0x5542d7415d82ba))) (q (q (w 0x1be03785ae82ab 0x16ba03cc1b100f1 0x75c2d7418d8382 0x6460d88196831f) (w 0x16ba0cbc1b103bd 0x62c2d741998392 0x1a603485ae8317 0x16ba031c0630b5d)) (q (w 0x1d42d7419d837e 0x67e0ea85ae80eb 0x16ba0dbc7170b5d 0x1c642d741bf8e72) (w 0x70e31e85ae8383 0x16ba0e4c4010b5d 0x1b4c2d741cb913a 0x74e3a185ae83a3))))) (q (q (q (q (w 0x16ba0eac8b90b5d 0x109c2d741d791e6 0x77639585ae83b3 0x16ba0efc7e70b5d) (w 0x22bc2d741f984da 0x82e40d85ae840f 0x16ba10cc6450b5d 0x22a42d7421f8d52)) (q (w 0x8b61a585ae844f 0x16ba119c9750b5d 0x27642d742398cf2 0x8fe4f085ae8477) (w 0x16ba121ca490b5d 0x6c405b42458bf2 0x5860d88160816f 0x16ba12cc55d0b5d))) (q (q (w 0x6c437242698c16 0x9d644885ae84db 0x16ba13ec8b70b5d 0x24c42d742218442) (w 0xa1644a85ae8507 0x16ba0c1c1830b5d 0x13642d742878cce 0xa6618b85ae8527)) (q (w 0x16ba00bc0170b5d 0x542d7429f8846 0xa8e1c885ae802b 0x16ba153c3f10b5d) (w 0x1c0c2d742a985da 0xad629285ae855f 0x16ba15bc4e70b5d 0x184c2d742b98a56)))) (q (q (q (w 0x5060a085ae8577 0x16ba160c5b90b5d 0xe042d742c98612 0xb4e0d883e685a3) (w 0x16ba16bc65d0b5d 0x16b42d7406d80da 0x5ee0bd85ae85bb 0x16ba172c9d10b5d)) (q (w 0x148c2d740198032 0xba620385ae85cf 0x16ba176c64f0b5d 0x78c2d742ef918e) (w 0x39607285ae83c7 0x16ba0bec17d0b5d 0x76c2d742f78706 0x7860f085ae83b7))) (q (q (w 0x16ba051c0a30b5d 0x242c2d740938126 0x57e0af85ae8613 0xcc2189c1b11469) (w 0x8c42d743158362 0x7e00f85ae8463 0x16ba0fec1fd0b5d 0x6c40ad431788de)) (q (w 0x19e03385ae82b7 0x16ba04ec1b10139 0x35c2d7405180a2 0x5ae0b585ae81af) (w 0x16ba0b1c1630b5d 0xe42d740f781ee 0x6c600385e68073 0xc6629e854907e9)))))) (q (q (q (q (q (w 0x1852140c2810aa5 0x2142cc413b8276 0x174450e85b6863b 0xca637485e68647) (w 0x4de18e8141026d 0x4dc2f584630045 0x1ba420485e68047 0xcae348809a826f)) (q (w 0x8c610987270461 0x60410881eb0bcd 0xc6c03a83ca8663 0x1ebc13b83ba8667) (w 0x164213bc31b07ba 0x12d402b42018402 0xf0c01143378046 0x168422a85a48673))) (q (q (w 0xd0e4d980ca867b 0xfe21a5c6f50be9 0x1202161c2e30586 0x110418882c50486) (w 0xd5e25c80228487 0xd76182855b0f25 0x7fc025820d022d 0x29420b817d076e)) (q (w 0xc14060814d06ba 0xd3c08f80ed04d6 0x2ac1d0836506d2 0xb0c2f185d70416) (w 0x8c19b824307da 0xce42ec846304b2 0x165c1ab85e70176 0x3061ea84348097)))) (q (q (q (w 0xd5c2f3854d0095 0xa9415882268097 0xad439341178db6 0x45e0fe8117043e) (w 0x15b41b480b50155 0x302055c5d70bce 0x45c47286390852 0x178c19a83a10156)) (q (w 0x12c17b80750bae 0x179c19b83ed0586 0x2ae10780230972 0x5cc0fe85750b25) (w 0x151a05ac617066a 0x1e3c08bc58703fa 0x2ac0f480b50bd2 0x12c10784b90bce))) (q (q (w 0xcdc01183ed0586 0x8c48a83390172 0x2ae0a088ec8097 0x2ac033c08100cd) (w 0x2d611485ea8157 0x2aa05cc0211279 0x12c1078337016a 0x26c2025c023122a)) (q (w 0xcdc02582430636 0x118c0bc40ab8046 0x11cc0b885d1032a 0x2ac25a83ed0586) (w 0x245401183370096 0x12d434b404b8046 0x8c2011c04b0046 0xac2cc404b85ba))))) (q (q (q (q (w 0x83c01c40ab8046 0x65408d80230156 0x7ac4b4403989de 0x71c394411b8ade) (w 0xe605580390283 0xec0c282e9037d 0x249c25084d08077 0x130c0a685e704ce)) (q (w 0x179a0b8c00d062e 0x5c426185f5004e 0x9c0258624804f 0x179a013c5f3041e) (w 0xc5c261814d02da 0x17d20b6c023001a 0x9c2c3816d074e 0xe401185f30bd2))) (q (q (w 0x652013c0ab0ba2 0x174427885e9017a 0x9e0558023004e 0x179c2f9833105e1) (w 0x2ae10782110302 0x17d208dc20f0235 0x2ac086858704b6 0x5b601c80270ba2)) (q (w 0x1644086878f0c61 0x17440f480ab02da 0xba013c0270072 0x174201cc5a50aae) (w 0xac01380390282 0x10ec05b40398046 0x130c2f382bd0ba2 0x17cc01c80270bd2)))) (q (q (q (w 0x19d408d40ab8046 0x1bc408740b78be6 0x43e2fa84a304b6 0x1af426185e7016e) (w 0x17442f980ab01b2 0x2ae01c80270046 0x1ca42cc80bd0bd1 0x8c01580ab0ba2)) (q (w 0x43408781b08057 0xd941ce83c0816f 0x17fc18d866307ba 0x174406c8465016e) (w 0xe405581b10056 0x146c0114027804e 0x8e01184b7004e 0xcba013c02f0c59))) (q (q (w 0x2242f7402b92f6 0x191a017c02312f6 0xe603183090656 0x2262f784530bd9) (w 0x16942d0834d0be5 0x1ad4011832e8157 0xbc28d40b78046 0xb7406b402f816e)) (q (w 0x2f60118174816f 0x12c26180e90b0d 0x130c08985e68097 0x2f40f682c70096) (w 0x16642f985d1041e 0x12e2f48023010a 0x146c074c1ed0329 0x8c35a804b021b)))))))) (q (q (q (q (q (q (q (w 0x3c425f82728097 0x179a078c2110cea 0x130c18d82270052 0x15bc06c81ed0e3a) (w 0x1744017802301e2 0x12c04285990be6 0xa601186b5021a 0xa2025c2910299)) (q (w 0x8c2f686b5046e 0x7b206cc3c30053 0xa425b80d90046 0x9fc311881c8053) (w 0x8c0f680bc81b3 0xcb4040864c81e3 0x43e1088130821b 0x130c1d381170bcd))) (q (q (w 0x17cc2cc85e908be 0x17442f6871d0bea 0x3c40148023041e 0x3c2089c085017a) (w 0x165a089c1130a36 0x2f401185db0666 0x45e0178113010a 0x2dc37583530b0d)) (q (w 0x8c38e85f500ea 0xc7405e8029005e 0x2f40ad8113022e 0x8e07884b70046) (w 0x2142cb833d0e51 0xadc03a812a8053 0x2de01185bf005f 0x8c0b340298052)))) (q (q (q (w 0xa6014802a817b 0xa401182f30b7d 0xae01185be8053 0xa601480f1898a) (w 0x12ec01484b50179 0xa601484b70052 0x1c06b821b0a75 0x35e3e586d4817b)) (q (w 0x44e01584bb0639 0x16406f40b7816e 0x2ce059868101bf 0x18dc1b682230331) (w 0xc6c3758431059e 0xac01480b70166 0x18c205bc11300ea 0xafc09d80010402))) (q (q (w 0x1d4004853701ea 0x1ac15b821f0076 0xac34080b70226 0xadc10f803b027e) (w 0xac263802b0226 0x131c47083de8077 0xec18d801f044e 0xee089802b0052)) (q (w 0x2dc01d81250165 0x44c03a802b0052 0xac179802b0976 0xf2a014c02b098a) (w 0xbc2cc403b8636 0xbc05e8598805f 0x21401180290b7e 0x12ec01185bf098a))))) (q (q (q (q (w 0x592014c0230b7e 0x28ba017c0290046 0xa2011c02f0046 0x8e01186810d3e) (w 0x1400184c70039 0x8e0788022803b 0xa6171838707f1 0xc8a017c84505fd)) (q (w 0x283a011c0f10046 0x8c179406b847a 0xae12080238056 0x8a042c1ef0045) (w 0x97c01140b383e2 0x2f612e8022816f 0x8a078c1870045 0x40401140f58cae))) (q (q (w 0x3f607e80228203 0x8a07cc0f90045 0x3ec01140ff81fe 0x44e126802281f7) (w 0x8a08bc2510045 0x93c011411b84a6 0x4fe13280228277 0x8a0a0c2550045)) (q (w 0x62c011403f807e 0x59e131802282cb 0x8a0b6c2610045 0x1a4c01141718492) (w 0x5d63bb802282e7 0x8a0bcc6a50045 0x22ec011417d83ee 0x6160e980228303)))) (q (q (q (w 0x8a015c02b0f2d 0x764011418783ae 0x6fe10380228317 0x8a0e3c2190045) (w 0x1cbc01140438086 0x75e29f802283a7 0x8a0ecc95f0045 0x25c401141e992c2)) (q (w 0x7c6119802283df 0x8a0fbc2390045 0x6bc01141fd847e 0x7fe1158022835f) (w 0x8a100ca0b0045 0x9a4011416182c2 0x4ce0998022840f 0x8a105c80d0045))) (q (q (w 0x9b4011420d939e 0x8661108022841f 0x8a10dc9d50045 0x1d6401142218dc6) (w 0x89e14180228447 0x8a114c2850045 0xc2c011422b8912 0x8ce14980228463)) (q (w 0x8a11bc2990045 0x11c01142398546 0x8f61d18022808f 0x8a11fc96b0045) (w 0xabc01142418b86 0x9263ae80228487 0x8a11ac2350045 0xd04011424d8572)))))) (q (q (q (q (q (w 0x9463f28022849f 0x8a129c2d70045 0x5ec011406d80da 0x6600c802282f7) (w 0x8a12ac2e70045 0xc3401142599112 0x976177802284b7 0x8a072c0e50045)) (q (w 0x24c01140a38146 0x97e34480228127 0x8a0abc1570045 0x92c0114261948a) (w 0x33e06780228497 0x8a0afc15f0045 0x124011409f813e 0x6260c480228093))) (q (q (w 0x532011c0870045 0x10e02180878382 0x9e4076804d04b2 0x67c16042638aa2) (w 0x99e52e832e84cb 0x20a134ca5d0329 0xbe415084c90e26 0x8ac21a82590492)) (q (w 0xfb407888e7013e 0x1cc13d82e484d7 0xc9413580f284db 0x6cc197426b89de) (w 0x53213fc0f104e7 0x2415d816702aa 0x9fc0be8259022e 0xc940aac26b00da)))) (q (q (q (w 0x289c51185e68507 0x13cc51289ed0bbe 0x3c40aa828310ee 0x17dc1a3860e8507) (w 0xa0e0aa80f10506 0x6540d9849d0499 0x5340a081550bfa 0xa0c08b816704b2)) (q (w 0x194c1f2415584d6 0x1cc021428381e2 0x10e0be82590012 0x554135806d0506) (w 0xa0e24e817a82fb 0x17f40aa8195140e 0x9ac13f814102fa 0xaec039827a82ab))) (q (q (w 0x3d6089818101ea 0x2cc0a6849d0481 0x11c4ae813f0226 0x3b4090804d02be) (w 0x906059808682fb 0x179a0bec17d0b31 0x17cc0be86e9057a 0x55402b84ef04fe)) (q (w 0x2aa02bc0570366 0x13bc2df81b105b6 0x2ae2f981b106ce 0x31c07b82410225) (w 0x90642d88ed027e 0x1cc06381ff0271 0x115420783f48273 0x71c2f585ef029e))))) (q (q (q (q (w 0x9040bd83e30272 0x2f4022826c8273 0x3d442d88ed0266 0x17cc02b80ab0272) (w 0x1160aa806d04fe 0xca2055c6f7037d 0x177c37740f58092 0x4e60ca887709e6)) (q (w 0xd9c14485450b31 0x6c42f985eb0bca 0x11602280570b7e 0x27aa02bc0490bcd) (w 0x17140ca84ef01ea 0x1d940bd414f8b3e 0x1142aa814e8483 0x640eb80e0829f))) (q (q (w 0x27ac1a6426b81e2 0x9940a680a504d6 0x7fc06381fd0042 0x18540d0885b11da) (w 0x18343088155029e 0xfb407a4021808a 0x23a052c5c50156 0x532052c0a50aaa)) (q (w 0x11c08983ed0166 0x23c07880ab01ee 0x23b40ff813f00be 0x84052804110b6) (w 0x554022859f0aaa 0x1ac402480ea8043 0xcbc27780d50bce 0x10648a84b909de)))) (q (q (q (w 0x1160558185037d 0x8202fc9150e0e 0x640ff40418082 0x13404f408f84e2) (w 0x29608f812301da 0x70c0af80b9010d 0x17c07b80f1018e 0x840d0885b11da)) (q (w 0x10f2010c2730082 0x8c40a68087006e 0x106078843f0472 0x10dc2fa84a300b5) (w 0x39402083ed085e 0x3d402dc0f10be6 0xe8409b405f8042 0x10402d805f0b9e))) (q (q (w 0x4142f9802101ca 0x166401080e50082 0xcd41d080c080b7 0x12e42f389150b9e) (w 0x30202fc0f10e0e 0x1244fc85ab066a 0x1c1c25c85e700be 0x104078805b122a)) (q (w 0x1262f4802101ca 0x8402480ad11d9 0x474115404981e2 0x8e41f6849d0952) (w 0x16e07886ff087e 0x1a5a022c3ed0089 0x12402d81050092 0x18d437a40218042))))))) (q (q (q (q (q (q (w 0x8407440498c2e 0x162010c0210366 0xc02c405b803a 0x1ac202dc05b037e) (w 0xcd4301405f8aaa 0x185c0bb84c70182 0x81c0ff805f046e 0x3c4010801d053e)) (q (w 0x1bf404f405f87da 0x16c02f81bf0156 0x84179802107da 0x7400080e280bf) (w 0x297400e80de815b 0x297417e802100be 0x7c202fc02100be 0x17a05cc14d02ce))) (q (q (w 0x1322010c0210976 0x306010805f8146 0x1b40e8879901ad 0x27a06ac0a300ea) (w 0x37e17b825300de 0x70411d80190d29 0x3c401080750396 0x26ec166851081c7)) (q (w 0x2cc24d814d088e 0x1c02075c23f0226 0x5dc02486970812 0x24037804701d6) (w 0x3fc0ef80e30156 0x3c417b80df01f2 0x30401080a30bce 0x1260d980e8808f)))) (q (q (q (w 0x4cc0154047808e 0x13ec094821301c7 0x17ca01cc25b0072 0xa1c50383cf06a2) (w 0x11c01c80c101be 0x640b540c18042 0x640af40d581aa 0x3a41e783e481d3)) (q (w 0xa04031812b01aa 0x30407c810101fe 0x18e01080470072 0x30603a80d50255) (w 0x18c30b84e901a6 0xe601080470072 0xbcc1f6805b0159 0x2bc06281aa808f))) (q (q (w 0x11c301802b043e 0xae051801d05e6 0x164068806f0259 0xbcc0e3807e808f) (w 0x3fc004806f02b2 0x11e01580470202 0x8ac037806904c1 0x864134405b813e)) (q (w 0x8401580470c6a 0x6c06b402b8072 0x1b410f809f03a2 0x37a01cc0a300ea) (w 0x8201cc039008a 0x11448a40218182 0x8417e80210056 0xac25d802b096a))))) (q (q (q (q (w 0xf6426684c88043 0x9f44dc402b8a0e 0xac0bd81dd008f 0x10d41198259006e) (w 0x3c4022809f0452 0x84197806387da 0x13ac3e4406989de 0x2b618d828b06b2)) (q (w 0x8403184c900d2 0xd8c1fb8500818b 0x13bc06282fc81a7 0x1e7a062c02100c6) (w 0x120446f844f0566 0x1cc0ce81bd0316 0x1a418d81250ac6 0x31401f802100c6))) (q (q (w 0x8403184ef05fa 0x77405680d2818b 0x1404c80910172 0x9640a084c90e9e) (w 0x84031828b0492 0x7b41a285f48133 0x17cc03480990173 0x1a60108063018a)) (q (w 0x26e204cc0b303dd 0x3c435040c58836 0x5340c780c5079e 0x1ba401f80f10132) (w 0x266034802104fe 0x842be80c505f9 0x49417e40c5940e 0x26450380c5037a)))) (q (q (q (w 0x3c401f827f0dd2 0x10a04cc0690042 0x53424e824d0dfa 0x45c0a0825902ce) (w 0x2640a08283013e 0x1b402140d380d2 0x34e06982728087 0x127412681e30d41)) (q (w 0x3940ee80150dd2 0x9640a0804301a6 0x3ca00ac0690132 0x1e043dd406981e2) (w 0x4941468733037a 0x132405685630566 0x3c401080690636 0x1a6078857905fa))) (q (q (w 0x90c4ae807b03c9 0x89a03dc15f0382 0xdc01583d90762 0x95426484cd00f6) (w 0xfb4119843502f6 0xc6c3ab84c88057 0xfb401088e70056 0x8405684c88057)) (q (w 0x17cc01580f30172 0xbf201bc069002a 0xde2778037008a 0x1a60b781690319) (w 0x40c04a83b104a1 0x5204ac1810226 0x266078803702fa 0x81416287710151)))))) (q (q (q (q (w 0x2c40078361029a 0x7040b181c7036e 0x484026824102be 0x3c40768021014a) (w 0x1b400a8099011e 0x23e293826e80db 0xdc036849d0225 0x166404c817b01e2)) (q (w 0x44c05e827680db 0x10402381dd0166 0x84078806d01ca 0x266139806d806e) (w 0x312052c4f50041 0x1ba40528125037a 0xdc010803f0132 0x226c39940a580da))) (q (q (w 0x5d40bf848b012e 0x11c37481dd0166 0x1b41f580a50132 0x11e01b80150042) (w 0x166201bc0370dd1 0xde01b85bf00ae 0x2e005800f038d 0x11c01b83cf0271)) (q (w 0x18a007c01501da 0x3c401080450056 0x127437e81be802b 0x3c404f822b0086) (w 0xeac065402b802a 0xb840ff807306c2 0xac00780070042 0x10e0cf8134806f)))) (w 0xb8407880eb0496 0x8f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1035928528602734689),(3,1761313),(5,129201811284014),(6,139104395567159),(7,9150620988540394520608),(8,1139547611097399374),(10,74962071821749632778526766),(11,72846304045474638944608302),(12,129202750808110),(14,13893034119),(15,1058469619772219438),(16,15436873774),(17,815237854552858764),(18,128656685817903),(19,1135039055815196719),(20,9335174030111171854543),(21,74962071821749632778846254),(22,132503030833198),(23,76171219020335036124225678),(24,15704416303),(27,74962071821763378284838958),(28,8671005642624014172206),(29,132506252337294),(30,1053956125547126926),(31,11611234350),(32,1139543212647874606),(33,6530908597301826404385),(34,8671005655819696889902),(35,344404806001030022241519828613186569224225),(36,1917158),(37,9335137978769936285853),(40,614091104866986619638005358607),(41,4169428079254035619857),(44,1117019163707097185),(45,1058446528417579054),(47,9150620988540462194734),(48,9335137991967364071457),(51,1085481321864765486),(52,93469830881326),(53,76171477234209775806546072),(55,87420772081710),(57,113809051148334),(58,113810124955694),(59,7600770212331275804806),(60,7600707155339020124207),(61,23112671049622370843488445700798289438267115946030),(63,128658297176179),(64,132503030603822),(65,74962071794728035014606963),(66,12148170899),(67,810742502336348206),(68,16108044399),(71,76171181924154666487349392),(73,1040426082593824814),(74,626465668892551262306099749002),(77,123155772473377),(78,5132063720829809807805934358913071),(79,129202952192046),(80,9150512870810706599967),(81,14429708334),(83,9298276034513888067704),(85,1058470171071701038),(88,963870386419859479),(89,12148170866),(90,15435980847),(91,16980091061),(94,12685058205),(95,76473708761182573151199346),(96,1035941725963804718),(99,113809185431598),(100,8892344067253883641887),(101,8302025738897377697825),(103,12147990675),(107,70730646913613842355404934),(108,9335151512112833700045),(109,16107815027),(111,71032878224375924099268654),(113,1008893738108370977),(115,68009604453651418717520008),(119,1139537164663234671),(120,15771983918),(124,10671595675),(125,10537361555),(126,10537361547),(127,10671579283),(128,10671579275),(131,1053963822799904966),(134,132506251829294),(135,8892344040315849670689),(136,8892366527523834789912),(137,12617924778),(138,74961665921322414915371040),(139,12617859226),(140,76473413581746696365514897),(141,103366039781530),(144,17594266632206),(145,17594266599438),(151,86871888822305),(152,86871888756769),(154,86871620321313),(157,12617924762),(158,8389550190),(159,16980091037),(160,11946770586),(162,20106885903320517882488529357302497318),(169,100616656707630),(171,8523359626942741372974),(173,15704383535),(174,127004801294382),(176,57128497300358411217584175),(178,11476754478),(182,12684992669),(184,12684976283),(185,10671562899),(187,138553498763357),(188,10671579270),(189,1135039063265132590),(192,12617859219),(193,1085462628623540270),(195,103365905563694),(196,1058445979601313907),(198,96768433111086),(199,132503030800430),(200,1053936882281431087),(201,128658498511049),(202,999534),(203,797231703320035375),(204,93469629595694),(207,97318121644078),(208,123155906756641),(209,117661637206151),(211,1049465718582886446),(212,15705161843),(215,1085496714423672977),(216,704545),(217,1917051),(218,463901001410535466),(219,103915459821614),(220,1080943080708104230),(221,1134992876125446204),(222,97318255845422),(226,1035914783901474846),(227,129203757498414),(228,8892380109248801128494),(231,4169428061659701960721),(233,14429708435),(234,1040428282355720238),(235,12416622762),(236,100617327837352),(237,72846303838283764163731502),(238,132503232192558),(239,792727003308638254),(240,1040424983082360878),(244,914334089859023004),(245,100065759387671),(246,15705358447),(247,139100369076378),(249,109407246106646),(250,914297802283778135),(251,101716369686574),(252,101716235460654),(253,819754100241612915),(255,10537361542),(256,12684951709),(257,1499246),(259,8670793958046955520046),(260,15704416366),(261,846777345595490438),(262,1135006074090520730),(263,1053940179675463727),(264,132506251927705),(266,4464575984431777832985),(267,30239925518358),(269,129207784521867),(270,138553297805468),(272,100616723710066),(273,846776797584769139),(275,8670987631523972481070),(276,129205233991726),(277,129204562903086),(278,579425459516324605921326055470),(279,8634008583782410600586),(280,139104060088490),(281,129758144512046),(282,1139510772894089331),(283,1139543212648316974),(286,8670789457197181001843),(290,1085468126920122414),(291,131957100494970),(292,819748601005752435),(293,139103321694361),(295,846770199038492815),(300,12148097178),(301,16979845277),(302,94018043166766),(303,13892837515),(304,100617327558790),(305,6272284828468485816351),(307,131957100691639),(308,15704973422),(312,711654513434615946),(314,1040428280677720110),(315,76171477306276167078764700),(316,391843406298734606),(325,9335169526510873321587),(327,1085494517682487497),(328,1139543210299138205),(330,131957100494963),(331,8560329705973458714759),(335,1058470171138678830),(339,1085494515199189038),(340,1040445324785672238),(342,74962293200720958181728424),(349,932338592495321134),(356,8892371099300633321518),(360,1085496718316118062),(361,626472622171607629907098492975),(362,131956831371311),(364,8892398120348642025670),(367,1139543212648317134),(368,10604478497),(373,139103321661585),(374,1085496714423746606),(376,684613671532027926),(377,1499250),(379,8671005642624014049326),(382,128658297176186),(387,1116955935345156118),(391,76473192207307015183794383),(393,131953677164591),(394,131949046652975),(396,87349096820260003757482022),(400,4888645093211510583189242364878991),(403,2039910),(407,131957100691578),(413,579418203894988751729802330138),(415,1121525514932789455),(417,9187491972433573027873),(420,123708950913169),(421,2064494),(426,70730646945142892467445960),(429,716157012946329734),(452,123708950945945),(453,1121520016166166673),(455,126457662619695),(460,128656686366774),(473,1085454381278830623),(474,594281947732594317574019473434),(479,1080992564033568798),(484,544983389170819097),(487,128658297176175),(488,1085496716705276043),(489,7718445103),(498,16913350766),(502,15436898419),(503,15705333875),(509,72541157532074942533394454),(510,7718166575),(516,544988887400505376),(520,126457662562351),(522,118211325354031),(546,1139539912234213546),(548,9335137989766931775669),(566,544997684567400496),(568,508963937866612783),(598,8855148803294063091727),(600,138548934877277),(602,2039931),(612,1117019165787865203),(613,563016481593024562),(617,66527433523256),(618,136904298438801),(624,114363102060679),(634,139104395993295),(635,8187928623),(637,123155772538913),(650,85764054704142),(653,1892466),(655,1135037413930401981),(656,53332488683552),(663,1139531664017686696),(680,391843406298734618),(687,9298240006267967348906),(688,139104395993241),(689,74962293200719307437891782),(690,8486511163792654278743),(696,1053955572703813656),(700,15704481907),(718,126997284249623),(728,100615985512601),(766,131956832059503),(771,932332544376094855),(772,9150666047630171045977),(780,968387730009702535),(793,131951059410991),(797,1085491219147604166),(803,123155504037921),(817,132506252411087),(826,139103322103961),(827,139103322218696),(832,1499259),(833,7896026205551691227270),(837,8188125231),(838,563016481593065532),(847,15436038191),(848,1917038),(851,15705358542),(854,1013424829015400495),(856,942190),(865,1008892084880662555),(867,9150670557827942449320),(872,1040445877024571527),(878,716158662683476102),(883,100615985537171),(884,1761394),(888,544999332425162777),(890,1024110),(894,129207784038539),(898,8301967165164052750369),(899,2040035),(902,463901001410535438),(914,68725987016736),(921,1085491220020134095),(923,113810125037703),(925,932336942758183047),(936,136904298930380),(947,549502382632525850),(949,9298244509318241820880),(952,123709622419609),(953,9298244509318174343337),(958,114363102093451),(993,391843406298734621),(1014,4381495706021261461097490666356870),(1016,68724979916829),(1039,1085496717980852429),(1044,1085494517682217105),(1060,1139543212648243404),(1069,123155906789409),(1071,74962034905761082764812440),(1084,1053955574717079606),(1093,549492486356312090),(1106,124807925784691),(1130,123709555335325),(1131,1040445877024710791),(1132,123708950847630),(1133,113810125045895),(1135,1049465171377447046),(1139,129207784546474),(1141,396364601467789343),(1142,123155906691105),(1146,1135035762783256687),(1148,549502933931843634),(1162,2039922),(1179,1040418383730794526),(1184,87421443252359),(1198,86871888846983),(1211,128658296397871),(1221,1040445877024596103),(1227,1085496716705767594),(1236,136905372737756),(1244,1085495068646301872),(1247,1085497268072161425),(1263,126457662529583),(1266,74959156740737793943404575),(1274,113259361722383),(1279,563016480385064992),(1286,549502383035179058),(1287,9150598488137800417432),(1288,9298244509318241558704),(1292,10469777501),(1309,4612231017210728382493),(1326,15704973435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x7dc0a680e10085 0x10e05e810b02da 0x2cc0ee85fd0695 0x77c02380430226) (w 0x3ec07e80190016 0xdc05582e103fe 0x8407880150056 0xf5c42f400b801e)) (q (w 0x1c06588d50712 0x84007800b05c2 0x4340878134802b 0x4fc08c81348057) (w 0xb8401583e50496 0x541e7800f0042 0x141c1ec400b8016 0x27c114800f85ea))) (q (q (w 0x1ec0078094802b 0xb2c3a88447002a 0x239c119804502f6 0x8400580f1086a) (w 0x3e277832f07da 0x1d4426d84d701b1 0x4417182fc802b 0x840058237002a)) (q (w 0x4600784ef07da 0x1daa00ac4b90015 0xc6c4d483550326 0x3c010800b0022) (w 0xcfc1ef4011802a 0x84005831b0022 0x11403f400f801e 0x2e0058915001e)))) (q (q (q (w 0x304005400f80be 0x1bc00c812a8023 0xbdc06f80ff0012 0x44353800f0016) (w 0x4600882fc801f 0x2aa00ac0390015 0x2c38380150182 0x12d4008400b801e)) (q (w 0x892005c00f0016 0x9c40a6815303f2 0x3c4089813f016e 0x75c10e87ec801f) (w 0x40c0a683d90116 0xe243b8834904e2 0x80413b40118636 0x6b4007817b048a))) (q (q (w 0xa7c13082070226 0xbcc1f684bb0466 0x3c40058021003e 0x9841f686fc801f) (w 0x7c04f822b0442 0x56078800b0042 0x2c05583ed05e5 0x2a007c015001e)) (q (w 0x6f42414015898e 0x59400a80d711be 0xc6c2b1800b003a 0x7640a040158042) (w 0x9141568483005a 0x8418d800b002a 0x6605b814c802b 0x7b4005800f04d1))))) (q (q (q (q (w 0x16c133400f801e 0x22016c00f0016 0x7e07f8101003e 0x404051801d0459) (w 0x13bc00f832e803b 0x2c010802d05e6 0x5417e402d801e 0x2c02d8a5d005a)) (q (w 0x7417e4015801e 0xbcc00a801f09de 0x12ec007800b0042 0x8ac350400b8016) (w 0x16fa007c22b0112 0x3c410440158f86 0x4d200ec0f10112 0x7428d401f81c2))) (q (q (w 0x38404140218016 0x166413185be805b 0x63201bc4c30bce 0x10e0d28039880a) (w 0xde01080370015 0x11611a82590299 0x79c2f984cb0be9 0x8402280370362)) (q (w 0x24400f4047801e 0x1a40fd819f011a 0x11c0a481d503f2 0x84007800b006e) (w 0xc02007c00b0a36 0xa74039840b0392 0x12c4346401f82ba 0x1712010c5f50bd2)))) (q (q (q (w 0x17342e785831476 0x166401089e4806f 0xb240a680cf006e 0x130c2f38257007e) (w 0x147a01bc0f107de 0x26e424083ff05b2 0xffc01740478636 0xc6c02381bd007a)) (q (w 0x7c12e813b006e 0x2c164814d03de 0xfc00780f107de 0x53400f825d010a) (w 0xfc007800b0592 0x1dca01bc0f107de 0x5c0a6403d831e 0x11e01f81ef0986))) (q (q (w 0x6ec31880a10c4d 0x4ec12b8599017a 0xdc023803d029a 0x2c00780f107de) (w 0x104c14b403d807e 0x154420486c2808f 0x15c204859e80af 0x16a4028827880af)) (q (w 0x19dc148839900ae 0xe7412e815d008e 0x5c0a6852f010a 0x3c00584c30bce) (w 0xdc07883ef007e 0x15e447c4047807a 0x29c0f385f50946 0xf400584c30bce)))))) (q (q (q (q (q (w 0xde0788037008e 0x5c12e80cf0299 0x23b4040806704ea 0xdc003802b10b6) (w 0x2c078803f07de 0xc840104017801e 0x7740c482ed0886 0x8a412c8257029a)) (q (w 0xa9c02285f3013e 0xde00b800b001e 0x9640ee81a71421 0xf61538045022e) (w 0xf2022c4c30015 0x3c01b800b002e 0x5e08a85ce801f 0x3e005800f0a35))) (q (q (w 0xefc26183b50bcd 0xf619a888a806f 0x179c2a885830b8a 0xc3c1478448808f) (w 0x146145831b059e 0x11c2c0803d0b3d 0x5c40b280ed00a2 0xfc164814d0366)) (q (w 0x97407d84c30bce 0x7407883ef003e 0x5a00fc00f0016 0x1daa00bc5e70aa2) (w 0xc6c1ee810707fe 0x5e00b8598807b 0x2c261801f007a 0x74078800f01da)))) (q (q (q (w 0x6542a88878803f 0x130c07685e70366 0x3c078800b003e 0x2c26185e70676) (w 0x3c400781b301da 0x9d412e401f803e 0x216c47680fb0102 0x2c00e801f0056)) (q (w 0x76005851b001e 0x1a4004808b0059 0x21c0a6803303f2 0x3c3418235016e) (w 0x7e00e800b0552 0x7a415d88a50605 0xb61138181049e 0x7c07380b105e1))) (q (q (w 0x9c4261808b0bce 0xcc0fc80690012 0x111405b8087029a 0x7fc01685f3046a) (w 0x74007800b0552 0x31c0d2808e803f 0x157c2028199031a 0xaa40ff802d003e)) (q (w 0x36c00e800f0016 0xce20281c6803f 0x3b400f8579006d 0x10201bc00b001e) (w 0xaa40ff403d846a 0x4403540418016 0xa9c18d82d10efa 0x2c1548045132e))))) (q (q (q (q (w 0x95c010800f003a 0x17cc01e8041005a 0x4600e8037001e 0x7400880390155) (w 0x1d9a010c00b001e 0xca016c4ef02ee 0x2ac010808100ee 0xdc005800f0022)) (q (w 0x79c2778a0c8043 0x5342f380bd0226 0x5744ae82ed0986 0x4405583e30042) (w 0x7401b82a7001e 0x640c340118016 0x11dc3be80088033 0x77405b82310302))) (q (q (w 0xaa415382350032 0x100c01740198016 0x1662010c1990602 0xc6c010804d0242) (w 0x3b400c84c3002e 0x2c00e8037001e 0x4600881a90022 0x7fc42d8705025d)) (q (w 0x74007800b0552 0x7c2bc82470022 0x6601588ec802f 0x216c04080fb03bd) (w 0x4400b802b0032 0x2c28d801d001e 0x2a007c00b098a 0x12dc0074011896e)))) (q (q (q (w 0x24c28d400f8016 0x3c005803f002f 0x1d40db81168033 0x5ec0218222803b) (w 0xa540518157046a 0x640518157003a 0x2c28d800b001e 0x640a580168033)) (q (w 0x2200cc00f0016 0x404005803f03c2 0x5c00fc00f01fe 0x5e007800b0032) (w 0x6605182d102ad 0x128c37881730ae1 0x64104887911ea 0x17cc00e82350bce))) (q (q (w 0x240518157007e 0x60c00f801103b6 0x2c0ab814b028e 0x146c00b800f0146) (w 0x2e00584c50016 0x1a2c005400f8d3e 0x3e277800e8023 0x48a00bc0310015)) (q (w 0x13dc2f240198b3a 0x3a00ec4ef0016 0x130c007401f896e 0x2c1e985ee8043) (w 0xc6c17582d28057 0xdac1b3856f0bd2 0x161a017c5f30016 0x5441489bf0096))))))) (q (q (q (q (q (q (w 0x10fc091804f0ab2 0x5c005802b001a 0x179c05d801d001e 0x562df85990042) (w 0x5e2d589370329 0x5a018c019001d 0x166c232800f002a 0x179200bc00b0062)) (q (w 0x5e005801700aa 0x16ac2cd893709ed 0x54007800b002e 0x13bc013800a802f) (w 0x130c3048724804f 0x116425688d90c22 0x9c00584b70d62 0x5400b8019009a))) (q (q (w 0x27fc2f94019801e 0xec013c5f50bd2 0x13401085e7096e 0x5400b80190062) (w 0x3e2df8599001e 0x131c0074015898a 0x6625d800e802f 0x1802018c3fd0015)) (q (w 0xfb406d803105be 0x2c4ef8209002a 0x544ef813d002a 0x80c00740318016) (w 0xde165821a8067 0x2c0198313001d 0x3bc42487328073 0x1fc41e481108077)))) (q (q (q (w 0x183419a803b0c42 0x187c302881f0002 0x118c00c801507da 0x68c01c800b0066) (w 0x6018800f002e 0xcc00084c512ed 0x712000c00f0016 0x4340800b002a)) (q (w 0xe2c0984001801e 0x272007c343025e 0x10a42404015827e 0x8c042811b00fa) (w 0x6bc414814d017a 0xc7c17d830101f6 0x56c1e8800903e6 0x2c2df80bb0d62))) (q (q (w 0x216c0d0831f1316 0xac19a801d0766 0x2d426280010362 0x7d431d40178016) (w 0x283c277839d0556 0x324331800f07ba 0x1c1d9831f002e 0x7401580010362)) (q (w 0x4c03c40018b32 0xe3a003c129024e 0x5e00584ef096e 0x9240fd814b0321) (w 0x8f40044019841e 0xc4411740238002 0x8a018c6d1053a 0x25da019c00103a6))))) (q (q (q (q (w 0x1ac400580330986 0x286401785208067 0xbe00e802b0bd2 0x12dc2f3800b002a) (w 0x179c25b80270056 0x9e01484c8802b 0xe8429081730ac9 0x5430680270c42)) (q (w 0x118c01580010046 0x179c00e800b0d62 0x1ac422f85ed0066 0x16430640158016) (w 0x1ac423184bb098a 0x446d80150016 0x5e40004015803a 0x12dc07c802e804f))) (q (q (w 0x400a84c30bce 0x3b426185e7005a 0x17ac000801501f2 0xa6358800b08c6) (w 0x1c4014803112ed 0x7400a8101004e 0xac000800b0d62 0x26c36e8646802b)) (q (w 0x49c094801300ca 0x2504071401384be 0x4c07c809b09f6 0x560008015003a) (w 0x652013c05d0251 0x7ac18340298626 0x1ac423183270ade 0x8600580210bce)))) (q (q (q (w 0xb601b84c507d9 0x58410684f50051 0x82c00486e7019a 0x84340802d04c2) (w 0x54000800b003a 0x2c0ad82090043 0x186420a40218042 0xa601080010016)) (q (w 0x13bc270831b05a9 0x2c25b80170c0e 0x5e00a80010042 0x9c00180070015) (w 0x18aa013c0010042 0x102c206847107f6 0xc6c356842b0992 0x6c2708303060a))) (q (q (w 0x1c439d8607015e 0x40058249004e 0x179c0108005002a 0x2c00c80170052) (w 0xe01080050006 0x34430384c50821 0x2c00080210006 0x30c01180248007)) (q (w 0x42d88173024e 0x22002c0030016 0x30c002800984be 0x40018173024e) (w 0x17ba001c00102f2 0x17942f5855900a6 0xa6c0d184c8800b 0xc03888d70602)))))) (q (q (q (q (q (w 0xac18d801f0002 0x2454000c01d002a 0x5600082f28007 0x146a00bc0010dd1) (w 0x27d438640198002 0x8542f9401b8c66 0xc2b785bf0bd6 0xbcc00580170bce)) (q (w 0x1bd200ec0190002 0x7e2fa800b08c6 0x17aa010c1e7042d 0xe4c2044023803e) (w 0x179c1b3801111d6 0x17a42f985eb002e 0x166400180190b7e 0x5e4ef834a8023))) (q (q (w 0x42012c0190045 0x65c3634011802a 0x4005843f017e 0x3400c801d05d6) (w 0x5c2f282eb0372 0x17ac0a88003003a 0x16fc00880010a36 0x13c28a400d8016)) (q (w 0x2c17585590712 0x17ac006801f003a 0x166400880010a36 0x512006c00105e6) (w 0x54426984630002 0x66c0da40118016 0x103c00881cd08da 0x143a008c00b06ce)))) (q (q (q (w 0x17aa00fc43f00c2 0x10842f480190022 0x17bc00185f30362 0x34170813f003e) (w 0x12001c0250b7e 0x2c007801909aa 0x5400182110362 0x1600682e1003a)) (q (w 0x54420783190285 0x17bc2f585f3039e 0x7406e80010016 0x1084005851b062a) (w 0x8441e685bf0212 0x3417080150006 0x1664002801d0002 0xd6a001c0190092))) (q (q (w 0x1cdc071400582f2 0x5cc002400d8026 0x16001801d1282 0x3e2df801b0bd5) (w 0x17a42f98a190811 0x245437485e704b6 0x6401180010006 0xd401081408023)) (q (w 0x49c0038129015e 0x16fc00680f902a2 0x1400885eb0136 0xc00e800b0032) (w 0x2c2b0800e800b 0x1400e867505d6 0x5a002c0010a36 0x16002800b0032))))) (q (w 0x5cc00287370011 0x4179801d0006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h80 h95 h96 h109 h123 h128 h136
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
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
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1319 82),(R u123 Z2629 123),Z4113⟩,⟨(R Z401 u80 80),(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128),(R Z401 u80 80)⟩,⟨Z658,(R (R Z2009 u111 111) u119 119),Z3220,Z658⟩,⟨Z1051,Z2261,Z3940,Z1051⟩⟩,⟨⟨Z172,(R u123 Z1383 123),Z2700,Z4157⟩,⟨Z489,(R Z1794 u97 97),Z2965,Z489⟩,⟨(R Z748 u143 143),Z2051,(R u63 Z3244 63),(R Z748 u143 143)⟩,⟨(R u82 Z1108 82),(R u45 Z2332 45),Z3975,(R u82 Z1108 82)⟩⟩,⟨⟨Z275,Z1447,Z2782,Z275⟩,⟨Z542,(R u45 Z1866 45),(R u127 (R u123 Z3057 123) 127),Z542⟩,⟨Z795,(R u98 Z2145 98),Z3613,Z795⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 (R u45 Z2394 45) 63),Z4038,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z333,Z1534,(R u63 Z2823 63),Z333⟩,⟨(R Z612 u80 80),(R u98 Z1948 98),Z3112,(R Z612 u80 80)⟩,⟨(R Z966 u81 81),(R u123 Z2216 123),Z3916,(R Z966 u81 81)⟩,⟨(R Z1232 u96 96),(R (R Z2487 u80 80) u128 128),Z4063,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1329 82),(R u123 Z2640 123),Z4120⟩,⟨(R u65 Z434 65),Z1763,Z2919,(R u65 Z434 65)⟩,⟨Z671,Z2020,(R (R Z3224 u125 125) u128 128),Z671⟩,⟨Z1058,Z2267,Z3952,Z1058⟩⟩,⟨⟨Z186,Z1398,Z2736,Z4161⟩,⟨Z501,(R u98 Z1826 98),Z2998,Z501⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2055,(R u63 Z3265 63),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2367,Z3979,(R u82 Z1115 82)⟩⟩,⟨⟨Z288,Z1481,Z2793,Z288⟩,⟨Z547,Z1888,(R u123 Z3068 123),Z547⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3765,(R u82 Z907 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2401 63),Z4045,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z340,Z1546,Z2862,Z340⟩,⟨(R Z616 u80 80),Z1974,(R u63 (R u45 Z3127 45) 63),(R Z616 u80 80)⟩,⟨(R u82 Z999 82),Z2230,Z3922,(R u82 Z999 82)⟩,⟨Z1248,Z2525,(R (R Z4070 u32 32) u96 96),Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1363 u59 59) u155 155),Z2678,Z4137⟩,⟨(R u65 Z446 65),Z1779,(R (R Z2934 u59 59) u185 185),(R u65 Z446 65)⟩,⟨(R Z719 u80 80),Z2040,(R Z3228 u125 125),(R Z719 u80 80)⟩,⟨Z1069,Z2273,Z3959,Z1069⟩⟩,⟨⟨(R u65 Z227 65),Z1424,(R Z2749 u119 119),Z4167⟩,⟨Z518,(R u98 Z1836 98),(R Z3013 u114 114),Z518⟩,⟨Z779,Z2060,(R u63 Z3270 63),Z779⟩,⟨Z1129,Z2371,Z4023,Z1129⟩⟩,⟨⟨Z309,(R (R Z1497 u95 95) u125 125),(R Z2805 u114 114),Z309⟩,⟨Z555,Z1905,(R (R Z3094 u59 59) u188 188),Z555⟩,⟨Z935,(R u98 Z2163 98),Z3866,Z935⟩,⟨Z1211,(R Z2458 u176 176),(R (R Z4050 u32 32) u96 96),Z1211⟩⟩,⟨⟨Z344,(R u63 Z1566 63),(R Z2884 u184 184),Z344⟩,⟨(R u45 Z628 45),(R Z1984 u167 167),(R u63 Z3137 63),(R u45 Z628 45)⟩,⟨(R u82 Z1009 82),Z2252,Z3928,(R u82 Z1009 82)⟩,⟨Z1268,Z2594,(R (R Z4076 u32 32) u96 96),Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1369,Z2691,Z4153⟩,⟨(R u65 Z452 65),Z1789,(R u123 Z2942 123),(R u65 Z452 65)⟩,⟨(R Z723 u80 80),Z2044,(R u63 Z3235 63),(R Z723 u80 80)⟩,⟨(R Z1074 u81 81),(R (R u45 Z2300 45) u173 173),(R (R Z3966 u32 32) u96 96),(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),Z1440,Z2755,(R u65 Z237 65)⟩,⟨Z530,(R u98 Z1840 98),(R u127 (R u123 Z3050 123) 127),Z530⟩,⟨Z786,Z2094,Z3327,Z786⟩,⟨(R Z1154 u151 151),(R Z2377 u109 109),Z4030,(R Z1154 u151 151)⟩⟩,⟨⟨Z329,Z1509,(R u63 Z2815 63),Z329⟩,⟨Z562,(R u98 Z1937 98),(R u123 Z3101 123),Z562⟩,⟨Z960,(R (R Z2195 u59 59) u171 171),(R (R Z3903 u32 32) u96 96),Z960⟩,⟨Z1218,(R (R Z2482 u111 111) u128 128),Z4059,Z1218⟩⟩,⟨⟨Z349,(R u63 Z1572 63),Z2904,Z349⟩,⟨Z647,Z1997,Z3177,Z647⟩,⟨Z1023,Z2256,Z3935,Z1023⟩,⟨(R Z1282 u81 81),(R (R Z2620 u59 59) u179 179),Z4108,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),Z2630,Z4115⟩,⟨(R Z403 u80 80),(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),(R Z403 u80 80)⟩,⟨(R Z666 u109 109),(R (R Z2010 u111 111) u119 119),Z3221,(R Z666 u109 109)⟩,⟨Z1052,Z2262,Z3944,Z1052⟩⟩,⟨⟨Z176,(R u123 Z1387 123),(R Z2721 u181 181),Z4158⟩,⟨Z491,(R Z1795 u97 97),Z2966,Z491⟩,⟨(R Z749 u143 143),Z2052,(R u63 Z3245 63),(R Z749 u143 143)⟩,⟨(R u82 Z1109 82),(R u45 Z2333 45),Z3976,(R u82 Z1109 82)⟩⟩,⟨⟨Z277,(R Z1470 u157 157),Z2783,Z277⟩,⟨Z543,(R Z1875 u33 33),(R u127 (R u123 Z3061 123) 127),Z543⟩,⟨(R Z803 u32 32),(R u98 Z2148 98),Z3639,(R Z803 u32 32)⟩,⟨(R Z1178 u119 119),(R u63 (R u45 Z2396 45) 63),Z4039,(R Z1178 u119 119)⟩⟩,⟨⟨Z334,Z1535,(R u63 Z2824 63),Z334⟩,⟨(R Z613 u80 80),Z1958,(R Z3123 u128 128),(R Z613 u80 80)⟩,⟨(R Z967 u81 81),(R Z2218 u111 111),Z3917,(R Z967 u81 81)⟩,⟨(R Z1233 u96 96),Z2488,Z4064,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1331 82),(R Z2643 u119 119),Z4122⟩,⟨(R u65 Z437 65),Z1765,Z2920,(R u65 Z437 65)⟩,⟨Z703,Z2021,(R (R Z3225 u125 125) u128 128),Z703⟩,⟨Z1063,Z2268,Z3955,Z1063⟩⟩,⟨⟨(R Z190 u66 66),Z1403,Z2745,Z4163⟩,⟨(R Z509 u66 66),(R u98 Z1827 98),Z3003,(R Z509 u66 66)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2056,(R u63 Z3266 63),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2368,Z3980,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1494 u95 95),Z2794,(R Z296 u66 66)⟩,⟨Z548,Z1894,Z3071,Z548⟩,⟨(R u82 Z910 82),(R u98 Z2158 98),Z3774,(R u82 Z910 82)⟩,⟨Z1182,(R u63 Z2402 63),Z4046,Z1182⟩⟩,⟨⟨Z341,(R Z1547 u96 96),Z2865,Z341⟩,⟨(R Z617 u80 80),(R Z1979 u167 167),(R u63 Z3128 63),(R Z617 u80 80)⟩,⟨(R u82 Z1000 82),Z2233,Z3923,(R u82 Z1000 82)⟩,⟨Z1254,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4073 u32 32) u96 96),Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1364 u59 59) u155 155),Z2679,Z4138⟩,⟨(R u65 Z447 65),Z1780,(R (R Z2935 u59 59) u185 185),(R u65 Z447 65)⟩,⟨(R Z720 u80 80),Z2041,(R Z3229 u128 128),(R Z720 u80 80)⟩,⟨(R Z1070 u81 81),(R u45 Z2282 45),Z3960,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),Z1428,(R (R Z2750 u119 119) u125 125),(R u65 Z231 65)⟩,⟨Z519,(R u98 Z1837 98),(R Z3015 u114 114),Z519⟩,⟨Z781,(R u45 Z2070 45),(R u63 Z3272 63),Z781⟩,⟨Z1146,Z2374,Z4025,Z1146⟩⟩,⟨⟨Z310,(R Z1498 u125 125),(R u63 Z2808 63),Z310⟩,⟨Z556,(R u34 Z1917 34),(R (R Z3096 u59 59) u188 188),Z556⟩,⟨Z948,Z2170,Z3895,Z948⟩,⟨Z1212,(R Z2459 u176 176),Z4053,Z1212⟩⟩,⟨⟨Z345,(R u63 Z1568 63),Z2897,Z345⟩,⟨(R u45 Z634 45),Z1985,(R u63 (R u45 Z3138 45) 63),(R u45 Z634 45)⟩,⟨(R u82 Z1010 82),Z2253,Z3929,(R u82 Z1010 82)⟩,⟨Z1273,(R (R Z2615 u59 59) u179 179),(R (R Z4077 u32 32) u96 96),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u123 Z1371 123),Z2692,Z4154⟩,⟨Z455,Z1790,Z2947,Z455⟩,⟨Z724,Z2045,(R u63 Z3236 63),Z724⟩,⟨(R u18 Z1083 18),(R (R u45 Z2302 45) u173 173),Z3969,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1442 u96 96),(R Z2776 u50 50),(R u65 Z238 65)⟩,⟨Z531,(R u98 Z1841 98),(R u127 (R u123 Z3051 123) 127),Z531⟩,⟨Z788,(R (R Z2111 u97 97) u109 109),Z3328,Z788⟩,⟨Z1156,(R Z2380 u109 109),Z4032,Z1156⟩⟩,⟨⟨Z330,Z1510,(R u63 Z2817 63),Z330⟩,⟨Z564,(R u98 Z1942 98),(R u123 Z3105 123),Z564⟩,⟨Z961,(R (R Z2196 u59 59) u171 171),Z3906,Z961⟩,⟨Z1224,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4060,Z1224⟩⟩,⟨⟨Z352,(R u63 Z1573 63),(R (R Z2906 u119 119) u128 128),Z352⟩,⟨Z650,(R (R Z2005 u111 111) u119 119),(R Z3198 u190 190),Z650⟩,⟨Z1032,Z2257,Z3936,Z1032⟩,⟨(R Z1285 u81 81),Z2623,Z4109,(R Z1285 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),(R u123 Z2635 123),Z4118⟩,⟨(R Z404 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2911 u128 128),(R Z404 u80 80)⟩,⟨(R Z669 u109 109),Z2011,Z3222,(R Z669 u109 109)⟩,⟨Z1053,Z2265,Z3945,Z1053⟩⟩,⟨⟨Z184,(R Z1388 u95 95),(R Z2722 u181 181),Z4159⟩,⟨Z497,(R Z1796 u97 97),Z2992,Z497⟩,⟨(R Z750 u143 143),Z2053,(R u63 Z3246 63),(R Z750 u143 143)⟩,⟨(R u82 Z1113 82),(R u45 Z2339 45),Z3977,(R u82 Z1113 82)⟩⟩,⟨⟨Z282,(R Z1473 u157 157),Z2787,Z282⟩,⟨Z544,Z1881,(R u127 (R u123 Z3062 123) 127),Z544⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2152 98),Z3670,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 (R u45 Z2398 45) 63),Z4041,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z335,Z1536,(R u63 Z2826 63),Z335⟩,⟨(R Z614 u80 80),Z1959,(R u63 Z3125 63),(R Z614 u80 80)⟩,⟨(R u82 Z997 82),Z2223,Z3918,(R u82 Z997 82)⟩,⟨(R Z1234 u96 96),Z2499,(R (R Z4067 u32 32) u96 96),(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1332 82),Z2647,Z4135⟩,⟨(R u65 Z440 65),Z1777,Z2929,(R u65 Z440 65)⟩,⟨Z715,Z2031,(R (R Z3226 u125 125) u128 128),Z715⟩,⟨Z1064,Z2269,Z3956,Z1064⟩⟩,⟨⟨(R Z191 u66 66),Z1404,(R (R Z2747 u119 119) u125 125),Z4164⟩,⟨(R Z510 u66 66),(R u98 Z1828 98),Z3004,(R Z510 u66 66)⟩,⟨(R (R Z776 u95 95) u111 111),Z2057,(R u63 Z3267 63),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2369,Z4017,(R u82 Z1120 82)⟩⟩,⟨⟨Z300,(R (R Z1495 u95 95) u125 125),(R Z2802 u114 114),Z300⟩,⟨Z550,(R (R Z1900 u97 97) u109 109),(R (R Z3092 u59 59) u188 188),Z550⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2160 98),Z3810,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1186,Z2435,Z4048,Z1186⟩⟩,⟨⟨Z342,(R Z1548 u96 96),(R Z2881 u184 184),Z342⟩,⟨Z618,(R Z1982 u167 167),(R u63 Z3135 63),Z618⟩,⟨(R u82 Z1007 82),Z2242,Z3924,(R u82 Z1007 82)⟩,⟨Z1262,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4074 u32 32) u96 96),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1366 u59 59) u155 155),Z2680,Z4139⟩,⟨(R u65 Z449 65),Z1781,(R (R Z2938 u59 59) u185 185),(R u65 Z449 65)⟩,⟨(R Z721 u80 80),Z2042,(R u63 Z3232 63),(R Z721 u80 80)⟩,⟨(R Z1071 u81 81),(R (R u45 Z2297 45) u173 173),Z3964,(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),Z1430,(R (R Z2752 u119 119) u125 125),(R u65 Z232 65)⟩,⟨Z522,(R u98 Z1838 98),(R u127 (R u123 Z3045 123) 127),Z522⟩,⟨Z782,(R u45 Z2076 45),Z3317,Z782⟩,⟨(R Z1151 u151 151),Z2375,Z4028,(R Z1151 u151 151)⟩⟩,⟨⟨Z320,(R (R Z1499 u95 95) u125 125),(R u63 Z2811 63),Z320⟩,⟨Z557,(R u98 Z1932 98),(R u123 Z3099 123),Z557⟩,⟨Z949,(R (R Z2191 u59 59) u171 171),Z3896,Z949⟩,⟨Z1214,(R Z2460 u176 176),Z4054,Z1214⟩⟩,⟨⟨Z346,(R u63 Z1569 63),Z2898,Z346⟩,⟨Z645,Z1988,(R u63 Z3139 63),Z645⟩,⟨(R u82 Z1011 82),Z2254,Z3931,(R u82 Z1011 82)⟩,⟨Z1274,(R (R Z2616 u59 59) u179 179),(R (R Z4078 u32 32) u96 96),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u123 Z1376 123),(R Z2697 u114 114),Z4155⟩,⟨Z486,Z1791,(R u123 Z2953 123),Z486⟩,⟨Z736,Z2046,(R u63 Z3238 63),Z736⟩,⟨(R u82 Z1103 82),Z2329,Z3970,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1443 u96 96),(R Z2779 u50 50),(R u65 Z239 65)⟩,⟨Z539,Z1850,(R u127 (R u123 Z3055 123) 127),Z539⟩,⟨Z790,(R (R Z2112 u97 97) u109 109),Z3469,Z790⟩,⟨Z1158,(R u63 (R u45 Z2385 45) 63),Z4034,Z1158⟩⟩,⟨⟨Z331,Z1532,(R u63 Z2820 63),Z331⟩,⟨Z565,(R u98 Z1943 98),(R u123 Z3106 123),Z565⟩,⟨Z962,(R u123 Z2204 123),Z3909,Z962⟩,⟨Z1227,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4061,Z1227⟩⟩,⟨⟨Z382,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2907 u119 119) u128 128),Z382⟩,⟨Z652,(R Z2006 u111 111),(R Z3199 u190 190),Z652⟩,⟨Z1038,Z2258,Z3938,Z1038⟩,⟨(R Z1286 u81 81),Z2624,Z4110,(R Z1286 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1328 82),Z2636,Z4119⟩,⟨(R Z405 u80 80),Z1746,Z2912,(R Z405 u80 80)⟩,⟨(R Z670 u109 109),Z2019,Z3223,(R Z670 u109 109)⟩,⟨Z1057,Z2266,(R (R Z3946 u32 32) u96 96),Z1057⟩⟩,⟨⟨Z185,Z1394,(R Z2726 u181 181),Z4160⟩,⟨Z498,(R u34 Z1810 34),Z2997,Z498⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2054,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2345,Z3978,(R u82 Z1114 82)⟩⟩,⟨⟨Z287,Z1478,Z2788,Z287⟩,⟨Z545,Z1882,(R u127 (R u123 Z3063 123) 127),Z545⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3756,(R u82 Z906 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2399 63),Z4044,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z336,Z1545,Z2859,Z336⟩,⟨Z615,Z1961,(R u63 Z3126 63),Z615⟩,⟨(R u82 Z998 82),Z2229,Z3919,(R u82 Z998 82)⟩,⟨Z1235,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4068 u32 32) u96 96),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1341,Z2652,Z4136⟩,⟨(R u65 Z443 65),Z1778,(R (R Z2933 u59 59) u185 185),(R u65 Z443 65)⟩,⟨(R Z718 u80 80),Z2039,(R (R Z3227 u125 125) u128 128),(R Z718 u80 80)⟩,⟨Z1065,Z2270,Z3957,Z1065⟩⟩,⟨⟨Z194,Z1423,(R (R Z2748 u119 119) u125 125),Z4166⟩,⟨Z512,(R u98 Z1829 98),Z3010,Z512⟩,⟨Z778,Z2059,(R u63 Z3269 63),Z778⟩,⟨Z1126,Z2370,(R (R Z4019 u32 32) u96 96),Z1126⟩⟩,⟨⟨Z308,(R (R Z1496 u95 95) u125 125),(R Z2804 u114 114),Z308⟩,⟨Z551,(R (R Z1903 u97 97) u109 109),(R (R Z3093 u59 59) u188 188),Z551⟩,⟨Z917,(R u98 Z2161 98),Z3816,Z917⟩,⟨Z1192,(R Z2456 u176 176),Z4049,Z1192⟩⟩,⟨⟨Z343,(R Z1552 u96 96),(R Z2883 u184 184),Z343⟩,⟨(R u45 Z622 45),(R Z1983 u167 167),(R u63 (R u45 Z3136 45) 63),(R u45 Z622 45)⟩,⟨(R u82 Z1008 82),Z2250,(R (R Z3925 u32 32) u96 96),(R u82 Z1008 82)⟩,⟨Z1267,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4075 u32 32) u96 96),Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1367 u59 59) u155 155),Z2690,Z4140⟩,⟨(R u65 Z450 65),Z1782,(R u123 Z2940 123),(R u65 Z450 65)⟩,⟨Z722,Z2043,(R u63 Z3234 63),Z722⟩,⟨(R Z1072 u81 81),(R (R u45 Z2299 45) u173 173),Z3965,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),Z1436,Z2753,(R u65 Z233 65)⟩,⟨Z525,(R u98 Z1839 98),(R u127 (R u123 Z3049 123) 127),Z525⟩,⟨Z784,(R u45 Z2083 45),Z3318,Z784⟩,⟨(R Z1153 u151 151),(R Z2376 u109 109),Z4029,(R Z1153 u151 151)⟩⟩,⟨⟨Z328,Z1500,(R u63 Z2814 63),Z328⟩,⟨Z558,(R u98 Z1936 98),(R u123 Z3100 123),Z558⟩,⟨Z950,(R (R Z2193 u59 59) u171 171),Z3897,Z950⟩,⟨Z1215,Z2472,Z4056,Z1215⟩⟩,⟨⟨Z348,(R u63 Z1571 63),Z2901,Z348⟩,⟨Z646,Z1991,(R u63 (R u45 Z3140 45) 63),Z646⟩,⟨Z1021,Z2255,Z3934,Z1021⟩,⟨Z1280,(R (R Z2619 u59 59) u179 179),Z4105,Z1280⟩⟩⟩,⟨⟨⟨Z139,(R u123 Z1382 123),(R Z2699 u114 114),Z4156⟩,⟨Z488,(R Z1793 u97 97),(R Z2963 u125 125),Z488⟩,⟨(R Z747 u143 143),Z2047,(R u63 Z3240 63),(R Z747 u143 143)⟩,⟨(R u82 Z1107 82),(R u45 Z2331 45),Z3972,(R u82 Z1107 82)⟩⟩,⟨⟨Z244,(R Z1445 u96 96),Z2781,Z244⟩,⟨Z541,Z1852,(R u127 (R u123 Z3056 123) 127),Z541⟩,⟨Z792,(R (R Z2115 u97 97) u109 109),Z3496,Z792⟩,⟨Z1167,(R u63 Z2388 63),(R (R Z4035 u32 32) u96 96),Z1167⟩⟩,⟨⟨Z332,Z1533,(R u63 Z2821 63),Z332⟩,⟨Z593,(R u98 Z1944 98),Z3111,Z593⟩,⟨Z963,(R u123 Z2206 123),Z3914,Z963⟩,⟨(R Z1229 u96 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4062,(R Z1229 u96 96)⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1735 98),(R Z2908 u119 119),(R Z400 u80 80)⟩,⟨Z656,(R (R Z2008 u111 111) u119 119),(R Z3200 u190 190),Z656⟩,⟨Z1043,Z2259,Z3939,Z1043⟩,⟨(R u82 Z1316 82),(R u123 Z2628 123),Z4112,(R u82 Z1316 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
