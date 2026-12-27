import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132504104607889) (lf 136904835915945) (lf 141838208024582)) (node (lf 10403094675) (lf 35738221912093) (lf 2039929) (lf 10403094675)) (node (lf 8117414157133615939724) (lf 13758980237) (lf 119856431841296) (lf 8117414157133615939724)) (node (lf 12416524455) (lf 4501428942383386017818) (lf 123159664394326) (lf 12416524455))) (node (node (lf 84122371432583) (lf 4094074931) (lf 129207784521898) (lf 84122371432583)) (node (lf 2080563219) (lf 576496490458316848) (lf 1056879) (lf 2080563219)) (node (lf 53328528793625) (lf 133605361377491) (lf 131951596797976) (lf 53328528793625)) (node (lf 837765199746654346) (lf 123709890977949) (lf 136354475212896) (lf 837765199746654346))) (node (node (lf 112709673787531) (lf 4362543145) (lf 1974385) (lf 112709673787531)) (node (lf 12416393353) (lf 14430052551) (lf 3244301) (lf 12416393353)) (node (lf 123705863954589) (lf 1761367) (lf 123155906297886) (lf 123705863954589)) (node (lf 495422350444281894) (lf 576514084926259232) (lf 495422350444281894) (lf 495422350444281894))) (node (node (lf 11745222795) (lf 33539064487963) (lf 549502383035138098) (lf 11745222795)) (node (lf 120409073885339) (lf 14698520779) (lf 3342691) (lf 120409073885339)) (node (lf 160532187676712) (lf 14430052505) (lf 119859250413626) (lf 160532187676712)) (node (lf 62125695688745) (lf 495452590436827174) (lf 62125695688745) (lf 62125695688745)))) (node (node (node (lf 9799024774) (lf 3959840787) (lf 1117020816129196200) (lf 9799024774)) (node (lf 12013756563) (lf 106115557138589) (lf 70376865202232) (lf 12013756563)) (node (lf 10805829787) (lf 1654982) (lf 131951059927056) (lf 10805829787)) (node (lf 15637815465) (lf 990912328639266970) (lf 1753174) (lf 15637815465))) (node (node (lf 2730307288387953983499) (lf 16443154611) (lf 132507057873069) (lf 2730307288387953983499)) (node (lf 118207768879251) (lf 12953559217) (lf 909407) (lf 118207768879251)) (node (lf 18143888220177) (lf 981902380739747986) (lf 102265050841116) (lf 18143888220177)) (node (lf 4094042157) (lf 123709890863261) (lf 1884262) (lf 4094042157))) (node (node (lf 918828892453707914) (lf 8120639513) (lf 4722875450107926216752) (lf 918828892453707914)) (node (lf 50029859676187) (lf 14430036103) (lf 3178789) (lf 50029859676187)) (node (lf 123705863954577) (lf 423386199232135190) (lf 136350046027806) (lf 123705863954577)) (node (lf 97318524510375) (lf 63229100089443) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 6420178585566483398790) (lf 549472143847866394) (lf 134156727894194) (lf 6420178585566483398790)) (node (lf 120409073868947) (lf 120410282221707) (lf 3285391) (lf 120409073868947)) (node (lf 12081004712) (lf 16711852185) (lf 131953878499386) (lf 12081004712)) (node (lf 35737416572945) (lf 127558852821158) (lf 35737416572945) (lf 35737416572945)))) (node (node (node (lf 9597689991) (lf 133603213615283) (lf 4501501009324950700074) (lf 9597689991)) (node (lf 10182981059645553156114) (lf 1581243) (lf 136905574121656) (lf 10182981059645553156114)) (node (lf 720663361889681550) (lf 13557612686) (lf 86871619387416) (lf 720663361889681550)) (node (lf 32438747504683) (lf 1810525) (lf 131956025983066) (lf 32438747504683))) (node (node (lf 13624270987) (lf 9002857885867424759956) (lf 131957301805228) (lf 13624270987)) (node (lf 118208171532435) (lf 12953460897) (lf 8658034753) (lf 118208171532435)) (node (lf 53328528777233) (lf 7852433429) (lf 123155772080156) (lf 53328528777233)) (node (lf 15906250925) (lf 6510338079) (lf 136355548954736) (lf 15906250925))) (node (node (lf 25840603750407) (lf 136901614280857) (lf 16175169768) (lf 25840603750407)) (node (lf 50029859659787) (lf 7047094345) (lf 3162419) (lf 50029859659787)) (node (lf 123705863938201) (lf 118211594469526) (lf 119858445107246) (lf 123705863938201)) (node (lf 11745452199) (lf 133606435250403) (lf 11745452199) (lf 11745452199))) (node (node (lf 97316510998665) (lf 12550824091) (lf 1675403390463148084) (lf 97316510998665)) (node (lf 1286173) (lf 15772246155) (lf 3187075) (lf 1286173)) (node (lf 6912598055) (lf 16711753881) (lf 119859653066816) (lf 6912598055)) (node (lf 106114751783057) (lf 66528037642343) (lf 106114751783057) (lf 106114751783057)))) (node (node (node (lf 13355835527) (lf 133053390684339) (lf 129758144512202) (lf 13355835527)) (node (lf 1237015) (lf 1532063) (lf 8255266907) (lf 1237015)) (node (lf 35736342749213) (lf 63228026216531) (lf 119856968712216) (lf 35736342749213)) (node (lf 102815948431499) (lf 53332555767837) (lf 126458870415456) (lf 102815948431499))) (node (node (lf 7453250302387237781643) (lf 3355754518) (lf 7449960551) (lf 7453250302387237781643)) (node (lf 1253401) (lf 1745097) (lf 3162371) (lf 1253401)) (node (lf 53330676293657) (lf 1810645) (lf 102265185058846) (lf 53330676293657)) (node (lf 8707709976289488486540) (lf 1843297) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 9731956871) (lf 864792845361676440) (lf 1990771) (lf 9731956871)) (node (lf 120407194837147) (lf 13490512009) (lf 3293509) (lf 120407194837147)) (node (lf 123705863905425) (lf 15101255881) (lf 131953073193006) (lf 123705863905425)) (node (lf 792729753094504590) (lf 1892455) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 792721505079378056) (lf 35738222026797) (lf 134706483601589) (lf 792721505079378056)) (node (lf 121508719730837) (lf 7315497035) (lf 95667175669776) (lf 121508719730837)) (node (lf 126455112851590) (lf 1117015867118911640) (lf 131954281152576) (lf 126455112851590)) (node (lf 132503030833297) (lf 136905372803303) (lf 132503030833297) (lf 132503030833297))))) (node (node (node (node (lf 1138823) (lf 7084346957107568115856) (lf 136905372803273) (lf 1138823)) (node (lf 10403111059) (lf 106115557187757) (lf 70376865300584) (lf 10403111059)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 123154966773776) (lf 8117414157133615890572)) (node (lf 15637749927) (lf 121510733439179) (lf 126458199326806) (lf 15637749927))) (node (node (lf 92919001391241) (lf 7852171315) (lf 1941613) (lf 92919001391241)) (node (lf 2080563207) (lf 576496490458316832) (lf 1056863) (lf 2080563207)) (node (lf 35736342749201) (lf 120410953375891) (lf 136349643374616) (lf 35736342749201)) (node (lf 1053937981860438154) (lf 121510733455517) (lf 1835104) (lf 1053937981860438154))) (node (node (lf 95118293082253) (lf 4362543129) (lf 62129856716849) (lf 95118293082253)) (node (lf 6789122479188201341064) (lf 15503794375) (lf 3178773) (lf 6789122479188201341064)) (node (lf 88521357598865) (lf 51682885648454) (lf 126454441230366) (lf 88521357598865)) (node (lf 495422350444281870) (lf 15101304993) (lf 495422350444281870) (lf 495422350444281870))) (node (node (lf 10671480967) (lf 67624059232307) (lf 134706483716275) (lf 10671480967)) (node (lf 120407194820755) (lf 15772262603) (lf 3342697) (lf 120407194820755)) (node (lf 1417385) (lf 16711868569) (lf 123157785346106) (lf 1417385)) (node (lf 35737416622097) (lf 128108608643271) (lf 35737416622097) (lf 35737416622097)))) (node (node (node (lf 1105927) (lf 7718002739) (lf 1117024664621220008) (lf 1105927)) (node (lf 14161240211) (lf 106115557073053) (lf 16712114409) (lf 14161240211)) (node (lf 10805829783) (lf 13557612686) (lf 136349106503696) (lf 10805829783)) (node (lf 12416524425) (lf 120960977617050) (lf 123159932829786) (lf 12416524425))) (node (node (lf 10403029131) (lf 12685090997) (lf 130307900154029) (lf 10403029131)) (node (lf 87421443301511) (lf 12953559201) (lf 70376932360286) (lf 87421443301511)) (node (lf 35736342732825) (lf 1089988771796639890) (lf 105563585773596) (lf 35736342732825)) (node (lf 11879686315) (lf 995415378645057692) (lf 131957099724906) (lf 11879686315))) (node (node (lf 1171471) (lf 66524816023577) (lf 4722875450107926020144) (lf 1171471)) (node (lf 50031738724379) (lf 15503777927) (lf 3227941) (lf 50031738724379)) (node (lf 123708011454623) (lf 14430134471) (lf 1294366) (lf 123708011454623)) (node (lf 11879702699) (lf 194620672491619) (lf 11879702699) (lf 11879702699))) (node (node (lf 1187857) (lf 549472143847800858) (lf 134156727763122) (lf 1187857)) (node (lf 120409073868939) (lf 129206375243915) (lf 3309941) (lf 120409073868939)) (node (lf 1368103) (lf 16711950537) (lf 136351925076026) (lf 1368103)) (node (lf 62126769446929) (lf 127558852591782) (lf 62126769446929) (lf 62126769446929)))) (node (node (node (lf 13355786375) (lf 133602810945683) (lf 4501501008774590709802) (lf 13355786375)) (node (lf 86321931657363) (lf 1581231) (lf 8255332459) (lf 86321931657363)) (node (lf 1318945) (lf 62128917192721) (lf 102264782405656) (lf 1318945)) (node (lf 32438747488267) (lf 53332555817045) (lf 133055537627226) (lf 32438747488267))) (node (node (lf 11476885643) (lf 3758506022) (lf 7584211051) (lf 11476885643)) (node (lf 118208171532423) (lf 869298094524989600) (lf 8657969249) (lf 118208171532423)) (node (lf 53330676293661) (lf 1745107) (lf 126454307012636) (lf 53330676293661)) (node (lf 12684992653) (lf 6376087639) (lf 1966192) (lf 12684992653))) (node (node (lf 87420906365067) (lf 106115288604825) (lf 132506990739632) (lf 87420906365067)) (node (lf 50031738740763) (lf 7047028745) (lf 3277107) (lf 50031738740763)) (node (lf 123705863938193) (lf 15101255893) (lf 123156980039726) (lf 123705863938193)) (node (lf 96218744414351) (lf 15705358563) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 6493974569610265067656) (lf 846779546229620890) (lf 1675405039931916340) (lf 6493974569610265067656)) (node (lf 3394471143134332141580) (lf 129207314768011) (lf 83572547584016) (lf 3394471143134332141580)) (node (lf 127005338443943) (lf 1117015867253227720) (lf 123158187999296) (lf 127005338443943)) (node (lf 132503030849681) (lf 66527500755017) (lf 132503030849681) (lf 132503030849681)))) (node (node (node (lf 13355901063) (lf 133052988022930) (lf 129758144512170) (lf 13355901063)) (node (lf 2080579607) (lf 1433759) (lf 8255266875) (lf 2080579607)) (node (lf 53328528793629) (lf 133605092925651) (lf 123155503644696) (lf 53328528793629)) (node (lf 129205167038635) (lf 53332555702301) (lf 128657893703776) (lf 129205167038635))) (node (node (lf 15944059559947) (lf 1515577) (lf 7449960495) (lf 15944059559947)) (node (lf 252219172996694036) (lf 1745101) (lf 3187075) (lf 252219172996694036)) (node (lf 53330676293649) (lf 2007253) (lf 105563719991326) (lf 53330676293649)) (node (lf 1433647) (lf 53332689952801) (lf 1433647) (lf 1433647))) (node (node (lf 10671497359) (lf 1116998273120764072) (lf 67627817787443) (lf 10671497359)) (node (lf 102814874558611) (lf 1908937) (lf 3342661) (lf 102814874558611)) (node (lf 123708011454617) (lf 16711950551) (lf 1425454) (lf 123708011454617)) (node (lf 1450033) (lf 61029808365639) (lf 1450033) (lf 1450033))) (node (node (lf 792721505079361672) (lf 35738222026781) (lf 136355885498580) (lf 792721505079361672)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 102264245534736) (lf 6936696433977169445004)) (node (lf 3288670247) (lf 4501428942933745877066) (lf 136352327729216) (lf 3288670247)) (node (lf 106114751733905) (lf 132506789404873) (lf 106114751733905) (lf 106114751733905))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 136905372803241) (lf 1204359)) (node (lf 12013723795) (lf 103916399665309) (lf 576527280542384184) (lf 12013723795)) (node (lf 1302559) (lf 15906480269) (lf 126453501706256) (lf 1302559)) (node (lf 12416589993) (lf 120410684874907) (lf 131955757547606) (lf 12416589993))) (node (node (lf 900812294115631238) (lf 12416622771) (lf 1639371844329504812) (lf 900812294115631238)) (node (lf 5838725143) (lf 576496490458251296) (lf 1007727) (lf 5838725143)) (node (lf 53328528793617) (lf 133605092909203) (lf 1245208) (lf 53328528793617)) (node (lf 1053944578930204810) (lf 121510733389981) (lf 128658296356966) (lf 1053944578930204810))) (node (node (lf 112710479126669) (lf 8120705081) (lf 70926084186161) (lf 112710479126669)) (node (lf 1269787) (lf 13490512007) (lf 3277077) (lf 1269787)) (node (lf 123705863954585) (lf 51682885648406) (lf 128653464518686) (lf 123705863954585)) (node (lf 495422350444249102) (lf 15101296800) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 11745222791) (lf 67623924949035) (lf 133605898215603) (lf 11745222791)) (node (lf 120407194820747) (lf 13758980235) (lf 3342701) (lf 120407194820747)) (node (lf 1482921) (lf 16711950549) (lf 126456320278586) (lf 1482921)) (node (lf 62126769446959) (lf 128108608413863) (lf 62126769446959) (lf 62126769446959)))) (node (node (node (lf 2617319431) (lf 11289920815357093109778) (lf 1925227) (lf 2617319431)) (node (lf 14161436819) (lf 864795044787683500) (lf 136905641238713) (lf 14161436819)) (node (lf 10805829775) (lf 1654926) (lf 1179664) (lf 10805829775)) (node (lf 15637749897) (lf 120960977551514) (lf 126458467762266) (lf 15637749897))) (node (node (lf 10403045515) (lf 12685058197) (lf 132507057627309) (lf 10403045515)) (node (lf 118208171548823) (lf 12953526449) (lf 8658034801) (lf 118208171548823)) (node (lf 53328528777241) (lf 1089990970819895442) (lf 117658213859356) (lf 53328528777241)) (node (lf 12684992683) (lf 6510338139) (lf 136355146301546) (lf 12684992683))) (node (node (lf 25840603766799) (lf 106115288703129) (lf 4722875450107657584688) (lf 25840603766799)) (node (lf 32437673615379) (lf 1035945575462789254) (lf 3260709) (lf 32437673615379)) (node (lf 88521223381137) (lf 14430134423) (lf 105564793733166) (lf 88521223381137)) (node (lf 97318524510351) (lf 194621209362531) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 97316511015053) (lf 549471593488007194) (lf 133605831098546) (lf 97316511015053)) (node (lf 6862900449933387776138) (lf 15772377291) (lf 3342709) (lf 6862900449933387776138)) (node (lf 3154452519) (lf 15101141145) (lf 1523770) (lf 3154452519)) (node (lf 132503030849709) (lf 127008761233574) (lf 132503030849709) (lf 132503030849709)))) (node (node (node (lf 10134610055) (lf 133603213598867) (lf 130307900334283) (lf 10134610055)) (node (lf 99516339658901) (lf 1581215) (lf 8255332443) (lf 99516339658901)) (node (lf 18144022470681) (lf 1728595) (lf 105563317338136) (lf 18144022470681)) (node (lf 58827831894059) (lf 53332555817037) (lf 136354072559706) (lf 58827831894059))) (node (node (lf 13624369291) (lf 3758506006) (lf 7584211047) (lf 13624369291)) (node (lf 711652314142883974) (lf 178126521466952) (lf 8657969217) (lf 711652314142883974)) (node (lf 35736342700049) (lf 14832804051) (lf 131951865233436) (lf 35736342700049)) (node (lf 15906349229) (lf 6376087583) (lf 1982578) (lf 15906349229))) (node (node (lf 9731956875) (lf 136902151184553) (lf 16175169712) (lf 9731956875)) (node (lf 87421711769747) (lf 1646791) (lf 3350935) (lf 87421711769747)) (node (lf 123708011454621) (lf 16711868629) (lf 126455514972206) (lf 123708011454621)) (node (lf 11745452175) (lf 16242229475) (lf 11745452175) (lf 11745452175))) (node (node (lf 720655664502898824) (lf 1548349) (lf 136905641320661) (lf 720655664502898824)) (node (lf 103914386186389) (lf 1053962173263995018) (lf 85771570872336) (lf 103914386186389)) (node (lf 127005338427527) (lf 1008923978503880856) (lf 126456722931776) (lf 127005338427527)) (node (lf 106114751766673) (lf 66527500754985) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 13356032135) (lf 133053390676114) (lf 1062978719843958954) (lf 13356032135)) (node (lf 47830836387863) (lf 105565599940766) (lf 8255135803) (lf 47830836387863)) (node (lf 18144022437905) (lf 133605361361107) (lf 126454038577176) (lf 18144022437905)) (node (lf 129204361715851) (lf 123709890978005) (lf 131956428636256) (lf 129204361715851))) (node (node (lf 9887797121270329483274) (lf 4362543157) (lf 7449927727) (lf 9887797121270329483274)) (node (lf 252219172996694024) (lf 14228750536) (lf 3326211) (lf 252219172996694024)) (node (lf 88521357631641) (lf 16443482325) (lf 117658348077086) (lf 88521357631641)) (node (lf 61026184060967) (lf 576514084926357536) (lf 61026184060967) (lf 61026184060967))) (node (node (lf 11745239183) (lf 1531963) (lf 64329148424243) (lf 11745239183)) (node (lf 120407060603027) (lf 1646729) (lf 3318163) (lf 120407060603027)) (node (lf 123708011454609) (lf 15101255833) (lf 105565599039546) (lf 123708011454609)) (node (lf 26941189365777) (lf 61029808136231) (lf 26941189365777) (lf 26941189365777))) (node (node (lf 3422724115) (lf 33539064438813) (lf 134706416484532) (lf 3422724115)) (node (lf 8117288054694580748428) (lf 14832738507) (lf 105562780467216) (lf 8117288054694580748428)) (node (lf 7046897705) (lf 4501428942933745877018) (lf 1572928) (lf 7046897705)) (node (lf 132504104607913) (lf 132506789404841) (lf 132504104607913) (lf 132504104607913))))) (node (node (node (node (lf 1204363) (lf 3959857203) (lf 1080992019110232232) (lf 1204363)) (node (lf 14161207443) (lf 103916399599773) (lf 70376865300536) (lf 14161207443)) (node (lf 88521357615247) (lf 13624729743) (lf 128652524994576) (lf 88521357615247)) (node (lf 11879653513) (lf 120960977617098) (lf 136353804124246) (lf 11879653513))) (node (node (lf 900812294652502150) (lf 12685058227) (lf 132507057873101) (lf 900812294652502150)) (node (lf 87421443301523) (lf 576496490189815840) (lf 1007711) (lf 87421443301523)) (node (lf 53330676293663) (lf 133605361344659) (lf 86871887822876) (lf 53330676293663)) (node (lf 4094009387) (lf 123709890928797) (lf 131956831289446) (lf 4094009387))) (node (node (lf 918828891648401546) (lf 3825541145) (lf 62129454063665) (lf 918828891648401546)) (node (lf 32437673631771) (lf 15503909063) (lf 3293461) (lf 32437673631771)) (node (lf 106113677910161) (lf 51682885550102) (lf 131951999451166) (lf 106113677910161)) (node (lf 495421800352890894) (lf 1859683) (lf 495421800352890894) (lf 495421800352890894))) (node (node (lf 11745353871) (lf 549472143847866410) (lf 134156727894226) (lf 11745353871)) (node (lf 120409073901723) (lf 129207314784459) (lf 3244399) (lf 120409073901723)) (node (lf 1482925) (lf 15101239449) (lf 128655343566906) (lf 1482925)) (node (lf 62125695688721) (lf 127558852821190) (lf 62125695688721) (lf 62125695688721)))) (node (node (node (lf 2582715319200744800263) (lf 102816485367955) (lf 67627280850987) (lf 2582715319200744800263)) (node (lf 7748434236364146507923) (lf 851282596235411612) (lf 16712016057) (lf 7748434236364146507923)) (node (lf 10671546511) (lf 1622158) (lf 85772107743256) (lf 10671546511)) (node (lf 1400875) (lf 120410617757850) (lf 128657491050586) (lf 1400875))) (node (node (lf 11476787339) (lf 16443220149) (lf 130307833036972) (lf 11476787339)) (node (lf 118207768879239) (lf 12953526433) (lf 8658034785) (lf 118207768879239)) (node (lf 35736342732817) (lf 7852433491) (lf 119857237147676) (lf 35736342732817)) (node (lf 15906218155) (lf 6510338135) (lf 1917034) (lf 15906218155))) (node (node (lf 25840603750411) (lf 136902151184565) (lf 132507057856689) (lf 25840603750411)) (node (lf 32437673615371) (lf 5436416071) (lf 3326245) (lf 32437673615371)) (node (lf 106113677893785) (lf 14430036119) (lf 117659421818926) (lf 106113677893785)) (node (lf 97318524477583) (lf 194621209395299) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 97316511015049) (lf 12550824107) (lf 2007157) (lf 97316511015049)) (node (lf 8043618171440365453450) (lf 14698504331) (lf 3252619) (lf 8043618171440365453450)) (node (lf 3154436103) (lf 16711950489) (lf 117660629778496) (lf 3154436103)) (node (lf 132503030849705) (lf 1908841) (lf 132503030849705) (lf 132503030849705)))) (node (node (node (lf 11208351879) (lf 102266662445202) (lf 130307900137643) (lf 11208351879)) (node (lf 954862087519248530) (lf 1532079) (lf 8255332411) (lf 954862087519248530)) (node (lf 18144022470673) (lf 63227757764691) (lf 117657945423896) (lf 18144022470673)) (node (lf 129204361732267) (lf 53332555816989) (lf 1785946) (lf 129204361732267))) (node (node (lf 13624500363) (lf 3758407702) (lf 7584210991) (lf 13624500363)) (node (lf 963857191810515078) (lf 1679561) (lf 8657838145) (lf 963857191810515078)) (node (lf 53328528744465) (lf 16443416787) (lf 1277980) (lf 53328528744465)) (node (lf 15906218125) (lf 6376054815) (lf 2031736) (lf 15906218125))) (node (node (lf 87420906365063) (lf 136902151184537) (lf 16175136944) (lf 87420906365063)) (node (lf 87421711769739) (lf 15638012103) (lf 3260741) (lf 87421711769739)) (node (lf 106113677861009) (lf 14430150809) (lf 128654538260526) (lf 106113677861009)) (node (lf 11745419407) (lf 16242262243) (lf 11745419407) (lf 11745419407))) (node (node (lf 792721505079378060) (lf 35738222026805) (lf 136905641320629) (lf 792721505079378060)) (node (lf 103914386137229) (lf 1679437) (lf 86871082516496) (lf 103914386137229)) (node (lf 95668787273862) (lf 1117010369560772760) (lf 128655746220096) (lf 95668787273862)) (node (lf 132504104607917) (lf 13282196222757367775272) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 13745036271623) (lf 1482805) (lf 129758144315562) (lf 13745036271623)) (node (lf 5838675991) (lf 1581121) (lf 1056891) (lf 5838675991)) (node (lf 35736342749209) (lf 133604958691475) (lf 128653061865496) (lf 35736342749209)) (node (lf 129205167022219) (lf 123709890977997) (lf 133055940280416) (lf 129205167022219))) (node (node (lf 86321394720907) (lf 3825639449) (lf 13503521126143666995246) (lf 86321394720907)) (node (lf 10268876937) (lf 1630279) (lf 3350935) (lf 10268876937)) (node (lf 88521357631633) (lf 14832803989) (lf 119857371365406) (lf 88521357631633)) (node (lf 61026049810471) (lf 4722803383716721328160) (lf 61026049810471) (lf 61026049810471))) (node (node (lf 10671480971) (lf 33539064487979) (lf 549502933931933746) (lf 10671480971)) (node (lf 120407060603019) (lf 1663051) (lf 3162467) (lf 120407060603019)) (node (lf 7084274890716363292816) (lf 16711868617) (lf 117660227125306) (lf 7084274890716363292816)) (node (lf 26941189333009) (lf 495453140528414758) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 5570453523) (lf 35738221977629) (lf 136355885252788) (lf 5570453523)) (node (lf 8117414157133615939732) (lf 15906480331) (lf 117657408552976) (lf 8117414157133615939732)) (node (lf 11879653543) (lf 4501428942933745811482) (lf 119861129461846) (lf 11879653543)) (node (lf 132503030800529) (lf 136904835915977) (lf 132503030800529) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16e628181e70aa5 0x15360f381eb0a99 0x153427c81e509f9 0x169c21b855489f3) (w 0x10d421e85588a9b 0x1340e1454d8a9a 0x16ee0f182a68aab 0x16f62cc83f10b41)) (q (w 0xa9a2dfc05d0619 0x34c2b145c183d6 0x17161e883e68b87 0xf022e3c3610579) (w 0x127425545c98762 0x173612282328b97 0x102a2e7c2ed070d 0xb9415e45d18306))) (q (q (w 0x7060b881c08ba7 0x15822eac1e5054d 0x169a2ebc4990936 0x15fa2ecc4330872) (w 0x162a2edc3ad075e 0x16062ed85810766 0x176e1d683b10a7d 0x176c2c583b50a81)) (q (w 0x177e0ca81c28bbb 0x178609381230a05 0x13422f1c2150011 0xfc424444d189e2) (w 0x179e11282168bcb 0x17a606e80df0011 0x133c15a84bf09b5 0x17b616383088bd7)))) (q (q (q (w 0x15422e3c3570b8d 0x17c00445ef80ce 0x15cc1d7856e8be3 0x153c1d785528be7) (w 0x152c1db85888a9f 0x38c07280088beb 0x168c1d685968bef 0x17ee10582388bf3)) (q (w 0x17f62b782450b0d 0x17fe2b982450b41 0x12fe0b084bf099d 0x133e2b183af0abd) (w 0x157e2d483f90b65 0x25a300c2c1061d 0x25e116833f01f2 0xc3c184803100d1))) (q (q (w 0xc2417e82bc81f3 0x12742c7422d878a 0x14da19fc5d70ace 0xedc2c345d784f6) (w 0x10ac20e45878a92 0x114220ec2e3032e 0x60c22b4603885a 0x10d42d5460582fe)) (q (w 0xb6c22b46078872 0x16ac21d85588c13 0x10dc21985568b57 0x10ec2cd45578b56) (w 0x6d420f45ab8aa6 0xb2c18741ad835a 0x183625185ba8c17 0x183e0b8804d038d))))) (q (q (q (q (w 0x114a308c20b04d1 0x59c12d46138846 0x614101461582c6 0x16c30685008c2f) (w 0x17be1d685710bde 0x183230cc1710b19 0x2c4004461b8276 0x13c425c461d8166)) (q (w 0x187e0b080010992 0x15da012c2dd0049 0x2310c5ad048a 0x121a25cc4bb0972) (w 0x6c18744bb8492 0x188e12182368037 0x8da312c2050469 0x76c153462782d6))) (q (q (w 0x90c12285228c53 0x18ae0b882368a47 0x3842f480650341 0x82c136462d805e) (w 0x17cc12185168c5f 0xcc01a84208be7 0x18ce17683108c63 0xa9a31ac2ed0b01)) (q (w 0x91430d4637848a 0x128c13d82a28c37 0x8ce10582328c73 0x118231dc2450a75) (w 0xc8c1c7463d8416 0x5c40e2463f81d2 0x190e04d82348c83 0x82c11a46458492)))) (q (q (q (w 0x19261fd84508c8f 0x16322f8c0630be1 0x121a325c599075a 0x18c004464d88de) (w 0x1946176838e8c9f 0x1422329c2dd00f5 0x7942acc55903c6 0x13e42ac46558376)) (q (w 0x195e25185e48ab3 0x15ea32cc2d50579 0xb0c187465b8492 0x197e190838e8cbb) (w 0xaf2016c02d0619 0xe7c1c34661873e 0x199619c82bc8cc7 0xc22333c0670619))) (q (q (w 0xd6415e46698582 0x11540c484088cd7 0xd4c335466d88a2 0x19be16483508cd7) (w 0x19c615e83390715 0xe2a339c36b0579 0xe7c335467585fa 0x19861ce86608cef)) (q (w 0x96233cc2e10615 0x128c226467b844a 0x82430f444d8952 0x8bc23f461f840e) (w 0xadc15d8376845f 0x17ae2f581608cfb 0xa9a33fc1710471 0x12dc2be46818946)))))) (q (q (q (q (q (w 0x1a1618983c08d07 0x17c08880350621 0x1a2619e84668d0f 0xc22345c31d0716) (w 0xb541a8468d85da 0x19d633a838e8d1f 0x119a348c15d0789 0x31c135469387a2)) (q (w 0x1a5e25882a28d2b 0x12aa34cc303085d 0xb64013469b896a 0xfe422b40138026) (w 0xdfe069837e85b3 0xd9e1b683670579 0x76c34ec3ef08ad 0x1a7e12582a70912))) (q (q (w 0xd1a339c3650ce5 0x45c28746a1813a 0x4401346a389e6 0xd42008c07b00ee) (w 0xd401646a5858e 0x1aa602d830e8d4f 0xef2355c0a5068d 0x136c15a4397872e)) (q (w 0x1ab601080c289b7 0x1abe10b80070341 0xc22358c2bf0611 0xb34359c30d0032) (w 0x34c1be42cd8612 0x1ade1a583088d6b 0x11c426c84dd09d5 0xb2c1f644d9856a)))) (q (q (q (w 0xf9c2e883ec8d73 0xfb400b830e8ba3 0xb8c16646bb8596 0x198a35fc2bd0d7b) (w 0xb9c1c3466385ce 0x11b4114847e8d83 0x12b424146c388ce 0x29411a448387e2)) (q (w 0xdfe24e837e8d8b 0xf12363c167042d 0xfe422846c98672 0x1b3612182a68d97) (w 0x17722acc29f0ab1 0x12bc25d45dd8be2 0x1a1625986848d9f 0xdf22edc5ef0bb5))) (q (q (w 0x12f4000437d875a 0x12f626481608003 0x582264c4cb02c1 0x135c15a4161899a) (w 0x10fe273843e856b 0x1322265c4f109bd 0x13a40b044c989de 0xad627482b482c3)) (q (w 0x2263c4dd098d 0xed41bf400189aa 0x13361db86aa86ff 0x6c40b1840908ad) (w 0x135e33684d5885e 0x1376194808d08d1 0xfce1f983f50bd5 0xb321fac0a50689))))) (q (q (q (q (w 0xcd434444df85c2 0x11a419b846c89cf 0xbd601882f4866f 0x10ba274c30f0612) (w 0x13be22884570362 0xca2278c1090715 0x54c1e24087810e 0xbc0d141538752)) (q (w 0x17be31484548bd7 0x1a5a344c49b0955 0x125425546ab84ea 0x1b4e04d86468da3) (w 0x108436ac1af0861 0x179612585e48daf 0x118236cc01906a1 0x12fc27246db878e))) (q (q (w 0x1b76100845689cb 0x106236fc3d10d85 0xb9c20c46e187a2 0xa240b446e3884e) (w 0x138e25f84e28dcb 0xe32373c0df0cbd 0x120a075c0eb05e6 0x8a410b448388de)) (q (w 0xfb416b83e88dd3 0x1bb6049808e8dd7 0xcae1c6808b0655 0xaec1cf82e70cc6) (w 0x1bbe16a85c48cc7 0x13ba1e6c4cb0799 0xa9a378c2b707f6 0xda415e46f38ab2)))) (q (q (q (w 0xe941d182bc86d3 0x108418186d48747 0x18140bb43a58832 0xfe41f383e9003a) (w 0xf9c00e81768dab 0x109c22846f587d2 0x1be621384188def 0xaf237dc4030579)) (q (w 0xf9a1aac35f06aa 0xdc41b4435f87fe 0xcae195838686d3 0x119a1b8c0dd0715) (w 0xb1c1f344dd89ba 0xd0e18c83428dfb 0x1bfe18482d50599 0xcaa380c3330b9d))) (q (q (w 0xb8c15e470385c2 0x1c1e0d781a08e0b 0x22384c41708a9 0xe8c1c6470b80aa) (w 0xbe017830c8e1b 0x1c46178870f8842 0xc22380c3390e01 0xbb42f647138586)) (q (w 0x1be617186f88e2b 0xc3c38bc01702ed 0x1bf416383ed0306 0x1c6e17e86648e33) (w 0x119a38ec2f10619 0x3a41c7471f88ea 0xb8c18640e9864e 0x1c8e17f84508e43))))))) (q (q (q (q (q (q (w 0xc22392c3f90bda 0x100c277472785c6 0xadc35e4729857a 0x1cae1e984e68d7b) (w 0xb1c2f682f5061d 0xadc15d837285eb 0x135617f84d486e7 0x13ba396c227042d)) (q (w 0x135433647238e46 0x1cbe165831089ab 0xcb21b8c32706e1 0x5fc1f547318666) (w 0x22c04186a48e67 0xf9c16d85d08e6b 0xd7e161835e8ba3 0xc3a39bc17f02ed))) (q (q (w 0xc641a24739858a 0x1cf606a81108e77 0x1c0a39fc09d0e75 0xb542744703873e) (w 0x1d0e19d84908e83 0x1d1615e830308a1 0x1d1e18186cb0dfd 0x124423ec33b08f9)) (q (w 0x1d2e1e383de8e93 0xe3a3a6c18f0385 0x1d3e1918351060e 0xc423a8c3d10841) (w 0x1d4e33782c9070a 0xa923aac2c9061d 0x33c000475783ca 0xe9c15e4759819a)))) (q (q (q (w 0xb8c2df43a78752 0x5c0e787368eb7 0xcec1998466839f 0xe1a3aec3d10e6f) (w 0x19ca3afc38d0116 0x109c22a47618dee 0x19e033830e8ec7 0xd9a043c333010d)) (q (w 0x61c009476582a6 0x40a3b3c07500ee 0x5e2040c1010102 0xf4436b41018306) (w 0xb6c15e41798dc2 0x84423b84688daf 0x3fc0d980468ed3 0xb0c15e476b81fa))) (q (q (w 0x88c27584708edb 0x17fc1b1851a88e3 0x4c429344eb8486 0xb2402c830e8edf) (w 0x1dce1e384128ee3 0x168a3bac2e10bd9 0x104a1d8c54b0762 0x12a40e24413832a)) (q (w 0x1de612182348eef 0x119a3bdc0850011 0x11b2374c46d0dd2 0x8a4236477d8642) (w 0x11b2114c32108ce 0x8a61908229042e 0xec2338c6750ce1 0x60c0bb477f8536))))) (q (q (q (q (w 0x1b6c1f3c3e707da 0x18c19285930416 0x1a9418a830f0bba 0xb1c3bf83b1094e) (w 0x104c2c745938b02 0xc441e382df05e2 0x2cc30e810f07ce 0xb1c14c85610b26)) (q (w 0x16041d884a70952 0x1462209c77f0aa2 0x186c121859506c6 0x16c280813b0c1a) (w 0x164e14a857d061e 0x186e02d861b0a01 0x187633682ff0619 0x7942ea83bb0899))) (q (q (w 0x186c30e859107e2 0x171c1b18595048a 0x1e21ddc2c10946 0x115c2808409031a) (w 0x164434081db03c6 0x90c25185950bca 0xc341808766831b 0xd5415381e30a02)) (q (w 0x4e412185db031a 0x15f425183bb0a32 0x6362c982c1052a 0xec21ddc0d70221) (w 0x15442c58581031a 0x636209864b0efe 0x1dda209c2950761 0x16c28181e30096)))) (q (q (q (w 0x154c209857d0762 0x11363bf818d075a 0xc54192863d0b3d 0xb1c1f386a5078e) (w 0x129c22681710b32 0xa642b1877f0aa6 0x2c4002818d075a 0xa82226c5810762)) (q (w 0x122150c27b0946 0xc3403b82ff036e 0x78c2ce850308aa 0x13ac15081db03ca) (w 0x113408880d50a62 0x154c2c080070162 0x158c209857d0efe 0x6341d683b10532))) (q (q (w 0x1a9c16480088093 0xccc33741b7861e 0xec40db81108543 0x6de2c080490bba) (w 0x154c163862b0c95 0x146c12180990efe 0x15f42c081b7015a 0x6341d683b10826)) (q (w 0x16643b983e6889b 0x166c0ca823702e2 0x113418882df05e2 0x2b4004851b0486) (w 0x17740db80990166 0x15f414c85630092 0x6341d685530826 0xec425384a90b02)))))) (q (q (q (q (q (w 0x18c30540498efe 0x63625182a48167 0x10620dbc68f0ce1 0xfaa226c4210e0e) (w 0xb1c1f644eb85b6 0x164e2f883b08aa3 0x15f2087c10f0761 0x1d3c2c445db852a)) (q (w 0xebc024859301c6 0x43e08783b10b46 0x44407287530011 0x164e1d8810f0092) (w 0xb2c16284df06d1 0xa542fe85f3061e 0x12408880e50012 0x18e41d885a3075e))) (q (q (w 0x164c267852d0266 0xa5414c80d90afa 0xebc02483b10222 0x6a072c10f0b46) (w 0xbbc18642c5821e 0x164c16280088b27 0x396072810f0092 0x38c08880b10b11)) (q (w 0x1241d8810f01ca 0xf9a024c5a3075e 0x51c2be40e5858e 0x7940a38572821f) (w 0x154c02483b10b72 0xa942be41478efe 0xf861e383e0858b 0x154e02481090761)))) (q (q (q (w 0x42e024810b0761 0xf7a2dcc1e50d99 0xb1c18745dd87de 0x17ce1a5830e8bcb) (w 0x6da2fec3c907bd 0x154c2fc810b0be6 0x65425382668217 0x5c00c83ec8aa7)) (q (w 0x17ce3a6841e8033 0x42a2fcc3070899 0x42e02483b1021a 0x153e085877f0a9d) (w 0x13fa30dc2990761 0x43e0f381e5021e 0x13fe08586350619 0x15f402481130319))) (q (q (w 0x4f42dc8516831b 0x15f40c6827b0a5a 0x43c30d84cf0826 0x44c1d884a3075e) (w 0x43e2a7810b0092 0x12408984a30b71 0x14c409e851b0a9e 0x43c02483b104f6)) (q (w 0xb120c6c3b10bb6 0x44c1d884a3052a 0x63408781470092 0x43c14c84ce821f) (w 0x1672087c10b0762 0x43c0858585075e 0x51e0b88598821f 0xc3a0c6c10b0b11))))) (q (q (q (q (w 0x1a2a162c4ef05ae 0x12a416282bd0ee6 0xc3417082df094e 0x13fc2cd8195021e) (w 0x16040248109021a 0x133c2a7818d075e 0x42608583b10532 0x43427f85530b35)) (q (w 0x167c105854f0092 0x42c14c84cf0212 0x43e1d8818d075e 0x4f428d809f0ef1) (w 0x82c087827b0a62 0x6341d781090b3e 0xa5414c857d099e 0x12608580490762))) (q (q (w 0x1d0a084c3f907d1 0x42e1f486f50302 0xd9c087c3a90789 0x6061d98596827b) (w 0x13aa0c6c71b0789 0x78c15243af8586 0x104e1e280488763 0x1242253c40308a1)) (q (w 0x10c2267c5e70dae 0x9640b1818508ae 0xda415e82db0922 0x9bc3b482910836) (w 0x11a4233808d099e 0xbfc21042598e6e 0x1acc00444cf8836 0x13ae17f8711011a)))) (q (q (q (w 0x74422a83ed080d 0x13740d0834b0396 0x13ac20c82e705d6 0x179c0b281670922) (w 0xadc267826f042e 0x11a4233808d04b2 0x11403d42598e6e 0x14ec09284fc85d7)) (q (w 0x10a420d44078ae6 0x13fe25a85b289d7 0xfa2296c3d107d9 0xcd4194454f87a2) (w 0xfb61e383ec8aa7 0xf1415b82b90755 0x167e1e384108b03 0xe322dcc19709d5))) (q (q (w 0xc6423040df81be 0x186e12a84908bcf 0x96230ec0e10715 0xb6c377463587a2) (w 0x18f620083e88c73 0x16da325c2ed0619 0x168a338c5a3095e 0xa2c37246818d06)) (q (w 0x1a0e0fb81688517 0x115a162c2b70589 0x4ec2a046d7880a 0x1d1a2f0c5e109ee) (w 0x46c1cb46db8e36 0x1b961d083c4872f 0x177a377c0c704d1 0x5241e245df8876)))))))) (q (q (q (q (q (q (q (w 0xadc15d83748e0f 0x21e1a6808686eb 0x11c2203c5e1080d 0xedc1fa447188b6) (w 0x17861d9873a87eb 0xe0226fc2b709bd 0xed439f47438766 0x1a861db86a08e7f)) (q (w 0x17ba3a3c4af0781 0x12c434f45ef8962 0xd0e1d983428d3f 0x14da1d9c4b50ba9) (w 0x11a23a6c5a30236 0x1b623a7c33708fe 0xf9408046d9802a 0xdc186401d803a))) (q (q (w 0xc3416f87428203 0x1d9e096852a8ea7 0x1da61f486eb0815 0x106c20c80370341) (w 0xfde27183f68ee7 0xf3625e83cd0821 0x10c2271c3190e85 0x19aa3a1c41b099e)) (q (w 0x19439747778752 0xd4416a86648e5f 0xbde17b86728ef3 0x1d0e3a181b10835) (w 0x124430d824f02d1 0xfe408586588c37 0x196617e866a8217 0x1dfe1c680c504d9)))) (q (q (q (w 0x1e0621e843b0b49 0x7123c1c0c70a5d 0x125c3084785809a 0x1e0e06987828c23) (w 0x17823c3c2ad08a5 0x26c28b4789813e 0xac0234517814a 0x149a015c10301fe)) (q (w 0x140a023c0cb01a6 0x6da3c5c11d0242 0x29411b478d8642 0x90c08f82a28f1f) (w 0x195427c85788f23 0x5d60ba86b889f3 0x1d7a32ac0590c15 0xbb435946b985da))) (q (q (w 0x33e06784b88f27 0x18f23cac3f90921 0xc3a0b9c3d102e6 0x184a31ec45707c6) (w 0xb8c20f461387de 0xb9c20f4797884e 0xcdc1944799884e 0x5541e2432988da)) (q (w 0x1c0e15d87028f37 0x8d23cec0dd0ca1 0x1ce415e426384c6 0xcbe19784728e73) (w 0x115a13dc27b0ddd 0x1be408544038806 0xaf2085c3d10b8a 0x11ce22a86090606))))) (q (q (q (q (w 0x8ca304c6c9078a 0x3340674233837a 0x33e31c82bc819b 0x187a31cc1530ce5) (w 0x6440c9816f02da 0xea61d486728ddf 0xcbc230479f878a 0x132c27683cb08be)) (q (w 0x14f2197c4bd097e 0xce423943cb8a2e 0xbb4387844c88bf 0x6ac0d8841e8997) (w 0x115c21686fa8357 0x10c03b44ed88aa 0x109627284248a7b 0x1692272c1590789))) (q (q (w 0x18da2d2c5d90c0e 0xf6c23045d983c6 0xff61fe845687b7 0x155231bc31507e9) (w 0xc641fa41e383c6 0x10ae215841e8df7 0x16d23d0c4330b21 0x14523d1c597092a)) (q (w 0x144232dc5230cb6 0x145e1a08517013e 0x16ca275c19b09d5 0xfe408547a58d3e) (w 0x1e9e38284188217 0xd0a3d4c43d0c81 0x9142ea4343857e 0x1eae122850a8bab)))) (q (q (q (w 0xe661cd839909b5 0x14f21cdc0a50afd 0x6f411b453d83f2 0x15341e88556837b) (w 0x1eb619e80fe8aff 0x165a3d7c0950185 0x12c42ea47b1893a 0x7fe0ff83fc8bab)) (q (w 0x6e23abc4b50ead 0x10e021819b0852 0x66e099813b09e9 0x6e62cb84990b5d) (w 0x126625b82450911 0x3f23d9c20b0bcd 0xaf2146c28d0366 0x11dc24847b5899e))) (q (q (w 0x1ee62f085708f6f 0x16ba3ddc11b0a55 0x126c2d644938926 0x49427a45ad8ad6) (w 0x5dc3b447bd8236 0x1f0624d856c8f7f 0x152a259c4b30b65 0x1dbc27b474d8e9a)) (q (w 0x1ec42b6476f8f7a 0x14e424e853e8f63 0x15b424b85b48f7b 0x1f1608b85308f87) (w 0x1f1e09381210a29 0x1f2609381390a21 0x46e090811b0a1d 0x46c288812d0a4d)))))) (q (q (q (q (q (w 0x1d440d786e08237 0x49409b8510825b 0x13dc09084f28f97 0x124c2da47cb8f96) (w 0x1f063e085ae8f9b 0x165a3e7c7370d85 0x11523e8c56d01a6 0x1f4e17a85ed05fe)) (q (w 0x115a1bcc2bb06f1 0xb1c2e843e587ca 0x15b40ca85ae8ba3 0x1f560cf8420832b) (w 0x13e20fec1fd07f9 0x7e402144f98376 0x7e61d683968087 0x16ea1cbc1230761))) (q (q (w 0x12543d943b18246 0x12be2578486892b 0x1dfa1d6c3ad0e75 0xa1c02145bb892e) (w 0xa1e25885d88087 0x176627d849d0a01 0x14da39dc6c906ed 0x47427a40cb8196)) (q (w 0x1a8e35185108eff 0x152c3d9c1150a6d 0x1a8c08a877e8faf 0x19f43a0873a8eff) (w 0x4632980108e83 0x10e62d784390b51 0x1dbc28187c50a81 0x107c0e6830c8ca7)))) (q (q (q (w 0x1f161908386839b 0x16323ecc27504d5 0x13da2c6c565093a 0x1dfc35185270252) (w 0xc541c885ce8d47 0x1f6e24b85688eff 0x1f762b1849b0b35 0x14ea3efc7430565)) (q (w 0x13f23e4c7c70f92 0x15438e4137826e 0x4de09b85148fc3 0x1f8e049814d0185) (w 0xa9a3ddc7bb0a75 0x15c23f2c3c10886 0x12aa3f3c55d093a 0x49c29347e58fca))) (q (q (w 0x30a3ddc7bb0266 0x49c3f34025804a 0x15a424e85908fd3 0xbe01b802e8fd7) (w 0xc2415b82ff0cd9 0x22c23644e989d2 0x4e427947ed8112 0x1fa43de47ef8276)) (q (w 0x14ac09884fc8f7b 0xb8433941318336 0x113416583d48337 0x18ce00182ed0c66) (w 0x152a3f4c66b0091 0x19ba1dac597076a 0xa8600282a1065a 0x1b0a018c031061d))))) (q (q (q (q (w 0x21e1ad8353010e 0x150a196c35b0d85 0x151a2a1c583076e 0xcaa1dbc585076e) (w 0x135a195c2bb05fe 0x13a4160866d0606 0x135416d872289af 0x1c722c1c6ff05da)) (q (w 0x79c320458580be 0x19be170866a8c83 0xe1a38ec2e10fd1 0x17d62fa871d0d6e) (w 0xbd417f81cf08a9 0x1ade2f685510bca 0x17b438ec2e30cd5 0x17d62fa83b48fd3))) (q (q (w 0x1fc61eb86b70ba1 0x11542f782b10af9 0x189c1d745ef8226 0xf2e28b83ca8c4f) (w 0x17be2f682ff0bdd 0xf4c274834b0659 0x19ac1a9835b0bde 0x17d2196c049078a)) (q (w 0x1492274c0490cee 0x1241cf824906ce 0x1bc42c145ef8bea 0x150a2c1c2d50d1a) (w 0x160c1db86270cae 0xe7c15e83670796 0x17bc02485f5073a 0xe7c33984e90b0e)))) (q (q (q (w 0xbd21dbc5f50092 0x135e26b85ed05fa 0x19b21dac3b70769 0x19ac17e83030bda) (w 0x44c306850c876f 0xed40a5857d0292 0x195c2d944e98092 0x161e14c856c8a87)) (q (w 0xed22f7c12f09e5 0x12c2ef45f5852a 0x135c33386f28bbf 0x52408984a305fa) (w 0x1241da81450a46 0xbd439583aa8c1b 0xed402481410c1a 0x4ac09a84f48c1b))) (q (q (w 0x1a1c327830a8c4f 0x21c36183250696 0xed402485ed07a6 0x193e02f8110810f) (w 0x18343648659010d 0x17d42be40878092 0x148c1964087810e 0xed41e2814b0afa)) (q (w 0xcb6024808706ba 0x17d61da810d0bc9 0x1b0c1a580670de5 0x128c19685f507a6) (w 0x148c0a4811306a6 0xed41e2814b0afa 0x16dc024808706ba 0x52614d83b4810f))))))) (q (q (q (q (q (q (w 0x135433384e90ab5 0x5140a5857d0a46 0x16a42a18049076a 0x52c2be85230fe2) (w 0x21c1da8049028a 0x156c09583b2810f 0x149429185370b66 0xe9c2ed83b50cce)) (q (w 0xf141ae84d70e36 0x16dc1da8049010e 0xcb62f7850e810f 0xedc18185590be5) (w 0x12c02d810d078a 0x12a438e866b061a 0x15f402481490ab6 0x21e04383b5052a))) (q (q (w 0xe341a581070615 0x19841e283b5070e 0x21e04380490cde 0x52604381810b11) (w 0x5141bb833309e2 0x21c02483b5078a 0x21e02481490cc2 0xed41c681070619)) (q (w 0x1241ac8086820f 0xc2e0c085890293 0xd4e2ac8627054d 0x21c16a810d061d) (w 0x160c0434387876a 0xd4a0a4c1490616 0xb54187806700b6 0x52404383b50946)))) (q (q (q (w 0x149418580490742 0xe1c20940678a46 0x21c024836d00ce 0x122033c3b50bb6) (w 0xd6c2c440878786 0x19c02481810293 0x21c0cd81068303 0x21e03380490302)) (q (w 0xdac083c6610789 0x6040338049010e 0x19e313832c8093 0x16ca043c0490955) (w 0x32c2cb4181895a 0x48c08c84f48197 0xcb602486b48617 0x1f2c28d878b0a81))) (q (q (w 0x166c093857686a7 0xed60938570870f 0x14fa1dbc049077d 0xe1c2a243b5876a) (w 0x14fc08c852e870f 0x145408a853a877f 0x47c28744138a56 0x15dc09c851e8947)) (q (w 0xef602483bc8953 0x1fbc28d81350a05 0xed61da858a8957 0x16da256c3030cd9) (w 0x46425141818302 0x12a6254859a8947 0x15cc29881190a81 0x1242e544d78f76))))) (q (q (q (q (w 0xcb624e832c89d3 0x13c62b881330a5d 0x4de25581370ae5 0x12ae2db84b10af9) (w 0x128c288812b0a4d 0x4642be44138826 0x1241bd44a38a6e 0x13d627f857c86f7)) (q (w 0x13da259c4b30b45 0xc2e1858527025e 0xd1a1e0c0490781 0x1241a443478092) (w 0xd1602483448693 0x1a121c0c0490701 0x12436844ff8092 0x148e02487468a1f))) (q (q (w 0x1a6a297c0490d11 0x1243f245438092 0x101412a87488093 0x61433d425582ca) (w 0xfe43ca84570c36 0x616216842707a6 0x61436586bf07a5 0xd6c23584670ce6)) (q (w 0xd120c2c36f06d6 0xd6c2c48525013e 0x6160c2831506de 0xd1a04fc09f068d) (w 0xafc04f4405857e 0x14940b4817f07d6 0xdbc1ad84570b12 0x180c0c2848b08ee)))) (q (q (q (w 0x27e0c2848b0ce6 0x27c1ad87230dfd 0x122c3b081850916 0x7dc276409f830a) (w 0x137423b8168830b 0x10a40d58454885b 0x16d41b2809e89db 0x15162018106813f)) (q (w 0xaf22acc2a90556 0xacc1e184550656 0x160c15881068b07 0x15641b2835b06d6) (w 0x1512158c09f08b2 0xabe15882af055a 0x178404f42b18b2e 0x151404e85248a8b))) (q (q (w 0x56c0a5854b0562 0xac6149855a813b 0x8da04ec09d0291 0xa6c2ad4149848e) (w 0x151614b855a848f 0x6c636581b105b1 0x4420bec17d07ed 0x9340b443f780b6)) (q (w 0x1bbc0e2455984a6 0x3f405f807a8b07 0x102e0b2840a817f 0x1a322a1c4370a85) (w 0x47428a45cb85aa 0x17be15f83488bb7 0x1b121bdc31906f5 0xfe43b045f38416)))))) (q (q (q (q (q (w 0xc2415f86a08beb 0x66c39f85968c07 0x5042a586038c06 0xd6c2c4809f0f3e) (w 0x13d4255836f0a4a 0x180c04f460d8d02 0x149427a835b0b12 0x180e34084ab06de)) (q (w 0x152c30680cb0b0d 0x1a04255819b0c06 0x66c2cb83190702 0x162404f849f05be) (w 0x13d434084ab06b6 0x12440b2847c8197 0x6c416c86170406 0x32c166866707f2))) (q (q (w 0x27c22c83c30e0e 0x1a04255836b06b6 0x32e301854b09ea 0xd6c06586db0789) (w 0x13d4255867306d6 0xb7c1bd40cb8d02 0x68c2f581008337 0xaf436586bc8203)) (q (w 0x34c1c04203894e 0xdae0658086859b 0x1e3a1bdc11f0d99 0x111c1e04381848a) (w 0x3f21e0c489054e 0x93c3db43c38126 0x11f60f2837a888f 0xc3418782e10ed9)))) (q (q (q (w 0x86e046821a894f 0x4f2255c433010d 0x91434b413d82a2 0x13d60ed845682a3) (w 0x32a2c3c43b010d 0x10f404345eb8522 0x70621e81c08c07 0x1c6a306c29f06d5)) (q (w 0x186e186830f05aa 0x1092313c2950195 0xefc2b842f985f2 0xf1402e861a877f) (w 0x15ac122855c884b 0x19661b6818c8caf 0x19be272836d0cc1 0x1bdc33dc4370b65))) (q (q (w 0x1e8c3d383e306d6 0x196435e86e10e4e 0xd74364836d0cde 0x156c27283670606) (w 0x161c2d7436b884a 0x16ba340c1b90196 0xdac34046858876 0xdae212855b0cde)) (q (w 0x151a340c2910f61 0x1a040438437099a 0xc3402d8309057e 0xdbc0c085890ab6) (w 0x19bc1b5820106ba 0x15a21b5c4250cb2 0x15ca212c59101a6 0x6d434c46818f8e))))) (q (q (q (q (w 0x1a2602587a8836b 0xbc0d784170349 0x109c10141a583b2 0x80e202830e83b3) (w 0xc34187801d0349 0x7cc02e845708aa 0xbc40ce8420803b 0x7ce0528348834b)) (q (w 0x188a34bc7130e19 0xbb438746238136 0x1a8615b85c68d37 0xb7606182dd0cc9) (w 0x1a020f6c1ed02d1 0x1f2428d8541023e 0x19963d180868a83 0x15f22b7c7b90add))) (q (q (w 0x162a340c5b303ca 0xb440be46b5893a 0x574364822c82fb 0x1936326846a845b) (w 0x1af60fd82530565 0x14ac29d811709f9 0xa443e041178616 0x1afe09385a28617)) (q (w 0x27406546cb8afa 0x55e0ab86bc813b 0xcaa157c2af0195 0x1274166432b8606) (w 0x5660ac836a859b 0x17021b5c2b70959 0x12d423e44ad896a 0x12625b804888fb)))) (q (q (q (w 0xc321e0c4b10781 0x32c15244b180b6 0x48c25644b5853e 0x19841b68412896f) (w 0x170608983c50dca 0x1f0414c854b0d96 0xd22185c1b90616 0xc541c283498d62)) (q (w 0x6e43e683d308da 0x157c22b4385814a 0xa5c2ad81e50d02 0x1f040ed838507b2) (w 0xb3c1cc43858afa 0xd1c2d183bd0b92 0x9fc12084bf06de 0xe1415282a70502))) (q (q (w 0x127c1b18589014a 0x38429b857d0616 0x2ea140c1b90f82 0x584269820d00fa) (w 0xa9c0d4827f02f6 0x1e44311809b046a 0x127c14085250486 0x97418587cd08b2)) (q (w 0x1f0407085370afa 0xc8432642818372 0x83403f83f4854b 0x1b140bd816109a6) (w 0x9fc15285890f1e 0x91415382a30352 0x15f429b82810b6e 0xc2c3e68459093e))))))))) (q (q (q (q (q (q (q (q (w 0x6e43e080e104ba 0x5863e0829100ff 0x68a0bdc6ab0b6d 0xcf401b847f02ce) (w 0x9cc14b838b071e 0xa442be824502f6 0x1f0418587cd08d6 0x58431b85b70372)) (q (w 0x5dc00b865c82f7 0x68c0b182c307d6 0xe3c3e08297006e 0x58433a82bd07fe) (w 0xf4c23584750372 0x5e3e6817b08da 0x6d432486810969 0xaf400b827304ea))) (q (q (w 0x19d41c583d308ea 0x6e4185846d08d6 0x156c3e6817b02c2 0x1f04148857d052e) (w 0x129c32a870a802f 0x1d5c2d941a38372 0x14340d184df0e52 0xd040dc849f072e)) (q (w 0xa442be82970ab6 0xb8439c41a98f82 0x240e3804b061a 0x16a408081710332) (w 0x14340d1818f052e 0x9d4139818f03c6 0x5c193831d0352 0xa5c148855b0afa)))) (q (q (q (w 0xc2c3e684a502f6 0x5e0b081b90f82 0x16dc32d84af0b45 0x19d42e383550cd6) (w 0xc84235846f00fe 0x1f3400b85890372 0x1fe24f84ba802f 0x5e3e08291002d)) (q (w 0x5c080c2990a95 0xc540f940178f82 0x5ee00c85e482c3 0x14620ccc6950a95) (w 0xa3407f41a38136 0xc9410a846c8353 0x85631d854883c7 0x9fe2bc82450b61))) (q (q (w 0x1f8a140c6430a41 0x2a4047428d8152 0xc2e2eb856c854b 0x149219ec1710b51) (w 0x7bc0f643858f4a 0x16040c684b083db 0x16cc21a85a8831b 0x3b414d81a0872f)) (q (w 0x105c3af838d0066 0x1f042e587b08067 0xfd619c87448733 0x1e640e5802f0341) (w 0x117c38d82bd0356 0xe643d887c10672 0x15cc09785028357 0x1b9a098c1310a62))))) (q (q (q (q (w 0x46c1de41cb85e6 0x197c353800901c6 0xe8c37f86b306c6 0x127c17683a507a2) (w 0x1ec40d583910f86 0x46e2d183990f82 0x46a0d5c2950a95 0x46e1cc87b10cc2)) (q (w 0xca0f7c1ef0dad 0x192c37087510c5a 0x1c041c682bd09be 0x137a019c2ed0b96) (w 0x1c0401982bd025a 0x1f041a082ed0b96 0xce3d887c30236 0x16243e282e706a9))) (q (q (w 0x1ec408d87c30066 0x12742ca40338f82 0x19a208dc0330ad6 0x1502018c2c10062) (w 0x19642df412d8526 0xce61b6810685e7 0x19aa1a0c7cd010d 0xfe41fa415382a6)) (q (w 0xe6612682b286db 0xfd62b484330acd 0x158406480470a51 0x90c2b840478f06) (w 0x48c28040c98a32 0x46429a43ff8ae2 0xaec0ec44a78a8e 0x100e20182bc83b3)))) (q (q (q (w 0x1a0a25dc3d10fd9 0x4ac29844d383fa 0x1c042e582bc8a63 0x2a405780088a93) (w 0x172e19086d88abf 0x1a342ebc2bf03e5 0x10f41f04623862a 0x180e301857487c3)) (q (w 0x15e428481230a8d 0x13f409e85da8c5b 0x48c09e84f28bb7 0x33a2edc5db023e) (w 0x2ac08840cf8eba 0x32c301405780ae 0xffe1ff853e8c07 0x1ca231bc2e30899))) (q (q (w 0x5400d44df89be 0x165c21e84e8802b 0x1ad42b1401b8b52 0xbc4017841e8c77) (w 0x104017803885e3 0xbe02a86a705ca 0xe6293829f0945 0x10606b80530221)) (q (w 0x1ed202ac05b0bc9 0x149e0b5818f0dd6 0x154407287170ea9 0x11540e681a08c93) (w 0x1e5c171842709da 0x19661b185888c9b 0xd42020c13f0081 0x119c23583e3010a)))))) (q (q (q (q (q (w 0x160c2aa44678916 0x13940ac845e8b07 0x2fe0a680be89cb 0xf120a6c3e5061d) (w 0x19418843e582b6 0x1cca188c2ed0592 0x42439d41898312 0x114420a83e88cbb)) (q (w 0xf8c227841a8d07 0xa6403c81a10d06 0x14f40ff801302ee 0x1f8432a805b061a) (w 0x14b42da441b8d52 0xaf416086a88a7b 0x1a0e3be85b48583 0x652355c5e10b29))) (q (q (w 0x16a20cac0cb0522 0x190602685b30c82 0x32c338815b0a49 0x1ad63c485968d63) (w 0x143235ec04b061d 0x1b662a586d18aaa 0x1b6e06584a10296 0xa540ca84a10db1)) (q (w 0x1b660ed80cb0402 0x152c0ed84a10da1 0x1492368c0cb052a 0x45629b854b022a) (w 0x70c373c04b0c35 0x128436886910de7 0x1b4625981db0196 0x155237bc09b0a49)))) (q (q (q (w 0x65436847018942 0x11c13646d18db2 0x32c14a8291093e 0x167e211859e8db3) (w 0xa0638081e70501 0x52c2a586430d61 0xa0428647018196 0x574380809d0a96)) (q (w 0xa06065815b0296 0x95c380c6430a49 0x152c33882050476 0xf5a385c0cb052a) (w 0x118e36a879508c6 0x26c05286590a49 0x118c2d486598cfe 0x12cc10281bb0e16))) (q (q (w 0x118e14a854b0ce2 0x123c159470b8196 0xc32247c0cb013a 0x115c24782c509aa) (w 0x95c00942c58096 0x1e4159830f0316 0x152c026850d02ba 0x4e02580cb0302)) (q (w 0x57427286490cb9 0x134286863d029a 0xb1437881fd0a96 0x6ec065804b0026) (w 0x59c39b82188027 0xc3417f842f057a 0x1a203cc6f10c7a 0x59c00386990d22))))) (q (q (q (q (w 0xdda0a6c219043a 0x1cdc15e830307ca 0xa443248019029a 0x1b1a00cc0cb052a) (w 0xbfc07c842f000a 0x641f18309045a 0x115414a829100f2 0x1bc406581fd08ae)) (q (w 0x19841d386d88033 0x5943af821680f3 0x55420484d50db2 0x152c10283c505b6) (w 0x32c148856d052a 0x85c04686c2829b 0x1e40b382b90432 0x641e9814d0d32))) (q (q (w 0x152c102845508ae 0x32c148856d052a 0x116411282188033 0x6404e809f0566) (w 0x16ca00cc0cb0522 0x14340e1807983ce 0x32c250815d029b 0x79e36285888317)) (q (w 0x62c159823b06b6 0x4c00c81810a96 0x32c36882950e16 0x6610281950376) (w 0x420a6c4a10299 0x1340a6401186de 0x58c0d980110a1a 0x6042a5879f051e)))) (q (q (q (w 0x32c15582950522 0xaa400c8227032a 0x862008c0190196 0x32c04f84590522) (w 0x62e0088019044e 0x5a414182670ad9 0x8140ca80cb093e 0x6ce00c822704ea)) (q (w 0xf4c396808d0f9d 0x6414880cb03fa 0x62c00880cb0366 0x442f582188023) (w 0x32c2318019044e 0x1b5422383d68023 0x184c208401987f2 0x127c2da83c90bfa))) (q (q (w 0x5c42d781950942 0x11dc0c28168811b 0x32c23483370dae 0xf641e986710022) (w 0x76c0e04011811a 0x114a008c1950022 0x1b5400c84d30b3e 0x32c250849f07f2)) (q (w 0x23400885a8811b 0x6ec0ca85af0ce2 0x1434307854a8023 0x23606584a10296) (w 0x62e0ca80110c12 0x5540a581990a6d 0x6aa0ccc0cb093e 0x32c24f85370d2a))))))) (q (q (q (q (q (q (w 0x16a40fe828b0ada 0x654065818b0bd6 0x6d422a418b84ea 0x62c065815d078a) (w 0xf342d7418b8022 0x128424f856d0416 0xbe401441b3832a 0x984110803b0366)) (q (w 0x66429b82810c3e 0x71c0b785b70492 0x2342b681dd03be 0x27435886db0a1a) (w 0x654250815502ba 0x4400982910882 0x182406582950316 0x11b42da40298022))) (q (q (w 0xf142ef861a8077 0x1b6c2d785eb0ada 0x4401481db0402 0x152a008c1950196) (w 0x1bca014c50d009a 0x1a440ca84a103b6 0x23600884b30196 0x11140f081710799)) (q (w 0x9f400981c3038e 0x9ac105820704ea 0x16cc2b680c704da 0x16bc0ca84a1093e) (w 0x32c14a854b0522 0x12cc0c086390a6e 0x1552009c08d0022 0x152c009850d00f2)))) (q (q (q (w 0x12840ca8011052a 0x12342a740118196 0x4e15985b50c6a 0x1f7a046c0790a19) (w 0x16d413483d104ea 0x8fc25e832f019a 0x64437782350476 0x1204008840d093e)) (q (w 0x5bc0b68555031e 0x2340e281710b52 0x152c286809b0052 0x23625080cb052a) (w 0x132426082f70079 0x8e412f820701e6 0x32c348839100d6 0x16d41e88742807b))) (q (q (w 0x8fc13a832f0566 0x16a411a82690476 0x127c01e81710dde 0x31c04d8481081a) (w 0x23400886390a6e 0x6440c782950a96 0x32c148856d0326 0x1ae0b68148807b)) (q (w 0x9d410580130b51 0x9b40ed816b02e2 0xf40e181c704d6 0x1ac06384a1093e) (w 0x4404686390a6e 0x152c04d82910ada 0x45437380cb052a 0x15b404686390d22))))) (q (q (q (q (w 0x32c14882950a4a 0xeac21387728027 0xf541b28291030a 0x1e7c22c858106da) (w 0x4c04f82af078a 0x4e06580110376 0xcba01ec3910659 0x17cc308823f04fa)) (q (w 0x236063849f0416 0x440a685270471 0x27c03c8582813f 0x16d41e8825908ea) (w 0xd6c2b68589011a 0x152c04d806b0522 0xf6428680290a6e 0x1204008840d0942))) (q (q (w 0x32c0a5815502ba 0xa62928013013a 0x128428686410a95 0x32c0a5815d0052) (w 0x1432009c013013a 0x12840ed82010f0a 0x1824014c1810196 0x60406582950a96)) (q (w 0xafc296406b8026 0xf7c0bb800f0b52 0x16d41e7800b003e 0x15b40c9820b0c3e) (w 0x138422b83ef0bd6 0x7740e38239097e 0x13404d802903be 0x52c286854b0f0a)))) (q (q (q (w 0x604292806b02ba 0x10340dd80cb0942 0x2e10f80130022 0xa542b686d30a95) (w 0x3e2da80cb0522 0x1dca00fc5250492 0x7c014c29107a2 0x440b381710b52)) (q (w 0x3a00fc0cb0376 0x9240b885a9019e 0x4400f84270a4a 0x2e00985b70016) (w 0x602007c2910ee5 0x1152005c0130016 0x5a40fb801f8852 0x44065800b0302))) (q (q (w 0x7f40c0400b8026 0x2e06580130016 0x5c411b82490b6d 0x152c04d800b0b52) (w 0x2e00985250c4e 0x4e00583e50195 0x16d424a835d0b11 0x6ec0078029078e)) (q (w 0xce42cb85eb0ada 0x4400580cb02b6 0x3c0fb845e801f 0x3e0c080cb0026) (w 0x3c009c42706cd 0x3e0c080110016 0x2c1f2836b06cd 0xdbc00781810196)))))) (q (q (q (q (q (w 0x3e259800b8016 0x3c014c1d906d1 0x16a2026c01106c6 0x5a412787950cfe) (w 0x15b42da82550416 0x149414a854b0136 0xa440078429009a 0x1bfa035c0cb0022)) (q (w 0x1ac0678259082a 0x3c008842706aa 0x1e6100845480d7 0x5c41e384a10bb9) (w 0x4412c83d10b52 0x32c3c38490811b 0x16d4105867e813b 0x2741fc808d0b52))) (q (q (w 0x26c148856d00d6 0x32c00782950a96 0x16a2026c04d0a4a 0x7140b5817107d6) (w 0xaf40ed82d50d7a 0x122c228842708ae 0x1284007804d0676 0xac400586710022)) (q (w 0x3e043800b8196 0xfaa008c4a30a95 0x7bc2ad404d880a 0x13dc08f84f280d7) (w 0x4d40918510810f 0x11e43494087810e 0xc842da408d8dbe 0x27e10885b4813b)))) (q (q (q (w 0x16d2063c2130b69 0x11a42da40cb88ee 0x3ce23585b4819b 0x11ea08ac3d10b69) (w 0x178c2da414988b2 0x53622c83d68297 0xa9a0aac4650b69 0x2c1de415b8016)) (q (w 0x5b6005848682bb 0x12120c0c00b0911 0xc6c2da41858016 0x64618e85b48317) (w 0x16d20cac31f0b69 0xc942da4199864e 0x6d6005844a8367 0xeda0e0c00b0891))) (q (q (w 0x116410c41dd8016 0x78623a85b483bf 0x16d20f7c00b0545 0x11641ea42078cbe) (w 0x84e34585b48423 0x172210cc6c30b69 0x1b7c2da421d8016 0x8862e285b4843f)) (q (w 0x16d2112c4e70b69 0x2c287422d866e 0x93e37085b4847f 0x16d212bc4dd0b69) (w 0x116433140e981d2 0x98639b85b484bf 0x16d2133c75d0b69 0x8a42da426986e2))))) (q (q (q (q (w 0x96612c85b48453 0x16d2135c00b0d99 0x2c274417982f2 0x9f63a785b484eb) (w 0x16d2140c00b0a5d 0x1e342da42838dd2 0xa8e19485b4851f 0x1c0a085c10b0b69)) (q (w 0x5cc2da42a788b2 0x7e600581f882e7 0xec2154c57f0b69 0x1a4c2da42ab8016) (w 0xac622c87c2855f 0xa8215cc4590655 0x116431942a188b2 0xb6e3f685b4858b))) (q (q (w 0x95217bc7c50b69 0x2c1bd425588b2 0xc6e21685b485f3 0x1cc218ec54f0b69) (w 0x11643d1431f88b2 0xc9638f85b48643 0x16d2193c00b0b0d 0x78c2da41cb8396)) (q (w 0xca6005862883c7 0x16d200dc00b0035 0x33c2da432b8976 0xcb600584aa819f) (w 0x16d210dc4590435 0x116433243378f9e 0x119c2da433b8016 0xdb62e585b486cb)))) (q (q (q (w 0x2e22c800b0681 0x13f2046c08d0b69 0x10ec2ad43418f56 0xdde3d0858e86e3) (w 0x5f60da817d0381 0x5720dac5a5001d 0xadc1bc41c18722 0xdee0a086e486f3)) (q (w 0xaca044c08901e5 0x8ac12d43a78182 0x96e02283668457 0x3a1d8c1130789) (w 0x1ddc3cd43b7886e 0xf26019800e877b 0x6121e6c0c50c21 0xfbc0c0418588de))) (q (q (w 0x18ec09d85d887a3 0x10f400743d58fce 0x14a4099856287af 0xa6c1b844058aba) (w 0x10461b8800e8813 0x15ca216c1390a61 0x10b6292842d0ece 0x156a217c497076d)) (q (w 0x2141474445876e 0x216114868305b6 0xc82114c2e105ed 0x15f2223c4930a92) (w 0x914024430b8616 0xc42e983088893 0x112e3e0800e8063 0x162418a80990689)))))))) (q (q (q (q (q (q (q (w 0x11663ee800e88a7 0xaee15d83350ed5 0x3a19ac3d70b51 0x53c07e44638f62) (w 0x53e2a6800e81fb 0x119629f81210a31 0x154a1a6c34d08a5 0xa6c1f343838706)) (q (w 0xd3c1ab803088a7 0xe00180b5016e 0xc8205ac2b1001d 0x116205bc4930dc6) (w 0xd3e2ce859b0866 0x33a22cc72506a9 0x11a608a84678df2 0xbb42e786690745))) (q (q (w 0x20c3bc446b813a 0x173c353864d01da 0x11ae04e846b0ca2 0x132a0c2c3ef0309) (w 0x45438c446d822a 0x11de08a86ba88eb 0x74423cc4cf019d 0x11dc08a83e70a7a)) (q (w 0x11ee0ca832488ef 0x1c1223cc11508f1 0x93c23b84858586 0x1bd2243c11504c2) (w 0x122610b811502ca 0x115c0bf81c90de9 0xadc37582d702f2 0x121c20b8477022a)))) (q (q (q (w 0x7cc2a5417988f2 0xc0c15f83c5021a 0xc341638589057a 0x121c20b847702f2) (w 0x11fa086c26708f2 0x1da20bfc1650802 0x95c1f4817f0636 0xc540a5803a82ff)) (q (w 0x5fc0e9810d0c6e 0xb2c163830d0e22 0x99c0bc82bd0df2 0x11e42438417035e) (w 0x9ca086c11508ee 0x10c40b381ad0436 0x124c20f83030562 0x5e6148857c82cf))) (q (q (w 0x1fa0bfc5c70a49 0x16dc03fc64508b6 0xb9c2e383550a4a 0xa642a58493035b) (w 0x6da0d7c3210562 0x1fc2a541b78646 0x1fe158832101ce 0x15f409c869f02cd)) (q (w 0x1fc1c7838d0522 0xd542d185250b6e 0xac40d7866b0b8e 0xd74292407f8642) (w 0x59e3c9800881cf 0x124c20f830301d6 0xc8415881af0c7e 0xb24184407f80fe))))) (q (q (q (q (w 0x67c190863f0012 0x6b424982b100fe 0xac408084930642 0xe343af80ec80ff) (w 0x406031875481d7 0x145427e811d0a75 0xe4c26c4087810e 0x13342c441ad872a)) (q (w 0x9f20d7c2bf058e 0xa643d841c9822a 0x14dc37285a283a7 0x86e089812b0272) (w 0x168c28683a10d21 0xa542a58121023a 0x1f5a133c21b0afa 0x86c2be8267052a))) (q (q (w 0x168c0a9850c8437 0x152c3eb8121023a 0x74e10d81d2823b 0x74c2a5811f02f1) (w 0x16a20bcc21b0f62 0xdc421e85af0216 0x61406641d38376 0x5c08a80cd863a)) (q (w 0x8d411b820502d6 0x5ee08a817a830b 0x4540d98261043d 0x85c20584888437) (w 0x9f40b287be84c3 0xadc267819d04c2 0x86c0048115019e 0x2417f87d502f6)))) (q (q (q (w 0x86c0678115084e 0x2401b824f02f6 0x33c267817b0436 0xd2c1414037822a) (w 0x1c0ce819f07ce 0x45406784cf02f6 0x5dc0b186ae833b 0xec18e80c703a2)) (q (w 0x240d981e306ca 0x133c0bd8037033a 0x53a01bc115019e 0x1c9c2e3417b8376) (w 0x67e2c482c7033b 0x74604d80a50a42 0x7440dec1bd02b5 0x9fc0dd860d0aae))) (q (q (w 0x1cf20bdc17b053e 0x6f4306413f827e 0xd8c2e841d1814a 0x86e33a836883c7) (w 0x93e2ab810d0a99 0x16420a1c14307ed 0x96c03b42618bc2 0x186c1e2415982b2)) (q (w 0xf618c803c84b7 0x15a2133c607001d 0x88c0d6427d8c8e 0x1b14167816d02ba) (w 0x6b214fc4cd043a 0x6040ae822305a2 0x6b610e823502da 0xe2a168c29b029d)))))) (q (q (q (q (q (w 0x19aa16bc09d0382 0x72114c6770452 0x414023401d852e 0xe0038002808f) (w 0x1a9214bc4d307a5 0x176c08b4303863e 0xbcc209431d880e 0xbce08984d7022e)) (q (w 0x17ea030c0610b25 0xdc42d7431f814a 0x1a6c3c0800a8697 0xbbc10385ed0422) (w 0xc22030c0610ab6 0xc5403085890bae 0x17c2a582ef071e 0xb6177802d0b26))) (q (q (w 0x1862ad84cb0f01 0xbbe01686b90011 0x1eba1b2c09d0715 0x7ec0fa81690ab2) (w 0x15f4010804500e6 0x1d3409281270a1a 0xd742a581130b46 0xd5c00486a1057a)) (q (w 0x222039c11d0a4a 0x24c08180fd045e 0x15f4022861b01fb 0x1d3409281270a1a) (w 0xaf41ae83630b46 0x44c03981b30d1e 0x47429283570a96 0x5c41f0821880e7)))) (q (q (q (w 0x1a942df85a90ab6 0x15f402280fd05fa 0x1d3409281270a1a 0xafc1ae83630b46) (w 0x6cc3478351057a 0x14941ab854b0226 0x16428640fd823a 0x241ae85a3024a)) (q (w 0x474292807301fa 0x47407340738a96 0x10bc148856c81cf 0x8040f885b30ab6) (w 0xa2c1d340fd8afa 0x44c07e807b0046 0x49c2be804500e6 0x143409085250e9a))) (q (q (w 0x152c07385a3024a 0x1cc08e817e80e7 0x1ee318811080e7 0x3f621382f10c99) (w 0x9140b6845d0469 0x47621c800e8207 0x14820a2c1450671 0x49c08f859d0eca)) (q (w 0x15e42a384a70c5a 0x90c04d827c83e3 0x1b142f285888433 0x169a117c5690416) (w 0x1f6c0a681e304ce 0x1b142c482190a42 0xdf20f1c5690416 0x834068839508ba))))) (q (q (q (q (w 0x134425c82b508e2 0x24426184c5098e 0xb4c006807d0662 0x88c09080bd0176) (w 0x190c3678181046e 0x1e4c177400d8136 0xee414d812c80fb 0x4840d540918172)) (q (w 0x12a420d85748177 0x44c05d842d0af2 0x10dc1b881390172 0x2442a5855b087a) (w 0x4da048c3b90242 0x4842a58091052a 0x151a048c3b90172 0x52205ec509024a))) (q (q (w 0x23411880830f5a 0xc1a6877b0012 0xa2404a824d004a 0xb72041c3530226) (w 0x1412015c02b002a 0xa4c2ad843d03fa 0x3e4393802a81a3 0xae227877307c6)) (q (w 0x10541b486b30105 0xac37a8451084e 0xacc0fb8169012a 0xae14583530226) (w 0xac156801f0ab1 0x494283850501a2 0x10dc21e80bd0356 0xa442ad837106a6)))) (q (q (q (w 0x7e1dc8293052a 0x7e00f82950edd 0x15e4015c437048d 0x4ec01585088107) (w 0xee400f84070106 0x20e14d84068057 0x2f614c85f908a5 0xf8c276861708ad)) (q (w 0x185c22f40d1860e 0xfe4115861501fe 0x5dc01280d107d6 0xaf430283ae804b) (w 0x68404787970576 0x940b2816303be 0x24c0888469017a 0xa6400480a701aa))) (q (q (w 0xdc42c28506811f 0xee400f84070106 0x3e4059808e81f3 0xdc421e85070a0a) (w 0x149408980830ab6 0x7c09884070122 0x15c2041c02b0772 0x4041628589092a)) (q (w 0xff2031c55d00c6 0x24c08880250312 0xf1c031800901aa 0x44c343829b022a) (w 0x101c14c8131080e 0x30c0c383fc80c7 0x24c088802501a2 0x101c098829b01aa))))))) (q (q (q (q (q (q (w 0xeea012c2cb0226 0xb2c01280090be2 0x4c4203811300c6 0x17e02f807a804b) (w 0x2406a80bd0221 0x44c14d82cb00be 0x17c059845280bf 0x960988407004a)) (q (w 0x15d414d843d0ab5 0x18e204857680bf 0x2ac05385850011 0x4ec02f8063004a) (w 0x1494203802b0106 0x9604883b9003e 0x156a015c1150505 0x1294271405f8cf6))) (q (q (w 0x29c0a180c50656 0x14943f084f10012 0xb7c32580b30122 0xb1c2c4805b061a) (w 0x4fa031c0250d52 0x2cc0318009014e 0x1494012805b0fc2 0x49c29c40638122)) (q (w 0x49c2be407b8aba 0x82c32240838a96 0x15c4069855c811f 0x246048800e814f) (w 0x2d2055c3230f39 0x2ec29240b384ba 0x149205dc1530b46 0xa542a580bb0f66)))) (q (q (q (w 0x2f60dc800e8177 0x2ec35183bd06a5 0x3461ae80bb852a 0x3e605780030011) (w 0x3d404b80f7017d 0x94c14680f90186 0x2ec0fd81570046 0x2a403940238226)) (q (w 0x171c06082ea80e7 0xa2c08980bb0566 0x2bc35640978046 0x1c430d80808153) (w 0x3ea037c28d00de 0x1bc004803f0d4e 0x5a412680950152 0x7d401181130176))) (q (q (w 0x1d34011828b012e 0x3442d1402381a2 0x1434092854a807f 0xe8a011c023007e) (w 0xa54011403f86c2 0x1be0d980888047 0x15d4282813b0b31 0x206185861080e3)) (q (w 0x19c27e81290a55 0xe8c1b085408113 0x1ee03d8562812f 0x44c010805900e9) (w 0x101c26b85c7008a 0x86080835d0046 0x104c022c153010d 0x40401180210a82))))) (q (q (q (q (w 0x21c1ae84068043 0x54c20940598046 0xcfc00740878a82 0x2be3de863a8153) (w 0x2ee19180dd0711 0x8405d80df0011 0x135c04b802309ae 0x1c03940978046)) (q (w 0x168a039c0230a82 0xba42e340838106 0x6a205dc0230a82 0xa9401f80ff044e) (w 0x2ec00480930646 0x135c2a080210226 0x135c04b85e90046 0xd7401fc0210046))) (q (q (w 0x11601f8023008a 0x25e209866f022d 0xfe01f80450046 0x11605880e3036d) (w 0x19c058c6770e0d 0x2c427e406786ba 0x14ac1ae85250252 0x44c372802300ce)) (q (w 0x114010800880cf 0x4c201fc02d007e 0xb6a022c02300b6 0x15439083d30102) (w 0x1143478357057a 0x10b40568131080a 0x3bc04580c50046 0x2b40988143007e)))) (q (q (q (w 0xc3201fc023085a 0xfc0298111006a 0x44c21680ad0262 0x1542cc40358046) (w 0xa6c2ad800f087a 0x2b40488524807f 0xf5c2ad403f807e 0x10409f8008808b)) (q (w 0xd4010805b007e 0x1dc0c38026807f 0x3541e1402780ea 0x15606b864e80a7) (w 0xb1c0d9819d0299 0x1ea403886a501ca 0x156c01181370042 0x76c23984f880eb))) (q (q (w 0x4441ab804b00ea 0x156c02a800901aa 0x2b401081130536 0x13e203ac023026e) (w 0xc3203bc1db08aa 0x17b403880770d12 0x240298301060a 0xa6c02a855b0b8e)) (q (w 0xfc09b80ad00ea 0x840118113006a 0x14940878088806b 0xd4011811306ba) (w 0x9a01fc0350cd6 0x44c1ac866b0602 0xd7402d84b10042 0x14e2013c03f006a)))))) (q (q (q (q (q (w 0x141a01ac5290232 0x3ca01fc54b0246 0x20a029c18b03c2 0x21c013802306ba) (w 0x9e013802300b2 0x149202ac0670f61 0xa3a02cc02702f2 0xb02033c0210bee)) (q (w 0x6e41ea805b0e42 0x9c011835700ce 0x9c1588059015a 0x16202ac02700aa) (w 0x72c004405986ba 0x2bc24d8073070e 0xac4008805900f6 0x84011802700aa))) (q (q (w 0x25414280fa8043 0x39c0118082804f 0xd0409182148047 0x8414c802280ab) (w 0x53414987188043 0x11614980448047 0xb6202cc2910065 0x1e0436a8019052e)) (q (w 0x156c02c800f0aae 0xf6c0f940198526 0x19e081834480b3 0x1582038c1910649) (w 0x1d62b18073875a 0x19a03bc5c30b15 0x19c3554081814a 0xfd400740678ade)))) (q (q (q (w 0x226122829e810f 0x16cc045c4330b5d 0xf3c00084e08123 0x47c09e85188003) (w 0x2562b88105077e 0x1622056c30b03dd 0xed2058c0a5006e 0xc2204ac105012a)) (q (w 0xc6416682df0686 0x2fe0ce85248177 0x1622060c2c7011e 0x17342be40bb8176) (w 0x534105855102d6 0x15b42db80bb0182 0xc542af86a48177 0xde417282df059a))) (q (q (w 0x11a4060c2f50bda 0x1f4c32d83288187 0x30e23480c306ba 0xc2432d83d10e45) (w 0x30c2bd80c106ba 0x2ec16384690ada 0x14f40eb830e8183 0x5a40f683fc8187)) (q (w 0xb0c15e8195011a 0x2437c85b90186 0x23608a8175034a 0x15f42db80890b45) (w 0x30e09e85248113 0x16dc122869f015a 0x3042c480890afa 0xf4437e40898176))))) (q (q (q (q (w 0x2260448596815b 0x13941e2803d0a25 0x1624089811f0d96 0x41418e80950042) (w 0xb7c1a440bb8112 0xc6405d80a709c6 0x162405280950642 0x6a2053c0890042)) (q (w 0x1214112822d018e 0xf9c226832b0126 0x45404687e10012 0x13943a0408d8caa) (w 0x742084093821a 0x1504057808d0b5e 0xc7405380110126 0x41404481130042))) (q (q (w 0x168427f850a8113 0x10fc0f484c8811b 0x1034284827502b6 0x78c13c827700ba) (w 0x9fc308855b045e 0xf642b4842502f6 0x158a049c3210112 0x9d4053c6570092)) (q (w 0xcba05dc0930642 0x9040ad40c18416 0x12d413c82770182 0x140a060c3d903d6) (w 0x12612284ad0092 0x1742f286fb0b11 0x156c2db8049018f 0xc8404980bb086e)))) (q (q (q (w 0x1644224858a8093 0xc8404480490b2a 0x12dc06384fa8093 0x16dc32b85d50ab6) (w 0x9142db40938126 0xd7410587008177 0x3462f98588818f 0x12404980bb018e)) (q (w 0x24e25b85908093 0x1742f2839b0c8d 0x17542ad80930a02 0x15842ca8591048a) (w 0x17ca024c0890092 0x1624082807b0bfe 0x124049c021024e 0x56402e84448177))) (q (q (w 0x35627d8513018f 0x1d4a02ac0550c8d 0xedc2ad805500ba 0x16cc01c80d501a6) (w 0x2240828319014a 0x48c2c481130642 0x124010811f0232 0x31c28c40398176)) (q (w 0xe42c883bf07fe 0x124089811f0176 0xe61908089020a 0x10cc2bb86fb033d) (w 0x15c4047851504ea 0xe42bd85790aba 0x2c40d640398112 0x29c05881848093)))))))))) (q (q (q (w 0x2242b586570ad2 0x12202ac039021a 0x2242d8859d04fe 0x33a024c039021a) (w 0x43404680a78eb6 0x15413a84370ab6 0xd02024c0390092 0x874101831300ba)) (q (w 0x236122804880ab 0x1b140b582050199 0x162408a80b1046e 0x45402485d1011a) (w 0x21a024c0390112 0x21e024833f0112 0x16ca046c43304e9 0x22c13a40bb8112))) (q (q (w 0x12602480870176 0x164408683c10b15 0x1832043c595048a 0x124043833f06ee) (w 0x6b2024c0390112 0x162421b855b00aa 0x2c42b985d104ea 0x15c401c810d022a)) (w 0x2242bc857b0aba 0x558092 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4206335084793312657414),(1,10604437643),(5,15704416366),(6,299610809315756342265006751769),(7,999534),(8,105563720744993),(9,1085497818096607385),(10,1237127),(11,15704932475),(12,16712024257),(13,126458467409967),(14,16174669969),(15,869273900369584161),(16,1761313),(17,1053969320827691123),(18,79172287078433),(19,56523960509000859153277068),(20,1121528814138736793),(21,8671010161618616205426),(22,1794187),(23,13758505099),(24,118211728687243),(25,16711630971),(26,6862900449927347257377),(27,129208120172658),(28,74961924193759347010854943),(29,124258908258418),(30,8153978844570387439647),(31,8633787874409145966625),(32,716158662482206859),(33,8892389092256384262289),(34,12953010279),(35,981886983817388059),(36,614088082995276570709568258079),(38,1044962118283747350),(41,1121514519010885746),(42,614089292400828628152157995039),(43,5903674260600472608903),(44,302092130298587810623557877791),(47,16107552879),(48,8486520207831186391151),(49,71032915162900064906256417),(51,74961444560399027288072214),(53,136905372278830),(55,1098996516981465202),(56,1121520566727778418),(57,65893319875759999275188246),(58,67707889516568129596506134),(59,8265123232001669980187),(60,132506990420113),(61,8265006138415519318049),(62,15772385499),(63,14429413491),(64,544998782669430815),(65,123158188507169),(66,1017933926738903154),(68,74962293187201910412099615),(70,62129588363323),(71,544998780790104089),(72,16108044399),(73,614085966415834492645188837407),(74,981890277923102751),(75,8302021227051413110817),(78,120410953375858),(79,102816485367922),(83,1058472917770313842),(84,128657491705966),(85,1058466323385000083),(86,1040455773165920312),(87,67707889543628764788776993),(89,7718420539),(90,12483190894),(91,1085491768768553075),(94,15705260142),(95,129207046291480),(96,38383933129401461549135914951761985553),(97,15100780568),(100,981890282084319289),(101,136905640812658),(103,129208120082546),(104,963833546135765023),(114,1040455773166354566),(116,986399381619105906),(117,66499000662538279307149450),(126,132506923409594),(131,123709756604576),(132,1121528813870399654),(133,9187564045425672831090),(134,1058472921126355058),(138,129208120270962),(141,119859250684024),(142,15705358458),(158,15100780697),(162,123709756268697),(163,1035951066040360999),(165,842271545871089778),(166,15705333875),(167,131956831797370),(168,66524816048160),(170,124808731189362),(172,8301755495431609131150),(173,35737886392352),(174,6510313504),(176,116004315775007),(179,129207314301066),(182,8121122872),(185,9187537021625127215218),(186,127008761045127),(190,2434168960136523942336522487201836),(191,14430076952),(192,8121024568),(194,8522949771336083767318),(198,8302016705859666804881),(200,120410819158130),(202,117112149532786),(204,120410684416114),(205,7489927596308710514775),(209,981868287690530839),(210,129207784300683),(213,1581086),(215,15503777823),(216,136905372786861),(217,118211661160562),(218,131957100691578),(220,15705260155),(222,4095469949128779497494),(224,14831853600),(228,9150643533478043730034),(230,1062978718233141423),(231,11879637135),(232,36875447524479780549558303),(233,1121528806017720367),(236,1121528814138736845),(238,53332488618016),(240,136905641074802),(243,117651502678047),(247,35738154893344),(248,1080969474289303585),(249,47834259308575),(252,53332421107741),(255,132506654679185),(257,9530171414),(259,986406529451376754),(264,15436898419),(265,1017933926604423282),(269,1121516717832618137),(271,9150643533480191475826),(272,1058473471284658290),(276,123709756727410),(278,124259109585010),(281,4243251068951186513967),(287,7718420571),(291,1302574),(295,8855450585155188441199),(298,1121528811319795827),(299,9003029041347177382002),(300,1121530463406276722),(301,15100805262),(303,8670983144970533838963),(304,8855419003328787046422),(305,553976293231099926),(308,990912325082046578),(309,35737349390361),(317,4501298320399858393117),(320,7382851643),(323,544971292194111505),(325,106115557032093),(327,986406526230118514),(336,981902926334189683),(337,8338910223695174844530),(339,1013430327044579443),(340,1080988716816547951),(341,292764765259030545),(343,1099007517198532722),(344,12483256435),(348,1067473522573025395),(360,131956831674490),(363,8080642262874714808352),(364,136905372786864),(375,129207382007942),(377,864787346327044129),(379,990912328974811250),(380,35737349382169),(385,8523377664980147126387),(389,105565599793213),(392,1058466323385147527),(397,616562451916671906465533198450),(398,864777999537676319),(399,517961789863149599),(400,14630740083),(403,8188157999),(405,1058472916428152946),(406,8188207211),(410,15436038191),(411,136354610167922),(413,14630674542),(414,15435423783),(415,128657491705979),(418,5839142934),(419,5839044630),(421,15704899695),(423,1080992568463278176),(426,16711868620),(431,136904701657289),(434,990912328974418034),(435,15101165721),(436,16711778457),(437,1117025214175879373),(438,986406525491798130),(440,11677851755),(441,136354475983053),(442,123159665287320),(445,123709756268701),(447,414381198463688735),(448,544983388030025759),(449,995413179554685074),(450,684613671330521120),(451,8634085138376321482785),(459,16108011631),(460,7121289988699447361689),(465,121510733349021),(466,1080993118353596618),(468,136904298963101),(472,15101296673),(473,508942495779250208),(484,16711630958),(485,117658348617751),(486,85219869163579),(491,8188125231),(498,123709823656089),(499,1040455772025503878),(502,127006881923171),(505,36573880323514957748928556),(513,1121528812595151024),(515,1008911880251637793),(521,864778000343957537),(526,1058470171004756141),(533,1058458625931321514),(540,15705358447),(547,13691215987),(548,4501550551668959485984),(549,15704997998),(556,136905372786903),(561,14631256174),(562,8043492068447883051041),(563,1085496718316552306),(564,132506923622514),(565,72846451587902579642974322),(566,8671010166566418759794),(570,1058472920454905970),(573,1121520566324584562),(574,508942495175139353),(577,134698295500903),(585,15704481907),(586,517967839324987451),(588,66527433596993),(599,66528238903352),(602,35738154827808),(613,1058470171944370350),(615,129207784546474),(619,1008911880251736097),(621,224306009833544),(623,75264524655622965469823188),(625,4501523517975896342554),(626,132506251894929),(629,1085496717980688557),(631,132506856521932),(634,16175136817),(651,86871619854359),(657,66526963695648),(670,1058472919313989746),(672,1008911880251703329),(673,67077793128495),(674,1531950),(676,15772377292),(678,131956831797359),(683,131957100232815),(687,118207768879242),(710,1035947773545898086),(725,1053965469784858720),(726,1117021362931589240),(733,66499000662499239999717418),(734,9150621011627119288416),(735,13557424273),(736,1013430325567799329),(739,14430077081),(742,66524815966246),(746,544997681681260576),(752,63228026216470),(754,15503909006),(755,4501523521824455581746),(758,15503909066),(759,109407246106646),(762,1121528814138876129),(767,1117015865775882297),(768,14430052494),(769,1035933475599286319),(773,15503310983),(774,8188182593),(776,63225945612314),(780,1035947767102824487),(782,990912328639144093),(784,1117021363334103097),(785,1058466323115991071),(786,12012945430),(789,56628607311894),(790,8855301933380123099169),(791,549502380417564698),(795,8670987640871700512906),(796,136904298438801),(803,63225878478870),(805,15772377230),(808,129207314825370),(809,1008893188419747873),(810,15503335559),(812,1121452935419912223),(813,136352327991353),(816,123709890977992),(819,13557424287),(822,1117025214578606280),(823,123709756219537),(825,16711950540),(828,120410282180750),(829,16107036719),(830,136353804820632),(832,131954280636463),(833,1017933926738837618),(834,15704383535),(838,15772377286),(839,118211594494102),(843,1040451924003102874),(846,16174678121),(850,127008023134358),(858,119854485659673),(859,8892384612849569972439),(863,123149664657439),(864,1058466873409683661),(866,47832514314271),(868,15101239456),(869,123158187483167),(874,1121528813870399662),(878,132506721984657),(881,1085496717980950733),(882,123709756276893),(886,63475173277808086433841299),(888,132506856513737),(890,1044962122310992040),(891,10200801303),(892,132506923581645),(893,63228026216479),(900,1085496716437094571),(904,15772434571),(905,15503802569),(906,129208120205527),(909,14832722120),(912,15772262542),(913,132506856521931),(919,127007150432391),(922,127008022683795),(925,9150598488137263218840),(933,1022377595532795942),(939,508942496047685664),(940,1842004685268148230),(941,129206375014545),(945,132506923409584),(946,123705595469969),(950,127007821758663),(952,14429593735),(954,127008291610829),(959,129207313866835),(960,128658296397871),(962,4058499894839288782865),(967,47832514215967),(969,15772377223),(975,136904298463389),(979,1062978719844040904),(984,14631256187),(992,15704998011),(1000,119859249930267),(1004,851247403742085146),(1008,15771771019),(1011,981890284366291008),(1012,129208120254679),(1013,1080983769819603056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15e402a808d0aed 0x22402485710aba 0xbe01786368093 0x3c21b80a70ab5) (w 0x2bc203859d00ab 0xe40828089021a 0xe1a043c049024e 0x49c082859d065a)) (q (w 0x174127408b867e 0x18b4290800f02b2 0x47c08280110226 0x17602e8158811b) (w 0x147a053c0870151 0x10cc127803f00ba 0xcfc045808d014e 0x44c044811f010e))) (q (q (w 0xe408280490022 0x43402a8406807f 0x15e43f38039020a 0xe6024803f0112) (w 0x15e401c832d0aed 0xe6044803f0fce 0x34201fc1c100f9 0xfc2b185ff0bda)) (q (w 0x1942024c03905da 0x5d400481990656 0xb402481150996 0xc2c0a840498072) (w 0xe941c1821e80ab 0xaa02ec115073a 0x45410981910656 0x9140c2860c8057)))) (q (q (q (w 0x1f43898660810f 0x12601c804905da 0xe8c17740898126 0xbb426587130e5e) (w 0x41426b8089022a 0x1702044c0490072 0xe40248089020a 0x91405640498afa)) (q (w 0x22404085888113 0x226024814d0b6e 0x15f2045c7750b8d 0x19430540898112) (w 0xbda046c2690012 0x29404340938382 0x29e024844a810f 0x1ea054c28f0b11))) (q (q (w 0x1672056c1050502 0x5400440af865a 0x1bc438d40158e6a 0x1a9400a820706ca) (w 0x22058c02d013a 0x80c185806504d2 0x914052802d03de 0x7442ad40658722)) (q (w 0x2c42c4815d00ca 0x12405384a5048a 0x168c01c80890b6e 0x1a9400a82d680cb) (w 0x16ca00ac02d013a 0x162404384a50892 0xe404485b7002a 0x124032834f00ca))))) (q (q (q (q (w 0x742d580ac80cb 0x49c0828387080e 0xe1c093849b015e 0x414024806500f6) (w 0xb841b340658afa 0x23401680eb02be 0xa74330801d078a 0x183200ec02d0de2)) (q (w 0x1f04044801d0122 0x1940248039020a 0x63c317401d8afa 0xe61bf82df0842) (w 0xe541c983f30301 0x184413b82790072 0x165c2d487d1048a 0x16dc158801d0422))) (q (q (w 0xc2c1e640398ada 0x2419180ab0ca2 0xb404085890622 0x16dc2b6803900c2) (w 0x168c05a801d0422 0xe421c800a8073 0x4f428e4039803a 0x4f41c240658a66)) (q (w 0x4c22a40818882 0x92c29284b503b6 0x16dc040830b03de 0x4e00e811d0072) (w 0x4c01cc397001d 0x4e2be82b1003a 0x2a2032c0650b31 0xaf2040c099014a)))) (q (q (q (w 0x98c0f740878c02 0x81412281e68113 0xf4c2d68017010a 0x168c1738092811b) (w 0x1624292835d0b8e 0x91404480a50136 0x3c046856d0b6e 0x4e009801d08c6)) (q (w 0x56c0ed869d0301 0x16a421a85b3048a 0x15f400e80130b6e 0x414272831c8027) (w 0x22635f8012803b 0x4428687650a49 0x48c08f81050112 0x1242009c57d0026))) (q (q (w 0x136a044c0cb04a2 0x99411c408d8eb2 0xa4c2364093838e 0x126c23685ae814f) (w 0x11b43e040a9801e 0x118c05a8293001e 0x2b614983708157 0x1dfc0ae40af8b5e)) (q (w 0xc5432840b1868a 0xf1c1368461018a 0x12942ad84cb037e 0x2ac18f80af0526) (w 0x16aa05dc20b0b12 0x29c05740c58526 0x159a057c0ab0176 0x152205dc0ab015a)))))) (q (q (q (q (q (w 0xfc2b180c784be 0x29c2b340bb8176 0x2ac05780bb015a 0xb1c3468023014f) (w 0x540624023814e 0x8c0428229022a 0x9b2011c0ab014e 0x5bc16782fb011a)) (q (w 0xd1c291815d037e 0x12941a28317063e 0x80a042c20b014a 0xdcc067408d8096) (w 0x2ac149805e814f 0x1bec042859480bf 0x2ac01182930ab6 0x162405280730b12))) (q (q (w 0x53435b40858046 0xc2420a8078815b 0xa8400380e500d2 0x1e16385e50606) (w 0x8d42db8249017d 0xb1c08280070132 0x17c011820b015a 0x1a62b68293010a)) (q (w 0x1e61b884690b5d 0x1a402f80858156 0x6fc11c40698526 0x162401e83e4815b) (w 0x16c404787e90a42 0x16742ab85910ad2 0x156c21b80690046 0x1bec2cb403d8156)))) (q (q (q (w 0x157a05dc023015f 0x1684047851b0006 0x2ec2c480070fd2 0x1a401e834b020a) (w 0xe2b680ab0046 0x156c21b824f0b39 0x2ac0018085000f 0xe14980690046)) (q (w 0x8e38a81d90a91 0xf60a682930da9 0x1a62c484950b2d 0xda42b183cb00e5) (w 0x11642c481d900d2 0x17d401186f5078e 0xfe4082803d0526 0xf6001805f04aa))) (q (q (w 0xa4c15484cb0aad 0xa4c085801880d3 0xe001805f007a 0x1a32005c5570015) (w 0x840634019835e 0x2e00c800a807b 0x2c19d843704c1 0xc0108589014a)) (q (w 0x1a32005c2930ab6 0x16ea00cc6dd07c6 0x6432983a3015a 0x41417684cb0e26) (w 0x82c0108589014a 0xc059834b0ab6 0x1f6415940198016 0x191c18f823b037e))))) (q (q (q (q (w 0xa2c1cc846480bf 0x414069807702d2 0x44c02f40738226 0x125c0108589014a) (w 0x17c039804680bf 0x7fc10084550852 0x2c059834b0ab6 0xfb2023c0190006)) (q (w 0xc7c24a82bf02d6 0x942c5831903e6 0xc05980210b12 0x15b414980470032) (w 0xf437881068033 0x2bc2c440258226 0x2c00180250042 0x126c2d7400b8032))) (q (q (w 0x2c14980a88033 0xf60058069004b 0xbc067404788c6 0xaa42ab8007003e) (w 0x11c149800b0006 0x942314003807a 0xac37182bc800f 0x2c03c401f822a)) (q (w 0xe14980070006 0x11b4003c34b0895 0x10dc23140258016 0xc012855b0ad2) (w 0xa4c005800708d2 0x1e00c81b50007 0x53a005c721010d 0x5fa012c0030526)))) (q (q (q (w 0xbe04e83a30d82 0x16cc2db848300dd 0xbc01680ed0b52 0x414040809d0d1e) (w 0x26404d80330006 0x2017c0a50b12 0xf61ef81c70326 0xd5c01e804b0015)) (q (w 0x46c0d1861907e2 0x1624017858d0fd6 0x103405280a10146 0x1534012849d092e) (w 0xc00382930ab6 0x13c10480008017 0x24c11c83df00a2 0x16740a385bd0003))) (q (q (w 0x2017c4970b32 0x1fac08d861907e2 0x2c017803f0b1a 0x15342ad8007081a) (w 0xcc24b80030526 0x16a2000c025093a 0x192c3d8400b8006 0x2c0b880930096)) (q (w 0x12940108589014a 0x401282930ab6 0x188c3284001800e 0x2e082846a800f) (w 0xcd2012c43d0b51 0xbe149855b0006 0x1ec201ec0a50b11 0x125c01e800b8016))))))) (q (q (q (q (q (q (w 0x11e0b88092807b 0xfc30c808d0125 0x156c01e800b0b12 0x125c25280030526) (w 0x40178019093a 0x12c02385a88003 0x156c3d884a50c96 0x842c480a50526)) (q (w 0xbc00c85a30002 0x1142b240018006 0x66000800b8006 0x12943d8874b0995) (w 0xbe2b2855b02e2 0xcc2b5856907e2 0x42b282930032 0xf600c87c10006))) (q (q (w 0x1b7427d84f50f09 0x156c0b8802f07de 0x129400185650526 0x1f0401e80010032) (w 0xe7c2a440018032 0xbe000801980fa 0x2c149801b0ab5 0x1ec2005c02f0006)) (q (w 0x600580010032 0xa4c2ad87810896 0x60d580010006 0x1492001c6670ab5) (w 0x1fa4063400b8d6a 0xbe0cb855a8033 0x156a01ec1bb0341 0x6ec2a6404583aa)))) (q (q (q (w 0x13e0dd8556808f 0x1bd2028c41d0ab5 0x1d6c2ad405f8376 0x1be0dd83e680d3) (w 0x156a039c5bf0ab5 0x7342ad407782e6 0x1f60dd84ca80f3 0x156a040c1bb0da9)) (q (w 0x5d42ad4085834a 0x2360dd8474810f 0x182047c2f30ab5 0x6ec23640618376) (w 0x286397855a8127 0x1f2051c0210b11 0x4c2a5407d8e96 0x2a616880138002))) (q (q (w 0x15f2055c2470025 0xecc2d940ad8002 0x2ee19a80aa815f 0x168c05d803f0f61) (w 0x240cc86ec818b 0x8dc10280990082 0x15c06c82450b9a 0x14dc286817101b2)) (q (w 0x2ec15885a90f62 0x4ec09c8525048e 0x44c00980ad0266 0x2aa020c5a3018a) (w 0x1042db405787ae 0xdac2a483aa8083 0x15204cc3c50d92 0x2ec3d880ad06f6))))) (q (q (q (q (w 0x15600980410002 0x5c41f8807d0f61 0x11c05485a90b66 0x4301407d8156) (w 0x4d428240a98156 0x96c078805b00ca 0xee405480570132 0x1f402a81130026)) (q (w 0x4ac29b40578082 0x2b40a2837b0a4a 0x4c02a80570f62 0xf24009c5b70082) (w 0x1e4c1d282ee8083 0xcc01c405585da 0x18e427d40398026 0xd629c80350246))) (q (q (w 0xd202bc3a90761 0x5043cf40358166 0x1f602b801080cb 0xe400986f906a9) (w 0xb8c03c84548133 0x84404c4079884e 0x2942a480748133 0x10f403c80990b12)) (q (w 0xe402085650a72 0xe403c835480eb 0xc6402c40998026 0x82c2a585a90b2e) (w 0x1e404c85890a92 0x4c01c80410066 0x18400d405980ea 0x844020807500b2)))) (q (q (q (w 0x6e0208025048e 0x29411b83dd068d 0x1661b48524804b 0x152c2d480250486) (w 0x162400980010afa 0x3f41aa8041048e 0x6c0e980130072 0x6e00980390082)) (q (w 0x19ca012c247080d 0x4c01c801b01fa 0x6e22184b48027 0x400980490a95) (w 0x10623784ae8073 0x30a01cc2470071 0x4bc28640618d6a 0x8cc00740758a6e))) (q (q (w 0xe4122849702b6 0xe6056856d0b6e 0x1ec2b180630169 0x18c2d140798002) (w 0xe403c80b30a96 0x18e00080130092 0x96c030805b00e9 0x15f400c80a30226)) (q (w 0x12401c80630a96 0x2ba01cc0010026 0x152c12380ad048a 0x16dc00080130092) (w 0x59410b81c880b7 0x87c1fd819900be 0x91c08a802b003e 0x7e00080490a96)))))) (q (q (q (q (q (w 0xabc0b28195042d 0x5b41f7846f00be 0x45411682450932 0x152c12380390026) (w 0x17e00080130092 0x45402f804104ad 0x4c01c801f006e 0x16c05685a3048a)) (q (w 0x24c08640418b6e 0x1242a582470082 0x10601c80130002 0xe40208021014d) (w 0x1741e240498026 0xac00f821f0332 0x44c0108049021a 0x7e00980390082))) (q (q (w 0xf420f402b8792 0x6a01cc02d05da 0x1c06e81dd0616 0x42ae853900f6) (w 0x114186401b8ac6 0xf62a482e7083e 0xf4020c7750571 0x10401c85490026)) (q (w 0x138a01cc5490026 0xf62a585970fa2 0x91c2c4801f0066 0x179c2cb40418072) (w 0x1161e3820b0b12 0x15b2020c2df0081 0xd540208419008a 0x10c401c801f0066)))) (q (q (q (w 0x1162f680128083 0x15f42d980c10a19 0x1204009840d0002 0x1a42b6801f0066) (w 0x403480250082 0x19ec01540258082 0x1062a185b28057 0x8fa024c67b001d)) (q (w 0xac012405b886e 0x16241b4800a804b 0x9401c845903b2 0x3a005c013003e) (w 0x6e00f80330036 0x1c06e827b0a6d 0x2b400d820b0a96 0xbbc2c485b30722))) (q (q (w 0x2841aa82470012 0x4c01682ed0856 0x2c017801f0066 0xd541718044800f) (w 0x1bec2a5401b803e 0x1c00d85890b2e 0x7c0d8802b048e 0x5f2003c00b0026)) (q (w 0xa9c339400b8846 0x1bec29d401b86b6 0xd6c2c480010ae2 0x9600f80070036) (w 0x30416f80730a19 0x120420685b3007a 0x6c1ad85890066 0x94009801f000e))))) (q (q (q (q (w 0x9601582470ada 0xae2bc805b0ae1 0xd421b8057011d 0xbe00081f1015a) (w 0x1422015c02b048d 0x10dc0c68535025e 0xac123800f00ca 0x40128113005e)) (q (w 0x7c003801b0066 0x1c00f80130bea 0xc6c02882bc800f 0x214004803708f6) (w 0xd7c02a8077010e 0x1042be401b822a 0x7c01980010036 0x45423380070026))) (q (q (w 0x3a000c013000e 0x1e00087c10122 0x10e4009c0010895 0x1a14055401b8002) (w 0xc3200fc0130002 0xfe416c8723039e 0x40a68109004b 0xae00d8007003e)) (q (w 0x13bc0b4808906e9 0xac1fc81b100d6 0x1c00f800108b2 0x4c00086850036) (w 0xc28b83468057 0xafc1b784590b12 0xac1fc87230612 0x400f801b000e)))) (q (q (q (w 0x94084814d03a6 0x6c00f80130002 0xe12e8001800e 0x2003c2910001) (w 0x27c0004013841e 0x7e14280008037 0x2015c14b0001 0x36c000402f81c2)) (q (w 0xd613980008067 0x201bc5450001 0x9bc00040398532 0x1061388000807b) (w 0x2022c0e90001 0x10c00040518c3a 0x15e27580008087 0x32000c0270001))) (q (q (w 0x9142be40038006 0x9e04e8336801b 0xda02ac0550641 0x1642db405b866a) (w 0x16243c783810486 0x2dc003857d00fe 0x16402a849280b3 0x84402d85a902e2)) (q (w 0x107a02ac54b006e 0x8f40c781a70016 0x1d5c1d981c3048a 0xdc003857d0d02) (w 0xbb42d984a507b2 0x192a005c4930642 0xc84249800b0096 0x2c02480368017)))))))) (q (q (q (q (q (q (w 0xfc2d1400b80aa 0xfe00783210032 0x16dc12181f90005 0x2fc2be85970b46) (w 0x1c543f482c708b2 0x322001c0550016 0x17842b881bd06d2 0x29401b81d90046)) (q (w 0x6f405885fe8047 0x29401b80190afa 0x19c01f85890046 0xc2c480a50046) (w 0x1c02a800b007e 0x15dc31081bc8007 0x2e052800f0876 0xc24983270b5d))) (q (q (w 0x1432001c54b006e 0x1a5a00cc5250cde 0xccc0284023805e 0xbe26b83a3057a) (w 0xb0c32a814d00dd 0x8c17682e1005e 0xc26b8407006e 0x25c017c0550047)) (q (w 0xc08986e50006 0xcea017c007005e 0xbe01780370cf6 0x4c01a806d0e11) (w 0x7fc0b4801f0002 0xc2418780330086 0x1f8400485ef0226 0xdc052833b0d0a)))) (q (q (q (w 0xc7426b85410caa 0xbc01180950632 0x602a80030146 0xb5404a819b0611) (w 0x1cec22383910742 0x1f41e284130cfa 0x840898001003a 0x1c01780030146)) (q (w 0x20401b40018a96 0x601c80008007 0x1dc4007802b002d 0xdc15580150a06) (w 0x2ba009c001005a 0x7629280370486 0x90c0de401f8afa 0xfe4012804c8043))) (q (q (w 0x423484590b12 0x8e00f84590796 0xbb4016804502cd 0xdb433c40258002) (w 0x1a0c01583550592 0x1c426f802d0002 0x400f802507a6 0x11f4292401f8046)) (q (w 0x9ac2884025806e 0xdc2d981e5004a 0x14c20140258afa 0x1f840ed802b0ec6) (w 0x428682f90ee2 0x149401b82430556 0x15f4012801f017a 0x26c010401f8a96))))) (q (q (q (q (w 0x7c21e854b0a3a 0x7e2be8023006e 0x90c01b833d0f1d 0x7c2a585890a4a) (w 0x61200fc0230afa 0x11a42bc40218002 0x3c21d84370aee 0x15ec32d80370042)) (q (w 0x1454000809b003e 0x18ac2ba40218a76 0x14ec28a809b0042 0x8600f865b006e) (w 0xdc04682290025 0x84000801f0cb6 0x18340c285b68027 0x196c00983cb0002))) (q (q (w 0x2f2009c021003e 0x8e0008037011a 0xac037822d0ed9 0x5a2012c001006e) (w 0x88429e801b0306 0x9400282cb0546 0x1c4400e80570df2 0x8c05e8001022a)) (q (w 0x6f2002c0210026 0x4046851f0136 0x6f2009c0370876 0xdc00280130796) (w 0x152c010801f0cb6 0xdc19e8236800b 0x1bdc00f80050cb6 0x47c29240058a96)))) (q (q (q (w 0xe42a580050afa 0x4e1b18005800e 0xf415f81610075 0xaf417f84cf0612) (w 0x4c2c4835f0f4e 0x152c08a825903c2 0x1c841b4401b8002 0x16cc0f281c50096)) (q (w 0xdc0238005067a 0x16da00dc01b0afa 0x6c2be80370baa 0x4234401b8b66) (w 0x140098028803b 0x7400d401f8036 0xadc213866c803b 0x7400d80050b8e))) (q (q (w 0xe042db401b803e 0x16242be8037067a 0x152c00f801d0036 0x761b780048037) (w 0x6a00fc35d0009 0x6c008813d0106 0x103c0be401b800a 0x12d40e1823d034e)) (q (w 0x182a010c1e50d8a 0xac2d780210096 0x5c2d98205005a 0x13c1ec80010902) (w 0x4c2c4800f006e 0x86a007c037009e 0x400281550082 0xdc342860c8027)))))) (q (q (q (q (w 0x3c0018013002e 0x16a410286588007 0x16c0018037002e 0xe00d857d0006) (w 0x6c01b86850179 0x1e0405e40038006 0x152a007c01b006e 0x2c2c440038006)) (q (w 0x4e00080148017 0x1b14006c00d0b6d 0x168c10280130b12 0x22c0024013802e) (w 0x6c01b80130016 0xa1c28640138006 0x243b8857d0b6e 0xc42af86a50366))) (q (q (w 0x1401b82c706ae 0xdc00580010006 0x6c00981b90006 0x5c00686248013) (w 0x1e042be860d014a 0x40138589006e 0xc004801b07a6 0x4004800e8003)) (q (w 0x62a586cb0a96 0x7400682ab0031 0x400280b9006e 0x152c00d857d0372) (w 0x2600e80008007 0x6c01b801f0015 0x152c00480030002 0x1409e80108007)))) (w 0x1c01c80030002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h62 h91 h95 h97 h103 h104 h108 h114 h126 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u27 := (R (R (R Z4049 u62 62) u91 91) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1228,Z2682,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z437 65),Z1514,Z3071,(R u65 Z437 65)⟩,⟨Z721,(R u98 Z1938 98),Z3908,Z721⟩,⟨(R u82 Z998 82),(R Z2302 u173 173),Z4115,(R u82 Z998 82)⟩⟩,⟨⟨Z172,(R u18 Z1293 18),(R (R Z2752 u119 119) u125 125),Z172⟩,⟨(R u27 Z524 27),(R (R Z1628 u31 31) u160 160),(R u63 Z3234 63),(R u27 Z524 27)⟩,⟨Z784,Z2102,Z3936,Z784⟩,⟨(R Z1070 u81 81),Z2359,Z4139,(R Z1070 u81 81)⟩⟩,⟨⟨Z277,(R u27 Z1399 27),Z2859,Z277⟩,⟨(R u108 Z611 108),(R u103 Z1777 103),Z3375,(R u108 Z611 108)⟩,⟨Z807,Z2170,Z3972,Z807⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2460 u44 44) u176 176),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u103 Z342 103),Z1453,(R (R Z2938 u59 59) u185 185),(R u103 Z342 103)⟩,⟨Z654,(R u103 Z1880 103),Z3774,Z654⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u108 Z2258 108),Z4055,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1189,(R (R Z2620 u59 59) u179 179),Z1189,Z1189⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u27 Z1247 27),(R Z2697 u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z449 65),Z1538,(R (R (R Z3096 u44 44) u59 59) u188 188),(R u65 Z449 65)⟩,⟨(R u95 Z753 95),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3914,(R u95 Z753 95)⟩,⟨(R u82 Z1009 82),(R Z2324 u111 111),(R (R Z4123 u62 62) u126 126),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z218 u133 133),(R u82 Z1323 82),Z2783,(R Z218 u133 133)⟩,⟨Z542,(R u95 Z1634 95),(R u63 Z3244 63),Z542⟩,⟨Z788,(R Z2112 u97 97),Z3945,Z788⟩,⟨(R u18 Z1087 18),Z2370,(R (R Z4157 u62 62) u126 126),(R u18 Z1087 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u27 Z1404 27),(R Z2881 u184 184),(R Z298 u66 66)⟩,⟨Z622,(R u103 Z1790 103),Z3488,Z622⟩,⟨Z812,(R (R Z2196 u59 59) u171 171),Z3979,Z812⟩,⟨Z1156,Z2499,Z1156,Z1156⟩⟩,⟨⟨Z347,(R (R Z1470 u31 31) u157 157),(R (R Z2960 u123 123) u125 125),Z347⟩,⟨Z663,Z1887,Z3823,Z663⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u108 Z2265 108),Z4061,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1199,(R (R Z2642 u119 119) u123 123),Z1199,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1268,(R Z2722 u181 181),(R u65 Z115 65)⟩,⟨(R Z484 u2 2),(R u127 (R u95 Z1583 95) 127),(R (R Z3119 u123 123) u128 128),(R Z484 u2 2)⟩,⟨(R Z772 u111 111),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3919,(R Z772 u111 111)⟩,⟨Z1025,Z2329,Z4129,Z1025⟩⟩,⟨⟨(R u65 Z233 65),Z1337,(R (R Z2805 u114 114) u126 126),(R u65 Z233 65)⟩,⟨Z551,(R u95 Z1640 95),(R u63 Z3271 63),Z551⟩,⟨Z792,(R u34 Z2137 34),Z3952,Z792⟩,⟨(R u82 Z1115 82),(R u63 Z2392 63),Z4163,(R u82 Z1115 82)⟩⟩,⟨⟨Z317,Z1436,(R (R (R Z2906 u104 104) u119 119) u128 128),Z317⟩,⟨Z633,(R u34 Z1811 34),Z3553,Z633⟩,⟨Z816,(R (R Z2222 u111 111) u123 123),Z4024,Z816⟩,⟨(R u95 Z1166 95),Z2525,(R u95 Z1166 95),(R u95 Z1166 95)⟩⟩,⟨⟨Z391,(R u95 Z1485 95),(R (R Z2990 u50 50) u62 62),Z391⟩,⟨Z671,(R u103 Z1894 103),Z3866,Z671⟩,⟨(R u27 Z935 27),(R u108 Z2269 108),Z4069,(R u27 Z935 27)⟩,⟨Z1216,Z2652,Z1216,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1283 u81 81) u91 91),(R (R Z2747 u119 119) u125 125),(R u65 Z127 65)⟩,⟨Z512,(R u127 (R u95 Z1595 95) 127),(R u63 Z3138 63),Z512⟩,⟨Z780,Z2076,Z3930,Z780⟩,⟨Z1057,Z2342,Z4135,Z1057⟩⟩,⟨⟨Z244,(R (R (R (R u27 Z1367 27) u31 31) u59 59) u155 155),(R u63 Z2817 63),Z244⟩,⟨Z565,(R u98 Z1736 98),Z3317,Z565⟩,⟨Z796,(R u108 (R u98 Z2154 98) 108),Z3965,Z796⟩,⟨Z1126,Z2435,Z1126,Z1126⟩⟩,⟨⟨(R u103 Z333 103),(R Z1441 u91 91),Z2912,(R u103 Z333 103)⟩,⟨Z648,(R u98 Z1829 98),Z3639,Z648⟩,⟨Z821,(R u108 Z2254 108),Z4030,Z821⟩,⟨(R Z1178 u119 119),Z2594,(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩,⟨⟨(R Z404 u104 104),Z1502,Z3001,(R Z404 u104 104)⟩,⟨Z716,(R u34 Z1911 34),Z3900,Z716⟩,⟨(R (R Z967 u81 81) u91 91),(R u108 Z2275 108),Z4075,(R (R Z967 u81 81) u91 91)⟩,⟨Z1224,Z2678,Z1224,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1229,Z2690,(R u65 Z24 65)⟩,⟨(R u65 Z443 65),Z1528,(R (R (R Z3092 u44 44) u59 59) u188 188),(R u65 Z443 65)⟩,⟨Z723,(R u98 Z1948 98),Z3909,Z723⟩,⟨(R u82 Z1000 82),Z2307,Z4118,(R u82 Z1000 82)⟩⟩,⟨⟨Z184,(R u18 Z1297 18),Z2753,Z184⟩,⟨(R u27 Z529 27),(R (R Z1629 u31 31) u160 160),(R u63 Z3235 63),(R u27 Z529 27)⟩,⟨Z785,Z2103,Z3938,Z785⟩,⟨(R Z1072 u81 81),Z2362,(R (R Z4140 u62 62) u126 126),(R Z1072 u81 81)⟩⟩,⟨⟨Z287,(R u27 Z1400 27),Z2869,Z287⟩,⟨Z612,(R u103 Z1778 103),Z3412,Z612⟩,⟨Z808,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3975,Z808⟩,⟨(R (R Z1153 u31 31) u151 151),(R u108 Z2474 108),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u103 Z344 103),Z1454,Z2947,(R u103 Z344 103)⟩,⟨Z657,(R u103 Z1881 103),Z3800,Z657⟩,⟨(R u82 Z906 82),(R u108 Z2259 108),Z4056,(R u82 Z906 82)⟩,⟨Z1190,Z2623,Z1190,Z1190⟩⟩⟩,⟨⟨⟨Z88,(R u27 Z1248 27),(R Z2699 u114 114),Z88⟩,⟨(R u65 Z450 65),Z1540,(R u108 Z3111 108),(R u65 Z450 65)⟩,⟨(R u95 Z756 95),(R (R (R u103 Z2006 103) u104 104) u111 111),Z3916,(R u95 Z756 95)⟩,⟨(R u82 Z1010 82),(R (R Z2325 u111 111) u125 125),Z4124,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1325 82),Z2789,(R u65 Z225 65)⟩,⟨Z543,(R u95 Z1635 95),(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191),Z543⟩,⟨Z789,(R Z2114 u97 97),Z3946,Z789⟩,⟨(R u82 Z1103 82),(R Z2380 u126 126),Z4158,(R u82 Z1103 82)⟩⟩,⟨⟨Z300,Z1413,(R Z2883 u184 184),Z300⟩,⟨Z628,(R u103 Z1791 103),Z3491,Z628⟩,⟨Z813,(R u108 Z2198 108),(R (R Z3980 u62 62) u126 126),Z813⟩,⟨(R u95 Z1157 95),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u95 Z1157 95),(R u95 Z1157 95)⟩⟩,⟨⟨Z353,(R (R Z1471 u31 31) u157 157),(R (R Z2961 u123 123) u125 125),Z353⟩,⟨Z664,Z1888,Z3848,Z664⟩,⟨Z917,(R u108 Z2266 108),Z4063,Z917⟩,⟨Z1202,(R (R Z2645 u119 119) u123 123),Z1202,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1271,(R Z2726 u181 181),(R u65 Z118 65)⟩,⟨Z486,(R u127 (R u95 Z1588 95) 127),(R u63 Z3135 63),Z486⟩,⟨Z777,Z2031,Z3924,Z777⟩,⟨Z1037,Z2330,Z4130,Z1037⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R (R u27 Z1363 27) u31 31) u59 59) u155 155),(R u63 Z2808 63),(R u65 Z237 65)⟩,⟨Z556,(R Z1658 u128 128),(R u63 Z3272 63),Z556⟩,⟨Z793,(R u108 (R u98 Z2145 98) 108),Z3955,Z793⟩,⟨(R u82 Z1119 82),(R u63 Z2394 63),(R (R Z4164 u62 62) u126 126),(R u82 Z1119 82)⟩⟩,⟨⟨Z328,Z1437,(R (R Z2907 u119 119) u128 128),Z328⟩,⟨Z634,(R u34 Z1815 34),Z3559,Z634⟩,⟨Z818,(R u108 Z2250 108),Z4025,Z818⟩,⟨Z1167,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1167,Z1167⟩⟩,⟨⟨Z400,(R Z1498 u125 125),(R (R Z2991 u50 50) u62 62),Z400⟩,⟨(R Z695 u142 142),Z1898,Z3895,(R Z695 u142 142)⟩,⟨Z950,(R u108 Z2270 108),Z4070,Z950⟩,⟨Z1218,Z2655,Z1218,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1285 u81 81) u91 91),(R (R Z2748 u119 119) u125 125),(R u65 Z129 65)⟩,⟨(R u27 Z518 27),(R u127 (R u95 Z1599 95) 127),(R u63 Z3139 63),(R u27 Z518 27)⟩,⟨Z781,Z2093,Z3931,Z781⟩,⟨Z1058,Z2344,Z4136,Z1058⟩⟩,⟨⟨Z249,Z1394,(R u63 Z2821 63),Z249⟩,⟨(R (R Z588 u44 44) u140 140),(R u98 Z1739 98),Z3318,(R (R Z588 u44 44) u140 140)⟩,⟨Z797,(R u108 (R u98 Z2157 98) 108),Z3966,Z797⟩,⟨Z1129,Z2444,Z1129,Z1129⟩⟩,⟨⟨(R u103 Z335 103),(R Z1442 u91 91),Z2919,(R u103 Z335 103)⟩,⟨Z650,(R u108 (R u98 Z1839 98) 108),Z3641,Z650⟩,⟨Z822,(R u108 Z2255 108),(R (R Z4033 u62 62) u126 126),Z822⟩,⟨Z1182,Z2606,Z1182,Z1182⟩⟩,⟨⟨(R Z405 u104 104),Z1503,(R (R Z3012 u114 114) u126 126),(R Z405 u104 104)⟩,⟨Z718,(R u34 Z1916 34),Z3902,Z718⟩,⟨(R u18 Z971 18),(R Z2297 u173 173),Z4077,(R u18 Z971 18)⟩,⟨Z1225,Z2679,Z1225,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,Z2691,(R u65 Z25 65)⟩,⟨(R u65 Z446 65),Z1532,(R (R Z3093 u59 59) u188 188),(R u65 Z446 65)⟩,⟨Z724,(R u98 Z1950 98),Z3912,Z724⟩,⟨(R u82 Z1007 82),Z2320,Z4120,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1316 82),(R (R Z2779 u50 50) u62 62),(R Z190 u66 66)⟩,⟨(R u27 Z531 27),(R (R Z1630 u31 31) u160 160),(R u63 Z3238 63),(R u27 Z531 27)⟩,⟨Z786,Z2106,(R (R Z3939 u62 62) u126 126),Z786⟩,⟨(R Z1074 u81 81),Z2364,Z4153,(R Z1074 u81 81)⟩⟩,⟨⟨Z288,(R u27 Z1401 27),Z2874,Z288⟩,⟨Z618,(R u103 Z1779 103),Z3417,Z618⟩,⟨Z810,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3976,Z810⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u103 Z345 103),Z1465,Z2958,(R u103 Z345 103)⟩,⟨Z659,(R u103 Z1882 103),Z3817,Z659⟩,⟨(R u82 Z907 82),(R u108 Z2261 108),Z4059,(R u82 Z907 82)⟩,⟨Z1191,Z2630,Z1191,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1260 u17 17),Z2700,(R u1 Z91 1)⟩,⟨(R u65 Z452 65),(R Z1548 u126 126),Z3112,(R u65 Z452 65)⟩,⟨(R u95 Z758 95),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R (R Z3917 u62 62) u126 126),(R u95 Z758 95)⟩,⟨(R u82 Z1012 82),(R (R Z2326 u111 111) u125 125),Z4127,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1331 82),Z2795,(R u65 Z231 65)⟩,⟨Z545,(R u95 Z1637 95),(R u63 Z3269 63),Z545⟩,⟨Z790,(R Z2115 u97 97),Z3950,Z790⟩,⟨(R u82 Z1107 82),(R u63 Z2385 63),Z4160,(R u82 Z1107 82)⟩⟩,⟨⟨Z308,Z1432,(R Z2884 u184 184),Z308⟩,⟨Z630,(R Z1796 u97 97),Z3493,Z630⟩,⟨Z814,(R u108 Z2200 108),Z4019,Z814⟩,⟨Z1158,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1158,Z1158⟩⟩,⟨⟨Z382,(R (R Z1473 u31 31) u157 157),(R (R Z2964 u123 123) u125 125),Z382⟩,⟨Z665,(R u103 Z1892 103),Z3849,Z665⟩,⟨(R u27 Z922 27),(R u108 Z2267 108),(R (R Z4064 u62 62) u126 126),(R u27 Z922 27)⟩,⟨Z1212,(R (R Z2646 u119 119) u123 123),Z1212,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1280,Z2732,(R u65 Z125 65)⟩,⟨Z497,(R u127 (R u95 Z1589 95) 127),(R u63 Z3136 63),Z497⟩,⟨Z778,Z2064,Z3925,Z778⟩,⟨Z1038,Z2331,Z4131,Z1038⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R (R u27 Z1364 27) u31 31) u59 59) u155 155),(R u63 Z2811 63),(R u65 Z238 65)⟩,⟨(R Z559 u91 91),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3273 63),(R Z559 u91 91)⟩,⟨Z794,(R u98 Z2148 98),Z3957,Z794⟩,⟨(R u82 Z1120 82),(R u63 Z2398 63),(R (R Z4166 u62 62) u126 126),(R u82 Z1120 82)⟩⟩,⟨⟨(R u103 Z330 103),Z1438,(R (R (R Z2909 u104 104) u119 119) u128 128),(R u103 Z330 103)⟩,⟨Z645,(R u108 (R u98 Z1827 98) 108),Z3613,Z645⟩,⟨Z819,(R u108 Z2252 108),Z4028,Z819⟩,⟨(R u95 Z1169 95),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u95 Z1169 95),(R u95 Z1169 95)⟩⟩,⟨⟨(R Z401 u104 104),Z1500,Z2994,(R Z401 u104 104)⟩,⟨Z703,(R Z1903 u97 97),Z3896,Z703⟩,⟨Z962,(R u108 Z2271 108),Z4073,Z962⟩,⟨Z1222,Z2656,Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1287 u81 81) u91 91),(R Z2749 u119 119),(R u65 Z130 65)⟩,⟨Z519,(R u95 (R Z1600 u91 91) 95),(R u63 Z3140 63),Z519⟩,⟨Z782,Z2096,Z3934,Z782⟩,⟨Z1065,Z2356,Z4137,Z1065⟩⟩,⟨⟨(R Z270 u2 2),(R u27 Z1395 27),(R u63 Z2824 63),(R Z270 u2 2)⟩,⟨(R (R Z590 u44 44) u140 140),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3327,(R (R Z590 u44 44) u140 140)⟩,⟨Z804,(R u98 Z2160 98),Z3970,Z804⟩,⟨Z1136,(R (R Z2458 u44 44) u176 176),Z1136,Z1136⟩⟩,⟨⟨(R u103 Z336 103),Z1447,Z2922,(R u103 Z336 103)⟩,⟨Z651,(R u108 (R u98 Z1840 98) 108),Z3756,Z651⟩,⟨Z823,(R u108 Z2256 108),Z4050,Z823⟩,⟨Z1185,Z2613,Z1185,Z1185⟩⟩,⟨⟨(R u1 Z414 1),Z1508,(R (R Z3016 u114 114) u126 126),(R u1 Z414 1)⟩,⟨Z719,(R u98 Z1936 98),Z3903,Z719⟩,⟨(R u18 Z985 18),(R Z2299 u173 173),(R (R Z4078 u62 62) u126 126),(R u18 Z985 18)⟩,⟨Z1226,Z2680,Z1226,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u27 Z1236 27),(R Z2696 u114 114),(R u65 Z28 65)⟩,⟨(R u65 Z447 65),Z1534,(R (R (R Z3094 u44 44) u59 59) u188 188),(R u65 Z447 65)⟩,⟨Z752,(R u103 Z1997 103),Z3913,Z752⟩,⟨(R u82 Z1008 82),(R (R Z2323 u111 111) u125 125),Z4122,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1319 82),Z2782,(R Z191 u66 66)⟩,⟨Z539,(R (R Z1631 u31 31) u160 160),(R u63 Z3239 63),Z539⟩,⟨Z787,Z2109,Z3940,Z787⟩,⟨(R u18 Z1081 18),Z2368,Z4154,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u27 Z1402 27),Z2878,(R Z296 u66 66)⟩,⟨Z621,(R u103 Z1789 103),Z3418,Z621⟩,⟨Z811,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3977,Z811⟩,⟨(R (R Z1155 u31 31) u151 151),Z2488,(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z1469 u31 31) u157 157),(R (R Z2959 u123 123) u125 125),(R u103 Z346 103)⟩,⟨Z660,Z1886,Z3821,Z660⟩,⟨(R u82 Z910 82),(R u108 Z2262 108),Z4060,(R u82 Z910 82)⟩,⟨Z1192,(R (R Z2641 u119 119) u123 123),Z1192,Z1192⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),Z1267,Z2709,(R Z113 u131 131)⟩,⟨Z455,(R Z1551 u126 126),(R u108 Z3117 108),Z455⟩,⟨(R u95 Z767 95),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3918,(R u95 Z767 95)⟩,⟨Z1023,(R (R Z2328 u111 111) u125 125),Z4128,Z1023⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),(R (R Z2804 u114 114) u126 126),(R u65 Z232 65)⟩,⟨Z547,(R u95 Z1638 95),(R u63 Z3270 63),Z547⟩,⟨Z791,(R u34 Z2125 34),Z3951,Z791⟩,⟨(R u82 Z1109 82),(R u63 Z2388 63),(R (R Z4161 u62 62) u126 126),(R u82 Z1109 82)⟩⟩,⟨⟨Z314,Z1433,Z2898,Z314⟩,⟨Z632,(R u34 Z1800 34),Z3496,Z632⟩,⟨Z815,(R u108 Z2205 108),Z4023,Z815⟩,⟨Z1161,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1161,Z1161⟩⟩,⟨⟨Z385,(R u95 Z1484 95),Z2965,Z385⟩,⟨Z669,(R u103 Z1893 103),Z3854,Z669⟩,⟨(R u27 Z934 27),(R u108 Z2268 108),Z4068,(R u27 Z934 27)⟩,⟨Z1215,Z2647,Z1215,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1282 u81 81) u91 91),Z2736,(R u65 Z126 65)⟩,⟨(R Z510 u66 66),(R u127 (R u95 Z1594 95) 127),(R u63 Z3137 63),(R Z510 u66 66)⟩,⟨Z779,Z2067,Z3929,Z779⟩,⟨Z1053,Z2333,(R (R Z4132 u62 62) u126 126),Z1053⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R (R u27 Z1366 27) u31 31) u59 59) u155 155),(R u63 Z2815 63),(R u65 Z239 65)⟩,⟨(R Z564 u91 91),(R u98 Z1735 98),(R u63 Z3274 63),(R Z564 u91 91)⟩,⟨Z795,(R u98 Z2151 98),(R (R Z3960 u62 62) u126 126),Z795⟩,⟨(R u82 Z1121 82),(R u63 Z2401 63),(R (R Z4167 u62 62) u126 126),(R u82 Z1121 82)⟩⟩,⟨⟨Z331,Z1439,(R (R (R Z2910 u104 104) u119 119) u128 128),Z331⟩,⟨Z646,(R u98 Z1828 98),Z3637,Z646⟩,⟨Z820,(R u108 Z2253 108),Z4029,Z820⟩,⟨(R u95 Z1172 95),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u95 Z1172 95),(R u95 Z1172 95)⟩⟩,⟨⟨(R Z403 u104 104),Z1501,Z2995,(R Z403 u104 104)⟩,⟨Z714,Z1905,Z3897,Z714⟩,⟨(R (R Z964 u81 81) u91 91),(R u108 Z2273 108),Z4074,(R (R Z964 u81 81) u91 91)⟩,⟨Z1223,(R Z2671 u50 50),Z1223,Z1223⟩⟩⟩,⟨⟨⟨Z146,Z1288,(R (R Z2750 u119 119) u125 125),Z146⟩,⟨(R u27 Z522 27),Z1606,(R u63 Z3232 63),(R u27 Z522 27)⟩,⟨Z783,Z2100,Z3935,Z783⟩,⟨Z1069,Z2357,Z4138,Z1069⟩⟩,⟨⟨Z275,(R u27 Z1397 27),(R Z2829 u39 39),Z275⟩,⟨(R u108 Z606 108),Z1746,Z3328,(R u108 Z606 108)⟩,⟨Z805,(R u98 Z2161 98),Z3971,Z805⟩,⟨Z1142,(R Z2459 u176 176),Z1142,Z1142⟩⟩,⟨⟨(R u103 Z341 103),Z1452,(R (R Z2934 u59 59) u185 185),(R u103 Z341 103)⟩,⟨Z653,Z1852,Z3765,Z653⟩,⟨Z824,(R u108 Z2257 108),Z4054,Z824⟩,⟨Z1188,(R (R Z2616 u59 59) u179 179),Z1188,Z1188⟩⟩,⟨⟨(R u1 Z426 1),Z1512,(R (R Z3017 u114 114) u126 126),(R u1 Z426 1)⟩,⟨Z720,(R u98 Z1937 98),Z3907,Z720⟩,⟨(R u82 Z997 82),(R Z2300 u173 173),Z4114,(R u82 Z997 82)⟩,⟨Z1227,Z2681,Z1227,Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
