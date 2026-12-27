import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1872136 : Store4 := (node (node (node (node (node (lf 548871) (lf 103916399599773) (lf 1117025763931635894) (lf 119860592590926)) (node (lf 100615582834823) (lf 13893157006) (lf 3490135) (lf 100615582834823)) (node (lf 1859747) (lf 990912328639266970) (lf 126454038577176) (lf 1859747)) (node (lf 96768768655502) (lf 9150666052579048063144) (lf 16644333688) (lf 96768768655502))) (node (node (lf 11208351879) (lf 1679555) (lf 139104127525053) (lf 133055269191766)) (node (lf 50029725442067) (lf 8929188018558074372242) (lf 3359079) (lf 50029725442067)) (node (lf 100616656707719) (lf 139103053766861) (lf 123155772080156) (lf 100616656707719)) (node (lf 12416622771) (lf 132507057873069) (lf 16644423800) (lf 12416622771))) (node (node (lf 96217938911371) (lf 8486466154191170060422) (lf 3244315) (lf 133055940280416)) (node (lf 120409073868939) (lf 14564384919) (lf 3391859) (lf 120409073868939)) (node (lf 15637881001) (lf 63229100089443) (lf 14362591318) (lf 15637881001)) (node (lf 12282388647) (lf 1990771) (lf 16912924796) (lf 12282388647))) (node (node (lf 14161240211) (lf 129207314768011) (lf 3522881) (lf 131957099724906)) (node (lf 87971601793174) (lf 136904298930329) (lf 3416479) (lf 87971601793174)) (node (lf 8633913990596238000266) (lf 1612345848116068390) (lf 1523875) (lf 8633913990596238000266)) (node (lf 1116994424494424216) (lf 139104664576181) (lf 14362001475) (lf 1116994424494424216)))) (node (node (node (lf 1204359) (lf 499769) (lf 1693419988130267192) (lf 128656685744206)) (node (lf 118208171532423) (lf 925775) (lf 3440987) (lf 118208171532423)) (node (lf 1417385) (lf 53332555816989) (lf 136349643374616) (lf 1417385)) (node (lf 131953275011240) (lf 1630362445917274154) (lf 1425475) (lf 131953275011240))) (node (node (lf 13356032135) (lf 1745101) (lf 139104060407996) (lf 14630559834)) (node (lf 102815008792731) (lf 14832836821) (lf 3506535) (lf 102815008792731)) (node (lf 6715398561535624495238) (lf 139103322218701) (lf 128653330300956) (lf 6715398561535624495238)) (node (lf 12416622741) (lf 139104127393965) (lf 1597622) (lf 12416622741))) (node (node (lf 113810124955783) (lf 15638143177) (lf 3195173) (lf 15704342629)) (node (lf 51129237069845) (lf 53332287348761) (lf 3539315) (lf 51129237069845)) (node (lf 102816082665643) (lf 8929278099347788546210) (lf 1876126) (lf 102816082665643)) (node (lf 1515577) (lf 1666395090623021106) (lf 14362820694) (lf 1515577))) (node (node (lf 15944596496403) (lf 8634058124478159274122) (lf 3293509) (lf 136355548954736)) (node (lf 88521357631641) (lf 9150593986187843141784) (lf 85772107743256) (lf 88521357631641)) (node (lf 12684992683) (lf 15504007335) (lf 13825761358) (lf 12684992683)) (node (lf 102816351084699) (lf 9150688575524852891828) (lf 15033983072) (lf 102816351084699)))) (node (node (node (lf 1335435) (lf 614467) (lf 16712114393) (lf 138552290541646)) (node (lf 48929945346069) (lf 50033618231379) (lf 3318163) (lf 48929945346069)) (node (lf 1876141) (lf 51133398229021) (lf 11678220316) (lf 1876141)) (node (lf 102816485367955) (lf 129758144512170) (lf 14631157850) (lf 102816485367955))) (node (node (lf 9597722763) (lf 1630279) (lf 3350935) (lf 131956025983066)) (node (lf 102814874558603) (lf 9003002018649834406036) (lf 3441003) (lf 102814874558603)) (node (lf 7046766631) (lf 139103053652125) (lf 1294371) (lf 7046766631)) (node (lf 9002857885867424759956) (lf 9298240007367613317292) (lf 15033876576) (lf 9002857885867424759956))) (node (node (lf 927837190347636870) (lf 58829979639883) (lf 3162419) (lf 16242221170)) (node (lf 121506840682651) (lf 119311441764505) (lf 3424633) (lf 121506840682651)) (node (lf 129205167038635) (lf 1876195) (lf 16241639538) (lf 129205167038635)) (node (lf 101717107974297) (lf 16309182643) (lf 1876154) (lf 101717107974297))) (node (node (lf 954862087519273109) (lf 14832738507) (lf 3440975) (lf 138555109113976)) (node (lf 1335331) (lf 1558296054712582170) (lf 12215058456) (lf 1335331)) (node (lf 15906349229) (lf 66528037642343) (lf 15033720928) (lf 15906349229)) (node (lf 103366643761306) (lf 2040023) (lf 15436636262) (lf 103366643761306)))) (node (node (node (lf 873787397950750854) (lf 1663171) (lf 1711436585662906428) (lf 15369683030)) (node (lf 972865490711134356) (lf 120410953375891) (lf 3490145) (lf 972865490711134356)) (node (lf 1324080283297005574) (lf 123709890977997) (lf 13087506460) (lf 1324080283297005574)) (node (lf 133603213598867) (lf 68727060930667) (lf 15436464230) (lf 133603213598867))) (node (node (lf 11476885643) (lf 118211393151111) (lf 3547567) (lf 15369764960)) (node (lf 102815008776331) (lf 1540279456911376406) (lf 3375473) (lf 102815008776331)) (node (lf 12416524455) (lf 15101296856) (lf 1523870) (lf 12416524455)) (node (lf 101717107859607) (lf 16175169768) (lf 15704965226) (lf 101717107859607))) (node (node (lf 10403111059) (lf 129206509478091) (lf 3375425) (lf 131956831289446)) (node (lf 88521357615255) (lf 136904298930389) (lf 3187075) (lf 88521357615255)) (node (lf 129205167022219) (lf 1892455) (lf 1425571) (lf 129205167022219)) (node (lf 136901614297241) (lf 66528306159701) (lf 16241868914) (lf 136901614297241))) (node (node (lf 87421443301523) (lf 1695823) (lf 3359063) (lf 87421443301523)) (node (lf 811043) (lf 120410684874907) (lf 113259898847256) (lf 811043)) (node (lf 96218744414351) (lf 132506789404873) (lf 15704342563) (lf 96218744414351)) (node (lf 4094009373) (lf 1990839) (lf 16643981379) (lf 4094009373))))) (node (node (node (node (lf 548883) (lf 139100906021037) (lf 2039929) (lf 123159127523406)) (node (lf 100615985488019) (lf 113813011087502) (lf 3539287) (lf 100615985488019)) (node (lf 10773348927599370633250) (lf 120410617757850) (lf 128653061865496) (lf 10773348927599370633250)) (node (lf 96218677297294) (lf 9150634525732254580904) (lf 16912769148) (lf 96218677297294))) (node (node (lf 13355835527) (lf 1745091) (lf 139104597410012) (lf 136353804124246)) (node (lf 1270030489893355530) (lf 14564368595) (lf 3408231) (lf 1270030489893355530)) (node (lf 100617059360903) (lf 139103053766813) (lf 10469810204) (lf 100617059360903)) (node (lf 12685058227) (lf 139104127639757) (lf 16912859260) (lf 12685058227))) (node (node (lf 113810124955787) (lf 8486466157489704943750) (lf 3375389) (lf 136354475212896)) (node (lf 8043492070650799079562) (lf 972895731106496662) (lf 3424627) (lf 8043492070650799079562)) (node (lf 1044936280432255142) (lf 106994141370980030466244642) (lf 14631026778) (lf 1044936280432255142)) (node (lf 12282388631) (lf 64329148555347) (lf 1523779) (lf 12282388631))) (node (node (lf 14161436819) (lf 8043708269824413548682) (lf 3547567) (lf 133056611369066)) (node (lf 87971601793166) (lf 9150593986187843240136) (lf 3441021) (lf 87971601793166)) (node (lf 4094009387) (lf 1612345298024710182) (lf 1597475) (lf 4094009387)) (node (lf 103916399648939) (lf 139104933028053) (lf 14362894422) (lf 103916399648939)))) (node (node (node (lf 1335431) (lf 21475328056) (lf 1693419988130136120) (lf 131955220676686)) (node (lf 118209782210711) (lf 925773) (lf 3473755) (lf 118209782210711)) (node (lf 1482921) (lf 68725718605909) (lf 138548666662936) (lf 1482921)) (node (lf 1466419) (lf 1630361895557480490) (lf 1597614) (lf 1466419))) (node (node (lf 891803995751956615) (lf 1876173) (lf 3162371) (lf 15369715802)) (node (lf 120407194837147) (lf 16443449557) (lf 3309929) (lf 120407194837147)) (node (lf 8486285992611741450374) (lf 123709890863261) (lf 131951865233436) (lf 8486285992611741450374)) (node (lf 16443187381) (lf 9298240007368016167084) (lf 13825917006) (lf 16443187381))) (node (node (lf 113811198697607) (lf 127557845983430) (lf 3326245) (lf 15705350250)) (node (lf 10478164998020038606868) (lf 66526426882073) (lf 3342709) (lf 10478164998020038606868)) (node (lf 96218878664843) (lf 827491) (lf 15436333158) (lf 96218878664843)) (node (lf 8120639541) (lf 16443662547) (lf 14631256154) (lf 8120639541))) (node (node (lf 46731190542357) (lf 630859) (lf 3342661) (lf 138554572243056)) (node (lf 123705863954589) (lf 1794139) (lf 10604445720) (lf 123705863954589)) (node (lf 15906218155) (lf 15503777959) (lf 14362632278) (lf 15906218155)) (node (lf 846779546229620890) (lf 9298276040562678857908) (lf 1597541) (lf 846779546229620890)))) (node (node (node (lf 1597579) (lf 680003) (lf 1121530463204868280) (lf 119861129461846)) (node (lf 10330573028832560988180) (lf 63227757764691) (lf 3375457) (lf 10330573028832560988180)) (node (lf 1876149) (lf 68725718605853) (lf 12215091228) (lf 1876149)) (node (lf 133603213615283) (lf 129758144315562) (lf 15033811040) (lf 133603213615283))) (node (node (lf 10403045515) (lf 56630687948871) (lf 3449251) (lf 133055537627226)) (node (lf 120409073885339) (lf 1761367) (lf 3457387) (lf 120409073885339)) (node (lf 7046897705) (lf 1843297) (lf 1335454) (lf 7046897705)) (node (lf 101717107957927) (lf 1974385) (lf 1491045) (lf 101717107957927))) (node (node (lf 5570453523) (lf 50033081278475) (lf 3195187) (lf 16644874360)) (node (lf 121508719763613) (lf 123709622509769) (lf 3449251) (lf 121508719763613)) (node (lf 102816082649227) (lf 1908965) (lf 16644292728) (lf 102816082649227)) (node (lf 136901614297269) (lf 1099011914909499570) (lf 15436562534) (lf 136901614297269))) (node (node (lf 1237015) (lf 15906480331) (lf 3457359) (lf 1237015)) (node (lf 319523) (lf 1558295504352788506) (lf 12483493912) (lf 319523)) (node (lf 97318524510375) (lf 66527500754985) (lf 1335397) (lf 97318524510375)) (node (lf 102816283967642) (lf 2039991) (lf 15705071722) (lf 102816283967642)))) (node (node (node (lf 1105927) (lf 1728707) (lf 1711436585126035516) (lf 126458199326806)) (node (lf 7969822190145161576596) (lf 133605361344659) (lf 3514795) (lf 7969822190145161576596)) (node (lf 100617059377319) (lf 139103322218715) (lf 113260167282716) (lf 100617059377319)) (node (lf 8929043885775664726162) (lf 62129722712109) (lf 15704899690) (lf 8929043885775664726162))) (node (node (lf 13624369291) (lf 127007486173319) (lf 3383707) (lf 126458870415456)) (node (lf 120407194820747) (lf 1540278906820018198) (lf 3457393) (lf 120407194820747)) (node (lf 15637749927) (lf 15101296800) (lf 1294403) (lf 15637749927)) (node (lf 12416639143) (lf 132506990739632) (lf 16107618416) (lf 12416639143))) (node (node (lf 12013723795) (lf 129207314800843) (lf 3408193) (lf 133056342933606)) (node (lf 88521357615247) (lf 123709622493337) (lf 3219847) (lf 88521357615247)) (node (lf 6862972516324592599178) (lf 57731273482311) (lf 1490979) (lf 6862972516324592599178)) (node (lf 136901614280857) (lf 66528306159669) (lf 16644522104) (lf 136901614280857))) (node (node (lf 100615582834835) (lf 183623744045126) (lf 3408215) (lf 100615582834835)) (node (lf 1368227) (lf 120960977617098) (lf 117657945423896) (lf 1368227)) (node (lf 792729753094504590) (lf 136905372803273) (lf 15704809578) (lf 792729753094504590)) (node (lf 8389107741) (lf 1892567) (lf 16644595832) (lf 8389107741))))) (node (node (node (node (lf 9518817198302440800262) (lf 139100906021021) (lf 66528306077785) (lf 15369617486)) (node (lf 118208171532435) (lf 647245) (lf 3359067) (lf 118208171532435)) (node (lf 1417379) (lf 1810525) (lf 131951596797976) (lf 1417379)) (node (lf 132503030849709) (lf 1630362445917470794) (lf 1491118) (lf 132503030849709))) (node (node (lf 11208417415) (lf 1679561) (lf 139104597409980) (lf 138552827412566)) (node (lf 87421711769747) (lf 14832804051) (lf 3424615) (lf 87421711769747)) (node (lf 127005875364007) (lf 139103322218709) (lf 15369207836) (lf 127005875364007)) (node (lf 16443154611) (lf 139104396091597) (lf 1523894) (lf 16443154611))) (node (node (lf 113811198697611) (lf 14564270279) (lf 3522845) (lf 138553498501216)) (node (lf 8043618171440365453450) (lf 1777753) (lf 3473779) (lf 8043618171440365453450)) (node (lf 1400875) (lf 8634112179769926238370) (lf 15033679968) (lf 1400875)) (node (lf 12282290327) (lf 1666395641519816786) (lf 1597626) (lf 12282290327))) (node (node (lf 7748434236364146507923) (lf 8634004080183119200394) (lf 3178821) (lf 136355146301546)) (node (lf 87971601760398) (lf 9150593986187843240088) (lf 3506557) (lf 87971601760398)) (node (lf 7315234859) (lf 15638257863) (lf 1335363) (lf 7315234859)) (node (lf 103916399648923) (lf 139104933028021) (lf 14631329882) (lf 103916399648923)))) (node (node (node (lf 1597575) (lf 1597507) (lf 1693419987324829752) (lf 133054732320846)) (node (lf 7896026202252887867526) (lf 925793) (lf 3490139) (lf 7896026202252887867526)) (node (lf 1876137) (lf 51133398294557) (lf 10604478492) (lf 1876137)) (node (lf 1378130076700524562) (lf 130307900137643) (lf 13825851470) (lf 1378130076700524562))) (node (node (lf 204807) (lf 1876181) (lf 3195139) (lf 126458467762266)) (node (lf 102814874558611) (lf 14564368533) (lf 3359083) (lf 102814874558611)) (node (lf 8486322021408760414342) (lf 139103322218653) (lf 133051376877596) (lf 8486322021408760414342)) (node (lf 12685058197) (lf 8855504637150434525356) (lf 14362787926) (lf 12685058197))) (node (node (lf 113811198828687) (lf 1663051) (lf 3211559) (lf 16108003440)) (node (lf 1279072875734867994) (lf 66526963769369) (lf 3252619) (lf 1279072875734867994)) (node (lf 129204361732267) (lf 860261) (lf 15704768618) (lf 129204361732267)) (node (lf 8120639529) (lf 16443662515) (lf 15033909344) (lf 8120639529))) (node (node (lf 954862087250813074) (lf 7315497035) (lf 3359055) (lf 136355683172466)) (node (lf 123705863954585) (lf 1558296054712647754) (lf 10939990040) (lf 123705863954585)) (node (lf 12685025453) (lf 1044962122311188646) (lf 14630469667) (lf 12685025453)) (node (lf 103366643826858) (lf 2040051) (lf 1876163) (lf 103366643826858)))) (node (node (node (lf 1335443) (lf 811075) (lf 2072701) (lf 123159664394326)) (node (lf 101715631349911) (lf 63228026216531) (lf 3408225) (lf 101715631349911)) (node (lf 1026919682631073954) (lf 68725987057693) (lf 12483526684) (lf 1026919682631073954)) (node (lf 102816619585683) (lf 129207784521898) (lf 1425509) (lf 102816619585683))) (node (node (lf 11476787339) (lf 127007486189767) (lf 3482023) (lf 136354072559706)) (node (lf 102815008776339) (lf 1540279456911474758) (lf 3506539) (lf 102815008776339)) (node (lf 860201) (lf 193520556802136) (lf 1425566) (lf 860201)) (node (lf 101717107957911) (lf 202317723697256) (lf 1876150) (lf 101717107957911))) (node (node (lf 10134659219) (lf 58829174300683) (lf 3326259) (lf 16913309820)) (node (lf 8117288054694580748428) (lf 123709622509721) (lf 3506553) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 1941733) (lf 16912728188) (lf 129205167055019)) (node (lf 101717107875993) (lf 2007157) (lf 15704997994) (lf 101717107875993))) (node (node (lf 47830433718291) (lf 15906611405) (lf 3490127) (lf 47830433718291)) (node (lf 352291) (lf 121510733439179) (lf 10201096216) (lf 352291)) (node (lf 97318524510351) (lf 13282196226605860028456) (lf 15435874339) (lf 97318524510351)) (node (lf 1548349) (lf 1990887) (lf 16107724912) (lf 1548349)))) (node (node (node (lf 4765048839) (lf 1859779) (lf 139104664527069) (lf 128657222615126)) (node (lf 972878685320454294) (lf 8929206034056162730178) (lf 3539297) (lf 972878685320454294)) (node (lf 96218610196615) (lf 123709890977949) (lf 117658213859356) (lf 96218610196615)) (node (lf 1482805) (lf 139104396091627) (lf 16107552880) (lf 1482805))) (node (node (lf 13624500363) (lf 7896134315035445444742) (lf 3375385) (lf 128657893703776)) (node (lf 120409073901723) (lf 14564384979) (lf 3482023) (lf 120409073901723)) (node (lf 12416589993) (lf 15101264032) (lf 1597598) (lf 12416589993)) (node (lf 12416639127) (lf 16175169712) (lf 16241836146) (lf 12416639127))) (node (node (lf 14161207443) (lf 120410416439435) (lf 3440961) (lf 136354877866086)) (node (lf 88521357582479) (lf 136904298930377) (lf 3375485) (lf 88521357582479)) (node (lf 8633913991695816810658) (lf 1612345848116297798) (lf 1491107) (lf 8633913991695816810658)) (node (lf 1116994424628740248) (lf 68727597867093) (lf 16912957564) (lf 1116994424628740248))) (node (node (lf 87421443301511) (lf 13893189830) (lf 3424599) (lf 87421443301511)) (node (lf 1400995) (lf 120960977617050) (lf 119856968712216) (lf 1400995)) (node (lf 96768768688294) (lf 136905372803241) (lf 16107462768) (lf 96768768688294)) (node (lf 103916399665309) (lf 1892535) (lf 16913031292) (lf 103916399665309))))) (node (node (node (node (lf 1138823) (lf 1135011022027194524) (lf 1693419988130267224) (lf 126457662455886)) (node (lf 100615985488007) (lf 794703) (lf 3391835) (lf 100615985488007)) (node (lf 1482915) (lf 68725987057755) (lf 133051108442136) (lf 1482915)) (node (lf 132503030849705) (lf 1630362445917470762) (lf 1523886) (lf 132503030849705))) (node (node (lf 13355901063) (lf 1745097) (lf 139104597278908) (lf 123159932829786)) (node (lf 87421711769739) (lf 16443416787) (lf 3457383) (lf 87421711769739)) (node (lf 127005338427527) (lf 123709890928797) (lf 126454307012636) (lf 127005338427527)) (node (lf 12685090997) (lf 139104396091565) (lf 1491011) (lf 12685090997))) (node (node (lf 96217938911367) (lf 15638012103) (lf 3178789) (lf 15436914790)) (node (lf 1286173) (lf 66526963769431) (lf 3506547) (lf 1286173)) (node (lf 1342096881098178570) (lf 8929260084949279064226) (lf 1294437) (lf 1342096881098178570)) (node (lf 828762948696850582) (lf 1666395641519816754) (lf 13825949774) (lf 828762948696850582))) (node (node (lf 1220629) (lf 8634058123378647646346) (lf 3195205) (lf 133057014022256)) (node (lf 87421510402190) (lf 9150562459341049888920) (lf 3383707) (lf 87421510402190)) (node (lf 11879686315) (lf 15638257831) (lf 1597603) (lf 11879686315)) (node (lf 103916399583387) (lf 9298276040563618513076) (lf 15033172035) (lf 103916399583387)))) (node (node (node (lf 1204363) (lf 581699) (lf 16712114409) (lf 136353267253326)) (node (lf 1253401) (lf 1728595) (lf 3539291) (lf 1253401)) (node (lf 1482925) (lf 68725718605901) (lf 10940022812) (lf 1482925)) (node (lf 102816619602099) (lf 129758144512202) (lf 14362722390) (lf 102816619602099))) (node (node (lf 1138699) (lf 1026937276964864194) (lf 3227907) (lf 128657491050586)) (node (lf 120407060603027) (lf 16443482325) (lf 3391851) (lf 120407060603027)) (node (lf 3825541159) (lf 139103053717661) (lf 138548935098396) (lf 3825541159)) (node (lf 16443220149) (lf 9298226494919463764140) (lf 14631223386) (lf 16443220149))) (node (node (lf 927828394254614662) (lf 50033081294923) (lf 3162411) (lf 16241279077)) (node (lf 103914654638235) (lf 123709622509781) (lf 3375481) (lf 103914654638235)) (node (lf 102815948431499) (lf 958565) (lf 16107421808) (lf 102815948431499)) (node (lf 8120639513) (lf 16309313715) (lf 1523813) (lf 8120639513))) (node (node (lf 954862087519248530) (lf 893005) (lf 3408207) (lf 138554706460786)) (node (lf 123156108116120) (lf 1558296054712647706) (lf 11678187544) (lf 123156108116120)) (node (lf 15906250925) (lf 1908841) (lf 14631067738) (lf 15906250925)) (node (lf 103366643826842) (lf 2040039) (lf 15435874371) (lf 103366643826842)))) (node (node (node (lf 1597587) (lf 1630403) (lf 1711436585663037532) (lf 14362124374)) (node (lf 119307817394327) (lf 120410819158163) (lf 3440993) (lf 119307817394327)) (node (lf 1368103) (lf 123709890978005) (lf 10469531676) (lf 1368103)) (node (lf 133603213631667) (lf 1941613) (lf 1876142) (lf 133603213631667))) (node (node (lf 13624270987) (lf 113812943986823) (lf 3514795) (lf 138553095848026)) (node (lf 120407194820755) (lf 1540279456911474710) (lf 3539307) (lf 120407194820755)) (node (lf 11879653543) (lf 123709890961569) (lf 1491102) (lf 11879653543)) (node (lf 12416639155) (lf 132507057856689) (lf 15436529766) (lf 12416639155))) (node (node (lf 10403094675) (lf 120410416455883) (lf 3350935) (lf 128658296356966)) (node (lf 8117414157133615939724) (lf 119311441666201) (lf 3539321) (lf 8117414157133615939724)) (node (lf 129204361715851) (lf 2007269) (lf 1425443) (lf 129204361715851)) (node (lf 136901614297257) (lf 68727597867123) (lf 16107651184) (lf 136901614297257))) (node (node (lf 47830433718279) (lf 1062970472097464460) (lf 3539279) (lf 47830433718279)) (node (lf 417827) (lf 121510733373595) (lf 13087473688) (lf 417827)) (node (lf 97318524477583) (lf 136905372803303) (lf 15436374118) (lf 97318524477583)) (node (lf 4094074909) (lf 1990871) (lf 16241942642) (lf 4094074909)))) (node (node (node (lf 10134610055) (lf 1459221260487196738) (lf 139104664395965) (lf 131955757547606)) (node (lf 1269787) (lf 8043744303020015894674) (lf 3162467) (lf 1269787)) (node (lf 127005338443943) (lf 139103053766869) (lf 119857237147676) (lf 127005338443943)) (node (lf 7852171315) (lf 132507057873101) (lf 16241770610) (lf 7852171315))) (node (node (lf 94568470126730) (lf 8486430125394151096454) (lf 3522841) (lf 131956428636256)) (node (lf 120409073868947) (lf 14564384967) (lf 3359091) (lf 120409073868947)) (node (lf 15637815465) (lf 1859683) (lf 13825720398) (lf 15637815465)) (node (lf 100617327796375) (lf 16175136944) (lf 16644489336) (lf 100617327796375))) (node (node (lf 12013756563) (lf 129206509461643) (lf 3473729) (lf 138553901154406)) (node (lf 87421577519247) (lf 123709622395033) (lf 3391869) (lf 87421577519247)) (node (lf 8633859947400709554314) (lf 1612345848116297766) (lf 1523747) (lf 8633859947400709554314)) (node (lf 1116994424628641944) (lf 112434676543674628493180980) (lf 13826023502) (lf 1116994424628641944))) (node (node (lf 100615985504407) (lf 13893189774) (lf 3473751) (lf 100615985504407)) (node (lf 1466531) (lf 120960977551514) (lf 123155503644696) (lf 1466531)) (node (lf 96768768688270) (lf 132506789159081) (lf 16241680498) (lf 96768768688270)) (node (lf 139100906021045) (lf 1761463) (lf 117661569302606) (lf 139100906021045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ce107821506b9 0x1164250c4e70941 0x19de01a827e8ceb 0x134221cc43908c1) (w 0xb5c117446189a6 0x19e6269849685af 0x1284267467b89a2 0x129e21a84a68cfb)) (q (w 0x96c17d467f86c6 0x10de21b84d48d03 0x60a26ac03304fd 0x65c0f6468382aa) (w 0x1a1e14685d68d0b 0x1f407246898b9a 0x3fc0cc80188d17 0x114626c84508d1b))) (q (q (w 0x1092347c08b01cd 0xee2348c16902d6 0xe741c74693873a 0x137c27084948d2b) (w 0x178c2b580188d2f 0x161402685aa8d33 0x157402080188d37 0x126234ec5850b52)) (q (w 0x12f423944998936 0x11d624d847488e7 0x124c34fc4e70909 0x17942b780188d43) (w 0x1a8e34f84dc8adf 0x1a962c185fd0031 0x15c62b885e90031 0x15862e285610031)))) (q (q (q (w 0x112c10f843108d5 0x8bc194833a8bd3 0x1a9e19e82df05b6 0x1aa61948325045d) (w 0x164a168c2d105ad 0xbea16bc603009a 0x102a355c2190436 0xd5c2114437886e)) (q (w 0x134c23e46ad86aa 0x11e627384788d5f 0x157400c46b1899e 0x10dc24046b38b52) (w 0xc86190822e886f 0x16c42d682c70b7d 0x1ade23c84928d6b 0x39a35cc4e109bd))) (q (q (w 0x15ac08a46bb809a 0x160c08a456b8c32 0x10c422545838caa 0xcc0c144318206) (w 0x7b402f81b30032 0xbf2225c14903e2 0x104071461980ba 0x2d403c80e08cab)) (q (w 0x16a42ae80190d7b 0x2f4073455d8b4a 0x10c020858c8d7f 0x2e405a856e8d83) (w 0x5540be46c3817a 0x1b1e02080e68d8b 0x5541c946c98172 0x11b6273846c8727))))) (q (q (q (q (w 0x11ec243c4e1090d 0x902366c2ef0d97 0x4940c146cf842e 0x14440fd85a28da3) (w 0x15642c580188da7 0x177c2b480188ab3 0x15441a0854c8ad3 0x1b5e1a0863c8dab)) (q (w 0x4aa36cc15302fd 0x63c0f6412b81f6 0x10d621a84ba8db7 0x12ee2c782c70b41) (w 0x148432283130c4d 0x12b627384ac8a43 0x772322c23b0501 0x130a0eec1df0216))) (q (q (w 0x139c25f41df89a6 0x130e0a083be897f 0x9f2273c19503dd 0x12e236ec2170432) (w 0x133c20646df897e 0x106421984e28dc3 0xd541d7443389a2 0xef411283ae89a3)) (q (w 0x1b8e1df83530706 0x7ba372c0270501 0x10aa373c1a1034e 0xf64205442b89b2) (w 0x1bae1eb85528dd3 0x133a260c4e10981 0x1bbe1e386ed897e 0x1552378c3970771)))) (q (q (q (w 0xfe431046eb8dd6 0xfdc2de46f38b5a 0x9fa379c6f307fe 0x186407346f584ba) (w 0x59c0b04619816e 0x1be60c181810def 0x1bee07d80fd0305 0x2f417e46f98df2)) (q (w 0x1bfe1eb84188dfb 0xd1a380c04d04fd 0x392381c10106a2 0xec1ca47058092) (w 0xdc1ca47078072 0xa343054709806a 0x1c361b8840c8e17 0x5fa387c39d0721))) (q (q (w 0xe74211471182aa 0xfbc1f683468e27 0xfe41fe83468e2b 0xc8618f83208e2f) (w 0xbf238cc05d01c1 0x12f4259471b817e 0x5ac0b7817e8e3b 0x5a40b6817e8e3f)) (q (w 0x1c7e38f84290e43 0x4b2391c13702fd 0x5fc0c18137004a 0x1be401c81828e4b) (w 0x12be27084ae8e4f 0x1ca61cb83d50849 0x382395c2a70541 0x1cbe102872d81de)))))) (q (q (q (q (q (w 0x10a2398c3970709 0x86c1814733855e 0xf5c30847358432 0x12402685588e6f) (w 0x1a2e024868a8e73 0x153a39dc0b70ac1 0x106a39ec371077e 0xbe4073473f8732)) (q (w 0x129626984a48e83 0xe0a3a1c0b701cd 0x1d161dc83bd027e 0x1d1e16782d3045d) (w 0x8ba3a4c2dd045d 0x1bb4205474b848a 0x1d363a382c28ddb 0xbf23a7c10903c1))) (q (q (w 0xbd43a6475184e2 0x36c19d474d84e2 0x102a3a6c74d05fa 0x1d561eb87538596) (w 0x60a3abc36f0285 0x134141475982ae 0x13dc27680188eb7 0x10ec26e841a89db)) (q (w 0x1421584648877 0x1a4016842b843e 0xfaa016c09300d6 0x7ca1f5c41f035e) (w 0x17a4081441f832e 0x17a6155842289ef 0x8f21a2c3510689 0x3b435e423d848a)))) (q (q (q (w 0x1d7618d84268d7b 0xd1a3a8c7510605 0x10aa1a3c3f707f6 0x992215c24f04a6) (w 0x1d7e17e82fb0076 0x7ba1d7c275075d 0x10ec2424761817a 0xe641c2443b85da)) (q (w 0x1d8e1bb83be890b 0x1d9616f82db045d 0xeba3a4c2d90e91 0x1d9e1df83b902de) (w 0x12ce25984bd0915 0x94425ec38b05da 0x6940d781ec8ed3 0x1c8e39181828ed7))) (q (q (w 0xcd226ac03b09a9 0x1dbe177876d8d42 0x12341e2849b098d 0x134c238827a8ee3) (w 0xa1c2c944d388fa 0x11f433c83348ee7 0x11ae235821e88fb 0xcd233cc2870b19)) (q (w 0x137e26f84e1092a 0xc242d182050a21 0xc1419a44e1860e 0xd7433e840c8eeb) (w 0x10c073467d86e2 0x120624d84808eef 0x9f23bcc0ed0a69 0x382011c27f0046))))) (q (q (q (q (w 0x3b4345477b81da 0x9f401182408d17 0x167414685928483 0x127c26c84648efb) (w 0xdc41ae4465843e 0x125c35782b6893f 0x1e0612683948eff 0x9023b6c76d05d9)) (q (w 0x87a12cc22f04b2 0x73c277446988d2 0xd8c09883748f07 0x126c246437586ba) (w 0x126e0608302891b 0x1e1629a80bd0b0d 0x1e1e19d82a90679 0xd12381c21d0e05))) (q (q (w 0x3ec09443458202 0xa7e10d829e8253 0xd221f4c35707d1 0x85c12143498202) (w 0x66e07f819a8487 0x5720adc0fd02b5 0x3f40b0415d81fa 0x57e07e815e82c3)) (q (w 0xa72131c21904c5 0x86c150429d8436 0x4b607d812c8543 0xf9a11fc217047d) (w 0x86413343e786ae 0xeb61aa83ac84cf 0x9a2132c21904c9 0xd4c1c042698432)))) (q (q (q (w 0xec61aa83b08703 0xe0a1d5c3550755 0x10c39c438386a6 0x1cae10d872a8e73) (w 0x1bda38ac1010e29 0x40438b46f781fa 0x8f610b823c8e2f 0xd1a1f5c2af07d5)) (q (w 0xd3c1ef43478202 0x3de07b818c87bf 0x51a079c0f30231 0x3e41a1411981ea) (w 0x6360208758828f 0x1bd21a1c6fb0e49 0x84421546f58086 0x10ae082844a8423))) (q (q (w 0x12216c42d0009 0x111c0814005885e 0x40e2248102885f 0x10fa10fc467043d) (w 0x118c222443f88c6 0x111e26c844e888b 0x10b2224c4db08a5 0x136c081442d89b6)) (q (w 0x87e26d821e8207 0x11a2002c4cd0009 0x115c22a444b8922 0x3ee07d8018889f) (w 0x62083c1070031 0x3c400c41018202 0x3f607e801881e3 0x6207fc0ff0031))))))) (q (q (q (q (q (q (w 0x159400c4105820a 0x11562b9801888a7 0x6222bc5330031 0x15fc00c44638aee) (w 0x11a62be801888cf 0x62248c50f0031 0x15ec00c44cd8b02 0x2e00581148033)) (q (w 0x452008c0110229 0x159c08a4015802a 0xd2c10a8146822b 0xd261a88348828f) (w 0x1c5a26cc21d0e29 0xd5c1f544db843a 0xd1e10e834686af 0x3c2080c21d0201))) (q (q (w 0x83422940f18ac6 0xfae2f58454841b 0x115a08ac5ed0229 0x17c423144538a7a) (w 0x115e2fb846688ab 0x1242231c5f508d1 0x17ec26644678a32 0x662f9801888d3)) (q (w 0x11ba248c2190e99 0xe0c1df44cd890e 0xe0e268816f0212 0x3fa287c3970e89) (w 0xcea28cc0110016 0x11140664533860a 0x13de1b984f68ac7 0xada2b2c03902bd)))) (q (q (q (w 0x95c12045678d62 0x15ce230840c84af 0xbca2bbc3f90b09 0xdc133457b8d96) (w 0x13422bec28104fa 0x15fe1dc83bf02de 0x4022c0c24d04fd 0xa7a2f5c0870106)) (q (w 0x6b403646fb80ba 0x38406a80d700aa 0x1b601a815e80ab 0x156206ac4cd05e5) (w 0x35e00880150016 0x1d9a38ac0090189 0x1334176437786ee 0x1de43c18408899b))) (q (q (w 0x1b4c20c84e308c2 0x1e1c1b885a307ae 0x167c19383050b3a 0x165c11783250aee) (w 0xbba271c5990b16 0xb2c15a46a38d46 0x3b42c684ef0466 0xbb412685350482)) (q (w 0x167c2c5858f052a 0x161238bc5990aee 0x11e434f871707fe 0x1d141cb841709ba) (w 0x16441548305067a 0x15dc2cf83d7062e 0x165c11783250b46 0x138e2d084e30b16))))) (q (q (q (q (w 0x138e27183fd0b09 0x138e27183f30b09 0xd74176848d0951 0x82a38bc2510466) (w 0x1b3c14047258872 0x1d6601b80070e9b 0x1e0e120876784ce 0x14d23c4c4e30671)) (q (w 0x20c2ac478b81d6 0xa9c213478d810e 0x1e4601080fa8f1f 0x162c2cb8787045d) (w 0x10ce219840a8f0f 0x1e4e1eb831303f6 0x10e43cac1f50415 0x168c26b84270f2f))) (q (q (w 0x73c1b88793081a 0x14442c283fd0b32 0xaac27787870f16 0x16743c482c505b6) (w 0x138c2c58597045e 0x135e2bb859f0b42 0x73c07587930a21 0x1de427782cb0a6a)) (q (w 0x1e6e38e847e8f33 0x8cc1a082b5070a 0x1d323cec29504a2 0x90413380070086) (w 0xff42cc879d0b1a 0x14d41cb839d0b36 0x16143cc85a30846 0xbac2bb859f09c6)))) (q (q (q (w 0xb3c2c782ab058a 0x162c2cb822f0f12 0xb3e2d084d70f0e 0x1e24151878505f9) (w 0x138c2c58597045e 0x1562167c2cf0b22 0xbe617c84d50046 0x84226bc08701c9)) (q (w 0xf5c2d144e380ea 0xb3c16c87888aef 0xb3e2c58597045e 0xd723a6c3e30845) (w 0x6bc21447878466 0x1e660d783e88f13 0xbb23cfc1df0911 0x1e6421447718ee2))) (q (q (w 0x9c41c747998846 0x35e2cb80d68f43 0xcbe1978331045d 0x1e64198c2a90bd1) (w 0x105e1cc84168bd3 0xee23d1c3fb0e89 0x9cc13247a5848e 0x1ea626f84188f4f)) (q (w 0xbfa20bc3d7082d 0xfa23d5c0c104c2 0x80c0af41a5834a 0x1dfc19a47ad83e6) (w 0x1ebe126827a8eff 0x68c0cd47b185fe 0x1ed60f981f10f67 0x7c23dbc2490d25)))))) (q (q (q (q (q (w 0xa823dcc1590162 0xad23ddc2ff00c2 0xde42bf47bd8466 0xe943cc47bf844a) (w 0x1f0e13282fe8f83 0x1d7c150800f00c2 0x1f1610180d68ebf 0xbea218c4310995)) (q (w 0x7fc21344cb8f76 0x17c0cd47bb87ca 0x4620cdc1ed03e2 0xefa08cc42f088e) (w 0x8a41674447827a 0x1a8417847c7844e 0xa543de46a1866a 0x1f2e04f80e08f93))) (q (q (w 0x12d23e6c3970849 0x2f40f847cf8932 0x51e23281468fa3 0x1f12232c3a70849) (w 0x91412047c5834e 0x9cc21147d384fa 0xc843a6822e8fab 0x8bc1d187988e9b)) (q (w 0xbfc03082f88747 0xad217cc25b0d02 0x19ec19a468188f2 0x97e12f827e8cf7) (w 0x1f5e14d80bf0605 0x15fa3ecc2730771 0xe0a3edc22f06f6 0x1f642bf438384e6)))) (q (q (q (w 0xe0e1c187448aff 0xbf23a2c19903e5 0x120426347d9852e 0x1f0611487c08fbb) (w 0xeb2094c1370251 0x8dc14047df8452 0x1f8614a82b6846f 0x3823f1c2950569)) (q (w 0x1b2c15d47e58106 0x1aa41d147e785da 0x3dc227846a8747 0x11ae1ea875c889f) (w 0xcf419d82dd0d51 0x1fae1f084248fd3 0x1ea23f6c0630541 0x1fc07247ef862a))) (q (q (w 0x1fce1eb84328fe3 0x16aa3fac2c90b1d 0x81428947f7850e 0x1fe618383090b82) (w 0x7c23fdc28d0b75 0xa242dd47fd82a6 0x200614385b08fff 0x16fa401c2870d35)) (q (w 0x5540f94805839e 0x20260ac81f2900f 0x21427882c90b59 0x2f4181480b80f2) (w 0x16941478537101b 0x14da407c479056a 0x7ca408c5a50d7e 0x2a409c1f10346))))) (q (q (q (q (w 0x7c40f987210346 0x20560bf8183026e 0x16d400a80110d65 0x840bb8128902f) (w 0x5de184876e8253 0x5f240cc00b102d 0x2bc180436786ce 0xc1c18a85af0a26)) (q (w 0xc060aa81f0815f 0xa7a40dc0450505 0x4b40c1429f8546 0xa54366481d8e46) (w 0x18417d46cd8fc6 0x10a42e0481f85fe 0x208e07580e29043 0xa8c17e48258152))) (q (q (w 0x13414048278552 0x8cc3d7880e9053 0x1b3a3d7c46d058a 0x20a44088245004e) (w 0x14dc2c285ab0d36 0xa3c3ba82fc901f 0xb143d782b50926 0x8cc2d28537017a)) (q (w 0x1acc12687d68f5f 0x104023840104f6 0xcdc18c80e30e92 0x1ec405e85b50b52) (w 0x169405e847f08e6 0x1ec23a4c5850a6e 0x11cc2498775017a 0x16c43d7847f08f2)))) (q (q (q (w 0x8cc29b85a5058a 0x38419b82fc8eeb 0xae415a8073051e 0xb1411987750e92) (w 0xd6429b85a5017a 0xd64159880f0566 0x99406983008e93 0xb44026804101de)) (q (w 0xc0c07380e10922 0xb0415f875105fa 0x99215ec0bd057a 0xbfc1128063100e) (w 0x3b419b82e705fa 0x104023869d1002 0x39c070804d0d36 0x992168c0bd104e))) (q (q (w 0x7cc3a8830302aa 0x11c34e805b00ba 0x124605e804d0082 0xcdc17e86190541) (w 0x1244071809705ca 0x16dc1fa83ef05a2 0x209c15e85ad0e92 0x16942da85a9017a)) (q (w 0x1bea15ec5370b0a 0x7fc40b42d18546 0x1e4c1b685c1023e 0x16a41fa85bd0692) (w 0xae41ea8436823f 0xd14200823307a6 0x16ac08f84378b6e 0x92412285131052)))))))) (q (q (q (q (q (q (q (w 0xb9417381cf104a 0x169416285a90b7e 0x1cc2d685af0a6e 0x25c27882bd05a2) (w 0x16aa248c5850e42 0xe2c12682510e02 0xd0415b847f0e3a 0xfbc2de85b7052a)) (q (w 0x1614162849107da 0x16b415e85af0a6e 0x16aa248c5b900e6 0xd043ad87f90ed2) (w 0x16dc36785b1052a 0xfb41f782d90b7a 0x100216cc2270b5a 0x103237dc34507a6))) (q (q (w 0x16f41b782950ace 0x8f437d83f5023e 0x73c412851304fe 0x99c16c85bf05d2) (w 0x124411382290556 0x1c840a281550b72 0x3c02d81ef03e6 0x169416285a90012)) (q (w 0x1cc2d685af0b0a 0x25c27882bd05a2 0x1b8216cc53701c6 0xadc1b7849188f2) (w 0x16f41a4829506da 0x2a2b3c5a907ea 0x7bc2dd8193030e 0x82c20681f506e2)))) (q (q (q (w 0x120c23c8439099e 0x1b862c285a50b6a 0xd043e4879b0715 0xfb41f785bd0b6e) (w 0xae23a4c251058a 0x16dc20082330dc2 0x1d242df81cf0ace 0x5542dc88290b56)) (q (w 0x20540c081450292 0xb640468025004e 0x16d4071809709e2 0x14dc2c285a5058a) (w 0x1cc2d682bd0b5e 0x73c2b38436811b 0x20a42d587490b7e 0x5140f481550b72))) (q (q (w 0x9401384f10306 0x2e402c86b300fa 0x169416285a9011a 0x16b42d785370b0a) (w 0x23615e82d100e6 0xaac1ab833b05c9 0x16fc0e785670df6 0x5e40aa85b90e92)) (q (w 0x13c40f781f3028a 0x37c11e855d00b6 0x10402380dd0d3a 0xb44046804d0d36) (w 0x169416285a900e6 0xaf42d785370b0a 0xeec2dd408d8b5a 0x7ba04bc39706de))))) (q (q (q (q (w 0x1a3405a84770f2e 0x16a4023869d04f6 0xaf42d782510a6e 0x73c2c285a502a6) (w 0x133c236827a85a3 0xa7c37d83d50816 0xb4407380b503d2 0xb142d484f1039e)) (q (w 0x1694128808d0a6e 0x5143a484010b7e 0x8cc15e85af0b72 0x2002168c5ad0b6e) (w 0x11c2ae42d981da 0x14dc16882d901ca 0x16142d28153011a 0x144c184876c85a3))) (q (q (w 0x157435e80e90b62 0x16c2172c0470d3a 0x2a4076851302ee 0xb9407380e5013e) (w 0xe24394840a85cb 0x1e4c38e84610b82 0xbcc289848b0912 0xb1404f80a903ce)) (q (w 0xaf42d785370b4a 0x109c2e04437828a 0x144c0f187930abb 0xaac15180eb00ca) (w 0xb9c17482a9055a 0x5e411e836d0492 0x39c07080470d3a 0xb9427881cf086e)))) (q (q (q (w 0xfd42de8349052a 0x54c3a485bf05a2 0x169416285a9028a 0x2342d685370b0a) (w 0xaf42d785ab04a2 0x4fc1b342a38b72 0x17041018015023e 0x16fc20081cf0f26)) (q (w 0x1f2208fc5bd0b6a 0x1fca156c23309a6 0x34c2e085b1015e 0x73c289820501d6) (w 0x16dc1f785bf023e 0xa5417284f1055a 0x16f4031819103ea 0x1d1407081f303e2))) (q (q (w 0x1a74134823d016a 0x16941628041008e 0x2342d685370b0a 0xaf42d785ab04a2) (w 0x1f22057c2a30b72 0xad208fc2950af6 0x7b211ec2f30d96 0x1c7c00581ff0326)) (q (w 0x16d418283130b82 0xdcc21883de85a3 0x102c0fd81f703f2 0x129c230820b06c2) (w 0x123c24584890872 0x8f414882d105e2 0x16f41f685bf039e 0x8cc16c84f1023e)))))) (q (q (q (q (q (w 0x144c35981270b6e 0x2a405a8117026e 0x5fc0c1809f0172 0xa8c05780e701ca) (w 0x16cc2ad85ab04a2 0x14dc2c285a5058a 0x2342d682bd0b5e 0x1a2c17140af8b72)) (q (w 0xfb41e982ab05ce 0xc14189855c8523 0x16f420086cd0822 0x60c0f481e70522) (w 0x91411d8029068a 0x144c14f86b30462 0x2e405480b51052 0x2bc02680e7013e))) (q (q (w 0x16142d282c50b52 0x16b415e85af0a6e 0xa441440af811a 0x2e405a86b3048b) (w 0x55402680e70306 0x1c0c3c0811e8523 0x60c04f81270b6e 0x5542da8047102a)) (q (w 0x2d4359429f8782 0x1e0415642a38172 0xf0416285b70e06 0xe4413982628557) (w 0x1af42d842d9872a 0x73c2dd84f1051a 0x10e440b820b030e 0xf240be84c902da)))) (q (q (q (w 0x16fc16c833f06d2 0x6440fa82ab07de 0x7c4020869d0316 0xa7c15180e703e6) (w 0xb1414a82910b56 0x16b415e85af0a6e 0x16140578155011a 0x9341c9429f8b4a)) (q (w 0x1ae420d82f1072e 0x12a425185c1091a 0x2c1b182d103fe 0x60c3908117026e) (w 0xa8c28980470e22 0x7cc0fa809f0152 0x16d419f83cf03da 0xaae1fa85b702aa))) (q (q (w 0xb64020803b01cd 0x8cc15582d1872a 0x16dc0aa85af0b56 0x9140c142ab87ea) (w 0xfd4155804d103a 0x2bc0aa829f0b7a 0x16142d285ad011a 0xb42046c2bd0a6e)) (q (w 0x1e8a057c1550522 0xe5c2d885bb05a6 0xd7c1c2833506e2 0x1a7c253871d0926) (w 0xb142da82f10916 0x1bcc1a083f10b7e 0xa461fd85b70566 0x1c7c3a387c10311))))) (q (q (q (q (w 0xc4c18485c10b62 0x16ac1288291060a 0x4dc08b88290a26 0x5fc0c1809f0152) (w 0xfc42d785a901ce 0xb0405785b9057e 0x4de1fb85b5068e 0xdc4105867506bd)) (q (w 0xefc27885bb039e 0xd041f885bf05aa 0x16d41a380af0b72 0xb042db82b30de6) (w 0x45c15181f103ea 0x11c096813b0252 0x16142d282bd026e 0x4a604683fb0a6e))) (q (q (w 0x11642f484ad0e61 0x73c0b6820b040e 0x3ac09484f102fa 0xa1c2d882d5066e) (w 0x7cc0f8819103ea 0x1a7412882a301c2 0x16bc09b869b008e 0x16e41a083f10b7e)) (q (w 0x16d41a382c1015e 0x161429b82bd07ee 0x16dc15986f30b4a 0x15ca094c08d07f6) (w 0xe2c2dd84b106e2 0x9dc12885c1074a 0xfc2d582690f26 0xcdc07588290a26)))) (q (q (q (w 0xd0415f85af058a 0xd1c16080af0b72 0xacc3798537057a 0x54c0a283fb0b6e) (w 0x16942c281290292 0x73c2da85a90e8e 0xfc42df82d509e2 0x2d434e403f811a)) (q (w 0x4de07280e1008e 0xc241c584b305e1 0x2a42d5851304a2 0x200c0738829013e) (w 0x51409b803f0b62 0x2bc2dc83410252 0xb0415f86f30b6e 0x23415983fb068e))) (q (q (w 0x161429b82bd0b5e 0x206201fc5b50b4a 0x6640f7408d8b6a 0xa04138874a815f) (w 0xdac096412984fe 0x7c402f81ec826f 0x1efc1bb82e68333 0xcf419d87ff0552)) (q (w 0x9ec2d682330b6e 0x1a74128808500f2 0x16e42da801f0d36 0xf2c15383e884d3) (w 0xa4619082fc84ef 0xa7e02d801f01fd 0x1d0a153c1850779 0x68c10342ab810a))))))) (q (q (q (q (q (q (w 0x6fc0f942bd82da 0x16c07f42bf8306 0xb460a987b48583 0xb4e07e80fb0305) (w 0xb5610b82190eb5 0xec2171c23106c5 0xef42eb42e582e2 0x2dc02e80e685d3)) (q (w 0x21c041869886c3 0xdae3d681ee86cf 0x126c15082a505fd 0xc7c3c7829086ef) (w 0x10ca113c735044e 0x1912148c3d7059a 0xea4214431f8092 0xf2e1a083868727))) (q (q (w 0x18d2123c2470d9d 0x29c07143df87e6 0x28403480ca8823 0x2861bd83b880d3) (w 0x106e1c882730729 0x7c2218c0a901c1 0xb9620d839105ca 0x115a21bc3f30bb5)) (q (w 0x126e32880110016 0x1744008800b0ac1 0x3f407d817c8953 0x157608a80110016) (w 0x159e03e804701c9 0x15ce14483bd0b75 0xba62e3828905d1 0x114a2bdc2c70edd)))) (q (q (q (w 0x5f401080330332 0x16ce0a481f102fe 0x5fc0be80330f21 0x1a2e14a876e8c8b) (w 0x1752346c2870b8d 0x5425446cb84a2 0xc1418988208dc3 0x1cc60cc86448e53)) (q (w 0x7c22aec0150ab9 0x15740a487318e62 0x14fa2aec53d0a92 0x60c02587438512) (w 0x2c00884528e8f 0x1d262a480150a92 0xfa23a3c1230e8d 0xabe2148425055e))) (q (q (w 0x153c29e87470855 0x14e40b3816d030a 0xe640a347478e92 0xed437583dd0516) (w 0x118421a835f0812 0x116422e845f0942 0x10542ae81f50416 0xdc408b85470a76)) (q (w 0x5240be81250a96 0x10aa0a3c5530e92 0x51c2aa428b8406 0xef40b8855c828f) (w 0x48c14581470a9e 0x14f40e4874702fa 0x51e29c87490292 0x14d2145c6ef0811))))) (q (q (q (q (w 0x7540ec81d1028e 0x61432241478a6e 0x52c02380fc87bb 0x52e0c2817d0302) (w 0xb62215c67b0815 0x69c0f6443589b6 0x4f409c817c88bb 0x14f60db81ec88bf)) (q (w 0x122a2aec2950af5 0x134132457b8cfe 0xfa233dc3030ea2 0x1a342e6467f8e66) (w 0x39c076804d0ddf 0x1cce2c3814701c2 0x5360c1814d0df1 0x1932399c1950e65))) (q (q (w 0x18e41dd8747851a 0x5d400a835306aa 0x13437781f30292 0x5a40f946ef81ce) (w 0x1bbc2c380d709ce 0x51c39980e101da 0x1842377c1d503a2 0xa243344733850e)) (q (w 0x1a0611986808e97 0x17323adc3a7054d 0x11c0734775850e 0x52439081f08f03) (w 0x3b414385708f1f 0x10439c856901c2 0x1bbc0a380e7008e 0x1e8e07687728f23)))) (q (q (q (w 0x51c39c858d01c2 0x51c07387910dde 0x51c40180e68ddf 0x1dec2d847918dde) (w 0x1bbe0a386ef0f22 0x1e404a869d01c5 0x51c377807f00fa 0x11760d0845c812b)) (q (w 0x1bec35a828f0edd 0x4f404681ab03b6 0xa411d82390302 0x52414385ab0502) (w 0x16a404f815503d2 0x3b42d88309008e 0x144c15185850ace 0x169405e85af0152))) (q (q (w 0x16920edc095028e 0x5ea35ac1db08ba 0x1fea377c13d0272 0x1ad4377808d07ba) (w 0x159c07685b103b6 0x16a415180b5008e 0x2540a385850b4a 0xf7633f83e683b7)) (q (w 0x14ba1f3c2870e15 0x60a297c3070612 0x1ad60ed867f8246 0x1a32377c0b90d19) (w 0xa1c2b4470b816a 0x15c2377c6ef0e16 0x1c2e2e680b9016a 0x1a1a3bdc0ed01c9)))))) (q (q (q (q (q (w 0xb543774791816a 0x1e4434380b905a6 0x5fc0c2877b0e16 0x76c03f80950d6a) (w 0x44421a46b5828e 0x35606a827a8e17 0x17642e98233052a 0xffc1fc83fd0b92)) (q (w 0x172c38585d504a2 0x27c05a80b70b8e 0x1ad40ed804d0082 0x118a385c147012a) (w 0x80c21283a70512 0x17dc16287930bfa 0x1bc1f484670132 0x88c36180a907f2))) (q (q (w 0x41423485610ad2 0x10406d804d0e16 0x2540e486b5008e 0x76c03f81d903a2) (w 0xea42124105828e 0x1d943c985a30f8a 0x1bc1f48099058a 0x162c08881c90f8e)) (q (w 0x1dcc2cf85110b42 0x36c024858d07f2 0x1fc0ea81d10753 0x1e142c881db03b2) (w 0x2a405a80b90ab2 0x41404a81470b0e 0x1ad61fc859e8bfb 0x16441ff858f052a)))) (q (q (q (w 0x1c2e04a81db0f0a 0x1dbc3b2c3ff0975 0x1dec2c983090e16 0x164405485110bfa) (w 0x27c08287850b0e 0x76c03f81d9012a 0x174400a4105828e 0xc242ae45fd816a)) (q (w 0x149431c862b0ca2 0x2c1fc877b0ca6 0x149606b807f008e 0x94422c869f05e5) (w 0x15a416c80190416 0x60c14a81f5009a 0x1b0c1fc845703da 0x149407f810101f6))) (q (q (w 0x2f405483ff0ad6 0x35c2fe84a90172 0x27c0e48105022a 0x7540ec81d1012a) (w 0x1492082c14703b6 0x3f425480bd0152 0x27c08a85fd0ad6 0x12ec3b744a98072)) (q (w 0x1dec38585930612 0x2f42c8807f013e 0x12a40a480a90a22 0x7440ec81d5020a) (w 0xea40a3809503b6 0x2f405481490b22 0x75408284a900fe 0x2540ed81d103b2))))) (q (q (q (q (w 0x1a221d4c009028e 0x48c023814b0ef6 0x2400683a90b0e 0x7640ea84a900fe) (w 0x51c04a81db03a2 0x6ec0a6414b820a 0x7640ea84a90b0e 0x41401c81db03a2)) (q (w 0xba20a6c095028e 0x59c2c3814d009a 0x7640ea84a902d6 0x51c04a81db03a2) (w 0x5242ac414d820a 0x12a40a5814d016a 0x7540ec81d1028e 0x254082803903b6))) (q (q (w 0x1dd204ac1db07fe 0xa1c360410581d6 0x17341848514828f 0x5361ce83ba8297) (w 0xe2a0e8c3ff0b49 0x1d4413241d58f9e 0x2243c041d98606 0xa6433d82aa83b7)) (q (w 0x2f439a81db01fa 0x7720edc15502a6 0xa6604a83ff07e2 0x1a72155c3ff0545) (w 0x14407342e9808e 0x12a6266827a8753 0x183a266c2870c01 0xc5431b4525850e)))) (q (q (q (w 0x1832297c52f0a3e 0x19a22fec2870e6e 0xd40f8467b851a 0x7ba344c0b901c6) (w 0x1f8214fc0e3053e 0x1a2414f447d88fa 0x1a2613a83ac853f 0x1dec2d887050fed)) (q (w 0x13c42c2804700fa 0x200c2d847058a6e 0x38a34ec69d0d7a 0x1c14278869d0546) (w 0x2d4071469d8a6e 0x161417480e28e0b 0xb660aa82d88e17 0x16ac143833d0b61))) (q (q (w 0x3940138281007e 0x1c2c2c282e90546 0x1c2e1fa86fa85d3 0x50a382c70505d1) (w 0xcf416e824903ba 0xcec193832b045e 0x234400810d011e 0x8040fe817502f2)) (q (w 0x5c34e81ef03e6 0x1c1434d82e9016a 0x1c640ec42dd8b0a 0x9240a14327801e) (w 0xcec19e81dd0d52 0x43414385b10fd2 0x7fc0ba8179011a 0x23c0f781f30406))))))))) (q (q (q (q (q (q (q (q (w 0xba405a80170d3a 0x23e2c287050d36 0xcfc1e183d30b79 0x1ae4176838b0832) (w 0x9a20eec487095e 0xa1c2d881dd08de 0x6bc02e82510626 0xc9c10380e10b5e)) (q (w 0x5140aa81490b72 0x2d40f781f303ea 0x1c1434d804d05d2 0x170416e85130b0a) (w 0x16c070408f811e 0x16e17480b5011e 0xd12047c52f0a41 0x6641e9815507ea))) (q (q (w 0x18600b80af00c2 0x2be2128689084d 0x16c29b41af8356 0x7c012818080b7) (w 0x61c0c2874883bb 0x5c40b785b28493 0xb762a484da84d3 0xba61ce87890e25)) (q (w 0xc9e1f281ff0849 0x14fa195c3f30a6d 0x1840af433b8f3a 0x7b40f780390186) (w 0x1b542a540618326 0x12b41c383fd07f2 0xc1416583350926 0xcec2a541938a9a)))) (q (q (q (w 0x1b3411883fd0afa 0xcb42a180610aa2 0x27c0c985450eba 0x63c0f681ef028a) (w 0xe741d2854d0a6e 0x109c2128305072e 0x1504165853903fe 0x186275832b0aa6)) (q (w 0x14da0c9c25105e1 0xbf2030c06107fe 0xa242a7432d8166 0xd16228842e8677) (w 0x164a217c2950fcd 0x25404d44518976 0x176c16584f28137 0x1684165858e8977))) (q (q (w 0x161427783f307fe 0x16fc16584f08a43 0x13b416584688a5f 0x21c091802a8a8b) (w 0xb2c27f457d808e 0xb2432144ff858e 0x13ea27fc4ff0a12 0x13fc3118615059a)) (q (w 0x13ee1ff8698859b 0x13fe01e80370305 0x1d22284c03502f9 0x14240c045b38236) (w 0x1f843ee83c88a13 0x4ec0c04689852a 0x99c13f413b827e 0x5e40f9469d844a))))) (q (q (q (q (w 0x1c16041819501ce 0xbca36cc0410db1 0x15ee12883410af6 0x8cc2bd82d90be5) (w 0x4942fb8455052a 0xb542ef82a307f2 0xaac07d81010d32 0x2f405c86c3016a)) (q (w 0x39c07dc117013e 0x7c40a982c08203 0xf540d842ab83de 0x1e403e86b28af7) (w 0x1f610e834880f3 0x136a10ec35109b1 0xd441a3434986a2 0x136634d8536868f))) (q (q (w 0xd9a1d7c355075d 0xa409b43678116 0x1e603f8078826f 0x146226dc0831015) (w 0xaa40944519802a 0x89e11682268253 0x13da12bc22504ad 0x1aac3af42a9869a)) (q (w 0xe4401e8262869b 0x45428c4263871e 0xb4600782d089ef 0xda61b483cf0e05) (w 0x99a0d2c3cd0349 0x1b821e6c03b05ee 0xc6c40f43cf8ba2 0x5de14a81768a33)))) (q (q (q (w 0xab234dc0070e29 0xc1c2ae46ab84a2 0x42c1fe812a8abb 0x1b8605287e48257) (w 0x1b3e414869d0d9d 0xae238ac03d04fd 0x124611983710922 0x38238cc3d70fdd)) (q (w 0xf40ad473780fe 0x3ca0adc391071e 0x12411b475f889a 0x1a8618486a08ee7) (w 0x1dd6041808705a5 0x114a3c2c2950479 0x1b92022c04b008a 0x106c1d846e58096))) (q (q (w 0x21c0e343b18722 0x20c07347898246 0x18841eb86248f23 0x1ebe128838a8f5b) (w 0x60c0a286f1070d 0xd8c1ae811706de 0x8a378c4a70e3a 0xef23d8c6f904b6)) (q (w 0xcc02747b5874e 0x115c2ae86a4809f 0x15962b281ee8abb 0x163a3dfc39d0779) (w 0xa541e247cf87fe 0x14843bc84508faf 0xe9c1ee84648fbb 0x11961f985a087bb)))))) (q (q (q (q (q (w 0xe423f3c2890c19 0x63c27b47e982aa 0x19ac1eb86668ff3 0xf1c36f83b49007) (w 0x46236fc34106e2 0xf5c2df411982c6 0x1bac2a841638b7a 0x54c02b80c29017)) (q (w 0x30e0f681ef0362 0x1e1a0d8c52f0b59 0x14be2a0854b0daa 0x85e3e9821704f9) (w 0x202a3c3c17504fd 0x7aa3e9c3f907e6 0x114a0fec1fd031e 0xb741c8480b8246))) (q (q (w 0x9a629c815504d2 0x114a16ec2490a69 0x7c02c880f8066 0x14d40c3833a9023) (w 0x1a0c0cc8044902b 0xfa240bc53902aa 0x8a413a842707e6 0x205429f8817075a)) (q (w 0x46c1fc81090216 0x205629a81870a6e 0xeac0aa83490761 0x14dc0848539102a) (w 0xed21d5c535030e 0xdc41c384ad0972 0x154c2a683990daa 0x153a1d8c55507e6)))) (q (q (q (w 0x1034375837100c2 0x154c04a81c90816 0xa4c22740618356 0x1bac1e283c700a6) (w 0xe1c1cb826d084a 0x133c25684bf0716 0x6740d581a700c2 0x5142a3853b0e92)) (q (w 0x1b542a8854d0292 0x14e40aa83fd0a96 0x154c16583f90a6a 0x150404a84eb07e6) (w 0x14fa029c53707fe 0x19f4297823104fa 0xe5c1dd854f06e2 0x12b41c58387049a))) (q (q (w 0x1b1436a854d0942 0x1032030c54b0a72 0x14d403084cf0e7a 0x6ec0e48141027a) (w 0xb2c1fc83fd0a96 0x25427583ff0a82 0x14e0a280530aa6 0x14d2030c10f035d)) (q (w 0x14c22e81e108be 0x25429c853707e6 0x6be16587e080a7 0xfa20ddc2030e91) (w 0x9b605782af0fbe 0x36006801308a5 0xcec13ec24902f9 0x7f605881fc8527))))) (q (q (q (q (w 0xcee0c180450e85 0xed618986a30dfd 0xed42aa81ff0375 0x150408d8551052a) (w 0x71c286854307f2 0x16405680bf07fe 0x6640f981f5013e 0x654195855300a6)) (q (w 0xed20ccc5390a6e 0x66429a41bb852a 0xed640585348333 0x2c629b85390162) (w 0x6ec2a180c10769 0x7d419585530aaa 0x15041fc8551013e 0x2c4286853707fe))) (q (q (w 0x2c60cc853903e6 0x14d40ff82030b65 0x2c629b85390162 0x60c022801f009d) (w 0x7c407404f8a6a 0x2c402781c6876b 0x7cc0cc853700a6 0xcec2a7404f8a72)) (q (w 0x80c3fc811b04fa 0x14dc0c781990a92 0xa4a058c539009e 0x14e429b804f031e) (w 0x1160cc80450a7e 0x152c2a683990dbd 0x153c02286d10d06 0x63c0c5855304fa)))) (q (q (q (w 0x154405886eb0aaa 0x14e429b804f032e 0xa9c2a740458656 0x1314253835f06e2) (w 0x9a40b886d5078e 0x46c09287f90a96 0x2c43758045022e 0x62c19585530a92)) (q (w 0x14dc02781970aa2 0xff429b40458a72 0x1160228534809f 0x3429c82490e61) (w 0x2c60cc8535008a 0x11429b86db0a71 0xdc42a780b18162 0x7b20cbc32b0aa6))) (q (q (w 0xaba124c539008a 0x19120b7c26d02de 0x9a43fc83910756 0x66400685370a92) (w 0x14d4022853903e2 0x74081875e84d3 0x1b7c1af849f0736 0x13140e581cd094e)) (q (w 0x153436a83c70516 0x153c124818b04d2 0xd6438181970162 0xcac2a985470a62) (w 0x14dc02286850aa2 0xff42a5401d8a72 0x7629b801d0163 0x1912081c2950e2d))))))) (q (q (q (q (q (q (w 0x13c381826902de 0x66400683b30a6a 0x1bac0f6818f03e2 0xcac3428551003a) (w 0x7629c8537008a 0x153c16e86450a69 0x7b40f8818f003a 0x14e40cc800d008a)) (q (w 0xc0c2a1400d8a6e 0x9b41d8401d849a 0x5540a481450a9e 0x152c1f9800d0a72) (w 0x50a022c53707fa 0x1fe40e0804505ba 0x14dc0298549031e 0x13e29c800d0292))) (q (q (w 0x6040a1c811038d 0x14c3a482dd0236 0x14e400681490a6e 0x14c0bc8142832f) (w 0x14fa0a1c00d0a6e 0xe2c119824d0506 0x51423c84ad0572 0x19c2bd4199801a)) (q (w 0x10f426780930816 0x13ac0e782cb0332 0x71c03980270102 0x153429b80530246) (w 0x3429c853502aa 0x71c0b983be80cf 0x65c033845300b2 0x340a9853700a6)))) (q (q (q (w 0x14d429c81ef0286 0x13043eb8542832f 0xd7c22984a3017e 0x54c29b81170246) (w 0x6020e0c539001a 0x2bc1ea81c10312 0x1141d883710216 0x7bc0a181970a9e)) (q (w 0x15440a48145009e 0xffc2a083f30aa6 0x14dc1fe854b0daa 0x3429c853502aa) (w 0x30c1ea81c0809f 0x16405680bf038e 0x4ec3a4806708a6 0x14dc02981ef0286))) (q (q (w 0x3429a81530292 0xdbc2a9854b0a72 0x12bc287838680cf 0x12c29f852f0946) (w 0x114229813b06fe 0x19c0c781950ff2 0x150436a804f06de 0xff41f983ff0a96)) (q (w 0x5240a285370a92 0x14d40aa854d02a6 0x1162a8800d0a72 0xb2c0cc84590415) (w 0x154c27586d5039e 0x7c01380810a96 0x15041fe83f300e6 0x14c09183ff038e))))) (q (q (q (q (w 0x14d40aa854d0a6e 0x3402281e303ea 0x8c40cc404f8a72 0x153c105867d08b2) (w 0x5542a681ff05ba 0x7d400685390a6a 0xfcc2a982cb039e 0x6bc2a140678a6e)) (q (w 0xc14267871b08f2 0x15543e984330816 0x73c16580670103 0x17403d818109d6) (w 0x7d42a88073038a 0x54c0278453008a 0x14e429a81550daa 0x14dc1f98553001a))) (q (q (w 0xec4371854e80cf 0x46c0b9874903fe 0x14e40aa8149028a 0x14dc1f98359001a) (w 0xb2c0408538815b 0x20629b83f30aa6 0x12b40d7801d0715 0x76006814508f2)) (q (w 0x7426787570819 0xb2c04081ff0e92 0x19c2758175039e 0x71c039805d00f6) (w 0x14c1f98553015a 0x15442a681490a6e 0x1140f381e303ea 0x1b540a9804f08a6)))) (q (q (q (w 0x3429c853502aa 0x14dc1ff85410162 0x1bfa006c53707f2 0x7ba00ec3350d2e) (w 0x21c276404583fe 0x2c07e404f8106 0xd040814053802a 0xd4c1aa83b880cf)) (q (w 0x1722040c01100f7 0x17642e985cb0d56 0x94431340ad8baa 0xc242b740af8c06) (w 0x1152058c4670ae2 0x191c00880150016 0x40e00a849a8187 0x38209dc10f0e9d))) (q (q (w 0x9841ca4143853e 0x6661a280f6832f 0x1aea0e0c1790201 0xefa0e5c073013e) (w 0xc1406641cd86f2 0x9a61bd83be8493 0x1092136c321084d 0xf2213ec1ab034e)) (q (w 0x17a419c42838682 0x7cc0b482068517 0xc1c20c429383de 0xabe0b88206853f) (w 0x13c2025c04b0305 0x4402942dd900a 0x15940f64053822a 0x40e3288102822b)))))) (q (q (q (q (q (w 0xcee01e838d0f4d 0x16621a2c2b308a1 0x16442c6859f0f92 0x19ac183863086e3) (w 0x443fc804486f3 0x1422080a286ff 0x2c00a8462800b 0x5b43da40a38022)) (q (w 0xf540fa8424871b 0xeae0b380528737 0x2c2b743b1827e 0x28a1ddc0150022) (w 0x18ac1dd40a38c9a 0xde614683788777 0x10621e3c2c90a01 0x10ce31286230f5a))) (q (q (w 0x1fb20adc39d02b5 0xc8c19681ef044e 0xfcc31140b38166 0x52c2e5422787fe) (w 0xd9c23e856e8297 0xc8e041807308ae 0xed21e6c2710799 0x1fc02740df81be)) (q (w 0x1860d38060809f 0xf72110c22104ad 0x3d408c4257821e 0xed605a87048233) (w 0x37a059c2050165 0x1c6435240df80b2 0xf7622b846708d2 0x10aa21ec03706ed)))) (q (q (q (w 0x20c07e44418bfa 0x8a43e1444f810e 0xa960ec82a1054a 0x10f422780ff03e5) (w 0x38c07087e5003e 0x115a22ec0bd0e6a 0x1b0c05886990d16 0x126e05c809f0666)) (q (w 0xab220bc6b9082d 0x2be3018627015e 0xf1224fc00f0879 0x11840ef840706b6) (w 0xa5417786cd0912 0x101e1a0868886b7 0x171a0f5c18b03d5 0x12ec2e440ad815a))) (q (q (w 0x172c18985148947 0x68c09581c68973 0x1f84119862c8257 0xb2c28141a38572) (w 0xc1c23e44bb8c3a 0x131608d86c4897f 0x200a275c19501fd 0xde61bc842b051a)) (q (w 0x14362e482c70b99 0x143e30d82cb0a01 0x14a286c50d0bb5 0x46c284452f8292) (w 0x13b60e784ec8a13 0x7ca298c3330ef9 0x14ee07385398386 0x13b40a980410172))))) (q (q (q (q (w 0x14c419982cd06f2 0xddc12e83e686f3 0xde405e828d08c6 0x142c37f850686f3) (w 0x126a276c1cf0412 0xde4006449b8152 0x20c1da81c686f3 0x1aec1f343b5832a)) (q (w 0x341bc8083016a 0xffc1fc86870a62 0xed4364846286f3 0x254006807f07cf) (w 0xde4298828d0a17 0xc1c26f829e86f3 0xde61bc8686853f 0x137e0f8820306fd))) (q (q (w 0x3ba298c30908f9 0x10415580e3040a 0x1cbc0f7453f8172 0x1b2434c4541816a) (w 0xb3404a807f076a 0x150e1ff8333058e 0x20c23180130a7d 0x118c0ca85408a7f)) (q (w 0x34285853f0d92 0xccc14685d70b3a 0x53c1bf428d86f2 0x65407e437989be) (w 0x119a1bfc1f103de 0x172226fc0b50152 0x65a285c2c707fe 0x6540f9415782ae)))) (q (q (q (w 0x3f40f9419782aa 0x8141bf453f81fe 0xa36146867a8a83 0x149604186bb0a49) (w 0x1aea2a3c0410d1d 0x2e423445498106 0x1fc077454b816a 0x38c2a8c0e70a9b)) (q (w 0xdc22aac3330086 0x11442c783350d6e 0x1952228c5550666 0x14422a6c6c90a9a) (w 0xfe422885910612 0x7aa228c3330a9a 0xd0423e868909c2 0x16642cf859b0b1e))) (q (q (w 0xf40748073059a 0x10c13f841101ce 0x3a439b41eb8666 0x39c01e82be8823) (w 0x10c13f81eb057f 0x202021c3f908a2 0x1b640fe8723030a 0x10c33c81530082)) (q (w 0x14ea021c28d08a2 0x10c040c1590e12 0xeea021c3f90e06 0x1b6439181fd030a) (w 0x10c2c881530082 0xffc006828d08a2 0x7ae01e86768087 0x1db2095c6e70255)))))))) (q (q (q (q (q (q (q (w 0x167c2c784e1052a 0x81c1ce838f049a 0x138414885a283fb 0x104427781cf0b3e) (w 0x57c09581fd0a82 0xdfc0f981f502d2 0x65404183ff0eca 0xa3429a8559002e)) (q (w 0xa5414141fd8e06 0x7f602181fc8507 0x1a9423381fb07b9 0x3840778095076a) (w 0xccc047800d0646 0x1ae427684408523 0xcd419184950d76 0x15243994441801a))) (q (q (w 0x104422083070d4a 0x342a1800d0522 0x1a643e485688523 0x2541da845508ae) (w 0x1aec070847901de 0xccc19a83230926 0x1f9404a80ee8647 0xccc19180b1076a)) (q (w 0x11543e6879c8163 0x17dc2ef81ef034a 0x5c2f182d50be6 0x2c42a082050446) (w 0x7f40218291001a 0x2c62a1800c802f 0x5e1ff81fd002e 0x7cc1ca821901fd)))) (q (q (q (w 0x5c0d2c19702aa 0xfe4021870303fa 0x16442a484cc802f 0x5c021856f001a) (w 0xe5c08c83ca802f 0x1c4c1dc820b0baa 0xf541ed836f06e6 0x133c2ee840b081a)) (q (w 0xc1c0e784390e3a 0x120c23f8479060a 0x1fc15b877f09e6 0x1434073829500e6) (w 0x342a380410b92 0x161c2e785d30bb2 0x60a017c02f0666 0xbc146404383d6))) (q (q (w 0x1422017c3f9002e 0x5c2c34119830e 0x1c3c0b4825683fb 0x824215422382b6) (w 0xf5c183829f0413 0x2b212bc5d90bba 0xb1c2b0800d0a92 0x5c01781fd0b92)) (q (w 0x152415685c6815b 0xe741c7800d049a 0x95c2e985610bb2 0x172405682c70e06) (w 0xa3400b802f03fa 0x2b60c383bc805f 0xe7417486ad002a 0xfe41ff802e83fb))))) (q (q (q (q (w 0x61c08d817c805f 0x5c01785ca8523 0x1c3c0b4815a802f 0xf40078376805f) (w 0x56e39a87d106fe 0xd8214fc7fd06fd 0xdda156c25b00a2 0xade0cb81a504c2)) (q (w 0xf14191c1cf0dd9 0xcb4208828f09de 0x1fbc3d48511060a 0x168c2cc834107ae) (w 0xcb6006859f0b36 0x3c1bb8037057d 0xafe06e8774806f 0x994112822b0705))) (q (q (w 0xdc15f86bb05fe 0xed2112c73508ba 0x34c1ee80ef012a 0x7d41968037044a) (w 0xccc006845d02b6 0x1562112c017051a 0x1eac17e82ff055a 0xf5c0fa87a9060a)) (q (w 0x14d42cf85a302b6 0x5c3818225056e 0x2c43b2822587fe 0x10f42a840b1844a) (w 0x1afa112c333001e 0x564227825b00a2 0x1461ce870f071e 0x89629a822508b9)))) (q (q (q (w 0xab61b581950ab1 0x1a3a059c0b30449 0x14415680b3028e 0xa3439a87030a6a) (w 0x14fa028c0b1002e 0x11740778095076a 0x81439a800d006e 0x1cd414f83ff0666)) (q (w 0x14600b80b100a2 0x761eb82090039 0x10441e2832309e5 0xc5417e8515051e) (w 0xf5c1a0801d060a 0x17642ee85d5001a 0x96c34640b18ba6 0x177400e830505fe))) (q (q (w 0x5c02880b10bb2 0x161a00ec0510a16 0xe6c10540b180a2 0x127421c81cf0ea6) (w 0x992059c49708c2 0x1fc0a3c6c70d76 0xe141cb80b309e6 0x12b412685d50682)) (q (w 0x5d407340b38926 0x1c3c13083bd089e 0xc1419a80b3073a 0x1cd417e87510606) (w 0x13fc2b040b3858e 0x1f040a3805d038a 0x1a042e3420985fe 0xbd419a87010926)))))) (q (q (q (q (q (w 0x89614785d3060a 0x82438982e904ed 0x176400680b3044a 0x172416387030ba6) (w 0xa34058801d07fe 0x5e1fc8051002e 0x5c00ec0b90019 0x15bc2ae869880a3)) (q (w 0x2ce05a800c8163 0x1441ff809f0162 0x95c2e54051802e 0x146028850b00a2) (w 0x2f405f80c108a5 0x2fe05d800c8163 0x2fc104c73b0019 0x5c02880b1017f))) (q (q (w 0xffc24d800c80a3 0x89600b80b3002e 0xb1c00b801d09f5 0x2c400b80b3044a) (w 0x1284171401d802e 0x1bbc08b84931036 0x52c0c18341066a 0x161c2e985d90baa)) (q (w 0xe4019803b0666 0xce00e8017018a 0x5c01980a70ac1 0x74285800d003a) (w 0x172c0bb85148067 0x2941ff85c90bb2 0x5c019850b013e 0x71a019c00d003a)))) (q (q (q (w 0xbc40b983bb04fa 0x124c056869f077a 0x7f41638305066a 0x3f42e4805f00b2) (w 0xa9c126821907fe 0x1c3c1118707071e 0x5c04f8033073a 0x7414680510e06)) (q (w 0xee05d82088067 0x7401980bf002d 0x762d0801787f2 0xc1c33883790bb5) (w 0xce08c865308fa 0xb3401983f90cd9 0x1b1c311807300fe 0xccc234801d0a8e))) (q (q (w 0xce00b8635051a 0xcc028c5250039 0xdc2ed4033802e 0x11a400e83f90a8e) (w 0x5c0288033002e 0x14ba019c0170aa6 0xde0c08183027a 0xdda028c15303e5)) (q (w 0x1f6202cc00f0182 0x9cc26540ad816e 0xd4c2bf40b18452 0x73c3c940b38706) (w 0x2fe12e80588177 0x167a062c1fb0e7d 0x2e4231414b8aee 0xfb40cd41fd816a))))) (q (q (q (q (w 0x2740d4806e8337 0xe74131406f8132 0x64c2b1848e8133 0x86612884848353) (w 0x60a111c15301f9 0x6540df80ff003e 0x896128827a803f 0x11cc13d42578466)) (q (w 0x98626982b884b7 0x202212dc25b0915 0x10c3ba42a78172 0x70c1534043838a) (w 0x7161a482d90d92 0x10c2153c4d30575 0x1e7c17942ad81d6 0x1ac43a942b78792))) (q (q (w 0xb8e18e8206857f 0xbfc373829f0636 0x6de0db81f285eb 0xafa0bdc2bd02f5) (w 0x4217fc1af07ae 0xc0e0a987230f1e 0xc5623d848705d9 0xf241e2819f0331)) (q (w 0x65421e80fe8333 0x2f40ad816903e6 0x1d7439586fc82b7 0x4ac149419f8636) (w 0xce218ec19506fe 0x1c40324217842e 0x48c0804065853a 0x40612884a880e3)))) (q (q (q (w 0xa7611c80db0501 0xb961c883a105c9 0x92a191c29505e5 0x1e1c0af4137826e) (w 0x7ae0b381eb04ce 0x1e0a196c37d088d 0x1d8c1df83a506f6 0xd4e36e87bf077a)) (q (w 0xcb61be832d0825 0x12d41b5c48d0325 0x57c01e805886e7 0xf4c1a4870a80b3) (w 0xde618d834c86ef 0xe0e25a847504f5 0x104c09e81a100a5 0xdec13481f103de))) (q (q (w 0x6861d386a90842 0xbba02cc05902b9 0xcaa0aec3870966 0x91c013869b0d76) (w 0xc9c01781750502 0xe34133870f00a6 0x10943ac8271065e 0x103c1db82410846)) (q (w 0x87403d837b06fa 0x1692017c3f106a6 0xa5415d424787e6 0x1c40e858484d3) (w 0x7ac26c827f04ce 0xbc34983b9074a 0xfbc1f883f306a6 0x186420e832c805f))))))) (q (q (q (q (q (w 0xcb2193c07b002a 0x8dc005822f07c6 0xb4c2ac400b80f6 0x9fc12e83270016) (w 0xfcc26c83f10442 0x2b2005c02f07de 0x169212ec22f0642 0x9741bd84130dce)) (q (w 0xfcc03d8107016e 0xfbc1f8802f0442 0xac2083c00b07ca 0xa040d680270e82) (w 0x124117832104da 0xf9408387730046 0xfc4110807b0016 0x2e1f7802f0dea))) (q (q (w 0x14da013c0a10e99 0x88401383a70016 0xfbc1f983f1005e 0xe02005c6dd00f6) (w 0x80c1c94027827e 0x28607686a6805f 0x41e0ff876b0849 0xbca09fc1cd0d51)) (q (w 0x16ac2dc829504a2 0x16920d6c5bd0b5e 0x9c43b341cd80b6 0xfb415242218482) (w 0x8be004800707e2 0x2400382790549 0x16fc38685b68483 0xcd41e181d484bb)))) (q (q (q (w 0x76c2d682c90efe 0x16f412685b1060a 0xfbc0b141d5828a 0x424348812d0b82) (w 0x1bdc0b086f903ba 0x1e427881d507aa 0xbdc0a3804d00e6 0x9c401e82650b72)) (q (w 0x59c1de87fa825b 0x16c4096815f02d6 0x1342c2403d807a 0x170420b85ba825b) (w 0xae4190857f08f6 0x16d4118823506ca 0xfd42de83050b52 0xfec2d683ef0b7e))) (q (q (w 0x1e40d882810b72 0xfec17b80e700e6 0x4b4138826507de 0x1612096c27104ca) (w 0xbdc09685a505a2 0x94160412d87ea 0x1aca0a3c683100e 0xfdc044808505a2)) (q (w 0xb441fa834282c7 0xd5c37e416782a6 0xfd41f683770d9e 0xf420c416b809a) (w 0x2c3ed85c1062e 0xc1413c85a90b6a 0x16c426d83348017 0x16ec06285c10636))))) (q (q (q (q (w 0x144c24c84dd0016 0x4a406984b5095a 0x1bf4126838b060a 0x1b3c13f83410ea2) (w 0x7d42da85b70802 0x16f40f9814501c6 0xb04359805d02d6 0x51c2dc81630556)) (q (w 0xa8c35d804d02ce 0x4b413f400b8b52 0x16c435485c0807b 0x16bc34e853105fe) (w 0x16d40698513007a 0xfbc2df80e30b52 0x1f843928482807b 0xb7401e86fd0b5e))) (q (q (w 0x16f400583ef0362 0x7d4278805d02d6 0x51c03c86b30582 0x58c0b382ab0b5a) (w 0x16a415186bb00e6 0x1f41b6400b809a 0x1b9435d403d87ea 0x13434185a480f3)) (q (w 0x91437c407d848a 0x31603e804d000e 0x16f42dd83ed0165 0xe2c1c483410732) (w 0xbc42e0848b0e3a 0x9cc12684290e52 0x79c0f5827f0442 0x16dc0258181028a)))) (q (q (w 0x144c11c823b0052 0x2a42d788290d3a 0x1f42dc80c5017a 0x16a40038079013e) (w 0x2c2d24079809a 0x324176400b80f2 0x10fc2438093035a 0xa540d7848308f6)) (w 0x16f42df81b105ba 0x16b427883f507de 0x16bc2dc85ab04a2 0xf3)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19948530528354027813552134),(5,113811668721823),(6,158),(8,1026919682631073931),(10,1026919682631073939),(11,9150620989088540336225),(12,1053922586415644778),(14,9150620989091224797281),(15,480377259277109102104450097290),(17,13893189767),(19,1117024664621465777),(22,381132868086438622484051445136945460723722),(23,1139531665762640045),(25,9150620989089882620001),(27,68915671633582329186009230),(29,986390583647101062),(30,1053969871657287846),(31,1777846),(33,62569069326012608844849294),(34,1139513522210095258),(37,932341341542989959),(39,824246153117777944),(40,842270998598467723),(41,1026919682631098536),(42,544757696257681158551681302668),(44,73148646149317538956542123),(45,12550848672),(48,1139542662825058485),(50,329429556983314167756427346892381201023123),(51,284758551638698843234070356047),(52,85837127803408787347546131),(54,1053937981860438159),(55,65289816399338940839149714),(56,56524034363536646295699598),(60,4746655841446994028193086903132182),(61,1974501),(64,71032730672954527035113611),(70,100067639132328),(71,1135030266030686301),(74,1515673),(75,819751896721760361),(76,76473450479738995181469900),(77,972865490711134356),(80,9335079445720152137881),(81,1080962878159519856),(86,990912328840241299),(87,4543799555339025543996187421114455),(88,8929291605748087439565),(93,37783396492986990253547545),(95,8929210537655454359691),(97,1035926881885814886),(106,3357676760020258701338),(107,98967724851368),(111,10403111055),(120,80273610948643),(121,161630893957126),(123,168228769128466),(125,6899870505322054639750),(126,873792345753075846),(127,873796743799586950),(128,3948017612972844769350),(129,1089970077414260850),(130,837758052048543823),(131,1139540460647653546),(138,8633923006042299809964),(140,1085468127255666827),(143,284757342233196325944452268058),(149,467997858884264306003884032134),(155,8560262138233877758119),(157,136351858401432),(159,626470506182456906985476997296),(161,7158183480144327598234),(163,581890458266250536892253716618),(165,1135040158682259573),(166,1139543212648366256),(171,1058470171944280203),(173,40213589250093881487463612610918867078),(174,267427390867293050354706759706),(175,1053937981860438154),(176,1053944578930204810),(179,56523997470041351514079371),(183,626472622208523650349258932401),(187,34760196392146838866862106),(189,623978908149531051570102501518),(198,1058442130840871051),(201,12765628834750780792858),(203,8670811988390866796691),(204,7504776309786915115847247598993426),(205,9187325328253854843050),(207,5132048860713044732412568513274002),(208,2821383229397919601120787753755838010122264730),(209,846820508149126327687409426454),(210,581900129672843494267743715462),(212,32342160285471893807669274),(216,1117010367547113561),(219,842274847426166938),(221,309521584070549423609386082330),(224,56523739197617068433391750),(226,71032435610619941236367519),(229,932341340803653655),(230,1491104),(232,1761466),(236,8634062630277010899082),(237,8080642281020750913695),(239,3449203),(254,8855279415932480438384),(260,986390583378526342),(262,80273610948675),(264,247615514018881117781284241414),(267,8486515704783194153162),(268,109412398870107956041179215),(270,2040035),(271,1769969634775760962),(273,7158178969948368552070),(274,1504261105521385542),(275,12281905238),(279,9187532511430510329991),(283,113812943519879),(286,27506309415048039130251290),(287,1035941177416278150),(288,73148646149317537614061647),(289,1035945575865442438),(291,2039994),(292,1279143794234859546),(299,12322906983029065572431),(300,581901340111435754874072531138),(301,190770569625670),(302,113648177664763679797346360),(303,129206508961931),(304,3247018813576138244118),(305,8707921672962785788108),(306,1053955576194228362),(307,1053962173263995018),(308,12618090910408099020822),(315,136355885244596),(318,139104060121269),(321,111829881547431942942285874),(325,9335169527061367496924),(326,1117024661265236065),(328,1085468127255675049),(329,9298001285247925452954),(332,1761465),(334,7933032285339330502791),(335,58639839069354977142194310),(336,1089988771796639890),(337,842273196547989638),(338,599233709255209296722970951818),(339,3210102807430582288406),(340,2454431560583041301546289728946210),(342,1013412731167154326),(343,1135037410910306460),(347,34760233285631686878838810),(350,1135011021960126620),(351,12655011433897177579545),(352,873796744135131270),(358,1117015867252736089),(359,123708749971630),(361,7158124910807975280774),(362,113812541137055),(363,1008893737302753358),(364,71032730812578761746538634),(366,136351656902713),(369,76170628665970734161887404),(370,76170997623352613229904026),(372,1139543212648267957),(378,306290521942756346386046228137009256546438),(380,1058466873409659054),(384,1058449279075868826),(385,68915671611061580860604555),(394,1544785255830536266),(398,343036863428467489912269571095365558550662),(399,127007485845639),(401,12765664862997775466522),(408,139104060383445),(413,130305953980587),(418,1117015864567865431),(419,1859799),(420,1859767),(422,599233709292125307270466224332),(429,2454458798891384087102366346305562),(432,986404327542382734),(435,824246153117778006),(436,15235178663),(437,15827788350986566361114),(440,846824135369770964982606528599),(441,13392818133256905547802),(442,891425031574052344718624047174),(444,5132048863433349210006662137102540),(447,58639839069354975732777094),(449,199566662647878),(465,5132063721132041249219137427275970),(468,62266099893248066636038278),(469,1026919682966642856),(470,1080994218401956012),(471,1135037413930541228),(472,1049464069583937707),(474,6899911046515867771027),(483,8486186877131357364311),(486,128657693171867),(487,102266662387880),(495,119859049332826),(499,4868241350068433632791428345151600),(500,1117027414004367540),(501,80273610948709),(515,284758551601751309691830812694),(520,824246153520562329),(525,129207784546474),(527,1094477526070542490),(534,14499438098204019736582),(535,34760011924705551143452694),(537,940910601334199779885021052988),(538,71032804599555056316268682),(539,12483747960),(540,3547457),(541,37782916774058281973399612),(543,3547417),(546,3547421),(548,3219763),(549,1824012830304206914),(551,7158160953350030549130),(554,1035908187906162790),(555,1089951383434608754),(559,101716571013289),(560,3449209),(561,1080944184179867760),(562,12282347640),(563,702641815480746012),(564,1116972981198831736),(565,1139534415481241717),(566,3383631),(569,3481935),(570,3514703),(572,3383639),(574,34760196396652087829258262),(576,3514711),(579,3416411),(582,3514715),(584,299615645461891783585207615510),(588,3514721),(591,73148092724462484783751307),(592,3383655),(593,1117010367815549017),(594,3449191),(595,3481959),(596,3394610782213927157830),(598,3383659),(599,3416427),(604,981886983818158173),(605,8634040080387332194393),(606,32342381650910976496189482),(607,37783175050993312446734358),(608,3416435),(609,132503567728809),(610,8670811988390934077609),(616,1135037413930401964),(618,13892804747),(619,824246703410495623),(623,6899798441129537486876),(624,6973711528656550731867),(625,16617195862012337906097594810025304070),(627,846779546565034131),(629,7158178974346951868550),(635,1026919683100868776),(646,1117015867253014617),(647,8486466127797655748697),(652,1139534415481356435),(656,11678187609),(665,15100805213),(668,842273747041992855),(669,6899906535768341037198),(670,846779546699489450),(672,626456299680560257235109888134),(674,74959009283906837427200087),(677,9150427321111833264248),(684,95667310641286),(688,102264380407942),(691,788217906391621767),(692,927821796849270862),(693,963869287847886934),(695,981864992377716826),(696,1008886590141939808),(697,129754587332687),(702,891813343278653575),(704,13892698187),(705,1135006073687965820),(757,1022417731398590602),(810,788217906391629963),(825,196819561537603),(826,2941249),(831,824254950485901447),(833,1058448728514674830),(835,16107651169),(836,34760233285634986286137366),(839,968374535870169230),(842,1139543212648317130),(844,963850593868234838),(845,981886983818403975),(846,8634058125027780444298),(847,3383643),(848,3579078226249221644314),(850,1134987379708313724),(852,9335079445721964413122),(853,34760565381073157921366095),(854,16980418780),(855,3449175),(857,100065357152390),(858,12282347634),(859,2892119),(860,3416445),(861,932341340804694166),(862,1013412731167121555),(863,986391133402873998),(864,87420772114510),(865,842260551895662682),(867,788217356300238987),(868,842269348257251467),(869,1053944573493633099),(870,34760011924706101771681818),(872,1040432130981970062),(873,138550143320125),(875,8634085096041432768608),(880,824246703410618515),(883,102816753819802),(884,13872496542212319518776),(888,1052321877630205010848246415430),(889,933974),(892,8633913992245169733770),(893,5030641767175432444328564204421298),(894,990912328639144095),(895,14020088512500852293692),(897,16242229475),(902,13872496541113814548536),(904,1058448728581857422),(906,113810930253963),(910,3481963),(911,1139531663749259406),(912,103915594293390),(914,29058629688),(915,8633913992245169840270),(916,8707709979582654013469),(918,8264857503134874009750),(923,824246703410593945),(924,113810124980367),(930,1094477525197996179),(931,16108003425),(933,136355548954703),(938,113643639274792352479641625),(941,139104395583661),(942,1139544861244612796),(944,986391685037965471),(948,32342381650910976496230442),(949,134702725243050),(950,3579082731499056414794),(951,3579082731499056414746),(952,35063091961364546388115530),(954,58639654547857848767987850),(955,932332544376094859),(956,123706736386201),(957,1013397337601654926),(960,788217356300238983),(962,34759975017706604842237978),(964,6789226075725204021383),(965,123706736386205),(966,824254399991963786),(968,824246153319178382),(969,37783396492986990253768733),(970,21476384824),(971,29059686456),(972,9335169527061367455956),(973,2974039),(974,284758853980834210783664201807),(976,1062978719844114637),(977,783714856520065103),(978,132506990485703),(983,13355924648408021327914),(984,542280305981138634089346187399),(985,1089975025887764626),(987,1139543212648243401),(988,1058449279075721355),(989,1139547609687875765),(990,12618036865563303231567),(994,9334903784443359903912),(995,15101239470),(996,103367400792108542938767439),(997,87971601760283),(999,12282347606),(1000,986391685037899935),(1002,1139544860908953803),(1003,13651113095330339184727),(1006,1117010367010316377),(1008,12618090910408166268950),(1009,12618090910408166268998),(1010,824246703410593939),(1011,133054732320881),(1012,1062978719843836079),(1013,1139544312226742453),(1016,824246703410585742),(1017,37783396492987540009615416),(1018,963865984279191577),(1019,13825917025),(1023,16107618383),(1024,15033876559),(1027,1058448728716075162),(1030,986403780672577695),(1033,102816485294234),(1039,120960977551507),(1041,1013397337870123150),(1042,1013412731167154318),(1044,113812742463647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872136,get4 s1872136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1bec15c83d5057d 0x16a42df81b105ba 0x1eba03ec5ad09e2 0xd0415d80b38f36) (w 0x3161f685bd052a 0x1e42db823300fa 0x7cc2d685b9028a 0xb04042805d028e)) (q (w 0xa8c35e80e700e6 0x16ac2d485af0b4a 0x169202ec00f0016 0xd8407381d9028e) (w 0x16a4007805d016e 0x59c364405d8016 0x17435985a50546 0xfd4120807880bb))) (q (q (w 0x1e5c24140798b56 0xb741e882b903de 0xa9411781d90362 0x1f62d68009000e) (w 0x9442d681b104c1 0x8cc03e85af018a 0x51c2dc80790b6e 0x1cc00385ab0b52)) (q (w 0x60c0a285a50b5a 0x39c0768089004a 0x9602e800b01c6 0x144c01280d90399) (w 0xc4c0fd81a880f3 0x2162dc807d8b82 0x64c1c483970e51 0x226128869f095a)))) (q (q (q (w 0x82c16e82490f75 0xf541548408816f 0x1eec21385bf05ba 0x169c182830d0622) (w 0x16f2062c19d0ab6 0xe241a083970fd6 0xf8420040c98716 0xc1416187bb084e)) (q (w 0xbcc0c9803f051e 0x21406484b5091a 0x5240f38251011a 0x1c440bf85b9028a) (w 0x4da042c5b7013e 0x109c1db86a9066e 0x6243b581ff020e 0x2362d485b5011a))) (q (q (w 0x34e35483370495 0x1c8438f819b004e 0x16d4046810f030a 0x16e403e81730b52) (w 0xd8c33a820a804f 0x16b40f6823303ea 0x8741a3836905ba 0x5cc01382d9067e)) (q (w 0x47401485b7010a 0x1c2d58117024e 0xdaa013c5af013e 0x3240fc84b5018a) (w 0x110c22c8251016e 0x332014c089099e 0xf203ec31303f6 0x1e14206823106de))))) (q (q (q (q (w 0x16fc16e81b10b5a 0xfd41f783fb0b7a 0xeac0c387fe807b 0x170401e85b70052) (w 0x22422184cf00fa 0x5140f385b904a2 0x9c0c181810d06 0x1dec2d280bd0b5e)) (q (w 0x9404f807901ca 0x2c2d585b500ba 0x36c0e640258a26 0x1e540f84027804a) (w 0xc1414787688053 0x9ec11883390586 0x9443d784b508ea 0x16dc2dc83410b56))) (q (q (w 0x55415986f307f6 0x3740a281db0b5e 0x9400585a5007e 0x1e942dd403d839a) (w 0x1bfc2e082890842 0xb0c35c8305047e 0x7d4031845b0672 0xf40f881f30052)) (q (w 0x11c02086b3007e 0x9401385a501ba 0xb742df82b30de6 0xfec0e680ed07e2) (w 0x15ca014c00b0b56 0xce418d831909a2 0x18c0f9814902ea 0x10435985ab03b2)))) (q (q (q (w 0x9401385a5008e 0x684200403d8016 0x15cc1d7841d027e 0x16a42da814902ea) (w 0x17614485bb0672 0x16dc1f782dd0415 0x12a421c81f50466 0xbb402e848f03e2)) (q (w 0xa541288339060a 0x16ac2dc803d0b5e 0x169401485ad01da 0x2c0128027039a) (w 0x1c94264403d8782 0xcfc10e83c905ba 0x62c175829505b2 0xb941b4817c80bb))) (q (q (w 0xbf418d8207057a 0x644031805d0b5e 0x554180880703ea 0xa42d680ed007a) (w 0x1acc01381cd0b4a 0x2c0128041008e 0x17614d81d8807b 0xe24206825d012d)) (q (w 0x11bc23884af08c2 0x1742d7825104f6 0x5540ba82330b72 0x16fc0d882dd028a) (w 0xfd41f687450b6e 0xf202ec5ad0b56 0xa402e85bd007e 0x9c0e680ed0b4a)))))) (q (q (q (q (q (w 0x9402080470d66 0x3ac0e640258016 0x2c3fb4025804a 0x32005c0250b62) (w 0x17d414f802583fa 0x80c05140278246 0x9e08d802703fe 0x28c0d383e70a9d)) (q (w 0x92014c1230236 0xa54080403d8246 0x182c31882330626 0x39c35d861f02b6) (w 0xe44330800d07fe 0xf420f86670e06 0x5c40b482010a56 0x196409185f50052))) (q (q (w 0x9e013866b024a 0x9c09185f5053d 0x32012c123004a 0x5b405140278d92) (w 0x940d3817d08be 0x69c1f981e08053 0x9dc3ea8264807b 0x18c40ec82f50636)) (q (w 0x18fc07582070d56 0x39c0708047002e 0xa40f386bb0c16 0x19a41fe82cb0cb2) (w 0x4f426281d70cc2 0xffc30f803d0212 0x2540d38505001a 0x9c1fc86670bea)))) (q (q (q (w 0x60c023800c8053 0x71c0ca81e308c6 0xa601380250052 0x19841288341056d) (w 0x1a0c3058659013e 0x11c02586d101ce 0x9c0c5819508c6 0xa43e88631052a)) (q (w 0xfe433383ff0c3e 0x14f40e3403d804a 0xf60148025007a 0x6540f4878108c5) (w 0x1843354027804e 0x14ac31880370f26 0x2a405e82cb008e 0x14140f7866903fa))) (q (q (w 0x71c0e4809507e6 0x187c01e8155004e 0x199c326800d07fe 0x96014802507f2) (w 0x21c23181fd00a1 0x9e2a780250106 0x60c00f80410a9d 0x942fa8027037e)) (q (w 0x54c227854e803f 0x7e00f80250bea 0x963f182950629 0xe8a013c39d0d0d) (w 0x13da014c2db05be 0xa440be803d830a 0x1b5c31d403f831e 0x1854344862680bb))))) (q (q (q (q (w 0x8cc13440638c82 0xbe194802e80f3 0x166c2cc84070b21 0x164a03ec59f0b1e) (w 0x18a042c4ef0fea 0x11f202ec64100ba 0x163c2c9808509c2 0x4e4373805280c7)) (q (w 0x2a40bb85108113 0xd12046c587013e 0xffc2c7808d07e6 0xccc2c380bd0b22) (w 0x39c38a878c811b 0x7bc0ca8739012f 0x167c2c3808d03e2 0x1cc39640a38b1a))) (q (q (w 0xfcc019406380c6 0x1fc073804907fa 0x2dc1ff8062816f 0x161c10283330b3e) (w 0x2fc3c6872c80c7 0x7205bc58707fe 0xff4073804907e6 0x18c2c880b700fe)) (q (w 0x2342c382050666 0x762cf858d0146 0x9fc118824d0f09 0x4842d082cb0056) (w 0x7fc10180d707e6 0x962015c09f0b0e 0x8dc1674063846e 0xbe2c38115005e)))) (q (q (q (w 0xbcc182824d042d 0xf24263848d05de 0x166c1a0802f0316 0x163c14a802b00c6) (w 0x1ce42ac80e5053a 0x2e405a85910f1a 0x13bc2cf809f017a 0x165c2c587c70142)) (q (w 0xae2c383fd0b32 0x168412f82cb00f9 0xfcc3c6858f033e 0x1ce4073868f00e6) (w 0x13bc0f7818b032a 0xff42cb858b0142 0x14ea017c02b0b0e 0x161c0ca81e30e72))) (q (q (w 0x19418d82f880c7 0x1b0439c806d0f1a 0x18c1ff81f3012e 0xbc0ff82050406) (w 0x164c05087c70056 0x162c2cb858d003a 0xd6a00ec3f90b0e 0x1f742c785a10296)) (q (w 0xc4c2cc83ff07e6 0xfe42cf80e50b46 0x1e3439c80a90a22 0x2f405a85910172) (w 0x342c38585013e 0x2e405a8559063e 0x12fa015c00d0b0e 0xbb2017c593010a))))))) (q (q (q (q (q (q (w 0x1f8423d84870b02 0x1484189829500e6 0x164401780eb0a22 0x168c2c383c1017e) (w 0x1e34045858f00e6 0x1614041873901c6 0x5a017c5850d6a 0x164c1f985a107fa)) (q (w 0x65409582930f16 0x39c024873906fe 0x161c01780e10eee 0x1ce2017c5850b16) (w 0x1ddc0738049063a 0xac017841100fe 0x16142c6858b003a 0x1dba00ec00d0b0e))) (q (q (w 0xb2414a847d0396 0x74005800c8057 0x1260388682805f 0x8a419c83f305cd) (w 0xb4c0118267079a 0x12405e80b50d3a 0x1dec35d82d507fe 0x1ec434d4023809a)) (q (w 0x3ac35d80638246 0x20a2036c04d01ca 0xa54126823d0462 0xfcc2e4827f0946) (w 0x1b410485cb07fe 0x1dec01183f90bb2 0x135435d809f009a 0xb5402140238d76)))) (q (q (q (w 0x8e0118043809a 0x1b605c81530a71 0x740068023005d 0x34021802e8047) (w 0x18c00b4043803a 0xff426a83f30bb6 0x13407286bb01d2 0x1774013842880c7)) (q (w 0xfe42ec802b060e 0xb4c2e581230df2 0x29405580d1019e 0x18c07784f3014e) (w 0x39435d82d50b92 0x9e1ff85cd009a 0x12c04a81e90f11 0x2a416980ef0246))) (q (q (w 0x39401386c9016a 0xb5401780430d76 0x8c00e800d009a 0xc141cb815c8047) (w 0x1e4c308842704fa 0x6ac1a0860f0596 0xdc30383f309f2 0xff414a81c9012a)) (q (w 0x7a40f3860d0f12 0x48c0c183f9028a 0x2a430082d30a36 0x177c04f80bd016a) (w 0x18241ff85ff0c0a 0x7401785c70092 0x340738023001a 0xae39284b6804f))))) (q (q (q (q (w 0x7241458397070e 0xfe4306834103ea 0x34c0a288070c12 0x5c16b80eb0526) (w 0xffc12183f30c1e 0x14c0a085df008e 0x6dc27381690dce 0xff430387e50c0a)) (q (w 0x2d40ca801d076a 0x3401780230b8e 0x8c01380470ad2 0x34364801d001a) (w 0x9e01185c7003a 0x20c2b4806d0b8d 0x740178027010e 0xcd200ec023001a))) (q (q (w 0x21c0734023858e 0x2f4017c047004f 0x12e05c84de8087 0x72031c7c50b0d) (w 0x12a400e406d850e 0x22e13a80b080fb 0x32046c2890039 0x124400e409781f6)) (q (w 0xa617080288143 0x5a051c0b90605 0x30424f40178806 0x28e02080a28157) (w 0xee2028c0c100a1 0x106c1cf83bd0762 0x13cc0e785da8163 0x2c60588098816f)))) (q (q (q (w 0x177205fc3830f5d 0xf2060c51503f6 0x9bc1c2403d830e 0x4bc1af40c584d6) (w 0xd042e940c98266 0x1e8404c40cd8baa 0x1b2422a4099873a 0x3b403f85670d7a)) (q (w 0x3460238454819f 0x1b2407080e5016a 0xa2c1df83ac81b3 0x5d40a08229064a) (w 0x1140f981e100ca 0x143c09d87930cbe 0x149c06783ff0806 0x7240ca80d901d6))) (q (q (w 0xfe432d80e7076a 0x3405a819705d6 0x1962e985b70b32 0x19406ec3f30cb9) (w 0x22c3cc40658b6e 0x30c18d837903ae 0x7640d38207052e 0x194316815b0ec2)) (q (w 0x65407383f9032e 0x17c422a83b5016a 0x16dc1ff801d04f2 0x166406c80eb0d92) (w 0x15f2032c00d0ba6 0x33c28787850462 0xfe4073809f0cb6 0x18b412883ff0c36)))))) (q (q (q (q (q (w 0x12432b801d0086 0x16640068065008e 0x16dc06e85b70ba6 0x22e13c801c80cb) (w 0x18a432787d70c2d 0x119a067c34f0696 0x18ea06cc083010e 0x2ec2d040dd878e)) (q (w 0x168205dc51109de 0x2c2c240ef8dfe 0x34080c3fd01f7 0x16c0758800820f) (w 0x1a0c02380fe80b7 0x3fe4038197031a 0x1d403b82530009 0xa5423e876d0ede))) (q (q (w 0x1de0368592800b 0x3ac2c980850009 0x741fc80e10b3e 0x13bc2ab8589018e) (w 0x163c2c380a90822 0x154018878c810b 0x1f1c412841101c2 0x161c2c980a901d6)) (q (w 0x195402385608063 0x11c26b405581c6 0x7408280e481c7 0x29c2b08087008e) (w 0x1582052c00d014a 0x2940068791004e 0x173407586e0814f 0x29c023856100da)))) (q (q (q (w 0x1732053c5a5001a 0x104411810580da 0x342d280a5014e 0xb34019805c814b) (w 0x62c0df83f301fe 0x104436381f300e6 0x1040a98825083e 0xffc05480070026)) (q (w 0x1616480048067 0x190405783f30599 0xb64036863d0c2a 0xfe4070870301d6) (w 0xcc1ff801d04f2 0x2a420882eb020e 0xa9a02ec00d014a 0x6422b8251052a))) (q (q (w 0xd9c16c83f90466 0x1cc04180870bd6 0xcc00e827900ba 0xbac0068107014a) (w 0x29e0e081f280bb 0x34052805b0039 0x141fc865a80b7 0x186c00e863b060e)) (q (w 0x1608385750bde 0x3ac41286e101a1 0x1742088501000a 0x2a402d83ff0066) (w 0x3417580c7014a 0x3241054005820e 0x129c0ef80690332 0x122c2448439088a))))) (q (q (q (q (w 0xbb421d8165091e 0xd040fd8313097a 0x1cda019c01d04a2 0x8641ba405b81da) (w 0x11c425584af094a 0xb2c13d844b08de 0xc2c18783410d56 0x944119829500fa)) (q (w 0x8cc217405d803a 0x115c14a803280d3 0xfac16c83f90032 0x17ac1b3804f01e2) (w 0x7413c82eb08aa 0x340438083020e 0x7cc0df817a8067 0x1040a980b9053e))) (q (q (w 0x4e00680870026 0x34009803301b1 0xbb2009c005082a 0xa5412884c7091a) (w 0x1a6422b80190506 0xce0c5819508aa 0x1b9c0e3817901cd 0xb6401981f30526)) (q (w 0x9e417583f90e06 0xce00683ff003a 0x115c0dd83f308d1 0x27c05a869907f2) (w 0xffc00281070066 0xc4c0098415001a 0xa54331403383f6 0x1ae40c982ef0866)))) (q (q (q (w 0x82c22c845b0d3e 0x740e383f30392 0x12409183f907fe 0x13e04f800d008e) (w 0xc4c02781e90305 0xcc023812303f6 0x39c20a800d0026 0x4c0068033008e)) (q (w 0x23c02d84e88067 0x34175807d00ba 0x8cc28b8523082a 0x14a400e8251052a) (w 0xfe4381852d05b2 0x1474364827905d6 0x74293800d07fe 0xa5412880d4809f))) (q (q (w 0xfe4024852d0a52 0x13c04f804b008e 0xcc293851d0466 0x741ff80130d92) (w 0x2c0028107001a 0xfe42ec4013801a 0x17641eb84368067 0x12e00985a507f2)) (q (w 0x1734027c0ed0945 0x17242ec80230f92 0xfcc1ff83f90bb6 0x137427284790932) (w 0x3400e804b0832 0x12e42d281070ba6 0x105400980c105d6 0xfe42d2404b800a)))))))) (q (q (q (q (q (q (q (w 0x1563f2805480bb 0x1abc06580910575 0xbbc2478489088a 0x27c01982950d9a) (w 0x12e428a84f300aa 0x8cc00280c105d6 0x3402583ff0b92 0x4c2e985a5082a)) (q (w 0x10da019c01d020e 0x17641ff85c90376 0xcc03f805d0f96 0x169428a80c10096) (w 0x105400680050026 0x27c0dd8464800b 0x14441ff87370b1e 0x341fc859f0da6))) (q (q (w 0x1e8c0028585082a 0x4e002800d003a 0x16141f985210175 0x1612009c0050026) (w 0x1400980338d6a 0x12e3e785848027 0x3418283070061 0xc600980050b0a)) (q (w 0x1ee40fa83f301dd 0x11ec12886b90b36 0x1cc3c682bb00d2 0x742cc82330b0a) (w 0x4c019804b052a 0x3408380050b0e 0xacc01880850062 0x142c280130096)))) (q (q (q (w 0x2342eb4005801a 0x3e43d785788027 0xa34321403181ea 0x12e02687e68067) (w 0x16f401385f7053d 0x73c16580a0804f 0x113c02580e6809b 0x17dc2cf80510b7a)) (q (w 0x1431985d903e6 0xda02ec00d0cde 0x46c22781c70096 0x342cf85bd02a6) (w 0x5a402e804500a6 0x17dc32881ef03e6 0x10422b404b8bb2 0x134283405d808e))) (q (q (w 0xfcc039807f0cda 0xff432d805d01ce 0x16f41ff81950c42 0x12c2ec800d0b3e) (w 0x115c02e867e8097 0x3405c859f0b7a 0x1362ec805f03d2 0x18401b405f8096)) (q (w 0x48c3c4866f0092 0x115c02e8005010e 0x2d42cf85bd0c66 0x194400680bd0172) (w 0x17c02583b30bb2 0x5d426181028097 0xed41b081690dce 0x1440ec82a503e6))))) (q (q (q (q (w 0x19bc00286330ec2 0x16f41ff801d04f2 0x201c0258667001a 0x71a028c5d90b3e) (w 0x40c0c3811b0986 0x7cc0518203089e 0x1944028804503de 0x199c00685bd0bee)) (q (w 0x1162cf85d90096 0xe24028c30506e5 0x9f41288427072e 0x198c0a281e70356) (w 0x19bc0248183006e 0x143ba81230f12 0x2d4319805d08ae 0x11404f80bd0172))) (q (q (w 0x17dc328859f0b7a 0x11600685d9003a 0x78c0bf404d809a 0x63c02e803d004e) (w 0x342ec8651032a 0x12c333804d008a 0xb9a013c59f0b7a 0xf61ce87b70662)) (q (w 0x11605482050285 0x16fa025c31b05f9 0x107c2df404d832a 0x48c01f874a80bb) (w 0x22c30786530f66 0x1760f8800900ba 0x13602e804d08d1 0x13440980a30019)))) (q (q (q (w 0x554026c1f30ca6 0x17e023854a80bb 0xca02ec05d001a 0xce14983bf01d6) (w 0x12d431a84750449 0xe5c19d83870a32 0x150439680d30516 0x38402981410066)) (q (w 0x5140ba84e7034e 0x13412183410466 0xff409d80270cba 0x20c311809507f2) (w 0x16fc0ca83ff076a 0x11c020805f08d2 0x194c00e8279001a 0xce02e86650bf6))) (q (q (w 0x1772026c0ab0549 0xfe40134053800a 0x1761e083e8804f 0x1c0a02fc3c10541) (w 0xf043cc40618782 0x1f61e0834c80d3 0xdc2042c3c102dd 0xf04055408b8782)) (q (w 0x1661e08058811f 0xa2048c3c10549 0xf0406740298782 0x1361e0804c8147) (w 0x1642052c1650551 0x172a055c5a3000a 0x1adc3f1405380a6 0x8e18482c70046)))))) (q (q (q (q (q (w 0x7426384810f91 0xa542e980cd078a 0x2ee07d800c815f 0x112063c3d50815) (w 0x9442b4404581d2 0x2d436183230032 0xff400540c9813e 0x32e18d86ac8017)) (q (w 0xa7a067c3f30b69 0x1fa4021807d05c6 0x2f401383ff01ae 0x16d42e882790c56) (w 0x160c00e8005001a 0x44408683510226 0x17b41aa822d0456 0x9420287708087))) (q (q (w 0x19c14a834104a2 0x30c2b5864b0466 0x9c1fe83ff04c6 0x44c00e85b504f2) (w 0x8ac088810d06a2 0xc14067865306aa 0x10c065862b0d5a 0x18e403d8746804b)) (q (w 0x5600a8025804a 0x10d2008c0250021 0x9401b4043804a 0x19e01280d2806f) (w 0x22201fc025007d 0x94014407b804a 0x9601280b08053 0x179a03ec0270b4d)))) (q (q (q (w 0xff42d3408980da 0x159c364820c8163 0x1624076807f0d7a 0x2242d3800d0b86) (w 0x113422480f68113 0xf2409880f307b6 0x13041b18673078a 0xad423f847b094e)) (q (w 0x178404484f50596 0x85410785ef07fe 0x169c10980030002 0xfcc058807d0bf2) (w 0x7c2eb40018b4e 0x38c01d40038b3a 0x161c2d2800d00aa 0xf4365811e803f))) (q (q (w 0x17342eb833d004e 0x1b442e980170142 0x20c04385610072 0x39405b84a300e6) (w 0xffc2e4801d0fe2 0x176c00f80530b96 0x161c2d28055013e 0x26c2514039801a)) (q (w 0x15c06f83ff058a 0xe402380410ac2 0x342c385a500aa 0x8cc29986cc807b) (w 0x5c2e6803d004e 0xe402383fd0ba6 0x161c00e8055013e 0x342d283ff0b92))))) (q (q (q (q (w 0x7e2ed801f0b96 0xf640524039848e 0x2bc3ce835d0f5e 0x8cc2af85d5019a) (w 0x1ef423f871d094e 0x42e9801d052a 0x15604c82e8807b 0x175406680c50079)) (q (w 0x1d6c1e7819d00aa 0x14c030858704f2 0x1f2423f871d05d6 0xa01ec5d3003a) (w 0x169401e80558512 0xf62d28437003a 0x15e2ee80c10fe5 0x102c0fa846b0181))) (q (q (w 0x10e4230807d8416 0x1fca044c47708e2 0x17740608099860a 0x9ec126869505f6) (w 0x26e2e5801d051e 0x11e421c84cf00f9 0x26c15a407d8906 0x176c05b808900fa)) (q (w 0xec091872707e6 0x342e585a501ce 0x334378403b8b0e 0xae40ab847f0baa) (w 0x169401d80730eea 0x174c11980610b8a 0x3b40758587003a 0xee00685cb020a)))) (q (q (q (w 0x15e182831b00ad 0x207c126808904f5 0x91c2ed80b700ae 0xec02380410ac2) (w 0x161c08280eb01da 0x172c00e85d30466 0x234001403b801a 0x169401c803d0076)) (q (w 0x34027850c807b 0x172401e83f3009f 0x9c01c85a503a2 0xe62d283fd0b4a) (w 0x14a01ec3fd0b49 0x13c01d82eb004a 0x91c00f83490b92 0x9e401e802707fe))) (q (q (w 0x4240b0810b003a 0x161c00982910232 0x1afa009c5a50072 0x7e009800d011e) (w 0xe600986bf0019 0x11fc2c8871d0f5d 0x5140a780590077 0x7403985390572)) (q (w 0x3400980b90b1e 0x1aac2c8403d8b36 0x166c1a0803d003e 0x20400e858f0466) (w 0x5c2c9805b0a42 0x4c00680070172 0xff4030859907fe 0x1e01383f30b42))))))) (q (q (q (q (q (q (w 0x1f441c8804b055d 0x3400e82790086 0x1b4c04c401f8026 0x343ae86fd0b46) (w 0x9402a403d8026 0x7c0f1803d0156 0x1f1c156805d00be 0x1b40e38593031e)) (q (w 0x4c13c80e70042 0xff4030801d07fe 0x1c2ac800d0f1a 0x168427781cf0a42) (w 0x109a00fc02707e6 0x11e418284cf018e 0x10c04586cd03ce 0x27c05e80ab0b22))) (q (q (w 0x13bc29081cf003e 0x8cc009800d04f2 0xff42cc83ff0b1e 0x9c1f985a1003a) (w 0xa4037401f800e 0x8c2c987c70ef2 0x1644055858b0a22 0x4c00680ab008a)) (q (w 0x16c03b40218b16 0x4c00f8021017a 0x16641ff858f0466 0xfcc2d0801d07fa) (w 0x1c006878d004e 0x2f402686be803f 0x4c006801d04f2 0x14843ee809c8043)))) (q (q (q (w 0x842c886ab058a 0x1c3c6801f0b36 0x3400e802707e6 0xff42cc83ff0b1e) (w 0x20c05a83a8800f 0x9e40038009001e 0x1e009800d003a 0x6401086ab0add)) (q (w 0x36c07681a50a8a 0x1a641a48027003a 0x5c2b8845507fe 0x1b241fe83f30066) (w 0x340238013076a 0xfc0424009800e 0x63c0f481e502fa 0x71400281c70d4a))) (q (q (w 0x38405e86c3012e 0x7413c80470012 0x1c00686c9076a 0x261f980270026) (w 0x4c0c181e9038d 0x3400480e7000e 0x4c006800900e2 0xd040594009800e)) (q (w 0x24400c85e50346 0x88c1b384550a8a 0x201c29c814502a6 0xffc1fe801d04f2) (w 0x1cc0098007076a 0x9c006807f010e 0x3e00481c307e6 0x71408f82510031))))) (q (q (q (q (w 0x1b0c1b384550a8a 0x3c04f80b9017a 0x21c03f802707e6 0xff400383b50012) (w 0x4c006801d04f2 0x324128825a800f 0x2e413c86c30032 0x8cc0068013016a)) (q (w 0x95c00e4009803a 0x12ec1f98664801f 0x7e00380950532 0xc8c2458473001d) (w 0x842007c01d04a2 0x1d4366811f061a 0x15e42818529003e 0x2a404f800f0c92))) (q (q (w 0xb64004801b0466 0x2f405c835900c2 0x7413c8013001a 0xb2007c007012a) (w 0x94c2818529003e 0xbcc051824f04a2 0x1c7424384c10062 0x120c23f847b087e)) (q (w 0x72414a800f00f2 0xb64054809f0532 0x2f405c835900c2 0x7413c8013001a) (w 0x3e0008007012a 0x3cc22680c5043d 0xd8c1ae813500d6 0x10fc253871d0126)))) (q (q (q (w 0xd640d1848308fe 0x41a0801d0466 0x13f416583de803f 0x3405e8007012a) (w 0x1ba415440218026 0xe1c2588461081a 0x9f40a28635072e 0x18dc01b818307e6)) (q (w 0x82c0fb81fb03f2 0x1c0e4801d050a 0x340098123008e 0x431783410ada) (w 0x10b412a827a8047 0xd7409880f3089a 0x116423684a106c6 0x8400f80750046))) (q (q (w 0x147c27e862f0682 0x6c007856d0c52 0x9e403082d90012 0x2e400380950392) (w 0x3400980a9017a 0x400e823306b2 0x138c0164009804e 0xc341298483087e)) (q (w 0x1b3408f87c90622 0x165400e82330392 0x254277801b0aae 0x1192000c001000e) (w 0x1c04a84ef0596 0x164428880270002 0x2e404f80090ab2 0x4c05480b5017a)))))) (q (q (q (q (q (w 0x4042cc4001801a 0x18ea004c001001a 0x149c03282510d42 0x1241fe86570c5a) (w 0x27c00e8087008e 0x3400980a9017a 0x2e41fe8454801f 0x6e0068013016a)) (q (w 0x3c1fe806501b9 0x34004801b010e 0x60008007012a 0x51421380510f5d) (w 0xdc0c181ff0356 0x186c1a08013003a 0xff401386250c3a 0x11c09180050092))) (q (q (w 0x163c34c83670c26 0x2e405e80b50002 0x3414c8013013e 0xbc0064001800e) (w 0x407340058002 0x88c0f94009801a 0x4c0048083036a 0x163c00285e30002)) (q (w 0x2600680070532 0x74309802b0f5d 0x139c0fa861d0392 0x1434c81b7028a) (w 0xa642c780090082 0x1c0008013001a 0x2b419d8068801f 0xa4c033800f0a32)))) (q (q (q (w 0x5c0a08615055a 0x6dc11387e503c2 0x1a6404a83f30dce 0x90c2f184eb06ce) (w 0x18741a0801d04f2 0x40048041034a 0x163c002835900c2 0x3400382990026)) (q (w 0xa641fe861b004e 0x94405f4009800e 0x8cc0ec856f001f 0x6422a821b0682) (w 0x400e827901fa 0x7200bc1450012 0xefc001400f801e 0x540a0801d0512))) (q (q (w 0x1c00080130dce 0x340ba800b002e 0x5540a98149000a 0x4a005c0270026) (w 0xdc00080070dce 0x2e00380130016 0xe404583410075 0x2400e8279004e)) (q (w 0xb2c1fe81bd0b32 0x25427781450012 0x4c0ac859b000e 0x74c00840158016) (w 0x53c00a85a103ae 0x4600580070026 0x34008878d01cd 0x1c32008c00b0002))))) (q (q (q (q (w 0x53423c8003099e 0x7413c80ab0116 0x166400480070392 0x934147880c802b) (w 0x11b423c827b0f7a 0x5342d18755099e 0x168400a808d0006 0x35c0eb813d0282)) (q (w 0x13bc0e4800d02a2 0x4c0138007012a 0x7400485990466 0x139c02685908007) (w 0x57c1a08169001e 0x1c14c82790b36 0x4401a8027028a 0x8cc00080130016))) (q (q (w 0x1682007c01d0012 0xc06b82cb03ae 0x4c2cc800f02a2 0x1c04a84ef0012) (w 0x4c1fe86e70016 0x40db8001000e 0x4a001c0070026 0x14053400983e6)) (q (w 0xc0dc81b3001a 0x160008013000e 0x4009806303dd 0x1c00181b30272) (w 0x5a403d400b800a 0x2400580ab0ec2 0x400181b3000a 0x2ec009800d000e)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h32 h55 h59 h61 h95 h96 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872136 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1534,(R u123 Z3068 123),Z4104⟩,⟨Z546,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3722,Z546⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2327 u125 125),Z3934,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2695,Z4014,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z1731 98),Z3223,Z4121⟩,⟨Z625,Z2114,Z3784,Z625⟩,⟨Z951,Z2363,Z3952,Z951⟩,⟨(R u82 Z1316 82),Z2783,(R Z4032 u23 23),(R u82 Z1316 82)⟩⟩,⟨⟨Z340,Z1796,Z3445,Z4138⟩,⟨Z664,(R u123 Z2206 123),Z3835,Z664⟩,⟨(R u82 Z1011 82),Z2499,(R Z3970 u15 15),(R u82 Z1011 82)⟩,⟨(R u123 Z1382 123),Z2912,(R Z4049 u27 27),(R u123 Z1382 123)⟩⟩,⟨⟨(R u65 Z450 65),Z1898,Z3619,Z4158⟩,⟨(R (R Z773 u95 95) u111 111),Z2268,Z3875,(R (R Z773 u95 95) u111 111)⟩,⟨Z1074,(R (R Z2619 u55 55) u59 59),(R Z3986 u29 29),Z1074⟩,⟨(R Z1446 u96 96),Z2998,Z4081,(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 (R u31 Z1607 31) 32),(R (R Z3093 u59 59) u64 64),Z4109⟩,⟨Z556,(R u40 (R u8 Z2021 8) 40),Z3737,Z556⟩,⟨(R u82 Z906 82),Z2333,Z3938,(R u82 Z906 82)⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z2724 u55 55) u61 61),(R Z4020 u23 23),(R (R Z1234 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1739 98),(R (R Z3227 u125 125) u128 128),Z4125⟩,⟨Z647,(R u98 Z2154 98),Z3791,Z647⟩,⟨Z964,Z2369,Z3956,Z964⟩,⟨(R u82 Z1328 82),Z2799,(R Z4037 u27 27),(R u82 Z1328 82)⟩⟩,⟨⟨Z344,(R u98 Z1839 98),Z3489,Z4143⟩,⟨Z678,Z2230,Z3841,Z678⟩,⟨Z1051,Z2539,(R Z3974 u15 15),Z1051⟩,⟨Z1394,(R (R Z2938 u59 59) u61 61),(R Z4054 u29 29),Z1394⟩⟩,⟨⟨Z460,Z1904,Z3639,Z4163⟩,⟨Z804,Z2274,Z3918,Z804⟩,⟨(R u82 Z1107 82),(R u123 Z2635 123),Z3994,(R u82 Z1107 82)⟩,⟨Z1490,Z3015,Z4086,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1666 1) 34),(R u123 Z3100 123),Z4113⟩,⟨Z569,Z2065,Z3756,Z569⟩,⟨(R u82 Z912 82),Z2338,(R Z3943 u23 23),(R u82 Z912 82)⟩,⟨Z1267,(R (R Z2748 u119 119) u125 125),(R Z4024 u23 23),Z1267⟩⟩,⟨⟨(R u65 Z221 65),Z1746,Z3328,Z4129⟩,⟨Z652,Z2166,Z3805,Z652⟩,⟨(R u18 Z974 18),Z2375,(R Z3961 u15 15),(R u18 Z974 18)⟩,⟨Z1337,Z2805,(R Z4041 u27 27),Z1337⟩⟩,⟨⟨(R Z349 u72 72),Z1866,Z3553,Z4148⟩,⟨Z701,Z2253,Z3860,Z701⟩,⟨Z1058,(R u98 (R u82 Z2577 82) 98),(R Z3978 u15 15),Z1058⟩,⟨Z1423,(R u123 Z2954 123),(R Z4058 u29 29),Z1423⟩⟩,⟨⟨(R Z511 u66 66),(R u98 Z1936 98),Z3683,Z4167⟩,⟨Z830,(R (R Z2300 u47 47) u61 61),(R Z3923 u27 27),Z830⟩,⟨(R u82 Z1120 82),Z2652,Z4000,(R u82 Z1120 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u127 (R u123 Z3050 123) 127),Z4092,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 (R u65 Z1692 65) 98),(R (R Z3200 u61 61) u64 64),Z4117⟩,⟨(R Z613 u68 68),Z2103,Z3762,(R Z613 u68 68)⟩,⟨(R (R Z938 u23 23) u27 27),Z2357,Z3948,(R (R Z938 u23 23) u27 27)⟩,⟨Z1280,Z2755,(R Z4028 u23 23),Z1280⟩⟩,⟨⟨(R u65 Z237 65),Z1790,Z3339,Z4134⟩,⟨Z658,(R (R Z2195 u47 47) u59 59),Z3826,Z658⟩,⟨(R u82 Z998 82),(R (R (R Z2482 u104 104) u111 111) u128 128),(R (R Z3965 u15 15) u29 29),(R u82 Z998 82)⟩,⟨Z1375,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4045 u27 27),Z1375⟩⟩,⟨⟨(R u65 Z443 65),Z1881,Z3614,Z4154⟩,⟨Z751,Z2261,Z3866,Z751⟩,⟨Z1069,Z2594,(R Z3982 u23 23),Z1069⟩,⟨Z1430,Z2968,(R Z4062 u29 29),Z1430⟩⟩,⟨⟨Z539,Z1958,Z3716,Z539⟩,⟨(R u18 (R u1 Z840 1) 18),Z2320,Z3928,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1167,Z2679,Z4007,Z1167⟩,⟨(R u32 Z1514 32),(R u127 (R u123 Z3057 123) 127),Z4099,(R u32 Z1514 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1535,Z3071,Z4105⟩,⟨Z550,(R (R Z2010 u111 111) u119 119),Z3724,Z550⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2328 u111 111) u125 125),Z3935,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2697,Z4016,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1732 98),(R (R Z3224 u125 125) u128 128),Z4122⟩,⟨(R (R Z639 u15 15) u29 29),(R u98 Z2145 98),Z3786,(R (R Z639 u15 15) u29 29)⟩,⟨Z960,Z2365,Z3953,Z960⟩,⟨(R u82 Z1319 82),Z2787,(R Z4033 u23 23),(R u82 Z1319 82)⟩⟩,⟨⟨Z341,Z1798,Z3451,Z4139⟩,⟨Z666,(R Z2218 u111 111),Z3837,Z666⟩,⟨(R Z1021 u68 68),Z2513,(R Z3971 u15 15),(R Z1021 u68 68)⟩,⟨(R u123 Z1383 123),Z2920,(R Z4051 u29 29),(R u123 Z1383 123)⟩⟩,⟨⟨(R u65 Z452 65),Z1900,Z3620,Z4159⟩,⟨(R (R Z774 u95 95) u111 111),Z2270,Z3876,(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R (R Z2620 u55 55) u59 59),Z3990,(R u18 Z1081 18)⟩,⟨Z1478,Z3003,Z4082,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),(R (R Z3094 u59 59) u64 64),Z4110⟩,⟨Z557,(R u40 (R u8 Z2027 8) 40),Z3738,Z557⟩,⟨(R u82 Z907 82),Z2335,Z3939,(R u82 Z907 82)⟩,⟨Z1235,(R (R Z2726 u55 55) u61 61),(R Z4021 u23 23),Z1235⟩⟩,⟨⟨(R Z139 u68 68),(R u98 Z1740 98),Z3317,Z4126⟩,⟨Z648,(R u98 Z2157 98),Z3799,Z648⟩,⟨Z966,Z2370,Z3957,Z966⟩,⟨(R u82 Z1329 82),Z2801,(R Z4038 u27 27),(R u82 Z1329 82)⟩⟩,⟨⟨Z345,(R (R Z1850 u68 68) u104 104),Z3496,Z4144⟩,⟨(R Z694 u16 16),Z2233,Z3849,(R Z694 u16 16)⟩,⟨Z1052,(R u34 (R u18 Z2551 18) 34),(R Z3975 u15 15),Z1052⟩,⟨(R u32 Z1407 32),(R u123 Z2941 123),(R Z4055 u29 29),(R u32 Z1407 32)⟩⟩,⟨⟨Z472,(R u40 (R u34 Z1906 34) 40),Z3641,Z4164⟩,⟨Z807,Z2276,(R Z3919 u15 15),Z807⟩,⟨(R u82 Z1109 82),(R u123 Z2640 123),Z3996,(R u82 Z1109 82)⟩,⟨(R Z1494 u95 95),Z3017,Z4089,(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u34 (R u1 Z1668 1) 34),(R Z3123 u128 128),Z4114⟩,⟨(R Z588 u16 16),Z2067,Z3758,(R Z588 u16 16)⟩,⟨(R u82 Z914 82),Z2339,(R Z3944 u27 27),(R u82 Z914 82)⟩,⟨Z1268,(R (R Z2750 u119 119) u125 125),(R Z4025 u23 23),Z1268⟩⟩,⟨⟨(R u65 Z231 65),Z1763,Z3333,Z4130⟩,⟨Z654,Z2170,Z3806,Z654⟩,⟨(R u18 Z985 18),Z2435,(R Z3962 u15 15),(R u18 Z985 18)⟩,⟨Z1369,Z2859,(R Z4042 u27 27),Z1369⟩⟩,⟨⟨(R u1 Z426 1),Z1867,Z3555,Z4150⟩,⟨Z713,Z2254,Z3861,Z713⟩,⟨Z1063,(R u98 (R u82 Z2583 82) 98),(R Z3979 u15 15),Z1063⟩,⟨Z1424,(R Z2963 u125 125),(R Z4059 u29 29),Z1424⟩⟩,⟨⟨Z512,(R u98 Z1937 98),Z3684,Z512⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2302 u47 47) u61 61),(R Z3924 u29 29),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1156,Z2656,Z4003,Z1156⟩,⟨(R (R Z1499 u95 95) u125 125),(R u127 (R u123 Z3051 123) 127),Z4094,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z88,(R u98 (R u65 Z1694 65) 98),(R (R Z3201 u61 61) u64 64),Z4118⟩,⟨Z614,Z2109,Z3763,Z614⟩,⟨Z948,Z2358,Z3949,Z948⟩,⟨Z1285,Z2757,(R Z4029 u23 23),Z1285⟩⟩,⟨⟨(R u65 Z238 65),Z1791,Z3341,Z4135⟩,⟨Z659,(R (R Z2196 u47 47) u59 59),Z3829,Z659⟩,⟨(R u82 Z1000 82),(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z3967 u15 15),(R u82 Z1000 82)⟩,⟨(R u123 Z1376 123),(R (R Z2907 u119 119) u128 128),(R Z4046 u27 27),(R u123 Z1376 123)⟩⟩,⟨⟨(R u65 Z446 65),Z1892,Z3615,Z4155⟩,⟨Z752,Z2262,Z3868,Z752⟩,⟨Z1070,Z2597,(R Z3983 u27 27),Z1070⟩,⟨Z1436,Z2969,(R Z4063 u29 29),Z1436⟩⟩,⟨⟨Z541,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3718,Z541⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2323 u111 111) u125 125),Z3929,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1176 u95 95),Z2690,Z4008,(R Z1176 u95 95)⟩,⟨(R u32 Z1516 32),(R u127 (R u123 Z3061 123) 127),Z4100,(R u32 Z1516 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1536,Z3085,Z4107⟩,⟨Z551,(R u40 (R u8 Z2015 8) 40),Z3733,Z551⟩,⟨(R u82 Z902 82),Z2329,Z3936,(R u82 Z902 82)⟩,⟨Z1212,(R (R Z2721 u55 55) u61 61),(R (R Z4017 u23 23) u27 27),Z1212⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1735 98),(R (R Z3225 u125 125) u128 128),Z4123⟩,⟨Z645,(R u98 Z2148 98),Z3787,Z645⟩,⟨Z961,Z2367,Z3954,Z961⟩,⟨(R u82 Z1323 82),Z2793,(R (R Z4034 u27 27) u29 29),(R u82 Z1323 82)⟩⟩,⟨⟨Z342,(R u98 Z1827 98),Z3458,Z4140⟩,⟨Z669,Z2223,Z3839,Z669⟩,⟨Z1023,Z2537,(R Z3972 u15 15),Z1023⟩,⟨(R u123 Z1387 123),(R (R Z2933 u59 59) u61 61),(R Z4052 u29 29),(R u123 Z1387 123)⟩⟩,⟨⟨Z455,Z1901,Z3632,Z4160⟩,⟨(R (R Z775 u95 95) u111 111),Z2272,Z3878,(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1083 18),(R u123 Z2628 123),Z3991,(R u18 Z1083 18)⟩,⟨Z1479,Z3004,Z4084,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1659,(R (R Z3096 u59 59) u64 64),Z4111⟩,⟨Z562,(R u40 (R u8 Z2031 8) 40),Z3739,Z562⟩,⟨(R u82 Z909 82),Z2336,(R Z3940 u15 15),(R u82 Z909 82)⟩,⟨(R (R Z1256 u27 27) u29 29),Z2736,(R Z4022 u23 23),(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R u98 Z1742 98),Z3319,Z4127⟩,⟨Z650,(R u98 Z2158 98),Z3801,Z650⟩,⟨Z967,Z2371,Z3958,Z967⟩,⟨(R u82 Z1331 82),Z2802,(R Z4039 u27 27),(R u82 Z1331 82)⟩⟩,⟨⟨Z346,Z1852,Z3500,Z4146⟩,⟨(R (R Z695 u6 6) u16 16),Z2242,Z3854,(R (R Z695 u6 6) u16 16)⟩,⟨Z1053,(R u34 (R u18 Z2557 18) 34),(R Z3976 u15 15),Z1053⟩,⟨(R u32 Z1412 32),(R u123 Z2942 123),(R Z4056 u29 29),(R u32 Z1412 32)⟩⟩,⟨⟨(R Z509 u66 66),(R u34 Z1911 34),Z3680,Z4165⟩,⟨Z810,(R (R Z2297 u47 47) u61 61),Z3921,Z810⟩,⟨(R u82 Z1113 82),(R Z2643 u119 119),Z3997,(R u82 Z1113 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u127 (R u123 Z3045 123) 127),Z4090,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R u1 Z1669 1) 34),Z3177,Z4115⟩,⟨Z597,Z2076,Z3759,Z597⟩,⟨(R u82 (R Z916 u66 66) 82),Z2345,(R Z3945 u29 29),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1273,(R (R Z2752 u119 119) u125 125),(R Z4026 u23 23),Z1273⟩⟩,⟨⟨(R u65 Z232 65),Z1778,Z3335,Z4131⟩,⟨Z656,(R (R Z2191 u47 47) u59 59),Z3808,Z656⟩,⟨(R u18 (R u4 Z986 4) 18),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z3963 u15 15) u23 23),(R u18 (R u4 Z986 4) 18)⟩,⟨Z1370,(R (R (R Z2881 u24 24) u55 55) u64 64),(R Z4043 u27 27),Z1370⟩⟩,⟨⟨(R u65 Z434 65),Z1868,Z3561,Z4152⟩,⟨Z719,Z2256,Z3863,Z719⟩,⟨Z1064,(R u98 (R u82 Z2586 82) 98),(R Z3980 u15 15),Z1064⟩,⟨Z1428,Z2965,(R Z4060 u29 29),Z1428⟩⟩,⟨⟨Z516,(R u98 Z1948 98),Z3686,Z516⟩,⟨(R u18 (R u1 Z836 1) 18),Z2307,Z3926,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1158,(R Z2673 u36 36),Z4005,Z1158⟩,⟨Z1500,(R u127 (R u123 Z3055 123) 127),Z4096,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 (R u65 Z1695 65) 98),Z3220,Z4119⟩,⟨(R Z616 u68 68),Z2111,Z3764,(R Z616 u68 68)⟩,⟨Z949,Z2359,Z3950,Z949⟩,⟨Z1288,Z2781,(R Z4030 u23 23),Z1288⟩⟩,⟨⟨(R u65 Z239 65),Z1794,Z3432,Z4136⟩,⟨Z660,(R u123 Z2199 123),Z3830,Z660⟩,⟨(R u82 Z1007 82),(R (R (R Z2486 u104 104) u111 111) u128 128),(R Z3968 u15 15),(R u82 Z1007 82)⟩,⟨(R u123 Z1377 123),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4047 u27 27),(R u123 Z1377 123)⟩⟩,⟨⟨(R u65 Z447 65),Z1893,Z3616,Z4156⟩,⟨Z755,Z2266,Z3873,Z755⟩,⟨Z1071,(R (R Z2615 u55 55) u59 59),(R Z3984 u27 27),Z1071⟩,⟨(R Z1443 u96 96),Z2977,(R Z4064 u29 29),(R Z1443 u96 96)⟩⟩,⟨⟨Z543,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3719,Z543⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2325 u111 111) u125 125),Z3930,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2691,Z4010,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1532,(R u127 (R u123 Z3062 123) 127),Z4102,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1552 u96 96),(R (R Z3092 u59 59) u64 64),Z4108⟩,⟨Z555,(R u40 (R u8 Z2020 8) 40),Z3735,Z555⟩,⟨(R u82 Z903 82),Z2332,Z3937,(R u82 Z903 82)⟩,⟨Z1215,(R (R Z2722 u55 55) u61 61),(R (R Z4018 u23 23) u29 29),Z1215⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1736 98),(R (R Z3226 u125 125) u128 128),Z4124⟩,⟨Z646,(R u98 Z2151 98),Z3789,Z646⟩,⟨Z962,Z2368,Z3955,Z962⟩,⟨(R u82 Z1325 82),Z2794,(R Z4036 u27 27),(R u82 Z1325 82)⟩⟩,⟨⟨Z343,(R u98 Z1828 98),Z3488,Z4142⟩,⟨Z671,Z2229,Z3840,Z671⟩,⟨(R (R Z1044 u23 23) u29 29),Z2538,(R Z3973 u15 15),(R (R Z1044 u23 23) u29 29)⟩,⟨(R Z1388 u95 95),(R (R Z2934 u59 59) u61 61),(R Z4053 u29 29),(R Z1388 u95 95)⟩⟩,⟨⟨Z459,Z1903,Z3633,Z4162⟩,⟨(R (R Z776 u95 95) u111 111),Z2273,Z3881,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R u123 Z2629 123),Z3992,(R u82 Z1103 82)⟩,⟨Z1481,Z3013,Z4085,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1663 1) 34),(R u123 Z3099 123),Z4112⟩,⟨Z565,Z2064,Z3741,Z565⟩,⟨(R u82 Z910 82),Z2337,Z3942,(R u82 Z910 82)⟩,⟨Z1262,(R (R Z2747 u119 119) u125 125),(R Z4023 u23 23),Z1262⟩⟩,⟨⟨Z194,(R u98 (R Z1745 u66 66) 98),Z3321,Z4128⟩,⟨Z651,(R u98 Z2160 98),Z3803,Z651⟩,⟨(R u18 Z972 18),Z2374,Z3960,(R u18 Z972 18)⟩,⟨(R u82 Z1332 82),Z2804,(R Z4040 u27 27),(R u82 Z1332 82)⟩⟩,⟨⟨(R Z348 u72 72),Z1854,Z3517,Z4147⟩,⟨Z700,Z2250,Z3858,Z700⟩,⟨Z1057,(R u34 (R u18 Z2561 18) 34),(R Z3977 u15 15),Z1057⟩,⟨(R u32 Z1413 32),(R u123 Z2953 123),(R Z4057 u29 29),(R u32 Z1413 32)⟩⟩,⟨⟨(R Z510 u66 66),(R u40 (R u34 Z1917 34) 40),Z3682,Z4166⟩,⟨(R (R Z829 u72 72) u96 96),(R (R Z2299 u47 47) u61 61),(R Z3922 u23 23),(R (R Z829 u72 72) u96 96)⟩,⟨(R u82 Z1115 82),Z2647,Z3998,(R u82 Z1115 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u127 (R u123 Z3049 123) 127),Z4091,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 (R u65 Z1689 65) 98),(R (R Z3198 u61 61) u64 64),Z4116⟩,⟨Z598,Z2097,Z3760,Z598⟩,⟨Z917,Z2356,Z3947,Z917⟩,⟨Z1274,Z2753,(R Z4027 u23 23),Z1274⟩⟩,⟨⟨(R u65 Z233 65),Z1779,Z3337,Z4132⟩,⟨Z657,(R (R Z2193 u47 47) u59 59),Z3809,Z657⟩,⟨(R u82 Z997 82),Z2474,(R (R Z3964 u15 15) u27 27),(R u82 Z997 82)⟩,⟨(R u123 Z1371 123),Z2898,(R Z4044 u27 27),(R u123 Z1371 123)⟩⟩,⟨⟨(R u65 Z437 65),Z1880,Z3613,Z4153⟩,⟨Z721,Z2258,Z3864,Z721⟩,⟨Z1065,(R u98 (R u82 Z2587 82) 98),(R Z3981 u23 23),Z1065⟩,⟨Z1429,Z2966,(R Z4061 u29 29),Z1429⟩⟩,⟨⟨Z521,(R Z1955 u104 104),Z3688,Z521⟩,⟨(R u18 (R u1 Z838 1) 18),Z2311,Z3927,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1161,Z2678,Z4006,Z1161⟩,⟨(R u32 Z1512 32),(R u127 (R u123 Z3056 123) 127),Z4098,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3222,Z4120⟩,⟨Z618,Z2112,Z3765,Z618⟩,⟨Z950,Z2361,Z3951,Z950⟩,⟨(R u18 Z1297 18),Z2782,(R Z4031 u23 23),(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1795,Z3439,Z4137⟩,⟨Z663,(R u123 Z2204 123),Z3833,Z663⟩,⟨(R u82 Z1009 82),Z2488,(R Z3969 u15 15),(R u82 Z1009 82)⟩,⟨Z1381,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4048 u27 27),Z1381⟩⟩,⟨⟨(R u65 Z449 65),Z1894,Z3617,Z4157⟩,⟨Z761,Z2267,Z3874,Z761⟩,⟨Z1072,(R (R Z2616 u55 55) u59 59),(R Z3985 u29 29),Z1072⟩,⟨(R Z1445 u96 96),Z2990,Z4080,(R Z1445 u96 96)⟩⟩,⟨⟨Z544,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3721,Z544⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2326 u111 111) u125 125),Z3931,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2692,Z4012,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1533,(R u127 (R u123 Z3063 123) 127),Z4103,Z1533⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
