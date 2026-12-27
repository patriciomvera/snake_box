import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2546832 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14630469699) (lf 155655) (lf 155655)) (lf 15906218125) (lf 114912791199888) (lf 3195173)) (node (lf 7674638256168252850316) (lf 16443187381) (lf 121510733373595) (lf 3277139)) (node (lf 33537051025429) (lf 851282596235411612) (lf 128108608643271) (lf 3391869)) (node (lf 56628540203047) (lf 15638012041) (lf 134156727894226) (lf 95668115193886))) (node (node (node (lf 13422952585) (lf 119861129461846) (lf 13422952585) (lf 13422952585)) (lf 792729753094504590) (lf 120410953392339) (lf 3457327)) (node (lf 1237015) (lf 101167352135846) (lf 6241755165) (lf 3440993)) (node (lf 18144022421519) (lf 581699) (lf 108807751456828358694338600) (lf 95667175669776)) (node (lf 3825606697) (lf 15772377291) (lf 134706416615636) (lf 12482723875))) (node (node (node (lf 11611021453) (lf 15436914790) (lf 11611021453) (lf 11611021453)) (lf 11879653521) (lf 14832836821) (lf 3359035)) (node (lf 118209782210711) (lf 1531963) (lf 6376054815) (lf 3359083)) (node (lf 18144022470681) (lf 56630687899719) (lf 129758144315562) (lf 286744)) (node (lf 58827026571307) (lf 15906480269) (lf 778303) (lf 11677769774))) (node (node (node (lf 13892722831) (lf 16241328242) (lf 13892722831) (lf 13892722831)) (lf 102266796671155) (lf 118761685926038) (lf 3293509)) (node (lf 32437673615379) (lf 846779546229620890) (lf 133056343867619) (lf 3424627)) (node (lf 352291) (lf 1646665) (lf 7315529777) (lf 10469269532)) (node (lf 1053944579064430763) (lf 113813011087502) (lf 3326221) (lf 133053121708086)))) (node (node (node (node (lf 1006706695) (lf 16241279043) (lf 1006706695) (lf 1006706695)) (lf 26941189349391) (lf 50033618231379) (lf 3326245)) (node (lf 3422724115) (lf 34638441930803) (lf 120960977551514) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 4228309039) (lf 127558852821158) (lf 3506557)) (node (lf 88859811084653856798556166) (lf 58829979639883) (lf 133605831098546) (lf 113260301500446))) (node (node (node (lf 1400973) (lf 128657222615126) (lf 1400973) (lf 1400973)) (lf 1450033) (lf 119861130461395) (lf 3162419)) (node (lf 17044108140551) (lf 1515577) (lf 121510666338508) (lf 3539297)) (node (lf 86441664369572614550765582) (lf 696393) (lf 1925227) (lf 113259361976336)) (node (lf 12416524455) (lf 7315497035) (lf 206716307144808) (lf 1876003))) (node (node (node (lf 918828892453732493) (lf 16242221170) (lf 918828892453732493) (lf 918828892453732493)) (lf 63225610018867) (lf 14832803989) (lf 3522875)) (node (lf 31338296188951) (lf 33539064487963) (lf 1585318752055590944) (lf 3506539)) (node (lf 2214846481) (lf 56630151012359) (lf 8389501035) (lf 548888)) (node (lf 10994736874783114616866) (lf 43435743043599) (lf 3195139) (lf 133052584837166))) (node (node (lf 11745353871) (lf 3825639475) (lf 14564376776) (lf 3342663)) (node (lf 10671595675) (lf 68723570860085) (lf 860261) (lf 3309941)) (node (lf 10773348927599370633250) (lf 5436416009) (lf 202317387923504) (lf 10469531676)) (node (lf 7315234859) (lf 663631) (lf 3490073) (lf 113262180548666)))) (node (node (node (node (lf 4764852231) (lf 119860592590926) (lf 4764852231) (lf 4764852231)) (lf 11142112670088899674150) (lf 63227623530515) (lf 3326247)) (node (lf 3422773267) (lf 11437260579666835947558) (lf 6241869909) (lf 3359067)) (node (lf 8117288054694580748428) (lf 1548473) (lf 1908841) (lf 3441023)) (node (lf 127005875314855) (lf 129206509478091) (lf 66528306159669) (lf 15369224222))) (node (node (node (lf 1663119) (lf 14630559834) (lf 1663119) (lf 1663119)) (lf 3288702993) (lf 6241820755) (lf 3408183)) (node (lf 47830433718279) (lf 66524279136297) (lf 778331) (lf 3359079)) (node (lf 88521357582479) (lf 1745101) (lf 1630362445917470762) (lf 15369109520)) (node (lf 11879653513) (lf 100344827939109294114947084) (lf 68727329366109) (lf 983075))) (node (node (node (lf 43432789811215) (lf 1876092) (lf 43432789811215) (lf 43432789811215)) (lf 63225610002451) (lf 1540282755446358038) (lf 3309885)) (node (lf 10330428900450345582600) (lf 11584834534455804051482) (lf 193520221159456) (lf 3408241)) (node (lf 2214797329) (lf 98531217821732469624815622) (lf 68726792478765) (lf 827416)) (node (lf 129204361732267) (lf 12322848423588720590862) (lf 3293443) (lf 12214362166))) (node (node (lf 1187857) (lf 3825639445) (lf 51133398278171) (lf 3342667)) (node (lf 14698127515) (lf 68723570745373) (lf 1908965) (lf 3408249)) (node (lf 1482925) (lf 14564270279) (lf 64329148555347) (lf 10469810204)) (node (lf 90673421238059478307651596) (lf 5436448785) (lf 3359007) (lf 15369453626)))) (node (node (node (node (lf 13745036271623) (lf 128656685744206) (lf 13745036271623) (lf 13745036271623)) (lf 97318524510375) (lf 63228026183699) (lf 3326251)) (node (lf 29139004497941) (lf 101717107957927) (lf 68725718605853) (lf 3490139)) (node (lf 8117414157133615890572) (lf 1515697) (lf 66527500755017) (lf 9663873040)) (node (lf 126456052383911) (lf 15772262603) (lf 68727329169461) (lf 10604183582))) (node (node (node (lf 909820593553129612) (lf 133055537627226) (lf 909820593553129612) (lf 909820593553129612)) (lf 97318524526737) (lf 14564368595) (lf 3211577)) (node (lf 47832446984211) (lf 11511025036863824265240) (lf 6376087639) (lf 3506535)) (node (lf 87971601793166) (lf 1630279) (lf 130307900334251) (lf 9664659472)) (node (lf 15637749897) (lf 14832771277) (lf 1711436585663037532) (lf 11677491246))) (node (node (node (lf 43433863667727) (lf 15436054630) (lf 43433863667727) (lf 43433863667727)) (lf 102816619602099) (lf 119311441748119) (lf 3178821)) (node (lf 50029859676187) (lf 102816351084699) (lf 106994141352965631956762658) (lf 3506545)) (node (lf 10805829777) (lf 127008023109831) (lf 130307833233612) (lf 16241279000)) (node (lf 12550791339) (lf 114363102478534) (lf 3482023) (lf 12214640694))) (node (node (lf 82209907429036952849072136) (lf 12685058227) (lf 12765570287955625000986) (lf 3440975)) (node (lf 120409073901723) (lf 12685107373) (lf 1612345848116297798) (lf 3506553)) (node (lf 1368103) (lf 15638077641) (lf 1666395641519685682) (lf 133051376877596)) (node (lf 15906218155) (lf 663569) (lf 3490079) (lf 12483231802))))) (node (node (node (node (node (lf 286727) (lf 1876035) (lf 286727) (lf 286727)) (lf 8707709976289488486540) (lf 114912791167120) (lf 3227941)) (node (lf 7674638256168252850312) (lf 16443220149) (lf 120960977617098) (lf 3342675)) (node (lf 51131384569883) (lf 4228341815) (lf 128108608413863) (lf 3416479)) (node (lf 56628003266567) (lf 1663051) (lf 134156727894194) (lf 100066161770526))) (node (node (node (lf 13423149193) (lf 14362124374) (lf 13423149193) (lf 13423149193)) (lf 96768768688270) (lf 133605092925651) (lf 3522863)) (node (lf 17044108140563) (lf 101167352135830) (lf 8389369885) (lf 3473761)) (node (lf 17044242358287) (lf 614467) (lf 128108541542600) (lf 100065222246416)) (node (lf 7046832169) (lf 1679437) (lf 134706416615604) (lf 13825064995))) (node (node (node (lf 11611119757) (lf 15704342629) (lf 11611119757) (lf 11611119757)) (lf 797232803100295312) (lf 16443449557) (lf 3391803)) (node (lf 12215107735) (lf 34638710399027) (lf 6375989279) (lf 3391851)) (node (lf 2214846493) (lf 56629748359175) (lf 1062978719843958954) (lf 11677319192)) (node (lf 58827831877675) (lf 1695823) (lf 25636356158) (lf 15369355310))) (node (node (node (lf 96217938927759) (lf 16241361010) (lf 96217938927759) (lf 96217938927759)) (lf 133053122248883) (lf 118761685827734) (lf 3342661)) (node (lf 50029859659795) (lf 102816283967642) (lf 133056612303075) (lf 3473779)) (node (lf 417827) (lf 5436416071) (lf 7047094321) (lf 95667980976156)) (node (lf 1417261) (lf 1712209) (lf 3244303) (lf 12214796342)))) (node (node (node (node (lf 2617319431) (lf 983107) (lf 2617319431) (lf 2617319431)) (lf 26941189316623) (lf 63227757764691) (lf 3162407)) (node (lf 1812127763) (lf 31339772796951) (lf 990912328639266970) (lf 3473751)) (node (lf 85837127663781805736230924) (lf 4228309023) (lf 1044962122311188646) (lf 3359103)) (node (lf 88859811120682653817520134) (lf 12175256455500821782594) (lf 2007157) (lf 117658348077086))) (node (node (node (lf 1663117) (lf 133055269191766) (lf 1663117) (lf 1663117)) (lf 3288719405) (lf 133055269994707) (lf 3277107)) (node (lf 30238650343447) (lf 31339772813337) (lf 121510666338460) (lf 3162467)) (node (lf 86441664369572064459407374) (lf 11953940565911115726914) (lf 59930565173323) (lf 117657408552976)) (node (lf 11342766217) (lf 6241787981) (lf 1693419988130267192) (lf 15435874339))) (node (node (node (lf 1171471) (lf 983141) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 16443416725) (lf 3178813)) (node (lf 10330320810210796666888) (lf 33539064422427) (lf 193520355475488) (lf 3539307)) (node (lf 18143888220177) (lf 56630687883271) (lf 7315742797) (lf 13825064984)) (node (lf 10994736881380184383522) (lf 12322848423588720623686) (lf 3227907) (lf 11677925422))) (node (node (lf 13892837519) (lf 4094074931) (lf 14564360392) (lf 3424585)) (node (lf 102815008792731) (lf 68723570860077) (lf 893029) (lf 3342709)) (node (lf 1417385) (lf 7047028745) (lf 202317119488048) (lf 113260167282716)) (node (lf 4094042157) (lf 5436465169) (lf 3522841) (lf 117660227125306)))) (node (node (node (node (lf 4764917767) (lf 13825253454) (lf 4764917767) (lf 4764917767)) (lf 11142112670088899674126) (lf 63228026216531) (lf 3162411)) (node (lf 5570256915) (lf 11437260579666835947542) (lf 6241869901) (lf 3391835)) (node (lf 8117414157133615939732) (lf 12685025441) (lf 8121032807) (lf 3473791)) (node (lf 127005875364007) (lf 13893214411) (lf 68727329415221) (lf 126454441230366))) (node (node (node (lf 1400987) (lf 15369715802) (lf 1400987) (lf 1400987)) (lf 3288670225) (lf 7852433491) (lf 3424567)) (node (lf 47832447000599) (lf 66524279136281) (lf 778327) (lf 3408231)) (node (lf 720663361889681550) (lf 1876173) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 15637815465) (lf 14027432139) (lf 68727329366077) (lf 1015843))) (node (node (node (lf 43433863553039) (lf 128658296356966) (lf 43433863553039) (lf 43433863553039)) (lf 92484965266054652776169490) (lf 1540282755446259734) (lf 3326271)) (node (lf 1269787) (lf 11584834534455803985946) (lf 1859683) (lf 3441009)) (node (lf 10625473221738958618640) (lf 118211393167559) (lf 8389501005) (lf 1875992)) (node (lf 12550774955) (lf 12322848423038629232654) (lf 3326211) (lf 113261912113206))) (node (node (lf 26939175854093) (lf 7852204085) (lf 52232909905995) (lf 3457357)) (node (lf 120409073885339) (lf 11658617006051033448476) (lf 1941733) (lf 3424633)) (node (lf 1876141) (lf 15638012103) (lf 64329148424243) (lf 15369207836)) (node (lf 11879686315) (lf 663625) (lf 3408159) (lf 126456320278586)))) (node (node (node (node (lf 22541666230281) (lf 133054732320846) (lf 22541666230281) (lf 22541666230281)) (lf 97318524477583) (lf 102157552558725185994768402) (lf 3457325)) (node (lf 46731190542357) (lf 101717107957911) (lf 8389369941) (lf 3318163)) (node (lf 1302559) (lf 1515681) (lf 8121032777) (lf 85771570872336)) (node (lf 1384489) (lf 129207314800843) (lf 112434528969722038816768052) (lf 10604216350))) (node (node (node (lf 42333143965709) (lf 14630715482) (lf 42333143965709) (lf 42333143965709)) (lf 11879702697) (lf 14832804051) (lf 3277113)) (node (lf 30238650327047) (lf 12416639157) (lf 6376087631) (lf 3211625)) (node (lf 87971601760398) (lf 47834058006599) (lf 129207851638955) (lf 9664692240)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 1711436585663037500) (lf 113261375242286))) (node (node (node (lf 9961593105863934074886) (lf 133056611369066) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 133602945179827) (lf 119311441649815) (lf 3195205)) (node (lf 32437539397651) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3539313)) (node (lf 10805813393) (lf 117661570236615) (lf 130307430383788) (lf 983064)) (node (lf 129205167055019) (lf 936862535504150670) (lf 3514795) (lf 15369420854))) (node (node (lf 6493974569610265067656) (lf 12148170901) (lf 12765570287955624935450) (lf 3457359)) (node (lf 14698373275) (lf 12685107357) (lf 1612345848116297766) (lf 3187075)) (node (lf 30239724216359) (lf 14027399305) (lf 1666395090623021106) (lf 10469965852)) (node (lf 12685025453) (lf 114912858316945) (lf 3522847) (lf 12483264570))))) (node (node (node (node (node (lf 548871) (lf 15435874371) (lf 548871) (lf 548871)) (lf 1433647) (lf 114912656949392) (lf 3260709)) (node (lf 7674638256168252833928) (lf 16443154581) (lf 990912328639266970) (lf 3359063)) (node (lf 85835946946058649289785356) (lf 4228341807) (lf 127008828350631) (lf 3441021)) (node (lf 56628540137479) (lf 50033081294923) (lf 134156727763122) (lf 102265185058846))) (node (node (node (lf 1171597) (lf 15369683030) (lf 1171597) (lf 1171597)) (lf 96768768655502) (lf 133605361361107) (lf 3211569)) (node (lf 30238247673875) (lf 101167352037526) (lf 121510733455517) (lf 3490145)) (node (lf 86441664369572614550798358) (lf 680003) (lf 1049465172316979368) (lf 102264245534736)) (node (lf 7046897705) (lf 5436448843) (lf 134705476960436) (lf 14362001443))) (node (node (node (lf 95118293082253) (lf 15705350250) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 14564368533) (lf 3473723)) (node (lf 14362591383) (lf 34638710399019) (lf 6241787937) (lf 3441003)) (node (lf 18144022437905) (lf 56630687948871) (lf 129207784521898) (lf 12214255640)) (node (lf 58827831894059) (lf 44535523139599) (lf 3162371) (lf 126455514972206))) (node (node (node (lf 113810124972175) (lf 1015928) (lf 113810124972175) (lf 113810124972175)) (lf 133053390684339) (lf 118211594469526) (lf 3162439)) (node (lf 50031738740763) (lf 1548349) (lf 1876069) (lf 3506547)) (node (lf 811043) (lf 7047028807) (lf 202317388120144) (lf 100066027552796)) (node (lf 3288703019) (lf 5436465229) (lf 3522833) (lf 12214829110)))) (node (node (node (node (lf 1543626759) (lf 1015875) (lf 1543626759) (lf 1543626759)) (lf 34637904994319) (lf 63228026200147) (lf 3211559)) (node (lf 3422740499) (lf 34638441930791) (lf 120410617757850) (lf 3490135)) (node (lf 121506840682637) (lf 4228243487) (lf 127558852591782) (lf 3383707)) (node (lf 100617059377319) (lf 12175328513094859710530) (lf 68727597867123) (lf 119857371365406))) (node (node (node (lf 1269903) (lf 14362280022) (lf 1269903) (lf 1269903)) (lf 3288719401) (lf 133055538430163) (lf 3309875)) (node (lf 47830836387863) (lf 66524279136309) (lf 121510666272924) (lf 3309923)) (node (lf 88521357615255) (lf 1679561) (lf 59930564976683) (lf 119856431841296)) (node (lf 15637749927) (lf 7315628109) (lf 206716307144760) (lf 15704342563))) (node (node (node (lf 43431850270727) (lf 1876088) (lf 43431850270727) (lf 43431850270727)) (lf 32439284424723) (lf 1761367) (lf 3244349)) (node (lf 10330428900450345598996) (lf 32439015923739) (lf 1585318752055590944) (lf 3285391)) (node (lf 2214830105) (lf 98530627489893313900199942) (lf 7315742765) (lf 14362001432)) (node (lf 102816082665643) (lf 100948774286038799349235726) (lf 3260675) (lf 11677958190))) (node (node (lf 13892968591) (lf 7852171315) (lf 1794139) (lf 3162443)) (node (lf 120407194837147) (lf 68723570860061) (lf 958565) (lf 3252619)) (node (lf 1482921) (lf 12101532530700077023240) (lf 1657384043480219696) (lf 117658213859356)) (node (lf 7315267629) (lf 5436465169) (lf 3244315) (lf 119859250413626)))) (node (node (node (node (lf 4765048839) (lf 15369617486) (lf 4765048839) (lf 4765048839)) (lf 11142112670088899641358) (lf 50033618214931) (lf 3244331)) (node (lf 5570453523) (lf 11437260579666835849238) (lf 8389369947) (lf 3440987)) (node (lf 8117414157133615939724) (lf 1548465) (lf 7047274569) (lf 3506559)) (node (lf 100067236446375) (lf 129207314784459) (lf 68727597867093) (lf 128653464518686))) (node (node (node (lf 1663131) (lf 126458467762266) (lf 1663131) (lf 1663131)) (lf 11215841098488869093392) (lf 7852499029) (lf 3473719)) (node (lf 30238650327059) (lf 66524279119897) (lf 778319) (lf 3424615)) (node (lf 720663361889681550) (lf 1876181) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 12416524425) (lf 14832738507) (lf 68727329235005) (lf 100067235512366))) (node (node (node (lf 25840603750407) (lf 133056342933606) (lf 25840603750407) (lf 25840603750407)) (lf 92487031301390908245950482) (lf 12617996332616565440534) (lf 3350935)) (node (lf 17044376608787) (lf 11584834533905444192282) (lf 63229100089443) (lf 3457393)) (node (lf 88521357631633) (lf 127007486189767) (lf 8389500973) (lf 15435874328)) (node (lf 129205167038635) (lf 114912858300615) (lf 3350935) (lf 117659958689846))) (node (node (lf 26940249612303) (lf 7852236853) (lf 50033349713947) (lf 3359055)) (node (lf 12550660251) (lf 11658900734476825231388) (lf 2007269) (lf 3449251)) (node (lf 1876149) (lf 13490512009) (lf 1666395641519816786) (lf 126454307012636)) (node (lf 12684992683) (lf 5436416017) (lf 3440927) (lf 128655343566906)))) (node (node (node (node (lf 40133852274697) (lf 13825409102) (lf 40133852274697) (lf 40133852274697)) (lf 792729753094504590) (lf 102158438002440724053245970) (lf 3359023)) (node (lf 10182981059645553156114) (lf 101717107859607) (lf 6241820701) (lf 3375457)) (node (lf 18144022454295) (lf 1450145) (lf 8121032745) (lf 86871082516496)) (node (lf 3288670247) (lf 14698537163) (lf 112434676543674628493180980) (lf 11677319203))) (node (node (node (lf 1207006483456327693) (lf 14630748250) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 11879702673) (lf 16443416787) (lf 3309881)) (node (lf 47830836371463) (lf 12416639145) (lf 6376087583) (lf 3309929)) (node (lf 87421510402190) (lf 56630151028807) (lf 129758144512202) (lf 10469212184)) (node (lf 1400875) (lf 14027432077) (lf 1711436585662906428) (lf 117659421818926))) (node (node (node (lf 10671497359) (lf 15704457322) (lf 10671497359) (lf 10671497359)) (lf 133603213615283) (lf 118211661586583) (lf 3227973)) (node (lf 50029725442067) (lf 103366643826842) (lf 133606435250403) (lf 3359091)) (node (lf 88521290514576) (lf 126457663258823) (lf 7315726417) (lf 1015832)) (node (lf 15772016811) (lf 114363102478478) (lf 3547567) (lf 126456051843126))) (node (node (lf 7674566190327676371080) (lf 16443154611) (lf 12765570287405265141786) (lf 3490127)) (node (lf 1286173) (lf 12685058205) (lf 1612345848116068390) (lf 3219847)) (node (lf 56628003282983) (lf 15638143177) (lf 134706483716275) (lf 10469998620)) (node (lf 15906250925) (lf 114912858284177) (lf 3244321) (lf 13825065027))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15704342595) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 26941189349415) (lf 1728595) (lf 3309861)) (node (lf 1812111379) (lf 1499191) (lf 120960977617050) (lf 3408215)) (node (lf 85837127537679366701088780) (lf 4228341791) (lf 127558852821190) (lf 3473789)) (node (lf 88858040197222780681601030) (lf 58829979623499) (lf 1099011914909499570) (lf 10603749406))) (node (node (node (lf 1269901) (lf 126458199326806) (lf 1269901) (lf 1269901)) (lf 96218677297294) (lf 133605361377491) (lf 3326257)) (node (lf 47830433718291) (lf 100617260679318) (lf 121510733389981) (lf 3514795)) (node (lf 86441664369572614550798350) (lf 811075) (lf 128108407095464) (lf 9664225296)) (node (lf 11879653543) (lf 6241755211) (lf 66528306077753) (lf 14630469667))) (node (node (node (lf 112710479126669) (lf 16241279077) (lf 112710479126669) (lf 112710479126669)) (lf 32439284441139) (lf 16443482325) (lf 3506491)) (node (lf 14362787991) (lf 34638710399003) (lf 193520355475536) (lf 3457387)) (node (lf 2214846489) (lf 47834057990151) (lf 1941613) (lf 12482723864)) (node (lf 10994520702001000833058) (lf 44535523106831) (lf 3187075) (lf 128654538260526))) (node (node (lf 113811198713999) (lf 1482805) (lf 14564376788) (lf 3211591)) (node (lf 10404224882845128286226) (lf 33539064504349) (lf 827491) (lf 3539315)) (node (lf 434221) (lf 7047094345) (lf 202317388120112) (lf 102265050841116)) (node (lf 4094009387) (lf 5436465225) (lf 3277077) (lf 12482797626)))) (node (node (node (node (lf 2617368583) (lf 117661569302606) (lf 2617368583) (lf 2617368583)) (lf 25841409253391) (lf 50033483997203) (lf 3309863)) (node (lf 5570224147) (lf 30239992635415) (lf 1810525) (lf 3539287)) (node (lf 6936696433977169445004) (lf 11732412989545260630046) (lf 127008761233574) (lf 3408255)) (node (lf 127005338443943) (lf 12175328519691929477186) (lf 66528306159701) (lf 10604027934))) (node (node (node (lf 1400975) (lf 14362312790) (lf 1400975) (lf 1400975)) (lf 3288719377) (lf 1744981) (lf 3359031)) (node (lf 30238247673863) (lf 31339772715033) (lf 121510263619740) (lf 3342691)) (node (lf 88521357615247) (lf 1745097) (lf 1630362445917470794) (lf 9664503824)) (node (lf 12416589993) (lf 7315496973) (lf 206716307046456) (lf 16241279011))) (node (node (node (lf 25840603766799) (lf 1015909) (lf 25840603766799) (lf 25840603766799)) (lf 63225878470707) (lf 1540282755446358086) (lf 3277117)) (node (lf 10330428900450345598984) (lf 11584834534455804051498) (lf 193520355377184) (lf 3375473)) (node (lf 2214830097) (lf 98531217785703672605851654) (lf 68726792478797) (lf 14630469656)) (node (lf 11745468587) (lf 12322848423588720623630) (lf 3285391) (lf 102266795671606))) (node (node (lf 113811198828687) (lf 4094107701) (lf 51133398278219) (lf 3244363)) (node (lf 12550643867) (lf 68723570810909) (lf 1876195) (lf 3375481)) (node (lf 1876137) (lf 14027399367) (lf 1990771) (lf 119857237147676)) (node (lf 7315365933) (lf 663629) (lf 3522845) (lf 12483076154)))) (node (node (node (node (lf 1122313) (lf 126457662455886) (lf 1122313) (lf 1122313)) (lf 11142112669538808283150) (lf 63227757748243) (lf 3309867)) (node (lf 15944596496403) (lf 11437260579116744491030) (lf 6241869853) (lf 3473755)) (node (lf 8117414155484147122316) (lf 1548449) (lf 7047274537) (lf 3539327)) (node (lf 126455515512999) (lf 14698520779) (lf 68727597867061) (lf 133051511095326))) (node (node (node (lf 1663147) (lf 128657491050586) (lf 1663147) (lf 1663147)) (lf 11879702701) (lf 6241820693) (lf 3522871)) (node (lf 47830836371475) (lf 66524279021593) (lf 778271) (lf 3457383)) (node (lf 87971601793174) (lf 125358554317000) (lf 130307900334283) (lf 133050571571216)) (node (lf 15637881001) (lf 15906480331) (lf 68726792364093) (lf 102266258800686))) (node (node (node (lf 43432789794823) (lf 15436021862) (lf 43432789794823) (lf 43432789794823)) (lf 92487031319405306755432466) (lf 119311441748167) (lf 3547567)) (node (lf 32437673631771) (lf 103916399583387) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 10805829789) (lf 127008023060679) (lf 130307900154029) (lf 15704342552)) (node (lf 15772000427) (lf 114912858267791) (lf 3449251) (lf 119858981978166))) (node (node (lf 26939175837705) (lf 12416622771) (lf 12765570287955625001034) (lf 3408207)) (node (lf 14698143899) (lf 12685107381) (lf 1892455) (lf 3473785)) (node (lf 125356406571176) (lf 14564335817) (lf 1666395641519816754) (lf 128653330300956)) (node (lf 11611234445) (lf 5436416017) (lf 3473695) (lf 133053390143546)))) (node (node (node (node (lf 110512261177481) (lf 13825441870) (lf 110512261177481) (lf 110512261177481)) (lf 96768768688294) (lf 102158438020455122562727954) (lf 3440943)) (node (lf 14228553877) (lf 100617327796375) (lf 8389369933) (lf 3408225)) (node (lf 18144022454287) (lf 103366442483872) (lf 7047028777) (lf 9663963152)) (node (lf 3825541159) (lf 15772278987) (lf 134706483601589) (lf 12214255651))) (node (node (node (lf 10537279629) (lf 15435874405) (lf 10537279629) (lf 10537279629)) (lf 11879686289) (lf 14295916693) (lf 3326265)) (node (lf 47832447049751) (lf 101717040857256) (lf 6376054863) (lf 3342697)) (node (lf 1318945) (lf 43435608825863) (lf 129758144512170) (lf 10603446296)) (node (lf 32438747504683) (lf 15906611405) (lf 1711436585126035516) (lf 119858445107246))) (node (node (node (lf 11745239183) (lf 15704490090) (lf 11745239183) (lf 11745239183)) (lf 133603213631667) (lf 118761685926086) (lf 3260741)) (node (lf 50031738724379) (lf 103366643761306) (lf 128658297356515) (lf 3391859)) (node (lf 319523) (lf 126458200129735) (lf 7315726385) (lf 86871887822876)) (node (lf 15772115115) (lf 114363102445710) (lf 3383707) (lf 128655075131446))) (node (node (lf 7674638247921714299016) (lf 12685090997) (lf 121510733439179) (lf 3162451)) (node (lf 33537319477275) (lf 12684992669) (lf 1612345298024710182) (lf 3375485)) (node (lf 30239724199943) (lf 14564270217) (lf 133605898215603) (lf 10603487262)) (node (lf 15906349229) (lf 114912791199944) (lf 3178789) (lf 14362001475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2a433c42708bd 0x21ae1f48869896a 0x21b6190832709f1 0x21be0af816509f5) (w 0xf72438c377066d 0x84a439c3e106de 0x1c343584875809e 0x21e638685f090ef)) (q (w 0xf7230fc6f50c3d 0x34c16e487b87f6 0x21fe37a86f290fb 0x220637986f50da5) (w 0x141a441c37708d5 0x1c3430e488589ba 0x221e37a86a08c3b 0x222e26788898de6))) (q (q (w 0x144c2d4488d8b5a 0x20d407287f2911f 0x224e43c869c9123 0x1c542e148958252) (w 0x17e444cc5db112f 0x170a44ec1291137 0x1bbc44fc5df0e16 0x228e38686ee9143)) (q (w 0x1c2a452c70d0d39 0x170c453c69d0e1a 0x1bba455c4cf1153 0x223c27c88ad90ee) (w 0x1c3432048af8a26 0x22c61fc87328c83 0x1ada459c3f90e39 0x22de27f88b58bb2)))) (q (q (q (w 0x223a45cc1a90545 0x228c31748bb9142 0x22fe1cd8482917b 0x149a460c8a10b55) (w 0x109c24148c3835a 0x231e1d98870918b 0x1c3436748c987be 0x15ac466c70b1197)) (q (w 0xcda467c5130b86 0xd7a468c3fb07fa 0x17ea469c3e110e6 0x76c11345fb8bba) (w 0x235e0c0821091ab 0xb6a46cc61d0d9d 0x22842d648db84be 0x188436b85f69143))) (q (q (w 0x237e19c83de91bb 0x23863c081db0f09 0xa8a471c3fd07bd 0x54426748e58142) (w 0x12cc41048e787f2 0x39409348e98962 0x232646483e091d7 0x23b625884b70f19)) (q (w 0x20d2477c1c50425 0x18a2478c82106b2 0x9542ff86298df6 0x30409e48f382d2) (w 0x1184221858091eb 0x140c29248f78846 0xa042d2450386e6 0x165c17485ba8a4b))))) (q (q (q (q (w 0x8b428e856691f3 0xdbc1bb846291f7 0x23fe46586b091fb 0x144c27e89018aca) (w 0x22042b349038a92 0x24162a485130b5e 0x88c483c0310a81 0x51c05581289213)) (q (w 0x9dc130490b8616 0x243e18d813a921b 0x17c42ef869d0999 0x231a488c1290be3) (w 0x64c28448c78872 0x1c04381869e9227 0x245e0378138922b 0x1f3248cc0690f69))) (q (q (w 0x177c37f491b80d2 0x247e35386a4923b 0xa5a33dc6d70cf5 0x1a9c33e4921859a) (w 0x248e2eb86328cfb 0x1a42492c3030f09 0x24a634e89278e1a 0x1fb2495c7030c85)) (q (w 0x1bfa496c0ef01e2 0x1754331492f924e 0x24ce304832b1263 0x170a49ac35907b1) (w 0x1ac40849378e22 0x24ee2ec86209273 0x1ef249ec61d0dfd 0x1304407493f8966)))) (q (q (q (w 0x12fc3c549418f12 0x20f24a0c9410986 0x1c3431749438962 0x251645e82948c5f) (w 0x1a224a3c24505a1 0x17d62fa89498dea 0x1c34342494b88a6 0x1b6a4a7c6ef129b)) (q (w 0x1c4a36dc56b0bba 0x170c31089518dae 0x188a4a9c2150c43 0x73c11149558bba) (w 0x25664a6869c92af 0x1c0c380495b88a6 0x176e2ed85f892bb 0x17e607a806b0271))) (q (q (w 0x1f344afc23702ed 0x173c315496190a2 0x1f322e7c60504ae 0x5da315c9610476) (w 0x19641954961904a 0x2596428817692c7 0x17560b485d50c11 0x1222304c06d044d)) (q (w 0x1a409c4967873a 0x13bc27a858292d3 0x123422e83e092d7 0xb7401982da92db) (w 0x85430e869c92df 0x25ce25987ea92e3 0x25d603580690f75 0x3d44bbc0690279)))))) (q (q (q (q (q (w 0x25ee0ed854092f3 0x18c24bec06f0279 0x25fe14b82d11256 0x1d524c0c91509a1) (w 0x12d43a5498389aa 0x261e18d8136930b 0x14fa4c4c24505b9 0x12cc266498b89ba)) (q (w 0x263e3868674931b 0x264e1e889918d3a 0x1a1c4cac7030d25 0x266626e8588932f) (w 0x17da4cdc35307bd 0x22d4345499d8cf6 0x18ca4cfc45309fa 0xc41ec461f8c3e))) (q (q (w 0x252c094463387be 0x1e0418387b69297 0xc3418287849343 0xe7424149a19342) (w 0x26960c9850c9347 0x20d24d3c193044d 0x26ae42a89a98826 0x1e4c4d6c51309f9)) (q (w 0x26bc47f856a935f 0x1e2a47fc7930a26 0x1e4a4d7c4b3096e 0x13543ca49b1896e) (w 0x12dc4dac7971367 0x26e625b8790936f 0x160247fc8ff0f31 0x88a4ddc4ef09ea)))) (q (q (q (w 0x4a24dec06d03b2 0x2376186821511ba 0xb6a4dfc6a70e29 0x1b524e0c2f704b2) (w 0xeec2ad49c38bb2 0xcc420249c589e6 0x16342d649c7865e 0x272e38686c09393)) (q (w 0x27362b288810b5d 0x273e17681c505a5 0x27460b58171057d 0x274e1c184070919) (w 0x1b824eac8d90acd 0xbc03d49d78dea 0x232c36049d98052 0x277638686dc93b7))) (q (q (w 0x277e2b289db0a61 0x20d2373c5dd0dcd 0x1b3a4f0c7d70302 0x247436e49e393ba) (w 0x247644484d08dbb 0x14ca4f2c6ef0b5d 0x1c124edc56913b6 0x175e37985bd0bae)) (q (w 0xb724f3c3e307bd 0x1bc213fc27704fe 0x187c10b49e992ba 0x27ae37d85c48c3f) (w 0x27b60b480070bfe 0x16343cc49ef8382 0x1b7e38186de93e3 0x27ce2bb89dd0ddd))))) (q (q (q (q (w 0x1e6a4fac1c5042d 0x171400349f193e2 0x55c09c45c58b8e 0x177c36085308b8f) (w 0x1b064ae86d08bbf 0x16342bc49f78b7e 0xa5445e85ae93f3 0x27f621d84ae93f7)) (q (w 0x27fe3fc81c50f95 0x1f4a500c4b51035 0x12d440e4a03896a 0x281e25a881e940b) (w 0x282625884b51021 0x1922505c1810529 0x151c2df45dd8bba 0x283615985ac8c93))) (q (q (w 0x60427f491d923a 0x138627784e0941f 0xb44508c6410dfd 0x285625185b89427) (w 0x15122ecc5d90c69 0x285e0198635806a 0x151250cc39b07c1 0x203a50dc02f0062)) (q (w 0x23a41cd8a1d8966 0x22242d74a1f896a 0x15aa511c4d11443 0x16ba512c3f9045e) (w 0x232c33a4a278a26 0x12d425b87889197 0x28ae476839b1453 0x28b60bc81bd044d)))) (q (q (q (w 0x1d2a517c1db0445 0xfe42b54a318566 0x28d6159874c9467 0x1e0a51bc04b0425) (w 0x93c2bd4a39896e 0xcc01781389477 0x28fe07b848c947b 0x17fa50ec4b51439)) (q (w 0x29060b4867f0df6 0x1e52521c4b70f01 0x1b5c3634a45896e 0x7d40fd82228d8f) (w 0x291e0d3822283eb 0x1b0a2ecc5d90d6d 0x1bd436246c38e06 0x177416746e18dc2))) (q (q (w 0x236646c82129493 0x1fa2525c06b1405 0x12c449c4a4d896a 0x1fb249cca090786) (w 0x12c441a4a4f8962 0x294e258883694a3 0x261252ac4b5102d 0x19fa4c2ca050566)) (q (w 0x288a33fc6590df6 0x19b2511c3f90a26 0xe2c32c866d8df6 0x163440f4a578656) (w 0x296e1cd848c94b3 0x16fa52ec2290ad1 0x25343674a5f8a92 0x11841b8835c94c3))))))) (q (q (q (q (q (q (w 0x109c2464a6388ca 0x299e2a4856894cb 0x852534c6f50d69 0x22e40cb49d593aa) (w 0x29ae1ac83e09173 0x4e2536c02d07b9 0xcda537c2230066 0x23f42308a718882)) (q (w 0x1bc1ee4a738772 0x18dc373857a94eb 0x19d2373c29709aa 0xed424348a39146) (w 0x231e463846294ef 0x29e6221837f066d 0x14ca53dc1dd044d 0x24f42df4a7d8d8e))) (q (q (w 0x17040e285490426 0x29fe03783e0927b 0xa9a311c6db0c45 0x8c03e46db9172) (w 0x22e602e80810482 0xcac00389eb0cb1 0x25c00e801913d7 0x52c06680cf0136)) (q (w 0x91c12689ec8297 0x2a0e14185a49503 0x160a542c05d0271 0x97c1714a8789a6) (w 0x2a2e17c82de9513 0x1ef2499c93302d1 0x1efa546c7bb097e 0x137a547c7bd0972)))) (q (q (q (w 0x7c19b44df89de 0x12d440c401f82de 0x2a4e25a87ba9523 0x12ae25583310959) (w 0x1b62256c3f9099d 0x109c2304a958d4e 0x2a662238580952f 0xf6254dc425090e)) (q (w 0x173c0b44a9d8736 0x2a7e11e82228b9f 0x1232550c8930995 0x2b40924a7794ee) (w 0x97c2c44aa38982 0x2a9e28284e0954b 0x2282554c7030be5 0x22a42654aab8b1a))) (q (q (w 0x2abe4ca870e955b 0x1254558c5c308ee 0xadc0674ab38962 0xdbc2864ab58036) (w 0xd42414ab786f2 0x131a55dc4871573 0x2af61f483cf1322 0x8a55fc5490a5d)) (q (w 0x6d60da8ac186ea 0x2b0e2298959099d 0x2b1607283070249 0x2b14349caa90d25) (w 0x27aa554c0e508f6 0x11ea563c4150812 0xb6a564c38901b2 0x133a565c27d0506))))) (q (q (q (q (w 0x35c0924acd9126 0x222c2d74acf860e 0x8c042488b8a26 0x2b4e1ac846495a3) (w 0x89a56ac49508f5 0xd45364a47948e 0x11e449484ca94db 0x174c32a867095af)) (q (w 0x1a9256cc007071a 0x97c2c14a95952a 0x14541f9856495b7 0x554075813895bb) (w 0x3b409c4adf80ca 0x2b8e0a3874295c3 0x2b9626789910795 0x2b9e14082770b09))) (q (q (w 0x221e34488870995 0x492574c30b1151 0xfa42b24aeb959a 0x1e04074876295db) (w 0x2a22577c147029a 0xf9c2674a8983be 0x1a741fa84ce95e3 0x1c2c249870d0656)) (q (w 0x195433185c3155a 0x2f405b80070ba6 0x2bce3e0879d0f72 0x4ce02e81590265) (w 0x2bd635684db09f1 0x114c2e189bf0d19 0x2bde44d8ac4937f 0x2ab257cc70f0b85)))) (q (q (q (w 0x268457b4afb8946 0x2ab257ec7810f6e 0x1c0c3874aff892a 0x2c0e2e18b018e02) (w 0x198c1954b058b72 0x32606487428cc7 0x16b4583c4cb08a6 0x1c0c378869f0d0e)) (q (w 0x1f3424a85b90e02 0xc2c3da46878b16 0x2a9426988ae9613 0x12f40a38afc954b) (w 0x1f145528b0b8f02 0xce405080c10e86 0x162c221845f08c2 0x226434c4aa58f96))) (q (q (w 0x124c56c847d1133 0x1954341841d15ae 0x2a405180070ba6 0x1ee43a18b0b028e) (w 0x113421785290f3a 0x1e0407289a10962 0x5642024b0d8f6e 0x1ac060813b07ba)) (q (w 0x2c361e18331161a 0x13e42e189510d6d 0x97c58649518a26 0x2a962b78aa50b0a) (w 0x1c0c3788a0d0e85 0x151c24a85b90e02 0x2c363e6858b0f6a 0x144c27c88ad0b5d)))))) (q (q (q (q (q (w 0x1ac09e4b0f8f8a 0x119419c8b0e9623 0x1ac1f04b138566 0x2c4c22d80c3162b) (w 0x160426987b50e86 0x1c4c2e14b13961a 0x25464a887c4962f 0x1ed43a182b3161d)) (q (w 0x134c589845f0672 0x2a943e58b0d0b02 0x240427c4aa58f7e 0x131c48a85b89203) (w 0x2c362c587cd092a 0x1c840a48ae9099d 0x2ba61f1878100c2 0x2ba4589c0650809))) (q (q (w 0x2bcc57e4ae98f6a 0x1e044d087210292 0x2ba412f897500c2 0xf0c21783310b0a) (w 0x151c1f18b0d0f7a 0x2a3c1af83d907c2 0x27324bac7bf154a 0x1ed4159851307d2)) (q (w 0x2c2a4e6c7430a8e 0x1f2c4e6825f0182 0x28422185850e86 0x27363e2846508be) (w 0x229638588a5098d 0x2a3e28983e91201 0x26fa346c6a70d19 0x16fa4dfc0bf0616)))) (q (q (q (w 0x2a3a552c5c31602 0xd14343858109a6 0x1ef4343c5470976 0x1eec1ae89cd0f96) (w 0x25d63e287bf12ea 0x170c16a85dd0e2d 0xb4450885be939b 0x3ec3db89a105da)) (q (w 0x1d8c06980f7048a 0x111c3e6858501e2 0x25d42468483091e 0xe7c1ae49758a8e) (w 0xe7c3dd4ae988be 0x1f143e5868715e7 0x2ba41d087bd0f7e 0x25d429b85810886))) (q (q (w 0x1a1e09b87808a6f 0x1c5c31bc6570c6d 0xacc4bac5c30526 0x1bc44474afd8166) (w 0x12542dc87010e06 0x2c063e687cb0b16 0x1a9435387090b7d 0xb42586c4cb1617)) (q (w 0x2a542634b1985da 0x156a58ec5651637 0x19dc4354b1f83f2 0x12542dc87010e06) (w 0x2c7c2a283830a8e 0x117c19c83590f76 0x110c2c587c30662 0x14dc26e85810f9a))))) (q (q (q (q (w 0x141c1cf835a8cef 0x5ac0fc85270a8a 0xa5a590c4dd163f 0x2c842ad4b238c6e) (w 0x1f0c19887bf0cee 0x2ae454d46778a6e 0x13742c084470cee 0xd7422f45378a6e)) (q (w 0x8a404087208cef 0x1d60258075027e 0x16042c4827d0b49 0x1e02590c7c31573) (w 0xfe4185872100ca 0x1b3c38985650b86 0x1ac435b870d0dae 0xce43e5851309f2))) (q (q (w 0x1f143da83d907ba 0x1f2c2898b1c964b 0x2c943dd83e9164f 0xd7c1ec4b258f8a) (w 0x133444981269653 0x1c8407283f90292 0x1ac03087811342 0x1edc25883dd0096)) (q (w 0x12c459387c49657 0x97c59587bb07d2 0x134c24a84b1164a 0x1edc56585a4964b) (w 0x1f0c3da85c30606 0x2cac5368a88964f 0x159428987ca965b 0x2c9c59687bb07d2)))) (q (q (q (w 0x1c04381870f0da2 0x2c942c2858b0b72 0xedc2a38b210a72 0x125425887c50776) (w 0x1f0c29b83370f9a 0x1c060cb82a08a73 0x2684185825f0f69 0xa840b681968e1f)) (q (w 0x14e424187be9643 0x14dc19b83bf076e 0x137455c45398f86 0x1f0c29b8539164b) (w 0x14e649484cc8a6f 0x18439083f91639 0xeec258854707ba 0x1f1428987cd092a))) (q (q (w 0x1eec1f48b1c964f 0x144c2588547164e 0x1f3424a87c50f96 0x1594530844e964f) (w 0x133a530c3e9068a 0x1a8c2d784510192 0x1b5436b86f70d16 0x1eec59483e30aca)) (q (w 0xcdc21187bd14c2 0x1f0c3e58513164e 0x1f1429b84070a8e 0x44c3b140c98962) (w 0x4fc17280d301fe 0x144c5308af281ff 0x12c420385470f96 0xedc19b84230f7a)))))))) (q (q (q (q (q (q (q (w 0x3243e285370f86 0x15a403a83d08193 0x1a743678679099e 0x1a14344870d0dea) (w 0x1d61f484b3089e 0x1d233cc0bf0249 0x2ca43dd8345080e 0xcdc1db83bb0782)) (q (w 0x109c3de87c3084a 0x1f1429b80c90f7e 0x23342e140758a8e 0x1aac37d86588193) (w 0x144c27c43c18656 0x1a844a484508cb3 0x233615e82a08d13 0x29862a280330911))) (q (q (w 0x109419b83b7077e 0x19741954af389ba 0x1edc16385c28cbb 0x1a440ef85bf08f2) (w 0x1a9c38687150e12 0xfa426386a50d3a 0x101c21489350f76 0x13742a284b108da)) (q (w 0x982163c7cd092a 0xb1a348c19103be 0x1f0c19b83b70776 0xb1e03a85370a8e) (w 0x5dc284825b0329 0x1a442844b278a4e 0x131a348c16d09ba 0x2cac38683e30d3a)))) (q (q (q (w 0xce422781df0d0a 0x2c9c34881ad0a1e 0x13742a284b10f86 0x2cb61ad85069657) (w 0xfa458e8b2f8a22 0xe7c5954b318f76 0x12c420385471662 0x2c7c21e85830f7a)) (q (w 0x137429b82c70846 0x133a595c7c300ea 0xf8c088869d027e 0xf7401980290e1a) (w 0xce4227802f0d0a 0x151434881ad0a1e 0x1374593839f09ba 0x1b5c345844e8d23))) (q (q (w 0x159428786d50672 0x2cb42888527035a 0x1d8c34887bb07d2 0x160c58f8b2b092e) (w 0x10fc21e843b0f7a 0x151c3e182c70846 0x1d426e8537080e 0x230c28742c78962)) (q (w 0x2bcc3df443f8a0e 0x1f0c03a8537058e 0x190c3818af880eb 0x2ca229bc2d3058f) (w 0x150a321c3e30706 0x39416a43998732 0x150e1c88b2885ab 0x174428a869b15e9))))) (q (q (q (q (w 0x10540068007158e 0x1a141e8844f08a6 0x1a9c38686b90cea 0x12cc26386a50d3a) (w 0x1eda33ac3e9068a 0x117a342c30303be 0x13e419c869188d6 0x170c38886f50d6a)) (q (w 0x14f426985410d0a 0x1d43e183370722 0x1ad60ef89a08d0b 0x118236ac3f90e41) (w 0x1ad4060870388d6 0x1adc36b87130b86 0x1ed4348833909f2 0x1f2c28984b10d0a))) (q (q (w 0xe4429e84d30a82 0x1a1603a87c3066e 0x1a143df803314ed 0xcdc03a83910a82) (w 0x198419546858f86 0x13e434d833d0cc3 0x16040b484d30c0e 0x162c2ca85970342)) (q (w 0x1b6444785af0ad6 0x1a9435386f90d72 0x144c58e84c70aaa 0xe54241469187d2) (w 0x1a4424784950f7e 0x1ee434287bb1526 0xe8c3e287c10f3a 0x1a163e587c3066e)))) (q (q (q (w 0x160235ac4bd0b85 0x24c4308471189a6 0xa340cf81870656 0x13ec2ca83410696) (w 0x223c2d785c309f2 0x1a9c37c87150d72 0x2ca41f184c70d4a 0x125434887bb0722)) (q (w 0xe8c3e0879d0f72 0x12e43e287cb0a26 0x2ae426983370f7a 0x1a42352c6850f86) (w 0xee459487bb151a 0x1efc1ca8483091e 0x1e743dc86850d4a 0xcdc1d187c50f82))) (q (q (w 0x1a163e687cb0f86 0x131a352c8890b51 0x22942e146b98b62 0xf3c4c884cc8e27) (w 0x19fe33f832a8e2b 0x1a62452c993099d 0x110424146998d4e 0x24c607d848c9187)) (q (w 0x34c16c89cd0f6d 0x9142a0848d037a 0x2a3605f82929327 0x19d2574cae90a79) (w 0x1f1233ac4950aa6 0x228c4474af39176 0x154c58e48a390d6 0xe0c5638ab295eb)))))) (q (q (q (q (q (w 0x131c1f183ef1652 0xd2c385870d0d3a 0x1ee44a885c30682 0x1ef43e287c10f3a) (w 0x19d4547470b892a 0x1f2c3e0879d0f72 0x1e024a8c7bd068a 0xc0c3db470f8e1e)) (q (w 0x1f142b78950963f 0x1a743458b0692a3 0x1ac435b870d0dae 0x1f142898b0f09f2) (w 0x2ca458983e08d6f 0x1adc19c839f160f 0x1a14198870b0e1e 0x14a44a887bb092a))) (q (q (w 0x1ef42c2858109a6 0x14f2385c7cd0f96 0x2c4e29f8951806e 0x1e743dc86750f75) (w 0x16f233ac5290f82 0x1c142658ad501fe 0x3fe24a86a10d2a 0x1a5637a86f3111d)) (q (w 0x1a8407f8643098d 0x2c0433a8695092a 0x162c22584470f9a 0x1f2c342856f0e16) (w 0xb4207fc7bd0f8a 0x15f457442c7858e 0x190e32c87c48afb 0x144c34883e915e9)))) (q (q (q (w 0x2bbc09987208ceb 0x30434e84cb11ce 0xacc35887b50e1a 0x2c52348cb0f0c86) (w 0x1a463488339073e 0x1e04387814715fd 0x1ee433a87bb0d22 0x1f143e587c10f3a)) (q (w 0x16142698743092a 0x1e02348c0ff0b02 0x22bc3e246959612 0x117c2c4833909a6) (w 0x1a442c584430afa 0x3fc3e5868500ea 0x16c445740ff8f9a 0x15f61a28675151e))) (q (q (w 0x1c3c35b8339160d 0x22fc1cd848f1326 0x1e743dc857d0f76 0x1f1419880750f82) (w 0x1ef42c084d30b0a 0x1a143e580ff0f7e 0xd14451457d8f9a 0x120c45f83830f76)) (q (w 0x1a142be858b088e 0x3fc3df87c50f96 0x22fc33b457d8f7a 0x11041d084828ceb) (w 0x3fc3df857d0cee 0x26844c946918d0a 0x150424682d901ee 0x1efc03a86910736))))) (q (q (q (q (w 0x19d216cc58501fe 0x15f416c8443088e 0x3fe34280ff0f7e 0x12c43df839b147d) (w 0x3fe07f8a931486 0x125435a88a70999 0x170c557847885b3 0x19d617d82dc8afb)) (q (w 0x117a342c3450795 0x13744a8469186b2 0x1d407f86b19316 0x1ad60bc84fa81ff) (w 0x1ade09b802d0275 0x140a2d0c4f50b41 0x13d42d1450389e2 0x149627a85248b47))) (q (q (w 0x148a2d2c4f50b49 0x13c4293452389e2 0x156e279855a8a4f 0x23b22acc4f30ab1) (w 0x13d453c46f39272 0x1c362238a828e17 0x16720e4c1610391 0xc841a8459d89da)) (q (w 0xe3e191838e86a3 0xe2a1c6c3230719 0x5840e5438b8646 0x148627485208397) (w 0x95a2cdc4ed0b35 0x58c12a425782c6 0x94e0b1825284ab 0x107a0c3c15f030d)))) (q (q (q (w 0xc9420d441f864a 0x1076192841c8837 0x62a0e3c161038d 0x57c0c4418b82be) (w 0xd3e190834e8313 0x13621a6c3210699 0x59426b44d982ca 0x136e0b284da89af)) (q (w 0x28e2387c4b71215 0x12f456248a39496 0x22be0348a7a914f 0x20b2485c4b115a9) (w 0xc2c33c4939946a 0x23ce0b188f28cf3 0x25fa4a8c32315b1 0x5844f7497f8606))) (q (q (w 0x264e2598ac29317 0x2bfa4f7c4b515c9 0xc945634a358962 0x28fe25b8aea9473) (w 0xb62525c4b115ad 0x51445342d9896e 0x17462e88006828b 0x1a2e9c5d3000d)) (q (w 0x172c00345c98b92 0x1e2e680068b97 0x5a22e6c5ff02d1 0x180c0b445ff8c02) (w 0x180e30281688c03 0x7c20b4c60702d1 0x194c18741f18c36 0x181632d832a861f))))))) (q (q (q (q (q (q (w 0xdb2195c65f0655 0x19cc1d8436d8cd6 0x170e38b85c28763 0x7c21b6c6f506d9) (w 0x1b5c1d841f18dae 0x17a635385e88763 0x17aa2f2c6570bc9 0x195c2f745eb8cae)) (q (w 0x181e37d86aa8bdf 0x182a30dc6fb0cc9 0x1bec309460b8df6 0x172637e85c88c27) (w 0x18122ffc6fd0bfd 0x1bb42e546058dfa 0x180637686008b97 0x1a329c6ed0cb9))) (q (q (w 0x1b3430140078d9a 0xcae366832a8c07 0x19822e8c69b0ba1 0x19542f046578d36) (w 0x184632a86108bc3 0x189a30cc6550c31 0x195431f46278caa 0x174e32a85d28c7f)) (q (w 0x1362187c655061d 0xc9c26b44d9864e 0x136e19384da89af 0x135a26cc4e709b1) (w 0x139c26d44d789ce 0x138e27784e289b7 0x1c32281c1ad0a05 0x130433c465589ea)))) (q (q (q (w 0x197618289ce8cb7 0x2aa232fc4b51579 0x13044df4661897a 0x19ae2d885648ccb) (w 0x1a12339c33907b1 0x37c58c46798712 0xc0c06087b48d0b 0x1a9e1c48ab08d37)) (q (w 0x18b2355c0c90ad1 0x253c22846cd8ba2 0x10ec54c46d78b5a 0x160c21e85888ddb) (w 0x1bee09387808deb 0x1f1c55f86c7162d 0x2f405b85d28dfb 0x11ea38bc1290e1b))) (q (q (w 0x126406f85bf125e 0x3242b2492f85da 0x253e24c8ac88193 0xf3a388c4070e21) (w 0x16942c249bf80a2 0x29e62c58ada939f 0x1432541c4070b09 0x4d2547c51102f2)) (q (w 0x226c09241358142 0x1f1c2a48aa49137 0x1aae2a486aa9533 0x121a552c40708a1) (w 0x1144554c0d3080e 0x1341a483d0955f 0x1ace4ae86b28693 0x268236bc0b30dad))))) (q (q (q (q (w 0x14ac2dc469b8d36 0x2ac64ae84770aea 0xf2a34dc69b0f6d 0x14f255ec5651196) (w 0x7e42ad4ac38a8e 0x14f4563c545158b 0x1a441ea84e11593 0x2cc2284ad588be)) (q (w 0x14740f5893295af 0x15a42dd88f90a36 0x2b6636786ff0aca 0x1b5a472c24511c9) (w 0x175c2d646d78566 0x1af632b86bc8baf 0x237a572c39b0911 0x121a46fc4530096))) (q (q (w 0x108455d4ae9806a 0x15542a9893295d7 0x2bd62a4856495df 0x11e2564c39b1591) (w 0x262257fc0d90932 0xca420e498981a6 0x2c063e181768653 0xd4220ec67f0839)) (q (w 0x5e4284467f8022 0xfa43894b078a22 0x2c3e198846a9613 0x14742b581a10b55) (w 0x2c9e2a485b89633 0x11dc19c840708bd 0x10b422f4b2990d6 0x2cb626b85769657)))) (q (q (q (w 0x19fe1e7867f0795 0x14f2598c5950b71 0x9cc2ce4b3389ba 0x1f322cec5a90b5e) (w 0xf2a59acb09092a 0x107a59bc3ab074e 0x107e2278453011e 0x122259cc0ed0911)) (q (w 0x2cf60788b3b8742 0x1a0407f83610655 0x1f04227841f080e 0x122220fc7c90f72) (w 0x2d0609c8b3f8062 0x2d0e2b481eb0b75 0x15dc13481690aaa 0x146c32b86ad09ae))) (q (q (w 0x16345558b190b52 0x257449b887f13ae 0x2c6658b89c315f2 0x15945a2c5b10b51) (w 0x107c19c8884968f 0x1f042948b190f92 0x24dc4a4879d0f72 0x7ac1794b498f8a)) (q (w 0x2aac2dd8ad904de 0x23e40e34ad98b1a 0x136429881e502d2 0x1f1c2a4856915b2) (w 0x1e743dc87c11692 0x2be44ae86c3113e 0x144c3568b171386 0x194c32b86150c9a)))))) (q (q (q (q (q (w 0x2d1c288851d0a36 0x1f04251849f0936 0x270c49b887f0f72 0x1d0a5a3c3e9162e) (w 0x2d1c3e64b49829a 0x2d1e59a87cb0f7a 0x12225a5c6ad09ad 0x109c55d4b4d81e2)) (q (w 0x2b642b44b4f891e 0x2c6432985490c9a 0x16a41f4888f0a36 0x126c5a787c90b1a) (w 0x1ee43e084a3093e 0x2cd43df87cb0f3a 0x24dc43f889f168e 0x2c5c4e18af912ba))) (q (q (w 0xdc42354ad98f9a 0x1afe2ea86be9633 0x2cd653280f1095d 0x132a56ccad91611) (w 0x2d1e2de8915922a 0x1f0c592832f01fd 0xcb41978b3496a3 0x2cd621380ff0742)) (q (w 0x1d8a593c58d164d 0x3c45324b499692 0x7e4196855a96a7 0x1374599854500ea) (w 0x143c1b9850896ab 0x1a2634484ca96af 0x2c862d285251641 0x98a141c2830b49)))) (q (q (q (w 0xb8c16f8b5984f2 0x17c62f8812496b7 0x77c5aec0ef05bd 0x1614069894696bf) (w 0xd142274b61890e 0xbe40ea82de96c7 0x2d9e2a9856496cb 0x2da619783571655)) (q (w 0x2dae12284070af1 0x15d25b6c3830911 0x97c1504b6f89ae 0x2dce24f866296e3) (w 0x2dd625384a5066d 0x14f42a283bf1589 0x2dde45484cc958b 0x2d0235ec6bd0a41))) (q (q (w 0x13325a0c0ed02aa 0x2c2e25182ed1616 0x14225bcc04b0271 0x9dc1324b7b832a) (w 0x21c25bec2a7054a 0x2d32438c4410772 0x98c16d4b7f872e 0x51c05689929703)) (q (w 0x173430981c69707 0x24dc4eb85748c27 0x2e1e2888506970b 0x11ea561c3831585) (w 0x2d8a5c4c4cb1252 0x152458e4b638826 0x249c5944b8b87d2 0x2ac0924b29931e))))) (q (q (q (q (w 0x2e3e1e084d8971b 0x2bd25c8c3b9066d 0xf0426d4b9387d2 0x2e5e2148580972b) (w 0x11e25ccc25f0e01 0x181c2e64b9b8246 0x19ca5cfc4db173b 0x55409c46738706)) (q (w 0x19cc23b4ba180ca 0x19ce4a68927089e 0x28408e80d30d0d 0x1a3434c845108f2) (w 0xf8c3894687827e 0x2e961ac85069747 0x3b45d3c0650271 0x5443c087630e42))) (q (q (w 0x1d0c09f8147029a 0x225c3438aac9753 0x1bea5d5c4130d0f 0x101c24680d301ee) (w 0xf7419c804b089e 0x17fc31246fb87b2 0x258c336838c975b 0x111c21e88be975f)) (q (w 0x2ec603083dc887b 0x2ece1fc814f0999 0xd6449a803107bd 0x2ede1f18b76976b) (w 0x2ee61fc8bb10e41 0x12225ddca950ad1 0x9242bb4bbd96ea 0xbc1ee4bbf8b26)))) (q (q (q (w 0x1eea5e0c39f0a8a 0x2f0e5d18ad9176a 0x1f243e6858d15e5 0x2f025e2c7cb1786) (w 0x2ee43894bc7938a 0x12225dccad90f76 0x2ee25e4c39b14da 0x1f245d587bf0736)) (q (w 0x2e8c3de8ad90f76 0xe7449a4bab978a 0x2f162c685bc9773 0x10fa5e5c37d087d) (w 0x2c9c3e64bcd86f2 0x2f3e3e3889f0dfe 0x1f2a444c8890995 0x2eae3e48bab179e))) (q (q (w 0x4a25e7c6050ccd 0x104c3394bd1817e 0x2ea65d487be8ce7 0x2acc030838307b9) (w 0x18cc1a980ff080e 0x2afc388847681ff 0xd3e008834e97a7 0x131a1dac3b514e1)) (q (w 0x101c3434bd587c6 0x1e025a8c7bd16a2 0xce40328453017a 0xe0c1ec83dd0ba6) (w 0x162c390866317a6 0xf8c1fc83ef07e6 0x1a6436184c70b72 0x105434e86ff0d1a))))))))) (q (q (q (q (q (q (q (q (w 0x227c44b8af90812 0x2d443e385490d0e 0x1f343ce87b90f82 0x2d463de8ad90f76) (w 0x1bf25aac39b16a9 0x181c33684d90716 0xfbc1f9859512c6 0x1a7437f84c70b72)) (q (w 0x2d543e38549113e 0x13dc5e18b510f7e 0x2b643dd87b90f82 0x2eac3e587cd0ade) (w 0x7ac0d082348cdb 0x1f1c54c85490ace 0x1c8433180ff0c4e 0xf8c1fc83ef07e6))) (q (q (w 0x1b3c37784c70b5e 0x2bcc44f85950d3a 0x2b643dd87b90f82 0x22fa07fc7c50a26) (w 0x2bca313c427166a 0x189c26f85810b16 0x1eec07f87bf084e 0x2eac3e587cd15b2)) (q (w 0x7ac2b340ff8cda 0x67c57781690b7e 0xfbc1f984fb0cae 0x160426385af09a6) (w 0x1b3c37786ff14d2 0x10242c585970d3a 0x2bcc44f8937080e 0x1e743dc87c10d0e)))) (q (q (q (w 0x107a313c7c50a26 0xf8c1f783d90672 0x165434e868d098e 0xe6c579889f112e) (w 0x15bc56c87bb0f7e 0x7ac0d085d4883f 0xfcc33185670b5e 0x165436786ef07de)) (q (w 0x227c54c8b1d0b2e 0x107c3e3854915e6 0x144c07f87bd0c4e 0x1f043e6866d0f8a) (w 0x1f2c5d5879d0f72 0x107e288850c81ff 0x21ea313c39f07b9 0xcb42a1466d8722))) (q (q (w 0x1a1e01a81388a87 0xd4c319487b87c2 0x2bce13c82609533 0xf8259ac1570ec5) (w 0x29b409c4b518706 0x1ba632b86e896ab 0x15945d5ca95099d 0x270c56e8a569787)) (q (w 0x1f0426a8b170dfa 0x1f1c2a48ad90f72 0x114c1a7889c8dfb 0x186c38689371292) (w 0x126c1f9866312c6 0xe6c5a6434f893e 0xde45bf83368c37 0x1f145d28aeb176a))))) (q (q (q (q (w 0x1f0c30d84e30dfa 0x1d8c24f849b091e 0x1f3424a87bf0946 0x1f2456c87bb01fe) (w 0x1f041a784ce8e1b 0x2b6407f879d0f72 0x186c37e889f0d3a 0x2b643dd870d0f7a)) (q (w 0x1efc24f849b091e 0x3fc2518763092a 0x12b21a7c7cd0f92 0x114230dc89f0d3a) (w 0x1a340328155026a 0x1eec30d88970e42 0x1ef43df80ed15b2 0x3b424384070e1a))) (q (q (w 0xd3c3c087bf091e 0x3fc24a84a30ec6 0x12543df8b4f0f9a 0x1bea09ac0ff0f9a) (w 0x1a3426783e3073a 0x227c44b869d0bb6 0x2b643dd81350f7a 0x3fc3e684950f7e)) (q (w 0x55621c842c826b 0xd3e1bb89c708d5 0x133a37dcbcb0a0d 0x6406546a58d4a) (w 0x1c361dd83368dfb 0x12b452bca950ad5 0x12545d44aeb87f2 0x4d456c87bb0f9a)))) (q (q (q (w 0x104c22840ff81fe 0x2b66209844e826b 0x1b5a5a7c5130ad5 0x2c3236bc58d0826) (w 0x2c6c2b54b0d8946 0xfe45dd84ac96ff 0x2f2e2518b469753 0x2f4e251814f168d)) (q (w 0x15dc208828904a5 0x1abc31484d70aea 0xa2657785d50b9a 0x131a208c58d0bad) (w 0x19409d45618ac2 0x2f5e0e385308c53 0x3cc2438b6b05b9 0x165c2ca8aee96d7))) (q (q (w 0x147428d828897b3 0x223c17882ef05da 0x2c9c2dc85ad0b52 0x1a744ee858d0b7a) (w 0x1a8443f869f12ba 0x181c1348b2c8513 0x146c2a4896315de 0x223c2dd849b093e)) (q (w 0x16342de85ad0b52 0x1a7c4ae869d13ba 0x16ba596c6a110fe 0x15aa5edc51d056e) (w 0x11e25eec3f30a36 0x137421f4bdf81be 0x16940b8855a97c3 0x2f96074813897c7)))))) (q (q (q (q (q (w 0x3dc1ce896d0279 0x12c425987d70faa 0x1f7a4b6c8a31406 0x2f9e2a385490a82) (w 0x19ec2b483cf0706 0x239c3a24be99386 0x2fb6137816897d7 0x1f945f486a317d5)) (q (w 0x1c8c3e9822f07d6 0x12c02e806b005e 0xce445248a39146 0xb8a5f4c4b508ca) (w 0x228c48c4beb83b6 0x132c0a687449147 0x16fa48cc709123e 0x24643f282ed17ce))) (q (q (w 0x1d9401a896d092e 0x1f3c07b87d701d2 0x151248cc0f50066 0x8f41124be789ba) (w 0x2fc617685be97df 0x2fce28d851d15dd 0x2f842e883430fb9 0xdb40658339012e)) (q (w 0x1f7c0b48361003a 0x15545ec87e117e6 0x16542c685970a92 0x1f443ed8bd30b7e) (w 0x257435087d90f3e 0x1aa42f58ab50d3e 0x1d9425183f909a2 0x2843a287e502ae)))) (q (q (q (w 0x4f43f181590e46 0x228c48c8139027e 0x2fd61178a66956b 0x77c0ec87df0f6a) (w 0xbb455a4bf785be 0x270c18b8bf70f9e 0x1c8c1fc84d10d46 0x55c3b284a302b2)) (q (w 0x246409c813f0fca 0x174a451c96d1146 0x38c2e8491981c2 0xb7c13c82e292db) (w 0x2fde3ed8176956b 0x292a5fcc0f305bd 0x51c3a24bfb892e 0x2e1e2698b8697fb))) (q (q (w 0x2ffe22184390b01 0xb7a600c0ad0e89 0x13745ff4c0383b6 0x301e03683e0980b) (w 0x30265238199044d 0x228c3c14c0b83ba 0x303e2b78aa6981b 0x16a24a5c0ad1295)) (q (w 0x24a423b4c1190fe 0x97416d4c138996 0x119c1978468982b 0x11a6374859c88cf) (w 0x544267836d0d41 0x6c4560401d803a 0x13f20d8c07d0102 0x2b421b6c5af115a))))) (q (q (q (q (w 0x167604281b90702 0x1ba659984dd158d 0x87a388c711157d 0x26fc3c148ad831e) (w 0x1f5c1cd80f90fa6 0xe0c2e080d31216 0x1d924dfc927131e 0x125425187d701e6)) (q (w 0x17044df869d099a 0x2b1e51a87e4937f 0x305e06c84bd024d 0xf8260cc179044d) (w 0x28a44d78359005a 0x30760a7875e9837 0x16142df82451425 0x150456a85471427))) (q (q (w 0x5e4114822095ab 0x197427f8a671486 0x26dc32088771386 0x297c37686ff0e0e) (w 0xbb456a8a4509be 0xf5c07d80330f0a 0x1e6c3af89b10672 0x2dd40698c1b08be)) (q (w 0x12342478441088e 0x10841f185c10906 0x26bc51488ed066e 0x23b4514839d1372) (w 0x88651483fb07fa 0xbb432e8a1114bd 0x8845d88a2887af 0x190624688ec8443)))) (q (q (q (w 0x121a4d8c1790a1d 0x289a56ac3370882 0x29a427d4945928a 0x28a41ce8220983f) (w 0xb4242422191da 0xe741ec83e110e2 0x23b451489b91843 0x297a611c9af08be)) (q (w 0x10124c0c3f91302 0x19045368c258772 0x28a461183530442 0x23b451489a3135e) (w 0x190651488ed073a 0x1592611c24f0aed 0x27c4289857513c6 0x128c4c04c278f32))) (q (q (w 0x309a615c2ed1853 0x1e5c4db83f90a92 0x29143208407084e 0x88438e88ed135e) (w 0xeec5e046418f36 0x26e41a98337136f 0x28ac514853d135e 0x29144e28a9c948b)) (q (w 0x138429e854503f2 0x28a44d784270842 0x117a522ca2b11da 0x309e45f8a9d10e2) (w 0x13842a382ed1425 0x3ec2a285410f0a 0xee419b843d0066 0x1234069848f0b82))))))) (q (q (q (q (q (q (w 0xd4c5ba875f1456 0x28a445f89af184e 0x123453689b911da 0x1e6c3208a2b148a) (w 0x190627b88ed1452 0x15a2509c6010cdd 0x18742a086cf0a8e 0x2e94117821509c6)) (q (w 0x28a41ce88ec8c3b 0xefc5ba84ae9457 0x309c2a084890842 0x26e455b850f09c6) (w 0x23b460d8a65126a 0xd6451583e1005e 0x28a43208793135e 0xcdc1bc861c948b))) (q (q (w 0x24d41f184890772 0x29941ac83e10096 0x88438e89b90b82 0x290c01788ed1836) (w 0xd6451583e100da 0x28a43208793135e 0x1a42110ca4502f2 0x884210861d9842)) (q (w 0x26e4320879306b2 0x8864768a29135e 0x143c288817913f5 0x12dc11046418a0e) (w 0x17662ec84fe8443 0x23b60de89550425 0x188e2e086230429 0x236653381c511b1)))) (q (q (q (w 0x11841b88a7715a9 0xc7411149af88ca 0x27ee14f82e29373 0x2e420aac15508c5) (w 0x28a624684890876 0x29fc53a8a2b86de 0x160413e82609487 0xcc4dc4a458b12)) (q (w 0x231c1ef49b98276 0x2b562a885ba918f 0x30225c8c0e90b8d 0xcc53f8c1b86b2) (w 0x4e2610c139006a 0x30b61108c2781ee 0x30be11080691412 0x1622618c4270b11))) (q (q (w 0x9f6213858104fa 0x1622619c1e713d9 0x30d6213827d04c2 0x297a61bc1d916b5) (w 0x3dc11046c18d82 0x30ac3b54c399412 0x30ae09f84b502ae 0x30ee50289851391)) (q (w 0x1ca261ec50509bd 0x1fa41108c2f1856 0x56440f8a91096a 0x30ae25a8221185e) (w 0xefc0fe810d0091 0x150411184890072 0x56461583a103ba 0x30e40348c2f1412))))) (q (q (q (q (w 0xc5c16f40498442 0x124615c1d9021b 0xa92024cc2f1872 0xe745214c2f8326) (w 0x4f425980c1104a 0x290e110804900de 0x1bc09e845d0919 0x4f4063839d14fe)) (q (w 0x290c110804900de 0x16341fc891c9487 0x88407b8a42987f 0x1bc4dc813c9487) (w 0xa5a4dcc2210092 0x20e412784d50bb2 0x137c0b682610b12 0x23c41ac845d0332))) (q (q (w 0xdc41b8a7f0672 0x88c3f6817903ba 0x170418e89bd044a 0x3043eb80a100de) (w 0x290c25988211372 0x308411080490962 0x290c41089b90182 0x12cc258804900de)) (q (w 0x1ac43d40498442 0x28241ac82210bb3 0x6b40ca487b91d2 0x4ea4dcc5070a1e) (w 0x23a411080c10de6 0x290e289883a8de7 0x6041fc822f0c46 0x12c032872d0f7e)))) (q (q (q (w 0x29440248a090442 0x188e37987d710f6 0x170441d82b31289 0x4ec050874f128b) (w 0x1bcc3eb81810c46 0x8843df887b14a2 0x12ba311c4b10092 0x882379c541077e)) (q (w 0x281243dcc39026e 0x123c5008a07187e 0x1ca42448a6502a2 0x228c3a5805d0062) (w 0x203c61c887b0182 0x12d425986230442 0x30861ac850e90f7 0x21ea61fc2bf063d))) (q (q (w 0x13fa43dc22100d6 0x28ac1ee4c418672 0x30b43114a2b87c2 0xd644dc462390f6) (w 0x6a413282a290f7 0x2df65be819702da 0x8440ac822f0e59 0x8842e086451276)) (q (w 0x12c402487bf0c46 0x191432e89428c8b 0x1efc0698837038a 0x2402322c0490962) (w 0x150426985471486 0x6043228a438a8a 0xf841f1833911e2 0xd4019844d14da)))))) (q (q (q (q (q (w 0x1fb4074876f0f7e 0x3d402480f70962 0xf8c5214c2d8442 0x5e418d82a49487) (w 0xce44788a430c8a 0xcc2268a6d07c2 0x1fb4074876f006a 0x3dc61687d701ea)) (q (w 0x12c41108623025a 0x299c54a84d08c8b 0x290e117872491e3 0x288a616c5470a81) (w 0x6044a24a238566 0x12c402487bf0e9e 0x884322813d0142 0xc845e7834c928b))) (q (q (w 0xf741a98c24979f 0xe74244815907c2 0x310e11086450c46 0x191447a88a3128a) (w 0x1b7c2bc49458442 0x311e4aa8210988b 0x1efa624c4b10e59 0x93c1484c4b8962)) (q (w 0x13c45d28840989b 0x2fd44a14c4f89de 0x188c11081591892 0x71429a89cb0d9e) (w 0xf8c1c1810d149e 0x134c01b862307be 0x23d44dc839f14a6 0x1241ac82210c8a)))) (q (q (q (w 0x25146218a5114d6 0x19140248c4a8c8b 0x231c56946459886 0x2322463c35914d6) (w 0xf7222bc43908ae 0x139c4f643938726 0xd6428648c9864e 0x25160c084d69287)) (q (w 0x19141108c390279 0x16142c585ac93db 0x28144c28293048a 0x30450180a10b82) (w 0x21fc11089ed0c8a 0x14d436586c50c6e 0xe0c0608c3509a6 0x12454981c50582))) (q (q (w 0x4b424683a11522 0x282411089ed0c46 0x30ec5034a4f8c8a 0x2614149862f0dde) (w 0x17045278a01049e 0x27b40608a030142 0x2932317c6450442 0x123401b862f021a)) (q (w 0x27b4311812d1412 0x1b9a317c6450442 0x2952373c5c10302 0x2a4427186e71372) (w 0x98c13c82df03be 0x2840248a93048a 0x3045018623025a 0x27b422e84070442))))) (q (q (q (q (w 0x282431784271402 0x2f1450342798c8a 0x1b9e172863112ba 0x16345e289e90b55) (w 0x5e42858511140e 0x28144c286e7052a 0x142e24782e50b82 0x142c3738a0b14a9)) (q (w 0x2a4c2e08a05130a 0x138c244848f0092 0xb8c16e81df006e 0x188c09680a104f2) (w 0x117411080c11406 0x18bc2138a0113da 0x281a13cc6451412 0x18c436f85790b1a))) (q (q (w 0x170450289850526 0x293412784070142 0x280c2138a0104f2 0x18bc11089ed0182) (w 0x1daa13cc6451412 0x8841768157096a 0x274c2bd450b8c46 0x2b14244462f8a6a)) (q (w 0x19160ff855a8c63 0x24f2373c4b50e51 0x2a4416f8a4d0a16 0x12c0ab86f3062e) (w 0x174373822f005e 0x122424780491526 0x188c0188a09025e 0xd5c231450b8442)))) (q (q (q (w 0x1234210850a8dcf 0x9e45048031025e 0x108650382210c46 0xb72285c8fd1531) (w 0x1ac21046f3862e 0x24fa13cc22104f2 0x1aa2024c2790092 0xeec268854111da)) (q (w 0x287c1ee8873080a 0xbb4251893d1052 0x8842e081570eda 0x9e450e8623027e) (w 0x12411780710966 0x9e44b9882f07f2 0x31c09e44218966 0x9e4474822101f2))) (q (q (w 0x299c17289f689a3 0x97c41482dd0a92 0x123c21d842b1512 0x13441ce89310912) (w 0x88421080f9105e 0x12cc13c88e9143a 0x1ac1fc8049045e 0x108613c8a1d0442)) (q (w 0x2874268ca1f1455 0x23a411080f9104a 0x56439548ed84f2 0x188c1108421127b) (w 0x1222210c4b304f2 0x24fe498842b0876 0xb9441786c114cd 0x10ec215825f05ba)))))))) (q (q (q (q (q (q (q (w 0xe744988489091e 0x1cac1fc80c701f2 0x20a450e862302b2 0x12c09e84b311da) (w 0x23a411080f90842 0x8bc49e46c184f2 0x299c17689f691db 0x1224247882f0a92)) (q (w 0x25cc4748a1d073a 0x1db402488ed0d82 0x56439583f902ae 0x88413c84b30c46) (w 0x12426888288093 0x12cc41288e9143a 0x3dc210804b04f2 0x12613c822111d2))) (q (q (w 0x2982110c48f0911 0x6f451b4279958a 0x13464f485ba8843 0x842215c43b0855) (w 0xba4167462382f2 0x5da360c303048e 0x18340c548e98406 0x25c08448ed8b92)) (q (w 0x13542bb410981ba 0x14fc1db8544927b 0x14c02c871c92e7 0x1e240278728930b) (w 0xd141e84985930a 0x27a61f6856a93a7 0x1e0a4f6c3e91785 0x22724fbc30d0612)))) (q (q (q (w 0x2fc2284a0180b2 0x281609c878a9407 0x1fa43c480d70ed5 0x282625184ca940f) (w 0xb7a505c3e9079d 0x19164b9853f0c8a 0x11ea50eca490b85 0x287e2e084970a72)) (q (w 0x28de0e385d10c2d 0x5da524c23d0e6d 0x8ec4af4a4d9092 0x293e3f8817692bf) (w 0x29463f683030fad 0x2c7a492c9250f05 0xb41114a538612 0x29862098a4a94ab))) (q (q (w 0x2a4618583070f9d 0xb7a34ac9f70d29 0x2a444924a9381ea 0x2a4652a82de924b) (w 0x2a663c88177039a 0xf3a58fc79102ed 0xfb41c48a671196 0x27ce4f985aa9197)) (q (w 0x97c3cb89b513e2 0x16aa5e1c799048a 0x160c3cb44d189a2 0xb94268858b13e2) (w 0x1e6c2a48bc305b6 0x2f0e3cc85130f2a 0x232a5fac3451201 0x144c26848cb8b82))))) (q (q (q (q (w 0x1bd429244d18a92 0x22242d64c398b06 0xfac1c487149113 0x2d5c1ad47158b82) (w 0x310e26e85089877 0x31260d781a9043d 0x1c52625c87709f5 0x7d416f4c51892e)) (q (w 0x125c3be41f5839a 0x8bc5d44c53892a 0x5343b34c558b82 0x29d45314c578e8e) (w 0x243a62cc0c10326 0x261a487c0c1005a 0x2292487c90f0182 0x222a452c5c107d6))) (q (q (w 0x316e0a8898787f2 0x1f2c3a187210f8a 0x1fcc62d872498bb 0x2fda62fc7470ff2) (w 0x1d9a630ca4f0606 0xc0c4514c63892e 0x2bc0a54c65921e 0x2ccc5eb87f498cf)) (q (w 0xbcc01d83b10706 0xe8c24f855b0b7e 0x1854303865709b2 0x18042e681690c9e) (w 0x2fcc5d482310c06 0x16342ca851b0fee 0x28342d78bdb0b2e 0x1a844e5895d10fe)))) (q (q (q (w 0x1fcc34e86a30d3e 0x1fec4c383f911ce 0x1f9c4e882a90b82 0x1fe43a387a10fde) (w 0x243c63287cf0612 0x193e35784d88c2b 0xe241e549878baa 0x1d1c0a886148797)) (q (w 0x18c537461598ca 0x18543928159047a 0x243c63287cf14a6 0x272c4ee862e80c7) (w 0x14d4370857a8c2b 0x12242438383080e 0x185434e84cd091e 0x247230ac5c109aa))) (q (q (w 0x3d409c462f8b1a 0x243e07c82de8dc3 0xcb4198842d0e05 0x1efc18487d68e07) (w 0x1dbc251883c97af 0x296440d4c6598a6 0x31ae2c6885a98d3 0x31b639d858d0e6d)) (q (w 0x2222637c58d1071 0xbc16f48898b82 0x31ce07a8c718272 0x31ca63ac26305c5) (w 0x18e031831b0622 0x1ef236bc5c10dad 0x228a63bc7d50612 0x221c09a4c798612)))))) (q (q (q (q (q (w 0x31ee26a87dc910f 0x1a2263ec02f16b5 0x31c09b46898b82 0x2992640c69518ff) (w 0x4e463e8c838062 0x192263ecc810d2a 0x1f1c34f854112ba 0xfe40a78715099a)) (q (w 0x314c3b187210f76 0xc4035805d1236 0x4e4184804b005e 0x170417282fb1146) (w 0x31cc63e8bd70d2a 0xc2439146498d2a 0x3d432447158e42 0x15245d446498d2a))) (q (q (w 0x32061c28a3898fb 0x32163a2830b0e7d 0x1922628c14f18a1 0x32266428c8780d2) (w 0x321664486e11909 0x2fda644c3451149 0x4e25fbcb1f0616 0x162c5414c87990e)) (q (w 0xe241f689da9507 0x322e0a68a6093b7 0x321a646c0b31325 0x151c4bd4c8781ea) (w 0x15243ca4c8f8f2a 0x25ec4df82de9923 0x151c2a487df03b6 0x1c8c0a383f91752)))) (q (q (q (w 0xc7c114823d0fca 0xc2c64286490b82 0x324e13b896e937f 0x31224dfc2f7137e) (w 0x192415f8c9583b2 0xc41114c97937e 0x151c3ef81db12f6 0x1a7c4ae85bf14be)) (q (w 0x1d940a384a30996 0x325c18f82e505f6 0xc2c64286490b82 0x2fda64bc30b0fca) (w 0x26fc64b82370476 0x2ea24dfcc870c92 0x30c2304c9782a2 0x16b45ed8bd89933))) (q (q (w 0x1a844e1887f17ba 0xacc64b88e70d46 0x8f438e879b0f32 0x321432485c10452) (w 0x1e3c3c3877f0f06 0xc7a64dcc87137e 0x88a649c2f71926 0x2a6264ec1d900be)) (q (w 0x16fc172831f192a 0x8c40b48657093e 0x165c28d8bf3192e 0x16b45ed85af0b2a) (w 0x1a7c350895d10fe 0x324c64e871d11ce 0x17043cc879b0566 0x1dfc3c18c850c92))))) (q (q (q (q (w 0x321c4df878f0f0e 0x323c2b446499936 0xde41ff49bf94ce 0x5c454c4c858776) (w 0x2a660ff81fd02d6 0x1006200832d0805 0x892201c3e90999 0x6bc0d48c49005e)) (q (w 0x321e28985669893 0x323e57c86c30a61 0x11ea649c3890f19 0x3cc2434c958712) (w 0x3262a480c89937 0x14c264fc37d0a4d 0x12543c64ca1838a 0x1d7c0a6873e9947))) (q (q (w 0xdf41b88884994b 0xe444db8b32994f 0x45c3af439189ba 0x156c497820103fe) (w 0x1ba2497c79b0a8e 0xa921c8c391073e 0xe8421449b7836e 0x1e4419783571572)) (q (w 0x97c5bd4ca989ba 0x149c49787851532 0x1bd4376853f163e 0x13743c88973066e) (w 0x24bc0b5855a925f 0x108c2c0859f0896 0x1e3425d803506b6 0x25cc65483370742)))) (q (q (q (w 0x1e441c180370a7e 0x167e1c8878909ba 0xa8a497c3310dd1 0x2dec12d8ca99872) (w 0x1422655c16d0a4e 0x160c1308191136e 0x117465585a5163e 0x77c1ad892f1572)) (q (w 0x7e41c8879103ba 0x13742cf85451666 0x2614114807e925f 0x268431082170422) (w 0x7740ef80290f02 0x167c2a281bd1436 0xe444a0837506de 0x24bc5ab817906ae))) (q (q (w 0xcb4374436f89ba 0x143c0d680370a4e 0xdd61b7888509ba 0xe462c186f50b49) (w 0x5c40c98a9904c1 0x261411789d48b3f 0x286c1cf807f0e3a 0x5e444285111342)) (q (w 0x151c2a2836f0a1e 0x1e0426e83750a7e 0x24bc12f89b8925f 0xe042d285830b3e) (w 0x6b4293832f06f2 0x5c41b788850a1e 0x25cc2ad820103fa 0xdbe26e83750a7e))))))) (q (q (q (q (q (q (w 0xf721bac39b07b9 0x22dc58b459f80ce 0xde429348b789aa 0xb04451892486f3) (w 0x14e45ef492f8606 0x17043bd849707f2 0x25061c4885e8a73 0x16ea4dbc6cf0ac9)) (q (w 0xdcc33b49d58dba 0x1acc27d4a9988be 0x32ae017821e8d67 0x2c7a132c2650541) (w 0x2422656c2ff05fa 0x32ac112490983ba 0x32be1b787969957 0x892658c0b30e7d))) (q (q (w 0x23d2659c1b3035a 0x24a44c64cb581ea 0xf7c1c183e308f6 0x24a625c806f14fe) (w 0x4f25c6c1411719 0xd144c94cb781ea 0x137c0c781769973 0x76416f4cbb89de)) (q (w 0x123c2438c64997b 0xc8419d86bc997f 0xac42d746bd89d2 0x16fc1f9855d17b2) (w 0x1f4a660c4c70b7a 0x1643e94cc387d2 0x300660087d4998b 0x4d2501c4c11405)))) (q (q (q (w 0x1a44924cc78972 0x19e625d86789993 0x253a57fc4bd15fd 0x12f4475494f8976) (w 0x23ae25d8b62897b 0x27b25b1c4c117a1 0x59446449ed896a 0x2ae64dd8ab89193)) (q (w 0x2eba20ec3250839 0x5445114baf8646 0x28de0b08a369447 0x2e2a35ec3450d79) (w 0x13ac5774b8b896a 0x2f462748bf295df 0x725ecc4eb17b1 0x13044a5401d87ea))) (q (q (w 0x2fce0248c5c9297 0x2b5a260c4c10e2d 0xc1c25e47178966 0x2b5e25c8ad8897b) (w 0x282a56cc30b16c5 0x12d42014a0b896a 0x22e60ac88b88807 0x1a9a5b1c4b51611)) (q (w 0x12e433946a78976 0x9b436682528973 0x15d423c808b0162 0x13542098cc70af6) (w 0x178c02d40b18b82 0x2ac3a342538b96 0xf4262ec7cf0ce7 0x332e2e0804d068e))))) (q (q (q (q (w 0x24ca666c48f090d 0x41424e84a103de 0x36e06d8097020e 0x13ea082c0df14c1) (w 0xe6c515410789aa 0x29862e08b0c9267 0x2c3640f83eb0e75 0x333e38d83eb0ed5)) (q (w 0x5da668c2ed14c1 0x13f2669c2bd0576 0x3dc09e4cd5868a 0x13bc2798b1299af) (w 0xaf415d8b0099b3 0x207c1a288589603 0xd761ae846299b7 0x234a5e5c5c11795))) (q (q (w 0x125c0824cdd806e 0x337e0198a54820b 0x149a4cfc5c1133d 0x239a670c50916ae) (w 0x15243cd4ce3923e 0x144419c89a499cb 0x33a634e88e699cf 0x20744168c890e71)) (q (w 0x33ae1f48cb89913 0x1143ca81d10405 0x1e6c3af8549195a 0x239c267871d029a) (w 0x17041f485650a8e 0x1be448f86f71386 0x64c3c987990a26 0x63415d8b1f0e7e)))) (q (q (q (w 0x33b6183892f1956 0x88c2a481d10f29 0x239c38e80670f36 0x270c2b283070b82) (w 0x1cfc37c891f0dee 0x1e240c682bb163e 0x1e4c28985af19da 0x1e644978cab0326)) (q (w 0x7dc0404cef860e 0x239c38e80670446 0x33b43c48cef07c6 0x170415d873f163e) (w 0x16bc37c891f031a 0x64c3c987990a26 0x7de183892f1956 0x165426d83630781))) (q (q (w 0x175c20884c714be 0x1d7c25185bf0aa6 0xc7c1728cad0f36 0x247c27d84fd03ee) (w 0x1bc437c887712ba 0x5e42e085af0dde 0x144c3c78787031a 0x32ac0c987930f32)) (q (w 0xf720fbc307125e 0x19c54f83c1806e 0xfa41fc87890e3a 0x9cc5ce441187c6) (w 0x15ac2de84db0342 0x21dc4e1895d09f6 0x1a7c14485490aaa 0x131c58e869d0d46)))))) (q (q (q (q (q (w 0x1e6c3af84a30822 0xaa418f82e5195a 0x1e643c9851303ee 0x17043c3877f0f1e) (w 0x64c0c68179060e 0x2e7a0fbc92f1956 0x21fc4478b2d04e6 0x144c43244118d42)) (q (w 0x1a45f245d790b2 0x29be0348a6e953f 0xdc11141f783ee 0x1ca40378a75165b) (w 0x7dc0ac83e907f2 0x23d41af4b9d87c6 0xdc01983e110e6 0x32ac0c9806f0446))) (q (q (w 0x16345e9435f925e 0x215442c85c105da 0xebc06d4ced8e66 0x20ac2c785d10cc6) (w 0x3dc47a43af89da 0x118c21c8069085a 0x163e0c980c114c6 0x203c19e8349075d)) (q (w 0x18e411a82b90b1e 0x5a42ea85ff0c4a 0xce40f681a104e6 0x21bc2b585650b5e) (w 0x270c43f89ad10da 0x13b42f7898f10ee 0x1aa434e86a30d42 0xc142e084cf0d4a)))) (q (q (q (w 0x144c49781790606 0x163e66f88f4875f 0x32ac0c9882700d2 0x14e441d4cef925e) (w 0x23d407b8cf1880e 0x1ce403480c114c6 0x64c67783af105a 0x55c09f892f1956)) (q (w 0xd7c5ce81f702b2 0x28466b883a875f 0x21840348cb9020a 0x24bc0c98857103a) (w 0x17440538450820b 0x1d2c40d81690ae2 0x13b40f681a104e6 0x21b443783450696))) (q (q (w 0x13ec2b585650b5e 0x170428989ad111e 0x270c34e8877129a 0x33b4350887f0d46) (w 0x64c0bc85c1099e 0x4fc1d78105125e 0x5641af8b9d1956 0x2f6440f410583ee)) (q (w 0x16bc1a083450342 0x21b4437856b0aca 0xebe28989ad111e 0xbb45e98bd919a1) (w 0x1eac40285c110b2 0x146c19d801c90db 0x205c3998bdb10da 0x270c43f83af0eaa))))) (q (q (q (w 0x1a7435186a110ee 0x4fc0bc85c1099e 0x64c0fb8159173a 0xebe4978cab06be) (w 0x136c2958b0b10c9 0x174443b86ad09fe 0x344f780a70d3a 0x32241a28cb9099e)) (q (w 0x202c42b875b103a 0x170422683af0f62 0x24bc655819302f2 0x2e740fb8159027e) (w 0x29e082856f06be 0x304531842719e1 0xebe497882d0e72 0x163e034858f125d))) (q (q (w 0x136c039852b079d 0x175446486af01b6 0x13ec2b5833d03da 0x21dc4e18349135a) (w 0xadc15a85ef131e 0x222c354869d0d46 0x203c39584cf13da 0x1e943ff88230e9a)) (q (w 0x2e740bc85c10b1e 0x4141d785130ade 0x4fc0ab815906be 0x24bc655819303ee) (w 0x39c0a719de 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979736741134342),(14,3837346145833431801873),(15,954875282531164297),(36,95),(49,118209916428351),(57,6494042131295954755613),(58,8966185102140568354862),(88,2268352339660451890939053325606752623699876118982595723289),(100,4612167960768430080062),(127,95663820357678),(131,13208386729564038815782),(132,703177750965524787600633831443),(134,102815747023002),(153,87421510402193),(154,12618090912057635037206),(162,86441553675596823252877329),(165,46525008281619256032265559588387078161),(170,8929206034605851328662),(180,14905419600110310195234),(195,10846928735012546469894),(196,10847144907794660253702),(197,10847144912192706764806),(216,7674741838959682371724),(218,13356179593),(227,1342104577880981547),(228,1342130966160048171),(229,1342130966965354539),(248,128452353101016640017219596),(250,842269349196808334),(251,792729752422572091),(272,120410080493661),(297,193138595101796551330933891078),(298,11289920813158069854226),(299,11289920815357093109778),(306,8929061902373466046630),(316,129207784661194),(318,1094498968963571893),(319,102816753819802),(321,16443408573),(324,58654720914826119164822609251382083613),(355,3468267142023601340442),(362,94904034426425421198606367),(364,4612095889978104741919),(391,15089720410960399024158),(404,12470512451469747757074),(405,14794739153262386675778),(422,12027664488512367419398),(423,14564335760),(424,12027736550504451858438),(430,8486475169637231820950),(431,7637744776268109832251),(438,4464580496828504932390),(439,1094503917570736158),(442,1058466322915647630),(444,15638077608),(453,1486237360290627659),(454,1486246156383649867),(455,1486246157188956235),(456,133605830852786),(457,114363102503054),(460,1062978719843983530),(472,128452353245149422426865676),(474,1026942225639629000),(480,114363102224526),(485,100949253964441708053258310),(491,37782879880552540019073050),(512,14027440272),(513,193520221151264),(520,32245773834902233746829316163112725732942783250466),(525,12470404365078758055954),(526,282280555275775397087943393298),(527,127006881923177),(528,11142603614676092059695),(533,133055739773139),(542,1103511116020621519),(543,1040456873416392902),(555,8412692696942356586638),(563,1777878),(564,62476231120297846563905718228315865154),(597,14832844956),(598,193520354983953),(604,124829265653053476420935767),(606,10551947470165694996494),(608,8296213655892576266989453028089870),(616,37783396497499386980827192),(619,194620672491619),(620,194621209362531),(621,194621209395299),(623,15705358563),(624,16242229475),(625,16242262243),(641,15637995687),(645,118211393167510),(656,13282196222757367775272),(657,15638249672),(658,16443408569),(659,15638003880),(667,3468267142023601274906),(668,386273563389303835866926678033),(673,8671005660219488985293),(684,15906717900),(685,15906472108),(688,1585326998527115313),(702,3468402267056396288026),(717,13724918087124272185396),(718,8597119583838905966732),(719,936862535503962257),(720,16443654356),(721,16443654324),(722,16443408564),(737,28991799358),(738,1751936541212688390),(739,87421711761550),(740,1769950939722170374),(741,1787965338231652358),(742,14315123789751604543522),(743,2312442300355490579888528234397714),(744,1823994135250616326),(745,1842008533760098310),(746,15089887040847405711394),(747,15436054633),(748,113812742340767),(749,3514655),(750,3547451),(751,1860046026913366058),(752,3350797),(754,3547409),(756,3514649),(757,3547417),(759,3547421),(760,232760535631260920716745457686),(762,2810143),(764,113812004143263),(765,3547423),(767,14499591230488700059682),(768,14647165183078376472610),(769,14794739135668052885538),(770,14499591248083033849922),(771,3187043),(772,113811198918822),(773,3186983),(776,3350823),(777,247605539200129040543652315170),(778,36390740160449585979688762501423775776),(780,3350827),(781,51681207517201),(782,69823878784448976383500486),(783,11474154062865580212238),(784,20334755902),(785,11142585555746422120490),(787,129206576603278),(788,932333094467453073),(789,98967925784622),(791,309521584070553923360387235865),(792,1058470171944501402),(793,13960339654),(794,129207784259739),(795,3547447),(799,3350841),(800,571996609764109536384279568406),(801,108207347141476079723135022),(802,1058470169796755610),(804,102816552321087),(807,224308023312483),(809,14647165200672710262850),(810,16443482301),(811,14942313105852063088706),(812,1612355193965133894),(813,10551929453568162258970),(814,94905289007684416478355482),(815,50582837084174),(816,27808651491856696322809878),(817,15052993570294320398402),(818,47833453879327),(821,13577366652532061610064),(822,1058459725644046478),(825,837701420219359255),(826,102816283861146),(827,8486475169637500305608),(828,100949254004974105169363023),(829,3481935),(830,3514703),(831,6775131975356348764950071230414920),(834,94905288935628472513347613),(835,111611168940174),(836,3394592767814343589910),(838,3514711),(840,1040450275608510671),(841,2842911),(842,100067236364351),(844,3514715),(845,7932937716893443678254),(850,4464634540575400001568),(851,3948017612972844769342),(853,4612167955269932269616),(856,133606502392039),(857,1715928639545819174),(858,1612380482799722594),(859,10738720918),(860,12987070842173691510864),(862,297137346941367964621597106216),(863,13318999609771288756258),(864,11585118260682304167978),(865,3416427),(867,3481963),(870,1382641371768307718),(874,95667175956526),(875,309521584070549423609587621913),(877,1035928531555958934),(878,3121523),(879,3416435),(880,102815075917966),(883,1040450275608436886),(884,1094503917571113162),(886,133605831188693),(889,102816283893914),(890,133605831123122),(893,1040456873416532166),(894,84625988077246846295220231),(896,8486331036855090659496),(897,1089990971021172886),(901,134704738697353),(902,1067478470241165512),(903,1288059732078305294),(904,109416789780675346681192522),(905,51683221176382),(906,819750799357239312),(907,1540278906819895321),(1075,1094495120471548102),(1076,1504246261309063238),(1077,183623744045126),(1079,196819561537571),(1080,125359158403281),(1081,113813011112078),(1082,91276186993368266130579473),(1083,3383655),(1084,3383583),(1085,8523413693780991590574),(1086,103366643826715),(1087,3449209),(1088,3088753),(1089,14564360401),(1090,1094503917638443206),(1091,34760085716187645504389142),(1092,4464634533976249663520),(1093,4464575988281746325536),(1094,4464634535076902141984),(1095,206716307144807),(1096,8486484160886587252763),(1097,2892063),(1098,106691171848117653227094030),(1099,28723363902),(1100,23287545918),(1101,3468267126628559306774),(1102,3468267126628559273998),(1103,27716730942),(1104,544999332894982200),(1105,12215115830),(1106,2914900850256788987918),(1107,10551947470165694996502),(1108,23690199102),(1109,51682415722528),(1110,1040428282691272873),(1111,129204361674911),(1112,126453501706321),(1113,86871082934302),(1114,3481959),(1115,34760565381074805980643366),(1116,936858684327338124),(1117,544999333499224126),(1118,3088695),(1119,1058466873409683663),(1120,4464634540575399854136),(1121,986407629701660874),(1122,1094495670428688586),(1123,8523422700980246069390),(1124,3652689537967054798854),(1125,309517351944683000478742749198),(1126,100617260703910),(1127,4464575988281746374704),(1128,1026937277300465809),(1129,1035945575932575886),(1130,1058448728514674830),(1131,91277699689437103546294314),(1132,309517351538778067464444305422),(1133,1094478076094898346),(1134,232747236229651964539936358414),(1135,103370832354882263361699855),(1136,8670739917045080899614),(1137,932355637073027214),(1138,101167351095319),(1139,193520354926609),(1140,584376614251204040031496110220),(1141,12618090917005437362255),(1142,252559717282669742849288978438),(1143,91277847263391892245962766),(1144,4612167954170420527136),(1145,282280554095039643588122443794),(1146,968374535870169230),(1147,1094498968695120022),(1148,14020088512500382261301),(1149,1657391190573965353),(1150,118211527385238),(1151,69519064159294926082064414),(1152,3984965150913935835206),(1153,37783396456964789767815206),(1154,4612231012813084491824),(1155,129758144053391),(1156,129758144102575),(1157,1558314196654440474),(1158,102266998014131),(1159,986391685037899935),(1160,232760535631260920716745424910),(1161,1044962122311065775),(1162,209463274078240),(1163,932341340871843994),(1164,123615100291544634567647238),(1165,87420771991598),(1166,36574286102342783025283097),(1167,3514721),(1168,767541564884103319508947787798),(1169,3449143),(1170,102266796490815),(1171,3383643),(1172,4198949065107823875482606436089882),(1173,3416379),(1174,86322065391674),(1175,12214329403),(1176,120410617757883),(1177,8670996655768945770638),(1178,1040449725382910154),(1179,28186492990),(1180,117653516001335),(1181,3481903),(1182,13651113095330943262770),(1183,8929210537655118815386),(1184,1053910488633172043),(1185,1044962121573064870),(1186,13060772240176380764199),(1187,11585361456711785209882),(1188,3449175),(1189,26296719400029275050680334),(1190,3383639),(1191,104576695564619044209549341),(1192,32039412254177977467813894),(1193,3468267135425726169102),(1194,3547439),(1195,96768768712846),(1196,2892119),(1197,1589822351347335190),(1198,3416445),(1199,125356406612143),(1200,963869287847886934),(1201,14315123807345938333762),(1202,98967590600828),(1203,120960977592474),(1204,96218006151322),(1205,16309330098),(1206,122407096840658888262115334),(1207,12617998514),(1208,13023680565607273906190),(1209,129207784546474),(1210,3468267139824309649430),(1211,96217939001494),(1212,102816082550934),(1213,1062978718233223343),(1214,932341340804694166),(1215,18136064257745605194104854),(1216,4612167954169078218769),(1217,1035891143395270680),(1218,927828394320977935),(1219,282281160255261575416230772770),(1220,103366642786331),(1221,2170465435547780508135207559380998),(1222,1585317652208418848),(1223,3383631),(1224,2892111),(1225,391857152744226838),(1226,3416411),(1227,2842967),(1228,1094503917571162290),(1229,968388282987126926),(1230,2744607),(1231,31435871731111197426368534),(1232,102266259619903),(1233,120960977617103),(1234,1044962120432017583),(1235,1040432130981970062),(1236,8486484121853924925523),(1237,8929260079443331440723),(1238,1612355193964904486),(1239,8412701704141543784598),(1240,127008761233447),(1241,8633787858466026315806),(1242,8929278060856559296542),(1243,226506643931216),(1244,1040455772025569454),(1245,16309330130),(1246,113812004274351),(1247,7464426918443425148690825950396446),(1248,102816619602090),(1249,3481969),(1250,15906513068),(1251,14295900304),(1252,1693422187489157176),(1253,3383659),(1254,3468267141473241481242),(1255,1094491271777910962),(1256,12416630957),(1257,100949106390486919353589774),(1258,1670904189016703036),(1259,3449203),(1260,792727553399988360),(1261,32644945142697761582694417),(1262,3383667),(1263,3984978662262573760554),(1264,8486484158686758821927),(1265,3039601),(1266,226507516346424),(1267,113812742193233),(1268,1657381842778980369),(1269,247613398103517356855681761286),(1270,59380607868960),(1271,360331405865566240),(1272,86869271273502),(1273,36574286205938771480215602),(1274,91277847263391892178780174),(1275,100066161844271),(1276,13651153631026661179442),(1277,6899906535768877908119),(1278,121510196510876),(1279,837765196256469035),(1280,28412671625756449282711574),(1281,1540278906819895327),(1282,7895927124159992872990),(1283,7600896314770914394139),(1284,1585335794619645981),(1285,183623744045070),(1286,1693419988129865753),(1287,13208332681418425950255),(1288,3121467),(1289,12212194965348715659298),(1290,1711436585663037469),(1291,15772434587),(1292,1058466322848465038),(1293,15772434575),(1294,3468267142023601340458),(1295,27506014208585616442236954),(1296,194071923327032),(1297,4464575987180556722193),(1298,202317119217681),(1299,206716307038264),(1300,8412701700842472407194),(1301,8412701699742960402574),(1302,96216797241383),(1303,1058448728581857422),(1304,927808048926761015),(1305,202317119225873),(1306,68725584150560),(1307,19949416053143706691321862),(1308,247615514129579597174357114886),(1309,13651108582383788974135),(1310,11476926623),(1311,2951758292564691861526),(1312,12507342870528068485154),(1313,837748699420827695),(1314,1094498968359354550),(1315,96218677321870),(1316,1089968428347703312),(1317,414381199000338458),(1318,1089970077414260850),(1319,837768498281513018),(1320,981886985562701887),(1321,102266258841655),(1322,96768768688283),(1323,194070782279728),(1324,927808051544481870),(1325,1058466323049865370),(1326,202322018664528),(1327,1711436585058926652),(1328,4612172441825786986525),(1329,1035946125889749142),(1330,1094495120404332698),(1331,1657393389530382384),(1332,3449191),(1333,1040449725315760270),(1334,13960339611),(1335,96768768606367),(1336,1026942225639637192),(1337,8412710711340798976150),(1338,936862535503962271),(1339,120410617782426),(1340,1094498966815826037),(1341,129204361674894),(1342,1914089222441615402),(1343,932356186829086879),(1344,2028404386284037923462673126932486),(1345,133602609111123),(1346,87971601793169),(1347,134156727500899),(1348,1094503914618151066),(1349,102815948423322),(1350,93694961032856553415655455),(1351,127006881423399),(1352,846779546095444138),(1353,103366643761311),(1354,3023201),(1355,1094495120471548054),(1356,8597218685024632193230),(1357,1094498968963555482),(1358,1058466322915647686),(1359,96218006151325),(1360,157786227572768),(1361,86441406115155582617075737),(1362,1540347077346385942),(1363,133056142303399),(1364,120960976576539),(1365,4612231017210527072312),(1366,51683221028896),(1367,103371275130783227919425558),(1368,567652471836953652352421959925243681923154),(1369,562999986703908926),(1370,102816485294234),(1371,127007620407462),(1372,133605831114962),(1373,14765744338),(1374,32644834475744670043947078),(1375,1630371791766306890),(1376,13356040329),(1377,129207783759947),(1378,129207784677578),(1379,819705164121686048),(1380,1058470171944542412),(1381,134702725243050),(1382,157786227474464),(1383,86441664356061815668711446),(1384,62871522110316105037914252),(1385,1040449725517127830),(1386,14020088509751536091181),(1387,1540294300586926150),(1388,10551929453568162258958),(1389,1099011914909311159),(1390,202317388111945),(1391,932347937874485393),(1392,986376289995956366),(1393,95660598894623),(1394,1058466873409659034),(1395,133604757151925),(1396,120960977617099),(1397,468426041514524689),(1398,202317388120143),(1399,309517956149306867213540851746),(1400,1585318751183118368),(1401,103916332564659),(1402,1657393389530579024),(1403,28413114347620815381717014),(1404,27918057534),(1405,563001634628829213),(1406,36573474423075646063656985),(1407,12765709898993713274909),(1408,833266548055834670),(1409,25569247294),(1410,4612208495364099768382),(1411,127008760471591),(1412,51683221168190),(1413,37782916783059432370339869),(1414,113259362353233),(1415,14564303048),(1416,113810125045910),(1417,15839617250),(1418,113813011087519),(1419,28454928446),(1420,14564360391),(1421,202866204311632),(1422,486445940669644880),(1423,810742502202261534),(1424,9039940540592490430638),(1425,15975159621249294188566),(1426,8966176092744169717970),(1427,14020088512500852416604),(1428,1022603762376506637685833195594),(1429,8929206035155875692742),(1430,111612242813070),(1431,8523413693231168815209),(1432,14020088512500382531669),(1433,1094504467595583690),(1434,783714856519188508),(1435,12322848430735546228806),(1436,990912328102043805),(1437,129207382007962),(1438,129207382007965),(1439,120960977158287),(1440,990912325216346257),(1441,114861530230041754171211821),(1442,13872514559910773325917),(1443,4612208487667383894048),(1444,95667980976161),(1445,222108463186019),(1446,120960977551517),(1447,1657391190238691376),(1448,113812742193227),(1449,1094495120404332701),(1450,936862532685258894),(1451,127008761258150),(1452,133053592027315),(1453,1089973926376063130),(1454,103366643761309),(1455,129205234262173),(1456,6369280803736156874078513518837819),(1457,6174662718),(1458,129205167038618),(1459,1657393389329055821),(1460,8929264583050610270409),(1461,916142128071780891859564265587),(1462,120960977158219),(1463,111838699131638170830815314),(1464,1094477526137757862),(1465,123315045737121698873409602),(1466,1026942225773822109),(1467,423388947876921376),(1468,87971601793039),(1469,8560329705972183711912),(1470,8929260061856581927062),(1471,468426044467707952),(1472,8929070911221921120426),(1473,391857152744218649),(1474,4280162592940142247998),(1475,127006881423459),(1476,3468402267055859171354),(1477,563008784273473615),(1478,708130114515642441191771029529),(1479,282281160255261593010564563010),(1480,10671595662),(1481,1657393389530579023),(1482,282282369181081207639739269186),(1483,9003105606939157643476),(1484,73450729886136926427529384),(1485,856682920336854876226505072655),(1486,6494042131297162747963),(1487,282282369181081190045405478946),(1488,932332544577454225),(1489,114905274089534),(1490,1044962122311327951),(1491,932333094467485841),(1492,486440440024006673),(1493,202866204213280),(1494,11252964273515818975266),(1495,32040223946947669793529928),(1496,114363102478481),(1497,1585318752055173137),(1498,127008023118031),(1499,941304005341462560),(1500,1040451924875935951),(1501,194071050715184),(1502,8412701696994047139994),(1503,13651153627726985224245),(1504,129207784571087),(1505,4746643452676282212101607802732574),(1506,14020088512500852293692),(1507,1067482319471370412),(1508,1058466873409667279),(1509,4612208470622805950493),(1510,8597223195222067519686),(1511,247614002861602096447494873094),(1512,309521583849251543470790049826),(1514,193528073011292),(1515,981884786002575423),(1516,309521584144417456451582492706),(1517,206716306530329),(1518,202318260281392),(1519,104575551798932480008347677),(1520,8966176092744169619654),(1521,134706080940236),(1522,87971601817742),(1523,1094503917571096746),(1524,64987511112381206024683534),(1525,1058448728716075162),(1526,122105197404643204859756578),(1527,96218408689806),(1528,14020088505352482938909),(1529,1035923581470965806),(1530,32644834516286962831851599),(1531,6715425585332479049791),(1532,986391685037899933),(1533,409872648215175194),(1534,100059182276639),(1535,133605831155925),(1536,963870379439546391),(1537,1058449279075868826),(1538,1094503917571219669),(1539,113813011087535),(1540,1035927981598785678),(1541,1058472368484507790),(1542,12214255646),(1543,124807925784691),(1544,231455318769768),(1545,3468402267056396386336),(1546,1094478076094881962),(1547,86441553689108172293513230),(1548,96218677100583),(1549,64987400652649227045126286),(1550,711654505246343185),(1551,1896072624640639014),(1552,1040455773166624934),(1553,13651113095330338922551),(1554,121510062260368),(1555,120407261962382),(1556,4612167936575013101585),(1557,102816082567322),(1558,129206173646957),(1559,1040432681274695830),(1560,1094498968963571890),(1561,2028404386888390116774549011972102),(1562,8966135553749580988598),(1563,1089973926376104090),(1564,133605830893746),(1565,8523413693231168807078),(1566,128658095792295),(1567,6936795525814831874208),(1568,1612398074918617126),(1569,1094503917638443174),(1570,1878064824006098994),(1571,15975159617400802197542),(1572,12416573609),(1573,1860043827621675046),(1574,93695994050526330485137446),(1575,125908511481958),(1576,32342123337931752686624782),(1577,10469744731),(1578,486423397526667281),(1579,102265050841121),(1580,532377693172998648643257163935),(1581,4464575988280135458833),(1582,837769590141607959),(1583,8486340022608230563896),(1584,6863008549519725232191),(1585,837755298839748666),(1586,14631010397),(1587,381132867843024945417094249919360106897415),(1588,1089984367642452046),(1589,8929278042715825545322),(1590,1089950282781990928),(1591,8929205985121787617370),(1592,846779545021571226),(1593,103366643679391),(1594,8929066404873380380826),(1595,963870387493060671),(1596,100066228953135),(1597,8486321992267675230262),(1598,4612167955267784540177),(1599,963870386554134682),(1600,2028466291749516073564784185065478),(1601,1094495120403939471),(1602,130307765969102),(1603,1657391190574424112),(1605,34760011924705548123193369),(1606,3210093795282249842713),(1607,3984978658963770294314),(1608,1053929182612791326),(1609,8043492043707663343646),(1610,104576031423286146071388186),(1611,486440440023949329),(1612,972895731106365598),(1613,990912328639144093),(1614,102816149790865),(1615,15638143144),(1616,13355929156955920621615),(1617,981871588574732318),(1618,86871887847454),(1619,1094503917571219657),(1620,1094498966547349654),(1621,11812593830),(1622,851272699154243614),(1623,1058472916629209118),(1624,711616573571579927),(1625,128104850071694),(1626,968376736504078478),(1627,102815008735374),(1629,8634098642579275219111),(1630,103366643802266),(1631,115459191160925),(1632,4237653430889234903689306374737915690252427298),(1633,113261912137782),(1634,7600878243190485016591),(1635,1540294300586926102),(1636,837769597994262591),(1637,100948516031621766676881415),(1638,120410617364573),(1639,927827294809628700),(1640,4612172441825719877661),(1641,125356742205612),(1642,13208337187767973437478),(1644,1925349),(1645,1035941172315086919),(1646,1035945575932321934),(1647,11812593819),(1648,127008760987814),(1649,235851552595985),(1650,86868734337054),(1651,1040432130981437511),(1652,226505703759889),(1653,463918595676831766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546832,get4 s2546832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26b419e8bd90ef9 0x27b415b869d10ee 0x144c44584cf0d4a 0x1d8439e87750ed6) (w 0xd7c039877b0ed2 0x5e42e08157173a 0x4fc4978cab0326 0x2f643cd407383ee)) (q (w 0xadc43b89ad067a 0x1a944f6888b0d3a 0x5e42e0873f099e 0x144c3bf8787027e) (w 0x32ac0c987930f32 0x1cc0fb83e9125e 0xc1c0398789060e 0x1c7403383de814f))) (q (q (w 0x133c25680db87c6 0xdb437c8339123e 0x4fc18385c10b5e 0xce406d41058a26) (w 0x247c4d684cf095a 0x170437786f910ee 0x104462540db860e 0x132c2a485550d3a)) (q (w 0x170417684a319a2 0x2f6c39f43498a26 0x1e1c09f80db0692 0x414183878f0efe) (w 0x15941a08bd881b7 0x15242d984108683 0x13ec2b585650462 0x1a7435188771386)))) (q (q (q (w 0xfe447382b70d4a 0x1d7c0ad871d0e7e 0x1e1c09f85c101b6 0x144c183878f0efe) (w 0x1e640fb81790f36 0x24bc65581930f26 0x414053830700e6 0x1cc3cc8793014e)) (q (w 0x32ac0bc819303ee 0x189a039c92f060e 0xfe43dd872100ca 0x170426383e307d2) (w 0xc1403982c11342 0x1eec1f18bc8814f 0x125457685650f7e 0x1cc053848f0b62))) (q (q (w 0x2d043df40db860a 0x123c25184950ec6 0xe0c1628532820b 0x1c8408283dd0b7e) (w 0x1eec1f183f900d6 0x1f1c2a48b930aca 0x1cc16089a101b6 0x41436a40db860a)) (q (w 0x2fca0fbc5b90aca 0x15243e380a7020a 0x270c48f80db03ee 0x1bdc37c89cb12ba) (w 0x144c2d786ef0de2 0x1f2c16089a109ee 0x2b8206dc30500e6 0x1efc0ab80ed167e))))) (q (q (q (q (w 0x123c25184950ec6 0xa640ab831e83ef 0xbb428485830ec6 0x1f242df84dd05ca) (w 0x146c2c5858d17b2 0x16bc2d685110a3a 0x1a7c350895d10fe 0x1f2c3dc879d014e)) (q (w 0x26840fb80db0f8a 0xc1449780730582 0x14c45ed898686bf 0x1a7435089cb10fe) (w 0x1eec032808086db 0x1c841f183e9008a 0x1d0c1b688e7098e 0xb14175831f1602))) (q (q (w 0x2c9c52f88f905ca 0x1f043ce892f0b82 0x55c18285490f96 0xb1616080731342) (w 0x1eec3908a6d1741 0x131c1f183e907f2 0x17041628709123e 0x1cc16089a103ee)) (q (w 0x2d2466842c5860a 0x1f1c2a482c50ec6 0x1cc18280db06be 0x34403b810a81b7) (w 0x1cc06d87cc80ef 0x18340c340db860a 0x17fc00e810b8686 0x2f2c2aa8bd90692)))) (q (q (q (w 0xbb466882b7056a 0x5643b187430e42 0xc0c2e0813f02ae 0x1f343dc87c10f3a) (w 0x144c16089a101b6 0x61e18280730f96 0x17fc321810b09f5 0x1e741818bd90822)) (q (w 0x1f2c28987b90f82 0x9cc34e88770aaa 0x29c34f895d0b7a 0xc7c17285490f8e) (w 0xaa40fb87c5030e 0x1cc16089a10f9a 0x2e52085c0db060a 0x67c0d084fb17ba))) (q (q (w 0x2f142de85950216 0x1a7c43b89c312ba 0x1f1c053869d0d46 0x1ee43e085530a92) (w 0xb044d087cd03ee 0xc7c17287cb0a26 0x1cc18287c5030e 0x2d52053c0db0552)) (q (w 0x1eec390810b80ca 0xb161f183e907f2 0x144c0c380a7163a 0x7dc3e585c10f8a) (w 0x1cc16089a10f9a 0x5645aa40a7860a 0xfe43dd872100ca 0x720c3c3e307d2)))))) (q (q (q (q (q (w 0x2f8411a82b90672 0x1f241b086250c72 0x9cc2c68bd90bfe 0x1f1c2b585a90342) (w 0xc0c58e85490aaa 0x1ee43e0879d0f86 0x21fc35189c30f96 0x29c0c384c70d42)) (q (w 0x36c2e087cd03ee 0x1cc18282c11342 0xbb459a831e803b 0x742d385bd05ca) (w 0x61c263869f12ba 0x36c15487cd03ee 0x170403989a10f96 0x1f2200ec3050582))) (q (q (w 0x181c26b85770d62 0x1f1c161826f0b9a 0x1e7453385550b7a 0x151c27b83050f82) (w 0x1ce00e82290ad2 0x1f3203cc04d00f1 0x277418285a700e6 0x270c34f895d0d3a)) (q (w 0x14742e084c70d46 0x16b45ec87cc80e7 0x1e7428e851b00e6 0x1a8443f83050f72) (w 0x131c35189c30ad2 0x1ce00e82290b82 0x1f2a053c6bf0a41 0x1f32039c30500e6)))) (q (q (q (w 0xce428640db820a 0x1d0c0a88993020b 0xa94050869b0f7a 0x61c5808243034e) (w 0x24bc00e82c11342 0x18aa161c3050e42 0x36c161817103ee 0x268400e818700e6)) (q (w 0x1ce28883050582 0x7411481870ad5 0x1cc18282c11342 0x1f340fb81871636) (w 0xc1416089a10b82 0x8a42e08b7e80e7 0x26843e681f7003a 0x1f143e585130582))) (q (q (w 0xc74162830500e6 0x7418282c11342 0x1bc3438a7480e7 0x8f418e871d0e52) (w 0xb0e24b8b8881b7 0x1cc00e830701b5 0x36e1f183f907d2 0xd6401b8c1911fd)) (q (w 0x7406d8229060e 0x1ca162c33900e6 0x54439f430380da 0xb143c58993060b) (w 0xc0c1ef83dd0672 0x8f438e80db0142 0xb160398307003a 0xa940bc819311fd))))) (q (q (q (q (w 0x2c7c15d80db0452 0x74039823b046e 0xf7c19c892f060e 0xb16039806d058a) (w 0x26943c985130f31 0x1a8c4e1856b0a22 0x8a42e0873f11ce 0x1cc11e871d01b6)) (q (w 0xd0e4978307003a 0x138a1a4c8e70e7d 0x14241508a7b04b6 0x1e6428987930326) (w 0x270c025856b0a22 0x239c0a886a3114a 0x17041a1873f0672 0x8f438e80db0452))) (q (q (w 0x8ec11b8b1f0576 0x24bc183801d00e6 0xb1618382c50f12 0xd0a1afca8709f5) (w 0x5e40c988ff0672 0x8a412d82a10687 0x8dc58f82bb01b6 0x24bc00e80730476)) (q (w 0xd0c49743af860e 0x36c039801d0452 0x17041a44343860e 0x7411e83070e3a) (w 0x29ec271434980e6 0x15ac289879319c2 0xd0c1a486a31386 0x1e6406d82290606)))) (q (q (q (w 0x7411e84010476 0xebc1838073058a 0xc0e60886d2858b 0xc1e29f89730ab5) (w 0xd0e42a851310c1 0x7411483030ad5 0x21340bb434981b6 0x6bc11b82bb075f)) (q (w 0x100661d850e835f 0x1cc00e81af125d 0x10461cf88d2835f 0x163e271857f0919) (w 0x3dc312c31d0271 0x74162807300d2 0x2ea4616885c8c73 0xd40a88c6511e2))) (q (q (w 0x4e443280e90066 0x18e406d82290b82 0x7411e873900d2 0x190e162875b00e6) (w 0x15ac40e81a50d79 0x17ac4e189290296 0x1aa435183390752 0x2ea406f8497143e)) (q (w 0x1dec20488e71326 0x190c09f81570a72 0x1ce441d875b105a 0x3043d8880b1096) (w 0x8a449785c10142 0x7411e82c501b6 0x1182321c63900e6 0xe0c62c834f869e))))))) (q (q (q (q (q (q (w 0x104c06f8a1f105a 0x55c29c877b080e 0x1ce415280db027e 0xb1431c883b047a) (w 0x21340bb825b10c2 0x74039823b046e 0x6bc49786430546 0xb1403980690276)) (q (w 0x86c09d41af8c86 0x24bc18c831d054a 0x14e61628073003a 0x161c3ac88e70e6d) (w 0x8f427d84d30ae2 0xa7c039801d02f2 0x1b6448f8877125e 0x1b3c4a68451080e))) (q (q (w 0x162c2e085390142 0x1d521a4c1af0692 0xd242b8c73311ce 0x1cc00e8193047a) (w 0x170436c891f125e 0xd2428985708693 0x6bc2e086d9123e 0x1cc00e8193047a)) (q (w 0xe8441a4349925e 0x2f4442984090a82 0x1eac402854714ce 0x102613385d70a26) (w 0x1024228894d19d1 0x1ccc3aa884112be 0xd242b585690a26 0x6bc06d82290b82)))) (q (q (q (w 0x8640c9823d0142 0x14e44978073003a 0x15ac67186d88693 0x1cac3a688270a26) (w 0x8a42e081930692 0x14e406081af01b6 0x1cc11e82c5125e 0x163441740db803a)) (q (w 0xcc31241af9056 0x1cc00e8069044e 0x14d200ec0db058a 0x170416140738712) (w 0xb0e0ed8a9081b7 0x5da162c3810045 0x25ba1a4c2f905ee 0x97c61c440985ee))) (q (q (w 0xe440c884de8a73 0x161e12f8b710ae3 0x2222312c4130ae9 0x1acc2dd46398946) (w 0x2dc2321c54909aa 0x334a34dcb99034e 0x163442846b389de 0x5dc35ec84d1092)) (q (w 0x1b5627781768d7f 0x206a36cc25902ed 0x159a436c73707da 0x1354289857713c6) (w 0x24a60f3861291ff 0x1936300864d05e5 0x24be3af830b0ec9 0x4fc2e08ba90e39))))) (q (q (q (q (w 0x264e492864902b6 0xc2c3918c970e89 0xbc4497815b1326 0x19242e081eb0aaa) (w 0x17044734993924a 0xd842c980a69343 0x2dd430a8579164e 0x12243f08407091e)) (q (w 0xe0c1198a65091a 0x15242998a670aca 0x6f40ed82450fbe 0x4fc07982df05ba) (w 0x1f6c3ec879f0c92 0x9d432640a787f2 0x152453385b90466 0x2d7c3ef4361803a))) (q (q (w 0x1f5c24a859386c2 0x1e7c1728695014e 0x27744e583f90fb2 0x257435189c30d3a) (w 0x1c8c3a289a10d3e 0x264c497864902b6 0x14cc3ef4615924a 0x122c0de81db0706)) (q (w 0x16dc3eb80f305be 0x164c172848f092a 0x1f540568451080e 0x272c4e1895d0c2a) (w 0x1a74351869f129a 0x1c8c3a283f91342 0x17043c1879f0fb2 0x56c4c982e50d2a)))) (q (q (q (w 0x164e4928649125e 0x26fc3c6838308f5 0xb7c11480d301e6 0xd843ca81db0586) (w 0x1a7c49389c312ba 0x1704266869d0d46 0x264c172813f0d2a 0x1c741fc878f0efe)) (q (w 0x24bc0ad85930616 0x32f21b0c9250c92 0xd8424a878d01e6 0x1a5449785930616) (w 0x1f5a1b0c2e5124a 0xd822c9c78d0616 0x16343f146158946 0x269601a82de9343))) (q (q (w 0x26fe3e9830b0f11 0x5724f1c5130b55 0x2494324836101fa 0x68c5d68234950f) (w 0x8d61f48aed0ad2 0x8d42a482c30fbd 0x1f645438071047a 0x27dc34a830b0f3e)) (q (w 0xd84177899305ca 0x4fc20186a31386 0x2a1e30a89250c92 0x8f42a482c30f29) (w 0x27dc34a871d046a 0xd84177899305ca 0x4fc20186a31386 0x1dfc30a89250c92)))))) (q (q (q (q (q (w 0x57211aca870f1e 0x2494324823500e2 0x2492038c36101fa 0x1c44df8695137a) (w 0x1c411e815c80e3 0x3f449286490d2a 0xc2c3ef407186c2 0xc4c48442358f2a)) (q (w 0xc4e34a89250c92 0xc4c1b0c31d1521 0x151c2a4823503b6 0xc4e49286490d2a) (w 0x1856492831d0c91 0x2a444c9c3170c91 0x185630a89250d2a 0x174a4fbc4270b01))) (q (q (w 0x167c39140d581aa 0xe0c4df83e307f2 0x247c2998403099a 0x297c37f87091396) (w 0x1c4324813f0b82 0x76c11a81bd0626 0x2a1e34a89250c2a 0x1bfc4e58b6d0a65)) (q (w 0x122c0568aa49637 0x14cc05383830faa 0x25344e589dd1386 0x2ea434e86a30462) (w 0x1d141fc8b1b099e 0xbec0ad80f30e46 0x128c24a892f0b26 0x4fc2e08a87091e)))) (q (q (q (w 0x8d40de83130c92 0x1a54492861503b6 0x2a42e940a78f06 0x2a960798488950f) (w 0x100c1f1859f137d 0x4fc34a85c1099a 0x13322cfc9250c92 0xe0c2cf871d07f2)) (q (w 0x297c37f89cb0a66 0x1c4324813f0b82 0x76c11a81bd0626 0xc2c34a89250c2a) (w 0x12b438e459f814e 0x4fc2e0815b137f 0x29c18589250c92 0x24bc251859e814f))) (q (q (w 0x2a9449740a7814e 0x123c24a84a30b26 0x25742998a5f0706 0x29c34e869f1396) (w 0x8d40de831300e2 0x1a54492861503b6 0x2c7c36c840880e3 0x29e3c88241047e)) (q (w 0x24c211ac5c11765 0x90436c43138742 0xa242654593847e 0x185617d8b5c8b3f) (w 0x1e5c2a080351511 0x151c2a489f10f2a 0x1e140388a611796 0x1d7c0a682e5003a))))) (q (q (q (q (w 0x236c3cb492f8e7e 0x24bc3cc84cb0512 0x1c42e0875f029a 0x1dfc3c3801d0f0a) (w 0x1e1430a873f0f1e 0x2454593492f803a 0x74c58f4b1b8b82 0x1e1403882bb057a)) (q (w 0x29c18f4b1d803a 0x1c743af82fb163a 0x1c409f8151029a 0x1e12053c01d0f0a) (w 0x29e258ec01d03be 0x14c42dc879709a6 0x2c743ca85491636 0x1a7434f89cb12ba))) (q (q (w 0x1c42e084cb0f32 0x29c0de801d0f0a 0x1b12053c73f125e 0x26d428985311822) (w 0x1e4a362c7950a92 0xaa42718ce11786 0xbe416d829911b6 0x743c282bb163e)) (q (w 0x106620c85c4925f 0x1e4c27b84e10c69 0x27742bb84d319c2 0x24bc4f885ad0dde) (w 0xb6c16f82450532 0x236c3cb87990552 0x1e1415d8b1f05f2 0x17545b94635803a)))) (q (q (q (w 0x1e6c2ca8597014e 0x16b42d78bdb0a36 0xaa43c7877f0f0e 0x24be3cc81e30e7e) (w 0xe0c3c68aa50ebd 0x14cc24784950946 0x1e143cd8549014e 0x24bc37789cb003a)) (q (w 0x18d40de81d50f2a 0x743c282bb163e 0x24be2e084ca8c6b 0x1184232837114e1) (w 0x1b164f886c494e3 0x223231ac2bd0c69 0xc6c3244a7987f2 0x18d600e87850c6a))) (q (q (w 0x1e6a53cc5c114f1 0x18543af4aa580e2 0x743c280a70946 0x185617c8306814f) (w 0x87a053c0a70f35 0x152447f4b1b92be 0x190e2898642963b 0xbdc58f81910f26)) (q (w 0x2a9400e878505f2 0x2cd62c6817905ca 0x14fa321c58d0c85 0x1c7259fc30703fa) (w 0x6cc6704b41845e 0x2d262038ccc8367 0x29c1e0c02f0781 0x64436c4b5587c6)))))))) (q (q (q (q (q (q (q (w 0x1e225b9c2a3054a 0x234a5bfc3e916aa 0x2a9431a879116e6 0xdc00e878503a6) (w 0x113406280a7005e 0x1e5c59a82a09713 0x102458f879b0b0e 0x74c552863505ba)) (q (w 0x1e140ef87950066 0x100259ac0a7003a 0x26d45fa4b958322 0x1e245ca87930a26) (w 0x138c3c886d916fe 0x77c3ca825f19ca 0x29c0e9844d166a 0x2e2400e8785154a))) (q (q (w 0x26d40bc8b7096ff 0x144c2a489011206 0x1e4c5aa879b0672 0xdc31a8a6b07c2) (w 0x1e140ef8795005e 0x2dfc3c580a7003a 0x97c59a4901954a 0x240e552801d0f0a)) (q (w 0x6443c986c50f35 0x1e140ef81bd154a 0x240c3cb80a7003a 0x144c4da89de8d8b) (w 0x1e140ef8795037a 0x1e241f480a7003a 0x324a4efc9031202 0x11742888abd1262)))) (q (q (q (w 0x1e4c28785090672 0x339436282a513be 0x18d42e087910db2 0x1e2c3ca803703a6) (w 0x1e241f48aa516fe 0x77c48184e31202 0x2cd4053801d0f0a 0x11cc2ba40a78f32)) (q (w 0x272c4ee889f0a6a 0x11ce24c8bc50dfe 0x123c2ba86dd1789 0x1e344988489080e) (w 0x1e5c4da89f108e6 0x77c01b87950b0e 0x1e640de879b014e 0x2f12239c1910f26))) (q (q (w 0xb5c23946359606 0xaf417d875f05ca 0xb5e17c82f7163e 0x11ce23c8a830b79) (w 0x225c44f86990dfe 0xb9405380490d8b 0x1e6c17d875f0932 0x240602486348dbb)) (q (w 0xb9405386dd0f2e 0x3ec3c6849901a6 0xbec3af82d705c6 0xaf415087990f36) (w 0xb5e17c82f7163e 0x12425186350f31 0x29c16b825f0f2e 0x1e6c17d875f05ca))))) (q (q (q (q (w 0x1b7611d88ac85af 0x5a2456c3450f11 0x1bfc66049038b2e 0x1e1c44f869d0dde) (w 0x1e0c053878f0efe 0xbec3af84a30f32 0x12416b82e50f36 0x1e5c1b7879485af)) (q (w 0x277e0ed86dc936b 0x15da541c24f0525 0xdc53249d593aa 0x19243a34abd8066) (w 0xc42464b03803a 0x2d563a98176966b 0xe425bfc84502ed 0x2e5615e8b898daa))) (q (q (w 0x1f4a5cec81502ed 0x1eda5d0c8170302 0x1dba5d6c0ff003a 0x2ece09384bd01ae) (w 0x2f0e00e83090f9d 0x2cc66389590991 0x2f4e029881a8993 0x2f7605f80ab0e99)) (q (w 0x2fce3e781c50fbd 0x1c625fac0491559 0x3132608c14f029a 0x3943af4c19803a) (w 0x2f746004c2d81be 0x3006055875497bb 0x21040bb4c3b8302 0x31361c185329897)))) (q (q (q (w 0x26ba623cc470b85 0xdf443349af884e 0xe7454c437386e6 0xed437688670a02) (w 0x29dc5328373066e 0x2c5a1b9c427090e 0x30cc108437d803a 0x29de154831e8a03)) (q (w 0x236a163c01d058d 0xc5452a41d583aa 0x2a660ed8beb05b6 0x16ea619c24d052d) (w 0x162c2ea8c598aaa 0x134c26d85830d5e 0x740e482ce9913 0x67c13981689973))) (q (q (w 0x16446e4cbd89da 0x43c02384a891bb 0xc3405340478226 0xbc01288e89983) (w 0x1f7c0c0885291d3 0x3282666c21511de 0xa6410f4cd18a92 0x74c46d4cd785b6)) (q (w 0x19243f44ce385f2 0x7f40404ce5803a 0x161c5cc4ce98402 0x1fac29c825f0812) (w 0x33b6102801d18ee 0x1caa677c049113d 0x8bc1f1880f1762 0x144c2b3856515da)))))) (q (q (q (q (q (w 0x14a46768cef0d9e 0x20ac27b84d30706 0x14f44144cf189aa 0xe0c26985470a56) (w 0x203c2a18ac88a57 0x2b822a1c3e307d2 0x165c5cf4cf380ba 0x16fc0f68b9f8b1a)) (q (w 0x126c32b4cf58b7a 0x33e61cd882099ef 0x18d42de85950839 0x10742d988ba883b) (w 0x1254559890b0126 0xfbc2a1852b1042 0x208c2b5856707e6 0x20b4289882909a6))) (q (q (w 0x1a6458b89c3105e 0x13dc57c895d112e 0xfbc5b3441d8092 0x15942d888ba8a57) (w 0x33d424a88210a86 0x257441484d30f4a 0x270c2d781a115f2 0x12449b887f162e)) (q (w 0x13dc4168513105e 0x22ea2a1c41d1046 0x6842a181eb173e 0x24dc43f841d0b5e) (w 0x20b428987a51046 0x2a4220ec82f0092 0x14fc1838b3f03fe 0x151c58941ff83b6)))) (q (q (q (w 0x2b6c0d745438ace 0x223c41645b38b16 0x2084679876c96cf 0x16e25cfc4950946) (w 0x1cac0ac8b9f0ac2 0x270c48f8543045e 0x1bc437b86f912ba 0x31dc66085b316ce)) (q (w 0x144c41781ff0f7a 0x743f585c1105a 0x10762698829083a 0x31322b0c5af1059) (w 0x88c1ee8b67837a 0x1841ef4c4d80ce 0x14cc10384fd0672 0x8a462687bd19e2))) (q (q (w 0x1b1c407872b0ace 0xfa41fc89c3116a 0x1240648b1707c6 0x144c20e882f0a92) (w 0x24144164cf1905a 0x7645654905905e 0x33ce56d825f0722 0x1fac67989390fa9)) (q (w 0x31343954cf3803a 0xf8c1fc8cf5901e 0x272c4e1856515da 0x8a42b086ef0dee) (w 0x1ef42898cf3120a 0x33c44178ced0a92 0x107429484d51056 0x107627b84d3105a))))) (q (q (q (q (w 0x198a482c90b19f1 0xc1a676c49f0936 0xb3c678c1e3037a 0x72c1084cb99972) (w 0xe440ef8aca99e7 0x33da565cadb04be 0x64c6554cf7893e 0x33ee20e882719f3)) (q (w 0x2e3a67ec6ad09b1 0xd9c1d584350b1a 0x299c52f85bb0ace 0x165c4c34cff8a92) (w 0x64c0d94d018b1a 0x62a0d9ccf91226 0x244e1088213001e 0xb7a5c7c3f3171d))) (q (q (w 0x2d9e079848916ce 0x842681ccf719f9 0x8ec67d4b07960e 0x209c269819319c2) (w 0x5243c54cfb883a 0x3416033806f0e56 0x32ce2848cb319c1 0x131a683cbdd0f15)) (q (w 0xbac2ea4d0999ee 0x914123882b1912 0x14240bc82911832 0x16bc35785110a3a) (w 0x209c26987a509ae 0x1bbc37f85c30c6e 0x208c20e882d19de 0x3132685c049105e)))) (q (q (q (w 0x203c3958c4d847a 0xf8c1f48d0d87f2 0x1f54685854914ce 0x1b3c1be86c719f6) (w 0x343e417804919de 0x14fc68085471609 0x184448981bd037e 0x1abc28d851d19ee)) (q (w 0x135c2d78d0b0d5a 0x24ec26987a51052 0x20b467786ef06fa 0x1243ff8823083a) (w 0x342e68787bd105e 0x15240e28b070acd 0x24ec68787bd1a16 0x107441384d306fa))) (q (q (w 0x33bc367882f0092 0x169c1f9856c960f 0x15542df85bb19ee 0xab42ea456d85d6) (w 0x286c6594d0b8562 0x14442a14cb38326 0x23ec2ea4d0f8a12 0x6f429f854711f2)) (q (w 0x1ef468781790422 0x1f541be893b1966 0x1ab4357856d1a16 0x208c3ff882909ae) (w 0x107441384d30f4a 0x1b3c416882f0092 0x15b65838cef0dfe 0x5a4688ccf71609))))))) (q (q (q (q (q (q (w 0xfcc175851d0b4e 0x299c67f88f90ace 0x1bfc583856d0a92 0x208c3ff8cef0d9e) (w 0x20bc024841d0f4a 0xd41ee456d905a 0x8540de804b05be 0x5e462687bd0422)) (q (w 0x1444407872b0a12 0xf8c1f483f905ca 0x1b1c5338cff0ace 0x2c5c36786ff12aa) (w 0x1ffc2a4889f0b86 0x107441384d31046 0x1fac416882f0092 0x134c6874b078ada))) (q (q (w 0x33ca67fc41d104e 0x5e4310821119e2 0x186467786cf19fe 0x135c0ff86af0f7a) (w 0x15b43f58b071052 0x15b6024841d09a6 0x2c1e28d85631a11 0x1ffc26b86ad0b5e)) (q (w 0x20bc024841d1046 0x1bbc34e856d105a 0x162c6884cf199de 0x158435685830a36) (w 0xa4441584d9048a 0x1fac65581791832 0x107426988230ffe 0x15242b68229105a)))) (q (q (q (w 0x20bc67885c30c6e 0x1bbc67d87d50092 0x9144b74cf199de 0x33c40c782910692) (w 0x5e44128cfb0faa 0x18dc2b085110a12 0x33bc37780490b86 0x33c620e882709a6)) (q (w 0x1ef41158d011141 0x208c2b0851d19e2 0x20bc024841d0f4a 0x33bc377856d105a) (w 0x93c64481ae99e3 0x155465c85bb048a 0x17741568d0b03d6 0x32cc3f585c30faa))) (q (q (w 0x1e94411820503fe 0x20bc024882709a6 0x68467786ff105a 0x1864414856d19e2) (w 0x322620e84d70d5e 0x8ac2ea82b50e99 0x1abc64487bd1967 0x10743d2882309ae)) (q (w 0x15b467881a1105a 0x2e4c1f18d0c9913 0x2c5c36385490192 0x2fb265cc049105e) (w 0x2c142dd8cf703d6 0x2fb60d0851b0b4e 0x1ef41158d010b51 0x32242a48bed1972))))) (q (q (q (q (w 0x10743d288230ffe 0x1b3c416882f0092 0x68467786ff0dde 0x2c4a2b6c56d19e2) (w 0x22042a14c8989a6 0x16b22b0c4d30ac2 0x22062dc870510fe 0x151c2b0851b19ee)) (q (w 0x31dc41685b31912 0x134c41187ff03fe 0x20a42b6801d0fd6 0x158620e84d70d5a) (w 0x1cac0ac8b9f1101 0x33044178561045e 0x20b42d98c890a8e 0x20a40ff8c770f7a))) (q (q (w 0x134c2b6801d0fd6 0x16cc18185428ac3 0x20a40ff8c77105a 0x134c2b6801d0fd6) (w 0xfa45e0880e8607 0x1c1c4e1856907c6 0xc0c28d8cf70b72 0x1ab441788230ffe)) (q (w 0x32242a3841d09ae 0x7fc63b882d0b66 0x15b400e87eb1052 0x8b4659430389a6) (w 0x1ef441685610606 0x20a426b81ff0d5e 0x107426987a51046 0xc0e2b6801d0fd6)))) (q (q (q (w 0x5643a68c970e55 0x1fac2e080710c92 0x2b7c3b64543803a 0x132c1f4814d101e) (w 0x1c244e1891f0ad2 0x5645cf85b90e0e 0x33043a68c970e56 0x150c0d985b30f7a)) (q (w 0x170420e882709a6 0x20b42b6801d0fd6 0x150e41783030a92 0x29e411982311a01) (w 0x4fc49c81590e56 0x208c3ea80710c92 0x20b400e87eb0f4a 0x131c2b185a88ac3))) (q (q (w 0x1c24382891f10fe 0x1cac0ac8b9f0b72 0x16cc3de8cc1045e 0x15242a185610366) (w 0x107441384d30606 0x15b400e87eb0b82 0x2b92181c82d105e 0x182c489441d81e6)) (q (w 0x77430445438b9a 0x208420e876c8ac3 0x107624784950946 0xfe41ef80670e55) (w 0x6bc611456d87c6 0x3cc3b645b39056 0x150421083dc8c13 0xb7c06989048843)))))) (q (q (q (q (q (w 0x242a305c3830a76 0x12c1ef470981a6 0x22060bc8505042a 0x286c482c1dd0445) (w 0x143c033835a95bf 0x2dda1adc22516ae 0x177c3774ae5892e 0x255e02f89568bbf)) (q (w 0x203a5cfc2e5063d 0x299c1f183e9189a 0x15241be89c30d8e 0x20bc0248adf1052) (w 0x322636385309847 0x323e2a481bd191d 0x7fc1a488291522 0xd6c0c78c230fd6))) (q (q (w 0x20bc0248303104a 0xce42b6880e831f 0x22d42b5865907d2 0x2c5c28983031386) (w 0x13321adc82d0092 0x2b7c414456d892a 0x63c39583f90d56 0xd6c413882f0092)) (q (w 0x2cfc3558828831f 0x3384395821907f2 0x209c0c7823b047a 0x63e417804906b6) (w 0x1b7c2d98cf90fa9 0xc0c416804915f2 0x277c1a48a909847 0x13746114cb383b6)))) (q (q (q (w 0x209465987eb031e 0x308e0368222831f 0xfa41fc86c719e9 0x15243558b1707c6) (w 0x20bc024818f1052 0x2f4424d84c6831f 0x247c678c56b0ad2 0x1ffc58b88971386)) (q (w 0x20b441780490f4a 0x99c11e872b07f2 0x63c11d823712c2 0x63c1ad8826831f) (w 0x63c1148ade831f 0x87c0e88cd286b7 0x1f5412281930542 0x2be436f85b30aee))) (q (q (w 0xd6c26e882b035e 0xc0c4128cb30fd6 0x63c114882d0092 0x334e2e98cec86b7) (w 0x34143c58b770176 0x1e9441187ff00de 0x174c334835099e7 0x203c1e8801306a3)) (q (w 0xa4414a808d19e6 0x5e40c9804b0faa 0x146c0de821f0446 0x32e4298856317da) (w 0x270c33d86c712ba 0x170c58b8af90c6e 0x1ffc1ad88290a92 0x12418187a51046))))) (q (q (q (q (w 0x63c114882d105e 0x12b4395435b89ee 0x2fb60248d0500ce 0x2fb265ccce707a1) (w 0x5e41128897123e 0x12458b88b509f6 0x209c181882d0a26 0x2fb60c7822906b6)) (q (w 0x2bb419e8bd91175 0x6745f6880f067b 0x270c45a865909f6 0xc0c3d287ff162e) (w 0x144c0c7882f0092 0x63e416835b104e 0x1cac2838ac100fd 0x159c1f183f90a22))) (q (q (w 0x151c0b582010ad2 0x6f4025853f060e 0x343c0bc8211042a 0x2c5c4e185c312aa) (w 0xd6e024818f0f7a 0x2fb615082a90b59 0xf8c2a3860b0841 0x16f426385b905ca)) (q (w 0x170c4aa882f083a 0x225c48f895d132a 0x1b7c2d987eb035e 0x63c3de804915f2) (w 0x33c2210c303105a 0x924210880f07d2 0x270c41787a50ffe 0x15dc44b891f162e)))) (q (q (q (w 0x12457c86df1056 0x1086181882d035e 0xf8c4108495098d 0x247c41788811432) (w 0x8540258505112e 0x10843ea8bed02f2 0x1b7c4158577048a 0x13740d7830315f2)) (q (w 0x2554416893710fe 0x63c3de80490b86 0x4e401a85408b67 0x1e2c2a381590c17) (w 0x14c02c85690e56 0x12c2d9880f07d2 0x5e41088215037a 0x91421087d517da))) (q (q (w 0x137441581af0aee 0x2554416830306b6 0x1b7c58b89c30b86 0x1ef449b887f15f2) (w 0x2c4a1adc049031e 0x2206670816b178e 0x203c5768ac310d5 0x143c28883391102)) (q (w 0x47c50248818a12 0x12c5bb80d3027e 0x208410b84951216 0x14fc1c1839b037a) (w 0x170c4aa882f0a7a 0x1ef40248af9132a 0x23e42ea453f831e 0x131c20e8ced0fd6))))))))) (q (q (q (q (q (q (q (q (w 0x14fc2a385650a36 0x20bc3d288230ffe 0x257458b89c3105a 0x12444b891f15f2) (w 0x10741f18bc0883b 0x63c3de822b045a 0x2f341c08082883b 0x1e2c283843f02b2)) (q (w 0x21ac02580590672 0x2cba1c0c8251416 0x151c2ad8565065a 0xe0c2a2853d03f2) (w 0x107440783e90702 0x19ec4e1888102f2 0x8bc3958049162e 0xe060c787bd06b6))) (q (q (w 0x106a20ec55f0b51 0x125424d826b1482 0x25420e8b050b76 0x20ac0d78b850aee) (w 0x8b4115838109ba 0x1b7c4ae887f06b6 0x1e944118af9126e 0x20b441780490606)) (q (w 0x198a04ac18f0f7a 0x1ae456e435b9a16 0x22ec2ca8bcf07e6 0x13ec0c1817d067a) (w 0x22d448f852b0cb2 0x1ffc58b88971386 0x12418187a51046 0x144c0c787bd105e)))) (q (q (q (w 0x2540bec827105a 0x297c251876c812b 0x203a0c1c2e505f6 0xcf61f183e914da) (w 0x125425186091041 0xb7c19e84c70703 0x14c43f581bd0306 0x1b1c4ae891f19a2)) (q (w 0x152458b8af9112e 0x1ef441780490606 0x16cc5e0433d831e 0x8a41f183e9101e) (w 0x107619e8829012a 0x2cfc68781bd0c45 0xcf441480950452 0x2c5c4e185c312aa))) (q (q (w 0x14fe024818f0f7a 0x1640de860b0f15 0x5e410a82110096 0x15dc3ea824517da) (w 0x16cc4158421101e 0x151c5ec853f09ba 0x15ac2b4851d0a36 0xc0c3d287ff083a)) (q (w 0xc74114882d105e 0x255419e8829012a 0x1b7c58b89c30b86 0x1ef449b887f15f2) (w 0x2560be8049031e 0xfcc32b8cf71661 0x1bfc36785650a56 0x23e40b4417d960e))))) (q (q (q (q (w 0x272c48f86ff02fa 0x8ac2a48cd10d92 0x63e0748a8482fb 0xd82108c39d07b9) (w 0x97c54c433d862e 0x277c11b86d486c3 0x27041b084e11966 0x76c0ff833d0c92)) (q (w 0x107607a8a8886c3 0x31ca210c14d1795 0x1db429fc2fb02ae 0x10740d784210b67) (w 0x1ef463b8cc10e9a 0x743f5882506c2 0x1db220ec82d012a 0x5640ab872b1852))) (q (q (w 0x1fac0388649027e 0x32ec10f4421803a 0x236c1c8831505f2 0xb72304c25f1382) (w 0x1bfc0c185bf0702 0x18240de85311396 0x743f5830304be 0x107441484210a92)) (q (w 0x5e45f64183812a 0x1c14122864310fe 0x6cc2dd89d5104e 0x60c41584e3035e) (w 0x20a421085490606 0x60e04a882d083a 0x1d342d9814d14c1 0x15240c187bd1982)))) (q (q (q (w 0x743f5841d1052 0x16341b64183812a 0x29e417882ef18b6 0x1d340de854911ce) (w 0x20a4416872b0eda 0x5640ab8939067a 0x1c43248361027e 0x209441187d518ee)) (q (w 0x743f585c10f4a 0xe064178183012a 0x25400e896f0fd5 0x1076417818305ca) (w 0x2a4437181bd1911 0x20ac0d7895f0aee 0x1074122825f04b2 0xd8441688290a92))) (q (q (w 0x743f58303104a 0x20bc0c182e5012a 0x56418f43618702 0x16b439582a90b26) (w 0x277448f86ef11ce 0x20ac0d785770dca 0x20b420e824504be 0xd843de8cc10e9a)) (q (w 0x20bc0c182e50702 0x25400e85c10fd6 0xdf20c1c8250606 0x10a2181c5491912) (w 0x2dda1b0c5890dea 0x14b423d438187d6 0x2654239441d8b7e 0x33dc0b4442192ba)))))) (q (q (q (q (q (w 0x14b64e1837c88e7 0x17122b6c3f90ad9 0x247c26545b38176 0x35c25182d10c8e) (w 0x170625b801d05da 0x7407284950be1 0x125c5ef4609896e 0x188e1fc85688c17)) (q (w 0x190e4398c2507b9 0x12f2323c01d15c9 0x5ec14846b98bf6 0x48c14b46e38562) (w 0x3842e246e5842e 0x5fc0bd85cd0e0b 0xb3c36086e505d6 0x177431b8955139a))) (q (q (w 0x16ca3a6c01d0b86 0x71450e45b3816a 0x1ef612287a5803a 0x5a426b85910aed) (w 0x1542e845918d5a 0x2096029880e8fab 0x108624a80e50841 0x1082413c4dd0801)) (q (w 0x108600e80e5128e 0x22060f981fd0a81 0xc0a49cc1c5059d 0x1b0c29a494789aa) (w 0x12f24e0c4d515f2 0x7444f4a0580b2 0x29060c68264943b 0x1df2440c0311101)))) (q (q (q (w 0x95a53cc7790b1a 0x125441d42578d9a 0x225426746cd90ca 0x2b0e0ec8b5c9533) (w 0x179a572c4071405 0xc9422a45e7800e 0x89407f4b078642 0x8a402581790416)) (q (w 0x58c04882568417 0x95e19c83da8123 0x16f2597c06d148d 0x155c2a04b31892a) (w 0x2d7666784ce8aaf 0x2d742518b0d099d 0xfa43944b5d8996 0xc2c3f24bc787f2))) (q (q (w 0x2bfa552c071154a 0xa2411a4aff8826 0xfac4084bcb8946 0x2f3626584cf092a) (w 0x4125efccc50f05 0x2f74658410582f2 0x1640944bed889a 0x254a614c0ad184b)) (q (w 0x26ec42449538302 0x1f2447587c498ef 0x2bb2475c7bf0f76 0x100a54ac403152a) (w 0x1cb252bc3e914ae 0x1e6a658c73b092a 0x12743314ca39946 0x914163449d8942))))) (q (q (q (q (w 0x9960c882648943 0x32ce27684e90b51 0x32ee41080bf0fad 0x2ddc4ca83a508f5) (w 0x17c2662c49315f2 0x3943e74ce787c6 0x27fe4ff885c99e3 0xa5a679c91919d9)) (q (w 0x93c163461f8c3e 0x172c2f680e699eb 0x17b60bc8c4681cf 0x335267dc3e7098d) (w 0x152440c4cd58302 0x93c209857a99ff 0x217c24a88369a0b 0x343648582f49a13))) (q (q (w 0x2f82245c48f0915 0x102c4f54be1865a 0xb560e282d49a1f 0x41a688c1430ecd) (w 0x50c5d94d138302 0x20443c6876f00b2 0x278c3fc4d158fda 0x52438d4d178fe6)) (q (w 0x6546704d198286 0x8540938b40832b 0x345268dc9550bf6 0x12f43cd4c17982e) (w 0x307438e4d1d8ff6 0x1643c24c1d9a32 0x8bc3944d198fd2 0x348627981769a3f)))) (q (q (q (w 0x1d9a691c143159d 0x2ece5d98c17982e 0x3282692c0530e55 0x28d43eb4d2789aa) (w 0x1c6411f8b549a53 0x1cf2695c149028e 0x3294696c1470286 0x30a41f48acc994b)) (q (w 0x2ece6608bb29a5f 0x34c63928a050e59 0x85428e815f11d9 0x23b6445822f0ad6) (w 0x34ce41d80e50ff1 0x1c6a69ac83302ed 0x3046608873d02a2 0x34de5f381f91665))) (q (q (w 0x305e3c28d19182d 0x207a69cc4a30ef5 0x2c3269dc76b0946 0x34f626784cb092a) (w 0x240a69ccd3910c9 0x1e843f387f912da 0x4a409384bd0152 0x524182490389da)) (q (w 0x1c740a38718860b 0x260442e496d860a 0x23c442e4d3f8e72 0x2044029872c9a83) (w 0x350c11782149a87 0x33fc40f4d458e5a 0x352614c8ce09a8f 0x352e3a5814d0ed5))))))) (q (q (q (q (q (q (w 0x1d3c6a6c4950eb9 0x2f1c3898cb102a2 0x35465558a4c9a9f 0x20e26a9cb631a95) (w 0x1dbc41e87a70512 0x205a6aac8011076 0x1d2c40e872918b6 0x207c67f85be9aaf)) (q (w 0x20b40d785bc9ab3 0x112404f41af905e 0x229a08ac10f022a 0xa8a224c4951542) (w 0x1546794d5b818a 0x204c44e889b07e6 0x227a679c7fd0f46 0xc7a6aec69d1982))) (q (q (w 0x2aba6afc15b047e 0x2b449b889b1292 0x22744a488de955f 0x358605688df926e) (w 0x15a2557c48f155d 0x16a26b1c56b17a2 0x24dc43f8b050aba 0x51c697881e9acb)) (q (w 0x22ac1f188de9a5f 0x1fa4224881091bf 0x26145e38a988893 0x8bc63e4a999982) (w 0x1cb263eccb11a12 0x2abc5564d67809e 0x10d42344aaf828e 0x22ec1f983ab10fe)))) (q (q (q (w 0x22ac55689370a26 0x2b2e26e8aca88d3 0x2aba6b4c2f903a9 0x28044084aaf9982) (w 0x2b40a38d2f146a 0x51c6608aaf11be 0x164c3804aaf815a 0x64406282a49a5f)) (q (w 0x12342bf8ac49ad7 0x9942704ac58912 0xa7c6184d6d82da 0x13746708b2511ee) (w 0x4926b7c4271376 0x120c069848f1542 0x2841d08ac51ae3 0x35ce6b7870114c6))) (q (q (w 0x12ba6b8cd710919 0x1f454c815b0882 0x2aec3858a991106 0xe5c018802b0886) (w 0x2842828d7110ce 0xa8c15085890b0a 0x281a1cbc4271982 0x17ec094812500b2)) (q (w 0x132c1ab86a916ea 0xdcc247829f0a1a 0x35c401a8abb135e 0xdce21389bb1982) (w 0x11942828bff1571 0xdcc05082a5152e 0x19da1b9c427072e 0x11aa1cbc32f0886))))) (q (q (q (q (w 0xe5c292470b97fe 0x161414d8a62872f 0x281e2138397872e 0x35d629284471575) (w 0x35c26b9c4271ae5 0x2ae40508a9b006a 0x2a6e1b984df14c6 0x81404a84271ae6)) (q (w 0x35ce55781471982 0x203c6bbc3e91155 0x281e6b78a069af3 0xd5c01a88c308d5) (w 0xa6c4d7846508c2 0x35d42c0858509be 0x35e421389bb140e 0x2abc0a38cc11ae6))) (q (q (w 0x281e55781829187 0x5ac26e8abd060d 0x2841d08d709ae7 0x35c62138d7314c6) (w 0xaf450384271536 0x230e0a38cc11186 0x13c1fc822f11b1 0x2846738a6c940f)) (q (w 0x2a6e0698197054a 0x29b221ec43d0a49 0x10f42c2829b14e6 0x29946b7848f1536) (w 0x109c4dd839b117e 0x18761ac861c887b 0x137c55c86ed1345 0x26ec21e861d1347)))) (q (q (q (w 0x27142a0443d884e 0x299455e8a6d14e7 0x5ac30e89a30736 0x60c21389bb087a) (w 0x51c66082051186 0x1a74201461d955e 0x203c24a8a0510f2 0x1fae410882f0fd6)) (q (w 0x17ec60b88a71a29 0x1254330482f8d52 0x198669a8965149e 0x3304632882f0995) (w 0x230e1178d30905f 0x1aa44aa85fb042a 0x26145e38d57099e 0x2e6c68a49a39982))) (q (q (w 0x1a742fd89271766 0x319441784cb0d52 0x2b340934a059982 0x34c0ad8985178e) (w 0x2a6e66081170232 0x2a6c25483bf0731 0xe6617f804303ae 0x2e745bf83890cc1)) (q (w 0x2f3441e4acd9a6a 0x2e6e2658d3d1962 0x292a550cc651541 0x2594527849501ca) (w 0x20f2525c1471a6a 0xf4468f4bb39a3a 0x8fc0ad8ad0979b 0x11745f08be295a3)))))) (q (q (q (q (q (w 0x137421182a30b06 0x27c1cc4be189e6 0x13cc5f0825b02ee 0x2f8e21184dd1626) (w 0x33044c288951735 0x1126224881e912b 0xc7c17f82fd1599 0x56c22488dd0452)) (q (w 0xa840508179112a 0x2f3410a48dd8546 0x2b366608985178e 0x25544c7833915a2) (w 0xcb4354869d087e 0x123c25483b90996 0xbfc0bc80431536 0x292c04f8ce102e6))) (q (q (w 0x2f8c46e825b0afe 0x281455787eb0846 0x2b460a3861d080e 0x143402283790b39) (w 0xa9c050845d112a 0x2a6c19684a8854f 0x1414231804308d6 0x27c61c82a7053a)) (q (w 0x3522021c4230576 0xc4452580430afe 0x2b4415d831b0632 0x18743f58407140a) (w 0x20ba021c147155e 0x162405084dd11ba 0xa7c67042a78546 0x237659284dd11ee)))) (q (q (q (w 0x119254dc2ff1abd 0x2252568c2a50a0a 0x1c2a592c82f1536 0x11942308ad106ae) (w 0x96c0bb8b250142 0x2252153c9bb054e 0x118405088e90106 0x110c011855907fe)) (q (w 0x1374292832f0662 0x14964dd8c390b0a 0x1aa43f486b91021 0x26145e38b9b17d2) (w 0x15641ff88e90106 0xd5c560846b0662 0xa6c46e846508c2 0xc6c18c83110a4a))) (q (q (w 0x10c4dd82a70576 0x51c557861d0fd6 0x1fe448188ba8087 0x268c07281a10fe6) (w 0x49c5d98d45042a 0xa944aa85fb02f2 0x26145cd80a10d52 0x292c54d81e3164a)) (q (w 0x20e0a38cc1140a 0x298c0bb80a11649 0x96c04184071376 0x18743f582050e02) (w 0x20e0218147155e 0x46401a85570951 0x2254022804703ae 0x30e426f86db0142))))) (q (q (q (q (w 0xa9e15d809f040a 0x8bc19088ed1a81 0x2ecc69883d118fa 0x25542fd898f1386) (w 0x1a7435180a30152 0x2e6c44a8d570d52 0x51c6608985178e 0xee467482028a4b)) (q (w 0x464019802d0952 0xe642928045008e 0x292c04f82a70afe 0xa1c2038423140a) (w 0x51c557861d0fd6 0xc6c15d82a90086 0xe5c04183110632 0x18743f580430106))) (q (q (w 0x143a021c147155e 0x1672022c57f08ba 0x116c267850d07c6 0x20e1f483d0808f) (w 0x114023845f0672 0x17dc43c867b0d3a 0xfc02c815b0252 0x2254224882f0482)) (q (w 0xa9405088cd1982 0x241a023c2bd0322 0xfc042807b138a 0x85c0de882f02b6) (w 0xe440bc81ab09be 0x9040b5816d119a 0x4a42fb893b112a 0xa9e660844900b2)))) (q (q (q (w 0xb443fd84951259 0x111433b439781a6 0x44404f832f0846 0xfc18f82e5072e) (w 0x132c417848f02b6 0x24ac34e82a7048a 0x16409485f310f2 0x28444a84490482)) (q (w 0x11c15e816d1982 0x8544618d1e8223 0x2e6c35489550bf6 0xd72153ccc1130a) (w 0xfc04288fd1106 0x108c50282a702b6 0x5e40d581a7080e 0xaf408882a514c6))) (q (q (w 0x1fac0218047808e 0x10e30e8aaf028e 0x132c042c3f91961 0xb5439a4111899e) (w 0x4a4027872d0e4a 0x44435485fb0bba 0x1fec072883c854f 0xa9e0a382a6872f)) (q (w 0x217a1cccc651559 0x11163fa88370c12 0x85c266804f1961 0x17dc43c893b0d3a) (w 0x4a44538d6688b7 0x23c222dc1c508b6 0x1fec3928c7d045e 0xde4442844508b6)))))))) (q (q (q (q (q (w 0xd640bc863307c6 0x330410287010542 0x14341bc863288b7 0x15fc22f452586b2) (w 0xf844e38a1b1106 0x227235cc39f0c66 0x101431386db8096 0x26ec0bb81d70aae)) (q (w 0xe7c35c835308ba 0x116c122825b054e 0x10c0c180a1028e 0x116e6608aaf0c3a) (w 0x108c2c284430d21 0xf7c1d983fd066e 0x313c1ac806114d6 0x327c348470b89ee))) (q (q (w 0x1c2c14f80450a1a 0xc5c03d404586b2 0x1564011823f0406 0xdc01583fd0cc2) (w 0xf7c1c1839f0766 0x1fa330c06107c2 0x2a6c0208c65176e 0x2b044dd8177047e)) (q (w 0x96c030866108ba 0x28422d80450e02 0x10c0c18147040a 0x1166608aaf0c3a) (w 0x15fc22dc6fb08c5 0x13dc5698359189e 0xa8c15281970e17 0x2abc1028183008a)))) (q (q (q (w 0x33041cc40458086 0x22a408847eb828e 0x20be30e81471982 0x5dc52584071375) (w 0x6d41bf8462912b 0x10403f41b58046 0x132a1bfc1b500c2 0x111c34e811718ca)) (q (w 0xcdc2c288790896 0x12c1a9845d0252 0x51c313863314da 0x319448841178142) (w 0x12a443981190096 0xf8c4e38405013e 0x155c2a08201022e 0x149426f839f03ae))) (q (q (w 0x45e27780a1028e 0x1840208ac100f5 0x30e45ca81170cc2 0x51c050829b053a) (w 0xc4418c831b0576 0x184020807a822f 0x45c4178895036a 0xaec04a831b0632)) (q (w 0x18745578cc1008a 0x11744e740458086 0xe7c31383e1138e 0x5b40a386db022f) (w 0x31945bb41b58142 0x27c1de811903af 0x190c1f189c7080a 0x1b6c1cf8cc10c4e))))) (q (q (q (q (w 0x148c0dd831d062a 0x1ae41a983590042 0x18740a381b5053e 0x28415e816d0086) (w 0x2abc6608095008a 0x1e843f385e68043 0x1540438271013a 0x4a406780cb059e)) (q (w 0x1aa42fd85eb0bba 0x233412284cf147e 0x1ec17280170356 0x75c07e815b063e) (w 0x150421781bd0052 0x21cc1f189c5066e 0x90403086270cda 0x51c050839f0042))) (q (q (w 0x5bc0b580430c3a 0x5e6608045057a 0x11ac589857f08c1 0x156a010c9c7138a) (w 0x15fc2a08461161e 0x843138bc1005e 0x861cf86b906a6 0x15044ec815b03ad)) (q (w 0x18431383e3138a 0x6ac0d3839f0042 0x51c00b82a3054a 0xaf40b580430c3a) (w 0x2abc6608095008a 0x5b42b888cc802f 0x4a410485348043 0x2a844e589c30ad6)))) (q (w 0x11140ad869d0d46 0x6e41f1807b099e 0x134c1c1802b0a22 0x3084535850d07be) (w 0x184120814706b2 0x2760508245054e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979736741134342),(11,4929207421727622873780040296030233),(14,516155),(15,954875282531164297),(16,1094503364593860777),(33,4929135621205344321724096146825241),(34,4929086102696525139479917014278169),(35,2709837303572606793703705367301553186027077663),(36,95),(49,118209916428351),(56,100066162352191),(57,13355924648408021327914),(58,8966185102140568354862),(59,386607293668168819817382511580898167783441),(60,673463562802440916150167601159),(65,1504253957890424846),(66,119856431865937),(72,34456821090472030252523526),(74,14362001470),(78,1434588700887479792500456898546985356205613383445052121113),(83,10603716638),(88,2268352339660451890939053325606752623699876118982595723289),(100,4612167960768430080062),(106,123615100178952994481725446),(109,3357640722424327807002),(115,163425615864568328805763137542),(127,95663820357678),(130,127558851551271),(131,13208386729564038815782),(132,703177750965524787600633831443),(133,936862532685258897),(134,102815747023002),(136,1585386925266288672),(138,6936786507619185672332),(139,4929207430493220608827018141892750),(153,87421510402193),(154,12618090912057635037206),(162,86441553675596823252877329),(165,46525008281619256032265559588387078161),(170,8929206034605851328662),(180,14905419600110310195234),(190,1393961289354206607810573524412768441015271458),(193,1753174),(195,95668182589486),(196,10847144907794660253702),(197,10847144912192706764806),(199,87971601817745),(202,1040455770951762088),(215,14020615484783001780284),(216,7674741838959682371724),(217,127008761110703),(227,1342104577880981547),(228,1342130966160048171),(229,1342130966965354539),(234,8966176069101918019757),(248,128452353101016640017219596),(250,842269349196808334),(251,783713754726244398),(255,129207784399023),(261,423372453121941519),(264,120410483581070),(272,120410080493661),(282,1585317650597388305),(297,193138595101796551330933891078),(298,11289920813158069854226),(299,936862535503691847),(306,73148535320217816925634729),(316,129207784661194),(318,1094498968963571893),(319,102816753819802),(321,16443408573),(324,58654720914826119164822609251382083613),(339,318540520673768282181824532086634934640662),(353,1058449279075877039),(354,15637741705),(355,423371354281492506),(362,777458686794480180998057615391),(363,103916399476766),(364,4612095889978104741919),(385,4612167957469895024682),(386,10603470865),(387,129207784276138),(391,15089720410960399024158),(393,129207314825403),(404,12470512451469747757074),(405,14794739153262386675778),(414,102816082641057),(416,4103507277820041862967444893888667729357242402),(417,133056342933609),(420,125357010673832),(422,12027664488512367419398),(423,968389382632554640),(424,252565762575990229080561827846),(429,20106601885204116591857456178595725346),(430,8486475169637231820950),(431,108207863961089854363459622),(432,1094498968896454834),(438,3936246243149934423819615822772047680729530393),(439,1094503917570736158),(441,22199132151156598960957072044537676191489700659231),(442,1058466322915647630),(444,15638077608),(446,28454928443),(447,4361233110410189112436002835841169),(448,3468402260457984098321),(453,1486237360290627659),(454,1486246156383649867),(455,1486246157188956235),(456,133605830852786),(457,114363102503054),(459,981886981669904411),(460,981870486982475808),(471,98967590600824),(472,128452353245149422426865676),(474,1026942225639629000),(480,13960339627),(485,100949253964441708053258310),(491,37782879880552540019073050),(512,1040455773099507878),(513,193520221151264),(516,12550840498),(520,1058472370632253582),(524,117572279118532840689778694),(525,12470404365078758055954),(526,63145347823023719496319548222385512474),(527,127006881923177),(528,8458542304514273436594186966491167),(533,133055739773139),(542,330790852624767425834570619687775412420639),(543,1040456873416392902),(548,539804123670748129926542778390),(555,8412692696942356586638),(557,8523422707028097286294),(563,1777878),(564,2515318406800500533303744607535136),(569,2535548816574497813501294384840738),(581,986403780672307293),(590,15052993575241854238749),(592,806196014372839450),(597,14832844956),(598,193520354983953),(604,124829265653053476420935767),(606,10551947470165694996494),(608,8296213655892576266989453028089870),(612,2332709864955979300660652827475993),(616,37783396497499386980827192),(619,194620672491619),(620,194621209362531),(621,194621209395299),(623,15705358563),(624,16242229475),(625,16242262243),(640,27586958531725566733702461551460960173513735553030),(641,15637995687),(645,118211393167510),(656,13282196222757367775272),(659,15638003880),(661,202318528970829),(662,24763940923),(667,3468267142023601274906),(668,1094498966815842487),(671,12550660253),(673,3367551376800435427685103380448792050972033058),(684,15906717900),(685,15906472108),(688,129206509232294),(694,12987070829528099323921),(702,3468402267056396288026),(707,73450877460089516103991465),(711,8634098664021563957402),(712,549957784193497929607120731413282958934050),(713,8412557571359201697937),(717,13724918087124272185396),(718,8597119583838905966732),(719,170161290366630199425215407732145036460061),(720,16443654356),(721,16443654324),(722,16443408564),(729,14351864157160289329175),(736,4611951758295341195293),(737,28991799358),(738,1751936541212688390),(739,87421711761550),(740,1769950939722170374),(741,1787965338231652358),(742,14315123789751604543522),(743,2312442300355490579888528234397714),(744,1823994135250616326),(745,1842008533760098310),(746,15089887040847405711394),(747,15436054633),(748,113812742340767),(749,3514655),(750,3547451),(751,1697916440328028202),(752,3350797),(754,3547409),(756,3514649),(757,3547417),(758,6161635893072045137962),(759,3547421),(760,232760535631260920716745457686),(762,2810143),(764,113812004143263),(765,3547423),(767,14499591230488700059682),(768,14647165183078376472610),(769,14794739135668052885538),(770,14499591248083033849922),(771,3187043),(772,37782289530698984778358806),(773,12765570287405265018909),(776,3350823),(777,247605539200129040543652315170),(778,1058470169931112618),(780,3350827),(781,51681207517201),(782,4929167807646365741611243524055065),(783,153521189446292954884379688974),(784,20334755902),(785,202317387661329),(786,13651113095330339184727),(787,129206576603278),(788,932333094467453073),(789,98967925784622),(791,309521584070553923360387235865),(792,1058470171944501402),(793,13960339654),(794,37783396492988639789695036),(795,3547447),(796,37783396497475194570670109),(799,3350841),(800,571996609764109536384279568406),(802,1058470169796755610),(803,3468397757407911215133),(804,102816552321087),(806,247606446115881701997610811420),(807,224308023312483),(809,14647165200672710262850),(810,16443482301),(811,14942313105852063088706),(812,1612355193965133894),(813,10551929453568162258970),(814,94905289007684416478355482),(815,50582837084174),(817,15052993570294320398402),(818,47833453879327),(821,13577366652532061610064),(822,1058459725644046478),(825,837701420219359255),(826,102816283861146),(827,8486475169637500305608),(828,100949254004974105169363023),(829,3481935),(830,3514703),(831,6775131975356348764950071230414920),(834,94905288935628472513347613),(835,111611168940174),(836,3394592767814343589910),(838,3514711),(840,1040450275608510671),(841,2842911),(842,100067236364351),(844,3514715),(845,73450729886136926427553966),(850,4464634540575400001568),(851,3948017612972844769342),(853,4612167955269932269616),(856,133606502392039),(857,124806986391724),(858,1612380482799722594),(859,10738720918),(862,16242221173),(863,1089970077414260853),(864,11585118260682304167978),(865,3416427),(866,4929066278123741773621262914387994),(867,3481963),(870,14630715485),(874,124806650757288),(875,309521584070549423609587621913),(876,8412557571359201657000),(878,127005338452137),(879,3416435),(880,102815075917966),(881,93696215411453015573782569),(882,51513710277886982325783510540131491867),(883,1040450275608436886),(884,1094503917571113162),(886,133605831188693),(889,102816283893914),(890,133605831123122),(893,1040456873416532166),(894,84625988077246846295220231),(896,8486331036855090659496),(897,1089990971021172886),(898,117570471193471488694116358),(900,1558330691610697802),(901,8966158069548157657238),(902,1067478470241165512),(903,1288059732078305294),(904,109416789780675346681192522),(905,51683221176382),(906,819750799357239312),(907,1540278906819895321),(934,170157800717126471842226497721177003540511),(978,3948026603128125538351),(990,6604416315229221642287),(1002,122406174417886809864421391),(1013,65892287042737804310470681),(1042,7896134252353080664079),(1043,8966176092743230144678),(1047,4929086102696156141548048040058905),(1075,1094495120471548102),(1076,1504246261309063238),(1077,183623744045126),(1078,1089984369185931345),(1079,196819561537571),(1080,125359158403281),(1081,113813011112078),(1082,91276186993368266130579473),(1083,3383655),(1084,3383583),(1085,8523413693780991590574),(1086,103366643826715),(1087,3449209),(1088,129204495949967),(1089,14564360401),(1090,1094503917638443206),(1091,34760085716187645504389142),(1092,4464634533976249663520),(1093,4464575988281746325536),(1094,4464634535076902141984),(1095,206716307144807),(1096,8486484160886587252763),(1097,2892063),(1099,28723363902),(1100,23287545918),(1101,3468267126628559306774),(1102,3468267126628559273998),(1103,27716730942),(1104,544999332894982200),(1105,12215115830),(1106,2914900850256788987918),(1108,23690199102),(1109,51682415722528),(1110,7600770183740147687454),(1111,129204361674911),(1112,126453501706321),(1113,86871082934302),(1114,3481959),(1115,34760565381074805980643366),(1116,936858684327338124),(1117,544999333499224126),(1118,3088695),(1119,1058466873409683663),(1120,4464634540575399854136),(1122,1094495670428688586),(1123,8523422700980246069390),(1124,3652689537967054798854),(1125,309517351944683000478742749198),(1127,4464575988281746374704),(1128,1026937277300465809),(1129,1035945575932575886),(1130,1058448728514674830),(1131,91277699689437103546294314),(1132,309517351538778067464444305422),(1133,1094478076094898346),(1135,62565379544790171776180246),(1136,8670739917045080899614),(1137,932355637073027214),(1138,101167351095319),(1139,193520354926609),(1140,71335035919336430667890831),(1141,846824135369770964982606520366),(1143,91277847263391892245962766),(1144,4612167954170420527136),(1145,282280554095039643588122443794),(1146,968374535870169230),(1147,1094498968695120022),(1148,14020088512500382261301),(1149,1657391190573965353),(1151,299616552599068435315392135216),(1152,4612231017210392854588),(1154,129204428857486),(1156,129758144102575),(1157,1558314196654440474),(1158,102266998014131),(1159,986391685037899935),(1161,6126015639875800311292665824362536),(1162,209463274078240),(1163,932341340871843994),(1164,123615100291544634567647238),(1165,87420771991598),(1166,36574286102342783025283097),(1167,3514721),(1168,767541564884103319508947787798),(1169,3449143),(1170,102266796490815),(1171,3383643),(1172,247606446115881703097323814946),(1173,3416379),(1174,86322065391674),(1175,193520221020192),(1176,120410617757883),(1177,8670996655768945770638),(1178,1040449725382910154),(1179,28186492990),(1180,94904624722236330264117295),(1181,3481903),(1182,13651113095330943262770),(1183,8929210537655118815386),(1184,1053910488633172043),(1185,1044962121573064870),(1186,13060772240176380764199),(1187,37783175096035906192629802),(1188,3449175),(1189,26296719400029275050680334),(1190,3383639),(1191,104576695564619044209549341),(1192,32039412254177977467813894),(1193,31133308122215975332732942),(1194,3547439),(1195,96768768712849),(1196,2892119),(1197,1589822351347335190),(1198,3416445),(1199,125356406612143),(1200,963869287847886934),(1201,14315123807345938333762),(1202,98967590600828),(1203,120960977592474),(1204,96218006151322),(1205,16309330098),(1206,10604380193),(1207,12617998514),(1208,13023680565607273906190),(1209,129207784546474),(1210,3468267139824309649430),(1211,96217939001494),(1212,102816082550934),(1213,1062978718233223343),(1214,932341340804694166),(1215,18136064257745605194104854),(1216,4612167954169078218769),(1217,1035891143395270680),(1218,927828394320977935),(1219,282281160255261575416230772770),(1220,103366642786331),(1221,2170465435547780508135207559380998),(1222,1585317652208418848),(1223,3383631),(1224,2892111),(1225,103916399673407),(1226,3416411),(1227,2842967),(1228,1094503917571162290),(1229,968388282987126926),(1230,2744607),(1231,31435871731111197426368534),(1232,819723859510845494),(1234,111613048217770),(1235,1040432130981970062),(1236,8486484121853924925523),(1237,8929260079443331440723),(1238,1612355193964904486),(1239,8966144560948835467414),(1240,127008761233447),(1241,8633787858466026315806),(1242,1040418382992457758),(1243,226506643931216),(1244,1040455772025569454),(1246,113812004274351),(1247,12987219475803794571294),(1248,34760565381074806249078826),(1249,3481969),(1250,15906513068),(1251,14295900304),(1252,1693422187489157176),(1253,3383659),(1254,3468267141473241481242),(1256,12416630957),(1257,100949106390486919353589774),(1258,37783212025555599678210098),(1259,3449203),(1261,32644945142697761582694417),(1262,3383667),(1263,1058472918575866025),(1264,8486484158686758821927),(1265,1693419988130259000),(1266,226507516346424),(1267,113812742193233),(1268,1657381842778980369),(1269,247613398103517356855681761286),(1270,59380607868960),(1271,360331405865566240),(1272,86869271273502),(1273,36574286205938771480215602),(1274,91277847263391892178780174),(1275,1099011914909573335),(1276,13651153631026661179442),(1277,6899906535768877908119),(1278,121510196510876),(1279,1053944579064004651),(1280,28412671625756449282711574),(1281,1540278906819895327),(1283,37782879745444551197974545),(1284,1585335794619645981),(1285,183623744045070),(1286,1693419988129865753),(1287,13208332681418425950255),(1288,3121467),(1289,12212194965348715659298),(1290,1711436585663037469),(1291,15772434587),(1292,1058466322848465038),(1293,15772434575),(1294,27716730939),(1295,27506014208585616442236954),(1296,194071923327032),(1297,4464575987180556722193),(1298,202317119217681),(1299,206716307038264),(1300,8412701700842472407194),(1301,8412701699742960402574),(1302,96216797241383),(1303,1058448728581857422),(1304,927808048926761015),(1305,202317119225873),(1306,68725584150560),(1307,19949416053143706691321862),(1308,247615514129579597174357114886),(1309,13651108582383788974135),(1310,11476926623),(1311,2951758292564691861526),(1312,73146875104243433854066857),(1313,837748699420827695),(1314,1094498968359354550),(1315,96218677321870),(1316,1089968428347703312),(1318,1089970077414260850),(1319,837768498281513018),(1320,981886985562701887),(1321,102266258841655),(1322,96768768688283),(1323,468424944083402784),(1324,927808051544481870),(1325,1058466323049865370),(1326,202322018664528),(1327,1711436585058926652),(1328,4612172441825786986525),(1329,1035946125889749142),(1330,1094495120404332698),(1331,1657393389530382384),(1332,3449191),(1333,1040449725315760270),(1334,13960339611),(1335,96768768606367),(1336,8412710711340798935190),(1337,1058460824954568874),(1338,936862535503962271),(1339,103365905481785),(1340,1089956879851757596),(1341,129204361674894),(1342,1914089222441615402),(1343,932356186829086879),(1344,2028404386284037923462673126932486),(1345,93695994050526330485137430),(1346,87971601793169),(1347,123615100178952994213257234),(1348,1094503914618151066),(1349,102815948423322),(1350,93694961032856553415655455),(1351,127006881423399),(1352,846779546095444138),(1353,103366643761311),(1354,486445940535320608),(1355,1094495120471548054),(1356,510079054068537108544834756630),(1357,101166680875153),(1358,1058466322915647686),(1359,96218006151325),(1360,1292652950292512800),(1361,86441406115155582617075737),(1362,12215107647),(1363,133056142303399),(1364,120960976576539),(1365,4612231017210527072312),(1366,51683221028896),(1367,5829594513489101316121),(1368,567652471836953652352421959925243681923154),(1369,562999986703908926),(1370,102816485294234),(1371,127007620407462),(1372,133605831114962),(1373,14765744338),(1374,133605361377451),(1375,1630371791766306890),(1376,13356040329),(1377,103366643802269),(1378,8966176086145354850458),(1379,819705164121686048),(1380,1058470171944542412),(1381,1094503917570973879),(1382,6775072585668895821135143802101798),(1383,86441664356061815668711446),(1384,69823841872943679930818710),(1385,1040449725517127830),(1386,14020088509751536091181),(1387,1540294300586926150),(1388,10551929453568162258958),(1389,1099011914909311159),(1390,202317388111945),(1391,129207784308911),(1392,986376289995956366),(1393,95660598894623),(1394,1540347076876361759),(1395,133604757151925),(1396,120960977617099),(1397,468426041514524689),(1398,202317388120143),(1399,309517956149306867213540851746),(1400,1585318751183118368),(1401,103916332564659),(1402,1657393389530579024),(1403,28413114347620815381717014),(1404,27918057534),(1405,563001634628829213),(1406,36573474423075646063656985),(1407,104576695600647841765384221),(1408,833266548055834670),(1409,100066296061976),(1410,4612208495364099768382),(1411,1540282755446235158),(1412,51683221168190),(1413,37782916783059432370339869),(1414,113259362353233),(1416,113810125045910),(1417,15839617250),(1418,113813011087519),(1419,28454928446),(1420,14564360391),(1421,1026919682832416934),(1422,309521584107551009145864208432),(1423,810742502202261534),(1424,9039940540592490430638),(1425,15975159621249294188566),(1427,14020088512500852416604),(1428,1022603762376506637685833195594),(1429,8929206035155875692742),(1430,111612242813070),(1431,113811198918825),(1432,1711436585662898236),(1433,1094504467595583690),(1434,120410617364623),(1435,12322848430735546228806),(1436,990912328102043805),(1437,129207382007962),(1438,129207382007965),(1439,129207784317098),(1440,711647909250457630),(1441,114861530230041754171211821),(1442,13872514559910773325917),(1443,4612208487667383894048),(1444,120406858768467),(1445,222108463186019),(1446,120960977551517),(1447,1657391190238691376),(1448,113812742193227),(1449,1094495120404332701),(1450,98967590600728),(1451,127008761258150),(1452,133053592027315),(1453,1089973926376063130),(1454,12987435655186334072864),(1455,129205234262173),(1456,6369280803736156874078513518837819),(1457,6174662718),(1458,129205167038618),(1459,896335087443214807461178212459),(1460,8929264583050610270409),(1461,916142128071780891859564265587),(1462,120960977158219),(1463,111838699131638170830815314),(1464,1094477526137757862),(1465,69823878640316744065187990),(1466,1026942225773822109),(1467,423388947876921376),(1468,87971601793039),(1469,8560329705972183711912),(1470,8929260061856581927062),(1471,1053941280395296874),(1472,8929070911221921120426),(1473,391857152744218649),(1474,4280162592940142247998),(1475,127006881423459),(1476,1094473677444317352),(1477,563008784273473615),(1478,708130114515642441191771029529),(1479,282281160255261593010900140098),(1480,10671595662),(1481,1657393389530579023),(1482,8965950886371300622508),(1483,9003105606939157643476),(1484,73450729886136926427529384),(1485,12987489725869653213216),(1486,927840490828922958),(1487,101166882226237),(1488,8486430115490425069607),(1489,114905274089534),(1490,1044962122311327951),(1491,932333094467485841),(1492,486440440024006673),(1493,202866204213280),(1494,102266259095598),(1495,32040223946947669793529928),(1496,114363102478481),(1497,86446239720618523787264014),(1498,127008023118031),(1500,1040451924875935951),(1501,194071050715184),(1502,8412701696994047139994),(1503,13651153627726985224245),(1505,102266795712559),(1506,14020088512500852293692),(1507,13825605713),(1508,1058466873409667279),(1509,2535600816706272825027474986606609),(1511,247614002861602096447494873094),(1512,309521583849251543470790049826),(1513,8929151935873978343439),(1514,193528073011292),(1515,981884786002575423),(1516,309521584144417456451582492706),(1517,206716306530329),(1518,117659958239255),(1519,7600878300365559554063),(1520,4929212388298892449780932785135794),(1522,87971601817742),(1523,1094503917571096746),(1525,1058448728716075162),(1526,819741999438946327),(1527,96218408689806),(1528,14020088505352482938909),(1529,8633913996085943459883),(1530,6174523424),(1531,6715425585332479049791),(1532,986391685037899933),(1533,409872648215175194),(1534,100059182276639),(1535,133605831155925),(1536,1035883993079472151),(1537,1058449279075868826),(1538,1094503917571219669),(1539,113813011087535),(1540,1035927981598785678),(1541,1058472368484507790),(1542,12214255646),(1543,124807925784691),(1544,10470162465),(1545,3468402267056396386336),(1546,1094478076094881962),(1548,11437499272096421175334),(1549,64987400652649227045126286),(1550,86871888756769),(1551,1896072624640639014),(1552,1040455773166624934),(1553,113811266068650),(1554,708130115142863273691581767702),(1555,120407261962382),(1556,5801001905668814834171443130130457),(1557,102816082567322),(1558,711654509138894875),(1559,1040432681274695830),(1560,1094498968963571890),(1561,93694038682141518159069203),(1562,8966135553749580988598),(1563,1089973926376104090),(1564,133605830893746),(1565,8485749997727039873047),(1566,128658095792295),(1567,6936795525814831874208),(1568,1612398074918617126),(1569,1094503917638443174),(1570,1878064824006098994),(1571,3468267135425726201894),(1572,12416573609),(1573,1035926881885814886),(1574,109415461452999943349174379),(1575,125908511481958),(1576,32342123337931752686624782),(1577,10469744731),(1578,486423397526667281),(1579,102265050841121),(1580,1711436585662644269),(1581,4464575988280135458833),(1582,837769590141607959),(1583,8486340022608230563896),(1584,6863008549519725232191),(1585,837755298839748666),(1586,14631010397),(1587,381132867843024945417094249919360106897415),(1588,1089984367642452046),(1589,8929278042715825545322),(1590,1089950282781990928),(1591,8929205985121787617370),(1592,846779545021571226),(1593,103366643679391),(1594,8929066404873380380826),(1595,15369650290),(1596,100066228953135),(1597,8486321992267675230262),(1598,579421830155952260807871815712),(1599,963870386554134682),(1600,2028466291749516073564784185065478),(1601,1094495120403939471),(1602,130307765969102),(1603,1657391190574424112),(1604,1914089222441812010),(1605,34760011924705548123193369),(1606,3210093795282249842713),(1607,6309349481992537489470),(1608,1053929182612791326),(1609,8043492043707663343646),(1610,104576031423286146071388186),(1611,486440440023949329),(1612,972895731106365598),(1613,990912328639144093),(1614,102816149790865),(1616,13355929156955920621615),(1617,119857371389982),(1618,10604478497),(1619,1094503917571219657),(1620,1094498966547349654),(1621,11812593830),(1622,851272699154243614),(1623,1058472916629209118),(1624,119856431865872),(1625,25233924197),(1626,968376736504078478),(1627,102815008735374),(1628,6774896791232620848010111700557838),(1629,8043744286519219970071),(1630,14905496164052754554914),(1631,115459191160925),(1632,10603716655),(1633,113261912137782),(1634,3468397755758845100058),(1635,1540294300586926102),(1636,837769597994262591),(1637,100948516031621766676881415),(1638,6125867125761139547940346212507662),(1639,927827294809628700),(1640,13356005718149585920047),(1641,309515236398254127623461552134),(1642,108202698242195238399959087),(1643,56826413437437686773571754),(1644,1925349),(1645,1035941172315086919),(1646,1035945575932321934),(1647,11812593819),(1648,127008760987814),(1649,133603213631661),(1650,927841589534507071),(1653,463918595676831766),(1654,15053106169082238533698),(1655,3383358),(1656,6863008500583537827867),(1657,2297146912252430067945674486731750333120503830),(1658,4243174508307478405146),(1659,14942425704639981224002),(1660,127005875372207),(1661,1585318752055582793),(1662,222109000056931),(1663,1053955570891857998),(1664,2535600817310809674953263623241762),(1665,309519467970790291087813050434),(1666,111829881506892948957519927),(1667,963870386419318807),(1668,128657491050589),(1669,123617129618052973334986786),(1670,7018496128474099116123375454617626),(1671,19109680895795185690677187267669409798),(1672,837755296490463263),(1673,108203104088588605979025455),(1675,13872987473606244515896),(1676,7600896314764337471503),(1677,71947670249131091943403958975269650446),(1679,927820693310414895),(1680,130304208896168),(1681,10551960980964509982742),(1682,7895855029178331422735),(1683,109412029912708484048576559),(1684,8043600139993183862816),(1685,810745250980306975),(1686,10469253151),(1687,4665518766021869623972311095115921),(1689,981886981401468955),(1691,1094503917571096749),(1692,10469965917),(1693,113260167405646),(1695,70727473672764965364662304),(1697,8043708236831480209423),(1699,128656685768782),(1700,8523413677286706536616),(1701,113260167282721),(1702,6241869848),(1703,8043708236831748767777),(1704,4908788834487855891948499601178680),(1705,927827291319812129),(1706,874058815791048191804841869375),(1707,8486430094600778137656),(1708,14020579451587936239676),(1709,963871487609421982),(1710,194074406273071),(1712,515045621722262984529811857433),(1713,7464236255726741517752486557253666),(1714,37783396497492239417221182),(1716,1094503914618151085),(1717,8523359633541422194846),(1718,8929246551057766998185),(1720,40380067280506402352623332170592944159),(1723,51682348613664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117c06983d50071 0x7c2118bff147e 0x20403d83e307f6 0x137c3f5815b007e) (w 0xa9c1208061013a 0x18740a380a1053e 0x2abc66080950086 0x914102816b03c2)) (q (w 0x7e02280170042 0x18419b83fb0725 0x142c26f882f11ee 0x5c010801f0e16) (w 0x10c022816f012a 0x2e5200bcaaf1982 0x45c5e3401f8576 0xb463285f100f6))) (q (q (w 0xbec06980fb004e 0x2a240b681ab062e 0x2b2c380869b12de 0x2dc415180a1012a) (w 0xe612f8d69003e 0x10241c88ce30da9 0xaf42c3404384be 0xe4021c4090086)) (q (w 0x3304102801704be 0xf5a00bcaaf028e 0xeba01cc4a301ae 0x34ea022c9651aa2) (w 0x132c267809d87d2 0x206c555881e81af 0xd64627845a822f 0x1fa4679881e836b)))) (q (q (q (w 0x357426584cf07d2 0x2ee45b441bb9982 0x2e9437d843f06f2 0x75e27b8359189e) (w 0x251a100c39b04f1 0x218442b885d13fe 0x1f2138c7f910ca 0x121c088815b007e)) (q (w 0xf7c22e8ac1197e 0x123c02580d3123e 0x227444d889707c6 0x2840dd88ab155a) (w 0x2abc6608095028e 0x1ff4669881e807f 0xfa41f988130f46 0x2a445484cb099e))) (q (q (w 0x51c0dd80a98146 0x2a7421641bb9982 0xd6423184391106 0x25400b81bb15a6) (w 0x9e601f8aaf1982 0x138c0dd84f70369 0x330404a801704f2 0x2df20dac03f155e)) (q (w 0x6d401f8017040a 0x6d60b68264807f 0x1cec39285491a4d 0x6c2132c7350e6e) (w 0x32fc015811102b6 0xf7c1ee845d090e 0x4a4092804b01a6 0x123c0a38cc10142))))) (q (q (q (q (w 0xf8c2ed891f16fa 0x6ec4558897155a 0x2abc0a38cc1012a 0x5c01f82bd036a) (w 0x280440e403f840a 0x9e650081168377 0xb7a14ec2590811 0x45c40e42a783a6)) (q (w 0x3ec5508124822f 0x1b5454d8b6501a6 0x77c30a43538142 0xd4c670829f12de) (w 0x28045ce4353853a 0xde417c896e86f3 0x138c14e8ce1053e 0x28454c8cc106a6))) (q (q (w 0xc4414d896e86a7 0x1b54322435386a6 0x554568437996ca 0x3ec01a8545154e) (w 0xa9412c81df06f2 0x13c428341558546 0x2a2c19c8b730727 0x85c0698acd037a)) (q (w 0x1a744aa8d1b131e 0x26145e384cf0d52 0xef615281791982 0x15621eacd771739) (w 0x2a2c10180fb0e06 0xbe411f81d30082 0x55427183bd07aa 0x10666082a304b2)))) (q (q (q (w 0x17ec09380d3054d 0x1641f484cf0d52 0xaec1888045022e 0x2541a980410552) (w 0x2abc00b803f1982 0xb41bc4041828e 0xa741cf81df14d6 0x10404a81d709c6)) (q (w 0xfc00b8aaf1982 0xa9c069889a8083 0x9641ea82f902ab 0xaa413c42038142) (w 0x2840dd82030e02 0x5c01f81471982 0xa920ddc2050082 0x9e61028203832e))) (q (q (w 0x9e41548d77022d 0x5c0a38cc10376 0x31b444741178082 0x21020ddc7391162) (w 0xebc36c86bf1176 0x2840aa427984b2 0x9e4101815585f2 0xdfc0dd42038e02)) (q (w 0x227c1f183f90dde 0xc6402281551156 0x25410182a90576 0x33041028041022e) (w 0xfc00b8aaf028e 0x45e4b38c648083 0x55617d815b063d 0x9040aa88a901ad)))))) (q (q (q (q (q (w 0x24d2101ccc11532 0x138c1cf81df14e6 0x2dcc05082031842 0xaf40b7816b0322) (w 0xaf4054820284f3 0x51c01f80411982 0x9040aa8cbe8153 0x13c1ef81bb08ba)) (q (w 0xf8c37780d30096 0x2ab444f889b113a 0x80e15e80a11156 0xf740dd802b00fd) (w 0xae1f1804b009e 0x6f416f82fb022d 0x1bbc536802b042e 0x227c1f1848f12aa))) (q (q (w 0x69c4558aad0b86 0x80c15281790356 0xaf404a82790152 0x2abc0a38cc10082) (w 0x118a00bc03f002e 0x77c2a2402b86b2 0x10644f89e4807f 0x1fe2308b1908c9)) (q (w 0x1fb204ac5130081 0x56c08940a998c6 0x69e1208d2e822f 0x5c3c48cc11aed) (w 0xc0c28d8d028357 0x7141f480c916c6 0x330427b836f0f2a 0x1e643cd878f0f0e)))) (q (q (q (w 0x16c44db42038ade 0x144c45d8b63113e 0x80c3c9427987d2 0x1e6c3c2879904f2) (w 0x30e2101c0171982 0x297418f42a79a92 0x6d42d48cad17a2 0xad424d86cf0dde)) (q (w 0x2aac5b1889f0552 0x1e4c101879713e2 0x32941f4879904f2 0x1e1c66081ab027e) (w 0x5c3c4879b0efe 0x16e41758d008357 0x257466888fb14be 0x1a8c34f89cb1386))) (q (q (w 0x80e2a484cb0d3a 0x126c4558b8f0605 0x1e540e28203093e 0x1e1c660856f06de) (w 0x1e643cd878f0efe 0xbac0b4435389ee 0x1bfc67b8aef0b76 0xadc15a83f30936)) (q (w 0x2aac4558aad113e 0x1e3c3bf878713e2 0x5a21bcc7990f36 0xadc6438cf70456) (w 0x165c2d883f30d9e 0x22ac556889f0082 0xd4c3c985131176 0x1e1c66083790f2e))))) (q (q (q (q (w 0x1e643cd878f0efe 0x1754115891286a7 0x23ec47c86af0c22 0x255436786ff09b2) (w 0x7142e1889f0606 0x15bc1b787950a92 0x1e3c3bf8cc1050e 0xdbe27b87990f36)) (q (w 0x225c48f8d65098d 0x1314577856886f3 0xc7c11483790936 0x6d42d48cad0a36) (w 0xadc15a86cf0dde 0x27c4555889f0552 0x1e1c660836f0f2e 0x32943cc879b0efe))) (q (q (w 0x5c3c28353027e 0x1c0412d8b1e86df 0xf7c6518bd486ff 0x134c32c83391432) (w 0xef6336855b1626 0xef43ca87bd0041 0xdfc120831f05ca 0xaa43cb8a9b00c2)) (q (w 0x1044f8891f14d2 0x144c45d8897126e 0xc1438e836f0f26 0x1e641a9813f194a) (w 0x1e1466082050356 0xb5c4b741ab802e 0x79c489435384be 0x5a42dd860f0456)))) (q (q (q (w 0xfcc24d8cf715de 0xadc15a89550dfe 0x170c44f88ab155a 0xa1c3cc89f11556) (w 0x1e3c3bf87871982 0x1e6c0d583530f2e 0x25ba15bc4f7002e 0x1c741b7c31f0b26)) (q (w 0x4fc652830505f6 0x6ac00b8791056e 0x1e644f888ba856f 0xd4c3cb82b70f26) (w 0xade00b81ab1982 0x236c2698c8f0f29 0x2aac3cb85391596 0x2c7c17c82a91982))) (q (q (w 0x1e640d582bd0576 0xd4e00b879b056e 0x7560ea84df0a71 0xbe41a98aab0f2e) (w 0xaec15e8b1f0f32 0x33043cd82b70552 0x329200bc1ab002e 0x25c20d5cb5505fa)) (q (w 0xade02784ad045e 0xa8c2c48be10189 0x13745aa8b1304b6 0x1cf412285c086a7) (w 0xd4c0b88a9b0722 0x33840bc82b70e32 0x1d743a38cc109ba 0x356c21e8372856f))))))) (q (q (q (q (q (q (w 0x2a6c3a78b5504b6 0x80c38c873d092a 0xadc3ab8a070072 0x1d4427b8cc1040a) (w 0x1d6c3ae87470e82 0x35c40234039802e 0x330426e8d6b1842 0xb943d240478322)) (q (w 0x1c64120815b063e 0x1cf40238757140e 0x64415082450b82 0x1d1c3ae8cc10072) (w 0x7142f64039802e 0x96c3ab82290542 0x6ac5aa8353063e 0x4fc00b87471982))) (q (q (w 0x1672023cca51536 0x14245898029190a 0x13746b583071842 0x1e943ab41ab8322) (w 0xc7c12282e50356 0x11c0c882410542 0x52465287191536 0x5c3a38039027e)) (q (w 0x11e180831e8073 0x23e412585490b21 0x18f40d5c2b902ce 0x16a428d851d19ee) (w 0xde437786ff0dbe 0x1634555889f15f2 0x1d1c3ae87590eb6 0x80e3a887410e92)))) (q (q (q (w 0xbfc36a8d211625 0xe410142b785fa 0x13dc00b8cc1050e 0xc06114831e8073) (w 0x1b3c1a9c5131449 0x1d6c38c8755113e 0x2cfa1b9c0171982 0xadc18f824303e6)) (q (w 0xdce01c837283e7 0xde6380825b16a9 0x180c195855515b9 0x16542cb82b90c76) (w 0x14ac377888f0082 0xcae44f86cf0a26 0xcaa1bfc3a116a5 0xa1c54d83790336))) (q (q (w 0x1d543a487410ea2 0x2394691432b8eb6 0xde6696873d0b82 0xcac3ac858d1175) (w 0x1d5444b85db06f2 0x8143a3875d0eb6 0xdcc01c80171982 0x5ac12080468073)) (q (w 0x1524643404782da 0xdce39d87350657 0x293c4b285c10ee5 0x31aa1bcc24502ee) (w 0xe439f43bd8a92 0x5f42a14039802e 0x1b3c37f88fb11f2 0x334436589cb12aa))))) (q (q (q (q (w 0x13743ab81c50a92 0xa1c27b82a709a6 0x1d243a087511982 0xaec5aa81e30eb6) (w 0xe43a3875d057a 0x2543aa417d802e 0x1d6c1548cc102fa 0x1d620bec0170072)) (q (w 0xaa4660817d1556 0x5c01c875d0eb6 0x5f61178aea8073 0x2c12153c0170eb5) (w 0x97c4b743d58a92 0x125464d874e87af 0x15e41ea8407091e 0x25bc5af82450eae))) (q (q (w 0x1d642c68af90dbe 0xe466082fb07ae 0x2b2c02143fb802e 0x1cf2202c25f0087) (w 0xa9c66083fb15f6 0x5521fdc0170eba 0x1b3c1a98719034e 0xe46608205113e)) (q (w 0x69e00b87550ea6 0xa64204c92d05b9 0x138c1ea8ce1092a 0x10f61608b5f0eae) (w 0x7543ac858d1181 0x97c07782dc888b 0xdba225cd2d05f6 0xaf421e436f85f6)))) (q (q (q (w 0x112c3ac858d06de 0x52438c875d0ea6 0x10f669682fb027e 0xaec15e844516a9) (w 0x1d5428981a70552 0xfec69682fb087a 0xe400b8cc10eba 0x128c3b94039854e)) (q (w 0x1afc5bf83d502ee 0x1a745ae41a792ca 0x1dcc0bb42a7913e 0x22ac1fc81ba87f7) (w 0x299a0ddc89f0dde 0x188c39c443d9162 0x5c01c873e888b 0xe7403583dc802f))) (q (q (w 0x2c342518cce8073 0x116e2a48c968897 0x2f1a22fc3f90e35 0x117a284c3e307be) (w 0x1cea285c8ab15f6 0x142e28585238c36 0x8bc22d45259822 0x116e3a387250fea)) (q (w 0x1fbc3d08bcb0ff1 0xc1a29cc01d0fce 0x55c0f9816b147a 0x1224247871283e7) (w 0xc45e388ab1a9e 0x55c074813900d6 0xd469b4543802e 0x286c27988f502ee)))))) (q (q (q (q (q (w 0xa9412d81911626 0x155e26e80c10546 0x15661f18039178d 0x304400b83991156) (w 0x1ac43f945438a86 0x31540be85470a26 0x1c943fc845b02a2 0x150c00e87470ff6)) (q (w 0x90c44081388a87 0x55c15b831f01d2 0x2f1c01c8c7c8487 0x5c4558aad07c6) (w 0x2de410b40398a46 0x1c9439a81c501d2 0x80c0a88038856f 0x5e458b893b056e))) (q (q (w 0x55c12184e319c2 0x5c27b8205050e 0xe62928543036a 0x5c26785590221) (w 0x5441a98202836b 0xadc1328732856f 0xa1c0f98271036a 0x1b1c4e184e1002e)) (q (w 0xe444f869d162e 0x6ea0dac543040a 0x150c01c81b51822 0x7cc6b682428073) (w 0x1fdc22d85390ece 0xe400e87fb0e4a 0xe600b82050a86 0x2d8a0c7c159031d)))) (q (q (q (w 0x2e8c53641b598ca 0x6d46a580650272 0xd820f9cc650732 0x4ec09c829f01ee) (w 0x13742ab8ce100ba 0x99602e8c268487 0x1fa422983390bb1 0x36c34e8389129a)) (q (w 0x1fd43f6814d0996 0x7cc00e87470ece 0x28406080d30306 0x99409d813918ca) (w 0x63c023824300ba 0x36e01c801702b2 0x352a0f9c05d0d0d 0x90e6328aad036a))) (q (q (w 0x1fcc3f4814d19d5 0x90c00e87470ece 0x284060818311a6 0x17413281f3054a) (w 0x63c02380db032e 0x5c01c8159040a 0x5c0c78038808f 0x1de431a877a81b7)) (q (w 0x80c556814d0efa 0xcb445c419798ca 0x1dda121c9c50ab6 0x1df43bc877b164e) (w 0xe6457c814d12ba 0xc7c11f82430a82 0x564101819705ca 0x322c3f6419798ca))))) (q (q (q (q (w 0x743a387f70ece 0xcc01381970407 0x7cc09c8c6501a6 0x5640c1805d04ca) (w 0x174060813a832f 0x9c66a98aac8487 0x319446980d30406 0x17413281f30272)) (q (w 0x90c0c1819709ee 0x56406d8047050e 0xc6c01cc039002e 0x36e06086b6808f) (w 0x1ec040837b0045 0x9c00f823f0047 0x17409d81390536 0x150c0ac8039057a))) (q (q (w 0x163431c4081802e 0x1fec3fb87f90ece 0x740224197803a 0x9408a82ff149e) (w 0x142a101c0e90272 0x5c1018c11032e 0xe415e82bb0552 0x65a023c0470102)) (q (w 0x80a0cbc01d18ae 0x8fc022420382b2 0x17409c80270046 0x11c101819702b2) (w 0x20400b82bb057a 0x1cda01cc0390552 0x2094395404597a6 0x1166a18045110e)))) (q (q (q (w 0x25341e784511a49 0x133c1c1869d131e 0x34ec2258489080e 0x2042023c48f197e) (w 0x206c3a587a30162 0x2c1c4d583451032 0x203a040c68908a6 0x1db4414882118a2)) (q (w 0x253402280810e56 0x132c34e89dd124e 0x2060dc82c4808b 0x255a058c15f1979) (w 0xa1c5f641b98472 0x8e600e82d08407 0xb3a11fc01d05a5 0x741874243803a))) (q (q (w 0xade00e86848537 0x257a162c01d11dd 0x12fc4e942cf9082 0xb4e25d83ca85a3) (w 0x2e3217fc4b10c15 0x12d4578430f8616 0xdee258856c86c3 0x24a21ccc1610c25)) (q (w 0x7446c43cb82c2 0x148e0a6863888b7 0x30a2292c1651a01 0xc244a944bf897e) (w 0x150e00e89cc8a73 0x333225bc4b70be1 0x12cc2644557803a 0x13260b18a808967)))))))) (q (q (q (q (q (q (q (w 0x14da261c4c31401 0x12c44434537803a 0x15b6184861e8ab3 0x1b922b8c01d16c1) (w 0x20c46aa457f861a 0x108625884208b0f 0x2a0a258c15715c1 0xc243714591803a)) (q (w 0x12d625a8cfa8b27 0x32522cec30b1519 0x7449c44bb8976 0x149627685248b83) (w 0xb5225fc30d097d 0xc3426142d5803a 0x130e018893e861b 0x1bca2f3c0f5026d))) (q (q (w 0xc6c12f82a3025a 0x17c61ce893e8bdb 0x83439d88f10e69 0xb946ac83cf00a6) (w 0x24fc1c1803705be 0x17b41538bc7008e 0x257434e898f0072 0x55c0ac8b5d0d3e)) (q (w 0x11e00b80a1027e 0x17c419c895b0221 0x28414f84010a1e 0xbc09e420d89c6) (w 0xb7c0ef820d027b 0x4fc0c1831705ba 0x5c01c85ed02b2 0x16f41de85be841b)))) (q (q (q (w 0x17c402343bd9a7e 0x319466e8044808f 0x4c402380a1050e 0xb7c0ef850b0582) (w 0x4fc0ab8159062e 0x5c01c85ed041a 0x5c18b82df027a 0x5c01c80f50072)) (q (w 0x6bc09a8862808b 0x25344ae82e5077a 0x1a7434f858718e6 0x4dc050850b0222) (w 0xe400b80f518ca 0xbec6384047808a 0x130c09c411181d6 0x3044023413181f2))) (q (q (w 0xe400b81110262 0x3d45424047808a 0xe400b8047026b 0x16fc4314047808a) (w 0x6bc2c385470ab2 0x2574153854105ca 0x1ac0ef803118e6 0x4dc05084cb0d3e)) (q (w 0x11c07a8c650272 0x304401c8017008a 0xe402281310222 0xe400b8135002e) (w 0x2a240104045808a 0x97c2028b9901ea 0xe400b8205008a 0x97c671801e8043))))) (q (q (q (q (w 0x8601c8021008a 0x11647a802f0219 0x116022812f1969 0x179c0108039002e) (w 0x5c01080c10072 0x860fc8176802f 0x1d1a01cc51315d5 0xb12023c72502a2)) (q (w 0x2ac2086c0d316f2 0x19d2088c9950dbe 0x22b43c9413581e6 0x7141178734827b) (w 0x7e61f184b8835f 0x8363f684990ecd 0x175a153c0310909 0xeba1dec0411556))) (q (q (w 0x2fe2202c2f905ee 0xd1441a448585f6 0x261a25cc453198e 0x334447d88f909ce) (w 0x331c3df45598a92 0x2c744204587929a 0x1b6435e88511092 0x17b636c8845048a)) (q (w 0x743f980390e49 0x4fc5e388aa8be3 0x152426a85de8c07 0x1041de83428bbf) (w 0xbe40ed83068687 0x16ec24c8a78877b 0x182e2dd8c6f0b7e 0x18461b985131465)))) (q (q (q (w 0xa82309c4ad0e49 0x1b3c12288770d6a 0x67c13783ca8c2b 0x13ec29885bb0b56) (w 0x21dc4e5895d10fe 0x159c36786d10da6 0x144c2a484d50b1a 0x1f343e287c90f8e)) (q (w 0xe4230ec7c10f96 0xa7612f84df053a 0x182a30fc22f0e65 0x182e2a48a5f0442) (w 0x21b42c684d513a9 0x188e2a485130aca 0x15e441a84071261 0x205c3ba858d129e))) (q (q (w 0x27744e1862310aa 0x182c37f8707124e 0xb3c1958b7e8c17 0xcae11b823b0452) (w 0x1afc2d585131895 0x18ac296832a8b57 0x8dc11d8205149e 0x23fc30a8c868657)) (q (w 0x163426a85130a92 0x1fec3fb87f50fe6 0x19a41a64615803a 0x33fc1f182108c47) (w 0x144c64389e90ad6 0x321c0ce83988423 0x272c4e184fb0a62 0x1bbc37b826b10ee)))))) (q (q (q (q (q (w 0x13440f18d1713e6 0x1634289854909aa 0x1fbc3fa87f3149e 0x134600e87fb0fee) (w 0x253c23d8b510fd1 0x1fb43b3820d01b2 0x3040a2879a841b 0xa8c41e875d0142)) (q (w 0x8f412d827d0e76 0x5163fd84df0656 0x21942a482291751 0xfe4352462b8e72) (w 0x1fcc392858d0a26 0x5b452046358fee 0x30840d681d68c73 0xe043c441ad974a))) (q (q (w 0x32e20ebc0a70e3a 0x112434e8a57131e 0x75e0eb8b9b178e 0x1f320a0c1410eb5) (w 0x40c54381802e 0x58c2ff88f30c1a 0x139c2758ca08003 0x7ac135819d0002)) (q (w 0xb1416a823f042e 0x24ac361893b038a 0x607285f30bee 0x22ea0c5c2bd0c71) (w 0xb563cc8793014e 0x112600e85f10ff1 0xe63fc80390fe5 0x17c617281bd0485)))) (q (q (q (w 0x1cac38e8d610e31 0x22ac25683e3178e 0x1a922fbc897123e 0xa2449745ff827e) (w 0x1c840ad87630946 0x144c2c685ff07f2 0x1e743dc87c50f92 0x5c3e580ff0f82)) (q (w 0x2632306c13f0702 0x7dc0c387630512 0x1e743e0813f02ae 0xce45c142898f72) (w 0x1a9428885070e86 0x18e62c6813f07f2 0x10222cfc4a30b3d 0x27742bb8cc7048a))) (q (q (w 0x2b434e84d3129a 0x1c843a184ad0c72 0x1e042cf876302b6 0x1ee43e4858d0512) (w 0x1f2c07f87c10f3a 0xb041c08183002e 0xa263068317027e 0x144428383391149)) (q (w 0x6b43dd85ff00a2 0x163407f813f09c6 0x17fe1fc87cb0f92 0x1c842ff8b5f02b9) (w 0x1d8a2ffc781062e 0x1142ff815b0b3e 0x1f043ce87b90f92 0xa2400b87cb01fe))))) (q (q (q (q (w 0xf5c09f83810c1a 0x7e43df4045862e 0x7dc09884c711d6 0x12b20fcc94d0f92) (w 0x50c2cf42898292 0x9ac0ce83ca8b3f 0x16ec2bb84fb0a62 0x18743e3854909aa)) (q (w 0x272c43b85130f82 0x1bc44ae86ef13ba 0x1f242c687c5111e 0x2f243df419d8f96) (w 0xfa424784950f76 0x2b8c35284cb07c6 0x247c0fc8781033a 0x144c44786ef0df2))) (q (q (w 0x60c02282c10f8a 0x5c3e587c90b1a 0x4445b7419d8702 0x1a7434f841313ba) (w 0xa6c26387bf0d5e 0x46c0fb81870262 0x1f240c18381050e 0xc02088c4f701fe)) (q (w 0xfe44468ba90552 0x331c20441318292 0x1bbc0568299129a 0xaf42d6874319c2) (w 0x4c4390836f0552 0xb0427187c70a92 0x1d8c17d858d0f86 0x1e743dc87c90b3e)))) (q (q (q (w 0x61e3e580ff0f82 0xad4228840b17a1 0x1a744a68743015a 0xa24098888d0d4a) (w 0x1ee43ce814907f2 0x3cc2c341f78b1a 0x1d0c5b286ef015a 0xdbc1548b010b5a)) (q (w 0xbec0c381f70e42 0x4443c0859f0ec6 0x1ee43e4858d033a 0x3fc3e087c30f3a) (w 0xe040c180170f96 0x2d7c3e340ad808a 0xdbc39081310a92 0x1e043e4858d0f86))) (q (q (w 0x1efa088c2fb01b6 0x2774247849516d6 0x1d0c37781471112 0xbec08882a90b5a) (w 0x1e743e0859f0ec6 0xe043e4858d0f72 0x1f2c07f80db0f02 0x11602280ad002e)) (q (w 0x156c196801700e9 0x77c54480350a82 0x10c022829d1ad2 0x2eb2021c04504be) (w 0xb52021c043002e 0xcf2022c79713e2 0x3d44b4407583b2 0x2b602180750086))))))) (q (q (q (q (q (q (w 0x44636c85ed1099 0xef40ed8b3f063d 0x32ac52a89fa8263 0x2b4062418783b2) (w 0x8dc2f683ae818b 0x167a0cec2590452 0x69c27287a91006 0x101452683fb12ca)) (q (w 0x67418f82f90692 0xa94151818d04b2 0x1d40988045018a 0x2b6056804309c2) (w 0x316150821905b5 0x8a411b823b0222 0x4c405682fb063e 0x2b6021807509c2))) (q (q (w 0x312c4b285df0b55 0x73452683af16fe 0xc441618cd7037a 0xaa415d8319057a) (w 0x2b602180ad033b 0x25bc17b82f91711 0x7de12f8b71031a 0x7dc18881d5003d)) (q (w 0x4c408841d584be 0xc7411b823b018a 0xc7c0ea84e10452 0x2594122860a818b) (w 0xa8c018840516fe 0x61c1118a55031a 0x32740ec89bd1956 0xbec17b82f905ae)))) (q (q (q (w 0x36c06282e5062a 0x2b427080750262 0x67203ac04303aa 0x1d6021807503aa) (w 0xa8467c825912bd 0x73466b40ad8326 0x2b418c83110d66 0x10c03a81b309de)) (q (w 0x7430a87f880eb 0x21742a48444815b 0x77459f40c590ca 0x216421e88528223) (w 0x2c5c4e180c50c22 0x13841148111015a 0x2b6021823d00ea 0x8ec11b832b075d))) (q (q (w 0x1fcc10887248223 0x270c44b801d0ff6 0x4c6228868b0d1a 0x4c43fc852d0189) (w 0x28420384290436 0x32a437a85890542 0x1d40c1811104b6 0x2b4021823d0452)) (q (w 0x11c01c40c589be 0x184442940398e4a 0x176c4e1814514ce 0x8f41148897162e) (w 0x1ce4182862a8263 0xe400e813110ba 0xa8422e821b0a12 0x44412d82a30b12))))) (q (q (q (q (w 0x1d426f80c501b6 0x10c11e831d0452 0x270c51940c5815a 0x5dc289837d0e62) (w 0x96c52782cf075e 0x8ec11e82370452 0x4c600e80388223 0x4620a2cbe51821)) (q (w 0x51460e8113004e 0xa1445584c7091e 0x101c19c85850a12 0x1a3448f845108a6) (w 0x8a409880a1112e 0x86c151823d063a 0xa8410c83070daa 0x31403a80ad0222))) (q (q (w 0x60c021823b046e 0xf8c3138bc68233 0xe400e88aa8263 0xe7c53986268073) (w 0x4c44b68038828b 0x36c08882a10436 0x8f405680c50232 0x1d40218229063a)) (q (w 0x1fe431a87fa8073 0x31609f801d015b 0x1d4062813f0375 0x6ea062c039063e) (w 0x1d9a056c0ad003a 0x1f9c3d087f70b3e 0x44600e87fb0fde 0x132c06b8a2b18c9)))) (q (q (q (w 0x225c0d3891f02ea 0x7408887f881af 0x88c019803701ae 0x1140dc805f15be) (w 0x1384062815b02b2 0x4fc02180750316 0x23a2022c039063e 0x270c11185650a8e)) (q (w 0x144c1fc86a3039e 0x1fcc3928613149e 0x55c2fb40c58fe2 0x4fc062801d0a16) (w 0x1ce400e861a81af 0x4fc06b81118ff2 0x63409f80c481af 0xc7c022825b1956))) (q (q (w 0x31602180750072 0x2f1c0368b2d07b9 0x4fc455411987c6 0x46418f80c5003a) (w 0x12f2062c0430072 0x1e6441d837b1126 0x29540258069135e 0x1ce41d781cf0446)) (q (w 0x31442688650ff2 0x32ac0c6829f01ae 0x4fc021807504b6 0x3160228039063e) (w 0x267c35289c30681 0x8cc28983f90d46 0x1e843f987250c26 0x7422487fb0fce)))))) (q (q (q (q (q (w 0x247c0ab89be81af 0x180c44b850b11be 0x4fc03a80d7027e 0xa8c0508039063e) (w 0x60c06282a102f2 0xc7c09f80750222 0x21dc1af40d78072 0x239c352869d0b16)) (q (w 0x1fcc39287470a26 0x2992088c8ab003a 0x30c407884df0742 0x1fe43cc86091076) (w 0x57408c811110ca 0x2840bc80d70182 0x1d406282a30542 0xe418f813f0086))) (q (q (w 0xde458f40c5808a 0x356c06bc25b0372 0x56c0ac8cab031a 0xc7c09f8045018a) (w 0x44602180750072 0x29c3fd820d0fe9 0x1a74493889f003a 0x31942c4845d0996)) (q (w 0x88c0ee8abd09be 0x35c151811100be 0x56c0ac8cab031a 0xc7c09f8045018a) (w 0xe603a80430072 0x151c2a489090fe9 0xfe435189c30aca 0x1fcc39286130a26)))) (q (q (q (w 0x22aa022c01d0ff6 0xc5403a80450232 0x17da022c0430072 0x1d402287f9003a) (w 0xe418a831714de 0xc5c537896d0086 0x3160218039062a 0x320a056c0750159)) (q (w 0x35e55e822314aa 0x1aa434f85dd0841 0x1fe439c879906f6 0x35c022883b10ca) (w 0xc541728075015a 0xc5c06280db0086 0x31406d896d0072 0x2412022c039062e))) (q (q (w 0xa401140ad80be 0x32ac0c6805f0446 0x10c01c8315062e 0x51c3ad4023808a) (w 0x122463281d68073 0x150460e855b077e 0x940168031021e 0x22bc0ee85610096)) (q (w 0x8a4050807514f6 0xc5411e8237063a 0x257c12d84e304f6 0xa8467c8c2f09de) (w 0x8c02181930366 0x81456f84d08047 0x1d4021834309c2 0xaf418c82bb0552))))) (q (q (q (q (w 0x6e462f40258046 0x1d4021801d149e 0x8c15e82bb0552 0x4644b688aa808b) (w 0x29bc14c801f0372 0xc6c18c80431956 0x7e02280250046 0x1a743ad88e70e71)) (q (w 0x1d43fc801d113e 0xaec1d780430372 0x7e00f8023057a 0x33e2012c3e905a1) (w 0x8c021801f0632 0x8e1f18256803f 0x15041ee81fd1389 0x7741cf806d0446))) (q (q (w 0x125448a8b308087 0x17e0788bbc808b 0x15aa03ac3e905a5 0x5942bd40c59756) (w 0x2cfc11140db82c6 0x1dd2088ca1b021f 0x7740884119892e 0x4c61b184fc8223)) (q (w 0x57601a802d11a5 0x343a0c3c6ed0951 0x28a454e418b882e 0x3ec49f418d8736) (w 0x69e1c986fa833b 0x6ce32b81c102d1 0x16420dcc2031a0d 0x109455d41bb917a)))) (q (q (q (w 0x75607b8b3a839f 0x1f7c3b2865d0f9d 0x7de0ec8c0883af 0x20f20fcca1b0271) (w 0x80e42f881f0976 0x1e52106ca5f106d 0x8463c687890d4e 0x86602480e508f1)) (q (w 0x116a060c0c106b9 0x2f1c5d6804b1a3e 0x3a40c7896917ca 0x1d2a074c0491032) (w 0x5443ab421b828e 0x51c3a742578e6a 0x51c3ae42598f1a 0x226214dc79b0533))) (q (q (w 0x190214ec4bb0092 0x1284362429f8566 0x12a2150c049003a 0x85a151c32d065e) (w 0xa9602481810c42 0x1ac426e83bf030d 0xaee00e8a34830f 0xa8617680df0541)) (q (w 0x3a6160815701d1 0x1ca411e890d063d 0xb0415d813f0292 0x96c0c98b1a8577) (w 0xc0c5d681bd0576 0x161426984df1942 0x1e2410c84070b02 0x2c14172858b01d2))))))))) (q (q (q (q (q (q (q (q (w 0x205467f88191ab2 0x257436189950582 0x3a6024801d15f2 0x3a4024801d1611) (w 0x2042074c48f0956 0x7424780e916c6 0x55c51e854081d3 0x19dc20384770706)) (q (w 0x12400e8af9132a 0x1e4c13c87888327 0x86425483bf0326 0x123c33b84070876) (w 0x2be44ca82a30956 0x12400e80e9030e 0xe601c87988327 0x123c0c98b631039))) (q (q (w 0x7413c4193803a 0x3a40c388351022 0x3a602481931076 0x14bc5c98339170d) (w 0x263c4e589c305a6 0x15241f486ff0e0e 0x10820c9c38914be 0x12459442799256)) (q (w 0x1cec0a8875c8577 0x1a74201829b031e 0x61c42f83890576 0x207c41e848f0956) (w 0x604490429b81d2 0x12c48d80a1054a 0x11e40698139026e 0x2be42e189950c6e)))) (q (q (q (w 0x123c0ab80c10fca 0x3060248859003a 0x249c34e82990805 0x101c060879b0432) (w 0xa6c25582a30cee 0x3a440f883d091e 0x3a60248b768183 0x30422082a308d5)) (q (w 0xa661f488108183 0x2dea14dc389157d 0xa8e277816f09e2 0x1e2215dc0490995) (w 0x97c59042bd87d2 0x162c388425f95b6 0x2be41ea86a70d86 0x1c8a167c0490712))) (q (q (w 0xc3216ac7330302 0x247c26343018156 0xc1602483e90d92 0x207c40c8cff0a61) (w 0x20e02480828623 0x1fec5d68bc3059d 0xb3e02487e90fea 0x79c3578619038d)) (q (w 0xc1455f853309b2 0x1fec1c485490326 0x15bc24787e90fea 0x2b0a0e3c20509ee) (w 0x71e0e3831585f6 0x1245d68017059d 0xc6609f8bf4859f 0x97416f80290229))))) (q (q (q (q (w 0xc6417d80ef05ba 0xf5c29f8695091e 0x3040e382cf05f6 0x2d8a014c4ab091e) (w 0xc543df801717ae 0x123c01488110fda 0x5e02484ab0182 0x11dc34b89c31725)) (q (w 0x1fe43f983890a26 0x123c3f487f50ff6 0x15fc3e940298092 0xa943ef41159742) (w 0x454353805910a6 0xb7c16e81bd048a 0x248c49d847901a6 0x2be449b8b17132a))) (q (q (w 0x97c552821101fe 0xa417d853f062a 0x101c25580c1091e 0x5c26f86ed1572) (w 0x144c5c540298092 0x20f441b883b106a 0x5c24780291022 0x1c945118746802f)) (q (w 0x1c45b14029831e 0x7c3fd87cf0052 0x12ac24781870fe6 0x3043fc87e9002e) (w 0x8ac1ad40298092 0x5c17d8b5e80e3 0x1d1a00bc4ab0052 0x6043b24029828e)))) (q (q (q (w 0x4560248d568183 0x1e520c3c0490af9 0x31a440e41c79926 0x8e45088bc48423) (w 0x496024812484bf 0x113a094c0490251 0x12426742cf8092 0x49e0248126862b)) (q (w 0x239a095c0490255 0x12423d43198092 0xcae02484788637 0x1332197c04908ed) (w 0x12426343418092 0xd2602484528687 0x11421adc04908a9 0x12423e435d8092))) (q (q (w 0xdbe02483ce86bf 0xf321bcc04907a1 0x1241e943818092 0xef6024889c8727) (w 0x2aaa1e6c0490959 0x12456743cf8092 0xf4e024888a87a3 0x2bf21ebc04912e9)) (q (w 0x12445043fb8092 0x102602485c2880b 0x2be2205c049126d 0x12444b44218092) (w 0x11160248b168853 0x150a224c0490cfd 0x12444d444f8092 0x114e0248b3688a3)))))) (q (q (q (q (q (w 0x287222ac0491615 0x12407f445b8092 0x11ae0248ba881ff 0x32223bc0491155) (w 0x12445b40c98092 0x11ee0248b8488f3 0x316a23ec0491119 0x12445d44a18092)) (q (w 0xc3e024830e8953 0x2eb2255c0491609 0x12416344ad8092 0xdf6024837c858f) (w 0x1072181c0490605 0x1243d2441d8092 0x132e02486aa898f 0x191a266c0490e99))) (q (q (w 0x1244e044cf8092 0x142e0248c4689a3 0x82a296c0490a71 0x124662420b8092) (w 0x14de02485368a73 0x11a22a1c04919e9 0x1240be44698092 0x256024809482fb)) (q (w 0x12e21eac04907a9 0x12450444b98092 0x15f60248b9a8ac3 0x2bea020c0490081) (w 0x12413845818092 0x7e024801e84e3 0x112062c0490189 0x1245a340458092)))) (q (q (q (w 0x167e0248d768b0f 0x2bda2d5c049119d 0x12461245c38092 0xa2602482888bbf) (w 0xd22024c0491825 0x6e43c145ed8d1a 0x17d41ad41b997ba 0x17de44983408beb)) (q (w 0x1b3c1a083ad0ad1 0xde21d6c3ef0d3a 0x124c1a045ff80b2 0x1a7418a460387ca) (w 0x24c4f5460990f2 0x21c4f544318862 0x247c1a14087886e 0x5443ac44378852))) (q (q (w 0x1d62305c18f0e6e 0x182e3058779029a 0x182c3cb81470eb1 0x18362fd84088c17) (w 0xeec2a046138256 0x18564ae84208777 0x149a30cc1db148d 0x714227452782da)) (q (w 0xc544c883788c37 0xdc454e461d87d2 0x8bc43a437186ee 0x12221bbc11b1982) (w 0x25341ae462181f2 0x297a313c6ef080e 0x291c0bb462b85ca 0x61a0fac1d903ea))))) (q (q (q (q (w 0x1a4c1af46358826 0x18ee0178cdc8c73 0x8fa0cec0370339 0x31d231ec1ef03d2) (w 0x6740f04641806e 0x39431c84bc833b 0x18e6027812683c3 0x155c3f9852d0f9d)) (q (w 0x190e209832a8aaf 0x15dc322c9d70815 0x197667786ce8c8f 0x126415046618ad6) (w 0x19de34684288543 0x108233fc6150b75 0x59429a4685988a 0x164095468782c2))) (q (q (w 0xc3e06c830e8257 0x111230ac61514bd 0x125415d468994fa 0x1a4e17d82de8d17) (w 0x73417c82371521 0xbe63638444839b 0x87a33fc5490cfd 0xfe41a046978332)) (q (w 0x1a961f483148d37 0x10a2353c4970635 0xe2434446ab8cfa 0x4a405d80d48d13) (w 0x28842b040d5824e 0x1ace24a80e88ac3 0x1ad600e86490f9d 0x290a35cc93b0889)))) (q (q (q (w 0x6be10a8217035e 0x2adc0bc82e30d72 0x1a54514858f01fe 0x18401689b917ce) (w 0xf64151802f00d6 0xe2a151c3e10096 0x1aac33c43a5874a 0x19e625180e88b1f)) (q (w 0x10a2353c0df0d4d 0x1afe1a286b98bda 0xb3a255c58d0955 0xbc42e646c59472) (w 0xbe429a46c985de 0xd2465d878c85f3 0x7c4c946cb95ae 0x1b4e59184088da3))) (q (q (w 0x113a36cc58d0aed 0xacc39c46db849e 0x14bc40346df8e32 0x1512371c323064e) (w 0x29a372c39f03ba 0x77c54946f18616 0xf4e1f483d28de7 0x2b6237ac0590725)) (q (w 0x1d7237bc0bf0bea 0x123237cc77d029a 0x102a37dc48913fa 0x51c3aa4701983e) (w 0x1e6a383c7930e07 0x1c2e3ca87891726 0x25245fa8b4906b9 0xecc1dd47118816))))))) (q (q (q (q (q (q (w 0x267437a43b387fe 0x328c07443bb8bbe 0x177e30684bc87ff 0x15922e1c01d0b85) (w 0x184a37ac36306ca 0x7da309c11b0de2 0x60a389c06f06b2 0x4fc3a78713191a)) (q (w 0xa1c00e87ed0c92 0x29d41f18a7f0672 0x1fc407b8a2a8e27 0xee437d472b803a) (w 0x29d4395862101f2 0x31a395c06f0962 0x4ec0198c0914d6 0x1cc60378287122e))) (q (q (w 0x60a399c0b30691 0x1d1c4a68733069e 0x1a74493832b080e 0x4b400e83e30682) (w 0x2a40ac871301a6 0x4fc53a81570e56 0x7453f83390e62 0x13fc1468196869f)) (q (w 0x743fa87f709aa 0x137c3f98877148a 0x2534399818306b2 0x1cac05483410d3a) (w 0x4fc53a83e302ae 0xa1c19c87310e8e 0x77400e80a714fe 0xd3c604897d08ba)))) (q (q (q (w 0x2534399818306b2 0x2a43a383410d3a 0x74398813f02ae 0x29fc19c806f050e) (w 0x29c3958a7507c6 0x76460d80c68153 0x25e4053828700de 0x2a605480a714fe)) (q (w 0x245a146c1db0679 0x1bc596831d006a 0x23c2054c0a70152 0x32da19ec81f1a76) (w 0xbdc601812f025a 0x1fa44ef81cd173a 0x6f41b6412d803a 0x165c11482311522))) (q (q (w 0x207c19e85491796 0x1ff400e87e91026 0x128418a876b0f46 0x20743a582b308fa) (w 0x20641438ce5027e 0x207c69d862a825f 0x25740968819025e 0xacc18a81150d3e)) (q (w 0x55c09f8bc7103a 0x33943a581590e52 0x2a605380a9050e 0x743db86d10de5) (w 0xf2c1b641158612 0x288c4c0851d05e2 0x1584184801d0a92 0xacc29185970b1a))))) (q (q (q (q (w 0x1f043ce84a3125e 0x564390813f0e86 0x1edc32481570ec6 0x4543e38287003a) (w 0xc243e583090f9a 0x228a054c0a70152 0x2a605480a7003e 0x56411e8cdf122d)) (q (w 0xcc4d3815c822b 0x4be00f8aa4825b 0x18a2054c0a90236 0x13cc010423182b2) (w 0x162431385ac8043 0x2a2143c5830b16 0xc2446b433d9996 0xdb645280a8869f))) (q (q (w 0x2a2250c9db0151 0xd432044f39196 0x4b6016812c8a47 0x7d2218c3250861) (w 0xc2c06a41f581ea 0xc2e22686ca81ab 0x20c5c3250315 0xc6334001803a)) (q (w 0x158600e8bf48007 0x130a152c3090549 0x1a40fa44c381f6 0xe002800283eb) (w 0x1612002c4950325 0x1c341ee41938caa 0xbac56a45ad90e6 0x18a620989f88c4f)))) (q (q (q (w 0x112e23b844b17e9 0x1e6a315c0ab0e95 0x1f5a320c78d146a 0x101232ac74f0156) (w 0x3943f446cb8566 0x1a5a386c7891022 0x183409341d183a2 0xffe55283fe8d2f)) (q (w 0x1712389c9411079 0x28343a547218022 0x158624b85608e53 0x207a395c609024d) (w 0xacc1e94731892a 0x1cc6398881087a7 0x351a3a6c345059d 0x1e062b5856707d2))) (q (q (w 0x10ae244842b0919 0x8629e80210a89 0x13f202fc39d00bd 0x12c2b183db0672) (w 0xf8c152834f0302 0x1e1e1d088c48a7b 0x1e963ee8c870fc5 0xaec18a83e719d9)) (q (w 0x1e2c0dc86be8f6f 0x1ef611e8c9c8f77 0xdba3ddc0a70f75 0xb416f47eb8712) (w 0x20860e28536901f 0x1a12412ccf10fad 0x20a620986351312 0x30ca00bca65002d)))))) (q (q (q (q (q (w 0x67c27d40b98172 0x13543f9482f834a 0x31ec3ef48518fea 0x1be0378c0890db) (w 0x21a43ac1c5069d 0x185c0e5408786d2 0xda633b835a8397 0xcda43bc2f71829)) (q (w 0x10da43ccc05194e 0x3941af4881892a 0x19142bd48838826 0x284c1c54887848a) (w 0x7be27583a903de 0x20c442386251045 0x1cea1d4c4ed09ce 0x189639687390c52))) (q (q (w 0x31920fbc06d03ed 0x1122314c48f0912 0x174c33486830652 0xca6485832f0126) (w 0x76407a8ab503e9 0x151c484877683eb 0x15ac5768af50452 0x337a2b5c3e90efa)) (q (w 0xe3c24484cb0452 0x15ac28984490706 0x11261f4877d0ef6 0x27a410a8a8f0ee9) (w 0x1c6c19c822f06a6 0x1dec025805d06f2 0x3dc0da437987d2 0x24ec4e183790272)))) (q (q (q (w 0x167c09f84450cf6 0x34c3148b62836b 0x1da43b085b30c26 0x16450583830eca) (w 0x111433d81b50ebe 0x126c5b14379803e 0x146c5a286f48c53 0xde44b144b5896a)) (q (w 0x12d431487690ee2 0x19ec0da875f0bfe 0x21fc214891f07d2 0x1df422289c30816) (w 0xe9c1a143798ef6 0x1d7c02c8a0b06f2 0x111433d83e9036a 0x10120dac429123e))) (q (q (w 0xde62aa8bd91a16 0x29bc65f8ae50ebd 0xde42b4822919be 0x194c333866f0892) (w 0x319424f8ced0c0a 0x14745b1848f092a 0x6d43b1856b0a36 0x25242cf813f0c52)) (q (w 0x111420589c30cf6 0x1dec3b487610ee2 0xfa43be801f0eca 0x1d9c0fa8762836b) (w 0x1dcc00e812f0612 0x6d60da801f0eca 0x33b42ea822b01fd 0x146c1a188f91846))))) (q (q (q (q (w 0x1a7437f82290346 0x1d9c67784cb0192 0xf7401980fb07c6 0x1d843b887731456) (w 0x1dac054877b0ed2 0x7d63be8549036a 0x165447d81b306ed 0x24ec1fb83f10b2e)) (q (w 0x111426583d50d9e 0x1d7c247822f19de 0x1ac24480ff0e36 0x7d4016806d00c2) (w 0x1d843b8877d0a92 0x1dac054877b0ed2 0xefc37d41b3836a 0xb401784890a82))) (q (q (w 0xd0a0fac1b30eee 0x159447c851b08e6 0x1a7436786ff11f6 0x7f461180ff19de) (w 0x5143b3854703c6 0xcc07d83e30a82 0x1df40fa8a2b07ba 0x1da43b087710ee6)) (q (w 0x6d43b580a90ef6 0xb620a2c1b30eee 0x1ac3af8c1d08be 0x6d43b580a900c2) (w 0x6ce3be81450ede 0x2202060c01f0181 0x1df40d983dd07c6 0x2a43b581450ede)))) (q (q (q (w 0x3243be4145836a 0x89c06080fe8193 0xf7c19c89ad02f2 0x111445a80c907c6) (w 0x3063bd87750a26 0x28405e8b110ebd 0xfbc1f983490d8a 0x1dbc01a87610ee2)) (q (w 0xf7c19c840b1292 0xe741f18bb50eda 0xc41cf87770182 0x1dac0a280a9006e) (w 0x31941a140c1836a 0x2a4677869d0182 0x6d43b58145073a 0xce402586f68183))) (q (q (w 0x51620386848193 0x33b45e88b431a15 0xab41f48b630c52 0x16a428d86ff0d9e) (w 0xcaa0d9ccef0dde 0x1f5467e41b5932e 0x78e0e282c5069e 0x181c3ea82a509b1)) (q (w 0x8ac11685cd02d2 0x78e0e28cd103c6 0x5a20c9caf30325 0x145428b86630b32) (w 0x192452986b483eb 0xb665e184ac83fb 0xde600f8c79025d 0x7c3da83d30f95)))))))) (q (q (q (q (q (q (w 0x4fc05483790e86 0x26e21dfc01f03fa 0xce4194856f09c6 0xe243f582d3009a) (w 0x1a74493898f0f8e 0xfac1a0879d0f72 0x319405481590e2a 0x7f409f846d02ae)) (q (w 0x7c1df87c5025e 0xc5c379432986f2 0x7c0fe82d90652 0x1ac43e34317825e) (w 0xec1d885470a9e 0x1f243e28c811472 0x1c5c25983450676 0x1d8c18b833d0e66))) (q (q (w 0x1ed43e0879d0e86 0x1a8c4c7894d06f2 0x1c541f583410d3a 0x4fc0ab815918ca) (w 0x2a4097846d03fa 0x137450b403b803e 0x44626e8110862f 0xec00f828d0c91)) (q (w 0x4fc48e8746851b 0x65a194c01f0f9e 0x1fe43e78b030566 0x16341f48329003a) (w 0x3f400f80a90ff2 0x44424a801d0fee 0xec00e828d0fe6 0x1d9c0ab8a9e8223)))) (q (q (q (w 0x4bc00e8111051a 0x332460541118076 0x44427b803b003e 0x43c43b84e0851b) (w 0x43e0ed8a2f12be 0x13dc1468cd900d2 0x44601d812f0222 0x4e2146c13f1529)) (q (w 0x249c025831d0e12 0x159c39286cf09e6 0xec0978229047a 0x1fd42a480a90712) (w 0xcf6288801d0222 0x4bc24a828d14dd 0x1fd42a480a90076 0xcf4146c01d0222))) (q (q (w 0x1494194433d8a22 0x1417281e7063e 0xfa43f98abf0a66 0x144c28e8495060a) (w 0x1fe40548389051a 0x7408887f50a92 0x89c2838198800b 0xce4269823b003e)) (q (w 0x263c4e58869157e 0x299c02581bd0d9e 0x1c941f684f30942 0xcf40028229047a) (w 0x1fd41c4803b0a92 0x16054801d0222 0x134c24a83050535 0x1b5c3fb87f5050e))))) (q (q (q (q (w 0x2a462482bf04ee 0x1f3c3a380b30552 0x1fe409780630306 0x7c01d8111003a) (w 0x26c4f54005800a 0x147c06780d1014a 0x6e27480030036 0x39c0d182ef0795)) (q (w 0x15a42df80110126 0xcbc34386e30a66 0x257416987eb0976 0x263c49389cb1386) (w 0x7434e86a30d3e 0x44401d82050236 0x2f1c236815718ca 0x1432483c302b2))) (q (q (w 0xe24274812f003e 0x100c01dc5490152 0x4fc2a48a9480c7 0x2a4236815718ca) (w 0x4bc00f80050c92 0x1d5c1a0803b0137 0x55c632813f0222 0xf0c0ac8bc708da)) (q (w 0x7c00286490152 0x2bc37e403b825e 0x18c05440af8b8a 0x19240ab8c65027e) (w 0x11b4097801f000a 0x124049872080c7 0x2a450f89ef0cbe 0x166c02684188093)))) (q (q (q (w 0x198c1b2851b0106 0x13637584e90866 0x2fec06e8101015d 0x17540248385009a) (w 0xbc417781a30b9a 0x4fc530846b0b72 0xec05483c3178e 0x201c3d687df09d2)) (q (w 0x1a744c786a90bd6 0x1ddc11a869f12ba 0x44403181590e6a 0x14324815718ca) (w 0x126236812f003e 0x148200cc01900f1 0x3440fa859706d6 0x1b241558099008a))) (q (q (w 0x17442e986bb0b9a 0x11627485c90b8a 0x32c207836b15dd 0x25c052832b05de) (w 0xec09f80dd0212 0x17ac40387ad0fbe 0x1a7449386a90bde 0x56439a8777046a)) (q (w 0x55c632811100c6 0x4bc00f80050c92 0x1f7c022804908da 0x15542f588070f5a) (w 0x1242af80190aa6 0x319411a86a90bca 0x1ddc01d873508da 0x2f1c088815700c6)))))) (q (q (q (q (q (w 0x4bc05483c302b2 0x7c0028649027e 0x64157801a8033 0x1aa42f580490aa6) (w 0x201c3bb8735046a 0x44403187df0f5a 0x11b40ab8c65027e 0x7c002864902b2)) (q (w 0x1da00cc03b025e 0x17142e686c90132 0xe001814b014a 0x17bc00182b310b9) (w 0x15542a982330bd6 0x8d44f68a570d52 0x201c42187770e6a 0x6404d87df0f5a))) (q (q (w 0x4fc08880a90076 0x19240ab8c6502b2 0x11b4097801f000a 0x11dc1f98cec8007) (w 0x19746b1401997ea 0xc2461b87c88037 0x743fb801f0fc2 0x20e400188628077)) (q (w 0x7c3f086f101f2 0xee00e87f70076 0x1cdc1fc867910c5 0x31cc29f81590ef2) (w 0x4e2022c60b0076 0x2a12024c06502b2 0x2d64022404d82b2 0xacc4304045803e)))) (q (q (q (w 0x2ac01d83d680c7 0x7c3f0875900c6 0x1160228797048a 0x18e11789710d35) (w 0x1f8401d80ab0779 0x171203bc759003e 0xa544b180890016 0xfcc1f780cd019e)) (q (w 0x1b2c2f58637086a 0x10245fa847707ae 0x20243d788610566 0x7c3f0803b108e) (w 0x564370400b8eb2 0x1a6c40d873700ca 0xec214891f0806 0x1cdc1fc847680f3))) (q (q (w 0x2c05085e702b2 0x182c01d80770f2e 0x1de25188628017 0x1dc3bc80eb0b8d) (w 0x2c025860b00f2 0xbec43e845080ef 0x10242fd830f0ef2 0x1f8405580450076)) (q (w 0x1dc3cb860b003e 0x114203cc8390eb2 0x16fa041c03b01a6 0x1524291895d0442) (w 0xb9417b885b0842 0x218c04182dd1266 0x11401d884900f2 0x7c3f080ab0096))))) (w 0x1e5c02c860b1036 0x1d643e4800b00ee 0x17 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,8389353535),(2,102262970736703),(3,1805979736741134342),(5,133053457743986),(11,8966113033551817031834),(12,15053106169080426512416),(13,2535600807336359853250601952870434),(14,516155),(15,183),(16,1058470170803470504),(17,932356183070220359),(18,1504258906229694478),(20,102258473967647),(21,1040450275608486038),(28,10604183585),(29,16241279039),(31,129207784521915),(32,66527433310264),(33,15772278959),(35,102264245534753),(36,113810125045905),(38,10671571089),(47,1026941125456887965),(49,27807581459091686357606414),(55,8486434619096563007647),(56,164713282643592123120496281015056517685282),(57,13355924648408021327914),(58,1504261105521385542),(63,118211728785558),(64,1908873),(66,119856431865937),(67,16617236411973846406574652797659193350),(72,34456821090472030252523526),(74,66527366201400),(78,113260167405649),(83,10603716638),(84,639039),(86,129204428857489),(88,1819518574713471015),(92,93694961032858202682998803),(96,1277980),(98,57179973746720),(100,60149335686491133622616095),(106,8296213649545309759541139105619982),(107,1094495120404119727),(109,203417369329699),(116,50582904094752),(127,11677450286),(130,127558851551271),(131,13208386729564038815782),(133,936862532685258897),(134,747764146627700804244639965211),(135,8671005667914660831374),(138,113811198828689),(139,8117414155484147122321),(140,1035913683048046683),(146,10551816850933027127318),(147,10551816850933027127310),(148,10551816850933027094542),(149,86441110967258649601458198),(150,963884131993116827),(151,1294399),(152,13208337187767570735142),(153,87421510402193),(154,120409074057373),(158,8486430102296889712670),(160,65972912513053),(162,950323300767612978),(170,842274297200484497),(174,126458200187035),(180,14905419600110310195234),(190,57177759023121),(193,1753174),(195,414381199000584218),(196,10847144907794660253702),(197,284756435391235138336973930502),(198,71032804604059206840533146),(199,10671595665),(201,8966113030801896980662),(202,1040455770951762088),(203,1089973374874542136),(206,73148646149317538956542123),(211,127008761389254),(213,2476797177598539945268245632101397246910517682602154147864),(214,1089998118585032911),(215,747786512751654489700100784142),(216,7674741838959682371724),(217,20771641892933667540824707750452191266),(218,1544785255830536218),(220,117659959279639),(221,13909362977973501091862),(227,8634058098081557733406),(228,1342130966160048171),(229,1819512527466627115),(230,12550791341),(231,133605428519125),(232,71032878224385271357874344),(234,129207382007967),(235,6369256027706776000641441565368346),(240,27506087995559712257204238),(241,270908146706815252712057598481039808715004000268967954),(247,269898132273184108093777444898),(248,128452353101016640017219596),(249,111611168940177),(251,1035941726299537583),(252,1058470167984726170),(254,100067236380735),(255,129207784399023),(256,129207784661199),(257,104580717454789896468922394),(261,34088149114895),(262,114856586921469712085499964),(264,133054732345422),(268,12765561280206010277919),(269,113254932422687),(280,113810125013137),(284,1414163272303001626),(287,1414163272302936090),(289,1414163272303001642),(297,193138595101796551330933891078),(298,11289920813158069854226),(299,128652524994593),(300,119857371365409),(303,309521584070553912365539541018),(306,120407261962385),(312,113260167397438),(316,126039482375444899532595231),(318,1094498968963571893),(319,102816753819802),(321,16443408573),(324,23622574097),(332,119860592590929),(334,3948017612972643303450),(335,571996609764109536384212213782),(336,1094443435035156509),(337,601708682639383818907426406574),(338,463901001343385614),(339,990912328638873743),(347,11585118278274758623261),(349,23623073824),(350,113260301525022),(353,1058449279075877039),(354,11142315338119512449038),(355,32989308665882),(359,188022327492678),(360,12322888959833724805134),(361,12322906976431257542726),(362,8486322008206566809616),(363,103916399476766),(364,102266796621887),(380,481939041164967978),(383,1558295504352665629),(384,2914833287466285522969),(385,563008783870550058),(387,129207784276138),(389,103371201177208933120139334),(390,355810211233259542),(392,13356496664934795034666),(393,129207314825403),(394,23622975520),(395,133606435250331),(396,23622524945),(397,1558296054712582170),(407,1558296054712647754),(416,193520221159456),(417,23623073872),(420,188022327394326),(422,12027664488512367419398),(423,11142297321521979711530),(424,252565762575990229080561827846),(425,1657391190238421009),(429,1540278906820018198),(430,188022327492630),(431,1558295504352788506),(432,193519348686880),(436,391858252256100374),(438,315286610679832590),(439,1504246261309063182),(440,1058466323519627465),(441,111229809129357253850562576),(442,1058466322915647630),(443,1360112928807968785),(445,1585335794418319377),(446,3473467),(447,1094503916765896861),(448,12322785372643846045710),(453,1486237360290627659),(454,1486246156383649867),(455,1486246157188956235),(456,133605830852786),(457,1504245711217672206),(459,981886981669904411),(460,30225285546890752019488808),(466,1486237360491970635),(468,1666464917665529957),(470,226504563097632),(471,98967590600824),(473,1058460825223233706),(474,1026942225639629000),(477,195616893917576373410698878998),(478,279240771163570190),(480,13960339627),(486,23622582289),(487,563016481592819768),(488,10551803340134145040406),(489,4464575980033731199001),(490,563013732277125182),(491,279253966913945622),(509,4464503913093844582425),(511,8043600158136333500446),(512,1040455773099507878),(513,193520221151264),(514,66528238616632),(516,3539006),(517,3440702),(520,1058472370632253582),(525,12470404365078758055954),(526,7708172341677700124820318760296474),(527,127006881923177),(528,3407934),(532,3506238),(533,1089991520709853338),(536,247616118444883924500303011846),(539,6174670910),(542,111229661555406863466283056),(543,1040456873416392902),(546,3473470),(549,927827294809473056),(551,32438948806682),(552,279240771163602966),(553,1504253408134668358),(554,4612172451171568713757),(555,8412692696942356586638),(557,3383355),(559,85771571306524),(563,1777878),(564,307045703955139225254925680672),(571,5369217056),(572,4243233078742872473638),(573,522480785270915134),(574,544999331955408928),(578,120409073991837),(581,986403780672307293),(590,15052993575241854238749),(596,66528238952510),(597,4612231017211466842174),(600,120407194837134),(603,27808245609429035710103574),(604,103371644061172647355605014),(606,10551947470165694996494),(607,86441406191725022686732313),(608,8296213655892576266989453028089870),(609,1089991520709730447),(611,481918149437308975),(612,247607957310063223078939590662),(613,563008782662615088),(614,20771215838525594552040946039781605407),(615,409871550515511325),(616,4243233078743140909098),(619,194620672491619),(620,194621209362531),(621,194621209395299),(623,15705358563),(624,16242229475),(625,16242262243),(640,27586958531725566733702461551460960173513735553030),(641,15637995687),(644,108861315989585),(645,279249568330498086),(658,37783396502000237560561704),(659,15638003893),(661,202318528970829),(662,463901001410535438),(667,32989308600346),(668,409869901449396250),(670,7261850416460390495037289012781098),(671,12550660253),(673,517946946456313882),(683,747786514375157185341655736334),(684,4237642543515028428393852107909265964690407458),(685,15906472108),(688,50031738748957),(694,16624574905800796888285198),(696,777500098112323837167787278395),(702,1585386929427447840),(703,6288294709540321106910483858055195),(704,68723637747741),(707,563013731270230048),(711,32342566113845914806902846),(712,11437499272096421175318),(713,11437526291494759424041),(718,11437373169657520209951),(719,5302108192),(720,16443654356),(721,16443654324),(722,16443408564),(725,544992185129877552),(726,8744783628215493673102),(729,14351864157160289329175),(736,11585037196439035723823),(737,409860003831472150),(738,1751936541212688390),(740,1769950939722170374),(741,1787965338231652358),(742,14315123789751604543522),(743,2312442300355490579888528234397714),(744,1823994135250616326),(745,1842008533760098310),(746,15089887040847405711394),(747,15436054633),(748,113812742340767),(749,3514655),(750,3547451),(751,3357586677029776121870),(752,3350797),(756,3514649),(758,235851083202582),(760,1414234198319259698),(762,1292580927314640918),(763,157786093256736),(764,113812004143263),(765,3547423),(767,12322785372643577421855),(768,14647165183078376472610),(769,1585317101915709472),(771,3187043),(772,19260899360),(773,16241279009),(774,2351166),(776,13577857559735992901680),(777,247715023680618510),(778,563008783467921468),(780,1058448728514699406),(781,481917599077490714),(782,43435407179790),(783,1035907085977919535),(784,990912328102273183),(785,15052930516600733884422),(786,111833681743350910123655184),(787,14020088509751536082989),(789,927784407883046935),(791,309521584070553923360387235865),(792,1058470171944501402),(793,13960339654),(794,4243165518152533000218),(795,3547447),(796,86440483710397902728937489),(797,126458200187051),(798,1414190210337841178),(799,3350841),(800,981871584346374174),(801,12765664863547799822362),(802,3039294),(803,522480785270751282),(804,102816552321087),(806,247606446115881701997610811420),(807,224308023312483),(810,981884780364947479),(811,14942313105852063088706),(812,1612355193965133894),(813,10551929453568162258970),(816,57179973861424),(817,15052993570294320398402),(818,47833453879327),(821,13577366652532061610064),(822,1058459725644046478),(825,837701420219359255),(826,102816283861146),(827,2809918),(828,562993938047434781),(829,3481935),(830,3514703),(831,563013732276879420),(834,522480784197009458),(835,199018785882147),(836,3984978655114472964138),(837,193522435842080),(838,3514711),(840,1040450275608510671),(841,102815746990234),(842,100067236364351),(843,279240771163602958),(844,3514715),(845,193520220766225),(850,23622967328),(851,1558295503815794717),(853,2744382),(857,562999986569592864),(858,100066296062006),(859,10738720918),(860,47833453936662),(862,16242221173),(863,463918595677077526),(864,11585118260682304167978),(865,3416427),(867,3481963),(869,544999330747441177),(870,14630715485),(872,12685107263),(873,279253416822489110),(874,124806650757288),(876,13651153631026661310514),(877,517946396431958042),(878,127005338452137),(879,79168662855696),(881,199027308986435),(882,129207784562863),(883,1040450275608436886),(884,1094503917571113162),(886,133605831188693),(888,10603716663),(889,129205234262175),(892,10469998625),(896,468430992672538662),(897,126450682568735),(898,117570471193471488694116358),(899,126454441230369),(901,13577857593823336398878),(902,8043708259925788049435),(903,1288059732078305294),(904,8080367506460315484182),(905,1053962167894270027),(906,819750799357239312),(907,1540278906819895321),(916,13872879351481059885111),(917,2951758292564691861518),(920,119860592615502),(921,1540278906014588953),(934,1540287703248683087),(960,1657453319558070320),(963,1094503916833038551),(978,13577839566227331530800),(987,123323420671525001649209376),(989,7896026205548200976414),(990,12550791313),(1002,122406174417886809864421391),(1013,12322906976431257542670),(1031,103366643761295),(1040,481918149437284378),(1042,8043618185727237677083),(1043,8966176092743230144678),(1044,465521976333532556917394300990),(1047,1612345298024603689),(1064,8634112156672665083962),(1075,1094495120471548102),(1076,1504246261309063238),(1077,183623744045126),(1078,8634112154473641828406),(1079,196819561537571),(1080,125359158403281),(1081,113813011112078),(1082,91277847448039477437923375),(1083,133603213615274),(1084,8966176092744169758924),(1085,8523413693780991590574),(1087,3449209),(1088,68725584298046),(1089,104576326557677776622018591),(1090,1094503917638443206),(1091,806207561795256382),(1095,206716307144807),(1096,8486484160886587252763),(1105,12215115830),(1112,126453501706321),(1113,86871082934302),(1114,3481959),(1119,1058466873409683663),(1122,1094495670428688586),(1123,8523422700980246069390),(1124,3652689537967054798854),(1128,1026937277300465809),(1129,1035945575932575886),(1130,1058448728514674830),(1136,8670739917045080899614),(1137,932355637073027214),(1148,14020088512500382261301),(1149,1657391190573965353),(1152,4612231017210392854588),(1154,129204428857486),(1157,1558314196654440474),(1158,102266998014131),(1159,986391685037899935),(1163,932341340871843994),(1164,123615100291544634567647238),(1167,3514721),(1169,3449143),(1170,102266796490815),(1171,3383643),(1173,3416379),(1174,86322065391674),(1176,120410617757883),(1177,8670996655768945770638),(1178,1040449725382910154),(1181,3481903),(1182,13651113095330943262770),(1185,1044962121573064870),(1186,13060772240176380764199),(1188,3449175),(1189,26296719400029275050680334),(1190,3383639),(1192,32039412254177977467813894),(1194,3547439),(1196,2892119),(1198,3416445),(1200,963869287847886934),(1201,14315123807345938333762),(1202,98967590600828),(1204,96218006151322),(1205,16309330098),(1206,10604380193),(1207,12617998514),(1209,129207784546474),(1211,96217939001494),(1213,1062978718233223343),(1215,18136064257745605194104854),(1217,1035891143395270680),(1218,927828394320977935),(1221,2170465435547780508135207559380998),(1226,3416411),(1228,1094503917571162290),(1229,968388282987126926),(1232,819723859510845494),(1234,111613048217770),(1236,8486484121853924925523),(1238,1612355193964904486),(1239,8966144560948835467414),(1240,127008761233447),(1241,8633787858466026315806),(1242,1040418382992457758),(1244,1040455772025569454),(1249,3481969),(1250,15906513068),(1251,14295900304),(1252,1693422187489157176),(1253,3383659),(1256,12416630957),(1259,3449203),(1264,8486484158686758821927),(1265,1693419988130259000),(1267,113812742193233),(1270,59380607868960),(1272,86869271273502),(1274,91277847263391892178780174),(1275,1099011914909573335),(1276,13651153631026661179442),(1281,1540278906819895327),(1285,183623744045070),(1286,1693419988129865753),(1287,13208332681418425950255),(1290,1711436585663037469),(1291,15772434587),(1299,206716307038264),(1301,8412701699742960402574),(1302,96216797241383),(1304,927808048926761015),(1306,68725584150560),(1307,19949416053143706691321862),(1309,13651108582383788974135),(1314,1094498968359354550),(1316,1089968428347703312),(1320,981886985562701887),(1322,96768768688283),(1324,927808051544481870),(1325,1058466323049865370),(1327,1711436585058926652),(1329,1035946125889749142),(1330,1094495120404332698),(1331,1657393389530382384),(1332,3449191),(1333,1040449725315760270),(1334,13960339611),(1335,96768768606367),(1336,8412710711340798935190),(1339,103365905481785),(1347,123615100178952994213257234),(1349,102815948423322),(1355,1094495120471548054),(1357,101166680875153),(1358,1058466322915647686),(1359,96218006151325),(1361,86441406115155582617075737),(1362,12215107647),(1364,120960976576539),(1369,562999986703908926),(1370,102816485294234),(1372,133605831114962),(1373,14765744338),(1374,133605361377451),(1375,1630371791766306890),(1377,103366643802269),(1378,8966176086145354850458),(1379,819705164121686048),(1380,1058470171944542412),(1385,1040449725517127830),(1388,10551929453568162258958),(1390,202317388111945),(1392,986376289995956366),(1394,1540347076876361759),(1395,133604757151925),(1396,120960977617099),(1407,104576695600647841765384221),(1409,100066296061976),(1416,113810125045910),(1418,113813011087519),(1423,810742502202261534),(1427,14020088512500852416604),(1429,8929206035155875692742),(1431,113811198918825),(1433,1094504467595583690),(1434,120410617364623),(1436,990912328102043805),(1438,129207382007965),(1440,711647909250457630),(1444,120406858768467),(1445,222108463186019),(1446,120960977551517),(1447,1657391190238691376),(1450,98967590600728),(1451,127008761258150),(1453,1089973926376063130),(1455,129205234262173),(1457,6174662718),(1459,896335087443214807461178212459),(1462,120960977158219),(1466,1026942225773822109),(1469,8560329705972183711912),(1472,8929070911221921120426),(1480,10671595662),(1483,9003105606939157643476),(1487,101166882226237),(1488,8486430115490425069607),(1491,932333094467485841),(1495,32040223946947669793529928),(1496,114363102478481),(1497,86446239720618523787264014),(1498,127008023118031),(1501,194071050715184),(1503,13651153627726985224245),(1507,13825605713),(1511,247614002861602096447494873094),(1516,309521584144417456451582492706),(1517,206716306530329),(1518,117659958239255),(1519,7600878300365559554063),(1522,87971601817742),(1523,1094503917571096746),(1525,1058448728716075162),(1527,96218408689806),(1528,14020088505352482938909),(1529,8633913996085943459883),(1530,6174523424),(1531,6715425585332479049791),(1532,986391685037899933),(1534,100059182276639),(1536,1035883993079472151),(1539,113813011087535),(1540,1035927981598785678),(1541,1058472368484507790),(1542,12214255646),(1543,124807925784691),(1544,10470162465),(1548,11437499272096421175334),(1550,86871888756769),(1553,113811266068650),(1557,102816082567322),(1558,711654509138894875),(1562,8966135553749580988598),(1563,1089973926376104090),(1565,8485749997727039873047),(1566,128658095792295),(1567,6936795525814831874208),(1568,1612398074918617126),(1569,1094503917638443174),(1572,12416573609),(1573,1035926881885814886),(1574,109415461452999943349174379),(1575,125908511481958),(1577,10469744731),(1579,102265050841121),(1580,1711436585662644269),(1582,837769590141607959),(1584,6863008549519725232191),(1586,14631010397),(1590,1089950282781990928),(1593,103366643679391),(1595,15369650290),(1596,100066228953135),(1599,963870386554134682),(1603,1657391190574424112),(1604,1914089222441812010),(1608,1053929182612791326),(1612,972895731106365598),(1613,990912328639144093),(1616,13355929156955920621615),(1617,119857371389982),(1618,10604478497),(1623,1058472916629209118),(1624,119856431865872),(1625,25233924197),(1631,115459191160925),(1633,113261912137782),(1635,1540294300586926102),(1640,13356005718149585920047),(1642,108202698242195238399959087),(1644,1925349),(1645,1035941172315086919),(1647,11812593819),(1648,127008760987814),(1654,15053106169082238533698),(1655,3383358),(1659,14942425704639981224002),(1666,111829881506892948957519927),(1668,128657491050589),(1669,123617129618052973334986786),(1670,7018496128474099116123375454617626),(1672,837755296490463263),(1673,108203104088588605979025455),(1676,7600896314764337471503),(1684,8043600139993183862816),(1685,810745250980306975),(1686,10469253151),(1689,981886981401468955),(1692,10469965917),(1699,128656685768782),(1702,6241869848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc39981050529 0xf40f840458166 0x17842b185d5037e 0x11dc00c804111f6) (w 0x165c2d885b50632 0x283415984a3093e 0x247c43f875917ea 0xdf4214840b1386)) (q (w 0x1fdc305886110c6 0x1ebc00f87e10016 0x1f2401d88471012 0x12441f386628017) (w 0x247c3018bf508ee 0x2db4505403d8852 0xd7a03cc48f00ef 0x1a640718451011e))) (q (q (w 0xd141a440838852 0x23e15982948113 0x21a2049c3e90cf1 0xfe4524409788de) (w 0xdc1f040998016 0x182c01d84768137 0x2941f4881a814b 0x20ac0228758815f)) (q (w 0x140c4d6885506b2 0x8941ef81790672 0x2524491800b00ce 0xf8c01d840b14d2) (w 0x218400f87e10132 0x1cda005c0af014a 0x2e052800b07f2 0x22d4083855f0a15)))) (q (q (q (w 0x109c2b8403b888a 0x2662c6867e808b 0x296223843b0b09 0x1a12057c6ab05a5) (w 0x93c480854308e2 0x124c4b140cb8b1a 0x25c1a140d18922 0x3760e284cc812f)) (q (w 0x93c123824d03c5 0x111406e89550d8e 0x2aa434240e78812 0x30fa080c24f0db6) (w 0x41600f813f1a56 0x42614280f1022d 0x44621384431931 0x7c08485a30b4a))) (q (q (w 0x4442d14109831e 0x7c08482fd0506 0xdfc3ab4109831e 0x123c25285a107aa) (w 0x7c581858b0212 0x29c2084c13f0eba 0x1d4c21381118186 0x2d8c3a54117803e)) (q (w 0x51464c414b86e2 0x2c3a3824f028b 0x123c3a98b750296 0x9140a241998e8a) (w 0x52c0cc80f305ba 0x2c2c683d50eae 0x1d740c78b03022e 0x2dd4247801f0eb6))))) (q (q (q (q (w 0x1d5a08bc4a70ea6 0x5162c683d5167a 0x514262849b0035 0xf3c154831f0452) (w 0x1d7458187490e82 0x6e005801f027e 0x6c21380f1090d 0x99c09f875b022e)) (q (w 0x45e64d890c8037 0x161408b84a70221 0x2a088c753084e 0xc7c1548111079e) (w 0x6c3ad81050482 0x1cfc3ae801f1606 0x6e084813f031e 0xb9421381930089))) (q (q (w 0x15e40698b48808b 0x163412785431202 0x17744eb80450016 0x1d1c3ad84090816) (w 0x42400d82e505f6 0x1d7400f8b030e8a 0x27e43ad401b827e 0x93c4eb848d080e)) (q (w 0x2c5ad87470816 0xbc0188a650eba 0x6c4b684b101da 0x4fc00f8b030e8a) (w 0x1161328c108037 0x6e09f801b194a 0x1ec1f182290cc1 0x2c0c288808100fa)))) (q (q (q (w 0x2bc3ab407b803e 0xd5c0d883e30766 0x7c581850d0672 0xbb43ae407d8e96) (w 0x29ac03e817912fe 0x7c3a2800b049e 0x151414e875680fb 0x186c3ab4081892e)) (q (w 0x1d2c08a87430a8a 0x2c0c03e84e10102 0x28401980d303e6 0x3d43a3824f0276) (w 0x7c3a2800b00f6 0x9e02e8139004e 0x3d43a382a10eb9 0x1743a780270272))) (q (q (w 0x6c09f873d194a 0xa4413785cc804f 0x79426485b3058e 0x30ec29682a5045a) (w 0x28405d8ad30eaa 0x1d443a487410c26 0x1d6a02ec4090c6e 0x6041f08339135a)) (q (w 0x1740258a6b0eaa 0x101c34c831b0706 0x102c0c3842914d2 0x4fc00f8b030e8a) (w 0x1d2c00d874f01ca 0x4fc00f8b0316c6 0x176013818f0e7e 0x150c03dc2790015)))))) (q (q (q (q (q (w 0x31243a1407d81ca 0x2045738b548103 0xaa44e883cf0016 0x101c03e82e5063e) (w 0x8f43ae8495030e 0x63c39f80e50e86 0x1d6c00d874f0842 0x7c5818745004e)) (q (w 0x353402e407d827e 0x17600d874f00fa 0x14639c80511039 0x1f63cc81490e71) (w 0x1d6c38c83530ea9 0x1f1418487dc8103 0x4262c4800a820b 0x446173824b0471))) (q (q (w 0x301a08bc0f712d1 0x18320a2c359006a 0x52e00f87e30de2 0x196a0a0c1410ef5) (w 0x20b40a087e30296 0x5143cc80ef025a 0x7da096c0d301ea 0x308a096c12d003e)) (q (w 0x2ad416f83af03f6 0x1a5a096c12d165e 0x143fd414180b2 0x15b2002c01d14a2) (w 0x5160b0816302be 0x1b4a0a5c58d08f5 0xc2436d824f041e 0x666213800a8327)))) (q (q (q (w 0x2a0d1c25b0015 0x160c00541b184ba 0x7c62c2800a83c7 0x138a0fac4dd0015) (w 0x15bc13141fb8ade 0x8ce2b7842c8443 0x2a11ac4230015 0x2994005424b884a)) (q (w 0x9762b784e084b7 0x2caa131cab90015 0x221400542798ade 0xa16376800a8507) (w 0x2a143cb330015 0x2e5c005428d90ce 0xaae61a800a8537 0x2a13ec27d0015))) (q (q (w 0x15bc5ad42af8dd2 0xb4e2b78c36858f 0x2a173c56f18d9 0x27dc00542ef8722) (w 0xc3e2b786bc860b 0x2a18cca450015 0x2a5c0054329957a 0xcf64d7800a8657)) (q (w 0x65a1abcbe70015 0x15bc0d641978ade 0xdae562800a835b 0x2a1b8c56f0985) (w 0x73c00540d781ae 0xde6462800a839f 0x842150c2a10015 0x15bc0ce42118ade))))) (q (q (q (q (w 0xe162b78b80833b 0x2a1c4c9990015 0xa8c00543919886 0xebe4b5800a8547) (w 0x2a1d8c56f0855 0x5c00543b38f0e 0xdfe1bf800a802f 0x2a1dfc8770015)) (q (w 0xc5c00543cb90f2 0xea62b783a8862f 0x2a1f8c8270015 0xc3f2400b814a) (w 0x30ac4b440a58fae 0xc24c829c87ef 0xfde07a83f6853b 0x1264176841d047d))) (q (q (w 0x1a460540df81be 0xc5e2a18316881f 0x106622284d51911 0x1f3407f80030f7d) (w 0x1fd423c87f28007 0x108e00f81b8883b 0x41a212c2ff0ef5 0x12c4f344278a26)) (q (w 0x1fcc68987ce8857 0x123c5fa442d8fea 0x10ee2cf87e8886b 0x1602221c24f0c35) (w 0x228c5524447829a 0x112422387e48893 0x331a235c7450eca 0x9ec16e446f8cee)))) (q (q (q (w 0x11ac0798113013e 0x11ac64d82fb0872 0x1ad43a28147086a 0x1d140a38ac6813f) (w 0x1e0c35a809f0fae 0x1ad45fe8bf4813f 0x17541758c58886b 0xad423b83670cc6)) (q (w 0x1f443cf87d9028e 0x1bbc2d481a50dfe 0x18fc0d542b599de 0x12a428d86630cae) (w 0x126c2d481a5056a 0x1f944d083cf093e 0x1f443cf87d9086a 0x33bc37f86ef0fc6))) (q (q (w 0x1e0c35a840b13ae 0x303204fc09f0f9e 0x182425f41a5828e 0xad612281f08357) (w 0xc320d2c1a50e89 0xac0dc43678372 0x109441d44358142 0x23413685ce884b)) (q (w 0x1e0a21cc291052a 0x11c63e787d70bbe 0x331a0c9c1930c25 0x1dba0dac413036a) (w 0x8b410a44738286 0x4842d985cd02f6 0xbd40f58212842b 0x15da17ac2cb04de))))))) (q (q (q (q (q (q (w 0x6fc23dc4d70162 0x194417a8243098e 0x6040bf85d10d5a 0xf5c14b811f01c2) (w 0x18dc4aa824f0326 0x102c4eb84090bba 0x30644a2857685eb 0x854356826f04ea)) (q (w 0x150c36d81bf0ba2 0x2ec05a811d0c36 0x255431b89d705ea 0x47612784090816) (w 0x98e142819904c5 0xaac13180fb090d 0x2ba41bc42638332 0x162c15a42758332))) (q (q (w 0xbb42c38239056b 0x3ec3f281a50f9e 0xed43b2801701a6 0x1774247819916ea) (w 0x1f6c13a86a50d52 0x12ba00bc1a50fa6 0x5c196844101fa 0x14ec349401784ea)) (q (w 0x96c1c18abf0fbe 0x5c3b280f30fca 0x1a744e5826309a6 0x5e0d287d30d4a) (w 0x1f3c00e81a517e9 0x5c17ac275091e 0x96a1dac39d002f 0x1f6c43883b514da)))) (q (q (q (w 0x1e0a00bc01704ea 0x29b407b83e3096e 0x2a426f8a5b01a6 0x6640d283c30d22) (w 0x28413a848f04c6 0x1f921dac0170656 0x151c2f9895d17e2 0x1e0c3b2854107a2)) (q (w 0x3dc1bf83290f9e 0x123c0d284810626 0x5c19580a104ea 0xe8412d42758332) (w 0x89c3da427584ea 0xca41c180310776 0x228c3c1812f1262 0x9d426f850505ea))) (q (q (w 0xce41318199034a 0x5c19580a1051a 0x2f7400bc3b50fa6 0x1f5c0528ac684c7) (w 0x1c8a146c1a504eb 0x11ac04f815b07f2 0xa9a04fc1a508ee 0x12c40ab813708b2)) (q (w 0x123c04f80ed08ce 0xa3423581a517ea 0x9ec110409f8892 0x292089c2dd0226) (w 0x167c3e940a58612 0xacc1e7427b834a 0x2cc237883d1076 0xf3c1458684851b))))) (q (q (q (q (w 0x1d6c209846f0b1a 0xa2e3a2874f0eba 0x1a12153c4130e2d 0x7c16342f58826) (w 0xca62a484188627 0xcae0ba8261075d 0x141c40a833900e9 0x13c42778841189e)) (q (w 0x195c32882f280eb 0x2b741c380d903d6 0x2acc0c38b1f190e 0xa6c20383f700ea) (w 0x2c9c2cb859518ee 0x20cc24a83d50c2a 0x139419a84f509de 0x1b3c42682c11006))) (q (q (w 0x111433d8cef0dfe 0x5cc0b789650a92 0x31cc3c8407582ea 0x258415d8a03027e) (w 0xb9463b8305080e 0x13d42778615164e 0x5bc4b2801f0fb6 0x1a74426817502e6)) (q (w 0x102c4a48cef0dfe 0x1dcc17d8b668537 0x1b0c14d848f0946 0x5bc4b285490842) (w 0xa4214dc17502e6 0x2b74122852b00e2 0xebc2898181190e 0xf545938c4b0b2a)))) (q (q (q (w 0x1d424a80ff16f6 0x13bc2a4829b1066 0x200c3d484f109ca 0x5bc4b2801f0fb6) (w 0x1b3c426817502e6 0x102431b8cef0dfe 0x1c466c884480e3 0xc241fb87c280e3)) (q (w 0x5bc00f87db17ee 0x1c6038817502e6 0x16a4685851b19d9 0xc3c1e78b270c4e) (w 0x200c3d484e5109a 0x5cc63089650fb6 0x1bfc377816f02ea 0x1c419587f108b6))) (q (q (w 0x12a46274075803e 0xcac187884d18c2 0x5cc0b7801f00e2 0xbd44b0429182ea) (w 0x13bc56488330522 0x5d40b98c610666 0x1fc43ed824f02de 0xcac1878075108a)) (q (w 0xf3a03ac01f00e2 0x200c3d484e50366 0x5cc63089650fb6 0xc3c426816f02ea) (w 0x205400f80710656 0x19dc1ae407180ea 0x5be0a4872c80eb 0x1e120b9c01f0185)))))) (q (q (q (q (q (w 0xf543cd40298052 0x39c39d41759946 0x1c9c397871f0e6a 0x86439641b38e4a) (w 0x11742ec42198e4a 0xc544ac835a8523 0xf0c05480748537 0x1d60c184070142)) (q (w 0x202179c4250ff1 0xb8c2c582f3141a 0x10a434c84df03c6 0x33bc367840b10fe) (w 0x60408c832e8103 0x204122829713c2 0x102c49184290d32 0x1d9424b869a8103))) (q (q (w 0x20408cc7230fae 0x302421480ff123e 0x3a2040c3c30152 0x2045da83e318ca) (w 0xdc09c815902ae 0xf0c054806b006a 0xe0c00f84070142 0xe7422c845d04f2)) (q (w 0x18ca040c17300ea 0xd409c8159138e 0x11740b9808100d6 0x27e201ac39f00ea) (w 0xd6c0c14075849e 0x101c050833908ba 0x7c22e80c68103 0xd60b98035162a)))) (q (q (q (w 0x4fc00f8291018d 0x2e4201ac173006a 0x81c1bb417380d6 0x69469487e484f3) (w 0xa2e052828b051a 0x10fa146c071066d 0x1c4438429180e2 0xbd60388b7485e7)) (q (w 0x28aa187c071118d 0x1c40bb432b80e2 0xcbe038845682ef 0xcf2199c07114e1) (w 0x1c40c6433580e2 0xcde03888d0831b 0x17a19ec0710b59 0x1c4499405f80e2))) (q (q (w 0xdde03883ca86b7 0x23a038c071021d 0x21c067408f8166 0xaea043c3ab019a) (w 0x91432340cd983a 0xefc16d84d313e2 0x132c3ca88e103fe 0xbdc05382050f36)) (q (w 0x8dc4598b1f0f0a 0x29e114823b047a 0xae34880350055 0x43e19283271475) (w 0x1bc2167c677059d 0xc8450742db87ee 0xc9c0a5437f864e 0x69c40581f5064a))))) (q (q (q (q (w 0x2014403802b06b2 0x29a4363837f157e 0xc9c191840b088a 0xb3a0a5c80d0612) (w 0x1ffc18483250642 0x21aa0a5c7b90296 0xc2419183210d56 0x52e3dc814b0ffa)) (q (w 0x21ea087c645021d 0x196440541a783ea 0xc9c190840b14d2 0xf0c0548805059f) (w 0x43e00e810e86ff 0x1f9c402801d059d 0x157446a86e2859f 0xe4c43481790096))) (q (q (w 0x19ec36384f909fe 0xc84205844514d2 0x20140a583270646 0xdfe167837f0ffa) (w 0xdfc16dc2db0295 0xe7419542cf859e 0x7416d87e686ff 0x20021c3c42905b7)) (q (w 0x2fac069835f01f6 0x20321afc3250646 0x201c22286c7157e 0xc9c191835f0727) (w 0x52c1c3869905b6 0xb6c1928327110e 0xc9408787e6864b 0xc9643587fc821f)))) (q (q (q (w 0x43c0fa86e50295 0xc8c1908325059e 0xc8c1c983870cfa 0x1f42087c2db064e) (w 0x24d2087c10f003e 0x2dea0a5c02b05e6 0x68e0fa816d0346 0x68c010819104c1)) (q (w 0x2a1a010c1f50722 0xd42051c10f0146 0x1cac045801306ca 0xfa402c830d0c3a) (w 0x11fc1994013821e 0x68e1cd825a8323 0xb3e230844100fd 0xd720b5c16b03a1))) (q (q (w 0x2145fa41d18862 0x216677869d062a 0xce41ac86650305 0xbce0a3879a85b7) (w 0xc8614683770dcd 0x8613085270041 0x84177816d0329 0xcb44b983b703ba)) (q (w 0x7d418c82350642 0xc8411a84608043 0xfc010416d86ee 0x7c0b681f5076e) (w 0x5b44b98037050e 0x284187402183ea 0x20bc149403f8306 0x7a451b83990176)))))))) (q (q (q (q (q (q (q (w 0x15cc23a82f90a5e 0x248c21086c309aa 0x43c071840b14d2 0xe052800282db) (w 0x2963a183090e89 0x1f2a0cac3090fc5 0x1d8c3e684a30c5e 0x4fc0528c790f6a)) (q (w 0x2a41e18bc702ae 0x7c34a81fd02b2 0x4be1fb812e83bb 0x63c02341dd83ba) (w 0x1634159847d032e 0x1fec3a387f907d2 0x740ee87cf124a 0x1f2a00ec01f0152))) (q (q (w 0x5f43da4195832a 0x4140ca851307a6 0x2a438a80a5027e 0x7c324869502b2) (w 0x299c3f24105825e 0x144419c82830fbe 0x14c11780c506da 0x41438a801d0612)) (q (w 0x4fc18a86a31386 0x56405483c3178e 0x7c324812f0d2a 0x14c437987c680a7) (w 0x16fc0de82f10a4a 0x1b442518bd9121e 0x16bc28d80030f9a 0x1d8c3ce8a0d0566)))) (q (q (q (w 0x21fc5ed80530f6a 0x1a7c35089cb12ba 0x13dc0ca83150d3a 0x5640ab8bc7020a) (w 0x4fc0978695014a 0x7c05483c30c92 0x35c0634003821e 0x7c4b48977063a)) (q (w 0x249400e82d901ee 0x7c002801f0006 0x1638080038006 0x102200ec0030851) (w 0xc23b40538006 0xf9c2d980d0814b 0xc087847717ea 0x1ae41e384768153))) (q (q (w 0x6142e840c58006 0x2fc2ce82970162 0x2a7206bc003021e 0x90a064c35b0192) (w 0x17c418f410585ca 0x604047412f843e 0xc202417d8006 0x65e0018212832b)) (q (w 0x4920eec003042d 0xc09441258006 0x49e00181268253 0xa5a0f4c0030529) (w 0xc1de41fd8006 0x85e087898a8427 0x2fd211ac0031545 0xc1e742938006))))) (q (q (q (q (w 0xa5e0018a34852b 0xfea16cc00307ad 0xc67742ef8006 0xc260018b6285e3) (w 0x108218ec0030815 0xc22243218006 0xc9608785ca8647 0x1742003c10f000d)) (q (w 0x43c2e94327821e 0xc08784c0865b 0xd4608786568667 0x198a1afc10f12c5) (w 0x43c2e2436d821e 0xe1e08785c886ef 0x3fa1c9c00308a1 0x43c5ec40ff8006))) (q (q (w 0xe7e08789188733 0x252a1d7c10f146d 0xc23c43b58006 0x3a600180e8876f) (w 0x33da1ddc003096d 0x43c28043bd821e 0xc48043c78006 0xf3e0878cec8797)) (q (w 0x13321e8c0030995 0x43c3ea43d7821e 0x101608785b287f7 0x1c12204c10f0991) (w 0xc268440b821e 0x1086001850a8827 0x82a212c10f0939 0xc29c420b8006)))) (q (q (q (w 0x24608780908853 0x10fe087800308d1 0xf5204ac0030129 0xc02043d58006) (w 0x110600185808083 0x167a138c00304e1 0xc2d544458006 0xa7e001829e8893)) (q (w 0x18d20c3c003030d 0xc21b44518006 0x6be00181ae886f 0x12aa06ac10f01a9) (w 0xc35f44578006 0xbe600182f888b3 0x19e222ec0030d11 0xc2c744618006))) (q (q (w 0x11a6001871088cf 0x94a235c0030d71 0xc2254253821e 0x11de00186ca8897) (w 0x177a05cc0030171 0xc32044798006 0x11fe08787b688fb 0x18a240c0031051)) (q (w 0xc31c40638006 0x43c001803c8927 0x125e0018880807b 0x6608780030031) (w 0x24a041c0030105 0xc07340938006 0xc06540e7821e 0xee001803a8197)))))) (q (q (q (q (q (w 0x3420a0c0030281 0xc08040d1821e 0x2be00180ae8203 0x37204cc0030131) (w 0xc19440dd821e 0x5d600181748653 0x111a238c00308e1 0xc1b444478006)) (q (w 0x10ee001843a86d3 0x4aa24dc0030d65 0xc30a412b8006 0x10660018418893b) (w 0x107224fc00313e9 0xc21c441d8006 0x43c00182148873 0x9ee001827a842b))) (q (q (w 0x47608780030239 0x23a0d9c0030365 0x43c043408f8006 0x4e0018012810f) (w 0x2b1a042c0030109 0xc237410f8006 0xe001816c88df 0x5b60ca82b505b1)) (q (w 0x15820cac1470355 0xb2c0cb41ab8286 0xf461f183d0856b 0x6be0258061035d) (w 0xe7453580331811 0xe74195801f00da 0x6e414d44a180da 0x307424184070306)))) (q (q (q (w 0x21cc14683370772 0x3c41ee83e30672 0x1284603801f01ee 0x271a14dc39d00da) (w 0x337c1ee829b047a 0x196a14dc39d00da 0xcaa1dcc0bf0bea 0x1b61ce806d0536)) (q (w 0x1c7214dc69b0e45 0xf8c07441b38366 0x1ac030896c8657 0xfe40d9448386fe) (w 0x18414d831301d2 0x120c1bf806b005e 0x974100801d123e 0xe7412d806d01fe))) (q (q (w 0x1224247814b003e 0x9e416a414b873a 0x1ac03081af1682 0x7448f80cc835f) (w 0x1b4151835500be 0x7c1bf806b00c2 0x1224247814b0762 0x6bc2ab405f873a)) (q (w 0x1b407f805312aa 0x17c00f837f0096 0x1e4c0c0806280bf 0x1f7a031c7830e3a) (w 0x2fc17287e5093a 0xbc025821305be 0x52c0c1848306fe 0xe7402f8489091e))))) (q (q (q (q (w 0x22cc074405f803e 0xdfc035806100be 0xe74244848f0906 0x18e03180fe80bf) (w 0x32456c83e30bed 0xfe41178bba8193 0x3fc06487230536 0xd5c03185470306)) (q (w 0x123c02f802f0a82 0xec424684070912 0x18403584830296 0x7c036837f0096) (w 0x5c44e2405f873a 0xcf41bc800b04c2 0x15041ba841104ba 0xcc00f839d0402))) (q (q (w 0x2e02f80fb005a 0x18e3af84610f35 0x2c26f82ab02b9 0x32600f805f01f6) (w 0xbe4338854b0715 0x2fcc3e7832d1942 0x2dc3cf886d0fbe 0x33619086c3017e)) (q (w 0x3c406981d70fc9 0x17c07d80530bba 0x1b407f800b003e 0x145431183b68297) (w 0x1e842168181065a 0x1d5c0aec4430fe6 0x3340a580b50156 0x176c5348127001a)))) (q (q (q (w 0x32400e831d0726 0x3fc069846d0786 0x17c07d800b00da 0x341a440cd803e) (w 0x8b40c184090696 0x108415581eb0d1a 0x113c410801d054a 0x1e140e281810886)) (q (w 0x1e0c3c787950f26 0x64c688414b89be 0x3340d28183017e 0x1b407f80d30296) (w 0x32407880f7003e 0x6be02f80fb0016 0x6040ae825103f9 0x184c3f987f500aa))) (q (q (w 0x29a402986370326 0x44410a41b3863a 0x210c3fa87770456 0x4840ae85570f5a) (w 0x11340d980b50176 0x25542ee8a69035e 0x6940648053063a 0xf0c005814b019a)) (q (w 0x34c03680ff003e 0x17c07b80fb01e2 0x3dc0788ca48017 0x11543cd40c980be) (w 0x110c3ca85410a8e 0xcc069806d01fe 0x1e0c06483dd07c6 0x1d7c016839d003e))))))) (q (q (q (q (q (q (w 0x3ec07b878501e2 0xbb43cd40cd80be 0x1e1406689b51042 0x34c03680ff0ebe) (w 0x2c07b80fb01e2 0xbb429b40cd80be 0x2fcc3b287cf0fca 0x2fc1c9411181fe)) (q (w 0x34c03681110297 0x33406480fb01e2 0xe740058a6b0306 0x1b600f805f005a) (w 0x101c45f848f0775 0xce406980bf0772 0x3241ee83e307c2 0x1b45358183019a))) (q (q (w 0x2c02f802d073a 0x1f3c22a87e48017 0x15042a3800b0eca 0xf741f180c900da) (w 0xcc078802d01f6 0x2e1ce801f00be 0xd7a02fc199090d 0x1464098406d86ee)) (q (w 0xd8c1d584308193 0xc540048086819b 0x33c092870f0576 0x51c2f485db123e) (w 0x28c440e40098156 0x33e24a8308810f 0x25b2088c74f0eba 0x1a64828069015a)))) (q (q (q (w 0x1062056c1f50631 0xd141da403b8076 0x4860908cc68263 0x247c1b0840501a1) (w 0x34624a87b3109e 0xcb20aec0d3030d 0x84c1c9805701c6 0x1e7c3ec803d0146)) (q (w 0xdbc1d380e8807b 0x6be00e867d07ca 0x1e120d9c49508ad 0xa5417941d79a22) (w 0x8be00f81a50566 0x28403f82cf039d 0x328c0d2819902da 0xe415987890612))) (q (q (w 0xe41178147034a 0x1b7c020407f803e 0x319413841cf8e72 0x96e0c78bc6845f) (w 0x63c65842618686 0x544117826104f3 0x8be178869d00fe 0x6640768b350961)) (q (w 0x1fc117813f008a 0x1ce41738476808b 0x9862c68476845f 0x7c0d2818f045d) (w 0x1fe022807f02a2 0x1dec15982950ef9 0x6940a6804500fe 0x6040f44045803e))))) (q (q (q (q (w 0x29ac02987750c6e 0x28408a81f301fe 0x1dec03282310566 0x53409f8ca51822) (w 0x1fe022801f034a 0x18418780950f25 0xe4159814712da 0x694022807f02e6)) (q (w 0x5e44a14061803e 0x18dc288870703d2 0x2840298041012a 0x5cc01c82b300c2) (w 0x7c0d2804500fe 0x255417482148073 0x4740c980530a86 0x150a022c01f034a))) (q (q (w 0x69408e804505d6 0x1860728045803e 0x1fe00f89d11535 0xb943ae807b0641) (w 0x9040aa831f0e8e 0x10cc0c3407b8e9e 0x445e7811f111e 0x32426283e907de)) (q (w 0x144c22484fd0a5a 0x29a417886ef0302 0xf445da40c9863a 0x7c0d387570eba) (w 0x151c1438756822b 0x282c2b487eb0706 0x4543a5805907d2 0x1b3c33e80c90eaa)))) (q (q (q (w 0x1d4422682f1003a 0x8f407f82290e9e 0x1ec5aa82fd063e 0x1cfc00f81a50eb6) (w 0x25b403f813f0036 0x7c203dc039194a 0x1d1a08ac28104ee 0x17601c896d00ba)) (q (w 0x3244f1822b0871 0x6a44a187550302 0x1d44226819b036e 0xaa400d874f0e82) (w 0x9fc203815c8193 0xb0406482bf022a 0x14c377863700ba 0x1d6c39f80ff05e2))) (q (q (w 0x125403d801f034a 0xe400d874f0eba 0x78c61e809a80bb 0xafc140827700d2) (w 0x19c11182250352 0x25b400f805d047a 0x4443a5405d80f6 0xe400d805d00d3)) (q (w 0x93c24a825e80bb 0xbec3a3875d01ca 0xa543ae407b85ca 0x1d6c02e80c98552) (w 0x2d54120831f0072 0x1ec4b6807f027e 0x329439f875b00ba 0x69401c801b0e9e)))))) (q (q (q (q (q (w 0x15543264111803e 0xa541e581b30562 0x1d043a8875d092a 0x7c0d28ca501fa) (w 0xc7c11e80ff00c2 0x25b43a08751027e 0x329439f807b01fa 0x99c064801f034a)) (q (w 0x6c3a7875b00ba 0x304202ec0390222 0x5cc0344027804e 0xe400d805d004e) (w 0xddc27685cc8037 0x58412781bf0aee 0x102201cc8c9004f 0x177411c8537037e))) (q (q (w 0x6fc2e6405d80a6 0x93c02283d70816 0x11600f81a5023a 0x184a030c3870ccd) (w 0x3072034c1931a32 0x5243cd407b81e2 0x32c410c40c98e76 0x87407f40f18292)) (q (w 0x45603380fe8223 0x119208ec0d30db5 0x16fa0a8c463065e 0x159c0b484c503d6) (w 0x14ac1cc83510aca 0x19ac21b415d8b2a 0xab42d4815d07e6 0x257436786ef0562)))) (q (q (q (w 0x57619082f10082 0xc2440c80c70461 0x1e5409f82651a12 0x6c00f8757028e) (w 0x111440c418784ae 0x15c1cf419b830e 0x6a6005819a834f 0x20dc0c3829710bd)) (q (w 0x38c1c941a98352 0x3c00883b681c7 0x78e12781fc836f 0x3fa0e6c1cd01fd) (w 0x31410941f18c32 0x441d581d0818b 0x84c149868d06c6 0x29400e846b0726))) (q (q (w 0x74623787a71062 0x29440987a30199 0x84c00880c50526 0x74346835d0726) (w 0x31600e868d0692 0x336062813d08d5 0x7ce23784b91021 0x5aa10ac3c9157d)) (q (w 0x1d320b5c01f046e 0x19ec22983e70316 0xa4c05280bd1292 0xd1422c831d0646) (w 0x624193860e817b 0x62e05f81e28313 0x1f4a0f1c2970ff5 0x1f6405f879f017a))))) (q (q (q (q (w 0x29205ec0cd017e 0x57c0ee40cd87e6 0x144c0ae421982c2 0x21741f48466843b) (w 0x8be40e883b10ae 0xfa43a68345012d 0x25e40e883b10ae 0x98a11bc2bd00c5)) (q (w 0x101c0844239817e 0x1aba084c369048a 0x3fa12bc4db065a 0x32cc425425f8446) (w 0x9de073883684cf 0x9fe07483c50635 0xa063f780a90f9d 0x9fc24a80d10fc9))) (q (q (w 0x742ed81270726 0xa1e345839684ff 0x23412a83fb0c59 0x425e408d84d6) (w 0x12c47182908003 0x185a12ac61305b6 0xe020e4c1c9064e 0xef402b83e7067e)) (q (w 0x15ec26b86ad064e 0x121c24484070706 0x2b202bc529091e 0xff41ec424b8496) (w 0x26c40c5426b86aa 0x123c069805e8523 0x28414dc2930726 0x60a151c19915a6)))) (q (q (q (w 0x34c23442ad866a 0xafe05f82b18726 0x69e10981a70725 0x69c05d80b50659) (w 0xafe15f8182859f 0xba642e8cd110c9 0x220c05b83a712a1 0x9fa05bc00d08a2)) (q (w 0x9fe00e869901ca 0xbce0e185510a61 0x7b60e181ed0a61 0xab605080bf0559) (w 0xbf619b899b0519 0x60a18acc010fb9 0x123c1d9431b8472 0x19cc1c9432f8806))) (q (q (w 0x13b427585ba866f 0x1fb424d87fa867b 0xd0e1f487e8867f 0x5943d683030f65) (w 0x57c0c4434982c2 0x37c3b54189833e 0x1444141419f9032 0x1a7423f883c8507)) (q (w 0x20c43d382f1034e 0xd2e2e188110b86 0xbc41c9869d050d 0x11fa143c34b0fda) (w 0x1e9c418883d059e 0x9fe178869d04fe 0xa5c40f42cf803e 0x1fa2167c2cf1022))))))))) (q (q (q (q (q (q (q (q (w 0xb3c3d087ed0502 0x1d12140c01f050e 0xa043eb87d3007a 0x11143154281803e) (w 0xa1c04382d8850f 0xb3e22287e9049e 0x664149848f1575 0x2fc0c182cf0502)) (q (w 0xac414d81828697 0xa0614082cf0696 0x1644070818903f9 0x28c3a24189849e) (w 0x1e7c3ec87e508fe 0xbc434e87d3003e 0x1f92051c281003e 0x1a7405181a708fe))) (q (q (w 0x1f3c3ec87d305e2 0x28e00f82810f3e 0x12c00f84790ca9 0x1b20d3c0a1061e) (w 0x1fb4392849107ea 0x2ec05a8067034e 0x101c18e89d701b6 0x29414983ab15a6)) (q (w 0x2fc0c180a1061e 0x16345d9406d8146 0x1b443d84d30aea 0x275c13381271a66) (w 0x7418e86ef0bb6 0x101c08d801f05e2 0x60c187804b15a6 0x2c05180a1017e)))) (q (q (q (w 0xf8c052406d8146 0x60a06dc35907be 0x84c02580db03a2 0x292036c06d0146) (w 0xb6c06dc2130856 0x74600580a2834f 0x46c21a406d80da 0x1b400f80a3013e)) (q (w 0x11ac19c80da8503 0x27c01581830502 0x1b6051801f00da 0x3fa06dc11b0845) (w 0x7840008383180e 0x1f5c3ef804b080e 0x5c010830f15a6 0x13dc05080db06b2))) (q (q (w 0x7c3e7806d0146 0xe4c15888248003 0x170c3eb40db8306 0x1b400080db002e) (w 0x102000c01f0f9e 0xb6c020c179083e 0x248c3a7808f0566 0x28c2e1883b063a)) (q (w 0x40c180bf03a2 0x9b4007809083a3 0x1d1c1778477011e 0xc7410983931246) (w 0x60c05f81d10ff2 0x24d2036c00100da 0x2841f1830f0062 0x1b400081a7014a))))) (q (q (q (q (w 0xcb432740018146 0x1b0c0e2868705f2 0x163441d40318642 0xa7a036c577107a) (w 0x6ec50641d18672 0x1d3c41e858d0566 0x78632a81bb9076 0x25744ca892b033d)) (q (w 0x69416d850e833f 0x61a136c01f0002 0x5e41364281858a 0xc7449181fb0316) (w 0x40d2801b0306 0x408d8029003e 0xb3e23787ec8537 0x9cc52d80270239))) (q (q (w 0x5fc0bd8407082e 0x275c0c5857b0aee 0x93c18e82d91246 0x24b40c6411d817e) (w 0x52439282db04d6 0x11b40d2811b03ae 0x6c0c1811d0736 0x7c10084d3034a)) (q (w 0x47614d80ff0002 0x60c18e89230521 0x7c00081a50036 0x9cc0a18044831b) (w 0x5ec0c684d30aee 0x62c2c8815f02fe 0xea449180bf049e 0x6c0c1831d13ae)))) (q (q (q (w 0xb3c00f8001034a 0x7c0d280bf05b6 0x474000801b0306 0x8f44b6404581fe) (w 0x1ec0338bee823b 0x7ec2bd840714b6 0x62c0bc826d09a6 0x93c18e892313ae)) (q (w 0x60c00f81a50236 0xa402280010036 0x1b2022c0010236 0x634269806d9a0a) (w 0xb6c4eb82cf049e 0x7c0d280bf063a 0x114000801b0306 0xb1426b8026808b))) (q (q (w 0x255418e89d7032e 0x41418f402780a6 0x15da03dc229040e 0xb1401384d704e6) (w 0x5ec1cf86af00f6 0xaa40a2818b02fe 0x248c4eb89550bba 0x14c16c811f01c2)) (q (w 0x46c1278069063a 0x69405f813f09ee 0x400d8183003e 0xe9c2184027808a) (w 0xc2419d83471406 0x11600e868d0cca 0x408d80270051 0x32426986d8804f)))))) (q (q (q (q (q (w 0x8ec11e8ce100fa 0xaa40c58179025e 0xb6449189d70bba 0x46c127831d00a6) (w 0x7c0d280bf027e 0x46c014801b0306 0x9e01380ff0002 0x6fc19386af08f5)) (q (w 0x170412180e1073e 0xc744eb824f0a86 0x5fc0af80530bba 0x64c08f82b480d3) (w 0x255409f807b00d2 0xb6415480530bba 0x248c0c5824f017e 0x69400d8183063a))) (q (q (w 0x20c413b4069803e 0x47c0728397028a 0x1f600d8183017e 0xc41c182db07c1) (w 0x12c27b861b049a 0x41605f861300aa 0x63600f807d0349 0xaba0b7c0e502dd)) (q (w 0x10541c189510746 0x46c06480f11216 0x3c6294801b0306 0x60c0c3807d0209) (w 0xa0a03ec1a50036 0x514418815d05b6 0x47c07283971a66 0x6c0c181a5017e)))) (q (q (q (w 0x7d412a410580fa 0x1c7c0784193817e 0x1540c9804f0e5a 0x1a6403e81050c26) (w 0x69405f80ff003a 0x400d8183003e 0x13e00583c3004e 0x7f419c85050211)) (q (w 0x89411181790136 0xc744918067047a 0x12c16d850880cf 0x3243968613092e) (w 0x46c0a4806702de 0x60c00f81a5017e 0x9c02780010036 0x2b94246404f8016))) (q (q (w 0x5fc01880678706 0x34c08f80e1093e 0x255400e868d030e 0xc600d818300a6) (w 0xd2440980e7103d 0x61c05f80310256 0x6c0c1801d0bb6 0x1f6095821a8063)) (q (w 0x13c01384f70061 0x7c00081a501fe 0xc40c6807c8063 0x69405f801d0bb6) (w 0x400d8183003e 0x772018c0ff009e 0x2d5c0bc81fd059a 0x47c3188395051a))))) (q (q (q (q (w 0xc7449180bf01a6 0x6c0c1805312aa 0x7d407f80bf00fa 0x6c0c1801d0bb6) (w 0x13c000824b034a 0x26e00f80270062 0xa642ff83391371 0x3fc08d80e50e1a)) (q (w 0x742ed867d00fa 0x60c00f81a5017e 0x3fc02780010036 0x26c013803103ea) (w 0x69457283188063 0x4ba03ec01b0306 0xb640fe82a902f2 0x14c2ee831d1246))) (q (q (w 0xb3403385348137 0xc84361801d0d1a 0x299c064406781a6 0x326114823d178e) (w 0x61c03e84d300cd 0x6c0c1801d0d1a 0xaa45cf4067834a 0x6f40f4823f01e3)) (q (w 0x12c112822302f2 0x248c05f813f0c26 0x60c02985dd063a 0x41600f81a50036) (w 0x4fc05f80670135 0xbc436780c9020a 0x7c0d2801b0306 0x61c08d804f004e)))) (q (q (q (w 0x282a033c0010062 0x1c344188045808a 0x41408f80e500ce 0x19f4064809b02c6) (w 0x61c178801d0d9e 0x69405f813f0236 0x400d8183003e 0xe22018c031009e)) (q (w 0x248c0fe824515ca 0x5e400e831d0d1a 0x69405f803107e2 0x400d8183003e) (w 0x46c014804f004e 0xc0c3f240018002 0x9e43687df17e6 0x60441f80dd10b1))) (q (q (w 0x93c221857f02be 0xc7449181c5004e 0x7c000805312aa 0x6040c540278352) (w 0x6c0c181a500d2 0x2c13d4031803e 0x2162033c01f009f 0x213a034c83f01ce)) (q (w 0x7f41648409067a 0x21d40c0822d0456 0x1bfc0d4834900d2 0x255418e892305e2) (w 0x15432d80bf00a6 0x3fc00e85db15b2 0x8b411584088193 0x60c064806681bb))))))) (q (q (q (q (q (q (w 0x137c07f80270556 0x1a2033c001003e 0x3260e282a5028a 0x6041148a7703d1) (w 0xb94034810990ea 0x47c30d882102c6 0x255418e89230192 0x7c0d2813f00a6)) (q (w 0x19c064c1a5017e 0x137c00f82ab0306 0x3fc01381a90002 0x186c046882080cf) (w 0x1e7c08d84710b86 0x6a400f88250fae 0x9e03380ff004e 0xe5c3d3883101cd))) (q (q (w 0x139c27d408d81ca 0x29a403480dd09d2 0x7142108163063a 0xe4c30d80bb051e) (w 0x6a40008027011a 0x60a013c06701fe 0x3fc013801b0192 0x9e0d48001003e)) (q (w 0x15ec52f84070915 0x2afc16682cb0706 0x34c3ee886d0652 0x48c199801880cf) (w 0x19c155818301b6 0x1bfc3cf87d90352 0x275c00e85db05e2 0x137c19086c3063a)))) (q (q (q (w 0x19e00f87e50002 0x6a419481bd1811 0x400f87dd004e 0x18fc15c40698096) (w 0x25447c80190342 0x60c11a87e30f4a 0x19c09380690556 0x1f740d487e50a92)) (q (w 0xbc437f86cf0fb2 0x7c26f801d0bb6 0x19e00f82750002 0x106a034c0010ea9) (w 0x2362bd85770866 0xe7c341806909aa 0x275c05f80bb0156 0x93c07080e5063a))) (q (q (w 0x70c20c40698692 0x13542bb80b10a9a 0x7f400783270312 0xd2403482130b22) (w 0xc744eb8923040a 0x11a2007c24f01c2 0x3c1558183017e 0x9c0d484df003e)) (q (w 0x3e069800100ce 0x100c16583a50a65 0x19c41e7820d01d2 0x1b0c17886ff0d3a) (w 0x1a62a488310642 0x84c00889ad1a65 0x1a41cf80bb030a 0xe5c3d3854915ba))))) (q (q (q (q (w 0x6a4072800f1122 0xc7453482f10d9e 0x232007c00100ce 0x58400386811306) (w 0x11b4155824f0db6 0x60c18e89d7003e 0x20d414b885880d3 0x100c34d805a8163)) (q (w 0xc9419685e3079e 0x152414b8add1062 0x49c17886cf0d3a 0x1d7402dc01d0bb6) (w 0x2d410281a90692 0x2c41c980ab0176 0x2d405d80ab00d2 0x137c007865b0726))) (q (q (w 0x742ed80270352 0x1c0c007c00100ce 0xe0c20940678002 0x101c06b848d0386) (w 0x62c2bd857702be 0x6c0c1824f09aa 0x384069801f034a 0x1a3400f807c80d3)) (q (w 0x248c4eb8069003a 0x3c0d484df063a 0x46c12c80670002 0x62a033c0e5001e) (w 0xc7449186db145a 0x1a605f86130096 0x8a411e83730e71 0x1c0c17886cf020a)))) (q (q (q (w 0x9c00780670292 0x15c201400f8002 0x93c318839b102e 0x20fc07080d304ba) (w 0x19f4178869d0f56 0x216418e89d7003a 0x68c1978816804f 0x1f74178869d057e)) (q (w 0x34c0138001003e 0x4448801f0fba 0x8440804027801e 0x28409181911416) (w 0x15e1c1801d0cfa 0x2fbc5e38b4f00a1 0x7f402581790416 0x116c36780570426))) (q (q (w 0x6f4127831d1246 0x14405e818280a3 0xc1c00f80270236 0x18c41ca839b02d6) (w 0x3c000825d01a6 0x14400f81e080a3 0xe6c13d405181ca 0x97402888250c62)) (q (w 0x34c0078001003e 0x17c247829280a3 0xe7c00c4057857e 0x6607288310f4e) (w 0x61410980111359 0x6418e8a690176 0x34c02b83971a66 0x2092008c051004e)))))) (q (q (q (q (q (w 0x4600f8011009e 0x2d40b081e70391 0x3600685430db6 0x7c3f189a1111d) (w 0x1f7422d86ef0fca 0x742ed8127001a 0x81400880010726 0x3600f800f0a52)) (q (w 0xa4c24788bf14c5 0xe4c050831b0332 0x44000801f001a 0x10c40f400d801e) (w 0x9fc1c98655052e 0x4400f800f001a 0x36006801f04ea 0xe7c338838f1415))) (q (q (w 0x2ec3158219035e 0x255400e867d0246 0x2e840fe401180a6 0x14a40084019861a) (w 0x974100801908da 0xc74491824f001e 0x7c000800d01fe 0x9e0a0874a8023)) (q (w 0x80400c80ab0022 0x248c07f800f003e 0x412e800d063a 0x19540fe4011849e) (w 0x3fc00f80e513c2 0x93c000831d1246 0x6ac1c68d0c8087 0xe2027c83b075a)))) (q (q (q (w 0x19bc137804f0b26 0xddc1928c190c96 0x5840df820f0412 0x150c36d80b50176) (w 0x10c0a08393024e 0x3c294824f0022 0x1a642ed82f101fe 0xc744eb8923003a)) (q (w 0x3741a74011801a 0x205c4098039859a 0x12c02a835b0032 0x34c1568213061a) (w 0x14c4aa831d1246 0x123c45f874a8033 0x2ac0c181990526 0x640a083930cb6))) (q (q (w 0x195200cc01d0bb6 0xe2021c0e5003e 0x10c10981fd00aa 0x39444889e11062) (w 0x255418e8923003e 0x95a01cc00100a6 0x604620404382ca 0x10c013831502a2)) (q (w 0x2ec055804b0306 0x49c32d80a1016a 0x4400c80390726 0x3fc0078529003e) (w 0xc74534801d0bb6 0x100a008c001001a 0x8043e98bdf00f2 0x3fc08d80d3104a))))) (q (q (q (q (w 0x2ebc041832c8033 0xbf421780cd06da 0x1f5c21480b70306 0x12c02a866d0402) (w 0xe4c09387d30e46 0x1a6400c81410926 0x7434e85db0cfa 0x3fc294825d08b6)) (q (w 0x7c3cf87d90002 0x1f4c11c830c8033 0x209400b81830016 0xe600f8262804f) (w 0x6401c801f04e9 0xe4c008800f001a 0x7c0088019004e 0x3600680ff001e))) (q (q (w 0x20fc3d58045102d 0x60c012874a8023 0x4400e867d0036 0x19f40a381a50306) (w 0x47c00f801b003a 0xd142f640118016 0x6c0c180bf103a 0x6600e801f034a)) (q (w 0x60c289815d19b5 0x1e8c00f801b034a 0x64044866504ce 0x1a3417886ef0e06) (w 0x6c0c180bf003a 0x234a00cc01f034a 0x184c02580190736 0x6c0c180bf0022)))) (q (q (q (w 0x4006801f034a 0x8f40b74011801e 0xc407f80690136 0x60c05f813f049e) (w 0xc744918011034a 0x6600f800d0036 0x4408d80e504b1 0x3c40f44011801a)) (q (w 0x8940de81790a6e 0x47418e89230446 0x184c025813f0236 0x69400d8183017e) (w 0x7ac1e34025803e 0x20bc274805d0812 0x58c1238043000a 0x6040fe81e90172))) (q (q (w 0x9407f80550e06 0x255400c80110c26 0xc74029892314d2 0x2fc000800f0a52) (w 0x7c0d2801b0306 0xd941a64005801a 0x1fd43f9841d020e 0x59c1d782f8801b)) (q (w 0x15ec046800308ea 0xf0c006828f0aee 0xe1c34086670876 0x2fc05d80b5000e) (w 0x1f3c3f987a10fde 0x214418e89d714d2 0xa2412940038fea 0x2c3f680e3000f)))))))) (q (q (q (q (q (q (w 0x84c0db80a30786 0x1fd43f987a10006 0x400f82f10d3a 0x3172001c205000a) (w 0x60a006c005003e 0x137c00f82ab0562 0x78c3f6400f8002 0x14001800d001e)) (q (w 0x1400f87cf066e 0x2d4030834c8007 0x85a007c0bf0176 0x7f402a82510492) (w 0x19cc18e89230426 0x1fbc21685170076 0x60418e8a690fea 0x43f9801f0f9e))) (q (q (w 0x15413480908023 0x84c00cc1fd03d2 0x604008800d0726 0x1f3c3f9800301fe) (w 0x400f831d1246 0x1408d8029000a 0x460c080188007 0x72a00cc21d0ff5)) (q (w 0xa9429681e5064e 0x9605a80bb0246 0x1fcc3d08185000d 0x1400f87cf0002) (w 0x1fe2003c2050d3a 0x9e0f487470566 0x248c17887cf000e 0x1fb407183c3063a)))) (q (q (q (w 0xe4c069800306b6 0x7c00282130096 0x6040134003801a 0x1f3c3f9800301fe) (w 0x14006831d1246 0x1421d8001003e 0x6002811b0052 0x18dc09280110251)) (q (w 0x21c51340038bf6 0x207a002c817103a 0x1ea003c811033e 0x14c2ee82d90552) (w 0x2e9c005847c801b 0x3a2008c00101a6 0xf8c5d84027891e 0x1e6c485849b0706))) (q (q (w 0xa600e86990f1a 0x5cc018cc650575 0x4008800b0052 0x2162008c01d123e) (w 0xa60c082d506f6 0xce48b803300dd 0x1fea01ccc650655 0xee3f6872506f6)) (q (w 0x212021c3cd0e75 0x18f2008c00b0022 0x1e22022c1ed021a 0x146000804f888a) (w 0x9940ea8bc7004d 0x1560088051004f 0x15e00f82bd07fd 0x285c0fc405d8002))))) (q (q (q (q (w 0x19e1a1833e80c3 0x15402e825d00c1 0x2d2c2bb40558022 0x275c3cd89f1077a) (w 0x93c18e80cd01d2 0x43c78785057a 0x154294802709ee 0xe841d840558022)) (q (w 0x63c629405d81ee 0x2842be81bb0576 0x7448f80698d6e 0x4008805700ce) (w 0x342c14a405580aa 0x15dc17584d70d5e 0x93c27b858d0196 0x1b2033c31d13ae))) (q (q (w 0xef4149406d849e 0x15dc26b86ad00df 0x275c3c7836113e2 0x7448f879b063a) (w 0x207452c893c80f3 0x10ec1278445102e 0x440d4831d13ae 0x20459a407b80aa)) (q (w 0x45c07b89b90272 0x13c034801f0d6e 0x247c34681fb0002 0x15400e807b0876) (w 0x9945e340558022 0x1e241e9873e80d3 0x429489b50f26 0x402a80110f32)))) (q (q (q (w 0x1f600f840e80f7 0x1bc21f408180f6 0x60427d84db0d5a 0x334289808101fe) (w 0x4440b8813103a 0xc74534852900aa 0xd4c13c8c6480df 0x126c42c40818806)) (q (w 0x9c1f48081106a 0x1ec008807d01fe 0xbc4367801d123e 0x9c366407d80de) (w 0x44037807d0806 0x9e00e891f00f6 0x1be347863702f9 0x15401381f500c1))) (q (q (w 0x1a4052402780f6 0x44000804f0022 0x1c12d849a80ab 0xc843f4881f1022) (w 0x31940c7857c80d3 0x1a400e891f0806 0x4402a8001009e 0x126c3eb4011804e)) (q (w 0x1560008c0c804f 0x152008c01f0022 0x10345d74055803e 0x1a9c17f842907e6) (w 0x1e3c3af8c2d099e 0x1c72034c01d0d32 0x1a403dc15b079a 0xf0c008801d123e)))))) (q (q (q (q (q (w 0x43c687850a52 0x110402140698016 0x564060801d123e 0x44034804382ae) (w 0x1cec15b872c80d3 0x117c01d824f07f2 0x14c074891f0bba 0x2fc201dcc65003a)) (q (w 0x1ec3af407d8946 0x1bfc3cd8c9100fa 0x1e1400e82f1123e 0x1a4008807b8002) (w 0x1f62a4807c80d3 0x1c943b383f908c1 0x1f439d40818ff6 0x2c01d408387f2))) (q (q (w 0x44034815702b2 0x112a028c0510077 0x44028815902ae 0xacc04a403b8076) (w 0x1463cc873f0f26 0x1a6000803b195e 0xfe439c8513039d 0x1a40ac80a51162)) (q (w 0x10c65740698022 0x401d801100d2 0x1bfc04180a48077 0x117c052404385e2) (w 0x5640ab80810086 0xec0d4801100f6 0x1cfc13087988023 0xaec0058c648077)))) (q (q (q (w 0x20f2021c01d123e 0x1cb2034c75d054e 0x1ee39d871b01be 0x215c4d4807510b1) (w 0x8f407f40758fe6 0x20f41f680ae8103 0x20e39d881f19b6 0x3fa042c1db01fd)) (q (w 0x89c07f408d843e 0x2560ec80fe8123 0x3fa04dc23b01fd 0xb4c07f40a392f6) (w 0x2de10289b8815f 0x3fa05cc20510f5 0x29bc07f40bd91aa 0x32e62680fe8193))) (q (q (w 0x3fa06bca5501fd 0x8140ce40db9586 0x37e5f580fe81bb 0x3fa070c2c301fd) (w 0x7dc07f40e38f7a 0x39e54f80fe81cb 0x3fa078c1ff01fd 0x4b407f407180e2)) (q (w 0x40620780fe81ef 0x3fa082c3f701fd 0x1b7407f40a7814e 0xce01980fe820f) (w 0x60a07fc11701fd 0x8743cd410d8036 0x1e643c9878f0efe 0x40208bc0110002))))) (q (q (w 0x1ac2084101803e 0x1e8400c87f880d7 0x6c03540198fde 0x1162035c1170022) (w 0xb44025813b0142 0x335208dc10d027e 0x19f404b80050a26 0x1a74377894914d2)) (w 0x25e178831d003a 0x1bbc33e811b0009 0x46e5e382f1003a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,8782565639842110285384908540207126),(2,1693479917553565751),(3,126039150752949566467326011),(4,129660983754715538882027545),(5,1794255),(6,396158646256528058778655186966),(7,23576710133417695477227543),(8,12482699296),(9,259998239031525821662181457951),(11,986406528108871734),(12,837726159432507425),(13,1761313),(14,428),(15,183),(16,1058472920454709362),(17,932356183070220359),(18,2150190451166623591223145204506647),(19,8043600139994391822368),(20,7139977687914897128772547664732192),(21,127008090284239),(24,193528677498912),(25,8486434619095556284462),(26,14161666199),(28,119860794458144),(29,711637468319244318),(30,55009482455701102111481881),(31,1040445322906222615),(32,1040440373694365735),(33,13892812832),(34,492781045626037342217176897536972516876333),(35,102264245534753),(36,113810125045905),(38,10671571089),(39,113260301123614),(40,126454440845342),(41,432),(42,1523766),(43,981897979067891742),(45,296746995312965336593299751662283877662726),(46,1058466323317907571),(47,990912328974418034),(48,129207784177823),(49,711654508400476190),(51,38383993979106152324436523007267495970),(52,12618554799313539227703),(53,1058472370162319415),(54,111833681612737175081148471),(55,103669853607938883508887577),(56,1058472368819781678),(57,13355924648408021327914),(58,916145150349427393499717361719),(59,12323415953562860642318),(60,391223812942663241679377793054),(61,7708172398803540567055427149717520),(62,1711436585058656285),(63,11611119761),(64,11879456814),(65,69521278336078011308007511),(66,129205167022126),(67,113254932619319),(68,1540287703248658454),(70,96768433111086),(71,11437526309087280939033),(72,93469629595694),(73,68724778598429),(74,12550758446),(75,69521278336055468836184111),(76,563016481593188412),(77,11879653422),(78,113260167405649),(79,119309226369078),(81,1062978718233223214),(82,655392),(83,797223999355863070),(84,247615513834305568113009352727),(86,8671010161618616500338),(87,842273196212117550),(88,126458467762208),(91,1040455772025569327),(92,8523413693780991590447),(94,1058448727910498350),(96,1277980),(98,927789354141868054),(100,96767761965102),(101,109415461452983448191721518),(102,598048),(103,8389353551),(104,1062180664589825552016178667543),(106,1012721392360838498943123038222),(107,96768433020974),(109,103366643654702),(110,70730241085224981237751855),(111,1058448728715903022),(112,1058449279075876910),(113,12550545454),(114,1035941726299537454),(115,87971601817646),(116,6174670880),(120,129207784398894),(123,932347938612379694),(127,120407261962286),(128,129208052604974),(130,12550660142),(131,127005002899502),(132,51513710589879608631645259159558283286),(133,936862532685258897),(134,704545),(135,100061665476640),(136,792727004046802990),(137,544750443698991235197847158899),(138,113809185431598),(139,126456320737335),(140,106393515726244408491163680),(141,69520835402551058382643233),(144,103367400738063144695619599),(147,1288047087694594062),(149,10551893420373029634070),(152,31133049944347491539558414),(153,87421510402193),(154,120409074057373),(158,8486430102296889712670),(160,355810211233259546),(165,391843406298734618),(170,842274297200484497),(174,37783396443452339940245537),(180,14905419600110310195234),(182,7748177509188844838934),(185,13892837533),(186,981871587970867230),(187,12081004712),(193,1753174),(202,3210093800229515288601),(203,1360113478899417102),(204,120410953375858),(205,15705161834),(210,12214255649),(211,8523328037415396040726),(212,1917034),(214,1040455773166624883),(216,102816485367922),(217,563016481593196635),(218,4243165518152532705302),(220,117659959279639),(227,8634058098081557733406),(230,12550774830),(232,69823804556040742822420502),(234,129207382007967),(244,1396146674501730326),(247,269898132273184108093777444898),(248,1058448728111824942),(249,103371644061222677013782550),(250,129208120270962),(253,15705333875),(254,1396146124410372118),(257,104580717454789896468922394),(264,113257550340174),(265,17594266599438),(266,109412398843081409199398927),(268,166029410197518),(270,37783396438948740312875041),(272,100067639189619),(279,8634112174270958207063),(280,113810125013137),(281,119860996235379),(283,927828395126161438),(302,15436898419),(303,96768432914478),(306,120407261962385),(307,3080293),(312,13825704028),(314,119858981683232),(317,13825916982),(318,1017933926738862194),(320,91282532722869768208785422),(322,124259646742642),(323,927771761955823639),(325,981884782043127855),(329,753696),(331,8389353504),(334,4612167953620597448730),(335,69823804902845401920643094),(336,563012631691485213),(337,69823546725036846611693599),(338,463901001343385614),(344,986336149297684502),(349,23623073824),(350,113260301525022),(355,842273197286178931),(363,103916399476766),(364,30790016974870),(371,648584874647511056),(372,13356496617655794884655),(375,544983387359035417),(376,413),(377,13356005718149585920045),(378,121510733349021),(380,58830449360938),(384,2914833287466285522969),(386,1099002568590942322),(388,753743),(389,103371201177208933120139334),(390,355810211233259542),(392,13356496664934795034666),(393,102815746965619),(395,71032914996212449377968154),(396,1017928976990388338),(398,420),(400,416),(401,424),(404,563013182521401386),(410,986406526230118514),(416,193520221159456),(427,1058472919582457970),(430,188022327492630),(435,64684246675837666111782943),(437,8670956114024571551858),(440,986405978688839795),(446,3473467),(450,6936818044912748806259),(456,1058473471284396146),(457,17594266632214),(468,1666451723256750181),(471,2140029502325308669958),(472,986405979695562867),(475,517972787932479526),(478,1824026575273435208),(479,102816485294194),(480,13960339627),(488,114907354587184),(489,4464575980033731199001),(490,68727262240860),(512,1040455773099507878),(513,193520221151264),(516,30225322453892447099748358),(524,517973337956999210),(528,26391433527334),(530,1837523629790265373),(531,13208413755560050876454),(538,8523368653384993456151),(539,753744),(542,111229661555406863466283056),(546,647200),(547,8388845593),(549,113260167823392),(552,517964540790104090),(555,563016481593196636),(558,486447589735653418),(564,986372986628210710),(569,981870486713802783),(571,66528238559257),(574,119857370890270),(576,56826413126651923451830359),(578,120409073991837),(587,8389353552),(590,68726658138172),(591,11142315338119445266446),(611,481918149437308975),(619,194620672491619),(620,194621209362531),(623,15705358563),(662,463901001410535438),(670,7261850416460390495037289012781098),(671,12550660253),(684,4237642543515028428393852107909265964690407458),(685,15906472108),(702,1585386929427447840),(713,11437526291494759424041),(722,16443408564),(742,14315123789751604543522),(747,15436054633),(749,3514655),(750,3547451),(764,113812004143263),(765,3547423),(768,14647165183078376472610),(771,3187043),(776,13577857559735992901680),(777,247715023680618510),(783,1035907085977919535),(784,990912328102273183),(786,111833681743350910123655184),(787,14020088509751536082989),(789,927784407883046935),(795,3547447),(797,126458200187051),(801,12765664863547799822362),(810,981884780364947479),(812,1612355193965133894),(813,10551929453568162258970),(826,102816283861146),(830,3514703),(837,193522435842080),(838,3514711),(841,102815746990234),(844,3514715),(859,10738720918),(864,11585118260682304167978),(865,3416427),(867,3481963),(874,124806650757288),(876,13651153631026661310514),(892,10469998625),(899,126454441230369),(901,13577857593823336398878),(905,1053962167894270027),(916,13872879351481059885111),(920,119860592615502),(921,1540278906014588953),(960,1657453319558070320),(989,7896026205548200976414),(1031,103366643761295),(1040,481918149437284378),(1078,8634112154473641828406),(1079,196819561537571),(1087,3449209),(1113,86871082934302),(1114,3481959),(1148,14020088512500382261301),(1167,3514721),(1169,3449143),(1171,3383643),(1181,3481903),(1188,3449175),(1190,3383639),(1194,3547439),(1206,10604380193),(1207,12617998514),(1218,927828394320977935),(1226,3416411),(1234,111613048217770),(1241,8633787858466026315806),(1242,1040418382992457758),(1249,3481969),(1252,1693422187489157176),(1259,3449203),(1264,8486484158686758821927),(1270,59380607868960),(1272,86869271273502),(1285,183623744045070),(1290,1711436585663037469),(1291,15772434587),(1332,3449191),(1349,102815948423322),(1370,102816485294234),(1373,14765744338),(1375,1630371791766306890),(1385,1040449725517127830),(1388,10551929453568162258958),(1392,986376289995956366),(1407,104576695600647841765384221),(1416,113810125045910),(1427,14020088512500852416604),(1436,990912328102043805),(1444,120406858768467),(1446,120960977551517),(1451,127008761258150),(1455,129205234262173),(1491,932333094467485841),(1503,13651153627726985224245),(1507,13825605713),(1518,117659958239255),(1519,7600878300365559554063),(1522,87971601817742),(1532,986391685037899933),(1536,1035883993079472151),(1543,124807925784691),(1550,86871888756769),(1579,102265050841121),(1586,14631010397),(1599,963870386554134682),(1616,13355929156955920621615),(1617,119857371389982),(1618,10604478497),(1623,1058472916629209118),(1631,115459191160925),(1633,113261912137782),(1635,1540294300586926102),(1673,108203104088588605979025455),(1686,10469253151),(1692,10469965917),(1699,128656685768782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546832 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x205c184848f03a9 0x21640678816823b 0x4fc13240cf906a 0x4408d81170022) (w 0x45c08e806b022e 0x25c080411b80d6 0x1ac08d810d022e 0x1ac08d80cf0022)) (q (w 0x4fc07f811680d7 0x87441a40978022 0x20c5e384970f4e 0x20c04080c88107) (w 0xbc4377822f04ce 0x4fc00f8033012e 0x6a408b8011021a 0x187c21e403380d6))) (q (q (w 0x6600c87f28107 0x28441082e50211 0x12c09c813b01a6 0x14c31b8955054a) (w 0x1d418c4097838a 0x194118803515c2 0x123c59c4075803e 0x152422e8309106a)) (q (w 0x205c03a80828193 0x14cc06083830192 0x25c42c854900fa 0x275c3618019038a) (w 0xc7419086cf0dfe 0x6a426f803305e2 0x43409f811700d6 0xfac21b40198022)))) (q (q (q (w 0x328429a85b703de 0x17f4303815309b2 0xbbc2c986010b9a 0xc843618637098e) (w 0x43402985dd0d82 0x4fc63f4033838a 0x1024019406b8036 0x13ac02280730e26)) (q (w 0xba465083110a6a 0x14c2ee8955027e 0xce0e283210d86 0x26d426b824f0db1) (w 0x27c426c404589ee 0x23e40b482f30c4e 0xef435680450a92 0x146c28e86ff13ae))) (q (q (w 0x574178831d0d8e 0x13dc3c4830906fa 0x1e643cd878f0efe 0x1e1403389b4808b) (w 0x32a033c78f0efe 0xf8c45986ff0ab2 0x27c417589c30d8e 0x12741be849705e2)) (q (w 0x328c03381750a92 0x1e6c022800b0f1a 0x43c2877f0f32 0x11600c84f70022) (w 0x11c0328ae118ad 0x1960228011027e 0x2b84076804b00ed 0xc2424784a30182))))) (q (q (q (q (w 0x7433e80650fd2 0x1fec0088045027e 0x5742d3816c80cb 0x6d405681a907aa) (w 0x8c406980a1006a 0xc243f48047174e 0x1fec03287ed092a 0x7c3d087ef0ff2)) (q (w 0x64008810d027e 0x2d241844035808a 0xd5a023c81f06ba 0x2b841d0805d005e) (w 0x9c202ec01b027e 0x3040a6875d0946 0x6400881a900ba 0x11a02ec00b008a))) (q (q (w 0x1be2023c1370142 0x43409f804701da 0x7c076806a808f 0x302032c011008a) (w 0xd4023806500fa 0x252417886ff008a 0x174008800b063a 0x2cc0e88732808f)) (q (w 0x2194034875d03ea 0x43418e89490032 0x11202ec0470022 0xb9c150406582e6) (w 0xc5a033c72d0e72 0x16f40338ba701a6 0x304632814f05da 0xbc437f805d00ca)))) (q (q (q (w 0x11400c8011027e 0x1760d48047006a 0x10dc03d83e30215 0x5cc0608c65029e) (w 0x17401a8045027e 0x14c2ee82f10dfe 0x440238321132a 0x134c03681f480bb)) (q (w 0x4fc18e89d700c2 0x11400c8011021a 0x1860d48047006a 0x100412784d30065) (w 0x5e40bf817b001a 0x12c140849f0432 0x1adc0738be50142 0x6c09f800101fa))) (q (q (w 0xd4022801909ee 0x18402989550a52 0x6008804700ba 0x46328309000d) (w 0x1841908529006a 0x602a804700ba 0xe42003c3390081 0x1cca006c1790a22)) (q (w 0x18dc159808f000e 0x1e00e868d00a6 0x1f92008c01313d9 0x1a340f94013804e) (w 0xb040004019803a 0x412e80f0804f 0x37c1d0836a8067 0xefc36a809b01ae)))))) (q (q (q (q (q (w 0x40788085039a 0x35421240338066 0x201ac4030792 0x38c60e4041812a) (w 0x1e6c3d98034808b 0xbe432c84eb0fca 0x135420c83290622 0x14c2fd82f10d3a)) (q (w 0x33419186c7116a 0x21640498816806b 0x184201ac035008f 0x24404681150452) (w 0x30202ac42702f2 0x26450a82e517f2 0x15442c85490b1a 0x1bfc367800101ee))) (q (q (w 0x15619188b505e2 0xeba02ec4850001 0x12c09382130116 0x5411481e50222) (w 0x1964385878102f2 0x1b3c26a8513084e 0x22d402985fb05e2 0xd402380270646)) (q (w 0xd60228000802b 0x5440e8d390805 0x15402e80c1006a 0x104178869d0352) (w 0xca43cd40158066 0x1160d880008067 0x2023c2f70001 0x3ec000405583be)))) (q (q (q (w 0x196079800080c3 0x2033c0f90001 0x3bc000406981ea 0x1ce075800080db) (w 0x203ac2fb0001 0xb84000407785be 0x1f616e800080f7 0x2041c2e30001)) (q (w 0x2d7c000408583a6 0x23605180008117 0x2047c3130001 0x2a2c0004091815e) (w 0x25605e80008127 0x204bc9a50001 0x554000409985ae 0x28e1b880008137))) (q (q (w 0x2056c0db0001 0xe1400040af8a7e 0x2f631080008167 0x2064c6930001) (w 0x25bc00040cb8cea 0x33e0708000819b 0x206ac1f10001 0xb1c00040d7839a)) (q (w 0x37e407800081b7 0x2070c4810001 0x39400040e3877e 0x1c6038800081cb) (w 0x2073c1350001 0x3dc00040eb956a 0x3be089800081db 0x2078c1050001))))) (q (q (q (q (w 0x9c05340018bf2 0x960138024814f 0x2b2001c0270005 0xa1455d402780ea) (w 0x9f418281990b4a 0x1840618334815b 0x2fc0624015802a 0x8da079c0770132)) (q (w 0x3cc06980650cb6 0x60c029827b0bf6 0x56020800b002a 0x7c00a80270069) (w 0x1f7419487e4802b 0x4e6618012804f 0x1c1c0dc80890009 0x160d2810d0036))) (q (q (w 0x540648c650525 0x32465240898082 0x22602080890193 0x15c093804b00e1) (w 0x34c00a80530bf6 0x80a038c0e50112 0x16c41e881f01a2 0x7434c851310de)) (q (w 0x2ec05a8323116a 0x16c43240d18726 0x2ec05a80d10f62 0x4c058819b0726) (w 0x34c00a807100ae 0x1200ac0e50112 0x7434682f10dde 0x3c400f80e5002a)))) (q (q (q (w 0x1e4c0198794800b 0x20f41948836802b 0x9c3ef4033906a 0x16e0de8076804f) (w 0x74346830b0305 0x1de020808280e3 0x5da041c0410125 0x1dc0228083020e)) (q (w 0x1de00280410122 0x1e343cd849908a1 0x18603080768107 0x2264f884770e7d) (w 0x1b52016c02d01a9 0xb450b80d7008e 0x11940dc402d80ee 0x8cc05383930142))) (q (q (w 0x234607855b0662 0x37c04b8171012a 0x34c01680cf0166 0x1dc0308a170082) (w 0x152424c8456805b 0x52c3ef87e50fae 0x60c03680c10106 0x34c00280ed035a)) (q (w 0xb40fd804100ee 0x2042be408380c2 0x12c12f801d123e 0x10403b80d3024e) (w 0x20c00e85db00c2 0xa74036875e8103 0x1e543c687890f36 0xb403080830102))))))) (q (q (q (q (q (q (w 0xd2016c07701a6 0xb603b802d00da 0x41c07180d702ed 0x7c020802d000a) (w 0x6c01c400581e2 0x1d431d83c10016 0x2782016c22100fa 0x27405240298052)) (q (w 0x30404c81430526 0x88403e80cb005a 0x175c689402d81b6 0xd63f2885910be) (w 0x8641098025024d 0xc8c49d801d0bb6 0xb402a80ea804b 0x10619481a88073))) (q (q (w 0x2ac0d484270eb5 0x6f403d824503fa 0xc8c45a80350082 0x604023831d1246) (w 0x12240d98032806b 0xc8c36385330706 0x214c593848f0a92 0xce17886ff10b2)) (q (w 0x215c01981bd01d5 0x109c3cc4033806a 0xcc3c987950302 0x9a019c323116a) (w 0xe4019804700b6 0x65a016c02d000a 0x285a019c3231276 0xe4a01ac02d04ba)))) (q (q (q (w 0x3a01cc0d31802 0x344c1db85150e82 0x22d40c080ab0352 0x34c1c981410646) (w 0x1401680350072 0x158c1de8340801f 0xd9400e891f0a5a 0x7040b48181076e)) (q (w 0x26cc5df878f002a 0x1dfc18e89d70f36 0x22d43ca8d130a2e 0x3c3c980350646) (w 0xf441ed4039800a 0xe0c01c804b0412 0xc8c3638015157e 0xedc19c879b1366))) (q (q (w 0x1e4c0c080350f2a 0xe200ac005001e 0x1b1c00a8789042a 0xedc3cd89b30646) (w 0x1e4c0c080350f2a 0x13fa007c005001e 0x8242b483830046 0x9c2a48abf041e)) (q (w 0xc7453482f10d9e 0x1f7443683210d86 0x1f4c3f2804b0fbe 0x3c3c18141024e) (w 0xd406980530bf6 0xfa007c005005a 0x14c2fd83930cb6 0x8e02a808e802b))))) (q (q (q (q (w 0x14c2fd812701a6 0xd612280ca804f 0x1e4031824501cd 0xe63c48057057a) (w 0x3c29484f7004e 0xbc43778728804f 0x16440e821100b2 0xe2013c027000a)) (q (w 0x9c007852909ee 0xe61438212804f 0x40c3b5815b01dd 0x123c002898501a6) (w 0x18ac1c9403f85ca 0x1bfc10885bb007e 0x20746a3845705e2 0x9c01c8059103e))) (q (q (w 0x71c5054039800a 0x18c1c18b4c807f 0x19f401f82bd1416 0xf542478789003a) (w 0x1e6c013879513e2 0x19407740278072 0x18c247807502b6 0x1e2415e840300ae)) (q (w 0x9c4c2801d123e 0x10a013c0050072 0x101c269857b006a 0x60c0698ad3035a) (w 0x84c56c81270142 0xc744eb801d0bb6 0x5409181a6806b 0x3c01380350096)))) (q (q (q (w 0x9e663883c802b 0x5600a80890f31 0xd600a84450fa5 0x60c3c184350561) (w 0xd413a809f0056 0x3e00f8015001e 0x5e45ab853b0761 0x91407781fd05ea)) (q (w 0x194073805d00ea 0x34b40d2801b027e 0x14c31b81a5017e 0x30200ac00f021a) (w 0xae086847315fe 0x189411482a90135 0x6f4122803305b2 0x4ac06980c90196))) (q (q (w 0x742ed80bf00b2 0x524086831d13ae 0x204439880e08067 0x1d408680330422) (w 0x69405f80270056 0x43400e86990d1a 0x1400780150057 0x17404280dc802b)) (q (w 0x3c00a801b1a5a 0x14007802b000a 0xb40328d2c802b 0x2fc00c800f002a) (w 0x54007810d034a 0x114200ac00b003e 0x11cc63280c101b2 0x1d40454019821a)))))) (q (q (q (q (q (w 0xac0fd80b68057 0x6400f80710672 0x1400780150036 0x20d410e883a8033) (w 0x1a3401381210f4e 0xc744eb83a9003a 0x69405f86130036 0xb4069810d003e)) (q (w 0x3c00a8019003e 0x7c01d81a4802b 0x3e00780150f36 0x60a00ac0c71621) (w 0x2f1c07440198516 0x2f409c848f02b2 0x3c0478037005e 0x7448f857c804f))) (q (q (w 0x1a40078027009a 0x14f430f4027801e 0x6f4014842101d2 0x36c6328119006e) (w 0x255400e891f015e 0x1418e8a6900a6 0x9c0078049003e 0x140fd80b90016)) (q (w 0x8e0138023003e 0x8e0118069001d 0x9c007801f0029 0xacc4e440158046) (w 0x1f5c41e874f1076 0x1a84493887f0c86 0x7c0c182bb0d3a 0x34c033807318ca)))) (q (q (q (w 0x560078023002a 0x6c00cc01f0031 0x4e400d80050146 0x8e00a813f001e) (w 0x8c00d80670031 0x3e002800f002a 0x17a00ac0c30041 0x16ba00cc48f00ca)) (q (w 0x18dc37781e9001a 0xce4399868f129a 0x1d72006c1f5053e 0x8632a80ab052e) (w 0x2072011c06700d5 0xc343a54027861a 0x3c159800c8053 0x3418687d2801b))) (q (q (w 0x60c0dc80270052 0x3c0028caf002a 0xc40b400d803e 0x140078053061a) (w 0x1d5402c8024802b 0x5c00940258e96 0x9e05580148027 0x340028529004a)) (q (w 0x1e4c1e98798804b 0x34012873f0f12 0x4e00f800f0026 0x1f4c3a281310fb9) (w 0x1bc399402597be 0x1cfc09e87930f32 0x1e0a014c005018a 0x60c0dc8029004a))))) (q (q (q (q (w 0x3400f80050026 0x1d042268010801b 0x6540084013800a 0x463cf800507d2) (w 0xc043ae85490025 0xd9c00281a909ee 0x4e006801f000a 0x1d2c04380090039)) (q (w 0x2600988130f46 0x1f943ef85490021 0x7c00487d30e8a 0x2602784f7001a) (w 0x2b43a880a90ca9 0x24ec5ee80ab0432 0x137c0078323002a 0x460028059003e))) (q (q (w 0x2f7400b803d0fad 0x3c0088745061a 0x7c0048005001a 0x1d2c01387d28023) (w 0x4600f80090022 0x1e4c3dd80ad08f9 0x2426f80110f12 0x2600f800f001a)) (q (w 0x3600480ab034d 0x69c3a782a317b9 0x1a74006875d0d16 0x3c004801f05e2) (w 0x1e2c00c875e801b 0x11f400384470526 0x3439f87990f36 0x6e42344007801e)))) (q (q (q (w 0x1d9400b80650306 0x1d1408784470fae 0x3c003800d8fca 0x840014007803e) (w 0x1400580530162 0x7c0038009001e 0x3c006800700a2 0x2840994003803e)) (q (w 0x60c057844b08d2 0xaea002c00300ce 0xc40338199197e 0xbc434e8003015e) (w 0xe740024007801e 0xa4c2478c65017a 0xe00180af000e 0x90404d82a905b1))) (q (w 0x334122804502ee 0x6c0dc81a5001e 0x25b403f8075003e 0x8a002c003194a) (w 0x1e0028003003e 0x319409f800104e1 0xc0038005015e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h44 h48 h55 h56 h59 h61 h69 h76 h95 h96 h97 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546832 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4083,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1121 82),(R (R Z2061 u112 112) u120 120),Z3489⟩,⟨Z403,(R u82 Z1329 82),Z2311,Z3703⟩,⟨Z677,(R Z1551 u126 126),Z2623,Z3874⟩,⟨Z935,(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z3963⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z4114,(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,(R Z1178 u119 119),Z2091,Z3540⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),(R u48 Z2344 48),Z3760⟩,⟨Z729,(R u34 (R u1 Z1663 1) 34),Z2671,Z3900⟩,⟨(R u18 Z981 18),(R u69 Z1898 69),(R (R Z3012 u124 124) u126 126),Z3985⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4142,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u96 Z1225 96),(R u98 Z2154 98),Z3589⟩,⟨Z557,Z1447,(R u63 Z2401 63),Z3801⟩,⟨Z778,Z1754,(R (R Z2750 u119 119) u125 125),(R Z3920 u76 76)⟩,⟨Z1027,(R u98 Z1950 98),(R u63 Z3246 63),Z4026⟩⟩,⟨⟨⟨(R u69 Z330 69),(R Z4165 u124 124),(R u69 Z330 69),(R u69 Z330 69)⟩,(R (R Z1282 u73 73) u81 81),(R (R Z2219 u111 111) u123 123),Z3639⟩,⟨Z630,(R Z1498 u125 125),(R (R Z2538 u81 81) u97 97),Z3837⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R u56 Z2875 56),Z3941⟩,⟨(R Z1071 u81 81),(R (R Z2010 u111 111) u119 119),Z3380,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4097,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1132,Z2065,Z3496⟩,⟨(R u1 Z414 1),Z1342,(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨Z694,(R u63 Z1571 63),(R (R Z2642 u119 119) u123 123),Z3878⟩,⟨Z940,Z1866,(R (R Z2964 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4119,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1182,(R (R Z2112 u73 73) u97 97),Z3553⟩,⟨Z517,Z1394,(R (R Z2376 u112 112) u126 126),Z3764⟩,⟨Z749,(R u34 Z1720 34),Z2700,Z3906⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4002⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4148,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1239,(R u98 Z2161 98),Z3596⟩,⟨Z571,Z1453,(R u48 (R Z2457 u44 44) 48),Z3808⟩,⟨(R u48 Z786 48),Z1765,(R u56 Z2755 56),(R Z3926 u76 76)⟩,⟨(R Z1046 u5 5),Z1971,Z3319,Z4031⟩⟩,⟨⟨(R u69 Z340 69),(R u18 Z1290 18),(R (R (R Z2274 u76 76) u112 112) u124 124),Z3651⟩,⟨(R u69 Z646 69),Z1507,(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1812 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3947⟩,⟨(R u18 Z1083 18),(R u56 (R u48 Z2019 48) 56),Z3437,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1151 u55 55),Z2074,Z3506⟩,⟨(R u1 Z423 1),(R Z1363 u59 59),(R u48 Z2330 48),Z3733⟩,⟨Z719,(R u128 (R u96 Z1645 96) 128),Z2647,Z3883⟩,⟨Z952,Z1881,Z2969,Z3974⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4125,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u56 Z1198 56),(R u34 Z2122 34),Z3574⟩,⟨Z521,Z1403,(R u63 (R u48 Z2385 48) 63),Z3784⟩,⟨Z755,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨(R u82 Z1008 82),Z1929,Z3194,(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z309,(R Z4152 u126 126),Z309,Z309⟩,Z1251,(R (R Z2193 u44 44) u59 59),Z3603⟩,⟨(R Z591 u44 44),(R Z1470 u61 61),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3827⟩,⟨(R u48 Z795 48),Z1770,Z2762,(R Z3932 u76 76)⟩,⟨Z1053,(R Z1983 u55 55),Z3325,Z4036⟩⟩,⟨⟨Z353,(R u18 Z1302 18),Z2283,Z3670⟩,⟨(R u69 Z653 69),Z1520,(R u98 (R u82 Z2583 82) 98),Z3859⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),Z2920,Z3953⟩,⟨Z1100,(R u56 Z2027 56),Z3460,Z4058⟩⟩⟩,⟨⟨⟨⟨Z146,Z4109,Z146,Z146⟩,Z1156,Z2083,Z3525⟩,⟨Z471,Z1369,Z2339,Z3739⟩,⟨Z723,(R u128 (R u96 Z1650 96) 128),Z2655,(R Z3895 u76 76)⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1888 69),Z2984,(R Z3979 u124 124)⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4130,(R u69 Z244 69),(R u69 Z244 69)⟩,Z1211,(R u98 Z2145 98),Z3582⟩,⟨Z528,(R Z1415 u32 32),(R u63 Z2394 63),Z3791⟩,⟨(R (R Z774 u95 95) u111 111),Z1746,Z2733,(R Z3916 u124 124)⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),(R (R Z3198 u61 61) u64 64),Z4020⟩⟩,⟨⟨⟨Z320,(R Z4157 u126 126),Z320,Z320⟩,Z1262,Z2200,Z3632⟩,⟨Z622,Z1490,Z2512,Z3831⟩,⟨(R u96 Z811 96),Z1789,(R (R Z2800 u120 120) u126 126),(R Z3937 u76 76)⟩,⟨(R u69 Z1063 69),(R (R Z2005 u111 111) u119 119),Z3335,Z4042⟩⟩,⟨⟨Z378,(R u82 Z1319 82),(R Z2299 u61 61),Z3683⟩,⟨Z660,(R u96 Z1528 96),(R (R Z2615 u55 55) u59 59),Z3863⟩,⟨Z917,(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),Z3958⟩,⟨(R u82 Z1109 82),(R u56 (R u48 Z2031 48) 56),Z3465,(R Z4063 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4088,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1126,(R (R Z2062 u112 112) u120 120),Z3491⟩,⟨Z404,(R u82 Z1332 82),(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨Z681,(R u63 Z1566 63),Z2630,Z3875⟩,⟨Z936,Z1852,(R (R Z2960 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4116,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,(R (R Z1179 u95 95) u119 119),Z2093,Z3543⟩,⟨Z513,(R (R Z1390 u95 95) u123 123),(R u48 Z2345 48),Z3761⟩,⟨Z735,(R u34 (R u1 Z1666 1) 34),(R (R Z2694 u120 120) u124 124),Z3901⟩,⟨(R u18 Z983 18),Z1905,(R (R Z3013 u124 124) u126 126),Z3993⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4143,(R u69 Z281 69),(R u69 Z281 69)⟩,(R Z1231 u120 120),(R u98 Z2157 98),Z3591⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),Z1448,(R u63 Z2402 63),Z3803⟩,⟨(R u48 Z781 48),Z1756,(R Z2751 u125 125),(R Z3922 u76 76)⟩,⟨Z1032,Z1958,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4027⟩⟩,⟨⟨⟨Z334,(R Z4166 u126 126),Z334,Z334⟩,(R (R Z1285 u73 73) u81 81),(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨Z631,(R (R Z1499 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),Z3839⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R u56 Z2878 56),Z3943⟩,⟨Z1076,Z2011,Z3385,(R Z4048 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4099 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1135,Z2067,Z3498⟩,⟨(R u1 Z417 1),Z1344,(R Z2327 u125 125),Z3721⟩,⟨Z697,(R u63 Z1572 63),(R Z2644 u123 123),Z3880⟩,⟨Z941,(R Z1874 u5 5),Z2965,Z3970⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4121,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u56 Z1186 56),(R (R Z2114 u73 73) u97 97),Z3559⟩,⟨Z518,Z1397,(R (R Z2378 u112 112) u126 126),Z3765⟩,⟨Z750,(R u34 (R Z1729 u2 2) 34),Z2706,Z3907⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),(R (R Z3093 u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨Z300,(R Z4149 u124 124),Z300,Z300⟩,Z1242,(R u98 Z2163 98),Z3598⟩,⟨(R Z587 u44 44),Z1455,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3809⟩,⟨Z788,Z1766,(R u56 Z2756 56),(R Z3928 u76 76)⟩,⟨(R Z1048 u5 5),(R Z1979 u55 55),Z3321,(R Z4032 u124 124)⟩⟩,⟨⟨(R u69 Z341 69),(R u18 Z1293 18),(R (R (R Z2275 u76 76) u112 112) u124 124),Z3654⟩,⟨Z647,Z1509,(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u82 Z906 82),(R u34 Z1815 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3949⟩,⟨(R u18 Z1087 18),(R u48 Z2020 48),Z3439,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4106,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1153 u55 55),Z2076,Z3517⟩,⟨(R u1 Z424 1),(R Z1364 u59 59),(R u48 Z2331 48),Z3735⟩,⟨Z720,(R u96 Z1646 96),(R u56 Z2652 56),Z3884⟩,⟨Z961,(R u69 Z1882 69),Z2972,Z3975⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4126,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u56 Z1201 56),(R u34 Z2125 34),Z3575⟩,⟨Z522,Z1404,(R u63 (R u48 Z2388 48) 63),Z3786⟩,⟨(R Z771 u95 95),(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),Z3195,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z310,Z4153,Z310,Z310⟩,Z1256,(R (R Z2195 u44 44) u59 59),Z3612⟩,⟨Z618,(R Z1471 u61 61),Z2488,Z3828⟩,⟨(R Z798 u32 32),Z1777,(R u56 Z2767 56),(R Z3933 u76 76)⟩,⟨(R u69 Z1057 69),(R Z1984 u55 55),Z3327,Z4038⟩⟩,⟨⟨Z356,(R u18 Z1303 18),Z2287,Z3675⟩,⟨Z654,(R Z1521 u32 32),(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),Z2922,Z3954⟩,⟨(R u82 Z1103 82),(R u56 (R u48 Z2028 48) 56),Z3462,Z4059⟩⟩⟩,⟨⟨⟨⟨Z158,Z4111,Z158,Z158⟩,Z1161,Z2086,Z3531⟩,⟨Z472,Z1370,(R u48 Z2341 48),Z3756⟩,⟨Z724,(R u128 (R u96 Z1651 96) 128),(R u56 Z2664 56),Z3896⟩,⟨Z970,Z1892,Z2989,(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z262,(R Z4131 u124 124),Z262,Z262⟩,(R u96 Z1213 96),(R u98 Z2148 98),Z3585⟩,⟨Z529,(R u96 Z1421 96),(R u63 Z2396 63),Z3794⟩,⟨(R (R Z775 u95 95) u111 111),Z1751,Z2745,(R Z3917 u126 126)⟩,⟨Z1021,(R u98 Z1943 98),(R (R Z3199 u61 61) u64 64),Z4022⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4159,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1265,Z2205,Z3633⟩,⟨Z624,(R (R Z1495 u95 95) u125 125),Z2513,Z3832⟩,⟨(R u96 Z817 96),(R (R Z1794 u67 67) u97 97),(R (R Z2805 u120 120) u126 126),(R (R Z3938 u76 76) u124 124)⟩,⟨Z1064,(R Z2006 u111 111),Z3337,Z4043⟩⟩,⟨⟨Z400,(R u82 Z1322 82),(R Z2300 u61 61),Z3684⟩,⟨(R u69 Z664 69),(R u96 Z1529 96),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z922,(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61),(R Z3959 u124 124)⟩,⟨(R u82 Z1113 82),Z2041,Z3467,(R Z4064 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4091,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1129,(R (R Z2063 u112 112) u120 120),Z3493⟩,⟨Z405,(R u82 Z1334 82),(R Z2324 u111 111),Z3716⟩,⟨Z692,(R u63 Z1568 63),Z2636,Z3876⟩,⟨Z937,Z1854,(R (R Z2961 u123 123) u125 125),Z3965⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4117,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R (R Z1180 u95 95) u119 119),Z2096,Z3546⟩,⟨Z515,(R (R Z1392 u95 95) u123 123),Z2362,Z3762⟩,⟨Z747,(R u34 (R u1 Z1668 1) 34),(R Z2697 u124 124),Z3902⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),(R (R Z3017 u124 124) u126 126),Z3995⟩⟩,⟨⟨⟨Z287,Z4144,Z287,Z287⟩,Z1235,(R u98 Z2158 98),Z3594⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z1449,(R u48 Z2450 48),Z3805⟩,⟨Z782,Z1763,(R (R Z2752 u119 119) u125 125),(R Z3923 u76 76)⟩,⟨Z1038,Z1962,Z3317,Z4028⟩⟩,⟨⟨⟨Z335,(R (R Z4167 u124 124) u126 126),Z335,Z335⟩,(R (R Z1286 u73 73) u81 81),(R (R Z2222 u111 111) u123 123),Z3642⟩,⟨Z634,Z1500,Z2541,Z3840⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3944⟩,⟨(R u18 Z1077 18),(R u48 Z2013 48),Z3399,(R Z4049 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4101 u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1137,Z2070,Z3500⟩,⟨(R u1 Z420 1),Z1346,(R (R Z2328 u111 111) u125 125),Z3722⟩,⟨Z712,(R u63 Z1573 63),(R (R Z2645 u119 119) u123 123),Z3881⟩,⟨Z948,(R Z1875 u5 5),Z2966,Z3971⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z4122 u124 124),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u56 Z1189 56),(R (R Z2115 u73 73) u97 97),Z3560⟩,⟨Z519,Z1398,(R (R Z2379 u112 112) u126 126),Z3773⟩,⟨Z751,(R u98 Z1735 98),Z2710,Z3908⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨Z307,(R Z4150 u124 124),Z307,Z307⟩,Z1247,Z2170,Z3601⟩,⟨(R Z588 u44 44),Z1464,(R (R u48 Z2459 48) u64 64),Z3823⟩,⟨(R u48 Z790 48),Z1768,(R u56 Z2757 56),(R Z3929 u76 76)⟩,⟨Z1051,Z1980,Z3323,(R Z4033 u126 126)⟩⟩,⟨⟨(R u69 Z342 69),(R u18 Z1297 18),Z2276,Z3661⟩,⟨Z648,Z1510,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u82 Z907 82),(R Z1824 u44 44),(R (R u56 Z2885 56) u64 64),Z3950⟩,⟨(R u18 Z1089 18),(R u56 Z2021 56),Z3445,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4107,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1154 u55 55),Z2077,Z3521⟩,⟨(R u1 Z426 1),(R Z1366 u59 59),(R u48 Z2332 48),Z3737⟩,⟨Z721,(R u128 (R u96 Z1647 96) 128),(R u56 Z2653 56),Z3885⟩,⟨(R (R Z964 u67 67) u81 81),Z1886,Z2977,Z3976⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4127,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R Z1203 u32 32),(R u34 Z2134 34),Z3577⟩,⟨Z524,Z1410,(R u63 (R u48 Z2390 48) 63),Z3787⟩,⟨(R Z772 u111 111),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R u82 Z1010 82),(R u98 Z1936 98),Z3196,Z4017⟩⟩,⟨⟨⟨Z317,Z4155,Z317,Z317⟩,Z1259,(R Z2196 u59 59),Z3613⟩,⟨Z619,(R Z1473 u61 61),Z2499,Z3829⟩,⟨Z805,Z1778,(R u56 Z2768 56),(R Z3934 u76 76)⟩,⟨Z1058,Z1985,Z3328,Z4039⟩⟩,⟨⟨Z361,(R u18 Z1306 18),Z2294,Z3680⟩,⟨(R u69 Z658 69),(R Z1526 u32 32),(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),(R (R Z2933 u59 59) u61 61),Z3955⟩,⟨(R u82 Z1107 82),(R u48 Z2029 48),Z3463,Z4060⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4112 u124 124),Z159,Z159⟩,(R Z1176 u95 95),Z2088,Z3536⟩,⟨(R Z484 u2 2),Z1375,(R u48 Z2342 48),Z3758⟩,⟨Z725,(R u128 (R u96 Z1652 96) 128),(R u56 Z2665 56),Z3897⟩,⟨(R u18 Z971 18),(R u69 Z1893 69),Z2990,Z3981⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z4132 u126 126),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u96 Z1216 96),(R u98 Z2151 98),Z3586⟩,⟨Z530,(R u96 Z1425 96),(R u63 Z2398 63),Z3799⟩,⟨(R (R Z776 u95 95) u111 111),Z1752,(R (R Z2747 u119 119) u125 125),(R Z3918 u76 76)⟩,⟨Z1023,(R u98 Z1944 98),(R (R Z3200 u61 61) u64 64),Z4023⟩⟩,⟨⟨⟨(R u69 Z328 69),(R Z4160 u124 124),(R u69 Z328 69),(R u69 Z328 69)⟩,Z1268,Z2211,Z3635⟩,⟨Z625,(R (R Z1496 u95 95) u125 125),Z2525,Z3833⟩,⟨(R (R Z825 u76 76) u112 112),(R (R Z1795 u67 67) u97 97),(R u56 Z2871 56),(R (R Z3939 u76 76) u126 126)⟩,⟨(R u69 Z1065 69),(R (R Z2008 u111 111) u119 119),Z3339,Z4044⟩⟩,⟨⟨Z401,(R u82 Z1323 82),(R Z2302 u61 61),Z3686⟩,⟨Z671,(R u96 Z1538 96),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨Z924,(R u98 Z1839 98),Z2947,(R Z3960 u126 126)⟩,⟨(R u82 Z1115 82),Z2044,Z3471,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4093,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1130,Z2064,Z3495⟩,⟨(R u1 Z411 1),Z1341,(R (R Z2325 u111 111) u125 125),Z3718⟩,⟨Z693,(R u63 Z1569 63),(R (R Z2641 u119 119) u123 123),Z3877⟩,⟨Z938,Z1860,(R Z2962 u123 123),Z3967⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4118,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R (R Z1181 u95 95) u119 119),Z2102,Z3551⟩,⟨Z516,(R (R Z1393 u95 95) u123 123),Z2364,Z3763⟩,⟨Z748,(R u34 (R u1 Z1669 1) 34),(R (R Z2699 u120 120) u124 124),Z3904⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z3086,Z3997⟩⟩,⟨⟨⟨Z288,Z4147,Z288,Z288⟩,Z1236,(R u98 Z2160 98),Z3595⟩,⟨(R (R (R Z562 u67 67) u73 73) u76 76),Z1450,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3806⟩,⟨(R u48 Z784 48),Z1764,Z2753,(R Z3924 u76 76)⟩,⟨(R Z1044 u5 5),Z1965,Z3318,Z4029⟩⟩,⟨⟨Z336,Z1288,(R (R (R Z2272 u76 76) u112 112) u124 124),Z3644⟩,⟨(R Z639 u5 5),Z1506,(R u34 (R u18 Z2551 18) 34),Z3841⟩,⟨(R u18 Z894 18),(R u34 Z1811 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3945⟩,⟨(R u18 Z1081 18),(R u48 Z2016 48),Z3417,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4103,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1141,Z2071,Z3505⟩,⟨(R u1 Z421 1),Z1355,Z2329,Z3724⟩,⟨Z718,(R Z1574 u32 32),(R (R Z2646 u119 119) u123 123),Z3882⟩,⟨Z950,(R Z1877 u5 5),Z2968,Z3973⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R Z4123 u126 126),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u56 Z1192 56),Z2117,Z3572⟩,⟨Z520,Z1402,(R (R Z2381 u112 112) u126 126),Z3774⟩,⟨Z752,(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3910⟩,⟨(R u82 Z1007 82),(R u34 Z1924 34),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4011⟩⟩,⟨⟨⟨Z308,(R Z4151 u126 126),Z308,Z308⟩,Z1248,(R (R Z2191 u44 44) u59 59),Z3602⟩,⟨(R Z590 u44 44),(R Z1469 u61 61),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3826⟩,⟨(R u48 Z792 48),Z1769,Z2761,(R Z3930 u76 76)⟩,⟨(R u69 Z1052 69),(R Z1982 u55 55),Z3324,Z4034⟩⟩,⟨⟨Z346,(R u18 Z1299 18),Z2281,Z3665⟩,⟨(R u69 Z652 69),Z1519,(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),Z2912,Z3951⟩,⟨(R u18 Z1094 18),(R u56 (R u48 Z2025 48) 56),Z3458,Z4057⟩⟩⟩,⟨⟨⟨⟨Z141,Z4108,Z141,Z141⟩,(R Z1155 u55 55),Z2080,Z3524⟩,⟨Z460,(R Z1367 u59 59),(R u48 Z2333 48),Z3738⟩,⟨Z722,(R u128 (R u96 Z1648 96) 128),(R u56 Z2654 56),Z3886⟩,⟨(R (R Z966 u67 67) u81 81),(R u69 Z1887 69),Z2978,Z3978⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4128,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u96 Z1210 96),(R u34 Z2135 34),Z3579⟩,⟨Z525,Z1414,(R u63 (R u48 Z2392 48) 63),Z3789⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2732,Z3915⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),Z3197,Z4018⟩⟩,⟨⟨⟨Z318,(R Z4156 u124 124),Z318,Z318⟩,Z1260,Z2198,Z3620⟩,⟨Z621,Z1481,Z2511,Z3830⟩,⟨(R u96 Z806 96),Z1780,Z2789,(R Z3935 u76 76)⟩,⟨(R u69 Z1059 69),Z1991,Z3333,Z4040⟩⟩,⟨⟨Z365,(R u82 Z1316 82),(R Z2297 u61 61),Z3682⟩,⟨(R u69 Z659 69),(R u96 Z1527 96),Z2594,Z3862⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),Z3956⟩,⟨(R u82 Z1108 82),(R u56 Z2030 56),Z3464,Z4062⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z4113 u126 126),Z186,Z186⟩,(R (R Z1177 u95 95) u119 119),Z2089,Z3539⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1381,(R u48 Z2343 48),Z3759⟩,⟨Z726,(R u96 (R Z1653 u95 95) 96),(R u56 Z2666 56),Z3898⟩,⟨(R u18 Z972 18),(R u69 Z1894 69),Z3001,Z3983⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4141,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u96 Z1222 96),(R u98 Z2152 98),Z3587⟩,⟨Z531,(R (R Z1444 u76 76) u124 124),(R u63 Z2399 63),Z3800⟩,⟨Z777,Z1753,(R (R Z2748 u119 119) u125 125),(R Z3919 u76 76)⟩,⟨Z1025,(R u98 Z1948 98),(R (R Z3201 u61 61) u64 64),Z4024⟩⟩,⟨⟨⟨(R u69 Z329 69),(R Z4161 u126 126),(R u69 Z329 69),(R u69 Z329 69)⟩,Z1274,(R (R Z2217 u111 111) u123 123),Z3637⟩,⟨Z628,(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3835⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1796 u67 67) u97 97),(R u56 Z2872 56),Z3940⟩,⟨(R u69 Z1069 69),(R (R Z2009 u111 111) u119 119),Z3341,Z4045⟩⟩,⟨⟨Z402,(R u82 Z1325 82),Z2307,Z3697⟩,⟨Z674,(R u96 Z1540 96),(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨Z934,(R u98 Z1840 98),Z2958,Z3961⟩,⟨(R u82 Z1120 82),(R (R Z2058 u112 112) u120 120),Z3488,Z4081⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
