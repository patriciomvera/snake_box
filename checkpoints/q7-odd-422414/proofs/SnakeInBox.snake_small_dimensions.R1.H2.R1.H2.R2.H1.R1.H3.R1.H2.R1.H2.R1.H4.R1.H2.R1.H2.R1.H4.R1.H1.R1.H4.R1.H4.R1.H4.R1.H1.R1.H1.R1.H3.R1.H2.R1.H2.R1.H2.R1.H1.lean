import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2568847 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737953443865) (lf 1135039063399170220) (lf 141838208024582)) (node (lf 12013756563) (lf 1646665) (lf 3490065) (lf 12013756563)) (node (lf 1008911880453062800) (lf 1761367) (lf 95667175669776) (lf 1008911880453062800)) (node (lf 1360113478899417126) (lf 123160269373654) (lf 138553095848026) (lf 1360113478899417126))) (node (node (lf 13356032135) (lf 68723839311931) (lf 1085498367650955440) (lf 13356032135)) (node (lf 88520954929289) (lf 128656552321162) (lf 3350935) (lf 88520954929289)) (node (lf 12282355879) (lf 14430052505) (lf 131951596797976) (lf 12282355879)) (node (lf 62126769446929) (lf 16040927459) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 95117487743115) (lf 139101174472885) (lf 139104664576181) (lf 95117487743115)) (node (lf 981886983751221386) (lf 1712209) (lf 3375457) (lf 981886983751221386)) (node (lf 10994520702001000833034) (lf 122610245001371) (lf 1835104) (lf 10994520702001000833034)) (node (lf 132504104607889) (lf 1908937) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 95667176464518) (lf 106115489988768) (lf 139104664395965) (lf 95667176464518)) (node (lf 53328528777233) (lf 133605361377491) (lf 3457393) (lf 53328528777233)) (node (lf 4094042157) (lf 121510733389981) (lf 123157785346106) (lf 4094042157)) (node (lf 1089973376486105234) (lf 68727060930667) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 9799024774) (lf 1414163272303001626) (lf 1958123) (lf 9799024774)) (node (lf 86321931657363) (lf 15638012103) (lf 3326245) (lf 86321931657363)) (node (lf 1482921) (lf 14967038151) (lf 117657408552976) (lf 1482921)) (node (lf 97318524510375) (lf 193520556802080) (lf 131957099724906) (lf 97318524510375))) (node (node (lf 2885902347) (lf 68723839311901) (lf 133605898215603) (lf 2885902347)) (node (lf 720660063086346376) (lf 15906480331) (lf 3506497) (lf 720660063086346376)) (node (lf 1384489) (lf 1843401) (lf 105563585773596) (lf 1384489)) (node (lf 106114751783081) (lf 16040878247) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 95118293082253) (lf 139100905971869) (lf 1135041812513849524) (lf 95118293082253)) (node (lf 121508719730843) (lf 62128917192721) (lf 3514795) (lf 121508719730843)) (node (lf 102815948431499) (lf 990912328639266970) (lf 2064508) (lf 102815948431499)) (node (lf 8855301943827497287824) (lf 1630362445917470794) (lf 8855301943827497287824) (lf 8855301943827497287824))) (node (node (lf 7674566190327676371080) (lf 696393) (lf 139104060407996) (lf 7674566190327676371080)) (node (lf 53330676293657) (lf 1089988771796639890) (lf 3342709) (lf 53330676293657)) (node (lf 11611234445) (lf 139103322218701) (lf 117660629778496) (lf 11611234445)) (node (lf 16443154611) (lf 132507057873069) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 10134560903) (lf 103916399648923) (lf 1657386792527921200) (lf 10134560903)) (node (lf 100615582834823) (lf 1663051) (lf 3359023) (lf 100615582834823)) (node (lf 1324087979945549830) (lf 999917328870719638) (lf 133050571571216) (lf 1324087979945549830)) (node (lf 1071952929991475342) (lf 15101321425) (lf 1071952929991475342) (lf 1071952929991475342))) (node (node (lf 10403045515) (lf 106115557187741) (lf 1099011914909499570) (lf 10403045515)) (node (lf 102814874558611) (lf 15906611405) (lf 3408207) (lf 102814874558611)) (node (lf 11879653543) (lf 1794139) (lf 133051376877596) (lf 11879653543)) (node (lf 132504104607919) (lf 127558517047462) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 1140973575) (lf 1581121) (lf 2007273) (lf 1140973575)) (node (lf 8117288054694580748428) (lf 132506252353737) (lf 3359083) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 53332555816989) (lf 102266795671606) (lf 129205167055019)) (node (lf 100617462112403) (lf 130307900137643) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 3422773267) (lf 14228750536) (lf 1949918) (lf 3422773267)) (node (lf 123705863938201) (lf 16443416787) (lf 3391869) (lf 123705863938201)) (node (lf 15906250925) (lf 139103053652125) (lf 131954281152576) (lf 15906250925)) (node (lf 3825655847) (lf 139104396091597) (lf 3825655847) (lf 3825655847)))) (node (node (node (lf 11208351879) (lf 102816283967642) (lf 132506789224625) (lf 11208351879)) (node (lf 819738705199775878) (lf 129206375243915) (lf 3359035) (lf 819738705199775878)) (node (lf 100616656707719) (lf 15101255881) (lf 105563317338136) (lf 100616656707719)) (node (lf 62126769446959) (lf 1859683) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 13624369291) (lf 103916399599773) (lf 16980549875) (lf 13624369291)) (node (lf 120409073885339) (lf 183623811153990) (lf 3391835) (lf 120409073885339)) (node (lf 15637815465) (lf 122610379350227) (lf 1523770) (lf 15637815465)) (node (lf 132503030833297) (lf 197919140020264) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 96216999387275) (lf 1441187618644951072) (lf 1711436585663037500) (lf 96216999387275)) (node (lf 1318945) (lf 1080987069898621072) (lf 3539307) (lf 1318945)) (node (lf 1053937981860438154) (lf 123709890977997) (lf 128655075131446) (lf 1053937981860438154)) (node (lf 133603213631667) (lf 1071986469458493610) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 14161191059) (lf 14430052551) (lf 3482023) (lf 14161191059)) (node (lf 123708011454617) (lf 1745045) (lf 3539325) (lf 123708011454617)) (node (lf 8707709976289488486540) (lf 9298167940976811278492) (lf 131955757547606) (lf 8707709976289488486540)) (node (lf 12282282134) (lf 1135039063399416012) (lf 12282282134) (lf 12282282134))))) (node (node (node (node (lf 1138823) (lf 1531963) (lf 16175194347) (lf 1138823)) (node (lf 14161240211) (lf 7047028807) (lf 3244315) (lf 14161240211)) (node (lf 1008911880453030032) (lf 14967038163) (lf 100065222246416) (lf 1008911880453030032)) (node (lf 1360113478899417102) (lf 1843297) (lf 128657893703776) (lf 1360113478899417102))) (node (node (lf 900812294652502150) (lf 68723570860061) (lf 1990771) (lf 900812294652502150)) (node (lf 10805780631) (lf 128657491845258) (lf 3375425) (lf 10805780631)) (node (lf 11745419399) (lf 1761433) (lf 1277980) (lf 11745419399)) (node (lf 106114751783085) (lf 15638225063) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 112709673787531) (lf 106115557073053) (lf 134706483601589) (lf 112709673787531)) (node (lf 1286173) (lf 7584096337) (lf 3408225) (lf 1286173)) (node (lf 10994736881380184383498) (lf 999920078253867210) (lf 1917034) (lf 10994736881380184383498)) (node (lf 8855301943827497320616) (lf 1908905) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 82209907429036952849072136) (lf 12953452704) (lf 139104597410012) (lf 82209907429036952849072136)) (node (lf 53330676293661) (lf 133605092909203) (lf 3482023) (lf 53330676293661)) (node (lf 7315365933) (lf 139103053766813) (lf 128655343566906) (lf 7315365933)) (node (lf 4094107701) (lf 13429788191944845393964) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 4764803079) (lf 1414163272302936090) (lf 16040943791) (lf 4764803079)) (node (lf 99516339658901) (lf 1712329) (lf 3162407) (lf 99516339658901)) (node (lf 1482925) (lf 14967038103) (lf 119856431841296) (lf 1482925)) (node (lf 1071953480082866342) (lf 1585320401323032608) (lf 138554169589866) (lf 1071953480082866342))) (node (node (lf 10403029131) (lf 68723570810909) (lf 134156727894226) (lf 10403029131)) (node (lf 1269787) (lf 13758980237) (lf 3522881) (lf 1269787)) (node (lf 3825541159) (lf 1843353) (lf 117658213859356) (lf 3825541159)) (node (lf 97318524493969) (lf 16040648871) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 112710479126669) (lf 139100905906333) (lf 942167) (lf 112710479126669)) (node (lf 121508719763613) (lf 132506252353741) (lf 3539297) (lf 121508719763613)) (node (lf 129205167038635) (lf 999919527894007962) (lf 105564793733166) (lf 129205167038635)) (node (lf 8855301943827363070096) (lf 1630362445917470762) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 7674638247921714299016) (lf 1679561) (lf 1139544861982818492) (lf 7674638247921714299016)) (node (lf 53330676293649) (lf 1089990970819895442) (lf 3252619) (lf 53330676293649)) (node (lf 15906218155) (lf 123709890863261) (lf 119859653066816) (lf 15906218155)) (node (lf 16443220149) (lf 139104127639757) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 11208302727) (lf 103366643826858) (lf 1657386792527724592) (lf 11208302727)) (node (lf 118209782161559) (lf 7181393995) (lf 3408175) (lf 118209782161559)) (node (lf 100617059377319) (lf 15101255893) (lf 138548129792016) (lf 100617059377319)) (node (lf 1450033) (lf 15101321377) (lf 1450033) (lf 1450033))) (node (node (lf 11476787339) (lf 139101174472891) (lf 133605831098546) (lf 11476787339)) (node (lf 120407060603027) (lf 14832738445) (lf 3490127) (lf 120407060603027)) (node (lf 11342766217) (lf 1558296054712647754) (lf 138548935098396) (lf 11342766217)) (node (lf 132503030849681) (lf 130857454583974) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 3154255887) (lf 35738221944865) (lf 1999080) (lf 3154255887)) (node (lf 8117414157133615939724) (lf 132505178546321) (lf 3391851) (lf 8117414157133615939724)) (node (lf 129204361715851) (lf 68725718605853) (lf 105565330604086) (lf 129204361715851)) (node (lf 133602945179827) (lf 131407411962027) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 5570256915) (lf 1630279) (lf 3227907) (lf 5570256915)) (node (lf 106113677893777) (lf 14295916693) (lf 3416479) (lf 106113677893777)) (node (lf 12684992653) (lf 9298167940976811344076) (lf 138551351017536) (lf 12684992653)) (node (lf 100617327796375) (lf 139104396091565) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 13355835527) (lf 1548349) (lf 1085498367919587536) (lf 13355835527)) (node (lf 963853893275631750) (lf 129207314768011) (lf 3391803) (lf 963853893275631750)) (node (lf 12282306727) (lf 1843415) (lf 119856968712216) (lf 12282306727)) (node (lf 62125695688721) (lf 23757471843) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13624500363) (lf 139100906021037) (lf 16443662549) (lf 13624500363)) (node (lf 120409073868947) (lf 183623811153934) (lf 3473755) (lf 120409073868947)) (node (lf 1044931881915957384) (lf 121510733439179) (lf 1572928) (lf 1044931881915957384)) (node (lf 106114751733905) (lf 1974505) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 96216999387271) (lf 106115557105825) (lf 1711436585662906428) (lf 96216999387271)) (node (lf 35736342732825) (lf 1728595) (lf 3342701) (lf 35736342732825)) (node (lf 1053944578930204810) (lf 139103053766869) (lf 131953610063926) (lf 1053944578930204810)) (node (lf 133602945163411) (lf 1062978719843958954) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 10403111059) (lf 13490512007) (lf 3514795) (lf 10403111059)) (node (lf 123708011454609) (lf 16443482325) (lf 3383707) (lf 123708011454609)) (node (lf 1433647) (lf 15101321435) (lf 138552827412566) (lf 1433647)) (node (lf 100617260679318) (lf 1135039063399415980) (lf 100617260679318) (lf 100617260679318))))) (node (node (node (node (lf 1204359) (lf 33539064422427) (lf 1974511) (lf 1204359)) (node (lf 14161436819) (lf 14027399367) (lf 3391773) (lf 14161436819)) (node (lf 160532187676712) (lf 14430134471) (lf 102264245534736) (lf 160532187676712)) (node (lf 1360113478899384334) (lf 53332555735073) (lf 131956428636256) (lf 1360113478899384334))) (node (node (lf 1812062219) (lf 68723839311925) (lf 134706483716275) (lf 1812062219)) (node (lf 10268893321) (lf 14027432139) (lf 3408193) (lf 10268893321)) (node (lf 12282290311) (lf 1843413) (lf 100066027552796) (lf 12282290311)) (node (lf 97318524526737) (lf 16040927399) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 95118293049483) (lf 139101174472877) (lf 16980549845) (lf 95118293049483)) (node (lf 85837127663781805736280084) (lf 6510223377) (lf 3473761) (lf 85837127663781805736280084)) (node (lf 102816082665643) (lf 999920078253867162) (lf 1966192) (lf 102816082665643)) (node (lf 8855234388183685070992) (lf 16175145161) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 114909770817679) (lf 106115489988768) (lf 139104597409980) (lf 114909770817679)) (node (lf 35736342700049) (lf 133605361344659) (lf 3506545) (lf 35736342700049)) (node (lf 11879686315) (lf 139103322218709) (lf 131953878499386) (lf 11879686315)) (node (lf 12685058227) (lf 139104396091627) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 2617368583) (lf 1414162721943142426) (lf 1958063) (lf 2617368583)) (node (lf 954862087250813074) (lf 15638077641) (lf 3162411) (lf 954862087250813074)) (node (lf 12081004712) (lf 14430036119) (lf 123154966773776) (lf 12081004712)) (node (lf 1071953480082866318) (lf 193520556703776) (lf 138554572243056) (lf 1071953480082866318))) (node (node (lf 11476770955) (lf 106115557187765) (lf 134156727894194) (lf 11476770955)) (node (lf 50031738724379) (lf 14832771277) (lf 3162439) (lf 50031738724379)) (node (lf 3825541129) (lf 1646745) (lf 119857237147676) (lf 3825541129)) (node (lf 132503030849705) (lf 130857454813382) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 918828891648401546) (lf 9298010295745849426076) (lf 942135) (lf 918828891648401546)) (node (lf 121508719730829) (lf 123709085556881) (lf 3342691) (lf 121508719730829)) (node (lf 129204227498123) (lf 1810525) (lf 123156980039726) (lf 129204227498123)) (node (lf 1466419) (lf 1630362445917274154) (lf 1466419) (lf 1466419))) (node (node (lf 7674638256168252850316) (lf 1745097) (lf 1139544861982818492) (lf 7674638256168252850316)) (node (lf 88521223381137) (lf 1745107) (lf 3187075) (lf 88521223381137)) (node (lf 12685025453) (lf 139103322218653) (lf 123158187999296) (lf 12685025453)) (node (lf 1098981675319574676) (lf 139104127639725) (lf 1098981675319574676) (lf 1098981675319574676)))) (node (node (node (lf 13355786375) (lf 103366643826842) (lf 1657386792259289136) (lf 13355786375)) (node (lf 118209782145171) (lf 129207314784459) (lf 3506479) (lf 118209782145171)) (node (lf 96218610196615) (lf 1761493) (lf 1245208) (lf 96218610196615)) (node (lf 62125695688745) (lf 15101304993) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 13624270987) (lf 103916399665309) (lf 2007157) (lf 13624270987)) (node (lf 102814874558603) (lf 15906480269) (lf 3539279) (lf 102814874558603)) (node (lf 15637749927) (lf 1558296054712647706) (lf 1425454) (lf 15637749927)) (node (lf 106114751766673) (lf 130857051930790) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 3154239499) (lf 1441187618913452064) (lf 2072701) (lf 3154239499)) (node (lf 8117414155484147122316) (lf 1008921229187940496) (lf 3457387) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 68725987057693) (lf 119858981978166) (lf 129205167022219)) (node (lf 133603213615283) (lf 1071986469458690250) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 10403094675) (lf 5839069255) (lf 3326211) (lf 10403094675)) (node (lf 123705863938193) (lf 1810645) (lf 3473789) (lf 123705863938193)) (node (lf 15906349229) (lf 8265136760400524181660) (lf 123159664394326) (lf 15906349229)) (node (lf 12282380454) (lf 132507057627309) (lf 12282380454) (lf 12282380454)))) (node (node (node (lf 11208417415) (lf 35738222026805) (lf 1085498367919587504) (lf 11208417415)) (node (lf 1253401) (lf 128657491853515) (lf 3506491) (lf 1253401)) (node (lf 11342766215) (lf 15101255833) (lf 123155503644696) (lf 11342766215)) (node (lf 62126769446957) (lf 16309379299) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 7453250302387237781643) (lf 139100906021021) (lf 16443662517) (lf 7453250302387237781643)) (node (lf 120409073868939) (lf 183623811121166) (lf 3490139) (lf 120409073868939)) (node (lf 1400875) (lf 122610245066955) (lf 1753174) (lf 1400875)) (node (lf 132504104607913) (lf 16175145161) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 783705509597364358) (lf 12953551024) (lf 1711436585126035516) (lf 783705509597364358)) (node (lf 53328528777241) (lf 133605092925651) (lf 3375473) (lf 53328528777241)) (node (lf 1417261) (lf 121510733455517) (lf 138550679928886) (lf 1417261)) (node (lf 133603213598867) (lf 1071985919098699946) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 12013723795) (lf 14430036103) (lf 3547567) (lf 12013723795)) (node (lf 1008894837687255184) (lf 14832803989) (lf 85771570872336) (lf 1008894837687255184)) (node (lf 26941189349391) (lf 15101321431) (lf 123159932829786) (lf 26941189349391)) (node (lf 35737953558553) (lf 1080994218401956012) (lf 35737953558553) (lf 35737953558553))))) (node (node (node (node (lf 1204363) (lf 1414163272303001642) (lf 16175194287) (lf 1204363)) (node (lf 1220629) (lf 1646791) (lf 3178789) (lf 1220629)) (node (lf 1417385) (lf 14430134423) (lf 105562780467216) (lf 1417385)) (node (lf 1360112928808026126) (lf 193520556802128) (lf 138553498501216) (lf 1360112928808026126))) (node (node (lf 2885804043) (lf 68723839311917) (lf 134706483585203) (lf 2885804043)) (node (lf 10805780629) (lf 14832738507) (lf 3473729) (lf 10805780629)) (node (lf 819750800968704134) (lf 1745049) (lf 102265050841116) (lf 819750800968704134)) (node (lf 132503030849709) (lf 15637995687) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 112710479093899) (lf 139101174472861) (lf 16980549813) (lf 112710479093899)) (node (lf 121506840682651) (lf 7583965201) (lf 3490145) (lf 121506840682651)) (node (lf 129204361732267) (lf 999920078253801626) (lf 1982578) (lf 129204361732267)) (node (lf 8855301943827497320592) (lf 16175145129) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 6493974569610265067656) (lf 630857) (lf 139104597278908) (lf 6493974569610265067656)) (node (lf 53328528744465) (lf 981902380739747986) (lf 3539313) (lf 53328528744465)) (node (lf 12684992683) (lf 123709890928797) (lf 138550948364346) (lf 12684992683)) (node (lf 12148170901) (lf 132507057873101) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 9597689991) (lf 103916399648939) (lf 1657386792527921232) (lf 9597689991)) (node (lf 100615582834835) (lf 1908937) (lf 3326251) (lf 100615582834835)) (node (lf 1368103) (lf 122609976533143) (lf 131951059927056) (lf 1368103)) (node (lf 1071953480082833550) (lf 15101321437) (lf 1071953480082833550) (lf 1071953480082833550))) (node (node (lf 13624254603) (lf 106115557187757) (lf 134156727763122) (lf 13624254603)) (node (lf 10404224881745549475850) (lf 15906513101) (lf 3359055) (lf 10404224881745549475850)) (node (lf 7046897705) (lf 1008923978503880856) (lf 123155772080156) (lf 7046897705)) (node (lf 106114751783057) (lf 130857454813350) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 1171471) (lf 9298023808193998979228) (lf 712759) (lf 1171471)) (node (lf 6936696433977169445004) (lf 132505178579089) (lf 3342697) (lf 6936696433977169445004)) (node (lf 102816082649227) (lf 68725987057755) (lf 131953073193006) (lf 102816082649227)) (node (lf 102816619602099) (lf 1630361895557480490) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 7674638256168252833928) (lf 1745101) (lf 1958111) (lf 7674638256168252833928)) (node (lf 106113677893785) (lf 14832804051) (lf 3375485) (lf 106113677893785)) (node (lf 11879686285) (lf 139103053717661) (lf 128655746220096) (lf 11879686285)) (node (lf 1499191) (lf 130307900154029) (lf 1499191) (lf 1499191)))) (node (node (node (lf 10134610055) (lf 103366643761306) (lf 132507057856689) (lf 10134610055)) (node (lf 118209782145159) (lf 120410282221707) (lf 3522863) (lf 118209782145159)) (node (lf 11745435815) (lf 14430150809) (lf 102264782405656) (lf 11745435815)) (node (lf 35737416622097) (lf 1013431976714698912) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 11476885643) (lf 139100906021045) (lf 1675403390463148084) (lf 11476885643)) (node (lf 120407060603019) (lf 8707854109071898132620) (lf 3359067) (lf 120407060603019)) (node (lf 11879653513) (lf 1558296054712582170) (lf 1490998) (lf 11879653513)) (node (lf 132504104607917) (lf 1908841) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 3154239495) (lf 1441187618913386528) (lf 1711436585663037532) (lf 3154239495)) (node (lf 8117414157133615890572) (lf 1080987069898653840) (lf 3506539) (lf 8117414157133615890572)) (node (lf 837765199746654346) (lf 123709890978005) (lf 123157516910646) (lf 837765199746654346)) (node (lf 102816619585683) (lf 1071986469458690218) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 12013707411) (lf 1468220762355195910) (lf 3350935) (lf 12013707411)) (node (lf 106113677861009) (lf 2007253) (lf 3506557) (lf 106113677861009)) (node (lf 15906218125) (lf 9298167940976811344028) (lf 128657222615126) (lf 15906218125)) (node (lf 12282380438) (lf 139104127393965) (lf 12282380438) (lf 12282380438)))) (node (node (node (lf 13355901063) (lf 35738222026781) (lf 1085498367919390896) (lf 13355901063)) (node (lf 10268893333) (lf 119860459298954) (lf 3522875) (lf 10268893333)) (node (lf 100617059360903) (lf 1761481) (lf 128653061865496) (lf 100617059360903)) (node (lf 62126769446953) (lf 16242262243) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 86321394720907) (lf 106115557138589) (lf 139104664576213) (lf 86321394720907)) (node (lf 981870491076804746) (lf 183623408467982) (lf 3539291) (lf 981870491076804746)) (node (lf 58827831894059) (lf 122610245066907) (lf 1785946) (lf 58827831894059)) (node (lf 132503030800529) (lf 16175145129) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 95667176464522) (lf 12953551008) (lf 139104664527037) (lf 95667176464522)) (node (lf 35736342732817) (lf 133605361361107) (lf 3408241) (lf 35736342732817)) (node (lf 7315234859) (lf 139103053766861) (lf 105565599039546) (lf 7315234859)) (node (lf 837769598330101906) (lf 1941613) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 14161207443) (lf 117661167575174) (lf 3383707) (lf 14161207443)) (node (lf 1008911880453062808) (lf 16443416725) (lf 1179664) (lf 1008911880453062808)) (node (lf 25841409253391) (lf 14967070935) (lf 131956025983066) (lf 25841409253391)) (node (lf 35737953542169) (lf 1135037413930401964) (lf 35737953542169) (lf 35737953542169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1536286819b0a99 0x152e0cd81a10a95 0x152c28081990a0d 0x141e16182b88a03) (w 0x128a2a5c28b04e1 0x11f4255458f89f6 0x16461ce83ac8957 0x1242190c32104e1)) (q (w 0x13ec24c459389f6 0x12462c784908933 0x12022cac2e10685 0x5440c844818992) (w 0x166609e82168b2f 0x9622cdc59309b9 0x4fc0c1459d8332 0x168629a85390b3f))) (q (q (w 0x11922d1c1dd0011 0x128a2d2c16702d6 0xf9420d45a78932 0x16ae21c842e8b53) (w 0x16b627884f30985 0x16be29d82470a91 0x12a42d8c4c9098d 0x98a2dac38b0b67)) (q (w 0x132425945b7837a 0x12922dcc4950967 0x12da2ddc4f109e6 0x16fe26085bd89f6) (w 0x126a23dc47b0939 0x11ec25e449b89e6 0x12762de84ee88f7 0x97c131816d0499)))) (q (q (q (w 0xda41b28270897b 0xc5e18b832086cb 0x95a190c1210315 0x113c2a945c18b66) (w 0x113c29e45c38ad2 0x125a2e3c5370b8b 0x68c130449788fa 0x172e227855c8b93)) (q (w 0x13c22e6c35f04e1 0x68c08644f189e6 0x41423b84888b9f 0x1226018819088ef) (w 0x84a2e7c1a90b9d 0x1746117825d02ca 0x174e10a80370425 0xe2c0c285930981))) (q (q (w 0x175e22785568bab 0x10b22ecc1b104b9 0xe741eb45db8872 0x12be27d84ae8bbb) (w 0x13cc25c45df8982 0x17861dd85788973 0x173c2f1c1e503e9 0x10341d945cf8242)) (q (w 0x4840c845e58242 0x88410f85328bcf 0x53c24482168bd3 0xd84068448988de) (w 0x8b40e782128bd7 0x23c0eb81f68bdb 0xa2c14784208bdf 0x17ce23c84e08be3))))) (q (q (q (q (w 0x14bc2c383530af9 0x59c0ba83d88beb 0x17e615784008bef 0x134227dc4fb09a1) (w 0x13ec27744d18b1e 0x60c24882568b1f 0x137e27884de8bf7 0x82a2fec16502b5)) (q (w 0x11f424f45a78b4e 0x127e1ef845c88fb 0x17fe01b803907b9 0x107420f828d05a9) (w 0xcc01a83dc8c03 0x11e623c84a68c07 0x1382302c2fb06e9 0xd6c2e6447988f2))) (q (q (w 0x135627184d489c3 0x138e0b3816d0319 0x134a2e6c13f0799 0xf7c23444d389e6) (w 0x18261de841a8c0f 0x143a2cdc59b0305 0x5ec0cc854f032e 0x182e1f0845c8a9f)) (q (w 0x9c2306c3e10825 0x88c294435986b2 0xc4c18c82708a53 0x183e19482708627) (w 0xd62308c2ef04e1 0x41c0e3435786ae 0x13bc22e41c78392 0x79412f41c988fe)))) (q (q (q (w 0xb44138435983be 0x11fe0ec81fa85a3 0x85a309c1d90431 0xbdc2314615845e) (w 0x1866143827e8c2f 0xde22e0c5c10711 0xe321bbc37704de 0x132427243798592)) (q (w 0x13960ec81f68993 0x177230dc2fb0855 0xa9c1a245dd8812 0x764219461d8696) (w 0x3ec16683968c3f 0x188e0ba84628c43 0x12da312c2b107fd 0x10720e4c3330392))) (q (q (w 0xf841e444b7837a 0x18a61dd84208c4f 0x183a315c0ef04bd 0xb2c168460f864a) (w 0x106c0b886248597 0xfd413842d18842 0x8a312c5f1083a 0x3e037806d001e)) (q (w 0x104a011c4c9098d 0xb0c1c5406f8586 0x1326161840e898f 0x7e2316c43b0855) (w 0x8c431541198232 0x18c62dd845c8c5f 0x18ce11080e904aa 0x168a31ac2c10715)))))) (q (q (q (q (q (w 0x1c0ab463782aa 0x18ee11182088c73 0x18f62078023070d 0x11c231fc1bd04b9) (w 0x1fc0fb46418806 0x191620484708c87 0x191e1e1811b075d 0x192621e81d30859)) (q (w 0xbb4138464b821a 0xebc010827e8c9b 0x118a328c3ad0c9f 0xa441ec46538872) (w 0x74c2174655827a 0x177c1c54657887a 0x2f41a546598576 0xd6e1ad84628cb7))) (q (q (w 0xf5c1ea803b053d 0x197e1dd841a8cbb 0x7d2330c1fd04b1 0x462331c1f7003a) (w 0x11d400041198122 0x6239800088eb 0x1212082c4870209 0x13b4256447389e6)) (q (w 0x121e276848a890b 0x2245c4ed0919 0x1284247400189d6 0x11d62508474891b) (w 0x49a247c12503bd 0x12861da813503ee 0x18ea256c4b90961 0xdc0ac44b1815a)))) (q (q (q (w 0x8540b381588973 0x1c04184eb8432 0x81610283cc89db 0x13ce12b84790825) (w 0x10ca30dc2ef0c35 0x11c231dc42d05e2 0x5d41fe4665880a 0x127419b466788ce)) (q (w 0x88c1a980ad08ba 0x18c631882568cd3 0xb42335c07f05cd 0x21417342d18776) (w 0x19be09281f88cdb 0x11d61cd84750999 0xdac16680f5072d 0x73416d842e81eb))) (q (q (w 0xe5e08783b2859b 0x114c338c3c30219 0x114c1d181f48ce7 0xf7c0c986308ceb) (w 0x18c61dd841b0842 0x98233bc23308d1 0x72233cc1930436 0x10020e4c3e10526)) (q (w 0x2233dc3dd02d6 0x5b40e2467d8032 0x103a33fc26304be 0x11f4258468187c2) (w 0x111433384628d07 0xa440558346888b 0x96423c84148ccf 0x34c03a808c8d0b))))) (q (q (q (q (w 0x6c188468781ae 0x1a2e07185c08d13 0xdbe1b7837104e1 0x24c346c11b03f1) (w 0x185e17a86168d1f 0x115a348c0e904a9 0x9e41d6469387c2 0x107c146841c8d2b)) (q (w 0x164620485908d2f 0x102434cc39d07a9 0x10fc16e842a8d37 0x1a7e0dd810c8d3b) (w 0x1a861f3829507a9 0x16a2351c1c104c5 0x11dc26745a98806 0x1a962d68388899f))) (q (q (w 0xa241d746a788b6 0x118410a46a9876a 0x87c34546ab885e 0x1a64153865c8d5b) (w 0xa3c2d446af873a 0x2d410b45a98516 0xb9a359c1550d63 0x13b235ac29f000e)) (q (w 0x52c10b44ed810a 0x7640fa46b7845e 0x1aee1aa838a8d73 0xd761b0835d04e1) (w 0x116c35ec43508a5 0xb041c584c309e2 0x1172318c3bb0c62 0xd54111838b0b5a)))) (q (q (q (w 0x1afe01081268b5b 0xeb21f8c3f108c5 0xb4235fc3af0d7e 0xf1413842d1880a) (w 0xc7c18a8270878b 0x1a561e086948d83 0x1b0e1d682870ca1 0x1b16196832704e1)) (q (w 0x152e17a82ad0a95 0x95a363c3e70835 0x111c22946c98442 0x1b361db83ac8d97) (w 0x1b3e04a81d703f5 0x1b4611a81cf0429 0x1912369c1eb0891 0x92c08646d586fa))) (q (q (w 0x1b661fb84688daf 0x186236dc5bf066d 0xb2c36346dd803e 0x1b7e17284328d8f) (w 0x1642370c4e10ca5 0x114a371c287051e 0x1b9e08686e5887a 0xe2a374c2210c61)) (q (w 0xaa41a146eb8046 0xd7c32943438562 0x19be048866e8ddb 0x1b02377c5b109ad) (w 0xd0e170837f0686 0x852378c5b10719 0xb0c34046f383b2 0x10f40ea842e8d03))))))) (q (q (q (q (q (q (w 0x1b041a186ec8deb 0x10ac336842c8687 0x1bb6117825c8cdb 0x9c237bc0030131) (w 0x5ac0ab46f987ce 0x111622282708df7 0xd1a37ec0230825 0x67c23b46ff86ba)) (q (w 0x64c208419d833a 0x67e229825d076e 0x18b2380c0f304bd 0x185c138462d85ba) (w 0x12da2d4c3e50b52 0xa9c30844b7877e 0x103c011838c8c23 0x185e1e18452881f))) (q (q (w 0xde4381c0230829 0x168c10a47058592 0x11ee23d820a8e0f 0x119a384c1cd03e9) (w 0xac420d470b888e 0x5c4232470d84e2 0x1c4617b84488e1f 0x1bf41bc471388a6)) (q (w 0x38435343798592 0x1c0c1c646fd86aa 0x7403f80088e07 0x8a41aa85c08e2b) (w 0x1c6601b80088e2f 0x16d61a785b50d91 0xcda38dc39d07b9 0x11e4306471d8526)))) (q (q (q (w 0xdac1b382708e3f 0xdae1a886ac86cf 0x7fe10e81ff04a9 0x10aa10ec3990d99) (w 0x63a12ac2f705da 0xe7412a46ad80b6 0xe8c20c818e8d9b 0x1c8e0d3818c8e43)) (q (w 0x119a392c2ed05cd 0x17f40c8472783ca 0x1b1c30745fd831e 0xbb433546c7864a) (w 0x1ca614983ce8cd7 0x1cae1c485bf0665 0xf741eb82a9053d 0x1cbe0dd82628e5b))) (q (q (w 0x432398c1dd0429 0x35a399c243047e 0x19ea03ac0d300ea 0x9c233dc699073a) (w 0x10f42164735851e 0x45c0c5473783aa 0x8bc116810c8e73 0x85c04082128e77)) (q (w 0x7f4191851c8e7b 0x1d0607085228e7f 0x1d0e09e84970305 0x166e306813f0b35) (w 0xd123a2c2a505a9 0x95a3a3c27105ea 0x79412745a78b4e 0x1f4004474982da))))) (q (q (q (q (w 0x10ac0f481de8e97 0xb84219474d8866 0x10ac0f484328e9f 0x77c219475185c2) (w 0x1d1a3a8c2e10ea2 0x1c7c36447478c3a 0x4840fc471f8342 0x1d560b5841c8ea7)) (q (w 0xeb41da8135024d 0x87c06f8256824f 0x1cfe39f85568eaf 0x1bee1ee86fb07a9) (w 0xdd23acc6eb0c19 0x119c232875b8562 0x19860cc86608ebb 0x1b4a248c4910301))) (q (q (w 0x5d4200446188c2 0x6400d83b48ebf 0xc4413c87468037 0xba417783468e8f) (w 0x43c38442e98cb6 0x125c23e8181040e 0x1d861dd83ae8e13 0x114a37cc5f10df1)) (q (w 0x83c0ef47638e6a 0x119415381e507b6 0x2143b183eb08c6 0x95421c842d0856) (w 0xf5c15483dc87b7 0x1d9602984fe87d7 0x103a3b3c2c70829 0xb1c286440f8586)))) (q (q (q (w 0xc30c81268ed3 0x113c2ba476b82ae 0x103c22785e08aeb 0x155a2bac3b70aea) (w 0x15d42ad8557881e 0x7c00a80a901b2 0x54c0048123076a 0x4340ea81e70ed6)) (q (w 0x9ac1db83c3065e 0xf7436183df07de 0xcf41bd869b0cf6 0x191420483030cda) (w 0x10b4215808507b6 0x1a843b1401584aa 0x190420183030cda 0x562158255002a))) (q (q (w 0x95620183e907ad 0xa7c001827f024d 0x15d616182ba87df 0x85a350c0e30a45) (w 0x1d7e1f583d70ebe 0x12b619b84ad0575 0x6340c580310cf9 0x51433ec2170e7a)) (q (w 0x47c04881fa8ec7 0xffe15783fe83f7 0x8523b5c41d0842 0x19623b6c21902ce) (w 0x9fa32cc2c50526 0xe741da476f8d52 0x1dce1ce83ae8ee3 0xa82177c2ef05cd)))))) (q (q (q (q (q (w 0x17f21a5c34b0c3a 0x14ca2fec191028e 0x1052299c34f06a2 0xb0c1c6461d8dd6) (w 0x1dd613782d48dd7 0x17c23bbc2cb0841 0xa4c15c4779880a 0x1dee14982ba8573)) (q (w 0xeca3bec40b0e59 0xd542c0477f8812 0x11922c0c5330a5a 0xac41fe47818872) (w 0x1df60a8877c8f07 0x17d22cbc40b0b2d 0xf842a145818b02 0x11943c184668beb))) (q (q (w 0xdec1be82e68f07 0x45608a86ac8f0b 0x1e1e00b801d031d 0x111c36b478988de) (w 0xd442a4852308d2 0x5ac08646d7869e 0x7d43c4874a8f17 0x13841ba478983f2)) (q (w 0xbec1b782ad06ca 0x5c420587628f1b 0x9b43ba478f82ea 0xb5c13582d88eeb) (w 0x5ac0b8818a85af 0xcc0ad42d988de 0x6fc086415b831e 0x8cc12e41bf8372)))) (q (q (q (w 0xfcc098810c8f23 0x9923c9c41b0842 0x6dc34b42658262 0x16bc132810d07e6) (w 0x38407585230a76 0x151a132c45501b2 0x14f421c85af8896 0x78c24281048f2b)) (q (w 0x95c096800b04ee 0x128c03182bd04b2 0x12542c984810966 0xc041608765030a) (w 0xa041de87950f26 0x2e20284ff021e 0x18e1f984050c11 0x14d4232800b0a75))) (q (q (w 0x64c0d3816d036e 0x10141d9869704ca 0xa3414282d309fe 0xfcc0ae810b00c6) (w 0x11943c684688017 0xeec202841c825b 0x4b413bc16d04cb 0x101420f412d87e6)) (q (w 0xa0609683f302da 0x37c2a187650cb1 0x13fc29a853b07b2 0x6fc0d381b702ca) (w 0x148c20282a7083e 0xdbc13885410a7e 0xd3417d836509c2 0x4b4140846508d2))))) (q (q (q (q (w 0x150206fc3f30216 0x9b4031800b0596 0x113429b400b81be 0x37e1e3845280c7) (w 0x46c238830b03f1 0x113429e8537080a 0x37c21c85470896 0x4b6226854681bf)) (q (w 0x14da06fc0df0219 0x1b2c06f41bf889e 0xa4c29f40df8776 0xa06169827084db) (w 0x1c92142c24908cd 0x4fc1e5428d8d82 0xf2e1a7853e85a7 0x45c0ef80070df5))) (q (q (w 0x10f431b810d0236 0xe74204842b0866 0x5d406a85228903 0xf7c200866902ee) (w 0x1417344858a92 0xb8c004460984fe 0xa54304465984fa 0xa6c004478d84e2)) (q (w 0xb9635a82e50f27 0x6043b2819300d5 0x10842a24187830e 0x13fc3b282bd058e) (w 0xf0c3c5406b80d6 0x1e3432883eb0d36 0x102432c828704e2 0x1ad621e843b073a)))) (q (q (q (w 0xf0c1d780210901 0x102434d816b021a 0x18dc0ab4481873a 0xf0c1d78021022e) (w 0x1e561ce8409021a 0x1afc01081db0011 0x1a0c25a4797875e 0x150406a85070a46)) (q (w 0x2418d808100ee 0x1de0e6827304fe 0x1400f81f903bd 0x14e43cb83a700ee) (w 0x41c0b3814b028e 0x14fc32f85450f2a 0xa9415382a90556 0xfac2408291052a))) (q (q (w 0x10f421d840904e2 0x6fa03bc39d0866 0x9ec29e800903b6 0x1ad4219807704f2) (w 0x6fa03bc549073a 0xaa61ce842d03a6 0x1e3419e826f053d 0x10242fe86450df6)) (q (w 0x5219ec39d0856 0xaa4086833d03b2 0x6c01086510786 0x21429e800904f6) (w 0x1dc215842d0cb2 0x1772010c39d0812 0x191c08683ed0b4a 0x10e41ed842d03a6)))))))) (q (q (q (q (q (q (q (w 0x10aa03bc39d0812 0xa6c1f58007051a 0x840a6840907ba 0x9c213dc39d00ee) (w 0x9ec21d8287850e 0x191c086814d07d6 0x102403b802103a6 0xfac143427b873a)) (q (w 0x10ec21e81df0c6e 0x1c001839d0812 0x5413d80770042 0x61a13dc39d04f6) (w 0x4c4099806b0b72 0xb408685f90a6a 0x43c09e816b02a6 0x9c413c82e480d7))) (q (q (w 0xc20483dd07d6 0x18ec21980770042 0x1aa143c39d04f6 0xec34d860304e6) (w 0x53408683c3075e 0x10f403b8021050e 0x10241ce827b085a 0xf0c1d781310df2)) (q (w 0xec0a6869b021a 0x10b431d843d050e 0x102403b802104f6 0xf9c1e24021873a) (w 0x534325812680d7 0xed409a800302a6 0x842c8839d0812 0x214091800884f7)))) (q (q (q (w 0x1cdc215842d02ae 0x5ac0868287887a 0xe7420483b5026a 0xa3613d80210b22) (w 0xe741da810b050d 0xa1e204827b0042 0x109c17380050941 0xa1c086814705e2)) (q (w 0xed438a8591026a 0x9ec1ce84090042 0xb9624780088553 0x125c25f433d810a) (w 0x6c0098333030e 0xb8c2a080090dae 0xa5429f82a90636 0xf041388611054a))) (q (q (w 0xb6c19e842d0c76 0xa4413d813d021e 0x14d40b4828d0d32 0xa1c086814b028e) (w 0xe7420483b5026a 0x49a0c3c0210b22 0xed4172800503b6 0xa961a68468851b)) (q (w 0x52c14681870865 0x9ec143810d028e 0xe7420483b5026a 0x77a0c3c0210b22) (w 0x9ee08581210f1e 0xf04138862d0b8d 0x61c1f580210b22 0x1212143c39d0812))))) (q (q (q (q (w 0x76429c828d0072 0xb7c179853f050e 0x186c31d842b04f6 0x42c1e082710876) (w 0x841da85910802 0xf7414883eb07ae 0x1dc1ce8409030e 0xbc01c80d484f7)) (q (w 0x148c1f781230012 0xb7416f853f0cd2 0x7940f3842b0a72 0x18ec22181d303aa) (w 0x954035810d0c36 0x1dc2a4827b077a 0x842c883b5026a 0xf7c1ee829107d6))) (q (q (w 0x10241ce818707ae 0x10ac21d873480d7 0xfac0108591010a 0x1ac1ce8409030e) (w 0x1ac31d873480d7 0x842c8818707d6 0x11b2010c409073a 0x179a035c36f0496)) (q (w 0x91412e4077881a 0xb2430e41878346 0x15140c981af09fe 0x62a13dc5d904ba) (w 0x1f40f042878066 0xc82146c1f903ea 0xb2435d42a982ce 0x3dc07784ff0a46)))) (q (q (q (w 0xa1c0c742df81b2 0xaec32a8542850f 0x1d9416285a10306 0x432171c53509fe) (w 0xc860de82e5836e 0x1be219ec0210a8d 0xe9e3b5845305ee 0x4321dec3c70ed5)) (q (w 0x53c3a543ef822e 0x11c2221c215042e 0x8c412f446d881a 0x13fc07585408903) (w 0x12160da869e81d7 0x21c0e6843503d9 0x13c4062820908b6 0x21e11184730936))) (q (q (w 0xcba062c31906ad 0x11ce13581ed84de 0x1182247c3070cd5 0x101432f42fb85f6) (w 0x3ae075853a88c3 0xd6a250c405096d 0x103439c435b887e 0x100e20186c6887f)) (q (w 0x1c5a25ac4050e41 0x41c1de44b781c6 0x169620286308a0f 0x17e02f800300c1) (w 0x1aba030c4090cf5 0x5ac1fe45d98812 0x179e00b868887fb 0x17e62c8839d0c9d)))))) (q (q (q (q (q (w 0x144a308c24104b9 0xb1427e4513858a 0x7b60f682d489fb 0x182a16ac1e503ed) (w 0x13fa316c4c309e2 0x18de2a0863181f6 0xf5c1ea803b02ad 0xec0b281568c8f)) (q (w 0xee20abc5dd0d36 0xbfc04643b9899e 0x192e1cf83ac899f 0x114a327c1310519) (w 0x7a40fb465183d6 0x74c1cf465588a6 0x197e09081f48cb3 0x19ae1eb83eb0801))) (q (q (w 0x2fa33dc76f0769 0x1ec10a468380f6 0x12e625c82148d13 0x1a66116810b0bda) (w 0x11a234dc09303ed 0x46c35c46af87e6 0x1aee1bf84708d6b 0x1bb2363c1cf0219)) (q (w 0x6a412e46d78346 0x85c01c80be8df3 0xb8421540398e7a 0x18b631684c6817f) (w 0x98c117822d0d3d 0x38427f869f84be 0x386071853b01b2 0x137e30584df0c19)))) (q (q (q (w 0x86410b82390d8d 0x1c5e20483d88e2b 0x1c860da81bb0d8d 0x7da39ac1d90425) (w 0x760ec86b9003a 0x43239cc6c703ed 0xc3404d473d8ba2 0x103413e83b28edf)) (q (w 0x1e3e2d886ea8f1b 0xc6c3cac32b0135 0x7640e784488f2f 0x1e6608f81908893) (w 0xf723cdc16d050d 0x102c301479d8816 0x66c27f45978b2e 0x1e7e04a81f68c07))) (q (q (w 0x7dc0fc811b0d8d 0x1e8e08d867a8f43 0x7e4051830b0135 0x97412f86c70262) (w 0x46c08647a5842a 0x1e9e0fa822f045a 0x7e23d4c44b0a79 0xf0c38947ab812e)) (q (w 0x8bc116810d0f5b 0x1e9e3d3823303b2 0x1ebe11880e10a45 0x6f410d849f0839) (w 0x13c4117822d021a 0x1ebc160838b0986 0x8cc2a4854106aa 0x18a41dd82310a46))))) (q (q (q (q (w 0x8bc116810d037a 0x842a1449f880a 0xe223d8c5470f5f 0x182c27b85b101c2) (w 0x4b41aa80210a86 0x86c2a0849f0a8a 0x8cc2a482310a46 0x852070c7a70a6e)) (q (w 0x188c233412d846e 0x13de08981f8893f 0x105e232841708a5 0x9720e8c1d103e9) (w 0x111c0864417882e 0x9740db863f082e 0x904122810c882f 0x128231fc4170c47))) (q (q (w 0x105c1e3845308be 0x10e422944178c7e 0x1286149857c88bf 0x18fe1dd84050d7d) (w 0x97a3d3c0ad0a45 0x16e415d47b38482 0x10141d745b98306 0xdfc1708746875f)) (q (w 0x1ed60cc82568e8f 0x97a3dbc2b50801 0x14042b847b981b2 0xf8416945018a9e) (w 0x1a409b81c28a9f 0x764217413780da 0x10341e981588f77 0xf4e0da826082b3)))) (q (q (q (w 0xb6223dc47b066d 0x5c403642d98242 0x9c0a1406d82ee 0x6940d5810c804f) (w 0x5de161860c8287 0x9e0c080270309 0x4423dec4230519 0x360c08183001a)) (q (w 0x95c25385f302ed 0x414243800c8223 0x82c33383ce801b 0x114a0bbc49909f6) (w 0x1b8c13841838776 0x10de2748436879f 0xb9a207c3b7081d 0xb2a173c4330c76))) (q (q (w 0xd3c1c44487864a 0x8fe11f862a89d3 0x10fa31dc0f304c5 0xb2426f443f82b6) (w 0xe2c1ef82a48ccf 0x12a42f985b10826 0x10e423342a5894e 0x103e207845e8dc7)) (q (w 0x107a3dfc3c308bd 0xbdc31246358c6a 0x1f0e1f084108f83 0xfae20483eb0c1d) (w 0xf6a3e2c34f08b5 0x64c0c243db873a 0x1f2627084668f8f 0xec23e5c08503bd))))))) (q (q (q (q (q (q (w 0x11ea3bfc77f073e 0xe7433d47cd8526 0xb0c37884a88f9f 0x1f460d9841e8de3) (w 0x1f4e0b2817107b1 0x44611081990221 0x107c21083f50789 0xa061678280878b)) (q (w 0x1bc412b43c5878a 0x4fc10343f58332 0xa1c3c3874a840f 0x1bc6090875303ea) (w 0x1e223c3c34f098d 0xa3c1b74789850e 0x131a3eac45f0dc6 0xa4c2e647d7869a))) (q (q (w 0xe9e1d3841c8b9b 0x97c13181bb0e65 0x1f6e18083808fb3 0x1c52358c14f0d61) (w 0x16400447dd816a 0x8640b3824e8fbf 0xf1c210424f842a 0x1f863a985348843)) (q (w 0xe9a3f1c0a303ed 0x10a400a47e5878e 0x10d437e4427884e 0x1f9e1aa85228dfb) (w 0x1f8a13bc17504ed 0x112c29847e983b2 0x1fa63f485ae8a63 0x1f923f5c3bb0ab5)))) (q (q (q (w 0xb0c28747e5837a 0x59430a450f858a 0xf0c1d947ed8dda 0x1fa63f481be8fdf) (w 0x2323f8c0a30f41 0xa3c19747f385f2 0x6323fac45305ea 0x11223fbc145034a)) (q (w 0x4323fcc18305ee 0x103a3fdc23b046e 0xd7c362440f87be 0x1ffe3df810c8ffb) (w 0x17ea25cc4b90425 0x1ba400c19700a6 0xa6c1ec406f8332 0xc8c1c0429b88de))) (q (q (w 0x1bc01184c687b3 0x20160cc853a9007 0x66430ec2c30c39 0xf2e1e58548900f) (w 0x16ce26385b30b39 0xf64404c37f0a79 0xd341c543d98fd2 0x175608785d49017)) (q (w 0x1514406c00b01bd 0x14e2408c199101f 0xedc38243d987b2 0x1ec2382c5af08be) (w 0x8842fd844b027e 0x204e06c85490eca 0x204e409819709fd 0xd541fa86e90a89))))) (q (q (q (q (w 0x3b42f485230a92 0x204e06c846f1026 0x151406f824b0d5d 0x13fc40883630e0a) (w 0x204c06c83810202 0x40629a853d07b2 0x148c10f83f5101d 0xf64409810101da)) (q (w 0x150429e853501b2 0xf6608d828c8203 0x14ea1fac0a303f1 0x85a080c3230202) (w 0x1c1611d86af8292 0x4b608686c70259 0x432357c2390d5d 0x1d1420f480f83d2))) (q (q (w 0x4e438946978d2e 0x1b141b884668e8b 0x2a2409c4470492 0xdc436c48158116) (w 0x4d422f48178496 0x27c0fb81f903c2 0x464004804701a2 0x2a20f0c371021a)) (q (w 0x23c08681f90266 0x1b12054c1e10112 0x4c40a4133902e 0x24408c81f9021a) (w 0x2dc05980088027 0x2cc40980a88167 0x4e09986c50026 0x2a623783270789)))) (q (q (q (w 0x2a40f0c3bb074d 0x174c33180088153 0x2a623780a8874f 0x1e8e237839d0f45) (w 0x1cc0008483015d 0x1ce2e5857a8003 0x151a057c46f0e59 0x112c1d3848383b2)) (q (w 0x222e5c5ef0a7a 0x172c29c472d811e 0x1a042a245cb8b8e 0xcf2409c3b70776) (w 0xc8c2e54815889a 0x8e411a810c8b97 0x206e19185c69033 0x170240ec2490219))) (q (q (w 0x16942a2881f8332 0x206429187e701c6 0x112c2a386b90236 0x38e10d853d0a92) (w 0x38a295c5310a55 0x151a071c5350646 0x14f4086844b0f7e 0x14c404987a08a63)) (q (w 0x172c07182370476 0x11a2071c5391036 0x59c32345cb86c6 0x13fa40cc46f07ae) (w 0x65c40885450152 0x2a629a81930332 0x294362804300cd 0x19e21e81828087)))))) (q (q (q (q (q (w 0x114c19383a30cd9 0xd341ef8802814b 0x74c09985309023 0x2941b581f50a46) (w 0x29621c85c70a7e 0x4c37086a1081d 0x10e40c18545014a 0x4e2e3832d0406)) (q (w 0xb0416780eb0719 0x1b1422c83df08c2 0x1832052c183086a 0x15143058111070a) (w 0x132c27384f9014a 0x4c2a482210e12 0x151c0108543027e 0x14f422580a90b8e))) (q (q (w 0xc8c07181010a6a 0x109422940138a82 0x4e009853a814b 0x432054c1750839) (w 0x1c742a140e382ca 0x42c0f484b88203 0x114c19387110da6 0xdae120810c859f)) (q (w 0x1e0a1c2c4170025 0x1512207c10b0482 0x79421644598c06 0xeec1cb442d887a) (w 0x12162428262872f 0x13e609883090765 0x11bc28386ed0219 0x150c40985488a63)))) (q (q (q (w 0x1b4e0b887808c07 0x432410c22f04bd 0x208e12f82450f66 0x4c4412c45f0519) (w 0x98c3d988230272 0xefc050813a9047 0x1a32050c11b0d1a 0x914120810d0146)) (q (w 0x4ee40d80131046 0x209e084810b0389 0x1e0c0e284390c9d 0x1754146464f904e) (w 0x5c42348781069a 0x209c0c985350c9e 0xe14287813b04ba 0x208c06c80f70eca))) (q (q (w 0x4ee29a881b0026 0x1a8a1c2c80b08d1 0xeec20e45d581ee 0x141c0f2810d02ea) (w 0x98c12e846f0fc6 0x193e09d80131036 0x60a351c74109fd 0x6f40db810d03d6)) (q (w 0x60a3a0c0130c9e 0x97c3f1880b83d2 0x6dc0de810d0e82 0x193e009881b0c9e) (w 0x1514161860d0a91 0x14e409f870909ce 0x98c10d81930a86 0x206c29a80f704be))))) (q (q (q (q (w 0x1d06327813b0026 0x14e42a4859b0a89 0x208e3b2850f08b2 0x150a414c7670ac9) (w 0x4ec32787411046 0x73c25c413b8a6a 0x8cc3c881b70642 0x97411685308c9f)) (q (w 0x1b1c34c810c8a63 0x193c29881b7037a 0x14c609d80131036 0x1d2c05e87050f49) (w 0x17bc11983a70122 0x1512327c0930702 0x16c433b834d098e 0x614363849502e2))) (q (q (w 0x7dc0fc810f0262 0x36407b87650c9e 0x8cc3c8825f0326 0x4ec009881b0a6a) (w 0x3dc34f464f8a62 0x1a7e070825c8cef 0x4e409886b9059d 0x1a7c33b822f038a)) (q (w 0x206c09d85310c9e 0x24c29e42cf8026 0xe2c3f385488e0b 0x43c0c284950b62) (w 0x97c3f4870503f2 0x1a8c34f8193059e 0x193c33b850f0eca 0x14d409d862f0a62)))) (q (q (q (w 0x4ee2a080131036 0xb3e12f82410909 0x11bc1f486970bed 0x121640a853687d3) (w 0x14c623282a70c09 0x432302c0f70e5d 0x5b408643e987d2 0x16ba1f4c1e507d2)) (q (w 0x1a6c327c53d0042 0x4ec40d85d507d2 0x193c09d43e98026 0x1a6c0f2810c8bab) (w 0x175640d816d0baa 0xb7a33bc1e50fc5 0x15242a282bb0bbe 0x17dc14880f70a1e))) (q (q (w 0xfa42378677021a 0x175413180f70eca 0x4ec40d86230a6a 0x119216fc5410026) (w 0x14e21f4c3e5101e 0x15241c584fd0962 0x125424d85b10a7e 0x15043b281850926)) (q (w 0x6dc1f4449b8b02 0x1f4c298846887d3 0x126c1f481c502e2 0x1a6c0fc81cd021e) (w 0x14d423783810126 0x3dc06c862b0276 0xb7c12e819304be 0x193a16fc0131036))))))))) (q (q (q (q (q (q (q (q (w 0xb7e09d82df06fe 0x4340a580390fa5 0x11bc1c0869b039e 0x1adc1a087d28297) (w 0x9740a583a70d8e 0xb7c2f7862f0e76 0x4c40d813b08de 0x52c34783808297)) (q (w 0x1e8c14642df9036 0xdfc08d81190212 0x52c09d881b05be 0x6f4050826285bf) (w 0xa6c3db803c8143 0x28400480bd02aa 0xe043c981070466 0x28608c85ef0d1e))) (q (q (w 0x97c12e813107e9 0x181402f82df0142 0x4c09d881b0296 0x42c22087828027) (w 0x28611783d280bf 0x119a08cc73304bd 0x15c209dc4470fea 0x14520a5c52101d2)) (q (w 0xf0c412429b81d2 0x8cc12082df8236 0x4ec08643418c46 0x97c07e81bb036a) (w 0x4ee1c1834104ba 0x8542e9868303ed 0x97c07e872107d3 0x37429143f584ba)))) (q (q (q (w 0x70407e449b8a2a 0xe9a0e0c25f04ba 0x97439081f70d12 0x5ec009813a874f) (w 0xc543ad413b8706 0x434223846708ca 0x97407e81b50376 0x4ec1a0837f04be)) (q (w 0x4ee1c1817b0026 0x18021a0c0f307a5 0x205c1a083f3036e 0x11a21e9c24708de) (w 0x5c43f68465818e 0x91c12e825f021a 0x5c428783848963 0xe16123838307a6))) (q (q (w 0xb8a1e9c50f0719 0x132c2608497095e 0x4342588171070a 0x64c12f80f308de) (w 0xeca1c2c24704ba 0x7e423784b1861e 0xd8c30383788a43 0x4c409c85210702)) (q (w 0xe0c1908545070a 0x3cc27f825d0326 0x209a1b1c24704be 0x9740798363082e) (w 0x5ec09d824704be 0x14ec09d82470f72 0xd8e404853e8277 0xe341c4834f0a25))))) (q (q (q (q (w 0x7141f386c0870b 0xb8c2cf81710a86 0x5ec1c087650a72 0x64c198846f0706) (w 0x130425784cb092e 0x9cc1cb43e7870a 0x5c415e81c5030a 0x1d9427f82e3058a)) (q (w 0x125c0c9817b08de 0xe5e26584c1095e 0xb14285837f0a11 0x1442285c38d0a13) (w 0x434162844b00ce 0x142c1c6850f036e 0x36407983e7072e 0x131a1cbc25d04be))) (q (q (w 0xf9e2a485450fce 0xf7c2a181570a8d 0xb0c20987590896 0x5ec2a485450fce) (w 0x13142f983630326 0x14cc1c4415787ce 0x148c043810c8a23 0x14cc29c87a70a92)) (q (w 0x6d40ab85110986 0x3641cb81c101fa 0x5ec009825f04ba 0xf7c1bc40878706) (w 0x5ec27f854505c6 0x12bc0abc49708de 0x6f41e984cb0982 0x97406c81930376)))) (q (q (q (w 0x432043c08704be 0xe0405c81c18da2 0xe341c185090602 0x1f6c28542e3836e) (w 0xb8c0e287ed0172 0xe0c0bd801301fa 0x97412f8087074e 0xe1407983f485c7)) (q (w 0x5ec00982e30662 0xb8e12f80870706 0xe0405c87ed0381 0x4c07e83630602) (w 0x1d0c2f641c182f6 0x43c3d58008870b 0x1fb40c281d7016a 0xe1419081c50ba2))) (q (q (w 0x3f40e083310702 0x5ec00983a70eca 0x9740c9825f092e 0x21c17184cb0706) (w 0x4e435c87128383 0x42412e82e38262 0x21e3dc80870382 0x10041a486470541)) (q (w 0x9bc176800700f6 0xcbc1c0809b0fea 0xe8c0c183c10616 0x178c0fb866308a6) (w 0x11bc08581e503d6 0xf9c3f386348383 0x150a150c46f0a92 0x9dc2ee85450c16)))))) (q (q (q (q (q (w 0x15243f3844b0a8e 0xa8426184f106c6 0x5d40b682430436 0xf9a150c08702ce) (w 0x11bc1c582c1083e 0x17dc2a142ed8a66 0x82c19b813f0522 0x11f42de85390f4e)) (q (w 0x14cc17684cb0982 0x90c0b681750542 0x4c23781c1021a 0x21c10d838302f6) (w 0x126a0e0c0870e76 0x5ec00981c10e66 0x10820e0c0870706 0x6ec31d420b837a))) (q (q (w 0xf4c160820a8543 0x55a105c46f071a 0x130425787e508b2 0x41c237820b0996) (w 0x70415080870462 0x82e08482e282af 0x4240ab80e10499 0x21c1c181c1020e)) (q (w 0x39e0738514810f 0x126c150815789fe 0x5ec00981c1010e 0x178c14640878706) (w 0x4ec043853a8383 0x34c17e808c810f 0x19142a1413b819e 0x9440438664851b)))) (q (q (q (w 0x91e12387008543 0x10e4371849f06d5 0xbb621c87f505c7 0x6d40b885cb01f9) (w 0xf6217ec25f04ba 0xea421943638212 0xe84052436b83ea 0x7cc18683b0870b)) (q (w 0xdac1c280bf08a2 0x6ec07e40bf85c2 0x424126825f04ba 0x123c0fb436b820e) (w 0xd061218340870b 0xdae0dd863b06d5 0xe5e04a80970011 0x1a621d3c3a508e1))) (q (q (w 0x1f1c12e43a9839e 0x3f42658231092e 0x1d94287867f071a 0x1eb21e9c38302f6) (w 0x2fc24743d98212 0xe8417681f90856 0x10e422f83c3074a 0xbb612282fc817f)) (q (w 0xf4a17ec70f0f05 0x7e4390810f0262 0x18ec29143d383ee 0x18342d6819308b2) (w 0x21c146854507c2 0xb0c2a4853904a2 0xe3426285f30a8a 0xa3615085450586))))) (q (q (q (q (w 0xe0c12f836b0e65 0x126c07384ff013a 0xa3604e828d01b2 0x13fc150c0f30fb1) (w 0x13fa073c49b01ce 0xdae2a2845906f2 0xde608381bd0779 0x168205fc0bf08e1)) (q (w 0xef60bd84590eca 0xc7c12084470f91 0x2fc1b182ed021a 0xd443d383368483) (w 0x148c120853f0526 0x16f429e83bd048e 0x132c260844b092e 0x39c29c82c3071a))) (q (q (w 0x19142a184170a8a 0x27414680bf0a8e 0x2fe1c18251010e 0x1512120c7a70411) (w 0x1ec38c42478586 0x38410a821303ee 0x67a070c1d9003a 0x115c30584350436)) (q (w 0x131426185f309e2 0xa8429183550712 0x15141f0836b07c2 0x19142a185490cca) (w 0x126a0cfc251010e 0x2740cf80d90902 0x1e3c26b419f817e 0x7cc08d873c851b)))) (q (q (q (w 0x14f41e9830d0762 0xbf41cf844b08a2 0x94404386450752 0x97c06c85470f22) (w 0x67c07084170466 0x5ec1c1809d017e 0x178c1d38452813b 0xc3430c40bf887a)) (q (w 0xa861d8819f803e 0x972176c1710389 0x93217ec82703d6 0xb2430641b5836a) (w 0x151427f84e7049b 0x64c19081bb0e12 0x18ac131821b0e66 0x1454077813f047e))) (q (q (w 0x842a18549013a 0x1bf40c140ef8a72 0x151422c86668377 0x6ee1aa84ff0376) (w 0x97c13180bf0369 0x842a181bb01ee 0x152429c85230446 0x3de3d387cc817f)) (q (w 0x94404380ef017d 0x1ea205fc09d0a2a 0x2fc077c5470646 0x145205fc09d0a2a) (w 0x138417141b5813a 0xe8419383230cda 0x117c21c83c30782 0xc8c29e85af08e2))))))) (q (q (q (q (q (q (w 0x94404380bf036a 0x8cc3f8825e817f 0x145407080ee836b 0x2761c180bf013a) (w 0x2fe289835509f9 0x1b2070c3e10b59 0x1b61fd83f9055e 0x2a60db80a904c1)) (q (w 0x1c6a077c17b0a01 0x2d435741bb8812 0x94620485f8847f 0x1bc2130c07d0d11) (w 0x11bc3c442c9881a 0xdae20b87e485c7 0xf1216fc10905bd 0x28c02143a78372))) (q (q (w 0xef620286e88087 0x160a1e2c2c50575 0x16bc29e43d387c2 0x8b4105810c87cf) (w 0x4243a2420b82da 0xfe6163859a87eb 0x14d21fdc1750cd5 0x10862388401881a)) (q (w 0x150222cc2c90a69 0x90c2e444818d46 0x13f60d1825c893f 0x150a0cdc19b07f1) (w 0x56c0c543f98b42 0x14060d4826282b7 0x1e7a284c7a70a7d 0x624109450b83ae)))) (q (q (q (w 0x14ea288c6c703ea 0x20140c045138536 0x157c07485168a43 0xd3c35287c48a2f) (w 0x85c11d812c8a63 0x14cc0a4812c8a67 0x11ae1ef846a825b 0x854299c1d70011)) (q (w 0x124624882568ae3 0x10ba2cdc4790b39 0x3b406742dd85ba 0x167e350853a819f) (w 0x167c2d0c0b10011 0x17260ed86de8b5b 0xba22e5c2a7053d 0x15c410b803b000e))) (q (q (w 0x175604286428ae3 0x10ca2eec1e90e4d 0x16b2040c0810106 0xdca041c59f016a) (w 0x53c10c45ad8c36 0x1c05e82e88bbf 0xa5c05e834685d3 0x10460cc8410868f)) (q (w 0x141a0cdc0530335 0x18fc1dd83af0262 0x140c38f8550875f 0xa76153829c8bdf) (w 0x17de149813f0b71 0x182a0abc1570a81 0x16f438e45f98cf2 0x15bc074851e8c03))))) (q (q (q (q (w 0x16e602985b88c0b 0x16f414982050e39 0x17e4306420589f6 0x181e1be86648bf3) (w 0x16b207bc13f01ed 0x16b62ec839d0562 0x16b230cc2730571 0x9cc10e46238daa)) (q (w 0x17cc15c83c90d02 0x13bc27a84af09f6 0xa4c30583e10586 0x182c24e871c843b) (w 0x13d62fa8544893b 0xb421e9c3d30b09 0xf842e645f5855a 0x130427d85430b9b))) (q (q (w 0x14d42a282c3070e 0xdcc1a685f508da 0xc6c29f854105ea 0xa4c313462b8c46) (w 0x18d62a285430c5f 0x150c27a82050439 0x151416183870982 0xb4429f854108de)) (q (w 0x18ac1c7834d0a96 0x1524315838f0b5a 0xb463028582840b 0x13fa2cfc59f0a81) (w 0x1a741ba45ad8372 0x17662ec839d0562 0x15b42c287690d09 0x10bc181846c8c0b)))) (q (q (q (w 0x11f429a8209039a 0x1c7423d84bf027e 0x160c29784a1015a 0x1182104c4390636) (w 0xbd41ba82b1055a 0xb0c0a5447b8636 0xcd20a5c389070e 0x11f43d38241059a)) (q (w 0x90626085bd0996 0xc8c12084610295 0x8241ba82b1055a 0x10e417a875d0436) (w 0x52e1a682050636 0x105c20782450ce5 0x10e417a875d0296 0x11620a5c31b040a))) (q (q (w 0x11ec2bf82098332 0x12ac34881fd0aaa 0x17041c481930996 0x1d7410d834d0ad6) (w 0x374102843905ea 0x15f4191851b0a5a 0x1ffa06ec31b0296 0x37420b840f048a)) (q (w 0x10e418d82f50eba 0xc7c102836f040a 0x81418d85d881bb 0x81418f836f01ba) (w 0x145406d852281bb 0xa4c2a140db8a76 0x16ec3da414b8666 0xab618d8376840b)))))) (q (q (q (q (q (w 0xb360ea81450219 0x1c1a1b7c4050a0d 0x14400043758d62 0xaec199871d004a) (w 0xe2c26084af0b7a 0x150c27f8293058a 0x85c16682148003 0x14609186ac804b)) (q (w 0x11fa15dc5a309d5 0x1682166c125012e 0xcce39a86f3006e 0x181c17a85f506e5) (w 0x1ac42d08374870f 0x11ee161858886eb 0x137426382530c19 0xb0c26b84fb0b62))) (q (q (w 0xa430084dc84a7 0x12340ce81410c1a 0x189c1e6839b099a 0xb0c113822504a6) (w 0x1584149821d07c2 0x158c2b3855f0aca 0x182a014c40d02f6 0x160c2c2862f0b1e)) (q (w 0x1cfc30241418b0e 0x64c07580010ada 0x4340a28179034a 0x48c3c683b70786) (w 0x1fba091c0c306ea 0x48a0cec40d022e 0x43411c81450e6a 0xac415986f5033a)))) (q (q (q (w 0x11b436083030612 0xd34211831b0052 0xa6156838701ba 0x664161825309bd) (w 0x15942b085350c5e 0x48e2b185670abe 0x1cfc31784d10b39 0x161c2c1856d0b0a)) (q (w 0x1624330851e84a7 0xdd6394856f0ab2 0x132c26084ab09f6 0x4f406c82530712) (w 0x2405a82170276 0x2c4398439b8732 0x2d42d0447f8736 0xaf4149847a891b))) (q (q (w 0x13d440142bf857e 0xccc23f853488f7 0xc8c37a831b069a 0x94a23fc6c10566) (w 0x31c03480eb0002 0x1522034c0c3069a 0x130427d84a18c6a 0x4ec06c82530712)) (q (w 0xc44008853500d2 0x1413e82cd0bce 0x1b042a582b308fe 0xe6409186f50646) (w 0xe1c156831b0052 0xe22008c34d01ba 0x161a034c58305a2 0x144c1c4425387a6))))) (q (q (q (q (w 0x1a414983c904a6 0x12ec2de84d50982 0xc8c10a80ab066a 0x48c00882db0852) (w 0xe1c18d80290732 0xe6a008c34d01ba 0x85c00481d5005a 0xccc2468731042a)) (q (w 0x85c09e837480d3 0x16f427d81010156 0xe2426584c10956 0x1a416685410a26) (w 0x48c00880130a6a 0xab418d80290732 0x461a680dd070e 0x10d439486a70b15))) (q (q (w 0x13ec10c842f027a 0xafa034c3890982 0xf4188804f04e6 0x7742d1820f0132) (w 0x1304257821b00d2 0x1ed42c4403d8712 0xb6c39582930ade 0xe2426584ab007a)) (q (w 0xf610d83990a26 0x2662b987b50b19 0xc0c28980a500d1 0xa741918141007a) (w 0xf0c06680c90436 0x8d408686b50a6a 0xe6409180110472 0x3741c382ad0636)))) (q (q (q (w 0x201ec029069a 0x179c2a5813701d6 0x11bc27581410852 0xc13e811d0766) (w 0x32c08683c3007a 0x32411a80cd0472 0xe6409180110436 0xe1c06180dd069a)) (q (w 0x4601482ad0636 0xf8440183230a2d 0x157c2b285610a6a 0x182a01ec5630ace) (w 0x1da42dc4069840a 0x160c2c2850d0526 0x32624682ba814b 0x78c0b181f10019))) (q (q (w 0x6642d988030f6a 0xec430c856e8197 0xb0c290810f0196 0x12ac24b84af0a8a) (w 0x15041c484cb0982 0x36408681290786 0x85c09d813d0292 0x1cdc064848d000e)) (q (w 0x402064c3230a6a 0x150428983890b7e 0x180c1d840cb8156 0x166429040cd821e) (w 0x125c2f98545019a 0x15041c484cb098a 0x14d4065813b01b2 0xd34064800504fa)))))))) (q (q (q (q (q (q (q (w 0xc8c39b82b30636 0x1ed4305856e800b 0x12ac27880990a8a 0x144c1c484cb0986) (w 0x86c19185350a82 0x186c1b9803d000a 0xd3418d80290022 0x14fc1c382ad01ba)) (q (w 0x94063825e800b 0x292008c2310df2 0x85c09e85850a9a 0x97c11880c701e6) (w 0x3cc00040258462 0x97c061834d01b2 0x4429a8231004a 0x1429f831b0a72))) (q (q (w 0x188c1c382ad01ba 0x3a40fe85b28003 0x461b886c0800b 0x150a012c0dd0a71) (w 0x1efc3fd402984da 0x10e401282f50eba 0x16aa012c0010636 0x44012403d8606)) (q (w 0xdc39a40018002 0x10e421540258de6 0x26627b8738806f 0x1222052c0170f31) (w 0x14d2061c46f0f36 0x31e0278053031a 0x14e2064c3850861 0x32e29f854301ee)))) (q (q (q (w 0xe60a880390f39 0x104c066c1630771 0x8a422d40dd882a 0x4060a2817881ef) (w 0x95c3da819308b1 0x48e1cf83b4823b 0x402066c12f0199 0x1e0a080c2390092)) (q (w 0xa9412c4129888e 0x4de2038722825f 0x26a09dc0b90e29 0x6020a0c003000e) (w 0x1014314412b8256 0x606230817102c7 0x63609f86c907c5 0x232006c12b0019))) (q (q (w 0x34c17c81e7014e 0x85c10a802d01aa 0x11aa016c0b5000e 0x17cc12b806f0436) (w 0xe3426584c50956 0x1ed2095c2c30332 0xd4440f41f18452 0x85602c87f6840b)) (q (w 0x1ee0eb807b0431 0xd2a052c0a50135 0x93a05dc0bb00fe 0x15b210cc6f50d56) (w 0x1ac401c4087810e 0x4da01cc37b0efa 0x1d8a09bc1a70eaa 0xfba118c407034e))))) (q (q (q (q (w 0xd42cb84e3085a 0xe740dd80af0072 0xe60a8837b08de 0x5460f581e5085d) (w 0x1b5c37c851104b9 0x48429a41bb845a 0x93e36e81f883d7 0x9b620c83a30315)) (q (w 0xa762bb844f0ab1 0x51411781a30cf9 0xab6009832e854b 0x4a15dc73b04b9) (w 0xd4419b40f981f2 0x4a60858128857f 0x60a0d0c1a10499 0xf1c22f424d8e22))) (q (q (w 0x2b605682be859b 0x72a15fc39d015d 0x166143819100b2 0x48435c4191829e) (w 0xb460cf819c8397 0x98a17cc48908d9 0x1ba105c25f0416 0xbcc06a433388f2)) (q (w 0xcce19987b485e7 0x1c8402e80310c29 0x43437686d702ca 0x1dfa02ec017039e) (w 0xf641e181b50ede 0x75c0ec805d020e 0x110a02ec01703e6 0xb24126819102da)))) (q (q (q (w 0xb440188017081a 0x1740f981cf03b2 0xc2c3ca82ac802f 0xbb423280fc80bb) (w 0x105c3f687910cfe 0x25c1f341658476 0x98a04bc1d90a66 0x144c2a041918e42)) (q (w 0x3640ab8191036b 0xab60cc860c8323 0x183a19ac39508d1 0x8ec36c433781ea) (w 0x10143b0423b86d2 0xda60f981d9073e 0xf9438b82990b51 0xda604b836902aa))) (q (q (w 0xdd636086c50135 0x7640e783690499 0x16141298410849b 0x8a403442538ada) (w 0x94e340825280d3 0xbe2175c2f105d5 0xbc629a809703e6 0x25c0a7801700ed)) (q (w 0x844168812c802f 0x14d400b809705e2 0x53e19580da802f 0x34c10b82b507f9) (w 0x1acc1b680b508d2 0x97c1268097029e 0x11c1ba42d181b2 0xc05a836701a6)))))) (q (q (q (q (q (w 0xbc604983e6808f 0x1c4c1e0804701b6 0x73c0eb81d905a2 0x11e06c825f012e) (w 0x76402382f10321 0xdd41b8802c808f 0x11443bf402d8006 0x9bc1af875d0323)) (q (w 0xb440c8846685a3 0x6460018375033e 0xb462a2861d0a81 0x75c0ec802d0321) (w 0x196a016c09703e6 0x2f42b88191860e 0x38c38a41f38006 0x73c0ec87130272))) (q (q (w 0x5e217cc097016a 0xbe433881798292 0xac402e81f306ee 0xa3c17a82a70566) (w 0x25c00181d706ea 0x73c389801702f6 0x1fca0f9c1d9005a 0x75c06a80d3014e)) (q (w 0x73c3d640a7839e 0x3ba159c1d9005a 0x9740bc80ff00da 0xac2c082d10326) (w 0x24c10b8031017a 0x26a015c149076e 0xc389802b05e2 0x2d402280a68057)))) (q (q (q (w 0x7cc159810d0056 0x25c0e781d703b2 0xb40238017049a 0x191418583808057) (w 0xac0aa8217017a 0x75c3cb402b812e 0xac016c0970006 0xddc0c882e88057)) (q (w 0x1741e1812d0fba 0x1e5c17a828f054e 0xc17d845306ea 0x4c1bf809a8063) (w 0x1141a38374808b 0x201c29d40458006 0x167c023c5450a82 0x83c01880450b02))) (q (q (w 0x5c0bd802b0422 0xedc0eb8097049a 0x1760e781d90e26 0x1c4c02e86150ce1) (w 0x73c0158211041e 0x81429f405d83b2 0x15142a0853b0a46 0x86c02e82330b3e)) (q (w 0x8441078031008a 0x93400b817b0056 0x5e0ec81d7012e 0xc62a083cb008d) (w 0x5c11e87ad0e29 0xac1078211039e 0x150200bc02d03b2 0x1da42c2402b8796))))) (q (q (q (q (w 0xac23d402d8a1e 0x15142a0853b0a92 0x15dc0cc87c2808b 0x1d7a023c57b0af2) (w 0x17623781550bfe 0x5c04c81210185 0x25e00b81f880db 0x21a04cc0170f41)) (q (w 0x7c2053c56906fa 0x17842bd804708f2 0x11e2d783b70a56 0x11c1be837f0061) (w 0x14d41db85af014e 0x11e0a7859e8063 0x73c0ec87130062 0x29e1be83e68063))) (q (q (w 0x1bb407c872101fa 0xe8c02e80310416 0x8fc0e781d90e26 0x7e43fc806d0132) (w 0x4940044031802e 0x75c00b803103f2 0x1bb4390816480bb 0x17436b8013020e)) (q (w 0x44c086405d8132 0x984004406d8376 0x8b41d481550133 0x46c036810d0bda) (w 0x7d42e881f70cc6 0x1aec000405d80ba 0xce4336406d88de 0xb8a05ac61b0856)))) (q (q (q (w 0x30e08681a90226 0x68c23782a904b9 0x98c2e7825e81f3 0x28e051875281ff) (w 0x17cc10688290a09 0xe3426584c508fa 0x13406a850f0156 0x1fd41e0832f04de)) (q (w 0x7c09e85e5076e 0x17404d8141014a 0x7442e7854101f2 0x7a40e681b10326) (w 0x28c07e865f03ce 0xb240d780d90ea6 0x1d4c185812108de 0x3e4061401f81fe))) (q (q (w 0x2742a0401f803e 0x17600f804d8a6a 0x13c422e802109e9 0x26e1a985af094a) (w 0xf7c19282cb0835 0x117420283bb0a82 0x14ec114809b0b4a 0x26e1a984a509e2)) (q (w 0xeec0c187c10ed5 0x8408e8545080a 0x64c2d783010b8e 0x14ec114845504ae) (w 0x7400440218136 0x8e437980250162 0x26e01085230b5e 0x10141d3843b0305))))))) (q (q (q (q (q (q (w 0x28e2438180813b 0x26e227809b0a6d 0x76430f864305cd 0x2c60e585ae814b) (w 0x195a061c39d0b5d 0x46c08682d5091e 0x2c406184b90d72 0x16bc05285af03b2)) (q (w 0xcc404d81bf0602 0x46c1d186e68137 0x74c21e80c88163 0xc00d85fc8187) (w 0xe090840d0cf6 0xcba00dc09b0a71 0x58c17b85f10596 0x82a04dc4050306))) (q (q (w 0x97a064c25f0466 0x9dc08640f98bc6 0x25e04b81f481fb 0x3fe03d816704c1) (w 0x1fc07f81590c3d 0x1ee272800700f6 0x1fe1bd865f0025 0x165207fc0910e59)) (q (w 0x10243b9411386fe 0x2d603680b482ab 0x1420acc40506f1 0x9404c4051881a) (w 0x26600380ba804b 0x63205dc40504d9 0xa840fc415f82be 0xdaa0b2c3c30236)))) (q (q (q (w 0x10141d74179820e 0x6461a7821c831b 0x9940b1809d07fd 0x6be1bd846c8353) (w 0x1e020d8c0bd0bbd 0x1fec13884670562 0x6ee21c83c30782 0x4320e5c7fb08cd)) (q (w 0x7463d981cf85be 0x74c0cf840d0245 0xf9a091c1f903ea 0xe8c32481d78636) (w 0x5b4086865101f2 0x59207cc25f04c6 0x4e40fa8453084a 0x98c07c813107ea))) (q (q (w 0x66c1c9842081f3 0x3e42a4864f0a86 0x14d20f3c31b0a8a 0x79c29c41af835e) (w 0x79e07c83830c6e 0x3e20f8c3930c89 0x112439e41f38c62 0x46c22982f705fa)) (q (w 0x1512102c0970242 0x6142c984dd0ece 0x8141db81f3021e 0x25c09085350eca) (w 0x64c07c80fb03ce 0x79c04b811b0576 0x3ec176833481f3 0x32411981310242))))) (q (q (q (q (w 0x16ba064c0f9012e 0x96c176853d0f02 0x3e418d82df01f6 0xb3c33f40fb8192) (w 0x3e406482df01f6 0x4340f8812281f7 0x3ec0c3812103a2 0x32607c80c905be)) (q (w 0x18443c88245039d 0x32607c80c904ba 0x7c236404d809a 0x3e616180e0803f) (w 0x7e064801f0099 0x7a026c27703c1 0xdbc07e40c98c82 0x7c20b83bb0ca2))) (q (q (w 0x32602e80c904ba 0x17600f805d0c81 0x1014033819f0c95 0x6f408681f70776) (w 0x202c07dc01f036e 0x6dc0de810d00ba 0x3ea02ec0c9003e 0x7c02e83bb0806)) (q (w 0x6dc0de810d1016 0x1014026405d803e 0x7c20b805d04ba 0x14d43e884fe803f) (w 0x32c16082c507be 0xa4c11184ad0cd2 0x152429185390f4e 0x160429f85410a86)))) (q (q (q (w 0x194c1f980de809b 0x1762a084c70a8a 0x151426483b708bd 0x1b8c1ef817501be) (w 0x17426285f30ca6 0x14fc2a0852306a2 0xc0c3dd853880bb 0x13a429884350482)) (q (w 0x14fc1be854106a2 0x7c29d822906fe 0x1b402e85490a46 0xdfc1be85410936) (w 0x14ec190841c8193 0x115c07b83df09ea 0xb6c29c86f50d7a 0xa4c409814b015a))) (q (q (w 0x150c2de85f309e2 0x121426084c50986 0x1742a480c909d2 0x1504291849b06a2) (w 0xdf41bf846f0a7e 0x1144215405d80da 0xc2423783ad0606 0x15242da853a815b)) (q (w 0x172064c53f0a72 0x51c15f40cb8486 0xad415583d481ef 0x17fc06040fb88de) (w 0x3f609881f88183 0xa8a091c46f026d 0x4c0ab4137806a 0x4c04984f6828f)))))) (q (q (q (q (q (w 0x34c2cf414b86fa 0x40c06b418581b2 0x1b6c1c5408d811a 0x14fc0c3c2930056) (w 0x1504287854301d6 0x8c41ce810d034a 0xdfc2378763054a 0x10940e5810d06fa)) (q (w 0x85c055806d015a 0x6de1ce80ac833f 0x143c29f81870f5d 0x1720c3c1570a82) (w 0xdf40c380450682 0x28428941bd86fe 0xdf40c381bd01b2 0x60c1be854106fe))) (q (q (w 0x67c0098535036e 0x4341be82170156 0x1b405684250396 0x1ca437784c68307) (w 0x14fc3d7802b0a8a 0x55a0c3c37d06fe 0x61c06c85130142 0x4c132854106fa)) (q (w 0x4f40a2816b01c6 0x4341cc837d0306 0x1b405684250396 0xb5c15b83168143) (w 0x4dc00c8009042a 0x17400984e30316 0x1d2410781dd08de 0x72c1bf817502e6)))) (q (q (q (w 0x8bc11c806d084a 0x2b41be810d0142 0x72c0ba874904ca 0x8bc11c806d084a) (w 0xe74056810d0142 0xc8c02e4019815a 0x1dd407186248143 0xeec0c0809d0426)) (q (w 0x151209bc46f04ee 0x132c08784970a42 0xb04228838d0766 0x1b0418182b7085e) (w 0x5140b581690a6a 0xa8c109827d027a 0x28411f8239091a 0x1db41be846f026e))) (q (q (w 0x1b4086801906fe 0x43400c85d1036e 0x4c02d87f6826f 0x2084041851301d6) (w 0x4dc3b6846f01b2 0x1504086801906fa 0x32c27e401986fa 0x31a02dc323021a)) (q (w 0x13ec1e28729027a 0xb141c584c1095e 0x1ebc01584ff0526 0x4fc39440838a7e) (w 0x16c42748548818f 0x150c2a080c709ae 0xe741cc853f0a72 0xdf41bf805b0a6a))))) (q (q (w 0x51a02dc019015a 0x32e06c8341093e 0xdf406580190979 0x16e086805b01b2) (w 0x1b402d82450dc5 0x5d4329405b821a 0x91c06440cb8dc6 0x69c0d280eb0a82)) (w 0x20c2a040c98326 0x20c064810c8107 0x3260ab839908de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,133605495619799),(1,8338892193903838355629),(2,34155733486830477375823897),(5,16980517037),(6,747733012913781768037498978346),(7,515043509127709532471063355532),(8,139103053734045),(9,123160269013145),(10,1099011915513610422),(11,102816619585687),(12,8966122040749796524200),(13,7084112724291507142688),(14,133603213631623),(15,1581239),(16,7084112724291506929693),(17,3023201),(18,8965964399369407094918),(19,747805852612901954708832616486),(20,15705260107),(21,138553499271261),(22,131956428898385),(24,9298163418683137220747),(27,139104530219218),(28,8966176089445299085487),(30,1139544311354548402),(33,6493943047711609700491),(34,623994323983093688971894841376),(35,12886179873),(38,5111763979158876852350316449071118),(40,96768768483463),(44,4868367622369997219398796692471947),(45,8966122040750199177384),(46,1094497319427211416),(47,9335147007963584495797),(48,9298253519816232632522),(49,1491059),(51,16309428405),(52,309519165923766780675810918429),(53,9335151509361906786461),(54,133605629862103),(55,13577312604388260847663),(57,138552827887740),(58,8117414157133615882380),(59,100617059385486),(61,1094506113641406611),(63,1004423125709242521),(64,133605830647955),(65,5111768930918665031945251527082016),(67,8265145753304180457519),(70,304929558831391210225083275758221393002636),(75,12550856870),(76,8634076146022420242579),(77,132505513885848),(78,133606837428369),(80,133605629812892),(81,16175079597),(82,8966135553199758074039),(83,16242188511),(84,8892402627795620307104),(86,133605831205079),(87,8670987650769452613770),(88,1094499516303114407),(89,120407060603014),(90,1099011914909606109),(93,8892380107049778143402),(95,9297861653862831333457),(96,71939757254718454420955282),(97,1094498968896200885),(98,123709890978007),(99,13355924648408021164079),(100,23021360637516954504030976680990305863102163517584),(101,139104530170029),(102,4021863125616068862004),(103,56825306493165181198278796),(109,105563586494497),(110,911158024020247340105234513960),(111,16980517036),(112,309519165923789306921090285597),(113,98967926169768),(115,106113073422369),(117,123158188392481),(119,1080969473349263407),(122,1013431975707648145),(123,73450914515725941269176458),(124,37783101309056310470508573),(125,1058470172212961421),(126,100617193595030),(127,100615582834826),(128,71333523232276441975726225),(130,213308745809960),(136,309519165923789298674753200160),(137,1094495670428688586),(138,8781442908838773792903),(140,106114147680413),(142,11806740428032691372064),(145,8892375601248845799566),(147,8781668101465398689926),(148,1139542662825083061),(149,626471412470475263999385919520),(150,9334894775043940892811),(151,5131915129334377353029298560565280),(153,139099832033433),(157,8080516178031825715357),(160,117657945956491),(161,98967926202513),(165,1004420926685913241),(167,123707944304673),(168,133604757184693),(170,133606435258534),(171,123155504037921),(172,1135039612953567401),(173,71939720181063231424790694),(175,60486364449180741304786930597185806368),(177,16174940336),(178,15168102569),(187,8377184878184582828580199610146858),(188,132507124637865),(192,16174940333),(194,67707963330606158870315041),(198,9298244509317838848174),(200,71935698462054451558178876),(205,4612194984013112664081),(206,13288988841),(208,111225787599529899735916561),(212,9298253520365921108113),(215,15101288494),(216,986391134678147211),(218,123158188458017),(219,133606435184855),(221,1139544312025612475),(223,1491031),(224,1089975026156232870),(227,1080969475564880016),(228,37783101309053563839332412),(235,1982689),(240,1135039613221863596),(245,12282290222),(246,8265105230254524530832),(253,824256600088977543),(255,11806208973589042167833),(259,11585037196439035723823),(260,824255496415879217),(268,601705659992725826765627555994),(285,1139534414541709485),(291,16106922065),(295,117661100335270),(296,1094503917638303944),(297,500937519657846371589800362933575998046255),(298,1085496717980573866),(306,16175169712),(317,58337607560364688375775264),(320,132505379938449),(322,1139544860908757149),(323,1071953480082833547),(326,199568944537632),(333,83569393803297),(334,128657223237738),(342,111225787599529898595065903),(348,1504261105521393734),(356,12282364079),(358,139104530342057),(361,13355929156955920621615),(364,1067475719515660461),(366,1099011914171326642),(367,139100704661673),(370,1085473625149415592),(371,8966135553199758000274),(373,1103514964244193426),(375,995415378779332754),(377,66498779342142890883367052),(393,15101255884),(409,34156139337718097458356256),(411,123709957578897),(414,1925234),(417,139104530161879),(421,8634076146023963771018),(427,123709890977992),(428,7121280982050149761170),(429,1139544312226996437),(430,121510733349021),(433,133053390708905),(434,139103322218696),(435,123709890822301),(439,1135039612953428137),(459,118209782145162),(467,1085498366308491409),(476,472917546782523432),(478,72842392754699580916326432),(485,138553095626845),(487,133606435094732),(493,139104530292918),(499,1982678),(500,8043627195683929735324),(501,129207784710314),(503,98967791960231),(504,1139544862318362829),(508,11142887365099632590862),(509,623994324130726197704858771626),(512,1957934),(519,9335151511563211907253),(523,16980517057),(528,1818670),(531,1094503916228755635),(534,133605830926517),(539,1837532977048485940),(543,589330187723269991831885389990),(546,9335133493865228107976),(556,12282363950),(559,16980533480),(566,1818799),(569,123159665287320),(570,513464784553852934),(571,224853617901608),(574,3547451),(576,123155772473377),(577,102816619585650),(578,1925302),(581,3186987),(584,19647258394225192691089440),(587,3547439),(588,3383611),(589,85772108308513),(590,37783101309053563839152154),(592,13356577748428912345179),(597,3547457),(599,3383631),(600,8781695136809272787095),(601,3514703),(602,8892380107049778143374),(603,563003284097728541),(611,1585329197751697440),(615,1103480874954039442),(617,3416427),(624,139103053766856),(625,1071960626908471438),(626,133603213631638),(628,1585335794821455904),(629,8633918497494601515146),(630,1053958323832209555),(632,3416445),(633,34156139261156903793066016),(634,131957099831405),(635,100617059377302),(636,8781695136809272877225),(637,3383659),(640,106114617516192),(644,119857236893723),(645,118210050842771),(656,11142698173774585741350),(660,7084252354570109820987),(677,1810641),(679,109412398870107956040917039),(683,67706561022228202560864288),(698,1504264404458881038),(712,133606435258566),(713,3383599),(717,13614206068893428342816),(718,11806425149669892284448),(719,123158188490785),(723,19647258443765338347929626),(726,132503030833168),(728,3514721),(730,309514329630138468605683433504),(731,132504104542368),(737,117660630564928),(738,1753143),(739,1753270),(740,1094498968963309715),(741,121510666264714),(742,109412398870107955571154991),(745,103366643826827),(746,14161469587),(747,123157516910679),(749,139104530219186),(750,139102986346675),(753,103916131229862),(754,127556637876399),(756,1134992872366907451),(757,66196252509633430609363084),(759,30908242657111673064529238687224348704),(761,3481969),(763,32342123342433154566053902),(764,7708226831593123118503808989888592),(765,19647258394225192691040270),(767,1071985919098314891),(772,8043744303020015943879),(774,13577366650333239574576),(775,1843404),(777,1094477526070542490),(779,1999017),(782,4169432588352093552672),(784,8302034753246612430993),(787,13356005721448725102666),(790,37783101309056312685330464),(791,13356005721448725102683),(793,309517654397557380915957006361),(795,106113677393936),(796,837765199746654355),(798,4169450606599229636688),(802,1925342),(804,133605830877365),(806,14161641672),(808,15570804917),(809,139104530301148),(810,127555631227030),(811,133604757135541),(812,1053967119656853683),(814,8781713157805590659276),(815,12282380463),(816,96718234826095207838384153),(818,1974494),(820,4612172457219889520669),(822,9003105606939157643476),(823,12282175623),(826,134155653800114),(829,1071980970490773638),(835,544757697290793403921059741836),(837,3579082717203525926941),(838,12282306710),(841,14020088509751939129436),(842,130857052070089),(845,118209782366361),(852,130857051955366),(863,8781695138456325701800),(864,1761484),(865,130857454813398),(866,1671321),(867,842273747646120104),(869,16980443317),(870,16309379285),(871,968376736504135827),(873,1139544309005426861),(880,1139544312226996424),(881,139104530170044),(882,16309354677),(885,193521630584864),(891,819738705199775883),(893,71939757254709658328088714),(895,8191340768109532520602),(897,4169432588351288246304),(901,139102986404021),(902,72846562326917117336223944),(905,138554707345588),(911,309519165923712737481087778833),(914,119861130453138),(931,1094495120403939478),(934,8966135548799832473746),(935,1094498968963571890),(936,73450582456316567458594962),(937,12282355862),(939,11806208973588706598929),(940,309519165923789313519569469472),(946,9664061455),(952,1094505567106941094),(954,123159598211216),(955,8892402627797768110256),(956,16174882992),(957,1504261105521393678),(960,139104530301116),(961,9335151511563211866284),(962,1013432525933666450),(963,12987070839973862924320),(965,130304208887976),(968,139101174456496),(980,1753203),(983,1990762),(984,933994),(986,11806425149670160719904),(990,837770148085809267),(991,16980533417),(997,950361788171845811),(999,8966189605741135184006),(1002,139104529907869),(1003,1585388572453380128),(1004,106113610784913),(1007,788210208870621318),(1008,12282150958),(1013,128105319366710),(1018,1099001469213524120),(1022,139103053766809),(1024,2398346971401226027025),(1025,34156139337732941200875552),(1030,2072817),(1031,134702188298408),(1032,71637008782007446792429600),(1036,71335294344913888814252206),(1038,1139514621117661341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568847,get4 s2568847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x20e0ab83990105 0x77c04682ff05b9 0x71c026807501ae 0xe74041816f02da) (w 0x11bc06485350eca 0x2b4086806d06fe 0x16c19181030032 0x7f4319408386fa)) (q (w 0xac29c853b0a2a 0x2362a085370a92 0x16c00c837d07be 0x1d2064c37f0646) (w 0xa1c0b3800900ca 0x1241d180bb096a 0x144026841d083e 0x13d4046404d834a))) (q (q (w 0x32402680658a92 0x64036837d08de 0x4341ce832300b6 0x1361bf80ad0106) (w 0x63c1d1812300c9 0xdf4237804d009e 0xe7400c832300b6 0xdfc041810d034a)) (q (w 0x2742a2404d815a 0xac29d8515000a 0x13429a85410a6e 0xc8c086837f0106) (w 0x1b4065837d00b6 0x31c3d74005821a 0x32a026c53f0a72 0xef42a2404f80da)))) (q (q (q (w 0x14ec3d782210322 0x15042a4802b0a72 0xe9a03ac1b50a7e 0xdf403a4083862a) (w 0x13e027846f06fe 0x24c1be87530025 0x6402d8005009e 0x11bc08a4005821a)) (q (w 0x1a3400240198356 0x86c1998544809f 0x114231846707be 0x14d42128541010e) (w 0xefc09c828703ea 0x13c18783970766 0x11bc0a5811b036a 0x14036837d06fe))) (q (q (w 0x132027c0ad036e 0x145433084a309f6 0x6d429b83990a8a 0xdfc056804f06fa) (w 0xc240ce404d8a76 0x14026853500b7 0x13402d8012809b 0x12026c00506fa)) (q (w 0x8f4097405b80b6 0x17428a804503fa 0x14ec16181990a6e 0xdfc1be81b50a82) (w 0x14d402681b70a8a 0xdf4027805b0026 0x11bc27c836e808b 0xb34022404d877e))))) (q (q (q (q (w 0x6dc022804d000a 0x5e40024045800a 0x10fa026c04508de 0x13e083846f07de) (w 0x17e2002c7bf0009 0x1374277838b01b2 0x18bc26b84fb0b62 0x91c2a285490056)) (q (w 0xdfc29f85410f5e 0x1402680450732 0xf2002c37d015a 0xf6002806d0bba) (w 0x1502022c303085d 0xf42a4404d86fa 0x3cc1dd81c4807b 0x424015805d04f6))) (q (q (w 0x1b941db84550216 0x54412f80d904ba 0xdf4026803d0606 0xf6191800506fe) (w 0x17a429382290acd 0x176220828480b7 0x114c1dd848500c9 0xdfc0f481d50646)) (q (w 0x28402e803d06fa 0x10f4022806d000a 0xc0c32b403d800a 0xf72002c005007a) (w 0x1c3201ec3d50f16 0x52022c2f50a96 0x10ba032c43d0c92 0x43422085dd0c9a)))) (q (q (q (w 0x1660a9805880db 0x203ac0f50625 0x76410c4087818a 0x127429c82db0156) (w 0xf8411486690392 0x14fc2a485230526 0xd341ab836506ce 0x1ebc194801f0a76)) (q (w 0x21e2a280870b8e 0x21c1dd84050089 0x2c42f1404583ae 0x32c16f810d085a) (w 0xe3c1f385c70dc6 0x6ec22f408786fa 0x21e19280a7010e 0x104a046c23b0c1d))) (q (q (w 0x1433240938332 0x9941578162813b 0x29e0ac82e48143 0xf3a056c4090ee1) (w 0x66438140b18d9a 0x3161fd83d68177 0x151c227809d0a79 0x14c3bd409d889a)) (q (w 0x142364053858e 0x32605086c0818f 0x14f422680c70a8d 0x74c17340c7889e) (w 0x4561bd80128207 0x14ea091c6210c1d 0x10243e7412f803e 0x2b60568546826f)))))) (q (q (q (q (q (w 0x1b020a2c29b0a39 0x1d3c2a3414786c2 0x8cc36987908297 0xf6c3c1416787ce) (w 0x59c119801f0872 0xe7a0b3c3e7082e 0x7c1dd818d0dca 0x5ce219854682d3)) (q (w 0x151c2ed83a108bd 0x5e6220840e82eb 0x15220c1c12f0b85 0x148c29e853f0042) (w 0x21c1bd8005008e 0x5160a285188043 0x3a60a280e90305 0x3a41c1801301cd))) (q (q (w 0x3a61c180050026 0x14f4227801f0a6d 0x60e00285c6828b 0xb240e9814301d5) (w 0x140a281830cbe 0x1a1a074c0e90706 0x14520a1c16f02da 0x192072c4ff01ca)) (q (w 0xc6c2a04065873a 0xb842a3416f8b8e 0x61e0e985468307 0x151a0c5c43d0a8d) (w 0x10ac2a3418d8882 0x6461ce8546831f 0x151a0cec423073d 0x10e42a3419f8852)))) (q (q (q (w 0x6ee0ed8546836f 0x151a0dec6530a8d 0x16442a341c58cae 0x7261ad8546838f) (w 0x151a0e5c3430a8d 0x1b342a341cf8cda 0x74e3a8854683a3 0x151a00ac0150a8d)) (q (w 0x176c2a3406180c2 0x75e128854683ab 0x151a00ec01d0a8d 0x117c2a341d98f02) (w 0x7763a6854683b7 0x151a0efc6e10a8d 0x1b8c2a341e78e8e 0x7c63ea854683d3))) (q (q (w 0x151a0f9c6490a8d 0x17c2a3420585ce 0x70621181c080bf 0x151a105c42306c5) (w 0x2042a3420f8b92 0x600085468103 0x151a089c1130a8d 0x184c2a34211884e)) (q (w 0xde01b8546842b 0x151a01cc0390a8d 0x1b942a3415582aa 0x5460a88546842f) (w 0x151a033c0670a8d 0x2d42a341a98352 0x8662118712816b 0x151a10ec4e50a8d))))) (q (q (q (q (w 0x1ec2a34025804a 0x88e21182ea80f7 0x151a061c0c30a8d 0x3dc2a340cb8196) (w 0x17602e854681ef 0x151a002c0050a8d 0x40c2a3406d80da 0x2c605885468207)) (q (w 0x151a052c0a50a8d 0x5e42a34137826e 0x86010854682f3 0x151a074c0e90a8d) (w 0x3b42f5406580ca 0x8be0c1834a845b 0x54e0a9819d0cf5 0x1aa118c5570fd5))) (q (q (w 0xc6c3d4406b87ee 0x2d60c880b48477 0x5ca11fc49b0a81 0x1f40f3407980f2) (w 0x1f60e9814b0102 0x220a5c4c10dd5 0x284138415382a6 0x2863bc81630eea)) (q (w 0x82a04dc1b90135 0x5ce0e18131012e 0x6e602d85290ae5 0x16e0dc805b0abd) (w 0x4020dcc33b05dd 0x31c29b4101834a 0x5a405340c7803e 0xfc436040a784ca)))) (q (q (q (w 0x520b4c001036e 0x4940e3819108a2 0x21c3224015815a 0x64423681268387) (w 0x140e9c0150812 0x77410882048417 0x19408641dd8322 0xe40ee800701ee)) (q (w 0x1024093820b03a6 0x2b40e381350322 0x1e406a4039802a 0x3ec40c81bb0102) (w 0xa7c2e583d10012 0x1405286fb015e 0x1e140dc82f280f3 0x35407884ce8103))) (q (q (w 0xf041b340af81a6 0x314040818f015e 0x434017803b04aa 0x1c2ff8103007a) (w 0x14043802100f2 0x71c09a81910812 0xe4090801f002a 0xfaa003c645015a)) (q (w 0xc1430440158322 0xc6c22881d68043 0x1c0c88021031e 0x102432e826b0043) (w 0x9bc32e402f8322 0xbe0c88409005e 0x18e2010c1d10041 0x203c35f8205014a))))))) (q (q (q (q (q (q (w 0x1ddc0e781310312 0x1aa4144827900c2 0x1c0c8840904d6 0xbc0b583d10386) (w 0x1e01081d1002a 0x1d200ac281083d 0x141c0402186fa 0xe61e18154805f)) (q (w 0x14ea01dc1910d85 0x93c1d9406181ca 0x1d61e1846f0236 0x1502002c0050b8e) (w 0xb41c6407986f6 0xe32040c37b0902 0xfc436240a5817e 0xd34052844b036e))) (q (q (w 0x1e4040837b0902 0x12041c4837f0a7a 0x1d5a03cc07906f6 0x171c09782c90326) (w 0x14e41bd801306fe 0x1e426584ff0956 0xdfc11740798a46 0x1ee03d84708103)) (q (w 0x7da052c65f0a69 0x114a056c08f0376 0x7c1ac40af8742 0x13e084804e817f) (w 0x16206ac10b0285 0xc3432a40598816 0x3c638f850281cb 0xa7403985ef0ab5)))) (q (q (q (w 0x1ce29e844f0b86 0x154c2a880f10ab9 0x61a078c55b0ab2 0x1fc04780e302a6) (w 0x1d433787530592 0xdfc23780770242 0x60c1a24077822a 0x7142ea872481c7)) (q (w 0x3ee05b86fe81ef 0x120c00e802503ed 0x45613786c48207 0x49e1a684690055) (w 0x4d616285ad048d 0xc3c07284f70219 0x18c00f81730bca 0xbc2a2861d076e))) (q (q (w 0x64c1be854106fe 0x864185865481cb 0xdf401780df0776 0xbc072806306fe) (w 0x86206fc37d06fe 0x39608583bb0016 0xaf415c817f004d 0x374133828302be)) (q (w 0x11dc08284db0916 0x3400985150402 0x104c12b81e302f6 0x151430e830b0fc2) (w 0xdfc29f802f01ca 0x132c24b84ab02ba 0x13142f984c1095e 0x7bc1be85410716))))) (q (q (q (q (w 0x4ba013c01f0a76 0x12ac031802704b2 0x37c09a838b0996 0xdf42a0837f005e) (w 0x5c409340dd8326 0x4c40e040df82da 0x39611e8249021a 0x3f409881390961)) (q (w 0x394385846f021a 0x14fc1a8852301be 0xac1a6802f0a82 0x18c1be837f01ba) (w 0x3761be837f005e 0x42403186c707d1 0x1a2c10d821f0a72 0x150429f852306a2))) (q (q (w 0x37e1bf837d005e 0x37c12480110e15 0x18c185868c8023 0xdf40178011021a) (w 0x92c291401186fe 0x131c1ef8351024e 0x12a42f985b10826 0x37e2a0853f094e)) (q (w 0xfdc0ce86950889 0x9c093834d07da 0x37c12b82590436 0x2c2a2824700c6) (w 0xdfc017846f0022 0x18a005c37d0a82 0x2c008c53b003e 0x2e1be837f005e)))) (q (q (q (w 0x18a008c011005d 0x15140cc85350592 0x3740058011005e 0x2e406837f06fa) (w 0x782008c0dd0591 0x14d40cb84ff0106 0x2c06e846f0022 0x1512008c01f0a76)) (q (w 0x7c29d80110412 0xdfc017806301ba 0xc42e9401186fa 0x95c09280090436) (w 0x14e4255850b012e 0x14fc1c585b50996 0x2c1e585490022 0xbc031812f0a82))) (q (q (w 0x91a005c37d06fe 0x37400582c102c6 0x1baa005c37d0a82 0x68c07540118996) (w 0x39c0da4027834a 0xc8c026800b06fa 0x39c01085408017 0xc4c0228620805f)) (q (w 0x8fa018c00b0632 0x55a017c02f0636 0xbe191802f0636 0x17da022c2970dfd) (w 0xc8c0da404d858e 0x37618e80608107 0x374010802f008d 0x2c1884021805e)))))) (q (q (q (q (q (w 0xbc010808281bb 0xbe00583808043 0x1ea2041c0bd0259 0xa3c03640df8016) (w 0x71436584730672 0x1b61bd800b021a 0x32a072c00b00e9 0x6dc072806d0fea)) (q (w 0x19d2036c37b0016 0x4340c581f3030e 0x2c614a80b081cb 0x60404d828b03d9) (w 0x2c07b409b8016 0x11bc1e1803a81cf 0x2c401e403b8016 0x11bc01d81910163))) (q (q (w 0x2c07385c68077 0xe64001853481cf 0x128c27d84a10b9a 0x6c1018221023a) (w 0x152429d853d0b8e 0x39c08680a30a8a 0x1ec429f8381010e 0x37c002800b067a)) (q (w 0x2ee1db80ba810f 0x40204dc37b0135 0x14d4291853905b2 0xab4114822109fe) (w 0x12ac2f9811d0342 0x15141c684cb098a 0x1b42a4809b048e 0xdec2a0807501ca)))) (q (q (q (w 0x14ec2e3800b0f62 0x1b606f800b010e 0x2c29e80e5037d 0x3540074087800a) (w 0xe3c0248329064a 0x36c0308391010e 0x1403680d9036a 0x2c2e3400581be)) (q (w 0x7d2002c005003e 0x3e06f8121030e 0x17a033c0df00cd 0x174124818d016a) (w 0x4cc002405d81be 0x13e0d6804e80bf 0x52036c02d00e5 0x8c200ac46f0366))) (q (q (w 0x1522039c3b7089e 0x1cc1ef81df09ea 0x62c033832d08a6 0x14f4009800f00ca) (w 0x37c02380050016 0x72400a4073805e 0x1400980df07e6 0x69406f81a9005e)) (q (w 0x32a00ac0050026 0x21e06f80050ffa 0x14942ac80f90ab5 0x21c2a4844f0aa2) (w 0x69401d82c9002a 0x14f40098073021a 0x11c00280790016 0x56a00ac02f01be))))) (q (q (q (q (w 0x45c0d58019026e 0x37c005846f020e 0x175a00cc0050026 0x2c29e8013001e) (w 0x1403c8019002a 0xb242eb4073805e 0x54039810d034a 0x1400980790032)) (q (w 0x56005853d005e 0x8b406b833f02a1 0x3a403680ed0096 0xcb4362805d06ba) (w 0xbc005806500ce 0x4c00780150116 0x3c2eb80df000a 0x2c29e80050026))) (q (q (w 0x2cc01a8348801f 0xd740dd8009033e 0xcb4001807700fe 0x4c06f800b0cde) (w 0x282001c02f000a 0x1b40028013034e 0x17c01d80e90016 0x43400a80df0006)) (q (w 0x1b1201ac02f001e 0x1f7a01dc00506c2 0x34c06884e30112 0x4c23780b30076) (w 0xbc024800501da 0x4c01a81a500a2 0x3c0868015000a 0x3c08680030bae)))) (q (q (q (w 0xe00a800b0a7a 0x76c016844f01e1 0xe403a83c3009e 0xc08b801901d6) (w 0x14f4002801301be 0x23c10e40038016 0x120c0d881fb0012 0xbc002801301be)) (q (w 0xe001800b0b8e 0xc00280c70025 0xc19580048007 0x11b2002c6650007) (w 0x1912005c5350006 0xc238400f8006 0x5940f980b08027 0x11200ac4090322))) (q (q (w 0xd5a00cc003016e 0xb600181230652 0x14dc017c0210b89 0xf7c05384f4806b) (w 0x21405f40398a92 0x97a01dc1d5006e 0xeec054810d0ca2 0x6dc05740458b6e)) (q (w 0xc238803b0093 0x66c210403b889a 0x148c3ec84ff0097 0x1514123854901c2) (w 0xec2a180030a72 0x11201dc541001e 0x7c29b803b080a 0x7543e580368077)))))))) (q (q (q (q (q (q (w 0xdc0248470806f 0x1134007801f02f2 0x91c07040458006 0x12c2a2404f8a8a) (w 0x12e00184ff0a92 0x12a028c269086d 0x1524027852301e6 0x150c01d80450a72)) (q (w 0x3d201dc541001e 0xc0bb404b8006 0x1760018098809f 0x1ea02fc003066d) (w 0xc07d40658006 0xe00180e280cf 0x322036c4170075 0x113429e821705ca))) (q (q (w 0x1b40ac83bb089e 0x14d201dc00f0076 0x6ac29a406d823e 0x1d60bd84ec80e7) (w 0x13aa03bc17b07f1 0x16429a407982f6 0x9e013853480b3 0x14d201cc17b0071)) (q (w 0x8429e407b8a02 0x14dc017803a80ff 0x66c0d7403b803e 0x462016c02d09fe) (w 0x17c27f819b00f6 0x14fc01486690a46 0x13d42a28543005a 0x66c005402d8a92)))) (q (q (q (w 0x15142a4802d0c6e 0x3c1c185390a86 0x432016c03b008a 0x11341dd80a3042e) (w 0x3c016841702b2 0xb600f85370076 0x183c030804b01b5 0xdc0f281288077)) (q (w 0x113400781ef03aa 0x11618d85c4806f 0xf7c2d887d70379 0x12e3da83330952) (w 0x86c0f4881103b1 0x124009404b8096 0x151201bc037089a 0x12629d85410096))) (q (q (w 0x189a025c02d0a75 0x44c1cc8291051a 0x18b41a6802b00fa 0x11342a482210f62) (w 0x14f429c804b006e 0x15042a281ef089e 0x5a2017c045005e 0x27401740378396)) (q (w 0x185c035881c805f 0x6dc0f886c5065a 0x1ae0178536808b 0x138409584470f79) (w 0x2ec1d8407b821e 0x1ec29f82b904e6 0x164c2578521021e 0x15243d4814b063e))))) (q (q (q (q (w 0xb0c005813f0222 0x12c2a285410a86 0xb40ce806b0a72 0x1242a4407b801e) (w 0x15142a085430222 0x1ec00585390a76 0x150a03dc02d001e 0x1f60cc85a7027e)) (q (w 0x1ea042c23b00f5 0x5400340878636 0x86c0f4805a800f 0x1c423a4089805a) (w 0x4fc10385a7009e 0x1dc2a1805500ae 0x128c2c984990a72 0x22402581990f6a))) (q (q (w 0x1c02f832906ae 0x21403d800b00d6 0x7fc13a80cc809f 0x24c20a85fb0b3a) (w 0x12cc25184dd057a 0x12542c982c7027e 0x145403b84ff0a86 0x1d94025832b0a72)) (q (w 0x14f4016804f01de 0x1ac0428007010e 0x222027c07b0016 0x156016805b06ca) (w 0x15429c850900f9 0x13c025805f0652 0x21403d806b000e 0x1342a140558016)))) (q (q (q (w 0x1d9429c853f09fe 0x13c025819900aa 0x2c0358085000e 0x1fa003c54500f6) (w 0x136003804b8896 0x13e048806d03f1 0x18202ac05f029d 0x1c01680eb0656)) (q (w 0x43402c865880af 0x9c039808f0012 0x1f84052804f0cf6 0x8420081eb08b2) (w 0x14dc01681b500ae 0x612013c02f000e 0xa6419380c506e6 0x240608041029a))) (q (q (w 0x30c056810d007a 0x4dc00a81910236 0x13402280210812 0xb40da866f0b3e) (w 0xbc003853700ae 0x86c04f80ce802b 0x11f410682070156 0x167c1cc82d309b2)) (q (w 0x14e42a1813f036a 0x94a01ec1cd005a 0x14fc2e684fb09ba 0x9c41d88019076e) (w 0xf4196811504fe 0x7d40478009007e 0x9c29c802103f2 0x542a183e10cde)))))) (q (q (q (q (q (w 0x167c02680450a92 0x14dc0da80570a8a 0x66003802d005e 0x83c004832d00cd) (w 0xf341cc853f0522 0x124c269854f0b9a 0xf8400c810f0a42 0x19bc00a8543027e)) (q (w 0x1142a480270a72 0x6d42a2859f009a 0x1c016802f0a6e 0x1c016805700aa) (w 0x561018007800a 0x1a00cc237000d 0x2f40034021846a 0xb605c8006804f))) (q (q (w 0x1a017c213000d 0x8cc003403d8906 0x1060a48006807f 0x1a022c239000d) (w 0x1e4003404d80ea 0x1563678006809f 0x1a02bc215000d 0x4ec003405980ba)) (q (w 0x5600a801a80b7 0x1a00dc097000d 0x8740034017802e 0x96012800680bb) (w 0x1a02fc08d000d 0x74003406182ce 0x1960328006803b 0x1a033c103000d)))) (q (q (q (w 0x8408640078106 0xc42a04021808a 0xa4029857509fe 0xc62a1800b0a7e) (w 0x1160cc822909e5 0x372029c11b0035 0x25402680550756 0x88c00b80dc809b)) (q (w 0x1042298007005e 0x4941d283ab0012 0x86c094801b021a 0x13400884ab023a) (w 0x7c29d800b0026 0x1e03180530a8a 0x16c2ce813d0019 0x89c29184ab092e))) (q (q (w 0x114273802b044a 0xf8415688030666 0x14c3d480070a92 0x150c0f78541048e) (w 0x7c29d8199001e 0x1e005854500c6 0x17c08680190251 0x1411d8006801b)) (q (w 0xd5403440078096 0x5e00381ca8023 0x79c04080590ded 0x2c01b80488033) (w 0x166c037402b800e 0xbe00584f50a8a 0x6401684b70a45 0xdc274853e806f))))) (q (q (q (q (w 0x64c12c84a90b62 0xac2a4802f0192 0x15040da800f000e 0x145429d853703fa) (w 0xc6c2e3402b8b8e 0x5d4009402b8056 0x1c015802f807a 0x1bc01186ea806f)) (q (w 0x150400284f50a8a 0x6d401b85490a76 0xc6c011c00f0016 0x1740a0804e806f) (w 0x106003803d0016 0x14fc013801d0011 0x14c0068549002a 0xec002800700ca))) (q (q (w 0x3c01580410046 0x1832004c0370a7a 0x2006c3cd02fa 0xfc00381e9002e) (w 0x1a4a000c00900c2 0x13c41dc847700a2 0x130c0b0822b032a 0x1bac31e862d0eb2)) (q (w 0x64016852306aa 0x1c0058009003e 0x3c00085490a86 0x3401840178586) (w 0x131425784fb0be6 0x14fc01487870982 0x150c0058009002e 0xb0c00780010a92)))) (q (q (q (w 0x5bc004801f0b8e 0x7c00580390a8a 0x4c202800f0002 0x2400f80350012) (w 0xa004c3230003 0xe0168007028e 0x3600380490015 0x148c00183cb1005)) (q (w 0x152427a80110b8e 0x14ec0058545001a 0x1400785430a82 0x16003802e8007) (w 0x124427f81930085 0x409e80331002 0x2e10d810f0016 0x15c01380150a7d))) (q (q (w 0x19c29e85490016 0x6c34d800501fe 0x1c01e800103ee 0xd4001c0030a76) (w 0x92005c053000b 0x40fb866f0042 0x1401e8003008e 0x2001c00b000e)) (w 0x240a280030656 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h39 h59 h79 h92 h95 h108 h115 h124 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2568847 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1411,(R Z2805 u114 114),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z449 65),Z1799,Z3397,(R u65 Z449 65)⟩,⟨(R Z827 u79 79),Z2170,Z3900,(R Z827 u79 79)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2430 u79 79) u103 103),Z4132,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1504,(R Z2910 u128 128),(R u65 Z130 65)⟩,⟨Z596,(R (R Z1901 u97 97) u103 103),Z3613,Z596⟩,⟨(R u115 Z961 115),(R u108 Z2258 108),Z3936,(R u115 Z961 115)⟩,⟨Z1202,(R u115 Z2621 115),Z1202,Z1202⟩⟩,⟨⟨Z276,Z1539,Z2998,Z276⟩,⟨(R Z670 u79 79),Z2011,Z3758,(R Z670 u79 79)⟩,⟨(R Z1044 u17 17),Z2317,(R (R Z3972 u15 15) u79 79),(R Z1044 u17 17)⟩,⟨Z1228,(R u124 (R u115 Z2681 115) 124),Z1228,Z1228⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1656 u95 95) u128 128),Z3222,(R (R Z351 u79 79) u103 103)⟩,⟨Z792,Z2102,Z3829,Z792⟩,⟨(R u18 Z1087 18),Z2364,Z4056,(R u18 Z1087 18)⟩,⟨(R Z1286 u81 81),Z2755,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1470 u31 31) u61 61),(R u127 (R u115 Z2843 115) 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z486,(R u98 Z1828 98),Z3496,Z486⟩,⟨(R u82 Z907 82),(R u108 Z2201 108),Z3907,(R u82 Z907 82)⟩,⟨Z1156,(R (R (R Z2458 u44 44) u47 47) u64 64),Z4158,Z1156⟩⟩,⟨⟨(R u1 Z211 1),Z1516,Z2958,(R u1 Z211 1)⟩,⟨(R Z612 u92 92),(R u98 Z1937 98),Z3618,(R Z612 u92 92)⟩,⟨Z970,(R u124 (R u108 Z2266 108) 124),Z3946,Z970⟩,⟨Z1213,(R u115 Z2633 115),Z1213,Z1213⟩⟩,⟨⟨Z287,Z1545,(R Z3016 u114 114),Z287⟩,⟨Z707,Z2031,Z3763,Z707⟩,⟨Z1057,(R Z2327 u125 125),(R (R Z3980 u15 15) u79 79),Z1057⟩,⟨Z1233,(R (R Z2721 u55 55) u61 61),Z1233,Z1233⟩⟩,⟨⟨Z401,(R u34 Z1720 34),(R (R Z3227 u125 125) u128 128),Z401⟩,⟨Z796,(R Z2114 u97 97),Z3849,Z796⟩,⟨(R u82 Z1108 82),Z2369,Z4068,(R u82 Z1108 82)⟩,⟨(R u82 Z1323 82),Z2783,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1479,(R (R Z2881 u55 55) u64 64),(R u65 Z116 65)⟩,⟨Z546,Z1852,Z3536,Z546⟩,⟨(R (R Z941 u17 17) u51 51),(R Z2222 u123 123),Z3915,(R (R Z941 u17 17) u51 51)⟩,⟨(R Z1181 u95 95),(R u108 Z2466 108),(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),Z1529,(R Z2962 u123 123),(R u65 Z231 65)⟩,⟨Z650,(R u98 Z1948 98),Z3682,Z650⟩,⟨(R u82 Z997 82),Z2276,Z3958,(R u82 Z997 82)⟩,⟨Z1217,(R (R u115 Z2644 115) u123 123),Z1217,Z1217⟩⟩,⟨⟨(R u39 Z307 39),Z1606,(R u124 (R u108 Z3111 108) 124),(R u39 Z307 39)⟩,⟨Z719,Z2054,Z3801,Z719⟩,⟨Z1064,Z2333,Z4034,Z1064⟩,⟨Z1264,Z2736,Z1264,Z1264⟩⟩,⟨⟨(R u1 Z423 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u1 Z423 1)⟩,⟨Z816,(R u98 Z2151 98),Z3874,Z816⟩,⟨(R u82 Z1115 82),Z2375,Z4075,(R u82 Z1115 82)⟩,⟨(R u59 Z1350 59),Z2793,(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1499 u95 95) u125 125),Z2904,(R u65 Z126 65)⟩,⟨(R Z559 u79 79),Z1888,Z3589,(R Z559 u79 79)⟩,⟨Z951,(R u108 Z2254 108),Z3925,Z951⟩,⟨Z1191,Z2488,Z1191,Z1191⟩⟩,⟨⟨(R u65 Z238 65),Z1534,(R u124 Z2992 124),(R u65 Z238 65)⟩,⟨Z654,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3735,Z654⟩,⟨(R u82 Z1009 82),Z2303,(R (R Z3965 u15 15) u79 79),(R u82 Z1009 82)⟩,⟨Z1224,(R (R (R Z2671 u50 50) u51 51) u60 60),Z1224,Z1224⟩⟩,⟨⟨Z329,(R (R Z1631 u31 31) u64 64),(R (R Z3199 u61 61) u64 64),Z329⟩,⟨Z777,(R Z2062 u103 103),Z3809,Z777⟩,⟨(R Z1072 u81 81),Z2357,Z4045,(R Z1072 u81 81)⟩,⟨Z1274,(R Z2750 u125 125),Z1274,Z1274⟩⟩,⟨⟨(R u65 Z441 65),(R u115 Z1780 115),Z3335,(R u65 Z441 65)⟩,⟨Z822,(R u108 (R u98 Z2158 98) 108),Z3879,Z822⟩,⟨Z1126,Z2379,Z4120,Z1126⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2800 u114 114),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1447,(R u127 Z2834 127),(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R u34 Z1802 34),Z3445,(R u65 Z450 65)⟩,⟨(R Z828 u79 79),(R u108 Z2197 108),Z3901,(R Z828 u79 79)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2435,Z4136,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z191 u66 66),Z1510,Z2912,(R Z191 u66 66)⟩,⟨(R u108 Z598 108),(R (R Z1904 u97 97) u103 103),Z3614,(R u108 Z598 108)⟩,⟨(R u115 Z962 115),(R u124 (R u108 Z2259 108) 124),(R (R Z3940 u15 15) u79 79),(R u115 Z962 115)⟩,⟨Z1210,(R u115 Z2624 115),Z1210,Z1210⟩⟩,⟨⟨Z277,Z1540,Z3001,Z277⟩,⟨Z671,(R u39 Z2019 39),Z3759,Z671⟩,⟨(R Z1048 u17 17),(R Z2323 u125 125),(R (R Z3976 u15 15) u79 79),(R Z1048 u17 17)⟩,⟨Z1230,(R u124 (R u115 Z2682 115) 124),Z1230,Z1230⟩⟩,⟨⟨Z378,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z3224 u125 125) u128 128),Z378⟩,⟨Z793,Z2106,Z3830,Z793⟩,⟨(R u18 Z1094 18),Z2365,Z4060,(R u18 Z1094 18)⟩,⟨(R u18 Z1299 18),(R Z2778 u50 50),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1471 u31 31) u61 61),(R u127 Z2847 127),(R u1 Z92 1)⟩,⟨Z497,(R u108 (R u98 Z1836 98) 108),Z3498,Z497⟩,⟨(R u82 Z910 82),(R u108 Z2203 108),Z3908,(R u82 Z910 82)⟩,⟨(R Z1177 u95 95),(R (R Z2459 u47 47) u64 64),Z4161,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z225 65),Z1519,(R (R Z2959 u123 123) u125 125),(R u65 Z225 65)⟩,⟨Z618,(R u98 Z1938 98),Z3619,Z618⟩,⟨(R u18 Z972 18),(R u124 (R u108 Z2268 108) 124),Z3950,(R u18 Z972 18)⟩,⟨Z1214,(R u115 Z2639 115),Z1214,Z1214⟩⟩,⟨⟨Z288,Z1546,(R u63 (R u59 Z3030 59) 63),Z288⟩,⟨Z713,Z2051,Z3764,Z713⟩,⟨Z1058,(R Z2328 u125 125),Z4019,Z1058⟩,⟨Z1234,(R (R Z2722 u55 55) u61 61),Z1234,Z1234⟩⟩,⟨⟨Z402,(R u98 Z1735 98),(R Z3228 u125 125),Z402⟩,⟨Z797,(R Z2115 u97 97),Z3854,Z797⟩,⟨(R u82 Z1109 82),Z2370,Z4069,(R u82 Z1109 82)⟩,⟨(R u82 Z1332 82),Z2787,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1495 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),(R u65 Z117 65)⟩,⟨Z548,(R u39 Z1866 39),Z3538,Z548⟩,⟨Z948,(R u108 Z2250 108),Z3917,Z948⟩,⟨Z1182,(R u108 Z2468 108),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z232 65),Z1530,(R (R Z2964 u123 123) u125 125),(R u65 Z232 65)⟩,⟨Z651,(R u98 Z1949 98),Z3686,Z651⟩,⟨(R u82 Z999 82),(R (R Z2297 u47 47) u61 61),Z3960,(R u82 Z999 82)⟩,⟨Z1218,(R (R u115 Z2645 115) u123 123),Z1218,Z1218⟩⟩,⟨⟨(R u39 Z310 39),Z1620,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R u39 Z310 39)⟩,⟨Z721,Z2056,Z3803,Z721⟩,⟨Z1065,Z2339,Z4035,Z1065⟩,⟨Z1265,Z2739,Z1265,Z1265⟩⟩,⟨⟨(R u1 Z424 1),Z1746,Z3321,(R u1 Z424 1)⟩,⟨Z817,(R u98 Z2152 98),Z3875,Z817⟩,⟨(R u82 Z1119 82),Z2376,Z4078,(R u82 Z1119 82)⟩,⟨Z1381,Z2794,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1500,(R Z2906 u128 128),(R u65 Z127 65)⟩,⟨(R Z560 u79 79),Z1898,Z3591,(R Z560 u79 79)⟩,⟨(R u115 Z952 115),(R u124 (R u108 Z2255 108) 124),Z3930,(R u115 Z952 115)⟩,⟨Z1192,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z1192,Z1192⟩⟩,⟨⟨(R u65 Z239 65),Z1535,(R u124 Z2994 124),(R u65 Z239 65)⟩,⟨Z663,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3738,Z663⟩,⟨(R Z1021 u92 92),Z2307,(R (R Z3966 u15 15) u79 79),(R Z1021 u92 92)⟩,⟨Z1225,(R u124 (R u115 Z2678 115) 124),Z1225,Z1225⟩⟩,⟨⟨Z332,Z1646,(R (R Z3200 u61 61) u64 64),Z332⟩,⟨Z789,Z2064,Z3817,Z789⟩,⟨(R Z1074 u81 81),Z2361,Z4046,(R Z1074 u81 81)⟩,⟨Z1277,(R Z2751 u125 125),Z1277,Z1277⟩⟩,⟨⟨(R u65 Z443 65),(R u115 Z1782 115),Z3337,(R u65 Z443 65)⟩,⟨Z823,(R u98 Z2160 98),Z3881,Z823⟩,⟨Z1129,(R u127 Z2411 127),Z4123,Z1129⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2801 u114 114),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1455,(R u127 (R u115 Z2837 115) 127),(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R u98 Z1826 98),Z3452,(R u65 Z452 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u108 Z2198 108),Z3902,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2450,Z4137,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1513,Z2947,(R u1 Z205 1)⟩,⟨(R u108 Z600 108),(R u98 Z1932 98),Z3615,(R u108 Z600 108)⟩,⟨(R u115 Z963 115),(R u124 (R u108 Z2261 108) 124),Z3944,(R u115 Z963 115)⟩,⟨Z1211,(R u115 Z2627 115),Z1211,Z1211⟩⟩,⟨⟨Z281,Z1541,(R u124 Z3003 124),Z281⟩,⟨Z694,(R u39 Z2020 39),Z3761,Z694⟩,⟨Z1051,(R Z2325 u125 125),(R (R Z3977 u15 15) u79 79),Z1051⟩,⟨Z1231,(R u124 Z2690 124),Z1231,Z1231⟩⟩,⟨⟨Z388,(R (R Z1658 u92 92) u128 128),(R (R Z3225 u125 125) u128 128),Z388⟩,⟨Z794,Z2109,Z3831,Z794⟩,⟨(R u82 Z1103 82),Z2367,Z4061,(R u82 Z1103 82)⟩,⟨(R u82 Z1319 82),Z2781,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1473 u31 31) u61 61),(R u127 (R u115 Z2850 115) 127),(R u1 Z100 1)⟩,⟨(R Z509 u66 66),(R u98 Z1837 98),Z3517,(R Z509 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u108 Z2205 108),Z3909,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1179 u95 95),(R (R (R Z2460 u44 44) u47 47) u64 64),Z4164,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z226 65),Z1527,(R (R Z2960 u123 123) u125 125),(R u65 Z226 65)⟩,⟨Z628,(R u98 Z1942 98),Z3642,Z628⟩,⟨(R u18 Z984 18),(R u124 (R u108 Z2269 108) 124),Z3951,(R u18 Z984 18)⟩,⟨Z1215,(R (R u115 Z2641 115) u123 123),Z1215,Z1215⟩⟩,⟨⟨(R Z296 u66 66),Z1551,(R u63 (R u59 Z3031 59) 63),(R Z296 u66 66)⟩,⟨Z717,Z2052,Z3774,Z717⟩,⟨Z1059,Z2329,Z4025,Z1059⟩,⟨Z1235,(R (R Z2724 u55 55) u61 61),Z1235,Z1235⟩⟩,⟨⟨Z403,(R u98 Z1736 98),(R Z3229 u128 128),Z403⟩,⟨Z814,(R u108 (R u98 Z2145 98) 108),Z3866,Z814⟩,⟨(R u82 Z1113 82),Z2371,Z4070,(R u82 Z1113 82)⟩,⟨(R Z1337 u92 92),Z2788,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1496 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),(R u65 Z118 65)⟩,⟨Z554,Z1886,Z3542,Z554⟩,⟨Z949,(R u124 (R u108 Z2252 108) 124),(R (R Z3919 u15 15) u79 79),Z949⟩,⟨Z1189,(R u108 Z2474 108),Z1189,Z1189⟩⟩,⟨⟨(R u65 Z233 65),Z1532,Z2965,(R u65 Z233 65)⟩,⟨Z652,(R u98 Z1950 98),Z3688,Z652⟩,⟨(R u82 Z1000 82),(R (R Z2299 u47 47) u61 61),(R (R Z3963 u15 15) u79 79),(R u82 Z1000 82)⟩,⟨Z1222,(R (R u115 Z2646 115) u123 123),Z1222,Z1222⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1629 u31 31) u64 64),Z3177,(R u39 Z316 39)⟩,⟨Z722,(R Z2059 u103 103),Z3806,Z722⟩,⟨Z1069,Z2345,Z4040,Z1069⟩,⟨Z1268,(R Z2747 u125 125),Z1268,Z1268⟩⟩,⟨⟨(R u65 Z437 65),(R u39 Z1751 39),Z3327,(R u65 Z437 65)⟩,⟨Z818,(R u108 (R u98 Z2154 98) 108),Z3877,Z818⟩,⟨(R u82 Z1120 82),Z2377,Z4115,(R u82 Z1120 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2795,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1501,(R Z2907 u128 128),(R u65 Z128 65)⟩,⟨Z565,(R (R Z1899 u97 97) u103 103),Z3595,Z565⟩,⟨(R u115 Z953 115),(R u108 Z2256 108),Z3931,(R u115 Z953 115)⟩,⟨Z1197,(R u115 Z2525 115),Z1197,Z1197⟩⟩,⟨⟨Z244,Z1536,(R u124 Z2995 124),Z244⟩,⟨Z664,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3739,Z664⟩,⟨Z1023,Z2313,(R (R Z3970 u15 15) u79 79),Z1023⟩,⟨Z1226,(R u115 Z2679 115),Z1226,Z1226⟩⟩,⟨⟨(R Z347 u79 79),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3201 u61 61) u64 64),(R Z347 u79 79)⟩,⟨Z790,Z2093,Z3826,Z790⟩,⟨Z1076,Z2362,Z4049,Z1076⟩,⟨Z1280,(R Z2752 u125 125),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z446 65),(R u115 Z1792 115),Z3339,(R u65 Z446 65)⟩,⟨(R Z825 u79 79),(R u98 Z2161 98),Z3896,(R Z825 u79 79)⟩,⟨Z1132,(R u127 Z2414 127),Z4124,Z1132⟩,⟨Z1400,(R Z2802 u114 114),Z1400,Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1469 u31 31) u61 61),(R u127 Z2841 127),(R u65 Z28 65)⟩,⟨Z459,(R u108 (R u98 Z1827 98) 108),Z3488,Z459⟩,⟨(R u82 Z906 82),(R u108 Z2200 108),Z3903,(R u82 Z906 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2456 u44 44) u47 47) u64 64),Z4140,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),Z1515,Z2948,(R u1 Z206 1)⟩,⟨(R u108 Z604 108),(R u98 Z1936 98),Z3617,(R u108 Z604 108)⟩,⟨(R Z964 u81 81),(R u124 (R u108 Z2265 108) 124),Z3945,(R Z964 u81 81)⟩,⟨Z1212,(R u115 Z2630 115),Z1212,Z1212⟩⟩,⟨⟨Z282,Z1542,(R u124 Z3004 124),Z282⟩,⟨Z701,(R u39 Z2021 39),Z3762,Z701⟩,⟨Z1053,(R Z2326 u125 125),(R (R Z3978 u15 15) u79 79),Z1053⟩,⟨Z1232,(R u124 Z2691 124),Z1232,Z1232⟩⟩,⟨⟨Z400,(R u34 Z1719 34),(R (R Z3226 u125 125) u128 128),Z400⟩,⟨Z795,(R Z2112 u97 97),Z3832,Z795⟩,⟨(R u82 Z1107 82),Z2368,Z4064,(R u82 Z1107 82)⟩,⟨(R u82 Z1322 82),Z2782,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1478,(R (R Z2880 u55 55) u64 64),(R u65 Z115 65)⟩,⟨Z541,(R u108 (R u98 Z1839 98) 108),Z3525,Z541⟩,⟨Z917,Z2214,Z3914,Z917⟩,⟨(R Z1180 u95 95),(R u108 Z2462 108),(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),Z1528,(R (R Z2961 u123 123) u125 125),(R u65 Z227 65)⟩,⟨(R Z639 u15 15),(R u98 Z1943 98),Z3680,(R Z639 u15 15)⟩,⟨(R u18 Z985 18),(R u108 Z2271 108),Z3952,(R u18 Z985 18)⟩,⟨Z1216,(R (R u115 Z2642 115) u123 123),Z1216,Z1216⟩⟩,⟨⟨Z300,Z1552,(R u63 (R u59 Z3037 59) 63),Z300⟩,⟨Z718,Z2053,Z3800,Z718⟩,⟨Z1063,Z2332,Z4030,Z1063⟩,⟨Z1262,(R (R Z2726 u55 55) u61 61),Z1262,Z1262⟩⟩,⟨⟨Z405,(R u98 Z1739 98),(R u127 Z3260 127),Z405⟩,⟨Z815,(R u98 Z2148 98),Z3873,Z815⟩,⟨(R u82 Z1114 82),Z2374,Z4074,(R u82 Z1114 82)⟩,⟨Z1341,Z2789,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1497 u95 95) u125 125),Z2898,(R u65 Z125 65)⟩,⟨Z558,Z1887,Z3543,Z558⟩,⟨(R u115 Z950 115),(R u108 Z2253 108),Z3924,(R u115 Z950 115)⟩,⟨Z1190,(R Z2485 u128 128),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z237 65),Z1533,(R (R Z2989 u50 50) u60 60),(R u65 Z237 65)⟩,⟨Z653,Z1955,Z3733,Z653⟩,⟨(R u82 Z1008 82),(R (R Z2300 u47 47) u61 61),(R (R Z3964 u15 15) u79 79),(R u82 Z1008 82)⟩,⟨Z1223,Z2647,Z1223,Z1223⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1630 u31 31) u64 64),(R (R Z3198 u61 61) u64 64),(R u39 Z319 39)⟩,⟨Z723,(R Z2061 u103 103),Z3808,Z723⟩,⟨(R Z1070 u81 81),Z2356,Z4041,(R Z1070 u81 81)⟩,⟨Z1273,(R Z2748 u125 125),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1770 u33 33) u51 51),Z3328,(R u65 Z440 65)⟩,⟨Z820,(R u108 (R u98 Z2157 98) 108),Z3878,Z820⟩,⟨(R u82 Z1121 82),Z2378,Z4119,(R u82 Z1121 82)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2799,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1503,(R Z2909 u128 128),(R u65 Z129 65)⟩,⟨(R u108 Z595 108),(R (R Z1900 u97 97) u103 103),Z3596,(R u108 Z595 108)⟩,⟨Z960,(R u124 (R u108 Z2257 108) 124),Z3935,Z960⟩,⟨Z1200,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1200,Z1200⟩⟩,⟨⟨Z275,Z1538,Z2997,Z275⟩,⟨(R Z666 u79 79),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3741,(R Z666 u79 79)⟩,⟨Z1038,Z2315,(R (R Z3971 u15 15) u79 79),Z1038⟩,⟨Z1227,(R u115 Z2680 115),Z1227,Z1227⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R Z1655 u92 92) u95 95) u128 128),Z3221,(R (R Z350 u79 79) u103 103)⟩,⟨Z791,Z2096,Z3827,Z791⟩,⟨(R u18 Z1083 18),Z2363,Z4050,(R u18 Z1083 18)⟩,⟨(R Z1282 u81 81),Z2753,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1794 u97 97) u103 103),Z3341,(R u65 Z447 65)⟩,⟨(R Z826 u79 79),(R u98 Z2163 98),(R (R Z3897 u15 15) u79 79),(R Z826 u79 79)⟩,⟨Z1141,(R u127 Z2420 127),Z4129,Z1141⟩,⟨Z1406,(R Z2804 u114 114),Z1406,Z1406⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
