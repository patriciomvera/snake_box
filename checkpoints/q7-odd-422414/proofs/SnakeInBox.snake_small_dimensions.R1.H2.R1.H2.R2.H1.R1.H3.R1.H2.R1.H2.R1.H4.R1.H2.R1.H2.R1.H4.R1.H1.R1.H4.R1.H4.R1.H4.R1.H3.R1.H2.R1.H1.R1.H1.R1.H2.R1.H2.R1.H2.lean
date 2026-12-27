import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (lf 155655) (lf 1433647) (lf 14564270233) (lf 3408225)) (node (lf 3154370575) (lf 12685058227) (lf 1630362445917274154) (lf 133051108442136)) (node (lf 102815008776339) (lf 139100905906333) (lf 139104933028083) (lf 11677728814)) (node (lf 56628003282983) (lf 630797) (lf 3244315) (lf 14630568026))) (node (node (lf 4764803079) (lf 1071952929991475342) (lf 8389402715) (lf 3375473)) (node (lf 14026940553) (lf 12282380454) (lf 110016824881924623227781164) (lf 128653330300956)) (node (lf 12684861595) (lf 1630403) (lf 942183) (lf 128655075131446)) (node (lf 2751782921) (lf 7584096337) (lf 3309863) (lf 15705350250))) (node (node (lf 110512261177481) (lf 106114751783057) (lf 1089996469384528034) (lf 3539325)) (node (lf 117108525703317) (lf 102816351084699) (lf 16040943791) (lf 10604036126)) (node (lf 12953313425) (lf 13490512007) (lf 139104664527037) (lf 138550948364346)) (node (lf 58827831894059) (lf 16309199059) (lf 3277117) (lf 138554169589866))) (node (node (lf 7453250302387237781643) (lf 100617462112403) (lf 66528037642343) (lf 131951059927056)) (node (lf 50029859676187) (lf 95509714816837451367415836) (lf 1085498367650955440) (lf 786467)) (node (lf 1859747) (lf 1663051) (lf 3416479) (lf 1597536)) (node (lf 1417261) (lf 14967005383) (lf 3342667) (lf 1417261)))) (node (node (node (lf 1138823) (lf 1360113478899417102) (lf 1117012018828214424) (lf 3514795)) (node (lf 96216999387271) (lf 16443220149) (lf 130307900137643) (lf 10469269532)) (node (lf 120409073901723) (lf 9298023808193998979228) (lf 139104664576181) (lf 133052584837166)) (node (lf 88859811120682653817520134) (lf 15906513101) (lf 3440927) (lf 136354072559706))) (node (node (lf 13355786375) (lf 35737416622097) (lf 8389402709) (lf 3539313)) (node (lf 5570224147) (lf 35737953443865) (lf 139104127639757) (lf 138548935098396)) (node (lf 1302559) (lf 11953940565911115726914) (lf 8121131097) (lf 138550679928886)) (node (lf 11879653543) (lf 62128917192777) (lf 3359023) (lf 16643981413))) (node (node (lf 1138699) (lf 132504104607917) (lf 958565) (lf 86871082516496)) (node (lf 17044108140563) (lf 102816283967642) (lf 1657386792527921200) (lf 136350046027806)) (node (lf 12953264273) (lf 4899528713) (lf 16980476092) (lf 12885688384)) (node (lf 96218878664843) (lf 133605361344659) (lf 3408193) (lf 136355683172466))) (node (node (lf 112710479093899) (lf 133603213631667) (lf 108807751456828358694338600) (lf 85772107743256)) (node (lf 32437673615371) (lf 139101174472891) (lf 63228563054643) (lf 15704809578)) (node (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 3383707) (lf 15705071722)) (node (lf 4094042157) (lf 14899937478) (lf 3490127) (lf 4094042157)))) (node (node (node (lf 1204363) (lf 131403519221931) (lf 122610245001371) (lf 3211625)) (node (lf 711647915559436422) (lf 3825655847) (lf 1071986469458690218) (lf 105563585773596)) (node (lf 8043492070650799079562) (lf 175926223011888) (lf 139104664330421) (lf 105565330604086)) (node (lf 100617059360903) (lf 5033746447) (lf 3178789) (lf 835680))) (node (node (lf 891803995215036551) (lf 62126769446953) (lf 8389402653) (lf 3424633)) (node (lf 10403094675) (lf 33539064422427) (lf 139104396091565) (lf 102265185058846)) (node (lf 10671579279) (lf 1876169) (lf 13872496542763149099064) (lf 12483035194)) (node (lf 15637815465) (lf 131955422757064) (lf 3522863) (lf 15704342630))) (node (node (lf 11476770955) (lf 132503030800529) (lf 2007269) (lf 102264245534736)) (node (lf 1253401) (lf 35738222026781) (lf 132507192107185) (lf 12215148598)) (node (lf 105563720712336) (lf 14564270279) (lf 3162371) (lf 128655746220096)) (node (lf 129204227498123) (lf 16443416787) (lf 3547567) (lf 129204227498123))) (node (node (lf 774704907479523466) (lf 8929043885775664726162) (lf 136904835670185) (lf 102264782405656)) (node (lf 87421711769747) (lf 139100906021037) (lf 133605898215603) (lf 16643981347)) (node (lf 1417385) (lf 129207314768011) (lf 3244301) (lf 16241942642)) (node (lf 11611234445) (lf 53332287332377) (lf 3211609) (lf 11611234445)))) (node (node (node (lf 1597587) (lf 792729753094504590) (lf 120410617757850) (lf 3539307)) (node (lf 783713206178758790) (lf 12282380454) (lf 1941613) (lf 10469769244)) (node (lf 8043618172539877081226) (lf 1597507) (lf 9298276040562678857908) (lf 12214599734)) (node (lf 819750800901554310) (lf 183623408467982) (lf 3309861) (lf 16643981408))) (node (node (lf 92918464454791) (lf 132503030849709) (lf 1826975) (lf 3375485)) (node (lf 14161436819) (lf 1414162721943142426) (lf 9298226494919463764140) (lf 119857371365406)) (node (lf 10671595665) (lf 1630279) (lf 16712106200) (lf 128655343566906)) (node (lf 32438747504683) (lf 1728595) (lf 3391803) (lf 16912449638))) (node (node (lf 13624270987) (lf 63225475784723) (lf 6913024039) (lf 119856431841296)) (node (lf 118757524668552) (lf 68723839311925) (lf 132506789224625) (lf 1335363)) (node (lf 417827) (lf 15638143177) (lf 3260675) (lf 138551351017536)) (node (lf 129205167022219) (lf 16443416725) (lf 3260741) (lf 129205167022219))) (node (node (lf 2080514063) (lf 4094074931) (lf 59930564976683) (lf 10201333784)) (node (lf 102814874558611) (lf 106115557073053) (lf 133605831098546) (lf 100067235512366)) (node (lf 1876141) (lf 1053962173196812426) (lf 3162391) (lf 16913031292)) (node (lf 15906250925) (lf 12691900403601361141784) (lf 3490139) (lf 15906250925))))) (node (node (node (node (lf 286727) (lf 26941189349391) (lf 16711884953) (lf 3440993)) (node (lf 87420906365067) (lf 12148170901) (lf 1630361895557480490) (lf 136349643374616)) (node (lf 120407194820755) (lf 7084401006900703232156) (lf 136905641320661) (lf 15369355310)) (node (lf 56628540203047) (lf 14027432139) (lf 3277083) (lf 128657491050586))) (node (node (lf 2617434119) (lf 1450033) (lf 6510305309) (lf 3457393)) (node (lf 7674638247921714299016) (lf 35737953558553) (lf 139104396091627) (lf 131951865233436)) (node (lf 12684861589) (lf 1663171) (lf 942135) (lf 131953610063926)) (node (lf 7046766631) (lf 6510223377) (lf 3326247) (lf 16108003440))) (node (node (lf 900803498022609030) (lf 132504104607919) (lf 827491) (lf 3383707)) (node (lf 954862087250813074) (lf 103366643826858) (lf 131957436268718) (lf 128653464518686)) (node (lf 10537345169) (lf 109964519030918) (lf 16980541676) (lf 12885450816)) (node (lf 58827026554891) (lf 16309248211) (lf 3326269) (lf 133057014022256))) (node (node (lf 9887797121271134789642) (lf 133602945179827) (lf 62129454243913) (lf 133050571571216)) (node (lf 50031738724379) (lf 106115557187765) (lf 1085497268139327664) (lf 1335392)) (node (lf 368675) (lf 6107537483) (lf 3482023) (lf 1876163)) (node (lf 3288703019) (lf 122060287918278) (lf 3359055) (lf 3288703019)))) (node (node (node (lf 1204359) (lf 1360113478899384334) (lf 1794139) (lf 3539297)) (node (lf 96217938927759) (lf 1499191) (lf 131407411962059) (lf 10940022812)) (node (lf 120409073868947) (lf 1581121) (lf 139104933028053) (lf 136351119769646)) (node (lf 100617059377319) (lf 14027432077) (lf 3473695) (lf 138553095848026))) (node (node (lf 11208351879) (lf 62126769446959) (lf 6510256157) (lf 3178869)) (node (lf 3422773267) (lf 66524816023593) (lf 139104127639725) (lf 10603487262)) (node (lf 157232243359766) (lf 1679555) (lf 8121032793) (lf 105565599039546)) (node (lf 11342766217) (lf 62128917192721) (lf 3408175) (lf 16644874360))) (node (node (lf 2885902347) (lf 132503030833297) (lf 1876195) (lf 10939924496)) (node (lf 17044108140551) (lf 1548349) (lf 1657386792527724592) (lf 138549069316126)) (node (lf 86871888822416) (lf 7047159881) (lf 139104597409980) (lf 12885729344)) (node (lf 129204361732267) (lf 8929206032956583854226) (lf 3473729) (lf 138554706460786))) (node (node (lf 95118293082253) (lf 133602945163411) (lf 136905372803273) (lf 86871619387416)) (node (lf 50029859659787) (lf 103916399665309) (lf 134706483716307) (lf 16107462768)) (node (lf 1384611) (lf 129207314784459) (lf 3178761) (lf 16107044931)) (node (lf 7315365933) (lf 14899888326) (lf 3539279) (lf 7315365933)))) (node (node (node (lf 1335435) (lf 97318524477583) (lf 122060489244874) (lf 3342697)) (node (lf 783705509597364358) (lf 3825655831) (lf 1071986469458493610) (lf 10469531676)) (node (lf 8043618172539944263826) (lf 175926222979120) (lf 9298276040563618513076) (lf 12214362166)) (node (lf 819750800968704162) (lf 183623811153990) (lf 3195173) (lf 15704342624))) (node (node (lf 9740205152083120300038) (lf 62126769446929) (lf 12839492371139302883356) (lf 3449251)) (node (lf 12013707411) (lf 1414163272303001642) (lf 132507057627309) (lf 105563719991326)) (node (lf 14966579355) (lf 1745101) (lf 136905641238745) (lf 12483076154)) (node (lf 15637749897) (lf 114912656949392) (lf 3162419) (lf 16107044966))) (node (node (lf 13624254603) (lf 132504104607889) (lf 7047274567) (lf 105562780467216)) (node (lf 48932092846103) (lf 68723839311931) (lf 132507192074449) (lf 12482723875)) (node (lf 105563586494608) (lf 15638012103) (lf 3187075) (lf 131954281152576)) (node (lf 102816082649227) (lf 14295916693) (lf 3178821) (lf 102816082649227))) (node (node (lf 918828891648401546) (lf 8929061900174174208146) (lf 1080992018976014504) (lf 105563317338136)) (node (lf 87421711769739) (lf 139100906021021) (lf 134156727894226) (lf 16644333688)) (node (lf 1482921) (lf 1053962173263995074) (lf 3457297) (lf 16643981379)) (node (lf 15906218155) (lf 66526963769417) (lf 3277145) (lf 15906218155)))) (node (node (node (lf 873787397950750854) (lf 1071953480082866342) (lf 999919527894007962) (lf 3244397)) (node (lf 10035389090457605750796) (lf 1499314) (lf 68727060930667) (lf 10469810204)) (node (lf 1286173) (lf 581699) (lf 991347) (lf 12214640694)) (node (lf 1384489) (lf 1712209) (lf 3326245) (lf 16912449632))) (node (node (lf 110512261111943) (lf 106114751783081) (lf 6510288977) (lf 3391869)) (node (lf 945853788618653843) (lf 103916399648939) (lf 9298240007367613317292) (lf 10603986974)) (node (lf 12953313437) (lf 6912811079) (lf 16712007896) (lf 131953878499386)) (node (lf 58827026571307) (lf 63228026183699) (lf 3473723) (lf 131957099724906))) (node (node (lf 11476885643) (lf 63225878437907) (lf 6912794663) (lf 9664462864)) (node (lf 1269787) (lf 35738221912093) (lf 1085498367919587536) (lf 1597603)) (node (lf 1368227) (lf 14564270217) (lf 3293443) (lf 14630469699)) (node (lf 6862972516324592599178) (lf 14967054547) (lf 3293509) (lf 6862972516324592599178))) (node (node (lf 3154255887) (lf 4094107701) (lf 58830516477995) (lf 10201382936)) (node (lf 102814874558603) (lf 139101174472877) (lf 2007157) (lf 105564793733166)) (node (lf 1876149) (lf 1679437) (lf 3211543) (lf 14630518874)) (node (lf 12684992653) (lf 16711885013) (lf 3244381) (lf 12684992653))))) (node (node (node (node (lf 155659) (lf 11142049619144025096206) (lf 136903762026649) (lf 3473761)) (node (lf 96216999387275) (lf 16443154611) (lf 131407546245291) (lf 138548666662936)) (node (lf 102815008776331) (lf 9298023808194401697964) (lf 136905641320629) (lf 11677777966)) (node (lf 56628003266567) (lf 15906480331) (lf 3359007) (lf 131956025983066))) (node (node (lf 4764917767) (lf 35737416622125) (lf 8389353557) (lf 3482023)) (node (lf 1812127763) (lf 35737953542169) (lf 132507057873101) (lf 133051376877596)) (node (lf 12684861581) (lf 1728707) (lf 843831) (lf 133053121708086)) (node (lf 3825606697) (lf 7583965201) (lf 3244331) (lf 16241279077))) (node (node (lf 900812294652502150) (lf 132503030849681) (lf 860261) (lf 83572547584016)) (node (lf 954862087519248530) (lf 103366643826842) (lf 1974385) (lf 131951999451166)) (node (lf 12953297049) (lf 1646665) (lf 139104597409980) (lf 13087801408)) (node (lf 90068884478223274941366282) (lf 14698569875) (lf 3350935) (lf 136355548954736))) (node (node (lf 86321394720907) (lf 133603213615283) (lf 62129454243881) (lf 136349106503696)) (node (lf 32437673615379) (lf 106115557187757) (lf 1990771) (lf 835619)) (node (lf 434211) (lf 7181279307) (lf 3514795) (lf 835651)) (node (lf 4094009387) (lf 14899937490) (lf 3408207) (lf 4094009387)))) (node (node (node (lf 1335431) (lf 1360112928808026126) (lf 6107521051) (lf 3359079)) (node (lf 96217938911371) (lf 3825655859) (lf 131407411765419) (lf 100066027552796)) (node (lf 120409073868939) (lf 1441187618913452080) (lf 139104933028021) (lf 138550143057966)) (node (lf 96218610196615) (lf 15906480269) (lf 3490079) (lf 827488))) (node (node (lf 13355835527) (lf 62125695688721) (lf 8389402701) (lf 3309941)) (node (lf 5570453523) (lf 66524816023577) (lf 130307900154029) (lf 10940039198)) (node (lf 157232243359758) (lf 1679561) (lf 8121032761) (lf 13087752250)) (node (lf 15637749927) (lf 132505178579089) (lf 3457327) (lf 16912449637))) (node (node (lf 5033385995) (lf 106114751733905) (lf 1908965) (lf 95667175669776)) (node (lf 30238650343447) (lf 35738222026805) (lf 1657386792259289136) (lf 11678277678)) (node (lf 105563720745112) (lf 5973286921) (lf 1958111) (lf 15369502784)) (node (lf 102815948431499) (lf 729173) (lf 3506497) (lf 138555109113976))) (node (node (lf 112710479126669) (lf 133603213598867) (lf 136905372803241) (lf 10939990040)) (node (lf 50031738740763) (lf 139100906021045) (lf 134706483716275) (lf 16241279011)) (node (lf 1417379) (lf 120410282221707) (lf 3227913) (lf 16107724912)) (node (lf 11879686315) (lf 1777753) (lf 3342675) (lf 11879686315)))) (node (node (node (lf 1597579) (lf 96218744414351) (lf 122060489244826) (lf 3359083)) (node (lf 783713206245908618) (lf 3691307031) (lf 1062978719843958954) (lf 13087506460)) (node (lf 8043618172539944263818) (lf 12953559217) (lf 9150688575524852891828) (lf 13087719478)) (node (lf 783718705347707014) (lf 183623811153934) (lf 3227941) (lf 16107044960))) (node (node (lf 9740205152083657170950) (lf 106114751783085) (lf 1827035) (lf 3187075)) (node (lf 12013756563) (lf 1414163272303001626) (lf 9298240007368016167084) (lf 10603749406)) (node (lf 122056462254222) (lf 1876173) (lf 136905574121688) (lf 15369453626)) (node (lf 1044931881915957384) (lf 131955422757008) (lf 3309875) (lf 16241279078))) (node (node (lf 10403045515) (lf 8855234388183685070992) (lf 7047274535) (lf 9664225296)) (node (lf 10330573028832560971784) (lf 68723570860061) (lf 132507192074417) (lf 12483584058)) (node (lf 319523) (lf 14564335817) (lf 3195139) (lf 133053792796736)) (node (lf 129205167055019) (lf 16443449557) (lf 3195205) (lf 129205167055019))) (node (node (lf 1171471) (lf 1482805) (lf 1117020815994978472) (lf 13087473688)) (node (lf 102815008792731) (lf 106115557138589) (lf 134156727894194) (lf 16912449571)) (node (lf 1876137) (lf 981896882577490058) (lf 3490065) (lf 16644595832)) (node (lf 12685025453) (lf 53332287234073) (lf 3359067) (lf 12685025453)))) (node (node (node (lf 1105927) (lf 1071953480082866318) (lf 6510305365) (lf 3309933)) (node (lf 10035389090457605750792) (lf 12282380454) (lf 110016382146554406048989228) (lf 15369207836)) (node (lf 33537051025421) (lf 614467) (lf 991335) (lf 15369420854)) (node (lf 3288670247) (lf 6510223437) (lf 3162407) (lf 835685))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 193520556769360) (lf 3416479)) (node (lf 29138736029715) (lf 103916399648923) (lf 16175194347) (lf 10604027934)) (node (lf 10671562897) (lf 6912794631) (lf 2072701) (lf 133053390143546)) (node (lf 58827831877675) (lf 12470512450370236071954) (lf 3506491) (lf 133056611369066))) (node (node (lf 13624369291) (lf 92487031301390908245950482) (lf 13208337187768711561254) (lf 9664512016)) (node (lf 17044376608779) (lf 68723839311917) (lf 1085498367919587504) (lf 14630469667)) (node (lf 1400995) (lf 15638012041) (lf 3326211) (lf 14631329882)) (node (lf 8633859947400709554314) (lf 14564352199) (lf 3342661) (lf 8633859947400709554314))) (node (node (lf 2080497675) (lf 7852204085) (lf 1630362445917470794) (lf 128653061865496)) (node (lf 120407060603019) (lf 139101174472861) (lf 112434528969722038816768052) (lf 13087653934)) (node (lf 1026919682631073954) (lf 630859) (lf 3277079) (lf 14630559834)) (node (lf 15906349229) (lf 14564368537) (lf 3318163) (lf 15906349229))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899417126) (lf 136903761928345) (lf 3490145)) (node (lf 87420906365063) (lf 12685058197) (lf 130307900334251) (lf 86871887822876)) (node (lf 120407194820747) (lf 9298010295745849426076) (lf 139104664576213) (lf 131953073193006)) (node (lf 88858040197222780681601030) (lf 13758980237) (lf 3408159) (lf 133055537627226))) (node (node (lf 11208302727) (lf 35737416622121) (lf 8389353501) (lf 3506545)) (node (lf 3422740499) (lf 66524816023605) (lf 132507057873069) (lf 136349911810076)) (node (lf 846763051944411276) (lf 1859779) (lf 2039929) (lf 136351656640566)) (node (lf 7046897705) (lf 62128917192781) (lf 3309867) (lf 16242221170))) (node (node (lf 900812294652559497) (lf 106114751766673) (lf 893029) (lf 85771570872336)) (node (lf 954862087519273109) (lf 103366643761306) (lf 1657386792527921232) (lf 133051511095326)) (node (lf 12953297041) (lf 5973286983) (lf 16980541628) (lf 119859653066816)) (node (lf 102816082665643) (lf 16309182611) (lf 3375425) (lf 138554572243056))) (node (node (lf 95117487743115) (lf 102816619585683) (lf 66528037642313) (lf 138548129792016)) (node (lf 50029859659795) (lf 106115557187741) (lf 7718330451) (lf 1335398)) (node (lf 368681) (lf 7181393995) (lf 3547567) (lf 1597542)) (node (lf 7315234859) (lf 14497235142) (lf 3457359) (lf 7315234859)))) (node (node (node (lf 1597575) (lf 97318524510375) (lf 1558295504352788506) (lf 3178857)) (node (lf 96217938911367) (lf 31339772698647) (lf 1071986469458690250) (lf 102265050841116)) (node (lf 6862900449933387776138) (lf 175926223011896) (lf 136905641074869) (lf 102266795671606)) (node (lf 100616656707719) (lf 1062963875027697804) (lf 3522847) (lf 1876064))) (node (node (lf 13356032135) (lf 62126769446957) (lf 6510190621) (lf 3252619)) (node (lf 82814444134824463330082835) (lf 1531963) (lf 139104396091597) (lf 100066161770526)) (node (lf 157232243326990) (lf 1745097) (lf 8120901689) (lf 119859250413626)) (node (lf 11879653513) (lf 132505178546321) (lf 3506479) (lf 16913309820))) (node (node (lf 5033517067) (lf 132504104607913) (lf 1941733) (lf 100065222246416)) (node (lf 10256632912558071889926) (lf 35738222026797) (lf 132507192107241) (lf 12214255651)) (node (lf 105563720745104) (lf 14027399367) (lf 1949918) (lf 12885737536)) (node (lf 129205167038635) (lf 14564368595) (lf 3522881) (lf 129205167038635))) (node (node (lf 112711552868493) (lf 6863008549520194945170) (lf 132506789159081) (lf 100065759117336)) (node (lf 85232590957988797898440714) (lf 103916399599773) (lf 134706483585203) (lf 16241680498)) (node (lf 1482915) (lf 129206375243915) (lf 3260681) (lf 16241279043)) (node (lf 12684992683) (lf 66526963769429) (lf 3178841) (lf 12684992683)))) (node (node (node (lf 1335443) (lf 131403384971431) (lf 122060489179290) (lf 3391851)) (node (lf 783713206245908614) (lf 12282380454) (lf 1071985919098699946) (lf 119857237147676)) (node (lf 8043618171440365453450) (lf 12953551024) (lf 9298262528114529304756) (lf 119858981978166)) (node (lf 819747502366670982) (lf 183623811121166) (lf 3260709) (lf 16241279072))) (node (node (lf 84122371432583) (lf 97318524526737) (lf 14967070879) (lf 3219847)) (node (lf 14161240211) (lf 1414163272302936090) (lf 8855504637150434525356) (lf 13087522846)) (node (lf 10671595673) (lf 1026937276964864194) (lf 16712106216) (lf 12483084346)) (node (lf 1400875) (lf 131955422724240) (lf 3359035) (lf 16643981414))) (node (node (lf 11476787339) (lf 1466419) (lf 6913024071) (lf 13087408144)) (node (lf 14563877013) (lf 35738221977629) (lf 132507057856689) (lf 12886237248)) (node (lf 352291) (lf 15638077641) (lf 3227907) (lf 136352327729216)) (node (lf 129204361715851) (lf 14564368533) (lf 3227973) (lf 129204361715851))) (node (node (lf 25840603766799) (lf 3825639475) (lf 1925227) (lf 119856968712216)) (node (lf 120407194837147) (lf 139101174472885) (lf 134156727763122) (lf 16912769148)) (node (lf 1482925) (lf 1053954476615417994) (lf 3424531) (lf 16912449603)) (node (lf 11879686285) (lf 66526963769369) (lf 3391835) (lf 11879686285)))) (node (node (node (lf 2617319431) (lf 1071953480082833550) (lf 6510305357) (lf 3285391)) (node (lf 11879456905) (lf 1499302) (lf 110016824868412175078228012) (lf 10469818396)) (node (lf 4093878299) (lf 680003) (lf 991287) (lf 12214648886)) (node (lf 3825541159) (lf 6510223433) (lf 3211559) (lf 1876070))) (node (node (lf 110511187435657) (lf 132503030849705) (lf 1053967672365564066) (lf 3506557)) (node (lf 86321931657363) (lf 103916399583387) (lf 16175194287) (lf 15369224222)) (node (lf 12953313433) (lf 12027736542807803314182) (lf 1711436585663037500) (lf 136351925076026)) (node (lf 32438747488267) (lf 14698586323) (lf 3522875) (lf 136355146301546))) (node (node (lf 13624500363) (lf 102816619602099) (lf 1908841) (lf 128652524994576)) (node (lf 32437673631771) (lf 68723839311901) (lf 1085498367919390896) (lf 14631067738)) (node (lf 1466531) (lf 8560262142083443769480) (lf 3350935) (lf 786499)) (node (lf 8633913990596238000266) (lf 14967054535) (lf 3162439) (lf 8633913990596238000266))) (node (node (lf 2080497671) (lf 4094074901) (lf 1630362445917470762) (lf 131951596797976)) (node (lf 120409073885339) (lf 139100905971869) (lf 112434676543674628493180980) (lf 119858445107246)) (node (lf 1368103) (lf 893005) (lf 3522841) (lf 15369715802)) (node (lf 15906218125) (lf 16711885001) (lf 3375457) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c023e7c3c307c5 0x1bea3e8c65b045a 0x194a37dc22d0466 0x1bee37d864d0456) (w 0x1eca3e9c3a10725 0x1f5e3e287d58a3a 0x1c9a3ecc355066d 0x190c30647db8a4a)) (q (w 0x1f7632185848c1b 0x11843cc47df8b8e 0xfdc33d47e18f22 0x1f9632185c68fc7) (w 0x19fa3f3c7df0621 0x1fa63e2879507ee 0x1cfc3f5c0ed0255 0x19ea3f6c7890d92))) (q (q (w 0x14743cc47ef8a3a 0x159c2e747f18f22 0x1edc3f187908fe7 0xc4c2b285cc8fc7) (w 0x18cc31847f58b1a 0x1fde07687308c63 0xcda3fcc3550811 0x190c2d444018802)) (q (w 0x1ff63ee85fe8ff7 0x1b223edc51d0fb5 0x147c38f47ff8a3a 0x10f23edc7db0f6e) (w 0x190c2db47fd8ffa 0x1972400c5ff0b6f 0x1662401c7b30756 0xca40b485db0bfa)))) (q (q (q (w 0x201e3fe812a900b 0x16a2404c51d0f21 0x14743d847e58fca 0xf0c209480b8f7e) (w 0x1f661c187d8901b 0x163a407c6430c41 0x18bc30d458f8ace 0x127e194849f0bae)) (q (w 0x8822bac6090ae9 0x6dc163481183aa 0x4b410480db1027 0x16a62b485850b52) (w 0x123a40ac191053d 0x1fec310481789d6 0x206e11583129033 0x20763c284230d45))) (q (q (w 0x207e2d686250b15 0x208639b851d0e7d 0x10f2411c17f0541 0x14743a748258756) (w 0x4b2414c757104f 0x704104482b81da 0x57c136801a905b 0x20c628e8780905f)) (q (w 0x9742c886350b65 0x9c02245b382d2 0x20d601781949067 0x124a41bc34f0685) (w 0x129c41cc21d00b2 0x4b241dc1cb0472 0x334097483d903e 0x21062db85c6907f))))) (q (q (q (q (w 0x210e169830f0566 0x136a422c1450e91 0x16b410548478946 0x4bc2c588498ac6) (w 0x2136201853a9097 0x123a427c50109ed 0x1f7c09748518946 0xb9c3a048538622)) (q (w 0xbcc39548558eb2 0x181a42ac85505fa 0x21662e688578c12 0x17a22f3c6250bcd) (w 0x216e2d785e98c12 0x17d242ec20b072e 0x15942de45f58c86 0x218631e85b890bf))) (q (q (w 0x217c2fc48638b0e 0x1d7436f801a90bf 0x1bdc3bc801a8dbf 0x1d1436b801a8ef3) (w 0x1b8c3b0801a8daf 0x1cb436a801a8dc7 0xff61fe84008dab 0x172a200c5630b59)) (q (w 0x4408945ad9092 0x640874113822a 0xc942094115802a 0x11442a1472d8646) (w 0x203c2c24849889e 0x13342b386288b0b 0x1b4400d45cf8b9e 0x159c2d846d18e2a)))) (q (q (q (w 0x21960e4821c8b63 0x163231dc63d0c75 0x100c29c45658aca 0x174e2e983288b1b) (w 0x219e22784510a89 0x1bde3d786f702f9 0x1ebe357851f0d91 0x157e0b4855f0b35)) (q (w 0xb0a2cdc5010a71 0x17fa434c2c500b6 0xa82435c20b0ff6 0x4d2436c15b02be) (w 0x21c6082886f811a 0x21ce190832507d5 0x17fc2b485e3072d 0x1d5c28d87548ad3))) (q (q (w 0x1c4428f875690eb 0x1c6428f879890ef 0x90e121831690f3 0xc4243dc50109e9) (w 0x190c2f1487d8b5a 0x17da440c5ff10ff 0x179c2c548838c7a 0x182443c397110b)) (q (w 0xb4435448898226 0xb4434f488b85a6 0xb4439e488d8e6e 0x1fd4097488f8d4a) (w 0x1b3437e801a8feb 0x21cc436801a8d9b 0x224614180c490db 0x224e34c80e10ef5)))))) (q (q (q (q (q (w 0x2256225845109e5 0x65244bc1d30439 0xd5c23a419582b6 0x1a7a44cc4df09ba) (w 0x226e39b86c101be 0x2276171825f0585 0x227e22684510a6d 0x1382450c2670535)) (q (w 0x188a451c35506b2 0x229e26688a58ac6 0x1a643cd84270ef5 0x7bc0fe84929153) (w 0x113c1c484ba9157 0x18563218614915b 0x190e16a81c1056d 0x1e02457c2290625))) (q (q (w 0x12e2458c7170306 0x18d42a844b9889e 0x22ce0b480070b22 0x8320ddc1bb0386) (w 0x1f9418848b58382 0x8a416987e58412 0xa5e12b8296916f 0x15462a98551000d)) (q (w 0x16e42a9c63d0b55 0x210642082b69173 0xc5a0c9c15b0325 0x22f612788bb860e) (w 0x1c2a45fc17102e6 0x16fa460c73f0382 0x112c22045678ace 0x16dc31c444182c2)))) (q (q (q (w 0x16c02e84968b7f 0x15c02c84968c73 0x231625184909187 0x172a2f1c80f0bc5) (w 0xc4c2b1c6230ac6 0x231e2518542901f 0x872464c3d50a29 0x151a465c1ef03ea)) (q (w 0x70424048cd85ee 0x234631e8616919f 0x158416585b9056d 0x16e624c85488ac3) (w 0x822469c5670565 0x154c30b48199032 0x185e27087528aa7 0x8ac38382290cc1))) (q (q (w 0xf0c20d48d58402 0x235e24d84ca8837 0xfaa46cc2d50d21 0x6c423a48db805e) (w 0x14ea23ac4db09be 0x206426548dd88be 0x19d4336801a91bf 0x19d6260843e8cdb)) (q (w 0xa820b5c16b0035 0x9a416448e184d2 0x239617282c691c7 0xcda21fc44b087d) (w 0x189a020c1750082 0xf0c1f246278c12 0x23a61b5841691cf 0x14d2475c3fd07d1))))) (q (q (q (q (w 0x13e2476c47107fe 0x98414d48ef84d2 0x18f631e858691e3 0x150a431c863056d) (w 0x1741bb48f383fa 0x145247ac4150826 0x137247bc28509de 0x18f42fb48f9849e)) (q (w 0xa1414482c28bef 0x1ff63fe812c8c7b 0x123a47dc0790746 0x189c30348fd8952) (w 0x189e13484f48c0f 0x23fe23183a9098d 0xe4a480c3c30dfd 0x14e2481c43d1102))) (q (q (w 0x131a482c50307f6 0x76447149078742 0x1c2c28e87049213 0x10f2486c9051217) (w 0x6a40ca490f873e 0x244e28e870a9223 0xca248ac18f053d 0x76441745dd8bba)) (q (w 0x117c1f6853a922f 0x246e017829e9233 0x1c3248ec3a10995 0xcdc254891f8842) (w 0x1c0438186fd121a 0x1bfc21a84129243 0x243419b83851242 0x10f2486c7030dfa)))) (q (q (q (w 0x131c31186250c0a 0x243449089008c47 0x141413184f49203 0x175e2eb8328921b) (w 0x248637e834307d5 0x1be449088db053d 0x150a490c7050a4a 0x3b415c49238a02)) (q (w 0x249e134829a924b 0xa6a494c2570535 0x108437f492b84d6 0x1c32496c701086a) (w 0x2484480892d1246 0x24860d684729203 0x176c194492d853e 0x24be1b584128bb7))) (q (q (w 0x13cc27c82850a31 0x1c1448089129263 0x244e25e854e9203 0x10f2499c4350a9d) (w 0xfec1f245698ad2 0x17e630485f8926b 0xad2304c4bd08e9 0x150c38648019002)) (q (w 0x17a41cb470d8842 0x24e603c812c926f 0xc4a49dc339072d 0x221c096493d8546) (w 0x11024a0c079127f 0x6ac4194441864e 0x224605988909067 0x9ca21fc161087d))))))) (q (q (q (q (q (q (w 0x56c0cc427382be 0x145622885148333 0x9c228bc4510a2d 0xc941e5427182be) (w 0x76e0ae81da8797 0x7720efc15d03bd 0xc8c1ba41dd82ba 0x65e0ad819686eb)) (q (w 0x144a1a1c3210685 0x57c137451388a2 0x1466228851884df 0xdda25bc44f096d) (w 0xc8c1b943778646 0xde6191837886e7 0x11ca3ecc3230fb1 0x113c25d4473889a))) (q (q (w 0x12d622784b48977 0x232220dc4350835 0x58433a48c988a2 0x23de22888f68ceb) (w 0x20d20e2c1570389 0x112427f483582b6 0xcfe18d833e89ff 0x11a21b4c31d06d1)) (q (w 0x112427e4469888a 0x9760ac825c89fb 0x12820c3c155030d 0x111c24e44a1888e) (w 0xc7e18f83bc893b 0x20ea0c4c1550311 0xc8441b43bd897e 0x20de21c83e88643)))) (q (q (q (w 0x6ea2d9c1590b65 0x156c00341bb82ae 0x15762ae80068ab7 0x1a2aac555000d) (w 0x156400345578aae 0x2be2bb80ae800f 0x5a22acc59102d1 0x16540b445778b26)) (q (w 0x164e2cb81688b23 0xca20b4c59902d1 0x176419445958baa 0x2be31980ae8653) (w 0x15fa2b9c6250ae5 0x18d42ef457f8ba2 0x15e631a85788b2f 0x15522ccc6350b39))) (q (q (w 0x18dc2bb45558c6e 0x165631b85948aef 0x155a2b6c62f0ad9 0x18bc2c845578c5e) (w 0x167631785d68b23 0x1a2b7c61f0add 0x187c2c940078c3e 0xca630f83288b27)) (q (w 0x176a2adc5fd0ab5 0x17142d145d18bfa 0x170e2e285c28b47 0x6a2aec5c50ab9) (w 0x5bc00d415b82b6 0x5860b0801a82df 0x6a0aec15d0035 0x5b400d415f82be))))) (q (q (q (q (w 0x171636c801a82db 0x6a2eac6ad0035 0x1bbc00d45d78dce 0x176e375801a8bb3) (w 0x6a2efc68b0035 0x1ba400d45fd8de6 0x6e325801a8c3f 0x5f2006c00d02f9)) (q (w 0x5c0be40138026 0x5f636d817c802f 0x19d2312c327087d 0xf4447b462f8896) (w 0x58619381608c67 0x5f22e2c3190b89 0x1adc2ea417d8ec6 0x175e3b385d68bab))) (q (q (w 0x176a2ecc7710bb1 0x1a542ef45db8eda 0x17f63ba85fc8bbf 0x6a30fc7690c3d) (w 0x220c2f2401b8cae 0x18de21f84f28c6b 0x16fe15a85bf0a7d 0x57a325c0270329)) (q (w 0x77232bc013001a 0x7bc0ee467580b6 0x4405b82c9058a 0xc442b184ca8d17) (w 0x1ab60bf829e8d2b 0x1b6627a83d109f1 0xe6436dc8850259 0x13840fc84b88dcf)))) (q (q (q (w 0x17dc20746e989b6 0xb7616e855e8bef 0x4c00b800d0d99 0x1b6e36d83948d9b) (w 0x2c08b46eb80f2 0x1e41d286da8ddf 0x15223b1c0ed0de7 0x1fcc187476985d2)) (q (w 0x1c2429087049077 0x131c2f1839291ef 0x250e17985468bc7 0x18724a2c02b02b5) (w 0x24e224ec49d0ba2 0x126c263461d81be 0x25261b08412928f 0xa6a2e7c5cf0625))) (q (q (w 0xa242a4494b8172 0x253e1448514929b 0x15224a8c02d07d5 0x12824a7c543129e) (w 0x1b320f3c47d03ce 0xf6c2a7447d8e06 0x1b3614282c48943 0xd3e1a9834f09b5)) (q (w 0x254e26f835709b9 0x13ca4aac2630535 0x13d24abc5070782 0x256e13189598a12) (w 0x10ca4aec38506ed 0x123a219c59d0bf6 0x10f22fdc4a506d6 0x12f4423495f8742)))))) (q (q (q (q (q (w 0x258621a88e6908f 0x106a309c55f0c25 0xdc420b496381fa 0xdc420c4965821a) (w 0x224406c4967821a 0x25ae1b0839492d3 0x14624b6c2e9058d 0x205c463496f8512)) (q (w 0xf8a40bc4bd0946 0xd64423434f869e 0x12f4251834f06aa 0x211e05f80ba869f) (w 0x1a2a4b8c0b50535 0x73c163468b8172 0x14da4bac2e512e7 0x16940e2497789f6))) (q (q (w 0xd041f445918b22 0x25e625785428b4b 0x4d41f480751275 0x25f6235833692f7) (w 0x25fe1ff83fb066d 0x10162038405066d 0x14e24c0c46b0a75 0x12a419b49838a2e)) (q (w 0x261e169830e930b 0x240a4c4c2d30621 0xfb419c83dd1292 0x143429b4949886a) (w 0x23f61b588fc9317 0x263625582f10a91 0x263e28682ed0a8d 0x12a42a482bf0929)))) (q (q (q (w 0x9c2474c36b11d2 0x23a24c8c2c7016a 0x1f4a474c8fd0a9a 0xa823e9c3e30672) (w 0x143c29c48fd84ce 0xbac12f82c48a1f 0x12ac18085489327 0x265e236853a932b)) (q (w 0x1be425084bd1259 0x240438187050a4a 0x13bc29b492d86b2 0x1be41ff89010536) (w 0x242c49687050a4a 0x141429c46f991ee 0x24061e484f88e0b 0x1be448f89610dfd))) (q (q (w 0x14da37cc8f70e02 0x140429c8501125a 0x1be648588f70df2 0x12cc496c24b09c5) (w 0x266e48f87009333 0x12bc4cec4c30a9d 0x10fc27983db0e1a 0x1c0c37e897f0dfa)) (q (w 0x266c47b890b0a02 0x247a21fc7010df2 0x10fc48588f70b36 0x14cc31b443f8e02) (w 0xe14209470d8dfa 0x9444cc847c923f 0xe6c1d184e30c9a 0x10d44a483ea88fb))))) (q (q (q (q (w 0x18dc282847c8c9b 0x1c3432683a10e0e 0xf0c21a897f123e 0x242c47b87030dfa) (w 0x10fc37f86f90e02 0x10d448f897e88fb 0x9a416246378786 0x11f44b088f68c9b)) (q (w 0x251a21fc43f0dfe 0x18dc491447d8742 0x1be616c830e8c6f 0xc5a37ec4b10a89) (w 0x6c423946ff85ca 0x1c0e25283368e03 0x14e2383c1f303b5 0x11b40ca470d8a16))) (q (q (w 0x242e255854491ef 0x247e253824b09bd 0x157a4a3c6070995 0xc4c4a4c22f0462) (w 0x267e13b85b29337 0x13f62e8862d09f9 0x13ca316c3c707c9 0xfa24d0c3c10a06)) (q (w 0xa0413749a386a6 0x269e1e783ca934b 0x253e19984af129d 0x2094303c6070999) (w 0x143429c49a98756 0x26b628685469357 0x145a4d7c223062d 0x26ce29b89b187aa)))) (q (q (q (w 0x251e1d589471049 0x1ca303c6070879 0x117c26649b5870e 0x1ca4179868c936f) (w 0x1c7a4dcc4210846 0xfa24ddc7250a42 0x235a4dec87f1276 0x3a42ae49bf8ac6)) (q (w 0x89c2ac49c181ca 0x21044c44559844a 0xa94187484185a6 0x89c0b449c3859a) (w 0x4c36849c5844a 0xb1a4e3c71d002e 0x344e349c981fe 0xf541e784f2938f))) (q (q (w 0x273617982c69397 0x151a4e7c2390439 0x2b42d949d18502 0x41408086d0815b) (w 0x12441c2837493a7 0x22041ca49d5892e 0x271e38e89c69103 0x24024ebc26d0589)) (q (w 0x20be38a86d1105e 0x2766132850509e9 0x276e16380b50585 0x132a4eec0e10259) (w 0x70440c49df8932 0xe0c1d9481991ae 0x278e4d383e893c3 0x13e4279828504dd)))))))) (q (q (q (q (q (q (q (w 0x279e1a8834293cb 0xf144f4c3eb07ca 0x27b61e184f893d7 0xf0c279828509f1) (w 0x27c60f288b293df 0xf0c4f7826f09f1 0x8cc4df898893e7 0x27d625f821c937f)) (q (w 0x27de0ae815b0441 0xaca423c3c7108d 0x1c1c24749f99172 0x154c2404707892e) (w 0x27ee23985368aa7 0x6540b982730535 0x60445949fd853e 0xaf42a34181830a))) (q (q (w 0x8b432848b389ea 0x280644f87aa93ff 0x24f2501c2850a89 0x92437f493d8456) (w 0x268e1ac89a2940b 0x1c1a245c48b0825 0xb44f34707897a 0x12ea4f3c3eb07ca)) (q (w 0xac14f4a0783fa 0x832505c9fd1413 0xb2c3f249f993f2 0x283e20483e4941b) (w 0xa5a508c2291311 0x81c159829782fe 0x1e42509c5b10ace 0x124c3c14a158306)))) (q (q (q (w 0x1c0e4518702942f 0x150a50cc5010c4d 0xc944bf4a1b8952 0x14042798a1b143b) (w 0x286c22789229437 0x125a50dc5010a72 0x128250fc491070a 0x1922246c4f3091a)) (q (w 0x13ca510c07b0102 0x100c0a644a18942 0x2884051806d1447 0x14943884a2580ea) (w 0xe844544a278e9e 0x8243fd8621099a 0x1e42514ca270456 0xe3a515c7190a4a))) (q (q (w 0x117c20d8a2900da 0x11cc0d981b1144a 0xc944e58359066e 0x133220dc44d09e6) (w 0xe942664a2d8742 0x1884516865b145f 0x106c37d82090ff6 0x6c421f8a2508be)) (q (w 0xd6419b84730366 0x113427983251396 0x1c8c29287b28837 0x19e220dc41b144b) (w 0x100c38c8749127a 0x1fec2e38621145a 0x117c51286fb0412 0x10fc09a808700ea))))) (q (q (q (q (w 0x12842a684850836 0x245c15d8317091a 0x286c0db81d50582 0x5cc13781b1064a) (w 0x13cc05c835908e6 0xe84311441b89ea 0x12645128a2b090b 0x128650a8718891b)) (q (w 0xe84311c8810879 0x1d45128a2b1103 0xd841b7815f0062 0xfb41ee848d092a) (w 0x11cc0d9892108be 0xd6419b84f50172 0x113427983251396 0xf0c279436f8836))) (q (q (w 0xdbe1b785368837 0x1cec36280df0d45 0x24f61ed84f2891b 0x289250ac0cd0fe9) (w 0xc418b80751452 0x14dc22f89210362 0x195c06181270072 0x245c15d82c1039e)) (q (w 0x2e41928a1b13b2 0x13cc1ee840309ea 0x6dc1c58335076e 0xec41c48383092a) (w 0xdbc1aa89cb0836 0x9bc0b989fa8717 0xec41c5843e8763 0xd5449e854f0982)))) (q (q (q (w 0x13d427980b906de 0xdbc1ed891286df 0x8ac407436f89e6 0xec629286c08717) (w 0xdbc29c43dd8d5e 0x1ee4292872886df 0x245e1d08394901f 0x287c2488a07058d)) (q (w 0x27ee04086b2927b 0x1e9c009800d0bb1 0x8ec11a800c940f 0x8ec11a8a069453) (w 0x8ec11a8656945b 0x4c00686d49463 0x56c10d4a338e6a 0x5f4009800d02ba))) (q (q (w 0x86c02a8944946b 0x5c5194945843a 0x28de4ed89449467 0xb1a51ac0171469) (w 0x28e60e38a37946e 0x1afc00680130ba9 0x1b5a51dc6bf002e 0x1d340068013002e)) (q (w 0x28f60c882a08e9b 0x137427083890971 0x234047816e8713 0xb240f782c482df) (w 0x144e2a485128973 0x28fe21084230d51 0x290635383f70cd1 0x290e3c483f70ced)))))) (q (q (q (q (q (w 0xe4a522c4a309b9 0xd9c1ca4a4786ce 0x292e1e389e89493 0x278e46d802f13c5) (w 0x2752526c08f0269 0x21c4364a4f8982 0x4d2528c4390106 0x24c09a4a53805a)) (q (w 0x294e21c8a5294ab 0xcb419983cb141d 0x1a5c218878a941f 0x12f43124a3f947e) (w 0x293e0ea8a4e94af 0x22a2408c4c11021 0x126c36148a9947e 0x29661fb8946947f))) (q (q (w 0x634044c0890431 0xd644904a5b847a 0x14ea52ec5370a72 0x145c1ea832f1242) (w 0x3f420b4a5f94ba 0x7c01a4a6186e2 0xcb41db401f869a 0x14041e543b5876a)) (q (w 0x87c02b81de876f 0x298e276844083bf 0xc5a4e4c2f31391 0x8401a4a6585d2) (w 0x27421e8397069a 0x253446340218746 0x148436040358946 0x253602e810e869b)))) (q (q (q (w 0x25fa533c5210d8d 0xd343634a69895e 0x29b61d7833694d7 0xf2c1f4800b0685) (w 0x29c617f854694df 0x1ae223fc1c108fd 0x2e41394a738842 0x29de14284ef14eb)) (q (w 0xd5c23984d913e9 0x27d61b387c089b3 0xc5a53cc35d0145 0x153a53dc23505f6) (w 0x10c43434a7d8982 0xbe417a8a3a94ff 0x20e60eb88389503 0x2a0e12782491475))) (q (q (w 0x1c0a542c51d0d81 0x14ec1c4853707aa 0x6c40d6821e8e07 0x414080886c950f) (w 0x11b41c44a89826a 0xf8c1a9853a9517 0x225e046889687c7 0x271a2dcc5b90995)) (q (w 0x1c8a546c24f0492 0x144419b4a8f8742 0x18be193862e8a23 0x24824dac0531369) (w 0x10d43e74921889a 0x17ee25e85fa8f9f 0x7a548c4390269 0xeb44cc401f8342))))) (q (q (q (q (w 0x195e00b86568343 0x27a24ccc4bd1489 0x130441c4a458a9a 0xf8e1ff83e29073) (w 0x23d2475c00f11d5 0x2254498472d8e5a 0x112622484fc91eb 0xa7a27ec89f14b9)) (q (w 0x5c45454931835a 0x6060aa818094bb 0x25a4bdc43912f5 0xdd204ac0950012) (w 0x25e247849100be 0x2a2232bc17d0cad 0x1cd45194a898872 0x1b6428c84f48e6b))) (q (q (w 0x24005810e9467 0x2a2e2518722821f 0x199a377c0090ddd 0xe0c1ba4a938746) (w 0xcd42278096952b 0x9ca54cc44b152f 0xee44f44a9b816a 0x9cc0058194953b)) (q (w 0x113422784dc953f 0x2a8e1a183e89543 0x4d414d82851535 0x2a9627e829e9537) (w 0x1aea553c0f70e8d 0x17c0ed4aa98742 0x11a2555c491091e 0x6440ad46138c26)))) (q (q (q (w 0xa2429b4aad853e 0x2ac61d2865a955f 0x14dc559c2850535 0x124450f84ba956b) (w 0x27de00b89f6956f 0x8ec0be8a290026 0x5c2eb4ab9846a 0x8ec11a8a290026)) (q (w 0x4c00b85fc9577 0x21ca55ec7ab001a 0xd9c2074abf8872 0x120e1b384829583) (w 0x112561c3d107c9 0x19d41624ac586ba 0xb8c0bb889d0ceb 0x2b261278316958f))) (q (q (w 0x1bf2565c4b10a91 0xb0a37ec4b10a26 0x5c0b04acd83e6 0x2b3e225800d0026) (w 0x56a568c25f0cad 0x8d437f4ad3802e 0x2274107831695ab 0x164c2e04ad785c6)) (q (w 0x170611d83168b27 0x276c163805d0221 0x2b6e065855c95b3 0x2b1a56ec0ff082d) (w 0x91410e4ac795a2 0xbbc5684adf897e 0x1252570c2c9058e 0x93456844958882))))))) (q (q (q (q (q (q (w 0x9a41614ae3848e 0x2b9e568829a95cb 0x25242ee4ae9831e 0x144e289854495d7) (w 0x2bb600780150ba9 0xd561ab83550a75 0x12421abc4c1092d 0x1922577cab703f2)) (q (w 0x188446b4af1845a 0x2bd63ff86c095e7 0x11b44d9c9b30a75 0xa6c1348a6a95ef) (w 0x26c4561851695f3 0x2bee17682c49587 0x151a186c5ad0619 0x3430f48f391e6))) (q (q (w 0x187e3d080170026 0x28ba3d0c18b053d 0x162c4a088a508a6 0x1e41d2882b01da) (w 0x2bfe0e389da95fb 0x2c0600b800d02b9 0x137427084af0765 0x2c161c184e29607)) (q (w 0x2c1e2a284d70a6d 0x1e02584c5210bad 0x37c34b4b0b8a42 0x2c3e096882b161b) (w 0x1cf4588c5210e6d 0x7042a9882c9627 0x2c1e58383168aa7 0x56c29182991519)))) (q (q (q (w 0x34503824902fa 0x143432b80170026 0x2b2458384510a02 0x25da546c3170492) (w 0x148c503497788be 0x5c567865710f6 0xbdc17d85271402 0xa644e34ac9951a)) (q (w 0x5c006815b1592 0x149c50080130cae 0x2a3417b82fb02fa 0x6d454d8198938f) (w 0x100c005814b0086 0xd5419b83ad0126 0x23e4271854d097e 0x14ec2a085010a16))) (q (q (w 0x2c00c80110a6e 0x11b40ba82fd05d2 0x10e4e3824f151a 0x52a049c5010a6d) (w 0xbf44e3846d109a 0x108c3974199951a 0x1dea564c68f0e62 0x244f44b0786ce)) (q (w 0x5ac52983ea962b 0x5ae20b83cb162a 0x218415b85210e79 0x2c5622d839694a7) (w 0x294c2d585e5041a 0x1ec29086628bcb 0x148c3da45e58bca 0x2c4a2f2c5e50e3e))))) (q (q (q (q (w 0x1ec22f2c5e50382 0x17943de8a538a42 0x5ac06d81311536 0x278421f83b30656) (w 0x153425f839b06aa 0x150428588f909c6 0xba416581990a6e 0x10c1278a8d1332)) (q (w 0x5ae4e3846d0126 0x138c1aa83ad066d 0x5d454685410a16 0x6664e3846d049e) (w 0x14da2f2c0ed1619 0x1b8a586c9c708da 0x2c4e36f85df0846 0x54195854d0e5a))) (q (q (w 0x66447c800f064a 0xbf40b58b0d0a82 0x10c1278a8d1332 0xb0a021c9c708da) (w 0x12f4462416b85d2 0xcae29285d68333 0x1ed2462c4bf087d 0x26ec47cc5230a4a)) (q (w 0x271e292867a9377 0x1c7a546c5250f01 0x1b8a586c5210a46 0x2c5e0098017001a) (w 0x2c663e485230e4d 0x2c6428d851f0e49 0x1e5c28d87989633 0x1e1c28d87889637)))) (q (q (q (w 0x2c7e5248720963b 0x2c86104881f1055 0x175a58bc78f162d 0x1e7c0098017001a) (w 0x2c9628d87969647 0x212a503c017140d 0x1ac406680770306 0x212e33886510e6e)) (q (w 0x216e104885b0729 0x1a92593c0771641 0x1dc4154b298a36 0x2cb60e08b269657) (w 0x2cbe3de86630d8e 0x10d4598c3c30829 0x2cd604083989667 0xc424acc26512b1))) (q (q (w 0x12c0e24b378456 0x12ea0e2c2b3056a 0x68c2344b39871a 0x20409741a388aa) (w 0x1e5c28287989677 0x2acc38c85230a3e 0x114422685349567 0x235437d8752967b)) (q (w 0x2356008826e8df7 0x225c59fc8a11559 0xb6616c82dc912f 0x177216ec87f122d) (w 0x243a5a0c42d0852 0xd2c21e43f387e6 0x235a263c3a9098e 0x172c45288d78742)))))) (q (q (q (q (q (w 0xdfc24f490f8622 0x14fc1f9849c893f 0x17242e6863b10ae 0x2d0e0748550893b) (w 0x11ca121c2810485 0x14ea5a2c53906b2 0x12bc5a3c46d080a 0x2d2e06f82b49693)) (q (w 0x1f925a6c5010a8d 0xa3c0974b4f8102 0x2d0e0728b42851f 0x9ba5a8c2230415) (w 0x12f426f4b538172 0x8a403b830c96ab 0x16542f883f8861b 0x25de4bb853e96af))) (q (q (w 0x2d660f681f90925 0x243e169822b121d 0x137c27084b312f9 0xeb61d68a6c8967) (w 0x2ac4cf44b38966 0xe4a055c2b70566 0x17741b4833b073e 0x92c0a843938bc2)) (q (w 0x13f41428a5e92fb 0x2d6e49482b494db 0x3b418885c70b6e 0x24c1ac870096bb) (w 0x14345a247018b36 0xd9c42d498b9316 0x2d7e1408298968b 0x20aa4b5c96b0925)))) (q (q (q (w 0x9dc0564b618102 0x24061358900815b 0x832467c367119d 0x11541054b638d5a) (w 0x1c0e38184dc96cb 0x1d64114807b0411 0x1f34210878896cf 0x2dae01380d896d3)) (q (w 0xa7c0db817f0409 0x4b416580db058e 0x1fcc2d8858f0622 0x155c2c080ee840b) (w 0x4bc40f820c8aaf 0x207e0f982c68b03 0x14843db4b6d83fa 0x2dc623684e096df))) (q (q (w 0x214a2c9c59305c1 0x140c4484b7380ee 0x124a5bac53901b2 0x11b43814b77895a) (w 0xdee1bd833696f3 0x2dee27784f106dd 0x14ea5bec4050a71 0x2dda5bfc33708e2)) (q (w 0x8a45b94b81839e 0x2de61278b7896e7 0x2e0e1d183a10cc1 0x23925c2c3a30cb9) (w 0xa7a472c6ff03da 0xe8c21e4b879242 0x2d1603d8b449713 0x2e2e236825109c1))))) (q (q (q (q (w 0x29e25c6c2370439 0x2043574a7986aa 0x2e4636e8556971f 0x2c025c9c51b0f55) (w 0x9c2580c17d0026 0xbcc07c898f169a 0x49c2548072931f 0x7cc00880bf03ba)) (q (w 0x1ce5a6854904e2 0xf429c850b12d1 0x2fe59e89ab0cae 0x4425cac03d01b1) (w 0x15225cbc0170026 0x2c5a5ccc337095e 0x82a5cdc2f105da 0x2e7645782918522))) (q (q (w 0x2e7e12582510cad 0x1efa102c2290409 0x2b325d0c7c50946 0x22543d34acd85e2) (w 0x2e9611587949747 0x2642039c0730589 0xb0a4c8c17703e6 0x94426e46758cea)) (q (w 0x281a5d3c54d08da 0xbc44b94a078f4e 0x207e178881e92e7 0x2ea6114807b0fc9) (w 0x2e9a5d5c2f11595 0x12240ee4b499692 0x18cc40f841900be 0x3fc2a382c50a92)))) (q (q (q (w 0x138240fc9c905e6 0x12244ae4ba788de 0x8ac48e405f80be 0x133448c843c8913) (w 0x172c2e688a510ae 0x4c0ad82989233 0x108438b491d801a 0x10843c0495d8e52)) (q (w 0x14945d7c7b9175b 0x2ec6515895d92ba 0x2ece099814f01fe 0xfc04f84b308e5) (w 0x4445ba8503002a 0x153416189db04e2 0x4cc0bc817102ee 0xd0a5bac5390286))) (q (q (w 0x1a2c04c83e714f2 0x7b40f881110016 0x50c0998b7500b6 0x1b9a53cc84d0806) (w 0x2c40624b7586ce 0x2ed6197803f01b2 0x2ede05883d90189 0x2845dcc4df08e5)) (q (w 0x7d40fe8bb501b2 0x21340b8854d14f2 0x50c2018539176e 0x13b424b4a7982ee) (w 0xb0c4ed8ad904e2 0x27c5dc42718a9a 0x15345da80d90142 0x7f40a1817102ee))))))))) (q (q (q (q (q (q (q (q (w 0x2edc09981cf04e2 0x14e453c81770286 0x10d45d98403109a 0x1f1c2108784813f) (w 0x1fec31084cd0143 0x10fc5c186fb0412 0x199c21086588267 0x276e210874684e3)) (q (w 0x824138822916ce 0xf9a53cc5eb0b62 0x145c2778a791276 0x137c1cd83b30666) (w 0x28842a6813308d6 0x117c201843f036e 0x100c42685391456 0xb140f681f3086a))) (q (q (w 0x5dc09b82ef058e 0x10e40a7409f813e 0x224204fc09f0a2f 0x50c45443d987b2) (w 0x27e04f893b886a 0x1f1a539ca730d95 0x1e1253cc6a305be 0x206a5b3c6a301c2)) (q (w 0x149432e485990b2 0xbac3664bb38c9e 0x842b785f285d7 0x179c2ff83f90336) (w 0xf341a386570ae6 0x2504161858b0fba 0x36c090812d11f6 0x6cc06c40218746)))) (q (q (q (w 0xb2416386570246 0x8a4068863d0042 0x4b406d82ea8043 0x16bc23685651602) (w 0x840db82090266 0x149c1388a730452 0x100c29c8b3d1442 0x10fc09b884d08be)) (q (w 0x82a010c09f144e 0x16c42c788af051e 0x8204fc2290fe6 0x8628b8a2b086a) (w 0x22a2099c34307cd 0x24ec010428f886a 0xbae28f86648043 0x145e3c4851f0e2d))) (q (q (w 0x164a010c0210fb5 0x148c3d2456f83ca 0xd1c1fc85f30652 0x10f418e837d079a) (w 0x17ac3058395072e 0xb1a31ec3a3013e 0x2bb2039c2f300e6 0x16bc19b8565025a)) (q (w 0x1bec426820908e2 0x2c040db84a30952 0x263c56682c30cea 0x142c03980db01f2) (w 0x288417985470a92 0x10e44d58b3d029e 0x1ce010843f0806 0x2e82219c77d0865))))) (q (q (q (q (w 0xd1c21983670a3e 0x122418e837d079a 0x18a41ca8397087a 0xe8c04f85eb0c16) (w 0x152417584990a7a 0x2c7c2448a8a879b 0x11c624c85eb0c52 0x82415582a70add)) (q (w 0x1fcc2d888af0622 0xe8c11484710adf 0x1b3c32787170e4e 0x152429e83cd0e36) (w 0xbcc40f87af10ee 0xabc0a78a210236 0x840398439087e 0x16a42e340739456))) (q (q (w 0x16a64c88acc879b 0x44458080b11729 0x2fc43482c3058a 0x2c620189ab086a) (w 0x100c2cd85a90a91 0x1a4421187468b53 0x21242d480b08d9b 0x1b3e46e84cc8b53)) (q (w 0x8ac18885cb114a 0x148c3e147278742 0x2e5c164481f8e46 0x148c3aa48699602) (w 0x11b440f87270e22 0x2fc2cd8869109a 0x26ac2d482cb05e2 0x50c21a84031092)))) (q (q (q (w 0xa4440d40bf827a 0x2c45d587950456 0x162c20087190f1e 0x224c09687dd0b8e) (w 0x2e92058c6bb086a 0xb2c5cd83111692 0x171c3b0878f0162 0x10d4449812d0fba)) (q (w 0x1d2435d80810d76 0x2c609e8143017e 0x177205fc3cd0625 0x1a9a09ec42f0856) (w 0x108c3c442918a3e 0x10d4148851f079b 0x1c5c211868c8857 0x285a215c4350856))) (q (q (w 0xd84206849908f2 0x229409689170912 0x172c0db87dd10fe 0x8ac18887e50b8e) (w 0x1a9a217c0810a9a 0x10ac43c4479879a 0x8403981430162 0x2dac0ca4021887e)) (q (w 0xa7c0d684030182 0x20d41f34073909a 0x6b403983cb0163 0x21340a78269053e) (w 0x10e421a829b0806 0x652039c0211142 0x6b41ec80d9006e 0x100c4268539053e)))))) (q (q (q (q (q (w 0x8403981430536 0x17fc1f9813c80e7 0x4b415587dd0abe 0xb5c16d811f017e) (w 0x4f2060c0810596 0x29406e80230aba 0x215c096820b07e6 0x171c2e687dd0ff6)) (q (w 0x204060831110a6 0x3760bf820c8183 0x4b4052840d1721 0x943f287dd009e) (w 0xc4c3fa82cb0b8e 0x10f418d852f017e 0x17ac3058397072a 0x9c41d18229040a))) (q (q (w 0x10e45108435055e 0x10d45b48a85087e 0x13e08d87f10872 0xf9c197802f0685) (w 0x97c31988c90a2a 0x249c2a3829b053e 0x8a42b740bf85e6 0x8405f804e840b)) (q (w 0x13e21c814f00e6 0x20a205fc339126d 0x1a9a027c073009e 0x11e43cc42d78846) (w 0xd0c1e983e685b7 0xff41d780d9066e 0x2c4c0d6801509c2 0x99c01e8915053e)))) (q (q (q (w 0x2eac4a7829b15a2 0x304111822b0f0a 0x1df436e875b0d2e 0x10d442489270a9a) (w 0xf42118b28807b 0xb6c4938b25124e 0x1b1a01ec43f086a 0x1b2449380c18a36)) (q (w 0x10e4039828f007a 0xf602781430042 0x1d5c28d89270ea9 0x860108073007a) (w 0x2b2a01ec4210e51 0x22e415a404f8602 0x1ab410540738416 0x182a1e9c5b105b7))) (q (q (w 0xe8c08d843d040a 0x1b4c0948651029e 0x1d02215c0810e66 0x344210863d0b36) (w 0x16ba28ac5270e5e 0x29dc10583e7017e 0xa7c14d853902fe 0x10d420185150e1e)) (q (w 0x1cea05fc3a30452 0x1ce42958817099a 0xce41b0836707ce 0x146c1cb83950e7a) (w 0x8141f685eb0c52 0x1cfc21087410856 0x194411483a3017e 0x10d436987330e5e))))) (q (q (q (q (w 0x10e40a7811b1442 0x10042e38b9c817f 0x1e14169842e840b 0xa54186442b8f16) (w 0x1e2c1698b730526 0x81439442938e2e 0x2d84210858b0fba 0x18f2102c2290526)) (q (w 0x25aa149c5270b36 0x1c840db85e708e2 0x2cb4590858b0b1e 0x814149871716c2) (w 0x3442a682290746 0x10e451084351766 0x6b405842938806 0x213429c829f14ee))) (q (q (w 0x100c14980b18536 0xfbc2194293887e 0xfcc21e837d052b 0x27c2f5860b072a) (w 0xe8c3c487170eb6 0x7c2b68570813f 0x26c105838100c6 0x6e42b98401013a)) (q (w 0x2c8447d858b037e 0x14f404f80ed16c2 0x7e11483a3040a 0x10d400f82eb0c9d) (w 0xb6a00fc4391442 0x10f2031c58b0802 0x10b442b849d0a52 0x17340dc81c10852)))) (q (q (q (w 0xb4c50888b7098a 0x1df41d1878b0856 0xe0414a409d8eb6 0x27e04d83f3087a) (w 0x162c3ee85730bfe 0x27a0dcc75b0746 0x1d6c1d1857510ae 0xc441588208813f)) (q (w 0x4b404f85cd0b5e 0x1e2404e853d0372 0x18c5b0409d8452 0x276114809d00c7) (w 0x27e332851d0cb9 0x2fc149801f013a 0x10fc510843501a2 0x10e40a7811b0042))) (q (q (w 0x5fc14f84a0803f 0x8a42c584010416 0x1cc43bd865b16c2 0x8421f8a21003e) (w 0x1cda00fc4350872 0x80c15b409d8a4a 0x2fe2e685bd0622 0xf6447b803701b1)) (q (w 0x149438b829b053e 0x1e1442685390f02 0x100c34b82d1085e 0x149434f411b886a) (w 0xd0a0a7c4230d1a 0x3641f3803f006e 0xa6c29c83d914ee 0x10fc201811b029e))))))) (q (q (q (q (q (q (w 0xa9c2af813c806f 0xc441878225044e 0x1d6c34b83f305a2 0x171c3c4877d0dba) (w 0x20458787dd0bfe 0xa44346403f886a 0x17420a7c4230237 0x6e61f9841f083a)) (q (w 0x271415382cd061d 0x1a6c34486a70372 0xb445ad41b98d26 0x3b40a782db0372) (w 0x171c2ff8037007e 0x162c3ee88610802 0x2b240408b0f0b0e 0x50c21a8021087e))) (q (q (w 0xa6c38c4037803e 0xad412b830f051a 0x161c3ee88610b8e 0x1a644498b6105a2) (w 0x50c01b87310ef6 0x10d4010843f003e 0xec405886ae803f 0x7c57a84390806)) (q (w 0xfe200fc4390042 0x107419485f3104e 0x1d0c3a588fb068e 0xe541b183a31282) (w 0x1d2406886530746 0x10d43a384390d66 0x50c2118690806f 0x3b42c585e7006e)))) (q (q (q (w 0x1acc4fd87471056 0x10d400f87490e56 0x7e010843f0872 0x861f6843b0d9d) (w 0x99433a40378c52 0x240058110807f 0x2db40e784908163 0x2b4457d41118a9a)) (q (w 0x195c434414f8026 0x6d423687b28373 0x195a0dfc17f0306 0x278426f4203850a) (w 0xc8c20c420592a6 0x2c08c428d864a 0x24c429d42918012 0xa5632b891c8527))) (q (q (w 0x33a153c8c10f7d 0xc7437342b18af6 0x153448f42db8636 0xc3613e853e85d7) (w 0xa5e15982970419 0x27521a3c02711ed 0x18844db43638a9a 0x3400b85de8703)) (q (w 0x5c2ed43b18026 0x177220cc013001a 0x6ac325442b883a 0x11c62108782885f) (w 0x12a45be449d8f82 0x2aaa250c89f0a82 0x14562a6849103de 0x147e2798b5309e9))))) (q (q (q (q (w 0x166c25084410a29 0xc8c38344a18806 0x1522294c327002a 0x1c345bf456d8a2a) (w 0x137c12586528adf 0x15c62a6839b0746 0x1d1a2b9c5050a6d 0x704492457b886a)) (q (w 0x1d4c25885708b53 0x7b458045718742 0x832325c1b10c7b 0x4fc00f46898102) (w 0x1a6e06f812c8d27 0x1bca367c85f081d 0x11ca369c36701c2 0x24c203851f02e6))) (q (q (w 0x101e021859b0a02 0x1b0c35080810d35 0x20458747078e72 0x1f6a393c72f0d72) (w 0x7c4dd8625080e 0x92432b8674880f 0x92401f8733849e 0xfe174886714ca)) (q (w 0x26ec01f87010fb5 0xfe203801f14ca 0x4b4203caf10d89 0x1ce62d8858f0416) (w 0x190a3a1c28909e9 0x1f3435386c901be 0xfc14746438e7e 0x1c9a01fc01f028a)))) (q (q (q (w 0x7043dd474b93ba 0x206433048178e76 0x197e328865f0cce 0x19863a0882b0d95) (w 0x1ba240fc145051d 0xcc419a844d0766 0x1ba64248656866b 0x1a8421184350f05)) (q (w 0x5f400b829490a7 0x217e4b4829a852b 0x6ac581832f1146 0x5140a4829f035a) (w 0xc5c17d82f7052a 0xfc00f854d1542 0xa6c142854690d3 0x93c14d86e910ef))) (q (q (w 0xfc43483150492 0x70446946e9803e 0x21a621e8ac90c16 0x217c059895704e5) (w 0x189443483ed01b2 0xa7c12b82950356 0x2e0c21a829b1092 0x5140a486e910a6)) (q (w 0xbec165843f007e 0x952434c01f05ee 0x152243cc17302ee 0x228e12a889383f2) (w 0x524374829f0352 0x7c01f8869062e 0xa7c1a380d88dd3 0xecc19988910806)))))) (q (q (q (q (q (w 0x7f426f84dd12a6 0xa6c52e8281052a 0x51418b854d1542 0x1ba400f803f0292) (w 0x5c40fe8898868f 0xd1c14d8281060e 0x5142a68aa10dd2 0xd1e00f803f062e)) (q (w 0x163219ac54d0669 0x1cf21d9c29b050a 0x2184321851b165e 0x2c740bf820b0b56) (w 0xecc21a8955053e 0x4fc21f8a2110a6 0x93c19a8295028a 0x5241a382230492))) (q (q (w 0xcd6374801f007e 0x12321a3c0810d61 0x52400f43b391ae 0x1b2c40c86c48b57) (w 0x70414b46438d62 0x162c200858710c2 0x21a60e089f8852f 0x5fc43489ff0e75)) (q (w 0x288414d829f04ae 0x1d04579873a9123 0x5fc10588690ff6 0x224414d829f04ae) (w 0x1aa2448ca211706 0x26c09683b3023a 0x1fec2ba85650c42 0xa7c0bf820b0b5e)))) (q (q (q (w 0xc5c111865f0c86 0x288442988910596 0x16ac5c18145027e 0xfc21f86e9066a) (w 0x97c33a409b803e 0x299443382490e66 0x7e43b4411d85d2 0xa7c0d48ad1066b)) (q (w 0xba453288670536 0x26e04d801f007e 0x207a1d9c4350f01 0x20b204dc01f0136) (w 0xa5c20082cb135e 0x187435d42978b16 0xa5c0a2813f0d32 0x15d60a4865b00f6))) (q (q (w 0xe241718931162d 0x16ae2a686ff062e 0x9241278ac7162d 0x15d4398811d0b56) (w 0x1e4c3c7801f087e 0x15d621a877a823b 0x1aec0a4865b0da6 0x1e540a2813f0d32)) (q (w 0xfc04d8793023a 0x113c28a403f803e 0x47602187da8137 0x153425382051155) (w 0x51408e828e840b 0x8b401045ab803e 0x145a08dc6470236 0x46c211875d0942))))) (q (q (q (q (w 0x22942ff843d103a 0x10d421f858b0fba 0x2c3c3a5868e8237 0xfc1ee811b0943) (w 0x10fc09f8a21028a 0x10d400f81491706 0x46e00f83170b56 0x162c45285b91039)) (q (w 0x10d41ee84a10a2f 0x10fc09f8a21028a 0xc5411181491706 0x46e2d5811b003e) (w 0xc5606f83610de5 0x7c0a2811b051d 0xc5400d411b9456 0x4c1d884970bb6))) (q (q (w 0x113c580800d002e 0x1cd451d8acf1556 0x100c4cb401b8a9a 0x153454b81b8862b) (w 0x2a5c58041b9959e 0xec6567854d06c6 0xb8c17284350371 0x2d642088ad88b73)) (q (w 0x52412a8975039e 0x51409f85b9062e 0x46c00f803f0a9a 0x51445444118b56) (w 0x10d408d801f05d2 0x6dc24c88de8b73 0x36c5b3896d0a92 0x1ebc4548517025a)))) (q (q (q (w 0x28ba2edca211706 0x27742c588a50fc2 0x1e5434c865b0ef6 0x51442685db0d76) (w 0x10d418b82231442 0x5242dc83170362 0x46c2d584110d26 0xa5208dc01f087e)) (q (w 0x8162a68aa1040a 0x7d4567809b0cad 0x52414d8281040a 0x26e00f803f0236) (w 0x191a102c2810535 0x1234116865101be 0x6c17d88a88823 0x52421a829b0502))) (q (q (w 0x46c09f809b028a 0x151200dc01f007e 0x92425188490406 0xfc14d88a91146) (w 0x6c18b8149028a 0x6e21a801f0236 0x113c24882bb0535 0xb8c1728295159e)) (q (w 0x2b645ac409b8a9a 0xa6c12f81b9039e 0x26c18b89330a9a 0x153400d8145027e) (w 0x6e00f811b007e 0x26e32384230cb1 0x82c2d785650941 0x2bd404d881d045a)))))))) (q (q (q (q (q (q (q (w 0x1f4457e409b9442 0x1e5432d877b0f22 0x266404d87310d76 0x6b44268145060e) (w 0xfc14f817f0352 0x4fc0a4817102e6 0x7c08d843f0036 0x6a414f41b9886a)) (q (w 0x6e42d5c317091b 0x6e600f811b0036 0xff44f0832f10bd 0x125c50f84e10646) (w 0x299418b82bb156e 0x6a40d681ab0882 0x153414d829f04d2 0x5140a4817502e2))) (q (q (w 0xfc08d801b0372 0xbdc14a401b803e 0x92418b401f85f6 0x19c45b0866a807f) (w 0x271c337411b8cee 0x4c00686de8373 0x2b8c14d4323802e 0x52a2dcc3170296)) (q (w 0xa522edc31704a6 0x1e8c20c461d90ce 0x29042118a428833 0x1c9c1b387068c87) (w 0x220421e860b0b1e 0x2072323c81d0742 0x20425085170742 0xc5c2dc8223086a)))) (q (q (q (w 0x2124100801b0bb6 0x16e649884e08a2f 0xe6c1d0881d049e 0x12843ee85ff087a) (w 0x7c174854d0102 0x190c21a88490a2e 0x145e21a82010036 0x91c12689ad0529)) (q (w 0x194642483170296 0x298c2b680810c8d 0xa6c14f84fd0a82 0xba400f829307da) (w 0x212428b80430ca2 0x145e100801b086a 0x12642a285090181 0x10f430288a50996))) (q (q (w 0x30600d866b07ee 0x28ec06086510d91 0x88c5548247049a 0x176c18b86c50296) (w 0x145c57a40c18036 0x1b1c49880928a83 0x7c2a086c10a42 0x80428b86bf0182)) (q (w 0x24e3bf8322803f 0x46c5b083f70e7d 0xbf444940c19486 0x21dc17e861c8237) (w 0x46e17e83170236 0x14ec2a489df0fd1 0x6c45c1843d07da 0x182c314811b049e))))) (q (q (q (q (w 0x51c1118a2107a6 0xbf4100801b062e 0x25cc3a8401f803e 0x1d1c41583670e56) (w 0x4b41ca80db086a 0x182c2ff858f10fe 0xc8e290874e8237 0xe8430b45178eaa)) (q (w 0x145a2a0c54d0736 0xfdc2a387570a02 0x15c4180811b087a 0x7c35989fb0ce6) (w 0x21d208dc2010036 0xbfc2a3850d0a12 0x21544094545803e 0x5fc415820d0e56))) (q (q (w 0x36c21a829f0e8e 0x15b62d8858f025a 0x9442a0846d1051 0xe841d187530ca6) (w 0x166c28b4541887a 0x15041f683f70eae 0x15143a6856d0c16 0x27ec339853d0236)) (q (w 0x80400d801f0d66 0x80400d801f029a 0x46e580816a803f 0x1f3200fc439003d) (w 0x290a28bc68507ee 0x10c43534541886a 0x1f0417587c68a8b 0x15c651083d28adb)))) (q (q (q (w 0x108454946178c16 0x191e30b861d887a 0x191c328c4210a2d 0x15c2323c2010036) (w 0xa522b8c60b0446 0x227c124829b050a 0xf4c01b465f8a72 0xfb432f84210f8e)) (q (w 0x15c41118a210c3a 0x196201bc2230c8e 0x51c339c3a3086a 0x80400d8541087a) (w 0x197c21a87848d27 0x18a421e802107da 0x288411183d30ce6 0x51c01b85710d26))) (q (q (w 0x1502010c28f062e 0x6c1f6853b0c8e 0x2e0c21e40378402 0x6c401b86170ae3) (w 0xc5c111824d049e 0x15143e640218042 0x1516328861c806f 0xa3230bc4350125)) (q (w 0x8140104115822a 0xa5c4158616840b 0x113c04085150c3e 0xa5451d8acf0e6a) (w 0xbe4147428d8402 0x8160108205051a 0xa5437b84310d39 0x81417182e705ca)))))) (q (q (q (q (q (w 0x93c5b842058042 0x153421e85710736 0x70450f8782851b 0x1d74159897f036e) (w 0x26cc27684350e5e 0x6b412b853b0a6e 0xb2c2a6829f0536 0x159c173817502e6)) (q (w 0x51c010828d0c16 0xfb4149428d840a 0x1982146c205051a 0x15c6305858f0842) (w 0x1f1c3dc822d15f9 0x108453982710e82 0x18741f6853b08da 0x2884146840b0ae2))) (q (q (w 0x841738205028e 0xa364188788840b 0x151230bc205086a 0x81451086170ae2) (w 0x8417382010036 0x29b414f4021828e 0x86010828e840b 0x8230bc07b0cb1)) (q (w 0x10842bd40218872 0x7e00f80210eb2 0x295c14d890d0cad 0x15ee50086568043) (w 0x187617c82f50125 0x187e25e84a31555 0xf9419b85330341 0xf8e22883e31342)))) (q (q (q (w 0xf8c28c83330e59 0xc5c17c81150296 0xf0c22886570492 0x189414d82630836) (w 0xbc4f441159226 0x26721f1c29f07d6 0x191e185801f0402 0xc5c18381211661)) (q (w 0x197e0b88173049e 0x7c339c3c307c5 0x8b440c46938616 0x52a34ec0770756) (w 0x5cc1838317049a 0xffc239424d82e2 0xf8a354c5390a6e 0x1afe14d86a914ee))) (q (q (w 0x1b4e185801f097a 0x1ba61008195053d 0xbe418b81f7024d 0x28c0fd83168de7) (w 0x1bcc0a54707848e 0x1fe419886570e0e 0xbc01383e90812 0x1ba41488a09053e)) (q (w 0xcc614d82630186 0xc2c00f854f0da6 0x1e7a369c3c1078e 0x195c55e86e98a3a) (w 0x1a4c06886d28de7 0xc2c00f83e28da7 0x241bc46d38da6 0x134c14f838f032a))))) (q (q (q (q (w 0x14dc0fd81fd143a 0x92453b83170a72 0x227c2a780210536 0x861f1854f0986) (w 0x7ee1e083c70661 0x15141388a431711 0x134e330878a8663 0x1b4c01080d103f5)) (q (w 0x804185801f0d26 0x23d44e583e483f7 0x840fd86250a8b 0x7c34982010da6) (w 0x29dc29b40218616 0xa6c14f83e3035a 0x1986185801f03f7 0x2c12369c1470499))) (q (q (w 0xdce4898373070a 0xd841b98b830729 0x21fc10681b700c2 0xcc430585ff0b62) (w 0x4940908a21012a 0x80412683170da6 0x6b40c781a910da 0xa6c14f826b02fe)) (q (w 0x84330830b003e 0x1e2a010c69301a2 0x290a092c74101da 0x93606885170842) (w 0x1aa2010c9270041 0x14743da43739226 0x2ad44d943858a36 0x19861d186628a2f)))) (q (q (q (w 0x10f433085211709 0x288410585af10ae 0x14e4111825307da 0x9cc1408285062e) (w 0x5fc10088f70016 0xa6c14f851714da 0x108430e4517913e 0x134c1058223062e)) (q (w 0x182c2d8858f0942 0x12860688a210662 0x1876185801f1225 0x36c09389b5082d) (w 0x82c2d78565025a 0xa0c18b85db0446 0xc2c00f81770502 0x288414f817f0536))) (q (q (w 0xf1405a84148bb7 0x7c25085db04e6 0xa6c06885170616 0xf16010829f02fe) (w 0x94c18b8281153d 0x80414d829f078a 0x146c3e143c58042 0x176e040820a8943)) (q (w 0x36c1ca8361082d 0x182c2ff873910fe 0x1c1e5108b83087a 0x1284393c0811101) (w 0x43c20b8361006e 0xf3c1e58707028e 0xbc46d83e907da 0xa7c0bf81950016))))))) (q (q (q (q (q (q (w 0x145c185801f0402 0x1a92087c3c50042 0x12863e583c58862 0x145e3a081c10f81) (w 0x1c1e1c28b6f0f91 0x27f2344c1c10d11 0xfa44a5829f005e 0x252c1f1473387ca)) (q (w 0x7c10089fd0e6b 0x43c14f818f0616 0x2814573410f8042 0x1c1c3a5c89f0e73) (w 0xc5a3a6c10f0042 0x182c17385b116a2 0x28845c1843d0296 0x227c102829a8297))) (q (q (w 0xcbc1ac8982840b 0xa6c12f89b308e6 0x843a6870705cf 0x5cc57b410f821e) (w 0x1eca3bfc7070e9b 0x1ebe3e1878f8a42 0x5cc3daca5f053d 0x1c1c3bf81750fc3)) (q (w 0x1ee2010c021021e 0xbec01f410f8a42 0x295c4ad8295007f 0x7c424877f8a9e) (w 0x20443447f98616 0x206639f87bf1027 0x147439b88130f61 0x5fc14d82571032)))) (q (q (q (w 0x93c18b82cb053e 0x7c48980430ff2 0x12c43b447f98616 0x5ac162805b03ba) (w 0x8043fc826905d2 0x776185801f1226 0x4c0be800d15a5 0x77402187068ff3)) (q (w 0xbec48541dd8042 0xa54374857a9033 0x2d843c0481f8536 0x182c28e858f0e6e) (w 0x11e440e83a1087a 0x207c0d4831705fa 0xf8c53b84fd1032 0x77410084c30d26))) (q (q (w 0x84185801f0a9e 0x1a4e14d8263053e 0xf941f583510811 0x102628084fc86a3) (w 0xf0c19c88870181 0xf8c1f480810742 0x1a4c1f6859b0fd2 0x84068830b003e)) (q (w 0xa1413940c183ba 0xf8c4a5829b06e6 0x2674185801f03f6 0x1c1c185801f0402) (w 0xa6c005827283f7 0x143414f81ad032a 0x7ea1b9c53b0a72 0x249c060c0c103ba))))) (q (q (q (q (w 0x2b8c0bf814a83f7 0x219c18b829b053e 0x2634568414b85d2 0xc5c29d81b10536) (w 0x2b42349c2e910ce 0x299414d829f0352 0x1c1a3f4c2e910ce 0xfb42a784c30d26)) (q (w 0xc2c00f82010296 0x8406081dd01a2 0x148432e402183f6 0xc5c5408a7e8183) (w 0x52e14d82631506 0x288435c85711711 0x52c369865f0c92 0x1b2c068830b003e))) (q (q (w 0x52e0108a6b0042 0x7762668453072d 0x7ee36284071442 0x1b040fd86d30d7d) (w 0xe84068830b003e 0x229457a80210d8a 0x10f42ff860510fe 0x840a586c50742)) (q (w 0xa6c53b83e48297 0xfb41fb86c90a72 0x84185801f0296 0x7ee204829e8297) (w 0x1b0453384078086 0x8457a814b0042 0x15c63a6874a8297 0x860108af90295)))) (q (q (q (w 0x21aa0a5c1470cd1 0x192603b8825045a 0x1cba12ac1f904a9 0x4b4587868f01c2) (w 0x1afe28d86828d27 0x1b4e3e286490cc9 0x88c2c38561062d 0x3b40e08b2d1656)) (q (w 0x206603b8b628ac3 0x207643c8289062d 0x19fc33e869d0c89 0x1a0234ec6710d0a) (w 0x11544d4481f8a42 0x82a429c22d0c92 0x18842d8887f162a 0x8b451788558c52))) (q (q (w 0xfb429d845f10d7 0x244c33f83ab10a6 0x7c322867b00ee 0x176a429c0210616) (w 0xa7c096817f0822 0x10f430585b10b1e 0x10465c18a21028a 0x11cc1ec835d01b1)) (q (w 0x14ec0a285390536 0x7c489841107da 0x22ea2edc8530616 0x5142ed81710362) (w 0x10441f6853b0e0a 0xc2c00f88531226 0x176e44f87b48823 0x7c48984110409)))))) (q (q (q (q (q (w 0x10c40a542058616 0x8410281490d0a 0xeac11684cc8297 0x1fbc341420588c2) (w 0x19723dac0210823 0x1b4c28e87b30c92 0x1ed2369c29f02fe 0x1b4a3f7c14b028a)) (q (w 0x26a369c14b0c3a 0x7c14f817f11ce 0x16aa04dc3ed0616 0x26a2d5c171060e) (w 0x1b4c3f7861d0296 0xfa441a829e8137 0xf040d5885e8c3b 0x1c1a0d5c3e5053e))) (q (q (w 0x19a204dc14b0136 0x52c3da46698862 0xa6c54f829e8297 0x26c0a4814a8da7) (w 0x158408a86768137 0x1a74338867d0c8a 0xc2c00f80210136 0x19142b086770cbe)) (q (w 0x19c4185801f0d3a 0x51c010809b0cfa 0x1a1433d8669103e 0x4560a2809b8042) (w 0x1ee40a5c4310d3d 0xf8c53b85388ac3 0x7c32fc29b0806 0xda04dc09b0616)))) (q (q (q (w 0x4542b0809b0a3a 0x7c32f87fe8137 0x1b04010866b0616 0x10c208409b8136) (w 0x104208ac09b0042 0xbf40a28021169a 0xe0429d465f8136 0x192410583ed0ff6)) (q (w 0xeac03b829f02fe 0x191432f86810d7e 0x19ac18b81470446 0xbf40a281150cfe) (w 0x26a17ec0210136 0x84208811503f6 0xe06290867a822b 0x45601081150d02))) (q (q (w 0x244c0fd867308f1 0x6aa208c30b003e 0x37c47d8abd07da 0x1cfc353866512b6) (w 0x10c0a4803f14ae 0x52433246458a9e 0xae42dd84011032 0x1044153829b04ae)) (q (w 0x1cfc35380df0402 0xc2c00f864503f6 0xce41f687ce83f7 0x179c2ff8397087a) (w 0xe84096858b0fba 0x10463e284790102 0x26c08a82fd03f5 0x19161e1878083f7))))) (q (q (q (q (w 0x7c34f83e30846 0x7ec17e851d0616 0x1c1c201837283f7 0x45404d820105fb) (w 0x101c3ff41fb83f6 0xbf40fd86c10136 0x26e100809b022a 0x8433d8927103d)) (q (w 0x249c04d40218136 0x15c43f082e6822b 0x454383809b113e 0x7ee41e8208822b) (w 0x1ce217ec83507d1 0x1da21b9c2e910ce 0x2994100837304aa 0x1fa212ac09b022a))) (q (q (w 0x45404d825502e2 0x36c04081fa84ab 0x2b8c0b582c5036e 0x219c532822304aa) (w 0x45608a809b05d2 0x26e08a8af90135 0x1ec43441158276 0x282408b8a9082d7)) (q (w 0xa7c1e181950012 0x80408bc92b07c6 0x26c185801f0276 0x9540b888bc84ab) (w 0x26c09d829b04c6 0x14dc26a854e84ab 0xc5c142830b003e 0xa6c45f86d30502)))) (q (q (q (w 0x1c1c04d82010276 0x16ac08b425584aa 0xc2c00f829b04c6 0x45608a82010136) (w 0x1f3408bc51d0f71 0x21e4140831686e7 0x45438385db0536 0x26c0a0820104aa)) (q (w 0x1a5c46786a0822b 0x101e0838b3284ab 0x239c1a8848b1395 0x147434f448b8786) (w 0x1ec33244d58d4e 0x192603d86628b57 0x2ce232fc1b31589 0x80437d466983fe))) (q (q (w 0x19f63cf8aba8ce7 0x184a34bcaa11131 0x5dc37e4445888a 0x127e223849e8c27) (w 0x12ca219c75b0865 0x227c52f44b382f2 0x1a8644f8a6c8d3b 0x1c0a35fc04316f1)) (q (w 0x92c25946fb9542 0x1afe0ba86be8967 0x45449385710e0d 0x4244f18a888ae3) (w 0x105c50741318262 0x26744ba84950976 0x56c02b8059027e 0x4c45488abf1412)))))))))) (q (q (w 0x1a7414f829b04ce 0x80414d829f04be 0x45404d830b003e 0x45608a89270ae2) (w 0x46a2b8c1f31601 0x21e418b411b8cae 0x80426146fd85ee 0x1e2410287848e07)) (q (w 0x135421187810cb2 0x2e0c21e8605114a 0x153c383848b0c86 0x4ec185801f0c8e) (w 0x81604d813f0282 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,14966702233),(15,1004403328727646255),(16,7121267458055315660847),(26,139104396075189),(27,1135043456009175137),(30,1135007168165797942),(31,139104395731117),(32,7822338328240803946633),(33,139104932995265),(39,139104395567261),(47,15906463915),(49,55311713820529469329498126),(57,148570638214975554762364370958),(68,6494042137350181625991),(73,981883686357368922),(74,95668115996815),(75,8781713157805590659276),(77,869295344000442415),(78,12482723895),(79,16644177936),(80,1135039062123348065),(85,52174511276858908223245567086349860904),(86,282280555164973319511150526504),(87,127242468005662085500534803),(88,981871590655615111),(95,129357461045743320324849679),(96,9664618512),(110,1360178899841269774),(135,16912449651),(136,8670987650767372263578),(137,981886983952629915),(138,1135013221251162159),(139,16912449657),(141,76472970675220451356410024),(142,139104395731126),(146,9298140900131283918875),(152,599230081297019199089445920914),(153,118761350299782),(158,15052993577440877494301),(165,85770296410209),(167,626466575550026989830371754123),(173,873790146729820294),(174,873792345753075846),(175,873796743799586950),(176,124804368777350),(180,14905419600110310195234),(181,32340979549720044529565713),(182,873793445264703622),(183,7158151948349799022735),(190,107214464712872),(192,2089335797133173826439968242941962),(195,10846928735012546469894),(196,10847144912192706764806),(201,100067236446375),(202,95668787273862),(203,100066833784966),(204,1139543212648317098),(208,1085495067303846033),(209,1621361843598065703),(213,73450434868835585572962457),(220,12215058456),(221,2170465435547780508135207559380998),(223,616547338535794468622944296999),(226,777516413555760094553181634604),(237,837765199746654346),(238,111233498338550510164246542),(239,589330187723269991831885406374),(243,7383693401798483610300883088785451),(253,1771099123350428139534),(257,1103507265045233832),(258,9150666030585660317743),(289,1085473625216540847),(294,9298276025710479613977),(298,896339318646545811890508259356),(302,11289920813158069854226),(311,837769598330101906),(312,1135026962529263632),(313,1089973376486105234),(326,16644784218),(327,16913260700),(328,981886983952621703),(329,136903694672041),(330,1026921332435419304),(331,86747548824779654812786702),(339,9150639005139001606187),(344,14462490561363849658374),(363,1116978477548707931),(364,123617277192009961460531234),(365,36835720118286),(366,1860048775021150222),(371,76171514204273409133043880),(373,8892389112049942503569),(382,999917876210368679),(390,14020088505350335438901),(394,136905372278937),(399,1522279351851835410),(400,14027382918),(401,12885844032),(404,14794739153262386675778),(405,80273610948663),(408,106394770402113081545195617),(410,1139516821147623597),(415,1468229558448218118),(417,13423403142),(419,837756396002205711),(422,10604142622),(423,9335137998014745559241),(424,1117014767607365784),(426,16711819465),(427,1058470170803429546),(433,8670987650769452613770),(436,12175328519691929477130),(439,9187577560622870315190),(441,16913465468),(442,119860459298954),(443,128656552321162),(444,128657491845258),(445,1026937276696379469),(448,10201489432),(450,1982585),(452,76171219038350535755694252),(453,1661890389269217327),(457,555396320233986056471815510634630354583562),(470,8892357580805304238225),(472,71032620132100024831377546),(473,14966112346),(474,16107839632),(475,76473745672675772358877330),(478,1085496714558021771),(482,1089956880120168545),(485,1089990970819895442),(486,1117012562409168925),(489,1950159247186976782),(492,134702188167317),(494,12215107614),(497,14899888311),(505,193522167455817),(510,1026940025743884441),(512,3481903),(514,9187505488733100589209),(515,133605360918667),(516,1139547611231813799),(520,5030639293106012061466551908556826),(524,1080962878159519856),(525,134156727894235),(533,123314123386406114465218626),(535,11678310537),(537,65891032366897721042862108),(543,1425454),(544,1982691),(546,297137347494716228791800496162),(548,297140974714950986839901093940),(564,13282196222757367775272),(568,1053962167961600097),(569,131957033337000),(570,74962293218737005824442568),(572,1117012564825276513),(574,13577366650333239771233),(575,13355929156955920621615),(577,1630361895557619754),(578,508966138500882520),(580,13577312604388260847663),(582,12282372265),(586,1090000867967975594),(590,1135035763588415585),(591,37480722275689317920161836),(592,1135040157474242657),(601,75264524673627466696597649),(602,1135039063399415980),(603,1080994218401956012),(604,102816283992218),(605,1135039063399170220),(611,13578388967448719925321),(617,86447494243346119557873678),(618,16644276252),(620,8597124086889448800398),(638,136905574187175),(639,13724936101522781667380),(647,136903694917813),(648,76473598022154291630325941),(649,9335169527061367193780),(650,71335294344913888814252206),(651,9298212957725321977899),(652,1135043461982617780),(655,9003105606937009897652),(660,1085496715900305582),(672,9150589446846235230297),(674,9298276039463033094354),(680,14351864145614343323654),(681,32644945066125572801159182),(682,14499438098204019736582),(683,1825580289944514897476308764278790),(684,117269494144196338226946082),(685,14942159955973048975366),(686,15089733908562725388294),(687,15089887040847405711394),(688,138548934918241),(689,3023169),(690,3514655),(691,3547451),(692,436897547735842830),(694,623989185088899911247272476778),(695,76473745596113478644940969),(696,1067478468093370536),(697,136905507012789),(698,14966063194),(699,14499591230488700059682),(700,3186967),(701,810746350761476216),(703,3547417),(704,1734183115005848895502),(706,3023135),(710,16712106137),(711,3547423),(712,2150183021712667094620374800023562),(713,2515266397298923014271456770277404),(714,14499591248083033849922),(715,3187015),(716,3186983),(717,139104933011672),(718,14647165200672710262850),(721,3350823),(722,122060287844487),(724,94904624852840169098043423),(725,1116971880478531599),(726,1445681871819423758),(728,3547439),(729,282280554095039643588122443794),(731,3383611),(732,8892402614600809709737),(735,37783211994004011390222362),(736,106115489980585),(737,3350845),(738,80273610948675),(743,4169432579004432842800),(744,14942313105852063088706),(745,14315123807345938333762),(746,711649014735487006),(747,80273610948710),(748,1089951383434608754),(749,9298280542513843855540),(750,15052993570294320398402),(751,702641815480746012),(753,4169450606598088638534),(754,981870484633411611),(755,3481935),(756,3514703),(762,3383643),(763,1292583126337929242),(764,3514715),(765,1085496717980950733),(766,1116972981198831736),(771,4169432588351825379376),(772,74962293209729256813887688),(774,3383655),(777,9335169527061702738093),(778,3383659),(779,981863889644150799),(782,999917876814397608),(783,76473450479738993033724076),(785,436897547735875598),(786,1917155),(787,1099011914909311159),(790,133605562712211),(791,16040878255),(792,3449209),(793,136355885244595),(794,2842959),(795,76473745663674071132086466),(796,1071985919098314891),(797,3416445),(798,1026919682966642856),(802,133604823580762),(804,1089950282311655439),(805,1049464069583937707),(806,1094478076094898330),(808,9298275989426595913817),(811,1026919683100868776),(815,128103306305670),(816,1089950282312065105),(820,138554573168781),(822,684627416971264024),(825,1080969473349263407),(826,8633923006042299809964),(830,869293696008708198),(836,11142315338119445266463),(837,1053958323832209555),(841,10552519497145680912398),(842,4169450593402942357552),(843,9150670558927856730280),(845,1288061931101593614),(846,9298280542513843830951),(848,9298280542513843822759),(852,136905574187176),(854,1499175),(863,75264524673617571024830633),(870,981890282352812096),(871,1418683915904303130),(872,819735405792378934),(873,8929061901823508857000),(874,837749804301860922),(875,864771402066083904),(876,133605831123122),(877,360328654200455182),(879,981864992377716826),(881,80273610948704),(883,333304857412976654),(884,1876089),(885,360328654200455185),(887,981886983818403975),(889,1116991675648278696),(891,1135006073687965820),(892,1441220604597829685),(893,623997044324505297010971508908),(894,9335133471322622247056),(895,106115422879917),(896,1139547611231813809),(897,131957436268591),(898,136905506881717),(899,2031858),(902,139104932790485),(915,4169401058205691666463),(918,1053964373293940940),(921,8929224049552438780078),(922,14899667091),(929,1094498966950027442),(933,9187564022332975931560),(934,1135044011537342633),(945,4169374028910339285009),(956,1134987379708313724),(959,626471111014301594123108802728),(967,16107069552),(976,12282355881),(983,16242311280),(1000,783705507583754289),(1001,100953497265083238945923146),(1002,16107118704),(1003,16644964464),(1004,1026940026280878283),(1005,2031798),(1006,3383583),(1007,2629919),(1009,136349643227225),(1010,2398346971951317467150),(1011,157784281153584),(1012,1139516821147672748),(1013,1288079525166702614),(1014,86447346669393529881427990),(1016,2031712),(1017,3547457),(1018,2398328957551734079502),(1019,837722313356206107),(1020,1026919682631073959),(1021,3383599),(1022,3579064711049407315982),(1024,1589803657770450970),(1025,1080943082252017745),(1026,2028448957264014187371642338213922),(1027,3579064711049407315990),(1028,991328),(1029,16644915306),(1030,133605562736842),(1031,16912924796),(1032,1058448728514674830),(1033,32340979549720044529565727),(1034,12282355847),(1035,8855491099955487432747),(1037,1441214007528063023),(1038,9039985566143269421200),(1040,16644522042),(1041,12282380327),(1042,1585329197751664657),(1043,12885893184),(1044,16644571200),(1045,1288079525166702606),(1046,11142315338119512449038),(1047,601707171482019217629267410998),(1048,14630723674),(1049,109962371203209),(1050,109413085282471),(1051,14497136799),(1052,1062978716488294539),(1053,238048629981240),(1055,1288059732078305294),(1056,4611978784841981575194),(1057,4611978784842518511658),(1058,86321931223104),(1059,8965919346878512832659),(1060,2072805),(1061,460561452792494988758448734255),(1062,16712007833),(1063,1139547611231568050),(1064,9335137999664885547210),(1066,13614161041142954975246),(1067,3514721),(1068,1589832795231289391),(1069,2951812344557387202574),(1070,2951794330158877687822),(1072,3416379),(1073,1292566082363932698),(1074,8781442908839042203787),(1075,16980418748),(1076,32340979549720044529565710),(1077,34155991790795351010713614),(1078,999899732389216390),(1079,999895335215251595),(1080,999901933358801035),(1081,1818819),(1084,1080963428250927248),(1085,1139547611231699122),(1086,2398346971951317434382),(1087,3383631),(1088,508960090112999438),(1089,3416411),(1090,2744607),(1092,4422065477593258662771390460035211),(1093,1134992872366907451),(1094,837755299443515453),(1095,8929061886975671803965),(1098,16309330130),(1099,71938244446044782645862559),(1101,837756402579324955),(1102,869297544702107818),(1103,2040037),(1104,12550856851),(1105,76473413374554724287971472),(1106,3481969),(1107,1914091971019407408),(1108,16913219740),(1109,1071985917487980717),(1110,1135039063399211180),(1112,981884780365078567),(1113,9335151513211942428827),(1114,11142315338119445266446),(1117,76169447916702588443394204),(1121,1071985919098216587),(1122,16175194158),(1123,139104597450987),(1125,1071960626908471438),(1126,139104597057717),(1128,3416427),(1130,837769598330101899),(1132,7084252354570109820987),(1133,122059884912775),(1134,16711876713),(1136,133603213631654),(1137,1094477526070542490),(1138,106115422855322),(1139,133605562736856),(1140,9335110971468977643707),(1141,8412715208892306628743),(1142,136905573867689),(1143,1094498968359362743),(1144,12282405011),(1145,16980541613),(1146,9298276039463033012434),(1148,1982519),(1149,436897544447148049),(1150,102816619479187),(1151,13577312604388663763017),(1152,1094498968963309715),(1153,436897547735875654),(1154,16712098005),(1155,1657386792527921249),(1156,8966176068551893532811),(1158,1121529913046130869),(1159,37783101309056310873382959),(1160,97318457368710),(1161,16175161566),(1162,12282306695),(1163,1504264404458881038),(1164,11843931153757664575536),(1165,13356163207),(1168,131957033336999),(1169,139104933011692),(1171,16308986039),(1172,1499187),(1173,16308953235),(1174,8892393620597372199057),(1175,1058467972921311437),(1176,15637864617),(1177,1949915),(1178,136904097571026),(1180,157232243359761),(1182,623994324130717185555184304282),(1183,360326455177199630),(1185,139104597008541),(1186,71938244396500788295458962),(1187,4169450602750334599185),(1188,123616834470152191827386402),(1189,14161469587),(1190,7490215850328657715346),(1192,122059884716167),(1193,1085498367919333552),(1194,16308953269),(1195,139104530219221),(1196,1139544311555645621),(1197,1139544311555612853),(1198,138553096323169),(1199,193521630584920),(1200,16309248216),(1201,1094495119531548811),(1202,1058467972921122955),(1203,1058466323049701515),(1206,1139516821147566234),(1207,1135043461982617789),(1208,12282192019),(1211,14020646961053199835196),(1212,139104597450957),(1213,1504321033469116496),(1214,8892195431974849200280),(1215,1121521666105114818),(1216,136905372664009),(1218,76473302905787504613982402),(1219,1441220604597854264),(1220,1441220604597854256),(1221,1139547611030003880),(1222,139103993028781),(1225,842273747780214938),(1226,139103992914077),(1227,136905372663977),(1228,1139543212648366256),(1229,1012731670370424791560442249250),(1231,282280554205729115229634494482),(1232,136905506963669),(1233,15638184137),(1234,851282596369686674),(1235,1089990971155439762),(1236,4169432588351825117201),(1237,139104932790453),(1238,139104932561077),(1240,1135041812513890484),(1241,1135044011537268916),(1244,6973711533054597226550),(1246,1860108706390867982),(1247,37783101309046965024546833),(1248,123615100291544634567647238),(1249,1441187618846318617),(1250,122105197422654854925770786),(1252,1139531114798727325),(1253,133605831155925),(1254,1139513521471725722),(1255,8892402596458196713614),(1256,139104596959411),(1257,6899902026121131114550),(1259,1094478076094660755),(1260,1121529913046163637),(1261,981890280272437312),(1262,1288079523287638030),(1264,114912589840528),(1266,8966135548799832473746),(1267,14899888271),(1268,14899888262),(1269,122060488728710),(1270,133605831172274),(1271,133605831172277),(1272,16616688737389691836617105506075492358),(1273,8966135553747634798738),(1274,1135035757280059467),(1275,39549157744366023161490262293113553030),(1277,864777994169081871),(1278,8929061901823105974406),(1280,1876088),(1281,1139540460714762419),(1282,132504104689837),(1283,1089970077414260850),(1284,12282093703),(1285,8929061901823105974415),(1286,6973162020229423120398),(1289,130872971751863002314694698),(1290,19647110851798349423779854),(1292,9335174031210079281335),(1293,1139547611231772898),(1295,1071985919098724522),(1296,86871082655759),(1297,1121515617113063580),(1298,16107618416),(1299,12886392896),(1300,8412584591307564245127),(1301,1491040),(1302,73147133340642768407642226),(1304,564559297937638673671957897362),(1305,9298276039463032750258),(1306,71939498793112749145948328),(1307,71938244450550581296488618),(1308,71938244450550581296488621),(1310,100617260753031),(1311,8633787863964255625246),(1312,9150287705671201398812),(1314,16040738950),(1315,1504261105521393734),(1316,1504261105521393678),(1317,133605562146950),(1318,999895335215251591),(1319,8670987648018593210506),(1320,824246152782291087),(1321,15704416362),(1322,67101803171706582932209798),(1323,16175194339),(1324,36574175493945280184918033),(1325,788223404620783751),(1326,76171514199768713148104873),(1328,1058467972920877195),(1330,139101174456496),(1332,76473745654671820283650242),(1335,73148203422957272362016968),(1336,139104596959389),(1337,1135026963468787742),(1338,1089987120784113843),(1339,134704335896755),(1340,9298239962829606625341),(1341,139101174358189),(1342,15772401839),(1347,1071984816164249742),(1350,14630469687),(1351,1080963972637270070),(1352,10671571086),(1353,1134986279256858705),(1354,119860794843274),(1356,130857656164570),(1357,74055635675429096513593486),(1358,14899265619),(1361,122060287836294),(1362,136905574187191),(1363,7084265882967285121088),(1365,71939794188743396533059756),(1366,873798944769065098),(1367,136904768463029),(1368,79172421288017),(1369,16443154528),(1370,136904768413877),(1371,76171182144862937689718954),(1372,71939498851661743459262606),(1374,1116991675178483832),(1375,1597599),(1376,1558304301049856026),(1377,1135041812513931444),(1380,119859250954298),(1382,1139541010403442861),(1383,124806650757288),(1384,8412557571359201657000),(1386,106115422871725),(1387,7121285486199667286183),(1388,65893947393870761792094364),(1389,1012654900665982928595003260938),(1390,999919527357014173),(1391,1085463728873414798),(1392,68915671624569631903293594),(1393,68915893003520062491336849),(1394,1094478076094898346),(1395,1026923531660001448),(1396,8412557571358731853959),(1397,18777373889419200718953653516160606242),(1399,76171182144862937689759914),(1402,16644292638),(1403,9298280542513910939817),(1406,34155954843252463258296337),(1407,846779546028318867),(1408,1026919682631098536),(1411,119853948862539),(1412,80273610948723),(1413,14630674522),(1414,1491059),(1415,10552519480646496935950),(1416,12483190842),(1418,1504258905759604750),(1419,98967590600800),(1420,16644980918),(1421,16644980832),(1424,27505239328232134907518990),(1425,98967590600806),(1427,27505239328232134907518993),(1430,32342123247851515010080785),(1432,133605562736794),(1433,16309248154),(1434,1504242962169978911),(1435,1441214007528095791),(1437,157233317142550),(1438,16711983320),(1439,873801144329429130),(1440,15053106169082506969154),(1441,117570471193471488694116358),(1442,32342123342427107184951313),(1443,75264524628587072376348825),(1445,11584825526706189361181),(1446,139104933011644),(1447,2398346971951317467167),(1450,1085497268340654256),(1451,297135835857880420980431011864),(1452,1071985917487882413),(1453,1414230892335292442),(1454,55311713847557664968933407),(1455,103916131229862),(1456,1288079525166833695),(1458,11142306355109513519118),(1460,1135043460169924705),(1462,130304678666394),(1466,3948013097824922320910),(1467,8781708637711677890730),(1469,9187573052623585460403),(1471,75264044959202359117365417),(1472,8781708637711678005421),(1473,131951059804241),(1475,131957033337015),(1477,9187564047073396727953),(1478,8781438404139701903502),(1479,819741997224288271),(1481,16644874355),(1483,564566551012904980684949651611),(1484,76473450448206100000424124),(1487,8892357563211104788625),(1489,15369650290),(1491,8892402614602017669289),(1492,292766964282376209),(1494,119855156871265),(1495,138553095667809),(1496,16913219766),(1497,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa40b8877f0c25 0xf8a245c2e910ce 0x280a309c29b14ea 0xbdc18b829b09a2) (w 0x1346245854f0c26 0x21a226ac42309a9 0x2b2426a87830c2e 0x13bc0bf85470596)) (q (w 0xf0c14d829f04ae 0x1894268895706a2 0x244c09f81410276 0x45404d82050916) (w 0x2392102c30b003e 0xa6c3f482670262 0x2d452a448b853e 0x122c139800b0022))) (q (q (w 0x50402186fd0536 0x814021829f0812 0x454185801f0402 0x9ac4a642058136) (w 0x122e27c84150826 0x1fc2268c32509e5 0x185e21f84d5840a 0x28ca321c0b71289)) (q (w 0x9a44708217113a 0x29f431287070a9e 0x9a438346478c2e 0x119423188048dfb) (w 0x1e0427d841a88cb 0x1ce616a84270a7e 0x19ec32e8a590f21 0x284a3b4c145028e)))) (q (q (q (w 0x1da434f477f8382 0x147439b87390ed3 0x19f239cc2230936 0xb543bf843f12aa) (w 0x1ce432087690446 0x126c39b86250446 0x1e42320c51d0f62 0x14fc27d841b175a)) (q (w 0x10c43c8467d8936 0x20943c847398d3e 0x5140a387e30cba 0x19f431f88570e72) (w 0x1ec432083170596 0x191c312851d0f72 0x1a62320c7d50e0e 0xdc3cc46479482))) (q (q (w 0x2af44f7824c806f 0x88c11a823b128e 0x1f1433287cd0936 0x13ec20d87888cfb) (w 0x106e24d853f0842 0x215c4128b310499 0xb2c090841b0c7e 0x1a0c385867d062e)) (q (w 0x5143cc86650042 0x1f143e681470276 0x1c1c32087bf006e 0x81440440218c4a) (w 0xde0108a7d087e 0xc5a126c1cb0439 0x1e6220dc2f9046a 0xdc53e843f040a))))) (q (q (q (q (w 0xb545a540218042 0x122e1e1848a806f 0x16cc2cf80010311 0x11fa000c1590aee) (w 0x6740008443088e 0xadc10681e904f2 0x10040e0882d0b52 0x161c2c5886111a2)) (q (w 0x12fc2a7400181da 0x840cec61702b3 0x7a649387068043 0x86a13cc2f7062d) (w 0x29ec59141df83be 0x1c1c312895b0f42 0x110e010861714fa 0xd4435383c30799))) (q (q (w 0xd4209fc13b027e 0x1e2433283c30292 0x37e06f842311f6 0x20ac06d8b330f11) (w 0x51c33280791272 0x4fc36480df0d4e 0xe8421e860b0b1e 0x18944ab84430a3a)) (q (w 0x8430b8a7d0e0e 0x1f5c3f881e91042 0x6ac53d865681bf 0x1e7c3f181450536) (w 0x1d8c364413f87da 0x1a9c0a3813b0cca 0x1e643c483670846 0x239c410851d0f7e)))) (q (q (q (w 0x7a4383895b027e 0x8430b8a7d0c4a 0x1f0a06fc0df07da 0x62c290841912b6) (w 0x18943d98a7b053e 0x8430b8a7d01be 0x45b04021833a 0x83c16140018102)) (q (w 0x2ada06fcad10532 0xf541a8413f82ba 0xf1c316826b09ee 0x28c032814c833b) (w 0x1e041e189e88357 0x1c1c08b851d0842 0xd461d08a46841f 0xf3616382f1029d))) (q (q (w 0x4345cb818b11c1 0x2b9416482ed05e2 0x53a1eac26903a6 0x54a0a7c3cd039a) (w 0x4d40418057139a 0xf360db8a0c839b 0xab43f587df1035 0x147457a867b0f02)) (q (w 0x118443544199042 0x110e03a874f0ca6 0x2162223c7f31035 0x1f8c33d843d055a) (w 0x108c34f44618a3a 0x14742bbc78108ff 0x110c23081370b3f 0x1645c18417087e)))))) (q (q (q (q (q (w 0x20e01081350106 0x10f42ae83a90855 0xe9c09bc3f70192 0x206c2e68857087a) (w 0x1b043c082ad0196 0x1d943ce87e30cf6 0x10fc20c851d0dca 0x50c32e43f78092)) (q (w 0x10ae0a188028833 0x181c305852d088d 0x10ac221c22b087a 0x10fc211869f0857) (w 0x14bc1c584cc888f 0xe841c5c22b0a56 0x14743c0844708c3 0x10fc010882707ee))) (q (q (w 0x1c9a223c1e90106 0x1b04230841706c2 0x20c22388270a3a 0x211a041c43f0042) (w 0x11fc1c2819d04d6 0xf24383419d8f02 0x14742eb819d082a 0x10ac1fb40838106)) (q (w 0x1e04211869f01e6 0x8404188270a3a 0xe120cec1e9087e 0x1740ce84130786) (w 0x209c21f84610106 0x25c42eb419d8042 0x20e0ce80830a3a 0x1f52081c10310d9)))) (q (q (q (w 0x23454840838106 0xb220cec083011b 0x266a1e4c1d30dfa 0xea42e385dd1386) (w 0xea609588070fba 0x119c4e184ff0a61 0x18ac2e987f30c62 0x4dc2a8860b0c06)) (q (w 0xab41d480c90196 0x26a420c413781da 0xea628e83130a5a 0x257a1fbc2330831) (w 0xfdc1d485cd10ae 0x1a7c09b867b0a3a 0x1e0420f8423083a 0x1b9428d80490a7a))) (q (q (w 0x4de28e879d0eca 0x108c34f83f70b9d 0x14ac29787e30876 0x2bd45998781026e) (w 0x209c1c288210a3a 0x83c0ce83c90042 0x41c2cf41378106 0xf54383419d81e6)) (q (w 0xea607d851d0f3e 0xfac1dc8391081d 0x14b426643918672 0xe441a844198626) (w 0x130452287b10c8a 0x4b420c8223128a 0x163c43f85f5114a 0x182c2ff86050fe6))))) (q (q (q (q (w 0xd4606d843d070a 0xf0c2e783f70225 0xf941c2852b0a5e 0xe841a883ed0fc6) (w 0xea4413851d0d82 0x20c1078021033a 0x4dc02d8011002a 0x175c49583848107)) (q (w 0x20e3ea80830a3a 0x44e229845510b9 0x199403a83ab10d6 0x1d5c11581391522) (w 0x179c0ee41378042 0x2d84040858b114a 0x8ac09b86c90742 0x1a9c3db870b0e7e))) (q (q (w 0x1d5c0f487890846 0x2ccc04187c50042 0x6761e481378e0e 0x20c0ce88a10bf9) (w 0x776186830e833b 0x133416782cd08c9 0x1fcc107c8a50622 0xb3621e860b0c0a)) (q (w 0xd9c03081d70f7d 0x1941dc840f06c2 0x17fc33285f513d2 0x162a030c43d11f6) (w 0x75e3ee85c7041e 0x83e1fa89c315d5 0x199410781430d05 0x1f742e381d70466)))) (q (q (q (w 0x1edc3d487730de2 0x3241fc420f8742 0x16542ee85f10aba 0x1fc1f48343068a) (w 0xfb410787ed1056 0x1ea43b986f100c2 0xe8402480210eae 0x108c353841d083e)) (q (w 0x4dc04686c901da 0x1e243e2819d0e7e 0x8cc0eb40498106 0x1d4042882b0cca) (w 0xe8420f841d0092 0x1ea43b986f10f12 0x843ab87b70f8a 0x234364819d0e7e))) (q (q (w 0x1c1c5998083026e 0x17f449587068093 0x11e2024c0830092 0x12404180fb021a) (w 0x1004356820680c3 0xa6c12b85a90b76 0x1cfc38582a70456 0x108c35380f30d92)) (q (w 0x12403087890f7e 0x20c3e280210eae 0x103c31a8a46826f 0xfa41dc8339033b) (w 0x1bc416683ed07ca 0xe8439f87a90ee6 0xa6a103c78906ce 0xc042a389e90c66))))))) (q (q (q (q (q (q (w 0x88c10c818b157a 0x1efc4ad8137040e 0x15406d87b70c4a 0x843ab806100b6) (w 0x1a9c20f841d0f8a 0x1f3438380490846 0x4de04187890842 0x8ac1d081d716c1)) (q (w 0x1cfc3d487730de2 0x2b3a0ebc6c90f12 0x8845ac818b12aa 0x1c2c2608357043a) (w 0x3cc383813703ae 0x1074211841f0d4e 0x15402e87b70f12 0x1d5c024806100b6))) (q (q (w 0x4de04187c50042 0x75e312848b0e0d 0x1c2a103c4110e0d 0x1b240eb820714fa) (w 0x18409b810701fa 0x18602480db0106 0x20c03089710bf9 0xf3c55140498092)) (q (w 0x1a02030c3cb065e 0x21456f40838286 0x18603089e8826f 0x19741d1822910b5) (w 0x1a7c548813900ea 0xd9c00084230d82 0x843a784e50516 0x208428e87b10382)))) (q (q (q (w 0x56438381e9087e 0x75e02489130092 0x20c2103c18b0435 0x7bc30f41d783ae) (w 0xa144e8420f8332 0x75c59987068443 0x11bc020835e83af 0x40e08381028083)) (q (w 0xae41b383b90d9d 0x70414d825713d2 0x36c410851d0f62 0x7a4418843f03ae) (w 0x13e2083c04902b2 0x104a0f4c0b5016e 0xf0c4f6815f00ba 0x189408381e910e6))) (q (q (w 0x12448981d70e0e 0x57e2de8b5a820f 0x12520ebc2bd062d 0xb22166c1cf095a) (w 0x2194009430d83a6 0x30c09343519572 0xd7e1e384f886af 0xdb4209426b84d6)) (q (w 0x113422784da8723 0xdb408684168753 0xf3e1a983428793 0xfde40d822b0b59) (w 0x4fa1c8c3910e59 0x279209fc16102da 0x6619383250032 0x2d12208c4a3012d))))) (q (q (q (q (w 0x1f04333878b0a2e 0x27604e870e8857 0x2c82223ca8d0e2d 0x14943d8444d8382) (w 0x23142a744618e42 0x7041698ba888cb 0x11e621c854e88cf 0x10aa245c1c11751)) (q (w 0xabc54986670452 0x12560e08b4e8857 0x13fe26e89310d2d 0x92e128824b0125) (w 0x9ba099c00b0265 0x8cc32e4251878e 0x14b651f86c48a57 0x1aba297c081087d))) (q (q (w 0x1b0435d8525040a 0x167e51e843e8a63 0x124a2d4c23315f9 0xe843c245ad83b6) (w 0x1dec5b086ba8b77 0xb4428e86a68be3 0xe2c2214603911a 0x110e15786028717)) (q (w 0x2002301c6e90f55 0x3342c0460784ae 0xc5c0a388788b03 0x1d04213868e8c2f) (w 0x6fc2c0461f8e5e 0x6fe33f86c50e46 0x1eea07cc0f902c1 0x3ec07c462b8742)))) (q (q (q (w 0xe5c1b3862a81f3 0x3d452643998732 0x18b60e9815c8c57 0x7ea318c3db0a71) (w 0xa8c41d463381b6 0x18ae21c862a8c6b 0x14e231fc3db109d 0x16c572464192fe)) (q (w 0x189413546458c9a 0x15de2bb87908ca7 0x9a447786430591 0x108c3cb46438a9a) (w 0x148433ec7870d4a 0x11dc31286430aee 0x15de2a68a3705de 0x1d32321c21d087d))) (q (q (w 0xc9c268467f8086 0x1404257833709a3 0x15ea341c8491246 0x212c38746a784c6) (w 0xa6c14086d28d5b 0xac0cb46cf8e96 0x108c4998786832f 0xfc41fa85dc8dd3)) (q (w 0xd9c0e0885a8de3 0x1c2e2b2815e8dfb 0x1d52393c1270299 0x23e439282050456) (w 0xdfc265472d8f2e 0x33a1bfc3a70c42 0x82c0968023014a 0x1f743fd8081025e)))))) (q (q (q (q (q (w 0x17cc2bc832906fe 0x1e9406883f90bde 0x1e5c36388f90ede 0x20436345798a4e) (w 0x7ac46e84c88bdf 0x174415282a902d2 0x18841bf881b166e 0x1bb43b787a50b8e)) (q (w 0x23e439282050eaa 0xe9c453437f8f2e 0x183c2e985cb0346 0x34c02585510626) (w 0x4b410480c90196 0x1fec2f7812f0416 0x15e4340837f0fba 0x1bb43b787a50a4e))) (q (q (w 0x1c94102875507da 0x1c1c3cb86c711f2 0xf441bd83288347 0x14e41f2846b0be6) (w 0x34400d884d07f2 0xe5a068c52707da 0x78450343298102 0x14e42af87cb0a1a)) (q (w 0xc4415282a905b2 0xdee37687a50626 0xfb41bfc9970c39 0x8040d187c30e0e) (w 0x2b821d3c8f90e4a 0x1a9439e80db036e 0x2774415812d0412 0x1c943d387dd0ff6)))) (q (q (q (w 0x107c2ee43f991f2 0x2041fc85c706f6 0x1a041d384350f0e 0x1f0c383899701a2) (w 0x80410287550346 0x1dbc3d287710f4e 0xfb43cb88f90e4a 0xaa416c40d18d8e)) (q (w 0xa1453d8a068347 0x10fc14f829b0d42 0x23e43928797040a 0xffc239853706f7) (w 0xdea1d3c755098a 0x81421f829f0316 0x131447c87250f2e 0xe9a1bdc7550a72))) (q (q (w 0x81421f837b0f42 0x1e5c47c87250eaa 0x90c14d437b8e0e 0xfe621c8612874f) (w 0x106c2bcc6e90d49 0x1c1c33f83a7140e 0x10fc1bd87c3097e 0x23e43928755040a)) (q (w 0x225c1fc437b8f2e 0xcbc1fd8132874f 0x444a580910966 0x4442bb87bc8123) (w 0x23e43928771086a 0x2514139815907f3 0x644220829b0122 0x8741d3818b140e))))) (q (q (q (q (w 0x1dc447c8725097e 0x14e420181508123 0xa6c2bbc285074f 0xc2c0ad816f026e) (w 0x8740c8877106f6 0x24447c8725097e 0x23e4392809111e2 0xa0c09385788123)) (q (w 0x16c14d87970502 0x1dc4478815b00a2 0x23e43928191097e 0x152c25041378122) (w 0x2cc0998533024e 0x56c14d894b016a 0x7bc0e4895309ba 0x4dc503857103e2))) (q (q (w 0x1e9c0c581910122 0x1dc447c87250f2e 0x23e4392829f097e 0x4de14284fc8123) (w 0xa7c048816f84e6 0x4447c87250536 0x1a84086814e8503 0x74c10e854d00c2)) (q (w 0xa6c04887a70502 0x1c9414f81910316 0x1820e9c01111f2 0x1e9c56883f9082e) (w 0x4422088f90e4a 0x15c02a805902de 0xa6c048801103a6 0x1c9414f81910316)))) (q (q (q (w 0x221448b405791f2 0x1ef41b3882b02df 0x184c21a83630f0e 0x11043cb8075042a) (w 0xa6c13080910f86 0x15c0ad88a10e7a 0x23e4392829f0322 0x152435041d38ee2)) (q (w 0x23e4392829b053e 0x74c10e88cb0ae2 0x252c1308a45140e 0x2443d3805702b6) (w 0xa6c14f81910316 0x15e47c87250ee2 0x176403081030119 0x1b1c21c89e91296))) (q (q (w 0x1c9414f819100ae 0x40c030405791f2 0x84c548843912e2 0x23e4392829f0322) (w 0x15dc503408d80ae 0x23418582450472 0xa7c0c5829b06f6 0x23647c872500ae)) (q (w 0x1c9414d8137053d 0x19f2048c08d11f2 0x1a840a7810d01f6 0xa6c3d3801104e6) (w 0x23414f818b0122 0x223a07dc8f90e4a 0x228405a80b3024e 0x246418880fb02b6)))))))) (q (q (q (q (q (q (q (w 0x7d40fb86630756 0x1f0c0488a07046e 0xa6c0c58191011a 0x1dc402b8223053e) (w 0x23e4392837b0f2e 0x2364d1847280af 0x25ea048c0c90ab9 0x157205ac43d07da)) (q (w 0x3ee1ca8b41009a 0x273a09bc43513d5 0x3fc57041d3897e 0x15e02b870683ef) (w 0x265c26e8a690df5 0x342109c17108da 0x1c243cb83f507e2 0x67c4f840d180ae))) (q (q (w 0x824052804b0046 0x16c4097812d0416 0x2040cfc27b0b1e 0x1dbc3d283130622) (w 0x15c384837b0dda 0x1e5c21e860b0fe6 0x3541a48032848b 0x33c152830f04fe)) (q (w 0x1c2b585590afa 0x294012804d0aa2 0x2cec1948395025a 0x91411482270102) (w 0x1fcc2c7857f10fe 0x1e9421e860b0bfe 0x1e5c47c86ed0ede 0x9602b870906f6)))) (q (q (q (w 0x2134201846d0c39 0x6c47540338036 0xa94503868100de 0x15c1bd87a704ea) (w 0x23e414f8724809b 0x1a940358ae880df 0x157c5a1813d0e7a 0xac051804d0ab2)) (q (w 0x20d40ca8027003a 0x1dbc3d287a700de 0x1e5c47c87250dda 0x15c3848225044e) (w 0x76236822306f6 0x281c4bf850f066d 0x28c035806d009b 0x1e9c0ca80270056))) (q (q (w 0x9e03780570ee2 0x74187811f0d4a 0x88c1bd846b08da 0x25fc1638732803b) (w 0x15c414a81a103fa 0x2ad402b87710f4e 0x26c2067c8f90e4a 0x265c29b897f095e)) (q (w 0x138c2a68ab5019e 0x1dc43d3801d09c2 0x36c11188f90e4a 0xe7c330839b0e0e) (w 0x9a00ec797004a 0x88c271846b08da 0x14dc267854e804f 0x9c24c853f09f6))))) (q (q (q (q (w 0xb643528787086a 0x1e945a084310842 0x1c2411386ed0ede 0x9e3cb837b00ae) (w 0x33c06ac97f132d 0x1384271854d095e 0x1ba067c7710f4e 0x133c2a1853305fa)) (q (w 0x1be23680570a9a 0x13625884af0099 0x11ac236806f09be 0x1c1c01387cb019e) (w 0x36c00e85c90c76 0x19841cd87710f4e 0x88c3cb8025073e 0x1dc43d3804c803b))) (q (q (w 0x772026c46d08d6 0x33e5a0855f05b2 0x1e9424c804d0f96 0xdec3cb86ed0ede) (w 0x1bc01387ca823f 0x894113811f09be 0x88c1bd80570e12 0x12bc06a8a06804f)) (q (w 0x2ad406787cb0962 0x1c1c01384e30932 0x161c3ee863b0b8e 0x89c112801d025a) (w 0x1e943b887a70446 0x23e439286ed0ede 0x204330839b06f6 0x941cf80570e12)))) (q (q (q (w 0x10d420b401d8f2e 0x7ec1b080db004f 0x164c3c381c10aa6 0x157c2ee813d083a) (w 0xc4413d853d0f2e 0x15c384837b0626 0x1be3d2876f0dda 0x1a043e484051355)) (q (w 0x66c15482ab140e 0x33e1bd87710f4e 0xd841b380270f0d 0x7940fd848101b6) (w 0x67c30c80cf00de 0x1dbc3d283130622 0x1c24040837b0dda 0x1074077402780ae))) (q (q (w 0x15742c185dd027a 0x294011804b000e 0x4b41058209105a 0x171c3ee87fb1676) (w 0x12c425787bd004e 0x1bb43b787a50946 0x15c38480810f2e 0x12c2ae40078932)) (q (w 0x82c10480a50046 0x1f743fd8b3b025a 0x2ba40ca40278102 0x66c0fb829f03e6) (w 0xc444c482d90e7a 0x1a943c380270b8e 0x1f2c2188b410842 0x1dbc3d287a7000e)))))) (q (q (q (q (q (w 0xdec47c87250dda 0xe741cf80570e12 0x1e00e8797004a 0xb6435282a90105) (w 0x1e5c37687a50862 0x2d041bd83130622 0xc4416585490f96 0xdec3cb876f0f4a)) (q (w 0x1ef4220819880df 0x10743e58557105a 0x29401181b70096 0x8242ee813d1682) (w 0x9c59d812d0416 0x1bc2e387dd0ff6 0x1bb43b787a5000e 0x15c38480810cc2))) (q (q (w 0x1e5c012839d073e 0x25fc29d4007803a 0x1e00386c6803b 0x23e4392837f0e0d) (w 0x10843e5402380ae 0x1e5c21a8787009a 0x8c2a684df09c2 0x1c1f687070446)) (q (w 0x1a0400d861c8047 0x1c1c4cb802301a2 0xfb402b88f90e4a 0x67c2f54023800e) (w 0x171c19483130622 0x6c1f489bd0672 0x1dbc3d280d10d02 0x2041f6837b0dda)))) (q (q (q (w 0x9636380570e12 0xefc025c4210f0d 0x12a026c79707ca 0x1c343e5804d086a) (w 0x8a433183ad0e0e 0xfb4011839b004a 0x1e5c3b887a7000e 0x1e02b870906f6)) (q (w 0x15c383843906fd 0x8e47c8725000e 0x236c1e580f70789 0x27f4505829f026a) (w 0x1c1c01183fb0f2e 0x15c00384390e6a 0x1c92012c8f90e4a 0xa7a025c8f91412))) (q (q (w 0x12c09a804d8262 0x12e21c88f90e4a 0xf242ec406f800e 0x1cd4012806f00c2) (w 0x1c21c88f90e4a 0x1c1c3b887a712fe 0x4140e640258046 0xdec18589fd0bb2)) (q (w 0x10e447c872500ae 0x100c01287cb0096 0x12e00380230e0e 0x12c5058a9b12f1) (w 0x10e447c872500ae 0x1e9c383897f000e 0x943e587710046 0x1c9400384390e6a))))) (q (q (q (q (w 0x69c222400791f2 0xc4c0cf83108047 0xd4c5c340258fe6 0x1be1f4804b8a76) (w 0x1c1a041c01b0806 0x23e4392800700de 0x94305843c80df 0x1e9436380d10102)) (q (w 0x1cb41bd86ed0ede 0x1f0c3cb83a10e12 0x1c38380830d02 0x20e47c872500ae) (w 0xa7c09c8131111d 0xc4403a86491522 0x10f430587f307a6 0x10e439a806f07da))) (q (q (w 0x1f0c39683a10106 0x1e5c47c8725000e 0x1e02b870906f6 0x1b9a02bc35b0089) (w 0xe842b4406f8102 0x33e08484168107 0x13200fc01f0e91 0x1360808439124e)) (q (w 0x346009800d13ed 0x196c3c98b2d0d75 0x70412b82b881ab 0x47e2858a6e81df) (w 0x10541b080db0db5 0x17dc41541318826 0x14843cb413d81da 0x128c2a441998f22)))) (q (q (q (w 0x123c1c180968337 0x6860e58b8c833f 0x2b542e080df062d 0x1aec21186b881bf) (w 0x8d451b41a78d0e 0x86a0e6c1c705ca 0x19d20cbc21d032e 0x5dc25e8a570e86)) (q (w 0x253420a41dd84ca 0x153402441e58826 0x82657287ae83f7 0x9160c587a315cd) (w 0x1eba130c2bd0535 0x9140f7826111c6 0x91432687ae848b 0x2cfc02d820884c3))) (q (q (w 0x16e13082450eda 0x16e02d88e10f5d 0x1052104c5630911 0x2cda122c10b0d16) (w 0xa8c50a42098412 0x8740d4881084c3 0xfa20eac1d50982 0x1f9c49c42658036)) (q (w 0x136405142338466 0x228c53242758cbe 0x67a13fc2f10086 0x21aa140c54d115a) (w 0xf441e54283874a 0x1d4c53c83108553 0x1f7445285c70992 0x8ac3ac42ab8b16))))))) (q (q (q (q (q (q (w 0xaa429c42fd8f8e 0x29cc35d430b934e 0x2e0c55887948693 0x76431c893c86a7) (w 0x1a8414f435b8a9a 0x97c134865715ee 0x9a450282e686f7 0x45458d42e782e2)) (q (w 0x144a1d2c43f06ff 0x1bfc0fc8ae304fe 0x5e40b8825f04d2 0x2c6a0bccad505ca) (w 0x9a421f811505ce 0x1fa408ac17915aa 0x5e4134837e82f3 0x37c5c98a2c84ff))) (q (q (w 0x99c134827f087e 0x15ea06fc31704be 0x81a13fca070a36 0x9a42a6827f0476) (w 0x37c15d83a504be 0x37e0bc811504d2 0x37c2938a0106f5 0x37e14d811502f2)) (q (w 0xbdc3d088490529 0xa5208ac54905f6 0xbec17b81798f42 0x88414d4207889e) (w 0x81c22785c1052a 0x1e2208aca7b022a 0x4543e68421086a 0x1e843018294840f)))) (q (q (q (w 0xa6c13183848477 0x81e21f823b040e 0x8d42a688cb062d 0x1f742ff8330846b) (w 0x22a42698147028a 0x10e408a80df0842 0x81c11a80750816 0x14741d94115887e)) (q (w 0x29ec20d828e840f 0x8ee1b386da846b 0x2c5c14d82630331 0x1c1a13fc2350f42) (w 0x90c1428263154a 0x28040bc42438536 0x1e8404941798a4e 0x80421a8179022a))) (q (q (w 0x456121827f046a 0x196c35d807710d1 0x145404d87930e62 0x6b429b89b309da) (w 0xa6c14f825702fe 0xb2c06f8115087e 0x6dc3e88b2682f3 0x1cc43ca877b0cb6)) (q (w 0x12d404d8531156e 0x37c08a843f0a9a 0x297429482128137 0xc1c0a381790136) (w 0x14dc4d9831709da 0xa6c14f81ad0352 0x4542a68439086a 0x149c500829501be))))) (q (q (q (q (w 0x102410281988137 0x26c0218179853e 0x2d8204dc115087e 0x3b415a85bd0aca) (w 0x38c0bf8072846b 0x4ec03d8699053e 0x1aec0a0865b0fa2 0x1cc421a877b046a)) (q (w 0x37c08a843f0f2a 0xb542a4879a80e7 0x7e4165813b0d32 0x1dc111806281c7) (w 0x10fc39880e30d76 0x91c32d80df022a 0x15d404d82cb062e 0x18c494807280c7))) (q (q (w 0x5fc434879280c7 0x196c14f807b1156 0x10fc2a6814113c2 0xb2c06f8731022a) (w 0x2042b2869a80e7 0x1cc35d80370b7a 0x254c26f829b04ae 0x1e6c17c81fd0d32)) (q (w 0x18c124803f062e 0x37c21f854d0e62 0x10fc102809b022a 0x5ac3c94037822a) (w 0x135201fc7310cb6 0x18e08a843f006e 0x1dea039c205087d 0x94c039873101aa)))) (q (q (q (w 0x26e21f82790446 0x2d82039c11500e5 0x1dec3c98081052e 0x10fc03987310d76) (w 0x22a206ac11501be 0x26a06ac0d50276 0x45406f80d50872 0x814559409b80c6)) (q (w 0x2aac26b831681ab 0x255429b84410d9e 0x2c6c0bb81730a9a 0x45403180731566) (w 0x18c4aa809b01be 0x1bc21f4073886a 0x26e11b843e80df 0x37e51a818b03bd))) (q (q (w 0x2332071c6a70331 0xd64490416b8a1a 0x98c38285730532 0x77e17a86168333) (w 0xa6a11ac25f0535 0xac470424386f6 0x58419288ee8057 0x12fc270415d82ba)) (q (w 0x94e2858546848f 0x1692123c46d048d 0x15c213fc33712fe 0x8ac40b4285889e) (w 0xb5621a880c852f 0x33a173c50109e5 0x12fc0ee40cf886e 0x40e21c810283bb)))))) (q (q (q (q (q (w 0x2d1a09bc00b026d 0x12fc0fd42f582ea 0xbe61d4847483f7 0x1642068c17d01a1) (w 0x2e4099417d82ae 0x10619780408173 0x47a099c1750425 0x1ec141411f8a66)) (q (w 0x41e293810682eb 0x1042109c1710d7d 0xebc0204283897a 0x47e280811e8083) (w 0x1dc11487e70259 0xcbe201896080ef 0xbb617882ed159d 0x4ba186c10d0619))) (q (q (w 0xbb42a3416f82de 0xfbc1b2843285db 0x3542a3435987e6 0x18c08a82f7087e) (w 0x10d401040d58042 0x4540ef88a885ef 0x354010807300c6 0x13a4241402185ee)) (q (w 0x93421f40d5881e 0x46a0efc0750102 0x4a08dc2e910ce 0x4e2a683b11532) (w 0x28042bd87f90531 0x1e84126c0210a4e 0xb8c12642f794f6 0x1b4a171c6ff062e)))) (q (q (q (w 0x12344c5824d14f6 0x10fa1b2c0210e02 0x9e417b802102f2 0x93213cc36502f3) (w 0xa7c0d48235066a 0xfaa0bcc17904f2 0xdc14d883509de 0x5e40bb81710d3a)) (q (w 0x1a8201bc02109fa 0x84293829b0d4e 0x24ac37141a982f2 0x6a40b9818f0d3a) (w 0x10fc1028021006e 0x177a01bc29f02f2 0x24ac37187790862 0x840cc824d0836))) (q (q (w 0xa7c0c8818b02f2 0x1a8414d4037806e 0xa7c0108179006e 0x27a453b84fc806f) (w 0x24010829b053e 0x6644fe41a9806e 0x840d48063022a 0x18e01b80110012)) (q (w 0x207408ac9270d39 0x18c14f84fd02f2 0x2b5c12641998042 0xa7c0cc8ad50316) (w 0x5cc08a406380c6 0xdc0048179032a 0xb8a08ac021053e 0xa7c08a818b0482))))) (q (q (q (q (w 0xb54444411580c6 0x14ec02b80a30fb2 0x140c10b806704ea 0xa242ed8351049a) (w 0x149c50084fd0316 0x21408a800902f2 0x51c0a08317006e 0x18c01082410292)) (q (w 0x8640e4830680af 0xc5c0a3805716be 0xdc0bc8241010a 0x22ea02bc11500c6) (w 0x24440b98171028e 0x45402b829f032a 0xdc004817900c6 0x10c5028242806f))) (q (q (w 0x842938a01006e 0x15e48980368087 0x50435d88130e61 0xa6c12b803f0f26) (w 0x5fc10283170596 0xdc03980570086 0x149c071829a807f 0xfc01b8249049e)) (q (w 0x8614f82050042 0x119201fc5210f21 0x8601b80730042 0x6c01bc43902a1) (w 0xe741b440438042 0x18e11486fc80af 0xb442a4849904a9 0x1594468815f0596)))) (q (q (q (w 0x2b242f28b0f0b0e 0xa3c010801f086a 0x10d421c843f034e 0x1a64323895e80cf) (w 0xb2c1688b4d0d46 0x1b343a4407382be 0x38c03988a881c7 0x2c3c3ee85650bfe)) (q (w 0x10e40d38ac90bca 0x69a039c4350042 0x75208ac439086a 0x88432b41419186) (w 0x5060a08a4e8293 0x8e426f8a950925 0x5e625381cb077a 0x25a0ccc35b149d))) (q (q (w 0x2bbc10e41a98976 0x192c26d41d59186 0x287c252819f09be 0x19dc0668716840b) (w 0x90621087b8846b 0x1f32121c51d040e 0x90c5b442498842 0x255c21a89a10fe2)) (q (w 0x10fc04080668487 0xab439f424d822a 0x2b342a442558ce2 0x3b4560427585e2) (w 0x17944318b0e84f3 0x1ab41558b0e8513 0x49c3398a210692 0x18e446181ab0186))))))))) (q (q (q (q (q (q (q (q (w 0xc5c1b1801106b6 0x7f40fc828503fe 0xd541ae80970932 0x15340b88473065a) (w 0x6ae21f801b08be 0x28c0368669012d 0x216a155c0751442 0xab65c18271045a)) (q (w 0x216c11a842105f9 0xe84156814702de 0x4b420688b0855b 0x18a42d8858f041a) (w 0xd842478499120e 0xaac0df8349055a 0x6cc0d8828f1456 0x2adc1408013036e))) (q (q (w 0x153400d843f0356 0x117c21c8243086a 0x4bc20682348357 0x241c314858f025a) (w 0x6fe1b0848f0932 0x1b6c11a84210249 0x28ac1d081bf02de 0x10d42a68349144a)) (q (w 0x72c0cb416f8872 0x6640b741978026 0x192c57741bf886a 0x15340cb42358a9a) (w 0xf641af80c4832f 0xb4c0768232818b 0x1e5442287310cb6 0x50c35d877b0f36)))) (q (q (q (w 0x1d042d487588557 0x9c422384210f72 0x51415583490142 0x6fc06c80c50286) (w 0x6641b784390486 0x6cc5438075086a 0x14cc0d58235032e 0x153421a8a9908be)) (q (w 0x1e45d940c586de 0xe1c24740d987ba 0x3620a1c54d071a 0x3620a2c0750146) (w 0xa040a18145047a 0x25fc50f81cb1602 0x10e42a68a990a76 0x6bc58040d9886a))) (q (q (w 0x20cc50f821f0396 0x213406c897f07fe 0x10d454c80750a76 0x114c38f40d98a9a) (w 0x28942c78083107e 0x10f430583dd0372 0x5141d08a24828b 0x21341f681bf1456)) (q (w 0x13e20cbc4390a76 0x65a05cc3c70172 0x10d40cc801901b2 0x65e46a81da81b3) (w 0x30c0ccc1271151 0x9b415d82c10357 0x14ec1ed84f9032e 0x5c455b81a90286))))) (q (q (q (q (w 0x6c12184350a9a 0xa440d5419781b2 0x6c12184350016 0x5140b741af8872) (w 0x2e45108b8307da 0x264022813f0146 0x67c04b832d035e 0x7c40f98a2b0032)) (q (w 0x73c0f681ef03a2 0x10e421f801b0a9a 0x6aa022c4350026 0x4431c805303fa) (w 0x1141b184970922 0x36400d81970026 0x153421a8243018a 0x18e439340458fb6))) (q (q (w 0x6a40ed83050286 0x30c21c80210a9a 0x11413589270036 0x1c9a04cc4350486) (w 0x7bc0e881f10232 0x30c21c80210132 0x11413589270036 0x1c9a04cc4350486)) (q (w 0x124431c805303fa 0x26455b8363092e 0x10d42a6801b0186 0x114010826b0486) (w 0x81c3c440998872 0x3163d080128173 0x4c0e581d506c5 0x153402280990f42)))) (q (q (q (w 0x9a43ed4045886a 0x9ac48a815c8133 0x4fe020815081b3 0x84c19b897f0682) (w 0x90c21c801b001e 0x81404b84a70026 0x10d4022854d1532 0x60c04085808287)) (q (w 0x1b442eb85d50cda 0xf1c13684f8828b 0xc42d880dc82bb 0xcc404a8a210c16) (w 0xd041ed8a2b0082 0x50c19b88f50076 0x3640ae8145001e 0x90c1b181db036e))) (q (q (w 0x81404b84a70026 0x6c21a854d1532 0xee21c8045087e 0x4fa06cc88b0511) (w 0x14641ed83e10426 0x129c009851f13ca 0x5419b8439012e 0x153454c8045040a)) (q (w 0x76400d82430022 0x187a06ec4350076 0xf840208a2101b2 0x36621a843907b6) (w 0x36409fc01d11e9 0x7c1828127022a 0x76402880dd0042 0x30c31c843f036e)))))) (q (q (q (q (q (w 0xcdc237801b0022 0x4c121803b002a 0x2a641028097094e 0x14602284350a9a) (w 0x8448483050331 0x6c00880c30c72 0x81404b84a70486 0x14c02284351532)) (q (w 0xec2a68051092e 0x1f6c109815080a3 0x10e41ed83e10082 0x90c00a83370036) (w 0x81404b84a70026 0x153402284351532 0x11bc09f803b00a2 0x90c01d8015066e))) (q (q (w 0x81404b84a70026 0x10d4022854d1532 0x91c1d68150802b 0x147c28c82f50426) (w 0x8fc21c82430032 0x129c00980150282 0x11454c8205012e 0x543d0854d086a)) (q (w 0x81404b84a70026 0x153402284351532 0x12344988388802b 0x54201dc1710a9a) (w 0x262409386d500ca 0x171c09684d301b6 0x82c2d787fb0aca 0x11605087948083)))) (q (q (q (w 0x19c022822b0081 0x10d418283490102 0x10e421f801f0036 0x6c06189270042) (w 0x9ac0bf818f0316 0x90c00a803b02e2 0x8401b403b853e 0x10e4010897c806f)) (q (w 0x24c2108b168083 0x6c02040518dee 0x15408c40418472 0x156035815080a7) (w 0x81a032c1c90de5 0x2bf43e340678842 0x19c3dc878b0e82 0x74c1388a7316d2))) (q (q (w 0x8741118051046e 0x4f2028c7f10a9a 0x1e2c3a087c106ce 0x4f457a40678d96) (w 0x11c405c882106ce 0x194028807500ce 0x56c1dc858d0fe2 0x5426884f509e6)) (q (w 0xec21c826b086a 0x5614f801b0322 0x213427783cf07cd 0x5428c829b0806) (w 0xa7c121801b0322 0x49c0e48118802b 0x1b7a028c8cb043a 0x21437187790842))))) (q (q (q (q (w 0x15411b805080cb 0x2cf41ed889480a3 0x544032805080cf 0x21f2028c0210322) (w 0xd2404080450456 0x12cc09382cb00d7 0x7c0078291006e 0x154028843f032a)) (q (w 0x10d42a680670ff2 0x5fc01d84390042 0x54061828f053e 0x1aa01bc26b0486) (w 0xb2c0fa81fd0d2e 0x65400f8291024e 0x153402a8051087e 0x24a028c17f0042))) (q (q (w 0x1fc402886f70842 0xa3c00a80c3006e 0x10e413584350486 0x56493829f0076) (w 0x2ec201bc421088d 0x5600a803b886a 0xd7a028c1e900a5 0x1e2a029c0c30166)) (q (w 0x10d44ae405593ea 0x147c28087da80cf 0x1a5a042c01500d7 0x5c425880411246) (w 0x2e2020c0150a9a 0x153427f409381da 0xcdc1d68ba68167 0x14743ba40c38a9a)))) (q (q (q (w 0xa5402180c30ece 0x153406f80b3095e 0x10400a88490486 0x123414a4043810a) (w 0x10400a88490086 0x23b432b4043810a 0x10c43d85010d06 0x212412180850082)) (q (w 0x8ac24a4041802a 0x1f5c410880b15ea 0x2e2021c021003e 0x20a44108af516ba) (w 0x10c21f80df0446 0x2160b880210a9a 0x49a059c7a10035 0x110c0e080810c66))) (q (q (w 0x20844058af50456 0x8400f82cb0fae 0x37c11e81508187 0x12dc1c680c3087e) (w 0x153404282cb0a92 0x10421a80151092 0x14c0b884390042 0xa4a042c2430166)) (q (w 0x5404282e707b6 0x248c0fe8656810b 0x1c2a061c87b169a 0x1d456486930bca) (w 0x7bc12681a7043a 0x1534165830103ea 0x57a06cc439086a 0xd644af40dd8126))))))) (q (q (q (q (q (q (w 0x1e0c3c28789122e 0x215c415869b0ef6 0x208406e85650bd2 0x10fa06fc07515ea) (w 0x153406f821d0086 0x14c14887268087 0x153410e801b032a 0xa1421c80210486)) (q (w 0x3642a481f903fe 0x544248085052a 0x49c03940df886a 0x15240ff824300a6) (w 0x21414a804101b2 0x14403a80151092 0x202a029c4350872 0xce414680ed16ea))) (q (q (w 0x35c14d84ef07ce 0x10e421a8af5024e 0x1cc22180e280e7 0x1d4028882100a6) (w 0x7e402185470042 0x3642a4828503fe 0x212404280c3052a 0x10e400a853d0082)) (q (w 0x37c14f4041886a 0x10600a806b0082 0x10fa021c2050505 0xe841c580518f42) (w 0x843f887d71052 0x2d842c2848880a7 0x270c20f8aea80d7 0x1f7445285c70996)))) (q (q (q (w 0x142039c3a10b16 0x1e243ab87c500d6 0x1fc402986c90e7e 0x25c24c84ab0026) (w 0x842a684350086 0x7bc06240138872 0x287c25485490a2a 0x212402087db0026)) (q (w 0x286c2a68435002a 0xb9a009c0150082 0x5600a85010c62 0x5400986270fb5) (w 0x5600a87da8083 0x10602084ef0536 0x10400988ef0029 0x73411b83a68027))) (q (q (w 0x2b3c193854d1472 0x26400984ed0872 0x11cc1758150802b 0x25fc1ff8b770706) (w 0x10e42a685390a6e 0x11c1ef80308083 0xcb40a38539012a 0x1741ba8ad902c2)) (q (w 0x6c1638439086a 0xc45c086408063 0xc9c2a681930082 0x9a41368acf0896) (w 0x13b400a801b0132 0x5600986250026 0x2b3c00a81cf0c49 0xbbc45440158026))))) (q (q (q (q (w 0x10d427682ed002a 0xf9a00ac013159e 0x13dc1a185191446 0xdd41e3832d0666) (w 0x22ac058805d02c2 0x73c16182e505de 0x9d421c84350a9a 0x4c56780150972)) (q (w 0x120a00ac0130c4a 0x203a018c58711a2 0x8451580418842 0x10d4023c021088e) (w 0x1524255862480a7 0x4c567805305f6 0x2d340fe892280a7 0x216138865a80bb))) (q (q (w 0x1f6a04ac2610cf1 0xec0098acf00ba 0x26602e87f0812f 0x1474312899508fd) (w 0x265416b40b18132 0x26402e80b10c4a 0x26602e84350172 0x19e433b84210d09)) (q (w 0x10fc11b86668163 0x15b205cc08100f2 0x1b6c1cd8a930742 0x2e607684210172) (w 0x24e421f82370cb5 0x26242e387dd0be2 0x88c07680b90f36 0x31621087588173)))) (q (q (q (w 0xd8405c80d98e92 0x2e623b854d16b2 0xfd41f8849f00e5 0x1ce3ee85ff12be) (w 0x116c2e889c50415 0x10f41cb83f507e2 0x129c5aa843f0736 0x1ee4039804502f2)) (q (w 0x107c21086f50f5a 0x3b416d847703c2 0x17fc2c585e70802 0x20ac3ee85c71386) (w 0xb4c0af407383be 0x159406c80730f36 0x2c405c81df1056 0x10d421c80990c4a))) (q (q (w 0x1d02039c0ed0a9a 0x1cc39880df8842 0x26c32c40738132 0x24e4040809b83be) (w 0x18942a6870b025a 0xe4a071c2d3086a 0x6942af842d0852 0x171c4c389c31312)) (q (w 0x4562c587dd0bce 0x77c2ad80cb025d 0x26240d2822302d2 0x4660f0854d130e) (w 0x169c2da825d0389 0x32c2a8855b0ab2 0x153411181df025e 0x21f2093c47703c2)))))) (q (q (q (q (q (w 0x16d412e81c50302 0x4bc065855b0b4e 0x20403c809a827b 0x16dc093813c8137) (w 0x11dc0f081190b8e 0x15c59a411985a6 0x15e43e845b0652 0x257c07dc3f501f5)) (q (w 0x1d6c36e87850b76 0x3ec21e41278efa 0x15c11184df0736 0x49c0bc84a7087e) (w 0x171c2e6887f10ae 0x27042f081191386 0x45404d812f0196 0xb4c07180e501d2))) (q (q (w 0x1e2c39787470f02 0x1dec36e875b0efa 0xa2c0f084e500e6 0x26431280b108ee) (w 0x10e41a4854d086a 0x25a02bc4350132 0x2e0c1cb40739256 0x3743f883390bd2)) (q (w 0x13b4278858d07ce 0x20e425683fd0536 0x1d4039816100ca 0xc9c10d821d0322) (w 0x72c2a681790896 0x25c02b801b0c4a 0x10d40098acf00a6 0xb743c24065802a)))) (q (q (q (w 0x2e42e380790ef6 0x8dc188808506c2 0x10e4032822316b2 0x15c00d862502f2) (w 0x2b3c00a8053012e 0x1962a684350026 0x1ce14d84ed1549 0x1d5c032c2d300c9)) (q (w 0x10e436487cd0e7e 0x6c312817900e6 0x14c02b854d086a 0x4c04b8acf002a) (w 0x20a4032882080f3 0x6c312817900e6 0x14c02b854d086a 0x4c04b8acf002a))) (q (q (w 0x10d421c8a73022e 0x5e403987f100f2 0x15c2a6801b0c4a 0x4c04b8acf00a6) (w 0xa6a00ac015086a 0x25c00a88f309da 0x261200ac013159e 0x1404491890511da)) (q (w 0x54009844b064e 0x2ec402bc7db00a7 0x19600a87a1086a 0xa6418284ed118d) (w 0x1e60b881ad11c2 0x238c07c818f11c1 0x13741848305090e 0x4c2a680791332))))) (q (q (q (q (w 0x150203cc01502e2 0x24c3fe40978ca2 0xd244108081012e 0x13742438ae50fe2) (w 0x1e4498854d1332 0x4c00a84350fb6 0x10e4032801b087e 0x1e424687da80f3)) (q (w 0x14c01d4079802a 0x1234099403b80f2 0xc9c2a680790076 0x16e201dc0150026) (w 0xec1cd854d091a 0x6c426d4079802a 0x1f6a049c54d09be 0x25e00a807908da))) (q (q (w 0x1e404b801d0fb5 0xec1cd8093094a 0x4c00a844b064e 0x289c1158a24802b) (w 0x1ca41308684803b 0x1e604a87188077 0x289c00e803b006e 0x7621c843507ba)) (q (w 0xf7201dc0810d75 0x15c21c801d0102 0x54032801b087e 0xe2c22a87b6803b) (w 0x8ac04085cf07ee 0x126403540938742 0x13b4134854304aa 0x1f5c14680930536)))) (q (q (q (w 0x4c3f8801f086a 0x10fc00e80150036 0x14c57a805300ca 0x1cc00940538872) (w 0xe841c58b6880d7 0x14c03587f1008a 0x10fc00a801d003e 0x4c312843500ca)) (q (w 0x540108056802b 0x111a009c0130c4a 0x8421a80410042 0x845158013002a) (w 0x18fc4d54013802a 0x1c1200ac0130442 0x4c28284f707b6 0x98c515401d8fe2))) (q (q (w 0x22a200ec013003a 0x5621a87db002a 0x222c34782df0e81 0x1162848a70803f) (w 0x5402280670039 0x255400940158026 0xe843a94013802a 0x761b88962802b)) (q (w 0x2d02029c3a10e75 0x5f202bc43d073e 0x1d9a002c5b3000a 0x20432140658a42) (w 0x292a033c54d00ea 0x240a035c00b0026 0x4c2a740738742 0x10d41e189508127)))))))) (q (q (q (q (q (q (w 0x1ee416f869e812b 0x2664248148812f 0x26e4c387df0fd5 0xc0a058c8ab0b59) (w 0x99205cc54711e6 0x148434f40dd906a 0x3e614587da81c7 0x3ee00983c107c9)) (q (w 0x1c4cb87051645 0x149414587db0a46 0x1ee41e18036822b 0x148c00383fb0d06) (w 0xa2c29287db07fe 0x49e03589e48233 0x148c0038a570232 0x1a08cc28b055e))) (q (q (w 0x46429181338126 0x45408cc5250f22 0x1c08c8960822b 0x1743dc80370a46) (w 0x148c0038791022a 0x176292828b0fb6 0x4563c8859b0481 0x1e7c4bf836b05a9)) (q (w 0x49c31285250ece 0x1c15787db0786 0x1c4b0828b0a46 0x45422341198a46) (w 0x1c3ed81190a4a 0xda08ac28b0a46 0x149414587910232 0x13d455782508233)))) (q (q (q (w 0x1214312845f05ce 0x2d3428084990952 0x1e4408c880f1246 0x1c08a83ed12fe) (w 0x17451282af0a46 0x1d9c3cf828b0fb6 0xf1c4d2405d8a4a 0x2d3428082e709ea)) (q (w 0xd4c4df865a822b 0x7ec3cc41198272 0x1522049c8150126 0x244378405f80be) (w 0x107420f85d28123 0x25fc07d8336824f 0x4f64f6800681f7 0x4fe21c89e70269))) (q (q (w 0x1a0a0c4510405 0x1424466414389f2 0x227c4bf856e828b 0x1ae03580068293) (w 0x153411e823701a1 0x3b416982b481a3 0x5861e1800682a3 0x1a0b4c4e504e5)) (q (w 0x13cc003416f84c6 0x5e6275800682e3 0x1a0bec501000d 0xf1c00341818a0e) (w 0x64e27780068307 0x1a0cac269000d 0x1394220419784da 0x67e47780068333))))) (q (q (q (q (w 0x1a0d3c923000d 0x1b6400341a991c2 0x6be4d080068357 0x1a0d8c637000d) (w 0x272c00341b3924e 0x7164f98006837f 0x1a0e4c4e513f9 0x286400341cb93de)) (q (w 0x73e4ec8006839b 0x282a0e8c8b3000d 0x20bc00341d389ca 0x7664eb800683ab) (w 0x1a0edc87b000d 0x189c00341df92c2 0x7b6572800683c3 0x2b0a0f7c4e51535))) (q (q (w 0x2ccc00341f189ca 0x7ee4ac800683f3 0x1a0fec90d000d 0x256c00341ff969a) (w 0x81627286a08407 0x1a103c4e50e0d 0x24040034213880e 0x18627280608437)) (q (w 0xb3210ec3d5000d 0x7a4003421f89ca 0x8862728b1883d3 0x1a11ac2d5000d) (w 0x6400342398c8a 0x8f65bd80068033 0x1a11fc8e3000d 0x1344003424385ce)))) (q (q (q (w 0x7760ee8006848f 0xc2a126c4e51365 0x13944d3425189ca 0x976197800684ab) (w 0xaa2015c02b000d 0x166c003426189ca 0x116022800684c7 0x1a061c0c3000d)) (q (w 0x7400340138026 0x9963298006803b 0x1a0aec15d000d 0x24c0034115822a) (w 0x9a62a280068127 0x1a135c905000d 0x3ec0034095812a 0x1e0a2800681f7))) (q (q (w 0x1aa0a2c2070025 0xb0a136c7910a42 0x21240c987f905e2 0x85c31781fb03a2) (w 0x9540c6862b1152 0x2934084800b11b6 0x63621c802f07d2 0x111c23083670339)) (q (w 0x54c20183e90672 0x2dfa0cec35301b6 0x73c1c7800d12fe 0x227c03884b5035e) (w 0x3c0058ad504a2 0x241bc84bf0c5e 0x1304315819d0982 0xed421c8a4d0212)))))) (q (q (q (q (w 0x862007c3b9097e 0x1704514811b038e 0x1c6174816b10ce 0x100c38683b70a71) (w 0x18ac005807102a6 0x10e40478a4d0212 0x63414f800f031a 0x50c51481d6801f)) (q (w 0x54c58681cf1746 0xa7c00783e50806 0x18bc21c862b149a 0x81c0d4400f831a) (w 0x3e0c6800f0fb6 0x1c60c6829f0fb5 0x6d4299811f07c9 0xfac01c83410a8e))) (q (q (w 0x76c4d68261001a 0x71c15f88a90a8e 0xe6317800b0422 0x8dc0468aaf0019) (w 0xe410c82c314b6 0x12fc52681090c56 0x1c4047889f031a 0x14da01cc439001e)) (q (w 0x296c11b808d0282 0x293401c82c10432 0x23c007818d097e 0x3e23c80710872) (w 0x21b201cc36701a9 0xcac4e940718872 0x414007810100e2 0x3560b08414811f)))) (q (q (w 0xf5c0918287018d 0x60c1f280bb01ae 0x2ee21c819703b2 0x3c29285230bae) (w 0x1c436840c7811e 0x23c58680ba80e3 0x23f410a82c88177 0x1c409a80bb04ce)) (w 0x23c0078439018e 0x3c21c8870801f 0x1f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049480241183),(2,18943649122957368540276134029824450600),(3,139101174407282),(6,1026919682631073927),(7,12550791327),(9,1826930),(10,1080969470195408960),(11,1026919682631073939),(12,107214867447922),(13,14966702233),(14,1058466319492538482),(15,1135009371148263485),(16,1581239),(17,297137347494716231541116469282),(18,8782530966338704686193726175043598),(19,124836680609126723541549087),(21,842273745229897842),(24,1292591923504832554),(25,1121528810648748185),(26,139104396075189),(27,119858982264929),(28,896373164769245056595105497114),(29,86867861430287),(30,1135007168165797942),(31,942176),(32,138550679707739),(33,626470506440742850864405495988),(34,139100368904306),(35,16913219777),(36,9150666046528579223649),(37,1121528263107731639),(38,102816619421851),(39,139104395567261),(40,12282306606),(41,1080966171660525626),(42,1135035763588563019),(43,123323420671525002857349186),(45,1080966727188471920),(46,483383),(47,139101845553323),(48,999918973842669683),(49,264946674421239429850191765518),(50,1597555),(51,1004399485335625743),(53,1204338),(55,783667021790568474),(56,716152614362857526),(57,508960090112999494),(59,2398346971400487780369),(60,55011733035045336729772046),(65,508960090112966670),(66,138553096011792),(68,6494042137350181625991),(70,131957033517224),(72,136129065463146919049809389030130734678022),(73,1116993324646858866),(74,120406120915058),(75,1134992874849968189),(76,139100234809512),(77,37782289463144991978414102),(78,12483739706),(79,16644177936),(80,1135039062123348065),(85,52174511276858908223245567086349860904),(86,282280555164973319511150526504),(87,127242468005662085500534803),(88,589330793994077819657841393802),(89,122607828803737),(90,12988012117588576051280),(92,9335151485171711508636),(95,129357461045743320324849679),(96,9664618512),(97,76473745596118974592254066),(98,1135012665723936832),(103,120410080764063),(104,68916999776635988869259406),(106,122060488786034),(108,138551350747200),(110,972873188299301017),(111,1135009367189053498),(113,10469924892),(119,11585361481450729627674),(124,2031671),(125,9187505481586006573170),(129,986388934379659398),(131,999899731583770721),(135,16912449651),(136,8670987650767372263578),(137,3874280170224311721998),(138,9335174021861546049650),(139,16912449657),(140,4868172017263844267532968933204027),(141,9334921798841533825192),(142,139104395731126),(146,9298140900131283918875),(147,14315123814493770547266),(152,8191340772499524935694),(153,1949810),(155,1794195),(158,124259512238194),(159,14094164122),(161,124258908258418),(162,2031839),(164,1139547608614191273),(165,85770296410209),(167,76472970648196653763477643),(168,94905288935630121780789279),(172,16175055023),(173,873790146729820294),(174,124257364500594),(175,1927641249855528986),(176,14698569842),(180,837768498751094899),(181,139104932602037),(182,873793445264703622),(183,100617462112370),(184,134155586912370),(186,508963939410108433),(188,134705409843314),(190,139104933027954),(192,139104664330354),(193,14161174642),(195,10846928735012546469894),(196,10847144912192706764806),(201,134704335839346),(202,102816619585650),(204,1859699),(205,139104396075196),(207,1017928977057505394),(208,8781708621217057087630),(209,1012672734756945604285812719641),(211,139104932954226),(213,124259109585010),(216,76473745596115128784797810),(217,12550856818),(220,12215058456),(221,2170465435547780508135207559380998),(223,124259378307186),(226,8338914711901907861618),(228,6863013049819072610419),(229,124259512262770),(230,9335174021861613166706),(233,6863013049819072684147),(234,559615093345517799776568885302),(237,1139547610090455154),(238,1085498914386649202),(239,14698610802),(240,1099002566443196530),(242,67103463608374390913466514),(243,7383693401798483610300883088785451),(244,124255217016946),(246,846779546565165170),(247,74054897643534910667997299),(248,1135041811171410035),(251,68916852234211894783967389),(252,14698102898),(254,1121520564311597170),(255,139104932561010),(257,1139534962821079154),(258,9298280541410238455923),(259,2031731),(260,4169450602748791193647),(263,76473450479738993235148974),(265,120407194689650),(269,1017933924591100018),(270,5132014186905821114195706867966066),(271,8670893063630325391475),(272,16644489331),(281,4169256927621567168529),(282,14698496114),(284,846779546564911218),(285,3948013103322480459790),(286,9187537010630480781426),(287,842273747041992818),(288,138545310998619),(289,1139547610090717298),(290,8634076146022420430995),(291,16376160370),(292,1135043453593067611),(293,8892312527214696603738),(294,1135044010865754227),(296,1121516168143847539),(297,139104932765884),(298,981904029939548275),(302,136903895752818),(305,139104932790386),(306,128655142576242),(308,9298276030116915724402),(309,16711852146),(310,1204320),(311,837769598330101906),(312,1135026962529263632),(316,12765628834200420835359),(319,75264044986223956881588359),(326,16644784218),(329,136903694672041),(331,72544183090809514660061227),(339,9150639005139001606187),(344,14462490561363849658374),(364,123617277192009961460531234),(380,9150670558927856992456),(390,986391134678147211),(394,136905372278937),(399,1522279351851835410),(400,14027382918),(401,12885844032),(415,1468229558448218118),(417,13423403142),(419,837756396002205711),(420,138553096126494),(422,10604142622),(423,9335137998014745559241),(425,16107307089),(427,524943402812058140477972693132),(436,12175328519691929477130),(441,16913465468),(443,128656552321162),(448,10201489432),(453,4464621025927287545903),(456,1053964373293940875),(460,100954161428872561898864654),(470,8892357580805304238225),(486,6973639411135840378894),(487,15637995654),(489,1950159247186976782),(494,12215107614),(497,14899888311),(512,3481903),(524,111232981865750740874043440),(533,5111746641950376894593562957013039),(535,11678310537),(543,1425454),(545,1116978473857425467),(547,14631223386),(548,297140974714950986839901093940),(550,32342123247851515010080782),(560,15704965226),(562,16175054894),(563,4612167939325604257809),(564,13282196222757367775272),(574,13577366650333239771233),(575,85768752865371),(577,1630361895557619754),(581,3947895998738931769361),(590,1135035763588415585),(591,37480722275689317920161836),(611,13578388967448719925321),(648,76473598022154291630325941),(651,9298212957725321977899),(660,1085496715900305582),(661,648580475593957425),(662,8855491084563197567006),(663,11677196303),(680,14351864145614343323654),(682,14499438098204019736582),(684,117269494144196338226946082),(685,14942159955973048975366),(686,15089733908562725388294),(687,15089887040847405711394),(688,138548934918241),(691,3547451),(706,3023135),(711,3547423),(714,14499591248083033849922),(715,3187015),(716,3186983),(718,14647165200672710262850),(719,100617260425262),(721,3350823),(725,1116971880478531599),(728,3547439),(731,3383611),(733,1080983763846643793),(735,37783211994004011390222362),(736,106115489980585),(737,3350845),(738,80273610948675),(745,14315123807345938333762),(746,711649014735487006),(747,80273610948710),(750,15052993570294320398402),(753,4169450606598088638534),(755,3481935),(760,10552519481748491821103),(762,3383643),(763,1292583126337929242),(764,3514715),(765,1085496717980950733),(766,1116972981198831736),(769,2031845),(771,1589869078779486234),(772,74962293209729256813887688),(774,3383655),(778,3383659),(785,436897547735875598),(786,1917155),(790,7158178969948368552070),(791,16040878255),(794,1950094376806309913),(797,3416445),(798,1026919682966642856),(811,1026919683100868776),(825,1080969473349263407),(836,11142315338119445266463),(842,4169450593402942357552),(845,1288061931101593614),(852,136905574187176),(870,981890282352812096),(875,864771402066083904),(877,360328654200455182),(881,80273610948704),(883,333304857412976654),(885,360328654200455185),(887,981886983818403975),(888,123314123386405014953541657),(892,1441220604597829685),(897,131957436268591),(901,1292633702396289050),(902,139104932790485),(922,14899667091),(967,16107069552),(976,12282355881),(1001,100953497265083238945923146),(1003,16644964464),(1004,1026940026280878283),(1005,2031798),(1006,3383583),(1010,2398346971951317467150),(1013,1288079525166702614),(1016,2031712),(1017,3547457),(1018,2398328957551734079502),(1019,837722313356206107),(1021,3383599),(1022,3579064711049407315982),(1028,991328),(1029,16644915306),(1031,16912924796),(1034,12282355847),(1040,16644522042),(1041,12282380327),(1044,16644571200),(1045,1288079525166702606),(1046,11142315338119512449038),(1048,14630723674),(1051,14497136799),(1056,4611978784841981575194),(1057,4611978784842518511658),(1062,16712007833),(1064,9335137999664885547210),(1066,13614161041142954975246),(1067,3514721),(1072,3416379),(1073,1292566082363932698),(1078,999899732389216390),(1079,999895335215251595),(1081,1818819),(1086,2398346971951317434382),(1087,3383631),(1088,508960090112999438),(1089,3416411),(1094,837755299443515453),(1101,837756402579324955),(1103,2040037),(1104,12550856851),(1106,3481969),(1108,16913219740),(1114,11142315338119445266446),(1123,139104597450987),(1125,1071960626908471438),(1128,3416427),(1132,7084252354570109820987),(1133,122059884912775),(1140,9335110971468977643707),(1144,12282405011),(1149,436897544447148049),(1151,13577312604388663763017),(1153,436897547735875654),(1155,1657386792527921249),(1159,37783101309056310873382959),(1161,16175161566),(1162,12282306695),(1163,1504264404458881038),(1165,13356163207),(1174,8892393620597372199057),(1175,1058467972921311437),(1178,136904097571026),(1183,360326455177199630),(1185,139104597008541),(1188,123616834470152191827386402),(1189,14161469587),(1198,138553096323169),(1199,193521630584920),(1202,1058467972921122955),(1203,1058466323049701515),(1206,1139516821147566234),(1207,1135043461982617789),(1211,14020646961053199835196),(1212,139104597450957),(1215,1121521666105114818),(1216,136905372664009),(1219,1441220604597854264),(1220,1441220604597854256),(1221,1139547611030003880),(1222,139103993028781),(1225,842273747780214938),(1227,136905372663977),(1231,282280554205729115229634494482),(1237,139104932790453),(1238,139104932561077),(1244,6973711533054597226550),(1246,1860108706390867982),(1247,37783101309046965024546833),(1248,123615100291544634567647238),(1252,1139531114798727325),(1261,981890280272437312),(1268,14899888262),(1277,864777994169081871),(1282,132504104689837),(1284,12282093703),(1298,16107618416),(1299,12886392896),(1301,1491040),(1304,564559297937638673671957897362),(1308,71938244450550581296488621),(1315,1504261105521393734),(1316,1504261105521393678),(1318,999895335215251591),(1320,824246152782291087),(1321,15704416362),(1322,67101803171706582932209798),(1323,16175194339),(1328,1058467972920877195),(1337,1135026963468787742),(1342,15772401839),(1351,1080963972637270070),(1352,10671571086),(1358,14899265619),(1363,7084265882967285121088),(1366,873798944769065098),(1375,1597599),(1384,8412557571359201657000),(1389,1012654900665982928595003260938),(1390,999919527357014173),(1391,1085463728873414798),(1392,68915671624569631903293594),(1396,8412557571358731853959),(1402,16644292638),(1407,846779546028318867),(1408,1026919682631098536),(1411,119853948862539),(1412,80273610948723),(1413,14630674522),(1414,1491059),(1416,12483190842),(1418,1504258905759604750),(1425,98967590600806),(1434,1504242962169978911),(1435,1441214007528095791),(1437,157233317142550),(1439,873801144329429130),(1441,117570471193471488694116358),(1450,1085497268340654256),(1451,297135835857880420980431011864),(1453,1414230892335292442),(1454,55311713847557664968933407),(1456,1288079525166833695),(1458,11142306355109513519118),(1460,1135043460169924705),(1462,130304678666394),(1477,9187564047073396727953),(1479,819741997224288271),(1484,76473450448206100000424124),(1487,8892357563211104788625),(1492,292766964282376209),(1495,138553095667809),(1496,16913219766),(1497,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x56a047c0f310dd 0x10e4526887310de 0x151c25785108177 0x262a063c17b0a92) (w 0x8458640d782e6 0x4061d7892c81e7 0x4160e281e903f1 0x28a08fc97f0fb5)) (q (w 0xe8c391864f173e 0xfaa091c71d0742 0x240a0a0c1610026 0xcdc38c83870246) (w 0xa41f681bf0fb2 0x75404a81df0682 0x5041b0810d0672 0x72c0828235082a))) (q (q (w 0x4c38e8715027a 0xdac08f412382c2 0x48c38e87150c4a 0x25da08fc1df046a) (w 0x1814452847d0936 0x1d62091c6010c76 0xb4c553801f11b2 0x227c301401f8a7a)) (q (w 0x54e40a80488283 0x56e3f580ed0bed 0x2720b9c78b0e82 0x10c43ac405d80ba) (w 0xcda04ec6910e92 0x50400b417b8282 0x360a0800c802f 0x6c20c6c14112fd)))) (q (q (q (w 0x50432b41978282 0x6a60a08a30833b 0x2b820d7c14115a1 0x50457441b18282) (w 0x6fe0a08b00836b 0x2e7a0a7c141029d 0x50430441c58282 0x7460a083ac839f)) (q (w 0x18f20eac14103ed 0x50413f41d78282 0x30e0a080c283b3 0x10a0f4c1411731) (w 0x50407d40438282 0x3460a080d081f7 0x28aa0a0c1410439 0xb6418741f78042))) (q (q (w 0x6d60da829e83f7 0x14943b2417782ee 0x176145805c8423 0x1d9210ac51d0ee5) (w 0xfb403942178a3a 0x1d7c18e831b03be 0x85c3b940738ed6 0x29844b381e4842f)) (q (w 0x4c00882130722 0x63410a421382c2 0xc640ef836b0eca 0x7140514215846a) (w 0xa41c183870caa 0xddc09e81cb11f6 0x77c31283ed07d6 0x1ad4109875f012a))))) (q (q (q (q (w 0x105406d823500e6 0xa610a801302c2 0x85401482650b89 0xa610982110e26) (w 0x7e41f5891b0205 0x1c4c00981610052 0x25e40c640298422 0x1dcc039c17d04c6)) (q (w 0x2563b283190a3a 0x1ddc01484210eb5 0x1dda04ac75f012a 0x240c1f6842104c6) (w 0xc7418d875f0742 0xa404a876b0eb6 0x14843b24029842e 0x24540df40298052))) (q (q (w 0xc8c009409582ee 0x1f4075812c838b 0xa40648ada8423 0x130c19181328193) (w 0x20a2099c4770402 0x4cc191874500e6 0x245400640d981b2 0x48609081ec801b)) (q (w 0x5ea044c2370111 0x21c09a4133877e 0x4d6431812a810f 0x4e452a421381da) (w 0x3c607880110016 0x2c3210ac2f1058d 0x7cc04c82070526 0xbcc1638549058a)))) (q (q (q (w 0xfb43c084210f72 0xe6c26f87b28133 0xd9c04c86231102 0x75c5b681110f62) (w 0x6642a68b230362 0x2664c987910f02 0xfec179806906ad 0x6b429d824d031a)) (q (w 0x245414f88a10bae 0x1a64c987670166 0x6c404c81c70a5d 0x1a7c4c980691646) (w 0x1e0407680e10e6e 0x2c3421c84350d82 0x10a034c0db040e 0x1e3c0094035806a))) (q (q (w 0x2660d98a248087 0xc4418781a50155 0x1aa055c7f30ace 0x79c24140b38f1e) (w 0x84406440e186ce 0xa40dd41118256 0x6c6014855a835b 0x16720ddc0290ab9)) (q (w 0xa42e941d78052 0x7ce01485dc83cf 0x154210bc0290b29 0xa42aa421d8052) (w 0x9360148448846f 0x2d0a130c0291381 0xa424f42658052 0x96014802484cf)))))) (q (q (q (q (q (w 0x9a139c0290de1 0xa45ab40278052 0x15e014805684eb 0x242093c029024d) (w 0x48411f40298052 0x48626081a08123 0x1aea00fc2af003d 0x6863a4865b00ee)) (q (w 0x1c3c39489bf0c9d 0x8fe39187210e22 0x189413fcb0d0209 0x4160ae81048503) (w 0x1b9a0aec815101d 0x562092c055024a 0x44c26642838026 0x78c4cf411390aa))) (q (q (w 0xe8409841a5834a 0x10e41a6801283c7 0xa1e17f89ac850b 0x257c13d834b0045) (w 0x171c2ff83110626 0x31e17f80c68047 0x2e2a13dc0e70439 0xa1c59142898a9a)) (q (w 0x81c34f804f0512 0x14843dc80130a42 0x108c021865d0026 0xe6c00985210842) (w 0x4c2908068850f 0x2c8c02782408513 0x97c15c87368483 0x6dc120829b04ae)))) (q (q (q (w 0x10fc3d080c115be 0xa243fe80750102 0x159c0098521050a 0x11fa060c43d0c16) (w 0xa1c02180c10a42 0xe415c40438026 0x19c39b87b1036e 0x3444658a390242)) (q (w 0x1d43b3854d1646 0xa6a01cc081087e 0xe406b829f040a 0x1ff4040843f0f42) (w 0x18540a2865d00d2 0x182c2ff85670bea 0x10c262895f0742 0xe60098521050a))) (q (q (w 0xa1401c806911f5 0xb8201cc0130a42 0x9cc01485c302ca 0x8bc0658421083e) (w 0x4bc0698313061e 0x1fcc2c782111056 0x99c48340438846 0x19e118822f08d2)) (q (w 0x133426581eb0045 0xc2e380670622 0x1844096833f0fba 0x85c210840d0b2e) (w 0xe54524841f03ce 0x10c2f58629072e 0xe1d083f507e2 0x18a452382670995))))) (q (q (q (q (w 0x1fac17040438bd6 0xc4418982a501a6 0x10e02187f30b1e 0x39c26685850255) (w 0x59c06481bb08d2 0x184419f804302c6 0x9cc10b85970b86 0x1084211841f024e)) (q (w 0x1f41d083f507e2 0x1622021c00300fe 0x964033c0bd015e 0x8742af812b0776) (w 0x107c09382730052 0x8c411786e500d2 0xc03e807f0086 0x1a61fa851b0a42))) (q (q (w 0x1ecc3dc88510f61 0x291c057c3610332 0x162c44185e7081e 0x87409583bb0b0e) (w 0x107c210807d0052 0x2f649f83f5024e 0xcfc05e80eb04f5 0x2f61fa81270b2e)) (q (w 0x179c1ca8a49015d 0x1fc065812f0b16 0x1a4290854d017a 0x4c1428021038a) (w 0x148437280390842 0x2c3401c843b0026 0x4c29087810026 0x4c290879d086a)))) (q (q (q (w 0xf9c4a582508073 0x20544268403079e 0x10d400983810036 0x16ec1cb401b8072) (w 0x3b439540398732 0x6c0a240698e8e 0x2be11b82b08037 0x6e009801b1619)) (q (w 0x4e00d803f0025 0xfaa00dc36d082d 0x2f6009883704aa 0xfa2060c40304c5) (w 0x86421f40d18026 0x12e02580d081a7 0x20da068c4a9034d 0x10fa073c3ed0672))) (q (q (w 0x4340a740eb838e 0x53e1678310828b 0x1dea091c12312bd 0x55410641638fee) (w 0x10c4346415582ae 0x83414b820a82af 0x59e009815882cb 0x133205fc857017d)) (q (w 0x15a011c3a10046 0xa942af81b784e6 0xa402b41c5885a 0x53c310802280af) (w 0x1a243df40238b8e 0x105400d8132829f 0x261a00dc01301fa 0x53c39f4133838a))))))) (q (q (q (q (q (q (w 0xd625e8034829f 0xa320a9c01302a5 0x3520e3c82101da 0x71c06ac01301b6) (w 0x5e410741c7840e 0x5e625188c70a92 0x73c03b81d10cc9 0x15241a781810596)) (q (w 0x1dd42518179118e 0x120a03bc013087e 0x202c153814f08b2 0x162c468840100ee) (w 0x1e243db8b610b0e 0x1de0098159087e 0x53e11580810225 0x24c21f41eb8f8a))) (q (q (w 0x1f143db83a103d6 0x1f6c03b80938f32 0x20840e382070f9a 0x2c4004832080ef) (w 0xbe40bd838307d6 0x231c2a4834f0302 0x12f4251852902f2 0x1e02058c01302b2)) (q (w 0x2c428e880b0002 0x4c0ac843f0516 0x41a058c2070fb6 0x5e60098791102a) (w 0x8ac20c83a10f21 0x10fa0c0c7d70a3a 0x14740c0817982f2 0x162c3ee88a50b8e)))) (q (q (q (w 0x147404081788303 0x2c40bcc181025a 0x1f6c0e3882100ee 0xc7c0dd85ec8163) (w 0x1dc05881168303 0x128c1a781ce80ef 0xe6c09840b18026 0x4f2058c0130162)) (q (w 0x2c4312880b01de 0x204096858710c2 0x4c0ac843f02c2 0x2c40bc80928163) (w 0x71c103882106e6 0x78a03bc7db00ee 0xfb40ef40938026 0x9243cc40b192be))) (q (q (w 0x12077c7890a7a 0x2cdc13b822f0462 0x21842e381511312 0x1fac09a85870fba) (w 0x1607682d30136 0x692077c0ef00ed 0xadc4c38989014e 0x1f7443085c702a2)) (q (w 0x45e07682d30b0e 0x3bc41884211011 0x81c06a407780ee 0xd8403740d580ee) (w 0xfac19c8235102a 0x354009816113d2 0x1be3ed8077040e 0xa7c0b7818b0339))))) (q (q (q (q (w 0x740f240778536 0x4600981610022 0x49200ec06f1051 0x4c2a7406f8102) (w 0x16c40aa802481ab 0x1e541698232804b 0x1cc40b1865b0f36 0xeec12d806681df)) (q (w 0xa410e81111292 0x10c20f812703e6 0xc1f8807d00fe 0x139c070400387ea) (w 0x10e44188d104f2 0x10c2c38b6108c9 0x1e7420e81d70c36 0x4c262852114a6))) (q (q (w 0x1192021c39d073e 0x294c1b386db0102 0x2c44021801301da 0xd60cc853d006a) (w 0xd601a8421021d 0x10e0be824700e5 0x4c489406781be 0x2d8422b803081c3)) (q (w 0xa0c21f851700de 0x10c07087b90f82 0x7401a80670842 0x1ca01acb0b0063) (w 0x11ac07d40438eba 0x12f45aa84e1094a 0x21f40b7882280cf 0x196403382230496)))) (q (q (q (w 0x2043ae839b0746 0x1be0098a7d087e 0x9443e85eb1629 0x74432c40258102) (w 0x1d74111822900ce 0x1e04135806f004a 0x10c3c582d30efa 0x4c53e843f0e5e)) (q (w 0x7140198676804b 0x15a019c77d0dba 0x3a40c280af04c2 0x2cec09688b5014e) (w 0x210c2e387dd0ff6 0x182c2168033130e 0x1f9411382250156 0x59c21f80810382))) (q (q (w 0x1df436e87810516 0x1cbc021878b05a6 0x7401a80250f06 0x4c53e40258062) (w 0x9d41a283428063 0xd6014803387d2 0x1e3c372822b0045 0x10e5b087dd0a42)) (q (w 0x10c02bc031087d 0x9e2037cb110a4e 0x29e00985f5153a 0x257c1f680030065) (w 0x107420f80a70bfe 0x1e3c529879d0dca 0x4c07685270a42 0xe40a801d1622)))))) (q (q (q (q (q (w 0x2c440018043087d 0x9400e852700de 0x26f42ff40039616 0x8ac08940338026) (w 0x10e39d8129068e 0x1be39b805300ae 0x2be068818d04c5 0x8a068c76d0f8e)) (q (w 0x3441d0822b0226 0x1f74210840102aa 0x149c5b080810b16 0x740378031087e) (w 0x30a018c003004a 0x10fc06f806f8f42 0x7f439b80530086 0x179c3e940438c4a))) (q (q (w 0x1fac0b9858b0772 0x257c1f680350026 0x1bd43d680a70bfe 0x1f403f815d0026) (w 0xe8436d841d083e 0x3b43e080550f8e 0x7f4293806f0842 0x1ec201ac0430c4a)) (q (w 0x5941cc845b0002 0x2042c584010bce 0xa2c01a843f16c2 0x9400e80310086) (w 0x53c02b40018006 0xc63c085bb0f0a 0x131c4c3827d0499 0x18ec45285c70a7e)))) (q (q (q (w 0xcc2c3858b0fba 0x117201ac2d3025e 0x1884055860d08f6 0x23fc0c385e30c52) (w 0x79c2d084630676 0x8c40a782650362 0x3940748695045e 0x32c26382748087)) (q (w 0x21fc01a80330c42 0xcf401c808307da 0x1c2c095403380fe 0x246c1a1403585a6) (w 0xa41f48275068a 0x215c03e895f07da 0xd4385815f025a 0x10b421480330086))) (q (q (w 0x1bc3c582d30936 0x10fc397828b0a4e 0x1df42dd8785029e 0x7f43c187810dba) (w 0x4c00e80310c4a 0x601280030002 0x68411181d100cd 0x1cc3cd82d31312)) (q (w 0x17c43ee85c704d6 0x4a401f8a7d087e 0x58c3b08731003a 0x1da001c0130002) (w 0x20ac21f80750242 0x3bc00281170be2 0x1e5429080af0f36 0x7409484770006))))) (q (q (q (q (w 0x1e443b087310516 0xe000877b0f1a 0x17c40e081170425 0x1e6c1698167087e) (w 0x1cc4145812900e6 0x1e4c3bd878d0ec2 0x8c40564005803a 0x6f44308b5d02a2)) (q (w 0x26c09a815b0b0e 0x96169828b0fd6 0x1fc13c80a90301 0x57c41582110bf2) (w 0xb4c2128025022e 0x1b84145806f0f36 0x8ac22640258f1a 0x1dea014c1290076))) (q (q (w 0x10fc0fe8b07004a 0xfc00287950052 0x58c00186250f26 0x7400087310ef6) (w 0x102001cb0d0003 0x111c00c8005815e 0x66000801d0006 0x111c31281150081)) (q (w 0x400e80190006 0x66a000c0011456 0x94c0f44003841e 0x63c14e40198596) (w 0x6c0b48b230bae 0x1a6a012c0c7009e 0x9434f889b10c6 0x148404081290032)))) (q (q (q (w 0x6640018a530382 0x660098159087e 0x4044468ba90cb9 0x26ac59184b1009e) (w 0x641ff846b132e 0x10fc2908a530382 0x4c0ac81990006 0xe00e8b11026e)) (q (w 0x6600983bf1269 0x28a012c3ff1301 0x7440e9829f085e 0x1974111817b00da) (w 0xb4c0a58ba90fca 0x148452987b90382 0x640bd85fb026e 0x10fc0408199004a))) (q (q (w 0xc588801d02ce 0x5a414d40038002 0xffc025401981ae 0x1ee4218869f0036) (w 0x7440a85d70032 0xc2908001026e 0x3a41be83688033 0x4b441689170bc2)) (q (w 0x1f743fd887f004e 0x10fc040822b0046 0x14843c786e50032 0x2c44205801d0a4e) (w 0xe03280010006 0x66009816107c5 0x16fa001c0010006 0x105412b84fb01b6)))))))) (q (q (q (q (q (q (q (w 0x6e009814302e2 0x4c0b0819707c9 0x8d41b08b34804b 0xc01f40298672) (w 0x9fa018c0010032 0xce01880010332 0xa0201ac013125d 0x60c13740398042)) (q (w 0x7da01dc24303b6 0x1ca401c87170842 0x1c01d40398042 0x1c7c29087db0072) (w 0x1e02e86250042 0x1201cc021023d 0xe43ed87170e2a 0x174003871901e6))) (q (q (w 0x1ec5b240058042 0xfaa003c175045a 0x4c43640398026 0x10600988da8077) (w 0x2592021c0130829 0x4c4f4404b8026 0x15600981f080a7 0x41a032c01307c5)) (q (w 0x4c02440678026 0x18600980608093 0x1cd2036c0130119 0x4c12240778026) (w 0x1fe00981d880fb 0x7ba041c01304d1 0x4c047408d8026 0x26e0098adc811f)))) (q (q (q (w 0x21a051c01301e1 0x64421f40138026 0x22e045843e810f 0x722053c62f087d) (w 0x8040e940a98402 0x2b60d4843e8157 0x10fa061c5c1087d 0x2bfc21f40c7955a)) (q (w 0x37e0b3843e81a3 0x10fa072cb3f087d 0x80403e405b80b6 0x3a6186843e80fb) (w 0x10fa06ec20101b9 0x18b421f40ed8282 0x2ee05d843e81df 0x10fa007c00f087d))) (q (q (w 0x22421f408f811e 0x28e10080a28113 0x10fa078c153087d 0x205421f406f80de) (w 0x82424c81a681f7 0x40416581fe8203 0x1acc35d86c50203 0x1400e8af4820f)) (q (w 0x193c1d5823e821f 0x44602e8723000a 0x4c08bc1390ddd 0x48600288288027) (w 0x1aba092c0050645 0x17400287110066 0x14018834c824f 0x2093c125024e))))) (q (q (q (q (w 0x1438886af023e 0x1d14057412980ba 0x584049412b800a 0x1d642108747025f) (w 0x1d244fd801d0256 0x15c00287530d66 0x215c0584131824e 0x262421085cd0d72)) (q (w 0x8ac08781070d96 0xc435886c50d76 0x15c09381290262 0x8ec3a340b1800a) (w 0x1ba034c00500d2 0x3ec36b41318406 0xc403581f901fa 0x1d6404e89db000a))) (q (q (w 0xc43a486250262 0x4a40588005003a 0x27657a801d824e 0x35405380d700dd) (w 0x584312801a80df 0x1b2c296834905a6 0x1ac4359809d00de 0x4a40588005003a)) (q (w 0x4bc034401b824e 0x1d243a8801513f6 0x2c400280310ea6 0x5600d81270252) (w 0xe2c36581070d91 0x1aec36183a1121e 0x5435886b30d8a 0x1405881270036)))) (q (q (q (w 0x6e0788220802b 0x1ca4088813902ad 0x8a00ec01500ba 0x38c43f81390a56) (w 0x1a621186e5148e 0x1d403480e70c45 0x1841b380b71522 0x2ea034c0530f02)) (q (w 0x1cda04ec1370206 0xd4c2908a5300d2 0x18405b8a910116 0x494029829f013a) (w 0x3ec02b801b0a4e 0x18200dcb0d002a 0x1a607d829f013a 0x54586801b0166))) (q (q (w 0x1c6413680688037 0x6e00a801b00ba 0x82c4af888d017d 0x36c3fd83ed01ee) (w 0x8c0bf8837017a 0x1b9414f802f1522 0x1dc05480ab0e6e 0x149c092822b0a42)) (q (w 0x54586801b040e 0x294433983d28037 0x6c3c7402380ea 0x189408a401b807e) (w 0x7402e8715015e 0x7600d87db00ae 0x124034c009018d 0x1cba045cabf00d6)))))) (q (q (q (q (q (w 0x22a204ec7410842 0x1bc034803b011e 0x22c55f806b0032 0x7600a801b003a) (w 0x1f6c21081010e51 0x14388811f0e2e 0x45c548403b80ba 0x1edc08980750b56)) (q (w 0x8ac00c83a10716 0x6c01d80490242 0x257a024c01d002a 0x36c00f82a10c0e) (w 0x1d64029804107da 0x940b081df03f2 0x143958abf0816 0x1d4409580c4803f))) (q (q (w 0x1400f874701b2 0x6c00e803b002a 0x1c0c06a401f8092 0x2eba034c0af0083) (w 0xd4c042807b0226 0x6403488a90272 0x2afc024801f0456 0x7400d80150076)) (q (w 0x28201dc7d7003f 0x743b6803b00d2 0x6c00c801f0036 0x7602e801f0e46) (w 0x1e4c21381190d31 0x1dec037879b00ae 0x1cc43f880190f2a 0x1c6400a80050e92)))) (q (q (q (w 0x7e00d805d003a 0x2d6a01dc01d0fe1 0x196c5288a9101b6 0x171c3fd85b7000e) (w 0x1dc3cd82d31312 0x543b0873100d2 0x1e4400d805d0e32 0x1d243ca801f0456)) (q (w 0x1e01d8005003a 0x17438f8521023d 0x2f448d8060802b 0x37c003401b80ee) (w 0x4019811e803b 0x602e80050062 0x100c18a80dd053d 0x5840148038803f))) (q (q (w 0x36c096858b0bce 0x1d3c29089fb03f2 0x276c00e8001000a 0x1c29080730eb2) (w 0x43c000874f0e92 0x7c3354001800a 0x175401a807e8053 0x1ac087826b0022)) (q (w 0x89c099401182c2 0x210442b85c7044a 0xacc06d85bd0b6e 0x4f40e0825703f2) (w 0x1aac00886250d86 0x1abc00e80290d7a 0x1cc36582d300ba 0x1c36086bb0a42))))) (q (q (q (q (w 0x435986b1021e 0x14840398a73000a 0x43c00086c10d76 0x10b40db4001800e) (w 0xa603386e28023 0x2ac54880f70035 0x400e8b0d0146 0xc621887b88037)) (q (w 0x20dc0c6808d12f2 0x2a414f80ab005e 0x148403b869f0f22 0x81c00e801b000e) (w 0x6400dc001161a 0x19a017c7db0033 0xe8c031400d801a 0x3433285ab0f12))) (q (q (w 0x11406f804f1016 0x14414800701c2 0x2eba006c01b1042 0x4e40068b690a3a) (w 0x363ed8001005e 0xce02981930535 0x2ea40198013013d 0x202c10181c10172)) (q (w 0x35407080df14ae 0x1fc40068443000e 0x401788291042 0x22a400287db0036) (w 0x3601787f1001a 0x4e24e848b04e1 0x1e6c32d84670f25 0x1c039803c805f)))) (q (q (q (w 0x1c5c38c800d0036 0x1c5a00ac05d002a 0x6400a40338846 0x5406c8746802b) (w 0x3840028751003a 0x1cc04e4019800e 0x6c003800d002a 0x6c03940358e62)) (q (w 0x4a006c007001a 0x64070842b05a6 0x4e400a800d006a 0xbc003801d0002) (w 0x6400380e10272 0x400e800d006a 0x5400688a88003 0xc35b40018002))) (q (q (w 0x143a2805d0e2a 0x2001c0010ec2 0x46a000c003157e 0x40b582e90186) (w 0x1608680008007 0x2003c10b0001 0x424000400d81fe 0x5615e80008027)) (q (w 0x200cc0f50001 0xbcc000401b858a 0xbe1648000803b 0x201ac1950001) (w 0xba4000403981d6 0xf617880008077 0x2022c19f0001 0x6cc00040498096))))))) (q (q (q (q (q (q (w 0x13e47480008097 0x2029c98d0001 0x734000405d9372 0x19e4b6800080c7) (w 0x2034c9c90001 0x784000406f835e 0x2160f6800080f7 0x2045c0d10001)) (q (w 0x87c000408d940a 0x27611c8000811f 0x204fc0e50001 0x33c00040a183aa) (w 0x13602680008147 0x202dc05b0001 0x774000407d80fa 0x2a60748000814f))) (q (q (w 0x2015c02b0001 0x3b400040ab9286 0x2ce07780008163 0x2007c00f0001) (w 0x25400040b782ee 0x2e60da8000812b 0x2048c0910001 0x854000409b8136)) (q (w 0x26604c80008177 0x26a000c1450001 0x20a00ec01d00be 0x943ed405f82c2) (w 0x5418b4025961a 0x48a021c0ad0086 0x203c230874f012e 0x77c1f68a2b0a4a)))) (q (q (q (w 0x17c02181f9001a 0x584082813d0396 0x15c3128099023e 0x4f2006c025161a) (w 0x343128207006a 0x23c40df402580ae 0x14401c80950166 0x167c2eb4043801a)) (q (w 0xbc05480070a42 0xc2003c00d0086 0x1404f40318176 0x1bc290869f0062) (w 0x10c02880a1000e 0x21c0444005801a 0x16002803e800f 0x7d4043802b01a5))) (q (q (w 0x7f4054830902da 0xd4031821b010a 0x14402180a1000a 0x8402b8625004a) (w 0x17f2002c0df001a 0xe4001400d8052 0x18d4366400380ce 0x6e44af860b00ba)) (q (w 0x2ac16583ed088e 0x26406081ff04c6 0x1f6c0018b0d02fa 0x540ff4003800a) (w 0x18940018b0d03b6 0x144ae87db00ae 0x25ba001c0df1456 0x2cc04e80910162))))) (q (q (q (q (w 0x6ac2cf806b001a 0x1894103803500f6 0x2ca006c00300ae 0x22a012c039012a) (w 0x18200bc017007a 0x36c375865d000e 0x2c8c1d083670176 0x148452986c10f02)) (q (w 0x5c012805b00ae 0x2eba003c05101ae 0x3400280070a42 0x12c01f80df0006) (w 0x1a2001c00f0006 0x6b41064005803a 0x360108322800f 0x1fc58481490001))) (q (q (w 0x664027818d0e1a 0x14c05c400180ee 0x182007c0771612 0x1dc000800f0012) (w 0xdac0474001961a 0x1540368535031a 0x2c2448a80b70172 0x1aa2004c0770092)) (q (w 0x18448a80b700aa 0x2c3400080770012 0x60018041040e 0x532004c0410005) (w 0x840328251000a 0x4001801f00ee 0x7140fd4005961a 0x3e0088225044e)))) (q (q (q (w 0x5e18981a30621 0x762e385ff001d 0x3240c481c30419 0x1a012c0cb0b46) (w 0x89c2ac85990312 0x1c15286f8800f 0x94008860b0fe6 0x2cec05280cb044e)) (q (w 0x20400e87dd025a 0x5a003c01d0ff6 0x182c00880270b8e 0x7c33d800707a6) (w 0x1b943ce87b90f22 0xa2c0408a530a42 0xc002800d01c2 0xd341038001161a))) (q (q (w 0x17ac30580b48003 0xe8403b8a910046 0xc290878f0f22 0x2c340268b0d0002) (w 0x2a42002c0e10002 0x16405140079412 0x1f41458a9100e2 0x2c340008003000e)) (q (w 0xb405e4005800a 0x1dc03040079522 0x1a006cb0d000a 0x4002800d0016) (w 0x3cc5868001009a 0x1ca2002c04b0003 0x1c6c38c866f001e 0x6e43ce801c800f)))))) (q (q (q (q (w 0x1c292880f1456 0x10042e385ff02aa 0x1fd459d858b0fba 0x47c01b40078102) (w 0x8ac08080788017 0x20400080730132 0x3651387db0006 0x2c15180cd000d)) (q (w 0xc4078a2b0372 0xf74513800d0002 0x12c5134007800a 0x4c0fc400b8002) (w 0xbc03a83cc801b 0x8f40018a910036 0x2c04c822b027e 0x2e00080070006))) (q (q (w 0x2bc00580191151 0x1f6c0008007001a 0x344ae40098012 0x1c515800100e6) (w 0x1e00287db0012 0x1b043c880810125 0x2bc3ed40098006 0x2e00380010042)) (q (w 0x84001811d0e05 0x2e005800701aa 0x38404c85250011 0x11a004c00102c2) (w 0x2600480070016 0x1a3411681471765 0x1c5c54784230226 0x2e3c38f811f0e32)))) (q (q (q (w 0x26400180210012 0x26000800701c2 0x23418b824f0339 0x29c0fc813d002a) (w 0x1c0c005804701aa 0xc312800101aa 0x7fa001c0070012 0x14942b040098076)) (q (w 0x1c001813b0012 0x1c0108a2b0002 0x47c019400981f2 0x409d868d0e32) (w 0x2400380030042 0x1e000825d0007 0x2ec400180010181 0x600287db000e))) (q (w 0xc940004003864e 0x14940228714800b 0x400180050a42 0x10ece) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h39 h46 h59 h75 h80 h92 h95 h107 h112 h115 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u110 := (R u46 Z2329 46)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1129,(R u107 Z2258 107),Z3759⟩,⟨(R u39 Z320 39),(R u82 Z1319 82),(R (R Z2724 u55 55) u61 61),Z3937⟩,⟨Z656,Z1546,Z2992,(R Z4025 u112 112)⟩,⟨Z924,(R u46 (R u34 Z1923 34) 46),Z3445,(R Z4127 u115 115)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1181 u95 95),(R u46 Z2332 46),Z3826⟩,⟨(R u80 Z397 80),(R (R (R Z1393 u75 75) u95 95) u123 123),Z2779,Z3956⟩,⟨(R u80 Z700 80),(R u98 (R u65 Z1689 65) 98),(R u63 (R u59 Z3029 59) 63),Z4045⟩,⟨(R u18 Z973 18),(R u39 Z2019 39),Z3505,Z4144⟩⟩,⟨⟨Z186,Z1216,(R Z2538 u115 115),Z3879⟩,⟨Z498,Z1490,(R u127 Z2847 127),(R Z3975 u115 115)⟩,⟨(R u80 Z811 80),(R u107 Z1781 107),Z3221,Z4064⟩,⟨Z1038,(R u107 Z2093 107),Z3602,Z4161⟩⟩,⟨⟨Z244,Z1264,Z2652,Z3914⟩,⟨Z622,Z1525,(R Z2910 u128 128),(R Z3999 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z3331,(R Z4086 u112 112)⟩,⟨Z1076,(R u107 Z2207 107),Z3670,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1153 u31 31) u55 55),(R Z2275 u112 112),Z3763⟩,⟨Z332,(R u82 Z1332 82),Z2736,Z3941⟩,⟨Z660,Z1552,Z2998,Z4031⟩,⟨Z941,(R u98 Z1943 98),Z3463,Z4131⟩⟩,⟨⟨(R u65 Z118 65),Z1190,(R u46 Z2341 46),Z3832⟩,⟨(R u1 Z421 1),Z1411,Z2787,Z3960⟩,⟨Z724,(R u34 (R Z1729 u2 2) 34),(R u59 Z3074 59),Z4049⟩,⟨(R u82 Z997 82),Z2028,Z3536,Z4149⟩⟩,⟨⟨Z194,Z1223,(R u34 (R u18 Z2561 18) 34),Z3897⟩,⟨Z513,(R (R Z1499 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),Z3979⟩,⟨(R u80 Z820 80),(R u34 Z1803 34),(R (R (R Z3227 u110 110) u125 125) u128 128),(R Z4070 u112 112)⟩,⟨Z1052,Z2109,Z3615,Z4165⟩⟩,⟨⟨Z282,Z1274,Z2671,Z3918⟩,⟨Z632,Z1530,Z2932,Z4008⟩,⟨(R u18 (R Z900 u2 2) 18),Z1877,Z3341,Z4094⟩,⟨(R u18 Z1087 18),(R (R u107 (R Z2221 u75 75) 107) u123 123),Z3686,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1159,Z2317,Z3794⟩,⟨(R Z348 u103 103),(R u59 Z1350 59),(R Z2748 u125 125),Z3946⟩,⟨Z666,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3010,Z4035⟩,⟨Z960,(R u39 Z1971 39),Z3488,(R (R Z4135 u112 112) u115 115)⟩⟩,⟨⟨(R Z139 u75 75),Z1200,(R u46 Z2345 46),Z3860⟩,⟨(R u65 Z437 65),Z1455,Z2794,Z3965⟩,⟨(R u80 Z752 80),(R u98 Z1737 98),(R Z3097 u64 64),(R Z4056 u112 112)⟩,⟨(R u82 Z1009 82),(R (R Z2058 u103 103) u112 112),Z3543,(R Z4153 u115 115)⟩⟩,⟨⟨(R u65 Z226 65),Z1227,(R u98 (R u82 Z2587 82) 98),Z3902⟩,⟨Z565,Z1503,Z2889,Z3984⟩,⟨(R (R u80 Z828 80) u112 112),(R u98 Z1827 98),Z3317,Z4074⟩,⟨Z1059,(R u98 Z2151 98),Z3620,Z1059⟩⟩,⟨⟨(R Z294 u66 66),Z1285,Z2693,Z3924⟩,⟨Z645,Z1535,Z2958,Z4013⟩,⟨(R u82 Z906 82),Z1898,Z3375,Z4098⟩,⟨(R u82 Z1108 82),Z2236,Z3726,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1176 u95 95),(R (R Z2327 u110 110) u125 125),Z3809⟩,⟨(R Z352 u103 103),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2753,(R Z3952 u112 112)⟩,⟨Z670,Z1659,Z3017,(R Z4041 u112 112)⟩,⟨(R Z969 u115 115),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3495,(R Z4139 u112 112)⟩⟩,⟨⟨Z173,Z1212,(R u127 (R u107 Z2427 107) 127),Z3873⟩,⟨(R u65 Z452 65),(R (R Z1473 u31 31) u61 61),Z2804,Z3971⟩,⟨(R u80 Z805 80),Z1746,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4060⟩,⟨Z1025,Z2064,Z3591,(R Z4157 u115 115)⟩⟩,⟨⟨(R u65 Z233 65),Z1245,(R u59 Z2609 59),Z3908⟩,⟨(R (R Z615 u75 75) u92 92),Z1513,Z2904,Z3991⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),Z3323,Z4078⟩,⟨Z1069,(R u98 Z2163 98),Z3637,Z1069⟩⟩,⟨⟨(R u39 Z309 39),(R u18 Z1293 18),Z2710,(R Z3931 u112 112)⟩,⟨Z650,Z1540,(R (R Z2964 u123 123) u125 125),Z4017⟩,⟨(R u82 Z912 82),(R Z1904 u103 103),Z3422,Z4102⟩,⟨(R u82 Z1115 82),(R Z2247 u43 43),Z3739,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1132,(R u107 Z2259 107),Z3760⟩,⟨Z328,(R u82 Z1322 82),(R (R Z2726 u55 55) u61 61),Z3938⟩,⟨Z657,Z1547,Z2994,Z4027⟩,⟨Z935,(R u98 Z1932 98),Z3446,Z4128⟩⟩,⟨⟨(R u1 Z102 1),Z1182,(R u46 Z2333 46),Z3829⟩,⟨Z402,Z1400,Z2781,Z3957⟩,⟨(R u80 Z709 80),(R u98 (R u65 Z1692 65) 98),(R u63 (R u59 Z3031 59) 63),Z4046⟩,⟨(R u18 Z974 18),(R u39 Z2020 39),Z3506,Z4146⟩⟩,⟨⟨(R Z189 u66 66),Z1217,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨(R Z509 u66 66),(R (R Z1495 u95 95) u125 125),(R (R Z2855 u103 103) u115 115),Z3976⟩,⟨(R u80 Z814 80),(R (R Z1795 u103 103) u115 115),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4065⟩,⟨Z1039,(R u107 Z2102 107),Z3604,Z4162⟩⟩,⟨⟨(R Z272 u2 2),Z1265,Z2653,Z3915⟩,⟨Z628,Z1527,(R Z2911 u128 128),(R Z4000 u112 112)⟩,⟨(R u18 Z886 18),(R u39 Z1854 39),Z3335,Z4090⟩,⟨(R u18 Z1077 18),(R (R u107 Z2217 107) u123 123),Z3680,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1154 u31 31) u55 55),Z2276,Z3764⟩,⟨Z334,Z1341,Z2738,Z3942⟩,⟨Z663,Z1606,Z3003,Z4032⟩,⟨Z948,(R u98 Z1944 98),Z3464,Z4132⟩⟩,⟨⟨(R u65 Z126 65),Z1191,(R u46 Z2342 46),Z3842⟩,⟨(R u1 Z423 1),Z1412,Z2788,Z3961⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1731 98),(R u59 Z3079 59),Z4050⟩,⟨(R u82 Z999 82),Z2031,Z3538,Z4150⟩⟩,⟨⟨(R u1 Z211 1),Z1224,(R u98 (R u82 Z2577 82) 98),Z3899⟩,⟨Z517,Z1500,(R (R Z2883 u55 55) u64 64),Z3980⟩,⟨(R (R u80 Z825 80) u112 112),(R u34 Z1813 34),(R (R Z3229 u110 110) u128 128),Z4071⟩,⟨Z1053,Z2115,Z3617,Z4166⟩⟩,⟨⟨Z287,Z1277,Z2690,Z3919⟩,⟨Z633,Z1532,Z2946,Z4010⟩,⟨(R u82 Z901 82),Z1886,Z3351,Z4095⟩,⟨(R u18 Z1094 18),(R (R u107 (R Z2222 u75 75) 107) u123 123),Z3688,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1161,(R (R Z2323 u110 110) u125 125),Z3800⟩,⟨(R Z349 u103 103),(R u59 Z1351 59),(R Z2750 u125 125),Z3947⟩,⟨Z667,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3013,Z4036⟩,⟨(R Z965 u115 115),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3489,(R Z4136 u112 112)⟩⟩,⟨⟨(R Z164 u2 2),Z1202,(R u46 Z2354 46),Z3861⟩,⟨(R u65 Z440 65),(R (R Z1469 u31 31) u61 61),Z2795,Z3966⟩,⟨(R u80 Z754 80),(R u98 Z1739 98),Z3111,Z4057⟩,⟨(R u82 Z1012 82),(R (R Z2059 u103 103) u112 112),Z3553,(R Z4154 u115 115)⟩⟩,⟨⟨(R u65 Z227 65),Z1228,(R u59 Z2602 59),Z3903⟩,⟨Z575,Z1504,Z2891,Z3985⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1828 98),Z3318,Z4075⟩,⟨Z1063,(R u98 Z2152 98),Z3632,Z1063⟩⟩,⟨⟨(R Z296 u66 66),Z1286,(R Z2696 u115 115),Z3925⟩,⟨Z646,Z1536,(R (R Z2959 u123 123) u125 125),Z4014⟩,⟨(R u82 Z907 82),(R Z1899 u103 103),Z3395,Z4099⟩,⟨(R u82 Z1109 82),Z2240,Z3729,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1177 u95 95),(R Z2328 u125 125),Z3813⟩,⟨(R Z377 u16 16),(R (R (R (R Z1390 u75 75) u92 92) u95 95) u123 123),Z2755,Z3953⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R u63 (R u59 Z3019 59) 63),Z4042⟩,⟨Z970,Z2011,Z3496,(R Z4140 u112 112)⟩⟩,⟨⟨Z177,Z1213,(R u46 Z2446 46),Z3874⟩,⟨(R Z455 u75 75),Z1478,Z2805,(R Z3972 u112 112)⟩,⟨(R u80 Z806 80),(R u39 Z1752 39),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4061⟩,⟨Z1027,Z2083,Z3594,Z4158⟩⟩,⟨⟨(R u65 Z237 65),Z1254,(R u59 Z2614 59),(R Z3909 u112 112)⟩,⟨Z618,Z1514,(R Z2906 u128 128),Z3992⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),Z3325,Z4083⟩,⟨Z1070,(R u107 Z2197 107),Z3639,Z1070⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1299 18),Z2719,(R Z3934 u115 115)⟩,⟨Z652,Z1541,Z2965,Z4019⟩,⟨(R u82 Z914 82),Z1905,Z3424,(R Z4124 u112 112)⟩,⟨(R u82 Z1119 82),(R u107 Z2252 107),Z3745,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z1150 u31 31),Z2265,Z3761⟩,⟨Z329,(R u82 Z1323 82),Z2730,Z3939⟩,⟨Z658,Z1548,Z2995,(R Z4028 u115 115)⟩,⟨Z936,(R u98 Z1937 98),Z3460,Z4129⟩⟩,⟨⟨(R u1 Z103 1),Z1184,(R u46 Z2335 46),Z3830⟩,⟨(R u1 Z417 1),Z1406,Z2782,Z3958⟩,⟨(R u80 Z711 80),(R u98 (R u65 Z1694 65) 98),(R u63 (R u59 Z3036 59) 63),Z4047⟩,⟨(R u18 Z981 18),(R u39 Z2021 39),Z3521,Z4147⟩⟩,⟨⟨(R Z191 u66 66),Z1218,(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨(R Z510 u66 66),(R (R Z1496 u95 95) u125 125),Z2859,Z3977⟩,⟨(R u80 Z815 80),Z1799,(R (R Z3225 u125 125) u128 128),Z4066⟩,⟨Z1046,(R u107 Z2103 107),Z3613,Z4163⟩⟩,⟨⟨Z275,Z1268,Z2654,Z3916⟩,⟨Z630,Z1528,Z2912,(R Z4005 u115 115)⟩,⟨(R u18 Z887 18),(R u39 Z1855 39),Z3337,(R Z4091 u115 115)⟩,⟨(R u18 Z1081 18),(R (R u107 (R Z2219 u75 75) 107) u123 123),Z3682,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1155 u31 31) u55 55),(R u46 Z2285 46),Z3784⟩,⟨Z340,(R u59 Z1345 59),Z2742,Z3944⟩,⟨Z664,(R (R Z1628 u31 31) u64 64),Z3004,Z4033⟩,⟨Z949,(R u98 Z1950 98),Z3465,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1192,(R u46 Z2343 46),Z3848⟩,⟨(R u1 Z426 1),Z1413,Z2789,Z3962⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1735 98),(R u59 Z3080 59),Z4052⟩,⟨(R u82 Z1000 82),Z2053,Z3540,Z4151⟩⟩,⟨⟨(R u1 Z212 1),Z1225,(R u98 (R u82 Z2583 82) 98),Z3900⟩,⟨Z518,Z1501,(R (R Z2884 u55 55) u64 64),Z3982⟩,⟨(R (R u80 Z826 80) u112 112),(R u34 Z1814 34),(R u127 Z3260 127),Z4072⟩,⟨Z1057,(R u46 (R u34 Z2128 34) 46),Z3618,Z4167⟩⟩,⟨⟨Z288,Z1280,Z2691,Z3921⟩,⟨Z634,Z1533,Z2947,Z4011⟩,⟨(R u82 Z902 82),Z1887,Z3353,Z4096⟩,⟨(R u82 Z1103 82),Z2223,Z3706,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1167,(R (R Z2325 u110 110) u125 125),Z3801⟩,⟨(R Z350 u103 103),(R u59 Z1361 59),(R Z2751 u125 125),Z3948⟩,⟨Z668,(R u80 Z1646 80),Z3015,Z4037⟩,⟨(R Z966 u115 115),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3491,(R Z4137 u112 112)⟩⟩,⟨⟨(R Z165 u2 2),Z1210,(R u127 (R u107 Z2420 107) 127),Z3866⟩,⟨(R u65 Z449 65),(R (R Z1470 u31 31) u61 61),Z2801,Z3967⟩,⟨(R (R Z776 u75 75) u95 95),(R u98 Z1740 98),(R (R Z3118 u123 123) u128 128),Z4058⟩,⟨(R Z1021 u92 92),(R (R Z2061 u103 103) u112 112),Z3560,(R Z4155 u115 115)⟩⟩,⟨⟨(R u65 Z231 65),Z1231,(R u59 Z2603 59),Z3904⟩,⟨(R Z591 u16 16),Z1510,Z2892,Z3986⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),Z3319,Z4076⟩,⟨Z1064,(R u98 Z2157 98),Z3633,Z1064⟩⟩,⟨⟨Z300,Z1288,(R Z2697 u115 115),Z3927⟩,⟨Z647,Z1538,(R (R Z2960 u123 123) u125 125),Z4015⟩,⟨(R u82 Z909 82),(R Z1900 u103 103),Z3397,Z4100⟩,⟨(R u82 Z1113 82),Z2241,Z3733,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1179 u95 95),(R u46 Z2330 46),Z3816⟩,⟨(R Z378 u16 16),(R (R (R Z1391 u75 75) u92 92) u123 123),Z2776,Z3954⟩,⟨Z679,(R u34 (R u1 Z1666 1) 34),(R u63 (R u59 Z3023 59) 63),Z4043⟩,⟨(R u18 Z971 18),(R u39 Z2013 39),Z3498,(R Z4141 u115 115)⟩⟩,⟨⟨Z184,Z1214,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3875⟩,⟨Z462,Z1479,(R u127 Z2834 127),Z3973⟩,⟨(R u80 Z808 80),(R u39 Z1765 39),Z3177,Z4062⟩,⟨Z1032,(R Z2088 u43 43),Z3595,Z4159⟩⟩,⟨⟨(R u65 Z238 65),Z1259,(R Z2617 u55 55),(R Z3912 u115 115)⟩,⟨Z620,Z1515,(R Z2907 u128 128),Z3997⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),Z3327,Z4084⟩,⟨Z1072,(R u107 Z2198 107),Z3641,Z1072⟩⟩,⟨⟨(R u39 Z315 39),(R u18 Z1303 18),(R (R Z2721 u55 55) u61 61),Z3935⟩,⟨Z653,Z1542,Z2989,Z4021⟩,⟨(R u82 (R Z916 u66 66) 82),(R u46 (R u34 Z1910 34) 46),Z3427,Z4125⟩,⟨(R u82 Z1120 82),(R u107 Z2253 107),Z3756,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1151 u31 31) u55 55),Z2269,Z3762⟩,⟨Z331,(R u82 Z1331 82),Z2733,Z3940⟩,⟨Z659,Z1551,Z2997,Z4030⟩,⟨Z938,(R u98 Z1938 98),Z3462,Z4130⟩⟩,⟨⟨(R u65 Z117 65),Z1187,(R u46 Z2339 46),Z3831⟩,⟨(R u1 Z420 1),Z1407,Z2783,Z3959⟩,⟨(R Z722 u110 110),(R u98 (R u65 Z1695 65) 98),Z3071,Z4048⟩,⟨(R u18 Z985 18),Z2025,Z3524,Z4148⟩⟩,⟨⟨(R Z193 u66 66),Z1222,(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨(R Z511 u66 66),(R (R Z1497 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),Z3978⟩,⟨(R u80 Z817 80),(R u34 Z1801 34),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4069⟩,⟨Z1051,(R u107 Z2106 107),Z3614,Z4164⟩⟩,⟨⟨Z276,Z1273,Z2664,Z3917⟩,⟨Z631,Z1529,(R u59 Z2926 59),(R Z4006 u115 115)⟩,⟨(R u18 Z890 18),(R u39 Z1866 39),Z3339,(R Z4092 u115 115)⟩,⟨(R u18 Z1083 18),(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3684,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1156,(R (R Z2302 u47 47) u61 61),Z3793⟩,⟨Z343,Z1349,(R Z2747 u125 125),Z3945⟩,⟨Z665,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3007,Z4034⟩,⟨Z951,(R Z1955 u110 110),Z3467,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1197,(R u46 Z2344 46),Z3854⟩,⟨Z429,Z1447,Z2793,Z3964⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1736 98),(R u59 Z3081 59),Z4055⟩,⟨(R u82 Z1008 82),Z2056,Z3542,Z4152⟩⟩,⟨⟨(R u1 Z213 1),Z1226,(R u98 (R u82 Z2586 82) 98),Z3901⟩,⟨(R Z536 u43 43),Z1502,Z2886,Z3983⟩,⟨(R (R u80 Z827 80) u112 112),(R u98 Z1826 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4073 u115 115)⟩,⟨Z1058,(R u98 Z2145 98),Z3619,Z1058⟩⟩,⟨⟨Z289,Z1282,Z2692,Z3923⟩,⟨Z643,Z1534,Z2948,Z4012⟩,⟨(R u82 Z903 82),Z1888,Z3355,Z4097⟩,⟨(R u82 Z1107 82),Z2235,Z3725,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1168,(R (R Z2326 u110 110) u125 125),Z3803⟩,⟨(R Z351 u103 103),(R (R (R Z1388 u75 75) u92 92) u95 95),(R Z2752 u125 125),Z3951⟩,⟨Z669,(R (R (R Z1654 u92 92) u95 95) u128 128),Z3016,Z4040⟩,⟨(R Z967 u115 115),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3493,(R Z4138 u112 112)⟩⟩,⟨⟨Z172,Z1211,(R u127 Z2424 127),Z3868⟩,⟨(R u65 Z450 65),(R (R Z1471 u31 31) u61 61),Z2802,Z3968⟩,⟨(R u80 Z804 80),(R u98 (R Z1745 u66 66) 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4059 u115 115)⟩,⟨Z1023,(R (R Z2062 u103 103) u112 112),Z3589,(R Z4156 u115 115)⟩⟩,⟨⟨(R u65 Z232 65),Z1235,(R u59 Z2608 59),Z3905⟩,⟨(R u80 Z604 80),Z1512,Z2898,Z3988⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),Z3321,Z4077⟩,⟨Z1065,(R u98 Z2158 98),Z3635,Z1065⟩⟩,⟨⟨Z308,(R u18 Z1290 18),Z2700,Z3930⟩,⟨Z648,Z1539,(R (R Z2961 u123 123) u125 125),Z4016⟩,⟨(R u82 Z910 82),(R Z1901 u103 103),Z3405,Z4101⟩,⟨(R u82 Z1114 82),Z2242,Z3735,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1180 u95 95),(R u46 Z2331 46),Z3823⟩,⟨(R u80 Z396 80),(R (R (R (R Z1392 u75 75) u92 92) u95 95) u123 123),Z2778,(R Z3955 u115 115)⟩,⟨(R u46 Z681 46),(R u34 (R u1 Z1668 1) 34),(R u63 (R u59 Z3025 59) 63),(R Z4044 u115 115)⟩,⟨(R u18 Z972 18),(R u39 Z2016 39),Z3500,(R Z4142 u115 115)⟩⟩,⟨⟨Z185,Z1215,(R Z2537 u115 115),Z3878⟩,⟨Z486,Z1481,(R u127 Z2841 127),Z3974⟩,⟨(R u80 Z809 80),(R Z1770 u43 43),(R (R Z3199 u61 61) u64 64),Z4063⟩,⟨Z1037,(R u107 Z2091 107),Z3596,Z4160⟩⟩,⟨⟨(R u65 Z239 65),Z1262,Z2647,Z3913⟩,⟨Z621,Z1516,(R Z2909 u128 128),Z3998⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,Z3328,(R Z4085 u112 112)⟩,⟨Z1074,(R u107 Z2201 107),Z3642,Z1074⟩⟩,⟨⟨(R u39 Z318 39),(R u18 Z1305 18),(R (R Z2722 u55 55) u61 61),Z3936⟩,⟨Z654,Z1545,Z2990,Z4024⟩,⟨Z917,(R u46 (R u34 Z1922 34) 46),Z3439,Z4126⟩,⟨(R u82 Z1121 82),(R u107 Z2257 107),Z3758,(R u82 Z1121 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
