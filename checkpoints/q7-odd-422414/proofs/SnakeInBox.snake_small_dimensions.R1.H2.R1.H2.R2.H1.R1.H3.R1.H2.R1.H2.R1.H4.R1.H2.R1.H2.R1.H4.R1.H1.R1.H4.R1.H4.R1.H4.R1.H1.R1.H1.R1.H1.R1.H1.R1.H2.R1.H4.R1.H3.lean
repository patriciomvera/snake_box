import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2526919 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12550758555) (lf 2072701) (lf 141838208024582)) (node (lf 118209782145171) (lf 1504253957957566478) (lf 3293509) (lf 118209782145171)) (node (lf 15637815465) (lf 1859683) (lf 3441023) (lf 15637815465)) (node (lf 100617462112403) (lf 13577380161132188991536) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 5033287691) (lf 4228309039) (lf 1056831) (lf 5033287691)) (node (lf 50031738707979) (lf 118211795902611) (lf 3391835) (lf 50031738707979)) (node (lf 129204361715851) (lf 1908841) (lf 133053390143546) (lf 129204361715851)) (node (lf 12685090997) (lf 1666395090623021106) (lf 12685090997) (lf 12685090997))) (node (node (lf 122887) (lf 127008023044231) (lf 3383707) (lf 122887)) (node (lf 160532187676712) (lf 12617996333166656897094) (lf 3391851) (lf 160532187676712)) (node (lf 34637770743847) (lf 136904835670185) (lf 2064508) (lf 34637770743847)) (node (lf 101167352135846) (lf 136905641320661) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 12013756563) (lf 129207314784459) (lf 3506479) (lf 12013756563)) (node (lf 127005875314855) (lf 136354006204616) (lf 3178869) (lf 127005875314855)) (node (lf 7583703087) (lf 68727060930667) (lf 7583703087) (lf 7583703087)) (node (lf 16711622837) (lf 136904835801273) (lf 16711622837) (lf 16711622837)))) (node (node (node (lf 9799024774) (lf 4094124077) (lf 14020102025498824900700) (lf 9799024774)) (node (lf 118209782145159) (lf 7583965261) (lf 3359055) (lf 118209782145159)) (node (lf 58827026571307) (lf 16242229475) (lf 119858445107246) (lf 58827026571307)) (node (lf 133602945163411) (lf 132507057856689) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 10403045515) (lf 12617973936) (lf 8658067569) (lf 10403045515)) (node (lf 14698111115) (lf 1089990970819895442) (lf 3539291) (lf 14698111115)) (node (lf 1417261) (lf 66527500755017) (lf 133055269191766) (lf 1417261)) (node (lf 16443220149) (lf 134706483585203) (lf 16443220149) (lf 16443220149))) (node (node (lf 95667109314694) (lf 99135754527527676485877768) (lf 3490073) (lf 95667109314694)) (node (lf 12081004712) (lf 119311441748167) (lf 3375473) (lf 12081004712)) (node (lf 11142112669538808283150) (lf 1925227) (lf 136354877866086) (lf 11142112669538808283150)) (node (lf 1515577) (lf 136905641074869) (lf 1515577) (lf 1515577))) (node (node (lf 172051) (lf 7315497035) (lf 3473719) (lf 172051)) (node (lf 127005875298439) (lf 12765570287955624935450) (lf 3424633) (lf 127005875298439)) (node (lf 132503030849709) (lf 68727060930637) (lf 132503030849709) (lf 132503030849709)) (node (lf 33539064422427) (lf 136904768684216) (lf 33539064422427) (lf 33539064422427)))) (node (node (node (lf 13355835527) (lf 12685107381) (lf 16980549869) (lf 13355835527)) (node (lf 1261056277933637640) (lf 1728595) (lf 3490127) (lf 1261056277933637640)) (node (lf 58827831861259) (lf 1612345848116297766) (lf 1490998) (lf 58827831861259)) (node (lf 1089973376486105234) (lf 132506722107568) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 7453250302387237781643) (lf 1745101) (lf 3293443) (lf 7453250302387237781643)) (node (lf 6241345549) (lf 7852499029) (lf 3408231) (lf 6241345549)) (node (lf 12684992683) (lf 13282196226605859799080) (lf 126458467762266) (lf 12684992683)) (node (lf 11437260579666835947542) (lf 2007157) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 1204243) (lf 14564335817) (lf 3309861) (lf 1204243)) (node (lf 56628540153895) (lf 118761685926038) (lf 3482023) (lf 56628540153895)) (node (lf 96218744414351) (lf 1630362445917470794) (lf 138554169589866) (lf 96218744414351)) (node (lf 8120639543) (lf 70926621024313) (lf 8120639543) (lf 8120639543))) (node (node (lf 1237015) (lf 15906480331) (lf 3391803) (lf 1237015)) (node (lf 1035927981531652230) (lf 1810525) (lf 3375485) (lf 1035927981531652230)) (node (lf 16174686381) (lf 132507057873069) (lf 16174686381) (lf 16174686381)) (node (lf 11584834534455803985946) (lf 2072763) (lf 11584834534455803985946) (lf 11584834534455803985946)))) (node (node (node (lf 73735) (lf 16980091053) (lf 16980353213) (lf 73735)) (node (lf 3959644171) (lf 63227757748243) (lf 3424599) (lf 3959644171)) (node (lf 129204361732267) (lf 127558852821190) (lf 1523770) (lf 129204361732267)) (node (lf 7852204085) (lf 64329148424243) (lf 7852204085) (lf 7852204085))) (node (node (lf 1171471) (lf 6912925767) (lf 3449251) (lf 1171471)) (node (lf 1269911) (lf 16443449557) (lf 3539303) (lf 1269911)) (node (lf 12684992653) (lf 136904835915977) (lf 1917034) (lf 12684992653)) (node (lf 101717107957911) (lf 68727597867093) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 14161191059) (lf 6107537483) (lf 3359023) (lf 14161191059)) (node (lf 56628540137479) (lf 8120901719) (lf 3424627) (lf 56628540137479)) (node (lf 96768768655502) (lf 15906726059) (lf 136355683172466) (lf 96768768655502)) (node (lf 136901614297269) (lf 13872528070709319761976) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 5838659591) (lf 5436432455) (lf 3522875) (lf 5838659591)) (node (lf 11879653543) (lf 121510666338508) (lf 3539325) (lf 11879653543)) (node (lf 63225610018867) (lf 1135037413930401964) (lf 63225610018867) (lf 63225610018867)) (node (lf 12685107371) (lf 1925339) (lf 12685107371) (lf 12685107371))))) (node (node (node (node (lf 1138823) (lf 846779546229620890) (lf 70926889492541) (lf 1138823)) (node (lf 12282159239) (lf 1504253957957533710) (lf 3342661) (lf 12282159239)) (node (lf 15637881001) (lf 63229100089443) (lf 3473791) (lf 15637881001)) (node (lf 133602945179827) (lf 13577312604388730732592) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 2885902347) (lf 1548473) (lf 778303) (lf 2885902347)) (node (lf 12550627475) (lf 133605361377491) (lf 3440987) (lf 12550627475)) (node (lf 837765199746654346) (lf 66528037642343) (lf 136351925076026) (lf 837765199746654346)) (node (lf 12416622741) (lf 16443662563) (lf 12416622741) (lf 12416622741))) (node (node (lf 385039) (lf 117661167575174) (lf 3490065) (lf 385039)) (node (lf 1417385) (lf 12617996333166656897046) (lf 3457387) (lf 1417385)) (node (lf 11142112670088899674150) (lf 1080992019110232232) (lf 128658296356966) (lf 11142112670088899674150)) (node (lf 101167352135830) (lf 136905641320629) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 14161240211) (lf 128656552321162) (lf 3522863) (lf 14161240211)) (node (lf 100617059360903) (lf 1794139) (lf 3309941) (lf 100617059360903)) (node (lf 7583703085) (lf 62129722712109) (lf 7583703085) (lf 7583703085)) (node (lf 16711622825) (lf 136905574121688) (lf 16711622825) (lf 16711622825)))) (node (node (node (lf 1543626759) (lf 8389107771) (lf 14020102025498824900668) (lf 1543626759)) (node (lf 3825393673) (lf 925777) (lf 3408207) (lf 3825393673)) (node (lf 58827831877675) (lf 16242262243) (lf 1425454) (lf 58827831877675)) (node (lf 837769598330101906) (lf 132506990739664) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 11476787339) (lf 178126521466952) (lf 8658034801) (lf 11476787339)) (node (lf 14698373275) (lf 6241820755) (lf 3318163) (lf 14698373275)) (node (lf 4094009387) (lf 66527500754985) (lf 136353804124246) (lf 4094009387)) (node (lf 9002857885867424759956) (lf 16309313715) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 1225023080049508360) (lf 14027399367) (lf 3490077) (lf 1225023080049508360)) (node (lf 1368103) (lf 119311441649815) (lf 3408241) (lf 1368103)) (node (lf 97318524510375) (lf 59930565173323) (lf 138553901154406) (lf 97318524510375)) (node (lf 3825655861) (lf 1117027414004367540) (lf 3825655861) (lf 3825655861))) (node (node (lf 434197) (lf 6241787981) (lf 3506487) (lf 434197)) (node (lf 819750800968704134) (lf 12765570287405265141786) (lf 3449251) (lf 819750800968704134)) (node (lf 11879702697) (lf 68727060930605) (lf 11879702697) (lf 11879702697)) (node (lf 34638576115755) (lf 2072819) (lf 34638576115755) (lf 34638576115755)))) (node (node (node (lf 11208417415) (lf 12685107373) (lf 16980549821) (lf 11208417415)) (node (lf 1269787) (lf 63227757764691) (lf 3539279) (lf 1269787)) (node (lf 10994520702001000833034) (lf 1612345848116068390) (lf 126456051843126) (lf 10994520702001000833034)) (node (lf 1089973376620322962) (lf 1085497268139327664) (lf 1089973376620322962) (lf 1089973376620322962))) (node (node (lf 106507) (lf 14228750536) (lf 3326211) (lf 106507)) (node (lf 6241624077) (lf 14564368595) (lf 3424615) (lf 6241624077)) (node (lf 15906218155) (lf 136905372803303) (lf 131956025983066) (lf 15906218155)) (node (lf 11437260579666835849238) (lf 68727597867123) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 5570256915) (lf 15638077641) (lf 3326245) (lf 5570256915)) (node (lf 30239724199943) (lf 118761685827734) (lf 3539313) (lf 30239724199943)) (node (lf 792729753094504590) (lf 1630362445917470762) (lf 133057014022256) (lf 792729753094504590)) (node (lf 8120639541) (lf 13872528070710125199448) (lf 8120639541) (lf 8120639541))) (node (node (lf 3691175955) (lf 14832771277) (lf 3440955) (lf 3691175955)) (node (lf 3288670247) (lf 8389369947) (lf 3391869) (lf 3288670247)) (node (lf 16174686377) (lf 139104396091597) (lf 16174686377) (lf 16174686377)) (node (lf 11584834533905444192282) (lf 1990891) (lf 11584834533905444192282) (lf 11584834533905444192282)))) (node (node (node (lf 335881) (lf 1135011022429913260) (lf 139104664527037) (lf 335881)) (node (lf 6107127819) (lf 63228026183699) (lf 3473751) (lf 6107127819)) (node (lf 102815948431499) (lf 127558852821158) (lf 126456320278586) (lf 102815948431499)) (node (lf 12416622771) (lf 1666395641519816786) (lf 12416622771) (lf 12416622771))) (node (node (lf 3154239499) (lf 6912794631) (lf 3482023) (lf 3154239499)) (node (lf 1269903) (lf 14564368533) (lf 3178857) (lf 1269903)) (node (lf 15906349229) (lf 136904835915945) (lf 1966192) (lf 15906349229)) (node (lf 101717107859607) (lf 68727597867061) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 10403111059) (lf 7181393995) (lf 3408175) (lf 10403111059)) (node (lf 100617059377319) (lf 136903762043093) (lf 3473779) (lf 100617059377319)) (node (lf 96218677297294) (lf 15772442795) (lf 138554706460786) (lf 96218677297294)) (node (lf 12416639145) (lf 136905641238745) (lf 12416639145) (lf 12416639145))) (node (node (lf 5838921751) (lf 6375956551) (lf 3350935) (lf 5838921751)) (node (lf 12416524455) (lf 6376087639) (lf 3359103) (lf 12416524455)) (node (lf 63225878454323) (lf 1974385) (lf 63225878454323) (lf 63225878454323)) (node (lf 102816351084699) (lf 1925307) (lf 102816351084699) (lf 102816351084699))))) (node (node (node (node (lf 1204359) (lf 1548349) (lf 68727329366109) (lf 1204359)) (node (lf 14429642887) (lf 1504253957554880526) (lf 3490121) (lf 14429642887)) (node (lf 1400875) (lf 133606435250403) (lf 3506559) (lf 1400875)) (node (lf 102816619585683) (lf 13577380161132188794928) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 5033517067) (lf 1548465) (lf 210015311609918) (lf 5033517067)) (node (lf 14698111123) (lf 120410953375891) (lf 3473755) (lf 14698111123)) (node (lf 1053944578930204810) (lf 62129454243913) (lf 138550948364346) (lf 1053944578930204810)) (node (lf 16443187381) (lf 16443662515) (lf 16443187381) (lf 16443187381))) (node (node (lf 11745222795) (lf 126457260597382) (lf 3522833) (lf 11745222795)) (node (lf 1482921) (lf 12617996333166656798742) (lf 3506539) (lf 1482921)) (node (lf 11142112670088899674126) (lf 1117020816129196200) (lf 131956831289446) (lf 11142112670088899674126)) (node (lf 101167352037526) (lf 139104933028053) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 14161436819) (lf 1679437) (lf 3408183) (lf 14161436819)) (node (lf 127005875364007) (lf 12765570287955625001034) (lf 3375481) (lf 127005875364007)) (node (lf 7583703081) (lf 68726792478797) (lf 7583703081) (lf 7583703081)) (node (lf 1116994424628740264) (lf 136905574121656) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 10134610055) (lf 8389107765) (lf 14020102025498824769596) (lf 10134610055)) (node (lf 1261038683465875464) (lf 7583965257) (lf 3440975) (lf 1261038683465875464)) (node (lf 58827831894059) (lf 1892455) (lf 102266795671606) (lf 58827831894059)) (node (lf 1089973376620331187) (lf 132506990739632) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 13624270987) (lf 1679561) (lf 3162371) (lf 13624270987)) (node (lf 981886983751221386) (lf 7852433491) (lf 3514795) (lf 981886983751221386)) (node (lf 7315234859) (lf 66528037642313) (lf 138552827412566) (lf 7315234859)) (node (lf 1499191) (lf 16309182643) (lf 1499191) (lf 1499191))) (node (node (lf 1225023082331226124) (lf 14564270279) (lf 3522845) (lf 1225023082331226124)) (node (lf 30239724216359) (lf 118211661586583) (lf 3441009) (lf 30239724216359)) (node (lf 97318524510351) (lf 59930564976683) (lf 131957099724906) (lf 97318524510351)) (node (lf 66524279136309) (lf 1135041812513849524) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 14228299922) (lf 7315628109) (lf 3522871) (lf 14228299922)) (node (lf 1035923583082487942) (lf 14698569883) (lf 3473785) (lf 1035923583082487942)) (node (lf 132503030849705) (lf 139104396091627) (lf 132503030849705) (lf 132503030849705)) (node (lf 11584834534455804051498) (lf 2072811) (lf 11584834534455804051498) (lf 11584834534455804051498)))) (node (node (node (lf 13355901063) (lf 16980091067) (lf 16980484317) (lf 13355901063)) (node (lf 3959644179) (lf 63228026200147) (lf 3359063) (lf 3959644179)) (node (lf 102816082665643) (lf 1612345298024710182) (lf 133053121708086) (lf 102816082665643)) (node (lf 1482805) (lf 1990771) (lf 1482805) (lf 1482805))) (node (node (lf 368653) (lf 1630279) (lf 3350935) (lf 368653)) (node (lf 1279072875734843412) (lf 16443416787) (lf 3457383) (lf 1279072875734843412)) (node (lf 12685025453) (lf 132506789404873) (lf 133055537627226) (lf 12685025453)) (node (lf 11437260579116744491030) (lf 68727329415253) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 10134659219) (lf 15638143177) (lf 3162411) (lf 10134659219)) (node (lf 56628540203047) (lf 118211594469526) (lf 3359091) (lf 56628540203047)) (node (lf 96768768688294) (lf 1630362445917274154) (lf 136355548954736) (lf 96768768688294)) (node (lf 8120639529) (lf 13872528070710125199416) (lf 8120639529) (lf 8120639529))) (node (node (lf 5838659603) (lf 15906513101) (lf 3473723) (lf 5838659603)) (node (lf 7046766631) (lf 8389369941) (lf 3416479) (lf 7046766631)) (node (lf 1080961229026328744) (lf 139104396091565) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103916399648939) (lf 1990875) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 598025) (lf 4228341815) (lf 1139544861982818492) (lf 598025)) (node (lf 6107389979) (lf 120410953392339) (lf 3490135) (lf 6107389979)) (node (lf 102816082649227) (lf 127558852591782) (lf 128655343566906) (lf 102816082649227)) (node (lf 12685058227) (lf 1666395641519816754) (lf 12685058227) (lf 12685058227))) (node (node (lf 122891) (lf 56630687883271) (lf 3514795) (lf 122891)) (node (lf 1237135) (lf 1761367) (lf 3309929) (lf 1237135)) (node (lf 8707709976289488486540) (lf 136905372803273) (lf 1982578) (lf 8707709976289488486540)) (node (lf 100617327796375) (lf 13724936103172250435636) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 12013723795) (lf 6107521035) (lf 3440943) (lf 12013723795)) (node (lf 127005338443943) (lf 136903762043081) (lf 3506547) (lf 127005338443943)) (node (lf 1450033) (lf 1062978719843958954) (lf 138555109113976) (lf 1450033)) (node (lf 16711622839) (lf 136905641238713) (lf 16711622839) (lf 16711622839))) (node (node (lf 12282159251) (lf 1504253957957566534) (lf 3547567) (lf 12282159251)) (node (lf 15637749927) (lf 778331) (lf 3383707) (lf 15637749927)) (node (lf 63225878470707) (lf 62129722695761) (lf 63225878470707) (lf 63225878470707)) (node (lf 12550824107) (lf 1794235) (lf 12550824107) (lf 12550824107))))) (node (node (node (node (lf 1204363) (lf 4094124085) (lf 68727329366077) (lf 1204363)) (node (lf 14429905047) (lf 1712209) (lf 3539273) (lf 14429905047)) (node (lf 32438747504683) (lf 15705358563) (lf 3539327) (lf 32438747504683)) (node (lf 133603213631667) (lf 13577380161131920359472) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 9597722763) (lf 1515697) (lf 8658067577) (lf 9597722763)) (node (lf 12550627467) (lf 133605092909203) (lf 3490139) (lf 12550627467)) (node (lf 1053944579064422538) (lf 62129454243881) (lf 1753174) (lf 1053944579064422538)) (node (lf 12685058197) (lf 134706483716307) (lf 12685058197) (lf 12685058197))) (node (node (lf 11745222791) (lf 7047028807) (lf 3473689) (lf 11745222791)) (node (lf 1482925) (lf 12617996332616565440534) (lf 3539307) (lf 1482925)) (node (lf 11142112670088899641358) (lf 1117024664621220008) (lf 133056342933606) (lf 11142112670088899641358)) (node (lf 100617260679318) (lf 139104933028021) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 7748434236364146507923) (lf 6241755211) (lf 3424567) (lf 7748434236364146507923)) (node (lf 127005338427527) (lf 12765570287955625000986) (lf 3408249) (lf 127005338427527)) (node (lf 11879702701) (lf 68726792478765) (lf 11879702701) (lf 11879702701)) (node (lf 1531963) (lf 136905573990584) (lf 1531963) (lf 1531963)))) (node (node (node (lf 11208351879) (lf 8389107757) (lf 14020102025498287898684) (lf 11208351879)) (node (lf 1261056277933637652) (lf 14027423944) (lf 3457359) (lf 1261056277933637652)) (node (lf 58827026554891) (lf 1612345848116297798) (lf 119858981978166) (lf 58827026554891)) (node (lf 1089971177462849682) (lf 132506990543024) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 11476885643) (lf 1745097) (lf 3187075) (lf 11476885643)) (node (lf 4093861909) (lf 5704933397) (lf 3359079) (lf 4093861909)) (node (lf 11879686315) (lf 66528037642281) (lf 1785946) (lf 11879686315)) (node (lf 11437260579666835947558) (lf 1099011914909499570) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 1225023082331226120) (lf 15638012103) (lf 3178789) (lf 1225023082331226120)) (node (lf 56628003282983) (lf 118761685926086) (lf 3457393) (lf 56628003282983)) (node (lf 97318524477583) (lf 58830516477995) (lf 136355146301546) (lf 97318524477583)) (node (lf 3825655849) (lf 2039929) (lf 3825655849) (lf 3825655849))) (node (node (lf 14228553877) (lf 14027432139) (lf 3359035) (lf 14228553877)) (node (lf 1035927981128999046) (lf 990912328639266970) (lf 3187075) (lf 1035927981128999046)) (node (lf 16174686383) (lf 132507057873101) (lf 16174686383) (lf 16174686383)) (node (lf 11584834534455804051482) (lf 2072795) (lf 11584834534455804051482) (lf 11584834534455804051482)))) (node (node (node (lf 13356032135) (lf 16980091061) (lf 16980484285) (lf 13356032135)) (node (lf 6107127827) (lf 63228026216531) (lf 3408215) (lf 6107127827)) (node (lf 96218878664843) (lf 128108608413863) (lf 119859250413626) (lf 96218878664843)) (node (lf 4094074931) (lf 64329148555347) (lf 4094074931) (lf 4094074931))) (node (node (lf 13691363466) (lf 6912811079) (lf 3416479) (lf 13691363466)) (node (lf 1279072875734843404) (lf 14832836821) (lf 3506535) (lf 1279072875734843404)) (node (lf 15906250925) (lf 132506789404841) (lf 1884262) (lf 15906250925)) (node (lf 101717107957927) (lf 68727329415221) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 10403094675) (lf 1663051) (lf 3309867) (lf 10403094675)) (node (lf 56628003266567) (lf 1777753) (lf 3391859) (lf 56628003266567)) (node (lf 96768768688270) (lf 1630361895557480490) (lf 138554572243056) (lf 96768768688270)) (node (lf 12416639157) (lf 13872528070710125068344) (lf 12416639157) (lf 12416639157))) (node (node (lf 3691175943) (lf 15906611405) (lf 3506491) (lf 3691175943)) (node (lf 7046832169) (lf 8389369933) (lf 3473789) (lf 7046832169)) (node (lf 1466419) (lf 132507057627309) (lf 1466419) (lf 1466419)) (node (lf 12685107379) (lf 1990843) (lf 12685107379) (lf 12685107379)))) (node (node (node (lf 1138699) (lf 4228341807) (lf 1056863) (lf 1138699)) (node (lf 50031738707987) (lf 133605092925651) (lf 3359067) (lf 50031738707987)) (node (lf 129205167055019) (lf 127008761233574) (lf 131953878499386) (lf 129205167055019)) (node (lf 16443154611) (lf 1666395641519685682) (lf 16443154611) (lf 16443154611))) (node (node (lf 3154239495) (lf 127008023060679) (lf 3547567) (lf 3154239495)) (node (lf 10335993998) (lf 48934106587207) (lf 3359083) (lf 10335993998)) (node (lf 1433647) (lf 136905372803241) (lf 2031736) (lf 1433647)) (node (lf 828762948696850582) (lf 139104933028083) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 14161207443) (lf 7181262859) (lf 3457327) (lf 14161207443)) (node (lf 100616656707719) (lf 119311374647496) (lf 3539315) (lf 100616656707719)) (node (lf 3288719401) (lf 1941613) (lf 3288719401) (lf 3288719401)) (node (lf 136901614297257) (lf 136905641107641) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 14429642899) (lf 1504246260973486094) (lf 3178821) (lf 14429642899)) (node (lf 12416589993) (lf 778327) (lf 3408255) (lf 12416589993)) (node (lf 102816619602099) (lf 13577380161132188991568) (lf 102816619602099) (lf 102816619602099)) (node (lf 12550824091) (lf 1135040162709586106) (lf 12550824091) (lf 12550824091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ca2afc1610a15 0x13f4257456184a2 0x158e275845c895f 0x159e0a185658966) (w 0x15a629b83230a7d 0x13322b5c4eb09d1 0xb82274c4e909d6 0xc1418c456d84a2)) (q (w 0x116627e84588adf 0x10922b8c32307a5 0x13922b9c44109f6 0x13f427d457589fa) (w 0x15e625784e48aef 0x12d2237c4fd08dd 0x15ee18a84b58876 0x10942bbc57709c9))) (q (q (w 0x15fe0e481c28afb 0x13222b0c26f0ac1 0x13ee27d858189fa 0x50a221c4ad0885) (w 0x1164264458381aa 0x1416282842488b3 0x2fa2c2c10d0289 0xc5c1a24587810e)) (q (w 0x9d41c64589849e 0x944169458b8722 0xccc1c6458d8496 0x110622084f08b1f) (w 0x1242247c4d1091d 0x16462308491895a 0x127a2c9c43908cd 0x10f423b449f89fa)))) (q (q (q (w 0x165e27a84708b2b 0x13c22cac595094d 0x10d42414599893e 0x109221ac4530456) (w 0x10ec22f44538a02 0x166e17f85268a03 0x167605280a90011 0x126221ec43d08d5)) (q (w 0x13f424a449989d6 0x134a2d0c4e50b3f 0x140a2d1c387087e 0x117e212845f09a2) (w 0x12322d2c43f08c5 0x13d427945a78932 0x16ae07e80c88b53 0x8aa2d6c1670191))) (q (q (w 0x125416245af88fe 0x16c61df83e6892b 0xf9c1f483c30b55 0x29c05180088b57) (w 0x16d602280be8b67 0x5bc11445b7814e 0x16ee2cb84648b73 0x12222dec1b503de)) (q (w 0x13d425045bf89fa 0xf8a2e0c4970943 0x109c29f45c3877e 0x171e215853e8b8b) (w 0xb1418984b50935 0x119e2b184668b93 0x56a2b1c4eb0919 0xc8c18945cb81ca))))) (q (q (q (q (w 0x173e18185388b9b 0xe3c1c682530689 0x67c1d281908ba3 0x36c0b581588ba7) (w 0x171e2e3853a8bab 0xe422ebc1850385 0x133a2ecc25104aa 0xbcc297443b8876)) (q (w 0x13f425f44cf8a82 0x177627483d88bb7 0x7c22efc56906fe 0x7922f0c20b021a) (w 0x13622f1c0c3018e 0x179623984d989d6 0x12fa2f3c2fd0a5d 0x13f426a44bf8b02))) (q (q (w 0x17ae1af838c8bd3 0xe441c6827506f1 0x17be21f84de8bdb 0x11922f8c5e90991) (w 0x13522f9c4d709ea 0x13941ec44418882 0xe1425f835489ab 0x17d62d484e6897f)) (q (w 0x119c0d745f78812 0x119c0a445f98292 0x17f6277842c8bf7 0x17fe0608001089e) (w 0x135a084c109021e 0x17a4272460189ea 0x6d2301c39d0bd3 0x17ce211839d0be6)))) (q (q (q (w 0x181626b84f50961 0x2303c1d10a7d 0x132a216c42f085a 0x4bc092442f8b52) (w 0x182627a845a825f 0x86c114460b88e2 0x30c06281730c1b 0x184606a81488c1f)) (q (w 0x2fa21fc43f08f1 0xd7c205447980e2 0x16062c084888c27 0x18422eec5dd070d) (w 0xae41e546118846 0x135e30484d68c2b 0x55a30bc4d10985 0x7ba30cc131026a))) (q (q (w 0x13d4260461b82fa 0x8a230fc4650c3b 0x10fc0f6462183b6 0x116622c81448c47) (w 0x6ca304c6090981 0xd8420746258196 0x18a60bb81c28c4f 0x1ba315c013017d)) (q (w 0x18b603381a30576 0x12cc1ab827b0629 0x117421b84390982 0xc0c086814908b6) (w 0xd841c2427b8846 0x10e627584b2886f 0x1306009801705a9 0xb44275c2b70465)))))) (q (q (q (q (q (w 0xe82317c2730b1a 0x6d4181846d0bde 0x12262ba84888bdf 0x50a2bac0a5017d) (w 0x934119463188ce 0xe6c2f483d68c67 0xfa40d283cc8bd3 0x4c40a9463587c6)) (q (w 0xf9c08183428c6f 0x4840ad463987c6 0x118e2d184628c77 0x71c0e180fb01d9) (w 0x42fe847e8b47 0xc841f2447f8456 0x10d621a80c08bfb 0x90a318c6310369))) (q (q (w 0x6040e1463d849a 0x10942bb83d68c7f 0x13fa320c3b30aef 0x109417286438942) (w 0x96412e847e8c8b 0x94c125831c84b3 0x191e0b9838c84bb 0xe42324c36106a1)) (q (w 0x1344252464b8666 0x96c1ab82e50986 0x2408b80c88987 0x8ca268c0e701ba) (w 0x19362ec838d06ee 0x1584119827506b9 0x10f424e464f84a2 0x140c212443d8362)))) (q (q (q (w 0x194607c80ec8a07 0x1252329c4ff0849 0x13d427f449589fa 0x1024279c42509e6) (w 0x120e241822a89fb 0x127227fc4f10815 0x10fc283449d895a 0xb3a32ac42503e6)) (q (w 0x11f42364657848a 0xb3c00a82d088db 0x196e10581ee8cb3 0x6d232ec1730451) (w 0x196432b465f88da 0x19860ef83e88caf 0x3b2331c57d0ae1 0x19960e081c30026))) (q (q (w 0x1092333c2390581 0xc8c18744fb89f6 0x19ae02f81c28cd3 0xcec18d80fb07d1) (w 0xc6c00b82428cdb 0x13d4329466f8632 0x13d60f8847188e2 0xd0a338c33307c5)) (q (w 0x19d61f4867381fa 0x8aa33bc3b10819 0x12b4253422b8902 0x11c623881ee8903) (w 0x8a2253c5630965 0x190c17344b3840a 0x8a22b1c09d084a 0xccc1c541038206))))) (q (q (q (q (w 0x19e606583108c87 0xa0a33dc049017d 0x7741f3467d846a 0x15c621585708cff) (w 0x16f231dc0450c75 0x10c400045bd843a 0x621980008863 0x302219c44f0181)) (q (w 0x121412440c188a2 0x9262438248889f 0x1122212c5070849 0x12b42254449895a) (w 0x113e256844e8897 0x1132222c47d0889 0x13bc22a444d88fa 0x10c6255843088a3))) (q (q (w 0x2115c4ab0455 0x3f42c4400188f6 0x11ee10f85e088ab 0x196a23ec4a10915) (w 0x441224485813a 0x12ae12d8644890f 0x10d2256c277071d 0x1942194c3290656)) (q (w 0x13be0e181c10106 0xb0a283c4fb0709 0xbaa2c4c3d70b42 0x4dc1bc45a18b82) (w 0xba22f0c38b0722 0xbcc04e840f0b32 0xf0433846458416 0x196e27d837e8ca3)))) (q (q (q (w 0x1a061c2842f0815 0x2b2341c08705a5 0x1f40e14685800a 0x774344c1890d0f) (w 0x15fe0bb857e8d17 0x141a346c1c90965 0x8ec141450786c2 0xa6c12c468f8082)) (q (w 0x1a4e23e82e48d23 0xb9a34ac5a90961 0x170416145998b32 0x1ec2c4469785ce) (w 0xb9424084b68b13 0x1a6612d8239061e 0x78434dc1e30191 0x2742cc840c8d3b))) (q (q (w 0xd2c20445998416 0x1a7e2d482e50736 0xb9a350c48f0509 0x1a8e20684850732) (w 0x20c352c07d0011 0x1aa600780088d4f 0x12f22c4c1d10b11 0x18041cd44bd8456)) (q (w 0x169e2d382c08d57 0x1662341c2350d05 0xda421a459985e6 0xa44168436986d6) (w 0x1ab61b8838c86d7 0x10340e483b107cd 0x1ac60dd82d08d5f 0x1a8e179809d0d45))))))) (q (q (q (q (q (q (w 0xb3a359c23505a9 0xd8420446b58522 0x1ad611a86b48d6f 0xb4c167805f0551) (w 0x8fc19a831880bf 0x8fe11f83188d73 0x1aee1c782530719 0x235ec279061d)) (q (w 0xa0c13e80210016 0x9b413383508003 0x861d986b68017 0x99e18f824f0635) (w 0x17a136c0610385 0x178235bc22f0496 0x17aa35fc22d066a 0xec41f246c182ba))) (q (q (w 0x1b160ee82288d87 0xc6c18c801701d5 0x7140cd81908d8f 0x20c07486c9838e) (w 0xb4c01c867c8d97 0xb6c119467d817e 0xce411f42dd85ba 0xc64126866e847f)) (q (w 0x8bc19e86348673 0x1b1c14e86b08d9b 0x18d433783e90636 0x1ac619986cd0cda) (w 0x1b3e1e381d907c9 0x1b4611782530c69 0x114621984510225 0x1b4e22984d90735)))) (q (q (q (w 0x1a42204c3970811 0xa5c3334691852a 0x19b633686c68ccf 0x8a235fc2510d7d) (w 0xc1411f46d58426 0xc1610586a2847f 0x8ca351c1010685 0xf241f346d786de)) (q (w 0x8bc1e286388793 0xcfc19980ec8c73 0x1b6e1d9840c8db3 0x1b7610c82170191) (w 0x34619580d10621 0xb42195c00f01d5 0x62a36fc2a70102 0xacc154418b833a))) (q (q (w 0x137624e84dc8dc3 0xb0a371c0f901d5 0xa5c2c446e5852e 0x170416345898766) (w 0x16540f845c185ca 0x1b9e0bb81c08b2b 0x1a741f283890451 0x10462088375082e)) (q (w 0xa3a374c3c707cd 0xf1c1f246eb84e6 0x1aae35584968ddb 0xfa2377c3330631) (w 0x57411446f183c6 0xae41e646f3840a 0xf9237bc3e50deb 0x1f40c846f98352))))) (q (q (q (q (w 0x1a0237dc1c1038a 0x27417346818842 0x1bfe09f80488dfb 0xba2380c20b081d) (w 0xcbc1b4470384b6 0x53c371432d865a 0x4bc0ad432f801e 0x4940aa412f82b2)) (q (w 0xd661ac838e8dc7 0xd5a382c56b07a5 0x1684333470784b6 0x15e418945a1852e) (w 0x3f4077457987b2 0x1c2606e81548ccf 0xdfa385c09d08f5 0x1244144827d04d2))) (q (q (w 0xa2625784c9096e 0x1742386c43b086d 0x512387c0c302d2 0x118c0a347118b4a) (w 0x10dc086845888c7 0x1dc0e585fe88b3 0x14440be81b5035e 0x58c18d80cb01ca)) (q (w 0x10dc12f832102ca 0x16fc21d827f06fe 0x13e427884f708da 0x107c14583610c4e) (w 0x8d402880390846 0x14e429e82f1048a 0x82c1fa83f90616 0xfbc2a083fd0a32)))) (q (q (q (w 0xb5412680a505de 0x24152807f05a2 0x179c2cd8047008a 0x14ec0b7838e86ff) (w 0xadc119827706fe 0x93405282ef0c5e 0xa9403f82d505a2 0x166c2f380450012)) (q (w 0xff428c4277808e 0xe442c5828e86ff 0x1c4e137828e89f3 0xb8238ac3f904c5) (w 0x8c438982450c86 0xb54126871504e2 0x24152807f05a2 0x1142f3859b008e))) (q (q (w 0x2c4025427184ee 0x6bc0f7840f0116 0x14440be820b036a 0x5740aa80cb01ca) (w 0x13241aa8437020a 0x11b421f861d0b52 0x124c24585bf088a 0x14ec145836104fe)) (q (w 0x14e428c853d04e2 0x1c5413083fd07ea 0x9142a0827704ae 0xb4411a824d07de) (w 0x179c03f82a505aa 0x114023859b0012 0x12e211841f0072 0x4ba058c07f0ae9)))))) (q (q (q (q (q (w 0x2405584c107f2 0x166c2f380b10152 0x9862f382ed0096 0xfbc138c20b0a81) (w 0xa2c21b42778bce 0x55c0ae816f0a76 0x10ec2cb81ed020a 0x108c20f846908ca)) (q (w 0x1c3423a427f8096 0x41429d81ed0516 0x5640ad815d02de 0x14e413f81b50196) (w 0x107c1f783f90a82 0x1c42f3804b0846 0x5f42cd80870a22 0x14442f383f50a7a))) (q (q (w 0xfbc138859b010e 0x12c13080bf0bce 0x22025c5e706fe 0x934122426180ba) (w 0x9fe16a82d104e3 0x16742f34575854a 0x1c5607281c48e1b 0xc6418f80fd01d5)) (q (w 0x1c6608685388e2f 0x90418f471b8a32 0x1c7606580d50a6e 0x5dc0be81c70a21) (w 0x1c8630581ec8e3f 0x3ec391c1910385 0x1c9636480ed018a 0x1c9e06b80cf0bfd)))) (q (q (q (w 0x50a394c17d073d 0x5f40d7472b8b4a 0x1cbe0b886d48e5b 0xb4a398c25706ad) (w 0x14da127c255049e 0xb5438e824104f6 0xbb429c853d0616 0x142c02183f907ea)) (q (w 0x2ac28c870d0096 0x1b2213dc0bf0bce 0xbb61fa82ed0982 0x144238ec043028d) (w 0x2ac386827b05da 0x179c05885e7017e 0x108c06a85ee8163 0x9ec38b853684f7))) (q (q (w 0x12c2858291059a 0xc2c29c808500e2 0xff428c817d07f2 0x14442f383f50a7a) (w 0x6c213dc0b1010e 0x11bc2c984f10d5e 0xbc413b81ed08e6 0x179c211841f05de)) (q (w 0xe040e486f284ef 0x10fc26481b103da 0xd5426385db08da 0x9dc12b853b06c2) (w 0x107c358866d0642 0x142c08685e70846 0x14f40be85410096 0x82c0f642778a22))))) (q (q (q (q (w 0x181c0d884650b2e 0x9da166c17d0846 0x2e404287170596 0x434166827b0616) (w 0x12c28583f90a72 0xfd429e83ef0a82 0x14442f383fd0a32 0x9de0588071010e)) (q (w 0x165c1a9840703d9 0x17cc23484650c2e 0x14dc06a8303036a 0x15040be810d04ee) (w 0xfbc28c85390a7a 0x14441fe83f907ea 0x142c0588071010e 0x2c602584230bce))) (q (q (w 0x14fc1f0862f0725 0x714177853b05a2 0xd7c1b082910766 0xe740ae80cb04ae) (w 0x5241ab83530742 0x140430b84d9028a 0x108c0f6847508e6 0x2c405e80bb0072)) (q (w 0x12c285810d0bce 0x3c2d142778416 0x12c13b81770e3e 0x14dc18180b1017a) (w 0x18440be872084ef 0x43410582770a22 0x142c05880390846 0x9c213bc5370096)))) (q (q (q (w 0x9c616a82d10022 0x179c29e827706fd 0xfe429c42778a82 0x9c4151827704f7) (w 0x9de2f380b1017a 0x9da151c7210291 0x49a13bc5e707de 0x4418f41278056)) (q (w 0xecc1ea42cd801e 0x181c239853f0ad6 0x14440f683210666 0x107c364871f0636) (w 0x82c29e80bd0846 0x184c09e42ed8a32 0x88c29f80c90766 0x70c0ee822703ae))) (q (q (w 0x5dc0be851101c2 0x116c2cb85a903da 0x9c17680cb0292 0x49c1668049000e) (w 0x14f4185820b021a 0xfe41fa85190a72 0x107c1f7854107fa 0x2c405e80390846)) (q (w 0x9dc025850b0bce 0x14e422c8540804f 0xff41fc83ef0a32 0x108c20f81610516) (w 0x142c2f380b10072 0x9e013853b0096 0x2fa025c2e105a1 0x9c2cd40b18d4e)))))))) (q (q (q (q (q (q (q (w 0x7b406586e6804f 0x49e2d2843f0286 0x7140e0808304c1 0x9de2fa840a82c3) (w 0x1832176c0d50a6d 0x3b406280c301f2 0x101e0e181c10106 0x102a20fc5d90dad)) (q (w 0xd42ff446f86c2 0x1a405a40338066 0xc0c1ce4035812e 0x179e11c82828b37) (w 0x14422f7c28b070d 0x188c21242ed85da 0x44c21884568be7 0x115e0b585ac8227))) (q (q (w 0x55a2fac1310249 0x1aa2306c11d008a 0x18460ab81550052 0x184e10183f7031d) (w 0x96c21b85810501 0x180c1ea46238516 0x108413b83d48c07 0x108c210862284ef)) (q (w 0xd8419182768c47 0x7e60fc815484ef 0x22317c0a3017d 0x1aa6022866d808e) (w 0x5540ac81170cd9 0x99c12146af82d2 0x166614b85988d63 0x1b5e07f80fb02a9)))) (q (q (q (w 0x1bce0ad8119025d 0x1c3a2d3c5a70505 0x11c05f470d86ea 0x1c86071815a8e3f) (w 0x562399c5b30a31 0x87c3994735808e 0x39412247338a16 0xb54168824d0e66)) (q (w 0x2403081c700c6 0x8c41474737810e 0xbc0ab87328e73 0xa639b8029044e) (w 0x19f2399c24f0689 0xc8c1458313094e 0x7741c8853f0a76 0xb4c11a84230a6e))) (q (q (w 0xb4403281c70196 0x91435b824f010e 0x1940e380e5029e 0xb4416986df054a) (w 0x21c2c380450012 0xffe17783fe849f 0xa2c2ef426384c6 0xe4409e853b06be)) (q (w 0x71c1168151006e 0xa8403282e10ada 0x72421082710e66 0x3240ee853f05ae) (w 0xe3a253c1db03ae 0xd1c2b6c231051e 0xc2c126831b05c2 0x194099811905aa))))) (q (q (q (q (w 0x3940e381550312 0x89c11180c9094e 0x93c0ee81d703b6 0xa42c380450012) (w 0x87c2854029810e 0xa4253c519049f 0x89c39a824e8053 0x129a2efc0290a32)) (q (w 0xa601485df01c6 0x129e288821d0a31 0x129a10ec21d0a21 0x3ec07740298052) (w 0x129e0ab8155008e 0x55a2efc25b04f9 0x18b416846b7844e 0x1b7e042871e8c5b))) (q (q (w 0x2403f81fd0c59 0x7f6014811d0dbe 0x14bc26783030985 0x1292261c4230a6e) (w 0xc7c17282350d42 0x108c26784c304b6 0x14e429e80390a5e 0xff408f810507e2)) (q (w 0x1fc05f81510052 0x7f4153830b0522 0x47c08e86df0012 0x7f601482010052) (w 0x54a100c0450d6d 0x130e004804701c6 0x2ec101819b0c25 0x89c11184c302ae)))) (q (q (q (w 0x80601481fd0402 0x16a417284090c91 0x122c1b084a10c3a 0x96c32682850a76) (w 0x14e434d853d099e 0x15041fb84230842 0xff405f803907e2 0xb5418b823507f6)) (q (w 0x1c240f282db02aa 0x6140cd8227094e 0x28c101806505a2 0xa40fe822300fe) (w 0xa41fe852f0402 0xac008800883fb 0x2426081c68403 0x8042c380a703f6))) (q (q (w 0x18b2100c08705aa 0x21c10080a3030a 0x10261fb82a88403 0x130628582210a21) (w 0x19ea261c1fd03ba 0x4405f462d80fe 0x19ee130867a8d37 0x102234dc0850d35)) (q (w 0x102616a82d30566 0x8b411882a90095 0xf6424482848097 0x14e4297853f04b6) (w 0xb5c11a831b0642 0x108416882d504e2 0xc2c01c81c90846 0x96c34982848913)))))) (q (q (q (q (q (w 0x108c29c852f099e 0xaa415982d3046a 0xfc41fd84890522 0x80c1fe8039036e) (w 0x29c08d858707ee 0xa42f180870012 0x143a244c2230986 0x322284c5090442)) (q (w 0x1a4e0ed85e383ae 0x12260fe84890982 0x122400380a30c59 0xa2244c1fd0052) (w 0x13641cf462d87fa 0x71c17381770946 0xb4c34d80170126 0x108c14882a90566))) (q (q (w 0x17da251c085000a 0xb5c09e83d706be 0xdc25186590402 0x18b4025852f099e) (w 0xfdc064853d0766 0x150426081db03ae 0xa40e484210a7e 0x88c11384c303fa)) (q (w 0x122404280050006 0x4f615b82f8806f 0xa601483f1006d 0xb6421184210b11) (w 0x8062118696806f 0xbe6101805d0c25 0x108412d828b097d 0xb3407381588913)))) (q (q (q (w 0xfdc185831a81cf 0x4c0ac44a387f6 0xfcc18444bf801a 0x95433944c386ba) (w 0x17de1f283e70b13 0xf3415c822f0ce9 0x8bc39c462d8bee 0x56401581248cb3)) (q (w 0x3fc07d80c30dae 0x19d619183808ce7 0x1c0a34bc2150451 0x196a350c6530942) (w 0xd4a32dc42906c2 0xcec18d46b7821a 0x7400d84348daf 0x1c260ee86d4803b))) (q (q (w 0x7022e2c5c50a81 0x15ec281471f83ba 0xa5c2e0457b8606 0x1cd609d85d08b83) (w 0x14fa39bc1dd07d1 0x1940c8473985b2 0xea60cf83a90e77 0x174a39ec2390625)) (q (w 0x1cfe0e281c100fa 0xeb4154822f0489 0x184401780ac8e83 0x1ce4293406380c6) (w 0x70c3a2c1dd0e87 0xb4401780ad00c2 0xb5c05d80b902ae 0x1d04169406380c6))))) (q (q (q (q (w 0x19fc39c852705a2 0x39407180610ba6 0xb5c05c81c50386 0x79c10e8063044e) (w 0x1d060cf81c080c7 0x7140fec1fd0e89 0x18c05c859d01c6 0x11042054063843a)) (q (w 0x1cc639882ee8883 0xb4402282a50011 0xa9604385870dbe 0x18b41e6833d0ad9) (w 0xc422b6c67f0e6e 0xa4439846958d2a 0xc0c1ce839b03d6 0x14f4105840d05e2))) (q (q (w 0x187430085a90a82 0x12c4188439b8842 0x14f429b839b0606 0xfbc1fa83f90a72) (w 0x1cdc190867f0762 0x39416b821d0e86 0x87403182a50196 0x1d0c33f873f05ae)) (q (w 0x8740f38063054a 0xa943a181dd05ae 0xa96031821d05ae 0x70c02280650011) (w 0x21c2c386df05a2 0xe9409d856c8737 0x67c11480c90826 0x70c0a780db01ca)))) (q (q (q (w 0x103633f80bf038a 0x15b611286370435 0xefc2b684570451 0x15b60de819f0322) (w 0x16ac0b386190451 0x14bc2cc85408b57 0x149c21184210a7a 0x15b40e085ab0762)) (q (w 0x103403e80bd03ce 0x18c1cd87430cfe 0xb5c152821d03fa 0x104c2d68228854b) (w 0x70406d82a5078e 0x103403e80bd0ada 0xe6c3a1867f03ce 0xb5c10e806303fa))) (q (q (w 0x59c10c822880c7 0xa96015815483fb 0x142a122c24505a5 0x562031c21f00c6) (w 0xae420f42a5854a 0xe6e1f485ed07ca 0x107e37d81f70381 0xa5c37284dd0741)) (q (w 0x40407e815889bb 0x16b62d985868b57 0x175a2d9c33f0bd9 0x29c05f45d780fa) (w 0x1d0a317c62f0012 0xb7a31bc2d707d2 0xb6429346df8462 0x10de21484368e63))))))) (q (q (q (q (q (q (w 0x189a36dc4270db5 0xbec37246278852 0x1b2e00286ca8dcb 0x198a2d9c0c30b65) (w 0x109c32046638856 0x168617e85a08c83 0x49a34cc2ff0d31 0xff42044127843e)) (q (w 0x8621580208813 0x1702255c2fd0955 0x10a422c42fb85f6 0x17061f0838c88b3) (w 0x11e22fac5f502a5 0x9d4147473f8072 0x13e60b784f88e8b 0x3223a3c1a90191))) (q (q (w 0x105c10b838d0b56 0xc0c18847498c32 0x1a1600186848e97 0x1d3600b83170ccd) (w 0x1d3e1c7813b0191 0x175406d80450dc5 0x75c10b82288ea3 0x1d443aac0c90ea7)) (q (w 0x4921b6c37506da 0xb7c33f47578266 0x8c401783450b0e 0x4cc1bc8125045a) (w 0x48434380088eb3 0x8a40d4819d0eb2 0x38c09980c903ae 0x5640ab85ab01ca)))) (q (q (q (w 0xc4a2d5c21d03ce 0x14dc13c84f1095e 0x32c0728645081e 0xfe40aa852f099e) (w 0x874211842106b2 0xe3c1af85410416 0x9e614383910642 0x14f429380290d11)) (q (w 0xc4418983030472 0xe8414882ee8eb7 0xd4c1a881eb04ae 0x133c1fa853d0606) (w 0x18042d4840f05e2 0x14dc3ad84b10c3a 0x87421080cb01ca 0x5520f5c5410416))) (q (q (w 0x9e429c81eb0eae 0x2ec02380450012 0xd7c127836d0b56 0x79c1c8838f0642) (w 0x1d5a0f5c287043a 0x8a213cc155054a 0x8b41bc436d83ae 0x16ae03e863e8963)) (q (w 0x149a2d3c2390b4d 0x1b7c147463f8472 0x17441c786bb07ce 0x1d240d485ed0eb2) (w 0x79c0dd82290192 0x8740ac80e50baa 0x4860ab81170242 0x8a43a4c19d0385))))) (q (q (q (q (w 0x4843abc6930192 0x17540ab8587022e 0x1b142e84121843a 0x17540ab81330c32) (w 0x2c23acc15901ca 0x87c285821d0242 0x87405c87568163 0x24032827e8243)) (q (w 0x4823abc0290386 0x2c410e85d50eb2 0x1407640b1849e 0x67420f81218322) (w 0x8a405e87488eb3 0x1d26058821d03ae 0xa3c3ab86df0819 0xd140ee80bb017a))) (q (q (w 0x5541c686bb01ca 0x8743a781310276 0x3240588045008e 0xeac18546df8e92) (w 0x71c0aa831f0232 0x1aec387824301ca 0x13e61a284f88e9f 0x14da3adc2390a95)) (q (w 0x1bc03382910b4e 0x6dc27c822f0012 0xdc4293827901ca 0x2f401481dd0e9e) (w 0x32436f82290176 0x18c0f384230e92 0x11c01c81eb043a 0x7120f5c0b1008a)))) (q (q (q (w 0x76c06d84f9817a 0x2c6058821d03d6 0x142a0f5c4170719 0x712058c21f0162) (w 0x12c41a24417801a 0x142c3548618868b 0x87c0f3821b0d16 0x12c60d483bf043a)) (q (w 0x5622d3c0e50bed 0x142c345c5a709f2 0x2c410f84b103ba 0x6240e344b1843a) (w 0x87425886c48dbf 0x18643a3868a8963 0x142c0ee86c50baa 0x1d2610e80b1043e))) (q (q (w 0x10340d484130de9 0x1b1405d80bd0d16 0x12c43a4824f03ba 0x712206c21d0162) (w 0xbc00444138b4e 0x71403080e30c22 0x1842258c0290386 0x108c2e4402f805e)) (q (w 0x18461ad830a8b93 0xd1e18d8267068d 0x46418581890cd9 0x71c0ed83470d26) (w 0x87420680b1038a 0x19b60ac82a502aa 0xa94336800d0d49 0xa0a336c21d02b2)))))) (q (q (q (q (q (w 0xe4211828b0c7e 0xf6427285bf0052 0x72403184210646 0x14ec206853f0a6e) (w 0x13e40ac866d0162 0x32227cc159043a 0xc8c2ae463f8b56 0x10842bc466d8a96)) (q (w 0x1a2e145853a8af3 0x2c429d46a58162 0x1f400387568163 0xb0414984828e93) (w 0x1274227853d0002 0xa2404586890922 0xc4c2e481c9096e 0x14dc29382390af2))) (q (q (w 0x108c210853f0ad2 0x1d24028821d00c6 0x39407180cb081a 0x2c4352821d09f2) (w 0x21c25885868003 0xf4c15685ae8527 0x1394216844f0582 0x1d403c808b093a)) (q (w 0x15e425b84af0512 0x8e400f85cd0b92 0x10842b485370012 0x1a9406580630846) (w 0x39420680010162 0x14fc10e84f901c6 0xa4c10e401f881a 0x2400f8527008a)))) (q (q (q (w 0x87427c80e30002 0x13a000c21f0a16 0xc6200fc0190082 0xccc1f2404f8616) (w 0x314063817480eb 0x22e1f586fa80f3 0x3b400280830e45 0x22058c6fb01f2)) (q (w 0x70a10fc16101c6 0xc2a144c3e5033e 0x60c0e042938306 0xf0c2d381c08583) (w 0x1c14266440d8306 0x5740318421070e 0x1772227c28b0002 0x40ae80630842))) (q (q (w 0x75c22b44838516 0x12de358831e8963 0x93c00084b10439 0x9b603e826c8963) (w 0xe1413e834b0629 0x126c21d848f096a 0x2fc0658071058a 0x108402280a902b6)) (q (w 0x40ae80630846 0x14e411c828b049e 0x149c1fc85cb0a6e 0x11410e80a90b0e) (w 0x12dc1a1434b849e 0x15b433f83e504aa 0xc2c1a5814b0382 0x1c00181e707f2))))) (q (q (q (q (w 0x32420680bf0b0e 0x2a4258816b02ce 0x93c1bd8001008a 0x87a0f3c53f043a) (w 0x5ac25881e70c7e 0x874000824f02ce 0x14bc372852683cf 0xc84367434b8a7a)) (q (w 0x10ec1008387099e 0x149c24d809d052e 0x108429e834b0a5e 0x79c145815d00c6) (w 0xdec206808700e2 0x5ac0b380c9043a 0x14fc2588001049e 0x169c0cf80c883cf))) (q (q (w 0x79c0e281c30a7e 0x874258816702d6 0x79e1bd824f0002 0x150418883ed0b9d) (w 0x113c26483b3095e 0x14f42b48537070e 0xa2c000815d0842 0x32c0c181e7079e)) (q (w 0x75c38a81c50386 0x59c064824f043a 0x806000824f02d6 0x1c411c84950991) (w 0x14dc03184230402 0x103610e824f01ca 0x10842068569070d 0x79c1e7828b02ba)))) (q (q (q (w 0x874127800101ca 0x87410080870a4e 0x14a41d9852c881b 0x126e11c8546892b) (w 0xb1424d83b30eb5 0x1c40318423092a 0x113c10e8201010e 0xe1c264859f03ce)) (q (w 0x1084145800102ba 0x108c1f7834a8847 0x21c03880630306 0xe1c264859f0402) (w 0x1084145800102ba 0x79c24181c90382 0x59c064840d043a 0x18e000824f02d6))) (q (q (w 0x87c31d82930191 0xf3c1bd8063068e 0x5ac0b3820100fa 0x7240e08001049e) (w 0x103410e81e70906 0x18c191853680c7 0xb04185406383ce 0x24064863b03ae)) (q (w 0x5ac2068063068e 0x80403e808302ce 0x8741bd81e7079e 0x70a031c24f0002) (w 0x5bc29d41e78052 0x60318001049e 0xb42031c1f5037d 0x8440644201856a))))))))) (q (q (q (q (q (q (q (q (w 0x1c22127c213043b 0x5cc310429382e2 0xc0c34a840a8583 0xda2206c42106c2) (w 0x5fc0644369851a 0x113e0b386d48847 0x120e2ab83b30aa5 0xe0224ac0db049d)) (q (w 0xc0c191839d0be2 0xe5c324449b8842 0x78c0b58228872f 0x133619183d48963) (w 0x2d4034806b0065 0x10bc21b4069816e 0x108c0e140b58c4e 0x180a217c01301be))) (q (q (w 0x93427544f98842 0x1b92275c2d105aa 0xadc1f342d985b2 0x3c20b4529878a) (w 0x94c12883e8882f 0x61c0bf83cc84a7 0x80c02d81c28a5b 0xc8c206405b830a)) (q (w 0xa5c34c440d8766 0xd161a285ec8adb 0x108a2bcc0e50381 0x161e0e181c501c2) (w 0x109e21384f30db5 0xcfc2cfc6f70e6d 0xf9437a83e88b5f 0x17360be81b08b93)))) (q (q (q (w 0xf92220c4410739 0xc0c29e45dd8712 0x2740f945f18622 0x146c2a3810d02fa) (w 0x11742cb84390be2 0x17c6110871d08b6 0xc0c38e85650621 0x143428a85130002)) (q (w 0x82439345158be2 0x11342c280b70076 0x35c01980010b4a 0x12a438140b7819e) (w 0x1434289809d016e 0x10c2c240b7804e 0x2740f984750a02 0x146c2a3810902fa))) (q (q (w 0x88406a80d3019a 0x70205bc515016e 0x159c188444d8302 0x143c181810d01aa) (w 0x142429a85170a62 0x6aa05bc539016e 0x64c06484a980da 0x3240ca80b68a13)) (q (w 0x2de285850900a2 0x1406486d90899 0x1426181856c889b 0x2420b862b02c1) (w 0x57405b844d015a 0xbc41f783ed07d6 0x14a41f283330642 0x8a420e865d02e2))))) (q (q (q (q (w 0xb7a05bc5b907e2 0x143e392844d810e 0x32428781930951 0xccc05b8003000e) (w 0x14a41f283e7067a 0x5c41f883eb083a 0x17742dc865d0452 0xccc36340b78452)) (q (w 0xe7426b81428953 0x2dc1e380c889af 0x2de11481710cba 0x2da287c3210d85) (w 0x106c32345138dba 0x144c05b833f07ca 0x106e1df83e4816f 0x14ba289c07b0b79))) (q (q (w 0x884286451584b6 0x89c1c6450d8002 0x1adc30f81ae8a2f 0x5f4110830301aa) (w 0x9a415684bc8a53 0xe7412380f70662 0xc4418a83570742 0xc0c08685290286)) (q (w 0x11a430b84b50a02 0x5f40d784650c02 0x2da07bc22101aa 0x4140aa44bd8d3a) (w 0x1bac1c745318196 0x12f40b885358d76 0xf741c645678822 0x5c410c8567083a)))) (q (q (q (w 0x2de05b8411097a 0x14f429c85290a21 0x1b1c208c5190a6e 0x178c28581c90616) (w 0x3ec18d8410897b 0xc2c28584bd03b6 0x439640fb8392 0x8d428a827c897b)) (q (w 0x55a294c0270632 0x159e001800f024a 0x123c2b3852901dd 0x14f428884bd08d2) (w 0x9e406585190a72 0xc2c07d86930ce6 0x177a07dc35f0392 0x159c077452985fa))) (q (q (w 0xe4414380fa8adb 0xfb428b8375044e 0x3ee1f583ef07e2 0x3540a184670979) (w 0x146429c8537021a 0x1b04286853d0a22 0x7ac11444118822 0xf4418841eb81f6)) (q (w 0x117428084390a06 0xc0c06a84110286 0x14f428880270a6e 0x14e408680010a7e) (w 0xc2c09f86c70a32 0x164414043d18a16 0x2dc1e84411828a 0x5741f583ed07e2)))))) (q (q (q (q (q (w 0xf460f5816f02e6 0x1c404382d90a4d 0x12640f981770386 0x422d845d0b2e) (w 0x18dc26e852685b3 0x14dc03880870606 0x70418d81c502ee 0x27416c81430196)) (q (w 0x14fc2858001021a 0x14f429785190a72 0xfc405b83d1004e 0xfac1f6830b07de) (w 0x7ac0b7815d01f6 0x7ae395842481f7 0xf4600084290a05 0x1ca2233c00108e1))) (q (q (w 0x175c10f4471852e 0xa2c28344dd8c1a 0x1654174450d8852 0x15f62be83d48a2f) (w 0x164618c824b0cdd 0x99c18f82cd0485 0x165630b835284cf 0x1b5a2dec0010ae5)) (q (w 0x4cc2f640dd81ba 0x16541e845d78b1e 0xca4188459586c2 0x177e19085ea8bbb) (w 0xd36207834d05d1 0xf9a2f1c0cb02a9 0x17c61e185eb83c2 0x16e2301c2f10ced)))) (q (q (q (w 0x199a306c19d0336 0xab41de461f801e 0x186e000861a8c43 0x10ca315c17d08cd) (w 0xf1c2f542098412 0xc5412383308bd7 0x4342f943318622 0x18841d045f38002)) (q (w 0x4340f64621873a 0xa9425f82608c6f 0x192607287150382 0x19762fb819f0c59) (w 0x1a8a337c2a50dc5 0x19de2d8841b04aa 0xf1c1a1825507cd 0x6840e046958d9e))) (q (q (w 0x36c37d4699833a 0xe6e1cd838c8d47 0x774199816f0cc9 0x1ac611a831c8d4b) (w 0x1b0611c857b0a9d 0xfa208fc11f0b65 0x163a1a0c2330682 0x14ea09ac13b026a)) (q (w 0x32c35846c38852 0x35411c857a8d63 0x156436085488d8f 0x186c2f284708d83) (w 0x17963a2858e88e3 0xfa2367c0e10df5 0x108c33246d58666 0x1b5e07e86fa8847))))) (q (q (q (q (w 0xf9a2fdc5fb0369 0x145429c452d8a5a 0x19a611c86688db7 0xb9a371c0cb03d5) (w 0x1cf2173c2e90d22 0xa5c1d0469181aa 0xf0c03a46e582fa 0x27c05084308dd7)) (q (w 0x28631c8340813f 0x5221a0c3c307c9 0x4ec1c6460b8c16 0x1c1606a874a8c73) (w 0x146c28f84cd0a45 0xa2c0218458899b 0xa8e08682a288b3 0x8a2391c5690bdd))) (q (q (w 0x1a6437d472782e2 0x13f41be83d28e53 0xb421bec4530ad6 0x5c13f472b8572) (w 0x8a200bc1c505aa 0x162a31cc1710c72 0xb8411982d3062e 0x2218bc6b902e2)) (q (w 0xbba044c0810112 0xa242cf472d84ae 0x8c4131473d83ba 0xb4412682e1056e) (w 0x1c030806505aa 0x154a131c6c9038e 0x1b3a15bc5570c82 0xecc20546cf818a)))) (q (q (q (w 0x77414984228e8b 0x314070841e8847 0x1d260ed81730452 0x16be0ed80c50b5d) (w 0x1c9a3a7c0fd083d 0x15cc26a47278432 0x10741c480fa89ab 0x1d5e10b836d033e)) (q (w 0xb4416a824d05c1 0xb861df85f6849b 0xf2a1dfc32309a9 0x17b2100c6150402) (w 0x30c0b98337866e 0x1d6e2d784228c2b 0x18f600a82cb0c79 0x1cda371c10d0dc5))) (q (q (w 0x6a4362475d8666 0x13ec2f7475f80f2 0x17be31686fa89f7 0x48633281210df5) (w 0x154c2a684830b35 0x11be1d9846e8b37 0x15142a585470a86 0x13f61b084fc8a87)) (q (w 0x151e07081010635 0x644003826d0cf5 0xae416582de84db 0x1d437786bf0e7a) (w 0xb2e185875d0666 0x1cf62cf875f07c9 0x13ac177802d0091 0x322016c231053a))))))) (q (q (q (q (q (q (w 0x167405f802d062e 0x1b2c1fc830b04c6 0xfec165402d810e 0x161a14ec1dd0eb6) (w 0x21c0f343178e5e 0x7be00081ee83cf 0x7ca0f8c00103e1 0x40f641f38002)) (q (w 0x1216000848483db 0x179a275c0010b09 0x764144458585fe 0x167619f86a48513) (w 0x16ba215c42b0ce9 0x428b45af816e 0x179e00086548a2f 0x1b1a27ac00109e9))) (q (q (w 0x8842fd42ff85fe 0x167e0ee859e8bf7 0x1162182c0010609 0x42e644598002) (w 0x195617e87028b9b 0x1b4231bc0010c6d 0x10a4283425184a2 0xbfe11082fe8a0f)) (q (w 0x3b2173c2fd05cd 0x2fc114841702e6 0x7140e181ff03ee 0x15542cd854481db) (w 0x151609980c885fb 0x3ea2cdc375071d 0x1e41b646758642 0x18433d46a5842e)))) (q (q (q (w 0x76c36b467b800e 0x5a363c733018a 0x3ea00bc1c30e76 0x1b461f583f10d8e) (w 0x1154025813d05a5 0x71431f80c90eae 0xfbc04381c30e4e 0x12e07d83eb0e92)) (q (w 0x102a09ec3610a71 0x16a417a83d3065a 0x194c21381d30ad6 0x4105864108a6) (w 0x2cc010432d8766 0x132c22285a9009a 0x10c1c2868109a6 0x4fc2af828b0a1a))) (q (q (w 0x14e4010c3610766 0x146429f854107f6 0x1ce42a0853d065a 0x2ce29d853f0a4e) (w 0xeec1dc81d506d1 0xf4c1ec8381070e 0xeee22c853886d3 0x10fc38583f50a5d)) (q (w 0x14e21ecc001084a 0x14641ec844587e6 0x1504059845587ee 0xd2c14b86aa8167) (w 0x149c03883fd0a5e 0x14f41fd85390606 0x72414b85e888b3 0x11641fe80ed0a5e))))) (q (q (q (q (w 0x4fc1fd85390606 0x116629b853d0a4e 0xca40bb812d03d9 0xf4c205860f0cca) (w 0x74c21f82f705ea 0x109c27284f10392 0x82c2de8641084a 0x14dc22c85190002)) (q (w 0x150429e83b3027e 0x1284300869e825b 0x724038831683a7 0x139c24b83d70696) (w 0x14bc267829703a6 0x149c1fd83fd0a72 0xbd62a0853d0766 0xc840ae86390bd9))) (q (q (w 0x13940e483d3024e 0x4342b98641084a 0x42a083b30a72 0xfe42cc852e85ef) (w 0xbd428c820b05ee 0x14f41d98527025a 0x149c39c853f0a82 0x2ce2a084550166)) (q (w 0x14e4096c04309d5 0x421285a507da 0x14ec2af83f10a32 0x15fc0f942f5827e) (w 0xc8404e807109aa 0xfbc07d852f0696 0x1094229843f0932 0xfc428c8001021a)))) (q (q (q (w 0x14fc17a83ed0a72 0xfac05985270e72 0xfb429c40b38166 0xd4c0a0831085eb) (w 0x145417241418606 0xff429784cf052e 0xc841c084c9093e 0x14ec39e83610abe)) (q (w 0x150429381dd053a 0xa7629c813f0a7a 0x157c20382cb0a75 0x10942f9812702ee) (w 0x1464000820b021a 0x150405981dd053a 0x158a093c539027e 0xfe429784cf052e))) (q (q (w 0xfec28c80010a7a 0x1b8a093c527024e 0xfc428c86fb0002 0x157c35281dd0a72) (w 0x2cc09380b70a76 0xd2417a40b3827e 0x1502059c1270166 0x49e29c851907b2)) (q (w 0xfac05983f707e6 0x5042b940b38166 0x10ac26484af0bb6 0xc14297414186c2) (w 0x15042678426853b 0x167a165c53f0a7a 0x161217bc0c50202 0x17cc28c43298516)))))) (q (q (q (q (q (w 0x15a426a43498a72 0x5ac285434b8e62 0x7d405e81528703 0x36c37d81c1038a) (w 0xe0411480c50a16 0x11020fac1db0166 0xd8418180cb0dce 0x15c21c0c40d0766)) (q (w 0x80a1e9c42b09d2 0x7ec05f43d7837a 0x4740a686a7037e 0x2e41eb414b8296) (w 0x1aa40ad80e30c5e 0x1464113814b00b6 0xecc1be405b8002 0x150429d85390a0e))) (q (q (w 0x133c0ae805b0a7a 0x614004405b8e86 0x2ec02382030297 0x53608a8157008a) (w 0xada0adc0010a31 0x3240a6815b0696 0x16c1b682290392 0x1d0c059850b03ea)) (q (w 0xecc1e9405b8a7e 0x14ec29c853706c2 0x5743a185410a7a 0xdfa0a6c53f0452) (w 0x150429e86410002 0x53429f87430392 0x3941a3405b80b6 0x7d4185805b029b)))) (q (q (q (w 0x14ea02dc0b30a16 0x15cc26481bf8e46 0xfec114815d02b6 0xade1fd851883f7) (w 0x190429e436d8002 0x7241b6837d8a82 0x14fc02d81fb0e86 0x89c05e871483f7)) (q (w 0xd1c1ad85cb02aa 0x142c02d81fb01ca 0x146202dc1f50166 0x150429e853b065a) (w 0x7ee29f8743049e 0xcb60728699083d 0x16e02d81f503f5 0x55c0db80bb0405))) (q (q (w 0x1744064813302aa 0xb042dc816f03ae 0x2cc02d850b03eb 0xdf4360852a83f7) (w 0x554065874302b6 0x1744064813306e2 0x16e40b781c903ae 0x16c16081fb0a16)) (q (w 0x184413341fb8166 0x3940b7815502b2 0x16c05981fb0a16 0x55405e806283f7) (w 0x88c12780db0baa 0x7ec059850b044a 0x99e1a285d080c7 0x13c42a087450a79))))) (q (q (q (q (w 0x56c29f835f0ae6 0x183c11282050ba2 0x16c0fd822300c6 0x88c059850b065a) (w 0x15a41b4405b83f6 0x150429d84c909ca 0xfdc3a1815b0ae6 0x18e29f815d00b6)) (q (w 0x53407283ab0381 0x142c113816b00c6 0x14ea031c0b300b6 0x1464000853f0696) (w 0x18c1fb82290392 0xfdc0ad41fb80b6 0xa34115432d80b6 0x196c0b180c104d6))) (q (q (w 0x14e41b481d50c4e 0x15cc27284f10992 0x198c0cc85410772 0x1d0c10283230696) (w 0xcb429d85370a7e 0x58e0fd805b07e6 0x5341d586a7038d 0x394152864903b6)) (q (w 0x2cc285806302c6 0x1cd4133406380b6 0x58e0b785b90c1e 0x133c28c87010a81) (w 0xd7c0ad857309e2 0x5bc0b181db0ba2 0x75607e866e8333 0x6620fdc5ed04ce)))) (q (q (q (w 0x2cc1fb850b07ea 0x66602d806307e6 0x99e35386df0d5d 0x3940aa82a5024a) (w 0x6641fb850b02de 0x16c03183f30166 0xfdc0b1850a80b7 0x15a40a0406387e6)) (q (w 0x14dc29f85410a72 0x7020a0c53d0a76 0x5dc25781638cf2 0x157c29d41998992) (w 0x1504237853884d7 0x502146c53d0a76 0x15f20a0c50b04d6 0x14fc2a083b30ad2))) (q (q (w 0x502196c53d0a76 0x16b21a2c3f707f6 0x71410f80e3008a 0x21c0f38029030a) (w 0x5fc06d80c883cf 0x87e22781c3038a 0x21c10f81c90659 0xfdc1a2805b03ce)) (q (w 0x126c0cc842a83cf 0xecc181832306c2 0x148428f851d0a36 0x10aa0ccc0010a4a) (w 0x15cc2648537027a 0x152c336874a843f 0x32c10f855b0aa2 0x60417e80870d92)))))))) (q (q (q (q (q (q (q (w 0x115c0ae805b02ee 0x114c21c86530c02 0x21c0e1418183ce 0x6640a08181043f) (w 0x6060f3805b02ba 0x148c2a780010a19 0x5740c0855d0aaa 0xe0428d418183ce)) (q (w 0x4290851f0a3a 0x19435983128333 0x1bec0c880cb037a 0xc8c10f8191833a) (w 0x8140cc84530872 0xaac06585dc843f 0x5dc0bd86d30382 0x102c1b283670606))) (q (q (w 0x153417e851f084e 0x150c10f85530906 0x114c27886010872 0x8140cc85730ca6) (w 0x10e40c8816282f7 0x1494181800108a6 0x155c2a8854b0cda 0xc9421a41638ab6)) (q (w 0x1ca40658311064e 0xedc1da800b0216 0x185c205840f06a6 0xd8418184f1096a) (w 0x148c2a785bd07a2 0x5ec2ac85550a92 0x79c114820502c6 0x11420b1c18100b6)))) (q (q (q (w 0xd4c21580f3004a 0x176c21d831106a2 0x13942768197095e 0x9dc09484cd09f2) (w 0xecc19183610606 0x147c28e851b0192 0xcb400085250a42 0x75c0ed8141027e)) (q (w 0x960b181c903ce 0x2c15883b70869 0xc9410587010816 0x4a41818361064e) (w 0xf4430b85bd09e2 0x2c35e865a8017 0xc0c25a861706a2 0x32400083d106c2))) (q (q (w 0x15542a485230a9e 0x76c01285590aba 0x2e0f3816303ae 0x1c02012c1e70a31) (w 0x13c41fa8361099e 0x2c01280010ae6 0x13d2079c5410a72 0x14cc179809d069a)) (q (w 0x15342ab820b07ea 0x194c250857309e2 0x79c079851f0002 0xa7429e400b8016) (w 0x109421f800b07f2 0x194c250857309e2 0x2c2012c0250002 0xfcc01240b180f2))))) (q (q (q (q (w 0x1a8a005c5410016 0x8429e4025818a 0x150428583fb0a72 0x151c32440218a76) (w 0xc2c010814d03b6 0xa32010c00b07f6 0x150428c820b09e6 0x146410582ca81e7)) (q (w 0x3cc1fc81418a82 0x1b3a010c02102b6 0xeec28c40f383b6 0x9ac2a0853b02c7) (w 0x841fb850b07e6 0xeac0b5834682f7 0x60607281c10c92 0xa941d58089038d))) (q (q (w 0x6040ed8227029a 0x16c010817b01ca 0x1694275400b8016 0x76c0b586488043) (w 0x2e005853e8113 0xdaa076c08701d9 0xa42bb86d305ae 0xecc18180ed0392)) (q (w 0xfec29b853d0a72 0x150402d80870016 0x24c148872c81db 0x43423d86d306ae) (w 0x1874212843f0606 0xbc413d80010ca6 0xecc1058141084e 0x150429b853d0002)))) (q (q (q (w 0x14fc076850b0a32 0xa4043831681db 0xb5c1b581d28283 0x7241d985770ca6) (w 0x14f429c852f099e 0x50404383170a82 0x2c07683fb07fa 0x18a41a4414180b6)) (q (w 0x1d2401683f903ae 0x16c043800b01da 0x410582cb0a16 0x14fc0a085190a82) (w 0xfcc093850a805b 0x7d2016c02d07ee 0x5bc26e81db049e 0xa3a076c00b005a))) (q (q (w 0x1b1c1c8858b0b1a 0x2c016816f010e 0x92076c0ed00b6 0x1cac1d7402583b6) (w 0xe442c68233053e 0x9e40dd81b70e66 0x7ec0ed870f06ee 0xfcc1fb8063060e)) (q (w 0x5bc09f805b01da 0x98a031c00b005a 0x45408c8267010e 0x22432481d70192) (w 0x18c0728155054a 0x16c005802d02de 0x2c2016c3f10017 0x6fa02dc02d044e)))))) (q (q (q (q (q (w 0xa4281843b04d6 0x16c28580b30452 0x14e42b4874a80b7 0x10e429d853d0a6e) (w 0x56c39484530196 0xfb4016805b0446 0x16e00583eb0016 0x14fc29c83030cd1)) (q (w 0x149c29d853d0a6e 0xb40ad84530872 0x2c1f5800b07da 0x2c6016815a80c7) (w 0x3241df81c903f9 0x15a427d40ed8a6e 0x14fc076875302ba 0x16c01680250162))) (q (q (w 0x2c1f5853b0016 0x10e4341830e80b7 0x14f4000830308a6 0x146429b85390ad2) (w 0x18c1f6805b05ae 0x2a02dc02d0016 0x16e29d805b07d6 0x2c05980870da1)) (q (w 0x322031c50b00b6 0x1d4c058c3eb004a 0x16c031816f0e1a 0x4b202dc00b005a) (w 0x421285a504d6 0xb417a850b0a32 0x940a6402d8016 0xb41f583f10616)))) (q (q (q (w 0xb6005805b07da 0xf5417583990bcd 0x12c0e48515013a 0x43405980fb0642) (w 0x14bc282848105ea 0x14f4229856b07de 0x1464000853f07d6 0x16c01683f10a16)) (q (w 0x1964126404b8016 0x90c04081c700ca 0x5642cd80110012 0x1d4c064831f054a) (w 0xcd4025816f01ca 0xfac07d87490616 0x2c02d83ed005a 0x8bc15982448017))) (q (q (w 0x552008c27f0552 0x19aa016c16d01b6 0xc0c383404b80ca 0x18e185831e80b7) (w 0x23c048806b0039 0xc6c07c85b2803b 0x17fa035c4a90666 0x9c2b9408182f2)) (q (w 0x27410585168123 0x189a059c25b004e 0x13c41aa865503d2 0x14142b986170902) (w 0xd84214800107a2 0x2ca076c25b004e 0x9cc25640b3821a 0x9c3508538824f))))) (q (q (q (q (w 0x50619f8660825b 0x14ea0a6c0270b79 0x1c64285413d827a 0x1cdc19f842282db) (w 0x606061833682f7 0x15020c8c02708bd 0x1b0c2a04197827a 0x6de01384528333)) (q (w 0xba207fc0ff0ced 0x9c17241bb804e 0x70601382c4837f 0xb0a0e3c027058d) (w 0x9c17541d3804e 0x79e013828083b7 0x9f20f4c0270505 0x9c14241f5804e))) (q (q (w 0x87e013842483f7 0x1412121c0270ca5 0x9c2814245804e 0x98e01385e6849b) (w 0x1912133c0270609 0x9c3474273804e 0x9ee013867c84ef 0x196a13ec0270df9)) (q (w 0x9c2bd4281804e 0xa1601386d28507 0x119a146c0270821 0x9c28b429d804e) (w 0xaa6013850c853f 0x1652155c02707a1 0x9c1a642b1804e 0xb1601385f28587)))) (q (q (q (w 0x18aa0f5c02703d5 0x9c27e42c7804e 0x2e013800a8597 0x1bc2006c00d0e41) (w 0x7841e44027867e 0x78c37b802685cb 0xba605b80c5067e 0x702175c65f0971)) (q (w 0x10f40e942f5893a 0x60c06441d38842 0xc1606a85fa85fb 0x199214fc09d053d) (w 0x3ba18bc4230eb2 0x100c35b400f801e 0x116c2cb861d03da 0xc6e181810d09d6))) (q (q (w 0x19fc332819f0241 0x55a191c1dd0eba 0x7a2192c1550c3e 0xc8a193c1470d62) (w 0xf9a0a0c14102f6 0x1d2191c1d90e82 0x192a196c1d90e82 0xba09bc643026e)) (q (w 0x434131402f800e 0xcde23e81e684c7 0x19a1a2c58103cd 0xa5c0ed434780de) (w 0x3540be84d68693 0x8d40fd434b8842 0x5f40e9434d863e 0xd9e1f6806283a7))))))) (q (q (q (q (q (q (w 0xa321b4c09d08e1 0x95c0fd428d8086 0x168c03080be86d7 0x1f400380050092) (w 0x1f621d824c8093 0xd020d0c1a10df1 0x784114434183c2 0x10a404884fe86ef)) (q (w 0x3c0aa437d86c2 0x1940c7400f82ae 0x1d437a86d480cb 0xe0611c81c086ff) (w 0xbd611c82f50489 0x836106820f0865 0xd0a107c4b50d21 0xf94062839984aa))) (q (q (w 0x4340f543ab8bde 0xd161a2838483d7 0xd0c11782550a59 0x8be0bf81870b92) (w 0xb40aa81690191 0x16bc211402d82fe 0xd0e2e7853682d3 0x52a03ec07d070d)) (q (w 0x474016414b8106 0x61c1bf8168805b 0x6f40dc802d02fe 0x8ba016c3f10296) (w 0x6f40dc83f1096e 0x52c043802d0006 0xbdc0fb822882d3 0x61c18581690372)))) (q (q (q (w 0x8ba0b4c3fb07e2 0x1142e581530202 0x6e40bf81870b92 0x52c08e802d037a) (w 0x77c19f85c8805b 0x7142c3865c8203 0x61c06481df0202 0x1bea080c16902fe)) (q (w 0xa8a07fc0f901fe 0x52e28c85390086 0x14bc29c80b30a81 0x1462059c4cf0a32) (w 0xa2c0f4416d82da 0x61e0ec86ea82ff 0x12dc00182cd0de5 0x176416f41b981ca))) (q (q (w 0x77e03a86d50572 0x1b2117c7510191 0x1ba40d582bb00aa 0x1c7a02ac3c7042e) (w 0x60c2f883410b12 0xdfe043852685ef 0x19941c3c1350191 0xede2e2800a876b)) (q (w 0xb04062874f01f5 0xeee0fe87548773 0x5a638f81690389 0x8842c143bf83ba) (w 0xa8e00082a28443 0x5020bdc75d02f5 0x10a416541418eba 0x1560f080548597))))) (q (q (q (q (w 0x1a5218bc5af062d 0x77418b41d983b2 0xf26199839a862f 0x522167c3a7059d) (w 0x5121d3c3550c12 0x574021809d05b2 0x14bc28c81d70ea6 0xee406441d78a16)) (q (w 0x166a16cc3eb0e4e 0x10741e582270cb2 0xb64349822306ea 0x14f4210816d03ae) (w 0xfb42e383f107d6 0xee61db83ef0016 0x107415286a70401 0x1c341ba80e50372))) (q (q (w 0x1d4c1dd822f0446 0xc2c1dc802502de 0xfac1f885c707da 0x14d20dcc00b076e) (w 0x105400585c702de 0x1aec1474201876e 0x324113859b024e 0x8040b681d705b2)) (q (w 0x6e420a84190582 0xfc41f5853f0a7a 0x171c1f6842107de 0xa7a005c3b70016) (w 0xe0a0b6c52f0a2a 0xcdc0dd41b986be 0x806214854083af 0x8a433b83f10241)))) (q (q (q (w 0x30c100821903fa 0xc3400581dd018e 0x2c0ee80fe8447 0xb5c0e040ff818a) (w 0x71437d80710b62 0x3220e0c00b03ba 0x157c0a3422783b2 0x70406580db0a16)) (q (w 0x12342d2849907e2 0x108414585850926 0xc3411380c50472 0x70611182010016) (w 0x3ce19d841b01e5 0x774064853707e2 0x77407942238016 0x60c1b340f38016))) (q (q (w 0x104c2d385790c7a 0xf1c37481d90d4a 0x2c0ee8223018a 0x3fe07980fe8447) (w 0x7060e082230401 0x79c29c83ef0a29 0x1184248828b07da 0xfc437d80cb028e)) (q (w 0x8a4285815d07d6 0x31c210821903fa 0x150400581dd0382 0xfc40cc41c18852) (w 0x5c365826c8403 0x70c06381fd07d6 0x5e00581dd010e 0x5c0ba80e5044d)))))) (q (q (w 0x77404381c501f2 0x12439240178016 0x3cc06f80db05c2 0x1b143a982190192) (w 0x77404381c5002e 0x5e0cc85270016 0x142a024c1c10402 0x2c0ee81fd0086)) (w 0x5d61f5802481e7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,516155),(5,2031799),(6,824254950485975175),(7,8486322025807343861928),(8,73148498570861897797746822),(11,1080966177432281174),(14,84628054378325169009950742),(15,149538950479879),(16,15975362285431414972430),(18,1089973376687399081),(19,136905372663977),(20,14429921343),(22,76171513956544093009338519),(23,96768768565387),(25,234209172063887366),(26,1279072877815496723),(27,37783396492986990186717239),(36,1080964524540829710),(37,116010826260627),(39,1089999768255258822),(42,1139547607070556311),(45,13355960682153648021546),(47,8929206035155875692742),(49,1089999768187879590),(50,1089987120515678387),(52,10478164998020776804358),(53,623997044324487282064853745838),(58,1121530463808970936),(60,131953543487662),(62,4722875446807511941168),(64,284742833647423240271369945094),(68,127005875364009),(69,9334890271995076182182),(72,27717009470),(79,1824007880823758854),(80,626472924366146531820909822121),(88,9334890271445119000748),(89,1135035763589070895),(90,37783101309053563100954672),(91,16980582641),(96,222104838832168),(104,13208413748962376736809),(110,1121523315976298665),(115,1040455770549117063),(118,4612194984015327617083),(121,139100503253007),(123,2434173912501107104681488659439663),(125,16980517096),(127,9335133467474465792169),(128,9298280512273448853676),(129,128105722544297),(132,32340684347767820887670790),(137,17531121683048928624328710),(143,623997044324275582642374926505),(144,599232499111769452597506064552),(147,132505983885488),(150,8633652737832015872026),(151,8633913992245169733770),(154,1121528813870096557),(155,1121528813870252205),(158,131957099831405),(160,9187568552322828525742),(165,70729022915507392275144742),(166,27717009467),(173,1523775),(176,101167352037514),(177,8633913964753821499439),(180,1121499123901980838),(182,8043262351879055040554),(186,1139512972588474537),(189,9187564034977359650990),(191,183626025713678),(192,9298244509318174343337),(195,9187573055923462529205),(197,851282596369686674),(200,20335034430),(203,138554573144173),(204,16913399937),(208,136904768463029),(219,28186771518),(220,13577871053491303743536),(221,1558296054712582170),(223,1558296054712647754),(227,1540278906820018198),(233,2616715591679679256470698315931670),(234,70730757467960454830981289),(235,3394610781114079592462),(236,76473745650164369345388712),(237,1558295504352788506),(239,9187564043225508806832),(243,183623811153934),(244,183623811121166),(245,38689574110155523146244134),(246,1414163272303001642),(247,1414163272303001626),(248,1414163272302936090),(249,1414162721943142426),(250,183623811153990),(252,851283145722814630),(253,183623408467982),(254,139100570378413),(256,16107659393),(260,1747430194484248616),(262,213313644896296),(263,15680200893645053157423),(270,103916399591592),(271,28992077886),(272,11142297321521979711530),(275,76473745650164369345314984),(277,222656742391880),(287,9187573052624927908041),(289,27918336062),(290,28723642430),(292,130567825837508035028238344),(294,28455206974),(295,12685107368),(296,1135044011537080521),(297,136903225057464),(300,3357685765020355543046),(302,127007620407462),(304,98416425255046),(305,4722848400468722704410),(307,940939013525417482116043333691),(309,16107552817),(312,1035946125889290383),(313,4722929492202801938491),(315,183625354706951),(316,8744810635517526139046),(317,12323397936965328486480),(318,1558296054712647739),(319,1035946125889290374),(320,4612194984016132833342),(321,38689869460746876463071270),(322,4722888963654916128830),(324,1121523862846480534),(326,2951812352254035746858),(329,1121528810917257389),(334,576493741612089370),(335,3394610777814605455402),(337,32340979549720044529565710),(338,96768768655499),(340,563012083009437744),(341,233104854622267),(344,4612194984015730008106),(347,1925178),(353,63145347830456800377835441619514777626),(354,4722848401019082522671),(355,4722884429816101527578),(357,4612208498113751253054),(358,127008760782983),(359,9039999095636198351046),(366,136903762043084),(370,136903694917813),(371,104576326562183575138156550),(372,136905439977641),(373,13245041498340280549398),(374,126456051392551),(378,4722830402015614976022),(379,9187573055373639606453),(380,56826413423925238221193367),(381,34760011924705551143452694),(382,1094475326778867880),(383,38689869460746877603864623),(386,31131869222130632009891854),(395,75264561580636308266999982),(397,21436337017990776510984055863848067086),(401,1121515066753458342),(402,8597218666330316988586),(403,6775072593529606585017025218076686),(404,1504264404861640718),(405,819750800968704143),(406,9187564043223428407462),(407,100067437764751),(408,891425031574052344718489354278),(412,1044962122311344342),(416,136905507012789),(417,128658296430691),(418,38689795678261537136836622),(419,64080816882832104068661395),(420,12765664862997775466522),(421,21436154476303134535663187721095340074),(422,12323465497007857680398),(428,1085496716772638891),(436,35063091929836598136889399),(437,183632065511438),(438,1925183),(443,136901815607472),(446,4612208498113751007292),(447,12282159190),(448,1540287703315832854),(451,9187564043223831052456),(459,896306371691534365523446489162),(460,1080992019110371496),(461,76171514199765411257778348),(467,267427389981714202635886968846),(468,134704335896755),(469,41875732791404047301230847084618776759),(474,5050916735536735691723420370059432),(479,136901748514982),(484,76171514199764861501964460),(511,623994928445985477490598428826),(516,968382784086392978),(523,101167351849095),(534,213856219643910),(535,6899911046515666509959),(536,222652312666118),(539,13577366650333239574576),(540,3449191),(543,3547451),(545,3514641),(546,1990762),(548,3514649),(549,3514653),(550,977397680795213975),(551,102816686661805),(555,12081045679),(561,2596428235151315378489095767769102),(566,3547447),(572,10335928343),(575,3099395317538511470598),(576,3514715),(578,1414199008578461746),(579,126457260597391),(580,34156139382768387584557098),(583,3481935),(584,3514703),(586,851283146192576679),(588,3449175),(590,3514711),(591,3383643),(592,3416411),(593,127558852501670),(595,8486335539904828006570),(596,75264524642109965081100456),(597,4722848418613416312894),(600,136901815558313),(601,12349472829),(602,3481959),(603,1040455773099180166),(606,11437499272096421175334),(607,96768768532615),(608,12215238719),(609,1062978720112394410),(615,16913219677),(616,8523206506205483950226),(620,3449203),(629,11142315338119512449038),(631,8486331036855090684078),(640,3481903),(644,34760565385583354886971479),(647,136901546647657),(649,26296350451649647636430874),(650,14630608971),(660,1504261105521393734),(664,96768767647783),(674,130304208887976),(687,11677868081),(688,119311240405195),(690,2941231),(691,70729023428980979902242951),(693,3449209),(694,4746653355894328173782950527434919),(695,1094503917638443206),(698,8486488680432355401862),(700,1040432681274720431),(706,1504258906229702670),(710,118211527385238),(711,1121528814205984944),(712,1044962122311319761),(713,3449143),(715,3416379),(718,9187564044322940010673),(720,34760417753075723381850138),(722,3547439),(724,3416445),(725,101167352160403),(729,9298280541963685331113),(730,96217603424395),(731,102816082477195),(732,132503769120943),(733,2580791),(735,3383631),(736,9187564045974489211056),(737,1139547611231748312),(738,16913465473),(739,16644964481),(740,9298280542513306992820),(741,1040432130981970062),(742,11437499272096421175318),(745,134702658117778),(747,623997044324487282614945054891),(748,132505715417264),(751,132502963200105),(752,9298244509318241714380),(753,96768768688167),(754,9187564043225173393584),(757,139104932790453),(758,9298244509318241452204),(759,5111783787408652625982233968566452),(760,136905506881717),(762,579413066993516285054074077322),(763,9187577558973266985127),(764,153521491862228812826698629134),(766,136905573728361),(768,3416435),(769,14020628999432590827580),(770,3039591),(771,16643465271),(772,2973999),(773,11621728015455256625166),(774,132503299317935),(775,1135039609732268201),(776,16242204843),(777,56826413423925238221193362),(778,1135039612953878697),(779,3481963),(780,103915594293390),(781,11585073225236054728730),(782,3416427),(784,921139219441970303187357696050),(785,37783101309053012204191758),(786,11437733460926311882774),(790,623997044361407791257462669479),(792,153521189446297461233054695446),(793,119311240364231),(794,9298280542513307254996),(795,11585037196439035723823),(797,129204361674891),(798,14564253847),(803,132506990739625),(804,1040432681274704047),(805,1121528813870252208),(806,8892375597952793968813),(807,8670987647470515396778),(808,9187573055923462799573),(810,1558304301117038618),(811,1035946675981140168),(812,1745105),(814,623997044361407791257462661287),(818,8486331036855090659496),(819,1049465169229701254),(824,1121530463808970968),(825,1053944579802652841),(826,16980516969),(827,76473745663680668939780273),(829,98417968832646),(831,136905573990583),(834,119859250946183),(835,101167352135827),(836,133603012305043),(837,1966161),(838,11811659833),(843,139100771778736),(845,118210855911559),(846,16711622828),(850,1139542659402473646),(852,11745247375),(854,1085496718383251629),(858,118761684885575),(860,1085494518957662409),(861,132506990485680),(863,9298244509318174679241),(866,136901815623856),(870,9298280542513911234761),(874,1121528813870317752),(876,9187564044322335940742),(877,15705260107),(878,16980091048),(880,1089990971155439762),(882,111829881506892948957519927),(884,1139547609419415733),(886,1139547610493157557),(887,1121528813870399686),(890,1135041812513890484),(893,8929061902373466046630),(895,78624343506991),(898,108203104088588605979025455),(900,1121499123834814637),(901,11585118287072999202863),(904,15975159617400802197518),(905,14027415752),(906,1040432681274695830),(907,8523413684433464967302),(909,128655343083563),(910,1360121175547961382),(911,136901480038566),(915,139104395657389),(916,8929075414271926919334),(919,132503702012077),(923,136904768684215),(927,10334953487),(929,16644751449),(931,134702859387048),(934,128106460790951),(937,139100503318704),(942,1121528813870317751),(943,9187582062569740214446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2526919,get4 s2526919 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2526919 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xfac3088083096d 0x89c07287150b96 0x3cc021850b02ea 0xe400581dd0a82) (w 0x5e2148017057a 0x5c041c3f10a81 0x2c200bc4290092 0x12600581dd03fa)) (q (w 0x14ea045c1dd0115 0xefc0454017802e 0x18f4031408b8016 0x31437481d90306) (w 0x2c0ee81c50e3e 0xc7c1ad812e80c7 0x874362400d801a 0x482058c00b0e12))) (q (q (w 0x3fc0ec80c903fa 0x3ce00581dd0cee 0x39406483ed00c5 0x157c38e406383fa) (w 0x934097c5010243 0x32c29d85190002 0x1d4c00b850b0116 0x12400581dd0d2e)) (q (w 0x2c0ee87530d2e 0x2c0ee80628093 0x18e02480f301fe 0x32c0f540f38d4a) (w 0x3cc1f6808b0a72 0x18c28585190002 0xfc4024815d002e 0x18b41d286648093)))) (q (q (q (w 0x17dc02480c70186 0x1972031c00b03ba 0x2c0ee866505fa 0x1a24004408b8092) (w 0x22c06280df0c5a 0x12400581dd00c6 0x409782aa80c7 0x77403181608117)) (q (w 0x7740b040638016 0x22c28c40c58016 0x142c2a0853b030a 0x2434380cb0092) (w 0x77403180c501d2 0x5400640638016 0x1c541df8261082e 0x2c0ee80e50af2))) (q (q (w 0x174c1d58322801b 0x1241f984bf08ae 0x1741df8063001a 0x2c0ee871f038a) (w 0xc8c1cc83e4802b 0x7742f78025033e 0x1c7c031800d0092 0x1b12012c00b077e)) (q (w 0x105c00a84570bea 0x9417b83bf03ba 0x240058063001a 0x77438f81c500ba) (w 0x2f40e140158016 0x1b140d4862d074a 0x542fb8049029e 0x2c031800d03ba))))) (q (q (q (q (w 0x59c30c86c4804b 0x36c00582f70192 0x94031800d002a 0x18b42d58008804b) (w 0x340ee8049004a 0x18c00a80e30016 0x165c2508266801b 0x40a6824309e2)) (q (w 0x150428c853d0a5e 0x17da00ac049002e 0x70c0e2827f0752 0xc00581dd010e) (w 0x3b42224025801a 0x14ec2a085190a5e 0x12400a8063899e 0x19fc30182ee802b))) (q (q (w 0xbd40e382d70522 0xe412b80bf00e2 0x13c424c858503ea 0x93404881b7091e) (w 0x149c10580010472 0x150428c85370516 0x12400b800b0a76 0x54012800d0152)) (q (w 0x80c11280b0802b 0x16dc08e802d01b6 0x2c0ee81690092 0x18b2012c00d014e) (w 0x17dc012875f07ee 0x2c0ee801502d2 0xfcc37d40158092 0x7740ae807902c6)))) (q (q (q (w 0x150429d800b077e 0x1ca2012c0490a16 0x157c0b186c507e6 0x142c29d8541004a) (w 0x2c1df804903ba 0xc7c31d830a804b 0x115c17e83230c7a 0x94324808902ce)) (q (w 0x2c0ee871f038a 0x1bd2006c015001a 0x1cdc11a875f0ade 0x124419081e907ca) (w 0x484021846108c6 0x7742af828b02c6 0x150429d80cb0016 0x39428585190002))) (q (q (w 0x5c0248015001a 0x14540218344804b 0x4f429d83fd0516 0x142c1fd85390a82) (w 0x57400b804901ca 0x5400680e10162 0x13bc1c9400d804a 0x8b412986bf06f2)) (q (w 0x2c00680b703ba 0x3424a85b8802b 0x5e00581dd02d2 0xf9400a82b90899) (w 0x70c00b817b0db2 0xa4c21783fb0202 0x2c05b81dd02d2 0x4d41e44015801a)))))) (q (q (q (q (q (w 0x7741f98317002f 0x2c362800d016e 0x6842d983b4804b 0x2dc0e180130db2) (w 0x2c0ee86c5001a 0x4c0bb814a8027 0x2c3628205027e 0x5406585190002)) (q (w 0x70a009c13f004a 0x9f40bb829706fe 0x14f429784cf090a 0x15040ee83f307f2) (w 0x1464005800d016e 0x18f4027402d802a 0x13bc2ce875d030e 0x32400581dd0386))) (q (q (w 0x126006817102e6 0xc8429b83430621 0x67c144853d00ea 0xb402481bd05fa) (w 0x11742cb84a10872 0x4021814708b6 0x4fc00a81dd0a32 0x5cc064815d0196)) (q (w 0x2c009800d02e2 0x5c40b982fc8027 0x8e41b54049801a 0x4c409c85370062) (w 0x2f410d852703be 0x123c0b080b9010e 0x1b14102863708ea 0x1c7c0bb81830092)))) (q (q (q (w 0x5428c81dd038a 0x2c00680b70086 0xc6c0c840318026 0xcb40ae853709d6) (w 0x1ca437d853d0452 0x1c7c0bb81dd0062 0x10c00a85190002 0x2c00680b70a82)) (q (w 0x129401640318026 0xb6018853908ea 0x27c12b85a106fd 0x41408380c106ba) (w 0x51c0a280d7019e 0xc241c4802d0a02 0xf9416b81950a6e 0x14f40ae852f00ea))) (q (q (w 0xfe42e981410df6 0xc429c83f3004a 0x17428c80010086 0x4fc009871f038a) (w 0x54006800b03ba 0xe3c389835c8027 0x32419e83710232 0xc2417480b70b92)) (q (w 0x340b7864907e6 0x2c0ee80130a16 0x12c0c483fe804b 0xde41c7402d8012) (w 0xb7c118865906b2 0x70c19e867f010e 0x32430681a10352 0x183c2dc81570c32))))) (q (q (q (q (w 0x54009850b02de 0x3400581dd016e 0xa3c093802c8063 0x4ec1c786bb0e26) (w 0x70c30680c9004a 0x105c05e80bb008a 0x5bc2dc860f0062 0x77400a80130a16)) (q (w 0x2e005800d016e 0x3607580f90301 0x64a009c28b03cd 0x96c0f3401580ba) (w 0xb61a786e4804b 0xc611e80d90629 0x1262c782750c95 0x11fa025c23704b1))) (q (q (w 0x199c152404f8476 0x4c4092839b0006 0x16e40b785b3001e 0x21e14b81d280bb) (w 0x8cc12582cf0d71 0x170c119823f0bc2 0x12416e86510ce2 0x16d400440898666)) (q (w 0x22e05d82cd0656 0x2fa04fc00b0981 0x6ea053c0850d0a 0x127c08981bf00a6) (w 0x4ac2648041007a 0x2d421b86230912 0x429c813d04b6 0x133c1b6809f027e)))) (q (q (q (w 0x10041bd868b05c6 0x55a054c15d0083 0x941aa8039020a 0x1a2c04f848f0c2e) (w 0xd8412d80a906f6 0x1dc00c808c8163 0x26c057820d085a 0x19540df840f00a6)) (q (w 0x2c422384a509ee 0xd84288804102ca 0xdb4210853904b6 0xb8c200800b099e) (w 0x13dc259840e8033 0x14e40e483610162 0x133c1b684210032 0x6605482e30802))) (q (q (w 0x14dc29f82350ddd 0x14f4284803705f6 0x133c03d83f70616 0x14e412d851105c6) (w 0x2c0ad853b06da 0x7e201bc0190802 0x16e42f6824f01fa 0xdc29380290e5e)) (q (w 0xdb404f853b02de 0xa600c840102b6 0x113c326863503c9 0xfdc32c80c70186) (w 0x5bc01bc3910bda 0x6401483210a76 0x2c04f836d02b6 0x2c01b40198802))))))) (q (q (q (q (q (q (w 0xde1fb853c8053 0x6dc2b583d50766 0x1714288853f0c0e 0xa4190800b0032) (w 0x45434e40418802 0xccc127800f0b72 0xa400580410b66 0x82c0b640298802)) (q (w 0x100426785390a32 0xc94082802905c6 0x23a020c00b0666 0xa200ec01d055e) (w 0x7440d9402982de 0x23606181d480a7 0x26e09b83330b21 0x179204fc3330bad))) (q (q (w 0xfd429e40a984ba 0x10a4105829c8163 0x12f429881ec816b 0x3160be846d087e) (w 0xa32067c3f30a79 0x14e429d855f0a2a 0x6aa06bc50b0d16 0xfac29e40d983c2)) (q (w 0x37e1f885c481b7 0x128a070c2010e35 0x32c06a85370666 0xc2a071c0e10b8a) (w 0x1714005806b07ee 0x3a6005851081cb 0x2fa06fc0df0e35 0xfdc38d40eb84e2)))) (q (q (q (w 0x19417c80ea81db 0x7fc0fb822903c2 0x2c076830b00d6 0x2dc38d8105027e) (w 0xcc2032c0e101be 0xc40af842d0976 0x140425a8039028e 0xbe42348051017e)) (q (w 0x7240f081af031e 0x2c21081f70452 0x3540ff8177079e 0xc2c03585370606) (w 0x3a41bd810f0a7a 0x1c6c09f81050a72 0x149c07080df016e 0x1c6c1fb800b00ca))) (q (q (w 0xd442ef870480a3 0x122c246861d0872 0x1022032c53d0606 0x93c10180a30172) (w 0x8d411c852705d2 0x28c03281fa8147 0x14e407486db0086 0x3b4185806b0a6e)) (q (w 0x1441fe813f0016 0x1c6c07080df016e 0x91c0274051820a 0xc5404b829506ca) (w 0x19540df83510e0a 0x128430e84390686 0xfdc22d845d0a7a 0x14dc267852f0db6))))) (q (q (q (q (w 0x38c07283fd028e 0x1084028804302ba 0x4fc29c80e9021e 0x37c05b85410e36) (w 0x1cfc0da404f81c2 0x8842b2870480a3 0x3a204bc5fd00cb 0xeb416a40a380f6)) (q (w 0xc4c11a80a30a4e 0x25c29e83410642 0x164c21c81b500e2 0x3a411080d508ba) (w 0x7840cf80750a6e 0x5dc21085c50192 0x25e0b8817302ba 0x11742c98607035d))) (q (q (w 0x14440ae84210286 0x64a05cc00b016e 0xc7c12083f10cf6 0x14dc06fc3eb0616) (w 0x4fc05c80cb01aa 0x14e404b851102ee 0x149a05cc00b009e 0x18c205cc0b90146)) (q (w 0x2bc0f940e18842 0x11242cb808f0c6e 0x1d0c0d8846b08ca 0x10841f885190c0e) (w 0x2dc005851102ee 0x2e40278539012e 0x23c00580de811f 0x38406580d50a6e)))) (q (q (q (w 0x14e404b85110172 0x5dc027813f0016 0xfac0c6408f82ba 0x2be0478198812f) (w 0xfac1f880790319 0x2bc047813f0016 0x2c1f8818c80f3 0x1e411483eb0336)) (q (w 0x2be21085f8811f 0x35429b80a9026d 0x32402180af0196 0x6642e280e903c6) (w 0x13c11481c90336 0x1e6047807902ee 0x664047c215012d 0xa8a04bc19d0016))) (q (q (w 0x2c047405180a2 0x1084028408f833a 0x171430a838680a3 0x7b42dd80508153) (w 0x2c0c5851900c2 0x7dc074820502ee 0x3a4054853701aa 0x67429c8097011e)) (q (w 0x16ca028c04f00f2 0x2ca03cc5c502e6 0x1e4127808f87ea 0x5f402182a2812f) (w 0x81429c80970a7a 0x93c28c80e901aa 0x684054407980f2 0x171403c85370666)))))) (q (q (q (q (q (w 0x1ac1a0830a80f3 0x1b6a04bc00b0666 0xec41a5851907fa 0x14f4181835707ca) (w 0x116c30e85390682 0x4fc04b85370442 0x17140f0822902ba 0x2a602780e900f2)) (q (w 0xebc159805900d9 0x14f41e185f101b2 0x14dc054832100ca 0x8a40ae8097060e) (w 0x144027813f03c2 0x1e407485c50a72 0x23e1fb808e80a3 0xfc01d80730101))) (q (q (w 0x14e436d83568077 0x6bc0af803a807f 0x11b411081490366 0xff401f84c70b4a) (w 0x8a40e480f70a32 0x4a40b880d50606 0xba403580c90a6e 0x2c21083950616)) (q (w 0x14e41bd804f027e 0x1e42e283cf01d2 0x23c29e403b80a2 0x744043403b8076) (w 0x149c288874300f6 0x18241a9403f8016 0x108406a83030292 0x1ae1f7852e80a3)))) (q (q (q (w 0x13c29b805101b5 0xec00585110a72 0x32c248834c80a3 0x96c1aa83a7098a) (w 0xe54185806b0842 0x14401d8539009e 0xfa028c03b01b6 0x1c5c28c832f014e)) (q (w 0x8d429f83f1063e 0xfbc297825b03f6 0xc2c29e85390016 0x19203cc0b707d6) (w 0x4fc03c85370cea 0x124400585110a72 0x10840ae814508c2 0x10c1f5853d009e))) (q (q (w 0x2740f940658076 0x5f40128493087e 0xe3c28c852f050e 0x2c28883f107de) (w 0xd7c03280db0086 0x13c29c804300a2 0x40c07d403b8076 0x274035405182e6)) (q (w 0x10841f780d680cb 0x13e01d804f027e 0x11942cb806503e5 0x1ae03d817d0b9a) (w 0x13c0cc407981b6 0x1b34119403b8076 0x13e05b85f105ca 0x6d4040c20f08d1))))) (q (q (q (q (w 0x1b54319831c810f 0x3a406580d50a6e 0x6d40be82b6811f 0x3a401d84210b26) (w 0x1c7204bc3c30a7a 0x25e210809708ba 0x163c11982b50cad 0x3240b883710d76)) (q (w 0xec16e8027009e 0xfe41b4852e814f 0x14f41148519040a 0x3241e081710e5e) (w 0xf7419f804f0466 0xec4074803b067a 0x1ab2027c0a70a4e 0x1a741f440a982e2))) (q (q (w 0x13e01d804f0152 0x1ec064808f012d 0x2a41cd815d02e6 0x13c1ef82b907b6) (w 0x3a401d80a70a4e 0x8b416f404f816e 0x21a047c04f0462 0x149c210851902fa)) (q (w 0xc841fd80e901aa 0x1b5429b803b07d2 0x23c34e85270146 0xc9a043c3c30a7a) (w 0x137c26d85a5091e 0x193c2618301073a 0x1584143803b0842 0xc142548536811f)))) (q (q (q (w 0x5f404781050c22 0xfa402183fb0a32 0x3a409f800b0716 0x13c1b782310762) (w 0x5741e1853d0076 0x32434e81a90452 0x5f41758312812f 0xfec02f8519046a)) (q (w 0xccc29b80d507f2 0x108404b832107b6 0x13c11880e90076 0x32404383c30a7a) (w 0xc4c302839e812f 0x17c16882350522 0x5f428c40a38a7a 0x3541fc83fb0146))) (q (q (w 0xc841ed83330a6e 0x8c41d880e90076 0x42051c53d009e 0x48c2548003000e) (w 0x14640be808f0c22 0xfa402183fb07f2 0x25c03880a30716 0x14f4114815d010e)) (q (w 0x1a7406483c30352 0xec4074813f0016 0xec027836f0462 0x31c1f983cc810f) (w 0x191a047c231016e 0xdbc0478087067e 0xf92027c03b009e 0xb9a043c04f0d3a)))))))) (q (q (q (q (q (q (q (w 0x8ec11b84cf013a 0x6d423584810a5e 0x3a406a842102fa 0x6d423484b50626) (w 0xfe41fd851902fa 0x1d429b80d50842 0x1a74043832101d2 0x33c01d804f016e)) (q (w 0x182c0f7408f8076 0x8a43278205020a 0x25e01d8421071e 0x6ec18982950095) (w 0x1174250843904fa 0x25c0ae814708b6 0x5f406a84210086 0xfec28c809d01d2))) (q (q (w 0x14bc03b8073099e 0xfcc29e830907f2 0x3a401d823106de 0x13c34e80750a6e) (w 0x23c04380b70642 0xb7403d85268097 0xf9c074808f0096 0x149a025c04f0d3a)) (q (w 0x14bc16e809d0a26 0x14f41fc817d07ce 0x14dc06a804f07e6 0x814397851901d2) (w 0x8a409884c304de 0xec1b8838f0b1e 0x12f2027c04b02e2 0x14641f9853d0102)))) (q (q (q (w 0xc8429b80d507f6 0xdc40b8858f0152 0x724025803b01d2 0x196402f4075809e) (w 0x8d403a852707f2 0x12f423484b50626 0xfec1f985190a7a 0x35402781c907c2)) (q (w 0x163c1c783210a6e 0x12c0b883710152 0x282025c03b01d2 0xfb40cc404f85ba) (w 0x1712025c03b0096 0xee025803b07da 0x107409386590465 0x1aec1c785b9034a))) (q (q (w 0xec28585c702de 0x16e4005805103ca 0x12e01d850b0b8e 0x19c29f82a1007d) (w 0x55c05e80bb0d52 0x185c12d8355020a 0x32c11984bd08d2 0x9e429e83350a5e)) (q (w 0xfac07d83ef0a32 0x724005851107e2 0xd7c0b783ed0a72 0x16e40d1860d06e6) (w 0x142c02583750192 0x9e201fc5c70076 0xec285800b0ada 0x5bc1f6803f07e2))))) (q (q (q (q (w 0x12c1ba803b0a16 0xfe2e380510b8e 0x149c0a980bb04f5 0x12f4038807b0196) (w 0x136c236848f0b9a 0x142c005851109be 0x19c004404b8076 0x55c02280bb017a)) (q (w 0xc0c148853701ce 0x1bc025839d073e 0x31c1d883c507be 0x59c34581fd0392) (w 0x14440be803b0a16 0x12f2025c00b016e 0x144426f846d0bc6 0x59c00581fd0392))) (q (q (w 0xd1a028c03b0a16 0x2f404582db0592 0x55c19c83190176 0x31c1f08155001e) (w 0xfc00584b103fa 0x17e01d850b02ce 0x1204035802d0691 0xfbc23585270a5e)) (q (w 0x1d3405e84bd05a6 0x1940aa81570196 0x7f40e485390a22 0x59c00583e300a2) (w 0x17c01f803b0a16 0x14f4185818d0096 0x2c06385190a72 0x6ea016c3eb007e)))) (q (q (q (w 0x7cc23b84810a2a 0xfbc03282f10a5e 0x7f429c83df083a 0xfac29e817d020a) (w 0xec28584b10a8a 0x2c01f8511018e 0xa4428a81da8097 0x164c2e6807105a2)) (q (w 0x14bc23b84730902 0x149c03283ef03e6 0x7f40e4853900f2 0x14440be803b0a16) (w 0xfac29e804b0016 0xb628c802d020a 0x132420e81b90a75 0x12e0eb85bf05e2))) (q (q (w 0xe411a825b0a52 0x16434580bf05aa 0xaec16f806d00ae 0xf1c05b80d900aa) (w 0x12c0124051807e 0x2fc01c868b04b6 0x14400a819300c2 0xf94297832104aa)) (q (w 0x17ac0ae83ef00ca 0x32411483c707d6 0x2c28c802d0d3a 0x14e401d850b0962) (w 0xfb41f8803f016e 0x3ea012c225002b 0xfb410a85c7011a 0x1b7401d850b004a)))))) (q (q (q (q (q (w 0x72c1de4025802a 0x1c411585cd09c6 0xc3c11a82d5046e 0x13c1f282650642) (w 0x11d425a83cf0802 0xe8415682910b26 0x11cc26c839d0762 0x37429b830302fa)) (q (w 0x14f430d85390616 0x142c10283ed07d6 0x2dc064869d0076 0x5410b8219004a) (w 0x44412f8356805b 0x72c31084e1085a 0xc414c807b0b9a 0x13641d0802d0a4e))) (q (q (w 0x11cc25a86170b26 0x814200861b08ea 0x14dc181817d079e 0xec285830b01ba) (w 0x3241f5853d0a72 0x5410b80250432 0x1464074806507da 0x171400ac015042a)) (q (w 0xb60b78198804b 0xc600a803b0a16 0x26a01fc0150331 0x16341f1869d0746) (w 0xa3c12885d904a6 0x5419980490c96 0xfec3074049804a 0x12400784a70b66)))) (q (q (q (w 0xc401f8157017a 0x5401d850b0016 0x9c3a34049804a 0x9434e822907ce) (w 0xec285803f02de 0x5408f824e804f 0xec285816f0092 0x4c4013404b804a)) (q (w 0x9a400e40278092 0xd5c1a983a1057e 0x185c2248601061e 0x11a42358465096a) (w 0x724082807b0362 0x5f41c683210252 0xc0c07481150a32 0x7842a2858f0a6e))) (q (q (w 0x46429c816f0962 0x142c01385b90d3a 0xfc02484210076 0x1ad41d0401d804a) (w 0x119425a8601061e 0x5f41c6832108d2 0xc0c07481150a32 0x7842a2858f0a6e)) (q (w 0x46429c816f0962 0x142c01385b90d3a 0x7429380490076 0x562027c025007e) (w 0x1c406582d3090e 0x149c02785cd035e 0x724074817d003a 0x45428c858f0d76))))) (q (q (q (q (w 0x12c40f085450d3a 0x9c2dc816f0092 0x108401d850b007e 0x1042a0401d804a) (w 0x7429e83f50a5e 0x1a742a28119071a 0x9c2dc84b103c2 0xec285803f02de)) (q (w 0x760248025002a 0x4c409985c10b71 0x124012803b0a16 0xfcc02e4027803a) (w 0x1a7411481df0096 0xec285800b004e 0x540cc8025002a 0x1a7402e40318062))) (q (q (w 0x5bc013808907ee 0x2c018819907e6 0x9400a803b0a16 0x6c11b82488063) (w 0xa5413b806904b2 0xa7c13e8287013a 0x133c1c7852f006a 0x14dc02e836f07f2)) (q (w 0xb741cd80170642 0x10fc00e82d70016 0x12042258475091e 0x14f40be81ed08ee) (w 0x12408280e90062 0x8a40258519040a 0xec28580270d3a 0x14da00dc025002a)))) (q (q (q (w 0x149c0ef807b0702 0x7b423b849d0036 0x814025851902fa 0x9c34e80e90452) (w 0xb5c0248105004a 0xfc018853d003a 0x5401d850b005a 0x12ac2028284802b)) (q (w 0x64126861706a2 0x91200dc01504b6 0x5403e401d802a 0x9e1ca830a804b) (w 0xe12016c2a70a79 0x540484031802a 0xee00a821e806b 0x90a01fc015036d))) (q (q (w 0x541264041802a 0x12e00a84aa8093 0x9ca027c01504cd 0x541414051802a) (w 0x15e00a82c280ab 0xbfa02cc0150589 0x54163405d802a 0x461ca801080bf)) (q (w 0x1b82030c39505d1 0x18c29e4065872a 0x1a600a826280c7 0x16e200ac0150259) (w 0x5e05b816f002e 0x400c80830a31 0x1454009848f0092 0xe5c01b406b8a5e))))))) (q (q (q (q (q (q (w 0x12c02485190c2e 0x65c28a80510596 0x14bc00c853b0a72 0x13c03140498a82) (w 0x16a425085970a32 0x150429780190082 0x13e2c9803e8033 0xa42a04051836a)) (q (w 0xfc41fd83fd0a5e 0xff4267804880c7 0x1261f8806307f6 0x19c15d81a700dd) (w 0x7c2031c02d05a2 0x274179820b00ae 0x13e02781b280af 0x1c9a034c17d00d1))) (q (q (w 0x31c0d680b703ca 0x274297406d8186 0xec021871080df 0x1de06280b080eb) (w 0x14bc02c817d0161 0x2c28880570416 0x142c086807480f3 0x429c815d02de)) (q (w 0x81c104407d8a32 0x26404a8059085a 0x334069806902fa 0x144403c854101b6) (w 0x1502034c50b0016 0x1e6297870b01b6 0x1e2029c07b00a5 0x16203cc5390162)))) (q (q (q (w 0x1e40be84bd0d1a 0x1204285853900d2 0x13c401f8593003a 0x401d843f006a) (w 0x14ba02cc00b0a22 0x13c421f807700ae 0x7401a803b0902 0x82c00585110002)) (q (w 0x14e4036854100af 0x72402c800b0a22 0xac23c862480d3 0x1b6092802f054a) (w 0x14c033802d0a4d 0x1aa405e80bb097a 0x1b40aa81570196 0x68c29f803f0b26))) (q (q (w 0x1a4064869d0c1a 0x144400081c90ce6 0x1f428c80590016 0x5dc0318526805b) (w 0x3140d981af00f6 0x3a029c2050002 0x2dc2d985ed0666 0xec2c980530c0e)) (q (w 0x2f405d8009007e 0x55c0658567008a 0x2c288800102aa 0x1f402c802d0452) (w 0x27c07740458a32 0x14e00580b70b66 0x32c0298607009d 0xbc152802b08f2))))) (q (q (q (q (w 0x402281250006 0x146402c800b0a22 0x181c02b400380fa 0x4c40078541002e) (w 0x8a400180c30432 0x14e403e8059005a 0xe00585110a32 0xe425e80b100d5)) (q (w 0x164c0aa81570196 0x14e40058511007e 0x36c00c400f8002 0x6cc25e8479014a) (w 0x4065815109a2 0x5e00585110a32 0xc7c2a083010561 0x5fc035823507de))) (q (q (w 0x124400b81590072 0x14ec01f8593003a 0x5e08285190002 0x1423c80b10159) (w 0x54407781b3097a 0x149a00cc0010196 0x1ac19480090aea 0x56401c8047017a)) (q (w 0x45c00b85370032 0x164c00e8491001e 0x14ec0058511007e 0x146400085390006) (w 0x1452007c0c3018e 0xe425e80130162 0x1b40aa81570196 0xfc2488593001e)))) (q (q (q (w 0x144428c8001003a 0x14e4001853b0016 0xa41fe852e801f 0x57415440138006) (w 0x14e428c800f0002 0x4c2a0853b0092 0xf402640138a82 0x3d406080330862)) (q (w 0xc425e807306c6 0x65406d801f0b9a 0x32422185930992 0x7401f8035004a) (w 0x1a2c0ae816b02ce 0xc00780010a76 0x14e400983f10a32 0x1bb2007c00b0a22))) (q (q (w 0x5ac01280c90642 0x40e481fd02ba 0x2c28886070a32 0xc29d828b001e) (w 0x9dc218401387e2 0x42c06e80c10a6e 0x7b40648023012a 0x8a4102821700be)) (q (w 0xa2c0e781cb0026 0x3c0e481fd0c0e 0xec21f801d0922 0x429c80030a76) (w 0x2c288817d004e 0x4e06d83f10a32 0x1a2c1be850f0501 0xc000820b0a76)))))) (q (q (q (q (q (w 0x72402485390a32 0x144430380130a82 0x56a000c00f0016 0x3e00584c10092) (w 0x72009c0490a15 0x3c01d4017801e 0x7600780348033 0xfa00fc00f035d)) (q (w 0x3c0204023801e 0xa6007804a804b 0x482015c00f00a9 0x3c00a402d801e) (w 0xbe0078074802b 0x3c2007c00f00a1 0xbb4007400d801a 0x14640108018801f))) (q (q (w 0x19416a40218a72 0x54297403185a6 0x9ac0218020802b 0xfe403740218a16) (w 0xfb42a080b50067 0xd628c853b02fa 0xd4000c0010041 0xa000c001019e)) (q (w 0xcc02f402187da 0x842a0820b019e 0x600080030a32 0xb2001c13f0e2d) (w 0x4fc0064021827e 0xb609f826a801b 0x600580010a21 0x2014c2970051)))) (q (q (q (w 0xff4000403387e2 0xe61088000806b 0x201dc3fb0001 0x80c000403d8156) (w 0xde01b8000807f 0x2020c2130001 0x184c00040458236 0x60098000808f)) (q (w 0x7a009c041008d 0xdda00fc179039a 0x17429c40418072 0x12da023c5110a6e) (w 0xc2006c033001a 0xd400280850d36 0x15040168436800b 0x31c009402d8a76))) (q (q (w 0x132401640138016 0x76019868b003a 0x124428a804303f5 0xc11a8035002e) (w 0x14e400080270016 0x8429d40038076 0x400c85a505da 0x10200bc00b0006)) (q (w 0x114064802f02ba 0x3c2884021820a 0x32401c803f02ee 0x1c400480210026) (w 0x5c03080350022 0x2600080030016 0x6c11d829b0211 0xac00f805b01a2))))) (q (q (q (w 0x14dc1a1853f0a82 0xd4288852f05da 0x10e430e80330012 0x64011802508da) (w 0x14e4000800b0006 0x1bfc05f40038076 0x4001800700fe 0x1e00e85388007)) (q (w 0x9c005800d0001 0xc2938007008e 0x1401d80010016 0x133c014852e8003) (w 0x149c01d8539006a 0x52000c0010066 0x24c01d8033099e 0x1b8001007a))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h48 h55 h59 h61 h79 h80 h95 h96 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3909 u48 48) u72 72) u112 112)
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u14 := (R (R (R Z3952 u48 48) u78 78) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2526919 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u125 Z1493 125),Z3177,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z554,(R (R u39 Z1982 39) u55 55),Z3639,Z554⟩,⟨(R u82 Z1009 82),Z2488,Z3883,(R u82 Z1009 82)⟩,⟨Z1264,(R Z2881 u55 55),Z1264,Z1264⟩⟩,⟨⟨(R u1 Z207 1),(R u63 Z1571 63),(R u63 Z3236 63),(R u1 Z207 1)⟩,⟨Z638,Z2094,Z3735,Z638⟩,⟨Z1065,Z2647,Z4062,Z1065⟩,⟨(R u82 Z1325 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z1792,Z3341,(R u39 (R u8 Z307 8) 39)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2191 u59 59),Z3803,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1140,Z2693,(R (R Z4140 u48 48) u112 112),Z1140⟩,⟨(R (R Z1389 u95 95) u123 123),Z2994,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),Z1886,Z3542,(R u65 Z449 65)⟩,⟨Z952,(R (R Z2275 u76 76) u112 112),Z3842,Z952⟩,⟨(R u8 Z1192 8),Z2755,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R u96 Z1433 96),Z3117,(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u14 Z1508 14),(R Z3198 u61 61),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z558,(R u39 Z2014 39),Z3680,Z558⟩,⟨Z1027,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4024,Z1027⟩,⟨Z1277,Z2898,Z1277,Z1277⟩⟩,⟨⟨(R u65 Z231 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z3266 63),(R u65 Z231 65)⟩,⟨(R u79 Z659 79),(R Z2115 u97 97),Z3741,(R u79 Z659 79)⟩,⟨Z1076,Z2655,Z4121,Z1076⟩,⟨(R u82 Z1332 82),Z2948,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z1824,Z3437,(R (R Z349 u72 72) u103 103)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2198,Z3826,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1155 u55 55),Z2700,Z4156,(R Z1155 u55 55)⟩,⟨Z1394,Z3007,Z1394,Z1394⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u34 Z1911 34),Z3577,(R u14 (R u12 Z460 12) 14)⟩,⟨Z963,(R Z2300 u61 61),Z3860,Z963⟩,⟨Z1212,Z2767,Z1212,Z1212⟩,⟨Z1455,(R (R Z3122 u123 123) u128 128),Z1455,Z1455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1527 96),(R u125 Z3208 125),(R u65 Z127 65)⟩,⟨(R (R u12 Z590 12) u16 16),Z2064,Z3686,(R (R u12 Z590 12) u16 16)⟩,⟨Z1043,(R (R Z2616 u55 55) u59 59),(R (R Z4041 u48 48) u112 112),Z1043⟩,⟨(R Z1286 u81 81),(R (R Z2910 u119 119) u128 128),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z244,(R u98 Z1739 98),Z3325,Z244⟩,⟨(R u14 Z680 14),(R u34 Z2134 34),Z3786,(R u14 Z680 14)⟩,⟨(R u82 Z1107 82),(R Z2673 u50 50),Z4127,(R u82 Z1107 82)⟩,⟨(R Z1364 u59 59),Z2965,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨Z406,(R u98 Z1836 98),Z3495,Z406⟩,⟨Z926,(R (R Z2219 u111 111) u123 123),Z3830,Z926⟩,⟨Z1167,(R (R Z2721 u55 55) u61 61),Z4161,Z1167⟩,⟨(R u12 Z1404 12),Z3089,(R u12 Z1404 12),(R u12 Z1404 12)⟩⟩,⟨⟨Z512,(R u98 Z1937 98),Z3591,Z512⟩,⟨(R Z969 u81 81),Z2329,Z3873,(R Z969 u81 81)⟩,⟨(R u96 Z1223 96),Z2783,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z1471 u61 61),(R u127 (R u125 Z3154 125) 127),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R u96 Z1541 96),(R u125 Z3213 125),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u14 Z626 14),Z2080,Z3719,(R u14 Z626 14)⟩,⟨Z1053,(R (R Z2641 u119 119) u123 123),(R (R Z4056 u48 48) u112 112),Z1053⟩,⟨(R u18 Z1303 18),Z2922,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z300,(R u39 Z1763 39),Z3333,Z300⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2157 98),Z3792,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1119 82),Z2681,(R (R Z4136 u48 48) u112 112),(R u82 Z1119 82)⟩,⟨Z1370,Z2977,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z441 65),(R u39 Z1854 39),Z3536,(R u65 Z441 65)⟩,⟨Z937,(R u12 Z2233 12),Z3837,Z937⟩,⟨(R (R Z1180 u95 95) u119 119),(R u125 Z2735 125),Z4165,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1424,(R Z3096 u59 59),Z1424,Z1424⟩⟩,⟨⟨(R u12 Z521 12),(R u39 Z1959 39),Z3596,(R u12 Z521 12)⟩,⟨(R u82 Z997 82),(R (R Z2377 u78 78) u112 112),Z3879,(R u82 Z997 82)⟩,⟨Z1239,(R Z2804 u114 114),Z1239,Z1239⟩,⟨(R u125 Z1482 125),(R u127 (R u125 Z3164 125) 127),(R u125 Z1482 125),(R u125 Z1482 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1494 u95 95),Z3192,(R u65 Z24 65)⟩,⟨(R u79 Z555 79),(R (R u39 Z1983 39) u55 55),Z3641,(R u79 Z555 79)⟩,⟨(R u82 Z1011 82),Z2499,Z3884,(R u82 Z1011 82)⟩,⟨Z1265,(R Z2882 u55 55),Z1265,Z1265⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u80 Z1644 80) 96),(R u63 Z3246 63),(R u1 Z211 1)⟩,⟨(R u79 Z656 79),Z2102,Z3737,(R u79 Z656 79)⟩,⟨(R Z1070 u81 81),Z2652,Z4063,(R Z1070 u81 81)⟩,⟨(R u82 Z1328 82),(R u125 Z2943 125),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z1794 u97 97) u103 103),Z3397,(R u39 (R u8 Z310 8) 39)⟩,⟨(R u82 Z906 82),(R Z2193 u59 59),Z3806,(R u82 Z906 82)⟩,⟨(R Z1151 u55 55),(R Z2696 u114 114),Z4153,(R Z1151 u55 55)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2995,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1901 u97 97) u103 103),Z3543,(R u65 Z450 65)⟩,⟨Z960,Z2276,Z3848,Z960⟩,⟨(R u8 Z1198 8),Z2757,(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R u96 Z1438 96),(R (R Z3118 u123 123) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u14 Z1510 14),(R Z3199 u61 61),(R u1 Z99 1)⟩,⟨(R u12 Z573 12),(R u39 (R u8 Z2021 8) 39),Z3682,(R u12 Z573 12)⟩,⟨Z1032,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4025 u48 48) u112 112),Z1032⟩,⟨(R Z1282 u81 81),(R (R Z2906 u119 119) u128 128),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3269 63),(R u65 Z232 65)⟩,⟨(R u79 Z660 79),(R u34 Z2122 34),Z3756,(R u79 Z660 79)⟩,⟨(R u18 Z1081 18),Z2656,Z4122,(R u18 Z1081 18)⟩,⟨Z1337,(R u125 Z2956 125),Z1337,Z1337⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R u98 Z1826 98),Z3456,(R (R u8 Z375 8) u16 16)⟩,⟨Z917,Z2205,Z3827,Z917⟩,⟨Z1156,Z2706,Z4157,Z1156⟩,⟨(R u12 Z1397 12),(R Z3015 u114 114),(R u12 Z1397 12),(R u12 Z1397 12)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u34 Z1916 34),Z3578,(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z964 u81 81),(R Z2302 u61 61),Z3861,(R Z964 u81 81)⟩,⟨(R u96 Z1213 96),Z2768,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1458,(R u127 (R u125 Z3151 125) 127),Z1458,Z1458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z1528 96),(R u125 Z3210 125),(R u65 Z128 65)⟩,⟨Z618,Z2067,Z3688,Z618⟩,⟨(R Z1044 u17 17),(R (R Z2619 u55 55) u59 59),Z4044,(R Z1044 u17 17)⟩,⟨(R Z1287 u81 81),(R Z2911 u128 128),(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3327,(R u14 (R u8 Z249 8) 14)⟩,⟨(R u14 Z691 14),(R u98 Z2145 98),Z3787,(R u14 Z691 14)⟩,⟨(R u82 Z1109 82),Z2678,Z4129,(R u82 Z1109 82)⟩,⟨(R Z1366 u59 59),Z2966,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1837 98),Z3496,(R u1 Z424 1)⟩,⟨Z934,(R (R Z2221 u111 111) u123 123),Z3832,Z934⟩,⟨(R Z1176 u95 95),(R (R Z2722 u55 55) u61 61),Z4162,(R Z1176 u95 95)⟩,⟨(R u12 Z1410 12),(R Z3092 u59 59),(R u12 Z1410 12),(R u12 Z1410 12)⟩⟩,⟨⟨(R u12 Z515 12),(R u98 Z1942 98),Z3593,(R u12 Z515 12)⟩,⟨(R u18 Z971 18),(R u14 Z2339 14),Z3874,(R u18 Z971 18)⟩,⟨(R u96 Z1226 96),Z2793,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z1473 u61 61),(R u127 (R u125 Z3161 125) 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z1551 u78 78),Z3221,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u14 Z627 14),Z2083,Z3721,(R u14 Z627 14)⟩,⟨Z1057,(R (R Z2642 u119 119) u123 123),Z4059,Z1057⟩,⟨(R u82 Z1316 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u8 Z303 8),(R u39 Z1765 39),Z3335,(R u8 Z303 8)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z2158 98),Z3793,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1120 82),Z2682,(R (R Z4137 u48 48) u112 112),(R u82 Z1120 82)⟩,⟨Z1375,Z2978,Z1375,Z1375⟩⟩,⟨⟨(R u65 Z443 65),(R u39 Z1866 39),Z3538,(R u65 Z443 65)⟩,⟨Z948,Z2252,Z3839,Z948⟩,⟨(R (R Z1181 u95 95) u119 119),(R u125 Z2744 125),Z4166,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u96 Z1425 96),Z3111,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨(R u12 Z522 12),(R u39 Z1969 39),Z3613,(R u12 Z522 12)⟩,⟨(R u82 Z998 82),(R u63 Z2394 63),Z3880,(R u82 Z998 82)⟩,⟨Z1242,Z2859,Z1242,Z1242⟩,⟨Z1490,(R u127 (R u125 Z3165 125) 127),Z1490,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1500,Z3194,(R u65 Z25 65)⟩,⟨(R u79 Z556 79),(R (R u39 Z1984 39) u55 55),Z3658,(R u79 Z556 79)⟩,⟨Z1023,Z2525,Z3885,Z1023⟩,⟨Z1273,(R Z2883 u55 55),Z1273,Z1273⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u80 Z1646 80) 96),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u1 Z213 1)⟩,⟨(R u79 Z657 79),Z2103,Z3738,(R u79 Z657 79)⟩,⟨(R Z1074 u81 81),Z2653,Z4064,(R Z1074 u81 81)⟩,⟨(R u82 Z1329 82),(R u125 Z2945 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1795 u97 97) u103 103),Z3399,(R u79 Z340 79)⟩,⟨(R u82 Z907 82),(R Z2195 u59 59),Z3808,(R u82 Z907 82)⟩,⟨(R Z1153 u55 55),(R Z2697 u114 114),Z4154,(R Z1153 u55 55)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3003,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z452 65),Z1905,Z3574,(R u65 Z452 65)⟩,⟨Z961,(R Z2297 u61 61),Z3858,Z961⟩,⟨(R u8 Z1201 8),Z2761,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨(R Z1444 u76 76),(R (R Z3119 u123 123) u128 128),(R Z1444 u76 76),(R Z1444 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u14 Z1519 14),(R Z3200 u61 61),(R u65 Z125 65)⟩,⟨(R (R u12 Z586 12) u16 16),(R u8 Z2030 8),Z3683,(R (R u12 Z586 12) u16 16)⟩,⟨Z1038,Z2594,Z4034,Z1038⟩,⟨(R Z1283 u81 81),(R (R Z2907 u119 119) u128 128),(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),Z3317,(R u65 Z233 65)⟩,⟨(R Z669 u78 78),(R u34 Z2125 34),Z3763,(R Z669 u78 78)⟩,⟨(R u18 Z1083 18),Z2664,Z4123,(R u18 Z1083 18)⟩,⟨Z1341,(R u125 Z2957 125),Z1341,Z1341⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R u98 Z1827 98),Z3458,(R (R u8 Z377 8) u16 16)⟩,⟨Z922,Z2211,Z3828,Z922⟩,⟨Z1158,Z2710,Z4158,Z1158⟩,⟨Z1398,(R Z3016 u114 114),Z1398,Z1398⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R u34 Z1922 34),Z3579,(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R Z966 u81 81),(R u125 Z2321 125),Z3862,(R Z966 u81 81)⟩,⟨Z1215,Z2781,Z1215,Z1215⟩,⟨(R Z1469 u61 61),(R u127 (R u125 Z3152 125) 127),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u96 Z1530 96),(R u125 Z3211 125),(R u65 Z129 65)⟩,⟨(R u14 Z624 14),Z2070,Z3716,(R u14 Z624 14)⟩,⟨Z1051,(R (R Z2620 u55 55) u59 59),Z4047,Z1051⟩,⟨Z1288,Z2912,Z1288,Z1288⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z1746,Z3328,(R u14 (R u8 Z261 8) 14)⟩,⟨(R (R u14 Z694 14) u16 16),(R u98 Z2151 98),Z3789,(R (R u14 Z694 14) u16 16)⟩,⟨(R u82 Z1113 82),Z2679,Z4130,(R u82 Z1113 82)⟩,⟨(R Z1367 u59 59),Z2971,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1839 98),Z3517,(R u65 Z434 65)⟩,⟨Z935,(R (R Z2222 u111 111) u123 123),Z3833,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2724 u55 55) u61 61),Z4163,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u12 Z1414 12),(R Z3093 u59 59),(R u12 Z1414 12),(R u12 Z1414 12)⟩⟩,⟨⟨(R u12 Z516 12),(R u98 Z1943 98),Z3594,(R u12 Z516 12)⟩,⟨(R u18 Z974 18),(R u14 Z2348 14),Z3875,(R u18 Z974 18)⟩,⟨(R Z1231 u72 72),Z2794,(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨Z1478,(R u127 (R u125 Z3162 125) 127),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R u63 Z1566 63),(R Z3229 u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u14 Z628 14),Z2091,Z3722,(R u14 Z628 14)⟩,⟨Z1063,(R (R Z2645 u119 119) u123 123),Z4060,Z1063⟩,⟨(R u82 Z1319 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z1766,Z3337,(R u39 (R u8 Z304 8) 39)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2170,Z3799,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1126,Z2690,(R (R Z4138 u48 48) u112 112),Z1126⟩,⟨Z1381,(R Z2991 u50 50),Z1381,Z1381⟩⟩,⟨⟨(R u65 Z446 65),(R u39 Z1867 39),Z3539,(R u65 Z446 65)⟩,⟨Z950,Z2257,Z3840,Z950⟩,⟨Z1182,(R Z2749 u119 119),Z4167,Z1182⟩,⟨(R u96 Z1427 96),Z3112,(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨(R u79 Z550 79),(R (R u39 Z1979 39) u55 55),Z3620,(R u79 Z550 79)⟩,⟨(R u82 Z1000 82),(R u63 (R u39 Z2396 39) 63),Z3881,(R u82 Z1000 82)⟩,⟨Z1248,Z2871,Z1248,Z1248⟩,⟨(R u125 Z1491 125),(R u127 (R u125 Z3166 125) 127),(R u125 Z1491 125),(R u125 Z1491 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u14 Z1506 14),Z3195,(R u65 Z28 65)⟩,⟨(R u79 Z557 79),Z2011,Z3660,(R u79 Z557 79)⟩,⟨Z1025,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3886,Z1025⟩,⟨Z1274,(R Z2884 u55 55),Z1274,Z1274⟩⟩,⟨⟨(R u65 Z221 65),(R u96 (R u80 Z1649 80) 96),(R u63 Z3265 63),(R u65 Z221 65)⟩,⟨(R u79 Z658 79),Z2106,Z3739,(R u79 Z658 79)⟩,⟨(R Z1075 u81 81),Z2654,(R (R Z4115 u48 48) u112 112),(R Z1075 u81 81)⟩,⟨(R u82 Z1331 82),Z2946,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 Z343 79),(R u34 Z1802 34),Z3436,(R u79 Z343 79)⟩,⟨(R u82 Z910 82),(R Z2196 u59 59),Z3809,(R u82 Z910 82)⟩,⟨(R Z1154 u55 55),(R Z2699 u114 114),Z4155,(R Z1154 u55 55)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3004,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z455,(R u34 Z1910 34),Z3575,Z455⟩,⟨Z962,(R Z2299 u61 61),Z3859,Z962⟩,⟨(R u96 Z1210 96),Z2762,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1447,(R (R Z3120 u123 123) u128 128),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u14 Z1520 14),(R Z3201 u61 61),(R u65 Z126 65)⟩,⟨(R (R u12 Z588 12) u16 16),(R (R (R Z2059 u72 72) u103 103) u112 112),Z3684,(R (R u12 Z588 12) u16 16)⟩,⟨Z1039,(R (R Z2615 u55 55) u59 59),Z4040,Z1039⟩,⟨(R Z1285 u81 81),(R (R Z2909 u119 119) u128 128),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),Z3318,(R u65 Z237 65)⟩,⟨(R u14 Z677 14),(R u34 Z2126 34),Z3784,(R u14 Z677 14)⟩,⟨(R u82 Z1103 82),Z2665,(R (R Z4124 u48 48) u112 112),(R u82 Z1103 82)⟩,⟨(R Z1363 u59 59),(R Z2962 u123 123),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R u98 Z1828 98),Z3488,(R (R u8 Z378 8) u16 16)⟩,⟨Z924,(R (R Z2217 u111 111) u123 123),Z3829,Z924⟩,⟨Z1161,Z2719,Z4160,Z1161⟩,⟨(R u12 Z1402 12),Z3071,(R u12 Z1402 12),(R u12 Z1402 12)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u98 Z1932 98),Z3589,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R Z967 u81 81),(R Z2324 u111 111),Z3866,(R Z967 u81 81)⟩,⟨(R u96 Z1217 96),Z2782,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z1470 u61 61),(R u127 (R u125 Z3153 125) 127),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1539 96),(R u125 Z3212 125),(R u65 Z130 65)⟩,⟨(R u14 Z625 14),Z2076,Z3718,(R u14 Z625 14)⟩,⟨Z1052,Z2630,Z4055,Z1052⟩,⟨(R u18 Z1293 18),Z2920,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R u39 Z1752 39),Z3331,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R (R u14 Z695 14) u16 16),(R u98 Z2154 98),Z3791,(R (R u14 Z695 14) u16 16)⟩,⟨(R u82 Z1115 82),Z2680,(R (R Z4135 u48 48) u112 112),(R u82 Z1115 82)⟩,⟨Z1369,Z2972,Z1369,Z1369⟩⟩,⟨⟨(R u65 Z437 65),Z1852,Z3524,(R u65 Z437 65)⟩,⟨Z936,Z2223,Z3835,Z936⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2726 u55 55) u61 61),Z4164,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u96 Z1421 96),(R Z3094 u59 59),(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨(R u12 Z520 12),(R u98 Z1948 98),Z3595,(R u12 Z520 12)⟩,⟨(R u18 Z983 18),(R u14 Z2349 14),Z3877,(R u18 Z983 18)⟩,⟨Z1235,Z2795,Z1235,Z1235⟩,⟨(R u125 Z1480 125),(R u127 (R u125 Z3163 125) 127),(R u125 Z1480 125),(R u125 Z1480 125)⟩⟩⟩,⟨⟨⟨Z194,(R u63 Z1568 63),(R u63 Z3235 63),Z194⟩,⟨Z637,Z2093,Z3733,Z637⟩,⟨Z1064,(R (R Z2646 u119 119) u123 123),Z4061,Z1064⟩,⟨(R u82 Z1323 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u8 Z306 8),Z1780,Z3339,(R u8 Z306 8)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2172,Z3801,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1129,Z2691,(R (R Z4139 u48 48) u112 112),Z1129⟩,⟨(R Z1388 u95 95),Z2992,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z447 65),(R u39 Z1868 39),Z3540,(R u65 Z447 65)⟩,⟨Z951,(R (R Z2271 u76 76) u112 112),Z3841,Z951⟩,⟨(R u8 Z1188 8),Z2753,(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨Z1429,Z3113,Z1429,Z1429⟩⟩,⟨⟨(R u79 Z551 79),(R (R u39 Z1981 39) u55 55),Z3632,(R u79 Z551 79)⟩,⟨(R u82 Z1007 82),(R u63 (R u39 Z2399 39) 63),Z3882,(R u82 Z1007 82)⟩,⟨Z1262,(R Z2880 u55 55),Z1262,Z1262⟩,⟨(R u125 Z1492 125),(R u125 Z3175 125),(R u125 Z1492 125),(R u125 Z1492 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
